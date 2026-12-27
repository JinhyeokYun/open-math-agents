import OMAReductions.R_oeis_a275345_R3_H1_R1
import Mathlib

/-!
# A spectral test for prime powers in Granvik's divisor matrix

For t equal to the reciprocal radius and D the sum of the exponents,
(1-t)^D = t^2 H(t). Here H is the numerator of the generating series
for the weak ordered-factorization counts. H is 1 for a prime power.
In every other nonempty case, |H(z)| > 1 when Re z > 0.

To prove the latter bound, insert one unit of a nonmaximal part at a
time. The logarithmic derivative gives a sum of fractional linear maps.
Their real parts on the right half-plane and their imaginary parts away
from the real line give both growth and negative real zeros inductively.

If the same t comes from a prime power of exponent a, then D < a.
In particular a > 2 and t is an algebraic integer. Choose a conjugate
z of modulus at least one. Then 1 <= |1-z| <= |z| and Re z >= 1/2,
so |H(z)| > 1 contradicts |H(z)| = |1-z|^(D-a).

Mats Granvik, https://oeis.org/A275345. Statement by @rgoldman73-dev.
The ordered-factorization and spectral lemmas below are taken from
@Incrediblez7's public PR 234256, with exact source links. That proof
compares ordered counts and classifies the small radii. The numerator
normalization also occurs in @ilpoli's 9 December public notes on the
squarefree prime-length case. For the classical real-zero property
see R. Simion, A multi-indexed Sturm sequence of polynomials and
unimodality of certain combinatorial sequences, JCTA 36 (1984).
The logarithmic-derivative estimates and the conjugate obstruction
are developed here. All ingredients used are checked in this file.
-/

namespace Granvik
-- Source: https://github.com/Incrediblez7/open-math-agents/blob/726bbbb5898800dbf6a7085742664521eba9b06b/proofs/oeis-a275345.R3.H4.lean#L24-L46 (@Incrediblez7, PR #234256)
namespace DivisorSpectrum
open ArithmeticFunction Polynomial
open scoped zeta

/-- Ordered factorizations with `k+1` slots, expressed in prime exponents. -/
def count (s : Multiset ℕ) (k : ℕ) : ℕ :=
  (s.map (fun e => (e+k).choose k)).prod

theorem zeta_power_prime {p : ℕ} (hp : p.Prime) (k e : ℕ) :
    (ζ ^ (k+1)) (p^e) = (e+k).choose k := by
  induction k generalizing e with
  | zero => simp [zeta_apply_ne (pow_ne_zero _ hp.ne_zero)]
  | succ k ih =>
    rw [pow_succ _ (k+1), mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    simpa [ih, Nat.add_assoc] using Nat.sum_range_add_choose e k

def sig (n : ℕ) : Multiset ℕ := n.primeFactors.val.map n.factorization

theorem zeta_power (n : ℕ) (hn : n ≠ 0) (k : ℕ) : (ζ^(k+1)) n = count (sig n) k := by
  rw [(isMultiplicative_zeta.pow (k := k+1)).multiplicative_factorization _ hn]
  unfold count sig
  rw [Multiset.map_map]
  exact Finset.prod_congr n.support_factorization (fun _ h => zeta_power_prime (Nat.prime_of_mem_primeFactors h) _ _)

end DivisorSpectrum

-- Source: https://github.com/Incrediblez7/open-math-agents/blob/726bbbb5898800dbf6a7085742664521eba9b06b/proofs/oeis-a275345.R3.H4.lean#L478-L673 (@Incrediblez7, PR #234256)
namespace DivisorChains
open Matrix Polynomial
noncomputable section

/-- A chain of strict divisors ending at `n` contributes `X` for each step. -/
def chains (n : ℕ) : ℕ[X] := (if n=1 then 1 else 0) + X *
  ∑ d ∈ n.properDivisors.attach, chains d.val
termination_by n
decreasing_by exact (Nat.mem_properDivisors.mp d.property).2

theorem chains_eq (n : ℕ) : chains n = (if n=1 then 1 else 0) + X * ∑ d ∈ n.properDivisors, chains d := by
  rw [chains,Finset.sum_attach]

@[simp] theorem chains_one : chains 1 = 1 := by rw [chains_eq]; simp

theorem eval_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (p : ℕ[X]) :
    p.eval₂ (Nat.castRingHom ℝ) x ≤ p.eval₂ (Nat.castRingHom ℝ) y := by
  rw [eval₂_eq_sum,eval₂_eq_sum]; apply Finset.sum_le_sum
  intro i _; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _) (Nat.cast_nonneg _)

private theorem eval_nonneg {x : ℝ} (hx : 0 ≤ x) (p : ℕ[X]) :
    0 ≤ p.eval₂ (Nat.castRingHom ℝ) x := by
  rw [eval₂_eq_sum]; apply Finset.sum_nonneg; intro i _; exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _)

private theorem lower {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1<n) :
    x ≤ (chains n).eval₂ (Nat.castRingHom ℝ) x := by
  rw [chains_eq,if_neg hn.ne',zero_add,eval₂_mul,eval₂_X,eval₂_finsetSum]
  calc
    x = x * (chains 1).eval₂ (Nat.castRingHom ℝ) x := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ => eval_nonneg hx (chains i))
      (Nat.one_mem_properDivisors_iff_one_lt.mpr hn)) hx

private theorem chain_dvd_lt {m n : ℕ} (hm : 1 < m) (hd : m ∣ n) (hmn : m < n) {x : ℝ} (hx : 0<x) :
    (chains m).eval₂ (Nat.castRingHom ℝ) x < (chains n).eval₂ (Nat.castRingHom ℝ) x := by
  have sub : m.properDivisors ⊆ n.properDivisors := by
    intro d dh; obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp dh; exact Nat.mem_properDivisors.mpr ⟨dv.trans hd,lt.trans hmn⟩
  have ins : insert m m.properDivisors ⊆ n.properDivisors := Finset.insert_subset (Nat.mem_properDivisors.mpr ⟨hd,hmn⟩) sub
  have neq : m ∉ m.properDivisors := by simp [Nat.mem_properDivisors]
  let F (i : ℕ) := (chains i).eval₂ (Nat.castRingHom ℝ) x
  have hpos : 0 < F m := lt_of_lt_of_le hx (lower hx.le hm)
  have le := Finset.sum_le_sum_of_subset_of_nonneg ins (f:=F) (fun d _ _ => eval_nonneg hx.le (chains d))
  rw [Finset.sum_insert neq] at le
  rw [chains_eq m,chains_eq n,if_neg hm.ne',if_neg (hm.trans hmn).ne',zero_add,zero_add,eval₂_mul,eval₂_mul,eval₂_X,eval₂_finsetSum,eval₂_finsetSum]
  apply mul_lt_mul_of_pos_left _ hx
  change (∑ d ∈ m.properDivisors,F d) < ∑ d ∈ n.properDivisors,F d
  linarith

end
end DivisorChains
namespace DivisorChains
open Matrix Polynomial
noncomputable section

abbrev G {K : Type*} [CommSemiring K] (n : ℕ) (y : K) := (chains n).eval₂ (Nat.castRingHom K) y

def B (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := fun i j =>
  if j.val + 1 = n then (if i.val = 0 then 1 else 0)
  else if j.val + 1 ∣ i.val + 1 then 1 else 0

private def Cmat (n : ℕ) (z : ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := fun i j =>
  (if i=j then z-1 else 0) - (if j.val+1 ∈ (i.val+1).properDivisors then 1 else 0)
private def atom {n : ℕ} (a i : Fin (n+1)) : ℂ := if i=a then 1 else 0

private theorem rec_finite {n : ℕ} (i : Fin (n+1)) (y : ℂ) :
    G (i.val+1) y = atom 0 i + y*∑ j : Fin (n+1), (if j.val+1 ∈ (i.val+1).properDivisors then G (j.val+1) y else 0) := by
  have ss : (∑ j : Fin (n+1), if j.val+1 ∈ (i.val+1).properDivisors then G (j.val+1) y else 0) = ∑ d ∈ (i.val+1).properDivisors,G d y := by
    rw [← Finset.sum_filter]
    apply Finset.sum_bij (fun (j : Fin (n+1)) _ => j.val+1)
    · intro j hj; simpa using hj
    · intro a _ b _ hab; apply Fin.ext; omega
    · intro a ha
      obtain ⟨hd,hlt⟩ := Nat.mem_properDivisors.mp ha
      have ha' := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos _)
      refine ⟨⟨a-1,by omega⟩,?_,by dsimp; omega⟩
      apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
      change a-1+1 ∈ (i.val+1).properDivisors; rwa [Nat.sub_add_cancel ha']
    · intro _ _; rfl
  rw [ss]; unfold G; rw [chains_eq (i.val+1),eval₂_add,eval₂_mul,eval₂_X,eval₂_finsetSum]
  by_cases h : i=0
  · subst i; simp [atom]
  · have hi : i.val ≠ 0 := fun h' => h (Fin.ext h'); simp [atom,h,hi]

private theorem resolvent {n : ℕ} (z : ℂ) (hz : z ≠ 1) :
    Cmat n z *ᵥ (fun i => G (i.val+1) (z-1)⁻¹) = (z-1) • atom 0 := by
  funext i
  simp only [mulVec, dotProduct,Cmat, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true,Pi.smul_apply,smul_eq_mul]
  rw [rec_finite i (z-1)⁻¹]
  field_simp [sub_ne_zero.mpr hz]; ring

private theorem last_col {n : ℕ} (z : ℂ) : Cmat n z *ᵥ atom (Fin.last n) = (z-1) • atom (Fin.last n) := by
  funext i
  simp only [mulVec,dotProduct,atom,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Pi.smul_apply,smul_eq_mul,Cmat]
  have nh : ¬ (Fin.last n).val+1 ∈ (i.val+1).properDivisors := by
    intro h; have hh := (Nat.mem_properDivisors.mp h).2; change n+1 < i.val+1 at hh; omega
  rw [if_neg nh]; split_ifs <;> simp

private theorem det_base (n : ℕ) (z : ℂ) : (Cmat n z).det = (z-1)^(n+1) := by
  have low : (Cmat n z).IsLowerTriangular := by
    intro i j h
    have hne : i ≠ j := ne_of_lt h
    have hd : ¬ j.val+1 ∈ (i.val+1).properDivisors := by intro hf; have := (Nat.mem_properDivisors.mp hf).2; change i.val < j.val at h; omega
    simp [Cmat,hne,hd]
  rw [det_of_isLowerTriangular _ low]; simp [Cmat,Nat.mem_properDivisors]

private theorem pencil (n : ℕ) (z : ℂ) : Matrix.scalar (Fin (n+1)) z - B (n+1) =
    (Cmat n z).updateCol (Fin.last n) (fun i => z*atom (Fin.last n) i - atom 0 i) := by
  apply Matrix.ext; intro i j
  simp only [Matrix.sub_apply,Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.updateCol_apply]
  by_cases hj : j=Fin.last n
  · subst j
    have hz : i = 0 ↔ i.val = 0 := ⟨fun h => h ▸ rfl,fun h => Fin.ext h⟩
    by_cases h : i=Fin.last n <;> by_cases he : i.val=0 <;> simp [B,atom,h,he,hz]
  · have hv : j.val ≠ n := fun h => hj (Fin.ext h)
    rw [if_neg hj]
    by_cases he : i=j
    · subst i; simp [B,hv,Cmat,Nat.mem_properDivisors]
    · have hp : j.val+1 ∈ (i.val+1).properDivisors ↔ j.val+1 ∣ i.val+1 := by
        rw [Nat.mem_properDivisors]; refine ⟨And.left,fun hd => ⟨hd,?_⟩⟩
        have := Nat.le_of_dvd (Nat.succ_pos _) hd
        have hne : i.val ≠ j.val := fun h => he (Fin.ext h); omega
      simp [B,hv,Cmat,he,hp]

/-- The non-unit eigenvalues satisfy the ordered-factorization equation. -/
theorem root_eq (n : ℕ) (hn : 0 < n) {z : ℂ} (hz : z ≠ 1) :
    z ∈ spectrum ℂ (B n) ↔ z = G n (z-1)⁻¹ := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let j := Fin.last n
  let v : Fin (n+1) → ℂ := z • atom j - (fun i => G (i.val+1) (z-1)⁻¹)
  have hv : Cmat n z *ᵥ v = (z-1) • (fun i => z*atom j i - atom 0 i) := by
    rw [show v = _ from rfl, mulVec_sub, mulVec_smul, resolvent z hz,last_col]
    ext i; simp [Pi.smul_apply,smul_eq_mul]; ring
  have hc : (fun k => ∑ i, v i • Cmat n z k i) = Cmat n z *ᵥ v := by
    funext k; apply Finset.sum_congr rfl; intro i _; exact mul_comm _ _
  have eq := det_updateCol_sum (Cmat n z) j v
  rw [hc,hv,det_updateCol_smul,det_base] at eq
  rw [mem_spectrum_iff_isRoot_charpoly,Polynomial.IsRoot,eval_charpoly,pencil]
  change ((Cmat n z).updateCol j _).det = 0 ↔ _
  have hnon := sub_ne_zero.mpr hz
  rw [← mul_right_inj' hnon,mul_zero]
  change (z-1) * ((Cmat n z).updateCol j (fun i => z*atom j i - atom 0 i)).det = 0 ↔ _
  rw [eq, smul_eq_mul,mul_eq_zero,or_iff_left (pow_ne_zero _ hnon)]
  simp [v, j, atom, smul_eq_mul,sub_eq_zero]

end
end DivisorChains
namespace DivisorChains
open Matrix Polynomial
open scoped NNReal ENNReal
noncomputable section

theorem root_exists {n : ℕ} (hn : 1<n) : ∃ r : ℝ, 0<r ∧ G n r = 1+r⁻¹ := by
  let f : ℝ → ℝ := fun x => x*G n x - (1+x)
  have hc : Continuous f := (continuous_id.mul ((chains n).continuous_eval₂ (Nat.castRingHom ℝ))).sub (continuous_const.add continuous_id)
  have hhi := lower (by norm_num : (0:ℝ) ≤ 2) hn
  have range : (0:ℝ) ∈ Set.Ioo (f 0) (f 2) := by change _ < _ ∧ _ < _; dsimp [f,G] at *; constructor <;> linarith
  obtain ⟨r,⟨hr,_⟩,eq⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 2) hc.continuousOn range
  refine ⟨r,hr,?_⟩; dsimp [f] at eq; field_simp; linarith

private theorem norm_G (n : ℕ) (z : ℂ) : ‖G n z‖ ≤ G n ‖z‖ := by
  unfold G; rw [eval₂_eq_sum,eval₂_eq_sum]
  apply le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun i _ => ?_))
  simp [norm_pow]

theorem ofReal_G (n : ℕ) (x : ℝ) : (↑(G n x) : ℂ) = G n (x:ℂ) := by
  unfold G; rw [eval₂_eq_sum,eval₂_eq_sum]; simp [Polynomial.sum]

theorem real_radius {n : ℕ} (hn : 1<n) {r : ℝ} (hr : 0<r) (eq : G n r=1+r⁻¹) :
    spectralRadius ℂ (B n) = ENNReal.ofReal (1+r⁻¹) := by
  let L : ℝ := 1+r⁻¹
  have hl : 1<L := by dsimp [L]; linarith [inv_pos.mpr hr]
  have ir : (((L:ℂ)-1)⁻¹) = (r:ℂ) := by simp [L]
  have hmem : (L:ℂ) ∈ spectrum ℂ (B n) := by
    rw [root_eq _ (by omega) (by exact_mod_cast hl.ne'),ir, ← ofReal_G]
    exact congrArg Complex.ofReal eq.symm
  have hnorm : (‖(L:ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal L := by
    change ‖(L:ℂ)‖ₑ = _; rw [← ofReal_norm]; simp [abs_of_pos (by linarith : 0<L)]
  apply le_antisymm _ (hnorm ▸ (le_iSup_of_le (L:ℂ) (le_iSup_of_le hmem le_rfl) : _ ≤ spectralRadius ℂ (B n)))
  refine iSup_le (fun z => iSup_le (fun hz => ?_))
  change ‖z‖ₑ ≤ _; rw [← ofReal_norm]; apply ENNReal.ofReal_le_ofReal
  by_contra! hbig
  have hz1 : z ≠ 1 := by rintro rfl; simp at hbig; linarith
  have hs := norm_sub_norm_le z (1:ℂ); rw [norm_one] at hs
  have hs' : r⁻¹ < ‖z-1‖ := by linarith
  have hnormlt : ‖(z-1)⁻¹‖ ≤ r := by
    rw [norm_inv]; exact ((inv_lt_comm₀ (lt_trans (inv_pos.mpr hr) hs') hr).mpr hs').le
  have eqz := (root_eq n (by omega) hz1).mp hz
  have bound := (norm_G n (z-1)⁻¹).trans (eval_le (norm_nonneg _) hnormlt (chains n))
  change ‖G n (z-1)⁻¹‖ ≤ G n r at bound
  rw [← eqz,eq] at bound; linarith

theorem radius_one : (spectralRadius ℂ (B 1)).toReal = 1 := by
  have hm : B 1 = 1 := by ext i j; fin_cases i; fin_cases j; norm_num [B,Matrix.one_apply]
  rw [hm]; simp [spectrum.spectralRadius_one]

end
end DivisorChains

-- Source: https://github.com/Incrediblez7/open-math-agents/blob/726bbbb5898800dbf6a7085742664521eba9b06b/proofs/oeis-a275345.R3.H4.lean#L693-L754 (@Incrediblez7, PR #234256)
namespace DivisorChains
open ArithmeticFunction Polynomial Filter
open scoped zeta Topology
noncomputable section

theorem polynomial_bound (s : Multiset ℕ) : ∃ C d : ℕ, ∀ k : ℕ, 1 ≤ k → DivisorSpectrum.count s k ≤ C*k^d := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1,0,fun _ _ => by simp [DivisorSpectrum.count]⟩
  | cons e s ih =>
    obtain ⟨C,d,h⟩ := ih
    refine ⟨(e+1)^e*C,e+d,?_⟩
    intro k hk
    have big : e+k ≤ (e+1)*k := by
      have := Nat.mul_le_mul_left e hk; simpa [add_mul] using Nat.add_le_add_right this k
    have hchoose : (e+k).choose k ≤ (e+1)^e*k^e := by
      rw [← Nat.choose_symm_add (a:=e) (b:=k),← mul_pow]; exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left big _)
    simpa [DivisorSpectrum.count,pow_add,mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul hchoose (h k hk)

set_option maxHeartbeats 1400000 in
theorem summable_counts {n : ℕ} (hn : 0<n) {z : ℝ} (hz : 0<z) (hz1 : z<1) :
    Summable fun k : ℕ => (((ζ^k) n : ℕ) : ℝ) * z^k := by
  obtain ⟨C,d,bound⟩ := polynomial_bound (DivisorSpectrum.sig n)
  have big : (fun k : ℕ => (((ζ^k) n : ℕ):ℝ)) =O[atTop] (fun k : ℕ => ((k^d:ℕ):ℝ)) := by
    apply Asymptotics.IsBigO.of_bound (C:ℝ)
    filter_upwards [eventually_ge_atTop (2:ℕ)] with k hk
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
    rw [DivisorSpectrum.zeta_power n hn.ne' k]
    simp only [Real.norm_eq_abs,Nat.abs_cast]
    exact_mod_cast (bound k (by omega)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : k ≤ k+1) d))
  exact (summable_norm_mul_geometric_of_norm_lt_one (k:=d) (u:=fun k => (ζ^k) n)
    (by simpa [Real.norm_eq_abs,abs_of_pos hz] using hz1) big).of_norm

def W (n : ℕ) (z : ℝ) := ∑' k : ℕ, (((ζ^k) n : ℕ):ℝ)*z^k

private theorem resolvent_sum {n : ℕ} (hn : 0<n) {z : ℝ} (hz : 0<z) (hz1 : z<1) :
    (1-z)*W n z = (if n=1 then 1 else 0)+ z * ∑ d ∈ n.properDivisors, W d z := by
  have each (d : ℕ) (hd : d ∈ n.divisors) := @summable_counts d (Nat.pos_of_mem_divisors hd) z hz hz1
  have shift : W n z = ((if n=1 then 1 else 0) : ℝ) + z * ∑ d ∈ n.divisors,W d z := by
    unfold W
    rw [(summable_counts hn hz hz1).tsum_eq_zero_add]
    simp only [pow_zero,mul_one,one_apply,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    congr 1
    have tail (k : ℕ) : (((ζ^(k+1)) n : ℕ):ℝ) * z^(k+1) = z * ∑ d ∈ n.divisors,(((ζ^k) d : ℕ):ℝ)*z^k := by
      rw [pow_succ ζ,mul_zeta_apply,Nat.cast_sum,← Finset.sum_mul,pow_succ]; ring
    simp_rw [tail]
    rw [tsum_mul_left]; congr 1
    exact Summable.tsum_finsetSum (fun d hd => each d hd)
  rw [← Nat.cons_self_properDivisors hn.ne', Finset.sum_cons] at shift
  linarith

/-- The nonnegative divisor-chain polynomial is a positive weighted sum of
    the ordinary ordered-factorization counts at every positive argument. -/
theorem factorization_transform {n : ℕ} (hn : 0<n) {z : ℝ} (hz : 0<z) (hz1 : z<1) :
    G n (z/(1-z)) = (1-z)*W n z := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [resolvent_sum hn hz hz1]
    unfold G; rw [chains_eq,eval₂_add,eval₂_mul,eval₂_X,eval₂_finsetSum]
    have step {d : ℕ} (hd : d∈n.properDivisors) : (chains d).eval₂ (Nat.castRingHom ℝ) (z/(1-z)) = (1-z)*W d z :=
      ih d (Nat.mem_properDivisors.mp hd).2 (Nat.pos_of_mem_properDivisors hd)
    rw [Finset.sum_congr rfl (fun d hd => step hd),← Finset.mul_sum,← mul_assoc,div_mul_cancel₀ _ (by linarith)]
    by_cases h : n=1 <;> simp [h]

end
end DivisorChains
end Granvik

/-!
# Negative zeros and growth on the right half-plane

A single insertion into the multiset of prime exponents multiplies
the weak factorization count in slot k+1 by (a+k)/a. In the numerator
polynomial the resulting first-order operator preserves negative zeros.
We track the complex modulus as well. Our proof uses the logarithmic
derivative, without selecting an ordering of the zeros.
-/
namespace Granvik
open Polynomial
noncomputable section

def boost (z : ℂ) (d : ℕ) (S : Multiset ℂ) : ℂ :=
  (d:ℂ)*z + z*(1-z)*(S.map fun r => 1/(z-r)).sum

def allowed (z : ℂ) : Prop := 0 ≤ z.re ∨ z.im ≠ 0

lemma different {z r : ℂ} (hz : allowed z) (h : r.re < 0 ∧ r.im = 0) : z ≠ r := by
  rintro rfl
  exact hz.elim (not_le_of_gt h.1) (fun e => e h.2)

lemma boost_cons (z r : ℂ) (d : ℕ) (S : Multiset ℂ) (e : z ≠ r) :
    boost z (d+1) (r ::ₘ S) = boost z d S + z * (1-r) / (z-r) := by
  simp only [boost, Nat.cast_add, Nat.cast_one, Multiset.map_cons, Multiset.sum_cons]
  have h := sub_ne_zero.mpr e
  field_simp
  ring

lemma boost_re {z : ℂ} (hz : 0 ≤ z.re) (d : ℕ) (S : Multiset ℂ)
    (hd : S.card < d) (hr : ∀ r ∈ S, r.re < 0 ∧ r.im = 0) :
    z.re ≤ (boost z d S).re := by
  induction S using Multiset.induction_on generalizing d with
  | empty =>
    have db : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
    simpa [boost] using (le_mul_of_one_le_left hz db)
  | cons r S ih =>
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨h,h'⟩ := hr r (by simp)
      have le := ih d (by simpa using hd) (fun p hp => hr p (by simp [hp]))
      rw [boost_cons z r d S (different (.inl hz) ⟨h,h'⟩), Complex.add_re]
      refine le.trans (le_add_of_nonneg_right ?_)
      simp [Complex.div_re,Complex.mul_re,Complex.mul_im,h']
      have p0 : 0 ≤ 1-r.re := by linarith
      have p1 : 0 ≤ z.re-r.re := by linarith
      rw [← add_div]
      apply div_nonneg _ (Complex.normSq_nonneg _)
      nlinarith [mul_nonneg (mul_nonneg hz p0) p1, mul_nonneg (sq_nonneg z.im) p0]

lemma boost_im {z : ℂ} (hz : z.im ≠ 0) (d : ℕ) (S : Multiset ℂ)
    (hd : S.card < d) (hr : ∀ r ∈ S, r.re < 0 ∧ r.im = 0) :
    0 < (boost z d S).im * z.im := by
  induction S using Multiset.induction_on generalizing d with
  | empty =>
    have db : (0:ℝ) < d := by exact_mod_cast (show 0 < d from hd)
    simpa [boost,mul_assoc,sq] using mul_pos db (sq_pos_of_ne_zero hz)
  | cons r S ih =>
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨h,h'⟩ := hr r (by simp)
      have le := ih d (by simpa using hd) (fun p hp => hr p (by simp [hp]))
      rw [boost_cons z r d S (different (.inr hz) ⟨h,h'⟩), Complex.add_im, add_mul]
      refine add_pos_of_pos_of_nonneg le ?_
      simp [Complex.div_im, Complex.mul_re, Complex.mul_im,h']
      rw [← sub_div, div_mul_eq_mul_div]
      apply div_nonneg _ (Complex.normSq_nonneg _)
      nlinarith [mul_nonneg (sq_nonneg z.im)
        (mul_nonneg (show 0 ≤ -r.re by linarith) (show 0 ≤ 1-r.re by linarith))]

end
end Granvik

namespace Granvik
open Polynomial
noncomputable section

def inc (P : ℚ[X]) (a d : ℕ) : ℚ[X] :=
  P + C (a:ℚ)⁻¹ * X * (C (d:ℚ) * P + (1-X)*derivative P)

lemma inc_eval {K : Type} [Field K] [Algebra ℚ K] (P : ℚ[X]) (z : K) (a d : ℕ) :
    aeval z (inc P a d) =
    aeval z P + (a:K)⁻¹*z*((d:K)*aeval z P + (1-z)*aeval z (derivative P)) := by
  simp [inc]

def regular (P : ℚ[X]) : Prop := ∀ z : ℂ, allowed z → aeval z P ≠ 0

lemma reg_one : regular 1 := by intro z _; simp

def allNeg (P : ℚ[X]) (S : Multiset ℂ) : Prop :=
  S = (P.map (algebraMap ℚ ℂ)).roots ∧ ∀ r ∈ S, r.re < 0 ∧ r.im = 0

lemma reg_neg {P : ℚ[X]} (h : regular P) :
    allNeg P (P.map (algebraMap ℚ ℂ)).roots := by
  refine ⟨rfl, ?_⟩
  intro r hr
  have hn : P.map (algebraMap ℚ ℂ) ≠ 0 := by
    intro hz
    apply h 0 (Or.inl (by simp))
    rw [← eval_map_algebraMap, hz, eval_zero]
  have e : aeval r P = 0 := by
    rw [← eval_map_algebraMap]
    exact (mem_roots hn).mp hr
  have nh : ¬ allowed r := fun hx => h r hx e
  simpa [allowed, not_or] using nh

lemma inc_eq (P : ℚ[X]) (z : ℂ) (a d : ℕ) (ha : 0<a) (hz : aeval z P ≠ 0) :
    aeval z (inc P a d) =
      aeval z P * (1 + boost z d (P.map (algebraMap ℚ ℂ)).roots / (a:ℂ)) := by
  rw [inc_eval, boost, ← (IsAlgClosed.splits _).eval_derivative_div_eval_of_ne_zero
    (show (P.map (algebraMap ℚ ℂ)).eval z ≠ 0 by rwa [eval_map_algebraMap]),
    derivative_map, eval_map_algebraMap, eval_map_algebraMap]
  have ha0 : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp

lemma degree_inc (P : ℚ[X]) (a d : ℕ) : (inc P a d).natDegree ≤ P.natDegree+1 := by
  have e : ((1-X)*derivative P).natDegree ≤ P.natDegree := by
    by_cases h : P.natDegree=0
    · rw [eq_C_of_natDegree_eq_zero h]
      simp
    refine natDegree_mul_le.trans ?_
    have f := natDegree_derivative_le P
    have e : (1-X : ℚ[X]).natDegree ≤ 1 := by
      exact (natDegree_sub_le _ _).trans (by simp)
    omega
  unfold inc
  refine (natDegree_add_le _ _).trans (max_le (by omega) ?_)
  refine natDegree_mul_le.trans ?_
  have b : (C (a:ℚ)⁻¹ * X).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
  have c : (C (d:ℚ) * P + (1-X)*derivative P).natDegree ≤ P.natDegree :=
    (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp)) e)
  omega

lemma inc_reg {P : ℚ[X]} {a d : ℕ} (ha : 0<a) (hd : P.natDegree < d)
    (hp : regular P) : regular (inc P a d) := by
  intro z hz
  rw [inc_eq _ _ _ _ ha (hp _ hz)]
  have hdeg : (P.map (algebraMap ℚ ℂ)).roots.card < d := by
    rwa [← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]
  apply mul_ne_zero (hp _ hz)
  intro h
  rcases hz with hg|hg
  · have h0 := boost_re hg d _ hdeg (reg_neg hp).2
    have h1 := div_nonneg (hg.trans h0) (show (0:ℝ) ≤ a by positivity)
    have e := congrArg Complex.re h
    simp only [Complex.add_re,Complex.one_re,Complex.div_natCast_re,Complex.zero_re] at e
    linarith
  · have h0 := boost_im hg d _ hdeg (reg_neg hp).2
    have e := congrArg Complex.im h
    have ha0 : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    simp only [Complex.add_im, Complex.one_im, Complex.div_natCast_im, Complex.zero_im,
      zero_add, div_eq_zero_iff, ha0, or_false] at e
    rw [e,zero_mul] at h0
    exact lt_irrefl _ h0

lemma inc_grows {P : ℚ[X]} {a d : ℕ} (ha : 0<a) (hd : P.natDegree < d)
    (hp : regular P) (z : ℂ) (hz : 0<z.re) :
    ‖aeval z P‖ < ‖aeval z (inc P a d)‖ := by
  have ne := hp z (Or.inl hz.le)
  rw [inc_eq _ _ _ _ ha ne, norm_mul]
  apply lt_mul_of_one_lt_right (norm_pos_iff.mpr ne)
  have hdeg : (P.map (algebraMap ℚ ℂ)).roots.card < d := by
    rwa [← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]
  refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
  rw [Complex.add_re, Complex.one_re, Complex.div_natCast_re]
  exact lt_add_of_pos_right _ (div_pos (hz.trans_le (boost_re hz.le d _ hdeg (reg_neg hp).2))
    (by positivity))

end
end Granvik

namespace Granvik

open DivisorSpectrum DivisorChains Polynomial Filter Topology
noncomputable section

def series (s : Multiset ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (count s k:ℝ)*x^k

set_option maxHeartbeats 1600000 in
theorem abs_summable (s : Multiset ℕ) {x : ℝ} (hx : 0<x) (hx' : x<1) :
    Summable (fun k => (count s k:ℝ)*x^k) := by
  obtain ⟨C,d,b⟩ := polynomial_bound s
  have big : (fun k : ℕ => ((count s k):ℝ)) =O[atTop] (fun k : ℕ => ((k^d:ℕ):ℝ)) := by
    apply Asymptotics.IsBigO.of_bound (C:ℝ)
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp only [Real.norm_eq_abs, Nat.abs_cast]
    exact_mod_cast b k hk
  exact (summable_norm_mul_geometric_of_norm_lt_one (k:=d) (u:=fun k => count s k)
    (by simpa [Real.norm_eq_abs,abs_of_pos hx] using hx') big).of_norm

lemma next_count (s : Multiset ℕ) (a k : ℕ) :
    ((a:ℝ)+1)*count ((a+1) ::ₘ s) k =
      ((a:ℝ)+1+k)*count (a ::ₘ s) k := by
  have e := Nat.choose_mul_succ_eq (a+k) k
  rw [show a+k+1-k = a+1 by omega, show a+k+1=a+1+k by omega] at e
  simp only [count, Multiset.map_cons, Multiset.prod_cons]
  exact_mod_cast (show (a+1)*(((a+1+k).choose k)*(count s k)) =
    (a+1+k)*(((a+k).choose k)*(count s k)) by
      rw [← mul_assoc,← mul_assoc,Nat.mul_comm (a+1),← e,Nat.mul_comm _ (a+1+k)])

def term (s : Multiset ℕ) (a k : ℕ) (x : ℝ) : ℝ :=
  (count (a ::ₘ s) k:ℝ) * ((k:ℝ) * x^(k-1))

lemma term_mul (s : Multiset ℕ) (a k : ℕ) (x : ℝ) :
    x * term s a k x = ((a:ℝ)+1) *
      ((count ((a+1) ::ₘ s) k:ℝ)*x^k - (count (a ::ₘ s) k:ℝ)*x^k) := by
  have e := next_count s a k
  unfold term
  have ex : x*((k:ℝ)*x^(k-1)) = (k:ℝ)*x^k := by
    cases k with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel,pow_succ]; ring
  linear_combination (count (a ::ₘ s) k:ℝ)*ex - x^k*e

lemma diff_sum (s : Multiset ℕ) (a : ℕ) {x : ℝ} (hx : 0<x) (hx' : x<1) :
    Summable fun k => term s a k x := by
  have s1 := abs_summable ((a+1)::ₘ s) hx hx'
  have s0 := abs_summable (a::ₘ s) hx hx'
  apply (((s1.sub s0).mul_left ((a:ℝ)+1)).mul_left x⁻¹).congr
  intro k
  simp only [← term_mul, inv_mul_cancel_left₀ hx.ne']

lemma power_deriv (s : Multiset ℕ) (a : ℕ) {x : ℝ} (hx : 0<x) (hx' : x<1) :
    HasDerivAt (series (a ::ₘ s)) (∑' k : ℕ, term s a k x) x := by
  obtain ⟨r,r0,r1⟩ := exists_between hx'
  have rr := hx.trans r0
  refine hasDerivAt_tsum_of_isPreconnected
    (g:=fun k : ℕ => fun y : ℝ => (count (a ::ₘ s) k:ℝ) * y^k)
    (g':=term s a) (t:=Set.Ioo 0 r)
    (diff_sum s a rr r1) isOpen_Ioo isPreconnected_Ioo ?_ ?_
    (show x ∈ Set.Ioo 0 r from ⟨hx,r0⟩)
    (abs_summable (a ::ₘ s) hx hx') ⟨hx,r0⟩
  · intro k y _
    exact (hasDerivAt_pow k y).const_mul _
  · intro k y hy
    have y0 := hy.1
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold term; positivity)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ y0.le hy.2.le _) (by positivity)) (by positivity)

lemma next_series (s : Multiset ℕ) (a : ℕ) {x : ℝ} (hx : 0<x) (hx' : x<1) :
    ((a:ℝ)+1) * (series ((a+1) ::ₘ s) x - series (a ::ₘ s) x) =
      x * deriv (series (a ::ₘ s)) x := by
  rw [(power_deriv s a hx hx').deriv, ← tsum_mul_left]
  unfold series
  rw [← (abs_summable ((a+1) ::ₘ s) hx hx').tsum_sub (abs_summable (a ::ₘ s) hx hx'), ← tsum_mul_left]
  exact tsum_congr (fun k => (term_mul s a k x).symm)

end
end Granvik

namespace Granvik
open Polynomial Filter Topology DivisorSpectrum
noncomputable section

def model (s : Multiset ℕ) (P : ℚ[X]) : Prop :=
  ∀ x : ℝ, 0<x → x<1 → series s x * (1-x)^(s.sum+1) = aeval x P

lemma model_zero : model 0 1 := by
  intro x hx hu
  have h := tsum_geometric_of_lt_one hx.le hu
  simp [series, count, h, sub_ne_zero.mpr hu.ne']

lemma series_zero (s : Multiset ℕ) (x : ℝ) : series (0 ::ₘ s) x = series s x := by
  simp [series,count]

lemma model_zero_insert {s : Multiset ℕ} {P : ℚ[X]} (h : model s P) : model (0 ::ₘ s) P := by
  intro x hx ht
  simpa only [series_zero,Multiset.sum_cons,zero_add] using h x hx ht

lemma model_diff {s : Multiset ℕ} {P : ℚ[X]} (h : model s P) {x : ℝ} (hx : 0<x)
    (ht : x<1) (hd : DifferentiableAt ℝ (series s) x) :
    deriv (series s) x * (1-x)^(s.sum+1) +
      series s x * (((s.sum:ℝ)+1)*(1-x)^s.sum*(-1)) = aeval x (derivative P) := by
  have he : (fun y : ℝ => series s y * (1-y)^(s.sum+1)) =ᶠ[𝓝 x]
      (fun y => aeval y P) := by
    filter_upwards [Ioo_mem_nhds hx ht] with y hy
    exact h y hy.1 hy.2
  have hb := ((hasDerivAt_id' x).const_sub 1).pow (s.sum+1)
  have hc := (hd.hasDerivAt.mul hb).congr_of_eventuallyEq he.symm
  simpa only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,Pi.pow_apply] using hc.unique (P.hasDerivAt_aeval x)

lemma step_eq {A B x a m p q D S : ℝ} (ha : 0<a)
    (eq1 : a*(B-A)=x*D) (eq2 : A*(1-x)*S=p)
    (eq3 : D*(1-x)*S+A*((a+m)*S*(-1))=q) :
    B*(1-x)*((1-x)*S)=p+a⁻¹*x*(m*p+(1-x)*q) := by
  field_simp
  linear_combination (1-x)^2*S * eq1 + (a+x*m) * eq2 + x*(1-x) * eq3

set_option maxHeartbeats 1600000 in
theorem model_step {s : Multiset ℕ} {a : ℕ} {P : ℚ[X]} (h : model (a ::ₘ s) P) :
    model ((a+1) ::ₘ s) (inc P (a+1) s.sum) := by
  intro x hx ht
  have f := h x hx ht
  have g := model_diff h hx ht (power_deriv s a hx ht).differentiableAt
  have j := next_series s a hx ht
  rw [inc_eval,Nat.cast_add,Nat.cast_one,Multiset.sum_cons,show a+1+s.sum+1 = (a+s.sum+1)+1 by omega,
    pow_succ, pow_succ (1-x) (a+s.sum)]
  simp only [Multiset.sum_cons,Nat.cast_add] at f g
  have r := step_eq (a:=(a:ℝ)+1) (m:=s.sum) (p:=aeval x P) (q:=aeval x (derivative P))
    (S:=(1-x)^(a+s.sum)) (by positivity) j
    (by rw [← f, pow_succ]; ring)
    (by rw [← g, pow_succ]; ring)
  rw [←r]
  ring

lemma model_single (e : ℕ) : model {e} 1 := by
  induction e with
  | zero => exact model_zero_insert model_zero
  | succ e ih =>
    have h := model_step (s:=0) (a:=e) ih
    simpa [inc] using h

end
end Granvik

namespace Granvik
open Polynomial IntermediateField NumberField
noncomputable section

/-- A prime-power reciprocal radius at exponent above two is integral. -/
lemma prime_int {K : Type} [Field K] {u : K} {a : ℕ} (ha : 2 < a)
    (hu : (1-u)^a=u^2) : IsIntegral ℤ u := by
  let q : ℤ[X] := (X-1)^a - C ((-1:ℤ)^a)*X^2
  refine ⟨q, ?_, ?_⟩
  · apply (show Monic ((X-1:ℤ[X])^a) from
      (show Monic (X-1:ℤ[X]) by simpa using monic_X_sub_C (1:ℤ)).pow a).sub_of_left
    have h := natDegree_mul_le (p := C ((-1:ℤ)^a)) (q:=(X:ℤ[X])^2)
    apply degree_lt_degree
    have n : natDegree (X - 1 : ℤ[X]) = 1 := by simpa using natDegree_X_sub_C (1:ℤ)
    exact lt_of_le_of_lt h (by simpa [natDegree_pow,n] using ha)
  · change aeval u q = 0
    simp only [q,map_sub,map_mul,map_one,map_pow,aeval_X,map_neg]
    rw [show u-1=(-1)*(1-u) by ring, mul_pow, hu, sub_self]

lemma conjugate {t : ℝ} {a D : ℕ} (ha : 2 < a) (ht : 0<t) (P : ℚ[X])
    (he : (1-t)^a=t^2) (hf : (1-t)^D=t^2*aeval t P) :
    ∃ z : ℂ, 1 ≤ ‖z‖ ∧ (1-z)^a=z^2 ∧ (1-z)^D=z^2*aeval z P := by
  let F := ℚ⟮t⟯
  let u : F := ⟨t, mem_adjoin_simple_self ℚ t⟩
  have eu : F.val u = t := rfl
  have tu : u ≠ 0 := fun h => ht.ne' (by rw [← eu,h,map_zero])
  have he' : (1-u)^a=u^2 := by
    apply (show Function.Injective F.val from F.val.injective)
    rw [map_pow,map_sub,map_one,map_pow,eu,he]
  have hf' : (1-u)^D=u^2*aeval u P := by
    apply (show Function.Injective F.val from F.val.injective)
    rw [map_pow,map_mul,map_pow,map_sub,map_one,← aeval_algHom_apply,eu,hf]
  have hQ : IsIntegral ℚ t := (prime_int ha he).tower_top
  let : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hQ
  let : NumberField F := NumberField.mk
  have hZ := prime_int ha he'
  obtain ⟨σ,hσ⟩ : ∃ σ : F →+* ℂ, 1 ≤ ‖σ u‖ := by
    apply NumberField.exists_conjugate_one_le_norm (K:=F) (α:=⟨u,hZ⟩)
    intro h
    apply tu
    exact congrArg (fun w : 𝓞 F => (w:F)) h
  refine ⟨σ u,hσ, ?_, ?_⟩
  · simpa only [map_pow,map_sub,map_one] using congrArg σ he'
  · have h := congrArg σ.toRatAlgHom hf'
    rw [map_pow,map_mul,map_pow,map_sub,map_one,← aeval_algHom_apply] at h
    exact h

lemma off_axis {z : ℂ} {a : ℕ} (ha : 2 < a) (hz : 1 ≤ ‖z‖)
    (he : (1-z)^a=z^2) : 1 ≤ ‖1-z‖ ∧ 0<z.re := by
  have h := congrArg norm he
  rw [norm_pow,norm_pow] at h
  have hu : 1 ≤ ‖1-z‖ := by
    by_contra! hu
    have v := pow_lt_one₀ (norm_nonneg _) hu (show a≠0 by omega)
    exact (v.not_ge (h.symm ▸ one_le_pow₀ hz : 1 ≤ ‖1-z‖^a))
  have h2 : ‖1-z‖^2 ≤ ‖z‖^2 := (pow_le_pow_right₀ hu ha.le).trans_eq h
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_sub] at h2
  simp at h2
  exact ⟨hu, by linarith⟩

def expanding (P : ℚ[X]) : Prop := ∀ z : ℂ, 0 < z.re → 1 < ‖aeval z P‖

theorem exclusion {t : ℝ} {a D : ℕ} (hD : 2 ≤ D)
    (ht : 0<t) (h1 : t<1) (P : ℚ[X]) (hp : expanding P)
    (he : (1-t)^a=t^2) (hf : (1-t)^D=t^2*aeval t P) : False := by
  have h0 := sub_pos.mpr h1
  have hr := hp (t:ℂ) ht
  have er : aeval (t:ℂ) P = (↑(aeval t P):ℂ) :=
    aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) t P
  rw [er,Complex.norm_real] at hr
  have hn := congrArg norm hf
  rw [norm_pow,norm_mul,norm_pow, Real.norm_of_nonneg h0.le,Real.norm_of_nonneg ht.le] at hn
  have hda : D<a := by
    by_contra! ge
    have hl := pow_le_pow_of_le_one h0.le (show 1-t≤1 by linarith) ge
    rw [he,hn] at hl
    exact (lt_mul_of_one_lt_right (sq_pos_of_pos ht) hr).not_ge hl
  obtain ⟨z,hz,he',hfz⟩ := conjugate (hD.trans_lt hda) ht P he hf
  obtain ⟨hu,hrz⟩ := off_axis (hD.trans_lt hda) hz he'
  have el := congrArg norm he'
  have ef := congrArg norm hfz
  rw [norm_pow,norm_pow] at el
  rw [norm_pow,norm_mul,norm_pow] at ef
  have hd := pow_le_pow_right₀ hu hda.le
  rw [el,ef] at hd
  exact (lt_mul_of_one_lt_right (by nlinarith [hz] : 0<‖z‖^2) (hp z hrz)).not_ge hd

end
end Granvik

namespace Granvik
open Polynomial DivisorSpectrum
noncomputable section

/-- Insert an additional part one unit at a time, keeping the original
largest part in front. -/
theorem insert_part {m : ℕ} {s : Multiset ℕ} {P : ℚ[X]} (h : model (m ::ₘ s) P)
    (reg : regular P) (deg : P.natDegree ≤ s.sum)
    (base : ∀ z : ℂ, 0<z.re → 1 ≤ ‖aeval z P‖)
    (e : ℕ) (he : e ≤ m) :
    ∃ Q : ℚ[X], model (e ::ₘ m ::ₘ s) Q ∧ regular Q ∧ Q.natDegree ≤ e+s.sum ∧
      (∀ z : ℂ, 0<z.re → 1 ≤ ‖aeval z Q‖) ∧ (0<e → expanding Q) := by
  induction e with
  | zero =>
    exact ⟨P,model_zero_insert h,reg,by simpa,base,fun hn => False.elim (by omega)⟩
  | succ e ih =>
    obtain ⟨Q,bq,rq,dq,hq,_⟩ := ih (by omega)
    have hd : Q.natDegree < (m ::ₘ s).sum := by rw [Multiset.sum_cons]; omega
    have G : expanding (inc Q (e+1) (m ::ₘ s).sum) :=
      fun z hz => (hq z hz).trans_lt (inc_grows (Nat.succ_pos _) hd rq z hz)
    refine ⟨_,model_step bq,inc_reg (Nat.succ_pos _) hd rq, ?_,
      fun z hz => (G z hz).le, fun _ => G⟩
    exact (degree_inc _ _ _).trans (by omega)

theorem by_parts (m : ℕ) (s : Multiset ℕ) (bound : ∀ e ∈ s, 0 < e ∧ e ≤ m) :
    ∃ Q : ℚ[X], model (m ::ₘ s) Q ∧ regular Q ∧ Q.natDegree ≤ s.sum ∧
      (∀ z : ℂ, 0<z.re → 1 ≤ ‖aeval z Q‖) ∧ (s ≠ 0 → expanding Q) := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨1,model_single m,reg_one,by simp,?_,by simp⟩
    intro z hz
    simp
  | cons a s ih =>
    obtain ⟨ha,ham⟩ := bound a (by simp)
    obtain ⟨P,hp,rp,dp,bp,_⟩ := ih (fun e he => bound e (by simp [he]))
    obtain ⟨Q,hq,rq,dq,bq,gq⟩ := insert_part hp rp dp bp a ham
    rw [Multiset.cons_swap m a, Multiset.sum_cons]
    exact ⟨Q,hq,rq,dq,bq,fun _ => gq ha⟩

lemma sig_pos {n e : ℕ} (he : e ∈ sig n) : 0 < e := by
  obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp he
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))

lemma sig_pure {n : ℕ} (hp : IsPrimePow n) : ∃ a : ℕ, sig n = {a} := by
  rw [← Multiset.card_eq_one]
  unfold sig
  rw [Multiset.card_map]
  exact isPrimePow_iff_card_primeFactors_eq_one.mp hp

lemma sig_mixed {n : ℕ} (hn : 1<n) (hp : ¬IsPrimePow n) :
    2 ≤ (sig n).sum ∧ ∃ Q : ℚ[X], model (sig n) Q ∧ expanding Q := by
  have two : 1 < (sig n).card := by
    unfold sig
    rw [Multiset.card_map]
    exact Finset.one_lt_card_iff_nontrivial.mpr ((Nat.not_isPrimePow_iff_nontrivial_of_two_le hn).mp hp)
  obtain ⟨k,hk⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0<(sig n).card by omega)
  obtain ⟨m,hm,hi⟩ := (sig n).toFinset.exists_max_image id ⟨k, Multiset.mem_toFinset.mpr hk⟩
  have mm := Multiset.mem_toFinset.mp hm
  obtain ⟨s,es⟩ := Multiset.exists_cons_of_mem mm
  have bs : ∀ e ∈ s, 0 < e ∧ e ≤ m := by
    intro e he
    have v : e ∈ sig n := es.symm ▸ Multiset.mem_cons_of_mem he
    exact ⟨sig_pos v, hi e (Multiset.mem_toFinset.mpr v)⟩
  rw [es]
  rw [es,Multiset.card_cons] at two
  have count : 0 < s.card := by omega
  obtain ⟨w,hw⟩ := Multiset.card_pos_iff_exists_mem.mp count
  have vs := (bs w hw).1
  have vm := sig_pos mm
  obtain ⟨P,hP,_,_,_,gP⟩ := by_parts m s bs
  refine ⟨?_,P,hP,gP (by intro e; simp [e] at count)⟩
  obtain ⟨u,hu⟩ := Multiset.exists_cons_of_mem hw
  rw [hu,Multiset.sum_cons,Multiset.sum_cons]
  omega

end
end Granvik

namespace Granvik
open DivisorSpectrum DivisorChains Polynomial ArithmeticFunction
open scoped zeta NNReal ENNReal
noncomputable section

lemma radius_first : OMA.S_oeis_a275345.b 1 = 1 := DivisorChains.radius_one

lemma W_series {n : ℕ} (hn : 1<n) {x : ℝ} (hx : 0<x) (hu : x<1) :
    W n x = x * series (sig n) x := by
  have hn' := Nat.zero_lt_of_lt hn
  unfold W series
  rw [(summable_counts hn' hx hu).tsum_eq_zero_add,← tsum_mul_left]
  simp only [pow_zero,one_apply,if_neg hn.ne',Nat.cast_zero,zero_mul,zero_add]
  apply tsum_congr
  intro k
  rw [zeta_power n hn'.ne',pow_succ]
  ring

lemma inverse_radius {n : ℕ} (hn : 1<n) :
    let x := (OMA.S_oeis_a275345.b n)⁻¹
    0<x ∧ x<1 ∧ (1-x) * series (sig n) x * x^2 = 1 := by
  obtain ⟨r,hr,he⟩ := root_exists hn
  change let x := (spectralRadius ℂ (DivisorChains.B n)).toReal⁻¹
         0<x ∧ x<1 ∧ (1-x)*series (sig n) x*x^2 = 1
  rw [real_radius hn hr he,ENNReal.toReal_ofReal (by positivity)]
  let x := (1+r⁻¹)⁻¹
  have hx : 0<x := by unfold x; positivity
  have hu : x<1 := inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ (by positivity))
  refine ⟨hx,hu,?_⟩
  have h := factorization_transform (Nat.zero_lt_of_lt hn) hx hu
  have hb : 1+r⁻¹ = x⁻¹ := by simp [x]
  have hs : x/(1-x) = r := by
    apply (div_eq_iff (by linarith : 1-x ≠ 0)).mpr
    unfold x
    field_simp
    ring
  rw [hs, he, hb,W_series hn hx hu] at h
  change (1-x)*series (sig n) x*x^2=1
  calc
    _ = (1-x)*(x*series (sig n) x)*x := by ring
    _ = 1 := by rw [← h, inv_mul_cancel₀ hx.ne']

lemma radius_polynomial {n : ℕ} (hn : 1<n) {P : ℚ[X]} (h : model (sig n) P) :
    let t := (OMA.S_oeis_a275345.b n)⁻¹
    (1-t)^(sig n).sum = t^2 * aeval t P := by
  obtain ⟨hx,hu,hs⟩ := inverse_radius hn
  dsimp only
  rw [← h _ hx hu,pow_succ]
  linear_combination -(1-(OMA.S_oeis_a275345.b n)⁻¹)^(sig n).sum*hs

end
end Granvik

namespace Granvik
open Polynomial DivisorSpectrum OMA.S_oeis_a275345

/-- A prime power cannot share the maximal eigenvalue modulus
with a positive integer which is not a prime power. -/
theorem prime_mixed (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hp : IsPrimePow m) (hq : ¬ IsPrimePow n) : b m ≠ b n := by
  intro e
  have hm' : 1 < m := by
    by_contra! h
    have f : m=1 := by omega
    rw [f] at hp
    exact not_isPrimePow_one hp
  obtain ⟨hx,hu,_⟩ := inverse_radius hm'
  have hn' : 1 < n := by
    by_contra! h
    have f : n=1 := by omega
    rw [e,f,radius_first,inv_one] at hu
    exact lt_irrefl _ hu
  obtain ⟨a,hs⟩ := sig_pure hp
  have ht : model (sig m) 1 := hs.symm ▸ model_single a
  have he := radius_polynomial hm' ht
  simp only [map_one,mul_one] at he
  obtain ⟨hD,P,hP,hg⟩ := sig_mixed hn' hq
  have hf := radius_polynomial hn' hP
  rw [← e] at hf
  exact exclusion hD hx hu P hg he hf


end Granvik

theorem OMA.solution : OMA.R_oeis_a275345_R3_H1_R1.H1 := Granvik.prime_mixed
