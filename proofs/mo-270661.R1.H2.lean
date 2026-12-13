import OMAReductions.R_mo_270661_R1
import Mathlib

-- Credit: @JinhyeokYun

/- Exact Parseval identities for a finite family of complex numbers on
the unit circle with zero moments in the relevant range. -/
namespace SpectralMean
open Finset ComplexConjugate

def S (z : ℕ → ℂ) (L r : ℕ) : ℂ := ∑ i ∈ range L, (z r)^i

def pair (M : ℕ) (f g : ℕ → ℂ) : ℂ := ∑ r ∈ range M, f r * conj (g r)
def wave (z : ℕ → ℂ) (i : ℕ) : ℕ → ℂ := fun r => z r ^ i
def block (z : ℕ → ℂ) (L a : ℕ) : ℕ → ℂ :=
  fun r => ∑ j ∈ range L, wave z (a+j) r
def square (z : ℕ → ℂ) (L : ℕ) : ℕ → ℂ := fun r => (S z L r)^2

variable {M L : ℕ} {z : ℕ → ℂ}

lemma swap (M : ℕ) (f g : ℕ → ℂ) : pair M g f = conj (pair M f g) := by
  simp [pair, map_sum, mul_comm]

lemma block_eq (z : ℕ → ℂ) (L a r : ℕ) : block z L a r = z r ^ a * S z L r := by
  simp [block,wave,S,pow_add,mul_sum]

lemma left_block (M : ℕ) (z : ℕ → ℂ) (L a : ℕ) (f : ℕ → ℂ) :
    pair M (block z L a) f = ∑ i ∈ range L,pair M (wave z (a+i)) f := by
  simp only [pair,block,sum_mul]
  rw [sum_comm]

lemma left_square (M : ℕ) (z : ℕ → ℂ) (L : ℕ) (f : ℕ → ℂ) :
    pair M (square z L) f = ∑ i ∈ range L,pair M (block z L i) f := by
  unfold pair
  rw [sum_comm (s:=range L)]
  apply sum_congr rfl
  intro r _
  simp only [block_eq, ←sum_mul, square, sq]
  rfl

lemma ortho (unit : ∀ r < M, ‖z r‖ = 1)
    (mom : ∀ k, 1 ≤ k → k < 2*L → (∑ r ∈ range M,z r ^ k) = 0)
    {i j : ℕ} (hi : i < 2*L) (hj : j < 2*L) :
    pair M (wave z i) (wave z j) = if i=j then (M:ℂ) else 0 := by
  have lower (a b : ℕ) (le : b ≤ a) (ha : a < 2*L) :
      pair M (wave z a) (wave z b) = if a=b then (M:ℂ) else 0 := by
    have eq : pair M (wave z a) (wave z b) = ∑ r ∈ range M, z r^(a-b) := by
      apply sum_congr rfl
      intro r hr
      have hu : z r^b * conj (z r^b) = 1 := by
        rw [Complex.mul_conj',norm_pow,unit r (mem_range.mp hr)]
        simp
      change (z r)^a * conj ((z r)^b) = (z r)^(a-b)
      conv_lhs => rw [←Nat.sub_add_cancel le,pow_add,mul_assoc,hu,mul_one]
    rw [eq]
    split_ifs with h
    · subst a; simp
    exact mom (a-b) (by omega) (by omega)
  rcases le_total j i with h | h
  · exact lower i j h hi
  rw [swap,lower j i h hj]
  by_cases eq : i=j
  · rw [if_pos eq.symm,if_pos eq]; simp
  rw [if_neg (Ne.symm eq),if_neg eq,map_zero]

lemma coef (unit : ∀ r < M, ‖z r‖ = 1)
    (mom : ∀ k, 1 ≤ k → k < 2*L → (∑ r ∈ range M,z r ^ k) = 0)
    {i a n : ℕ} (hi : i<2*L) (ha : a+n ≤ 2*L) :
    pair M (wave z i) (block z n a) =
      if a ≤ i ∧ i < a+n then (M:ℂ) else 0 := by
  rw [swap,left_block]
  by_cases h : a ≤ i ∧ i < a+n
  · rw [if_pos h,sum_eq_single (i-a)]
    · rw [ortho unit mom (by omega) hi,if_pos (by omega)]
      simp
    · intro j hj ne
      have := mem_range.mp hj
      rw [ortho unit mom (by omega) hi,if_neg (by omega)]
    · intro m; exact (m (mem_range.mpr (by omega))).elim
  rw [if_neg h, sum_eq_zero, map_zero]
  intro j hj
  have := mem_range.mp hj
  rw [ortho unit mom (by omega) hi,if_neg (by omega)]

lemma overlap (unit : ∀ r < M, ‖z r‖ = 1)
    (mom : ∀ k, 1 ≤ k → k < 2*L → (∑ r ∈ range M,z r ^ k) = 0)
    {i n : ℕ} (le : i ≤ n) (hn : n ≤ L) :
    pair M (block z n i) (block z n n) = (i:ℂ)*M := by
  rw [left_block]
  calc
    _ = ∑ j ∈ range n, if j<n-i then (0:ℂ) else M := by
      apply sum_congr rfl
      intro j hj
      have := mem_range.mp hj
      rw [coef unit mom (by omega) (by omega)]
      split_ifs <;> first | rfl | omega
    _ = _ := by
      conv_lhs => arg 1; rw [show n=(n-i)+i by omega]
      rw [sum_range_add]
      have zero : (∑ j ∈ range (n-i),if j<n-i then (0:ℂ) else M)=0 :=
        sum_eq_zero fun j h => if_pos (mem_range.mp h)
      rw [zero,zero_add]
      simp

lemma normal (unit : ∀ r < M, ‖z r‖ = 1)
    (mom : ∀ k, 1 ≤ k → k < 2*L → (∑ r ∈ range M,z r ^ k) = 0) :
    pair M (S z L) (S z L) = (L:ℂ)*M := by
  have h := overlap unit mom (le_refl L) (le_refl L)
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro r hr
  rw [block_eq,map_mul]
  have hu : z r^L * conj (z r^L) = 1 := by
    rw [Complex.mul_conj',norm_pow,unit r (mem_range.mp hr)]
    simp
  rw [mul_mul_mul_comm,hu,one_mul]

theorem diff_mean (unit : ∀ r < M, ‖z r‖ = 1)
    (mom : ∀ k, 1 ≤ k → k < 2*L → (∑ r ∈ range M,z r ^ k) = 0) :
    (∑ r ∈ range M, ‖(1-z r)*(S z L r)^2‖^2) = (M:ℝ)*(2*L) := by
  have eq (r : ℕ) : (1-z r)*(S z L r)^2 = S z L r - block z L L r := by
    have g : S z L r*(z r-1) = z r^L - 1 := geom_sum_mul _ _
    rw [block_eq]
    linear_combination - S z L r * g
  have h : pair M (S z L) (block z L L) = 0 := by
    simpa [show block z L 0 = S z L from funext fun r => by simp [block_eq]]
      using overlap unit mom (Nat.zero_le L) (le_refl L)
  have h' : pair M (block z L L) (S z L) = 0 := by rw [swap,h,map_zero]
  apply Complex.ofReal_injective
  push_cast
  simp_rw [←Complex.mul_conj',eq,map_sub,mul_sub,sub_mul,sum_sub_distrib]
  unfold pair at h h'
  have a := normal unit mom
  have b := overlap unit mom (le_refl L) (le_refl L)
  unfold pair at a b
  rw [a,h,h',b]
  ring

lemma triangle (n : ℕ) :
    (∑ i ∈ range n,(i:ℂ)) = (n:ℂ)*(n-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

lemma row (a b c : ℂ) :
    (a+2*b+c)*conj (a+2*b+c) =
      a*conj a + 4*(b*conj b) + c*conj c +
      2*(a*conj b)+2*(b*conj a)+(a*conj c)+(c*conj a)+
      2*(b*conj c)+2*(c*conj b) := by
  simp only [map_add,map_mul,map_ofNat]
  ring

lemma step (unit : ∀ r < M, ‖z r‖ = 1)
    (mom : ∀ k, 1 ≤ k → k < 2*L → (∑ r ∈ range M,z r ^ k) = 0)
    {n : ℕ} (hn : n < L) :
    pair M (square z (n+1)) (square z (n+1)) =
      pair M (square z n) (square z n) + (M:ℂ)*(2*n^2+2*n+1) := by
  have eq (r : ℕ) : square z (n+1) r =
      square z n r+2*block z n n r+wave z (2*n) r := by
    rw [square,S,sum_range_succ,block_eq,square,S,wave,two_mul n,pow_add]
    ring
  have bb := overlap unit mom (le_refl n) hn.le
  have cc : pair M (wave z (2*n)) (wave z (2*n)) = (M:ℂ) := by
    rw [ortho unit mom (by omega) (by omega),if_pos rfl]
  have ab : pair M (square z n) (block z n n) = (n:ℂ)*(n-1)/2*M := by
    rw [left_square,←triangle, sum_mul]
    exact sum_congr rfl fun _ hi => overlap unit mom (mem_range.mp hi).le hn.le
  have ba : pair M (block z n n) (square z n) = (n:ℂ)*(n-1)/2*M := by
    rw [swap,ab]
    simp [map_ofNat]
  have bc' (i : ℕ) (h : i ≤ n) : pair M (block z n i) (wave z (2*n)) = 0 := by
    rw [swap,coef unit mom (by omega) (by omega),if_neg (by omega),map_zero]
  have bc := bc' n le_rfl
  have cb : pair M (wave z (2*n)) (block z n n) = 0 := by rw [swap,bc,map_zero]
  have ac : pair M (square z n) (wave z (2*n)) = 0 := by
    rw [left_square]
    exact sum_eq_zero fun i h => bc' i (mem_range.mp h).le
  have ca : pair M (wave z (2*n)) (square z n) = 0 := by rw [swap,ac,map_zero]
  unfold pair at *
  simp only [eq,row,sum_add_distrib,←mul_sum]
  rw [bb,cc,ab,ba,ac,ca,bc,cb]
  ring

theorem fourth_mean (unit : ∀ r < M, ‖z r‖ = 1)
    (mom : ∀ k, 1 ≤ k → k < 2*L → (∑ r ∈ range M,z r ^ k) = 0) :
    (∑ r ∈ range M, ‖S z L r‖^4) = (M:ℝ)*(2*L^3+L)/3 := by
  have f (n : ℕ) (le : n ≤ L) : pair M (square z n) (square z n) =
      (M:ℂ)*(2*n^3+n)/3 := by
    induction n with
    | zero => simp [pair,square,S]
    | succ n ih =>
      rw [step unit mom (by omega),ih (by omega)]
      push_cast
      ring
  apply Complex.ofReal_injective
  push_cast
  refine Eq.trans ?_ (f L le_rfl)
  apply sum_congr rfl
  intro r _
  rw [Complex.mul_conj',square,norm_pow]
  push_cast
  ring

end SpectralMean

/- The score of the packet on the full grid of order twice its length. -/
namespace SpectralMean
open Finset

noncomputable def packet (L : ℕ) (z : ℂ) : ℝ :=
  let S := ∑ j ∈ range L, z^j
  4*‖S‖^4 - (L:ℝ)^2*‖(1-z)*S^2‖^2

noncomputable def phase (M r : ℕ) : ℂ :=
  Complex.exp (((2 * (Real.pi * (r:ℝ) / M) : ℝ) : ℂ) * Complex.I)

theorem phase_moment {M k : ℕ} (pos : 0 < M) (hk : 1 ≤ k) (hM : k < M) :
    (∑ r ∈ range M, phase M r ^ k) = 0 := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / M)
  have root : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M pos.ne'
  have ne : ζ ^ k ≠ 1 := fun h =>
    (not_le.mpr hM) (Nat.le_of_dvd hk ((root.pow_eq_one_iff_dvd k).mp h))
  have ph (r : ℕ) : phase M r = ζ^r := by
    unfold phase ζ
    rw [←Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  calc
    _ = ∑ r ∈ range M, (ζ^k)^r := by
      apply sum_congr rfl
      intro r _
      rw [ph,pow_right_comm]
    _ = 0 := by
      rw [geom_sum_eq ne, pow_right_comm, root.pow_eq_one,one_pow,sub_self,zero_div]

theorem grid (L : ℕ) (hL : 0 < L) :
    3 * (∑ r ∈ range (2*L), packet L (phase (2*L) r)) =
      (2*(L:ℝ)) * (2*(L:ℝ)^3+4*L) := by
  have unit (r : ℕ) (_ : r < 2*L) : ‖phase (2*L) r‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  have mom (k : ℕ) (a : 1 ≤ k) (b : k < 2*L) :
      (∑ r ∈ range (2*L), phase (2*L) r ^ k) = 0 :=
    phase_moment (Nat.mul_pos (by decide) hL) a b
  have p (r : ℕ) : packet L (phase (2*L) r) =
      4*‖S (phase (2*L)) L r‖^4 -
      (L:ℝ)^2*‖(1-phase (2*L) r)*(S (phase (2*L)) L r)^2‖^2 := rfl
  simp only [p,sum_sub_distrib,←mul_sum]
  rw [fourth_mean unit mom,diff_mean unit mom]
  push_cast
  ring

end SpectralMean

theorem OMA.solution : OMA.R_mo_270661_R1.H2 := SpectralMean.grid
