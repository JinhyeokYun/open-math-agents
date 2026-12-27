import OMAReductions.R_oeis_a256224_R2_H2_R2
import Mathlib

/-!
# A uniform bound after exempting two primes in A256224

Statement by @max-otc at https://oeis.org/A256224. Credit @jh005479-sudo
for R2 including the list argument of @perturbedmuffin and the
Yellowstone argument credited there. See @vavo's notes 3164128 and
3164129 for the union of demands at a prefix. We use our H1 sieve and
H2 single-charge argument from PR 383051, with sources below.

The new estimate holds even when the second prime varies, the number
of other primes grows and their powers grow without bound. No estimate
of the constant independent of the first prime is claimed.

The key intermediate result separates the counts for ALL primes p < q.
For odd p a sieve on finite sets of residues is sufficient. For 2 and 3
we compare the actual outputs against unused admissible sets over many
prefix lengths and bound a quadratic imbalance by rational inequalities.
This gives an eventual lower bound 167/500 on the proportion of even
terms. These are finite inequalities with vanishing errors, and do not
assume limiting frequencies or independence.

For each fixed pair the advantage pays for both large outputs and
arbitrary further prime factors with small total reciprocal sum. For
large q the one-prime estimate applies with half its budget reserved
for q. Only finitely many other constants are needed at a fixed p.

Source: https://github.com/lefttosolve2/open-math-agents/blob/e1b62f8f6e82e268ae4022e615d5e8766a0b9fe0/reductions/oeis-a256224.R2.lean
Source: https://github.com/lefttosolve2/open-math-agents/blob/55666ca6bd9e34d5793741bc33662620a6510ab2/proofs/oeis-a256224.R2.H1.R2.H1.lean
Source: https://github.com/lefttosolve2/open-math-agents/blob/55666ca6bd9e34d5793741bc33662620a6510ab2/proofs/oeis-a256224.R2.H1.R2.H2.lean
-/

namespace PrimeStream
open OMA.S_oeis_a256224
noncomputable section

theorem adm_nonempty (L : List ℕ) (hy : 2 ≤ L.getD 1 0)
    (hxy : Nat.gcd (L.getD 0 0) (L.getD 1 0) = 1) :
    {m : ℕ | m ∉ L ∧ IsPrimePow (Nat.gcd (L.getD 1 0) m) ∧
      Nat.gcd (L.getD 0 0) m = 1}.Nonempty := by
  set x := L.getD 0 0
  set y := L.getD 1 0
  obtain ⟨q, hq, hqy⟩ := Nat.exists_prime_and_dvd (show y ≠ 1 by omega)
  have hqx : ¬ q ∣ x := by
    intro hqx
    have := Nat.dvd_gcd hqx hqy
    rw [hxy] at this
    exact hq.not_dvd_one this
  set E := L.sum + 1 with hE
  refine ⟨q ^ E, ?_, ?_, ?_⟩
  · intro hmem
    have h1 := List.le_sum_of_mem hmem
    have h2 : E < q ^ E := Nat.lt_pow_self hq.one_lt
    omega
  · obtain ⟨j, hj, hjd⟩ := (Nat.dvd_prime_pow hq).mp (Nat.gcd_dvd_right y (q ^ E))
    have hj0 : 0 < j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · exfalso
        rw [h, pow_zero] at hjd
        have := Nat.dvd_gcd hqy (dvd_pow_self q (show E ≠ 0 by omega))
        rw [hjd] at this
        exact hq.not_dvd_one this
      · exact h
    rw [hjd]
    exact ⟨q, j, hq.prime, hj0, rfl⟩
  · exact Nat.Coprime.pow_right E ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqx).symm

theorem f_succ (k : ℕ) : f (k + 1) =
    sInf {m : ℕ | m ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) m) ∧
      Nat.gcd ((f k).getD 0 0) m = 1} :: f k := rfl

theorem inv (k : ℕ) : (f k).Nodup ∧ (∀ z ∈ f k, 1 ≤ z) ∧ 1 ∈ f k ∧ (f k).length = k + 3 ∧
    2 ≤ (f k).getD 0 0 ∧ 2 ≤ (f k).getD 1 0 ∧ Nat.gcd ((f k).getD 0 0) ((f k).getD 1 0) = 1 := by
  induction k with
  | zero => refine ⟨by decide, by decide, by decide, rfl, by decide, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨hnd, hpos, h1, hlen, hx, hy, hxy⟩ := ih
    have hs := Nat.sInf_mem (adm_nonempty (f k) hy hxy)
    rw [f_succ]
    set m := sInf {m : ℕ | m ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) m) ∧
      Nat.gcd ((f k).getD 0 0) m = 1} with hm
    obtain ⟨hmL, _, hmx⟩ := hs
    have hm2 : 2 ≤ m := by
      rcases Nat.lt_or_ge m 2 with h | h
      · exfalso
        interval_cases m
        · rw [Nat.gcd_zero_right] at hmx
          omega
        · exact hmL h1
      · exact h
    refine ⟨List.nodup_cons.mpr ⟨hmL, hnd⟩, ?_, List.mem_cons_of_mem _ h1, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · omega
      · exact hpos z hz
    · rw [List.length_cons, hlen]
    · simpa using hm2
    · simpa using hx
    · simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [Nat.gcd_comm]
      exact hmx

def v (i : ℕ) : ℕ := match i with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | k+3 => (f (k+1)).headD 0

def rule (x y m : ℕ) : Prop := IsPrimePow (Nat.gcd x m) ∧ y.Coprime m

def unused (n m : ℕ) : Prop := ∀ i < n, v i ≠ m

theorem history (k : ℕ) : (f k).reverse=(List.range (k+3)).map v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [f_succ,List.reverse_cons,ih,show k+1+3=(k+3)+1 by omega,(List.range_succ : List.range (k+3+1) = _),List.map_append]
    rfl

theorem original (i : ℕ) : a (i+1)=v i := by
  unfold a
  rw [history,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp;omega)]
  simp

theorem earlier (k m : ℕ) : m ∉ f k ↔ unused (k+3) m := by
  have eq : m ∈ f k ↔ ∃ i < k+3,v i=m := by
    rw [←List.mem_reverse,history,List.mem_map];simp only [List.mem_range]
  unfold unused
  rw [eq];push Not;rfl

theorem shape (k : ℕ) : ∃ l,f k=v (k+2)::v (k+1)::l := by
  induction k with
  | zero => exact ⟨[1],rfl⟩
  | succ k ih =>
    obtain ⟨l,hl⟩:=ih
    exact ⟨v (k+1)::l,by change v (k+3)::f k = v (k+3)::v (k+2)::v (k+1)::l;rw [hl]⟩

theorem greedy (k : ℕ) : (rule (v (k+1)) (v (k+2)) (v (k+3)) ∧ unused (k+3) (v (k+3))) ∧
    ∀ m,rule (v (k+1)) (v (k+2)) m → unused (k+3) m → v (k+3) ≤ m := by
  let S := {m : ℕ | m ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) m) ∧ Nat.gcd ((f k).getD 0 0) m=1}
  have h : S.Nonempty:=adm_nonempty _ (inv k).2.2.2.2.2.1 (inv k).2.2.2.2.2.2
  have eq : v (k+3)=sInf S := rfl
  have ef (m : ℕ) : m ∈ S ↔ unused (k+3) m ∧ rule (v (k+1)) (v (k+2)) m := by
    change (_ ∧ _ ∧ _) ↔ _
    rw [earlier]
    obtain ⟨l,hl⟩:=shape k
    rw [hl];rfl
  have hx := (ef _).mp (Nat.sInf_mem h)
  rw [eq]
  exact ⟨⟨hx.2,hx.1⟩,fun m r u => Nat.sInf_le ((ef _).mpr ⟨u,r⟩)⟩

theorem positive (i : ℕ) : 0<v i := by
  have h : v i ∈ f i := by rw [←List.mem_reverse,history,List.mem_map];exact ⟨i,List.mem_range.mpr (by omega),rfl⟩
  exact (inv i).2.1 _ h

theorem adjacent (i : ℕ) : (v i).Coprime (v (i+1)) := by
  rcases i with _|i
  · decide
  rcases i with _|i
  · decide
  exact (greedy i).1.1.2

theorem v_inj : Function.Injective v := by
  intro i j h
  let k:=max i j
  have nd := List.nodup_reverse.mpr (inv k).1
  rw [history,List.nodup_map_iff_inj_on List.nodup_range] at nd
  exact nd i (List.mem_range.mpr (by dsimp [k];omega)) j (List.mem_range.mpr (by dsimp [k];omega)) h

theorem multiple_rule {r x y z : ℕ} (hr : r.Prime) (hd : r ∣ x)
    (xy : x.Coprime y) (zx : z.Coprime x) (zy : z.Coprime y) : rule x y (z*r) := by
  refine ⟨?_,zy.symm.mul_right ((xy.coprime_dvd_left hd).symm)⟩
  rw [Nat.gcd_comm,Nat.gcd_mul_of_coprime_of_dvd zx hd];exact hr.isPrimePow

theorem common (k : ℕ) : ∃ r : ℕ,r.Prime ∧ r ∣ v (k+1) ∧ r ∣ v (k+3) :=
  Nat.Prime.not_coprime_iff_dvd.mp (greedy k).1.1.1.ne_one

end
end PrimeStream

namespace PrimeStream
open Finset OMA.S_oeis_a256224
noncomputable section

def scarce (N K : ℕ) : Finset ℕ :=
  (range N).filter fun j => K < v j

def touches (F : Finset ℕ) (N : ℕ) : Finset ℕ :=
  F.biUnion fun q => (range N).filter fun j => q ∣ v j

def waiting (p N : ℕ) : Finset ℕ :=
  (range N).filter fun i => p ∣ v (i+1)

def near (F : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (range N).filter fun i => i+1 ∈ touches F (N+3) ∨ i+2 ∈ touches F (N+3)

theorem touches_bound (F : Finset ℕ) (N K : ℕ) :
    (touches F N).card ≤ (scarce N K).card + ∑ q ∈ F, K / q := by
  let piece (q : ℕ) := (range N).filter fun j => v j ≤ K ∧ q ∣ v j
  have card (q : ℕ) : (piece q).card ≤ K / q := by
    rw [← Nat.card_multiples']
    apply card_le_card_of_injOn v _ v_inj.injOn
    intro i hi
    obtain ⟨_, h, e⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), (positive i).ne', e⟩
  have sub : touches F N ⊆ scarce N K ∪ F.biUnion piece := by
    intro i hi
    obtain ⟨q,hq,hj⟩ := mem_biUnion.mp hi
    obtain ⟨hN,d⟩ := mem_filter.mp hj
    rcases lt_or_ge K (v i) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hN,h⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hN,h,d⟩⟩)
  exact (card_le_card sub).trans <| (card_union_le _ _).trans <|
    Nat.add_le_add_left ((card_biUnion_le).trans (sum_le_sum fun q _ => card q)) _

theorem near_bound (F : Finset ℕ) (N : ℕ) :
    (near F N).card ≤ 2*(touches F (N+3)).card := by
  let A (d : ℕ) := (range N).filter fun i => i+d ∈ touches F (N+3)
  have b (d : ℕ) : (A d).card ≤ (touches F (N+3)).card := by
    apply card_le_card_of_injOn (fun i => i+d)
    · exact fun _ hi => (mem_filter.mp hi).2
    · exact fun _ _ _ _ h => Nat.add_right_cancel h
  have sub : near F N ⊆ A 1 ∪ A 2 := by
    intro i hi
    obtain ⟨hN,h|h⟩ := mem_filter.mp hi
    · exact mem_union_left _ (mem_filter.mpr ⟨hN,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hN,h⟩)
  rw [two_mul]
  exact (card_le_card sub).trans <| (card_union_le _ _).trans (Nat.add_le_add (b _) (b _))

theorem free_choice {m p x y : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hpm : p ∣ m) (hpx : p ∣ x) (hxy : x.Coprime y)
    (ht : ∀ q ∈ m.primeFactors.erase p, ¬ q ∣ x ∧ ¬ q ∣ y) :
    rule x y m := by
  refine ⟨isPrimePow_iff_unique_prime_dvd.mpr ⟨p,⟨hp, Nat.dvd_gcd hpx hpm⟩,?_⟩,?_⟩
  · rintro q ⟨hq,hd⟩
    by_contra hn
    have d := hd.trans (Nat.gcd_dvd_right x m)
    exact (ht q (mem_erase.mpr ⟨hn, Nat.mem_primeFactors.mpr ⟨hq,d,hm.ne'⟩⟩)).1
      (hd.trans (Nat.gcd_dvd_left x m))
  · by_contra h
    obtain ⟨q,hq,hqy,hqm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    by_cases hn : q = p
    · subst q
      have dvd := Nat.dvd_gcd hpx hqy
      rw [hxy] at dvd
      exact hp.not_dvd_one dvd
    exact (ht q (mem_erase.mpr ⟨hn, Nat.mem_primeFactors.mpr ⟨hq,hqm,hm.ne'⟩⟩)).2 hqy

/-- A common prefix must either have met m or have lost enough positions to the
other divisors of m, counted once across all the prime divisors. -/
theorem scarcity {N p m : ℕ} (hm : 0 < m) (hp : p.Prime) (hpm : p ∣ m)
    (miss : unused (N+3) m) :
    (waiting p N).card ≤ m + 2*(touches (m.primeFactors.erase p) (N+3)).card := by
  let T := m.primeFactors.erase p
  let G := waiting p N \ near T N
  have small : G.card ≤ m := by
    rw [← card_range m]
    apply card_le_card_of_injOn (fun i => v (i+3))
    · intro i hi
      obtain ⟨hw,he⟩ := mem_sdiff.mp hi
      obtain ⟨hin,hpx⟩ := mem_filter.mp hw
      have hlt := mem_range.mp hin
      have clean : ∀ q ∈ T, ¬ q ∣ v (i+1) ∧ ¬ q ∣ v (i+2) := by
        intro q hq
        constructor
        · intro d
          exact he (mem_filter.mpr ⟨hin, Or.inl (mem_biUnion.mpr
            ⟨q,hq,mem_filter.mpr ⟨mem_range.mpr (by omega),d⟩⟩)⟩)
        · intro d
          exact he (mem_filter.mpr ⟨hin, Or.inr (mem_biUnion.mpr
            ⟨q,hq,mem_filter.mpr ⟨mem_range.mpr (by omega),d⟩⟩)⟩)
      have choice := free_choice hm hp hpm hpx (adjacent _) clean
      have upper := (greedy i).2 m choice (fun j hj => miss j (by omega))
      exact mem_range.mpr (lt_of_le_of_ne upper (miss _ (by omega)))
    · exact fun _ _ _ _ h => Nat.add_right_cancel (v_inj h)
  have sub : waiting p N ⊆ G ∪ near T N :=
    fun i hi => by
      by_cases he : i ∈ near T N
      · exact mem_union_right _ he
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,he⟩)
  exact (card_le_card sub).trans <| (card_union_le _ _).trans <|
    Nat.add_le_add small (near_bound _ _)

theorem finite_hit {m p N K : ℕ} (hm : 0 < m) (hp : p.Prime) (hpm : p ∣ m)
    (h : m + 2*((scarce (N+3) K).card + ∑ q ∈ m.primeFactors.erase p, K/q)
        < (waiting p N).card) :
    ∃ n, 1 ≤ n ∧ n ≤ N+3 ∧ a n = m := by
  by_contra! hn
  have miss : unused (N+3) m := by
    intro i hi
    rw [← original]
    exact hn _ (by omega) (by omega)
  exact (not_lt_of_ge ((scarcity hm hp hpm miss).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (touches_bound _ _ _)) _))) h

end
end PrimeStream

namespace PrimeStream
open Finset OMA.S_oeis_a256224
noncomputable section

def cost (p m : ℕ) : ℝ :=
  ∑ q ∈ m.primeFactors.erase p, (1:ℝ)/q

theorem quot_cost {p m : ℕ} (K : ℕ) :
    ((∑ q ∈ m.primeFactors.erase p, K/q : ℕ) : ℝ) ≤ K * cost p m := by
  rw [cost, mul_sum, Nat.cast_sum]
  apply sum_le_sum
  intro q hq
  have h0 := (Nat.mem_primeFactors.mp (mem_erase.mp hq).2).1.pos
  rw [← mul_div_assoc,mul_one]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < q)).mpr
  exact_mod_cast Nat.div_mul_le_self K q

/-- An explicit finite version of the linear coverage theorem under the
two counting inequalities. Only the single prefix of length N is tested. -/
theorem rate_hit {m p N A D : ℕ} (hm : 0 < m) (hp : p.Prime) (hpm : p ∣ m)
    (hd : 0 < D) (hmN : 4*D*m ≤ N)
    (wait : N ≤ D*(waiting p N).card)
    (tail : 8*D*(scarce (N+3) (A*N)).card ≤ N)
    (small : (8:ℝ)*D*A*cost p m ≤ 1) :
    ∃ n, 1 ≤ n ∧ n ≤ N+3 ∧ a n = m := by
  apply finite_hit (N := N) (K := A*N) hm hp hpm
  have totals : 8*D*(∑ q ∈ m.primeFactors.erase p, (A*N)/q) ≤ N := by
    have h := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α:=ℝ) N)
    have h' := mul_le_mul_of_nonneg_left (quot_cost (p:=p) (m:=m) (A*N))
      (by positivity : (0:ℝ) ≤ 8*D)
    rw [Nat.cast_mul] at h'
    have t : (8:ℝ)*D*((∑ q ∈ m.primeFactors.erase p, (A*N)/q : ℕ):ℝ) ≤ N := by
      linarith
    exact_mod_cast t
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (8*D))
  have hN : 0 < N := lt_of_lt_of_le (by positivity) hmN
  nlinarith

theorem linear_hit {p N₀ A D : ℕ} (hp : p.Prime) (hd : 0 < D)
    (wait : ∀ N ≥ N₀, N ≤ D*(waiting p N).card)
    (tail : ∀ N ≥ N₀, 8*D*(scarce (N+3) (A*N)).card ≤ N) :
    ∀ m : ℕ, 0 < m → p ∣ m → (8:ℝ)*D*A*cost p m ≤ 1 →
      ∃ n, 1 ≤ n ∧ n ≤ (N₀ + 4*D + 3)*m ∧ a n = m := by
  intro m hm hp' small
  let N := (N₀ + 4*D)*m
  have h₀ : N₀ ≤ N := by unfold N; nlinarith
  have hmN : 4*D*m ≤ N := Nat.mul_le_mul_right m (Nat.le_add_left _ _)
  obtain ⟨n,hn,nN,e⟩ := rate_hit hm hp hp' hd hmN (wait N h₀) (tail N h₀) small
  exact ⟨n,hn,nN.trans (by unfold N; nlinarith),e⟩

end
end PrimeStream

/-! A scale-free overlap estimate for A256224. -/
namespace PrimeStream.Packing
open Finset
noncomputable section

/-- Count pairs of demands at a prefix value, allowing repeated demand
sets. The ambient prefix may have values carrying no demands at all. -/
theorem overlap {ι α : Type*} [DecidableEq α] (P : Finset α)
    (R : Finset ι) (E : ι → Finset α) (sub : ∀ r ∈ R, E r ⊆ P) :
    (∑ r ∈ R, ((E r).card : ℝ)) ^ 2 ≤
      (P.card : ℝ) * ∑ r ∈ R, ∑ q ∈ R, ((E r ∩ E q).card : ℝ) := by
  let f (x : α) (r : ι) : ℝ := if x ∈ E r then 1 else 0
  have total : (∑ r ∈ R, ((E r).card : ℝ)) =
      ∑ x ∈ P, ∑ r ∈ R, f x r := by
    rw [sum_comm (s := P)]
    apply sum_congr rfl
    intro r hr
    have eq : P.filter (fun x => x ∈ E r) = E r := by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp fun h => sub r hr h)
    unfold f
    rw [← sum_filter, eq]
    simp
  have second : (∑ r ∈ R, ∑ q ∈ R, ((E r ∩ E q).card : ℝ)) =
      ∑ x ∈ P, (∑ r ∈ R, f x r)^2 := by
    simp_rw [sq, sum_mul_sum]
    rw [sum_comm (s := P)]
    apply sum_congr rfl
    intro r hr
    rw [sum_comm (s := P)]
    apply sum_congr rfl
    intro q hq
    have eq : P.filter (fun x => x ∈ E r ∩ E q) = E r ∩ E q := by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp fun h => sub r hr (mem_inter.mp h).1)
    have both (x : α) : f x r * f x q =
        if x ∈ E r ∩ E q then (1:ℝ) else 0 := by
      by_cases xr : x ∈ E r <;> simp [f, xr]
    simp_rw [both]
    rw [← sum_filter, eq]
    simp
  rw [total, second]
  exact sq_sum_le_card_mul_sum_sq

/-- A set of distinct positive integers, all divisible by q, and at most
T/2 has at most T/(2q) elements. -/
lemma sparse {S : Finset ℕ} {q T : ℕ} (hq : 0 < q)
    (bound : ∀ x ∈ S, 0 < x ∧ q ∣ x ∧ 2*x ≤ T) :
    2 * q * S.card ≤ T := by
  have h : S.card ≤ (Ioc 0 (T/(2*q))).card := by
    apply card_le_card_of_injOn (fun x => x/q)
    · intro x hx
      obtain ⟨pos,d,m⟩ := bound x hx
      have e := Nat.mul_div_cancel' d
      apply mem_Ioc.mpr
      constructor
      · by_contra! he
        rw [Nat.eq_zero_of_le_zero he,mul_zero] at e
        omega
      · rw [Nat.le_div_iff_mul_le (by omega : 0 < 2*q)]
        calc
          x/q*(2*q) = 2 * (q*(x/q)) := by ring
          _ ≤ T := by rwa [e]
    · intro x hx y hy h
      have d := (bound x hx).2.1
      have e := (bound y hy).2.1
      change x/q = y/q at h
      exact (Nat.mul_div_cancel' d).symm.trans ((congrArg (q*·) h).trans (Nat.mul_div_cancel' e))
  rw [Nat.card_Ioc, Nat.sub_zero, Nat.le_div_iff_mul_le (by omega : 0 < 2*q)] at h
  rwa [mul_comm]

def Demand (E : ℕ → Finset ℕ) (T : ℕ → ℕ) (P : Finset ℕ) (j r : ℕ) : Prop :=
  r.Prime ∧ E r ⊆ P ∧ T r ≤ 2*j*(E r).card ∧
    ∀ x ∈ E r, 0 < x ∧ r ∣ x ∧ 2*x ≤ r*T r

lemma second_bound {R P : Finset ℕ} {E : ℕ → Finset ℕ} {T : ℕ → ℕ} {j : ℕ}
    (hs : (∑ r ∈ R, 1/(r:ℝ)) ≤ 3/2)
    (h : ∀ r ∈ R, Demand E T P j r) (r : ℕ) (hr : r ∈ R) :
    (∑ q ∈ R, ((E r ∩ E q).card : ℝ)) ≤ 5/4 * T r := by
  obtain ⟨pr,_,_,er⟩ := h r hr
  calc
    _ ≤ ∑ q ∈ R, ((if q = r then (T r:ℝ)/2 else 0) +
          (T r:ℝ)/2 * (1/(q:ℝ))) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨pq,_,_,eq⟩ := h q hq
      split_ifs with e
      · subst q
        rw [inter_self]
        have u : 2 * (E r).card ≤ T r := by
          apply le_of_mul_le_mul_left _ pr.pos
          calc
            _ = 2*r*(E r).card := by ring
            _ ≤ r*T r := sparse pr.pos er
        have : 2 * ((E r).card:ℝ) ≤ T r := by exact_mod_cast u
        exact le_add_of_le_of_nonneg (by linarith) (by positivity)
      · have u : 2*q*(E r ∩ E q).card ≤ T r := by
          apply le_of_mul_le_mul_left _ pr.pos
          calc
            _ = 2*(r*q)*(E r ∩ E q).card := by ring
            _ ≤ r*T r := by
              apply sparse (Nat.mul_pos pr.pos pq.pos)
              intro x hx
              obtain ⟨hx1,hx2⟩ := mem_inter.mp hx
              obtain ⟨pos,rd,le⟩ := er x hx1
              exact ⟨pos, ((Nat.coprime_primes pr pq).mpr (Ne.symm e)).mul_dvd_of_dvd_of_dvd
                rd (eq x hx2).2.1, le⟩
        have ub : 2*(q:ℝ)*((E r ∩ E q).card:ℝ) ≤ T r := by exact_mod_cast u
        have po : 0 < (q:ℝ) := by exact_mod_cast pq.pos
        rw [zero_add, ← mul_div_assoc, mul_one, le_div_iff₀ po]
        linarith
    _ ≤ _ := by
      rw [sum_add_distrib, sum_ite_eq', if_pos hr, ← mul_sum]
      nlinarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (T r:ℝ)/2)]

/-- Total cofactor length of any retained selection. The linear size
of the bound is uniform even if many demands use the same values. -/
theorem mass_bound {R P : Finset ℕ} {E : ℕ → Finset ℕ} {T : ℕ → ℕ} {j : ℕ}
    (hs : (∑ r ∈ R, 1/(r:ℝ)) ≤ 3/2)
    (h : ∀ r ∈ R, Demand E T P j r) :
    (∑ r ∈ R, T r) ≤ 5*j^2*P.card := by
  let H : ℝ := ∑ r ∈ R, (T r:ℝ)
  let n : ℝ := ∑ r ∈ R, ((E r).card:ℝ)
  have fst : H ≤ 2 * (j:ℝ) * n := by
    unfold H n
    rw [mul_sum]
    apply sum_le_sum
    intro r hr
    exact_mod_cast (h r hr).2.2.1
  have snd : n^2 ≤ (P.card:ℝ) * (5/4*H) := by
    apply le_trans (overlap P R E (fun r hr => (h r hr).2.1))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold H
    rw [mul_sum]
    exact sum_le_sum (second_bound hs h)
  have main : H ≤ 5*(j:ℝ)^2*P.card := by
    by_cases pos : 0 < H
    · apply le_of_mul_le_mul_right _ pos
      calc
        H*H ≤ (2*j*n)^2 := by rw [← sq]; exact pow_le_pow_left₀ pos.le fst _
        _ = 4*(j:ℝ)^2*n^2 := by ring
        _ ≤ 4*(j:ℝ)^2*(P.card*(5/4*H)) := by gcongr
        _ = _ := by ring
    · exact (le_of_not_gt pos).trans (by positivity)
  unfold H at main
  exact_mod_cast main

end
end PrimeStream.Packing

namespace PrimeStream.Packing
open Finset
noncomputable section

/-- Take largest maxima until a reciprocal budget has been reached.
No distinctness assumption on the maxima is needed. -/
theorem select (S : Finset ℕ) (z : ℕ → ℕ)
    (prime : ∀ p ∈ S, p.Prime) (b : ℝ) (hb : 0 < b) :
    ∃ R ⊆ S, (∑ r ∈ R, 1/(r:ℝ)) ≤ b + 1/2 ∧
      ∀ p ∈ S, p ∉ R → b ≤ (∑ r ∈ R, 1/(r:ℝ)) ∧ ∀ r ∈ R, z p ≤ z r := by
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with e|ne
    · subst S
      refine ⟨∅, Subset.rfl, ?_, by simp⟩
      simpa only [sum_empty] using (by positivity : (0:ℝ) ≤ b + 1/2)
    obtain ⟨r,hr,top⟩ := S.exists_max_image z ne
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast (prime r hr).two_le
    have rx : 1/(r:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hr2
    by_cases u : b ≤ 1/(r:ℝ)
    · refine ⟨{r}, singleton_subset_iff.mpr hr, ?_, ?_⟩
      · rw [sum_singleton]
        linarith
      intro p hp _
      rw [sum_singleton]
      exact ⟨u,fun q hq => by rw [mem_singleton.mp hq]; exact top p hp⟩
    obtain ⟨R,hR,hcap,outside⟩ :=
      ih (S.erase r) (erase_ssubset hr) (fun p hp => prime p (mem_erase.mp hp).2)
        (b-1/r) (sub_pos.mpr (not_le.mp u))
    have out : r ∉ R := fun h => (mem_erase.mp (hR h)).1 rfl
    refine ⟨insert r R, insert_subset hr (hR.trans (erase_subset _ _)), ?_, ?_⟩
    · rw [sum_insert out]
      linarith
    intro p hp h
    have np : p ≠ r := fun e => h (mem_insert.mpr (Or.inl e))
    have nr : p ∉ R := fun he => h (mem_insert_of_mem he)
    obtain ⟨mass,lt⟩ := outside p (mem_erase.mpr ⟨np,hp⟩) nr
    rw [sum_insert out]
    refine ⟨by linarith,?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl|mem
    · exact top p hp
    · exact lt q mem

theorem select_cover {S P : Finset ℕ} {T : ℕ → ℕ}
    {E : ℕ → Finset ℕ} {j : ℕ}
    (h : ∀ r ∈ S, Demand E T P j r) :
    ∃ R ⊆ S, (∑ r ∈ R, T r) ≤ 5*j^2*P.card ∧
      ∀ p ∈ S, p ∉ R → p*T p ≤ ∑ r ∈ R, T r := by
  obtain ⟨R,sub,mass,omitted⟩ := select S (fun p => p*T p)
    (fun p hp => (h p hp).1) 1 one_pos
  refine ⟨R,sub,mass_bound (by linarith only [mass]) (fun r hr => h r (sub hr)),?_⟩
  intro p hp np
  obtain ⟨enough,larger⟩ := omitted p hp np
  have goal : ((p*T p:ℕ):ℝ) ≤ ∑ r ∈ R, (T r:ℝ) := by
    calc
      _ ≤ ((p*T p:ℕ):ℝ) * ∑ r ∈ R, 1/(r:ℝ) := le_mul_of_one_le_right (by positivity) enough
      _ ≤ _ := by
        rw [mul_sum]
        apply sum_le_sum
        intro r hr
        have rp : 0 < (r:ℝ) := by exact_mod_cast (h r (sub hr)).1.pos
        have ht : p*T p ≤ T r * r := by rw [mul_comm (T r)]; exact larger r hr
        rw [← mul_div_assoc, mul_one, div_le_iff₀ rp]
        exact_mod_cast ht
  exact_mod_cast goal

/-- Thin cofactor families at each retained prime and a thin set of
small outputs suffice. Only the attained maxima are tested. -/
theorem collapse {S P Z : Finset ℕ} {T : ℕ → ℕ}
    {E : ℕ → Finset ℕ} {j : ℕ} (d : ℝ) (hd : 0 ≤ d)
    (r : ℕ → ℕ)
    (h : ∀ q ∈ S, Demand E T P j q)
    (bound : ∀ z ∈ Z, r z ∈ S ∧ z ≤ r z * T (r z))
    (thin : ∀ q ∈ S, ((Z.filter (fun z => r z = q)).card:ℝ) ≤ d*T q)
    (low : ∀ q ∈ S, ((Z.filter (fun z => z ≤ q*T q)).card:ℝ) ≤ d*(q*T q)) :
    (Z.card:ℝ) ≤ 10*d*j^2*P.card := by
  obtain ⟨R,sub,small,omitted⟩ := select_cover h
  let H := ∑ q ∈ R, T q
  let outside := S \ R
  have fst : ((Z.filter fun z => r z ∈ R).card:ℝ) ≤ d*H := by
    rw [← sum_card_fiberwise_eq_card_filter Z R r, Nat.cast_sum]
    unfold H
    rw [Nat.cast_sum, mul_sum]
    exact sum_le_sum fun q hq => thin q (sub hq)
  have snd : ((Z.filter fun z => r z ∉ R).card:ℝ) ≤ d*H := by
    rcases eq_empty_or_nonempty outside with e|ne
    · have no : Z.filter (fun z => r z ∉ R) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro z hz
        obtain ⟨zi,zo⟩ := mem_filter.mp hz
        have xx : r z ∈ outside := mem_sdiff.mpr ⟨(bound z zi).1,zo⟩
        rw [e] at xx
        exact notMem_empty _ xx
      rw [no, card_empty, Nat.cast_zero]
      positivity
    obtain ⟨q,hq,cap⟩ := outside.exists_max_image (fun p => p*T p) ne
    obtain ⟨inc,exc⟩ := mem_sdiff.mp hq
    have aux : Z.filter (fun z => r z ∉ R) ⊆ Z.filter (fun z => z ≤ q*T q) := by
      intro z hz
      obtain ⟨zi,zo⟩ := mem_filter.mp hz
      obtain ⟨mem,le⟩ := bound z zi
      exact mem_filter.mpr ⟨zi,le.trans (cap (r z) (mem_sdiff.mpr ⟨mem,zo⟩))⟩
    apply le_trans (Nat.cast_le.mpr (card_le_card aux))
    apply le_trans (low q inc)
    apply mul_le_mul_of_nonneg_left _ hd
    exact_mod_cast omitted q inc exc
  have equality := card_filter_add_card_filter_not (s:=Z) (fun z => r z ∈ R)
  have Hle : (H:ℝ) ≤ 5*(j:ℝ)^2*P.card := by exact_mod_cast small
  calc
    _ = ((Z.filter fun z => r z ∈ R).card:ℝ) + ((Z.filter fun z => r z ∉ R).card:ℝ) := by
      exact_mod_cast equality.symm
    _ ≤ d*H+d*H := add_le_add fst snd
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left Hle hd]

end
end PrimeStream.Packing

/-! Apply the packing estimate to actual greedy choices.
BirthBase uses the original statement of @max-otc with the stream
invariants extracted from @jh005479-sudo, including @perturbedmuffin's
list argument. The output ordering, selected prime estimate and its
application here are new local work. -/

namespace PrimeStream.Packing
open Finset OMA.S_oeis_a256224
noncomputable section

def values (N : ℕ) : Finset ℕ := (range N).image v

def candidates (k t : ℕ) : Finset ℕ :=
  (Ioc 0 (t/2)).filter fun u => u.Coprime (v (k+1)) ∧ u.Coprime (v (k+2))

def asked (k t r : ℕ) : Finset ℕ := (candidates k t).image (· * r)

theorem demand_at {N j k t r : ℕ} (time : k+3 < N)
    (p : r.Prime) (fromX : r ∣ v (k+1)) (exactZ : v (k+3) = r*t)
    (volume : t ≤ 2*j*(candidates k t).card) :
    Demand (fun _ => asked k t r) (fun _ => t) (values N) j r := by
  refine ⟨p,?_,?_,?_⟩
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨mem,cx,cy⟩ := mem_filter.mp hu
    obtain ⟨pos,small⟩ := mem_Ioc.mp mem
    have lt : u*r < v (k+3) := by
      rw [exactZ,mul_comm r]
      exact Nat.mul_lt_mul_of_pos_right (by omega) p.pos
    have old : ¬unused (k+3) (u*r) :=
      fun h => (not_le_of_gt lt) ((greedy k).2 _ (multiple_rule p fromX (adjacent (k+1)) cx cy) h)
    unfold unused at old
    push Not at old
    obtain ⟨i,hi,eq⟩ := old
    exact mem_image.mpr ⟨i,mem_range.mpr (hi.trans time),eq⟩
  · have e : (asked k t r).card = (candidates k t).card := by
      apply card_image_iff.mpr
      intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_right p.pos h
    rw [e]; exact volume
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨pos,small⟩ := mem_Ioc.mp (mem_filter.mp hu).1
    refine ⟨Nat.mul_pos pos p.pos, dvd_mul_left _ _,?_⟩
    calc
      _ = r*(2*u) := by ring
      _ ≤ r*t := Nat.mul_le_mul_left _ (by omega)

/-- For a finite set of maxima, one common representative can be chosen
for each fiber. -/
theorem top_each (Z : Finset ℕ) (r : ℕ → ℕ) :
    ∃ x : ℕ → ℕ, ∀ q ∈ Z.image r, x q ∈ Z ∧ r (x q) = q ∧
      ∀ z ∈ Z, r z = q → z ≤ x q := by
  have h (q : ℕ) : ∃ y : ℕ, q ∈ Z.image r → y ∈ Z ∧ r y = q ∧
      ∀ z ∈ Z, r z = q → z ≤ y := by
    by_cases qi : q ∈ Z.image r
    · obtain ⟨z,m,e⟩ := mem_image.mp qi
      have ne : (Z.filter (fun t => r t = q)).Nonempty :=
        ⟨z,mem_filter.mpr ⟨m,e⟩⟩
      obtain ⟨y,my,top⟩ := exists_max_image _ id ne
      exact ⟨y,fun _ => ⟨(mem_filter.mp my).1,(mem_filter.mp my).2,
        fun t i rt => top t (mem_filter.mpr ⟨i,rt⟩)⟩⟩
    exact ⟨0,fun a => (qi a).elim⟩
  exact Classical.axiomOfChoice h

def Thin (d : ℝ) (L : ℕ) (B : ℕ → Prop) : Prop := by
  classical
  exact ∀ n ≥ L, (((Ioc 0 n).filter B).card:ℝ) ≤ d*n

open scoped Classical in
theorem thin_injective {Z : Finset ℕ} {L n : ℕ} {d : ℝ} {B : ℕ → Prop}
    (h : Thin d L B) (low : L ≤ n) (t : ℕ → ℕ) (inj : Set.InjOn t ↑Z)
    (bound : ∀ z ∈ Z, 0 < t z ∧ t z ≤ n ∧ B (t z)) :
    (Z.card:ℝ) ≤ d*n := by
  have e : Z.card ≤ ((Ioc 0 n).filter B).card := by
    apply card_le_card_of_injOn t _ inj
    intro z hz
    obtain ⟨a,b,c⟩ := bound z hz
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨a,b⟩,c⟩
  exact le_trans (Nat.cast_le.mpr e) (h n low)

end
end PrimeStream.Packing

namespace PrimeStream.Packing
open Finset OMA.S_oeis_a256224
noncomputable section

/-- A set of actual outputs in an arbitrary common prefix. At each output
one may choose the shared prime independently. Its cofactor and the
output itself may obey different sparsity tests at the same density. -/
theorem thin_outputs {N j L : ℕ} {d : ℝ} {B C : ℕ → Prop} {Z : Finset ℕ}
    (hd : 0 ≤ d) (thinB : Thin d L B) (thinC : Thin d L C)
    (witness : ∀ z ∈ Z, ∃ k r t : ℕ, k+3 < N ∧ z = v (k+3) ∧ r.Prime ∧ r ∣ v (k+1) ∧
      z = r*t ∧ L ≤ t ∧ B t ∧ C z ∧ t ≤ 2*j*(candidates k t).card) :
    (Z.card:ℝ) ≤ 10*d*j^2*N := by
  classical
  choose! k r t time value prime before e large good thin vol using witness
  let S := Z.image r
  obtain ⟨x,top⟩ := top_each Z r
  let T := fun q => t (x q)
  let E := fun q => asked (k (x q)) (T q) q
  have pos (z : ℕ) (hz : z ∈ Z) : 0 < z := by rw [value z hz]; exact positive _
  have dem (q : ℕ) (hq : q ∈ S) : Demand E T (values N) j q := by
    obtain ⟨hz,eq,_⟩ := top q hq
    have h := demand_at (time _ hz) (prime _ hz) (before _ hz)
      ((value _ hz).symm.trans (e _ hz)) (vol _ hz)
    rw [eq] at h
    exact h
  have cap (q : ℕ) (hq : q ∈ S) : x q = q*T q := by
    obtain ⟨hz,eq,_⟩ := top q hq
    exact (e _ hz).trans (congrArg (· * T q) eq)
  have big (q : ℕ) (hq : q ∈ S) : L ≤ T q := large _ (top q hq).1
  have bound (z : ℕ) (hz : z ∈ Z) : r z ∈ S ∧ z ≤ r z * T (r z) := by
    have i : r z ∈ S := mem_image_of_mem _ hz
    exact ⟨i,((top _ i).2.2 z hz rfl).trans_eq (cap _ i)⟩
  have card : (values N).card = N := by
    rw [values,card_image_of_injective _ v_inj,card_range]
  suffices h : (Z.card:ℝ) ≤ 10*d*j^2*(values N).card by rwa [card] at h
  apply collapse d hd r dem bound
  · intro q hq
    apply thin_injective thinB (big q hq) t
    · intro z hz w hw ht
      obtain ⟨zi,ze⟩ := mem_filter.mp hz
      obtain ⟨wi,we⟩ := mem_filter.mp hw
      change t z = t w at ht
      exact (e _ zi).trans ((congrArg₂ (· * ·) (ze.trans we.symm) ht).trans (e _ wi).symm)
    · intro z hz
      obtain ⟨zi,ze⟩ := mem_filter.mp hz
      have e1 : 0 < t z := Nat.pos_of_ne_zero fun he => by
        have it := e z zi
        rw [he,mul_zero] at it
        exact (pos z zi).ne' it
      refine ⟨e1,?_,good _ zi⟩
      apply le_of_mul_le_mul_left _ (dem q hq).1.pos
      have loc := (bound z zi).2
      rw [ze] at loc
      exact le_trans (le_of_eq (by rw [← ze]; exact (e _ zi).symm)) loc
  · intro q hq
    have po := (dem q hq).1.pos
    have lb : L ≤ q*T q := (big _ hq).trans (Nat.le_mul_of_pos_left _ po)
    have m : (Z.filter (fun z => z ≤ q*T q)).card ≤
        ((Ioc 0 (q*T q)).filter C).card := by
      classical
      apply card_le_card
      intro z hz
      obtain ⟨zi,le⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pos z zi,le⟩,thin z zi⟩
    rw [← Nat.cast_mul]
    exact (Nat.cast_le.mpr m).trans (thinC _ lb)

end
end PrimeStream.Packing

/-! Counting a simultaneous coprimality test with a square-root floor
error. The only use of primeness is the effect of deleting one prime. -/
namespace PrimeStream.Sieve
open Finset Real
noncomputable section

def clear (s : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ s, ¬p ∣ n

open scoped Classical in
def sift (s : Finset ℕ) (x : ℝ) : Finset ℕ :=
  (Ioc 0 ⌊x⌋₊).filter (clear s)

def density (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1-1/(p:ℝ))

def err (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1+1/√(p:ℝ))

def primes (s : Finset ℕ) : Prop := ∀ p ∈ s, Nat.Prime p

lemma density_pos {s : Finset ℕ} (h : primes s) : 0 < density s := by
  apply prod_pos
  intro p hp
  have gt : (1:ℝ) < p := by exact_mod_cast (h p hp).one_lt
  rw [sub_pos, div_lt_iff₀ (by linarith : (0:ℝ) < p), one_mul]
  exact gt

lemma density_le {s : Finset ℕ} (h : primes s) : density s ≤ 1 := by
  apply prod_le_one
  · intro p hp
    have ge : (1:ℝ) ≤ p := by exact_mod_cast (h p hp).one_le
    rw [sub_nonneg, div_le_iff₀ (by linarith : (0:ℝ) < p), one_mul]
    exact ge
  · intro p _
    exact sub_le_self _ (by positivity)

lemma mem_sift {s : Finset ℕ} {x : ℝ} (hx : 0 ≤ x) {n : ℕ} :
    n ∈ sift s x ↔ 0 < n ∧ (n:ℝ) ≤ x ∧ clear s n := by
  simp only [sift, mem_filter, mem_Ioc, Nat.le_floor_iff hx, and_assoc]

lemma discard {s : Finset ℕ} {p : ℕ} (hp : p.Prime) (out : p ∉ s) (h : primes s)
    {x : ℝ} (hx : 0 ≤ x) :
    (sift (insert p s) x).card + (sift s (x/p)).card = (sift s x).card := by
  classical
  have ppos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have Q : sift (insert p s) x = (sift s x).filter (fun n => ¬p ∣ n) := by
    ext n
    simp only [sift,mem_filter,clear,forall_mem_insert]
    tauto
  have R : (sift s (x/p)).image (· * p) = (sift s x).filter (fun n => p ∣ n) := by
    ext n
    constructor
    · intro hn
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
      obtain ⟨pa,small,ok⟩ := (mem_sift (by positivity : 0 ≤ x/p)).mp ha
      apply mem_filter.mpr
      refine ⟨(mem_sift hx).mpr ⟨Nat.mul_pos pa hp.pos,?_,?_⟩,dvd_mul_left _ _⟩
      · rw [Nat.cast_mul]
        exact (le_div_iff₀ ppos).mp small
      intro q hq e
      rcases (h q hq).dvd_mul.mp e with d|d
      · exact ok q hq d
      · have eq := (Nat.prime_dvd_prime_iff_eq (h q hq) hp).mp d
        exact out (eq ▸ hq)
    · intro hn
      obtain ⟨hz,div⟩ := mem_filter.mp hn
      obtain ⟨a,sm,free⟩ := (mem_sift hx).mp hz
      refine mem_image.mpr ⟨n/p,(mem_sift (by positivity : 0 ≤ x/p)).mpr ?_,Nat.div_mul_cancel div⟩
      refine ⟨?_,?_,?_⟩
      · exact Nat.div_pos (Nat.le_of_dvd a div) hp.pos
      · rw [le_div_iff₀ ppos,← Nat.cast_mul, Nat.div_mul_cancel div]
        exact sm
      intro q hq e
      exact free q hq (by simpa only [Nat.div_mul_cancel div] using dvd_mul_of_dvd_left e p)
  have same : (sift s (x/p)).card = ((sift s x).filter (fun n => p ∣ n)).card := by
    rw [← R,card_image_of_injective]
    exact fun _ _ he => Nat.eq_of_mul_eq_mul_right hp.pos he
  rw [Q,same,add_comm]
  exact card_filter_add_card_filter_not _

theorem discrepancy {s : Finset ℕ} (h : primes s) {x : ℝ} (hx : 0 ≤ x) :
    |((sift s x).card:ℝ) - x*density s| ≤ √x * err s := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have e : sift ∅ x = Ioc 0 ⌊x⌋₊ := by ext; simp [sift, clear]
    rw [e,Nat.card_Ioc,Nat.sub_zero]
    simp only [density,err,prod_empty,mul_one,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hx))]
    apply Real.le_sqrt_of_sq_le
    have H := Nat.floor_le hx
    have L := Nat.lt_floor_add_one x
    have h0 : 0 ≤ (⌊x⌋₊:ℝ) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr H) (show 0 ≤ 1 - (x-⌊x⌋₊) by linarith)]
  | insert p s out ih =>
    have hp := h p (mem_insert_self _ _)
    have hs : primes s := fun q hq => h q (mem_insert_of_mem hq)
    have eq : ((sift (insert p s) x).card:ℝ) + (sift s (x/p)).card = (sift s x).card :=
      by exact_mod_cast discard hp out hs hx
    have DP : density (insert p s) = (1-1/(p:ℝ))*density s := prod_insert out
    have ER : err (insert p s) = (1+1/√(p:ℝ))*err s := prod_insert out
    have I := ih hs hx
    have J := ih hs (by positivity : 0 ≤ x/p)
    have split : ((sift (insert p s) x).card:ℝ) - x*density (insert p s) =
        ((sift s x).card - x*density s) - ((sift s (x/p)).card - x/p*density s) := by
      rw [DP, ← eq]
      ring
    rw [split, ER]
    refine (abs_sub _ _).trans ((add_le_add I J).trans ?_)
    rw [Real.sqrt_div hx]
    exact le_of_eq (by ring)

end
end PrimeStream.Sieve

namespace PrimeStream.Sieve
open Finset Real Filter
noncomputable section

def thru (k : ℕ) := (k+1).primesBelow
lemma thru_prime (k : ℕ) : primes (thru k) := fun _ mem => Nat.prime_of_mem_primesBelow mem

lemma mem_thru {p k : ℕ} : p ∈ thru k ↔ p ≤ k ∧ Nat.Prime p := by
  simpa only [thru, Nat.lt_succ_iff] using (Nat.mem_primesBelow (n:=p) (k:=k+1))

lemma thru_card (k : ℕ) : (thru k).card = Nat.primeCounting k :=
  Nat.primesBelow_card_eq_primeCounting' _

theorem prime_scarce (c : ℝ) (hc : 0 < c) :
    ∀ᶠ k : ℕ in Filter.atTop, ((thru k).card:ℝ) ≤ c*k := by
  have L : Filter.Tendsto (fun k : ℕ => Real.log (k:ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have T : Filter.Tendsto (fun k : ℕ => (k:ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have e := Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1)
  filter_upwards [L.eventually (Filter.eventually_ge_atTop ((Real.log 4+1)/c)),
      L.eventually (Filter.eventually_gt_atTop 0), T.eventually e] with k hk pos bound
  rw [Nat.floor_natCast] at bound
  rw [thru_card]
  refine bound.trans ?_
  rw [div_le_iff₀ pos]
  have a := (div_le_iff₀ hc).mp hk
  calc
    _ ≤ Real.log k * c * k := mul_le_mul_of_nonneg_right a (by positivity)
    _ = _ := by ring

lemma dense_est {s : Finset ℕ} (h : primes s) :
    1 - ∑ p ∈ s, 1/(p:ℝ) ≤ density s := by
  induction s using Finset.induction_on with
  | empty => simp [density]
  | insert p s hp ih =>
    have good : primes s := fun q hq => h q (mem_insert_of_mem hq)
    have q := density_le good
    have u := ih good
    have id : density (insert p s) = (1-1/(p:ℝ))*density s := prod_insert hp
    rw [id,sum_insert hp]
    nlinarith only [u,mul_le_mul_of_nonneg_left q (by positivity : (0:ℝ) ≤ 1/p)]

lemma relative {x y : ℕ} (xy : x ≤ y) (pos : 0 < x)
    (small : 2 * (thru y).card ≤ x) :
    density (thru x) ≤ 2 * density (thru y) := by
  let V := thru y \ thru x
  have sub : thru x ⊆ thru y := Nat.primesBelow_mono (Nat.succ_le_succ xy)
  have thin : (∑ p ∈ V, 1/(p:ℝ)) ≤ 1/2 := by
    calc
      _ ≤ ∑ _p ∈ V, 1/(x:ℝ) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨m,o⟩ := mem_sdiff.mp hp
        have lt : x < p := by
          by_contra! e
          exact o (mem_thru.mpr ⟨e,(mem_thru.mp m).2⟩)
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast lt.le)
      _ ≤ 1/2 := by
        have n : 2 * V.card ≤ x :=
          le_trans (Nat.mul_le_mul_left _ (card_le_card sdiff_subset)) small
        have xr : (0:ℝ) < x := by exact_mod_cast pos
        rw [sum_const,nsmul_eq_mul, ← mul_div_assoc, mul_one, div_le_div_iff₀ xr (by norm_num : (0:ℝ)<2)]
        rw [mul_comm,one_mul]
        exact_mod_cast n
  have ok : primes V := fun p hp => thru_prime y p (mem_sdiff.mp hp).1
  have low : (1:ℝ) ≤ 2*density V := by linarith [dense_est ok]
  have fac : density V * density (thru x) = density (thru y) := prod_sdiff sub
  rw [← fac, ← mul_assoc]
  exact le_mul_of_one_le_left (density_pos (thru_prime x)).le low

/-- At every sufficiently large level, exclusion of the small primes
still leaves at least a fixed positive multiple of 1/j. -/
theorem density_scale :
    ∃ A : ℕ, 0 < A ∧ ∀ᶠ j : ℕ in Filter.atTop,
      4 ≤ (A:ℝ)*j*density (thru ((2*j)^10)) := by
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.1
    ((prime_scarce (1/(2*3^10)) (by norm_num)).and (Filter.eventually_ge_atTop 1))
  have base (n : ℕ) : ∃ a : ℕ, (4:ℝ) < a*density (thru n) := by
    have d := density_pos (thru_prime n)
    obtain ⟨a,h⟩ := exists_nat_gt (4/density (thru n))
    exact ⟨a,(div_lt_iff₀ d).mp h⟩
  have uni : ∃ A : ℕ, 0 < A ∧ ∀ n ≤ (4*K)^10, (4:ℝ) ≤ A*density (thru n) := by
    choose f hf using base
    let A := 1+(range ((4*K)^10+1)).sup f
    refine ⟨A, by unfold A; omega,?_⟩
    intro n hn
    have le : f n ≤ A := (le_sup (f:=f) (mem_range.mpr (Nat.lt_succ_of_le hn))).trans (Nat.le_add_left _ _)
    exact (hf n).le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le) (density_pos (thru_prime _)).le)
  obtain ⟨A,pos,glob⟩ := uni
  refine ⟨A,pos,Filter.eventually_atTop.2 ⟨K,?_⟩⟩
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro lo
    have jp : 1 ≤ j := (hK j lo).2
    by_cases sm : j < 2*K
    · have aux : (2*j)^10 ≤ (4*K)^10 := Nat.pow_le_pow_left (by omega) _
      refine le_trans (glob _ aux) ?_
      gcongr
      · exact (density_pos (thru_prime _)).le
      · simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left (by exact_mod_cast jp : (1:ℝ) ≤ j) (by positivity : (0:ℝ) ≤ A))
    let k := j/2
    have step : k < j := by unfold k; omega
    have ks : K ≤ k := by unfold k; omega
    have step2 : 2*k ≤ j := by unfold k; omega
    have step3 : j ≤ 3*k := by unfold k; have := (hK (j/2) (by omega)).2; omega
    have small : 2 * (thru ((2*j)^10)).card ≤ (2*k)^10 := by
      have big : K ≤ (2*j)^10 := by
        exact lo.trans (le_trans (by omega : j ≤ 2*j) (Nat.le_self_pow (by decide : 10 ≠ 0) _))
      have e := (hK _ big).1
      have y : (2*j)^10 ≤ 3^10 * (2*k)^10 := by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left (by omega) _
      have eh : 2*3^10*((thru ((2*j)^10)).card:ℝ) ≤ ((2*j)^10 : ℕ) := by
        linarith only [e]
      have eh' : 2*3^10*(thru ((2*j)^10)).card ≤ (2*j)^10 := by exact_mod_cast eh
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^10 by decide)
      exact le_trans (le_of_eq (by ring)) (eh'.trans y)
    have rel := relative (Nat.pow_le_pow_left (show 2*k ≤ 2*j by omega) 10)
      (by have kp := (hK k ks).2; positivity) small
    calc
      4 ≤ _ := ih k step ks
      _ ≤ (A:ℝ)*k*(2*density (thru ((2*j)^10))) := by gcongr
      _ = (A:ℝ)*(2*k)*density (thru ((2*j)^10)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast step2) (by positivity))
        (density_pos (thru_prime _)).le
end
end PrimeStream.Sieve

namespace PrimeStream.Sieve
open Finset Real Filter
noncomputable section

/-- Suppress the square-root divisor error with an elementary split at K^6. -/
theorem bound_sum {s : Finset ℕ} {k : ℕ} (hk : 0 < k)
    (p : primes s) (sub : ∀ r ∈ s, r ≤ k^10) :
    (∑ r ∈ s, 1/√(r:ℝ)) ≤ 2 * (k:ℝ)^7 := by
  let A := s.filter (fun r => r ≤ k^6)
  let B := s.filter (fun r => ¬ r ≤ k^6)
  have card (t : Finset ℕ) (inc : t ⊆ s) (n : ℕ) (h : ∀ r ∈ t, r ≤ n) :
      (t.card:ℝ) ≤ n := by
    have c : t.card ≤ (Ioc 0 n).card :=
      card_le_card fun r hr => mem_Ioc.mpr ⟨(p r (inc hr)).pos,h r hr⟩
    rw [Nat.card_Ioc, Nat.sub_zero] at c
    exact_mod_cast c
  have small : (∑ r ∈ A, 1/√(r:ℝ)) ≤ (k:ℝ)^6 := by
    calc
      _ ≤ ∑ _ ∈ A, (1:ℝ) := by
        apply sum_le_sum
        intro r hr
        have lo : (1:ℝ) ≤ √(r:ℝ) :=
          Real.le_sqrt_of_sq_le (by simpa using (show (1:ℝ) ≤ r by
            exact_mod_cast (p r (mem_filter.mp hr).1).one_le))
        rw [div_le_iff₀ (by linarith : 0 < √(r:ℝ)), one_mul]
        exact lo
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_one,← Nat.cast_pow]
        exact card A (filter_subset _ _) _ fun _ hr => (mem_filter.mp hr).2
  have big : (∑ r ∈ B, 1/√(r:ℝ)) ≤ (k:ℝ)^7 := by
    calc
      _ ≤ ∑ _ ∈ B, 1/(k:ℝ)^3 := by
        apply sum_le_sum
        intro r hr
        have lt : k^6 < r := not_le.mp (mem_filter.mp hr).2
        apply one_div_le_one_div_of_le (by positivity)
        apply Real.le_sqrt_of_sq_le
        rw [← pow_mul]
        exact_mod_cast lt.le
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity : 0 < (k:ℝ)^3)]
        rw [← pow_add, ← Nat.cast_pow]
        exact card B (filter_subset _ _) _ fun r hr => sub r (mem_filter.mp hr).1
  have km : (k:ℝ)^6 ≤ (k:ℝ)^7 :=
    pow_le_pow_right₀ (by exact_mod_cast hk : (1:ℝ) ≤ k) (by decide)
  rw [← sum_filter_add_sum_filter_not s (fun r => r ≤ k^6)]
  exact (add_le_add (small.trans km) big).trans_eq (two_mul _).symm

theorem err_growth {s : Finset ℕ} {k : ℕ} (hk : 0 < k)
    (p : primes s) (sub : ∀ r ∈ s, r ≤ k^10) : err s ≤ (2:ℝ)^(4*k^7) := by
  calc
    err s ≤ ∏ r ∈ s, Real.exp (1/√(r:ℝ)) := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro r _
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = Real.exp (∑ r ∈ s, 1/√(r:ℝ)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (2 * (k:ℝ)^7) := Real.exp_le_exp.mpr (bound_sum hk p sub)
    _ = (Real.exp 1)^(2*k^7) := by rw [← Real.exp_nat_mul]; push_cast; rw [mul_one]
    _ ≤ ((2:ℝ)^2)^(2*k^7) :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) _
    _ = _ := by rw [← pow_mul]; congr 1; ring
end
end PrimeStream.Sieve

namespace PrimeStream.Sieve
open Finset Real Filter
noncomputable section

theorem loss_bound {x : ℝ} {A j : ℕ} (large : 2048 ≤ j) (upper : A ≤ j)
    (hx : (2:ℝ)^(j^8) ≤ 2*x) {s : Finset ℕ} (p : primes s)
    (sub : ∀ r ∈ s, r ≤ (2*j)^10) :
    (A:ℝ)*j * (√x * err s) ≤ x := by
  have poss : 0 < (2:ℝ)^(j^8) := by positivity
  have pos : 0 < x := by linarith
  have jp : 0 < j := by omega
  have exp : 2 * (j+j+4*(2*j)^7) + 1 ≤ j^8 := by
    have e : j ≤ j^7 := Nat.le_self_pow (by decide) j
    have c := Nat.mul_le_mul_right (j^7) large
    nlinarith only [c,e,jp]
  have ub : (A:ℝ)*j*err s ≤ (2:ℝ)^(j+j+4*(2*j)^7) := by
    have jp2 : (j:ℝ) ≤ (2:ℝ)^j := by exact_mod_cast (Nat.lt_two_pow_self (n:=j)).le
    have ap2 : (A:ℝ) ≤ (2:ℝ)^j := le_trans (by exact_mod_cast upper) jp2
    have er := err_growth (show 0 < 2*j by omega) p sub
    rw [pow_add,pow_add _ j]
    exact (mul_le_mul_of_nonneg_left er (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul ap2 jp2 (by positivity) (by positivity)) (by positivity))
  have prod : (A:ℝ)*j*err s ≤ √x := by
    apply le_trans ub
    apply Real.le_sqrt_of_sq_le
    have h := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) exp).trans hx
    rw [← pow_mul,mul_comm _ 2]
    rw [pow_succ] at h
    linarith
  calc
    _ = (A:ℝ)*j*err s * √x := by ring
    _ ≤ √x * √x := mul_le_mul_of_nonneg_right prod (by positivity)
    _ = x := Real.mul_self_sqrt pos.le
end
end PrimeStream.Sieve

namespace PrimeStream.Sieve
open Finset
noncomputable section

def far (j z : ℕ) := z.primeFactors.filter (j^10 < ·)
def tail (j z : ℕ) : ℝ := ∑ q ∈ far j z, 1/(q:ℝ)
def bad (j z : ℕ) : Prop := 1 < (j:ℝ)^2*tail j z
def weakBad (j z : ℕ) : Prop := 1 < 2*(j:ℝ)^2*tail j z

lemma mult_card (p N : ℕ) :
    (((Ioc 0 N).filter (p ∣ ·)).card:ℝ) ≤ (N:ℝ)/p := by
  have e : (Ioc 0 N).filter (p ∣ ·) =
      (range N.succ).filter fun k => k ≠ 0 ∧ p ∣ k := by
    ext k
    simp only [mem_filter, mem_Ioc, mem_range, Nat.lt_succ_iff,Nat.pos_iff_ne_zero]
    tauto
  rw [e, Nat.card_multiples']
  exact Nat.cast_div_le

lemma reciprocal_tail (K N : ℕ) (pos : 0 < K) :
    (∑ p ∈ Ioc K (K+N), 1/(p:ℝ)^2) ≤ 1/(K:ℝ) - 1/((K:ℝ)+N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have e : Ioc K (K+n.succ) = insert (K+n+1) (Ioc K (K+n)) := by
      ext x
      simp only [mem_Ioc, mem_insert]
      omega
    rw [e,sum_insert (by simp)]
    push_cast
    have po : 0 < (K:ℝ)+n := by positivity
    have h : 1/((K:ℝ)+n+1)^2 ≤ 1/((K:ℝ)+n)-1/((K:ℝ)+n+1) := by
      set t := (K:ℝ)+n
      have a : 0 < t+1 := by linarith
      field_simp
      nlinarith
    rw [← add_assoc (K:ℝ)]
    linarith

lemma tail_average (j N : ℕ) (pos : 0 < j) :
    (∑ z ∈ Ioc 0 N, tail j z) ≤ N/(j:ℝ)^10 := by
  let K := j^10
  let R := Ioc K (K+N)
  calc
    _ ≤ ∑ z ∈ Ioc 0 N, ∑ p ∈ R, (if p ∣ z then 1/(p:ℝ) else 0) := by
      apply sum_le_sum
      intro z hz
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro p hp
      obtain ⟨pc,hp⟩ := mem_filter.mp hp
      obtain ⟨_,d,_⟩ := Nat.mem_primeFactors.mp pc
      obtain ⟨po,sm⟩ := mem_Ioc.mp hz
      have b := Nat.le_of_dvd po d
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp,by omega⟩,d⟩
    _ = ∑ p ∈ R, (((Ioc 0 N).filter (p ∣ ·)).card:ℝ) * (1/(p:ℝ)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ R, (N:ℝ)*(1/(p:ℝ)^2) := by
      apply sum_le_sum
      intro p _
      apply le_trans (mul_le_mul_of_nonneg_right (mult_card p N) (by positivity))
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      have ub := reciprocal_tail K N (by unfold K; positivity)
      have use : (∑ p ∈ R, 1/(p:ℝ)^2) ≤ 1/(K:ℝ) :=
        ub.trans (sub_le_self _ (by positivity))
      rw [← Nat.cast_pow,show (N:ℝ)/↑(j^10) = N*(1/(K:ℝ)) by unfold K; ring]
      exact mul_le_mul_of_nonneg_left use (by positivity)
end
end PrimeStream.Sieve

namespace PrimeStream.Sieve
open Finset Packing
noncomputable section

lemma tail_nonneg (j z : ℕ) : 0 ≤ tail j z :=
  sum_nonneg (fun _ _ => by positivity)

lemma weak_of_bad {j z : ℕ} (h : bad j z) : weakBad j z := by
  unfold bad at h
  unfold weakBad
  linarith

theorem thin_weak (j : ℕ) (pos : 0 < j) (L : ℕ) : Thin (2/(j:ℝ)^8) L (weakBad j) := by
  classical
  intro n _
  let F := (Ioc 0 n).filter (weakBad j)
  calc
    (F.card:ℝ) = ∑ _ ∈ F, (1:ℝ) := by simp
    _ ≤ ∑ z ∈ F, 2*(j:ℝ)^2*tail j z := by
      apply sum_le_sum
      intro z hz
      exact le_of_lt (show weakBad j z from (mem_filter.mp hz).2)
    _ ≤ 2*(j:ℝ)^2*(n/(j:ℝ)^10) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z _ _ => tail_nonneg _ z)).trans
        (tail_average j n pos)) (by positivity)
    _ = _ := by field_simp

lemma far_mul {r t : ℕ} (pr : r.Prime) (j : ℕ) :
    far j (r*t) ⊆ insert r (far j t) := by
  intro p hp
  obtain ⟨mem,gt⟩ := mem_filter.mp hp
  obtain ⟨pp,d,ne⟩ := Nat.mem_primeFactors.mp mem
  rcases pp.dvd_mul.mp d with hr|ht
  · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq pp pr).mp hr))
  · exact mem_insert_of_mem (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨pp,ht,right_ne_zero_of_mul ne⟩,gt⟩)

lemma tail_card {j z : ℕ} (hj : 2 ≤ j) (badz : bad j z) :
    j^8 < (far j z).card := by
  have jp : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  have h : tail j z ≤ (far j z).card / (j:ℝ)^10 := by
    calc
      _ ≤ ∑ _ ∈ far j z, 1/(j:ℝ)^10 := by
        apply sum_le_sum
        intro p hp
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast (le_of_lt (mem_filter.mp hp).2 : j^10 ≤ p))
      _ = _ := by rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  have y := lt_of_lt_of_le badz (mul_le_mul_of_nonneg_left h (sq_nonneg (j:ℝ)))
  have u : (j:ℝ)^8 < (far j z).card := by
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity : 0 < (j:ℝ)^10), one_mul] at y
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (j:ℝ))
    rwa [← pow_add]
  exact_mod_cast u

lemma cofactor_large {j r t : ℕ} (hj : 2 ≤ j) (pr : r.Prime)
    (badz : bad j (r*t)) (pt : 0 < t) : 2^(j^8) ≤ t := by
  have lg := tail_card hj badz
  have ct := (card_le_card (far_mul (t:=t) pr j)).trans (card_insert_le _ _)
  have sm := card_le_card (show far j t ⊆ t.primeFactors from filter_subset _ _)
  have sz : j^8 ≤ t.primeFactors.card := by omega
  calc
    _ ≤ 2^t.primeFactors.card := Nat.pow_le_pow_right (by decide) sz
    _ = ∏ _ ∈ t.primeFactors, 2 := (prod_const _).symm
    _ ≤ ∏ p ∈ t.primeFactors, p := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      exact fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
    _ ≤ t := Nat.le_of_dvd pt (Nat.prod_primeFactors_dvd _)

lemma cofactor_weak {j r t : ℕ} (hj : 2 ≤ j) (pr : r.Prime)
    (badz : bad j (r*t)) : weakBad j t := by
  let S := far j (r*t)
  have hsub : S.erase r ⊆ far j t := by
    intro q hq
    obtain ⟨he,hi⟩ := mem_erase.mp hq
    exact (mem_insert.mp (far_mul pr j hi)).resolve_left he
  have ub : (∑ p ∈ S.erase r, 1/(p:ℝ)) ≤ tail j t :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have tp : tail j (r*t) ≤ tail j t + 1/(j:ℝ)^10 := by
    by_cases mem : r ∈ S
    · have lo : j^10 < r := (mem_filter.mp mem).2
      have p : 0 < j := by omega
      rw [tail,← sum_erase_add _ _ mem]
      exact add_le_add ub (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast lo.le))
    · rw [erase_eq_of_notMem mem] at ub
      exact le_add_of_le_of_nonneg ub (by positivity)
  have j2 : (2:ℝ) ≤ j := by exact_mod_cast hj
  have jp : (0:ℝ) < j := by linarith
  have hsmall : (j:ℝ)^2*(1/(j:ℝ)^10) ≤ 1/2 := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2),one_mul]
    have e : (2:ℝ) ≤ (j:ℝ)^8 := by exact_mod_cast hj.trans (Nat.le_self_pow (by decide : 8 ≠ 0) j)
    exact (mul_le_mul_of_nonneg_left e (sq_nonneg _)).trans_eq (by ring)
  have total := mul_le_mul_of_nonneg_left tp (sq_nonneg (j:ℝ))
  unfold bad at badz
  unfold weakBad
  linarith

end
end PrimeStream.Sieve

namespace PrimeStream.Sieve
open Finset Filter Packing
noncomputable section

def extraHits (j n z : ℕ) : Finset ℕ :=
  (far j z).biUnion fun p => (Ioc 0 n).filter (p ∣ ·)

lemma hit_bound (j n z : ℕ) :
    ((extraHits j n z).card:ℝ) ≤ n*tail j z := by
  calc
    _ ≤ ((∑ p ∈ far j z, ((Ioc 0 n).filter (p ∣ ·)).card : ℕ):ℝ) :=
      Nat.cast_le.mpr card_biUnion_le
    _ ≤ _ := by
      rw [Nat.cast_sum,tail,mul_sum]
      apply sum_le_sum
      intro p _
      rw [← mul_div_assoc,mul_one]
      exact mult_card _ _

lemma outside_coprime {j n z u : ℕ} (nz : 0 < z) (iu : u ∈ Ioc 0 n)
    (clean : clear (thru (j^10)) u) (free : u ∉ extraHits j n z) :
    u.Coprime z := by
  by_contra bad
  obtain ⟨p,hp,pu,pz⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  rcases le_or_gt p (j^10) with le|gt
  · exact clean p (mem_thru.mpr ⟨le,hp⟩) pu
  · exact free (mem_biUnion.mpr ⟨p,mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,pz,nz.ne'⟩,gt⟩,mem_filter.mpr ⟨iu,pu⟩⟩)

lemma account {j k t : ℕ} :
    ((sift (thru (j^10)) ((t:ℝ)/2)).card:ℝ) ≤
      (candidates k t).card + ((t:ℝ)/2)*(tail j (v (k+1))+tail j (v (k+2))) := by
  let A := candidates k t
  let B := extraHits j (t/2) (v (k+1))
  let C := extraHits j (t/2) (v (k+2))
  let S := sift (thru (j^10)) ((t:ℝ)/2)
  have sub : S ⊆ A ∪ (B ∪ C) := by
    intro u hu
    by_cases e : u ∈ B ∪ C
    · exact mem_union_right _ e
    rw [mem_union,not_or] at e
    obtain ⟨p,le,clean⟩ := (mem_sift (by positivity : 0 ≤ (t:ℝ)/2)).mp hu
    have small : u ≤ t/2 := by
      apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr
      exact_mod_cast (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp le
    have iu : u ∈ Ioc 0 (t/2) := mem_Ioc.mpr ⟨p,small⟩
    exact mem_union_left _ (mem_filter.mpr ⟨iu,outside_coprime (positive _) iu clean e.1,
      outside_coprime (positive _) iu clean e.2⟩)
  have first : S.card ≤ A.card + (B.card+C.card) :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have more (z : ℕ) :
      ((extraHits j (t/2) z).card:ℝ) ≤ ((t:ℝ)/2)*tail j z := by
    apply (hit_bound _ _ _).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.cast_div_le (α:=ℝ) (m:=t) (n:=2)))
      (by unfold tail; exact sum_nonneg fun _ _ => by positivity)
  have ee : (S.card:ℝ) ≤ (A.card:ℝ)+((B.card:ℝ)+C.card) := by exact_mod_cast first
  rw [mul_add]
  exact ee.trans (add_le_add le_rfl (add_le_add (more _) (more _)))

def Level (A j : ℕ) : Prop :=
  0 < A ∧ 2048 ≤ j ∧ A ≤ j ∧ 4 ≤ (A:ℝ)*j*density (thru ((2*j)^10))

theorem levels : ∃ A : ℕ, ∀ᶠ j : ℕ in atTop, Level A j := by
  obtain ⟨A,pos,ev⟩ := density_scale
  refine ⟨A,?_⟩
  filter_upwards [eventually_ge_atTop 2048,eventually_ge_atTop A,ev] with j hj jA h
  exact ⟨pos,hj,jA,h⟩

lemma vacancy {A j k t : ℕ} (h : Level A j)
    (x : ¬ bad (2*j) (v (k+1))) (y : ¬ bad (2*j) (v (k+2)))
    (size : 2^(j^8) ≤ t) :
    t ≤ 2*(A*j)*(candidates k t).card := by
  obtain ⟨pa,hj,low,d⟩ := h
  have pj : 0 < j := by omega
  let S := thru ((2*j)^10)
  let w := (t:ℝ)/2
  have wx : 0 ≤ w := by unfold w; positivity
  have po : 0 < (A:ℝ)*j := by positivity
  have small (z : ℕ) (good : ¬bad (2*j) z) : (A:ℝ)*j*tail (2*j) z ≤ 1/2 := by
    unfold bad at good
    push_cast at good
    have um : (j:ℝ)^2 * tail (2*j) z ≤ 1/4 := by linarith only [good]
    have lt : (A:ℝ) ≤ j := by exact_mod_cast low
    have ht : 0 ≤ tail (2*j) z := sum_nonneg fun _ _ => by positivity
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right lt (by positivity)) ht) (by linarith only [um])
  have hit : (A:ℝ)*j * (w*(tail (2*j) (v (k+1))+tail (2*j) (v (k+2)))) ≤ w := by
    have le : (A:ℝ)*j*tail (2*j) (v (k+1)) + (A:ℝ)*j*tail (2*j) (v (k+2)) ≤ 1 :=
      by linarith only [small _ x, small _ y]
    linarith only [mul_le_mul_of_nonneg_right le wx]
  have hx : (2:ℝ)^(j^8) ≤ 2*w := by
    have e : 2*w = (t:ℝ) := by unfold w; ring
    rw [e]
    exact_mod_cast size
  have loss : (A:ℝ)*j*(√w*err S) ≤ w :=
    loss_bound hj low hx (thru_prime _) (fun _ hp => (mem_thru.mp hp).1)
  have ee : w*density S - ((sift S w).card:ℝ) ≤ √w*err S :=
    (abs_sub_le_iff.mp (discrepancy (thru_prime _) wx)).2
  have step : ((sift S w).card:ℝ) ≤ (candidates k t).card +
      w*(tail (2*j) (v (k+1))+tail (2*j) (v (k+2))) := account
  have d' : 4 ≤ (A:ℝ)*j*density S := d
  have final : (2:ℝ)*w ≤ (A:ℝ)*j*(candidates k t).card := by
    linarith only [mul_le_mul_of_nonneg_left ee po.le, mul_le_mul_of_nonneg_left step po.le,
      mul_le_mul_of_nonneg_right d' wx,loss,hit]
  have hd : (t:ℝ) ≤ 2*((A:ℝ)*j)*(candidates k t).card := by
    unfold w at final
    linarith only [final, (show 0 ≤ (A:ℝ)*j*(candidates k t).card by positivity)]
  exact_mod_cast hd
end
end PrimeStream.Sieve

/-! Uniform reciprocal-tail control at every finite prefix. -/
namespace PrimeStream.Sieve
open Finset Filter Packing
noncomputable section
open scoped Classical

def sick (j N : ℕ) := (range N).filter fun i => bad j (v i)

def safe (j k : ℕ) : Prop :=
  ¬ bad (2*j) (v (k+1)) ∧ ¬ bad (2*j) (v (k+2))

def spoilt (j N : ℕ) := (range N).filter fun k => k+3 < N ∧ ¬safe j k

lemma spoilt_count (j N : ℕ) : (spoilt j N).card ≤ 2*(sick (2*j) N).card := by
  let side (d : ℕ) := (range N).filter fun i => i+d ∈ sick (2*j) N
  have b (d : ℕ) : (side d).card ≤ (sick (2*j) N).card := by
    apply card_le_card_of_injOn (·+d)
    · exact fun _ h => (mem_filter.mp h).2
    · exact fun _ _ _ _ h => Nat.add_right_cancel h
  have sub : spoilt j N ⊆ side 1 ∪ side 2 := by
    intro k hk
    obtain ⟨m,lt,ns⟩ := mem_filter.mp hk
    by_cases h : bad (2*j) (v (k+1))
    · exact mem_union_left _ (mem_filter.mpr ⟨m,mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩⟩)
    · have q : bad (2*j) (v (k+2)) := Classical.byContradiction fun no => ns ⟨h,no⟩
      exact mem_union_right _ (mem_filter.mpr ⟨m,mem_filter.mpr ⟨mem_range.mpr (by omega),q⟩⟩)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (b 1) (b 2)))

lemma good_small {j z : ℕ} (h : z ≤ j^10) : ¬bad j z := by
  have e : far j z = ∅ := by
    apply eq_empty_of_forall_notMem
    intro q hq
    obtain ⟨mem,gt⟩ := mem_filter.mp hq
    obtain ⟨_,d,nz⟩ := Nat.mem_primeFactors.mp mem
    exact (not_lt.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero nz) d).trans h)) gt
  simp [bad,tail,e]

def selection (j N : ℕ) :=
  (range N).filter fun k => k+3 < N ∧ safe j k ∧ bad j (v (k+3))

lemma decomposition (j N : ℕ) (hj : 2 ≤ j) :
    (sick j N).card ≤ (selection j N).card + 2*(sick (2*j) N).card := by
  have b : (sick j N).card ≤ (selection j N ∪ spoilt j N).card := by
    apply card_le_card_of_injOn (·-3)
    · intro i hi
      obtain ⟨m,h⟩ := mem_filter.mp hi
      have ne : 3 ≤ i := by
        by_contra! z
        have small : v i ≤ 3 := by interval_cases i <;> decide
        have u : 3 ≤ j^10 := le_trans (by decide : 3 ≤ 2^10) (Nat.pow_le_pow_left hj _)
        exact good_small (j:=j) (small.trans u) h
      have im := mem_range.mp m
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' ne
      change k+3-3 ∈ selection j N ∪ spoilt j N
      rw [Nat.add_sub_cancel]
      by_cases ok : safe j k
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),im,ok,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),im,ok⟩)
    · intro a ha b hb eq
      have lo (i : ℕ) (hi : i ∈ sick j N) : 3 ≤ i := by
        by_contra! z
        have small : v i ≤ 3 := by interval_cases i <;> decide
        have u : 3 ≤ j^10 := le_trans (by decide : 3 ≤ 2^10) (Nat.pow_le_pow_left hj _)
        exact good_small (j:=j) (small.trans u) (mem_filter.mp hi).2
      have a3 := lo _ ha
      have b3 := lo _ hb
      change a-3 = b-3 at eq
      omega
  exact b.trans ((card_union_le _ _).trans (Nat.add_le_add_left (spoilt_count _ _) _))

theorem recurrence {A j : ℕ} (level : Level A j) (N : ℕ) :
    (j:ℝ)^6 * (sick j N).card ≤
      2*(j:ℝ)^6*(sick (2*j) N).card + 20*(A:ℝ)^2*N := by
  have hj : 2 ≤ j := le_trans (by decide : 2 ≤ 2048) level.2.1
  have pos : 0 < j := by omega
  let F := selection j N
  let Z := F.image (fun k => v (k+3))
  have hit : (Z.card:ℝ) ≤ 10*(2/(j:ℝ)^8)*((A*j:ℕ):ℝ)^2*N := by
    apply thin_outputs (by positivity) (thin_weak j pos 0) (thin_weak j pos 0)
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    obtain ⟨_,lt,ok,b⟩ := mem_filter.mp hk
    obtain ⟨r,pr,d,div⟩ := common k
    obtain ⟨t,e⟩ := div
    have pt : 0 < t := Nat.pos_of_ne_zero fun he =>
      (positive (k+3)).ne' (by rw [e,he,mul_zero])
    have bc : bad j (r*t) := e ▸ b
    exact ⟨k,r,t,lt,rfl,pr,d,e,Nat.zero_le _,cofactor_weak hj pr bc,weak_of_bad b,
      vacancy level ok.1 ok.2 (cofactor_large hj pr bc pt)⟩
  have count : Z.card = F.card := by
    apply card_image_of_injective
    exact fun _ _ e => Nat.add_right_cancel (v_inj e)
  rw [count,Nat.cast_mul] at hit
  have sz : (sick j N).card ≤ F.card + 2*(sick (2*j) N).card := decomposition j N hj
  have cast : ((sick j N).card:ℝ) ≤ F.card + 2*((sick (2*j) N).card:ℝ) := by
    exact_mod_cast sz
  have out : (j:ℝ)^6*F.card ≤ 20*(A:ℝ)^2*N := by
    apply le_trans (mul_le_mul_of_nonneg_left hit (by positivity : (0:ℝ) ≤ (j:ℝ)^6))
    exact le_of_eq (by field_simp; ring)
  linarith only [out,mul_le_mul_of_nonneg_left cast (by positivity : (0:ℝ) ≤ (j:ℝ)^6)]


theorem uniform_tail_at {A K : ℕ} (lev : ∀ j ≥ K, Level A j) (N : ℕ) :
    ∀ j ≥ K, (j:ℝ)^6*(sick j N).card ≤ 21*(A:ℝ)^2*N := by
  let M := (range N).sup v
  have large (j : ℕ) (big : M ≤ j) : sick j N = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨m,b⟩ := mem_filter.mp hi
    have e : v i ≤ M := le_sup (f:=v) m
    exact good_small ((e.trans big).trans (Nat.le_self_pow (by decide) _)) b
  have aux (l : ℕ) : ∀ j ≥ K, M ≤ j+l →
      (j:ℝ)^6*(sick j N).card ≤ 21*(A:ℝ)^2*N := by
    induction l with
    | zero =>
      intro j hj h
      rw [large _ (by omega), card_empty,Nat.cast_zero,mul_zero]
      positivity
    | succ l ih =>
      intro j hj h
      have pos := (lev _ hj).2.1
      have hh := ih (2*j) (by omega) (by omega)
      push_cast at hh
      refine (recurrence (lev j hj) N).trans ?_
      linarith only [hh,(by positivity : (0:ℝ) ≤ (A:ℝ)^2*N)]
  exact fun j hj => aux M j hj (by omega)

/-- Uniform bound over the actual sequence, including the exceptional
prefixes before any fixed prime has appeared. -/
theorem uniform_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ N : ℕ,
      (j:ℝ)^6 * (sick j N).card ≤ C*N := by
  obtain ⟨A,ev⟩ := levels
  obtain ⟨K,hK⟩ := eventually_atTop.1 ev
  have pos := (hK K le_rfl).1
  exact ⟨21*(A:ℝ)^2,by positivity,eventually_atTop.2
    ⟨K,fun j hj N => uniform_tail_at hK N j hj⟩⟩
end
end PrimeStream.Sieve

/-! Counting introductions of new prime divisors. The observation
that the first q-term has the form rq already appears in the public
notes of @vavo. We combine it with the uniform bound at good steps. -/
namespace PrimeStream.Sieve
open Finset Filter Packing
noncomputable section
open scoped Classical

def appeared (N : ℕ) := (range N).biUnion fun i => (v i).primeFactors
def birth (q k : ℕ) : Prop :=
  Nat.Prime q ∧ q ∣ v (k+3) ∧ ∀ i < k+3, ¬q ∣ v i

lemma has_birth {q N : ℕ} (mem : q ∈ appeared N) (hi : 3 < q) :
    ∃ k, k+3 < N ∧ birth q k := by
  obtain ⟨i,small,div⟩ := mem_biUnion.mp mem
  obtain ⟨pq,d,_⟩ := Nat.mem_primeFactors.mp div
  have ex : ∃ t, q ∣ v t := ⟨i,d⟩
  let m := Nat.find ex
  have b : m ≤ i := Nat.find_min' ex d
  have e : q ∣ v m := Nat.find_spec ex
  have big : 3 ≤ m := by
    by_contra! h
    have upper : v m ≤ 3 := by interval_cases m <;> decide
    exact (not_lt.mpr ((Nat.le_of_dvd (positive _) e).trans upper)) hi
  have pre : ∀ l < m, ¬q ∣ v l := fun _ hl => Nat.find_min ex hl
  obtain ⟨k,mk⟩ := Nat.exists_eq_add_of_le' big
  rw [mk] at b pre e
  exact ⟨k,b.trans_lt (mem_range.mp small),pq,e,pre⟩

lemma shape_birth {q k : ℕ} (b : birth q k) :
    ∃ r : ℕ, r.Prime ∧ r ∣ v (k+1) ∧ v (k+3) = r*q := by
  obtain ⟨pq,d,first⟩ := b
  obtain ⟨r,pr,dx,dz⟩ := common k
  have ne : q ≠ r := by
    intro e
    exact first (k+1) (by omega) (e.symm ▸ dx)
  have elig := multiple_rule pr dx (adjacent (k+1))
    (pq.coprime_iff_not_dvd.mpr (first _ (by omega)))
    (pq.coprime_iff_not_dvd.mpr (first _ (by omega)))
  have unusedNow : unused (k+3) (q*r) := by
    intro i hi e
    exact first _ hi (by rw [e]; exact dvd_mul_right _ _)
  have up := (greedy k).2 _ elig unusedNow
  have dn := ((Nat.coprime_primes pr pq).mpr ne.symm).mul_dvd_of_dvd_of_dvd dz d
  exact ⟨r,pr,dx,le_antisymm (by rwa [mul_comm]) (Nat.le_of_dvd (positive _) dn)⟩

lemma unique_birth {p q k : ℕ} (b : birth q k) (a : birth p k) : p = q := by
  obtain ⟨r,_,d,e⟩ := shape_birth b
  have di := a.2.1
  rw [e] at di
  rcases a.1.dvd_mul.mp di with left|right
  · exact (a.2.2 (k+1) (by omega) (left.trans d)).elim
  exact (Nat.prime_dvd_prime_iff_eq a.1 b.1).mp right

lemma choice_bound {A j N k r t : ℕ} (level : Level A j)
    (time : k+3 < N) (pr : r.Prime) (dx : r ∣ v (k+1))
    (e : v (k+3) = r*t) (ok : safe j k) (lg : 2^(j^8) ≤ t) :
    t ≤ 2*(A*j)*N := by
  have den := vacancy level ok.1 ok.2 lg
  have h := demand_at time pr dx e den
  have c : (values N).card = N := by
    rw [values,card_image_of_injective _ v_inj,card_range]
  have bd := (card_le_card h.2.1).trans_eq c
  exact h.2.2.1.trans (Nat.mul_le_mul_left _ bd)

lemma distinct_bound {A j N : ℕ} (level : Level A j)
    (big : 3 ≤ 2*(A*j)*N) (many : 2^(j^8) ≤ 2*(A*j)*N) :
    (appeared N).card ≤ (thru (2*(A*j)*N)).card + (spoilt j N).card := by
  let L := 2*(A*j)*N
  let Q := appeared N \ thru L
  have step (q : ℕ) (hq : q ∈ Q) : ∃ k ∈ spoilt j N, birth q k := by
    obtain ⟨m,o⟩ := mem_sdiff.mp hq
    have p : q.Prime := by
      obtain ⟨_,_,h⟩ := mem_biUnion.mp m
      exact (Nat.mem_primeFactors.mp h).1
    have lt : L < q := not_le.mp (fun h => o (mem_thru.mpr ⟨h,p⟩))
    obtain ⟨k,sm,b⟩ := has_birth m (big.trans_lt lt)
    refine ⟨k,mem_filter.mpr ⟨mem_range.mpr (by omega),sm,?_⟩,b⟩
    intro ok
    obtain ⟨r,pr,dx,e⟩ := shape_birth b
    exact (not_le_of_gt lt) (choice_bound level sm pr dx e ok (many.trans lt.le))
  choose! k hk bk using step
  have small : Q.card ≤ (spoilt j N).card := by
    apply card_le_card_of_injOn k (fun _ h => hk _ h)
    intro p hp q hq e
    have bp := bk p hp
    rw [e] at bp
    exact unique_birth (bk q hq) bp
  have inc : appeared N ⊆ thru L ∪ Q := by
    intro q hq
    by_cases m : q ∈ thru L
    · exact mem_union_left _ m
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hq,m⟩)
  exact (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add_left small _))
end
end PrimeStream.Sieve

namespace PrimeStream.Sieve
open Finset Filter Packing
noncomputable section

/-- Fix the level once. This covers every prefix, not just sufficiently
long prefixes. -/
lemma choose_level {δ : ℝ} (pos : 0 < δ) :
    ∃ A j : ℕ, Level A j ∧ ∀ N, ((spoilt j N).card:ℝ) ≤ δ*N := by
  obtain ⟨C,_,z⟩ := uniform_tail
  obtain ⟨A,y⟩ := levels
  obtain ⟨K,hK⟩ := eventually_atTop.1 z
  have a := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).eventually (eventually_ge_atTop (2*C/δ))
  obtain ⟨j,hj,hk,large⟩ := (y.and ((eventually_ge_atTop K).and a)).exists
  refine ⟨A,j,hj,?_⟩
  intro N
  have lo : (0:ℝ) < j := by have := hj.2.1; exact_mod_cast (show 0 < j by omega)
  have high : 2*C ≤ (j:ℝ)*δ := (div_le_iff₀ pos).mp large
  have jo : j ≤ (2*j)^6 :=
    le_trans (by omega : j ≤ 2*j) (Nat.le_self_pow (by decide) _)
  have c : (j:ℝ) ≤ ((↑(2*j:ℕ)):ℝ)^6 := by exact_mod_cast jo
  have b := (mul_le_mul_of_nonneg_right c (by positivity :
      (0:ℝ) ≤ (sick (2*j) N).card)).trans (hK (2*j) (by omega) N)
  have count : ((spoilt j N).card:ℝ) ≤ 2*(sick (2*j) N).card := by
    exact_mod_cast spoilt_count j N
  apply le_of_mul_le_mul_left _ lo
  linarith only [b, mul_le_mul_of_nonneg_left count lo.le,
    mul_le_mul_of_nonneg_right high (by positivity : (0:ℝ) ≤ N)]

/-- There are sublinearly many prime divisors among all terms of
a prefix, even though the terms have no a priori common size bound. -/
theorem sparse_births {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ((appeared N).card:ℝ) ≤ δ*N := by
  obtain ⟨A,j,hj,hbad⟩ := choose_level (half_pos pos)
  let L := 2*(A*j)
  have lp : 0 < L := by
    have p := hj.1
    have q : 0 < j := lt_of_lt_of_le (by decide : 0 < 2048) hj.2.1
    unfold L
    positivity
  have lr : 0 < (L:ℝ) := by exact_mod_cast lp
  obtain ⟨K,hK⟩ := eventually_atTop.1
    (prime_scarce (δ/2/L) (by positivity))
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop 3, eventually_ge_atTop (2^(j^8))]
    with N big three large
  have step : N ≤ L*N := Nat.le_mul_of_pos_left _ lp
  have b := distinct_bound (N:=N) hj (three.trans step) (large.trans step)
  have a := hK (L*N) (big.trans step)
  rw [Nat.cast_mul L N] at a
  have e : δ/2/L*((L:ℝ)*N) = δ/2*N := by field_simp
  rw [e] at a
  have up : ((appeared N).card:ℝ) ≤ (thru (L*N)).card + ((spoilt j N).card:ℝ) := by
    exact_mod_cast b
  linarith only [a,hbad N,up]
end
end PrimeStream.Sieve

namespace PrimeStream.Sieve
open Finset Filter Packing
noncomputable section
open scoped Classical

lemma reciprocal_density {s : Finset ℕ} (ps : primes s) :
    density s * ∑ p ∈ s, 1/(p:ℝ) ≤ 1 - density s := by
  induction s using Finset.induction_on with
  | empty => simp [density]
  | insert p s hp ih =>
    have h : primes s := fun q hq => ps q (mem_insert_of_mem hq)
    have ip := ih h
    have e : density (insert p s) = (1-1/(p:ℝ))*density s := prod_insert hp
    have lo : density (insert p s) ≤ density s := by
      rw [e]
      exact mul_le_of_le_one_left (density_pos h).le (sub_le_self _ (by positivity))
    rw [sum_insert hp]
    have nn : (0:ℝ) ≤ 1/(p:ℝ) + ∑ q ∈ s, 1/(q:ℝ) :=
      add_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity))
    apply (mul_le_mul_of_nonneg_right lo nn).trans
    rw [e]
    linarith only [ip]

lemma tiny_density {δ : ℝ} (pos : 0 < δ) :
    ∃ s : Finset ℕ, primes s ∧ density s < δ := by
  by_contra! h
  apply Nat.Primes.not_summable_one_div
  apply summable_of_sum_le (c:=1/δ) (by intro i; exact Nat.one_div_cast_nonneg _)
  intro u
  let s := u.image (fun p : Nat.Primes => (p:ℕ))
  have prime : primes s := by
    intro q hq
    obtain ⟨p,_,rfl⟩ := mem_image.mp hq
    exact p.prop
  have den := h s prime
  have e : (∑ p ∈ s, 1/(p:ℝ)) = ∑ p ∈ u, 1/((p:ℕ):ℝ) :=
    sum_image (fun _ _ _ _ he => Subtype.ext he)
  rw [← e, le_div_iff₀ pos,mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_right den (sum_nonneg (fun _ _ => by positivity)))
  exact (reciprocal_density prime).trans (sub_le_self _ (density_pos prime).le)

/-- Any small target density for ordinary integers is obtained by
excluding some fixed finite list of prime factors. -/
theorem thin_rough {δ : ℝ} (pos : 0 < δ) :
    ∃ (s : Finset ℕ) (L : ℕ), primes s ∧ Thin δ L (clear s) := by
  obtain ⟨s,hp,sm⟩ := tiny_density pos
  have d := sub_pos.mpr sm
  obtain ⟨L,ge⟩ := exists_nat_gt ((err s / (δ-density s))^2)
  refine ⟨s,L,hp,?_⟩
  intro n hn
  have e : sift s n = (Ioc 0 n).filter (clear s) := by
    simp only [sift,Nat.floor_natCast]
  rw [← e]
  have high : err s / (δ-density s) ≤ √(n:ℝ) :=
    Real.le_sqrt_of_sq_le (ge.le.trans (by exact_mod_cast hn))
  have est := mul_le_mul_of_nonneg_left ((div_le_iff₀ d).mp high) (Real.sqrt_nonneg (n:ℝ))
  rw [← mul_assoc,Real.mul_self_sqrt (by positivity)] at est
  have ub := (abs_le.mp (discrepancy hp (by positivity : 0 ≤ (n:ℝ)))).2
  linarith only [est,ub]
end
end PrimeStream.Sieve

namespace PrimeStream.Sieve
open Finset Packing Filter
noncomputable section
open scoped Classical

def rough (s : Finset ℕ) (N : ℕ) := (values N).filter (clear s)
def early (j N : ℕ) := values 3 ∪ (spoilt j N).image (fun k => v (k+3))
def smallTimes (T N : ℕ) := (appeared N ×ˢ Ioc 0 T).image (fun b => b.1*b.2)

lemma values_size (N : ℕ) : (values N).card = N := by
  rw [values,card_image_of_injective _ v_inj,card_range]

lemma before_bound (j N : ℕ) : (early j N).card ≤ 3+(spoilt j N).card := by
  apply le_trans (card_union_le _ _)
  exact Nat.add_le_add (values_size _).le card_image_le

lemma large_step {j N z : ℕ} (hz : z ∈ values N) (old : z ∉ early j N) :
    ∃ k, k+3 < N ∧ z = v (k+3) ∧ safe j k := by
  obtain ⟨i,h,m⟩ := mem_image.mp hz
  have small := mem_range.mp h
  have le : 3 ≤ i := by
    by_contra! e
    exact old (mem_union_left _ (mem_image.mpr ⟨i,mem_range.mpr e,m⟩))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' le
  refine ⟨k,small,m.symm,?_⟩
  by_contra nope
  exact old (mem_union_right _ (mem_image.mpr ⟨k,mem_filter.mpr
    ⟨mem_range.mpr (by omega),small,nope⟩,m⟩))

lemma split_estimate (Z E H : Finset ℕ) :
    (Z.card:ℝ) ≤ (E.card:ℝ) + H.card + ((Z \ (E ∪ H)).card:ℝ) := by
  have sub : Z ⊆ (E ∪ H) ∪ (Z \ (E ∪ H)) := by
    intro x h
    by_cases y : x ∈ E ∪ H
    · exact mem_union_left _ y
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,y⟩)
  have hc : Z.card ≤ E.card + H.card + (Z \ (E ∪ H)).card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  exact_mod_cast hc

theorem rough_bound {j A L T : ℕ} {d : ℝ} {s : Finset ℕ} (lev : Level A j)
    (hd : 0 ≤ d) (thin : Thin d L (clear s)) (tl : L ≤ T) (large : 2^(j^8) ≤ T) (N : ℕ) :
    ((rough s N).card:ℝ) ≤ ((3:ℝ) + (spoilt j N).card) + (appeared N).card*(T:ℝ)
      + 10*d*((A*j:ℕ):ℝ)^2*N := by
  let Z := rough s N \ (early j N ∪ smallTimes T N)
  have sm : (smallTimes T N).card ≤ (appeared N).card*T := by
    apply le_trans card_image_le
    rw [card_product,Nat.card_Ioc,Nat.sub_zero]
  apply le_trans (split_estimate _ (early j N) (smallTimes T N))
  apply add_le_add (add_le_add (by exact_mod_cast before_bound j N) (by exact_mod_cast sm))
  apply thin_outputs hd thin thin
  intro z hz
  obtain ⟨hr,mem⟩ := mem_sdiff.mp hz
  obtain ⟨hit,clearZ⟩ := mem_filter.mp hr
  obtain ⟨k,time,zv,ok⟩ := large_step hit (fun e => mem (mem_union_left _ e))
  obtain ⟨r,pr,dx,div⟩ := common k
  obtain ⟨t,e⟩ := div
  have eq := zv.trans e
  have pos : 0 < t := Nat.pos_of_ne_zero fun he =>
    (positive _).ne' (e.trans (by rw [he,mul_zero]))
  have seen : r ∈ appeared N := mem_biUnion.mpr ⟨k+1,mem_range.mpr (by omega),
    Nat.mem_primeFactors.mpr ⟨pr,dx,(positive _).ne'⟩⟩
  have ge : T ≤ t := by
    by_contra! less
    exact mem (mem_union_right _ (mem_image.mpr ⟨(r,t),
      mem_product.mpr ⟨seen,mem_Ioc.mpr ⟨pos,less.le⟩⟩,eq.symm⟩))
  refine ⟨k,r,t,time,zv,pr,dx,eq,tl.trans ge,?_,clearZ,vacancy lev ok.1 ok.2 (large.trans ge)⟩
  intro p hp dp
  exact clearZ p hp (eq.symm ▸ dvd_mul_of_dvd_right dp r)
end
end PrimeStream.Sieve

namespace PrimeStream.Sieve
open Finset Filter Packing
noncomputable section
open scoped Classical

lemma late_constant (c : ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c ≤ ε*n := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (eventually_ge_atTop (c/ε))] with n hn
  rw [mul_comm]
  exact (div_le_iff₀ pos).mp hn

/-- For each target error one finite set of primes suffices to hit all
but that fraction of the values, on every sufficiently long prefix. -/
theorem rare_rough {δ : ℝ} (pos : 0 < δ) :
    ∃ s : Finset ℕ, primes s ∧
      ∀ᶠ N : ℕ in atTop, ((rough s N).card:ℝ) ≤ δ*N := by
  let e := δ/4
  have ep : 0 < e := by unfold e; positivity
  obtain ⟨A,j,hj,hbad⟩ := choose_level ep
  let D : ℝ := ((A*j:ℕ):ℝ)
  have dp : 0 < D := by
    have x := hj.1
    have y : 0 < j := lt_of_lt_of_le (by decide) hj.2.1
    unfold D
    positivity
  let d := e/(10*D^2)
  have hp : 0 < d := by unfold d; positivity
  obtain ⟨s,L,prime,thin⟩ := thin_rough hp
  let T := max L (2^(j^8))
  have lg : 2^(j^8) ≤ T := le_max_right _ _
  have tr : (0:ℝ) < T := by exact_mod_cast lt_of_lt_of_le (by positivity) lg
  refine ⟨s,prime,?_⟩
  filter_upwards [sparse_births (show 0 < e/T by positivity), late_constant 3 ep]
    with N small late
  have a : ((appeared N).card:ℝ) * T ≤ e*N := by
    apply le_trans (mul_le_mul_of_nonneg_right small tr.le)
    exact le_of_eq (by field_simp)
  have b : 10*d*D^2*N = e*N := by unfold d; field_simp
  refine (rough_bound hj hp.le thin (le_max_left _ _) lg N).trans ?_
  change (3+(spoilt j N).card:ℝ) + (appeared N).card*(T:ℝ) + 10*d*D^2*N ≤ δ*N
  have eh : e*N + e*N + e*N + e*N = δ*N := by unfold e; ring
  linarith only [a,b,hbad N,late,eh]
end
end PrimeStream.Sieve

namespace PrimeStream.Sieve
open Finset Packing
noncomputable section
open scoped Classical

/-- At a good step we can try any prime divisor of the first
predecessor, whether or not it actually divides the output. -/
lemma trial {A j r N k t : ℕ} (lev : Level A j) (time : k+3 < N)
    (ok : safe j k) (pr : r.Prime) (d : r ∣ v (k+1))
    (lg : 2^(j^8) ≤ t) (many : 2*(A*j)*N < t) :
    v (k+3) < r*t := by
  by_contra! high
  have sub : asked k t r ⊆ values N := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨i,cx,cy⟩ := mem_filter.mp hu
    obtain ⟨pos,le⟩ := mem_Ioc.mp i
    have lt : u*r < v (k+3) := by
      refine lt_of_lt_of_le ?_ high
      rw [mul_comm r]
      exact Nat.mul_lt_mul_of_pos_right (by omega) pr.pos
    have old : ¬unused (k+3) (u*r) :=
      fun h => (not_le_of_gt lt) ((greedy k).2 _ (multiple_rule pr d (adjacent (k+1)) cx cy) h)
    unfold unused at old
    push Not at old
    obtain ⟨i,hi,eq⟩ := old
    exact mem_image.mpr ⟨i,mem_range.mpr (hi.trans time),eq⟩
  have card : (asked k t r).card = (candidates k t).card :=
    card_image_of_injective _ fun _ _ h => Nat.eq_of_mul_eq_mul_right pr.pos h
  have m := card_le_card sub
  rw [card, values_size] at m
  exact (not_le_of_gt many)
    ((vacancy lev ok.1 ok.2 lg).trans (Nat.mul_le_mul_left _ m))

def high (C N : ℕ) := (range N).filter (fun i => C*N < v i)

theorem height_count {A j N : ℕ} {s : Finset ℕ} (h : Level A j) (ps : primes s)
    (lg : 2^(j^8) ≤ N) :
    (high (s.sup id * (2*(A*j)+1)) N).card ≤
      3+(spoilt j N).card+(rough s N).card := by
  let C := s.sup id * (2*(A*j)+1)
  let I := high C N
  let F := I.filter (fun i => v i ∈ early j N)
  let G := I.filter (fun i => v i ∉ early j N)
  have eq : F.card+G.card = I.card := card_filter_add_card_filter_not _
  have fst : F.card ≤ (early j N).card :=
    card_le_card_of_injOn v (fun _ h => (mem_filter.mp h).2) v_inj.injOn
  have snd : G.card ≤ (rough s N).card := by
    apply card_le_card_of_injOn (fun i => v (i-2)) _ _
    · intro i hi
      obtain ⟨it,free⟩ := mem_filter.mp hi
      obtain ⟨m,lt⟩ := mem_filter.mp it
      obtain ⟨k,time,e,ok⟩ := large_step (mem_image_of_mem v m) free
      have ei := v_inj e
      subst i
      have a : k+3-2 = k+1 := by omega
      change v (k+3-2) ∈ rough s N
      rw [a]
      refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_range.mpr (by omega)),?_⟩
      intro r hr d
      let t := (2*(A*j)+1)*N
      have po := lt_of_lt_of_le (by positivity : 0 < 2^(j^8)) lg
      have many : 2*(A*j)*N < t := by unfold t; rw [add_mul,one_mul]; omega
      have big : 2^(j^8) ≤ t :=
        lg.trans (Nat.le_mul_of_pos_left N (by positivity))
      have win := trial h time ok (ps r hr) d big many
      have ub : r * t ≤ C*N := by
        unfold C t
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_sup (f:=id) hr))
      exact (not_le_of_gt lt) (win.le.trans ub)
    · intro i hi b hb eq
      have gi (x : ℕ) (hx : x ∈ G) : 3 ≤ x := by
        obtain ⟨m,nn⟩ := mem_filter.mp hx
        obtain ⟨_,_,e,_⟩ := large_step (mem_image_of_mem v (mem_filter.mp m).1) nn
        have := v_inj e
        omega
      have a := gi i hi
      have d := gi b hb
      have k : i-2 = b-2 := v_inj eq
      omega
  exact eq.ge.trans (Nat.add_le_add (fst.trans (before_bound _ _)) snd)
end
end PrimeStream.Sieve

namespace PrimeStream.Sieve
open Finset Filter Packing OMA.S_oeis_a256224
noncomputable section

/-- Tightness of all normalized empirical distributions of A256224.
One cutoff works at every sufficiently large prefix length, chosen
before that length is specified. No hypothesis on missing terms. -/
theorem tight : ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ᶠ N : ℕ in atTop,
    (((range N).filter (fun i => C*N < a (i+1))).card:ℝ) ≤ ε*N := by
  intro ε pos
  let δ := ε/3
  have p : 0 < δ := by unfold δ; positivity
  obtain ⟨A,j,lev,ok⟩ := choose_level p
  obtain ⟨s,ps,few⟩ := rare_rough p
  let C := s.sup id * (2*(A*j)+1)
  refine ⟨C,?_⟩
  filter_upwards [eventually_ge_atTop (2^(j^8)),few,late_constant 3 p] with N lg f hc
  have cap : ((high C N).card:ℝ) ≤ 3+((spoilt j N).card:ℝ)+(rough s N).card := by
    exact_mod_cast height_count lev ps lg
  have eq : (range N).filter (fun i => C*N < a (i+1)) = high C N := by
    ext i
    simp only [high,mem_filter,original]
  rw [eq]
  have z := ok N
  unfold δ at z f hc
  linarith only [cap,z,f,hc]

end
end PrimeStream.Sieve

namespace PrimeStream.Sieve
open Finset Filter Packing OMA.S_oeis_a256224
noncomputable section
open scoped Classical

/-- Run the greedy comparison on the subcollection having a prescribed
extra factor p. If the output is too large, each trial consumes one of
the already seen positions divisible by p. -/
lemma promoted {A j p r N k t : ℕ} (lev : Level A j) (time : k+3 < N)
    (ok : safe j k) (pr : r.Prime) (d : r ∣ v (k+1)) (pp : p.Prime)
    (px : ¬ p ∣ v (k+1)) (py : ¬ p ∣ v (k+2))
    (lg : 2^(j^8) ≤ t) (many : 2*(A*j)*(waiting p N).card < t) :
    v (k+3) < r*p*t := by
  by_contra! high
  let P := (candidates k t).image fun u => p*u*r
  have sub : P ⊆ (waiting p N).image (fun i => v (i+1)) := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨iu,cx,cy⟩ := mem_filter.mp hu
    obtain ⟨pos,le⟩ := mem_Ioc.mp iu
    have lt : p*u*r < v (k+3) := by
      refine lt_of_lt_of_le ?_ high
      rw [mul_assoc r p, mul_comm r]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left (by omega) pp.pos) pr.pos
    have rule' := multiple_rule pr d (adjacent (k+1))
      ((pp.coprime_iff_not_dvd.mpr px).mul_left cx) ((pp.coprime_iff_not_dvd.mpr py).mul_left cy)
    have old : ¬unused (k+3) (p*u*r) :=
      fun h => (not_le_of_gt lt) ((greedy k).2 _ rule' h)
    unfold unused at old
    push Not at old
    obtain ⟨i,hi,eq⟩ := old
    have div : p ∣ v i := eq.symm ▸ dvd_mul_of_dvd_left (dvd_mul_right p u) r
    cases i with
    | zero => exact (pp.not_dvd_one div).elim
    | succ i => exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),div⟩,eq⟩
  have card : P.card = (candidates k t).card :=
    card_image_of_injective _ fun _ _ h =>
      Nat.eq_of_mul_eq_mul_left pp.pos (Nat.eq_of_mul_eq_mul_right pr.pos h)
  have m : (candidates k t).card ≤ (waiting p N).card :=
    card.ge.trans ((card_le_card sub).trans card_image_le)
  exact (not_le_of_gt many)
    ((vacancy lev ok.1 ok.2 lg).trans (Nat.mul_le_mul_left _ m))

end
end PrimeStream.Sieve

namespace PrimeStream.Sieve
open Finset Filter Packing OMA.S_oeis_a256224
noncomputable section
open scoped Classical

/-- Either p is frequent, or essentially all outputs are small
because the unused promoted candidates impose a low ceiling. -/
theorem promoted_count {j A p N : ℕ} {s : Finset ℕ} (lev : Level A j)
    (ps : primes s) (pp : p.Prime) :
    N ≤ 3+(spoilt j N).card+(rough s N).card+2*(waiting p N).card+
       s.sup id * p * (2*(A*j)*(waiting p N).card+2^(j^8)) := by
  let t := 2*(A*j)*(waiting p N).card+2^(j^8)
  let L := s.sup id * p * t
  let B := (range N).filter fun i => clear s (v (i+1)) ∧ i+1<N
  let E := early j N ∪ B.image (fun k => v (k+3))
  let U := (waiting p N).image (fun k => v (k+3))
  let V := (waiting p N).image (fun k => v (k+2))
  have small : B.card ≤ (rough s N).card := by
    apply card_le_card_of_injOn (fun i => v (i+1)) _ _
    · intro i hi
      obtain ⟨_,cl,lt⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_range.mpr lt),cl⟩
    · exact fun _ _ _ _ e => Nat.add_right_cancel (v_inj e)
  have sub : values N ⊆ E ∪ (U ∪ V) ∪ range L := by
    intro z hz
    by_cases h : z ∈ early j N
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h))
    obtain ⟨k,time,rfl,ok⟩ := large_step hz h
    have rk : k ∈ range N := mem_range.mpr (by omega)
    by_cases px : p ∣ v (k+1)
    · exact mem_union_left _ (mem_union_right _ (mem_union_left _
        (mem_image_of_mem _ (mem_filter.mpr ⟨rk,px⟩))))
    by_cases py : p ∣ v (k+2)
    · exact mem_union_left _ (mem_union_right _ (mem_union_right _
        (mem_image.mpr ⟨k+1,mem_filter.mpr ⟨mem_range.mpr (by omega),py⟩,rfl⟩)))
    by_cases cl : clear s (v (k+1))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image_of_mem _ (mem_filter.mpr ⟨rk,cl,by omega⟩))))
    unfold clear at cl
    push Not at cl
    obtain ⟨r,hr,hd⟩ := cl
    have win := promoted (t:=t) lev time ok (ps r hr) hd pp px py
      (Nat.le_add_left _ _) (by unfold t; exact Nat.lt_add_of_pos_right (by positivity))
    have ub : r * p * t ≤ L :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_sup (f:=id) hr))
    exact mem_union_right _ (mem_range.mpr (win.trans_le ub))
  have hs : E.card ≤ 3+(spoilt j N).card+(rough s N).card :=
    (card_union_le _ _).trans
      (Nat.add_le_add (before_bound _ _) (card_image_le.trans small))
  have hu : (U ∪ V).card ≤ 2*(waiting p N).card := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  exact (values_size N).ge.trans ((card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hs hu)) (card_range _).le)))

end
end PrimeStream.Sieve

namespace PrimeStream.Sieve
open Finset Filter Packing OMA.S_oeis_a256224
noncomputable section
open scoped Classical

lemma frequency_bound {X Y T N W U V p K : ℕ} (pp : 1 ≤ p)
    (lg : (K + 16 + 4*Y*T + 2*Y*X)*p ≤ N)
    (su : 8*U ≤ N) (sv : 8*V ≤ N)
    (cnt : N ≤ 3+U+V+2*W+Y*p*(X*W+T)) :
    N ≤ (K + 16 + 4*Y*T + 2*Y*X)*p*W := by
  have a : 12 + 4*Y*p*T ≤ N := by
    nlinarith only [lg,pp, Nat.zero_le (K*p),Nat.zero_le (Y*X*p)]
  have b : N ≤ (4 + 2*Y*p*X)*W := by
    nlinarith only [a,su,sv,cnt]
  apply b.trans
  apply Nat.mul_le_mul_right
  nlinarith only [pp,Nat.zero_le (K*p),Nat.zero_le (Y*T*p)]

/-- One absolute constant works simultaneously at every prime and at
every prefix of length at least that constant times the prime. -/
theorem uniform_hits : ∃ D : ℕ, 0 < D ∧ ∀ p : ℕ, p.Prime → ∀ N ≥ D*p,
    N ≤ D*p*(waiting p N).card := by
  have δ : 0 < (1:ℝ)/8 := by norm_num
  obtain ⟨A,j,lev,ok⟩ := choose_level δ
  obtain ⟨s,ps,thin⟩ := rare_rough δ
  obtain ⟨K,hK⟩ := eventually_atTop.1 thin
  let X := 2*(A*j)
  let T := 2^(j^8)
  let Y := s.sup id
  let D := K + 16 + 4*Y*T + 2*Y*X
  refine ⟨D,by unfold D; positivity,?_⟩
  intro p pp N lg
  have kN : K ≤ N := calc
    K ≤ D := by unfold D; omega
    _ ≤ D*p := Nat.le_mul_of_pos_right _ pp.pos
    _ ≤ N := lg
  have sm {n : ℕ} (w : (n:ℝ) ≤ 1/8*(N:ℝ)) : 8*n ≤ N := by
    have a : 8*(n:ℝ) ≤ N := by linarith
    exact_mod_cast a
  exact frequency_bound (K:=K) (X:=X) (T:=T) (Y:=Y) pp.pos lg (sm (ok N)) (sm (hK N kN))
    (promoted_count lev ps pp)

end
end PrimeStream.Sieve

namespace PrimeStream.Sieve
open Finset Filter Packing OMA.S_oeis_a256224
noncomputable section

lemma tail_multiple {D : ℕ} (hd : 0 < D) :
    ∃ A K : ℕ, ∀ N ≥ K, 8*D*(scarce (N+3) (A*N)).card ≤ N := by
  have pos : (0:ℝ) < 16*D := by positivity
  obtain ⟨C,hh⟩ := tight (1/(16*D)) (by positivity)
  obtain ⟨K,hK⟩ := eventually_atTop.1 hh
  refine ⟨2*C,K+3,?_⟩
  intro N hn
  have le : N+3 ≤ 2*N := by omega
  have sub : scarce (N+3) (2*C*N) ⊆
      (range (N+3)).filter (fun i => C*(N+3) < a (i+1)) := by
    intro i hi
    obtain ⟨lt,gt⟩ := mem_filter.mp hi
    have h : C*(N+3) ≤ 2*C*N := by
      rw [mul_comm 2,mul_assoc]
      exact Nat.mul_le_mul_left _ le
    refine mem_filter.mpr ⟨lt,?_⟩
    rw [original]
    exact h.trans_lt gt
  have small := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card sub)).trans (hK (N+3) (by omega))
  rw [one_div,inv_mul_eq_div] at small
  have eq := (le_div_iff₀ pos).mp small
  have z : ((N+3:ℕ):ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast le
  have e : 8*(D:ℝ)*((scarce (N+3) (2*C*N)).card:ℝ) ≤ N := by linarith
  exact_mod_cast e

/-- All positive multiples of a fixed prime whose other prime divisors
have small reciprocal mass occur, at uniformly linear time. There is
no restriction on the exponents or on the number of factors. -/
theorem abundant_support (p : ℕ) (hp : p.Prime) :
    ∃ E : ℕ, 0 < E ∧ ∀ m : ℕ, 0 < m → p ∣ m → (E:ℝ)*cost p m ≤ 1 →
      ∃ n, 1 ≤ n ∧ n ≤ E*m ∧ a n = m := by
  obtain ⟨D,d,hit⟩ := uniform_hits
  let B := D*p
  have b : 0 < B := Nat.mul_pos d hp.pos
  obtain ⟨A,K,h⟩ := tail_multiple b
  let L := K+B
  let E := L+4*B+3+8*B*A
  have free : ∀ N ≥ L, N ≤ B*(waiting p N).card :=
    fun N hn => hit p hp N ((Nat.le_add_left _ _).trans hn)
  have low : ∀ N ≥ L, 8*B*(scarce (N+3) (A*N)).card ≤ N :=
    fun N hn => h N ((Nat.le_add_right _ _).trans hn)
  refine ⟨E,by unfold E; positivity,?_⟩
  intro m hm dpm small
  have cmp : 8*(B:ℝ)*A ≤ E := by exact_mod_cast (show 8*B*A ≤ E by unfold E; omega)
  have pq : 0 ≤ cost p m := by unfold cost; positivity
  obtain ⟨n,hn,hb,eq⟩ := linear_hit hp b free low m hm dpm
    ((mul_le_mul_of_nonneg_right cmp pq).trans small)
  exact ⟨n,hn,hb.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)),eq⟩

end
end PrimeStream.Sieve

namespace PrimeStream.Dual
open Finset OMA.S_oeis_a256224
noncomputable section

/-- A blocker q at the earlier or later predecessor costs just one
q-position. Two different p-positions cannot be adjacent. -/
def paid (p q N : ℕ) := (waiting p N).filter fun i => q ∣ v (i+1) ∨ q ∣ v (i+2)

theorem price (p q N : ℕ) (pp : p.Prime) :
    (paid p q N).card ≤ (waiting q (N+1)).card := by
  let g (i : ℕ) := if q ∣ v (i+1) then i else i+1
  have atp {i : ℕ} (hi : i ∈ paid p q N) : p ∣ v (i+1) :=
    (mem_filter.mp (mem_filter.mp hi).1).2
  have same {i j : ℕ} (hi : i ∈ paid p q N) (hj : j ∈ paid p q N) : i+1 ≠ j := by
    rintro rfl
    have h := Nat.dvd_gcd (atp hi) (atp hj)
    rw [adjacent (i+1)] at h
    exact pp.not_dvd_one h
  apply card_le_card_of_injOn g
  · intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    have t := mem_range.mp (mem_filter.mp a).1
    refine mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩
    · unfold g; split <;> omega
    · unfold g
      split
      · assumption
      · exact b.resolve_left (by assumption)
  · intro i hi j hj h
    have h₁ := same hi hj
    have h₂ := same hj hi
    change g i = g j at h
    unfold g at h
    split at h <;> split at h <;> omega

/-- The two-anchor finite obstruction. All additional primes are
charged together after removing p and q. -/
theorem pair_charge {N p q m : ℕ} (hm : 0 < m) (hp : p.Prime) (hpm : p ∣ m)
    (miss : unused (N+3) m) :
    (waiting p N).card ≤ m + (waiting q (N+1)).card +
      2*(touches ((m.primeFactors.erase p).erase q) (N+3)).card := by
  let T := (m.primeFactors.erase p).erase q
  let G := waiting p N \ (paid p q N ∪ near T N)
  have small : G.card ≤ m := by
    rw [← card_range m]
    apply card_le_card_of_injOn (fun i => v (i+3))
    · intro i hi
      obtain ⟨hw,he⟩ := mem_sdiff.mp hi
      obtain ⟨hin,hpx⟩ := mem_filter.mp hw
      have hlt := mem_range.mp hin
      have clean : ∀ r ∈ m.primeFactors.erase p, ¬ r ∣ v (i+1) ∧ ¬ r ∣ v (i+2) := by
        intro r hr
        by_cases hq : r = q
        · subst r
          exact not_or.mp (fun e => he (mem_union_left _ (mem_filter.mpr ⟨hw,e⟩)))
        have h : r ∈ T := mem_erase.mpr ⟨hq,hr⟩
        constructor
        · intro d
          exact he (mem_union_right _ (mem_filter.mpr ⟨hin, Or.inl (mem_biUnion.mpr
            ⟨r,h,mem_filter.mpr ⟨mem_range.mpr (by omega),d⟩⟩)⟩))
        · intro d
          exact he (mem_union_right _ (mem_filter.mpr ⟨hin, Or.inr (mem_biUnion.mpr
            ⟨r,h,mem_filter.mpr ⟨mem_range.mpr (by omega),d⟩⟩)⟩))
      have choice := free_choice hm hp hpm hpx (adjacent _) clean
      have upper := (greedy i).2 m choice (fun j hj => miss j (by omega))
      exact mem_range.mpr (lt_of_le_of_ne upper (miss _ (by omega)))
    · exact fun _ _ _ _ h => Nat.add_right_cancel (v_inj h)
  have sub : waiting p N ⊆ G ∪ (paid p q N ∪ near T N) :=
    fun i hi => by
      by_cases he : i ∈ paid p q N ∪ near T N
      · exact mem_union_right _ he
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,he⟩)
  rw [add_assoc]
  exact (card_le_card sub).trans <| (card_union_le _ _).trans <|
    Nat.add_le_add small ((card_union_le _ _).trans (Nat.add_le_add (price _ _ _ hp) (near_bound _ _)))

end
end PrimeStream.Dual

namespace PrimeStream.Dual
open Finset OMA.S_oeis_a256224
noncomputable section

theorem receipt (p q m N K : ℕ) (hp : p.Prime) (hm : 0 < m) (d : p ∣ m)
    (miss : ∀ n, 1 ≤ n → n ≤ N+3 → a n ≠ m) :
    ((range N).filter (fun i => p ∣ a (i+2))).card ≤ m +
      ((range (N+1)).filter (fun i => q ∣ a (i+2))).card +
      2*(((range (N+3)).filter (fun i => K < a (i+1))).card +
         ∑ r ∈ (m.primeFactors.erase p).erase q, K/r) := by
  have old : unused (N+3) m := by
    intro i hi
    rw [← original]
    exact miss _ (by omega) (by omega)
  have eq (s M : ℕ) :
      (range M).filter (fun i => s ∣ a (i+2)) = waiting s M := by
    ext i
    simp only [waiting,mem_filter,original]
  have e : (range (N+3)).filter (fun i => K < a (i+1)) = scarce (N+3) K := by
    ext i
    simp only [scarce,mem_filter,original]
  rw [eq,eq,e]
  exact (pair_charge hm hp d old).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (touches_bound _ _ _)) _)

end
end PrimeStream.Dual

/-!
A256224. Frequency gaps and finite-pattern deletion.

These statements refer to the greedy sequence itself, with v i = a (i+1).
We use the finite prefix tightness and prime-birth estimates proved earlier
and the divergence of the reciprocal sum over primes from Mathlib.
The local comparison uses a finite second-moment estimate on the
complement of excluded integers. It requires no limiting independence.

The strict gap proved here covers all p+2 ≤ q, including twin primes.
The individual pair p=2, q=3 requires a separate argument.
-/

/-! A finite replacement for random insertion of a common prime.
The centered estimate is obtained by Cauchy--Schwarz on the
complement of the unvisited set. No independence of positions. -/
namespace PrimeStream.Clean
open Finset Filter Sieve OMA.S_oeis_a256224
noncomputable section
open scoped Classical

def weight (S : Finset ℕ) : ℝ := ∑ p ∈ S, 1/(p:ℝ)

lemma weight_nonneg (S : Finset ℕ) : 0 ≤ weight S :=
  sum_nonneg fun _ _ => by positivity

def hits (W : Finset ℕ) (p : ℕ) := W.filter (p ∣ ·)

lemma grid_floor {p : ℕ} (hp : 0 < p) (V : ℕ) :
    (V:ℝ)/p ≤ ((hits (Ioc 0 V) p).card:ℝ)+1 := by
  have he : hits (Ioc 0 V) p =
      (range V.succ).filter fun k => k ≠ 0 ∧ p ∣ k := by
    ext k
    simp only [hits,mem_filter, mem_Ioc, mem_range, Nat.lt_succ_iff,Nat.pos_iff_ne_zero]
    tauto
  rw [he, Nat.card_multiples']
  apply (div_le_iff₀ (by positivity : 0 < (p:ℝ))).mpr
  have h : V ≤ (V/p+1)*p := by
    have b := Nat.mod_lt V hp
    have c := Nat.mod_add_div V p
    rw [Nat.add_mul,Nat.one_mul,mul_comm (V/p)]
    omega
  exact_mod_cast h

lemma grid_pair {T : Finset ℕ} {V p q : ℕ} (hT : T ⊆ Ioc 0 V)
    (hp : p.Prime) (hq : q.Prime) :
    ((hits T p ∩ hits T q).card:ℝ) ≤
       (if p = q then (V:ℝ)/p else 0) + (V:ℝ)/p/q := by
  by_cases e : p = q
  · rw [if_pos e,←e, inter_self]
    have h : hits T p ⊆ hits (Ioc 0 V) p :=
      filter_subset_filter _ hT
    exact le_trans (Nat.cast_le.mpr (card_le_card h)) <|
      le_trans (mult_card p V) (le_add_of_nonneg_right (by positivity))
  rw [if_neg e,zero_add]
  have cop := hp.coprime_iff_not_dvd.mpr
    (fun d => e ((Nat.prime_dvd_prime_iff_eq hp hq).mp d))
  have h : hits T p ∩ hits T q ⊆ hits (Ioc 0 V) (p*q) := by
    intro z hz
    obtain ⟨i,j⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨hT (mem_filter.mp i).1,
      cop.mul_dvd_of_dvd_of_dvd (mem_filter.mp i).2 (mem_filter.mp j).2⟩
  apply le_trans (Nat.cast_le.mpr (card_le_card h))
  apply le_trans (mult_card (p*q) V)
  rw [Nat.cast_mul,div_div]

lemma grid_variance {T S : Finset ℕ} {V : ℕ} (hT : T ⊆ Ioc 0 V) (ps : primes S) :
    (∑ p ∈ S, ((hits T p).card:ℝ))^2 ≤
      (T.card:ℝ)*((V:ℝ)*weight S + (V:ℝ)*weight S^2) := by
  apply le_trans (Packing.overlap T S (hits T) (fun _ _ => filter_subset _ _))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ p ∈ S, ∑ q ∈ S, ((if p=q then (V:ℝ)/p else 0) + (V:ℝ)/p/q) :=
      sum_le_sum fun p hp => sum_le_sum fun q hq => grid_pair hT (ps p hp) (ps q hq)
    _ = _ := by
      have h (p : ℕ) (hp : p ∈ S) :
          (∑ q ∈ S, ((if p=q then (V:ℝ)/p else 0) + (V:ℝ)/p/q)) =
            (V:ℝ)*(1/p)+(V:ℝ)*(1/p)*weight S := by
        rw [sum_add_distrib,sum_ite_eq,if_pos hp,weight,mul_sum]
        simp only [div_eq_mul_inv,one_mul]
      rw [sum_congr rfl h,sum_add_distrib,←sum_mul,←mul_sum]
      unfold weight
      ring

lemma grid_algebra {v w n m L d : ℝ}
    (hv : 0 < v) (hw : 0 ≤ w) (hl : 0 < L)
    (fst : v*L ≤ n+m+d) (snd : n^2 ≤ (v-w)*(v*L+v*L^2)) :
    w*L ≤ 2*m+2*d+v := by
  have u : 2*n ≤ 2*v*L-w*L+v := by
    apply le_of_mul_le_mul_left _ (mul_pos hv hl)
    nlinarith only [snd,sq_nonneg (n-v*L),show 0 ≤ w*v*L by positivity]
  linarith only [u,fst]

/-- First and second moments on all integers through V force an
arbitrary exceptional set to meet a heavy family of primes. -/
theorem grid_count {W S : Finset ℕ} {V : ℕ} (hW : W ⊆ Ioc 0 V)
    (ps : primes S) (pv : 0 < V) (pw : 0 < weight S) :
    (W.card:ℝ)*weight S ≤
      2*(∑ p ∈ S, ((hits W p).card:ℝ)) + 2*(S.card:ℝ) + V := by
  let T := Ioc 0 V \ W
  have bound := grid_variance (T:=T) (V:=V) sdiff_subset ps
  have he : (T.card:ℝ) = V-(W.card:ℝ) := by
    apply eq_sub_of_add_eq
    have eq := card_sdiff_add_card_eq_card hW
    rw [Nat.card_Ioc, Nat.sub_zero] at eq
    exact_mod_cast eq
  rw [he] at bound
  apply grid_algebra (by positivity) (by positivity) pw _ bound
  have vol : (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) := by simp
  rw [weight,mul_sum,vol,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro p hp
  rw [mul_one_div]
  have partition : (hits T p).card + (hits W p).card = (hits (Ioc 0 V) p).card := by
    have sub : hits W p ⊆ hits (Ioc 0 V) p := filter_subset_filter _ hW
    have eq : hits T p = hits (Ioc 0 V) p \ hits W p := by
      ext n
      simp only [hits,T,mem_filter,Finset.mem_sdiff]
      tauto
    rw [eq,card_sdiff_add_card_eq_card sub]
  rw [←Nat.cast_add,partition]
  exact grid_floor (ps p hp).pos V

lemma weight_mono {T S : Finset ℕ} (h : T ⊆ S) : weight T ≤ weight S :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

/-- One arbitrarily heavy finite menu of primes away from a fixed cutoff. -/
theorem weight_large (F : Finset ℕ) (B : ℝ) :
    ∃ Q : Finset ℕ, primes Q ∧ Disjoint Q F ∧ B < weight Q := by
  by_contra! h
  apply Nat.Primes.not_summable_one_div
  apply summable_of_sum_le (c:=B+weight F) (by intro x; dsimp; positivity)
  intro U
  let S := U.image (fun p : Nat.Primes => p.val)
  have ps : primes S := by
    intro q hq
    obtain ⟨p,_,rfl⟩ := mem_image.mp hq
    exact p.property
  have ss : weight S = ∑ p ∈ U, 1 / ((p:ℕ):ℝ) := by
    unfold S weight
    rw [sum_image]
    intro x _ y _ eq
    exact Subtype.ext eq
  rw [←ss]
  have hj := h (S \ (S ∩ F)) (fun p hp => ps p (Finset.mem_sdiff.mp hp).1)
      (by
        apply disjoint_left.mpr
        intro p hq hf
        have hm := Finset.mem_sdiff.mp hq
        exact hm.2 (mem_inter.mpr ⟨hm.1,hf⟩))
  have g : weight (S \ (S ∩ F)) + weight (S ∩ F) = weight S :=
    sum_sdiff inter_subset_left
  exact (le_of_eq g.symm).trans (add_le_add hj (weight_mono inter_subset_right))

def met (Q X : Finset ℕ) := Q.filter (fun p => ∃ x ∈ X, p ∣ x)

theorem heavy_met {C N : ℕ} {Q X : Finset ℕ} {γ L : ℝ}
    (ps : primes Q) (size : L + ((C:ℝ)+1)/γ < weight Q)
    (hg : 0 < γ) (pp : 0 < C) (pn : 0 < N)
    (large : 2*Q.card ≤ N) (low : γ*N ≤ (X.card:ℝ))
    (sub : X ⊆ Ioc 0 (C*N)) :
    L < weight (met Q X) := by
  let R := Q \ met Q X
  have h : weight R ≤ ((C:ℝ)+1)/γ := by
    apply (le_div_iff₀ hg).mpr
    rcases (weight_nonneg R).eq_or_lt with hz|hz
    · rw [←hz,zero_mul]
      positivity
    have h0 := grid_count sub (S:=R) (fun p hp => ps p (Finset.mem_sdiff.mp hp).1)
      (Nat.mul_pos pp pn) hz
    have zero : ∀ p ∈ R, ((hits X p).card:ℝ) = 0 := by
      intro p hp
      obtain ⟨hq,hm⟩ := Finset.mem_sdiff.mp hp
      have emp : hits X p = ∅ := eq_empty_of_forall_notMem fun x hx => by
        obtain ⟨a,b⟩ := mem_filter.mp hx
        exact hm (mem_filter.mpr ⟨hq,x,a,b⟩)
      simp [emp]
    rw [sum_eq_zero zero,Nat.cast_mul] at h0
    have n : 2*(R.card:ℝ) ≤ N := by
      exact_mod_cast (Nat.mul_le_mul_left 2 (card_le_card
        (show R ⊆ Q from sdiff_subset))).trans large
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (N:ℝ))
    linarith only [n,h0,mul_le_mul_of_nonneg_right low hz.le]
  have eq : weight R + weight (met Q X) = weight Q := sum_sdiff (filter_subset _ _)
  linarith only [h,size,eq]

theorem grid_small {W S : Finset ℕ} {V H D e : ℝ} (ps : primes S)
    (pw : 1 ≤ weight S) (hV : 0 ≤ V) (size : V ≤ e*weight S)
    (ph : 0 ≤ H) (pd : 0 ≤ D)
    (sub : W ⊆ Ioc 0 ⌊V⌋₊)
    (cost : ∀ p ∈ S, ((hits W p).card:ℝ) ≤ H*(1/p)+D) :
    (W.card:ℝ) ≤ 2*H+2*(S.card:ℝ)*(D+1)+e := by
  have pe : 0 ≤ e := nonneg_of_mul_nonneg_left (hV.trans size) (by linarith)
  by_cases hv : 0 < ⌊V⌋₊
  · have base := grid_count sub ps hv (by linarith)
    have ss : (∑ p ∈ S, ((hits W p).card:ℝ)) ≤ H*weight S + (S.card:ℝ)*D := by
      rw [weight,mul_sum]
      simpa only [sum_add_distrib,sum_const,nsmul_eq_mul] using (sum_le_sum cost)
    have scale := mul_le_mul_of_nonneg_left pw (show 0 ≤ (S.card:ℝ)*(D+1) by positivity)
    apply le_of_mul_le_mul_right _ (by linarith only [pw] : 0 < weight S)
    linarith only [base,ss,scale,(Nat.floor_le hV).trans size]
  have q := card_le_card sub
  rw [Nat.card_Ioc,Nat.sub_zero] at q
  have hw : W.card = 0 := by omega
  rw [hw,Nat.cast_zero]
  positivity

theorem variance_unit {C N : ℕ} {Q X : Finset ℕ} {γ a m V : ℝ}
    (ps : primes Q) (size : (1/a/γ+1)+((C:ℝ)+1)/γ < weight Q)
    (hg : 0 < γ) (pp : 0 < C) (pn : 0 < N)
    (large : 2*Q.card ≤ N) (low : γ*N ≤ (X.card:ℝ))
    (sub : X ⊆ Ioc 0 (C*N)) (ha : 0 < a) (hm : m ≤ N) (v : V ≤ m / a) :
    1 ≤ weight (met Q X) ∧ V ≤ (γ*N)*weight (met Q X) := by
  have l := (heavy_met ps size hg pp pn large low sub).le
  have k : 1/a/γ ≤ weight (met Q X) := by linarith only [l]
  constructor
  · exact le_trans (by linarith [show 0 ≤ 1/a/γ by positivity]) l
  calc
    V ≤ (N:ℝ)/a := v.trans (div_le_div_of_nonneg_right hm ha.le)
    _ = γ*N*(1/a/γ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left k (by positivity)

def mask (F : Finset ℕ) (n : ℕ) := F.filter (· ∣ n)
def box (F A : Finset ℕ) (x : ℝ) :=
  (Ioc 0 ⌊x⌋₊).filter fun n => mask F n = A
def mass (F A : Finset ℕ) : ℝ :=
  ∏ p ∈ F, (if p ∈ A then 1/(p:ℝ) else 1-1/(p:ℝ))

lemma mass_pos {F : Finset ℕ} (ps : primes F) (A : Finset ℕ) :
    0 < mass F A := by
  apply prod_pos
  intro p hp
  have h : (1:ℝ) < p := by exact_mod_cast (ps p hp).one_lt
  split
  · positivity
  · rw [sub_pos,div_lt_iff₀ (by positivity : 0 < (p:ℝ)),one_mul]
    exact h

lemma mass_le {F : Finset ℕ} (ps : primes F) (A : Finset ℕ) :
    mass F A ≤ 1 := by
  apply prod_le_one
  · intro p hp
    have h : (1:ℝ) < p := by exact_mod_cast (ps p hp).one_lt
    split
    · positivity
    · rw [sub_nonneg,div_le_iff₀ (by positivity : 0 < (p:ℝ)),one_mul]
      exact h.le
  intro p hp
  have h : (1:ℝ) < p := by exact_mod_cast (ps p hp).one_lt
  split
  · rw [div_le_iff₀ (by positivity : 0 < (p:ℝ)),one_mul]
    exact h.le
  · exact sub_le_self _ (by positivity)

lemma mem_box {F A : Finset ℕ} {x : ℝ} (hx : 0 ≤ x) {z : ℕ} :
    z ∈ box F A x ↔ 0 < z ∧ (z:ℝ) ≤ x ∧ mask F z = A := by
  simp only [box,mem_filter,mem_Ioc,Nat.le_floor_iff hx,and_assoc]

lemma mask_mul {F : Finset ℕ} {p : ℕ} (ps : primes F) (hp : p.Prime) (out : p ∉ F)
    (z : ℕ) : mask F (z*p) = mask F z := by
  ext s
  simp only [mask,mem_filter]
  constructor
  · rintro ⟨i,e⟩
    refine ⟨i,?_⟩
    rcases (ps s i).dvd_mul.mp e with a|a
    · exact a
    exact (out ((Nat.prime_dvd_prime_iff_eq (ps s i) hp).mp a ▸ i)).elim
  · rintro ⟨i,d⟩
    exact ⟨i,dvd_mul_of_dvd_left d p⟩

lemma scaled_box {F : Finset ℕ} {p : ℕ} (ps : primes F) (hp : p.Prime) (out : p ∉ F)
    (A : Finset ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ((box F A x).filter (p ∣ ·)).card = (box F A (x/p)).card := by
  have ep : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have eq : (box F A x).filter (p ∣ ·) = (box F A (x/p)).image (· * p) := by
    ext n
    constructor
    · intro hn
      obtain ⟨h,d⟩ := mem_filter.mp hn
      obtain ⟨a,sm,ma⟩ := (mem_box hx).mp h
      refine mem_image.mpr ⟨n/p,(mem_box (by positivity : 0 ≤ x/p)).mpr ?_, Nat.div_mul_cancel d⟩
      refine ⟨Nat.div_pos (Nat.le_of_dvd a d) hp.pos,?_,?_⟩
      · rwa [le_div_iff₀ ep,← Nat.cast_mul,Nat.div_mul_cancel d]
      · rwa [← mask_mul ps hp out,Nat.div_mul_cancel d]
    · intro hn
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
      obtain ⟨pa,small,ok⟩ := (mem_box (by positivity : 0 ≤ x/p)).mp ha
      refine mem_filter.mpr ⟨(mem_box hx).mpr ⟨Nat.mul_pos pa hp.pos,?_,?_⟩,dvd_mul_left _ _⟩
      · rw [Nat.cast_mul]
        exact (le_div_iff₀ ep).mp small
      rwa [mask_mul ps hp out]
  rw [eq,card_image_of_injective]
  exact fun _ _ he => Nat.eq_of_mul_eq_mul_right hp.pos he

lemma mask_insert {F A : Finset ℕ} {p : ℕ} (hp : p ∉ F)
    (n : ℕ) :
    mask (insert p F) n = A ↔ mask F n = A.erase p ∧ (p ∣ n ↔ p ∈ A) := by
  have h : (mask (insert p F) n).erase p = mask F n := by
    ext s
    by_cases e : s = p
    · simp [e,mask,hp]
    simp [mask,e]
  constructor
  · intro eq
    refine ⟨by rw [←eq,h], ?_⟩
    rw [←eq]
    simp [mask]
  · rintro ⟨eq,m⟩
    rw [←h] at eq
    ext s
    by_cases e : s = p
    · simp [e,mask,m]
    have := (Finset.ext_iff.mp eq) s
    simpa [e] using this

lemma mass_step {F : Finset ℕ} {p : ℕ} (hp : p ∉ F) (A : Finset ℕ) :
    mass (insert p F) A = (if p ∈ A then 1/(p:ℝ) else 1-1/(p:ℝ)) *
      mass F (A.erase p) := by
  unfold mass
  rw [prod_insert hp]
  congr 1
  apply prod_congr rfl
  intro q hq
  have hn : q ≠ p := fun e => hp (e ▸ hq)
  simp [hn]

theorem mass_ratio {F A : Finset ℕ} {p : ℕ} (hp : p ∈ F) (a : p ∈ A)
    (pp : p.Prime) : mass F (A.erase p) = ((p:ℝ)-1)*mass F A := by
  have r := mass_step (F:=F.erase p) (notMem_erase p F) A
  have s := mass_step (F:=F.erase p) (notMem_erase p F) (A.erase p)
  rw [insert_erase hp, if_pos a] at r
  rw [insert_erase hp, if_neg (notMem_erase _ _),erase_idem] at s
  have h : 0 < (p:ℝ) := by exact_mod_cast pp.pos
  rw [s,r]
  field_simp

lemma box_error {F A : Finset ℕ} (ps : primes F) (sub : A ⊆ F) {x : ℝ} (hx : 0 ≤ x) :
    |((box F A x).card:ℝ)-x*mass F A| ≤ 2^F.card := by
  induction F using Finset.induction_on generalizing A x with
  | empty =>
    have ha : A = ∅ := Finset.Subset.antisymm sub (empty_subset _)
    simpa [ha,box,mask,mass] using
      (show |(⌊x⌋₊:ℝ)-x| ≤ 1 from
        abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one x],by linarith [Nat.floor_le hx]⟩)
  | @insert p F out ih =>
    have hp := ps p (mem_insert_self _ _)
    have h : primes F := fun s hs => ps s (mem_insert_of_mem hs)
    have sub' : A.erase p ⊆ F := by
      intro s hs
      exact (mem_insert.mp (sub (mem_erase.mp hs).2)).resolve_left (mem_erase.mp hs).1
    have ep : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have h1 := ih h sub' hx
    have h2 := ih h sub' (by positivity : 0 ≤ x/p)
    rw [card_insert_of_notMem out,pow_succ,mass_step out]
    by_cases he : p ∈ A
    · have eq : box (insert p F) A x = (box F (A.erase p) x).filter (p ∣ ·) := by
        ext n
        simp only [box,mem_filter,mask_insert out, he]
        tauto
      rw [if_pos he,eq,scaled_box h hp out _ hx,←mul_assoc,mul_one_div]
      exact h2.trans (by linarith [abs_nonneg ((↑(box F (A.erase p) (x/p)).card:ℝ)-x/p*mass F (A.erase p))])
    have eq : box (insert p F) A x =
        (box F (A.erase p) x).filter (fun n => ¬p ∣ n) := by
      ext n
      simp only [box,mem_filter,mask_insert out,he]
      tauto
    have s := card_filter_add_card_filter_not (s:=box F (A.erase p) x) (p ∣ ·)
    rw [scaled_box h hp out _ hx,←eq] at s
    have ss : ((box F (A.erase p) (x/p)).card:ℝ) + (box (insert p F) A x).card =
        (box F (A.erase p) x).card := by exact_mod_cast s
    rw [if_neg he]
    have expr : x * ((1-1/(p:ℝ))*mass F (A.erase p)) =
        x*mass F (A.erase p)-x/p*mass F (A.erase p) := by ring
    rw [expr]
    rcases abs_le.mp h1 with ⟨s1,s2⟩
    rcases abs_le.mp h2 with ⟨s3,s4⟩
    apply abs_le.mpr
    constructor <;> linarith

def panel (j : ℕ) := thru ((2*j)^10)
theorem panel_prime (j : ℕ) : primes (panel j) := thru_prime _

def fit (F β : Finset ℕ) (x y : ℕ) : Prop :=
  (mask F x ∩ β).card ≤ 1 ∧ mask F y ∩ β = ∅

lemma fit_of_rule {F : Finset ℕ} (ps : primes F) {x y z : ℕ} (px : 0 < x)
    (pz : 0 < z) (hr : rule x y z) : fit F (mask F z) x y := by
  constructor
  · have eq := isPrimePow_iff_card_primeFactors_eq_one.mp hr.1
    rw [Nat.primeFactors_gcd px.ne' pz.ne'] at eq
    apply le_trans _ eq.le
    apply card_le_card
    intro p hp
    obtain ⟨hx,hz⟩ := mem_inter.mp hp
    obtain ⟨i,d⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨ps p i,d,px.ne'⟩,
      Nat.mem_primeFactors.mpr ⟨ps p i,(mem_filter.mp hz).2,pz.ne'⟩⟩
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨hy,hz⟩ := mem_inter.mp hp
  obtain ⟨i,d⟩ := mem_filter.mp hy
  exact (ps p i).not_dvd_one (hr.2.gcd_eq_one ▸
    Nat.dvd_gcd d (mem_filter.mp hz).2)

lemma fit_sub {F α β : Finset ℕ} {x y : ℕ} (h : fit F α x y) (sub : β ⊆ α) :
    fit F β x y := by
  constructor
  · apply le_trans _ h.1
    apply card_le_card
    intro p hp
    exact mem_inter.mpr ⟨(mem_inter.mp hp).1,sub (mem_inter.mp hp).2⟩
  apply eq_empty_of_forall_notMem
  intro p hp
  have hx := mem_inter.mp hp
  have : p ∈ mask F y ∩ α := mem_inter.mpr ⟨hx.1,sub hx.2⟩
  rw [h.2] at this
  exact notMem_empty _ this

lemma cut_inter {j x u : ℕ} (px : 0 < x) (pu : 0 < u)
    (h : ∀ p ∈ far (2*j) x, ¬p ∣ u) :
    x.primeFactors ∩ u.primeFactors = mask (panel j) x ∩ mask (panel j) u := by
  ext p
  constructor
  · intro hp
    obtain ⟨xi,ui⟩ := mem_inter.mp hp
    obtain ⟨P,X,_⟩ := Nat.mem_primeFactors.mp xi
    have U := (Nat.mem_primeFactors.mp ui).2.1
    have A : p ∈ panel j := mem_thru.mpr ⟨le_of_not_gt
      (fun b => h p (mem_filter.mpr ⟨xi,b⟩) U), P⟩
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨A,X⟩, mem_filter.mpr ⟨A,U⟩⟩
  intro hp
  obtain ⟨hx,hu⟩ := mem_inter.mp hp
  obtain ⟨i,d⟩ := mem_filter.mp hx
  have P := panel_prime j p i
  exact mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨P,d,px.ne'⟩,
    Nat.mem_primeFactors.mpr ⟨P,(mem_filter.mp hu).2,pu.ne'⟩⟩

lemma coprime_of_no_inter {x u : ℕ} (px : 0 < x) (pu : 0 < u)
    (eq : x.primeFactors ∩ u.primeFactors = ∅) : x.Coprime u := by
  by_contra bad
  obtain ⟨p,hp,hx,hu⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have : p ∈ x.primeFactors ∩ u.primeFactors := mem_inter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hx,px.ne'⟩,Nat.mem_primeFactors.mpr ⟨hp,hu,pu.ne'⟩⟩
  rw [eq] at this
  exact notMem_empty _ this

def clouds (j x y : ℕ) := far (2*j) x ∪ far (2*j) y
def blocked (j x y : ℕ) (β : Finset ℕ) (V : ℝ) :=
  (clouds j x y).biUnion fun p => (box (panel j) β V).filter (p ∣ ·)

lemma rule_or {j x y u : ℕ} {β : Finset ℕ} {V : ℝ} (hV : 0 ≤ V)
    (px : 0 < x) (py : 0 < y) (hxy : fit (panel j) β x y)
    (hu : u ∈ box (panel j) β V) (no : u ∉ blocked j x y β V) :
    (0 < (mask (panel j) x ∩ β).card → rule x y u) ∧
    ((mask (panel j) x ∩ β).card = 0 → u.Coprime x ∧ u.Coprime y) := by
  obtain ⟨pu,_,m⟩ := (mem_box hV).mp hu
  have ex := cut_inter (j:=j) px pu (fun p hp d => no
    (mem_biUnion.mpr ⟨p,mem_union_left _ hp,mem_filter.mpr ⟨hu,d⟩⟩))
  have ey := cut_inter (j:=j) py pu (fun p hp d => no
    (mem_biUnion.mpr ⟨p,mem_union_right _ hp,mem_filter.mpr ⟨hu,d⟩⟩))
  rw [m] at ex ey
  have ycp := coprime_of_no_inter py pu (ey.trans hxy.2)
  constructor
  · intro pos
    refine ⟨isPrimePow_iff_card_primeFactors_eq_one.mpr ?_,ycp⟩
    rw [Nat.primeFactors_gcd px.ne' pu.ne',ex]
    exact le_antisymm hxy.1 pos
  intro eq
  exact ⟨(coprime_of_no_inter px pu (ex.trans (card_eq_zero.mp eq))).symm,ycp.symm⟩

def X (i : ℕ) := v (i-2)
def Y (i : ℕ) := v (i-1)
def good (j i : ℕ) := 3 ≤ i ∧ safe j (i-3)
def tax (j : ℕ) : ℝ := 1/((j:ℝ)^2)
def waste (j N : ℕ) : ℝ := (appeared N).card * (2:ℝ)^(panel j).card

theorem tax_pos {j : ℕ} (hj : 0 < j) : 0 < tax j := by
  unfold tax
  positivity
theorem tax_le {j : ℕ} (hj : 0 < j) : tax j ≤ 1 := by
  unfold tax
  rw [div_le_iff₀ (by positivity : 0 < (j:ℝ)^2),one_mul]
  exact one_le_pow₀ (show (1:ℝ) ≤ j by exact_mod_cast hj)
theorem waste_nonneg (j N : ℕ) : 0 ≤ waste j N := by unfold waste; positivity

theorem shift {j i : ℕ} (g : good j i) :
    (X i).Coprime (Y i) ∧ rule (X i) (Y i) (v i) ∧
    (∀ m, rule (X i) (Y i) m → unused i m → v i ≤ m) ∧
    ¬bad (2*j) (X i) ∧ ¬bad (2*j) (Y i) := by
  have h := g.1
  obtain ⟨k,rfl⟩ : ∃ k, i=k+3 := ⟨i-3,by omega⟩
  exact ⟨adjacent (k+1),(greedy k).1.1,(greedy k).2,g.2⟩

theorem clouds_bound {j i : ℕ} (hj : 0 < j) (g : good j i) :
    weight (clouds j (X i) (Y i)) ≤ tax j / 2 := by
  have h := (shift g).2.2.2
  have hx := le_of_not_gt h.1
  have hy := le_of_not_gt h.2
  push_cast at hx hy
  have hu : weight (clouds j (X i) (Y i)) ≤ tail (2*j) (X i) + tail (2*j) (Y i) := by
    have z : weight (clouds j (X i) (Y i)) +
        weight (far (2*j) (X i) ∩ far (2*j) (Y i)) =
        tail (2*j) (X i) + tail (2*j) (Y i) := sum_union_inter
    exact le_of_le_of_eq (le_add_of_nonneg_right (weight_nonneg _)) z
  refine hu.trans ?_
  unfold tax
  field_simp
  linarith only [hx,hy]

theorem clouds_size {j i N : ℕ} (hi : i < N) :
    (clouds j (X i) (Y i)).card ≤ (appeared N).card := by
  apply card_le_card
  intro p hp
  rcases mem_union.mp hp with hx|hy
  · exact mem_biUnion.mpr ⟨i-2,mem_range.mpr (by omega),(mem_filter.mp hx).1⟩
  exact mem_biUnion.mpr ⟨i-1,mem_range.mpr (by omega),(mem_filter.mp hy).1⟩

theorem blocked_bound {j i N : ℕ} {β : Finset ℕ} {V : ℝ} (hj : 0 < j)
    (hi : i < N) (g : good j i) (hs : β ⊆ panel j) (hV : 0 ≤ V) :
    ((blocked j (X i) (Y i) β V).card:ℝ) ≤
      tax j / 2 * mass (panel j) β * V + waste j N := by
  let U := clouds j (X i) (Y i)
  let F := panel j
  have mp := mass_pos (panel_prime j) β
  have pU : ∀ p ∈ U, Nat.Prime p ∧ p ∉ F := by
    intro p hp
    have z : ∀ z, p ∈ far (2*j) z → Nat.Prime p ∧ p ∉ F := by
      intro z h
      obtain ⟨iz,L⟩ := mem_filter.mp h
      exact ⟨(Nat.mem_primeFactors.mp iz).1,fun eq => L.not_ge (mem_thru.mp eq).1⟩
    exact (mem_union.mp hp).elim (z _) (z _)
  calc
    _ ≤ ∑ p ∈ U, (((box F β V).filter (p ∣ ·)).card:ℝ) := by
      unfold blocked
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ p ∈ U, ((1/(p:ℝ))*mass F β*V+2^F.card) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨pp,out⟩ := pU p hp
      rw [scaled_box (panel_prime j) pp out _ hV]
      have e : 0 < (p:ℝ) := by exact_mod_cast pp.pos
      have h := (abs_le.mp (box_error (panel_prime j) hs (by positivity : 0 ≤ V/p))).2
      change ((box (panel j) β (V/p)).card:ℝ) ≤ (1/(p:ℝ))*mass (panel j) β*V+2^(panel j).card
      rw [show (1/(p:ℝ))*mass (panel j) β*V = V/p*mass (panel j) β by ring]
      linarith only [h]
    _ = weight U * mass F β * V + (U.card:ℝ)*2^F.card := by
      rw [sum_add_distrib,←sum_mul,←sum_mul,sum_const,nsmul_eq_mul,weight]
    _ ≤ _ := by
      apply add_le_add
      · gcongr
        exact clouds_bound hj g
      unfold waste
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (clouds_size (j:=j) hi)) (by positivity)

theorem missed_incompatible {i N : ℕ} {β W : Finset ℕ} {j : ℕ}
    {V : ℝ} (g : good j i) (hi : i < N)
    (sub : W ⊆ box (panel j) β V)
    (none : ∀ w ∈ W, unused N w) (hV : 0 ≤ V) (above : V < (v i:ℝ)) :
    ∀ w ∈ W, ¬ rule (X i) (Y i) w := by
  intro w hw ok
  have alt := (shift g).2.2.1 w ok (fun t ht => none w hw t (ht.trans hi))
  exact above.not_ge ((show (v i:ℝ) ≤ w by exact_mod_cast alt).trans
    ((mem_box hV).mp (sub hw)).2.1)

theorem one_bound {j i N : ℕ} {β W : Finset ℕ} {V : ℝ} (hj : 0 < j)
    (g : good j i) (hi : i < N) (hs : β ⊆ panel j) (hV : 0 ≤ V)
    (sub : W ⊆ box (panel j) β V) (ad : fit (panel j) β (X i) (Y i))
    (no : ∀ w ∈ W, ¬rule (X i) (Y i) w)
    (pos : 0 < (mask (panel j) (X i) ∩ β).card) :
    (W.card:ℝ) ≤ tax j / 2 * mass (panel j) β * V + waste j N := by
  refine le_trans ?_ (blocked_bound hj hi g hs hV)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  by_contra bad
  exact no w hw ((rule_or hV (positive _) (positive _) ad (sub hw) bad).1 pos)

theorem zero_bound {j i N s : ℕ} {β W : Finset ℕ} {V : ℝ} (hj : 0 < j)
    (g : good j i) (hi : i < N) (hs : β ⊆ panel j) (hV : 0 ≤ V)
    (sub : W ⊆ box (panel j) β V) (ad : fit (panel j) β (X i) (Y i))
    (no : ∀ w ∈ W, ¬rule (X i) (Y i) w)
    (zero : (mask (panel j) (X i) ∩ β).card = 0)
    (sp : s.Prime) (out : s ∉ panel j) (d : s ∣ X i) :
    ((hits W s).card:ℝ) ≤ tax j / 2 * mass (panel j) β * V * (1/s) + waste j N := by
  have ss : 0 < (s:ℝ) := by exact_mod_cast sp.pos
  rw [mul_one_div,mul_div_assoc]
  refine le_trans ?_ (blocked_bound hj hi g hs (by positivity : 0 ≤ V/s))
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun w => w/s)
  · intro w hw
    obtain ⟨inW,dw⟩ := mem_filter.mp hw
    obtain ⟨pos,small,eq⟩ := (mem_box hV).mp (sub inW)
    have iu : w/s ∈ box (panel j) β (V/s) := by
      apply (mem_box (by positivity : 0 ≤ V/s)).mpr
      refine ⟨Nat.div_pos (Nat.le_of_dvd pos dw) sp.pos,?_,?_⟩
      · rwa [le_div_iff₀ ss,←Nat.cast_mul,Nat.div_mul_cancel dw]
      rwa [←mask_mul (panel_prime j) sp out,Nat.div_mul_cancel dw]
    by_contra fail
    obtain ⟨px,py⟩ := (rule_or (by positivity : 0 ≤ V/s) (positive _) (positive _)
      ad iu fail).2 zero
    have hr := multiple_rule sp d (shift g).1 px py
    rw [Nat.div_mul_cancel dw] at hr
    exact no w inW hr
  intro u hu w hw eq
  calc u = u/s*s := (Nat.div_mul_cancel (mem_filter.mp hu).2).symm
       _ = w/s*s := congrArg (fun t => t*s) eq
       _ = w := Nat.div_mul_cancel (mem_filter.mp hw).2

/-- Number of missing alternatives below V once γN large outputs
with distinct two-back positions have been retained. -/
theorem missed_large {j C N : ℕ} {β W Q R : Finset ℕ} {γ a m V : ℝ}
    (hj : 0 < j) (ps : primes Q) (dis : Disjoint Q (panel j))
    (size : (1/a/γ+1)+((C:ℝ)+1)/γ < weight Q)
    (hg : 0 < γ) (pp : 0 < C) (pn : 0 < N) (large : 2*Q.card ≤ N)
    (ha : 0 < a) (hm : m ≤ N) (vmax : V ≤ m / a) (hV : 0 ≤ V)
    (hs : β ⊆ panel j) (sub : W ⊆ box (panel j) β V)
    (none : ∀ w ∈ W, unused N w)
    (low : γ*N ≤ (R.card:ℝ))
    (valid : ∀ i ∈ R, i < N ∧ good j i ∧ fit (panel j) β (X i) (Y i) ∧
      X i ≤ C*N ∧ V < (v i:ℝ)) :
    (W.card:ℝ) ≤ tax j * mass (panel j) β * V +
      (2*(Q.card:ℝ)+1)*(waste j N+1) + γ*N := by
  have w := waste_nonneg j N
  have mp := mass_pos (panel_prime j) β
  have pt := tax_pos hj
  by_cases common : ∃ i ∈ R, 0 < (mask (panel j) (X i) ∩ β).card
  · obtain ⟨i,ir,pos⟩ := common
    obtain ⟨hi,g,ok,_,up⟩ := valid i ir
    have b := one_bound hj g hi hs hV sub ok (missed_incompatible g hi sub none hV up) pos
    linarith only [b,show 0 ≤ tax j * mass (panel j) β * V by positivity,
      show 0 ≤ (Q.card:ℝ)*(waste j N+1) by positivity,
      show 0 ≤ γ*N by positivity]
  let U := R.image X
  let S := met Q U
  have inj : Set.InjOn X (↑R : Set ℕ) := by
    intro i hi k hk eq
    have h1 := (valid i hi).2.1.1
    have h2 := (valid k hk).2.1.1
    have h3 := v_inj eq
    omega
  have low' : γ*N ≤ (U.card:ℝ) := by rw [show U.card = R.card from card_image_of_injOn inj]; exact low
  have sb : U ⊆ Ioc 0 (C*N) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_Ioc.mpr ⟨positive _,(valid i hi).2.2.2.1⟩
  obtain ⟨big,vs⟩ := variance_unit ps size hg pp pn large low' sb ha hm vmax
  have subQ : S ⊆ Q := filter_subset _ _
  have subW : W ⊆ Ioc 0 ⌊V⌋₊ := sub.trans (filter_subset _ _)
  have charged : ∀ p ∈ S, ((hits W p).card:ℝ) ≤
      tax j / 2 * mass (panel j) β * V * (1/p) + waste j N := by
    intro p hp
    obtain ⟨pq,x,hx,d⟩ := mem_filter.mp hp
    obtain ⟨i,ir,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,g,ok,_,up⟩ := valid i ir
    have z : (mask (panel j) (X i) ∩ β).card = 0 :=
      Nat.eq_zero_of_not_pos (fun l => common ⟨i,ir,l⟩)
    exact zero_bound hj g hi hs hV sub ok (missed_incompatible g hi sub none hV up)
      z (ps _ pq) (disjoint_left.mp dis pq) d
  have b := grid_small (fun p hp => ps p (subQ hp)) big hV vs
    (by positivity : 0 ≤ tax j / 2 * mass (panel j) β * V) w subW charged
  have scale := mul_le_mul_of_nonneg_right
    (show (S.card:ℝ) ≤ (Q.card:ℝ) by exact_mod_cast card_le_card subQ)
    (show 0 ≤ waste j N + 1 by positivity)
  linarith only [b,scale,w]

/-- f ≤ g up to an arbitrarily small positive linear error. -/
def LeN (f g : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, f N ≤ g N + ε*N

namespace LeN
variable {f g u w : ℕ → ℝ}

lemma of_le (h : ∀ᶠ N in atTop, f N ≤ g N) : LeN f g := by
  intro ε e
  filter_upwards [h] with N hn
  exact hn.trans (le_add_of_nonneg_right (by positivity))

lemma refl (f : ℕ → ℝ) : LeN f f := of_le (Eventually.of_forall fun _ => le_rfl)

lemma trans (h : LeN f g) (k : LeN g u) : LeN f u := by
  intro ε e
  filter_upwards [h (ε/2) (by positivity),k (ε/2) (by positivity)] with N a b
  linarith only [a,b]

lemma add (h : LeN f g) (k : LeN u w) :
    LeN (fun N => f N + u N) (fun N => g N + w N) := by
  intro ε e
  filter_upwards [h (ε/2) (by positivity),k (ε/2) (by positivity)] with N a b
  linarith only [a,b]

lemma mul {c : ℝ} (h : LeN f g) (m : 0 ≤ c) :
    LeN (fun N => c*f N) (fun N => c*g N) := by
  intro ε e
  filter_upwards [h (ε/(c+1)) (by positivity)] with N a
  have b : c * (ε/(c+1)) ≤ ε := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity : 0 < c+1)]
    linarith only [e]
  linarith only [mul_le_mul_of_nonneg_left a m,
    mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ (N:ℝ))]

lemma sum {ι : Type} {s : Finset ι} {x y : ι → ℕ → ℝ} (h : ∀ a ∈ s, LeN (x a) (y a)) :
    LeN (fun N => ∑ a ∈ s, x a N) (fun N => ∑ a ∈ s, y a N) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (refl fun _ => (0:ℝ))
  | @insert a s ha ih =>
    have g := (h a (mem_insert_self _ _)).add (ih fun b hb => h b (mem_insert_of_mem hb))
    simpa only [sum_insert ha] using g

lemma const_zero (c : ℝ) : LeN (fun _ => c) (fun _ => 0) := by
  intro ε e
  obtain ⟨n,h⟩ := exists_nat_gt (c/ε)
  filter_upwards [eventually_ge_atTop n] with N hn
  rw [zero_add,mul_comm]
  exact (div_le_iff₀ e).mp (h.le.trans (by exact_mod_cast hn))

lemma waste_zero (j : ℕ) : LeN (waste j) (fun _ => 0) := by
  have b : LeN (fun N => (↑(appeared N).card:ℝ)) (fun _ => 0) := by
    intro ε e
    simpa only [zero_add] using sparse_births e
  change LeN (fun N => (↑(appeared N).card:ℝ)*2^(panel j).card) _
  simpa only [mul_zero,zero_mul,mul_comm] using
    b.mul (by positivity : 0 ≤ (2:ℝ)^(panel j).card)
end LeN

/-- Remove each of the two disqualifying tests by a separate injection. -/
theorem retain {j N C : ℕ} {α M : Finset ℕ} {V : ℝ}
    (hV : 0 ≤ V) (hi : ∀ i ∈ M, i<N ∧ good j i ∧ mask (panel j) (v i)=α) :
    M.card ≤ (M.filter fun i => X i ≤ C*N ∧ V < (v i:ℝ)).card +
      (box (panel j) α V).card +
      ((range N).filter (fun i => C*N < a (i+1))).card := by
  let U := M.filter (fun i => X i ≤ C*N)
  have hc := card_filter_add_card_filter_not (s:=M) (fun i => X i ≤ C*N)
  have hw := card_filter_add_card_filter_not (s:=U) (fun i => V < (v i:ℝ))
  have hu : U.filter (fun i => V < (v i:ℝ)) =
      M.filter (fun i => X i ≤ C*N ∧ V < (v i:ℝ)) := by
    ext i
    simp [U,and_assoc]
  rw [hu] at hw
  have sml : (U.filter fun i => ¬ V < (v i:ℝ)).card ≤ (box (panel j) α V).card := by
    apply card_le_card_of_injOn v _ v_inj.injOn
    intro i hm
    obtain ⟨iu,le⟩ := mem_filter.mp hm
    exact (mem_box hV).mpr ⟨positive _,le_of_not_gt le,(hi i (mem_filter.mp iu).1).2.2⟩
  have big : (M.filter fun i => ¬ X i ≤ C*N).card ≤
      ((range N).filter fun i => C*N < a (i+1)).card := by
    apply card_le_card_of_injOn (fun i => i-2)
    · intro i hm
      obtain ⟨im,f⟩ := mem_filter.mp hm
      have n := (hi i im).1
      exact mem_filter.mpr ⟨mem_range.mpr (show i-2 < N by omega),by
        rw [original]
        exact lt_of_not_ge f⟩
    intro i iM k kM e
    change i-2=k-2 at e
    have x := (hi i (mem_filter.mp iM).1).2.1.1
    have y := (hi k (mem_filter.mp kM).1).2.1.1
    omega
  change U.card + _ = _ at hc
  omega

def count (F α : Finset ℕ) (N : ℕ) :=
  ((range N).filter fun i => mask F (v i) = α).card

lemma unused_deficit {j N : ℕ} {β : Finset ℕ} {V : ℝ} (hV : 0 ≤ V) (hs : β ⊆ panel j) :
    V * mass (panel j) β ≤ (count (panel j) β N:ℝ) +
      (((box (panel j) β V).filter (unused N)).card:ℝ)+2^(panel j).card := by
  let B := box (panel j) β V
  let R := (range N).filter fun i => mask (panel j) (v i) = β
  have sub : B.filter (fun w => ¬unused N w) ⊆ R.image v := by
    intro w hw
    obtain ⟨hb,h⟩ := mem_filter.mp hw
    unfold unused at h
    push Not at h
    obtain ⟨k,hk,rfl⟩ := h
    exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_range.mpr hk,((mem_box hV).mp hb).2.2⟩,rfl⟩
  have eq := card_filter_add_card_filter_not (s:=B) (unused N)
  have e : (B.card:ℝ) ≤ (count (panel j) β N:ℝ) + ((B.filter (unused N)).card:ℝ) := by
    have small := (card_le_card sub).trans card_image_le
    change (B.card:ℝ) ≤ (R.card:ℝ) + ((B.filter (unused N)).card:ℝ)
    exact_mod_cast (show B.card ≤ R.card + (B.filter (unused N)).card by omega)
  have den := (abs_le.mp (box_error (panel_prime j) hs hV)).1
  dsimp [B] at e
  linarith only [e,den]

lemma comparison_arith {a b m n t E V u d : ℝ}
    (ma : a ≤ 1) (pa : 0 < a) (pb : 0 < b) (mb : b ≤ 1)
    (pt : 0 < t) (_mt : t ≤ 1) (pe : 0 ≤ E)
    (v : V*a = m-4*E)
    (miss : u ≤ t*b*V + d + E) (defect : V*b ≤ n+u+(E-d)) :
    (1-t)*b*m ≤ a*n+6*E := by
  have db : (1-t)*b ≤ 1 := (mul_le_of_le_one_left pb.le (by linarith)).trans mb
  have c : (1-t)*b*V ≤ n+2*E := by linarith only [miss,defect]
  have s : (1-t)*b*V*a ≤ (n+2*E)*a := mul_le_mul_of_nonneg_right c pa.le
  rw [mul_assoc _ V a,v] at s
  linarith only [s,mul_le_mul_of_nonneg_right db pe,mul_le_mul_of_nonneg_right ma pe]

lemma budget_zero (j : ℕ) (Q : Finset ℕ) :
    LeN (fun N => (2*(Q.card:ℝ)+1)*(waste j N+1)+2^(panel j).card)
      (fun _ => 0) := by
  simpa only [zero_add,mul_zero] using
    (((LeN.waste_zero j).add (LeN.const_zero 1)).mul
      (by positivity : 0 ≤ 2*(Q.card:ℝ)+1)).add (LeN.const_zero (2^(panel j).card))

/-- An alternative pattern replaces all selected outputs up to a
relative tax uniformly controlled by the level j. -/
theorem compare_masks {j : ℕ} {α β : Finset ℕ} (hj : 0 < j)
    (ha : α ⊆ panel j) (hb : β ⊆ panel j)
    (M : ℕ → Finset ℕ)
    (sel : ∀ N i, i ∈ M N → i < N ∧ good j i ∧ mask (panel j) (v i)=α ∧
      fit (panel j) β (X i) (Y i)) :
    LeN (fun N => (1-tax j)*mass (panel j) β*((M N).card:ℝ))
      (fun N => mass (panel j) α*(count (panel j) β N:ℝ)) := by
  intro ε ep
  let γ := ε/6
  have hg : 0 < γ := by unfold γ; positivity
  obtain ⟨C,cap⟩ := tight γ hg
  obtain ⟨Q,ps,dis,size⟩ := weight_large (panel j)
    ((1/mass (panel j) α/γ+1)+(((C+1:ℕ):ℝ)+1)/γ)
  have mp := mass_pos (panel_prime j) α
  have ma := mass_le (panel_prime j) α
  have bp := mass_pos (panel_prime j) β
  have mb := mass_le (panel_prime j) β
  have tp := tax_pos hj
  have tm := tax_le hj
  filter_upwards [cap,eventually_ge_atTop 1,eventually_ge_atTop (2*Q.card),
    budget_zero j Q γ hg] with N hc pn large budget
  rw [zero_add] at budget
  let m := ((M N).card:ℝ)
  let E := γ*(N:ℝ)
  have Epos : 0 ≤ E := by unfold E; positivity
  have Eeq : ε*(N:ℝ) = 6*E := by unfold E γ; ring
  rw [Eeq]
  by_cases small : m ≤ 4*E
  · have b1 : (1-tax j)*mass (panel j) β ≤ 1 :=
      (mul_le_of_le_one_left bp.le (by linarith only [tp])).trans mb
    have u := mul_le_mul_of_nonneg_right b1 (show 0 ≤ m by unfold m; positivity)
    have nn : 0 ≤ mass (panel j) α*(count (panel j) β N:ℝ) := by positivity
    change (1-tax j)*mass (panel j) β*m ≤ _
    linarith only [u,small,Epos,nn]
  let V := (m-4*E) / mass (panel j) α
  have hV : 0 ≤ V := div_nonneg (by linarith only [small]) mp.le
  have veq : V*mass (panel j) α = m-4*E := div_mul_cancel₀ _ mp.ne'
  have mv : V ≤ m / mass (panel j) α :=
    div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) mp.le
  have mN : m ≤ N := by
    have sub : M N ⊆ range N := fun i hi => mem_range.mpr (sel N i hi).1
    unfold m
    exact_mod_cast (show (M N).card ≤ N by simpa using card_le_card sub)
  let R := (M N).filter fun i => X i ≤ C*N ∧ V < (v i:ℝ)
  have low : γ*N ≤ (R.card:ℝ) := by
    have r := retain (j:=j) (N:=N) (C:=C) (M:=M N) (α:=α) hV (by
      intro i hi
      obtain ⟨n,g,e,_⟩ := sel N i hi
      exact ⟨n,g,e⟩)
    have a : m ≤ (R.card:ℝ) + (box (panel j) α V).card +
        ((range N).filter (fun i => C*N < a (i+1))).card := by
      unfold m R
      exact_mod_cast r
    have lev := (abs_le.mp (box_error (panel_prime j) ha hV)).2
    have rest : 0 ≤ (2*(Q.card:ℝ)+1)*(waste j N+1) := by
      have w := waste_nonneg j N
      positivity
    unfold E at veq
    linarith only [a,lev,hc,veq,budget,rest]
  let W := (box (panel j) β V).filter (unused N)
  have valid : ∀ i ∈ R, i < N ∧ good j i ∧ fit (panel j) β (X i) (Y i) ∧
      X i ≤ (C+1)*N ∧ V < (v i:ℝ) := by
    intro i ir
    obtain ⟨im,b,y⟩ := mem_filter.mp ir
    obtain ⟨n,g,_,q⟩ := sel N i im
    exact ⟨n,g,q,b.trans (Nat.mul_le_mul_right _ (Nat.le_succ C)),y⟩
  have miss := missed_large (W:=W) hj ps dis size hg (Nat.succ_pos C) pn large mp mN mv hV
    hb (filter_subset _ _) (fun _ hw => (mem_filter.mp hw).2) low valid
  refine comparison_arith ma mp bp mb tp tm Epos veq miss ?_
  have b := unused_deficit (N:=N) hV hb
  dsimp [W,E]
  linarith only [b,budget]

def H (p N : ℕ) := ((range N).filter fun i => p ∣ v i).card

def freq (P : ℕ → Prop) (N : ℕ) := ((range N).filter P).card

def Marked (F : Finset ℕ) (P : ℕ → Prop) : Prop :=
  ∀ x y : ℕ, mask F x = mask F y → (P x ↔ P y)

lemma mask_mono {F G : Finset ℕ} {x y : ℕ} (hs : F ⊆ G) (h : mask G x = mask G y) :
    mask F x = mask F y := by
  ext p
  by_cases hp : p ∈ F
  · have h' := Finset.ext_iff.mp h p
    simpa only [mask,mem_filter,hp,hs hp] using h'
  simp [mask,hp]

lemma marked_dvd {F : Finset ℕ} {p : ℕ} (hp : p ∈ F) : Marked F (p ∣ ·) := by
  intro x y eq
  simpa only [mask,mem_filter,hp,true_and] using (Finset.ext_iff.mp eq p)

def fibres (F : Finset ℕ) (P : ℕ → Prop) :=
  F.powerset.filter fun α => ∃ i, P i ∧ mask F (v i) = α

def parts (F : Finset ℕ) (P : ℕ → Prop) (α : Finset ℕ) (N : ℕ) :=
  ((range N).filter P).filter fun i => mask F (v i) = α

lemma parts_total (F : Finset ℕ) (P : ℕ → Prop) (N : ℕ) :
    ∑ α ∈ fibres F P, ((parts F P α N).card:ℝ) = freq P N := by
  have h : ((range N).filter P).card =
      ∑ α ∈ fibres F P, (parts F P α N).card := by
    apply card_eq_sum_card_fiberwise (f:=fun i => mask F (v i))
    intro i hi
    exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),
      i,(mem_filter.mp hi).2,rfl⟩
  unfold freq
  exact_mod_cast h.symm

lemma parts_target {F : Finset ℕ} {P B : ℕ → Prop} {T : Finset ℕ → Finset ℕ}
    (inj : ∀ i k, P i → P k → T (mask F (v i)) = T (mask F (v k)) →
      mask F (v i) = mask F (v k))
    (img : ∀ i k, P i → T (mask F (v i)) = mask F (v k) → B k)
    (N : ℕ) :
    ∑ α ∈ fibres F P, (count F (T α) N:ℝ) ≤ freq B N := by
  have js : Set.InjOn T ((fibres F P : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    intro α ha β hb eq
    obtain ⟨i,pi,rfl⟩ := (mem_filter.mp ha).2
    obtain ⟨k,pk,rfl⟩ := (mem_filter.mp hb).2
    exact inj i k pi pk eq
  have b : (∑ α ∈ fibres F P, count F (T α) N) ≤ freq B N := by
    rw [←sum_image (f:=fun β => count F β N) js]
    unfold count freq
    rw [sum_card_fiberwise_eq_card_filter]
    apply card_le_card
    intro k hk
    obtain ⟨r,t⟩ := mem_filter.mp hk
    obtain ⟨α,hα,e⟩ := mem_image.mp t
    obtain ⟨i,pi,rfl⟩ := (mem_filter.mp hα).2
    exact mem_filter.mpr ⟨r,img i k pi e⟩
  exact_mod_cast b

theorem transfer {j : ℕ} (hj : 0 < j) {P B : ℕ → Prop} {T : Finset ℕ → Finset ℕ}
    {a b : ℝ} (bp : 0 ≤ b)
    (sel : ∀ i, P i → good j i ∧ T (mask (panel j) (v i)) ⊆ panel j ∧
      fit (panel j) (T (mask (panel j) (v i))) (X i) (Y i) ∧
      b * mass (panel j) (T (mask (panel j) (v i))) = a * mass (panel j) (mask (panel j) (v i)))
    (inj : ∀ i k, P i → P k → T (mask (panel j) (v i)) = T (mask (panel j) (v k)) →
      mask (panel j) (v i) = mask (panel j) (v k))
    (img : ∀ i k, P i → T (mask (panel j) (v i)) = mask (panel j) (v k) → B k) :
    LeN (fun N => (1-tax j)*a*freq P N) (fun N => b*freq B N) := by
  let F := panel j
  have base : ∀ α ∈ fibres F P, LeN
      (fun N => (1-tax j)*a*(parts F P α N).card) (fun N => b*count F (T α) N) := by
    intro α hα
    obtain ⟨p,u⟩ := mem_filter.mp hα
    obtain ⟨i,hi,rfl⟩ := u
    obtain ⟨_,bs,_,r⟩ := sel i hi
    have z := compare_masks hj (mem_powerset.mp p) bs (parts F P (mask F (v i))) (by
      intro N k hk
      obtain ⟨h,e⟩ := mem_filter.mp hk
      obtain ⟨kr,pk⟩ := mem_filter.mp h
      have q := (sel k pk)
      refine ⟨mem_range.mp kr,q.1,e,?_⟩
      rw [←e]
      exact q.2.2.1)
    have mp := mass_pos (panel_prime j) (mask F (v i))
    intro ε e
    filter_upwards [(z.mul bp) (ε*mass F (mask F (v i))) (by exact mul_pos e mp)] with N y
    apply le_of_mul_le_mul_right _ mp
    have eq : b * ((1-tax j) * mass F (T (mask F (v i))) *
        ((parts F P (mask F (v i)) N).card:ℝ)) =
        (1-tax j)*a*(parts F P (mask F (v i)) N).card*mass F (mask F (v i)) := by
      rw [show b * ((1-tax j) * mass F (T (mask F (v i))) *
          ((parts F P (mask F (v i)) N).card:ℝ)) =
        (1-tax j)*(b*mass F (T (mask F (v i))))*((parts F P (mask F (v i)) N).card:ℝ) by ring,r]
      ring
    change (1-tax j)*a*(parts F P (mask F (v i)) N).card * _ ≤ _
    rw [←eq]
    dsimp [F] at y ⊢
    linarith only [y]
  intro ε e
  filter_upwards [LeN.sum (s:=fibres F P)
    (x:=fun α N => (1-tax j)*a*(parts F P α N).card)
    (y:=fun α N => b*count F (T α) N) base ε e] with N h
  rw [←mul_sum,←mul_sum,parts_total] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (parts_target inj img N) bp) le_rfl)

lemma freq_le (P : ℕ → Prop) (N : ℕ) : (freq P N:ℝ) ≤ N := by
  exact_mod_cast (show freq P N ≤ N by
    unfold freq
    exact (card_le_card (filter_subset _ _)).trans (card_range _).le)

lemma freq_mono {P Q : ℕ → Prop} (h : ∀ i, P i → Q i) (N : ℕ) : freq P N ≤ freq Q N :=
  card_le_card (fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,h i (mem_filter.mp hi).2⟩)

lemma freq_and (P Q : ℕ → Prop) [DecidablePred Q] (N : ℕ) :
    freq (fun i => P i ∧ Q i) N = (((range N).filter P).filter Q).card := by
  unfold freq
  congr 1
  ext i
  simp [and_assoc]

lemma freq_split (P Q : ℕ → Prop) (N : ℕ) :
    (freq (fun i => P i ∧ Q i) N:ℝ) + (freq (fun i => P i ∧ ¬ Q i) N:ℝ) =
      freq P N := by
  have h := card_filter_add_card_filter_not (s:=(range N).filter P) Q
  rw [freq_and P Q,freq_and P (fun i => ¬ Q i)]
  unfold freq
  exact_mod_cast h

lemma good_freq (j N : ℕ) (P : ℕ → Prop) :
    freq P N ≤ freq (fun i => P i ∧ good j i) N + 2*(sick (2*j) N).card + 3 := by
  let D := ((range N).filter P).filter fun i => ¬good j i
  have sub : D ⊆ ((spoilt j N).image (· + 3)) ∪ range 3 := by
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    have t := mem_range.mp (mem_filter.mp a).1
    by_cases l : 3 ≤ i
    · refine mem_union_left _ (mem_image.mpr ⟨i-3,?_,by omega⟩)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,fun s => b ⟨l,s⟩⟩
    exact mem_union_right _ (mem_range.mpr (by omega))
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at h
  have eq := card_filter_add_card_filter_not (s:=(range N).filter P) (good j)
  have eq' : freq (fun i => P i ∧ good j i) N + D.card = freq P N := by
    rw [freq_and P (good j)]
    exact eq
  have hs := spoilt_count j N
  have hq : ((spoilt j N).image (· + 3)).card ≤ (spoilt j N).card := card_image_le
  omega

def usable (j : ℕ) : Prop :=
  0 < j ∧ ∀ N : ℕ, 2*((sick (2*j) N).card:ℝ) ≤ tax j*N

theorem usable_often : ∀ᶠ j in atTop, usable j := by
  obtain ⟨C,_,h⟩ := uniform_tail
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  obtain ⟨m,hm⟩ := exists_nat_gt C
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop k,eventually_ge_atTop 1] with j jm jk jp
  refine ⟨jp,?_⟩
  intro N
  have s := hk (2*j) (by omega) N
  push_cast at s
  have t : 1 ≤ (j:ℝ) := by exact_mod_cast jp
  have cl : C ≤ (j:ℝ) := hm.le.trans (by exact_mod_cast jm)
  have bound : 2*(j:ℝ)^3 ≤ (2*(j:ℝ))^6 := by
    have u : (j:ℝ)^3 ≤ (j:ℝ)^6 := pow_le_pow_right₀ t (by decide)
    linarith only [u,show 0 ≤ (j:ℝ)^6 by positivity]
  have r := (mul_le_mul_of_nonneg_right bound
    (by positivity : 0 ≤ ((sick (2*j) N).card:ℝ))).trans
    (s.trans (mul_le_mul_of_nonneg_right cl (by positivity : 0 ≤ (N:ℝ))))
  unfold tax
  field_simp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (j:ℝ))
  linarith only [r]

theorem panel_event {F : Finset ℕ} (ps : primes F) : ∀ᶠ j in atTop, F ⊆ panel j := by
  filter_upwards [eventually_ge_atTop (F.sup id)] with j h
  intro p hp
  have q : p ≤ j := (show p ≤ F.sup id from le_sup (f:=id) hp).trans h
  have z : 2*j ≤ (2*j)^10 := Nat.le_self_pow (by decide) _
  exact mem_thru.mpr ⟨by omega,ps p hp⟩

theorem prime_event {p : ℕ} (hp : p.Prime) : ∀ᶠ j in atTop, p ∈ panel j := by
  filter_upwards [panel_event (F:={p}) (by simpa [primes] using hp)] with j hj
  exact hj (mem_singleton_self _)

lemma transfer_full {j : ℕ} (hj : usable j) {P B : ℕ → Prop} {T : Finset ℕ → Finset ℕ}
    {a b : ℝ} (ap : 0 ≤ a) (bp : 0 ≤ b)
    (sel : ∀ i, P i → good j i → T (mask (panel j) (v i)) ⊆ panel j ∧
      fit (panel j) (T (mask (panel j) (v i))) (X i) (Y i) ∧
      b * mass (panel j) (T (mask (panel j) (v i))) = a * mass (panel j) (mask (panel j) (v i)))
    (inj : ∀ i k, P i → P k → T (mask (panel j) (v i)) = T (mask (panel j) (v k)) →
      mask (panel j) (v i) = mask (panel j) (v k))
    (img : ∀ i k, P i → T (mask (panel j) (v i)) = mask (panel j) (v k) → B k) :
    LeN (fun N => a*freq P N) (fun N => b*freq B N + a*2*tax j*N) := by
  let D := fun i => P i ∧ good j i
  have base := transfer hj.1 (P:=D) (B:=B) (T:=T) (a:=a) bp
    (fun i h => ⟨h.2,sel i h.1 h.2⟩) (fun i k h t => inj i k h.1 t.1)
    (fun i k h => img i k h.1)
  have eps := base.add (LeN.const_zero (a*3))
  intro ε ep
  filter_upwards [eps ε ep] with N z
  have h : (freq P N:ℝ) ≤ (freq D N:ℝ)+2*(sick (2*j) N).card+3 := by
    unfold D
    exact_mod_cast good_freq j N P
  have u : (freq P N:ℝ) ≤ (1-tax j)*freq D N + 2*tax j*N + 3 := by
    linarith only [h,hj.2 N,mul_le_mul_of_nonneg_left (freq_le D N) (tax_pos hj.1).le]
  linarith only [z,mul_le_mul_of_nonneg_left u ap]

theorem tax_event (C ε : ℝ) (he : 0 < ε) : ∀ᶠ j : ℕ in atTop, C * tax j ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (C/ε)
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop 1] with j jn jp
  have j1 : (1:ℝ) ≤ j := by exact_mod_cast jp
  have hj : C/ε ≤ (j:ℝ)^2 := hn.le.trans
    ((show (n:ℝ) ≤ j by exact_mod_cast jn).trans (by nlinarith))
  unfold tax
  rw [mul_one_div,div_le_iff₀ (by positivity : 0 < (j:ℝ)^2),mul_comm]
  exact (div_le_iff₀ he).mp hj

lemma erase_preserves {F G : Finset ℕ} {x y p : ℕ} (fg : F ⊆ G) (out : p ∉ F)
    (h : (mask G x).erase p = mask G y) : mask F x = mask F y := by
  ext q
  by_cases hq : q ∈ F
  · have ne : q ≠ p := fun e => out (e ▸ hq)
    have t := Finset.ext_iff.mp h q
    simpa [mask,hq,fg hq,ne] using t
  simp [mask,hq]

theorem delete_at {j p : ℕ} {F : Finset ℕ} {P : ℕ → Prop}
    (hj : usable j) (hp : p.Prime) (hit : p ∈ panel j)
    (fs : F ⊆ panel j) (out : p ∉ F) (pm : Marked F P) :
    LeN (fun N => ((p:ℝ)-1)*freq (fun i => P (v i) ∧ p ∣ v i) N)
      (fun N => 1*freq (fun i => P (v i) ∧ ¬p ∣ v i) N + ((p:ℝ)-1)*2*tax j*N) := by
  have a : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
  apply transfer_full hj (T:=fun α => α.erase p) (sub_nonneg.mpr a) zero_le_one
  · intro i h g
    have pmem : p ∈ mask (panel j) (v i) := mem_filter.mpr ⟨hit,h.2⟩
    refine ⟨(erase_subset _ _).trans (filter_subset _ _),?_,?_⟩
    · exact fit_sub (fit_of_rule (panel_prime j) (positive _) (positive _) (shift g).2.1)
        (erase_subset _ _)
    rw [one_mul]
    exact mass_ratio hit pmem hp
  · intro i k pi pk h
    have x : p ∈ mask (panel j) (v i) := mem_filter.mpr ⟨hit,pi.2⟩
    have y : p ∈ mask (panel j) (v k) := mem_filter.mpr ⟨hit,pk.2⟩
    exact (insert_erase x).symm.trans ((congrArg (insert p) h).trans (insert_erase y))
  intro i k pi h
  refine ⟨(pm _ _ (erase_preserves fs out h)).mp pi.1,?_⟩
  intro d
  have y : p ∈ mask (panel j) (v k) := mem_filter.mpr ⟨hit,d⟩
  rw [←h] at y
  exact notMem_erase _ _ y

/-- Deleting p from every label refining a fixed finite pattern.
The other prime indicators may be arbitrarily correlated. -/
theorem deletion {p : ℕ} {F : Finset ℕ} {P : ℕ → Prop}
    (hp : p.Prime) (ps : primes F) (out : p ∉ F) (pm : Marked F P) :
    LeN (fun N => (p:ℝ)*freq (fun i => P (v i) ∧ p ∣ v i) N)
      (fun N => (freq (fun i => P (v i)) N:ℝ)) := by
  intro ε e
  obtain ⟨j,⟨⟨uj,pj⟩,fj⟩,tj⟩ :=
    (((usable_often.and (prime_event hp)).and (panel_event ps)).and
      (tax_event (((p:ℝ)-1)*2) (ε/2) (by positivity))).exists
  filter_upwards [delete_at uj hp pj fj out pm (ε/2) (by positivity)] with N h
  have sp := freq_split (fun i => P (v i)) (fun i => p ∣ v i) N
  linarith only [sp,h,mul_le_mul_of_nonneg_right tj (by positivity : 0 ≤ (N:ℝ))]

theorem insert_at {j p : ℕ} {P B : ℕ → Prop} (hj : usable j) (hp : p.Prime)
    (hit : p ∈ panel j)
    (sel : ∀ i, P i → ¬ p ∣ v i)
    (fits : ∀ i, P i → good j i → fit (panel j) (insert p (mask (panel j) (v i))) (X i) (Y i))
    (img : ∀ i k, P i → insert p (mask (panel j) (v i)) = mask (panel j) (v k) → B k) :
    LeN (fun N => (freq P N:ℝ)) (fun N => ((p:ℝ)-1)*freq B N + 2*tax j*N) := by
  have a : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
  have T : ∀ i, P i → (insert p (mask (panel j) (v i))).erase p = mask (panel j) (v i) := by
    intro i hi
    exact erase_insert (fun h => sel i hi (mem_filter.mp h).2)
  have m := transfer_full hj (T:=insert p) (a:=1) (P:=P) (B:=B)
    zero_le_one (sub_nonneg.mpr a) (by
      intro i hi g
      refine ⟨insert_subset hit (filter_subset _ _),fits i hi g,?_⟩
      have eq := mass_ratio hit (mem_insert_self p (mask (panel j) (v i))) hp
      rw [T i hi] at eq
      exact eq.symm.trans (one_mul _).symm)
    (by
      intro i k pi pk h
      exact (T i pi).symm.trans ((congrArg (fun α : Finset ℕ => α.erase p) h).trans (T k pk)))
    img
  simpa only [one_mul] using m

lemma freq_congr {P Q : ℕ → Prop} (h : ∀ i, P i ↔ Q i) : freq P = freq Q := by
  rw [show P = Q from funext fun i => propext (h i)]

lemma freq_hits (p : ℕ) : freq (fun i => p ∣ v i) = H p := by
  funext N
  unfold freq H
  congr 1
  ext i
  simp

lemma freq_true (N : ℕ) : freq (fun _ => True) N = N := by
  unfold freq
  refine (congrArg card (show _ = range N from ?_)).trans (card_range N)
  ext i
  simp

theorem hit_upper {p : ℕ} (hp : p.Prime) :
    LeN (fun N => (p:ℝ)*H p N) (fun N => (N:ℝ)) := by
  have h := deletion (F:=∅) (P:=fun _ => True) hp (by simp [primes])
    (notMem_empty p) (by intro a b _; trivial)
  simpa only [true_and,freq_hits,freq_true] using h

theorem retain_absent {p : ℕ} {F : Finset ℕ} {P : ℕ → Prop}
    (hp : p.Prime) (ps : primes F) (out : p ∉ F) (pm : Marked F P) :
    LeN (fun N => (1-1/(p:ℝ))*freq (fun i => P (v i)) N)
      (fun N => (freq (fun i => P (v i) ∧ ¬ p ∣ v i) N:ℝ)) := by
  have pos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have h := (deletion hp ps out pm).mul (by positivity : 0 ≤ 1/(p:ℝ))
  intro ε e
  filter_upwards [h ε e] with N t
  have u := freq_split (fun i => P (v i)) (fun i => p ∣ v i) N
  rw [←mul_assoc,one_div,inv_mul_cancel₀ pos.ne',one_mul] at t
  rw [one_div]
  linarith only [t,u]

theorem retain_many {P : ℕ → Prop} {F G : Finset ℕ}
    (ps : primes F) (gs : primes G) (dis : Disjoint F G) (pm : Marked G P) :
    LeN (fun N => density F * freq (fun i => P (v i)) N)
      (fun N => (freq (fun i => P (v i) ∧ mask F (v i) = ∅) N:ℝ)) := by
  induction F using Finset.induction_on with
  | empty =>
    simp only [density,prod_empty,one_mul,mask,filter_empty,and_true]
    exact LeN.refl _
  | @insert p F out ih =>
    obtain ⟨pn,dj⟩ := disjoint_insert_left.mp dis
    have fs : primes F := fun _ h => ps _ (mem_insert_of_mem h)
    have hp := ps p (mem_insert_self _ _)
    have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have lo : 0 ≤ 1-1/(p:ℝ) := by
      rw [sub_nonneg,div_le_iff₀ pp,one_mul]
      exact_mod_cast hp.one_lt.le
    have h := (ih fs dj).mul lo
    have hU : primes (F ∪ G) := fun q hq =>
      (mem_union.mp hq).elim (fs q) (gs q)
    have hu : p ∉ F ∪ G := fun hq => (mem_union.mp hq).elim out pn
    have m : Marked (F ∪ G) (fun z => P z ∧ mask F z = ∅) := by
      intro x y eq
      dsimp only
      rw [pm x y (mask_mono subset_union_right eq),mask_mono subset_union_left eq]
    have b := h.trans (retain_absent (P:=fun z => P z ∧ mask F z = ∅) hp hU hu m)
    have dt : density (insert p F) = (1-1/(p:ℝ))*density F := by unfold density; rw [prod_insert out]
    have f : freq (fun i => (P (v i) ∧ mask F (v i) = ∅) ∧ ¬p ∣ v i) =
        freq (fun i => P (v i) ∧ mask (insert p F) (v i) = ∅) := by
      apply freq_congr
      intro i
      rw [mask_insert out]
      simp [and_assoc]
    simpa only [f,dt,mul_assoc] using b

def atom (p : ℕ) (F : Finset ℕ) (z : ℕ) : Prop :=
  p ∣ z ∧ mask (F.erase p) z = ∅

theorem atom_lower {p : ℕ} {F : Finset ℕ} (hp : p.Prime)
    (hit : p ∈ F) (ps : primes F) :
    LeN (fun N => density F * H p N)
      (fun N => (freq (fun i => atom p F (v i)) N:ℝ)) := by
  have es : primes (F.erase p) := fun q h => ps q (mem_erase.mp h).2
  have g : primes {p} := by simpa [primes] using hp
  have t := retain_many es g (by simp : Disjoint (F.erase p) {p})
    (marked_dvd (mem_singleton_self p))
  have den : density F = (1-1/(p:ℝ))*density (F.erase p) := by
    have eq : density (insert p (F.erase p)) = (1-1/(p:ℝ))*density (F.erase p) := by
      unfold density
      rw [prod_insert (notMem_erase _ _)]
    rwa [insert_erase hit] at eq
  have h : density F ≤ density (F.erase p) := by
    rw [den]
    exact mul_le_of_le_one_left (density_pos es).le (sub_le_self _ (by positivity))
  apply LeN.trans _ t
  apply LeN.of_le
  apply Eventually.of_forall
  intro N
  rw [freq_hits]
  exact mul_le_mul_of_nonneg_right h (by positivity)

def opportunity (p : ℕ) (F : Finset ℕ) (i : ℕ) : Prop :=
  ¬p ∣ v i ∧ ¬p ∣ Y i ∧ (¬p ∣ X i ∨ atom p F (X i))

lemma fit_insert {F : Finset ℕ} {x y z p : ℕ} (ps : primes F)
    (px : 0 < x) (pz : 0 < z) (run : rule x y z)
    (fy : ¬ p ∣ y) (fx : ¬ p ∣ x ∨ atom p F x) :
    fit F (insert p (mask F z)) x y := by
  have f := fit_of_rule ps px pz run
  constructor
  · rcases fx with nx|a
    · refine le_trans (card_le_card ?_) f.1
      intro q hq
      obtain ⟨u,w⟩ := mem_inter.mp hq
      refine mem_inter.mpr ⟨u,(mem_insert.mp w).resolve_left ?_⟩
      rintro rfl
      exact nx (mem_filter.mp u).2
    apply le_trans _ (card_singleton p).le
    apply card_le_card
    intro q hq
    rw [mem_singleton]
    by_contra hn
    obtain ⟨m,d⟩ := mem_filter.mp (mem_inter.mp hq).1
    have h : q ∈ mask (F.erase p) x := mem_filter.mpr ⟨mem_erase.mpr ⟨hn,m⟩,d⟩
    rw [a.2] at h
    exact notMem_empty _ h
  apply eq_empty_of_forall_notMem
  intro q hq
  obtain ⟨u,w⟩ := mem_inter.mp hq
  rcases mem_insert.mp w with rfl|w
  · exact fy (mem_filter.mp u).2
  have h : q ∈ mask F y ∩ mask F z := mem_inter.mpr ⟨u,w⟩
  exact (show q ∉ mask F y ∩ mask F z by rw [f.2]; simp) h

theorem insert_opportunity {j p : ℕ} (hj : usable j) (hp : p.Prime)
    (hit : p ∈ panel j) :
    LeN (fun N => (freq (opportunity p (panel j)) N:ℝ))
      (fun N => ((p:ℝ)-1)*H p N + 2*tax j*N) := by
  rw [←freq_hits p]
  apply insert_at hj hp hit
  · exact fun i h => h.1
  · exact fun i h g => fit_insert (panel_prime j) (positive _) (positive _)
      (shift g).2.1 h.2.1 h.2.2
  intro i k _ eq
  have h : p ∈ mask (panel j) (v k) := eq ▸ mem_insert_self _ _
  exact (mem_filter.mp h).2

lemma freq_lag_le (P : ℕ → Prop) (no : ¬P 0) (L N : ℕ) :
    freq (fun i => P (i-L)) N ≤ freq P N := by
  apply card_le_card_of_injOn (fun i => i-L)
  · intro i hi
    obtain ⟨n,q⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.sub_le i L).trans_lt (mem_range.mp n)),q⟩
  intro i hi k hk eq
  have il : i-L ≠ 0 := fun z => no (z ▸ (mem_filter.mp hi).2)
  have kl : k-L ≠ 0 := fun z => no (z ▸ (mem_filter.mp hk).2)
  change i-L=k-L at eq
  omega

lemma freq_union_le (A B : ℕ → Prop) (N : ℕ) :
    freq (fun i => A i ∨ B i) N ≤ freq A N + freq B N := by
  unfold freq
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  simp only [mem_filter] at hi
  simp only [mem_union,mem_filter]
  tauto

theorem opportunity_count {p : ℕ} (hp : p.Prime) (F : Finset ℕ) (N : ℕ) :
    (N:ℝ) + freq (fun i => atom p F (v i)) N ≤
      freq (opportunity p F) N + 3*(H p N:ℝ) := by
  let D := fun i => p ∣ v i
  let U := fun i => atom p F (v i)
  let V := fun i => D i ∧ ¬ U i
  let Z := opportunity p F
  let T := fun i => D i ∨ D (i-1) ∨ V (i-2)
  have cov : freq (fun _ => True) N ≤ freq Z N + (freq D N + (freq D N + freq V N)) := by
    have step : ∀ i, True → Z i ∨ T i := by
      intro i _
      dsimp [T,Z,opportunity,D,V,U,X,Y]
      tauto
    have n : ¬D 0 := hp.not_dvd_one
    have n' : ¬V 0 := fun h => n h.1
    refine (freq_mono step N).trans ((freq_union_le Z T N).trans (Nat.add_le_add le_rfl ?_))
    apply (freq_union_le D _ N).trans
    refine Nat.add_le_add le_rfl ?_
    exact (freq_union_le _ _ N).trans (Nat.add_le_add
      (freq_lag_le D n 1 N) (freq_lag_le V n' 2 N))
  rw [freq_true] at cov
  have r : (N:ℝ) ≤ freq Z N + ((freq D N:ℝ) + ((freq D N:ℝ) + freq V N)) := by exact_mod_cast cov
  have eq : (freq U N:ℝ) + freq V N = freq D N := by
    have t := freq_split D U N
    have u : freq (fun i => D i ∧ U i) = freq U := freq_congr fun _ =>
      ⟨And.right,fun hi => ⟨hi.1,hi⟩⟩
    rw [u] at t
    exact t
  have h : freq D = H p := freq_hits p
  rw [h] at eq r
  change (N:ℝ) + freq U N ≤ freq Z N + 3*(H p N:ℝ)
  linarith only [r,eq]

/-- Positive relative margin: the restrictive event of a
single prime on the two-back term has density of order 1/j
whereas all comparison losses are of order 1/j². -/
lemma choose_panel {p : ℕ} (hp : p.Prime) :
    ∃ j, usable j ∧ p ∈ panel j ∧
      2*((p:ℝ)+2)*tax j < density (panel j) := by
  obtain ⟨A,hA⟩ := levels
  obtain ⟨j,⟨⟨l,u⟩,pj⟩,big⟩ :=
    (((hA.and usable_often).and (prime_event hp)).and
      (eventually_ge_atTop (A*(p+2)))).exists
  refine ⟨j,u,pj,?_⟩
  have a := l.1
  have k := u.1
  have b : (A:ℝ)*((p:ℝ)+2) ≤ j := by exact_mod_cast big
  have lhs : (A:ℝ)*j * (2*((p:ℝ)+2)*tax j) ≤ 2 := by
    unfold tax
    field_simp
    linarith only [b]
  have r : 4 ≤ (A:ℝ)*j * density (panel j) := l.2.2.2
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (A:ℝ)*j)
  linarith only [lhs,r]

lemma improved_gate {r d t : ℝ} {H : ℕ → ℝ}
    (pr : 0 < r) (pd : 0 < d) (lt : d < r) (margin : 2*r*t < d)
    (h : LeN (fun N => (1-2*t)*N) (fun N => (r-d)*H N)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, (N:ℝ) + c*N ≤ r*H N := by
  let c := (d-2*r*t)/(2*r)
  have cp : 0 < c := div_pos (sub_pos.mpr margin) (by positivity)
  have e : 2*r*c = d-2*r*t := mul_div_cancel₀ _ (by positivity)
  refine ⟨c,cp,?_⟩
  filter_upwards [h c cp] with N b
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  linarith only [mul_le_mul_of_nonneg_left b pr.le,congrArg (fun s : ℝ => s*N) e,
    show 0 ≤ d*c*N by positivity]

lemma hit_step (p N : ℕ) : H p (N+1) ≤ H p N+1 := by
  unfold H
  rw [range_add_one,filter_insert]
  split
  · exact card_insert_le _ _
  exact Nat.le_succ _

theorem hit_upper_succ {p : ℕ} (hp : p.Prime) :
    LeN (fun N => (p:ℝ)*H p (N+1)) (fun N => (N:ℝ)) := by
  have h := (hit_upper hp).add (LeN.const_zero p)
  intro ε e
  filter_upwards [h ε e] with N z
  have s : (H p (N+1):ℝ) ≤ H p N + (1:ℝ) := by exact_mod_cast hit_step p N
  linarith only [z,mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ (p:ℝ))]

theorem strict_lower {p : ℕ} (hp : p.Prime) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, (N:ℝ) + c*N ≤ ((p:ℝ)+2)*H p N := by
  obtain ⟨j,hj,hit,sep⟩ := choose_panel hp
  have dn := density_pos (panel_prime j)
  have ds := density_le (panel_prime j)
  have r : density (panel j) < (p:ℝ)+2 := by
    linarith only [ds,show (0:ℝ) ≤ p by positivity]
  apply improved_gate (H:=fun N => (H p N:ℝ)) (by positivity) dn r sep
  intro ε e
  have op := insert_opportunity hj hp hit
  have atm := atom_lower hp hit (panel_prime j)
  filter_upwards [op (ε/2) (by positivity),atm (ε/2) (by positivity)] with N s t
  linarith only [s,t,opportunity_count hp (panel j) N]

/-- Every gap of at least two between the primes gives a positive
linear gap in frequency even after adding a position to the upper count. -/
theorem strict_hits {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (gap : p+2 ≤ q) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, (H q (N+1):ℝ)+c*N ≤ (H p N:ℝ) := by
  obtain ⟨c,cp,h⟩ := strict_lower hp
  have r : 0 < (p:ℝ)+2 := by positivity
  have le : (p:ℝ)+2 ≤ q := by exact_mod_cast gap
  refine ⟨(c/2)/((p:ℝ)+2),by positivity,?_⟩
  filter_upwards [h,hit_upper_succ hq (c/2) (by positivity)] with N a b
  apply le_of_mul_le_mul_left _ r
  rw [mul_add,←mul_assoc _ _ (N:ℝ),mul_div_cancel₀ _ r.ne']
  linarith only [a,b,mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ (H q (N+1):ℝ))]
end
end PrimeStream.Clean

/-! Fixed-mask comparisons on arbitrary initial segments of A256224.
This strengthens a count comparison to control the actual scheduled
heights. All estimates use the same finite set of primes at each level. -/

namespace PrimeStream.Parity
open Finset Filter Sieve Clean OMA.S_oeis_a256224
noncomputable section
open scoped Classical

def above (j : ℕ) (β : Finset ℕ) (M : ℕ) (V : ℝ) : Finset ℕ :=
  (range M).filter fun i => good j i ∧ fit (panel j) β (X i) (Y i) ∧ V < (v i : ℝ)

lemma keep_above (j : ℕ) (β : Finset ℕ) (M C : ℕ) (V : ℝ) :
    (above j β M V).card ≤ ((above j β M V).filter fun i => X i ≤ C*M).card +
        ((range M).filter (fun i => C*M < a (i+1))).card := by
  have h := card_filter_add_card_filter_not (s:=above j β M V) (fun i => X i ≤ C*M)
  rw [← h]
  apply Nat.add_le_add_left
  apply card_le_card_of_injOn (fun i => i-2)
  · intro i hi
    obtain ⟨hm,hn⟩ := mem_filter.mp hi
    have lt := mem_range.mp (mem_filter.mp hm).1
    exact mem_filter.mpr ⟨mem_range.mpr (show i-2 < M by omega), by
      rw [original]
      exact lt_of_not_ge hn⟩
  intro i hi k hk e
  have x := (mem_filter.mp (mem_filter.mp hi).1).2.1.1
  have y := (mem_filter.mp (mem_filter.mp hk).1).2.1.1
  change i-2 = k-2 at e
  omega

/-- A single cutoff works for all trial heights up to a fixed multiple
of the prefix length. The multiplier may be arbitrarily large. -/
theorem sparse_above {j : ℕ} {β : Finset ℕ} (hj : 0 < j) (hs : β ⊆ panel j)
    {a₀ γ : ℝ} (ha : 0 < a₀) (hg : 0 < γ) :
    ∀ᶠ M : ℕ in atTop, ∀ V : ℝ, 0 ≤ V → V ≤ M / a₀ →
      (count (panel j) β M:ℝ) + 2*γ*M < (1-tax j)*mass (panel j) β*V →
      ((above j β M V).card:ℝ) ≤ 2*γ*M := by
  obtain ⟨C,cap⟩ := tight γ hg
  obtain ⟨Q,ps,dis,size⟩ := weight_large (panel j)
    ((1/a₀/γ+1)+(((C+1:ℕ):ℝ)+1)/γ)
  filter_upwards [cap,eventually_ge_atTop 1,eventually_ge_atTop (2*Q.card),
    budget_zero j Q γ hg] with M hc pn large budget
  intro V hv le deficit
  by_contra! many
  let R := (above j β M V).filter fun i => X i ≤ C*M
  have low : γ*M ≤ (R.card:ℝ) := by
    have kr : ((above j β M V).card:ℝ) ≤ (R.card:ℝ) +
        ((range M).filter (fun i => C*M < a (i+1))).card := by
      exact_mod_cast keep_above j β M C V
    linarith only [kr,hc,many]
  have valid : ∀ i ∈ R, i < M ∧ good j i ∧ fit (panel j) β (X i) (Y i) ∧
      X i ≤ (C+1)*M ∧ V < (v i:ℝ) := by
    intro i ir
    obtain ⟨im,b⟩ := mem_filter.mp ir
    obtain ⟨n,g,ok,up⟩ := mem_filter.mp im
    exact ⟨mem_range.mp n,g,ok,b.trans (Nat.mul_le_mul_right _ (Nat.le_succ C)),up⟩
  let W := (box (panel j) β V).filter (unused M)
  have miss := missed_large (W:=W) hj ps dis size hg (Nat.succ_pos C) pn large ha
    le_rfl le hv hs (filter_subset _ _) (fun _ hw => (mem_filter.mp hw).2) low valid
  have loss := unused_deficit (N:=M) hv hs
  unfold W at miss
  linarith only [loss,miss,deficit,budget]

def behind (j : ℕ) (β : Finset ℕ) (N : ℕ) (V ε : ℝ) :=
  (above j β N V).filter fun i =>
    (count (panel j) β i:ℝ) + ε*N < (1-tax j)*mass (panel j) β*V

theorem sparse_behind {j : ℕ} {β : Finset ℕ} (hj : 0 < j) (hs : β ⊆ panel j)
    {ε δ : ℝ} (ep : 0 < ε) (dp : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ V : ℝ, 0 ≤ V → V ≤ 2*N →
      ((behind j β N V ε).card:ℝ) ≤ δ*N := by
  let γ := min ε δ / 4
  have hg : 0 < γ := by unfold γ; positivity
  have ge : 2*γ ≤ ε := by unfold γ; linarith [min_le_left ε δ]
  have gd : 4*γ ≤ δ := by unfold γ; linarith [min_le_right ε δ]
  obtain ⟨L,cut⟩ := eventually_atTop.1 (sparse_above hj hs hg hg)
  filter_upwards [LeN.const_zero ((L:ℝ)+1) γ hg] with N large
  intro V hv vmax
  by_contra! many
  let B := behind j β N V ε
  change δ*(N:ℝ) < (B.card:ℝ) at many
  have pn : 0 ≤ (N:ℝ) := by positivity
  have nn : B.Nonempty := by
    apply card_pos.mp
    exact_mod_cast (show (0:ℝ) < B.card by linarith [mul_nonneg dp.le pn])
  let M := B.max' nn
  have mh : M ∈ B := max'_mem _ nn
  obtain ⟨ab,bad⟩ := mem_filter.mp mh
  have mn : (M:ℝ) ≤ N := by exact_mod_cast (mem_range.mp (mem_filter.mp ab).1).le
  have sub : B ⊆ insert M (above j β M V) := by
    intro i h
    by_cases same : i = M
    · exact mem_insert.mpr (Or.inl same)
    have lt : i < M := lt_of_le_of_ne (le_max' B i h) same
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr lt,
      (mem_filter.mp (mem_filter.mp h).1).2⟩)
  have c : (B.card:ℝ) ≤ ((above j β M V).card:ℝ) + 1 := by
    exact_mod_cast (card_le_card sub).trans (card_insert_le _ _)
  have m : ((above j β M V).card:ℝ) ≤ M := by
    exact_mod_cast (card_le_card (show above j β M V ⊆ range M from filter_subset _ _)).trans
      (card_range M).le
  have ml : 2*γ*N ≤ (M:ℝ) := by
    linarith only [m,c,large,many,mul_le_mul_of_nonneg_right gd pn,show (0:ℝ) ≤ L by positivity]
  have ll : L ≤ M := by
    exact_mod_cast (show (L:ℝ) ≤ M by linarith only [large,ml,mul_nonneg hg.le pn])
  have bh : 2*γ*M ≤ ε*N :=
    (mul_le_mul_of_nonneg_left mn (by positivity : 0 ≤ 2*γ)).trans (mul_le_mul_of_nonneg_right ge pn)
  have h := cut M ll V hv ((le_div_iff₀ hg).mpr (by
    linarith only [ml,mul_le_mul_of_nonneg_right vmax hg.le])) (by linarith only [bad,bh])
  linarith only [many,h,c,large,mul_le_mul_of_nonneg_right gd pn,
    mul_le_mul_of_nonneg_left mn hg.le,show (0:ℝ) ≤ L by positivity,mul_nonneg hg.le pn]

end
end PrimeStream.Parity

/-! Uniformity in the output index and in a finite prime panel. -/

namespace PrimeStream.Parity
open Finset Filter Sieve Clean OMA.S_oeis_a256224
noncomputable section
open scoped Classical

abbrev Index := ℕ × ℕ

/-- A predicate may depend on the final prefix size as well as the position. -/
def thin (P : ℕ → ℕ → Prop) :=
  LeN (fun N => (freq (P N) N:ℝ)) (fun _ => 0)

theorem thin.weaken {P Q : ℕ → ℕ → Prop} (h : thin P)
    (imp : ∀ᶠ N in atTop, ∀ i < N, Q N i → P N i) : thin Q := by
  intro ε hp
  filter_upwards [h ε hp,imp] with N a b
  have t : freq (Q N) N ≤ freq (P N) N := by
    apply card_le_card
    intro i hi
    obtain ⟨r,ok⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨r,b i (mem_range.mp r) ok⟩
  exact le_trans (by exact_mod_cast t) a

theorem thin.union {P Q : ℕ → ℕ → Prop} (h : thin P) (k : thin Q) :
    thin (fun N i => P N i ∨ Q N i) := by
  have s := LeN.add h k
  intro ε hp
  filter_upwards [s ε hp] with N b
  have c : (freq (fun i => P N i ∨ Q N i) N:ℝ) ≤ (freq (P N) N:ℝ) + freq (Q N) N :=
    by exact_mod_cast freq_union_le (P N) (Q N) N
  linarith only [c,b]

lemma freq_into (P : ℕ → Prop) {N : ℕ} {s : Finset ℕ}
    (sub : ∀ i < N, P i → i ∈ s) : freq P N ≤ s.card := by
  apply card_le_card
  exact fun i h => sub i (mem_range.mp (mem_filter.mp h).1) (mem_filter.mp h).2

lemma freq_none (P : ℕ → Prop) (N : ℕ) (no : ∀ i, ¬ P i) : freq P N = 0 := by
  have b := freq_into P (N:=N) (s:=∅) fun i _ h => (no i h).elim
  simpa using b

lemma thin_empty : thin (fun _ _ => False) := by
  unfold thin
  simp only [freq_none (fun _ => False) _ (fun _ => not_false),Nat.cast_zero]
  exact LeN.refl _

/-- For each fixed error tolerance the exceptional indices have density zero. -/
def typical : Filter Index where
  sets := {T | thin (fun N i => (N,i) ∉ T)}
  univ_sets := thin_empty.weaken (Eventually.of_forall fun _ _ _ h => h trivial)
  sets_of_superset {s t} h st :=
    thin.weaken h (Eventually.of_forall fun _ _ _ ht hs => ht (st hs))
  inter_sets {s t} h k :=
    (thin.union h k).weaken (Eventually.of_forall fun N i _ hi => by
      exact not_and_or.mp hi)

lemma typical_bound : ∀ᶠ w : Index in typical, w.2 < w.1 :=
  thin_empty.weaken (Eventually.of_forall fun _ _ hi h => h hi)

lemma final_size : Tendsto (fun w : Index => w.1) typical atTop := by
  refine tendsto_atTop.2 (fun n => ?_)
  exact thin_empty.weaken ((eventually_ge_atTop n).mono fun _ h _ _ hn => hn h)

lemma position : Tendsto (fun w : Index => w.2) typical atTop := by
  refine tendsto_atTop.2 (fun n => ?_)
  change thin (fun N i => ¬ n ≤ i)
  have m : ∀ N : ℕ, freq (fun i => ¬ n ≤ i) N ≤ n := by
    intro N
    apply le_trans _ (card_range n).le
    exact freq_into _ fun i _ h => mem_range.mpr (lt_of_not_ge h)
  exact LeN.trans (LeN.of_le (Eventually.of_forall fun N =>
    show (freq (fun i => ¬ n ≤ i) N:ℝ) ≤ n by exact_mod_cast m N)) (LeN.const_zero n)

lemma common {ι : Type} {P : ι → Index → Prop} {s : Finset ι}
    (h : ∀ k ∈ s, ∀ᶠ w in typical, P k w) :
    ∀ᶠ w in typical, ∀ k ∈ s, P k w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    filter_upwards [h i (mem_insert_self _ _),ih fun k hk => h k (mem_insert_of_mem hk)] with w a b
    simpa using And.intro a b

lemma point_grid {j : ℕ} {β : Finset ℕ} (hj : 0 < j) (hs : β ⊆ panel j)
    {ε : ℝ} (ep : 0 < ε) (V : ℕ → ℝ) :
    ∀ᶠ w : Index in typical, 0 ≤ V w.1 → V w.1 ≤ 2*w.1 →
      w.2 ∉ behind j β w.1 (V w.1) ε := by
  intro δ dp
  filter_upwards [sparse_behind hj hs ep dp] with N h
  let S := behind j β N (V N) ε
  let P := fun i => ¬ (0 ≤ V N → V N ≤ 2*N → i ∉ S)
  change (freq P N:ℝ) ≤ 0 + δ*N
  rw [zero_add]
  by_cases valid : 0 ≤ V N ∧ V N ≤ 2*N
  · have tiny : freq P N ≤ S.card := by
      exact freq_into P fun _ _ h => by_contra fun no => h (fun _ _ => no)
    exact le_trans (by exact_mod_cast tiny) (h _ valid.1 valid.2)
  have none : freq P N = 0 := by
    exact freq_none P N fun _ h => h (fun a b => (valid ⟨a,b⟩).elim)
  rw [none,Nat.cast_zero]
  positivity

def height (N i : ℕ) : ℝ := min (v i:ℝ) (2*N)

lemma ceiling_bin {z ε : ℝ} {K N : ℕ} (he : 0 < ε) (pn : 0 < N)
    (hk : 2/ε < K) (pos : 0 < z) (bound : z ≤ 2*N) :
    ∃ k ∈ range K, (k:ℝ)*ε*N < z ∧ z ≤ (k:ℝ)*ε*N+ε*N := by
  have n : 0 < (N:ℝ) := by exact_mod_cast pn
  have lt : z / (ε*N) < K := by
    rw [div_lt_iff₀ (by positivity),←mul_assoc]
    exact bound.trans_lt (mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp hk) n)
  let c := ⌈z / (ε*N)⌉₊
  have up : c ≤ K := Nat.ceil_le.mpr lt.le
  have cp : 0 < c := Nat.ceil_pos.mpr (by positivity)
  refine ⟨c-1,mem_range.mpr (by omega),?_,?_⟩
  · have h : (c-1:ℕ) < ⌈z / (ε*N)⌉₊ := by change c-1 < c; omega
    rw [mul_assoc]
    exact (lt_div_iff₀ (by positivity)).mp (Nat.lt_ceil.mp h)
  have le : z ≤ (c:ℝ)*(ε*N) :=
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  rw [Nat.cast_sub cp,Nat.cast_one]
  linarith only [le]

/-- Any fixed requested mask compares to the true output at almost every
position where both the panel test and the good-step condition hold. -/
theorem local_height {j : ℕ} {β : Finset ℕ} (hj : 0 < j) (hs : β ⊆ panel j)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ w : Index in typical, good j w.2 → fit (panel j) β (X w.2) (Y w.2) →
      (1-tax j)*mass (panel j) β*height w.1 w.2 ≤
        count (panel j) β w.2 + ε*w.1 := by
  let δ := ε/2
  have dp : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hk⟩ := exists_nat_gt (2/δ)
  have allbins := common (s:=range K) (fun k _ =>
    point_grid hj hs dp (fun N => (k:ℝ)*δ*N))
  filter_upwards [allbins,typical_bound] with w bins wi
  obtain ⟨N,i⟩ := w
  dsimp only at *
  intro good_i ft
  have pn : 0 < N := by omega
  have vz : 0 < (v i:ℝ) := by exact_mod_cast positive _
  have hz : 0 < height N i := lt_min vz (by positivity)
  have up : height N i ≤ 2*N := min_le_right _ _
  obtain ⟨k,hk,lo,hi⟩ := ceiling_bin dp pn hk hz up
  have bin := bins k hk (by positivity) (lo.le.trans up)
  have ins : i ∈ above j β N ((k:ℝ)*δ*N) :=
    mem_filter.mpr ⟨mem_range.mpr wi,good_i,ft,lo.trans_le (min_le_left _ _)⟩
  have gap : (1-tax j)*mass (panel j) β*((k:ℝ)*δ*N) ≤
      count (panel j) β i + δ*N :=
    le_of_not_gt fun g => bin (mem_filter.mpr ⟨ins,g⟩)
  have small : (1-tax j)*mass (panel j) β ≤ 1 :=
    (mul_le_of_le_one_left (mass_pos (panel_prime j) β).le (sub_le_self _ (tax_pos hj).le)).trans
      (mass_le (panel_prime j) β)
  have mul := mul_le_mul_of_nonneg_right small (sub_nonneg.mpr lo.le)
  have eq : ε*(N:ℝ) = 2*(δ*N) := by unfold δ; ring
  linarith only [gap,mul,eq,hi]

end
end PrimeStream.Parity

/-! Reassemble the compatible atoms into an arbitrary cylinder:
one exact mask on a smaller set of primes, with every remaining prime free. -/

namespace PrimeStream.Parity
open Finset Filter Sieve Clean OMA.S_oeis_a256224
noncomputable section
open scoped Classical

def Below (f g : Index → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ w in typical, f w ≤ g w + ε*w.1

namespace Below
variable {f g v₁ u : Index → ℝ}

lemma of_le (h : ∀ᶠ w in typical, f w ≤ g w) : Below f g := by
  intro ε ep
  filter_upwards [h] with w a
  exact a.trans (le_add_of_nonneg_right (by positivity))

lemma from_prefix {r s : ℕ → ℝ} (h : LeN r s) :
    Below (fun w => r w.2) (fun w => s w.2) := by
  intro ε ep
  filter_upwards [position.eventually (h ε ep), typical_bound] with w a b
  exact a.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by exact_mod_cast b.le) ep.le))

lemma trans (h : Below f g) (k : Below g u) : Below f u := by
  intro ε ep
  filter_upwards [h (ε/2) (by positivity),k (ε/2) (by positivity)] with w a b
  linarith only [a,b]

lemma add (h : Below f g) (k : Below u v₁) :
    Below (fun w => f w + u w) (fun w => g w + v₁ w) := by
  intro ε ep
  filter_upwards [h (ε/2) (by positivity),k (ε/2) (by positivity)] with w a b
  linarith only [a,b]

lemma scale {c : ℝ} (h : Below f g) (pos : 0 ≤ c) :
    Below (fun w => c*f w) (fun w => c*g w) := by
  obtain rfl|hp := pos.eq_or_lt
  · simpa only [zero_mul] using
      (of_le (f:=fun _ => 0) (g:=fun _ => 0) (Eventually.of_forall fun _ => le_rfl))
  intro ε ep
  filter_upwards [h (ε/c) (by positivity)] with w a
  have b := mul_le_mul_of_nonneg_left a hp.le
  rwa [mul_add,←mul_assoc c (ε/c),mul_div_cancel₀ _ hp.ne'] at b

lemma sum {ι : Type} {s : Finset ι} {a b : ι → Index → ℝ}
    (h : ∀ k ∈ s, Below (a k) (b k)) :
    Below (fun w => ∑ k ∈ s, a k w) (fun w => ∑ k ∈ s, b k w) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply of_le
    simp
  | @insert k s ks ih =>
    simpa only [sum_insert ks] using
      (h k (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))
end Below

lemma mass_partition (U : Finset ℕ) : ∑ A ∈ U.powerset, mass U A = 1 := by
  have e := Finset.prod_add (fun p : ℕ => 1/(p:ℝ)) (fun p : ℕ => 1-1/(p:ℝ)) U
  have one : (∏ i ∈ U, (1/(i:ℝ)+(1-1/(i:ℝ)))) = 1 :=
    prod_eq_one (fun _ _ => by ring)
  rw [←one,e]
  apply sum_congr rfl
  intro A hA
  have h := mem_powerset.mp hA
  unfold mass
  rw [←prod_sdiff h, mul_comm]
  congr 1
  · apply prod_congr rfl
    intro i hi
    rw [if_pos hi]
  apply prod_congr rfl
  intro i hi
  rw [if_neg (Finset.mem_sdiff.mp hi).2]

lemma mass_extend {α F G A : Finset ℕ} (sub : F ⊆ G) (ha : α ⊆ F)
    (out : A ⊆ G \ F) : mass G (α ∪ A) = mass F α * mass (G \ F) A := by
  unfold mass
  rw [←prod_sdiff sub,mul_comm]
  congr 1
  · apply prod_congr rfl
    intro p hp
    have no : p ∉ A := fun h => (Finset.mem_sdiff.mp (out h)).2 hp
    simp [no]
  apply prod_congr rfl
  intro p hp
  have no : p ∉ α := fun h => (Finset.mem_sdiff.mp hp).2 (ha h)
  simp [no]

lemma count_extend {α F G : Finset ℕ} (sub : F ⊆ G) (ha : α ⊆ F)
    (i : ℕ) :
    (∑ A ∈ (G \ F).powerset, (count G (α ∪ A) i:ℝ)) ≤ count F α i := by
  have inj : Set.InjOn (fun A => α ∪ A) (↑(G \ F).powerset : Set (Finset ℕ)) := by
    have inv : ∀ A ∈ (G \ F).powerset, (α ∪ A) \ F = A := by
      intro A hA
      ext p
      rw [Finset.mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_left (fun hp => h.2 (ha hp)),
        fun hp => ⟨Or.inr hp,(Finset.mem_sdiff.mp ((mem_powerset.mp hA) hp)).2⟩⟩
    intro A hA B hB eq
    exact (inv A hA).symm.trans ((congrArg (fun s => s \ F) eq).trans (inv B hB))
  have h : (∑ A ∈ (G \ F).powerset, count G (α ∪ A) i) ≤ count F α i := by
    rw [←sum_image (f:=fun B => count G B i) inj]
    unfold count
    rw [sum_card_fiberwise_eq_card_filter]
    apply card_le_card
    intro k hk
    obtain ⟨r,b⟩ := mem_filter.mp hk
    obtain ⟨A,hA,e⟩ := mem_image.mp b
    change α ∪ A = mask G (v k) at e
    apply mem_filter.mpr
    refine ⟨r,?_⟩
    ext p
    rw [mask,mem_filter]
    have eq := show p ∈ α ∨ p ∈ A ↔ p ∈ G ∧ p ∣ v k by
      rw [←mem_union,e,mask,mem_filter]
    exact ⟨fun t => (eq.mpr ⟨sub t.1,t.2⟩).resolve_right fun l =>
      (Finset.mem_sdiff.mp ((mem_powerset.mp hA) l)).2 t.1,
      fun t => ⟨ha t,(eq.mp (Or.inl t)).2⟩⟩
  exact_mod_cast h

def asked (j : ℕ) (P : ℕ → Prop) (w : Index) : ℝ :=
  if good j w.2 ∧ P w.2 then (1-tax j)*height w.1 w.2 else 0

theorem compatible {j : ℕ} {β : Finset ℕ} {P : ℕ → Prop}
    (hj : 0 < j) (sub : β ⊆ panel j)
    (fits : ∀ i, good j i → P i → fit (panel j) β (X i) (Y i)) :
    Below (fun w => mass (panel j) β * asked j P w)
      (fun w => count (panel j) β w.2) := by
  intro ε ep
  filter_upwards [local_height hj sub ep] with w h
  unfold asked
  split
  next g =>
    rw [←mul_assoc,mul_comm (mass _ _)]
    exact h g.1 (fits _ g.1 g.2)
  next =>
    rw [mul_zero]
    positivity

/-- Compare a mask with the scheduled outputs, allowing other primes
of the panel to be unrestricted. The small error is uniform in the index. -/
theorem cylinder {j : ℕ} {F α : Finset ℕ} {P : ℕ → Prop}
    (hj : 0 < j) (sub : F ⊆ panel j) (ha : α ⊆ F)
    (fits : ∀ i, good j i → P i → ∀ B ⊆ panel j \ F,
      fit (panel j) (α ∪ B) (X i) (Y i)) :
    Below (fun w => mass F α * asked j P w) (fun w => count F α w.2) := by
  let U := panel j \ F
  have h := Below.sum (s:=U.powerset)
    (a:=fun B w => mass (panel j) (α ∪ B) * asked j P w)
    (b:=fun B w => (count (panel j) (α ∪ B) w.2:ℝ)) (by
      intro B hb
      have ub : B ⊆ U := mem_powerset.mp hb
      exact compatible hj (union_subset (ha.trans sub) (ub.trans sdiff_subset))
        (fun i g p => fits i g p B ub))
  have eq : (∑ B ∈ U.powerset, mass (panel j) (α ∪ B)) = mass F α := by
    calc
      _ = ∑ B ∈ U.powerset, mass F α * mass U B :=
        sum_congr rfl (fun B hb => mass_extend sub ha (mem_powerset.mp hb))
      _ = mass F α := by rw [←mul_sum,mass_partition,mul_one]
  intro ε ep
  filter_upwards [h ε ep] with w hw
  rw [←sum_mul,eq] at hw
  exact hw.trans (add_le_add (count_extend sub ha w.2) le_rfl)

end
end PrimeStream.Parity

/-! The increase in normalized prefix occupancy when a new prime is excluded.
The count is conditioned on an arbitrary one of the two parity classes. -/

namespace PrimeStream.Parity
open Finset Filter Sieve Clean OMA.S_oeis_a256224
noncomputable section
open scoped Classical

def side (b : Bool) (x : ℕ) : Prop := if b then 2 ∣ x else ¬ 2 ∣ x
def num (P : ℕ → Prop) (n : ℕ) : ℝ := freq (fun i => P (v i)) n
def lack (P : ℕ → Prop) (s n : ℕ) : ℝ :=
  num P n - (s:ℝ) * num (fun x => P x ∧ s ∣ x) n
def kept (b : Bool) (F : Finset ℕ) (x : ℕ) : Prop := side b x ∧ mask F x = ∅
def earlier (s : ℕ) : Finset ℕ := s.primesBelow.erase 2
def price (s : ℕ) : ℝ := 1 / (((s:ℝ)-1)*density (earlier s))
def charge (b : Bool) (s i : ℕ) : ℝ := max 0 (lack (side b) s i)
def onlyOdd (F : Finset ℕ) := primes F ∧ 2 ∉ F

lemma split_num (P Q : ℕ → Prop) (i : ℕ) :
    num (fun x => P x ∧ Q x) i + num (fun x => P x ∧ ¬ Q x) i = num P i :=
  freq_split (fun k => P (v k)) (fun k => Q (v k)) i

lemma mono_num {P Q : ℕ → Prop} (h : ∀ x, P x → Q x) (i : ℕ) :
    num P i ≤ num Q i :=
  Nat.cast_le.mpr (freq_mono (fun k => h (v k)) i)

lemma num_nonneg (P : ℕ → Prop) (i : ℕ) : 0 ≤ num P i := by unfold num; positivity
lemma num_le (P : ℕ → Prop) (i : ℕ) : num P i ≤ i := freq_le _ i

lemma mask_parity {F : Finset ℕ} (hf : 2 ∈ F) (b : Bool) : Marked F (side b) := by
  intro x y eq
  have h := marked_dvd hf x y eq
  cases b <;> simp [side,h]

lemma earlier_spec {p s : ℕ} : p ∈ earlier s ↔ p ≠ 2 ∧ p < s ∧ p.Prime := by
  rw [earlier,mem_erase,Nat.mem_primesBelow]

lemma earlier_odd (s : ℕ) : onlyOdd (earlier s) :=
  ⟨fun _ h => (earlier_spec.mp h).2.2, notMem_erase _ _⟩

lemma price_pos {s : ℕ} (hs : s.Prime) : 0 < price s := by
  have p : (1:ℝ) < s := by exact_mod_cast hs.one_lt
  exact div_pos one_pos (mul_pos (sub_pos.mpr p) (density_pos (earlier_odd s).1))

lemma density_anti {F G : Finset ℕ} (hp : primes G) (h : F ⊆ G) :
    density G ≤ density F := by
  have hF : primes F := fun _ z => hp _ (h z)
  have hG : primes (G \ F) := fun _ z => hp _ (Finset.mem_sdiff.mp z).1
  change (∏ p ∈ G, (1-1/(p:ℝ))) ≤ _
  rw [←prod_sdiff h]
  exact mul_le_of_le_one_left (density_pos hF).le (density_le hG)

lemma lack_ge {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) (b : Bool) :
    LeN (fun _ => 0) (lack (side b) p) := by
  have h := deletion hp (F:={2}) (by simpa [primes] using Nat.prime_two)
    (by simpa using hne) (mask_parity (mem_singleton_self _) b)
  intro ε ep
  filter_upwards [h ε ep] with N s
  unfold lack num
  linarith only [s]

lemma charge_le {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) (b : Bool) :
    LeN (charge b p) (lack (side b) p) := by
  intro ε ep
  filter_upwards [lack_ge hp hne b ε ep] with N t
  exact max_le t (le_add_of_nonneg_right (by positivity))

lemma split_lack (P Q : ℕ → Prop) (s i : ℕ) :
    lack (fun x => P x ∧ Q x) s i + lack (fun x => P x ∧ ¬ Q x) s i = lack P s i := by
  have b := split_num (fun x => P x ∧ s ∣ x) Q i
  have h1 : (fun x => (P x ∧ s ∣ x) ∧ Q x) = (fun x => (P x ∧ Q x) ∧ s ∣ x) := by
    funext x; apply propext; tauto
  have h2 : (fun x => (P x ∧ s ∣ x) ∧ ¬ Q x) = (fun x => (P x ∧ ¬ Q x) ∧ s ∣ x) := by
    funext x; apply propext; tauto
  rw [h1,h2] at b
  unfold lack
  linarith only [split_num P Q i,congrArg (fun r : ℝ => s*r) b]

lemma restricted_lack {p : ℕ} {F : Finset ℕ} (hp : p.Prime) (hne : p ≠ 2)
    (ps : primes F) (hs : p ∉ F) (b : Bool) :
    LeN (lack (kept b F) p) (charge b p) := by
  let P := fun x => side b x ∧ ¬ mask F x = ∅
  have mark : Marked (insert 2 F) P := by
    intro x y eq
    unfold P
    rw [mask_parity (mem_insert_self 2 F) b x y eq,mask_mono (subset_insert 2 F) eq]
  have pp : primes (insert 2 F) := by
    intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact Nat.prime_two
    exact ps _ hq
  have h := deletion hp pp (by simp [hne,hs]) mark
  intro ε ep
  filter_upwards [h ε ep] with N t
  have r : 0 ≤ lack P p N + ε*N := by unfold lack num; linarith only [t]
  have u : lack (kept b F) p N + lack P p N = lack (side b) p N :=
    split_lack (side b) (fun x => mask F x = ∅) p N
  exact le_trans (by linarith only [r,u] : lack (kept b F) p N ≤ lack (side b) p N + ε*N)
    (add_le_add (le_max_right _ _) le_rfl)


end
end PrimeStream.Parity

/-! A finite, ordered sequence of exclusions can be priced at the
unconditional deficits for the respective single primes. -/

namespace PrimeStream.Parity
open Finset Filter Sieve Clean OMA.S_oeis_a256224
noncomputable section
open scoped Classical

def level (b : Bool) (F : Finset ℕ) (i : ℕ) : ℝ :=
  num (kept b F) i / density F

lemma level_step {p : ℕ} {F : Finset ℕ} (hp : p.Prime) (ps : primes F)
    (out : p ∉ F) (b : Bool) (i : ℕ) :
    level b (insert p F) i =
      level b F i + 1 / (((p:ℝ)-1)*density F) * lack (kept b F) p i := by
  have pn : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have pp : 0 < (p:ℝ) := by linarith only [pn]
  have pn' := sub_pos.mpr pn
  have pd := density_pos ps
  have eq : kept b (insert p F) = (fun x => kept b F x ∧ ¬ p ∣ x) := by
    funext x
    simp [kept,mask_insert out,and_assoc]
  have D : density (insert p F) = (1-1/(p:ℝ))*density F := by
    unfold density
    rw [prod_insert out]
  have add := split_num (kept b F) (p ∣ ·) i
  unfold level lack
  rw [eq,D,show 1-1/(p:ℝ) = ((p:ℝ)-1)/p by field_simp]
  rw [show num (fun x => kept b F x ∧ ¬p ∣ x) i =
      num (kept b F) i - num (fun x => kept b F x ∧ p ∣ x) i by linarith only [add]]
  field_simp
  ring

lemma price_step {p : ℕ} {F : Finset ℕ} (hp : p.Prime) (hne : p ≠ 2)
    (sub : F ⊆ earlier p) (b : Bool) :
    LeN (level b (insert p F)) (fun i => level b F i + price p * charge b p i) := by
  have ps : primes F := fun s hs => (earlier_spec.mp (sub hs)).2.2
  have out : p ∉ F := fun h => (lt_irrefl p) (earlier_spec.mp (sub h)).2.1
  have pn : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have dp := density_pos ps
  have pn' := sub_pos.mpr pn
  have denom := mul_pos pn' dp
  have small : 1 / (((p:ℝ)-1)*density F) ≤ price p :=
    one_div_le_one_div_of_le (mul_pos pn' (density_pos (earlier_odd p).1))
      (mul_le_mul_of_nonneg_left (density_anti (earlier_odd p).1 sub) pn'.le)
  have h := (restricted_lack hp hne ps out b).mul (one_div_pos.mpr denom).le
  intro ε ep
  filter_upwards [h ε ep] with i hi
  rw [level_step hp ps out]
  have c := mul_le_mul_of_nonneg_right small (show 0 ≤ charge b p i from le_max_left _ _)
  linarith only [hi,c]

lemma price_total {F : Finset ℕ} (odd : onlyOdd F) (b : Bool) :
    LeN (level b F)
      (fun i => num (side b) i + ∑ s ∈ F, price s * charge b s i) := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl|hf
    · have eq : kept b ∅ = side b := by funext x; simp [kept,mask]
      unfold level
      simp only [eq,density,prod_empty,div_one,sum_empty,add_zero]
      exact LeN.refl _
    let p := F.max' hf
    have pf : p ∈ F := max'_mem _ _
    have hp := odd.1 p pf
    have hne : p ≠ 2 := by rintro e; exact odd.2 (e ▸ pf)
    let G := F.erase p
    have s : G ⊆ earlier p := by
      intro q hq
      obtain ⟨ne,f⟩ := mem_erase.mp hq
      have nt : q ≠ 2 := by rintro e; exact odd.2 (e ▸ f)
      exact earlier_spec.mpr ⟨nt,lt_of_le_of_ne (le_max' F q f) ne,odd.1 _ f⟩
    have go : onlyOdd G :=
      ⟨fun _ h => odd.1 _ (mem_erase.mp h).2,fun h => odd.2 (mem_erase.mp h).2⟩
    have small := ih G (erase_ssubset pf) go
    have h := (price_step hp hne s b).trans (small.add (LeN.refl (fun i => price p * charge b p i)))
    rw [show insert p G = F from insert_erase pf] at h
    have t (i : ℕ) : (∑ q ∈ F, price q * charge b q i) =
        (∑ q ∈ G, price q * charge b q i) + price p * charge b p i :=
      (sum_erase_add _ _ pf).symm
    simp only [t,←add_assoc]
    exact h

def paritySet (b : Bool) : Finset ℕ := if b then {2} else ∅

lemma parity_mass {F : Finset ℕ} (out : 2 ∉ F) (b : Bool) :
    mass (insert 2 F) (paritySet b) = density F/2 := by
  have r : mass F (paritySet b) = density F := by
    apply prod_congr rfl
    intro p hp
    have ne : p ≠ 2 := by rintro e; exact out (e ▸ hp)
    cases b <;> simp [paritySet,ne]
  unfold mass
  rw [prod_insert out]
  change _ * mass F (paritySet b) = _
  rw [r]
  cases b <;> norm_num [paritySet] <;> ring

lemma parity_count {F : Finset ℕ} (out : 2 ∉ F) (b : Bool) (i : ℕ) :
    (count (insert 2 F) (paritySet b) i:ℝ) = num (kept b F) i := by
  unfold count num freq
  congr 2
  ext k
  simp only [mem_filter,mask_insert out]
  cases b <;> simp [kept,side,paritySet,and_comm]

lemma parity_compare {j : ℕ} {F : Finset ℕ} {P : ℕ → Prop}
    (hj : 0 < j) (sub : insert 2 F ⊆ panel j) (odd : onlyOdd F) (b : Bool)
    (fits : ∀ i, good j i → P i → ∀ B ⊆ panel j \ insert 2 F,
      fit (panel j) (paritySet b ∪ B) (X i) (Y i)) :
    Below (fun w => asked j P w/2)
      (fun w => num (side b) w.2 + ∑ s ∈ F, price s * charge b s w.2) := by
  have ss : paritySet b ⊆ insert 2 F := by cases b <;> simp [paritySet]
  have pd := density_pos odd.1
  have q := (cylinder hj sub ss fits).scale (one_div_pos.mpr pd).le
  apply Below.trans _ (Below.from_prefix (price_total odd b))
  have r (w : Index) :
      1/density F * (mass (insert 2 F) (paritySet b) * asked j P w) =
        asked j P w / 2 := by
    rw [parity_mass odd.2]
    field_simp
  simp only [r,parity_count odd.2,one_div_mul_eq_div] at q
  exact q

end
end PrimeStream.Parity

/-! Rational initial segment for the price bound. -/

namespace PrimeStream.Parity
open Finset Filter Sieve Clean OMA.S_oeis_a256224
noncomputable section
open scoped Classical

def weightCost (s : ℕ) : ℝ :=
  price s * ((9-6*density (earlier s)) / (4*(s:ℝ)*(s+2)))

def partialCost (s : ℕ) : ℝ := ∑ p ∈ earlier s, weightCost p

def exactFees : ℕ → ℚ × ℚ
  | 0 => (1,0)
  | s+1 =>
    let (u,h) := exactFees s
    if 2 < s ∧ s.Prime then
      ((1-1/(s:ℚ))*u,h+(1/(((s:ℚ)-1)*u))*((9-6*u)/(4*(s:ℚ)*(s+2))))
    else (u,h)

lemma earlier_zero : earlier 0 = ∅ := by
  ext p
  simp [earlier_spec]

lemma earlier_step (s : ℕ) :
    earlier (s+1) = if 2 < s ∧ s.Prime then insert s (earlier s) else earlier s := by
  split
  next ok =>
    ext p
    simp only [earlier_spec,mem_insert]
    constructor
    · intro h
      by_cases eq : p = s
      · exact Or.inl eq
      exact Or.inr ⟨h.1,by omega,h.2.2⟩
    rintro (rfl|h)
    · exact ⟨by omega,by omega,ok.2⟩
    exact ⟨h.1,by omega,h.2.2⟩
  next bad =>
    ext p
    simp only [earlier_spec]
    constructor
    · rintro ⟨ne,lt,pr⟩
      have m := pr.two_le
      have no : p ≠ s := by rintro rfl; exact bad ⟨by omega,pr⟩
      exact ⟨ne,by omega,pr⟩
    rintro ⟨ne,lt,pr⟩
    exact ⟨ne,by omega,pr⟩

lemma exactFees_spec (n : ℕ) :
    ((exactFees n).1:ℝ) = density (earlier n) ∧
    ((exactFees n).2:ℝ) = partialCost n := by
  induction n with
  | zero => simp [exactFees,earlier_zero,partialCost,density]
  | succ s ih =>
    rw [exactFees,earlier_step]
    dsimp only
    by_cases test : 2 < s ∧ s.Prime
    · have out : s ∉ earlier s := fun h => (lt_irrefl s) (earlier_spec.mp h).2.1
      simp only [if_pos test]
      push_cast
      rw [ih.1,ih.2]
      constructor
      · unfold density
        rw [prod_insert out]
      unfold partialCost
      rw [earlier_step,if_pos test,sum_insert out,add_comm]
      rfl
    simp only [if_neg test]
    unfold partialCost
    rw [earlier_step,if_neg test]
    exact ih

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
lemma first_prices :
    4/15 < (exactFees 61).1 ∧ (exactFees 61).2 < 52366/1000000 := by
  decide +kernel

lemma fee_start : 16 ≤ ((61:ℕ)-1:ℝ)*density (earlier 61) ∧
    partialCost 61 + 9/(64*(61:ℝ)) < 11/200 := by
  have d : (4:ℝ)/15 < ((exactFees 61).1:ℝ) := by
    have t := (Rat.cast_lt (K:=ℝ)).mpr first_prices.1
    push_cast at t
    exact t
  have c : ((exactFees 61).2:ℝ) < 52366/1000000 := by
    have t := (Rat.cast_lt (K:=ℝ)).mpr first_prices.2
    push_cast at t
    exact t
  rw [(exactFees_spec 61).1] at d
  rw [(exactFees_spec 61).2] at c
  norm_num
  constructor <;> linarith only [d,c]

lemma fee_tail (s : ℕ) (large : 61 ≤ s) :
    16 ≤ ((s:ℝ)-1)*density (earlier s) ∧
    partialCost s + 9/(64*(s:ℝ)) < 11/200 := by
  induction s,large using Nat.le_induction with
  | base => exact fee_start
  | succ s h ih =>
    have ps : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
    have d := density_pos (earlier_odd s).1
    have fall : 9/(64*(s:ℝ)*(s+1)) + 9/(64*((s:ℝ)+1)) = 9/(64*(s:ℝ)) := by
      field_simp
      ring
    have cp : 0 ≤ 9/(64*(s:ℝ)*(s+1)) := by positivity
    have r : partialCost s + 9/(64*(s:ℝ)*(s+1)) + 9/(64*((s:ℝ)+1)) < 11/200 := by
      rw [add_assoc,fall]
      exact ih.2
    rw [Nat.cast_succ]
    unfold partialCost at r ⊢
    rw [earlier_step]
    split
    next test =>
      have out : s ∉ earlier s := fun h => (lt_irrefl s) (earlier_spec.mp h).2.1
      have dt : density (insert s (earlier s)) = (1-1/(s:ℝ))*density (earlier s) := by
        unfold density
        rw [prod_insert out]
      have f : ((s:ℝ)+1-1)*((1-1/(s:ℝ))*density (earlier s)) =
          ((s:ℝ)-1)*density (earlier s) := by field_simp; ring
      rw [dt,f,sum_insert out]
      refine ⟨ih.1,?_⟩
      have a : price s ≤ 1/16 := one_div_le_one_div_of_le (by norm_num) ih.1
      have b : (9-6*density (earlier s))/(4*(s:ℝ)*(s+2)) ≤ 9/(4*(s:ℝ)*(s+1)) := by
        exact (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)).trans
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr; norm_num))
      have c : weightCost s ≤ 9/(64*(s:ℝ)*(s+1)) := by
        have e := mul_le_mul b a (price_pos test.2).le (by positivity)
        unfold weightCost
        rw [mul_comm]
        exact e.trans_eq (by field_simp; ring)
      linarith only [c,r]
    next =>
      constructor
      · linarith only [ih.1,d]
      linarith only [r,cp]

theorem all_fees {F : Finset ℕ} (odd : onlyOdd F) :
    (∑ p ∈ F, weightCost p) < 11/200 := by
  let n := 61 + F.sup id
  have h : F ⊆ earlier n := by
    intro p hp
    refine earlier_spec.mpr ⟨fun eq => odd.2 (eq ▸ hp),?_,odd.1 _ hp⟩
    have le : p ≤ F.sup id := le_sup (f:=id) hp
    unfold n
    omega
  have m : (∑ p ∈ F, weightCost p) ≤ partialCost n := by
    apply sum_le_sum_of_subset_of_nonneg h
    intro p he _
    have d := density_le (earlier_odd p).1
    exact mul_nonneg (price_pos ((earlier_odd n).1 _ he)).le
      (div_nonneg (by linarith only [d]) (by positivity))
  have b := (fee_tail n (Nat.le_add_right _ _)).2
  linarith only [m,b,show 0 ≤ 9/(64*(n:ℝ)) by positivity]

end
end PrimeStream.Parity

/-! Summing sublinear errors. All estimates are on finite prefixes,
without a choice of subsequence or a limiting prime-mask law. -/

namespace PrimeStream.Parity
open Finset Filter Sieve Clean OMA.S_oeis_a256224
noncomputable section
open scoped Classical

def LeQ (f g : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, f N ≤ g N + ε*(N:ℝ)^2

def area (f : ℕ → ℝ) (N : ℕ) := ∑ i ∈ range N, f i

lemma area_le {r s : ℕ → ℝ} {N : ℕ} (h : ∀ i < N, r i ≤ s i) : area r N ≤ area s N :=
  sum_le_sum fun i hi => h i (mem_range.mp hi)

lemma area_add (r s : ℕ → ℝ) (N : ℕ) :
    area (fun i => r i + s i) N = area r N + area s N := sum_add_distrib
lemma area_sub (r s : ℕ → ℝ) (N : ℕ) :
    area (fun i => r i - s i) N = area r N - area s N := sum_sub_distrib _ _
lemma area_mul (a : ℝ) (r : ℕ → ℝ) (N : ℕ) :
    area (fun i => a*r i) N = a*area r N := (mul_sum _ _ _).symm
lemma area_const (a : ℝ) (N : ℕ) : area (fun _ => a) N = N*a := by
  simp only [area,sum_const,card_range,nsmul_eq_mul]

lemma uniform {r s : ℕ → ℝ} (h : LeN r s) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ i ≤ N, r i ≤ s i + ε*N := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 (h ε ep)
  let C := area (fun i => |r i-s i|) K
  filter_upwards [LeN.const_zero C ε ep] with N hN
  intro i hi
  rcases le_or_gt K i with k|k
  · exact (hK i k).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) ep.le))
  have b : |r i-s i| ≤ C :=
    single_le_sum (f:=fun k => |r k-s k|) (fun _ _ => abs_nonneg _) (mem_range.mpr k)
  linarith only [le_abs_self (r i-s i),b,hN]

namespace LeQ
variable {f g r s : ℕ → ℝ}

lemma of_le (h : ∀ᶠ N in atTop, f N ≤ g N) : LeQ f g := by
  intro ε e
  filter_upwards [h] with N hi
  exact hi.trans (le_add_of_nonneg_right (by positivity))

lemma refl (f : ℕ → ℝ) : LeQ f f := of_le (Eventually.of_forall fun _ => le_rfl)

lemma trans (h : LeQ f g) (k : LeQ g r) : LeQ f r := by
  intro ε e
  filter_upwards [h (ε/2) (by positivity),k (ε/2) (by positivity)] with N a b
  linarith only [a,b]

lemma add (h : LeQ f g) (k : LeQ r s) :
    LeQ (fun N => f N + r N) (fun N => g N + s N) := by
  intro ε e
  filter_upwards [h (ε/2) (by positivity),k (ε/2) (by positivity)] with N a b
  linarith only [a,b]

lemma scale {c : ℝ} (h : LeQ f g) (pos : 0 ≤ c) :
    LeQ (fun N => c*f N) (fun N => c*g N) := by
  obtain rfl|cp := pos.eq_or_lt
  · simpa only [zero_mul] using refl (fun _ => 0)
  intro ε ep
  filter_upwards [h (ε/c) (by positivity)] with N a
  have q := mul_le_mul_of_nonneg_left a cp.le
  rwa [mul_add,←mul_assoc c (ε/c),mul_div_cancel₀ _ cp.ne'] at q

lemma sum {ι : Type} {S : Finset ι} {a b : ι → ℕ → ℝ}
    (h : ∀ k ∈ S, LeQ (a k) (b k)) :
    LeQ (fun N => ∑ k ∈ S, a k N) (fun N => ∑ k ∈ S, b k N) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using refl (fun _ => 0)
  | @insert k S ks ih =>
    simpa only [sum_insert ks] using
      (h k (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma linear {C : ℝ} (h : ∀ N : ℕ, f N ≤ g N + C*N) : LeQ f g := by
  intro ε ep
  filter_upwards [LeN.const_zero C ε ep] with N hN
  linarith only [h N,mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg (α:=ℝ) N)]

lemma lift (h : LeN f g) : LeQ (area f) (area g) := by
  intro ε ep
  filter_upwards [uniform h ep] with N hn
  have b := area_le (r:=f) (s:=fun i => g i + ε*N) (N:=N) (fun i hi => hn i hi.le)
  rw [area_add,area_const] at b
  linarith only [b]

lemma prod_le (h : LeN f g) (a : ∀ N, 0 ≤ r N) (b : ∀ N, r N ≤ N) :
    LeQ (fun N => f N * r N) (fun N => g N * r N) := by
  intro ε ep
  filter_upwards [h ε ep] with N m
  linarith only [mul_le_mul_of_nonneg_right m (a N),
    mul_le_mul_of_nonneg_left (b N) (show 0 ≤ ε*N by positivity)]
end LeQ

lemma integrate {f g : Index → ℝ} (h : Below f g)
    (cap : ∀ N : ℕ, ∀ i < N, f (N,i) ≤ g (N,i) + N) :
    LeQ (fun N => area (fun i => f (N,i)) N) (fun N => area (fun i => g (N,i)) N) := by
  intro ε ep
  let δ := ε/2
  have dp : 0 < δ := by unfold δ; positivity
  let bad := fun N i : ℕ => ¬ f (N,i) ≤ g (N,i) + δ*N
  have few : thin bad := h δ dp
  filter_upwards [few δ dp] with N t
  let loss := fun i => if bad N i then (N:ℝ) else 0
  have eq : area loss N = (freq (bad N) N:ℝ)*N := by
    unfold area loss freq
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    congr 3
    ext i
    simp only [mem_filter]
  have m : area (fun i => f (N,i)) N ≤
      area (fun i => g (N,i) + δ*N + loss i) N := by
    apply area_le
    intro i hi
    unfold loss
    split
    next => linarith only [cap N i hi,show (0:ℝ) ≤ δ*N by positivity]
    next a => simpa only [add_zero] using not_not.mp a
  rw [area_add,area_add,eq,area_const] at m
  have t' := mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α:=ℝ) N)
  unfold δ at m t'
  linarith only [m,t']


end
end PrimeStream.Parity

/-! The parity of the candidate differs from that of the immediate predecessor.
At the earlier predecessor it is enough to avoid all but the smallest prime,
with the prime 2 taking priority. -/

namespace PrimeStream.Parity
open Finset Filter Sieve Clean OMA.S_oeis_a256224
noncomputable section
open scoped Classical

def withSmall (s z : ℕ) := s ∣ z ∧ ∃ q ∈ earlier s, q ∣ z
def ban (s i : ℕ) := s ∣ Y i ∨ (2 ∣ X i ∧ s ∣ X i) ∨ withSmall s (X i)
def odds (j : ℕ) := (panel j).erase 2
def avoidAt (j i : ℕ) := (odds j).filter fun s => ban s i
def choice (i : ℕ) : Bool := decide (¬ 2 ∣ Y i)

lemma odds_only (j : ℕ) : onlyOdd (odds j) :=
  ⟨fun _ h => panel_prime j _ (mem_erase.mp h).2,notMem_erase _ _⟩

lemma free_prime {i j : ℕ} {B : Finset ℕ} (sub : B ⊆ panel j \ insert 2 (avoidAt j i))
    {p : ℕ} (hb : p ∈ B) : p.Prime ∧ p ≠ 2 ∧ ¬ ban p i := by
  obtain ⟨g,d⟩ := Finset.mem_sdiff.mp (sub hb)
  have out : p ≠ 2 := fun e => d (mem_insert.mpr (Or.inl e))
  exact ⟨panel_prime j _ g,out,fun h =>
    d (mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨out,g⟩,h⟩))⟩

lemma fit_choice {i j : ℕ} {B : Finset ℕ} (sub : B ⊆ panel j \ insert 2 (avoidAt j i)) :
    fit (panel j) (paritySet (choice i) ∪ B) (X i) (Y i) := by
  have singleton : ∀ p ∈ paritySet (choice i), p = 2 ∧ ¬2 ∣ Y i := by
    simp [paritySet,choice]
    split <;> simp_all
  constructor
  · rw [card_le_one]
    have uniq : ∀ p ∈ mask (panel j) (X i) ∩ (paritySet (choice i) ∪ B),
        ∀ q ∈ mask (panel j) (X i) ∩ (paritySet (choice i) ∪ B), ¬ p < q := by
      intro p hp q hq lt
      obtain ⟨u,_⟩ := mem_inter.mp hp
      obtain ⟨w,z⟩ := mem_inter.mp hq
      obtain ⟨m,dx⟩ := mem_filter.mp u
      have dq := (mem_filter.mp w).2
      have ps := panel_prime j _ m
      have neq : q ≠ 2 := ne_of_gt (ps.two_le.trans_lt lt)
      have qb := (mem_union.mp z).resolve_left (fun t => neq (singleton _ t).1)
      have nb := (free_prime sub qb).2.2
      by_cases two : p = 2
      · subst p
        exact nb (Or.inr (Or.inl ⟨dx,dq⟩))
      exact nb (Or.inr (Or.inr ⟨dq,p,earlier_spec.mpr ⟨two,lt,ps⟩,dx⟩))
    exact fun p hp q hq => le_antisymm (le_of_not_gt (uniq q hq p hp))
      (le_of_not_gt (uniq p hp q hq))
  apply eq_empty_of_forall_notMem
  intro p h
  obtain ⟨m,t⟩ := mem_inter.mp h
  have dy := (mem_filter.mp m).2
  rcases mem_union.mp t with a|b
  · obtain ⟨rfl,no⟩ := singleton _ a
    exact no dy
  exact (free_prime sub b).2.2 (Or.inl dy)

def base (i : ℕ) := if ¬ 2 ∣ v i then num (side (choice i)) i else 0
def cost (s i : ℕ) := if ¬2 ∣ v i ∧ ban s i then charge (choice i) s i else 0
def full (j i : ℕ) := base i + ∑ s ∈ odds j, price s * cost s i
def gain (j : ℕ) (w : Index) := asked j (fun i => ¬ 2 ∣ v i) w / 2

lemma cost_nonneg (s i : ℕ) : 0 ≤ cost s i := by
  unfold cost
  split
  · exact le_max_left _ _
  exact le_rfl

lemma full_nonneg (j i : ℕ) : 0 ≤ full j i := by
  unfold full
  refine add_nonneg ?_ (sum_nonneg (fun s h =>
    mul_nonneg (price_pos ((odds_only j).1 s h)).le (cost_nonneg _ _)))
  unfold base
  split
  · exact num_nonneg _ _
  exact le_rfl

theorem paid_height {j : ℕ} (hj : 0 < j) (two : 2 ∈ panel j) :
    Below (gain j) (fun w => full j w.2) := by
  let take := fun (b : Bool) (F : Finset ℕ) (i : ℕ) =>
    ¬ 2 ∣ v i ∧ choice i = b ∧ avoidAt j i = F
  have one (b : Bool) (F : Finset ℕ) (hf : F ∈ (odds j).powerset) :
      Below (fun w => asked j (take b F) w/2)
        (fun w => num (side b) w.2 + ∑ s ∈ F, price s * charge b s w.2) := by
    have h := mem_powerset.mp hf
    have sub : F ⊆ panel j := h.trans (erase_subset _ _)
    have odd : onlyOdd F := ⟨fun _ t => (odds_only j).1 _ (h t),fun t => (odds_only j).2 (h t)⟩
    refine parity_compare hj (insert_subset two sub) odd _ ?_
    rintro i _ ⟨_,rfl,rfl⟩ B hs
    exact fit_choice hs
  intro ε ep
  have each (b : Bool) := common (s:=(odds j).powerset) (fun F hf => one b F hf ε ep)
  filter_upwards [each true,each false] with w p q
  have all (b : Bool) : ∀ F ∈ (odds j).powerset,
      asked j (take b F) w/2 ≤ (num (side b) w.2 + ∑ s ∈ F, price s * charge b s w.2) + ε*w.1 :=
    by cases b; exact q; exact p
  by_cases odd : ¬ 2 ∣ v w.2
  · have h := all (choice w.2) (avoidAt j w.2) (mem_powerset.mpr (filter_subset _ _))
    have eq : (∑ s ∈ avoidAt j w.2, price s * charge (choice w.2) s w.2) =
        ∑ s ∈ odds j, price s * cost s w.2 := by
      unfold avoidAt cost
      rw [sum_filter]
      apply sum_congr rfl
      intro s _
      simp [odd,mul_ite]
    rw [eq] at h
    unfold full base
    rw [if_pos odd]
    unfold gain asked
    unfold asked at h
    by_cases hg : good j w.2
    · rw [if_pos (And.intro hg odd)]
      rw [if_pos (And.intro hg (show take (choice w.2) (avoidAt j w.2) w.2 from
        ⟨odd,rfl,rfl⟩))] at h
      exact h
    simp only [hg,false_and,if_false] at h ⊢
    exact h
  have eq : gain j w = 0 := by simp [gain,asked,odd]
  rw [eq]
  exact add_nonneg (full_nonneg _ _) (by positivity)


end
end PrimeStream.Parity

/-! Insertion at an even output. A position cannot obstruct two adjacent
even outputs, since consecutive outputs are coprime. -/

namespace PrimeStream.Parity
open Finset Filter Sieve Clean OMA.S_oeis_a256224
noncomputable section
open scoped Classical

theorem not_both (i : ℕ) (p : 2 ∣ v i) : ¬ 2 ∣ v (i+1) := by
  intro q
  have d := Nat.dvd_gcd p q
  rw [(adjacent i).gcd_eq_one] at d
  exact Nat.prime_two.not_dvd_one d

theorem spread {i k : ℕ} (p : 2 ∣ v i) (q : 2 ∣ v k) (lo : i+1 ≥ k)
    (hi : k+1 ≥ i) : i = k := by
  have u : i+1 ≠ k := by rintro rfl; exact not_both i p q
  have t : k+1 ≠ i := by rintro rfl; exact not_both k q p
  omega

def closedAt (s i : ℕ) := 2 ∣ v i ∧ (s ∣ Y i ∨ s ∣ X i)
def freeAt (s i : ℕ) := 2 ∣ v i ∧ ¬ s ∣ v i ∧ ¬ s ∣ Y i ∧ ¬ s ∣ X i

lemma only_once {s : ℕ} (N : ℕ) :
    freq (closedAt s) N ≤ H s N := by
  let key := fun i => if s ∣ Y i then i-1 else i-2
  have h : ∀ i, closedAt s i → s ∣ v (key i) ∧ i ≤ key i + 2 ∧ key i + 1 ≤ i := by
    intro i z
    have pos : i ≠ 0 := by
      rintro rfl
      exact Nat.prime_two.not_dvd_one z.1
    have h : s ∣ v (key i) := by
      unfold key
      split
      next a => exact a
      next a => exact z.2.resolve_left a
    exact ⟨h,by unfold key; split <;> omega,by unfold key; split <;> omega⟩
  unfold H
  apply card_le_card_of_injOn key
  · intro i hi
    obtain ⟨t,c⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.lt_of_succ_le (h i c).2.2).trans (mem_range.mp t)),
      (h i c).1⟩
  intro i hi k hk e
  have a : closedAt s i := (mem_filter.mp hi).2
  have b : closedAt s k := (mem_filter.mp hk).2
  have t := (h i a).2
  have u := (h k b).2
  exact spread a.1 b.1 (by omega) (by omega)

lemma even_free {s j : ℕ} (ps : s.Prime) (hj : usable j)
    (hit : s ∈ panel j) (two : 2 ∈ panel j) :
    LeN (fun N => (freq (freeAt s) N:ℝ))
      (fun N => ((s:ℝ)-1)*freq (fun i => 2 ∣ v i ∧ s ∣ v i) N + 2*tax j*N) := by
  apply insert_at hj ps hit
  · exact fun i h => h.2.1
  · exact fun i h g => fit_insert (panel_prime j) (positive _) (positive _)
      (shift g).2.1 h.2.2.1 (Or.inl h.2.2.2)
  intro i k h eq
  have one : 2 ∈ mask (panel j) (v k) := by
    rw [←eq]
    exact mem_insert_of_mem (mem_filter.mpr ⟨two,h.1⟩)
  have more : s ∈ mask (panel j) (v k) := eq ▸ mem_insert_self _ _
  exact ⟨(mem_filter.mp one).2,(mem_filter.mp more).2⟩

lemma even_partition {s : ℕ} (N : ℕ) :
    (H 2 N:ℝ) ≤ freq (fun i => 2 ∣ v i ∧ s ∣ v i) N + (freq (freeAt s) N:ℝ) + H s N := by
  have test : ∀ i, 2 ∣ v i →
      (2 ∣ v i ∧ s ∣ v i) ∨ freeAt s i ∨ closedAt s i := by
    intro i h
    unfold closedAt freeAt
    tauto
  have t := (freq_mono test N).trans (freq_union_le _ _ _)
  have u := freq_union_le (freeAt s) (closedAt s) N
  have g := only_once (s:=s) N
  rw [freq_hits] at t
  exact_mod_cast (show H 2 N ≤ freq (fun i => 2 ∣ v i ∧ s ∣ v i) N + freq (freeAt s) N +
    H s N by omega)

theorem even_insert {s : ℕ} (ps : s.Prime) (_odd : 2 < s) :
    LeN (fun N => (H 2 N:ℝ) - (s:ℝ)*freq (fun i => 2 ∣ v i ∧ s ∣ v i) N)
      (fun N => (H s N:ℝ)) := by
  intro ε ep
  obtain ⟨j,⟨⟨hj,sj⟩,tj⟩,thin⟩ := (((usable_often.and (prime_event ps)).and
    (prime_event Nat.prime_two)).and (tax_event 2 (ε/2) (by positivity))).exists
  filter_upwards [even_free ps hj sj tj (ε/2) (by positivity)] with N t
  linarith only [t,even_partition (s:=s) N,mul_le_mul_of_nonneg_right thin (Nat.cast_nonneg (α:=ℝ) N)]

lemma even_lack {s : ℕ} (ps : s.Prime) (odd : 2 < s) :
    LeN (lack (side true) s) (fun N => (H s N:ℝ)) := by
  unfold lack num
  simp only [side,if_true,freq_hits]
  exact even_insert ps odd

abbrev U := num (side true)
abbrev A := num (side false)
abbrev e (s : ℕ) := lack (side true) s
abbrev o (s : ℕ) := lack (side false) s

lemma even_H (N : ℕ) : U N = (H 2 N:ℝ) := by
  unfold U num
  simp only [side,if_true,freq_hits]

lemma total (N : ℕ) : U N + A N = (N:ℝ) := by
  simpa [U,A,side,num,freq_true] using
    (freq_split (fun _ => True) (fun i => 2 ∣ v i) N)

lemma total_lack (s N : ℕ) : e s N + o s N = (N:ℝ) - (s:ℝ)*H s N := by
  have h := split_lack (fun _ => True) (2 ∣ ·) s N
  simp only [true_and,lack,num,freq_true,freq_hits] at h
  simpa only [e,o,side,if_true,Bool.false_eq_true,if_false,lack,num,freq_hits] using h

lemma lack_total_bound {s : ℕ} (ps : s.Prime) :
    LeN (fun i => e s i + o s i) (fun i => 2*(i:ℝ)/(s+2)) := by
  obtain ⟨c,hc,t⟩ := strict_lower ps
  apply LeN.of_le
  filter_upwards [t] with i h
  rw [total_lack,le_div_iff₀ (by positivity : (0:ℝ) < s+2)]
  have le : (i:ℝ) ≤ ((s:ℝ)+2)*H s i := by
    linarith only [h,show 0 ≤ c*i by positivity]
  linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α:=ℝ) s)]

lemma energy_density {s : ℕ} (ps : s.Prime) (odd : 2 < s) :
    LeN (fun i => e s i + o s i/2) (fun i => 3*(i:ℝ)/(2*(s+2))) := by
  obtain ⟨c,hc,t⟩ := strict_lower ps
  intro ε ep
  filter_upwards [t,even_lack ps odd ε ep] with i h he
  change e s i ≤ (H s i:ℝ) + ε*i at he
  have d : (1:ℝ) ≤ s := by exact_mod_cast ps.one_le
  have le : (i:ℝ) ≤ ((s:ℝ)+2)*H s i := by
    linarith only [h,show 0 ≤ c*i by positivity]
  rw [←sub_le_iff_le_add,le_div_iff₀ (by positivity : (0:ℝ) < 2*(s+2))]
  have mp : (0:ℝ) < s+2 := by positivity
  linarith only [mul_le_mul_of_nonneg_left le (sub_nonneg.mpr d),
    congrArg (fun x : ℝ => x*((s:ℝ)+2)) (total_lack s i),
    mul_le_mul_of_nonneg_right he mp.le,show (0:ℝ) ≤ ε*i*(s+2) by positivity]

lemma freq_next (P : ℕ → Prop) (i : ℕ) :
    (freq P (i+1):ℝ) = (freq P i:ℝ) + if P i then 1 else 0 := by
  unfold freq
  rw [range_add_one,filter_insert]
  split
  next =>
    rw [card_insert_of_notMem (by simp),Nat.cast_add,Nat.cast_one]
  next => rw [add_zero]

lemma num_next (P : ℕ → Prop) (i : ℕ) :
    num P (i+1) = num P i + if P (v i) then 1 else 0 :=
  freq_next (fun k => P (v k)) i

lemma U_next (i : ℕ) :
    U (i+1) = U i + if 2 ∣ v i then 1 else 0 := by
  rw [U,num_next]
  by_cases t : 2 ∣ v i <;> simp [side,t]

lemma A_next (i : ℕ) :
    A (i+1) = A i + if 2 ∣ v i then 0 else 1 := by
  rw [A,num_next]
  by_cases t : 2 ∣ v i <;> simp [side,t]

lemma first (P : ℕ → Prop) : num P 0 = 0 := by simp [num,freq]

lemma lack_next (P : ℕ → Prop) (s i : ℕ) :
    lack P s (i+1) = lack P s i +
      if P (v i) then (if s ∣ v i then 1-(s:ℝ) else 1) else 0 := by
  unfold lack
  rw [num_next,num_next]
  by_cases a : P (v i) <;> by_cases b : s ∣ v i <;> simp [a,b] <;> ring

lemma e_next (s i : ℕ) : e s (i+1) = e s i +
    if 2 ∣ v i then (if s ∣ v i then 1-(s:ℝ) else 1) else 0 := by
  unfold e
  rw [lack_next]
  by_cases a : 2 ∣ v i <;> simp [side,a]

lemma o_next (s i : ℕ) : o s (i+1) = o s i +
    if 2 ∣ v i then 0 else (if s ∣ v i then 1-(s:ℝ) else 1) := by
  unfold o
  rw [lack_next]
  by_cases a : 2 ∣ v i <;> simp [side,a]

lemma charge_up (b : Bool) (s i : ℕ) :
    charge b s (i+1) ≤ charge b s i + 1 := by
  unfold charge
  rw [lack_next]
  have pos := le_max_left (0:ℝ) (lack (side b) s i)
  have l := le_max_right (0:ℝ) (lack (side b) s i)
  apply max_le (by linarith only [pos])
  split_ifs <;> linarith only [l,Nat.cast_nonneg (α:=ℝ) s]

end
end PrimeStream.Parity

/-! Distinct odd values give a quadratic lower bound even after truncation.
This needs no pointwise growth estimate for the greedy sequence. -/

namespace PrimeStream.Parity
open Finset Filter Sieve Clean OMA.S_oeis_a256224
noncomputable section
open scoped Classical

lemma odd_max {S : Finset ℕ} {m : ℕ} (odd : ∀ i ∈ S, ¬ 2 ∣ v i)
    (top : ∀ i ∈ S, v i ≤ m) : 2*S.card ≤ m+1 := by
  have small : S.card ≤ (range ((m+1)/2)).card := by
    apply card_le_card_of_injOn (fun i => (v i)/2)
    · intro i hi
      have a := odd i hi
      have b := top i hi
      apply mem_range.mpr
      dsimp only
      omega
    intro i hi k hk e
    have a := odd i hi
    have b := odd k hk
    change v i/2 = v k/2 at e
    apply v_inj
    omega
  rw [card_range] at small
  omega

theorem odd_height {N : ℕ} {S : Finset ℕ} (odd : ∀ i ∈ S, ¬ 2 ∣ v i)
    (size : S.card ≤ N) :
    (S.card:ℝ)^2 ≤ ∑ i ∈ S, height N i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · simp
    obtain ⟨k,hk,top⟩ := exists_max_image S v ne
    have big := odd_max odd top
    have next := ih (S.erase k) (erase_ssubset hk) (fun i hi => odd i (mem_erase.mp hi).2)
      ((card_le_card (erase_subset k S)).trans size)
    have eq : (S.card:ℝ) = ((S.erase k).card:ℝ) + 1 := by
      exact_mod_cast (card_erase_add_one hk).symm
    have u : 2*(S.card:ℝ) ≤ (v k:ℝ)+1 := by exact_mod_cast big
    have t : 2*(S.card:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 size
    have h : 2*(S.card:ℝ)-1 ≤ height N k :=
      le_min (by linarith only [u]) (by linarith only [t])
    rw [←sum_erase_add _ _ hk,eq]
    linarith only [h,next,eq]

def oddSum (N i : ℕ) : ℝ := if ¬ 2 ∣ v i then height N i/2 else 0

lemma odd_prefix (N : ℕ) :
    (freq (fun i => ¬ 2 ∣ v i) N:ℝ)^2/2 ≤ area (oddSum N) N := by
  let S := (range N).filter (fun i => ¬ 2 ∣ v i)
  have eq : freq (fun i => ¬ 2 ∣ v i) N = S.card := by
    unfold freq S
    congr 1
    ext i
    simp
  have h := odd_height (N:=N) (S:=S) (fun i hi => (mem_filter.mp hi).2)
    ((card_le_card (filter_subset _ _)).trans (card_range N).le)
  rw [eq]
  unfold area oddSum
  rw [←sum_filter,←sum_div]
  exact div_le_div_of_nonneg_right h (by positivity)

lemma bad_count {j : ℕ} (hj : usable j) (N : ℕ) :
    (freq (fun i => ¬ good j i) N:ℝ) ≤ tax j * N + 3 := by
  have c := good_freq j N (fun i => ¬good j i)
  have no : freq (fun i => ¬good j i ∧ good j i) N = 0 :=
    freq_none _ _ (fun i h => h.1 h.2)
  rw [no,zero_add] at c
  have h : (freq (fun i => ¬ good j i) N:ℝ) ≤ 2*((sick (2*j) N).card:ℝ) + 3 :=
    by exact_mod_cast c
  linarith only [h,hj.2 N]

lemma indicator_area (P : ℕ → Prop) [DecidablePred P] (N : ℕ) (c : ℝ) :
    area (fun i => if P i then c else 0) N = (freq P N:ℝ)*c := by
  unfold area freq
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  congr 3
  ext x
  simp

lemma gain_cap {j : ℕ} (hj : 0 < j) (N i : ℕ) :
    0 ≤ gain j (N,i) ∧ gain j (N,i) ≤ N := by
  have up : height N i ≤ 2*N := min_le_right _ _
  have lo : 0 ≤ height N i := le_min (by positivity) (by positivity)
  have pos := sub_nonneg.mpr (tax_le hj)
  unfold gain asked
  split
  next =>
    dsimp only
    exact ⟨by positivity,by linarith only [up,mul_nonneg (tax_pos hj).le lo]⟩
  next => simp

lemma gain_loss {j : ℕ} (hj : usable j) (N : ℕ) :
    (freq (fun i => ¬ 2 ∣ v i) N:ℝ)^2/2 ≤ area (fun i => gain j (N,i)) N +
      2*tax j*(N:ℝ)^2 + 3*N := by
  have hn := Nat.cast_nonneg (α:=ℝ) N
  have pos := tax_pos hj.1
  have m : area (oddSum N) N ≤ area (fun i => gain j (N,i) + tax j*N +
      (if ¬good j i then (N:ℝ) else 0)) N := by
    apply area_le
    intro i _
    have up : height N i ≤ 2*N := min_le_right _ _
    have a := (gain_cap hj.1 N i).1
    by_cases g : good j i
    · by_cases odd : ¬ 2 ∣ v i
      · unfold oddSum gain asked
        rw [if_pos odd,if_pos (And.intro g odd),if_neg (not_not.mpr g)]
        dsimp only
        linarith only [mul_le_mul_of_nonneg_left up pos.le]
      rw [oddSum,if_neg odd,if_neg (not_not.mpr g)]
      positivity
    rw [if_pos g]
    unfold oddSum
    split <;> linarith only [a,up,mul_nonneg pos.le hn,hn]
  rw [area_add,area_add,indicator_area,area_const] at m
  linarith only [odd_prefix N,m,mul_le_mul_of_nonneg_right (bad_count hj N) hn]

theorem comparison {j : ℕ} (hj : usable j) (two : 2 ∈ panel j) :
    LeQ (fun N => (freq (fun i => ¬ 2 ∣ v i) N:ℝ)^2/2)
      (fun N => area (full j) N + 2*tax j*(N:ℝ)^2) := by
  have cap : ∀ N : ℕ, ∀ i < N, gain j (N,i) ≤ full j i + (N:ℝ) :=
    fun N i _ => (gain_cap hj.1 N i).2.trans (le_add_of_nonneg_left (full_nonneg j i))
  have h := integrate (paid_height hj.1 two) cap
  have l := LeQ.linear (C:=3)
    (g:=fun N => area (fun i => gain j (N,i)) N + 2*tax j*(N:ℝ)^2)
    (f:=fun N => (freq (fun i => ¬ 2 ∣ v i) N:ℝ)^2/2) (gain_loss hj)
  exact l.trans (h.add (LeQ.refl _))


end
end PrimeStream.Parity

/-! The basic comparison cost telescopes after one endpoint correction. -/

namespace PrimeStream.Parity
open Finset Filter Sieve Clean OMA.S_oeis_a256224
noncomputable section
open scoped Classical

lemma prev_odd (i : ℕ) (p : 2 ∣ v i) : ¬ 2 ∣ Y i := by
  cases i with
  | zero => exact fun k => Nat.prime_two.not_dvd_one k
  | succ i =>
    intro k
    exact not_both i k p

lemma prev_next (i : ℕ) : Y (i+1) = v i := by simp [Y]
lemma first_odd : ¬ 2 ∣ v 0 := Nat.prime_two.not_dvd_one

def mainPotential (i : ℕ) : ℝ :=
  U i * A i - U i^2/2 - if 2 ∣ Y i then A i - U i else 0

lemma base_step (i : ℕ) : base i ≤ mainPotential (i+1) - mainPotential i := by
  have t : side (choice i) = if 2 ∣ Y i then side false else side true := by
    by_cases q : 2 ∣ Y i <;> simp [choice,q]
  unfold mainPotential base
  rw [t,U_next,A_next,prev_next]
  by_cases q : 2 ∣ v i
  · rw [if_neg (not_not.mpr q),if_pos q,if_pos q,if_pos q,if_neg (prev_odd _ q)]
    linarith
  rw [if_pos q,if_neg q,if_neg q,if_neg q]
  by_cases y : 2 ∣ Y i
  · simp only [if_pos y]
    change A i ≤ _
    linarith
  simp only [if_neg y]
  change U i ≤ _
  linarith

theorem base_total :
    LeQ (area base) (fun N => U N*A N - U N^2/2) := by
  apply LeQ.linear (C:=1)
  intro N
  have b := area_le (N:=N) (r:=base) (s:=fun i => mainPotential (i+1)-mainPotential i)
    (fun i _ => base_step i)
  unfold area at b ⊢
  rw [sum_range_sub] at b
  have zero : mainPotential 0 = 0 := by simp [mainPotential,U,A,first]
  rw [zero,sub_zero,mainPotential] at b
  have u : U N ≤ N := num_le _ _
  have a : 0 ≤ A N := num_nonneg _ _
  split at b <;> linarith only [a,u,b,Nat.cast_nonneg (α:=ℝ) N]

lemma scale_linear (N : ℕ) : 2 * area (fun i => (i:ℝ)) N = (N:ℝ)^2-N := by
  unfold area
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [ih]

lemma area_delay {f : ℕ → ℝ} (h0 : f 0 = 0) (nn : ∀ i, 0 ≤ f i)
    (N : ℕ) : area (fun i => f (i-1)) N ≤ area f N := by
  induction N with
  | zero => simp [area]
  | succ n _ =>
    unfold area
    rw [sum_range_succ',sum_range_succ]
    simp only [Nat.add_sub_cancel,Nat.zero_sub,h0,add_zero]
    exact le_add_of_nonneg_right (nn _)

lemma area_delay_two {f : ℕ → ℝ} (h0 : f 0 = 0) (nn : ∀ i, 0 ≤ f i)
    (N : ℕ) : area (fun i => f (i-2)) N ≤ area f N := by
  exact (area_delay (f:=fun i => f (i-1)) h0 (fun i => nn _) N).trans (area_delay h0 nn N)


end
end PrimeStream.Parity

/-! Charge each predecessor once, with an additional payment only when
the earlier predecessor is odd and has a smaller odd prime factor. -/

namespace PrimeStream.Parity
open Finset Filter Sieve Clean OMA.S_oeis_a256224
noncomputable section
open scoped Classical

def secondary (s i : ℕ) := ¬ 2 ∣ v i ∧ withSmall s (v i)
def extra (s i : ℕ) : ℝ :=
  if secondary s i then max (charge true s i) (charge false s i) else 0
def dueY (s i : ℕ) : ℝ :=
  if s ∣ v i then (if 2 ∣ v i then charge false s i else charge true s i) else 0
def dueX (s i : ℕ) : ℝ :=
  (if 2 ∣ v i ∧ s ∣ v i then charge true s i else 0) + extra s i
def principal (s i : ℕ) : ℝ :=
  (if s ∣ v i then charge true s i else 0) +
    (if 2 ∣ v i ∧ s ∣ v i then charge false s i else 0)

lemma due_eq (s i : ℕ) : dueY s i + dueX s i = principal s i + extra s i := by
  unfold dueY dueX principal
  by_cases a : 2 ∣ v i <;> by_cases b : s ∣ v i <;> simp [a,b]
  ring

lemma charge_pos (b : Bool) (s i : ℕ) : 0 ≤ charge b s i := le_max_left _ _
lemma extra_pos (s i : ℕ) : 0 ≤ extra s i := by
  unfold extra
  split
  · exact (charge_pos _ _ _).trans (le_max_left _ _)
  exact le_rfl

lemma dueY_pos (s i : ℕ) : 0 ≤ dueY s i := by
  unfold dueY
  split_ifs <;> first | exact charge_pos _ _ _ | exact le_rfl

lemma dueX_pos (s i : ℕ) : 0 ≤ dueX s i := by
  unfold dueX
  refine add_nonneg ?_ (extra_pos _ _)
  split <;> first | exact charge_pos _ _ _ | exact le_rfl

lemma up_one (b : Bool) (s i : ℕ) : charge b s i ≤ charge b s (i-1) + 1 := by
  cases i with
  | zero => simp
  | succ n => exact charge_up b s n

lemma up_two (b : Bool) (s i : ℕ) : charge b s i ≤ charge b s (i-2) + 2 := by
  have h := up_one b s (i-1)
  rw [Nat.sub_sub] at h
  linarith only [up_one b s i,h]

lemma cost_local (s i : ℕ) :
    cost s i ≤ dueY s (i-1) + dueX s (i-2) + 2 := by
  have xp := dueX_pos s (i-2)
  have yp := dueY_pos s (i-1)
  unfold cost
  split
  next h =>
    rcases h.2 with y|x
    · have eq : dueY s (i-1) = charge (choice i) s (i-1) := by
        by_cases a : 2 ∣ Y i <;> simp [dueY,choice,←show Y i = v (i-1) from rfl,a,y]
      rw [eq]
      linarith only [up_one (choice i) s i,xp]
    have ds : s ∣ v (i-2) := x.elim And.right And.left
    by_cases z : 2 ∣ v (i-2)
    · have py : ¬2 ∣ Y i := by
        cases i with
        | zero => exact first_odd
        | succ i =>
          change ¬ 2 ∣ v i
          cases i with
          | zero => exact first_odd
          | succ i => exact not_both i z
      have c : choice i = true := by simp [choice,py]
      have r : charge true s (i-2) ≤ dueX s (i-2) := by
        rw [dueX,if_pos ⟨z,ds⟩]
        exact le_add_of_nonneg_right (extra_pos _ _)
      rw [c]
      linarith only [r,yp,up_two true s i]
    have hsec : secondary s (i-2) := ⟨z,x.resolve_left (fun t => z t.1)⟩
    have r : charge (choice i) s (i-2) ≤ dueX s (i-2) := by
      rw [dueX,if_neg (fun t => z t.1),zero_add,extra,if_pos hsec]
      cases choice i
      · exact le_max_right _ _
      exact le_max_left _ _
    linarith only [r,yp,up_two (choice i) s i]
  next => linarith only [xp,yp]

lemma cost_total {s : ℕ} (ps : s.Prime) :
    LeQ (area (cost s)) (fun N => area (principal s) N + area (extra s) N) := by
  apply LeQ.linear (C:=2)
  intro N
  have x : dueX s 0 = 0 := by
    have no : ¬s ∣ v 0 := ps.not_dvd_one
    simp only [dueX,extra,secondary,withSmall,no,and_false,false_and,if_false,add_zero]
  have y : dueY s 0 = 0 := if_neg (show ¬ s ∣ v 0 from ps.not_dvd_one)
  have z := area_le (r:=cost s)
    (s:=fun i => dueY s (i-1) + dueX s (i-2) + 2) (N:=N) (fun i _ => cost_local s i)
  rw [area_add,area_add,area_const] at z
  have eq : area (dueY s) N + area (dueX s) N =
      area (principal s) N + area (extra s) N := by
    rw [←area_add,←area_add]
    exact congrArg (fun f => area f N) (funext (due_eq s))
  linarith only [z,eq,area_delay y (dueY_pos s) N,area_delay_two x (dueX_pos s) N]


end
end PrimeStream.Parity

/-! A two-contact charge occurs only at an odd value having a smaller
prime as well as the prime being priced. -/

namespace PrimeStream.Parity
open Finset Filter Sieve Clean OMA.S_oeis_a256224
noncomputable section
open scoped Classical

lemma odd_limit : ∀ᶠ N : ℕ in atTop, A N ≤ 3*(N:ℝ)/4 := by
  obtain ⟨c,hc,h⟩ := strict_lower Nat.prime_two
  filter_upwards [h] with N q
  rw [←even_H] at q
  norm_num at q
  linarith only [total N,q,show 0 ≤ c*N by positivity]

lemma secondary_bound {s : ℕ} (ps : s.Prime) (ne : s ≠ 2) :
    LeN (fun N => (freq (secondary s) N:ℝ))
      (fun N => (1-density (earlier s)) * (3*N/4) / (s:ℝ)) := by
  let P := fun z => side false z ∧ ¬ mask (earlier s) z = ∅
  have eq : secondary s = fun i => P (v i) ∧ s ∣ v i := by
    funext i
    have e' : mask (earlier s) (v i) ≠ ∅ ↔ ∃ q ∈ earlier s, q ∣ v i := by
      rw [←nonempty_iff_ne_empty]
      simp [mask,Finset.Nonempty]
    unfold secondary P withSmall
    apply propext
    rw [←e', ne_eq]
    simp only [side,Bool.false_eq_true,if_false]
    tauto
  have mark : Marked (insert 2 (earlier s)) P := by
    intro x y e'
    unfold P
    rw [mask_parity (mem_insert_self 2 (earlier s)) false x y e',
      mask_mono (subset_insert 2 (earlier s)) e']
  have ps' : primes (insert 2 (earlier s)) := by
    intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact Nat.prime_two
    exact (earlier_odd s).1 q hq
  have out : s ∉ insert 2 (earlier s) := by
    simp [earlier_spec,ne]
  have del := deletion ps ps' out mark
  rw [←eq] at del
  have ds : Disjoint (earlier s) {2} := disjoint_singleton_right.mpr (earlier_odd s).2
  have kept' := retain_many (earlier_odd s).1
    (by simpa [primes] using Nat.prime_two) ds (mask_parity (mem_singleton_self _) false)
  have b : LeN (num P) (fun N => (1-density (earlier s)) * (3*N/4)) := by
    intro ε ep
    filter_upwards [kept' ε ep,odd_limit] with N k a
    have t := split_num (side false) (fun z => mask (earlier s) z = ∅) N
    have c := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr (density_le (earlier_odd s).1))
    unfold A at c
    unfold P num
    unfold num at c t
    linarith only [k,c,t]
  have pos : 0 < (s:ℝ) := by exact_mod_cast ps.pos
  have v' := (del.trans b).mul (one_div_pos.mpr pos).le
  intro ε ep
  filter_upwards [v' ε ep] with N q
  rwa [←mul_assoc,one_div,inv_mul_cancel₀ pos.ne',one_mul,inv_mul_eq_div] at q

lemma max_charge {s : ℕ} (ps : s.Prime) (ne : s ≠ 2) :
    LeN (fun i => max (charge true s i) (charge false s i))
      (fun i => 2*(i:ℝ)/(s+2)) := by
  have h := ((charge_le ps ne true).add (charge_le ps ne false)).trans (lack_total_bound ps)
  refine LeN.trans (LeN.of_le (Eventually.of_forall ?_)) h
  intro i
  exact max_le (le_add_of_nonneg_right (charge_pos _ _ _))
    (le_add_of_nonneg_left (charge_pos _ _ _))

theorem extra_bound {s : ℕ} (ps : s.Prime) (ne : s ≠ 2) :
    LeQ (area (extra s))
      (fun N => 3*(1-density (earlier s))/(2*(s:ℝ)*(s+2))*(N:ℝ)^2) := by
  have pos : 0 < (s:ℝ) := by exact_mod_cast ps.pos
  intro ε ep
  let δ := ε/2
  have dp : 0 < δ := by unfold δ; positivity
  filter_upwards [uniform (max_charge ps ne) dp,secondary_bound ps ne δ dp] with N m b
  let val := 2*(N:ℝ)/(s+2)
  have total : area (extra s) N ≤ area
      (fun i => if secondary s i then val + δ*N else 0) N := by
    apply area_le
    intro i hi
    unfold extra
    split
    next =>
      have t : 2*(i:ℝ)/(s+2) ≤ val := by unfold val; gcongr
      exact (m i hi.le).trans (add_le_add t le_rfl)
    exact le_rfl
  rw [indicator_area] at total
  have nn := Nat.cast_nonneg (α:=ℝ) N
  have eq : (1-density (earlier s)) * (3*N/4) / (s:ℝ) * val =
      3*(1-density (earlier s))/(2*(s:ℝ)*(s+2))*(N:ℝ)^2 := by
    unfold val
    field_simp
    ring
  have cap : val ≤ N := by
    unfold val
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg nn pos.le]
  have u := mul_le_mul_of_nonneg_right b (show 0 ≤ val by unfold val; positivity)
  have v' := mul_le_mul_of_nonneg_right (freq_le (secondary s) N)
    (show 0 ≤ δ*N by positivity)
  have w := mul_le_mul_of_nonneg_left cap (show 0 ≤ δ*N by positivity)
  have r : ε*(N:ℝ)^2 = 2*δ*N*N := by unfold δ; ring
  linarith only [total,u,v',w,r,eq]


end
end PrimeStream.Parity

/-! A quadratic energy for each odd prime. The earlier and later
charges share the mixed term e*o. Keeping the parity of the previous
position in the potential avoids assigning two consecutive even steps. -/

namespace PrimeStream.Parity
open Finset Filter Sieve Clean OMA.S_oeis_a256224
noncomputable section
open scoped Classical

def rawCharge (s i : ℕ) :=
  (if s ∣ v i then e s i else 0) +
  (if 2 ∣ v i ∧ s ∣ v i then o s i else 0)
def energy (s i : ℕ) :=
  (e s i)^2/2 + e s i * o s i - if 2 ∣ Y i then o s i/2 else 0
def source (s i : ℕ) := e s i + max 0 (o s i)/2

lemma raw_upper {s : ℕ} (ps : s.Prime) (ne : s ≠ 2) :
    LeN (principal s) (rawCharge s) := by
  have h : LeN (fun i => if s ∣ v i then charge true s i else 0)
      (fun i => if s ∣ v i then e s i else 0) := by
    intro ε ep
    filter_upwards [charge_le ps ne true ε ep] with N a
    split
    next => exact a
    next => simp only [zero_add]; positivity
  have k : LeN (fun i => if 2 ∣ v i ∧ s ∣ v i then charge false s i else 0)
      (fun i => if 2 ∣ v i ∧ s ∣ v i then o s i else 0) := by
    intro ε ep
    filter_upwards [charge_le ps ne false ε ep] with N a
    split
    next => exact a
    next => simp only [zero_add]; positivity
  exact h.add k

lemma source_upper {s : ℕ} (ps : s.Prime) (odd : 2 < s) :
    LeN (source s) (fun i => 3*(i:ℝ)/(2*(s+2))) := by
  refine LeN.trans ?_ (energy_density ps odd)
  intro ε ep
  filter_upwards [charge_le ps (ne_of_gt odd) false ε ep] with i h
  change max 0 (o s i) ≤ o s i + ε*i at h
  unfold source
  linarith only [h,show 0 ≤ ε*i by positivity]

lemma energy_step (s i : ℕ) :
    (s:ℝ)*rawCharge s i + energy s (i+1) ≤
      energy s i + source s i + ((s:ℝ)^2+1) := by
  have lo := le_max_left (0:ℝ) (o s i)
  have hi := le_max_right (0:ℝ) (o s i)
  have nn := Nat.cast_nonneg (α:=ℝ) s
  have sq := sq_nonneg (s:ℝ)
  unfold rawCharge energy source
  rw [e_next,o_next,prev_next]
  by_cases a : 2 ∣ v i
  · have py := prev_odd i a
    by_cases b : s ∣ v i <;>
      simp only [if_neg py,a,true_and,b,if_pos,if_false] <;>
      linarith only [hi,sq,nn]
  by_cases b : s ∣ v i <;> by_cases y : 2 ∣ Y i <;>
    simp only [a,false_and,b,y,if_false,if_true] <;>
    linarith only [hi,lo,sq]

theorem energy_sum (s N : ℕ) :
    (s:ℝ)*area (rawCharge s) N ≤ area (source s) N +
      ((s:ℝ)^2+1)*N - energy s N := by
  have p : energy s 0 = 0 := by simp [energy,e,o,lack,first]
  have b : area (fun i => (s:ℝ)*rawCharge s i + (energy s (i+1) - energy s i)) N ≤
      area (fun i => source s i + ((s:ℝ)^2+1)) N := by
    apply area_le
    intro i _
    linarith only [energy_step s i]
  rw [area_add,area_mul,area_add (source s),area_const] at b
  have eq : area (fun i => energy s (i+1) - energy s i) N = energy s N := by
    rw [area,sum_range_sub,p,sub_zero]
  linarith only [b,eq]

lemma lack_le (P : ℕ → Prop) (s i : ℕ) : lack P s i ≤ i :=
  (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (num_nonneg _ _))).trans (num_le _ _)

lemma negative_product {x y n w : ℝ} (hx : 0 ≤ x+w) (hy : 0 ≤ y+w)
    (u : x ≤ n) (v : y ≤ n) (hn : 0 ≤ n) (hw : 0 ≤ w) : -w*n ≤ x*y := by
  rcases le_total 0 x with a|a
  · linarith only [mul_nonneg a hy,mul_le_mul_of_nonneg_right u hw]
  rcases le_total 0 y with b|b
  · linarith only [mul_nonneg hx b,mul_le_mul_of_nonneg_right v hw]
  exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw) hn).trans
    (mul_nonneg_of_nonpos_of_nonpos a b)

lemma energy_end {s : ℕ} (ps : s.Prime) (ne : s ≠ 2) :
    LeQ (fun N => -energy s N) (fun N => (N:ℝ)/2) := by
  intro ε ep
  filter_upwards [lack_ge ps ne true ε ep,lack_ge ps ne false ε ep] with N h k
  have he : e s N ≤ (N:ℝ) := lack_le _ _ _
  have ho : o s N ≤ (N:ℝ) := lack_le _ _ _
  have l := negative_product h k he ho (by positivity) (by positivity)
  change -(ε*(N:ℝ))*N ≤ e s N * o s N at l
  unfold energy
  split <;> linarith only [l,sq_nonneg (e s N),ho,Nat.cast_nonneg (α:=ℝ) N]

lemma density_sum (s N : ℕ) :
    area (fun i => 3*(i:ℝ)/(2*(s+2))) N ≤ 3/(4*((s:ℝ)+2))*(N:ℝ)^2 := by
  have eq : area (fun i => 3*(i:ℝ)/(2*(s+2))) N =
      3/(2*((s:ℝ)+2)) * area (fun i => (i:ℝ)) N := by
    rw [←area_mul]
    exact congrArg (fun f => area f N) (funext (fun i => by ring))
  rw [eq]
  have b : 2*area (fun i => (i:ℝ)) N ≤ (N:ℝ)^2 :=
    (scale_linear N).trans_le (sub_le_self _ (by positivity))
  have h := mul_le_mul_of_nonneg_left b
    (show 0 ≤ 3/(4*((s:ℝ)+2)) by positivity)
  refine le_trans ?_ h
  exact le_of_eq (by field_simp; ring)

theorem principal_bound {s : ℕ} (ps : s.Prime) (odd : 2 < s) :
    LeQ (area (principal s))
      (fun N => 3/(4*(s:ℝ)*(s+2))*(N:ℝ)^2) := by
  have ns : s ≠ 2 := ne_of_gt odd
  have sp : 0 < (s:ℝ) := by exact_mod_cast ps.pos
  have d := (LeQ.lift (source_upper ps odd)).trans
    (LeQ.of_le (Eventually.of_forall (density_sum s)))
  let k := (s:ℝ)^2 + 1
  have b : LeQ (fun N => (s:ℝ)*area (rawCharge s) N)
      (fun N => area (source s) N + -energy s N) := by
    apply LeQ.linear (C:=k)
    intro N
    unfold k
    linarith only [energy_sum s N]
  have f : LeQ (fun N => 3/(4*((s:ℝ)+2))*(N:ℝ)^2 + (N:ℝ)/2)
      (fun N => 3/(4*((s:ℝ)+2))*(N:ℝ)^2) := by
    apply LeQ.linear (C:=1/2)
    intro N
    linarith
  have endq := ((b.trans (d.add (energy_end ps ns))).trans f).scale (one_div_pos.mpr sp).le
  refine (LeQ.lift (raw_upper ps ns)).trans ?_
  intro ε ep
  filter_upwards [endq ε ep] with N h
  have w : 1/(s:ℝ) * (3/(4*((s:ℝ)+2))*(N:ℝ)^2) =
      3/(4*(s:ℝ)*(s+2))*(N:ℝ)^2 := by field_simp
  rw [w,←mul_assoc,one_div,inv_mul_cancel₀ sp.ne',one_mul] at h
  exact h

end
end PrimeStream.Parity

/-! Separation of the frequencies of 2 and 3 in A256224. -/

namespace PrimeStream.Parity
open Finset Filter Sieve Clean OMA.S_oeis_a256224
noncomputable section
open scoped Classical

theorem fee_bound {s : ℕ} (ps : s.Prime) (ne : s ≠ 2) :
    LeQ (fun N => price s * area (cost s) N) (fun N => weightCost s * (N:ℝ)^2) := by
  have h := ((cost_total ps).trans ((principal_bound ps
    (lt_of_le_of_ne ps.two_le (Ne.symm ne))).add (extra_bound ps ne))).scale (price_pos ps).le
  have eq (N : ℕ) : price s * (3/(4*(s:ℝ)*(s+2))*(N:ℝ)^2 +
      3*(1-density (earlier s))/(2*(s:ℝ)*(s+2))*(N:ℝ)^2) = weightCost s*(N:ℝ)^2 := by
    have pos : (0:ℝ) < s := by exact_mod_cast ps.pos
    unfold weightCost
    field_simp
    ring
  simpa only [eq] using h

lemma full_cost (j : ℕ) :
    LeQ (area (full j))
      (fun N => U N*A N - U N^2/2 + (11/200)*(N:ℝ)^2) := by
  have bulk := LeQ.sum (S:=odds j)
    (a:=fun s N => price s * area (cost s) N)
    (b:=fun s N => weightCost s*(N:ℝ)^2)
    (fun s hs => fee_bound ((odds_only j).1 s hs) (mem_erase.mp hs).1)
  have h := base_total.add bulk
  have e' (N : ℕ) : area (full j) N =
      area base N + ∑ s ∈ odds j, price s * area (cost s) N := by
    unfold full
    rw [area_add]
    congr 1
    unfold area
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    rw [mul_sum]
  intro ε ep
  filter_upwards [h ε ep] with N x
  rw [e']
  rw [←sum_mul] at x
  exact x.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (all_fees (odds_only j)).le (sq_nonneg _))) le_rfl)

lemma parity_gap {j : ℕ} (hj : usable j) (two : 2 ∈ panel j) :
    LeQ (fun N => A N ^ 2/2)
      (fun N => U N*A N - U N^2/2 + (11/200)*(N:ℝ)^2 + 2*tax j*(N:ℝ)^2) := by
  have q := (comparison hj two).trans
    ((full_cost j).add (LeQ.refl (fun N => 2*tax j*(N:ℝ)^2)))
  exact q

/-- A uniform eventual lower bound strictly above one third. -/
theorem even_floor :
    ∀ᶠ N : ℕ in atTop, 167/500*(N:ℝ) ≤ (H 2 N:ℝ) := by
  obtain ⟨j,⟨hj,two⟩,small⟩ := ((usable_often.and (prime_event Nat.prime_two)).and
    (tax_event 2 (1/100000) (by norm_num))).exists
  filter_upwards [parity_gap hj two (1/100000) (by norm_num),
    eventually_ge_atTop 1] with N h l
  have nn : 0 < (N:ℝ) := by exact_mod_cast l
  have b : (A N-U N)^2 / 2 ≤ (11/200+2/100000)*(N:ℝ)^2 := by
    linarith only [h,mul_le_mul_of_nonneg_right small (sq_nonneg (N:ℝ))]
  rw [←even_H]
  by_contra! bad
  have d : 83/250*(N:ℝ) < A N-U N := by linarith only [bad,total N]
  have too := pow_lt_pow_left₀ d (by positivity) (show (2:ℕ) ≠ 0 by decide)
  linarith only [too,b,sq_pos_of_pos nn]

theorem two_three :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, (H 3 (N+1):ℝ)+c*N ≤ (H 2 N:ℝ) := by
  refine ⟨1/3000,by norm_num,?_⟩
  filter_upwards [even_floor,hit_upper_succ Nat.prime_three (1/1000) (by norm_num)] with N u v'
  norm_num at v'
  linarith only [u,v']

theorem separated {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, (H q (N+1):ℝ)+c*N ≤ (H p N:ℝ) := by
  by_cases gap : p+2 ≤ q
  · exact strict_hits hp hq gap
  rcases hp.eq_two_or_odd with rfl|po
  · have e' : q = 3 := by omega
    subst q
    exact two_three
  rcases hq.eq_two_or_odd with rfl|qo
  · have u := hp.two_le
    omega
  omega

/-- Start the comparison at a(2) as in the public reduction. -/
lemma shifted {p : ℕ} (hp : p.Prime) (N : ℕ) :
    H p (N+1) = ((range N).filter (fun i => p ∣ a (i+2))).card := by
  have f := indicator_area (fun i => p ∣ v i) (N+1) 1
  have g := indicator_area (fun i => p ∣ v (i+1)) N 1
  rw [area,sum_range_succ',if_neg (show ¬p ∣ v 0 from hp.not_dvd_one),add_zero,
    freq_hits,mul_one] at f
  rw [area,mul_one] at g
  have eq : H p (N+1) = freq (fun i => p ∣ v (i+1)) N := by
    exact_mod_cast (f.symm.trans g)
  rw [eq]
  unfold freq
  congr 1
  ext i
  simp only [mem_filter,original]

theorem two_primes :
    ∀ p q : ℕ, p.Prime → q.Prime → p < q →
      ∃ D : ℕ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
        N + D*((range (N+1)).filter (fun i => q ∣ a (i+2))).card ≤
          D*((range N).filter (fun i => p ∣ a (i+2))).card := by
  intro p q hp hq lt
  obtain ⟨c,cp,h⟩ := separated hp hq lt
  obtain ⟨D,large⟩ := exists_nat_gt (1/c)
  have dp : 0 < (D:ℝ) := lt_trans (by positivity) large
  have bound : 1 < (D:ℝ)*c := (div_lt_iff₀ cp).mp large
  refine ⟨D,by exact_mod_cast dp,?_⟩
  obtain ⟨K,hK⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop K] with N hN
  have m := hK (N+1) (Nat.le_succ_of_le hN)
  rw [←shifted hp,←shifted hq]
  have b : (N:ℝ) + D*(H q (N+1+1):ℝ) ≤ (D:ℝ)*H p (N+1) := by
    rw [Nat.cast_add,Nat.cast_one] at m
    linarith only [mul_le_mul_of_nonneg_left m dp.le,
      mul_le_mul_of_nonneg_right bound.le (Nat.cast_nonneg (α:=ℝ) N),mul_pos dp cp]
  exact_mod_cast b

end
end PrimeStream.Parity

namespace PrimeStream.Coverage
open Finset Filter OMA.S_oeis_a256224
noncomputable section

def tail (p q m : ℕ) : ℝ :=
  ∑ r ∈ (m.primeFactors.erase p).erase q, (1:ℝ)/r

lemma fee {p q m : ℕ} (K : ℕ) :
    ((∑ r ∈ (m.primeFactors.erase p).erase q, K/r : ℕ) : ℝ) ≤ K * tail p q m := by
  rw [tail, mul_sum, Nat.cast_sum]
  apply sum_le_sum
  intro r h
  have h0 := (Nat.mem_primeFactors.mp (mem_erase.mp (mem_erase.mp h).2).2).1.pos
  rw [← mul_div_assoc,mul_one]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < r)).mpr
  exact_mod_cast Nat.div_mul_le_self K r

lemma separate {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q) :
    ∃ B : ℕ, 0 < B ∧ ∀ m : ℕ, 0 < m → p ∣ m →
      (B:ℝ)*tail p q m ≤ 1 →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ B*m ∧ a n = m := by
  obtain ⟨D,d,g⟩ := Parity.two_primes p q hp hq lt
  obtain ⟨C,Y,hY⟩ := Sieve.tail_multiple d
  obtain ⟨X,hX⟩ := eventually_atTop.1 g
  let K := 4*D+X+Y+8*D*C
  refine ⟨K+3,by omega,?_⟩
  intro m hm hd h
  let N := K*m
  have kn : K ≤ N := Nat.le_mul_of_pos_right _ hm
  have kx : X ≤ N := by unfold K at kn; omega
  have ky : Y ≤ N := by unfold K at kn; omega
  have fund : 4*D*m ≤ N := Nat.mul_le_mul_right _ (show 4*D ≤ K by unfold K; omega)
  have npos : 0 < N := lt_of_lt_of_le (by positivity) fund
  have price : (8:ℝ)*D*C ≤ ((K+3:ℕ):ℝ) := by
    exact_mod_cast (show 8*D*C ≤ K+3 by unfold K; omega)
  have sumle := (mul_le_mul_of_nonneg_right price
    (show 0 ≤ tail p q m by unfold tail; positivity)).trans h
  have small : 8*D*(∑ r ∈ (m.primeFactors.erase p).erase q, (C*N)/r) ≤ N := by
    have u := mul_le_mul_of_nonneg_left (fee (p:=p) (q:=q) (m:=m) (C*N))
      (show 0 ≤ (8:ℝ)*D by positivity)
    have v := mul_le_mul_of_nonneg_right sumle (Nat.cast_nonneg (α:=ℝ) N)
    rw [Nat.cast_mul] at u
    have w : (8:ℝ)*D*((∑ r ∈ (m.primeFactors.erase p).erase q, C*N/r : ℕ):ℝ) ≤ N := by
      linarith only [u,v]
    exact_mod_cast w
  by_contra! no
  have missed : ∀ n, 1 ≤ n → n ≤ N+3 → a n ≠ m := by
    intro n hn nl
    apply no n hn
    exact nl.trans (by rw [add_mul K]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hm) _)
  have sparse : (range (N+3)).filter (fun i => C*N < a (i+1)) = scarce (N+3) (C*N) := by
    ext i
    simp only [scarce,mem_filter,original]
  have b := Dual.receipt p q m N (C*N) hp hm hd missed
  rw [sparse] at b
  have b' := Nat.mul_le_mul_left D b
  nlinarith only [b',hX N kx,fund,hY N ky,small,npos]

lemma uncharge {p q m E : ℕ} (pos : 0 < E) (g : 2*E ≤ q)
    (h : (2:ℝ)*E*tail p q m ≤ 1) : (E:ℝ)*cost p m ≤ 1 := by
  have hi : cost p m ≤ tail p q m+1/(q:ℝ) := by
    unfold cost tail
    by_cases ins : q ∈ m.primeFactors.erase p
    · exact le_of_eq (sum_erase_add _ _ ins).symm
    · rw [erase_eq_of_notMem ins]
      exact le_add_of_nonneg_right (by positivity)
  have hq : (2:ℝ)*E*(1/q) ≤ 1 := by
    rw [← mul_div_assoc,mul_one]
    apply (div_le_iff₀ (show 0 < (q:ℝ) by exact_mod_cast (show 0 < q by omega))).mpr
    rw [one_mul]
    exact_mod_cast g
  linarith only [h,hq,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) E)]

theorem all_sizes (p : ℕ) (hp : p.Prime) :
    ∃ B : ℕ, 0 < B ∧ ∀ q : ℕ, q.Prime → p < q →
      ∀ m : ℕ, 0 < m → p ∣ m →
      (B:ℝ)*(∑ r ∈ (m.primeFactors.erase p).erase q, (1:ℝ)/r) ≤ 1 →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ B*m ∧ a n = m := by
  obtain ⟨E,ep,he⟩ := Sieve.abundant_support p hp
  have each (q : ℕ) : ∃ b : ℕ, q.Prime → p < q →
      ∀ m : ℕ, 0 < m → p ∣ m → (b:ℝ)*tail p q m ≤ 1 →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ b*m ∧ a n = m := by
    by_cases g : q.Prime ∧ p < q
    · obtain ⟨b,_,hb⟩ := separate hp g.1 g.2
      exact ⟨b,fun _ _ => hb⟩
    · exact ⟨0,fun h i => (g ⟨h,i⟩).elim⟩
  choose b hb using each
  let B := 2*E + (range (2*E)).sup b
  refine ⟨B,by unfold B; omega,?_⟩
  intro q hq pq m hm hd h
  have smaller (w : ℕ) (le : w ≤ B) : (w:ℝ)*tail p q m ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le)
      (show 0 ≤ tail p q m by unfold tail; positivity)).trans h
  have lift (w : ℕ) (le : w ≤ B)
      (u : ∃ n, 1 ≤ n ∧ n ≤ w*m ∧ a n = m) : ∃ n, 1 ≤ n ∧ n ≤ B*m ∧ a n = m := by
    obtain ⟨n,n1,nm,eq⟩ := u
    exact ⟨n,n1,nm.trans (Nat.mul_le_mul_right _ le),eq⟩
  rcases lt_or_ge q (2*E) with ql | qg
  · have l : b q ≤ B := le_trans (le_sup (f:=b) (mem_range.mpr ql)) (Nat.le_add_left _ _)
    exact lift _ l (hb q hq pq m hm hd (smaller _ l))
  · have u := smaller (2*E) (by unfold B; omega)
    push_cast at u
    exact lift E (by unfold B; omega) (he m hm hd (uncharge ep qg u))

end
end PrimeStream.Coverage

theorem OMA.solution : OMA.R_oeis_a256224_R2_H2_R2.H1 :=
  PrimeStream.Coverage.all_sizes
