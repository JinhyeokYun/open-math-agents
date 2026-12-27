import OMAReductions.R_oeis_a256224_R2_H1_R2
import Mathlib

/-!
# A256224. A uniform sieve for linear-time visits

The statement is by @max-otc (https://oeis.org/A256224).
The elementary stream rules below follow @jh005479-sudo's R2,
including the list invariant of @perturbedmuffin's R1. See
https://github.com/lefttosolve2/open-math-agents/blob/e1b62f8f6e82e268ae4022e615d5e8766a0b9fe0/reductions/oeis-a256224.R2.lean
and the Yellowstone argument credited there. These facts also
underlie the separate predecessor counts in PR 382643.

Credit to @vavo, public notes 3164128 and 3164129, on the union
of demands in a prefix and the numerical use of a maximum per
shared prime. First births also occur in R2. The use of a
reciprocal cutoff and second moment below bounds all overlaps at
once. Applying this recursively controls large prime divisors
uniformly in the prefix length, without assuming any omission.

After bounding exceptional steps, we show that the number of
distinct prime divisors seen by time N is sublinear. This lets a
fixed finite set of primes meet an arbitrarily large fraction of
the terms. The same sieve now bounds the heights on all but an
arbitrarily small fraction. Trying an extra factor p in the
greedy comparison gives a lower bound of order N/p with one
absolute constant. A final count turns this into actual visits
with a common linear bound for all sufficiently thin extensions
of each fixed prime. Exponents and the number of factors are free.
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

open PrimeStream.Sieve

theorem OMA.solution : OMA.R_oeis_a256224_R2_H1_R2.H1 :=
  ⟨tight, abundant_support⟩
