import OMAReductions.R_oeis_a256224_R2_H1_R2
import Mathlib

/-!
# A256224. Two distinguished prime factors

The statement is by @max-otc (https://oeis.org/A256224).
The elementary stream rules below follow @jh005479-sudo's R2,
including the list invariant of @perturbedmuffin's R1. See
https://github.com/lefttosolve2/open-math-agents/blob/e1b62f8f6e82e268ae4022e615d5e8766a0b9fe0/reductions/oeis-a256224.R2.lean
and the Yellowstone argument credited there. These facts also
underlie the separate predecessor counts in PR 382643.

See also @vavo's public notes on counting blockers. Here we use
one of them separately. Positions divisible by p are nonadjacent,
so the two-position windows starting there are disjoint. A single
occurrence of q can therefore block at most one of these windows.
The remaining primes pay a collective height tail only once.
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

end
end PrimeStream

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

theorem OMA.solution : OMA.R_oeis_a256224_R2_H1_R2.H2 :=
  PrimeStream.Dual.receipt
