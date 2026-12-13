import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3

-- Credit: @JinhyeokYun
/-!
Only count starts of steep climbs near the bottom of the shifted-prime
forest. Valuation three, all branching nodes, and even very high unary
exponents not exceeding the child's own valuation disappear from the
remaining target. No count at all is required outside a fixed cutoff,
and the onset of the bound may depend on that cutoff.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1
open Finset Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3
  (exclude_seed_multiple seed_valuation)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3 (window_positions_odd)

/- A bounded coefficient Euler balance forces arbitrarily many local
Mersenne leaves or strict unary valuation increases at height at least five.
There is no hypothesis on the number of leaves or branches. -/
def H1 : Prop :=
  ∀ E W : ℕ, ∃ X : ℕ, ∀ a e l : ℕ, a % 16 = 8 → e ≤ E → l ∣ a/8 → X < l →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257) →
    (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*257^e*(∏ p ∈ P,p) →
    let F := (2^(8*l)+1)/257
    let T := P.filter fun p => ∃ r ∈ P, r ∣ F ∧
      Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x+1) r p
    let U := T.filter fun q => q ≤ X ∧ ∃ v : ℕ, 5 ≤ v ∧
      (q+1 = 2^v ∨ ∃ p ∈ T, q+1 = 2^v*p ∧ (p+1).factorization 2 < v)
    W < U.card

/- Local tightness only for the indicated subset of positioned vertices.
One common W works at each fixed scale X for all sufficiently large l. -/
def H2 : Prop :=
  ∀ E : ℕ, ∃ W : ℕ, ∀ X : ℕ, ∃ L : ℕ, ∀ n l : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) →
    n.factorization 257 ≤ E → l.Prime → l ∣ padicValNat 2 n / 8 → L < l →
    let P := (n.primeFactors.erase 2).erase 257
    let F := (2^(8*l)+1)/257
    let T := P.filter fun p => ∃ r ∈ P, r ∣ F ∧
      Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x+1) r p
    let U := T.filter fun q => q ≤ X ∧ ∃ v : ℕ, 5 ≤ v ∧
      (q+1 = 2^v ∨ ∃ p ∈ T, q+1 = 2^v*p ∧ (p+1).factorization 2 < v)
    let oddSeven := fun q : ℕ => q % 24 = 7 ∧ ¬ 257 ∣ q + 1 ∧ Odd ((q + 1).factorization 2)
    let G := T.filter fun q => oddSeven q ∧ ∃ p ∈ T, q ∣ p + 1 ∧
      (¬ p ∣ F ∨ ∃ z ∈ T, z ≠ q ∧ oddSeven z ∧ z ∣ p + 1)
    (U ∩ G).card ≤ W

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3.H3 := by
  intro force thin E
  obtain ⟨W,hw⟩ := thin E
  obtain ⟨X,hx⟩ := force E (W + 2*(E+2))
  obtain ⟨L,hL⟩ := hw X
  refine ⟨2^(8*(X+L))+2,?_⟩
  intro n l hn hs ha heven hE hl hm
  let a := padicValNat 2 n
  let e := n.factorization 257
  let P := (n.primeFactors.erase 2).erase 257
  let F := (2^(8*l)+1)/257
  let T := P.filter fun p => ∃ r ∈ P, r ∣ F ∧
    Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x+1) r p
  let U := T.filter fun q => q ≤ X ∧ ∃ v : ℕ, 5 ≤ v ∧
      (q+1 = 2^v ∨ ∃ p ∈ T, q+1 = 2^v*p ∧ (p+1).factorization 2 < v)
  let oddSeven := fun q : ℕ => q % 24 = 7 ∧ ¬ 257 ∣ q + 1 ∧ Odd ((q + 1).factorization 2)
  let G := T.filter fun q => oddSeven q ∧ ∃ p ∈ T, q ∣ p + 1 ∧
    (¬ p ∣ F ∨ ∃ z ∈ T, z ≠ q ∧ oddSeven z ∧ z ∣ p + 1)
  change G.card ≤ _
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257 := by
    intro p hp
    obtain ⟨ne,h⟩ := mem_erase.mp hp
    obtain ⟨nt,h⟩ := mem_erase.mp h
    exact ⟨(Nat.mem_primeFactors.mp h).1,nt,ne⟩
  have le : l ≤ X+L := by
    by_contra! large
    have hz : Nat.Prime 257 := by norm_num
    have hPeq : P = (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ)) := by
      ext r
      simp only [P,mem_erase,mem_filter,mem_singleton]
      exact and_comm
    obtain ⟨hzn,simple⟩ := simple_of_unique_repeated hn.2.ne' hs
    obtain ⟨raw,bal⟩ := kernel_balance_one hn
      (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩) (by norm_num) simple
    rw [Nat.factorization_def n Nat.prime_two] at bal
    rw [← hPeq] at raw bal
    have high : W+2*(E+2) < U.card := hx a e l ha hE hm (by omega) P hP bal
    have low : (U ∩ G).card ≤ W := hL n l hn hs ha heven hE hl hm (by omega)
    obtain ⟨_, root, unique, _⟩ := facts raw (prime_dvd_prime_pow (e := e) hz) bal
    have nh := exclude_seed_multiple (P := P) ha
      (fun p hp h2 h257 => root p hp h2 (by simpa only [mem_singleton] using h257))
      (unique 3 Nat.prime_three (by decide) (by decide))
    have he : 0 < e := hz.factorization_pos_of_dvd hn.2.ne' hzn
    have ol : Odd l := by
      obtain ⟨s,hs'⟩ := hm
      exact (Nat.odd_mul.mp (show Odd (l*s) from ⟨a/16, by unfold a; omega⟩)).1
    have win := window_positions_odd hP bal he (seed_valuation ha nh) ol (U := U)
      (show U ⊆ T from filter_subset _ _)
    have full : (U.filter fun q => 4 ∣ q+1) = U := by
      apply filter_eq_self.mpr
      intro q hq
      obtain ⟨_,_,v,hv,eq⟩ := mem_filter.mp hq
      have dv : 4 ∣ 2^v := pow_dvd_pow 2 (by omega : 2 ≤ v)
      rcases eq with h|⟨p,_,h,_⟩
      · rwa [h]
      · rw [h]
        exact dvd_mul_of_dvd_left dv _
    change (U.filter fun q => 4 ∣ q+1).card ≤ (U ∩ G).card + 2*(e+2) at win
    rw [full] at win
    change e ≤ E at hE
    omega
  have b : F ≤ 2^(8*(X+L))+1 := (Nat.div_le_self _ _).trans
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 8 le)) 1)
  have fp : 0 < F := by
    have h := hl.two_le
    have pp := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ 8*l)
    exact Nat.div_pos (by norm_num at pp; omega) (by decide)
  apply (card_le_card (t := range (2^(8*(X+L))+2)) ?_).trans (card_range _).le
  intro q hq
  obtain ⟨hmq,r,_,hd,path⟩ := mem_filter.mp (mem_filter.mp hq).1
  have qr : q ≤ r := by
    clear hq hmq
    induction path with
    | refl => exact le_rfl
    | @tail y z _ edge ih =>
      have x := (hP _ edge.1).1.odd_of_ne_two (hP _ edge.1).2.1
      have y' := (hP _ edge.2.1).1.odd_of_ne_two (hP _ edge.2.1).2.1
      have := Nat.le_of_dvd (Nat.succ_pos _) edge.2.2
      obtain ⟨u,hu⟩ := x
      obtain ⟨v,hv⟩ := y'
      omega
  exact mem_range.mpr (by have := Nat.le_of_dvd fp hd; omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1
