import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1_H2_R1

-- Credit: @JinhyeokYun
/-!
After deleting any one unrestricted dyadic chain, allow a finite
set of states to predict the remaining high rises. Each state
chooses the next state and a dyadic affine rule. Predictions can
skip intermediate steps, and need not even follow forest edges.
The labels, multipliers and offsets may all depend on the instance.

It suffices to bound the number of positioned rises without such
a prediction. The first child proves that the unpredicted rises
are still locally unbounded, even with these extra choices.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1_H2_R1_H2_R1
open Finset Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3
  (exclude_seed_multiple seed_valuation)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3 (window_positions_odd)

def H1 : Prop :=
  ∀ E K W : ℕ, ∃ X : ℕ, ∀ a e l : ℕ, a % 16 = 8 → e ≤ E → l ∣ a/8 → X < l →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257) →
    (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*257^e*(∏ p ∈ P,p) →
    let F := (2^(8*l)+1)/257
    let T := P.filter fun p => ∃ r ∈ P, r ∣ F ∧
      Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x+1) r p
    let U := T.filter fun q => q ≤ X ∧ ∃ v : ℕ, 5 ≤ v ∧
      (q+1 = 2^v ∨ ∃ p ∈ T, q+1 = 2^v*p ∧ (p+1).factorization 2 < v)
    ∀ J ⊆ T, (∀ M Y : ℕ, let Q := J.filter fun q => M < q ∧ q ≤ Y
      Q = ∅ ∨ ∃ (N : ℕ) (p v : ℕ → ℕ), Q = (range (N+1)).image p ∧ StrictMono p ∧
        ∀ i < N, p (i+1)+1 = 2^(v i)*p i ∧ 1 ≤ v i) →
    ∀ (c : ℕ → Fin K) (f : Fin K → Fin K) (A B : Fin K → ℕ),
    let R := U \ J
    W < (R.filter fun q => ¬ ∃ p ∈ R, p < q ∧ c q = f (c p) ∧
      q + B (c p) = 2^(A (c p))*p ∧ 2^(A (c p)) ≤ q).card

/- Bound only the positioned exceptions to a chosen system of rules. -/
def H2 : Prop :=
  ∀ E : ℕ, ∃ K W : ℕ, ∀ X : ℕ, ∃ L : ℕ, ∀ n l : ℕ, Erdos1052.IsUnitaryPerfect n →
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
    ∃ J ⊆ T, (∀ M Y : ℕ, let Q := J.filter fun q => M < q ∧ q ≤ Y
      Q = ∅ ∨ ∃ (N : ℕ) (p v : ℕ → ℕ), Q = (range (N+1)).image p ∧ StrictMono p ∧
        ∀ i < N, p (i+1)+1 = 2^(v i)*p i ∧ 1 ≤ v i) ∧
    ∃ (c : ℕ → Fin K) (f : Fin K → Fin K) (A B : Fin K → ℕ),
    let R := U \ J
    ((R.filter fun q => ¬ ∃ p ∈ R, p < q ∧ c q = f (c p) ∧
      q + B (c p) = 2^(A (c p))*p ∧ 2^(A (c p)) ≤ q) ∩ G).card ≤ W

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1_H2_R1.H2 := by
  intro force thin E
  obtain ⟨K,W,hw⟩ := thin E
  obtain ⟨X,hx⟩ := force E K (W + 2*(E+2))
  obtain ⟨L,hL⟩ := hw X
  refine ⟨0, fun _ => ⟨X+L,?_⟩⟩
  intro n l hn hs ha heven hE hl hm large
  exfalso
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
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257 := by
    intro p hp
    obtain ⟨ne,h⟩ := mem_erase.mp hp
    obtain ⟨nt,h⟩ := mem_erase.mp h
    exact ⟨(Nat.mem_primeFactors.mp h).1,nt,ne⟩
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
  obtain ⟨J,sj,path,c,f,A,B,low⟩ := hL n l hn hs ha heven hE hl hm (by omega)
  let R := U \ J
  let D := R.filter fun q => ¬ ∃ p ∈ R, p < q ∧ c q = f (c p) ∧
      q + B (c p) = 2^(A (c p))*p ∧ 2^(A (c p)) ≤ q
  have high : W + 2*(E+2) < D.card :=
    hx a e l ha hE hm (by omega) P hP bal J sj path c f A B
  change (D ∩ G).card ≤ W at low
  obtain ⟨_, root, unique, _⟩ := facts raw (prime_dvd_prime_pow (e := e) hz) bal
  have nh := exclude_seed_multiple (P := P) ha
    (fun p hp h2 h257 => root p hp h2 (by simpa only [mem_singleton] using h257))
    (unique 3 Nat.prime_three (by decide) (by decide))
  have he : 0 < e := hz.factorization_pos_of_dvd hn.2.ne' hzn
  have ol : Odd l := by
    obtain ⟨s,hs'⟩ := hm
    exact (Nat.odd_mul.mp (show Odd (l*s) from ⟨a/16, by unfold a; omega⟩)).1
  have win := window_positions_odd hP bal he (seed_valuation ha nh) ol (U := D)
    (show D ⊆ T from (filter_subset _ _).trans (sdiff_subset.trans (filter_subset _ _)))
  have full : ((D).filter fun q => 4 ∣ q+1) = D := by
    apply filter_eq_self.mpr
    intro q hq
    obtain ⟨_,_,v,hv,eq⟩ := mem_filter.mp (mem_sdiff.mp (mem_filter.mp hq).1).1
    have dv : 4 ∣ 2^v := pow_dvd_pow 2 (by omega : 2 ≤ v)
    rcases eq with h|⟨p,_,h,_⟩
    · rwa [h]
    · rw [h]
      exact dvd_mul_of_dvd_left dv _
  change ((D).filter fun q => 4 ∣ q+1).card ≤ ((D) ∩ G).card + 2*(e+2) at win
  rw [full] at win
  change e ≤ E at hE
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1_H2_R1_H2_R1
