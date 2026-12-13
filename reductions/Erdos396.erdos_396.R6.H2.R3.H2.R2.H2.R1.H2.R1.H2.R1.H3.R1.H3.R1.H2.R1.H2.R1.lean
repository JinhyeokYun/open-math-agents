import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @JinhyeokYun
/-!
A long CRT period has at most one site carrying all but a square-root
product of the selected prime factors. Average that part with one
distinguished site at a time. The remaining signed condition tests
initial roots only for products spread across the sites.
-/
namespace OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
open Finset Filter
open scoped Classical Topology

/-- Exact separation on actual rows, with no probabilistic hypothesis. -/
def H1 : Prop := ∀ (X : ℕ) (B U : Finset ℕ),
  let Q := fun S : Finset ℕ => ∏ p ∈ S, p
  let hit := fun (U : Finset ℕ) (r : ℕ) => ∀ p ∈ U, ∃ b ∈ B, p ∣ r+1+b
  let deep := fun U : Finset ℕ =>
        (((range X).filter fun r => hit U r ∧
          ∀ b ∈ B, ¬ Q (U \ U.filter (fun p => p ∣ r+1+b))^2 ≤ X).card : ℝ)
  let live := fun (b : ℕ) (U : Finset ℕ) =>
        ∑ V ∈ U.powerset, if Q (U \ V)^2 ≤ X then
          (((range X).filter fun r => Q V ∣ r+1+b ∧
            ∀ p ∈ U \ V, ∃ c ∈ B, c ≠ b ∧ p ∣ r+1+c).card : ℝ)
        else 0
  X < Q U → (∀ p ∈ U, Nat.Prime p) → (∀ p ∈ U, ∀ b ∈ B, b < p) →
  (((range (Q U)).filter fun r => r < X ∧ hit U r).card : ℝ) =
    deep U + ∑ b ∈ B, live b U

/-- One distinguished site. No sign cancellation across orders, pattern
pairs, or choices of site is used in this estimate. -/
def H2 : Prop := ∀ (u q : ℕ), 0 < q → ∀ B : Finset ℕ, ∀ b ∈ B,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
      let X := q*T
      let P := (range (q*T + B.sup id + 1)).filter fun p => p.Prime ∧ T < p^u
      let Q := fun S : Finset ℕ => ∏ p ∈ S, p
      let live := fun (b : ℕ) (U : Finset ℕ) =>
        ∑ V ∈ U.powerset, if Q (U \ V)^2 ≤ X then
          (((range X).filter fun r => Q V ∣ r+1+b ∧
            ∀ p ∈ U \ V, ∃ c ∈ B, c ≠ b ∧ p ∣ r+1+c).card : ℝ)
        else 0
      let pred := fun U : Finset ℕ =>
        ∑ V ∈ U.powerset, if Q (U \ V)^2 ≤ X ∧ Q V ≤ X then
          (X:ℝ) * ((B.card-1:ℕ):ℝ)^(U \ V).card / Q U
        else 0
      let err := fun (b : ℕ) (U : Finset ℕ) =>
        if Q U ≤ X then 0 else live b U - pred U
      ∑ l ∈ range (P.card+1), |∑ U ∈ P.powerset with U.card = l, err b U| ≤ ε*T

/-- In the remaining signed estimate only initial roots whose outside
product exceeds the square-root threshold at every site are counted. -/
def H3 : Prop := ∀ L : ℕ, ∃ u : ℕ, L ≤ u ∧ ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
    ∀ (A : Finset ℕ) (N : ℕ), ∃ q : ℕ, N < q ∧
    ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, ∃ S : Finset ℕ, K ≤ S.card ∧
      (∀ s ∈ S, ∀ t ∈ S, s < t → s + A.sup id + N < t) ∧
      ∀ᶠ T : ℕ in atTop,
        let E := fun B : Finset ℕ =>
          let X := q*T
          let P := (range (q*T + B.sup id + 1)).filter fun p => p.Prime ∧ T < p^u
          let Q := fun S : Finset ℕ => ∏ p ∈ S, p
          let hit := fun (U : Finset ℕ) (r : ℕ) => ∀ p ∈ U, ∃ b ∈ B, p ∣ r+1+b
          let deep := fun U : Finset ℕ =>
            (((range X).filter fun r => hit U r ∧
              ∀ b ∈ B, ¬ Q (U \ U.filter (fun p => p ∣ r+1+b))^2 ≤ X).card : ℝ)
          let pred := fun U : Finset ℕ =>
            ∑ V ∈ U.powerset, if Q (U \ V)^2 ≤ X ∧ Q V ≤ X then
              (X:ℝ) * ((B.card-1:ℕ):ℝ)^(U \ V).card / Q U
            else 0
          let new := fun U : Finset ℕ =>
            if Q U ≤ X then (X:ℝ) * (B.card:ℝ)^U.card / Q U
            else deep U + B.card * pred U
          ∑ U ∈ P.powerset, (-1:ℝ)^U.card * new U
        let B := fun s : ℕ => A.image (fun a => q*(s+1+a)-1)
        let b := d^A.card
        (∑ s ∈ S, ∑ t ∈ S.erase s,
           (E (B s ∪ B t) - b * E (B s) - b * E (B t) + b^2 * ((q*T:ℕ):ℝ))) ≤
          ε * q * T * (S.card:ℝ)^2

theorem ordered_charge (P B : Finset ℕ) (old new : Finset ℕ → ℝ)
    (err : ℕ → Finset ℕ → ℝ) (e : ℝ)
    (h : ∀ U ∈ P.powerset, old U - new U = ∑ b ∈ B, err b U)
    (bound : ∀ b ∈ B,
      ∑ l ∈ range (P.card+1), |∑ U ∈ P.powerset with U.card = l, err b U| ≤ e) :
    |(∑ U ∈ P.powerset, (-1:ℝ)^U.card * old U) -
      ∑ U ∈ P.powerset, (-1:ℝ)^U.card * new U| ≤ B.card * e := by
  have ord : ∀ U ∈ P.powerset, U.card ∈ range (P.card+1) := fun _ m =>
    mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp m)))
  have sep (b : ℕ) (l : ℕ) :
      (∑ U ∈ P.powerset with U.card = l, (-1:ℝ)^U.card * err b U) =
      (-1:ℝ)^l * (∑ U ∈ P.powerset with U.card = l, err b U) := by
    rw [mul_sum]
    exact sum_congr rfl fun U hm => by rw [(mem_filter.mp hm).2]
  have el (b : ℕ) (hb : b ∈ B) :
      |∑ U ∈ P.powerset, (-1:ℝ)^U.card * err b U| ≤ e := by
    rw [← sum_fiberwise_of_maps_to ord]
    simp_rw [sep]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using bound b hb
  have decomp :
      ((∑ U ∈ P.powerset, (-1:ℝ)^U.card * old U) -
        ∑ U ∈ P.powerset, (-1:ℝ)^U.card * new U) =
      ∑ b ∈ B, ∑ U ∈ P.powerset, (-1:ℝ)^U.card * err b U := by
    rw [← sum_sub_distrib,sum_comm (s:=B)]
    refine sum_congr rfl fun U hm => ?_
    rw [← mul_sub,h U hm,mul_sum]
  rw [decomp]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum el).trans
    (le_of_eq (by rw [sum_const,nsmul_eq_mul])))

theorem swap {A : Finset ℕ} {N q : ℕ} {d : ℝ} {F G : ℕ → Finset ℕ → ℝ}
    (hq : 0 < q) (hd : 0 < d) (du : d ≤ 1)
    (est : ∀ B : Finset ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop, |F T B - G T B| ≤ ε*T)
    (upper : 
    ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, ∃ S : Finset ℕ, K ≤ S.card ∧
      (∀ s ∈ S, ∀ t ∈ S, s < t → s + A.sup id + N < t) ∧
      ∀ᶠ T : ℕ in atTop,
        let E := G T
        let B := fun s : ℕ => A.image (fun a => q*(s+1+a)-1)
        let b := d^A.card
        (∑ s ∈ S, ∑ t ∈ S.erase s,
           (E (B s ∪ B t) - b * E (B s) - b * E (B t) + b^2 * ((q*T:ℕ):ℝ))) ≤
          ε * q * T * (S.card:ℝ)^2) : 
    ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, ∃ S : Finset ℕ, K ≤ S.card ∧
      (∀ s ∈ S, ∀ t ∈ S, s < t → s + A.sup id + N < t) ∧
      ∀ᶠ T : ℕ in atTop,
        let E := F T
        let B := fun s : ℕ => A.image (fun a => q*(s+1+a)-1)
        let b := d^A.card
        (∑ s ∈ S, ∑ t ∈ S.erase s,
           (E (B s ∪ B t) - b * E (B s) - b * E (B t) + b^2 * ((q*T:ℕ):ℝ))) ≤
          ε * q * T * (S.card:ℝ)^2 := by
  intro ε he K
  obtain ⟨S,ks,sep,pairs⟩ := upper (ε/2) (by positivity) K
  refine ⟨S,ks,sep,?_⟩
  let B := fun s : ℕ => A.image (fun a => q*(s+1+a)-1)
  let b := d^A.card
  have bp : 0 ≤ b := pow_nonneg hd.le _
  have bu : b ≤ 1 := pow_le_one₀ hd.le du
  let C := (S.image B) ∪ ((S ×ˢ S).image fun z => B z.1 ∪ B z.2)
  let e := ε * (q:ℝ) / 6
  have ep : 0 < e := by unfold e; positivity
  have all : ∀ᶠ T : ℕ in atTop, ∀ V ∈ C, |F T V - G T V| ≤ e*T :=
    (eventually_all_finset C).mpr fun V _ => est V e ep
  filter_upwards [pairs,all] with T pair err
  let P := fun (H : ℕ → Finset ℕ → ℝ) (s t : ℕ) =>
    H T (B s ∪ B t) - b * H T (B s) - b * H T (B t) + b^2 * ((q*T:ℕ):ℝ)
  change (∑ s ∈ S, ∑ t ∈ S.erase s, P G s t) ≤ ε/2 * q * T * (S.card:ℝ)^2 at pair
  change (∑ s ∈ S, ∑ t ∈ S.erase s, P F s t) ≤ ε * q * T * (S.card:ℝ)^2
  have low (s : ℕ) (hs : s ∈ S) : b*(G T (B s) - F T (B s)) ≤ e*T := by
    have h := (abs_le.mp (err (B s) (mem_union_left _ (mem_image_of_mem B hs)))).1
    exact (mul_le_mul_of_nonneg_left (by linarith only [h] : G T (B s) - F T (B s) ≤ e*T) bp).trans
      (mul_le_of_le_one_left (by positivity) bu)
  have one (s t : ℕ) (hs : s ∈ S) (ht : t ∈ S.erase s) :
      P F s t ≤ P G s t + 3*(e*T) := by
    have tm := (mem_erase.mp ht).2
    have hB : B s ∪ B t ∈ C := by
      refine mem_union_right _ ?_
      exact mem_image.mpr ⟨(s,t),mem_product.mpr ⟨hs,tm⟩,rfl⟩
    have high := (abs_le.mp (err (B s ∪ B t) hB)).2
    unfold P
    linarith only [high, low s hs, low t tm]
  have cost : ∑ s ∈ S, ∑ _t ∈ S.erase s, 3*(e*T) ≤
      ε/2*q*T*(S.card:ℝ)^2 := by
    calc
      _ ≤ ∑ _s ∈ S, ∑ _t ∈ S, 3*(e*T) := by
        apply sum_le_sum
        intro s _
        exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
      _ = _ := by simp only [sum_const,nsmul_eq_mul]; unfold e; ring
  apply le_trans (sum_le_sum (s:=S) (fun s hs =>
      sum_le_sum (s:=S.erase s) (fun t ht => one s t hs ht)))
  simp only [sum_add_distrib]
  exact (add_le_add pair cost).trans (le_of_eq (by ring))

set_option maxHeartbeats 2200000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro split estimate deepBound L
  obtain ⟨u,hu,d,hd,du,allPatterns⟩ := deepBound L
  refine ⟨u,hu,d,hd,du,?_⟩
  intro A N
  obtain ⟨q,hq,upper⟩ := allPatterns A N
  refine ⟨q,hq,?_⟩
  have pos : 0 < q := by omega
  let F := fun (T : ℕ) (B : Finset ℕ) =>
      let X := q*T
      let P := (range (q*T + B.sup id + 1)).filter fun p => p.Prime ∧ T < p^u
      let Q := fun S : Finset ℕ => ∏ p ∈ S, p
      let hit := fun (U : Finset ℕ) (r : ℕ) => ∀ p ∈ U, ∃ b ∈ B, p ∣ r+1+b
      let old := fun U : Finset ℕ =>
        if Q U ≤ X then (X:ℝ) * (B.card:ℝ)^U.card / Q U else
          (((range (Q U)).filter fun r => r < X ∧ hit U r).card : ℝ)
      ∑ U ∈ P.powerset, (-1:ℝ)^U.card * old U
  let G := fun (T : ℕ) (B : Finset ℕ) =>
      let X := q*T
      let P := (range (q*T + B.sup id + 1)).filter fun p => p.Prime ∧ T < p^u
      let Q := fun S : Finset ℕ => ∏ p ∈ S, p
      let hit := fun (U : Finset ℕ) (r : ℕ) => ∀ p ∈ U, ∃ b ∈ B, p ∣ r+1+b
      let deep := fun U : Finset ℕ =>
        (((range X).filter fun r => hit U r ∧
          ∀ b ∈ B, ¬ Q (U \ U.filter (fun p => p ∣ r+1+b))^2 ≤ X).card : ℝ)
      let pred := fun U : Finset ℕ =>
        ∑ V ∈ U.powerset, if Q (U \ V)^2 ≤ X ∧ Q V ≤ X then
          (X:ℝ) * ((B.card-1:ℕ):ℝ)^(U \ V).card / Q U
        else 0
      let new := fun U : Finset ℕ =>
        if Q U ≤ X then (X:ℝ) * (B.card:ℝ)^U.card / Q U
        else deep U + B.card * pred U
      ∑ U ∈ P.powerset, (-1:ℝ)^U.card * new U
  refine swap (A:=A) (N:=N) (F:=F) (G:=G) pos hd du ?_ upper
  intro B ε he
  let e := ε / ((B.card:ℝ)+1)
  have ep : 0 < e := by unfold e; positivity
  have estimates := (eventually_all_finset B).mpr (fun b hb => estimate u q pos B b hb e ep)
  filter_upwards [estimates,eventually_ge_atTop ((B.sup id)^u)] with T estimates hlarge
  let X := q*T
  let P := (range (q*T + B.sup id + 1)).filter fun p => p.Prime ∧ T < p^u
  let Q := fun S : Finset ℕ => ∏ p ∈ S, p
  let hit := fun (U : Finset ℕ) (r : ℕ) => ∀ p ∈ U, ∃ b ∈ B, p ∣ r+1+b
  let deep := fun U : Finset ℕ =>
        (((range X).filter fun r => hit U r ∧
          ∀ b ∈ B, ¬ Q (U \ U.filter (fun p => p ∣ r+1+b))^2 ≤ X).card : ℝ)
  let live := fun (b : ℕ) (U : Finset ℕ) =>
        ∑ V ∈ U.powerset, if Q (U \ V)^2 ≤ X then
          (((range X).filter fun r => Q V ∣ r+1+b ∧
            ∀ p ∈ U \ V, ∃ c ∈ B, c ≠ b ∧ p ∣ r+1+c).card : ℝ)
        else 0
  let pred := fun U : Finset ℕ =>
        ∑ V ∈ U.powerset, if Q (U \ V)^2 ≤ X ∧ Q V ≤ X then
          (X:ℝ) * ((B.card-1:ℕ):ℝ)^(U \ V).card / Q U
        else 0
  let old := fun U : Finset ℕ =>
        if Q U ≤ X then (X:ℝ) * (B.card:ℝ)^U.card / Q U else
          (((range (Q U)).filter fun r => r < X ∧ hit U r).card : ℝ)
  let new := fun U : Finset ℕ =>
        if Q U ≤ X then (X:ℝ) * (B.card:ℝ)^U.card / Q U
        else deep U + B.card * pred U
  let err := fun (b : ℕ) (U : Finset ℕ) =>
        if Q U ≤ X then 0 else live b U - pred U
  have step (U : Finset ℕ) (mem : U ∈ P.powerset) :
      old U - new U = ∑ b ∈ B, err b U := by
    by_cases small : Q U ≤ X
    · simp [old,new,err,small]
    have pri (p : ℕ) (hp : p ∈ U) : p.Prime ∧ T < p^u :=
      (mem_filter.mp (mem_powerset.mp mem hp)).2
    have sep (p : ℕ) (hp : p ∈ U) (b : ℕ) (hb : b ∈ B) : b < p := by
      by_contra! le
      have bs : b ≤ B.sup id := le_sup (f:=id) hb
      exact (pri p hp).2.not_ge ((Nat.pow_le_pow_left (le.trans bs) u).trans hlarge)
    have h :
        (((range (Q U)).filter fun r => r < X ∧ hit U r).card : ℝ) =
        deep U + ∑ b ∈ B, live b U :=
      split X B U (lt_of_not_ge small) (fun p hp => (pri p hp).1) sep
    simp only [old,new,err,if_neg small]
    rw [h,sum_sub_distrib,sum_const,nsmul_eq_mul]
    ring
  have bd (b : ℕ) (hb : b ∈ B) :
      ∑ l ∈ range (P.card+1), |∑ U ∈ P.powerset with U.card = l, err b U| ≤ e*T :=
    estimates b hb
  refine (ordered_charge P B old new err (e*T) step bd).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    (B.card:ℝ)*e ≤ ((B.card:ℝ)+1)*e :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ep.le
    _ = ε := mul_div_cancel₀ _ (by positivity)

end OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
