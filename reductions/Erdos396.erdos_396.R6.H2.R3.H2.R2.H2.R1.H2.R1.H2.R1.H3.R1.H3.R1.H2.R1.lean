import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @JinhyeokYun
/-!
Simultaneous large-prime exclusions via the Chinese remainder theorem.
All terms of complete modulus at most the sample length have a universal
main term depending only on the number of sites. Only longer moduli
require any information about the distribution of simultaneous roots.
-/
namespace OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
open Finset Filter
open scoped Classical Topology

/-- Uniform in the sample length for every fixed set of sites. -/
def H1 : Prop := ∀ (u q : ℕ), 0 < q → ∀ B : Finset ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T : ℕ in atTop,
      let E := fun B : Finset ℕ =>
        let P := (range (q*T + B.sup id + 1)).filter (fun p => p.Prime ∧ T < p^u)
        ∑ U ∈ P.powerset, (-1:ℝ)^U.card *
        (if (∏ p ∈ U, p) ≤ q*T then
           ((q*T:ℕ):ℝ) * (B.card:ℝ)^U.card / ((∏ p ∈ U, p : ℕ):ℝ)
         else
           (((range (∏ p ∈ U, p)).filter fun r => r < q*T ∧
                ∀ p ∈ U, ∃ b ∈ B, p ∣ r + 1 + b).card : ℝ))
      |(∑ n ∈ range (q*T), if ∀ b ∈ B, ∀ p : ℕ, p.Prime →
            p ∣ n + 1 + b → p^u ≤ T then (1:ℝ) else 0) - E B| ≤ ε*T

/-- One signed upper bound. For Q greater than the sample length only
the first q*T representatives among simultaneous roots modulo Q enter. -/
def H2 : Prop := ∀ L : ℕ, ∃ u : ℕ, L ≤ u ∧ ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
    ∀ (A : Finset ℕ) (N : ℕ), ∃ q : ℕ, N < q ∧
    ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, ∃ S : Finset ℕ, K ≤ S.card ∧
      (∀ s ∈ S, ∀ t ∈ S, s < t → s + A.sup id + N < t) ∧
      ∀ᶠ T : ℕ in atTop,
        let E := fun B : Finset ℕ =>
          let P := (range (q*T + B.sup id + 1)).filter (fun p => p.Prime ∧ T < p^u)
          ∑ U ∈ P.powerset, (-1:ℝ)^U.card *
          (if (∏ p ∈ U, p) ≤ q*T then
             ((q*T:ℕ):ℝ) * (B.card:ℝ)^U.card / ((∏ p ∈ U, p : ℕ):ℝ)
           else
             (((range (∏ p ∈ U, p)).filter fun r => r < q*T ∧
                  ∀ p ∈ U, ∃ b ∈ B, p ∣ r + 1 + b).card : ℝ))
        let B := fun s : ℕ => A.image (fun a => q*(s+1+a)-1)
        let b := d^A.card
        (∑ s ∈ S, ∑ t ∈ S.erase s,
           (E (B s ∪ B t) - b * E (B s) - b * E (B t) + b^2 * ((q*T:ℕ):ℝ))) ≤
          ε * q * T * (S.card:ℝ)^2

set_option maxHeartbeats 1250000 in
theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro est pair L
  obtain ⟨u,hu,d,hd,du,h⟩ := pair L
  refine ⟨u,hu,d,hd,du,?_⟩
  intro A N
  obtain ⟨q,hq,test⟩ := h A N
  refine ⟨q,hq,?_⟩
  intro ε he K
  obtain ⟨S,ks,sep,pairs⟩ := test (ε/2) (by positivity) K
  refine ⟨S,ks,sep,?_⟩
  have qp : 0 < q := by omega
  let B := fun s : ℕ => A.image (fun a => q*(s+1+a)-1)
  let b := d^A.card
  have bp : 0 ≤ b := pow_nonneg hd.le _
  have bu : b ≤ 1 := pow_le_one₀ hd.le du
  let C := (S.image B) ∪ ((S ×ˢ S).image fun z => B z.1 ∪ B z.2)
  let e := ε * (q:ℝ) / 6
  have ep : 0 < e := by unfold e; positivity
  let E := fun (T : ℕ) (B : Finset ℕ) =>
        let P := (range (q*T + B.sup id + 1)).filter (fun p => p.Prime ∧ T < p^u)
        ∑ U ∈ P.powerset, (-1:ℝ)^U.card *
        (if (∏ p ∈ U, p) ≤ q*T then
           ((q*T:ℕ):ℝ) * (B.card:ℝ)^U.card / ((∏ p ∈ U, p : ℕ):ℝ)
         else
           (((range (∏ p ∈ U, p)).filter fun r => r < q*T ∧
                ∀ p ∈ U, ∃ b ∈ B, p ∣ r + 1 + b).card : ℝ))
  let J := fun (T : ℕ) (V : Finset ℕ) (n : ℕ) =>
    if ∀ a ∈ V, ∀ p : ℕ, p.Prime → p ∣ n+1+a → p^u ≤ T then (1:ℝ) else 0
  let F := fun (T : ℕ) (V : Finset ℕ) => ∑ n ∈ range (q*T), J T V n
  have all : ∀ᶠ T : ℕ in atTop, ∀ V ∈ C, |F T V - E T V| ≤ e*T := by
    exact (eventually_all_finset C).mpr fun V _ => est u q qp V e ep
  filter_upwards [pairs,all] with T pair err
  let f := fun n : ℕ =>
    (if ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ n+q*(1+a) → p^u ≤ T then (1:ℝ) else 0) - b
  let G := fun s t : ℕ =>
    E T (B s ∪ B t) - b * E T (B s) - b * E T (B t) + b^2 * ((q*T:ℕ):ℝ)
  change (∑ s ∈ S, ∑ t ∈ S.erase s, G s t) ≤ ε/2 * q * T * (S.card:ℝ)^2 at pair
  change (∑ s ∈ S, ∑ t ∈ S.erase s, ∑ n ∈ range (q*T), f (n+q*s)*f (n+q*t)) ≤ _
  have eq (s n : ℕ) : f (n+q*s) = J T (B s) n - b := by
    have iff : (∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ n+q*s+q*(1+a) → p^u ≤ T) ↔
        ∀ a ∈ B s, ∀ p : ℕ, p.Prime → p ∣ n+1+a → p^u ≤ T := by
      have ar (a : ℕ) : n+1+(q*(s+1+a)-1) = n+q*s+q*(1+a) := by
        have pos : 0 < q*(s+1+a) := by positivity
        rw [show q*(s+1+a)=q*s+q*(1+a) by ring] at pos ⊢
        omega
      simp only [B,forall_mem_image,ar]
    exact congrArg (fun x : ℝ => x-b) (if_congr iff rfl rfl)
  have both (s t n : ℕ) : J T (B s ∪ B t) n = J T (B s) n * J T (B t) n := by
    simp only [J,forall_mem_union]
    exact (by
      have h (P Q : Prop) [Decidable P] [Decidable Q] :
          (if P ∧ Q then (1:ℝ) else 0) = (if P then (1:ℝ) else 0)*(if Q then (1:ℝ) else 0) := by
        by_cases hp : P <;> simp [hp]
      exact h _ _)
  have low (s : ℕ) (hs : s ∈ S) : b*(E T (B s) - F T (B s)) ≤ e*T := by
    have h1 := (abs_le.mp (err (B s) (mem_union_left _ (mem_image_of_mem B hs)))).1
    exact (mul_le_mul_of_nonneg_left (by linarith only [h1] : E T (B s) - F T (B s) ≤ e*T) bp).trans
      (mul_le_of_le_one_left (by positivity) bu)
  have one (s t : ℕ) (hs : s ∈ S) (ht : t ∈ S.erase s) :
      (∑ n ∈ range (q*T), f (n+q*s)*f (n+q*t)) ≤ G s t + 3*(e*T) := by
    have tm := (mem_erase.mp ht).2
    have haveB : B s ∪ B t ∈ C := by
      refine mem_union_right _ ?_
      exact mem_image.mpr ⟨(s,t),mem_product.mpr ⟨hs,tm⟩,rfl⟩
    have high := (abs_le.mp (err (B s ∪ B t) haveB)).2
    have expand (n : ℕ) : f (n+q*s)*f (n+q*t) =
        J T (B s ∪ B t) n - b*J T (B s) n - b*J T (B t) n + b^2 := by
      rw [eq,eq,both]
      ring
    simp only [expand,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul]
    unfold G
    have e1 := low s hs
    have e2 := low t tm
    unfold F at high e1 e2
    have algebra (x y z X Y Z a b v : ℝ) (a1 : x-X ≤ v)
        (a2 : b*(Y-y) ≤ v) (a3 : b*(Z-z) ≤ v) :
        x-b*y-b*z+b^2*a ≤ X-b*Y-b*Z+b^2*a +3*v := by linarith
    rw [mul_comm ((q*T:ℕ):ℝ) (b^2)]
    exact algebra _ _ _ _ _ _ _ _ _ high e1 e2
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

end OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
