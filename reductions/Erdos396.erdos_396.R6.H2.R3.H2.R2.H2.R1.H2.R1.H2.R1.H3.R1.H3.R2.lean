import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @JinhyeokYun
/-!
Extract the mean on the original scale via the sparse union of multiples
of closely spaced divisors. The input consists of upper bounds for two
different slopes. A fixed pair need not have zero limiting correlation.
-/
namespace OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2
open Finset Filter
open scoped Classical Topology

/-- A narrow interval with many dilations whose union of multiples is sparse. -/
def H1 : Prop := ∀ r : ℕ, 0 < r → ∀ δ : ℝ, 0 < δ →
    ∃ Q : ℕ, 0 < Q ∧ ∃ K : Finset ℕ,
    (∀ k ∈ K, Q ≤ k ∧ r*k ≤ (r+1)*Q) ∧ (Q:ℝ) ≤ 2*r*K.card ∧
    ∀ᶠ T : ℕ in atTop,
      (((range (Q*T)).filter fun n => ∃ k ∈ K, k ∣ n+1).card:ℝ) ≤ δ*((Q*T:ℕ):ℝ)

/-- A finite projection bound for every bounded real sequence. -/
def H2 : Prop := ∀ (r Q T : ℕ), 0 < r → 0 < Q → r ≤ T → ∀ (K : Finset ℕ),
    (∀ k ∈ K, Q ≤ k ∧ r*k ≤ (r+1)*Q) → (Q:ℝ) ≤ 2*r*K.card →
    ∀ C : ℝ, 0 ≤ C →
    2*(r:ℝ)^3*(1+16*C*r)*(((range (Q*T)).filter fun n => ∃ k ∈ K, k ∣ n+1).card:ℝ)
        ≤ ((Q*T:ℕ):ℝ) →
    ∀ f : ℕ → ℝ, (∀ t, |f t| ≤ 1) →
    let F := fun (k n : ℕ) => if k ∣ n+1 then f ((n+1)/k-1) else 0
    (∀ k ∈ K, ∀ l ∈ K, k ≠ l →
      ∑ n ∈ range (Q*T), F k n * F l n ≤ C*T*(Nat.gcd k l:ℝ)^2/(Q:ℝ)^2) →
    (r:ℝ)*|∑ t ∈ range T, f t| ≤ 3*T

/-- Only nearby unequal slopes are tested, with an allowance proportional
to their common-divisor square. On the common multiples the two arguments
are exactly the distinct dilations by l/g and k/g, where g is the gcd. Translating
by one extra step keeps every intercept strictly positive. -/
def H3 : Prop := ∀ L : ℕ, ∃ u : ℕ, L ≤ u ∧ ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
    ∀ A : Finset ℕ, ∃ h : ℕ, 0 < h ∧ ∃ C : ℝ, 0 < C ∧
    ∀ Q : ℕ, 0 < Q → ∀ k l : ℕ, k ≠ l →
      Q ≤ k → Q ≤ l → h*k ≤ (h+1)*Q → h*l ≤ (h+1)*Q →
      ∀ᶠ T : ℕ in atTop,
        let f := fun t : ℕ =>
          (if ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ t+2+a → p^u ≤ T
            then (1:ℝ) else 0) - d^A.card
        let F := fun (j n : ℕ) => if j ∣ n+1 then f ((n+1)/j-1) else 0
        ∑ n ∈ range (Q*T), F k n * F l n ≤ C*T*(Nat.gcd k l:ℝ)^2/(Q:ℝ)^2

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro sparse project slopes L
  obtain ⟨u,hu,d,hd,du,test⟩ := slopes L
  refine ⟨u,hu,d,hd,du,?_⟩
  intro A
  obtain ⟨h,hp,C,cp,pair⟩ := test A
  rw [Metric.tendsto_nhds]
  intro ε ep
  obtain ⟨s,es⟩ := exists_nat_gt (5/ε)
  let r := max h s
  have rh : h ≤ r := le_max_left _ _
  have rp := hp.trans_le rh
  have rb : 5/ε < (r:ℝ) := es.trans_le (by exact_mod_cast (le_max_right h s))
  let B := 2*(r:ℝ)^3*(1+16*C*r)
  have bp : 0 < B := by unfold B; positivity
  obtain ⟨Q,qp,K,kb,ks,small⟩ := sparse r rp (1/B) (by positivity)
  have narrow (k : ℕ) (hk : k ∈ K) : h*k ≤ (h+1)*Q := by
    obtain ⟨lk,uk⟩ := kb k hk
    nlinarith
  let f := fun T t : ℕ =>
    (if ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ t+1+a → p^u ≤ T
      then (1:ℝ) else 0) - d^A.card
  let F := fun T j n : ℕ => if j ∣ n+1 then f T ((n+1)/j-1+1) else 0
  have allpairs : ∀ᶠ T : ℕ in atTop, ∀ k ∈ K, ∀ l ∈ K, k ≠ l →
      ∑ n ∈ range (Q*T), F T k n * F T l n ≤ C*T*(Nat.gcd k l:ℝ)^2/(Q:ℝ)^2 := by
    refine (eventually_all_finset K).mpr fun k hk => (eventually_all_finset K).mpr fun l hl => ?_
    by_cases eq : k=l
    · exact Eventually.of_forall fun _ ne => (ne eq).elim
    · exact (pair Q qp k l eq (kb k hk).1 (kb l hl).1 (narrow k hk) (narrow l hl)).mono
        (fun T b _ => b)
  filter_upwards [small,allpairs,eventually_ge_atTop r] with T tiny off big
  have tp := rp.trans_le big
  have bnd (t : ℕ) : |f T t| ≤ 1 := by
    have p := pow_nonneg hd.le A.card
    have u' : d^A.card ≤ 1 := pow_le_one₀ hd.le du
    unfold f
    split <;> rw [abs_le] <;> constructor <;> linarith
  have support : B*(((range (Q*T)).filter fun n => ∃ k ∈ K, k ∣ n+1).card:ℝ)
        ≤ ((Q*T:ℕ):ℝ) := by
    apply (mul_le_mul_of_nonneg_left tiny bp.le).trans_eq
    field_simp
  have shifted := project r Q T rp qp big K kb ks C cp.le support
    (fun t => f T (t+1)) (fun t => bnd (t+1)) off
  have eq' : (∑ t ∈ range T, f T t) =
      (∑ t ∈ range T, f T (t+1)) + (f T 0 - f T T) := by
    have e := sum_range_succ' (f T) T
    rw [sum_range_succ] at e
    linarith
  have out : (r:ℝ)*|∑ t ∈ range T, f T t| ≤ 5*T := by
    rw [eq']
    apply (mul_le_mul_of_nonneg_left (abs_add_le ..) (by positivity : (0:ℝ) ≤ r)).trans
    have bound : |f T 0 - f T T| ≤ 2 := (abs_sub ..).trans (by linarith [bnd 0,bnd T])
    linarith only [shifted,mul_le_mul_of_nonneg_left bound (by positivity : (0:ℝ) ≤ r),
      show (r:ℝ) ≤ T by exact_mod_cast big]
  rw [Real.dist_eq]
  have eq : (∑ n ∈ range T, if ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ n+1+a → p^u ≤ T
       then (1:ℝ) else 0) / T - d^A.card = (∑ t ∈ range T, f T t)/T := by
    unfold f
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    field_simp
  rw [eq,abs_div,abs_of_pos (by positivity : (0:ℝ)<T),div_lt_iff₀ (by positivity : (0:ℝ)<T)]
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ r by positivity)
  exact out.trans_lt (by
    linarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ ep).mp rb) (by positivity : (0:ℝ)<T)])

end OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2
