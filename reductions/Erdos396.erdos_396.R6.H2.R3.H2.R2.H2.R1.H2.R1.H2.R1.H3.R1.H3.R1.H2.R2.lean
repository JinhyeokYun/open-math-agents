import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @JinhyeokYun
/-
Remove the single-site contribution and the contribution of small
products from signed, separated correlations. The number of failures
beyond the first has inclusion-exclusion support on at least two sites.
-/
namespace OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R2
open Finset Filter
open scoped Classical Topology

/-- A finite bound with arbitrary weights W and arbitrary translates.
The first two energies measure the excess beyond a single failed site. -/
def H1 : Prop := ∀ (u q T : ℕ) (A S : Finset ℕ) (b c : ℝ) (W : ℕ → ℝ),
  let good := fun m : ℕ => ∀ p : ℕ, p.Prime → p ∣ m → p^u ≤ T
  let f := fun n : ℕ =>
    (if ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ n+q*(1+a) → p^u ≤ T then (1:ℝ) else 0) - b
  let r := fun n : ℕ =>
    max (((A.filter fun a => ¬ good (n+q*(1+a))).card : ℝ) - 1) 0 +
      1 + (A.card:ℝ)*(c-1) - b
  let g := fun (a n : ℕ) => (if good (n+q*(1+a)) then (1:ℝ) else 0) - c
  (∑ s ∈ S, ∑ t ∈ S.erase s, ∑ n ∈ range (q*T), f (n+q*s) * f (n+q*t)) ≤
    4 * (∑ n ∈ range (q*T), (∑ s ∈ S, (r (n+q*s) - W (n+q*s)))^2) +
    4 * (∑ n ∈ range (q*T), (∑ s ∈ S, W (n+q*s))^2) +
    2 * (A.card:ℝ) * (∑ a ∈ A, ∑ n ∈ range (q*T), (∑ s ∈ S, g a (n+q*s))^2)

/-- Ordinary short averages at one site, on each fixed progression.
First T grows with the block length M fixed, then M grows. -/
def H2 : Prop := ∀ (u q D : ℕ), 0 < q → 0 < D → ∀ A : Finset ℕ,
  ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop, ∀ᶠ T : ℕ in atTop,
    let S := (range M).image fun i => D*i
    let good := fun m : ℕ => ∀ p : ℕ, p.Prime → p ∣ m → p^u ≤ T
    let c := (∑ n ∈ range T, if good (n+1) then (1:ℝ) else 0) / T
    let g := fun (a n : ℕ) => (if good (n+q*(1+a)) then (1:ℝ) else 0) - c
    (∑ a ∈ A, ∑ n ∈ range (q*T), (∑ s ∈ S, g a (n+q*s))^2) ≤ ε * (q*T:ℕ) * (S.card:ℝ)^2

/-- Small products on two or more sites. Their pair contributions
on distinct copies have product of moduli at most q*T. -/
def H3 : Prop := ∀ (u q : ℕ), 0 < q → ∀ (A : Finset ℕ) (D : ℕ), A.sup id < D →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop, ∀ᶠ T : ℕ in atTop,
    let S := (range M).image fun i => D*i
    let P := (range (q*T+1)).filter fun p => p.Prime ∧ T < p^u
    let L := P.powerset.filter fun U => 2 ≤ U.card ∧ (∏ p ∈ U, p)^2 ≤ q*T
    let W := fun n : ℕ =>
      ∑ U ∈ L, (-1:ℝ)^U.card *
        ((if (∀ p ∈ U, ∃ a ∈ A, p ∣ n+q*(1+a)) ∧
              ¬(∃ a ∈ A, ∀ p ∈ U, p ∣ n+q*(1+a)) then (1:ℝ) else 0)
          - ((A.card:ℝ)^U.card-A.card) / (∏ p ∈ U, p : ℕ))
    (∑ n ∈ range (q*T), (∑ s ∈ S, W (n+q*s))^2) ≤ ε * (q*T:ℕ) * (S.card:ℝ)^2

/-- Remaining energy. Each copy has had every term supported at one
site and the explicit square-root range of the other terms removed.
The dilation q and the block spacing D are fixed before either limit. -/
def H4 : Prop := ∀ L : ℕ, ∃ u : ℕ, L ≤ u ∧ ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
  ∀ (A : Finset ℕ) (N : ℕ), ∃ q : ℕ, N < q ∧ ∃ D : ℕ, A.sup id + N < D ∧
    ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, ∃ M : ℕ, K ≤ M ∧
      ∀ᶠ T : ℕ in atTop,
        let S := (range M).image fun i => D*i
        let good := fun m : ℕ => ∀ p : ℕ, p.Prime → p ∣ m → p^u ≤ T
        let b := d^A.card
        let c := (∑ n ∈ range T, if good (n+1) then (1:ℝ) else 0) / T
        let r := fun n : ℕ =>
          max ((((A.filter fun a => ¬ good (n+q*(1+a))).card : ℝ)) - 1) 0 +
            1 + (A.card:ℝ)*(c-1) - b
        let P := (range (q*T+1)).filter fun p => p.Prime ∧ T < p^u
        let L := P.powerset.filter fun U => 2 ≤ U.card ∧ (∏ p ∈ U, p)^2 ≤ q*T
        let W := fun n : ℕ =>
          ∑ U ∈ L, (-1:ℝ)^U.card *
            ((if (∀ p ∈ U, ∃ a ∈ A, p ∣ n+q*(1+a)) ∧
                  ¬(∃ a ∈ A, ∀ p ∈ U, p ∣ n+q*(1+a)) then (1:ℝ) else 0)
              - ((A.card:ℝ)^U.card-A.card) / (∏ p ∈ U, p : ℕ))
        (∑ n ∈ range (q*T), (∑ s ∈ S, (r (n+q*s) - W (n+q*s)))^2) ≤ ε * (q*T:ℕ) * (S.card:ℝ)^2

set_option maxHeartbeats 2500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro finite one light high L
  obtain ⟨u,hu,d,hd,du,allA⟩ := high L
  refine ⟨u,hu,d,hd,du,?_⟩
  intro A N
  obtain ⟨q,hq,D,hD,allBounds⟩ := allA A N
  refine ⟨q,hq,?_⟩
  intro ε he K
  have qp : 0 < q := by omega
  have dp : 0 < D := by omega
  let δ := ε / (8+2*(A.card:ℝ))
  have ep : 0 < δ := by unfold δ; positivity
  have both := (one u q D qp dp A δ ep).and (light u q qp A D (by omega) δ ep)
  obtain ⟨J,hJ⟩ := eventually_atTop.1 both
  obtain ⟨M,big,rem⟩ := allBounds δ ep (max K J)
  have pair := hJ M (by omega)
  let S := (range M).image fun i => D*i
  have cs : S.card = M := by
    unfold S
    rw [card_image_of_injective _ (fun i j hij => Nat.eq_of_mul_eq_mul_left dp hij),card_range]
  have gaps : ∀ s ∈ S, ∀ t ∈ S, s < t → s + A.sup id + N < t := by
    intro s hs t ht st
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    have ij : i < j := by
      by_contra! ge
      exact st.not_ge (Nat.mul_le_mul_left _ ge)
    have m := Nat.mul_le_mul_left D (Nat.succ_le_of_lt ij)
    rw [Nat.mul_succ] at m
    omega
  refine ⟨S,by omega,gaps,?_⟩
  filter_upwards [pair.1,pair.2,rem] with T h1 h2 h3
  let good := fun m : ℕ => ∀ p : ℕ, p.Prime → p ∣ m → p^u ≤ T
  let b := d^A.card
  let c := (∑ n ∈ range T, if good (n+1) then (1:ℝ) else 0) / T
  let r := fun n : ℕ =>
    max ((((A.filter fun a => ¬ good (n+q*(1+a))).card : ℝ)) - 1) 0 +
      1 + (A.card:ℝ)*(c-1) - b
  let g := fun (a n : ℕ) => (if good (n+q*(1+a)) then (1:ℝ) else 0) - c
  let P := (range (q*T+1)).filter fun p => p.Prime ∧ T < p^u
  let L := P.powerset.filter fun U => 2 ≤ U.card ∧ (∏ p ∈ U, p)^2 ≤ q*T
  let W := fun n : ℕ =>
    ∑ U ∈ L, (-1:ℝ)^U.card *
      ((if (∀ p ∈ U, ∃ a ∈ A, p ∣ n+q*(1+a)) ∧
            ¬(∃ a ∈ A, ∀ p ∈ U, p ∣ n+q*(1+a)) then (1:ℝ) else 0)
        - ((A.card:ℝ)^U.card-A.card) / (∏ p ∈ U, p : ℕ))
  let X := ((q*T:ℕ):ℝ)
  have z1 : (∑ a ∈ A, ∑ n ∈ range (q*T), (∑ s ∈ S, g a (n+q*s))^2) ≤ δ*X*(S.card:ℝ)^2 := h1
  have z2 : (∑ n ∈ range (q*T), (∑ s ∈ S, W (n+q*s))^2) ≤ δ*X*(S.card:ℝ)^2 := h2
  have z3 : (∑ n ∈ range (q*T), (∑ s ∈ S, (r (n+q*s) - W (n+q*s)))^2) ≤ δ*X*(S.card:ℝ)^2 := h3
  have mix : 4*(δ*X*(S.card:ℝ)^2) + 4*(δ*X*(S.card:ℝ)^2)
      + 2*(A.card:ℝ)*(δ*X*(S.card:ℝ)^2) =
        ε * q * T * (S.card:ℝ)^2 := by
    unfold X δ
    rw [Nat.cast_mul]
    field_simp
    ring
  have final := finite u q T A S b c W
  refine final.trans ?_
  exact le_trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left z3 (by norm_num : (0:ℝ) ≤ 4))
      (mul_le_mul_of_nonneg_left z2 (by norm_num : (0:ℝ) ≤ 4)))
    (mul_le_mul_of_nonneg_left z1 (by positivity : (0:ℝ) ≤ 2*A.card))) mix.le

end OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R2
