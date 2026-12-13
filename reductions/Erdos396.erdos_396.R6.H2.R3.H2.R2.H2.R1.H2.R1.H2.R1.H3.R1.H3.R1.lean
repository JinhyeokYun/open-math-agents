import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @JinhyeokYun
/-
A one-sided average of the correlations between separated copies suffices.
The short-distance pattern is recovered on the multiples of the dilation.
Only the sum of off-diagonal products is tested. No asymptotic value of
the frequency of either individual copy is assumed.
-/
namespace OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
open Finset Filter
open scoped Classical Topology

/-- Recover the frequency of a short pattern by a finite upper bound on the
off-diagonal correlations between dilated copies. -/
def H1 : Prop := ∀ (u T q : ℕ) (A S : Finset ℕ) (b : ℝ),
    0 < q → 0 < T → q^u ≤ T → 0 < S.card → 0 ≤ b → b ≤ 1 →
    let f := fun n : ℕ =>
      (if ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ n+q*(1+a) → p^u ≤ T then (1:ℝ) else 0) - b
    let X := ∑ s ∈ S, ∑ t ∈ S.erase s, ∑ n ∈ range (q*T), f (n+q*s) * f (n+q*t)
    ((∑ n ∈ range T, if ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ n+1+a → p^u ≤ T
        then (1:ℝ) else 0) / T - b)^2 ≤
      2*q/(S.card:ℝ) + 2*X/(T*(S.card:ℝ)^2) +
      8*(((S.sup id:ℕ):ℝ)/T)^2

/-- Only well-separated pairs of copies are tested. The dilation q and the
finite collection S are fixed before T. S can be sparse and the estimate is
only an upper bound on the signed average, not on any particular lag. -/
def H2 : Prop := ∀ L : ℕ, ∃ u : ℕ, L ≤ u ∧ ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
    ∀ (A : Finset ℕ) (N : ℕ), ∃ q : ℕ, N < q ∧
    ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, ∃ S : Finset ℕ, K ≤ S.card ∧
      (∀ s ∈ S, ∀ t ∈ S, s < t → s + A.sup id + N < t) ∧
      ∀ᶠ T : ℕ in atTop,
        let f := fun n : ℕ =>
          (if ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ n+q*(1+a) → p^u ≤ T then (1:ℝ) else 0) - d^A.card
        (∑ s ∈ S, ∑ t ∈ S.erase s, ∑ n ∈ range (q*T), f (n+q*s) * f (n+q*t)) ≤ ε * q * T * (S.card:ℝ)^2

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro finite sparse L
  obtain ⟨u,hu,d,hd,du,h⟩ := sparse L
  refine ⟨u,hu,d,hd,du,?_⟩
  intro A
  obtain ⟨q,hq,test⟩ := h A (A.sup id + 1)
  have qp : 0 < q := by omega
  have qr : (0:ℝ) < q := by positivity
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨K,hK⟩ := exists_nat_gt (8*q/ε^2)
  obtain ⟨S,ks,_,pairs⟩ := test (ε^2/(8*q)) (by positivity) K
  have big : 8*q/ε^2 < (S.card:ℝ) := hK.trans_le (by exact_mod_cast ks)
  have kp : 0 < S.card := Nat.cast_pos (α := ℝ) |>.mp (lt_trans (by positivity) big)
  have sp : (0:ℝ) < S.card := by positivity
  have diag : 2*q/(S.card:ℝ) < ε^2/4 := by
    rw [div_lt_iff₀ sp]
    linarith only [(div_lt_iff₀ (by positivity : 0 < ε^2)).mp big]
  have small : Tendsto (fun T : ℕ => 8*(((S.sup id:ℕ):ℝ)/T)^2) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := ((S.sup id:ℕ):ℝ))).div_atTop
      tendsto_natCast_atTop_atTop).pow 2).const_mul 8
  filter_upwards [pairs, eventually_ge_atTop (q^u), eventually_gt_atTop (0:ℕ),
      small.eventually (gt_mem_nhds (show (0:ℝ) < ε^2/2 by positivity))] with T pair huT tp tail
  let f := fun n : ℕ =>
    (if ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ n+q*(1+a) → p^u ≤ T then (1:ℝ) else 0) - d^A.card
  let X := ∑ s ∈ S, ∑ t ∈ S.erase s, ∑ n ∈ range (q*T), f (n+q*s) * f (n+q*t)
  change X ≤ ε^2/(8*q)*q*T*(S.card:ℝ)^2 at pair
  have off : 2*X/(T*(S.card:ℝ)^2) ≤ ε^2/4 := by
    rw [div_le_iff₀ (by positivity : 0 < (T:ℝ)*S.card^2)]
    have e : ε^2/(8*q)*q = ε^2/8 := by field_simp
    rw [e] at pair
    linarith only [pair]
  rw [Real.dist_eq, ← sq_lt_sq₀ (abs_nonneg _) he.le, sq_abs]
  exact lt_of_le_of_lt (finite u T q A S _ qp tp huT kp (by positivity)
    (pow_le_one₀ hd.le du)) (by linarith only [diag, off, tail])

end OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
