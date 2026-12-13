import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @JinhyeokYun
/-
Remove the scalar feasibility condition and the auxiliary progression densities.
Only the ordinary smoothness pattern law at an unbounded set of exponents remains.
-/
namespace OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1
open Finset Nat Filter
open scoped Classical Topology

/-- For arbitrary length, progression modulus and density, choose finite
blocks and heights with a uniform margin for every admissible set of counts. -/
def H1 : Prop := ∀ k M : ℕ, k+2 ≤ M → ∃ U : ℕ, ∀ u : ℕ, U ≤ u → ∀ d : ℝ, 0 < d → d ≤ 1 →
  ∃ (C V m : ℕ) (R G : Finset ℕ) (P : ℕ → Finset ℕ) (H v : ℕ → ℕ) (ε : ℝ),
    let W := ∑ r ∈ R, (r:ℝ)⁻¹
    0 < u ∧ 2 ≤ V ∧ k < C ∧ 0 < ε ∧ 0 < W ∧
    (∀ r ∈ R, r.Prime ∧ 6*r ≤ C) ∧
    (∀ r ∈ R, ∀ z ∈ Icc u V, ∃ g ∈ G, v g = z ∧ r ∈ P g) ∧
    (∀ g ∈ G, 2 ≤ H g ∧ 2 ≤ v g ∧ 0 < (P g).card ∧
      (∀ r ∈ P g, r.Prime ∧ k < r ∧ H g ≤ r ∧ r < 2*H g) ∧
      2*(1+ε)^(P g).card ≤ (2:ℝ)^(m+1)) ∧
    ∀ᶠ T : ℕ in atTop,
      let Y := fun g => M*T/H g
      (∀ r ∈ R, M*T/r ≤ T ∧ T ≤ 2*r*(M*T/r)) ∧
      (∀ g ∈ G, Y g ≤ T ∧ T ≤ 2*H g*Y g ∧ (H g^4)^(v g+1) ≤ T) ∧
      ∀ (s : ℝ) (z : ℕ → ℝ), d^(k+1)*T ≤ 8*(M:ℝ)*s →
      (∀ g ∈ G, z (H g) ≤ 2*d*(Y g:ℝ)) →
      2*((k:ℝ)+1)*(2*((∑ r ∈ R, 6*(↑(M*T/r):ℝ)*(V+3:ℝ)*(2/3:ℝ)^(V-1)) +
       ∑ g ∈ G, let N := ((P g).card:ℝ);
         d^k*(v g*N*((1/2:ℝ)^(v g-2)+ε))*z (H g) +
         d^k*N*(2*(Y g:ℝ)*v g*(N+N^2*(↑(v g-2):ℝ)*(16/H g))/(ε*N)^2) + ε*N*Y g +
         2*N*Y g*(↑((((P g).card*(4*H g)+1)^(v g-2)+1)^(v g):ℕ):ℝ)*
          Real.exp (-(ε^2*N/4))) + (↑(M*T):ℝ) + 2*R.card) ≤ W*s

/-- The ordinary bounded-order pattern law gives two one-sided estimates,
by using shorter and longer scales before restricting to the progression. -/
def H2 : Prop := ∀ (k u M : ℕ) (d : ℝ), k+2 ≤ M → 0 < d →
  (∀ A : Finset ℕ, A.card ≤ 2*(k+1) → Tendsto (fun T : ℕ =>
    (∑ n ∈ range T, if ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ n+1+a → p^u ≤ T
       then (1:ℝ) else 0) / T) atTop (𝓝 (d^A.card))) →
  (∀ᶠ T : ℕ in atTop, d^(k+1)*T ≤ 8*(M:ℝ)*((range T).filter fun t =>
    ∀ j ≤ k, ∀ p : ℕ, p.Prime → p ∣ M*(t+1)-1-j → p^u ≤ T).card) ∧
  (∀ b : ℕ, 0 < b → ∀ᶠ T : ℕ in atTop, let Y := M*T/b;
     ((range Y).filter fun x => ∀ p : ℕ, p.Prime → p ∣ x+1 → p^u ≤ T).card ≤ 2*d*(Y:ℝ))

/-- A positive-density smoothness pattern law for arbitrarily large u. -/
def H3 : Prop := ∀ L : ℕ, ∃ u : ℕ, L ≤ u ∧ ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
  ∀ A : Finset ℕ, Tendsto (fun T : ℕ =>
    (∑ n ∈ range T, if ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ n+1+a → p^u ≤ T
       then (1:ℝ) else 0) / T) atTop (𝓝 (d^A.card))

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1.H3 := by
  intro chooseBlocks sides input k
  let M := (k+1).factorial * primorial (k+2)
  have hm : k+2 ≤ M := by
    have h : 2 ≤ primorial (k+2) := Nat.le_of_dvd (primorial_pos _)
      (prime_two.dvd_primorial_iff.mpr (by omega))
    exact (show k+2 ≤ (k+1)*2 by omega).trans (Nat.mul_le_mul (self_le_factorial _) h)
  obtain ⟨U,hU⟩ := chooseBlocks k M hm
  obtain ⟨u,hu,d,hd,dd,law⟩ := input U
  obtain ⟨C,V,m,R,G,P,H,v,ε,up,hV,hC,he,hW,pr,cover,group,run⟩ := hU u hu d hd dd
  obtain ⟨lo,hi⟩ := sides k u M d hm hd (fun A _ => law A)
  have upper : ∀ᶠ T : ℕ in atTop, ∀ g ∈ G,
      ((range (M*T/H g)).filter fun x =>
        ∀ p : ℕ, p.Prime → p ∣ x+1 → p^u ≤ T).card ≤ 2*d*(↑(M*T/H g):ℝ) := by
    refine (eventually_all_finset _).mpr fun g hg => hi (H g) ?_
    have := (group g hg).1
    omega
  refine ⟨u,C,V,m,R,G,P,H,v,d,ε,ε,up,hV,hC,hd,he,he,hW,pr,cover,fun A _ => law A,group,?_⟩
  filter_upwards [lo,upper,run] with T hS hZ h
  obtain ⟨a,b,c⟩ := h
  let F := fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → p^u ≤ T
  let S := (range T).filter fun t => ∀ j ≤ k, F (M*(t+1)-1-j)
  let Z := fun b : ℕ => ((range (M*T/b)).filter fun x => F (x+1)).card
  exact ⟨a,b,c S.card (fun b => Z b) hS hZ⟩

end OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1
