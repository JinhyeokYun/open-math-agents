import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @JinhyeokYun
/-
Eliminate the remaining digit tests and cofactor moments. A law for
ordinary smoothness patterns of bounded order is enough for the fixed
multiplier sets. Geometric counting handles the tail at every height.
-/
namespace OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1
open Finset Nat Filter
open scoped Classical Topology

/-- Absolute bound for every discarded witness, prior to smoothness tests. -/
def H1 : Prop := ∀ (T Y V r C : ℕ), 0 < T → 2 ≤ V → 0 < r → 6*r ≤ C →
  Y ≤ T → T ≤ 2*r*Y →
  let E := (range Y).filter fun x => ∃ p : ℕ, p.Prime ∧ C < p ∧ p^(V+1) ≤ T ∧ p ∣ x+1 ∧
    ∀ j : ℕ, p^(j+3) ≤ T → 2*(r*((x+1)/p)%p^(j+1)) < p^(j+1)
  (E.card:ℝ) ≤ 6*Y*(V+3:ℝ)*(2/3:ℝ)^(V-1)

/-- A bounded-order univariate pattern law suffices for every
fixed-subset moment on a multiplier block. -/
def H2 : Prop := ∀ (k u i M H m : ℕ) (P : Finset ℕ) (d ε : ℝ),
  i ≤ k → 0 < M → 0 < H → 0 < d → 0 < ε →
  (∀ r ∈ P, r.Prime ∧ k < r) → 2*(1+ε)^P.card ≤ (2:ℝ)^(m+1) →
  (∀ A : Finset ℕ, A.card ≤ 2*k*m → Tendsto (fun T : ℕ =>
    (∑ n ∈ range T, if ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ n+1+a → p^u ≤ T
       then (1:ℝ) else 0) / T) atTop (𝓝 (d^A.card))) →
  ∀ᶠ T : ℕ in atTop, let Y := M*T/H;
    let D := fun x r : ℕ => ∀ j ≤ k, j ≠ i → ∀ p : ℕ, p.Prime → p ∣ r*(x+1)+i-j → p^u ≤ T
    ∀ B ⊆ P, (∑ x ∈ range Y, (1+ε/2)^(@Finset.filter ℕ (D x) (fun _ => Classical.propDecidable _) B).card) ≤
      2*Y*(1+ε/2*d^k)^B.card

/-- The residual criterion contains only ordinary smooth-number
statistics and scalar inequalities. All parameters are fixed before T. -/
def H3 : Prop := ∀ k : ℕ,
  let M := (k+1).factorial * primorial (k+2)
  ∃ (u C V m : ℕ) (R G : Finset ℕ) (P : ℕ → Finset ℕ) (H v : ℕ → ℕ) (d ε η : ℝ),
    let W := ∑ r ∈ R, (r:ℝ)⁻¹
    0 < u ∧ 2 ≤ V ∧ k < C ∧ 0 < d ∧ 0 < ε ∧ 0 < η ∧ 0 < W ∧
    (∀ r ∈ R, r.Prime ∧ 6*r ≤ C) ∧
    (∀ r ∈ R, ∀ z ∈ Icc u V, ∃ g ∈ G, v g = z ∧ r ∈ P g) ∧
    (∀ A : Finset ℕ, A.card ≤ 2*k*m → Tendsto (fun T : ℕ =>
      (∑ n ∈ range T, if ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ n+1+a → p^u ≤ T
       then (1:ℝ) else 0) / T) atTop (𝓝 (d^A.card))) ∧
    (∀ g ∈ G, 2 ≤ H g ∧ 2 ≤ v g ∧ 0 < (P g).card ∧
      (∀ r ∈ P g, r.Prime ∧ k < r ∧ H g ≤ r ∧ r < 2*H g) ∧
      2*(1+ε)^(P g).card ≤ (2:ℝ)^(m+1)) ∧
    ∀ᶠ T : ℕ in atTop,
      let Y := fun g => M*T/H g
      let F := fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → p^u ≤ T
      let S := (range T).filter fun t => ∀ j ≤ k, F (M*(t+1)-1-j)
      (∀ r ∈ R, M*T/r ≤ T ∧ T ≤ 2*r*(M*T/r)) ∧
      (∀ g ∈ G, Y g ≤ T ∧ T ≤ 2*H g*Y g ∧ (H g^4)^(v g+1) ≤ T) ∧
      2*((k:ℝ)+1)*(2*((∑ r ∈ R, 6*(↑(M*T/r):ℝ)*(V+3:ℝ)*(2/3:ℝ)^(V-1)) +
       ∑ g ∈ G, let N := ((P g).card:ℝ);
         d^k*(v g*N*((1/2:ℝ)^(v g-2)+η))*((range (Y g)).filter fun x => F (x+1)).card +
         d^k*N*(2*(Y g:ℝ)*v g*(N+N^2*(↑(v g-2):ℝ)*(16/H g))/(η*N)^2) + ε*N*Y g +
         2*N*Y g*(↑((((P g).card*(4*H g)+1)^(v g-2)+1)^(v g):ℕ):ℝ)*
          Real.exp (-(ε^2*N/4))) + (↑(M*T):ℝ) + 2*R.card) ≤ W*S.card

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1.H2 := by
  intro tail sampling test k
  let M := (k+1).factorial * primorial (k+2)
  have mp : 0 < M := Nat.mul_pos (Nat.factorial_pos _) (primorial_pos _)
  obtain ⟨u,C,V,m,R,G,P,H,v,d,ε,η,hu,hV,hC,hd,he,ha,hW,pr,cover,law,group,run⟩ := test k
  have uniform : ∀ᶠ T : ℕ in atTop, ∀ i ∈ range (k+1), ∀ g ∈ G,
      let Y := M*T/H g
      let D := fun x r : ℕ => ∀ j ≤ k, j ≠ i → ∀ p : ℕ, p.Prime → p ∣ r*(x+1)+i-j → p^u ≤ T
      ∀ B ⊆ P g, (∑ x ∈ range Y, (1+ε/2)^(@Finset.filter ℕ (D x) (fun _ => Classical.propDecidable _) B).card) ≤
        2*Y*(1+ε/2*d^k)^B.card := by
    apply (eventually_all_finset _).mpr
    intro i hi
    apply (eventually_all_finset _).mpr
    intro g hg
    obtain ⟨hh,_,_,p,t⟩ := group g hg
    exact sampling k u i M (H g) m (P g) d ε (Nat.le_of_lt_succ (mem_range.mp hi))
      mp (by omega) hd he (fun r hr => ⟨(p r hr).1,(p r hr).2.1⟩) t law
  obtain ⟨L,large⟩ := eventually_atTop.mp (run.and (uniform.and (eventually_gt_atTop (0:ℕ))))
  refine ⟨u,C,L,R,hu,hC,fun r hr => ⟨(pr r hr).1,by have := (pr r hr).2; omega⟩,hW,?_⟩
  intro T hT i hi F S D
  obtain ⟨⟨ranges,sizes,weight⟩,mom,ht⟩ := large T hT
  let Y := fun g => M*T/H g
  let E := fun r : ℕ => (range (M*T/r)).filter fun x => ∃ p : ℕ,
    p.Prime ∧ C < p ∧ p^(V+1) ≤ T ∧ p ∣ x+1 ∧
    ∀ j : ℕ, p^(j+3) ≤ T → 2*(r*((x+1)/p)%p^(j+1)) < p^(j+1)
  refine ⟨G,P,Y,H,v,d^k,ε,η,E,by positivity,he,ha,?_,?_,?_⟩
  · intro g hg
    obtain ⟨hh,hv,card,b,_⟩ := group g hg
    obtain ⟨yt,ty,th⟩ := sizes g hg
    exact ⟨hh,hv,yt,ty,th,card,fun r hr => ⟨(b r hr).1,(b r hr).2.2⟩,
      mom i (mem_range.mpr (Nat.lt_succ_of_le hi)) g hg⟩
  · intro r hr x hx p hp cp pu dv mask
    by_cases high : p^(V+1) ≤ T
    · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr hx,p,hp,cp,high,dv,mask⟩)
    let z := Nat.log p T
    have pz : p^z ≤ T := Nat.pow_log_le_self p ht.ne'
    have zp : T < p^(z+1) := Nat.lt_pow_succ_log_self hp.one_lt T
    have lo : u ≤ z := le_of_not_gt fun a =>
      zp.not_ge ((Nat.pow_le_pow_right hp.pos (show z+1 ≤ u from a)).trans pu)
    have up : z ≤ V := le_of_not_gt fun a =>
      high ((Nat.pow_le_pow_right hp.pos (show V+1 ≤ z from a)).trans pz)
    obtain ⟨g,hg,hz,rp⟩ := cover r hr z (mem_Icc.mpr ⟨lo,up⟩)
    have l := ((group g hg).2.2.2.1 r rp).2.2.1
    refine Or.inr ⟨g,hg,hx.trans_le (Nat.div_le_div_left l (by have := (group g hg).1; omega)),rp,?_⟩
    rw [hz]
    exact ⟨pz,zp⟩
  · refine le_trans ?_ weight
    refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add (sum_le_sum ?_) le_rfl)
        (by norm_num)) le_rfl) le_rfl) (by positivity)
    intro r hr
    exact tail T (M*T/r) V r C ht hV (pr r hr).1.pos (pr r hr).2
      (ranges r hr).1 (ranges r hr).2

end OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1
