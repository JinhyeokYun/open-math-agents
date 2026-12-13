import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1
import Mathlib

-- Credit: @JinhyeokYun
/-
A uniform finite estimate for the union of all prime masks. The new
scalar criterion has no count of the exceptional digit masks.
-/
namespace OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1
open Finset Nat
open scoped Classical

/-- Uniform bound for the oversized masks on a dyadic multiplier block. -/
def H1 : Prop := ∀ (T Y H v : ℕ) (P : Finset ℕ) (η : ℝ), 0 < η →
  2 ≤ H → 2 ≤ v → Y ≤ T → T ≤ 2*H*Y → (H^4)^(v+1) ≤ T →
  (∀ r ∈ P, r.Prime ∧ H ≤ r ∧ r < 2*H) →
  let A := fun x : ℕ => P.filter fun r => ∃ p ∈ (x+1).primeFactors, p^v ≤ T ∧ T < p^(v+1) ∧
      ∀ j < v-2, 2*(r*((x+1)/p)%p^(j+1)) < p^(j+1)
  let N := (P.card:ℝ)
  let b := v*N*((1/2:ℝ)^(v-2)+η)
  (((range Y).filter fun x => b < (A x).card).card:ℝ)*(η*N)^2 ≤
    2*(Y:ℝ)*v*(N+N^2*(↑(v-2):ℝ)*(16/H))

/-- The retained shells now require only a covering by the multiplier
blocks. The discarded tail can still be tested without any smoothness
restriction. -/
def H2 : Prop := ∀ k : ℕ,
  let M := (k+1).factorial * primorial (k+2)
  ∃ (u C L : ℕ) (R : Finset ℕ), 0 < u ∧ k < C ∧ (∀ r ∈ R, r.Prime ∧ r ≤ C) ∧
  let W := ∑ r ∈ R, (r:ℝ)⁻¹
  0 < W ∧ ∀ T ≥ L, ∀ i ≤ k,
    let F := fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → p^u ≤ T
    let S := (range T).filter fun t => ∀ j ≤ k, F (M*(t+1)-1-j)
    let D := fun x r : ℕ => ∀ j ≤ k, j ≠ i → F (r*(x+1)+i-j)
    ∃ (G : Finset ℕ) (P : ℕ → Finset ℕ) (Y H v : ℕ → ℕ)
      (μ ε η : ℝ) (E : ℕ → Finset ℕ),
      0 ≤ μ ∧ 0 < ε ∧ 0 < η ∧
      (∀ g ∈ G, 2 ≤ H g ∧ 2 ≤ v g ∧ Y g ≤ T ∧ T ≤ 2*H g*Y g ∧ (H g^4)^(v g+1) ≤ T ∧
        0 < (P g).card ∧ (∀ r ∈ P g, r.Prime ∧ H g ≤ r ∧ r < 2*H g) ∧
        ∀ B ⊆ P g, (∑ x ∈ range (Y g), (1+ε/2)^(@Finset.filter ℕ (D x) (fun _ => Classical.propDecidable _) B).card) ≤
          2*Y g*(1+ε/2*μ)^B.card) ∧
      (∀ r ∈ R, ∀ x < M*T/r, ∀ p : ℕ, p.Prime → C < p → p^u ≤ T → p ∣ x+1 →
        (∀ j : ℕ, p^(j+3) ≤ T → 2*(r*((x+1)/p)%p^(j+1)) < p^(j+1)) →
        x ∈ E r ∨ ∃ g ∈ G, x < Y g ∧ r ∈ P g ∧ p^(v g) ≤ T ∧ T < p^(v g+1)) ∧
      2*((k:ℝ)+1)*(2*((∑ r ∈ R, ((E r).card:ℝ)) +
       ∑ g ∈ G, let N := ((P g).card:ℝ);
         μ*(v g*N*((1/2:ℝ)^(v g-2)+η))*((range (Y g)).filter fun x => F (x+1)).card +
         μ*N*(2*(Y g:ℝ)*v g*(N+N^2*(↑(v g-2):ℝ)*(16/H g))/(η*N)^2) + ε*N*Y g +
         2*N*Y g*(↑((((P g).card*(4*H g)+1)^(v g-2)+1)^(v g):ℕ):ℝ)*
          Real.exp (-(ε^2*N/4))) + (↑(M*T):ℝ) + 2*R.card) ≤ W*S.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1.H2 := by
  intro estimate test k
  let M := (k+1).factorial * primorial (k+2)
  obtain ⟨u,C,L,R,hu,hC,hR,hW,run⟩ := test k
  refine ⟨u,C,L,R,hu,hC,hR,hW,?_⟩
  intro T hT i hi F S D
  obtain ⟨G,P,Y,H,v,μ,ε,η,E,hm,he,hη,groups,cov,weight⟩ := run T hT i hi
  let b := fun g => (v g:ℝ)*(P g).card*((1/2:ℝ)^(v g-2)+η)
  refine ⟨G,P,Y,H,v,μ,ε,b,E,?_⟩
  intro A
  refine ⟨hm,he,?_,?_,?_⟩
  · intro g hg
    obtain ⟨_,_,yt,_,_,_,pr,mom⟩ := groups g hg
    exact ⟨by unfold b; positivity,yt,fun r hr => mem_range.mpr (pr r hr).2.2,mom⟩
  · intro r hr x hx p hp hC' pu dv testp
    rcases cov r hr x hx p hp hC' pu dv testp with d|⟨g,hg,hh,rp,pv,hp'⟩
    · exact Or.inl d
    refine Or.inr ⟨g,hg,hh,?_⟩
    simp only [A,mem_filter]
    exact ⟨rp,p,Nat.mem_primeFactors.mpr ⟨hp,dv,Nat.succ_ne_zero _⟩,pv,hp',
      fun j hj => testp j ((Nat.pow_le_pow_right hp.pos (show j+3 ≤ v g by omega)).trans pv)⟩
  · refine le_trans ?_ weight
    refine mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (sum_le_sum ?_))
        (by norm_num)) le_rfl) le_rfl) (by positivity)
    intro g hg
    obtain ⟨hH,hv,yt,ty,ht,npos,pr,_⟩ := groups g hg
    have e := estimate T (Y g) (H g) (v g) (P g) η hη hH hv yt ty ht pr
    refine add_le_add (add_le_add (add_le_add le_rfl ?_) le_rfl) le_rfl
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr e) (by positivity)

end OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1
