import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2
import Mathlib

-- Credit: @JinhyeokYun
/-
Separate the digit masks from the neighboring smoothness tests.
The masks may depend arbitrarily on those tests. Only a finite list
of possible masks and an exponential moment on fixed sets are needed.
-/

namespace OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1
open Finset Nat
open scoped Classical

/-- On one block of multipliers and one height shell, the intersection
estimate is uniform over all central subsets and all binary data. -/
def H1 : Prop := ∀ (P : Finset ℕ) (T Y H v : ℕ) (B : Finset ℕ)
    (D : ℕ → ℕ → Prop) (μ b ε : ℝ), Y ≤ T → P ⊆ range (2*H) →
    B ⊆ range Y → 0 ≤ μ → 0 ≤ b → 0 < ε →
    let A := fun x : ℕ => P.filter fun r => ∃ p ∈ (x+1).primeFactors, p^v ≤ T ∧ T < p^(v+1) ∧
      ∀ j < v-2, 2*(r*((x+1)/p)%p^(j+1)) < p^(j+1)
    let Z := fun (L : Finset ℕ) x => (L.filter (D x)).card
    (∀ L ⊆ P, (∑ x ∈ range Y, (1+ε/2)^(Z L x)) ≤ 2*Y*(1+ε/2*μ)^L.card) →
    (∑ x ∈ B, (Z (A x) x : ℝ)) ≤ μ*b*B.card +
      μ*P.card*((range Y).filter fun x => b < (A x).card).card + ε*P.card*Y +
      2*P.card*Y*(↑(((P.card*(4*H)+1)^(v-2)+1)^v:ℕ):ℝ)*Real.exp (-(ε^2*P.card/4))

/-- E covers the discarded prime tail without any smoothness condition.
The groups g cover the remaining prime witnesses. The error counts
large digit masks on all rows, without conditioning on smoothness. -/
def H2 : Prop := ∀ k : ℕ,
  let M := (k+1).factorial * primorial (k+2)
  ∃ (u C L : ℕ) (R : Finset ℕ), 0 < u ∧ k < C ∧ (∀ r ∈ R, r.Prime ∧ r ≤ C) ∧
  let W := ∑ r ∈ R, (r:ℝ)⁻¹
  0 < W ∧ ∀ T ≥ L, ∀ i ≤ k,
    let F := fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → p^u ≤ T
    let S := (range T).filter fun t => ∀ j ≤ k, F (M*(t+1)-1-j)
    let D := fun x r : ℕ => ∀ j ≤ k, j ≠ i → F (r*(x+1)+i-j)
    ∃ (G : Finset ℕ) (P : ℕ → Finset ℕ) (Y H v : ℕ → ℕ)
      (μ ε : ℝ) (b : ℕ → ℝ) (E : ℕ → Finset ℕ),
      let A := fun g x : ℕ => (P g).filter fun r => ∃ p ∈ (x+1).primeFactors, p^(v g) ≤ T ∧ T < p^(v g+1) ∧
        ∀ j < v g-2, 2*(r*((x+1)/p)%p^(j+1)) < p^(j+1)
      0 ≤ μ ∧ 0 < ε ∧
      (∀ g ∈ G, 0 ≤ b g ∧ Y g ≤ T ∧ P g ⊆ range (2*H g) ∧
        ∀ B ⊆ P g, (∑ x ∈ range (Y g), (1+ε/2)^(@Finset.filter ℕ (D x) (fun _ => Classical.propDecidable _) B).card) ≤
          2*Y g*(1+ε/2*μ)^B.card) ∧
      (∀ r ∈ R, ∀ x < M*T/r, ∀ p : ℕ, p.Prime → C < p → p^u ≤ T → p ∣ x+1 →
        (∀ j : ℕ, p^(j+3) ≤ T → 2*(r*((x+1)/p)%p^(j+1)) < p^(j+1)) →
        x ∈ E r ∨ ∃ g ∈ G, x < Y g ∧ r ∈ A g x) ∧
      2*((k:ℝ)+1)*(2*((∑ r ∈ R, ((E r).card:ℝ)) +
       ∑ g ∈ G, let N := ((P g).card:ℝ);
         μ*b g*((range (Y g)).filter fun x => F (x+1)).card +
         μ*N*((range (Y g)).filter fun x => b g < (A g x).card).card + ε*N*Y g +
         2*N*Y g*(↑((((P g).card*(4*H g)+1)^(v g-2)+1)^(v g):ℕ):ℝ)*
          Real.exp (-(ε^2*N/4))) + (↑(M*T):ℝ) + 2*R.card) ≤ W*S.card

lemma cover_count (R G : Finset ℕ) (U E B : ℕ → Finset ℕ) (A : ℕ → ℕ → Finset ℕ)
    (D : ℕ → ℕ → Prop)
    (cov : ∀ r ∈ R, ∀ x ∈ U r, x ∈ E r ∨ ∃ g ∈ G, x ∈ B g ∧ r ∈ A g x ∧ D x r) :
    (∑ r ∈ R, ((U r).card:ℝ)) ≤ (∑ r ∈ R, ((E r).card:ℝ)) +
      ∑ g ∈ G, ∑ x ∈ B g, (((A g x).filter (D x)).card:ℝ) := by
  let swap : Sigma (fun _ : ℕ => ℕ) → Sigma (fun _ : ℕ => ℕ) := fun z => ⟨z.2,z.1⟩
  let T := fun g => (B g).sigma fun x => (A g x).filter (D x)
  have sub : R.sigma U ⊆ R.sigma E ∪ G.biUnion (fun g => (T g).image swap) := by
    rintro ⟨r,x⟩ h
    obtain ⟨hr,hx⟩ := mem_sigma.mp h
    rcases cov r hr x hx with e|⟨g,hg,b,a,d⟩
    · exact mem_union_left _ (mem_sigma.mpr ⟨hr,e⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨g,hg,mem_image.mpr
        ⟨⟨x,r⟩,mem_sigma.mpr ⟨b,mem_filter.mpr ⟨a,d⟩⟩,rfl⟩⟩)
  have h : (R.sigma U).card ≤ (R.sigma E).card + ∑ g ∈ G, (T g).card := by
    refine (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
    exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  simp only [T,card_sigma] at h
  exact_mod_cast h

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2.H2 := by
  intro block test k
  let M := (k+1).factorial * primorial (k+2)
  obtain ⟨u,C,L,R,hu,hC,hR,hW,pool⟩ := test k
  refine ⟨u,C,L,R,hu,hC,hR,hW,?_⟩
  intro T hT S i hi U
  let F := fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → p^u ≤ T
  let D := fun x r : ℕ => ∀ j ≤ k, j ≠ i → F (r*(x+1)+i-j)
  obtain ⟨G,P,Y,H,v,μ,ε,b,E,hm,he,groups,cov,w⟩ := pool T hT i hi
  let A := fun g x : ℕ => (P g).filter fun r => ∃ p ∈ (x+1).primeFactors, p^(v g) ≤ T ∧ T < p^(v g+1) ∧
        ∀ j < v g-2, 2*(r*((x+1)/p)%p^(j+1)) < p^(j+1)
  let B := fun g => (range (Y g)).filter fun x => F (x+1)
  let bound := fun g => let N := ((P g).card:ℝ);
         μ*b g*((range (Y g)).filter fun x => F (x+1)).card +
         μ*N*((range (Y g)).filter fun x => b g < (A g x).card).card + ε*N*Y g +
         2*N*Y g*(↑((((P g).card*(4*H g)+1)^(v g-2)+1)^(v g):ℕ):ℝ)*
          Real.exp (-(ε^2*N/4))
  have count := cover_count R G U E B A D (by
    intro r hr x hx
    obtain ⟨xx,all,p,hp,cp,ps,dv,mask⟩ := mem_filter.mp hx
    rcases cov r hr x (mem_range.mp xx) p hp cp ps dv mask with e|⟨g,hg,xy,a⟩
    · exact Or.inl e
    refine Or.inr ⟨g,hg,mem_filter.mpr ⟨mem_range.mpr xy,?_⟩,a,fun j hj _ => all j hj⟩
    intro q hq dd
    apply all i hi q hq
    rw [Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_right dd _)
  have upper : (∑ r ∈ R, ((U r).card:ℝ)) ≤ (∑ r ∈ R, ((E r).card:ℝ)) +
       ∑ g ∈ G, bound g := by
    refine count.trans (add_le_add le_rfl (sum_le_sum ?_))
    intro g hg
    obtain ⟨hb,yt,cover,mom⟩ := groups g hg
    exact block (P g) T (Y g) (H g) (v g) (B g) D μ (b g) ε yt cover
      (filter_subset ..) hm hb he mom
  apply le_trans _ w
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left upper (by norm_num)) le_rfl) le_rfl)
    (by positivity)

end OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1
