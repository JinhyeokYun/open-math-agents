import OMAReductions.R_mo_506044_R1_H3_R1
import Mathlib

/-!
# Exchange bounds and small supports for McKay's fourth moments

Brendan McKay, https://mathoverflow.net/questions/506044
Formalization by @SantaDemolisher. We work at the remaining stationary
case of @snowmanonice, following @holoiii's formulation. Complementation
and avoidance have antecedents in R4 by @samuelmichelich and PR 226137
by @Jianxiang21.

The goal of this reduction is to remove the dimension of the optimization
from a pair of transition regions. There is no assumption of symmetry of the
maximizer. The test on at most eleven bits is only applied after the gap
and exchange arguments. The moment inequalities in H3 remain separate
mathematical work. H4 leaves the other regions unchanged.
-/
namespace OMA.R_mo_506044_R1_H3_R1_H3_R1
open Finset OMA.S_mo_506044

/-- A polynomial in star transpositions gives orthogonal directions
simultaneously on every slice and bounds their total squared norm. -/
def H1 : Prop := ∀ n k : ℕ, 5 ≤ n →
  let Wt := Finset (Fin n) → ℝ
  let S := (univ : Finset (Fin n)).powersetCard k
  let E (f : Wt) := (∑ W ∈ S, f W) / (S.card:ℝ)
  let F (w : Wt) (W : Finset (Fin n)) := ∑ e ∈ W.powersetCard 2, w e
  let M (f : Wt) := E fun W => f W ^ 2
  let flip (i j : Fin n) (W : Finset (Fin n)) := W.map (Equiv.swap i j).toEmbedding
  let T (i : Fin n) (f : Wt) : Wt := ∑ j : Fin n, (f - (fun e => f (flip i j e)))
  let D (w : Wt) (i : Fin n) : Wt :=
    let a := (n:ℝ)
    let u := T i w
    let v := T i u - u
    let y := T i v - (2:ℝ) • v
    (a*(a-1)*(a-2)*(a-3))⁻¹ • ((4*a-3) • y - (3:ℝ) • T i y)
  let A (w : Wt) (i : Fin n) := M (F (D w i))
  (∀ w : Wt, (∑ i, A w i) ≤ 2*((n:ℝ)-2)/((n:ℝ)-3) * M (F w) ∧
    ∀ (z : Wt) i, E (fun W => (F w W - F (D w i) W) * F (D z i) W) = 0)

/-- The two endpoint inequalities force an influence gap. The pair inequality
then forces exact invariance off at most eleven vertices. A test on scores
depending on those bits is sufficient on both complementary slices. This
criterion works for any choice of the family D satisfying the estimates. -/
def H2 : Prop := ∀ n k : ℕ, 300 ≤ n → n ≤ 5*k → 80*k ≤ 21*n →
  let V := Fin n
  let Wt := Finset V → ℝ
  let S := (univ : Finset V).powersetCard k
  let E (f : Wt) := (∑ W ∈ S, f W) / (S.card:ℝ)
  let F (w : Wt) (W : Finset V) := ∑ e ∈ W.powersetCard 2, w e
  let M (f : Wt) := E fun W => f W ^ 2
  let τ (i j : V) (W : Finset V) := W.map (Equiv.swap i j).toEmbedding
  ∀ D : Wt → V → Wt,
  let A (w : Wt) (i : V) := M (F (D w i))
  let Q (f : Wt) := E fun W => f W ^ 4
  let B (f g : Wt) := E fun W => f W ^ 2 * g W ^ 2
  let Data := ∃ c : ℝ, 0 < c ∧ (∃ z, c*M (F z)^2 < Q (F z)) ∧
    ∀ w, let f := F w
    0 < M f →
      (∀ i, let d := F (D w i)
        let g := f-d
        let y := M f-A w i
        let b := E fun W => g W ^ 3 * d W
        ∀ r : ℝ, 0 < r → r^2*y = A w i →
          let test (t : ℝ) :=
            t*(c*y^2-3*(B g d/r^2)+(Q d/r^4-c*y^2)/2*t^2)-4*|b/r|
          0 < test (16/n) ∧ 0 < test (47/100)) ∧
      (∀ i j, i ≠ j →
        let ε : ℝ := (16/(n:ℝ))^2
        let g : Wt := fun W => (f W+f (τ i j W))/2
        let d : Wt := fun W => (f W-f (τ i j W))/2
        let s := A w i+A w j
        ∃ x p : ℝ, (0 < M d → 2*ε*M d < p) ∧ p ≤ s ∧
          x ≤ (M f-M d)+6*(s-p) ∧ (0 < B g d → 3*(1+12*ε)*B g d < c*x*M d)) ∧
      (∀ I : Finset V, I.card ≤ 11 →
        (∀ W ∈ S, ∀ U ∈ S, W ∩ I = U ∩ I → f W = f U) →
        (∀ i ∈ I, 9/50*M f < A w i) →
        Q f ≤ c*M f^2 ∨
          ∃ (J : Finset V) (a b d : ℝ),
            let R (x : ℝ) := a+b*x+d*x*(x-1)
            let g : Wt := fun W => R (W ∩ J).card
            0 < R k ∧ 0 < R J.card ∧ 0 < M g ∧ Q f*M g^2 ≤ Q g*M f^2)
  (∀ w : Wt, (∑ i, A w i) ≤ 2*((n:ℝ)-2)/((n:ℝ)-3) * M (F w) ∧
    ∀ (z : Wt) i, E (fun W => (F w W - F (D w i) W) * F (D z i) W) = 0) → Data →
  let Win (j : ℕ) := ∃ (A : Finset (Fin n)) (α β : ℝ),
    0 < moment j 2 (twoClass A α β) ∧
    IsLeast (admissible n j)
      (moment j 4 (twoClass A α β) / (moment j 2 (twoClass A α β)) ^ 2)
  Win k ∧ Win (n-k)

/-- Remaining estimates on the smaller slice. Find a strict lower trial
value, certify the single-vertex and pair inequalities, and compare the
at-most-eleven-bit profiles to quadratics in an intersection size. The
two positive values of R normalize the candidate and its reflection.
The trial bound suggested by the estimates is
564/25 + 100*(13/50-k/n) + 800*(13/50-k/n)^2. -/
def H3 : Prop := ∀ n k : ℕ, 300 ≤ n → n ≤ 5*k → 80*k ≤ 21*n →
  let V := Fin n
  let Wt := Finset V → ℝ
  let S := (univ : Finset V).powersetCard k
  let E (f : Wt) := (∑ W ∈ S, f W) / (S.card:ℝ)
  let F (w : Wt) (W : Finset V) := ∑ e ∈ W.powersetCard 2, w e
  let M (f : Wt) := E fun W => f W ^ 2
  let τ (i j : V) (W : Finset V) := W.map (Equiv.swap i j).toEmbedding
  let T (i : V) (f : Wt) := ∑ j : V, (f - (fun e => f (τ i j e)))
  let D (w : Wt) (i : V) :=
    let a := (n:ℝ)
    let u := T i w
    let v := T i u - u
    let y := T i v - (2:ℝ) • v
    (a*(a-1)*(a-2)*(a-3))⁻¹ • ((4*a-3) • y - (3:ℝ) • T i y)
  let A (w : Wt) (i : V) := M (F (D w i))
  let Q (f : Wt) := E fun W => f W ^ 4
  let B (f g : Wt) := E fun W => f W ^ 2 * g W ^ 2
  let Data := ∃ c : ℝ, 0 < c ∧ (∃ z, c*M (F z)^2 < Q (F z)) ∧
    ∀ w, let f := F w
    0 < M f →
      (∀ i, let d := F (D w i)
        let g := f-d
        let y := M f-A w i
        let b := E fun W => g W ^ 3 * d W
        ∀ r : ℝ, 0 < r → r^2*y = A w i →
          let test (t : ℝ) :=
            t*(c*y^2-3*(B g d/r^2)+(Q d/r^4-c*y^2)/2*t^2)-4*|b/r|
          0 < test (16/n) ∧ 0 < test (47/100)) ∧
      (∀ i j, i ≠ j →
        let ε : ℝ := (16/(n:ℝ))^2
        let g : Wt := fun W => (f W+f (τ i j W))/2
        let d : Wt := fun W => (f W-f (τ i j W))/2
        let s := A w i+A w j
        ∃ x p : ℝ, (0 < M d → 2*ε*M d < p) ∧ p ≤ s ∧
          x ≤ (M f-M d)+6*(s-p) ∧ (0 < B g d → 3*(1+12*ε)*B g d < c*x*M d)) ∧
      (∀ I : Finset V, I.card ≤ 11 →
        (∀ W ∈ S, ∀ U ∈ S, W ∩ I = U ∩ I → f W = f U) →
        (∀ i ∈ I, 9/50*M f < A w i) →
        Q f ≤ c*M f^2 ∨
          ∃ (J : Finset V) (a b d : ℝ),
            let R (x : ℝ) := a+b*x+d*x*(x-1)
            let g : Wt := fun W => R (W ∩ J).card
            0 < R k ∧ 0 < R J.card ∧ 0 < M g ∧ Q f*M g^2 ≤ Q g*M f^2)
  Data

/-- The other sizes and densities in the same stationary formulation. -/
def H4 : Prop := ∀ v k : ℕ, 9 ≤ v → 3 ≤ k → k + 3 ≤ v → (v, k) ≠ (6, 3) →
  (v < 300 ∨ 5 * min k (v-k) < v ∨ 21*v < 80 * min k (v-k)) →
  let S := ↥((univ : Finset (Finset (Fin v))).filter (fun W => W.card = k))
  let F (a : Finset (Fin v) → ℝ) (W : S) := ∑ e ∈ W.val.powersetCard 2, a e
  ∀ w : Finset (Fin v) → ℝ, moment k 2 w = 1 → moment k 4 w ≤ 13/25 →
    (∀ e : Finset (Fin v), e.card = 2 →
      (∑ W : S, if e ⊆ W.val then (F w W)^3 else 0) =
        moment k 4 w * ∑ W : S, if e ⊆ W.val then F w W else 0) →
    (∀ z : Finset (Fin v) → ℝ,
      (∑ W : S, F w W * F z W) = 0 →
      3 * (∑ W : S, (F w W)^2 * (F z W)^2) ≤
        moment k 4 w * moment k 2 z) →
    ∃ (A : Finset (Fin v)) (α β : ℝ), 0 < moment k 2 (twoClass A α β) ∧
      moment k 4 w ≤ moment k 4 (twoClass A α β) / (moment k 2 (twoClass A α β)) ^ 2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_506044_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 n j hn hj hjn hne
  by_cases outer : n < 300 ∨ 5 * min j (n-j) < n ∨ 21*n < 80 * min j (n-j)
  · exact h4 n j hn hj hjn hne outer
  let k := min j (n-j)
  have ha : 300 ≤ n := by omega
  have hb : n ≤ 5*k := by unfold k; omega
  have hc : 80*k ≤ 21*n := by unfold k; omega
  let Wt := Finset (Fin n) → ℝ
  let flip (i j : Fin n) (W : Finset (Fin n)) := W.map (Equiv.swap i j).toEmbedding
  let T (i : Fin n) (f : Wt) : Wt := ∑ j : Fin n, (f - (fun e => f (flip i j e)))
  let D (w : Wt) (i : Fin n) : Wt :=
    let a := (n:ℝ)
    let u := T i w
    let v := T i u - u
    let y := T i v - (2:ℝ) • v
    (a*(a-1)*(a-2)*(a-3))⁻¹ • ((4*a-3) • y - (3:ℝ) • T i y)
  have pair := h2 n k ha hb hc D (h1 n k (by omega)) (h3 n k ha hb hc)
  have win : ∃ (A : Finset (Fin n)) (α β : ℝ),
      0 < moment j 2 (twoClass A α β) ∧
      IsLeast (admissible n j)
        (moment j 4 (twoClass A α β) / (moment j 2 (twoClass A α β)) ^ 2) := by
    by_cases h : j = k
    · rw [h]; exact pair.1
    have hj' : n-k = j := by unfold k at h ⊢; omega
    rw [← hj']
    exact pair.2
  obtain ⟨A,α,β,hp,hopt⟩ := win
  intro _ _ w hw _ _ _
  refine ⟨A,α,β,hp,?_⟩
  have hu := hopt.1 w
  rw [hw,one_pow,mul_one] at hu
  exact hu

end OMA.R_mo_506044_R1_H3_R1_H3_R1
