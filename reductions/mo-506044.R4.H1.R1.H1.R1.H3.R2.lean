import OMAReductions.R_mo_506044_R4_H1_R1_H1_R1
import Mathlib

/-!
# Two sums of squares with an integer separation condition

Brendan McKay, https://mathoverflow.net/questions/506044
Original formalization by @SantaDemolisher. We use @samuelmichelich's
R4, @a458312's R4.H1.R1 and the parent reduction by @holoiii.

H1 is a rounding inequality for two lists of signed quartic costs. The
number of indices where the first cost is low is an integer. It cannot
lie in the gap between a and b. The two lists may use different norms
and different local polynomials.

H2 turns a scalar moment recursion and an upper bound into actual optimal
weights, normalized on both the original and complementary slices.

H3 asks for two polynomial identities in the input weights. Subtracting
one correction or the other must leave a sum of squares of quadratic
forms, with the bilinear forms chosen before the weights. The same
integer and the same trial value serve both identities. Neither identity
requires its correction to be nonnegative everywhere.

H4 retains the rest of the parent range, including the triples.
-/

namespace OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R2
open Finset OMA.S_mo_506044

def H1 : Prop := ∀ (n s : ℕ) (a b R Z T U : ℝ) (m p : Bool) (A B J K : Fin n → ℝ),
  let loss (mix : Bool) (A R Z j : ℝ) :=
    (if mix then 9*(A-Z)^2/16+3*(R-Z)^2/32-(A-Z)*(R-Z)/4+2*(R*A-j^2)
     else (A-Z)^2+3*(R*A-j^2)+(R-Z)^2/40) + j*(A-3*Z)/4
  2*a ≤ n → 2*b ≤ n → (s:ℝ) ≤ a → b ≤ (s:ℝ)+1 →
  0 ≤ R → 0 ≤ Z → 0 ≤ T → 0 ≤ U →
  (∀ i, 0 ≤ A i ∧ 0 ≤ B i ∧ (J i)^2 ≤ R*A i ∧ (K i)^2 ≤ T*B i ∧
    (J i ≤ R/24+Real.sqrt (R*Z)/64 ∨ -K i ≤ T/24+Real.sqrt (T*U)/64)) →
  0 ≤ (∑ i, loss m (A i) R Z (J i))+(2*a-n)*R*(3*Z-R)/4 ∨
  0 ≤ (∑ i, loss p (B i) T U (-K i))+(n-2*b)*U*(U+T)/4

def H2 : Prop := ∀ n k : ℕ, 2 ≤ k → k+2 ≤ n → ∀ (L : ℝ) (r : ℕ) (x y z : ℝ),
  let hit (r : ℕ) (a b c : ℝ) :=
    let f (j : ℕ) := (r.choose j : ℝ)*k.choose j / (n.choose j : ℝ)
    let t (u : ℕ → ℝ) (j : ℕ) :=
      (a+b*j+c*j*((j:ℝ)-1))*u j + (j+1:ℝ)*(b+2*c*j)*u (j+1) +
      (j+1:ℝ)*(j+2:ℝ)*c*u (j+2)
    r ≤ n ∧ 0 < a+b*k+c*k*((k:ℝ)-1) ∧ 0 < a+b*r+c*r*((r:ℝ)-1) ∧
    0 < t (t f) 0 ∧ L*(t (t f) 0)^2 ≤ t (t (t (t f))) 0
  hit r x y z →
  (∀ w : Finset (Fin n) → ℝ, moment k 4 w / (n.choose k : ℝ) ≤
    L*(moment k 2 w / (n.choose k : ℝ))^2) →
  ∀ l : ℕ, (l = k ∨ l = n-k) → ∃ (A : Finset (Fin n)) (α β : ℝ),
    0 < moment l 2 (twoClass A α β) ∧ IsLeast (admissible n l)
      (moment l 4 (twoClass A α β) / (moment l 2 (twoClass A α β))^2)

def H3 : Prop := ∀ n k : ℕ, 4 ≤ k → 2*k+2 ≤ n → 22 ≤ n → 277*n+2200 ≤ 1000*k →
  let V := Fin n
  let W := Finset V → ℝ
  let Q := W →ₗ[ℝ] W →ₗ[ℝ] ℝ
  let sq (d : List Q) (w : W) := (d.map fun h => (h w w)^2).sum
  let loss (mix : Bool) (A R Z j : ℝ) :=
    (if mix then 9*(A-Z)^2/16+3*(R-Z)^2/32-(A-Z)*(R-Z)/4+2*(R*A-j^2)
     else (A-Z)^2+3*(R*A-j^2)+(R-Z)^2/40) + j*(A-3*Z)/4
  ∃ L : ℝ, ∃ r : ℕ, ∃ x y z : ℝ, ∃ d e : List Q, ∃ m p : Bool,
  ∃ R Z T U : Q, ∃ A B J K : V → Q, ∃ s : ℕ, ∃ a b u v : ℝ,
  let hit (r : ℕ) (a b c : ℝ) :=
    let f (j : ℕ) := (r.choose j : ℝ)*k.choose j / (n.choose j : ℝ)
    let t (u : ℕ → ℝ) (j : ℕ) :=
      (a+b*j+c*j*((j:ℝ)-1))*u j + (j+1:ℝ)*(b+2*c*j)*u (j+1) +
      (j+1:ℝ)*(j+2:ℝ)*c*u (j+2)
    r ≤ n ∧ 0 < a+b*k+c*k*((k:ℝ)-1) ∧ 0 < a+b*r+c*r*((r:ℝ)-1) ∧
    0 < t (t f) 0 ∧ L*(t (t f) 0)^2 ≤ t (t (t (t f))) 0
  hit r x y z ∧ 0 ≤ u ∧ 0 ≤ v ∧ 2*a ≤ n ∧ 2*b ≤ n ∧ (s:ℝ) ≤ a ∧ b ≤ (s:ℝ)+1 ∧
  ∀ w : W,
    let M (i : ℕ) := moment k i w / (n.choose k : ℝ)
    let g := L*M 2^2-M 4
    let R := R w w
    let Z := Z w w
    let T := T w w
    let U := U w w
    let A i := A i w w
    let B i := B i w w
    let J i := J i w w
    let K i := K i w w
    0 ≤ R ∧ 0 ≤ Z ∧ 0 ≤ T ∧ 0 ≤ U ∧
    (∀ i, 0 ≤ A i ∧ 0 ≤ B i ∧ (J i)^2 ≤ R*A i ∧ (K i)^2 ≤ T*B i ∧
      (J i ≤ R/24+Real.sqrt (R*Z)/64 ∨ -K i ≤ T/24+Real.sqrt (T*U)/64)) ∧
    g = u*((∑ i, loss m (A i) R Z (J i))+(2*a-n)*R*(3*Z-R)/4)+sq d w ∧
    g = v*((∑ i, loss p (B i) T U (-K i))+(n-2*b)*U*(U+T)/4)+sq e w

def H4 : Prop := ∀ n k : ℕ, 3 ≤ k → 2*k+2 ≤ n → n - 2 < 1024 * (k - 2) →
    (k = 3 → n ≤ 12) → (n < 22 ∨ 1000*k < 277*n+2200) →
    ∃ (A : Finset (Fin n)) (u t z : ℝ),
      let w := fun e : Finset (Fin n) => if e ⊆ A then u else if Disjoint e A then z else t
      0 < moment k 2 w ∧ IsLeast (admissible n k) (moment k 4 w / moment k 2 w ^ 2)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_506044_R4_H1_R1_H1_R1.H3 := by
  intro round attain dense rest n k hk hn cut triples
  by_cases small : n < 22 ∨ 1000*k < 277*n+2200
  · exact rest n k hk hn cut triples small
  have four : 4 ≤ k := by omega
  obtain ⟨L,r,x,y,z,d,e,m,p,R,Z,T,U,A,B,J,K,s,a,b,u,v,test,hu,hv,ha,hb,hs,ht,identity⟩ :=
    dense n k four hn (by omega) (by omega)
  have pos (c : List ((Finset (Fin n) → ℝ) →ₗ[ℝ] (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ))
      (w : Finset (Fin n) → ℝ) : 0 ≤ (c.map fun h => (h w w)^2).sum := by
    exact List.sum_nonneg fun val ih => by
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp ih
      exact sq_nonneg _
  have upper : ∀ w : Finset (Fin n) → ℝ, moment k 4 w / (n.choose k : ℝ) ≤
      L*(moment k 2 w / (n.choose k : ℝ))^2 := by
    intro w
    obtain ⟨hr,hz,ht',hw,localBound,left,right⟩ := identity w
    apply sub_nonneg.mp
    rcases round n s a b _ _ _ _ m p (fun i => A i w w) (fun i => B i w w)
        (fun i => J i w w) (fun i => K i w w) ha hb hs ht hr hz ht' hw localBound with lo|hi
    · exact (add_nonneg (mul_nonneg hu lo) (pos d w)).trans_eq left.symm
    · exact (add_nonneg (mul_nonneg hv hi) (pos e w)).trans_eq right.symm
  obtain ⟨C,α,β,hp,least⟩ :=
    attain n k (by omega) (by omega) L r x y z test upper k (.inl rfl)
  exact ⟨C,1,α,β,hp,least⟩

end OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R2
