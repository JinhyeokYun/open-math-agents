import OMAStatements.S_mo_270661
import Mathlib

-- Credit: @JinhyeokYun

/-!
A short arc for a common residue gives the four large square divisors.
The fourth power of a geometric sum localizes this arc. We compare the
score on the full congruence table with half the mean on a fixed grid.
-/

namespace OMA.R_mo_270661_R1
open Finset
open OMA.S_mo_270661 (sfp)

/-- A positive packet on a simultaneous residue places all four shifts
in the interval where their square divisors suffice. -/
def H1 : Prop :=
  let packet := fun (L : ℕ) (z : ℂ) =>
    let S := ∑ j ∈ range L, z^j
    4*‖S‖^4 - (L:ℝ)^2*‖(1-z)*S^2‖^2
  let phase := fun (M r : ℕ) =>
    Complex.exp (((2 * (Real.pi * (r:ℝ) / M) : ℝ) : ℂ) * Complex.I)
  ∀ (X M r : ℕ) (d : Fin 4 → ℕ), 0 < X → r < M → M ≤ 65536*X^8 →
    (∀ i : Fin 4, 3*X ≤ d i ∧ (d i)^2 ∣ M ∧ (d i)^2 ∣ 3*X^4+r+i.val) →
    0 < packet (65536*X^4) (phase M r) →
    ∃ n : ℕ, 2*X^4 ≤ n ∧ n ≤ 4*X^4 ∧ ∀ i < 4, sfp (n+i)^2 < n

/-- Exact fourth moment with the squared difference correction on the full grid. -/
def H2 : Prop :=
  let packet := fun (L : ℕ) (z : ℂ) =>
    let S := ∑ j ∈ range L, z^j
    4*‖S‖^4 - (L:ℝ)^2*‖(1-z)*S^2‖^2
  let phase := fun (M r : ℕ) =>
    Complex.exp (((2 * (Real.pi * (r:ℝ) / M) : ℝ) : ℂ) * Complex.I)
  ∀ L : ℕ, 0 < L →
    3 * (∑ r ∈ range (2*L), packet L (phase (2*L) r)) =
      (2*(L:ℝ)) * (2*(L:ℝ)^3+4*L)

/-- At unbounded scales the mean on the complete simultaneous-residue table
exceeds half the mean on the grid of order 2L. -/
def H3 : Prop :=
  let packet := fun (L : ℕ) (z : ℂ) =>
    let S := ∑ j ∈ range L, z^j
    4*‖S‖^4 - (L:ℝ)^2*‖(1-z)*S^2‖^2
  let phase := fun (M r : ℕ) =>
    Complex.exp (((2 * (Real.pi * (r:ℝ) / M) : ℝ) : ℂ) * Complex.I)
  ∀ N : ℕ, ∃ X : ℕ, N < X ∧
    let L : ℕ := 65536*X^4
    let modulus := fun d : Fin 4 → ℕ => ∏ i, (d i)^2
    let box := Fintype.piFinset (δ:=fun _ : Fin 4 => ℕ) (fun _ => Icc (3*X) (4*X))
    let table := (box ×ˢ range (65536*X^8)).filter fun z =>
      z.2 < modulus z.1 ∧ modulus z.1 ≤ 65536*X^8 ∧
      ∀ i : Fin 4, 3*X ≤ z.1 i ∧ (z.1 i)^2 ∣ modulus z.1 ∧
        (z.1 i)^2 ∣ 3*X^4+z.2+i.val
    0 < ∑ z ∈ table, (4*(L:ℝ)*packet L (phase (modulus z.1) z.2) -
      ∑ t ∈ range (2*L), packet L (phase (2*L) t))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_270661.main := by
  intro one two three N
  obtain ⟨X,hX,score⟩ := three N
  let packet := fun (L : ℕ) (z : ℂ) =>
    let S := ∑ j ∈ range L, z^j
    4*‖S‖^4 - (L:ℝ)^2*‖(1-z)*S^2‖^2
  let phase := fun (M r : ℕ) =>
    Complex.exp (((2 * (Real.pi * (r:ℝ) / M) : ℝ) : ℂ) * Complex.I)
  let L : ℕ := 65536*X^4
  let modulus := fun d : Fin 4 → ℕ => ∏ i, (d i)^2
  let box := Fintype.piFinset (δ:=fun _ : Fin 4 => ℕ) (fun _ => Icc (3*X) (4*X))
  let table := (box ×ˢ range (65536*X^8)).filter fun z =>
    z.2 < modulus z.1 ∧ modulus z.1 ≤ 65536*X^8 ∧
    ∀ i : Fin 4, 3*X ≤ z.1 i ∧ (z.1 i)^2 ∣ modulus z.1 ∧
      (z.1 i)^2 ∣ 3*X^4+z.2+i.val
  let benchmark := ∑ t ∈ range (2*L), packet L (phase (2*L) t)
  let term := fun z : (Fin 4 → ℕ) × ℕ =>
    4*(L:ℝ)*packet L (phase (modulus z.1) z.2) - benchmark
  change 0 < ∑ z ∈ table, term z at score
  have pick : ∃ z ∈ table, 0 < term z := by
    by_contra! bad
    exact (not_le.mpr score) (sum_nonpos bad)
  obtain ⟨z,hz,ht⟩ := pick
  obtain ⟨_,hr,hm,data⟩ := mem_filter.mp hz
  have xp : 0 < X := by omega
  have lp : 0 < L := by unfold L; positivity
  have pos : 0 < benchmark := by
    have hg : 3 * benchmark = (2*(L:ℝ)) * (2*(L:ℝ)^3+4*L) := two L lp
    have h : 0 < 3 * benchmark := by rw [hg]; positivity
    linarith
  have hp : 0 < packet L (phase (modulus z.1) z.2) := by
    by_contra! bad
    have h := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4*(L:ℝ)) bad
    exact (not_le.mpr ht) (sub_nonpos.mpr (h.trans pos.le))
  obtain ⟨n,lo,_,done⟩ := one X (modulus z.1) z.2 z.1 xp hr hm data hp
  have lower : X ≤ X^4 := Nat.le_self_pow (by decide) X
  exact ⟨n,by omega,done⟩

end OMA.R_mo_270661_R1
