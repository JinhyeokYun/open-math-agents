import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2
import Mathlib

-- Credit: @JinhyeokYun
/-!
A single exponential upper bound on grids with growing spacing, together
with the one-variable lower calibration, suffices for the two-slope estimate.
-/
namespace OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1
open Finset Filter
open scoped Classical Topology

/-- Extract upper bounds on arbitrary fixed periodic subsets. -/
def H1 : Prop := ∀ (u : ℕ) (d : ℝ), 0 < d → d ≤ 1 →
  let Smooth (u T n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p^u ≤ T
  let hit (u T : ℕ) (A : Finset ℕ) (n : ℕ) : ℝ :=
    if ∀ a ∈ A, Smooth u T (n+1+a) then 1 else 0
  let err (u q T : ℕ) (d : ℝ) (A : Finset ℕ) (G : ℕ → Prop) : ℝ :=
    ∑ n ∈ range (q*T), if G (n+1) then hit u T A n - d^A.card else 0
  let grid : Prop :=
    ∀ D : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop,
      ∀ᶠ X : ℕ in atTop, ∀ B ⊆ range (D*j), B.card = j →
        (((range X).filter fun n => ∀ b ∈ B, Smooth u X (n+1+j*b)).card:ℝ) ≤ (d+δ)^j*X
  let upper : Prop :=
    ∀ (A : Finset ℕ) (q : ℕ), 0 < q → ∀ (G : ℕ → Prop) (P : ℕ), 0 < P →
      (∀ n, G (n+P) ↔ G n) → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ T : ℕ in atTop, err u q T d A G ≤ ε*T
  grid → upper

/-- Recover all lower bounds by induction on the number of sites. -/
def H2 : Prop := ∀ (u : ℕ) (d : ℝ), 0 < d → d ≤ 1 →
  let Smooth (u T n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p^u ≤ T
  let hit (u T : ℕ) (A : Finset ℕ) (n : ℕ) : ℝ :=
    if ∀ a ∈ A, Smooth u T (n+1+a) then 1 else 0
  let err (u q T : ℕ) (d : ℝ) (A : Finset ℕ) (G : ℕ → Prop) : ℝ :=
    ∑ n ∈ range (q*T), if G (n+1) then hit u T A n - d^A.card else 0
  let upper : Prop :=
    ∀ (A : Finset ℕ) (q : ℕ), 0 < q → ∀ (G : ℕ → Prop) (P : ℕ), 0 < P →
      (∀ n, G (n+P) ↔ G n) → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ T : ℕ in atTop, err u q T d A G ≤ ε*T
  let lower : Prop :=
    ∀ q : ℕ, 0 < q → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℕ in atTop, -(ε*T) ≤ err u q T d {0} (fun _ => True)
  let full : Prop :=
    ∀ (A : Finset ℕ) (q : ℕ), 0 < q → ∀ (G : ℕ → Prop) (P : ℕ), 0 < P →
      (∀ n, G (n+P) ↔ G n) → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ T : ℕ in atTop, |err u q T d A G| ≤ ε*T
  upper → lower → full

/-- A fixed positive one-site density and a sparse grid upper bound.
At every fixed width factor D the slots are 0,j,2j,...,(Dj-1)j. -/
def H3 : Prop := ∀ L : ℕ, ∃ u : ℕ, L ≤ u ∧ ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
  let Smooth (u T n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p^u ≤ T
  let hit (u T : ℕ) (A : Finset ℕ) (n : ℕ) : ℝ :=
    if ∀ a ∈ A, Smooth u T (n+1+a) then 1 else 0
  let err (u q T : ℕ) (d : ℝ) (A : Finset ℕ) (G : ℕ → Prop) : ℝ :=
    ∑ n ∈ range (q*T), if G (n+1) then hit u T A n - d^A.card else 0
  let grid : Prop :=
    ∀ D : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop,
      ∀ᶠ X : ℕ in atTop, ∀ B ⊆ range (D*j), B.card = j →
        (((range X).filter fun n => ∀ b ∈ B, Smooth u X (n+1+j*b)).card:ℝ) ≤ (d+δ)^j*X
  let lower : Prop :=
    ∀ q : ℕ, 0 < q → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℕ in atTop, -(ε*T) ≤ err u q T d {0} (fun _ => True)
  grid ∧ lower

set_option maxHeartbeats 2500000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2.H3 := by
  let Smooth (u T n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p^u ≤ T
  let hit (u T : ℕ) (A : Finset ℕ) (n : ℕ) : ℝ :=
    if ∀ a ∈ A, Smooth u T (n+1+a) then 1 else 0
  let err (u q T : ℕ) (d : ℝ) (A : Finset ℕ) (G : ℕ → Prop) : ℝ :=
    ∑ n ∈ range (q*T), if G (n+1) then hit u T A n - d^A.card else 0
  have pair (q T u : ℕ) (d ε : ℝ) (A B : Finset ℕ) (G : ℕ → Prop)
      (dp : 0 < d) (du : d ≤ 1) (_ep : 0 < ε) (dis : Disjoint A B)
      (uni : err u q T d (A ∪ B) G ≤ ε/3*T)
      (one : |err u q T d A G| ≤ ε/3*T)
      (two : |err u q T d B G| ≤ ε/3*T) :
      (∑ n ∈ range (q*T), if G (n+1) then
        (hit u T A n - d^A.card)*(hit u T B n - d^B.card) else 0) ≤ ε*T := by
    have combine (n : ℕ) : hit u T (A ∪ B) n = hit u T A n * hit u T B n := by
      simp only [hit, Finset.forall_mem_union]
      split_ifs <;> norm_num <;> tauto
    have lower (V : Finset ℕ) (hV : |err u q T d V G| ≤ ε/3*T) (m : ℕ) :
        -(ε/3*T) ≤ d^m * err u q T d V G := by
      have h : |d^m * err u q T d V G| ≤ ε/3*T := by
        rw [abs_mul,abs_of_nonneg (pow_nonneg dp.le m)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ dp.le du)).trans hV
      exact (abs_le.mp h).1
    have hm : err u q T d (A ∪ B) G - d^B.card * err u q T d A G
        - d^A.card * err u q T d B G ≤ ε*T := by
      linarith only [uni,lower A one B.card,lower B two A.card]
    refine le_trans (le_of_eq ?_) hm
    unfold err
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [combine, card_union_of_disjoint dis, pow_add]
    by_cases g : G (n+1) <;> simp only [g,if_true,if_false] <;> ring

  intro gridToUpper recover data L
  obtain ⟨u,hu,d,dp,du,grid,low⟩ := data L
  have full := recover u d dp du (gridToUpper u d dp du grid) low
  refine ⟨u,hu,d,dp,du,?_⟩
  intro A
  let h := A.sup id + 2
  have hp : 0 < h := by unfold h; omega
  refine ⟨h,hp,1,by norm_num,?_⟩
  intro Q qp k l ne kq lq hk hl
  have kp := qp.trans_le kq
  have lp := qp.trans_le lq
  let B := fun j : ℕ => A.image (fun a => j*(a+1))
  have card (j : ℕ) (jp : 0 < j) : (B j).card = A.card := by
    apply Finset.card_image_of_injective
    exact fun a b e => Nat.succ.inj (Nat.eq_of_mul_eq_mul_left jp e)
  -- The shift by one separates the intercepts even when 0 belongs to A.
  have sep (i j a b : ℕ) (hi : h*i ≤ (h+1)*Q) (hj : Q ≤ j)
      (ha : a ∈ A) (ab : a < b) : i*(a+1) < j*(b+1) := by
    have small : a+1 < h := Nat.succ_lt_succ (Nat.lt_succ_of_le
      (show a ≤ A.sup id from le_sup (f := id) ha))
    have inc : (h+1)*(a+1) < h*(b+1) := by nlinarith
    have left := Nat.mul_le_mul_right (a+1) hi
    have mid := Nat.mul_lt_mul_of_pos_right inc qp
    have last := Nat.mul_le_mul_left (h*(b+1)) hj
    apply Nat.lt_of_mul_lt_mul_left (a := h)
    nlinarith only [left,mid,last]
  have dis : Disjoint (B k) (B l) := by
    rw [Finset.disjoint_left]
    intro n ka lb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ka
    obtain ⟨b,hb,e⟩ := mem_image.mp lb
    rcases lt_trichotomy a b with ab|ab|ab
    · exact (sep k l a b hk lq ha ab).ne e.symm
    · subst b
      exact ne (Nat.eq_of_mul_eq_mul_right (by omega : 0 < a+1) e.symm)
    · exact (sep l k b a hl kq hb ab).ne e
  let G := fun x : ℕ => k ∣ x ∧ l ∣ x
  have per : ∀ x, G (x+k*l) ↔ G x := fun x => by
    unfold G
    rw [Nat.dvd_add_left (dvd_mul_right k l), Nat.dvd_add_left (dvd_mul_left l k)]
  let ε := (Nat.gcd k l:ℝ)^2 / (Q:ℝ)^2
  have gp : 0 < Nat.gcd k l := Nat.gcd_pos_of_pos_left l kp
  have ep : 0 < ε := by unfold ε; positivity
  have applyFull (S : Finset ℕ) :=
    full S Q qp G (k*l) (by positivity) per (ε/3) (by positivity)
  filter_upwards [applyFull (B k ∪ B l),applyFull (B k),applyFull (B l),
      eventually_ge_atTop (k^u),eventually_ge_atTop (l^u)] with T uni one two ks ls
  let f := fun t : ℕ =>
    (if ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ t+2+a → p^u ≤ T then (1:ℝ) else 0)-d^A.card
  let F := fun j n : ℕ => if j ∣ n+1 then f ((n+1)/j-1) else 0
  have row (j n : ℕ) (jp : 0 < j) (sz : j^u ≤ T) (dv : j ∣ n+1) :
      F j n = hit u T (B j) n - d^(B j).card := by
    let t := (n+1)/j
    have tp : 0 < t := Nat.div_pos (Nat.le_of_dvd (by omega) dv) jp
    have eq : n+1 = j*t := (Nat.mul_div_cancel' dv).symm
    have lift (a : ℕ) : Smooth u T (n+1+j*(a+1)) ↔ Smooth u T (t-1+2+a) := by
      rw [eq, ← Nat.mul_add, show t-1+2+a = t+(a+1) by omega]
      constructor
      · exact fun h p pr pm => h p pr (dvd_mul_of_dvd_right pm j)
      · intro h p pr pm
        rcases pr.dvd_mul.mp pm with pj|pn
        · exact (Nat.pow_le_pow_left (Nat.le_of_dvd jp pj) u).trans sz
        · exact h p pr pn
    unfold F f hit
    rw [if_pos dv, card j jp]
    simp only [B, Finset.forall_mem_image, lift]
    rfl
  change ∑ n ∈ range (Q*T), F k n * F l n ≤ _
  have out := pair Q T u d ε (B k) (B l) G dp du ep dis (le_of_abs_le uni) one two
  rw [show (1:ℝ)*T*(Nat.gcd k l:ℝ)^2/(Q:ℝ)^2 = ε*T by unfold ε; ring]
  refine le_trans (le_of_eq ?_) out
  refine sum_congr rfl fun n _ => ?_
  by_cases kn : k ∣ n+1
  · by_cases ln : l ∣ n+1
    · rw [if_pos (show G (n+1) from ⟨kn,ln⟩),row k n kp ks kn,row l n lp ls ln]
    · simp [F,G,ln]
  · simp [F,G,kn]

end OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1
