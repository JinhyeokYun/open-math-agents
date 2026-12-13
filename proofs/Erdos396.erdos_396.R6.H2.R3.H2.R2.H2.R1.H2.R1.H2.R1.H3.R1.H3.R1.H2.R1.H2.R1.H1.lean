import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @JinhyeokYun
/- A row of a long period can have at most one site whose complementary
prime product is at most the square root of the interval length. -/
namespace Anchor396
open Finset
open scoped Classical

def Q (U : Finset ℕ) : ℕ := ∏ p ∈ U, p

def hit (B U : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ U, ∃ b ∈ B, p ∣ n+1+b

def site (U : Finset ℕ) (n b : ℕ) : Finset ℕ :=
  U.filter fun p => p ∣ n+1+b

def light (X : ℕ) (U : Finset ℕ) (n b : ℕ) : Prop :=
  Q (U \ site U n b)^2 ≤ X

def block (B U V : Finset ℕ) (n b : ℕ) : Prop :=
  Q V ∣ n+1+b ∧ ∀ p ∈ U \ V, ∃ c ∈ B, c ≠ b ∧ p ∣ n+1+c

noncomputable def rows (X : ℕ) (B U : Finset ℕ) (b : ℕ) : ℝ :=
  ∑ V ∈ U.powerset, if Q (U \ V)^2 ≤ X then
      (((range X).filter fun n => block B U V n b).card : ℝ) else 0

theorem exclusive {n p b c : ℕ} (hb : b < p) (hc : c < p)
    (hd : p ∣ n+1+b) (he : p ∣ n+1+c) : b = c := by
  have e := (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr he).symm
  exact (e.add_left_cancel' _).eq_of_lt_of_lt hb hc

theorem unique {X n : ℕ} {B U : Finset ℕ} (long : X < Q U)
    (prime : ∀ p ∈ U, Nat.Prime p) (sep : ∀ p ∈ U, ∀ b ∈ B, b < p)
    {b c : ℕ} (hb : b ∈ B) (hc : c ∈ B)
    (h : light X U n b) (g : light X U n c) : b = c := by
  by_contra ne
  let V := U \ site U n b
  let W := U \ site U n c
  have eq : V ∪ W = U := by
    ext p
    refine ⟨fun m => (mem_union.mp m).elim (fun m => (mem_sdiff.mp m).1)
      (fun m => (mem_sdiff.mp m).1), fun m => ?_⟩
    by_cases d : p ∣ n+1+b
    · refine mem_union_right _ (mem_sdiff.mpr ⟨m,fun e => ?_⟩)
      exact ne (exclusive (sep p m b hb) (sep p m c hc) d (mem_filter.mp e).2)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨m,fun e => d (mem_filter.mp e).2⟩)
  have pos : 0 < Q (V ∩ W) := prod_pos fun p hp =>
    (prime p (mem_sdiff.mp (mem_inter.mp hp).1).1).pos
  have mul : Q U * Q (V ∩ W) = Q V * Q W := by
    unfold Q
    rw [← Finset.prod_union_inter (s₁:=V) (s₂:=W),eq]
  have le : Q U ≤ Q V * Q W := by
    rw [← mul]
    exact Nat.le_mul_of_pos_right _ pos
  have he : Q V * Q W ≤ X := by
    rcases le_total (Q V) (Q W) with l|l
    · exact (Nat.mul_le_mul_right _ l).trans (by simpa only [light,pow_two] using g)
    · exact (Nat.mul_le_mul_left _ l).trans (by simpa only [light,pow_two] using h)
  exact long.not_ge (le.trans he)

theorem block_iff {B U V : Finset ℕ} {n b : ℕ}
    (prime : ∀ p ∈ U, Nat.Prime p) (sep : ∀ p ∈ U, ∀ b ∈ B, b < p)
    (hb : b ∈ B) (sub : V ⊆ U) :
    block B U V n b ↔ hit B U n ∧ V = site U n b := by
  constructor
  · rintro ⟨dv,out⟩
    have inside (p : ℕ) (hp : p ∈ V) : p ∣ n+1+b :=
      dvd_trans (dvd_prod_of_mem (fun t => t) hp) dv
    constructor
    · intro p hp
      by_cases inp : p ∈ V
      · exact ⟨b,hb,inside p inp⟩
      · obtain ⟨c,hc,_,d⟩ := out p (mem_sdiff.mpr ⟨hp,inp⟩)
        exact ⟨c,hc,d⟩
    · ext p
      refine ⟨fun h => mem_filter.mpr ⟨sub h,inside p h⟩, ?_⟩
      intro h
      obtain ⟨hp,d⟩ := mem_filter.mp h
      by_contra np
      obtain ⟨c,hc,ne,e⟩ := out p (mem_sdiff.mpr ⟨hp,np⟩)
      exact ne (exclusive (sep p hp c hc) (sep p hp b hb) e d)
  · rintro ⟨h,rfl⟩
    refine ⟨prod_primes_dvd _ (fun p hp => (prime p (mem_filter.mp hp).1).prime)
      (fun p hp => (mem_filter.mp hp).2),?_⟩
    intro p hp
    obtain ⟨pm,notin⟩ := mem_sdiff.mp hp
    obtain ⟨c,hc,d⟩ := h p pm
    exact ⟨c,hc,fun e => notin (mem_filter.mpr ⟨pm,e ▸ d⟩),d⟩

theorem rows_eq {X : ℕ} {B U : Finset ℕ} {b : ℕ}
    (prime : ∀ p ∈ U, Nat.Prime p) (sep : ∀ p ∈ U, ∀ b ∈ B, b < p)
    (hb : b ∈ B) :
    rows X B U b =
      ∑ n ∈ range X, if hit B U n ∧ light X U n b then (1:ℝ) else 0 := by
  let f (V : Finset ℕ) (n : ℕ) : ℝ :=
    if Q (U \ V)^2 ≤ X ∧ block B U V n b then 1 else 0
  have h (V : Finset ℕ) :
      (if Q (U \ V)^2 ≤ X then
        (((range X).filter fun n => block B U V n b).card : ℝ) else 0) =
      ∑ n ∈ range X, f V n := by
    by_cases e : Q (U \ V)^2 ≤ X
    · simp only [f,e,if_true,true_and,← sum_filter]
      simp
    · simp [f,e]
  unfold rows
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_eq_single_of_mem (site U n b) (mem_powerset.mpr (filter_subset _ _))]
  · have hi : block B U (site U n b) n b ↔ hit B U n := by
      rw [block_iff prime sep hb (show site U n b ⊆ U from filter_subset _ _)]
      simp
    unfold f
    split_ifs with a b c
    · rfl
    · exact (b ⟨hi.mp a.2,a.1⟩).elim
    · exact (a ⟨c.2,hi.mpr c.1⟩).elim
    · rfl
  · intro V hm ne
    simp [f,block_iff prime sep hb (mem_powerset.mp hm),ne]

theorem split {X : ℕ} {B U : Finset ℕ} (long : X < Q U)
    (prime : ∀ p ∈ U, Nat.Prime p) (sep : ∀ p ∈ U, ∀ b ∈ B, b < p) :
    (((range (Q U)).filter fun n => n < X ∧ hit B U n).card : ℝ) =
    (((range X).filter fun n => hit B U n ∧ ∀ b ∈ B, ¬ light X U n b).card : ℝ)
      + ∑ b ∈ B, rows X B U b := by
  have width : ((range (Q U)).filter fun n => n < X ∧ hit B U n) =
      (range X).filter (hit B U) := by
    ext n
    simp only [mem_filter,mem_range]
    exact ⟨fun h => h.2, fun h => ⟨h.1.trans long,h⟩⟩
  have sums : ∑ b ∈ B, rows X B U b =
      ∑ n ∈ range X, ∑ b ∈ B, if hit B U n ∧ light X U n b then (1:ℝ) else 0 := by
    rw [sum_comm (s:=range X)]
    exact sum_congr rfl fun _ hb => rows_eq prime sep hb
  have count (A : ℕ → Prop) [DecidablePred A] :
      (((range X).filter A).card : ℝ) = ∑ n ∈ range X, if A n then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp
  rw [width,sums,count,count,← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : hit B U n
  · by_cases e : ∀ b ∈ B, ¬ light X U n b
    · have z : ∑ b ∈ B, (if hit B U n ∧ light X U n b then (1:ℝ) else 0) = 0 :=
        sum_eq_zero fun b hb => by simp [e b hb]
      rw [if_pos h, if_pos (And.intro h e), z, add_zero]
    · obtain ⟨b,hb,g⟩ := by push Not at e; exact e
      have ne : ¬ ∀ c ∈ B, ¬ light X U n c := fun t => t b hb g
      rw [sum_eq_single_of_mem b hb]
      · simp [h,ne,g]
      · intro c hc ce
        have no : ¬ light X U n c := fun k => ce (unique long prime sep hc hb k g)
        simp [no]
  · simp [h]

end Anchor396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro X B U
  dsimp only
  intro long prime sep
  have h := Anchor396.split (X:=X) (B:=B) (U:=U) long prime sep
  simp only [Anchor396.rows, Anchor396.block, Anchor396.hit, Anchor396.light, Anchor396.site, Anchor396.Q] at h
  have coherent (a : ℕ → Prop) (i j : DecidablePred a) :
      @Finset.filter ℕ a i = @Finset.filter ℕ a j := by
    rw [Subsingleton.elim i j]
  convert h using 1 <;> congr! <;> exact coherent _ _ _
