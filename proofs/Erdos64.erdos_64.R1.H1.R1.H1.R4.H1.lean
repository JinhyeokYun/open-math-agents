import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R4
import Mathlib.Data.ZMod.Basic

/-!
# Filling even residues and absorbing absolute errors

Take one choice per position. In the cyclic group modulo h, adding the
next menu either increases the number of available residues or leaves
the old set invariant under every menu difference. In the latter case
the given signed combination makes it invariant under translation by two.
After at most h-1 positions the set contains every even residue.

A residue representative may use large positive and negative choices.
The absolute bounds leave enough room on both sides of a progression
to absorb that uncertainty without changing the requested integer.
-/

namespace CycleResidues
open Finset
open scoped Classical

variable {n h : ℕ} [NeZero h]

def choices (h : ℕ) [NeZero h] (g : Fin n → Fin 5 → ℤ) (s : Finset (Fin n)) :
    Finset (ZMod h) :=
  univ.image (fun x : Fin n → Fin 5 => ((∑ i ∈ s, g i (x i) : ℤ) : ZMod h))

lemma grow (g : Fin n → Fin 5 → ℤ) (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s)
    (a : Fin 5) :
    (choices h g s).image (fun v => v + (g i a : ZMod h)) ⊆ choices h g (insert i s) := by
  intro z hz
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  obtain ⟨x,_,rfl⟩ := mem_image.mp hv
  refine mem_image.mpr ⟨fun j => if j = i then a else x j,mem_univ _,?_⟩
  have he : (∑ j ∈ s, g j (if j = i then a else x j)) = ∑ j ∈ s, g j (x j) :=
    sum_congr rfl (fun j hj => by rw [if_neg (ne_of_mem_of_not_mem hj hi)])
  simp only [sum_insert hi, ↓reduceIte, he, Int.cast_add]
  exact add_comm _ _

lemma zero (g : Fin n → Fin 5 → ℤ) (hg : ∀ i, g i 0 = 0) (s : Finset (Fin n)) :
    (0 : ZMod h) ∈ choices h g s := by
  exact mem_image.mpr ⟨fun _ => 0,mem_univ _,by simp [hg]⟩

lemma count (g : Fin n → Fin 5 → ℤ) (hg : ∀ i, g i 0 = 0)
    (hd : ∀ i, ∃ a b c d, g i a - g i b + (g i c - g i d) = 2)
    (s : Finset (Fin n)) :
    s.card + 1 ≤ (choices h g s).card ∨
    ∀ k : ℕ, 2 * (k : ZMod h) ∈ choices h g s := by
  induction s using Finset.induction_on with
  | empty =>
    left
    simpa using card_pos.mpr (show (choices h g ∅).Nonempty from ⟨0,zero g hg ∅⟩)
  | @insert i s hi ih =>
    have sub : choices h g s ⊆ choices h g (insert i s) := by
      intro x hx
      exact grow g s i hi 0 (mem_image.mpr ⟨x,hx,by simp [hg]⟩)
    rcases ih with large | full
    · by_cases bigger : (choices h g s).card < (choices h g (insert i s)).card
      · left
        rw [card_insert_of_notMem hi]
        omega
      right
      have stable (a : Fin 5) :
          (choices h g s).image (fun v => v + (g i a : ZMod h)) = choices h g (insert i s) := by
        apply eq_of_subset_of_card_le (grow g s i hi a)
        rw [card_image_of_injective _ (fun _ _ he => add_right_cancel he)]
        exact le_of_not_gt bigger
      have shift (a b : Fin 5) (v : ZMod h) (hv : v ∈ choices h g (insert i s)) :
          v + ((g i a : ZMod h) - g i b) ∈ choices h g (insert i s) := by
        rw [← stable b] at hv
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
        rw [← stable a]
        exact mem_image.mpr ⟨x,hx,by abel⟩
      obtain ⟨a,b,c,d,rel⟩ := hd i
      have eq : (g i a : ZMod h) - g i b + ((g i c : ZMod h) - g i d) = 2 := by
        simpa only [Int.cast_add,Int.cast_sub,Int.cast_ofNat] using
          congrArg (fun z : ℤ => (z : ZMod h)) rel
      intro k
      induction k with
      | zero => simpa using (zero (h:=h) g hg (insert i s))
      | succ k hk =>
        have hnext := shift c d _ (shift a b _ hk)
        rw [add_assoc, eq] at hnext
        simpa only [Nat.cast_succ, mul_add, mul_one] using hnext
    · exact Or.inr (fun k => sub (full k))

lemma cover (g : Fin n → Fin 5 → ℤ) (hg : ∀ i, g i 0 = 0)
    (hd : ∀ i, ∃ a b c d, g i a - g i b + (g i c - g i d) = 2)
    (hn : h ≤ n+1) (k : ℕ) : 2 * (k : ZMod h) ∈ choices h g univ := by
  rcases count (h:=h) g hg hd univ with big | done
  · have card : (choices h g univ).card = Fintype.card (ZMod h) := by
      apply le_antisymm (card_le_univ _)
      rw [ZMod.card]
      simpa only [card_univ, Fintype.card_fin] using le_trans hn
        (show n+1 ≤ (choices h g univ).card by simpa using big)
    rw [eq_univ_of_card _ card]
    exact mem_univ _
  exact done k

lemma fill (n h : ℕ) (g : Fin n → Fin 5 → ℤ) (w : Fin n → ℤ)
    (hh : 0 < h) (hn : h ≤ n + 1)
    (hg : ∀ i, g i 0 = 0 ∧ (∀ t, -(w i) ≤ g i t ∧ g i t ≤ w i) ∧
      ∃ a b c d, g i a - g i b + (g i c - g i d) = 2)
    (N z : ℤ) (hz : 2 ∣ z) (hl : ∑ i, w i ≤ z) (hu : z ≤ (h:ℤ)*N - ∑ i, w i) :
    ∃ (j : ℤ) (x : Fin n → Fin 5), 0 ≤ j ∧ j ≤ N ∧ z = (h:ℤ)*j + ∑ i, g i (x i) := by
  let : NeZero h := ⟨Nat.ne_of_gt hh⟩
  have hw : 0 ≤ ∑ i, w i := sum_nonneg (fun i _ => by
    have := (hg i).2.1 0
    omega)
  have key : (z : ZMod h) ∈ choices h g univ := by
    obtain ⟨k,rfl⟩ := hz
    have hk : (k.toNat : ℤ) = k := by omega
    have cast : (k.toNat : ZMod h) = (k : ZMod h) := by
      rw [← Int.cast_natCast, hk]
    simpa only [Int.cast_mul, Int.cast_ofNat, cast] using
      cover g (fun i => (hg i).1) (fun i => (hg i).2.2) hn k.toNat
  obtain ⟨x,_,hx⟩ := mem_image.mp key
  obtain ⟨j,hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ z h).mp hx
  have upper : (∑ i, g i (x i)) ≤ ∑ i, w i := sum_le_sum (fun i _ => ((hg i).2.1 _).2)
  have lower : -(∑ i, w i) ≤ ∑ i, g i (x i) := by
    rw [← sum_neg_distrib]
    exact sum_le_sum (fun i _ => ((hg i).2.1 _).1)
  have pos : 0 < (h:ℤ) := by omega
  refine ⟨j,x,(Int.mul_le_mul_left pos).mp ?_,(Int.mul_le_mul_left pos).mp ?_,?_⟩
  · rw [mul_zero]
    omega
  · omega
  · omega

end CycleResidues

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R4.H1 := by
  intro n h g w hh hn hg B N z hz hl hu
  exact CycleResidues.fill n h g w hh hn hg N z hz hl hu
