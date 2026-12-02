import Mathlib

namespace ThreeSquareCensus

inductive Kind | nonnegative | positive | distinct deriving DecidableEq

def ordered (k : Kind) (a b c : ℕ) : Bool :=
  match k with
  | .nonnegative => decide (a≤b ∧ b≤c)
  | .positive => decide (0<a ∧ a≤b ∧ b≤c)
  | .distinct => decide (0<a ∧ a<b ∧ b<c)

abbrev Triple := ℕ × ℕ × ℕ

def box (k : Kind) (width n : ℕ) : Finset Triple :=
  ((Finset.range width ×ˢ Finset.range width ×ˢ Finset.range width).filter
    (fun t => ordered k t.1 t.2.1 t.2.2 ∧ t.1^2+t.2.1^2+t.2.2^2=n))

private abbrev Summary := ℕ × ℕ

private def merge (x y : Summary) : Summary :=
  (x.1 ||| y.1, (x.2 ||| y.2) ||| (x.1 &&& y.1))

private def scan (f : ℕ → Summary) : ℕ → Summary
  | 0 => (0,0)
  | k+1 => merge (scan f k) (f k)

private def tracks (h : Summary) (n k : ℕ) : Prop :=
  (h.1.testBit n = true ↔ 0<k) ∧ (h.2.testBit n = true ↔ 1<k)

private theorem merge_tracks {x y : Summary} {n a b : ℕ}
    (hx : tracks x n a) (hy : tracks y n b) : tracks (merge x y) n (a+b) := by
  obtain ⟨x₁,x₂⟩ := hx
  obtain ⟨y₁,y₂⟩ := hy
  simp only [tracks,merge,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
    x₁,x₂,y₁,y₂]
  omega

private theorem scan_tracks {f : ℕ → Summary} {g : ℕ → ℕ} {n : ℕ}
    (h : ∀ i, tracks (f i) n (g i)) (w : ℕ) :
    tracks (scan f w) n (∑ i ∈ Finset.range w, g i) := by
  induction w with
  | zero => simp [scan, tracks]
  | succ w ih => rw [Finset.sum_range_succ]; exact merge_tracks ih (h w)

private def single (k : Kind) (a b c : ℕ) : Summary :=
  if ordered k a b c then (2^(a^2+b^2+c^2),0) else (0,0)

private theorem single_tracks (k : Kind) (a b c n : ℕ) : tracks (single k a b c) n
    (if ordered k a b c ∧ a^2+b^2+c^2=n then 1 else 0) := by
  by_cases yes : ordered k a b c
  · by_cases e : a^2+b^2+c^2=n <;> simp [tracks,single,yes,e]
  · simp [tracks,single,yes]

private def table (k : Kind) (w : ℕ) : Summary :=
  scan (fun a => scan (fun b => scan (single k a b) w) w) w

def uniqueMask (k : Kind) (w : ℕ) : ℕ := (table k w).1 ^^^ (table k w).2

private theorem unique_of_tracks {h : Summary} {n t : ℕ} (exactCount : tracks h n t) :
    (h.1 ^^^ h.2).testBit n = true ↔ t=1 := by
  obtain ⟨s,m⟩ := exactCount
  rw [Nat.testBit_xor]
  cases e₁ : h.1.testBit n <;> cases e₂ : h.2.testBit n <;> simp_all <;> omega

theorem unique_bit (k : Kind) (w n : ℕ) :
    (uniqueMask k w).testBit n = true ↔ (box k w n).card=1 := by
  have h := scan_tracks (fun a => scan_tracks (fun b => scan_tracks
    (fun c => single_tracks k a b c n) w) w) w
  have card : (box k w n).card = ∑ a ∈ Finset.range w, ∑ b ∈ Finset.range w, ∑ c ∈ Finset.range w,
      if ordered k a b c ∧ a^2+b^2+c^2=n then 1 else 0 := by
    simp only [box,Finset.card_filter,Finset.sum_product]
  rw [← card] at h
  change tracks (table k w) n (box k w n).card at h
  exact unique_of_tracks h

theorem boxes_eq (k : Kind) {w n : ℕ} (hw : n < w^2) :
    box k (n+1) n = box k w n := by
  ext ⟨a,b,c⟩
  simp only [box,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  constructor <;> rintro ⟨⟨A,B,C⟩,ord,e⟩ <;> refine ⟨⟨?_,?_,?_⟩,ord,e⟩
  all_goals by_contra! bad; nlinarith [Nat.mul_le_mul bad bad]

#print axioms unique_bit
#print axioms boxes_eq

end ThreeSquareCensus
