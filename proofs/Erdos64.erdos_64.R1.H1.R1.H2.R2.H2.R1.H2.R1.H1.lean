import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H2_R2_H2_R1_H2_R1
import Mathlib.Combinatorics.SetFamily.Shatter

/-
# Independent signed changes from bounded alphabets

Encode a q-letter word of length n by a subset of n rows of bits.
Call a row complete when all its bits are in the subset. Give the
subset weight 2 for every incomplete row and 1 for every complete row,
multiplicatively. The total weight is (2*q-1)^n.

By the Sauer-Shelah inequality in Mathlib, if all sets shattered by a
color class have at most k complete rows, the size of that class times
2^n is at most 2^k*(2*q-1)^n. For colors given by the sum, sufficiently
many words force k complete rows in one monochromatic trace.

On these rows prescribe each negative choice in the trace and replace
it by the positive one. This gives independent first differences at a
common center. Iterate on the alphabet of differences. After d further
iterations the alphabet gives signed sums of 2^d differences. Finally
use the symmetry of such sums to grow an interval in both directions.
-/

open Finset
open scoped Classical
namespace SignedLengths
section Bits
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

def letter (x : Finset (ι × σ)) (i : ι) : Finset σ :=
  univ.filter fun a => (i,a) ∈ x

def graphSet (w : ι → Finset σ) : Finset (ι × σ) :=
  univ.filter fun p => p.2 ∈ w p.1

@[simp] theorem letter_graph (w : ι → Finset σ) : letter (graphSet w) = w := by
  funext i
  ext a
  simp [letter, graphSet]

@[simp] theorem graph_letter (x : Finset (ι × σ)) : graphSet (letter x) = x := by
  ext ⟨i, a⟩
  simp [letter, graphSet]

def complete (x : Finset (ι × σ)) : Finset ι :=
  univ.filter fun i => letter x i = univ

def cost (w : Finset σ) : ℕ := if w = univ then 1 else 2

theorem letter_cost (σ : Type) [Fintype σ] [DecidableEq σ] :
    ∑ w : Finset σ, cost w = 2 * Fintype.card (Finset σ) - 1 := by
  have h : (∑ w : Finset σ, cost w) + 1 = 2 * Fintype.card (Finset σ) := by
    calc
      _ = (∑ w : Finset σ, cost w) + ∑ w : Finset σ, (if w = univ then 1 else 0) := by
        simp
      _ = ∑ _w : Finset σ, (2 : ℕ) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro w _
        by_cases hw : w = univ <;> simp [cost, hw]
      _ = _ := by rw [sum_const, card_univ, smul_eq_mul, Nat.mul_comm]
  omega

theorem total_cost (ι σ : Type) [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ] :
    (∑ x : Finset (ι × σ), ∏ i, cost (letter x i)) =
      (2 * Fintype.card (Finset σ) - 1) ^ Fintype.card ι := by
  calc
    _ = ∑ w : ι → Finset σ, ∏ i, cost (w i) := by
      refine sum_bij' (fun x _ => letter x) (fun w _ => graphSet w) ?_ ?_ ?_ ?_ ?_
      · exact fun _ _ => mem_univ _
      · exact fun _ _ => mem_univ _
      · exact fun _ _ => graph_letter _
      · exact fun _ _ => letter_graph _
      · exact fun _ _ => rfl
    _ = ∏ _i : ι, ∑ w : Finset σ, cost w := by
      exact (Fintype.prod_sum (κ := fun _ : ι => Finset σ) (fun _ w => cost w)).symm
    _ = _ := by rw [letter_cost, prod_const, card_univ]

theorem word_cost (x : Finset (ι × σ)) :
    2 ^ (complete x).card * (∏ i, cost (letter x i)) = (2 : ℕ) ^ Fintype.card ι := by
  calc
    _ = (∏ i ∈ complete x, (2:ℕ)) * ∏ i, cost (letter x i) := by rw [prod_const]
    _ = ∏ _i : ι, (2 : ℕ) := by
      unfold complete
      rw [prod_filter, ← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      by_cases h : letter x i = univ <;> simp [cost,h]
    _ = _ := by rw [prod_const, card_univ]

theorem block_mass (F : Finset (Finset (ι × σ))) (k : ℕ)
    (hsmall : ∀ x ∈ F.shatterer, (complete x).card ≤ k) :
    F.card * 2 ^ Fintype.card ι ≤
      2 ^ k * (2 * Fintype.card (Finset σ) - 1) ^ Fintype.card ι := by
  calc
    _ ≤ F.shatterer.card * 2 ^ Fintype.card ι :=
      Nat.mul_le_mul_right _ (card_le_card_shatterer F)
    _ = ∑ _x ∈ F.shatterer, (2:ℕ) ^ Fintype.card ι := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ F.shatterer, 2 ^ k * ∏ i, cost (letter x i) := by
      apply sum_le_sum
      intro x hx
      rw [← word_cost x]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (hsmall x hx))
    _ ≤ ∑ x : Finset (ι × σ), 2 ^ k * ∏ i, cost (letter x i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; exact Nat.zero_le _)
    _ = _ := by rw [← mul_sum, total_cost]

def many (n q b k : ℕ) : Prop :=
  (b+1) * (2^k * (2*q-1)^n) < (2*q)^n

theorem block_trace (k b : ℕ) (f : (ι → Finset σ) → ℕ)
    (hfb : ∀ x, f x ≤ b)
    (h : many (Fintype.card ι) (Fintype.card (Finset σ)) b k) :
    ∃ y : Finset ι, k < y.card ∧ ∃ j, ∀ v : ι → Finset σ,
        ∃ x, f x = j ∧ ∀ i ∈ y, x i = v i := by
  by_contra! bad
  let w : Finset (ι × σ) → ℕ := fun x => f (letter x)
  have split := sum_fiberwise_of_maps_to (s := univ) (t := range (b+1))
      (g := w) (fun a _ => mem_range.mpr (Nat.lt_succ_of_le (hfb _)))
      (fun _ => (1:ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at split
  unfold many at h
  apply (Nat.not_le.mpr h)
  calc
    _ = (univ : Finset (Finset (ι × σ))).card * 2 ^ Fintype.card ι := by
      rw [card_univ, Fintype.card_finset, Fintype.card_finset, Fintype.card_prod,
          Nat.mul_comm (Fintype.card ι), pow_mul, mul_pow, Nat.mul_comm]
    _ = ∑ j ∈ range (b+1), (univ.filter fun a => w a = j).card * 2 ^ Fintype.card ι := by
      rw [← sum_mul, split]
    _ ≤ ∑ _j ∈ range (b+1), 2 ^ k *
        (2 * Fintype.card (Finset σ) - 1) ^ Fintype.card ι := by
      apply sum_le_sum
      intro j _
      apply block_mass
      intro u hu
      by_contra! hlt
      obtain ⟨v, hv⟩ := bad (complete u) hlt j
      obtain ⟨x, hx, hxu⟩ := (mem_shatterer.mp hu) (show u ∩ graphSet v ⊆ u from inter_subset_left)
      obtain ⟨i, hi, hne⟩ := hv (letter x) (mem_filter.mp hx).2
      apply hne
      have hw := (mem_filter.mp hi).2
      ext a
      have ha : (i,a) ∈ u := by
        have hh : a ∈ letter u i := by rw [hw]; exact mem_univ _
        exact (mem_filter.mp hh).2
      have hh := Finset.ext_iff.mp hxu (i,a)
      simpa [ha, letter, graphSet] using hh
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]
end Bits

variable {ι τ : Type} [DecidableEq ι] [Fintype τ] [Nonempty τ]

theorem select_diff (s : Finset ι) (g : ι → τ → ℤ) (k B e : ℕ)
    (ha : Fintype.card τ = 2 ^ e)
    (hg : ∀ i ∈ s, ∀ z, -(B:ℤ) ≤ g i z ∧ g i z ≤ B)
    (hh : many s.card (Fintype.card τ) (2 * (s.card * B)) k) :
    ∃ t ⊆ s, t.card = k ∧ ∃ j : ℤ, ∀ f h : ι → τ, ∃ x : ι → τ,
      ∑ i ∈ s, g i (x i) = j + ∑ i ∈ t, (g i (f i) - g i (h i)) := by
  have hs : Fintype.card (Finset (Fin e)) = Fintype.card τ := by
    rw [Fintype.card_finset, Fintype.card_fin, ha]
  let emb : Finset (Fin e) ≃ τ := Fintype.equivOfCardEq hs
  let d : τ := Classical.choice inferInstance
  let word := fun (v : s → Finset (Fin e)) (i : ι) =>
    if hi : i ∈ s then emb (v ⟨i,hi⟩) else d
  let c := fun v => ∑ i ∈ s, g i (word v i)
  have bound (v : s → Finset (Fin e)) :
      -((s.card * B : ℕ) : ℤ) ≤ c v ∧ c v ≤ ((s.card * B : ℕ) : ℤ) := by
    constructor
    · calc
        _ = ∑ _i ∈ s, -(B:ℤ) := by simp [sum_const]
        _ ≤ _ := sum_le_sum fun i hi => (hg i hi _).1
    · calc
        _ ≤ ∑ _i ∈ s, (B:ℤ) := sum_le_sum fun i hi => (hg i hi _).2
        _ = _ := by simp
  let col := fun v => (c v + ((s.card * B : ℕ) : ℤ)).toNat
  have colb (v) : col v ≤ 2 * (s.card * B) := by
    have := bound v
    unfold col
    omega
  have h₀ : many (Fintype.card s) (Fintype.card (Finset (Fin e))) (2*(s.card*B)) k := by
    simpa only [Fintype.card_coe, hs] using hh
  obtain ⟨y,hy,j,hj⟩ := block_trace k (2*(s.card*B)) col colb h₀
  obtain ⟨z,hzy,hz⟩ := exists_subset_card_eq hy.le
  let t : Finset ι := z.image Subtype.val
  have hts : t ⊆ s := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact a.property
  have ht : t.card = k := (card_image_of_injective _ Subtype.val_injective).trans hz
  refine ⟨t, hts, ht, (j:ℤ) - ((s.card * B : ℕ) : ℤ), ?_⟩
  intro f h
  obtain ⟨v,hv,hval⟩ := hj (fun i => emb.symm (h i.val))
  have hw (i : ι) (hi : i ∈ t) : word v i = h i := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    simp [word,a.property,hval a (hzy ha)]
  have hc : c v = (j:ℤ) - ((s.card * B : ℕ) : ℤ) := by
    have := bound v
    unfold col at hv
    omega
  refine ⟨fun i => if i ∈ t then f i else word v i, ?_⟩
  let Δ := fun i => g i (f i) - g i (h i)
  calc
    _ = ∑ i ∈ s, (g i (word v i) + if i ∈ t then Δ i else 0) := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ t
      · simp only [hi, if_true, hw i hi, Δ]
        omega
      · simp [hi]
    _ = _ := by
      rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr hts]
      rw [← hc]

def room : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | 0,n,q,B,k => many n q (2*(n*B)) k
  | d+1,n,q,B,k => ∃ l, many n q (2*(n*B)) l ∧ room d l (q*q) (B+B) k

def diffCode : ℕ → {α : Type} → (α → ℤ) → ℤ → Prop
  | 0, _, g, z => ∃ a b, g a - g b = z
  | d+1, α, g, z => diffCode d (α := α × α) (fun p => g p.1 - g p.2) z

theorem project (d : ℕ) (s : Finset ι) (g : ι → τ → ℤ) (k B e : ℕ)
    (ha : Fintype.card τ = 2 ^ e)
    (hg : ∀ i ∈ s, ∀ z, -(B:ℤ) ≤ g i z ∧ g i z ≤ B)
    (hh : room d s.card (Fintype.card τ) B k) :
    ∃ t ⊆ s, t.card = k ∧ ∃ j : ℤ, ∀ z : ι → ℤ, (∀ i ∈ t, diffCode d (g i) (z i)) →
      ∃ x : ι → τ, (∑ i ∈ s, g i (x i)) = j + ∑ i ∈ t, z i := by
  induction d generalizing τ s B e with
  | zero =>
    obtain ⟨t,ht,hk,j,hj⟩ := select_diff s g k B e ha hg hh
    refine ⟨t,ht,hk,j,?_⟩
    intro z hz
    have choose_pair (i : ι) : ∃ p : τ × τ, i ∈ t → g i p.1 - g i p.2 = z i := by
      by_cases hi : i ∈ t
      · obtain ⟨a,b,hab⟩ := hz i hi
        exact ⟨(a,b), fun _ => hab⟩
      · exact ⟨Classical.choice inferInstance, fun h => (hi h).elim⟩
    choose p hp using choose_pair
    obtain ⟨x,hx⟩ := hj (fun i => (p i).1) (fun i => (p i).2)
    exact ⟨x,hx.trans (congrArg (fun a => j + a) (sum_congr rfl hp))⟩
  | succ d ih =>
    obtain ⟨l,hs,hl⟩ := hh
    obtain ⟨u,hu,hk,j,hj⟩ := select_diff s g l B e ha hg hs
    let f := fun (i : ι) (p : τ × τ) => g i p.1 - g i p.2
    have hf : ∀ i ∈ u, ∀ p, -((B+B:ℕ):ℤ) ≤ f i p ∧ f i p ≤ ((B+B:ℕ):ℤ) := by
      intro i hi p
      have h₁ := hg i (hu hi) p.1
      have h₂ := hg i (hu hi) p.2
      unfold f
      omega
    have he : Fintype.card (τ × τ) = 2 ^ (e + e) := by
      rw [Fintype.card_prod, ha, pow_add]
    have hr : room d u.card (Fintype.card (τ × τ)) (B+B) k := by
      rw [hk, Fintype.card_prod]
      exact hl
    obtain ⟨t,ht,hkt,v,hv⟩ := ih u f (B+B) (e+e) he hf hr
    refine ⟨t,ht.trans hu,hkt,j+v,?_⟩
    intro z hz
    obtain ⟨p,hp⟩ := hv z hz
    obtain ⟨x,hx⟩ := hj (fun i => (p i).1) (fun i => (p i).2)
    refine ⟨x,hx.trans ?_⟩
    rw [add_assoc, ← hp]

def fourDiff (g : τ → ℤ) (z : ℤ) : Prop :=
  ∃ a b c d e f h i, g a - g b + (g c - g d) + (g e - g f) + (g h - g i) = z

omit [Fintype τ] [Nonempty τ] in
theorem four_is_code {g : τ → ℤ} {z : ℤ} (hv : fourDiff g z) : diffCode 2 g z := by
  obtain ⟨a,b,c,d,e,f,h,i,rfl⟩ := hv
  refine ⟨((a,b),(d,c)),((f,e),(h,i)),?_⟩
  dsimp
  ring

theorem signed_four (s : Finset ι) (g : ι → τ → ℤ) (k B e : ℕ)
    (ha : Fintype.card τ = 2 ^ e)
    (hg : ∀ i ∈ s, ∀ z, -(B:ℤ) ≤ g i z ∧ g i z ≤ B)
    (hh : room 2 s.card (Fintype.card τ) B k) :
    ∃ t ⊆ s, t.card = k ∧ ∃ j : ℤ, ∀ z : ι → ℤ, (∀ i ∈ t, fourDiff (g i) (z i)) →
      ∃ x : ι → τ, (∑ i ∈ s, g i (x i)) = j + ∑ i ∈ t, z i := by
  obtain ⟨t,ht,hk,j,hj⟩ := project 2 s g k B e ha hg hh
  exact ⟨t,ht,hk,j,fun z hz => hj z (fun i hi => four_is_code (hz i hi))⟩

theorem band (s : Finset ι) (L T : ℤ) (v : ι → ℤ) (_hL : 0 ≤ L) (hT : 0 ≤ T)
    (hv : ∀ i ∈ s, T ≤ v i ∧ v i ≤ L + 1) (u : ℤ)
    (lo : -(s.card:ℤ)*T ≤ u) (hi : u ≤ L + (s.card:ℤ)*T) :
    ∃ q : ℤ, 0 ≤ q ∧ q ≤ L ∧ ∃ z : ι → ℤ,
      (∀ i ∈ s, z i = -v i ∨ z i = 0 ∨ z i = v i) ∧ q + ∑ i ∈ s, z i = u := by
  induction s using Finset.induction_on generalizing u with
  | empty =>
    simp only [card_empty, Nat.cast_zero, neg_zero, zero_mul, add_zero] at lo hi
    exact ⟨u,lo,hi,fun _ => 0, by simp⟩
  | @insert a s ha ih =>
    have h₀ := hv a (mem_insert_self _ _)
    rw [card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, neg_mul, add_mul, one_mul] at lo
    rw [card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hi
    have hnon : 0 ≤ (s.card:ℤ)*T := mul_nonneg (by omega) hT
    have shift : ∃ b : ℤ, (b = -v a ∨ b = 0 ∨ b = v a) ∧
        -(s.card:ℤ)*T ≤ u-b ∧ u-b ≤ L + (s.card:ℤ)*T := by
      rw [neg_mul]
      by_cases low : u < -((s.card:ℤ)*T)
      · exact ⟨-v a,Or.inl rfl,by omega⟩
      by_cases high : L + (s.card:ℤ)*T < u
      · exact ⟨v a,Or.inr (Or.inr rfl),by omega⟩
      exact ⟨0,Or.inr (Or.inl rfl),by omega⟩
    obtain ⟨b,hb,hlo,hhi⟩ := shift
    obtain ⟨q,hq,hq',z,hz,eq⟩ := ih (fun i hi => hv i (mem_insert_of_mem hi)) (u-b) hlo hhi
    refine ⟨q,hq,hq',fun i => if i = a then b else z i,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hin
      · simpa only [if_true] using hb
      simpa only [if_neg (ne_of_mem_of_not_mem hin ha)] using hz i hin
    · rw [sum_insert ha, if_pos rfl]
      have he : (∑ i ∈ s, if i = a then b else z i) = ∑ i ∈ s, z i :=
        sum_congr rfl (fun i hi => if_neg (ne_of_mem_of_not_mem hi ha))
      rw [he]
      omega

theorem signed_band (s : Finset ι) (g : ι → τ → ℤ) (k B e : ℕ)
    (ha : Fintype.card τ = 2 ^ e)
    (hg : ∀ i ∈ s, ∀ z, -(B:ℤ) ≤ g i z ∧ g i z ≤ B)
    (hh : room 2 s.card (Fintype.card τ) B k) :
    ∃ t ⊆ s, t.card = k ∧ ∃ j : ℤ,
      (∃ x : ι → τ, (∑ i ∈ s, g i (x i)) = j) ∧
      (∀ z : ι → ℤ, (∀ i ∈ t, fourDiff (g i) (z i)) →
        ∃ x : ι → τ, (∑ i ∈ s, g i (x i)) = j + ∑ i ∈ t, z i) ∧
      ∀ (d L T : ℤ) (v : ι → ℤ), 0 ≤ L → 0 ≤ T →
        (∀ i ∈ t, T ≤ v i ∧ v i ≤ L + 1 ∧ fourDiff (g i) (d * v i)) →
        ∀ u : ℤ, -(k:ℤ)*T ≤ u → u ≤ L + (k:ℤ)*T →
        ∃ q : ℤ, 0 ≤ q ∧ q ≤ L ∧ ∃ x : ι → τ, (∑ i ∈ s, g i (x i)) = j + d * (u - q) := by
  obtain ⟨t,ht,hk,j,hj⟩ := signed_four s g k B e ha hg hh
  have zero (i : ι) : fourDiff (g i) 0 := by
    let a : τ := Classical.choice inferInstance
    exact ⟨a,a,a,a,a,a,a,a,by simp⟩
  refine ⟨t,ht,hk,j,?_,hj,?_⟩
  · simpa using hj (fun _ => 0) (fun i _ => zero i)
  intro d L T v hL hT hv u lo hi
  obtain ⟨q,hq,hq',z,hz,eq⟩ := band t L T v hL hT
    (fun i hi => ⟨(hv i hi).1,(hv i hi).2.1⟩) u (by rw [hk]; exact lo) (by rw [hk]; exact hi)
  refine ⟨q,hq,hq',?_⟩
  have code (i : ι) (hi : i ∈ t) : fourDiff (g i) (d * z i) := by
    have hv' := (hv i hi).2.2
    rcases hz i hi with hm | hm | hm
    · obtain ⟨a,b,c,e,f,h,r,w,eq⟩ := hv'
      refine ⟨b,a,e,c,h,f,w,r,?_⟩
      rw [hm,mul_neg,← eq]
      ring
    · rw [hm,mul_zero]
      exact zero i
    · rwa [hm]
  obtain ⟨x,hx⟩ := hj (fun i => d * z i) code
  refine ⟨x,?_⟩
  rw [← mul_sum] at hx
  rwa [← eq,add_sub_cancel_left]

end SignedLengths

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro ι τ _ _ _ s g k B e ha hg q M four a b h₀ h₁ h₂
  exact SignedLengths.signed_band s g k B e ha hg ⟨a,h₀,b,h₁,h₂⟩
