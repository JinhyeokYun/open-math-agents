import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H2_R2_H2_R1
import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# Four choices per site and an interval of path lengths

Color subsets X of the reserve by their sum when X uses C and its complement
uses A. If no fiber shatters more than k sites, the weighted powerset sum
with weight 2^(r-|X|) bounds each fiber by 2^k * (3/2)^r, a contradiction.
For one shattered set Y fix a second choice of D on Y and A elsewhere.
With the four local lengths the cost at a site is the sum of the two choices
minus A, with an extra saving of exactly two on X ∩ Y. Hence a fiber gives
an unbroken arithmetic progression of step two. A separate parity option
and the spans of the remaining blocks extend this to a full interval.

The counting input is the Sauer-Shelah lemma in Mathlib. No coordinate
has to admit two individual choices differing by two.
-/

open Finset
open scoped Classical
namespace BlockLengths

variable {ι : Type} [DecidableEq ι]

private theorem mass_bound (s : Finset ι) (k : ℕ) (F : Finset (Finset ι))
    (hF : F ⊆ s.powerset) (hsmall : ∀ u ∈ F.shatterer, u.card ≤ k) :
    F.card * 2 ^ s.card ≤ 2 ^ k * 3 ^ s.card := by
  have sub : F.shatterer ⊆ s.powerset := by
    intro u hu
    obtain ⟨v, hv, huv⟩ := (mem_shatterer.mp hu).exists_superset
    exact mem_powerset.mpr (huv.trans (mem_powerset.mp (hF hv)))
  calc
    F.card * 2 ^ s.card ≤ F.shatterer.card * 2 ^ s.card :=
      Nat.mul_le_mul_right _ (card_le_card_shatterer F)
    _ = ∑ _u ∈ F.shatterer, (2 : ℕ) ^ s.card := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ u ∈ F.shatterer, 2 ^ k * 2 ^ (s.card - u.card) := by
      apply sum_le_sum
      intro u hu
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by have := hsmall u hu; omega)
    _ ≤ ∑ u ∈ s.powerset, 2 ^ k * 2 ^ (s.card - u.card) :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; exact Nat.zero_le _)
    _ = 2 ^ k * 3 ^ s.card := by
      rw [← mul_sum]
      congr 1
      simpa using (sum_pow_mul_eq_add_pow (1 : ℕ) 2 s)

private theorem large_trace (s : Finset ι) (k b : ℕ) (f : Finset ι → ℕ)
    (hfb : ∀ x ∈ s.powerset, f x ≤ b)
    (h : (b + 1) * (2 ^ k * 3 ^ s.card) < 4 ^ s.card) :
    ∃ y ⊆ s, k < y.card ∧ ∃ j, ∀ v ⊆ y, ∃ x ⊆ s, f x = j ∧ y ∩ x = v := by
  by_contra! bad
  have split := sum_fiberwise_of_maps_to (s := s.powerset) (t := range (b+1))
      (g := f) (fun a ha => mem_range.mpr (Nat.lt_succ_of_le (hfb _ ha)))
      (fun _ => (1:ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at split
  apply (Nat.not_le.mpr h)
  calc
    4 ^ s.card = s.powerset.card * 2 ^ s.card := by
      rw [card_powerset, ← mul_pow]
      rfl
    _ = ∑ j ∈ range (b+1), (s.powerset.filter fun a => f a = j).card * 2 ^ s.card := by
      rw [← sum_mul, split]
    _ ≤ ∑ _j ∈ range (b+1), 2 ^ k * 3 ^ s.card := by
      apply sum_le_sum
      intro j _
      apply mass_bound s k _ (filter_subset _ _)
      intro u hu
      have hu' := mem_shatterer.mp hu
      obtain ⟨w, hw, huw⟩ := hu'.exists_superset
      have us := huw.trans (mem_powerset.mp (mem_filter.mp hw).1)
      by_contra! hlt
      obtain ⟨v, hv, hv'⟩ := bad u us hlt j
      obtain ⟨x, hx, hxu⟩ := hu' hv
      exact hv' x (mem_powerset.mp (mem_filter.mp hx).1) (mem_filter.mp hx).2 hxu
    _ = (b+1) * (2 ^ k * 3 ^ s.card) := by rw [sum_const, card_range, smul_eq_mul]

private def attainable (P : ι → ℕ → Prop) (s : Finset ι) (n : ℕ) : Prop :=
  ∃ f : ι → ℕ, (∀ i ∈ s, P i (f i)) ∧ ∑ i ∈ s, f i = n

private theorem four_options (s : Finset ι) (P : ι → ℕ → Prop) (k h : ℕ)
    (a b c d : ι → ℕ)
    (opts : ∀ i ∈ s, P i (a i) ∧ P i (b i) ∧ P i (c i) ∧ P i (d i) ∧
        a i + b i + 2 = c i + d i)
    (bound : ∀ i ∈ s, a i ≤ h ∧ c i ≤ h)
    (many : (s.card * h + 1) * (2 ^ k * 3 ^ s.card) < 4 ^ s.card) :
    ∃ z, ∀ j ≤ k, attainable P s (z + 2*j) := by
  let score (x : Finset ι) := ∑ i ∈ s, if i ∈ x then c i else a i
  have small : ∀ x ∈ s.powerset, score x ≤ s.card * h := by
    intro x _
    refine (sum_le_sum (g := fun _ => h) ?_).trans ?_
    · intro i hi
      split
      · exact (bound i hi).2
      · exact (bound i hi).1
    · exact le_of_eq (by rw [sum_const, smul_eq_mul])
  obtain ⟨y, ys, hy, r, trace⟩ := large_trace s k _ score small many
  let score' := ∑ i ∈ s, if i ∈ y then d i else a i
  let base := ∑ i ∈ s, a i
  have realize (l : ℕ) (hl : l ≤ k) :
      ∃ n, attainable P s n ∧ n + base + 2*l = r + score' := by
    obtain ⟨v, hv, hv'⟩ := exists_subset_card_eq (hl.trans hy.le)
    obtain ⟨x, _, hx, hvx⟩ := trace v hv
    let f (i : ι) := if i ∈ y then (if i ∈ x then b i else d i)
                       else (if i ∈ x then c i else a i)
    have eq : ∑ i ∈ s, (if i ∈ y ∩ x then 1 else (0:ℕ)) = l := by
      rw [sum_ite_mem, inter_eq_right.mpr (inter_subset_left.trans ys), hvx,
          sum_const, smul_eq_mul, mul_one, hv']
    refine ⟨∑ i ∈ s, f i, ⟨f, ?_, rfl⟩, ?_⟩
    · intro i hi
      obtain ⟨ha,hb,hc,hd,_⟩ := opts i hi
      dsimp only [f]
      split_ifs <;> assumption
    · rw [← hx, ← eq, mul_sum]
      unfold score score' base
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have ha := (opts i hi).2.2.2.2
      by_cases e : i ∈ x <;> by_cases g : i ∈ y <;> simp [e,g,f] <;> omega
  obtain ⟨z, _, hz⟩ := realize k le_rfl
  refine ⟨z, fun j hj => ?_⟩
  obtain ⟨v, pv, hv⟩ := realize (k-j) (Nat.sub_le _ _)
  rwa [show z + 2*j = v by omega]

variable {P : ι → ℕ → Prop} {s : Finset ι} {a b : ℕ}

private theorem attainable.insert_choice {i : ι} (hi : i ∉ s) (hp : P i b)
    (hm : attainable P s a) : attainable P (insert i s) (a + b) := by
  obtain ⟨f,hf,h⟩ := hm
  let g := fun j => if j = i then b else f j
  refine ⟨g, ?_, ?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · simpa [g] using hp
    · simpa [g, ne_of_mem_of_not_mem hj hi] using hf j hj
  · have eq : ∑ j ∈ s, g j = a := by
      rw [← h]
      exact sum_congr rfl fun j hj => if_neg (ne_of_mem_of_not_mem hj hi)
    rw [sum_insert hi,eq,add_comm]
    simp [g]

private theorem both_parities {i : ι} {p d z k : ℕ} (hi : i ∉ s)
    (hp : P i p) (hp' : P i (p+d)) (hd : d % 2 = 1)
    (h : ∀ j ≤ k, attainable P s (z + 2*j)) :
    ∀ n, z+p+d ≤ n → n ≤ z+p+2*k → attainable P (insert i s) n := by
  intro n low high
  by_cases h0 : (n - (z+p)) % 2 = 0
  · let j := (n - (z+p))/2
    have hj : j ≤ k := by unfold j; omega
    rw [show n = z+2*j+p by unfold j; omega]
    exact (h j hj).insert_choice hi hp
  · let j := (n - (z+p+d))/2
    have hj : j ≤ k := by unfold j; omega
    rw [show n = z+2*j+(p+d) by unfold j; omega]
    exact (h j hj).insert_choice hi hp'

private theorem grow_cover {s₀ : Finset ι} {l u : ι → ℕ}
    (hl : ∀ i, P i (l i)) (hu : ∀ i, P i (u i)) (hle : ∀ i, l i ≤ u i)
    (hcov : ∀ n, a ≤ n → n ≤ b → attainable P s₀ n) (hab : a ≤ b)
    (t : Finset ι) (hdis : Disjoint s₀ t)
    (hgap : ∀ i ∈ t, a + (u i - l i) ≤ b + 1 +
        ∑ j ∈ t with u j - l j < u i - l i, (u j - l j)) :
    ∀ n, a + ∑ i ∈ t, l i ≤ n → n ≤ b + ∑ i ∈ t, u i → attainable P (s₀ ∪ t) n := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with ht|ht
    · subst t
      simpa only [sum_empty,add_zero,union_empty] using hcov
    obtain ⟨i,hi,top⟩ := exists_max_image t (fun j => u j - l j) ht
    have hs := erase_ssubset hi
    have dis' := hdis.mono_right (erase_subset i t)
    have step := ih _ hs dis' (by
      intro j hj
      have hjt := mem_of_mem_erase hj
      have f : ((t.erase i).filter fun k => u k - l k < u j - l j) =
          t.filter fun k => u k - l k < u j - l j := by
        ext k
        have htop : u j - l j ≤ u i - l i := top j hjt
        simp only [mem_filter,mem_erase]
        constructor
        · exact fun h => ⟨h.1.2,h.2⟩
        · rintro ⟨hk,hlt⟩
          exact ⟨⟨fun eq => by subst k; omega,hk⟩, hlt⟩
      rw [f]
      exact hgap j hjt)
    have sumD : ∑ j ∈ t with u j - l j < u i - l i, (u j-l j)
        ≤ ∑ j ∈ t.erase i, (u j - l j) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj
        obtain ⟨hjt,hj'⟩ := mem_filter.mp hj
        exact mem_erase.mpr ⟨fun eq => by subst j; omega,hjt⟩
      · intros; exact Nat.zero_le _
    have eq : (∑ j ∈ t.erase i, (u j-l j)) + ∑ j ∈ t.erase i, l j =
        ∑ j ∈ t.erase i, u j := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => Nat.sub_add_cancel (hle j)
    have hnew : i ∉ s₀ ∪ t.erase i := by
      simp [disjoint_left.mp hdis.symm hi]
    have eq' : s₀ ∪ t = insert i (s₀ ∪ t.erase i) := by
      rw [← union_insert,insert_erase hi]
    intro n low high
    rw [eq']
    have ht0 := hgap i hi
    have ht1 := hle i
    have leq := add_sum_erase t l hi
    have ueq := add_sum_erase t u hi
    by_cases nh : n ≤ b + (∑ j ∈ t.erase i, u j) + l i
    · rw [show n = (n - l i) + l i by omega]
      exact (step _ (by omega) (by omega)).insert_choice hnew (hl i)
    · rw [show n = (n - u i) + u i by omega]
      exact (step _ (by omega) (by omega)).insert_choice hnew (hu i)

end BlockLengths

open BlockLengths

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R2_H2_R1.H1 := by
  intro ι _ P l u s t i k h p w a b c d hl hu hle hi hdis opts bound bounds many
      hp hp' hw hw' gap n low high
  obtain ⟨z,hz⟩ := four_options s P k h a b c d opts bound many
  have bot : ∑ j ∈ s, l j ≤ z := by
    obtain ⟨f, hf, hf'⟩ := hz 0 (Nat.zero_le k)
    simpa only [mul_zero,add_zero] using
      (sum_le_sum (s := s) (f := l) (g := f) (fun j hj => (bounds j hj _ (hf j hj)).1)).trans
        hf'.le
  have top : z+2*k ≤ ∑ j ∈ s, u j := by
    obtain ⟨f,hf,hf'⟩ := hz k le_rfl
    exact hf'.ge.trans (sum_le_sum fun j hj => (bounds j hj _ (hf j hj)).2)
  refine grow_cover hl hu hle (both_parities hi hp hp' hw hz) (by omega) t hdis ?_ n
      (by omega) (by omega)
  intro j hj
  have := gap j hj
  omega
