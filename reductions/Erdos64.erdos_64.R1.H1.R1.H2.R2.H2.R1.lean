import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H2_R2

/-!
# A central interval in sums of two-terminal path lengths

The parent asks for a dyadic total, with one path chosen in each block.
H1 is an additive lemma for arbitrary finite collections of choices.
It uses a family S of blocks offering four options with A+B+2=C+D.
Neither A nor B needs to be an extreme option. A large equal-sum family
on S shatters a set of k coordinates, yielding k independent steps of two.
One further block with two lengths an odd distance w apart fills the parity
gap. The remaining blocks may have widely differing spans. Each span only
has to fit the interval grown by the strictly smaller spans.

Consequently every dyadic power in an explicit central interval works.
In particular, 12*k blocks of sizes at most k satisfy the counting test,
and all remaining spans at most k pass the growth test if w ≤ k.
H2 retains just families avoiding every such interval and is open.

For background on length options see Gao, Huo, Liu and Ma, arXiv:1904.08126,
Theorem 2.1. A pair at distance one or two already gives the four-option
identity, with repetitions allowed. We use no external graph theorem here.
The shattering argument uses Mathlib's Finset.card_le_card_shatterer.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R2_H2_R1
open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (P : ι → ℕ → Prop) (l u : ι → ℕ)
      (s t : Finset ι) (i : ι) (k h p w : ℕ) (a b c d : ι → ℕ),
    (∀ j, P j (l j)) → (∀ j, P j (u j)) → (∀ j, l j ≤ u j) →
    i ∉ s → Disjoint (insert i s) t →
    (∀ j ∈ s, P j (a j) ∧ P j (b j) ∧ P j (c j) ∧ P j (d j) ∧
      a j + b j + 2 = c j + d j) →
    (∀ j ∈ s, a j ≤ h ∧ c j ≤ h) →
    (∀ j ∈ s, ∀ v, P j v → l j ≤ v ∧ v ≤ u j) →
    (s.card * h + 1) * (2 ^ k * 3 ^ s.card) < 4 ^ s.card →
    P i p → P i (p + w) → w % 2 = 1 → w ≤ 2*k →
    (∀ j ∈ t, w + (u j - l j) ≤ 2*k + 1 +
        ∑ r ∈ t with u r - l r < u j - l j, (u r - l r)) →
    ∀ n, (∑ j ∈ s, u j) + p + w + (∑ j ∈ t, l j) ≤ n + 2*k →
      n ≤ (∑ j ∈ s, l j) + p + 2*k + (∑ j ∈ t, u j) →
      ∃ f : ι → ℕ, (∀ j ∈ insert i s ∪ t, P j (f j)) ∧ ∑ j ∈ insert i s ∪ t, f j = n

def H2 : Prop :=
  ∀ (t : ℕ), 0 < t → ∀ (m : Fin t → ℕ) (F : ∀ i, SimpleGraph (Fin (m i)))
    [∀ i, DecidableRel (F i).Adj] (a b : ∀ i, Fin (m i)),
    (∀ i, (F i).Connected ∧ (∀ ⦃u v⦄, (F i).Adj u v → ¬ (F i).IsBridge s(u,v)) ∧
        a i ≠ b i ∧ (F i).degree (a i) = 2 ∧ (F i).degree (b i) = 2 ∧
        ∀ v, v ≠ a i → v ≠ b i → (F i).degree v = 3) →
    ¬ (∃ (i : Fin t) (k : ℕ) (v : Fin (m i)) (c : (F i).Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) →
    (∀ (q j : ℕ), Odd q → q ≤ t + 1 → j < q →
        ∃ (p : ∀ i, (F i).Walk (a i) (b i)), (∀ i, (p i).IsPath) ∧
          (1 + t + ∑ i, (p i).length) % q = j) →
    (let P := fun (i : Fin t) (v : ℕ) =>
        ∃ q : (F i).Walk (a i) (b i), q.IsPath ∧ q.length = v
     ∀ (l u : Fin t → ℕ) (S T : Finset (Fin t)) (i : Fin t) (k h p w : ℕ)
         (A B C D : Fin t → ℕ),
       (∀ j, P j (l j)) → (∀ j, P j (u j)) → (∀ j, l j ≤ u j) →
       i ∉ S → Disjoint (insert i S) T → insert i S ∪ T = univ →
       (∀ j ∈ S, P j (A j) ∧ P j (B j) ∧ P j (C j) ∧ P j (D j) ∧
          A j + B j + 2 = C j + D j) →
       (∀ j ∈ S, A j ≤ h ∧ C j ≤ h) →
       (∀ j ∈ S, ∀ v, P j v → l j ≤ v ∧ v ≤ u j) →
       ((S.card * h + 1) * (2 ^ k * 3 ^ S.card) < 4 ^ S.card ∨
          (0 < k ∧ S.card = 12*k ∧ h = k)) →
       P i p → P i (p+w) → w % 2 = 1 → w ≤ 2*k →
       (∀ j ∈ T, w + (u j - l j) ≤ 2*k + 1 +
           ∑ r ∈ T with u r - l r < u j - l j, (u r - l r)) →
       ∀ e : ℕ, 2 ≤ e → 1 + t ≤ 2^e →
         1 + t + (∑ j ∈ S, u j) + p + w + (∑ j ∈ T, l j) ≤ 2^e + 2*k →
         1 + t + (∑ j ∈ S, l j) + p + 2*k + (∑ j ∈ T, u j) < 2^e) →
    ∃ (k : ℕ) (p : ∀ i, (F i).Walk (a i) (b i)), (∀ i, (p i).IsPath) ∧ 2 ≤ k ∧ 1 + t + ∑ i, (p i).length = 2 ^ k


theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R2.H2 := by
  have budget (k : ℕ) (hpos : 0 < k) :
      (12 * k * k + 1) * (2^k * 3^(12*k)) < 4^(12*k) := by
    have poly : 12*k*k + 1 ≤ 13^k := by
      clear hpos
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        nlinarith [Nat.le_mul_self k]
    have hexp : (13 * (2 * 3^12) : ℕ) < 4^12 := by decide
    refine (Nat.mul_le_mul_right (2^k * 3^(12*k)) poly).trans_lt ?_
    rw [pow_mul 3, pow_mul 4, ← mul_pow, ← mul_pow]
    exact Nat.pow_lt_pow_left hexp (Nat.ne_of_gt hpos)
  intro fill rest t ht m F dF a b shape avoid residues
  classical
  by_contra impossible
  apply impossible
  refine @rest t ht m F dF a b shape avoid residues ?_
  intro P l u S T i k h p w A B C D hl hu hle hi hd hall opts bounds caps hcount
      hp hp' hw hk grow e he ready low
  have many : (S.card * h + 1) * (2 ^ k * 3 ^ S.card) < 4 ^ S.card := by
    rcases hcount with hc | ⟨hpos,hs,rfl⟩
    · exact hc
    · rw [hs]
      exact budget _ hpos
  by_contra! high
  obtain ⟨f, hf, hsum⟩ := fill (Fin t) P l u S T i k h p w A B C D hl hu hle hi
    hd opts bounds caps many hp hp' hw hk grow (2^e-(1+t)) (by omega) (by omega)
  rw [hall] at hf hsum
  have chosen : ∀ j, ∃ q : (F j).Walk (a j) (b j), q.IsPath ∧ q.length = f j :=
    fun j => hf j (mem_univ j)
  choose q hq hlen using chosen
  apply impossible
  refine ⟨e,q,hq,he,?_⟩
  simp_rw [hlen]
  omega

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R2_H2_R1
