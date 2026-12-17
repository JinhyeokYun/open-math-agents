import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R2_H3_R1

/-!
# Nearly complementary binary profiles on the edges of a graph

Use Hamming distance up to taking complements. Around a pivot, choose
a radius just before a thin layer. Neighbours lie in the next ball,
and the error budget rules out edges joining equal signs in the ball.
Remove the ball and repeat. No connectedness, uniformity of degrees,
triangle prohibition or bound on the number of coordinates
is needed. In the sparse halves application the binary coordinates are
adjacencies to members of the independent set A.
-/

open Finset
open scoped Classical
variable {V : Type} {W : Type}

private noncomputable def miss (A : Finset W) (P : V → W → Prop) (u v : V)
    (b : Bool) : Finset W :=
  A.filter fun x => ¬ (P u x ↔ (b = true ↔ P v x))

private noncomputable def same (A : Finset W) (P : V → W → Prop) (u v : V) :
    Finset W :=
  A.filter fun x => (P u x ↔ P v x)

/-- The projective Hamming ball contains every neighbour in the next layer. -/
private theorem flip_bound (A : Finset W) (P : V → W → Prop) (u v z : V) (b : Bool) :
    (miss A P v z (!b)).card ≤ (miss A P u z b).card + (same A P u v).card := by
  classical
  refine (card_le_card ?_).trans (card_union_le (miss A P u z b) (same A P u v))
  intro x hx
  simp only [miss, same, mem_union, mem_filter] at hx ⊢
  cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true] at * <;> tauto

/-- Across an edge, the two approximations cannot have the same sign. -/
private theorem no_same_sign (A : Finset W) (P : V → W → Prop) (u v z : V) (b : Bool) :
    A.card ≤ (miss A P u z b).card + (miss A P v z b).card + (same A P u v).card := by
  classical
  let U := miss A P u z b
  let T := miss A P v z b
  let E := same A P u v
  have hs : A ⊆ (U ∪ T) ∪ E := by
    intro x hx
    simp only [U, T, E, miss, same, mem_union, mem_filter]
    tauto
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

private theorem small_layer (S : Finset V) (B : ℕ → Finset V) (L m : ℕ)
    (hsize : S.card ≤ L*m) (hsub : ∀ i, B i ⊆ S)
    (hstart : (B 0).Nonempty) (hinc : ∀ i, B i ⊆ B (i+1)) :
    ∃ i < L, (B (i+1) \ B i).card ≤ m := by
  classical
  by_contra! h
  have aux : ∀ j ≤ L, j*m < (B j).card := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa only [Nat.zero_mul] using card_pos.mpr hstart
    | succ i ih =>
      intro hil
      have hj := ih (by omega)
      have hg := h i (by omega)
      have he := card_sdiff_add_card_eq_card (hinc i)
      rw [Nat.succ_mul]
      omega
  exact (aux L le_rfl).not_ge ((card_le_card (hsub L)).trans hsize)

/-- Cut a first class around z. We only count the new vertices in its
next layer. This controls the forward degree of every vertex of the class. -/
private theorem first_class (G : SimpleGraph V) (S : Finset V) (A : Finset W)
    (P : V → W → Prop) (L m t : ℕ) (hn : S.Nonempty)
    (hsize : S.card ≤ L*m) (hgap : (L+L+1)*t < A.card)
    (he : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → (same A P u v).card ≤ t) :
    ∃ (T : Finset V) (z : V) (b : V → Bool),
      T ⊆ S ∧ z ∈ T ∧
      (∀ u ∈ T, (miss A P u z (b u)).card ≤ L*t) ∧
      (∀ u ∈ T, ∀ v ∈ T, G.Adj u v → b u ≠ b v) ∧
      (∀ u ∈ T, ((S \ T).filter (G.Adj u)).card ≤ m) := by
  classical
  obtain ⟨z, hz⟩ := hn
  let B := fun i : ℕ => S.filter fun v => ∃ b : Bool, (miss A P v z b).card ≤ i*t
  have hs : ∀ i, B i ⊆ S := fun _ => filter_subset _ _
  have hroot : ∀ i, z ∈ B i := by
    intro i
    exact mem_filter.mpr ⟨hz, true, by simp [miss]⟩
  have hi : ∀ i, B i ⊆ B (i+1) := by
    intro i v hv
    obtain ⟨hv, b, hb⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hv, b, hb.trans (Nat.mul_le_mul_right _ (Nat.le_succ i))⟩
  obtain ⟨i, hil, hl⟩ := small_layer S B L m hsize hs ⟨z, hroot 0⟩ hi
  have hall : ∀ u, ∃ b : Bool, u ∈ B i → (miss A P u z b).card ≤ i*t := by
    intro u
    by_cases hu : u ∈ B i
    · obtain ⟨b,hb⟩ := (mem_filter.mp hu).2
      exact ⟨b,fun _ => hb⟩
    · exact ⟨true,fun h => (hu h).elim⟩
  choose b hb using hall
  have hbound : ∀ u ∈ B i, (miss A P u z (b u)).card ≤ L*t :=
    fun u h => (hb u h).trans (Nat.mul_le_mul_right _ hil.le)
  refine ⟨B i,z,b,hs i,hroot i,hbound,?_,?_⟩
  · intro u hu v hv huv h
    have h1 := hbound u hu
    rw [h] at h1
    have h2 := hbound v hv
    have h3 := he u (hs i hu) v (hs i hv) huv
    have h4 := no_same_sign A P u v z (b v)
    rw [Nat.succ_mul, Nat.add_mul] at hgap
    omega
  · intro u hu
    refine (card_le_card ?_).trans hl
    intro v hv
    obtain ⟨hvt, huv⟩ := mem_filter.mp hv
    obtain ⟨hv, hnot⟩ := mem_sdiff.mp hvt
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv, !(b u), ?_⟩, hnot⟩
    rw [Nat.succ_mul]
    exact (flip_bound A P u v z (b u)).trans
      (Nat.add_le_add (hb u hu) (he u (hs i hu) v hv huv))

private theorem partition_core (G : SimpleGraph V) (S : Finset V) (A : Finset W)
    (P : V → W → Prop) (L m t : ℕ) (hsize : S.card ≤ L*m)
    (hgap : (L+L+1)*t < A.card)
    (he : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → (same A P u v).card ≤ t) :
    ∃ (r : V → ℕ) (c : V → V) (b : V → Bool),
      (∀ u ∈ S, c u ∈ S ∧ (miss A P u (c u) (b u)).card ≤ L*t) ∧
      (∀ u ∈ S, ∀ v ∈ S, r u = r v → c u = c v ∧ (G.Adj u v → b u ≠ b v)) ∧
      (∀ u ∈ S, (S.filter fun v => G.Adj u v ∧ r u < r v).card ≤ m) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | hn
    · exact ⟨fun _ => 0, id, fun _ => true, by simp [h]⟩
    obtain ⟨T, z, b, hT, hz, hd, hb, hbdy⟩ :=
      first_class G S A P L m t hn hsize hgap he
    have lt : S \ T ⊂ S := by
      refine ⟨sdiff_subset, ?_⟩
      exact fun h => (mem_sdiff.mp (h (hT hz))).2 hz
    obtain ⟨r, c, f, hr, heq, hout⟩ :=
      ih _ lt ((card_le_card lt.1).trans hsize)
        (fun u hu v hv => he u (lt.1 hu) v (lt.1 hv))
    let R := fun v => if v ∈ T then 0 else r v + 1
    let C := fun v => if v ∈ T then z else c v
    let F := fun v => if v ∈ T then b v else f v
    refine ⟨R, C, F, ?_, ?_, ?_⟩
    · intro u hu
      by_cases h : u ∈ T
      · simpa only [C, F, if_pos h] using And.intro (hT hz) (hd u h)
      · obtain ⟨hc,hm⟩ := hr u (mem_sdiff.mpr ⟨hu,h⟩)
        simpa only [C, F, if_neg h] using And.intro (lt.1 hc) hm
    · intro u hu v hv h
      by_cases h₁ : u ∈ T <;> by_cases h₂ : v ∈ T
      · simp only [C, F, if_pos h₁, if_pos h₂]
        exact ⟨trivial, hb u h₁ v h₂⟩
      · simp [R,h₁,h₂] at h
      · simp [R,h₁,h₂] at h
      · simp only [R, if_neg h₁, if_neg h₂, Nat.add_right_cancel_iff] at h
        simp only [C, F, if_neg h₁, if_neg h₂]
        exact heq u (mem_sdiff.mpr ⟨hu,h₁⟩) v (mem_sdiff.mpr ⟨hv,h₂⟩) h
    · intro u hu
      by_cases h : u ∈ T
      · refine (card_le_card ?_).trans (hbdy u h)
        intro v hv
        obtain ⟨hv, hadj, hf⟩ := mem_filter.mp hv
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv,?_⟩, hadj⟩
        intro ht
        simp [R,h,ht] at hf
      · refine (card_le_card ?_).trans (hout u (mem_sdiff.mpr ⟨hu,h⟩))
        intro v hv
        obtain ⟨hv, hadj, hf⟩ := mem_filter.mp hv
        have ht : v ∉ T := by
          intro ht
          simp [R,h,ht] at hf
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv,ht⟩, hadj, by simpa [R,h,ht] using hf⟩

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R2_H3_R1.H1 := by
  intro V W G S A P L m t
  exact partition_core G S A P L m t
