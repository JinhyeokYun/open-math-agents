import OMAStatements.S_mo_513849

/-!
# Conditioning on two moments in Sawin's chromatic Ramsey problem

Credit: @JinhyeokYun
Source: https://mathoverflow.net/questions/513849

For a word x, record the sum of its letters and the sum of their squares.
H1 says that a bound on the fraction of one such level set occupied by a
legal coloring in m variables is inherited in a sufficiently large number
of variables even after an arbitrary additional quadratic observation.
This finite observation principle holds over any finite commutative ring.

H2 asks for a quadratic density increment in a single two-moment level set
over the field with 71 elements. A violation of the desired density bound
would supply examples with uniformly small discrepancy on all quadratic
observations. The reduction uses rational estimates and induction with
no uniformity norm or analytic inverse theorem as a premise.

The sharper signature and transport arguments of @SOL644, @para1lel
and @jangsa and the earlier bipartite discussion concern other restrictions.
This argument uses no matching, tree, or odd-cycle assumption on the winner.
The independent-set and projection notes of @0thomas motivated looking for
a conditioning stable under freezing arbitrary subsets of coordinates.
-/

noncomputable section
namespace OMA.R_mo_513849_R4
open Finset
open scoped Classical

/-- A bound on fractions inside all m-coordinate moment classes survives
an arbitrary quadratic observation in high dimension. -/
def H1 : Prop :=
  ∀ (A : Type) [CommRing A] [Fintype A] [DecidableEq A],
  let legal := fun (I : Type) (S : Finset (I → A)) =>
    ∃ c : (I → A) → (I → A) → I,
      (∀ x ∈ S, ∀ y ∈ S, c x y = c y x) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → x (c x y) ≠ y (c x y)) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
        c x y = c x z → c x y = c y z → False)
  ∀ m u v : ℕ, 0 < m →
    (∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = m →
      ∀ S : Finset (I → A), legal I S → ∀ t : A × A,
      let C := (univ : Finset (I → A)).filter (fun x => ((∑ i, x i), ∑ i, x i ^ 2) = t)
      S ⊆ C → #S * v ≤ u * #C) →
    ∃ K : ℕ, ∀ (I : Type) [Fintype I] [DecidableEq I], K ≤ Fintype.card I →
      ∀ (S : Finset (I → A)), legal I S → ∀ (t : A × A) (M : I → I → A),
      (∀ i j, M i j = M j i) → ∀ (l : I → A) (E : Set A),
      let C := (univ : Finset (I → A)).filter (fun x => ((∑ i, x i), ∑ i, x i ^ 2) = t)
      let B := C.filter (fun x => ((∑ i, l i * x i) + ∑ i, ∑ j, M i j * x i * x j) ∈ E)
      (S ∩ B).card * v ≤ u * B.card

/-- Open step. Within any level set of the two moments, if a legal
subset occupies at least 1/d of the class, a quadratic observation
increases that fraction by more than 1/(d*r). -/
def H2 : Prop :=
  let A := ZMod 71
  let legal := fun (I : Type) (S : Finset (I → A)) =>
    ∃ c : (I → A) → (I → A) → I,
      (∀ x ∈ S, ∀ y ∈ S, c x y = c y x) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → x (c x y) ≠ y (c x y)) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
        c x y = c x z → c x y = c y z → False)
  ∀ d : ℕ, 0 < d → ∃ r N : ℕ, 0 < r ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I], N ≤ Fintype.card I →
      ∀ (S : Finset (I → A)) (t : A × A), legal I S →
      let C := (univ : Finset (I → A)).filter (fun x => ((∑ i, x i), ∑ i, x i ^ 2) = t)
      S ⊆ C → 0 < #C → #C ≤ #S * d →
      ∃ (M : I → I → A) (l : I → A) (E : Set A), (∀ i j, M i j = M j i) ∧
        let B := C.filter (fun x => ((∑ i, l i * x i) + ∑ i, ∑ j, M i j * x i * x j) ∈ E)
        (#S * (d*r) + #C) * #B < #(S ∩ B) * (d*r) * #C

open OMA.S_mo_513849 (F Good)

/-- Transport the given proper labels to the 71-element field. The winner is
pulled back only on the image. No algebraic structure on the coloring is assumed. -/
private lemma good_words {n k : ℕ} (hn : 0 < n) (h : Good 71 k n) :
    ∃ S : Finset (Fin k → ZMod 71), (∃ c : (Fin k → ZMod 71) → (Fin k → ZMod 71) → Fin k,
      (∀ x ∈ S, ∀ y ∈ S, c x y = c y x) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → x (c x y) ≠ y (c x y)) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
        c x y = c x z → c x y = c y z → False)) ∧ #S = n := by
  obtain ⟨c,sy,tr,labels⟩ := h
  choose f hf using labels
  let E : Fin 71 ≃ ZMod 71 := (Fintype.equivFinOfCardEq (ZMod.card 71)).symm
  let w : Fin n → Fin k → ZMod 71 := fun x i => E (f i x)
  have hw (x y : Fin n) (ne : x ≠ y) : w x (c x y) ≠ w y (c x y) :=
    E.injective.ne (hf (c x y) x y ne rfl)
  have hi : Function.Injective w := by
    intro x y e
    by_contra hn'
    exact hw x y hn' (congrFun e _)
  let g : (Fin k → ZMod 71) → Fin n := Function.extend w id (fun _ => ⟨0,hn⟩)
  have hg (x : Fin n) : g (w x) = x := hi.extend_apply _ _ x
  refine ⟨univ.image w,⟨fun x y => c (g x) (g y),fun x _ y _ => sy _ _,?_,?_⟩,
    by simp [card_image_of_injective _ hi]⟩
  · intro x hx y hy hxy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    simpa only [hg] using hw a b (fun h => hxy (congrArg w h))
  · intro x hx y hy z hz hxy hxz hyz e1 e2
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    obtain ⟨d,_,rfl⟩ := mem_image.mp hz
    simp only [hg] at e1 e2
    exact tr (c a b) a b d (fun h => hxy (congrArg w h))
      (fun h => hyz (congrArg w h)) (fun h => hxz (congrArg w h))
      ⟨rfl,e2.symm,e1.symm⟩

private lemma opt_bound {k d : ℕ} (hd : 0 < d)
    (hu : ∀ S : Finset (Fin k → ZMod 71), (∃ c : (Fin k → ZMod 71) → (Fin k → ZMod 71) → Fin k,
      (∀ x ∈ S, ∀ y ∈ S, c x y = c y x) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → x (c x y) ≠ y (c x y)) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
        c x y = c x z → c x y = c y z → False)) → #S * d ≤ 71^k) :
    F 71 k * d ≤ 71^k := by
  have hn : {n | Good 71 k n}.Nonempty := by
    exact ⟨0,Fin.elim0,fun x => Fin.elim0 x,fun _ x => Fin.elim0 x,
      fun _ => ⟨Fin.elim0,fun x => Fin.elim0 x⟩⟩
  apply (Nat.le_div_iff_mul_le hd).mp
  unfold F
  apply csSup_le hn
  intro n h
  by_cases hz : n = 0
  · simp [hz]
  obtain ⟨S,hs,rfl⟩ := good_words (Nat.pos_of_ne_zero hz) h
  exact (Nat.le_div_iff_mul_le hd).mpr (hu _ hs)

theorem main : H1 → H2 → type_of% @OMA.S_mo_513849.main := by
  intro h1 h2
  let A := ZMod 71
  let legal := fun (I : Type) (S : Finset (I → A)) =>
    ∃ c : (I → A) → (I → A) → I,
      (∀ x ∈ S, ∀ y ∈ S, c x y = c y x) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → x (c x y) ≠ y (c x y)) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
        c x y = c x z → c x y = c y z → False)
  refine ⟨71,by decide,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
  let d := n + 1
  have hd : 0 < d := by unfold d; omega
  obtain ⟨r,N,hr,hi⟩ := h2 d hd
  let small := fun (m b : ℕ) =>
    ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = m →
      ∀ S : Finset (I → A), legal I S → ∀ t : A × A,
      let C := (univ : Finset (I → A)).filter (fun x => ((∑ i, x i), ∑ i, x i ^ 2) = t)
      S ⊆ C → #S * (d*r) ≤ b * #C
  have descend (z : ℕ) (hz : z+r ≤ d*r) :
      ∃ K : ℕ, 0 < K ∧ ∀ k ≥ K, small k (d*r-z) := by
    induction z with
    | zero =>
      refine ⟨1,by decide,?_⟩
      intro k _ J _ _ _ S _ t
      dsimp only
      intro hs
      rw [Nat.sub_zero,Nat.mul_comm (d*r)]
      exact Nat.mul_le_mul_right _ (card_le_card hs)
    | succ z ih =>
      obtain ⟨m,hm,hu⟩ := ih (by omega)
      let b := d*r-z.succ
      have hb : r ≤ b := by unfold b; omega
      have hx : small m (b+1) := by
        rw [show b+1 = d*r-z by unfold b; omega]
        exact hu m le_rfl
      obtain ⟨K,hK⟩ := h1 A m (b+1) (d*r) hm hx
      refine ⟨max 1 (max N K),lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _),?_⟩
      intro k hk I _ _ hI S hS t
      let C := (univ : Finset (I → A)).filter (fun x => ((∑ i, x i), ∑ i, x i ^ 2) = t)
      change S ⊆ C → #S * (d*r) ≤ b * #C
      intro hs
      by_contra! hf
      have hn' : 0 < #S := Nat.pos_of_mul_pos_right (Nat.zero_le _ |>.trans_lt hf)
      have hc := hn'.trans_le (card_le_card hs)
      have hd' : #C ≤ #S * d := by
        apply Nat.le_of_mul_le_mul_right _ hr
        rw [Nat.mul_assoc,Nat.mul_comm _ r]
        exact (Nat.mul_le_mul_right _ hb).trans (Nat.le_of_lt hf)
      have hnk : N ≤ Fintype.card I := by omega
      obtain ⟨M,l,E,hsymm,hw⟩ := hi I hnk S t hS hs hc hd'
      let B := C.filter (fun x => ((∑ i, l i * x i) + ∑ i, ∑ j, M i j * x i * x j) ∈ E)
      have hq : #(S ∩ B) * (d*r) ≤ (b+1)*#B :=
        hK I (by omega) S hS t M hsymm l E
      have hstep : (b+1)*#C ≤ #S*(d*r) + #C := by
        rw [Nat.succ_mul]
        exact Nat.add_le_add_right (Nat.le_of_lt hf) _
      apply not_lt_of_ge _ hw
      have hg := Nat.mul_le_mul_right (#C) hq
      rw [Nat.mul_right_comm (b+1)] at hg
      exact hg.trans (Nat.mul_le_mul_right _ hstep)
  have hrd : r ≤ d*r := by simpa using Nat.mul_le_mul_right r hd
  obtain ⟨K,_,hu⟩ := descend (d*r-r) (by omega)
  rw [show d*r-(d*r-r) = r by omega] at hu
  filter_upwards [Filter.eventually_ge_atTop K] with k hk
  have hopt : F 71 k * d ≤ 71^k := by
    apply opt_bound hd
    intro S hS
    have one (t : A × A) :
        #(S.filter (fun x => ((∑ i, x i), ∑ i, x i ^ 2) = t))*d ≤
        #((univ : Finset (Fin k → A)).filter (fun x => ((∑ i, x i), ∑ i, x i ^ 2) = t)) := by
      let T := S.filter (fun x => ((∑ i, x i), ∑ i, x i ^ 2) = t)
      have hT : legal (Fin k) T := by
        obtain ⟨c,sy,pr,tr⟩ := hS
        have inc : T ⊆ S := filter_subset _ _
        exact ⟨c,fun x hx y hy => sy _ (inc hx) _ (inc hy),
          fun x hx y hy => pr _ (inc hx) _ (inc hy),
          fun x hx y hy z hz => tr _ (inc hx) _ (inc hy) _ (inc hz)⟩
      have hw := hu k hk (Fin k) (Fintype.card_fin k) T hT t (fun x hx =>
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)
      rw [← Nat.mul_assoc,Nat.mul_comm r] at hw
      exact Nat.le_of_mul_le_mul_right hw hr
    have h := sum_le_sum (s := univ) (fun t _ => one t)
    rw [← sum_mul,← card_eq_sum_card_fiberwise (s := S)
      (f := fun x => ((∑ i, x i), ∑ i, x i ^ 2)) (t := univ) (fun _ _ => mem_univ _),
      ← card_eq_sum_card_fiberwise (s := (univ : Finset (Fin k → A)))
        (f := fun x => ((∑ i, x i), ∑ i, x i ^ 2)) (t := univ) (fun _ _ => mem_univ _),
      card_univ, Fintype.card_fun, Fintype.card_fin] at h
    simpa [A,ZMod.card] using h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  refine lt_of_le_of_lt ?_ hn
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  unfold d at hopt
  exact_mod_cast hopt

end OMA.R_mo_513849_R4

