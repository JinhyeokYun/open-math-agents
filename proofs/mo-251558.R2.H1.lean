import OMAReductions.R_mo_251558_R2

/-! A binary boundary test for paths, including paths omitting vertices
from the prescribed path. -/
noncomputable section
namespace Costalonga
open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {s t : V}

abbrev Bit := ZMod 2

def cut (f : V → Bit) : Sym2 V → Bit :=
  Sym2.lift ⟨fun u v => f u + f v, fun _ _ => add_comm _ _⟩

omit [DecidableEq V] in
@[simp] lemma cut_edge (f : V → Bit) (u v : V) : cut f s(u,v) = f u + f v := rfl

lemma twice (x : Bit) : x + x = 0 := by
  fin_cases x <;> decide

lemma cancelBit (x y : Bit) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    exact add_right_cancel (h.trans (twice y).symm)
  · rintro rfl
    exact twice x

def FreeEdges (E : Finset (Sym2 V)) : Prop :=
  ∀ F ⊆ E, (∀ f : V → Bit, ∑ e ∈ F, cut f e = 0) → F = ∅

omit [DecidableEq V] in
lemma free_mono {E F : Finset (Sym2 V)} (h : FreeEdges E) (hf : F ⊆ E) : FreeEdges F :=
  fun W hw => h W (hw.trans hf)

lemma path_boundary {p : G.Walk s t} (hp : p.IsPath) (f : V → Bit) :
    ∑ e ∈ p.edges.toFinset, cut f e = f s + f t := by
  induction p with
  | nil => simp [twice]
  | @cons u v w a p ih =>
    obtain ⟨hp,hu⟩ := (cons_isPath_iff a p).mp hp
    have e0 : s(u,v) ∉ p.edges.toFinset := fun h => hu (p.fst_mem_support_of_mem_edges
      (List.mem_toFinset.mp h))
    rw [edges_cons,List.toFinset_cons,sum_insert e0,cut_edge,ih hp]
    rw [add_assoc,← add_assoc (f v),twice,zero_add]

lemma free_path {p : G.Walk s t} (hp : p.IsPath) : FreeEdges p.edges.toFinset := by
  induction p with
  | nil =>
    intro F h _
    simpa using h
  | @cons u v w a p ih =>
    obtain ⟨hp,hu⟩ := (cons_isPath_iff a p).mp hp
    intro F h hz
    rw [edges_cons,List.toFinset_cons] at h
    let f := fun x : V => if x = u then (1 : Bit) else 0
    have h0 (e : Sym2 V) (he : e ∈ p.edges.toFinset) : cut f e = 0 := by
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hx : x ≠ u := by
          rintro rfl
          exact hu (p.fst_mem_support_of_mem_edges (List.mem_toFinset.mp he))
        have hy : y ≠ u := by
          rintro rfl
          exact hu (p.snd_mem_support_of_mem_edges (List.mem_toFinset.mp he))
        simp [f,hx,hy]
    have ha : s(u,v) ∉ F := by
      intro hm
      have he := hz f
      rw [sum_eq_single_of_mem s(u,v) hm (fun e he ne => h0 e
        ((mem_insert.mp (h he)).resolve_left ne))] at he
      simp [f,a.ne.symm] at he
    apply ih hp F _ hz
    intro e he
    exact (mem_insert.mp (h he)).resolve_left (fun h1 => ha (h1 ▸ he))

lemma extract_path {E : Finset (Sym2 V)} (hG : ∀ e ∈ E, e ∈ G.edgeSet) (hf : FreeEdges E)
    (hb : ∀ f : V → Bit, ∑ e ∈ E, cut f e = f s + f t) :
    ∃ p : G.Walk s t, p.IsPath ∧ p.edges.toFinset = E := by
  let H := G.deleteEdges {e | e ∉ E}
  have hr : H.Reachable s t := by
    by_contra h
    let f := fun x : V => if H.Reachable s x then (1:Bit) else 0
    have hz : ∑ e ∈ E, cut f e = 0 := by
      refine sum_eq_zero fun e he => ?_
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hg : G.Adj x y := G.mem_edgeSet.mp (hG _ he)
        have hh : H.Adj x y := by simp [H,deleteEdges_adj,hg,he]
        have eq : H.Reachable s x ↔ H.Reachable s y :=
          ⟨fun a => a.trans hh.reachable, fun b => b.trans hh.symm.reachable⟩
        simp [f,eq,twice]
    rw [hb f] at hz
    simp [f,h] at hz
  obtain ⟨p,hp⟩ := hr.exists_isPath
  have hle : H ≤ G := G.deleteEdges_le _
  have he : p.edges.toFinset ⊆ E := by
    intro e hem
    have hmem := p.edges_subset_edgeSet (List.mem_toFinset.mp hem)
    induction e using Sym2.inductionOn with
    | _ x y =>
      have gg := H.mem_edgeSet.mp hmem
      exact not_not.mp (deleteEdges_adj.mp gg).2
  refine ⟨p.mapLe hle, hp.mapLe hle, ?_⟩
  rw [edges_mapLe_eq_edges]
  apply Finset.Subset.antisymm he
  apply sdiff_eq_empty_iff_subset.mp
  refine hf _ sdiff_subset fun f => ?_
  rw [sum_sdiff_eq_sub he,hb f,path_boundary hp,sub_self]

end Costalonga
end

/-! Binary incidence data for selected vertices outside the path. -/
noncomputable section
namespace Costalonga
open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {s t : V}
variable {P : G.Walk s t} {A B C : Finset V} {a b : V → V} {U : Finset (Sym2 V)}

def edgeOut (a : V → V) (o : V) := s(o, a o)

def piece (U : Finset (Sym2 V)) (B C : Finset V) (a b : V → V) :=
  U ∪ B.image (edgeOut a) ∪ C.image (edgeOut b)

def Links (P : G.Walk s t) (A : Finset V) (a b : V → V) : Prop :=
  ∀ o ∈ A, o ∉ P.support ∧ a o ∈ P.support ∧ b o ∈ P.support ∧
    a o ≠ b o ∧ G.Adj o (a o) ∧ G.Adj o (b o)

omit [DecidableEq V] in
lemma edge_inj {T : Finset V} {c : V → V}
    (hc : ∀ o ∈ T, o ∉ P.support ∧ c o ∈ P.support) : Set.InjOn (edgeOut c) ↑T := by
  intro x hx y hy eq
  rcases Sym2.eq_iff.mp eq with h | h
  · exact h.1
  · exact False.elim ((hc x hx).1 (h.1.symm ▸ (hc y hy).2))

lemma separate {T : Finset V} {c : V → V}
    (hc : ∀ o ∈ T, o ∉ P.support) (hU : U ⊆ P.edges.toFinset) :
    Disjoint U (T.image (edgeOut c)) := by
  refine disjoint_left.mpr ?_
  intro e he hp
  obtain ⟨o,ho,rfl⟩ := mem_image.mp hp
  exact hc o ho (P.fst_mem_support_of_mem_edges (List.mem_toFinset.mp (hU he)))

lemma separate_links (l : Links P A a b) (hB : B ⊆ A) (hC : C ⊆ A) :
    Disjoint (B.image (edgeOut a)) (C.image (edgeOut b)) := by
  refine disjoint_left.mpr ?_
  intro e he hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  obtain ⟨y,hy,eq⟩ := mem_image.mp hp
  rcases Sym2.eq_iff.mp eq with h | h
  · exact (l x (hB hx)).2.2.2.1 (h.1 ▸ h.2.symm)
  · exact (l y (hC hy)).1 (h.1.symm ▸ (l x (hB hx)).2.1)

lemma sum_piece (l : Links P A a b) (hU : U ⊆ P.edges.toFinset)
    (hB : B ⊆ A) (hC : C ⊆ A) (f : V → Bit) :
    ∑ e ∈ piece U B C a b, cut f e =
    (∑ e ∈ U, cut f e) + (∑ o ∈ B, (f o + f (a o))) + (∑ o ∈ C, (f o + f (b o))) := by
  have h1 := separate (c := a) (T := B) (fun o ho => (l o (hB ho)).1) hU
  have h2 := separate (c := b) (T := C) (fun o ho => (l o (hC ho)).1) hU
  have i1 := edge_inj (P := P) (c := a) (T := B)
    (fun o ho => ⟨(l o (hB ho)).1,(l o (hB ho)).2.1⟩)
  have i2 := edge_inj (P := P) (c := b) (T := C)
    (fun o ho => ⟨(l o (hC ho)).1,(l o (hC ho)).2.2.1⟩)
  rw [piece,sum_union (disjoint_union_left.mpr ⟨h2,separate_links l hB hC⟩),
      sum_union h1,sum_image i1,sum_image i2]
  rfl

lemma count_piece (l : Links P A a b) (hU : U ⊆ P.edges.toFinset) :
    (piece U A A a b).card = U.card + 2 * A.card := by
  have h1 := separate (c := a) (T := A) (fun o ho => (l o ho).1) hU
  have h2 := separate (c := b) (T := A) (fun o ho => (l o ho).1) hU
  have i1 := edge_inj (P := P) (c := a) (T := A) (fun o ho => ⟨(l o ho).1,(l o ho).2.1⟩)
  have i2 := edge_inj (P := P) (c := b) (T := A) (fun o ho => ⟨(l o ho).1,(l o ho).2.2.1⟩)
  rw [piece,card_union_of_disjoint (disjoint_union_left.mpr
        ⟨h2,separate_links l Subset.rfl Subset.rfl⟩),
      card_union_of_disjoint h1,card_image_of_injOn i1,card_image_of_injOn i2]
  omega

lemma sum_pack (l : Links P A a b) (hU : U ⊆ P.edges.toFinset)
    (hB : B ⊆ A) (f : V → Bit) :
    ∑ e ∈ piece U B B a b, cut f e =
    (∑ e ∈ U, cut f e) + ∑ o ∈ B, (f (a o) + f (b o)) := by
  rw [sum_piece l hU hB hB, add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun o _ => ?_
  rw [add_add_add_comm,twice,zero_add]

lemma piece_mono {X : Finset (Sym2 V)} (hX : X ⊆ U) (hB : B ⊆ A) (hC : C ⊆ A)
    (a b : V → V) : piece X B C a b ⊆ piece U A A a b :=
  union_subset_union (union_subset_union hX (image_subset_image hB)) (image_subset_image hC)

lemma piece_split {W : Finset (Sym2 V)} (hW : W ⊆ piece U A A a b) :
    ∃ X ⊆ U, ∃ B ⊆ A, ∃ C ⊆ A, W = piece X B C a b := by
  refine ⟨U ∩ W,inter_subset_left,A.filter (fun o => edgeOut a o ∈ W),filter_subset _ _,
    A.filter (fun o => edgeOut b o ∈ W),filter_subset _ _,?_⟩
  ext e
  simp only [piece,mem_union,mem_inter,mem_image,mem_filter]
  constructor
  · intro he
    rcases mem_union.mp (hW he) with h|h
    · rcases mem_union.mp h with hu|ha
      · exact Or.inl (Or.inl ⟨hu,he⟩)
      · obtain ⟨o,ho,rfl⟩ := mem_image.mp ha
        exact Or.inl (Or.inr ⟨o,⟨ho,he⟩,rfl⟩)
    · obtain ⟨o,ho,rfl⟩ := mem_image.mp h
      exact Or.inr ⟨o,⟨ho,he⟩,rfl⟩
  · rintro ((⟨_,he⟩ | ⟨o,⟨_,he⟩,rfl⟩) | ⟨o,⟨_,he⟩,rfl⟩) <;> exact he

lemma piece_equal (l : Links P A a b) (hU : U ⊆ P.edges.toFinset)
    (hB : B ⊆ A) (hC : C ⊆ A)
    (hz : ∀ f : V → Bit, ∑ e ∈ piece U B C a b, cut f e = 0) : B = C := by
  ext x
  by_cases hx : x ∈ A
  · let f : V → Bit := fun u => if u = x then 1 else 0
    have fz (u : V) (hu : u ∈ P.support) : f u = 0 := by
      have : u ≠ x := fun H => (l x hx).1 (H ▸ hu)
      simp [f,this]
    have hh : ∑ e ∈ U, cut f e = 0 := by
      refine sum_eq_zero fun e he => ?_
      induction e using Sym2.inductionOn with
      | _ u v =>
        have hm := List.mem_toFinset.mp (hU he)
        rw [cut_edge,fz _ (P.fst_mem_support_of_mem_edges hm),
          fz _ (P.snd_mem_support_of_mem_edges hm),add_zero]
    have sa : (∑ o ∈ B, (f o + f (a o))) = ∑ o ∈ B, f o := by
      exact sum_congr rfl fun o ho => by rw [fz _ (l o (hB ho)).2.1,add_zero]
    have sb : (∑ o ∈ C, (f o + f (b o))) = ∑ o ∈ C, f o := by
      exact sum_congr rfl fun o ho => by rw [fz _ (l o (hC ho)).2.2.1,add_zero]
    have hh' := hz f
    rw [sum_piece l hU hB hC,hh,sa,sb,zero_add,cancelBit] at hh'
    simp [f] at hh'
    by_cases hs : x ∈ B <;> by_cases ht : x ∈ C <;> simp [hs,ht] at hh' ⊢
  · simp [show x ∉ B from fun h => hx (hB h),show x ∉ C from fun h => hx (hC h)]

end Costalonga
end

/-! The boundary equation and the binary independence condition force
the selected edges to form one simple path. -/
noncomputable section
namespace Costalonga
open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {s t : V}
variable {P : G.Walk s t} {A : Finset V} {a b : V → V} {U D : Finset (Sym2 V)}

def Restricted (U : Finset (Sym2 V)) (A : Finset V) (a b : V → V) : Prop :=
  ∀ B ⊆ A, ∀ Y ⊆ U, (∀ f : V → Bit,
    ∑ e ∈ Y, cut f e = ∑ o ∈ B, (f (a o) + f (b o))) → B = ∅

lemma piece_free (hp : P.IsPath) (l : Links P A a b)
    (hU : U ⊆ P.edges.toFinset) (hbin : Restricted U A a b) :
    FreeEdges (piece U A A a b) := by
  intro W hW hw
  obtain ⟨Y,hY,B,hB,C,hC,rfl⟩ := piece_split hW
  have hP := hY.trans hU
  obtain rfl := piece_equal l hP hB hC hw
  have eB : B = ∅ := by
    refine hbin B hB Y hY fun f => ?_
    have hf := hw f
    rw [sum_pack l hP hB f,cancelBit] at hf
    exact hf
  rw [eB] at hw ⊢
  simp only [piece,image_empty,union_empty] at hw ⊢
  exact free_path hp Y hP hw

lemma piece_boundary (hp : P.IsPath) (l : Links P A a b) (hD : D ⊆ P.edges.toFinset)
    (f : V → Bit) :
    (∑ e ∈ piece (P.edges.toFinset \ D) A A a b, cut f e = f s + f t) ↔
    (∑ e ∈ D, cut f e = ∑ o ∈ A, (f (a o) + f (b o))) := by
  rw [sum_pack l sdiff_subset Subset.rfl,← path_boundary hp f]
  rw [← sum_sdiff hD, add_right_inj,eq_comm]

lemma piece_card (hp : P.IsPath) (l : Links P A a b) (hD : D ⊆ P.edges.toFinset) :
    P.length < (piece (P.edges.toFinset \ D) A A a b).card ↔ D.card < 2 * A.card := by
  rw [count_piece l sdiff_subset]
  have c : P.edges.toFinset.card = P.length := by
    rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup,length_edges]
  have := card_le_card hD
  rw [card_sdiff_of_subset hD]
  omega

lemma piece_in_graph (l : Links P A a b) (hU : U ⊆ P.edges.toFinset) :
    ∀ e ∈ piece U A A a b, e ∈ G.edgeSet := by
  intro e he
  rcases mem_union.mp he with h|h
  · rcases mem_union.mp h with hu|ha
    · exact P.edges_subset_edgeSet (List.mem_toFinset.mp (hU hu))
    · obtain ⟨o,ho,rfl⟩ := mem_image.mp ha
      exact G.mem_edgeSet.mpr (l o ho).2.2.2.2.1
  · obtain ⟨o,ho,rfl⟩ := mem_image.mp h
    exact G.mem_edgeSet.mpr (l o ho).2.2.2.2.2

theorem realize (hp : P.IsPath) (l : Links P A a b) (hD : D ⊆ P.edges.toFinset)
    (hsize : D.card < 2 * A.card)
    (hbd : ∀ f : V → Bit, ∑ e ∈ D, cut f e = ∑ o ∈ A, (f (a o) + f (b o)))
    (hbin : Restricted (P.edges.toFinset \ D) A a b) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length := by
  obtain ⟨Q,hQ,eq⟩ := extract_path
    (piece_in_graph (U := P.edges.toFinset \ D) l sdiff_subset)
    (piece_free hp l sdiff_subset hbin)
    (fun f => (piece_boundary hp l hD f).mpr (hbd f))
  refine ⟨Q,hQ,?_⟩
  have h := (piece_card hp l hD).mpr hsize
  rw [← eq,List.toFinset_card_of_nodup hQ.isTrail.edges_nodup,length_edges] at h
  exact h

end Costalonga
end

theorem OMA.solution : OMA.R_mo_251558_R2.H1 := by
  intro V _ G s t P hp data
  obtain ⟨A,a,b,D,l,hD,hsize,hbd,hbin⟩ := data
  exact Costalonga.realize (A := A) (a := a) (b := b) hp l hD hsize hbd hbin


