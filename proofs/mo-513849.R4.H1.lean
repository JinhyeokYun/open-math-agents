import OMAReductions.R_mo_513849_R4

/-!
# Constancy on smaller moment slices

Credit: @JinhyeokYun
Source: Will Sawin, https://mathoverflow.net/questions/513849

First choose a Ramsey block on which the diagonal and off-diagonal
coefficients are each constant. Freeze its exterior. The adjusted linear
coefficient is then constant on a smaller set of m coordinates, chosen
after this restriction. Freezing the remaining coordinates leaves the
observable determined by the prescribed moments. The two successive
fiber counts cover every word. Projecting the actual winner onto the m
positions preserves symmetry, proper labels and the triangle condition.
-/

noncomputable section
namespace OMA.R_mo_513849_R4
open Finset
open scoped Classical

def tower (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => q * tower q m + 1

def threshold (q m : ℕ) : ℕ := tower q ((q*q) * (q*m))

section
variable {A I : Type} [CommRing A] [Fintype A] [DecidableEq A]
  [Fintype I] [DecidableEq I]

def moments (x : I → A) : A × A :=
  (∑ i, x i, ∑ i, x i ^ 2)

def Q (M : I → I → A) (l x : I → A) : A :=
  (∑ i, l i * x i) + ∑ i, ∑ j, M i j * x i * x j

/-- Compare the fraction occupied by S within C with the rational u/v. -/
def ratio (S C : Finset (I → A)) (u v : ℕ) : Prop := #(S ∩ C) * v ≤ u * #C

def classes (t : A × A) : Finset (I → A) := univ.filter (fun x => moments x = t)

def legal (S : Finset (I → A)) : Prop :=
  ∃ c : (I → A) → (I → A) → I,
    (∀ x ∈ S, ∀ y ∈ S, c x y = c y x) ∧
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → x (c x y) ≠ y (c x y)) ∧
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
      c x y = c x z → c x y = c y z → False)

def small (A : Type) [CommRing A] [Fintype A] [DecidableEq A] (m u v : ℕ) : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J], Fintype.card J = m →
    ∀ S : Finset (J → A), legal S → ∀ t : A × A, S ⊆ classes t →
      #S * v ≤ u * #(classes (I := J) t)

def event (t : A × A) (M : I → I → A) (l : I → A) (E : Set A) : Finset (I → A) :=
  (classes t).filter (fun x => Q M l x ∈ E)

end

section
variable {I A : Type} [Fintype A] [Nonempty A]

lemma homogeneous (S : Finset I) (f : I → A) {m : ℕ}
    (h : Fintype.card A * m ≤ #S) :
    ∃ T ⊆ S, #T = m ∧ ∃ a, ∀ i ∈ T, f i = a := by
  obtain ⟨a,_,ha⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := S) (t := univ) (f := f) (b := m) (fun _ _ => mem_univ _) univ_nonempty
    (by simpa using h)
  obtain ⟨T,hT,e⟩ := exists_subset_card_eq ha
  exact ⟨T,fun i hi => (mem_filter.mp (hT hi)).1,e,a,
    fun i hi => (mem_filter.mp (hT hi)).2⟩

lemma star_sequence [DecidableEq I] (M : I → I → A) (hs : ∀ i j, M i j = M j i)
    {m : ℕ} (S : Finset I) (h : tower (Fintype.card A) m ≤ #S) :
    ∃ T ⊆ S, #T = m ∧ ∃ f : I → A,
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → M i j = f i ∨ M i j = f j := by
  induction m generalizing S with
  | zero =>
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact ⟨∅,empty_subset _,card_empty,fun _ => a,by simp⟩
  | succ m ih =>
    rw [tower] at h
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #S by omega)
    have h' : Fintype.card A * tower (Fintype.card A) m ≤ #(S.erase i) := by
      rw [card_erase_of_mem hi]
      omega
    obtain ⟨U,hu,he,c,hc⟩ := homogeneous (S.erase i) (M i) h'
    obtain ⟨T,ht,htm,f,hf⟩ := ih U he.ge
    have he' {x : I} (hx : x ∈ T) := mem_erase.mp (hu (ht hx))
    have hn : i ∉ T := fun h => (he' h).1 rfl
    refine ⟨insert i T,insert_subset hi (fun _ hx => (he' hx).2),by simp [hn,htm],
      Function.update f i c,?_⟩
    intro x hx y hy hexy
    rcases mem_insert.mp hx with rfl|hxt
    · have hyt := (mem_insert.mp hy).resolve_left (Ne.symm hexy)
      left
      simpa using hc y (ht hyt)
    rcases mem_insert.mp hy with rfl|hyt
    · right
      rw [hs]
      simpa using hc x (ht hxt)
    simpa [(he' hxt).1,(he' hyt).1] using hf x hxt y hyt hexy

lemma block [Fintype I] [DecidableEq I]
    (M : I → I → A) (hs : ∀ i j, M i j = M j i)
    (m : ℕ) (h : threshold (Fintype.card A) m ≤ Fintype.card I) :
    ∃ B : Finset I, #B = Fintype.card A*m ∧
    ∃ b c, (∀ i ∈ B, M i i = b) ∧ ∀ i ∈ B, ∀ j ∈ B, i ≠ j → M i j = c := by
  rw [threshold] at h
  rw [← card_univ] at h
  obtain ⟨T,_,ht,f,hf⟩ := star_sequence M hs (univ : Finset I) (by simpa using h)
    (m := (Fintype.card A * Fintype.card A) * (Fintype.card A*m))
  obtain ⟨B,hB,e,⟨b,c⟩,hc⟩ := homogeneous T (fun i => (M i i,f i))
    (m := Fintype.card A*m) (by simp [ht])
  refine ⟨B,e,b,c,fun i hi => congrArg Prod.fst (hc i hi),?_⟩
  intro i hi j hj ne
  rcases hf i (hB hi) j (hB hj) ne with hh|hh
  · exact hh.trans (congrArg Prod.snd (hc i hi))
  · exact hh.trans (congrArg Prod.snd (hc j hj))

end

section
variable {I A : Type} [Fintype I] [DecidableEq I] [CommRing A]

def frozen (S : Finset I) (z x : I → A) : Prop := ∀ i ∉ S, x i = z i

def derivative (M : I → I → A) (l : I → A) (B : Finset I) (z : I → A) (i : I) : A :=
  l i + ∑ j ∈ Bᶜ, M i j * (z j + z j)

omit [DecidableEq I] in
lemma polarization (M : I → I → A) (hs : ∀ i j, M i j = M j i) (l x y : I → A) :
    Q M l x - Q M l y =
    ∑ i, (x i - y i) * (l i + ∑ j, M i j * (x j + y j)) := by
  have cross : (∑ i, ∑ j, M i j * y i * x j) = ∑ i, ∑ j, M i j * x i * y j := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [hs i j]
    ring
  have piece (i j : I) : (x i - y i) * (M i j * (x j + y j)) =
      M i j * x i * x j - M i j * y i * y j +
        (M i j * x i * y j - M i j * y i * x j) := by ring
  have first (i : I) : (x i - y i) * l i = l i*x i - l i*y i := by ring
  simp only [Q,mul_add (x _ - y _) (l _),mul_sum,first,piece,
    sum_add_distrib,sum_sub_distrib,cross]
  ring

lemma local_formula (M : I → I → A) (l : I → A) (B : Finset I) (z x y : I → A)
    (hx : frozen B z x) (hy : frozen B z y) {b c : A}
    (hb : ∀ i ∈ B, M i i = b)
    (hc : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → M i j = c)
    (i : I) (hi : i ∈ B) :
    l i + (∑ j, M i j * (x j + y j)) =
      derivative M l B z i + c * (∑ j ∈ B, (x j+y j)) + (b-c) * (x i+y i) := by
  have hin : (∑ j ∈ B, M i j * (x j + y j)) =
      c * (∑ j ∈ B, (x j+y j)) + (b-c) * (x i+y i) := by
    have ee : (∑ j ∈ B, M i j * (x j + y j)) =
        ∑ j ∈ B, (c * (x j+y j) + if i = j then (b-c)*(x i+y i) else 0) := by
      refine sum_congr rfl fun j hj => ?_
      by_cases e : i = j
      · subst j
        rw [hb _ hi, if_pos rfl]
        ring
      · simp [e,hc i hi j hj e]
    rw [ee,sum_add_distrib,← mul_sum]
    simp [hi]
  have hout : (∑ j ∈ Bᶜ, M i j * (x j + y j)) =
      ∑ j ∈ Bᶜ, M i j * (z j + z j) := by
    refine sum_congr rfl fun j hj => ?_
    rw [hx _ (mem_compl.mp hj),hy _ (mem_compl.mp hj)]
  rw [← sum_add_sum_compl B,hin,hout,derivative]
  ring

theorem constant (M : I → I → A) (hs : ∀ i j, M i j = M j i)
    (l : I → A) {B W : Finset I} (hw : W ⊆ B) (z x y : I → A)
    (hx : frozen B z x) (hy : frozen B z y) (hxy : frozen W y x)
    {b c a : A} (hb : ∀ i ∈ B, M i i = b)
    (hc : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → M i j = c)
    (ha : ∀ i ∈ W, derivative M l B z i = a)
    (he : moments x = moments y) : Q M l x = Q M l y := by
  let d := a + c * (∑ j ∈ B, (x j+y j))
  have step (i : I) :
      (x i-y i) * (l i + ∑ j, M i j * (x j+y j)) =
      d * (x i-y i) + (b-c) * (x i^2-y i^2) := by
    by_cases hi : i ∈ W
    · rw [local_formula M l B z x y hx hy hb hc i (hw hi), ha _ hi]
      unfold d
      ring
    · simp [hxy i hi]
  have e1 : (∑ i, x i) = ∑ i, y i := congrArg Prod.fst he
  have e2 : (∑ i, x i^2) = ∑ i, y i^2 := congrArg Prod.snd he
  apply sub_eq_zero.mp
  rw [polarization M hs]
  simp only [step,sum_add_distrib, ← mul_sum,sum_sub_distrib,e1,e2]
  ring

end

section
variable {I A : Type} [Fintype I] [DecidableEq I] [CommRing A] [Fintype A] [DecidableEq A]

def slice (C : Finset (I → A)) (W : Finset I) (z : I → A) :=
  C.filter (fun x => frozen W z x)

def upper (S : Finset (I → A)) (t : A × A) (m u v : ℕ) : Prop :=
  ∀ W : Finset I, #W = m → ∀ z, ratio S (slice (classes t) W z) u v

lemma cut_ratio {S C : Finset (I → A)} {u v : ℕ} (B : Finset I)
    (hs : ∀ z ∈ C, ratio S (slice C B z) u v) : ratio S C u v := by
  let f : (I → A) → (I → A) := fun x i => if i ∈ B then 0 else x i
  have fe (x z : I → A) : f x = f z ↔ frozen B z x := by
    constructor
    · intro h i hi
      simpa [f,hi] using congrFun h i
    intro h
    funext i
    by_cases hi : i ∈ B
    · simp [f,hi]
    simp [f,hi,h i hi]
  have per (b : I → A) :
      #((S ∩ C).filter (fun x => f x = b)) * v ≤ u * #(C.filter (fun x => f x = b)) := by
    have Eq : (S ∩ C).filter (fun x => f x = b) = S ∩ C.filter (fun x => f x = b) := by
      ext x
      simp [and_assoc]
    rw [Eq]
    by_cases hb : ∃ z ∈ C, f z = b
    · obtain ⟨z,hz,rfl⟩ := hb
      have E : C.filter (fun x => f x = f z) = slice C B z := by
        ext x
        simp [slice,fe]
      rw [E]
      exact hs z hz
    have h0 : C.filter (fun x => f x = b) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hb ⟨x,mem_filter.mp hx⟩
    simp [h0]
  have ht := sum_le_sum (s := univ) (fun b _ => per b)
  rw [← sum_mul,← mul_sum,← card_eq_sum_card_fiberwise (s := S ∩ C)
    (f := f) (t := univ) (fun _ _ => mem_univ _),
    ← card_eq_sum_card_fiberwise (s := C) (f := f) (t := univ) (fun _ _ => mem_univ _)] at ht
  exact ht

theorem observed {S : Finset (I → A)} {t : A × A} {m u v : ℕ}
    (hk : threshold (Fintype.card A) m ≤ Fintype.card I)
    (hu : upper S t m u v) (M : I → I → A) (hs : ∀ i j, M i j = M j i)
    (l : I → A) (E : Set A) :
    ratio S ((classes t).filter (fun x => Q M l x ∈ E)) u v := by
  obtain ⟨B,hB,b,c,hb,hc⟩ := block M hs m hk
  let C : Finset (I → A) := (classes t).filter (fun x => Q M l x ∈ E)
  apply cut_ratio B
  intro z _
  obtain ⟨W,hw,hm,a,ha⟩ := homogeneous B (derivative M l B z) hB.ge
  apply cut_ratio W
  intro y hy
  obtain ⟨hy',hyz⟩ := mem_filter.mp hy
  have eq : slice (slice C B z) W y = slice (classes t) W y := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,hxy⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,hxy⟩
    intro hx
    obtain ⟨hx,hxy⟩ := mem_filter.mp hx
    have hxz : frozen B z x := fun i hi =>
      (hxy _ (fun h => hi (hw h))).trans (hyz i hi)
    have he : moments x = moments y :=
      (mem_filter.mp hx).2.trans (mem_filter.mp (mem_filter.mp hy').1).2.symm
    have g := constant M hs l hw z x y hxz hyz hxy hb hc ha he
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hx,?_⟩,hxz⟩,hxy⟩
    rw [g]
    exact (mem_filter.mp hy').2
  change ratio S (slice (slice C B z) W y) u v
  rw [eq]
  exact hu W hm y

def project (W : Finset I) (x : I → A) : W → A := fun i => x i
def restore (W : Finset I) (z : I → A) (p : W → A) : I → A :=
  fun i => if hi : i ∈ W then p ⟨i,hi⟩ else z i

omit [Fintype I] [CommRing A] [Fintype A] [DecidableEq A] in
lemma back (W : Finset I) (z : I → A) (p : W → A) :
    project W (restore W z p) = p := by
  funext i
  simp [project,restore,i.property]

omit [Fintype I] [CommRing A] [Fintype A] [DecidableEq A] in
lemma forth {W : Finset I} {x z : I → A} (h : frozen W z x) :
    restore W z (project W x) = x := by
  funext i
  by_cases hi : i ∈ W
  · simp [project,restore,hi]
  simp [restore,hi,h i hi]

omit [Fintype I] [CommRing A] [Fintype A] [DecidableEq A] in
lemma restore_frozen (W : Finset I) (z : I → A) (p : W → A) :
    frozen W z (restore W z p) := fun i hi => by simp [restore,hi]

omit [Fintype I] [CommRing A] [Fintype A] [DecidableEq A] in
lemma restore_inj (W : Finset I) (z : I → A) : Function.Injective (restore W z) := by
  intro p q e
  simpa only [back] using congrArg (project W) e

omit [Fintype A] [DecidableEq A] in
lemma moment_shift (W : Finset I) (z : I → A) (p : W → A) :
    moments (restore W z p) = moments p +
      ((∑ i ∈ Wᶜ, z i), ∑ i ∈ Wᶜ, z i ^ 2) := by
  have e1 : (∑ i ∈ W, restore W z p i) = ∑ i, p i := by
    rw [← sum_attach]
    simp only [restore,Finset.coe_mem,dif_pos]
    rfl
  have e2 : (∑ i ∈ W, restore W z p i^2) = ∑ i, p i ^ 2 := by
    rw [← sum_attach]
    simp only [restore,Finset.coe_mem,dif_pos]
    rfl
  have g1 : (∑ i ∈ Wᶜ, restore W z p i) = ∑ i ∈ Wᶜ, z i :=
    sum_congr rfl fun i hi => restore_frozen W z p i (mem_compl.mp hi)
  have g2 : (∑ i ∈ Wᶜ, restore W z p i^2) = ∑ i ∈ Wᶜ, z i ^ 2 :=
    sum_congr rfl fun i hi => congrArg (fun a => a ^ 2) (restore_frozen W z p i (mem_compl.mp hi))
  apply Prod.ext
  · change (∑ i, restore W z p i) = (∑ i, p i) + ∑ i ∈ Wᶜ, z i
    rw [← sum_add_sum_compl W,e1,g1]
  · change (∑ i, restore W z p i ^ 2) = (∑ i, p i ^ 2) + ∑ i ∈ Wᶜ, z i ^ 2
    rw [← sum_add_sum_compl W,e2,g2]

omit [Fintype I] [CommRing A] [Fintype A] [DecidableEq A] in
lemma projected_legal {S : Finset (I → A)} (hl : legal S) (W : Finset I)
    (hw : W.Nonempty) (z : I → A) (P : Finset (W → A))
    (hp : ∀ p ∈ P, restore W z p ∈ S) : legal P := by
  obtain ⟨c,sy,pr,tr⟩ := hl
  obtain ⟨i,hi⟩ := hw
  let dec : I → W := fun j => if hj : j ∈ W then ⟨j,hj⟩ else ⟨i,hi⟩
  let e := restore W z
  have slot {p q} (h1 : p ∈ P) (h2 : q ∈ P) (ne : p ≠ q) :
      c (e p) (e q) ∈ W := by
    by_contra hn
    exact pr _ (hp _ h1) _ (hp _ h2) ((restore_inj W z).ne ne)
      ((restore_frozen _ _ p _ hn).trans (restore_frozen _ _ q _ hn).symm)
  have pull {p q} (h1 : p ∈ P) (h2 : q ∈ P) (ne : p ≠ q) :
      (dec (c (e p) (e q))).val = c (e p) (e q) := by simp [dec,slot h1 h2 ne]
  refine ⟨fun p q => dec (c (e p) (e q)),fun p h1 q h2 => congrArg dec
    (sy _ (hp _ h1) _ (hp _ h2)),?_,?_⟩
  · intro p h1 q h2 ne eq
    apply pr _ (hp _ h1) _ (hp _ h2) ((restore_inj W z).ne ne)
    change e p (c (e p) (e q)) = e q (c (e p) (e q))
    rw [← pull h1 h2 ne]
    exact (congrFun (back W z p) _).trans (eq.trans (congrFun (back W z q) _).symm)
  · intro p h1 q h2 r h3 e1 e2 e3 g h
    apply tr _ (hp _ h1) _ (hp _ h2) _ (hp _ h3)
      ((restore_inj W z).ne e1) ((restore_inj W z).ne e2) ((restore_inj W z).ne e3)
    · exact (pull h1 h2 e1).symm.trans ((congrArg Subtype.val g).trans (pull h1 h3 e2))
    · exact (pull h1 h2 e1).symm.trans ((congrArg Subtype.val h).trans (pull h2 h3 e3))

theorem local_bound {S : Finset (I → A)} (hl : legal S)
    {m u v : ℕ} (hm : 0 < m) (hs : small A m u v) (t : A × A) :
    upper S t m u v := by
  intro W hw z
  let C := slice (classes t) W z
  let P := (S ∩ C).image (project W)
  have lift {p : W → A} (h : p ∈ P) : restore W z p ∈ S ∩ C := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rwa [forth (mem_filter.mp (mem_inter.mp hx).2).2]
  have he : #P = #(S ∩ C) := by
    apply card_image_of_injOn
    intro x hx y hy e
    exact (forth (mem_filter.mp (mem_inter.mp hx).2).2).symm.trans
      ((congrArg (restore W z) e).trans (forth (mem_filter.mp (mem_inter.mp hy).2).2))
  let a := t - ((∑ i ∈ Wᶜ, z i), ∑ i ∈ Wᶜ, z i ^ 2)
  have hclass (p : W → A) : restore W z p ∈ C ↔ p ∈ classes a := by
    simp only [C,slice,mem_filter,classes,mem_univ,true_and,restore_frozen,and_true,moment_shift]
    exact eq_sub_iff_add_eq.symm
  have hp := projected_legal hl W (card_pos.mp (hw.symm ▸ hm)) z P
    (fun _ h => (mem_inter.mp (lift h)).1)
  have lo := hs W (by simpa using hw) P hp a
    (fun _ h => (hclass _).mp (mem_inter.mp (lift h)).2)
  have hc : #(classes (I := W) a) ≤ #C := by
    rw [← card_image_of_injective _ (restore_inj W z)]
    apply card_le_card
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (hclass p).mpr hp
  rw [he] at lo
  exact lo.trans (Nat.mul_le_mul_left u hc)

end

end OMA.R_mo_513849_R4

open OMA.R_mo_513849_R4 in
theorem OMA.solution : OMA.R_mo_513849_R4.H1 := by
  intro R _ _ _
  dsimp only
  intro m u v hm hu
  have hsmall : small R m u v := hu
  refine ⟨threshold (Fintype.card R) m,?_⟩
  intro I _ _ hk S hS t M hs l E
  have hl : legal S := hS
  exact observed hk (local_bound hl hm hsmall t) M hs l E

