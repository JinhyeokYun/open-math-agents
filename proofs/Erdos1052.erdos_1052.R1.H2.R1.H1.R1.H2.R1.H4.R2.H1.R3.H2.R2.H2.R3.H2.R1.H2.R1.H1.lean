import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-! Two-adic valuation bounds in every 257 forest. -/

namespace Clip257
open Finset

theorem packed {α : Type*} (s : Finset α) (f : α → ℕ) (B : ℕ)
    (step : ∀ x ∈ s, f x ≤ B + ∑ y ∈ s with f y < f x, f y) :
    B + ∑ y ∈ s, f y ≤ B * 2^s.card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨a,ha,top⟩ := s.exists_max_image f h
    have sub (x : α) (hx : x ∈ s) :
        (s.filter fun y => f y < f x) ⊆ s.erase a := by
      intro y hy
      obtain ⟨mem,lt⟩ := mem_filter.mp hy
      exact mem_erase.mpr ⟨fun eq => (lt.trans_le (top x hx)).ne (congrArg f eq),mem⟩
    have old : B + ∑ y ∈ s.erase a, f y ≤ B * 2^(s.erase a).card := by
      apply ih _ (erase_ssubset ha)
      intro x hx
      have m := (mem_erase.mp hx).2
      have e : (s.erase a).filter (fun y => f y < f x) = s.filter (fun y => f y < f x) := by
        ext y
        exact ⟨fun q => mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp q).1).2,(mem_filter.mp q).2⟩,
          fun q => mem_filter.mpr ⟨sub x m q,(mem_filter.mp q).2⟩⟩
      rw [e]
      exact step x m
    have extra := (step a ha).trans (Nat.add_le_add_left
      (sum_le_sum_of_subset_of_nonneg (sub a ha) (fun _ _ _ => Nat.zero_le _)) B)
    have ce : s.card = (s.erase a).card + 1 := by
      rw [card_erase_of_mem ha]
      have e := card_pos.mpr h
      omega
    rw [ce,pow_succ,←mul_assoc,←sum_erase_add _ _ ha]
    omega

end Clip257

namespace Clip257
open Finset

theorem cap {D C : ℕ} (T H : Finset ℕ) (g h : ℕ → ℕ)
    (step : ∀ N ≤ D, N ≤ C + (∑ x ∈ T, if g x < N then g x else 0) +
      (∑ x ∈ H, if h x < N then h x else 0)) :
    D ≤ C * 2^(T.card + H.card) := by
  let s := T.disjSum H
  let w : ℕ ⊕ ℕ → ℕ := Sum.elim g h
  let f := fun x => min D (w x)
  have cut : ∀ N ≤ D, N ≤ C + ∑ x ∈ s with f x < N, f x := by
    intro N hn
    rw [sum_filter]
    have eq : ∀ x, (if f x < N then f x else 0) = if w x < N then w x else 0 := by
      intro x; unfold f; split_ifs <;> omega
    simp_rw [eq]
    unfold s
    rw [sum_disjSum,← add_assoc]
    exact step N hn
  have pay := packed s f C (fun x _ => cut _ (min_le_left ..))
  have last := le_trans (cut D le_rfl) (Nat.add_le_add_left
      (sum_le_sum_of_subset_of_nonneg (f:=f) (filter_subset _ _) (by intros;omega)) C)
  have sc : s.card = T.card + H.card := card_disjSum ..
  rw [←sc]
  exact last.trans pay

end Clip257

namespace Clip257
open Finset

theorem partition_exact {S R : Finset ℕ} {I : ℕ → Finset ℕ} (rs : R ⊆ S)
    (inside : ∀ y ∈ S, I y ⊆ S) (cover : ∀ x ∈ S, x ∈ R ∨ ∃ y ∈ S, x ∈ I y)
    (apart : ∀ x ∈ R, ∀ y ∈ S, x ∉ I y)
    (own : ∀ x y z : ℕ, y ∈ S → z ∈ S → x ∈ I y → x ∈ I z → y=z)
    (B : Finset ℕ) (bs : B ⊆ S) (one : ∀ y ∈ S, y ∉ B → (I y).card=1) :
    ∃ T : Finset ℕ, T=R ∪ B.biUnion I ∧ T.card = B.card ∧ (∑ y ∈ B,(I y).card) ≤ B.card ∧
      (∀ f : ℕ → ℕ, (∏ x ∈ R, f x)*(∏ y ∈ B, ∏ x ∈ I y, f x) = ∏ x ∈ T, f x) ∧
      (∀ f : ℕ → ℕ, (∏ y ∈ S, ∏ x ∈ I y, f x)*(∏ x ∈ R, f x) = ∏ x ∈ S, f x) := by
  classical
  have sep (X : Finset ℕ) (hx : X ⊆ S) : (↑X : Set ℕ).PairwiseDisjoint I := by
    intro y hy z hz ne
    exact disjoint_left.mpr fun x hxy hxz => ne (own x y z (hx hy) (hx hz) hxy hxz)
  have dis (X : Finset ℕ) (hx : X ⊆ S) : Disjoint R (X.biUnion I) := by
    apply disjoint_left.mpr
    intro x hr hm
    obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp hm
    exact apart x hr y (hx hy) hxy
  have full : R ∪ S.biUnion I = S := by
    ext x
    rw [mem_union,mem_biUnion]
    exact ⟨fun h => h.elim (fun r => rs r)
      (fun ⟨y,hy,m⟩ => inside y hy m),cover x⟩
  have count : R.card + (∑ y ∈ S, (I y).card) = S.card := by
    have h := congrArg Finset.card full
    rwa [card_union_of_disjoint (dis S (by rfl)),card_biUnion (sep S (by rfl))] at h
  have left : (∑ y ∈ S \ B,(I y).card) = S.card - B.card := by
    calc
      _ = ∑ _y ∈ S \ B, 1 := sum_congr rfl fun y hy =>
        one y (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2
      _ = _ := by simp [card_sdiff_of_subset bs]
  have split := sum_sdiff bs (f:=fun y => (I y).card)
  have le := card_le_card bs
  have eq : R.card + (∑ y ∈ B,(I y).card) = B.card := by omega
  refine ⟨R ∪ B.biUnion I,rfl,?_,by omega,?_,?_⟩
  · rwa [card_union_of_disjoint (dis B bs),card_biUnion (sep B bs)]
  · intro f
    rw [prod_union (dis B bs),prod_biUnion (sep B bs)]
  · intro f
    calc
      _ = ∏ x ∈ R ∪ S.biUnion I, f x := by
        rw [prod_union (dis S (by rfl)),prod_biUnion (sep S (by rfl)),mul_comm]
      _ = _ := by rw [full]

end Clip257

/- Signed approximations of arbitrary prime trees at a dyadic cutoff. -/
namespace Clip257
open Finset

def u (y : ℕ) := (y-1).factorization 2
def v (y : ℕ) := (y+1).factorization 2
def b (y : ℕ) := (y+1).factorization 257
def low (N k : ℕ) := if k<N then k else 0

structure Rows (S : Finset ℕ) (I : ℕ → Finset ℕ) : Prop where
  large : ∀ y ∈ S, 2 < y
  inside : ∀ y ∈ S, I y ⊆ S
  below : ∀ y ∈ S, ∀ x ∈ I y, x < y
  row : ∀ y ∈ S, y+1 = 2^(v y)*257^(b y)*(∏ x ∈ I y,x)

noncomputable def shadow (I : ℕ → Finset ℕ) (N y : ℕ) : ℤ :=
  if N ≤ u y then 1 else if N ≤ v y then -1 else
    2^(v y)*257^(b y)*(∏ x ∈ (I y).attach,
      if _h : x.val < y then shadow I N x.val else 1)-1
termination_by y

noncomputable def pot (I : ℕ → Finset ℕ) (N y : ℕ) :=
  1 + (shadow I N y - 1).natAbs / 2^(u y)

variable {S : Finset ℕ} {I : ℕ → Finset ℕ} {N y : ℕ}

theorem eval (F : Rows S I) (hy : y ∈ S) (N : ℕ) :
    shadow I N y = if N ≤ u y then 1 else if N ≤ v y then -1 else
      2^(v y)*257^(b y)*(∏ x ∈ I y, shadow I N x)-1 := by
  rw [shadow]
  have eq : (∏ x ∈ (I y).attach, if _h : x.val < y then shadow I N x.val else 1) =
      ∏ x ∈ I y, shadow I N x := by
    conv_rhs => rw [← prod_attach]
    refine prod_congr rfl ?_
    intro x _
    exact dif_pos (F.below _ hy _ x.property)
  rw [eq]

lemma product_eq (T : Finset ℕ) (g : ℕ → ℤ) (N : ℕ)
    (mod : ∀ x ∈ T, g x ≡ x [ZMOD (2:ℤ)^N]) :
    ∏ x ∈ T, g x ≡ ∏ x ∈ T,(x:ℤ) [ZMOD (2:ℤ)^N] := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T h ih =>
    rw [prod_insert h,prod_insert h]
    exact (mod _ (mem_insert_self ..)).mul (ih (fun y hy => mod y (mem_insert_of_mem hy)))

theorem shadow_eq (F : Rows S I) (hy : y ∈ S) (N : ℕ) :
    shadow I N y ≡ y [ZMOD (2:ℤ)^N] := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    rw [eval F hy]
    split
    next h =>
      have d : 2^N ∣ y-1 := (pow_dvd_pow _ h).trans (Nat.ordProj_dvd _ _)
      have big := F.large y hy
      apply Int.modEq_of_dvd
      have cast : (2:ℤ)^N ∣ (↑(y-1:ℕ):ℤ) := by exact_mod_cast d
      rw [Nat.cast_sub (by omega : 1 ≤ y),Nat.cast_one] at cast
      exact cast
    next =>
      split
      next h =>
        have d : 2^N ∣ y+1 := (pow_dvd_pow _ h).trans (Nat.ordProj_dvd _ _)
        apply Int.modEq_of_dvd
        rw [sub_neg_eq_add]
        exact_mod_cast d
      next =>
        have eq := congrArg (Nat.cast : ℕ → ℤ) (F.row y hy)
        push_cast at eq
        have step := product_eq (I y) (shadow I N) N
          (fun x hx => ih x (F.below _ hy _ hx) (F.inside _ hy hx))
        have m := (step.mul_left ((2:ℤ)^(v y)*257^(b y))).sub_right 1
        rw [←eq,add_sub_cancel_right] at m
        exact m

lemma nonzero (I : ℕ → Finset ℕ) (N y : ℕ) : 0 < pot I N y := by
  unfold pot
  positivity

lemma cost (I : ℕ → Finset ℕ) (N y : ℕ) :
    (shadow I N y).natAbs ≤ 2^(low N (u y))*pot I N y := by
  unfold low pot
  split
  next h =>
    have pos : 0 < 2^(u y) := by positivity
    have d := Nat.mod_add_div (shadow I N y - 1).natAbs (2^(u y))
    have t := Nat.mod_lt (shadow I N y - 1).natAbs pos
    rw [mul_add,mul_one]
    omega
  next h =>
    rw [shadow,if_pos (by omega : N ≤ u y)]
    norm_num

lemma straight (F : Rows S I) (hy : y ∈ S) (N : ℕ) (v1 : v y = 1) (b0 : b y = 0)
    (one : (I y).card=1) : pot I N y ≤ ∏ x ∈ I y, pot I N x := by
  obtain ⟨x,eq⟩ := card_eq_one.mp one
  have hx := F.large x (F.inside y hy (by simp [eq]))
  have row := F.row y hy
  rw [v1,b0,pow_zero,pow_one,mul_one,eq,prod_singleton] at row
  have h : u y = u x+1 := by
    unfold u
    rw [show y-1 = (x-1)*2 by omega,
      Nat.factorization_mul (by omega) (by decide),Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two]
  rw [eq,prod_singleton]
  by_cases big : N ≤ u y
  · unfold pot
    rw [eval F hy,if_pos big]
    simp
  have diff : shadow I N y-1=2*(shadow I N x -1) := by
    rw [eval F hy,if_neg big,if_neg (by omega : ¬N ≤ v y),v1,b0,eq,prod_singleton]
    ring
  unfold pot
  rw [diff,Int.natAbs_mul,h,pow_succ']
  change 1 + 2 * _ / (2 * _) ≤ _
  rw [Nat.mul_div_mul_left _ _ (by decide)]

lemma absolute (T : Finset ℕ) (g : ℕ → ℤ) :
    (∏ x ∈ T, g x).natAbs = ∏ x ∈ T,(g x).natAbs := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T h ih => rw [prod_insert h,prod_insert h,Int.natAbs_mul,ih]

theorem inner_cost (F : Rows S I) (hy : y ∈ S) (N : ℕ) :
    pot I N y ≤ 2^(3+9*b y+low N (v y))*
      ∏ x ∈ I y, (2^(low N (u x))*pot I N x) := by
  let z := ∏ x ∈ I y, (2^(low N (u x))*pot I N x)
  have zp : 0 < z := prod_pos fun x _ => Nat.mul_pos (by positivity) (nonzero I N x)
  have hp : 0 < 2^(9*b y+low N (v y))*z := by positivity
  rw [add_assoc,pow_add, mul_assoc]
  change _ ≤ 8 * (_ * z)
  unfold pot
  refine (Nat.add_le_add_left (Nat.div_le_self _ _) 1).trans ?_
  rw [eval F hy]
  split
  next => norm_num; omega
  next =>
    split
    next => norm_num; omega
    next h =>
      have le : (∏ x ∈ I y, shadow I N x).natAbs ≤ z := by
        rw [absolute]
        exact prod_le_prod' fun x _ => cost I N x
      have p : 257^(b y) ≤ 2^(9*b y) := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (by decide) _
      have mh := Nat.mul_le_mul (Nat.mul_le_mul_left (2^(v y)) p) le
      have main : ((2:ℤ)^(v y)*257^(b y)*(∏ x ∈ I y, shadow I N x)).natAbs ≤
          2^(9*b y+low N (v y))*z := by
        rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,
          low,if_pos (by omega : v y < N),pow_add,mul_comm (2^(9*b y))]
        exact mh
      omega

end Clip257

namespace Clip257
open Finset

variable {S B R T : Finset ℕ} {I : ℕ → Finset ℕ} {D : ℕ}

def expense (B : Finset ℕ) (N : ℕ) :=
  ∑ y ∈ B, (3+9*b y+low N (v y))

def high (B : Finset ℕ) := B.filter fun y => 2 ≤ v y

theorem potential (F : Rows S I) (bs : B ⊆ S)
    (regular : ∀ y ∈ S, y ∉ B → v y=1 ∧ b y=0 ∧ (I y).card=1)
    (join : ∀ f : ℕ → ℕ, (∏ x ∈ R,f x)*(∏ y ∈ B,∏ x ∈ I y,f x) = ∏ x ∈ T,f x)
    (all : ∀ f : ℕ → ℕ,(∏ y ∈ S,∏ x ∈ I y,f x)*(∏ x ∈ R,f x)=∏ x ∈ S,f x)
    (N : ℕ) :
    (∏ x ∈ R, shadow I N x).natAbs ≤ 2^(expense B N + ∑ x ∈ T, low N (u x)) := by
  let c := fun y => 2^(low N (u y))
  let r := pot I N
  let a := fun y => 3+9*b y+low N (v y)
  have step : ∏ y ∈ B, r y ≤
      (2^(expense B N) * (∏ y ∈ B,∏ x ∈ I y,c x)) * (∏ y ∈ B,∏ x ∈ I y,r x) := by
    calc
      _ ≤ ∏ y ∈ B,(2^(a y)*(∏ x ∈ I y, c x*r x)) :=
        prod_le_prod' (fun y hy => inner_cost F (bs hy) N)
      _ = _ := by
        simp only [prod_mul_distrib,prod_pow_eq_pow_sum]
        unfold a expense c
        simp only [prod_pow_eq_pow_sum]
        ring
  have free : ∏ y ∈ S \ B, r y ≤ ∏ y ∈ S \ B,∏ x ∈ I y,r x := by
    apply prod_le_prod'
    intro y hy
    obtain ⟨ys,yb⟩ := mem_sdiff.mp hy
    obtain ⟨h1,h2,h3⟩ := regular y ys yb
    exact straight F ys N h1 h2 h3
  have comb : ∏ x ∈ R,r x ≤ 2^(expense B N) * (∏ y ∈ B,∏ x ∈ I y,c x) := by
    have pos : 0 < ∏ y ∈ S,∏ x ∈ I y,r x := prod_pos fun _ _ =>
      prod_pos fun _ _ => nonzero _ _ _
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [all r]
    calc
      _ = (∏ y ∈ S \ B,r y) * (∏ y ∈ B,r y) := (prod_sdiff bs).symm
      _ ≤ _ := Nat.mul_le_mul free step
      _ = _ := by
        rw [mul_left_comm,prod_sdiff bs,mul_comm]
  rw [absolute,pow_add,←prod_pow_eq_pow_sum]
  change ∏ x ∈ R, (shadow I N x).natAbs ≤ 2^(expense B N)*(∏ x ∈ T,c x)
  calc
    _ ≤ ∏ x ∈ R, (c x*r x) := prod_le_prod' fun x _ => cost I N x
    _ = _ := prod_mul_distrib
    _ ≤ _ := Nat.mul_le_mul_left _ comb
    _ = _ := by rw [←join c];ring

theorem obstruction (F : Rows S I) (rs : R ⊆ S) (base : 2^D+1 = 257*(∏ x ∈ R,x))
    {N J : ℕ} (hd : N ≤ D) (size : (∏ x ∈ R, shadow I N x).natAbs ≤ 2^J) :
    N ≤ 10 + J := by
  let g := ∏ x ∈ R, shadow I N x
  have p : (257:ℤ)*(∏ x ∈ R,(x:ℤ)) = 2^D+1 := by
    simpa using (congrArg (Nat.cast : ℕ → ℤ) base.symm)
  have m := (product_eq R (shadow I N) N (fun x hx => shadow_eq F (rs hx) N)).mul_left 257
  rw [p] at m
  have m2 : (2:ℤ)^D ≡ 0 [ZMOD (2:ℤ)^N] :=
    Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ hd)
  have m3 := m.trans (m2.add_right 1)
  rw [zero_add] at m3
  have dvd : (2:ℤ)^N ∣ 257*g-1 := m3.symm.dvd
  have h : 2^N ∣ (257*g-1).natAbs := by
    obtain ⟨k,hk⟩ := dvd
    refine ⟨k.natAbs,?_⟩
    rw [hk,Int.natAbs_mul,Int.natAbs_pow]
    rfl
  have lo := Nat.le_of_dvd (by omega : 0 < (257*g-1).natAbs) h
  have up := Int.natAbs_sub_le (257*g) 1
  rw [Int.natAbs_mul] at up
  change g.natAbs ≤ 2^J at size
  apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
  rw [pow_add]
  have t : 0 < 2^J := by positivity
  norm_num at up ⊢
  omega

theorem fee (B : Finset ℕ) (N : ℕ) :
    expense B N ≤ 4*B.card + 9*(∑ y ∈ B, b y) + ∑ y ∈ high B, low N (v y) := by
  unfold expense high
  rw [sum_filter,Finset.mul_sum]
  have c : 4*B.card = ∑ _ ∈ B, (4:ℕ) := by simp [mul_comm]
  rw [c,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro y hy
  unfold low
  split_ifs <;> omega

theorem spectrum (F : Rows S I) (rs : R ⊆ S) (base : 2^D+1 = 257*(∏ x ∈ R,x))
    (bs : B ⊆ S)
    (regular : ∀ y ∈ S, y ∉ B → v y=1 ∧ b y=0 ∧ (I y).card=1)
    (join : ∀ f : ℕ → ℕ, (∏ x ∈ R,f x)*(∏ y ∈ B,∏ x ∈ I y,f x) = ∏ x ∈ T,f x)
    (all : ∀ f : ℕ → ℕ,(∏ y ∈ S,∏ x ∈ I y,f x)*(∏ x ∈ R,f x)=∏ x ∈ S,f x)
    (count : T.card=B.card) :
    let C := 10+4*B.card+9*(∑ y ∈ B,b y)
    (∀ N ≤ D, N ≤ C + (∑ x ∈ T, low N (u x)) + ∑ y ∈ high B, low N (v y)) ∧
      D ≤ C*2^(B.card + (high B).card) := by
  intro C
  have step : ∀ N ≤ D, N ≤ C + (∑ x ∈ T, low N (u x)) + ∑ y ∈ high B, low N (v y) := by
    intro N hn
    have r := obstruction F rs base hn (potential F bs regular join all N)
    have q := fee B N
    unfold C
    omega
  refine ⟨step,?_⟩
  have cut := cap T (high B) u v step
  rwa [count] at cut

end Clip257

namespace Clip257
open Finset

def irregular (S : Finset ℕ) (I : ℕ → Finset ℕ) :=
  S.filter fun y => ¬(v y = 1 ∧ b y = 0 ∧ (I y).card = 1)

def Rule (D : ℕ) (S R : Finset ℕ) (I : ℕ → Finset ℕ) : Prop :=
  let B := irregular S I
  let H := high B
  let T := R ∪ B.biUnion I
  let K := ∑ y ∈ B,b y
  let C := 10+4*B.card+9*K
  B.card ≤ 2*(H.card+K) ∧
  (∀ N ≤ D, N ≤ C + (∑ x ∈ T, low N (u x)) + ∑ y ∈ H, low N (v y)) ∧
  D ≤ C*2^(B.card+H.card)

variable {S R : Finset ℕ} {I : ℕ → Finset ℕ} {D : ℕ}

theorem rows_rule (F : Rows S I) (pos : ∀ y ∈ S, 1 ≤ v y) (rs : R ⊆ S)
    (cover : ∀ x ∈ S, x ∈ R ∨ ∃ y ∈ S, x ∈ I y)
    (apart : ∀ x ∈ R, ∀ y ∈ S, x ∉ I y)
    (own : ∀ x y z : ℕ, y ∈ S → z ∈ S → x ∈ I y → x ∈ I z → y=z)
    (base : 2^D+1 = 257*(∏ x ∈ R,x)) : Rule D S R I := by
  let B := irregular S I
  have bs : B ⊆ S := filter_subset ..
  have reg : ∀ y ∈ S, y ∉ B → v y=1 ∧ b y=0 ∧ (I y).card=1 := by
    intro y hy h
    by_contra ne
    exact h (mem_filter.mpr ⟨hy,ne⟩)
  obtain ⟨T,eq,ct,bc,join,all⟩ :=
    partition_exact rs F.inside cover apart own B bs (fun _ hy no => (reg _ hy no).2.2)
  have pay : 2*B.card ≤ 2*(high B).card + 2*(∑ y ∈ B,b y) + ∑ y ∈ B,(I y).card := by
    have c (A : Finset ℕ) : 2*A.card = ∑ _ ∈ A,(2:ℕ) := by simp [mul_comm]
    rw [c B, c (high B),Finset.mul_sum,high,sum_filter,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro y hy
    have hv := pos y (bs hy)
    have ne : ¬(v y=1 ∧ b y=0 ∧ (I y).card=1) := (mem_filter.mp hy).2
    have lo := F.large y (bs hy)
    have nz : ¬(v y=1 ∧ b y=0 ∧ (I y).card=0) := by
      rintro ⟨h1,h2,h3⟩
      have row := F.row y (bs hy)
      rw [h1,h2,card_eq_zero.mp h3,prod_empty] at row
      norm_num at row
      omega
    split <;> omega
  refine ⟨?_,?_⟩
  · change B.card ≤ 2*((high B).card + ∑ y ∈ B,b y)
    omega
  · have spec := spectrum F rs base bs reg join all ct
    rw [eq] at spec
    exact spec

end Clip257

namespace ClipPhysical
open Finset Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3
  (exclude_seed_multiple seed_valuation)

def ordinary (n : ℕ) := (n.primeFactors.erase 2).erase 257

def Repeated (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257

structure System (P : Finset ℕ) (a e : ℕ) : Prop where
  pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257
  bal : (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*257^e*(∏ p ∈ P,p)

def Side (P U : Finset ℕ) : Prop :=
  U ⊆ P ∧ ∀ x ∈ P, ∀ y ∈ P, x ∣ y+1 → (x ∈ U ↔ y ∈ U)

noncomputable def fibre (P : Finset ℕ) (d : ℕ) := P.filter fun p =>
  ∃ r ∈ P, r ∣ 2^(8*d)+1 ∧
    Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x+1) r p

theorem physical {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : Repeated n) :
    System (ordinary n) (padicValNat 2 n) (n.factorization 257) := by
  have hz : Nat.Prime 257 := by norm_num
  have eq : ordinary n = (n.primeFactors.erase 2).filter (fun r => r ∉ ({257}:Finset ℕ)) := by
    ext r
    simp only [ordinary,mem_erase,mem_filter,mem_singleton]
    exact and_comm
  obtain ⟨hzn,simple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨_,bal⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩) (by norm_num) simple
  rw [Nat.factorization_def n Nat.prime_two, ← eq] at bal
  refine ⟨?_,bal⟩
  intro p hp
  obtain ⟨h1,h⟩ := mem_erase.mp hp
  obtain ⟨h2,h⟩ := mem_erase.mp h
  exact ⟨(Nat.mem_primeFactors.mp h).1,h2,h1⟩

variable {P R U : Finset ℕ} {a e d : ℕ}

theorem source {x : ℕ} (h : x ∈ fibre P d) :
    x ∣ 2^(8*d)+1 ∨ ∃ y ∈ fibre P d, x ∣ y+1 := by
  obtain ⟨_,r,rp,rd,path⟩ := mem_filter.mp h
  cases path with
  | refl => exact Or.inl rd
  | @tail p _ prev edge =>
    exact Or.inr ⟨p,mem_filter.mpr ⟨edge.1,r,rp,rd,prev⟩,edge.2.2⟩

theorem into_fibre {x : ℕ} (hx : x ∈ P)
    (h : x ∣ 2^(8*d)+1 ∨ ∃ y ∈ fibre P d, x ∣ y+1) : x ∈ fibre P d := by
  rcases h with h|⟨p,hp,he⟩
  · exact mem_filter.mpr ⟨hx,x,hx,h,Relation.ReflTransGen.refl⟩
  obtain ⟨pp,r,rp,rd,path⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hx,r,rp,rd,path.tail ⟨pp,hx,he⟩⟩

theorem seed (ha : a%16 = 8) (hd : d ∣ a/8) :
    8*d%16 = 8 ∧ 8*d ∣ a ∧ 2^(8*d)+1 ∣ 2^a+1 := by
  obtain ⟨k,hk⟩ := hd
  have odd : Odd (d*k) := ⟨a/16,by omega⟩
  obtain ⟨⟨w,hw⟩,ok⟩ := Nat.odd_mul.mp odd
  have eq : a = 8*d*k := by rw [mul_assoc]; omega
  refine ⟨by omega, ⟨k,eq⟩, ?_⟩
  rw [eq, pow_mul (2:ℕ) (8*d) k]
  simpa only [one_pow] using ok.nat_add_dvd_pow_add_pow (2^(8*d)) 1

theorem System.sides (s : System P a e) (ha : a%16 = 8) (hd : d ∣ a/8) :
    Side P (fibre P d) ∧ Side P (P \ fibre P d) ∧ (2^(8*d)+1).factorization 257 = 1 := by
  have hz : Nat.Prime 257 := by norm_num
  have pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(s.pr p hp).1,(s.pr p hp).2.1⟩
  obtain ⟨_,root,own,noshift,_⟩ := facts pr (prime_dvd_prime_pow (e:=e) hz) s.bal
  obtain ⟨rd,da,dv⟩ := seed ha hd
  have not257 := exclude_seed_multiple (P:=P) ha
    (fun p hp h2 h257 => root p hp h2 (by simpa only [mem_singleton] using h257))
    (own 3 Nat.prime_three (by decide) (by decide))
  have h : Side P (fibre P d) := by
    refine ⟨filter_subset ..,?_⟩
    intro x hx y hy xy
    have prx := s.pr x hx
    have ne : x ∉ ({257}:Finset ℕ) := by simpa using prx.2.2
    constructor
    · intro m
      rcases source m with f|⟨p,mp,dp⟩
      · exact (noshift x prx.1 prx.2.1 ne (f.trans dv) y hy xy).elim
      have eq := own x prx.1 prx.2.1 ne p (mem_filter.mp mp).1 y hy dp xy
      rwa [← eq]
    · exact fun m => into_fibre hx (.inr ⟨y,m,xy⟩)
  refine ⟨h, ⟨sdiff_subset, ?_⟩,seed_valuation rd (fun e => not257 (e.trans da))⟩
  intro x hx y hy dxy
  simp only [mem_sdiff,hx,hy,true_and,h.2 x hx y hy dxy]

end ClipPhysical

/- Exact shape of every residual row and of every canonical subforest. -/
namespace ClipPhysical
open Finset Classical

variable {P U R : Finset ℕ} {a e d y : ℕ}

def rowWeight (p : ℕ) (T : Finset ℕ) := ∑ q ∈ T, (q+1).factorization p
noncomputable def charge (P : Finset ℕ) (d : ℕ) := 1 + rowWeight 257 (fibre P d)
def inputs (P : Finset ℕ) (y : ℕ) := P.filter fun q => q ∣ y+1
def heads (U : Finset ℕ) := U.filter fun q => ¬∃ p ∈ U, q ∣ p+1

lemma dyadic257 {Q : ℕ} (qpos : 0<Q) (hd : Q ∣ 2^(a+1)*257^e) :
    Q = 2^(Q.factorization 2)*257^(Q.factorization 257) ∧ Q.factorization 257 ≤ e := by
  have hz : Nat.Prime 257 := by norm_num
  have bound (p : ℕ) := (Nat.factorization_le_iff_dvd qpos.ne' (by positivity)).mpr hd p
  have f (u v p : ℕ) : (2^u*257^v).factorization p =
      (if 2=p then u else 0) + (if 257=p then v else 0) := by
    rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.prime_two.factorization_pow,hz.factorization_pow,Finsupp.single_apply,Finsupp.single_apply]
  constructor
  · refine Nat.eq_of_factorization_eq qpos.ne' (by positivity) ?_
    intro p
    specialize bound p
    rw [f] at bound ⊢
    by_cases a₂ : 2=p
    · subst p; simp
    by_cases a₇ : 257=p
    · subst p; simp
    simp [a₂,a₇] at bound ⊢
    exact bound
  · have h := bound 257
    rw [f, if_neg (show ¬(2:ℕ)=257 by decide), if_pos rfl, zero_add] at h
    exact h

/-- Any part of the exact balance has only the two permitted factors
    after dividing out its ordinary simple prime factors. -/
theorem System.piece (s : System P a e)
    (hp : 0<y) (part : y ∣ (2^a+1)*(1+257^e)*∏ q ∈ P, (q+1))
    (sub : U ⊆ P) (cut : ∀ q ∈ P, q ∣ y ↔ q ∈ U) :
    y = 2^(y.factorization 2)*257^(y.factorization 257)*(∏ q ∈ U,q) ∧
      y.factorization 257 ≤ e := by
  have subset : U ⊆ y.primeFactors := fun q h =>
    Nat.mem_primeFactors.mpr ⟨(s.pr q (sub h)).1,(cut q (sub h)).mpr h,hp.ne'⟩
  have div : (∏ q ∈ U,q) ∣ y :=
    (prod_dvd_prod_of_subset _ _ (fun q => q) subset).trans y.prod_primeFactors_dvd
  obtain ⟨Q,eq⟩ := div
  have dp : 0 < ∏ q ∈ U,q := prod_pos fun q h => (s.pr q (sub h)).1.pos
  have qp : 0 < Q := by
    by_contra! z
    rw [show Q=0 by omega,mul_zero] at eq
    omega
  have pay : Q ∣ 2^(a+1)*257^e*(∏ q ∈ P \ U,q) := by
    apply Nat.dvd_of_mul_dvd_mul_left dp
    rw [← eq,mul_left_comm, mul_comm (∏ q ∈ U,q),prod_sdiff sub, ← s.bal]
    exact part
  have cop : Nat.Coprime Q (∏ q ∈ P \ U,q) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨h,out⟩ := mem_sdiff.mp hq
    apply ((s.pr q h).1.coprime_iff_not_dvd.mpr _).symm
    intro hd
    apply out ((cut q h).mp _)
    rw [eq]
    exact dvd_mul_of_dvd_right hd _
  obtain ⟨rep,bound⟩ := dyadic257 qp (cop.dvd_of_dvd_mul_right pay)
  have same (p : ℕ) (pr : Nat.Prime p) (pp : p=2 ∨ p=257) :
      y.factorization p = Q.factorization p := by
    have nd : ¬ p ∣ (∏ q ∈ U,q) := by
      intro h
      obtain ⟨q,m,div⟩ := (pr.prime.dvd_finsetProd_iff (fun q => q)).mp h
      obtain ⟨pq,b,c⟩ := s.pr q (sub m)
      have hqp := ((Nat.prime_dvd_prime_iff_eq pr pq).mp div).symm
      rcases pp with rfl | rfl
      · exact b hqp
      · exact c hqp
    rw [eq,Nat.factorization_mul dp.ne' qp.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd nd,zero_add]
  rw [same 2 Nat.prime_two (.inl rfl),same 257 (by norm_num) (.inr rfl)]
  exact ⟨by rw [←rep,eq,mul_comm],bound⟩

theorem System.row (s : System P a e) (hy : y ∈ P) :
    y+1 = 2^((y+1).factorization 2)*257^((y+1).factorization 257)*
       (∏ q ∈ inputs P y,q) ∧ 1 ≤ (y+1).factorization 2 := by
  have part := dvd_mul_of_dvd_right (dvd_prod_of_mem (fun q => q+1) hy) ((2^a+1)*(1+257^e))
  have cut (q : ℕ) (h : q ∈ P) : q ∣ y+1 ↔ q ∈ inputs P y := by simp [inputs,h]
  refine ⟨(s.piece (Nat.succ_pos y) part (filter_subset ..) cut).1,
    (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero y)).mp ?_⟩
  obtain ⟨w,hw⟩ := (s.pr y hy).1.odd_of_ne_two (s.pr y hy).2.1
  omega

theorem System.closed (s : System P a e) (ha : a%16=8) (hd : d ∣ a/8) :
    (2^(8*d)+1)*(∏ q ∈ fibre P d,(q+1)) =
      2^(rowWeight 2 (fibre P d))*257^(charge P d)*(∏ q ∈ fibre P d,q) ∧ charge P d ≤ e := by
  have sub : fibre P d ⊆ P := filter_subset _ _
  have part := mul_dvd_mul (dvd_mul_of_dvd_left (seed ha hd).2.2 (1+257^e))
    (prod_dvd_prod_of_subset _ _ (fun q => q+1) sub)
  have cut : ∀ q ∈ P, q ∣ (2^(8*d)+1)*(∏ p ∈ fibre P d,(p+1)) ↔ q ∈ fibre P d := by
    intro q h
    rw [(s.pr q h).1.dvd_mul,(s.pr q h).1.prime.dvd_finsetProd_iff]
    exact ⟨into_fibre h,source⟩
  have np : (∏ p ∈ fibre P d,(p+1)) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have nd : ¬2 ∣ 2^(8*d)+1 := by
    have h : 2 ∣ 2^(8*d) := dvd_pow_self _ (by have := (seed ha hd).1; omega)
    omega
  have pay := s.piece (Nat.mul_pos (Nat.succ_pos _) (Nat.pos_of_ne_zero np)) part sub cut
  rw [Nat.factorization_mul (by positivity) np,Finsupp.add_apply,Finsupp.add_apply,
    (s.sides ha hd).2.2,Nat.factorization_eq_zero_of_not_dvd nd,zero_add,
    Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),
    Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p)] at pay
  exact pay

end ClipPhysical

namespace ClipPhysical
open Finset Classical Clip257
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prime_dvd_prime_pow)

variable {P : Finset ℕ} {a e d : ℕ}

def roots (P : Finset ℕ) (d : ℕ) := P.filter fun x => x ∣ 2^(8*d)+1

theorem rooted (s : System P a e) (ha : a%16=8) (hd : d ∣ a/8) :
    2^(8*d)+1 = 257 * ∏ x ∈ roots P d,x := by
  have part := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (seed ha hd).2.2 (1+257^e)) (∏ x ∈ P,(x+1))
  have cut : ∀ x ∈ P, x ∣ 2^(8*d)+1 ↔ x ∈ roots P d := by
    intro x hx; simp [roots,hx]
  have rep := (s.piece (Nat.succ_pos _) part (show roots P d ⊆ P from filter_subset ..) cut).1
  have nd : ¬ 2 ∣ 2^(8*d)+1 := by
    have h : 2 ∣ 2^(8*d) := dvd_pow_self _ (by have := (seed ha hd).1; omega)
    omega
  rw [(s.sides ha hd).2.2,Nat.factorization_eq_zero_of_not_dvd nd,pow_zero,pow_one,one_mul] at rep
  exact rep

theorem physical_rule (s : System P a e) (ha : a%16=8) (hd : d ∣ a/8) :
    Rule (8*d) (fibre P d) (roots P d) (inputs P) := by
  let S := fibre P d
  let R := roots P d
  let I := inputs P
  have sub : S ⊆ P := filter_subset ..
  have rs : R ⊆ S := fun x h =>
    into_fibre (mem_filter.mp h).1 (.inl (mem_filter.mp h).2)
  have big (y : ℕ) (hy : y ∈ S) : 2 < y :=
    lt_of_le_of_ne (s.pr _ (sub hy)).1.two_le (s.pr _ (sub hy)).2.1.symm
  have inside (y : ℕ) (hy : y ∈ S) : I y ⊆ S := by
    intro x hx
    exact into_fibre (mem_filter.mp hx).1 (.inr ⟨y,hy,(mem_filter.mp hx).2⟩)
  have below : ∀ y ∈ S, ∀ x ∈ I y, x < y := by
    intro y hy x hx
    have xs := inside y hy hx
    obtain ⟨r,hr⟩ := (s.pr x (sub xs)).1.odd_of_ne_two (s.pr x (sub xs)).2.1
    obtain ⟨t,ht⟩ := (s.pr y (sub hy)).1.odd_of_ne_two (s.pr y (sub hy)).2.1
    have dv : x ∣ y+1 := (mem_filter.mp hx).2
    have le := Nat.le_of_dvd (Nat.succ_pos y) dv
    have ne : x ≠ y := by
      rintro rfl
      have := Nat.le_of_dvd (show 0<1 by decide) ((Nat.dvd_add_right (dvd_refl x)).mp dv)
      have := big _ xs
      omega
    omega
  have f : Rows S I := ⟨big,inside,below,fun y hy => (s.row (sub hy)).1⟩
  have pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p m => ⟨(s.pr p m).1,(s.pr p m).2.1⟩
  obtain ⟨_,_,unique,no,_⟩ :=
    facts pr (prime_dvd_prime_pow (e:=e) (show Nat.Prime 257 by norm_num)) s.bal
  refine rows_rule f (fun y hy => (s.row (sub hy)).2) rs ?_ ?_ ?_ (rooted s ha hd)
  · intro x hx
    rcases source hx with h|⟨y,hy,dv⟩
    · exact .inl (mem_filter.mpr ⟨sub hx,h⟩)
    · exact .inr ⟨y,hy,mem_filter.mpr ⟨sub hx,dv⟩⟩
  · intro x hx y hy hm
    obtain ⟨xp,xd⟩ := mem_filter.mp hx
    obtain ⟨px,x2,xz⟩ := s.pr x xp
    exact no x px x2 (by simpa using xz) (xd.trans (seed ha hd).2.2) y (sub hy)
      (mem_filter.mp hm).2
  · intro x y z hy hz h1 h2
    obtain ⟨xp,xd⟩ := mem_filter.mp h1
    obtain ⟨px,x2,xz⟩ := s.pr x xp
    exact unique x px x2 (by simpa using xz) y (sub hy) z (sub hz) xd (mem_filter.mp h2).2

end ClipPhysical
open ClipPhysical Clip257 Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1_H2_R1.H1 := by
  classical
  intro n hn hs ha d hd
  let P := ordinary n
  let S := fibre P d
  let B := irregular S (inputs P)
  have h := physical hn hs
  change (∑ y ∈ B,b y)+1 ≤ n.factorization 257 ∧ Rule (8*d) S (roots P d) (inputs P)
  refine ⟨?_,physical_rule h ha hd⟩
  have bs : B ⊆ S := filter_subset ..
  have le : ∑ y ∈ B,b y ≤ ∑ y ∈ S,b y :=
    sum_le_sum_of_subset_of_nonneg bs (by intros; exact Nat.zero_le _)
  have budget := (h.closed ha hd).2
  change 1 + (∑ y ∈ S,b y) ≤ n.factorization 257 at budget
  omega
