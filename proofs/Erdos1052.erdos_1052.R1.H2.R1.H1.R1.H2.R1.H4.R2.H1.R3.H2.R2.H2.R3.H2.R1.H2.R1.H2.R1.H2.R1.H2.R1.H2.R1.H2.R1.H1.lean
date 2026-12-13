import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
The dyadic cut argument, the forest identities and the summation
of charges follow our earlier periodic path proofs. Here a segment
is handled by a single cut at its full height. The lower precisions
share one rational approximation. The higher ones use the actual
integer affine recurrence along the path.
-/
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

namespace Pattern257
open Finset

def low (N a : ℕ) := if a < N then a else 0
def fee (N : ℕ) (s : List ℕ) := (s.map (low N)).sum

@[simp] theorem fee_append (N : ℕ) (s t : List ℕ) : fee N (s++t) = fee N s + fee N t := by
  simp [fee]

@[simp] theorem fee_cons (N a : ℕ) (s : List ℕ) :
    fee N (a :: s) = low N a + fee N s := by simp [fee]

/-- The numerator and denominator give a congruence after clearing.
    No condition on the parity of the denominator is necessary. -/
def Budget (x : ℤ) (C : ℕ) (s : List ℕ) : Prop :=
  ∀ N : ℕ, ∃ a b : ℤ, a ≡ x*b [ZMOD (2:ℤ)^N] ∧ ¬(257:ℤ) ∣ b ∧
    a.natAbs ≤ 2^(C+fee N s) ∧ b.natAbs ≤ 2^(C+fee N s)

variable {x y : ℤ} {C D m : ℕ} {s t : List ℕ}

theorem const (h : x.natAbs ≤ 2^C) : Budget x C [] := by
  intro N
  exact ⟨x,1,by simp,by decide,by simpa [fee] using h,by simp; exact one_le_pow₀ (by decide)⟩

theorem safe {b d : ℤ} (hb : ¬(257:ℤ) ∣ b) (hd : ¬(257:ℤ) ∣ d) :
    ¬ (257:ℤ) ∣ b*d := by
  intro e
  have pr : Prime (257:ℤ) := by norm_num
  exact (pr.dvd_or_dvd e).elim hb hd

theorem Budget.mul (f : Budget x C s) (g : Budget y D t) :
    Budget (x*y) (C+D) (s++t) := by
  intro N
  obtain ⟨a,b,ab,hb,ha,hb'⟩ := f N
  obtain ⟨c,d,cd,hd,hc,hd'⟩ := g N
  refine ⟨a*c,b*d,?_,safe hb hd,?_,?_⟩
  · convert ab.mul cd using 1
    ring
  · rw [Int.natAbs_mul,fee_append,add_add_add_comm,pow_add]
    exact Nat.mul_le_mul ha hc
  · rw [Int.natAbs_mul,fee_append,add_add_add_comm,pow_add]
    exact Nat.mul_le_mul hb' hd'

end Pattern257

namespace Pattern257
open Finset

theorem count (C D : ℕ) (s : List ℕ)
    (step : ∀ N ≤ D, N ≤ C + fee N s) :
    D ≤ C * 2^s.length := by
  let f := fun i : Fin s.length => min D (s.get i)
  have cut : ∀ N ≤ D, N ≤ C + ∑ i : Fin s.length with f i < N, f i := by
    intro N hn
    rw [sum_filter]
    have eq : ∀ i, (if f i < N then f i else 0) = low N (s.get i) := by
      intro i; unfold f low; split_ifs <;> omega
    simp_rw [eq]
    have cost : (∑ i : Fin s.length, low N (s.get i)) = fee N s := by
      rw [← List.sum_ofFn]
      change (List.ofFn (low N ∘ s.get)).sum = (s.map (low N)).sum
      rw [← List.map_ofFn, List.ofFn_get]
    rw [cost]
    exact step N hn
  have pay := Clip257.packed univ f C (fun i _ => cut _ (min_le_left ..))
  have last := le_trans (cut D le_rfl) (Nat.add_le_add_left
      (sum_le_sum_of_subset_of_nonneg (f:=f) (filter_subset _ _) (by intros;omega)) C)
  simpa using last.trans pay

theorem force {D C : ℕ} {s : List ℕ} {x : ℤ} (f : Budget x C s)
    (base : (2:ℤ)^D + 1 = 257*x) :
    (∀ N ≤ D, N ≤ 9 + C + fee N s) ∧ D ≤ (9+C)*2^s.length := by
  suffices h : ∀ N ≤ D, N ≤ 9 + C + fee N s from ⟨h,count (9+C) D s h⟩
  intro N hn
  obtain ⟨a,b,e,d,ha,hb⟩ := f N
  have ne : (257:ℤ)*a-b ≠ 0 := fun h => d ⟨a,(sub_eq_zero.mp h).symm⟩
  have dv : (2:ℤ)^N ∣ 257*a-b := by
    have hx : 257*x ≡ 1 [ZMOD (2:ℤ)^N] := by
      rw [←base,Int.modEq_iff_dvd]
      rw [show (1:ℤ) - (2^D + 1) = -(2^D) by ring]
      exact dvd_neg.mpr (pow_dvd_pow (2:ℤ) hn)
    have he : 257*a ≡ b [ZMOD (2:ℤ)^N] := by
      calc
        _ ≡ 257*(x*b) [ZMOD (2:ℤ)^N] := e.mul_left 257
        _ = (257*x)*b := (mul_assoc ..).symm
        _ ≡ 1*b [ZMOD (2:ℤ)^N] := hx.mul_right b
        _ = _ := one_mul _
    exact Int.modEq_iff_dvd.mp he.symm
  have lo : (2:ℕ)^N ≤ (257*a-b).natAbs := by
    have : (2:ℕ)^N ∣ (257*a-b).natAbs := by
      obtain ⟨k,hk⟩ := dv
      refine ⟨k.natAbs,?_⟩
      rw [hk,Int.natAbs_mul,Int.natAbs_pow]
      rfl
    exact Nat.le_of_dvd (by omega) this
  have up := Int.natAbs_sub_le (257*a) b
  rw [Int.natAbs_mul] at up
  apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
  rw [add_assoc,pow_add]
  norm_num at up ⊢
  omega

end Pattern257

namespace Pattern257

theorem one : Budget 1 0 [] := const (by decide)
end Pattern257

/- One exponent scale per whole segment. Heights are additive, not part of the exponent. -/
namespace Fused257
open Pattern257

def Core (x : ℤ) (m h : ℕ) := ∃ s : List ℕ, s.length≤ m ∧ Budget x h s

def Small (x : ℤ) (u h : ℕ) := ∃ a d : ℤ, ¬(257:ℤ)∣ d ∧ a.natAbs≤2^h ∧
  d.natAbs≤2^h ∧ a ≡ x*d [ZMOD (2:ℤ)^u]

def Carry (y : ℤ) (u m h : ℕ) :=
  ∃ x e : ℤ, Core x m h ∧ 0≤ e ∧ e<2^u ∧ y=2^u*x-e

variable {x y : ℤ} {u m n h k v : ℕ}

theorem Core.mul (f : Core x m h) (g : Core y n k) : Core (x*y) (m+n) (h+k) := by
  obtain ⟨s,hs,u⟩ := f
  obtain ⟨t,ht,v⟩ := g
  exact ⟨s++t,by rw [List.length_append];omega,u.mul v⟩

theorem Core.base (f : Core x m h) (b : ℕ) (p : 0< v) :
    Carry (2^v*(257^b*x)-1) v m (h+9*b) := by
  obtain ⟨s,hs,z⟩ := f
  have mark : Budget ((257:ℤ)^b) (9*b) [] := by
    apply const
    rw [Int.natAbs_pow,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  refine ⟨257^b*x,1,?_,by decide,?_,rfl⟩
  · rw [add_comm h]
    exact ⟨s,hs,mark.mul z⟩
  · exact_mod_cast Nat.one_lt_two_pow p.ne'

theorem Carry.extend (f : Carry x u m h) (p : 0< v) :
    Carry (2^v*x-1) (v+u) m h := by
  obtain ⟨z,e,g,n,lt,rfl⟩ := f
  refine ⟨z,2^v*e+1,g,by positivity,?_,by rw [pow_add];ring⟩
  rw [pow_add]
  have bound := mul_le_mul_of_nonneg_left (show e+1≤(2:ℤ)^u by omega)
    (by positivity : 0≤(2:ℤ)^v)
  have two : 1<(2:ℤ)^v := by exact_mod_cast Nat.one_lt_two_pow p.ne'
  rw [mul_add,mul_one] at bound
  omega

theorem Carry.close (f : Carry y u m h) (g : Small y u k) :
    Core y (m+1) (h+(k+1)) := by
  obtain ⟨x,e,⟨s,hs,bud⟩,lo,hi,eq⟩ := f
  refine ⟨u::s,by simp [hs],?_⟩
  intro N
  rw [fee_cons]
  by_cases low : N≤ u
  · obtain ⟨a,d,hd,ha,hb,c⟩ := g
    exact ⟨a,d,c.of_dvd (pow_dvd_pow _ low),hd,
      ha.trans (Nat.pow_le_pow_right (by decide) (by omega)),
      hb.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  obtain ⟨a,d,c,hd,ha,hb⟩ := bud N
  rw [Pattern257.low,if_pos (by omega)]
  refine ⟨2^u*a-e*d,d,?_,hd,?_,hb.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  · rw [eq,sub_mul,mul_assoc]
    exact (c.mul_left _).sub (Int.ModEq.refl _)
  · have ub : e.natAbs ≤ ((2:ℤ)^u).natAbs := by omega
    rw [Int.natAbs_pow] at ub
    change e.natAbs ≤ (2:ℕ)^u at ub
    apply (Int.natAbs_sub_le _ _).trans
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow]
    have le := Nat.add_le_add (Nat.mul_le_mul (le_refl ((2:ℕ)^u)) ha) (Nat.mul_le_mul ub hb)
    rw [←mul_two,←pow_add,←pow_succ] at le
    exact le.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem Core.bound {D : ℕ} (f : Core x m h) (eq : (2:ℤ)^D+1=257*x) :
    D≤(9+h)*2^m := by
  obtain ⟨s,hs,b⟩ := f
  exact (force b eq).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs))

end Fused257

namespace Fused257
open Pattern257 Finset Classical

def v (y : ℕ) := (y+1).factorization 2
def b (y : ℕ) := (y+1).factorization 257

variable {I : ℕ → Finset ℕ} {S R : Finset ℕ}

def ledger (I : ℕ → Finset ℕ) (f : ℕ → ℕ) (y : ℕ) : ℕ :=
  (∑ x ∈ (I y).attach, if _h : x.val < y then ledger I f x.val else 0) + f y
termination_by y

theorem ledger_eq (f : ℕ → ℕ) {y : ℕ} (lt : ∀ x ∈ I y, x < y) :
    ledger I f y = (∑ x ∈ I y, ledger I f x) + f y := by
  rw [ledger]
  congr 1
  conv_rhs => rw [←sum_attach]
  exact sum_congr rfl fun x _ => dif_pos (lt x.val x.property)

theorem product (T : Finset ℕ) (m k : ℕ → ℕ) (h : ∀ x ∈ T, Core x (m x) (k x)) :
    Core (∏ x ∈ T,(x:ℤ)) (∑ x ∈ T,m x) (∑ x ∈ T,k x) := by
  induction T using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty]; exact ⟨[],by simp,Pattern257.one⟩
  | insert x t hx ih =>
    rw [prod_insert hx,sum_insert hx,sum_insert hx]
    exact (h x (mem_insert_self ..)).mul (ih fun y hy => h y (mem_insert_of_mem hy))

theorem total (rs : R ⊆ S) (inside : ∀ y ∈ S, I y ⊆ S)
    (below : ∀ y ∈ S, ∀ x ∈ I y, x < y)
    (cover : ∀ x ∈ S, x ∈ R ∨ ∃ y ∈ S, x ∈ I y)
    (apart : ∀ x ∈ R, ∀ y ∈ S, x ∉ I y)
    (own : ∀ x y z : ℕ, y ∈ S → z ∈ S → x ∈ I y → x ∈ I z → y=z)
    (f : ℕ → ℕ) : (∑ x ∈ R, ledger I f x) = ∑ y ∈ S,f y := by
  have sep : (↑S : Set ℕ).PairwiseDisjoint I := by
    intro y hy z hz ne
    exact disjoint_left.mpr fun x hxy hxz => ne (own x y z hy hz hxy hxz)
  have dis : Disjoint R (S.biUnion I) := by
    apply disjoint_left.mpr
    intro x hr hm
    obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp hm
    exact apart x hr y hy hxy
  have full : R ∪ S.biUnion I = S := by
    ext x
    rw [mem_union,mem_biUnion]
    exact ⟨fun h => h.elim (fun r => rs r) (fun ⟨y,hy,m⟩ => inside y hy m),cover x⟩
  have h : (∑ y ∈ S,ledger I f y) =
      ∑ y ∈ S,((∑ x ∈ I y,ledger I f x)+f y) :=
    sum_congr rfl (fun y hy => ledger_eq f (below y hy))
  rw [sum_add_distrib] at h
  conv_lhs at h => rw [←full,sum_union dis,sum_biUnion sep]
  omega

def keep (S : Finset ℕ) (I : ℕ → Finset ℕ) (U : ℕ → ℕ) :=
  S.filter fun x => ¬∃ y∈ S, x∈ I y ∧ v y< U y

def Valid (y : ℕ) (I : ℕ → Finset ℕ) (U : ℕ → ℕ) :=
  U y=v y ∨ b y=0 ∧ (I y).card=1 ∧ v y< U y ∧ ∀ x∈ I y, U y=v y+U x

def cost (C : Finset ℕ) (y : ℕ) := if y∈ C then 1 else 0
def addH (C : Finset ℕ) (H : ℕ → ℕ) (y : ℕ) := 9*b y+(if y∈ C then H y+1 else 0)

def account (I : ℕ → Finset ℕ) (U H : ℕ → ℕ) (C : Finset ℕ) (y : ℕ) :=
  let m := ledger I (cost C) y
  let k := ledger I (addH C H) y
  (y∈ C → Core y m k) ∧ (y∉C → Carry y (U y) m k)

variable {U H : ℕ → ℕ}

theorem extend {y : ℕ} (hy : y∈ S)
    (inside : I y ⊆ S) (lt : ∀ x∈ I y, x< y)
    (own : ∀ x y z : ℕ, y∈ S → z∈ S → x∈ I y → x∈ I z → y=z)
    (eq : y+1 = 2^(v y)*257^(b y)*(∏ x∈ I y,x)) (py : 0 < v y)
    (ok : Valid y I U) (bound : y∈ keep S I U → Small y (U y) (H y))
    (f : ∀ x∈ I y, account I U H (keep S I U) x) :
    account I U H (keep S I U) y := by
  let C := keep S I U
  let m := ledger I (cost C)
  let k := ledger I (addH C H)
  have equation : (y:ℤ) = (2:ℤ)^(v y)*(257^(b y)*(∏ x ∈ I y,(x:ℤ)))-1 := by
    apply eq_sub_of_add_eq
    rw [←mul_assoc]
    have cast := congrArg (Nat.castRingHom ℤ) eq
    rw [map_add,map_one,map_mul,map_mul,map_pow,map_pow,map_prod] at cast
    exact cast
  have mid : Carry y (U y) (∑ x∈ I y,m x) ((∑ x∈ I y,k x)+9*b y) := by
    rcases ok with stop | ⟨unary,one,edge,spanEq⟩
    · have child (x) (hx : x∈ I y) : x∈ C := by
        refine mem_filter.mpr ⟨inside hx,?_⟩
        rintro ⟨z,hz,xz,q⟩
        have zy := own x z y hz hy xz hx
        rw [zy,stop] at q
        exact (lt_irrefl _ q)
      have c := product (I y) m k (fun x hx => (f x hx).1 (child x hx))
      rw [equation,stop]
      exact c.base _ py
    · obtain ⟨x,hx⟩ := card_eq_one.mp one
      have mx : x∈ I y := by simp [hx]
      have child : x∉C := fun h => (mem_filter.mp h).2 ⟨y,hy,mx,edge⟩
      have c : Carry x (U x) (m x) (k x) := (f x mx).2 child
      have step : (y:ℤ) = 2^(v y)*x-1 := by simpa [unary,hx] using equation
      rw [step,spanEq x mx,hx,unary,sum_singleton,sum_singleton,mul_zero,add_zero]
      exact c.extend py
  unfold account
  rw [ledger_eq (cost _) lt,ledger_eq (addH _ _) lt]
  constructor
  · intro a
    rw [cost,addH,if_pos a,if_pos a,←add_assoc]
    exact mid.close (bound a)
  · intro a
    rw [cost,addH,if_neg a,if_neg a,add_zero,add_zero]
    exact mid

theorem restriction {D e : ℕ} (U H : ℕ → ℕ)
    (rs : R ⊆ S) (inside : ∀ y ∈ S, I y ⊆ S)
    (below : ∀ y ∈ S, ∀ x ∈ I y, x < y)
    (cover : ∀ x ∈ S, x ∈ R ∨ ∃ y ∈ S, x ∈ I y)
    (apart : ∀ x ∈ R, ∀ y ∈ S, x ∉ I y)
    (own : ∀ x y z : ℕ, y ∈ S → z ∈ S → x ∈ I y → x ∈ I z → y=z)
    (pos : ∀ y ∈ S, 0 < v y)
    (row : ∀ y ∈ S, y+1 = 2^(v y)*257^(b y)*(∏ x ∈ I y,x))
    (base : 2^D+1 = 257*(∏ x ∈ R,x))
    (limit : 1 + (∑ y ∈ S,b y) ≤ e)
    (valid : ∀ y∈ S, Valid y I U)
    (bound : ∀ y∈ keep S I U, Small y (U y) (H y)) :
    let C := keep S I U
    D≤(C.card+9*e+∑ y∈ C,H y)*2^C.card := by
  let C := keep S I U
  have each (y : ℕ) (hy : y∈ S) : account I U H C y := by
    induction y using Nat.strong_induction_on with
    | h y ih =>
      exact extend hy (inside y hy) (below y hy) own (row y hy) (pos y hy) (valid y hy) (bound y)
        (fun x hx => ih x (below y hy x hx) (inside y hy hx))
  have root (x : ℕ) (hx : x∈ R) : x∈ C := by
    refine mem_filter.mpr ⟨rs hx,?_⟩
    rintro ⟨y,hy,m,_⟩
    exact apart x hx y hy m
  have sz := product R (ledger I (cost C)) (ledger I (addH C H))
    (fun x hx => (each x (rs hx)).1 (root x hx))
  rw [total rs inside below cover apart own,total rs inside below cover apart own] at sz
  have eq : (2:ℤ)^D+1 = 257*(∏ x ∈ R,(x:ℤ)) := by
    simpa using congrArg (Nat.castRingHom ℤ) base
  have cut : S.filter (·∈ C) = C := by
    have sub : C ⊆ S := filter_subset .. 
    ext x
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  have cnt : (∑ y∈ S,cost C y) = C.card := by
    unfold cost
    rw [←sum_filter,cut]
    simp
  have add : (∑ y∈ S,addH C H y) = 9*(∑ y∈ S,b y)+((∑ y∈ C,H y)+C.card) := by
    unfold addH
    rw [sum_add_distrib,←mul_sum,←sum_filter,cut,sum_add_distrib]
    simp
  rw [cnt,add] at sz
  exact (sz.bound eq).trans (Nat.mul_le_mul_right _ (show
    9+(9*(∑ y∈ S,b y)+((∑ y∈ C,H y)+C.card))≤ C.card+9*e+∑ y∈ C,H y by omega))

end Fused257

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
open Finset Classical Fused257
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

theorem physical_rule (s : System P a e) (ha : a%16=8) (hd : d ∣ a/8) (U H : ℕ → ℕ)
    (valid : ∀ y∈fibre P d, Valid y (inputs P) U)
    (bound : ∀ y∈keep (fibre P d) (inputs P) U, Small y (U y) (H y)) :
    let C := keep (fibre P d) (inputs P) U
    8*d≤(C.card + 9*e + ∑ y∈C,H y)*2^C.card := by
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
  have pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p m => ⟨(s.pr p m).1,(s.pr p m).2.1⟩
  obtain ⟨_,_,unique,no,_⟩ :=
    facts pr (prime_dvd_prime_pow (e:=e) (show Nat.Prime 257 by norm_num)) s.bal
  refine restriction U H rs inside below ?_ ?_ ?_ (fun y hy => (s.row (sub hy)).2)
    (fun y hy => (s.row (sub hy)).1) (rooted s ha hd) (s.closed ha hd).2 valid bound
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
open ClipPhysical Fused257 Finset

set_option maxRecDepth 3000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n hn hs ha d hd P S I v b e U H ok C bound
  exact physical_rule (physical hn hs) ha hd U H ok bound
