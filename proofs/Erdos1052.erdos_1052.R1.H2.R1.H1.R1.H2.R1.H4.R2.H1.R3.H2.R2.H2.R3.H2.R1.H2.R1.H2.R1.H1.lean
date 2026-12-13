import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/- Repeated words on every ordinary descendant forest at 257. -/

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

theorem Budget.sub (f : Budget x C s) (g : Budget y D t) :
    Budget (x-y) (C+D+1) (s++t) := by
  intro N
  obtain ⟨a,b,ab,hb,ha,hb'⟩ := f N
  obtain ⟨c,d,cd,hd,hc,hd'⟩ := g N
  have eq : 2^(C+D+1+fee N (s++t)) =
      2^(C+fee N s)*2^(D+fee N t)*(2:ℕ) := by
    rw [←pow_add,←pow_succ,fee_append];congr 1;omega
  refine ⟨a*d-c*b,b*d,?_,safe hb hd,?_,?_⟩
  · convert (ab.mul_right d).sub (cd.mul_right b) using 1
    ring
  · apply (Int.natAbs_sub_le _ _).trans
    rw [Int.natAbs_mul,Int.natAbs_mul,mul_comm c.natAbs,eq,mul_two]
    exact Nat.add_le_add (Nat.mul_le_mul ha hd') (Nat.mul_le_mul hb' hc)
  · rw [Int.natAbs_mul,eq]
    exact (Nat.mul_le_mul hb' hd').trans (Nat.le_mul_of_pos_right _ (by decide))

theorem Budget.neg (f : Budget x C s) : Budget (-x) C s := by
  intro N
  obtain ⟨a,b,ab,hb,ha,hb'⟩ := f N
  exact ⟨-a,b,by simpa using ab.neg,hb,by simpa using ha,hb'⟩

theorem Budget.add (f : Budget x C s) (g : Budget y D t) :
    Budget (x+y) (C+D+1) (s++t) := by simpa using f.sub g.neg

theorem shift (m : ℕ) : Budget ((2:ℤ)^m) 0 [m] := by
  intro N
  by_cases h : m < N
  · exact ⟨2^m,1,by simp,by decide,by simp [fee, low, h,Int.natAbs_pow],by simp; exact one_le_pow₀ (by decide)⟩
  · refine ⟨0,1,?_,by decide,by simp,by simp; exact one_le_pow₀ (by decide)⟩
    rw [Int.modEq_iff_dvd,mul_one,sub_zero]
    exact pow_dvd_pow _ (le_of_not_gt h)

theorem Budget.scale (m : ℕ) (f : Budget x C s) : Budget ((2:ℤ)^m*x) C (m::s) := by
  simpa using (shift m).mul f

theorem Budget.divide (f : Budget x C s) (e : ((2:ℤ)^m-1)*y=x)
    (ok : ¬(257:ℤ) ∣ 2^m-1) : Budget y C (m::s) := by
  intro N
  obtain ⟨a,b,ab,hb,ha,hb'⟩ := f N
  have ea : a ≡ y*(((2:ℤ)^m-1)*b) [ZMOD (2:ℤ)^N] := by
    rw [← mul_assoc,mul_comm y,e]
    exact ab
  rw [fee_cons,add_left_comm C]
  have le : a.natAbs ≤ 2^(low N m+(C+fee N s)) :=
    ha.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
  by_cases h : m < N
  · refine ⟨a,(2^m-1)*b,ea,safe ok hb,le,?_⟩
    rw [Int.natAbs_mul,pow_add,low,if_pos h]
    apply Nat.mul_le_mul _ hb'
    have p : 1 ≤ (2:ℤ)^m := one_le_pow₀ (by decide)
    have h' : ((2:ℤ)^m-1).natAbs ≤ ((2:ℤ)^m).natAbs := by omega
    simpa [Int.natAbs_pow] using h'
  · refine ⟨a,-b,?_,fun q => hb (by simpa using q),le,by simpa [low,h] using hb'⟩
    apply ea.trans
    rw [Int.modEq_iff_dvd]
    rw [show y * -b - y * ((2^m-1)*b) = 2^m * (-y*b) by ring]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (2:ℤ) (le_of_not_gt h)) (-y*b)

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

theorem period_ok {W : ℕ} (h : ¬ 16 ∣ W) : ¬ (257:ℤ) ∣ 2^W-1 := by
  have e : (2:ℤ)^16 ≡ 1 [ZMOD 257] := by decide
  have l : (2:ℤ)^W ≡ 2^(W%16) [ZMOD 257] := by
    calc
      _ = (2:ℤ)^(W%16) * (2^16)^(W/16) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
      _ ≡ (2:ℤ)^(W%16)*1^(W/16) [ZMOD 257] := (e.pow _).mul_left _
      _ = _ := by simp
  intro d
  have eq : 1 ≡ (2:ℤ)^(W%16) [ZMOD 257] :=
    (Int.modEq_iff_dvd.mpr d).trans l
  have lo : 0 < W%16 := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero h)
  have hi : W%16 < 16 := Nat.mod_lt _ (by decide)
  generalize W%16 = t at eq lo hi
  interval_cases t <;> revert eq <;> decide

/-- The order starts with the outer step of the segment. -/
def run : List ℕ → ℤ → ℤ
  | [], x => x
  | j::js,x => 2^j * run js x - 1

def offset : List ℕ → ℤ
  | [] => 0
  | j::js => 2^j * offset js + 1

theorem formula (js : List ℕ) (x : ℤ) : run js x = 2^js.sum * x - offset js := by
  induction js with
  | nil => simp [run,offset]
  | cons a t ih => rw [run,ih,offset,List.sum_cons,pow_add]; ring

theorem periodic (js : List ℕ) (k : ℕ) (x : ℤ) :
    ((2:ℤ)^js.sum-1)*((run js)^[k] x) =
      2^(js.sum*k)*((2^js.sum-1)*x - offset js) + offset js := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',formula js, Nat.mul_succ, pow_add]
    linear_combination (2:ℤ)^js.sum * ih

theorem one : Budget 1 0 [] := const (by decide)

variable {C D : ℕ} {x y : ℤ} {s t : List ℕ}

theorem block (f : Budget x C s) (g : Budget y D t) (W k : ℕ)
    (ok : ¬(257:ℤ) ∣ 2^W-1) {z : ℤ}
    (eq : ((2:ℤ)^W-1)*z = 2^(W*k)*((2^W-1)*x-y)+y) :
    Budget z (1+C+D+1+D+1) (W::((W*k)::(((W::s)++t)++t))) := by
  have lambda : Budget ((2:ℤ)^W-1) 1 [W] := by simpa using (shift W).sub one
  have h := (((lambda.mul f).sub g).scale (W*k)).add g
  simpa using h.divide eq ok

def Size (x : ℤ) (m b : ℕ) : Prop :=
  ∃ s : List ℕ, s.length ≤ m ∧ Budget x (m+9*b) s

theorem Budget.enlarge (f : Budget x C s) (h : C ≤ D) : Budget x D s := by
  intro N
  obtain ⟨a,b,e,hb,ha,hb'⟩ := f N
  have le : (2:ℕ)^(C+fee N s) ≤ 2^(D+fee N s) :=
    Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right h _)
  exact ⟨a,b,e,hb,ha.trans le,hb'.trans le⟩

variable {m b n c : ℕ}

theorem empty : Size 1 0 0 := ⟨[],by simp,one⟩

theorem Size.mul (f : Size x m b) (g : Size y n c) : Size (x*y) (m+n) (b+c) := by
  obtain ⟨s,hs,u⟩ := f
  obtain ⟨t,ht,v⟩ := g
  exact ⟨s++t,by simp;omega,(u.mul v).enlarge (by omega)⟩

theorem Size.row (f : Size x m b) (v k : ℕ) :
    Size ((2:ℤ)^v*(257^k*x)-1) (m+1) (b+k) := by
  obtain ⟨s,hs,u⟩ := f
  have h : Budget ((257:ℤ)^k) (9*k) [] := by
    apply const
    rw [Int.natAbs_pow,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  exact ⟨_, by simpa using hs, (((h.mul u).scale v).sub one).enlarge (by omega)⟩

theorem Size.bound {D : ℕ} (f : Size x m b) (eq : (2:ℤ)^D+1 = 257*x) :
    D ≤ (9+m+9*b)*2^m := by
  obtain ⟨s,hs,u⟩ := f
  rw [add_assoc]
  exact (force u eq).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs))

end Pattern257

namespace Pattern257

def jump (v : ℕ) (x : ℤ) := 2^v*x-1

theorem run_append (u w : List ℕ) (x : ℤ) : run (u++w) x = run u (run w x) := by
  induction u with
  | nil => simp [run]
  | cons v u ih => rw [List.cons_append,run,run,ih]

theorem arm (u : List ℕ) (v : ℕ) :
    Budget (offset (u++[v])) u.length u := by
  induction u with
  | nil => simpa [offset] using one
  | cons a t ih => simpa [offset] using ((ih.scale a).add one)

variable {u : List ℕ} {v m b n : ℕ} {x : ℤ}

theorem Size.more (f : Size x m b) (h : m ≤ n) : Size x n b := by
  obtain ⟨s,hs,a⟩ := f
  exact ⟨s,hs.trans h,a.enlarge (by omega)⟩

theorem Size.initial (f : Size x m b) (js : List ℕ) :
    Size (run js x) (m+js.length) b := by
  induction js with
  | nil => simpa [run] using f
  | cons a t ih =>
    simpa [run,add_assoc] using ih.row a 0

theorem Size.cycle (f : Size x m b) (u : List ℕ) (v k : ℕ)
    (h : ¬ 16 ∣ v + u.sum) :
    Size ((run (u++[v]))^[k] x) (m+3+2*u.length) b := by
  obtain ⟨s,hs,g⟩ := f
  have nz : ¬ 16 ∣ (u++[v]).sum := by simpa [add_comm] using h
  have a := block g (arm u v) _ k (period_ok nz) (periodic (u++[v]) k x)
  exact ⟨_,by simp;omega,a.enlarge (by omega)⟩

/-- Keep the size bound for every possible stopping point of a repeated word. -/
def Loop (w : List ℕ) (x : ℤ) (m b : ℕ) :=
  ∀ (k : ℕ) (p s : List ℕ), w=p++s → Size (run s ((run w)^[k] x)) m b

theorem Size.start (f : Size x m b) (u : List ℕ) (v : ℕ)
    (h : ¬ 16 ∣ v + u.sum) :
    Loop (u++[v]) x (m+(3+3*u.length)) b := by
  intro k p s eq
  cases p with
  | nil =>
    rw [←List.nil_append s,←eq,←Function.iterate_succ_apply' (run (u++[v]))]
    exact (f.cycle u v (k+1) h).more (by omega)
  | cons a p =>
    have len := congrArg List.length eq
    simp at len
    exact ((f.cycle u v k h).initial s).more (by omega)

theorem rotate (v : ℕ) (u : List ℕ) (x : ℤ) (k : ℕ) :
    (run (v::u))^[k] (jump v x) = jump v ((run (u++[v]))^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (run (u++[v])),ih,run_append]
    rfl

theorem Loop.next (f : Loop (u++[v]) x m b) :
    Loop (v::u) (jump v x) m b := by
  intro k p s eq
  cases p with
  | nil =>
    rw [←List.nil_append s,←eq,←Function.iterate_succ_apply' (run (v::u)),rotate]
    exact f (k+1) u [v] rfl
  | cons a p =>
    rw [rotate]
    have h : u = p++s := (List.cons.inj eq).2
    have d := f k p (s++[v]) (by rw [←List.append_assoc,←h])
    rw [run_append s] at d
    exact d

theorem Loop.current (f : Loop u x m b) : Size x m b :=
  f 0 u [] (List.append_nil _).symm

end Pattern257

namespace Pattern257
open Finset Classical

def v (y : ℕ) := (y+1).factorization 2
def b (y : ℕ) := (y+1).factorization 257

variable {I : ℕ → Finset ℕ} {S R : Finset ℕ} {L : ℕ → List ℕ}

def eligible (I : ℕ → Finset ℕ) (L : ℕ → List ℕ) (y : ℕ) :=
  b y = 0 ∧ (I y).card = 1 ∧ ¬16 ∣ v y + (L y).sum

noncomputable def price (I : ℕ → Finset ℕ) (L : ℕ → List ℕ) (y : ℕ) : ℕ :=
  if eligible I L y then
    if ∃ x ∈ I y, eligible I L x ∧ v x :: L x = L y ++ [v y] then 0
    else 3+3*(L y).length
  else 1

def ledger (I : ℕ → Finset ℕ) (f : ℕ → ℕ) (y : ℕ) : ℕ :=
  (∑ x ∈ (I y).attach, if _h : x.val < y then ledger I f x.val else 0) + f y
termination_by y

theorem ledger_eq (f : ℕ → ℕ) {y : ℕ} (lt : ∀ x ∈ I y, x < y) :
    ledger I f y = (∑ x ∈ I y, ledger I f x) + f y := by
  rw [ledger]
  congr 1
  conv_rhs => rw [←sum_attach]
  exact sum_congr rfl fun x _ => dif_pos (lt x.val x.property)

theorem product (T : Finset ℕ) (m k : ℕ → ℕ) (h : ∀ x ∈ T, Size x (m x) (k x)) :
    Size (∏ x ∈ T,(x:ℤ)) (∑ x ∈ T,m x) (∑ x ∈ T,k x) := by
  induction T using Finset.induction_on with
  | empty => simpa using Pattern257.empty
  | insert x t hx ih =>
    rw [prod_insert hx,sum_insert hx,sum_insert hx]
    exact (h x (mem_insert_self ..)).mul (ih fun y hy => h y (mem_insert_of_mem hy))

def account (I : ℕ → Finset ℕ) (L : ℕ → List ℕ) (y : ℕ) :=
  let m := ledger I (price I L) y
  let k := ledger I b y
  Size y m k ∧ (eligible I L y → Loop (v y :: L y) y m k)

theorem extend {y : ℕ}
    (lt : ∀ x ∈ I y, x < y)
    (eq : y+1 = 2^(v y)*257^(b y)*(∏ x ∈ I y,x))
    (f : ∀ x ∈ I y, account I L x) : account I L y := by
  let m := ledger I (price I L)
  let k := ledger I b
  have equation : (y:ℤ) = (2:ℤ)^(v y)*(257^(b y)*(∏ x ∈ I y,(x:ℤ)))-1 := by
    apply eq_sub_of_add_eq
    rw [←mul_assoc]
    have cast := congrArg (Nat.castRingHom ℤ) eq
    rw [map_add,map_one,map_mul,map_mul,map_pow,map_pow,map_prod] at cast
    exact cast
  unfold account
  rw [ledger_eq (price I L) lt,ledger_eq b lt]
  by_cases a : eligible I L y
  · obtain ⟨x,hx⟩ := card_eq_one.mp a.2.1
    have fx := f x (by simp [hx])
    have step : (y:ℤ) = jump (v y) x := by simpa [a.1,hx,jump] using equation
    have tr : Loop (v y :: L y) y (m x + price I L y) (k x) := by
      rw [step,price,if_pos a]
      split
      next h =>
        obtain ⟨z,hz,az,ez⟩ := h
        have zx : z=x := by simpa [hx] using hz
        subst z
        have prev := fx.2 az
        rw [ez] at prev
        exact prev.next
      next =>
        exact (fx.1.start (L y) (v y) a.2.2).next
    rw [hx,sum_singleton,sum_singleton,a.1,add_zero]
    exact ⟨tr.current,fun _ => tr⟩
  · refine ⟨?_,fun h => (a h).elim⟩
    have sz := product (I y) m k (fun x h => (f x h).1)
    have cost : price I L y=1 := if_neg a
    rw [cost]
    exact equation.symm ▸ sz.row (v y) (b y)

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

theorem restriction {D e : ℕ} (L : ℕ → List ℕ)
    (rs : R ⊆ S) (inside : ∀ y ∈ S, I y ⊆ S)
    (below : ∀ y ∈ S, ∀ x ∈ I y, x < y)
    (cover : ∀ x ∈ S, x ∈ R ∨ ∃ y ∈ S, x ∈ I y)
    (apart : ∀ x ∈ R, ∀ y ∈ S, x ∉ I y)
    (own : ∀ x y z : ℕ, y ∈ S → z ∈ S → x ∈ I y → x ∈ I z → y=z)
    (row : ∀ y ∈ S, y+1 = 2^(v y)*257^(b y)*(∏ x ∈ I y,x))
    (base : 2^D+1 = 257*(∏ x ∈ R,x))
    (limit : 1 + (∑ y ∈ S,b y) ≤ e) :
    let M := ∑ y ∈ S, price I L y
    D ≤ (M+9*e)*2^M := by
  have each (y : ℕ) (hy : y ∈ S) : account I L y := by
    induction y using Nat.strong_induction_on with
    | h y ih =>
      exact extend (below y hy) (row y hy)
        (fun x hx => ih x (below y hy x hx) (inside y hy hx))
  have sz := product R (ledger I (price I L)) (ledger I b)
    (fun x hx => (each x (rs hx)).1)
  rw [total rs inside below cover apart own,total rs inside below cover apart own] at sz
  have eq : (2:ℤ)^D+1 = 257*(∏ x ∈ R,(x:ℤ)) := by
    simpa using congrArg (Nat.castRingHom ℤ) base
  exact (sz.bound eq).trans (Nat.mul_le_mul_right _ (by omega))

end Pattern257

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
open Finset Classical Pattern257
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

theorem physical_rule (s : System P a e) (ha : a%16=8) (hd : d ∣ a/8) (L : ℕ → List ℕ) :
    let M := ∑ y ∈ fibre P d, price (inputs P) L y
    8*d ≤ (M+9*e)*2^M := by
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
  refine restriction L rs inside below ?_ ?_ ?_
    (fun y hy => (s.row (sub hy)).1) (rooted s ha hd) (s.closed ha hd).2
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
open ClipPhysical Pattern257 Finset

theorem ClipPhysical.same_price (P Q : Prop) (d d' : Decidable P) (e e' : Decidable Q) (j : ℕ) :
    @ite ℕ P d (@ite ℕ Q e 0 j) 1 = @ite ℕ P d' (@ite ℕ Q e' 0 j) 1 := by
  rw [Subsingleton.elim d d',Subsingleton.elim e e']

set_option maxRecDepth 3000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n hn hs ha d hd L
  have h := physical_rule (physical hn hs) ha hd L
  dsimp only [price, eligible, v, b, fibre, inputs, ordinary] at h ⊢
  convert h using 2 <;> congr 2 <;> funext y <;> apply same_price
