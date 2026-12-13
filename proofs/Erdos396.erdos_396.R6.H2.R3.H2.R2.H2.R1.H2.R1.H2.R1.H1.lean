import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @JinhyeokYun
namespace Last396

lemma sum_bound (V T : ℕ) (hV : 2 ≤ V) :
    (∑ v ∈ Finset.Icc (V+1) T, (v:ℝ)*(2/3:ℝ)^(v-2)) ≤
      3*(V+3:ℝ)*(2/3:ℝ)^(V-1) := by
  by_cases h : V ≤ T
  · have exactSum :
        (∑ v ∈ Finset.Icc (V+1) T, (v:ℝ)*(2/3:ℝ)^(v-2)) =
        3*(V+3:ℝ)*(2/3:ℝ)^(V-1) - 3*(T+3:ℝ)*(2/3:ℝ)^(T-1) := by
      induction T, h using Nat.le_induction with
      | base =>
        rw [Finset.Icc_eq_empty_of_lt (by omega : V < V+1),Finset.sum_empty,sub_self]
      | succ n hn ih =>
        have eq : Finset.Icc (V+1) (n+1) = insert (n+1) (Finset.Icc (V+1) n) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [eq, Finset.sum_insert (by simp), ih,show n+1-2=n-1 by omega,
          show n+1-1=n-1+1 by omega, pow_succ]
        push_cast
        ring
    rw [exactSum]
    exact sub_le_self _ (by positivity)
  · rw [Finset.Icc_eq_empty_of_lt (by omega : T < V+1),Finset.sum_empty]
    positivity


end Last396

/- The one-coordinate tag and period arguments are specialized from
our previous cofactor estimate. Here they count single-slope successes
for every discarded height, without an upper bound on the height. -/
namespace Grid396
open Finset

def pass (r n d : ℕ) : Prop := 2*(r*n % d) < d

def tag (m p q y a : ℕ) := m*(y+a*q)/(p*q)

lemma tag_lt {m p q y a : ℕ} (hm : 0 < m) (hy : y < q) (ha : a < p) :
    tag m p q y a < m := by
  have h := Nat.mul_le_mul_right q (show a+1 ≤ p from ha)
  rw [add_mul,one_mul] at h
  apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by omega : 0 < p) (by omega : 0 < q))).mpr
  exact Nat.mul_lt_mul_of_pos_left (by omega) hm

lemma jump {m p q y a b : ℕ} (hm : 0 < m) (hp : 0 < p) (hq : 0 < q)
    (ha : a + (p/m+1) ≤ b) : tag m p q y a < tag m p q y b := by
  have h : p ≤ m*(p/m+1) := by
    rw [mul_add,mul_one]
    have div := Nat.mod_add_div p m
    have mod := Nat.mod_lt p hm
    omega
  have z : tag m p q y a*(p*q) ≤ m*(y+a*q) := Nat.div_mul_le_self _ _
  change tag m p q y a + 1 ≤ tag m p q y b
  unfold tag
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos hp hq)).mpr
  rw [add_mul,one_mul]
  refine (Nat.add_le_add z (Nat.mul_le_mul_right _ h)).trans ?_
  calc
    _ = m*(y+(a+(p/m+1))*q) := by ring
    _ ≤ _ := Nat.mul_le_mul_left m (Nat.add_le_add_left (Nat.mul_le_mul_right q ha) _)

lemma inject {m p q y a b : ℕ} (hm : 0 < m) (hp : 0 < p) (hq : 0 < q)
    (same : tag m p q y a = tag m p q y b) (mod : a % (p/m+1) = b % (p/m+1)) : a=b := by
  have h := Nat.mod_add_div a (p/m+1)
  have g := Nat.mod_add_div b (p/m+1)
  rcases lt_trichotomy (a/(p/m+1)) (b/(p/m+1)) with lt|eq|gt
  · have hh := Nat.mul_le_mul_left (p/m+1) (Nat.succ_le_of_lt lt)
    rw [Nat.mul_succ] at hh
    exact ((jump (y:=y) hm hp hq (show a+(p/m+1) ≤ b by omega)).ne same).elim
  · rw [eq] at h
    omega
  · have hh := Nat.mul_le_mul_left (p/m+1) (Nat.succ_le_of_lt gt)
    rw [Nat.mul_succ] at hh
    exact ((jump (y:=y) hm hp hq (show b+(p/m+1) ≤ a by omega)).ne same.symm).elim

lemma parity (r n : ℕ) {d : ℕ} (hd : 0 < d) : pass r n d ↔ (2*r*n/d)%2=0 := by
  unfold pass
  rw [mul_assoc]
  have h := Nat.mod_lt (r*n) hd
  have e : 2*(r*n)/d = 2*(r*n%d)/d + 2*(r*n/d) := by
    have e' : 2*(r*n) = 2*(r*n%d)+d*(2*(r*n/d)) := by
      linarith only [Nat.mod_add_div (r*n) d]
    rw [e',Nat.add_mul_div_left _ _ hd]
  rw [e,Nat.add_mul_mod_self_left]
  by_cases l : 2*(r*n%d) < d
  · simp [l, Nat.div_eq_of_lt l]
  · have one : 2*(r*n%d)/d = 1 := by apply Nat.div_eq_of_lt_le <;> omega
    simp [l,one]


open scoped Classical
theorem single {r p q y : ℕ} (hr : 0 < r) (hp : 0 < p) (hy : y < q) :
    ((range p).filter fun a => pass r (y+a*q) (p*q)).card ≤ r*(p/(2*r)+1) := by
  let m := 2*r
  let c := tag m p q y
  have hq : 0 < q := by omega
  have hm : 0 < m := by unfold m; positivity
  have e (a : ℕ) (ha : pass r (y+a*q) (p*q)) : c a % 2 = 0 :=
    (parity _ _ (Nat.mul_pos hp hq)).mp ha
  have wc : (range r ×ˢ range (p/(2*r)+1)).card = r*(p/(2*r)+1) := by simp
  rw [←wc]
  refine card_le_card_of_injOn (fun a => (c a/2,a%(p/m+1))) ?_ ?_
  · intro a ha
    have lt : c a < 2*r := tag_lt hm hy (mem_range.mp (mem_filter.mp ha).1)
    exact mem_product.mpr ⟨mem_range.mpr (show c a / 2 < r by omega),
      mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _))⟩
  · intro a ha b hb eq
    have l := e a (mem_filter.mp ha).2
    have k := e b (mem_filter.mp hb).2
    have d : c a/2=c b/2 := (Prod.mk.inj eq).1
    exact inject hm hp hq (show c a=c b by omega) (Prod.mk.inj eq).2

end Grid396

namespace Grid396
open Finset
open scoped Classical
noncomputable section

def alive (R : Finset ℕ) (p j n : ℕ) : Prop :=
  ∀ r ∈ R, ∀ i < j, pass r n (p^(i+1))

def pool (R : Finset ℕ) (p j : ℕ) :=
  (range (p^j)).filter (alive R p j)

def children (R : Finset ℕ) (p j y : ℕ) :=
  (range p).filter fun a => ∀ r ∈ R, pass r (y+a*p^j) (p*p^j)

lemma pool_sub (R : Finset ℕ) (p j : ℕ) : (pool R p j).card ≤ p^j :=
  (card_filter_le ..).trans_eq (card_range _)

lemma alive_period (R : Finset ℕ) (p j n : ℕ) :
    alive R p j (n % p^j) ↔ alive R p j n := by
  unfold alive pass
  have eq (r i : ℕ) (hi : i < j) : r*(n % p^j) % p^(i+1) = r*n % p^(i+1) := by
    have e := Nat.mod_mod_of_dvd n (pow_dvd_pow p (show i+1 ≤ j from hi))
    rw [←Nat.mul_mod_mod, e, Nat.mul_mod_mod]
  exact forall_congr' fun r => forall_congr' fun _ => forall_congr' fun i => forall_congr'
    fun hi => by rw [eq r i hi]

lemma step_iff (R : Finset ℕ) {p : ℕ} (_hp : 0 < p) (j y a : ℕ)
    (hy : y < p^j) :
    alive R p (j+1) (y+a*p^j) ↔ alive R p j y ∧
      ∀ r ∈ R, pass r (y+a*p^j) (p*p^j) := by
  have e := alive_period R p j (y+a*p^j)
  rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hy] at e
  rw [e]
  simp only [alive,Nat.forall_lt_succ_right,pow_succ' p j]
  grind

lemma recurrence (R : Finset ℕ) {p : ℕ} (hp : 0 < p) (j : ℕ) :
    (pool R p (j+1)).card = ∑ y ∈ pool R p j, (children R p j y).card := by
  have h : 0 < p^j := pow_pos hp j
  rw [←card_sigma]
  symm
  refine card_bij (fun z _ => z.1+z.2*p^j) ?_ ?_ ?_
  · rintro ⟨y,a⟩ z
    obtain ⟨hy,ha⟩ := mem_sigma.mp z
    obtain ⟨yy,e⟩ := mem_filter.mp hy
    obtain ⟨aa,f⟩ := mem_filter.mp ha
    have yl : y < p^j := mem_range.mp yy
    have al := mem_range.mp aa
    have l := Nat.mul_le_mul_right (p^j) (show a+1 ≤ p from al)
    rw [add_mul,one_mul] at l
    refine mem_filter.mpr ⟨mem_range.mpr ?_,(step_iff R hp j y a yl).mpr ⟨e,f⟩⟩
    rw [pow_succ']
    change y+a*p^j < _
    omega
  · rintro ⟨y,a⟩ z ⟨x,b⟩ w eq
    change y+a*p^j=x+b*p^j at eq
    have yl := mem_range.mp (mem_filter.mp (mem_sigma.mp z).1).1
    have xl := mem_range.mp (mem_filter.mp (mem_sigma.mp w).1).1
    have same := congrArg (· % p^j) eq
    simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt yl,Nat.mod_eq_of_lt xl] at same
    change y=x at same
    subst x
    have e := Nat.eq_of_mul_eq_mul_right h (Nat.add_left_cancel eq)
    rw [e]
  · intro n hn
    obtain ⟨r,e⟩ := mem_filter.mp hn
    have l := mem_range.mp r
    rw [pow_succ'] at l
    have d := (Nat.div_lt_iff_lt_mul h).mpr l
    have eq : n%p^j+n/p^j*p^j=n := by rw [mul_comm (n/p^j),Nat.mod_add_div]
    have u := (step_iff R hp j _ (n/p^j) (Nat.mod_lt n h)).mp (by rwa [eq])
    exact ⟨⟨n%p^j,n/p^j⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n h),u.1⟩,
      mem_filter.mpr ⟨mem_range.mpr d,u.2⟩⟩,eq⟩

lemma pool_zero (R : Finset ℕ) (p : ℕ) : (pool R p 0).card = 1 := by
  have eq : pool R p 0 = range 1 := by ext n; simp [pool,alive]
  rw [eq,card_range]


end
end Grid396
namespace Grid396
open Finset
open scoped Classical
noncomputable section

def factors (T v x : ℕ) := (x+1).primeFactors.filter fun p => p^v ≤ T ∧ T < p^(v+1)

def bandPrimes (T v Y : ℕ) :=
  (range (Y+1)).filter fun p => Nat.Prime p ∧ p^v ≤ T ∧ T < p^(v+1)

lemma small_factors {T v x : ℕ} (hx : x < T) : (factors T v x).card ≤ v := by
  let P := factors T v x
  have good (p : ℕ) (hp : p ∈ P) := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
  have div : (∏ p ∈ P, p) ∣ x+1 :=
    prod_primes_dvd _ (fun p h => (good p h).1.prime) (fun p h => (good p h).2.1)
  have b : (T+1)^P.card ≤ T^(v+1) := by
    rw [←prod_const]
    refine (prod_le_prod' fun p h => (show T+1 ≤ p^(v+1) from (mem_filter.mp h).2.2)).trans ?_
    rw [prod_pow]
    exact Nat.pow_le_pow_left ((Nat.le_of_dvd (Nat.succ_pos _) div).trans hx) _
  by_contra! g
  exact (Nat.pow_lt_pow_left (Nat.lt_succ_self T) (Nat.succ_pos v).ne').not_ge
    ((Nat.pow_le_pow_right (Nat.succ_pos _) g).trans b)

lemma factor_mem {T v x Y p : ℕ} (hx : x < Y) :
    p ∈ factors T v x ↔ p ∈ bandPrimes T v Y ∧ p ∣ x+1 := by
  rw [factors,mem_filter,Nat.mem_primeFactors,bandPrimes,mem_filter,mem_range]
  constructor
  · rintro ⟨⟨pr,d,_⟩,l,h⟩
    exact ⟨⟨Nat.lt_succ_of_le ((Nat.le_of_dvd (Nat.succ_pos _) d).trans hx),pr,l,h⟩,d⟩
  · rintro ⟨⟨_,pr,l,h⟩,d⟩
    exact ⟨⟨pr,d,Nat.succ_ne_zero _⟩,l,h⟩

theorem incidence (T v Y : ℕ) (yt : Y ≤ T) :
    (∑ p ∈ bandPrimes T v Y, Y/p) ≤ Y*v := by
  have e (p : ℕ) : Y/p = ∑ x ∈ range Y, if p ∣ x+1 then 1 else 0 := by
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one,Nat.card_multiples]
  simp_rw [e]
  rw [sum_comm]
  have each (x : ℕ) (hx : x ∈ range Y) :
      (∑ p ∈ bandPrimes T v Y, if p ∣ x+1 then 1 else 0) ≤ v := by
    have eq : (bandPrimes T v Y).filter (fun p => p ∣ x+1) = factors T v x := by
      ext p
      exact mem_filter.trans (factor_mem (mem_range.mp hx)).symm
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one,eq]
    exact small_factors ((mem_range.mp hx).trans_le yt)
  simpa using sum_le_sum each

lemma periods {q L : ℕ} (_lp : 0 < L) (ql : L ≤ q) :
    (q/L+1)*L ≤ 2*q := by
  rw [add_mul,one_mul]
  have h := Nat.div_mul_le_self q L
  omega

lemma periodic_sub {p Y L : ℕ} (_hp : 0 < p) (_lp : 0 < L)
    (A : Finset ℕ) :
    ((range Y).filter (fun x => p ∣ x+1 ∧ ((x+1)/p)%L ∈ A)).card ≤
      (Y/p/L+1)*A.card := by
  have wc : (range (Y/p/L+1) ×ˢ A).card = (Y/p/L+1)*A.card := by simp
  rw [←wc]
  refine card_le_card_of_injOn (fun x => ((x+1)/p/L,(x+1)/p%L)) ?_ ?_
  · intro x hx
    obtain ⟨xx,_,h⟩ := mem_filter.mp hx
    have l : x+1 ≤ Y := mem_range.mp xx
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.div_le_div_right l))),h⟩
  · intro a ha b hb e
    have u := Nat.mod_add_div ((a+1)/p) L
    rw [(Prod.mk.inj e).1,(Prod.mk.inj e).2,Nat.mod_add_div] at u
    have eq := congrArg (fun x => p*x) u
    rw [Nat.mul_div_cancel' (mem_filter.mp hb).2.1,Nat.mul_div_cancel' (mem_filter.mp ha).2.1] at eq
    omega

end
end Grid396

namespace Grid396
open Finset
open scoped Classical
noncomputable section

lemma geometric {r p : ℕ} (hr : 0 < r) (hp : 6*r ≤ p) (j : ℕ) :
    ((pool {r} p j).card:ℝ) ≤ (2/3:ℝ)^j * (p:ℝ)^j := by
  have h : 0 < p := by omega
  induction j with
  | zero => simp [pool_zero]
  | succ j ih =>
    have per (y : ℕ) (hy : y ∈ pool {r} p j) :
        ((children {r} p j y).card:ℝ) ≤ (2/3:ℝ)*p := by
      have upper := single hr h (mem_range.mp (mem_filter.mp hy).1)
      have eq : children {r} p j y = (range p).filter fun a => pass r (y+a*p^j) (p*p^j) := by
        ext a
        simp [children]
      rw [eq]
      refine (Nat.cast_le.mpr upper).trans ?_
      have d : 2*(r:ℝ)*((p/(2*r):ℕ):ℝ) ≤ p := by exact_mod_cast Nat.mul_div_le p (2*r)
      have l : 6*(r:ℝ) ≤ p := by exact_mod_cast hp
      push_cast
      linarith
    have cnt := sum_le_sum per
    rw [sum_const,nsmul_eq_mul,←Nat.cast_sum,←recurrence _ h] at cnt
    refine cnt.trans ((mul_le_mul_of_nonneg_right ih (by positivity)).trans_eq ?_)
    rw [pow_succ,pow_succ]
    ring

def allAt (Y T C r v : ℕ) :=
  ((bandPrimes T v Y).filter (C < ·)).biUnion fun p =>
    (range Y).filter fun x => p ∣ x+1 ∧ ((x+1)/p)%p^(v-2) ∈ pool {r} p (v-2)

lemma height_bound {Y T C r v : ℕ} (hr : 0 < r) (hc : 6*r ≤ C)
    (yt : Y ≤ T) (ty : T ≤ 2*r*Y) (hv : 2 ≤ v) :
    ((allAt Y T C r v).card:ℝ) ≤ 2*Y*v*(2/3:ℝ)^(v-2) := by
  let j := v-2
  let R := (bandPrimes T v Y).filter (C < ·)
  let E := fun p => (range Y).filter fun x => p ∣ x+1 ∧ ((x+1)/p)%p^j ∈ pool {r} p j
  have each (p : ℕ) (hp : p ∈ R) :
      ((E p).card:ℝ) ≤ 2*(↑(Y/p):ℝ)*(2/3:ℝ)^j := by
    obtain ⟨mem,cp⟩ := mem_filter.mp hp
    obtain ⟨_,pr,h,_⟩ := mem_filter.mp mem
    have pp := pr.pos
    have lp := pow_pos pp j
    have le : p^j ≤ Y/p := by
      apply (Nat.le_div_iff_mul_le pp).mpr
      apply Nat.le_of_mul_le_mul_right _ pp
      rw [←pow_succ,←pow_succ,show j+1+1=v by unfold j; omega]
      exact h.trans (ty.trans (by rw [mul_comm Y]; exact Nat.mul_le_mul_right _ (by omega)))
    have per := periodic_sub (Y:=Y) pp lp (pool {r} p j)
    have width := periods lp le
    let n := (↑(Y/p/p^j+1:ℕ):ℝ)
    have n0 : 0 ≤ n := Nat.cast_nonneg _
    have e : ((E p).card:ℝ) ≤ n*(pool {r} p j).card := by unfold n; exact_mod_cast per
    have t : n*(p:ℝ)^j ≤ 2*(↑(Y/p):ℝ) := by unfold n; exact_mod_cast width
    have c := geometric hr (hc.trans cp.le) j
    exact e.trans ((mul_le_mul_of_nonneg_left c n0).trans (by
      rw [mul_left_comm, mul_comm ((2/3:ℝ)^j)]
      exact mul_le_mul_of_nonneg_right t (by positivity)))
  have box : ((allAt Y T C r v).card:ℝ) ≤ ∑ p ∈ R, ((E p).card:ℝ) := by
    exact_mod_cast (show (R.biUnion E).card ≤ ∑ p ∈ R, (E p).card from card_biUnion_le)
  have b : ∑ p ∈ R,Y/p ≤ Y*v := (sum_le_sum_of_subset_of_nonneg
    (show R ⊆ bandPrimes T v Y from filter_subset ..) (fun _ _ _ => Nat.zero_le _)).trans (incidence T v Y yt)
  refine box.trans ((sum_le_sum each).trans ?_)
  rw [←sum_mul,←mul_sum,←Nat.cast_sum, mul_assoc (2:ℝ) (Y:ℝ) (v:ℝ),←Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr b) (by norm_num))
    (by positivity)

theorem discard : ∀ (T Y V r C : ℕ), 0 < T → 2 ≤ V → 0 < r → 6*r ≤ C →
  Y ≤ T → T ≤ 2*r*Y →
  let E := (range Y).filter fun x => ∃ p : ℕ, p.Prime ∧ C < p ∧ p^(V+1) ≤ T ∧ p ∣ x+1 ∧
    ∀ j : ℕ, p^(j+3) ≤ T → 2*(r*((x+1)/p)%p^(j+1)) < p^(j+1)
  (E.card:ℝ) ≤ 6*Y*(V+3:ℝ)*(2/3:ℝ)^(V-1) := by
  intro T Y V r C ht hv hr hc yt ty E
  have sub : E ⊆ (Icc (V+1) T).biUnion (allAt Y T C r) := by
    intro x hx
    obtain ⟨xy,p,pr,cp,pt,dv,mask⟩ := mem_filter.mp hx
    let v := Nat.log p T
    have h : p^v ≤ T := Nat.pow_log_le_self p ht.ne'
    have h' : T < p^(v+1) := Nat.lt_pow_succ_log_self pr.one_lt T
    have vl : V+1 ≤ v := le_of_not_gt fun a =>
      h'.not_ge ((Nat.pow_le_pow_right pr.pos (show v+1 ≤ V+1 from a)).trans pt)
    have vv : v ∈ Icc (V+1) T := mem_Icc.mpr ⟨vl,Nat.log_le_self _ _⟩
    have yp : p ≤ Y := (Nat.le_of_dvd (Nat.succ_pos _) dv).trans (mem_range.mp xy)
    have pb : p ∈ bandPrimes T v Y :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le yp),pr,h,h'⟩
    refine mem_biUnion.mpr ⟨v,vv,mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨pb,cp⟩,
      mem_filter.mpr ⟨xy,dv,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos pr.pos _)),?_⟩⟩⟩⟩
    apply (alive_period ..).mpr
    intro s hs j hj
    rw [mem_singleton.mp hs]
    exact mask j ((Nat.pow_le_pow_right pr.pos (show j+3 ≤ v by omega)).trans h)
  have box : (E.card:ℝ) ≤ ∑ v ∈ Icc (V+1) T, ((allAt Y T C r v).card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans card_biUnion_le
  have est (v : ℕ) (h : v ∈ Icc (V+1) T) :
      ((allAt Y T C r v).card:ℝ) ≤ 2*Y*((v:ℝ)*(2/3:ℝ)^(v-2)) := by
    rw [←mul_assoc]
    exact height_bound hr hc yt ty ((show 2 ≤ V+1 by omega).trans (mem_Icc.mp h).1)
  refine box.trans ((sum_le_sum est).trans ?_)
  rw [←mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (Last396.sum_bound V T hv)
    (show 0 ≤ (Y:ℝ) by positivity)]

end
end Grid396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1.H1 := Grid396.discard
