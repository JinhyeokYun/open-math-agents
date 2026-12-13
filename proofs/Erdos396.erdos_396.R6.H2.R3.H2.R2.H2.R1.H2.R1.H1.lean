import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @JinhyeokYun
/- Uniform bounds for one new digit after all lower digits have been fixed. -/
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

lemma small {r c : ℕ} (hr : 0 < r) (he : c/r%2=0) : c/2%r < r/2+1 := by
  have h : c%(2*r)/r=0 := by rwa [Nat.mod_mul_left_div_self]
  have hh := (Nat.div_eq_zero_iff_lt hr).mp h
  rw [←Nat.mod_mul_right_div_self]
  omega

open scoped Classical

theorem single {r p q y : ℕ} (hr : 0 < r) (hp : 0 < p) (hy : y < q) :
    ((range p).filter fun a => ¬pass r (y+a*q) (p*q)).card ≤ r*(p/(2*r)+1) := by
  let m := 2*r
  let c := tag m p q y
  have hq : 0 < q := by omega
  have hm : 0 < m := by unfold m; positivity
  have e (a : ℕ) (ha : ¬pass r (y+a*q) (p*q)) : c a % 2 ≠ 0 :=
    mt (parity _ _ (Nat.mul_pos hp hq)).mpr ha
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

theorem pair {r s p q y : ℕ} (hr : 0 < r) (hs : 0 < s) (co : Nat.Coprime r s)
    (hp : 0 < p) (hy : y < q) :
    ((range p).filter fun a => pass r (y+a*q) (p*q) ∧ pass s (y+a*q) (p*q)).card ≤
      (r/2+1)*(s/2+1)*2*(p/(2*(r*s))+1) := by
  let m := 2*(r*s)
  let c := tag m p q y
  have hq : 0 < q := by omega
  have hm : 0 < m := by unfold m; positivity
  have lt (a : ℕ) (ha : a ∈ range p) : c a/2 < r*s := by
    have l : c a < 2*(r*s) := tag_lt hm hy (mem_range.mp ha)
    omega
  have tagtest (a : ℕ) (ha : pass r (y+a*q) (p*q)) : c a / s % 2 = 0 := by
    unfold c tag m
    rw [show 2*(r*s)*(y+a*q)=s*(2*r*(y+a*q)) by ring,Nat.div_div_eq_div_mul,
      mul_comm (p*q),Nat.mul_div_mul_left _ _ hs]
    exact (parity _ _ (Nat.mul_pos hp hq)).mp ha
  have tagtest' (a : ℕ) (ha : pass s (y+a*q) (p*q)) : c a / r % 2 = 0 := by
    unfold c tag m
    rw [show 2*(r*s)*(y+a*q)=r*(2*s*(y+a*q)) by ring,Nat.div_div_eq_div_mul,
      mul_comm (p*q),Nat.mul_div_mul_left _ _ hr]
    exact (parity _ _ (Nat.mul_pos hp hq)).mp ha
  let W := ((range (r/2+1) ×ˢ range (s/2+1)) ×ˢ range 2) ×ˢ range (p/m+1)
  have wc : W.card = (r/2+1)*(s/2+1)*2*(p/(2*(r*s))+1) := by simp [W,m]
  rw [←wc]
  refine card_le_card_of_injOn (fun a => (((c a/2%r,c a/2%s),c a%2),a%(p/m+1))) ?_ ?_
  · intro a ha
    obtain ⟨_,e,f⟩ := mem_filter.mp ha
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (small hr (tagtest' a f)),
      mem_range.mpr (small hs (tagtest a e))⟩,mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 2))⟩,
      mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _))⟩
  · intro a ha b hb eq
    simp only [Prod.mk.injEq] at eq
    have eq' : c a/2 ≡ c b/2 [MOD r*s] := (Nat.modEq_and_modEq_iff_modEq_mul co).mp eq.1.1
    have eq'' := eq'.eq_of_lt_of_lt (lt a (mem_filter.mp ha).1) (lt b (mem_filter.mp hb).1)
    exact inject hm hp hq (show c a=c b by omega) eq.2

end Grid396

/- Constants for the grid estimates. -/
namespace Grid396
open Finset

lemma single_loss {r p H : ℕ} (hH : 2 ≤ H) (hp : H^4 ≤ p) (_hr : H ≤ r) (hr' : r < 2*H) :
    ((r*(p/(2*r)+1):ℕ):ℝ) ≤ (1/2 + 2/H)*p := by
  push_cast
  have h0 : 0 < (H:ℝ) := by exact_mod_cast (by omega : 0 < H)
  have h1 : 2 ≤ (H:ℝ) := by exact_mod_cast hH
  have h2 : (H:ℝ)^4 ≤ p := by exact_mod_cast hp
  have h3 : (r:ℝ) ≤ 2*H := by exact_mod_cast hr'.le
  have a : (H:ℝ)^2 ≤ p := (pow_le_pow_right₀ (by linarith : 1 ≤ (H:ℝ))
    (show 2 ≤ 4 by decide)).trans h2
  have b : (2:ℝ)*r*(↑(p/(2*r)):ℝ) ≤ p := by exact_mod_cast Nat.mul_div_le p (2*r)
  have c : (r:ℝ) ≤ 2/H*p := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h0]
    nlinarith
  linarith

lemma pair_loss {r s p H : ℕ} (hH : 2 ≤ H) (hp : H^4 ≤ p)
    (hr : H ≤ r) (hr' : r < 2*H) (hs : H ≤ s) (hs' : s < 2*H) :
    (((r/2+1)*(s/2+1)*2*(p/(2*(r*s))+1):ℕ):ℝ) ≤ (1/4 + 12/H)*p := by
  let h := (H:ℝ)
  let a := (r:ℝ)
  let b := (s:ℝ)
  let w := (p:ℝ)
  let L := (↑(p/(2*(r*s))):ℝ)
  have h1 : 2 ≤ h := by unfold h; exact_mod_cast hH
  have h0 : 0 < h := by linarith
  have h2 : h^4 ≤ w := by unfold h w; exact_mod_cast hp
  have a0 : h ≤ a := by unfold h a; exact_mod_cast hr
  have a1 : a ≤ 2*h := by unfold h a; exact_mod_cast hr'.le
  have b0 : h ≤ b := by unfold h b; exact_mod_cast hs
  have b1 : b ≤ 2*h := by unfold h b; exact_mod_cast hs'.le
  have d : 2*(a*b)*L ≤ w := by unfold a b L w; exact_mod_cast Nat.mul_div_le p (2*(r*s))
  have L0 : 0 ≤ L := Nat.cast_nonneg _
  have x : ((r/2:ℕ):ℝ) ≤ a/2 := Nat.cast_div_le.trans_eq (by norm_num [a])
  have y : ((s/2:ℕ):ℝ) ≤ b/2 := Nat.cast_div_le.trans_eq (by norm_num [b])
  have ab : h*h ≤ a*b := mul_le_mul a0 b0 h0.le (by linarith)
  have d' : 2*h*h*L ≤ w := by nlinarith [mul_le_mul_of_nonneg_right ab L0]
  have loss : (a/2+1)*(b/2+1)*2 ≤ a*b/2 + 5*h := by linarith
  have full : (a/2+1)*(b/2+1)*2 ≤ 5*h*h := by
    have high := mul_le_mul a1 b1 (by linarith) (by linarith)
    nlinarith
  have h3 : h^3 ≤ w := (pow_le_pow_right₀ (by linarith : 1 ≤ h)
    (show 3 ≤ 4 by decide)).trans h2
  have err : 5*h*L + 5*h*h ≤ 12/h*w := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h0]
    linarith [show 0 ≤ w from Nat.cast_nonneg _]
  push_cast
  change ((↑(r/2:ℕ):ℝ)+1)*((↑(s/2:ℕ):ℝ)+1)*2*(L+1) ≤ (1/4+12/h)*w
  refine (show ((↑(r/2:ℕ):ℝ)+1)*((↑(s/2:ℕ):ℝ)+1)*2*(L+1) ≤
      (a/2+1)*(b/2+1)*2*(L+1) by gcongr).trans ?_
  linarith only [mul_le_mul_of_nonneg_right loss L0,full,err,d]

end Grid396

/- Effects of arbitrary sequences of lower digits. -/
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

lemma marginal {H r p : ℕ} (hH : 2 ≤ H) (hp : H^4 ≤ p) (hr : H ≤ r) (hr' : r < 2*H)
    (j : ℕ) :
    ((1/2:ℝ)^j - j*(2/H))*(p:ℝ)^j ≤ (pool {r} p j).card := by
  have hH' : 0 < H := by omega
  have h : 0 < p := (pow_pos hH' 4).trans_le hp
  have pos : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  induction j with
  | zero => simp [pool_zero]
  | succ j ih =>
    have per (y : ℕ) (hy : y ∈ pool {r} p j) :
        (1/2 - 2/(H:ℝ))*p ≤ ((children {r} p j y).card:ℝ) := by
      have bad := single (show 0 < r by omega) h (mem_range.mp (mem_filter.mp hy).1)
      have bound := (Nat.cast_le (α:=ℝ) |>.mpr bad).trans (single_loss hH hp hr hr')
      let pred := fun a => pass r (y+a*p^j) (p*p^j)
      have eq : children {r} p j y = (range p).filter pred := by ext a; simp [children,pred]
      rw [eq]
      have tot : (((range p).filter pred).card:ℝ) + ((range p).filter fun a => ¬pred a).card = p := by
        exact_mod_cast (card_filter_add_card_filter_not (s:=range p) pred).trans (card_range _)
      change (((range p).filter fun a => ¬pred a).card:ℝ) ≤ _ at bound
      linarith
    have cnt := sum_le_sum per
    rw [sum_const,nsmul_eq_mul,←Nat.cast_sum,←recurrence _ h] at cnt
    have sub : ((pool {r} p j).card:ℝ) ≤ (p:ℝ)^j := by exact_mod_cast pool_sub {r} p j
    have q := mul_le_mul_of_nonneg_right sub (by positivity : 0 ≤ (2/(H:ℝ))*p)
    have z := mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ (p:ℝ)/2)
    have t : 0 ≤ (j:ℝ)*(2/H)*p*(p:ℝ)^j := by positivity
    rw [pow_succ,pow_succ, Nat.cast_succ]
    linarith only [cnt,q,z,t]

lemma correlation {H r s p : ℕ} (hH : 2 ≤ H) (hp : H^4 ≤ p) (hr : H ≤ r) (hr' : r < 2*H)
    (hs : H ≤ s) (hs' : s < 2*H) (co : r.Coprime s) (j : ℕ) :
    ((pool {r,s} p j).card:ℝ) ≤ ((1/4:ℝ)^j + j*(12/H))*(p:ℝ)^j := by
  have hH' : 0 < H := by omega
  have h : 0 < p := (pow_pos hH' 4).trans_le hp
  have pos : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  induction j with
  | zero => simp [pool_zero]
  | succ j ih =>
    have per (y : ℕ) (hy : y ∈ pool {r,s} p j) :
        ((children {r,s} p j y).card:ℝ) ≤ (1/4 + 12/(H:ℝ))*p := by
      have b := pair (by omega) (by omega) co h (mem_range.mp (mem_filter.mp hy).1)
      have eq : children {r,s} p j y = (range p).filter fun a =>
          pass r (y+a*p^j) (p*p^j) ∧ pass s (y+a*p^j) (p*p^j) := by ext a; simp [children]
      rw [eq]
      exact (Nat.cast_le.mpr b).trans (pair_loss hH hp hr hr' hs hs')
    have cnt := sum_le_sum per
    rw [sum_const,nsmul_eq_mul,←Nat.cast_sum,←recurrence _ h] at cnt
    have sub : ((pool {r,s} p j).card:ℝ) ≤ (p:ℝ)^j := by exact_mod_cast pool_sub {r,s} p j
    have q := mul_le_mul_of_nonneg_right sub (by positivity : 0 ≤ (12/(H:ℝ))*p)
    have z := mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ (p:ℝ)/4)
    have t : 0 ≤ (j:ℝ)*(12/H)*p*(p:ℝ)^j := by positivity
    rw [pow_succ,pow_succ, Nat.cast_succ]
    linarith only [cnt,q,z,t]
end
end Grid396

/- Mean square over a complete digit period. -/
namespace Grid396
open Finset
open scoped Classical
noncomputable section

def bit (p j r x : ℕ) : ℝ := if alive {r} p j x then 1 else 0
def count (P : Finset ℕ) (p j x : ℕ) := (P.filter fun r => alive {r} p j x).card
def hard (P : Finset ℕ) (p j : ℕ) (η : ℝ) :=
  (range (p^j)).filter fun y => ((1/2:ℝ)^j+η)*P.card < count P p j y

lemma count_sum (P : Finset ℕ) (p j x : ℕ) :
    (count P p j x:ℝ) = ∑ r ∈ P,bit p j r x := by
  unfold count bit
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma bit_mean (p j r : ℕ) :
    (∑ x ∈ range (p^j),bit p j r x) = (pool {r} p j).card := by
  unfold bit pool
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma bit_pair (p j r s : ℕ) :
    (∑ x ∈ range (p^j),bit p j r x*bit p j s x) = (pool {r,s} p j).card := by
  have eq (x : ℕ) : bit p j r x*bit p j s x =
      if alive {r,s} p j x then 1 else 0 := by
    have e : alive {r,s} p j x ↔ alive {r} p j x ∧ alive {s} p j x := by simp [alive]
    rw [bit,bit,e]
    by_cases a : alive {r} p j x <;> by_cases b : alive {s} p j x <;> simp [a,b]
  simp_rw [eq,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

lemma mean_square (P : Finset ℕ) {H p : ℕ} (hH : 2 ≤ H) (hp : H^4 ≤ p)
    (band : ∀ r ∈ P, r.Prime ∧ H ≤ r ∧ r < 2*H) (j : ℕ) :
    (∑ y ∈ range (p^j), ((count P p j y:ℝ) - (1/2:ℝ)^j*P.card)^2) ≤
      (P.card + (P.card:ℝ)^2 * j * (16/H))*(p:ℝ)^j := by
  let N := (P.card:ℝ)
  let μ := (1/2:ℝ)^j
  let X := (p:ℝ)^j
  let e := j*(2/(H:ℝ))
  let t := j*(12/(H:ℝ))
  have h0 : 0 ≤ N := Nat.cast_nonneg _
  have h1 : 0 ≤ X := by unfold X; positivity
  have h2 : 0 ≤ μ := by unfold μ; positivity
  have h3 : μ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h4 : 0 ≤ e := by unfold e; positivity
  have h5 : 0 ≤ t := by unfold t; positivity
  have mean : N*((μ-e)*X) ≤ ∑ y ∈ range (p^j), (count P p j y:ℝ) := by
    simp_rw [count_sum]
    rw [sum_comm]
    have m (r : ℕ) (hr : r ∈ P) : (μ-e)*X ≤ ∑ y ∈ range (p^j), bit p j r y := by
      rw [bit_mean]
      exact marginal hH hp (band r hr).2.1 (band r hr).2.2 j
    simpa only [sum_const,nsmul_eq_mul,N] using sum_le_sum m
  have pair (r : ℕ) (hr : r ∈ P) (s : ℕ) (hs : s ∈ P) :
      (∑ y ∈ range (p^j),bit p j r y * bit p j s y) ≤
        (μ^2+t)*X + if r=s then X else 0 := by
    rw [bit_pair]
    by_cases eq : r=s
    · rw [if_pos eq]
      refine le_add_of_nonneg_of_le (by positivity) ?_
      unfold X
      exact_mod_cast pool_sub {r,s} p j
    · rw [if_neg eq, add_zero]
      have eq' : μ^2 = (1/4:ℝ)^j := by
        unfold μ
        rw [←pow_mul,mul_comm j 2,pow_mul]; norm_num
      rw [eq']
      exact correlation hH hp (band r hr).2.1 (band r hr).2.2 (band s hs).2.1 (band s hs).2.2
        ((Nat.coprime_primes (band r hr).1 (band s hs).1).mpr eq) j
  have two : (∑ y ∈ range (p^j),(count P p j y:ℝ)^2) ≤ N*(N*((μ^2+t)*X)+X) := by
    have split : (∑ y ∈ range (p^j),(count P p j y:ℝ)^2) =
        ∑ r ∈ P, ∑ s ∈ P, ∑ y ∈ range (p^j),bit p j r y * bit p j s y := by
      simp_rw [count_sum,sq,sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    rw [split]
    have inner (r : ℕ) (hr : r ∈ P) :
        (∑ s ∈ P, ∑ y ∈ range (p^j), bit p j r y * bit p j s y) ≤ N*((μ^2+t)*X)+X := by
      refine (sum_le_sum (pair r hr)).trans_eq ?_
      rw [sum_add_distrib,sum_ite_eq_of_mem _ _ _ hr,sum_const,nsmul_eq_mul]
    simpa only [sum_const,nsmul_eq_mul,N] using sum_le_sum inner
  change (∑ y ∈ range (p^j), ((count P p j y:ℝ) - μ*N)^2) ≤ (N+N^2 * j * (16/H))*X
  simp_rw [sub_sq]
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,Nat.cast_pow,←sum_mul,←mul_sum]
  change _ - 2 * (∑ y ∈ range (p^j),(count P p j y:ℝ)) * (μ*N) + X*(μ*N)^2 ≤ _
  have rem : N^2*j*(16/H) = N^2*(2*e+t) := by unfold e t; ring
  rw [rem]
  linarith only [two, mul_le_mul_of_nonneg_right mean (by positivity : 0 ≤ μ*N),
    mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ N^2*e*X)]

theorem complete (P : Finset ℕ) {H p : ℕ} (hH : 2 ≤ H) (hp : H^4 ≤ p)
    (band : ∀ r ∈ P, r.Prime ∧ H ≤ r ∧ r < 2*H) (j : ℕ) {η : ℝ} (he : 0 < η) :
    ((hard P p j η).card:ℝ)*(η*P.card)^2 ≤
      (P.card + (P.card:ℝ)^2 * j * (16/H))*(p:ℝ)^j := by
  have h := mean_square P hH hp band j
  have sub : hard P p j η ⊆ range (p^j) := filter_subset ..
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans h)
  rw [←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun y hy => ?_
  have ex := (mem_filter.mp hy).2
  exact pow_le_pow_left₀ (by positivity) (by linarith) _
end
end Grid396

/- Counting prime incidences on the full set of rows, with no reciprocal estimates. -/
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

lemma range_lower {T Y v H p : ℕ} (hH : 2 ≤ H) (hv : 2 ≤ v)
    (hy : T ≤ 2*H*Y) (ht : (H^4)^(v+1) ≤ T)
    (hp : p ∈ bandPrimes T v Y) : H^4 ≤ p ∧ p^(v-2) ≤ Y/p := by
  obtain ⟨_,pr,h,hh⟩ := mem_filter.mp hp
  have h4 : H^4 ≤ p := le_of_not_gt fun a =>
    hh.not_ge ((Nat.pow_le_pow_left (le_of_lt a) _).trans ht)
  have ph : 2*H ≤ p := (show 2*H ≤ H^2 by nlinarith).trans
    ((Nat.pow_le_pow_right (by omega : 0 < H) (show 2 ≤ 4 by decide)).trans h4)
  refine ⟨h4,(Nat.le_div_iff_mul_le pr.pos).mpr ?_⟩
  apply Nat.le_of_mul_le_mul_right _ pr.pos
  rw [←pow_succ,←pow_succ,show v-2+1+1=v by omega]
  exact h.trans (hy.trans (by rw [mul_comm Y];exact Nat.mul_le_mul_right _ ph))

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

/- All witness primes in one shell are treated on the same rows. -/
namespace Grid396
open Finset
open scoped Classical

theorem bound : ∀ (T Y H v : ℕ) (P : Finset ℕ) (η : ℝ), 0 < η →
  2 ≤ H → 2 ≤ v → Y ≤ T → T ≤ 2*H*Y → (H^4)^(v+1) ≤ T →
  (∀ r ∈ P, r.Prime ∧ H ≤ r ∧ r < 2*H) →
  let A := fun x : ℕ => P.filter fun r => ∃ p ∈ (x+1).primeFactors, p^v ≤ T ∧ T < p^(v+1) ∧
      ∀ j < v-2, 2*(r*((x+1)/p)%p^(j+1)) < p^(j+1)
  let N := (P.card:ℝ)
  let b := v*N*((1/2:ℝ)^(v-2)+η)
  (((range Y).filter fun x => b < (A x).card).card:ℝ)*(η*N)^2 ≤
    2*(Y:ℝ)*v*(N+N^2*(↑(v-2):ℝ)*(16/H)) := by
  intro T Y H v P η he hH hv yt ty ht band A N b
  let j := v-2
  let w := (η*N)^2
  let D := N+N^2*(j:ℝ)*(16/H)
  let R := bandPrimes T v Y
  let E := fun (p : ℕ) => (range Y).filter fun x => p ∣ x+1 ∧
    ((x+1)/p)%p^j ∈ hard P p j η
  let B := (range Y).filter fun x => b < (A x).card
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  have D0 : 0 ≤ D := by unfold D; positivity
  have w0 : 0 ≤ w := sq_nonneg _
  have cover : B ⊆ R.biUnion E := by
    intro x hx
    obtain ⟨xx,large⟩ := mem_filter.mp hx
    have xy := mem_range.mp xx
    let fs := factors T v x
    let hits := fun (p : ℕ) => P.filter fun r => alive {r} p j ((x+1)/p)
    have sub : A x ⊆ fs.biUnion hits := by
      intro r hr
      simp only [A,mem_filter] at hr
      obtain ⟨rp,p,px,a,c,d⟩ := hr
      refine mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨px,a,c⟩,mem_filter.mpr ⟨rp,?_⟩⟩
      intro s hs
      rw [mem_singleton.mp hs]
      exact d
    have ct : (A x).card ≤ ∑ p ∈ fs, (hits p).card :=
      (card_le_card sub).trans card_biUnion_le
    by_contra no
    have each (p : ℕ) (hp : p ∈ fs) :
        ((hits p).card:ℝ) ≤ ((1/2:ℝ)^j+η)*N := by
      obtain ⟨pr,dv⟩ := (factor_mem xy).mp hp
      have pp := (mem_filter.mp pr).2.1.pos
      have eq : Grid396.count P p j (((x+1)/p)%p^j) = (hits p).card := by
        unfold Grid396.count hits
        simp_rw [alive_period]
      by_contra! e
      apply no
      refine mem_biUnion.mpr ⟨p,pr,mem_filter.mpr ⟨xx,dv,mem_filter.mpr
        ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos pp j)),?_⟩⟩⟩
      rwa [eq]
    apply large.not_ge
    have card : (fs.card:ℝ) ≤ v := Nat.cast_le.mpr (small_factors (xy.trans_le yt))
    have z : ((A x).card:ℝ) ≤ (∑ p ∈ fs, ((hits p).card:ℝ)) := by exact_mod_cast ct
    refine z.trans ((sum_le_sum each).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    change _ ≤ (v:ℝ)*N*((1/2:ℝ)^j+η)
    linarith only [mul_le_mul_of_nonneg_right card
      (show 0 ≤ ((1/2:ℝ)^j+η)*N by positivity)]
  have each (p : ℕ) (hp : p ∈ R) :
      ((E p).card:ℝ)*w ≤ 2*(↑(Y/p):ℝ)*D := by
    obtain ⟨h4,le⟩ := range_lower hH hv ty ht hp
    have pp := (mem_filter.mp hp).2.1.pos
    have lp := pow_pos pp j
    have per := periodic_sub (Y:=Y) pp lp (hard P p j η)
    have exactcount := complete P hH h4 band j he
    have width := periods lp le
    let n := (↑(Y/p/p^j+1:ℕ):ℝ)
    have n0 : 0 ≤ n := Nat.cast_nonneg _
    have e : ((E p).card:ℝ) ≤ n*(hard P p j η).card := by unfold n; exact_mod_cast per
    have t : n*(p:ℝ)^j ≤ 2*(↑(Y/p):ℝ) := by unfold n; exact_mod_cast width
    have c : ((hard P p j η).card:ℝ)*w ≤ D*(p:ℝ)^j := exactcount
    refine (mul_le_mul_of_nonneg_right e w0).trans ?_
    rw [mul_assoc]
    linarith only [mul_le_mul_of_nonneg_left c n0,mul_le_mul_of_nonneg_right t D0]
  have box : (B.card:ℝ) ≤ ∑ p ∈ R, ((E p).card:ℝ) := by
    exact_mod_cast (card_le_card cover).trans card_biUnion_le
  change (B.card:ℝ)*w ≤ 2*(Y:ℝ)*v*D
  refine (mul_le_mul_of_nonneg_right box w0).trans ?_
  rw [sum_mul]
  refine (sum_le_sum each).trans ?_
  rw [←sum_mul,←mul_sum,←Nat.cast_sum, mul_assoc (2:ℝ) (Y:ℝ) (v:ℝ),←Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (incidence T v Y yt)) (by norm_num)) D0

end Grid396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1.H1 := Grid396.bound
