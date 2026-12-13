import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1

-- Credit: @JinhyeokYun
/-!
Large binary exponents force arbitrarily many low dyadic rises.
First control upward paths with nonincreasing rank by a periodicity
argument modulo the least prime on a flat segment. Then an Euler gap
forces new path starts at bounded heights. Non-Mersenne roots spend a
low child or a 257 mark, while the Mersenne roots have geometric mass.
Finally count the starts on the truncated forest itself.
-/

namespace DyadicRise
open Finset

def Step (r b : ℕ → ℕ) (p q : ℕ) : Prop :=
  p < q ∧ q ≤ p * (p + 8) ∧ r q ≤ r p ∧
    (r q = r p → q + 1 = 2 ^ b (r p) * p)

lemma flat (c B : ℕ) :
    ∃ M : ℕ, ∀ S : Finset ℕ,
    (∀ q ∈ S, q.Prime ∧ q ≠ 2) →
    (∀ q ∈ S, B < q → ∃ p ∈ S, p < q ∧ q+1 = 2^c*p) → ∀ q ∈ S, q ≤ M := by
  have period (a : ℕ) (ha : a.Prime ∧ a ≠ 2) :
      ∃ i : ℕ, 0 < i ∧ (fun z : ZMod a => 2^c*z-1)^[i] 0 = 0 := by
    let : Fact a.Prime := ⟨ha.1⟩
    have h2 : (2 : ZMod a) ≠ 0 := by
      intro h
      have hd : a ∣ 2 := (ZMod.natCast_eq_zero_iff 2 a).mp (by simpa using h)
      exact ha.2 ((Nat.prime_dvd_prime_iff_eq ha.1 Nat.prime_two).mp hd)
    have hi : Function.Injective (fun z : ZMod a => 2^c*z-1) := by
      intro x y e
      exact mul_left_cancel₀ (pow_ne_zero c h2) (sub_left_inj.mp e)
    exact hi.mem_periodicPts 0
  refine ⟨B * (2^c)^(B.factorial), ?_⟩
  intro S hp next q hq
  have orbit (x : ℕ) (hx : x ∈ S) :
      ∃ a ∈ S, a ≤ B ∧ a ≤ x ∧ ∃ j : ℕ, j < a.factorial ∧
        x ≤ a * (2^c)^j ∧ (x : ZMod a) = (fun z : ZMod a => 2^c*z-1)^[j] 0 := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases small : x ≤ B
      · exact ⟨x,hx,small,le_rfl,0,Nat.factorial_pos x,by simp,by simp⟩
      obtain ⟨y,hy,yx,e⟩ := next x hx (by omega)
      obtain ⟨a,ha,ab,ay,j,hj,mj,zj⟩ := ih y yx hy
      have z : (x : ZMod a) = (fun z : ZMod a => 2^c*z-1)^[j+1] 0 := by
        rw [Function.iterate_succ_apply', ← zj]
        exact eq_sub_of_add_eq (by simpa using congrArg (Nat.cast : ℕ → ZMod a) e)
      refine ⟨a,ha,ab,by omega,j+1,?_,?_,z⟩
      · by_contra! h
        rw [show j+1 = a.factorial by omega] at z
        let : NeZero a := ⟨(hp a ha).1.ne_zero⟩
        have per : (0 : ZMod a) ∈ Function.periodicPts (fun z : ZMod a => 2^c*z-1) :=
          period a (hp a ha)
        have re := Function.isPeriodicPt_factorial_card_of_mem_periodicPts per
        rw [ZMod.card] at re
        have div : a ∣ x := (ZMod.natCast_eq_zero_iff x a).mp (z.trans re)
        have eq := (Nat.prime_dvd_prime_iff_eq (hp a ha).1 (hp x hx).1).mp div
        omega
      · rw [pow_succ, ← mul_assoc, mul_comm _ (2^c)]
        exact (show x ≤ 2^c*y by omega).trans (Nat.mul_le_mul_left _ mj)
  obtain ⟨a,ha,ab,_,j,hj,mj,_⟩ := orbit q hq
  exact mj.trans (Nat.mul_le_mul ab (Nat.pow_le_pow_right (by positivity)
    (hj.le.trans (Nat.factorial_le ab))))

theorem ranked (r b : ℕ → ℕ) (L B : ℕ) :
    ∃ M : ℕ, ∀ S : Finset ℕ,
    (∀ q ∈ S, q.Prime ∧ q ≠ 2) →
    (∀ q ∈ S, r q ≤ L) →
    (∀ q ∈ S, B < q → ∃ p ∈ S, Step r b p q) → ∀ q ∈ S, q ≤ M := by
  induction L generalizing B with
  | zero =>
    obtain ⟨M,hm⟩ := flat (b 0) B
    refine ⟨M, fun S hp hl hn => hm S hp ?_⟩
    intro q hq h
    obtain ⟨p,hp,lt,_,_,eq⟩ := hn q hq h
    have ep := Nat.eq_zero_of_le_zero (hl p hp)
    exact ⟨p,hp,lt, by simpa [ep] using eq ((Nat.eq_zero_of_le_zero (hl q hq)).trans ep.symm)⟩
  | succ L ih =>
    obtain ⟨M,hm⟩ := flat (b (L+1)) B
    obtain ⟨N,hn⟩ := ih (B+M*(M+8))
    refine ⟨M+N,?_⟩
    intro S hp hl next
    have top : ∀ q ∈ S, r q = L+1 → q ≤ M := by
      have aux := hm (S.filter fun x => r x = L+1) (fun x hx => hp x (mem_filter.mp hx).1)
      have close : ∀ q ∈ S.filter (fun x => r x = L+1), B < q →
          ∃ p ∈ S.filter (fun x => r x = L+1), p < q ∧ q+1 = 2^b (L+1)*p := by
        intro q hq big
        obtain ⟨sq,rq⟩ := mem_filter.mp hq
        obtain ⟨p,sp,lt,_,le,eq⟩ := next q sq big
        have rp : r p = L+1 := by have := hl p sp; omega
        exact ⟨p,mem_filter.mpr ⟨sp,rp⟩,lt,by simpa [rp] using eq (rq.trans rp.symm)⟩
      exact fun q sq rq => aux close q (mem_filter.mpr ⟨sq,rq⟩)
    have low := hn (S.filter fun x => r x ≤ L) (fun x hx => hp x (mem_filter.mp hx).1)
      (fun _ hx => (mem_filter.mp hx).2)
    have close : ∀ q ∈ S.filter (fun x => r x ≤ L), B+M*(M+8) < q →
        ∃ p ∈ S.filter (fun x => r x ≤ L), Step r b p q := by
      intro q hq big
      obtain ⟨p,sp,st⟩ := next q (mem_filter.mp hq).1 (by omega)
      refine ⟨p,mem_filter.mpr ⟨sp,?_⟩,st⟩
      by_contra! h
      have pm := top p sp (by have := hl p sp; omega)
      have qm := st.2.1.trans (Nat.mul_le_mul pm (Nat.add_le_add_right pm 8))
      omega
    intro q sq
    by_cases rq : r q ≤ L
    · have := low close q (mem_filter.mpr ⟨sq,rq⟩)
      omega
    · have := top q sq (by have := hl q sq; omega)
      omega

end DyadicRise

namespace DyadicRise
open Finset Classical

def V (p : ℕ) := (p+1).factorization 2
def score (p : ℕ) := if 5 ≤ V p then V p else 4 - p%5
def code (s : ℕ) := if 5 ≤ s then s else if s = 3 then 1 else 3

def Event (T : Finset ℕ) (q : ℕ) : Prop :=
  ∃ v : ℕ, 5 ≤ v ∧ (q+1 = 2^v ∨ ∃ p ∈ T, q+1 = 2^v*p ∧ V p < v)

def Bad (q : ℕ) : Prop := 4 ∣ q+1 ∧ ¬Odd (V q)

def Anchor (T : Finset ℕ) (q : ℕ) : Prop := ¬ ∃ p ∈ T, Step score code p q

lemma shape {p q v : ℕ} (hp : p.Prime ∧ p ≠ 2) (hv : 1 ≤ v)
    (form : q+1=2^v*p) (nb : ¬Bad q)
    (gp : 1 ≤ p%5 ∧ p%5 ≤ 3) (gq : 1 ≤ q%5 ∧ q%5 ≤ 3)
    (drop : 5 ≤ v → v ≤ V p) : Step score code p q := by
  have nv : V q = v := by
    have h2 : ¬2 ∣ p := fun h =>
      hp.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.1).mp h).symm
    unfold V
    rw [form,Nat.factorization_mul (by positivity) hp.1.ne_zero,Finsupp.add_apply,
      Nat.prime_two.factorization_pow,Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2, add_zero]
  have lt : p < q := by
    have h := Nat.mul_le_mul_right p (Nat.pow_le_pow_right (by decide : 0 < 2) hv)
    have := hp.1.two_le
    norm_num at h
    omega
  have odd : Odd v := by
    by_cases h : v = 1
    · rw [h]; exact odd_one
    have wide : 4 ∣ q+1 := by
      rw [form]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 2 ≤ v)) _
    exact by rw [← nv]; exact by_contra fun h => nb ⟨wide,h⟩
  have le : q ≤ p*(p+8) := by
    have pw : 2^v ≤ p+8 := by
      by_cases high : 5 ≤ v
      · have h : 2^V p ∣ p+1 := Nat.ordProj_dvd _ _
        have h' := (Nat.pow_le_pow_right (by decide : 0 < 2) (drop high)).trans
          (Nat.le_of_dvd (Nat.succ_pos p) h)
        omega
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show v ≤ 3 by
        obtain ⟨i,hi⟩ := odd
        omega)
      norm_num at h
      omega
    rw [mul_comm]
    exact (Nat.le_succ _).trans (form.le.trans (Nat.mul_le_mul_right p pw))
  refine ⟨lt,le,?_⟩
  unfold score
  rw [nv]
  by_cases high : 5 ≤ v
  · have pv := drop high
    simp only [if_pos high,if_pos (show 5 ≤ V p by omega)]
    exact ⟨pv,fun eq => by rw [← eq];simpa [code,high] using form⟩
  rw [if_neg high]
  by_cases ph : 5 ≤ V p
  · rw [if_pos ph]
    exact ⟨by omega,by intro; omega⟩
  rw [if_neg ph]
  have vv : v = 1 ∨ v = 3 := by obtain ⟨i,hi⟩ := odd;omega
  have el : 4 - q%5 ≤ 4 - p%5 := by
    obtain ⟨l,u⟩ := gp
    rcases vv with h|h <;> rw [h] at form <;> norm_num at form <;>
      interval_cases i : p%5 <;> omega
  refine ⟨el,?_⟩
  intro eq
  have fixed : code (4 - p%5) = v := by
    unfold code
    rcases vv with h|h <;> rw [h] at form ⊢ <;> norm_num at form <;> split_ifs <;> omega
  rwa [fixed]

theorem leaf {T : Finset ℕ}
    (closed : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ T, q ∣ p+1 → q ∈ T)
    {p : ℕ} (hp : p ∈ T) (hl : ∀ q ∈ T, ¬ q ∣ p+1) (hm : ¬257 ∣ p+1) :
    ∃ k : ℕ, p+1 = 2^k := by
  obtain ⟨k,u,hu,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.succ_ne_zero p) 2 (by decide)
  change p+1 = 2^k*u at h
  by_cases one : u = 1
  · exact ⟨k,by simpa [one] using h⟩
  obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd one
  have dq : q ∣ p+1 := by rw [h]; exact dvd_mul_of_dvd_right d _
  exact False.elim (hl q (closed q hq (fun e => hu (e ▸ d)) (fun e => hm (e ▸ dq)) p hp dq) dq)

lemma slot {T : Finset ℕ}
    (owner : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, q ∣ p+1 → q ∣ r+1 → p=r) (q : ℕ) :
    ∃ r : ℕ, ∀ p ∈ T, q ∈ T → q ∣ p+1 → p=r := by
  by_cases ex : q ∈ T ∧ ∃ r ∈ T, q ∣ r+1
  · obtain ⟨hq,r,hr,d⟩ := ex
    exact ⟨r,fun p hp _ hd => owner q hq p hp r hr hd d⟩
  exact ⟨0,fun p hp hq hd => (ex ⟨hq,p,hp,hd⟩).elim⟩

end DyadicRise

namespace DyadicRise
open Finset Classical

lemma count {U : Finset ℕ} {E W : ℕ}
    (pr : ∀ p ∈ U, p.Prime ∧ p ≠ 2)
    (closed : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ U, q ∣ p+1 → q ∈ U)
    (owner : ∀ q ∈ U, ∀ p ∈ U, ∀ r ∈ U, q ∣ p+1 → q ∣ r+1 → p=r)
    (marked : (U.filter fun p => 257 ∣ p+1).card ≤ E)
    (bases : (U.filter fun p => ¬ ∃ q ∈ U, ∃ v ≥ 1, p + 1 = 2 ^ v * q).card +
      (U.filter fun q => ∀ p ∈ U, ¬ q ∣ p + 1).card ≤
      2 * (U.filter fun p => ∀ q ∈ U, ¬ q ∣ p + 1).card +
      (U.filter fun p => 257 ∣ p + 1).card)
    (bad : (U.filter Bad).card ≤ E+3)
    (cap : (U.filter (Event U)).card ≤ W) :
    (U.filter (Anchor U)).card ≤ 3*W + 4*E + 40 := by
  let A := U.filter fun p => ¬ ∃ q ∈ U, ∃ v ≥ 1, p+1=2^v*q
  let L := U.filter fun p => ∀ q ∈ U, ¬q ∣ p+1
  let M := U.filter fun p => 257 ∣ p+1
  let Wt := U.filter (Event U)
  have leaves : L ⊆ range 16 ∪ (M ∪ Wt) := by
    intro p hp
    obtain ⟨hu,nd⟩ := mem_filter.mp hp
    by_cases h : 257 ∣ p+1
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hu,h⟩))
    obtain ⟨k,hk⟩ := leaf closed hu nd h
    by_cases hi : 5 ≤ k
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hu,k,hi,Or.inl hk⟩))
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 4 by omega)
    norm_num at le
    exact mem_union_left _ (mem_range.mpr (by omega))
  obtain ⟨a,ha⟩ := slot owner 5
  obtain ⟨b,hb⟩ := slot owner a
  let Z : Finset ℕ := {5,a,b}
  have normal (p : ℕ) (hp : p ∈ U) (h5 : p ≠ 5) (hn : p ≠ a) : 1 ≤ p%5 ∧ p%5 ≤ 3 := by
    have h : ¬5 ∣ p := fun h => h5
      ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) (pr p hp).1).mp h).symm
    have h' : ¬5 ∣ p+1 := fun h => hn (ha p hp
      (closed 5 (by decide) (by decide) (by decide) p hp h) h)
    omega
  have basic : U.filter (Anchor U) ⊆ (A ∪ Wt) ∪ (U.filter Bad ∪ Z) := by
    intro q hq
    obtain ⟨uq,anchor⟩ := mem_filter.mp hq
    by_contra absent
    simp only [mem_union, not_or] at absent
    obtain ⟨⟨na,nw⟩,nb,nz⟩ := absent
    have g : ∃ p ∈ U, ∃ v ≥ 1, q+1=2^v*p := by_contra
      fun h => na (mem_filter.mpr ⟨uq,h⟩)
    obtain ⟨p,up,v,hv,e⟩ := g
    have dv : p ∣ q+1 := by rw [e]; exact dvd_mul_left _ _
    simp only [Z,mem_insert,mem_singleton,not_or] at nz
    have h5 : p ≠ 5 := by
      intro eq
      subst p
      exact nz.2.1 (ha q uq up dv)
    have hn : p ≠ a := by
      intro eq
      subst p
      exact nz.2.2 (hb q uq up dv)
    apply anchor
    refine ⟨p,up,shape (pr p up) hv e (fun h => nb (mem_filter.mpr ⟨uq,h⟩))
      (normal p up h5 hn) (normal q uq nz.1 nz.2.1) ?_⟩
    intro high
    exact le_of_not_gt (fun h => nw (mem_filter.mpr ⟨uq,v,high,Or.inr ⟨p,up,e,h⟩⟩))
  have z : Z.card ≤ 3 := by
    unfold Z
    exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)))
  have la := (card_le_card leaves).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_range _).le (card_union_le M Wt)))
  have c := (card_le_card basic).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le A Wt) (card_union_le (U.filter Bad) Z)))
  change A.card + _ ≤ 2*L.card + M.card at bases
  change M.card ≤ E at marked
  change Wt.card ≤ W at cap
  omega

end DyadicRise

namespace DyadicRise
open Finset Classical

def Mersenne (p : ℕ) := ∃ k : ℕ, p+1 = 2^k
def Paid (S : Finset ℕ) (p : ℕ) := (∀ q ∈ S, ¬q ∣ p+1) ∧ ¬Mersenne p

lemma geometric {S : Finset ℕ} {X : ℕ} (hx : 0 < X)
    (big : ∀ p ∈ S, X < p) (pure : ∀ p ∈ S, Mersenne p) :
    (∑ p ∈ S, 1 / (p:ℚ)) ≤ 2/(X:ℚ) := by
  induction S using Finset.induction_on_min generalizing X with
  | empty => simp; positivity
  | insert a S least ih =>
    have xa := big a (mem_insert_self ..)
    obtain ⟨k,ak⟩ := pure a (mem_insert_self ..)
    have high (p : ℕ) (hp : p ∈ S) : 2*a < p := by
      obtain ⟨i,pi⟩ := pure p (mem_insert_of_mem hp)
      have ap := least p hp
      have lt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (show 2^k < 2^i by omega)
      have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ i by omega)
      rw [pow_succ] at le
      omega
    have t := ih (by omega : 0 < 2*a) high (fun p hp => pure p (mem_insert_of_mem hp))
    rw [sum_insert (fun h => (lt_irrefl a) (least a h))]
    have x : (0:ℚ)<X := by exact_mod_cast hx
    have ax : (X:ℚ) < a := by exact_mod_cast xa
    have ap := x.trans ax
    push_cast at t
    calc
      _ ≤ 1/(a:ℚ) + 2/(2*a) := by gcongr
      _ = 2/(a:ℚ) := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) x ax.le

lemma mass {S : Finset ℕ} {X w : ℕ}
    (hx : 0 < X) (pr : ∀ p ∈ S, Nat.Prime p)
    (big : ∀ p ∈ S, X < p) (odd : ∀ p ∈ S, p ≠ 2)
    (owner : ∀ q ∈ S, ∀ p ∈ S, ∀ r ∈ S, q ∣ p+1 → q ∣ r+1 → p=r)
    (count : (S.filter (Paid S)).card ≤ w) :
    (∑ p ∈ S, 1 / (p:ℚ)) ≤ 3*((w+2:ℕ):ℚ)/X := by
  let child := fun q : ℕ => ∃ p ∈ S, p ∣ q+1
  let T := S.filter child
  let L := S.filter fun q => ¬child q
  have x : (0:ℚ) < X := by exact_mod_cast hx
  have small : ∑ q ∈ L, 1 / (q:ℚ) ≤ ((w:ℚ)+2)/X := by
    let U := L.filter Mersenne
    let P := L.filter fun q => ¬Mersenne q
    have cp : P.card ≤ w := by
      apply le_trans (card_le_card ?_) count
      intro q hq
      obtain ⟨h,nq⟩ := mem_filter.mp hq
      obtain ⟨sq,h⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨sq,fun p hp d => h ⟨p,hp,d⟩,nq⟩
    have mu : ∑ q ∈ U, 1 / (q:ℚ) ≤ 2/X :=
      geometric hx (fun p hp => big p (mem_filter.mp (mem_filter.mp hp).1).1)
        (fun p hp => (mem_filter.mp hp).2)
    have mp : ∑ q ∈ P, 1 / (q:ℚ) ≤ (w:ℚ)/X := by
      calc
        _ ≤ ∑ _q ∈ P, 1 / (X:ℚ) := sum_le_sum fun q hq =>
          div_le_div_of_nonneg_left (by norm_num) x
            (by exact_mod_cast (big q (mem_filter.mp (mem_filter.mp hq).1).1).le)
        _ = (P.card:ℚ)/X := by rw [sum_const,nsmul_eq_mul]; ring
        _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast cp) x.le
    rw [← sum_filter_add_sum_filter_not L Mersenne,add_div,add_comm ((w:ℚ)/X)]
    exact add_le_add mu mp
  have choices (q : ℕ) (h : q ∈ T) : ∃ p ∈ S, p ∣ q+1 := (mem_filter.mp h).2
  choose! f de using choices
  have inj : Set.InjOn f T := by
    intro p hp q hq e
    exact owner (f p) (de p hp).1 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
      (de p hp).2 (e.symm ▸ (de q hq).2)
  have part : (∑ q ∈ T, 1 / (q:ℚ)) ≤ (2/3:ℚ)*∑ p ∈ S, 1 / (p:ℚ) := by
    calc
      _ ≤ ∑ q ∈ T, (2/3:ℚ) * (1 / (f q:ℚ)) := sum_le_sum fun q hq => by
        have hp := (pr _ (de q hq).1).two_le
        have he := (de q hq).2
        have pq := big _ (mem_filter.mp hq).1
        have hlow : 2*f q ≤ q+1 := by
          by_cases h : f q = q+1
          · have h2 := pr (f q) (de q hq).1
            have h3 := pr q (mem_filter.mp hq).1
            obtain ⟨k,e⟩ := h3.odd_of_ne_two (odd _ (mem_filter.mp hq).1)
            have even : 2 ∣ f q := by omega
            exact False.elim (odd _ (de q hq).1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two h2).mp even).symm)
          obtain ⟨j,hj⟩ := he
          have hj2 : 2 ≤ j := by
            by_contra! h'
            have jj : j = 0 ∨ j = 1 := by omega
            rcases jj with jj|jj <;> rw [jj] at hj <;> simp at hj
            exact h hj.symm
          rw [hj,mul_comm]
          exact Nat.mul_le_mul_left _ hj2
        have u : (0:ℚ) < q := by exact_mod_cast (show 0 < q by omega)
        have v : (0:ℚ) < f q := by exact_mod_cast (show 0 < f q by omega)
        have c : 3*(f q:ℚ) ≤ 2*q := by exact_mod_cast (show 3*f q ≤ 2*q by omega)
        field_simp
        linarith
      _ = (2/3:ℚ)*∑ p ∈ T.image f, 1 / (p:ℚ) := by rw [← mul_sum, sum_image inj]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
          exact (de q hq).1
        · intros; positivity
  have e : (∑ q ∈ T, 1 / (q:ℚ)) + (∑ q ∈ L, 1 / (q:ℚ)) =
      ∑ q ∈ S, 1 / (q:ℚ) := sum_filter_add_sum_filter_not S child _
  push_cast
  rw [mul_div_assoc]
  linarith

private theorem loss (S : Finset ℕ) (pr : ∀ p ∈ S, 0 < p) :
    (∏ p ∈ S, ((p:ℚ)+1)) ≤ (∏ p ∈ S, (p:ℚ)) +
      (∏ p ∈ S, ((p:ℚ)+1)) * ∑ p ∈ S, 1 / (p:ℚ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have u : (0:ℚ)<p := by exact_mod_cast pr p (mem_insert_self ..)
    have b := mul_le_mul_of_nonneg_left
      (ih (fun q hq => pr q (mem_insert_of_mem hq))) u.le
    rw [prod_insert hp,prod_insert hp,sum_insert hp]
    have c : (p:ℚ)*(1 / (p:ℚ)) = 1 := by field_simp
    have f : 0 ≤ (∏ p ∈ S, ((p:ℚ)+1)) * (1 / (p:ℚ)) := by positivity
    have g : 0 ≤ (∏ p ∈ S, ((p:ℚ)+1)) * ∑ q ∈ S, 1 / (q:ℚ) := by positivity
    nlinarith only [b,f,g,congrArg (fun z => (∏ p ∈ S, ((p:ℚ)+1))*z) c]

theorem reach {S : Finset ℕ} {X w t c d : ℕ}
    (hx : 0 < X) (ht : X ≤ t) (hc : 0 < c) (pr : ∀ p ∈ S, Nat.Prime p)
    (count : (∑ p ∈ S, 1 / (p:ℚ)) ≤ 3*(w:ℚ)/X)
    (eqn : (t+1)*c*(∏ q ∈ S, (q+1)) = t*d*(∏ q ∈ S, q)) :
    X ≤ (1+3*w)*d := by
  have cd : c < d := by
    by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left t bad)
      (show (∏ q ∈ S, q) ≤ ∏ q ∈ S, (q+1) from prod_le_prod' (fun q _ => Nat.le_succ q))
    have p : 0 < ∏ q ∈ S, (q+1) := prod_pos (fun q _ => Nat.succ_pos _)
    exact not_lt_of_ge (eqn.le.trans h)
      (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self t) hc) p)
  let N := ∏ p ∈ S, ((p:ℚ)+1)
  let P := ∏ p ∈ S, (p:ℚ)
  have n : 0 < N := by unfold N; positivity
  have x : (0:ℚ)<X := by exact_mod_cast hx
  have h : (X:ℚ) ≤ t := by exact_mod_cast ht
  have r : (c:ℚ)+1 ≤ d := by exact_mod_cast cd
  have e : ((t:ℚ)+1)*c*N = (t:ℚ)*d*P := by
    unfold N P
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_prod] using
      congrArg (Nat.cast : ℕ → ℚ) eqn
  have b : N ≤ P + N*(3*w/X) := by
    exact (loss S (fun q hq => (pr q hq).pos)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left count n.le) _)
  have g : N*X ≤ P*X+N*(3*w) := by
    field_simp at b
    nlinarith only [b]
  have result : (X:ℚ) ≤ (1+3*w)*d := by
    apply le_of_mul_le_mul_left _ (show (0:ℚ) < ((t:ℚ)+1)*N by positivity)
    have b₁ := mul_le_mul_of_nonneg_left g (show 0 ≤ (t:ℚ)*d by positivity)
    have b₂ := mul_le_mul_of_nonneg_left h (show 0 ≤ (d:ℚ)*N by positivity)
    have b₃ := mul_le_mul_of_nonneg_right r (show 0 ≤ ((t:ℚ)+1)*N*X by positivity)
    nlinarith only [b₁,b₂,b₃,congrArg (fun z => z*(X:ℚ)) e,
      show (0:ℚ) ≤ (w:ℚ)*d*N by positivity,show (0:ℚ) ≤ (d:ℚ)*N by positivity]
  exact_mod_cast result


end DyadicRise



namespace DyadicRise
open Finset Classical

theorem force (D E k : ℕ) :
    ∃ X : ℕ, ∀ (t C : ℕ) (S : Finset ℕ), X ≤ t → 0 < C →
      (∀ p ∈ S, Nat.Prime p ∧ p ≠ 2) →
      (∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ S, q ∣ p+1 → q ∈ S) →
      (∀ q ∈ S, ∀ p ∈ S, ∀ r ∈ S, q ∣ p+1 → q ∣ r+1 → p=r) →
      (S.filter fun q => 257 ∣ q+1).card ≤ E →
      (t+1)*C*(∏ p ∈ S, (p+1)) = t*D*(∏ p ∈ S, p) →
      k ≤ ((S.filter (Anchor S)).filter (fun p => p ≤ X)).card := by
  induction k with
  | zero => exact ⟨1,fun _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨B,old⟩ := ih
    let L := (range (B+1)).sup score
    obtain ⟨N,bound⟩ := ranked score code L B
    let M := N+1
    let w := E+(M+1)+2
    let X := B+(1+3*w)*(D*M^(M+1))+1
    have bx : B < X := by unfold X;omega
    have m : 0 < M := by unfold M;omega
    refine ⟨X,?_⟩
    intro t C S ht hc pr closed owner marked eq
    by_contra! bad
    have small := old t C S (by omega) hc pr closed owner marked eq
    have sb : (S.filter (Anchor S)).filter (fun p => p ≤ B) ⊆
        (S.filter (Anchor S)).filter (fun p => p ≤ X) :=
      fun p h => mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.trans bx.le⟩
    have same := eq_of_subset_of_card_le sb (by omega)
    let U := S.filter (fun p => p ≤ X)
    let R := S \ U
    have sub : U ⊆ S := filter_subset _ _
    have next (q : ℕ) (hq : q ∈ U) (high : B < q) : ∃ p ∈ U, Step score code p q := by
      by_cases a : Anchor S q
      · have h : q ∈ (S.filter (Anchor S)).filter (fun p => p ≤ B) := by
          rw [same]
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨sub hq,a⟩,(mem_filter.mp hq).2⟩
        exact False.elim (high.not_ge (mem_filter.mp h).2)
      obtain ⟨p,hp,st⟩ := not_not.mp a
      exact ⟨p,mem_filter.mpr ⟨hp,st.1.le.trans (mem_filter.mp hq).2⟩,st⟩
    have rank (q : ℕ) : q ∈ U → score q ≤ L := by
      induction q using Nat.strong_induction_on with
      | h q ih =>
        intro hq
        by_cases h : q ≤ B
        · exact Finset.le_sup (f:=score) (mem_range.mpr (Nat.lt_succ_of_le h))
        obtain ⟨p,hp,st⟩ := next q hq (by omega)
        exact st.2.2.1.trans (ih p st.1 hp)
    have lo (p : ℕ) (hp : p ∈ U) : p ≤ M := (bound U (fun q hq => pr q (sub hq))
      rank next p hp).trans (Nat.le_succ _)
    have high (p : ℕ) (hp : p ∈ R) : X < p := by
      obtain ⟨sp,nu⟩ := mem_sdiff.mp hp
      exact not_le.mp (fun h => nu (mem_filter.mpr ⟨sp,h⟩))
    have subR : R ⊆ S := sdiff_subset
    have c : U.card ≤ M+1 := by
      rw [← card_range (M+1)]
      exact card_le_card (show U ⊆ range (M+1) from fun p hp =>
        mem_range.mpr (Nat.lt_succ_of_le (lo p hp)))
    choose f hf using slot owner
    have few : R.filter (Paid R) ⊆ (S.filter fun p => 257 ∣ p+1) ∪ U.image f := by
      intro q hq
      obtain ⟨hr,hl,np⟩ := mem_filter.mp hq
      have sq := subR hr
      by_cases mark : 257 ∣ q+1
      · exact mem_union_left _ (mem_filter.mpr ⟨sq,mark⟩)
      apply mem_union_right
      by_contra out
      apply np
      refine leaf closed sq ?_ mark
      intro p hp d
      by_cases u : p ∈ U
      · exact out (mem_image.mpr ⟨p,u,(hf p q sq hp d).symm⟩)
      exact hl p (mem_sdiff.mpr ⟨hp,u⟩) d
    have cnt : (R.filter (Paid R)).card ≤ E+(M+1) :=
      (card_le_card few).trans ((card_union_le _ _).trans
        (Nat.add_le_add marked (card_image_le.trans c)))
    have tail : (t+1)*(C*∏ p ∈ U, (p+1))*(∏ p ∈ R, (p+1)) =
        t*(D*∏ p ∈ U, p)*(∏ p ∈ R, p) := by
      rw [← prod_sdiff sub (f := fun q => q+1), ← prod_sdiff sub (f := fun q => q)] at eq
      unfold R
      linear_combination (norm := ring) eq
    have hx : 0 < X := by omega
    have tmp := mass hx (fun p hp => (pr p (subR hp)).1) high
      (fun p hp => (pr p (subR hp)).2)
      (fun q hq p hp r hr => owner q (subR hq) p (subR hp) r (subR hr)) cnt
    have h := reach hx ht (Nat.mul_pos hc (prod_pos (fun q _ => Nat.succ_pos q)))
      (fun p hp => (pr p (subR hp)).1) tmp tail
    have u : (∏ p ∈ U, p) ≤ M^(M+1) := by
      apply le_trans _ (Nat.pow_le_pow_right m c)
      rw [← prod_const]
      exact prod_le_prod' lo
    exact not_le_of_gt (show (1+3*w)*(D*M^(M+1)) < X by unfold X; omega)
      (h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ u)))

end DyadicRise

namespace Fibre257
open Finset

private theorem shorten {a e b E K : ℕ} (pos : 0 < K) (cost : K ≤ 2^b)
    (paid : K ∣ 2^(a+1)*257^e) (he : e ≤ E) : K ∣ 2^b*257^E := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hpk
  by_cases h : p = 2
  · subst p
    have le := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.le_of_dvd pos hpk).trans cost)
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ le) _
  have cop : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr
    (fun hd => h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))
  have lifted := ((cop.pow_left k).pow_right (a+1)).dvd_of_dvd_mul_left (hpk.trans paid)
  exact dvd_mul_of_dvd_right (lifted.trans (pow_dvd_pow _ he)) _

private theorem subset_ratio {a e : ℕ} {P T : Finset ℕ}
    (prime : ∀ p ∈ P, Nat.Prime p) (sub : T ⊆ P)
    (bal : (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*257^e*(∏ p ∈ P,p)) :
    (∏ p ∈ T, (p+1)) ≤ 2*(∏ p ∈ T,p) := by
  have pn : 0 < ∏ p ∈ P \ T, p :=
    prod_pos fun p hp => (prime p (mem_sdiff.mp hp).1).pos
  have h : (∏ p ∈ P \ T, p) ≤ ∏ p ∈ P \ T, (p+1) :=
    prod_le_prod' fun p _ => Nat.le_succ _
  rw [← prod_sdiff sub (f := fun p => p+1), ← prod_sdiff sub (f := fun p => p),
    pow_succ (2:ℕ) a] at bal
  apply le_of_mul_le_mul_left _ (show 0 < 2^a*257^e*(∏ p ∈ P \ T, p) from by positivity)
  calc
    _ ≤ (2^a+1)*(1+257^e)*((∏ p ∈ P \ T, (p+1))*(∏ p ∈ T, (p+1))) := by
      rw [mul_assoc (2^a*257^e)]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (Nat.mul_le_mul_right _ h)
    _ = _ := by rw [bal]; ring

theorem balance {a e E b F : ℕ} {P T : Finset ℕ}
    (prime : ∀ p ∈ P, Nat.Prime p) (sub : T ⊆ P)
    (bal : (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*257^e*(∏ p ∈ P,p))
    (he : e ≤ E) (seed : 257*F = 2^b+1) (dv : F ∣ 2^a+1)
    (cover : ∀ q ∈ T, q ∣ F ∨ ∃ p ∈ T, q ∣ p+1)
    (closed : ∀ q ∈ P, q ∣ F ∨ (∃ p ∈ T, q ∣ p+1) → q ∈ T) :
    ∃ C : ℕ, 0 < C ∧ (2^b+1)*C*(∏ p ∈ T, (p+1)) =
      2^b * 257^(E+1)*(∏ p ∈ T,p) := by
  let Y := F*(∏ p ∈ T, (p+1))
  have fp : 0 < F := by
    by_contra! bad
    rw [show F = 0 by omega,mul_zero] at seed
    exact Nat.succ_ne_zero _ seed.symm
  have yp : 0 < Y := Nat.mul_pos fp (prod_pos fun _ _ => Nat.succ_pos _)
  have tp : 0 < ∏ p ∈ T,p := prod_pos fun p hp => (prime p (sub hp)).pos
  have subset : T ⊆ Y.primeFactors := by
    intro q hq
    refine Nat.mem_primeFactors.mpr ⟨prime q (sub hq), ?_, yp.ne'⟩
    rcases cover q hq with hd|⟨p,hp,hd⟩
    · exact dvd_mul_of_dvd_left hd _
    · exact dvd_mul_of_dvd_right (hd.trans (dvd_prod_of_mem (fun p => p+1) hp)) _
  have d : (∏ p ∈ T,p) ∣ Y := (prod_dvd_prod_of_subset _ _ (fun p => p) subset).trans
    Y.prod_primeFactors_dvd
  obtain ⟨K,hK⟩ := d
  have kp : 0 < K := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at hK; omega)
  have low : K ≤ 2^b := by
    apply le_of_mul_le_mul_left _ tp
    rw [← hK]
    exact (Nat.mul_le_mul_left F (subset_ratio prime sub bal)).trans (by
      rw [← mul_assoc, mul_comm (F*2)]
      exact Nat.mul_le_mul_left _ (by nlinarith only [seed,fp]))
  have paid : K ∣ 2^(a+1)*257^e*(∏ p ∈ P \ T,p) := by
    apply Nat.dvd_of_mul_dvd_mul_left tp
    rw [← hK,mul_left_comm, mul_comm (∏ p ∈ T,p), prod_sdiff sub, ← bal]
    exact mul_dvd_mul (dvd_mul_of_dvd_left dv _) (prod_dvd_prod_of_subset _ _ _ sub)
  have cop : Nat.Coprime K (∏ p ∈ P \ T,p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨mem,out⟩ := mem_sdiff.mp hq
    apply ((prime q mem).coprime_iff_not_dvd.mpr _).symm
    intro hd
    have qy : q ∣ Y := by rw [hK]; exact dvd_mul_of_dvd_right hd _
    apply out (closed q mem ?_)
    rcases (prime q mem).dvd_mul.mp qy with h|h
    · exact Or.inl h
    · exact Or.inr (((prime q mem).prime.dvd_finsetProd_iff (fun p => p+1)).mp h)
  have short := shorten kp low (cop.dvd_of_dvd_mul_right paid) he
  obtain ⟨C,hC⟩ := short
  have cp : 0 < C := Nat.pos_of_ne_zero (fun e => by
    rw [e,mul_zero] at hC
    exact (by positivity : 0 < 2^b*257^E).ne' hC)
  refine ⟨C,cp,?_⟩
  calc
    _ = 257*Y*C := by unfold Y; rw [← seed]; ring
    _ = 257*(∏ p ∈ T,p)*(K*C) := by rw [hK]; ring
    _ = _ := by rw [← hC,pow_succ 257 E]; ring

end Fibre257

namespace Fibre257
open Finset Classical

theorem mark_count {a e : ℕ} {P T : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 257) (sub : T ⊆ P)
    (bal : (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*257^e*(∏ p ∈ P,p)) :
    (T.filter fun p => 257 ∣ p + 1).card ≤ e := by
  let M := T.filter fun p => 257 ∣ p+1
  have h : M ⊆ P := (filter_subset _ _).trans sub
  have pm : (257:ℕ)^M.card ∣ ∏ p ∈ P, (p+1) := by
    rw [← prod_const]
    exact (prod_dvd_prod_of_dvd (s:=M) (fun _ => 257) (fun p => p+1)
      (fun _ hp => (mem_filter.mp hp).2)).trans (prod_dvd_prod_of_subset _ _ _ h)
  have dvd : (257:ℕ)^M.card ∣ 2^(a+1)*257^e*(∏ p ∈ P,p) :=
    bal ▸ dvd_mul_of_dvd_right pm ((2^a+1)*(1+257^e))
  have hz : Nat.Prime 257 := by norm_num
  have odd : Nat.Coprime 257 2 := by decide
  have cop : Nat.Coprime 257 (∏ p ∈ P,p) := by
    apply Nat.coprime_prod_right_iff.mpr
    exact fun p hp => hz.coprime_iff_not_dvd.mpr (fun hd =>
      (hP p hp).2.2 ((Nat.prime_dvd_prime_iff_eq hz (hP p hp).1).mp hd).symm)
  have k := (cop.pow_left M.card).dvd_of_dvd_mul_right dvd
  have stop := ((odd.pow_left M.card).pow_right (a+1)).dvd_of_dvd_mul_left k
  exact (Nat.pow_dvd_pow_iff_le_right hz.one_lt).mp stop

theorem forest {F : ℕ} {P : Finset ℕ}
    (T : Finset ℕ)
    (eq : T = P.filter fun p => ∃ r ∈ P, r ∣ F ∧
      Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x+1) r p) :
    (∀ q ∈ T, q ∣ F ∨ ∃ p ∈ T, q ∣ p+1) ∧
    (∀ q ∈ P, q ∣ F ∨ (∃ p ∈ T, q ∣ p+1) → q ∈ T) := by
  subst T
  constructor
  · intro q hq
    obtain ⟨_,r,rp,rd,path⟩ := mem_filter.mp hq
    cases path with
    | refl => exact Or.inl rd
    | @tail p _ prev edge =>
      exact Or.inr ⟨p,mem_filter.mpr ⟨edge.1,r,rp,rd,prev⟩,edge.2.2⟩
  · intro q hq hd
    rcases hd with h|⟨p,hp,he⟩
    · exact mem_filter.mpr ⟨hq,q,hq,h,Relation.ReflTransGen.refl⟩
    obtain ⟨pp,r,rp,rd,path⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hq,r,rp,rd,path.tail ⟨pp,hq,he⟩⟩

theorem seed {a l : ℕ} (ha : a%16 = 8) (hd : l ∣ a/8) :
    257*((2^(8*l)+1)/257) = 2^(8*l)+1 ∧ ((2^(8*l)+1)/257) ∣ 2^a+1 := by
  obtain ⟨k,hk⟩ := hd
  have odd : Odd (l*k) := ⟨a/16,by omega⟩
  obtain ⟨ol,ok⟩ := Nat.odd_mul.mp odd
  have one : 257 ∣ 2^(8*l)+1 := by
    rw [show (257 : ℕ) = 2^8+1 by decide, pow_mul (2:ℕ) 8 l]
    simpa only [one_pow] using ol.nat_add_dvd_pow_add_pow (2^8) 1
  refine ⟨Nat.mul_div_cancel' one,(Nat.div_dvd_of_dvd one).trans ?_⟩
  have split : a = 8*l*k := by rw [mul_assoc]; omega
  rw [split, pow_mul (2:ℕ) (8*l) k]
  simpa only [one_pow] using ok.nat_add_dvd_pow_add_pow (2^(8*l)) 1

end Fibre257

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3
  (supply_local generalized_chain_base_count wide_count_odd)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1.H1 := by
  classical
  intro E W
  let k := 3*W + 4*E + 40
  obtain ⟨X,force⟩ := DyadicRise.force (257^(E+1)) E (k+1)
  refine ⟨X,?_⟩
  intro a e l ha he hl large P hP bal
  let F := (2^(8*l)+1)/257
  let T := P.filter fun p => ∃ r ∈ P, r ∣ F ∧
    Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x+1) r p
  let U := T.filter fun q => q ≤ X
  change W < (T.filter fun q => q ≤ X ∧ DyadicRise.Event T q).card
  by_contra! few
  obtain ⟨supply,owner,square⟩ := supply_local hP bal
  obtain ⟨origin,closure⟩ := Fibre257.forest (F:=F) (P:=P) T rfl
  have sub : T ⊆ P := filter_subset _ _
  have subU : U ⊆ T := filter_subset _ _
  have pr : ∀ p ∈ T, Nat.Prime p ∧ p ≠ 2 := fun p hp =>
    ⟨(hP p (sub hp)).1,(hP p (sub hp)).2.1⟩
  have closed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ T, q ∣ p+1 → q ∈ T :=
    fun q hq h2 h257 p hp hd =>
      closure q (supply q hq h2 h257 p (sub hp) hd) (Or.inr ⟨p,hp,hd⟩)
  obtain ⟨seed,dv⟩ := Fibre257.seed ha hl
  obtain ⟨C,hC,eqn⟩ := Fibre257.balance (fun p hp => (hP p hp).1) sub bal he
    seed dv origin closure
  have high : X ≤ 2^(8*l) := le_trans (by omega : X ≤ 8*l) (8*l).lt_two_pow_self.le
  have many := force _ C T high hC pr closed
    (fun q hq p hp r hr => owner q (sub hq) p (sub hp) r (sub hr))
    ((Fibre257.mark_count hP sub bal).trans he) eqn
  have pu := subU.trans sub
  have prU : ∀ p ∈ U, p.Prime ∧ p ≠ 2 := fun p hp => pr p (subU hp)
  have owns : ∀ q ∈ U, ∀ p ∈ U, ∀ r ∈ U, q ∣ p+1 → q ∣ r+1 → p=r :=
    fun q hq p hp r hr => owner q (pu hq) p (pu hp) r (pu hr)
  have cls : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ U, q ∣ p+1 → q ∈ U := by
    intro q hq h2 h257 p hp hd
    have le := Nat.le_of_dvd (Nat.succ_pos _) hd
    obtain ⟨i,hi⟩ := hq.odd_of_ne_two h2
    obtain ⟨j,hj⟩ := (prU p hp).1.odd_of_ne_two (prU p hp).2
    exact mem_filter.mpr ⟨closed q hq h2 h257 p (subU hp) hd,
      (show q ≤ p by omega).trans (mem_filter.mp hp).2⟩
  have bases := generalized_chain_base_count prU cls owns
    (fun q hq h2 h257 p hp => square q hq h2 h257 p (pu hp))
  have bad : (U.filter DyadicRise.Bad).card ≤ E+3 := by
    let A := U.filter DyadicRise.Bad
    have sa : A ⊆ P := (filter_subset _ _).trans pu
    have wid := wide_count_odd hP bal sa
    have all : A.filter (fun q => 4 ∣ q+1) = A :=
      filter_eq_self.mpr (fun q hq => (mem_filter.mp hq).2.1)
    have none : A.filter (fun p => p%24 = 7 ∧ ¬257 ∣ p+1 ∧ Odd ((p+1).factorization 2)) = ∅ :=
      filter_eq_empty_iff.mpr (fun q hq h => (mem_filter.mp hq).2.2 h.2.2)
    rw [all,none,card_empty,zero_add] at wid
    exact wid.trans (Nat.add_le_add_right ((Fibre257.mark_count hP sa bal).trans he) 3)
  have localCap : (U.filter (DyadicRise.Event U)).card ≤ W := by
    refine (card_le_card ?_).trans few
    intro q hq
    obtain ⟨hu,v,hv,edge⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨subU hu,(mem_filter.mp hu).2,v,hv,?_⟩
    rcases edge with u|⟨p,hp,h,r⟩
    · exact Or.inl u
    · exact Or.inr ⟨p,subU hp,h,r⟩
  have bound := DyadicRise.count prU cls owns ((Fibre257.mark_count hP pu bal).trans he)
    bases bad localCap
  have inc : (T.filter (DyadicRise.Anchor T)).filter (fun p => p ≤ X) ⊆
      U.filter (DyadicRise.Anchor U) := by
    intro q hq
    obtain ⟨h,small⟩ := mem_filter.mp hq
    obtain ⟨t,n⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨t,small⟩,?_⟩
    rintro ⟨p,hp,e⟩
    exact n ⟨p,subU hp,e⟩
  exact Nat.not_succ_le_self k (many.trans ((card_le_card inc).trans bound))
