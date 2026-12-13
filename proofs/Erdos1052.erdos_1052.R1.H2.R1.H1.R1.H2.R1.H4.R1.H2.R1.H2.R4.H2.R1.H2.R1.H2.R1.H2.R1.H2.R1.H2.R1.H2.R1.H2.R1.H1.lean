import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
Sorted odd prime powers give positive integral defects at each nonfinal
cut. Neighbouring defects yield two simultaneous comparisons. Each one
alone loses some information about the other row's incoming exponent.
Use both to group the rows in blocks of at most five. Their logarithmic
height grows at rate 8/5. The only denominator correction is the least
common multiple of prefix denominators. A simple prime cannot enter it
since it is too large to divide any preceding even shift.
-/

-- Logarithmic conditions and their product counterparts.

namespace GoldenCut
noncomputable section

structure Sequence (n : ℕ) (U X V : ℕ → ℝ) : Prop where
  pos : ∀ i ≤ n, 0 ≤ U i
  row : ∀ i < n, 0 ≤ V i ∧ V i ≤ X i ∧ X i ≤ U i
  step : ∀ i < n, U (i+1) = U i + V i
  one : ∀ i, i+1 < n → V i+X i ≤ U i ∨ V i+X (i+1) ≤ U i+X i
  two : ∀ i, i+2 < n → min (V i) (V (i+1))+X i ≤ U i ∨
    min (V i) (V (i+1))+X (i+2) ≤ U i+X i+X (i+1)
  three : ∀ i, i+3 < n → min (V i) (min (V (i+1)) (V (i+2)))+X i ≤ U i ∨
    min (V i) (min (V (i+1)) (V (i+2)))+X (i+3) ≤ U i+X i+X (i+1)+X (i+2)
end
end GoldenCut

namespace GoldenCut
open Finset Real

structure Products (n : ℕ) (A x V : ℕ → ℝ) : Prop where
  height : ∀ i ≤ n, 1 ≤ A i
  size : ∀ i < n, 1 ≤ V i ∧ V i ≤ x i ∧ x i ≤ A i
  update : ∀ i < n, A (i+1) = A i * V i
  first : ∀ i, i+1 < n → V i*x i ≤ A i ∨ V i*x (i+1) ≤ A i*x i
  pair : ∀ i, i+2 < n → min (V i) (V (i+1))*x i ≤ A i ∨
      min (V i) (V (i+1))*x (i+2) ≤ A i*x i*x (i+1)
  triple : ∀ i, i+3 < n → min (V i) (min (V (i+1)) (V (i+2)))*x i ≤ A i ∨
      min (V i) (min (V (i+1)) (V (i+2)))*x (i+3) ≤ A i*x i*x (i+1)*x (i+2)

private theorem log_small {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    log (min u v) = min (log u) (log v) := by
  rcases le_total u v with h|h
  · rw [min_eq_left h, min_eq_left (log_le_log hu h)]
  · rw [min_eq_right h, min_eq_right (log_le_log hv h)]

variable {n : ℕ} {A x V : ℕ → ℝ}

theorem Products.sequence (s : Products n A x V) :
    Sequence n (fun i => log (A i)) (fun i => log (x i)) (fun i => log (V i)) := by
  have pa (i : ℕ) (h : i ≤ n) : 0 < A i := lt_of_lt_of_le zero_lt_one (s.height i h)
  have pv (i : ℕ) (h : i < n) : 0 < V i := lt_of_lt_of_le zero_lt_one (s.size i h).1
  have px (i : ℕ) (h : i < n) : 0 < x i := (pv i h).trans_le (s.size i h).2.1
  refine ⟨fun i hi => log_nonneg (s.height i hi), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact ⟨log_nonneg (s.size i hi).1, log_le_log (pv i hi) (s.size i hi).2.1,
      log_le_log (px i hi) (s.size i hi).2.2⟩
  · intro i hi
    rw [s.update i hi, log_mul (pa i hi.le).ne' (pv i hi).ne']
  · intro i hi
    have u := pv i (by omega)
    have a := pa i (by omega)
    have b := px i (by omega)
    have e := px (i+1) hi
    rcases s.first i hi with h|h
    · left
      rw [← log_mul u.ne' b.ne']
      exact log_le_log (by positivity) h
    · right
      rw [← log_mul u.ne' e.ne', ← log_mul a.ne' b.ne']
      exact log_le_log (by positivity) h
  · intro i hi
    have u := pv i (by omega)
    have v := pv (i+1) (by omega)
    have m := lt_min u v
    have a := pa i (by omega)
    have b := px i (by omega)
    have d := px (i+1) (by omega)
    have e := px (i+2) hi
    rw [← log_small u v]
    rcases s.pair i hi with h|h
    · left
      rw [← log_mul m.ne' b.ne']
      exact log_le_log (mul_pos m b) h
    · right
      rw [← log_mul m.ne' e.ne', ← log_mul a.ne' b.ne',
        ← log_mul (mul_pos a b).ne' d.ne']
      exact log_le_log (mul_pos m e) h
  · intro i hi
    have u := pv i (by omega)
    have v := pv (i+1) (by omega)
    have w := pv (i+2) (by omega)
    have m := lt_min u (lt_min v w)
    have a := pa i (by omega)
    have b := px i (by omega)
    have d := px (i+1) (by omega)
    have e := px (i+2) (by omega)
    have f := px (i+3) hi
    rw [← log_small v w, ← log_small u (lt_min v w)]
    rcases s.triple i hi with h|h
    · left
      rw [← log_mul m.ne' b.ne']
      exact log_le_log (mul_pos m b) h
    · right
      rw [← log_mul m.ne' f.ne', ← log_mul a.ne' b.ne',
        ← log_mul (mul_pos a b).ne' d.ne',
        ← log_mul (mul_pos (mul_pos a b) d).ne' e.ne']
      exact log_le_log (mul_pos m f) h
end GoldenCut

namespace Gap1052
noncomputable section

def slope : ℝ := 309/500
def rate : ℝ := 323/200
def bump : ℝ := 501/500
def F (u a : ℝ) := u + slope*a

def Comparison (u a b x v y E : ℝ) : Prop :=
  min b (min (u-b) (u+b-v)) ≤
    max (x-v+max (u-a-b) (u+a-x-b)) (2*(a-b)+max (u+b-x-v) (u+b+x-y-v))+E

variable {u a b x v y w z E : ℝ}

theorem single (_hu : 0 ≤ u) (ba : b ≤ a) (au : a ≤ u)
    (large : u < b+a) (first : b+x ≤ u+a) :
    F (u+b) x ≤ (rate*bump)*F u a ∧
    (321/200*F u a < F (u+b) x → 4*x ≤ 3*(u+b)) := by
  unfold F slope rate bump
  constructor
  · linarith
  · intro h
    linarith
end
end Gap1052

namespace Gap1052
noncomputable section

def High (U X V : ℕ → ℝ) (i : ℕ) := U i < V i + X i
open scoped Classical
def raw (n : ℕ) (U X V : ℕ → ℝ) (i : ℕ) :=
  if i < n ∧ High U X V i then F (U i) (X i) else (1+slope)*U i
structure Chain (n : ℕ) (U X V : ℕ → ℝ) (E : ℝ) : Prop extends GoldenCut.Sequence n U X V where
  err : 0 ≤ E
  compare : ∀ i, i+2 < n → Comparison (U i) (X i) (V i) (X (i+1)) (V (i+1)) (X (i+2)) E

variable {n : ℕ} {U X V : ℕ → ℝ} {E : ℝ}
theorem Chain.lim (s : Chain n U X V E) (i : ℕ) (hi : i ≤ n) :
    U i ≤ raw n U X V i ∧ raw n U X V i ≤ (1+slope)*U i := by
  have hu := s.pos i hi
  unfold raw F slope
  split
  · next h =>
      obtain ⟨z,b,d⟩ := s.row i h.1
      constructor <;> linarith
  · exact ⟨by linarith,le_rfl⟩
end
end Gap1052

-- The additional comparison from removing the linear terms.

namespace Window1052
noncomputable section
open Gap1052

def linear (u x a y b z E : ℝ) : Prop :=
  (2*x ≤ u+(x-a)+(y-b)+E ∨ 2*x ≤ (x-a)+y+E ∨
    z ≤ u+(x-a)+(y-b)+E ∨ z ≤ (x-a)+y+E)
end
end Window1052

namespace Gap1052
noncomputable section
open scoped Classical
open Window1052

def lambda8 : ℝ := 8/5

structure Tight (n : ℕ) (U X V : ℕ → ℝ) (E : ℝ) : Prop extends Chain n U X V E where
  cut : ∀ i, i+2 < n →
    linear (U i) (X i) (V i) (X (i+1)) (V (i+1)) (X (i+2)) E
end
end Gap1052

-- The block proof and summation of the height bound.

namespace Gap1052.Small
noncomputable section
open Window1052 Finset
def credit (n : ℕ) (U X V : ℕ → ℝ) (E : ℝ) (i : ℕ) := raw n U X V i + 20*E
variable {u x a y b z c w E : ℝ}

set_option maxHeartbeats 2000000 in
theorem two_high (au : x ≤ u) (_ax : a ≤ x) (by' : b ≤ y)
    (big : u < x+a) (big' : u+a < y+b)
    (first : a+y ≤ u+x) (second : b+z ≤ u+a+y)
    (e : 0 ≤ E) (p : linear u x a y b z E)
    (q : Comparison u x a y b z E) :
    F (u+a+b) z + 20*E ≤ 64/25 * (F u x + 20*E) := by
  unfold F Gap1052.slope
  by_contra! bad
  have h1 : 2*x ≤ u+(x-a)+(y-b)+E ∨ 2*x ≤ (x-a)+y+E := by
    rcases p with p|p|p|p
    · exact Or.inl p
    · exact Or.inr p
    · linarith
    · linarith
  unfold Comparison at q
  rw [min_le_iff,min_le_iff] at q
  rcases q with q|q|q <;>
    rw [←sub_le_iff_le_add,le_max_iff] at q <;>
    rcases q with q|q <;>
    rw [←sub_le_iff_le_add',le_max_iff] at q <;>
    rcases q with q|q <;>
    first | linarith | rcases h1 with h1|h1 <;> linarith

set_option maxHeartbeats 3000000 in
theorem one_low (au : x ≤ u) (ax : a ≤ x) (by' : b ≤ y)
    (big : u < x+a) (low : y+b ≤ u+a)
    (first : a+y ≤ u+x) (lim : z ≤ u+a+b)
    (span : min a b+x ≤ u ∨ min a b+z ≤ u+x+y)
    (e : 0 ≤ E) (p : linear u x a y b z E)
    (q : Comparison u x a y b z E) :
    F (u+a+b) z + 20*E ≤ 253/100 * (F u x + 20*E) := by
  unfold F Gap1052.slope
  by_contra! bad
  have h1 : 2*x ≤ u+(x-a)+(y-b)+E ∧ a+z ≤ u+x+y := by
    rw [←le_sub_iff_add_le,←le_sub_iff_add_le,min_le_iff,min_le_iff] at span
    rcases span with (k|k)|(k|k)
    · linarith
    · linarith
    · rcases p with p|p|p|p <;> first | linarith | exact ⟨p,by linarith⟩
    · rcases p with p|p|p|p <;> linarith
  obtain ⟨h,k⟩ := h1
  unfold Comparison at q
  rw [min_le_iff,min_le_iff] at q
  rcases q with q|q|q <;>
    rw [←sub_le_iff_le_add,le_max_iff] at q <;>
    rcases q with q|q <;>
    rw [←sub_le_iff_le_add',le_max_iff] at q <;>
    rcases q with q|q <;> linarith

set_option maxHeartbeats 3000000 in
theorem two_low (au : x ≤ u) (ax : a ≤ x) (by' : b ≤ y) (cz : c ≤ z)
    (big : u < x+a) (low : y+b ≤ u+a) (low' : z+c ≤ u+a+b)
    (first : a+y ≤ u+x) (lim : w ≤ u+a+b+c)
    (span : min a (min b c)+x ≤ u ∨ min a (min b c)+w ≤ u+x+y+z)
    (e : 0 ≤ E) (p : linear u x a y b z E) :
    F (u+a+b+c) w + 20*E ≤ 4 * (F u x + 20*E) := by
  unfold F Gap1052.slope
  rw [←le_sub_iff_add_le,←le_sub_iff_add_le,min_le_iff,min_le_iff,min_le_iff,min_le_iff] at span
  rcases span with (k|k|k)|(k|k|k) <;>
    first | linarith | rcases p with p|p|p|p <;> linarith

theorem three_low (au : x ≤ u) (ax : a ≤ x) (_by' : b ≤ y) (cz : c ≤ z)
    (big : u < x+a) (low : y+b ≤ u+a) (low' : z+c ≤ u+a+b)
    (first : a+y ≤ u+x) (e : 0 ≤ E) (p : linear u x a y b z E) :
    (1+slope)*(u+a+b+c)*3/2 + 20*E ≤ 32/5 * (F u x + 20*E) := by
  unfold F Gap1052.slope
  rcases p with p|p|p|p <;> linarith

private def price (j : ℕ) : ℝ := if j=2 then 253/100 else if j=3 then 4 else 32/5

variable {n : ℕ} {U X V : ℕ → ℝ} {E : ℝ}

set_option maxHeartbeats 900000 in
private theorem slow (s : Tight n U X V E) (i : ℕ) (hi : i+4 ≤ n)
    (tall : 0 ≤ E) (big : U i < V i+X i) (lo : V (i+1)+X (i+1) ≤ U (i+1)) :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ 4 ∧ credit n U X V E (i+j) ≤ price j * credit n U X V E i := by
  obtain ⟨_,ax,xu⟩ := s.row i (by omega)
  obtain ⟨_,by',_⟩ := s.row (i+1) (by omega)
  obtain ⟨_,cz,zl⟩ := s.row (i+2) (by omega)
  obtain ⟨_,dw,wl⟩ := s.row (i+3) (by omega)
  have e0 := s.step i (by omega)
  have e1 := s.step (i+1) (by omega)
  have e2 := s.step (i+2) (by omega)
  have e3 := s.step (i+3) (by omega)
  have p := s.cut i (by omega)
  have f0 : raw n U X V i = F (U i) (X i) := if_pos ⟨by omega,big⟩
  have first := (s.one i (by omega)).resolve_left (not_le.mpr big)
  rw [e0,add_comm (V (i+1))] at lo
  rw [add_comm (V i)] at big
  by_cases b : U (i+2) < V (i+2)+X (i+2)
  · refine ⟨2,by decide,by decide,?_⟩
    have f2 : raw n U X V (i+2) = F (U (i+2)) (X (i+2)) := if_pos ⟨by omega,b⟩
    unfold credit
    rw [f0,f2,e1,e0]
    rw [e1,e0] at zl
    exact one_low xu ax by' big lo first zl (s.two i (by omega)) tall p (s.compare i (by omega))
  have lo2 := le_of_not_gt b
  rw [e1,e0,add_comm (V (i+2))] at lo2
  by_cases c : U (i+3) < V (i+3)+X (i+3)
  · refine ⟨3,by decide,by decide,?_⟩
    have f3 : raw n U X V (i+3) = F (U (i+3)) (X (i+3)) := if_pos ⟨by omega,c⟩
    unfold credit
    rw [f0,f3,e2,e1,e0]
    rw [e2,e1,e0] at wl
    exact two_low xu ax by' cz big lo lo2 first wl (s.three i (by omega)) tall p
  have lo3 := le_of_not_gt c
  rw [e2,e1,e0] at lo3
  refine ⟨4,by decide,by decide,?_⟩
  unfold credit
  apply (add_le_add_left (s.lim _ hi).2 _).trans
  rw [f0,e3,e2,e1,e0]
  have step := three_low xu ax by' cz big lo lo2 first tall p
  unfold price
  norm_num
  unfold slope at step ⊢
  linarith only [step,lo3,dw]

set_option maxHeartbeats 1200000 in
theorem block (s : Tight n U X V E) (i : ℕ) (hi : i+5 ≤ n) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 5 ∧ credit n U X V E (i+j) ≤ lambda8^j*credit n U X V E i := by
  have he := s.err
  have hp := s.pos i (by omega)
  have start : 0 ≤ credit n U X V E i := by
    unfold credit
    linarith [(s.lim i (by omega)).1]
  obtain ⟨va,ax,xu⟩ := s.row i (by omega)
  have e0 := s.step i (by omega)
  by_cases high : U i < V i+X i
  · by_cases tall : 0 ≤ E
    · by_cases h : U (i+1) < V (i+1)+X (i+1)
      · have first := (s.one i (by omega)).resolve_left (not_le.mpr high)
        have f0 : raw n U X V i = F (U i) (X i) := if_pos ⟨by omega,high⟩
        by_cases t : U (i+2) < V (i+2)+X (i+2)
        · refine ⟨2,by decide,by decide,?_⟩
          have f2 : raw n U X V (i+2) = F (U (i+2)) (X (i+2)) := if_pos ⟨by omega,t⟩
          have second := (s.one (i+1) (by omega)).resolve_left (not_le.mpr h)
          have e1 := s.step (i+1) (by omega)
          unfold credit
          rw [f0,f2,e1,e0]
          rw [e0] at second h
          rw [add_comm (V (i+1))] at h
          rw [add_comm (V i)] at high
          rw [show lambda8^2=64/25 by norm_num [lambda8]]
          exact two_high xu ax (s.row (i+1) (by omega)).2.1 high h first second tall
            (s.cut i (by omega)) (s.compare i (by omega))
        obtain ⟨j,j2,j4,jump⟩ := slow s (i+1) (by omega) (by linarith only [e0,va,tall]) h (le_of_not_gt t)
        have f1 : raw n U X V (i+1) = F (U (i+1)) (X (i+1)) := if_pos ⟨by omega,h⟩
        have one : credit n U X V E (i+1) ≤ rate*bump*credit n U X V E i := by
          unfold credit
          rw [f1,f0,e0]
          have aux := (single hp ax xu high first).1
          unfold rate bump at aux ⊢
          linarith only [aux,he]
        refine ⟨1+j,by omega,by omega,?_⟩
        rw [← Nat.add_assoc]
        interval_cases j <;> norm_num [price,lambda8,rate,bump] at one jump ⊢ <;>
          linarith only [one,jump,start]
      obtain ⟨j,j2,j4,jump⟩ := slow s i (by omega) tall high (le_of_not_gt h)
      refine ⟨j,by omega,by omega,?_⟩
      exact jump.trans (mul_le_mul_of_nonneg_right
        (by interval_cases j <;> norm_num [price,lambda8]) start)
    exact False.elim (tall he)
  refine ⟨1,by decide,by decide,?_⟩
  have f0 : raw n U X V i = (1+slope)*U i := if_neg (fun h => high h.2)
  unfold credit
  rw [f0,pow_one]
  have top := (s.lim (i+1) (by omega)).2
  unfold slope lambda8 at *
  linarith

theorem bound (s : Tight n U X V E) :
    U n ≤ 16*(2*U 0+20*E)*lambda8^n := by
  have r1 : 1 ≤ lambda8 := by norm_num [lambda8]
  have r0 : 0 ≤ lambda8 := by linarith
  have single (i : ℕ) (hi : i < n) : U (i+1) ≤ 2*U i := by
    rw [s.step i hi]
    linarith [(s.row i hi).2.1,(s.row i hi).2.2]
  have est (k : ℕ) : ∀ i, i+k = n → U n ≤ 16*credit n U X V E i*lambda8^k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hi
      by_cases hk : 5 ≤ k
      · obtain ⟨j,hj,hj',good⟩ := block s i (by omega)
        have ek : j+(k-j)=k := by omega
        calc
          _ ≤ 16*credit n U X V E (i+j)*lambda8^(k-j) := ih (k-j) (by omega) (i+j) (by omega)
          _ ≤ 16*(lambda8^j*credit n U X V E i)*lambda8^(k-j) := by gcongr
          _ = _ := by rw [← ek, pow_add, show j+(k-j)-j=k-j by omega]; ring
      · have hx : U i ≤ credit n U X V E i := by
          unfold credit
          linarith [(s.lim i (by omega)).1,s.err]
        have hu := s.pos i (by omega)
        apply le_trans _ (le_mul_of_one_le_right
          (show 0 ≤ 16*credit n U X V E i by linarith) (one_le_pow₀ r1))
        have hlt : k ≤ 4 := by omega
        interval_cases k
        · rw [← hi,Nat.add_zero] at hx ⊢
          linarith
        · rw [← hi] at hx ⊢
          linarith [single i (by omega)]
        · rw [← hi] at hx ⊢
          linarith [single i (by omega),single (i+1) (by omega)]
        · rw [← hi] at hx ⊢
          linarith [single i (by omega),single (i+1) (by omega),single (i+2) (by omega)]
        · rw [← hi] at hx ⊢
          linarith [single i (by omega),single (i+1) (by omega),single (i+2) (by omega),
            single (i+3) (by omega)]
  refine (est n 0 (by omega)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold credit
  have t := (s.lim 0 (by omega)).2
  unfold slope at t
  linarith [s.pos 0 (by omega)]

theorem prefix_bound (s : Tight n U X V E) (m : ℕ) (hm : m ≤ n) :
    U m ≤ 16*(2*U 0+20*E)*lambda8^m := by
  have t : Tight m U X V E :=
    ⟨⟨⟨fun i hi => s.pos i (by omega),fun i hi => s.row i (by omega),
      fun i hi => s.step i (by omega),fun i hi => s.one i (by omega),
      fun i hi => s.two i (by omega),fun i hi => s.three i (by omega)⟩,
      s.err,fun i hi => s.compare i (by omega)⟩,fun i hi => s.cut i (by omega)⟩
  exact bound t

theorem total (s : Tight n U X V E) :
    (∑ i ∈ range n, X i) * (lambda8-1) ≤ 16*(2*U 0+20*E)*(lambda8^n-1) := by
  have e := sum_le_sum (s:=range n) fun i hi =>
    (s.row i (mem_range.mp hi)).2.2.trans (prefix_bound s i (mem_range.mp hi).le)
  rw [← mul_sum] at e
  have h := mul_le_mul_of_nonneg_right e (show 0 ≤ lambda8-1 by norm_num [lambda8])
  rwa [mul_assoc (16*(2*U 0+20*E)), geom_sum_mul] at h

open Real in
theorem higherProduct {A x W : ℕ → ℝ} (s : GoldenCut.Products n A x W) (he : 0 ≤ E)
    (cover : E ≤ log (A 0))
    (quot : ∀ i, i+2 < n → Comparison (log (A i)) (log (x i)) (log (W i))
      (log (x (i+1))) (log (W (i+1))) (log (x (i+2))) E)
    (lin : ∀ i, i+2 < n → Window1052.linear (log (A i)) (log (x i)) (log (W i))
      (log (x (i+1))) (log (W (i+1))) (log (x (i+2))) E) :
    log (∏ i ∈ range n, x i) * (8/5-1) ≤ 352*log (A 0)*((8/5)^n-1) := by
  have chain : Tight n (fun i => log (A i)) (fun i => log (x i)) (fun i => log (W i)) E :=
    ⟨⟨s.sequence,he,quot⟩,lin⟩
  have nz (i : ℕ) (hi : i ∈ range n) : x i ≠ 0 := by
    have t := s.size i (mem_range.mp hi)
    exact ne_of_gt (by linarith [t.1,t.2.1])
  rw [Real.log_prod nz]
  apply (total chain).trans
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8/5)))
  linarith

end
end Gap1052.Small

-- The first comparison from two positive quotients.

namespace Neighbor1052

theorem quotient {J P V r d e x : ℕ} (hv : 0 < V) (hd : 0 < d)
    (shift : x + 1 = r * V) (step : J * (V * P) + r * e = x * d) :
    ∃ l : ℕ, 0 < l ∧ d + r * e = V * l ∧ J * P + l = r * d := by
  have eq : V * (J * P) + (d + r * e) = V * (r * d) := by
    calc
      _ = J * (V * P) + r * e + d := by ring
      _ = (x + 1) * d := by rw [step]; ring
      _ = _ := by rw [shift]; ring
  have dv : V ∣ d + r * e :=
    (Nat.dvd_add_right (dvd_mul_right V (J * P))).mp (eq.symm ▸ dvd_mul_right V (r * d))
  obtain ⟨l, hl⟩ := dv
  have pos : 0 < l := by
    by_contra! h
    rw [show l = 0 by omega, mul_zero] at hl
    omega
  rw [hl, ← mul_add] at eq
  exact ⟨l,pos,hl,Nat.eq_of_mul_eq_mul_left hv eq⟩

theorem eliminate {J P S V r s d e l m : ℕ}
    (old : d + r * e = V * l) (left : J * P + l = r * d)
    (right : J * S + m = s * e) :
    J * (s * P + r ^ 2 * S) + (s * l + r ^ 2 * m) = r * s * V * l := by
  calc
    _ = s * (J * P + l) + r ^ 2 * (J * S + m) := by ring
    _ = r * s * (d + r * e) := by rw [left,right]; ring
    _ = _ := by rw [old]; ring

theorem positive_multiple {Q J P S V r s d e l m : ℕ}
    (qv : Q ∣ V) (qp : Q ∣ P) (qs : Q ∣ S)
    (hs : 0 < s) (hl : 0 < l)
    (old : d + r * e = V * l) (left : J * P + l = r * d)
    (right : J * S + m = s * e) :
    Q ∣ s * l + r ^ 2 * m ∧ Q ≤ s * l + r ^ 2 * m := by
  have a : Q ∣ J * (s * P + r ^ 2 * S) := dvd_mul_of_dvd_right
    (Nat.dvd_add (dvd_mul_of_dvd_right qp s) (dvd_mul_of_dvd_right qs (r ^ 2))) J
  have det := eliminate old left right
  have b : Q ∣ s * l + r ^ 2 * m := by
    apply (Nat.dvd_add_right a).mp
    rw [det]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right qv (r * s)) l
  exact ⟨b,Nat.le_of_dvd ((Nat.mul_pos hs hl).trans_le (Nat.le_add_right _ _)) b⟩

theorem rows {p a b c J r s x y d e f : ℕ}
    (hp : 0 < p) (hd : 0 < d) (he : 0 < e)
    (shift : x + 1 = r * p ^ b) (shift' : y + 1 = s * p ^ c)
    (step : J * p ^ a + r * e = x * d)
    (step' : J * p ^ a * p ^ b + s * f = y * e)
    (first : b ≤ a) (second : c ≤ a + b) :
    let Q := p ^ min b (min (a - b) (a + b - c))
    ∃ l m : ℕ, 0 < l ∧ 0 < m ∧
      d + r * e = p ^ b * l ∧ e + s * f = p ^ c * m ∧
      J * p ^ (a - b) + l = r * d ∧ J * p ^ (a + b - c) + m = s * e ∧
      Q ∣ s * l + r ^ 2 * m ∧ Q ≤ s * l + r ^ 2 * m := by
  have old : J * (p ^ b * p ^ (a - b)) + r * e = x * d := by
    rw [← pow_add, Nat.add_sub_of_le first]
    exact step
  have new : J * (p ^ c * p ^ (a + b - c)) + s * f = y * e := by
    rw [← pow_add, Nat.add_sub_of_le second, pow_add, ← mul_assoc]
    exact step'
  obtain ⟨l,hl,eq,eq'⟩ := quotient (pow_pos hp _) hd shift old
  obtain ⟨m,hm,eq2,eq2'⟩ := quotient (pow_pos hp _) he shift' new
  have hs : 0 < s := by
    by_contra! h
    rw [show s = 0 by omega, zero_mul] at shift'
    omega
  refine ⟨l,m,hl,hm,eq,eq2,eq',eq2',?_⟩
  exact positive_multiple (pow_dvd_pow p (min_le_left _ _))
    (pow_dvd_pow p ((min_le_right _ _).trans (min_le_left _ _)))
    (pow_dvd_pow p ((min_le_right _ _).trans (min_le_right _ _)))
    hs hl eq eq' eq2'

end Neighbor1052

namespace Neighbor1052
noncomputable section
open Real

def loss (u v x y : ℝ) := max (u-x-v) (u+x-y-v)
def charge (u v w x y z : ℝ) :=
  max (y-w+loss u v x y) (2*(x-v)+loss (u+v) w y z)

theorem core {u v w x y z r s d e f l m α κ q : ℝ}
    (hp : 0 ≤ α) (hk : 5*α+κ ≤ 0)
    (hr : r ≤ α+x-v) (hs : s ≤ α+y-w)
    (hd : d ≤ u-x+κ) (he : e ≤ u+v-y+κ) (hf : f ≤ u+v+w-z+κ)
    (hl : v+l ≤ α+max d (r+e)) (hm : w+m ≤ α+max e (s+f))
    (hb : q ≤ α+max (s+l) (2*r+m)) :
    q ≤ charge u v w x y z := by
  have one (a b i j p t g : ℝ)
      (a1 : a ≤ α+i-p) (b1 : b ≤ t-i+κ) (g1 : g ≤ t+p-j+κ) :
      max b (a+g) ≤ α+p+κ+loss t p i j := by
    have k1 : t-i-p ≤ loss t p i j := le_max_left ..
    have k2 : t+i-j-p ≤ loss t p i j := le_max_right ..
    exact max_le (by linarith) (by linarith)
  have l1 := one _ _ _ _ _ _ _ hr hd he
  have l2 := one _ _ _ _ _ _ _ hs he hf
  refine hb.trans ?_
  have c1 : y-w+loss u v x y ≤ charge u v w x y z := le_max_left ..
  have c2 : 2*(x-v)+loss (u+v) w y z ≤ charge u v w x y z := le_max_right ..
  rw [← le_sub_iff_add_le']
  exact max_le (by linarith) (by linarith)

def L (n : ℕ) := Real.log n

lemma log_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : L (a * b) = L a + L b := by
  unfold L
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]

lemma log_pow (a r : ℕ) : L (a^r) = r * L a := by
  simp only [L,Nat.cast_pow,Real.log_pow]

lemma log_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : L a ≤ L b :=
  Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)

lemma plus {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : c ≤ a+b) : L c ≤ L 2 + max (L a) (L b) := by
  rcases le_total a b with l|l
  · have t := log_le hc (show c ≤ 2*b by omega)
    rw [log_mul (by decide) hb] at t
    exact t.trans (add_le_add_right (le_max_right _ _) _)
  · have t := log_le hc (show c ≤ 2*a by omega)
    rw [log_mul (by decide) ha] at t
    exact t.trans (add_le_add_right (le_max_left _ _) _)

lemma shift_bound {x r V : ℕ} (hx : 0 < x) (hr : 0 < r) (hv : 0 < V)
    (eq : x+1 = r*V) : L r ≤ L 2 + L x - L V := by
  have l := log_le (Nat.mul_pos hr hv) (show r*V ≤ 2*x by omega)
  rw [log_mul hr hv, log_mul (by decide) hx] at l
  linarith

lemma tail_bound {d N A H X : ℕ} (hd : 0 < d) (hn : 0 < N) (ha : 0 < A) (hh : 0 < H)
    (hx : 0 < X) (bd : d*X ≤ 2*N*A) :
    L d ≤ L (H*A) - L X + (L (2*N)-L H) := by
  have t := log_le (Nat.mul_pos hd hx) bd
  rw [log_mul hd hx, log_mul (by positivity) ha] at t
  rw [log_mul hh ha]
  linarith

theorem log_rows {p a b c J r s X Y Z d e f N H : ℕ}
    (hp : 1 < p) (s2 : 2 ≤ s) (hj : 0 < J) (hn : 0 < N) (scale : 64*N ≤ H)
    (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (shift : X + 1 = r * p ^ b) (shift' : Y + 1 = s * p ^ c)
    (step : J * p ^ a + r * e = X * d)
    (step' : J * p ^ a * p ^ b + s * f = Y * e)
    (bound : d * X ≤ 2 * N * (J * p ^ a))
    (bound' : e * Y ≤ 2 * N * (J * p ^ a * p ^ b))
    (bound'' : f * Z ≤ 2 * N * (J * p ^ a * p ^ b * p ^ c))
    (single : 0 ≤ loss (L (H * (J * p ^ a))) (L (p^b)) (L X) (L Y)) :
    let u := L (H * (J * p ^ a))
    let v := L (p^b)
    let w := L (p^c)
    min v (min (u-v) (u+v-w)) ≤ charge u v w (L X) (L Y) (L Z) + L (H*J) := by
  have pos : 0 < p := by omega
  have hh : 0 < H := by omega
  have hr : 0 < r := by by_contra! h; rw [show r=0 by omega,zero_mul] at shift; omega
  have hs : 0 < s := by by_contra! h; rw [show s=0 by omega,zero_mul] at shift'; omega
  let u := L (H * (J * p ^ a))
  let v := L (p^b)
  let w := L (p^c)
  let C := L (H*J)
  let B := charge u v w (L X) (L Y) (L Z)
  change min v (min (u-v) (u+v-w)) ≤ B+C
  have uc : u = C + L (p^a) := by
    unfold u C
    rw [← mul_assoc, log_mul (by positivity) (by positivity)]
  have bc : 0 ≤ B := by
    have wy : w ≤ L Y := by
      apply log_le (by positivity)
      nlinarith [Nat.mul_le_mul_right (p^c) s2]
    exact (add_nonneg (sub_nonneg.mpr wy) single).trans (le_max_left ..)
  by_cases ab : b ≤ a
  swap
  · have t : L (p^a) ≤ v := log_le (by positivity) (Nat.pow_le_pow_right pos (by omega))
    exact (min_le_of_right_le (min_le_left (u-v) (u+v-w))).trans (by linarith)
  by_cases ac : c ≤ a+b
  swap
  · have t : L (p^(a+b)) ≤ w := log_le (by positivity) (Nat.pow_le_pow_right pos (by omega))
    rw [pow_add,log_mul (by positivity) (by positivity)] at t
    change L (p^a) + v ≤ w at t
    exact (min_le_of_right_le (min_le_right (u-v) (u+v-w))).trans (by linarith)
  obtain ⟨l,m,hl,hm,el,em,_,_,_,div⟩ := rows pos hd he shift shift' step step' ab ac
  let q := min b (min (a-b) (a+b-c))
  have l1 := plus hd (Nat.mul_pos hr he) (Nat.mul_pos (pow_pos pos b) hl) el.ge
  have l2 := plus he (Nat.mul_pos hs hf) (Nat.mul_pos (pow_pos pos c) hm) em.ge
  have l3 := plus (Nat.mul_pos hs hl) (Nat.mul_pos (pow_pos hr 2) hm) (pow_pos pos q) div
  rw [log_mul (pow_pos pos b) hl,log_mul hr he] at l1
  rw [log_mul (pow_pos pos c) hm,log_mul hs hf] at l2
  rw [log_mul hs hl,log_mul (pow_pos hr 2) hm,log_pow r] at l3
  norm_num at l3
  have l4 := tail_bound hd hn (by positivity) hh hx bound
  have l5 := tail_bound he hn (by positivity) hh hy bound'
  have l6 := tail_bound hf hn (by positivity) hh hz bound''
  rw [← mul_assoc H,log_mul (by positivity) (by positivity)] at l5
  rw [← mul_assoc H,← mul_assoc H,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at l6
  have hk : 5 * L 2 + (L (2*N) - L H) ≤ 0 := by
    have t := log_le (show 0 < 2^5*(2*N) by positivity)
      (show 2^5*(2*N) ≤ H by linarith)
    rw [log_mul (by positivity) (by positivity),log_pow] at t
    norm_num at t
    linarith
  have h2 : 0 ≤ L 2 := Real.log_nonneg (by norm_num)
  have result : L (p^q) ≤ B := core h2 hk
    (shift_bound hx hr (pow_pos pos b) shift) (shift_bound hy hs (pow_pos pos c) shift')
    l4 l5 l6 l1 l2 l3
  have cp : 0 ≤ C := Real.log_nonneg (by exact_mod_cast show 1 ≤ H*J by exact Nat.mul_pos hh hj)
  have aa : L (p^a) = v + L (p^(a-b)) := by
    unfold v
    rw [← log_mul (by positivity) (by positivity),← pow_add,Nat.add_sub_of_le ab]
  have bb : L (p^a) + v = w + L (p^(a+b-c)) := by
    unfold v w
    rw [← log_mul (by positivity) (by positivity),← log_mul (by positivity) (by positivity),
      ← pow_add,← pow_add,Nat.add_sub_of_le ac]
  suffices min v (min (u-v) (u+v-w)) ≤ L (p^q) + C from this.trans (add_le_add_left result _)
  unfold q
  rcases le_total b (min (a-b) (a+b-c)) with h|h
  · rw [min_eq_left h]
    exact (min_le_left ..).trans (by unfold v; linarith)
  rw [min_eq_right h]
  rcases le_total (a-b) (a+b-c) with h'|h'
  · rw [min_eq_left h']
    exact (min_le_of_right_le (min_le_left (u-v) (u+v-w))).trans (by linarith)
  rw [min_eq_right h']
  exact (min_le_of_right_le (min_le_right (u-v) (u+v-w))).trans (by linarith)

end
end Neighbor1052

namespace Neighbor1052
open Finset
noncomputable section

def height (p J H : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℝ := (H * (J * p ^ a i) : ℕ)
def power (p : ℕ) (b : ℕ → ℕ) (i : ℕ) : ℝ := (p ^ b i : ℕ)
def actual (x : ℕ → ℕ) (i : ℕ) : ℝ := x i

structure Rows (n p J H : ℕ) (a b x r d : ℕ → ℕ) : Prop where
  base : 1 < p
  factor : 0 < J
  start : 0 < H
  scale : 3 ≤ n → 64*n ≤ H
  row : ∀ i < n, 0 < x i ∧ 2 ≤ r i ∧ 0 < d i
  shift : ∀ i < n, x i + 1 = r i * p ^ b i
  update : ∀ i < n, a (i+1) = a i + b i
  euler : ∀ i, i+1 < n → J * p ^ a i + r i * d (i+1) = x i * d i
  tail : ∀ i < n, d i * x i ≤ 2 * n * (J * p ^ a i)

variable {n p J H : ℕ} {a b x r d : ℕ → ℕ}

theorem Rows.comparison (t : Rows n p J H a b x r d)
    (s : GoldenCut.Products n (height p J H a) (actual x) (power p b))
    (i : ℕ) (hi : i+2 < n) :
    Gap1052.Comparison (Real.log (height p J H a i)) (Real.log (actual x i))
      (Real.log (power p b i)) (Real.log (actual x (i+1))) (Real.log (power p b (i+1)))
      (Real.log (actual x (i+2))) (L (H*J)) := by
  have i0 : i < n := by omega
  have i1 : i+1 < n := by omega
  obtain ⟨hx,_,hd⟩ := t.row i i0
  obtain ⟨hy,hs,he⟩ := t.row (i+1) i1
  obtain ⟨hz,_,hf⟩ := t.row (i+2) hi
  have next : J * p ^ a (i+1) = J * p ^ a i * p ^ b i := by
    rw [t.update i i0, pow_add, mul_assoc]
  have third : J * p ^ a (i+2) = J * p ^ a i * p ^ b i * p ^ b (i+1) := by
    rw [t.update (i+1) i1,pow_add,← mul_assoc,next]
  have e1 := t.euler (i+1) hi
  have y1 := t.tail (i+1) i1
  have y2 := t.tail (i+2) hi
  rw [next] at e1 y1
  rw [third] at y2
  have one : 0 ≤ loss (L (H*(J*p^a i))) (L (p^b i)) (L (x i)) (L (x (i+1))) := by
    have raw := s.sequence.one i i1
    change L (p^b i) + L (x i) ≤ L (H*(J*p^a i)) ∨
      L (p^b i) + L (x (i+1)) ≤ L (H*(J*p^a i)) + L (x i) at raw
    rcases raw with u|u
    · exact le_max_of_le_left (by linarith only [u])
    · exact le_max_of_le_right (by linarith only [u])
  exact log_rows t.base hs t.factor (by omega) (t.scale (by omega))
    hx hy hz hd he hf (t.shift i i0) (t.shift (i+1) i1)
    (t.euler i i1) e1 (t.tail i i0) y1 y2 one
end
end Neighbor1052

-- Integer congruences for one, two and three shifts.

namespace HeightTriple1052

theorem add_defect {q A V r d e x : ℕ} (qa : q ∣ A) (qv : q ∣ V)
    (shift : x + 1 = r * V) (step : A + r * e = x * d) :
    q ∣ d + r * e := by
  have m : q ∣ A + (d + r * e) := by
    rw [show A + (d + r * e) = (x + 1) * d by nlinarith only [step], shift]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right qv _) _
  exact (Nat.dvd_add_right qa).mp m

theorem one {q A V r d e x : ℕ} (qa : q ∣ A) (qv : q ∣ V)
    (shift : x + 1 = r * V) (step : A + r * e = x * d) (hd : 0 < d) :
    q ≤ d + r * e :=
  Nat.le_of_dvd (by omega) (add_defect qa qv shift step)

theorem two {q A V W r s d e f x y : ℕ} (qa : q ∣ A) (qv : q ∣ V) (qw : q ∣ W)
    (shift : x + 1 = r * V) (step : A + r * e = x * d)
    (shift' : y + 1 = s * W) (step' : A * V + s * f = y * e)
    (hd : Odd d) (hr : Even r) :
    q ≤ d + r * s * f := by
  have a := add_defect qa qv shift step
  have b : q ∣ r * s * f + r * e := by
    rw [mul_assoc, ← mul_add, add_comm (s * f)]
    exact dvd_mul_of_dvd_right
      (add_defect (dvd_mul_of_dvd_left qa V) qw shift' step') r
  have ne : d ≠ r * s * f := by
    obtain ⟨i, hi⟩ := hd
    obtain ⟨j, hj⟩ := (hr.mul_right s).mul_right f
    omega
  rcases lt_or_gt_of_ne ne with h | h
  · have div := Nat.dvd_sub b a
    have pos : 0 < r * s * f + r * e - (d + r * e) := by omega
    have := Nat.le_of_dvd pos div
    omega
  · have div := Nat.dvd_sub a b
    have pos : 0 < d + r * e - (r * s * f + r * e) := by omega
    have := Nat.le_of_dvd pos div
    omega

end HeightTriple1052

namespace HeightTriple1052

theorem three_dvd {q A V W Z r s t d e f g x y z : ℕ}
    (qa : q ∣ A) (qv : q ∣ V) (qw : q ∣ W) (qz : q ∣ Z)
    (shift : x + 1 = r * V) (step : A + r * e = x * d)
    (shift' : y + 1 = s * W) (step' : A * V + s * f = y * e)
    (shift'' : z + 1 = t * Z) (step'' : A * V * W + t * g = z * f) :
    q ∣ d + r * s * t * g := by
  have a := add_defect qa qv shift step
  have b := add_defect (dvd_mul_of_dvd_left qa V) qw shift' step'
  have c := add_defect (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left qa V) W)
    qz shift'' step''
  have z₀ := Nat.dvd_add a (dvd_mul_of_dvd_right c (r * s))
  rw [show d + r * e + r * s * (f + t * g) =
      r * (e + s * f) + (d + r * s * t * g) by ring] at z₀
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_right b r)).mp z₀

theorem three {q A V W Z r s t d e f g x y z : ℕ}
    (qa : q ∣ A) (qv : q ∣ V) (qw : q ∣ W) (qz : q ∣ Z)
    (shift : x + 1 = r * V) (step : A + r * e = x * d)
    (shift' : y + 1 = s * W) (step' : A * V + s * f = y * e)
    (shift'' : z + 1 = t * Z) (step'' : A * V * W + t * g = z * f)
    (hd : 0 < d) : q ≤ d + r * s * t * g :=
  Nat.le_of_dvd (by omega)
    (three_dvd qa qv qw qz shift step shift' step' shift'' step'')

theorem shift_product {x y z : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) (hz : 3 ≤ z) :
    (x + 1) * (y + 1) * (z + 1) ≤ 4 * (x * y * z) := by
  have a : 3 * (x + 1) ≤ 4 * x := by omega
  have b : 3 * (y + 1) ≤ 4 * y := by omega
  have c : 3 * (z + 1) ≤ 4 * z := by omega
  nlinarith only [Nat.mul_le_mul (Nat.mul_le_mul a b) c, Nat.zero_le (x * y * z)]

end HeightTriple1052

namespace HeightTriple1052

theorem normalize {N J q P A d f R x z V Y : ℝ}
    (hN : 0 ≤ N) (hJ : 0 ≤ J) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hx : 0 < x) (hz : 0 ≤ z)
    (divisor : q ≤ d + R * f) (cost : P ≤ 2 * N * J * q)
    (pre : d * x ≤ 2 * N * A) (post : f * z ≤ 2 * N * A * V)
    (rows : R * V ≤ 4 * Y) :
    P * x ≤ 32 * N ^ 2 * J * A ∨ P * z ≤ 32 * N ^ 2 * J * A * Y := by
  rcases le_total P (4 * N * J * d) with h | h
  · left
    calc
      _ ≤ 4 * N * J * d * x := mul_le_mul_of_nonneg_right h hx.le
      _ = 4 * N * J * (d * x) := by ring
      _ ≤ 4 * N * J * (2 * N * A) := mul_le_mul_of_nonneg_left pre (by positivity)
      _ ≤ _ := by nlinarith only [show 0 ≤ N ^ 2 * J * A by positivity]
  · right
    have b : P ≤ 4 * N * J * R * f := by
      have p := mul_le_mul_of_nonneg_left divisor (show 0 ≤ 2 * N * J by positivity)
      linarith only [cost, p, h]
    calc
      _ ≤ 4 * N * J * R * f * z := mul_le_mul_of_nonneg_right b hz
      _ = 4 * N * J * R * (f * z) := by ring
      _ ≤ 4 * N * J * R * (2 * N * A * V) :=
        mul_le_mul_of_nonneg_left post (by positivity)
      _ = 8 * N ^ 2 * J * A * (R * V) := by ring
      _ ≤ 8 * N ^ 2 * J * A * (4 * Y) :=
        mul_le_mul_of_nonneg_left rows (by positivity)
      _ = _ := by ring

end HeightTriple1052

namespace Neighbor1052
open Finset HeightTriple1052
noncomputable section

variable {n p J H : ℕ} {a b x r d : ℕ → ℕ}

structure IntegralRows (n p J H : ℕ) (a b x r d : ℕ → ℕ) : Prop extends Rows n p J H a b x r d where
  big : 32*n^2*J ≤ H
  odd : ∀ i < n, Odd (d i)
  even : ∀ i < n, Even (r i)
  lower : ∀ i < n, 3 ≤ x i

private theorem pmin (hp : 0 < p) (i j : ℕ) :
    min (p ^ i) (p ^ j) = p ^ min i j := by
  rcases le_total i j with h|h
  · rw [min_eq_left h, min_eq_left (Nat.pow_le_pow_right hp h)]
  · rw [min_eq_right h, min_eq_right (Nat.pow_le_pow_right hp h)]

theorem IntegralRows.cost (t : IntegralRows n p J H a b x r d) {i : ℕ} (hi : i < n) :
    p ^ b i ≤ x i ∧ x i ≤ 2*n*(J*p^a i) ∧ x i ≤ H*(J*p^a i) := by
  obtain ⟨_,hr,hd⟩ := t.row i hi
  have lb := Nat.mul_le_mul_right (p ^ b i) hr
  rw [← t.shift i hi] at lb
  have hx := (Nat.le_mul_of_pos_left (x i) hd).trans (t.tail i hi)
  have hH : 2*n ≤ H := by
    have pos : 0 < J := t.factor
    exact (show 2*n ≤ 32*n^2 by nlinarith).trans
      ((Nat.le_mul_of_pos_right _ pos).trans t.big)
  exact ⟨by omega,hx,hx.trans (Nat.mul_le_mul_right _ hH)⟩

private theorem adapt (t : IntegralRows n p J H a b x r d)
    {i k R V Y Z g : ℕ} (hi : i < n) (hz : 0 < Z) (small : k ≤ b i)
    (head : p ^ min (a i) k ≤ d i + R * g)
    (tail : g*Z ≤ 2*n*(J*p^a i*V)) (shifts : R*V ≤ 4*Y) :
    p^k * x i ≤ H*(J*p^a i) ∨ p^k * Z ≤ H*(J*p^a i)*Y := by
  have hp : 0 < p := lt_trans Nat.zero_lt_one t.base
  have hn : 0 < n := by omega
  have hj := t.factor
  have hx := (t.row i hi).1
  have cost : p^k ≤ 2*n*J*p^min (a i) k := by
    rcases le_total (a i) k with e|e
    · rw [min_eq_left e, mul_assoc (2*n)]
      exact (Nat.pow_le_pow_right hp small).trans
        ((t.cost hi).1.trans (t.cost hi).2.1)
    · rw [min_eq_right e]
      exact Nat.le_mul_of_pos_left _ (by positivity)
  rw [← mul_assoc (2*n)] at tail
  have converted :
      (↑(p^k : ℕ) : ℝ) * x i ≤ 32 * (n:ℝ)^2 * J * (↑(J*p^a i : ℕ) : ℝ) ∨
      (↑(p^k : ℕ) : ℝ) * Z ≤ 32 * (n:ℝ)^2 * J * (↑(J*p^a i : ℕ) : ℝ) * Y :=
    HeightTriple1052.normalize (q := ↑(p ^ min (a i) k : ℕ)) (V := ↑V) (R := ↑R)
      (d := ↑(d i)) (f := ↑g)
      (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by exact_mod_cast head) (by exact_mod_cast cost)
      (by exact_mod_cast t.tail i hi) (by exact_mod_cast tail) (by exact_mod_cast shifts)
  have pre : p^k*x i ≤ 32*n^2*J*(J*p^a i) ∨ p^k*Z ≤ 32*n^2*J*(J*p^a i)*Y := by
    exact_mod_cast converted
  have bd := Nat.mul_le_mul_right (J*p^a i) t.big
  exact pre.imp (fun h => h.trans bd) (fun h => h.trans (Nat.mul_le_mul_right _ bd))

private theorem update (t : IntegralRows n p J H a b x r d)
    {i : ℕ} (hi : i < n) : J * p ^ a (i+1) = J * p ^ a i * p ^ b i := by
  rw [t.update i hi,pow_add,← mul_assoc]

theorem IntegralRows.first (t : IntegralRows n p J H a b x r d)
    (i : ℕ) (hi : i+1 < n) :
    p^b i*x i ≤ H*(J*p^a i) ∨ p^b i*x (i+1) ≤ H*(J*p^a i)*x i := by
  have h : i < n := by omega
  have post := t.tail (i+1) hi
  rw [update t h] at post
  refine adapt t h (t.row (i+1) hi).1 le_rfl (R := r i) ?_ post ?_
  · exact HeightTriple1052.one
      (dvd_mul_of_dvd_right (pow_dvd_pow p (min_le_left ..)) J)
      (pow_dvd_pow p (min_le_right ..)) (t.shift i h) (t.euler i hi) (t.row i h).2.2
  · rw [← t.shift i h]
    have := t.lower i h
    omega

theorem IntegralRows.two (t : IntegralRows n p J H a b x r d)
    (i : ℕ) (hi : i+2 < n) :
    min (p^b i) (p^b (i+1))*x i ≤ H*(J*p^a i) ∨
    min (p^b i) (p^b (i+1))*x (i+2) ≤ H*(J*p^a i)*x i*x (i+1) := by
  have h : i < n := by omega
  have h1 : i+1 < n := by omega
  have post := t.tail (i+2) hi
  rw [update t h1,update t h,mul_assoc (J*p^a i)] at post
  have b1 := t.euler (i+1) hi
  rw [update t h] at b1
  rw [pmin (lt_trans Nat.zero_lt_one t.base),mul_assoc (H*(J*p^a i))]
  refine adapt t h (t.row (i+2) hi).1 (min_le_left ..) (R := r i*r (i+1)) ?_ post ?_
  · exact HeightTriple1052.two
      (dvd_mul_of_dvd_right (pow_dvd_pow p (min_le_left ..)) J)
      (pow_dvd_pow p ((min_le_right ..).trans (min_le_left ..)))
      (pow_dvd_pow p ((min_le_right ..).trans (min_le_right ..)))
      (t.shift i h) (t.euler i h1) (t.shift (i+1) h1) b1 (t.odd i h) (t.even i h)
  · rw [mul_mul_mul_comm,← t.shift i h,← t.shift (i+1) h1]
    have m := Nat.mul_le_mul (show x i + 1 ≤ 2*x i by have := t.lower i h; omega)
      (show x (i+1)+1 ≤ 2*x (i+1) by have := t.lower (i+1) h1; omega)
    nlinarith only [m]

theorem IntegralRows.three (t : IntegralRows n p J H a b x r d)
    (i : ℕ) (hi : i+3 < n) :
    min (p^b i) (min (p^b (i+1)) (p^b (i+2)))*x i ≤ H*(J*p^a i) ∨
    min (p^b i) (min (p^b (i+1)) (p^b (i+2)))*x (i+3) ≤
      H*(J*p^a i)*x i*x (i+1)*x (i+2) := by
  have h : i < n := by omega
  have h1 : i+1 < n := by omega
  have h2 : i+2 < n := by omega
  have post := t.tail (i+3) hi
  rw [update t h2,update t h1,update t h,mul_assoc (J*p^a i),
    mul_assoc (J*p^a i)] at post
  have b1 := t.euler (i+1) h2
  have b2 := t.euler (i+2) hi
  rw [update t h] at b1
  rw [update t h1,update t h] at b2
  have pp : 0 < p := lt_trans Nat.zero_lt_one t.base
  rw [pmin pp (b (i+1)),pmin pp,mul_assoc (H*(J*p^a i)),mul_assoc (H*(J*p^a i))]
  refine adapt t h (t.row (i+3) hi).1 (min_le_left ..) (R := r i*r (i+1)*r (i+2)) ?_ post ?_
  · exact HeightTriple1052.three
      (dvd_mul_of_dvd_right (pow_dvd_pow p (min_le_left ..)) J)
      (pow_dvd_pow p ((min_le_right ..).trans (min_le_left ..)))
      (pow_dvd_pow p ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))
      (pow_dvd_pow p ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))))
      (t.shift i h) (t.euler i h1) (t.shift (i+1) h1) b1
      (t.shift (i+2) h2) b2 (t.row i h).2.2
  · rw [mul_mul_mul_comm, mul_mul_mul_comm (r i) (r (i+1)),
      ← t.shift i h, ← t.shift (i+1) h1, ← t.shift (i+2) h2]
    exact shift_product (t.lower i h) (t.lower (i+1) h1) (t.lower (i+2) h2)

theorem IntegralRows.products (t : IntegralRows n p J H a b x r d) :
    GoldenCut.Products n (height p J H a) (actual x) (power p b) := by
  have pp : 0 < p := lt_trans Nat.zero_lt_one t.base
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i _
    have pos : 0 < H*(J*p^a i) := Nat.mul_pos t.start (Nat.mul_pos t.factor (pow_pos pp _))
    unfold height
    exact_mod_cast show 1 ≤ H*(J*p^a i) from pos
  · intro i h
    unfold height actual power
    exact_mod_cast (show 1 ≤ p^b i ∧ p^b i ≤ x i ∧ x i ≤ H*(J*p^a i)
      from ⟨pow_pos pp _,(t.cost h).1,(t.cost h).2.2⟩)
  · intro i h
    unfold height power
    exact_mod_cast (show H*(J*p^a (i+1)) = H*(J*p^a i)*p^b i by rw [update t h,← mul_assoc H])
  · intro i hi
    unfold height actual power
    exact_mod_cast t.first i hi
  · intro i hi
    unfold height actual power
    exact_mod_cast t.two i hi
  · intro i hi
    unfold height actual power
    exact_mod_cast t.three i hi
end
end Neighbor1052

-- A second comparison by clearing both denominators.

namespace Neighbor1052.Amplified

def G (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => G t k + t ^ k

theorem split (t j k : ℕ) : G t (j+k) = G t j + t ^ j * G t k := by
  induction k with
  | zero => simp [G]
  | succ k ih =>
    rw [← Nat.add_assoc,G,ih,G,pow_add]
    ring

theorem telescoping {d R X t : ℕ} (hs : X + 1 = t) (st : R = X * d) (k : ℕ) :
    d + R * G t k = t ^ k * d := by
  induction k with
  | zero => simp [G]
  | succ k ih =>
    rw [G,mul_add,← add_assoc,ih,pow_succ,st,← hs]
    ring

theorem power_cut {J p a b r X d e : ℕ}
    (shift : X + 1 = r * p ^ b) (step : J * p ^ a + r * e = X * d)
    (k : ℕ) : p ^ min a (k*b) ∣ d + r * e * G (r * p ^ b) k := by
  have eq := telescoping shift step k
  rw [add_mul,show d + (J * p ^ a * G (r * p ^ b) k + r * e * G (r * p ^ b) k) =
    J * p ^ a * G (r * p ^ b) k + (d + r * e * G (r * p ^ b) k) by ring,
    mul_pow,← pow_mul,mul_comm b k] at eq
  have dvd : p ^ min a (k*b) ∣ J * p ^ a * G (r * p ^ b) k :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow p (min_le_left _ _)) J) _
  apply (Nat.dvd_add_right dvd).mp
  rw [eq]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow p (min_le_right _ _)) _) _

theorem cleared {p a b c J r s X Y d e f : ℕ}
    (pos : 0 < p) (hd : 0 < d)
    (shift : X+1 = r*p^b) (shift' : Y+1 = s*p^c)
    (step : J*p^a + r*e = X*d) (step' : J*p^a*p^b + s*f = Y*e)
    (j h k : ℕ) :
    let Q := p ^ min (min (a+h*c) ((j+k)*b+h*c)) (j*b+(a+b))
    let B := s^h * p^(h*c) * (d + r*e*G (r*p^b) j) +
        r^(j+1) * G (r*p^b) k * p^(j*b) * (e + s*f*G (s*p^c) h)
    Q ∣ B ∧ Q ≤ B := by
  let Q := p ^ min (min (a+h*c) ((j+k)*b+h*c)) (j*b+(a+b))
  let R := r^(j+1)*G (r*p^b) k
  let T := G (s*p^c) h
  let B := s^h * p^(h*c) * (d + r*e*G (r*p^b) j) + R*p^(j*b)*(e+s*f*T)
  have eq : e + s*f*T + J*p^(a+b)*T = s^h*p^(h*c)*e := by
    have t := telescoping shift' step' h
    rw [mul_pow,← pow_mul,mul_comm c h] at t
    rw [← t,pow_add]
    unfold T
    ring
  have aux : B + R*J*T*p^(j*b+(a+b)) =
      s^h*p^(h*c)*(d+r*e*G (r*p^b) (j+k)) := by
    unfold B
    calc
      _ = s^h*p^(h*c)*(d+r*e*G (r*p^b) j) +
          R*p^(j*b)*(e+s*f*T+J*p^(a+b)*T) := by rw [pow_add p (j*b)]; ring
      _ = _ := by
        rw [eq,split,mul_pow r (p^b),← pow_mul,mul_comm b j]
        unfold R
        rw [pow_succ r j]
        ring
  have dv : Q ∣ B := by
    have rest : Q ∣ R*J*T*p^(j*b+(a+b)) :=
      dvd_mul_of_dvd_right (pow_dvd_pow p (min_le_right ..)) _
    apply (Nat.dvd_add_left rest).mp
    rw [aux,mul_assoc]
    refine (pow_dvd_pow p (min_le_left _ _)).trans (dvd_mul_of_dvd_right ?_ _)
    rw [show min (a+h*c) ((j+k)*b+h*c) = h*c + min a ((j+k)*b) by omega,pow_add]
    exact Nat.mul_dvd_mul (dvd_refl _) (power_cut shift step (j+k))
  have hs : 0 < s := by
    by_contra! h0
    rw [show s = 0 by omega,zero_mul] at shift'
    omega
  have hl : 0 < B := (Nat.mul_pos (Nat.mul_pos (pow_pos hs h) (pow_pos pos (h*c)))
    (hd.trans_le (Nat.le_add_right _ _))).trans_le (Nat.le_add_right _ _)
  exact ⟨dv, Nat.le_of_dvd hl dv⟩

end Neighbor1052.Amplified

namespace Neighbor1052
noncomputable section

private lemma score {u v w x y z E α κ d e f r s q : ℝ}
    (pos : 0 ≤ α) (fee : 0 ≤ E) (scale : 5*α+κ ≤ 0)
    (sorted : x ≤ y) (vu : v ≤ u)
    (l : r ≤ α+x-v) (m : s ≤ α+y-w)
    (dx : d ≤ u-x+κ) (ey : e ≤ u+v-y+κ) (fz : f ≤ u+v+w-z+κ)
    (lo : min (min (u-E+w) (v+w)) (u-E+v) ≤ q)
    (hi : q ≤ α+max (s+w+d) (r+(α+max e (s+f)))) :
    Window1052.linear u x v y w z E := by
  have key : q ≤ u+y-x ∨ q ≤ u+x+y-z := by
    rw [← sub_le_iff_le_add',le_max_iff] at hi
    rcases hi with a|a
    · exact Or.inl (by linarith only [a,m,dx,pos,scale])
    · rw [← sub_le_iff_le_add',← sub_le_iff_le_add',le_max_iff] at a
      rcases a with b|b
      · exact Or.inl (by linarith only [b,l,ey,sorted,scale,pos])
      · exact Or.inr (by linarith only [b,l,m,fz,pos,scale])
  unfold Window1052.linear
  rw [min_le_iff,min_le_iff] at lo
  rcases lo with (a|a)|a <;> rcases key with k|k <;> first
    | exact Or.inl (by linarith only [a,k,vu,fee])
    | exact Or.inr (Or.inl (by linarith only [a,k,vu,fee]))
    | exact Or.inr (Or.inr (Or.inl (by linarith only [a,k,vu,fee])))
    | exact Or.inr (Or.inr (Or.inr (by linarith only [a,k,vu,fee])))

private lemma logmin {p : ℕ} (h : 0 < p) (i j : ℕ) :
    min (L (p^i)) (L (p^j)) = L (p^min i j) := by
  rcases le_total i j with t|t
  · rw [min_eq_left t,min_eq_left (log_le (pow_pos h _) (Nat.pow_le_pow_right h t))]
  · rw [min_eq_right t,min_eq_right (log_le (pow_pos h _) (Nat.pow_le_pow_right h t))]

variable {n p J H : ℕ} {a b x r d : ℕ → ℕ}

set_option maxHeartbeats 1000000 in
theorem IntegralRows.linear (t : IntegralRows n p J H a b x r d)
    (sort : ∀ i, i+1<n → x i ≤ x (i+1)) (i : ℕ) (hi : i+2<n) :
    Window1052.linear (Real.log (height p J H a i)) (Real.log (actual x i))
      (Real.log (power p b i)) (Real.log (actual x (i+1)))
      (Real.log (power p b (i+1))) (Real.log (actual x (i+2))) (L (H*J)) := by
  have i0 : i<n := by omega
  have i1 : i+1<n := by omega
  obtain ⟨hx,r2,hd⟩ := t.row i i0
  obtain ⟨hy,s2,he⟩ := t.row (i+1) i1
  obtain ⟨hz,_,hf⟩ := t.row (i+2) hi
  have hr : 0 < r i := by omega
  have hs : 0 < r (i+1) := by omega
  have hp : 0 < p := lt_trans Nat.zero_lt_one t.base
  have hn : 0 < n := by omega
  have hh := t.start
  have hj := t.factor
  have nxt : J*p^a (i+1)=J*p^a i*p^b i := by rw [t.update i i0,pow_add,mul_assoc]
  have third : J*p^a (i+2)=J*p^a i*p^b i*p^b (i+1) := by
    rw [t.update (i+1) i1,pow_add,←mul_assoc,nxt]
  have post := t.euler (i+1) hi
  have y1 := t.tail (i+1) i1
  have y2 := t.tail (i+2) hi
  rw [nxt] at post y1
  rw [third] at y2
  let q := min (min (a i+b (i+1)) (b i+b (i+1))) (a i+b i)
  have bound : p^q ≤ r (i+1)*p^b (i+1)*d i + r i*(d (i+1)+r (i+1)*d (i+2)) := by
    simpa only [q,Amplified.G,zero_add,add_zero,zero_mul,mul_zero,one_mul,mul_one,pow_zero,pow_one] using
      (Amplified.cleared hp hd (t.shift i i0) (t.shift (i+1) i1) (t.euler i i1) post 0 1 1).2
  have A := plus he (Nat.mul_pos hs hf) (Nat.add_pos_left he _) (le_refl _)
  have B := plus (Nat.mul_pos (Nat.mul_pos hs (pow_pos hp (b (i+1)))) hd)
    (Nat.mul_pos hr (Nat.add_pos_left he _)) (pow_pos hp q) bound
  rw [log_mul hs hf] at A
  rw [log_mul (by positivity) hd,log_mul hs (pow_pos hp _),
    log_mul hr (by positivity)] at B
  have hi' := B.trans (add_le_add_right
    (max_le_max le_rfl (add_le_add_right A (L (r i)))) (L 2))
  have dx := tail_bound hd hn (by positivity) hh hx (t.tail i i0)
  have ey := tail_bound he hn (by positivity) hh hy y1
  have fz := tail_bound hf hn (by positivity) hh hz y2
  rw [←mul_assoc H,log_mul (by positivity) (by positivity)] at ey
  rw [←mul_assoc H,←mul_assoc H,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at fz
  have h2 : 0 ≤ L 2 := Real.log_nonneg (by norm_num)
  have fee : 0 ≤ L (H*J) := Real.log_nonneg (by exact_mod_cast show 1 ≤ H*J from Nat.mul_pos hh hj)
  have scale : 5*L 2 + (L (2*n)-L H) ≤ 0 := by
    have v := log_le (show 0 < 2^5*(2*n) by positivity)
      (show 2^5*(2*n) ≤ H by linarith only [t.scale (by omega)])
    rw [log_mul (by positivity) (by positivity),log_pow] at v
    norm_num at v
    linarith
  have cp := t.cost i0
  have vu := log_le (pow_pos hp _) (cp.1.trans cp.2.2)
  change Window1052.linear (L (H*(J*p^a i))) (L (x i)) (L (p^b i)) (L (x (i+1)))
    (L (p^b (i+1))) (L (x (i+2))) (L (H*J))
  refine score h2 fee scale (log_le hx (sort i i1)) vu
    (shift_bound hx hr (pow_pos hp _) (t.shift i i0))
    (shift_bound hy hs (pow_pos hp _) (t.shift (i+1) i1)) dx ey fz ?_ hi'
  have e : L (H*(J*p^a i)) - L (H*J) = L (p^a i) := by
    rw [←mul_assoc,log_mul (by positivity) (by positivity),add_sub_cancel_left]
  rw [e,←log_mul (by positivity) (by positivity),←pow_add,
    ←log_mul (by positivity) (by positivity),←pow_add,
    ←log_mul (by positivity) (by positivity),←pow_add,logmin hp,logmin hp]

end
end Neighbor1052

-- Tail bounds and allocation of factors of the shifts.

namespace Neighbor1052

variable {n : ℕ} {A B x r : ℕ → ℕ}

structure Balance (n : ℕ) (A B x r : ℕ → ℕ) : Prop where
  row : ∀ i < n, 0 < x i ∧ 0 < r i
  sorted : ∀ i, i+1 < n → x i ≤ x (i+1)
  start : B 0 ≤ 2*A 0
  finish : B n = A n
  num : ∀ i < n, r i * A (i+1) = A i * (x i+1)
  den : ∀ i < n, r i * B (i+1) = B i * x i

theorem Balance.half (s : Balance n A B x r) (i : ℕ) (hi : i ≤ n) :
    B i ≤ 2*A i := by
  induction i with
  | zero => exact s.start
  | succ i ih =>
    have e : i < n := by omega
    apply le_of_mul_le_mul_left _ (s.row i e).2
    rw [s.den i e, mul_left_comm (r i), s.num i e]
    nlinarith only [Nat.mul_le_mul_right (x i) (ih e.le), Nat.zero_le (A i)]

theorem Balance.lower (s : Balance n A B x r) (i : ℕ) (hi : i ≤ n) :
    A i ≤ B i := by
  suffices ∀ k j : ℕ, j+k = n → A j ≤ B j from this (n-i) i (by omega)
  intro k
  induction k with
  | zero =>
    intro j hj
    simp only [Nat.add_zero] at hj
    rw [hj, s.finish]
  | succ k ih =>
    intro j hj
    have h : j < n := by omega
    have t := Nat.mul_le_mul_left (r j) (ih (j+1) (by omega))
    rw [s.num j h,s.den j h] at t
    apply le_of_mul_le_mul_right _ (s.row j h).1
    nlinarith only [t,Nat.zero_le (A j)]

def deficit (A B : ℕ → ℕ) (i : ℕ) := B i - A i

theorem Balance.step (s : Balance n A B x r) (i : ℕ) (hi : i < n) :
    A i+r i * deficit A B (i+1) = x i * deficit A B i := by
  have cur : A i+deficit A B i = B i := Nat.add_sub_of_le (s.lower i hi.le)
  have nxt : A (i+1)+deficit A B (i+1) = B (i+1) :=
    Nat.add_sub_of_le (s.lower (i+1) hi)
  have eq := s.den i hi
  rw [← cur,← nxt,mul_add,s.num i hi] at eq
  nlinarith only [eq]

theorem Balance.remainder (s : Balance n A B x r) (i : ℕ) (hi : i < n) :
    deficit A B i * (x i+1) ≤ (n-i) * B i := by
  suffices ∀ k j : ℕ, j+k+1 = n → deficit A B j*(x j+1) ≤ (n-j)*B j from
    this (n-i-1) i (by omega)
  intro k
  induction k with
  | zero =>
    intro j hj
    have e : j+1=n := by omega
    have z : deficit A B (j+1)=0 := by rw [e,deficit,s.finish,Nat.sub_self]
    have t := s.step j (by omega)
    rw [z,mul_zero,add_zero] at t
    rw [show n-j=1 by omega,one_mul]
    have m : A j+deficit A B j = B j := Nat.add_sub_of_le (s.lower j (by omega))
    nlinarith only [t,m]
  | succ k ih =>
    intro j hj
    have h : j+1 < n := by omega
    have t := s.step j (by omega)
    have t' : A j+deficit A B j = B j := Nat.add_sub_of_le (s.lower j (by omega))
    have a : deficit A B (j+1)*x j ≤ (n-(j+1))*B (j+1) := by
      apply le_trans _ (ih (j+1) (by omega))
      exact Nat.mul_le_mul_left _ ((s.sorted j h).trans (Nat.le_succ _))
    have b : r j * deficit A B (j+1) ≤ (n-(j+1))*B j := by
      apply le_of_mul_le_mul_right _ (s.row j (by omega)).1
      rw [mul_assoc, mul_assoc (n-(j+1)), ← s.den j (by omega), mul_left_comm (n-(j+1))]
      exact Nat.mul_le_mul_left _ a
    rw [show n-j=n-(j+1)+1 by omega,add_mul,one_mul]
    nlinarith only [t,t',b]

theorem Balance.tail (s : Balance n A B x r) (i : ℕ) (hi : i < n) :
    deficit A B i * x i ≤ 2*n*A i := by
  calc
    _ ≤ deficit A B i * (x i+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    _ ≤ _ := s.remainder i hi
    _ ≤ n*(2*A i) := Nat.mul_le_mul (Nat.sub_le ..) (s.half i hi.le)
    _ = _ := by ring

end Neighbor1052

namespace Neighbor1052
open Finset
noncomputable section

structure Allocation (n p J T : ℕ) (a b x r : ℕ → ℕ) : Prop where
  npos : 0 < n
  base : 1 < p
  pOdd : Odd p
  jOdd : Odd J
  row : ∀ i < n, 3 ≤ x i ∧ 2 ≤ r i ∧ Even (r i)
  sorted : ∀ i, i+1 < n → x i ≤ x (i+1)
  shift : ∀ i < n, x i+1 = r i * p ^ b i
  update : ∀ i < n, a (i+1) = a i + b i
  start : T ≤ 2*(J*p^a 0)
  paid : ∀ i < n, (∏ j ∈ range i, r j) ∣ T * ∏ j ∈ range i, x j
  finish : T * (∏ j ∈ range n, x j) = (J*p^a n) * ∏ j ∈ range n, r j

def denAt (T : ℕ) (x r : ℕ → ℕ) (i : ℕ) :=
  (T * ∏ j ∈ range i, x j) / (∏ j ∈ range i, r j)
def numAt (J p : ℕ) (a : ℕ → ℕ) (i : ℕ) := J*p^a i

variable {n p J T : ℕ} {a b x r : ℕ → ℕ}

theorem Allocation.cost (s : Allocation n p J T a b x r) {i : ℕ} (hi : i ≤ n) :
    0 < ∏ j ∈ range i, r j := by
  apply prod_pos
  intro j hj
  exact lt_of_lt_of_le (by decide : 0 < 2) (s.row j ((mem_range.mp hj).trans_le hi)).2.1

theorem Allocation.cancel (s : Allocation n p J T a b x r) (i : ℕ) (hi : i ≤ n) :
    denAt T x r i * (∏ j ∈ range i, r j) = T * ∏ j ∈ range i, x j := by
  apply Nat.div_mul_cancel
  rcases hi.eq_or_lt with h|h
  · rw [h,s.finish]
    exact dvd_mul_left _ _
  exact s.paid i h

theorem Allocation.balance (s : Allocation n p J T a b x r) :
    Balance n (numAt J p a) (denAt T x r) x r := by
  refine ⟨fun i hi => ⟨lt_of_lt_of_le (by decide : 0 < 3) (s.row i hi).1,
    lt_of_lt_of_le (by decide : 0 < 2) (s.row i hi).2.1⟩,s.sorted,?_,?_,?_,?_⟩
  · simpa [denAt,numAt] using s.start
  · apply mul_right_cancel₀ (s.cost (i:=n) le_rfl).ne'
    rw [s.cancel _ le_rfl,s.finish]
    rfl
  · intro i hi
    unfold numAt
    rw [s.shift i hi,s.update i hi,pow_add]
    ring
  · intro i hi
    have hn := s.cancel (i+1) hi
    rw [prod_range_succ,prod_range_succ] at hn
    apply mul_right_cancel₀ (s.cost hi.le).ne'
    calc
      _ = denAt T x r (i+1) * ((∏ j ∈ range i, r j)*r i) := by ring
      _ = T*((∏ j ∈ range i, x j)*x i) := hn
      _ = _ := by rw [← mul_assoc,← s.cancel i hi.le]; ring

theorem Allocation.odd (s : Allocation n p J T a b x r) (i : ℕ) (hi : i < n) :
    Odd (deficit (numAt J p a) (denAt T x r) i) := by
  have ha : Odd (numAt J p a i) := s.jOdd.mul s.pOdd.pow
  have e := (s.row i hi).2.2.mul_right (deficit (numAt J p a) (denAt T x r) (i+1))
  have h := ha.add_even e
  rw [s.balance.step i hi] at h
  exact (Nat.odd_mul.mp h).2

theorem Allocation.rows (s : Allocation n p J T a b x r) :
    Rows n p J (32*n^2*J) a b x r (deficit (numAt J p a) (denAt T x r)) := by
  have hn := s.npos
  have hj : 0 < J := by have := s.jOdd; rw [Nat.odd_iff] at this; omega
  refine ⟨s.base,hj,by positivity,?_,?_,s.shift,s.update,?_,s.balance.tail⟩
  · intro h
    calc
      64*n ≤ 32*n^2 := by nlinarith
      _ ≤ _ := Nat.le_mul_of_pos_right _ hj
  · intro i hi
    have odd := Nat.odd_iff.mp (s.odd i hi)
    exact ⟨lt_of_lt_of_le (by decide : 0 < 3) (s.row i hi).1, (s.row i hi).2.1, by omega⟩
  · intro i hi
    exact s.balance.step i (by omega)
end
end Neighbor1052

namespace Neighbor1052
noncomputable section
open Finset

def missing (T : ℕ) (x r : ℕ → ℕ) (i : ℕ) :=
  let R := ∏ j ∈ range i, r j
  R / R.gcd (T * ∏ j ∈ range i, x j)
def multiplier (n T : ℕ) (x r : ℕ → ℕ) : ℕ := (range n).lcm (missing T x r)

theorem denominator {R Y M : ℕ} (hp : 0 < R) :
    R / R.gcd Y ∣ M ↔ R ∣ Y*M := by
  rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left R Y) (Nat.gcd_pos_of_pos_left Y hp)]
  constructor
  · intro h
    exact h.trans (Nat.mul_dvd_mul_right (Nat.gcd_dvd_right R Y) M)
  · intro h
    have g := Nat.dvd_gcd (show R ∣ R*M from dvd_mul_right ..) h
    rwa [Nat.gcd_mul_right] at g

variable {n p K T : ℕ} {b x r : ℕ → ℕ}

theorem minimal (hr : ∀ i < n, 0 < r i) (M : ℕ) :
    multiplier n T x r ∣ M ↔
      ∀ i < n, (∏ j ∈ range i, r j) ∣ (M*T)*(∏ j ∈ range i, x j) := by
  unfold multiplier
  rw [Finset.lcm_dvd_iff]
  apply forall_congr'
  intro i
  rw [mem_range]
  apply forall_congr'
  intro hi
  have h : 0 < ∏ j ∈ range i, r j :=
    prod_pos fun j hj => hr j ((mem_range.mp hj).trans hi)
  change (∏ j ∈ range i, r j) / Nat.gcd _ (T * ∏ j ∈ range i, x j) ∣ M ↔ _
  rw [denominator h, mul_comm (T * _), ← mul_assoc]

structure Euler (n p K T : ℕ) (b x r : ℕ → ℕ) : Prop where
  npos : 0 < n
  base : 1 < p
  pOdd : Odd p
  kOdd : Odd K
  row : ∀ i < n, 3 ≤ x i ∧ 2 ≤ r i ∧ Even (r i)
  sorted : ∀ i, i+1 < n → x i ≤ x (i+1)
  shift : ∀ i < n, x i+1 = r i*p^b i
  start : T ≤ 2*K
  balance : T * (∏ i ∈ range n, x i) = K * ∏ i ∈ range n, (x i+1)

theorem Euler.modulus_odd (s : Euler n p K T b x r) :
    Odd (multiplier n T x r) := by
  have pr (i : ℕ) (hi : i < n) := lt_of_lt_of_le (by decide : 0 < 2) (s.row i hi).2.1
  have d : multiplier n T x r ∣ ∏ j ∈ range n, x j := by
    apply (minimal pr _).mpr
    intro i hi
    have h : (∏ j ∈ range i, r j) ∣ T * ∏ j ∈ range n, x j := by
      rw [s.balance]
      apply dvd_mul_of_dvd_right
      apply dvd_trans (prod_dvd_prod_of_subset _ _ (fun j => r j) (range_mono hi.le))
      apply prod_dvd_prod_of_dvd
      intro j hj
      rw [s.shift j (mem_range.mp hj)]
      exact dvd_mul_right ..
    rw [mul_comm _ T]
    exact dvd_mul_of_dvd_left h _
  have o (j : ℕ) (hj : j < n) : Odd (x j) := by
    have e := (s.row j hj).2.2.mul_right (p^b j)
    rw [← s.shift j hj,Nat.even_iff] at e
    rw [Nat.odd_iff]
    omega
  have all (i : ℕ) (hi : i ≤ n) : Odd (∏ j ∈ range i, x j) := by
    induction i with
    | zero => rw [range_zero,prod_empty];exact odd_one
    | succ i ih =>
      rw [prod_range_succ]
      exact (ih (by omega)).mul (o i hi)
  obtain ⟨k,hk⟩ := d
  have hn := all n le_rfl
  rw [hk] at hn
  exact (Nat.odd_mul.mp hn).1

def acc (b : ℕ → ℕ) (i : ℕ) := ∑ j ∈ range i, b j

theorem Euler.allocate (s : Euler n p K T b x r) :
    Allocation n p (multiplier n T x r*K) (multiplier n T x r*T) (acc b) b x r := by
  let M := multiplier n T x r
  have pr (i : ℕ) (hi : i < n) := lt_of_lt_of_le (by decide : 0 < 2) (s.row i hi).2.1
  refine ⟨s.npos,s.base,s.pOdd,s.modulus_odd.mul s.kOdd,s.row,s.sorted,s.shift,
    fun i _ => sum_range_succ _ _,?_,(minimal pr M).mp dvd_rfl,?_⟩
  · simpa [acc,mul_left_comm M 2] using Nat.mul_le_mul_left M s.start
  · have e : (∏ i ∈ range n, (x i+1)) = (∏ i ∈ range n, r i) * p^acc b n := by
      calc
        _ = ∏ i ∈ range n, (r i*p^b i) := prod_congr rfl fun i hi => s.shift i (mem_range.mp hi)
        _ = _ := by rw [prod_mul_distrib, prod_pow_eq_pow_sum]; rfl
    rw [mul_assoc, s.balance,e]
    ring
end
end Neighbor1052

namespace Neighbor1052
open Finset
noncomputable section

def incoming (p : ℕ) (x : ℕ → ℕ) (i : ℕ) : ℕ := (x i+1).factorization p
def paidPart (p : ℕ) (x : ℕ → ℕ) (i : ℕ) : ℕ := (x i+1) / p^incoming p x i

theorem split (p : ℕ) (x : ℕ → ℕ) (i : ℕ) :
    x i + 1 = paidPart p x i * p ^ incoming p x i :=
  (Nat.div_mul_cancel (show p ^ incoming p x i ∣ x i+1 from Nat.ordProj_dvd _ _)).symm

theorem even_paid {p : ℕ} (op : Odd p) {x : ℕ → ℕ} {i : ℕ} (hx : Odd (x i)) :
    2 ≤ paidPart p x i ∧ Even (paidPart p x i) := by
  have e : Even (x i + 1) := hx.add_odd odd_one
  rw [split p x i] at e
  have eh : Even (paidPart p x i) := by
    by_contra h
    have odd : Odd (paidPart p x i) := Nat.odd_iff.mpr (by rw [Nat.even_iff] at h; omega)
    have prod : Odd (paidPart p x i * p^incoming p x i) := odd.mul op.pow
    rw [Nat.odd_iff] at prod
    rw [Nat.even_iff] at e
    omega
  refine ⟨?_,eh⟩
  have h0 : paidPart p x i ≠ 0 := by
    intro h
    have t := split p x i
    rw [h, zero_mul] at t
    omega
  rw [Nat.even_iff] at eh
  omega
end
end Neighbor1052

-- The sorted exact odd prime powers of the actual integer.

namespace Neighbor1052.Physical
open Finset
open OMA.R_Erdos1052_erdos_1052_R1
noncomputable section

def primes (n : ℕ) : Finset ℕ := n.primeFactors.erase 2
def block (n q : ℕ) := q ^ n.factorization q

theorem block_inj (n : ℕ) : Set.InjOn (block n) ↑(primes n) := by
  intro p hp q hq he
  obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp (mem_erase.mp hp).2
  have d : p ∣ block n p := dvd_pow_self p (pr.factorization_pos_of_dvd nz dv).ne'
  rw [he] at d
  exact (Nat.prime_dvd_prime_iff_eq pr
    (Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2)).mp (pr.dvd_of_dvd_pow d)

def listing (n : ℕ) : Fin (primes n).card ↪o ℕ :=
  ((primes n).image (block n)).orderEmbOfFin (card_image_of_injOn (block_inj n))

def x (n i : ℕ) : ℕ :=
  if hi : i < (primes n).card then listing n ⟨i,hi⟩ else 1

theorem sorted (n i : ℕ) (hi : i+1 < (primes n).card) : x n i < x n (i+1) := by
  simp only [x, dif_pos hi, dif_pos (show i < (primes n).card by omega)]
  exact (listing n).strictMono (Fin.mk_lt_mk.mpr (by omega))

theorem rows (n i : ℕ) (hi : i < (primes n).card) : 3 ≤ x n i ∧ Odd (x n i) := by
  have m : x n i ∈ (primes n).image (block n) := by
    rw [x, dif_pos hi]
    exact orderEmbOfFin_mem _ _ _
  obtain ⟨p,hp,eq⟩ := mem_image.mp m
  obtain ⟨ne,h⟩ := mem_erase.mp hp
  obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp h
  rw [← eq]
  refine ⟨?_,(pr.odd_of_ne_two ne).pow⟩
  have lb := pr.two_le
  exact (show 3 ≤ p by omega).trans
    (Nat.le_of_dvd (pow_pos pr.pos _) (dvd_pow_self p (pr.factorization_pos_of_dvd nz dv).ne'))

theorem reindex (n : ℕ) (f : ℕ → ℕ) :
    (∏ i ∈ range (primes n).card, f (x n i)) = ∏ q ∈ primes n, f (block n q) := by
  rw [← Fin.prod_univ_eq_prod_range]
  calc
    _ = ∏ i : Fin (primes n).card, f (listing n i) := by
      refine prod_congr rfl fun i _ => ?_
      simp only [x,dif_pos i.isLt,Fin.eta]
    _ = ∏ v ∈ univ.image (listing n), f v := by
      rw [prod_image (listing n).injective.injOn]
    _ = _ := by rw [listing,image_orderEmbOfFin_univ,prod_image (block_inj n)]

variable {n p : ℕ}

private theorem prod_ppow_eq {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.prod_factorization_eq_prod_primeFactors]
  exact Nat.prod_factorization_pow_eq_self hn

theorem size_le (hn : Erdos1052.IsUnitaryPerfect n) :
    (primes n).card ≤ n.factorization 2 + 1 := by
  have d : 2 ^ (primes n).card ∣ 2*n := by
    rw [← prod_eq_two_mul hn]
    refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ _ (erase_subset 2 n.primeFactors))
    rw [← prod_const]
    apply prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨ne,hm⟩ := mem_erase.mp hp
    exact even_iff_two_dvd.mp (odd_one.add_odd
      ((Nat.prime_of_mem_primeFactors hm).odd_of_ne_two ne).pow)
  have a := (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hn.2.ne')).mp d
  simpa [Nat.factorization_mul (show 2 ≠ (0:ℕ) by decide) hn.2.ne',
    Nat.prime_two.factorization, Nat.add_comm] using a

theorem two_mem (hn : Erdos1052.IsUnitaryPerfect n) : 2 ∈ n.primeFactors := by
  have h := prod_eq_two_mul hn
  by_contra m
  have c := size_le hn
  rw [primes,erase_eq_of_notMem m,Nat.factorization_eq_zero_of_not_dvd
    (show ¬2 ∣ n from fun d => m (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d,hn.2.ne'⟩))] at c
  by_cases e : n.primeFactors = ∅
  · rw [e,prod_empty] at h
    omega
  have a := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  obtain ⟨q,eq⟩ := card_eq_one.mp (show n.primeFactors.card = 1 by omega)
  have t := prod_ppow_eq hn.2.ne'
  rw [eq,prod_singleton] at t
  rw [eq,prod_singleton,t] at h
  have en : n = 1 := by omega
  simp [en] at e

theorem odd_product (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ^ n.factorization 2 * (∏ i ∈ range (primes n).card, x n i) = n := by
  rw [reindex n (fun z => z)]
  exact (mul_prod_erase _ (block n) (two_mem hn)).trans (prod_ppow_eq hn.2.ne')

theorem full (hn : Erdos1052.IsUnitaryPerfect n) :
    (2 * 2 ^ n.factorization 2) * (∏ i ∈ range (primes n).card, x n i) =
      (2 ^ n.factorization 2 + 1) * ∏ i ∈ range (primes n).card, (x n i+1) := by
  rw [mul_assoc,odd_product hn, ← prod_eq_two_mul hn, reindex n (fun z => z+1)]
  simp only [block,add_comm _ 1,primes]
  exact (mul_prod_erase _ _ (two_mem hn)).symm

theorem size_pos (hn : Erdos1052.IsUnitaryPerfect n) : 0 < (primes n).card := by
  by_contra! h
  have f := full hn
  rw [Nat.eq_zero_of_le_zero h,range_zero,prod_empty,prod_empty] at f
  have t := Nat.prime_two.factorization_pos_of_dvd hn.2.ne'
    (Nat.mem_primeFactors.mp (two_mem hn)).2.1
  have pw := one_lt_pow₀ (show 1 < (2:ℕ) by decide) t.ne'
  omega

def cost (n p : ℕ) : ℕ :=
  multiplier (primes n).card (2 * 2 ^ n.factorization 2) (x n) (paidPart p (x n))

theorem cost_iff {q k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (op : Odd p)
    (hq : q ∈ primes n) (hk : k < (primes n).card) (eq : x n k = block n q) (e : ℕ) :
    q^e ∣ cost n p ↔ q^e ∣ ∏ j ∈ range k, paidPart p (x n) j := by
  let T := 2 * 2 ^ n.factorization 2
  let R (i : ℕ) := ∏ j ∈ range i, paidPart p (x n) j
  let X (i : ℕ) := ∏ j ∈ range i, x n j
  let N := (primes n).card
  let D := ∏ v ∈ (primes n).erase q, block n v
  have hq' := Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2
  have cd : Nat.Coprime q D := by
    apply Nat.coprime_prod_right_iff.mpr
    intro v hv
    obtain ⟨hne,hv'⟩ := mem_erase.mp hv
    have h := Nat.prime_of_mem_primeFactors (mem_erase.mp hv').2
    exact (hq'.coprime_iff_not_dvd.mpr (fun d =>
      hne ((Nat.prime_dvd_prime_iff_eq hq' h).mp d).symm)).pow_right _
  have ct : Nat.Coprime q T := by
    have c := hq'.coprime_iff_not_dvd.mpr (show ¬ q ∣ 2 from fun d =>
      (mem_erase.mp hq).1 ((Nat.prime_dvd_prime_iff_eq hq' Nat.prime_two).mp d))
    exact c.mul_right (c.pow_right _)
  have dec : X N = D * x n k := by
    rw [eq]
    exact (reindex n (fun z => z)).trans (prod_erase_mul _ (block n) hq).symm
  have pos (i : ℕ) (hi : i < N) : 0 < paidPart p (x n) i :=
    (by decide : 0 < (2:ℕ)).trans_le (even_paid op (rows n i hi).2).1
  have bound : cost n p ∣ D * R k := by
    apply (minimal pos _).mpr
    intro i hi
    change R i ∣ D * R k * T * X i
    by_cases l : i ≤ k
    · have u : R i ∣ R k := prod_dvd_prod_of_subset _ _ _ (range_mono l)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right u _) _) _
    have u : R i ∣ T * X N := by
      change R i ∣ (2 * 2 ^ n.factorization 2) * (∏ j ∈ range (primes n).card, x n j)
      rw [full hn]
      apply dvd_mul_of_dvd_right
      apply dvd_trans (prod_dvd_prod_of_subset _ _ (paidPart p (x n)) (range_mono hi.le))
      apply prod_dvd_prod_of_dvd
      exact fun j _ => Nat.ordCompl_dvd _ _
    rw [dec] at u
    have d : x n k ∣ X i := dvd_prod_of_mem (x n) (mem_range.mpr (by omega))
    apply u.trans
    rw [show D * R k * T * X i = T * (D * (R k * X i)) by ring]
    exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right d _))
  constructor
  · intro h
    exact (cd.pow_left e).dvd_of_dvd_mul_left (h.trans bound)
  · intro h
    have u : X k * x n k ∣ D * x n k := by
      rw [← dec]
      change (∏ j ∈ range k, x n j) * x n k ∣ X N
      rw [← prod_range_succ]
      exact prod_dvd_prod_of_subset _ _ _ (range_mono hk)
    have px := (show 0 < (3:ℕ) by decide).trans_le (rows n k hk).1
    have dv : X k ∣ D := Nat.dvd_of_mul_dvd_mul_right px u
    have cx := cd.coprime_dvd_right dv
    have t : R k ∣ cost n p * T * X k := (minimal pos _).mp dvd_rfl k hk
    exact (ct.pow_left e).dvd_of_dvd_mul_right
      ((cx.pow_left e).dvd_of_dvd_mul_right (h.trans t))

theorem index_exists {q : ℕ} (hq : q ∈ primes n) :
    ∃ k < (primes n).card, x n k = block n q := by
  have m : block n q ∈ Set.range (listing n) := by
    rw [listing,range_orderEmbOfFin]
    exact mem_image_of_mem _ hq
  obtain ⟨k, hk⟩ := m
  exact ⟨k.val,k.isLt,by simpa only [x,dif_pos k.isLt,Fin.eta] using hk⟩

theorem omitted (hn : Erdos1052.IsUnitaryPerfect n) (op : Odd p)
    (hm : p ∈ primes n) : ¬ p ∣ cost n p := by
  obtain ⟨k,hk,eq⟩ := index_exists hm
  have hp := Nat.prime_of_mem_primeFactors (mem_erase.mp hm).2
  have c : Nat.Coprime p (∏ j ∈ range k, paidPart p (x n) j) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro j _
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (Nat.succ_ne_zero _))
  have t := cost_iff hn op hm hk eq 1
  rw [pow_one] at t
  exact fun h => hp.coprime_iff_not_dvd.mp c (t.mp h)

end
end Neighbor1052.Physical

-- Apply the bound and cancel the prefix multiplier.

namespace Neighbor1052
noncomputable section
open Finset
variable {n p J H K T : ℕ} {a b x r d : ℕ → ℕ}

theorem IntegralRows.product8 (t : IntegralRows n p J H a b x r d)
    (sort : ∀ i, i+1<n → x i ≤ x (i+1)) :
    Real.log (∏ i ∈ range n, (x i : ℝ)) * (8/5-1) ≤
      352 * L (H * (J * p ^ a 0)) * ((8/5)^n - 1) := by
  have hp : 0 < p := lt_trans Nat.zero_lt_one t.base
  have pos := Nat.mul_pos t.start t.factor
  have he : 0 ≤ L (H*J) :=
    Real.log_nonneg (by exact_mod_cast show 1 ≤ H*J from pos)
  have cover : L (H*J) ≤ Real.log (height p J H a 0) := by
    apply log_le pos
    rw [← mul_assoc]
    exact Nat.le_mul_of_pos_right _ (pow_pos hp _)
  exact Gap1052.Small.higherProduct t.products he cover (t.comparison t.products) (t.linear sort)

theorem Allocation.full8 (s : Allocation n p J T a b x r) :
    Real.log (∏ i ∈ range n, (x i : ℝ)) * (8/5-1) ≤
      352 * L ((32*n^2*J) * (J * p ^ a 0)) * ((8/5)^n - 1) := by
  have t : IntegralRows n p J (32*n^2*J) a b x r
      (deficit (numAt J p a) (denAt T x r)) :=
    ⟨s.rows, le_rfl, s.odd, fun i hi => (s.row i hi).2.2, fun i hi => (s.row i hi).1⟩
  exact t.product8 s.sorted

theorem Euler.log_height8 (s : Euler n p K T b x r) :
    let J := multiplier n T x r * K
    Real.log (∏ i ∈ range n, (x i : ℝ)) * (8/5-1) ≤
      352 * L (32*n^2*J^2) * ((8/5)^n - 1) := by
  simpa only [acc,range_zero,sum_empty,pow_zero,mul_one,sq,mul_assoc] using s.allocate.full8

theorem standard8 {n p K T : ℕ} {x : ℕ → ℕ} (hn : 0 < n) (hp : Nat.Prime p)
    (op : Odd p) (ok : Odd K) (row : ∀ i < n, 3 ≤ x i ∧ Odd (x i))
    (sorted : ∀ i, i+1 < n → x i ≤ x (i+1))
    (start : T ≤ 2*K) (balance : T * (∏ i ∈ range n, x i) = K * ∏ i ∈ range n, (x i+1)) :
    let J := multiplier n T x (paidPart p x) * K
    Real.log (∏ i ∈ range n, (x i : ℝ)) * (8/5-1) ≤
      352 * L (32*n^2*J^2) * ((8/5)^n - 1) := by
  have e : Euler n p K T (incoming p x) x (paidPart p x) :=
    ⟨hn,hp.one_lt,op,ok,fun i hi => ⟨(row i hi).1,even_paid op (row i hi).2⟩,
      sorted,fun i _ => split p x i,start,balance⟩
  exact e.log_height8

end
end Neighbor1052

namespace Neighbor1052.Physical
open Finset
noncomputable section
variable {n p : ℕ}

theorem log_height8 (hn : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (op : Odd p) :
    let a := n.factorization 2
    let N := (primes n).card
    let J := cost n p * (2 ^ a + 1)
    (L n - a * L 2) * (8/5-1) ≤
      352 * L (32*N^2*J^2) * ((8/5)^N - 1) := by
  have t := Nat.prime_two.factorization_pos_of_dvd hn.2.ne'
    (Nat.mem_primeFactors.mp (two_mem hn)).2.1
  have ok : Odd (2^n.factorization 2 + 1) := by
    exact (Even.pow_of_ne_zero (by decide : Even (2:ℕ)) t.ne').add_odd odd_one
  have b := standard8 (size_pos hn) hp op ok (rows n) (fun i hi => (sorted n i hi).le)
    (by omega) (full hn)
  have e : L n = n.factorization 2 * L 2 +
      Real.log (∏ i ∈ range (primes n).card, (x n i : ℝ)) := by
    have h := congrArg L (odd_product hn)
    have hx : 0 < ∏ i ∈ range (primes n).card, x n i :=
      prod_pos fun i hi => (by omega : 0 < (3:ℕ)).trans_le (rows n i (mem_range.mp hi)).1
    rw [log_mul (by positivity) hx,log_pow] at h
    simpa only [L,Nat.cast_prod] using h.symm
  dsimp only
  rw [e, add_sub_cancel_left]
  exact b

theorem exponent8 {q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime)
    (op : Odd p) (hq : q ∈ primes n) :
    let a := n.factorization 2
    let N := (primes n).card
    let J := cost n p * (2 ^ a + 1)
    (n.factorization q * L q) * (8/5-1) ≤
      352 * L (32*N^2*J^2) * ((8/5)^N - 1) := by
  have hq' := Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2
  have d : 2 ^ n.factorization 2 * q ^ n.factorization q ∣ n := by
    have e := odd_product hn
    rw [reindex n (fun z => z)] at e
    exact dvd_trans (show 2 ^ n.factorization 2 * q ^ n.factorization q ∣
        2 ^ n.factorization 2 * (∏ v ∈ primes n, block n v) from
      Nat.mul_dvd_mul_left _ (dvd_prod_of_mem (block n) hq)) (dvd_of_eq e)
  have qp := hq'.pos
  have a := log_le (by positivity) (Nat.le_of_dvd hn.2 d)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at a
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith :
    n.factorization q * L q ≤ L n - n.factorization 2 * L 2) (by norm_num))
    (log_height8 hn hp op)

end
end Neighbor1052.Physical

namespace Neighbor1052.Physical
open Finset
variable {n p : ℕ}

theorem one_cost (hn : Erdos1052.IsUnitaryPerfect n) (op : Odd p)
    (simple : ∀ q, q.Prime → q ≠ 2 → q^2 ∣ n → q=p) : cost n p = 1 := by
  let N := (primes n).card
  let T := 2 * 2 ^ n.factorization 2
  have pos (i : ℕ) (hi : i<N) : 0 < paidPart p (x n) i :=
    (by decide : 0< (2:ℕ)).trans_le (even_paid op (rows n i hi).2).1
  have lim : cost n p ∣ ∏ i ∈ range N, x n i := by
    apply (minimal pos _).mpr
    intro i hi
    rw [mul_comm _ T]
    apply dvd_mul_of_dvd_left
    rw [full hn]
    apply dvd_mul_of_dvd_right
    apply dvd_trans (prod_dvd_prod_of_subset _ _ (paidPart p (x n)) (range_mono hi.le))
    apply prod_dvd_prod_of_dvd
    exact fun j _ => Nat.ordCompl_dvd _ _
  by_contra bad
  obtain ⟨q,qp,d⟩ := Nat.exists_prime_and_dvd bad
  have mem : q ∈ primes n := by
    have rows' := d.trans lim
    unfold N at rows'
    rw [reindex n (fun z => z)] at rows'
    obtain ⟨v,vm,dv⟩ := (qp.prime.dvd_finsetProd_iff _).mp rows'
    have eq : q=v := (Nat.prime_dvd_prime_iff_eq qp
      (Nat.prime_of_mem_primeFactors (mem_erase.mp vm).2)).mp (qp.dvd_of_dvd_pow dv)
    exact eq.symm ▸ vm
  have neq : q≠p := by
    intro eq
    subst q
    exact omitted hn op mem d
  have e : n.factorization q=1 := by
    have dv := (Nat.mem_primeFactors.mp (mem_erase.mp mem).2).2.1
    have posq := qp.factorization_pos_of_dvd hn.2.ne' dv
    by_contra ne
    exact neq (simple q qp (mem_erase.mp mem).1
      ((pow_dvd_pow q (show 2 ≤ n.factorization q by omega)).trans (Nat.ordProj_dvd n q)))
  obtain ⟨k,hk,eq⟩ := index_exists mem
  have dd := (cost_iff hn op mem hk eq 1).mp (by simpa using d)
  rw [pow_one] at dd
  obtain ⟨j,jh,hit⟩ := (qp.prime.dvd_finsetProd_iff _).mp dd
  have jlt := mem_range.mp jh
  have dv : q ∣ x n j+1 := hit.trans (Nat.ordCompl_dvd _ _)
  have le := Nat.le_of_dvd (Nat.succ_pos _) dv
  have small : x n j < x n k := by
    rw [x,dif_pos (show j<N by omega),x,dif_pos hk]
    exact (listing n).strictMono (Fin.mk_lt_mk.mpr jlt)
  have oddj := Nat.odd_iff.mp (rows n j (jlt.trans hk)).2
  have oddk := Nat.odd_iff.mp (rows n k hk).2
  rw [block,e,pow_one] at eq
  omega

end Neighbor1052.Physical
namespace Neighbor1052.Physical
open Finset

theorem eleven8 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) :
    let a := n.factorization 2
    let N := (primes n).card
    (n.factorization 11 * L 11) * (8/5-1) ≤
      352 * L (32*N^2*(2^a+1)^2) * ((8/5)^N - 1) := by
  have op : Odd (11:ℕ) := by decide
  obtain ⟨pr,ne,h⟩ := (hu 11).mpr rfl
  have mem : 11 ∈ primes n := mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr
    ⟨pr,(dvd_pow_self (11:ℕ) (by decide : 2 ≠ 0)).trans h,hn.2.ne'⟩⟩
  have co := one_cost hn op (fun q qp ne dv => (hu q).mp ⟨qp,ne,dv⟩)
  simpa only [co,one_mul] using exponent8 hn pr op mem

end Neighbor1052.Physical

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu
  exact Neighbor1052.Physical.eleven8 hn hu
