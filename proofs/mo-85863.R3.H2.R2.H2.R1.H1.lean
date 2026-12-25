import OMAReductions.R_mo_85863_R3_H2_R2_H2_R1

/-!
# A positive expansion by deleting labels from Gaussian rectangles

For Wadim Zudilin's question, https://mathoverflow.net/questions/85863,
formalized by Sudharsan Rajendiran. The parent split is by bigdegenenergy
and the shifted blocks are from the R3.H2.R2 reduction by JinhyeokYun.

Two Codex researchers obtained the reflected series argument and this
direct finite version with an independent shift t and b additional labels.
The Gaussian factorial proofs are from the earlier R2 work. No analytic
or computational estimate enters this argument.

R(L,h) counts multisets of h labels from 0 through L, weighted by their sum.
Applying cut u removes the label u. Removing any two distinct available
labels preserves positivity. The identity local_eq replaces the signed
term by such deletions plus a difference of consecutive terms.
-/

namespace ZudilinPositive
noncomputable section
open Polynomial Finset OMA.S_mo_85863

abbrev q : ℤ[X] := X
def fac : ℕ → ℤ[X]
  | 0 => 1
  | n+1 => fac n * (1-q^(n+1))

theorem fac_ne (n : ℕ) : fac n ≠ 0 := by
  induction n with
  | zero => simp [fac]
  | succ n ih =>
    apply mul_ne_zero ih
    intro h
    have := congrArg (Polynomial.eval (0:ℤ)) h
    simp [q] at this

theorem gauss_vanish {n k : ℕ} (h : n < k) : qbinom n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [qbinom]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp only [qbinom,ih (show n<k by omega),ih (show n<k+1 by omega),mul_zero,add_zero]

theorem gauss_diag (n : ℕ) : qbinom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [qbinom,ih,gauss_vanish (Nat.lt_succ_self n)]

theorem gauss_fac (a b : ℕ) : qbinom (a+b) a * fac a * fac b = fac (a+b) := by
  induction a generalizing b with
  | zero => simp [qbinom,fac]
  | succ a ih =>
    induction b with
    | zero => simp [gauss_diag,fac]
    | succ b hright =>
      have hleft := ih (b+1)
      have hsum : a+1+b = a+(b+1) := by omega
      rw [hsum] at hright
      rw [show a+1+(b+1)=a+(b+1)+1 by omega]
      change (qbinom (a+(b+1)) a + q^(a+1) * qbinom (a+(b+1)) (a+1)) *
        (fac a*(1-q^(a+1))) * (fac b*(1-q^(b+1))) =
        fac (a+(b+1)) * (1-q^(a+(b+1)+1))
      change qbinom (a+(b+1)) a * fac a * (fac b*(1-q^(b+1))) = _ at hleft
      change qbinom (a+(b+1)) (a+1) * (fac a*(1-q^(a+1))) * fac b = _ at hright
      rw [show q^(a+(b+1)+1)=q^(a+1)*q^(b+1) by rw [←pow_add]; congr 1; omega]
      linear_combination (1-q^(a+1))*hleft + q^(a+1)*(1-q^(b+1))*hright

theorem gauss_remove (a b : ℕ) :
    (1-q^(a+b+1))*qbinom (a+b) a = (1-q^(b+1))*qbinom (a+(b+1)) a := by
  apply (mul_left_inj' (mul_ne_zero (fac_ne a) (fac_ne b))).mp
  have h := gauss_fac a b
  have h' := gauss_fac a (b+1)
  rw [show a+(b+1) = a+b+1 by omega] at h'
  change qbinom (a+b+1) a * fac a * (fac b*(1-q^(b+1))) = fac (a+b)*(1-q^(a+b+1)) at h'
  linear_combination (1-q^(a+b+1))*h - h'

theorem gauss_coeff (n k i : ℕ) : 0 ≤ (qbinom n k).coeff i := by
  induction n generalizing k i with
  | zero => cases k <;> simp [qbinom,coeff_one] <;> split_ifs <;> decide
  | succ n ih =>
    cases k with
    | zero => simp [qbinom,coeff_one]; split_ifs <;> decide
    | succ k =>
      rw [qbinom,coeff_add,coeff_X_pow_mul']
      split_ifs <;> apply add_nonneg (ih _ _) <;> first | exact ih _ _ | exact le_rfl

end
end ZudilinPositive

namespace ZudilinPositive.Overlap
noncomputable section
open Polynomial Finset OMA.S_mo_85863

theorem symm (n j : ℕ) (h : j ≤ n) : qbinom n (n-j) = qbinom n j := by
  apply (mul_left_inj' (mul_ne_zero (fac_ne (n-j)) (fac_ne j))).mp
  have h₁ := gauss_fac (n-j) j
  have h₂ := gauss_fac j (n-j)
  rw [Nat.sub_add_cancel h] at h₁
  rw [Nat.add_sub_of_le h] at h₂
  linear_combination h₁ - h₂

theorem pascal (n j : ℕ) (h : j ≤ n) :
    qbinom (n+1) (j+1) = qbinom n (j+1) + q^(n-j)*qbinom n j := by
  by_cases e : j = n
  · subst j
    simp [gauss_diag,gauss_vanish (Nat.lt_succ_self n)]
  · obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ n by omega)
    subst n
    rw [← symm _ _ (by omega), ← symm (j+1+b) (j+1) (by omega),
      ← symm (j+1+b) j (by omega)]
    rw [show j+1+b+1-(j+1)=b+1 by omega,show j+1+b-(j+1)=b by omega,
      show j+1+b-j=b+1 by omega]
    exact qbinom.eq_3 _ _

end
end ZudilinPositive.Overlap

namespace ZudilinPositive.Overlap.Wide
noncomputable section
open Polynomial Finset OMA.S_mo_85863

abbrev Series := ℕ → ℤ[X]

def R (L h : ℕ) : ℤ[X] := qbinom (L+h) h

def delay (u : ℕ) (f : Series) : Series
  | 0 => 0
  | h+1 => q^u * f h

def cut (u : ℕ) (f : Series) (h : ℕ) : ℤ[X] :=
  f h - delay u f h

theorem swap (a b : ℕ) (f : Series) : cut a (cut b f) = cut b (cut a f) := by
  funext h
  match h with
  | 0 => simp [cut,delay]
  | 1 => simp [cut,delay]; ring
  | n+2 => simp only [cut,delay]; ring

theorem high (L : ℕ) : cut (L+1) (R (L+1)) = R L := by
  funext h
  cases h with
  | zero => simp [cut,delay,R,qbinom]
  | succ h =>
    simp only [cut,delay,R]
    rw [show L+1+(h+1)=L+(h+1)+1 by omega, pascal _ _ (by omega),
      show L+(h+1)-h=L+1 by omega,show L+1+h=L+(h+1) by omega]
    ring

theorem low (L h : ℕ) : cut 0 (R (L+1)) h = q^h * R L h := by
  cases h with
  | zero => simp [cut,delay,R,qbinom]
  | succ h =>
    simp only [cut,delay,R,pow_zero,one_mul]
    rw [show L+1+(h+1)=L+(h+1)+1 by omega,qbinom.eq_3,
      show L+1+h=L+(h+1) by omega]
    ring

theorem two_low (L h : ℕ) :
    cut 0 (cut 1 (R (L+2))) h = q^(2*h) * R L h := by
  rw [swap]
  cases h with
  | zero => simp [cut,delay,R,qbinom]
  | succ h =>
    rw [cut,delay,low,low]
    have e := low L (h+1)
    rw [cut,delay,pow_zero,one_mul] at e
    rw [show 2*(h+1)=h+1+(h+1) by omega,pow_add,pow_succ]
    linear_combination q^h*q*e

def NN (f : Series) : Prop := ∀ h i : ℕ, 0 ≤ (f h).coeff i

theorem rebuild (f : Series) (a : ℕ) (h : NN (cut a f)) : NN f := by
  intro t
  induction t with
  | zero => simpa [cut,delay] using h 0
  | succ t ih =>
    have e : f (t+1) = cut a f (t+1) + q^a*f t := by
      simp [cut,delay]
    intro i
    rw [e,coeff_add,coeff_X_pow_mul']
    apply add_nonneg (h _ _)
    split_ifs
    · exact ih _
    · exact le_rfl

theorem nnR (L : ℕ) : NN (R L) := fun _ _ => gauss_coeff _ _ _

theorem nn1 (L a : ℕ) (ha : a ≤ L) : NN (cut a (R L)) := by
  induction L with
  | zero =>
    have := Nat.eq_zero_of_le_zero ha
    subst a
    intro h i
    cases h with
    | zero => simpa [cut,delay] using nnR 0 0 i
    | succ h => simp [cut,delay,R,gauss_diag]
  | succ L ih =>
    by_cases e : a=L+1
    · subst a
      rw [high]
      exact nnR _
    apply rebuild _ (L+1)
    rw [swap,high]
    exact ih (by omega)

theorem nn2 (L a b : ℕ) (ha : a ≤ L) (hb : b ≤ L) (hne : a ≠ b) :
    NN (cut a (cut b (R L))) := by
  induction L with
  | zero => omega
  | succ L ih =>
    by_cases ea : a=L+1
    · subst a
      rw [swap,high]
      exact nn1 _ _ (by omega)
    by_cases eb : b=L+1
    · subst b
      rw [high]
      exact nn1 _ _ (by omega)
    apply rebuild _ (L+1)
    rw [swap (L+1),swap (L+1),high]
    exact ih (by omega) (by omega)

theorem delay_nn (a : ℕ) (f : Series) (h : NN f) : NN (delay a f) := by
  intro s i
  cases s with
  | zero => simp [delay]
  | succ s =>
    rw [delay,coeff_X_pow_mul']
    split_ifs
    · exact h _ _
    · exact le_rfl


def side (A : ℕ) : ℕ → ℤ[X]
  | 0 => 0
  | p+1 => qbinom (A+p) p

theorem link (A p : ℕ) :
    (1-q^p)*qbinom (A+p) p = (1-q^(A+p))*side A p := by
  cases p with
  | zero => simp [side]
  | succ p =>
    have e := gauss_remove A p
    rw [← symm (A+p) A (by omega),← symm (A+(p+1)) A (by omega),
      Nat.add_sub_cancel_left,Nat.add_sub_cancel_left, Nat.add_assoc] at e
    exact e.symm

def credit (A r p : ℕ) (B C : ℤ[X]) (f : Series) (h : ℕ) : ℤ[X] :=
  B * (cut (r+1) (cut A f) h + delay (r+1) (cut (A+p) f) h +
             delay A (cut (r-1) f) h) +
  q^A * C * cut (r+1) (cut r f) h

theorem local_eq (A r p h : ℕ) (B C : ℤ[X]) (f : Series)
    (hr' : 0 < r) (he : (1-q^p)*B = (1-q^r)*C) :
    B * f h * (1+q^A*(1-q^p)) + q^(A+r)*C * cut 0 (cut 1 f) h =
    credit A r p B C f h + q^(A+r-1)*B * delay 0 (delay 0 f) h := by
  rw [pow_add,show A+r-1=A+(r-1) by omega,pow_add]
  unfold credit
  match h with
  | 0 =>
    simp only [cut,delay,sub_zero]
    linear_combination q^A * f 0 * he
  | 1 =>
    simp only [cut,delay,pow_zero,pow_succ]
    linear_combination q^A * f 1 * he
  | h+2 =>
    simp only [cut,delay,pow_zero,pow_succ,pow_add q A p]
    linear_combination q^A * (f (h+2)-q^r*q*f h) * he

theorem nn_mul (a b : ℤ[X]) (ha : ∀ i, 0 ≤ a.coeff i) (hb : ∀ i, 0 ≤ b.coeff i)
    (i : ℕ) : 0 ≤ (a*b).coeff i := by
  rw [coeff_mul]
  exact sum_nonneg fun j _ => mul_nonneg (ha _) (hb _)

theorem nn_q (a : ℕ) (i : ℕ) : 0 ≤ (q^a).coeff i := by
  rw [coeff_X_pow]
  split_ifs <;> decide

theorem nn_credit (A b t p h : ℕ) (_ha : 1 ≤ A) (ht : t ≤ A) :
    ∀ i, 0 ≤ (credit t (A+p) p (qbinom (A+p) p) (side A p) (R (A+b+2*p+1)) h).coeff i := by
  intro i
  unfold credit
  rw [coeff_add]
  apply add_nonneg
  · apply nn_mul _ _ (gauss_coeff _ _)
    intro j
    rw [coeff_add,coeff_add]
    exact add_nonneg (add_nonneg
      (nn2 _ _ _ (by omega) (by omega) (by omega) _ _)
      (delay_nn _ _ (nn1 _ _ (by omega)) _ _))
      (delay_nn _ _ (nn1 _ _ (by omega)) _ _)
  · have hs : ∀ i, 0 ≤ (side A p).coeff i := by
      cases p with
      | zero => simp [side]
      | succ p => exact gauss_coeff _ _
    exact nn_mul _ _ (nn_mul _ _ (nn_q t) hs)
      (nn2 _ _ _ (by omega) (by omega) (by omega) h) _

def fee (m p : ℕ) := (m-p)^2+p^2

def owed (m A b t p : ℕ) : ℤ[X] :=
  if 2*p ≤ m then q^(fee m p)*(q^(t+(A+p))*side A p *
    cut 0 (cut 1 (R (A+b+2*p+1))) (m-2*p)) else 0

def paid (m A b t p : ℕ) : ℤ[X] :=
  q^(fee m p) *
    credit t (A+p) p (qbinom (A+p) p) (side A p) (R (A+b+2*p+1)) (m-2*p)

theorem next (m A b t p : ℕ) (ha : 0 < A) :
    q^(fee m p) * (q^(t+(A+p)-1) * qbinom (A+p) p *
     delay 0 (delay 0 (R (A+b+2*p+1))) (m-2*p)) = owed m A b t (p+1) := by
  unfold owed
  split_ifs with hm
  · let h := m-2*(p+1)
    rw [show m-2*p=h+2 by unfold h; omega,delay,delay,pow_zero,one_mul,one_mul,
        show A+b+2*(p+1)+1=A+b+2*p+1+2 by omega,two_low,side]
    have e : fee m p+(t+(A+p)-1)=fee m (p+1)+(t+(A+(p+1)))+2*h := by
      unfold fee
      rw [show m-p=(m-(p+1))+1 by omega,
          show m-(p+1)=p+1+h by unfold h; omega]
      rw [show (p+1+h+1)^2+p^2=(p+1+h)^2+(p+1)^2+2*h+2 by ring]
      omega
    have pw : q^(fee m p)*q^(t+(A+p)-1) =
        q^(fee m (p+1))*q^(t+(A+(p+1)))*q^(2*h) := by
      simp only [←pow_add,e]
    change _ = q^(fee m (p+1))*(q^(t+(A+(p+1)))*qbinom (A+p) p*
      (q^(2*h)*R (A+b+2*p+1) h))
    linear_combination qbinom (A+p) p * R (A+b+2*p+1) h * pw
  · rcases show m-2*p=0 ∨ m-2*p=1 by omega with h|h <;> simp [h,delay]

def term (m A b t p : ℕ) : ℤ[X] :=
  q^((m-p)^2+p^2)*qbinom (A+p) p*qbinom (m+A+b+1) (m-2*p)*(1+q^t*(1-q^p))

theorem step (m A b t p : ℕ) (ha : 0 < A) (hp : 2*p ≤ m) :
    term m A b t p + owed m A b t p = paid m A b t p + owed m A b t (p+1) := by
  have e := local_eq t (A+p) p (m-2*p) (qbinom (A+p) p) (side A p)
    (R (A+b+2*p+1)) (by omega) (link A p)
  rw [← next m A b t p ha]
  unfold term
  rw [show m+A+b+1=(A+b+2*p+1)+(m-2*p) by omega]
  rw [owed,if_pos hp]
  change q^(fee m p)*qbinom (A+p) p*R (A+b+2*p+1) (m-2*p)*(1+q^t*(1-q^p)) +
      q^(fee m p)*(q^(t+(A+p))*side A p*cut 0 (cut 1 (R (A+b+2*p+1))) (m-2*p)) =
      paid m A b t p + _
  unfold paid
  linear_combination q^(fee m p) * e

theorem display_sum (m A b t : ℕ) (ha : 0 < A) :
    (∑ p ∈ range (m/2+1), term m A b t p) = ∑ p ∈ range (m/2+1), paid m A b t p := by
  have e := sum_congr (s₁ := range (m/2+1)) rfl
    (fun p hp => step m A b t p ha (by have := mem_range.mp hp;omega))
  rw [sum_add_distrib,sum_add_distrib] at e
  have zero : owed m A b t 0 = 0 := by simp [owed,side]
  have top : owed m A b t (m/2+1) = 0 := by
    rw [owed,if_neg (by omega)]
  have same : (∑ p ∈ range (m/2+1), owed m A b t p) =
      ∑ p ∈ range (m/2+1), owed m A b t (p+1) := by
    have e₁ := sum_range_succ (owed m A b t) (m/2+1)
    have e₂ := sum_range_succ' (owed m A b t) (m/2+1)
    rw [top,add_zero] at e₁
    rw [zero,add_zero] at e₂
    exact e₁.symm.trans e₂
  rw [same] at e
  exact add_right_cancel e

theorem positive (m A b t i : ℕ) (ha : 0 < A) (ht : t ≤ A) :
    0 ≤ (∑ p ∈ range (m/2+1), term m A b t p).coeff i := by
  rw [display_sum m A b t ha,finsetSum_coeff]
  apply sum_nonneg
  intro p _
  exact nn_mul _ _ (nn_q _) (nn_credit _ _ _ _ _ ha ht) _


end
end ZudilinPositive.Overlap.Wide

theorem OMA.solution : OMA.R_mo_85863_R3_H2_R2_H2_R1.H1 :=
  ZudilinPositive.Overlap.Wide.positive
