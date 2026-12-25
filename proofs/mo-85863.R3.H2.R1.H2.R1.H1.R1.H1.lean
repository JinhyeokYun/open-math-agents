import OMAReductions.R_mo_85863_R3_H2_R1_H2_R1_H1_R1

/-!
# The full recurrence of the reversed blocks

For Wadim Zudilin's question, https://mathoverflow.net/questions/85863,
formalized by Sudharsan Rajendiran. This follows bigdegenenergy's R3,
Valdemar1703's regrouping and treybeathard-jpg's block criterion. The
factorial and padded-reversal lemmas adapt the previous Gaussian proofs
by JinhyeokYun on R2 and the shifted Gaussian transform.

For a column h, the two Gaussian widths are floor(h/2) and ceil(h/2).
A Pascal step decreases one width and an adjacent ratio raises the
other. This gives c_next and then the recurrence without a division.
The left boundary has a separate formula. Reversing in degree s(s+2d)
identifies every parent block with the even column h=2d. No range
restriction is used for that identity.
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

theorem gauss_adj (a b : ℕ) :
    (1-q^(a+1))*qbinom (a+(b+1)) (a+1) = (1-q^(b+1))*qbinom (a+(b+1)) a := by
  apply (mul_left_inj' (mul_ne_zero (fac_ne a) (fac_ne b))).mp
  have h₁ := gauss_fac (a+1) b
  rw [show a+1+b=a+(b+1) by omega] at h₁
  have h₂ := gauss_fac a (b+1)
  simp only [fac] at h₁ h₂
  linear_combination h₁ - h₂

theorem gauss_remove (a b : ℕ) :
    (1-q^(a+b+1))*qbinom (a+b) a = (1-q^(b+1))*qbinom (a+(b+1)) a := by
  apply (mul_left_inj' (mul_ne_zero (fac_ne a) (fac_ne b))).mp
  have h := gauss_fac a b
  have h' := gauss_fac a (b+1)
  rw [show a+(b+1) = a+b+1 by omega] at h'
  change qbinom (a+b+1) a * fac a * (fac b*(1-q^(b+1))) = fac (a+b)*(1-q^(a+b+1)) at h'
  linear_combination (1-q^(a+b+1))*h - h'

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

theorem trim {u v : ℕ} (f : ℕ → ℤ[X]) (h : u ≤ v)
    (hf : ∀ i, u < i → i ≤ v → f i = 0) :
    (∑ i ∈ range (u+1), f i) = ∑ i ∈ range (v+1), f i := by
  apply sum_subset (range_mono (by omega))
  intro i hi hu
  simp only [mem_range] at hi hu
  exact hf i (by omega) (by omega)

theorem poch_eq (n : ℕ) : qPoch n = fac n := by
  induction n with
  | zero => simp [qPoch,fac]
  | succ n ih =>
    unfold qPoch at *
    rw [Finset.prod_Icc_succ_top (by omega),ih,fac]

end
end ZudilinPositive.Overlap

namespace ZudilinPositive.Triangle
noncomputable section
open Polynomial Finset OMA.S_mo_85863

def c (h m : ℕ) : ℤ[X] :=
  qbinom (h/2+m) m * qbinom ((h+1)/2+m) m * fac m

def e (h m : ℕ) := h*m + m^2 + m.choose 2

def term (M h m : ℕ) := (-1:ℤ[X])^m * q^(e h m) * c h m * qbinom M (h+2*m)

def T (M h : ℕ) : ℤ[X] := ∑ m ∈ range (M+1), term M h m

theorem start (M h : ℕ) : term M h 0 = qbinom M h := by
  simp [term,e,c,fac,qbinom.eq_1]

theorem cutoff (M h m : ℕ) (h' : M<h+2*m) : term M h m=0 := by
  simp [term,gauss_vanish h']

theorem above (M h : ℕ) (h' : M<h) : T M h=0 := by
  apply sum_eq_zero
  exact fun m _ => cutoff _ _ _ (by omega)

theorem adjacent (a m : ℕ) :
    (1-q^(m+1))*qbinom (a+m+1) (m+1) =
    (1-q^(a+1))*qbinom (a+m+1) m := by
  have f := gauss_remove a m
  have g := gauss_remove m a
  rw [← Overlap.symm (a+(m+1)) a (by omega),Nat.add_sub_cancel_left] at f
  rw [show m+a=a+m by omega,show m+(a+1)=a+m+1 by omega,
      ←Overlap.symm (a+m) m (by omega),Nat.add_sub_cancel] at g
  exact f.symm.trans g

theorem tiles (a b m : ℕ) :
    qbinom (a+(m+1)) (m+1)*qbinom (b+1+(m+1)) (m+1)*fac (m+1) =
    q^(m+1)*(qbinom (b+(m+1)) (m+1)*qbinom (a+(m+1)) (m+1)*fac (m+1))+
      (1-q^(a+1))*(qbinom (b+1+m) m*qbinom (a+1+m) m*fac m) := by
  rw [show b+1+(m+1)=b+(m+1)+1 by omega,qbinom.eq_3,
    show b+1+m=b+(m+1) by omega,show a+1+m=a+(m+1) by omega,
    fac.eq_2]
  linear_combination qbinom (b+(m+1)) m * fac m * adjacent a m

theorem c_next (h m : ℕ) :
    c (h+1) (m+1) = q^(m+1)*c h (m+1)+(1-q^((h+1)/2+1))*c (h+2) m := by
  unfold c
  rw [show (h+1+1)/2=h/2+1 by omega,show (h+2+1)/2=(h+1)/2+1 by omega]
  exact tiles _ _ _

theorem c_zero (m : ℕ) : c 0 (m+1)=(1-q)*c 1 m := by
  simp only [c,show 0/2=0 by decide,
    show (1+1)/2=1 by decide,zero_add,gauss_diag,one_mul,fac.eq_2]
  have h := adjacent 0 m
  rw [zero_add,gauss_diag,pow_one,mul_one,add_comm m 1] at h
  rw [←mul_assoc,←h,mul_comm,add_comm m 1]

theorem tail_piece (M h m : ℕ) (hh : h≤M) :
    term (M+1) (h+1) (m+1) - term M (h+1) (m+1) =
    q^(M-h)*term M h (m+1) - q^M*(1-q^((h+1)/2+1))*term M (h+2) m := by
  by_cases ht : h+2*(m+1)≤M
  · have f : e (h+1) (m+1)+(M-(h+2*(m+1))) = M+e (h+2) m := by
      unfold e
      rw [Nat.choose_succ_succ,Nat.choose_one_right]
      nlinarith [Nat.sub_add_cancel ht]
    have g : M+e (h+2) m+(m+1) = M-h+e h (m+1) := by
      unfold e
      rw [Nat.choose_succ_succ,Nat.choose_one_right]
      nlinarith [Nat.sub_add_cancel hh]
    have ef : q^(e (h+1) (m+1))*q^(M-(h+2*(m+1))) = q^M*q^(e (h+2) m) := by
      rw [←pow_add,f,pow_add]
    have eg : q^M*q^(e (h+2) m)*q^(m+1) = q^(M-h)*q^(e h (m+1)) := by
      rw [←pow_add,←pow_add,g,pow_add]
    unfold term
    rw [show h+1+2*(m+1)=h+2*(m+1)+1 by omega,Overlap.pascal _ _ ht,
      show h+2+2*m=h+2*(m+1) by omega,c_next, pow_succ (-1:ℤ[X])]
    linear_combination -((-1:ℤ[X])^m*qbinom M (h+2*(m+1))*
      (q^(m+1)*c h (m+1)+(1-q^((h+1)/2+1))*c (h+2) m))*ef -
      ((-1:ℤ[X])^m*qbinom M (h+2*(m+1))*c h (m+1))*eg
  · rw [cutoff (M+1) _ _ (by omega),cutoff M _ _ (by omega),
      cutoff M _ _ (by omega),cutoff M _ _ (by omega)]
    simp

theorem front_piece (M m : ℕ) :
    term (M+1) 0 (m+1) - term M 0 (m+1) =
    -(q^M*(1-q)*term M 1 m) := by
  by_cases ht : 1+2*m≤M
  · have f : e 0 (m+1)+(M-(1+2*m)) = M+e 1 m := by
      unfold e
      rw [Nat.choose_succ_succ,Nat.choose_one_right]
      nlinarith [Nat.sub_add_cancel ht]
    have ef : q^(e 0 (m+1))*q^(M-(1+2*m)) = q^M*q^(e 1 m) := by
      rw [←pow_add,f,pow_add]
    unfold term
    rw [show 0+2*(m+1)=1+2*m+1 by omega,Overlap.pascal _ _ ht,c_zero,pow_succ (-1:ℤ[X])]
    linear_combination -((-1:ℤ[X])^m*qbinom M (1+2*m)*((1-q)*c 1 m))*ef
  · rw [cutoff (M+1) _ _ (by omega),cutoff M _ _ (by omega),cutoff M _ _ (by omega)]
    simp


theorem tail_sum (M h : ℕ) : T M h =
    (∑ m ∈ range (M+1), term M h (m+1)) + qbinom M h := by
  have e := sum_range_succ' (term M h) (M+1)
  rw [sum_range_succ _ (M+1),cutoff _ _ (M+1) (by omega),add_zero,start] at e
  exact e

theorem step_next (M h : ℕ) (hh : h≤M) :
    T (M+1) (h+1) = T M (h+1) + q^(M-h)* T M h -
      q^M*(1-q^((h+1)/2+1))*T M (h+2) := by
  have f := sum_congr (s₁ := range (M+1)) rfl
    (fun m _ => tail_piece M h m hh)
  simp only [sum_sub_distrib,←mul_sum] at f
  rw [tail_sum M (h+1),tail_sum M h,T,sum_range_succ' _ (M+1),start,
      Overlap.pascal M h hh]
  unfold T
  linear_combination f

theorem step_zero (M : ℕ) : T (M+1) 0 = T M 0 - q^M*(1-q)*T M 1 := by
  have f := sum_congr (s₁ := range (M+1)) rfl
    (fun m _ => front_piece M m)
  simp only [sum_sub_distrib,sum_neg_distrib,←mul_sum] at f
  rw [tail_sum M 0,T,sum_range_succ' _ (M+1),start,qbinom.eq_1,qbinom.eq_1]
  unfold T
  linear_combination f


end
end ZudilinPositive.Triangle

namespace ZudilinPositive.Packed.Link
noncomputable section
open Polynomial OMA.S_mo_85863 Finset

abbrev B (A p : ℕ) := qbinom (A+p) p

def Paired (n : ℕ) (f g : ℤ[X]) := f.natDegree ≤ n ∧ reflect n f = g

namespace Paired

variable {n m : ℕ} {a b c d : ℤ[X]}

theorem mul (h : Paired n a b) (t : Paired m c d) : Paired (n+m) (a*c) (b*d) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h.1 t.1), ?_⟩
  rw [reflect_mul _ _ h.1 t.1,h.2,t.2]

theorem add (h : Paired n a b) (t : Paired n c d) : Paired n (a+c) (b+d) := by
  refine ⟨(natDegree_add_le _ _).trans (max_le h.1 t.1), ?_⟩
  rw [reflect_add,h.2,t.2]

theorem sub (h : Paired n a b) (t : Paired n c d) : Paired n (a-c) (b-d) := by
  refine ⟨(natDegree_sub_le _ _).trans (max_le h.1 t.1), ?_⟩
  rw [reflect_sub,h.2,t.2]

theorem mono (n : ℕ) : Paired n (q^n) 1 := by
  refine ⟨by simp [q],?_⟩
  rw [reflect_monomial, revAt_le le_rfl,Nat.sub_self,pow_zero]

theorem unit (n : ℕ) : Paired n 1 (q^n) := ⟨by simp,reflect_one _⟩

theorem zero (n : ℕ) : Paired n 0 0 := ⟨by simp,reflect_zero⟩

theorem pad (m : ℕ) (h : Paired n a b) : Paired (m+n) a (q^m*b) := by
  simpa only [one_mul] using (unit m).mul h

theorem delta (n : ℕ) : Paired n (1-q^n) (q^n-1) := (unit n).sub (mono n)

theorem accum (s : Finset ℕ) (f g : ℕ → ℤ[X])
    (h : ∀ i ∈ s, Paired n (f i) (g i)) :
    Paired n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero n
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (h _ (mem_insert_self _ _)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem rectangle (a p : ℕ) : Paired (a*p) (B a p) (B a p) := by
  induction a generalizing p with
  | zero => simpa only [B, zero_add,gauss_diag,zero_mul,pow_zero] using unit 0
  | succ a ia =>
    induction p with
    | zero => simpa only [B, qbinom.eq_1,mul_zero,pow_zero] using unit 0
    | succ p ip =>
      have u := ip.pad (a+1)
      have v := (mono (p+1)).mul (ia (p+1))
      rw [show a+1+(a+1)*p=(a+1)*(p+1) by ring] at u
      rw [show p+1+a*(p+1)=(a+1)*(p+1) by ring,one_mul] at v
      have e := u.add v
      unfold B at e ⊢
      have r := Overlap.pascal (a+1+p) p (by omega)
      rw [show a+1+p-p=a+1 by omega,add_comm (_ : ℤ[X])] at r
      rw [show a+(p+1)=a+1+p by omega,←qbinom.eq_3,←r] at e
      exact e


end Paired
end
end ZudilinPositive.Packed.Link

namespace ZudilinPositive.Triangle
noncomputable section
open Polynomial Finset OMA.S_mo_85863 Packed.Link

def block (s d : ℕ) := ∑ m ∈ range (s/2+1),
  q^((s-m)^2+m^2) * qbinom (2*d+s) (s-2*m) * qbinom (d+m) m *
    (qbinom (d+m) m * qPoch m)

theorem fac_pair (m : ℕ) :
    Paired ((m+1).choose 2) (fac m) ((-1)^m*fac m) := by
  induction m with
  | zero =>
    simpa [fac] using Paired.unit 0
  | succ m ih =>
    have u := ih.mul (Paired.delta (m+1))
    rw [fac.eq_2,Nat.choose_succ_succ,Nat.choose_one_right,pow_succ (-1:ℤ[X]),
      add_comm (m+1) ((m+1).choose 2)]
    have e : (-1:ℤ[X])^m * (-1) * (fac m*(1-q^(m+1))) =
        ((-1)^m*fac m)*(q^(m+1)-1) := by ring
    rw [e]
    exact u

theorem amount (s d m : ℕ) (hm : 2*m ≤ s) :
    e (2*d) m+((s-m)^2+m^2+(2*d+2*m)*(s-2*m)+d*m+(d*m+(m+1).choose 2)) =
    s*(s+2*d) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 2*m+a-m=m+a by omega,Nat.add_sub_cancel_left]
  unfold e
  rw [Nat.choose_succ_succ,Nat.choose_one_right]
  have f : ∀ i : ℕ, 2*i.choose 2+i = i^2 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Nat.choose_succ_succ,Nat.choose_one_right]
      nlinarith
  nlinarith only [f m]

theorem pair_item (s d m : ℕ) (hm : 2*m ≤ s) :
    Paired (s*(s+2*d))
      (q^((s-m)^2+m^2) * qbinom (2*d+s) (s-2*m) * qbinom (d+m) m *
        (qbinom (d+m) m * qPoch m))
      (term (s+2*d) (2*d) m) := by
  have f := ((((Paired.mono ((s-m)^2+m^2)).mul
    (Paired.rectangle (2*d+2*m) (s-2*m))).mul (Paired.rectangle d m)).mul
    ((Paired.rectangle d m).mul (fac_pair m))).pad (e (2*d) m)
  rw [amount _ _ _ hm,one_mul] at f
  unfold B at f
  rw [show 2*d+2*m+(s-2*m)=2*d+s by omega] at f
  rw [Overlap.poch_eq]
  unfold term c
  rw [show (2*d)/2=d by omega, show (2*d+1)/2=d by omega,
    show s+2*d=2*d+s by omega]
  rw [←Overlap.symm (2*d+s) (2*d+2*m) (by omega),
    show 2*d+s-(2*d+2*m)=s-2*m by omega]
  convert f using 1 <;> ring

theorem bridge (s d : ℕ) :
    block s d = reflect (s*(s+2*d)) (T (s+2*d) (2*d)) := by
  have g : Paired (s*(s+2*d)) (block s d) (T (s+2*d) (2*d)) := by
    unfold block T
    rw [←Overlap.trim (term _ _) (show s/2 ≤ s+2*d by omega) (by
      intro m hm _
      exact cutoff _ _ _ (by omega))]
    apply Paired.accum
    intro m hm
    exact pair_item _ _ _ (by have := mem_range.mp hm; omega)
  rw [←g.2,reflect_reflect]

end
end ZudilinPositive.Triangle

theorem OMA.solution : OMA.R_mo_85863_R3_H2_R1_H2_R1_H1_R1.H1 := by
  refine ⟨ZudilinPositive.Triangle.T, ?_, ZudilinPositive.Triangle.above,
    ZudilinPositive.Triangle.step_zero, ZudilinPositive.Triangle.step_next,
    ZudilinPositive.Triangle.bridge⟩
  simp [ZudilinPositive.Triangle.T,ZudilinPositive.Triangle.start,OMA.S_mo_85863.qbinom]
