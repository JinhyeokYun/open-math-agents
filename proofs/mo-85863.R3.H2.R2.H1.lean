import OMAReductions.R_mo_85863_R3_H2_R2

/-!
# A Gaussian transformation with an inner truncation at min(p,k)

For the question of Wadim Zudilin, https://mathoverflow.net/questions/85863,
formalized by Sudharsan Rajendiran. The root R3 split is by bigdegenenergy.
The Gaussian factorial lemmas are from JinhyeokYun's earlier work on R2.

Put i=n-j. The middle Gaussian has top n+2k+i-r and complementary
index 2(i+k). Split at the first i-r labels and sum by d selected labels.
The remaining index p=i-d satisfies 2p ≤ n-d.

The short correction is proved by comparing recurrences at k and k+1.
The comparison at k=0 follows from a separate recurrence at p and p+1.
The result here is the pair of identities, without a sign assertion.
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

theorem chain (n m d : ℕ) (h : m+d ≤ n) :
    qbinom n m * qbinom (n-m) d = qbinom n d * qbinom (n-d) m := by
  let r := n-m-d
  have h₁ := gauss_fac m (n-m)
  have h₂ := gauss_fac d (n-d)
  have h₃ := gauss_fac d r
  have h₄ := gauss_fac m r
  rw [show m+(n-m)=n by omega] at h₁
  rw [show d+(n-d)=n by omega] at h₂
  rw [show d+r=n-m by unfold r; omega] at h₃
  rw [show m+r=n-d by unfold r; omega] at h₄
  apply (mul_left_inj' (mul_ne_zero (mul_ne_zero (fac_ne m) (fac_ne d)) (fac_ne r))).mp
  linear_combination h₁ - h₂ + qbinom n m * fac m * h₃ - qbinom n d * fac d * h₄

theorem vand (A B L : ℕ) (h : B ≤ L) :
    qbinom (A+B) L =
      ∑ d ∈ range (B+1), q^((B-d)*(L-d)) * qbinom B d * qbinom A (L-d) := by
  induction B generalizing L with
  | zero => simp [qbinom]
  | succ B ih =>
    cases L with
    | zero => omega
    | succ L =>
      let F := fun d => q^((B+1-d)*(L+1-d)) * qbinom (B+1) d * qbinom A (L+1-d)
      let G := fun d => q^(L+1) * (q^((B-d)*(L+1-d)) * qbinom B d * qbinom A (L+1-d))
      have re (d : ℕ) (hd : d ∈ range (B+1)) : F (d+1) =
          q^((B-d)*(L-d)) * qbinom B d * qbinom A (L-d) + G (d+1) := by
        have hd' := mem_range.mp hd
        have e : q^((B-d)*(L-d)) * q^(d+1) = q^(L+1)*q^((B-(d+1))*(L-d)) ∨
            qbinom B (d+1) = 0 := by
          by_cases h' : d = B
          · right; exact gauss_vanish (by omega)
          left
          rw [←pow_add,←pow_add,show B-d=B-(d+1)+1 by omega]
          congr 1
          rw [add_mul,one_mul]
          omega
        unfold F G
        simp only [Nat.add_sub_add_right,qbinom]
        rcases e with e|e
        · linear_combination qbinom B (d+1) * qbinom A (L-d) * e
        · rw [e]; ring
      have zeroPart : F 0 = G 0 := by
        simp only [F,G,Nat.sub_zero,qbinom]
        rw [show (B+1)*(L+1)=(L+1)+ B*(L+1) by ring,pow_add]
        ring
      have cap : G (B+1) = 0 := by simp [G,gauss_vanish (Nat.lt_succ_self B)]
      change qbinom (A+(B+1)) (L+1) = ∑ d ∈ range (B+1+1), F d
      rw [←Nat.add_assoc,qbinom,ih L (by omega),ih (L+1) (by omega),mul_sum]
      change _ + (∑ d ∈ range (B+1), G d) = _
      have eq : (∑ d ∈ range (B+1), G d) = ∑ d ∈ range (B+1+1), G d := by
        rw [sum_range_succ _ (B+1),cap,add_zero]
      rw [eq,sum_range_succ' G,sum_range_succ' F,zeroPart,
        sum_congr rfl re,sum_add_distrib]
      ring

theorem trim {u v : ℕ} (f : ℕ → ℤ[X]) (h : u ≤ v)
    (hf : ∀ i, u < i → i ≤ v → f i = 0) :
    (∑ i ∈ range (u+1), f i) = ∑ i ∈ range (v+1), f i := by
  apply sum_subset (range_mono (by omega))
  intro i hi hu
  simp only [mem_range] at hi hu
  exact hf i (by omega) (by omega)

def free (n k i r : ℕ) : ℤ[X] :=
  q^((n-i)^2+2*k*(n-i)+r^2+2*k*r) * qbinom (i+k) k * qbinom (i+k) r * qPoch r

def raw (n k i r : ℕ) : ℤ[X] :=
  free n k i r * qbinom i r * qbinom (n+2*k+i-r) (2*(i+k))

theorem source (n k : ℕ) :
    U n k k = ∑ i ∈ range (n+1), ∑ r ∈ range (i+1), raw n k i r := by
  unfold U
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [show n+1-1-i=n-i by omega, mul_sum]
  have e (r : ℕ) (hr : r ∈ range (n-i+1)) :
      q^((n-i)^2+(k+k)*(n-i)) * qbinom (n+k-(n-i)) k *
        (q^(r^2+(k+k)*r)*qbinom (2*n+2*k-(n-i)-r) (n-i-r)*
          qbinom (n+k-(n-i)) r * qbinom (n-(n-i)) r * qPoch r) = raw n k i r := by
    have hr' := mem_range.mp hr
    unfold raw free
    rw [show n+k-(n-i)=i+k by omega, show n-(n-i)=i by omega,
        show 2*n+2*k-(n-i)-r=n+2*k+i-r by omega,
        ← symm (n+2*k+i-r) (n-i-r) (by omega),
        show n+2*k+i-r-(n-i-r)=2*(i+k) by omega]
    ring
  rw [sum_congr rfl e]
  by_cases h : n-i ≤ i
  · apply trim _ h
    intro r hr _
    have hz := gauss_vanish (show n+2*k+i-r < 2*(i+k) by omega)
    simp only [raw,hz,mul_zero]
  · symm
    apply trim _ (by omega)
    intro r hr _
    simp [raw,gauss_vanish hr]

def tile (n k i d r : ℕ) : ℤ[X] :=
  free n k i r * q^((i-r-d)*(2*(i+k)-d)) * qbinom i d *
    qbinom (i-d) r * qbinom (n+2*k) (2*(i+k)-d)

theorem expand (n k i r : ℕ) (hr : r ≤ i) :
    raw n k i r = ∑ d ∈ range (i+1), tile n k i d r := by
  rw [← trim (tile n k i · r) (show i-r ≤ i by omega) (by
    intro d hd _
    simp only [tile, gauss_vanish (show i-d < r by omega),mul_zero,zero_mul])]
  unfold raw
  rw [show n+2*k+i-r=n+2*k+(i-r) by omega, vand _ _ _ (by omega),mul_sum]
  apply sum_congr rfl
  intro d hd
  have h := mem_range.mp hd
  unfold tile
  linear_combination free n k i r * q^((i-r-d)*(2*(i+k)-d)) *
    qbinom (n+2*k) (2*(i+k)-d) * chain i r d (by omega)

theorem triangular (n : ℕ) (f : ℕ → ℕ → ℤ[X]) :
    (∑ i ∈ range (n+1), ∑ d ∈ range (i+1), f i d) =
    ∑ d ∈ range (n+1), ∑ p ∈ range (n-d+1), f (d+p) d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ _ (n+1),ih]
    conv_rhs => rw [sum_range_succ _ (n+1)]
    have e (d : ℕ) (hd : d ∈ range (n+1)) :
        (∑ p ∈ range (n+1-d+1), f (d+p) d) =
          (∑ p ∈ range (n-d+1), f (d+p) d) + f (n+1) d := by
      have := mem_range.mp hd
      rw [show n+1-d=n-d+1 by omega, sum_range_succ _ (n-d+1),
        show d+(n-d+1)=n+1 by omega]
    rw [sum_congr rfl e,sum_add_distrib,sum_range_succ (f (n+1)) (n+1)]
    simp [add_assoc]

theorem split_sum (n k : ℕ) :
    U n k k = ∑ d ∈ range (n+1), ∑ p ∈ range (n-d+1),
      ∑ r ∈ range (p+1), tile n k (d+p) d r := by
  let f := fun i d => ∑ r ∈ range (i-d+1), tile n k i d r
  have h := triangular n f
  simp only [f,Nat.add_sub_cancel_left] at h
  rw [source,← h]
  apply sum_congr rfl
  intro i _
  rw [sum_congr rfl (fun r hr => expand n k i r (Nat.le_of_lt_succ (mem_range.mp hr))),sum_comm]
  apply sum_congr rfl
  intro d hd
  symm
  apply trim _ (by omega)
  intro r hr _
  simp only [tile,gauss_vanish hr,mul_zero,zero_mul]

/-- Grouping of the signed terms, independent of the outer row length. -/
def correction (p d k : ℕ) : ℤ[X] :=
  ∑ r ∈ range (p+1), q^((p-r)*(p-r+d))*qbinom p r*qbinom (p+k+d) r*qPoch r

def bundle (m k d p : ℕ) : ℤ[X] :=
  q^((m-p)^2+p^2)*qbinom (k+d+p) p * qbinom (m+2*k+d) (m-2*p) * correction p d k

def W (m k d : ℕ) : ℤ[X] :=
  ∑ p ∈ range (m/2+1), bundle m k d p

theorem outer (p k d : ℕ) :
    qbinom (d+p+k) k * qbinom (d+p) d = qbinom (k+d) k * qbinom (k+d+p) p := by
  have e := chain (d+p+k) k p (by omega)
  rw [show d+p+k-k=d+p by omega,show d+p+k-p=k+d by omega,
      show d+p+k=k+d+p by omega,← symm (d+p) p (by omega),
      show d+p-p=d by omega,mul_comm (qbinom (k+d+p) p)] at e
  rw [show d+p+k=k+d+p by omega]
  exact e

theorem group_one (n k d p : ℕ) (hd : d≤n) (hp : 2*p ≤ n-d) :
    (∑ r ∈ range (p+1), tile n k (d+p) d r) =
      q^(2*k*(n-d)) * qbinom (k+d) k * bundle (n-d) k d p := by
  unfold bundle correction
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro r hr
  have hr' := mem_range.mp hr
  have e : (n-(d+p))^2+2*k*(n-(d+p))+r^2+2*k*r+
      (d+p-r-d)*(2*(d+p+k)-d) =
      2*k*(n-d) + ((n-d-p)^2+p^2) + (p-r)*(p-r+d) := by
    rw [show n-(d+p)=n-d-p by omega,show d+p-r-d=p-r by omega,
        show 2*(d+p+k)-d=2*(p+k)+d by omega]
    generalize (n-d) = m at *
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show p ≤ m by omega)
    subst m
    rw [Nat.add_sub_cancel_left]
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show r ≤ p by omega)
    subst p
    rw [Nat.add_sub_cancel_left]
    ring
  unfold tile free
  rw [show d+p-d=p by omega,show n-d+2*k+d=n+2*k by omega,
      ← symm (n+2*k) (n-d-2*p) (by omega),
      show n+2*k-(n-d-2*p)=2*(d+p+k)-d by omega,show p+k+d=d+p+k by omega]
  have hpw := congrArg (fun j : ℕ => q^j) e
  rw [pow_add q _ ((d+p-r-d)*(2*(d+p+k)-d)),pow_add q _ ((p-r)*(p-r+d)),
      pow_add q (2*k*(n-d))] at hpw
  linear_combination qbinom (d+p+k) k * qbinom (d+p+k) r * qPoch r *
    qbinom (d+p) d * qbinom p r * qbinom (n+2*k) (2*(d+p+k)-d) * hpw +
    q^(2*k*(n-d)) * q^((n-d-p)^2+p^2) * q^((p-r)*(p-r+d)) *
    qbinom (d+p+k) r * qPoch r * qbinom p r * qbinom (n+2*k) (2*(d+p+k)-d) * outer p k d

theorem transform (n k : ℕ) :
    U n k k = ∑ d ∈ range (n+1), q^(2*k*(n-d))*qbinom (k+d) k * W (n-d) k d := by
  rw [split_sum]
  apply sum_congr rfl
  intro d hd
  have hd' := mem_range.mp hd
  rw [← trim _ (show (n-d)/2 ≤ n-d by omega) (by
    intro p hp _
    apply sum_eq_zero
    intro r _
    have hz := gauss_vanish (show n+2*k < 2*(d+p+k)-d by omega)
    simp only [tile,hz,mul_zero])]
  unfold W
  rw [mul_sum]
  apply sum_congr rfl
  intro p hp
  have := mem_range.mp hp
  exact group_one n k d p (by omega) (by omega)

end
end ZudilinPositive.Overlap

namespace ZudilinPositive.Overlap
noncomputable section
open Polynomial Finset OMA.S_mo_85863

theorem poch_eq (n : ℕ) : qPoch n = fac n := by
  induction n with
  | zero => simp [qPoch,fac]
  | succ n ih =>
    unfold qPoch at *
    rw [Finset.prod_Icc_succ_top (by omega),ih,fac]

theorem remove (H r : ℕ) : qbinom (H+1) (r+1) * qPoch (r+1) =
    (1-q^(H+1)) * (qbinom H r * qPoch r) := by
  by_cases h : r ≤ H
  · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le h
    subst H
    rw [poch_eq,poch_eq]
    apply (mul_left_inj' (fac_ne u)).mp
    rw [show r+u+1=r+1+u by omega,gauss_fac,
        show r+1+u=r+u+1 by omega,fac.eq_2 (r+u),← gauss_fac r u]
    ring
  · simp [gauss_vanish (show H+1<r+1 by omega),gauss_vanish (show H<r by omega)]

theorem split (p : ℕ) (F A B : ℕ → ℤ[X]) (hz : F 0 = B 0)
    (hb : B (p+1)=0) (he : ∀ r, r ≤ p → F (r+1) = A r + B (r+1)) :
    (∑ r ∈ range (p+1+1), F r) =
    (∑ r ∈ range (p+1), A r) + (∑ r ∈ range (p+1), B r) := by
  have h : (∑ r ∈ range (p+1), B r) = ∑ r ∈ range (p+1+1), B r := by
    rw [sum_range_succ _ (p+1),hb,add_zero]
  rw [h,sum_range_succ' F,sum_range_succ' B,hz,
      sum_congr rfl (fun r hr => he r (Nat.le_of_lt_succ (mem_range.mp hr))),
      sum_add_distrib, add_assoc]

theorem correction_zero (d k : ℕ) : correction 0 d k = 1 := by
  simp [correction,qbinom,qPoch]

theorem correction_step (p d k : ℕ) : correction (p+1) d k =
    (1-q^(p+k+d+1))*correction p d k + q^(p+d+1)*correction p (d+1) k := by
  unfold correction
  rw [mul_sum,mul_sum]
  apply split
  · simp only [Nat.sub_zero,qbinom]
    rw [show (p+1)*(p+1+d)=p+d+1 + p*(p+(d+1)) by ring,pow_add]
    ring
  · simp [gauss_vanish (Nat.lt_succ_self p)]
  · intro r hr
    rw [show p+1+k+d=p+k+d+1 by omega,
        show p+k+(d+1)=p+k+d+1 by omega, Nat.add_sub_add_right,
        qbinom.eq_3 p r]
    by_cases h : r=p
    · subst r
      rw [gauss_vanish (Nat.lt_succ_self p)]
      linear_combination q^((p-p)*(p-p+d)) * qbinom p p * remove (p+k+d) p
    have pw : q^((p-r)*(p-r+d))*q^(r+1) =
        q^(p+d+1)*q^((p-(r+1))*(p-(r+1)+(d+1))) := by
      rw [←pow_add,←pow_add,show p-r=p-(r+1)+1 by omega]
      congr 1
      generalize hm : p-(r+1)=m
      rw [show p=m+r+1 by omega]
      ring
    linear_combination q^((p-r)*(p-r+d)) * qbinom p r * remove (p+k+d) r +
      qbinom p (r+1) * qbinom (p+k+d+1) (r+1) * qPoch (r+1) * pw

theorem correction_base (p d : ℕ) : correction p d 0 = 1 := by
  induction p generalizing d with
  | zero => exact correction_zero _ _
  | succ p ih => rw [correction_step, ih, ih, Nat.add_zero]; ring

theorem correction_k (p d k : ℕ) : correction (p+1) d (k+1) =
    correction (p+1) d k + q^(k+d+1)*(1-q^(p+1))*correction p (d+1) k := by
  unfold correction
  rw [sum_range_succ' _ (p+1),sum_range_succ' _ (p+1),mul_sum]
  simp only [qbinom.eq_1]
  conv_rhs => rw [add_right_comm, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro r hr
  have h := mem_range.mp hr
  rw [show p+1+(k+1)+d=p+1+k+d+1 by omega,
      show p+k+(d+1)=p+1+k+d by omega, Nat.add_sub_add_right,
      pascal (p+1+k+d) r (by omega)]
  have pw : q^((p-r)*(p-r+d))*q^(p+1+k+d-r) =
      q^(k+d+1)*q^((p-r)*(p-r+(d+1))) := by
    rw [←pow_add,←pow_add,show p+1+k+d-r=p-r+(k+d+1) by omega]
    congr 1
    ring
  have he := congrArg (fun v : ℤ[X] => q^((p-r)*(p-r+d))*q^(p+1+k+d-r)*
      qbinom (p+1+k+d) r*v) (remove p r)
  linear_combination he + (1-q^(p+1)) * qbinom (p+1+k+d) r * qbinom p r * qPoch r * pw

def short (p d k : ℕ) : ℤ[X] :=
  ∑ a ∈ range (p+1), q^(a*(a+d))*qbinom p a*qbinom k a*qPoch a

theorem short_k (p d k : ℕ) : short (p+1) d (k+1) =
    short (p+1) d k + q^(k+d+1)*(1-q^(p+1))*short p (d+1) k := by
  unfold short
  rw [sum_range_succ' _ (p+1),sum_range_succ' _ (p+1),mul_sum]
  simp only [qbinom.eq_1]
  conv_rhs => rw [add_right_comm, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro r hr
  by_cases h : r ≤ k
  · rw [pascal k r h]
    have pw : q^((r+1)*(r+1+d))*q^(k-r) = q^(k+d+1)*q^(r*(r+(d+1))) := by
      rw [←pow_add,←pow_add]
      congr 1
      rw [show (r+1)*(r+1+d)=r*(r+(d+1))+r+d+1 by ring]
      omega
    have he := congrArg (fun v : ℤ[X] => q^((r+1)*(r+1+d))*q^(k-r)*qbinom k r*v)
      (remove p r)
    linear_combination he + (1-q^(p+1)) * qbinom k r * qbinom p r * qPoch r * pw
  · simp [gauss_vanish (show k+1<r+1 by omega),gauss_vanish (show k<r+1 by omega),
      gauss_vanish (show k<r by omega)]

theorem exact_short (p d k : ℕ) : correction p d k = short p d k := by
  induction k generalizing p d with
  | zero =>
    rw [correction_base,short,sum_range_succ']
    simp [qbinom,qPoch]
  | succ k ih =>
    cases p with
    | zero => simp [correction_zero,short,qbinom,qPoch]
    | succ p => rw [correction_k,short_k,ih,ih]

theorem truncate_short (p d k : ℕ) :
    correction p d k =
      ∑ a ∈ range (min p k + 1), q^(a*(a+d))*qbinom p a*qbinom k a*qPoch a := by
  rw [exact_short,short]
  symm
  apply trim _ (by omega)
  intro r hr hp
  simp [gauss_vanish (show k<r by omega)]


end
end ZudilinPositive.Overlap

theorem OMA.solution : OMA.R_mo_85863_R3_H2_R2.H1 :=
  ⟨ZudilinPositive.Overlap.transform, ZudilinPositive.Overlap.truncate_short⟩
