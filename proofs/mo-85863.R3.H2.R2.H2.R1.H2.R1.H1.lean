import OMAReductions.R_mo_85863_R3_H2_R2_H2_R1_H2_R1
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Positivity of the full weighted transform at k = 2

For the question of Wadim Zudilin, https://mathoverflow.net/questions/85863.
The formal statement is by Sudharsan Rajendiran, the parent R3 split by
bigdegenenergy. The Gaussian factorial and label lemmas are from the
earlier R2 and R3 work of JinhyeokYun. Two Codex researchers developed
the first reflected transfer and found the obstruction for individual
blocks. The two linked transfers and the certificates below address that
obstruction in the total sum.

Proof outline

* A row indexed by d,p uses A=d+2 and Gaussian labels 0 through A+2p+2.
  Products of distinct deletion factors preserve coefficient positivity.
* The four exact integer tables certify identities for polynomials in
  q, q^p, q^(A-1) and a series variable, with p and A shifted to their
  lower bounds. They involve no tests on a finite range of n. The kernel
  compares bounded natural numbers and a general lemma lifts the result
  to a polynomial identity over any commutative ring.
* The normalized factors have elementary Gaussian sign proofs. The local
  decomposition treats d=0 and p=0 separately and handles repeated labels
  by pairing or cycling adjacent weights. See localT_pos.
* In move_eq a first transfer changes p while a second changes both
  d and p. The second is needed because the sum at fixed d can have
  negative coefficients. Their exact cancellation after summation is
  proved in preservedH, preservedK and conserved.
* Finally Paired records padded coefficient reversal. Theorem paired_all
  identifies the unmodified sum with the reflected target and two
  recovers the original coefficients for every n.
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

theorem trim {u v : ℕ} (f : ℕ → ℤ[X]) (h : u ≤ v)
    (hf : ∀ i, u < i → i ≤ v → f i = 0) :
    (∑ i ∈ range (u+1), f i) = ∑ i ∈ range (v+1), f i := by
  apply sum_subset (range_mono (by omega))
  intro i hi hu
  simp only [mem_range] at hi hu
  exact hf i (by omega) (by omega)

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

theorem nn_mul (a b : ℤ[X]) (ha : ∀ i, 0 ≤ a.coeff i) (hb : ∀ i, 0 ≤ b.coeff i)
    (i : ℕ) : 0 ≤ (a*b).coeff i := by
  rw [coeff_mul]
  exact sum_nonneg fun j _ => mul_nonneg (ha _) (hb _)

theorem nn_q (a : ℕ) (i : ℕ) : 0 ≤ (q^a).coeff i := by
  rw [coeff_X_pow]
  split_ifs <;> decide

end
end ZudilinPositive.Overlap.Wide

/-!
# A common positivity principle for finite Gaussian certificates

Use a polynomial in z with coefficients in Z[q]. Its coefficient at h
after multiplication by the generating polynomial for a Gaussian row
depends only on row entries through h. We use only a finite truncation.
The resulting test permits any list of distinct deleted labels.
-/
namespace ZudilinPositive.Overlap.Wide.Cert
noncomputable section
open Polynomial Finset OMA.S_mo_85863

abbrev Form := Polynomial (Polynomial ℤ)

def cuts (ls : List ℕ) (f : Series) : Series := ls.foldr cut f

theorem cuts_comm (a : ℕ) (ls : List ℕ) (f : Series) :
    cut a (cuts ls f) = cuts ls (cut a f) := by
  induction ls with
  | nil => rfl
  | cons b ls ih =>
    change cut a (cut b (cuts ls f)) = cut b (cuts ls (cut a f))
    rw [swap,ih]

theorem cuts_perm (f : Series) {ls ts : List ℕ} (hp : ls.Perm ts) :
    cuts ls f = cuts ts f := by
  induction hp with
  | nil => rfl
  | cons a _ ih => exact congrArg (cut a) ih
  | swap a b ls => exact swap b a (cuts ls f)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem nn_cuts (L : ℕ) (ls : List ℕ) (hd : ls.Nodup)
    (hv : ∀ a ∈ ls, a ≤ L) : NN (cuts ls (R L)) := by
  induction L generalizing ls with
  | zero =>
    match ls with
    | [] => exact nnR 0
    | [a] => exact nn1 0 a (hv _ (by simp))
    | a::b::ls =>
      have ha := hv a (by simp)
      have hb := hv b (by simp)
      have hn := (List.nodup_cons.mp hd).1
      exact False.elim (hn (List.mem_cons.mpr (.inl (by omega))))
  | succ L ih =>
    by_cases hm : L+1 ∈ ls
    · rw [cuts_perm _ (List.perm_cons_erase hm)]
      change NN (cut (L+1) (cuts (ls.erase (L+1)) (R (L+1))))
      rw [cuts_comm,high]
      apply ih _ (hd.erase _)
      intro a ha
      have h := hd.mem_erase_iff.mp ha
      have := hv _ h.2
      omega
    · apply rebuild _ (L+1)
      rw [cuts_comm,high]
      apply ih _ hd
      intro a ha
      have ne : a ≠ L+1 := by intro e; exact hm (e ▸ ha)
      have := hv _ ha
      omega

def packet (ls : List ℕ) : Form :=
  ls.foldr (fun a p => (1 - X * C (q^a)) * p) 1

def window (L h : ℕ) : Form :=
  ∑ t ∈ range (h+1), C (R L t) * X^t

theorem window_coeff (L h j : ℕ) (hj : j ≤ h) :
    (window L h).coeff j = R L j := by
  rw [window,finsetSum_coeff]
  simp [Nat.lt_succ_of_le hj]

theorem packet_coeff (L h : ℕ) (ls : List ℕ) (j : ℕ) (hj : j ≤ h) :
    (packet ls * window L h).coeff j = cuts ls (R L) j := by
  induction ls generalizing j with
  | nil =>
    change ((1:Form) * _).coeff j = R L j
    rw [one_mul,window_coeff _ _ _ hj]
  | cons a ls ih =>
    change ((1-X*C (q^a))*packet ls * _).coeff j = cut a (cuts ls (R L)) j
    rw [mul_assoc,sub_mul,one_mul,mul_assoc,coeff_sub,ih j hj]
    cases j with
    | zero => simp [cut,delay]
    | succ j => rw [coeff_X_mul,coeff_C_mul,ih j (by omega)]; rfl

def Positive (L : ℕ) (p : Form) : Prop :=
  ∀ h i : ℕ, 0 ≤ ((p * window L h).coeff h).coeff i

theorem positive_packet (L : ℕ) (ls : List ℕ) (hd : ls.Nodup)
    (hv : ∀ a ∈ ls, a ≤ L) : Positive L (packet ls) := by
  intro h i
  rw [packet_coeff _ _ _ _ le_rfl]
  exact nn_cuts L ls hd hv h i

theorem positive_add (L : ℕ) {f g : Form}
    (hf : Positive L f) (hg : Positive L g) : Positive L (f+g) := by
  intro h i
  rw [add_mul,coeff_add,coeff_add]
  exact add_nonneg (hf h i) (hg h i)

def Good (v : ℤ[X]) : Prop := ∀ i, 0 ≤ v.coeff i

theorem good_nat (n : ℕ) : Good (C (n:ℤ)) := by
  intro i
  rw [coeff_C]
  split_ifs <;> positivity

theorem good_mul {a b : ℤ[X]} (ha : Good a) (hb : Good b) : Good (a*b) :=
  nn_mul a b ha hb

structure Row (α : Type) where
  weight : ℕ
  atom : α
  time : ℕ
  exponent : ℕ
  labels : List ℕ

def term {α : Type} (v : α → ℤ[X]) (r : Row α) : Form :=
  C (C (r.weight:ℤ) * v r.atom * q^r.exponent) * X^r.time * packet r.labels

def Valid {α : Type} (L : ℕ) (r : Row α) : Prop :=
  r.labels.Nodup ∧ ∀ a ∈ r.labels, a ≤ L

theorem positive_term {α : Type} (L : ℕ) (v : α → ℤ[X]) (r : Row α)
    (hval : ∀ a, Good (v a)) (h : Valid L r) : Positive L (term v r) := by
  intro j i
  rw [term,mul_assoc,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  split_ifs with hj
  · rw [packet_coeff _ _ _ _ (by omega)]
    apply good_mul (good_mul (good_mul (good_nat _) (hval _)) (nn_q _))
    exact nn_cuts _ _ h.1 h.2 _
  · simp

def total {α : Type} (v : α → ℤ[X]) (rs : List (Row α)) : Form :=
  (rs.map (term v)).sum

theorem positive_total {α : Type} (L : ℕ) (v : α → ℤ[X]) (rs : List (Row α))
    (hval : ∀ a, Good (v a)) (h : ∀ r ∈ rs, Valid L r) :
    Positive L (total v rs) := by
  induction rs with
  | nil => intro j i; simp [total]
  | cons a rs ih =>
    rw [total,List.map_cons,List.sum_cons]
    apply positive_add
    · exact positive_term _ _ _ hval (h _ (by simp))
    · exact ih fun r hr => h _ (List.mem_cons_of_mem _ hr)

theorem positive_cert {α : Type} (L : ℕ) (v : α → ℤ[X]) (rs : List (Row α))
    (hval : ∀ a, Good (v a)) (h : ∀ r ∈ rs, Valid L r)
    (f : Form) (den : ℕ) (hd : 0 < den)
    (he : C (C (den:ℤ)) * f = total v rs) : Positive L f := by
  intro j i
  have hp := positive_total L v rs hval h j i
  rw [← he,mul_assoc,coeff_C_mul,coeff_C_mul] at hp
  exact nonneg_of_mul_nonneg_right hp (by exact_mod_cast hd)


end
end ZudilinPositive.Overlap.Wide.Cert

/-!
# Exact polynomial identities by bounded nonnegative Kronecker substitution

An equality is certified using ordinary natural arithmetic in the kernel.
The proof applies to every commutative ring. No native decision procedure
or probability estimate enters the argument.
-/
namespace ZudilinPositive.Packed

def cost (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | i::xs => b^i + cost b xs

def peel : List ℕ → List ℕ
  | [] => []
  | 0::xs => peel xs
  | (i+1)::xs => i::peel xs

theorem cost_step (b : ℕ) (l : List ℕ) :
    cost b l = l.count 0 + b * cost b (peel l) := by
  induction l with
  | nil => simp [cost, peel]
  | cons i l ih =>
    cases i with
    | zero => simp [cost,peel,ih]; omega
    | succ i =>
      simp [cost,peel,ih,pow_succ]
      ring

theorem peel_length (l : List ℕ) : (peel l).length ≤ l.length := by
  induction l with
  | nil => simp [peel]
  | cons i l ih => cases i <;> simp [peel] <;> omega

theorem peel_count (l : List ℕ) (i : ℕ) :
    (peel l).count i = l.count (i+1) := by
  induction l with
  | nil => simp [peel]
  | cons a l ih => cases a <;> simp [peel,List.count_cons,ih]

theorem cost_perm (b : ℕ) (l r : List ℕ)
    (hl : l.length < b) (hr : r.length < b) (he : cost b l = cost b r) :
    l.Perm r := by
  apply List.perm_iff_count.mpr
  intro n
  induction n generalizing l r with
  | zero =>
    have cl : l.count 0 < b := lt_of_le_of_lt (List.count_le_length) hl
    have cr : r.count 0 < b := lt_of_le_of_lt (List.count_le_length) hr
    have h := congrArg (fun x => x % b) he
    rw [cost_step b l,cost_step b r] at h
    simpa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt cl,Nat.mod_eq_of_lt cr] using h
  | succ n ih =>
    rw [← peel_count,← peel_count]
    apply ih _ _ (lt_of_le_of_lt (peel_length l) hl) (lt_of_le_of_lt (peel_length r) hr)
    have cl : l.count 0 < b := lt_of_le_of_lt (List.count_le_length) hl
    have cr : r.count 0 < b := lt_of_le_of_lt (List.count_le_length) hr
    have h := congrArg (fun x => x / b) he
    rw [cost_step b l,cost_step b r] at h
    have hb : 0 < b := by omega
    simpa [Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt cl,Nat.div_eq_of_lt cr] using h

structure Deg where
  q : ℕ
  p : ℕ
  a : ℕ
  z : ℕ

def plus (u v : Deg) : Deg := ⟨u.q+v.q,u.p+v.p,u.a+v.a,u.z+v.z⟩
def upper (u v : Deg) : Deg :=
  ⟨max u.q v.q,max u.p v.p,max u.a v.a,max u.z v.z⟩
def smaller (u v : Deg) : Prop := u.q≤v.q ∧ u.p≤v.p ∧ u.a≤v.a ∧ u.z≤v.z

def index (u : Deg) := u.z + 5*(u.p+9*(u.q+42*u.a))
def readIndex (i : ℕ) : Deg := ⟨i/45%42,i/5%9,i/1890,i%5⟩

theorem read_index (u : Deg) (hq : u.q<42) (hp : u.p<9) (hz : u.z<5) :
    readIndex (index u) = u := by
  cases u
  simp [readIndex,index] at *
  omega

variable {R : Type} [CommSemiring R]

def mono (x y a z : R) (u : Deg) := x^u.q*y^u.p*a^u.a*z^u.z

theorem mono_plus (x y a z : R) (u v : Deg) :
    mono x y a z (plus u v) = mono x y a z u * mono x y a z v := by
  simp only [mono,plus,pow_add]
  ring

def weights (f : Deg → R) (l : List Deg) := (l.map f).sum
def product (l r : List Deg) : List Deg := l.flatMap fun i => r.map (plus i)

theorem weights_append (f : Deg → R) (l r : List Deg) :
    weights f (l++r) = weights f l + weights f r := by
  simp [weights]

theorem weights_product (f : Deg → R)
    (hm : ∀ u v, f (plus u v) = f u * f v) (l r : List Deg) :
    weights f (product l r) = weights f l * weights f r := by
  induction l with
  | nil => simp [product,weights]
  | cons i l ih =>
    change weights f (r.map (plus i) ++ product l r) = (f i + weights f l) * _
    rw [weights_append,ih,add_mul]
    congr 1
    clear ih
    induction r with
    | nil => simp [weights]
    | cons j r hr =>
      change f (plus i j) + weights f (r.map (plus i)) = f i * (f j + weights f r)
      rw [hr,hm,mul_add]

def cover (d : Deg) (l : List Deg) := ∀ u ∈ l, smaller u d

theorem cover_product (l r : List Deg) (d e : Deg) (hl : cover d l) (hr : cover e r) :
    cover (plus d e) (product l r) := by
  intro u hu
  obtain ⟨x,hx,hxu⟩ := List.mem_flatMap.mp hu
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hxu
  have h := hl _ hx
  have h' := hr _ hy
  simp only [smaller,plus] at *
  omega

theorem cover_append (l r : List Deg) (d e : Deg) (hl : cover d l) (hr : cover e r) :
    cover (upper d e) (l++r) := by
  intro u hu
  rcases List.mem_append.mp hu with h|h
  · have := hl _ h
    simp only [smaller,upper] at *
    omega
  · have := hr _ h
    simp only [smaller,upper] at *
    omega

theorem cost_weights (b : ℕ) (l : List Deg) :
    cost b (l.map index) = weights (fun i => b^(index i)) l := by
  induction l with
  | nil => simp [cost,weights]
  | cons u l ih => simp [cost,weights] at *; exact ih

theorem lift_cost {b : ℕ} (l r : List Deg) (d : Deg)
    (hl : l.length<b) (hr : r.length<b)
    (hd : d.q<42 ∧ d.p<9 ∧ d.z<5) (cl : cover d l) (cr : cover d r)
    (he : weights (fun i => b^(index i)) l = weights (fun i => b^(index i)) r) :
    l.Perm r := by
  rw [← cost_weights,← cost_weights] at he
  have h := cost_perm _ _ _ (by simpa using hl) (by simpa using hr) he
  have back (s : List Deg) (hs : cover d s) : (s.map index).map readIndex = s := by
    induction s with
    | nil => rfl
    | cons i s ih =>
      have h0 := hs i (by simp)
      unfold smaller at h0
      have hr := read_index i (by omega) (by omega) (by omega)
      rw [List.map_cons,List.map_cons,hr,ih (fun x hx => hs _ (List.mem_cons_of_mem _ hx))]
  have h' := h.map readIndex
  rwa [back l cl,back r cr] at h'

end ZudilinPositive.Packed

namespace ZudilinPositive.Packed

inductive Px where
  | term : ℕ → Deg → Px
  | sum : Px → Px → Px
  | mul : Px → Px → Px

namespace Px

def words : Px → List Deg
  | .term n d => List.replicate n d
  | .sum x y => x.words ++ y.words
  | .mul x y => product x.words y.words

def degree : Px → Deg
  | .term _ d => d
  | .sum x y => upper x.degree y.degree
  | .mul x y => plus x.degree y.degree

def mass : Px → ℕ
  | .term n _ => n
  | .sum x y => x.mass + y.mass
  | .mul x y => x.mass * y.mass

def code (b : ℕ) : Px → ℕ
  | .term n d => n*(b^(index d))
  | .sum x y => x.code b + y.code b
  | .mul x y => x.code b * y.code b

variable {R : Type} [CommSemiring R]

def val (q p a z : R) : Px → R
  | .term n d => n * mono q p a z d
  | .sum x y => x.val q p a z + y.val q p a z
  | .mul x y => x.val q p a z * y.val q p a z

theorem weights_rep (f : Deg → R) (n : ℕ) (d : Deg) :
    weights f (List.replicate n d) = n * f d := by
  induction n with
  | zero => simp [weights]
  | succ n ih =>
    rw [List.replicate_succ]
    change f d + weights f (List.replicate n d) = _
    rw [ih,Nat.cast_succ]
    ring

theorem val_eq (q p a z : R) (s : Px) :
    s.val q p a z = weights (mono q p a z) s.words := by
  induction s with
  | term n d => exact (weights_rep _ _ _).symm
  | sum x y ih jh => rw [val,words,weights_append,ih,jh]
  | mul x y ih jh => rw [val,words,weights_product _ (mono_plus q p a z),ih,jh]

theorem code_eq (b : ℕ) (s : Px) :
    s.code b = weights (fun d => b^(index d)) s.words := by
  have hm : ∀ u v : Deg, b^index (plus u v) = b^index u*b^index v := by
    intro u v
    rw [←pow_add,show index (plus u v)=index u + index v by simp [index,plus]; omega]
  induction s with
  | term n d => rw [words,weights_rep,code,Nat.cast_id]
  | sum x y ih jh => rw [code,words,weights_append,ih,jh]
  | mul x y ih jh => rw [code,words,weights_product _ hm,ih,jh]

theorem mass_eq (s : Px) : s.words.length = s.mass := by
  induction s with
  | term n d => simp [words,mass]
  | sum x y ih jh => simp [words,mass,ih,jh]
  | mul x y ih jh =>
    have e (l r : List Deg) : (product l r).length = l.length * r.length := by
      induction l with
      | nil => simp [product]
      | cons a l h =>
        change (r.map (plus a) ++ product l r).length = _
        rw [List.length_append,List.length_map,h,List.length_cons]
        ring
    rw [words,mass,e,ih,jh]

theorem covered (s : Px) : cover s.degree s.words := by
  induction s with
  | term n d =>
    intro u hu
    have e : u = d := (List.mem_replicate.mp hu).2
    subst u
    simp [smaller,degree]
  | sum x y ih jh => exact cover_append _ _ _ _ ih jh
  | mul x y ih jh => exact cover_product _ _ _ _ ih jh

def check (b : ℕ) (s t : Px) : Bool :=
  let d := upper s.degree t.degree
  decide (d.q < 42) && decide (d.p < 9) && decide (d.z < 5) &&
  decide (s.mass < b) && decide (t.mass < b) && (s.code b == t.code b)

theorem sound (b : ℕ) (s t : Px) (h : check b s t = true) (q p a z : R) :
    s.val q p a z = t.val q p a z := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hq,hp⟩,hz⟩,hs⟩,ht⟩,hc⟩ := h
  rw [code_eq,code_eq] at hc
  have hall := cover_append _ _ _ _ s.covered t.covered
  have hp0 := lift_cost s.words t.words (upper s.degree t.degree)
    (by rwa [mass_eq]) (by rwa [mass_eq]) ⟨hq,hp,hz⟩
    (fun u hu => hall u (List.mem_append_left _ hu))
    (fun u hu => hall u (List.mem_append_right _ hu)) hc
  rw [val_eq,val_eq]
  exact (hp0.map _).sum_eq

end Px
end ZudilinPositive.Packed

namespace ZudilinPositive.Packed

structure Bi where
  pos : Px
  neg : Px

namespace Bi

def point (d : Deg) (n : ℕ := 1) : Bi :=
  ⟨.term n d,.term 0 ⟨0,0,0,0⟩⟩

def lit (n : ℕ) := point ⟨0,0,0,0⟩ n
def add (u v : Bi) : Bi := ⟨.sum u.pos v.pos, .sum u.neg v.neg⟩
def sub (u v : Bi) : Bi := ⟨.sum u.pos v.neg, .sum u.neg v.pos⟩
def mul (u v : Bi) : Bi :=
  ⟨.sum (.mul u.pos v.pos) (.mul u.neg v.neg),
   .sum (.mul u.pos v.neg) (.mul u.neg v.pos)⟩

instance : Add Bi := ⟨add⟩
instance : Sub Bi := ⟨sub⟩
instance : Mul Bi := ⟨mul⟩
instance : OfNat Bi 1 := ⟨lit 1⟩
instance : OfNat Bi 0 := ⟨lit 0⟩

def check (b : ℕ) (f g : Bi) : Bool := Px.check b (.sum f.pos g.neg) (.sum f.neg g.pos)

variable {R : Type} [CommRing R]

def val (x y a z : R) (u : Bi) := u.pos.val x y a z - u.neg.val x y a z

theorem val_point (x y a z : R) (d : Deg) (n : ℕ) :
    val x y a z (point d n) = n * mono x y a z d := by
  simp [point,val,Px.val]

theorem val_lit (x y a z : R) (n : ℕ) : val x y a z (lit n) = n := by
  simp [lit,val_point,mono]

theorem val_zero (x y a z : R) : val x y a z 0 = 0 := by
  change val x y a z (lit 0) = _
  simp [val_lit]

theorem val_one (x y a z : R) : val x y a z 1 = 1 := by
  change val x y a z (lit 1) = _
  simp [val_lit]

theorem val_add (x y a z : R) (f g : Bi) :
    val x y a z (f+g) = val x y a z f + val x y a z g := by
  change val x y a z (add f g) = _
  simp only [val,add,Px.val]
  ring

theorem val_sub (x y a z : R) (f g : Bi) :
    val x y a z (f-g) = val x y a z f - val x y a z g := by
  change val x y a z (sub f g) = _
  simp only [val,sub,Px.val]
  ring

theorem val_mul (x y a z : R) (f g : Bi) :
    val x y a z (f*g) = val x y a z f * val x y a z g := by
  change val x y a z (mul f g) = _
  simp only [val,mul,Px.val]
  ring

theorem sound (b : ℕ) (f g : Bi) (h : check b f g = true) (x y a z : R) :
    val x y a z f = val x y a z g := by
  have he := Px.sound b (.sum f.pos g.neg) (.sum f.neg g.pos) h x y a z
  rw [Px.val,Px.val] at he
  unfold val
  linear_combination he

end Bi
end ZudilinPositive.Packed

namespace ZudilinPositive.Packed
open Bi

structure Line where
  amount : ℕ
  factor : ℕ
  power : Deg
  list : List Deg

def represent (f : ℕ → Bi) (r : Line) :=
  Bi.point r.power r.amount * f r.factor *
    r.list.foldr (fun d val => (1 - Bi.point d) * val) 1

def account (f : ℕ → Bi) (rs : List Line) := rs.foldr (fun r val => represent f r + val) 0

def gt (u v : Deg) : Bool :=
  decide (u.q < v.q) && decide (u.p ≤ v.p) && decide (u.a ≤ v.a)

def checkLabels (L : Deg) : List Deg → Bool
  | [] => true
  | i::l =>
    (i.z == 1) && decide (i.q ≤ L.q) && decide (i.p ≤ L.p) && decide (i.a ≤ L.a) &&
    l.all (fun v => gt i v || gt v i) && checkLabels L l

def valid (L : Deg) (rs : List Line) := rs.all (fun r => checkLabels L r.list)

def exponent (p a : ℕ) (d : Deg) : ℕ := d.q+d.p*p+d.a*a

theorem lt_exp (p a : ℕ) (u v : Deg) (h : gt u v = true) :
    exponent p a u < exponent p a v := by
  simp only [gt,Bool.and_eq_true,decide_eq_true_eq] at h
  have := Nat.mul_le_mul_right p h.1.2
  have := Nat.mul_le_mul_right a h.2
  unfold exponent
  omega

theorem label_sound (p a : ℕ) (L : Deg) (l : List Deg) (h : checkLabels L l = true) :
    (l.map (exponent p a)).Nodup ∧
     (∀ i ∈ l.map (exponent p a), i ≤ exponent p a L) ∧ (∀ d ∈ l,d.z=1) := by
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [checkLabels,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
      Bool.or_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hz,hq⟩,hp⟩,ha⟩,hne⟩,hl⟩ := h
    obtain ⟨hnd,hv,hz'⟩ := ih hl
    rw [List.map_cons,List.nodup_cons]
    refine ⟨⟨?_,hnd⟩,?_,?_⟩
    · intro bad
      obtain ⟨x,hx,he⟩ := List.mem_map.mp bad
      rcases hne x hx with h | h
      · exact (ne_of_lt (lt_exp p a d x h)) he.symm
      · exact (ne_of_lt (lt_exp p a x d h)) he
    · intro i hi
      rcases List.mem_cons.mp hi with e | e
      · subst i
        unfold exponent
        exact Nat.add_le_add (Nat.add_le_add hq (Nat.mul_le_mul_right _ hp))
          (Nat.mul_le_mul_right _ ha)
      · exact hv i e
    · intro x hx
      rcases List.mem_cons.mp hx with e | e
      · rw [e,hz]
      · exact hz' x e

end ZudilinPositive.Packed

namespace ZudilinPositive.Packed
noncomputable section
open Polynomial Overlap.Wide.Cert

def decode (p a : ℕ) (g : Bi) : Form := Bi.val (C q) (C (q^p)) (C (q^a)) X g

def instantiate (p a : ℕ) (l : Line) : Row ℕ :=
  ⟨l.amount,l.factor,l.power.z,exponent p a l.power,l.list.map (exponent p a)⟩

theorem decode_point (p a : ℕ) (d : Deg) (n : ℕ) :
    decode p a (Bi.point d n) = C (C (n:ℤ) * q^(exponent p a d)) * X^d.z := by
  rw [decode,Bi.val_point]
  simp only [mono,exponent,pow_add,Nat.mul_comm d.p p,Nat.mul_comm d.a a,pow_mul,
    map_mul,map_pow]
  rw [show C (C (n:ℤ)) = (n : Form) by simp]
  ring

theorem decode_const (p a n : ℕ) :
    decode p a (Bi.lit n) = C (C (n:ℤ)) := by
  rw [decode,Bi.val_lit]
  simp

theorem decode_add (p a : ℕ) (u v : Bi) :
    decode p a (u+v) = decode p a u + decode p a v := Bi.val_add _ _ _ _ _ _

theorem decode_sub (p a : ℕ) (u v : Bi) :
    decode p a (u-v) = decode p a u - decode p a v := Bi.val_sub _ _ _ _ _ _

theorem decode_mul (p a : ℕ) (u v : Bi) :
    decode p a (u*v) = decode p a u * decode p a v := Bi.val_mul _ _ _ _ _ _

theorem decode_1 (p a : ℕ) : decode p a 1 = 1 := Bi.val_one _ _ _ _

theorem decode_0 (p a : ℕ) : decode p a 0 = 0 := Bi.val_zero _ _ _ _

theorem decode_packet (p a : ℕ) (ls : List Deg) (h : ∀ i ∈ ls,i.z=1) :
    decode p a (ls.foldr (fun d f => (1-Bi.point d)*f) 1) =
      packet (ls.map (exponent p a)) := by
  induction ls with
  | nil => exact decode_1 _ _
  | cons i ls ih =>
    have hi := h i (by simp)
    rw [List.foldr_cons,decode_mul,decode_sub,decode_1,decode_point,hi,
      ih (fun d hd => h d (List.mem_cons_of_mem _ hd))]
    change _ = (1-X*C (q ^ exponent p a i))*packet (ls.map (exponent p a))
    simp [mul_comm]

theorem decode_term (p a : ℕ) (l : Line) (h : ∀ i ∈ l.list,i.z=1)
    (raw : ℕ → Bi) (v : ℕ → ℤ[X]) (w r : ℤ[X])
    (hraw : ∀ i, C w * decode p a (raw i) = C r * C (v i)) :
    C w * decode p a (represent raw l) = C r * term v (instantiate p a l) := by
  rw [represent,decode_mul,decode_mul,decode_point,decode_packet _ _ _ h]
  simp only [term,instantiate,map_mul]
  linear_combination
    (C (C (l.amount:ℤ)) * C (q^(exponent p a l.power)) * X^l.power.z *
      packet (l.list.map (exponent p a))) * hraw l.factor

theorem decode_account (p a : ℕ) (L : Deg) (ls : List Line)
    (h : valid L ls = true)
    (raw : ℕ → Bi) (v : ℕ → ℤ[X]) (w r : ℤ[X])
    (hraw : ∀ i, C w * decode p a (raw i) = C r * C (v i)) :
    C w * decode p a (account raw ls) = C r * total v (ls.map (instantiate p a)) := by
  induction ls with
  | nil => simp [account,total,decode_0]
  | cons l ls ih =>
    have hh : checkLabels L l.list = true ∧ valid L ls = true := by
      simpa [valid] using h
    change C w * decode p a (represent raw l + account raw ls) =
      C r * (term v (instantiate p a l) + total v (ls.map (instantiate p a)))
    rw [decode_add,mul_add,mul_add,decode_term _ _ _ (label_sound p a _ _ hh.1).2.2
      raw v w r hraw,ih hh.2]

theorem certified (p a : ℕ) (L : Deg) (ls : List Line) (h : valid L ls = true)
    (raw : ℕ → Bi) (v : ℕ → ℤ[X]) (w r : ℤ[X])
    (hr : r ≠ 0) (hval : ∀ i, Good (v i))
    (hraw : ∀ i, C w * decode p a (raw i) = C r * C (v i))
    (code : Bi) (f : Form) (he : C w * decode p a code = C r * f)
    (b den : ℕ) (hd : 0 < den)
    (ok : Bi.check b (Bi.lit den * code) (account raw ls) = true) :
    Positive (exponent p a L) f := by
  refine positive_cert _ v (ls.map (instantiate p a)) hval ?_ f den hd ?_
  · intro row hrow
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hrow
    obtain ⟨hnd,hv,_⟩ := label_sound p a L l.list (List.all_eq_true.mp h l hl)
    exact ⟨hnd,hv⟩
  · have ho : decode p a (Bi.lit den * code) = decode p a (account raw ls) :=
      Bi.sound b _ _ ok _ _ _ _
    rw [decode_mul,decode_const] at ho
    apply (mul_right_inj' (show C r ≠ (0:Form) from C_ne_zero.mpr hr)).mp
    rw [← decode_account _ _ _ _ h raw v w r hraw,← ho]
    linear_combination -(C (C (den:ℤ))) * he

end
end ZudilinPositive.Packed

namespace ZudilinPositive.Packed
open Bi

def basesN (m d i : ℕ) : Bi :=
  let h := 1 - Bi.point ⟨m,0,d,0⟩
  let j := 1 - Bi.point ⟨m+1,0,d,0⟩
  let k := 1 - Bi.point ⟨m+1,1,d,0⟩
  let q2 := Bi.point ⟨2,0,0,0⟩
  let JW := h*j
  let NW := h*(1-q2)
  let CP := k*(1-q2)
  let JC := h*k
  match i with
  | 7 => JW
  | 8 => NW
  | 9 => CP
  | 10 => JC
  | 11 => JC-JW
  | 12 => CP-NW
  | 13 => JC-NW
  | 14 => JC-CP
  | 15 => JW-NW
  | 16 => JC-(1+q2)*NW
  | 17 => JW-(1+q2)*NW
  | _ => 0

def lhsN (m d : ℕ) : Bi :=
  let q := Bi.point ⟨1,0,0,0⟩
  let z := Bi.point ⟨0,0,0,1⟩
  let v := Bi.point ⟨1,0,0,1⟩
  let a := Bi.point ⟨2,1,0,1⟩
  let b := Bi.point ⟨3,1,0,1⟩
  let c := Bi.point ⟨4,1,0,1⟩
  let s := Bi.point ⟨m+4,2,d,1⟩
  let u := Bi.point ⟨7,2,0,1⟩
  basesN m d 7 * (1-b)*(1-c) + basesN m d 8 * (b-s)*(1-v)
    + basesN m d 10 * c*(1-z)*(1-a) - basesN m d 9 * c*u*(1-z)
    + (q+q*q-1)*basesN m d 10*v*s*u

end ZudilinPositive.Packed

namespace ZudilinPositive.Packed
open Bi

def rowsA2 : List Line := [
  ⟨294,3,⟨0,0,0,0⟩,[⟨0,0,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨33,3,⟨0,0,0,0⟩,[⟨1,0,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨118,3,⟨0,0,0,0⟩,[⟨1,0,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨782,6,⟨0,0,0,0⟩,[⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨415,5,⟨0,0,0,0⟩,[⟨3,1,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨216,6,⟨0,0,0,0⟩,[⟨4,1,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨720,3,⟨0,0,0,0⟩,[⟨4,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨218,3,⟨0,0,0,0⟩,[⟨5,2,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨228,0,⟨0,0,0,0⟩,[⟨1,0,0,1⟩,⟨2,1,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨806,0,⟨0,0,0,0⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨2199,1,⟨0,0,0,0⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨1,1,⟨1,0,0,0⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨1395,2,⟨0,0,0,0⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨998,2,⟨1,0,0,0⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨385,1,⟨0,0,0,0⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨216,2,⟨0,0,0,0⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨174,0,⟨0,0,0,0⟩,[⟨2,1,0,1⟩,⟨5,2,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨807,1,⟨0,0,0,0⟩,[⟨2,1,0,1⟩,⟨5,2,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨3420,1,⟨1,0,0,0⟩,[⟨2,1,0,1⟩,⟨5,2,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨782,2,⟨0,0,0,0⟩,[⟨3,1,0,1⟩,⟨4,1,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨613,2,⟨0,0,0,0⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨1395,4,⟨3,1,0,1⟩,[⟨0,0,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨780,3,⟨3,1,0,1⟩,[⟨1,0,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨285,3,⟨6,2,0,1⟩,[⟨2,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨289,3,⟨4,1,0,1⟩,[⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨290,5,⟨6,2,0,1⟩,[⟨3,1,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨167,5,⟨5,2,0,1⟩,[⟨3,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨528,3,⟨3,1,0,1⟩,[⟨4,1,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨397,3,⟨2,1,0,1⟩,[⟨4,1,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨204,3,⟨6,2,0,1⟩,[⟨4,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨294,3,⟨0,0,0,1⟩,[⟨5,2,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨141,3,⟨3,1,0,1⟩,[⟨5,2,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨228,0,⟨5,2,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨183,1,⟨7,2,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨771,0,⟨5,2,0,1⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨1190,1,⟨5,2,0,1⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨13,1,⟨6,2,0,1⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨944,0,⟨5,2,0,1⟩,[⟨0,0,0,1⟩,⟨5,2,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨1816,1,⟨6,2,0,1⟩,[⟨0,0,0,1⟩,⟨5,2,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨1879,1,⟨7,2,0,1⟩,[⟨0,0,0,1⟩,⟨5,2,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨829,4,⟨3,1,0,1⟩,[⟨0,0,0,1⟩,⟨5,2,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨393,1,⟨6,2,0,1⟩,[⟨1,0,0,1⟩,⟨2,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨1190,1,⟨6,2,0,1⟩,[⟨1,0,0,1⟩,⟨5,2,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨183,1,⟨7,2,0,1⟩,[⟨1,0,0,1⟩,⟨5,2,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨782,4,⟨2,1,0,1⟩,[⟨1,0,0,1⟩,⟨5,2,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨57,0,⟨5,2,0,1⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨451,0,⟨6,2,0,1⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨105,1,⟨7,2,0,1⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨228,1,⟨1,0,0,1⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨1395,2,⟨5,2,0,1⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨1190,0,⟨2,1,0,1⟩,[⟨2,1,0,1⟩,⟨5,2,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨216,2,⟨3,1,0,1⟩,[⟨2,1,0,1⟩,⟨5,2,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨204,0,⟨4,1,0,1⟩,[⟨3,1,0,1⟩,⟨5,2,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨1,1,⟨5,1,0,1⟩,[⟨3,1,0,1⟩,⟨5,2,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨285,0,⟨12,4,0,2⟩,[⟨0,0,0,1⟩,⟨1,0,0,1⟩]⟩,
  ⟨2417,1,⟨11,4,0,2⟩,[⟨0,0,0,1⟩,⟨1,0,0,1⟩]⟩,
  ⟨304,1,⟨12,4,0,2⟩,[⟨0,0,0,1⟩,⟨1,0,0,1⟩]⟩,
  ⟨579,1,⟨12,4,0,2⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩]⟩,
  ⟨1923,1,⟨13,4,0,2⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩]⟩,
  ⟨628,1,⟨12,4,0,2⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨782,2,⟨11,4,0,2⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨192,5,⟨8,3,0,2⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨135,1,⟨12,4,0,2⟩,[⟨1,0,0,1⟩,⟨2,1,0,1⟩]⟩,
  ⟨613,2,⟨11,4,0,2⟩,[⟨1,0,0,1⟩,⟨2,1,0,1⟩]⟩,
  ⟨36,5,⟨7,3,0,2⟩,[⟨1,0,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨1148,0,⟨11,4,0,2⟩,[⟨1,0,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨204,0,⟨12,4,0,2⟩,[⟨1,0,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨680,3,⟨8,3,0,2⟩,[⟨2,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨369,3,⟨9,3,0,2⟩,[⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨771,5,⟨5,2,0,2⟩,[⟨3,1,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨25,3,⟨7,3,0,2⟩,[⟨3,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨613,4,⟨5,2,0,2⟩,[⟨4,1,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨693,3,⟨6,2,0,2⟩,[⟨4,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨962,3,⟨3,1,0,2⟩,[⟨4,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨204,5,⟨6,2,0,2⟩,[⟨4,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨45,5,⟨7,3,0,2⟩,[⟨4,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨690,3,⟨5,2,0,2⟩,[⟨5,2,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨1395,4,⟨5,2,0,2⟩,[⟨5,2,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨547,5,⟨6,2,0,2⟩,[⟨5,2,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨204,1,⟨18,6,0,4⟩,[]⟩,
  ⟨2598,1,⟨19,6,0,4⟩,[]⟩,
  ⟨204,1,⟨20,6,0,4⟩,[]⟩
]

def scaleA2 : ℕ := 3006

theorem labelsA2 : valid ⟨6,2,0,1⟩ rowsA2 = true := by decide +kernel


def basesA2 (i : ℕ) : Bi :=
  let h := 1 - Bi.point ⟨0,1,0,0⟩
  let j := 1 - Bi.point ⟨1,1,0,0⟩
  let k := 1 - Bi.point ⟨2,1,0,0⟩
  let l := 1 - Bi.point ⟨3,1,0,0⟩
  let B := k*l
  let C := j*k
  let D := h*j
  let q := Bi.point ⟨1,0,0,0⟩
  match i with
  | 0 => B
  | 1 => C
  | 2 => D
  | 3 => B-C
  | 4 => C-D
  | 5 => B-q*C
  | 6 => C-q*D
  | _ => 0

def lhsA2 : Bi :=
  let q := Bi.point ⟨1,0,0,0⟩
  let z := Bi.point ⟨0,0,0,1⟩
  let a := Bi.point ⟨2,1,0,1⟩
  let b := Bi.point ⟨3,1,0,1⟩
  let c := Bi.point ⟨4,1,0,1⟩
  let s := Bi.point ⟨5,2,0,1⟩
  let e := Bi.point ⟨6,2,0,1⟩
  let F := 1-a-b-c+(a+b)*e
  let R1 := (1-b*e)*F+(1-a)*(q-a*e)+(q+q*q-1)*Bi.point ⟨16,6,0,4⟩
  let H := (q*q-1)*Bi.point ⟨3,2,0,2⟩*(1-s)*(1-e)
  let K := (1+q)*(1-Bi.point ⟨3,1,0,0⟩)*Bi.point ⟨14,5,0,3⟩*(1-z)
  basesA2 0*(1-a*e)*(1-b*e)+basesA2 1*(R1+H-K)+basesA2 2*(1-b)*F

theorem checkA2 :
    Bi.check (2^30) (Bi.lit scaleA2 * lhsA2) (account basesA2 rowsA2) = true := by
  decide +kernel


end ZudilinPositive.Packed

namespace ZudilinPositive.Packed
open Bi

def rowsA3 : List Line := [
  ⟨69959830,7,⟨0,0,0,0⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨108253654,7,⟨0,0,0,0⟩,[⟨3,1,0,1⟩,⟨4,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨129344825,8,⟨0,0,0,0⟩,[⟨3,1,0,1⟩,⟨4,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨26675711,7,⟨0,0,0,0⟩,[⟨3,1,0,1⟩,⟨4,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨20772800,7,⟨0,0,0,0⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨21922932,15,⟨0,0,0,0⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩,⟨5,2,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨3161259,15,⟨0,0,0,0⟩,[⟨0,0,0,1⟩,⟨5,2,0,1⟩,⟨6,2,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨36336555,8,⟨0,0,0,0⟩,[⟨1,0,0,1⟩,⟨2,1,0,1⟩,⟨6,2,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨69276154,15,⟨0,0,0,0⟩,[⟨1,0,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨3664281,15,⟨0,0,0,0⟩,[⟨1,0,0,1⟩,⟨3,1,0,1⟩,⟨5,2,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨19255279,7,⟨0,0,0,0⟩,[⟨1,0,0,1⟩,⟨5,2,0,1⟩,⟨6,2,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨35853744,15,⟨0,0,0,0⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨31803010,15,⟨0,0,0,0⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨5,2,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨1405314,15,⟨2,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩]⟩,
  ⟨135677214,8,⟨3,1,0,1⟩,[⟨1,0,0,1⟩,⟨2,1,0,1⟩]⟩,
  ⟨29219343,8,⟨3,1,0,1⟩,[⟨1,0,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨29159106,7,⟨2,1,0,1⟩,[⟨1,0,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨16578032,8,⟨3,1,0,1⟩,[⟨1,0,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨13357702,8,⟨0,0,0,1⟩,[⟨4,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨40800724,8,⟨2,1,0,1⟩,[⟨4,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨6327573,8,⟨5,2,0,1⟩,[⟨4,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨18432265,15,⟨2,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨9037804,15,⟨2,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨16629202,15,⟨2,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨65753199,9,⟨4,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨122988208,15,⟨2,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨6327573,13,⟨2,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨67781568,11,⟨4,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨3221779,11,⟨4,1,0,1⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨6327573,8,⟨2,1,0,1⟩,[⟨0,0,0,1⟩,⟨4,1,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨9863188,9,⟨6,1,0,1⟩,[⟨0,0,0,1⟩,⟨4,1,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨22780475,9,⟨2,1,0,1⟩,[⟨0,0,0,1⟩,⟨4,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨4401707,13,⟨5,1,0,1⟩,[⟨0,0,0,1⟩,⟨4,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨5094183,11,⟨5,1,0,1⟩,[⟨0,0,0,1⟩,⟨4,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨40569125,9,⟨4,1,0,1⟩,[⟨0,0,0,1⟩,⟨4,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨52203928,13,⟨4,1,0,1⟩,[⟨0,0,0,1⟩,⟨4,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨60818498,8,⟨4,1,0,1⟩,[⟨0,0,0,1⟩,⟨6,2,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨4747945,15,⟨5,1,0,1⟩,[⟨1,0,0,1⟩,⟨2,1,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨4747945,13,⟨6,1,0,1⟩,[⟨1,0,0,1⟩,⟨2,1,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨8360912,8,⟨8,2,0,1⟩,[⟨1,0,0,1⟩,⟨2,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨15623584,15,⟨2,1,0,1⟩,[⟨1,0,0,1⟩,⟨2,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨56091343,9,⟨3,1,0,1⟩,[⟨1,0,0,1⟩,⟨3,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨13097372,15,⟨6,2,0,1⟩,[⟨1,0,0,1⟩,⟨3,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨71762641,11,⟨3,1,0,1⟩,[⟨1,0,0,1⟩,⟨3,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨31581978,15,⟨6,2,0,1⟩,[⟨1,0,0,1⟩,⟨4,1,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨27500930,8,⟨7,2,0,1⟩,[⟨1,0,0,1⟩,⟨4,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨346238,15,⟨4,1,0,1⟩,[⟨1,0,0,1⟩,⟨4,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨6327573,8,⟨3,1,0,1⟩,[⟨1,0,0,1⟩,⟨5,2,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨49976302,8,⟨3,1,0,1⟩,[⟨1,0,0,1⟩,⟨6,2,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨18618287,8,⟨4,1,0,1⟩,[⟨1,0,0,1⟩,⟨6,2,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨61137013,7,⟨3,1,0,1⟩,[⟨1,0,0,1⟩,⟨6,2,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨23180210,8,⟨2,0,0,1⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨55591834,7,⟨1,0,0,1⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨3221779,8,⟨2,0,0,1⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨10201891,8,⟨2,0,0,1⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨9253111,15,⟨0,0,0,1⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨11911470,15,⟨6,2,0,1⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨9852769,15,⟨5,2,0,1⟩,[⟨2,1,0,1⟩,⟨4,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨56757488,15,⟨2,1,0,1⟩,[⟨2,1,0,1⟩,⟨6,2,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨130311023,8,⟨8,2,0,1⟩,[⟨3,1,0,1⟩,⟨4,1,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨7415098,8,⟨0,0,0,1⟩,[⟨4,1,0,1⟩,⟨5,2,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨5094183,8,⟨6,1,0,1⟩,[⟨4,1,0,1⟩,⟨5,2,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨494769,8,⟨4,1,0,1⟩,[⟨4,1,0,1⟩,⟨6,2,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨31218443,8,⟨6,2,0,1⟩,[⟨4,1,0,1⟩,⟨6,2,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨7228507,7,⟨2,1,0,1⟩,[⟨4,1,0,1⟩,⟨6,2,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨42035754,7,⟨5,2,0,1⟩,[⟨4,1,0,1⟩,⟨6,2,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨36972006,7,⟨12,4,0,2⟩,[⟨0,0,0,1⟩,⟨1,0,0,1⟩]⟩,
  ⟨8360912,7,⟨14,4,0,2⟩,[⟨0,0,0,1⟩,⟨1,0,0,1⟩]⟩,
  ⟨42893062,7,⟨9,3,0,2⟩,[⟨0,0,0,1⟩,⟨1,0,0,1⟩]⟩,
  ⟨9887078,7,⟨7,2,0,2⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨21243959,7,⟨5,2,0,2⟩,[⟨1,0,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨4747945,7,⟨6,2,0,2⟩,[⟨1,0,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨3161259,8,⟨13,4,0,2⟩,[⟨1,0,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨2592304,7,⟨13,4,0,2⟩,[⟨1,0,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨31218443,8,⟨13,4,0,2⟩,[⟨1,0,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨17026912,7,⟨12,4,0,2⟩,[⟨1,0,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨22780475,8,⟨5,2,0,2⟩,[⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨27641585,8,⟨3,1,0,2⟩,[⟨4,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨29108048,8,⟨2,1,0,2⟩,[⟨4,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨67446592,8,⟨20,6,0,4⟩,[]⟩,
  ⟨31218443,8,⟨23,7,0,4⟩,[]⟩,
  ⟨9037804,7,⟨11,4,0,4⟩,[]⟩,
  ⟨5588952,7,⟨20,6,0,4⟩,[]⟩,
  ⟨42035754,7,⟨22,7,0,4⟩,[]⟩,
  ⟨6327573,9,⟨11,4,0,4⟩,[]⟩,
  ⟨7591398,9,⟨12,4,0,4⟩,[]⟩,
  ⟨60839545,9,⟨13,4,0,4⟩,[]⟩,
  ⟨80316805,9,⟨16,4,0,4⟩,[]⟩,
  ⟨128714514,9,⟨17,4,0,4⟩,[]⟩,
  ⟨13108857,13,⟨16,4,0,4⟩,[]⟩,
  ⟨1446406,11,⟨12,4,0,4⟩,[]⟩,
  ⟨112253556,11,⟨13,4,0,4⟩,[]⟩
]

def scaleA3 : ℕ := 410598654

theorem labelsA3 : valid ⟨7,2,0,1⟩ rowsA3 = true := by decide +kernel


theorem checkA3 :
    Bi.check (2^48) (Bi.lit scaleA3 * lhsN 2 0) (account (basesN 2 0) rowsA3) = true := by
  decide +kernel


end ZudilinPositive.Packed

namespace ZudilinPositive.Packed
open Bi

def rowsA4 : List Line := [
  ⟨11022227154133,8,⟨0,0,0,0⟩,[⟨1,0,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨34180729281756,7,⟨0,0,0,0⟩,[⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨21801215919317,8,⟨0,0,0,0⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨16000318236339,8,⟨0,0,0,0⟩,[⟨0,0,0,1⟩,⟨7,2,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨1555532394034,8,⟨0,0,0,0⟩,[⟨1,0,0,1⟩,⟨7,2,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨11501904069766,7,⟨0,0,0,0⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨15565251313428,8,⟨2,0,0,0⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨4001177603695,7,⟨0,0,0,0⟩,[⟨3,1,0,1⟩,⟨4,1,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨29268068360787,7,⟨0,0,0,0⟩,[⟨3,1,0,1⟩,⟨4,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨5532659509552,7,⟨0,0,0,0⟩,[⟨4,1,0,1⟩,⟨7,2,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨4163144870833,7,⟨0,0,0,0⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨4247925994064,7,⟨0,0,0,0⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩,⟨5,2,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨1205374494934,7,⟨0,0,0,0⟩,[⟨0,0,0,1⟩,⟨5,2,0,1⟩,⟨7,2,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨4621909364568,8,⟨0,0,0,0⟩,[⟨0,0,0,1⟩,⟨6,2,0,1⟩,⟨7,2,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨5695479000361,7,⟨0,0,0,0⟩,[⟨1,0,0,1⟩,⟨2,1,0,1⟩,⟨4,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨6487120186213,8,⟨2,0,0,0⟩,[⟨1,0,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨828068104915,8,⟨2,0,0,0⟩,[⟨1,0,0,1⟩,⟨3,1,0,1⟩,⟨5,2,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨3956675587242,8,⟨2,0,0,0⟩,[⟨1,0,0,1⟩,⟨4,1,0,1⟩,⟨5,2,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨7944090824808,7,⟨0,0,0,0⟩,[⟨1,0,0,1⟩,⟨4,1,0,1⟩,⟨5,2,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨3471809605580,8,⟨0,0,0,0⟩,[⟨1,0,0,1⟩,⟨6,2,0,1⟩,⟨7,2,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨25120629304103,8,⟨2,0,0,0⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨6515268178070,8,⟨2,0,0,0⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨88526361530,7,⟨8,2,0,1⟩,[⟨0,0,0,1⟩]⟩,
  ⟨16718922441090,8,⟨4,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩]⟩,
  ⟨3082708691334,7,⟨6,2,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩]⟩,
  ⟨32256917949828,10,⟨4,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩]⟩,
  ⟨4792710264535,7,⟨6,2,0,1⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨2107071931099,8,⟨3,1,0,1⟩,[⟨1,0,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨45105719333082,8,⟨3,1,0,1⟩,[⟨1,0,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨828068104915,7,⟨1,0,0,1⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨906357747444,16,⟨4,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨3734250060696,14,⟨6,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨12218072820759,9,⟨5,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨24435634985952,10,⟨4,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨11253753337605,16,⟨4,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨8674601728797,14,⟨4,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨13636309353702,12,⟨5,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨15746932394595,9,⟨4,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨985075170965,14,⟨6,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨34023303348029,14,⟨2,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨1116848133404,13,⟨6,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨7380610481270,14,⟨6,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨17795115379336,12,⟨5,1,0,1⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨1354559639143,14,⟨6,1,0,1⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨9722909694528,14,⟨4,1,0,1⟩,[⟨0,0,0,1⟩,⟨4,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨2940872409952,12,⟨5,1,0,1⟩,[⟨0,0,0,1⟩,⟨4,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨7875441206141,14,⟨4,1,0,1⟩,[⟨0,0,0,1⟩,⟨4,1,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨20561814670871,14,⟨2,1,0,1⟩,[⟨0,0,0,1⟩,⟨4,1,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨1931488529854,14,⟨2,1,0,1⟩,[⟨0,0,0,1⟩,⟨5,2,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨3528258767069,12,⟨3,1,0,1⟩,[⟨0,0,0,1⟩,⟨5,2,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨599783649866,14,⟨3,1,0,1⟩,[⟨0,0,0,1⟩,⟨6,2,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨599783649866,14,⟨2,1,0,1⟩,[⟨0,0,0,1⟩,⟨7,2,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨3734250060696,14,⟨6,1,0,1⟩,[⟨1,0,0,1⟩,⟨2,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨9070553235027,8,⟨3,1,0,1⟩,[⟨1,0,0,1⟩,⟨2,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨1068919175817,10,⟨3,1,0,1⟩,[⟨1,0,0,1⟩,⟨2,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨5260983323888,14,⟨3,1,0,1⟩,[⟨1,0,0,1⟩,⟨2,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨2139773199241,8,⟨3,1,0,1⟩,[⟨1,0,0,1⟩,⟨2,1,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨1656136209830,8,⟨9,2,0,1⟩,[⟨1,0,0,1⟩,⟨2,1,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨4675958948679,9,⟨3,1,0,1⟩,[⟨1,0,0,1⟩,⟨2,1,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨3446152654997,14,⟨4,1,0,1⟩,[⟨1,0,0,1⟩,⟨3,1,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨2589692546187,14,⟨6,1,0,1⟩,[⟨1,0,0,1⟩,⟨3,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨371628239324,14,⟨2,1,0,1⟩,[⟨1,0,0,1⟩,⟨3,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨973314286631,9,⟨3,1,0,1⟩,[⟨1,0,0,1⟩,⟨3,1,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨4540348410160,10,⟨3,1,0,1⟩,[⟨1,0,0,1⟩,⟨3,1,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨2502138330137,14,⟨3,1,0,1⟩,[⟨1,0,0,1⟩,⟨4,1,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨156141323125,12,⟨5,1,0,1⟩,[⟨1,0,0,1⟩,⟨4,1,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨14756417958573,8,⟨9,2,0,1⟩,[⟨1,0,0,1⟩,⟨4,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨3230665738798,14,⟨2,1,0,1⟩,[⟨1,0,0,1⟩,⟨4,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨4991638370601,9,⟨3,1,0,1⟩,[⟨1,0,0,1⟩,⟨4,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨24296710160663,8,⟨3,1,0,1⟩,[⟨1,0,0,1⟩,⟨7,2,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨9831114778306,7,⟨2,1,0,1⟩,[⟨1,0,0,1⟩,⟨7,2,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨24083365598624,7,⟨1,0,0,1⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨1165217302730,8,⟨1,0,0,1⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨9616445359831,8,⟨2,0,0,1⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨3960381047518,8,⟨8,2,0,1⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨10523529201949,8,⟨9,2,0,1⟩,[⟨2,1,0,1⟩,⟨5,2,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨3152988899842,8,⟨10,2,0,1⟩,[⟨3,1,0,1⟩,⟨4,1,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨10011786921184,7,⟨8,2,0,1⟩,[⟨3,1,0,1⟩,⟨4,1,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨31948727789902,8,⟨9,2,0,1⟩,[⟨3,1,0,1⟩,⟨4,1,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨3612487972647,8,⟨1,0,0,1⟩,[⟨3,1,0,1⟩,⟨5,2,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨52039888880055,8,⟨0,0,0,1⟩,[⟨4,1,0,1⟩,⟨6,2,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨6995590624540,8,⟨6,1,0,1⟩,[⟨4,1,0,1⟩,⟨6,2,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨388689631048,8,⟨2,1,0,1⟩,[⟨4,1,0,1⟩,⟨6,2,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨218300014279,8,⟨6,2,0,1⟩,[⟨4,1,0,1⟩,⟨7,2,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨2199873385396,7,⟨2,1,0,1⟩,[⟨4,1,0,1⟩,⟨7,2,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨17398568917501,7,⟨5,2,0,1⟩,[⟨4,1,0,1⟩,⟨7,2,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨10194159049218,7,⟨3,1,0,1⟩,[⟨6,2,0,1⟩,⟨7,2,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨4777705275377,7,⟨2,1,0,1⟩,[⟨6,2,0,1⟩,⟨7,2,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨1706276646918,7,⟨15,4,0,2⟩,[⟨0,0,0,1⟩]⟩,
  ⟨472918836626,7,⟨12,4,0,2⟩,[⟨0,0,0,1⟩,⟨1,0,0,1⟩]⟩,
  ⟨14530984332197,7,⟨13,4,0,2⟩,[⟨0,0,0,1⟩,⟨1,0,0,1⟩]⟩,
  ⟨3734250060696,9,⟨13,3,0,2⟩,[⟨0,0,0,1⟩,⟨1,0,0,1⟩]⟩,
  ⟨906357747444,10,⟨13,3,0,2⟩,[⟨0,0,0,1⟩,⟨1,0,0,1⟩]⟩,
  ⟨12935806579733,8,⟨15,4,0,2⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩]⟩,
  ⟨16533746341842,7,⟨8,2,0,2⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩]⟩,
  ⟨529779281313,7,⟨13,4,0,2⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩]⟩,
  ⟨7746801449630,7,⟨11,3,0,2⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩]⟩,
  ⟨7549619256782,7,⟨7,2,0,2⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨8137062498283,7,⟨10,3,0,2⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨46448300764871,14,⟨8,3,0,2⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨3735354760375,7,⟨15,4,0,2⟩,[⟨0,0,0,1⟩,⟨5,2,0,1⟩]⟩,
  ⟨5459747296923,14,⟨14,3,0,2⟩,[⟨0,0,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨9923745552083,8,⟨15,4,0,2⟩,[⟨0,0,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨3528258767069,14,⟨8,3,0,2⟩,[⟨0,0,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨2197371644667,8,⟨15,4,0,2⟩,[⟨0,0,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨599783649866,9,⟨13,3,0,2⟩,[⟨0,0,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨2619365342724,14,⟨7,3,0,2⟩,[⟨1,0,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨6998092365269,7,⟨14,4,0,2⟩,[⟨1,0,0,1⟩,⟨6,2,0,1⟩]⟩,
  ⟨10194159049218,8,⟨13,3,0,2⟩,[⟨2,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨218300014279,8,⟨15,4,0,2⟩,[⟨2,1,0,1⟩,⟨8,2,0,1⟩]⟩,
  ⟨3216926259836,8,⟨19,5,0,3⟩,[]⟩,
  ⟨5532659509552,7,⟨19,5,0,3⟩,[]⟩,
  ⟨2415671658946,7,⟨21,6,0,3⟩,[]⟩,
  ⟨5383439834741,9,⟨17,4,0,3⟩,[]⟩,
  ⟨33933524155725,9,⟨18,4,0,3⟩,[]⟩,
  ⟨13226365540565,10,⟨16,4,0,3⟩,[]⟩,
  ⟨13017682056393,14,⟨16,4,0,3⟩,[]⟩,
  ⟨1656136209830,12,⟨18,4,0,3⟩,[]⟩,
  ⟨10523529201949,16,⟨12,4,0,3⟩,[⟨8,2,0,1⟩]⟩,
  ⟨4777705275377,7,⟨23,7,0,4⟩,[]⟩,
  ⟨27592727966719,7,⟨24,7,0,4⟩,[]⟩,
  ⟨8157480122087,9,⟨13,4,0,4⟩,[]⟩,
  ⟨1165217302730,10,⟨11,4,0,4⟩,[]⟩,
  ⟨24435634985952,10,⟨12,4,0,4⟩,[]⟩,
  ⟨12427043703972,10,⟨17,4,0,4⟩,[]⟩,
  ⟨26243668946709,10,⟨18,4,0,4⟩,[]⟩,
  ⟨10523529201949,10,⟨22,6,0,4⟩,[]⟩,
  ⟨34442894111854,16,⟨12,4,0,4⟩,[]⟩,
  ⟨6656265323743,16,⟨14,4,0,4⟩,[]⟩
]

def scaleA4 : ℕ := 166213566684527

theorem labelsA4 : valid ⟨8,2,0,1⟩ rowsA4 = true := by decide +kernel


theorem checkA4 :
    Bi.check (2^63) (Bi.lit scaleA4 * lhsN 3 0) (account (basesN 3 0) rowsA4) = true := by
  decide +kernel


end ZudilinPositive.Packed

namespace ZudilinPositive.Packed
open Bi

def rowsgeneric : List Line := [
  ⟨10,17,⟨0,0,0,0⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨66,17,⟨0,0,0,0⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨206,8,⟨0,0,0,0⟩,[⟨1,0,0,1⟩,⟨4,1,0,1⟩,⟨8,2,1,1⟩]⟩,
  ⟨1159,15,⟨0,0,0,0⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨294,8,⟨0,0,0,0⟩,[⟨3,1,0,1⟩,⟨4,1,0,1⟩,⟨8,2,1,1⟩]⟩,
  ⟨96,8,⟨0,0,0,0⟩,[⟨7,2,0,1⟩,⟨8,2,1,1⟩,⟨9,2,1,1⟩]⟩,
  ⟨34,8,⟨0,0,0,0⟩,[⟨0,0,0,1⟩,⟨1,0,0,1⟩,⟨8,2,1,1⟩,⟨9,2,1,1⟩]⟩,
  ⟨34,17,⟨0,0,0,0⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨9,2,1,1⟩]⟩,
  ⟨66,7,⟨0,0,0,0⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩,⟨8,2,1,1⟩]⟩,
  ⟨408,8,⟨0,0,0,0⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩,⟨8,2,1,1⟩]⟩,
  ⟨58,17,⟨0,0,0,0⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩,⟨8,2,1,1⟩]⟩,
  ⟨298,8,⟨0,0,0,0⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩,⟨8,2,1,1⟩,⟨9,2,1,1⟩]⟩,
  ⟨34,8,⟨2,0,0,0⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩,⟨8,2,1,1⟩,⟨9,2,1,1⟩]⟩,
  ⟨134,8,⟨2,0,0,0⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩,⟨8,2,1,1⟩,⟨4,1,1,1⟩]⟩,
  ⟨67,8,⟨0,0,0,0⟩,[⟨1,0,0,1⟩,⟨2,1,0,1⟩,⟨8,2,1,1⟩,⟨9,2,1,1⟩]⟩,
  ⟨34,17,⟨0,0,0,0⟩,[⟨1,0,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩,⟨8,2,1,1⟩]⟩,
  ⟨56,8,⟨0,0,0,0⟩,[⟨1,0,0,1⟩,⟨4,1,0,1⟩,⟨7,2,0,1⟩,⟨8,2,1,1⟩]⟩,
  ⟨68,8,⟨2,0,0,0⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩,⟨8,2,1,1⟩]⟩,
  ⟨64,15,⟨0,0,0,0⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩,⟨8,2,1,1⟩]⟩,
  ⟨34,17,⟨0,0,0,0⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩,⟨9,2,1,1⟩]⟩,
  ⟨88,8,⟨1,0,0,1⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨1165,17,⟨2,1,0,1⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨34,8,⟨3,1,0,1⟩,[⟨0,0,0,1⟩,⟨1,0,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨124,17,⟨8,2,1,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨58,17,⟨4,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨34,17,⟨9,2,1,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨104,10,⟨4,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨100,15,⟨2,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨34,17,⟨2,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨28,14,⟨2,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨28,12,⟨6,1,1,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨100,11,⟨4,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨300,8,⟨4,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨8,2,1,1⟩]⟩,
  ⟨34,15,⟨2,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨8,2,1,1⟩]⟩,
  ⟨34,8,⟨10,2,1,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨9,2,1,1⟩]⟩,
  ⟨52,8,⟨6,1,1,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨9,2,1,1⟩]⟩,
  ⟨108,10,⟨4,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨9,2,1,1⟩]⟩,
  ⟨34,14,⟨2,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨9,2,1,1⟩]⟩,
  ⟨34,14,⟨4,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨9,2,1,1⟩]⟩,
  ⟨34,11,⟨4,1,0,1⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩,⟨9,2,1,1⟩]⟩,
  ⟨34,15,⟨9,2,1,1⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨152,8,⟨7,2,0,1⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩,⟨8,2,1,1⟩]⟩,
  ⟨510,8,⟨3,1,0,1⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩,⟨9,2,1,1⟩]⟩,
  ⟨158,8,⟨6,1,1,1⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩,⟨9,2,1,1⟩]⟩,
  ⟨34,8,⟨1,0,0,1⟩,[⟨0,0,0,1⟩,⟨4,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨891,10,⟨4,1,0,1⟩,[⟨0,0,0,1⟩,⟨4,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨158,14,⟨2,1,0,1⟩,[⟨0,0,0,1⟩,⟨4,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨158,12,⟨6,1,1,1⟩,[⟨0,0,0,1⟩,⟨4,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨34,11,⟨4,1,0,1⟩,[⟨0,0,0,1⟩,⟨4,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨34,12,⟨6,1,1,1⟩,[⟨0,0,0,1⟩,⟨4,1,0,1⟩,⟨9,2,1,1⟩]⟩,
  ⟨134,8,⟨6,1,1,1⟩,[⟨0,0,0,1⟩,⟨7,2,0,1⟩,⟨8,2,1,1⟩]⟩,
  ⟨34,12,⟨4,1,0,1⟩,[⟨0,0,0,1⟩,⟨9,2,1,1⟩,⟨4,1,1,1⟩]⟩,
  ⟨34,8,⟨4,1,0,1⟩,[⟨1,0,0,1⟩,⟨2,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨10,8,⟨6,1,1,1⟩,[⟨1,0,0,1⟩,⟨2,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨24,8,⟨3,1,0,1⟩,[⟨1,0,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨34,8,⟨10,2,1,1⟩,[⟨1,0,0,1⟩,⟨3,1,0,1⟩,⟨8,2,1,1⟩]⟩,
  ⟨148,8,⟨3,1,0,1⟩,[⟨1,0,0,1⟩,⟨3,1,0,1⟩,⟨9,2,1,1⟩]⟩,
  ⟨399,8,⟨9,2,1,1⟩,[⟨1,0,0,1⟩,⟨4,1,0,1⟩,⟨8,2,1,1⟩]⟩,
  ⟨34,8,⟨1,0,0,1⟩,[⟨1,0,0,1⟩,⟨8,2,1,1⟩,⟨9,2,1,1⟩]⟩,
  ⟨270,8,⟨3,1,0,1⟩,[⟨1,0,0,1⟩,⟨8,2,1,1⟩,⟨9,2,1,1⟩]⟩,
  ⟨172,8,⟨4,1,0,1⟩,[⟨1,0,0,1⟩,⟨8,2,1,1⟩,⟨9,2,1,1⟩]⟩,
  ⟨202,15,⟨0,0,0,1⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨34,17,⟨1,0,0,1⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨98,17,⟨8,2,1,1⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨185,8,⟨1,0,0,1⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨8,2,1,1⟩]⟩,
  ⟨124,8,⟨10,2,1,1⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨8,2,1,1⟩]⟩,
  ⟨34,17,⟨2,1,0,1⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨9,2,1,1⟩]⟩,
  ⟨10,8,⟨2,0,0,1⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩,⟨4,1,1,1⟩]⟩,
  ⟨22,8,⟨1,0,0,1⟩,[⟨2,1,0,1⟩,⟨4,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨22,15,⟨0,0,0,1⟩,[⟨3,1,0,1⟩,⟨4,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨174,8,⟨10,2,1,1⟩,[⟨3,1,0,1⟩,⟨4,1,0,1⟩,⟨8,2,1,1⟩]⟩,
  ⟨358,8,⟨0,0,0,1⟩,[⟨4,1,0,1⟩,⟨7,2,0,1⟩,⟨8,2,1,1⟩]⟩,
  ⟨96,8,⟨9,2,1,1⟩,[⟨4,1,0,1⟩,⟨7,2,0,1⟩,⟨8,2,1,1⟩]⟩,
  ⟨448,8,⟨0,0,0,1⟩,[⟨4,1,0,1⟩,⟨8,2,1,1⟩,⟨9,2,1,1⟩]⟩,
  ⟨67,8,⟨2,1,0,1⟩,[⟨4,1,0,1⟩,⟨8,2,1,1⟩,⟨9,2,1,1⟩]⟩,
  ⟨58,8,⟨4,1,0,1⟩,[⟨4,1,0,1⟩,⟨8,2,1,1⟩,⟨9,2,1,1⟩]⟩,
  ⟨80,8,⟨3,1,0,1⟩,[⟨7,2,0,1⟩,⟨8,2,1,1⟩,⟨9,2,1,1⟩]⟩,
  ⟨300,8,⟨4,1,0,1⟩,[⟨7,2,0,1⟩,⟨8,2,1,1⟩,⟨9,2,1,1⟩]⟩,
  ⟨210,14,⟨15,3,1,2⟩,[⟨0,0,0,1⟩]⟩,
  ⟨10,8,⟨9,2,1,2⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩]⟩,
  ⟨1315,14,⟨11,3,0,2⟩,[⟨0,0,0,1⟩,⟨2,1,0,1⟩]⟩,
  ⟨210,8,⟨16,4,1,2⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨401,8,⟨11,3,1,2⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨232,8,⟨10,3,0,2⟩,[⟨0,0,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨122,8,⟨18,4,2,2⟩,[⟨0,0,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨34,8,⟨9,2,1,2⟩,[⟨0,0,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨58,8,⟨9,2,1,2⟩,[⟨0,0,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨18,8,⟨15,3,2,2⟩,[⟨0,0,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨149,8,⟨13,3,1,2⟩,[⟨0,0,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨101,8,⟨12,3,1,2⟩,[⟨0,0,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨240,8,⟨13,3,1,2⟩,[⟨1,0,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨328,8,⟨12,3,1,2⟩,[⟨1,0,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨247,8,⟨13,3,1,2⟩,[⟨1,0,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨13,8,⟨12,3,1,2⟩,[⟨1,0,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨34,8,⟨2,0,0,2⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨455,8,⟨13,3,1,2⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨22,15,⟨7,2,0,2⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨260,17,⟨2,1,0,2⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨34,17,⟨3,1,0,2⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨34,17,⟨10,3,1,2⟩,[⟨2,1,0,1⟩,⟨3,1,0,1⟩]⟩,
  ⟨52,8,⟨9,2,1,2⟩,[⟨2,1,0,1⟩,⟨7,2,0,1⟩]⟩,
  ⟨108,8,⟨10,2,1,2⟩,[⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨128,8,⟨12,3,1,2⟩,[⟨3,1,0,1⟩,⟨4,1,0,1⟩]⟩,
  ⟨587,14,⟨17,4,1,3⟩,[]⟩,
  ⟨728,14,⟨17,4,1,3⟩,[⟨0,0,0,1⟩]⟩,
  ⟨260,8,⟨12,3,1,4⟩,[]⟩,
  ⟨118,8,⟨14,4,1,4⟩,[]⟩,
  ⟨852,8,⟨21,5,2,4⟩,[]⟩,
  ⟨232,8,⟨25,6,2,4⟩,[]⟩,
  ⟨80,8,⟨27,7,2,4⟩,[]⟩,
  ⟨396,8,⟨28,7,2,4⟩,[]⟩,
  ⟨191,8,⟨23,6,2,4⟩,[]⟩,
  ⟨247,17,⟨19,5,1,4⟩,[]⟩,
  ⟨357,16,⟨15,4,1,4⟩,[]⟩,
  ⟨150,14,⟨13,4,1,4⟩,[]⟩,
  ⟨184,14,⟨19,4,1,4⟩,[]⟩,
  ⟨587,12,⟨13,4,0,4⟩,[]⟩,
  ⟨184,12,⟨15,4,0,4⟩,[]⟩,
  ⟨150,12,⟨17,4,2,4⟩,[]⟩,
  ⟨247,11,⟨14,4,0,4⟩,[]⟩
]

def scalegeneric : ℕ := 1525

theorem labelsgeneric : valid ⟨9,2,1,1⟩ rowsgeneric = true := by decide +kernel


theorem checkgeneric :
    Bi.check (2^30) (Bi.lit scalegeneric * lhsN 4 1) (account (basesN 4 1) rowsgeneric) = true := by
  decide +kernel


end ZudilinPositive.Packed

namespace ZudilinPositive.Packed.Link
noncomputable section
open Polynomial OMA.S_mo_85863 Overlap.Wide.Cert

abbrev B (A p : ℕ) := qbinom (A+p) p
abbrev Dn (A p : ℕ) := Overlap.Wide.side A p
abbrev W (A p : ℕ) := B (A-1) (p-1)
abbrev I (A : ℕ) := qbinom A 1
abbrev N (A : ℕ) := I (A-1)
abbrev J (A : ℕ) := qbinom A 2
def den : ℤ[X] := (1-q)*(1-q^2)

theorem den_ne : den ≠ 0 := by
  simpa [fac,den] using fac_ne 2

theorem good_zero : Good 0 := by intro i; simp

theorem good_one : Good 1 := by simpa using good_nat 1

theorem add_good {u v : ℤ[X]} (hu : Good u) (hv : Good v) : Good (u+v) := by
  intro i
  rw [coeff_add]
  exact add_nonneg (hu _) (hv _)

theorem goodG (n j : ℕ) : Good (qbinom n j) := gauss_coeff n j

theorem good_q (i : ℕ) : Good (q^i) := Overlap.Wide.nn_q i

theorem goodDn (A p : ℕ) : Good (Dn A p) := by
  cases p with
  | zero => exact good_zero
  | succ p => exact goodG _ _

theorem b_prev (A p : ℕ) (ha : 0<A) :
    B A p - Dn A p = q^p * B (A-1) p := by
  cases p with
  | zero => simp [B,Dn,Overlap.Wide.side,qbinom]
  | succ p =>
    change qbinom (A+p+1) (p+1) - qbinom (A+p) p = _
    unfold B
    rw [qbinom.eq_3,show A-1+(p+1) = A+p by omega,add_sub_cancel_left]

theorem good_gap (A p : ℕ) (ha : 0<A) : Good (B A p - Dn A p) := by
  rw [b_prev A p ha]
  exact good_mul (good_q _) (goodG _ _)

theorem prev_w (A p : ℕ) (ha : 0<A) (hp : 0<p) :
    Dn A p - W A p = q^A * Dn A (p-1) := by
  cases p with
  | zero => omega
  | succ p =>
    cases p with
    | zero => simp [Dn,W,B,Overlap.Wide.side,qbinom]
    | succ p =>
      unfold Dn W B
      simp only [Overlap.Wide.side,Nat.add_sub_cancel]
      rw [show A+(p+1)=A+p+1 by omega,Overlap.pascal _ _ (by omega),
        show A-1+(p+1)=A+p by omega,show A+p-p=A by omega]
      ring

theorem w_link (A p : ℕ) (ha : 0<A) (hp : 0<p) :
    (1-q^(A+p-1))*W A p = (1-q^A)*Dn A p := by
  cases p with
  | zero => omega
  | succ p =>
    unfold Dn W B
    simp only [Overlap.Wide.side,Nat.add_sub_cancel]
    have h := gauss_remove p (A-1)
    rw [show p+(A-1)=A-1+p by omega,show A-1+p+1=A+p by omega,
        show A-1+1=A by omega,show p+A=A+p by omega] at h
    exact h

theorem one_step (n : ℕ) : I (n+1)=1+q*I n := by
  simp [I,qbinom]

theorem one_high (n : ℕ) : I (n+1)=I n+q^n := by
  simpa [I,qbinom.eq_1] using Overlap.pascal n 0 (Nat.zero_le _)

theorem two_step (n : ℕ) : J (n+1)=I n+q^2*J n :=
  qbinom.eq_3 _ _

theorem one_scale (n : ℕ) : (1-q)*I n = 1-q^n := by
  induction n with
  | zero => simp [I,qbinom]
  | succ n ih =>
    rw [one_high,pow_succ]
    linear_combination ih

theorem two_scale (n : ℕ) (hn : 1 ≤ n) : den * J n = (1-q^(n-1))*(1-q^n) := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => simp [den,J,qbinom]
    | succ n ih =>
      specialize ih (by omega)
      rw [two_step]
      simp only [Nat.add_sub_cancel] at *
      rw [pow_succ q (n+1)]
      have h := one_scale (n+1)
      unfold den at *
      rw [pow_succ] at ih h ⊢
      linear_combination q^2*ih + (1-q^2)*h

theorem one_spare (n : ℕ) (hn : 2≤n) : Good (I n - q) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2+m=m+1+1 by omega,one_step,one_step]
  rw [show 1+q*(1+q*I m)-q=1+q^2*I m by ring]
  exact add_good good_one (good_mul (good_q _) (goodG _ _))

theorem j_spare (n : ℕ) (hn : 3≤n) : Good (J n - I n) := by
  induction n,hn using Nat.le_induction with
  | base =>
    have h : J 3 = I 3 := by simpa [J,I] using Overlap.symm 3 1 (by decide)
    rw [h,sub_self]
    exact good_zero
  | succ n h ih =>
    have e : J (n+1)-I (n+1) = J n-I n + q^(n-1)*(I n-q) := by
      rw [one_high,show J (n+1)=J n+q^(n-1)*I n from Overlap.pascal n 1 (by omega)]
      have e : q^(n-1)*q=q^n := by rw [←pow_succ,show n-1+1=n by omega]
      linear_combination e
    rw [e]
    exact add_good ih (good_mul (good_q _) (one_spare _ (by omega)))

theorem j_gap (A : ℕ) (ha : 1≤A) : Good (J A - N A) := by
  cases A with
  | zero => omega
  | succ a =>
    rw [two_step,N,Nat.add_sub_cancel]
    rw [add_sub_cancel_left]
    exact good_mul (good_q _) (goodG _ _)

theorem j_large (A : ℕ) (ha : 4≤A) : Good (J A - (1+q^2)*N A) := by
  cases A with
  | zero => omega
  | succ a =>
    rw [two_step,N,Nat.add_sub_cancel,
      show I a+q^2*J a-(1+q^2)*I a=q^2*(J a-I a) by ring]
    exact good_mul (good_q _) (j_spare _ (by omega))

theorem gap_two (p : ℕ) : Good (B 2 p - q*Dn 2 p) := by
  induction p with
  | zero => simpa [B,Dn,Overlap.Wide.side,qbinom] using good_one
  | succ p ih =>
    have h : B 2 (p+1) - q * Dn 2 (p+1) = 1 + q^2*(B 2 p-q*Dn 2 p) := by
      have s (t : ℕ) : B 2 t = J (t+2) := by
        unfold B J
        rw [show 2+t=t+2 by omega,←Overlap.symm _ t (by omega),show t+2-t=2 by omega]
      change B 2 (p+1) - q * B 2 p = _
      rw [s (p+1),s p,show p+1+2=p+2+1 by omega,two_step]
      have d : Dn 2 p = J (p+1) := by
        cases p with
        | zero => simp [Dn,Overlap.Wide.side,J,qbinom]
        | succ p => exact s p
      rw [d,two_step (p+1),one_step (p+1)]
      ring
    rw [h]
    exact add_good good_one (good_mul (good_q _) ih)

end
end ZudilinPositive.Packed.Link

namespace ZudilinPositive.Packed.Link
noncomputable section
open Polynomial OMA.S_mo_85863 Overlap.Wide.Cert

def atom (A p i : ℕ) : ℤ[X] :=
  let jw := J A * W A p
  let nw := N A * W A p
  let cp := I A * Dn A p
  let jc := J A * Dn A p
  match i with
  | 7 => jw
  | 8 => nw
  | 9 => cp
  | 10 => jc
  | 11 => jc-jw
  | 12 => cp-nw
  | 13 => jc-nw
  | 14 => jc-cp
  | 15 => jw-nw
  | 16 => if A=3 then 0 else jc-(1+q^2)*nw
  | 17 => if A=3 then 0 else jw-(1+q^2)*nw
  | _ => 0

theorem atom_good (A p i : ℕ) (ha : 3 ≤ A) (hp : 0<p) : Good (atom A p i) := by
  have hw : Good (Dn A p - W A p) := by
    rw [prev_w A p (by omega) hp]
    exact good_mul (good_q _) (goodDn _ _)
  have hjw : Good (J A * W A p) := good_mul (goodG _ _) (goodG _ _)
  have hjc : Good (J A * Dn A p) := good_mul (goodG _ _) (goodDn _ _)
  have hjd := good_mul (goodG A 2) hw
  have h1 : Good (I A-N A) := by
    cases A with
    | zero => omega
    | succ A =>
      rw [N,Nat.add_sub_cancel,one_high,add_sub_cancel_left]
      exact good_q _
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => exact good_zero
  | 7 => exact hjw
  | 8 => exact good_mul (goodG _ _) (goodG _ _)
  | 9 => exact good_mul (goodG _ _) (goodDn _ _)
  | 10 => exact hjc
  | 11 =>
    change Good (J A * _ - J A * _)
    rw [← mul_sub]
    exact hjd
  | 12 =>
    change Good (I A * Dn A p - N A * W A p)
    rw [show I A*Dn A p-N A*W A p =
      I A*(Dn A p-W A p)+(I A-N A)*W A p by ring]
    exact add_good (good_mul (goodG _ _) hw) (good_mul h1 (goodG _ _))
  | 13 =>
    change Good (J A * Dn A p - N A * W A p)
    rw [show J A*Dn A p-N A*W A p =
      J A*(Dn A p-W A p)+(J A-N A)*W A p by ring]
    exact add_good hjd (good_mul (j_gap _ (by omega)) (goodG _ _))
  | 14 =>
    change Good (J A * Dn A p - I A * Dn A p)
    rw [← sub_mul]
    exact good_mul (j_spare _ ha) (goodDn _ _)
  | 15 =>
    change Good (J A * W A p - N A * W A p)
    rw [← sub_mul]
    exact good_mul (j_gap _ (by omega)) (goodG _ _)
  | 16 =>
    simp only [atom]
    split_ifs with h
    · exact good_zero
    · rw [show J A*Dn A p-(1+q^2)*(N A*W A p)=J A*(Dn A p-W A p)+
        (J A-(1+q^2)*N A)*W A p by ring]
      exact add_good hjd (good_mul (j_large _ (by omega)) (goodG _ _))
  | 17 =>
    simp only [atom]
    split_ifs with h
    · exact good_zero
    · rw [← mul_assoc,← sub_mul]
      exact good_mul (j_large _ (by omega)) (goodG _ _)
  | _+18 => exact good_zero

def safeBase (m d i : ℕ) : Bi :=
  if m=2 ∧ 16 ≤ i then 0 else basesN m d i

theorem special3 :
    Bi.check (2^48) (Bi.lit scaleA3 * lhsN 2 0) (account (safeBase 2 0) rowsA3) = true := by
  decide +kernel

def normal (A p i : ℕ) : ℤ[X] :=
  let h := 1-q^(A-1)
  let j := 1-q^A
  let k := 1-q^(A+p-1)
  let jw := h*j
  let nw := h*(1-q^2)
  let cp := k*(1-q^2)
  let jc := h*k
  match i with
  | 7 => jw
  | 8 => nw
  | 9 => cp
  | 10 => jc
  | 11 => jc-jw
  | 12 => cp-nw
  | 13 => jc-nw
  | 14 => jc-cp
  | 15 => jw-nw
  | 16 => if A=3 then 0 else jc-(1+q^2)*nw
  | 17 => if A=3 then 0 else jw-(1+q^2)*nw
  | _ => 0

theorem normal_id (A p : ℕ) (ha : 3≤A) (hp : 0<p) (i : ℕ) :
    W A p * normal A p i = den * atom A p i := by
  have h1 := one_scale (A-1)
  have h2 := two_scale A (by omega)
  have h3 := w_link A p (by omega) hp
  have e7 : W A p * ((1-q^(A-1))*(1-q^A)) = den*(J A*W A p) := by
    rw [← h2]; ring
  have e8 : W A p * ((1-q^(A-1))*(1-q^2)) = den*(N A*W A p) := by
    rw [← h1]; unfold den N; ring
  have e9 : W A p * ((1-q^(A+p-1))*(1-q^2)) = den*(I A*Dn A p) := by
    rw [←mul_assoc,mul_comm (W A p),h3,←one_scale A]; unfold den; ring
  have e10 : W A p * ((1-q^(A-1))*(1-q^(A+p-1))) = den*(J A*Dn A p) := by
    rw [mul_left_comm,mul_comm (W A p),h3,← mul_assoc,←h2,mul_assoc]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+18 => simp [normal,atom]
  | 7 => exact e7
  | 8 => exact e8
  | 9 => exact e9
  | 10 => exact e10
  | 11 | 12 | 13 | 14 | 15 =>
    simp only [normal,atom]
    rw [mul_sub (W A p),mul_sub den]
    simp only [e7,e8,e9,e10]
  | 16 | 17 =>
    simp only [normal,atom]
    split_ifs
    · simp
    · rw [mul_sub (W A p),mul_sub den,mul_left_comm (W A p) (1+q^2),
        mul_left_comm den (1+q^2),e8]
      first | rw [e7] | rw [e10]

theorem source_id (A p m d a : ℕ) (hA : A=m+1+d*a) (h3 : m=2 ↔ A=3) (i : ℕ) :
    decode p a (safeBase m d i) = C (normal A (p+1) i) := by
  have eh : decode p a (Bi.point ⟨m,0,d,0⟩) = C (q^(A-1)) := by
    rw [decode_point]
    simp [exponent,show m+d*a=A-1 by omega]
  have ej : decode p a (Bi.point ⟨m+1,0,d,0⟩) = C (q^A) := by
    rw [decode_point]
    simp [exponent,hA]
  have ek : decode p a (Bi.point ⟨m+1,1,d,0⟩) = C (q^(A+(p+1)-1)) := by
    rw [decode_point]
    simp only [exponent,one_mul,Int.natCast_one,map_one,pow_zero,mul_one]
    rw [show m+1+p+d*a=A+(p+1)-1 by omega]
  have eq : decode p a (Bi.point ⟨2,0,0,0⟩) = C (q^2) := by
    rw [decode_point]; simp [exponent]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
    simp [safeBase,basesN,normal,decode_sub,decode_mul,decode_1,decode_0,eh,ej,ek,eq]
  | 16 | 17 =>
    by_cases h : A=3
    · simp [safeBase,h3,h,normal,decode_0]
    · simp [safeBase,h3,h,basesN,normal,decode_sub,decode_mul,decode_add,
        decode_1,eh,ej,ek,eq]
  | j+18 =>
    by_cases h : m=2
    · simp [safeBase,h,normal,decode_0,show 16 ≤ j+18 by omega]
    · simp [safeBase,h,basesN,normal,decode_0]

def y (u : ℕ) : Form := C (q^u)*X

def tail (A p : ℕ) : Form :=
  let a := y (p+1)
  let b := y (p+2)
  let c := y (p+3)
  let v := y 1
  let s := y (A+2*p+1)
  let u := y (2*p+5)
  C (J A * W A p)*(1-b)*(1-c)+C (N A * W A p)*(b-s)*(1-v)+
    C (J A * Dn A p)*c*(1-X)*(1-a)-C (I A * Dn A p)*c*u*(1-X)+
    (C q + C q * C q - 1)*C (J A * Dn A p)*v*s*u

theorem labelled (p a i j k : ℕ) :
    decode p a (Bi.point ⟨i,j,k,1⟩) = y (i+j*p+k*a) := by
  rw [decode_point]
  simp [y,exponent]

theorem src_q (p a : ℕ) : decode p a (Bi.point ⟨1,0,0,0⟩) = C q := by
  rw [decode_point]
  simp [exponent]

theorem src_z (p a : ℕ) : decode p a (Bi.point ⟨0,0,0,1⟩) = X := by
  rw [decode_point]
  simp [exponent]

theorem src_label (A p m d a : ℕ) (hA : A=m+1+d*a) :
    decode p a (Bi.point ⟨m+4,2,d,1⟩) = y (A+2*(p+1)+1) := by
  rw [labelled]
  congr 1
  omega

theorem raw_scale (A p m d a : ℕ) (ha : 3≤A) (hA : A=m+1+d*a)
    (h3 : m=2 ↔ A=3) (i : ℕ) :
    C (W A (p+1)) * decode p a (safeBase m d i) = C den * C (atom A (p+1) i) := by
  rw [source_id _ _ _ _ _ hA h3,← map_mul,← map_mul,normal_id _ _ ha (by omega)]

theorem lhs_scale (A p m d a : ℕ) (ha : 3≤A) (hA : A=m+1+d*a)
    (h3 : m=2 ↔ A=3) :
    C (W A (p+1)) * decode p a (lhsN m d) = C den * tail A (p+1) := by
  have e7 := raw_scale A p m d a ha hA h3 7
  have e8 := raw_scale A p m d a ha hA h3 8
  have e9 := raw_scale A p m d a ha hA h3 9
  have e10 := raw_scale A p m d a ha hA h3 10
  simp only [safeBase,show ¬16≤7 by decide,show ¬16≤8 by decide,
    show ¬16≤9 by decide,show ¬16≤10 by decide,and_false,if_false,atom] at e7 e8 e9 e10
  have et : decode p a (Bi.point ⟨1,0,0,1⟩) = y 1 := by
    rw [labelled]; simp
  have ea : decode p a (Bi.point ⟨2,1,0,1⟩) = y (p+1+1) := by
    rw [labelled,show 2+1*p+0*a=p+1+1 by omega]
  have eb : decode p a (Bi.point ⟨3,1,0,1⟩) = y (p+1+2) := by
    rw [labelled,show 3+1*p+0*a=p+1+2 by omega]
  have ec : decode p a (Bi.point ⟨4,1,0,1⟩) = y (p+1+3) := by
    rw [labelled,show 4+1*p+0*a=p+1+3 by omega]
  have eu : decode p a (Bi.point ⟨7,2,0,1⟩) = y (2*(p+1)+5) := by
    rw [labelled,show 7+2*p+0*a=2*(p+1)+5 by omega]
  simp only [lhsN,tail,decode_add,decode_sub,decode_mul,decode_1,src_label _ _ _ _ _ hA,
    src_q,src_z,et,ea,eb,ec,eu]
  let b := y (p+1+2)
  let c := y (p+1+3)
  let u := y (2*(p+1)+5)
  let s := y (A+2*(p+1)+1)
  linear_combination
    (1-b)*(1-c) * e7 + (b-s)*(1-y 1) * e8 - c*u*(1-X)*e9 +
    (c*(1-X)*(1-y (p+1+1))+(C q+C q*C q-1)*y 1*s*u)*e10

theorem tail_cert (A p m d a : ℕ) (ha : 3≤A) (hA : A=m+1+d*a)
    (h3 : m=2 ↔ A=3) (rs : List Line) (b n : ℕ) (hn : 0<n)
    (hv : valid ⟨m+5,2,d,1⟩ rs = true)
    (hc : Bi.check b (Bi.lit n * lhsN m d) (account (safeBase m d) rs) = true) :
    Positive (A+2*(p+1)+2) (tail A (p+1)) := by
  have l : A+2*(p+1)+2 = exponent p a ⟨m+5,2,d,1⟩ := by
    simp only [exponent]
    omega
  rw [l]
  exact certified p a _ rs hv _ _ _ _ den_ne (atom_good _ _ · ha (by omega))
    (raw_scale _ _ _ _ _ ha hA h3) _ _ (lhs_scale _ _ _ _ _ ha hA h3) b n hn hc

theorem tail_positive (A p : ℕ) (ha : 3≤A) (hp : 0<p) :
    Positive (A+2*p+2) (tail A p) := by
  cases p with
  | zero => omega
  | succ p =>
    by_cases e3 : A=3
    · subst A
      exact tail_cert 3 p 2 0 0 ha (by omega) (by omega) _ _ _
        (show 0<scaleA3 by decide) labelsA3 special3
    by_cases e4 : A=4
    · subst A
      have e : safeBase 3 0 = basesN 3 0 := by funext i; simp [safeBase]
      apply tail_cert 4 p 3 0 0 ha (by omega) (by omega) rowsA4 (2^63) scaleA4
        (by decide) labelsA4
      rw [e]
      exact checkA4
    have e : safeBase 4 1 = basesN 4 1 := by funext i; simp [safeBase]
    apply tail_cert A p 4 1 (A-5) ha (by omega) (by omega) rowsgeneric (2^30)
      scalegeneric (by decide) labelsgeneric
    rw [e]
    exact checkgeneric


end
end ZudilinPositive.Packed.Link

namespace ZudilinPositive.Packed.Link
noncomputable section
open Polynomial OMA.S_mo_85863 Overlap.Wide.Cert

def atom2 (p i : ℕ) : ℤ[X] :=
  let b := B 2 p
  let c := Dn 2 p
  let d := Dn 2 (p-1)
  match i with
  | 0 => b
  | 1 => c
  | 2 => d
  | 3 => b-c
  | 4 => c-d
  | 5 => b-q*c
  | 6 => c-q*d
  | _ => 0

theorem good2 (p i : ℕ) : Good (atom2 (p+1) i) := by
  match i with
  | 0 => exact goodG _ _
  | 1 => exact goodDn 2 (p+1)
  | 2 => exact goodDn 2 p
  | 3 => exact good_gap 2 (p+1) (by decide)
  | 4 => exact good_gap 2 p (by decide)
  | 5 => exact gap_two (p+1)
  | 6 => exact gap_two p
  | _+7 => exact good_zero

theorem b_two (t : ℕ) : B 2 t = J (t+2) := by
  unfold B J
  rw [show 2+t=t+2 by omega,←Overlap.symm _ t (by omega),show t+2-t=2 by omega]

theorem d_two (t : ℕ) : Dn 2 t = J (t+1) := by
  cases t with
  | zero => simp [Dn,Overlap.Wide.side,J,qbinom]
  | succ t => exact b_two t

theorem fixed (p i j l : ℕ) :
    decode p 0 (Bi.point ⟨i,j,0,l⟩) = C (q^(i+j*p))*X^l := by
  rw [decode_point]; simp [exponent]

theorem norm2 (p i : ℕ) : C (1:ℤ[X]) * decode p 0 (basesA2 i) =
    C den * C (atom2 (p+1) i) := by
  have b0 : den * B 2 (p+1) = (1-q^(2+p))*(1-q^(3+p)) := by
    rw [b_two,two_scale _ (by omega),show p+1+2-1=2+p by omega,show p+1+2=3+p by omega]
  have b1 : den * Dn 2 (p+1) = (1-q^(1+p))*(1-q^(2+p)) := by
    rw [d_two,two_scale _ (by omega),show p+1+1-1=1+p by omega,show p+1+1=2+p by omega]
  have b2 : den * Dn 2 p = (1-q^p)*(1-q^(1+p)) := by
    rw [d_two,two_scale _ (by omega),Nat.add_sub_cancel,add_comm p 1]
  have h0 := congrArg (C : ℤ[X] →+* Form) b0
  have h1 := congrArg (C : ℤ[X] →+* Form) b1
  have h2 := congrArg (C : ℤ[X] →+* Form) b2
  simp only [map_mul,map_sub,map_one] at h0 h1 h2
  have v0 : decode p 0 (basesA2 0) = C den * C (atom2 (p+1) 0) := by
    simp only [atom2,basesA2,decode_mul,decode_sub,decode_1,fixed,
      pow_zero,one_mul,mul_one]
    exact h0.symm
  have v1 : decode p 0 (basesA2 1) = C den * C (atom2 (p+1) 1) := by
    simp only [atom2,basesA2,decode_mul,decode_sub,decode_1,fixed,
      pow_zero,one_mul,mul_one]
    exact h1.symm
  have v2 : decode p 0 (basesA2 2) = C den * C (atom2 (p+1) 2) := by
    simp only [atom2,basesA2,decode_mul,decode_sub,decode_1,fixed,
      pow_zero,one_mul,mul_one,zero_add,Nat.add_sub_cancel]
    exact h2.symm
  rw [map_one,one_mul]
  match i with
  | 0 => exact v0
  | 1 => exact v1
  | 2 => exact v2
  | 3 =>
    change decode p 0 (basesA2 0 - basesA2 1) =
      C den * C (atom2 (p+1) 0 - atom2 (p+1) 1)
    rw [decode_sub,v0,v1,map_sub,mul_sub]
  | 4 =>
    change decode p 0 (basesA2 1 - basesA2 2) =
      C den * C (atom2 (p+1) 1 - atom2 (p+1) 2)
    rw [decode_sub,v1,v2,map_sub,mul_sub]
  | 5 =>
    change decode p 0 (basesA2 0 - Bi.point ⟨1,0,0,0⟩ * basesA2 1) =
      C den * C (atom2 (p+1) 0 - q * atom2 (p+1) 1)
    rw [decode_sub,decode_mul,src_q,v0,v1,map_sub,map_mul,mul_sub,mul_left_comm (C q)]
  | 6 =>
    change decode p 0 (basesA2 1 - Bi.point ⟨1,0,0,0⟩ * basesA2 2) =
      C den * C (atom2 (p+1) 1 - q * atom2 (p+1) 2)
    rw [decode_sub,decode_mul,src_q,v1,v2,map_sub,map_mul,mul_sub,mul_left_comm (C q)]
  | _+7 => simp [atom2,basesA2,decode_0]

def a0 (p : ℕ) : Form := 1-y (p+1)*y (2*p+4)
def a1 (p : ℕ) : Form := 1-y (p+2)*y (2*p+4)

def factor (A p : ℕ) : Form :=
  1-y (p+1)-y (p+2)-y (p+3)+(y (p+1)+y (p+2))*y (A+2*p+2)

def wx (A p : ℕ) : Form := C (q^(6*p+A+8))*X^4

def mid (A p : ℕ) : Form :=
  a1 p*factor A p + (1-y (p+1))*(C q-y (p+1)*y (2*p+4))
    + (C q+C q*C q-1)*wx A p

def adjust2 (p : ℕ) : Form :=
  (C q*C q-1)*(C (q^(2*p+1))*X^2)*(1-y (2*p+3))*(1-y (2*p+4))

def extra2 (p : ℕ) : Form :=
  (1+C q)*(1-C (q^(p+2)))*(C (q^(5*p+9))*X^3)*(1-X)

def boundary (p : ℕ) : Form :=
  C (B 2 p)*(a0 p)*(a1 p)+C (Dn 2 p)*(mid 2 p+adjust2 p-extra2 p)+
    C (Dn 2 (p-1))*(1-y (p+2))*factor 2 p

theorem lhs2 (p : ℕ) :
    C (1:ℤ[X]) * decode p 0 lhsA2 = C den * boundary (p+1) := by
  have h0 := norm2 p 0
  have h1 := norm2 p 1
  have h2 := norm2 p 2
  simp only [map_one,one_mul,atom2] at h0 h1 h2
  have e1 : decode p 0 (Bi.point ⟨2,1,0,1⟩) = y (p+1+1) := by
    rw [labelled,show 2+1*p+0*0=p+1+1 by omega]
  have e2 : decode p 0 (Bi.point ⟨3,1,0,1⟩) = y (p+1+2) := by
    rw [labelled,show 3+1*p+0*0=p+1+2 by omega]
  have e3 : decode p 0 (Bi.point ⟨4,1,0,1⟩) = y (p+1+3) := by
    rw [labelled,show 4+1*p+0*0=p+1+3 by omega]
  have e4 : decode p 0 (Bi.point ⟨5,2,0,1⟩) = y (2*(p+1)+3) := by
    rw [labelled,show 5+2*p+0*0=2*(p+1)+3 by omega]
  have e5 : decode p 0 (Bi.point ⟨6,2,0,1⟩) = y (2*(p+1)+4) := by
    rw [labelled,show 6+2*p+0*0=2*(p+1)+4 by omega]
  have e6 : decode p 0 (Bi.point ⟨16,6,0,4⟩) = wx 2 (p+1) := by
    rw [fixed,wx,show 16+6*p=6*(p+1)+2+8 by omega]
  have e7 : decode p 0 (Bi.point ⟨3,2,0,2⟩) = C (q^(2*(p+1)+1))*X^2 := by
    rw [fixed,show 3+2*p=2*(p+1)+1 by omega]
  have e8 : decode p 0 (Bi.point ⟨3,1,0,0⟩) = C (q^(p+1+2)) := by
    rw [fixed,show 3+1*p=p+1+2 by omega,pow_zero,mul_one]
  have e9 : decode p 0 (Bi.point ⟨14,5,0,3⟩) = C (q^(5*(p+1)+9))*X^3 := by
    rw [fixed,show 14+5*p=5*(p+1)+9 by omega]
  simp only [lhsA2,boundary,decode_add,decode_mul,decode_sub,decode_1,
    e1,e2,e3,e4,e5,e6,e7,e8,e9,h0,h1,h2,src_z,src_q,
    map_one,one_mul,a0,a1,mid,adjust2,extra2,factor,
    show 2+2*(p+1)+2=2*(p+1)+4 by omega]
  ring

theorem boundary_positive (p : ℕ) (hp : 0<p) :
    Positive (2+2*p+2) (boundary p) := by
  cases p with
  | zero => omega
  | succ p =>
    have l : 2+2*(p+1)+2 = exponent p 0 ⟨6,2,0,1⟩ := by
      simp only [exponent]
      omega
    rw [l]
    exact certified p 0 _ _ labelsA2 _ _ _ _ den_ne (good2 p)
      (norm2 p) _ _ (lhs2 p) _ _ (show 0<scaleA2 by decide) checkA2

end
end ZudilinPositive.Packed.Link

namespace ZudilinPositive.Packed.Link
noncomputable section
open Polynomial OMA.S_mo_85863 Overlap.Wide.Cert

theorem stable (L h j n : ℕ) (f : Form) (hj : j≤h) (hn : j≤n) :
    (f * window L h).coeff j = (f * window L n).coeff j := by
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro uv huv
  have hu := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
  rw [window_coeff _ _ _ (by omega),window_coeff _ _ _ (by omega)]

theorem pos_one (L : ℕ) : Positive L 1 := by
  exact positive_packet L [] (by simp) (by simp)

theorem pos_zero (L : ℕ) : Positive L 0 := by
  intro j i
  simp

theorem pos_C {L : ℕ} {g : Form} {v : ℤ[X]} (hv : Good v) (hg : Positive L g) :
    Positive L (C v*g) := by
  intro j i
  rw [mul_assoc,coeff_C_mul]
  exact good_mul hv (hg j) i

theorem pos_X {L : ℕ} {g : Form} (k : ℕ) (hg : Positive L g) :
    Positive L (X^k*g) := by
  intro j i
  rw [mul_assoc,coeff_X_pow_mul']
  split_ifs
  · rw [stable _ j _ (j-k) _ (by omega) le_rfl]
    exact hg _ _
  · simp

theorem pos_y {L : ℕ} {g : Form} (u : ℕ) (hg : Positive L g) :
    Positive L (y u*g) := by
  rw [y,mul_assoc]
  apply pos_C (good_q _)
  simpa using pos_X 1 hg

theorem pos_constant {L : ℕ} {v : ℤ[X]} (hv : Good v) :
    Positive L (C v) := by
  simpa using pos_C hv (pos_one L)

theorem y_mul (i j k l : ℕ) (e : i+j=k+l) : y i * y j = y k * y l := by
  unfold y
  rw [mul_mul_mul_comm,mul_mul_mul_comm (C (q^k)),←map_mul,←map_mul,
    ←pow_add,←pow_add,e]

theorem pair_pos {L : ℕ} {g : Form} (i j : ℕ)
    (hi : Positive L ((1-y i)*g)) (hj : Positive L ((1-y j)*g)) :
    Positive L ((1-y i*y j)*g) := by
  rw [show (1-y i*y j)*g=(1-y i)*g+y i*((1-y j)*g) by ring]
  exact positive_add _ hi (pos_y _ hj)

theorem pair2 (L i j : ℕ) (hi : i≤L) (hj : j≤L) (hne : i≠j) :
    Positive L ((1-y i)*(1-y j)) := by
  simpa [packet,y,mul_comm] using positive_packet L [i,j] (by simp [hne])
    (by simp [hi,hj])

theorem pair3 (L i j k : ℕ) (hi : i≤L) (hj : j≤L) (hk : k≤L)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    Positive L ((1-y i)*((1-y j)*(1-y k))) := by
  simpa [packet,y,mul_comm] using positive_packet L [i,j,k] (by simp [hij,hik,hjk])
    (by simp [hi,hj,hk])

theorem pair_one (L i j k : ℕ) (hi : i≤L) (hj : j≤L) (hk : k≤L)
    (hik : i≠k) (hjk : j≠k) :
    Positive L ((1-y i*y j)*(1-y k)) :=
  pair_pos i j (pair2 L i k hi hk hik) (pair2 L j k hj hk hjk)

theorem pair_two (L i j k l : ℕ) (hi : i≤L) (hj : j≤L) (hk : k≤L) (hl : l≤L)
    (hik : i≠k) (hil : i≠l) (hjk : j≠k) (hjl : j≠l) :
    Positive L ((1-y i*y j)*(1-y k*y l)) := by
  apply pair_pos
  · rw [mul_comm]
    exact pair_one _ _ _ _ hk hl hi hik.symm hil.symm
  · rw [mul_comm]
    exact pair_one _ _ _ _ hk hl hj hjk.symm hjl.symm

theorem pair_three (L i j k l m : ℕ) (hi : i≤L) (hj : j≤L) (hk : k≤L) (hl : l≤L)
    (hm : m≤L) (hik : i≠k) (hil : i≠l) (hjk : j≠k) (hjl : j≠l)
    (him : i≠m) (hjm : j≠m) (hkm : k≠m) (hlm : l≠m) :
    Positive L ((1-y i*y j)*((1-y k*y l)*(1-y m))) := by
  apply pair_pos
  · rw [mul_left_comm]
    apply pair_pos
    · exact pair3 _ _ _ _ hk hi hm hik.symm hkm him
    · exact pair3 _ _ _ _ hl hi hm hil.symm hlm him
  · rw [mul_left_comm]
    apply pair_pos
    · exact pair3 _ _ _ _ hk hj hm hjk.symm hkm hjm
    · exact pair3 _ _ _ _ hl hj hm hjl.symm hlm hjm

def twice (p : ℕ) : Form := (1-y (p+1))^2*(1-y (p+1)^2)

def apart (p l : ℕ) : Form := (1-y (p+1)^2)*((1-y (p+1))*(1-y l))

theorem apart_pos (p L r s l : ℕ) (he : p+1+(p+1)=r+s) (hr : r≤L) (hs : s≤L)
    (hl : l≤L) (hp : p+1≤L) (hrp : r≠p+1) (hsp : s≠p+1)
    (hrl : r≠l) (hsl : s≠l) (hlp : p+1≠l) : Positive L (apart p l) := by
  rw [apart,pow_two,y_mul _ _ _ _ he]
  apply pair_pos
  · exact pair3 _ _ _ _ hr hp hl hrp hrl hlp
  · exact pair3 _ _ _ _ hs hp hl hsp hsl hlp

theorem y_step (u : ℕ) : y (u+1) = C q*y u := by
  rw [y,y,pow_succ,map_mul]
  ring

theorem twice2 (p L : ℕ) (hp : 0<p) (hL : p+3≤L) :
    Positive L (C (I 2)*twice p) := by
  have id : C (I 2)*twice p = apart p (p+2)+C q * apart p p := by
    have i2 : I 2=1+q := by rw [one_step]; simp [I,qbinom]
    unfold apart twice
    rw [i2,map_add,map_one,y_step (p+1),y_step p]
    ring
  rw [id]
  apply positive_add
  · apply apart_pos _ _ (p-1) (p+3) <;> omega
  · apply pos_C (show Good q by simpa using good_q 1)
    apply apart_pos _ _ (p-1) (p+3) <;> omega

theorem twice3 (p L : ℕ) (hp : 0<p) (hL : p+3≤L) :
    Positive L (C (I 3)*twice p) := by
  have id : C (I 3)*twice p =
      C (I 2)*apart p (p+2)+C (q^2) * apart p (p-1) := by
    have i2 : I 2=1+q := by rw [one_step]; simp [I,qbinom]
    unfold apart twice
    rw [one_step 2,i2,map_add,map_one,map_mul,map_add,map_one,map_pow,
      y_step (p+1),y_step p,show y p=C q*y (p-1) by rw [← y_step,Nat.sub_add_cancel hp]]
    ring
  rw [id]
  apply positive_add
  · apply pos_C (goodG _ _)
    apply apart_pos _ _ (p-1) (p+3) <;> omega
  · apply pos_C (good_q _)
    apply apart_pos _ _ p (p+2) <;> omega

theorem twiceI (n p L : ℕ) (hp : 0<p) (hL : p+3≤L) (hn : 2≤n) :
    Positive L (C (I n)*twice p) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 => omega
    | 2 => exact twice2 _ _ hp hL
    | 3 => exact twice3 _ _ hp hL
    | n+4 =>
      have e : I (n+4)=I 2+q^2*I (n+2) := by
        have i2 : I 2=1+q := by rw [one_step]; simp [I,qbinom]
        rw [one_step (n+3),one_step (n+2),i2]
        ring
      rw [e,map_add,map_mul,add_mul,mul_assoc]
      exact positive_add _ (twice2 _ _ hp hL)
        (pos_C (good_q _) (ih (n+2) (by omega) (by omega)))

theorem twiceJ (A p L : ℕ) (hp : 0<p) (hL : p+3≤L) (ha : 3≤A) :
    Positive L (C (J A)*twice p) := by
  induction A,ha using Nat.le_induction with
  | base =>
    rw [show J 3=I 3 by simpa [J,I] using Overlap.symm 3 1 (by decide)]
    exact twice3 _ _ hp hL
  | succ A ha ih =>
    rw [two_step,map_add,map_mul,add_mul,mul_assoc]
    exact positive_add _ (twiceI _ _ _ hp hL (by omega)) (pos_C (good_q _) ih)

end
end ZudilinPositive.Packed.Link

namespace ZudilinPositive.Packed.Link
noncomputable section
open Polynomial OMA.S_mo_85863 Overlap.Wide.Cert

abbrev L (A p : ℕ) := A+2*p+2

def splitS (A p : ℕ) : Form :=
  let a := y (p+1)
  let b := y (p+2)
  let c := y (p+3)
  let t := y (2*p+2)
  let s := y (A+2*p+1)
  C (J A*B A p)*((1-b)*(1-a*c)+C q*a*t*(1-y 2)) +
  C (J A*Dn A p)*(1-a)*(1-c)+C (B A p-Dn A p)*b*
    (C (J A-N A)*(1-a)+C (N A)*(1-s))

theorem pos_a (A p : ℕ) (ha : 3≤A) (hp : 0<p) :
    Positive (L A p) (a1 p*((1-y (p+2))*(1-y (p+1)*y (p+3)))) := by
  rw [a1,y_mul (p+2) (2*p+4) (p+1) (2*p+5) (by omega),
    y_mul (p+1) (p+3) 0 (2*p+4) (by omega),mul_comm (1-y (p+2))]
  unfold L
  apply pair_three <;> omega

theorem pos_b (A p : ℕ) (ha : 3≤A) (hp : 0<p) :
    Positive (L A p) (a1 p*(C q*y (p+1)*y (2*p+2)*(1-y 2))) := by
  rw [mul_left_comm,mul_assoc,mul_assoc]
  apply pos_C (show Good q by simpa using good_q 1)
  apply pos_y
  apply pos_y
  unfold a1 L
  apply pair_one <;> omega

theorem pos_c (A p : ℕ) (ha : 3≤A) (hp : 0<p) :
    Positive (L A p) (a1 p*((1-y (p+1))*(1-y (p+3)))) := by
  unfold a1 L
  apply pair_pos
  · apply pair3 <;> omega
  · apply pair3 <;> omega

theorem pos_s (A p : ℕ) (ha : 3≤A) :
    Positive (L A p) (a1 p*(1-y (A+2*p+1))) := by
  unfold a1 L
  by_cases e : A=3
  · rw [y_mul (p+2) (2*p+4) (p+1) (2*p+5) (by omega)]
    apply pair_one <;> omega
  · apply pair_one <;> omega

theorem pos_S (A p : ℕ) (ha : 3≤A) (hp : 0<p) :
    Positive (L A p) (a1 p * splitS A p) := by
  rw [splitS,mul_add,mul_add]
  apply positive_add
  · apply positive_add
    · rw [mul_left_comm,mul_add]
      apply pos_C (good_mul (goodG _ _) (goodG _ _))
      exact positive_add _ (pos_a _ _ ha hp) (pos_b _ _ ha hp)
    · rw [mul_assoc (C _),mul_left_comm]
      exact pos_C (good_mul (goodG _ _) (goodDn _ _)) (pos_c _ _ ha hp)
  · rw [mul_left_comm,mul_assoc,mul_add]
    apply pos_C (good_gap _ _ (by omega))
    apply pos_y
    apply positive_add
    · rw [mul_left_comm]
      apply pos_C (j_gap _ (by omega))
      unfold a1 L
      apply pair_one <;> omega
    · rw [mul_left_comm]
      exact pos_C (goodG _ _) (pos_s _ _ ha)

def bonus (A p : ℕ) : Form :=
  if A=3 then 0 else C (q^3*N A*(B A p-Dn A p))*wx A p

theorem bonus_pos (A p : ℕ) (ha : 3≤A) : Positive (L A p) (bonus A p) := by
  rw [bonus]
  split_ifs
  · exact pos_zero _
  · apply pos_C (good_mul (good_mul (good_q _) (goodG _ _))
      (good_gap _ _ (by omega)))
    apply pos_C (good_q _)
    simpa using pos_X 4 (pos_one (L A p))

def expanded (A p : ℕ) : Form :=
  a1 p*splitS A p + C (J A*Dn A (p-1))*((1-y (p+1))*((1-y (p+2))*(1-y (p+3)))) +
  C (q*Dn A p)*(C (J A)*twice p)+bonus A p+C (q^(p-1))*(y (p+2)*tail A p)

theorem expanded_pos (A p : ℕ) (ha : 3≤A) (hp : 0<p) :
    Positive (L A p) (expanded A p) := by
  rw [expanded]
  apply positive_add
  · apply positive_add
    · apply positive_add
      · apply positive_add
        · exact pos_S _ _ ha hp
        · apply pos_C (good_mul (goodG _ _) (goodDn _ _))
          unfold L
          apply pair3 <;> omega
      · apply pos_C (good_mul (show Good q by simpa using good_q 1) (goodDn _ _))
        exact twiceJ _ _ _ hp (by unfold L; omega) ha
    · exact bonus_pos _ _ ha
  · exact pos_C (good_q _) (pos_y _ (tail_positive _ _ ha hp))

theorem corner_pos (A : ℕ) (ha : 2≤A) :
    Positive (L A 0) (C (J A)*(a0 0*a1 0)) := by
  apply pos_C (goodG _ _)
  rw [a0,a1,y_mul (0+2) (2*0+4) 3 3 (by omega)]
  unfold L
  apply pair_two <;> omega

end
end ZudilinPositive.Packed.Link

namespace ZudilinPositive.Packed.Link
noncomputable section
open Polynomial OMA.S_mo_85863 Overlap.Wide.Cert

theorem j_link (A : ℕ) (ha : 1≤A) : (1-q^2)*J A=(1-q^A)*N A := by
  apply (mul_right_inj' (show 1-q ≠ 0 by
    intro h
    have := congrArg (Polynomial.eval (0:ℤ)) h
    simp [q] at this)).mp
  rw [←mul_assoc,show (1-q)*(1-q^2)=den from rfl,two_scale A ha,← one_scale (A-1)]
  unfold N
  ring

theorem splitS_eq (A p : ℕ) (ha : 3≤A) :
    C (J A*B A p)*a0 p + C (J A*Dn A p)*factor A p = splitS A p := by
  have h1 := congrArg (C : ℤ[X] →+* Form) (Overlap.Wide.link A p).symm
  have h2 := congrArg (C : ℤ[X] →+* Form) (j_link A (by omega))
  have he : q^(2*p)=(q^p)^2 := by rw [mul_comm,pow_mul]
  simp only [splitS,a0,factor,y,pow_add,he,map_mul,map_pow,map_one,map_sub,
    pow_one,B,Dn] at h1 h2 ⊢
  let a : Form := C q^p * C q * X
  let b : Form := C q^p * C q^2 * X
  linear_combination
    a*b*C (qbinom (A+p) p)*C q^p * h2 +
    (a*b*C (N A)-C (J A)*(a+b)*b)*h1

theorem c_gap (A p : ℕ) (ha : 0<A) (hp : 0<p) :
    Dn A p - Dn A (p-1) = q^(p-1)*W A p := by
  cases p with
  | zero => omega
  | succ p => exact b_prev A p ha

theorem d_link (A p : ℕ) (hp : 0<p) :
    (1-q^(A+p-1))*Dn A (p-1)=(1-q^(p-1))*Dn A p := by
  cases p with
  | zero => omega
  | succ p =>
    rw [show A+(p+1)-1=A+p by omega, Nat.add_sub_cancel]
    exact (Overlap.Wide.link A p).symm

theorem n_link (A p : ℕ) (ha : 0<A) (hp : 0<p) :
    (1-q^2)*(J A*Dn A p) = N A*((1-q^(A+p-1))*W A p) := by
  rw [w_link _ _ ha hp,←mul_assoc,j_link _ ha]
  ring

def inner (A p : ℕ) : Form :=
  C (J A*Dn A p) * (1-y (p+1))*(C q-y (p+1)*y (2*p+4)) +
    C (J A*Dn A (p-1))*(1-y (p+2))*factor A p

def mini (A p : ℕ) : Form :=
  C (J A * W A p)*(1-y (p+2))*(1-y (p+3))+
  C (N A * W A p)*(y (p+2)-y (A+2*p+1))*(1-y 1)+
  C (J A * Dn A p)*y (p+3)*(1-X)*(1-y (p+1))

theorem inner_eq (A p : ℕ) (ha : 3≤A) (hp : 0<p) :
    inner A p = C (J A * Dn A (p-1))*
      ((1-y (p+1))*((1-y (p+2))*(1-y (p+3)))) +
      C (q*Dn A p)*(C (J A)*twice p)+C (q^(p-1))*(y (p+2)*mini A p) := by
  have h1 := congrArg (C : ℤ[X] →+* Form) (d_link A p hp)
  have h2 := congrArg (C : ℤ[X] →+* Form) (c_gap A p (by omega) hp)
  have h3 := congrArg (C : ℤ[X] →+* Form) (n_link A p (by omega) hp)
  have h4 : q^(2*p)=(q^p)^2 := by rw [mul_comm,pow_mul]
  have h5 : q^p=q^(p-1)*q := by rw [←pow_succ,show p-1+1=p by omega]
  simp only [inner,factor,mini,twice,y,show A+p-1=A+(p-1) by omega,
    pow_add,h4,h5,map_mul,map_pow,map_one,map_sub,pow_one] at h1 h2 h3 ⊢
  let r : Form := C q^(p-1)
  let a : Form := r * C q^2 * X
  let b : Form := r * C q^3 * X
  let c : Form := r * C q^4 * X
  let t : Form := r^2 * C q^4 * X
  linear_combination
    -(C (J A)*(1-b)*(a+b)*c)*h1 +
    C (J A)*b*(1-b)*(1-c)*h2 +
    a*t*(1-C q*X)*h3

end
end ZudilinPositive.Packed.Link

namespace ZudilinPositive.Packed.Link
noncomputable section
open Polynomial OMA.S_mo_85863 Overlap.Wide.Cert

def chargeK (A p : ℕ) : Form :=
  C (I A*Dn A p)*(C (q^(5*p+9))*X^3)*(1-X)

def skin (A p : ℕ) : Form :=
  C (J A*B A p)*(a0 p*a1 p)+C (J A*Dn A p)*mid A p+
  C (J A*Dn A (p-1))*(1-y (p+2))*factor A p+bonus A p-chargeK A p

theorem tail_balance (A p : ℕ) (hp : 0<p) :
    C (q^(p-1))*(y (p+2)*tail A p) =
      C (q^(p-1))*(y (p+2)*mini A p)
      + (C q+C q*C q-1)*C (J A*Dn A p)*wx A p-chargeK A p := by
  have h2 : q^(2*p)=(q^p)^2 := by rw [mul_comm,pow_mul]
  have h5 : q^(5*p)=(q^p)^5 := by rw [mul_comm,pow_mul]
  have h6 : q^(6*p)=(q^p)^6 := by rw [mul_comm,pow_mul]
  have h : q^p=q^(p-1)*q := by rw [←pow_succ,show p-1+1=p by omega]
  simp only [tail,mini,wx,chargeK,y,pow_add,h2,h5,h6,h,map_mul,map_pow,pow_one]
  ring

theorem skin_eq (A p : ℕ) (ha : 3≤A) (hp : 0<p) :
    skin A p = expanded A p := by
  rw [expanded,tail_balance A p hp,← splitS_eq A p ha]
  unfold skin mid
  have h := inner_eq A p ha hp
  unfold inner at h
  linear_combination h

def localT (A p : ℕ) : Form :=
  if A=2 then boundary p else skin A p

theorem localT_pos (A p : ℕ) (ha : 2≤A) :
    Positive (L A p) (localT A p) := by
  cases p with
  | zero =>
    rw [localT]
    split_ifs with he
    · subst A
      have e : boundary 0 = C (J 2)*(a0 0*a1 0) := by
        have t : J 2=1 := gauss_diag _
        simp [boundary,t,Dn,Overlap.Wide.side,B,qbinom]
      rw [e]
      exact corner_pos _ ha
    · have e : skin A 0 = C (J A)*(a0 0*a1 0)+bonus A 0 := by
        simp [skin,chargeK,Dn,Overlap.Wide.side,B,qbinom.eq_1]
      rw [e]
      exact positive_add _ (corner_pos _ ha) (bonus_pos _ _ (by omega))
  | succ p =>
    rw [localT]
    split_ifs with he
    · subst A
      exact boundary_positive _ (by omega)
    · rw [skin_eq _ _ (by omega) (by omega)]
      exact expanded_pos _ _ (by omega) (by omega)

end
end ZudilinPositive.Packed.Link

namespace ZudilinPositive.Packed.Link
noncomputable section
open Polynomial OMA.S_mo_85863 Overlap.Wide.Cert

def big (A p : ℕ) : ℤ[X] := q^(2*(A+p))
def raw (A p : ℕ) : ℤ[X] :=
  let t := q^(A+p)
  big A p*B A p-t*(1+q)*(1-t)*Dn A p+
    (1-t)*(q-t)*Dn A (p-1)

def hh (A p : ℕ) : Form :=
  C ((1+q)*q^(A+p)*Dn A p+((1+q)*q^(A+p)-q)*Dn A (p-1)) -
  y (A+2*p+2)*C ((1+q)*Dn A (p-1)) -
  C (q^(A+4*p+5)*Dn A p)*X^2

def h2 (p : ℕ) : Form :=
  C (q^(2+4*p+3)*(q^2-1)*Dn 2 p)*X^2

def debit (A p : ℕ) : Form := C (J A)*(hh A p+if A=2 then h2 p else 0)

def coverHigh (A p : ℕ) : Form := (1-y (A+2*p+1))*(1-y (A+2*p+2))
def rescale (A p : ℕ) : Form := C (q^(A+4*p+4))*X^2
def patch (p : ℕ) : Form := C ((1-q^2)*q^(6*p+11))*X^4

def partialRow (A p : ℕ) : Form :=
  C (B A p)*(a0 p*a1 p-patch p)+C (Dn A p)*mid A p+
  C (Dn A (p-1))*(1-y (p+2))*factor A p

theorem h_move (A p : ℕ) :
    C (big A p)*partialRow A p =
      C (raw A p)+coverHigh A p*hh A p-rescale A p*hh A (p+1) := by
  have h2p : q^(2*p)=(q^p)^2 := by rw [mul_comm,pow_mul]
  have h4p : q^(4*p)=(q^p)^4 := by rw [mul_comm,pow_mul]
  have h6p : q^(6*p)=(q^p)^6 := by rw [mul_comm,pow_mul]
  have hb : Dn A (p+1)=B A p := rfl
  simp only [partialRow,big,a0,a1,mid,patch,factor,wx,raw,coverHigh,hh,rescale,
    y,hb,Nat.add_sub_cancel,show 2*(A+p)=2*A+2*p by omega,
    show 2*(p+1)=2*p+2 by omega,show 4*(p+1)=4*p+4 by omega,
    show q^(2*A)=(q^A)^2 by rw [mul_comm,pow_mul],
    pow_add,h2p,h4p,h6p,map_mul,map_add,map_sub,map_pow,map_one,pow_one]
  ring

theorem h2_move (p : ℕ) :
    coverHigh 2 p*h2 p - rescale 2 p*h2 (p+1) =
      C (big 2 p)*(C (Dn 2 p)*adjust2 p+C (B 2 p)*patch p) := by
  have h2p : q^(2*p)=(q^p)^2 := by rw [mul_comm,pow_mul]
  have h4p : q^(4*p)=(q^p)^4 := by rw [mul_comm,pow_mul]
  have h6p : q^(6*p)=(q^p)^6 := by rw [mul_comm,pow_mul]
  have hb : Dn 2 (p+1)=B 2 p := rfl
  simp only [coverHigh,h2,rescale,big,adjust2,patch,y,hb,
    show 2*(2+p)=2*p+4 by omega,show 4*(p+1)=4*p+4 by omega,
    pow_add,h2p,h4p,h6p,map_mul,map_sub,map_pow,map_one]
  ring

theorem b_link (A p : ℕ) (ha : 0<A) :
    (1-q^A)*B A p = (1-q^(A+p))*B (A-1) p := by
  have h := gauss_remove p (A-1)
  rw [show p+(A-1)=A-1+p by omega,show A-1+p+1=A+p by omega,
      show A-1+1=A by omega,show p+A=A+p by omega] at h
  exact h.symm

def arrive (A p : ℕ) : ℤ[X] :=
  if A=2 then 0 else q^(6*p+11)*N A*B (A-1) p*(if A=3 then 1-q^(A+p) else 1)

def leave (A p : ℕ) : ℤ[X] :=
  q^(5*p+9)*I A*Dn A p*(if A=2 then 1-q^(A+p) else 1)

theorem in_balance (A p : ℕ) (ha : 3≤A) :
    C (arrive A p)*X^4 = C (J A*B A p)*patch p + bonus A p := by
  have e : J A*B A p*(1-q^2) = N A*B (A-1) p*(1-q^(A+p)) := by
    rw [show J A*B A p*(1-q^2)=(1-q^2)*J A*B A p by ring,
      j_link A (by omega),mul_right_comm, b_link _ _ (by omega)]
    ring
  have et := congrArg (C : ℤ[X] →+* Form) e
  simp only [map_mul,map_sub,map_pow,map_one] at et
  rw [arrive,if_neg (show A≠2 by omega),bonus,patch]
  split_ifs with h
  · simp only [map_mul,map_pow,map_sub,map_one]
    linear_combination -(C q ^ (6*p+11) * X^4)*et
  · have ht : q^(6*p+A+8)*q^3*q^p = q^(6*p+11)*q^(A+p) := by
      rw [←pow_add,←pow_add,←pow_add]
      congr 1
      omega
    have he := congrArg (C : ℤ[X] →+* Form) ht
    rw [b_prev _ _ (by omega),wx]
    simp only [map_mul,map_pow,map_sub,map_one] at he ⊢
    linear_combination -(C q ^ (6*p+11) * X^4)*et -
      (C (N A)*C (B (A-1) p)*X^4)*he

theorem debit_zero (A : ℕ) : debit A 0 = 0 := by
  simp [debit,hh,h2,Dn,Overlap.Wide.side]

theorem leave_zero (A : ℕ) : leave A 0 = 0 := by
  simp [leave,Dn,Overlap.Wide.side]

theorem leave_balance (A p : ℕ) (ha : 3≤A) :
    C (leave A p)*X^3*(1-X) = chargeK A p := by
  rw [leave,if_neg (by omega),chargeK]
  simp only [map_mul,map_one]
  ring

theorem move_eq (A p : ℕ) (ha : 2≤A) :
    C (big A p)*localT A p =
      C (J A*raw A p) + coverHigh A p*debit A p-rescale A p*debit A (p+1) +
      C (big A p)*(C (arrive A p)*X^4) -
      C (big A p)*(C (leave A p)*X^3*(1-X)) := by
  have hm := h_move A p
  by_cases h : A=2
  · subst A
    have hj : J 2 = 1 := gauss_diag _
    have e : I 2=1+q := by rw [one_step]; simp [I,qbinom]
    rw [localT,if_pos rfl]
    have ht := h2_move p
    unfold partialRow at hm
    simp only [debit,if_pos,hj,one_mul,map_one,arrive,map_zero,zero_mul,leave,
      boundary,e,extra2,map_mul,map_add,map_sub]
    rw [show 2+p=p+2 by omega]
    linear_combination hm - ht
  · have ha' : 3≤A := by omega
    rw [localT,if_neg h,in_balance _ _ ha',leave_balance _ _ ha']
    simp only [debit,if_neg h,add_zero,skin,map_mul]
    simp only [partialRow] at hm
    linear_combination C (J A)*hm


end
end ZudilinPositive.Packed.Link

namespace ZudilinPositive.Packed.Link
noncomputable section
open Polynomial OMA.S_mo_85863 Overlap.Wide.Cert

def entry (m h : ℕ) (g : Form) := (g * window m h).coeff h

theorem entry_add (m h : ℕ) (f g : Form) :
    entry m h (f+g) = entry m h f + entry m h g := by
  rw [entry,add_mul,coeff_add]; rfl

theorem entry_sub (m h : ℕ) (f g : Form) :
    entry m h (f-g) = entry m h f - entry m h g := by
  rw [entry,sub_mul,coeff_sub]; rfl

theorem entry_zero (m h : ℕ) : entry m h 0 = 0 := by simp [entry]

theorem entry_one (m h : ℕ) : entry m h 1 = qbinom (m+h) h := by
  rw [entry,one_mul,window_coeff _ _ _ le_rfl]
  rfl

theorem entry_const (m h : ℕ) (f : ℤ[X]) :
    entry m h (C f) = f*qbinom (m+h) h := by
  rw [entry,coeff_C_mul,window_coeff _ _ _ le_rfl]
  rfl

theorem entry_C (m h : ℕ) (u : ℤ[X]) (f : Form) :
    entry m h (C u*f) = u*entry m h f := by
  rw [entry,mul_assoc,coeff_C_mul]; rfl

theorem entry_z (m h t : ℕ) (f : Form) :
    entry m h (X^t*f) = if t≤h then entry m (h-t) f else 0 := by
  rw [entry,mul_assoc,coeff_X_pow_mul']
  split_ifs
  · exact stable _ _ _ _ _ (by omega) le_rfl
  · rfl

theorem entry_mono (m h t : ℕ) (u : ℤ[X]) :
    entry m h (C u * X^t) = if t≤h then u*qbinom (m+(h-t)) (h-t) else 0 := by
  rw [entry_C,show (X:Form)^t=X^t*1 by simp,entry_z]
  split_ifs <;> simp [entry_one]

theorem entry_bottom (m h : ℕ) :
    entry (m+1) h (1-X) = q^h*qbinom (m+h) h := by
  have e := packet_coeff (m+1) h [0] h le_rfl
  change _ = Overlap.Wide.cut 0 (Overlap.Wide.R (m+1)) h at e
  rw [Overlap.Wide.low] at e
  simpa [entry,packet,Overlap.Wide.R] using e

theorem high_coeff (m h j : ℕ) (hj : j≤h) :
    ((1-y (m+1))*window (m+1) h).coeff j = (window m h).coeff j := by
  have e := packet_coeff (m+1) h [m+1] j hj
  have hs : packet [m+1] = 1-y (m+1) := by
    simp only [packet,List.foldr_cons,List.foldr_nil,y,mul_one,mul_comm X]
  change _ = Overlap.Wide.cut (m+1) (Overlap.Wide.R (m+1)) j at e
  rw [hs,Overlap.Wide.high] at e
  rw [window_coeff m h _ hj]
  exact e

theorem entry_top (m h : ℕ) (f : Form) :
    entry (m+1) h ((1-y (m+1))*f) = entry m h f := by
  rw [entry,entry,mul_comm (1-y (m+1)),mul_assoc,coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro uv huv
  have hu := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
  exact congrArg (fun w : ℤ[X] => f.coeff uv.1*w) (high_coeff m h uv.2 (by omega))

theorem entry_high (A p h : ℕ) (f : Form) :
    entry (L A p) h (coverHigh A p * f) =
    entry (A+2*p) h f := by
  rw [coverHigh,L,mul_comm (1-y _),mul_assoc,entry_top,entry_top]

theorem entry_leave (m h : ℕ) (u : ℤ[X]) :
    entry (m+1) h (C u * X^3 * (1-X)) =
      if 3≤h then u*(q^(h-3)*qbinom (m+(h-3)) (h-3)) else 0 := by
  rw [mul_assoc,entry_C,entry_z]
  split_ifs <;> simp [entry_bottom]

end
end ZudilinPositive.Packed.Link

namespace ZudilinPositive.Packed.Link
noncomputable section
open Polynomial OMA.S_mo_85863 Overlap.Wide.Cert Finset

def E (n d p : ℕ) := d*(n+6)+p*(2*p+(d+2)+4)+2*(n-d-p)
def valueAt (n d p : ℕ) (f : Form) : ℤ[X] :=
  if d+2*p≤n then q^(E n d p)*entry (L (d+2) p) (n-d-2*p) f else 0

def sendH (n d p : ℕ) := valueAt n d p (coverHigh (d+2) p*debit (d+2) p)
def recvH (n d p : ℕ) := valueAt n d p (rescale (d+2) p*debit (d+2) (p+1))
def sendK (n d p : ℕ) := valueAt n d p
  (C (big (d+2) p)*(C (leave (d+2) p)*X^3*(1-X)))
def recvK (n d p : ℕ) := valueAt n d p
  (C (big (d+2) p)*(C (arrive (d+2) p)*X^4))
def orig (n d p : ℕ) := valueAt n d p (C (J (d+2)*raw (d+2) p))
def modified (n d p : ℕ) := valueAt n d p (C (big (d+2) p)*localT (d+2) p)

theorem unchanged (n d p : ℕ) :
    modified n d p = orig n d p + sendH n d p - recvH n d p +
      recvK n d p - sendK n d p := by
  unfold modified orig sendH recvH recvK sendK
  rw [move_eq _ _ (by omega)]
  simp only [valueAt, entry_add, entry_sub]
  split_ifs <;> ring

theorem preservedH (n d p : ℕ) :
    sendH n d (p+1) = recvH n d p := by
  unfold sendH recvH valueAt
  rw [entry_high,rescale,mul_assoc (C _),entry_C,entry_z]
  by_cases h : d+2*(p+1)≤n
  · have e : E n d (p+1) = E n d p + (d+2+4*p+4) := by
      unfold E
      rw [show n-d-p=n-d-(p+1)+1 by omega]
      ring
    rw [if_pos h,if_pos (show d+2*p≤n by omega),if_pos (by omega),e,
      show n-d-2*(p+1)=n-d-2*p-2 by omega,
      show d+2+2*(p+1)=L (d+2) p by unfold L; omega,pow_add,mul_assoc]
  · rw [if_neg h]
    split_ifs <;> first | omega | simp

theorem preservedK (n d p : ℕ) :
    sendK n d (p+1) = recvK n (d+1) p := by
  unfold sendK recvK valueAt
  rw [entry_C,entry_C, show L (d+2) (p+1)=L (d+1+2) p + 1 by unfold L; omega,
    entry_leave,entry_mono]
  by_cases h : d+2*(p+1)+3≤n
  · have e : E n d (p+1)+(5*(p+1)+9)+(n-d-2*(p+1)-3) = E n (d+1) p + (6*p+11) := by
      unfold E
      rw [show n-d-(p+1)=n-(d+1)-p by omega]
      have hh : (n-d-2*(p+1)-3)+d+2*(p+1)+3=n := by omega
      nlinarith
    rw [if_pos (show d+2*(p+1)≤n by omega), if_pos (show d+1+2*p≤n by omega),
      if_pos (show 3≤n-d-2*(p+1) by omega),if_pos (show 4≤n-(d+1)-2*p by omega),
      show n-(d+1)-2*p-4=n-d-2*(p+1)-3 by omega]
    have ht : q^(E n d (p+1))*q^(5*(p+1)+9)*q^(n-d-2*(p+1)-3) =
        q^(E n (d+1) p)*q^(6*p+11) := by
      rw [← pow_add,← pow_add,e,pow_add]
    have hq : d+2+(p+1)=d+1+2+p := by omega
    rw [leave,arrive,if_neg (show d+1+2≠2 by omega),N,big,big,hq,
      show Dn (d+2) (p+1)=B (d+2) p from rfl,
      show d+1+2-1=d+2 by omega]
    simp only [show d+2=2 ↔ d+1+2=3 by omega]
    linear_combination (q^(2*(d+1+2+p))*I (d+2)*B (d+2) p*
      (if d+1+2=3 then 1-q^(d+1+2+p) else 1)*
      qbinom (L (d+1+2) p+(n-d-2*(p+1)-3)) (n-d-2*(p+1)-3))*ht
  · split_ifs <;> first | omega | simp

end
end ZudilinPositive.Packed.Link



namespace ZudilinPositive.Packed.Link
noncomputable section
open Polynomial OMA.S_mo_85863 Overlap.Wide.Cert Finset

theorem shift_range (n : ℕ) (f : ℕ → ℤ[X]) (h : f 0 = 0) (t : f (n+1)=0) :
    ∑ i ∈ range (n+1), f i = ∑ i ∈ range (n+1), f (i+1) := by
  have e := sum_range_succ' f (n+1)
  rw [sum_range_succ _ (n+1),h,t,add_zero,add_zero] at e
  exact e

theorem sumH (n d : ℕ) :
    ∑ p ∈ range (n+1), sendH n d p = ∑ p ∈ range (n+1), recvH n d p := by
  simp_rw [← preservedH]
  apply shift_range
  · simp [sendH,valueAt,debit_zero,entry_zero]
  · simp [sendH,valueAt,show ¬ d+2*(n+1)≤n by omega]

theorem sumK (n : ℕ) :
    ∑ d ∈ range (n+1), ∑ p ∈ range (n+1), sendK n d p =
    ∑ d ∈ range (n+1), ∑ p ∈ range (n+1), recvK n d p := by
  have w : ∀ d, ∑ p ∈ range (n+1), sendK n d p =
      ∑ p ∈ range (n+1), recvK n (d+1) p := by
    intro d
    simp_rw [← preservedK]
    apply shift_range
    · simp [sendK,valueAt,leave_zero,entry_zero]
    · simp [sendK,valueAt,show ¬ d+2*(n+1)≤n by omega]
  simp_rw [w]
  symm
  apply shift_range n (fun d => ∑ p ∈ range (n+1), recvK n d p)
  · apply sum_eq_zero
    intro p hp
    simp [recvK,valueAt,arrive,entry_zero]
  · apply sum_eq_zero
    intro p hp
    simp [recvK,valueAt,show ¬ n+1+2*p≤n by omega]

theorem conserved (n : ℕ) :
    ∑ d ∈ range (n+1), ∑ p ∈ range (n+1), modified n d p =
    ∑ d ∈ range (n+1), ∑ p ∈ range (n+1), orig n d p := by
  simp only [unchanged,sum_sub_distrib,sum_add_distrib,sumH,sumK]
  ring

theorem good_sum (n : ℕ) (f : ℕ → ℤ[X]) (hf : ∀ a, Good (f a)) :
    Good (∑ a ∈ range (n+1), f a) := by
  intro i
  rw [finsetSum_coeff]
  exact sum_nonneg (fun a _ => hf a i)

theorem grid_positive (n : ℕ) :
    Good (∑ d ∈ range (n+1), ∑ p ∈ range (n+1), orig n d p) := by
  rw [← conserved]
  apply good_sum
  intro d
  apply good_sum
  intro p
  rw [modified,valueAt]
  split_ifs
  · apply good_mul (good_q _)
    rw [entry_C]
    exact good_mul (good_q _) (localT_pos _ _ (by omega) _)
  · exact good_zero

end
end ZudilinPositive.Packed.Link

namespace ZudilinPositive.Packed.Link
noncomputable section
open Polynomial OMA.S_mo_85863 Overlap.Wide.Cert Finset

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

theorem positive (h : Paired n a b) (hg : Good b) : Good a := by
  intro i
  have hh := hg (revAt n i)
  rw [←h.2,coeff_reflect,revAt_invol] at hh
  exact hh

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

namespace ZudilinPositive.Packed.Link
noncomputable section
open Polynomial OMA.S_mo_85863 Overlap.Wide.Cert Finset

def QQ (p d : ℕ) : ℤ[X] :=
  ∑ a ∈ range (min p 2+1), q^(a*(a+d))*qbinom p a*qbinom 2 a*qPoch a

theorem QQ_eq (p d : ℕ) :
    QQ p d =
      1+q^(d+1)*(1+q)*(1-q^p)+q^(2*(d+2))*(1-q^p)*(1-q^(p-1)) := by
  have h0 : qPoch 0=1 := by simp [qPoch]
  have h1 : qPoch 1=1-q := by simp [qPoch,q]
  have h2 : qPoch 2=den := by
    simp [qPoch,den,q,show Icc (1:ℕ) 2={1,2} by decide]
  have hr : qbinom 2 1=1+q := by simp [qbinom,q]
  have hs : den * qbinom p 2=(1-q^(p-1))*(1-q^p) := by
    by_cases hp : 1≤p
    · exact two_scale p hp
    · obtain rfl : p=0 := by omega
      simp [qbinom]
  unfold QQ
  rw [Overlap.trim _ (show min p 2≤2 by omega) (by
    intro i hi _
    simp [gauss_vanish (show p < i by omega)])]
  simp only [sum_range_succ,sum_range_zero,qbinom.eq_1,gauss_diag,hr,h2,h1,h0,
    zero_mul,one_mul,mul_one,pow_zero,zero_add,show 1+d=d+1 by omega,
    show 2+d=d+2 by omega]
  have he : (1-q)*qbinom p 1=1-q^p := one_scale p
  linear_combination q^(d+1)*(1+q)*he + q^(2*(d+2))*hs

def U1 (A p : ℕ) : ℤ[X] := q^(A-1)*(1+q)*(1-q^(A+p))*Dn A p
def U2 (A p : ℕ) : ℤ[X] := q^(2*A)*(1-q^(A+p))*(1-q^(A+p-1))*Dn A (p-1)
def V1 (A p : ℕ) : ℤ[X] := q^(A+p)*(1+q)*(q^(A+p)-1)*Dn A p
def V2 (A p : ℕ) : ℤ[X] := (1-q^(A+p))*(q-q^(A+p))*Dn A (p-1)

theorem QQ_link (p A : ℕ) :
    (1-q^(p-1))*Dn A p=(1-q^(A+p-1))*Dn A (p-1) := by
  cases p with
  | zero => simp [Dn,Overlap.Wide.side]
  | succ p =>
    rw [Nat.add_sub_cancel,show A+(p+1)-1=A+p by omega]
    exact Overlap.Wide.link A p

theorem QQ_cell (p d : ℕ) :
    B (d+2) p*QQ p d=B (d+2) p+U1 (d+2) p+U2 (d+2) p := by
  rw [QQ_eq,U1,U2,show d+2-1=d+1 by omega]
  have h : (1-q^p)*B (d+2) p=(1-q^(d+2+p))*Dn (d+2) p := Overlap.Wide.link _ _
  linear_combination (q^(d+1)*(1+q)+q^(2*(d+2))*(1-q^(p-1)))*h +
    q^(2*(d+2))*(1-q^(d+2+p))*QQ_link p (d+2)

theorem pairedU1 (A p : ℕ) (ha : 2≤A) :
    Paired (2*(A+p)+A*p) (U1 A p) (V1 A p) := by
  cases p with
  | zero => simpa [U1,V1,Dn,Overlap.Wide.side] using Paired.zero (2*A)
  | succ p =>
    have plus : Paired 1 (1+q) (1+q) := by
      have h := (Paired.unit 1).add (Paired.mono 1)
      rwa [pow_one,add_comm q] at h
    have h := ((((Paired.mono (A-1)).mul plus).mul (Paired.delta (A+(p+1)))).mul
      (Paired.rectangle A p)).pad (A+(p+1))
    have e : A+(p+1)+(A-1+1+(A+(p+1))+A*p)=2*(A+(p+1))+A*(p+1) := by
      rw [show A-1+1=A by omega]
      ring
    rw [e,one_mul] at h
    unfold V1 U1
    simpa only [mul_assoc,Dn,Overlap.Wide.side,B] using h

theorem pairedU2 (A p : ℕ) :
    Paired (2*(A+p)+A*p) (U2 A p) (V2 A p) := by
  match p with
  | 0 => simpa [U2,V2,Dn,Overlap.Wide.side] using Paired.zero (2*A)
  | 1 => simpa [U2,V2,Dn,Overlap.Wide.side] using Paired.zero (2*(A+1)+A)
  | p+2 =>
    have h := ((((Paired.mono (2*A)).mul (Paired.delta (A+(p+2)))).mul
      (Paired.delta (A+(p+2)-1))).mul (Paired.rectangle A p)).pad 1
    have e : 1+(2*A+(A+(p+2))+(A+(p+2)-1)+A*p)=2*(A+(p+2))+A*(p+2) := by
      rw [show A+(p+2)-1=A+p+1 by omega]
      ring
    rw [e,pow_one,one_mul] at h
    have hq : q*q^(A+(p+2)-1)=q^(A+(p+2)) := by
      rw [←pow_succ',show A+(p+2)-1+1=A+(p+2) by omega]
    have he : q*((q^(A+(p+2))-1)*(q^(A+(p+2)-1)-1)*B A p) = V2 A (p+2) := by
      change _ = (1-q^(A+(p+2)))*(q-q^(A+(p+2)))*B A p
      linear_combination (q^(A+(p+2))-1)*B A p*hq
    rw [he] at h
    exact h

theorem paired_Q (p d : ℕ) :
    Paired (2*(d+2+p)+(d+2)*p) (B (d+2) p*QQ p d) (raw (d+2) p) := by
  rw [QQ_cell]
  have e : raw (d+2) p = q^(2*(d+2+p))*B (d+2) p+V1 (d+2) p+V2 (d+2) p := by
    unfold raw big V1 V2
    ring
  rw [e]
  exact (((Paired.rectangle _ _).pad _).add (pairedU1 _ _ (by omega))).add
    (pairedU2 _ _)

end
end ZudilinPositive.Packed.Link

namespace ZudilinPositive.Packed.Link
noncomputable section
open Polynomial OMA.S_mo_85863 Overlap.Wide.Cert Finset

def start (n d p : ℕ) := q^(2*2*(n-d))*qbinom (2+d) 2 *
  (q^((n-d-p)^2+p^2) * qbinom (2+d+p) p * qbinom (n-d+2*2+d) (n-d-2*p)*QQ p d)

theorem degree_sum (n d p : ℕ) (h : d+2*p≤n) :
    E n d p + (2*2*(n-d)+(d*2)+((n-d-p)^2+p^2)+
      (2*(d+2+p)+(d+2)*p)+L (d+2) p*(n-d-2*p)) = n*(n+10)+4 := by
  unfold E L
  generalize ht : n-d-2*p=t
  rw [show n-d-p=p+t by omega,show n-d=2*p+t by omega,show n=d+2*p+t by omega]
  ring

theorem paired_cell (n d p : ℕ) (h : d+2*p≤n) :
    Paired (n*(n+10)+4) (start n d p) (orig n d p) := by
  have hu := (((((Paired.mono (2*2*(n-d))).mul (Paired.rectangle d 2)).mul
    (Paired.mono ((n-d-p)^2+p^2))).mul (paired_Q p d)).mul
    (Paired.rectangle (L (d+2) p) (n-d-2*p))).pad (E n d p)
  rw [degree_sum _ _ _ h,one_mul,mul_one] at hu
  rw [orig,valueAt,if_pos h,entry_const]
  have es : start n d p =
      q^(2*2*(n-d))*B d 2*q^((n-d-p)^2+p^2)*
      (B (d+2) p * QQ p d) * B (L (d+2) p) (n-d-2*p) := by
    unfold start B
    rw [show 2+d=d+2 by omega, show L (d+2) p+(n-d-2*p)=n-d+2*2+d by unfold L; omega]
    ring
  rw [es]
  exact hu

theorem paired_all (n : ℕ) :
    Paired (n*(n+10)+4)
      (∑ d ∈ range (n+1), ∑ p ∈ range ((n-d)/2+1), start n d p)
      (∑ d ∈ range (n+1), ∑ p ∈ range (n+1), orig n d p) := by
  apply Paired.accum
  intro d hd
  have hd' := mem_range.mp hd
  rw [←Overlap.trim (orig n d) (show (n-d)/2≤n by omega) (by
      intro p hp _
      rw [orig,valueAt,if_neg (by omega)])]
  apply Paired.accum
  intro p hp
  have hp' := mem_range.mp hp
  exact paired_cell n d p (by omega)

theorem two (n i : ℕ) :
    0 ≤ (∑ d ∈ range (n+1), X^(2*2*(n-d)) * qbinom (2+d) 2 *
      ∑ p ∈ range ((n-d)/2+1), X^((n-d-p)^2+p^2) * qbinom (2+d+p) p *
        qbinom (n-d+2*2+d) (n-d-2*p) *
        ∑ a ∈ range (min p 2+1), X^(a*(a+d)) * qbinom p a * qbinom 2 a * qPoch a).coeff i := by
  have h := (paired_all n).positive (grid_positive n) i
  simp_rw [start,← mul_sum] at h
  exact h

end
end ZudilinPositive.Packed.Link

theorem OMA.solution : OMA.R_mo_85863_R3_H2_R2_H2_R1_H2_R1.H1 :=
  ZudilinPositive.Packed.Link.two
