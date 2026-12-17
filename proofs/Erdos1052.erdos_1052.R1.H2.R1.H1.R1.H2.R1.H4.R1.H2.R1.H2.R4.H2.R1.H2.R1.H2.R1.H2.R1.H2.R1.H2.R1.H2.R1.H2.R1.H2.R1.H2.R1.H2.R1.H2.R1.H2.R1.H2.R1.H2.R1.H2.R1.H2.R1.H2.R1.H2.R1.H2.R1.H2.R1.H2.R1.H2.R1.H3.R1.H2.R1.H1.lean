import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- Credit: @JinhyeokYun
/-
We isolate the physical forest of the seed 11^b+1. We reuse the signed
digit gap, additive visit recursion and uniform mixed-tree window from
our earlier steps. An expensive row now saves a factor two in the digit
support bound up to an arbitrarily small exponential cost. The same
rows end runs in the opposite estimate. Pairing a fast run, including a
one-row run, with its successor gives a weighted bound at rate 458/125.
The two counts cancel on multiplication, yielding the stated base.
-/

namespace ComparableFrontier
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul prod_primeFactors_pow_self two_dvd_of_isUnitaryPerfect two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def ordinary (p : ℕ) := p.Prime ∧ p ≠ 2 ∧ p ≠ 11

def bulk (n : ℕ) := (n.primeFactors.erase 2).erase 11

theorem supply {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) :
    let a := padicValNat 2 n
    let b := n.factorization 11
    (2^a+1)*(11^b+1)*(∏ p∈bulk n,(p+1)) = 2*n ∧
    2^(a+1)*11^b*(∏ p∈bulk n,p) = 2*n := by
  obtain ⟨d11,simple⟩ := simple_of_unique_repeated hn.2.ne' hu
  have d2 := two_dvd_of_isUnitaryPerfect hn
  have m2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d2,hn.2.ne'⟩
  have m11 := mem_erase.mpr ⟨(by decide : (11:ℕ)≠2),
    Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,d11,hn.2.ne'⟩⟩
  have u := prod_eq_two_mul hn
  have v := prod_primeFactors_pow_self hn.2.ne'
  rw [← mul_prod_erase _ _ m2,← mul_prod_erase _ _ m11,
      Nat.factorization_def n Nat.prime_two] at u v
  have one (q) (hq:q∈bulk n) : n.factorization q = 1 := by
    obtain ⟨ne,h⟩ := mem_erase.mp hq
    exact simple q (mem_of_mem_erase h) (ne_of_mem_erase h) ne
  have oneU : (∏ q∈bulk n,(1+q^n.factorization q)) = ∏ q∈bulk n,(q+1) :=
    prod_congr rfl (fun q h => by rw [one q h,pow_one,add_comm])
  have oneV : (∏ q∈bulk n,q^n.factorization q) = ∏ q∈bulk n,q :=
    prod_congr rfl (fun q h => by rw [one q h,pow_one])
  unfold bulk at oneU oneV
  rw [oneU] at u
  rw [oneV] at v
  dsimp only
  unfold bulk
  constructor
  · rw [←u];ring
  · rw [pow_succ]
    exact (by nlinarith only [v])

end ComparableFrontier

/- Uniform estimates on ordinary trees. -/

/- Separate fixed dyadic costs from a growing exponent. -/
namespace Growth11
open Filter
noncomputable section

abbrev U : Filter ℕ := (hyperfilter ℕ).toFilter

lemma large (c : ℕ) : ∀ᶠ n in U, c ≤ n :=
  (eventually_ge_atTop c).filter_mono Nat.hyperfilter_le_atTop

lemma alternative {P : ℕ → Prop} (h : ¬ ∀ᶠ n in U, P n) : ∀ᶠ n in U, ¬ P n :=
  Ultrafilter.eventually_not.mpr h

lemma choice2 {P Q : ℕ → Prop} (h : ∀ᶠ n in U, P n ∨ Q n) :
    (∀ᶠ n in U, P n) ∨ ∀ᶠ n in U, Q n := by
  by_cases k : ∀ᶠ n in U, P n
  · exact Or.inl k
  · right
    filter_upwards [h,alternative k] with n a b using a.resolve_left b

structure Scale where
  size : ℕ → ℕ
  grow : ∀ᶠ n in U, n ≤ size n

variable {S : Scale} {a b c : ℕ → ℕ}

def Tiny (S : Scale) (a : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∀ᶠ n in U, (a n)^k ≤ 11^(S.size n)

theorem Tiny.mono (h : Tiny S a) (l : ∀ᶠ n in U, b n ≤ a n) : Tiny S b := by
  intro k
  filter_upwards [h k,l] with n hp le using (Nat.pow_le_pow_left le k).trans hp

theorem Tiny.mul (ha : Tiny S a) (hb : Tiny S b) :
    Tiny S (fun n => a n * b n) := by
  intro k
  filter_upwards [ha (k+k),hb (k+k)] with n aa bb
  rw [pow_add] at aa bb
  rw [mul_pow]
  rcases le_total ((a n)^k) ((b n)^k) with h|h
  · exact (Nat.mul_le_mul_right _ h).trans bb
  · exact (Nat.mul_le_mul_left _ h).trans aa

theorem tiny_const (S : Scale) (d : ℕ) : Tiny S (fun _ => d) := by
  intro k
  filter_upwards [S.grow,large (d^k)] with n sn h
  exact (h.trans sn).trans ((Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_left (by decide) _))

theorem dominates (h : ¬ Tiny S a) (l : Tiny S b) :
    ∀ᶠ n in U, b n ≤ a n := by
  by_contra bad
  exact h (l.mono ((alternative bad).mono (fun _ hi => le_of_not_ge hi)))

def Dust (S : Scale) (x : ℕ → ℚ) : Prop :=
  ∀ d : ℕ → ℕ, Tiny S d → ∀ᶠ n in U, (d n : ℚ) * x n ≤ 1

variable {x y z : ℕ → ℚ}

theorem dust_zero (S : Scale) : Dust S (fun _ => 0) := by
  intro d _
  exact Eventually.of_forall (fun _ => by simp)

theorem Dust.mono (h : Dust S x) (l : ∀ᶠ n in U, y n ≤ x n) : Dust S y := by
  intro d hd
  filter_upwards [h d hd,l] with n hp le using
    (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (d n))).trans hp

theorem Dust.scale (h : Dust S x) (ha : Tiny S a) :
    Dust S (fun n => (a n : ℚ) * x n) := by
  intro d hd
  filter_upwards [h _ (hd.mul ha)] with n hi
  simpa only [Nat.cast_mul,mul_assoc] using hi

theorem Dust.add (h : Dust S x) (k : Dust S y) :
    Dust S (fun n => x n + y n) := by
  intro d hd
  have t := (tiny_const S 2).mul hd
  filter_upwards [h _ t,k _ t] with n m p
  rw [Nat.cast_mul,Nat.cast_ofNat] at m p
  linarith

theorem Dust.small (h : Dust S x) : ∀ᶠ n in U, x n < 1 := by
  filter_upwards [h _ (tiny_const S 2)] with n hi
  norm_num at hi
  linarith

end
end Growth11


/- Positive sums, and the distance below an integer. -/
namespace Growth11
open Filter
noncomputable section

inductive Sparse (S : Scale) : (ℕ → ℚ) → Prop
| atom (d k : ℕ → ℕ) (small : Tiny S d) (pos : ∀ᶠ n in U, 0 < d n) :
    Sparse S (fun n => 1 / ((d n : ℚ)*11^(k n)))
| add {x y} (a : Sparse S x) (b : Sparse S y) : Sparse S (fun n => x n + y n)

variable {S : Scale} {x y z : ℕ → ℚ}

theorem Sparse.one (S : Scale) : Sparse S (fun _ => 1) := by
  simpa using Sparse.atom (fun _ => 1) (fun _ => 0) (tiny_const S 1)
    (Eventually.of_forall (fun _ => Nat.zero_lt_one))

theorem Sparse.mul (h : Sparse S x) (k : Sparse S y) :
    Sparse S (fun n => x n * y n) := by
  induction h with
  | add a b u v =>
    simp_rw [add_mul]
    exact u.add v
  | atom d j hd pd =>
    induction k with
    | add a b u v =>
      simp_rw [mul_add]
      exact u.add v
    | atom e i he pe =>
      convert Sparse.atom _ (fun n => j n+i n) (hd.mul he)
        (pd.and pe |>.mono (fun _ h => Nat.mul_pos h.1 h.2)) using 1
      funext n
      rw [div_mul_div_comm,Nat.cast_mul,pow_add,one_mul]
      congr 1
      ring

def Close (S : Scale) (x : ℕ → ℚ) : Prop :=
  ∃ d z : ℕ → ℕ, Tiny S d ∧ (∀ᶠ n in U, 0 < d n ∧ (z n : ℚ) ≤ d n*x n) ∧
    Dust S (fun n => (d n : ℚ)*x n - z n)

theorem Close.add (h : Close S x) (k : Close S y) :
    Close S (fun n => x n + y n) := by
  obtain ⟨d,z,hd,pd,sd⟩ := h
  obtain ⟨e,w,he,pe,se⟩ := k
  refine ⟨_,fun n => e n*z n+d n*w n,hd.mul he,?_,?_⟩
  · filter_upwards [pd,pe] with n a b
    refine ⟨Nat.mul_pos a.1 b.1,?_⟩
    push_cast
    linarith [mul_le_mul_of_nonneg_left a.2 (Nat.cast_nonneg (α:=ℚ) (e n)),
      mul_le_mul_of_nonneg_left b.2 (Nat.cast_nonneg (α:=ℚ) (d n))]
  · apply ((sd.scale he).add (se.scale hd)).mono
    exact Eventually.of_forall (fun n => by push_cast; exact le_of_eq (by ring))

theorem Sparse.close (s : Sparse S x) (u : ℕ → ℕ) :
    Close S (fun n => (11 : ℚ)^(u n)*x n) := by
  induction s with
  | add a b h k =>
    simp_rw [mul_add]
    exact h.add k
  | atom d k hd pd =>
    have balance (n : ℕ) (hp : 0 < d n) :
        ((d n * 11^(k n-u n) : ℕ) : ℚ) *
          ((11 : ℚ)^(u n) * (1 / ((d n : ℚ)*11^(k n)))) = 11^(u n-k n) := by
      have eq : (11 : ℚ)^(k n-u n) * 11^(u n) = 11^(u n-k n) * 11^(k n) := by
        rw [←pow_add,←pow_add,show k n-u n+u n=u n-k n+k n by omega]
      push_cast
      field_simp
      simpa [mul_comm] using eq
    by_cases g : Tiny S (fun n => 11^(k n-u n))
    · refine ⟨_,fun n => 11^(u n-k n),hd.mul g,?_,?_⟩
      · filter_upwards [pd] with n hp
        exact ⟨Nat.mul_pos hp (by positivity),by rw [balance n hp];push_cast;exact le_rfl⟩
      · apply (dust_zero S).mono
        filter_upwards [pd] with n hp
        rw [balance n hp]
        simp
    · refine ⟨fun _ => 1,fun _ => 0,tiny_const S 1,?_,?_⟩
      · exact Eventually.of_forall (fun n => by norm_num)
      · intro r hr
        filter_upwards [dominates g hr,dominates g (tiny_const S 2),pd] with n l big hp
        have ku : u n < k n := by
          by_contra! le
          rw [Nat.sub_eq_zero_of_le le,pow_zero] at big
          contradiction
        have rle : (r n : ℚ) ≤ ((d n * 11^(k n-u n) : ℕ) : ℚ) := by
          exact_mod_cast (l.trans (Nat.le_mul_of_pos_left _ hp))
        simp only [Nat.cast_zero,Nat.cast_one,one_mul,sub_zero]
        refine (mul_le_mul_of_nonneg_right rle (by positivity :
          0 ≤ (11 : ℚ)^(u n) * (1/((d n : ℚ)*11^(k n))))).trans ?_
        rw [balance n hp,Nat.sub_eq_zero_of_le ku.le,pow_zero]

theorem Close.gap (h : Close S x) {z c : ℕ → ℕ} (hc : Tiny S c)
    (gt : ∀ᶠ n in U, (c n : ℚ)*x n < z n)
    (small : Dust S (fun n => (z n : ℚ) - c n*x n)) : False := by
  obtain ⟨d,t,hd,ap,err⟩ := h
  have lt := ((small.scale hd).add (err.scale hc)).small
  obtain ⟨n,⟨p,h⟩,g,l⟩ := (ap.and (gt.and lt)).exists
  have gap : c n*t n < d n*z n := by
    have pc : (0:ℚ) ≤ c n := Nat.cast_nonneg _
    have pd : (0:ℚ) < d n := by exact_mod_cast p
    have l' : (c n : ℚ)*t n < d n*z n := by
      linarith [mul_le_mul_of_nonneg_left h pc,mul_lt_mul_of_pos_left g pd]
    exact_mod_cast l'
  have gap' : (c n : ℚ)*t n+1 ≤ d n*z n := by exact_mod_cast gap
  linarith
end
end Growth11


/- Closure of approximation from below under the operations in an ordinary tree. -/
namespace Growth11
open Filter
noncomputable section

structure Fit (S : Scale) (x : ℕ → ℚ) : Prop where
  bound : ∃ C : ℕ, ∀ᶠ n in U, x n ≤ C
  approx : ∃ y, Sparse S y ∧ (∀ᶠ n in U, 0 ≤ y n ∧ y n ≤ x n) ∧
    Dust S (fun n => 11^(S.size n)*(x n - y n))

variable {S : Scale} {x y : ℕ → ℚ}

lemma Fit.congr (h : Fit S x) (g : ∀ᶠ n in U, x n = y n) : Fit S y := by
  obtain ⟨⟨c,hc⟩,z,sp,le,err⟩ := h
  refine ⟨⟨c,?_⟩,z,sp,?_,err.mono ?_⟩
  · filter_upwards [hc,g] with n a e using e ▸ a
  · filter_upwards [le,g] with n a e using e ▸ a
  · filter_upwards [g] with n e
    rw [e]

lemma Fit.atom (d k : ℕ → ℕ) (small : Tiny S d) (pos : ∀ᶠ n in U, 0 < d n) :
    Fit S (fun n => 1 / ((d n : ℚ)*11^(k n))) := by
  refine ⟨⟨1,?_⟩,_,Sparse.atom d k small pos,?_,?_⟩
  · filter_upwards [pos] with n hp
    rw [Nat.cast_one]
    exact one_div_le_one_div_of_le zero_lt_one (by
      exact_mod_cast (show 1 ≤ d n*11^(k n) from Nat.mul_pos hp (by positivity))) |>.trans
      (by norm_num)
  · exact Eventually.of_forall (fun n => ⟨by positivity,le_rfl⟩)
  · simpa using dust_zero S

lemma Fit.one (S : Scale) : Fit S (fun _ => 1) := by
  simpa using Fit.atom (fun _ => 1) (fun _ => 0) (tiny_const S 1)
    (Eventually.of_forall (fun _ => Nat.zero_lt_one))

lemma Fit.add (h : Fit S x) (g : Fit S y) :
    Fit S (fun n => x n+y n) := by
  obtain ⟨⟨c,hc⟩,v,sv,lv,ev⟩ := h
  obtain ⟨⟨d,hd⟩,w,sw,lw,ew⟩ := g
  refine ⟨⟨c+d,?_⟩,_,sv.add sw,?_,(ev.add ew).mono ?_⟩
  · filter_upwards [hc,hd] with n a b
    rw [Nat.cast_add]
    exact add_le_add a b
  · filter_upwards [lv,lw] with n a b using ⟨add_nonneg a.1 b.1,add_le_add a.2 b.2⟩
  · exact Eventually.of_forall (fun _ => le_of_eq (by ring))

lemma Fit.mul (h : Fit S x) (g : Fit S y) :
    Fit S (fun n => x n*y n) := by
  obtain ⟨⟨c,hc⟩,v,sv,lv,ev⟩ := h
  obtain ⟨⟨d,hd⟩,w,sw,lw,ew⟩ := g
  refine ⟨⟨c*d,?_⟩,_,sv.mul sw,?_,((ev.scale (tiny_const S d)).add
    (ew.scale (tiny_const S c))).mono ?_⟩
  · filter_upwards [hc,hd,lw] with n a b t
    rw [Nat.cast_mul]
    exact mul_le_mul a b (t.1.trans t.2) (Nat.cast_nonneg _)
  · filter_upwards [lv,lw] with n a b
    exact ⟨mul_nonneg a.1 b.1,mul_le_mul a.2 b.2 b.1 (a.1.trans a.2)⟩
  · filter_upwards [hc,hd,lv,lw] with n a b s t
    have l : x n*y n-v n*w n ≤ (d:ℚ)*(x n-v n)+c*(y n-w n) := by
      linarith [mul_le_mul_of_nonneg_right b (sub_nonneg.mpr s.2),
        mul_le_mul_of_nonneg_right (s.2.trans a) (sub_nonneg.mpr t.2)]
    linarith [mul_le_mul_of_nonneg_left l (by positivity : (0:ℚ) ≤ 11^(S.size n))]

lemma Fit.extend (h : Fit S x) (le : ∀ᶠ n in U, x n ≤ y n)
    (hy : ∃ C : ℕ, ∀ᶠ n in U, y n ≤ C)
    (he : Dust S (fun n => 11^(S.size n)*(y n-x n))) : Fit S y := by
  obtain ⟨_,v,sv,lv,ev⟩ := h
  refine ⟨hy,v,sv,?_,(he.add ev).mono ?_⟩
  · filter_upwards [le,lv] with n a b using ⟨b.1,b.2.trans a⟩
  · exact Eventually.of_forall (fun _ => le_of_eq (by ring))

end
end Growth11


/- Passing from p+1 to p at a genuine, positive reciprocal. -/
namespace Growth11
open Filter
noncomputable section

def geom : ℕ → ℚ → ℚ
  | 0,q => q
  | k+1,q => q*(1+geom k q)

theorem geom_fit {S : Scale} {q : ℕ → ℚ} (h : Fit S q) (k : ℕ) :
    Fit S (fun n => geom k (q n)) := by
  induction k with
  | zero => exact h
  | succ k ih => exact h.mul ((Fit.one S).add ih)

theorem geom_gap (p : ℚ) (hp : 0 < p) (k : ℕ) :
    1/p - geom k (1/(p+1)) = 1/((p+1)^(k+1)*p) := by
  induction k with
  | zero =>
    simp only [geom,zero_add,pow_one]
    field_simp
    ring
  | succ k ih =>
    rw [geom, show geom k (1/(p+1)) = 1/p - 1/((p+1)^(k+1)*p) by linarith,
      pow_succ (p+1) (k+1)]
    field_simp
    ring

theorem shift {S : Scale} {p : ℕ → ℕ} (hp : ∀ᶠ n in U, 0 < p n)
    (h : Fit S (fun n => 1/((p n:ℚ)+1))) :
    Fit S (fun n => 1/(p n:ℚ)) := by
  by_cases small : Tiny S p
  · simpa using Fit.atom p (fun _ => 0) small hp
  obtain ⟨k,hk⟩ := not_forall.mp small
  apply (geom_fit h k).extend
  · filter_upwards [hp] with n pos
    have p' : (0:ℚ) < p n := by exact_mod_cast pos
    exact sub_nonneg.mp ((geom_gap _ p' k).symm ▸ (by positivity :
       (0:ℚ) ≤ 1/(((p n:ℚ)+1)^(k+1)*p n)))
  · refine ⟨1,?_⟩
    filter_upwards [hp] with n pos
    rw [Nat.cast_one]
    exact div_le_self zero_le_one (by exact_mod_cast pos)
  · intro d hd
    filter_upwards [alternative hk,dominates small hd,hp] with n kbig le pos
    have p' : (0:ℚ) < p n := by exact_mod_cast pos
    rw [geom_gap _ p' k]
    have l : (d n:ℚ) ≤ p n := by exact_mod_cast le
    have l' : (11:ℚ)^(S.size n) ≤ ((p n:ℚ)+1)^(k+1) := by
      have w : 11^(S.size n) ≤ (p n)^k := (lt_of_not_ge kbig).le
      exact_mod_cast w.trans ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
    rw [←mul_assoc,←mul_div_assoc,mul_one]
    exact (div_le_one (by positivity)).mpr
      (by rw [mul_comm]; exact mul_le_mul l' l (Nat.cast_nonneg _) (by positivity))

end
end Growth11


/- Bounded cost in the original terminal map controls expression depth. -/
namespace Growth11
open Filter
noncomputable section

structure Valid (F : ℕ →* ℕ) : Prop where
  two : F 2 = 2
  eleven : F 11 = 11
  next : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 11 → F p = F (p+1)

def cost (F : ℕ →* ℕ) (x : ℕ) : ℕ := (F x).factorization 2

variable {F : ℕ →* ℕ} {x y : ℕ}

theorem Valid.pos (f : Valid F) (hx : 0 < x) : 0 < F x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases small : x=1
    · rw [small,map_one]
      decide
    by_cases p : Nat.Prime x
    · by_cases t : x=2
      · rw [t,f.two]
        decide
      by_cases e : x=11
      · rw [e,f.eleven]
        decide
      obtain ⟨m,hm⟩ := p.odd_of_ne_two t
      rw [f.next _ ⟨p,t,e⟩,show x+1=2*(m+1) by omega,map_mul,f.two]
      exact Nat.mul_pos (by decide) (ih _ (by omega) (by omega))
    obtain ⟨m,d,lo,lt⟩ := (Nat.not_prime_iff_exists_dvd_lt (show 2 ≤ x by omega)).mp p
    obtain ⟨q,hq⟩ := d
    have hpos : 0<q := Nat.pos_of_ne_zero (fun z => by rw [z,mul_zero] at hq; omega)
    have hlt : q<x := by
      rw [hq]
      simpa using (Nat.mul_lt_mul_of_pos_right (show 1 < m by omega) hpos)
    have v := ih q hlt hpos
    have u := ih m lt (by omega)
    rw [hq,map_mul]
    exact Nat.mul_pos u v

theorem Valid.sum (f : Valid F) (hx : 0 < x) (hy : 0 < y) :
    cost F (x*y) = cost F x+cost F y := by
  unfold cost
  rw [map_mul,Nat.factorization_mul (f.pos hx).ne' (f.pos hy).ne',Finsupp.add_apply]

theorem Valid.paid (f : Valid F) (hx : 1 < x) (he : ¬11∣x) : 0 < cost F x := by
  apply Nat.prime_two.factorization_pos_of_dvd (f.pos (by omega : 0 < x)).ne'
  obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd hx.ne'
  have ne : p ≠ 11 := fun e => he (e ▸ d)
  have dv : 2 ∣ F p := by
    by_cases t : p=2
    · rw [t,f.two]
    obtain ⟨k,h⟩ := pr.odd_of_ne_two t
    rw [f.next p ⟨pr,t,ne⟩,show p+1 = 2*(k+1) by omega,map_mul,f.two]
    exact dvd_mul_right _ _
  obtain ⟨q,hq⟩ := d
  rw [hq,map_mul]
  exact dvd_mul_of_dvd_left dv _

theorem strip (hx : 0 < x) : ∃ e q : ℕ, x=11^e*q ∧ 0 < q ∧ ¬11∣q := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases d : 11∣x
    · obtain ⟨n,hn⟩ := d
      obtain ⟨e,q,hq,pos,no⟩ := ih n (by omega) (by omega)
      exact ⟨e+1,q,by rw [hn,hq,pow_succ]; ring,pos,no⟩
    · exact ⟨0,x,by simp,hx,d⟩

theorem Valid.split (f : Valid F) (hx : 0 < x) :
    ∃ e y z : ℕ, 0 < y ∧ 0 < z ∧
      (x=11^e ∨ x=11^e*2 ∨
       (x=11^e*y*z ∧ cost F y < cost F x ∧ cost F z < cost F x) ∨
       (x=11^e*y ∧ y+1=2*z ∧ cost F z < cost F x)) := by
  obtain ⟨e,q,hq,pos,no⟩ := strip hx
  have eq : cost F x = cost F q := by
    rw [hq,f.sum (by positivity) pos]
    have ne : ¬ 2∣11^e := fun d => (by decide : ¬(2:ℕ)∣11)
      (Nat.prime_two.dvd_of_dvd_pow d)
    have van : cost F (11^e) = 0 := by
      unfold cost
      rw [map_pow,f.eleven,Nat.factorization_eq_zero_of_not_dvd ne]
    rw [van,zero_add]
  by_cases o : q=1
  · exact ⟨e,1,1,by decide,by decide,Or.inl (by rw [hq,o,mul_one])⟩
  by_cases t : q=2
  · exact ⟨e,1,1,by decide,by decide,Or.inr (Or.inl (by rw [hq,t]))⟩
  by_cases pr : q.Prime
  · obtain ⟨k,c⟩ := pr.odd_of_ne_two t
    have s : q+1=2*(k+1) := by omega
    have ne : q ≠ 11 := fun g => no (g.symm ▸ dvd_refl 11)
    have price : cost F q = cost F 2 + cost F (k+1) := by
      rw [←f.sum (by decide) (by omega)]
      unfold cost
      rw [f.next q ⟨pr,t,ne⟩,s]
    have p2 : 0 < cost F 2 := f.paid (by decide) (by decide)
    exact ⟨e,q,k+1,pos,by omega,Or.inr (Or.inr (Or.inr ⟨hq,s,by omega⟩))⟩
  obtain ⟨m,⟨r,hr⟩,lo,lt⟩ := (Nat.not_prime_iff_exists_dvd_lt (show 2 ≤ q by omega)).mp pr
  have h : 1<r := by
    by_contra! h
    have : r=0 ∨ r=1 := by omega
    rcases this with u|u <;> rw [u] at hr <;> simp at hr <;> omega
  have mpos := f.paid (show 1 < m by omega)
    (fun d => no (hr.symm ▸ dvd_mul_of_dvd_left d r))
  have rpos := f.paid h (fun d => no (hr.symm ▸ dvd_mul_of_dvd_right d m))
  rw [hr,f.sum (by omega) (by omega)] at eq
  exact ⟨e,m,r,by omega,by omega,Or.inr (Or.inr (Or.inl
    ⟨by rw [hq,hr,mul_assoc],by omega,by omega⟩))⟩

end
end Growth11


/- All subtrees of bounded dyadic cost admit the same approximation. -/
namespace Growth11
open Filter
noncomputable section

theorem reciprocal (S : Scale) (K : ℕ) (F : ℕ → ℕ →* ℕ) (p : ℕ → ℕ)
    (f : ∀ n, Valid (F n)) (hp : ∀ᶠ n in U, 0 < p n ∧ cost (F n) (p n) ≤ K) :
    Fit S (fun n => 1/(p n:ℚ)) := by
  induction K using Nat.strong_induction_on generalizing p with
  | h K ih =>
    have total (n : ℕ) : ∃ e y z : ℕ, 0 < p n →
        0 < y ∧ 0 < z ∧ (p n=11^e ∨ p n=11^e*2 ∨
        (p n=11^e*y*z ∧ cost (F n) y < cost (F n) (p n) ∧
          cost (F n) z < cost (F n) (p n)) ∨
        (p n=11^e*y ∧ y+1=2*z ∧ cost (F n) z < cost (F n) (p n))) := by
      by_cases pos : 0 < p n
      · obtain ⟨e,y,z,h⟩ := (f n).split pos
        exact ⟨e,y,z,fun _ => h⟩
      · exact ⟨0,0,0,fun h => False.elim (pos h)⟩
    choose e y z rep using total
    have use := hp.mono (fun n a => rep n a.1)
    have dy (d : ℕ) (hd : 0 < d) := Fit.atom (fun _ => d) e (tiny_const S d)
      (Eventually.of_forall (fun _ => hd))
    have pure : Fit S (fun n => 1/(11:ℚ)^(e n)) := by simpa using dy 1 Nat.zero_lt_one
    have two : Fit S (fun _ => 1/(2:ℚ)) := by
      simpa using Fit.atom (fun _ => 2) (fun _ => 0) (tiny_const S 2)
        (Eventually.of_forall (fun _ => by decide))
    rcases choice2 (use.mono (fun _ k => k.2.2)) with b|b
    · apply pure.congr
      filter_upwards [b] with n eq
      rw [eq];push_cast;rfl
    rcases choice2 b with b|b
    · apply (pure.mul two).congr
      filter_upwards [b] with n eq
      rw [eq,div_mul_div_comm,one_mul];push_cast;rfl
    rcases choice2 b with b|b
    · obtain ⟨n,g,h⟩ := (hp.and b).exists
      have Kp : K-1 < K := by omega
      have fy := ih (K-1) Kp y (by
        filter_upwards [hp,use,b] with i a t v using ⟨t.1,by omega⟩)
      have fz := ih (K-1) Kp z (by
        filter_upwards [hp,use,b] with i a t v using ⟨t.2.1,by omega⟩)
      apply ((pure.mul fy).mul fz).congr
      filter_upwards [b] with i t
      rw [t.1,div_mul_div_comm,div_mul_div_comm,one_mul,one_mul];push_cast;rfl
    · obtain ⟨n,g,h⟩ := (hp.and b).exists
      have Kp : K-1 < K := by omega
      have fz := ih (K-1) Kp z (by
        filter_upwards [hp,use,b] with i a t v using ⟨t.2.1,by omega⟩)
      have fy : Fit S (fun i => 1/(y i:ℚ)) := by
        apply shift (use.mono (fun _ t => t.1)) ((two.mul fz).congr ?_)
        filter_upwards [b] with i t
        rw [div_mul_div_comm,one_mul,show (y i:ℚ)+1=2*z i by exact_mod_cast t.2.1]
      apply (pure.mul fy).congr
      filter_upwards [b] with i t
      rw [t.1,div_mul_div_comm,one_mul];push_cast;rfl

open Finset

def abund (p : ℕ) : ℚ := 1 + 1/(p:ℚ)
def whole (B : Finset ℕ) : ℚ := ∏ p ∈ B, abund p

theorem small_product (S : Scale) (K L : ℕ) (F : ℕ → ℕ →* ℕ)
    (f : ∀ n, Valid (F n)) (B : ℕ → Finset ℕ)
    (h : ∀ n, (B n).card ≤ L ∧ ∀ p ∈ B n, 0 < p ∧ cost (F n) p ≤ K) :
    Fit S (fun n => whole (B n)) := by
  classical
  induction L generalizing B with
  | zero =>
    apply (Fit.one S).congr
    exact Eventually.of_forall (fun n => by
      rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero (h n).1)]
      simp [whole])
  | succ L ih =>
    by_cases b : ∀ᶠ n in U, B n = ∅
    · apply (Fit.one S).congr
      filter_upwards [b] with n hi
      simp [hi,whole]
    have pick (n : ℕ) : ∃ p : ℕ, B n = ∅ ∨ p ∈ B n := by
      by_cases t : B n = ∅
      · exact ⟨0,Or.inl t⟩
      obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr t
      exact ⟨p,Or.inr hp⟩
    choose p sel using pick
    have child (n : ℕ) (h : B n ≠ ∅) := (sel n).resolve_left h
    have sub := ih (fun n => (B n).erase (p n)) (fun n => by
      refine ⟨?_,fun x hx => (h n).2 x (mem_of_mem_erase hx)⟩
      by_cases t : B n = ∅
      · simp [t]
      · rw [card_erase_of_mem (child n t)]
        have l := (h n).1
        omega)
    have taken := (alternative b).mono (fun n hn => child n hn)
    have a := reciprocal S K F p f (taken.mono (fun n hn => (h n).2 _ hn))
    apply (sub.mul ((Fit.one S).add a)).congr
    filter_upwards [taken] with n m using prod_erase_mul _ abund m

end
end Growth11


/- Every ordinary prime in a small denominator has already appeared. -/
namespace Growth11
open Finset
noncomputable section

def num (A : Finset ℕ) := ∏ p ∈ A, (p+1)
def den (A : Finset ℕ) := ∏ p ∈ A, p
def mass (A : Finset ℕ) := ∑ p ∈ A, (p+1).factorization 11
def left (P : Finset ℕ) (X : ℕ) := P.filter (fun p => p<X)
def block (P : Finset ℕ) (X Y : ℕ) := P.filter (fun p => X≤p ∧ p<Y)
def right (P : Finset ℕ) (Y : ℕ) := P.filter (fun p => Y≤p)

structure Setup (P : Finset ℕ) (a b J : ℕ) : Prop where
  lo : 2^a ≤ J
  hi : J ≤ 2^(a+1)
  prime : ∀ p∈P, p.Prime ∧ p ≠ 2
  law : J*(11^b+1)*num P = 2^(a+1)*11^b*den P

theorem num_pos (A : Finset ℕ) : 0 < num A :=
  prod_pos (fun _ _ => Nat.succ_pos _)

variable {P A : Finset ℕ} {a b J : ℕ}

theorem Setup.pos (s : Setup P a b J) (sub : A ⊆ P) :
    ∀ p∈A, 0 < p := fun p hp => (s.prime p (sub hp)).1.pos

theorem Setup.den_pos (s : Setup P a b J) (sub : A ⊆ P) :
    0 < den A := prod_pos (s.pos sub)

theorem Setup.card (s : Setup P a b J) : P.card ≤ a+1 := by
  have d : 2^P.card ∣ num P := by
    rw [←prod_const]
    apply prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨pr,ne⟩ := s.prime _ hp
    obtain ⟨k,hk⟩ := pr.odd_of_ne_two ne
    exact ⟨k+1,by omega⟩
  have cp : ¬ 2 ∣ den P := by
    intro dv
    obtain ⟨p,hp,dp⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp dv
    obtain ⟨pr,ne⟩ := s.prime _ hp
    exact ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp dp).symm
  have no : ¬ 2∣11^b*den P := fun h => (Nat.prime_two.dvd_mul.mp h).elim
    (fun u => (by decide : ¬(2:ℕ)∣11) (Nat.prime_two.dvd_of_dvd_pow u)) cp
  have dv := dvd_mul_of_dvd_right d (J*(11^b+1))
  rw [s.law,mul_assoc] at dv
  have dp : 0 < den P := s.den_pos (Subset.refl _)
  have q := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp dv
  rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd no,
    add_zero] at q
  exact q

theorem Setup.paid (s : Setup P a b J) (X : ℕ) :
    num (left P X) ∣ 2^(a+1)*11^mass (left P X)*den (left P X) := by
  let A := left P X
  let R := right P X
  have sub : A ⊆ P := filter_subset _ _
  have rem : R ⊆ P := filter_subset _ _
  have ep : den P = den A*den R := by
    simpa only [den,A,R,left,right,not_lt] using
      (prod_filter_mul_prod_filter_not (s:=P) (fun p : ℕ => p<X) (fun p => p)).symm
  have hA := s.den_pos sub
  have hR := s.den_pos rem
  have hN := num_pos A
  have dvd : num A ∣ 2^(a+1)*11^b*(den A*den R) := by
    rw [←ep,←s.law]
    exact dvd_mul_of_dvd_right (prod_dvd_prod_of_subset _ _ _ sub) _
  change num A ∣ 2^(a+1)*11^mass A*den A
  apply (Nat.factorization_prime_le_iff_dvd hN.ne' (by positivity)).mp
  intro p pp
  by_cases dp : p ∣ num A
  · by_cases e : p = 11
    · subst p
      have eq : (num A).factorization 11 = mass A :=
        Nat.factorization_prod_apply (fun _ _ => Nat.succ_ne_zero _)
      rw [eq]
      apply ((show Nat.Prime 11 by decide).pow_dvd_iff_le_factorization (by positivity)).mp
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    obtain ⟨q,hq,div⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp dp
    have cp : ¬ p ∣ den R := by
      intro dd
      obtain ⟨t,ht,divt⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp dd
      obtain ⟨pt,nt⟩ := s.prime _ (rem ht)
      have eq := (Nat.prime_dvd_prime_iff_eq pp pt).mp divt
      obtain ⟨pq,nq⟩ := s.prime _ (sub hq)
      obtain ⟨k,u⟩ := pt.odd_of_ne_two nt
      obtain ⟨l,v⟩ := pq.odd_of_ne_two nq
      have lo : X ≤ t := (mem_filter.mp ht).2
      have hi : q < X := (mem_filter.mp hq).2
      have lim : p ≤ q+1 := Nat.le_of_dvd (by omega) div
      omega
    have g (r : ℕ) : ¬ p∣11^r := fun d => e
      ((Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 11)).mp (pp.dvd_of_dvd_pow d))
    have w := (Nat.factorization_prime_le_iff_dvd hN.ne' (by positivity)).mpr dvd p pp
    rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.factorization_mul hA.ne' hR.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd cp,Nat.factorization_eq_zero_of_not_dvd (g b),
      add_zero,add_zero] at w
    rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (g (mass A)),add_zero]
    exact w
  · rw [Nat.factorization_eq_zero_of_not_dvd dp]
    exact Nat.zero_le _

end
end Growth11


/- The integer supplied by a prefix and the positive remainder at the next cut. -/
namespace Growth11
open Finset
noncomputable section

theorem one_le_abund (p : ℕ) : 1 ≤ abund p := by
  unfold abund
  exact le_add_of_nonneg_right (by positivity)

theorem one_le_whole (A : Finset ℕ) : 1 ≤ whole A := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [whole]
  | @insert x A hx ih =>
    rw [whole,prod_insert hx]
    exact one_le_mul_of_one_le_of_one_le (one_le_abund x) ih

theorem whole_pos (A : Finset ℕ) : 0 < whole A := zero_lt_one.trans_le (one_le_whole A)

theorem whole_eq (A : Finset ℕ) (p : ∀ q∈A, 0<q) :
    whole A * den A = num A := by
  unfold whole den num
  rw [Nat.cast_prod,Nat.cast_prod,←prod_mul_distrib]
  apply prod_congr rfl
  intro q hq
  have qpos : (0:ℚ)<q := by exact_mod_cast p _ hq
  unfold abund
  push_cast
  field_simp

theorem tail_step (m Y p : ℕ) (x : ℚ) (xp : 0 < x) (hp : 0 < p) (lo : Y ≤ p)
    (ih : (Y:ℚ)*(x-1) ≤ m*x) :
    (Y:ℚ)*(abund p*x-1) ≤ (m+1:ℕ)*(abund p*x) := by
  have pos : (0:ℚ)<p := by exact_mod_cast hp
  have g : (Y:ℚ)*(abund p-1) ≤ 1 := by
    rw [abund,add_sub_cancel_left,←mul_div_assoc,mul_one]
    exact (div_le_one pos).mpr (by exact_mod_cast lo)
  have one := one_le_abund p
  have le : x ≤ abund p*x := le_mul_of_one_le_left xp.le one
  push_cast
  linarith [mul_le_mul_of_nonneg_right g xp.le,
    mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α:=ℚ) m)]

theorem tail_whole (Y : ℕ) (A : Finset ℕ) (h : ∀ p∈A, 0<p ∧ Y≤p) :
    (Y:ℚ)*(whole A-1) ≤ A.card*whole A := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [whole]
  | @insert p A hp ih =>
    have cur := h p (mem_insert_self _ _)
    have b := tail_step A.card Y p (whole A) (whole_pos A) cur.1 cur.2
      (ih fun q hq => h q (mem_insert_of_mem hq))
    rw [card_insert_of_notMem hp,whole,prod_insert hp]
    exact b

theorem parts (P : Finset ℕ) (X Y : ℕ) (l : X≤Y) :
    whole P = whole (left P X) * whole (block P X Y) * whole (right P Y) := by
  have d (A : Finset ℕ) (z : ℕ) : whole A = whole (left A z)*whole (right A z) := by
    simpa only [whole,left,right,not_lt] using
      (prod_filter_mul_prod_filter_not (s:=A) (fun p : ℕ => p<z) abund).symm
  have e : left (left P Y) X = left P X := by
    ext p
    simp only [left,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_le l⟩,h.2⟩⟩
  have f : right (left P Y) X = block P X Y := by
    ext p
    simp only [right,left,block,mem_filter]
    tauto
  rw [d P Y,d (left P Y) X,e,f]

theorem Setup.gap {P : Finset ℕ} {a b X Y J : ℕ} (s : Setup P a b J)
    (lo : X ≤ Y) (hi : Y ≤ 11^b) :
    let A := left P X
    let B := block P X Y
    let C := (J:ℚ)*11^mass A
    ∃ z : ℕ, z ≤ 2*C ∧ C * whole B < z ∧
      (Y:ℚ)*(z-C*whole B) ≤ 2*(a+2:ℕ)*C := by
  intro A B C
  let R := right P Y
  let T := abund (11^b)*whole R
  have sub : A ⊆ P := filter_subset _ _
  have rem : R ⊆ P := filter_subset _ _
  have ap := whole_pos A
  have bp := whole_pos B
  have rp := whole_pos R
  have denp : (0:ℚ)<den P := by exact_mod_cast s.den_pos (Subset.refl _)
  have dena : (0:ℚ)<den A := by exact_mod_cast s.den_pos sub
  have jpos : 0 < J := (by positivity : 0 < 2^a).trans_le s.lo
  have cp : 0 < C := by unfold C;positivity
  have t1 : 1 < T := by
    have h : 1 < abund (11^b) := by unfold abund;exact lt_add_of_pos_right _ (by positivity)
    exact h.trans_le (le_mul_of_one_le_right (zero_lt_one.trans h).le (one_le_whole R))
  have full : (J:ℚ)*whole A*whole B*T = 2^(a+1) := by
    have u := congrArg (fun x : ℕ => (x:ℚ)) s.law
    push_cast at u
    rw [←whole_eq P (s.pos (Subset.refl _)),parts P X Y lo] at u
    change (J:ℚ)*(11^b+1)*(whole A*whole B*whole R*den P) =
      2^(a+1)*11^b*den P at u
    unfold T abund
    rw [Nat.cast_pow,Nat.cast_ofNat]
    field_simp
    apply mul_right_cancel₀ denp.ne'
    linarith
  obtain ⟨z,hz⟩ := s.paid X
  have exactz : C * whole B * T = z := by
    have v := congrArg (fun x : ℕ => (x:ℚ)) hz
    push_cast at v
    rw [←whole_eq A (s.pos sub)] at v
    apply mul_left_cancel₀ ap.ne'
    apply mul_right_cancel₀ dena.ne'
    unfold C
    linarith [congrArg (fun x : ℚ => x*11^mass A*den A) full]
  have bz : C*whole B < z := by
    rw [←exactz]
    exact lt_mul_of_one_lt_right (mul_pos cp bp) t1
  have upper : (z:ℚ) ≤ 2*C := by
    have bound : (J:ℚ)*whole B*T ≤ 2^(a+1) := by
      rw [←full]
      have v := mul_le_mul_of_nonneg_left (one_le_whole A)
        (mul_nonneg (mul_nonneg (by positivity : (0:ℚ) ≤ (J:ℚ)) bp.le)
          (zero_lt_one.trans t1).le)
      linarith
    rw [←exactz]
    unfold C
    have b' : (J:ℚ)*whole B*T ≤ 2*J := by
      rw [pow_succ] at bound
      have jlo : (2:ℚ)^a ≤ J := by exact_mod_cast s.lo
      linarith
    linarith [mul_le_mul_of_nonneg_right b' (by positivity : (0:ℚ)≤11^mass A)]
  refine ⟨z,upper,bz,?_⟩
  have tr := tail_step R.card Y (11^b) (whole R) rp (by positivity) hi
    (tail_whole Y R (fun p h => ⟨s.pos rem p h,(mem_filter.mp h).2⟩))
  change (Y:ℚ)*(T-1) ≤ (R.card+1:ℕ)*T at tr
  have cnt : ((R.card+1:ℕ):ℚ) ≤ (a+2:ℕ) := by
    exact_mod_cast Nat.succ_le_succ ((card_le_card rem).trans s.card)
  calc
    _ = C*whole B*((Y:ℚ)*(T-1)) := by rw [←exactz];ring
    _ ≤ C*whole B*((R.card+1:ℕ)*T) := mul_le_mul_of_nonneg_left tr (mul_pos cp bp).le
    _ = (R.card+1:ℕ)*(z:ℚ) := by rw [←exactz];ring
    _ ≤ (a+2:ℕ)*(2*C) := mul_le_mul cnt upper (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by ring
end
end Growth11


/- A uniform bound at every cut. The proof by contradiction obtains one
constant simultaneously for all physical exponents. -/
namespace Growth11
open Filter Finset
noncomputable section

variable {S : Scale} {j a u Y z : ℕ → ℕ} {t : ℕ}

theorem tiny_power (h : ∀ n, n*(a n+1) ≤ S.size n)
    (p : ∀ n, j n ≤ 11^(a n+1)) : Tiny S j := by
  intro k
  filter_upwards [large k] with n big
  apply (Nat.pow_le_pow_left (p n) k).trans
  rw [←pow_mul,mul_comm (a n+1)]
  exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_right _ big).trans (h n))

theorem fast_right (gap : ∀ n, 11^((t+1)*S.size n)<(Y n)^t)
    (l : ∀ n, u n ≤ S.size n) :
    Dust S (fun n => (11:ℚ)^(u n)/Y n) := by
  intro d hd
  filter_upwards [hd t] with n h
  have small : (d n*11^(u n))^t < (Y n)^t := by
    refine lt_of_le_of_lt ?_ (gap n)
    rw [mul_pow,←pow_mul,add_mul,one_mul,pow_add]
    rw [mul_comm (11^(t*S.size n))]
    exact Nat.mul_le_mul h (Nat.pow_le_pow_right (by decide)
      (by rw [mul_comm];exact Nat.mul_le_mul_left _ (l n)))
  have le : d n * 11^(u n) < Y n := by
    by_contra! h'
    exact not_lt_of_ge (Nat.pow_le_pow_left h' t) small
  have yp : (0:ℚ)<Y n := by exact_mod_cast (Nat.zero_le _).trans_lt le
  rw [←mul_div_assoc]
  exact (div_le_one yp).mpr (by exact_mod_cast le.le)

theorem no_gap {x : ℕ → ℚ} (f : Fit S x)
    (hj : Tiny S j) (ht : Tiny S (fun n => a n+2))
    (l : ∀ n, u n ≤ S.size n) (gap : ∀ n, 11^((t+1)*S.size n)<(Y n)^t)
    (bound : ∀ n, let C := (j n:ℚ)*11^(u n)
      C*x n < z n ∧ (Y n:ℚ)*(z n-C*x n) ≤ 2*(a n+2:ℕ)*C) : False := by
  obtain ⟨y,sp,le,err⟩ := f.approx
  apply (sp.close u).gap (z:=z) hj
  · filter_upwards [le] with n h
    rw [←mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h.2 (by positivity)) (bound n).1
  · have d := ((fast_right gap l).scale (((tiny_const S 2).mul ht).mul hj))
    apply (d.add (err.scale hj)).mono
    filter_upwards [le] with n h
    have yp : 0 < Y n := by
      by_contra! bad
      have e := gap n
      have one : (Y n)^t ≤ 1 := (Nat.pow_le_pow_left
        (show Y n≤1 by omega) t).trans_eq (one_pow _)
      exact not_lt_of_ge (one.trans (Nat.one_le_iff_ne_zero.mpr (by positivity))) e
    have yq : (0:ℚ)<Y n := by exact_mod_cast yp
    have part : (z n:ℚ)-j n*11^(u n)*x n ≤
        ((2*(a n+2)*j n:ℕ):ℚ)*(11^(u n)/(Y n:ℚ)) := by
      rw [←mul_div_assoc]
      apply (le_div_iff₀ yq).mpr
      have g := (bound n).2
      push_cast at g ⊢
      linarith
    have iu : (11:ℚ)^(u n) ≤ 11^(S.size n) :=
      pow_le_pow_right₀ (by norm_num) (l n)
    have b := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right iu (sub_nonneg.mpr h.2)) (Nat.cast_nonneg (α:=ℚ) (j n))
    linarith

def localBound (K L t C a b : ℕ) (P : Finset ℕ) (F : ℕ →* ℕ) : Prop :=
  ∀ X Y : ℕ, X ≤ Y → Y ≤ 11^b → (block P X Y).card ≤ L →
    (∀ p ∈ block P X Y, cost F p ≤ K) →
    Y^t ≤ 11^((t+1)*(mass (left P X)+C*(a+1)))

theorem window (K L t : ℕ) :
    ∃ C : ℕ, ∀ (a b J : ℕ) (P : Finset ℕ) (F : ℕ →* ℕ),
      Setup P a b J → Valid F → localBound K L t C a b P F := by
  classical
  by_contra! bad
  unfold localBound at bad
  push Not at bad
  choose a b j P F s f X Y lo hi count cheap huge using bad
  let u := fun n => mass (left (P n) (X n))
  let S : Scale := ⟨fun n => u n+n*(a n+1), Eventually.of_forall fun n =>
    (Nat.le_mul_of_pos_right n (Nat.succ_pos _)).trans (Nat.le_add_left _ _)⟩
  have l (n : ℕ) : u n ≤ S.size n := Nat.le_add_right _ _
  have h (n : ℕ) : n*(a n+1) ≤ S.size n := Nat.le_add_left _ _
  have tj : Tiny S j := tiny_power h (fun n => by
    apply le_trans _ (Nat.pow_le_pow_left (by decide : 2≤11) (a n+1))
    exact (s n).hi)
  have ta : Tiny S (fun n => a n+2) := tiny_power h (fun n => by
    exact Nat.le_trans (show a n+2 ≤ 2^(a n+1) from Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left (by decide : (2:ℕ)≤11) _))
  have prod := small_product S K L F f (fun n => block (P n) (X n) (Y n))
    (fun n => ⟨count n,fun p hp => ⟨((s n).prime _ (mem_filter.mp hp).1).1.pos,
      cheap n p hp⟩⟩)
  choose z hz using (fun n => (s n).gap (lo n) (hi n))
  apply no_gap (j:=j) (z:=z) prod tj ta l huge
  intro n
  simpa only [u,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using (hz n).2

end
end Growth11

/- Two applications of the same first order cut, including a one-row first block. -/
namespace Growth11
open Finset
noncomputable section

def pairPrice (k : ℕ) : ℚ :=
  if k = 2 then 3 else if k = 3 then 14/3 else if k = 4 then 19/3 else ((k:ℚ)+1)^2/4

def rate : ℚ := 458/125

lemma boundary {u t c r e : ℚ} (lo : c ≤ e+t-u) (pc : 0≤c) (h : e<u/2)
    (first : min (2*t) r ≤ u+c) : r ≤ u+c := by
  rcases min_le_iff.mp first with x|x
  · linarith
  · exact x

lemma following {u t c r e a w h n : ℚ}
    (pu : 0 ≤ u) (pn : 1≤n) (lo : c ≤ e+t-u) (pc : 0≤c)
    (ce : c≤e) (fast : e<u/2)
    (first : min (2*t) r ≤ u+c)
    (extra : min (2*t) w ≤ c+r+max 0 (u-a))
    (ha : h≤a) (ar : a≤r) (hw : (n+1)*u-e+h-a ≤ w) :
    h≤4*e ∧ h≤u+e ∧ (2≤n → h≤2*e) := by
  have hr := boundary lo pc fast first
  refine ⟨?_,by linarith,?_⟩
  · have g : 0 ≤ (n-1)*u := mul_nonneg (by linarith) pu
    rcases le_total 0 (u-a) with l|l
    · rw [max_eq_right l] at extra
      rcases min_le_iff.mp extra with h1|h1 <;> linarith
    · rw [max_eq_left l] at extra
      rcases min_le_iff.mp extra with h1|h1 <;> linarith
  · intro np
    have g : 0 ≤ (n-2)*u := mul_nonneg (by linarith) pu
    rcases le_total 0 (u-a) with l|l
    · rw [max_eq_right l] at extra
      rcases min_le_iff.mp extra with h1|h1 <;> linarith
    · rw [max_eq_left l] at extra
      rcases min_le_iff.mp extra with h1|h1 <;> linarith

lemma pairQuad (n m : ℕ) :
    ((n:ℚ)+1)*m ≤ (((n+m:ℕ):ℚ)+1)^2/4 := by
  push_cast
  nlinarith [sq_nonneg ((n:ℚ)+1-m)]

lemma priceFloor {k : ℕ} (hk : 3≤k) :
    ((k:ℚ)+1)^2/4 ≤ pairPrice k := by
  unfold pairPrice
  split_ifs with h1 h2 h3
  · omega
  · subst k;norm_num
  · subst k;norm_num
  · exact le_rfl

lemma singletonPrice {n : ℕ} (np : 1≤n) :
    (n:ℚ)+2 ≤ pairPrice (n+1) := by
  by_cases nn : n=1
  · subst n;norm_num [pairPrice]
  apply le_trans _ (priceFloor (by omega : 3≤n+1))
  have h : (2:ℚ)≤n := by exact_mod_cast show 2≤n by omega
  push_cast
  nlinarith

lemma pairBound {n m : ℕ} (np : 1≤n) (mp : 2≤ m)
    {u e h : ℚ} (pu : 0≤u) (pe : 0≤e)
    (hyp : h≤4*e ∧ h≤u+e ∧ ((2:ℚ)≤n → h≤2*e)) :
    ((n:ℚ)+1)*m*u + (h-m*e) ≤ pairPrice (n+m)*u := by
  obtain ⟨h4,h1,h2⟩ := hyp
  by_cases big : 2≤n ∨ 4≤ m
  · have s : h ≤ m*e := by
      rcases big with big|big
      · exact (h2 (by exact_mod_cast big)).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast mp) pe)
      · exact h4.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast big) pe)
    exact (add_le_of_nonpos_right (sub_nonpos.mpr s)).trans
      (mul_le_mul_of_nonneg_right ((pairQuad n m).trans (priceFloor (by omega))) pu)
  have en : n=1 := by omega
  subst n
  have em : m=2 ∨ m=3 := by omega
  rcases em with h|h <;> subst m <;> norm_num [pairPrice] <;> linarith

end
end Growth11

/- Exact rational majorants for every pair of group lengths. -/
namespace Growth11
noncomputable section

def onePrice (l : ℕ) : ℚ := (l:ℚ) + 501/1000
def twoPrice (l : ℕ) : ℚ := pairPrice l + 1/1000

lemma rate_ge : 2 ≤ rate := by norm_num [rate]
lemma rate_pos : 0 < rate := by exact lt_of_lt_of_le (by norm_num) rate_ge

lemma rise (f : ℕ → ℚ) (b l : ℕ) (s : ℚ) (ps : 0 ≤ s)
    (init : f b ^2 *2^b ≤ rate^b*s)
    (step : ∀ i : ℕ, b≤ i → 0 ≤ f (i+1) ∧ f (i+1) ≤ 27/20 * f i)
    (h : b≤l) : f l ^2 * 2^l ≤ rate^l*s := by
  induction l, h using Nat.le_induction with
  | base => exact init
  | succ m hm ih =>
    obtain ⟨pos,next⟩ := step m hm
    calc
      _ ≤ (27/20 * f m)^2 * 2^(m+1) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos next 2) (by positivity)
      _ = ((27/20)^2*2)*(f m^2*2^m) := by rw [pow_succ (2:ℚ) m]; ring
      _ ≤ rate * (rate^m*s) := mul_le_mul (by norm_num [rate]) ih
        (by positivity) rate_pos.le
      _ = _ := by rw [pow_succ];ring

theorem singleRate (l : ℕ) (lo : 1 ≤ l) :
    onePrice l ^2 * 2^l ≤ rate^l*2 := by
  by_cases hi : 3 ≤ l
  · refine rise onePrice 3 l 2 (by norm_num) (by norm_num [onePrice,rate]) ?_ hi
    intro i ge
    have p : (3:ℚ) ≤ i := by exact_mod_cast ge
    unfold onePrice
    push_cast
    constructor <;> linarith
  interval_cases l <;> norm_num [onePrice,rate]

theorem doubleRate (l : ℕ) (lo : 2 ≤ l) :
    twoPrice l ^2 * 2^l ≤ rate^l*2^2 := by
  by_cases hi : 6 ≤ l
  · refine rise twoPrice 6 l (2^2) (by norm_num)
      (by norm_num [twoPrice,pairPrice,rate]) ?_ hi
    intro i ge
    have p : (6:ℚ) ≤ i := by exact_mod_cast ge
    have v (j : ℕ) (hj : 6 ≤ j) :
        twoPrice j = ((j:ℚ)+1)^2/4+1/1000 := by
      unfold twoPrice pairPrice
      split_ifs <;> first | omega | rfl
    rw [v i ge,v (i+1) (by omega)]
    push_cast
    constructor
    · positivity
    · nlinarith [sq_nonneg ((i:ℚ)-6)]
  interval_cases l <;> norm_num [twoPrice,pairPrice,rate]

end
end Growth11

/- A bounded run ends at its first expensive vertex, at the cutoff or at the end. -/
namespace Growth11
open Finset
noncomputable section

def dust (L : ℕ) (u : ℚ) := u / (100000*((L:ℚ)+3)^2)
def slip (L : ℕ) (u : ℚ) := ((L:ℚ)+3)*dust L u

lemma dust_pos (L : ℕ) {u : ℚ} (hu : 0<u) : 0<dust L u := by
  unfold dust
  positivity

lemma dust_eq (L : ℕ) (u : ℚ) : 100000*((L:ℚ)+3)^2*dust L u=u := by
  unfold dust
  field_simp

lemma tiny_slip {L : ℕ} {u : ℚ} (hu : 0<u) : ((L:ℚ)+1)*slip L u ≤ u/100000 := by
  have d := dust_pos L hu
  unfold slip
  linarith only [dust_eq L u,show (0:ℚ)≤((L:ℚ)+3)*dust L u by positivity]

lemma slip_ge (L : ℕ) {u : ℚ} (hu : 0<u) : dust L u ≤ slip L u := by
  have d := dust_pos L hu
  unfold slip
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℚ) L) d.le]

lemma slip_le (L : ℕ) {u : ℚ} (hu : 0<u) : slip L u ≤ u/100000 := by
  have h := (dust_pos L hu).le.trans (slip_ge L hu)
  linarith only [tiny_slip (L:=L) hu,mul_nonneg (Nat.cast_nonneg (α:=ℚ) L) h]

structure Schedule (m L : ℕ) where
  U : ℕ → ℚ
  s : ℕ → ℚ
  v : ℕ → ℚ
  R : ℕ → ℕ
  pos : ∀ i, i ≤ m → 0 < U i
  ordered : ∀ i j, i≤j → j≤ m → R i ≤ R j
  paid : ∀ i, i< m → v i ≤ s i
  sum : ∀ i n, i+n ≤ m → (∑ j∈range n, v (i+j)) = U (i+n)-U i
  cut : ∀ i n, i+n< m → n<L → R (i+n) = R i → s (i+n) ≤ U i + dust L (U i)
  first : ∀ i n, i+n≤ m → 0<n → ∀ V : ℚ, (∀ j<n, v (i+j) ≤ V) →
    min (2*s i) (s (i+n)) ≤
      max (U i) V + ((∑ j∈range n, s (i+j)) - (U (i+n)-U i)) + dust L (U i)

variable {m L : ℕ} (p : Schedule m L)

structure Run (i n : ℕ) : Prop where
  size : 1≤n
  cap : n≤L
  stop : i+n≤ m
  cheap : ∀ j<n, p.R (i+j) = p.R i
  endAt : n=L ∨ i+n=m ∨ p.R i < p.R (i+n)

theorem Schedule.chooseRun (hL : 1 ≤ L) {i : ℕ} (hi : i< m) :
    ∃ n, Run p i n := by
  classical
  let f := fun n => 1 ≤ n ∧ (n=L ∨ i+n=m ∨ p.R i < p.R (i+n))
  have e : ∃ n, f n := ⟨L,hL,Or.inl rfl⟩
  let n := Nat.find e
  have d : f n := Nat.find_spec e
  have a : n ≤ L := Nat.find_min' e ⟨hL,Or.inl rfl⟩
  have b : n ≤ m-i := Nat.find_min' e ⟨by omega,Or.inr (Or.inl (by omega))⟩
  refine ⟨n,d.1,a,by omega,?_,d.2⟩
  intro j hj
  by_cases jz : j=0
  · simp [jz]
  have g := p.ordered i (i+j) (by omega) (by omega)
  by_contra bad
  exact Nat.find_min e hj ⟨by omega,Or.inr (Or.inr (by omega))⟩

def quota (i : ℕ) := (m-i)+(p.R m-p.R i)*L+(if i=m then 0 else L)

variable {p} {i n : ℕ}

lemma Run.debit (a : Run p i n) : L + quota p (i+n) ≤ quota p i := by
  have lo := a.size
  have hi := a.stop
  have d := p.ordered i (i+n) (by omega) hi
  have g := Nat.mul_le_mul_right L (Nat.sub_le_sub_left d (p.R m))
  unfold quota
  rw [if_neg (by omega : i≠m)]
  by_cases endAt : i+n=m
  · rw [if_pos endAt]
    omega
  rw [if_neg endAt]
  rcases a.endAt with h|h|h
  · omega
  · contradiction
  have lim := p.ordered (i+n) m hi le_rfl
  have c := Nat.mul_le_mul_right L (show p.R m-p.R (i+n)+1 ≤ p.R m-p.R i by omega)
  rw [add_mul,one_mul] at c
  omega

lemma Run.S (a : Run p i n) (j : ℕ) (hj : j<n) :
    p.s (i+j) ≤ p.U i + dust L (p.U i) := by
  have cap := a.cap
  have stop := a.stop
  exact p.cut i j (by omega) (by omega) (a.cheap _ hj)

lemma Run.V (a : Run p i n) (j : ℕ) (hj : j<n) :
    p.v (i+j) ≤ p.U i + dust L (p.U i) := by
  have stop := a.stop
  exact (p.paid _ (by omega)).trans (a.S j hj)

lemma Run.advance (a : Run p i n) :
    p.U (i+n) ≤ ((L:ℚ)+2)*p.U i := by
  have stop := a.stop
  have hu := p.pos i (by omega)
  have h := sum_le_sum (s:=range n) (fun j hj => a.V j (mem_range.mp hj))
  rw [p.sum _ _ stop,sum_const,card_range,nsmul_eq_mul] at h
  have d := dust_pos L hu
  have cap : (n:ℚ)≤L := by exact_mod_cast a.cap
  have k := mul_le_mul_of_nonneg_right cap (add_nonneg hu.le d.le)
  have small := slip_le L hu
  unfold slip at small
  linarith

end
end Growth11

/- Debit both the actual logarithmic mass and the first-order error for each run. -/
namespace Growth11
open Finset
noncomputable section

lemma head_upper {f : ℕ → ℚ} {u : ℚ} {n : ℕ} (h : 1≤n)
    (le : ∀ j<n, f j ≤ u) : ∑ j∈range n, f j ≤ f 0 + ((n:ℚ)-1)*u := by
  obtain _|n := n
  · omega
  rw [sum_range_succ']
  have hi := sum_le_sum (s:=range n) (fun j hj => le (j+1) (Nat.succ_lt_succ (mem_range.mp hj)))
  rw [sum_const,card_range,nsmul_eq_mul] at hi
  push_cast
  linarith

lemma two_upper {f : ℕ → ℚ} {u : ℚ} {n : ℕ} (h : 2≤n)
    (le : ∀ j<n, f j ≤ u) :
    ∑ j∈range n, f j ≤ f 0 + f 1 + ((n:ℚ)-2)*u := by
  obtain _|n := n
  · omega
  rw [sum_range_succ']
  have hi := head_upper (f:=fun j => f (j+1)) (u:=u) (n:=n)
    (by omega) (fun j hj => le (j+1) (Nat.succ_lt_succ hj))
  push_cast
  linarith

variable {m L i n k : ℕ} {p : Schedule m L}

def defect (p : Schedule m L) (i n : ℕ) : ℚ :=
  ((n:ℚ)+1)*p.U i - p.U (i+n) + slip L (p.U i)

def loss (p : Schedule m L) (i n : ℕ) : ℚ :=
  (∑ j∈range n, p.s (i+j)) - (p.U (i+n)-p.U i) + 2*dust L (p.U i)

lemma Run.defect_le (a : Run p i n) :
    0 ≤ loss p i n ∧ loss p i n ≤ defect p i n ∧
    loss p i n ≤ defect p i n + p.s i - p.U i := by
  have cap := a.cap
  have stop := a.stop
  have du := dust_pos L (p.pos i (by omega))
  have cn : ((n:ℚ)+1)*dust L (p.U i) ≤ slip L (p.U i) := by
    unfold slip
    have g : (n:ℚ)≤L := by exact_mod_cast cap
    exact mul_le_mul_of_nonneg_right (by linarith) du.le
  have dn := mul_le_mul_of_nonneg_right (show (n:ℚ)≤L by exact_mod_cast cap) du.le
  have lo := sum_le_sum (s:=range n) (f:=fun j => p.v (i+j)) (g:=fun j => p.s (i+j))
    (fun j hj => p.paid (i+j) (by have := mem_range.mp hj;omega))
  rw [p.sum _ _ stop] at lo
  have h1 := sum_le_sum (s:=range n) (fun j hj => a.S j (mem_range.mp hj))
  rw [sum_const,card_range,nsmul_eq_mul] at h1
  have h2 := head_upper (f:=fun j => p.s (i+j)) a.size a.S
  simp only [add_zero] at h2
  unfold loss defect slip
  constructor
  · linarith only [lo,du]
  constructor
  · linarith only [dn,h1,du]
  · linarith only [dn,h2,du]

lemma Run.primary (a : Run p i n) :
    min (2*p.s i) (p.s (i+n)) ≤ p.U i + loss p i n := by
  have stop := a.stop
  have du := dust_pos L (p.pos i (by omega))
  have h := p.first i n stop a.size _ a.V
  rw [max_eq_right (by linarith : p.U i ≤ p.U i+dust L (p.U i))] at h
  unfold loss
  linarith

lemma Run.secondary (a : Run p i n) (h : i+n< m) :
    min (2*p.s i) (p.s (i+n+1)) ≤
      loss p i n + p.s (i+n) + max 0 (p.U i-p.v (i+n)) := by
  have du := dust_pos L (p.pos i (by omega))
  let V := p.v (i+n)+max 0 (p.U i-p.v (i+n))+dust L (p.U i)
  have vu : p.U i+dust L (p.U i) ≤ V := by
    unfold V
    linarith only [le_max_right (0:ℚ) (p.U i-p.v (i+n))]
  have vv : p.v (i+n) ≤ V := by
    unfold V
    linarith only [du,le_max_left (0:ℚ) (p.U i-p.v (i+n))]
  have h1 := p.first i (n+1) (by omega) (by omega) V (by
    intro j hj
    by_cases e : j=n
    · exact e.symm ▸ vv
    exact (a.V j (by omega)).trans vu)
  rw [sum_range_succ,max_eq_right (by linarith : p.U i ≤ V), ← add_assoc i n 1] at h1
  have h2 := p.sum (i+n) 1 h
  simp only [sum_range_one,add_zero] at h2
  unfold loss
  unfold V at h1
  linarith only [h1,h2]

lemma Run.slow (a : Run p i n) (h : p.U i/2 ≤ defect p i n) :
    p.U (i+n) ≤ onePrice n * p.U i := by
  have stop := a.stop
  have pos := p.pos i (by omega)
  unfold onePrice
  unfold defect at h
  linarith only [pos,h,slip_le L pos]

lemma Run.fast_singleton (a : Run p i n) (b : Run p (i+n) 1)
    (h : defect p i n < p.U i/2) :
    p.U (i+n+1) ≤ twoPrice (n+1) * p.U i := by
  have stop := b.stop
  have pos := p.pos i (by omega)
  obtain ⟨pc,ce,lo⟩ := a.defect_le
  have hr := boundary lo pc h a.primary
  have hv := p.paid (i+n) (by omega)
  have s := p.sum (i+n) 1 stop
  simp only [sum_range_one,add_zero] at s
  have r := mul_le_mul_of_nonneg_right (singletonPrice a.size) pos.le
  unfold twoPrice
  unfold defect at ce
  linarith only [hr,hv,s,r,ce,pos,slip_le L pos]

end
end Growth11

/- A light loss forces a bound on the gain realized in the following run. -/
namespace Growth11
open Finset
noncomputable section

variable {m L i n k : ℕ} {p : Schedule m L}

lemma Run.tinyPrice (a : Run p i n) (b : Run p (i+n) k) :
    (k:ℚ) * (slip L (p.U i) + dust L (p.U (i+n))) ≤ 1/1000*p.U i := by
  have hi := a.stop
  have pos := p.pos i (by omega)
  have pos' := p.pos (i+n) hi
  have cap : (k:ℚ) ≤ L := by exact_mod_cast b.cap
  have sl := (dust_pos L pos).le.trans (slip_ge L pos)
  have d := dust_pos L pos'
  have s : (k:ℚ) * slip L (p.U i) ≤ p.U i / 100000 :=
    (mul_le_mul_of_nonneg_right (by linarith : (k:ℚ) ≤ (L:ℚ)+1) sl).trans (tiny_slip pos)
  have t : (k:ℚ) * dust L (p.U (i+n)) ≤ p.U i / 100000 := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ)<100000*((L:ℚ)+3)^2)
    rw [← mul_assoc, mul_comm _ (k:ℚ), mul_assoc, dust_eq]
    have ad := a.advance
    have g := mul_le_mul cap ad pos'.le (Nat.cast_nonneg L)
    linarith only [g,pos,mul_nonneg (Nat.cast_nonneg (α:=ℚ) L) pos.le]
  linarith only [s,t,pos]

lemma Run.fast_pair (a : Run p i n) (b : Run p (i+n) k)
    (h : defect p i n < p.U i/2) :
    p.U (i+n+k) ≤ twoPrice (n+k) * p.U i := by
  have sk := b.size
  by_cases small : k = 1
  · subst k
    exact a.fast_singleton b h
  have kk : 2≤k := by omega
  have stop := b.stop
  have pos := p.pos i (by omega)
  obtain ⟨pc,ce,lo⟩ := a.defect_le
  have h1 := head_upper (f:=fun j => p.v (i+n+j)) sk b.V
  have h2 := two_upper (f:=fun j => p.v (i+n+j)) kk b.V
  rw [p.sum _ _ stop,add_zero] at h1 h2
  let H := p.U (i+n+k) - (k:ℚ)*p.U (i+n) - (k:ℚ)*dust L (p.U (i+n))
  have d := dust_pos L (p.pos (i+n) a.stop)
  have hv := p.paid (i+n+1) (by omega)
  have ha : H ≤ p.v (i+n) := by unfold H;linarith only [h1,d]
  have hw : ((n:ℚ)+1)*p.U i - defect p i n + H - p.v (i+n) ≤ p.s (i+n+1) := by
    have sl := (dust_pos L pos).le.trans (slip_ge L pos)
    unfold defect H
    linarith only [h2,d,hv,sl]
  have hp := following pos.le (show (1:ℚ)≤n by exact_mod_cast a.size) lo pc ce h
    a.primary (a.secondary (by omega)) ha (p.paid (i+n) (by omega)) hw
  have g := pairBound a.size kk pos.le (pc.trans ce) hp
  have tiny := a.tinyPrice b
  unfold H defect at g
  unfold twoPrice
  linarith only [g,tiny]

end
end Growth11

/- Simultaneous iteration of the expensive-row bound and the weighted growth bound. -/
namespace Growth11
open Finset
noncomputable section
variable {m L i j n k q r : ℕ} {p : Schedule m L}

structure Iterates (p : Schedule m L) (i q : ℕ) : Prop where
  debit : q*L ≤ quota p i
  weak : p.U m ≤ ((L:ℚ)+2)^q * p.U i
  strong : p.U m ^2 * 2^(m-i) ≤ ((L:ℚ)+2)^2 * p.U i ^2 * rate^(m-i)*2^q

lemma Iterates.extend (e : Iterates p j q) (hi : i+n=j) (hj : j≤ m)
    (budget : r*L + quota p j ≤ quota p i)
    (weak : p.U j ≤ ((L:ℚ)+2)^r * p.U i)
    (C : ℚ) (bd : p.U j ≤ C*p.U i)
    (price : C^2 * 2^n ≤ rate^n * 2^r) : Iterates p i (r+q) := by
  have pos := p.pos j hj
  have pr := rate_pos
  refine ⟨?_,?_,?_⟩
  · rw [add_mul]
    exact (Nat.add_le_add_left e.debit _).trans budget
  · rw [add_comm r q,pow_add,mul_assoc]
    exact e.weak.trans (mul_le_mul_of_nonneg_left weak (by positivity : (0:ℚ)≤((L:ℚ)+2)^q))
  rw [show m-i=m-j+n by omega,pow_add,pow_add,pow_add (2:ℚ) r q]
  calc
    _ = (p.U m ^2 * 2^(m-j)) * 2^n := by ring
    _ ≤ (((L:ℚ)+2)^2 * p.U j ^2 * rate^(m-j)*2^q) * 2^n :=
      mul_le_mul_of_nonneg_right e.strong (by positivity)
    _ = (((L:ℚ)+2)^2 * rate^(m-j)*2^q) * (p.U j ^2 * 2^n) := by ring
    _ ≤ (((L:ℚ)+2)^2 * rate^(m-j)*2^q) * ((C*p.U i)^2 * 2^n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ pos.le bd 2) (by positivity)) (by positivity)
    _ = (((L:ℚ)+2)^2 * rate^(m-j)*2^q*p.U i^2) * (C^2*2^n) := by ring
    _ ≤ (((L:ℚ)+2)^2 * rate^(m-j)*2^q*p.U i^2) * (rate^n*2^r) :=
      mul_le_mul_of_nonneg_left price (by positivity)
    _ = _ := by ring

lemma Run.finish (a : Run p i n) (last : i+n=m) : Iterates p i 1 := by
  have h := a.advance
  rw [last] at h
  refine ⟨by have := a.debit;rw [one_mul];omega,by rw [pow_one];exact h,?_⟩
  have pr := rate_pos
  calc
    _ ≤ (((L:ℚ)+2)*p.U i)^2 * rate^(m-i) :=
      mul_le_mul (pow_le_pow_left₀ (p.pos m le_rfl).le h 2)
        (pow_le_pow_left₀ (by norm_num) rate_ge _) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [mul_pow]
      exact le_mul_of_one_le_right (by positivity) (by norm_num)

lemma Schedule.iterate (p : Schedule m L) (hL : 1≤L) (i : ℕ) (hi : i≤ m) :
    ∃ q, Iterates p i q := by
  by_cases last : i=m
  · subst i
    refine ⟨0,by simp,by simp,?_⟩
    simp only [Nat.sub_self,pow_zero,mul_one]
    exact le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by have := Nat.cast_nonneg (α:=ℚ) L;linarith))
  obtain ⟨n,a⟩ := p.chooseRun hL (i:=i) (by omega)
  have np := a.size
  have stop := a.stop
  by_cases endAt : i+n=m
  · exact ⟨1,a.finish endAt⟩
  by_cases slow : p.U i/2 ≤ defect p i n
  · obtain ⟨q,e⟩ := p.iterate hL (i+n) stop
    exact ⟨1+q,e.extend (n:=n) rfl stop (by rw [one_mul];exact a.debit)
      (by rw [pow_one];exact a.advance) _ (a.slow slow) (by simpa using singleRate n np)⟩
  obtain ⟨k,b⟩ := p.chooseRun hL (i:=i+n) (by omega)
  have kp := b.size
  obtain ⟨q,e⟩ := p.iterate hL (i+n+k) b.stop
  refine ⟨2+q,e.extend (n:=n+k) (add_assoc i n k).symm b.stop ?_ ?_ _
    (a.fast_pair b (lt_of_not_ge slow)) (doubleRate _ (by omega))⟩
  · have := a.debit
    have := b.debit
    omega
  rw [pow_two,mul_assoc]
  exact b.advance.trans (mul_le_mul_of_nonneg_left a.advance (by positivity))
termination_by m-i
decreasing_by all_goals omega

theorem Schedule.total (p : Schedule m L) (hL : 1≤L) :
    ∃ q : ℕ, q ≤ m/L + p.R m + 1 ∧ p.U m ≤ ((L:ℚ)+2)^q * p.U 0 ∧
      p.U m ^2 * 2^m ≤ ((L:ℚ)+2)^2 * p.U 0 ^2 * rate^m*2^q := by
  obtain ⟨q,e⟩ := p.iterate hL 0 (by omega)
  refine ⟨q,?_,e.weak,by simpa using e.strong⟩
  have h := e.debit
  unfold quota at h
  have hm := Nat.mul_le_mul_right L (Nat.sub_le (p.R m) (p.R 0))
  have d := Nat.mod_add_div m L
  have lt := Nat.mod_lt m hL
  rw [mul_comm L] at d
  by_contra bad
  have ex := Nat.mul_le_mul_right L (show m/L+p.R m+1+1 ≤ q by omega)
  rw [add_mul,add_mul,add_mul,one_mul] at ex
  split_ifs at h <;> omega

end
end Growth11

/- First order denominator argument adapted from our earlier SmallTree1052/FirstCut.lean,
with rational numbers and the exact tail estimate for an actual cut. -/
namespace Growth11
open Finset
noncomputable section
variable {α : Type*}

theorem linearize (s : Finset α) (x : α → ℚ) (hx : ∀ i ∈ s, 0 < x i) :
    let P := ∏ i ∈ s, (1 + 1 / x i)
    let S := ∑ i ∈ s, 1 / (x i+1)
    1+S ≤ P ∧ P-1 ≤ P*S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨lo,up⟩ := ih fun j hj => hx j (mem_insert_of_mem hj)
    let F := 1 + 1 / x i
    let P := ∏ j ∈ s, (1 + 1 / x j)
    have xi := hx i (mem_insert_self i s)
    have hp : 1 ≤ P := Finset.one_le_prod (fun j hj => by
      have := hx j (mem_insert_of_mem hj)
      exact le_add_of_nonneg_right (by positivity))
    have ff : F-1 = F * (1 / (x i + 1)) := by
      unfold F
      field_simp
      ring
    have hf : 1 ≤ F := le_add_of_nonneg_right (by positivity)
    have id : F * P - 1 = (P-1) + F*P*(1 / (x i + 1)) := by
      linear_combination P * ff
    dsimp only
    rw [prod_insert hi, sum_insert hi]
    have pq := one_le_mul_of_one_le_of_one_le hf hp
    constructor
    · nlinarith only [lo, id, le_mul_of_one_le_left (show 0 ≤ 1/(x i + 1) by positivity) pq]
    · have prod := le_mul_of_one_le_left
        (show 0 ≤ P*(∑ j ∈ s,1/(x j+1)) from (sub_nonneg.mpr hp).trans up) hf
      nlinarith only [up, id, prod]

theorem clear_linear (s : Finset α) (d : α → ℕ) {B M H : ℕ} (dm : ∀ i ∈ s, d i ∣ M)
    (dp : ∀ i ∈ s, 0 < d i) (h : (M:ℚ)*(1+∑i∈s,(1:ℚ)/d i) < (B:ℚ)*H) :
    (1:ℚ) ≤ (B:ℚ)*H-(M:ℚ)*(1+∑i∈s,(1:ℚ)/d i) := by
  have e : (M:ℚ)*(1+∑i∈s,(1:ℚ)/d i) = ((M + ∑i∈s,M/d i : ℕ):ℚ) := by
    rw [mul_add, mul_one, Finset.mul_sum, Nat.cast_add, Nat.cast_sum]
    congr 1
    refine sum_congr rfl ?_
    intro i hi
    rw [←mul_div_assoc,mul_one,div_eq_iff (by exact_mod_cast (dp i hi).ne')]
    exact_mod_cast (Nat.div_mul_cancel (dm i hi)).symm
  rw [e] at h ⊢
  have h' : (M + ∑i∈s,M/d i)+1 ≤ B*H := Nat.succ_le_of_lt (by exact_mod_cast h)
  have hh : ((M + ∑i∈s,M/d i : ℕ):ℚ)+1 ≤ (B:ℚ)*H := by exact_mod_cast h'
  linarith
/-- All rational terms share the maximum power of eleven, including the cut.
Only the cofactors are multiplied across the block. -/
theorem common_denominator (s : Finset α) (r v : α → ℕ) (u E : ℕ) (hu : u ≤ E)
    (hv : ∀ j ∈ s, v j ≤ E) :
    let D := 11^(E-u)*(∏ j ∈ s, r j)
    ∀ j ∈ s, r j*11^(v j) ∣ 11^u*D := by
  intro D j hj
  have fact : 11^u*D = (∏ a ∈ s,r a)*11^E := by
    unfold D
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hu, mul_comm]
  rw [fact]
  exact mul_dvd_mul (Finset.dvd_prod_of_mem r hj) (pow_dvd_pow 11 (hv j hj))


def linear (B : Finset ℕ) : ℚ := 1 + ∑ q∈B, 1/((q:ℚ)+1)

theorem linear_error {X : ℕ} {B : Finset ℕ} (h : ∀ q∈B, 0<q ∧ X≤q) :
    linear B ≤ whole B ∧
    (X:ℚ)^2 * (whole B - linear B) ≤ B.card^2 * whole B := by
  let S : ℚ := ∑ q∈B,1/((q:ℚ)+1)
  obtain ⟨lo,hi⟩ := linearize B (fun q => (q:ℚ)) (fun j hj => by exact_mod_cast (h j hj).1)
  change linear B ≤ whole B at lo
  change whole B - 1 ≤ whole B * S at hi
  have us : (X:ℚ) * S ≤ B.card := by
    unfold S
    rw [Finset.mul_sum]
    have le : ∀ j∈B, (X:ℚ)*(1/((j:ℚ)+1)) ≤ 1 := by
      intro j hj
      rw [←mul_div_assoc,mul_one]
      exact (div_le_one (by positivity)).mpr
        (le_trans (by exact_mod_cast (h j hj).2 : (X:ℚ)≤j) (le_add_of_nonneg_right zero_le_one))
    simpa using sum_le_sum le
  have ps : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  have tr := tail_whole X B h
  have bp := whole_pos B
  have w : whole B - linear B ≤ (whole B - 1)*S := by
    change whole B - (1+S) ≤ _
    linarith only [hi]
  refine ⟨lo,?_⟩
  calc
    _ ≤ (X:ℚ)^2*((whole B - 1)*S) := mul_le_mul_of_nonneg_left w (by positivity)
    _ = ((X:ℚ)*(whole B-1))*((X:ℚ)*S) := by ring
    _ ≤ (B.card*whole B)*B.card := mul_le_mul tr us (by positivity) (by positivity)
    _ = _ := by ring

def height (x : ℕ) := Nat.log 11 (x+1)
def val (x : ℕ) := (x+1).factorization 11
def clear (x : ℕ) := (x+1)/11^val x

lemma height_le {x : ℕ} (h : 0<x) : 11^height x ≤ 2*x :=
  (Nat.pow_log_le_self _ (Nat.succ_ne_zero x)).trans (by omega)

lemma clear_eq (x : ℕ) : clear x * 11^val x = x+1 :=
  Nat.div_mul_cancel (Nat.ordProj_dvd _ _)

lemma val_le (x : ℕ) : val x ≤ height x := by
  have d : 11^val x ∣ x+1 := ⟨clear x, by rw [mul_comm,clear_eq]⟩
  exact Nat.le_log_of_pow_le (by decide) (Nat.le_of_dvd (by omega) d)

lemma clear_le (x : ℕ) : clear x ≤ 11^(height x-val x+1) := by
  apply le_of_mul_le_mul_right _ (by positivity : 0<11^val x)
  rw [clear_eq,←pow_add,show height x-val x+1+val x=height x+1 by have := val_le x;omega]
  exact le_of_lt (Nat.lt_pow_succ_log_self (by decide) _)

end
end Growth11

namespace Growth11
open Finset
noncomputable section

theorem clear_gap {z D C : ℕ} {B : Finset ℕ}
    (pd : 0<D) (div : ∀ q∈B, q+1 ∣ C*D)
    (h : (C:ℚ)*linear B < z) :
    1 ≤ D*((z:ℚ) - (C:ℚ)*linear B) := by
  have dp : (0:ℚ)<D := by exact_mod_cast pd
  have s : ((C*D:ℕ):ℚ)*(1+∑ i∈B,(1:ℚ)/((i+1:ℕ):ℚ)) < (D:ℚ)*z := by
    unfold linear at h
    push_cast
    linarith only [mul_lt_mul_of_pos_left h dp]
  have r := clear_linear B (fun q => q+1) div (fun _ _ => by omega) s
  unfold linear
  push_cast at r
  linarith only [r]

theorem bound_gap {z D C X Y N d : ℕ} {B : Finset ℕ}
    (h : ∀ q∈B, 0<q ∧ X≤q) (cnt : B.card ≤ d+1)
    (cp : 0<C) (dp : 0<D) (div : ∀ q∈B, q+1 ∣ C*D)
    (nx : N ≤ 4*X^2) (ny : N ≤ 2*Y)
    (hi : (z:ℚ) ≤ 2*C)
    (pos : (C:ℚ)*whole B < z)
    (tail : (Y:ℚ)*(z-(C:ℚ)*whole B) ≤ 2*(d+2:ℕ)*(C:ℚ)) :
    N ≤ 12*(d+2)^2*(C*D) := by
  obtain ⟨le,err⟩ := linear_error h
  have c : (0:ℚ)<C := by exact_mod_cast cp
  have el := clear_gap dp div ((mul_le_mul_of_nonneg_left le c.le).trans_lt pos)
  have upper : whole B ≤ 2 := by
    apply le_of_mul_le_mul_left _ c
    linarith only [pos,hi]
  have ex : (N:ℚ)*(whole B-linear B) ≤ 8*((d:ℚ)+2)^2 := by
    calc
      _ ≤ 4*(X:ℚ)^2 * (whole B-linear B) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast nx) (sub_nonneg.mpr le)
      _ ≤ 4*(B.card^2 * whole B) := by linarith only [err]
      _ ≤ 4*(((d:ℚ)+2)^2*2) := by
        have sz : (B.card:ℚ)≤(d:ℚ)+2 := by exact_mod_cast show B.card ≤ d+2 by omega
        have := whole_pos B
        gcongr
      _ = _ := by ring
  have ey : (N:ℚ)*((z:ℚ)-C*whole B) ≤ 4*((d:ℚ)+2)^2*C := by
    have e := mul_le_mul_of_nonneg_right (show (N:ℚ)≤2*Y by exact_mod_cast ny)
      (sub_nonneg.mpr pos.le)
    have t : (d:ℚ)+2 ≤ ((d:ℚ)+2)^2 := by nlinarith [Nat.cast_nonneg (α:=ℚ) d]
    push_cast at tail
    linarith only [e,tail,mul_le_mul_of_nonneg_right t c.le]
  have b : (N:ℚ)*((z:ℚ)-C*linear B) ≤ 12*((d:ℚ)+2)^2*C := by
    linarith only [ey,mul_le_mul_of_nonneg_left ex c.le]
  have q : (N:ℚ) ≤ 12*((d:ℚ)+2)^2*(C*D) := by
    linarith only [mul_le_mul_of_nonneg_left el (Nat.cast_nonneg (α:=ℚ) N),
      mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℚ) D)]
  exact_mod_cast q

end
end Growth11

namespace Growth11
open Finset
noncomputable section

def waste (B : Finset ℕ) := ∑ p∈B, (height p-val p)

lemma waste_le (B : Finset ℕ) : (∏ p∈B,clear p) ≤ 11^(waste B+B.card) := by
  calc
    _ ≤ ∏ p∈B, 11^(height p-val p+1) :=
      prod_le_prod' (f:=clear) (fun p _ => clear_le p)
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum,sum_add_distrib];simp [waste]

lemma waste_eq (B : Finset ℕ) :
    (waste B:ℚ) = (∑ p∈B, (height p:ℚ)) - (mass B:ℚ) := by
  unfold waste mass
  rw [Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib]
  exact sum_congr rfl (fun p _ => Nat.cast_sub (val_le p))

lemma overhead (d : ℕ) : 12*(d+2)^2 ≤ 11^(4*(d+1)) := by
  have h : d+2 ≤ 11^(d+1) :=
    (show d+2 ≤ 2^(d+1) from Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left (by decide) _)
  have e : 12 ≤ 11^(2*(d+1)) :=
    (show 12≤11^2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [show 4*(d+1)=2*(d+1)+(d+1)*2 by omega,pow_add,pow_mul 11 (d+1) 2]
  exact Nat.mul_le_mul e (Nat.pow_le_pow_left h _)

theorem Setup.first_cut {d b j X Y E : ℕ} {P : Finset ℕ} (s : Setup P d b (11^j))
    (px : 0<X) (lo : X≤Y) (hi : Y≤11^b)
    (hU : j+mass (left P X) ≤ E)
    (hV : ∀ p∈block P X Y, val p ≤ E) :
    min (2*height X) (height Y) ≤ E + waste (block P X Y) + 5*(d+1) := by
  let B := block P X Y
  let U := j+mass (left P X)
  let N := 11^min (2*height X) (height Y)
  let D := 11^(E-U)*(∏ p∈B, clear p)
  have cnt : B.card ≤ d+1 := (card_le_card (filter_subset _ _)).trans s.card
  have cp : 0<∏ p∈B, clear p := by
    apply prod_pos
    intro p _
    exact Nat.pos_of_ne_zero (fun h => by have := clear_eq p;rw [h,zero_mul] at this;omega)
  have dp : 0<D := by unfold D; positivity
  have div (p : ℕ) (hp : p∈B) : p+1 ∣ 11^U*D := by
    rw [← clear_eq p]
    exact common_denominator B clear val U E hU hV p hp
  have nx : N ≤ 4*X^2 := by
    apply le_trans (Nat.pow_le_pow_right (by decide : 0<11) (min_le_left _ _))
    rw [mul_comm 2,pow_mul]
    exact (Nat.pow_le_pow_left (height_le px) 2).trans_eq (by ring)
  have ny : N ≤ 2*Y := (Nat.pow_le_pow_right (by decide : 0<11) (min_le_right _ _)).trans
    (height_le (px.trans_le lo))
  obtain ⟨z,zhi,zp,tail⟩ := s.gap lo hi
  have cz : ((11^U:ℕ):ℚ)=((11^j:ℕ):ℚ)*11^mass (left P X) := by
    unfold U
    rw [pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow];norm_num
  have bound := bound_gap (X:=X) (Y:=Y) (z:=z) (N:=N) (B:=B)
    (fun q h => ⟨(s.prime q (mem_filter.mp h).1).1.pos,(mem_filter.mp h).2.1⟩)
    cnt (by positivity) dp div nx ny (by rw [cz];exact zhi)
    (by rw [cz];exact zp) (by rw [cz];exact tail)
  have eq : 11^U*D=11^E*(∏ p∈B,clear p) := by
    unfold D
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hU]
  rw [eq] at bound
  have t := bound.trans (Nat.mul_le_mul (overhead d)
    (Nat.mul_le_mul_left _ (waste_le B)))
  rw [←pow_add,←pow_add] at t
  exact ((Nat.pow_le_pow_iff_right (by decide : 1<11)).mp t).trans
    (show 4*(d+1)+(E+(waste B+B.card)) ≤ E+waste B+5*(d+1) by omega)

end
end Growth11

/- Ordered rows, with an extra terminal point at the eleven seed. -/
namespace Growth11
open Finset
noncomputable section

structure Rows (P : Finset ℕ) (b : ℕ) : Prop where
  bounds : ∀ p∈P, 0<p ∧ p<11^b

def row (P : Finset ℕ) (b i : ℕ) : ℕ :=
  if h : i<P.card then P.orderEmbOfFin rfl ⟨i,h⟩ else 11^b

def expensive (F : ℕ →* ℕ) (K : ℕ) (P : Finset ℕ) :=
  P.filter (fun p => K<cost F p)

variable {P : Finset ℕ} {b i n : ℕ}

lemma row_last (P : Finset ℕ) (b : ℕ) : row P b P.card = 11^b := by simp [row]

lemma row_mem (b : ℕ) (h : i<P.card) : row P b i ∈ P := by
  rw [row,dif_pos h]
  exact orderEmbOfFin_mem _ _ _

lemma row_cover (b : ℕ) {p : ℕ} (h : p∈P) : ∃ i<P.card,row P b i=p := by
  have g : p∈Set.range (P.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin];exact h
  obtain ⟨i,hi⟩ := g
  exact ⟨i,i.isLt,by rw [row,dif_pos i.isLt];exact hi⟩

lemma Rows.pos (s : Rows P b) (i : ℕ) : 0<row P b i := by
  by_cases h : i<P.card
  · exact (s.bounds _ (row_mem b h)).1
  rw [row,dif_neg h]
  positivity

lemma Rows.hi (s : Rows P b) (i : ℕ) : row P b i ≤ 11^b := by
  by_cases h : i<P.card
  · exact (s.bounds _ (row_mem b h)).2.le
  rw [row,dif_neg h]

lemma Rows.lt (s : Rows P b) {i j : ℕ} (h : i<j) (hj : j≤P.card) :
    row P b i < row P b j := by
  by_cases u : j<P.card
  · rw [row,dif_pos (h.trans u),row,dif_pos u]
    exact (P.orderEmbOfFin rfl).strictMono (show (⟨i,h.trans u⟩:Fin P.card)<⟨j,u⟩ from h)
  rw [show j=P.card by omega,row_last]
  exact (s.bounds _ (row_mem b (by omega))).2

lemma Rows.le (s : Rows P b) {i j : ℕ} (h : i≤j) (hj : j≤P.card) :
    row P b i ≤ row P b j := by
  rcases h.eq_or_lt with e|e
  · rw [e]
  exact (s.lt e hj).le

lemma Rows.first (s : Rows P b) : left P (row P b 0) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨q,h⟩ := mem_filter.mp hp
  obtain ⟨i,hi,rfl⟩ := row_cover b q
  exact h.not_ge (s.le (Nat.zero_le i) hi.le)

lemma Rows.last (s : Rows P b) : left P (row P b P.card) = P := by
  rw [row_last]
  exact filter_true_of_mem (fun p hp => (s.bounds p hp).2)

lemma Rows.interval (s : Rows P b) (h : i+n≤P.card) :
    block P (row P b i) (row P b (i+n)) = (range n).image (fun j => row P b (i+j)) := by
  ext p
  simp only [block,mem_filter,mem_image,mem_range]
  constructor
  · rintro ⟨hp,lo,hi⟩
    obtain ⟨j,hj,rfl⟩ := row_cover b hp
    have ij : i≤j := by
      by_contra! t
      exact lo.not_gt (s.lt t (by omega))
    have jn : j< i+n := by
      by_contra! t
      exact hi.not_ge (s.le t hj.le)
    exact ⟨j-i,by omega,by rw [Nat.add_sub_of_le ij]⟩
  rintro ⟨j,hj,rfl⟩
  exact ⟨row_mem b (by omega),s.le (by omega) (by omega),s.lt (by omega) h⟩

lemma Rows.distinct (s : Rows P b) (h : i+n≤P.card) :
    Set.InjOn (fun j => row P b (i+j)) (range n) := by
  intro j hj k hk e
  have jn := mem_range.mp hj
  have kn := mem_range.mp hk
  rcases lt_trichotomy j k with t|t|t
  · exact absurd e (s.lt (show i+j< i+k by omega) (by omega)).ne
  · exact t
  exact absurd e.symm (s.lt (show i+k< i+j by omega) (by omega)).ne

lemma Rows.count (s : Rows P b) (h : i+n≤P.card) :
    (block P (row P b i) (row P b (i+n))).card = n := by
  rw [s.interval h,card_image_of_injOn (s.distinct h),card_range]

lemma Rows.sum (s : Rows P b) (h : i+n≤P.card) (f : ℕ→ℚ) :
    ∑ p∈block P (row P b i) (row P b (i+n)), f p =
      ∑ j∈range n, f (row P b (i+j)) := by
  rw [s.interval h,sum_image (s.distinct h)]

end
end Growth11

namespace Growth11
open Finset
noncomputable section

variable {P : Finset ℕ} {b i n X Y : ℕ}

lemma left_mono (P : Finset ℕ) (h : X≤Y) : left P X ⊆ left P Y := by
  intro p hp
  exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.trans_le h⟩

lemma mass_split (P : Finset ℕ) (h : X≤Y) :
    mass (left P Y) = mass (left P X) + mass (block P X Y) := by
  have e : left (left P Y) X = left P X := by
    ext p
    simp only [left,mem_filter]
    exact ⟨fun hp => ⟨hp.1.1,hp.2⟩,fun hp => ⟨⟨hp.1,hp.2.trans_le h⟩,hp.2⟩⟩
  have f : right (left P Y) X = block P X Y := by
    ext p
    simp only [right,left,block,mem_filter]
    tauto
  rw [←e,←f]
  simpa only [mass,left,right,not_lt] using
    (sum_filter_add_sum_filter_not (s:=left P Y) (fun p : ℕ => p<X)
      (fun p => (p+1).factorization 11)).symm

lemma expensive_mono (F : ℕ→*ℕ) (K : ℕ) (P : Finset ℕ) (h : X≤Y) :
    expensive F K (left P X) ⊆ expensive F K (left P Y) := by
  intro p hp
  exact mem_filter.mpr ⟨left_mono P h (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩

lemma inexpensive {F : ℕ→*ℕ} {K : ℕ} (h : X≤Y)
    (e : (expensive F K (left P Y)).card = (expensive F K (left P X)).card) :
    ∀ p∈block P X Y, cost F p ≤ K := by
  have eq := eq_of_subset_of_card_le (expensive_mono F K P h) e.le
  intro p hp
  obtain ⟨mem,lo,hi⟩ := mem_filter.mp hp
  by_contra! bad
  have x : p∈expensive F K (left P Y) := mem_filter.mpr ⟨mem_filter.mpr ⟨mem,hi⟩,bad⟩
  rw [←eq] at x
  exact lo.not_gt (mem_filter.mp (mem_filter.mp x).1).2

def account (D d : ℕ) (P : Finset ℕ) (X : ℕ) : ℕ := mass (left P X)+D*(d+1)

lemma Rows.balance (s : Rows P b) (D d : ℕ) (h : i+n≤P.card) :
    (∑ j∈range n, (val (row P b (i+j)):ℚ)) =
      (account D d P (row P b (i+n)):ℚ)-account D d P (row P b i) := by
  rw [←s.sum h (fun t => (val t:ℚ))]
  unfold account
  rw [mass_split P (s.le (Nat.le_add_right i n) h)]
  unfold mass val
  push_cast
  ring

lemma Rows.unspent (s : Rows P b) (D d : ℕ) (h : i+n≤P.card) :
    (waste (block P (row P b i) (row P b (i+n))):ℚ) =
    (∑ j∈range n, (height (row P b (i+j)):ℚ)) -
      ((account D d P (row P b (i+n)):ℚ)-account D d P (row P b i)) := by
  rw [waste_eq,s.sum h,←s.balance D d h,←s.sum h (fun t => (val t:ℚ)),mass,Nat.cast_sum]
  rfl

lemma Rows.peak (s : Rows P b) (h : i+n≤P.card) (hn : 0<n)
    {V : ℚ} (le : ∀ j<n, (val (row P b (i+j)):ℚ) ≤ V) :
    ∃ E : ℕ, (E:ℚ)≤V ∧ ∀ p∈block P (row P b i) (row P b (i+n)), val p≤E := by
  let B := block P (row P b i) (row P b (i+n))
  have mem : B.Nonempty := card_pos.mp (by unfold B;rw [s.count h];exact hn)
  obtain ⟨p,hp,peak⟩ := exists_max_image B val mem
  refine ⟨val p,?_,peak⟩
  unfold B at hp
  rw [s.interval h] at hp
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
  exact le j (mem_range.mp hj)

end
end Growth11

namespace Growth11
open Finset
noncomputable section

def precision (L : ℕ) : ℕ := 100000*(L+3)^2
def reserve (L C : ℕ) : ℕ := C+6*precision L

lemma precision_pos (L : ℕ) : 0 < precision L := by unfold precision;positivity
lemma reserve_pos (L C : ℕ) : 0 < reserve L C := by
  unfold reserve
  have := precision_pos L
  omega

lemma dust_mul (L : ℕ) (x : ℚ) : (precision L:ℚ)*dust L x = x := by
  unfold precision
  push_cast
  exact dust_eq L x

lemma dust_budget (L C d : ℕ) (P : Finset ℕ) (X : ℕ) :
    5*((d:ℚ)+1) ≤ dust L (account (reserve L C) d P X) := by
  apply le_of_mul_le_mul_left _ (by exact_mod_cast precision_pos L : (0:ℚ)<precision L)
  rw [dust_mul]
  unfold account reserve
  push_cast
  have a := Nat.cast_nonneg (α:=ℚ) (mass (left P X))
  have g := Nat.cast_nonneg (α:=ℚ) C
  have q := Nat.cast_nonneg (α:=ℚ) (precision L)
  have u := Nat.cast_nonneg (α:=ℚ) d
  linarith only [a,g,q,mul_nonneg g u,mul_nonneg q u]

lemma reserve_account (L C d : ℕ) (P : Finset ℕ) (X : ℕ) :
    (mass (left P X)+C*(d+1))+1 ≤ account (reserve L C) d P X := by
  unfold account reserve
  have pp := precision_pos L
  rw [add_mul,←add_assoc]
  exact Nat.add_le_add_left (Nat.mul_pos (by omega) (Nat.succ_pos d)) _

lemma height_cut {Y t w : ℕ} (h : 0<Y) (g : Y^t ≤ 11^((t+1)*w)) :
    t*height Y ≤ (t+1)*(w+1) := by
  have lo : 11^(t*height Y) ≤ (11*Y)^t := by
    rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left ((height_le h).trans (by omega)) _
  rw [mul_pow] at lo
  have le := lo.trans (Nat.mul_le_mul_left _ g)
  rw [← pow_add] at le
  have b := (Nat.pow_le_pow_iff_right (by decide : 1<11)).mp le
  rw [mul_add,mul_one]
  omega

lemma dust_height {L w u z : ℕ} (h : precision L*z ≤ (precision L+1)*(w+1)) (l : w+1≤u) :
    (z:ℚ) ≤ (u:ℚ) + dust L u := by
  have le : (precision L:ℚ)*z ≤ ((precision L:ℚ)+1)*u :=
    by exact_mod_cast h.trans (Nat.mul_le_mul_left _ l)
  apply le_of_mul_le_mul_left _ (by exact_mod_cast precision_pos L : (0:ℚ)<precision L)
  rw [mul_add,dust_mul]
  linarith only [le]

variable {P : Finset ℕ} {d b j K L C : ℕ} {F : ℕ→*ℕ}
lemma Setup.jle (s : Setup P d b (11^j)) : j≤d+1 :=
  (Nat.pow_le_pow_iff_right (by decide : 1<11)).mp
    (s.hi.trans (Nat.pow_le_pow_left (by decide) _))

lemma Setup.first_at (s : Setup P d b (11^j)) (r : Rows P b)
    (L C i n : ℕ) (h : i+n≤P.card) (hn : 0<n) (V : ℚ)
    (le : ∀ t<n, (val (row P b (i+t)):ℚ) ≤ V) :
    min (2*(height (row P b i):ℚ)) (height (row P b (i+n))) ≤
      max (account (reserve L C) d P (row P b i):ℚ) V +
      ((∑ t∈range n, (height (row P b (i+t)):ℚ)) -
        ((account (reserve L C) d P (row P b (i+n)):ℚ)-account (reserve L C) d P (row P b i)))
      + dust L (account (reserve L C) d P (row P b i)) := by
  obtain ⟨E,ev,top⟩ := r.peak h hn le
  have a : j+mass (left P (row P b i)) ≤ account (reserve L C) d P (row P b i) := by
    have k := reserve_pos L C
    have u := Nat.le_mul_of_pos_left (d+1) k
    have := s.jle
    unfold account
    omega
  let u := account (reserve L C) d P (row P b i)
  have cut := s.first_cut (r.pos i) (r.le (Nat.le_add_right i n) h) (r.hi (i+n))
    (a.trans (le_max_left u E)) (fun p hp => (top p hp).trans (le_max_right u E))
  rw [←r.unspent _ _ h]
  have z := Nat.cast_le (α:=ℚ) |>.mpr cut
  push_cast at z
  exact z.trans (add_le_add
    (add_le_add_left (max_le_max (le_refl _) ev) _) (dust_budget L C d P _))

end
end Growth11

namespace Growth11
open Finset
noncomputable section

variable {P : Finset ℕ} {d b j K L C : ℕ} {F : ℕ→*ℕ}

def readRows (s : Setup P d b (11^j)) (r : Rows P b)
    (h : localBound K L (precision L) C d b P F) : Schedule P.card L where
  U i := account (reserve L C) d P (row P b i)
  s i := height (row P b i)
  v i := val (row P b i)
  R i := (expensive F K (left P (row P b i))).card
  pos i _ := by
    have := reserve_pos L C
    unfold account
    positivity
  ordered i k ik ks := card_le_card (expensive_mono F K P (r.le ik ks))
  paid i _ := by exact_mod_cast val_le (row P b i)
  sum i n stop := r.balance _ _ stop
  cut i n stop cap cheap := by
    have l := r.le (Nat.le_add_right i n) stop.le
    have hi := r.hi (i+n)
    have h1 := h _ _ l hi ((r.count stop.le).le.trans cap.le) (inexpensive l cheap)
    exact dust_height (height_cut (r.pos _) h1) (reserve_account L C d P _)
  first i n stop np V le := s.first_at r L C i n stop np V le

def ledger (K L D d b : ℕ) (P : Finset ℕ) (F : ℕ→*ℕ) : Prop :=
  ∃ q : ℕ, q ≤ d/L + (expensive F K P).card + 1 ∧
    (b:ℚ) ≤ ((L:ℚ)+2)^q * (D*(d+1)) ∧
    (b:ℚ)^2 * 2^d ≤ ((L:ℚ)+2)^2 * (D*(d+1))^2 * rate^d * 2^q

theorem Setup.records (s : Setup P d b (11^j)) (r : Rows P b)
    (cnt : P.card ≤ d) (sum : b=j+mass P)
    (hL : 1≤L) (h : localBound K L (precision L) C d b P F) :
    ledger K L (reserve L C) d b P F := by
  let p := readRows s r h
  obtain ⟨q,t,w,e⟩ := p.total hL
  have Rm : p.R P.card = (expensive F K P).card := by
    change (expensive F K (left P (row P b P.card))).card=_
    rw [r.last]
  have init : p.U 0 = ((reserve L C):ℚ)*(d+1) := by
    change (account (reserve L C) d P (row P b 0):ℚ)=_
    simp [account,r.first,mass]
  have fin : (b:ℚ) ≤ p.U P.card := by
    change (b:ℚ) ≤ (account (reserve L C) d P (row P b P.card):ℚ)
    unfold account
    rw [r.last]
    have o := s.jle
    have g := Nat.le_mul_of_pos_left (d+1) (reserve_pos L C)
    exact_mod_cast (show b ≤ mass P+reserve L C*(d+1) by omega)
  rw [Rm] at t
  rw [init] at w e
  refine ⟨q,t.trans (Nat.add_le_add_right ?_ _),fin.trans w,?_⟩
  · exact Nat.add_le_add_right (Nat.div_le_div_right cnt) _
  have pr := rate_pos
  have m : (b:ℚ)^2 * 2^P.card ≤ p.U P.card ^2 * 2^P.card :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) fin _) (by positivity)
  have g := mul_le_mul (m.trans e)
    (pow_le_pow_left₀ (by norm_num) rate_ge (d-P.card)) (by positivity) (le_trans (by positivity) (m.trans e))
  rw [mul_assoc,←pow_add,Nat.add_sub_of_le cnt] at g
  rw [mul_right_comm _ ((2:ℚ)^q),mul_assoc _ (rate^P.card),←pow_add,Nat.add_sub_of_le cnt] at g
  exact g

theorem uniformLedger (K L : ℕ) (hL : 1≤L) :
    ∃ D : ℕ, 0<D ∧ ∀ (d b j : ℕ) (P : Finset ℕ) (F : ℕ→*ℕ),
      Setup P d b (11^j) → Rows P b → P.card ≤ d → b=j+mass P → Valid F →
      ledger K L D d b P F := by
  obtain ⟨C,c⟩ := window K L (precision L)
  exact ⟨reserve L C,reserve_pos L C,fun d b j P F s r sz sm f =>
    s.records r sz sm hL (c d b (11^j) P F s f)⟩

end
end Growth11

/- Reuse our earlier signed digit gap and additive tree visit lemmas. -/
namespace SeedOwnership1052
open Finset
private theorem small_factor {p q : ℕ} (hp : p.Prime) (p2 : p ≠ 2)
    (hq : q ∈ (p+1).primeFactorsList) : q < p := by
  have qp := Nat.prime_of_mem_primeFactorsList hq
  have qd := Nat.dvd_of_mem_primeFactorsList hq
  have qle := Nat.le_of_dvd (Nat.succ_pos p) qd
  have non : q ≠ p+1 := by
    intro h
    have e := hp.eq_two_or_odd.resolve_left p2
    have := qp.eq_two_or_odd
    have := hp.two_le
    omega
  have qp' : q ≠ p := by
    intro h
    subst q
    have one : p ∣ 1 := by simpa using (Nat.dvd_add_right (dvd_refl p)).mp qd
    exact hp.not_dvd_one one
  omega

private def baseWeight (p : ℕ) : ℕ :=
  if _h : p.Prime ∧ p ≠ 2 ∧ p ≠ 11 then
    ((p+1).primeFactorsList.attach.map (fun q => baseWeight q.val)).prod
  else p
termination_by p
decreasing_by exact small_factor _h.1 _h.2.1 q.property

private def weight (n : ℕ) : ℕ :=
  if n = 0 then 0 else (n.primeFactorsList.map baseWeight).prod

private theorem weight_prime {p : ℕ} (hp : p.Prime) : weight p = baseWeight p := by
  simp [weight,hp.ne_zero,Nat.primeFactorsList_prime hp]

private theorem weight_mul (a b : ℕ) : weight (a*b) = weight a * weight b := by
  rcases eq_or_ne a 0 with rfl|ha
  · simp [weight]
  rcases eq_or_ne b 0 with rfl|hb
  · simp [weight]
  simp only [weight, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
  simpa using ((Nat.perm_primeFactorsList_mul ha hb).map baseWeight).prod_eq

def W : ℕ →* ℕ where
  toFun := weight
  map_one' := by simp [weight]
  map_mul' := weight_mul

private theorem ordinary {p : ℕ} (h : p.Prime) (h2 : p≠2) (h11 : p≠11) : W p = W (p+1) := by
  change weight p = weight (p+1)
  rw [weight_prime h]
  conv_lhs => rw [baseWeight]
  simp [h,h2,h11,weight]

private theorem weight2 : W 2 = 2 := by
  change weight 2 = 2
  rw [weight_prime Nat.prime_two]
  conv_lhs => rw [baseWeight]
  simp

private theorem weight11 : W 11 = 11 := by
  change weight 11 = 11
  rw [weight_prime (by decide)]
  conv_lhs => rw [baseWeight]
  simp

theorem prime_weight {p:ℕ} (pr:p.Prime) (p2:p≠2) (p11:p≠11):W p=W (p+1):=ordinary pr p2 p11
theorem two_weight:W 2=2:=weight2
theorem eleven_weight:W 11=11:=weight11

theorem weight_ge {n : ℕ} (hn : n ≠ 0) : n ≤ W n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n=1
    · simp [one]
    by_cases pr : n.Prime
    · by_cases two : n = 2
      · simp [two,two_weight]
      by_cases eleven : n = 11
      · simp [eleven,eleven_weight]
      have odd := Nat.odd_iff.mp (pr.odd_of_ne_two two)
      let k := (n+1)/2
      have eq : n+1=2*k := by unfold k;omega
      rw [prime_weight pr two eleven,eq,map_mul,two_weight]
      have := ih k (by unfold k;omega) (by unfold k;omega)
      omega
    obtain ⟨x,y,xs,ys,xy⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp pr
    have xp : x≠0 := by intro z;rw [z,zero_mul] at xy;omega
    have yp : y≠0 := by intro z;rw [z,mul_zero] at xy;omega
    rw [←xy,map_mul]
    exact Nat.mul_le_mul (ih x xs xp) (ih y ys yp)

end SeedOwnership1052

namespace SeedOwnership1052

theorem determined (F : ℕ →* ℕ) (f2 : F 2 = 2) (f11 : F 11 = 11)
    (rule : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → F p = F (p+1))
    {x : ℕ} (hx : x ≠ 0) : F x = W x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases one : x=1
    · simp [one]
    by_cases pr : x.Prime
    · by_cases two : x = 2
      · simp [two,two_weight,f2]
      by_cases eleven : x = 11
      · simp [eleven,eleven_weight,f11]
      have odd := Nat.odd_iff.mp (pr.odd_of_ne_two two)
      let k := (x+1)/2
      have eq : x+1=2*k := by unfold k;omega
      rw [rule x pr two eleven,prime_weight pr two eleven,eq,map_mul,map_mul,f2,two_weight,
        ih k (by unfold k;omega) (by unfold k;omega)]
    obtain ⟨y,z,ys,zs,yz⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp pr
    have yp : y≠0 := by intro q;rw [q,zero_mul] at yz;omega
    have zp : z≠0 := by intro q;rw [q,mul_zero] at yz;omega
    rw [←yz,map_mul,map_mul,ih y ys yp,ih z zs zp]

end SeedOwnership1052

namespace ThresholdRepresentative
open Finset SeedOwnership1052

noncomputable def dyads (n:ℕ):ℕ:=(W n).factorization 2

theorem dyads_mul {x y:ℕ} (xp:0<x) (yp:0<y):dyads (x*y)=dyads x+dyads y:=by
  dsimp [dyads]
  rw [map_mul,Nat.factorization_mul (xp.trans_le (weight_ge xp.ne')).ne' (yp.trans_le (weight_ge yp.ne')).ne']
  rfl

theorem step_dyads {p k:ℕ} (pr:p.Prime) (n2:p≠2) (n11:p≠11)
    (form:p+1=2*k) (kp:0<k):dyads p=1+dyads k:=by
  change (W p).factorization 2=_
  rw [prime_weight pr n2 n11,form]
  exact (dyads_mul (by decide : 0<2) kp).trans (by rw [dyads,two_weight,Nat.Prime.factorization_self Nat.prime_two])

end ThresholdRepresentative

namespace ElevenSparseDigits
open ThresholdRepresentative SeedOwnership1052

abbrev Digit := Bool × ℕ
def value (d:Digit):ℤ := if d.1 then -(11:ℤ)^d.2 else (11:ℤ)^d.2
def total (l:List Digit):ℤ := (l.map value).sum
private def combine (d e:Digit):Digit := (d.1 != e.1,d.2+e.2)

private theorem val_combine (d e:Digit):value (combine d e)=value d*value e:=by
  rcases d with ⟨s,i⟩;rcases e with ⟨t,j⟩
  cases s <;> cases t <;> simp [value,combine,pow_add]

private theorem append (l h:List Digit):total (l++h)=total l+total h:=by simp [total]

private theorem scalar (d:Digit) (l:List Digit):total (l.map (combine d))=value d*total l:=by
  induction l with
  | nil=>simp [total]
  | cons e l ih=>
    change value (combine d e)+total (l.map (combine d))=value d*(value e+total l)
    rw [val_combine,ih,mul_add]

private theorem product (l h:List Digit):
    let out:=l.flatMap fun d=>h.map (combine d)
    total out=total l*total h ∧ out.length=l.length*h.length:=by
  induction l with
  | nil=>simp [total]
  | cons d l ih=>
    constructor
    · simp only [List.flatMap_cons,append,scalar,ih.1]
      change value d*total h+total l*total h=(value d+total l)*total h
      ring
    · simp [ih.2,Nat.add_mul,Nat.add_comm]

end ElevenSparseDigits

namespace SupportGap
open Finset SeedOwnership1052 ThresholdRepresentative ElevenSparseDigits
open scoped Pointwise

private def row (p : ℕ) : Finset ℕ :=
  if h : p.Prime ∧ p ≠ 2 ∧ p ≠ 11 then
    insert 0 (((p+1).primeFactorsList.attach.map (fun q => row q.val)).sum)
  else {if p=11 then 1 else 0}
termination_by p
decreasing_by exact SeedOwnership1052.small_factor h.1 h.2.1 q.property

def S (x : ℕ) : Finset ℕ := (x.primeFactorsList.map row).sum

theorem one : S 1 = {0} := by
  rw [S,Nat.primeFactorsList_one,List.map_nil,List.sum_nil]
  rfl

theorem prime {p : ℕ} (pr : p.Prime) : S p = row p := by
  simp [S,Nat.primeFactorsList_prime pr]

theorem two : S 2 = {0} := by
  rw [prime Nat.prime_two]
  conv_lhs => rw [row]
  simp

theorem eleven : S 11 = {1} := by
  rw [prime (by decide)]
  conv_lhs => rw [row]
  simp

theorem mul {x y : ℕ} (xp : 0<x) (yp : 0<y) : S (x*y)=S x + S y := by
  simpa [S] using ((Nat.perm_primeFactorsList_mul xp.ne' yp.ne').map row).sum_eq

theorem step {p : ℕ} (pr : p.Prime) (n2 : p≠2) (n11 : p≠11) :
    S p = insert 0 (S (p+1)) := by
  rw [prime pr]
  conv_lhs => rw [row]
  simp [S,pr,n2,n11]

theorem part {p k : ℕ} (pr : p.Prime) (n2 : p≠2) (n11 : p≠11)
    (eq : p+1=2*k) (kp : 0<k) : S p = insert 0 (S k) := by
  rw [step pr n2 n11,eq,mul (by decide : 0<2) kp,two]
  change insert 0 (0 + S k) = _
  rw [zero_add]

theorem zero (x : ℕ) (xp : 0<x) : 0 ∈ S x ↔ ¬11 ∣ x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases xo : x=1
    · subst x
      rw [one];decide
    by_cases pr : x.Prime
    · by_cases el : x=11
      · subst x
        rw [eleven];decide
      have no : ¬11 ∣ x := fun h => el ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) pr).mp h).symm
      by_cases tx : x=2
      · subst x
        rw [two];decide
      simp [step pr tx el,no]
    obtain ⟨u,v,ul,vl,uv⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp pr
    have up : 0<u := Nat.pos_of_mul_pos_right (uv.symm ▸ xp)
    have vp : 0<v := Nat.pos_of_mul_pos_left (uv.symm ▸ xp)
    rw [←uv,mul up vp,Finset.mem_add,(show Nat.Prime 11 by decide).dvd_mul]
    constructor
    · rintro ⟨a,ha,b,hb,e⟩
      obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp e
      exact not_or.mpr ⟨(ih _ ul up).mp ha,(ih _ vl vp).mp hb⟩
    · intro no
      exact ⟨0,(ih _ ul up).mpr (not_or.mp no).1,0,(ih _ vl vp).mpr (not_or.mp no).2,rfl⟩

theorem representation (x:ℕ) (xp:0<x) :
    ∃ l : List Digit, total l=x ∧ l.length≤3^(dyads x) ∧ ∀ a ∈ l, a.2 ∈ S x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases xo:x=1
    · subst x;exact ⟨[(false,0)],by decide,by simp [dyads],by simp [one]⟩
    by_cases pp:x.Prime
    · by_cases tx:x=2
      · subst x
        exact ⟨[(false,0),(false,0)],by decide,
          by simp [dyads,two_weight,Nat.prime_two.factorization_self],by simp [two]⟩
      by_cases el:x=11
      · subst x
        exact ⟨[(false,1)],by decide,
          by simp [dyads,eleven_weight,(show Nat.Prime 11 by decide).factorization],by simp [eleven]⟩
      let k:=(x+1)/2
      have odd:=Nat.odd_iff.mp (pp.odd_of_ne_two tx)
      have eq:x+1=2*k:=by dsimp [k];omega
      have kp:0<k:=by omega
      obtain ⟨l,ev,al,sup⟩:=ih k (by dsimp [k];omega) kp
      refine ⟨(true,0)::(l++l),?_,?_,?_⟩
      · change -1+total (l++l)=x
        rw [ElevenSparseDigits.append,ev];omega
      · rw [List.length_cons,List.length_append,ThresholdRepresentative.step_dyads pp tx el eq kp,pow_add,pow_one]
        have pos:0<3^(dyads k):=by positivity
        omega
      · intro a am
        rw [part pp tx el eq kp]
        rcases List.mem_cons.mp am with rfl|rest
        · exact mem_insert_self _ _
        exact mem_insert_of_mem (sup a ((List.mem_append.mp rest).elim id id))
    · obtain ⟨u,v,ul,vl,uv⟩:=(Nat.not_prime_iff_exists_mul_eq (by omega)).mp pp
      have up:0<u:=Nat.pos_of_mul_pos_right (uv.symm ▸ xp)
      have vp:0<v:=Nat.pos_of_mul_pos_left (uv.symm ▸ xp)
      obtain ⟨l,le,lc,ls⟩:=ih u ul up
      obtain ⟨h,he,hc,hs⟩:=ih v vl vp
      refine ⟨l.flatMap (fun d=>h.map (ElevenSparseDigits.combine d)),?_,?_,?_⟩
      · rw [(ElevenSparseDigits.product l h).1,le,he,←Nat.cast_mul,uv]
      · rw [(ElevenSparseDigits.product l h).2,←uv,dyads_mul up vp,pow_add]
        exact Nat.mul_le_mul lc hc
      · intro a am
        obtain ⟨d,dl,dm⟩ := List.mem_flatMap.mp am
        obtain ⟨f,fh,rfl⟩ := List.mem_map.mp dm
        rw [←uv,mul up vp,Finset.mem_add]
        exact ⟨d.2,ls d dl,f.2,hs f fh,rfl⟩

end SupportGap

namespace SupportGap
open Finset SeedOwnership1052 ThresholdRepresentative ElevenSparseDigits

private theorem below (l : List Digit) (u t : ℕ)
    (head : ∀ a ∈ l, a.2<t → a.2≤u) :
    ∃ z : ℤ, (11:ℤ)^t ∣ total l - z ∧ |z| ≤ (l.length:ℤ)*11^u := by
  induction l with
  | nil => exact ⟨0,by simp [total],by simp⟩
  | cons a l ih =>
    obtain ⟨z,dv,mag⟩ := ih (fun b bm => head b (List.mem_cons_of_mem _ bm))
    have len : ((a::l).length:ℤ)*11^u=(l.length:ℤ)*11^u+11^u := by
      simp [add_mul]
    rw [len]
    change ∃ w : ℤ, (11:ℤ)^t ∣ value a+total l-w ∧ _
    by_cases lt : a.2<t
    · refine ⟨value a+z,by simpa only [add_sub_add_left_eq_sub] using dv,?_⟩
      have cost : |value a| ≤ (11:ℤ)^u := by
        have bound : (11:ℤ)^a.2 ≤ 11^u :=
          pow_le_pow_right₀ (by decide) (head a (List.mem_cons_self ..) lt)
        unfold value
        split_ifs <;> simpa [abs_of_nonneg (show (0:ℤ)≤11^a.2 by positivity)] using bound
      exact (abs_add_le _ _).trans ((add_le_add cost mag).trans_eq (add_comm _ _))
    · have high : (11:ℤ)^t ∣ value a := by
        have bound := pow_dvd_pow (11:ℤ) (le_of_not_gt lt)
        unfold value
        split_ifs
        · exact dvd_neg.mpr bound
        · exact bound
      exact ⟨z,by rw [add_sub_assoc];exact dvd_add high dv,
        mag.trans (le_add_of_nonneg_right (by positivity))⟩

private theorem half_bound {t d u : ℕ} (ut : u<t) (mag : 11^t ≤ 1+2*3^d*11^u) :
    2*(t-u) ≤ d := by
  have cap : 11^(t-u) ≤ 3^(d+1) := by
    by_contra! big
    have bad := Nat.mul_lt_mul_of_pos_right big (show 0<11^u by positivity)
    rw [←pow_add,Nat.sub_add_cancel ut.le,pow_succ 3 d] at bad
    nlinarith only [mag,bad,show 0<3^d*11^u by positivity]
  have sq := Nat.pow_le_pow_left cap 2
  rw [←pow_mul,show (t-u)*2 = 2*(t-u) by omega,←pow_mul,mul_comm (d+1),pow_mul 3 2 (d+1)] at sq
  have strict : (3^2:ℕ)^(d+1)<11^(d+1) := Nat.pow_lt_pow_left (by decide) (Nat.succ_ne_zero d)
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<11)).mp (sq.trans_lt strict)
  omega

private theorem gap {e X t : ℕ} (xp : 0<X) (eq : 2*X=11^e+1) (tp : 0<t) (te : t≤e) :
    ∃ u ∈ S X, u<t ∧ 11^t ≤ 1+2*3^(dyads X)*11^u ∧ 2*(t-u) ≤ dyads X := by
  have no : ¬11 ∣ X := by
    intro dv
    have div := dv.trans (dvd_mul_left X 2)
    rw [eq] at div
    have : 11 ∣ 1 := (Nat.dvd_add_right (dvd_pow_self _ (by omega : e≠0))).mp div
    omega
  let B := (S X).filter (· < t)
  have nz : B.Nonempty := ⟨0,mem_filter.mpr ⟨(zero X xp).mpr no,tp⟩⟩
  let u := B.max' nz
  have um := mem_filter.mp (show u ∈ B from B.max'_mem nz)
  obtain ⟨l,ev,len,supp⟩ := representation X xp
  obtain ⟨z,dv,mag⟩ := below l u t
    (fun a am at' => le_max' B _ (mem_filter.mpr ⟨supp a am,at'⟩))
  have full : (11:ℤ)^t ∣ 2*z-1 := by
    have rel : 2*total l=11^e+1 := by rw [ev];exact_mod_cast eq
    rw [show 2*z-1=(11:ℤ)^e-2*(total l-z) by linarith]
    exact dvd_sub (pow_dvd_pow _ te) (dvd_mul_of_dvd_right dv _)
  have lim := Int.le_of_dvd (abs_pos.mpr (show 2*z-1≠0 by omega)) ((dvd_abs _ _).mpr full)
  have ab := abs_sub_le (2*z) 0 1
  rw [sub_zero,zero_sub,abs_neg,abs_one,abs_mul,show |(2:ℤ)|=2 by decide] at ab
  have cap : 11^t ≤ 1+2*3^(dyads X)*11^u := by
    have bound : (l.length:ℤ)*11^u ≤ 3^(dyads X)*11^u :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast len) (by positivity)
    zify
    linarith
  exact ⟨u,um.1,um.2,cap,half_bound um.2 cap⟩

private theorem count {e d : ℕ} {T : Finset ℕ}
    (give : ∀ t : ℕ, 0<t → t≤e → ∃ u ∈ T, u<t ∧ 2*(t-u)≤d) :
    2*e≤d*T.card := by
  have sub : Ioc 0 e ⊆ T.biUnion (fun u => Ioc u (u+d/2)) := by
    intro t tm
    obtain ⟨tl,tr⟩ := mem_Ioc.mp tm
    obtain ⟨u,um,ut,r⟩ := give t tl tr
    exact mem_biUnion.mpr ⟨u,um,mem_Ioc.mpr ⟨ut,by omega⟩⟩
  have cost := (card_le_card sub).trans card_biUnion_le
  simp only [Nat.card_Ioc,Nat.sub_zero,Nat.add_sub_cancel_left,sum_const,smul_eq_mul] at cost
  calc
    2*e ≤ 2*(T.card*(d/2)) := Nat.mul_le_mul_left _ cost
    _ = (2*(d/2))*T.card := by ring
    _ ≤ d*T.card := Nat.mul_le_mul_right _ (by omega)

theorem card_lower {b X : ℕ} (xp : 0<X) (eq : 2*X=11^b+1) :
    2*b ≤ dyads X*(S X).card := by
  apply count
  intro t tp tb
  obtain ⟨u,um,ut,_,h⟩ := gap xp eq tp tb
  exact ⟨u,um,ut,h⟩

end SupportGap
namespace PureSums
open Finset SeedOwnership1052 ThresholdRepresentative
open scoped Pointwise

section
variable {G : Type} [AddCancelCommMonoid G] (f : ℕ → G)

private noncomputable def row (p : ℕ) : G :=
  if _h : p.Prime ∧ p ≠ 2 ∧ p ≠ 11 then
    f p + ((p+1).primeFactorsList.attach.map (fun q => row q.val)).sum
  else 0
termination_by p
decreasing_by exact SeedOwnership1052.small_factor _h.1 _h.2.1 q.property

noncomputable def cost (x : ℕ) := (x.primeFactorsList.map (row f)).sum

private theorem single {p : ℕ} (pr : p.Prime) : cost f p = row f p := by
  simp [cost,Nat.primeFactorsList_prime pr]

theorem two : cost f 2 = 0 := by
  rw [single f Nat.prime_two]
  conv_lhs => rw [row]
  simp

theorem eleven : cost f 11 = 0 := by
  rw [single f (by decide)]
  conv_lhs => rw [row]
  simp

theorem step {p : ℕ} (pr : p.Prime) (n2 : p≠2) (n11 : p≠11) :
    cost f p = f p + cost f (p+1) := by
  rw [single f pr]
  conv_lhs => rw [row]
  simp [cost,pr,n2,n11]

theorem mul {x y : ℕ} (xp : 0<x) (yp : 0<y) : cost f (x*y)=cost f x+cost f y := by
  simpa [cost] using ((Nat.perm_primeFactorsList_mul xp.ne' yp.ne').map (row f)).sum_eq

theorem powers {x : ℕ} (xp : 0<x) (h : cost f x = 0) (m : ℕ) : cost f (x^m)=0 := by
  induction m with
  | zero => simp [cost]
  | succ m ih => rw [pow_succ,mul f (pow_pos xp _) xp,h,ih,zero_add]

theorem cost_prod (P : Finset ℕ) (g : ℕ → ℕ) (pos : ∀ p ∈ P, 0<g p) :
    cost f (∏ p ∈ P, g p) = ∑ p ∈ P, cost f (g p) := by
  induction P using Finset.induction_on with
  | empty => simp [cost]
  | insert p P pm ih =>
    have ok : ∀ q ∈ P, 0<g q := fun q qm => pos _ (mem_insert_of_mem qm)
    rw [prod_insert pm,sum_insert pm,mul f (pos p (mem_insert_self _ _)) (prod_pos ok),ih ok]

end
end PureSums

namespace Growth11
open Finset ThresholdRepresentative SeedOwnership1052
open scoped Pointwise
noncomputable section

def toll (K x : ℕ) := if K < dyads x then 1 else 0
def visits (K : ℕ) := PureSums.cost (toll K)

lemma visit_prime {p k : ℕ} (K : ℕ) (pr : p.Prime) (tx : p≠2) (el : p≠11)
    (eq : p+1=2*k) (kp : 0<k) :
    visits K p = (if K < 1+dyads k then 1 else 0) + visits K k := by
  unfold visits
  rw [PureSums.step _ pr tx el,eq,PureSums.mul _ (by decide) kp,PureSums.two,zero_add]
  unfold toll
  rw [step_dyads pr tx el eq kp]

lemma visit_step {α : ℚ} {K c r m : ℕ}
    (ha : 1≤α) (hk : 1≤(α-1)*α^K)
    (hr : r≤c) (ih : (m:ℚ)*2^r ≤ (2*α)^c) :
    ((m:ℚ)+1)*2^((if K<1+c then 1 else 0)+r) ≤ (2*α)^(1+c) := by
  have pos : 0<α := zero_lt_one.trans_le ha
  have rc : (2:ℚ)^r ≤ 2^c := pow_le_pow_right₀ (by norm_num) hr
  rw [pow_add (2*α),pow_one]
  split_ifs with h
  · have ev : 1≤ (α-1)*α^c := hk.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ha (by omega)) (sub_nonneg.mpr ha))
    have g : (2:ℚ)^r ≤ (α-1)*(2*α)^c := by
      rw [mul_pow,mul_left_comm]
      exact rc.trans (le_mul_of_one_le_right (by positivity) ev)
    rw [pow_add,pow_one]
    linarith only [g,ih]
  · have g : (2:ℚ)^r ≤ (2*α)^c := rc.trans (pow_le_pow_left₀ (by norm_num) (by linarith) c)
    rw [zero_add]
    linarith only [g,ih,mul_le_mul_of_nonneg_right ha (show 0≤(2*α)^c by positivity)]

lemma visit_support {α : ℚ} {K : ℕ} (ha : 1≤α) (hk : 1≤(α-1)*α^K) (x : ℕ) (xp : 0<x) :
    visits K x ≤ dyads x ∧
    ((SupportGap.S x).card:ℚ)*2^visits K x ≤ (2*α)^dyads x := by
  have pa : 0<α := zero_lt_one.trans_le ha
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases one : x=1
    · subst x
      simp [visits,PureSums.cost,dyads,SupportGap.one]
    by_cases pr : x.Prime
    · by_cases tx : x=2
      · subst x
        simp only [visits,PureSums.two,dyads,two_weight,Nat.prime_two.factorization_self,
          SupportGap.two,card_singleton,Nat.cast_one,pow_zero,pow_one,one_mul]
        exact ⟨by omega,by linarith⟩
      by_cases el : x=11
      · subst x
        simp [visits,PureSums.eleven,SupportGap.eleven,dyads,eleven_weight,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2:ℕ)∣11)]
      let k := (x+1)/2
      have odd := Nat.odd_iff.mp (pr.odd_of_ne_two tx)
      have eq : x+1=2*k := by unfold k;omega
      have kp : 0<k := by omega
      obtain ⟨hr,hi⟩ := ih k (by unfold k;omega) kp
      rw [visit_prime K pr tx el eq kp,SupportGap.part pr tx el eq kp,step_dyads pr tx el eq kp]
      refine ⟨by split_ifs <;> omega,?_⟩
      have sz : ((insert 0 (SupportGap.S k)).card:ℚ) ≤ ((SupportGap.S k).card:ℚ)+1 := by
        exact_mod_cast card_insert_le 0 (SupportGap.S k)
      exact (mul_le_mul_of_nonneg_right sz (by positivity)).trans (visit_step ha hk hr hi)
    obtain ⟨u,v,ul,vl,uv⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp pr
    have up : 0<u := Nat.pos_of_mul_pos_right (uv.symm ▸ xp)
    have vp : 0<v := Nat.pos_of_mul_pos_left (uv.symm ▸ xp)
    obtain ⟨ru,hu⟩ := ih u ul up
    obtain ⟨rv,hv⟩ := ih v vl vp
    have add : visits K (u*v)=visits K u+visits K v := PureSums.mul _ up vp
    rw [←uv,add,SupportGap.mul up vp,dyads_mul up vp,pow_add,pow_add]
    refine ⟨Nat.add_le_add ru rv,?_⟩
    have t : (((SupportGap.S u+SupportGap.S v).card):ℚ) ≤
        ((SupportGap.S u).card:ℚ)*(SupportGap.S v).card := by exact_mod_cast card_add_le
    calc
      _ ≤ ((SupportGap.S u).card:ℚ)*(SupportGap.S v).card*(2^visits K u*2^visits K v) :=
        mul_le_mul_of_nonneg_right t (by positivity)
      _ = ((SupportGap.S u).card*2^visits K u)*((SupportGap.S v).card*2^visits K v:ℚ) := by ring
      _ ≤ _ := mul_le_mul hu hv (by positivity) (by positivity)

end
end Growth11

namespace Growth11
open Finset
noncomputable section

def Ordinary (P : Finset ℕ) : Prop := ∀ p∈P,p.Prime ∧ p≠2 ∧ p≠11

def source (b : ℕ) (Q : Finset ℕ) : ℕ := (11^b+1)*num Q
def feed (b : ℕ) (P Q : Finset ℕ) : Finset ℕ := P.filter (fun p => p∣source b Q)

variable {P Q A B : Finset ℕ} {a b p : ℕ}

lemma source_pos (b : ℕ) (Q : Finset ℕ) : 0<source b Q :=
  Nat.mul_pos (Nat.succ_pos _) (num_pos Q)

lemma source_dvd (b : ℕ) (h : A⊆B) : source b A ∣ source b B :=
  mul_dvd_mul (dvd_refl _) (prod_dvd_prod_of_subset _ _ _ h)

lemma feed_mono (b : ℕ) (P : Finset ℕ) (h : A⊆B) : feed b P A ⊆ feed b P B := by
  intro p hp
  obtain ⟨mem,dv⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem,dv.trans (source_dvd b h)⟩

lemma Ordinary.small (o : Ordinary P) (b : ℕ) :
    feed b P (left P (11^b)) ⊆ left P (11^b) := by
  intro p hp
  obtain ⟨mem,dv⟩ := mem_filter.mp hp
  obtain ⟨pr,tx,el⟩ := o p mem
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two tx)
  have oddB := Nat.odd_iff.mp (show Odd ((11:ℕ)^b) from (by decide : Odd (11:ℕ)).pow)
  refine mem_filter.mpr ⟨mem,?_⟩
  rcases pr.dvd_mul.mp dv with l|l
  · have bound := Nat.le_of_dvd (Nat.succ_pos _) l
    have ne : p ≠ 11^b := fun eq => el
      ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 11)).mp
        (pr.dvd_of_dvd_pow (eq ▸ dvd_refl p : p∣11^b)))
    omega
  obtain ⟨q,hq,d⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp l
  obtain ⟨m,u⟩ := mem_filter.mp hq
  have oddq := Nat.odd_iff.mp ((o q m).1.odd_of_ne_two (o q m).2.1)
  have bound := Nat.le_of_dvd (Nat.succ_pos _) d
  omega

theorem Ordinary.branch (o : Ordinary P) (b : ℕ) :
    ∃ Q ⊆ P, Rows Q b ∧ feed b P Q = Q := by
  classical
  let A := left P (11^b)
  let S := A.powerset.filter (fun Q => feed b P Q ⊆ Q)
  have ne : S.Nonempty := ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl A),o.small b⟩⟩
  obtain ⟨Q,hQ,lo⟩ := exists_min_image S Finset.card ne
  obtain ⟨q,f⟩ := mem_filter.mp hQ
  have qa : Q⊆A := mem_powerset.mp q
  have qp : Q⊆P := qa.trans (filter_subset _ _)
  have fs : feed b P Q ∈ S :=
    mem_filter.mpr ⟨mem_powerset.mpr (f.trans qa),feed_mono b P f⟩
  exact ⟨Q,qp,⟨fun p h => ⟨(o p (qp h)).1.pos,(mem_filter.mp (qa h)).2⟩⟩,
    eq_of_subset_of_card_le f (lo _ fs)⟩

lemma Ordinary.sub (o : Ordinary P) (h : Q⊆P) : Ordinary Q := fun p hp => o p (h hp)

lemma Ordinary.den_pos (o : Ordinary P) : 0 < den P :=
  prod_pos (fun q h => (o q h).1.pos)

lemma Ordinary.den_factor (o : Ordinary P) (pr : p.Prime) :
    (den P).factorization p = if p∈P then 1 else 0 := by
  have fact : (den P).factorization p = ∑ q∈P,q.factorization p :=
    Nat.factorization_prod_apply (fun q h => (o q h).1.ne_zero)
  rw [fact]
  have eq (q : ℕ) (h : q∈P) : q.factorization p = if p=q then 1 else 0 := by
    split_ifs with e
    · subst p
      exact (o q h).1.factorization_self
    exact Nat.factorization_eq_zero_of_not_dvd
      (fun d => e ((Nat.prime_dvd_prime_iff_eq pr (o q h).1).mp d))
  rw [sum_congr rfl eq,sum_ite_eq]

end
end Growth11

namespace Growth11
open Finset
noncomputable section

variable {P Q : Finset ℕ} {a b p : ℕ}

lemma two_eleven_factor (pr : p.Prime) (i j : ℕ) :
    (2^i*11^j).factorization p = (if p=2 then i else 0) + (if p=11 then j else 0) := by
  rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply]
  congr 1
  · split_ifs with t
    · subst p;exact Nat.factorization_pow_self Nat.prime_two
    exact Nat.factorization_eq_zero_of_not_dvd (fun d =>
      t ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d)))
  split_ifs with e
  · subst p;exact Nat.factorization_pow_self (by decide : Nat.Prime 11)
  exact Nat.factorization_eq_zero_of_not_dvd (fun d =>
    e ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp (pr.dvd_of_dvd_pow d)))

lemma Ordinary.exact_factor (o : Ordinary P) (pr : p.Prime) (i j : ℕ) :
    (2^i*11^j*den P).factorization p =
      (if p=2 then i else 0)+(if p=11 then j else 0)+(if p∈P then 1 else 0) := by
  rw [Nat.factorization_mul (by positivity) o.den_pos.ne',Finsupp.add_apply,
    two_eleven_factor pr,o.den_factor pr]

lemma source_mass (b : ℕ) (Q : Finset ℕ) :
    (source b Q).factorization 11 = mass Q := by
  have no : ¬11∣11^b+1 := by
    by_cases h : b=0
    · subst b;decide
    intro d
    exact (by decide : ¬(11:ℕ)∣1) ((Nat.dvd_add_right (dvd_pow_self 11 h)).mp d)
  rw [source,Nat.factorization_mul (by positivity) (num_pos Q).ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd no,zero_add]
  exact Nat.factorization_prod_apply (fun _ _ => Nat.succ_ne_zero _)

lemma Ordinary.source_two (o : Ordinary Q) (b : ℕ) :
    Q.card+1 ≤ (source b Q).factorization 2 := by
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (source_pos b Q).ne').mp
  rw [pow_succ,mul_comm,source]
  apply mul_dvd_mul
  · have odd := Nat.odd_iff.mp (show Odd ((11:ℕ)^b) from (by decide : Odd (11:ℕ)).pow)
    omega
  rw [←prod_const]
  apply prod_dvd_prod_of_dvd
  intro p hp
  have odd := Nat.odd_iff.mp ((o p hp).1.odd_of_ne_two (o p hp).2.1)
  omega

lemma Ordinary.extract (o : Ordinary P) (sub : Q⊆P) (fix : feed b P Q = Q)
    (supply : source b Q ∣ 2^(a+1)*11^b*den P) :
    ∃ h, Q.card≤h ∧ source b Q=2^(h+1)*11^mass Q*den Q := by
  let h := (source b Q).factorization 2 - 1
  have oq := o.sub sub
  have pos := source_pos b Q
  have denp := o.den_pos
  have denq := oq.den_pos
  have t := oq.source_two b
  have hh : h+1=(source b Q).factorization 2 := by unfold h;omega
  have bound (p : ℕ) (pr : p.Prime) := (Nat.factorization_prime_le_iff_dvd pos.ne'
    (by positivity : 2^(a+1)*11^b*den P≠0)).mpr supply p pr
  have eq (p : ℕ) (pr : p.Prime) :
      (source b Q).factorization p = (2^(h+1)*11^mass Q*den Q).factorization p := by
    rw [oq.exact_factor pr]
    by_cases tx : p=2
    · subst p
      have no : 2∉Q := fun t => (oq 2 t).2.1 rfl
      simp [no,hh]
    by_cases el : p=11
    · subst p
      have no : 11∉Q := fun t => (oq 11 t).2.2 rfl
      simp [source_mass,no]
    have bd := bound p pr
    rw [o.exact_factor pr] at bd
    simp only [if_neg tx,if_neg el,zero_add] at bd ⊢
    by_cases mem : p∈P
    · rw [if_pos mem] at bd
      have pm : p∈Q ↔ p∣source b Q := by
        conv_lhs => rw [←fix]
        simp [feed,mem]
      rw [if_congr pm rfl rfl]
      by_cases dv : p∣source b Q
      · have pp := pr.factorization_pos_of_dvd pos.ne' dv
        simp [dv]
        omega
      simp [dv,Nat.factorization_eq_zero_of_not_dvd dv]
    rw [if_neg mem] at bd
    rw [if_neg (fun m => mem (sub m))]
    exact Nat.eq_zero_of_le_zero bd
  refine ⟨h,by omega,dvd_antisymm ?_ ?_⟩
  · exact (Nat.factorization_prime_le_iff_dvd pos.ne' (by positivity)).mp
      (fun p pr => (eq p pr).le)
  exact (Nat.factorization_prime_le_iff_dvd (by positivity) pos.ne').mp
    (fun p pr => (eq p pr).ge)

end
end Growth11

namespace Growth11
open Finset ThresholdRepresentative SeedOwnership1052
noncomputable section

variable {a b h i j : ℕ} {P Q : Finset ℕ} {F : ℕ→*ℕ}

lemma Valid.identify (f : Valid F) {x : ℕ} (pos : 0<x) : F x=W x :=
  determined F f.two f.eleven (fun p pr tx el => f.next p ⟨pr,tx,el⟩) pos.ne'

lemma Valid.le (f : Valid F) {x : ℕ} (pos : 0<x) : x≤F x :=
  (weight_ge pos.ne').trans_eq (f.identify pos).symm

lemma Valid.same (f : Valid F) (o : Ordinary P) : F (num P)=F (den P) := by
  unfold num den
  rw [map_prod,map_prod]
  exact prod_congr rfl (fun p hp => (f.next p (o p hp)).symm)

lemma Valid.applyLaw (f : Valid F) (o : Ordinary P)
    (eq : a*num P = 2^i*11^j*den P) : F a=2^i*11^j := by
  have e := congrArg F eq
  rw [map_mul,map_mul,map_mul,map_pow,map_pow,f.two,f.eleven,f.same o] at e
  exact mul_right_cancel₀ (f.pos o.den_pos).ne' e

lemma Valid.owner (f : Valid F)
    (eq : F (2^a+1)*F (11^b+1)=2^(a+1)*11^b)
    (eq' : F (11^b+1) = 2^(h+1)*11^j) :
    h=a-cost F (2^a+1) ∧ j≤b ∧ 2^h ≤ 11^(b-j) ∧ 11^(b-j) ≤ 2^(h+1) := by
  rw [eq'] at eq
  have k := f.pos (Nat.succ_pos (2^a))
  have g (p : ℕ) (_pr : p.Prime) := congrArg (fun x:ℕ => x.factorization p) eq
  have r (p : ℕ) (pr : p.Prime) :
      (F (2^a+1)).factorization p + ((if p=2 then h+1 else 0)+(if p=11 then j else 0)) =
      (if p=2 then a+1 else 0)+(if p=11 then b else 0) := by
    have e := g p pr
    rw [Nat.factorization_mul k.ne' (by positivity),Finsupp.add_apply,
      two_eleven_factor pr,two_eleven_factor pr] at e
    exact e
  have d := r 2 Nat.prime_two
  have u := r 11 (by decide)
  norm_num at d u
  have jle : j≤b := by omega
  refine ⟨by unfold cost;omega,jle,?_,?_⟩
  · have g : 2^a*(2^(h+1)*11^j) ≤ 2^(a+1)*11^b := by
      rw [←eq]
      exact Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (f.le (Nat.succ_pos _)))
    apply le_of_mul_le_mul_right _ (by positivity : 0<2^(a+1)*11^j)
    calc
      _ = 2^a*(2^(h+1)*11^j) := by rw [pow_succ,pow_succ];ring
      _ ≤ _ := g
      _ = _ := by rw [mul_left_comm,←pow_add,Nat.sub_add_cancel jle]
  apply le_of_mul_le_mul_right _ (by positivity : 0<11^j)
  rw [←pow_add,Nat.sub_add_cancel jle,←eq']
  exact (Nat.le_succ _).trans (f.le (Nat.succ_pos _))

structure Branch (P : Finset ℕ) (d b : ℕ) (Q : Finset ℕ) : Prop where
  subset : Q⊆P
  prime : Ordinary Q
  rows : Rows Q b
  count : Q.card≤d
  eq : source b Q=2^(d+1)*11^mass Q*den Q
  sum : mass Q ≤ b
  base : 2^d ≤ 11^(b-mass Q)
  limit : 11^(b-mass Q) ≤ 2^(d+1)

theorem Valid.findBranch (f : Valid F) (o : Ordinary P)
    (eq : (2^a+1)*(11^b+1)*num P=2^(a+1)*11^b*den P) :
    ∃ Q, Branch P (a-cost F (2^a+1)) b Q := by
  obtain ⟨Q,sub,r,fix⟩ := o.branch b
  have div : source b Q ∣ 2^(a+1)*11^b*den P := by
    rw [←eq,mul_assoc]
    exact (source_dvd b sub).trans (dvd_mul_left _ _)
  obtain ⟨d,sz,bal⟩ := o.extract sub fix div
  have e := f.applyLaw o eq
  rw [map_mul] at e
  obtain ⟨fee,sm,lo,hi⟩ := f.owner e (f.applyLaw (o.sub sub) bal)
  rw [←fee]
  exact ⟨Q,sub,o.sub sub,r,sz,bal,sm,lo,hi⟩

theorem Branch.setup (t : Branch P h b Q) : Setup Q h b (11^(b-mass Q)) := by
  refine ⟨t.base,t.limit,fun p hp => ⟨(t.prime p hp).1,(t.prime p hp).2.1⟩,?_⟩
  rw [mul_assoc]
  change 11^(b-mass Q)*source b Q=_
  rw [t.eq,←mul_assoc,mul_left_comm,←pow_add,Nat.sub_add_cancel t.sum]

end
end Growth11

namespace Growth11
open Finset ThresholdRepresentative SeedOwnership1052
noncomputable section

variable {P Q : Finset ℕ} {F : ℕ→*ℕ} {d b K : ℕ}

lemma Ordinary.tolls (o : Ordinary Q) (f : Valid F) (K : ℕ) :
    ∑ p∈Q, toll K p = (expensive F K Q).card := by
  have t (p : ℕ) (hp : p∈Q) : toll K p = if K<cost F p then 1 else 0 := by
    unfold toll dyads cost
    rw [f.identify (o p hp).1.pos]
  rw [sum_congr rfl t,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

lemma Branch.visited (t : Branch P d b Q) (f : Valid F) (K : ℕ) :
    visits K (11^b+1)=(expensive F K Q).card := by
  let g := toll K
  have o := t.prime
  have e := congrArg (PureSums.cost g) t.eq
  unfold source at e
  rw [PureSums.mul _ (show 0<11^b+1 by positivity) (num_pos Q),
    PureSums.mul _ (by positivity) o.den_pos,
    PureSums.mul _ (by positivity) (by positivity),
    PureSums.powers _ (by decide) (PureSums.two g),
    PureSums.powers _ (by decide) (PureSums.eleven g),zero_add,zero_add,num,den,
    PureSums.cost_prod g Q _ (fun _ _ => Nat.succ_pos _),
    PureSums.cost_prod g Q _ (fun p hp => (o p hp).1.pos)] at e
  have h (p : ℕ) (hp : p∈Q) :
      PureSums.cost g p = g p + PureSums.cost g (p+1) :=
    PureSums.step g (o p hp).1 (o p hp).2.1 (o p hp).2.2
  rw [sum_congr rfl h,sum_add_distrib] at e
  exact (Nat.add_right_cancel e).trans (o.tolls f K)

lemma Branch.seed (t : Branch P d b Q) (f : Valid F) (K : ℕ) :
    ∃ X, 0<X ∧ 2*X=11^b+1 ∧ dyads X=d ∧ visits K X=(expensive F K Q).card := by
  let X := (11^b+1)/2
  have odd := Nat.odd_iff.mp (show Odd ((11:ℕ)^b) from (by decide : Odd (11:ℕ)).pow)
  have eq : 2*X=11^b+1 := by unfold X;omega
  have xp : 0<X := Nat.pos_of_mul_pos_left (show 0<2*X by rw [eq];positivity)
  have own := f.applyLaw t.prime t.eq
  have v := t.visited f K
  rw [←eq] at v own
  refine ⟨X,xp,eq,?_,?_⟩
  · have fee : dyads (2*X) = d+1 := by
      unfold dyads
      rw [←f.identify (Nat.mul_pos (by decide) xp),own,two_eleven_factor Nat.prime_two]
      simp
    rw [dyads_mul (by decide) xp,
      show dyads 2=1 by simp [dyads,two_weight,Nat.prime_two.factorization_self]] at fee
    omega
  unfold visits at v
  rw [PureSums.mul _ (by decide) xp,PureSums.two,zero_add] at v
  exact v

theorem Branch.support (t : Branch P d b Q) (f : Valid F) {α : ℚ}
    (ha : 1≤α) (hk : 1≤(α-1)*α^K) :
    (2:ℚ)*b*2^(expensive F K Q).card ≤ d*(2*α)^d := by
  obtain ⟨X,xp,eq,dx,vx⟩ := t.seed f K
  have l := SupportGap.card_lower xp eq
  have e := (visit_support ha hk X xp).2
  rw [dx,vx] at e
  rw [dx] at l
  calc
    _ ≤ (d*(SupportGap.S X).card:ℚ)*2^(expensive F K Q).card :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast l) (by positivity)
    _ = (d:ℚ)*((SupportGap.S X).card*2^(expensive F K Q).card:ℚ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)

end
end Growth11

namespace Growth11
open Finset
noncomputable section

variable {K L D d b q R : ℕ} {Q : Finset ℕ} {F : ℕ→*ℕ} {α : ℚ}

lemma weigh_expensive (ha : 1≤α) (hl : 2≤α^L) (size : q≤d/L+R+1)
    (h : 2*(b:ℚ)*2^R ≤ d*(2*α)^d) :
    (b:ℚ)*2^q ≤ ((d:ℚ)+1)*2^d*(α^2)^d := by
  have pa : 0<α := zero_lt_one.trans_le ha
  have g : (2:ℚ)^(d/L) ≤ α^d := by
    apply le_trans (pow_le_pow_left₀ (by norm_num) hl _)
    rw [←pow_mul]
    exact pow_le_pow_right₀ ha (Nat.mul_div_le _ _)
  calc
    _ ≤ (b:ℚ)*2^(d/L+R+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) size) (by positivity)
    _ = (2*(b:ℚ)*2^R)*2^(d/L) := by rw [pow_succ,pow_add];ring
    _ ≤ (d*(2*α)^d)*α^d := mul_le_mul h g (by positivity) (by positivity)
    _ = (d:ℚ)*2^d*(α^2)^d := by rw [mul_pow,pow_right_comm α 2];ring
    _ ≤ _ := by gcongr;linarith

theorem ledger_cube (ha : 1≤α) (hl : 2≤α^L)
    (e : ledger K L D d b Q F)
    (s : 2*(b:ℚ)*2^(expensive F K Q).card ≤ d*(2*α)^d) :
    (b:ℚ)^3 ≤ (((L:ℚ)+2)*D)^2 * ((d:ℚ)+1)^3 * (rate*α^2)^d := by
  have pr := rate_pos
  obtain ⟨q,hq,_,h⟩ := e
  have g := weigh_expensive ha hl hq s
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ)<2^d)
  calc
    _ = ((b:ℚ)^2*2^d)*b := by ring
    _ ≤ (((L:ℚ)+2)^2*(D*((d:ℚ)+1))^2*rate^d*2^q)*b :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = (((L:ℚ)+2)^2*(D*((d:ℚ)+1))^2*rate^d)*(b*2^q) := by ring
    _ ≤ (((L:ℚ)+2)^2*(D*((d:ℚ)+1))^2*rate^d)*(((d:ℚ)+1)*2^d*(α^2)^d) :=
      mul_le_mul_of_nonneg_left g (by positivity)
    _ = _ := by rw [mul_pow rate];ring

theorem ledger_weak (e : ledger K L D d b Q F) :
    b ≤ ((L+2)*D)*(d+1)*(L+2)^(d/L+(expensive F K Q).card) := by
  obtain ⟨q,hq,h,_⟩ := e
  have g : b ≤ (L+2)^q*(D*(d+1)) := by exact_mod_cast h
  apply g.trans
  apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 0<L+2) hq))
  rw [pow_succ]
  exact le_of_eq (by ring)

end
end Growth11

namespace Growth11
noncomputable section

def margin : ℚ := 10001/10000

lemma margin_ge : 1≤ margin := by norm_num [margin]
lemma margin_pos : 0< margin := zero_lt_one.trans_le margin_ge

lemma bernoulli (n : ℕ) : 1+(n:ℚ)/10000 ≤ margin^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih margin_pos.le)
    unfold margin
    push_cast
    linarith [Nat.cast_nonneg (α:=ℚ) n]

lemma margin_K (K : ℕ) (h : 100000000≤K) :
    1≤(margin-1)*margin^K := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (bernoulli K) (sub_nonneg.mpr margin_ge))
  have g : (100000000:ℚ)≤K := by exact_mod_cast h
  unfold margin
  linarith

lemma margin_L (L : ℕ) (h : 10000≤L) : 2≤ margin^L := by
  apply le_trans _ (bernoulli L)
  have g : (10000:ℚ)≤L := by exact_mod_cast h
  linarith

lemma absorb (M : ℕ) :
    ∃ N : ℕ, ∀ d : ℕ, N ≤ d → (M:ℚ)*((d:ℚ)+1)^3 ≤ margin^d := by
  refine ⟨4*(M*512*10000^4+1),?_⟩
  intro d hd
  let q := d/4
  have a : (M:ℚ)*512*10000^4 ≤ q := by
    exact_mod_cast (show M*512*10000^4≤q by unfold q;omega)
  have b : (d:ℚ)+1 ≤ 8*q := by
    exact_mod_cast (show d+1≤8*q by unfold q;omega)
  have c : (q:ℚ)/10000 ≤ margin^q := by
    linarith only [bernoulli q]
  calc
    _ ≤ (M:ℚ)*(8*q:ℚ)^3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) b 3) (by positivity)
    _ = ((M:ℚ)*512*10000^4)*((q:ℚ)^3/10000^4) := by ring
    _ ≤ (q:ℚ)*((q:ℚ)^3/10000^4) :=
      mul_le_mul_of_nonneg_right a (by positivity)
    _ = ((q:ℚ)/10000)^4 := by ring
    _ ≤ (margin^q)^4 := pow_le_pow_left₀ (by positivity) c _
    _ ≤ _ := by rw [←pow_mul];exact pow_le_pow_right₀ margin_ge (Nat.div_mul_le_self _ _)

theorem threshold (L D : ℕ) :
    ∃ N : ℕ, ∀ b d : ℕ, N ≤ d →
    (b:ℚ)^3 ≤ (((L:ℚ)+2)*D)^2 * ((d:ℚ)+1)^3 * (rate*margin^2)^d →
    b*500^d ≤ 771^d := by
  obtain ⟨N,h⟩ := absorb (((L+2)*D)^2)
  refine ⟨N,?_⟩
  intro b d hd hb
  have g := h d hd
  push_cast at g
  have pr := rate_pos
  have rm : margin*(rate*margin^2) ≤ (771/500)^3 := by norm_num [rate,margin]
  have k : (b:ℚ)^3 ≤ ((771/500:ℚ)^d)^3 := by
    apply hb.trans
    apply le_trans (mul_le_mul_of_nonneg_right g (by positivity))
    rw [←mul_pow,pow_right_comm _ d 3]
    exact pow_le_pow_left₀ (by have := margin_pos;positivity) rm d
  have le : (b:ℚ) ≤ (771/500:ℚ)^d := by
    by_contra! big
    exact k.not_gt (pow_lt_pow_left₀ big (by positivity) (by decide))
  rw [div_pow,le_div_iff₀ (by positivity)] at le
  exact_mod_cast le

end
end Growth11

namespace Growth11
open Finset
noncomputable section

theorem all_branches :
    ∃ (N : ℕ) (C : ℕ→ℕ→ℕ), ∀ (P Q : Finset ℕ) (F : ℕ→*ℕ) (d b : ℕ),
      Branch P d b Q → Valid F →
      (N≤d → b*500^d ≤ 771^d) ∧
      ∀ K L : ℕ, b ≤ C K L*(d+1)*(L+3)^(d/(L+1)+(expensive F K Q).card) := by
  classical
  choose D good using fun K L => uniformLedger K (L+1) (Nat.succ_pos L)
  let K₀ := 100000000
  let L₀ := 9999
  obtain ⟨N,h⟩ := threshold (L₀+1) (D K₀ L₀)
  refine ⟨N,fun K L => (L+3)*D K L,?_⟩
  intro P Q F d b t f
  have recd (K L : ℕ) := (good K L).2 d b (b-mass Q) Q F t.setup t.rows t.count
    (Nat.sub_add_cancel t.sum).symm f
  constructor
  · intro hd
    have hi := t.support f margin_ge (margin_K K₀ le_rfl)
    exact h b d hd (ledger_cube margin_ge (margin_L (L₀+1) le_rfl) (recd K₀ L₀) hi)
  intro K L
  exact ledger_weak (recd K L)

theorem all_solutions :
    ∃ (N : ℕ) (C : ℕ→ℕ→ℕ), ∀ a b : ℕ, ∀ (P : Finset ℕ) (F : ℕ→*ℕ),
      Ordinary P → Valid F → (2^a+1)*(11^b+1)*num P=2^(a+1)*11^b*den P →
      let d:=a-cost F (2^a+1)
      (N≤d → b*500^d ≤ 771^d) ∧
      ∃ Q ⊆ P, Q.card≤d ∧
        source b Q=2^(d+1)*11^mass Q*den Q ∧ mass Q≤b ∧
        2^d ≤ 11^(b-mass Q) ∧ 11^(b-mass Q) ≤ 2^(d+1) ∧
        ∀ K L : ℕ, b ≤ C K L*(d+1)*(L+3)^(d/(L+1)+(expensive F K Q).card) := by
  obtain ⟨N,C,g⟩ := all_branches
  refine ⟨N,C,?_⟩
  intro a b P F o f eq d
  obtain ⟨Q,t⟩ := f.findBranch o eq
  obtain ⟨rate,all⟩ := g P Q F d b t f
  exact ⟨rate,Q,t.subset,t.count,t.eq,t.sum,t.base,t.limit,all⟩

end
end Growth11

namespace Growth11
open Finset Erdos1052 ComparableFrontier

theorem physical :
∃ (N:ℕ) (C:ℕ→ℕ→ℕ),∀ n:ℕ,IsUnitaryPerfect n→
(∀ p:ℕ,p.Prime∧p≠2∧p^2∣n↔p=11)→
let a:=padicValNat 2 n
let b:=n.factorization 11
∀ F:ℕ→* ℕ,F 2=2→F 11=11→
(∀ p:ℕ,p.Prime∧p≠2∧p≠11→F p=F (p+1))→
let d:=a-(F (2^a+1)).factorization 2
(N≤d→b*500^d≤771^d)∧
∃ Q⊆(n.primeFactors.erase 2).erase 11,Q.card≤d∧
let u:=∑p∈Q,(p+1).factorization 11
(11^b+1)*(∏p∈Q,(p+1))=2^(d+1)*11^u*(∏p∈Q,p)∧u≤b∧
2^d≤11^(b-u)∧11^(b-u)≤2^(d+1)∧
∀ K L:ℕ,let R:=(Q.filter fun p=>K<(F p).factorization 2).card
b≤C K L*(d+1)*(L+3)^(d/(L+1)+R) := by
  obtain ⟨N,C,g⟩ := all_solutions
  refine ⟨N,C,?_⟩
  intro n hn hu a b F two eleven step
  obtain ⟨s,r⟩ := supply hn hu
  have o : Ordinary (bulk n) := by
    intro p hp
    have v := mem_of_mem_erase hp
    exact ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase v),ne_of_mem_erase v,
      ne_of_mem_erase hp⟩
  exact g a b (bulk n) F o ⟨two,eleven,step⟩ (s.trans r.symm)

end Growth11

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := Growth11.physical
