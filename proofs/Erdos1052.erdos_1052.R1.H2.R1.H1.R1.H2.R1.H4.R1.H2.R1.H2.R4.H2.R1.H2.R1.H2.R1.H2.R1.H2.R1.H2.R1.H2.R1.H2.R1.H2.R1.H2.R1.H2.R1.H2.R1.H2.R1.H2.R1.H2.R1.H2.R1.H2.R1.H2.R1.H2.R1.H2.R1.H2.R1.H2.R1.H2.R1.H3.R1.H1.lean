import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Credit: @JinhyeokYun
/-
For fixed K the reciprocals admit positive approximations by sums of
powers of 11 with small denominators. An ultrafilter makes the choice
of small children simultaneous along a hypothetical sequence violating
the bound. A sum of this form cannot approach an integer from below
exponentially closely. The prefix provides that integer and the actual
tail gives strictness at both endpoints.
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

/- Separate fixed dyadic costs from a growing exponent. -/
namespace Window11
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
end Window11

/- Positive sums, and the distance below an integer. -/
namespace Window11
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
end Window11

/- Closure of approximation from below under the operations in an ordinary tree. -/
namespace Window11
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
end Window11

/- Passing from p+1 to p at a genuine, positive reciprocal. -/
namespace Window11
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
end Window11

/- Bounded cost in the original terminal map controls expression depth. -/
namespace Window11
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
end Window11

/- All subtrees of bounded dyadic cost admit the same approximation. -/
namespace Window11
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
    have pick (n : ℕ) : ∃ p : ℕ, B n ≠ ∅ → p ∈ B n := by
      by_cases t : B n = ∅
      · exact ⟨0,fun k => False.elim (k t)⟩
      obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr t
      exact ⟨p,fun _ => hp⟩
    choose p child using pick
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
end Window11

/- Every ordinary prime in a small denominator has already appeared. -/
namespace Window11
open Finset
noncomputable section

def num (A : Finset ℕ) := ∏ p ∈ A, (p+1)
def den (A : Finset ℕ) := ∏ p ∈ A, p
def mass (A : Finset ℕ) := ∑ p ∈ A, (p+1).factorization 11
def left (P : Finset ℕ) (X : ℕ) := P.filter (fun p => p<X)
def block (P : Finset ℕ) (X Y : ℕ) := P.filter (fun p => X≤p ∧ p<Y)
def right (P : Finset ℕ) (Y : ℕ) := P.filter (fun p => Y≤p)

structure Setup (P : Finset ℕ) (a b : ℕ) : Prop where
  prime : ∀ p∈P, p.Prime ∧ p ≠ 2
  law : (2^a+1)*(11^b+1)*num P = 2^(a+1)*11^b*den P

theorem num_pos (A : Finset ℕ) : 0 < num A :=
  prod_pos (fun _ _ => Nat.succ_pos _)

variable {P A : Finset ℕ} {a b : ℕ}

theorem Setup.pos (s : Setup P a b) (sub : A ⊆ P) :
    ∀ p∈A, 0 < p := fun p hp => (s.prime p (sub hp)).1.pos

theorem Setup.den_pos (s : Setup P a b) (sub : A ⊆ P) :
    0 < den A := prod_pos (s.pos sub)

theorem Setup.card (s : Setup P a b) : P.card ≤ a+1 := by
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
  have dv := dvd_mul_of_dvd_right d ((2^a+1)*(11^b+1))
  rw [s.law,mul_assoc] at dv
  have dp : 0 < den P := s.den_pos (Subset.refl _)
  have q := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp dv
  rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd no,
    add_zero] at q
  exact q

theorem Setup.paid (s : Setup P a b) (X : ℕ) :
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
end Window11

/- The integer supplied by a prefix and the positive remainder at the next cut. -/
namespace Window11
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

theorem Setup.gap {P : Finset ℕ} {a b X Y : ℕ} (s : Setup P a b)
    (lo : X ≤ Y) (hi : Y ≤ 11^b) :
    let A := left P X
    let B := block P X Y
    let C := ((2:ℚ)^a+1)*11^mass A
    ∃ z : ℕ, C * whole B < z ∧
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
  have cp : 0 < C := by unfold C;positivity
  have t1 : 1 < T := by
    have h : 1 < abund (11^b) := by unfold abund;exact lt_add_of_pos_right _ (by positivity)
    exact h.trans_le (le_mul_of_one_le_right (zero_lt_one.trans h).le (one_le_whole R))
  have full : ((2:ℚ)^a+1)*whole A*whole B*T = 2^(a+1) := by
    have u := congrArg (fun x : ℕ => (x:ℚ)) s.law
    push_cast at u
    rw [←whole_eq P (s.pos (Subset.refl _)),parts P X Y lo] at u
    change ((2:ℚ)^a+1)*(11^b+1)*(whole A*whole B*whole R*den P) =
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
    have bound : ((2:ℚ)^a+1)*whole B*T ≤ 2^(a+1) := by
      rw [←full]
      have v := mul_le_mul_of_nonneg_left (one_le_whole A)
        (mul_nonneg (mul_nonneg (by positivity : (0:ℚ) ≤ (2:ℚ)^a+1) bp.le)
          (zero_lt_one.trans t1).le)
      linarith
    rw [←exactz]
    unfold C
    have b' : ((2:ℚ)^a+1)*whole B*T ≤ 2*(2^a+1) := by
      rw [pow_succ] at bound
      linarith
    linarith [mul_le_mul_of_nonneg_right b' (by positivity : (0:ℚ)≤11^mass A)]
  refine ⟨z,bz,?_⟩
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
end Window11

/- A uniform bound at every cut. The proof by contradiction obtains one
constant simultaneously for all physical exponents. -/
namespace Window11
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
    ∃ C : ℕ, ∀ (a b : ℕ) (P : Finset ℕ) (F : ℕ →* ℕ),
      Setup P a b → Valid F → localBound K L t C a b P F := by
  classical
  by_contra! bad
  unfold localBound at bad
  push Not at bad
  choose a b P F s f X Y lo hi count cheap huge using bad
  let u := fun n => mass (left (P n) (X n))
  let j := fun n => 2^(a n)+1
  let S : Scale := ⟨fun n => u n+n*(a n+1), Eventually.of_forall fun n =>
    (Nat.le_mul_of_pos_right n (Nat.succ_pos _)).trans (Nat.le_add_left _ _)⟩
  have l (n : ℕ) : u n ≤ S.size n := Nat.le_add_right _ _
  have h (n : ℕ) : n*(a n+1) ≤ S.size n := Nat.le_add_left _ _
  have tj : Tiny S j := tiny_power h (fun n => by
    apply le_trans _ (Nat.pow_le_pow_left (by decide : 2≤11) (a n+1))
    unfold j
    rw [pow_succ]
    have g : 0<2^(a n) := by positivity
    omega)
  have ta : Tiny S (fun n => a n+2) := tiny_power h (fun n => by
    exact Nat.le_trans (show a n+2 ≤ 2^(a n+1) from Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left (by decide : (2:ℕ)≤11) _))
  have prod := small_product S K L F f (fun n => block (P n) (X n) (Y n))
    (fun n => ⟨count n,fun p hp => ⟨((s n).prime _ (mem_filter.mp hp).1).1.pos,
      cheap n p hp⟩⟩)
  choose z hz using (fun n => (s n).gap (lo n) (hi n))
  apply no_gap (j:=j) (z:=z) prod tj ta l huge
  intro n
  simpa only [j,u,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using hz n

end
end Window11

namespace Window11
open Finset Erdos1052 ComparableFrontier

theorem physical :
∀ K L t:ℕ,∃ C:ℕ,∀ n:ℕ,IsUnitaryPerfect n→
(∀ p:ℕ,p.Prime∧p≠2∧p^2∣n↔p=11)→
let a:=padicValNat 2 n
let b:=n.factorization 11
∀ F:ℕ→* ℕ,F 2=2→F 11=11→
(∀ p:ℕ,p.Prime∧p≠2∧p≠11→F p=F (p+1))→
let D:=(n.primeFactors.erase 2).erase 11
∀ X Y:ℕ,X≤Y→Y≤11^b→
let B:=D.filter (fun p=>X≤p∧p<Y)
B.card≤L→(∀ p∈B,(F p).factorization 2≤K)→
let u:=∑p∈D.filter (fun p=>p<X),(p+1).factorization 11
Y^t≤11^((t+1)*(u+C*(a+1))) := by
  intro K L t
  obtain ⟨C,h⟩ := window K L t
  refine ⟨C,?_⟩
  intro n hn hu a b F two eleven step
  obtain ⟨s,r⟩ := supply hn hu
  have setup : Setup (bulk n) a b := by
    refine ⟨?_,s.trans r.symm⟩
    intro p hp
    have v := mem_of_mem_erase hp
    exact ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase v),ne_of_mem_erase v⟩
  exact h a b (bulk n) F setup ⟨two,eleven,step⟩

end Window11

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := Window11.physical
