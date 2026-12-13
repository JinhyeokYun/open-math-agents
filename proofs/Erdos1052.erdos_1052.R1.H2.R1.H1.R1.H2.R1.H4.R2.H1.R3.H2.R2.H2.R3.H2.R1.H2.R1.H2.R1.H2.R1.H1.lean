import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
An all-prime stretch of odd ceilings would trace an affine orbit.
Each prime divisor of the denominator must then divide the offset:
otherwise two distinct primes of the orbit would equal that divisor.
Minimality of the period forces a chain of successively larger primes
in the denominator. Its last prime satisfies a Wieferich congruence.
-/

namespace RigidPeriod
open Nat
variable {g p r W t : ℕ}

lemma mod_order {a k : ℕ} : a ∣ 2^k - 1 ↔ orderOf (2 : ZMod a) ∣ k := by
  have pos : 1 ≤ (2:ℕ)^k := Nat.one_le_pow _ _ (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub pos, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one, sub_eq_zero, orderOf_dvd_iff_pow_eq_one]

lemma no_two (hw : W ≠ 0) (pg : p ∣ g) (h : g ∣ 2^W-1) : p ≠ 2 := by
  intro e
  subst p
  have h1 : 2 ∣ (2:ℕ)^W := dvd_pow_self 2 hw
  have h2 := pg.trans h
  have pos := Nat.one_lt_two_pow hw
  omega

lemma remove_prime (hp : p.Prime) (ne : p ≠ 2) (ht : t ≠ 0)
    (h : p ∣ 2^(t*r) - 1) (hr : r.Prime) (ha : ¬r ∣ p-1) :
    (2^(t*r)-1).factorization p =
      (2^t-1).factorization p + r.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  have nd : ¬p ∣ 2 := fun e => ne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp e)
  have nz : (2:ZMod p) ≠ 0 := by
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp nd)
  have co : (orderOf (2:ZMod p)).Coprime r :=
    ((hr.coprime_iff_not_dvd.mpr ha).symm).coprime_dvd_left
      (ZMod.orderOf_dvd_card_sub_one nz)
  have sm : p ∣ 2^t-1 := mod_order.mpr (co.dvd_of_dvd_mul_right (mod_order.mp h))
  have e := padicValNat.pow_sub_pow (hp.odd_of_ne_two ne) (Nat.one_lt_two_pow ht)
    sm (fun z => nd (hp.dvd_of_dvd_pow z)) hr.ne_zero
  rw [one_pow, ← pow_mul] at e
  simpa only [Nat.factorization_def _ hp] using e

def Stable (g W : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ g → p*g ∣ 2^W-1

theorem larger (hg : g ≠ 0) (hw : W ≠ 0) (h : g ∣ 2^W - 1)
    (least : ∀ a : ℕ, a ≠ 0 → g ∣ 2^a-1 → W ≤ a)
    (hs : Stable g W) (hr : r.Prime) (rw' : r ∣ W) :
    ∃ p : ℕ, p.Prime ∧ p ∣ g ∧ r ∣ p-1 := by
  obtain ⟨t,ht⟩ := rw'
  rw [Nat.mul_comm] at ht
  subst W
  have nt : t ≠ 0 := by intro e; simp [e] at hw
  by_contra hem
  have sub : g ∣ 2^t-1 := by
    apply (Nat.factorization_le_iff_dvd hg (Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow nt))).mp
    intro p
    by_cases pp : p.Prime
    · by_cases pg : p ∣ g
      · have nr : ¬r ∣ p-1 := fun z => hem ⟨p,pp,pg,z⟩
        have lift := remove_prime pp (no_two hw pg h) nt (pg.trans h) hr nr
        have hv := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero pp.ne_zero hg)
          (Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow hw))).mpr (hs p pp pg) p
        rw [Nat.factorization_mul pp.ne_zero hg,Finsupp.add_apply,pp.factorization_self,lift] at hv
        have cap : r.factorization p ≤ 1 := by
          by_cases er : p = r
          · subst p; exact le_of_eq hr.factorization_self
          · rw [Nat.factorization_eq_zero_of_not_dvd
              (mt (Nat.prime_dvd_prime_iff_eq pp hr).mp er)]
            exact Nat.zero_le _
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd pg]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ pp]
      exact Nat.zero_le _
  exact (not_lt.mpr (least t nt sub)) (by simpa using
    (Nat.mul_lt_mul_of_pos_left hr.one_lt (Nat.pos_of_ne_zero nt)))

theorem wieferich (hp : p.Prime) (ne : p ≠ 2) (hw : W ≠ 0)
    (h : p^2 ∣ 2^W - 1) (hn : ¬p ∣ W) : p^2 ∣ 2^(p-1)-1 := by
  have : Fact p.Prime := ⟨hp⟩
  have nd : ¬p ∣ 2 := fun e => ne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp e)
  have nz : (2:ZMod p) ≠ 0 := by
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp nd)
  have n : p-1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
  have sm : p ∣ 2^(p-1)-1 := mod_order.mpr (ZMod.orderOf_dvd_card_sub_one nz)
  have e := padicValNat.pow_sub_pow (hp.odd_of_ne_two ne) (Nat.one_lt_two_pow n)
    sm (fun z => nd (hp.dvd_of_dvd_pow z)) hw
  rw [one_pow,← pow_mul, Nat.mul_comm (p-1) W,← Nat.factorization_def W hp,
      Nat.factorization_eq_zero_of_not_dvd hn,add_zero] at e
  have d : p^2 ∣ 2^(W*(p-1))-1 := by
    rw [pow_mul]
    exact h.trans (by simpa using Nat.sub_dvd_pow_sub_pow (2^W) 1 (p-1))
  have a := ((padicValNat_dvd_iff 2 _).mp d).resolve_left
    (Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow (Nat.mul_ne_zero hw n)))
  exact (padicValNat_dvd_iff 2 _).mpr (.inr (e ▸ a))

end RigidPeriod

namespace RigidPeriod
variable {g p b W : ℕ}

theorem translational (hp : p.Prime) (hpW : p ∣ 2^W-1)
    (q : ℕ → ℕ) (prime : ∀ i < 2*p, (q i).Prime)
    (inc : ∀ i j : ℕ, i < j → j < 2*p → q i < q j)
    (jump : ∀ i : ℕ, i+1 < 2*p → q (i+1)+b = 2^W*q i) : p ∣ b := by
  have : Fact p.Prime := ⟨hp⟩
  have z : (2 : ZMod p)^W = 1 := orderOf_dvd_iff_pow_eq_one.mp (mod_order.mp hpW)
  have cycle (i : ℕ) (hi : i < 2*p) :
      (q i : ZMod p) + i * (b:ZMod p) = q 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := congrArg (Nat.cast : ℕ → ZMod p) (jump i hi)
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,z,one_mul] at h
      rw [Nat.cast_succ,add_mul,one_mul,add_comm (_ * _),← add_assoc,h]
      exact ih (by omega)
  by_contra nb
  have nb' : (b:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp nb
  let i := ((q 0 : ZMod p)/b).val
  have hi : i < p := ZMod.val_lt _
  have eq : (i : ZMod p)*b = q 0 := by
    unfold i
    rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ nb']
  have eq' : ((i+p:ℕ):ZMod p)*b = q 0 := by
    rw [Nat.cast_add,ZMod.natCast_self,add_zero,eq]
  have prime_eq (j : ℕ) (hj : j < 2*p) (m : (j:ZMod p)*b = q 0) : p = q j := by
    have ej := cycle j hj
    rw [m, add_eq_right] at ej
    exact (Nat.prime_dvd_prime_iff_eq hp (prime j hj)).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp ej)
  have u := prime_eq i (by omega) eq
  have v := prime_eq (i+p) (by omega) eq'
  have w := inc i (i+p) (by omega) (by omega)
  omega

end RigidPeriod

namespace RigidPeriod
variable {g p b W : ℕ}

/-- An exceptional reduced denominator forces a base-2 Wieferich prime
whose predecessor has a large prime divisor. -/
theorem large_terminal (hg : g ≠ 0) (hw : W ≠ 0) (h : g ∣ 2^W - 1)
    (least : ∀ a : ℕ, a ≠ 0 → g ∣ 2^a-1 → W ≤ a)
    (hs : Stable g W) (bad : 257 ∣ g) :
    ∃ q : ℕ, q.Prime ∧ q ∣ g ∧ 257 < q ∧ q^2 ∣ 2^(q-1)-1 ∧
      ∃ r : ℕ, r.Prime ∧ 257 ≤ r ∧ r ∣ g ∧ r ∣ W ∧ r ∣ q-1 := by
  classical
  let R := fun q : ℕ => ∃ r : ℕ, r.Prime ∧ 257 ≤ r ∧ r ∣ g ∧ r ∣ W ∧ r ∣ q-1
  let S := g.primeFactors.filter fun q => 257 ≤ q ∧ (q = 257 ∨ R q)
  have h0 : 257 ∈ S := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨by decide +kernel,bad,hg⟩,le_rfl,Or.inl rfl⟩
  let q := S.max' ⟨257,h0⟩
  have hq : q ∈ S := Finset.max'_mem _ _
  obtain ⟨mem,ge,prior⟩ := Finset.mem_filter.mp hq
  obtain ⟨qp,qg,_⟩ := Nat.mem_primeFactors.mp mem
  have notW : ¬q ∣ W := by
    intro qW
    obtain ⟨z,zp,zg,qz⟩ := larger hg hw h least hs qp qW
    have lt : q < z := by have := Nat.le_of_dvd (Nat.sub_pos_of_lt zp.one_lt) qz; omega
    have mz : z ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨zp,zg,hg⟩,
      le_trans ge lt.le,Or.inr ⟨q,qp,ge,qg,qW,qz⟩⟩
    exact (not_lt.mpr (show z ≤ q from Finset.le_max' _ _ mz)) lt
  have w : q^2 ∣ 2^(q-1)-1 := by
    apply wieferich qp (by omega) hw _ notW
    rw [pow_two]
    exact (Nat.mul_dvd_mul (dvd_refl q) qg).trans (hs q qp qg)
  have nq : q ≠ 257 := by
    intro eq
    rw [eq] at w
    exact (by decide +kernel : ¬ (257:ℕ)^2 ∣ 2^(257-1)-1) w
  exact ⟨q,qp,qg,by omega,w,prior.resolve_left nq⟩

lemma small_exclusions (r q : ℕ) (hr : r.Prime) (h : 257 ≤ r) (div : r ∣ q-1) :
    q ≠ 1093 ∧ q ≠ 3511 := by
  have free (p : ℕ) (pp : p.Prime) (lt : p < 257) : ¬r ∣ p :=
    fun d => (by have := (Nat.prime_dvd_prime_iff_eq hr pp).mp d; omega)
  have d2 := free 2 (by decide) (by decide)
  have d3 := free 3 (by decide) (by decide)
  have d5 := free 5 (by decide) (by decide)
  have d7 := free 7 (by decide) (by decide)
  have d13 := free 13 (by decide) (by decide)
  constructor
  · intro e
    subst q
    change r ∣ 2*2*3*7*13 at div
    simp only [hr.dvd_mul,d2,d3,d7,d13,or_self] at div
  · intro e
    subst q
    change r ∣ 2*3*3*3*5*13 at div
    simp only [hr.dvd_mul,d2,d3,d5,d13,or_self] at div

theorem stable_bounded {B : ℕ} (h : g ∣ 2^W - 1)
    (cap : ∀ p : ℕ, p.Prime → p ∣ g → p ≤ B)
    (a : ℕ) (cop : g.Coprime a) (off : b*g = a*(2^W-1))
    (q : ℕ → ℕ) (prime : ∀ i < 2*B, (q i).Prime)
    (inc : ∀ i j : ℕ, i < j → j < 2*B → q i < q j)
    (jump : ∀ i : ℕ, i+1 < 2*B → q (i+1)+b = 2^W*q i) :
    Stable g W := by
  intro p pp pg
  have le := cap p pp pg
  have pb : p ∣ b := translational pp (pg.trans h) q (fun i hi => prime i (by omega))
    (fun i j e hj => inc i j e (by omega)) (fun i hi => jump i (by omega))
  have cop' := cop.coprime_dvd_left pg
  apply (cop'.mul_left cop).dvd_of_dvd_mul_left
  rw [← off]
  exact Nat.mul_dvd_mul pb (dvd_refl g)

theorem obstruction {B : ℕ} (hg : g ≠ 0) (hw : W ≠ 0) (h : g ∣ 2^W - 1)
    (least : ∀ a : ℕ, a ≠ 0 → g ∣ 2^a-1 → W ≤ a)
    (a : ℕ) (cop : g.Coprime a) (off : b*g = a*(2^W-1))
    (cap : ∀ p : ℕ, p.Prime → p ∣ g → p ≤ B)
    (f : ℕ → ℕ) (prime : ∀ i < 2*B, (f i).Prime)
    (inc : ∀ i j : ℕ, i < j → j < 2*B → f i < f j)
    (jump : ∀ i : ℕ, i+1 < 2*B → f (i+1)+b = 2^W*f i)
    (bad : 257 ∣ g) :
    ∃ q : ℕ, q.Prime ∧ q ∣ g ∧ 257 < q ∧ q ≠ 1093 ∧ q ≠ 3511 ∧
      q^2 ∣ 2^(q-1)-1 ∧ ∃ r : ℕ, r.Prime ∧ 257 ≤ r ∧ r ∣ g ∧ r ∣ W ∧ r ∣ q-1 := by
  obtain ⟨q,qp,qg,ql,w,r,rp,rl,rg,rw',rq⟩ :=
    large_terminal hg hw h least (stable_bounded h cap a cop off f prime inc jump) bad
  obtain ⟨u,v⟩ := small_exclusions r q rp rl rq
  exact ⟨q,qp,qg,ql,u,v,w,r,rp,rl,rg,rw',rq⟩

/-- The range of W and the exponent of each factor of g are unrestricted. -/
theorem no_long_run {B : ℕ} (hg : g ≠ 0) (hw : W ≠ 0) (h : g ∣ 2^W - 1)
    (least : ∀ a : ℕ, a ≠ 0 → g ∣ 2^a-1 → W ≤ a)
    (a : ℕ) (cop : g.Coprime a) (off : b*g = a*(2^W-1))
    (cap : ∀ p : ℕ, p.Prime → p ∣ g → p ≤ B)
    (small : ∀ p : ℕ, p.Prime → p ∣ g → 257 < p → p^2 ∣ 2^(p-1)-1 →
      p = 1093 ∨ p = 3511)
    (f : ℕ → ℕ) (prime : ∀ i < 2*B, (f i).Prime)
    (inc : ∀ i j : ℕ, i < j → j < 2*B → f i < f j)
    (jump : ∀ i : ℕ, i+1 < 2*B → f (i+1)+b = 2^W*f i) :
    ¬257 ∣ g := by
  intro bad
  obtain ⟨q,qp,qg,ql,n1,n2,w,_⟩ :=
    obstruction hg hw h least a cop off cap f prime inc jump bad
  exact (small q qp qg ql w).elim n1 n2

end RigidPeriod

namespace RigidPeriod

theorem bad_ceiling {B g W a b z t : ℕ}
    (hg : g ≠ 0) (hw : W ≠ 0) (h : g ∣ 2^W - 1)
    (least : ∀ i : ℕ, i ≠ 0 → g ∣ 2^i-1 → W ≤ i)
    (cop : g.Coprime a) (off : b*g = a*(2^W-1)) (oa : Odd a) (ag : a < g)
    (cap : ∀ p : ℕ, p.Prime → p ∣ g → p ≤ B)
    (small : ∀ p : ℕ, p.Prime → p ∣ g → 257 < p → p^2 ∣ 2^(p-1)-1 →
      p = 1093 ∨ p = 3511)
    (bad : 257 ∣ g) (pos : 0 < t)
    (eq : g*z = a+2^(W*(2*B))*t) :
    ∃ k ≤ W*(2*B), ∃ x : ℕ, Odd x ∧ z ≤ 2^k*x ∧ 2^k*x < z+2^k ∧ ¬x.Prime := by
  let m : ℕ := 2^W
  have pm : 1 < m := Nat.one_lt_two_pow hw
  have mp : 0 < m := by omega
  have gp : 0 < g := by omega
  rw [pow_mul] at eq
  change g*z = a+m^(2*B)*t at eq
  have md : m ≡ 1 [MOD g] := by
    have d := (Nat.modEq_zero_iff_dvd.mpr h).add_right 1
    rw [Nat.sub_add_cancel (show 1 ≤ 2^W from pm.le),zero_add] at d
    exact d
  have md' (i : ℕ) : a + m^i*t ≡ a+t [MOD g] := by
    simpa only [one_pow,one_mul] using ((md.pow i).mul_right t).add_left a
  have dg : a+t ≡ 0 [MOD g] :=
    (md' (2*B)).symm.trans (Nat.modEq_zero_iff_dvd.mpr ⟨z,eq.symm⟩)
  let f := fun i : ℕ => (a+m^(i+1)*t)/g
  have val (i : ℕ) : g * f i = a + m^(i+1)*t :=
    Nat.mul_div_cancel' (Nat.modEq_zero_iff_dvd.mp ((md' (i+1)).trans dg))
  have inc (i j : ℕ) (ij : i < j) (_ : j < 2*B) : f i < f j := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le g)
    rw [val,val]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right pm (by omega)) pos) _
  have step (i : ℕ) (_ : i+1 < 2*B) : f (i+1)+b = 2^W*f i := by
    apply Nat.eq_of_mul_eq_mul_left gp
    change g*(f (i+1)+b) = g*(m*f i)
    rw [mul_add,val,mul_left_comm g m,val,mul_comm g b,off,pow_succ m (i+1)]
    change a+m^(i+1)*m*t+a*(m-1) = m*(a+m^(i+1)*t)
    have hm := congrArg (fun x : ℕ => a*x) (Nat.sub_add_cancel pm.le)
    rw [mul_add,mul_one] at hm
    rw [mul_add m,mul_comm m a,←hm]
    ring
  by_contra impossible
  refine no_long_run hg hw h least a cop off cap small f ?_ inc step bad
  intro i hi
  by_contra np
  let j := 2*B-(i+1)
  have len : 2*B = j+(i+1) := by unfold j; omega
  have ee : g*z = a + m^j*(m^(i+1)*t) := by
    rw [eq,len,pow_add,mul_assoc]
  have id : g*(m^j*f i)+a = g*z+m^j*a := by
    rw [mul_left_comm g (m^j),val,ee]
    ring
  have po : 0 < m^j := Nat.pow_pos mp
  have le : z ≤ m^j*f i := by
    apply Nat.le_of_mul_le_mul_left _ gp
    have u : a ≤ m^j*a := Nat.le_mul_of_pos_left _ po
    omega
  have lt : m^j*f i < z+m^j := by
    have u := Nat.mul_lt_mul_of_pos_left ag po
    rw [mul_comm (m^j) g] at u
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le g)
    rw [mul_add]
    omega
  have odd : Odd (f i) := by
    have ev : 2 ∣ m^(i+1)*t := dvd_mul_of_dvd_left
      (dvd_pow (dvd_pow_self 2 hw) (by omega)) t
    have e := val i
    rcases oa with ⟨u,eu⟩
    by_contra no
    have ft : 2 ∣ f i := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp no)
    have ff := dvd_mul_of_dvd_right ft g
    omega
  apply impossible
  refine ⟨W*j,Nat.mul_le_mul_left _ (by omega),f i,odd,?_,?_,np⟩ <;> rw [pow_mul]
  · exact le
  · exact lt

end RigidPeriod

namespace RigidPeriod

theorem forced {P : Finset ℕ} {z K : ℕ} (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (supply : ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 257 → ∀ p ∈ P, t ∣ p+1 → t ∈ P)
    (start : z ∈ P) (big : 257*2^K < z)
    (bad : ∃ k ≤ K, ∃ x : ℕ, Odd x ∧ z ≤ 2^k*x ∧ 2^k*x < z + 2^k ∧ ¬x.Prime) :
    ∃ y ∈ P, ∃ x : ℕ,
      Relation.ReflTransGen (fun i j : ℕ => i ∈ P ∧ j ∈ P ∧ j ∣ i+1) z y ∧
      Odd x ∧ (∃ v : ℕ, y+1=2^v*x) ∧ 257 < x ∧ z ≤ 2^K*x ∧ ¬x.Prime := by
  let good := fun x : ℕ => x ∈ P ∧
    Relation.ReflTransGen (fun i j : ℕ => i ∈ P ∧ j ∈ P ∧ j ∣ i+1) z x
  let pending := fun x : ℕ => ∃ y v : ℕ, good y ∧ y+1=2^v*x
  by_contra no
  have settle (k : ℕ) (hk : k ≤ K) (x : ℕ) (lo : z ≤ 2^k*x)
      (odd : Odd x) (h : good x ∨ pending x) : good x := by
    rcases h with gx | ⟨y,v,gy,eq⟩
    · exact gx
    have le := lo.trans (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : 0<2) hk))
    have gt : 257 < x := by
      by_contra! small
      have m := Nat.mul_le_mul_left (2^K) small
      rw [mul_comm (2^K) 257] at m
      omega
    have px : x.Prime := by
      by_contra nx
      exact no ⟨y,gy.1,x,gy.2,odd,⟨v,eq⟩,gt,le,nx⟩
    have div : x ∣ y+1 := ⟨2^v,eq.trans (mul_comm ..)⟩
    have hx := supply x px (by omega) (by omega) y gy.1 div
    exact ⟨hx,gy.2.tail ⟨gy.1,hx,div⟩⟩
  have step (k : ℕ) : k ≤ K → ∀ x : ℕ, z ≤ 2^k*x → 2^k*x < z + 2^k →
      good x ∨ pending x := by
    induction k with
    | zero =>
      intro _ x lo hi
      simp only [pow_zero,one_mul] at lo hi
      have h : x = z := by omega
      subst x
      exact .inl ⟨start,.refl⟩
    | succ k ih =>
      intro hk x lo hi
      rw [pow_succ,mul_assoc] at lo hi
      have kp : k ≤ K := by omega
      by_cases small : 2^k*(2*x) < z+2^k
      · rcases ih kp (2*x) lo small with g | ⟨y,v,gy,eq⟩
        · obtain ⟨px,nx⟩ := pr _ g.1
          obtain ⟨w,hw⟩ := px.odd_of_ne_two nx
          omega
        · exact .inr ⟨y,v+1,gy,by rw [eq,pow_succ,mul_assoc]⟩
      · have pos : 0 < x := by
          by_contra! h
          rw [show x=0 by omega,mul_zero,mul_zero] at lo
          omega
        let y := 2*x-1
        have ey : y+1=2*x := by unfold y;omega
        have m : 2^k*y + 2^k = 2^k*(2*x) := by rw [←Nat.mul_succ,Nat.succ_eq_add_one,ey]
        have yl : z ≤ 2^k*y := by omega
        have yh : 2^k*y < z+2^k := by omega
        have gy := settle k kp y yl ⟨x-1,by omega⟩ (ih kp y yl yh)
        exact .inr ⟨y,1,gy,by simpa using ey⟩
  obtain ⟨k,hk,x,odd,lo,hi,nx⟩ := bad
  exact nx (pr x (settle k hk x lo odd (step k hk x lo hi)).1).1

end RigidPeriod

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hs _P _path z hz B g W a t bad hg hw h least cop oa ag cap small pos eq big
  let P := (n.primeFactors.erase 2).erase 257
  have pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257 := by
    intro p hp
    obtain ⟨u,v⟩ := mem_erase.mp hp
    obtain ⟨d,e⟩ := mem_erase.mp v
    exact ⟨(Nat.mem_primeFactors.mp e).1,d,u⟩
  have pz : Nat.Prime 257 := by norm_num
  have sets : P = (n.primeFactors.erase 2).filter (fun u => u ∉ ({257}:Finset ℕ)) := by
    ext u; simp only [P,mem_erase,mem_filter,mem_singleton]; exact and_comm
  obtain ⟨hnz,simple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨_,bal⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨pz,hnz,hn.2.ne'⟩) (by norm_num) simple
  rw [←sets] at bal
  have raw : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p m => ⟨(pr p m).1,(pr p m).2.1⟩
  obtain ⟨supply,_⟩ := facts raw (prime_dvd_prime_pow (e:=n.factorization 257) pz) bal
  obtain ⟨b,hb⟩ := (dvd_mul_of_dvd_right h a : g ∣ a*(2^W-1))
  have off : b*g = a*(2^W-1) := (Nat.mul_comm b g).trans hb.symm
  exact RigidPeriod.forced raw (fun u pu nu nz =>
    supply u pu nu (by simpa only [mem_singleton] using nz)) hz big
    (RigidPeriod.bad_ceiling hg hw h least cop off oa ag cap small bad pos eq)
