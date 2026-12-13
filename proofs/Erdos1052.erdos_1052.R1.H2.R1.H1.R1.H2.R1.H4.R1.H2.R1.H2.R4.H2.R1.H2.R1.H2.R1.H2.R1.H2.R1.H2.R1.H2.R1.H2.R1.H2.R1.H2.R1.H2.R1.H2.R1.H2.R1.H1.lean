import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
Take the shortest dyadic scale giving 3 times the scale times X
at least 2L. Move the largest remaining prime to V while the cut
requires it and the prime occurs once. Reaching the requested scale
bounds the exponent using the first product inequality. Stopping
at a repeated prime bounds it using the second one. The latter
case uses a uniform estimate for the two prime counts on either
side and the elementary comparison of the fifth power of 3 with
the eighth power of 2.
-/

namespace PowerPrice
open Finset

theorem chooseCut {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ∃ U V : ℕ, m=U*V ∧
      (∀ p ∈ U.primeFactors, ∀ q ∈ V.primeFactors, p<q) ∧
      V.primeFactors.card ≤ k ∧
      (∀ q ∈ V.primeFactors, V.factorization q=1) ∧
      (V.primeFactors.card=k ∨
        ∀ q ∈ U.primeFactors, ∃ p : ℕ, p.Prime ∧ p^2 ∣ m ∧ q≤p) := by
  induction k with
  | zero =>
    refine ⟨m,1,by simp,by simp,by simp,by simp,Or.inl (by simp)⟩
  | succ k ih =>
    obtain ⟨U,V,eq,sep,bd,one,done⟩ := ih
    by_cases covered : ∀ q ∈ U.primeFactors, ∃ p : ℕ, p.Prime ∧ p^2 ∣ m ∧ q≤p
    · exact ⟨U,V,eq,sep,bd.trans (Nat.le_succ k),one,Or.inr covered⟩
    have size := done.resolve_right covered
    have ne : U.primeFactors.Nonempty := by
      by_contra h
      exact covered (fun q hq => (h ⟨q,hq⟩).elim)
    let p := U.primeFactors.max' ne
    have pu : p ∈ U.primeFactors := max'_mem _ ne
    have pp := Nat.prime_of_mem_primeFactors pu
    have top (q : ℕ) (hq : q ∈ U.primeFactors) : q ≤ p := le_max' _ q hq
    have single : ¬ p^2 ∣ m := fun h => covered (fun q hq => ⟨p,pp,h,top q hq⟩)
    obtain ⟨C,hC⟩ := Nat.dvd_of_mem_primeFactors pu
    have total : m=C*(p*V) := by rw [eq,hC]; ring
    have un : U≠0 := left_ne_zero_of_mul (show U*V≠0 by rw [←eq]; exact hm.ne')
    have vn : V≠0 := right_ne_zero_of_mul (show U*V≠0 by rw [←eq]; exact hm.ne')
    have fresh : p ∉ V.primeFactors := fun h => (lt_irrefl p) (sep p pu p h)
    have union : (p*V).primeFactors = insert p V.primeFactors := by
      rw [Nat.primeFactors_mul pp.ne_zero vn,pp.primeFactors,singleton_union]
    have sz : (p*V).primeFactors.card = k+1 := by rw [union,card_insert_of_notMem fresh,size]
    refine ⟨C,p*V,total,?_,sz.le,?_,Or.inl sz⟩
    · intro q hq r hr
      have qu : q ∈ U.primeFactors := Nat.primeFactors_mono
        (show C∣U by rw [hC]; exact dvd_mul_left ..) un hq
      rw [union,mem_insert] at hr
      rcases hr with hr|rv
      · subst r
        apply lt_of_le_of_ne (top q qu)
        intro isP
        have pc : p∣C := isP ▸ Nat.dvd_of_mem_primeFactors hq
        apply single
        rw [eq,hC,pow_two]
        exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_refl p) pc) _
      · exact sep q qu r rv
    · intro q hq
      rw [union,mem_insert] at hq
      rw [Nat.factorization_mul pp.ne_zero vn,Finsupp.add_apply]
      rcases hq with hq|qv
      · subst q
        have pv : ¬ p∣V := fun h => fresh (Nat.mem_primeFactors.mpr ⟨pp,h,vn⟩)
        rw [Nat.factorization_eq_zero_of_not_dvd pv,add_zero]
        simpa using Nat.factorization_pow_self (n:=1) pp
      · have qp := Nat.prime_of_mem_primeFactors qv
        have qnp : ¬q∣p := fun h => fresh ((Nat.prime_dvd_prime_iff_eq qp pp).mp h ▸ qv)
        rw [Nat.factorization_eq_zero_of_not_dvd qnp,one q qv,zero_add]

end PowerPrice

namespace PowerPrice
open Finset

theorem counts {m U V : ℕ} (hm : 0 < m) (eq : m=U*V)
    (sep : ∀ p ∈ U.primeFactors,∀ q ∈ V.primeFactors,p < q)
    (sv : ∀ q∈V.primeFactors,V.factorization q=1) :
    m.primeFactors.card=U.primeFactors.card+V.primeFactors.card ∧
    m.divisors.card=U.divisors.card*V.divisors.card ∧
    V.divisors.card=2^V.primeFactors.card ∧
    (∑ p ∈ V.primeFactors,V.factorization p)=V.primeFactors.card ∧
    2^m.primeFactors.card ≤ m.divisors.card := by
  have nz : U*V≠0 := by rw [←eq]; exact hm.ne'
  have un := left_ne_zero_of_mul nz
  have vn := right_ne_zero_of_mul nz
  have apart : Disjoint U.primeFactors V.primeFactors := by
    exact disjoint_left.mpr fun {p} pu pv => (lt_irrefl p) (sep p pu p pv)
  have cp : U.Coprime V := by
    by_contra h
    obtain ⟨p,pr,pu,pv⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact disjoint_left.mp apart (Nat.mem_primeFactors.mpr ⟨pr,pu,un⟩)
      (Nat.mem_primeFactors.mpr ⟨pr,pv,vn⟩)
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [eq,Nat.primeFactors_mul un vn,card_union_of_disjoint apart]
  · rw [eq,cp.card_divisors_mul]
  · rw [Nat.card_divisors vn,←prod_const]
    exact prod_congr rfl fun p hp => by rw [sv p hp]
  · calc
      _ = ∑ _p ∈ V.primeFactors, (1:ℕ) := sum_congr rfl sv
      _ = _ := by simp
  · rw [Nat.card_divisors hm.ne',←prod_const]
    apply prod_le_prod'
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    have h : 1 ≤ m.factorization p := by
      rw [←pr.pow_dvd_iff_le_factorization hm.ne',pow_one]
      exact Nat.dvd_of_mem_primeFactors hp
    exact Nat.succ_le_succ h

end PowerPrice

/- A uniform price bound from a linear and a geometric lower bound on Q. -/
namespace PowerPrice

theorem numeric {R s Q : ℕ} (hr : 1 ≤ R) (hs : s ≤ R) (hq : 16*R < Q)
    (hq' : 2^R ≤ Q) : 256*((s+2)*(R-s))^2 ≤ 121*(R*Q) := by
  have am : 4*((s+2)*(R-s)) ≤ (R+2)^2 := by
    have app : (s+2)+(R-s) = R+2 := by omega
    rw [←app]
    generalize s+2 = x
    generalize R-s = y
    suffices (4:ℤ)*(x*y) ≤ (x+y)^2 by exact_mod_cast this
    nlinarith only [sq_nonneg ((x:ℤ) - y)]
  have goal : 16*(R+2)^4 ≤ 121*(R*Q) := by
    rcases le_or_gt R 6 with small|large
    · have base : (R+2)^2 ≤ 11*R := by interval_cases R <;> decide
      have sq := Nat.pow_le_pow_left base 2
      have mul := Nat.mul_le_mul_left R hq.le
      nlinarith only [sq,mul]
    · have grow (n : ℕ) (hn : 7 ≤ n) :
          16*(n+2)^4 ≤ 121*(n*2^n) := by
        induction n, hn using Nat.le_induction with
        | base => decide
        | succ n hn ih =>
          have ratio : 8*(n+3) ≤ 9*(n+2) := by omega
          have fourth : (n+3)^4 ≤ 2*(n+2)^4 := by
            have h := Nat.pow_le_pow_left ratio 4
            rw [mul_pow,mul_pow] at h
            norm_num at h
            omega
          rw [pow_succ 2 n]
          nlinarith only [fourth,ih,Nat.zero_le (2^n)]
      exact (grow R large).trans (Nat.mul_le_mul_left 121 (Nat.mul_le_mul_left R hq'))
  nlinarith only [Nat.pow_le_pow_left am 2,goal]

end PowerPrice

namespace PowerPrice

theorem threshold {L X : ℕ} (hp : 0 < X) (lp : X ≤ L) :
    ∃ k : ℕ, 2*L ≤ 3*2^k*X ∧ 3*2^k*X ≤ 4*L ∧
      ∀ j, j<k → 3*2^j*X < 2*L := by
  have h : ∃ k : ℕ, 2*L ≤ 3*2^k*X := ⟨2*L, by
    have a : 2*L < 2^(2*L) := Nat.lt_two_pow_self
    exact le_trans (by omega) (Nat.le_mul_of_pos_right _ hp)⟩
  have cut (j : ℕ) (hj : j < Nat.find h) : 3*2^j*X < 2*L :=
    lt_of_not_ge (Nat.find_min h hj)
  refine ⟨Nat.find h, Nat.find_spec h, ?_, cut⟩
  cases hk : Nat.find h with
  | zero => simp; omega
  | succ j =>
    have b := cut j (by omega)
    rw [pow_succ, show 3*(2^j*2)*X=2*(3*2^j*X) by ring]
    omega

theorem oneScale {m T Q R L X : ℕ} (h : m ≤ 2^T) (small : Q ≤ 16*R)
    (cap : R*Q*X^2 ≤ L^2) : m^(Q*X) ≤ 2^(4*T*L) := by
  have a : Q*X ≤ 4*L := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    nlinarith [Nat.mul_le_mul_right (Q*X^2) small]
  refine le_trans (Nat.pow_le_pow_left h _) ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.mul_le_mul_left T a])

theorem fullScale {m T Q R L D H s X : ℕ} (lp : 0<L)
    (cap : R*Q*X^2 ≤ L^2) (hr : 1 ≤ R) (hs : s ≤ R)
    (eq : Q=D*H) (hh : 2*L ≤ 3*H*X) (hup : 3*H*X ≤ 4*L)
    (split : m^(2*D*H)≤2^((2*H+D*(2+s))*T)) : m^(Q*X) ≤ 2^(4*T*L) := by
  have ca : 2*(D*R*X) ≤ 3*L := by
    apply Nat.le_of_mul_le_mul_right _ lp
    rw [eq] at cap
    nlinarith [Nat.mul_le_mul_left (D*R*X) hh]
  have cb : D*(2+s)*X ≤ 3*(D*R*X) := by
    nlinarith [Nat.mul_le_mul_left (D*X) (show 2+s ≤ 3*R by omega)]
  have cc : (2*H+D*(2+s))*X ≤ 8*L := by nlinarith
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul, ← pow_mul, show Q*X*2=2*D*H*X by rw [eq]; ring, pow_mul m]
  refine le_trans (Nat.pow_le_pow_left split _) ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.mul_le_mul_right T cc])

theorem partialScale {m T Q L D H s r X : ℕ} (dp : 0<D)
    (eq : Q=D*H) (hh : 3*H*X < 2*L) (num : 16*((s+2)*r)*X ≤ 11*L)
    (h : m^(2*D*Q)≤2^(2*T*Q)*3^(6*T*r*(D*(2+s)))) : m^(Q*X) ≤ 2^(4*T*L) := by
  have ct : (10*H + 48*((s+2)*r))*X ≤ 40*L := by nlinarith
  apply (Nat.pow_le_pow_iff_left (by positivity : 2*D*5 ≠ 0)).mp
  rw [← pow_mul, show Q*X*(2*D*5) = (2*D*Q)*(5*X) by ring, pow_mul m]
  refine le_trans (Nat.pow_le_pow_left h (5*X)) ?_
  rw [mul_pow, ← pow_mul 3, show 6*T*r*(D*(2+s))*(5*X)=5*(6*T*r*(D*(2+s))*X) by ring, pow_mul 3]
  refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (by decide : (3:ℕ)^5 ≤ 2^8) _)) ?_
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [eq]
  calc
    _ = T*D*((10*H + 48*((s+2)*r))*X) := by ring
    _ ≤ T*D*(40*L) := Nat.mul_le_mul_left _ ct
    _ = _ := by ring
end PowerPrice

namespace PowerPrice
open Finset

theorem uniform :
  ∀ m T:ℕ, 1 < m →
  (∀ U V:ℕ,m=U*V→(∀ p∈U.primeFactors,∀ q∈V.primeFactors,p<q)→
  let D:=U.divisors.card
  let H:=V.divisors.card
  let K:=∑ p∈V.primeFactors,V.factorization p
  let Q:=m.divisors.card
  let r:=U.primeFactors.card
  U^H≤2^T∧V^(2*D)≤2^(2*T)*U^(K*D)∧m^(2*D*H)≤2^((2*H+D*(2+K))*T)∧
  ((∀ q∈U.primeFactors,∃ p:ℕ,p.Prime∧p^2∣m∧q≤p)→
    U^Q≤3^(6*T*r)∧m^(2*D*Q)≤2^(2*T*Q)*3^(6*T*r*(D*(2+K))))) →
  let Q:=m.divisors.card
  ∀ X L:ℕ,0<X→m.primeFactors.card*Q*X^2≤L^2→m^(Q*X)≤2^(4*T*L) := by
  intro m T hm splits
  dsimp only
  intro X L hx cap
  have mp : 0 < m := by omega
  have hr : 1 ≤ m.primeFactors.card := by
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact card_pos.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,d,mp.ne'⟩⟩
  have hq : 0 < m.divisors.card :=
    card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,mp.ne'⟩⟩
  by_cases small : m.divisors.card ≤ 16*m.primeFactors.card
  · have h := (splits m 1 (mul_one m).symm (by simp)).1
    simp at h
    exact oneScale h small cap
  have xl : X ≤ L := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    exact le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hr hq)) cap
  obtain ⟨k,lo,hi,cut⟩ := threshold hx xl
  obtain ⟨U,V,eq,sep,sk,sv,ec⟩ := chooseCut mp k
  obtain ⟨rs,qd,hv,ks,exp⟩ := counts mp eq sep sv
  have ss : V.primeFactors.card ≤ m.primeFactors.card := by omega
  obtain ⟨_,_,h,b⟩ := splits U V eq sep
  by_cases sk' : V.primeFactors.card = k
  · rw [ks] at h
    rw [← sk', ← hv] at lo hi
    exact fullScale (lt_of_lt_of_le hx xl) cap hr ss qd lo hi h
  have cn := (b (ec.resolve_left sk')).2
  rw [ks] at cn
  have hl := cut _ (lt_of_le_of_ne sk sk')
  rw [← hv] at hl
  have nd := numeric hr ss (lt_of_not_ge small) exp
  rw [show m.primeFactors.card - V.primeFactors.card = U.primeFactors.card by omega] at nd
  have num : 16*((V.primeFactors.card+2)*U.primeFactors.card)*X ≤ 11*L := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    nlinarith [Nat.mul_le_mul_right (X^2) nd]
  have dp : 0 < U.divisors.card := Nat.pos_of_ne_zero fun e => by simp [qd,e] at hq
  exact partialScale dp qd hl num cn
end PowerPrice

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := PowerPrice.uniform
