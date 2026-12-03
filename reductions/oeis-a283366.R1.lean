import OMAStatements.S_oeis_a283366

/-! Reduction of Zhi-Wei Sun's conjecture in OEIS A283366.
The registered triple count is due to @azmiozgen. The binary fixed-level norm
identity and square/power-of-two disjunction are discussed in desk note 1011565.
Here conjugate norm products produce two distinct counted triples, and all
thirteen exceptional counts are checked by exact bounded integer square tests. -/

namespace OMA.R_oeis_a283366_R1

private theorem norm_identity (x y z : ℤ) :
    55*(x^2+y^2+2*z^2)-10*(2*x+y+z)^2 =
      (2*x+y-10*z)^2+11*(x-2*y)^2 := by ring

private theorem lift_orbit (N L u v : ℤ) (eq : v^2+11*u^2=5*(11*N-2*L^2)) :
    ∃ x y z : ℤ, x^2+y^2+2*z^2=N ∧ 2*x+y+z=L ∧ (x-2*y)^2=u^2 ∧ (2*x+y-10*z)^2=v^2 := by
  have d11 : (11:ℤ) ∣ (v-L)*(v+L) := ⟨5*N-L^2-u^2,by nlinarith only [eq]⟩
  have orient11 : ∃ w : ℤ, w^2=v^2 ∧ (11:ℤ) ∣ L-w := by
    rcases (show Prime (11:ℤ) by norm_num).dvd_mul.mp d11 with h|h
    · exact ⟨v,rfl,by omega⟩
    · exact ⟨-v,by ring,by omega⟩
  obtain ⟨w,hw,hw11⟩ := orient11
  have d5 : (5:ℤ) ∣ (w-2*u)*(w+2*u) :=
    ⟨11*N-2*L^2-3*u^2,by nlinarith only [hw,eq]⟩
  have orient5 : ∃ t : ℤ, t^2=u^2 ∧ (5:ℤ) ∣ w-2*t := by
    rcases (show Prime (5:ℤ) by norm_num).dvd_mul.mp d5 with h|h
    · exact ⟨u,rfl,h⟩
    · exact ⟨-u,by ring,by omega⟩
  obtain ⟨t,ht,ht5⟩ := orient5
  let z := (L-w)/11
  let y := (L-z-2*t)/5
  let x := t+2*y
  have hz : 11*z=L-w := by dsimp [z]; omega
  have hy : 5*y=L-z-2*t := by dsimp [y]; omega
  have l : 2*x+y+z=L := by dsimp [x]; omega
  have wt : 2*x+y-10*z=w := by omega
  have ut : x-2*y=t := by dsimp [x]; ring
  have total := norm_identity x y z
  rw [l,wt,ut,hw,ht] at total
  exact ⟨x,y,z,by linarith only [total,eq],l,by rw [ut,ht],by rw [wt,hw]⟩

private theorem coord_bound {x y z : ℤ} {n : ℕ}
    (eq : x^2+y^2+2*z^2=(2*n+1:ℕ)) :
    (-(2*(n:ℤ)+1) ≤ x ∧ x ≤ 2*n+1) ∧
    (-(2*(n:ℤ)+1) ≤ y ∧ y ≤ 2*n+1) ∧
    (-(2*(n:ℤ)+1) ≤ z ∧ z ≤ 2*n+1) := by
  push_cast at eq
  have coord (t : ℤ) (h : t^2 ≤ 2*(n:ℤ)+1) :
      -(2*(n:ℤ)+1) ≤ t ∧ t ≤ 2*n+1 := by
    have discrete (s : ℤ) : 0 ≤ s*(s-1) := by
      by_cases pos : 0 < s
      · exact mul_nonneg (by omega) (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hp := discrete t
    have hm := discrete (-t)
    constructor <;> nlinarith only [hp,hm,h]
  exact ⟨coord x (by nlinarith [sq_nonneg y,sq_nonneg z]),
    coord y (by nlinarith [sq_nonneg x,sq_nonneg z]),
    coord z (by nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z])⟩

open OMA.S_oeis_a283366

private theorem two_of_multiple (n : ℕ) (k : ℤ)
    (allowed : IsSquare (11*k) ∨ ∃ j : ℕ, 11*k=2^j)
    (rep : ∃ x y z : ℤ, x^2+y^2+2*z^2=2*(n:ℤ)+1 ∧ 2*x+y+z=11*k) : 1 < a n := by
  classical
  obtain ⟨x,y,z,hq,hl⟩ := rep
  unfold a
  apply Finset.one_lt_card.mpr
  let B : ℤ := 2*(n:ℤ)+1
  let box := Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B
  let good (t : ℤ × ℤ × ℤ) := t.1^2+t.2.1^2+2*t.2.2^2=B ∧
    (IsSquare (2*t.1+t.2.1+t.2.2) ∨ ∃ j : ℕ, 2*t.1+t.2.1+t.2.2=2^j)
  have mem (r s t : ℤ) (eq : r^2+s^2+2*t^2=B) (lin : 2*r+s+t=11*k) :
      (r,s,t) ∈ box.filter good := by
    have eq' : r^2+s^2+2*t^2=(2*n+1:ℕ) := by dsimp [B] at eq; exact_mod_cast eq
    obtain ⟨hr,hs,ht⟩ := coord_bound eq'
    apply Finset.mem_filter.mpr
    refine ⟨?_,eq,lin ▸ allowed⟩
    simpa [box,B,Finset.mem_product,Finset.mem_Icc] using And.intro hr (And.intro hs ht)
  have nq : (8*k-x)^2+(4*k-y)^2+2*(2*k-z)^2=B := by
    dsimp [B]
    linear_combination hq - 8*k*hl
  have ne : (x,y,z) ≠ (8*k-x,4*k-y,2*k-z) := by
    intro equal
    have ex : x = 8*k-x := congrArg Prod.fst equal
    have ey : y = 4*k-y := congrArg (fun T : ℤ × ℤ × ℤ => T.2.1) equal
    have ez : z = 2*k-z := congrArg (fun T : ℤ × ℤ × ℤ => T.2.2) equal
    have hx : x=4*k := by omega
    have hy : y=2*k := by omega
    have hz : z=k := by omega
    rw [hx,hy,hz] at hq
    ring_nf at hq
    omega
  have pair := And.intro (mem x y z hq hl) (mem _ _ _ nq (by linarith))
  simp only [box,B,good] at pair
  push_cast
  exact ⟨_,pair.1,_,pair.2,ne⟩

open Classical







private theorem in_pool (n : ℕ) (x y z L : ℤ)
    (eq : x^2+y^2+2*z^2=2*(n:ℤ)+1) (lin : 2*x+y+z=L) (allowed : (fun L : ℤ => IsSquare L ∨ ∃ j : ℕ, L = 2^j) L) :
    (x,y,z) ∈ (fun n : ℕ =>
  let B : ℤ := 2*(n:ℤ)+1
  ((Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).filter
    (fun T : ℤ × ℤ × ℤ => T.1^2+T.2.1^2+2*T.2.2^2=B ∧ (fun L : ℤ => IsSquare L ∨ ∃ j : ℕ, L = 2^j) (2*T.1+T.2.1+T.2.2)))) n := by
  classical
  have eq' : x^2+y^2+2*z^2=(2*n+1:ℕ) := by exact_mod_cast eq
  obtain ⟨hx,hy,hz⟩ := coord_bound eq'
  refine Finset.mem_filter.mpr ⟨?_,eq,lin ▸ allowed⟩
  simpa [Finset.mem_product,Finset.mem_Icc] using And.intro hx (And.intro hy hz)

private theorem card_pool (n : ℕ) : ((fun n : ℕ =>
  let B : ℤ := 2*(n:ℤ)+1
  ((Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).filter
    (fun T : ℤ × ℤ × ℤ => T.1^2+T.2.1^2+2*T.2.2^2=B ∧ (fun L : ℤ => IsSquare L ∨ ∃ j : ℕ, L = 2^j) (2*T.1+T.2.1+T.2.2)))) n).card=OMA.S_oeis_a283366.a n := by
  classical
  simp [OMA.S_oeis_a283366.a]

private theorem distinct_orbits (n : ℕ) (L u v M r s : ℤ) (hl : (fun L : ℤ => IsSquare L ∨ ∃ j : ℕ, L = 2^j) L) (hm : (fun L : ℤ => IsSquare L ∨ ∃ j : ℕ, L = 2^j) M)
    (h : (fun (n : ℕ) (L u v : ℤ) =>
  v^2 + 11*u^2 = 5*(11*(2*(n:ℤ)+1)-2*L^2)) n L u v) (h' : (fun (n : ℕ) (L u v : ℤ) =>
  v^2 + 11*u^2 = 5*(11*(2*(n:ℤ)+1)-2*L^2)) n M r s) (ne : M ≠ L ∨ r^2 ≠ u^2) :
    1 < OMA.S_oeis_a283366.a n := by
  classical
  obtain ⟨x,y,z,eq,li,hu,_⟩ := lift_orbit _ _ _ _ h
  obtain ⟨x',y',z',eq',li',hr,_⟩ := lift_orbit _ _ _ _ h'
  rw [← card_pool]
  refine Finset.one_lt_card.mpr ⟨_,in_pool _ _ _ _ _ eq li hl,_,in_pool _ _ _ _ _ eq' li' hm,?_⟩
  intro he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  rcases ne with hn|hn
  · exact hn (li'.symm.trans li)
  · exact hn (hr.symm.trans hu)

private theorem automatic (n : ℕ) (hw : (fun n : ℕ => ∃ L : ℤ, (fun L : ℤ => IsSquare L ∨ ∃ j : ℕ, L = 2^j) L ∧
  ((fun (n : ℕ) (L : ℤ) => ∃ b c d e : ℤ, b*c*d*e ≠ 0 ∧
  (b^2+11*c^2)*(d^2+11*e^2) = 5*(11*(2*(n:ℤ)+1)-2*L^2)) n L ∨ ∃ u v : ℤ, (fun (n : ℕ) (L u v : ℤ) =>
  v^2 + 11*u^2 = 5*(11*(2*(n:ℤ)+1)-2*L^2)) n L u v ∧ (11 ∣ L ∨ (5 ∣ u ∧ u ≠ 0)))) n) : 1 < OMA.S_oeis_a283366.a n := by
  classical
  obtain ⟨L,hl,hs|⟨u,v,hn,hr⟩⟩ := hw
  · obtain ⟨b,c,d,e,ne,prod⟩ := hs
    apply distinct_orbits n L (b*e+c*d) (b*d-11*c*e) L (c*d-b*e) (b*d+11*c*e) hl hl
    · rw [← prod]
      ring
    · rw [← prod]
      ring
    · right
      intro h
      apply ne
      nlinarith only [h]
  · obtain ⟨x,y,z,eq,li,hu,_⟩ := lift_orbit _ _ _ _ hn
    rcases hr with ⟨k,hk⟩|⟨hu5,hu0⟩
    · exact two_of_multiple _ k (hk ▸ hl) ⟨x,y,z,eq,li.trans hk⟩
    · have e : x-2*y=u ∨ x-2*y= -u := sq_eq_sq_iff_eq_or_eq_neg.mp hu
      have hd : 5 ∣ x-2*y := by rcases e with h|h <;> omega
      obtain ⟨k,hk⟩ := hd
      have kn : k ≠ 0 := by rcases e with h|h <;> omega
      have eq' : (x-2*k)^2+(y+4*k)^2+2*z^2=2*(n:ℤ)+1 := by
        linear_combination eq - 4*k*hk
      rw [← card_pool]
      refine Finset.one_lt_card.mpr ⟨_,in_pool _ _ _ _ _ eq li hl,_,
        in_pool n (x-2*k) (y+4*k) z L eq' (by linarith) hl,?_⟩
      intro he
      have := congrArg Prod.fst he
      change x=x-2*k at this
      omega

/-- At level one, factor 15 from the binary norm. The two second coordinates
have absolute values 22t+1 and 22t+9. -/
theorem quadratic_family (t : ℕ) : 1 < OMA.S_oeis_a283366.a (66*t^2+30*t+9) := by
  apply automatic
  refine ⟨1,Or.inl ⟨1,by decide⟩,Or.inl ⟨2,1,22*(t:ℤ)+5,2,?_,?_⟩⟩
  · positivity
  · push_cast
    ring

private theorem divide_norm (p b c u v : ℤ) (hp : Prime p) (hn : p=b^2+11*c^2)
    (hc : ¬p ∣ c) (hm : p ∣ v^2+11*u^2) :
    ∃ d e : ℤ, p*(d^2+11*e^2)=v^2+11*u^2 := by
  obtain ⟨s,hs⟩ := hm
  have prod : p ∣ (b*u-c*v)*(b*u+c*v) := by
    refine ⟨u^2-c^2*s,?_⟩
    linear_combination -c^2*hs - u^2*hn
  have sign : ∃ C : ℤ, C^2=c^2 ∧ ¬p ∣ C ∧ p ∣ b*u-C*v := by
    rcases hp.dvd_mul.mp prod with h|h
    · exact ⟨c,rfl,hc,h⟩
    · exact ⟨-c,by ring,by simpa using hc,by simpa using h⟩
  obtain ⟨C,hC,nondiv,e,he⟩ := sign
  have hd : p ∣ C*(b*v+11*C*u) := by
    refine ⟨u-b*e,?_⟩
    linear_combination -b*he - u*hn + 11*u*hC
  obtain ⟨d,hd'⟩ := (hp.dvd_mul.mp hd).resolve_left nondiv
  refine ⟨d,e,mul_left_cancel₀ hp.ne_zero ?_⟩
  calc
    p*(p*(d^2+11*e^2)) = (p*d)^2+11*(p*e)^2 := by ring
    _ = (b*v+11*C*u)^2+11*(b*u-C*v)^2 := by rw [←hd',←he]
    _ = p*(v^2+11*u^2) := by
      linear_combination (v^2+11*u^2)*(11*hC-hn)

/-- Any (fun (n : ℕ) (L u v : ℤ) =>
  v^2 + 11*u^2 = 5*(11*(2*(n:ℤ)+1)-2*L^2)) level whose shifted odd norm has a prime divisor itself
(fun (n : ℕ) (L u v : ℤ) =>
  v^2 + 11*u^2 = 5*(11*(2*(n:ℤ)+1)-2*L^2)) by two nonzero coordinates of the principal form supplies twins. -/
private theorem principal_twins (n : ℕ) (L u v b c : ℤ) (hl : (fun L : ℤ => IsSquare L ∨ ∃ j : ℕ, L = 2^j) L)
    (h : (fun (n : ℕ) (L u v : ℤ) =>
  v^2 + 11*u^2 = 5*(11*(2*(n:ℤ)+1)-2*L^2)) n L u v) (hb : b ≠ 0) (hc : c ≠ 0)
    (hp : Prime (b^2+11*c^2)) (dv : (b^2+11*c^2) ∣ v^2+11*u^2) :
    (fun n : ℕ => ∃ L : ℤ, (fun L : ℤ => IsSquare L ∨ ∃ j : ℕ, L = 2^j) L ∧
  ((fun (n : ℕ) (L : ℤ) => ∃ b c d e : ℤ, b*c*d*e ≠ 0 ∧
  (b^2+11*c^2)*(d^2+11*e^2) = 5*(11*(2*(n:ℤ)+1)-2*L^2)) n L ∨ ∃ u v : ℤ, (fun (n : ℕ) (L u v : ℤ) =>
  v^2 + 11*u^2 = 5*(11*(2*(n:ℤ)+1)-2*L^2)) n L u v ∧ (11 ∣ L ∨ (5 ∣ u ∧ u ≠ 0)))) n := by
  let p := b^2+11*c^2
  have pbig : 5<p := by dsimp [p]; nlinarith only [sq_pos_of_ne_zero hc,sq_nonneg b]
  have hcp : ¬ p ∣ c := by
    intro bad
    have hdiv : p ∣ |c| := (dvd_abs p c).mpr bad
    have low := Int.le_of_dvd (abs_pos.mpr hc) hdiv
    rcases le_or_gt 0 c with pos|neg
    · rw [abs_of_nonneg pos] at low
      dsimp [p] at low
      nlinarith only [sq_nonneg (c-1),sq_nonneg b,low,pos,sq_pos_of_ne_zero hc]
    · rw [abs_of_neg neg] at low
      dsimp [p] at low
      nlinarith only [sq_nonneg (c+1),sq_nonneg b,low,neg,sq_pos_of_ne_zero hc]
  obtain ⟨d,e,original⟩ := divide_norm p b c u v hp rfl hcp dv
  have product := original.trans h
  have p5 : ¬ (5:ℤ) ∣ p := by
    intro hd
    rcases hd with ⟨k,hk⟩
    have alt := hp.irreducible.isUnit_or_isUnit hk
    norm_num [Int.isUnit_iff] at alt
    rcases alt with a|a <;> omega
  have nz : 5*(11*(2*(n:ℤ)+1)-2*L^2) ≠ 0 := by omega
  have five : (5:ℤ) ∣ p*(d^2+11*e^2) := ⟨_,product⟩
  have f5 : Prime (5:ℤ) := by norm_num
  have div := (f5.dvd_mul.mp five).resolve_left p5
  refine ⟨L,hl,?_⟩
  by_cases de : d=0
  · subst d
    have ef : (5:ℤ) ∣ e := by
      simp only [zero_pow (by decide : 2 ≠ 0),zero_add] at div
      exact f5.dvd_of_dvd_pow ((f5.dvd_mul.mp div).resolve_left (by decide))
    have en : e ≠ 0 := by rintro rfl; simp at product; omega
    right
    refine ⟨b*e,-11*c*e,?_,Or.inr ⟨dvd_mul_of_dvd_right ef b,mul_ne_zero hb en⟩⟩
    change _ = 5*(11*(2*(n:ℤ)+1)-2*L^2)
    rw [← product]
    dsimp [p]
    ring
  by_cases ee : e=0
  · subst e
    have df : (5:ℤ) ∣ d := by
      simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at div
      exact f5.dvd_of_dvd_pow div
    right
    refine ⟨c*d,b*d,?_,Or.inr ⟨dvd_mul_of_dvd_right df c,mul_ne_zero hc de⟩⟩
    change _ = 5*(11*(2*(n:ℤ)+1)-2*L^2)
    rw [← product]
    dsimp [p]
    ring
  exact Or.inl ⟨b,c,d,e,mul_ne_zero (mul_ne_zero (mul_ne_zero hb hc) de) ee,product⟩

private theorem abs_sq (x : ℤ) : (x.natAbs:ℤ)^2=x^2 := by simp [sq_abs]

private theorem listed_lift (n : ℕ) (L0 U0 V0 : ℕ) (x0 y0 z0 : ℤ)
    (bound : n ≤ 15881)
    (cert : ∀ s : Fin 30, ∀ u : Fin 400,
      let l := if s.val < 21 then s.val^2 else 2^(s.val-21)
      let M := 55*(2*n+1)
      let w := Nat.sqrt (M-10*l^2-11*u.val^2)
      w^2+11*u.val^2+10*l^2=M → l=L0 ∧ u.val=U0 ∧ w=V0)
    (hbase : x0^2+y0^2+2*z0^2=2*(n:ℤ)+1)
    (hlev : 2*x0+y0+z0=(L0:ℤ)) (ha : (fun L : ℤ => IsSquare L ∨ ∃ j : ℕ, L = 2^j) (L0:ℤ))
    (hu : (x0-2*y0)^2=(U0:ℤ)^2) (hv : (2*x0+y0-10*z0)^2=(V0:ℤ)^2)
    (hnL : ¬ (11:ℤ) ∣ (L0:ℤ)) (hnU : U0=0 ∨ ¬(5:ℤ) ∣ (U0:ℤ)) :
    OMA.S_oeis_a283366.a n = 1 := by
  classical
  rw [← card_pool, Finset.card_eq_one]
  refine ⟨(x0,y0,z0),?_⟩
  apply Finset.ext
  rintro ⟨x,y,z⟩
  rw [Finset.mem_singleton]
  constructor
  · intro mem
    obtain ⟨_,h,ad⟩ := Finset.mem_filter.mp mem
    change x^2+y^2+2*z^2=2*(n:ℤ)+1 at h
    change (fun L : ℤ => IsSquare L ∨ ∃ j : ℕ, L = 2^j) (2*x+y+z) at ad
    let l := (2*x+y+z).natAbs
    let u := (x-2*y).natAbs
    let v := (2*x+y-10*z).natAbs
    have hn : v^2+11*u^2+10*l^2=55*(2*n+1) := by
      have e := norm_identity x y z
      rw [h] at e
      have hc : (v:ℤ)^2+11*(u:ℤ)^2+10*(l:ℤ)^2=55*(2*(n:ℤ)+1) := by
        dsimp [v,u,l]
        rw [abs_sq,abs_sq,abs_sq]
        linarith only [e]
      exact_mod_cast hc
    have ub : u<400 := by
      by_contra! bad
      have := Nat.pow_le_pow_left bad 2
      omega
    have lb : l<420 := by
      by_contra! bad
      have := Nat.pow_le_pow_left bad 2
      omega
    obtain ⟨s,sl⟩ : ∃ s : Fin 30, (if s.val<21 then s.val^2 else 2^(s.val-21))=l := by
      rcases ad with ⟨t,ht⟩|⟨j,hj⟩
      · have et : l=t.natAbs^2 := by simp [l,ht,pow_two,Int.natAbs_mul]
        have st : t.natAbs<21 := by
          by_contra! bad
          have := Nat.pow_le_pow_left bad 2
          omega
        exact ⟨⟨t.natAbs,by omega⟩,by simpa [st] using et.symm⟩
      · have ej : l=2^j := by simp [l,hj,Int.natAbs_pow]
        have sj : j<9 := by
          by_contra! bad
          have := Nat.pow_le_pow_right (by decide : 0 < 2) bad
          omega
        refine ⟨⟨21+j,by omega⟩,?_⟩
        simpa using ej.symm
    have sv : Nat.sqrt (55*(2*n+1)-10*l^2-11*u^2)=v := by
      rw [show 55*(2*n+1)-10*l^2-11*u^2=v^2 by omega,Nat.sqrt_eq']
    have use := cert s ⟨u,ub⟩
    dsimp only at use
    rw [sl,sv] at use
    obtain ⟨el,eu,ev⟩ := use hn
    have lpos : 0 ≤ 2*x+y+z := by
      rcases ad with ⟨t,ht⟩|⟨j,hj⟩
      · rw [ht]; exact mul_self_nonneg _
      · rw [hj]; positivity
    have li : 2*x+y+z=(L0:ℤ) := by
      rw [← el]
      simp [l,abs_of_nonneg lpos]
    have sqU : (x-2*y)^2=(x0-2*y0)^2 := by rw [hu,← eu,← abs_sq (x-2*y)]
    have sqV : (2*x+y-10*z)^2=(2*x0+y0-10*z0)^2 := by rw [hv,← ev,← abs_sq (2*x+y-10*z)]
    have vEq : 2*x+y-10*z=2*x0+y0-10*z0 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp sqV with a|b
      · exact a
      · omega
    have uEq : x-2*y=x0-2*y0 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp sqU with a|b
      · exact a
      · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu with h|h <;> rcases hnU with hz|hz <;> omega
    have : x=x0 := by omega
    have : y=y0 := by omega
    have : z=z0 := by omega
    simp_all only
  · intro he
    rw [he]
    exact in_pool _ _ _ _ _ hbase hlev ha

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
private theorem listed_19 : OMA.S_oeis_a283366.a 19=1 := by
  apply listed_lift 19 9 11 2 (1) (6) (1) (by decide)
  · decide +kernel
  · decide
  · decide
  · exact Or.inl ⟨3,by decide⟩
  · decide
  · decide
  · decide
  · decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
private theorem listed_32 : OMA.S_oeis_a283366.a 32=1 := by
  apply listed_lift 32 1 18 1 (4) (-7) (0) (by decide)
  · decide +kernel
  · decide
  · decide
  · exact Or.inl ⟨1,by decide⟩
  · decide
  · decide
  · decide
  · decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
private theorem listed_47 : OMA.S_oeis_a283366.a 47=1 := by
  apply listed_lift 47 4 12 59 (6) (-3) (-5) (by decide)
  · decide +kernel
  · decide
  · decide
  · exact Or.inl ⟨2,by decide⟩
  · decide
  · decide
  · decide
  · decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
private theorem listed_115 : OMA.S_oeis_a283366.a 115=1 := by
  apply listed_lift 115 16 28 39 (10) (-9) (5) (by decide)
  · decide +kernel
  · decide
  · decide
  · exact Or.inl ⟨4,by decide⟩
  · decide
  · decide
  · decide
  · decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
private theorem listed_200 : OMA.S_oeis_a283366.a 200=1 := by
  apply listed_lift 200 8 3 146 (-3) (0) (14) (by decide)
  · decide +kernel
  · decide
  · decide
  · exact Or.inr ⟨3,by decide⟩
  · decide
  · decide
  · decide
  · decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
private theorem listed_974 : OMA.S_oeis_a283366.a 974=1 := by
  apply listed_lift 974 9 76 207 (26) (-25) (-18) (by decide)
  · decide +kernel
  · decide
  · decide
  · exact Or.inl ⟨3,by decide⟩
  · decide
  · decide
  · decide
  · decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
private theorem listed_1271 : OMA.S_oeis_a283366.a 1271=1 := by
  apply listed_lift 1271 8 12 371 (14) (13) (-33) (by decide)
  · decide +kernel
  · decide
  · decide
  · exact Or.inr ⟨3,by decide⟩
  · decide
  · decide
  · decide
  · decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
private theorem listed_2240 : OMA.S_oeis_a283366.a 2240=1 := by
  apply listed_lift 2240 1 54 463 (28) (-13) (-42) (by decide)
  · decide +kernel
  · decide
  · decide
  · exact Or.inl ⟨1,by decide⟩
  · decide
  · decide
  · decide
  · decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
private theorem listed_2549 : OMA.S_oeis_a283366.a 2549=1 := by
  apply listed_lift 2549 81 139 48 (59) (-40) (3) (by decide)
  · decide +kernel
  · decide
  · decide
  · exact Or.inl ⟨9,by decide⟩
  · decide
  · decide
  · decide
  · decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
private theorem listed_3185 : OMA.S_oeis_a283366.a 3185=1 := by
  apply listed_lift 3185 1 177 76 (33) (-72) (7) (by decide)
  · decide +kernel
  · decide
  · decide
  · exact Or.inl ⟨1,by decide⟩
  · decide
  · decide
  · decide
  · decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
private theorem listed_4865 : OMA.S_oeis_a283366.a 4865=1 := by
  apply listed_lift 4865 64 198 251 (72) (-63) (-17) (by decide)
  · decide +kernel
  · decide
  · decide
  · exact Or.inl ⟨8,by decide⟩
  · decide
  · decide
  · decide
  · decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
private theorem listed_9254 : OMA.S_oeis_a283366.a 9254=1 := by
  apply listed_lift 9254 64 9 988 (61) (26) (-84) (by decide)
  · decide +kernel
  · decide
  · decide
  · exact Or.inl ⟨8,by decide⟩
  · decide
  · decide
  · decide
  · decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
private theorem listed_15881 : OMA.S_oeis_a283366.a 15881=1 := by
  apply listed_lift 15881 2 354 607 (-48) (153) (-55) (by decide)
  · decide +kernel
  · decide
  · decide
  · exact Or.inr ⟨1,by decide⟩
  · decide
  · decide
  · decide
  · decide

private theorem exceptional (n : ℕ) (he : n ∈ ({19,32,47,115,200,974,1271,2240,2549,3185,4865,9254,15881} : Finset ℕ)) : OMA.S_oeis_a283366.a n=1 := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact listed_19
  · exact listed_32
  · exact listed_47
  · exact listed_115
  · exact listed_200
  · exact listed_974
  · exact listed_1271
  · exact listed_2240
  · exact listed_2549
  · exact listed_3185
  · exact listed_4865
  · exact listed_9254
  · exact listed_15881

/-- Exceptional zeros of the square/power-of-two norm sieve, after eliminating
(fun L : ℤ => IsSquare L ∨ ∃ j : ℕ, L = 2^j) whose integrality branches or norm products supply two original witnesses. -/
def H1 : Prop := ∀ n : ℕ,
  n ∉ ({19,32,47,115,200,974,1271,2240,2549,3185,4865,9254,15881} : Finset ℕ) →
  let R := fun L : ℤ => 5*(11*(2*(n:ℤ)+1)-2*L^2)
  let allowed := fun L : ℤ => IsSquare L ∨ ∃ j : ℕ, L=2^j
  ¬(∃ L : ℤ, allowed L ∧
    ((∃ b c d e : ℤ, b*c*d*e ≠ 0 ∧ (b^2+11*c^2)*(d^2+11*e^2)=R L) ∨
      ∃ u v : ℤ, v^2+11*u^2=R L ∧ (11 ∣ L ∨ (5 ∣ u ∧ u ≠ 0)))) →
  ∃ L u v : ℤ, allowed L ∧ v^2+11*u^2=R L

/-- On the remaining integers, each first binary norm orbit has a companion at a
different level or with a different absolute second coordinate. -/
def H2 : Prop := ∀ n : ℕ,
  n ∉ ({19,32,47,115,200,974,1271,2240,2549,3185,4865,9254,15881} : Finset ℕ) →
  let R := fun L : ℤ => 5*(11*(2*(n:ℤ)+1)-2*L^2)
  let allowed := fun L : ℤ => IsSquare L ∨ ∃ j : ℕ, L=2^j
  ¬(∃ L : ℤ, allowed L ∧
    ((∃ b c d e : ℤ, b*c*d*e ≠ 0 ∧ (b^2+11*c^2)*(d^2+11*e^2)=R L) ∨
      ∃ u v : ℤ, v^2+11*u^2=R L ∧ (11 ∣ L ∨ (5 ∣ u ∧ u ≠ 0)))) →
  ∀ L u v : ℤ, allowed L → v^2+11*u^2=R L →
  (∀ b c : ℤ, b ≠ 0 → c ≠ 0 → Prime (b^2+11*c^2) → ¬(b^2+11*c^2) ∣ v^2+11*u^2) →
  ∃ M r s : ℤ, allowed M ∧ s^2+11*r^2=R M ∧ (M ≠ L ∨ r^2 ≠ u^2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a283366.main := by
  intro existence companion
  have many (n : ℕ) (outside : n ∉ ({19,32,47,115,200,974,1271,2240,2549,3185,4865,9254,15881} : Finset ℕ)) : 1 < OMA.S_oeis_a283366.a n := by
    classical
    by_cases twice : (fun n : ℕ => ∃ L : ℤ, (fun L : ℤ => IsSquare L ∨ ∃ j : ℕ, L = 2^j) L ∧
  ((fun (n : ℕ) (L : ℤ) => ∃ b c d e : ℤ, b*c*d*e ≠ 0 ∧
  (b^2+11*c^2)*(d^2+11*e^2) = 5*(11*(2*(n:ℤ)+1)-2*L^2)) n L ∨ ∃ u v : ℤ, (fun (n : ℕ) (L u v : ℤ) =>
  v^2 + 11*u^2 = 5*(11*(2*(n:ℤ)+1)-2*L^2)) n L u v ∧ (11 ∣ L ∨ (5 ∣ u ∧ u ≠ 0)))) n
    · exact automatic n twice
    obtain ⟨L,u,v,hl,h⟩ := existence n outside twice
    have primitive : ∀ b c : ℤ, b ≠ 0 → c ≠ 0 → Prime (b^2+11*c^2) → ¬(b^2+11*c^2) ∣ v^2+11*u^2 := by
      intro b c hb hc hp hd
      exact twice (principal_twins n L u v b c hl h hb hc hp hd)
    obtain ⟨M,r,s,hm,h',ne⟩ := companion n outside twice L u v hl h primitive
    exact distinct_orbits n L u v M r s hl hm h h' ne
  constructor
  · intro n
    by_cases e : n ∈ ({19,32,47,115,200,974,1271,2240,2549,3185,4865,9254,15881} : Finset ℕ)
    · rw [exceptional n e]; decide
    · exact (by omega : 0 < 1).trans (many n e)
  · intro n
    constructor
    · intro h
      by_contra ne
      have := many n ne
      omega
    · exact exceptional n

end OMA.R_oeis_a283366_R1
