import OMAReductions.R_arxiv_2010_05775_R2
import Mathlib

-- Credit: @JinhyeokYun
-- The Châtelet-fibre argument appeared in zhoubobby's desk note 724484.
-- The local solubility and the choice of the irreducible fibre are proved here.

namespace Sun4422

def witnesses : List (Nat × Nat) :=
  [(1,7),(0,0),(0,12),(2,1),(4,0),(4,4),(0,1),(0,8),(8,4),(1,0)]

def delta (a b e r h w x : Nat) : Int :=
  256*(2*(r:Int)+1)*2^h - (2*(a:Int)+1)*w^4 - (2*(b:Int)+1)*2^e*x^4

def passes (n : Int) : Bool :=
  (List.range 12).any (fun k => n % (4*2^k) == (2:Int)^k)

def covered (a b e r h : Nat) : Bool :=
  witnesses.any (fun wx => passes (delta a b e r h wx.1 wx.2))

def row (a : Nat) : Bool :=
  (List.range 8).all fun b => (List.range 4).all fun e =>
    (List.range 8).all fun r => (List.range 4).all fun h => covered a b e r h

set_option maxHeartbeats 16000000 in
private theorem row0 : row 0 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private theorem row1 : row 1 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private theorem row2 : row 2 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private theorem row3 : row 3 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private theorem row4 : row 4 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private theorem row5 : row 5 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private theorem row6 : row 6 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private theorem row7 : row 7 = true := by decide +kernel

private theorem rows : (List.range 8).all row = true := by
  change (row 0 && (row 1 && (row 2 && (row 3 && (row 4 && (row 5 &&
    (row 6 && (row 7 && true)))))))) = true
  rw [row0,row1,row2,row3,row4,row5,row6,row7]
  decide

theorem representatives (a b e r h : Nat) (ha : a < 8) (hb : b < 8) (he : e < 4)
    (hr : r < 8) (hh : h < 4) :
    ∃ w x k : Nat, (w,x) ∈ witnesses ∧ k < 12 ∧
      delta a b e r h w x % (4*2^k) = (2:Int)^k := by
  have h1 := List.all_eq_true.mp rows a (List.mem_range.mpr ha)
  have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hb)
  have h3 := List.all_eq_true.mp h2 e (List.mem_range.mpr he)
  have h4 := List.all_eq_true.mp h3 r (List.mem_range.mpr hr)
  have h5 := List.all_eq_true.mp h4 h (List.mem_range.mpr hh)
  obtain ⟨⟨w,x⟩,hw,hx⟩ := List.any_eq_true.mp h5
  obtain ⟨k,hk,hd⟩ := List.any_eq_true.mp hx
  exact ⟨w,x,k,hw,List.mem_range.mp hk,beq_iff_eq.mp hd⟩

end Sun4422

namespace Sun4422
open Polynomial

private theorem small (x : ℤ_[2]) : ‖2*x‖ < 1 := by
  rw [norm_mul, show ‖(2:ℤ_[2])‖ = (2:ℝ)⁻¹ from PadicInt.norm_p]
  have h := PadicInt.norm_le_one x
  linarith

private theorem lift_simple (F : Polynomial ℤ_[2]) (a t k : ℤ_[2])
    (at_a : F.aeval a = 2*t) (deriv : F.derivative.aeval a = 1+2*k) :
    ∃ z : ℤ_[2], F.aeval z=0 := by
  have h := small k
  have hn : ‖(1:ℤ_[2])+2*k‖=1 := by
    rw [PadicInt.norm_add_eq_max_of_ne (by simpa using h.ne.symm), norm_one, max_eq_left h.le]
  have test : ‖F.aeval a‖ < ‖F.derivative.aeval a‖^2 := by
    rw [at_a,deriv,hn,one_pow]
    exact small t
  obtain ⟨z,hz,_⟩ := hensels_lemma test
  exact ⟨z,hz⟩

theorem fourth_unit (t : ℤ_[2]) : ∃ s : ℤ_[2], s^4=1+16*t := by
  let F : Polynomial ℤ_[2] := X + 6*X^2 + 16*X^3 + 16*X^4 - C t
  have at_a : F.aeval t = 2*(3*t^2+8*t^3+8*t^4) := by simp [F]; ring
  have deriv : F.derivative.aeval t = 1+2*(6*t+24*t^2+32*t^3) := by
    simp [F, derivative_mul, derivative_pow]
    ring
  obtain ⟨z,hz⟩ := lift_simple F t _ _ at_a deriv
  simp [F] at hz
  exact ⟨1+4*z, by linear_combination 16 * hz⟩

theorem square_unit (t : ℤ_[2]) : ∃ s : ℤ_[2], s^2=1+8*t := by
  let F : Polynomial ℤ_[2] := X + 2*X^2 - C t
  have at_a : F.aeval t = 2*t^2 := by simp [F]
  have deriv : F.derivative.aeval t = 1+2*(2*t) := by
    simp [F, derivative_mul, derivative_pow]
  obtain ⟨z,hz⟩ := lift_simple F t _ _ at_a deriv
  simp [F] at hz
  exact ⟨1+4*z, by linear_combination 8 * hz⟩

private theorem odd_norm (m : ℤ) :
    ∃ y z : ℤ_[2], y^2+z^2=1+4*(m:ℤ_[2]) := by
  let t := m/2
  have ht : m=2*t ∨ m=2*t+1 := by dsimp [t]; omega
  obtain ⟨s,hs⟩ := square_unit (t:ℤ_[2])
  rcases ht with hm|hm
  · have hh : (m:ℤ_[2])=2*(t:ℤ_[2]) := by exact_mod_cast hm
    exact ⟨s,0,by rw [hh,hs]; ring⟩
  · have hh : (m:ℤ_[2])=2*(t:ℤ_[2])+1 := by exact_mod_cast hm
    exact ⟨s,2,by rw [hh,hs]; ring⟩

private theorem times_two (u : ℤ_[2]) (k : ℕ) (hu : ∃ y z : ℤ_[2], y^2+z^2=u) :
    ∃ y z : ℤ_[2], y^2+z^2=2^k*u := by
  induction k with
  | zero => simpa using hu
  | succ k ih =>
    obtain ⟨y,z,h⟩ := ih
    exact ⟨y+z,y-z,by rw [pow_succ]; linear_combination 2*h⟩

theorem integral_norm {n : ℤ} {k : ℕ} (h : n % (4*2^k) = (2:ℤ)^k) :
    ∃ y z : ℤ_[2], y^2+z^2=(n:ℤ_[2]) := by
  let m := n/(4*2^k)
  have split := Int.emod_add_mul_ediv n (4*2^k)
  rw [h] at split
  have he : n=2^k*(1+4*m) := by dsimp [m]; linear_combination -split
  have eq' : (n:ℤ_[2])=2^k*(1+4*(m:ℤ_[2])) := by exact_mod_cast he
  rw [eq']
  exact times_two _ _ (odd_norm m)

theorem representative_norm (a b e r h : ℕ) (ha : a < 8) (hb : b < 8) (he : e < 4)
    (hr : r < 8) (hh : h < 4) :
    ∃ w x : ℕ, (w,x) ∈ witnesses ∧ ∃ y z : ℤ_[2],
      y^2+z^2=(delta a b e r h w x:ℤ_[2]) := by
  obtain ⟨w,x,k,hw,_,hd⟩ := representatives a b e r h ha hb he hr hh
  exact ⟨w,x,hw,integral_norm hd⟩

end Sun4422

namespace Sun4422

private theorem odd_class {m : ℕ} (hm : Odd m) :
    ∃ a : ℕ, a < 8 ∧ ∃ l : ℚ_[2], l ≠ 0 ∧ (m:ℚ_[2])=(2*(a:ℚ_[2])+1)*l^4 := by
  obtain ⟨j,rfl⟩ := hm
  let A := 2*(j%8)+1
  have ha : ¬ 2 ∣ A := by dsimp [A]; omega
  have unit : IsUnit (A:ℤ_[2]) := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr ha))
  obtain ⟨u,hu⟩ := unit
  let t := (↑u⁻¹ : ℤ_[2])*((j/8:ℕ):ℤ_[2])
  obtain ⟨v,hv⟩ := fourth_unit t
  have split : 2*j+1=A+16*(j/8) := by dsimp [A]; omega
  have cancel : (A:ℤ_[2])*t=((j/8:ℕ):ℤ_[2]) := by
    rw [← hu]
    dsimp [t]
    rw [← mul_assoc]
    simp
  have zz : ((2*j+1:ℕ):ℤ_[2])=(A:ℤ_[2])*v^4 := by
    rw [split,hv]
    push_cast
    linear_combination -16*cancel
  have qq : ((2*j+1:ℕ):ℚ_[2])=(A:ℚ_[2])*(v:ℚ_[2])^4 :=
    congrArg (fun t : ℤ_[2] => (t:ℚ_[2])) zz
  refine ⟨j%8,Nat.mod_lt _ (by decide : 0 < 8),(v:ℚ_[2]),?_,?_⟩
  · intro hv0
    have nz : ((2*j+1:ℕ):ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact nz (by simpa [hv0] using qq)
  · simpa [A] using qq

private theorem nat_class (m : ℕ) (hm : 0 < m) :
    ∃ b : ℕ, b < 8 ∧ ∃ e : ℕ, e < 4 ∧ ∃ l : ℚ_[2], l ≠ 0 ∧
      (m:ℚ_[2])=2^e*(2*(b:ℚ_[2])+1)*l^4 := by
  obtain ⟨k,u,hu,h⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  obtain ⟨b,hb,l,hl,he⟩ := odd_class hu
  refine ⟨b,hb,k%4,Nat.mod_lt _ (by decide : 0 < 4),2^(k/4)*l,
    mul_ne_zero (pow_ne_zero _ (by norm_num)) hl,?_⟩
  have hk : k=k%4+k/4*4 := by omega
  rw [h]
  push_cast
  rw [he, show (2:ℚ_[2])^k = 2^(k%4)*(2^(k/4))^4 by
    conv_lhs => rw [hk,pow_add,pow_mul]]
  ring

theorem local_two (a b r : ℕ) (ha : Odd a) (hb : 0 < b) (hr : 0 < r) :
    ∃ w x y z : ℚ_[2], (r:ℚ_[2])-a*w^4-b*x^4 ≠ 0 ∧
      (r:ℚ_[2])-a*w^4-b*x^4=y^2+z^2 := by
  obtain ⟨A,hA,l,hl,al⟩ := odd_class ha
  obtain ⟨B,hB,e,he,m,hm,bm⟩ := nat_class b hb
  obtain ⟨R,hR,h,hh,n,hn,rn⟩ := nat_class r hr
  obtain ⟨i,j,k,_,_,hd⟩ := representatives A B e R h hA hB he hR hh
  let T := delta A B e R h i j
  have ne : T ≠ 0 := by
    intro z
    change T % (4*2^k) = (2:ℤ)^k at hd
    rw [z,Int.zero_emod] at hd
    exact (pow_ne_zero k (by decide : (2:ℤ)≠0)) hd.symm
  obtain ⟨Y,Z,hYZ⟩ := integral_norm hd
  have yz : (Y:ℚ_[2])^2+(Z:ℚ_[2])^2=(T:ℚ_[2]) :=
    congrArg (fun t : ℤ_[2] => (t:ℚ_[2])) hYZ
  let w := n*(i:ℚ_[2])/(4*l)
  let x := n*(j:ℚ_[2])/(4*m)
  have value : (r:ℚ_[2])-a*w^4-b*x^4 = n^4*(T:ℚ_[2])/256 := by
    rw [rn,al,bm]
    dsimp [T,delta,w,x]
    push_cast
    field_simp
    ring
  refine ⟨w,x,n^2*(Y:ℚ_[2])/16,n^2*(Z:ℚ_[2])/16,?_,?_⟩
  · rw [value]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hn) (Int.cast_ne_zero.mpr ne)) (by norm_num)
  · rw [value,←yz]
    ring

end Sun4422

namespace Sun4422

private theorem near_one_square (q : ℚ_[2]) (hq : ‖q-1‖ < 1/8) :
    ∃ t : ℚ_[2], t^2=q := by
  have e : ‖(8:ℚ_[2])‖=(1:ℝ)/8 := by
    rw [show (8:ℚ_[2])=2^3 by norm_num,norm_pow,
      show ‖(2:ℚ_[2])‖=(2:ℝ)⁻¹ from Padic.norm_p]
    norm_num
  have ht : ‖(q-1)/8‖ ≤ 1 := by
    rw [norm_div,e,div_le_one (by norm_num)]
    exact hq.le
  let T : ℤ_[2] := ⟨(q-1)/8,ht⟩
  obtain ⟨t,h⟩ := square_unit T
  have eq : (t:ℚ_[2])^2=1+8*((q-1)/8) :=
    congrArg (fun u : ℤ_[2] => (u:ℚ_[2])) h
  exact ⟨t,by rw [eq]; ring⟩

private theorem neighbour {a b r : ℕ} (ha : Odd a) (hb : 0<b) (hr : 0<r) :
    ∃ (U : Set ℚ_[2]), IsOpen U ∧ U.Nonempty ∧ ∀ w ∈ U,
      ∃ x y z : ℚ_[2], y^2+z^2=(r:ℚ_[2])-a*w^4-b*x^4 := by
  obtain ⟨w₀,x,y,z,hn,h⟩ := local_two a b r ha hb hr
  let D := (r:ℚ_[2])-a*w₀^4-b*x^4
  let f (w : ℚ_[2]) := ((r:ℚ_[2])-a*w^4-b*x^4)/D
  let U := f ⁻¹' Metric.ball 1 (1/8)
  have fc : Continuous f := by dsimp [f]; fun_prop
  refine ⟨U,Metric.isOpen_ball.preimage fc,⟨w₀,?_⟩,?_⟩
  · change dist (D/D) 1 < 1/8
    rw [div_self hn,dist_self]
    norm_num
  · intro w hw
    change dist (f w) 1 < 1/8 at hw
    rw [dist_eq_norm] at hw
    obtain ⟨t,ht⟩ := near_one_square _ hw
    have value : t^2*D=(r:ℚ_[2])-a*w^4-b*x^4 := by
      rw [ht]
      exact div_mul_cancel₀ _ hn
    exact ⟨x,t*y,t*z,by rw [←value,show D=y^2+z^2 from h]; ring⟩

private theorem rational_ball {U : Set ℚ_[2]} (op : IsOpen U) (ne : U.Nonempty) :
    ∃ s k c : ℕ, ∀ w : ℚ, padicNorm 2 (2^s*w-c) ≤ (2:ℚ)^(-(k:ℤ)) →
      (w:ℚ_[2])∈U := by
  obtain ⟨v,hv⟩ := ne
  have ns : 0 < 1/(1+‖v‖) := by positivity
  obtain ⟨s,hs⟩ := exists_pow_lt_of_lt_one ns (by norm_num : (2:ℝ)⁻¹<1)
  let d := (2:ℚ_[2])^s
  have dn : d≠0 := pow_ne_zero _ (by norm_num)
  have dv : ‖d*v‖ ≤ 1 := by
    rw [norm_mul,show ‖d‖=(2:ℝ)⁻¹^s by rw [show d=(2:ℚ_[2])^s from rfl,norm_pow,
      show ‖(2:ℚ_[2])‖=(2:ℝ)⁻¹ from Padic.norm_p]]
    have g := (lt_div_iff₀ (by positivity : 0<1+‖v‖)).mp hs
    have pos : 0≤(2:ℝ)⁻¹^s := by positivity
    linarith
  let V : ℤ_[2] := ⟨d*v,dv⟩
  let W := (fun u : ℚ_[2] => u/d) ⁻¹' U
  have wo : IsOpen W := op.preimage (by fun_prop : Continuous (fun u : ℚ_[2] => u/d))
  have vw : (V:ℚ_[2])∈W := by
    change d*v/d∈U
    rwa [mul_div_cancel_left₀ _ dn]
  obtain ⟨ε,he,sub⟩ := Metric.isOpen_iff.mp wo _ vw
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (half_pos he) (by norm_num : (2:ℝ)⁻¹<1)
  obtain ⟨c,hc⟩ := PadicInt.denseRange_natCast.exists_dist_lt V (half_pos he)
  refine ⟨s,k,c,?_⟩
  intro w hw
  have nd : dist (d*(w:ℚ_[2])) (c:ℚ_[2]) ≤ (2:ℝ)⁻¹^k := by
    rw [dist_eq_norm,show d*(w:ℚ_[2])-(c:ℚ_[2])=((2^s*w-c:ℚ):ℚ_[2]) by simp [d],
      Padic.eq_padicNorm]
    rw [zpow_neg,zpow_natCast,←inv_pow] at hw
    simpa only [Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat] using
      (Rat.cast_le (K:=ℝ)).mpr hw
  have cc : dist (c:ℚ_[2]) (V:ℚ_[2]) < ε/2 := by
    change dist (c:ℤ_[2]) V < ε/2
    rwa [dist_comm]
  have inside : d*(w:ℚ_[2])∈W := sub (Metric.mem_ball.mpr (calc
    _ ≤ _ := dist_triangle _ (c:ℚ_[2]) _
    _ < ε/2+ε/2 := add_lt_add (nd.trans_lt hk) cc
    _ = ε := add_halves _))
  change d*(w:ℚ_[2])/d∈U at inside
  rwa [mul_div_cancel_left₀ _ dn] at inside

theorem dyadic_target (a b r : ℕ) (ha : Odd a) (hb : 0<b) (hr : 0<r) :
    ∃ s k c : ℕ, ∀ w : ℚ, padicNorm 2 (2^s*w-c) ≤ (2:ℚ)^(-(k:ℤ)) →
    ∃ x y z : ℚ_[2], y^2+z^2=((r:ℚ)-(a:ℚ)*w^4:ℚ)-(b:ℚ_[2])*x^4 := by
  obtain ⟨U,op,ne,good⟩ := neighbour ha hb hr
  obtain ⟨s,k,c,ball⟩ := rational_ball op ne
  exact ⟨s,k,c,fun w hw => by simpa using good _ (ball w hw)⟩

end Sun4422

namespace Sun4422.FiberSelection

/-- A simple residue root supplies a root of exact order one. -/
theorem simple_lift {l a r u : ℕ} (hl : l.Prime) (unit : ¬ l ∣ 4*a*u^3)
    (root : a*u^4 ≡ r [MOD l]) :
    ∃ v : ℕ, a*v^4 ≡ r [MOD l] ∧ ¬ a*v^4 ≡ r [MOD l^2] := by
  by_cases first : a*u^4 ≡ r [MOD l^2]
  · refine ⟨u+l, ?_, ?_⟩
    · have step : u+l ≡ u [MOD l] := by simp [Nat.ModEq]
      exact ((step.pow 4).mul_left a).trans root
    · intro second
      have both := first.trans second.symm
      let t := a*(6*u^2+4*u*l+l^2)
      have eq : a*(u+l)^4 = a*u^4+(l*(4*a*u^3)+l^2*t) := by dsimp [t]; ring
      rw [eq] at both
      have dv : l^2 ∣ l*(4*a*u^3)+l^2*t := by
        simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp both
      have dv' := (Nat.dvd_add_iff_left (dvd_mul_right (l^2) t)).mpr dv
      rw [pow_two] at dv'
      exact unit (Nat.dvd_of_mul_dvd_mul_left hl.pos dv')
  · exact ⟨u, root, first⟩

/-- The auxiliary prime can avoid any prescribed finite product. -/
theorem auxiliary {a r h : ℕ} (ha : 0<a) (hr : 0<r) (hh : 0<h) :
    ∃ l v : ℕ, l.Prime ∧ ¬l ∣ 2*a*r*h ∧ a*v^4 ≡ r [MOD l] ∧
      ¬ a*v^4 ≡ r [MOD l^2] := by
  let t := 2*a*r*h
  let F := a*r^3*t^4
  have ht : 2 ≤ t := by dsimp [t]; nlinarith [Nat.one_le_iff_ne_zero.mpr ha.ne',
    Nat.one_le_iff_ne_zero.mpr hr.ne', Nat.one_le_iff_ne_zero.mpr hh.ne',
    Nat.one_le_iff_ne_zero.mpr (show a*r*h ≠ 0 by positivity)]
  have hF : 3 ≤ F := by
    have ht2 : 4 ≤ t^2 := by nlinarith [sq_nonneg (t-2:ℤ), Nat.mul_le_mul ht ht]
    have ht4 : 16 ≤ t^4 := by nlinarith [Nat.mul_le_mul ht2 ht2]
    have ar : 1 ≤ a*r^3 := Nat.succ_le_of_lt (by positivity)
    dsimp [F]
    nlinarith [Nat.mul_le_mul ar ht4]
  let l := (F-1).minFac
  have lp : l.Prime := Nat.minFac_prime (by omega)
  have pred : l ∣ F-1 := Nat.minFac_dvd _
  have one : 1 ≡ F [MOD l] := (Nat.modEq_iff_dvd' (by omega)).mpr pred
  have nf : ¬l ∣ F := fun b => lp.not_dvd_one ((one.dvd_iff (dvd_refl _)).mpr b)
  have nt : ¬ l ∣ t := fun b => nf (b.trans (show t ∣ F by
    dsimp [F]; exact (dvd_pow_self _ (by decide : 4 ≠ 0)).trans (dvd_mul_left _ _)))
  have nr : ¬ l ∣ r := fun b => nt (b.trans (show r ∣ t from ⟨2*a*h, by dsimp [t]; ring⟩))
  have na : ¬ l ∣ a := fun b => nt (b.trans (show a ∣ t from ⟨2*r*h, by dsimp [t]; ring⟩))
  have n2 : ¬ l ∣ 2 := fun b => nt (b.trans (show 2 ∣ t from ⟨a*r*h, by dsimp [t]; ring⟩))
  have nu : ¬ l ∣ r*t := fun b => (lp.dvd_mul.mp b).elim nr nt
  have deriv : ¬l ∣ 4*a*(r*t)^3 := by
    intro h
    rcases lp.dvd_mul.mp h with h|h
    · rcases lp.dvd_mul.mp h with h|h
      · exact n2 (lp.dvd_of_dvd_pow (n := 2) (by simpa using h : l ∣ 2^2))
      · exact na h
    · exact nu (lp.dvd_of_dvd_pow h)
  have root : a*(r*t)^4 ≡ r [MOD l] := by
    simpa only [F, mul_pow, mul_one] using (show a*(r^4*t^4) ≡ r*1 [MOD l] from
      (by convert (one.symm.mul_left r) using 1; dsimp [F]; ring))
  obtain ⟨v, H, K⟩ := simple_lift lp deriv root
  exact ⟨l, v, lp, nt, H, K⟩

private theorem choose_residues (S : Finset ℕ) (prime : ∀ p ∈ S, Nat.Prime p)
    (e f : ℕ → ℕ) : ∃ n : ℕ, 0<n ∧ ∀ p∈S, n ≡ f p [MOD p^(e p)] := by
  classical
  let moduli := fun p : ℕ => p^(e p)
  have pos : ∀ p∈S, 0 < moduli p := fun p hp => pow_pos (prime p hp).pos _
  have cop : Set.Pairwise (S : Set ℕ) (fun p q => (moduli p).Coprime (moduli q)) :=
    fun p hp q hq h => (((Nat.coprime_primes (prime p hp) (prime q hq)).mpr h).pow_left _).pow_right _
  let n := Nat.chineseRemainderOfFinset f moduli S (fun p hp => (pos p hp).ne') cop
  let Q := ∏p∈S, moduli p
  have qp : 0<Q := Finset.prod_pos pos
  refine ⟨n+Q, by omega, ?_⟩
  intro p hp
  have div : moduli p ∣ Q := Finset.dvd_prod_of_mem moduli hp
  simpa only [add_zero] using (n.property p hp).add (Nat.modEq_zero_iff_dvd.mpr div)

private theorem scaled {n d c u m a r : ℕ} (hn : n ≡ c*u [MOD m])
    (hd : d ≡ 1 [MOD m]) (hc : m.Coprime c) :
    a*n^4 ≡ r*(c*d)^4 [MOD m] ↔ a*u^4 ≡ r [MOD m] := by
  have lhs : a*n^4 ≡ c^4*(a*u^4) [MOD m] := by
    simpa [mul_pow, mul_assoc, mul_left_comm, mul_comm] using (hn.pow 4).mul_left a
  have rhs : r*(c*d)^4 ≡ c^4*r [MOD m] := by
    simpa [mul_comm] using ((hd.mul_left c).pow 4).mul_left r
  constructor
  · intro h
    exact Nat.ModEq.cancel_left_of_coprime (hc.pow_right 4) ((lhs.symm.trans h).trans rhs)
  · intro h
    exact (lhs.trans (h.mul_left _)).trans rhs.symm

/-- Simultaneous rational fibre selection. The dyadic ball is expressed as
`n ≡ c*d mod 2^k` for `w=n/(2^s*d)` with odd `d`. The residual is
tested after clearing the fourth power of this denominator, a unit at all
the odd primes in the conclusion. The integer `H` prescribes the desired
real precision, and `F` is an arbitrary further denominator exclusion. -/
theorem select_fibre {a b r F : ℕ} (ha : 0<a) (hb : 0<b) (hr : 0<r) (hf : 0<F)
    (cop : a.Coprime b) (s k c H : ℕ) :
    ∃ (l n d : ℕ) (w : ℚ),
      l.Prime ∧ ¬l ∣ 2*a*r*(b*F) ∧ d.Coprime (2*b*F*l) ∧
      n ≡ c*d [MOD 2^k] ∧ w = n/(2^s*(d:ℚ)) ∧
      0 < w ∧ w < 1/(H+1:ℚ) ∧ 0 < (r:ℚ)-(a:ℚ)*w^4 ∧
      (∀ p : ℕ, p.Prime → p≠2 → p∣b → ¬ a*n^4 ≡ r*(2^s*d)^4 [MOD p]) ∧
      a*n^4 ≡ r*(2^s*d)^4 [MOD l] ∧ ¬ a*n^4 ≡ r*(2^s*d)^4 [MOD l^2] := by
  classical
  obtain ⟨l,v,lp,avoid,root,simple⟩ := auxiliary ha hr (Nat.mul_pos hb hf)
  have nl2 : ¬l∣2 := fun h => avoid (h.trans ⟨a*r*(b*F), by ring⟩)
  have lb : ¬l∣b := fun h => avoid (h.trans ⟨2*a*r*F, by ring⟩)
  have l2 : l≠2 := by rintro rfl; exact nl2 (dvd_refl _)
  let S := insert 2 (insert l b.primeFactors)
  have sPr : ∀ p ∈ S, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl|h
    · exact Nat.prime_two
    rcases Finset.mem_insert.mp h with rfl|h
    · exact lp
    · exact Nat.prime_of_mem_primeFactors h
  let exp := fun p : ℕ => if p=2 then k else if p=l then 2 else 1
  let res := fun p : ℕ => if p=2 then c else if p=l then 2^s*v else
    2^s*(if p∣r then 1 else 0)
  obtain ⟨n,np,hn⟩ := choose_residues S sPr exp res
  let base := 2*b*F*l
  let K := base*(2^k*l^2)
  let T := H+a+1
  let d := 1+K*(T*(n+1))
  have lp0 := lp.pos
  have bp : 0<base := by dsimp [base]; positivity
  have kp : 0<K := by dsimp [K]; positivity
  have dp : 0<d := by dsimp [d]; omega
  have hpK : ∀ m : ℕ, m ∣ K → d ≡ 1 [MOD m] := by
    intro m hm
    change 1 + K*(T*(n+1)) ≡ 1 [MOD m]
    simpa using (Nat.modEq_zero_iff_dvd.mpr (hm.trans (dvd_mul_right K (T*(n+1))))).add_left 1
  have db : d.Coprime base := by
    dsimp [d,K]; rw [Nat.mul_assoc, Nat.coprime_add_mul_left_left]; simp
  have k2 : 2^k ∣ K := (dvd_mul_right _ (l^2)).trans (dvd_mul_left _ base)
  have kl : l^2 ∣ K := (dvd_mul_left _ (2^k)).trans (dvd_mul_left _ base)
  have two : n ≡ c [MOD 2^k] := by simpa [exp,res] using hn 2 (by simp [S])
  have aux : n ≡ 2^s*v [MOD l^2] := by simpa [exp,res,l2] using hn l (by simp [S])
  have cp : l.Coprime (2^s) := (lp.coprime_iff_not_dvd.mpr nl2).pow_right _
  have dl : l ∣ l^2 := dvd_pow_self _ (by decide)
  have high : T*n < 2^s*d := by
    have big := Nat.mul_le_mul_right (T*(n+1)) (show 1≤K by omega)
    have step := Nat.mul_le_mul_right d (show 1≤2^s from Nat.succ_le_of_lt (by positivity))
    dsimp [d] at *
    simp only [one_mul] at big step
    nlinarith
  let w : ℚ := n/(2^s*(d:ℚ))
  have wp : 0<w := by dsimp [w]; positivity
  have real_bound : w*(T:ℚ)<1 := by
    dsimp [w]; rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
    exact_mod_cast (by simpa [Nat.mul_comm] using high : n*T < 2^s*d)
  have tw : (T:ℚ) = H+a+1 := by simp [T]
  have bw : w<1/(H+1:ℚ) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    rw [tw] at real_bound
    nlinarith [mul_nonneg wp.le (Nat.cast_nonneg (α := ℚ) a)]
  have w1 : w ≤ 1 := by
    rw [tw] at real_bound
    nlinarith [mul_nonneg wp.le (Nat.cast_nonneg (α := ℚ) a),
      mul_nonneg wp.le (Nat.cast_nonneg (α := ℚ) H)]
  have cpos : 0<(r:ℚ)-(a:ℚ)*w^4 := by
    rw [tw] at real_bound
    have h4 : w^4 ≤ w := by
      calc
        w^4 = w^3*w := pow_succ _ _
        _ ≤ 1*w := mul_le_mul_of_nonneg_right (pow_le_one₀ wp.le w1) wp.le
        _ = w := one_mul _
    have rr : 1 ≤ (r:ℚ) := by exact_mod_cast hr
    nlinarith [mul_nonneg wp.le (Nat.cast_nonneg (α := ℚ) H),
      mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℚ) a)]
  refine ⟨l,n,d,w,lp,avoid,db,two.trans (by simpa using (hpK _ k2).symm.mul_left c),
    rfl,wp,bw,cpos,?_,?_,?_⟩
  · intro p pp p2 pb
    have pl : p≠l := fun h => lb (h ▸ pb)
    have ps : p∈S := by simp [S,pp.mem_primeFactors pb hb.ne']
    have nr : n ≡ 2^s*(if p∣r then 1 else 0) [MOD p] := by
      simpa [exp,res,p2,pl] using hn p ps
    have pk : p ∣ K := pb.trans ⟨2*F*l*(2^k*l^2), by dsimp [K,base]; ring⟩
    have pc : p.Coprime (2^s) := ((Nat.coprime_primes pp Nat.prime_two).mpr p2).pow_right _
    intro contradiction
    have eq := (scaled nr (hpK _ pk) pc).mp contradiction
    by_cases pr : p∣r
    · have hit : p∣a := Nat.modEq_zero_iff_dvd.mp ((by simpa [pr] using eq : a ≡ r [MOD p]).trans
        (Nat.modEq_zero_iff_dvd.mpr pr))
      exact pp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd hit pb)
    · exact pr (Nat.modEq_zero_iff_dvd.mp (by simpa [pr] using eq.symm))
  · exact (scaled (aux.of_dvd dl) (hpK _ (dl.trans kl)) cp).mpr root
  · exact fun h => simple ((scaled aux (hpK _ kl) (cp.pow_left 2)).mp h)

open Polynomial IntermediateField AdjoinRoot in
/-- For positive rational radicands the norm of a square root is negative.
This rules out the extra quartic factorization in the even Kummer case. -/
theorem positive_quartic {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {u : K} (hu : 0<u) (nonsq : ∀ t : K, t^2≠u) :
    Irreducible (X^4-C u) := by
  change Irreducible (X^(2*2)-C u)
  apply X_pow_mul_sub_C_irreducible (X_pow_sub_C_irreducible_of_prime Nat.prime_two nonsq)
  intro E _ _ x hx
  have xi : IsIntegral K x := not_not.mp fun h => by
    simpa [degree_zero, degree_X_pow_sub_C (by decide : 0<2)] using
      congrArg degree (hx.symm.trans (dif_neg h))
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro y hy
  have normeq := congrArg (Algebra.norm K) hy
  rw [map_pow, ← adjoin.powerBasis_gen xi,
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis xi)] at normeq
  simp [minpoly_gen, hx] at normeq
  nlinarith [sq_nonneg (Algebra.norm K y)]

/-- Valuation of a positive residual computed on its cleared numerator. -/
private theorem residual_val {a r n D p : ℕ} (pp : p.Prime) (hd : 0<D)
    (unit : ¬p∣D) (pos : 0<(r:ℚ)-(a:ℚ)*((n:ℚ)/D)^4) :
    padicValRat p ((r:ℚ)-(a:ℚ)*((n:ℚ)/D)^4) =
      (((r*D^4-a*n^4).factorization p : ℕ) : ℤ) := by
  let _ : Fact p.Prime := ⟨pp⟩
  have hdq : 0<(D:ℚ) := by exact_mod_cast hd
  have mul : ((r:ℚ)-(a:ℚ)*((n:ℚ)/D)^4)*(D:ℚ)^4 =
      (r:ℚ)*(D:ℚ)^4-(a:ℚ)*(n:ℚ)^4 := by field_simp
  have gt : a*n^4<r*D^4 := by
    have s := mul_pos pos (pow_pos hdq 4)
    rw [mul] at s
    exact_mod_cast (sub_pos.mp s)
  have eq : (r:ℚ)-(a:ℚ)*((n:ℚ)/D)^4 =
      ((r*D^4-a*n^4:ℕ):ℚ)/(D:ℚ)^4 := by
    apply (eq_div_iff (pow_ne_zero _ hdq.ne')).mpr
    simpa [Nat.cast_sub gt.le] using mul
  rw [eq,padicValRat.div (by exact_mod_cast (Nat.sub_ne_zero_of_lt gt))
    (pow_ne_zero _ hdq.ne'),padicValRat.pow,padicValRat.of_nat,padicValRat.of_nat,
    padicValNat.eq_zero_of_not_dvd unit, Nat.factorization_def _ pp]
  simp

open Polynomial in
/-- The single rational first coordinate provides a positive constant,
units at the odd divisors of the second coefficient, and a genuinely
irreducible quartic for the Châtelet fibre. -/
theorem irreducible_fibre {a b r F : ℕ} (ha : 0<a) (hb : 0<b) (hr : 0<r) (hf : 0<F)
    (cop : a.Coprime b) (s k c H : ℕ) :
    ∃ (l : ℕ) (w : ℚ), l.Prime ∧ ¬l ∣ 2*a*r*(b*F) ∧
      (∃ n d : ℕ, d.Coprime (2*b*F*l) ∧
        n ≡ c*d [MOD 2^k] ∧ w=n/(2^s*(d:ℚ))) ∧
      0<w ∧ w<1/(H+1:ℚ) ∧ 0<(r:ℚ)-(a:ℚ)*w^4 ∧
      (∀ p : ℕ, p.Prime → p≠2 → p∣b → padicValRat p ((r:ℚ)-(a:ℚ)*w^4)=0) ∧
      padicValRat l ((r:ℚ)-(a:ℚ)*w^4)=1 ∧
      Irreducible (X^4 - C (((r:ℚ)-(a:ℚ)*w^4)/(b:ℚ))) := by
  obtain ⟨l,n,d,w,lp,avoid,dc,tw,hw,wp,small,pos,bad,root,exactly⟩ :=
    select_fibre ha hb hr hf cop s k c H
  let D := 2^s*d
  have hwd : w=n/(D:ℚ) := by simpa [D] using hw
  have dn : d≠0 := by rintro rfl; simp [hw] at wp
  have dp : 0 < D := Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero dn)
  have dq : 0 < (D:ℚ) := by exact_mod_cast dp
  have gt : a*n^4<r*D^4 := by
    rw [hwd] at pos
    have t := mul_pos pos (pow_pos dq 4)
    have eq : ((r:ℚ)-(a:ℚ)*((n:ℚ)/D)^4)*(D:ℚ)^4 =
        (r:ℚ)*D^4-(a:ℚ)*n^4 := by field_simp
    rw [eq] at t
    exact_mod_cast (sub_pos.mp t)
  have baseunit {p : ℕ} (pp : p.Prime) (p2 : p≠2) (hit : p ∣ 2*b*F*l) : ¬ p ∣ D := by
    intro div
    rcases pp.dvd_mul.mp div with fst|snd
    · exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow fst))
    · exact pp.not_dvd_one (dc.gcd_eq_one ▸ Nat.dvd_gcd snd hit)
  have formula {p : ℕ} (pp : p.Prime) (p2 : p≠2) (hit : p ∣ 2*b*F*l) :
      padicValRat p ((r:ℚ)-(a:ℚ)*w^4) = (((r*D^4-a*n^4).factorization p : ℕ):ℤ) := by
    rw [hwd] at pos ⊢
    exact residual_val pp dp (baseunit pp p2 hit) pos
  have l2 : l≠2 := by
    rintro rfl; exact avoid ⟨a*r*(b*F), by ring⟩
  have vl : padicValRat l ((r:ℚ)-(a:ℚ)*w^4)=1 := by
    rw [formula lp l2 (dvd_mul_left _ _)]
    have z := Nat.sub_ne_zero_of_lt gt
    have hit := (Nat.modEq_iff_dvd' gt.le).mp root
    have lo := lp.factorization_pos_of_dvd z hit
    have hi : ¬2≤(r*D^4-a*n^4).factorization l := fun h =>
      exactly ((Nat.modEq_iff_dvd' gt.le).mpr ((lp.pow_dvd_iff_le_factorization z).mpr h))
    omega
  refine ⟨l,w,lp,avoid,⟨n,d,dc,tw,hw⟩,wp,small,pos,?_,vl,?_⟩
  · intro p pp p2 pb
    have hit := pb.trans (show b ∣ 2*b*F*l from ⟨2*F*l, by ring⟩)
    rw [formula pp p2 hit, Nat.factorization_eq_zero_of_not_dvd
      (fun h => bad p pp p2 pb ((Nat.modEq_iff_dvd' gt.le).mpr h))]
    rfl
  · let _ : Fact l.Prime := ⟨lp⟩
    have nlb : ¬l∣b := fun h => avoid (h.trans ⟨2*a*r*F, by ring⟩)
    have bp : 0<(b:ℚ) := by exact_mod_cast hb
    have val : padicValRat l (((r:ℚ)-(a:ℚ)*w^4)/(b:ℚ))=1 := by
      rw [padicValRat.div pos.ne' bp.ne',vl,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd nlb]
      norm_num
    apply positive_quartic (div_pos pos bp)
    intro t ht
    have h := congrArg (padicValRat l) ht
    rw [padicValRat.pow,val] at h
    omega

private theorem dyadic_ball {n d s k c : ℕ} {w : ℚ} (unit : ¬2∣d)
    (hw : w=n/(2^s*(d:ℚ))) (tw : n ≡ c*d [MOD 2^k]) :
    padicNorm 2 (2^s*w-c) ≤ (2:ℚ)^(-(k:ℤ)) := by
  have dn : d≠0 := fun h => unit (h ▸ dvd_zero _)
  have dq : (d:ℚ)≠0 := by exact_mod_cast dn
  have eq : 2^s*w-c = (((n:ℤ)-(c:ℤ)*d : ℤ):ℚ)/d := by
    rw [hw]; push_cast; field_simp
  have div : ((2^k:ℕ):ℤ) ∣ (n:ℤ)-(c:ℤ)*d := by
    simpa using tw.symm.dvd
  rw [eq,padicNorm.div,(padicNorm.nat_eq_one_iff d).mpr unit,div_one]
  exact padicNorm.dvd_iff_norm_le.mp div

open Polynomial in
/-- The completed selection with the canonical rational denominator, the
actual rational 2-adic norm, and the signed polynomial in the surface. -/
theorem surface_fibre {a b r F : ℕ} (ha : 0<a) (hb : 0<b) (hr : 0<r) (hf : 0<F)
    (cop : a.Coprime b) (s k c H : ℕ) :
    ∃ (l : ℕ) (w : ℚ), l.Prime ∧ ¬l ∣ 2*a*r*(b*F) ∧
      (∀ p : ℕ, p.Prime → p≠2 → p∣b*F*l → ¬p∣w.den) ∧
      padicNorm 2 (2^s*w-c) ≤ (2:ℚ)^(-(k:ℤ)) ∧
      0<w ∧ w<1/(H+1:ℚ) ∧ 0<(r:ℚ)-(a:ℚ)*w^4 ∧
      (∀ p : ℕ, p.Prime → p≠2 → p∣b → padicValRat p ((r:ℚ)-(a:ℚ)*w^4)=0) ∧
      padicValRat l ((r:ℚ)-(a:ℚ)*w^4)=1 ∧
      Irreducible (C ((r:ℚ)-(a:ℚ)*w^4) - C (b:ℚ)*X^4) := by
  obtain ⟨l,w,lp,avoid,⟨n,d,dc,tw,hw⟩,wp,small,pos,units,ord,irr⟩ :=
    irreducible_fibre ha hb hr hf cop s k c H
  have no {p} (pp : Nat.Prime p) (hit : p ∣ 2*b*F*l) : ¬p∣d :=
    fun h => pp.not_dvd_one (dc.gcd_eq_one ▸ Nat.dvd_gcd h hit)
  have d2 := no Nat.prime_two (show 2 ∣ 2*b*F*l from ⟨b*F*l, by ring⟩)
  refine ⟨l,w,lp,avoid,?_,dyadic_ball d2 hw tw,wp,small,pos,units,ord,?_⟩
  · intro p pp p2 pf pd
    have wt : w = Rat.divInt n (2^s*d : ℕ) := by
      rw [Rat.divInt_eq_div]
      simpa using hw
    have dd : w.den ∣ 2^s*d := by
      rw [wt]
      exact_mod_cast Rat.den_dvd (n:ℤ) ((2^s*d:ℕ):ℤ)
    rcases pp.dvd_mul.mp (pd.trans dd) with pwr|div
    · exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow pwr))
    · exact no pp (pf.trans ⟨2,by ring⟩) div
  · let A : ℚ := r-(a:ℚ)*w^4
    have bn : (b:ℚ)≠0 := by exact_mod_cast hb.ne'
    have eq : C A - C (b:ℚ)*X^4 = C (-(b:ℚ))*(X^4-C (A/b)) := by
      rw [mul_sub,←map_mul,show -(b:ℚ)*(A/b) = -A by field_simp,map_neg,map_neg]
      ring
    change Irreducible (C A-C (b:ℚ)*X^4)
    rw [eq]
    exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr bn)).map C)).mpr irr

end Sun4422.FiberSelection

namespace Sun4422.OddLocal

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

private theorem reduction_zero (u : ℤ_[p]) :
    PadicInt.toZMod u=0 ↔ ‖u‖<1 := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
    PadicInt.mem_nonunits]

private theorem lift_one_coordinate (odd : p≠2) (u : ℤ_[p]) {a b : ZMod p}
    (ha : a≠0) (rep : a^2+b^2=PadicInt.toZMod u) :
    ∃ y z : ℤ_[p], y^2+z^2=u := by
  let A : ℤ_[p] := a.val
  let B : ℤ_[p] := b.val
  let G : Polynomial ℤ_[p] := X^2+C (B^2-u)
  have ra : PadicInt.toZMod A=a := by simp [A]
  have rb : PadicInt.toZMod B=b := by simp [B]
  have res : PadicInt.toZMod (G.aeval A)=0 := by
    simp [G,ra,rb] at *
    linear_combination rep
  have na : ‖A‖=1 := by
    apply le_antisymm (PadicInt.norm_le_one _)
    exact le_of_not_gt fun lt => ha (ra ▸ (reduction_zero A).mpr lt)
  have n2 : ‖(2:ℤ_[p])‖=1 :=
    PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes hp.out Nat.prime_two).mpr odd)
  have deriv : G.derivative.aeval A=2*A := by simp [G,derivative_pow]
  have close : ‖G.aeval A‖ < ‖G.derivative.aeval A‖^2 := by
    rw [deriv,norm_mul,n2,na,one_mul,one_pow]
    exact (reduction_zero _).mp res
  obtain ⟨y,hy,_⟩ := hensels_lemma close
  refine ⟨y,B,?_⟩
  simp [G] at hy
  linear_combination hy

/-- Every unit in the integers of an odd p-adic field is a sum of two squares. -/
theorem integral_unit (odd : p≠2) {u : ℤ_[p]} (hu : ‖u‖=1) :
    ∃ y z : ℤ_[p], y^2+z^2=u := by
  have nz : PadicInt.toZMod u≠0 := fun eq => (lt_irrefl 1) (hu ▸ (reduction_zero u).mp eq)
  obtain ⟨a,b,rep⟩ := ZMod.sq_add_sq p (PadicInt.toZMod u)
  by_cases ha : a=0
  · have hb : b≠0 := by rintro rfl; simp [ha] at rep; exact nz rep.symm
    exact lift_one_coordinate odd u (a := b) (b := a) hb ((add_comm _ _).trans rep)
  · exact lift_one_coordinate odd u ha rep

theorem field_unit (odd : p≠2) {u : ℚ_[p]} (hu : ‖u‖=1) :
    ∃ y z : ℚ_[p], y^2+z^2=u := by
  let U : ℤ_[p] := ⟨u, hu.le⟩
  obtain ⟨y,z,rep⟩ := integral_unit odd (u := U) hu
  refine ⟨(y:ℚ_[p]),(z:ℚ_[p]),?_⟩
  change (y:ℚ_[p])^2+(z:ℚ_[p])^2=(U:ℚ_[p])
  exact congrArg (fun v : ℤ_[p] => (v:ℚ_[p])) rep

/-- For arbitrary local coefficients, either unit condition suffices.
In the coefficient-unit case one can take the norm of x arbitrarily large. -/
theorem coefficient_unit (odd : p≠2) (b C : ℚ_[p]) (unit : ‖b‖=1) (T : ℝ) :
    ∃ x y z : ℚ_[p], T<‖x‖ ∧ y^2+z^2=C-b*x^4 := by
  obtain ⟨x,hx⟩ := NormedField.exists_lt_norm ℚ_[p] (max T (max 1 ‖C‖))
  have large := (le_max_right T (max 1 ‖C‖)).trans_lt hx
  have one := (le_max_left 1 ‖C‖).trans_lt large
  have cx := (le_max_right 1 ‖C‖).trans_lt large
  have xn : x≠0 := by rintro rfl; norm_num at one
  have h4 : ‖x‖ ≤ ‖x‖^4 := by
    calc
      ‖x‖ = 1*‖x‖ := (one_mul _).symm
      _ ≤ ‖x‖^3*‖x‖ := mul_le_mul_of_nonneg_right (one_le_pow₀ one.le) (norm_nonneg _)
      _ = _ := (pow_succ _ _).symm
  have small : ‖C/x^4‖<1 := by
    rw [norm_div,norm_pow,div_lt_one (by positivity)]
    exact cx.trans_le h4
  have same : ‖C/x^4-b‖=1 := by
    rw [sub_eq_add_neg, Padic.add_eq_max_of_ne (by simpa [unit] using small.ne),
      norm_neg,unit,max_eq_right small.le]
  obtain ⟨y,z,sol⟩ := field_unit odd same
  refine ⟨x,x^2*y,x^2*z,(le_max_left ..).trans_lt hx,?_⟩
  field_simp [xn] at sol
  linear_combination sol

/-- The odd-place statement supplied by the rational fibre selector. -/
theorem surface_point (odd : p≠2) (b : ℕ) (C : ℚ) (hn : C≠0)
    (condition : p∣b → padicValRat p C=0) :
    ∃ x y z : ℚ_[p], y^2+z^2=(C:ℚ_[p])-(b:ℚ_[p])*x^4 := by
  by_cases hit : p∣b
  · have unit : ‖(C:ℚ_[p])‖=1 := by
      rw [Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero hn,condition hit]
      norm_num
    obtain ⟨y,z,rep⟩ := field_unit odd unit
    exact ⟨0,y,z,by simpa using rep⟩
  · have unit : ‖(b:ℚ_[p])‖=1 := Padic.norm_natCast_eq_one_iff.mpr
      (hp.out.coprime_iff_not_dvd.mpr hit)
    obtain ⟨x,y,z,_,rep⟩ := coefficient_unit odd b C unit 0
    exact ⟨x,y,z,rep⟩

end Sun4422.OddLocal

namespace Sun4422
open Polynomial

theorem good_fibre {a b r F : ℕ} (ha : 0<a) (hb : 0<b) (hr : 0<r)
    (cop : a.Coprime b) (oa : Odd a) (hf : 0<F) (H : ℕ) :
    ∃ (l : ℕ) (w : ℚ), let T := (r:ℚ)-(a:ℚ)*w^4
      l.Prime ∧ ¬l ∣ 2*a*r*(b*F) ∧ 0<w ∧ w<1/(H+1:ℚ) ∧ 0<T ∧
      padicValRat l (T/b)=1 ∧ Irreducible (C T-C (b:ℚ)*X^4) ∧
      (∃ x y z : ℝ, y^2+z^2=(T:ℝ)-(b:ℝ)*x^4) ∧
      (∀ (p : ℕ) [Fact p.Prime], ∃ x y z : ℚ_[p],
        y^2+z^2=(T:ℚ_[p])-(b:ℚ_[p])*x^4) := by
  obtain ⟨s,k,c,dyad⟩ := dyadic_target a b r oa hb hr
  obtain ⟨l,w,lp,avoid,_,ball,wp,small,pos,units,ord,irr⟩ :=
    FiberSelection.surface_fibre ha hb hr hf cop s k c H
  let T := (r:ℚ)-(a:ℚ)*w^4
  have no : ¬l∣b := fun h => avoid (h.trans ⟨2*a*r*F,by ring⟩)
  have val : padicValRat l (T/b)=1 := by
    let _ : Fact l.Prime := ⟨lp⟩
    rw [padicValRat.div pos.ne' (by exact_mod_cast hb.ne'),padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd no]
    simpa [T] using ord
  refine ⟨l,w,lp,avoid,wp,small,pos,val,irr,RationalDescent.real_point b pos.le,?_⟩
  intro p pp
  by_cases p2 : p=2
  · subst p
    exact dyad w ball
  · exact OddLocal.surface_point p2 b T pos.ne' (units p pp.out p2)

end Sun4422

theorem OMA.solution : OMA.R_arxiv_2010_05775_R2.H2 := by
  intro a b r ha hb hr cop oa
  obtain ⟨_,w,_,_,_,_,_,_,irr,real,loc⟩ :=
    Sun4422.good_fibre ha hb hr cop oa (by decide : 0<1) 0
  exact ⟨w,irr,real,loc⟩
