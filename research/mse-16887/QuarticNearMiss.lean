import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Necessary conditions for positive integer solutions of x^4+y^4+1=z^2.
Tito Piezas III posed this question at https://math.stackexchange.com/questions/16887.
The divisibility by ten and the basic difference-of-squares search are discussed at
https://mathoverflow.net/questions/61794. We use multiplicative orders of prime
divisors in both factorizations, then combine obstructions modulo 128 and 125. -/

namespace QuarticNearMiss

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private theorem primeFactorResidue {a p : ℕ} (ha : 2 ∣ a) (hp : p.Prime)
    (hd : p ∣ a^4+1) : p % 8 = 1 := by
  have hodd : p ≠ 2 := by
    rintro rfl
    obtain ⟨k,rfl⟩ := ha
    simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod] at hd
  let _ : Fact p.Prime := ⟨hp⟩
  have hzero : ((a : ZMod p)^4+1) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 hd
  have hfour : (a : ZMod p)^4 = -1 := eq_neg_of_add_eq_zero_left hzero
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hh := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)
  have hne : (a : ZMod p)^4 ≠ 1 := by
    intro h
    apply htwo
    linear_combination hzero - h
  have h8 : (a : ZMod p)^8 = 1 := by
    rw [show (8:ℕ) = 4*2 by decide, pow_mul, hfour]; norm_num
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ho : orderOf (a : ZMod p) = 8 :=
    orderOf_eq_prime_pow (p := 2) (n := 2) hne h8
  have hn : (a : ZMod p) ≠ 0 := by
    intro h
    simp [h] at h8
  have hd8 := ZMod.orderOf_dvd_card_sub_one hn
  rw [ho] at hd8
  have := hp.two_le
  omega

theorem divisorResidue {a : ℕ} (ha : 2 ∣ a) (d : ℕ) (hd : d ∣ a^4+1) :
    d % 8 = 1 := by
  revert hd
  induction d using induction_on_primes with
  | zero => simp
  | one => intro _; decide
  | prime_mul p b hp ih =>
    intro h
    have hp' := primeFactorResidue ha hp ((dvd_mul_right p b).trans h)
    have hb := ih ((dvd_mul_left b p).trans h)
    rw [Nat.mul_mod, hp', hb]

private theorem reducedEq {x y z : ℕ} (eqn : x^4+y^4+1=z^2) (m : ℕ) :
    ((x%m)^4+(y%m)^4+1)%m=(z%m)^2%m := by
  have lhs := (((Nat.mod_modEq x m).pow 4).add ((Nat.mod_modEq y m).pow 4)).add_right 1
  rw [eqn] at lhs
  exact lhs.trans ((Nat.mod_modEq z m).pow 2).symm

private def remFin (v m : ℕ) (hm : 0 < m) : Fin m := ⟨v%m,Nat.mod_lt _ hm⟩

private theorem smallResidues {x y z : ℕ} (eqn : x^4 + y^4 + 1 = z^2) :
    10 ∣ x ∧ 10 ∣ y ∧ (z % 8 = 1 ∨ z % 8 = 7) := by
  have mod4 : ∀ a b c : Fin 4,
      (a.val^4+b.val^4+1)%4=c.val^2%4 → a.val % 2=0 ∧ b.val % 2=0 := by decide
  have mod5 : ∀ a b c : Fin 5, (a.val^4+b.val^4+1)%5=c.val^2%5 → a.val=0 ∧ b.val=0 := by decide
  have e4 := mod4 (remFin x 4 (by decide)) (remFin y 4 (by decide)) (remFin z 4 (by decide)) (reducedEq eqn 4)
  have e5 := mod5 (remFin x 5 (by decide)) (remFin y 5 (by decide)) (remFin z 5 (by decide)) (reducedEq eqn 5)
  obtain ⟨h4x,h4y⟩ := e4
  obtain ⟨h5x,h5y⟩ := e5
  change x%4%2 = 0 at h4x
  change y%4%2 = 0 at h4y
  change x%5=0 at h5x
  change y%5=0 at h5y
  have hx : 10 ∣ x := by omega
  have hy : 10 ∣ y := by omega
  refine ⟨hx, hy, ?_⟩
  have mod16 : ∀ c : Fin 16, c.val^2%16=1 → c.val%8=1 ∨ c.val%8=7 := by decide
  have hx16 : 16 ∣ x^4 := pow_dvd_pow_of_dvd ((by decide : 2 ∣ 10).trans hx) 4
  have hy16 : 16 ∣ y^4 := pow_dvd_pow_of_dvd ((by decide : 2 ∣ 10).trans hy) 4
  have heq : z^2 % 16 = 1 := by rw [← eqn]; omega
  have hh : (z%16)^2%16=z^2%16 := (Nat.mod_modEq z 16).pow 2
  have hz := mod16 (remFin z 16 (by decide)) (hh.trans heq)
  change z%16%8=1 ∨ z%16%8=7 at hz
  omega

private theorem gap {x y z : ℕ} (h : x^4 + y^4 + 1 = z^2) :
    ∃ d : ℕ, z = d+y^2 ∧ d * (d+2*y^2) = x^4+1 := by
  have le : y^2 ≤ z := by
    by_contra! hh
    have less : z^2 < y^4 := by
      calc
        z^2 = z*z := by ring
        _ < y^2*y^2 := Nat.mul_self_lt_mul_self hh
        _ = y^4 := by ring
    omega
  refine ⟨z-y^2, by omega, ?_⟩
  have eq : z = (z-y^2)+y^2 := by omega
  nlinarith only [h, congrArg (fun t : ℕ => t^2) eq]

theorem restrictions {x y z : ℕ} (h : x^4 + y^4 + 1 = z^2) :
    20 ∣ x ∧ 20 ∣ y ∧ z%128=1 := by
  obtain ⟨hx10,hy10,hz⟩ := smallResidues h
  obtain ⟨d,hd,hprod⟩ := gap h
  have hdx : d ∣ x^4+1 := ⟨_, hprod.symm⟩
  have hr := divisorResidue ((by decide : 2 ∣ 10).trans hx10) d hdx
  obtain ⟨e,he,hprod'⟩ := gap (x:=y) (y:=x) (z:=z) (by simpa only [add_comm (y^4) (x^4)] using h)
  have her := divisorResidue ((by decide : 2 ∣ 10).trans hy10) e ⟨_,hprod'.symm⟩
  have sq8 : ∀ t : Fin 8, t.val%2=0 → t.val^2%8=0 ∨ t.val^2%8=4 := by decide
  have sq4 : ∀ t : Fin 8, t.val^2%8=0 → t.val%4=0 := by decide
  have get4 (v w : ℕ) (hev : 10 ∣ v) (hw : w%8=1) (heq : z=w+v^2) :
      20 ∣ v ∧ z%8=1 := by
    have e8 : z%8 = (w%8+(v^2)%8)%8 := by rw [heq, Nat.add_mod]
    let t := remFin v 8 (by decide)
    have hc : t.val^2%8=v^2%8 := (Nat.mod_modEq v 8).pow 2
    have hv := sq8 t (by change v%8%2=0; omega)
    rcases hv with hv|hv
    · have hh := sq4 t hv
      change v%8%4=0 at hh
      omega
    · omega
  obtain ⟨hx20,hz8⟩ := get4 x e hx10 her he
  obtain ⟨hy20,_⟩ := get4 y d hy10 hr hd
  refine ⟨hx20,hy20,?_⟩
  have hx4 : 4 ∣ x := (by decide : 4 ∣ 20).trans hx20
  have hy4 : 4 ∣ y := (by decide : 4 ∣ 20).trans hy20
  have hx256 : 256 ∣ x^4 := pow_dvd_pow_of_dvd hx4 4
  have hy256 : 256 ∣ y^4 := pow_dvd_pow_of_dvd hy4 4
  have heq : z^2 % 256 = 1 := by rw [← h]; omega
  have r : ∀ t : Fin 256, t.val%8=1 → t.val^2%256=1 → t.val%128=1 := by decide
  have hh : (z%256)^2%256=z^2%256 := (Nat.mod_modEq z 256).pow 2
  have hv := r (remFin z 256 (by decide)) (by change z%256%8=1; omega) (hh.trans heq)
  change z%256%128=1 at hv
  omega

theorem factorGap {x y z : ℕ} (hy : 0 < y) (h : x^4+y^4+1=z^2) :
    ∃ d : ℕ, 17 ≤ d ∧ d%8=1 ∧ z=d+y^2 ∧ d*(d+2*y^2)=x^4+1 := by
  obtain ⟨d,hd,he⟩ := gap h
  have heven : 2 ∣ x := (by decide : 2 ∣ 20).trans (restrictions h).1
  have hdiv : d ∣ x^4+1 := ⟨_,he.symm⟩
  have hr := divisorResidue heven d hdiv
  have h1 : d ≠ 1 := by
    rintro rfl
    simp only [one_mul] at he
    have hh : x^4=2*y^2 := by omega
    have hf := congrArg (fun n : ℕ => n.factorization 2) hh
    simp only [Nat.factorization_mul (by decide : (2:ℕ)≠0) (pow_ne_zero 2 hy.ne'),
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
      Nat.prime_two.factorization_self, smul_eq_mul] at hf
    omega
  have h9 : d ≠ 9 := by
    rintro rfl
    have hr3 := primeFactorResidue heven Nat.prime_three ((by decide : 3 ∣ 9).trans hdiv)
    omega
  exact ⟨d, by omega, hr, hd, he⟩

theorem gapResidues {x y z d : ℕ} (h : x^4+y^4+1=z^2) (hd : z=d+y^2) :
    (d%128=1 ∨ d%128=65 ∨ d%128=113) ∧
    (d%125=1 ∨ d%125=24 ∨ d%125=26 ∨ d%125=99 ∨ d%125=101 ∨ d%125=124) := by
  obtain ⟨hx20,hy20,hz128⟩ := restrictions h
  have h128 : z%128=(d%128+(y^2)%128)%128 := by rw [hd,Nat.add_mod]
  have h125 : z%125=(d%125+(y^2)%125)%125 := by rw [hd,Nat.add_mod]
  have reduce128 : (y%128)^2%128=y^2%128 := (Nat.mod_modEq y 128).pow 2
  have reduce125 : (y%125)^2%125=y^2%125 := (Nat.mod_modEq y 125).pow 2
  have sq128 : ∀ u : Fin 128, u.val%4=0 → u.val^2%128=0 ∨ u.val^2%128=16 ∨ u.val^2%128=64 := by decide
  have sy128 := sq128 (remFin y 128 (by decide)) (by change y%128%4=0; omega)
  change (y%128)^2%128=0 ∨ (y%128)^2%128=16 ∨ (y%128)^2%128=64 at sy128
  have sq125 : ∀ u : Fin 125, u.val%5=0 → u.val^2%125=0 ∨ u.val^2%125=25 ∨ u.val^2%125=100 := by decide
  have sy125 := sq125 (remFin y 125 (by decide)) (by change y%125%5=0; omega)
  change (y%125)^2%125=0 ∨ (y%125)^2%125=25 ∨ (y%125)^2%125=100 at sy125
  have hx625 : 625 ∣ x^4 := pow_dvd_pow_of_dvd ((by decide : 5 ∣ 20).trans hx20) 4
  have hy625 : 625 ∣ y^4 := pow_dvd_pow_of_dvd ((by decide : 5 ∣ 20).trans hy20) 4
  have hz125sq : z^2 % 125 = 1 := by rw [← h]; omega
  have rz : ∀ u : Fin 125, u.val^2%125=1 → u.val=1 ∨ u.val=124 := by decide
  have reduceZ : (z%125)^2%125=z^2%125 := (Nat.mod_modEq z 125).pow 2
  have sz := rz (remFin z 125 (by decide)) (reduceZ.trans hz125sq)
  change z%125=1 ∨ z%125=124 at sz
  constructor
  · rcases sy128 with hs|hs|hs <;> omega
  · rcases sz with hz|hz <;> rcases sy125 with hs|hs|hs <;> omega

private theorem residueLowerBound {d : ℕ} (h1 : 1 < d)
    (h2 : d%128=1 ∨ d%128=65 ∨ d%128=113)
    (h5 : d%125=1 ∨ d%125=24 ∨ d%125=26 ∨ d%125=99 ∨ d%125=101 ∨ d%125=124) :
    1601 ≤ d := by
  by_contra! small
  have cert : ∀ k : Fin 13, ∀ i : Fin 3, let r := [1,65,113].get i
      let n := 128*k.val+r
      n ≤ 1 ∨ 1601 ≤ n ∨ n%125 ∉ ([1,24,26,99,101,124] : List ℕ) := by decide
  let k : Fin 13 := ⟨d/128,by omega⟩
  have applyCert (i : Fin 3) (hr : d%128=[1,65,113].get i) : False := by
    have hc := cert k i
    have hd : 128*k.val+[1,65,113].get i=d := by change 128*(d/128)+_=d; omega
    dsimp only at hc
    rw [hd] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    omega
  rcases h2 with hr|hr|hr
  · exact applyCert 0 hr
  · exact applyCert 1 hr
  · exact applyCert 2 hr

theorem sizeBound {x y z : ℕ} (hy : 0 < y) (h : x^4+y^4+1=z^2) :
    3202*y^2+2563200 ≤ x^4 ∧ ¬ (x^4+1).Prime := by
  obtain ⟨d,hd,_,hz,he⟩ := factorGap hy h
  obtain ⟨h2,h5⟩ := gapResidues h hz
  have h1601 := residueLowerBound (by omega : 1<d) h2 h5
  have hb := Nat.mul_le_mul h1601 (show 1601+2*y^2 ≤ d+2*y^2 by omega)
  constructor
  · omega
  · intro hp
    have hdiv : d ∣ x^4+1 := ⟨_,he.symm⟩
    rcases (Nat.dvd_prime hp).mp hdiv with hd1|hdn
    · omega
    · have hl : d < d*(d+2*y^2) := by
        calc
          d = d*1 := by simp
          _ < d*(d+2*y^2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega

end QuarticNearMiss

#print axioms QuarticNearMiss.restrictions
#print axioms QuarticNearMiss.sizeBound
