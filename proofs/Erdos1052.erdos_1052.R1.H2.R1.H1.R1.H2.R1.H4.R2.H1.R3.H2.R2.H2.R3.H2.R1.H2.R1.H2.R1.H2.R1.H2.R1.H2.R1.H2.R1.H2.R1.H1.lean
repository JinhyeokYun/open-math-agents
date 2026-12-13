import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
If 257 divides the least period it cannot come from a residue field.
Projecting the doubling orbit to the modulus divided by 257 then
produces an entire coset. Choose a numerator in that coset which
forces three odd ceilings, one of which is divisible by three.
We reuse the elementary order lemmas and the passage from a bad
ceiling to a physical descendant from our earlier RigidPeriod proof.
For the complementary case the same translation argument as in
that proof needs just 257 steps, since a ceiling here exceeds 257.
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

theorem wieferich (hp : p.Prime) (ne : p ≠ 2) (hw : W ≠ 0)
    (h : p^2 ∣ 2^W - 1) (hn : ¬p ∣ W) : p^2 ∣ 2^(p-1)-1 := by
  haveI : Fact p.Prime := ⟨hp⟩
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

namespace PrimitiveArc
open RigidPeriod

variable {g a p h d : ℕ}

lemma restore (hg : 0<g) (hh : 0<h) (pp : p.Prime)
    (full : g ∣ 2^(h*p)-1) (part : ∀ q : ℕ, q.Prime → q ∣ g → q ∣ 2^h-1) :
    g ∣ (2^h-1)*p := by
  have hp := Nat.mul_ne_zero hh.ne' pp.ne_zero
  have hn := Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow hh.ne')
  apply (Nat.factorization_le_iff_dvd hg.ne' (Nat.mul_ne_zero hn pp.ne_zero)).mp
  intro q
  by_cases pq : q.Prime
  · by_cases qg : q ∣ g
    · have : Fact q.Prime := ⟨pq⟩
      have ne := no_two hp qg full
      have nd : ¬q ∣ 2 := fun e => ne ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp e)
      have e := padicValNat.pow_sub_pow (pq.odd_of_ne_two ne) (Nat.one_lt_two_pow hh.ne')
        (part q pq qg) (fun z => nd (pq.dvd_of_dvd_pow z)) pp.ne_zero
      rw [one_pow, ←pow_mul] at e
      have hv := (Nat.factorization_le_iff_dvd hg.ne'
        (Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow hp))).mpr full q
      rw [Nat.factorization_mul hn pp.ne_zero, Finsupp.add_apply]
      simp only [Nat.factorization_def _ pq] at hv ⊢
      exact hv.trans e.le
    · rw [Nat.factorization_eq_zero_of_not_dvd qg]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ pq]
    exact Nat.zero_le _

lemma spread_window (hg : 0<g) (hh : 0<h) (dd : 0<d) (eq : g = d*p)
    (ho : orderOf (2:ZMod g) = h*p)
    (hd : d ∣ 2^h-1) (co : g.Coprime a)
    (P : ℕ → Prop) (all : ∀ i : Fin p, P ((a*2^(h*i.val))%g)) :
    ∀ b < g, b % d = a % d → P b := by
  let v := fun j : Fin p => (a*2^(h*j.val))%g
  have small (j) : v j < g := Nat.mod_lt _ hg
  have lower (j) : v j % d = a%d := by
    have eq' : 2^(h*j.val) ≡ 1 [MOD d] := by
      have pow : (2:ZMod d)^(h*j.val)=1 :=
        orderOf_dvd_iff_pow_eq_one.mp ((mod_order.mp hd).trans (dvd_mul_right ..))
      rwa [←ZMod.natCast_eq_natCast_iff, Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    have dv : d ∣ g := by rw [eq];exact dvd_mul_right .. 
    exact ((Nat.mod_modEq _ _).of_dvd dv).trans (by simpa using eq'.mul_left a)
  let f : Fin p → Fin p := fun j => ⟨v j / d, (Nat.div_lt_iff_lt_mul dd).mpr (by
    rw [mul_comm,←eq]; exact small j)⟩
  have injective : Function.Injective f := by
    intro i j e
    have same : v i/d = v j/d := congrArg Fin.val e
    have tie : v i=v j := by
      have l := Nat.mod_add_div (v i) d
      have r := Nat.mod_add_div (v j) d
      rw [lower i,same] at l
      rw [lower j] at r
      omega
    have tie' : a*2^(h*i.val) ≡ a*2^(h*j.val) [MOD g] := tie
    have pow := Nat.ModEq.cancel_left_of_coprime co tie'
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat] at pow
    have rng (x : Fin p) : h*x.val ∈ Set.Iio (orderOf (2:ZMod g)) := by
      rw [Set.mem_Iio,ho]
      exact Nat.mul_lt_mul_of_pos_left x.isLt hh
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hh (pow_injOn_Iio_orderOf (rng i) (rng j) pow))
  intro b bg remd
  let y : Fin p := ⟨b/d,(Nat.div_lt_iff_lt_mul dd).mpr (by rw [mul_comm,←eq];exact bg)⟩
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective injective y
  have same : v j/d = b/d := congrArg Fin.val hj
  have tie : v j=b := by
    have l := Nat.mod_add_div (v j) d
    have r := Nat.mod_add_div b d
    rw [lower j,same] at l
    rw [remd] at r
    omega
  rw [←tie]
  exact all _


end PrimitiveArc

namespace PrimitiveArc
open RigidPeriod

variable {g z W a t p : ℕ}

/-- One order-drop prime forces a prescribed four-bit suffix in a single
orbit. No condition on the largest prime in g is needed. -/
theorem orbit (hg : 0<g) (hw : 0<W) (seed : 257 ∣ g) (full : g ∣ 2^W-1)
    (co : g.Coprime a) (pp : p.Prime) (p16 : 16 ≤ p) (pd : p ∣ orderOf (2:ZMod g))
    (avoid : ∀ q : ℕ, q.Prime → q ∣ g → ¬p ∣ q-1) :
    ∃ j : ℕ, 4 ≤ j ∧ j ≤ W ∧ (a*2^j)%g ≡ 3*g [MOD 16] := by
  obtain ⟨h,ho⟩ := pd
  rw [mul_comm] at ho
  have dg : h*p ∣ W := ho ▸ mod_order.mp full
  have hh : 0<h := Nat.pos_of_ne_zero (by intro e;rw [e,zero_mul] at dg;exact hw.ne' (zero_dvd_iff.mp dg))
  have ow : g ∣ 2^(h*p)-1 := mod_order.mpr (by rw [ho])
  have part (q : ℕ) (pq : q.Prime) (qg : q ∣ g) : q ∣ 2^h-1 := by
    have : Fact q.Prime := ⟨pq⟩
    have ne := no_two hw.ne' qg full
    have nd : ¬q ∣ 2 := fun e => ne ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp e)
    have nz : (2:ZMod q) ≠ 0 := by
      simpa using (mt (ZMod.natCast_eq_zero_iff 2 q).mp nd)
    have cop : (orderOf (2:ZMod q)).Coprime p :=
      ((pp.coprime_iff_not_dvd.mpr (avoid q pq qg)).symm).coprime_dvd_left
        (ZMod.orderOf_dvd_card_sub_one nz)
    exact mod_order.mpr (cop.dvd_of_dvd_mul_right (mod_order.mp (qg.trans ow)))
  have h4 : 4≤h := by
    by_contra! lt
    have le := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_two_pow hh.ne'))
      (part 257 (by norm_num) seed)
    have sm := Nat.pow_le_pow_right (by decide : 0<2) (show h≤3 by omega)
    omega
  have lift := restore hg hh pp ow part
  have pg : p ∣ g := by
    by_contra nd
    have proper := (pp.coprime_iff_not_dvd.mpr nd).symm.dvd_of_dvd_mul_right lift
    have le := Nat.le_of_dvd hh (mod_order.mp proper)
    rw [ho] at le
    exact (not_le_of_gt (by simpa using Nat.mul_lt_mul_of_pos_left pp.one_lt hh)) le
  obtain ⟨d,ed⟩ := pg
  rw [mul_comm] at ed
  have dd : 0<d := Nat.pos_of_ne_zero (by intro e;rw [e,zero_mul] at ed;omega)
  have dv : d ∣ 2^h-1 := by
    rw [ed] at lift
    exact Nat.dvd_of_mul_dvd_mul_right pp.pos lift
  have two : g.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun div => no_two hw.ne' div full rfl)).symm
  let b := (a*2^4+3*g)%(16*d)
  have bg : b<g := by
    refine (Nat.mod_lt _ (show 0<16*d by positivity)).trans_le ?_
    rw [ed,mul_comm 16];exact Nat.mul_le_mul_left _ p16
  have bd : b%d=(a*2^4)%d := by
    have div : d ∣ g := by rw [ed]; exact dvd_mul_right ..
    have r : 3*g ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right div _)
    exact ((Nat.mod_modEq _ _).of_dvd (dvd_mul_left d 16)).trans (by simpa using r.add_left (a*2^4))
  have s : b ≡ 3*g [MOD 16] := by
    have r : a*2^4 ≡ 0 [MOD 16] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left ..)
    exact ((Nat.mod_modEq _ _).of_dvd (dvd_mul_right 16 d)).trans (by simpa using r.add_right (3*g))
  let P := fun y : ℕ => ∃ j : ℕ, 4≤j ∧ j≤W ∧ (a*2^j)%g=y
  have hit := spread_window hg hh dd ed ho dv (co.mul_right (two.pow_right 4)) P
  have all (i : Fin p) : P ((a*2^4*2^(h*i.val))%g) := by
    refine ⟨4+h*i.val,by omega,?_,by rw [pow_add,←mul_assoc]⟩
    have lo := Nat.mul_le_mul_left h i.isLt
    rw [Nat.mul_succ] at lo
    have cap := Nat.le_of_dvd hw dg
    omega
  obtain ⟨j,pj,mj,ej⟩ := hit all b bg bd
  exact ⟨j,pj,mj,by rwa [ej]⟩

theorem ceiling (hg : 0<g) (hw : 0<W) (full : g ∣ 2^W-1)
    (ag : a<g) (eq : g*z=a+2^W*t)
    (hit : ∃ j : ℕ, 4 ≤ j ∧ j ≤ W ∧ (a*2^j)%g ≡ 3*g [MOD 16]) :
    ∃ k x : ℕ, k+4≤W ∧ z≤2^k*x ∧ 2^k*x<z+2^k ∧ x%16=3 := by
  obtain ⟨j,pj,mj,remd⟩ := hit
  let k := W-j
  let b := (a*2^j)%g
  have bg := Nat.mod_lt (a*2^j) hg
  have lk : k+j=W := Nat.sub_add_cancel mj
  have md : 2^W ≡ 1 [MOD g] := by
    have t := (Nat.modEq_zero_iff_dvd.mpr full).add_right 1
    rwa [Nat.sub_add_cancel (Nat.one_lt_two_pow hw.ne').le,zero_add] at t
  have dg : a+t ≡ 0 [MOD g] := by
    have u := Nat.modEq_zero_iff_dvd.mpr (show g ∣ a+2^W*t from ⟨z,eq.symm⟩)
    simpa using ((md.mul_right t).add_left a).symm.trans u
  have e : b+2^j*t ≡ 0 [MOD g] := by
    have c : a*2^j+2^j*t ≡ 0 [MOD g] := by simpa [add_mul,mul_comm] using dg.mul_right (2^j)
    exact ((Nat.mod_modEq _ _).add_right _).trans c
  obtain ⟨x,ex⟩ := Nat.modEq_zero_iff_dvd.mp e
  have eb : 2^k*b ≡ a [MOD g] := by
    have c : 2^k*(a*2^j) ≡ a [MOD g] := by
      rw [mul_left_comm,←pow_add,lk]
      simpa using md.mul_left a
    exact ((Nat.mod_modEq _ _).mul_left _).trans c
  have low : a≤2^k*b := by
    have v := Nat.mod_le (2^k*b) g
    rw [show (2^k*b)%g=a%g from eb,Nat.mod_eq_of_lt ag] at v
    exact v
  have eq' : g*(2^k*x)+a=g*z+2^k*b := by
    rw [mul_left_comm g,←ex,eq,←lk,pow_add]
    ring
  have high : 2^k*b < 2^k*g := Nat.mul_lt_mul_of_pos_left bg (by positivity)
  refine ⟨k,x,by omega,Nat.le_of_mul_le_mul_left (by omega) hg,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le g)
    rw [mul_add,mul_comm g (2^k)]
    omega
  · have cp : Nat.Coprime 16 g := by
      have c : Nat.Coprime 2 g := Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun div => no_two hw.ne' div full rfl)
      exact c.pow_left 4
    have r : 2^j*t ≡ 0 [MOD 16] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 2 pj) _)
    have q : g*x ≡ g*3 [MOD 16] := by
      rw [←ex,mul_comm g 3]
      simpa only [add_zero] using (show b ≡ 3*g [MOD 16] from remd).add r
    exact Nat.ModEq.cancel_left_of_coprime cp q

end PrimitiveArc

namespace PrimitiveArc
open RigidPeriod

variable {g z W a t p : ℕ}

theorem three (big : 257*2^W < z)
    (hit : ∃ k x : ℕ, k+4≤W ∧ z≤2^k*x ∧ 2^k*x<z+2^k ∧ x%16=3) :
    ∃ k≤W, ∃ x : ℕ, Odd x ∧ z≤2^k*x ∧ 2^k*x<z+2^k ∧ ¬x.Prime := by
  have nonprime (j y : ℕ) (le : j≤W) (lo : z≤2^j*y) (dv : 3 ∣ y) : ¬y.Prime := by
    intro prime
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) prime).mp dv
    have le' := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<2) le)
    rw [←eq,mul_comm (2^W)] at le'
    rw [←eq] at lo
    omega
  obtain ⟨k,x,le,lo,hi,remd⟩ := hit
  let m := x/16
  let y := 4*m+1
  let w := 2*m+1
  have ex : x=16*m+3 := by unfold m;omega
  have ey : 4*y=x+1 := by unfold y;omega
  have ew : 8*w=x+5 := by unfold w;omega
  have v : 3 ∣ x ∨ 3 ∣ y ∨ 3 ∣ w := by
    rcases (show m%3=0 ∨ m%3=1 ∨ m%3=2 by omega) with e|e|e
    · exact Or.inl ⟨16*(m/3)+1,by omega⟩
    · exact Or.inr (Or.inr ⟨2*(m/3)+1,by unfold w;omega⟩)
    · exact Or.inr (Or.inl ⟨4*(m/3)+3,by unfold y;omega⟩)
  have pk : 0<2^k := by positivity
  rcases v with vx|vy|vw
  · exact ⟨k,by omega,x,⟨8*m+1,by omega⟩,lo,hi,nonprime k x (by omega) lo vx⟩
  · have ty : 2^(k+2)*y=2^k*x+2^k := by
      rw [pow_add,mul_assoc,show (2:ℕ)^2=4 by decide,ey,mul_add,mul_one]
    have small : z ≤ 2^(k+2)*y := by omega
    refine ⟨k+2,by omega,y,⟨2*m,by dsimp [y];omega⟩,small,?_,nonprime _ _ (by omega) small vy⟩
    rw [ty,pow_add]
    norm_num
    omega
  · have tw : 2^(k+3)*w=2^k*x+2^k*5 := by
      rw [pow_add,mul_assoc,show (2:ℕ)^3=8 by decide,ew,mul_add]
    have small : z ≤ 2^(k+3)*w := by omega
    refine ⟨k+3,by omega,w,⟨m,rfl⟩,small,?_,nonprime _ _ (by omega) small vw⟩
    rw [tw,pow_add]
    norm_num
    omega

theorem early (hg : 0<g) (hw : 0<W) (full : g ∣ 2^W-1)
    (co : g.Coprime a) (ag : a<g) (eq : g*z=a+2^W*t)
    (sq : 257^2 ∣ g) (avoid : ∀ q∈g.primeFactors, ¬257 ∣ q-1)
    (big : 257*2^W < z) :
    ∃ k≤W, ∃ x : ℕ, Odd x ∧ z≤2^k*x ∧ 2^k*x<z+2^k ∧ ¬x.Prime := by
  have p : Nat.Prime 257 := by norm_num
  have ow := mod_order.mp full
  have pos : orderOf (2:ZMod g) ≠ 0 := by intro e;rw [e] at ow;exact hw.ne' (zero_dvd_iff.mp ow)
  have ord : 257 ∣ orderOf (2:ZMod g) := by
    by_contra bad
    have h := RigidPeriod.wieferich p (by decide) pos (sq.trans (mod_order.mpr (dvd_refl _))) bad
    exact (by decide : ¬(257:ℕ)^2 ∣ 2^(257-1)-1) h
  have seed : 257 ∣ g := (dvd_pow_self 257 (by decide : (2:ℕ)≠0)).trans sq
  refine three big (ceiling hg hw full ag eq (orbit hg hw seed full co p (by decide) ord ?_))
  exact fun q pq qg => avoid q (Nat.mem_primeFactors.mpr ⟨pq,qg,hg.ne'⟩)

end PrimitiveArc

namespace PrimitiveArc
open RigidPeriod
variable {g z W a t p b : ℕ}

lemma translation (hp : p.Prime) (hpW : p ∣ 2^W-1)
    (q : ℕ → ℕ) (prime : ∀ i < p, (q i).Prime) (large : ∀ i<p, p < q i)
    (jump : ∀ i : ℕ, i+1 < p → q (i+1)+b = 2^W*q i) : p ∣ b := by
  have : Fact p.Prime := ⟨hp⟩
  have z : (2 : ZMod p)^W = 1 := orderOf_dvd_iff_pow_eq_one.mp (mod_order.mp hpW)
  have cycle (i : ℕ) (hi : i < p) :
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
  have ej := cycle i hi
  rw [eq, add_eq_right] at ej
  have ev := (Nat.prime_dvd_prime_iff_eq hp (prime i hi)).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp ej)
  exact (large i hi).ne ev

lemma many (_hg : g ≠ 0) (hw : W ≠ 0) (h : g ∣ 2^W - 1)
    (cop : g.Coprime a) (off : b*g = a*(2^W-1)) (oa : Odd a) (ag : a < g)
    (seed : 257 ∣ g) (miss : ¬257 ∣ W)
    (eq : g*z = a+2^(W*257)*t) (big : 257*2^(W*257)<z) :
    ∃ k ≤ W*257, ∃ x : ℕ, Odd x ∧ z ≤ 2^k*x ∧ 2^k*x < z+2^k ∧ ¬x.Prime := by
  let m : ℕ := 2^W
  have pm : 1 < m := Nat.one_lt_two_pow hw
  have mp : 0 < m := by omega
  have gp : 0 < g := by omega
  rw [pow_mul] at eq
  change g*z = a+m^(257)*t at eq
  have md : m ≡ 1 [MOD g] := by
    have d := (Nat.modEq_zero_iff_dvd.mpr h).add_right 1
    rw [Nat.sub_add_cancel (show 1 ≤ 2^W from pm.le),zero_add] at d
    exact d
  have md' (i : ℕ) : a + m^i*t ≡ a+t [MOD g] := by
    simpa only [one_pow,one_mul] using ((md.pow i).mul_right t).add_left a
  have dg : a+t ≡ 0 [MOD g] :=
    (md' (257)).symm.trans (Nat.modEq_zero_iff_dvd.mpr ⟨z,eq.symm⟩)
  let f := fun i : ℕ => (a+m^(i+1)*t)/g
  have val (i : ℕ) : g * f i = a + m^(i+1)*t :=
    Nat.mul_div_cancel' (Nat.modEq_zero_iff_dvd.mp ((md' (i+1)).trans dg))
  have step (i : ℕ) (_ : i+1 < 257) : f (i+1)+b = 2^W*f i := by
    apply Nat.eq_of_mul_eq_mul_left gp
    change g*(f (i+1)+b) = g*(m*f i)
    rw [mul_add,val,mul_left_comm g m,val,mul_comm g b,off,pow_succ m (i+1)]
    change a+m^(i+1)*m*t+a*(m-1) = m*(a+m^(i+1)*t)
    have hm := congrArg (fun x : ℕ => a*x) (Nat.sub_add_cancel pm.le)
    rw [mul_add,mul_one] at hm
    rw [mul_add m,mul_comm m a,←hm]
    ring
  by_contra impossible
  have fact (i : ℕ) (hi : i<257) : 257 < f i ∧ (f i).Prime := by
    let j := 257-(i+1)
    have len : 257 = j+(i+1) := by unfold j; omega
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
    have eq2 : m^j = 2^(W*j) := (pow_mul _ _ _).symm
    have weight : m^j ≤ 2^(W*257) := by
      rw [eq2]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
    constructor
    · by_contra! le'
      have u := Nat.mul_le_mul weight le'
      rw [mul_comm (2^(W*257))] at u
      omega
    · by_contra np
      apply impossible
      refine ⟨W*j,Nat.mul_le_mul_left _ (by omega),f i,odd,?_,?_,np⟩ <;> rw [pow_mul]
      · exact le
      · exact lt
  have p257 : Nat.Prime 257 := by norm_num
  have db := translation p257 (seed.trans h) f (fun i hi => (fact i hi).2)
    (fun i hi => (fact i hi).1) step
  have cop' := cop.coprime_dvd_left seed
  have dvd : 257*g ∣ 2^W-1 := by
    apply (cop'.mul_left cop).dvd_of_dvd_mul_left
    rw [←off]
    exact Nat.mul_dvd_mul db (dvd_refl g)
  have sq : 257^2 ∣ 2^W-1 := by rw [pow_two];exact (Nat.mul_dvd_mul_left _ seed).trans dvd
  have bad := wieferich p257 (by decide) hw sq miss
  exact (by decide : ¬(257:ℕ)^2 ∣ 2^(257-1)-1) bad

theorem one_period (hg : 0<g) (hw : 0<W) (full : g ∣ 2^W-1)
    (co : g.Coprime a) (ag : a<g) (eq : g*z=a+2^W*t)
    (seed : 257 ∣ g) (m : 257 ∣ W) (oa : Odd a)
    (avoid : ∀ q∈g.primeFactors, ¬257 ∣ q-1) (big : 257*2^W < z) :
    ∃ k≤W, ∃ x : ℕ, Odd x ∧ z≤2^k*x ∧ 2^k*x<z+2^k ∧ ¬x.Prime := by
  have p257 : Nat.Prime 257 := by norm_num
  by_cases div : 257 ∣ orderOf (2:ZMod g)
  · refine three big (ceiling hg hw full ag eq (orbit hg hw seed full co p257 (by decide) div ?_))
    exact fun q pq qg => avoid q (Nat.mem_primeFactors.mpr ⟨pq,qg,hg.ne'⟩)
  let w := orderOf (2:ZMod g)
  have wd : w ∣ W := mod_order.mp full
  have le : w*257 ≤ W := Nat.le_of_dvd hw
    ((p257.coprime_iff_not_dvd.mpr div).symm.mul_dvd_of_dvd_of_dvd wd m)
  have sw : w ≠ 0 := by intro e;rw [e] at wd;exact hw.ne' (zero_dvd_iff.mp wd)
  have wdiv : g ∣ 2^w-1 := mod_order.mpr (dvd_refl _)
  obtain ⟨b,hb⟩ := (dvd_mul_of_dvd_right wdiv a : g ∣ a*(2^w-1))
  have off : b*g = a*(2^w-1) := (Nat.mul_comm b g).trans hb.symm
  have eq' : g*z = a+2^(w*257)*(2^(W-w*257)*t) := by
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le le,eq]
  have small := (Nat.mul_le_mul_left 257 (Nat.pow_le_pow_right (by decide : 0<2) le)).trans_lt big
  obtain ⟨k,hk,v⟩ := many hg.ne' sw wdiv co off oa ag seed div eq' small
  exact ⟨k,hk.trans le,v⟩

end PrimitiveArc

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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hs _P _path z hz g W a t hg hw h cop ag seed m oa avoid eq big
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

  exact RigidPeriod.forced raw (fun u pu nu nz =>
    supply u pu nu (by simpa only [mem_singleton] using nz)) hz big
    (PrimitiveArc.one_period (Nat.pos_of_ne_zero hg) (Nat.pos_of_ne_zero hw) h cop ag eq seed m oa avoid big)
