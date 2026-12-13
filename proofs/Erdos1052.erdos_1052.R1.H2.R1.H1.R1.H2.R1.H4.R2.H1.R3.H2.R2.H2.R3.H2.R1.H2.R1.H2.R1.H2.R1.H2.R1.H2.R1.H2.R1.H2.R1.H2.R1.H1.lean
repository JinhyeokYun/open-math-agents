import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
Every relevant odd ceiling must be a prime larger than 257 if no
split occurs. This gives mod 15 constraints on the next forty bits
at every rotation. Project to the two coprime moduli 257 and s.
Four rotations share the same s-coordinate. Enumerating possible
digits with residue masks forces this coordinate to have a period
dividing four in base 16. Its odd period forces constant digits,
and the only constant options 0 and 15 contradict its being
strictly between zero and one. The last passage to actual
descendants reuses our earlier RigidPeriod proof.
-/
namespace Quartet

def table (d : ℕ) : ℕ :=
  [27030,16644,8210,18,2308,0,260,256,146,130,0,0,18,0,2,2].getD d 0

def push (m d : ℕ) : ℕ :=
  ((m <<< d) ||| (m >>> (15-d))) &&& table d

def target (w : ℕ) : Bool :=
  let a := w/16^7%16
  a == w/16^3%16 && (a != w/16^6%16 || a != w/16^5%16 || a == 0 || a == 15)

def walk : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, w, _, _, _, _, _, _, _, _ => target w
  | j+1, w, a, b, c, d, i, k, m, n =>
    (List.range 16).all fun e =>
      let i' := push i ((a+e)%16)
      let k' := push k ((b+e)%16)
      let m' := push m ((c+e)%16)
      let n' := push n ((d+e)%16)
      i' == 0 || k' == 0 || m' == 0 || n' == 0 ||
        walk j (w+e*16^(9-j)) ((a+e)/16) ((b+e)/16) ((c+e)/16) ((d+e)/16) i' k' m' n'

def base (u : ℕ) := 16^10*u/257

def trial (u : ℕ) : Bool :=
  (List.range 2).all fun h =>
  (List.range 2).all fun i =>
  (List.range 2).all fun j =>
  (List.range 2).all fun k =>
  walk 10 0 (base u+h) (base (16*u%257)+i) (base (256*u%257)+j) (base (4096*u%257)+k)
    27030 27030 27030 27030

def good (x : ℕ) : Prop := x%3 ≠ 0 ∧ x%5 ≠ 0
instance (x : ℕ) : Decidable (good x) := by unfold good; infer_instance

def fit (m n j : ℕ) : Prop :=
  ∃ x : ℕ, m.testBit (x%15) = true ∧ ∀ h ≤ 4*j, good (x+n%2^h)

lemma table_ok : ∀ x : Fin 15, ∀ d : Fin 16,
    good x → good (x.val+d.val%2) → good (x.val+d.val%4) →
    good (x.val+d.val%8) → good (x.val+d.val) →
    (table d).testBit ((x.val+d.val)%15) = true := by decide +kernel

lemma step {m n j : ℕ} (h : fit m n (j+1)) :
    fit (push m (n%16)) (n/16) j := by
  obtain ⟨x,hx,g⟩ := h
  refine ⟨x+n%16,?_,?_⟩
  · have g0 := g 0 (by omega)
    have g1 := g 1 (by omega)
    have g2 := g 2 (by omega)
    have g3 := g 3 (by omega)
    have g4 := g 4 (by omega)
    unfold good at *
    norm_num at g0 g1 g2 g3 g4
    have t := table_ok ⟨x%15,by omega⟩ ⟨n%16,by omega⟩ (by unfold good;dsimp;omega)
      (by unfold good;dsimp;omega) (by unfold good;dsimp;omega)
      (by unfold good;dsimp;omega) (by unfold good;dsimp;omega)
    dsimp at t
    rw [show (x%15+n%16)%15 = (x+n%16)%15 by omega] at t
    rw [push,Nat.testBit_and,t,Bool.and_true,Nat.testBit_or,Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight]
    by_cases le : (x+n%16)%15 ≥ n%16
    · rw [decide_eq_true le,show (x+n%16)%15-n%16=x%15 by omega,hx];rfl
    · rw [show 15-n%16+(x+n%16)%15=x%15 by omega,hx,Bool.or_true]
  · intro r hr
    have u := g (4+r) (by omega)
    rw [pow_add,show (2:ℕ)^4=16 by decide] at u
    have h1 := Nat.mod_add_div (n%(16*2^r)) 16
    rw [Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_mul_right 16 (2^r))] at h1
    unfold good at *
    omega

lemma nonempty {m n j : ℕ} (h : fit m n j) : m ≠ 0 := by
  obtain ⟨x,hx,_⟩ := h
  rintro rfl
  simp at hx

lemma sound {j a b c d i k m n w v : ℕ} (hv : v < 16^j) (hj : j ≤ 10)
    (ha : fit i (a+v) j) (hb : fit k (b+v) j) (hc : fit m (c+v) j) (hd : fit n (d+v) j)
    (hw : walk j w a b c d i k m n = true) : target (w+v*16^(10-j)) = true := by
  induction j generalizing a b c d i k m n w v with
  | zero =>
    simp only [pow_zero] at hv
    simpa [show v=0 by omega,walk] using hw
  | succ j ih =>
    rw [walk,List.all_eq_true] at hw
    have u := hw (v%16) (List.mem_range.mpr (by omega))
    have next (a i : ℕ) (h : fit i (a+v) (j+1)) :
        fit (push i ((a+v%16)%16)) ((a+v%16)/16+v/16) j := by
      simpa only [show (a+v)%16=(a+v%16)%16 by omega,
        show (a+v)/16=(a+v%16)/16+v/16 by omega] using step h
    have A := next _ _ ha
    have B := next _ _ hb
    have C := next _ _ hc
    have D := next _ _ hd
    simp only [beq_iff_eq,Bool.or_eq_true,nonempty A,nonempty B,nonempty C,nonempty D,
      false_or] at u
    rw [pow_succ] at hv
    have hh := ih (v:=v/16) (by omega) (by omega) A B C D u
    rw [show 10-j=9-j+1 by omega,pow_succ] at hh
    rw [show 10-(j+1)=9-j by omega]
    convert hh using 2
    have eq := congrArg (fun y : ℕ => w+y*16^(9-j)) (Nat.mod_add_div v 16)
    rw [←eq]
    ring

end Quartet

namespace Quartet

def reps := [1,3,5,7,9,11,13,15,19,21,23,25,27,37,43,45]


set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem normrep : ∀ v : Fin 257, v ≠ 0 → ∃ j : Fin 16,
    (v.val*2^j.val)%257 ∈ reps := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem trial1 : trial 1 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem trial3 : trial 3 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem trial5 : trial 5 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem trial7 : trial 7 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem trial9 : trial 9 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem trial11 : trial 11 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem trial13 : trial 13 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem trial15 : trial 15 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem trial19 : trial 19 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem trial21 : trial 21 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem trial23 : trial 23 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem trial25 : trial 25 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem trial27 : trial 27 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem trial37 : trial 37 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem trial43 : trial 43 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem trial45 : trial 45 = true := by decide +kernel

lemma verify (u : ℕ) (hu : u ∈ reps) : trial u = true := by
  simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact trial1
  · exact trial3
  · exact trial5
  · exact trial7
  · exact trial9
  · exact trial11
  · exact trial13
  · exact trial15
  · exact trial19
  · exact trial21
  · exact trial23
  · exact trial25
  · exact trial27
  · exact trial37
  · exact trial43
  · exact trial45

end Quartet

namespace Quartet

lemma unitDouble {x : ℕ} (h : good x) (k : ℕ) : good (2^k*x) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ',mul_assoc]; unfold good at *;omega

lemma mask (x : ℕ) (h : good x) : Nat.testBit 27030 (x%15) = true := by
  have key : ∀ y : Fin 15, good y → Nat.testBit 27030 y = true := by decide
  exact key ⟨x%15,by omega⟩ (by unfold good at *;dsimp;omega)

variable {a g W D z t : ℕ}

def live (g a : ℕ) : Prop :=
  ∀ j : ℕ, fit 27030 (2^40*((a*2^j)%g)/g) 10

lemma fromOrbit (hg : 0 < g) (hW : 16 ≤ W) (hfull : 2^W ≡ 1 [MOD g])
    (hd : W ∣ D) (hD : W*6 ≤ D) (ag : a < g) (oa : Odd a)
    (eq : g*z = a+2^D*t) (big : 257*2^D < z)
    (ok : ∀ k ≤ D, ∀ x : ℕ, Odd x → z ≤ 2^k*x → 2^k*x < z+2^k → x.Prime) :
    live g a := by
  have full : 2^D ≡ 1 [MOD g] := by
    obtain ⟨r,hr⟩ := hd
    rw [hr,pow_mul];simpa using hfull.pow r
  have dg : a+t ≡ 0 [MOD g] := by
    have u := Nat.modEq_zero_iff_dvd.mpr (show g ∣ a+2^D*t from ⟨z,eq.symm⟩)
    simpa using ((full.mul_right t).add_left a).symm.trans u
  let b := fun j : ℕ => (a*2^j)%g
  let x := fun j : ℕ => (b j+2^j*t)/g
  have small (j : ℕ) : b j<g := Nat.mod_lt _ hg
  have val (j : ℕ) : g*x j=b j+2^j*t := by
    apply Nat.mul_div_cancel'
    apply Nat.modEq_zero_iff_dvd.mp
    have c : a*2^j+2^j*t ≡ 0 [MOD g] := by simpa [add_mul,mul_comm] using dg.mul_right (2^j)
    exact ((Nat.mod_modEq _ _).add_right _).trans c
  have add (j h : ℕ) : x (j+h) + 2^h*b j/g = 2^h*x j := by
    have beq : b (j+h) = 2^h*b j%g := by
      dsimp [b]
      rw [pow_add,←mul_assoc,Nat.mul_mod_mod,mul_comm (2^h)]
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [mul_add,val,mul_left_comm g (2^h),val,beq]
    have r := Nat.mod_add_div (2^h*b j) g
    rw [pow_add,mul_add (2^h)]
    rw [add_right_comm,r]
    ring
  have short (j h : ℕ) : 2^h*b j/g < 2^h :=
    (Nat.div_lt_iff_lt_mul hg).mpr (Nat.mul_lt_mul_of_pos_left (small j) (by positivity))
  have xz : x D = z := by
    apply Nat.eq_of_mul_eq_mul_left hg
    have bd : b D = a := by
      have e : a*2^D ≡ a [MOD g] := by simpa using full.mul_left a
      exact Eq.trans e (Nat.mod_eq_of_lt ag)
    rw [val,bd,eq]
  have prime (j : ℕ) (hj : j≤D) (o : Odd (x j)) : good (x j) := by
    let k := D-j
    have jk : j+k=D := by dsimp [k];omega
    have t0 := add j k
    rw [jk,xz] at t0
    have lo : z ≤ 2^k*x j := Nat.le.intro t0
    have h := ok k (by omega) _ o lo (by have := short j k;omega)
    have gt : 257 < x j := by
      by_contra! le
      have h' := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) (show k≤D by omega)) le
      rw [mul_comm _ 257] at h';omega
    have aux (p : ℕ) (hp : Nat.Prime p) (lp : p ≤ 257) : x j%p≠0 := by
      intro z0
      have := (Nat.prime_dvd_prime_iff_eq hp h).mp (Nat.dvd_iff_mod_eq_zero.mpr z0)
      omega
    exact ⟨aux 3 (by decide) (by decide),aux 5 (by decide) (by decide)⟩
  have iw : good (x W) := by
    apply prime W (by omega)
    have bw : b W = a := by
      have e : a*2^W ≡ a [MOD g] := by simpa using hfull.mul_left a
      exact Eq.trans e (Nat.mod_eq_of_lt ag)
    have e := val W
    rw [bw] at e
    have ev : 2 ∣ 2^W*t := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : W ≠ 0)) _
    rcases oa with ⟨r,hr⟩
    by_contra no
    have ft := dvd_mul_of_dvd_right (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp no)) g
    omega
  have units (j : ℕ) (wj : W≤j) (jd : j≤D) : good (x j) := by
    induction j, wj using Nat.le_induction with
    | base => exact iw
    | succ j wj ih =>
      by_cases o : Odd (x (j+1))
      · exact prime _ jd o
      have e := add j 1
      have v := short j 1
      have ev := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp o)
      rw [pow_one] at e v
      have same : x (j+1) = 2^1*x j := by
        have div : 2 ∣ 2*b j/g := (Nat.dvd_add_right ev).mp
          (e.symm ▸ (dvd_mul_right 2 (x j)))
        have tiny := Nat.eq_zero_of_dvd_of_lt div v
        rw [tiny,add_zero] at e
        exact e
      rw [same]
      exact unitDouble (ih (by omega)) 1
  intro j
  let r := W+j%W
  have wr : W ≤ r := by unfold r;omega
  have rd : r+40 ≤ D := by unfold r;have := Nat.mod_lt j (show W>0 by omega);omega
  have br : (a*2^j)%g=b r := by
    have e : 2^j ≡ 2^r [MOD g] := by
      have e1 : 2^r ≡ 2^(j%W) [MOD g] := by
        unfold r;rw [pow_add];simpa using hfull.mul_right (2^(j%W))
      have e2 : 2^j ≡ 2^(j%W) [MOD g] := by
        calc
          _ = 2^(j%W+W*(j/W)) := by rw [Nat.mod_add_div]
          _ ≡ _ [MOD g] := by rw [pow_add,pow_mul];simpa using (hfull.pow (j/W)).mul_left (2^(j%W))
      exact e2.trans e1.symm
    exact e.mul_left a
  rw [br]
  refine ⟨x (r+40),mask _ (units _ (by omega) rd),?_⟩
  intro h hh
  let l := r+40-h
  have el : l+h=r+40 := by unfold l;omega
  have m := add l h
  rw [el] at m
  have rem : (2^40*b r/g)%2^h=2^h*b l/g := by
    have lhs : x (r+40)+2^40*b r/g ≡ 0 [MOD 2^h] :=
      Nat.modEq_zero_iff_dvd.mpr ((add r 40).symm ▸
        (dvd_mul_of_dvd_left (pow_dvd_pow 2 (show h ≤ 40 by omega)) (x r)))
    have rhs : x (r+40)+2^h*b l/g ≡ 0 [MOD 2^h] :=
      Nat.modEq_zero_iff_dvd.mpr (m.symm ▸ dvd_mul_right (2^h) (x l))
    have e := Nat.ModEq.add_left_cancel' (x (r+40)) (lhs.trans rhs.symm)
    exact Eq.trans e (Nat.mod_eq_of_lt (short l h))
  rw [rem,m]
  exact unitDouble (units l (by omega) (by omega)) h

end Quartet

namespace Quartet

variable {a s u v : ℕ}

def full (s a : ℕ) := ∀ j : ℕ, fit 27030 (2^40*((a*2^j)%(257*s))/(257*s)) 10

def reaches (s a v u : ℕ) := ∃ j : ℕ, a*2^j ≡ 257*v+u*s [MOD 257*s]

lemma project (hs : 0<s) (L : full s a) (r : reaches s a v u) :
    ∃ c < 2, fit 27030 (base u+c+16^10*v/s) 10 := by
  obtain ⟨j,jv⟩ := r
  let w := 16^10*v/s
  let b := base u
  let q := 16^10*(257*v+u*s)/(257*s)
  have gp : 0<257*s := by omega
  have hi : b+w ≤ q := by
    apply (Nat.le_div_iff_mul_le gp).mpr
    have h1 : b*257 ≤ 16^10*u := Nat.div_mul_le_self _ _
    have h2 : w*s ≤ 16^10*v := Nat.div_mul_le_self _ _
    calc
      _ = b*257*s+w*s*257 := by ring
      _ ≤ 16^10*u*s+16^10*v*257 := Nat.add_le_add (Nat.mul_le_mul_right s h1) (Nat.mul_le_mul_right _ h2)
      _ = _ := by ring
  have lo : q < b+w+2 := by
    apply (Nat.div_lt_iff_lt_mul gp).mpr
    have h1 : 16^10*u < (b+1)*257 := (Nat.div_lt_iff_lt_mul (by decide : 0<257)).mp (Nat.lt_succ_self _)
    have h2 : 16^10*v < (w+1)*s := (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self _)
    calc
      _ = 16^10*u*s+16^10*v*257 := by ring
      _ < (b+1)*257*s+(w+1)*s*257 := Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right h1 hs)
        (Nat.mul_lt_mul_of_pos_right h2 (by decide))
      _ = _ := by ring
  let c := q-(b+w)
  refine ⟨c,by unfold c;omega,?_⟩
  change fit 27030 (b+c+w) 10
  rw [show b+c+w=q by unfold c;omega]
  have cut : q%2^40=2^40*((a*2^j)%(257*s))/(257*s) := by
    unfold q
    rw [show (16:ℕ)^10=2^40 by decide,←Nat.mod_mul_right_div_self,
      mul_comm (257*s) (2^40),Nat.mul_mod_mul_left,show (a*2^j)%(257*s)=(257*v+u*s)%(257*s) from jv]
  obtain ⟨x,hx,g⟩ := L j
  refine ⟨x,hx,fun h hh => ?_⟩
  have e := g h hh
  rwa [←cut,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (show h≤40 by omega))] at e

lemma inferTarget (hs : v < s) (hu : u ∈ reps) (L : full s a)
    (f : ∀ i : ℕ, reaches s a v (16^i*u%257)) : target (16^10*v/s) = true := by
  have sp : 0<s := by omega
  have un : u<257 := by
    have : ∀ y∈reps,y<257 := by decide +kernel
    exact this u hu
  have E := f 0
  rw [pow_zero,one_mul,Nat.mod_eq_of_lt un] at E
  obtain ⟨h,ph,H⟩ := project sp L E
  obtain ⟨i,pi,I⟩ := project sp L (f 1)
  obtain ⟨j,pj,J⟩ := project sp L (f 2)
  obtain ⟨k,pk,K⟩ := project sp L (f 3)
  have test := verify u hu
  simp only [trial,List.all_eq_true,List.mem_range] at test
  have ws : 16^10*v/s < 16^10 := (Nat.div_lt_iff_lt_mul sp).mpr
    (Nat.mul_lt_mul_of_pos_left hs (by positivity))
  simpa using sound ws (le_refl 10) H I J K (test h ph i pi j pj k pk)

def digit (s v k : ℕ) := 16^(k+1)*v/s%16

lemma digmod {x y : ℕ} (n : ℕ) (e : x ≡ y [MOD s]) :
    16^(n+1)*x/s%16=16^(n+1)*y/s%16 := by
  have h : 16^(n+1)*x ≡ 16^(n+1)*y [MOD s*16] := (e.mul_left' _).of_dvd
    (by rw [mul_comm s];exact Nat.mul_dvd_mul (dvd_pow_self _ (by omega)) (dvd_refl _))
  rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self,show _%_ = _%_ from h]

lemma flip {k : ℕ}
    (t : target (16^10*((16^k*v)%s)/s) = true) :
    digit s v (k+2)=digit s v (k+6) ∧
      (digit s v (k+2)=digit s v (k+3) → digit s v (k+2)=digit s v (k+4) →
       digit s v (k+2)=0 ∨ digit s v (k+2)=15) := by
  have key (n j : ℕ) (h : n+1+j=10) :
      16^10*((16^k*v)%s)/s/16^j%16 = digit s v (k+n) := by
    rw [←h,pow_add (16:ℕ) (n+1),mul_comm (16^(n+1)),mul_assoc,
      Nat.div_div_eq_div_mul,mul_comm s (16^j),←Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel_left _ (by positivity : 0 < 16^j)]
    unfold digit
    rw [show k+n+1=n+1+k by omega,pow_add (16:ℕ) (n+1),mul_assoc]
    exact digmod n (Nat.mod_modEq _ _)
  have e1 := key 2 7 rfl
  have e2 := key 6 3 rfl
  have e3 := key 3 6 rfl
  have e4 := key 4 5 rfl
  simp only [target,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,e1,e2,e3,e4] at t
  exact ⟨t.1,by grind⟩

end Quartet

namespace Quartet

variable {a s m v : ℕ}

lemma invert {d y : ℕ} (hs : 0<s) (co : s.Coprime d) :
    ∃ x : Fin s, y ≡ d*x.val [MOD s] := by
  let f : Fin s → Fin s := fun x => ⟨(d*x.val)%s,Nat.mod_lt _ hs⟩
  have inj : Function.Injective f := by
    intro i j eq
    have e : d*i.val ≡ d*j.val [MOD s] := congrArg Fin.val eq
    have h := Nat.ModEq.cancel_left_of_coprime co e
    exact Fin.ext ((Nat.mod_eq_of_lt i.isLt).symm.trans (Eq.trans h (Nat.mod_eq_of_lt j.isLt)))
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj ⟨y%s,Nat.mod_lt _ hs⟩
  exact ⟨x,congrArg Fin.val hx.symm⟩

lemma normalize (hs : 1<s) (co : (257*s).Coprime a) (c : Nat.Coprime 257 s)
    (two : s.Coprime 2) :
    ∃ u v i : ℕ, u∈reps ∧ 0<v ∧ v<s ∧
      a*2^i ≡ u*s [MOD 257] ∧ a*2^i ≡ 257*v [MOD s] := by
  obtain ⟨b,hb⟩ := invert (y:=a) (by decide : 0<257) c
  have nz : b ≠ 0 := by
    intro e
    rw [e,Fin.val_zero,mul_zero] at hb
    have u := co.coprime_dvd_left (dvd_mul_right 257 s)
    exact (show ¬257∣a from (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 257)).mp u)
      (Nat.modEq_zero_iff_dvd.mp hb)
  obtain ⟨i,hi⟩ := normrep b nz
  obtain ⟨z,hz⟩ := invert (y:=a*2^i.val) (by omega : 0<s) c.symm
  refine ⟨_,z,i,hi,?_,z.isLt,?_,hz⟩
  · by_contra! small
    rw [show z.val=0 by omega,mul_zero] at hz
    have cp := (co.coprime_dvd_left (dvd_mul_left s 257)).mul_right (two.pow_right i.val)
    have d := Nat.modEq_zero_iff_dvd.mp hz
    have eq := cp.gcd_eq_one
    rw [Nat.gcd_eq_left d] at eq
    omega
  · have t := hb.mul_right (2^i.val)
    rw [mul_assoc,mul_comm s] at t
    exact t.trans ((Nat.mod_modEq _ _).symm.mul_right _)

lemma lift (sp : 0<s) (cl : m%4=1) (sm : 16^m ≡ 1 [MOD s])
    (co : (257*s).Coprime a) (L : full s a) (hs : 1<s) :
    ∃ v : ℕ, 0<v ∧ v<s ∧
      ∀ k : ℕ, target (16^10*((16^k*v)%s)/s) = true := by
  have c4 : 16^4 ≡ 1 [MOD 257] := by decide
  have mm : 16^m ≡ 16 [MOD 257] := by
    rw [show m=4*(m/4)+1 by omega,pow_succ,pow_mul]
    simpa using (c4.pow (m/4)).mul_right 16
  have c : Nat.Coprime 257 s := by
    refine (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 257)).mpr ?_
    intro d
    exact (by decide : ¬16 ≡ 1 [MOD 257]) (mm.symm.trans (sm.of_dvd d))
  have two : s.Coprime 2 := by
    have h : 2 ∣ 16^m := (by decide : 2∣16).trans (dvd_pow_self _ (by omega))
    apply (Nat.prime_two.coprime_iff_not_dvd.mpr _).symm
    intro d
    exact (by decide : ¬0 ≡ 1 [MOD 2]) ((Nat.modEq_zero_iff_dvd.mpr h).symm.trans (sm.of_dvd d))
  obtain ⟨u,v,r,hu,vp,vs,ru,rv⟩ := normalize hs co c two
  refine ⟨v,vp,vs,fun k => inferTarget (Nat.mod_lt _ sp) hu L (fun i => ?_)⟩
  let d := k+m*(i+3*k)
  have mt : 16^d ≡ 16^k [MOD s] := by
    rw [show d=k+m*(i+3*k) from rfl,pow_add,pow_mul]
    simpa using (sm.pow (i+3*k)).mul_left (16^k)
  have mu : 16^d ≡ 16^i [MOD 257] := by
    unfold d
    rw [pow_add,pow_mul]
    refine ((mm.pow (i+3*k)).mul_left (16^k)).trans ?_
    rw [←pow_add,show k+(i+3*k)=i+4*k by omega,pow_add,pow_mul]
    simpa using (c4.pow k).mul_left (16^i)
  refine ⟨r+4*d,?_⟩
  rw [pow_add,pow_mul,←mul_assoc,show (2:ℕ)^4=16 by decide]
  apply (Nat.modEq_and_modEq_iff_modEq_mul c).mp
  constructor
  · rw [Nat.modEq_modulus_mul_add_iff]
    have t := ru.mul mu
    rw [show u*s*16^i=16^i*u*s by ring] at t
    exact t.trans ((Nat.mod_modEq _ _).symm.mul_right _)
  · rw [Nat.modEq_add_mul_modulus_iff]
    have t := rv.mul mt
    rw [show 257*v*16^k=257*(16^k*v) by ring] at t
    exact t.trans ((Nat.mod_modEq _ _).symm.mul_left _)

lemma contradiction (cl : m%4=1) (sm : 16^m ≡ 1 [MOD s])
    (vp : 0<v) (vs : v<s)
    (all : ∀ k : ℕ, target (16^10*((16^k*v)%s)/s) = true) : False := by
  let f (k : ℕ) := digit s v (k+2)
  have period4 (k j : ℕ) : f (k+4*j)=f k := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show k+4*(j+1)=k+4*j+4 by omega]
      exact (flip (all (k+4*j))).1.symm.trans ih
  have period (k : ℕ) : f (k+m)=f k := by
    unfold f digit
    rw [show k+m+2+1=k+2+1+m by omega,pow_add,mul_assoc]
    apply digmod (k+2)
    simpa using sm.mul_right v
  have const (k : ℕ) : f k=f 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      calc
        f (k+1) = f (k+1+4*(m/4)) := (period4 _ _).symm
        _ = f (k+m) := by rw [show k+1+4*(m/4)=k+m by omega]
        _ = f 0 := (period _).trans ih
  have cases : f 0=0 ∨ f 0=15 := (flip (all 0)).2 (const 1).symm (const 2).symm
  let x (k : ℕ) := 16^(k+2)*v%s
  have per : x m=x 0 := by
    unfold x
    rw [show m+2=0+2+m by omega,pow_add,mul_assoc]
    exact ((sm.mul_right v).mul_left (16^(0+2))).trans (by rw [one_mul])
  have nz (k : ℕ) : 0<x k := by
    apply Nat.pos_of_ne_zero
    intro z
    have mp : 0 < m := by omega
    have cp : Nat.Coprime 16 s := Nat.coprime_of_mul_modEq_one (16^(m-1))
      (by rw [←pow_succ',Nat.sub_add_cancel mp]; exact sm)
    have d := (cp.pow_left (k+2)).symm.dvd_of_dvd_mul_left (Nat.dvd_iff_mod_eq_zero.mpr z)
    exact (not_le_of_gt vs) (Nat.le_of_dvd vp d)
  have small (k : ℕ) : x k<s := Nat.mod_lt _ (by omega)
  have eq (k : ℕ) : x (k+1)+s*f 0=16*x k := by
    have e : (16*x k)%s=x (k+1) := by
      unfold x
      rw [Nat.mul_mod_mod,show k+1+2=k+2+1 by omega,pow_succ' (16:ℕ) (k+2),mul_assoc]
    have u : 16*x k/s=f k := by
      have h := digmod 0 (Nat.mod_modEq (16^(k+2)*v) s)
      have low : 16*x k/s < 16 := (Nat.div_lt_iff_lt_mul (by omega : 0<s)).mpr
        (Nat.mul_lt_mul_of_pos_left (small k) (by decide))
      unfold f digit
      rw [pow_succ',mul_assoc]
      rw [←Nat.mod_eq_of_lt low]
      exact h
    have t := Nat.mod_add_div (16*x k) s
    rwa [e,u,const k] at t
  rcases cases with h|h
  · have lt : StrictMono x := strictMono_nat_of_lt_succ fun k => by
      have t := eq k
      rw [h,mul_zero] at t
      have := nz k
      omega
    exact (lt (by omega : 0 < m)).ne per.symm
  · have lt : StrictAnti x := strictAnti_nat_of_succ_lt fun k => by
      have t := eq k
      rw [h] at t
      have := small k
      omega
    exact (lt (by omega : 0 < m)).ne per

end Quartet


namespace Quartet

theorem obstruct {g W a t D z : ℕ} (hg : 257<g) (seed : 257∣g)
    (hw : W ≠ 0) (h : g∣2^W-1) (cop : g.Coprime a) (ag : a<g) (oa : Odd a)
    (m : ∃ j : ℕ, Odd j ∧ g/257∣16^j-1)
    (hd : W∣D) (large : W*6≤D) (eq : g*z=a+2^D*t) (big : 257*2^D<z) :
    ∃ k≤D, ∃ x : ℕ, Odd x ∧ z≤2^k*x ∧ 2^k*x < z+2^k ∧ ¬x.Prime := by
  obtain ⟨s,es⟩ := seed
  subst g
  obtain ⟨j,oj,dj⟩ := m
  rw [Nat.mul_div_cancel_left _ (by decide : 0<257)] at dj
  have hj : 16^j ≡ 1 [MOD s] := by
    have t := (Nat.modEq_zero_iff_dvd.mpr dj).add_right 1
    rwa [Nat.sub_add_cancel (Nat.one_le_pow j 16 (by decide)),zero_add] at t
  have cl : j*j%4=1 := by
    obtain ⟨u,hu⟩ := oj
    rw [hu,show (2*u+1)*(2*u+1)=1+4*(u*u+u) by ring,Nat.add_mul_mod_self_left]
  have sj : 16^(j*j) ≡ 1 [MOD s] := by rw [pow_mul];simpa using hj.pow j
  have w : 16 ≤ W := by
    have minper : ∀ k : Fin 16, k.val ≠ 0 → ¬257 ∣ 2^k.val-1 := by decide +kernel
    by_contra! lo
    exact minper ⟨W,lo⟩ hw ((dvd_mul_right 257 s).trans h)
  have hwg : 2^W ≡ 1 [MOD 257*s] := by
    have t := (Nat.modEq_zero_iff_dvd.mpr h).add_right 1
    rwa [Nat.sub_add_cancel (Nat.one_le_pow W 2 (by decide)),zero_add] at t
  by_contra no
  push Not at no
  have L := fromOrbit (by omega) w hwg hd large ag oa eq big no
  obtain ⟨v,vp,vs,f⟩ := lift (by omega) cl sj cop L (by omega)
  exact contradiction cl sj vp vs f

end Quartet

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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hs _P _path z hz g W a t D hg seed hw h cop ag oa m hd large eq big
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
    (Quartet.obstruct hg seed hw h cop ag oa m hd large eq big)
