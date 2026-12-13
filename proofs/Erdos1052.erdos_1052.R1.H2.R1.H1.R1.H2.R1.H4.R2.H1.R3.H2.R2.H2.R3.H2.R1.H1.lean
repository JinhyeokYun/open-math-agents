import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1

-- Credit: @JinhyeokYun
/-! Why the finite test uses two tracks and 51 bits.

If the descent from a prime z has not split, successive sums of the
exponents u in p + 1 = 2^u t mark the set bits of -z. A prefix A
before a set bit at position s satisfies z + A = 2^s p. In particular
A must avoid -z modulo 11 as long as p is prime and greater than 11.

The low four bits are 1111. Their prefixes 0, 1, 3, 7 initialize the
bit mask to 139. The mask 2047 would cover all eleven residues.
The congruences modulo 3 and 5 force every gap except possibly the
last to be 1 modulo 4. The ready flag allows this last exception.
At each precision the two words must also have product 1/257 in
the residue ring. The kernel checks the 47 remaining bits, and
the descent lemmas below show that the test covers every such path. -/
namespace Top257

structure Track where
  val : ℕ
  next : ℕ
  ready : Bool
  used : ℕ

def initial : Track := ⟨15,0,true,139⟩

def add (n : ℕ) (t : Track) : Track :=
  ⟨t.val+2^n,(n+1)%4,n%4==t.next,t.used ||| 2^(t.val%11)⟩

def choices (n : ℕ) (t : Track) :=
  if t.ready && (add n t).used != 2047 then [t,add n t] else [t]

def see (n : ℕ) (x y : Track) := (257*x.val*y.val)%2^n == 1

def stop : ℕ → ℕ → Track → Track → Bool
| 0, _, _, _ => false
| k+1, n, x, y => (choices n x).all fun a =>
    (choices n y).all fun b => !(see (n+1) a b) || stop k (n+1) a b

set_option maxRecDepth 3000 in
set_option maxHeartbeats 16000000 in
theorem stopped : stop 47 4 initial initial = true := by decide +kernel

end Top257

namespace Top257


def ban (q : ℕ) := (11-q%11)%11
def Good (x : ℕ) := ¬3 ∣ x ∧ ¬5 ∣ x ∧ ¬11 ∣ x

structure Free (Q : ℕ → Prop) (q : ℕ) : Prop where
  init : Q q
  root : q%16=1
  good : ∀ x, Q x → Good x
  down : ∀ y, Q y → ∀ v x, Odd x → q ≤ 2^51*x → y+1 = 2^v*x → Q x

structure Follows (Q : ℕ → Prop) (q n : ℕ) (t : Track) : Prop where
  res : 2^n ∣ q+t.val
  miss : t.used.testBit (ban q) = false
  loc : ∃ s y, s<n ∧ Q y ∧ q+t.val=2^s*(y+1) ∧ t.next=(s+1)%4 ∧
    (if t.ready then y%15=1 else 3 ∣ y+1 ∨ 5 ∣ y+1)

variable {Q : ℕ → Prop} {q n : ℕ} {t : Track}

set_option maxHeartbeats 1200000 in
lemma Free.start (f : Free Q q) : Follows Q q 4 initial := by
  let z := q/16
  have eq : q = 16*z+1 := by unfold z; have := f.root; omega
  have m1 := f.down q f.init 1 (8*z+1) ⟨4*z,by omega⟩ (by omega) (by norm_num;omega)
  have m2 := f.down _ m1 1 (4*z+1) ⟨2*z,by omega⟩ (by omega) (by norm_num;omega)
  have m3 := f.down _ m2 1 (2*z+1) ⟨z,rfl⟩ (by omega) (by norm_num;omega)
  have a := f.good _ f.init
  have b := f.good _ m1
  have c := f.good _ m2
  have d := f.good _ m3
  unfold Good at *
  refine ⟨by change 16 ∣ q+15; omega, ?_, 3,_,by decide,m3,by change q+15 = 8*(2*z+1+1);omega,rfl,?_⟩
  · change Nat.testBit 139 (ban q) = false
    have bl : ban q < 11 := Nat.mod_lt _ (by decide)
    generalize h : ban q = j at *
    unfold ban at h
    interval_cases j <;> first | decide | omega
  · change (2*z+1)%15=1
    have dp : z%15 = 0 := by
      have le := Nat.mod_lt z (by decide : 0<15)
      generalize h : z%15 = j at *
      interval_cases j <;> omega
    omega

set_option maxHeartbeats 1200000 in
lemma phase {v x y : ℕ} (ready : y%15=1) (eq : y+1=2^v*x) :
    if v%4 = 1 then x%15=1 else 3 ∣ x+1 ∨ 5 ∣ x+1 := by
  have pow : 2^v ≡ 2^(v%4) [MOD 15] := by
    have h := ((show 2^4 ≡ 1 [MOD 15] by decide).pow (v/4)).mul_right (2^(v%4))
    rw [one_pow,one_mul,←pow_mul,←pow_add,Nat.div_add_mod] at h
    exact h
  have h : (y+1)%15 = (2^(v%4)*x)%15 := by rw [eq]; exact pow.mul_right _
  have le := Nat.mod_lt v (by decide : 0<4)
  generalize hz : v%4 = j at *
  interval_cases j <;> norm_num at h ⊢ <;> omega

set_option maxHeartbeats 1200000 in
lemma advance (f : Free Q q) (fo : Follows Q q n t) (hn : n<51) :
    ∃ u ∈ choices n t, Follows Q q (n+1) u := by
  obtain ⟨s,y,sn,ym,eq,nn,ph⟩ := fo.loc
  by_cases d : 2^(n+1) ∣ q+t.val
  · refine ⟨t,?_,d,fo.miss,s,y,by omega,ym,eq,nn,ph⟩
    unfold choices
    split <;> simp
  obtain ⟨x,hx⟩ := fo.res
  have odd : Odd x := by
    by_contra h
    obtain ⟨a,ea⟩ := Nat.not_odd_iff_even.mp h
    exact d ⟨a,by rw [pow_succ,hx,ea]; ring⟩
  have xy : y+1 = 2^(n-s)*x := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^s)
    rw [←eq,hx,←mul_assoc,←pow_add,Nat.add_sub_of_le sn.le]
  have eligible : q ≤ 2^51*x := by
    calc
      q ≤ q+t.val := Nat.le_add_right _ _
      _ = _ := hx
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hn.le)
  have xm := f.down _ ym _ _ odd eligible xy
  obtain ⟨a,b,c⟩ := f.good _ xm
  have ready : t.ready = true := by
    by_contra h
    rw [if_neg h] at ph
    rcases ph with h|h
    · rw [xy] at h
      exact (Nat.prime_three.dvd_mul.mp h).elim
        (fun z => (show ¬ 3 ∣ 2 by decide) (Nat.prime_three.dvd_of_dvd_pow z)) a
    · rw [xy] at h
      have p : Nat.Prime 5 := by decide
      exact (p.dvd_mul.mp h).elim (fun z => (show ¬ 5 ∣ 2 by decide) (p.dvd_of_dvd_pow z)) b
  rw [if_pos ready] at ph
  have ne : t.val%11 ≠ ban q := by
    intro bad
    unfold ban at bad
    have h : 11 ∣ q+t.val := by omega
    rw [hx] at h
    have p : Nat.Prime 11 := by decide
    exact (p.dvd_mul.mp h).elim (fun z => (show ¬ 11 ∣ 2 by decide) (p.dvd_of_dvd_pow z)) c
  have miss : (add n t).used.testBit (ban q) = false := by
    change Nat.testBit (t.used ||| 2^(t.val%11)) (ban q) = false
    rw [Nat.testBit_lor,fo.miss,Nat.testBit_two_pow_of_ne ne]
    rfl
  have active : (add n t).used ≠ 2047 := by
    intro bad
    rw [bad] at miss
    have le : ban q < 11 := Nat.mod_lt _ (by decide)
    generalize ban q = j at *
    interval_cases j <;> contradiction
  refine ⟨add n t,by simp [choices,ready,active],?_,miss,n,x,by omega,xm,?_,rfl,?_⟩
  · obtain ⟨z,hz⟩ := odd
    refine ⟨z+1,?_⟩
    change q+(t.val+2^n) = 2^(n+1)*(z+1)
    rw [←add_assoc,hx,hz,pow_succ]; ring
  · change q+(t.val+2^n) = 2^n*(x+1)
    rw [←add_assoc,hx];ring
  · simp only [add,beq_iff_eq,nn]
    simp only [show n%4=(s+1)%4 ↔ (n-s)%4=1 by omega]
    exact phase ph xy

end Top257

namespace Top257

variable {Q R : ℕ → Prop} {q r n : ℕ} {x y : Track}

lemma visible (f : Follows Q q n x) (g : Follows R r n y) (pos : 0 < n) (hn : n ≤ 51)
    (eq : 257*q*r ≡ 1 [MOD 2^51]) : see n x y = true := by
  have a := (Nat.modEq_zero_iff_dvd.mpr f.res).mul_right r
  have b := (Nat.modEq_zero_iff_dvd.mpr g.res).mul_left x.val
  rw [add_mul,zero_mul] at a
  rw [mul_add,mul_zero,add_comm] at b
  have h := (Nat.ModEq.add_right_cancel' _ (b.trans a.symm)).mul_left 257
  rw [←mul_assoc,←mul_assoc] at h
  have j := h.trans (eq.of_dvd (pow_dvd_pow _ hn))
  have hp : 1 < 2^n := Nat.one_lt_pow (by omega) (by decide)
  exact beq_iff_eq.mpr (Eq.trans j (Nat.mod_eq_of_lt hp))

lemma impossible (f : Free Q q) (g : Free R r) (eq : 257*q*r ≡ 1 [MOD 2^51])
    {k : ℕ} (len : n+k = 51)
    (a : Follows Q q n x) (b : Follows R r n y) (cut : stop k n x y = true) : False := by
  induction k generalizing n x y with
  | zero => simp [stop] at cut
  | succ k ih =>
    obtain ⟨u,hu,du⟩ := advance f a (by omega)
    obtain ⟨v,hv,dv⟩ := advance g b (by omega)
    rw [stop] at cut
    have next := List.all_eq_true.mp (List.all_eq_true.mp cut _ hu) _ hv
    simp only [visible du dv (by omega) (by omega) eq,Bool.not_true,Bool.false_or] at next
    exact ih (by omega) du dv next

theorem no_pair (f : Free Q q) (g : Free R r) (eq : 257*q*r ≡ 1 [MOD 2^51]) : False :=
  impossible f g eq (by decide) f.start g.start stopped

def edge (y x : ℕ) := y.Prime ∧ Odd x ∧ ∃ v : ℕ, y+1 = 2^v*x
def obstruction (q : ℕ) : Prop :=
  ∃ y x : ℕ, Relation.ReflTransGen edge q y ∧ y.Prime ∧ edge y x ∧
    q ≤ 2^51*x ∧ ¬x.Prime

def visited (q y : ℕ) : Prop :=
  Relation.ReflTransGen edge q y ∧ y.Prime ∧ q ≤ 2^51*y

theorem clear_track (pr : q.Prime) (big : 11*2^51 < q) (m : q%16=1)
    (ok : ¬obstruction q) : Free (visited q) q := by
  refine ⟨⟨.refl,pr,by omega⟩,m,?_,?_⟩
  · intro x hx
    obtain ⟨_,prime,low⟩ := hx
    have h : ∀ d : ℕ, 2 ≤ d → d ≤ 11 → ¬d∣x := by
      intro d a b dv
      rcases prime.eq_one_or_self_of_dvd d dv with eq|eq <;> omega
    exact ⟨h 3 (by decide) (by decide),h 5 (by decide) (by decide),h 11 (by decide) le_rfl⟩
  · intro y hy v x odd low eq
    have e : edge y x := ⟨hy.2.1,odd,v,eq⟩
    refine ⟨hy.1.tail e,?_,low⟩
    by_contra bad
    exact ok ⟨y,x,hy.1,hy.2.1,e,low,bad⟩

theorem pair (pq : q.Prime) (pr : r.Prime) (bq : 11*2^51 < q) (br : 11*2^51 < r)
    (mq : q%16=1) (mr : r%16=1) (eq : 257*q*r ≡ 1 [MOD 2^51]) :
    obstruction q ∨ obstruction r := by
  by_contra! bad
  exact no_pair (clear_track pq bq mq bad.1) (clear_track pr br mr bad.2) eq

end Top257

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1.H1 := by
  intro q r pq pr bq br mq mr eq
  rcases Top257.pair pq pr bq br mq mr eq with h|h
  · obtain ⟨y,x,path,py,⟨_,ox,d⟩,size,npx⟩ := h
    exact ⟨q,by simp,y,x,path,py,ox,d,size,npx⟩
  · obtain ⟨y,x,path,py,⟨_,ox,d⟩,size,npx⟩ := h
    exact ⟨r,by simp,y,x,path,py,ox,d,size,npx⟩
