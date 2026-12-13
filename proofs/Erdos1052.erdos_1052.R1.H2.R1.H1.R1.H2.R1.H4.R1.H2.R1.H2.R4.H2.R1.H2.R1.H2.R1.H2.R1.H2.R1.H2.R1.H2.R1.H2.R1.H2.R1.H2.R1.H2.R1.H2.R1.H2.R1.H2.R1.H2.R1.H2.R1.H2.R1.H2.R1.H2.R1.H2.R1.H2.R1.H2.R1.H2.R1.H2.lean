import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/- Bound the reciprocal sum by the Euler product, cut off its dyadic tail,
and exclude the resulting integer weights by a finite residue test. -/

namespace PrefixCheck

def modulus : Nat := 638363247836765290734094490991182082385785

def jumps : Nat → Nat → Bool → List Nat
  | 0, _, _ => []
  | n+1, x, active =>
    let skip := jumps n (2*x+1) (!active)
    if active && Nat.gcd x modulus == 1 then
      let ts := 0 :: jumps n (2*x-1) true
      (ts.map (fun s => 2^n+s)) ++ skip
    else skip

def row (a j : Nat) : List Nat :=
  let x := 2^(a+720+j)-1
  0 :: if Nat.gcd (a+j) 720 == 1 && Nat.gcd x modulus == 1 then
    (0 :: jumps (25-j) (2*x-1) true).map (fun s => 2^(25-j)+s)
  else []

def rows (a : Nat) : List (List Nat) :=
  (List.range 13).map fun k => row a (2*k+1)

def top : List Nat → Nat
 | [] => 0
 | x :: xs => Nat.max x (top xs)

def ceiling : List (List Nat) → Nat
 | [] => 0
 | l :: ls => top l + ceiling ls

def testRows : List (List Nat) → Nat → Bool
 | [], s => decide (33554377 ≤ s ∧ s < 33554432)
 | l :: ls, s =>
   if s ≥ 33554432 ∨ s + ceiling (l::ls) < 33554377 then false
   else l.any (fun x => testRows ls (s+x))

def test (a : Nat) : Bool := testRows (rows a) 0

def block : Nat → Nat → Bool
 | 0, _ => true
 | n+1, b =>
    let a := b+4*n
    (a%16 == 14 || !test a) && block n b

theorem block_ok (n b k : Nat) (lt : k<n) (checked : block n b = true)
    (hs : (b+4*k)%16 ≠ 14) : test (b+4*k) = false := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [block, Bool.and_eq_true] at checked
    by_cases eq : k=n
    · subst k
      simpa [hs] using checked.1
    · exact ih (by omega) checked.2

set_option maxHeartbeats 4000000 in
private theorem done0 : block 12 2 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem done1 : block 12 50 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem done2 : block 12 98 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem done3 : block 12 146 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem done4 : block 12 194 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem done5 : block 12 242 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem done6 : block 12 290 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem done7 : block 12 338 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem done8 : block 12 386 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem done9 : block 12 434 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem done10 : block 12 482 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem done11 : block 12 530 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem done12 : block 12 578 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem done13 : block 12 626 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem done14 : block 12 674 = true := by decide +kernel

theorem finite (a : Nat) (lt : a<720) (four : a%4=2) (sixteen : a%16≠14) : test a = false := by
  have h : ∀ b, b%4=2 → b ≤ a → a < b+48 → block 12 b = true → test a = false := by
    intro b rb le hi check
    have he : a = b+4*((a-b)/4) := by omega
    have hs : (b+4*((a-b)/4))%16 ≠ 14 := he ▸ sixteen
    exact he.symm ▸ block_ok 12 b ((a-b)/4) (by omega) check hs
  by_cases h0 : a<50
  · exact h 2 (by decide) (by omega) (by omega) done0
  by_cases h1 : a<98
  · exact h 50 (by decide) (by omega) (by omega) done1
  by_cases h2 : a<146
  · exact h 98 (by decide) (by omega) (by omega) done2
  by_cases h3 : a<194
  · exact h 146 (by decide) (by omega) (by omega) done3
  by_cases h4 : a<242
  · exact h 194 (by decide) (by omega) (by omega) done4
  by_cases h5 : a<290
  · exact h 242 (by decide) (by omega) (by omega) done5
  by_cases h6 : a<338
  · exact h 290 (by decide) (by omega) (by omega) done6
  by_cases h7 : a<386
  · exact h 338 (by decide) (by omega) (by omega) done7
  by_cases h8 : a<434
  · exact h 386 (by decide) (by omega) (by omega) done8
  by_cases h9 : a<482
  · exact h 434 (by decide) (by omega) (by omega) done9
  by_cases h10 : a<530
  · exact h 482 (by decide) (by omega) (by omega) done10
  by_cases h11 : a<578
  · exact h 530 (by decide) (by omega) (by omega) done11
  by_cases h12 : a<626
  · exact h 578 (by decide) (by omega) (by omega) done12
  by_cases h13 : a<674
  · exact h 626 (by decide) (by omega) (by omega) done13
  exact h 674 (by decide) (by omega) (by omega) done14

end PrefixCheck

namespace PrefixCheck
open Finset

theorem le_top {x : Nat} {l : List Nat} (h : x ∈ l) : x ≤ top l := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [top]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem below (f : Nat → List Nat) (w : Nat → Nat) (l : List Nat)
    (mem : ∀ i ∈ l, w i ∈ f i) : (l.map w).sum ≤ ceiling (l.map f) := by
  induction l with
  | nil => simp [ceiling]
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons, ceiling]
    exact Nat.add_le_add (le_top (mem y (by simp)))
      (ih fun i h => mem i (by simp [h]))

theorem reach (f : Nat → List Nat) (w : Nat → Nat) (l : List Nat)
    (mem : ∀ i ∈ l, w i ∈ f i) (s : Nat)
    (lo : 33554377 ≤ s + (l.map w).sum) (hi : s + (l.map w).sum < 33554432) :
    testRows (l.map f) s = true := by
  induction l generalizing s with
  | nil => simpa [testRows] using And.intro lo hi
  | cons y l ih =>
    have cap := below f w (y::l) mem
    simp only [List.map_cons] at cap lo hi
    have nc : ¬(s ≥ 33554432 ∨ s + ceiling (f y :: l.map f) < 33554377) := by omega
    rw [List.map_cons, testRows, if_neg nc, List.any_eq_true]
    refine ⟨w y, mem y (by simp), ih (fun i h => mem i (by simp [h])) _ ?_ ?_⟩
    · simpa [Nat.add_assoc] using lo
    · simpa [Nat.add_assoc] using hi

private theorem sum_eq (w : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map w).sum = ∑ i ∈ range n, w i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

theorem no_sum (a : ℕ) (lt : a<720) (four : a%4=2) (sixteen : a%16≠14)
    (w : ℕ → ℕ) (mem : ∀ i<13, w i ∈ row a (2*i+1))
    (lo : 2^25-55 ≤ ∑ i ∈ range 13, w i)
    (hi : (∑ i ∈ range 13, w i) < 2^25) : False := by
  have yes : test a = true := by
    apply reach (fun i => row a (2*i+1)) w (List.range 13)
    · exact fun i h => mem i (List.mem_range.mp h)
    · rw [Nat.zero_add, sum_eq]
      exact lo
    · rw [Nat.zero_add, sum_eq]
      exact hi
  rw [finite a lt four sixteen] at yes
  contradiction

end PrefixCheck

namespace PrefixCheck
theorem jumpsAuxEq (n : ℕ) (active : Bool) {x y : ℕ} (h : x ≡ y [MOD modulus])
    (px : 0<x) (py : 0<y) : jumps n x active = jumps n y active := by
  induction n generalizing x y active with
  | zero => rfl
  | succ n ih =>
    have ht := h.mul_left 2
    have next : 2*x-1 ≡ 2*y-1 [MOD modulus] := by
      apply Nat.ModEq.add_right_cancel' 1
      rwa [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]
    rw [jumps,jumps]
    simp only [h.gcd_eq,ih (!active) (ht.add_right 1) (by omega) (by omega),
               ih true next (by omega) (by omega)]
end PrefixCheck

namespace PrefixCheck

set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
theorem largePrime {q:ℕ} (pr:q.Prime) (big: 2^30<q) : q.Coprime modulus := by
  have cover : modulus ∣ Nat.factorial 997 := by decide +kernel
  rw [pr.coprime_iff_not_dvd]
  intro h
  have l := pr.dvd_factorial.mp (h.trans cover)
  omega

theorem first {a j t:ℕ} (lo:30≤a) (hj:0<j) (pj:(a+j).Prime) (p:(2^(a+j)-1).Prime)
    (mem : t∈0 :: jumps (25-j) (2*(2^(a+j)-1)-1) true) :
    2^(25-j)+t ∈ row (a%720) j := by
  have c1 : Nat.gcd (a+j) 720 = 1 := by
    change Nat.Coprime _ _
    rw [pj.coprime_iff_not_dvd]
    intro d
    have u := pj.dvd_factorial.mp (show a+j∣Nat.factorial 6 by exact d)
    omega
  have mc : a%720+j ≡ a+j [MOD 720] := (Nat.mod_modEq _ _).add_right j
  have cm := mc.gcd_eq.trans c1
  have big : 2^30<2^(a+j)-1 := by
    have h : 2^31≤(2:ℕ)^(a+j) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have period : (2:ℕ)^720 ≡ 1 [MOD modulus] := by decide +kernel
  have poweq : (2:ℕ)^(a%720+720+j) ≡ 2^(a+j) [MOD modulus] := by
    have aux (k:ℕ) : (2:ℕ)^(a%720+720*k+j) ≡ 2^(a%720+j) [MOD modulus] := by
      rw [add_right_comm,pow_add,pow_mul]
      simpa only [one_pow,mul_one] using (period.pow k).mul_left (2^(a%720+j))
    have u := aux 1
    rw [mul_one] at u
    have v := aux (a/720)
    rw [Nat.mod_add_div] at v
    exact u.trans v.symm
  have pos : 2≤(2:ℕ)^(a%720+720+j) := Nat.le_self_pow (by omega) _
  have diff : 2^(a%720+720+j)-1 ≡ 2^(a+j)-1 [MOD modulus] := by
    apply Nat.ModEq.add_right_cancel' 1
    rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
  have cd := diff.gcd_eq.trans (largePrime p big)
  have tmp : 2*(2^(a%720+720+j)-1)-1 ≡ 2*(2^(a+j)-1)-1 [MOD modulus] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]
    exact diff.mul_left 2
  simp only [row,cm,cd,beq_self_eq_true,Bool.and_self,ite_true]
  apply List.mem_cons_of_mem
  rw [jumpsAuxEq _ true tmp (by omega) (by omega)]
  exact List.mem_map.mpr ⟨t,mem,rfl⟩

end PrefixCheck

namespace PrefixCheck

private theorem skip {t x n : ℕ} {b : Bool}
    (h : t ∈ jumps n (2*x+1) (!b)) : t ∈ jumps (n+1) x b := by
  rw [jumps]
  split
  · exact List.mem_append_right _ h
  · exact h

theorem jump {n x k t : ℕ} (pos : 0<x) (odd : Odd k) (cap : k≤n)
    (test : (2^k*x-1).Coprime modulus) (mem : t ∈ 0 :: jumps (n-k) (2*(2^k*x-1)-1) true) :
    2^(n-k)+t ∈ jumps n (2*x-1) true := by
  obtain ⟨k,rfl⟩ := odd
  induction k generalizing n x with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      change Nat.gcd (2*x-1) modulus = 1 at test
      change t ∈ 0 :: jumps n (2*(2*x-1)-1) true at mem
      change 2^n+t ∈ jumps (n+1) (2*x-1) true
      rw [jumps]
      simp only [test, beq_self_eq_true, Bool.and_self, if_true]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨t,mem,rfl⟩)
  | succ k ih =>
    have step : 2^(2*(k+1)+1)*x = 2^(2*k+1)*(4*x) := by
      rw [show 2*(k+1)+1=2*k+1+2 by omega, pow_add, Nat.mul_assoc, show (2:ℕ)^2=4 by decide]
    rw [step] at test mem
    rw [show n-(2*(k+1)+1)=n-2-(2*k+1) by omega] at mem ⊢
    have h := ih (n:=n-2) (x:=4*x) (by omega) (by omega) test mem
    rw [show 2*(4*x)-1=2*(2*(2*x-1)+1)+1 by omega] at h
    have h' := skip (b:=false) h
    have h'' := skip (b:=true) h'
    rwa [show n-2+1+1=n by omega] at h''

theorem jumps_congr {n x y : ℕ} (pos : 0<x) (pos' : 0<y)
    (eq : x ≡ y [MOD modulus]) (b : Bool) : jumps n x b = jumps n y b := by
  induction n generalizing x y b with
  | zero => rfl
  | succ n ih =>
    have add := (eq.mul_left 2).add_right 1
    have sub : 2*x-1 ≡ 2*y-1 [MOD modulus] := by
      apply Nat.ModEq.add_right_cancel (show 1 ≡ 1 [MOD modulus] from Nat.ModEq.refl _)
      rw [Nat.sub_add_cancel (by omega : 1≤2*x), Nat.sub_add_cancel (by omega : 1≤2*y)]
      exact eq.mul_left 2
    have g : Nat.gcd x modulus = Nat.gcd y modulus := by
      rw [Nat.gcd_comm x, Nat.gcd_comm y, Nat.gcd_rec modulus x, Nat.gcd_rec modulus y]
      rw [show x%modulus=y%modulus from eq]
    rw [jumps, jumps, g, ih (by omega) (by omega) add (!b), ih (by omega) (by omega) sub true]

end PrefixCheck

namespace DyadicTail
open Finset

theorem unary {a : ℕ} {P : Finset ℕ} (ha : 30≤a)
    (ord : ∀ p∈P, p.Prime ∧ 2^a<p ∧ p%3=1 ∧ p+1≤2^(a+25))
    (support : ∀ p∈P, ∀ q:ℕ, q.Prime → q≠2 → q∣p+1 → q∈P)
    (_uniq : ∀ q∈P, ¬q^2∣∏ p∈P, (p+1))
    {p q : ℕ} (hp : p∈P) (hq : q∈P) (d : q∣p+1) :
    (∀ r∈P, r∣p+1 → r=q) ∧ ∃ k:ℕ, Odd k ∧ p+1=2^k*q := by
  obtain ⟨_,_,p3,upper⟩ := ord p hp
  obtain ⟨qp,qb,q3,_⟩ := ord q hq
  obtain ⟨u,du⟩ := d
  have un : u ≠ 0 := by intro e; rw [e,Nat.mul_zero] at du; omega
  have small : u < 2^25 := by
    by_contra bad
    have hh : 2^a*2^25 < q*u :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right qb (Nat.pow_pos (by decide)))
        (Nat.mul_le_mul_left q (Nat.le_of_not_lt bad))
    rw [←pow_add,←du] at hh
    exact hh.not_ge upper
  have low : 2^25 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have power : u = 2^u.primeFactorsList.length := by
    refine Nat.eq_prime_pow_of_unique_prime_dvd un ?_
    intro r rp rd
    by_contra ne
    have rm := support p hp r rp ne (by rw [du]; exact dvd_mul_of_dvd_right rd q)
    have rb := (ord r rm).2.1
    have ru := Nat.le_of_dvd (Nat.pos_of_ne_zero un) rd
    omega
  constructor
  · intro r hr rd
    obtain ⟨rp,rb,_⟩ := ord r hr
    rw [du] at rd
    rcases rp.dvd_mul.mp rd with dv | dv
    · exact (Nat.prime_dvd_prime_iff_eq rp qp).mp dv
    · have ru := Nat.le_of_dvd (Nat.pos_of_ne_zero un) dv
      omega
  · let k := u.primeFactorsList.length
    have eq : p+1=2^k*q := by rw [du,Nat.mul_comm q,power]
    refine ⟨k,?_,eq⟩
    rw [Nat.odd_iff]
    by_contra bad
    have ke : k=2*(k/2) := by omega
    have v : 2^k ≡ 1 [MOD 3] := by
      rw [ke,pow_mul]
      simpa only [one_pow] using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow (k/2)
    have w := v.mul_right q
    rw [←eq,one_mul] at w
    have h : (p+1)%3=q%3 := w
    omega

end DyadicTail

/- Linear reciprocal bounds for the exact new-prime balance. -/
namespace DyadicTail
open Finset

theorem squeezeProd (S : Finset ℕ) (h : ∀ p∈S, 0 < p) :
    let P := ∏ p∈S, (p:ℝ)
    let Q := ∏ p∈S, ((p:ℝ)+1)
    (∑ p∈S, (1:ℝ)/p) * P ≤ Q-P ∧ Q-P ≤ (∑ p∈S, (1:ℝ)/(p+1)) * Q := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S nx ih =>
    have sub : ∀ p∈S, 0<p := fun p hp => h p (mem_insert_of_mem hp)
    have xp : 0 < (x:ℝ) := by exact_mod_cast h x (mem_insert_self _ _)
    let P := ∏ p∈S, (p:ℝ)
    let Q := ∏ p∈S, ((p:ℝ)+1)
    have le : P ≤ Q := prod_le_prod (fun _ _ => by positivity) (fun p _ => le_add_of_nonneg_right zero_le_one)
    obtain ⟨lo,hi⟩ := ih sub
    simp only [prod_insert nx, sum_insert nx]
    constructor
    · rw [add_mul,one_div,inv_mul_cancel_left₀ xp.ne']
      nlinarith only [le,mul_le_mul_of_nonneg_left lo xp.le]
    · rw [add_mul (1 / ((x:ℝ)+1)),one_div,inv_mul_cancel_left₀ (show (x:ℝ)+1 ≠ 0 by positivity)]
      have nonneg : 0 ≤ (∑ p∈S, (1:ℝ)/(p+1)) * Q := le_trans (sub_nonneg.mpr le) hi
      nlinarith only [nonneg,mul_le_mul_of_nonneg_left hi xp.le]

theorem bounds {A C P Q D E : ℝ} (ap : 0<A) (cp : 0<C) (pp : 0<P) (qp : 0<Q)
    (big : A^3≤C) (bal : (C+1)*A*Q=(A+1)*C*P)
    (lo : D*P≤Q-P) (hi : Q-P≤E*Q) :
    (1-1/A)/A ≤ E ∧ D < 1/A := by
  constructor
  · have step : (A-1)*Q ≤ A^2*(Q-P) := by
      apply le_of_mul_le_mul_left _ (show 0<(A+1)*C by positivity)
      nlinarith only [mul_le_mul_of_nonneg_right big qp.le,
        congrArg (fun t => A^2*t) bal]
    have ok := step.trans (mul_le_mul_of_nonneg_left hi (sq_nonneg _))
    have z : A-1 ≤ E*A^2 := by
      apply le_of_mul_le_mul_right _ qp
      nlinarith only [ok]
    field_simp
    nlinarith only [z]
  · have under : A*(Q-P)<P := by
      apply lt_of_mul_lt_mul_left _ cp.le
      nlinarith only [bal,mul_pos ap qp]
    apply (lt_div_iff₀ ap).mpr
    apply lt_of_mul_lt_mul_right _ pp.le
    nlinarith only [under,mul_le_mul_of_nonneg_left lo ap.le]

theorem scalarStrong {a c : ℕ} {S : Finset ℕ} (_ha : 10≤a) (hc : 3*a≤c)
    (large : ∀ p∈S, 2^a<p)
    (bal : (2^c+1)*2^a*(∏ p∈S,(p+1))=(2^a+1)*2^c*(∏ p∈S,p)) :
    (1-1/(2:ℝ)^a)/2^a ≤ ∑ p∈S, (1:ℝ)/(p+1) ∧
    (∑ p∈S, (1:ℝ)/p)<1/2^a := by
  have h (p) (hp : p∈S) : 0<p := lt_trans (pow_pos (by decide) a) (large p hp)
  have pc : (0:ℝ)<2^c := by positivity
  have pp : 0<∏ p∈S, (p:ℝ) := prod_pos (fun p hp => by exact_mod_cast h p hp)
  have qp : 0<∏ p∈S, ((p:ℝ)+1) := prod_pos (fun _ _ => by positivity)
  have big : ((2:ℝ)^a)^3≤2^c := by
    rw [←pow_mul, Nat.mul_comm a 3]
    exact pow_le_pow_right₀ (by norm_num) hc
  obtain ⟨lo,hi⟩ := squeezeProd S h
  have hbal := congrArg (fun z : ℕ => (z:ℝ)) bal
  push_cast at hbal
  exact bounds (by positivity) pc pp qp big hbal lo hi

theorem scalar {a c : ℕ} {S : Finset ℕ} (ha : 10≤a) (hc : 3*a≤c)
    (large : ∀ p∈S, 2^a<p)
    (bal : (2^c+1)*2^a*(∏ p∈S,(p+1))=(2^a+1)*2^c*(∏ p∈S,p)) :
    (1-1/(2:ℝ)^a)/2^a ≤ ∑ p∈S, (1:ℝ)/p ∧
    (∑ p∈S, (1:ℝ)/p)<1/2^a := by
  obtain ⟨lo,hi⟩ := scalarStrong ha hc large bal
  refine ⟨lo.trans (sum_le_sum ?_),hi⟩
  intro p hp
  have pos : (0:ℝ)<p := by exact_mod_cast lt_trans (pow_pos (by decide) a) (large p hp)
  exact one_div_le_one_div_of_le pos (by linarith)

end DyadicTail

/- Tail of an odd shift forest, beyond an arbitrary fixed dyadic threshold. -/
namespace DyadicTail
open Finset
open scoped Classical

noncomputable def rate (p : ℕ) : ℝ := 1 / ((p:ℝ) - 1)

theorem once {S : Finset ℕ} (uniq : ∀ q∈S,¬q^2∣∏ p∈S,(p+1))
    {q p r : ℕ} (hq : q∈S) (hp : p∈S) (hr : r∈S) (hqp : q∣p+1) (hqr : q∣r+1) :
    p=r := by
  by_contra ne
  apply uniq q hq
  have sub : ({p,r}:Finset ℕ) ⊆ S := by simpa [insert_subset_iff] using And.intro hp hr
  apply dvd_trans _ (prod_dvd_prod_of_subset _ _ (fun z=>z+1) sub)
  rw [prod_pair ne,pow_two]
  exact mul_dvd_mul hqp hqr

theorem doubleChild {p q:ℕ} (pp:p.Prime) (pq:q.Prime) (np:p≠2) (nq:q≠2)
    (d:q∣p+1) : 2*q ≤ p+1 := by
  have o:=pp.odd_of_ne_two np
  have cop:Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two pq).mpr nq.symm
  apply Nat.le_of_dvd (by omega)
  exact cop.mul_dvd_of_dvd_of_dvd (by obtain ⟨w,hw⟩:=o;omega) d

theorem children {S A B : Finset ℕ} (uniq : ∀ q∈S,¬q^2∣∏ p∈S,(p+1))
    (asub : A⊆S) (bsub : B⊆S) (cover : ∀ p∈A,∃q∈B,q∣p+1) :
    ∃ f:ℕ→ℕ, (∀ p∈A,f p∈B ∧ f p∣p+1) ∧ Set.InjOn f (A:Set ℕ) := by
  choose! f hf df using cover
  refine ⟨f,fun p h=>⟨hf p h,df p h⟩,?_⟩
  intro p hp q hq eq
  apply once uniq (bsub (hf p hp)) (asub hp) (asub hq) (df p hp)
  rw [eq]
  exact df q hq

theorem geometric (s : Finset ℕ) (k : ℕ) (later : ∀ v∈s,k<v) :
    (∑ v∈s,(1:ℝ)/2^v)≤1/2^k := by
  induction s using Finset.induction_on_min generalizing k with
  | empty => simp
  | insert v s min ih =>
    have hv : v∉s := fun h => lt_irrefl _ (min v h)
    have l := later v (mem_insert_self v s)
    rw [sum_insert hv]
    calc
      _ ≤ (1:ℝ)/2^v+1/2^v := add_le_add_right (ih v min) _
      _ ≤ 1/2^(k+1)+(1:ℝ)/2^(k+1) := by
        have : (1:ℝ)/2^v ≤ 1/2^(k+1) :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) l)
        exact add_le_add this this
      _ = _ := by rw [pow_succ]; ring

theorem leaves (A : Finset ℕ) (a : ℕ)
    (leaf : ∀ p∈A,∃ v:ℕ, v.Prime ∧ a<v ∧ p+1=2^v) :
    ∃ f:ℕ→ℕ,(∀ p∈A, (f p).Prime ∧ a<f p ∧ p+1=2^(f p)) ∧ Set.InjOn f (A:Set ℕ) := by
  choose! f pf hf df using leaf
  refine ⟨f,fun p h=>⟨pf p h,hf p h,df p h⟩,?_⟩
  intro p hp q hq eq
  have d:=df p hp
  rw [eq,←df q hq] at d
  omega

theorem leafCount (A : Finset ℕ) (a J : ℕ)
    (leaf : ∀ p∈A,∃ v:ℕ, v.Prime ∧ a<v ∧ p+1=2^v)
    (small : ∀ p∈A,p+1≤2^(a+J)) : A.card ≤ J := by
  obtain ⟨f,ok,inj⟩:=leaves A a leaf
  have maps : Set.MapsTo f (A:Set ℕ) (Ioc a (a+J):Finset ℕ) := by
    intro p h
    have ep:=(ok p h).2.2
    refine mem_Ioc.mpr ⟨(ok p h).2.1,?_⟩
    by_contra! bad
    exact (Nat.pow_lt_pow_right (by decide : 1<2) bad).not_ge (ep ▸ small p h)
  simpa using card_le_card_of_injOn f maps inj

theorem lateLeaves (A : Finset ℕ) (a J : ℕ)
    (leaf : ∀ p∈A,∃ v:ℕ, v.Prime ∧ a<v ∧ p+1=2^v)
    (large : ∀ p∈A,2^(a+J)<p+1) :
    ∑ p∈A,rate p ≤ 2/2^(a+J) := by
  obtain ⟨f,ok,inj⟩:=leaves A a leaf
  have later : ∀ v∈A.image f,a+J<v := by
    intro v hv
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hv
    have d:=large p hp
    rw [(ok p hp).2.2] at d
    by_contra! bad
    exact d.not_ge (Nat.pow_le_pow_right (by decide:0<2) bad)
  have bound := geometric _ _ later
  rw [sum_image inj] at bound
  calc
    _ ≤ ∑ p∈A, 2*((1:ℝ)/2^(f p)) := by
      apply sum_le_sum
      intro p hp
      have e:=(ok p hp).2.2
      have big : 4≤2^(f p) := Nat.pow_le_pow_right (by decide:0<2) (ok p hp).1.two_le
      have ep : (p:ℝ)+1=2^(f p) := by exact_mod_cast e
      have lo : (3:ℝ)≤p := by exact_mod_cast (by omega : 3≤p)
      unfold rate
      rw [←ep]
      have pt : 0 < (p:ℝ)-1 := by linarith
      field_simp
      linarith
    _ ≤ _ := by rw [←mul_sum,show (2:ℝ)/2^(a+J)=2*(1/2^(a+J)) by ring];exact mul_le_mul_of_nonneg_left bound (by norm_num)
end DyadicTail

/- The last large vertices are charged to minimal large vertices. -/
namespace DyadicTail
open Finset
open scoped Classical

noncomputable def bottom (A:Finset ℕ) : Finset ℕ := A.filter fun x=> ∀ y∈A,¬y∣x+1

theorem bottomSub (A : Finset ℕ) : bottom A ⊆ A := filter_subset _ _

theorem internals (A:Finset ℕ) : ∀ p∈A \ bottom A,∃q∈A,q∣p+1 := by
  intro p h
  obtain ⟨hp,miss⟩ := mem_sdiff.mp h
  by_contra! hn
  exact miss (mem_filter.mpr ⟨hp,hn⟩)

theorem bottomRate {S T:Finset ℕ} (ts:T⊆S)
    (odd : ∀ p∈S,p.Prime∧p≠2)
    (uniq : ∀ q∈S,¬q^2∣∏ p∈S,(p+1)) :
    ∑ p∈T,rate p ≤ 2*∑ p∈bottom T,rate p := by
  have sub : T \ bottom T ⊆ S := (sdiff_subset).trans ts
  obtain ⟨f,good,inj⟩ := children uniq sub ts (internals T)
  have cmp : 2*∑ p∈T \ bottom T, rate p ≤ ∑ p∈T,rate p := by
    rw [mul_sum]
    calc
      _ ≤ ∑ p∈(T \ bottom T).image f, rate p := by
        rw [sum_image inj]
        apply sum_le_sum
        intro p hp
        obtain ⟨pr,ne⟩:=odd p (sub hp)
        obtain ⟨h,d⟩:=good p hp
        obtain ⟨qr,nq⟩:=odd (f p) (ts h)
        have db:=doubleChild pr qr ne nq d
        have e : 2*((f p:ℝ)-1)≤(p:ℝ)-1 := by
          have dd : (2:ℝ)*(f p:ℝ)≤p+1 := by exact_mod_cast db
          linarith
        have pi : (1:ℝ)<p := by exact_mod_cast pr.one_lt
        have qi : (1:ℝ)<f p := by exact_mod_cast qr.one_lt
        unfold rate
        have p1 : 0 < (p:ℝ)-1 := by linarith
        have q1 : 0 < (f p:ℝ)-1 := by linarith
        field_simp
        linarith
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p h
          obtain ⟨q,hq,rfl⟩:=mem_image.mp h
          exact (good q hq).1
        · intro p hp _
          have hi : (1:ℝ)<p := by exact_mod_cast (odd p (ts hp)).1.one_lt
          exact div_nonneg zero_le_one (sub_nonneg.mpr hi.le)
  linarith only [cmp, sum_sdiff (bottomSub T) (f:=rate)]

theorem crossCount {S T P C : Finset ℕ} (ts:T⊆S) (ps:P⊆S)
    (disj:Disjoint P T) (cs:C⊆T) (need:∀p∈C,∃q∈P,q∣p+1)
    (uniq : ∀ q∈S,¬q^2∣∏ p∈S,(p+1)) :
    C.card ≤ (bottom P).card := by
  have sub : (P \ bottom P) ∪ C ⊆ S :=
    union_subset (sdiff_subset.trans ps) (cs.trans ts)
  have all : ∀p∈(P \ bottom P) ∪ C,∃q∈P,q∣p+1 := by
    intro p hp
    exact (mem_union.mp hp).elim (internals P p) (need p)
  obtain ⟨f,good,inj⟩ := children uniq sub ps all
  have le := card_le_card_of_injOn f (t:=P) (fun p h=>(good p h).1) inj
  rw [card_union_of_disjoint (disj.mono sdiff_subset cs)] at le
  have := card_sdiff_add_card_eq_card (bottomSub P)
  omega
end DyadicTail

/- Total bound beyond any cutoff. -/
namespace DyadicTail
open Finset
open scoped Classical

def earlyPart (a J : ℕ) (S : Finset ℕ) := S.filter (fun p=>p+1≤2^(a+J))

theorem smallChild {S : Finset ℕ} {a J:ℕ} (odd:∀p∈S,p.Prime∧p≠2)
    {p q:ℕ} (hp:p∈earlyPart a J S) (hq:q∈S) (d:q∣p+1) : q∈earlyPart a J S := by
  obtain ⟨h,c⟩ := mem_filter.mp hp
  obtain ⟨pp,np⟩:=odd p h
  obtain ⟨pq,nq⟩:=odd q hq
  have :=doubleChild pp pq np nq d
  exact mem_filter.mpr ⟨hq, by have :=pq.two_le; omega⟩

theorem late {S : Finset ℕ} {a J:ℕ} (ha:0<a) (odd:∀p∈S,p.Prime∧p≠2)
    (leaf:∀p∈S,(∀q∈S,¬q∣p+1)→∃v:ℕ,v.Prime∧a<v∧p+1=2^v)
    (uniq : ∀ q∈S,¬q^2∣∏ p∈S,(p+1)) :
    ∑ p∈S \ earlyPart a J S,(1:ℝ)/(p:ℝ) ≤ (2*J+4)/2^(a+J) := by
  let P:=earlyPart a J S
  let T:=S \ P
  let C:=(bottom T).filter (fun p=>∃q∈P,q∣p+1)
  have ps : P⊆S := filter_subset _ _
  have ts : T⊆S := sdiff_subset
  have large (p) (hp:p∈T) : 2^(a+J)<p+1 := by
    by_contra! h
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨ts hp,h⟩)
  have csub : C⊆bottom T:=filter_subset _ _
  have early (p) (hp:p∈bottom P) : ∃v:ℕ,v.Prime∧a<v∧p+1=2^v := by
    obtain ⟨ph,none⟩:=mem_filter.mp hp
    exact leaf p (ps ph) fun q hq d=> none q (smallChild odd ph hq d) d
  have cnt : C.card≤J := by
    apply le_trans (crossCount (C:=C) (P:=P) ts ps disjoint_sdiff_self_right
      (csub.trans (bottomSub T)) (fun p hp=>(mem_filter.mp hp).2) uniq)
    exact leafCount _ _ _ early fun p h=>(mem_filter.mp (bottomSub P h)).2
  have cost : ∑ p∈C,rate p ≤ (J:ℝ)/2^(a+J) := by
    have lim (p) (hp:p∈C) : rate p≤ 1/(2:ℝ)^(a+J) := by
      have ht:=bottomSub T (csub hp)
      have lo:=large p ht
      obtain ⟨pr,neq⟩:=odd p (ts ht)
      have ev : 2∣2^(a+J) := dvd_pow_self _ (by omega)
      have eo:=pr.odd_of_ne_two neq
      have gap : 2^(a+J)+1≤p := by obtain ⟨w,hw⟩:=eo;omega
      unfold rate
      apply one_div_le_one_div_of_le (by positivity)
      exact le_sub_iff_add_le.mpr (by exact_mod_cast gap)
    calc
      _ ≤ ∑ _p∈C,1/(2:ℝ)^(a+J) := sum_le_sum lim
      _ = (C.card:ℝ)/2^(a+J) := by rw [sum_const,nsmul_eq_mul];ring
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast cnt) (by positivity)
  have rest : ∑ p∈bottom T \ C,rate p ≤ 2/2^(a+J) := by
    apply lateLeaves
    · intro p h
      obtain ⟨bt,miss⟩:=mem_sdiff.mp h
      apply leaf p (ts (bottomSub T bt))
      intro q hq d
      by_cases h:q∈P
      · exact miss (mem_filter.mpr ⟨bt,q,h,d⟩)
      exact (mem_filter.mp bt).2 q (mem_sdiff.mpr ⟨hq,h⟩) d
    · exact fun p hp=>large p (bottomSub T (mem_sdiff.mp hp).1)
  calc
    _ ≤ ∑ p∈T,rate p := by
      apply sum_le_sum
      intro p hp
      have lo : (1:ℝ)<p := by exact_mod_cast (odd p (ts hp)).1.one_lt
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    _ ≤ 2*∑ p∈bottom T,rate p := bottomRate ts odd uniq
    _ ≤ 2*(2/2^(a+J)+(J:ℝ)/2^(a+J)) := by
      rw [←sum_sdiff csub]
      exact mul_le_mul_of_nonneg_left (add_le_add rest cost) (by norm_num)
    _ = _ := by ring
end DyadicTail

namespace DyadicTail
open Finset

private def candidates (a : ℕ) : List ℕ :=
  if a = 10 then [8191,16381,262111,131071] else
  if a = 18 then [524287,1048573,16777183] else
  if a = 26 then [2147483647] else []

private def checkOne (a q k : ℕ) : Bool :=
  let x := 2^k*q-1
  if 2^a<x ∧ x%3=1 ∧ x+1≤2^(a+8) ∧ Nat.gcd x 544104870155=1 ∧ (x≤9241 ∨ ¬9241∣x)
  then (candidates a).contains x else true

private def checkAll (a : ℕ) : Bool :=
  (1::candidates a).all fun q => (List.range 35).all fun k => checkOne a q k

set_option maxHeartbeats 1200000 in
private theorem exhausted {a : ℕ} (cases : a=10 ∨ a=18 ∨ a=22 ∨ a=26) :
    checkAll a = true := by
  rcases cases with rfl|rfl|rfl|rfl <;> decide +kernel

private theorem oneSmall {a : ℕ} {P : Finset ℕ} (ha : 10 ≤ a) (hs : a<30)
    (cases : a=10 ∨ a=18 ∨ a=22 ∨ a=26)
    (ord : ∀ p∈P, p.Prime ∧ 2^a<p ∧ p%3=1 ∧ p+1≤2^(a+8))
    (support : ∀ p∈P,∀ q:ℕ, q.Prime → q≠2 → q∣p+1 → q∈P)
    {p : ℕ} (hp : p ∈ P) (prev : ∀ q∈P, q<p → q ∈ candidates a) :
    p ∈ candidates a := by
  obtain ⟨pr,lp,pm,up⟩ := ord p hp
  have low : 1024 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0<2) ha
  have form : ∃ q u : ℕ, q∈1::candidates a ∧ p+1=q*u ∧
      ∀ r : ℕ, r.Prime → r∣u → r=2 := by
    by_cases ex : ∃ q∈P, q∣p+1
    · obtain ⟨q,hq,div⟩ := ex
      obtain ⟨u,du⟩ := div
      obtain ⟨qp,qb,_,_⟩ := ord q hq
      have un : u ≠ 0 := by intro e; rw [e,Nat.mul_zero] at du; omega
      have un1 : u ≠ 1 := by
        intro h
        rw [h,mul_one] at du
        have := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
        have := Nat.odd_iff.mp (qp.odd_of_ne_two (by omega))
        omega
      have qlt : q<p := by
        have := Nat.mul_le_mul_left q (show 2≤u by omega)
        omega
      have small : u < 2^8 := by
        by_contra bad
        have hh : 2^a*2^8 < q*u :=
          Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right qb (Nat.pow_pos (by decide)))
            (Nat.mul_le_mul_left q (Nat.le_of_not_lt bad))
        rw [←pow_add,←du] at hh
        exact hh.not_ge up
      refine ⟨q,u,List.mem_cons_of_mem _ (prev q hq qlt),du,?_⟩
      intro r rp rd
      by_contra ne
      have rm := support p hp r rp ne (by rw [du]; exact dvd_mul_of_dvd_right rd q)
      have rb := (ord r rm).2.1
      have ru := Nat.le_of_dvd (Nat.pos_of_ne_zero un) rd
      omega
    · refine ⟨1,p+1,by simp,by simp,?_⟩
      intro r rp rd
      by_contra ne
      exact ex ⟨r,support p hp r rp ne rd,rd⟩
  obtain ⟨q,u,qmem,pu,only⟩ := form
  have un : u ≠ 0 := by intro e; rw [e,mul_zero] at pu; omega
  let k := u.primeFactorsList.length
  have power : u = 2^k := Nat.eq_prime_pow_of_unique_prime_dvd un (fun {r} h d => only r h d)
  have eq : p+1=2^k*q := by rw [pu,Nat.mul_comm q,power]
  have kp : k < 35 := by
    have le : 2^k ≤ p+1 := Nat.le_of_dvd (by omega) (by rw [eq]; exact dvd_mul_right _ _)
    have bound : a+8 ≤ 34 := by omega
    by_contra h
    have g := Nat.pow_lt_pow_right (show 1<2 by decide) (show a+8<k by omega)
    omega
  have g : Nat.gcd p 544104870155=1 := by
    change p.Coprime _
    rw [pr.coprime_iff_not_dvd]
    intro d
    have v := pr.dvd_factorial.mp (d.trans (show 544104870155 ∣ Nat.factorial 233 by decide +kernel))
    omega
  have res : p≤9241 ∨ ¬9241∣p := by
    by_cases d : 9241∣p
    · have := (Nat.dvd_prime pr).mp d
      omega
    · exact Or.inr d
  have c := List.all_eq_true.mp (exhausted cases) q qmem
  have entry := List.all_eq_true.mp c k (List.mem_range.mpr kp)
  unfold checkOne at entry
  simpa [show 2^k*q-1=p by omega,lp,pm,up,g,res] using entry

theorem small {a : ℕ} {P : Finset ℕ} (ha : 10≤a) (m4 : a%4=2) (m16 : a%16≠14)
    (ord : ∀ p∈P,p.Prime ∧ 2^a<p ∧ p%3=1 ∧ p+1≤2^(a+8))
    (support : ∀ p∈P,∀ q:ℕ,q.Prime→q≠2→q∣p+1→q∈P)
    (lo : (1-1/(2:ℝ)^a)/2^a ≤ (∑p∈P,(1:ℝ)/p)+20/2^(a+8)) : 30≤a := by
  by_contra! hs
  have cases : a=10 ∨ a=18 ∨ a=22 ∨ a=26 := by omega
  have sub : P ⊆ (candidates a).toFinset := by
    intro p hp
    rw [List.mem_toFinset]
    induction p using Nat.strong_induction_on with
    | h p ih => exact oneSmall ha hs cases ord support hp (fun q hq hlt => ih q hlt hq)
  have le := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (1:ℝ)/p) sub
    (by intro p hp _; positivity)
  have up := lo.trans (add_le_add_left le _)
  rcases cases with rfl|rfl|rfl|rfl <;> norm_num [candidates,Finset.sum_insert] at up

end DyadicTail

/- A 25-position integer interval for the sum of the early weights. -/
namespace DyadicTail
open Finset

theorem arithmetic {A D z w : ℝ} (ap : 0<A) (dp : 0<D) (ad : 2*D ≤ A)
    (lo : (1-1/A)/A ≤ z + 54/(A*D)) (hi : z<1/A)
    (u : w≤A*D*z) (v : (A-1)*D*z≤w) :
    D-55 ≤ w ∧ w<D := by
  have small : D/A≤1/2 := by rw [div_le_div_iff₀ ap (by norm_num : (0:ℝ)<2)]; linarith
  have zh := (lt_div_iff₀ ap).mp hi
  have dz : D*z ≤ 1/2 := by
    apply le_trans _ small
    rw [le_div_iff₀ ap]
    nlinarith only [mul_lt_mul_of_pos_left zh dp]
  have m := mul_le_mul_of_nonneg_right lo (mul_pos ap dp).le
  rw [add_mul,div_mul_cancel₀ _ (mul_pos ap dp).ne',
      ←mul_assoc,div_mul_cancel₀ _ ap.ne',sub_mul,one_mul,one_div,inv_mul_eq_div] at m
  constructor
  · nlinarith only [small,dz,m,v]
  · nlinarith only [u,mul_lt_mul_of_pos_left zh dp]

theorem window {P : Finset ℕ} {a : ℕ} (ha:30≤a) (j:ℕ→ℕ)
    (slot:∀p∈P,j p≤25 ∧ (2^a-1)*2^(j p)≤p-1 ∧ p+1≤2^(a+j p))
    (large:∀p∈P,2^a<p)
    (lo:(1-1/(2:ℝ)^a)/2^a ≤ (∑p∈P,(1:ℝ)/p)+54/2^(a+25))
    (hi:(∑p∈P,(1:ℝ)/p)<1/2^a) :
    2^25-55 ≤ ∑p∈P,2^(25-j p) ∧ (∑p∈P,2^(25-j p)) < (2:ℕ)^25 := by
  have ap : 0 < (2:ℝ)^a := by positivity
  have dp : 0 < (2:ℝ)^25 := by positivity
  have ad : 2*(2:ℝ)^25 ≤ (2:ℝ)^a := by
    rw [←pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have term (p : ℕ) (h : p∈P) :
      (2:ℝ)^(25-j p)≤2^a*2^25*(1/(p:ℝ)) ∧
      ((2:ℝ)^a-1)*2^25*(1/(p:ℝ))≤2^(25-j p) := by
    obtain ⟨cap,L,R⟩:=slot p h
    have pos : (0:ℝ)<p := by exact_mod_cast (lt_trans (pow_pos (by decide) a) (large p h))
    have low : ((2:ℝ)^a-1)*2^(j p)≤p := by
      have c : (2^a-1)*2^(j p)≤p := L.trans (Nat.sub_le _ _)
      have one : 1≤(2:ℕ)^a := Nat.succ_le_of_lt (pow_pos (by decide) a)
      have d := Nat.cast_le (α:=ℝ) |>.mpr c
      push_cast [Nat.cast_sub one] at d
      exact d
    have high : (p:ℝ)≤2^a*2^(j p) := by
      rw [←pow_add]
      exact_mod_cast le_trans (Nat.le_succ p) R
    have sep : (2:ℝ)^25 = 2^(25-j p)*2^(j p) := by
      rw [←pow_add,Nat.sub_add_cancel cap]
    have fac : 0 < (2:ℝ)^(25-j p) := by positivity
    constructor
    · rw [←mul_div_assoc,mul_one,le_div_iff₀ pos,sep]
      nlinarith only [mul_le_mul_of_nonneg_left high fac.le]
    · rw [←mul_div_assoc,mul_one,div_le_iff₀ pos,sep]
      nlinarith only [mul_le_mul_of_nonneg_left low fac.le]
  rw [pow_add] at lo
  have z := arithmetic (w:=∑p∈P,(2:ℝ)^(25-j p)) ap dp ad lo hi
    (by rw [Finset.mul_sum]; exact sum_le_sum fun p hp => (term p hp).1)
    (by rw [Finset.mul_sum]; exact sum_le_sum fun p hp => (term p hp).2)
  constructor
  · have h : ((2:ℝ)^25)≤(∑p∈P,(2:ℝ)^(25-j p))+55 := sub_le_iff_le_add.mp z.1
    rw [Nat.sub_le_iff_le_add]
    exact_mod_cast h
  · exact_mod_cast z.2

theorem windowFromForest {S : Finset ℕ} {a c:ℕ} (ha:30≤a) (hc:3*a≤c)
    (large:∀p∈S,2^a<p) (odd:∀p∈S,p.Prime∧p≠2)
    (leaf:∀p∈S,(∀q∈S,¬q∣p+1)→∃v:ℕ,v.Prime∧a<v∧p+1=2^v)
    (uniq : ∀ q∈S,¬q^2∣∏ p∈S,(p+1))
    (bal : (2^c+1)*2^a*(∏ p∈S,(p+1))=(2^a+1)*2^c*(∏ p∈S,p))
    (j:ℕ→ℕ) (slot:∀p∈earlyPart a 25 S,
      j p≤25 ∧ (2^a-1)*2^(j p)≤p-1 ∧ p+1≤2^(a+j p)) :
    2^25-55 ≤ ∑p∈earlyPart a 25 S,2^(25-j p) ∧
    (∑p∈earlyPart a 25 S,2^(25-j p)) < (2:ℕ)^25 := by
  have sub : earlyPart a 25 S ⊆ S := filter_subset _ _
  have tail := late (J:=25) (a:=a) (by omega) odd leaf uniq
  obtain ⟨lo,hi⟩ := scalar (by omega) hc large bal
  apply window ha j slot (fun p hp => large p (sub hp))
  · rw [←sum_sdiff sub] at lo
    rw [add_comm] at lo
    refine lo.trans (add_le_add le_rfl ?_)
    norm_num at tail ⊢
    exact tail
  · exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)) hi

end DyadicTail

/- Assign dyadic positions along all early unary chains. -/
namespace DyadicTail
open Finset
open scoped Classical

def slot (a p j:ℕ) := (2^a-1)*2^j ≤ p-1 ∧ p+1≤2^(a+j)

theorem slotGap {a i j : ℕ} (ha : 0<a) (small : i<j) :
    2^(a+i)≤(2^a-1)*2^j := by
  have lo : 2≤2^a := Nat.pow_le_pow_right (by decide:0<2) ha
  calc
    _ = 2^a * 2^i := pow_add _ _ _
    _ ≤ ((2^a-1)*2)*2^i := Nat.mul_le_mul_right _ (by omega)
    _ = (2^a-1)*2^(i+1) := by rw [mul_assoc,pow_succ']
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide:0<2) small)

theorem slot_eq {a p i j : ℕ} (ha:0<a) (si:slot a p i) (sj:slot a p j) : i=j := by
  unfold slot at si sj
  rcases lt_trichotomy i j with h|h|h
  · have := slotGap ha h
    omega
  · exact h
  · have := slotGap ha h
    omega

theorem slotLeaf {a p j : ℕ} (d : p+1=2^(a+j)) (hj:0<j) : slot a p j := by
  refine ⟨?_, d.le⟩
  rw [pow_add] at d
  have lo : 2≤2^j := Nat.pow_le_pow_right (by decide:0<2) hj
  rw [Nat.sub_mul,one_mul]
  omega

theorem slotStep {a p q j k : ℕ} (d : p+1=2^k*q) (hk:0<k)
    (_hq:1<q) (s:slot a q j) : slot a p (j+k) := by
  obtain ⟨lo,hi⟩:=s
  constructor
  · rw [pow_add,←mul_assoc]
    apply le_trans (Nat.mul_le_mul_right _ lo)
    have big : 2≤2^k := Nat.pow_le_pow_right (by decide:0<2) hk
    rw [Nat.sub_mul,one_mul,mul_comm q]
    omega
  · rw [d,←add_assoc,pow_add (2:ℕ) (a+j),mul_comm (2^k)]
    exact Nat.mul_le_mul_right _ (le_trans (Nat.le_succ q) hi)

theorem assign {a:ℕ} {P:Finset ℕ} (ha:30≤a)
    (ord : ∀ p∈P,p.Prime ∧ 2^a<p ∧ p%3=1 ∧ p+1≤2^(a+25))
    (support:∀ p∈P,∀ q:ℕ,q.Prime→q≠2→q∣p+1→q∈P)
    (uniq:∀q∈P,¬q^2∣∏p∈P,(p+1))
    (leaf:∀p∈P,(∀q∈P,¬q∣p+1)→∃v:ℕ,v.Prime∧a<v∧p+1=2^v) :
    ∃j:ℕ→ℕ, (∀p∈P,j p≤25 ∧ slot a p (j p)) ∧
      (∀p∈P,∀q∈P,q∣p+1 → (∀ r ∈ P, r ∣ p+1 → r = q) ∧
      ∃k:ℕ,Odd k ∧ p+1=2^k*q ∧ j p = j q+k) := by
  have ap:0<a:=by omega
  have high : 2≤2^a := Nat.pow_le_pow_right (by decide:0<2) ap
  have point (p:ℕ) (hp:p∈P) : ∃i,slot a p i := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases no : ∀q∈P,¬q∣p+1
      · obtain ⟨v,_,gt,eq⟩:=leaf p hp no
        obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le gt.le
        exact ⟨i,slotLeaf eq (by omega)⟩
      push Not at no
      obtain ⟨q,hq,d⟩:=no
      obtain ⟨_,k,ko,e⟩ := unary ha ord support uniq hp hq d
      have pr := ord p hp
      have qr := ord q hq
      have low := doubleChild pr.1 qr.1 (by omega) (by omega) d
      obtain ⟨i,si⟩:=ih q (by omega) hq
      exact ⟨i+k,slotStep e (by have := Nat.odd_iff.mp ko;omega) qr.1.one_lt si⟩
  choose! j ok using point
  refine ⟨j,?_,?_⟩
  · intro p hp
    refine ⟨?_,ok p hp⟩
    by_contra! bad
    have :=slotGap ap bad
    have upper := (ord p hp).2.2.2
    have lower := (ok p hp).1
    omega
  · intro p hp q hq d
    obtain ⟨sole,k,ko,e⟩ := unary ha ord support uniq hp hq d
    refine ⟨sole,k,ko,e,?_⟩
    exact slot_eq ap (ok p hp) (slotStep e (by have := Nat.odd_iff.mp ko;omega)
      (ord q hq).1.one_lt (ok q hq))
end DyadicTail

/- Collect dyadic weights using the true unary paths of every early prime. -/
namespace DyadicTail
open Finset PrefixCheck
open scoped Classical

def option (j : ℕ→ℕ) (x w:ℕ) : Prop :=
  ∃ t∈0 :: jumps (25-j x) (2*x-1) true, w = 2^(25-j x)+t

theorem liftOption {x y k v:ℕ} {j:ℕ→ℕ} (xp:0<x) (cp:y.Coprime modulus)
    (lim:j y≤25) (ko:Odd k) (e:y+1=2^k*x) (adv:j y=j x+k)
    (ok:option j y v) : option j x (2^(25-j x)+v) := by
  obtain ⟨t,mem,eq⟩:=ok
  refine ⟨v,List.mem_cons_of_mem _ ?_,rfl⟩
  have ex: 2^k*x-1=y:=by omega
  have ix : 25-j x-k=25-j y := by omega
  have valid := jump (n:=25-j x) (t:=t) xp ko (by omega)
    (by rw [ex];exact cp) (by rw [ex,ix];exact mem)
  rwa [ix,←eq] at valid

theorem bottomNew {x : ℕ} {P:Finset ℕ}
    (mini:∀y∈insert x P,¬y∣x+1) :
    bottom (insert x P) = insert x ((bottom P).filter fun p=>¬x∣p+1) := by
  ext p
  by_cases h:p=x
  · subst p
    exact iff_of_true (mem_filter.mpr ⟨mem_insert_self _ _,mini⟩) (mem_insert_self _ _)
  simp only [bottom,mem_filter,mem_insert,h,false_or]
  constructor
  · rintro ⟨hp,f⟩
    exact ⟨⟨hp,fun y hy=>f y (.inr hy)⟩,f x (.inl rfl)⟩
  · rintro ⟨⟨hp,f⟩,g⟩
    refine ⟨hp,?_⟩
    rintro y (rfl|hy)
    · exact g
    exact f y hy

set_option maxHeartbeats 700000 in
theorem pack {S:Finset ℕ} (j:ℕ→ℕ)
    (valid:∀ p∈S,p.Prime ∧ p≠2 ∧ p.Coprime modulus ∧ j p≤25)
    (uniq:∀q∈S,¬q^2∣∏p∈S,(p+1))
    (step:∀p∈S,∀q∈S,q∣p+1 → (∀ r ∈ S, r ∣ p+1 → r = q) ∧
      ∃k:ℕ,Odd k ∧ p+1=2^k*q ∧ j p = j q+k)
    (P:Finset ℕ) (sub:P⊆S) :
    ∃f:ℕ→ℕ, (∀p∈bottom P, option j p (f p)) ∧
        (∑p∈bottom P, f p) = ∑p∈P,2^(25-j p) := by
  induction P using Finset.induction_on_min with
  | empty => exact ⟨fun _=>0,by simp [bottom],by simp [bottom]⟩
  | insert x P low ih =>
    have nx : x∉P := fun h=> lt_irrefl _ (low _ h)
    have xs := sub (mem_insert_self x P)
    have ps : P⊆S:=fun _ h=>sub (mem_insert_of_mem h)
    obtain ⟨px,n2,_⟩:=valid x xs
    have mini (y:ℕ) (hy:y∈insert x P) (d:y∣x+1) : False := by
      obtain ⟨py,m2,_⟩:=valid y (sub hy)
      have ge : x≤y := by
        rcases mem_insert.mp hy with rfl|h
        · exact le_rfl
        exact (low y h).le
      have :=doubleChild px py n2 m2 d
      have :=px.two_le
      omega
    obtain ⟨g,good,add⟩:=ih ps
    let A:=(bottom P).filter fun p=>¬x∣p+1
    have xa : x∉A:=fun h=>nx (bottomSub P (mem_filter.mp h).1)
    have addX : ∃ v:ℕ, option j x v ∧
        v+(∑p∈A,g p)=2^(25-j x)+(∑p∈P,2^(25-j p)) := by
      by_cases hit:∃y∈P,x∣y+1
      · obtain ⟨y,hy,d⟩:=hit
        obtain ⟨only,k,ko,e,adv⟩:=step y (ps hy) x xs d
        obtain ⟨_,_,cp,lim⟩:=valid y (ps hy)
        have by' : y∈bottom P:=mem_filter.mpr ⟨hy,fun q hq dq=>
          nx ((only q (ps hq) dq) ▸ hq)⟩
        have ae : A=(bottom P).erase y := by
          ext p
          simp only [A,mem_filter,mem_erase]
          constructor
          · rintro ⟨h,no⟩
            exact ⟨fun eq=>no (eq.symm ▸ d),h⟩
          · rintro ⟨ne,h⟩
            exact ⟨h,fun d'=>ne (once uniq xs (ps (bottomSub P h)) (ps hy) d' d)⟩
        refine ⟨_,liftOption px.pos cp lim ko e adv (good y by'),?_⟩
        rw [ae,add_assoc,add_sum_erase _ _ by',add]
      · have ae : A=bottom P := by
          apply filter_true_of_mem
          exact fun p hp d=>hit ⟨p,bottomSub P hp,d⟩
        exact ⟨_,⟨0,List.mem_cons_self,rfl⟩,by rw [ae,add,Nat.add_zero]⟩
    obtain ⟨v,hv,total⟩:=addX
    rw [bottomNew mini]
    refine ⟨Function.update g x v,?_,?_⟩
    · intro p hp
      rcases mem_insert.mp hp with h|h
      · subst p
        simpa using hv
      have ne : p≠x := fun h'=>xa (h' ▸ h)
      rw [Function.update_of_ne ne]
      exact good p (mem_filter.mp h).1
    · rw [sum_insert xa,sum_insert nx,Function.update_self]
      rw [show (∑p∈A,Function.update g x v p) = ∑p∈A,g p from
        sum_congr rfl (fun p hp=>Function.update_of_ne (by intro e;exact xa (e ▸ hp)) _ _)]
      exact total
end DyadicTail

/- Distinct Mersenne leaves enter distinct modular rows. -/
namespace DyadicTail
open Finset PrefixCheck
open scoped Classical

theorem collect {a:ℕ} {P:Finset ℕ} (ha:30≤a) (h4:a%4=2)
    (pr : ∀p∈P,p.Prime)
    (leaf:∀p∈P,(∀q∈P,¬q∣p+1)→∃v:ℕ,v.Prime∧a<v∧p+1=2^v)
    (j f : ℕ→ℕ)
    (slots:∀p∈P,j p≤25 ∧ slot a p (j p))
    (opts:∀p∈bottom P,∃ t∈0 :: jumps (25-j p) (2*p-1) true, f p = 2^(25-j p)+t) :
    ∃w:ℕ→ℕ,(∀i<13,w i ∈ row (a%720) (2*i+1)) ∧
        (∑ i∈range 13, w i) = ∑p∈bottom P,f p := by
  let x (i:ℕ):=2^(a+(2*i+1))-1
  have xp (i:ℕ): x i + 1=2^(a+(2*i+1)) := Nat.sub_add_cancel (Nat.pow_pos (by decide:0<2))
  have xi : Function.Injective x := by
    intro i k eq
    have e:=xp i
    rw [eq,xp] at e
    have := (pow_right_strictMono₀ (by decide:1<2)).injective e
    omega
  have key (p:ℕ) (h:p∈bottom P) :
      (a+j p).Prime ∧ p+1=2^(a+j p) ∧ j p%2=1 := by
    obtain ⟨hp,none⟩:=mem_filter.mp h
    obtain ⟨v,vp,gt,e⟩:=leaf p hp none
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le gt.le
    have equ := slot_eq (by omega:0<a) (slots p hp).2 (slotLeaf e (by omega))
    rw [equ]
    have := Nat.odd_iff.mp (vp.odd_of_ne_two (by omega))
    exact ⟨vp,e,by omega⟩
  let w (i:ℕ):=if x i ∈ bottom P then f (x i) else 0
  refine ⟨w,?_,?_⟩
  · intro i _
    unfold w
    by_cases h:x i∈bottom P
    · rw [if_pos h]
      obtain ⟨pp,eq,_⟩:=key (x i) h
      rw [xp] at eq
      have e := (pow_right_strictMono₀ (by decide:1<2)).injective eq
      have je : j (x i)=2*i+1 := by omega
      obtain ⟨t,mem,ew⟩:=opts _ h
      rw [je] at pp mem ew
      rw [ew]
      exact first ha (by omega) pp (pr _ (bottomSub P h)) mem
    rw [if_neg h]
    exact List.mem_cons_self
  · have imageEq : ((range 13).filter fun i=>x i∈bottom P).image x = bottom P := by
      ext p
      constructor
      · intro hp
        obtain ⟨i,h,rfl⟩:=mem_image.mp hp
        exact (mem_filter.mp h).2
      · intro h
        obtain ⟨_,e,od⟩:=key p h
        have cap:=(slots p (bottomSub P h)).1
        have eq : x (j p/2)=p := by
          unfold x
          rw [show 2*(j p/2)+1=j p by omega,←e,Nat.add_sub_cancel]
        exact mem_image.mpr ⟨j p/2,mem_filter.mpr ⟨mem_range.mpr (by omega),eq.symm ▸ h⟩,eq⟩
    calc
      _ = ∑ i∈(range 13).filter (fun i=>x i∈bottom P),f (x i) := by
        rw [sum_filter]
      _ = _ := by
        conv_rhs => rw [←imageEq]
        rw [sum_image xi.injOn]

end DyadicTail

/- No early forest reaches the required dyadic interval. -/
namespace DyadicTail
open Finset PrefixCheck

theorem blocked {a:ℕ} {P:Finset ℕ} (ha:30≤a) (h4:a%4=2) (h16:a%16≠14)
    (ord : ∀ p∈P,p.Prime ∧ 2^a<p ∧ p%3=1 ∧ p+1≤2^(a+25))
    (support:∀ p∈P,∀ q:ℕ,q.Prime→q≠2→q∣p+1→q∈P)
    (uniq:∀q∈P,¬q^2∣∏p∈P,(p+1))
    (leaf:∀p∈P,(∀q∈P,¬q∣p+1)→∃v:ℕ,v.Prime∧a<v∧p+1=2^v)
    (lo:(1-1/(2:ℝ)^a)/2^a ≤ (∑p∈P,(1:ℝ)/p)+54/2^(a+25))
    (hi:(∑p∈P,(1:ℝ)/p)<1/2^a) : False := by
  obtain ⟨j,ok,step⟩:=assign ha ord support uniq leaf
  obtain ⟨l,u⟩:=window ha j ok (fun p h=>(ord p h).2.1) lo hi
  have valid (p) (h:p∈P) : p.Prime ∧ p≠2 ∧ p.Coprime modulus ∧ j p≤25 := by
    have big : 2^30<p := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide:0<2) ha) (ord p h).2.1
    have pr:=(ord p h).1
    exact ⟨pr,by omega,largePrime pr big,(ok p h).1⟩
  obtain ⟨f,opt,eq⟩:=pack j valid uniq step P (Subset.refl _)
  obtain ⟨w,mem,add⟩:=collect ha h4 (fun p h=>(ord p h).1) leaf j f ok opt
  rw [←eq,←add] at l u
  exact no_sum (a%720) (Nat.mod_lt _ (by decide))
    (by rw [Nat.mod_mod_of_dvd _ (by decide:4∣720)];exact h4)
    (by rw [Nat.mod_mod_of_dvd _ (by decide:16∣720)];exact h16) w mem l u

end DyadicTail

/- Extract a closed prefix at arbitrary height, including the 8-bit and 25-bit cuts. -/
namespace DyadicTail
open Finset

def feasible (a c : ℕ) (S : Finset ℕ) : Prop :=
  S.Nonempty ∧
  (∀ p∈S,p.Prime ∧ 2^a<p ∧ p%3=1 ∧
    (∀ q:ℕ,q.Prime→q≠2→q∣p+1→q∈S) ∧
    ((∀ q∈S,¬q∣p+1)→∃ v:ℕ,v.Prime∧a<v∧p+1=2^v)) ∧
  (∀ q∈S,¬q^2∣∏ p∈S,(p+1)) ∧
  (2^c+1)*2^a*(∏ p∈S,(p+1))=(2^a+1)*2^c*(∏ p∈S,p)

theorem extract {a c : ℕ} {S : Finset ℕ} (ha : 10≤a) (hc : 3*a≤c)
    (e : feasible a c S) (J : ℕ) :
    let P := earlyPart a J S
    (∀ p∈P,p.Prime ∧ 2^a<p ∧ p%3=1 ∧ p+1≤2^(a+J)) ∧
    (∀ p∈P,∀ q:ℕ,q.Prime→q≠2→q∣p+1→q∈P) ∧
    (∀ q∈P,¬q^2∣∏p∈P,(p+1)) ∧
    (∀ p∈P,(∀q∈P,¬q∣p+1)→∃v:ℕ,v.Prime∧a<v∧p+1=2^v) ∧
    ((1-1/(2:ℝ)^a)/2^a ≤ (∑p∈P,(1:ℝ)/p)+(2*J+4)/2^(a+J)) ∧
    (∑p∈P,(1:ℝ)/p)<1/2^a := by
  obtain ⟨_,info,uniq,bal⟩ := e
  have large (p) (hp:p∈S) := (info p hp).2.1
  have leaf (p) (hp:p∈S) := (info p hp).2.2.2.2
  have odd (p) (hp:p∈S) : p.Prime ∧ p≠2 := by
    have h : 2^10≤(2:ℕ)^a := Nat.pow_le_pow_right (by decide) ha
    exact ⟨(info p hp).1, by have := large p hp; omega⟩
  have sub : earlyPart a J S ⊆ S := filter_subset _ _
  have bound := late (a:=a) (J:=J) (by omega) odd leaf uniq
  obtain ⟨lo,hi⟩ := scalar ha hc large bal
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨prime,l,r,_⟩ := info p (sub hp)
    exact ⟨prime,l,r,(mem_filter.mp hp).2⟩
  · intro p hp q pq nq d
    exact smallChild odd hp ((info p (sub hp)).2.2.2.1 q pq nq d) d
  · exact fun q h d => uniq q (sub h) (d.trans (prod_dvd_prod_of_subset _ _ _ sub))
  · intro p hp none
    apply leaf p (sub hp)
    exact fun q h d => none q (smallChild odd hp h d) d
  · rw [←sum_sdiff sub,add_comm] at lo
    exact lo.trans (add_le_add le_rfl bound)
  · exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)) hi

theorem thirty {a c : ℕ} {S : Finset ℕ} (ha : 10≤a) (h4 : a%4=2) (h16 : a%16≠14)
    (hc : 3*a≤c) (e : feasible a c S) : 30≤a := by
  obtain ⟨ord,support,_,_,lo,_⟩ := extract ha hc e 8
  exact small ha h4 h16 ord support (by norm_num at lo ⊢; exact lo)

end DyadicTail

open DyadicTail

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro a c ha h4 h16 hc S e
  have f : DyadicTail.feasible a c S := e
  have low := DyadicTail.thirty ha h4 h16 hc f
  obtain ⟨ord,support,uniq,leaf,lo,hi⟩ := DyadicTail.extract ha hc f 25
  exact DyadicTail.blocked low h4 h16 ord support uniq leaf (by norm_num at lo ⊢; exact lo) hi
