import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-!
A uniform finite-state obstruction for high rises. Trace predictions
back to a first missed point. If the active multipliers are bounded,
some state repeats early and the induced affine recurrence cycles
modulo an odd prime on the orbit. The increasing primes must stop.
At a larger cutoff we must therefore gain a new missed point or
activate a previously unavailable multiplier. The latter can happen
at most once per state, even when all labels and rules are chosen
after seeing the final cutoff.

The one-path lemma below is included from our preceding sibling
proof because the contest permits only the parent reduction import.
-/

namespace Orbit257
open Finset
variable {K : ℕ} (c : ℕ → Fin K) (f : Fin K → Fin K) (a b : Fin K → ℕ)

def Link (p q : ℕ) : Prop :=
  p < q ∧ c q = f (c p) ∧ q + b (c p) = 2^(a (c p))*p ∧ 2^(a (c p)) ≤ q

lemma repeatState {m : ℕ} (g : ℕ → Fin m) :
    ∃ i j : ℕ, i < j ∧ j ≤ m ∧ g i = g j := by
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (m+1) => g i.val) (by simp)
  have : i.val ≠ j.val := fun h => ne (Fin.ext h)
  rcases lt_or_gt_of_ne this with lt|lt
  · exact ⟨i.val,j.val,lt,by omega,e⟩
  · exact ⟨j.val,i.val,lt,by omega,e.symm⟩

variable {N : ℕ} {u : ℕ → ℕ}

lemma sync (run : ∀ i < N, Link c f a b (u i) (u (i+1))) {s t : ℕ}
    (e : c (u s) = c (u t)) (r : ℕ) (hs : s+r ≤ N) (ht : t+r ≤ N) :
    c (u (s+r)) = c (u (t+r)) := by
  induction r with
  | zero => exact e
  | succ r ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, (run (s+r) (by omega)).2.1,
      (run (t+r) (by omega)).2.1, ih (by omega) (by omega)]

lemma undo (run : ∀ i < N, Link c f a b (u i) (u (i+1))) {s t p : ℕ}
    (cop : p.Coprime 2) (e : c (u s) = c (u t)) (r : ℕ)
    (hs : s+r ≤ N) (ht : t+r ≤ N)
    (eq : u (s+r) ≡ u (t+r) [MOD p]) : u s ≡ u t [MOD p] := by
  induction r with
  | zero => exact eq
  | succ r ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc] at eq
    have cc := sync c f a b run e r (by omega) (by omega)
    have h := eq.add_right (b (c (u (s+r))))
    rw [(run (s+r) (by omega)).2.2.1,cc,(run (t+r) (by omega)).2.2.1] at h
    exact ih (by omega) (by omega) (Nat.ModEq.cancel_left_of_coprime (cop.pow_right _) h)

theorem prime_loop (pr : ∀ i ≤ N, (u i).Prime ∧ u i ≠ 2)
    (run : ∀ i < N, Link c f a b (u i) (u (i+1)))
    {s d : ℕ} (hd : 0 < d) (e : c (u s) = c (u (s+d))) :
    N < s + u s * d := by
  by_contra! far
  have ps := pr s (by omega)
  have cop := ps.1.coprime_iff_not_dvd.mpr
    (fun h => ps.2 ((Nat.prime_dvd_prime_iff_eq ps.1 Nat.prime_two).mp h))
  have cyc (n : ℕ) (hn : s+n*d ≤ N) : c (u s) = c (u (s+n*d)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul] at hn ⊢
      rw [Nat.add_comm (n*d),← Nat.add_assoc] at hn ⊢
      exact (ih (by omega)).trans (sync c f a b run e (n*d) (by omega) hn)
  obtain ⟨i,j,lt,hi,he⟩ := repeatState (m:=u s)
    (fun i => ⟨u (s+i*d) % u s, Nat.mod_lt _ ps.1.pos⟩)
  have eq : u (s+i*d) ≡ u (s+j*d) [MOD u s] := congrArg Fin.val he
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le lt.le
  have last : s+(i+l)*d ≤ N := by
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right d hi) s).trans far
  rw [add_mul,add_comm (i*d),← add_assoc] at last eq
  have back := undo c f a b run cop (cyc l (by omega)) (i*d) (by omega) last eq
  have dv : u s ∣ u (s+l*d) := (back.dvd_iff (dvd_refl _)).mp (dvd_refl _)
  have same := (Nat.prime_dvd_prime_iff_eq ps.1 (pr _ (by omega)).1).mp dv
  have inc (n : ℕ) (hn : s+n ≤ N) : u s ≤ u (s+n) := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [← add_assoc]
      exact (ih (by omega)).trans (run (s+n) (by omega)).1.le
  have pos := Nat.mul_pos (show 0 < l by omega) hd
  have big := lt_of_le_of_lt (inc (l*d-1) (by omega)) (run (s+(l*d-1)) (by omega)).1
  rw [show s+(l*d-1)+1=s+l*d by omega] at big
  exact big.ne same

end Orbit257

namespace Orbit257
open Finset
variable {K : ℕ} (c : ℕ → Fin K) (f : Fin K → Fin K) (a b : Fin K → ℕ)

theorem trace {S : Finset ℕ} {B : ℕ}
    (src : ∀ q ∈ S, B < q → ∃ p ∈ S, Link c f a b p q ∧ 2^(a (c p)) ≤ B)
    (q : ℕ) (hq : q ∈ S) :
    ∃ (n : ℕ) (u : ℕ → ℕ), u n = q ∧ u 0 ≤ B ∧ (∀ i ≤ n, u i ∈ S) ∧
      ∀ i < n, Link c f a b (u i) (u (i+1)) ∧ 2^(a (c (u i))) ≤ B := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases h : q ≤ B
    · exact ⟨0,fun _ => q,rfl,h,fun _ _ => hq,by simp⟩
    obtain ⟨p,hp,edge,cap⟩ := src q hq (by omega)
    obtain ⟨n,u,last,start,inside,run⟩ := ih p edge.1 hp
    let v := fun j => if j ≤ n then u j else q
    have lo (j : ℕ) (hj : j ≤ n) : v j = u j := if_pos hj
    have endv : v (n+1) = q := if_neg (by omega : ¬ n+1 ≤ n)
    refine ⟨n+1,v,endv,(lo 0 (Nat.zero_le _)).le.trans start,?_,?_⟩
    · intro i hi
      by_cases h : i ≤ n
      · rw [lo i h]; exact inside i h
      · rw [show i=n+1 by omega,endv]; exact hq
    · intro i hi
      by_cases h : i < n
      · rw [lo i h.le,lo (i+1) h]; exact run i h
      · rw [show i=n by omega,endv,lo n le_rfl,last]; exact ⟨edge,cap⟩

def cap (K B : ℕ) := (B+1)^(K+(B+1)^(K+1)*K+1)

theorem bounded {S : Finset ℕ} {B : ℕ}
    (pr : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
    (src : ∀ q ∈ S, B < q → ∃ p ∈ S, Link c f a b p q ∧ 2^(a (c p)) ≤ B) :
    S.card ≤ cap K B + 1 := by
  suffices h : S ⊆ range (cap K B+1) by simpa using card_le_card h
  intro q hq
  obtain ⟨n,u,last,start,inside,run⟩ := trace c f a b src q hq
  have pow (i : ℕ) (hi : i ≤ n) : u i ≤ (B+1)^(i+1) := by
    induction i with
    | zero => simpa using start.trans (Nat.le_succ B)
    | succ i ih =>
      obtain ⟨⟨_,_,jump,_⟩,le⟩ := run i hi
      rw [pow_succ _ (i+1),Nat.mul_comm]
      exact (Nat.le_add_right _ _).trans (jump.le.trans
        (Nat.mul_le_mul (le.trans (Nat.le_succ B)) (ih (by omega))))
  have len : n ≤ K + (B+1)^(K+1)*K := by
    by_contra! hn
    obtain ⟨i,j,ij,hj,e⟩ := repeatState (m:=K) (fun i => c (u i))
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ij.le
    have ps := prime_loop c f a b (N:=n) (u:=u)
      (fun i hi => pr _ (inside i hi)) (fun i hi => (run i hi).1)
      (s:=i) (d:=d) (by omega) e
    have low : u i ≤ (B+1)^(K+1) := (pow i (by omega)).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    exact (not_lt.mpr (Nat.add_le_add (show i ≤ K by omega)
      (Nat.mul_le_mul low (by omega : d ≤ K)))) (lt_trans hn ps)
  rw [mem_range,←last]
  exact Nat.lt_succ_of_le ((pow n le_rfl).trans
    (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right len 1)))

end Orbit257

namespace Orbit257
open Finset Classical

def cut (S : Finset ℕ) (X : ℕ) := S.filter fun q => q ≤ X

variable {K : ℕ} (c : ℕ → Fin K) (f : Fin K → Fin K) (a b : Fin K → ℕ)
noncomputable def roots (S : Finset ℕ) :=
  S.filter fun q => ¬ ∃ p ∈ S, Link c f a b p q

def fees (X : ℕ) := univ.filter fun i => 2^(a i) ≤ X

theorem grow (S : Finset ℕ) {B X : ℕ} (le : B ≤ X) :
    roots c f a b (cut S B) ⊆ roots c f a b (cut S X) := by
  intro q hq
  obtain ⟨m,no⟩ := mem_filter.mp hq
  obtain ⟨mem,low⟩ := mem_filter.mp m
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem,low.trans le⟩,?_⟩
  rintro ⟨p,hp,e⟩
  exact no ⟨p,mem_filter.mpr ⟨(mem_filter.mp hp).1,e.1.le.trans low⟩,e⟩

theorem rich (K : ℕ) (P : ℕ → Finset ℕ → Prop)
    (pr : ∀ l S, P l S → ∀ q ∈ S, Nat.Prime q ∧ q ≠ 2)
    (supply : ∀ W : ℕ, ∃ X : ℕ, ∀ l S, X < l → P l S → W < (cut S X).card)
    (W : ℕ) :
    ∃ X : ℕ, ∀ l S, X < l → P l S →
      ∀ (c : ℕ → Fin K) (f : Fin K → Fin K) (a b : Fin K → ℕ),
      W < (roots c f a b (cut S X)).card := by
  have boost (M : ℕ) :
      ∃ X : ℕ, ∀ l S, X < l → P l S →
        ∀ (c : ℕ → Fin K) (f : Fin K → Fin K) (a b : Fin K → ℕ),
          M ≤ (roots c f a b (cut S X)).card + (fees a X).card := by
    induction M with
    | zero => exact ⟨0,fun _ _ _ _ _ _ _ _ => Nat.zero_le _⟩
    | succ M ih =>
      obtain ⟨B,old⟩ := ih
      obtain ⟨Y,big⟩ := supply (cap K B + 1)
      let X := B + Y
      have le : B ≤ X := Nat.le_add_right _ _
      refine ⟨X,fun l S large hs c f a b => ?_⟩
      have lo := old l S (lt_of_le_of_lt le large) hs c f a b
      have sr := grow c f a b S le
      have sf : fees a B ⊆ fees a X := by
        intro i hi
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans le⟩
      have cr := card_le_card sr
      have cf := card_le_card sf
      by_contra! small
      have er := eq_of_subset_of_card_le sr (by omega)
      have ef := eq_of_subset_of_card_le sf (by omega)
      have forced (q : ℕ) (hq : q ∈ cut S X) (hi : B < q) :
          ∃ p ∈ cut S X, Link c f a b p q ∧ 2^(a (c p)) ≤ B := by
        have need : ∃ p ∈ cut S X, Link c f a b p q := by
          by_contra no
          have m : q ∈ roots c f a b (cut S X) := mem_filter.mpr ⟨hq,no⟩
          rw [← er] at m
          exact (not_le.mpr hi) (mem_filter.mp (mem_filter.mp m).1).2
        obtain ⟨p,hp,h⟩ := need
        have mem : c p ∈ fees a X :=
          mem_filter.mpr ⟨mem_univ _,h.2.2.2.trans (mem_filter.mp hq).2⟩
        rw [← ef] at mem
        exact ⟨p,hp,h,(mem_filter.mp mem).2⟩
      have high := bounded c f a b (fun q hq => pr l S hs q (mem_filter.mp hq).1) forced
      have incl : cut S Y ⊆ cut S X := by
        intro q hq
        obtain ⟨mem,h⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨mem,h.trans (Nat.le_add_left Y B)⟩
      exact (not_le.mpr (big l S (lt_of_le_of_lt (Nat.le_add_left Y B) large) hs))
        ((card_le_card incl).trans high)
  obtain ⟨X,bound⟩ := boost (W+K+1)
  refine ⟨X,fun l S h hs c f a b => ?_⟩
  have lo := bound l S h hs c f a b
  have hi : (fees a X).card ≤ K := by simpa using card_le_univ (fees a X)
  omega

end Orbit257

namespace DyadicRise
open Finset

def Step (r b : ℕ → ℕ) (p q : ℕ) : Prop :=
  p < q ∧ q ≤ p * (p + 8) ∧ r q ≤ r p ∧
    (r q = r p → q + 1 = 2 ^ b (r p) * p)

lemma flat (c B : ℕ) :
    ∃ M : ℕ, ∀ S : Finset ℕ,
    (∀ q ∈ S, q.Prime ∧ q ≠ 2) →
    (∀ q ∈ S, B < q → ∃ p ∈ S, p < q ∧ q+1 = 2^c*p) → ∀ q ∈ S, q ≤ M := by
  have period (a : ℕ) (ha : a.Prime ∧ a ≠ 2) :
      ∃ i : ℕ, 0 < i ∧ (fun z : ZMod a => 2^c*z-1)^[i] 0 = 0 := by
    let : Fact a.Prime := ⟨ha.1⟩
    have h2 : (2 : ZMod a) ≠ 0 := by
      intro h
      have hd : a ∣ 2 := (ZMod.natCast_eq_zero_iff 2 a).mp (by simpa using h)
      exact ha.2 ((Nat.prime_dvd_prime_iff_eq ha.1 Nat.prime_two).mp hd)
    have hi : Function.Injective (fun z : ZMod a => 2^c*z-1) := by
      intro x y e
      exact mul_left_cancel₀ (pow_ne_zero c h2) (sub_left_inj.mp e)
    exact hi.mem_periodicPts 0
  refine ⟨B * (2^c)^(B.factorial), ?_⟩
  intro S hp next q hq
  have orbit (x : ℕ) (hx : x ∈ S) :
      ∃ a ∈ S, a ≤ B ∧ a ≤ x ∧ ∃ j : ℕ, j < a.factorial ∧
        x ≤ a * (2^c)^j ∧ (x : ZMod a) = (fun z : ZMod a => 2^c*z-1)^[j] 0 := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases small : x ≤ B
      · exact ⟨x,hx,small,le_rfl,0,Nat.factorial_pos x,by simp,by simp⟩
      obtain ⟨y,hy,yx,e⟩ := next x hx (by omega)
      obtain ⟨a,ha,ab,ay,j,hj,mj,zj⟩ := ih y yx hy
      have z : (x : ZMod a) = (fun z : ZMod a => 2^c*z-1)^[j+1] 0 := by
        rw [Function.iterate_succ_apply', ← zj]
        exact eq_sub_of_add_eq (by simpa using congrArg (Nat.cast : ℕ → ZMod a) e)
      refine ⟨a,ha,ab,by omega,j+1,?_,?_,z⟩
      · by_contra! h
        rw [show j+1 = a.factorial by omega] at z
        let : NeZero a := ⟨(hp a ha).1.ne_zero⟩
        have per : (0 : ZMod a) ∈ Function.periodicPts (fun z : ZMod a => 2^c*z-1) :=
          period a (hp a ha)
        have re := Function.isPeriodicPt_factorial_card_of_mem_periodicPts per
        rw [ZMod.card] at re
        have div : a ∣ x := (ZMod.natCast_eq_zero_iff x a).mp (z.trans re)
        have eq := (Nat.prime_dvd_prime_iff_eq (hp a ha).1 (hp x hx).1).mp div
        omega
      · rw [pow_succ, ← mul_assoc, mul_comm _ (2^c)]
        exact (show x ≤ 2^c*y by omega).trans (Nat.mul_le_mul_left _ mj)
  obtain ⟨a,ha,ab,_,j,hj,mj,_⟩ := orbit q hq
  exact mj.trans (Nat.mul_le_mul ab (Nat.pow_le_pow_right (by positivity)
    (hj.le.trans (Nat.factorial_le ab))))

theorem ranked (r b : ℕ → ℕ) (L B : ℕ) :
    ∃ M : ℕ, ∀ S : Finset ℕ,
    (∀ q ∈ S, q.Prime ∧ q ≠ 2) →
    (∀ q ∈ S, r q ≤ L) →
    (∀ q ∈ S, B < q → ∃ p ∈ S, Step r b p q) → ∀ q ∈ S, q ≤ M := by
  induction L generalizing B with
  | zero =>
    obtain ⟨M,hm⟩ := flat (b 0) B
    refine ⟨M, fun S hp hl hn => hm S hp ?_⟩
    intro q hq h
    obtain ⟨p,hp,lt,_,_,eq⟩ := hn q hq h
    have ep := Nat.eq_zero_of_le_zero (hl p hp)
    exact ⟨p,hp,lt, by simpa [ep] using eq ((Nat.eq_zero_of_le_zero (hl q hq)).trans ep.symm)⟩
  | succ L ih =>
    obtain ⟨M,hm⟩ := flat (b (L+1)) B
    obtain ⟨N,hn⟩ := ih (B+M*(M+8))
    refine ⟨M+N,?_⟩
    intro S hp hl next
    have top : ∀ q ∈ S, r q = L+1 → q ≤ M := by
      have aux := hm (S.filter fun x => r x = L+1) (fun x hx => hp x (mem_filter.mp hx).1)
      have close : ∀ q ∈ S.filter (fun x => r x = L+1), B < q →
          ∃ p ∈ S.filter (fun x => r x = L+1), p < q ∧ q+1 = 2^b (L+1)*p := by
        intro q hq big
        obtain ⟨sq,rq⟩ := mem_filter.mp hq
        obtain ⟨p,sp,lt,_,le,eq⟩ := next q sq big
        have rp : r p = L+1 := by have := hl p sp; omega
        exact ⟨p,mem_filter.mpr ⟨sp,rp⟩,lt,by simpa [rp] using eq (rq.trans rp.symm)⟩
      exact fun q sq rq => aux close q (mem_filter.mpr ⟨sq,rq⟩)
    have low := hn (S.filter fun x => r x ≤ L) (fun x hx => hp x (mem_filter.mp hx).1)
      (fun _ hx => (mem_filter.mp hx).2)
    have close : ∀ q ∈ S.filter (fun x => r x ≤ L), B+M*(M+8) < q →
        ∃ p ∈ S.filter (fun x => r x ≤ L), Step r b p q := by
      intro q hq big
      obtain ⟨p,sp,st⟩ := next q (mem_filter.mp hq).1 (by omega)
      refine ⟨p,mem_filter.mpr ⟨sp,?_⟩,st⟩
      by_contra! h
      have pm := top p sp (by have := hl p sp; omega)
      have qm := st.2.1.trans (Nat.mul_le_mul pm (Nat.add_le_add_right pm 8))
      omega
    intro q sq
    by_cases rq : r q ≤ L
    · have := low close q (mem_filter.mpr ⟨sq,rq⟩)
      omega
    · have := top q sq (by have := hl q sq; omega)
      omega

end DyadicRise

namespace DyadicRise
open Finset Classical

def V (p : ℕ) := (p+1).factorization 2
def score (p : ℕ) := if 5 ≤ V p then V p else 4 - p%5
def code (s : ℕ) := if 5 ≤ s then s else if s = 3 then 1 else 3

def Event (T : Finset ℕ) (q : ℕ) : Prop :=
  ∃ v : ℕ, 5 ≤ v ∧ (q+1 = 2^v ∨ ∃ p ∈ T, q+1 = 2^v*p ∧ V p < v)

def Bad (q : ℕ) : Prop := 4 ∣ q+1 ∧ ¬Odd (V q)

def Anchor (T : Finset ℕ) (q : ℕ) : Prop := ¬ ∃ p ∈ T, Step score code p q

lemma shape {p q v : ℕ} (hp : p.Prime ∧ p ≠ 2) (hv : 1 ≤ v)
    (form : q+1=2^v*p) (nb : ¬Bad q)
    (gp : 1 ≤ p%5 ∧ p%5 ≤ 3) (gq : 1 ≤ q%5 ∧ q%5 ≤ 3)
    (drop : 5 ≤ v → v ≤ V p) : Step score code p q := by
  have nv : V q = v := by
    have h2 : ¬2 ∣ p := fun h =>
      hp.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.1).mp h).symm
    unfold V
    rw [form,Nat.factorization_mul (by positivity) hp.1.ne_zero,Finsupp.add_apply,
      Nat.prime_two.factorization_pow,Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2, add_zero]
  have lt : p < q := by
    have h := Nat.mul_le_mul_right p (Nat.pow_le_pow_right (by decide : 0 < 2) hv)
    have := hp.1.two_le
    norm_num at h
    omega
  have odd : Odd v := by
    by_cases h : v = 1
    · rw [h]; exact odd_one
    have wide : 4 ∣ q+1 := by
      rw [form]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 2 ≤ v)) _
    exact by rw [← nv]; exact by_contra fun h => nb ⟨wide,h⟩
  have le : q ≤ p*(p+8) := by
    have pw : 2^v ≤ p+8 := by
      by_cases high : 5 ≤ v
      · have h : 2^V p ∣ p+1 := Nat.ordProj_dvd _ _
        have h' := (Nat.pow_le_pow_right (by decide : 0 < 2) (drop high)).trans
          (Nat.le_of_dvd (Nat.succ_pos p) h)
        omega
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show v ≤ 3 by
        obtain ⟨i,hi⟩ := odd
        omega)
      norm_num at h
      omega
    rw [mul_comm]
    exact (Nat.le_succ _).trans (form.le.trans (Nat.mul_le_mul_right p pw))
  refine ⟨lt,le,?_⟩
  unfold score
  rw [nv]
  by_cases high : 5 ≤ v
  · have pv := drop high
    simp only [if_pos high,if_pos (show 5 ≤ V p by omega)]
    exact ⟨pv,fun eq => by rw [← eq];simpa [code,high] using form⟩
  rw [if_neg high]
  by_cases ph : 5 ≤ V p
  · rw [if_pos ph]
    exact ⟨by omega,by intro; omega⟩
  rw [if_neg ph]
  have vv : v = 1 ∨ v = 3 := by obtain ⟨i,hi⟩ := odd;omega
  have el : 4 - q%5 ≤ 4 - p%5 := by
    obtain ⟨l,u⟩ := gp
    rcases vv with h|h <;> rw [h] at form <;> norm_num at form <;>
      interval_cases i : p%5 <;> omega
  refine ⟨el,?_⟩
  intro eq
  have fixed : code (4 - p%5) = v := by
    unfold code
    rcases vv with h|h <;> rw [h] at form ⊢ <;> norm_num at form <;> split_ifs <;> omega
  rwa [fixed]

theorem leaf {T : Finset ℕ}
    (closed : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ T, q ∣ p+1 → q ∈ T)
    {p : ℕ} (hp : p ∈ T) (hl : ∀ q ∈ T, ¬ q ∣ p+1) (hm : ¬257 ∣ p+1) :
    ∃ k : ℕ, p+1 = 2^k := by
  obtain ⟨k,u,hu,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.succ_ne_zero p) 2 (by decide)
  change p+1 = 2^k*u at h
  by_cases one : u = 1
  · exact ⟨k,by simpa [one] using h⟩
  obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd one
  have dq : q ∣ p+1 := by rw [h]; exact dvd_mul_of_dvd_right d _
  exact False.elim (hl q (closed q hq (fun e => hu (e ▸ d)) (fun e => hm (e ▸ dq)) p hp dq) dq)

lemma slot {T : Finset ℕ}
    (owner : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, q ∣ p+1 → q ∣ r+1 → p=r) (q : ℕ) :
    ∃ r : ℕ, ∀ p ∈ T, q ∈ T → q ∣ p+1 → p=r := by
  by_cases ex : q ∈ T ∧ ∃ r ∈ T, q ∣ r+1
  · obtain ⟨hq,r,hr,d⟩ := ex
    exact ⟨r,fun p hp _ hd => owner q hq p hp r hr hd d⟩
  exact ⟨0,fun p hp hq hd => (ex ⟨hq,p,hp,hd⟩).elim⟩

end DyadicRise

namespace DyadicRise
open Finset Classical

def Mersenne (p : ℕ) := ∃ k : ℕ, p+1 = 2^k
def Paid (S : Finset ℕ) (p : ℕ) := (∀ q ∈ S, ¬q ∣ p+1) ∧ ¬Mersenne p

lemma geometric {S : Finset ℕ} {X : ℕ} (hx : 0 < X)
    (big : ∀ p ∈ S, X < p) (pure : ∀ p ∈ S, Mersenne p) :
    (∑ p ∈ S, 1 / (p:ℚ)) ≤ 2/(X:ℚ) := by
  induction S using Finset.induction_on_min generalizing X with
  | empty => simp; positivity
  | insert a S least ih =>
    have xa := big a (mem_insert_self ..)
    obtain ⟨k,ak⟩ := pure a (mem_insert_self ..)
    have high (p : ℕ) (hp : p ∈ S) : 2*a < p := by
      obtain ⟨i,pi⟩ := pure p (mem_insert_of_mem hp)
      have ap := least p hp
      have lt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (show 2^k < 2^i by omega)
      have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ i by omega)
      rw [pow_succ] at le
      omega
    have t := ih (by omega : 0 < 2*a) high (fun p hp => pure p (mem_insert_of_mem hp))
    rw [sum_insert (fun h => (lt_irrefl a) (least a h))]
    have x : (0:ℚ)<X := by exact_mod_cast hx
    have ax : (X:ℚ) < a := by exact_mod_cast xa
    have ap := x.trans ax
    push_cast at t
    calc
      _ ≤ 1/(a:ℚ) + 2/(2*a) := by gcongr
      _ = 2/(a:ℚ) := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) x ax.le

lemma mass {S : Finset ℕ} {X w : ℕ}
    (hx : 0 < X) (pr : ∀ p ∈ S, Nat.Prime p)
    (big : ∀ p ∈ S, X < p) (odd : ∀ p ∈ S, p ≠ 2)
    (owner : ∀ q ∈ S, ∀ p ∈ S, ∀ r ∈ S, q ∣ p+1 → q ∣ r+1 → p=r)
    (count : (S.filter (Paid S)).card ≤ w) :
    (∑ p ∈ S, 1 / (p:ℚ)) ≤ 3*((w+2:ℕ):ℚ)/X := by
  let child := fun q : ℕ => ∃ p ∈ S, p ∣ q+1
  let T := S.filter child
  let L := S.filter fun q => ¬child q
  have x : (0:ℚ) < X := by exact_mod_cast hx
  have small : ∑ q ∈ L, 1 / (q:ℚ) ≤ ((w:ℚ)+2)/X := by
    let U := L.filter Mersenne
    let P := L.filter fun q => ¬Mersenne q
    have cp : P.card ≤ w := by
      apply le_trans (card_le_card ?_) count
      intro q hq
      obtain ⟨h,nq⟩ := mem_filter.mp hq
      obtain ⟨sq,h⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨sq,fun p hp d => h ⟨p,hp,d⟩,nq⟩
    have mu : ∑ q ∈ U, 1 / (q:ℚ) ≤ 2/X :=
      geometric hx (fun p hp => big p (mem_filter.mp (mem_filter.mp hp).1).1)
        (fun p hp => (mem_filter.mp hp).2)
    have mp : ∑ q ∈ P, 1 / (q:ℚ) ≤ (w:ℚ)/X := by
      calc
        _ ≤ ∑ _q ∈ P, 1 / (X:ℚ) := sum_le_sum fun q hq =>
          div_le_div_of_nonneg_left (by norm_num) x
            (by exact_mod_cast (big q (mem_filter.mp (mem_filter.mp hq).1).1).le)
        _ = (P.card:ℚ)/X := by rw [sum_const,nsmul_eq_mul]; ring
        _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast cp) x.le
    rw [← sum_filter_add_sum_filter_not L Mersenne,add_div,add_comm ((w:ℚ)/X)]
    exact add_le_add mu mp
  have choices (q : ℕ) (h : q ∈ T) : ∃ p ∈ S, p ∣ q+1 := (mem_filter.mp h).2
  choose! f de using choices
  have inj : Set.InjOn f T := by
    intro p hp q hq e
    exact owner (f p) (de p hp).1 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
      (de p hp).2 (e.symm ▸ (de q hq).2)
  have part : (∑ q ∈ T, 1 / (q:ℚ)) ≤ (2/3:ℚ)*∑ p ∈ S, 1 / (p:ℚ) := by
    calc
      _ ≤ ∑ q ∈ T, (2/3:ℚ) * (1 / (f q:ℚ)) := sum_le_sum fun q hq => by
        have hp := (pr _ (de q hq).1).two_le
        have he := (de q hq).2
        have pq := big _ (mem_filter.mp hq).1
        have hlow : 2*f q ≤ q+1 := by
          by_cases h : f q = q+1
          · have h2 := pr (f q) (de q hq).1
            have h3 := pr q (mem_filter.mp hq).1
            obtain ⟨k,e⟩ := h3.odd_of_ne_two (odd _ (mem_filter.mp hq).1)
            have even : 2 ∣ f q := by omega
            exact False.elim (odd _ (de q hq).1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two h2).mp even).symm)
          obtain ⟨j,hj⟩ := he
          have hj2 : 2 ≤ j := by
            by_contra! h'
            have jj : j = 0 ∨ j = 1 := by omega
            rcases jj with jj|jj <;> rw [jj] at hj <;> simp at hj
            exact h hj.symm
          rw [hj,mul_comm]
          exact Nat.mul_le_mul_left _ hj2
        have u : (0:ℚ) < q := by exact_mod_cast (show 0 < q by omega)
        have v : (0:ℚ) < f q := by exact_mod_cast (show 0 < f q by omega)
        have c : 3*(f q:ℚ) ≤ 2*q := by exact_mod_cast (show 3*f q ≤ 2*q by omega)
        field_simp
        linarith
      _ = (2/3:ℚ)*∑ p ∈ T.image f, 1 / (p:ℚ) := by rw [← mul_sum, sum_image inj]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
          exact (de q hq).1
        · intros; positivity
  have e : (∑ q ∈ T, 1 / (q:ℚ)) + (∑ q ∈ L, 1 / (q:ℚ)) =
      ∑ q ∈ S, 1 / (q:ℚ) := sum_filter_add_sum_filter_not S child _
  push_cast
  rw [mul_div_assoc]
  linarith

end DyadicRise

namespace Fibre257
open Finset

private theorem shorten {a e b E K : ℕ} (pos : 0 < K) (cost : K ≤ 2^b)
    (paid : K ∣ 2^(a+1)*257^e) (he : e ≤ E) : K ∣ 2^b*257^E := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hpk
  by_cases h : p = 2
  · subst p
    have le := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.le_of_dvd pos hpk).trans cost)
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ le) _
  have cop : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr
    (fun hd => h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))
  have lifted := ((cop.pow_left k).pow_right (a+1)).dvd_of_dvd_mul_left (hpk.trans paid)
  exact dvd_mul_of_dvd_right (lifted.trans (pow_dvd_pow _ he)) _

private theorem subset_ratio {a e : ℕ} {P T : Finset ℕ}
    (prime : ∀ p ∈ P, Nat.Prime p) (sub : T ⊆ P)
    (bal : (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*257^e*(∏ p ∈ P,p)) :
    (∏ p ∈ T, (p+1)) ≤ 2*(∏ p ∈ T,p) := by
  have pn : 0 < ∏ p ∈ P \ T, p :=
    prod_pos fun p hp => (prime p (mem_sdiff.mp hp).1).pos
  have h : (∏ p ∈ P \ T, p) ≤ ∏ p ∈ P \ T, (p+1) :=
    prod_le_prod' fun p _ => Nat.le_succ _
  rw [← prod_sdiff sub (f := fun p => p+1), ← prod_sdiff sub (f := fun p => p),
    pow_succ (2:ℕ) a] at bal
  apply le_of_mul_le_mul_left _ (show 0 < 2^a*257^e*(∏ p ∈ P \ T, p) from by positivity)
  calc
    _ ≤ (2^a+1)*(1+257^e)*((∏ p ∈ P \ T, (p+1))*(∏ p ∈ T, (p+1))) := by
      rw [mul_assoc (2^a*257^e)]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (Nat.mul_le_mul_right _ h)
    _ = _ := by rw [bal]; ring

theorem balance {a e E b F : ℕ} {P T : Finset ℕ}
    (prime : ∀ p ∈ P, Nat.Prime p) (sub : T ⊆ P)
    (bal : (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*257^e*(∏ p ∈ P,p))
    (he : e ≤ E) (seed : 257*F = 2^b+1) (dv : F ∣ 2^a+1)
    (cover : ∀ q ∈ T, q ∣ F ∨ ∃ p ∈ T, q ∣ p+1)
    (closed : ∀ q ∈ P, q ∣ F ∨ (∃ p ∈ T, q ∣ p+1) → q ∈ T) :
    ∃ C : ℕ, 0 < C ∧ (2^b+1)*C*(∏ p ∈ T, (p+1)) =
      2^b * 257^(E+1)*(∏ p ∈ T,p) := by
  let Y := F*(∏ p ∈ T, (p+1))
  have fp : 0 < F := by
    by_contra! bad
    rw [show F = 0 by omega,mul_zero] at seed
    exact Nat.succ_ne_zero _ seed.symm
  have yp : 0 < Y := Nat.mul_pos fp (prod_pos fun _ _ => Nat.succ_pos _)
  have tp : 0 < ∏ p ∈ T,p := prod_pos fun p hp => (prime p (sub hp)).pos
  have subset : T ⊆ Y.primeFactors := by
    intro q hq
    refine Nat.mem_primeFactors.mpr ⟨prime q (sub hq), ?_, yp.ne'⟩
    rcases cover q hq with hd|⟨p,hp,hd⟩
    · exact dvd_mul_of_dvd_left hd _
    · exact dvd_mul_of_dvd_right (hd.trans (dvd_prod_of_mem (fun p => p+1) hp)) _
  have d : (∏ p ∈ T,p) ∣ Y := (prod_dvd_prod_of_subset _ _ (fun p => p) subset).trans
    Y.prod_primeFactors_dvd
  obtain ⟨K,hK⟩ := d
  have kp : 0 < K := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at hK; omega)
  have low : K ≤ 2^b := by
    apply le_of_mul_le_mul_left _ tp
    rw [← hK]
    exact (Nat.mul_le_mul_left F (subset_ratio prime sub bal)).trans (by
      rw [← mul_assoc, mul_comm (F*2)]
      exact Nat.mul_le_mul_left _ (by nlinarith only [seed,fp]))
  have paid : K ∣ 2^(a+1)*257^e*(∏ p ∈ P \ T,p) := by
    apply Nat.dvd_of_mul_dvd_mul_left tp
    rw [← hK,mul_left_comm, mul_comm (∏ p ∈ T,p), prod_sdiff sub, ← bal]
    exact mul_dvd_mul (dvd_mul_of_dvd_left dv _) (prod_dvd_prod_of_subset _ _ _ sub)
  have cop : Nat.Coprime K (∏ p ∈ P \ T,p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨mem,out⟩ := mem_sdiff.mp hq
    apply ((prime q mem).coprime_iff_not_dvd.mpr _).symm
    intro hd
    have qy : q ∣ Y := by rw [hK]; exact dvd_mul_of_dvd_right hd _
    apply out (closed q mem ?_)
    rcases (prime q mem).dvd_mul.mp qy with h|h
    · exact Or.inl h
    · exact Or.inr (((prime q mem).prime.dvd_finsetProd_iff (fun p => p+1)).mp h)
  have short := shorten kp low (cop.dvd_of_dvd_mul_right paid) he
  obtain ⟨C,hC⟩ := short
  have cp : 0 < C := Nat.pos_of_ne_zero (fun e => by
    rw [e,mul_zero] at hC
    exact (by positivity : 0 < 2^b*257^E).ne' hC)
  refine ⟨C,cp,?_⟩
  calc
    _ = 257*Y*C := by unfold Y; rw [← seed]; ring
    _ = 257*(∏ p ∈ T,p)*(K*C) := by rw [hK]; ring
    _ = _ := by rw [← hC,pow_succ 257 E]; ring

end Fibre257

namespace Fibre257
open Finset Classical

theorem mark_count {a e : ℕ} {P T : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 257) (sub : T ⊆ P)
    (bal : (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*257^e*(∏ p ∈ P,p)) :
    (T.filter fun p => 257 ∣ p + 1).card ≤ e := by
  let M := T.filter fun p => 257 ∣ p+1
  have h : M ⊆ P := (filter_subset _ _).trans sub
  have pm : (257:ℕ)^M.card ∣ ∏ p ∈ P, (p+1) := by
    rw [← prod_const]
    exact (prod_dvd_prod_of_dvd (s:=M) (fun _ => 257) (fun p => p+1)
      (fun _ hp => (mem_filter.mp hp).2)).trans (prod_dvd_prod_of_subset _ _ _ h)
  have dvd : (257:ℕ)^M.card ∣ 2^(a+1)*257^e*(∏ p ∈ P,p) :=
    bal ▸ dvd_mul_of_dvd_right pm ((2^a+1)*(1+257^e))
  have hz : Nat.Prime 257 := by norm_num
  have odd : Nat.Coprime 257 2 := by decide
  have cop : Nat.Coprime 257 (∏ p ∈ P,p) := by
    apply Nat.coprime_prod_right_iff.mpr
    exact fun p hp => hz.coprime_iff_not_dvd.mpr (fun hd =>
      (hP p hp).2.2 ((Nat.prime_dvd_prime_iff_eq hz (hP p hp).1).mp hd).symm)
  have k := (cop.pow_left M.card).dvd_of_dvd_mul_right dvd
  have stop := ((odd.pow_left M.card).pow_right (a+1)).dvd_of_dvd_mul_left k
  exact (Nat.pow_dvd_pow_iff_le_right hz.one_lt).mp stop

theorem forest {F : ℕ} {P : Finset ℕ}
    (T : Finset ℕ)
    (eq : T = P.filter fun p => ∃ r ∈ P, r ∣ F ∧
      Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x+1) r p) :
    (∀ q ∈ T, q ∣ F ∨ ∃ p ∈ T, q ∣ p+1) ∧
    (∀ q ∈ P, q ∣ F ∨ (∃ p ∈ T, q ∣ p+1) → q ∈ T) := by
  subst T
  constructor
  · intro q hq
    obtain ⟨_,r,rp,rd,path⟩ := mem_filter.mp hq
    cases path with
    | refl => exact Or.inl rd
    | @tail p _ prev edge =>
      exact Or.inr ⟨p,mem_filter.mpr ⟨edge.1,r,rp,rd,prev⟩,edge.2.2⟩
  · intro q hq hd
    rcases hd with h|⟨p,hp,he⟩
    · exact mem_filter.mpr ⟨hq,q,hq,h,Relation.ReflTransGen.refl⟩
    obtain ⟨pp,r,rp,rd,path⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hq,r,rp,rd,path.tail ⟨pp,hq,he⟩⟩

theorem seed {a l : ℕ} (ha : a%16 = 8) (hd : l ∣ a/8) :
    257*((2^(8*l)+1)/257) = 2^(8*l)+1 ∧ ((2^(8*l)+1)/257) ∣ 2^a+1 := by
  obtain ⟨k,hk⟩ := hd
  have odd : Odd (l*k) := ⟨a/16,by omega⟩
  obtain ⟨ol,ok⟩ := Nat.odd_mul.mp odd
  have one : 257 ∣ 2^(8*l)+1 := by
    rw [show (257 : ℕ) = 2^8+1 by decide, pow_mul (2:ℕ) 8 l]
    simpa only [one_pow] using ol.nat_add_dvd_pow_add_pow (2^8) 1
  refine ⟨Nat.mul_div_cancel' one,(Nat.div_dvd_of_dvd one).trans ?_⟩
  have split : a = 8*l*k := by rw [mul_assoc]; omega
  rw [split, pow_mul (2:ℕ) (8*l) k]
  simpa only [one_pow] using ok.nat_add_dvd_pow_add_pow (2^(8*l)) 1

end Fibre257

namespace SingleStretch
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3 (unmarked_chain_length_bound)

def cutoff (H Z : ℕ) := H + ((2*H)^H*Z)*H+1

lemma single {H Z Y X w A B L : ℕ} {p v V : ℕ → ℕ}
    (hVstep : ∀ i < L, V (i+1) = V i + v i)
    (hprime : ∀ i ≤ L, (p i).Prime ∧ p i ≠ 2 ∧ ¬p i ∣ A)
    (hstep : ∀ i < L, p (i+1)+1 = 2^(v i)*p i ∧ 1 ≤ v i)
    (_hA : 0 < A) (bound : A ≤ H) (start : p 0 ≤ Z)
    (distant : (1+3*w)*H*Y < X)
    (long : cutoff H Z ≤ L) (low : p (cutoff H Z) ≤ Y)
    (miss : ¬ A ∣ B*2^(V L))
    (pos : B*2^(V L) < A*p L)
    (small : X*(A*p L-B*2^(V L)) ≤ (1+3*w)*(A*p L)) : False := by
  let K := cutoff H Z
  let Δ := fun i => A*p i - B*2^(V i)
  have back (i : ℕ) (hi : i < L) : B*2^(V (i+1)) < A*p (i+1) → B*2^(V i) < A*p i := by
    intro h
    rw [hVstep i hi,pow_add,← mul_assoc] at h
    by_contra! fail
    have h' := Nat.mul_le_mul_right (2^v i) fail
    rw [mul_assoc,mul_comm (p i),← (hstep i hi).1] at h'
    nlinarith only [h',h,_hA]
  have all (i : ℕ) (hi : i ≤ L) : B*2^(V i) < A*p i := by
    induction hi using Nat.decreasingInduction with
    | self => exact pos
    | of_succ i hi ih => exact back i hi ih
  have form (i : ℕ) (hi : i ≤ L) : A*p i = B*2^(V i) + Δ i :=
    (Nat.add_sub_of_le (all i hi).le).symm
  have dp (i : ℕ) (hi : i ≤ L) : 0 < Δ i := Nat.sub_pos_of_lt (all i hi)
  have recu (i : ℕ) (hi : i < L) : Δ (i+1) + A = 2^(v i)*Δ i := by
    have eq := form (i+1) hi
    rw [hVstep i hi,pow_add] at eq
    linear_combination (norm := ring) -eq + A * (hstep i hi).1 + 2^(v i) * form i hi.le
  have ne (i : ℕ) (hi : i ≤ L) : Δ i ≠ A := by
    intro e
    have h : A ∣ B*2^(V i) := by
      have d : A ∣ B*2^(V i)+Δ i := by rw [← form i hi];exact dvd_mul_right _ _
      exact (Nat.dvd_add_iff_left (show A ∣ Δ i by rw [e])).mpr d
    have mono : V i ≤ V L := by
      clear h e
      induction hi using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ j hj ih => rw [hVstep j hj] at ih;omega
    exact miss (h.trans (mul_dvd_mul (dvd_refl _) (pow_dvd_pow _ mono)))
  have narrow (i : ℕ) (hi : i ≤ K) : Δ i < A := by
    have il : i ≤ L := hi.trans long
    by_contra! ge
    have h := ne i il
    have big : ∀ j, i ≤ j → j ≤ L → p j + A*p i ≤ Δ j*p i := by
      intro j hij
      induction j,hij using Nat.le_induction with
      | base =>
        intro _
        have := Nat.mul_le_mul_right (p i) (show A+1 ≤ Δ i by omega)
        rwa [add_mul,one_mul,add_comm] at this
      | succ j ij ih =>
        intro jl
        have m := Nat.mul_le_mul_left (2^v j) (ih (by omega))
        have s := (hstep j jl).1
        rw [mul_add,← s,← mul_assoc _ (Δ j),← recu j jl,add_mul] at m
        have yy := Nat.mul_le_mul_right (A*p i) (Nat.pow_le_pow_right
          (by decide : 0 < 2) (hstep j jl).2)
        norm_num at yy
        omega
    have late : p L ≤ Δ L*p i := (Nat.le_add_right _ _).trans (big L il le_rfl)
    have peak : p i ≤ p K := by
      clear late big ge h il
      induction hi using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ j hj ih =>
        have s := hstep j (lt_of_lt_of_le hj long)
        have m := Nat.mul_le_mul_right (p j) (Nat.pow_le_pow_right (by decide : 0 < 2) s.2)
        have := (hprime j (by omega)).1.two_le
        norm_num at m
        omega
    apply distant.not_ge
    apply le_of_mul_le_mul_right _ (hprime L le_rfl).1.pos
    calc
      X*p L ≤ X*(Δ L*p i) := Nat.mul_le_mul_left _ late
      _ = X*Δ L*p i := by ring
      _ ≤ (1+3*w)*(A*p L)*Y := Nat.mul_le_mul small (peak.trans low)
      _ = (1+3*w)*A*Y*p L := by ring
      _ ≤ (1+3*w)*H*Y*p L := by gcongr
  have sizes (i : ℕ) (hi : i ≤ K) : p i ≤ (2*H)^i*Z := by
    induction i with
    | zero => simpa using start
    | succ i ih =>
      have il : i < L := lt_of_lt_of_le hi long
      have e := recu i il
      have m := Nat.le_mul_of_pos_right (2^v i) (dp i il.le)
      have := narrow (i+1) hi
      rw [pow_succ',mul_assoc]
      exact (Nat.le_succ _).trans ((hstep i il).1.le.trans
        (Nat.mul_le_mul (by omega) (ih (by omega))))
  have endbound := unmarked_chain_length_bound (C₀ := 1) (L := K)
    (fun i hi => hprime i (hi.trans long))
    (fun i hi => hstep i (lt_of_lt_of_le hi long))
    (fun i hi => hVstep i (lt_of_lt_of_le hi long))
    (fun i hi => by rw [mul_one];exact form i (hi.trans long))
    (fun i hi => dp i (hi.trans long)) (narrow K le_rfl)
  have kh : H < K := by unfold K cutoff;omega
  rcases endbound with h|⟨j,hj,r,hr,_,hh⟩
  · omega
  have pb := (sizes j (by omega)).trans (Nat.mul_le_mul_right Z
    (Nat.pow_le_pow_right (by omega : 0 < 2*H) (show j ≤ H by omega)))
  have m := Nat.mul_le_mul ((Nat.sub_le _ 1).trans pb) (show r ≤ H by omega)
  unfold K cutoff at hh
  omega

end SingleStretch

namespace SingleStretch
open Finset Classical DyadicRise

private theorem loss (S : Finset ℕ) (pr : ∀ p ∈ S, 0 < p) :
    (∏ p ∈ S, ((p:ℚ)+1)) ≤ (∏ p ∈ S, (p:ℚ)) +
      (∏ p ∈ S, ((p:ℚ)+1)) * ∑ p ∈ S, 1 / (p:ℚ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have u : (0:ℚ)<p := by exact_mod_cast pr p (mem_insert_self ..)
    have b := mul_le_mul_of_nonneg_left
      (ih (fun q hq => pr q (mem_insert_of_mem hq))) u.le
    rw [prod_insert hp,prod_insert hp,sum_insert hp]
    have c : (p:ℚ)*(1 / (p:ℚ)) = 1 := by field_simp
    have f : 0 ≤ (∏ p ∈ S, ((p:ℚ)+1)) * (1 / (p:ℚ)) := by positivity
    have g : 0 ≤ (∏ p ∈ S, ((p:ℚ)+1)) * ∑ q ∈ S, 1 / (q:ℚ) := by positivity
    nlinarith only [b,f,g,congrArg (fun z => (∏ p ∈ S, ((p:ℚ)+1))*z) c]

theorem weighted {S : Finset ℕ} {X w t c d : ℕ}
    (hx : 0 < X) (ht : X ≤ t) (hc : 0 < c) (pr : ∀ p ∈ S, Nat.Prime p)
    (count : (∑ p ∈ S, 1 / (p:ℚ)) ≤ 3*(w:ℚ)/X)
    (eqn : (t+1)*c*(∏ q ∈ S, (q+1)) = t*d*(∏ q ∈ S, q)) :
    c < d ∧ X*(d-c) ≤ (1+3*w)*d := by
  have cd : c < d := by
    by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left t bad)
      (show (∏ q ∈ S, q) ≤ ∏ q ∈ S, (q+1) from prod_le_prod' (fun q _ => Nat.le_succ q))
    have p : 0 < ∏ q ∈ S, (q+1) := prod_pos (fun q _ => Nat.succ_pos _)
    exact not_lt_of_ge (eqn.le.trans h)
      (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self t) hc) p)
  let N := ∏ p ∈ S, ((p:ℚ)+1)
  let P := ∏ p ∈ S, (p:ℚ)
  have n : 0 < N := by unfold N; positivity
  have x : (0:ℚ)<X := by exact_mod_cast hx
  have h : (X:ℚ) ≤ t := by exact_mod_cast ht
  have r : (c:ℚ)+((d-c:ℕ):ℚ) = d := by exact_mod_cast (Nat.add_sub_of_le cd.le)
  have e : ((t:ℚ)+1)*c*N = (t:ℚ)*d*P := by
    unfold N P
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_prod] using
      congrArg (Nat.cast : ℕ → ℚ) eqn
  have b : N ≤ P + N*(3*w/X) := by
    exact (loss S (fun q hq => (pr q hq).pos)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left count n.le) _)
  have g : N*X ≤ P*X+N*(3*w) := by
    field_simp at b
    nlinarith only [b]
  have result : (X:ℚ)*((d-c:ℕ):ℚ) ≤ (1+3*w)*d := by
    apply le_of_mul_le_mul_left _ (show (0:ℚ) < ((t:ℚ)+1)*N by positivity)
    have b₁ := mul_le_mul_of_nonneg_left g (show 0 ≤ (t:ℚ)*d by positivity)
    have b₂ := mul_le_mul_of_nonneg_left h (show 0 ≤ (d:ℚ)*N by positivity)
    have b₃ := mul_le_mul_of_nonneg_right r.le (show 0 ≤ ((t:ℚ)+1)*N*X by positivity)
    nlinarith only [b₁,b₂,b₃,congrArg (fun z => z*(X:ℚ)) e,
      show (0:ℚ) ≤ (w:ℚ)*d*N by positivity,show (0:ℚ) ≤ (d:ℚ)*N by positivity]
  exact ⟨cd,by exact_mod_cast result⟩

def Segment (S : Finset ℕ) (B X : ℕ) : Prop :=
  let Q := S.filter fun q => B < q ∧ q ≤ X
  Q = ∅ ∨ ∃ (L : ℕ) (p v : ℕ → ℕ), Q = (range (L+1)).image p ∧ StrictMono p ∧
    ∀ i < L, p (i+1)+1 = 2^(v i)*p i ∧ 1 ≤ v i

lemma telescoping {p v : ℕ → ℕ} {L : ℕ}
    (mono : StrictMono p) (step : ∀ i < L, p (i+1)+1 = 2^(v i)*p i ∧ 1 ≤ v i) :
    (∏ q ∈ (range (L+1)).image p, (q+1))*p L =
      (p 0+1)*2^(∑ i ∈ range L, v i)*(∏ q ∈ (range (L+1)).image p, q) := by
  rw [prod_image mono.injective.injOn,prod_image mono.injective.injOn]
  induction L with
  | zero => simp
  | succ L ih =>
    rw [prod_range_succ _ (L+1),prod_range_succ _ (L+1), sum_range_succ,pow_add,(step L (by omega)).1]
    linear_combination (norm := ring) 2^(v L)*p (L+1)* ih (fun i h => step i (by omega))

lemma short_tail {S U Q R : Finset ℕ} {B X E L : ℕ} {p v : ℕ → ℕ}
    (eq : S = (U ∪ Q) ∪ R) (no : Disjoint (U ∪ Q) R)
    (small : U.card ≤ B+1)
    (path : Q = ∅ ∨ Q = (range (L+1)).image p)
    (step : ∀ i < L, p (i+1)+1 = 2^(v i)*p i ∧ 1 ≤ v i)
    (hx : 0 < X) (high : ∀ q ∈ R, X < q)
    (pr : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2)
    (closed : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ S, q ∣ p+1 → q ∈ S)
    (owner : ∀ q ∈ S, ∀ p ∈ S, ∀ r ∈ S, q ∣ p+1 → q ∣ r+1 → p=r)
    (marks : (S.filter fun q => 257 ∣ q+1).card ≤ E) :
    (∑ q ∈ R, 1 / (q:ℚ)) ≤ 3*((E+(B+2)+2:ℕ):ℚ)/X := by
  have sq : Q ⊆ S := by rw [eq]; exact Subset.trans subset_union_right subset_union_left
  have sr : R ⊆ S := by rw [eq]; exact subset_union_right
  choose f hf using slot owner
  have few : R.filter (Paid R) ⊆ (S.filter fun q => 257 ∣ q+1) ∪ (insert (p L) U).image f := by
    intro q hq
    obtain ⟨hr,hl,np⟩ := mem_filter.mp hq
    have hq := sr hr
    by_cases mark : 257 ∣ q+1
    · exact mem_union_left _ (mem_filter.mpr ⟨hq,mark⟩)
    apply mem_union_right
    by_contra out
    apply np
    refine leaf closed hq ?_ mark
    intro r h d
    have n : r ∉ insert (p L) U := fun u => out (mem_image.mpr ⟨r,u,(hf r q hq h d).symm⟩)
    have qr : r ∈ Q := by
      have u : r ∉ U := fun h => n (mem_insert_of_mem h)
      have nr : r ∉ R := fun x => hl r x d
      simpa [eq,u,nr] using h
    rcases path with empty|path
    · rw [empty] at qr;exact notMem_empty _ qr
    rw [path] at qr
    obtain ⟨i,ri,rfl⟩ := mem_image.mp qr
    have il : i < L := by
      have ii := mem_range.mp ri
      have neq : i ≠ L := fun e => n (by simp [e])
      omega
    have next : p (i+1) ∈ Q := by rw [path];exact mem_image_of_mem _ (mem_range.mpr (by omega))
    have same := owner _ h q hq _ (sq next) d (by rw [(step i il).1];exact dvd_mul_left _ _)
    exact (disjoint_left.mp no (mem_union_right _ next) (same ▸ hr))
  have cnt : (R.filter (Paid R)).card ≤ E+(B+2) :=
    (card_le_card few).trans ((card_union_le _ _).trans (Nat.add_le_add marks
      (card_image_le.trans ((card_insert_le _ _).trans (by omega)))))
  exact mass hx (fun p hp => (pr p (sr hp)).1) high
    (fun p hp => (pr p (sr hp)).2)
    (fun q hq x hx y hy => owner q (sr hq) x (sr hx) y (sr hy)) cnt

lemma gap {t A b z : ℕ} {R : Finset ℕ}
    (ha : 0 < A) (seed : 257 ∣ t+1)
    (eq : (t+1)*b*(∏ q ∈ R,(q+1)) = t*(A*z)*(∏ q ∈ R,q))
    (hz : z.Prime ∧ z ≠ 257) (pr : ∀ p ∈ R, p.Prime ∧ p ≠ 257) : ¬ A ∣ b := by
  rintro ⟨k,rfl⟩
  have lifted : (t+1)*k*(∏ q ∈ R,(q+1)) = t*z*(∏ q ∈ R,q) := by
    apply Nat.eq_of_mul_eq_mul_left ha
    linear_combination (norm := ring) eq
  have div : 257 ∣ t*z*(∏ q ∈ R,q) := by
    rw [← lifted]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left seed _) _
  have hp : Nat.Prime 257 := by norm_num
  rw [hp.dvd_mul,hp.dvd_mul,hp.prime.dvd_finsetProd_iff] at div
  rcases div with (a|a)|⟨r,hr,hd⟩
  · omega
  · exact hz.2 ((Nat.prime_dvd_prime_iff_eq hp hz.1).mp a).symm
  · exact (pr r hr).2 ((Nat.prime_dvd_prime_iff_eq hp (pr r hr).1).mp hd).symm

end SingleStretch

namespace SingleStretch
open Finset Classical

/-- Some further prime is forced at a bounded height by the weighted
gap estimate applied to the entire remaining tail. -/
private lemma dense (E k : ℕ) :
    ∃ X : ℕ, ∀ (t C : ℕ) (S : Finset ℕ), X ≤ t → 0 < C →
      (∀ p ∈ S, Nat.Prime p ∧ p ≠ 2) →
      (∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ S, q ∣ p+1 → q ∈ S) →
      (∀ q ∈ S, ∀ p ∈ S, ∀ r ∈ S, q ∣ p+1 → q ∣ r+1 → p=r) →
      (S.filter fun q => 257 ∣ q+1).card ≤ E →
      (t+1)*C*(∏ p ∈ S, (p+1)) = t*257^(E+1)*(∏ p ∈ S, p) →
      k ≤ (S.filter fun q => q ≤ X).card := by
  induction k with
  | zero => exact ⟨0,fun _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨B,start⟩ := ih
    let w := E+(B+2)+2
    let D := 257^(E+1)
    let X := B+(1+3*w)*(D*(B+1)^(B+1))+1
    have bx : B < X := by unfold X;omega
    refine ⟨X,?_⟩
    intro t C S ht hc pr cl own mark eq
    by_contra! short
    let U := S.filter fun q => q ≤ B
    let R := S \ U
    have first := start t C S (by omega) hc pr cl own mark eq
    have same : U = S.filter (fun q => q ≤ X) := eq_of_subset_of_card_le
      (fun q h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans bx.le⟩)
      (by unfold U;omega)
    have us : U.card ≤ B+1 := by
      rw [← card_range (B+1)]
      exact card_le_card fun q h => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
    have sub : U ⊆ S := filter_subset _ _
    have high (q : ℕ) (h : q ∈ R) : X < q := by
      obtain ⟨sq,out⟩ := mem_sdiff.mp h
      rw [same] at out
      exact not_le.mp fun le => out (mem_filter.mpr ⟨sq,le⟩)
    have union : S = (U ∪ ∅) ∪ R := by rw [union_empty,union_sdiff_of_subset sub]
    have dis : Disjoint (U ∪ ∅) R := by rw [union_empty];exact disjoint_sdiff
    have hx : 0 < X := by omega
    have cost := short_tail (p := fun _ => 0) (v := fun _ => 1) (L := 0)
      union dis us (Or.inl rfl) (fun i hi => by omega) hx high pr cl own mark
    have tail : (t+1)*(C*∏ p ∈ U, (p+1))*(∏ p ∈ R, (p+1)) =
        t*(D*∏ p ∈ U, p)*(∏ p ∈ R, p) := by
      rw [← prod_sdiff sub (f := fun q => q+1), ← prod_sdiff sub (f := fun q => q)] at eq
      unfold D R
      linear_combination (norm := ring) eq
    have h := weighted hx ht (Nat.mul_pos hc (prod_pos (fun q _ => Nat.succ_pos q)))
      (fun p hp => (pr p (mem_sdiff.mp hp).1).1) cost tail
    have u : (∏ p ∈ U,p) ≤ (B+1)^(B+1) := by
      refine le_trans ?_ (Nat.pow_le_pow_right (Nat.succ_pos B) us)
      rw [← prod_const]
      exact prod_le_prod' fun p hp => (mem_filter.mp hp).2.trans (Nat.le_succ _)
    have late := (Nat.le_mul_of_pos_right X (Nat.sub_pos_of_lt h.1)).trans h.2
    exact not_le_of_gt (show (1+3*w)*(D*(B+1)^(B+1)) < X by unfold X;omega)
      (late.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ u)))

lemma selected {S : Finset ℕ} {B X Z j L : ℕ} {p : ℕ → ℕ}
    (path : (S.filter fun q => B < q ∧ q ≤ X) = (range (L+1)).image p)
    (mono : StrictMono p) (zx : Z ≤ X)
    (many : B+1+(j+1) ≤ (S.filter fun q => q ≤ Z).card) : j ≤ L ∧ p j ≤ Z := by
  by_contra bad
  have inc : S.filter (fun q => q ≤ Z) ⊆ range (B+1) ∪ (range j).image p := by
    intro q hq
    obtain ⟨sq,qz⟩ := mem_filter.mp hq
    by_cases h : q ≤ B
    · exact mem_union_left _ (mem_range.mpr (by omega))
    have hq' : q ∈ S.filter (fun q => B < q ∧ q ≤ X) :=
      mem_filter.mpr ⟨sq,by omega,by omega⟩
    rw [path] at hq'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq'
    have ij : i < j := by
      by_contra! ji
      exact bad ⟨by have := mem_range.mp hi;omega,(mono.monotone ji).trans qz⟩
    exact mem_union_right _ (mem_image_of_mem _ (mem_range.mpr ij))
  have cnt := (card_le_card inc).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_range _).le (card_image_le.trans (card_range _).le)))
  omega

theorem interrupt (B E : ℕ) :
    ∃ X : ℕ, ∀ (t C : ℕ) (S : Finset ℕ), X ≤ t → 0 < C → 257 ∣ t+1 →
      (∀ p ∈ S, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 257) →
      (∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ S, q ∣ p+1 → q ∈ S) →
      (∀ q ∈ S, ∀ p ∈ S, ∀ r ∈ S, q ∣ p+1 → q ∣ r+1 → p=r) →
      (S.filter fun q => 257 ∣ q+1).card ≤ E →
      (t+1)*C*(∏ p ∈ S, (p+1)) = t*257^(E+1)*(∏ p ∈ S, p) →
      ¬ Segment S B X := by
  let D := 257^(E+1)
  let H := D*(B+1)^(B+1)
  obtain ⟨Z,small⟩ := dense E (B+1+(0+1))
  let K := cutoff H Z
  obtain ⟨Y,big⟩ := dense E (B+1+(K+1))
  let w := E+(B+2)+2
  let X := (1+3*w)*H*Y+Y+Z+B+1
  have lx : (1+3*w)*H*Y < X := by unfold X;omega
  have bx : B ≤ X := by unfold X;omega
  have yx : Y ≤ X := by unfold X;omega
  have zx : Z ≤ X := by unfold X;omega
  refine ⟨X,?_⟩
  intro t C S ht hc seed pr closed own mark bal line
  have pr' : ∀ q ∈ S, q.Prime ∧ q ≠ 2 := fun q h => ⟨(pr q h).1,(pr q h).2.1⟩
  have many := big _ _ S (yx.trans ht) hc pr' closed own mark bal
  have one := small _ _ S (zx.trans ht) hc pr' closed own mark bal
  let U := S.filter fun q => q ≤ B
  let Q := S.filter fun q => B < q ∧ q ≤ X
  let R := S.filter fun q => X < q
  have subU : U ⊆ S := filter_subset _ _
  have subQ : Q ⊆ S := filter_subset _ _
  have subR : R ⊆ S := filter_subset _ _
  have us : U.card ≤ B+1 := by
    rw [← card_range (B+1)]
    exact card_le_card fun p h => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
  rcases line with empty|⟨L,p,v,path,mono,step⟩
  · have no : S.filter (fun q => q ≤ Z) ⊆ U := by
      intro q h
      obtain ⟨hq,le⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨hq,?_⟩
      by_contra! high
      have mem : q ∈ Q := mem_filter.mpr ⟨hq,high,le.trans zx⟩
      rw [show Q=∅ from empty] at mem
      exact notMem_empty _ mem
    have := one.trans ((card_le_card no).trans us)
    omega
  obtain ⟨len,low⟩ := selected path mono yx many
  have first := (selected path mono zx one).2
  have union : S = (U ∪ Q) ∪ R := by
    ext p
    by_cases h : p ∈ S
    · simp [U,Q,R,h]; omega
    · simp [U,Q,R,h]
  have dis : Disjoint (U ∪ Q) R := by
    apply disjoint_left.mpr
    intro p h h'
    simp only [mem_union,mem_filter,U,Q,R] at h h'
    omega
  have dq : Disjoint U Q := by
    apply disjoint_left.mpr
    intro p h h'
    exact (mem_filter.mp h').2.1.not_ge (mem_filter.mp h).2
  have high : ∀ q ∈ R, X < q := fun q h => (mem_filter.mp h).2
  have xp : 0 < X := by omega
  have cost := short_tail union dis us (Or.inr path) step xp high pr' closed own mark
  have pi (i : ℕ) (hi : i ≤ L) : p i ∈ Q := by
    rw [show Q = _ from path]
    exact mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hi))
  let A := D*∏ q ∈ U,q
  let b := C*(∏ q ∈ U,(q+1))*(p 0+1)
  let V := fun i => ∑ j ∈ range i, v j
  have pp : 0 < ∏ q ∈ U,q := prod_pos (fun q h => (pr q (subU h)).1.pos)
  have dp : 0 < D := by unfold D;positivity
  have pa : 0 < A := Nat.mul_pos dp pp
  have pb : 0 < b := Nat.mul_pos (Nat.mul_pos hc (prod_pos fun _ _ => Nat.succ_pos _)) (Nat.succ_pos _)
  have ah : A ≤ H := by
    apply Nat.mul_le_mul_left D
    apply le_trans _ (Nat.pow_le_pow_right (Nat.succ_pos B) us)
    rw [← prod_const]
    exact prod_le_prod' fun q h => (mem_filter.mp h).2.trans (Nat.le_succ _)
  have trail : (t+1)*(b*2^(V L))*(∏ q ∈ R,(q+1)) = t*(A*p L)*(∏ q ∈ R,q) := by
    have prod := telescoping mono step
    rw [← path] at prod
    change (∏ q ∈ Q, (q+1))*p L = (p 0+1)*2^(V L)*(∏ q ∈ Q,q) at prod
    change (t+1)*C*(∏ q ∈ S, (q+1)) = t*D*(∏ q ∈ S,q) at bal
    rw [union,prod_union dis,prod_union dis,prod_union dq,prod_union dq] at bal
    apply Nat.eq_of_mul_eq_mul_right (prod_pos (s:=Q) (f:=fun q => q)
      (fun q h => (pr q (subQ h)).1.pos))
    unfold A b
    linear_combination (norm := ring) p L * bal -
      (t+1)*C*(∏ q ∈ U,(q+1))*(∏ q ∈ R,(q+1))*prod
  have ok (i : ℕ) (hi : i ≤ L) : (p i).Prime ∧ p i ≠ 2 ∧ ¬p i ∣ A := by
    obtain ⟨hp,htwo,hne⟩ := pr (p i) (subQ (pi i hi))
    refine ⟨hp,htwo,?_⟩
    unfold A D
    rw [hp.dvd_mul,hp.prime.dvd_finsetProd_iff]
    rintro (hd|⟨q,hq,d⟩)
    · exact hne ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 257)).mp
        (hp.dvd_of_dvd_pow hd))
    have e := (Nat.prime_dvd_prime_iff_eq hp (pr q (subU hq)).1).mp d
    exact disjoint_left.mp dq hq (e ▸ pi i hi)
  have last := pr _ (subQ (pi L le_rfl))
  have miss := gap pa seed trail ⟨last.1,last.2.2⟩
    (fun q h => ⟨(pr q (subR h)).1,(pr q (subR h)).2.2⟩)
  have result := weighted xp ht (Nat.mul_pos pb (by positivity : 0 < 2^(V L)))
    (fun q h => (pr q (subR h)).1) cost trail
  exact single (V:=V) (fun i _ => sum_range_succ v i)
    ok step pa ah first lx len low miss result.1 result.2

end SingleStretch

namespace SingleStretch
open Finset Classical DyadicRise

def Thread (C : Finset ℕ) := ∀ M Y : ℕ, Segment C M Y

lemma adjacent {C : Finset ℕ} (hC : Thread C) {p q : ℕ}
    (hp : p ∈ C) (hq : q ∈ C) (pp : 0 < p) (lt : p < q) :
    (∃ r ∈ C, p ∣ r+1) ∧ (∃ r ∈ C, r ∣ q+1) := by
  let Q := C.filter fun r => 0 < r ∧ r ≤ q
  have sub : Q ⊆ C := filter_subset _ _
  have pm : p ∈ Q := mem_filter.mpr ⟨hp,pp,lt.le⟩
  have qm : q ∈ Q := mem_filter.mpr ⟨hq,by omega,le_rfl⟩
  rcases hC 0 q with empty|⟨L,s,v,eq,mono,step⟩
  · rw [show Q=∅ from empty] at pm
    exact (notMem_empty _ pm).elim
  have path : Q = (range (L+1)).image s := eq
  rw [path] at pm qm
  obtain ⟨i,hi,rfl⟩ := mem_image.mp pm
  obtain ⟨j,hj,rfl⟩ := mem_image.mp qm
  have ij := mono.lt_iff_lt.mp lt
  have jl := mem_range.mp hj
  have mem (k : ℕ) (hk : k ≤ L) : s k ∈ C := by
    apply sub
    rw [path]
    exact mem_image_of_mem _ (mem_range.mpr (by omega))
  refine ⟨⟨s (i+1),mem _ (by omega),?_⟩,⟨s (j-1),mem _ (by omega),?_⟩⟩
  · rw [(step i (by omega)).1];exact dvd_mul_left _ _
  · have e := (step (j-1) (by omega)).1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at e
    rw [e];exact dvd_mul_left _ _

theorem bounded (B : ℕ) :
    ∃ N : ℕ, B ≤ N ∧ ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q ≠ 2) →
      (∀ q ∈ S, B < q → ∃ p ∈ S, Step score code p q) → ∀ q ∈ S, q ≤ N := by
  let L := (range (B+1)).sup score
  obtain ⟨N,h⟩ := ranked score code L B
  refine ⟨B+N,by omega,?_⟩
  intro S pr next
  have rank (q : ℕ) : q ∈ S → score q ≤ L := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro hq
      by_cases a : q ≤ B
      · exact Finset.le_sup (f:=score) (mem_range.mpr (Nat.lt_succ_of_le a))
      obtain ⟨p,hp,st⟩ := next q hq (by omega)
      exact st.2.2.1.trans (ih p st.1 hp)
  exact fun q hq => (h S pr rank next q hq).trans (Nat.le_add_left _ _)

def Source (S : Finset ℕ) (q : ℕ) : Prop := ¬ ∃ p ∈ S, Step score code p q ∧ p ∣ q+1

theorem escape (E B : ℕ) :
    ∃ X : ℕ, B < X ∧ ∀ (t C : ℕ) (S : Finset ℕ), X ≤ t → 0 < C → 257 ∣ t+1 →
      (∀ p ∈ S, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 257) →
      (∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ S, q ∣ p+1 → q ∈ S) →
      (∀ q ∈ S, ∀ p ∈ S, ∀ r ∈ S, q ∣ p+1 → q ∣ r+1 → p=r) →
      (S.filter fun q => 257 ∣ q+1).card ≤ E →
      (t+1)*C*(∏ p ∈ S, (p+1)) = t*257^(E+1)*(∏ p ∈ S, p) →
      ∀ F ⊆ S, Thread F → ∃ q ∈ S, q ∉ F ∧ B < q ∧ q ≤ X ∧ Source S q := by
  obtain ⟨M,bm,small⟩ := bounded B
  obtain ⟨Y,stop⟩ := interrupt M E
  obtain ⟨N,_,again⟩ := bounded (B+Y)
  obtain ⟨Z,last⟩ := interrupt N E
  let X := B+Y+Z+1
  have yx : Y ≤ X := by unfold X;omega
  have zx : Z ≤ X := by unfold X;omega
  refine ⟨X,by unfold X;omega,?_⟩
  intro t C S ht hc seed pr cl own mark eq F sub thread
  have hp (p : ℕ) (sp : p ∈ S) : p.Prime ∧ p ≠ 2 := ⟨(pr p sp).1,(pr p sp).2.1⟩
  by_contra! stuck
  have next (q : ℕ) (sq : q ∈ S) (nf : q ∉ F) (bq : B < q) (qx : q ≤ X) :
      ∃ p ∈ S, Step score code p q ∧ p ∣ q+1 := not_not.mp (stuck q sq nf bq qx)
  have top : ∃ z ∈ F, Y < z := by
    by_contra! no
    let U := S.filter fun q => q ≤ Z
    have h : ∀ q ∈ U, B+Y < q → ∃ p ∈ U, Step score code p q := by
      intro q hq high
      obtain ⟨sq,qz⟩ := mem_filter.mp hq
      obtain ⟨p,sp,st,_⟩ := next q sq (fun f => by have := no q f;omega) (by omega) (by omega)
      exact ⟨p,mem_filter.mpr ⟨sp,st.1.le.trans qz⟩,st⟩
    have low := again U (fun q hq => hp q (mem_filter.mp hq).1) h
    apply last t C S (zx.trans ht) hc seed pr cl own mark eq
    left
    apply filter_eq_empty_iff.mpr
    rintro q hq ⟨nq,qz⟩
    exact nq.not_ge (low q (mem_filter.mpr ⟨hq,qz⟩))
  obtain ⟨z,hz,yz⟩ := top
  let U := S.filter fun q => q ≤ Y ∧ q ∉ F
  have h : ∀ q ∈ U, B < q → ∃ p ∈ U, Step score code p q := by
    intro q hq high
    obtain ⟨sq,qy,nf⟩ := mem_filter.mp hq
    obtain ⟨p,sp,st,d⟩ := next q sq nf high (by omega)
    have pq := st.1
    refine ⟨p,mem_filter.mpr ⟨sp,by omega,?_⟩,st⟩
    intro pf
    obtain ⟨r,rf,rd⟩ := (adjacent thread pf hz (pr p sp).1.pos (by omega)).1
    exact nf ((own p sp q sq r (sub rf) d rd).symm ▸ rf)
  have low := small U (fun q hq => hp q (mem_filter.mp hq).1) h
  have same : S.filter (fun q => M < q ∧ q ≤ Y) = F.filter (fun q => M < q ∧ q ≤ Y) := by
    ext q
    simp only [mem_filter]
    refine ⟨fun a => ⟨?_,a.2⟩,fun a => ⟨sub a.1,a.2⟩⟩
    by_contra out
    exact a.2.1.not_ge (low q (mem_filter.mpr ⟨a.1,a.2.2,out⟩))
  have yes := thread M Y
  unfold Segment at yes
  rw [← same] at yes
  exact stop t C S (yx.trans ht) hc seed pr cl own mark eq yes

end SingleStretch

namespace SingleStretch
open DyadicRise
open Finset Classical

lemma offCount {U F : Finset ℕ} {E W : ℕ}
    (thread : Thread F) (fp : ∀ p ∈ F, p.Prime ∧ p ≠ 2)
    (pr : ∀ p ∈ U, p.Prime ∧ p ≠ 2)
    (closed : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ U, q ∣ p+1 → q ∈ U)
    (owner : ∀ q ∈ U, ∀ p ∈ U, ∀ r ∈ U, q ∣ p+1 → q ∣ r+1 → p=r)
    (marked : (U.filter fun p => 257 ∣ p+1).card ≤ E)
    (bases : (U.filter fun p => ¬ ∃ q ∈ U, ∃ v ≥ 1, p + 1 = 2 ^ v * q).card +
      (U.filter fun q => ∀ p ∈ U, ¬ q ∣ p + 1).card ≤
      2 * (U.filter fun p => ∀ q ∈ U, ¬ q ∣ p + 1).card +
      (U.filter fun p => 257 ∣ p + 1).card)
    (bad : (U.filter Bad).card ≤ E+3)
    (cap : ((U.filter (Event U)) \ F).card ≤ W) :
    ((U.filter (Source U)) \ F).card ≤ 3*W + 4*E + 42 := by
  let A := U.filter fun p => ¬ ∃ q ∈ U, ∃ v ≥ 1, p+1=2^v*q
  let L := U.filter fun p => ∀ q ∈ U, ¬q ∣ p+1
  let M := U.filter fun p => 257 ∣ p+1
  let Wt := U.filter (Event U) \ F
  let MF := F.filter Mersenne
  have unique (p : ℕ) (hp : p ∈ MF) (q : ℕ) (hq : q ∈ MF) : ¬ p < q := by
    intro lt
    obtain ⟨pf,_⟩ := mem_filter.mp hp
    obtain ⟨qf,k,form⟩ := mem_filter.mp hq
    obtain ⟨r,rf,hd⟩ := (adjacent thread pf qf (fp p pf).1.pos lt).2
    rw [form] at hd
    exact (fp r rf).2 ((Nat.prime_dvd_prime_iff_eq (fp r rf).1 Nat.prime_two).mp
      ((fp r rf).1.dvd_of_dvd_pow hd))
  have mf : MF.card ≤ 1 := card_le_one.mpr (fun p hp q hq => by
    have h := unique p hp q hq
    have h' := unique q hq p hp
    omega)
  have leaves : L ⊆ range 16 ∪ (M ∪ (Wt ∪ MF)) := by
    intro p hp
    obtain ⟨hu,nd⟩ := mem_filter.mp hp
    by_cases h : 257 ∣ p+1
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hu,h⟩))
    obtain ⟨k,hk⟩ := leaf closed hu nd h
    by_cases hi : 5 ≤ k
    · refine mem_union_right _ (mem_union_right _ ?_)
      by_cases f : p ∈ F
      · exact mem_union_right _ (mem_filter.mpr ⟨f,k,hk⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hu,k,hi,Or.inl hk⟩,f⟩)
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 4 by omega)
    norm_num at le
    exact mem_union_left _ (mem_range.mpr (by omega))
  obtain ⟨a,ha⟩ := slot owner 5
  obtain ⟨b,hb⟩ := slot owner a
  let Z : Finset ℕ := {5,a,b}
  have normal (p : ℕ) (hp : p ∈ U) (h5 : p ≠ 5) (hn : p ≠ a) : 1 ≤ p%5 ∧ p%5 ≤ 3 := by
    have h : ¬5 ∣ p := fun h => h5
      ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) (pr p hp).1).mp h).symm
    have h' : ¬5 ∣ p+1 := fun h => hn (ha p hp
      (closed 5 (by decide) (by decide) (by decide) p hp h) h)
    omega
  have basic : U.filter (Source U) \ F ⊆ (A ∪ Wt) ∪ (U.filter Bad ∪ Z) := by
    intro q hq
    obtain ⟨h,f⟩ := mem_sdiff.mp hq
    obtain ⟨uq,anchor⟩ := mem_filter.mp h
    by_contra absent
    simp only [mem_union, not_or] at absent
    obtain ⟨⟨na,nw⟩,nb,nz⟩ := absent
    have g : ∃ p ∈ U, ∃ v ≥ 1, q+1=2^v*p := by_contra
      fun h => na (mem_filter.mpr ⟨uq,h⟩)
    obtain ⟨p,up,v,hv,e⟩ := g
    have dv : p ∣ q+1 := by rw [e]; exact dvd_mul_left _ _
    simp only [Z,mem_insert,mem_singleton,not_or] at nz
    have h5 : p ≠ 5 := by
      intro eq
      subst p
      exact nz.2.1 (ha q uq up dv)
    have hn : p ≠ a := by
      intro eq
      subst p
      exact nz.2.2 (hb q uq up dv)
    apply anchor
    refine ⟨p,up,shape (pr p up) hv e (fun h => nb (mem_filter.mpr ⟨uq,h⟩))
      (normal p up h5 hn) (normal q uq nz.1 nz.2.1) ?_,dv⟩
    intro high
    exact le_of_not_gt (fun h => nw (mem_sdiff.mpr ⟨mem_filter.mpr ⟨uq,v,high,Or.inr ⟨p,up,e,h⟩⟩,f⟩))
  have z : Z.card ≤ 3 := by
    unfold Z
    exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)))
  have la := (card_le_card leaves).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_range _).le ((card_union_le M (Wt ∪ MF)).trans
      (Nat.add_le_add_left (card_union_le Wt MF) _))))
  have c := (card_le_card basic).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le A Wt) (card_union_le (U.filter Bad) Z)))
  change A.card + _ ≤ 2*L.card + M.card at bases
  change M.card ≤ E at marked
  change Wt.card ≤ W at cap
  omega

lemma abundance (E k : ℕ) :
    ∃ X : ℕ, ∀ (t C : ℕ) (S : Finset ℕ), X ≤ t → 0 < C → 257 ∣ t+1 →
      (∀ p ∈ S, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 257) →
      (∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ S, q ∣ p+1 → q ∈ S) →
      (∀ q ∈ S, ∀ p ∈ S, ∀ r ∈ S, q ∣ p+1 → q ∣ r+1 → p=r) →
      (S.filter fun q => 257 ∣ q+1).card ≤ E →
      (t+1)*C*(∏ p ∈ S, (p+1)) = t*257^(E+1)*(∏ p ∈ S, p) →
      ∀ F ⊆ S, Thread F →
      k ≤ ((S.filter fun q => q ≤ X ∧ Source S q) \ F).card := by
  induction k with
  | zero => exact ⟨0,fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨B,prior⟩ := ih
    obtain ⟨X,bx,one⟩ := escape E B
    refine ⟨X,?_⟩
    intro t C S ht hc div pr cl own mark eq F sub thread
    have many := prior t C S (by omega) hc div pr cl own mark eq F sub thread
    obtain ⟨q,sq,nf,bq,qx,source⟩ := one t C S ht hc div pr cl own mark eq F sub thread
    have more : (S.filter (fun p => p ≤ B ∧ Source S p)) \ F ⊂
        (S.filter (fun p => p ≤ X ∧ Source S p)) \ F := by
      refine ⟨?_,?_⟩
      · intro p hp
        obtain ⟨h,f⟩ := mem_sdiff.mp hp
        obtain ⟨sp,pb,src⟩ := mem_filter.mp h
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨sp,by omega,src⟩,f⟩
      · intro le
        exact bq.not_ge (mem_filter.mp (mem_sdiff.mp
          (le (mem_sdiff.mpr ⟨mem_filter.mpr ⟨sq,qx,source⟩,nf⟩))).1).2.1
    exact (Nat.succ_le_of_lt (lt_of_le_of_lt many (card_lt_card more)))

end SingleStretch

open SingleStretch Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3
  (supply_local generalized_chain_base_count wide_count_odd)

theorem singlePath : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1_H2_R1.H1 := by
  classical
  intro E W
  let k := 3*W + 4*E + 42
  obtain ⟨X,force⟩ := abundance E (k+1)
  refine ⟨X,?_⟩
  intro a e l ha he hl large P hP bal
  let F := (2^(8*l)+1)/257
  let T := P.filter fun p => ∃ r ∈ P, r ∣ F ∧
    Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x+1) r p
  let U := T.filter fun q => q ≤ X
  change ∀ J ⊆ T, Thread J → W < ((T.filter fun q => q ≤ X ∧ DyadicRise.Event T q) \ J).card
  intro J sj thread
  by_contra! few
  obtain ⟨supply,owner,square⟩ := supply_local hP bal
  obtain ⟨origin,closure⟩ := Fibre257.forest (F:=F) (P:=P) T rfl
  have sub : T ⊆ P := filter_subset _ _
  have subU : U ⊆ T := filter_subset _ _
  have pr : ∀ p ∈ T, Nat.Prime p ∧ p ≠ 2 := fun p hp =>
    ⟨(hP p (sub hp)).1,(hP p (sub hp)).2.1⟩
  have closed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ T, q ∣ p+1 → q ∈ T :=
    fun q hq h2 h257 p hp hd =>
      closure q (supply q hq h2 h257 p (sub hp) hd) (Or.inr ⟨p,hp,hd⟩)
  obtain ⟨seed,dv⟩ := Fibre257.seed ha hl
  obtain ⟨C,hC,eqn⟩ := Fibre257.balance (fun p hp => (hP p hp).1) sub bal he
    seed dv origin closure
  have high : X ≤ 2^(8*l) := le_trans (by omega : X ≤ 8*l) (8*l).lt_two_pow_self.le
  have many := force _ C T high hC ⟨F,seed.symm⟩ (fun p hp => hP p (sub hp)) closed
    (fun q hq p hp r hr => owner q (sub hq) p (sub hp) r (sub hr))
    ((Fibre257.mark_count hP sub bal).trans he) eqn J sj thread
  have pu := subU.trans sub
  have prU : ∀ p ∈ U, p.Prime ∧ p ≠ 2 := fun p hp => pr p (subU hp)
  have owns : ∀ q ∈ U, ∀ p ∈ U, ∀ r ∈ U, q ∣ p+1 → q ∣ r+1 → p=r :=
    fun q hq p hp r hr => owner q (pu hq) p (pu hp) r (pu hr)
  have cls : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ U, q ∣ p+1 → q ∈ U := by
    intro q hq h2 h257 p hp hd
    have le := Nat.le_of_dvd (Nat.succ_pos _) hd
    obtain ⟨i,hi⟩ := hq.odd_of_ne_two h2
    obtain ⟨j,hj⟩ := (prU p hp).1.odd_of_ne_two (prU p hp).2
    exact mem_filter.mpr ⟨closed q hq h2 h257 p (subU hp) hd,
      (show q ≤ p by omega).trans (mem_filter.mp hp).2⟩
  have bases := generalized_chain_base_count prU cls owns
    (fun q hq h2 h257 p hp => square q hq h2 h257 p (pu hp))
  have bad : (U.filter DyadicRise.Bad).card ≤ E+3 := by
    let A := U.filter DyadicRise.Bad
    have sa : A ⊆ P := (filter_subset _ _).trans pu
    have wid := wide_count_odd hP bal sa
    have all : A.filter (fun q => 4 ∣ q+1) = A :=
      filter_eq_self.mpr (fun q hq => (mem_filter.mp hq).2.1)
    have none : A.filter (fun p => p%24 = 7 ∧ ¬257 ∣ p+1 ∧ Odd ((p+1).factorization 2)) = ∅ :=
      filter_eq_empty_iff.mpr (fun q hq h => (mem_filter.mp hq).2.2 h.2.2)
    rw [all,none,card_empty,zero_add] at wid
    exact wid.trans (Nat.add_le_add_right ((Fibre257.mark_count hP sa bal).trans he) 3)
  have localCap : ((U.filter (DyadicRise.Event U)) \ J).card ≤ W := by
    refine (card_le_card ?_).trans few
    intro q hq
    obtain ⟨h,nf⟩ := mem_sdiff.mp hq
    obtain ⟨hu,v,hv,edge⟩ := mem_filter.mp h
    refine mem_sdiff.mpr ⟨?_,nf⟩
    refine mem_filter.mpr ⟨subU hu,(mem_filter.mp hu).2,v,hv,?_⟩
    rcases edge with u|⟨p,hp,h,r⟩
    · exact Or.inl u
    · exact Or.inr ⟨p,subU hp,h,r⟩
  have bound := offCount thread (fun p h => pr p (sj h)) prU cls owns ((Fibre257.mark_count hP pu bal).trans he)
    bases bad localCap
  have inc : (T.filter fun p => p ≤ X ∧ Source T p) \ J ⊆
      (U.filter (Source U)) \ J := by
    intro q hq
    obtain ⟨h,nf⟩ := mem_sdiff.mp hq
    obtain ⟨t,small,n⟩ := mem_filter.mp h
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨t,small⟩,?_⟩,nf⟩
    rintro ⟨p,hp,e⟩
    exact n ⟨p,subU hp,e⟩
  exact Nat.not_succ_le_self k (many.trans ((card_le_card inc).trans bound))

namespace Orbit257
open Finset Classical

noncomputable def fibre (P : Finset ℕ) (l : ℕ) :=
  P.filter fun p => ∃ r ∈ P, r ∣ (2^(8*l)+1)/257 ∧
    Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x+1) r p

noncomputable def points (T J : Finset ℕ) :=
  (T.filter (DyadicRise.Event T)) \ J

lemma cut_points (T J : Finset ℕ) (X : ℕ) :
    cut (points T J) X = (T.filter fun q => q ≤ X ∧ DyadicRise.Event T q) \ J := by
  ext q
  simp only [cut,points,mem_filter,mem_sdiff]
  tauto

def allowed (E l : ℕ) (S : Finset ℕ) : Prop :=
  ∃ (a e : ℕ) (P J : Finset ℕ), a % 16 = 8 ∧ e ≤ E ∧ l ∣ a/8 ∧
    (∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 257) ∧
    (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*257^e*(∏ p ∈ P,p) ∧
    J ⊆ fibre P l ∧ SingleStretch.Thread J ∧ S = points (fibre P l) J

lemma allowed_pr (E l : ℕ) (S : Finset ℕ) (h : allowed E l S) :
    ∀ q ∈ S, Nat.Prime q ∧ q ≠ 2 := by
  obtain ⟨a,e,P,J,_,_,_,pr,_,_,_,rfl⟩ := h
  intro q hq
  have hp := pr q (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hq).1).1).1
  exact ⟨hp.1,hp.2.1⟩

lemma allowed_many (E W : ℕ) :
    ∃ X : ℕ, ∀ l S, X < l → allowed E l S → W < (cut S X).card := by
  obtain ⟨X,many⟩ := singlePath E W
  refine ⟨X,fun l S large h => ?_⟩
  obtain ⟨a,e,P,J,ha,he,hl,pr,bal,sj,path,rfl⟩ := h
  rw [cut_points]
  exact many a e l ha he hl large P pr bal J sj path

end Orbit257

open Orbit257 in
set_option maxHeartbeats 900000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1_H2_R1_H2_R1.H1 := by
  classical
  intro E K W
  obtain ⟨X,force⟩ := rich K (allowed E) (allowed_pr E) (allowed_many E) W
  refine ⟨X,?_⟩
  intro a e l ha he hl large P pr bal F T U J sj path c f A B R
  have ok : allowed E l (points (fibre P l) J) :=
    ⟨a,e,P,J,ha,he,hl,pr,bal,sj,path,rfl⟩
  have count := force l _ large ok c f A B
  rw [cut_points] at count
  refine lt_of_lt_of_le count (Finset.card_le_card ?_)
  intro q hq
  obtain ⟨mem,miss⟩ := Finset.mem_filter.mp hq
  refine Finset.mem_filter.mpr ⟨mem,?_⟩
  rintro ⟨p,hp,edge⟩
  exact miss ⟨p,hp,edge⟩
