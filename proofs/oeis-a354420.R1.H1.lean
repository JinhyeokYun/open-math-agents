import OMAReductions.R_oeis_a354420_R1
import Mathlib

/-!
# A354420 has a two-sided recurrence criterion for each parity

Scott R. Shannon (May 2022), https://oeis.org/A354420.
Formal statement by Sudharsan Rajendiran. See @csjune's note of
2026-12-06 for parity, extendibility and the missing-power bit
condition, and @perturbedmuffin on the Yellowstone precedent
(Applegate et al., https://arxiv.org/abs/1501.01669, section 2).

First extend any admissible prefix by adding a large shifted
multiple of both previous values. Thus any fixed term eligible
arbitrarily late must occur. Recurrence of a single divisor or
bit forces a whole class. To reach an arbitrary target, lift its
low bits together with its odd part by CRT into that class. In the
other direction prescribe a long mask of ones and divisibility
by the odd part of a factorial. Adjacency then clears the low
bits and the small odd prime factors of the successor at once.
-/

namespace BinaryWalk
open OMA.S_oeis_a354420

def Fits (a b c : ℕ) : Prop :=
  1 < c.gcd a ∧ c &&& a ≠ 0 ∧ c.gcd b = 1 ∧ c &&& b = 0

theorem mask {a b k : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) (x : ℕ) :
    (2 ^ k * x + a) &&& b = a &&& b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_two_pow_mul_add x ha]
  by_cases hi : i < k
  · rw [if_pos hi]
  · have hbi : b < 2 ^ i := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_lt_two_pow hbi]

def join (M a b : ℕ) : ℕ := 2 ^ (M+a+b) * (a*b) + a

theorem join_step (M a b : ℕ) (ha : 1 < a) (hb : 1 < b) (hg : a.gcd b = 1)
    (hm : a &&& b = 0) :
    M < join M a b ∧ b < join M a b ∧ Fits a b (join M a b) := by
  have h : M + a + b < 2 ^ (M + a + b) := Nat.lt_two_pow_self
  have h' : 2 ^ (M+a+b) ≤ 2 ^ (M+a+b) * (a*b) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  unfold join
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le ha (Nat.le_of_dvd (by positivity)
      (Nat.dvd_gcd (dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_refl _))
        (dvd_refl _)))
  · rw [mask (show a < 2 ^ (M+a+b) by omega) (by omega), Nat.and_self]
    omega
  · rw [← Nat.mul_assoc, Nat.gcd_mul_right_add_left, hg]
  · rw [mask (show a < 2 ^ (M+a+b) by omega) (by omega), hm]

def tail (f : ℕ → ℕ) (k M : ℕ) : ℕ → ℕ
  | 0 => f 0
  | 1 => f 1
  | i+2 => if i+2 ≤ k then f (i+2) else
      join M (tail f k M i) (tail f k M (i+1))

theorem tail_agrees {f : ℕ → ℕ} {k M i : ℕ} (hi : i ≤ k) : tail f k M i = f i := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | i+2 => rw [tail, if_pos hi]

theorem extend (f : ℕ → ℕ) (k : ℕ) (hk : 2 ≤ k)
    (hp : ∀ i ≤ k, 0 < f i) (hu : ∀ i j, i < j → j ≤ k → f i ≠ f j)
    (hf : ∀ j, 3 ≤ j → j ≤ k → Fits (f (j-2)) (f (j-1)) (f j))
    (ha : 1 < f (k-1)) (hb : 1 < f k)
    (hg : (f (k-1)).gcd (f k) = 1) (hm : f (k-1) &&& f k = 0) :
    ∃ t, IsValid t ∧ ∀ i ≤ k, t i = f i := by
  let M := (Finset.range (k+1)).sup f
  let t := tail f k M
  have ht (i) (hi : i ≤ k) : t i = f i := tail_agrees hi
  have hj (i : ℕ) (hi : k ≤ i) : t (i+1) = join M (t (i-1)) (t i) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    change tail f k M (j+2) = _
    rw [tail, if_neg (by omega)]
    rfl
  have pair (i : ℕ) (hi : k ≤ i) :
      1 < t (i-1) ∧ 1 < t i ∧ (t (i-1)).gcd (t i) = 1 ∧ t (i-1) &&& t i = 0 := by
    induction i, hi using Nat.le_induction with
    | base => rw [ht _ (by omega), ht _ (by omega)]; exact ⟨ha, hb, hg, hm⟩
    | succ j hj' ih =>
      obtain ⟨h1,h2,h3,h4⟩ := ih
      rw [Nat.add_sub_cancel, hj _ hj']
      obtain ⟨_, lt, _, _, gcd, mask⟩ := join_step M _ _ h1 h2 h3 h4
      rw [Nat.gcd_comm, Nat.and_comm]
      exact ⟨h2, h2.trans lt, gcd, mask⟩
  have step (i : ℕ) (hi : k ≤ i) :
      M < t (i+1) ∧ t i < t (i+1) ∧ Fits (t (i-1)) (t i) (t (i+1)) := by
    obtain ⟨h1,h2,h3,h4⟩ := pair _ hi
    rw [hj _ hi]
    exact join_step _ _ _ h1 h2 h3 h4
  have newer (i j : ℕ) (hk' : k < j) (hij : i < j) : t i < t j := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    by_cases hik : i ≤ k
    · rw [ht i hik]
      exact lt_of_le_of_lt (Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega)))
        (step j (by omega)).1
    have hij' : i ≤ j := by omega
    clear hij hk'
    induction j, hij' using Nat.le_induction with
    | base => exact (step _ (by omega)).2.1
    | succ j _ ih => exact ih.trans (step _ (by omega)).2.1
  have neq (i j : ℕ) (hij : i < j) : t i ≠ t j := by
    by_cases hj' : j ≤ k
    · rw [ht i (by omega), ht j hj']
      exact hu _ _ hij hj'
    exact (newer _ _ (by omega) hij).ne
  refine ⟨t, ⟨?_, ?_, ?_⟩, ht⟩
  · intro i
    by_cases hi : i ≤ k
    · rw [ht _ hi]
      exact hp _ hi
    exact lt_trans (by decide : 0 < 1) (pair i (by omega)).2.1
  · intro i j eq
    exact le_antisymm (le_of_not_gt fun h => neq j i h eq.symm)
      (le_of_not_gt fun h => neq i j h eq)
  · intro i hi
    by_cases hk' : i ≤ k
    · rw [ht _ hk', ht (i-2) (by omega), ht (i-1) (by omega)]
      exact hf i hi hk'
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    exact (step i (by omega)).2.2

open Filter
variable {s : ℕ → ℕ}

theorem big (h : IsValid s) (j : ℕ) (hj : 1 ≤ j) : 1 < s j := by
  have h' := (h.2.2 (j+2) (by omega)).1
  rw [Nat.add_sub_cancel] at h'
  exact h'.trans_le (Nat.gcd_le_right _ (h.1 j))

theorem first (h : IsLexEarliest s) : s 0 = 1 := by
  let f : ℕ → ℕ := fun i => if i = 0 then 1 else if i = 1 then 2 else 5
  have hp : ∀ i ≤ 2, 0 < f i := by intro i hi; interval_cases i <;> decide
  have hu : ∀ i j, i < j → j ≤ 2 → f i ≠ f j := by
    intro i j h1 h2
    interval_cases j <;> interval_cases i <;> decide
  obtain ⟨t, ht, hs⟩ := extend f 2 (by decide) hp hu
    (by intros; omega) (by decide) (by decide) (by decide) (by decide)
  have h0 : t 0 = 1 := hs 0 (by decide)
  have h1 := h.1.1 0
  by_contra hn
  exact h.2 t ht ⟨0, by intros; omega, by omega⟩

theorem greedy (h : IsLexEarliest s) (k m : ℕ) (hk : 3 ≤ k)
    (hs : ∀ i < k, s i ≠ m) (hok : Fits (s (k-2)) (s (k-1)) m) : s k ≤ m := by
  let f (i : ℕ) := if i = k then m else s i
  have hm : 1 < m := hok.1.trans_le
    (Nat.gcd_le_left _ (by
      by_contra! hm
      have h0 := hok.2.1
      rw [show m = 0 by omega, Nat.zero_and] at h0
      contradiction))
  have fk : f k = m := if_pos rfl
  have fe (i) (hi : i < k) : f i = s i := if_neg hi.ne
  have hp (i) (hi : i ≤ k) : 0 < f i := by
    rcases hi.eq_or_lt with rfl | hlt
    · rw [fk]; omega
    · rw [fe _ hlt]; exact h.1.1 _
  have hu (i j) (hij : i < j) (hj : j ≤ k) : f i ≠ f j := by
    rw [fe i (by omega)]
    rcases hj.eq_or_lt with rfl | hj'
    · rw [fk]; exact hs _ hij
    · rw [fe j hj']; exact h.1.2.1.ne hij.ne
  have hf (j) (hj : 3 ≤ j) (hjk : j ≤ k) : Fits (f (j-2)) (f (j-1)) (f j) := by
    rw [fe _ (by omega), fe _ (by omega)]
    rcases hjk.eq_or_lt with rfl | hjk'
    · rw [fk]; exact hok
    · rw [fe _ hjk']; exact h.1.2.2 _ hj
  have h' := hf k hk le_rfl
  obtain ⟨t, ht, ht'⟩ := extend f k (by omega) hp hu hf
    (by rw [fe _ (by omega)]; exact big h.1 _ (by omega))
    (by rw [fk]; exact hm) (by rw [Nat.gcd_comm]; exact h'.2.2.1)
    (by rw [Nat.and_comm]; exact h'.2.2.2)
  by_contra! hn
  exact h.2 t ht ⟨k, fun i hi => (ht' _ hi.le).trans (fe _ hi),
    by rw [ht' _ le_rfl, fk]; exact hn⟩

theorem adjacent_odd (h : IsValid s) {i : ℕ} (hi : 2 ≤ i) (he : 2 ∣ s i) :
    ¬ 2 ∣ s (i+1) := by
  intro hn
  have hprev := (h.2.2 (i+1) (by omega)).2.2.1
  rw [Nat.add_sub_cancel] at hprev
  have d := Nat.dvd_gcd hn he
  omega

theorem lift_mask {a d k : ℕ} (ha : a < 2^k) (hd : Odd d) (C : ℕ) :
    ∃ u ≥ C, d ∣ u ∧ u % 2^k = a := by
  obtain ⟨x,h0,h1⟩ := Nat.chineseRemainder
    (show d.Coprime (2^k) from Nat.gcd_pow_right_of_gcd_eq_one hd.coprime_two_right) 0 a
  refine ⟨x + 2^k * (C*d), ?_, dvd_add (Nat.modEq_zero_iff_dvd.mp h0)
    (dvd_mul_of_dvd_right (dvd_mul_left _ _) _), ?_⟩
  · have hp : 0 < d := by have := Nat.odd_iff.mp hd; omega
    exact (Nat.le_mul_of_pos_right C hp).trans
      ((Nat.le_mul_of_pos_left (C*d) (by positivity : 0 < 2^k)).trans (Nat.le_add_left _ _))
  · rw [Nat.add_mul_mod_self_left]
    exact (show x % 2^k = a % 2^k from h1).trans (Nat.mod_eq_of_lt ha)

theorem mask_at {x a k j : ℕ} (h : x % 2^k = a) (hj : j < k) :
    x.testBit j = a.testBit j := by
  have e := congrArg (fun t : ℕ => t.testBit j) h
  simpa [Nat.testBit_mod_two_pow,hj] using e

theorem low_and {x y a k : ℕ} (h : y % 2^k = a) (hx : x < 2^k) :
    x &&& y = x &&& a := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · simp only [Nat.testBit_and,mask_at h hi]
  · have hxi : x < 2^i := hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_lt_two_pow hxi]

theorem future (s : ℕ → ℕ) (N : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ i, C ≤ s i → N ≤ i := by
  refine ⟨(Finset.range N).sup s + 1,by omega,?_⟩
  intro i hi
  by_contra! lt
  have := Finset.le_sup (f:=s) (Finset.mem_range.mpr lt)
  omega

theorem hits {m : ℕ} (h : IsLexEarliest s)
    (often : ∀ N, ∃ i ≥ N, Fits (s i) (s (i+1)) m) :
    ∃ n, s n = m := by
  by_contra! miss
  obtain ⟨N,hN⟩ := eventually_atTop.1 <| tendsto_atTop.1 h.1.2.1.nat_tendsto_atTop (m+1)
  obtain ⟨i,hi,fit⟩ := often (N+3)
  have upper := greedy h (i+2) m (by omega) (fun j _ => miss j) fit
  have lower := hN (i+2) (by omega)
  omega

theorem meets (h : IsLexEarliest s) {m : ℕ} (hm : 1 < m)
    (often : ∀ N, ∃ i ≥ N, m &&& s i = m ∧
      1 < m.gcd (s i) ∧ m.Coprime (s (i+1))) : ∃ n, s n = m := by
  apply hits h
  intro N
  obtain ⟨i,hi,mask',hd,hc⟩ := often (N+2)
  have ha := (h.1.2.2 (i+1) (by omega)).2.2.2
  rw [Nat.add_sub_cancel,Nat.and_comm] at ha
  refine ⟨i,by omega,hd,by omega,hc,?_⟩
  calc
    m &&& s (i+1) = (m &&& s i) &&& s (i+1) := by rw [mask']
    _ = 0 := by rw [Nat.and_assoc,ha,Nat.and_zero]

def Rough (K y : ℕ) : Prop := ∀ d ≤ K, Odd d → d.Coprime y

def OddGate (s : ℕ → ℕ) : Prop :=
  ∃ q : ℕ, 1 < q ∧ Odd q ∧ ∀ K : ℕ, ∃ i ≥ K, Odd (s i) ∧ q ∣ s i ∧
    s (i+1) % 2^(K+2) = 0 ∧ Rough K (s (i+1))

def EvenGate (s : ℕ → ℕ) : Prop :=
  ∃ j : ℕ, 0 < j ∧ ∀ K : ℕ, ∃ i ≥ K, 2 ∣ s i ∧ (s i).testBit j = true ∧
    s (i+1) % 2^(K+2) = 1 ∧ Rough K (s (i+1))

lemma odd_factor {m : ℕ} (hm : 0 < m) :
    ∃ d ≤ m, Odd d ∧ ∀ y : ℕ, ¬2 ∣ y → d.Coprime y → m.Coprime y := by
  obtain ⟨k,d,hd,eq⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  refine ⟨d,Nat.le_of_dvd hm (by rw [eq]; exact dvd_mul_left _ _),hd,?_⟩
  intro y hy hc
  have h2 := (Nat.odd_iff.mpr (by omega : y % 2 = 1)).coprime_two_right.symm
  rw [eq]
  exact Nat.Coprime.mul_left (Nat.gcd_pow_left_of_gcd_eq_one h2) hc

lemma odd_class (h : IsLexEarliest s) (g : OddGate s) :
    ∃ q : ℕ, Odd q ∧ ∀ m : ℕ, Odd m → q ∣ m → ∃ i, s i = m := by
  obtain ⟨q,hq,ho,ht⟩ := g
  refine ⟨q,ho,?_⟩
  intro m hm hd
  apply hits h
  intro N
  obtain ⟨i,hi,hs,ha,hb,hc⟩ := ht (N+m)
  have hg := hq.trans_le <| Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_right _ (h.1.1 _)) (Nat.dvd_gcd hd ha)
  refine ⟨i,by omega,hg,?_,hc m (by omega) hm,?_⟩
  · have := Nat.and_mod_two_eq_one.mpr ⟨Nat.odd_iff.mp hm,Nat.odd_iff.mp hs⟩
    omega
  · rw [low_and hb (lt_trans (by omega : m < N+m+2) Nat.lt_two_pow_self),Nat.and_zero]

lemma odd_hits (h : IsLexEarliest s) (g : OddGate s) (m : ℕ) (hm : Odd m) :
    ∃ i, s i = m := by
  by_cases h1 : m = 1
  · exact ⟨0,(first h).trans h1.symm⟩
  have hp := Nat.odd_iff.mp hm
  obtain ⟨q,ho,ha⟩ := odd_class h g
  apply meets h (by omega : 1 < m)
  intro N
  obtain ⟨C,_,hf⟩ := future s (N+2)
  obtain ⟨u,hu,hd,hb⟩ := lift_mask (show m < 2^m from Nat.lt_two_pow_self) (ho.mul hm) C
  have hu' := mask_at hb (by omega : 0 < m)
  rw [Nat.testBit_zero,Nat.testBit_zero] at hu'
  have hod : Odd u := Nat.odd_iff.mpr (by simpa [hp] using hu')
  obtain ⟨i,rfl⟩ := ha u hod (dvd_trans (dvd_mul_right _ _) hd)
  have hi := hf i hu
  have dvd : m ∣ s i := dvd_trans (dvd_mul_left _ _) hd
  have cop := (h.1.2.2 (i+1) (by omega)).2.2.1
  rw [Nat.add_sub_cancel] at cop
  refine ⟨i,by omega,?_,?_,Nat.Coprime.of_dvd_left dvd (Nat.Coprime.symm cop)⟩
  · rw [low_and hb (show m<2^m from Nat.lt_two_pow_self),Nat.and_self]
  · rw [Nat.gcd_eq_left dvd]; omega

lemma even_class (h : IsLexEarliest s) (g : EvenGate s) :
    ∃ j : ℕ, 0 < j ∧ ∀ m : ℕ, 0 < m → 2 ∣ m → m.testBit j = true → ∃ i, s i=m := by
  obtain ⟨j,hj,ht⟩ := g
  refine ⟨j,hj,?_⟩
  intro m hp hm hb
  obtain ⟨d,hle,hd,H⟩ := odd_factor hp
  apply hits h
  intro N
  obtain ⟨i,hi,he,ha,hy,hc⟩ := ht (N+m+2)
  have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (h.1.1 _)) (Nat.dvd_gcd hm he)
  refine ⟨i,by omega,by omega,?_,H _ (adjacent_odd h.1 (by omega) he) (hc d (by omega) hd),?_⟩
  · intro hz
    have := congrArg (fun t : ℕ => t.testBit j) hz
    simp [hb,ha] at this
  · rw [low_and hy (lt_trans (by omega : m<N+m+2+2) Nat.lt_two_pow_self),Nat.and_one_is_mod]
    omega


lemma even_hits (h : IsLexEarliest s) (g : EvenGate s) (m : ℕ)
    (hp : 0 < m) (hm : 2 ∣ m) : ∃ i, s i = m := by
  obtain ⟨j,hj,hits'⟩ := even_class h g
  obtain ⟨d,_,hd,H⟩ := odd_factor hp
  apply meets h (by omega : 1 < m)
  intro N
  let k := m+j+1
  have hml : m < 2^k := lt_trans (by unfold k; omega : m < k) Nat.lt_two_pow_self
  have hjk : j < k := by unfold k; omega
  have ha := Nat.or_lt_two_pow hml (Nat.pow_lt_pow_right (by decide : 1 < 2) hjk)
  obtain ⟨C,hC,hf⟩ := future s (N+2)
  obtain ⟨u,hu,dd,hb⟩ := lift_mask ha hd C
  have hbit : u.testBit j = true := by
    rw [mask_at hb hjk,Nat.testBit_or,Nat.testBit_two_pow_self,Bool.or_true]
  have he : 2 ∣ u := by
    have hz := mask_at hb (by omega : 0 < k)
    rw [Nat.testBit_or,Nat.testBit_two_pow_of_ne hj.ne',Nat.testBit_zero,Nat.testBit_zero,
      Bool.or_false] at hz
    by_contra! hn
    simp [show u%2=1 by omega,show m%2=0 by omega] at hz
  obtain ⟨i,rfl⟩ := hits' u (by omega) he hbit
  have hi := hf i hu
  have cop := (h.1.2.2 (i+1) (by omega)).2.2.1
  rw [Nat.add_sub_cancel] at cop
  have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (h.1.1 _)) (Nat.dvd_gcd hm he)
  refine ⟨i,by omega,?_,by omega,H _ (adjacent_odd h.1 (by omega) he)
    (Nat.Coprime.of_dvd_left dd (Nat.Coprime.symm cop))⟩
  rw [low_and hb hml]
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and,Nat.testBit_or]
  cases m.testBit t <;> rfl

lemma force (s : ℕ → ℕ) (K a : ℕ) (ha : a < 2^(K+2)) :
    ∃ u : ℕ, 0 < u ∧ u % 2^(K+2) = a ∧ (∀ i, s i = u → K+2 ≤ i) ∧
      ∀ d ≤ K+3, Odd d → d ∣ u := by
  obtain ⟨C,hC,hf⟩ := future s (K+2)
  obtain ⟨j,m,hm,hfac⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.factorial_pos (K+3)).ne'
  obtain ⟨u,hu,hd,hb⟩ := lift_mask ha hm C
  refine ⟨u,by omega,hb,fun i hi => hf i (hi.symm ▸ hu),?_⟩
  intro d hle ho
  have hp : 0 < d := by have := Nat.odd_iff.mp ho; omega
  have h1 := Nat.dvd_factorial hp hle
  rw [hfac] at h1
  have hc : d.Coprime (2^j) := Nat.gcd_pow_right_of_gcd_eq_one ho.coprime_two_right
  exact dvd_trans (hc.dvd_of_dvd_mul_left h1) hd

lemma after (h : IsValid s) {K i : ℕ} (hi : K+2 ≤ i)
    (divs : ∀ d ≤ K+3, Odd d → d ∣ s i) :
    Rough K (s (i+1)) ∧ ∀ j : ℕ, (s i).testBit j = true → (s (i+1)).testBit j = false := by
  obtain ⟨co,hb⟩ := (h.2.2 (i+1) (by omega)).2.2
  rw [Nat.add_sub_cancel] at co hb
  refine ⟨fun d hd ho => Nat.Coprime.of_dvd_left (divs d (by omega) ho) (Nat.Coprime.symm co),?_⟩
  intro j hj
  have := congrArg (fun t : ℕ => t.testBit j) hb
  simpa [hj] using this

lemma odd_need (h : IsLexEarliest s) (hs : ∀ m : ℕ, Odd m → ∃ i, s i = m) :
    OddGate s := by
  refine ⟨3,by decide,by decide,?_⟩
  intro K
  have hp : 0 < 2^(K+2) := by positivity
  obtain ⟨u,_,hb,hf,hd⟩ := force s K (2^(K+2)-1) (by omega)
  have bits : ∀ j < K+2, u.testBit j = true := by
    intro j hj
    rw [mask_at hb hj,Nat.testBit_two_pow_sub_one,decide_eq_true hj]
  have hu : Odd u := Nat.odd_iff.mpr (by simpa [Nat.testBit_zero] using bits 0 (by omega))
  obtain ⟨i,rfl⟩ := hs u hu
  have hi := hf i rfl
  obtain ⟨r,ha⟩ := after h.1 hi hd
  refine ⟨i,by omega,hu,hd 3 (by omega) (by decide),?_,r⟩
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < K+2
  · simp [Nat.testBit_mod_two_pow,hj,ha j (bits j hj)]
  · simp [Nat.testBit_mod_two_pow,hj]

lemma even_need (h : IsLexEarliest s)
    (hs : ∀ m : ℕ, 0 < m → 2 ∣ m → ∃ i, s i = m) : EvenGate s := by
  refine ⟨1,by decide,?_⟩
  intro K
  let a := 2^1 * (2^(K+1)-1) + 0
  have hl : a < 2^(K+2) := by
    unfold a
    rw [pow_succ _ (K+1)]
    have : 0 < 2^(K+1) := by positivity
    omega
  obtain ⟨u,hp,hb,hf,hd⟩ := force s K a hl
  have hzero := mask_at hb (by omega : 0 < K+2)
  unfold a at hzero
  rw [Nat.testBit_two_pow_mul_add _ (by decide : 0 < 2^1),if_pos (by decide),
    Nat.testBit_zero] at hzero
  have hu : 2 ∣ u := by
    by_contra! hn
    simp [show u%2=1 by omega] at hzero
  have bits : ∀ j : ℕ, 0 < j → j < K+2 → u.testBit j = true := by
    intro j hj hj'
    rw [mask_at hb hj']
    unfold a
    rw [Nat.testBit_two_pow_mul_add _ (by decide : 0 < 2^1),if_neg (by omega),
        Nat.testBit_two_pow_sub_one,decide_eq_true (by omega)]
  obtain ⟨i,rfl⟩ := hs u hp hu
  have hi := hf i rfl
  obtain ⟨r,ha⟩ := after h.1 hi hd
  refine ⟨i,by omega,hu,bits 1 (by decide) (by omega),?_,r⟩
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j = 0
  · subst j
    have ho := adjacent_odd h.1 (by omega) hu
    simp [Nat.testBit_zero,show s (i+1)%2=1 by omega]
  have e : (1:ℕ).testBit j = false := Nat.testBit_lt_two_pow
    (Nat.one_lt_two_pow (by omega : j ≠ 0))
  by_cases hj' : j < K+2
  · simp [Nat.testBit_mod_two_pow,hj',ha j (bits j (by omega) hj'),e]
  · simp [Nat.testBit_mod_two_pow,hj',e]

theorem both (s : ℕ → ℕ) (h : IsLexEarliest s) :
    ((∀ m : ℕ, Odd m → ∃ i, s i = m) ↔ OddGate s) ∧
    ((∀ m : ℕ, 0 < m → 2 ∣ m → ∃ i, s i = m) ↔ EvenGate s) :=
  ⟨⟨odd_need h,odd_hits h⟩,⟨even_need h,even_hits h⟩⟩

end BinaryWalk

theorem OMA.solution : OMA.R_oeis_a354420_R1.H1 := BinaryWalk.both
