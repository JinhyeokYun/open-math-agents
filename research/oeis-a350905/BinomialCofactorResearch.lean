import OMAReductions.R_oeis_a350905_R1

/-! A small-cofactor test for the three consecutive terms in the A350905/A350176 intersection conjecture of Juri-Stepan Gerasimov. The underlying conjecture has a counterexample in PR 117967 by @minilozio. The first reduction is due to @loopstudioapp; the catalog statement is by @jacklarmer. -/

namespace A350905CofactorResearch
open OMA.R_oeis_a350905_R1 (six_mul_choose_three two_mul_choose_two)

/-- The simultaneous binomial conditions collapse to one modular multiplication. -/
theorem criterion (k : ℕ) (hk : 3 ≤ k) :
    (k.choose 3 ∣ (3^k-3).choose 2 ∧ k.choose 3 ∣ (3^k-2).choose 3) ↔
    k*(k-1)*(k-2) ∣ (3^k-3)*(3^k-4) := by
  let t := 3^k
  let P := (t-3)*(t-4)
  change (k.choose 3 ∣ (t-3).choose 2 ∧ k.choose 3 ∣ (t-2).choose 3) ↔ _ ∣ P
  have ht : 27 ≤ t := by
    exact Nat.pow_le_pow_right (by decide : 0 < 3) hk
  have hd : 3 ∣ t := by
    dsimp [t]
    exact dvd_pow_self 3 (by omega)
  have hc : Nat.gcd 3 (t-2) = 1 := by
    have hr : (t-2)%3=1 := by omega
    rw [Nat.gcd_rec,hr]; decide
  have A : 6*(t-3).choose 2 = 3*P := by
    change _ = 3*((t-3)*(t-4))
    rw [show 6*(t-3).choose 2 = 3*(2*(t-3).choose 2) by ring, two_mul_choose_two]
    rfl
  have B : 6*(t-2).choose 3 = (t-2)*P := by
    rw [six_mul_choose_three]
    dsimp [P]
    rw [Nat.mul_assoc]
    rfl
  rw [← six_mul_choose_three, ← Nat.mul_dvd_mul_iff_left (by decide : 0 < 6),
      ← Nat.mul_dvd_mul_iff_left (by decide : 0 < 6) (b := k.choose 3) (c := (t-2).choose 3),
      A,B]
  constructor
  · rintro ⟨ha,hb⟩
    simpa [Nat.gcd_mul_right,hc] using Nat.dvd_gcd ha hb
  · exact fun h => ⟨h.trans (dvd_mul_left _ _), h.trans (dvd_mul_left _ _)⟩

/-- For a prime factor of any of the three consecutive terms, its cofactor
replaces the original exponent in the modular test. -/
theorem cofactor_sieve (k p c j : ℕ) (hk : 3 ≤ k) (hp : Nat.Prime p) (hj : j ≤ 2)
    (he : k=c*p+j) (h : k.choose 3 ∣ (3^k-3).choose 2 ∧
      k.choose 3 ∣ (3^k-2).choose 3) :
    (3 : ZMod p)^(c+j)=3 ∨ (3 : ZMod p)^(c+j)=4 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have d : p ∣ k-j := by rw [he,Nat.add_sub_cancel]; exact dvd_mul_left _ _
  have dK : p ∣ k*(k-1)*(k-2) := by
    interval_cases j
    · simp only [Nat.sub_zero] at d
      exact (d.mul_right _).mul_right _
    · exact (d.mul_left _).mul_right _
    · exact d.mul_left _
  have divis := dK.trans ((criterion k hk).mp h)
  have hl : 4 ≤ 3^k := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 3) (show 2 ≤ k by omega)
    omega
  have hz := (ZMod.natCast_eq_zero_iff _ p).2 divis
  rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hl, Nat.cast_pow] at hz
  norm_num only [Nat.cast_ofNat] at hz
  have reduced : (3 : ZMod p)^k = 3^(c+j) := by
    rw [he,Nat.mul_comm c p,pow_add,pow_mul,ZMod.pow_card,pow_add]
  rw [reduced,mul_eq_zero,sub_eq_zero,sub_eq_zero] at hz
  exact hz

/-- Clearing both binomial denominators gives a test on this much smaller power. -/
theorem cofactor_divisor (n p c b : ℕ) (hn : 3 ≤ n) (hp : Nat.Prime p) (hb : b ≤ 2)
    (hc : 2 ≤ c+b) (eqn : n=c*p+b)
    (h : n.choose 3 ∣ (3^n-3).choose 2 ∧ n.choose 3 ∣ (3^n-2).choose 3) :
    p ∣ (3^(c+b)-3)*(3^(c+b)-4) := by
  have r := cofactor_sieve n p c b hn hp hb eqn h
  have gt : 9 ≤ 3^(c+b) := Nat.pow_le_pow_right (by decide : 0 < 3) hc
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_pow]
  norm_num only [Nat.cast_ofNat]
  rcases r with v|v <;> simp [v]

/-- For these bounded cofactors the prime candidates divide explicit, nonzero
integers. The five values listed actually pass the binomial tests. -/
def SmallList : Prop := ∀ c b p : ℕ, 1 ≤ c → c ≤ 64 → b ≤ 2 → 2 ≤ c+b → Nat.Prime p →
  p ∣ (3^(c+b)-3)*(3^(c+b)-4) →
  let n := c*p+b
  3 ≤ n → n*(n-1)*(n-2) ∣ (3^n-3)*(3^n-4) → n ∈ [3,5,17,79,257]

end A350905CofactorResearch

namespace BinomialCofactors

/-- Binary modular exponentiation, used only for concrete Lucas certificates. -/
private def residue (p a e : ℕ) : ℕ :=
  e.bits.foldr (fun bit t => (if bit then t * t * a else t * t) % p) 1

private theorem cast_residue (p a e : ℕ) : (residue p a e : ZMod p) = (a : ZMod p) ^ e := by
  induction e using Nat.binaryRec' with
  | zero => simp [residue]
  | bit b e hb ih =>
    unfold residue at ih ⊢
    rw [Nat.bits_append_bit e b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private theorem verified (p a : ℕ) (fs : List ℕ)
    (hproduct : fs.prod = p - 1) (hprime : ∀ q ∈ fs, Nat.Prime q)
    (htest : residue p a (p - 1) = 1 ∧
      fs.all (fun q => decide ((residue p a ((p - 1) / q) : ZMod p) ≠ 1)) = true) :
    Nat.Prime p := by
  apply lucas_primality p (a : ZMod p)
  · rw [← cast_residue, htest.1, Nat.cast_one]
  · intro q hq hdiv
    rw [← hproduct] at hdiv
    have hmem := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hprime b hb)) hdiv
    have h := of_decide_eq_true (List.all_eq_true.mp htest.2 q hmem)
    rwa [cast_residue] at h

private def agrees (n : ℕ) : Bool :=
  let m := n*(n-1)*(n-2)
  let r : ZMod m := residue m 3 n
  decide ((r-3)*(r-4) ≠ 0) || ([3,5,17,79,257] : List ℕ).contains n

private def testOffset (s p b : ℕ) : Bool :=
  let c := s-b
  let n := c*p+b
  decide (c=0 ∨ 64<c ∨ n<3) || agrees n

private def testPrime (s p : ℕ) := ([0,1,2] : List ℕ).all (testOffset s p)
private def Row (s : ℕ) : Prop :=
  ∀ p, Nat.Prime p → p ∣ (3^s-3)*(3^s-4) → testPrime s p = true

private theorem rowOfFactors (s : ℕ) (fs : List ℕ)
    (hprod : fs.prod=(3^s-3)*(3^s-4)) (hprime : ∀ q ∈ fs, Nat.Prime q)
    (tests : fs.all (testPrime s) = true) : Row s := by
  intro p hp hd
  rw [← hprod] at hd
  have mem := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hp)
    (fun b hb => Nat.prime_iff.mp (hprime b hb)) hd
  exact List.all_eq_true.mp tests p mem

private theorem agrees_sound (n : ℕ) (hn : 3 ≤ n) (check : agrees n = true)
    (hd : n*(n-1)*(n-2) ∣ (3^n-3)*(3^n-4)) : n ∈ ([3,5,17,79,257] : List ℕ) := by
  let m := n*(n-1)*(n-2)
  have lo : 27 ≤ 3^n := Nat.pow_le_pow_right (by decide : 0<3) hn
  have hz := (ZMod.natCast_eq_zero_iff _ m).2 hd
  rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_pow] at hz
  norm_num only [Nat.cast_ofNat] at hz
  change (decide (((residue m 3 n : ZMod m)-3)*((residue m 3 n : ZMod m)-4)≠0) ||
    ([3,5,17,79,257] : List ℕ).contains n) = true at check
  simp only [cast_residue,Nat.cast_ofNat,hz,ne_eq,not_true_eq_false,
    decide_false,Bool.false_or,List.contains_iff_mem] at check
  exact check

private theorem assemble (rows : ∀ s : ℕ, 2 ≤ s → s ≤ 66 → Row s) :
    A350905CofactorResearch.SmallList := by
  intro c b p hc hl hb hs hp hd n hn hpass
  change 3 ≤ c*p+b at hn
  have checked := rows (c+b) hs (by omega) p hp hd
  have mem : b ∈ ([0,1,2] : List ℕ) := by simp; omega
  have good := List.all_eq_true.mp checked b mem
  have ne : c ≠ 0 := by omega
  have pass : agrees (c*p+b) = true := by
    simpa [testOffset,ne,not_lt.mpr hl,not_lt.mpr hn] using good
  exact agrees_sound _ hn pass hpass

private theorem prime_2 : Nat.Prime 2 := by
  norm_num

private theorem prime_3 : Nat.Prime 3 := by
  norm_num

private theorem prime_5 : Nat.Prime 5 := by
  norm_num

private theorem prime_7 : Nat.Prime 7 := by
  norm_num

private theorem prime_11 : Nat.Prime 11 := by
  norm_num

private theorem prime_13 : Nat.Prime 13 := by
  norm_num

private theorem prime_17 : Nat.Prime 17 := by
  norm_num

private theorem prime_19 : Nat.Prime 19 := by
  norm_num

private theorem prime_23 : Nat.Prime 23 := by
  norm_num

private theorem prime_29 : Nat.Prime 29 := by
  norm_num

private theorem prime_31 : Nat.Prime 31 := by
  norm_num

private theorem prime_37 : Nat.Prime 37 := by
  norm_num

private theorem prime_41 : Nat.Prime 41 := by
  norm_num

private theorem prime_43 : Nat.Prime 43 := by
  norm_num

private theorem prime_47 : Nat.Prime 47 := by
  norm_num

private theorem prime_53 : Nat.Prime 53 := by
  norm_num

private theorem prime_59 : Nat.Prime 59 := by
  norm_num

private theorem prime_61 : Nat.Prime 61 := by
  norm_num

private theorem prime_67 : Nat.Prime 67 := by
  norm_num

private theorem prime_71 : Nat.Prime 71 := by
  norm_num

private theorem prime_73 : Nat.Prime 73 := by
  norm_num

private theorem prime_79 : Nat.Prime 79 := by
  norm_num

private theorem prime_83 : Nat.Prime 83 := by
  norm_num

private theorem prime_89 : Nat.Prime 89 := by
  norm_num

private theorem prime_97 : Nat.Prime 97 := by
  norm_num

private theorem prime_101 : Nat.Prime 101 := by
  norm_num

private theorem prime_103 : Nat.Prime 103 := by
  norm_num

private theorem prime_107 : Nat.Prime 107 := by
  norm_num

private theorem prime_109 : Nat.Prime 109 := by
  norm_num

private theorem prime_113 : Nat.Prime 113 := by
  norm_num

private theorem prime_127 : Nat.Prime 127 := by
  norm_num

private theorem prime_131 : Nat.Prime 131 := by
  norm_num

private theorem prime_137 : Nat.Prime 137 := by
  norm_num

private theorem prime_139 : Nat.Prime 139 := by
  norm_num

private theorem prime_149 : Nat.Prime 149 := by
  norm_num

private theorem prime_151 : Nat.Prime 151 := by
  norm_num

private theorem prime_157 : Nat.Prime 157 := by
  norm_num

private theorem prime_163 : Nat.Prime 163 := by
  norm_num

private theorem prime_167 : Nat.Prime 167 := by
  norm_num

private theorem prime_173 : Nat.Prime 173 := by
  norm_num

private theorem prime_179 : Nat.Prime 179 := by
  norm_num

private theorem prime_181 : Nat.Prime 181 := by
  norm_num

private theorem prime_191 : Nat.Prime 191 := by
  norm_num

private theorem prime_193 : Nat.Prime 193 := by
  norm_num

private theorem prime_197 : Nat.Prime 197 := by
  norm_num

private theorem prime_199 : Nat.Prime 199 := by
  norm_num

private theorem prime_211 : Nat.Prime 211 := by
  norm_num

private theorem prime_227 : Nat.Prime 227 := by
  norm_num

private theorem prime_229 : Nat.Prime 229 := by
  norm_num

private theorem prime_233 : Nat.Prime 233 := by
  norm_num

private theorem prime_239 : Nat.Prime 239 := by
  norm_num

private theorem prime_241 : Nat.Prime 241 := by
  norm_num

private theorem prime_251 : Nat.Prime 251 := by
  norm_num

private theorem prime_257 : Nat.Prime 257 := by
  norm_num

private theorem prime_263 : Nat.Prime 263 := by
  norm_num

private theorem prime_269 : Nat.Prime 269 := by
  norm_num

private theorem prime_271 : Nat.Prime 271 := by
  norm_num

private theorem prime_277 : Nat.Prime 277 := by
  norm_num

private theorem prime_283 : Nat.Prime 283 := by
  norm_num

private theorem prime_307 : Nat.Prime 307 := by
  norm_num

private theorem prime_311 : Nat.Prime 311 := by
  norm_num

private theorem prime_313 : Nat.Prime 313 := by
  norm_num

private theorem prime_317 : Nat.Prime 317 := by
  norm_num

private theorem prime_331 : Nat.Prime 331 := by
  norm_num

private theorem prime_337 : Nat.Prime 337 := by
  norm_num

private theorem prime_347 : Nat.Prime 347 := by
  norm_num

private theorem prime_359 : Nat.Prime 359 := by
  norm_num

private theorem prime_373 : Nat.Prime 373 := by
  norm_num

private theorem prime_379 : Nat.Prime 379 := by
  norm_num

private theorem prime_383 : Nat.Prime 383 := by
  norm_num

private theorem prime_397 : Nat.Prime 397 := by
  norm_num

private theorem prime_401 : Nat.Prime 401 := by
  norm_num

private theorem prime_419 : Nat.Prime 419 := by
  norm_num

private theorem prime_431 : Nat.Prime 431 := by
  norm_num

private theorem prime_433 : Nat.Prime 433 := by
  norm_num

private theorem prime_443 : Nat.Prime 443 := by
  norm_num

private theorem prime_449 : Nat.Prime 449 := by
  norm_num

private theorem prime_457 : Nat.Prime 457 := by
  norm_num

private theorem prime_461 : Nat.Prime 461 := by
  norm_num

private theorem prime_467 : Nat.Prime 467 := by
  norm_num

private theorem prime_491 : Nat.Prime 491 := by
  norm_num

private theorem prime_499 : Nat.Prime 499 := by
  norm_num

private theorem prime_509 : Nat.Prime 509 := by
  norm_num

private theorem prime_521 : Nat.Prime 521 := by
  norm_num

private theorem prime_523 : Nat.Prime 523 := by
  norm_num

private theorem prime_547 : Nat.Prime 547 := by
  norm_num

private theorem prime_571 : Nat.Prime 571 := by
  norm_num

private theorem prime_577 : Nat.Prime 577 := by
  norm_num

private theorem prime_593 : Nat.Prime 593 := by
  norm_num

private theorem prime_601 : Nat.Prime 601 := by
  norm_num

private theorem prime_617 : Nat.Prime 617 := by
  norm_num

private theorem prime_631 : Nat.Prime 631 := by
  norm_num

private theorem prime_641 : Nat.Prime 641 := by
  norm_num

private theorem prime_647 : Nat.Prime 647 := by
  norm_num

private theorem prime_659 : Nat.Prime 659 := by
  norm_num

private theorem prime_661 : Nat.Prime 661 := by
  norm_num

private theorem prime_673 : Nat.Prime 673 := by
  norm_num

private theorem prime_677 : Nat.Prime 677 := by
  norm_num

private theorem prime_683 : Nat.Prime 683 := by
  norm_num

private theorem prime_701 : Nat.Prime 701 := by
  norm_num

private theorem prime_727 : Nat.Prime 727 := by
  norm_num

private theorem prime_739 : Nat.Prime 739 := by
  norm_num

private theorem prime_743 : Nat.Prime 743 := by
  norm_num

private theorem prime_757 : Nat.Prime 757 := by
  norm_num

private theorem prime_761 : Nat.Prime 761 := by
  norm_num

private theorem prime_769 : Nat.Prime 769 := by
  norm_num

private theorem prime_809 : Nat.Prime 809 := by
  norm_num

private theorem prime_823 : Nat.Prime 823 := by
  norm_num

private theorem prime_853 : Nat.Prime 853 := by
  norm_num

private theorem prime_859 : Nat.Prime 859 := by
  norm_num

private theorem prime_911 : Nat.Prime 911 := by
  norm_num

private theorem prime_919 : Nat.Prime 919 := by
  norm_num

private theorem prime_937 : Nat.Prime 937 := by
  norm_num

private theorem prime_953 : Nat.Prime 953 := by
  norm_num

private theorem prime_991 : Nat.Prime 991 := by
  norm_num

private theorem prime_1013 : Nat.Prime 1013 := by
  norm_num

private theorem prime_1021 : Nat.Prime 1021 := by
  norm_num

private theorem prime_1033 : Nat.Prime 1033 := by
  norm_num

private theorem prime_1051 : Nat.Prime 1051 := by
  norm_num

private theorem prime_1069 : Nat.Prime 1069 := by
  norm_num

private theorem prime_1091 : Nat.Prime 1091 := by
  norm_num

private theorem prime_1093 : Nat.Prime 1093 := by
  norm_num

private theorem prime_1109 : Nat.Prime 1109 := by
  norm_num

private theorem prime_1129 : Nat.Prime 1129 := by
  norm_num

private theorem prime_1151 : Nat.Prime 1151 := by
  norm_num

private theorem prime_1181 : Nat.Prime 1181 := by
  norm_num

private theorem prime_1217 : Nat.Prime 1217 := by
  norm_num

private theorem prime_1223 : Nat.Prime 1223 := by
  norm_num

private theorem prime_1289 : Nat.Prime 1289 := by
  norm_num

private theorem prime_1291 : Nat.Prime 1291 := by
  norm_num

private theorem prime_1319 : Nat.Prime 1319 := by
  norm_num

private theorem prime_1321 : Nat.Prime 1321 := by
  norm_num

private theorem prime_1327 : Nat.Prime 1327 := by
  norm_num

private theorem prime_1361 : Nat.Prime 1361 := by
  norm_num

private theorem prime_1409 : Nat.Prime 1409 := by
  norm_num

private theorem prime_1429 : Nat.Prime 1429 := by
  norm_num

private theorem prime_1483 : Nat.Prime 1483 := by
  norm_num

private theorem prime_1511 : Nat.Prime 1511 := by
  norm_num

private theorem prime_1579 : Nat.Prime 1579 := by
  norm_num

private theorem prime_1597 : Nat.Prime 1597 := by
  norm_num

private theorem prime_1607 : Nat.Prime 1607 := by
  norm_num

private theorem prime_1621 : Nat.Prime 1621 := by
  norm_num

private theorem prime_1657 : Nat.Prime 1657 := by
  norm_num

private theorem prime_1709 : Nat.Prime 1709 := by
  norm_num

private theorem prime_1747 : Nat.Prime 1747 := by
  norm_num

private theorem prime_1789 : Nat.Prime 1789 := by
  norm_num

private theorem prime_1801 : Nat.Prime 1801 := by
  norm_num

private theorem prime_1811 : Nat.Prime 1811 := by
  norm_num

private theorem prime_1871 : Nat.Prime 1871 := by
  norm_num

private theorem prime_2011 : Nat.Prime 2011 := by
  norm_num

private theorem prime_2017 : Nat.Prime 2017 := by
  norm_num

private theorem prime_2063 : Nat.Prime 2063 := by
  norm_num

private theorem prime_2143 : Nat.Prime 2143 := by
  norm_num

private theorem prime_2161 : Nat.Prime 2161 := by
  norm_num

private theorem prime_2203 : Nat.Prime 2203 := by
  norm_num

private theorem prime_2269 : Nat.Prime 2269 := by
  norm_num

private theorem prime_2273 : Nat.Prime 2273 := by
  norm_num

private theorem prime_2341 : Nat.Prime 2341 := by
  norm_num

private theorem prime_2347 : Nat.Prime 2347 := by
  norm_num

private theorem prime_2399 : Nat.Prime 2399 := by
  norm_num

private theorem prime_2593 : Nat.Prime 2593 := by
  norm_num

private theorem prime_2693 : Nat.Prime 2693 := by
  norm_num

private theorem prime_2729 : Nat.Prime 2729 := by
  norm_num

private theorem prime_2797 : Nat.Prime 2797 := by
  norm_num

private theorem prime_2819 : Nat.Prime 2819 := by
  norm_num

private theorem prime_2843 : Nat.Prime 2843 := by
  norm_num

private theorem prime_2851 : Nat.Prime 2851 := by
  norm_num

private theorem prime_2903 : Nat.Prime 2903 := by
  norm_num

private theorem prime_3163 : Nat.Prime 3163 := by
  norm_num

private theorem prime_3181 : Nat.Prime 3181 := by
  norm_num

private theorem prime_3467 : Nat.Prime 3467 := by
  norm_num

private theorem prime_3511 : Nat.Prime 3511 := by
  norm_num

private theorem prime_3617 : Nat.Prime 3617 := by
  norm_num

private theorem prime_3719 : Nat.Prime 3719 := by
  norm_num

private theorem prime_3769 : Nat.Prime 3769 := by
  norm_num

private theorem prime_3847 : Nat.Prime 3847 := by
  norm_num

private theorem prime_3851 : Nat.Prime 3851 := by
  norm_num

private theorem prime_3911 : Nat.Prime 3911 := by
  norm_num

private theorem prime_4019 : Nat.Prime 4019 := by
  norm_num

private theorem prime_4231 : Nat.Prime 4231 := by
  norm_num

private theorem prime_4273 : Nat.Prime 4273 := by
  norm_num

private theorem prime_4297 : Nat.Prime 4297 := by
  norm_num

private theorem prime_4397 : Nat.Prime 4397 := by
  norm_num

private theorem prime_4409 : Nat.Prime 4409 := by
  norm_num

private theorem prime_4441 : Nat.Prime 4441 := by
  norm_num

private theorem prime_4561 : Nat.Prime 4561 := by
  norm_num

private theorem prime_4657 : Nat.Prime 4657 := by
  norm_num

private theorem prime_4703 : Nat.Prime 4703 := by
  norm_num

private theorem prime_4919 : Nat.Prime 4919 := by
  norm_num

private theorem prime_5081 : Nat.Prime 5081 := by
  apply verified 5081 3 [2, 2, 2, 5, 127]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_127
  · decide +kernel

private theorem prime_5501 : Nat.Prime 5501 := by
  apply verified 5501 2 [2, 2, 5, 5, 5, 11]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_11
  · decide +kernel

private theorem prime_5717 : Nat.Prime 5717 := by
  apply verified 5717 2 [2, 2, 1429]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_1429
  · decide +kernel

private theorem prime_5783 : Nat.Prime 5783 := by
  apply verified 5783 7 [2, 7, 7, 59]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_59
  · decide +kernel

private theorem prime_5807 : Nat.Prime 5807 := by
  apply verified 5807 5 [2, 2903]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_2903
  · decide +kernel

private theorem prime_6079 : Nat.Prime 6079 := by
  apply verified 6079 17 [2, 3, 1013]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1013
  · decide +kernel

private theorem prime_6091 : Nat.Prime 6091 := by
  apply verified 6091 7 [2, 3, 5, 7, 29]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_29
  · decide +kernel

private theorem prime_6263 : Nat.Prime 6263 := by
  apply verified 6263 5 [2, 31, 101]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_101
  · decide +kernel

private theorem prime_6449 : Nat.Prime 6449 := by
  apply verified 6449 3 [2, 2, 2, 2, 13, 31]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_31
  · decide +kernel

private theorem prime_6481 : Nat.Prime 6481 := by
  apply verified 6481 7 [2, 2, 2, 2, 3, 3, 3, 3, 5]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
  · decide +kernel

private theorem prime_6553 : Nat.Prime 6553 := by
  apply verified 6553 10 [2, 2, 2, 3, 3, 7, 13]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_13
  · decide +kernel

private theorem prime_6563 : Nat.Prime 6563 := by
  apply verified 6563 5 [2, 17, 193]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_193
  · decide +kernel

private theorem prime_6679 : Nat.Prime 6679 := by
  apply verified 6679 7 [2, 3, 3, 7, 53]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_53
  · decide +kernel

private theorem prime_6883 : Nat.Prime 6883 := by
  apply verified 6883 2 [2, 3, 31, 37]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_37
  · decide +kernel

private theorem prime_6907 : Nat.Prime 6907 := by
  apply verified 6907 2 [2, 3, 1151]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1151
  · decide +kernel

private theorem prime_7103 : Nat.Prime 7103 := by
  apply verified 7103 5 [2, 53, 67]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_53
    · exact prime_67
  · decide +kernel

private theorem prime_7333 : Nat.Prime 7333 := by
  apply verified 7333 6 [2, 2, 3, 13, 47]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_47
  · decide +kernel

private theorem prime_7369 : Nat.Prime 7369 := by
  apply verified 7369 7 [2, 2, 2, 3, 307]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_307
  · decide +kernel

private theorem prime_7487 : Nat.Prime 7487 := by
  apply verified 7487 5 [2, 19, 197]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_197
  · decide +kernel

private theorem prime_7691 : Nat.Prime 7691 := by
  apply verified 7691 2 [2, 5, 769]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_769
  · decide +kernel

private theorem prime_7823 : Nat.Prime 7823 := by
  apply verified 7823 5 [2, 3911]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_3911
  · decide +kernel

private theorem prime_8069 : Nat.Prime 8069 := by
  apply verified 8069 2 [2, 2, 2017]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2017
  · decide +kernel

private theorem prime_8093 : Nat.Prime 8093 := by
  apply verified 8093 2 [2, 2, 7, 17, 17]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_17
    · exact prime_17
  · decide +kernel

private theorem prime_8209 : Nat.Prime 8209 := by
  apply verified 8209 7 [2, 2, 2, 2, 3, 3, 3, 19]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_19
  · decide +kernel

private theorem prime_8233 : Nat.Prime 8233 := by
  apply verified 8233 10 [2, 2, 2, 3, 7, 7, 7]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_7
  · decide +kernel

private theorem prime_8929 : Nat.Prime 8929 := by
  apply verified 8929 11 [2, 2, 2, 2, 2, 3, 3, 31]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_31
  · decide +kernel

private theorem prime_8951 : Nat.Prime 8951 := by
  apply verified 8951 13 [2, 5, 5, 179]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_179
  · decide +kernel

private theorem prime_9649 : Nat.Prime 9649 := by
  apply verified 9649 7 [2, 2, 2, 2, 3, 3, 67]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_67
  · decide +kernel

private theorem prime_10613 : Nat.Prime 10613 := by
  apply verified 10613 2 [2, 2, 7, 379]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_379
  · decide +kernel

private theorem prime_11273 : Nat.Prime 11273 := by
  apply verified 11273 3 [2, 2, 2, 1409]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1409
  · decide +kernel

private theorem prime_11467 : Nat.Prime 11467 := by
  apply verified 11467 5 [2, 3, 3, 7, 7, 13]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_13
  · decide +kernel

private theorem prime_11833 : Nat.Prime 11833 := by
  apply verified 11833 5 [2, 2, 2, 3, 17, 29]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_29
  · decide +kernel

private theorem prime_12379 : Nat.Prime 12379 := by
  apply verified 12379 2 [2, 3, 2063]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2063
  · decide +kernel

private theorem prime_12653 : Nat.Prime 12653 := by
  apply verified 12653 2 [2, 2, 3163]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3163
  · decide +kernel

private theorem prime_12853 : Nat.Prime 12853 := by
  apply verified 12853 5 [2, 2, 3, 3, 3, 7, 17]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_17
  · decide +kernel

private theorem prime_12899 : Nat.Prime 12899 := by
  apply verified 12899 2 [2, 6449]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_6449
  · decide +kernel

private theorem prime_13627 : Nat.Prime 13627 := by
  apply verified 13627 2 [2, 3, 3, 757]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_757
  · decide +kernel

private theorem prime_14177 : Nat.Prime 14177 := by
  apply verified 14177 3 [2, 2, 2, 2, 2, 443]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_443
  · decide +kernel

private theorem prime_15073 : Nat.Prime 15073 := by
  apply verified 15073 5 [2, 2, 2, 2, 2, 3, 157]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_157
  · decide +kernel

private theorem prime_15791 : Nat.Prime 15791 := by
  apply verified 15791 29 [2, 5, 1579]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_1579
  · decide +kernel

private theorem prime_16493 : Nat.Prime 16493 := by
  apply verified 16493 2 [2, 2, 7, 19, 31]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_19
    · exact prime_31
  · decide +kernel

private theorem prime_17491 : Nat.Prime 17491 := by
  apply verified 17491 3 [2, 3, 5, 11, 53]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_53
  · decide +kernel

private theorem prime_19031 : Nat.Prime 19031 := by
  apply verified 19031 11 [2, 5, 11, 173]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_173
  · decide +kernel

private theorem prime_19087 : Nat.Prime 19087 := by
  apply verified 19087 19 [2, 3, 3181]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3181
  · decide +kernel

private theorem prime_19231 : Nat.Prime 19231 := by
  apply verified 19231 6 [2, 3, 5, 641]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_641
  · decide +kernel

private theorem prime_19441 : Nat.Prime 19441 := by
  apply verified 19441 13 [2, 2, 2, 2, 3, 3, 3, 3, 3, 5]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
  · decide +kernel

private theorem prime_19681 : Nat.Prime 19681 := by
  apply verified 19681 11 [2, 2, 2, 2, 2, 3, 5, 41]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_41
  · decide +kernel

private theorem prime_19927 : Nat.Prime 19927 := by
  apply verified 19927 6 [2, 3, 3, 3, 3, 3, 41]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_41
  · decide +kernel

private theorem prime_20693 : Nat.Prime 20693 := by
  apply verified 20693 2 [2, 2, 7, 739]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_739
  · decide +kernel

private theorem prime_21061 : Nat.Prime 21061 := by
  apply verified 21061 7 [2, 2, 3, 3, 3, 3, 5, 13]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_13
  · decide +kernel

private theorem prime_21613 : Nat.Prime 21613 := by
  apply verified 21613 2 [2, 2, 3, 1801]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1801
  · decide +kernel

private theorem prime_21997 : Nat.Prime 21997 := by
  apply verified 21997 7 [2, 2, 3, 3, 13, 47]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_13
    · exact prime_47
  · decide +kernel

private theorem prime_22853 : Nat.Prime 22853 := by
  apply verified 22853 2 [2, 2, 29, 197]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_29
    · exact prime_197
  · decide +kernel

private theorem prime_23203 : Nat.Prime 23203 := by
  apply verified 23203 3 [2, 3, 3, 1289]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_1289
  · decide +kernel

private theorem prime_23459 : Nat.Prime 23459 := by
  apply verified 23459 2 [2, 37, 317]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_37
    · exact prime_317
  · decide +kernel

private theorem prime_23887 : Nat.Prime 23887 := by
  apply verified 23887 3 [2, 3, 3, 1327]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_1327
  · decide +kernel

private theorem prime_24169 : Nat.Prime 24169 := by
  apply verified 24169 11 [2, 2, 2, 3, 19, 53]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_53
  · decide +kernel

private theorem prime_25307 : Nat.Prime 25307 := by
  apply verified 25307 2 [2, 12653]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_12653
  · decide +kernel

private theorem prime_27337 : Nat.Prime 27337 := by
  apply verified 27337 5 [2, 2, 2, 3, 17, 67]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_67
  · decide +kernel

private theorem prime_27361 : Nat.Prime 27361 := by
  apply verified 27361 7 [2, 2, 2, 2, 2, 3, 3, 5, 19]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_19
  · decide +kernel

private theorem prime_28537 : Nat.Prime 28537 := by
  apply verified 28537 5 [2, 2, 2, 3, 29, 41]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_41
  · decide +kernel

private theorem prime_29209 : Nat.Prime 29209 := by
  apply verified 29209 7 [2, 2, 2, 3, 1217]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1217
  · decide +kernel

private theorem prime_30493 : Nat.Prime 30493 := by
  apply verified 30493 6 [2, 2, 3, 3, 7, 11, 11]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_11
  · decide +kernel

private theorem prime_30593 : Nat.Prime 30593 := by
  apply verified 30593 3 [2, 2, 2, 2, 2, 2, 2, 239]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_239
  · decide +kernel

private theorem prime_31531 : Nat.Prime 31531 := by
  apply verified 31531 2 [2, 3, 5, 1051]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_1051
  · decide +kernel

private theorem prime_31991 : Nat.Prime 31991 := by
  apply verified 31991 7 [2, 5, 7, 457]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_457
  · decide +kernel

private theorem prime_32749 : Nat.Prime 32749 := by
  apply verified 32749 2 [2, 2, 3, 2729]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_2729
  · decide +kernel

private theorem prime_34511 : Nat.Prime 34511 := by
  apply verified 34511 7 [2, 5, 7, 17, 29]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_17
    · exact prime_29
  · decide +kernel

private theorem prime_34603 : Nat.Prime 34603 := by
  apply verified 34603 2 [2, 3, 73, 79]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_73
    · exact prime_79
  · decide +kernel

private theorem prime_36151 : Nat.Prime 36151 := by
  apply verified 36151 3 [2, 3, 5, 5, 241]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_241
  · decide +kernel

private theorem prime_40193 : Nat.Prime 40193 := by
  apply verified 40193 3 [2, 2, 2, 2, 2, 2, 2, 2, 157]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_157
  · decide +kernel

private theorem prime_42373 : Nat.Prime 42373 := by
  apply verified 42373 5 [2, 2, 3, 3, 11, 107]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_107
  · decide +kernel

private theorem prime_45869 : Nat.Prime 45869 := by
  apply verified 45869 2 [2, 2, 11467]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11467
  · decide +kernel

private theorem prime_46919 : Nat.Prime 46919 := by
  apply verified 46919 11 [2, 23459]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_23459
  · decide +kernel

private theorem prime_47143 : Nat.Prime 47143 := by
  apply verified 47143 6 [2, 3, 3, 3, 3, 3, 97]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_97
  · decide +kernel

private theorem prime_48313 : Nat.Prime 48313 := by
  apply verified 48313 5 [2, 2, 2, 3, 3, 11, 61]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_61
  · decide +kernel

private theorem prime_49999 : Nat.Prime 49999 := by
  apply verified 49999 3 [2, 3, 13, 641]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_641
  · decide +kernel

private theorem prime_51157 : Nat.Prime 51157 := by
  apply verified 51157 5 [2, 2, 3, 3, 7, 7, 29]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_29
  · decide +kernel

private theorem prime_58027 : Nat.Prime 58027 := by
  apply verified 58027 2 [2, 3, 19, 509]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_509
  · decide +kernel

private theorem prime_59051 : Nat.Prime 59051 := by
  apply verified 59051 10 [2, 5, 5, 1181]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_1181
  · decide +kernel

private theorem prime_59497 : Nat.Prime 59497 := by
  apply verified 59497 15 [2, 2, 2, 3, 37, 67]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_67
  · decide +kernel

private theorem prime_59621 : Nat.Prime 59621 := by
  apply verified 59621 3 [2, 2, 5, 11, 271]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_271
  · decide +kernel

private theorem prime_60089 : Nat.Prime 60089 := by
  apply verified 60089 3 [2, 2, 2, 7, 29, 37]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_29
    · exact prime_37
  · decide +kernel

private theorem prime_60293 : Nat.Prime 60293 := by
  apply verified 60293 2 [2, 2, 15073]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_15073
  · decide +kernel

private theorem prime_63773 : Nat.Prime 63773 := by
  apply verified 63773 2 [2, 2, 107, 149]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_107
    · exact prime_149
  · decide +kernel

private theorem prime_76213 : Nat.Prime 76213 := by
  apply verified 76213 5 [2, 2, 3, 3, 29, 73]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_29
    · exact prime_73
  · decide +kernel

private theorem prime_81509 : Nat.Prime 81509 := by
  apply verified 81509 2 [2, 2, 7, 41, 71]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_41
    · exact prime_71
  · decide +kernel

private theorem prime_83857 : Nat.Prime 83857 := by
  apply verified 83857 5 [2, 2, 2, 2, 3, 1747]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1747
  · decide +kernel

private theorem prime_86453 : Nat.Prime 86453 := by
  apply verified 86453 2 [2, 2, 21613]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_21613
  · decide +kernel

private theorem prime_90371 : Nat.Prime 90371 := by
  apply verified 90371 2 [2, 5, 7, 1291]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_1291
  · decide +kernel

private theorem prime_94747 : Nat.Prime 94747 := by
  apply verified 94747 2 [2, 3, 15791]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_15791
  · decide +kernel

private theorem prime_95549 : Nat.Prime 95549 := by
  apply verified 95549 2 [2, 2, 23887]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_23887
  · decide +kernel

private theorem prime_101917 : Nat.Prime 101917 := by
  apply verified 101917 5 [2, 2, 3, 3, 19, 149]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_19
    · exact prime_149
  · decide +kernel

private theorem prime_102673 : Nat.Prime 102673 := by
  apply verified 102673 5 [2, 2, 2, 2, 3, 3, 23, 31]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_23
    · exact prime_31
  · decide +kernel

private theorem prime_104527 : Nat.Prime 104527 := by
  apply verified 104527 3 [2, 3, 3, 5807]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5807
  · decide +kernel

private theorem prime_106331 : Nat.Prime 106331 := by
  apply verified 106331 7 [2, 5, 7, 7, 7, 31]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_31
  · decide +kernel

private theorem prime_119243 : Nat.Prime 119243 := by
  apply verified 119243 2 [2, 59621]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_59621
  · decide +kernel

private theorem prime_125231 : Nat.Prime 125231 := by
  apply verified 125231 7 [2, 5, 7, 1789]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_1789
  · decide +kernel

private theorem prime_127849 : Nat.Prime 127849 := by
  apply verified 127849 11 [2, 2, 2, 3, 7, 761]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_761
  · decide +kernel

private theorem prime_131713 : Nat.Prime 131713 := by
  apply verified 131713 5 [2, 2, 2, 2, 2, 2, 2, 3, 7, 7, 7]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_7
  · decide +kernel

private theorem prime_134257 : Nat.Prime 134257 := by
  apply verified 134257 5 [2, 2, 2, 2, 3, 2797]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_2797
  · decide +kernel

private theorem prime_135277 : Nat.Prime 135277 := by
  apply verified 135277 2 [2, 2, 3, 11273]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11273
  · decide +kernel

private theorem prime_138793 : Nat.Prime 138793 := by
  apply verified 138793 5 [2, 2, 2, 3, 5783]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5783
  · decide +kernel

private theorem prime_143489 : Nat.Prime 143489 := by
  apply verified 143489 3 [2, 2, 2, 2, 2, 2, 2, 19, 59]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_19
    · exact prime_59
  · decide +kernel

private theorem prime_145897 : Nat.Prime 145897 := by
  apply verified 145897 5 [2, 2, 2, 3, 6079]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_6079
  · decide +kernel

private theorem prime_149351 : Nat.Prime 149351 := by
  apply verified 149351 11 [2, 5, 5, 29, 103]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_29
    · exact prime_103
  · decide +kernel

private theorem prime_154789 : Nat.Prime 154789 := by
  apply verified 154789 2 [2, 2, 3, 12899]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_12899
  · decide +kernel

private theorem prime_157327 : Nat.Prime 157327 := by
  apply verified 157327 3 [2, 3, 13, 2017]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_2017
  · decide +kernel

private theorem prime_162119 : Nat.Prime 162119 := by
  apply verified 162119 11 [2, 11, 7369]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_7369
  · decide +kernel

private theorem prime_163019 : Nat.Prime 163019 := by
  apply verified 163019 2 [2, 81509]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_81509
  · decide +kernel

private theorem prime_189187 : Nat.Prime 189187 := by
  apply verified 189187 2 [2, 3, 31531]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_31531
  · decide +kernel

private theorem prime_231349 : Nat.Prime 231349 := by
  apply verified 231349 10 [2, 2, 3, 13, 1483]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_1483
  · decide +kernel

private theorem prime_248749 : Nat.Prime 248749 := by
  apply verified 248749 2 [2, 2, 3, 19, 1091]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_1091
  · decide +kernel

private theorem prime_252401 : Nat.Prime 252401 := by
  apply verified 252401 3 [2, 2, 2, 2, 5, 5, 631]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_631
  · decide +kernel

private theorem prime_257713 : Nat.Prime 257713 := by
  apply verified 257713 5 [2, 2, 2, 2, 3, 7, 13, 59]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_59
  · decide +kernel

private theorem prime_261301 : Nat.Prime 261301 := by
  apply verified 261301 6 [2, 2, 3, 5, 5, 13, 67]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_67
  · decide +kernel

private theorem prime_271879 : Nat.Prime 271879 := by
  apply verified 271879 3 [2, 3, 113, 401]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_113
    · exact prime_401
  · decide +kernel

private theorem prime_280921 : Nat.Prime 280921 := by
  apply verified 280921 29 [2, 2, 2, 3, 5, 2341]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_2341
  · decide +kernel

private theorem prime_324151 : Nat.Prime 324151 := by
  apply verified 324151 3 [2, 3, 5, 5, 2161]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_2161
  · decide +kernel

private theorem prime_324239 : Nat.Prime 324239 := by
  apply verified 324239 11 [2, 162119]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_162119
  · decide +kernel

private theorem prime_335429 : Nat.Prime 335429 := by
  apply verified 335429 2 [2, 2, 83857]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_83857
  · decide +kernel

private theorem prime_343081 : Nat.Prime 343081 := by
  apply verified 343081 37 [2, 2, 2, 3, 3, 5, 953]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_953
  · decide +kernel

private theorem prime_351397 : Nat.Prime 351397 := by
  apply verified 351397 2 [2, 2, 3, 3, 43, 227]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_43
    · exact prime_227
  · decide +kernel

private theorem prime_363889 : Nat.Prime 363889 := by
  apply verified 363889 13 [2, 2, 2, 2, 3, 3, 7, 19, 19]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_19
    · exact prime_19
  · decide +kernel

private theorem prime_368089 : Nat.Prime 368089 := by
  apply verified 368089 11 [2, 2, 2, 3, 7, 7, 313]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_313
  · decide +kernel

private theorem prime_381371 : Nat.Prime 381371 := by
  apply verified 381371 2 [2, 5, 11, 3467]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_3467
  · decide +kernel

private theorem prime_391151 : Nat.Prime 391151 := by
  apply verified 391151 13 [2, 5, 5, 7823]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_7823
  · decide +kernel

private theorem prime_398581 : Nat.Prime 398581 := by
  apply verified 398581 2 [2, 2, 3, 5, 7, 13, 73]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_73
  · decide +kernel

private theorem prime_419491 : Nat.Prime 419491 := by
  apply verified 419491 19 [2, 3, 3, 5, 59, 79]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_59
    · exact prime_79
  · decide +kernel

private theorem prime_430697 : Nat.Prime 430697 := by
  apply verified 430697 5 [2, 2, 2, 7, 7691]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_7691
  · decide +kernel

private theorem prime_449131 : Nat.Prime 449131 := by
  apply verified 449131 3 [2, 3, 5, 11, 1361]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_1361
  · decide +kernel

private theorem prime_483671 : Nat.Prime 483671 := by
  apply verified 483671 11 [2, 5, 11, 4397]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_4397
  · decide +kernel

private theorem prime_499181 : Nat.Prime 499181 := by
  apply verified 499181 3 [2, 2, 5, 11, 2269]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_2269
  · decide +kernel

private theorem prime_530713 : Nat.Prime 530713 := by
  apply verified 530713 5 [2, 2, 2, 3, 3, 3, 3, 3, 3, 7, 13]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_13
  · decide +kernel

private theorem prime_570461 : Nat.Prime 570461 := by
  apply verified 570461 7 [2, 2, 5, 11, 2593]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_2593
  · decide +kernel

private theorem prime_575053 : Nat.Prime 575053 := by
  apply verified 575053 6 [2, 2, 3, 173, 277]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_173
    · exact prime_277
  · decide +kernel

private theorem prime_603901 : Nat.Prime 603901 := by
  apply verified 603901 10 [2, 2, 3, 3, 5, 5, 11, 61]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_61
  · decide +kernel

private theorem prime_619771 : Nat.Prime 619771 := by
  apply verified 619771 2 [2, 3, 5, 73, 283]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_73
    · exact prime_283
  · decide +kernel

private theorem prime_638147 : Nat.Prime 638147 := by
  apply verified 638147 5 [2, 17, 137, 137]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_137
    · exact prime_137
  · decide +kernel

private theorem prime_647753 : Nat.Prime 647753 := by
  apply verified 647753 5 [2, 2, 2, 7, 43, 269]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_43
    · exact prime_269
  · decide +kernel

private theorem prime_795323 : Nat.Prime 795323 := by
  apply verified 795323 5 [2, 11, 36151]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_36151
  · decide +kernel

private theorem prime_796337 : Nat.Prime 796337 := by
  apply verified 796337 3 [2, 2, 2, 2, 71, 701]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_71
    · exact prime_701
  · decide +kernel

private theorem prime_797161 : Nat.Prime 797161 := by
  apply verified 797161 17 [2, 2, 2, 3, 5, 7, 13, 73]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_73
  · decide +kernel

private theorem prime_927001 : Nat.Prime 927001 := by
  apply verified 927001 14 [2, 2, 2, 3, 3, 5, 5, 5, 103]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_103
  · decide +kernel

private theorem prime_957701 : Nat.Prime 957701 := by
  apply verified 957701 3 [2, 2, 5, 5, 61, 157]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_61
    · exact prime_157
  · decide +kernel

private theorem prime_1028263 : Nat.Prime 1028263 := by
  apply verified 1028263 3 [2, 3, 17, 17, 593]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_17
    · exact prime_593
  · decide +kernel

private theorem prime_1039837 : Nat.Prime 1039837 := by
  apply verified 1039837 6 [2, 2, 3, 7, 12379]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_12379
  · decide +kernel

private theorem prime_1067653 : Nat.Prime 1067653 := by
  apply verified 1067653 2 [2, 2, 3, 3, 47, 631]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_47
    · exact prime_631
  · decide +kernel

private theorem prime_1205293 : Nat.Prime 1205293 := by
  apply verified 1205293 6 [2, 2, 3, 11, 23, 397]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_23
    · exact prime_397
  · decide +kernel

private theorem prime_1224149 : Nat.Prime 1224149 := by
  apply verified 1224149 2 [2, 2, 29, 61, 173]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_29
    · exact prime_61
    · exact prime_173
  · decide +kernel

private theorem prime_1336579 : Nat.Prime 1336579 := by
  apply verified 1336579 10 [2, 3, 331, 673]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_331
    · exact prime_673
  · decide +kernel

private theorem prime_1364071 : Nat.Prime 1364071 := by
  apply verified 1364071 7 [2, 3, 5, 41, 1109]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_41
    · exact prime_1109
  · decide +kernel

private theorem prime_1449479 : Nat.Prime 1449479 := by
  apply verified 1449479 11 [2, 29, 67, 373]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_67
    · exact prime_373
  · decide +kernel

private theorem prime_1603453 : Nat.Prime 1603453 := by
  apply verified 1603453 2 [2, 2, 3, 47, 2843]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_47
    · exact prime_2843
  · decide +kernel

private theorem prime_1888919 : Nat.Prime 1888919 := by
  apply verified 1888919 7 [2, 269, 3511]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_269
    · exact prime_3511
  · decide +kernel

private theorem prime_1903757 : Nat.Prime 1903757 := by
  apply verified 1903757 2 [2, 2, 23, 20693]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_23
    · exact prime_20693
  · decide +kernel

private theorem prime_2223521 : Nat.Prime 2223521 := by
  apply verified 2223521 6 [2, 2, 2, 2, 2, 5, 13, 1069]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_1069
  · decide +kernel

private theorem prime_2526913 : Nat.Prime 2526913 := by
  apply verified 2526913 10 [2, 2, 2, 2, 2, 2, 3, 3, 41, 107]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_41
    · exact prime_107
  · decide +kernel

private theorem prime_2812679 : Nat.Prime 2812679 := by
  apply verified 2812679 11 [2, 11, 127849]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_127849
  · decide +kernel

private theorem prime_2846189 : Nat.Prime 2846189 := by
  apply verified 2846189 2 [2, 2, 37, 19231]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_37
    · exact prime_19231
  · decide +kernel

private theorem prime_2869781 : Nat.Prime 2869781 := by
  apply verified 2869781 3 [2, 2, 5, 143489]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_143489
  · decide +kernel

private theorem prime_2938489 : Nat.Prime 2938489 := by
  apply verified 2938489 17 [2, 2, 2, 3, 7, 17491]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_17491
  · decide +kernel

private theorem prime_3027539 : Nat.Prime 3027539 := by
  apply verified 3027539 2 [2, 631, 2399]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_631
    · exact prime_2399
  · decide +kernel

private theorem prime_3701101 : Nat.Prime 3701101 := by
  apply verified 3701101 2 [2, 2, 3, 5, 5, 13, 13, 73]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_13
    · exact prime_73
  · decide +kernel

private theorem prime_3961333 : Nat.Prime 3961333 := by
  apply verified 3961333 2 [2, 2, 3, 3, 3, 43, 853]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_43
    · exact prime_853
  · decide +kernel

private theorem prime_4091177 : Nat.Prime 4091177 := by
  apply verified 4091177 3 [2, 2, 2, 53, 9649]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_53
    · exact prime_9649
  · decide +kernel

private theorem prime_4159349 : Nat.Prime 4159349 := by
  apply verified 4159349 2 [2, 2, 1039837]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_1039837
  · decide +kernel

private theorem prime_4404047 : Nat.Prime 4404047 := by
  apply verified 4404047 5 [2, 31, 251, 283]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_251
    · exact prime_283
  · decide +kernel

private theorem prime_4643671 : Nat.Prime 4643671 := by
  apply verified 4643671 3 [2, 3, 5, 154789]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_154789
  · decide +kernel

private theorem prime_4651739 : Nat.Prime 4651739 := by
  apply verified 4651739 2 [2, 7, 13, 61, 419]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_13
    · exact prime_61
    · exact prime_419
  · decide +kernel

private theorem prime_4782971 : Nat.Prime 4782971 := by
  apply verified 4782971 2 [2, 5, 29, 16493]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_29
    · exact prime_16493
  · decide +kernel

private theorem prime_4946833 : Nat.Prime 4946833 := by
  apply verified 4946833 13 [2, 2, 2, 2, 3, 3, 3, 3, 11, 347]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_347
  · decide +kernel

private theorem prime_5112661 : Nat.Prime 5112661 := by
  apply verified 5112661 10 [2, 2, 3, 5, 7, 7, 37, 47]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_37
    · exact prime_47
  · decide +kernel

private theorem prime_5385997 : Nat.Prime 5385997 := by
  apply verified 5385997 5 [2, 2, 3, 3, 7, 11, 29, 67]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_29
    · exact prime_67
  · decide +kernel

private theorem prime_5869159 : Nat.Prime 5869159 := by
  apply verified 5869159 3 [2, 3, 347, 2819]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_347
    · exact prime_2819
  · decide +kernel

private theorem prime_5991653 : Nat.Prime 5991653 := by
  apply verified 5991653 2 [2, 2, 383, 3911]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_383
    · exact prime_3911
  · decide +kernel

private theorem prime_6041549 : Nat.Prime 6041549 := by
  apply verified 6041549 2 [2, 2, 23, 97, 677]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_23
    · exact prime_97
    · exact prime_677
  · decide +kernel

private theorem prime_6149887 : Nat.Prime 6149887 := by
  apply verified 6149887 5 [2, 3, 17, 60293]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_60293
  · decide +kernel

private theorem prime_6401893 : Nat.Prime 6401893 := by
  apply verified 6401893 26 [2, 2, 3, 7, 76213]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_76213
  · decide +kernel

private theorem prime_7551697 : Nat.Prime 7551697 := by
  apply verified 7551697 5 [2, 2, 2, 2, 3, 157327]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_157327
  · decide +kernel

private theorem prime_8805011 : Nat.Prime 8805011 := by
  apply verified 8805011 2 [2, 5, 179, 4919]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_179
    · exact prime_4919
  · decide +kernel

private theorem prime_9303479 : Nat.Prime 9303479 := by
  apply verified 9303479 11 [2, 4651739]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_4651739
  · decide +kernel

private theorem prime_13097927 : Nat.Prime 13097927 := by
  apply verified 13097927 5 [2, 37, 263, 673]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_37
    · exact prime_263
    · exact prime_673
  · decide +kernel

private theorem prime_13170403 : Nat.Prime 13170403 := by
  apply verified 13170403 3 [2, 3, 3, 7, 104527]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_104527
  · decide +kernel

private theorem prime_13398503 : Nat.Prime 13398503 := by
  apply verified 13398503 5 [2, 13, 311, 1657]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_311
    · exact prime_1657
  · decide +kernel

private theorem prime_14348909 : Nat.Prime 14348909 := by
  apply verified 14348909 2 [2, 2, 7, 31, 61, 271]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_31
    · exact prime_61
    · exact prime_271
  · decide +kernel

private theorem prime_16591823 : Nat.Prime 16591823 := by
  apply verified 16591823 5 [2, 13, 638147]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_638147
  · decide +kernel

private theorem prime_20381027 : Nat.Prime 20381027 := by
  apply verified 20381027 2 [2, 29, 351397]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_351397
  · decide +kernel

private theorem prime_21523361 : Nat.Prime 21523361 := by
  apply verified 21523361 6 [2, 2, 2, 2, 2, 5, 17, 41, 193]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_41
    · exact prime_193
  · decide +kernel

private theorem prime_21644321 : Nat.Prime 21644321 := by
  apply verified 21644321 7 [2, 2, 2, 2, 2, 5, 135277]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_135277
  · decide +kernel

private theorem prime_22071677 : Nat.Prime 22071677 := by
  apply verified 22071677 2 [2, 2, 11, 67, 7487]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_67
    · exact prime_7487
  · decide +kernel

private theorem prime_22690571 : Nat.Prime 22690571 := by
  apply verified 22690571 6 [2, 5, 7, 324151]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_324151
  · decide +kernel

private theorem prime_22996651 : Nat.Prime 22996651 := by
  apply verified 22996651 2 [2, 3, 5, 5, 19, 8069]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_19
    · exact prime_8069
  · decide +kernel

private theorem prime_23298757 : Nat.Prime 23298757 := by
  apply verified 23298757 2 [2, 2, 3, 13, 149351]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_149351
  · decide +kernel

private theorem prime_26797007 : Nat.Prime 26797007 := by
  apply verified 26797007 5 [2, 13398503]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_13398503
  · decide +kernel

private theorem prime_26892769 : Nat.Prime 26892769 := by
  apply verified 26892769 11 [2, 2, 2, 2, 2, 3, 7, 7, 5717]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_5717
  · decide +kernel

private theorem prime_30260807 : Nat.Prime 30260807 := by
  apply verified 30260807 5 [2, 19, 796337]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_796337
  · decide +kernel

private theorem prime_33648623 : Nat.Prime 33648623 := by
  apply verified 33648623 5 [2, 7, 1091, 2203]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_1091
    · exact prime_2203
  · decide +kernel

private theorem prime_37742399 : Nat.Prime 37742399 := by
  apply verified 37742399 7 [2, 19, 29, 29, 1181]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_29
    · exact prime_29
    · exact prime_1181
  · decide +kernel

private theorem prime_41309503 : Nat.Prime 41309503 := by
  apply verified 41309503 3 [2, 3, 13, 233, 2273]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_233
    · exact prime_2273
  · decide +kernel

private theorem prime_42521761 : Nat.Prime 42521761 := by
  apply verified 42521761 11 [2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 17, 193]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_17
    · exact prime_193
  · decide +kernel

private theorem prime_43288643 : Nat.Prime 43288643 := by
  apply verified 43288643 2 [2, 21644321]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_21644321
  · decide +kernel

private theorem prime_47763361 : Nat.Prime 47763361 := by
  apply verified 47763361 23 [2, 2, 2, 2, 2, 3, 3, 5, 41, 809]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_41
    · exact prime_809
  · decide +kernel

private theorem prime_47885051 : Nat.Prime 47885051 := by
  apply verified 47885051 2 [2, 5, 5, 957701]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_957701
  · decide +kernel

private theorem prime_58113073 : Nat.Prime 58113073 := by
  apply verified 58113073 29 [2, 2, 2, 2, 3, 3, 3, 17, 41, 193]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_17
    · exact prime_41
    · exact prime_193
  · decide +kernel

private theorem prime_62675237 : Nat.Prime 62675237 := by
  apply verified 62675237 2 [2, 2, 13, 1205293]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_1205293
  · decide +kernel

private theorem prime_72906109 : Nat.Prime 72906109 := by
  apply verified 72906109 7 [2, 2, 3, 11, 601, 919]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_601
    · exact prime_919
  · decide +kernel

private theorem prime_96656723 : Nat.Prime 96656723 := by
  apply verified 96656723 2 [2, 47, 1028263]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_47
    · exact prime_1028263
  · decide +kernel

private theorem prime_101137213 : Nat.Prime 101137213 := by
  apply verified 101137213 13 [2, 2, 3, 3, 11, 127, 2011]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_127
    · exact prime_2011
  · decide +kernel

private theorem prime_105660133 : Nat.Prime 105660133 := by
  apply verified 105660133 2 [2, 2, 3, 8805011]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_8805011
  · decide +kernel

private theorem prime_232285523 : Nat.Prime 232285523 := by
  apply verified 232285523 2 [2, 7, 16591823]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_16591823
  · decide +kernel

private theorem prime_232452293 : Nat.Prime 232452293 := by
  apply verified 232452293 2 [2, 2, 58113073]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_58113073
  · decide +kernel

private theorem prime_294487079 : Nat.Prime 294487079 := by
  apply verified 294487079 17 [2, 23, 6401893]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_6401893
  · decide +kernel

private theorem prime_379144169 : Nat.Prime 379144169 := by
  apply verified 379144169 3 [2, 2, 2, 13, 191, 19087]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_191
    · exact prime_19087
  · decide +kernel

private theorem prime_498112057 : Nat.Prime 498112057 := by
  apply verified 498112057 10 [2, 2, 2, 3, 3, 13, 19, 37, 757]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_13
    · exact prime_19
    · exact prime_37
    · exact prime_757
  · decide +kernel

private theorem prime_743725201 : Nat.Prime 743725201 := by
  apply verified 743725201 11 [2, 2, 2, 2, 3, 5, 5, 619771]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_619771
  · decide +kernel

private theorem prime_854871637 : Nat.Prime 854871637 := by
  apply verified 854871637 2 [2, 2, 3, 19, 23, 163019]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_23
    · exact prime_163019
  · decide +kernel

private theorem prime_981886531 : Nat.Prime 981886531 := by
  apply verified 981886531 2 [2, 3, 5, 127, 257713]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_127
    · exact prime_257713
  · decide +kernel

private theorem prime_1000527599 : Nat.Prime 1000527599 := by
  apply verified 1000527599 7 [2, 7, 71, 71, 14177]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_71
    · exact prime_71
    · exact prime_14177
  · decide +kernel

private theorem prime_1001523179 : Nat.Prime 1001523179 := by
  apply verified 1001523179 2 [2, 23, 29, 37, 103, 197]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_29
    · exact prime_37
    · exact prime_103
    · exact prime_197
  · decide +kernel

private theorem prime_1213646557 : Nat.Prime 1213646557 := by
  apply verified 1213646557 5 [2, 2, 3, 101137213]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_101137213
  · decide +kernel

private theorem prime_1583717027 : Nat.Prime 1583717027 := by
  apply verified 1583717027 2 [2, 23, 23, 31, 109, 443]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_23
    · exact prime_31
    · exact prime_109
    · exact prime_443
  · decide +kernel

private theorem prime_1824179209 : Nat.Prime 1824179209 := by
  apply verified 1824179209 7 [2, 2, 2, 3, 19, 19, 311, 677]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_19
    · exact prime_311
    · exact prime_677
  · decide +kernel

private theorem prime_2413941289 : Nat.Prime 2413941289 := by
  apply verified 2413941289 34 [2, 2, 2, 3, 11, 11, 61, 13627]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_11
    · exact prime_61
    · exact prime_13627
  · decide +kernel

private theorem prime_2648359921 : Nat.Prime 2648359921 := by
  apply verified 2648359921 29 [2, 2, 2, 2, 3, 5, 67, 109, 1511]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_67
    · exact prime_109
    · exact prime_1511
  · decide +kernel

private theorem prime_2664097031 : Nat.Prime 2664097031 := by
  apply verified 2664097031 7 [2, 5, 7, 17, 521, 4297]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_17
    · exact prime_521
    · exact prime_4297
  · decide +kernel

private theorem prime_3765727153 : Nat.Prime 3765727153 := by
  apply verified 3765727153 7 [2, 2, 2, 2, 3, 3, 3, 11, 11, 61, 1181]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_11
    · exact prime_61
    · exact prime_1181
  · decide +kernel

private theorem prime_4795973261 : Nat.Prime 4795973261 := by
  apply verified 4795973261 2 [2, 2, 5, 13, 13, 89, 107, 149]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_13
    · exact prime_89
    · exact prime_107
    · exact prime_149
  · decide +kernel

private theorem prime_5353801183 : Nat.Prime 5353801183 := by
  apply verified 5353801183 5 [2, 3, 3, 2143, 138793]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_2143
    · exact prime_138793
  · decide +kernel

private theorem prime_5960866633 : Nat.Prime 5960866633 := by
  apply verified 5960866633 5 [2, 2, 2, 3, 7, 79, 449131]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_79
    · exact prime_449131
  · decide +kernel

private theorem prime_8803556117 : Nat.Prime 8803556117 := by
  apply verified 8803556117 2 [2, 2, 4409, 499181]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_4409
    · exact prime_499181
  · decide +kernel

private theorem prime_10460353199 : Nat.Prime 10460353199 := by
  apply verified 10460353199 7 [2, 17, 59, 163, 31991]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_59
    · exact prime_163
    · exact prime_31991
  · decide +kernel

private theorem prime_13360011167 : Nat.Prime 13360011167 := by
  apply verified 13360011167 5 [2, 2347, 2846189]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2347
    · exact prime_2846189
  · decide +kernel

private theorem prime_14425532687 : Nat.Prime 14425532687 := by
  apply verified 14425532687 5 [2, 53, 59, 67, 173, 199]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_53
    · exact prime_59
    · exact prime_67
    · exact prime_173
    · exact prime_199
  · decide +kernel

private theorem prime_17189128703 : Nat.Prime 17189128703 := by
  apply verified 17189128703 5 [2, 37, 232285523]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_37
    · exact prime_232285523
  · decide +kernel

private theorem prime_22434744889 : Nat.Prime 22434744889 := by
  apply verified 22434744889 11 [2, 2, 2, 3, 3, 31, 31, 324239]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_31
    · exact prime_31
    · exact prime_324239
  · decide +kernel

private theorem prime_23535794707 : Nat.Prime 23535794707 := by
  apply verified 23535794707 5 [2, 3, 23, 67, 661, 3851]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_67
    · exact prime_661
    · exact prime_3851
  · decide +kernel

private theorem prime_29178816413 : Nat.Prime 29178816413 := by
  apply verified 29178816413 2 [2, 2, 49999, 145897]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_49999
    · exact prime_145897
  · decide +kernel

private theorem prime_31381059607 : Nat.Prime 31381059607 := by
  apply verified 31381059607 3 [2, 3, 13, 1093, 368089]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_1093
    · exact prime_368089
  · decide +kernel

private theorem prime_44594137339 : Nat.Prime 44594137339 := by
  apply verified 44594137339 2 [2, 3, 27337, 271879]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_27337
    · exact prime_271879
  · decide +kernel

private theorem prime_46050353857 : Nat.Prime 46050353857 := by
  apply verified 46050353857 11 [2, 2, 2, 2, 2, 2, 3, 3, 13, 6149887]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_13
    · exact prime_6149887
  · decide +kernel

private theorem prime_86950696619 : Nat.Prime 86950696619 := by
  apply verified 86950696619 2 [2, 41, 41, 167, 251, 617]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_41
    · exact prime_41
    · exact prime_167
    · exact prime_251
    · exact prime_617
  · decide +kernel

private theorem prime_93434300327 : Nat.Prime 93434300327 := by
  apply verified 93434300327 5 [2, 19, 601, 4091177]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_601
    · exact prime_4091177
  · decide +kernel

private theorem prime_99810171997 : Nat.Prime 99810171997 := by
  apply verified 99810171997 2 [2, 2, 3, 17, 257, 1903757]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_257
    · exact prime_1903757
  · decide +kernel

private theorem prime_140073863861 : Nat.Prime 140073863861 := by
  apply verified 140073863861 2 [2, 2, 5, 7, 1000527599]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_1000527599
  · decide +kernel

private theorem prime_174632003473 : Nat.Prime 174632003473 := by
  apply verified 174632003473 5 [2, 2, 2, 2, 3, 229, 337, 47143]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_229
    · exact prime_337
    · exact prime_47143
  · decide +kernel

private theorem prime_282429536483 : Nat.Prime 282429536483 := by
  apply verified 282429536483 2 [2, 17, 97, 193, 577, 769]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_97
    · exact prime_193
    · exact prime_577
    · exact prime_769
  · decide +kernel

private theorem prime_564463041061 : Nat.Prime 564463041061 := by
  apply verified 564463041061 17 [2, 2, 3, 5, 4231, 2223521]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_4231
    · exact prime_2223521
  · decide +kernel

private theorem prime_693236134999 : Nat.Prime 693236134999 := by
  apply verified 693236134999 7 [2, 3, 3, 11, 8951, 391151]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_8951
    · exact prime_391151
  · decide +kernel

private theorem prime_726943341877 : Nat.Prime 726943341877 := by
  apply verified 726943341877 2 [2, 2, 3, 37, 271, 6041549]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_271
    · exact prime_6041549
  · decide +kernel

private theorem prime_734451125189 : Nat.Prime 734451125189 := by
  apply verified 734451125189 2 [2, 2, 11, 17, 981886531]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_17
    · exact prime_981886531
  · decide +kernel

private theorem prime_1211916408667 : Nat.Prime 1211916408667 := by
  apply verified 1211916408667 14 [2, 3, 189187, 1067653]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_189187
    · exact prime_1067653
  · decide +kernel

private theorem prime_1527727414547 : Nat.Prime 1527727414547 := by
  apply verified 1527727414547 2 [2, 29, 73, 11833, 30493]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_73
    · exact prime_11833
    · exact prime_30493
  · decide +kernel

private theorem prime_1960867924711 : Nat.Prime 1960867924711 := by
  apply verified 1960867924711 11 [2, 3, 5, 34603, 1888919]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_34603
    · exact prime_1888919
  · decide +kernel

private theorem prime_2541865828331 : Nat.Prime 2541865828331 := by
  apply verified 2541865828331 2 [2, 5, 53, 4795973261]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_53
    · exact prime_4795973261
  · decide +kernel

private theorem prime_3917201164447 : Nat.Prime 3917201164447 := by
  apply verified 3917201164447 3 [2, 3, 86453, 7551697]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_86453
    · exact prime_7551697
  · decide +kernel

private theorem prime_5091715167131 : Nat.Prime 5091715167131 := by
  apply verified 5091715167131 2 [2, 5, 17, 23, 59, 22071677]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_23
    · exact prime_59
    · exact prime_22071677
  · decide +kernel

private theorem prime_83435780060209 : Nat.Prime 83435780060209 := by
  apply verified 83435780060209 7 [2, 2, 2, 2, 3, 3, 3, 3, 53, 109, 263, 42373]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_53
    · exact prime_109
    · exact prime_263
    · exact prime_42373
  · decide +kernel

private theorem prime_110133112994711 : Nat.Prime 110133112994711 := by
  apply verified 110133112994711 7 [2, 5, 13, 991, 854871637]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_991
    · exact prime_854871637
  · decide +kernel

private theorem prime_199679309757203 : Nat.Prime 199679309757203 := by
  apply verified 199679309757203 2 [2, 11, 37, 647, 379144169]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_37
    · exact prime_647
    · exact prime_379144169
  · decide +kernel

private theorem prime_308836698141971 : Nat.Prime 308836698141971 := by
  apply verified 308836698141971 2 [2, 5, 823, 6263, 5991653]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_823
    · exact prime_6263
    · exact prime_5991653
  · decide +kernel

private theorem prime_342348775596283 : Nat.Prime 342348775596283 := by
  apply verified 342348775596283 2 [2, 3, 7, 13, 13, 89, 179, 3027539]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_13
    · exact prime_89
    · exact prime_179
    · exact prime_3027539
  · decide +kernel

private theorem prime_363458505728701 : Nat.Prime 363458505728701 := by
  apply verified 363458505728701 6 [2, 2, 3, 3, 3, 5, 5, 181, 743725201]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_181
    · exact prime_743725201
  · decide +kernel

private theorem prime_402546032623057 : Nat.Prime 402546032623057 := by
  apply verified 402546032623057 13 [2, 2, 2, 2, 3, 7, 167, 1811, 3961333]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_167
    · exact prime_1811
    · exact prime_3961333
  · decide +kernel

private theorem prime_419460012167869 : Nat.Prime 419460012167869 := by
  apply verified 419460012167869 2 [2, 2, 3, 3, 7, 859, 5081, 381371]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_859
    · exact prime_5081
    · exact prime_381371
  · decide +kernel

private theorem prime_560088668384411 : Nat.Prime 560088668384411 := by
  apply verified 560088668384411 2 [2, 5, 11, 5091715167131]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_5091715167131
  · decide +kernel

private theorem prime_617673396283943 : Nat.Prime 617673396283943 := by
  apply verified 617673396283943 5 [2, 308836698141971]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_308836698141971
  · decide +kernel

private theorem prime_926510094425921 : Nat.Prime 926510094425921 := by
  apply verified 926510094425921 7 [2, 2, 2, 2, 2, 2, 5, 17, 41, 193, 21523361]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_41
    · exact prime_193
    · exact prime_21523361
  · decide +kernel

private theorem prime_1058661220746859 : Nat.Prime 1058661220746859 := by
  apply verified 1058661220746859 2 [2, 3, 2399, 45869, 1603453]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2399
    · exact prime_45869
    · exact prime_1603453
  · decide +kernel

private theorem prime_2131265853015757 : Nat.Prime 2131265853015757 := by
  apply verified 2131265853015757 2 [2, 2, 3, 5869159, 30260807]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5869159
    · exact prime_30260807
  · decide +kernel

private theorem prime_4897654675680001 : Nat.Prime 4897654675680001 := by
  apply verified 4897654675680001 69 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 5, 5, 13, 19, 41309503]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_19
    · exact prime_41309503
  · decide +kernel

private theorem prime_38883791446877171 : Nat.Prime 38883791446877171 := by
  apply verified 38883791446877171 2 [2, 5, 31, 181, 571, 1213646557]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_31
    · exact prime_181
    · exact prime_571
    · exact prime_1213646557
  · decide +kernel

private theorem prime_41081853071553961 : Nat.Prime 41081853071553961 := by
  apply verified 41081853071553961 11 [2, 2, 2, 3, 5, 342348775596283]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_342348775596283
  · decide +kernel

private theorem prime_144542918285300809 : Nat.Prime 144542918285300809 := by
  apply verified 144542918285300809 11 [2, 2, 2, 3, 3, 3, 7, 13, 19, 37, 461, 22690571]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_19
    · exact prime_37
    · exact prime_461
    · exact prime_22690571
  · decide +kernel

private theorem prime_149188609711102991 : Nat.Prime 149188609711102991 := by
  apply verified 149188609711102991 21 [2, 5, 7, 2131265853015757]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_2131265853015757
  · decide +kernel

private theorem prime_298377219422205983 : Nat.Prime 298377219422205983 := by
  apply verified 298377219422205983 5 [2, 149188609711102991]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_149188609711102991
  · decide +kernel

private theorem prime_368414104819906933 : Nat.Prime 368414104819906933 := by
  apply verified 368414104819906933 6 [2, 2, 3, 29, 1058661220746859]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_1058661220746859
  · decide +kernel

private theorem prime_380808546861411923 : Nat.Prime 380808546861411923 := by
  apply verified 380808546861411923 2 [2, 11, 43, 402546032623057]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_43
    · exact prime_402546032623057
  · decide +kernel

private theorem prime_450283905890997359 : Nat.Prime 450283905890997359 := by
  apply verified 450283905890997359 11 [2, 17, 6907, 30593, 62675237]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_6907
    · exact prime_30593
    · exact prime_62675237
  · decide +kernel

private theorem prime_489769993189671059 : Nat.Prime 489769993189671059 := by
  apply verified 489769993189671059 2 [2, 59, 181, 3847, 5960866633]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_59
    · exact prime_181
    · exact prime_3847
    · exact prime_5960866633
  · decide +kernel

private theorem prime_3747607031112307667 : Nat.Prime 3747607031112307667 := by
  apply verified 3747607031112307667 2 [2, 53, 252401, 140073863861]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_53
    · exact prime_252401
    · exact prime_140073863861
  · decide +kernel

private theorem prime_36472996377170786399 : Nat.Prime 36472996377170786399 := by
  apply verified 36472996377170786399 7 [2, 7, 67, 38883791446877171]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_67
    · exact prime_38883791446877171
  · decide +kernel

private theorem prime_59366977725327601727 : Nat.Prime 59366977725327601727 := by
  apply verified 59366977725327601727 5 [2, 29, 261301, 3917201164447]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_261301
    · exact prime_3917201164447
  · decide +kernel

private theorem prime_131051111298257135591 : Nat.Prime 131051111298257135591 := by
  apply verified 131051111298257135591 7 [2, 5, 11, 29, 41081853071553961]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_29
    · exact prime_41081853071553961
  · decide +kernel

private theorem prime_262102222596514271183 : Nat.Prime 262102222596514271183 := by
  apply verified 262102222596514271183 5 [2, 131051111298257135591]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_131051111298257135591
  · decide +kernel

private theorem prime_10151515775922208472731 : Nat.Prime 10151515775922208472731 := by
  apply verified 10151515775922208472731 13 [2, 3, 5, 11, 11, 571, 4897654675680001]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_11
    · exact prime_571
    · exact prime_4897654675680001
  · decide +kernel

private theorem prime_105293313660391861035901 : Nat.Prime 105293313660391861035901 := by
  apply verified 105293313660391861035901 10 [2, 2, 3, 5, 5, 11, 29, 43, 61, 419460012167869]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_29
    · exact prime_43
    · exact prime_61
    · exact prime_419460012167869
  · decide +kernel

private theorem prime_13903636659307315203726263 : Nat.Prime 13903636659307315203726263 := by
  apply verified 13903636659307315203726263 5 [2, 23298757, 298377219422205983]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_23298757
    · exact prime_298377219422205983
  · decide +kernel

private theorem prime_19383245667680019896796719 : Nat.Prime 19383245667680019896796719 := by
  apply verified 19383245667680019896796719 13 [2, 7, 11, 17, 131, 22853, 280921, 8803556117]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_17
    · exact prime_131
    · exact prime_22853
    · exact prime_280921
    · exact prime_8803556117
  · decide +kernel

private theorem prime_174594092557246397524975377421 : Nat.Prime 174594092557246397524975377421 := by
  apply verified 174594092557246397524975377421 7 [2, 2, 3, 3, 5, 95549, 10151515775922208472731]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_95549
    · exact prime_10151515775922208472731
  · decide +kernel

private theorem row_2 : Row 2 := by
  apply rowOfFactors 2 [2, 3, 5]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
  · decide +kernel

private theorem row_3 : Row 3 := by
  apply rowOfFactors 3 [2, 2, 2, 3, 23]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_23
  · decide +kernel

private theorem row_4 : Row 4 := by
  apply rowOfFactors 4 [2, 3, 7, 11, 13]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_13
  · decide +kernel

private theorem row_5 : Row 5 := by
  apply rowOfFactors 5 [2, 2, 2, 2, 3, 5, 239]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_239
  · decide +kernel

private theorem row_6 : Row 6 := by
  apply rowOfFactors 6 [2, 3, 5, 5, 11, 11, 29]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_11
    · exact prime_29
  · decide +kernel

private theorem row_7 : Row 7 := by
  apply rowOfFactors 7 [2, 2, 2, 3, 7, 13, 37, 59]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_37
    · exact prime_59
  · decide +kernel

private theorem row_8 : Row 8 := by
  apply rowOfFactors 8 [2, 3, 79, 83, 1093]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_79
    · exact prime_83
    · exact prime_1093
  · decide +kernel

private theorem row_9 : Row 9 := by
  apply rowOfFactors 9 [2, 2, 2, 2, 2, 3, 5, 11, 41, 1789]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_41
    · exact prime_1789
  · decide +kernel

private theorem row_10 : Row 10 := by
  apply rowOfFactors 10 [2, 3, 5, 7, 7, 13, 241, 757]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_241
    · exact prime_757
  · decide +kernel

private theorem row_11 : Row 11 := by
  apply rowOfFactors 11 [2, 2, 2, 3, 11, 11, 47, 61, 3769]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_11
    · exact prime_47
    · exact prime_61
    · exact prime_3769
  · decide +kernel

private theorem row_12 : Row 12 := by
  apply rowOfFactors 12 [2, 3, 17, 23, 43, 727, 3851]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_23
    · exact prime_43
    · exact prime_727
    · exact prime_3851
  · decide +kernel

private theorem row_13 : Row 13 := by
  apply rowOfFactors 13 [2, 2, 2, 2, 3, 5, 7, 13, 73, 359, 4441]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_73
    · exact prime_359
    · exact prime_4441
  · decide +kernel

private theorem row_14 : Row 14 := by
  apply rowOfFactors 14 [2, 3, 5, 11, 19, 23, 199, 797161]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_19
    · exact prime_23
    · exact prime_199
    · exact prime_797161
  · decide +kernel

private theorem row_15 : Row 15 := by
  apply rowOfFactors 15 [2, 2, 2, 3, 547, 1093, 1607, 8929]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_547
    · exact prime_1093
    · exact prime_1607
    · exact prime_8929
  · decide +kernel

private theorem row_16 : Row 16 := by
  apply rowOfFactors 16 [2, 3, 7, 11, 11, 13, 937, 4561, 6563]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_13
    · exact prime_937
    · exact prime_4561
    · exact prime_6563
  · decide +kernel

private theorem row_17 : Row 17 := by
  apply rowOfFactors 17 [2, 2, 2, 2, 2, 2, 3, 5, 17, 41, 193, 1429, 90371]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_17
    · exact prime_41
    · exact prime_193
    · exact prime_1429
    · exact prime_90371
  · decide +kernel

private theorem row_18 : Row 18 := by
  apply rowOfFactors 18 [2, 3, 5, 31, 127, 1871, 19681, 34511]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_31
    · exact prime_127
    · exact prime_1871
    · exact prime_19681
    · exact prime_34511
  · decide +kernel

private theorem row_19 : Row 19 := by
  apply rowOfFactors 19 [2, 2, 2, 3, 7, 11, 13, 19, 37, 757, 105660133]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_19
    · exact prime_37
    · exact prime_757
    · exact prime_105660133
  · decide +kernel

private theorem row_20 : Row 20 := by
  apply rowOfFactors 20 [2, 3, 137, 431, 1597, 59051, 363889]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_137
    · exact prime_431
    · exact prime_1597
    · exact prime_59051
    · exact prime_363889
  · decide +kernel

private theorem row_21 : Row 21 := by
  apply rowOfFactors 21 [2, 2, 2, 2, 3, 5, 5, 11, 11, 61, 1181, 10460353199]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_11
    · exact prime_61
    · exact prime_1181
    · exact prime_10460353199
  · decide +kernel

private theorem row_22 : Row 22 := by
  apply rowOfFactors 22 [2, 3, 5, 7, 13, 71, 499, 1093, 25307, 368089]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_71
    · exact prime_499
    · exact prime_1093
    · exact prime_25307
    · exact prime_368089
  · decide +kernel

private theorem row_23 : Row 23 := by
  apply rowOfFactors 23 [2, 2, 2, 3, 23, 67, 661, 3851, 19031, 4946833]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_67
    · exact prime_661
    · exact prime_3851
    · exact prime_19031
    · exact prime_4946833
  · decide +kernel

private theorem row_24 : Row 24 := by
  apply rowOfFactors 24 [2, 3, 11, 47, 113, 4703, 48313, 1001523179]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_47
    · exact prime_113
    · exact prime_4703
    · exact prime_48313
    · exact prime_1001523179
  · decide +kernel

private theorem row_25 : Row 25 := by
  apply rowOfFactors 25 [2, 2, 2, 2, 2, 3, 5, 7, 13, 23, 23, 37, 41, 73, 6481, 43288643]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_23
    · exact prime_23
    · exact prime_37
    · exact prime_41
    · exact prime_73
    · exact prime_6481
    · exact prime_43288643
  · decide +kernel

private theorem row_26 : Row 26 := by
  apply rowOfFactors 26 [2, 3, 5, 5, 11, 11, 197, 8093, 8951, 63773, 391151]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_11
    · exact prime_197
    · exact prime_8093
    · exact prime_8951
    · exact prime_63773
    · exact prime_391151
  · decide +kernel

private theorem row_27 : Row 27 := by
  apply rowOfFactors 27 [2, 2, 2, 3, 383, 743, 398581, 797161, 26797007]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_383
    · exact prime_743
    · exact prime_398581
    · exact prime_797161
    · exact prime_26797007
  · decide +kernel

private theorem row_28 : Row 28 := by
  apply rowOfFactors 28 [2, 3, 7, 13, 17, 109, 433, 757, 8209, 40193, 4782971]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_17
    · exact prime_109
    · exact prime_433
    · exact prime_757
    · exact prime_8209
    · exact prime_40193
    · exact prime_4782971
  · decide +kernel

private theorem row_29 : Row 29 := by
  apply rowOfFactors 29 [2, 2, 2, 2, 3, 5, 11, 29, 467, 547, 1093, 16493, 13360011167]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_29
    · exact prime_467
    · exact prime_547
    · exact prime_1093
    · exact prime_16493
    · exact prime_13360011167
  · decide +kernel

private theorem row_30 : Row 30 := by
  apply rowOfFactors 30 [2, 3, 5, 59, 28537, 2869781, 14348909, 20381027]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_59
    · exact prime_28537
    · exact prime_2869781
    · exact prime_14348909
    · exact prime_20381027
  · decide +kernel

private theorem row_31 : Row 31 := by
  apply rowOfFactors 31 [2, 2, 2, 3, 7, 11, 11, 13, 31, 61, 271, 4561, 617673396283943]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_13
    · exact prime_31
    · exact prime_61
    · exact prime_271
    · exact prime_4561
    · exact prime_617673396283943
  · decide +kernel

private theorem row_32 : Row 32 := by
  apply rowOfFactors 32 [2, 3, 19, 19, 89, 683, 102673, 119243, 483671, 4404047]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_19
    · exact prime_89
    · exact prime_683
    · exact prime_102673
    · exact prime_119243
    · exact prime_483671
    · exact prime_4404047
  · decide +kernel

private theorem row_33 : Row 33 := by
  apply rowOfFactors 33 [2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 41, 193, 59497, 21523361, 93434300327]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_17
    · exact prime_41
    · exact prime_193
    · exact prime_59497
    · exact prime_21523361
    · exact prime_93434300327
  · decide +kernel

private theorem row_34 : Row 34 := by
  apply rowOfFactors 34 [2, 3, 5, 7, 11, 13, 23, 29, 47, 3851, 94747, 335429, 2413941289]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_23
    · exact prime_29
    · exact prime_47
    · exact prime_3851
    · exact prime_94747
    · exact prime_335429
    · exact prime_2413941289
  · decide +kernel

private theorem row_35 : Row 35 := by
  apply rowOfFactors 35 [2, 2, 2, 3, 103, 307, 1021, 1871, 32749, 34511, 1527727414547]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_103
    · exact prime_307
    · exact prime_1021
    · exact prime_1871
    · exact prime_32749
    · exact prime_34511
    · exact prime_1527727414547
  · decide +kernel

private theorem row_36 : Row 36 := by
  apply rowOfFactors 36 [2, 3, 11, 11, 23, 59, 71, 283, 1093, 3617, 4657, 23203, 2664097031]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_11
    · exact prime_23
    · exact prime_59
    · exact prime_71
    · exact prime_283
    · exact prime_1093
    · exact prime_3617
    · exact prime_4657
    · exact prime_23203
    · exact prime_2664097031
  · decide +kernel

private theorem row_37 : Row 37 := by
  apply rowOfFactors 37 [2, 2, 2, 2, 3, 5, 7, 13, 19, 37, 73, 757, 530713, 450283905890997359]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_19
    · exact prime_37
    · exact prime_73
    · exact prime_757
    · exact prime_530713
    · exact prime_450283905890997359
  · decide +kernel

private theorem row_38 : Row 38 := by
  apply rowOfFactors 38 [2, 3, 5, 97, 1129, 10613, 13097927, 232452293, 17189128703]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_97
    · exact prime_1129
    · exact prime_10613
    · exact prime_13097927
    · exact prime_232452293
    · exact prime_17189128703
  · decide +kernel

private theorem row_39 : Row 39 := by
  apply rowOfFactors 39 [2, 2, 2, 3, 11, 1597, 2851, 101917, 363889, 368414104819906933]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_1597
    · exact prime_2851
    · exact prime_101917
    · exact prime_363889
    · exact prime_368414104819906933
  · decide +kernel

private theorem row_40 : Row 40 := by
  apply rowOfFactors 40 [2, 3, 7, 13, 13, 313, 6553, 7333, 58027, 60089, 797161, 498112057]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_13
    · exact prime_313
    · exact prime_6553
    · exact prime_7333
    · exact prime_58027
    · exact prime_60089
    · exact prime_797161
    · exact prime_498112057
  · decide +kernel

private theorem row_41 : Row 41 := by
  apply rowOfFactors 41 [2, 2, 2, 2, 2, 3, 5, 5, 11, 11, 41, 61, 1181, 42521761, 36472996377170786399]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_11
    · exact prime_41
    · exact prime_61
    · exact prime_1181
    · exact prime_42521761
    · exact prime_36472996377170786399
  · decide +kernel

private theorem row_42 : Row 42 := by
  apply rowOfFactors 42 [2, 3, 5, 83, 1709, 3719, 1224149, 2526913, 2812679, 86950696619]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_83
    · exact prime_1709
    · exact prime_3719
    · exact prime_1224149
    · exact prime_2526913
    · exact prime_2812679
    · exact prime_86950696619
  · decide +kernel

private theorem row_43 : Row 43 := by
  apply rowOfFactors 43 [2, 2, 2, 3, 7, 7, 13, 37, 43, 547, 1093, 2269, 106331, 368089, 83435780060209]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_37
    · exact prime_43
    · exact prime_547
    · exact prime_1093
    · exact prime_2269
    · exact prime_106331
    · exact prime_368089
    · exact prime_83435780060209
  · decide +kernel

private theorem row_44 : Row 44 := by
  apply rowOfFactors 44 [2, 3, 11, 17, 211, 431, 795323, 31381059607, 380808546861411923]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_17
    · exact prime_211
    · exact prime_431
    · exact prime_795323
    · exact prime_31381059607
    · exact prime_380808546861411923
  · decide +kernel

private theorem row_45 : Row 45 := by
  apply rowOfFactors 45 [2, 2, 2, 2, 3, 5, 23, 67, 167, 251, 661, 911, 3851, 5501, 21061, 27361, 134257, 570461]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_23
    · exact prime_67
    · exact prime_167
    · exact prime_251
    · exact prime_661
    · exact prime_911
    · exact prime_3851
    · exact prime_5501
    · exact prime_21061
    · exact prime_27361
    · exact prime_134257
    · exact prime_570461
  · decide +kernel

private theorem row_46 : Row 46 := by
  apply rowOfFactors 46 [2, 3, 5, 5, 7, 11, 11, 13, 53, 181, 419, 659, 757, 919, 1621, 4561, 927001, 3765727153]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_13
    · exact prime_53
    · exact prime_181
    · exact prime_419
    · exact prime_659
    · exact prime_757
    · exact prime_919
    · exact prime_1621
    · exact prime_4561
    · exact prime_927001
    · exact prime_3765727153
  · decide +kernel

private theorem row_47 : Row 47 := by
  apply rowOfFactors 47 [2, 2, 2, 3, 23, 47, 46919, 9303479, 1001523179, 2648359921, 23535794707]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_47
    · exact prime_46919
    · exact prime_9303479
    · exact prime_1001523179
    · exact prime_2648359921
    · exact prime_23535794707
  · decide +kernel

private theorem row_48 : Row 48 := by
  apply rowOfFactors 48 [2, 3, 31, 1223, 6679, 21997, 1364071, 5112661, 96656723, 282429536483]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_1223
    · exact prime_6679
    · exact prime_21997
    · exact prime_1364071
    · exact prime_5112661
    · exact prime_96656723
    · exact prime_282429536483
  · decide +kernel

private theorem row_49 : Row 49 := by
  apply rowOfFactors 49 [2, 2, 2, 2, 2, 2, 3, 5, 7, 11, 13, 17, 41, 73, 83, 97, 193, 577, 769, 6481, 262102222596514271183]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_17
    · exact prime_41
    · exact prime_73
    · exact prime_83
    · exact prime_97
    · exact prime_193
    · exact prime_577
    · exact prime_769
    · exact prime_6481
    · exact prime_262102222596514271183
  · decide +kernel

private theorem row_50 : Row 50 := by
  apply rowOfFactors 50 [2, 3, 5, 19, 107, 491, 1093, 4019, 8233, 51157, 131713, 1583717027, 44594137339]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_19
    · exact prime_107
    · exact prime_491
    · exact prime_1093
    · exact prime_4019
    · exact prime_8233
    · exact prime_51157
    · exact prime_131713
    · exact prime_1583717027
    · exact prime_44594137339
  · decide +kernel

private theorem row_51 : Row 51 := by
  apply rowOfFactors 51 [2, 2, 2, 3, 11, 11, 61, 151, 157, 8951, 391151, 22996651, 37742399, 363458505728701]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_11
    · exact prime_61
    · exact prime_151
    · exact prime_157
    · exact prime_8951
    · exact prime_391151
    · exact prime_22996651
    · exact prime_37742399
    · exact prime_363458505728701
  · decide +kernel

private theorem row_52 : Row 52 := by
  apply rowOfFactors 52 [2, 3, 7, 7, 13, 401, 1033, 1871, 12853, 34511, 125231, 99810171997, 2541865828331]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_401
    · exact prime_1033
    · exact prime_1871
    · exact prime_12853
    · exact prime_34511
    · exact prime_125231
    · exact prime_99810171997
    · exact prime_2541865828331
  · decide +kernel

private theorem row_53 : Row 53 := by
  apply rowOfFactors 53 [2, 2, 2, 2, 3, 5, 53, 398581, 797161, 4795973261, 19383245667680019896796719]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_53
    · exact prime_398581
    · exact prime_797161
    · exact prime_4795973261
    · exact prime_19383245667680019896796719
  · decide +kernel

private theorem row_54 : Row 54 := by
  apply rowOfFactors 54 [2, 3, 5, 11, 43, 107, 2693, 24169, 13170403, 693236134999, 3747607031112307667]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_43
    · exact prime_107
    · exact prime_2693
    · exact prime_24169
    · exact prime_13170403
    · exact prime_693236134999
    · exact prime_3747607031112307667
  · decide +kernel

private theorem row_55 : Row 55 := by
  apply rowOfFactors 55 [2, 2, 2, 3, 7, 13, 19, 37, 109, 433, 757, 8209, 19441, 19927, 2938489, 59366977725327601727]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_19
    · exact prime_37
    · exact prime_109
    · exact prime_433
    · exact prime_757
    · exact prime_8209
    · exact prime_19441
    · exact prime_19927
    · exact prime_2938489
    · exact prime_59366977725327601727
  · decide +kernel

private theorem row_56 : Row 56 := by
  apply rowOfFactors 56 [2, 3, 11, 11, 11, 23, 131, 1321, 3851, 4273, 5353801183, 174632003473, 560088668384411]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_11
    · exact prime_11
    · exact prime_23
    · exact prime_131
    · exact prime_1321
    · exact prime_3851
    · exact prime_4273
    · exact prime_5353801183
    · exact prime_174632003473
    · exact prime_560088668384411
  · decide +kernel

private theorem row_57 : Row 57 := by
  apply rowOfFactors 57 [2, 2, 2, 2, 2, 3, 5, 29, 41, 47, 71, 547, 1093, 16493, 430697, 575053, 647753, 1449479, 564463041061]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_29
    · exact prime_41
    · exact prime_47
    · exact prime_71
    · exact prime_547
    · exact prime_1093
    · exact prime_16493
    · exact prime_430697
    · exact prime_575053
    · exact prime_647753
    · exact prime_1449479
    · exact prime_564463041061
  · decide +kernel

private theorem row_58 : Row 58 := by
  apply rowOfFactors 58 [2, 3, 5, 7, 13, 23, 101, 229, 1597, 7103, 248749, 363889, 4159349, 1824179209, 1960867924711]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_23
    · exact prime_101
    · exact prime_229
    · exact prime_1597
    · exact prime_7103
    · exact prime_248749
    · exact prime_363889
    · exact prime_4159349
    · exact prime_1824179209
    · exact prime_1960867924711
  · decide +kernel

private theorem row_59 : Row 59 := by
  apply rowOfFactors 59 [2, 2, 2, 3, 11, 59, 227, 523, 6091, 28537, 231349, 5385997, 20381027, 33648623, 726943341877]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_59
    · exact prime_227
    · exact prime_523
    · exact prime_6091
    · exact prime_28537
    · exact prime_231349
    · exact prime_5385997
    · exact prime_20381027
    · exact prime_33648623
    · exact prime_726943341877
  · decide +kernel

private theorem row_60 : Row 60 := by
  apply rowOfFactors 60 [2, 3, 17, 263, 449, 343081, 1336579, 14425532687, 46050353857, 489769993189671059]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_263
    · exact prime_449
    · exact prime_343081
    · exact prime_1336579
    · exact prime_14425532687
    · exact prime_46050353857
    · exact prime_489769993189671059
  · decide +kernel

private theorem row_61 : Row 61 := by
  apply rowOfFactors 61 [2, 2, 2, 2, 3, 5, 5, 7, 11, 11, 13, 31, 37, 61, 73, 179, 271, 1181, 1319, 4561, 47763361, 72906109, 199679309757203]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_13
    · exact prime_31
    · exact prime_37
    · exact prime_61
    · exact prime_73
    · exact prime_179
    · exact prime_271
    · exact prime_1181
    · exact prime_1319
    · exact prime_4561
    · exact prime_47763361
    · exact prime_72906109
    · exact prime_199679309757203
  · decide +kernel

private theorem row_62 : Row 62 := by
  apply rowOfFactors 62 [2, 3, 5, 29, 29, 419491, 603901, 294487079, 734451125189, 105293313660391861035901]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_29
    · exact prime_29
    · exact prime_419491
    · exact prime_603901
    · exact prime_294487079
    · exact prime_734451125189
    · exact prime_105293313660391861035901
  · decide +kernel

private theorem row_63 : Row 63 := by
  apply rowOfFactors 63 [2, 2, 2, 3, 191, 431, 683, 6883, 102673, 4404047, 22434744889, 13903636659307315203726263]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_191
    · exact prime_431
    · exact prime_683
    · exact prime_6883
    · exact prime_102673
    · exact prime_4404047
    · exact prime_22434744889
    · exact prime_13903636659307315203726263
  · decide +kernel

private theorem row_64 : Row 64 := by
  apply rowOfFactors 64 [2, 3, 7, 11, 13, 139, 337, 757, 1093, 29209, 368089, 26892769, 1211916408667, 144542918285300809]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_139
    · exact prime_337
    · exact prime_757
    · exact prime_1093
    · exact prime_29209
    · exact prime_368089
    · exact prime_26892769
    · exact prime_1211916408667
    · exact prime_144542918285300809
  · decide +kernel

private theorem row_65 : Row 65 := by
  apply rowOfFactors 65 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 41, 59, 193, 21523361, 926510094425921, 174594092557246397524975377421]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_17
    · exact prime_41
    · exact prime_59
    · exact prime_193
    · exact prime_21523361
    · exact prime_926510094425921
    · exact prime_174594092557246397524975377421
  · decide +kernel

private theorem row_66 : Row 66 := by
  apply rowOfFactors 66 [2, 3, 5, 5, 11, 11, 131, 317, 601, 797161, 3701101, 4643671, 47885051, 29178816413, 110133112994711]
  · decide
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_11
    · exact prime_131
    · exact prime_317
    · exact prime_601
    · exact prime_797161
    · exact prime_3701101
    · exact prime_4643671
    · exact prime_47885051
    · exact prime_29178816413
    · exact prime_110133112994711
  · decide +kernel

theorem classification : A350905CofactorResearch.SmallList := by
  apply assemble
  intro s lo hi
  interval_cases s
  · exact row_2
  · exact row_3
  · exact row_4
  · exact row_5
  · exact row_6
  · exact row_7
  · exact row_8
  · exact row_9
  · exact row_10
  · exact row_11
  · exact row_12
  · exact row_13
  · exact row_14
  · exact row_15
  · exact row_16
  · exact row_17
  · exact row_18
  · exact row_19
  · exact row_20
  · exact row_21
  · exact row_22
  · exact row_23
  · exact row_24
  · exact row_25
  · exact row_26
  · exact row_27
  · exact row_28
  · exact row_29
  · exact row_30
  · exact row_31
  · exact row_32
  · exact row_33
  · exact row_34
  · exact row_35
  · exact row_36
  · exact row_37
  · exact row_38
  · exact row_39
  · exact row_40
  · exact row_41
  · exact row_42
  · exact row_43
  · exact row_44
  · exact row_45
  · exact row_46
  · exact row_47
  · exact row_48
  · exact row_49
  · exact row_50
  · exact row_51
  · exact row_52
  · exact row_53
  · exact row_54
  · exact row_55
  · exact row_56
  · exact row_57
  · exact row_58
  · exact row_59
  · exact row_60
  · exact row_61
  · exact row_62
  · exact row_63
  · exact row_64
  · exact row_65
  · exact row_66

end BinomialCofactors


namespace A350905Classification
open A350905CofactorResearch (criterion cofactor_divisor)

/-- The case c=1 and b=0 would allow every prime by writing n=1*n. -/
def HasSmallCofactor (n : ℕ) : Prop :=
  ∃ c b p : ℕ, 1 ≤ c ∧ c ≤ 64 ∧ b ≤ 2 ∧ 2 ≤ c+b ∧ Nat.Prime p ∧ n=c*p+b

set_option exponentiation.threshold 300 in
theorem classified (n : ℕ) :
    (3 ≤ n ∧ HasSmallCofactor n ∧ n.choose 3 ∣ (3^n-3).choose 2 ∧
      n.choose 3 ∣ (3^n-2).choose 3) ↔ n ∈ ([3,5,17,79,257] : List ℕ) := by
  constructor
  · rintro ⟨hn,⟨c,b,p,hc,h64,hb,hs,hp,en⟩,h⟩
    have red := cofactor_divisor n p c b hn hp hb hs en h
    have pass := (criterion n hn).mp h
    subst n
    exact BinomialCofactors.classification c b p hc h64 hb hs hp red hn pass
  · intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact ⟨by decide,⟨1,1,2,by decide⟩,(criterion 3 (by decide)).mpr (by decide)⟩
    · exact ⟨by decide,⟨1,2,3,by decide⟩,(criterion 5 (by decide)).mpr (by decide)⟩
    · exact ⟨by decide,⟨3,2,5,by decide⟩,(criterion 17 (by decide)).mpr (by decide)⟩
    · exact ⟨by decide,⟨6,1,13,by decide⟩,(criterion 79 (by decide)).mpr (by decide)⟩
    · have product : 257*(257-1)*(257-2) ∣ (3^(256+1)-3)*(3^(256+1)-4) := by
        rw [pow_succ]; decide
      exact ⟨by decide,⟨15,2,17,by decide⟩,(criterion 257 (by decide)).mpr product⟩

#print axioms classified
end A350905Classification

namespace BinomialPowerObstruction
open OMA.R_oeis_a350905_R1 (six_mul_choose_three two_mul_choose_two)

/-- This obstruction applies to either of the two sequences separately. -/
theorem avoids_triple
    (n l q : ℕ) (hn : 3 ≤ n) (hq : Nat.Prime q) (hqbig : 3 < q) (hl : l ∣ n)
    (noRoots : ∀ x : ZMod q, x^l ≠ 2 ∧ x^l ≠ 3 ∧ x^l ≠ 4)
    (member : n.choose 3 ∣ (3^n-3).choose 2 ∨ n.choose 3 ∣ (3^n-2).choose 3) :
    ¬q ∣ n*(n-1)*(n-2) := by
  intro contrary
  let _ : Fact q.Prime := ⟨hq⟩
  have tge : 27 ≤ 3^n := Nat.pow_le_pow_right (by decide : 0<3) hn
  rw [← six_mul_choose_three] at contrary
  have notSix : ¬q ∣ 6 := by
    intro hd
    rw [show 6=2*3 by decide] at hd
    rcases hq.dvd_mul.mp hd with h|h
    · have := Nat.le_of_dvd (by decide : 0<2) h; omega
    · have := Nat.le_of_dvd (by decide : 0<3) h; omega
  have qC := (hq.dvd_mul.mp contrary).resolve_left notSix
  obtain ⟨m,hm⟩ := hl
  have e : (3 : ZMod q)^n = ((3 : ZMod q)^m)^l := by rw [hm,Nat.mul_comm,pow_mul]
  have exclude := noRoots ((3 : ZMod q)^m)
  rw [← e] at exclude
  rcases member with ha|hb
  · have dv := (qC.trans ha).mul_left 2
    rw [two_mul_choose_two,show 3^n-3-1=3^n-4 by omega] at dv
    have hz := (ZMod.natCast_eq_zero_iff _ q).2 dv
    rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_pow] at hz
    norm_num only [Nat.cast_ofNat] at hz
    rcases mul_eq_zero.mp hz with h|h
    · exact exclude.2.1 (sub_eq_zero.mp h)
    · exact exclude.2.2 (sub_eq_zero.mp h)
  · have dv := (qC.trans hb).mul_left 6
    rw [six_mul_choose_three,show 3^n-2-1=3^n-3 by omega,show 3^n-2-2=3^n-4 by omega] at dv
    have hz := (ZMod.natCast_eq_zero_iff _ q).2 dv
    simp only [Nat.cast_mul,Nat.cast_sub (show 2≤3^n by omega),
      Nat.cast_sub (show 3≤3^n by omega),Nat.cast_sub (show 4≤3^n by omega),
      Nat.cast_pow,Nat.cast_ofNat,mul_eq_zero,sub_eq_zero] at hz
    rcases hz with (h|h)|h
    · exact exclude.1 h
    · exact exclude.2.1 h
    · exact exclude.2.2 h

#print axioms avoids_triple
end BinomialPowerObstruction
