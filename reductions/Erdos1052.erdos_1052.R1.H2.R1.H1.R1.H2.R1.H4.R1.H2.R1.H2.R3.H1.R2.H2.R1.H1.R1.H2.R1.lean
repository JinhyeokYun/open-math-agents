import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1_H1_R1

/-!
# The two exponent factorizations consume disjoint sets of large simple primes

Write a and b for the valuations of a candidate at 2 and 11. Each primitive
order from a/2 consumes two large simple primes, one in each Aurifeuillean
factor. Each prime divisor of a/2 outside the class one modulo 243 consumes a third prime. The positive Aurifeuillean factor would otherwise supply seven twice or lead to a forbidden prime successor. Each primitive order from b/2 consumes a further large simple prime.
The successor balance makes the two families disjoint. Prime-power orders
distinguish the primes inside each family. Arithmetic witnesses and Lucas
certificates show that every prime dividing b/2 is at least 151.

Every prime dividing a/2 also consumes a third large simple prime outside
the opposite seed. If the positive Aurifeuillean factor is composite, two
of its prime divisors have the original order. If it is prime, the sole
remaining progression forces one of its odd successor divisors to carry
an element of order 729. The uniqueness of a simple prime's supplier
separates those internal witnesses across distinct exponent primes.

For every further binary prime-power layer the Aurifeuillean factors switch sides. Their normalized quotients are coprime, large, and one modulo four. If both were minus one modulo eleven, two would have odd order modulo eleven. This yields three separately labelled large witnesses on every binary layer.

For the repeated exponent, the explicit geometric quotient at each prime-power
layer is at least 121^149 and is one modulo four and eleven. If it is
composite it gives two new seed primes. If it is prime its odd successor
part is squarefree and exceeds the entire product of admissible smaller
prime candidates, so it supplies a new internal prime as its second witness.

Every non-prime-power divisor of either half exponent supplies an additional distinct primitive prime. Squarefreeness implies that a prime shared by the evaluated cyclotomic factor and a proper lower layer would divide the entire seed twice.

For each finite set K of ordinary primes dividing n, define a completely multiplicative rational weight. It fixes 2 and 11. At any other prime p take the weight of p+1, multiplied by p/(p+1) precisely for p in K. This definition terminates because the prime factors of p+1 are smaller than p. Applying the weight to the exact unitary balance gives an explicitly computable upper bound on the weight of the binary seed. For the forced primes 3, 5, 7, 31, 43, 61, 127, 223, 241 and 967, the resulting normalized weight lies strictly between 1 and 86560627401005/86463597248512. The compulsory 241 and 967 are due to @Dolcruz and the compulsory 43 to the earlier exponent-eleven branch.

The remaining upper bound concerns the least prime divisor of the explicit integer Φₐ(4). In this family it is a simple prime dividing n, it has order a/2 for −4, and its predecessor is divisible by 6a. Consequently a uniform bound B on this prime implies a ≤ (B−1)/6. Conversely, a ≤ A bounds this prime by 2^A+1. A distinct prime carries the full order b/2 for −121 and its predecessor is divisible by 6b.

H1 is the two-prime statement for a binary prime-power layer. H2 retains
the resulting joint multiplicity bound in the uniform bound question.
The repeated-successor factor candidates were obtained from FactorDB, and
the binary and repeated prime bounds are 1811 and 151 respectively. Below 11,879,149,462 the binary exponent is twice a prime congruent to three modulo eight. The binary Lucas verifier is adapted from the existing repeated-prime branch.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1_H1_R1_H2_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one one_add_pow_dvd_of_odd_mul
   five_dvd_two_pow_add_one S_sq exists_prime_mod3 prod_eq_two_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)


set_option maxRecDepth 20000 in
private theorem p5059 : Nat.Prime 5059 := by
  apply prime_of_cert 5059 2 [2,3,3,281] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem p6353 : Nat.Prime 6353 := by
  apply prime_of_cert 6353 3 [2,2,2,2,397] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem p6977 : Nat.Prime 6977 := by
  apply prime_of_cert 6977 3 [2,2,2,2,2,2,109] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem p7321 : Nat.Prime 7321 := by
  apply prime_of_cert 7321 7 [2,2,2,3,5,61] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem p8861 : Nat.Prime 8861 := by
  apply prime_of_cert 8861 2 [2,2,5,443] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem p10657 : Nat.Prime 10657 := by
  apply prime_of_cert 10657 7 [2,2,2,2,2,3,3,37] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem p11959 : Nat.Prime 11959 := by
  apply prime_of_cert 11959 3 [2,3,1993] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem p13879 : Nat.Prime 13879 := by
  apply prime_of_cert 13879 6 [2,3,3,3,257] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem p17713 : Nat.Prime 17713 := by
  apply prime_of_cert 17713 7 [2,2,2,2,3,3,3,41] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem p17911 : Nat.Prime 17911 := by
  apply prime_of_cert 17911 3 [2,3,3,5,199] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem p20113 : Nat.Prime 20113 := by
  apply prime_of_cert 20113 10 [2,2,2,2,3,419] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem p21377 : Nat.Prime 21377 := by
  apply prime_of_cert 21377 3 [2,2,2,2,2,2,2,167] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem p23497 : Nat.Prime 23497 := by
  apply prime_of_cert 23497 5 [2,2,2,3,11,89] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem p29683 : Nat.Prime 29683 := by
  apply prime_of_cert 29683 11 [2,3,3,17,97] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem p33529 : Nat.Prime 33529 := by
  apply prime_of_cert 33529 7 [2,2,2,3,11,127] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem p37123 : Nat.Prime 37123 := by
  apply prime_of_cert 37123 3 [2,3,23,269] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem p46993 : Nat.Prime 46993 := by
  apply prime_of_cert 46993 5 [2,2,2,2,3,11,89] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem p51329 : Nat.Prime 51329 := by
  apply prime_of_cert 51329 3 [2,2,2,2,2,2,2,401] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem p125929 : Nat.Prime 125929 := by
  apply prime_of_cert 125929 13 [2,2,2,3,3,3,11,53] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem p177131 : Nat.Prime 177131 := by
  apply prime_of_cert 177131 2 [2,5,17713] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first
    | exact p17713
    | norm_num

set_option maxRecDepth 20000 in
private theorem p192553 : Nat.Prime 192553 := by
  apply prime_of_cert 192553 5 [2,2,2,3,71,113] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem p228511 : Nat.Prime 228511 := by
  apply prime_of_cert 228511 3 [2,3,3,5,2539] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem p251857 : Nat.Prime 251857 := by
  apply prime_of_cert 251857 13 [2,2,2,2,3,3,3,11,53] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem p715189 : Nat.Prime 715189 := by
  apply prime_of_cert 715189 7 [2,2,3,107,557] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem p850177 : Nat.Prime 850177 := by
  apply prime_of_cert 850177 5 [2,2,2,2,2,2,2,2,3,3,3,3,41] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem p6304673 : Nat.Prime 6304673 := by
  apply prime_of_cert 6304673 3 [2,2,2,2,2,11,17911] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p17911
    | norm_num

set_option maxRecDepth 20000 in
private theorem p7746049 : Nat.Prime 7746049 := by
  apply prime_of_cert 7746049 14 [2,2,2,2,2,2,2,2,2,3,3,41,41] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem p11754469 : Nat.Prime 11754469 := by
  apply prime_of_cert 11754469 2 [2,2,3,3,11,29683] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p29683
    | norm_num

set_option maxRecDepth 20000 in
private theorem p67810837 : Nat.Prime 67810837 := by
  apply prime_of_cert 67810837 2 [2,2,3,1117,5059] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first
    | exact p5059
    | norm_num

set_option maxRecDepth 20000 in
private theorem p92987231 : Nat.Prime 92987231 := by
  apply prime_of_cert 92987231 7 [2,5,7,307,4327] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem p110137817 : Nat.Prime 110137817 := by
  apply prime_of_cert 110137817 3 [2,2,2,53,67,3877] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem p212601841 : Nat.Prime 212601841 := by
  apply prime_of_cert 212601841 34 [2,2,2,2,3,5,11,11,7321] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p7321
    | norm_num

set_option maxRecDepth 20000 in
private theorem p473017771 : Nat.Prime 473017771 := by
  apply prime_of_cert 473017771 22 [2,3,3,5,23,228511] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p228511
    | norm_num

set_option maxRecDepth 20000 in
private theorem p1106131489 : Nat.Prime 1106131489 := by
  apply prime_of_cert 1106131489 19 [2,2,2,2,2,3,7,7,11,21377] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p21377
    | norm_num

set_option maxRecDepth 20000 in
private theorem p1990415149 : Nat.Prime 1990415149 := by
  apply prime_of_cert 1990415149 2 [2,2,3,17,19,37,13879] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p13879
    | norm_num

set_option maxRecDepth 20000 in
private theorem p2004414397 : Nat.Prime 2004414397 := by
  apply prime_of_cert 2004414397 2 [2,2,3,23,41,177131] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p177131
    | norm_num

set_option maxRecDepth 20000 in
private theorem p11880396653 : Nat.Prime 11880396653 := by
  apply prime_of_cert 11880396653 2 [2,2,41,97,463,1613] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem p23760793307 : Nat.Prime 23760793307 := by
  apply prime_of_cert 23760793307 2 [2,11880396653] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> first
    | exact p11880396653
    | norm_num

set_option maxRecDepth 20000 in
private theorem p447600088289 : Nat.Prime 447600088289 := by
  apply prime_of_cert 447600088289 3 [2,2,2,2,2,127,110137817] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p110137817
    | norm_num

set_option maxRecDepth 20000 in
private theorem p1507962899249 : Nat.Prime 1507962899249 := by
  apply prime_of_cert 1507962899249 3 [2,2,2,2,13,13,67,1193,6977] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p6977
    | norm_num

set_option maxRecDepth 20000 in
private theorem p11577087997483997 : Nat.Prime 11577087997483997 := by
  apply prime_of_cert 11577087997483997 2 [2,2,13,17,29,103,373,11754469] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p11754469
    | norm_num

set_option maxRecDepth 20000 in
private theorem p13928006777524033 : Nat.Prime 13928006777524033 := by
  apply prime_of_cert 13928006777524033 7 [2,2,2,2,2,2,3,43,71,23760793307] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p23760793307
    | norm_num

set_option maxRecDepth 20000 in
private theorem p60452299526829977341 : Nat.Prime 60452299526829977341 := by
  apply prime_of_cert 60452299526829977341 2 [2,2,3,3,3,5,7,6353,37123,67810837] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p6353
    | exact p37123
    | exact p67810837
    | norm_num

set_option maxRecDepth 20000 in
private theorem p9768997162071483134919121 : Nat.Prime 9768997162071483134919121 := by
  apply prime_of_cert 9768997162071483134919121 47 [2,2,2,2,3,3,5,7,11,11,13,19,37,1117,7321,10657,20113] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p7321
    | exact p10657
    | exact p20113
    | norm_num

set_option maxRecDepth 20000 in
private theorem p21283620033217629539178799361 : Nat.Prime 21283620033217629539178799361 := by
  apply prime_of_cert 21283620033217629539178799361 3 [2,2,2,2,2,2,2,2,5,23,11959,60452299526829977341] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p11959
    | exact p60452299526829977341
    | norm_num

set_option maxRecDepth 20000 in
private theorem p3659233404740477018363752843393 : Nat.Prime 3659233404740477018363752843393 := by
  apply prime_of_cert 3659233404740477018363752843393 10 [2,2,2,2,2,2,2,3,37,463,3967,92987231,1507962899249] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p92987231
    | exact p1507962899249
    | norm_num

set_option maxRecDepth 20000 in
private theorem p18827439198518071411905641432717 : Nat.Prime 18827439198518071411905641432717 := by
  apply prime_of_cert 18827439198518071411905641432717 2 [2,2,97,8861,473017771,11577087997483997] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p8861
    | exact p473017771
    | exact p11577087997483997
    | norm_num

set_option maxRecDepth 20000 in
private theorem p18074341630577348555429415775408321 : Nat.Prime 18074341630577348555429415775408321 := by
  apply prime_of_cert 18074341630577348555429415775408321 33 [2,2,2,2,2,2,3,5,18827439198518071411905641432717] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p18827439198518071411905641432717
    | norm_num

set_option maxRecDepth 20000 in
private theorem p87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361 : Nat.Prime 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361 := by
  apply prime_of_cert 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361 47 [2,2,2,2,2,2,2,3,3,5,7,11,11,13,17,19,37,97,193,241,257,577,1117,1777,2689,7321,10657,20113,51329,850177,6304673,7746049,1106131489,447600088289,13928006777524033,21283620033217629539178799361,3659233404740477018363752843393,18074341630577348555429415775408321] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p7321
    | exact p10657
    | exact p20113
    | exact p51329
    | exact p850177
    | exact p6304673
    | exact p7746049
    | exact p1106131489
    | exact p447600088289
    | exact p13928006777524033
    | exact p21283620033217629539178799361
    | exact p3659233404740477018363752843393
    | exact p18074341630577348555429415775408321
    | norm_num

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem rough_half_e {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2∣n ↔ p=11) (he : n.factorization 11 % 4=2)
    (ha : padicValNat 2 n % 4=2) (no13 : ¬13∣n) (d223 : 223∣n) :
    ∀ q : ℕ, q.Prime → q ∣ n.factorization 11 / 2 → 151 ≤ q := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({11}:Finset ℕ))
  obtain ⟨h11,simples⟩ := simple_of_unique_repeated hn.2.ne' hu
  have mem11 := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,h11,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn mem11 (by decide) simples
  rw [Nat.factorization_def n Nat.prime_two] at E
  have roots := prime_dvd_prime_pow (z:=11) (e:=n.factorization 11) (by decide)
  obtain ⟨up,binary,unique,spent,_,_,repeated,_⟩ := facts hP roots E
  have b5 := five_dvd_two_pow_add_one ha
  have h5 := binary 5 (by decide) (by decide) (by decide) b5
  have b61 : 61 ∣ 1+11^(n.factorization 11) :=
    (show 61 ∣ 1+11^2 by decide).trans (one_add_pow_dvd_of_odd_mul (e0:=2) he)
  have h61 := repeated 61 (by decide) (by decide) (by decide) b61
  have h223 : 223 ∈ P := mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,d223,hn.2.ne'⟩⟩,by decide⟩
  have absent13 : 13 ∉ P := by
    intro h
    exact no13 (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp h).1))
  have noThree {p : ℕ} (mem : p∈P) (not5 : p≠5) (mod3 : p%3=2) : False :=
    not5 (unique 3 (by decide) (by decide) (by decide) p mem 5 h5 (by omega) (by decide))
  have noFive {p : ℕ} (mem : p∈P) (h : 5∣p+1) : False := spent 5 (by decide) (by decide) (by decide) b5 p mem h
  have noSeven {p : ℕ} (mem : p∈P) (ne : p≠223) (h : 7∣p+1) : False :=
    ne (unique 7 (by decide) (by decide) (by decide) p mem 223 h223 h (by decide))
  have noThirtyOne {p : ℕ} (mem : p∈P) (ne : p≠61) (h : 31∣p+1) : False :=
    ne (unique 31 (by decide) (by decide) (by decide) p mem 61 h61 h (by decide))
  intro q qp divides
  by_contra! below
  have q2 : q ≠ 2 := by rintro rfl; omega
  obtain ⟨k,hk⟩ := divides
  have oddRatio : Odd k := by
    have h : Odd (q*k) := by rw [←hk]; exact Nat.odd_iff.mpr (by omega)
    exact (Nat.odd_mul.mp h).2
  have lift : 1+11^(2*q) ∣ 1+11^(n.factorization 11) := by
    have eq : n.factorization 11=(2*q)*k := by rw [mul_assoc,←hk]; omega
    rw [eq,pow_mul 11 (2*q) k]
    simpa [add_comm] using oddRatio.nat_add_dvd_pow_add_pow (11^(2*q)) 1
  have seed {p : ℕ} (pp : p.Prime) (ne2 : p≠2) (ne11 : p≠11) (dv : p ∣ 1+11^(2*q)) : p∈P :=
    repeated p pp ne2 (fun h => ne11 (mem_singleton.mp h)) (dv.trans lift)
  have follow {p c : ℕ} (mem : p∈P) (cp : c.Prime) (c2 : c≠2) (c11 : c≠11) (dv : c∣p+1) : c∈P :=
    up c cp c2 (fun h => c11 (mem_singleton.mp h)) p mem dv
  have witness (w : ℕ) (dv : w∣1+11^(2*q)) (mod3 : w%3=2)
      (n2 : ¬2∣w) (n5 : ¬5∣w) (n11 : ¬11∣w) : False := by
    obtain ⟨p,pp,pw,res⟩ := exists_prime_mod3 w mod3
    have ne2 : p≠2 := fun eq => n2 (eq ▸ pw)
    have ne5 : p≠5 := fun eq => n5 (eq ▸ pw)
    have ne11 : p≠11 := fun eq => n11 (eq ▸ pw)
    exact noThree (seed pp ne2 ne11 (pw.trans dv)) ne5 res
  have possible : ∀ x : Fin 151, x.val.Prime → x.val≠2 → x.val ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149] : List ℕ) := by decide +kernel
  have cases := possible ⟨q,below⟩ qp q2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 := seed (p:=13) (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact absent13 h0
  · have h0 := seed (p:=212601841) p212601841 (by decide) (by decide) (by decide +kernel)
    have h1 := follow (c:=29) h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact noThree h1 (by decide) (by decide)
  · exact witness 29 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · have h0 := seed (p:=251857) p251857 (by decide) (by decide) (by decide +kernel)
    have h1 := follow (c:=125929) h0 p125929 (by decide) (by decide) (by decide +kernel)
    exact noFive h1 (by decide)
  · have h0 := seed (p:=9768997162071483134919121) p9768997162071483134919121 (by decide) (by decide) (by decide +kernel)
    have h1 := follow (c:=929) h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact noThree h1 (by decide) (by decide)
  · exact witness 137 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · have h0 := seed (p:=1990415149) p1990415149 (by decide) (by decide) (by decide +kernel)
    exact noFive h0 (by decide)
  · have h0 := seed (p:=2004414397) p2004414397 (by decide) (by decide) (by decide +kernel)
    exact noSeven h0 (by decide) (by decide)
  · exact witness 32637413 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact witness 4311672901046383796549 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact witness 149 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact witness 2789 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact witness 173 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · have h0 := seed (p:=1693) (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact noSeven h0 (by decide) (by decide)
  · exact witness 410982353 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact witness 1291321673 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · have square : 61*61 ∣ 1+11^(2*61) := by decide +kernel
    exact S_sq hP roots E (by decide : Nat.Prime 61) (by decide) (by decide) (((square.trans lift).mul_left _).mul_right _)
  · exact witness 47271776033 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · have h0 := seed (p:=192553) p192553 (by decide) (by decide) (by decide +kernel)
    have h1 := follow (c:=2239) h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact noFive h1 (by decide)
  · exact witness 293 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact witness 2325820989287069 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact witness 4331273 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · have h0 := seed (p:=46993) p46993 (by decide) (by decide) (by decide +kernel)
    have h1 := follow (c:=23497) h0 p23497 (by decide) (by decide) (by decide +kernel)
    exact noThirtyOne h1 (by decide) (by decide)
  · have h0 := seed (p:=87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361) p87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361 (by decide) (by decide) (by decide +kernel)
    have h1 := follow (c:=1993) h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
    have h2 := follow (c:=997) h1 (by norm_num) (by decide) (by decide) (by decide +kernel)
    have h3 := follow (c:=499) h2 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact noFive h3 (by decide)
  · have h0 := seed (p:=3637) (by norm_num) (by decide) (by decide) (by decide +kernel)
    have h1 := follow (c:=17) h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact noThree h1 (by decide) (by decide)
  · exact witness 1820248831453728903079155734889112351429153639197869 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · have h0 := seed (p:=715189) p715189 (by decide) (by decide) (by decide +kernel)
    exact noFive h0 (by decide)
  · exact witness 90833189 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact witness 3617 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · have h0 := seed (p:=33529) p33529 (by decide) (by decide) (by decide +kernel)
    exact noFive h0 (by decide)
  · exact witness 1049 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact witness 2741 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact witness 557 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · have h0 := seed (p:=1789) (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact noFive h0 (by decide)

private theorem plus_layer {m q : ℕ} (hm : 1 < m) (hq : q.Prime) (big : m+1<q) (i : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m^(q^(i+1))+1 ∧ ¬p∣m^(q^i)+1 := by
  classical
  let y : ℕ := m^(q^i)
  have oddQ := hq.odd_of_ne_two (by omega)
  have yp : 1<y := Nat.one_lt_pow (pow_ne_zero _ hq.ne_zero) hm
  have bigger : y < y^q := by simpa using Nat.pow_lt_pow_right yp (show 1<q by omega)
  let D := (y^q+1)/(y+1)
  have mul : D*(y+1)=y^q+1 := Nat.div_mul_cancel (by simpa using oddQ.nat_add_dvd_pow_add_pow y 1)
  have grown : 1 < D := by by_contra! h; have k := Nat.mul_le_mul_right (y+1) h; omega
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show D≠1 by omega)
  have link : m^(q^(i+1))=y^q := by rw [pow_succ,pow_mul]
  refine ⟨p,hp,?_,?_⟩
  · rw [link,←mul]
    exact hd.trans (dvd_mul_right D (y+1))
  · change ¬p∣y+1
    intro old
    have sumEq : (D:ℤ) = ∑ j ∈ range q, (-(y:ℤ))^j := by
      have geom := geom_sum_mul (-(y:ℤ)) q
      rw [oddQ.neg_pow] at geom
      have castMul : (D:ℤ)*((y:ℤ)+1)=(y:ℤ)^q+1 := by exact_mod_cast mul
      apply mul_right_cancel₀ (by positivity : (y:ℤ)+1≠0)
      linear_combination castMul + geom
    have geom := congrArg (fun z : ℤ => (z:ZMod p)) sumEq
    push_cast at geom
    have oldz := (ZMod.natCast_eq_zero_iff (y+1) p).mpr old
    have negy : -(y:ZMod p)=1 := by push_cast at oldz; linear_combination -oldz
    have dz := (ZMod.natCast_eq_zero_iff D p).mpr hd
    rw [geom,negy] at dz
    simp at dz
    have eq := (Nat.prime_dvd_prime_iff_eq hp hq).mp ((ZMod.natCast_eq_zero_iff q p).mp dz)
    subst p
    let _ : Fact q.Prime := ⟨hq⟩
    have bad : ((m+1:ℕ):ZMod q)=0 := by
      push_cast at oldz
      have yy : (y:ZMod q)=(m:ZMod q) := by simp [y,ZMod.pow_card_pow]
      rw [yy] at oldz
      exact_mod_cast oldz
    have dq := (ZMod.natCast_eq_zero_iff (m+1) q).mp bad
    exact (Nat.not_le_of_gt big) (Nat.le_of_dvd (by omega) dq)

private theorem primitive_label {m q : ℕ} (hm : 1 < m) (hq : q.Prime) (big : m+1<q) (i : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m^(q^(i+1))+1 ∧ orderOf (-(m:ZMod p)) = q^(i+1) := by
  obtain ⟨p,hp,large,fresh⟩ := plus_layer hm hq big i
  have oddQ := hq.odd_of_ne_two (by omega)
  have test (k : ℕ) : (-(m:ZMod p))^(q^k)=1 ↔ p∣m^(q^k)+1 := by
    rw [(show Odd (q^k) from oddQ.pow).neg_pow,←ZMod.natCast_eq_zero_iff]
    push_cast
    constructor <;> intro h <;> linear_combination -h
  refine ⟨p,hp,large,Nat.eq_prime_pow_of_dvd_least_prime_pow hq ?_ ?_⟩
  · exact fun h => fresh ((test i).mp (orderOf_dvd_iff_pow_eq_one.mp h))
  · exact orderOf_dvd_iff_pow_eq_one.mpr ((test (i+1)).mpr large)

private theorem companion {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2∣n ↔ p=11) (he : n.factorization 11 % 4=2)
    (ha : padicValNat 2 n % 4=2)
    (qp : q.Prime) (big : 151 ≤ q) (i : ℕ) (divides : q^(i+1)∣n.factorization 11 / 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 11^n.factorization 11+1 ∧ ¬p ∣ 2^padicValNat 2 n+1 ∧
      p ∣ n ∧ n.factorization p=1 ∧ orderOf (-121:ZMod p)=q^(i+1) ∧ 12*q^(i+1) ∣ p-1 := by
  classical
  obtain ⟨p,hp,small,rawOrder⟩ := primitive_label (m:=121) (by decide) qp (by omega) i
  have ord : orderOf (-121:ZMod p)=q^(i+1) := by simpa only [Nat.cast_ofNat] using rawOrder
  let _ : Fact p.Prime := ⟨hp⟩
  have pos := pow_pos qp.pos (i+1)
  have nonzero : (-121:ZMod p) ≠ 0 := by
    intro h
    have eq := pow_orderOf_eq_one (-121:ZMod p)
    rw [ord,h,zero_pow pos.ne'] at eq
    exact zero_ne_one eq
  have orderD := ZMod.orderOf_dvd_card_sub_one nonzero
  rw [ord] at orderD
  have pbound := hp.two_le
  have lower := Nat.le_of_dvd (by omega : 0<p-1) orderD
  have lower2 : q ≤ q^(i+1) := by simpa using Nat.pow_le_pow_right qp.pos (show 1 ≤ i+1 by omega)
  have p2 : p≠2 := by omega
  have p11 : p≠11 := by omega
  obtain ⟨m,hm⟩ := divides
  have mOdd : Odd m := by
    have oddAll : Odd (q^(i+1)*m) := by rw [←hm]; exact Nat.odd_iff.mpr (by omega)
    exact (Nat.odd_mul.mp oddAll).2
  have lift : 121^(q^(i+1))+1 ∣ 11^n.factorization 11+1 := by
    have ax : n.factorization 11=2*(q^(i+1)*m) := by omega
    have z := mOdd.nat_add_dvd_pow_add_pow (121^(q^(i+1))) 1
    simpa [ax,pow_mul] using z
  have seed := small.trans lift
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({11}:Finset ℕ))
  obtain ⟨h11,simples⟩ := simple_of_unique_repeated hn.2.ne' hu
  have mem11 := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,h11,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn mem11 (by decide) simples
  rw [Nat.factorization_def n Nat.prime_two] at E
  have roots := prime_dvd_prime_pow (z:=11) (e:=n.factorization 11) (by decide)
  obtain ⟨_,binary,unique,_,_,_,repeated,_⟩ := facts hP roots E
  have nz11 : p∉({11}:Finset ℕ) := fun h => p11 (mem_singleton.mp h)
  have seed' : p ∣ 1+11^n.factorization 11 := by simpa [add_comm] using seed
  have inP : p∈P := repeated p hp p2 nz11 seed'
  have pIn := mem_of_mem_erase (mem_filter.mp inP).1
  have pd := Nat.dvd_of_mem_primeFactors pIn
  have simple := simples p pIn p2 p11
  have exclusive : ¬p∣2^padicValNat 2 n+1 := fun b =>
    S_sq hP roots E hp p2 nz11 ((mul_dvd_mul b seed').mul_right _)
  have b5 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.five_dvd_two_pow_add_one ha
  have h5 := binary 5 (by decide) (by decide) (by decide) b5
  have mod3not : p%3≠2 := by
    intro h
    have eq := unique 3 (by decide) (by decide) (by decide) p inP 5 h5 (by omega) (by decide)
    omega
  have mod3ne : p%3≠0 := by
    intro zero
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero zero)
    omega
  have z := (ZMod.natCast_eq_zero_iff _ p).mpr small
  push_cast at z
  have square : ((11:ZMod p)^(q^(i+1)))^2 = -1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,show (11:ZMod p)^2=121 by norm_num]
    linear_combination z
  have mod4 := ZMod.mod_four_ne_three_of_sq_eq_neg_one square
  have oddP := Nat.odd_iff.mp (hp.odd_of_ne_two p2)
  have twelve : 12∣p-1 := by omega
  have cq : Nat.Coprime 12 q := (qp.coprime_iff_not_dvd.mpr (fun h =>
    (Nat.not_le_of_gt (show 12<q by omega)) (Nat.le_of_dvd (by decide) h))).symm
  exact ⟨p,hp,seed,exclusive,pd,simple,ord,(cq.pow_right _).mul_dvd_of_dvd_of_dvd twelve orderD⟩


private def powers (s : ℕ) : Finset ℕ :=
  s.primeFactors.biUnion fun q => (range (s.factorization q)).image fun i => q^(i+1)

private theorem power_card (s : ℕ) :
    (powers s).card = ∑ q ∈ s.primeFactors,s.factorization q := by
  classical
  unfold powers
  rw [card_biUnion]
  · apply sum_congr rfl
    intro q mem
    rw [card_image_of_injOn,card_range]
    intro i _ j _ eq
    exact Nat.succ.inj (Nat.pow_right_injective (Nat.prime_of_mem_primeFactors mem).two_le eq)
  · intro p mem q mem' ne
    apply disjoint_left.mpr
    rintro a ha hb
    obtain ⟨i,_,hi⟩ := mem_image.mp ha
    obtain ⟨j,_,hj⟩ := mem_image.mp hb
    exact ne (((Nat.prime_of_mem_primeFactors mem).pow_inj (Nat.prime_of_mem_primeFactors mem') (hi.trans hj.symm)).1)

private theorem count_labels (A B C T : Finset ℕ) (subC : C⊆A) (color : ℕ → Prop) (f g : ℕ → ℕ)
    (left : ∀ k ∈ A, ∃ p r, p≠r ∧ p∈T ∧ r∈T ∧ color p ∧ color r ∧ f p=k ∧ f r=k)
    (extra : ∀ k ∈ C, ∃ p r s, p≠r ∧ p≠s ∧ r≠s ∧
      (p∈T ∧ color p ∧ f p=k) ∧ (r∈T ∧ color r ∧ f r=k) ∧ s∈T ∧ color s ∧ f s=k)
    (right : ∀ k ∈ B, ∃ p, p∈T ∧ ¬color p ∧ g p=k) :
    (2*A.card+C.card)+B.card ≤ T.card := by
  classical
  let X := fun k => T.filter fun p => color p ∧ f p=k
  let Y := fun k => T.filter fun p => ¬color p ∧ g p=k
  have xSize (k : ℕ) (hk : k∈A) : 2≤(X k).card := by
    obtain ⟨p,r,ne,pT,rT,pc,rc,fp,fr⟩ := left k hk
    exact one_lt_card_iff.mpr ⟨p,r,mem_filter.mpr ⟨pT,pc,fp⟩,mem_filter.mpr ⟨rT,rc,fr⟩,ne⟩
  have weighted (k : ℕ) (hk : k∈A) : 2 + (if k∈C then 1 else 0) ≤ (X k).card := by
    by_cases hc : k∈C
    · obtain ⟨p,r,s,pr,ps,rs,pp,rr,ss⟩ := extra k hc
      have sizes : 2<(X k).card := two_lt_card_iff.mpr ⟨p,r,s,mem_filter.mpr pp,mem_filter.mpr rr,mem_filter.mpr ss,pr,ps,rs⟩
      rw [if_pos hc]; exact sizes
    · simpa [hc] using xSize k hk
  have ySize (k : ℕ) (hk : k∈B) : 1≤(Y k).card := by
    obtain ⟨p,pT,pc,gp⟩ := right k hk
    exact one_le_card.mpr ⟨p,mem_filter.mpr ⟨pT,pc,gp⟩⟩
  have dx : (A:Set ℕ).PairwiseDisjoint X := by
    intro k _ j _ ne
    exact disjoint_left.mpr fun {_} h h' => ne ((mem_filter.mp h).2.2.symm.trans (mem_filter.mp h').2.2)
  have dy : (B:Set ℕ).PairwiseDisjoint Y := by
    intro k _ j _ ne
    exact disjoint_left.mpr fun {_} h h' => ne ((mem_filter.mp h).2.2.symm.trans (mem_filter.mp h').2.2)
  have both : Disjoint (A.biUnion X) (B.biUnion Y) := by
    apply disjoint_left.mpr
    intro p hp hr
    obtain ⟨k,_,h⟩ := mem_biUnion.mp hp
    obtain ⟨j,_,h'⟩ := mem_biUnion.mp hr
    exact (mem_filter.mp h').2.1 (mem_filter.mp h).2.1
  have sub : A.biUnion X ∪ B.biUnion Y ⊆ T := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · obtain ⟨_,_,sub⟩ := mem_biUnion.mp h
      exact (mem_filter.mp sub).1
    · obtain ⟨_,_,sub⟩ := mem_biUnion.mp h
      exact (mem_filter.mp sub).1
  have xSum := sum_le_sum weighted
  simp only [sum_add_distrib,sum_boole,filter_mem_eq_of_subset subC] at xSum
  have ySum := sum_le_sum ySize
  rw [←card_biUnion dx] at xSum
  rw [←card_biUnion dy] at ySum
  have all := card_le_card sub
  rw [card_union_of_disjoint both] at all
  simpa [Nat.mul_comm] using (Nat.add_le_add xSum ySum).trans all

private theorem families {s t : ℕ} (T : Finset ℕ) (color : ℕ → Prop) (f g : ℕ → ℕ)
    (left : ∀ q i : ℕ, q.Prime → q^(i+1)∣s →
      ∃ p r, p≠r ∧ p∈T ∧ r∈T ∧ color p ∧ color r ∧ f p=q^(i+1) ∧ f r=q^(i+1))
    (extra : ∀ q : ℕ, q.Prime → q∣s → (q%8=3 ∧ q%243≠1) → ∃ p r u, p≠r ∧ p≠u ∧ r≠u ∧
      (p∈T ∧ color p ∧ f p=q) ∧ (r∈T ∧ color r ∧ f r=q) ∧ u∈T ∧ color u ∧ f u=q)
    (right : ∀ q i : ℕ, q.Prime → q^(i+1)∣t →
      ∃ p, p∈T ∧ ¬color p ∧ g p=q^(i+1)) :
    (2*(∑ q ∈ s.primeFactors,s.factorization q)+(s.primeFactors.filter fun q => (q%8=3 ∧ q%243≠1)).card)+(∑ q ∈ t.primeFactors,t.factorization q) ≤ T.card := by
  rw [←power_card,←power_card]
  have subsetC : (s.primeFactors.filter fun q => (q%8=3 ∧ q%243≠1)) ⊆ powers s := by
    intro q h
    have hq := (mem_filter.mp h).1
    have pos : 0 < s.factorization q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa using hq))
    exact mem_biUnion.mpr ⟨q,hq,mem_image.mpr ⟨0,mem_range.mpr pos,by simp⟩⟩
  apply count_labels _ _ _ _ subsetC color f g
  · intro k hk
    obtain ⟨q,hq,h⟩ := mem_biUnion.mp hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have d := (pow_dvd_pow q (mem_range.mp hi)).trans (Nat.ordProj_dvd s q)
    exact left q i (Nat.prime_of_mem_primeFactors hq) d
  · intro q h
    obtain ⟨mem,res⟩ := mem_filter.mp h
    exact extra q (Nat.prime_of_mem_primeFactors mem) (Nat.dvd_of_mem_primeFactors mem) res
  · intro k hk
    obtain ⟨q,hq,h⟩ := mem_biUnion.mp hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have d := (pow_dvd_pow q (mem_range.mp hi)).trans (Nat.ordProj_dvd t q)
    exact right q i (Nat.prime_of_mem_primeFactors hq) d

private theorem from_order {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) (ha : padicValNat 2 n % 4=2) (no13 : ¬13∣n)
    (hq : q.Prime) (qbig : 131≤q) (i : ℕ) (divides : q^(i+1) ∣ padicValNat 2 n / 2)
    {p : ℕ} (hp : p.Prime) (smallSeed : p ∣ 4^(q^(i+1))+1) (exactOrder : orderOf (-4:ZMod p)=q^(i+1)) :
    p ∣ 2^padicValNat 2 n + 1 ∧ p∣n ∧ n.factorization p=1 ∧ 12*q^(i+1) ∣ p-1 := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  have qodd := hq.odd_of_ne_two (by omega)
  have qp : 0 < q^(i+1) := pow_pos hq.pos _
  have nonzero : (-4:ZMod p)≠0 := by
    intro h
    have eq := pow_orderOf_eq_one (-4:ZMod p)
    rw [exactOrder,h,zero_pow qp.ne'] at eq
    exact zero_ne_one eq
  have orderD := ZMod.orderOf_dvd_card_sub_one nonzero
  rw [exactOrder] at orderD
  have baseP := hp.two_le
  have limit := Nat.le_of_dvd (by omega : 0<p-1) orderD
  have source : q ≤ q^(i+1) := by simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ i+1 by omega)
  have p2 : p≠2 := by omega
  have p11 : p≠11 := by omega
  obtain ⟨m,hm⟩ := divides
  have mOdd : Odd m := by
    have oddAll : Odd (q^(i+1)*m) := by rw [←hm]; exact Nat.odd_iff.mpr (by omega)
    exact (Nat.odd_mul.mp oddAll).2
  have smallD : 4^(q^(i+1))+1 ∣ 2^padicValNat 2 n + 1 := by
    have ax : padicValNat 2 n=2*(q^(i+1)*m) := by omega
    have z := mOdd.nat_add_dvd_pow_add_pow (4^(q^(i+1))) 1
    simpa [ax,pow_mul] using z
  have seed := smallSeed.trans smallD
  obtain ⟨P,hP,_,h3,_,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1.closed_of hn hu ha no13 smallD
  have inP := hP p hp p2 p11 smallSeed
  have mod3ne : p%3≠0 := by
    intro zero
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero zero)
    omega
  have mod3 : p%3=1 := by have := h3 p inP; omega
  have z := (ZMod.natCast_eq_zero_iff _ p).mpr smallSeed
  push_cast at z
  have square : ((2:ZMod p)^(q^(i+1)))^2 = -1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,show (2:ZMod p)^2=4 by norm_num]
    linear_combination z
  have mod4 := ZMod.mod_four_ne_three_of_sq_eq_neg_one square
  have oddP := Nat.odd_iff.mp (hp.odd_of_ne_two p2)
  have twelve : 12∣p-1 := by omega
  have cq : Nat.Coprime 12 q := (hq.coprime_iff_not_dvd.mpr (fun h =>
    (Nat.not_le_of_gt (show 12<q by omega)) (Nat.le_of_dvd (by decide) h))).symm
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have component : 1+2^n.factorization 2 ∣ 2*n := by
    rw [←prod_eq_two_mul hn]
    exact dvd_prod_of_mem _ h2mem
  rw [Nat.factorization_def n Nat.prime_two,add_comm] at component
  have pn : p∣n := (hp.dvd_mul.mp (seed.trans component)).resolve_left (fun h => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have simple := (simple_of_unique_repeated hn.2.ne' hu).2 p (Nat.mem_primeFactors.mpr ⟨hp,pn,hn.2.ne'⟩) p2 p11
  exact ⟨seed,pn,simple,(cq.pow_right _).mul_dvd_of_dvd_of_dvd twelve orderD⟩

private theorem obstruction {k t r z : ℕ} (rem : k%(3*t)=r)
    (period : (2:ZMod z)^(3*t)=1) (seed : z∣(2^r)^2+2^r+1) : z∣(2^k)^2+2^k+1 := by
  have parts := Nat.mod_add_div k (3*t)
  have eq : k=3*t*(k/(3*t))+r := by omega
  have poweq : (2:ZMod z)^k=2^r := by rw [eq,pow_add,pow_mul,period,one_pow,one_mul]
  have boot := (ZMod.natCast_eq_zero_iff _ z).mpr seed
  apply (ZMod.natCast_eq_zero_iff _ z).mp
  push_cast at boot ⊢
  rwa [poweq]
private theorem positive_factor_not_prime243 {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) (ha : padicValNat 2 n%4=2)
    (he : n.factorization 11%4=2) (d223 : 223∣n) (big : 131≤q) (res : q%8=3) (exception : q%243≠1) (qa : q∣padicValNat 2 n) :
    ¬(2^q+2^((q+1)/2)+1).Prime := by
  classical
  let k := (q-1)/2
  let c := 2^q+2^((q+1)/2)+1
  have odd : q=2*k+1 := by dsimp [k]; omega
  have huge : 223<c := by
    have h : 2^8≤2^q := Nat.pow_le_pow_right (by decide) (by omega)
    have below : 223<2^q := lt_of_lt_of_le (by decide : 223<2^8) h
    exact lt_of_lt_of_le below ((Nat.le_add_right (2^q) (2^((q+1)/2))).trans (Nat.le_succ _))
  have cd : c∣2^(2*q)+1 := by
    let x := 2^k
    obtain ⟨v,hv⟩ : ∃ v : ℕ, x=v+1 := ⟨x-1,by have h : 0<x := pow_pos (by decide) _; omega⟩
    have masked : c=2*v*v+6*v+5 := by
      have half : (q+1)/2=k+1 := by omega
      change 2^q+2^((q+1)/2)+1=_
      rw [half,odd,pow_succ,pow_succ,Nat.mul_comm 2 k,pow_mul]
      change x^2*2+x*2+1=_
      rw [hv]; ring
    rw [masked,show 2*q=4*k+2 by omega,OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1.two_pow_four_mul_add_two]
    change 2*v*v+6*v+5 ∣ 4*x^4+1
    rw [hv,OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1.aurif_identity]
    exact dvd_mul_left _ _
  have seed := cd.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1.dvd_of_odd_factor ha (by omega : q%2=1) qa)
  let P := (n.primeFactors.erase 2).filter (fun p => p∉({11}:Finset ℕ))
  obtain ⟨h11,simples⟩ := simple_of_unique_repeated hn.2.ne' hu
  have mem11 := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,h11,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn mem11 (by decide) simples
  rw [Nat.factorization_def n Nat.prime_two] at E
  have roots := prime_dvd_prime_pow (z:=11) (e:=n.factorization 11) (by decide)
  obtain ⟨up,binary,unique,spent,_,_,_,elevenSpent⟩ := facts hP roots E
  have base : 223∈P := mem_filter.mpr ⟨mem_erase.mpr
    ⟨by decide,Nat.mem_primeFactors.mpr ⟨by norm_num,d223,hn.2.ne'⟩⟩,by decide⟩
  intro cp
  have mem := binary c cp (by omega) (fun h => by have := mem_singleton.mp h; omega) seed
  have cval : c+1=2*((2^k)^2+2^k+1) := by
    have half : (q+1)/2=k+1 := by omega
    change (2^q+2^((q+1)/2)+1)+1=_
    rw [half,odd,pow_succ,pow_succ,Nat.mul_comm 2 k,pow_mul]
    ring
  have divide {w : ℕ} (h : w∣(2^k)^2+2^k+1) : w∣c+1 := cval ▸ h.mul_left 2
  have b5 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.five_dvd_two_pow_add_one ha
  have b61 : 61 ∣ 1+11^n.factorization 11 :=
    (show 61 ∣ 1+11^2 by decide).trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (e0:=2) he)
  have classifier : ∀ u : Fin 243, u.val≠0 → u.val%3=1 ∨ u.val%3=2 ∨ u.val%9=3 ∨ u.val%9=6 ∨ u.val%27=9 ∨ u.val%27=18 ∨ u.val%81=27 ∨ u.val%81=54 ∨ u.val=81 ∨ u.val=162 := by decide +kernel
  have knz : k%243≠0 := by omega
  have rule := classifier ⟨k%243,Nat.mod_lt _ (by decide)⟩ knz
  simp only [Nat.mod_mod_of_dvd _ (by decide : 3∣243),Nat.mod_mod_of_dvd _ (by decide : 9∣243),
    Nat.mod_mod_of_dvd _ (by decide : 27∣243),Nat.mod_mod_of_dvd _ (by decide : 81∣243)] at rule
  have cases : 7∣c+1 ∨ 73∣c+1 ∨ 262657∣c+1 ∨ 2593∣c+1 ∨ 487∣c+1 := by
    rcases rule with h|h|h|h|h|h|h|h|h|h
    · have d : 7∣c+1 := divide (obstruction (t:=1) (r:=1) h (by decide +kernel) (by decide +kernel))
      exact Or.inl d
    · have d : 7∣c+1 := divide (obstruction (t:=1) (r:=2) h (by decide +kernel) (by decide +kernel))
      exact Or.inl d
    · have d : 73∣c+1 := divide (obstruction (t:=3) (r:=3) h (by decide +kernel) (by decide +kernel))
      exact Or.inr (Or.inl d)
    · have d : 73∣c+1 := divide (obstruction (t:=3) (r:=6) h (by decide +kernel) (by decide +kernel))
      exact Or.inr (Or.inl d)
    · have d : 262657∣c+1 := divide (obstruction (t:=9) (r:=9) h (by decide +kernel) (by decide +kernel))
      exact Or.inr (Or.inr (Or.inl d))
    · have d : 262657∣c+1 := divide (obstruction (t:=9) (r:=18) h (by decide +kernel) (by decide +kernel))
      exact Or.inr (Or.inr (Or.inl d))
    · have d : 2593∣c+1 := divide (obstruction (t:=27) (r:=27) h (by decide +kernel) (by decide +kernel))
      exact Or.inr (Or.inr (Or.inr (Or.inl d)))
    · have d : 2593∣c+1 := divide (obstruction (t:=27) (r:=54) h (by decide +kernel) (by decide +kernel))
      exact Or.inr (Or.inr (Or.inr (Or.inl d)))
    · have d : 487∣c+1 := divide (obstruction (t:=81) (r:=81) h (by decide +kernel) (by decide +kernel))
      exact Or.inr (Or.inr (Or.inr (Or.inr (d))))
    · have d : 487∣c+1 := divide (obstruction (t:=81) (r:=162) h (by decide +kernel) (by decide +kernel))
      exact Or.inr (Or.inr (Or.inr (Or.inr (d))))
  rcases cases with s|s|s|s|s
  · exact (Nat.ne_of_gt huge) (unique 7 (by decide) (by decide) (by decide) c mem 223 base s (by decide))
  · have g := up 73 (by norm_num) (by decide) (by decide) c mem s
    have f := up 37 (by norm_num) (by decide) (by decide) 73 g (by decide)
    have a := up 19 (by norm_num) (by decide) (by decide) 37 f (by decide)
    exact spent 5 (by decide) (by decide) (by decide) b5 19 a (by decide)
  · have g := up 262657 (by norm_num) (by decide) (by decide) c mem s
    have f := up 11939 (by norm_num) (by decide) (by decide) 262657 g (by decide)
    exact spent 5 (by decide) (by decide) (by decide) b5 11939 f (by decide)
  · have g := up 2593 (by norm_num) (by decide) (by decide) c mem s
    have f := up 1297 (by norm_num) (by decide) (by decide) 2593 g (by decide)
    have a := up 59 (by norm_num) (by decide) (by decide) 1297 f (by decide)
    exact spent 5 (by decide) (by decide) (by decide) b5 59 a (by decide)
  · have g := up 487 (by norm_num) (by decide) (by decide) c mem s
    exact elevenSpent 61 (by norm_num) (by decide) (by decide) b61 487 g (by decide)

private theorem distinct_of_squarefree {D L R : ℕ} (total : D=L*R) (cop : L.Coprime R)
    (left : 5<L) (right : 1<R) (comp : ¬R.Prime) (fL : 5∣L) (fR : ¬5∣R)
    (free : ∀ p : ℕ, p.Prime → p*p∣D → False) :
    ∃ p r s : ℕ, p.Prime ∧ r.Prime ∧ s.Prime ∧ p≠5 ∧ r≠5 ∧ s≠5 ∧
      p≠r ∧ p≠s ∧ r≠s ∧ p∣D ∧ r∣D ∧ s∣D := by
  have lD : L∣D := total ▸ dvd_mul_right L R
  have rD : R∣D := total ▸ dvd_mul_left R L
  obtain ⟨u,hu⟩ := fL
  have u1 : 1<u := by omega
  obtain ⟨p,hp,pu⟩ := Nat.exists_prime_and_dvd (show u≠1 by omega)
  have pL : p∣L := hu ▸ (pu.mul_left 5)
  have p5 : p≠5 := by
    rintro rfl
    exact free 5 (by decide) ((hu ▸ mul_dvd_mul_left 5 pu).trans lD)
  let r := R.minFac
  have rp : r.Prime := Nat.minFac_prime (by omega)
  have rd : r∣R := Nat.minFac_dvd R
  have old : r<R := (Nat.not_prime_iff_minFac_lt (by omega)).mp comp
  obtain ⟨k,hk⟩ := rd
  have k1 : 1<k := by
    by_contra! bad
    interval_cases k <;> simp_all
  obtain ⟨s,sp,sk⟩ := Nat.exists_prime_and_dvd (show k≠1 by omega)
  have sR : s∣R := hk ▸ sk.mul_left r
  have rR : r∣R := Nat.minFac_dvd R
  have rs : r≠s := by
    rintro rfl
    exact free r rp ((hk ▸ mul_dvd_mul_left r sk).trans rD)
  have sep {x : ℕ} (xp : x.Prime) (d : x∣R) : p≠x := by
    rintro rfl
    exact xp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd pL d)
  exact ⟨p,r,s,hp,rp,sp,p5,(fun h => fR (h ▸ rR)),(fun h => fR (h ▸ sR)),
    sep rp rR,sep sp sR,rs,pL.trans lD,rR.trans rD,sR.trans rD⟩

private theorem triple243 {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) (ha : padicValNat 2 n%4=2)
    (he : n.factorization 11%4=2) (d223 : 223∣n) (qp : q.Prime) (big : 131≤q) (res : q%8=3) (exception : q%243≠1) (qa : q∣padicValNat 2 n) :
    ∃ p r s : ℕ, p.Prime ∧ r.Prime ∧ s.Prime ∧ p≠r ∧ p≠s ∧ r≠s ∧
      p∣4^q+1 ∧ r∣4^q+1 ∧ s∣4^q+1 ∧
      orderOf (-4:ZMod p)=q ∧ orderOf (-4:ZMod r)=q ∧ orderOf (-4:ZMod s)=q := by
  classical
  let k := (q-1)/2
  have odd : q=2*k+1 := by dsimp [k]; omega
  let x := 2^k
  obtain ⟨v,hv⟩ : ∃ v : ℕ, x=v+1 := ⟨x-1,by have h : 0<x := pow_pos (by decide) _; omega⟩
  let L := 2*v*v+2*v+1
  let R := 2*v*v+6*v+5
  have Rval : 2^q+2^((q+1)/2)+1=R := by
    have half : (q+1)/2=k+1 := by omega
    rw [half,odd,pow_succ,pow_succ,Nat.mul_comm 2 k,pow_mul]
    change x^2*2+x*2+1=_
    rw [hv]; dsimp [R]; ring
  have sub : 4^q+1=2^(2*q)+1 := by rw [pow_mul]; norm_num
  have total : 4^q+1=L*R := by
    rw [sub,show 2*q=4*k+2 by omega,OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1.two_pow_four_mul_add_two]
    change 4*x^4+1=L*R
    rw [hv]; exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1.aurif_identity v
  have r5 : ¬5∣R := by
    obtain ⟨j,hj⟩ : ∃ j : ℕ, q=8*j+3 := ⟨q/8,by omega⟩
    have half : (q+1)/2=4*j+2 := by omega
    have key : R%5=3 := by
      rw [←Rval,half,hj,show 8*j+3=4*(2*j)+3 by omega,pow_add,pow_add 2 (4*j) 2,pow_mul,pow_mul 2 4 j]
      norm_num [Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
    omega
  have l5 : 5∣L := by
    have d : 5∣4^q+1 := by simpa using (qp.odd_of_ne_two (by omega)).nat_add_dvd_pow_add_pow 4 1
    rw [total] at d
    exact ((show Nat.Prime 5 by decide).dvd_mul.mp d).resolve_right r5
  have large : 5<L := by
    have kb : 2≤k := by omega
    have xb : 4≤x := Nat.pow_le_pow_right (by decide : 0<2) kb
    dsimp [L]; nlinarith only [hv,xb,Nat.zero_le (v*v)]
  have rbig : 1<R := by dsimp [R]; omega
  have comp : ¬R.Prime := Rval ▸ positive_factor_not_prime243 hn hu ha he d223 big res exception qa
  have cop : L.Coprime R := by
    by_contra bad
    obtain ⟨p,hp,pL,pR⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have diff : p∣4*2^k := by
      have eq : R=L+4*2^k := by change R=L+4*x; rw [hv]; dsimp [L,R]; ring
      rw [eq] at pR
      exact (Nat.dvd_add_iff_right pL).mpr pR
    have d : p∣2^(2+k) := by simpa [pow_add] using diff
    have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow d)
    subst p
    have eq : L=2*(v*v+v)+1 := by dsimp [L]; ring
    rw [eq] at pL; omega
  have lift : 4^q+1∣2^padicValNat 2 n+1 := sub ▸ OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1.dvd_of_odd_factor ha (by omega : q%2=1) qa
  obtain ⟨h11,simples⟩ := simple_of_unique_repeated hn.2.ne' hu
  have mem11 := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,h11,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn mem11 (by decide) simples
  rw [Nat.factorization_def n Nat.prime_two] at E
  have roots := prime_dvd_prime_pow (z:=11) (e:=n.factorization 11) (by decide)
  obtain ⟨_,_,_,_,square,_⟩ := facts hP roots E
  have free (p : ℕ) (pp : p.Prime) (sq : p*p∣4^q+1) : False := by
    have d := (dvd_mul_right p p).trans sq
    have p2 : p≠2 := by
      rintro rfl
      rw [odd,pow_succ] at d
      omega
    have p11 : p≠11 := by
      rintro rfl
      let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
      have z := (ZMod.natCast_eq_zero_iff _ 11).mpr d
      push_cast at z
      have h : ((2:ZMod 11)^q)^2 = -1 := by
        rw [←pow_mul,Nat.mul_comm,pow_mul,show (2:ZMod 11)^2=4 by norm_num]
        linear_combination z
      exact ZMod.mod_four_ne_three_of_sq_eq_neg_one h (by decide)
    exact square p pp p2 (fun h => p11 (mem_singleton.mp h)) (sq.trans lift)
  obtain ⟨p,r,s,pp,rp,sp,p5,r5,s5,pr,ps,rs,pd,rd,sd⟩ :=
    distinct_of_squarefree total cop large rbig comp l5 r5 free
  have exactOrder (p : ℕ) (pp : p.Prime) (ne : p≠5) (d : p∣4^q+1) : orderOf (-4:ZMod p)=q := by
    have z := (ZMod.natCast_eq_zero_iff _ p).mpr d
    push_cast at z
    have dord := orderOf_dvd_iff_pow_eq_one.mpr (show (-4:ZMod p)^q=1 by
      rw [(qp.odd_of_ne_two (by omega)).neg_pow]; linear_combination -z)
    rcases (Nat.dvd_prime qp).mp dord with one|done
    · have eq := pow_orderOf_eq_one (-4:ZMod p)
      rw [one,pow_one] at eq
      have five : (5:ZMod p)=0 := by linear_combination -eq
      exact (ne ((Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 5)).mp ((ZMod.natCast_eq_zero_iff 5 p).mp five))).elim
    · exact done
  exact ⟨p,r,s,pp,rp,sp,pr,ps,rs,pd,rd,sd,exactOrder p pp p5 pd,exactOrder r rp r5 rd,exactOrder s sp s5 sd⟩


private def largeSimple (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun p => n.factorization p=1 ∧ 1813≤p ∧ p%12=1

private theorem coupled {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2∣n ↔ p=11) (he : n.factorization 11 % 4=2)
    (ha : padicValNat 2 n % 4=2) (no13 : ¬13∣n)
    (d223 : 223∣n) (aRough : ∀ q : ℕ, q.Prime → q≠2 → q∣padicValNat 2 n → 151 ≤ q)
    (bRough : ∀ q : ℕ, q.Prime → q∣n.factorization 11 / 2 → 151 ≤ q)
    (twins : ∀ q : ℕ, q.Prime → 5<q → ∀ i : ℕ,
      ∃ p r : ℕ, p≠r ∧ p.Prime ∧ r.Prime ∧ p ∣ 4^(q^(i+1))+1 ∧ r ∣ 4^(q^(i+1))+1 ∧
        orderOf (-4:ZMod p)=q^(i+1) ∧ orderOf (-4:ZMod r)=q^(i+1)) :
    (2*(∑ q ∈ (padicValNat 2 n/2).primeFactors,(padicValNat 2 n/2).factorization q)+
      ((padicValNat 2 n/2).primeFactors.filter fun q => (q%8=3 ∧ q%243≠1)).card)+
      (∑ q ∈ (n.factorization 11/2).primeFactors,(n.factorization 11/2).factorization q) ≤ (largeSimple n).card := by
  classical
  have included {q k p : ℕ} (qp : q.Prime) (big : 151≤q) (hp : p.Prime)
      (pn : p∣n) (simple : n.factorization p=1) (congr : 12*q^(k+1)∣p-1) : p∈largeSimple n := by
    have pp := hp.two_le
    have twelve : 12 ∣ p-1 := (dvd_mul_right 12 _).trans congr
    have lower := Nat.le_of_dvd (by omega : 0<p-1) congr
    have lb : q ≤ q^(k+1) := by simpa using Nat.pow_le_pow_right qp.pos (show 1 ≤ k+1 by omega)
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,pn,hn.2.ne'⟩,simple,by omega,by omega⟩
  apply families (largeSimple n) (fun p => p∣2^padicValNat 2 n+1)
    (fun p => orderOf (-4:ZMod p)) (fun p => orderOf (-121:ZMod p))
  · intro q i qp dv
    have dh : q ∣ padicValNat 2 n/2 := (dvd_pow_self q (Nat.succ_ne_zero _)).trans dv
    have q2 : q≠2 := by rintro rfl; omega
    have twice : padicValNat 2 n=(padicValNat 2 n/2)*2 := by omega
    have big := aRough q qp q2 (dh.trans ⟨2,twice⟩)
    obtain ⟨p,r,ne,hp,hr,ps,rs,po,ro⟩ := twins q qp (by omega) i
    obtain ⟨bp,np,sp,cp⟩ := from_order hn hu ha no13 qp (le_trans (by decide : 131≤151) big) i dv hp ps po
    obtain ⟨br,nr,sr,cr⟩ := from_order hn hu ha no13 qp (le_trans (by decide : 131≤151) big) i dv hr rs ro
    exact ⟨p,r,ne,included qp big hp np sp cp,included qp big hr nr sr cr,bp,br,po,ro⟩
  · intro q qp dh res
    have q2 : q≠2 := by rintro rfl; omega
    have twice : padicValNat 2 n=(padicValNat 2 n/2)*2 := by omega
    have full := dh.trans (show padicValNat 2 n/2∣padicValNat 2 n from ⟨2,twice⟩)
    have big := aRough q qp q2 full
    obtain ⟨p,r,s,pp,rp,sp,pr,ps,rs,pd,rd,sd,po,ro,so⟩ := triple243 hn hu ha he d223 qp (le_trans (by decide : 131≤151) big) res.1 res.2 full
    have project {p : ℕ} (hp : p.Prime) (d : p∣4^q+1) (ord : orderOf (-4:ZMod p)=q) :
        p∈largeSimple n ∧ p∣2^padicValNat 2 n+1 ∧ orderOf (-4:ZMod p)=q := by
      obtain ⟨bp,np,sp,cp⟩ := from_order hn hu ha no13 qp (le_trans (by decide : 131≤151) big) 0 (by simpa using dh) hp (by simpa using d) (by simpa using ord)
      exact ⟨included qp big hp np sp cp,bp,ord⟩
    exact ⟨p,r,s,pr,ps,rs,project pp pd po,project rp rd ro,project sp sd so⟩
  · intro q i qp dv
    have dh : q ∣ n.factorization 11/2 := (dvd_pow_self q (Nat.succ_ne_zero _)).trans dv
    have big := bRough q qp dh
    obtain ⟨p,hp,_,ex,pn,sp,o,c⟩ := companion hn hu he ha qp big i dv
    exact ⟨p,included qp (by omega) hp pn sp c,ex,o⟩

set_option maxRecDepth 20000 in
private theorem bp5449 : Nat.Prime 5449 := by
  apply prime_of_cert 5449 7 [2,2,2,3,227] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem bp9007 : Nat.Prime 9007 := by
  apply prime_of_cert 9007 3 [2,3,19,79] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem bp9283 : Nat.Prime 9283 := by
  apply prime_of_cert 9283 2 [2,3,7,13,17] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem bp15271 : Nat.Prime 15271 := by
  apply prime_of_cert 15271 11 [2,3,5,509] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem bp15671 : Nat.Prime 15671 := by
  apply prime_of_cert 15671 13 [2,5,1567] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem bp18013 : Nat.Prime 18013 := by
  apply prime_of_cert 18013 2 [2,2,3,19,79] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem bp86171 : Nat.Prime 86171 := by
  apply prime_of_cert 86171 7 [2,5,7,1231] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem bp122921 : Nat.Prime 122921 := by
  apply prime_of_cert 122921 3 [2,2,2,5,7,439] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem bp252181 : Nat.Prime 252181 := by
  apply prime_of_cert 252181 6 [2,2,3,3,3,5,467] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem bp1681003 : Nat.Prime 1681003 := by
  apply prime_of_cert 1681003 11 [2,3,3,47,1987] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem bp7416361 : Nat.Prime 7416361 := by
  apply prime_of_cert 7416361 11 [2,2,2,3,3,3,3,3,5,7,109] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem bp47392381 : Nat.Prime 47392381 := by
  apply prime_of_cert 47392381 6 [2,2,3,3,5,7,29,1297] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem bp35273039401 : Nat.Prime 35273039401 := by
  apply prime_of_cert 35273039401 7 [2,2,2,3,3,5,5,47,293,1423] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem bp111349165273 : Nat.Prime 111349165273 := by
  apply prime_of_cert 111349165273 5 [2,2,2,3,47,61,331,4889] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem bp165768537521 : Nat.Prime 165768537521 := by
  apply prime_of_cert 165768537521 3 [2,2,2,2,5,47,2887,15271] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact bp15271
    | norm_num

set_option maxRecDepth 20000 in
private theorem bp773339215189 : Nat.Prime 773339215189 := by
  apply prime_of_cert 773339215189 6 [2,2,3,443,9283,15671] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact bp9283
    | exact bp15671
    | norm_num

set_option maxRecDepth 20000 in
private theorem bp3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 : Nat.Prime 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 := by
  apply prime_of_cert 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 7 [2,2,3,3,3,5,11,29,31,41,43,71,113,127,281,283,86171,122921,1681003,7416361,47392381,35273039401,111349165273,165768537521] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact bp86171
    | exact bp122921
    | exact bp1681003
    | exact bp7416361
    | exact bp47392381
    | exact bp35273039401
    | exact bp111349165273
    | exact bp165768537521
    | norm_num

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem rough_a {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2∣n ↔ p=11)
    (ha : padicValNat 2 n % 4=2) (no13 : ¬13∣n)
    (qp : q.Prime) (lb : 131≤q) (res : q%8=3) (dv : q∣padicValNat 2 n) : 523 ≤ q := by
  classical
  by_contra! below
  have lift := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1.dvd_of_odd_factor ha (by omega : q%2=1) dv
  obtain ⟨P,seed,follow,hThree,noFive,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1.closed_of hn hu ha no13 lift
  have witness (w : ℕ) (wd : w∣2^(2*q)+1) (mod3 : w%3=2) (n2 : ¬2∣w) (n5 : ¬5∣w)
      (n11 : ¬11∣w) : False := by
    obtain ⟨p,pp,pw,res⟩ := exists_prime_mod3 w mod3
    have ne2 : p≠2 := fun eq => n2 (eq ▸ pw)
    have ne5 : p≠5 := fun eq => n5 (eq ▸ pw)
    have ne11 : p≠11 := fun eq => n11 (eq ▸ pw)
    exact ne5 (hThree p (seed p pp ne2 ne11 (pw.trans wd)) res)
  have possible : ∀ x : Fin 65, 16≤x.val → (8*x.val+3).Prime → 8*x.val+3 ∈ ([131,139,163,179,211,227,251,283,307,331,347,379,419,443,467,491,499] : List ℕ) := by decide +kernel
  have hq : 8*(q/8)+3=q := by omega
  have cases : q∈([131,139,163,179,211,227,251,283,307,331,347,379,419,443,467,491,499] : List ℕ) := hq ▸ possible ⟨q/8,by omega⟩ (show 16≤q/8 by omega) (hq.symm ▸ qp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact witness 269665073 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact witness 557 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact witness 653 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact witness 31815461 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact witness 95110361 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · have h0 := seed 5449 bp5449 (by decide) (by decide) (by decide +kernel)
    exact noFive _ h0 (by decide)
  · exact witness 5021 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · have h0 := seed 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 bp3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 (by decide) (by decide) (by decide +kernel)
    have h1 := follow 449 (by norm_num) (by decide) (by decide) _ h0 (by decide +kernel)
    exact noFive _ h1 (by decide)
  · exact witness 1229 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact witness 589181 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact witness 2777 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · have h0 := seed 4549 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact noFive _ h0 (by decide)
  · exact witness 53633 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · have h0 := seed 773339215189 bp773339215189 (by decide) (by decide) (by decide +kernel)
    exact noFive _ h0 (by decide)
  · have h0 := seed 252181 bp252181 (by decide) (by decide) (by decide +kernel)
    have h1 := follow 18013 bp18013 (by decide) (by decide) _ h0 (by decide +kernel)
    have h2 := follow 9007 bp9007 (by decide) (by decide) _ h1 (by decide +kernel)
    have h3 := follow 563 (by norm_num) (by decide) (by decide) _ h2 (by decide +kernel)
    exact (show 563≠5 by decide) (hThree _ h3 (by decide))
  · exact witness 3929 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact witness 1997 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)


private theorem countTwoFamilies (A B C T : Finset ℕ) (subC : C⊆A) (color : ℕ → Prop) (f g : ℕ → ℕ)
    (left : ∀ k ∈ A, ∃ p r, p≠r ∧ p∈T ∧ r∈T ∧ color p ∧ color r ∧ f p=k ∧ f r=k)
    (extra : ∀ k ∈ C, ∃ p r s, p≠r ∧ p≠s ∧ r≠s ∧
      (p∈T ∧ color p ∧ f p=k) ∧ (r∈T ∧ color r ∧ f r=k) ∧ s∈T ∧ color s ∧ f s=k)
    (right : ∀ k ∈ B, ∃ p r, p≠r ∧ (p∈T ∧ ¬color p ∧ g p=k) ∧ r∈T ∧ ¬color r ∧ g r=k) :
    (2*A.card+C.card)+2*B.card ≤ T.card := by
  classical
  let X := fun k => T.filter fun p => color p ∧ f p=k
  let Y := fun k => T.filter fun p => ¬color p ∧ g p=k
  have xSize (k : ℕ) (hk : k∈A) : 2≤(X k).card := by
    obtain ⟨p,r,ne,pT,rT,pc,rc,fp,fr⟩ := left k hk
    exact one_lt_card_iff.mpr ⟨p,r,mem_filter.mpr ⟨pT,pc,fp⟩,mem_filter.mpr ⟨rT,rc,fr⟩,ne⟩
  have weighted (k : ℕ) (hk : k∈A) : 2 + (if k∈C then 1 else 0) ≤ (X k).card := by
    by_cases hc : k∈C
    · obtain ⟨p,r,s,pr,ps,rs,pp,rr,ss⟩ := extra k hc
      have sizes : 2<(X k).card := two_lt_card_iff.mpr ⟨p,r,s,mem_filter.mpr pp,mem_filter.mpr rr,mem_filter.mpr ss,pr,ps,rs⟩
      rw [if_pos hc]; exact sizes
    · simpa [hc] using xSize k hk
  have ySize (k : ℕ) (hk : k∈B) : 2≤(Y k).card := by
    obtain ⟨p,r,ne,pm,rm⟩ := right k hk
    exact one_lt_card_iff.mpr ⟨p,r,mem_filter.mpr pm,mem_filter.mpr rm,ne⟩
  have dx : (A:Set ℕ).PairwiseDisjoint X := by
    intro k _ j _ ne
    exact disjoint_left.mpr fun {_} h h' => ne ((mem_filter.mp h).2.2.symm.trans (mem_filter.mp h').2.2)
  have dy : (B:Set ℕ).PairwiseDisjoint Y := by
    intro k _ j _ ne
    exact disjoint_left.mpr fun {_} h h' => ne ((mem_filter.mp h).2.2.symm.trans (mem_filter.mp h').2.2)
  have both : Disjoint (A.biUnion X) (B.biUnion Y) := by
    apply disjoint_left.mpr
    intro p hp hr
    obtain ⟨k,_,h⟩ := mem_biUnion.mp hp
    obtain ⟨j,_,h'⟩ := mem_biUnion.mp hr
    exact (mem_filter.mp h').2.1 (mem_filter.mp h).2.1
  have sub : A.biUnion X ∪ B.biUnion Y ⊆ T := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · obtain ⟨_,_,sub⟩ := mem_biUnion.mp h
      exact (mem_filter.mp sub).1
    · obtain ⟨_,_,sub⟩ := mem_biUnion.mp h
      exact (mem_filter.mp sub).1
  have xSum := sum_le_sum weighted
  simp only [sum_add_distrib,sum_boole,filter_mem_eq_of_subset subC] at xSum
  have ySum := sum_le_sum ySize
  rw [←card_biUnion dx] at xSum
  rw [←card_biUnion dy] at ySum
  have all := card_le_card sub
  rw [card_union_of_disjoint both] at all
  simpa [Nat.mul_comm] using (Nat.add_le_add xSum ySum).trans all

private theorem everyFamily {s t : ℕ} (T : Finset ℕ) (color : ℕ → Prop) (f g : ℕ → ℕ)
    (left : ∀ q i : ℕ, q.Prime → q^(i+1)∣s →
      ∃ p r, p≠r ∧ p∈T ∧ r∈T ∧ color p ∧ color r ∧ f p=q^(i+1) ∧ f r=q^(i+1))
    (extra : ∀ q : ℕ, q.Prime → q∣s → ∃ p r u, p≠r ∧ p≠u ∧ r≠u ∧
      (p∈T ∧ color p ∧ f p=q) ∧ (r∈T ∧ color r ∧ f r=q) ∧ u∈T ∧ color u ∧ f u=q)
    (right : ∀ q i : ℕ, q.Prime → q^(i+1)∣t →
      ∃ p r, p≠r ∧ (p∈T ∧ ¬color p ∧ g p=q^(i+1)) ∧ r∈T ∧ ¬color r ∧ g r=q^(i+1)) :
    (2*(∑ q ∈ s.primeFactors,s.factorization q)+s.primeFactors.card)+2*(∑ q ∈ t.primeFactors,t.factorization q) ≤ T.card := by
  rw [←power_card,←power_card]
  have subsetC : s.primeFactors ⊆ powers s := by
    intro q h
    have hq := h
    have pos : 0 < s.factorization q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa using hq))
    exact mem_biUnion.mpr ⟨q,hq,mem_image.mpr ⟨0,mem_range.mpr pos,by simp⟩⟩
  apply countTwoFamilies _ _ _ _ subsetC color f g
  · intro k hk
    obtain ⟨q,hq,h⟩ := mem_biUnion.mp hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have d := (pow_dvd_pow q (mem_range.mp hi)).trans (Nat.ordProj_dvd s q)
    exact left q i (Nat.prime_of_mem_primeFactors hq) d
  · intro q h
    exact extra q (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h)
  · intro k hk
    obtain ⟨q,hq,h⟩ := mem_biUnion.mp hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have d := (pow_dvd_pow q (mem_range.mp hi)).trans (Nat.ordProj_dvd t q)
    exact right q i (Nat.prime_of_mem_primeFactors hq) d

private def upper (q : ℕ) := 2^q+2^((q+1)/2)+1

private theorem two_neg_three : (2:ZMod 3)=-1 := by decide
private theorem third_nonzero : ¬((-1:ZMod 3)^2+(-1)+1=0) := by decide
set_option maxRecDepth 12000 in
private theorem two_half_1459 : (2:ZMod 1459)^729=-1 := by decide +kernel
private theorem neg_one_1459 : (-1:ZMod 1459)≠1 := by decide

set_option maxRecDepth 12000 in
private theorem large_successor_prime {p m : ℕ} (pp : p.Prime) (odd : Odd m)
    (dv : p∣(2^(243*m))^2+2^(243*m)+1) : 1813≤p ∧ p%3=1 := by
  let _ : Fact p.Prime := ⟨pp⟩
  let u : ZMod p := (2:ZMod p)^m
  let x : ZMod p := u^243
  have power : (2:ZMod p)^(243*m)=x := by dsimp [x,u]; rw [←pow_mul,Nat.mul_comm]
  have z := (ZMod.natCast_eq_zero_iff _ p).mpr dv
  push_cast at z
  rw [power] at z
  have cube : x^3=1 := by linear_combination (x-1)*z
  have p3 : p≠3 := by
    rintro rfl
    have e : u=-1 := by change (2:ZMod 3)^m=-1; rw [two_neg_three,odd.neg_one_pow]
    have xx : x=-1 := by dsimp [x]; rw [e,(by decide : Odd 243).neg_one_pow]
    rw [xx] at z
    exact third_nonzero z
  have diff : x≠1 := by
    intro one
    rw [one] at z
    have three : (3:ZMod p)=0 := by linear_combination z
    exact p3 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 p).mp three))
  have o : orderOf u=729 := by
    apply orderOf_eq_prime_pow (p:=3) (n:=5)
    · exact diff
    · change u^(243*3)=1
      rw [pow_mul]
      exact cube
  have nz : u≠0 := by
    intro h
    have eq := pow_orderOf_eq_one u
    rw [o,h,zero_pow (by decide : 729≠0)] at eq
    exact zero_ne_one eq
  have od := ZMod.orderOf_dvd_card_sub_one nz
  rw [o] at od
  have hp := pp.two_le
  have low := Nat.le_of_dvd (by omega : 0<p-1) od
  have p2 : p≠2 := by omega
  have parity := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
  have ban : p≠1459 := by
    rintro rfl
    have exp : (2:ZMod 1459)^(729*m)=1 := by
      calc (2:ZMod 1459)^(729*m) = ((2:ZMod 1459)^(243*m))^3 := by
             rw [←pow_mul]; congr 1; ring
           _ = 1 := by rw [power]; exact cube
    rw [pow_mul,two_half_1459,odd.neg_one_pow] at exp
    exact neg_one_1459 exp
  constructor <;> omega

private theorem internal {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) (ha : padicValNat 2 n%4=2)
    (he : n.factorization 11%4=2) (d223 : 223∣n) (big : 131≤q) (res : q%8=3)
    (qa : q∣padicValNat 2 n) (cp : (upper q).Prime) :
    ∃ r : ℕ, r.Prime ∧ r∣n ∧ n.factorization r=1 ∧ 1813≤r ∧ r%3=1 ∧
      ¬r∣2^padicValNat 2 n+1 ∧ ¬r∣11^n.factorization 11+1 ∧ r∣upper q+1 ∧ upper q∣n := by
  classical
  let k := (q-1)/2
  let c := 2^q+2^((q+1)/2)+1
  have odd : q=2*k+1 := by dsimp [k]; omega
  have exceptional : q%243=1 := by
    by_contra ex
    exact positive_factor_not_prime243 hn hu ha he d223 big res ex qa cp
  let m := k/243
  have kval : k=243*m := by dsimp [m]; omega
  have mOdd : Odd m := Nat.odd_iff.mpr (by omega)
  have huge : 223<c := by
    have h : 2^8≤2^q := Nat.pow_le_pow_right (by decide) (by omega)
    have below : 223<2^q := lt_of_lt_of_le (by decide : 223<2^8) h
    exact lt_of_lt_of_le below ((Nat.le_add_right (2^q) (2^((q+1)/2))).trans (Nat.le_succ _))
  have cd : c∣2^(2*q)+1 := by
    let x := 2^k
    obtain ⟨v,hv⟩ : ∃ v : ℕ, x=v+1 := ⟨x-1,by have h : 0<x := pow_pos (by decide) _; omega⟩
    have masked : c=2*v*v+6*v+5 := by
      have half : (q+1)/2=k+1 := by omega
      change 2^q+2^((q+1)/2)+1=_
      rw [half,odd,pow_succ,pow_succ,Nat.mul_comm 2 k,pow_mul]
      change x^2*2+x*2+1=_
      rw [hv]; ring
    rw [masked,show 2*q=4*k+2 by omega,OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1.two_pow_four_mul_add_two]
    change 2*v*v+6*v+5 ∣ 4*x^4+1
    rw [hv,OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1.aurif_identity]
    exact dvd_mul_left _ _
  have seed := cd.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1.dvd_of_odd_factor ha (by omega : q%2=1) qa)
  let P := (n.primeFactors.erase 2).filter (fun p => p∉({11}:Finset ℕ))
  obtain ⟨h11,simples⟩ := simple_of_unique_repeated hn.2.ne' hu
  have mem11 := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,h11,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn mem11 (by decide) simples
  rw [Nat.factorization_def n Nat.prime_two] at E
  have roots := prime_dvd_prime_pow (z:=11) (e:=n.factorization 11) (by decide)
  obtain ⟨up,binary,_,spent,_,_,_,elevenSpent⟩ := facts hP roots E
  have cP : c∈P := binary c cp (by omega) (fun h => by have := mem_singleton.mp h; omega) seed
  have ee : c+1=2*((2^k)^2+2^k+1) := by
    have half : (q+1)/2=k+1 := by omega
    change (2^q+2^((q+1)/2)+1)+1=_
    rw [half,odd,pow_succ,pow_succ,Nat.mul_comm 2 k,pow_mul]
    ring
  have pos : 1 < (2^k)^2+2^k+1 := by apply Nat.succ_lt_succ; positivity
  obtain ⟨r,rp,rdiv⟩ := Nat.exists_prime_and_dvd (show (2^k)^2+2^k+1≠1 by omega)
  have cert := large_successor_prime rp mOdd (kval ▸ rdiv)
  have r2 : r≠2 := by have := cert.1; omega
  have r11 : r∉({11}:Finset ℕ) := fun h => by have := mem_singleton.mp h; have := cert.1; omega
  have rd : r∣c+1 := ee ▸ rdiv.mul_left 2
  have rP : r∈P := up r rp r2 r11 c cP rd
  have rin := mem_of_mem_erase (mem_filter.mp rP).1
  have cin := mem_of_mem_erase (mem_filter.mp cP).1
  have internalA : ¬r∣2^padicValNat 2 n+1 := fun seed => spent r rp r2 r11 seed c cP rd
  have internalB : ¬r∣11^n.factorization 11+1 := fun seed => elevenSpent r rp r2 r11 (by simpa [add_comm] using seed) c cP rd
  exact ⟨r,rp,Nat.dvd_of_mem_primeFactors rin,simples r rin r2 (fun h => r11 (mem_singleton.mpr h)),cert.1,cert.2,
    internalA,internalB,rd,Nat.dvd_of_mem_primeFactors cin⟩

private theorem upper_strict : StrictMono upper := by
  intro a b ab
  have pw := Nat.pow_lt_pow_right (by decide : 1<2) ab
  have h := Nat.pow_le_pow_right (by decide : 0<2) (show (a+1)/2≤(b+1)/2 by omega)
  change 2^a+2^((a+1)/2)+1 < 2^b+2^((b+1)/2)+1
  exact Nat.add_lt_add_right (Nat.add_lt_add_of_lt_of_le pw h) 1

private theorem three_if_composite {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) (ha : padicValNat 2 n%4=2)
    (qp : q.Prime) (big : 131≤q) (res : q%8=3) (qa : q∣padicValNat 2 n) (bad : ¬(upper q).Prime) :
    ∃ p r s : ℕ, p.Prime ∧ r.Prime ∧ s.Prime ∧ p≠r ∧ p≠s ∧ r≠s ∧
      p∣4^q+1 ∧ r∣4^q+1 ∧ s∣4^q+1 ∧
      orderOf (-4:ZMod p)=q ∧ orderOf (-4:ZMod r)=q ∧ orderOf (-4:ZMod s)=q := by
  classical
  let k := (q-1)/2
  have odd : q=2*k+1 := by dsimp [k]; omega
  let x := 2^k
  obtain ⟨v,hv⟩ : ∃ v : ℕ, x=v+1 := ⟨x-1,by have h : 0<x := pow_pos (by decide) _; omega⟩
  let L := 2*v*v+2*v+1
  let R := 2*v*v+6*v+5
  have Rval : 2^q+2^((q+1)/2)+1=R := by
    have half : (q+1)/2=k+1 := by omega
    rw [half,odd,pow_succ,pow_succ,Nat.mul_comm 2 k,pow_mul]
    change x^2*2+x*2+1=_
    rw [hv]; dsimp [R]; ring
  have sub : 4^q+1=2^(2*q)+1 := by rw [pow_mul]; norm_num
  have total : 4^q+1=L*R := by
    rw [sub,show 2*q=4*k+2 by omega,OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1.two_pow_four_mul_add_two]
    change 4*x^4+1=L*R
    rw [hv]; exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1.aurif_identity v
  have r5 : ¬5∣R := by
    obtain ⟨j,hj⟩ : ∃ j : ℕ, q=8*j+3 := ⟨q/8,by omega⟩
    have half : (q+1)/2=4*j+2 := by omega
    have key : R%5=3 := by
      rw [←Rval,half,hj,show 8*j+3=4*(2*j)+3 by omega,pow_add,pow_add 2 (4*j) 2,pow_mul,pow_mul 2 4 j]
      norm_num [Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
    omega
  have l5 : 5∣L := by
    have d : 5∣4^q+1 := by simpa using (qp.odd_of_ne_two (by omega)).nat_add_dvd_pow_add_pow 4 1
    rw [total] at d
    exact ((show Nat.Prime 5 by decide).dvd_mul.mp d).resolve_right r5
  have large : 5<L := by
    have kb : 2≤k := by omega
    have xb : 4≤x := Nat.pow_le_pow_right (by decide : 0<2) kb
    dsimp [L]; nlinarith only [hv,xb,Nat.zero_le (v*v)]
  have rbig : 1<R := by dsimp [R]; omega
  have comp : ¬R.Prime := Rval ▸ bad
  have cop : L.Coprime R := by
    by_contra bad
    obtain ⟨p,hp,pL,pR⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have diff : p∣4*2^k := by
      have eq : R=L+4*2^k := by change R=L+4*x; rw [hv]; dsimp [L,R]; ring
      rw [eq] at pR
      exact (Nat.dvd_add_iff_right pL).mpr pR
    have d : p∣2^(2+k) := by simpa [pow_add] using diff
    have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow d)
    subst p
    have eq : L=2*(v*v+v)+1 := by dsimp [L]; ring
    rw [eq] at pL; omega
  have lift : 4^q+1∣2^padicValNat 2 n+1 := sub ▸ OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1.dvd_of_odd_factor ha (by omega : q%2=1) qa
  obtain ⟨h11,simples⟩ := simple_of_unique_repeated hn.2.ne' hu
  have mem11 := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,h11,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn mem11 (by decide) simples
  rw [Nat.factorization_def n Nat.prime_two] at E
  have roots := prime_dvd_prime_pow (z:=11) (e:=n.factorization 11) (by decide)
  obtain ⟨_,_,_,_,square,_⟩ := facts hP roots E
  have free (p : ℕ) (pp : p.Prime) (sq : p*p∣4^q+1) : False := by
    have d := (dvd_mul_right p p).trans sq
    have p2 : p≠2 := by
      rintro rfl
      rw [odd,pow_succ] at d
      omega
    have p11 : p≠11 := by
      rintro rfl
      let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
      have z := (ZMod.natCast_eq_zero_iff _ 11).mpr d
      push_cast at z
      have h : ((2:ZMod 11)^q)^2 = -1 := by
        rw [←pow_mul,Nat.mul_comm,pow_mul,show (2:ZMod 11)^2=4 by norm_num]
        linear_combination z
      exact ZMod.mod_four_ne_three_of_sq_eq_neg_one h (by decide)
    exact square p pp p2 (fun h => p11 (mem_singleton.mp h)) (sq.trans lift)
  obtain ⟨p,r,s,pp,rp,sp,p5,r5,s5,pr,ps,rs,pd,rd,sd⟩ :=
    distinct_of_squarefree total cop large rbig comp l5 r5 free
  have exactOrder (p : ℕ) (pp : p.Prime) (ne : p≠5) (d : p∣4^q+1) : orderOf (-4:ZMod p)=q := by
    have z := (ZMod.natCast_eq_zero_iff _ p).mpr d
    push_cast at z
    have dord := orderOf_dvd_iff_pow_eq_one.mpr (show (-4:ZMod p)^q=1 by
      rw [(qp.odd_of_ne_two (by omega)).neg_pow]; linear_combination -z)
    rcases (Nat.dvd_prime qp).mp dord with one|done
    · have eq := pow_orderOf_eq_one (-4:ZMod p)
      rw [one,pow_one] at eq
      have five : (5:ZMod p)=0 := by linear_combination -eq
      exact (ne ((Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 5)).mp ((ZMod.natCast_eq_zero_iff 5 p).mp five))).elim
    · exact done
  exact ⟨p,r,s,pp,rp,sp,pr,ps,rs,pd,rd,sd,exactOrder p pp p5 pd,exactOrder r rp r5 rd,exactOrder s sp s5 sd⟩

private def allLarge (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun p => n.factorization p=1 ∧ 1813≤p ∧ p%3=1

private def wheel : List ℕ := [2,5,7,11,13,17,19,23,29]

private def tiny : Finset ℕ :=
  ((((List.range 302).map fun k => 6*k+1).filter fun r =>
    r % 5 != 4 && wheel.all fun z => r == z || r % z != 0)).toFinset

private theorem tiny_mem {r : ℕ} (rp : r.Prime) (r2 : r≠2) (res : r%3=1)
    (five : r%5≠4) (bound : r<1813) : r∈tiny := by
  have odd := Nat.odd_iff.mp (rp.odd_of_ne_two r2)
  have val : 6*(r/6)+1=r := by omega
  apply List.mem_toFinset.mpr
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨r/6,List.mem_range.mpr (by omega),val⟩,?_⟩
  simp only [Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq]
  refine ⟨five,?_⟩
  intro z hz
  have zp : z.Prime := (show ∀ p∈wheel,p.Prime by decide +kernel) z hz
  by_cases eq : r=z
  · exact Or.inl eq
  · exact Or.inr fun h => eq ((Nat.prime_dvd_prime_iff_eq zp rp).mp (Nat.dvd_of_mod_eq_zero h)).symm

set_option maxRecDepth 20000 in
private theorem capacity_cert : 0<(∏ p∈tiny,p) ∧ 2*(∏ p∈tiny,p)<121^149 := by decide +kernel

private theorem capacity {n w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) (ha : padicValNat 2 n%4=2)
    (wp : w.Prime) (wn : w∣n) (wb : 121^149≤w) (w4 : w%4=1) (w11 : w%11≠10) :
    ∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 1813≤p ∧ p%3=1 ∧
      ¬p∣2^padicValNat 2 n+1 ∧ ¬p∣11^(n.factorization 11)+1 ∧ p∣w+1 := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun p => p∉({11}:Finset ℕ))
  obtain ⟨h11,simples⟩ := simple_of_unique_repeated hn.2.ne' hu
  have mem11 := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,h11,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn mem11 (by decide) simples
  rw [Nat.factorization_def n Nat.prime_two] at E
  have roots := prime_dvd_prime_pow (z:=11) (e:=n.factorization 11) (by decide)
  obtain ⟨up,binary,unique,spent,_,square,_,spentB⟩ := facts hP roots E
  have b5 := five_dvd_two_pow_add_one ha
  have mem5 := binary 5 (by decide) (by decide) (by decide) b5
  have wbig : 11<w := lt_of_lt_of_le (by decide : 11<121^149) wb
  have wP : w∈P := mem_filter.mpr ⟨mem_erase.mpr ⟨by omega,Nat.mem_primeFactors.mpr ⟨wp,wn,hn.2.ne'⟩⟩,
    fun h => by have := mem_singleton.mp h; omega⟩
  let K := (w+1)/2
  have eq : w+1=2*K := by dsimp [K]; omega
  have ko : Odd K := Nat.odd_iff.mpr (by omega)
  have k11 : ¬11∣K := by omega
  have kd : K∣w+1 := eq ▸ dvd_mul_left _ _
  have data {p : ℕ} (pp : p.Prime) (d : p∣K) : p∈P ∧ p≠2 ∧ p∉({11}:Finset ℕ) ∧ p%3=1 ∧ p%5≠4 := by
    have p2 : p≠2 := by rintro rfl; have := Nat.odd_iff.mp ko; omega
    have p11 : p∉({11}:Finset ℕ) := fun h => k11 ((mem_singleton.mp h) ▸ d)
    have rd := d.trans kd
    have rP : p∈P := up p pp p2 p11 w wP rd
    have r5 : p≠5 := fun h => spent 5 (by decide) (by decide) (by decide) b5 w wP (h ▸ rd)
    have mod3ne : p%3≠2 := by
      intro h
      exact r5 (unique 3 (by decide) (by decide) (by decide) p rP 5 mem5 (by omega) (by decide))
    have modzero : p%3≠0 := by
      intro z
      have eq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero z)
      have ww := unique 3 (by decide) (by decide) (by decide) w wP 5 mem5 (eq3 ▸ rd) (by decide)
      omega
    exact ⟨rP,p2,p11,by omega,fun h => spent 5 (by decide) (by decide) (by decide) b5 p rP (by omega)⟩
  have sf : Squarefree K := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pp sq
    have d := (dvd_mul_right p p).trans sq
    obtain ⟨_,ne2,ne11,_⟩ := data pp d
    exact square p pp ne2 ne11 w wP (sq.trans kd)
  have large : ∃ p∈K.primeFactors,1813≤p := by
    by_contra! fail
    have sub : K.primeFactors⊆tiny := by
      intro p mem
      have pp := Nat.prime_of_mem_primeFactors mem
      have d := Nat.dvd_of_mem_primeFactors mem
      obtain ⟨_,ne,_,m3,m5⟩ := data pp d
      exact tiny_mem pp ne m3 m5 (fail p mem)
    have cd := Finset.prod_dvd_prod_of_subset K.primeFactors tiny (fun p => p) sub
    rw [Nat.prod_primeFactors_of_squarefree sf] at cd
    have upper := Nat.le_of_dvd capacity_cert.1 cd
    have limit := capacity_cert.2
    omega
  obtain ⟨p,mem,pl⟩ := large
  have pp := Nat.prime_of_mem_primeFactors mem
  have d := Nat.dvd_of_mem_primeFactors mem
  obtain ⟨pP,ne2,ne11,m3,_⟩ := data pp d
  have pin := mem_of_mem_erase (mem_filter.mp pP).1
  have rd := d.trans kd
  exact ⟨p,pp,Nat.dvd_of_mem_primeFactors pin,simples p pin ne2 (fun h => ne11 (mem_singleton.mpr h)),pl,m3,
    (fun h => spent p pp ne2 ne11 h w wP rd),(fun h => spentB p pp ne2 ne11 (by simpa [add_comm] using h) w wP rd),rd⟩

private def layerValue (q i : ℕ) : ℕ :=
  let y := 121^(q^i)
  (y^q+1)/(y+1)

private theorem repeated_layer {q : ℕ} (hq : q.Prime) (big : 151≤q) (i : ℕ) :
    121^149≤layerValue q i ∧ layerValue q i%4=1 ∧ layerValue q i%11=1 ∧
      (∀ p : ℕ, p.Prime → p∣layerValue q i → p∣121^(q^(i+1))+1 ∧ orderOf (-121:ZMod p)=q^(i+1)) := by
  classical
  let y := 121^(q^i)
  let D := layerValue q i
  have oddQ := hq.odd_of_ne_two (by omega)
  have mul : D*(y+1)=y^q+1 := Nat.div_mul_cancel (by simpa using oddQ.nat_add_dvd_pow_add_pow y 1)
  have link : 121^(q^(i+1))=y^q := by rw [pow_succ,pow_mul]
  have yb : 121≤y := Nat.pow_le_pow_right (by decide : 0<121) (pow_pos hq.pos i)
  have ysize : y+1 ≤ y^2 := by nlinarith
  have upper : y^149*(y+1) ≤ y^q := calc
    y^149*(y+1) ≤ y^149*y^2 := Nat.mul_le_mul_left _ ysize
    _ = y^151 := (pow_add y 149 2).symm
    _ ≤ y^q := Nat.pow_le_pow_right (by omega) big
  have bound : 121^149≤D := by
    have pre := Nat.pow_le_pow_left yb 149
    by_contra! bad
    have h : D*(y+1)<y^149*(y+1) := Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le bad pre) (Nat.succ_pos y)
    rw [mul] at h
    exact (Nat.not_lt_of_ge (upper.trans (Nat.le_succ _))) h
  have y8 : y%8=1 := by
    dsimp [y]
    rw [Nat.pow_mod]
    norm_num
  have yy8 : y^q%8=1 := by rw [Nat.pow_mod,y8,one_pow]; decide
  have y11 : y%11=0 := by
    dsimp [y]
    rw [Nat.pow_mod,show 121%11=0 by decide,zero_pow (pow_ne_zero _ hq.ne_zero)]
    decide
  have yy11 : y^q%11=0 := by rw [Nat.pow_mod,y11,zero_pow hq.ne_zero]; decide
  have mod8 := congrArg (fun v : ℕ => v%8) mul
  change (D*(y+1))%8=(y^q+1)%8 at mod8
  rw [Nat.mul_mod,Nat.add_mod y 1 8,Nat.add_mod (y^q) 1 8,y8,yy8] at mod8
  have mod11 := congrArg (fun v : ℕ => v%11) mul
  change (D*(y+1))%11=(y^q+1)%11 at mod11
  rw [Nat.mul_mod,Nat.add_mod y 1 11,Nat.add_mod (y^q) 1 11,y11,yy11] at mod11
  change (D%8*2)%8=2 at mod8
  change (D%11*1)%11=1 at mod11
  refine ⟨bound,(by omega : D%4=1),(by omega : D%11=1),?_⟩
  intro p hp hd
  have fresh : ¬p∣y+1 := by
    intro old
    have sumEq : (D:ℤ) = ∑ j ∈ range q, (-(y:ℤ))^j := by
      have geom := geom_sum_mul (-(y:ℤ)) q
      rw [oddQ.neg_pow] at geom
      have castMul : (D:ℤ)*((y:ℤ)+1)=(y:ℤ)^q+1 := by exact_mod_cast mul
      apply mul_right_cancel₀ (by positivity : (y:ℤ)+1≠0)
      linear_combination castMul + geom
    have geom := congrArg (fun z : ℤ => (z:ZMod p)) sumEq
    push_cast at geom
    have oldz := (ZMod.natCast_eq_zero_iff (y+1) p).mpr old
    have negy : -(y:ZMod p)=1 := by push_cast at oldz; linear_combination -oldz
    have dz := (ZMod.natCast_eq_zero_iff D p).mpr hd
    rw [geom,negy] at dz
    simp at dz
    have eq := (Nat.prime_dvd_prime_iff_eq hp hq).mp ((ZMod.natCast_eq_zero_iff q p).mp dz)
    subst p
    let _ : Fact q.Prime := ⟨hq⟩
    have bad : (122:ZMod q)=0 := by
      push_cast at oldz
      have yy : (y:ZMod q)=121 := by simp [y,ZMod.pow_card_pow]
      rw [yy] at oldz
      exact_mod_cast oldz
    have dq := (ZMod.natCast_eq_zero_iff 122 q).mp bad
    exact (Nat.not_le_of_gt (show 122<q by omega)) (Nat.le_of_dvd (by decide) dq)

  have seed : p∣121^(q^(i+1))+1 := by rw [link,←mul]; exact hd.trans (dvd_mul_right D (y+1))
  have test (k : ℕ) : (-121:ZMod p)^(q^k)=1 ↔ p∣121^(q^k)+1 := by
    rw [(show Odd (q^k) from oddQ.pow).neg_pow,←ZMod.natCast_eq_zero_iff]
    push_cast
    constructor <;> intro h <;> linear_combination -h
  exact ⟨seed,Nat.eq_prime_pow_of_dvd_least_prime_pow hq
    (fun h => fresh ((test i).mp (orderOf_dvd_iff_pow_eq_one.mp h)))
    (orderOf_dvd_iff_pow_eq_one.mpr ((test (i+1)).mpr seed))⟩

private theorem project_eleven {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2∣n ↔ p=11) (he : n.factorization 11 % 4=2)
    (ha : padicValNat 2 n % 4=2)
    (qp : q.Prime) (big : 151 ≤ q) (i : ℕ) (divides : q^(i+1)∣n.factorization 11 / 2) {p : ℕ} (hp : p.Prime) (small : p∣121^(q^(i+1))+1)
    (ord : orderOf (-121:ZMod p)=q^(i+1)) :
    p ∣ 11^n.factorization 11+1 ∧ ¬p ∣ 2^padicValNat 2 n+1 ∧
      p ∣ n ∧ n.factorization p=1 ∧ orderOf (-121:ZMod p)=q^(i+1) ∧ 12*q^(i+1) ∣ p-1 := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  have pos := pow_pos qp.pos (i+1)
  have nonzero : (-121:ZMod p) ≠ 0 := by
    intro h
    have eq := pow_orderOf_eq_one (-121:ZMod p)
    rw [ord,h,zero_pow pos.ne'] at eq
    exact zero_ne_one eq
  have orderD := ZMod.orderOf_dvd_card_sub_one nonzero
  rw [ord] at orderD
  have pbound := hp.two_le
  have lower := Nat.le_of_dvd (by omega : 0<p-1) orderD
  have lower2 : q ≤ q^(i+1) := by simpa using Nat.pow_le_pow_right qp.pos (show 1 ≤ i+1 by omega)
  have p2 : p≠2 := by omega
  have p11 : p≠11 := by omega
  obtain ⟨m,hm⟩ := divides
  have mOdd : Odd m := by
    have oddAll : Odd (q^(i+1)*m) := by rw [←hm]; exact Nat.odd_iff.mpr (by omega)
    exact (Nat.odd_mul.mp oddAll).2
  have lift : 121^(q^(i+1))+1 ∣ 11^n.factorization 11+1 := by
    have ax : n.factorization 11=2*(q^(i+1)*m) := by omega
    have z := mOdd.nat_add_dvd_pow_add_pow (121^(q^(i+1))) 1
    simpa [ax,pow_mul] using z
  have seed := small.trans lift
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({11}:Finset ℕ))
  obtain ⟨h11,simples⟩ := simple_of_unique_repeated hn.2.ne' hu
  have mem11 := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,h11,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn mem11 (by decide) simples
  rw [Nat.factorization_def n Nat.prime_two] at E
  have roots := prime_dvd_prime_pow (z:=11) (e:=n.factorization 11) (by decide)
  obtain ⟨_,binary,unique,_,_,_,repeated,_⟩ := facts hP roots E
  have nz11 : p∉({11}:Finset ℕ) := fun h => p11 (mem_singleton.mp h)
  have seed' : p ∣ 1+11^n.factorization 11 := by simpa [add_comm] using seed
  have inP : p∈P := repeated p hp p2 nz11 seed'
  have pIn := mem_of_mem_erase (mem_filter.mp inP).1
  have pd := Nat.dvd_of_mem_primeFactors pIn
  have simple := simples p pIn p2 p11
  have exclusive : ¬p∣2^padicValNat 2 n+1 := fun b =>
    S_sq hP roots E hp p2 nz11 ((mul_dvd_mul b seed').mul_right _)
  have b5 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.five_dvd_two_pow_add_one ha
  have h5 := binary 5 (by decide) (by decide) (by decide) b5
  have mod3not : p%3≠2 := by
    intro h
    have eq := unique 3 (by decide) (by decide) (by decide) p inP 5 h5 (by omega) (by decide)
    omega
  have mod3ne : p%3≠0 := by
    intro zero
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero zero)
    omega
  have z := (ZMod.natCast_eq_zero_iff _ p).mpr small
  push_cast at z
  have square : ((11:ZMod p)^(q^(i+1)))^2 = -1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,show (11:ZMod p)^2=121 by norm_num]
    linear_combination z
  have mod4 := ZMod.mod_four_ne_three_of_sq_eq_neg_one square
  have oddP := Nat.odd_iff.mp (hp.odd_of_ne_two p2)
  have twelve : 12∣p-1 := by omega
  have cq : Nat.Coprime 12 q := (qp.coprime_iff_not_dvd.mpr (fun h =>
    (Nat.not_le_of_gt (show 12<q by omega)) (Nat.le_of_dvd (by decide) h))).symm
  exact ⟨seed,exclusive,pd,simple,ord,(cq.pow_right _).mul_dvd_of_dvd_of_dvd twelve orderD⟩



private def ElevenWitness (n k p : ℕ) : Prop :=
  p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 1813≤p ∧ p%3=1 ∧ ¬p∣2^padicValNat 2 n+1 ∧
  ((p∣11^n.factorization 11+1 ∧ orderOf (-121:ZMod p)=k) ∨
    (¬p∣11^n.factorization 11+1 ∧ ∃ w : ℕ, w.Prime ∧ w∣n ∧ 11<w ∧ w∣11^n.factorization 11+1 ∧ p∣w+1 ∧ orderOf (-121:ZMod w)=k))

private theorem two_eleven {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) (he : n.factorization 11%4=2)
    (ha : padicValNat 2 n%4=2) (qp : q.Prime) (big : 151≤q) (i : ℕ)
    (d : q^(i+1)∣n.factorization 11/2) :
    ∃ p r : ℕ, p≠r ∧ ElevenWitness n (q^(i+1)) p ∧ ElevenWitness n (q^(i+1)) r := by
  classical
  let D := layerValue q i
  obtain ⟨db,d4,d11,divide⟩ := repeated_layer qp big i
  have lower : 1813≤D := le_trans (by decide : 1813≤121^149) db
  have project {p : ℕ} (pp : p.Prime) (pd : p∣D) :
      p∣11^(n.factorization 11)+1 ∧ orderOf (-121:ZMod p)=q^(i+1) ∧ ElevenWitness n (q^(i+1)) p := by
    obtain ⟨small,ord⟩ := divide p pp pd
    obtain ⟨seed,ex,pn,sp,_,cc⟩ := project_eleven hn hu he ha qp big i d pp small ord
    have hp := pp.two_le
    have lb := Nat.le_of_dvd (by omega : 0<p-1) cc
    have lq : q ≤ q^(i+1) := by simpa using Nat.pow_le_pow_right qp.pos (show 1 ≤ i+1 by omega)
    have d12 : 12∣p-1 := (dvd_mul_right 12 _).trans cc
    exact ⟨seed,ord,pp,pn,sp,by omega,by omega,ex,Or.inl ⟨seed,ord⟩⟩
  by_cases DP : D.Prime
  · obtain ⟨seed,ord,first⟩ := project DP (dvd_refl D)
    have dn := first.2.1
    obtain ⟨r,rp,rn,sr,rl,rm,ra,rb,rd⟩ := capacity hn hu ha DP dn db d4 (by omega)
    have diff : D≠r := fun h => rb (h ▸ seed)
    exact ⟨D,r,diff,first,rp,rn,sr,rl,rm,ra,Or.inr ⟨rb,D,DP,dn,by omega,seed,rd,ord⟩⟩
  have raw : D∣121^(q^(i+1))+1 := by
    let y := 121^(q^i)
    have od := qp.odd_of_ne_two (by omega)
    have mul : D*(y+1)=y^q+1 := Nat.div_mul_cancel (by simpa using od.nat_add_dvd_pow_add_pow y 1)
    rw [pow_succ,pow_mul]
    exact ⟨y+1,mul.symm⟩
  have lift : 121^(q^(i+1))+1 ∣ 11^n.factorization 11+1 := by
    obtain ⟨m,hm⟩ := d
    have mOdd : Odd m := (Nat.odd_mul.mp (show Odd (q^(i+1)*m) by rw [←hm]; exact Nat.odd_iff.mpr (by omega))).2
    have ax : n.factorization 11=2*(q^(i+1)*m) := by omega
    simpa [ax,pow_mul] using mOdd.nat_add_dvd_pow_add_pow (121^(q^(i+1))) 1
  have bigSeed : D∣1+11^n.factorization 11 := by simpa [add_comm] using raw.trans lift
  obtain ⟨h11,simples⟩ := simple_of_unique_repeated hn.2.ne' hu
  have mem11 := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,h11,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn mem11 (by decide) simples
  rw [Nat.factorization_def n Nat.prime_two] at E
  have roots := prime_dvd_prime_pow (z:=11) (e:=n.factorization 11) (by decide)
  let p := D.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p∣D := Nat.minFac_dvd D
  have pl : p<D := (Nat.not_prime_iff_minFac_lt (by omega)).mp DP
  obtain ⟨k,hk⟩ := pd
  have kl : 1<k := by by_contra! bad; interval_cases k <;> simp_all
  obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd (show k≠1 by omega)
  have pD : p∣D := Nat.minFac_dvd D
  have rD : r∣D := hk ▸ rd.mul_left p
  have pW := (project pp pD).2.2
  have rW := (project rp rD).2.2
  have diff : p≠r := by
    rintro rfl
    have sq : p*p∣D := hk ▸ mul_dvd_mul_left p rd
    have lb := pW.2.2.2.1
    exact S_sq hP roots E pp (by omega) (fun h => by have := mem_singleton.mp h; omega)
      (((sq.trans bigSeed).mul_left _).mul_right _)
  exact ⟨p,r,diff,pW,rW⟩

private def V (d : ℕ) := 2^((d-1)/2)-1
private def L (d : ℕ) := 2*V d*V d+2*V d+1
private def R (d : ℕ) := 2*V d*V d+6*V d+5

private theorem split_forms {d : ℕ} (odd : Odd d) :
    L d+2^((d+1)/2)=2^d+1 ∧ R d=2^d+1+2^((d+1)/2) ∧
    L d*R d=4^d+1 ∧ (L d).Coprime (R d) ∧ 2^((d-1)/2)≤L d ∧ L d≤R d := by
  let k := (d-1)/2
  have od := Nat.odd_iff.mp odd
  have ex : d=2*k+1 := by dsimp [k]; omega
  have half : (d+1)/2=k+1 := by omega
  let x := 2^k
  let v := V d
  have xv : x=v+1 := by change 2^k=2^k-1+1; have h : 0<2^k := pow_pos (by decide) _; omega
  have y : 2^d=x^2*2 := by rw [ex,pow_succ,Nat.mul_comm 2 k,pow_mul]
  have xx : 2^((d+1)/2)=x*2 := by rw [half,pow_succ]
  have product : L d*R d=4^d+1 := by
    have power : 4^d=2^(2*d) := by rw [pow_mul]; norm_num
    rw [power,show 2*d=4*k+2 by omega,OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1.two_pow_four_mul_add_two]
    change _=4*x^4+1
    rw [xv]; exact (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1.aurif_identity v).symm
  have cop : (L d).Coprime (R d) := by
    by_contra bad
    obtain ⟨p,hp,pl,pr⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have eq : R d=L d+4*2^k := by change R d=L d+4*x; rw [xv]; dsimp [R,L,v]; ring
    rw [eq] at pr
    have pw : p∣2^(2+k) := by simpa [pow_add] using (Nat.dvd_add_iff_right pl).mpr pr
    have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow pw)
    subst p
    have e : L d=2*(v*v+v)+1 := by dsimp [L,v]; ring
    rw [e] at pl; omega
  refine ⟨?_,?_,product,cop,?_,?_⟩
  · rw [y,xx,xv]; dsimp [L,v]; ring
  · rw [y,xx,xv]; dsimp [R,v]; ring
  · change x≤L d
    rw [xv]; change v+1≤2*v*v+2*v+1; omega
  · dsimp [L,R]; omega

private theorem half_transform {d q : ℕ} (dOdd : Odd d) (res : q%8=3) :
    (d*q+1)/2=(d+1)/2+d*((q-1)/2) := by
    obtain ⟨j,hj⟩ := dOdd
    obtain ⟨e,he⟩ : ∃ e : ℕ,q=8*e+3 := ⟨q/8,by omega⟩
    have dh : (d+1)/2=j+1 := by omega
    have qh : (q-1)/2=4*e+1 := by omega
    rw [dh,qh,he,hj]
    rw [show (2*j+1)*(8*e+3)+1 = 2*(j+1+(2*j+1)*(4*e+1)) by ring,Nat.mul_div_cancel_left _ (by decide)]

private theorem switched {d q : ℕ} (dOdd : Odd d) (res : q%8=3) :
    L d ∣ R (d*q) ∧ R d ∣ L (d*q) := by
  have qOdd := Nat.odd_iff.mpr (by omega : q%2=1)
  obtain ⟨l0,r0,pr,_,_,_⟩ := split_forms dOdd
  obtain ⟨l1,r1,_,_,_,_⟩ := split_forms (dOdd.mul qOdd)
  have exp := half_transform dOdd res
  have transforms (w : ℕ) (dw : w∣4^d+1) :
      (2:ZMod w)^(d*q)=-((2:ZMod w)^d) ∧
      (2:ZMod w)^((d*q+1)/2)=(2:ZMod w)^((d+1)/2)*(2:ZMod w)^d ∧
      ((2:ZMod w)^d)^2=-1 := by
    let u := (2:ZMod w)^d
    have z := (ZMod.natCast_eq_zero_iff _ w).mpr dw
    push_cast at z
    have sq : u^2=-1 := by
      change ((2:ZMod w)^d)^2=-1
      rw [←pow_mul,Nat.mul_comm,pow_mul,show (2:ZMod w)^2=4 by norm_num]
      linear_combination z
    have u4 : u^4=1 := by calc u^4 = (u^2)^2 := by ring
                                _ = 1 := by rw [sq]; ring
    obtain ⟨e,he⟩ : ∃ e : ℕ,q=8*e+3 := ⟨q/8,by omega⟩
    have xq : u^q=-u := by rw [show q=4*(2*e)+3 by omega,pow_add,pow_mul,u4,one_pow,one_mul,pow_succ u 2,sq]; ring
    have halfp : u^((q-1)/2)=u := by rw [show (q-1)/2=4*e+1 by omega,pow_succ,pow_mul,u4,one_pow,one_mul]
    refine ⟨by rw [pow_mul]; exact xq,?_,sq⟩
    rw [exp,pow_add,pow_mul 2 d ((q-1)/2)]
    exact congrArg (fun z => (2:ZMod w)^((d+1)/2)*z) halfp
  constructor
  · let w := L d
    have dw := pr ▸ dvd_mul_right (L d) (R d)
    obtain ⟨a,b,sq⟩ := transforms w dw
    have z := congrArg (fun t : ℕ => (t:ZMod w)) l0
    have z' := congrArg (fun t : ℕ => (t:ZMod w)) r1
    push_cast at z z'
    have zw : (L d:ZMod w)=0 := (ZMod.natCast_eq_zero_iff _ w).mpr (dvd_refl _)
    rw [zw,zero_add] at z
    apply (ZMod.natCast_eq_zero_iff _ w).mp
    rw [z',a,b,z]
    linear_combination sq
  · let w := R d
    have dw := pr ▸ dvd_mul_left (R d) (L d)
    obtain ⟨a,b,sq⟩ := transforms w dw
    have z := congrArg (fun t : ℕ => (t:ZMod w)) r0
    have z' := congrArg (fun t : ℕ => (t:ZMod w)) l1
    push_cast at z z'
    have zw : (R d:ZMod w)=0 := (ZMod.natCast_eq_zero_iff _ w).mpr (dvd_refl _)
    rw [zw] at z
    rw [a,b] at z'
    apply (ZMod.natCast_eq_zero_iff _ w).mp
    linear_combination z' + ((2:ZMod w)^d)*z + sq

private theorem value_four {d : ℕ} (od : Odd d) (big : 7≤d) : L d%4=1 ∧ R d%4=1 := by
  obtain ⟨l,r,_,_,_,_⟩ := split_forms od
  have pow4 (k : ℕ) (h : 2≤k) : 4∣2^k := (pow_dvd_pow 2 h : 2^2∣2^k)
  have u := pow4 d (by omega)
  have v := pow4 ((d+1)/2) (by omega)
  omega

private theorem quotient_size {d q x y : ℕ} (od : Odd d) (res : q%8=3)
    (dl : 523≤d) (ql : 523≤q) (ex : x*R d=L (d*q)) (ey : y*L d=R (d*q)) :
    121^149≤x ∧ 121^149≤y ∧ x%4=1 ∧ y%4=1 := by
  have oq := Nat.odd_iff.mpr (by omega : q%2=1)
  obtain ⟨_,_,pr,_,_,lr⟩ := split_forms od
  obtain ⟨_,_,_,_,low,both⟩ := split_forms (od.mul oq)
  have lx : 0<L d := by dsimp [L]; omega
  have ds : R d≤4^d+1 := pr ▸ Nat.le_mul_of_pos_left _ lx
  have four : 4^d=2^(2*d) := by rw [pow_mul]; norm_num
  have ds' : R d≤2^(2*d+1) := by rw [four] at ds; rw [pow_succ]; have : 0<2^(2*d) := pow_pos (by decide) _; omega
  have lb := Nat.mul_le_mul_left d ql
  have gap : 1031+(2*d+1) ≤ (d*q-1)/2 := by omega
  have key : 121^149*R d≤L (d*q) := calc
    121^149*R d ≤ 2^1031*2^(2*d+1) := Nat.mul_le_mul (by decide +kernel) ds'
    _ = 2^(1031+(2*d+1)) := (pow_add ..).symm
    _ ≤ 2^((d*q-1)/2) := Nat.pow_le_pow_right (by decide) gap
    _ ≤ L (d*q) := low
  have sizeL := (Nat.le_of_mul_le_mul_right (ex ▸ key) (lx.trans_le lr) : 121^149≤x)
  have transfer := (Nat.mul_le_mul_left (121^149) lr).trans (key.trans both)
  have sizeR := (Nat.le_of_mul_le_mul_right (ey ▸ transfer) lx : 121^149≤y)
  obtain ⟨a,b⟩ := value_four od (by omega)
  obtain ⟨c,e⟩ := value_four (od.mul oq) (by omega)
  have mx := congrArg (fun v : ℕ => v%4) ex
  have my := congrArg (fun v : ℕ => v%4) ey
  change x*R d%4=_ at mx
  change y*L d%4=_ at my
  rw [Nat.mul_mod,b,mul_one,Nat.mod_mod,c] at mx
  rw [Nat.mul_mod,a,mul_one,Nat.mod_mod,e] at my
  exact ⟨sizeL,sizeR,mx,my⟩

private theorem one_good_eleven {d q x y : ℕ} (od : Odd d) (res : q%8=3)
    (ex : x*R d=L (d*q)) (ey : y*L d=R (d*q)) : x%11≠10 ∨ y%11≠10 := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have oq := Nat.odd_iff.mpr (by omega : q%2=1)
  obtain ⟨l0,r0,_,_,_,_⟩ := split_forms od
  obtain ⟨l1,r1,_,_,_,_⟩ := split_forms (od.mul oq)
  by_contra! bad
  have negOne (v : ℕ) (h : v%11=10) : (v:ZMod 11)=-1 := by
    have dv : 11∣v+1 := by omega
    have z := (ZMod.natCast_eq_zero_iff (v+1) 11).mpr dv
    push_cast at z; linear_combination z
  have l := congrArg (fun t : ℕ => (t:ZMod 11)) l0
  have r := congrArg (fun t : ℕ => (t:ZMod 11)) r0
  have l' := congrArg (fun t : ℕ => (t:ZMod 11)) l1
  have r' := congrArg (fun t : ℕ => (t:ZMod 11)) r1
  have x' := congrArg (fun t : ℕ => (t:ZMod 11)) ex
  have y' := congrArg (fun t : ℕ => (t:ZMod 11)) ey
  push_cast at l r l' r' x' y'
  rw [negOne x bad.1] at x'
  rw [negOne y bad.2] at y'
  have same : (2:ZMod 11)^((d*q+1)/2)=(2:ZMod 11)^((d+1)/2) := by
    apply mul_left_cancel₀ (by decide : (2:ZMod 11)≠0)
    linear_combination l'+r-l-r'+x'-y'
  have nzero : (2:ZMod 11)^((d+1)/2)≠0 := pow_ne_zero _ (by decide)
  rw [half_transform od res,pow_add] at same
  have unit : (2:ZMod 11)^(d*((q-1)/2))=1 := mul_left_cancel₀ nzero (by simpa using same)
  have eq := congrArg (fun z : ZMod 11 => z^5) unit
  change ((2:ZMod 11)^(d*((q-1)/2)))^5=1^5 at eq
  rw [←pow_mul,Nat.mul_comm,pow_mul,show (2:ZMod 11)^5=-1 by decide +kernel] at eq
  have oddExp := od.mul (Nat.odd_iff.mpr (by omega : (q-1)/2%2=1))
  rw [oddExp.neg_one_pow] at eq
  exact (by decide : (-1:ZMod 11)≠1^5) eq

private theorem rich_binary {q : ℕ} (hq : q.Prime) (big : 523≤q) (res : q%8=3)
    (i : ℕ) (ip : 1 ≤ i) : ∃ x y : ℕ, 121^149≤x ∧ 121^149≤y ∧ x.Coprime y ∧
    x%4=1 ∧ y%4=1 ∧ (x%11≠10 ∨ y%11≠10) ∧ x*y∣4^(q^(i+1))+1 ∧
    ∀ p : ℕ, p.Prime → p∣x*y → orderOf (-4:ZMod p)=q^(i+1) := by
  classical
  let y : ℕ := 4^(q^i)
  have oddQ := hq.odd_of_ne_two (by omega)
  let D := (y^q+1)/(y+1)
  have mul : D*(y+1)=y^q+1 := Nat.div_mul_cancel (by simpa using oddQ.nat_add_dvd_pow_add_pow y 1)
  have link : 4^(q^(i+1))=y^q := by rw [pow_succ,pow_mul]
  have fresh {p : ℕ} (hp : p.Prime) (hd : p∣D) : ¬ p ∣ y+1 := by
    intro old
    have sumEq : (D:ℤ) = ∑ j ∈ range q, (-(y:ℤ))^j := by
      have geom := geom_sum_mul (-(y:ℤ)) q
      rw [oddQ.neg_pow] at geom
      have castMul : (D:ℤ)*((y:ℤ)+1)=(y:ℤ)^q+1 := by exact_mod_cast mul
      apply mul_right_cancel₀ (by positivity : (y:ℤ)+1≠0)
      linear_combination castMul + geom
    have geom := congrArg (fun z : ℤ => (z:ZMod p)) sumEq
    push_cast at geom
    have oldz := (ZMod.natCast_eq_zero_iff (y+1) p).mpr old
    have negy : -(y:ZMod p)=1 := by push_cast at oldz; linear_combination -oldz
    have dz := (ZMod.natCast_eq_zero_iff D p).mpr hd
    rw [geom,negy] at dz
    simp at dz
    have eq := (Nat.prime_dvd_prime_iff_eq hp hq).mp ((ZMod.natCast_eq_zero_iff q p).mp dz)
    subst p
    let _ : Fact q.Prime := ⟨hq⟩
    have bad : (5:ZMod q)=0 := by
      push_cast at oldz
      have yy : (y:ZMod q)=4 := by simp [y,ZMod.pow_card_pow]
      rw [yy] at oldz
      exact_mod_cast oldz
    have dq := (ZMod.natCast_eq_zero_iff 5 q).mp bad
    exact (Nat.not_le_of_gt (by omega : 5<q)) (Nat.le_of_dvd (by decide) dq)

  have powerOrder {p : ℕ} (hseed : p ∣ 4^(q^(i+1))+1) (fr : ¬p∣y+1) :
      orderOf (-4:ZMod p)=q^(i+1) := by
    have test (k : ℕ) : (-4:ZMod p)^(q^k)=1 ↔ p∣4^(q^k)+1 := by
      rw [(show Odd (q^k) from oddQ.pow).neg_pow,←ZMod.natCast_eq_zero_iff]
      push_cast
      constructor <;> intro h <;> linear_combination -h
    exact Nat.eq_prime_pow_of_dvd_least_prime_pow hq
      (fun h => fr ((test i).mp (orderOf_dvd_iff_pow_eq_one.mp h)))
      (orderOf_dvd_iff_pow_eq_one.mpr ((test (i+1)).mpr hseed))

  let d := q^i
  have od : Odd d := oddQ.pow
  have dl : 523≤d := le_trans big (by simpa [d] using Nat.pow_le_pow_right hq.pos ip)
  obtain ⟨lx,ry⟩ := switched od res
  let e := L (d*q)/R d
  let f := R (d*q)/L d
  have ex : e*R d=L (d*q) := Nat.div_mul_cancel ry
  have fy : f*L d=R (d*q) := Nat.div_mul_cancel lx
  have xx : e∣L (d*q) := ⟨R d,ex.symm⟩
  have yy : f∣R (d*q) := ⟨L d,fy.symm⟩
  have old := (split_forms od).2.2.1
  obtain ⟨_,_,new,cop,_,_⟩ := split_forms (od.mul oddQ)
  have size := quotient_size od res dl big ex fy
  have good := one_good_eleven od res ex fy
  have product : e*f*(y+1)=4^(q^(i+1))+1 := calc
    e*f*(y+1)=e*f*(L d*R d) := by rw [old]
    _ = (e*R d)*(f*L d) := by ring
    _ = 4^(q^(i+1))+1 := by rw [ex,fy,new,pow_succ]
  have ed : e*f=D := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos y)
    rw [product,link,mul]
  have divides : e*f∣4^(q^(i+1))+1 := ⟨y+1,product.symm⟩
  refine ⟨e,f,size.1,size.2.1,Nat.Coprime.of_dvd xx yy cop,size.2.2.1,size.2.2.2,good,divides,?_⟩
  intro p pp pd
  exact powerOrder (pd.trans divides) (fresh pp (ed ▸ pd))


private def BinaryWitness (n k p : ℕ) : Prop :=
  p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 1813≤p ∧ p%3=1 ∧
  ((p∣2^padicValNat 2 n+1 ∧ orderOf (-4:ZMod p)=k) ∨
    (¬p∣2^padicValNat 2 n+1 ∧ ∃ w : ℕ, w.Prime ∧ w∣n ∧ 11<w ∧ w∣2^padicValNat 2 n+1 ∧ p∣w+1 ∧ orderOf (-4:ZMod w)=k))

private def Triple (T : ℕ → Prop) : Prop :=
  ∃ p r s : ℕ, p≠r ∧ p≠s ∧ r≠s ∧ T p ∧ T r ∧ T s

private theorem three_deep {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) (ha : padicValNat 2 n%4=2)
    (no13 : ¬13∣n) (qp : q.Prime) (big : 523≤q) (res : q%8=3) (i : ℕ) (ip : 1 ≤ i)
    (dv : q^(i+1)∣padicValNat 2 n/2) : Triple (BinaryWitness n (q^(i+1))) := by
  classical
  obtain ⟨x,y,xl,yl,cop,x4,y4,good,xy,roots⟩ := rich_binary qp big res i ip
  let a := padicValNat 2 n
  have project {p : ℕ} (pp : p.Prime) (pd : p∣x*y) :
      p∣2^a+1 ∧ orderOf (-4:ZMod p)=q^(i+1) ∧ BinaryWitness n (q^(i+1)) p := by
    have ord := roots p pp pd
    obtain ⟨seed,np,sp,cc⟩ := from_order hn hu ha no13 qp (by omega) i dv pp (pd.trans xy) ord
    have hp := pp.two_le
    have lb := Nat.le_of_dvd (by omega : 0<p-1) cc
    have lq : q ≤ q^(i+1) := by simpa using Nat.pow_le_pow_right qp.pos (show 1 ≤ i+1 by omega)
    have d12 : 12∣p-1 := (dvd_mul_right 12 _).trans cc
    exact ⟨seed,ord,pp,np,sp,by omega,by omega,Or.inl ⟨seed,ord⟩⟩
  have lift : 4^(q^(i+1))+1∣2^a+1 := by
    have ne := qp.odd_of_ne_two (by omega)
    obtain ⟨m,hm⟩ := dv
    have mo : Odd m := (Nat.odd_mul.mp (show Odd (q^(i+1)*m) by rw [←hm]; exact Nat.odd_iff.mpr (by omega))).2
    have ax : a=2*(q^(i+1)*m) := by dsimp [a]; omega
    simpa [ax,pow_mul] using mo.nat_add_dvd_pow_add_pow (4^(q^(i+1))) 1
  have large : 1<121^149 := by decide
  have xd := dvd_mul_right x y
  have yd := dvd_mul_left y x
  have comp {u v : ℕ} (ub : 121^149≤u) (vb : 121^149≤v) (up : ¬u.Prime)
      (cp : u.Coprime v) (ud : u∣x*y) (vd : v∣x*y) : Triple (BinaryWitness n (q^(i+1))) := by
    obtain ⟨h11,simples⟩ := simple_of_unique_repeated hn.2.ne' hu
    have m11 := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,h11,hn.2.ne'⟩
    obtain ⟨hP,E⟩ := kernel_balance_one hn m11 (by decide) simples
    rw [Nat.factorization_def n Nat.prime_two] at E
    have r11 := prime_dvd_prime_pow (z:=11) (e:=n.factorization 11) (by decide)
    let p := u.minFac
    have pp : p.Prime := Nat.minFac_prime (by omega)
    have pd : p∣u := Nat.minFac_dvd u
    have pl : p<u := (Nat.not_prime_iff_minFac_lt (by omega)).mp up
    obtain ⟨k,hk⟩ := pd
    have kl : 1<k := by by_contra! bad; interval_cases k <;> simp_all
    obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd (show k≠1 by omega)
    obtain ⟨s,sp,sd⟩ := Nat.exists_prime_and_dvd (show v≠1 by omega)
    have pu : p∣u := Nat.minFac_dvd u
    have ru : r∣u := hk ▸ rd.mul_left p
    have pW := (project pp (pu.trans ud)).2.2
    have rW := (project rp (ru.trans ud)).2.2
    have sW := (project sp (sd.trans vd)).2.2
    have diff : p≠r := by
      rintro rfl
      have sq : p*p∣u := hk ▸ mul_dvd_mul_left p rd
      have size := pW.2.2.2.1
      exact S_sq hP r11 E pp (by omega) (fun h => by have := mem_singleton.mp h; omega)
        (((sq.trans (ud.trans (xy.trans lift))).mul_right _).mul_right _)
    have other {w : ℕ} (wp : w.Prime) (wu : w∣u) : w≠s := by
      rintro rfl
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨w,wp,wu,sd⟩) cp
    exact ⟨p,r,s,diff,other pp pu,other rp ru,pW,rW,sW⟩
  by_cases xp : x.Prime
  · by_cases yp : y.Prime
    · have both {u v : ℕ} (uP : u.Prime) (vP : v.Prime) (ud : u∣x*y) (vd : v∣x*y)
          (cp : u.Coprime v) (ul : 121^149≤u) (um : u%4=1) (ug : u%11≠10) : Triple (BinaryWitness n (q^(i+1))) := by
        obtain ⟨us,uo,uw⟩ := project uP ud
        obtain ⟨vs,_,vw⟩ := project vP vd
        have wn := uw.2.1
        obtain ⟨s,sp,sn,simple,lb,rm,sa,_,sd⟩ := capacity hn hu ha uP wn ul um ug
        have diff : u≠v := by
          rintro rfl
          exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨u,uP,dvd_refl _,dvd_refl _⟩) cp
        have uwb := uw.2.2.2.1
        exact ⟨u,v,s,diff,fun h => sa (h ▸ us),fun h => sa (h ▸ vs),uw,vw,
          sp,sn,simple,lb,rm,Or.inr ⟨sa,u,uP,wn,by omega,us,sd,uo⟩⟩
      rcases good with g|g
      · exact both xp yp xd yd cop xl x4 g
      · exact both yp xp yd xd cop.symm yl y4 g
    · exact comp yl xl yp cop.symm yd xd
  · exact comp xl yl xp cop xd yd

private theorem three_shallow {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) (ha : padicValNat 2 n%4=2)
    (he : n.factorization 11%4=2) (no13 : ¬13∣n) (d223 : 223∣n)
    (qp : q.Prime) (big : 523≤q) (res : q%8=3) (d : q∣padicValNat 2 n/2)
    (twins : ∀ q : ℕ, q.Prime → 5<q → ∀ i : ℕ, ∃ p r : ℕ,
      p≠r ∧ p.Prime ∧ r.Prime ∧ p∣4^(q^(i+1))+1 ∧ r∣4^(q^(i+1))+1 ∧
        orderOf (-4:ZMod p)=q^(i+1) ∧ orderOf (-4:ZMod r)=q^(i+1)) : Triple (BinaryWitness n q) := by
  have twice : padicValNat 2 n=(padicValNat 2 n/2)*2 := by omega
  have full := d.trans (show padicValNat 2 n/2∣padicValNat 2 n from ⟨2,twice⟩)
  have project {p : ℕ} (pp : p.Prime) (sd : p∣4^q+1) (ord : orderOf (-4:ZMod p)=q) :
      BinaryWitness n q p ∧ p∣2^padicValNat 2 n+1 := by
    obtain ⟨ba,np,sp,cc⟩ := from_order hn hu ha no13 qp (by omega) 0 (by simpa using d) pp (by simpa using sd) (by simpa using ord)
    have hp := pp.two_le
    have lb := Nat.le_of_dvd (by omega : 0<p-1) cc
    have d12 : 12∣p-1 := (dvd_mul_right 12 _).trans cc
    simp only [zero_add,pow_one] at lb
    exact ⟨⟨pp,np,sp,by omega,by omega,Or.inl ⟨ba,ord⟩⟩,ba⟩
  by_cases px : (upper q).Prime
  · obtain ⟨p,r,pr,pp,rp,pd,rd,po,ro⟩ := twins q qp (by omega) 0
    simp only [zero_add,pow_one] at pd rd po ro
    obtain ⟨s,sp,sn,simple,sl,sm,sa,_,su,un⟩ := internal hn hu ha he d223 (by omega) res full px
    have ul : 11<upper q := by
      have a2 : 2^4≤2^q := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
      exact lt_of_lt_of_le (lt_of_lt_of_le (by decide : 11<2^4) a2) ((Nat.le_add_right _ _).trans (Nat.le_succ _))
    have od := qp.odd_of_ne_two (by omega)
    obtain ⟨_,eq,prod,_,_,_⟩ := split_forms od
    have ur : upper q=R q := by rw [eq]; dsimp [upper]; omega
    have small : upper q∣4^q+1 := by rw [ur,←prod]; exact dvd_mul_left _ _
    have test (k : ℕ) (o : Odd k) : (-4:ZMod (upper q))^k=1 ↔ upper q∣4^k+1 := by
      rw [o.neg_pow,←ZMod.natCast_eq_zero_iff]; push_cast
      constructor <;> intro h <;> linear_combination -h
    have one : orderOf (-4:ZMod (upper q))≠1 := by
      intro one
      have pr : (-4:ZMod (upper q))^1=1 := by rw [←one]; exact pow_orderOf_eq_one _
      have dv := (test 1 (by decide)).mp pr
      have key := Nat.le_of_dvd (by decide : 0<4^1+1) dv
      omega
    have ord := ((Nat.dvd_prime qp).mp (orderOf_dvd_iff_pow_eq_one.mpr ((test q od).2 small))).resolve_left one
    have pw := project pp pd po
    have rwit := project rp rd ro
    exact ⟨p,r,s,pr,(fun h => sa (h ▸ pw.2)),(fun h => sa (h ▸ rwit.2)),pw.1,rwit.1,
      sp,sn,simple,sl,sm,Or.inr ⟨sa,upper q,px,un,ul,(project px small ord).2,su,ord⟩⟩
  · obtain ⟨p,r,s,pp,rp,sp,pr,ps,rs,pd,rd,sd,po,ro,so⟩ := three_if_composite hn hu ha qp (by omega) res full px
    exact ⟨p,r,s,pr,ps,rs,(project pp pd po).1,(project rp rd ro).1,(project sp sd so).1⟩



section CyclotomicPrimitive
open Polynomial
private theorem factor_at {M m d : ℕ} (hd : d∣m) (lt : d < m) :
    ((M:ℤ)^d-1)*((cyclotomic m ℤ).eval (M:ℤ)) ∣ (M:ℤ)^m-1 := by
  have h := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ (Nat.mem_properDivisors.mpr ⟨hd,lt⟩)
  simpa using map_dvd (evalRingHom (M:ℤ)) h

private theorem primitive_squarefree {M m : ℕ} (big : 4≤M) (odd : Odd m) (mm : 1 < m)
    (sf : Squarefree (M^m+1)) : ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣M^m+1 ∧ orderOf (-(M:ZMod p))=m := by
  classical
  let C := (cyclotomic (2*m) ℤ).eval (M:ℤ)
  let B := M^m
  have bg : 1 < B := Nat.one_lt_pow (by omega) (by omega)
  have cg := sub_one_lt_natAbs_cyclotomic_eval (q:=M) (n:=2*m) (by omega) (by omega)
  have cl : 2 < C.natAbs := by dsimp [C]; omega
  have natB : (B:ℤ)=(M:ℤ)^m := by simp [B]
  have fac := factor_at (M:=M) (m:=2*m) (d:=m) (dvd_mul_left m 2) (by omega)
  have facEq : (M:ℤ)^(2*m)-1=((B:ℤ)-1)*((B:ℤ)+1) := by rw [natB,Nat.mul_comm 2 m,pow_mul]; ring
  have old : ((B:ℤ)-1)≠0 := by omega
  change ((M:ℤ)^m-1)*C ∣ (M:ℤ)^(2*m)-1 at fac
  rw [←natB,facEq] at fac
  obtain ⟨w,hw⟩ := fac
  have cdz : C∣(B:ℤ)+1 := ⟨w,mul_left_cancel₀ old (by simpa [mul_assoc] using hw)⟩
  have cd : C.natAbs∣B+1 := by
    have z : C∣((B+1:ℕ):ℤ) := by exact_mod_cast cdz
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr z
  have oddprime : ∃ p∈C.natAbs.primeFactors, p≠2 := by
    by_contra! fail
    have sub : C.natAbs.primeFactors⊆{2} := by intro p hp; exact mem_singleton.mpr (fail p hp)
    have dv := Finset.prod_dvd_prod_of_subset C.natAbs.primeFactors {2} (fun x => x) sub
    rw [Nat.prod_primeFactors_of_squarefree (sf.squarefree_of_dvd cd)] at dv
    have lim := Nat.le_of_dvd (by decide : 0<2) (by simpa using dv : C.natAbs∣2)
    omega
  obtain ⟨p,pm,ne⟩ := oddprime
  have pp := Nat.prime_of_mem_primeFactors pm
  have pc := Nat.dvd_of_mem_primeFactors pm
  have pd := pc.trans cd
  have test (j : ℕ) (od : Odd j) : (-(M:ZMod p))^j=1 ↔ p∣M^j+1 := by
    rw [od.neg_pow,←ZMod.natCast_eq_zero_iff]; push_cast
    constructor <;> intro h <;> linear_combination -h
  let k := orderOf (-(M:ZMod p))
  have km : k∣m := orderOf_dvd_iff_pow_eq_one.mpr ((test m odd).mpr pd)
  refine ⟨p,pp,ne,pd,?_⟩
  change k=m
  by_contra unequal
  have lt : k < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) km) unequal
  have small := (test k (odd.of_dvd_nat km)).mp (pow_orderOf_eq_one _)
  have smallz : (p:ℤ)∣(M:ℤ)^k+1 := by exact_mod_cast small
  have fact2 := factor_at (M:=M) (mul_dvd_mul_left 2 km) (by omega : 2*k < 2*m)
  have lp : (p:ℤ)∣(M:ℤ)^(2*k)-1 := by
    have eq : (M:ℤ)^(2*k)-1=((M:ℤ)^k-1)*((M:ℤ)^k+1) := by rw [Nat.mul_comm 2 k,pow_mul]; ring
    rw [eq]; exact smallz.mul_left _
  have pcz : (p:ℤ)∣C := Int.natAbs_dvd_natAbs.mp (by simpa using pc)
  have two := (mul_dvd_mul lp pcz).trans fact2
  rw [facEq] at two
  have nb : ((B-1:ℕ):ℤ)=(B:ℤ)-1 := by rw [Nat.cast_sub (by omega : 1≤B)]; norm_num
  rw [←nb] at two
  have powdiv : p^2∣(B-1)*(B+1) := by simpa [pow_two] using (show p*p∣(B-1)*(B+1) by exact_mod_cast two)
  have no : ¬p∣B-1 := by
    intro h
    have div := Nat.dvd_sub pd h
    have p2 : p∣2 := by simpa [show B+1-(B-1)=2 by omega] using div
    exact ne ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp p2)
  have cop := (pp.coprime_iff_not_dvd.mpr no).pow_left 2
  exact (Nat.squarefree_iff_prime_squarefree.mp sf) p pp (by simpa [pow_two] using cop.dvd_of_dvd_mul_left powdiv)


end CyclotomicPrimitive
private theorem seeds_sf {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) (ha : padicValNat 2 n%4=2)
    (he : n.factorization 11%4=2) : Squarefree (2^padicValNat 2 n+1) ∧ Squarefree (11^(n.factorization 11)+1) := by
  let a := padicValNat 2 n
  let b := n.factorization 11
  obtain ⟨h11,simples⟩ := simple_of_unique_repeated hn.2.ne' hu
  have mem11 := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,h11,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn mem11 (by decide) simples
  rw [Nat.factorization_def n Nat.prime_two] at E
  have roots := prime_dvd_prime_pow (z:=11) (e:=n.factorization 11) (by decide)
  have ae : a=(a/2)*2 := by dsimp [a]; omega
  have be : b=(b/2)*2 := by dsimp [b]; omega
  have bp : 0<b := by dsimp [b]; omega
  have ap : 0<a := by dsimp [a]; omega
  have nod (c : ℕ) : ¬11∣c^2+1 := by
    intro h
    have z := (ZMod.natCast_eq_zero_iff (c^2+1) 11).mpr h
    push_cast at z
    have S : (c:ZMod 11)^2=-1 := by linear_combination z
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact (ZMod.mod_four_ne_three_of_sq_eq_neg_one S) (by decide)
  have noB : ¬11∣2^a+1 := by rw [ae,pow_mul]; apply nod
  have noE : ¬11∣11^b+1 := by rw [be,pow_mul]; apply nod
  constructor
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pp sq
    change p*p∣2^a+1 at sq
    have pr := (dvd_mul_right p p).trans sq
    have two : p≠2 := by
      rintro rfl
      have e : 2∣2^a := dvd_pow_self 2 ap.ne'
      omega
    have ne11 : p∉({11}:Finset ℕ) := fun h => noB (mem_singleton.mp h ▸ pr)
    exact S_sq hP roots E pp two ne11 ((sq.mul_right _).mul_right _)
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pp sq
    change p*p∣11^b+1 at sq
    have pr := (dvd_mul_right p p).trans sq
    have two : p≠2 := by
      rintro rfl
      have mod4 : (11^b)%4=1 := by rw [be,Nat.mul_comm,pow_mul,Nat.pow_mod]; norm_num
      omega
    have ne11 : p∉({11}:Finset ℕ) := fun h => noE (mem_singleton.mp h ▸ pr)
    have sq' : p*p∣1+11^n.factorization 11 := by simpa [add_comm,b] using sq
    exact S_sq hP roots E pp two ne11 ((sq'.mul_left _).mul_right _)

private theorem lift_square_seed {M a k : ℕ} (ha : a%4=2) (kd : k∣a/2) :
    (M^2)^k+1∣M^a+1 := by
  obtain ⟨w,hw⟩ := kd
  have ow := (Nat.odd_mul.mp (show Odd (k*w) by rw [←hw]; exact Nat.odd_iff.mpr (by omega))).2
  have ae : a=2*(k*w) := by omega
  simpa [ae,pow_mul] using ow.nat_add_dvd_pow_add_pow ((M^2)^k) 1

private theorem large_root {n m p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ u : ℕ, u.Prime ∧ u≠2 ∧ u^2∣n ↔ u=11) (ha : padicValNat 2 n%4=2)
    (ml : 151 ≤ m) (pp : p.Prime) (ord : m∣p-1)
    (src : p∣2^padicValNat 2 n+1 ∨ p∣11^n.factorization 11+1) :
    p∣n ∧ n.factorization p=1 ∧ m≤p ∧ p%3=1 ∧ (p∣11^n.factorization 11+1 → ¬p∣2^padicValNat 2 n+1) := by
  let P := (n.primeFactors.erase 2).filter (fun u => u∉({11}:Finset ℕ))
  obtain ⟨h11,simples⟩ := simple_of_unique_repeated hn.2.ne' hu
  have mem11 := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,h11,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn mem11 (by decide) simples
  rw [Nat.factorization_def n Nat.prime_two] at E
  have roots := prime_dvd_prime_pow (z:=11) (e:=n.factorization 11) (by decide)
  obtain ⟨_,binary,unique,_,_,_,repeated,_⟩ := facts hP roots E
  have pl := pp.two_le
  have bound := Nat.le_of_dvd (by omega : 0<p-1) ord
  have no11 : p∉({11}:Finset ℕ) := fun h => by have := mem_singleton.mp h; omega
  have pP : p∈P := by
    rcases src with x|x
    · exact binary p pp (by omega) no11 x
    · exact repeated p pp (by omega) no11 (by simpa [add_comm] using x)
  have nm := mem_of_mem_erase (mem_filter.mp pP).1
  have five := binary 5 (by decide) (by decide) (by decide) (five_dvd_two_pow_add_one ha)
  have m3 : p%3≠2 := by
    intro h
    have eq := unique 3 (by decide) (by decide) (by decide) p pP 5 five (by omega) (by decide)
    omega
  have nz : p%3≠0 := by
    intro h
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  refine ⟨Nat.dvd_of_mem_primeFactors nm,simples p nm (by omega) (by omega),by omega,by omega,?_⟩
  intro e a
  have ep : p∣1+11^n.factorization 11 := by simpa [add_comm] using e
  exact S_sq hP roots E pp (by omega) no11 ((mul_dvd_mul a ep).mul_right _)
private theorem label_dvd {p m M : ℕ} (pp : p.Prime) (mm : 0 < m)
    (ord : orderOf (-(M:ZMod p))=m) : m∣p-1 := by
  let _ : Fact p.Prime := ⟨pp⟩
  have nz : -(M:ZMod p)≠0 := by
    intro eq
    have z := pow_orderOf_eq_one (-(M:ZMod p))
    rw [ord,eq,zero_pow mm.ne'] at z
    exact zero_ne_one z
  rw [←ord]; exact ZMod.orderOf_dvd_card_sub_one nz

private theorem mixed_left {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ u : ℕ, u.Prime ∧ u≠2 ∧ u^2∣n ↔ u=11) (ha : padicValNat 2 n%4=2)
    (he : n.factorization 11%4=2) (ml : 1813 ≤ m) (md : m∣padicValNat 2 n/2) : ∃ p, BinaryWitness n m p := by
  have od := Odd.of_dvd_nat (Nat.odd_iff.mpr (by omega : padicValNat 2 n/2%2=1)) md
  have lift : 4^m+1∣2^padicValNat 2 n+1 := lift_square_seed (M:=2) ha md
  obtain ⟨p,pp,_,diff,ord⟩ := primitive_squarefree (M:=4) (by decide) od (by omega) ((seeds_sf hn hu ha he).1.squarefree_of_dvd lift)
  have base := diff.trans lift
  have dd := label_dvd pp (by omega : 0 < m) ord
  obtain ⟨pd,sp,pl,rm,_⟩ := large_root hn hu ha (le_trans (by decide : 151≤1813) ml) pp dd (Or.inl base)
  exact ⟨p,pp,pd,sp,by omega,rm,Or.inl ⟨base,ord⟩⟩

private theorem mixed_right {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ u : ℕ, u.Prime ∧ u≠2 ∧ u^2∣n ↔ u=11) (ha : padicValNat 2 n%4=2)
    (he : n.factorization 11%4=2) (ml : 1813 ≤ m) (md : m∣n.factorization 11/2) : ∃ p, ElevenWitness n m p := by
  have od := Odd.of_dvd_nat (Nat.odd_iff.mpr (by omega : n.factorization 11/2%2=1)) md
  have lift : 121^m+1∣11^n.factorization 11+1 := lift_square_seed (M:=11) he md
  obtain ⟨p,pp,_,diff,ord⟩ := primitive_squarefree (M:=121) (by decide) od (by omega) ((seeds_sf hn hu ha he).2.squarefree_of_dvd lift)
  have base := diff.trans lift
  have dd := label_dvd pp (by omega : 0 < m) ord
  obtain ⟨pd,sp,pl,rm,exclusive⟩ := large_root hn hu ha (le_trans (by decide : 151≤1813) ml) pp dd (Or.inr base)
  exact ⟨p,pp,pd,sp,by omega,rm,exclusive base,Or.inl ⟨base,ord⟩⟩
private def nontrivialDivisors (s : ℕ) := s.divisors.erase 1

private theorem power_subset_divisors (s : ℕ) : powers s⊆nontrivialDivisors s := by
  intro k h
  obtain ⟨q,qm,h⟩ := mem_biUnion.mp h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  have qp := Nat.prime_of_mem_primeFactors qm
  have ne := Nat.one_lt_pow (Nat.succ_ne_zero i) qp.one_lt
  exact mem_erase.mpr ⟨ne.ne',Nat.mem_divisors.mpr ⟨(pow_dvd_pow q (mem_range.mp hi)).trans (Nat.ordProj_dvd s q),(Nat.mem_primeFactors.mp qm).2.2⟩⟩

private theorem mixed_size {s k : ℕ} (dv : k∈nontrivialDivisors s) (other : k∉powers s)
    (rule : ∀ q : ℕ, q.Prime → q∣s → 151≤q) : 1813≤k := by
  obtain ⟨k1,kd⟩ := mem_erase.mp dv
  obtain ⟨ks,s0⟩ := Nat.mem_divisors.mp kd
  have kpos := Nat.pos_of_dvd_of_pos ks (Nat.pos_of_ne_zero s0)
  have notPrime : ¬k.Prime := by
    intro kp
    have km : k∈s.primeFactors := Nat.mem_primeFactors.mpr ⟨kp,ks,s0⟩
    have pos : 0<s.factorization k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa using km))
    exact other (mem_biUnion.mpr ⟨k,km,mem_image.mpr ⟨0,mem_range.mpr pos,by simp⟩⟩)
  have lb := rule k.minFac (Nat.minFac_prime k1) ((Nat.minFac_dvd k).trans ks)
  have s1 := Nat.minFac_sq_le_self (by omega) notPrime
  have twice := Nat.pow_le_pow_left lb 2
  omega

private theorem weigh_fibers (A U T : Finset ℕ) (w : ℕ) (sub : U⊆A)
    (color : ℕ → Prop) [DecidablePred color] (f : ℕ → ℕ)
    (size : ∀ k∈A,1+w*(if k∈U then 1 else 0) ≤ (T.filter fun p => color p ∧ f p=k).card) :
    A.card+w*U.card ≤ (A.biUnion fun k => T.filter fun p => color p ∧ f p=k).card := by
  classical
  let X := fun k => T.filter fun p => color p ∧ f p=k
  have dx : (A:Set ℕ).PairwiseDisjoint X := by
    intro k _ j _ ne
    exact disjoint_left.mpr fun {_} h h' => ne ((mem_filter.mp h).2.2.symm.trans (mem_filter.mp h').2.2)
  have h := sum_le_sum size
  rw [sum_add_distrib,←mul_sum,sum_boole,filter_mem_eq_of_subset sub] at h
  change _≤(A.biUnion X).card
  rw [card_biUnion dx]
  simpa [X] using h

private theorem mixedFamilies {s t : ℕ} (T : Finset ℕ) (color : ℕ → Prop) (f g : ℕ → ℕ)
    (asize : ∀ q : ℕ, q.Prime → q∣s → 151≤q) (bsize : ∀ q : ℕ, q.Prime → q∣t → 151≤q)
    (left : ∀ q i : ℕ, q.Prime → q^(i+1)∣s → Triple fun p => p∈T ∧ color p ∧ f p=q^(i+1))
    (right : ∀ q i : ℕ, q.Prime → q^(i+1)∣t →
      ∃ p r, p≠r ∧ (p∈T ∧ ¬color p ∧ g p=q^(i+1)) ∧ r∈T ∧ ¬color r ∧ g r=q^(i+1))
    (restA : ∀ k, 1813≤k → k∣s → ∃ p, p∈T ∧ color p ∧ f p=k)
    (restB : ∀ k, 1813≤k → k∣t → ∃ p, p∈T ∧ ¬color p ∧ g p=k) :
    ((nontrivialDivisors s).card+2*(∑ q ∈ s.primeFactors,s.factorization q))+
      ((nontrivialDivisors t).card+(∑ q ∈ t.primeFactors,t.factorization q)) ≤ T.card := by
  classical
  rw [←power_card,←power_card]
  let X := fun k => T.filter fun p => color p ∧ f p=k
  let Y := fun k => T.filter fun p => ¬color p ∧ g p=k
  have aweight : (nontrivialDivisors s).card+2*(powers s).card ≤ ((nontrivialDivisors s).biUnion X).card := by
    apply weigh_fibers _ _ T 2 (power_subset_divisors s) color f
    intro k hk
    by_cases pow : k∈powers s
    · rw [if_pos pow]
      obtain ⟨q,hq,h⟩ := mem_biUnion.mp pow
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have d := (pow_dvd_pow q (mem_range.mp hi)).trans (Nat.ordProj_dvd s q)
      obtain ⟨p,r,u,pr,pu,ru,pp,rr,uu⟩ := left q i (Nat.prime_of_mem_primeFactors hq) d
      exact two_lt_card_iff.mpr ⟨p,r,u,mem_filter.mpr pp,mem_filter.mpr rr,mem_filter.mpr uu,pr,pu,ru⟩
    · rw [if_neg pow]
      obtain ⟨p,hp⟩ := restA k (mixed_size hk pow asize) (Nat.mem_divisors.mp (mem_erase.mp hk).2).1
      exact card_pos.mpr ⟨p,mem_filter.mpr hp⟩
  have bweight : (nontrivialDivisors t).card+1*(powers t).card ≤ ((nontrivialDivisors t).biUnion Y).card := by
    apply weigh_fibers _ _ T 1 (power_subset_divisors t) (fun p => ¬color p) g
    intro k hk
    by_cases pow : k∈powers t
    · rw [if_pos pow]
      obtain ⟨q,hq,h⟩ := mem_biUnion.mp pow
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have d := (pow_dvd_pow q (mem_range.mp hi)).trans (Nat.ordProj_dvd t q)
      obtain ⟨p,r,pr,pp,rr⟩ := right q i (Nat.prime_of_mem_primeFactors hq) d
      exact one_lt_card_iff.mpr ⟨p,r,mem_filter.mpr pp,mem_filter.mpr rr,pr⟩
    · rw [if_neg pow]
      obtain ⟨p,hp⟩ := restB k (mixed_size hk pow bsize) (Nat.mem_divisors.mp (mem_erase.mp hk).2).1
      exact card_pos.mpr ⟨p,mem_filter.mpr hp⟩
  have both : Disjoint ((nontrivialDivisors s).biUnion X) ((nontrivialDivisors t).biUnion Y) := by
    apply disjoint_left.mpr
    intro p a b
    obtain ⟨k,_,kX⟩ := mem_biUnion.mp a
    obtain ⟨j,_,jY⟩ := mem_biUnion.mp b
    exact (mem_filter.mp jY).2.1 (mem_filter.mp kX).2.1
  have sub : (nontrivialDivisors s).biUnion X ∪ (nontrivialDivisors t).biUnion Y ⊆ T := by
    intro p h
    rcases mem_union.mp h with a|b
    · obtain ⟨k,_,kp⟩ := mem_biUnion.mp a; exact (mem_filter.mp kp).1
    · obtain ⟨k,_,kp⟩ := mem_biUnion.mp b; exact (mem_filter.mp kp).1
  have total := card_le_card sub
  rw [card_union_of_disjoint both] at total
  simpa only [one_mul] using (Nat.add_le_add aweight bweight).trans total

private theorem mixed_universal {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (he : n.factorization 11%4=2) (ha : padicValNat 2 n%4=2) (no13 : ¬13∣n) (d223 : 223∣n)
    (aRule : ∀ q : ℕ, q.Prime → q∣padicValNat 2 n/2 → 523≤q ∧ q%8=3)
    (bRule : ∀ q : ℕ, q.Prime → q∣n.factorization 11/2 → 151≤q)
    (twins : ∀ q : ℕ, q.Prime → 5<q → ∀ i : ℕ, ∃ p r : ℕ,
      p≠r ∧ p.Prime ∧ r.Prime ∧ p∣4^(q^(i+1))+1 ∧ r∣4^(q^(i+1))+1 ∧
        orderOf (-4:ZMod p)=q^(i+1) ∧ orderOf (-4:ZMod r)=q^(i+1)) :
    ((nontrivialDivisors (padicValNat 2 n/2)).card+2*(∑ q ∈ (padicValNat 2 n/2).primeFactors,(padicValNat 2 n/2).factorization q))+
      ((nontrivialDivisors (n.factorization 11/2)).card+(∑ q ∈ (n.factorization 11/2).primeFactors,(n.factorization 11/2).factorization q)) ≤ (allLarge n).card := by
  classical
  let a := padicValNat 2 n
  let b := n.factorization 11
  let P := (n.primeFactors.erase 2).filter (fun p => p∉({11}:Finset ℕ))
  obtain ⟨h11,simples⟩ := simple_of_unique_repeated hn.2.ne' hu
  have mem11 := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,h11,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn mem11 (by decide) simples
  rw [Nat.factorization_def n Nat.prime_two] at E
  have roots := prime_dvd_prime_pow (z:=11) (e:=n.factorization 11) (by decide)
  obtain ⟨_,_,unique,_,_,_,_,spentB⟩ := facts hP roots E
  let bparents := fun p => n.primeFactors.filter fun w => w∣2^a+1 ∧ 11<w ∧ p∣w+1
  let eparents := fun p => n.primeFactors.filter fun w => w∣11^b+1 ∧ 11<w ∧ p∣w+1
  let f := fun p => if p∣2^a+1 then orderOf (-4:ZMod p) else orderOf (-4:ZMod ((bparents p).sup id))
  let g := fun p => if p∣11^b+1 then orderOf (-121:ZMod p) else orderOf (-121:ZMod ((eparents p).sup id))
  let color := fun p : ℕ => p∣2^a+1 ∨ (bparents p).Nonempty
  have member {w : ℕ} (wp : w.Prime) (dw : w∣n) (wlarge : 11<w) : w∈P :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨by omega,Nat.mem_primeFactors.mpr ⟨wp,dw,hn.2.ne'⟩⟩,
      fun h => by have := mem_singleton.mp h; omega⟩
  have large {p : ℕ} (pp : p.Prime) (pd : p∣n) (simple : n.factorization p=1)
      (lb : 1813≤p) (mod3 : p%3=1) : p∈allLarge n :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,pd,hn.2.ne'⟩,simple,lb,mod3⟩
  have singleton {v w : ℕ} (supply : ℕ → Prop) [DecidablePred supply] (vp : v.Prime) (vl : 1813≤v)
      (wp : w.Prime) (wn : w∣n) (wl : 11<w) (supw : supply w) (rd : v∣w+1) :
      (n.primeFactors.filter fun u => supply u ∧ 11<u ∧ v∣u+1)={w} := by
    have no11 : v∉({11}:Finset ℕ) := fun h => by have := mem_singleton.mp h; omega
    ext u
    constructor
    · intro hit
      obtain ⟨um,_,ul,ud⟩ := mem_filter.mp hit
      exact mem_singleton.mpr (unique v vp (by omega) no11 u (member (Nat.prime_of_mem_primeFactors um) (Nat.dvd_of_mem_primeFactors um) ul) w (member wp wn wl) ud rd)
    · intro hit
      rw [mem_singleton.mp hit]
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨wp,wn,hn.2.ne'⟩,supw,wl,rd⟩
  have left {v k : ℕ} (h : BinaryWitness n k v) : v∈allLarge n ∧ color v ∧ f v=k := by
    obtain ⟨vp,vn,sv,vl,vm,tag⟩ := h
    refine ⟨large vp vn sv vl vm,?_⟩
    rcases tag with ⟨seed,ord⟩|⟨ex,w,wp,wn,wl,seed,rd,ord⟩
    · have ba : v∣2^a+1 := seed
      exact ⟨Or.inl ba,by simpa only [f,if_pos ba] using ord⟩
    · have ba : ¬v∣2^a+1 := ex
      have eq : bparents v={w} := singleton (fun u => u∣2^a+1) vp vl wp wn wl seed rd
      refine ⟨Or.inr (by rw [eq]; exact singleton_nonempty _),?_⟩
      have ws : (bparents v).sup id=w := by rw [eq]; simp
      have key := congrArg (fun u : ℕ => orderOf (-4:ZMod u)) ws
      exact (by simpa only [f,if_neg ba] using key.trans ord)
  have right {v k : ℕ} (h : ElevenWitness n (k) v) :
      v∈allLarge n ∧ ¬color v ∧ g v=k := by
    obtain ⟨vp,vn,sv,vl,vm,va,tag⟩ := h
    have v11 : v∉({11}:Finset ℕ) := fun s => by have := mem_singleton.mp s; omega
    refine ⟨large vp vn sv vl vm,?_⟩
    rcases tag with ⟨seed,ord⟩ | ⟨ex,w,wp,wn,wl,wseed,rd,wo⟩
    · have bb : v∣11^b+1 := seed
      have bb' : v∣1+11^n.factorization 11 := by simpa [add_comm] using seed
      constructor
      · intro hit
        rcases hit with aseed|⟨u,hu⟩
        · exact va aseed
        · obtain ⟨um,_,ul,ud⟩ := mem_filter.mp hu
          exact spentB v vp (by omega) v11 bb' _ (member (Nat.prime_of_mem_primeFactors um) (Nat.dvd_of_mem_primeFactors um) ul) ud
      · simpa only [g,if_pos bb] using ord
    · have noB : ¬v∣11^b+1 := ex
      have eq : eparents v={w} := singleton (fun u => u∣11^b+1) vp vl wp wn wl wseed rd
      constructor
      · intro hit
        rcases hit with aseed|⟨u,uh⟩
        · exact va aseed
        · obtain ⟨um,ub,ul,ud⟩ := mem_filter.mp uh
          have same := unique v vp (by omega) v11 u (member (Nat.prime_of_mem_primeFactors um) (Nat.dvd_of_mem_primeFactors um) ul) w (member wp wn wl) ud rd
          have bw : w∣2^a+1 := same ▸ ub
          have bb' : w∣1+11^n.factorization 11 := by simpa [add_comm] using wseed
          have w11 : w∉({11}:Finset ℕ) := fun s => by have := mem_singleton.mp s; omega
          exact S_sq hP roots E wp (by omega) w11 ((mul_dvd_mul bw bb').mul_right _)
      · have ws : (eparents v).sup id=w := by rw [eq]; simp
        have key := congrArg (fun u : ℕ => orderOf (-121:ZMod u)) ws
        exact (by simpa only [g,if_neg noB] using key.trans wo)
  apply mixedFamilies (allLarge n) color f g (fun q p d => le_trans (by decide : 151≤523) (aRule q p d).1) bRule
  · intro q i qp dv
    have base := (dvd_pow_self q (Nat.succ_ne_zero i)).trans dv
    obtain ⟨big,res⟩ := aRule q qp base
    have H : Triple (BinaryWitness n (q^(i+1))) := by
      cases i with
      | zero => simpa using three_shallow hn hu ha he no13 d223 qp big res base twins
      | succ i => exact three_deep hn hu ha no13 qp big res (i+1) (by omega) dv
    obtain ⟨p,r,s,pr,ps,rs,pw,rw,sw⟩ := H
    exact ⟨p,r,s,pr,ps,rs,left pw,left rw,left sw⟩
  · intro q i qp dv
    have dh := (dvd_pow_self q (Nat.succ_ne_zero i)).trans dv
    obtain ⟨p,r,diff,pData,rData⟩ := two_eleven hn hu he ha qp (bRule q qp dh) i dv
    exact ⟨p,r,diff,right pData,right rData⟩

  · intro k big d
    obtain ⟨p,pw⟩ := mixed_left hn hu ha he big d
    exact ⟨p,left pw⟩
  · intro k big d
    obtain ⟨p,pw⟩ := mixed_right hn hu ha he big d
    exact ⟨p,right pw⟩

set_option maxRecDepth 20000 in
private theorem ep6547 : Nat.Prime 6547 := by
  apply prime_of_cert 6547 2 [2,3,1091] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem ep7573 : Nat.Prime 7573 := by
  apply prime_of_cert 7573 2 [2,2,3,631] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem ep13093 : Nat.Prime 13093 := by
  apply prime_of_cert 13093 6 [2,2,3,1091] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem ep13907 : Nat.Prime 13907 := by
  apply prime_of_cert 13907 2 [2,17,409] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem ep15619 : Nat.Prime 15619 := by
  apply prime_of_cert 15619 7 [2,3,19,137] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem ep25367 : Nat.Prime 25367 := by
  apply prime_of_cert 25367 5 [2,11,1153] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem ep35221 : Nat.Prime 35221 := by
  apply prime_of_cert 35221 6 [2,2,3,5,587] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem ep41233 : Nat.Prime 41233 := by
  apply prime_of_cert 41233 5 [2,2,2,2,3,859] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem ep61141 : Nat.Prime 61141 := by
  apply prime_of_cert 61141 6 [2,2,3,5,1019] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem ep406093 : Nat.Prime 406093 := by
  apply prime_of_cert 406093 6 [2,2,3,43,787] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem ep1329529 : Nat.Prime 1329529 := by
  apply prime_of_cert 1329529 13 [2,2,2,3,31,1787] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem ep2384497 : Nat.Prime 2384497 := by
  apply prime_of_cert 2384497 5 [2,2,2,2,3,3,29,571] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 20000 in
private theorem ep16271191 : Nat.Prime 16271191 := by
  apply prime_of_cert 16271191 3 [2,3,3,5,13,13907] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact ep13907
    | norm_num

set_option maxRecDepth 20000 in
private theorem ep2099331561841897633 : Nat.Prime 2099331561841897633 := by
  apply prime_of_cert 2099331561841897633 5 [2,2,2,2,2,3,103,1723,7573,16271191] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact ep7573
    | exact ep16271191
    | norm_num

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem rough1811 {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2∣n ↔ p=11)
    (ha : padicValNat 2 n % 4=2) (no13 : ¬13∣n)
    (qp : q.Prime) (lb : 523≤q) (res : q%8=3) (dv : q∣padicValNat 2 n) : 1811 ≤ q := by
  classical
  by_contra! below
  have lift := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1.dvd_of_odd_factor ha (by omega : q%2=1) dv
  obtain ⟨P,seed,follow,hThree,noFive,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1.closed_of hn hu ha no13 lift
  have witness (w : ℕ) (wd : w∣2^(2*q)+1) (mod3 : w%3=2) (n2 : ¬2∣w) (n5 : ¬5∣w)
      (n11 : ¬11∣w) : False := by
    obtain ⟨p,pp,pw,res⟩ := exists_prime_mod3 w mod3
    have ne2 : p≠2 := fun eq => n2 (eq ▸ pw)
    have ne5 : p≠5 := fun eq => n5 (eq ▸ pw)
    have ne11 : p≠11 := fun eq => n11 (eq ▸ pw)
    exact ne5 (hThree p (seed p pp ne2 ne11 (pw.trans wd)) res)
  have hq : 8*(q/8)+3=q := by omega
  let wheel : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41]
  have trial : wheel.all (fun p => q%p != 0) = true := by
    apply List.all_eq_true.mpr
    intro p h
    have small := (show ∀ p∈wheel, 1<p ∧ p<523 by decide +kernel) p h
    apply bne_iff_ne.mpr
    intro z
    rcases (Nat.dvd_prime qp).mp (Nat.dvd_of_mod_eq_zero z) with a|b <;> omega
  have group0 : ∀ i : Fin 39, wheel.all (fun p => (8*(i.val+65)+3)%p != 0)=true → 8*(i.val+65)+3 ∈ ([523,547,563,571,587,619,643,659,683,691,739,787,811,827] : List ℕ) := by decide +kernel
  have group1 : ∀ i : Fin 41, wheel.all (fun p => (8*(i.val+104)+3)%p != 0)=true → 8*(i.val+104)+3 ∈ ([859,883,907,947,971,1019,1051,1091,1123] : List ℕ) := by decide +kernel
  have group2 : ∀ i : Fin 39, wheel.all (fun p => (8*(i.val+145)+3)%p != 0)=true → 8*(i.val+145)+3 ∈ ([1163,1171,1187,1259,1283,1291,1307,1427,1451,1459] : List ℕ) := by decide +kernel
  have group3 : ∀ i : Fin 42, wheel.all (fun p => (8*(i.val+184)+3)%p != 0)=true → 8*(i.val+184)+3 ∈ ([1483,1499,1523,1531,1571,1579,1619,1627,1667,1699,1723,1747,1787] : List ℕ) := by decide +kernel
  by_cases bound0 : q/8<104
  · have ix : q/8-65+65=q/8 := by omega
    have id : 8*(q/8-65+65)+3=q := ix ▸ hq
    have selected := group0 ⟨q/8-65,by omega⟩ (id.symm ▸ trial)
    change 8*(q/8-65+65)+3∈_ at selected
    rw [id] at selected
    simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
    rcases selected with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact witness 8369 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    · exact witness 67887077 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    · exact witness 51797 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    · have h0 := seed 2384497 ep2384497 (by decide) (by decide) (by decide +kernel)
      have h1 := follow 25367 ep25367 (by decide) (by decide) _ h0 (by decide)
      exact (show 25367≠5 by decide) (hThree _ h1 (by decide))
    · have h0 := seed 35221 ep35221 (by decide) (by decide) (by decide +kernel)
      have h1 := follow 1601 (by norm_num) (by decide) (by decide) _ h0 (by decide)
      exact (show 1601≠5 by decide) (hThree _ h1 (by decide))
    · exact witness 2477 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    · exact witness 5926025872693688636842717229 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    · exact witness 5273 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    · exact witness 4247404264818657138999305956174050798533446150193040233 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    · exact witness 11057 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    · exact witness 2957 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    · have h0 := seed 406093 ep406093 (by decide) (by decide) (by decide +kernel)
      have h1 := follow 15619 ep15619 (by decide) (by decide) _ h0 (by decide)
      exact noFive _ h1 (by decide)
    · exact witness 5336381 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    · exact witness 36389 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  by_cases bound1 : q/8<145
  · have ix : q/8-104+104=q/8 := by omega
    have id : 8*(q/8-104+104)+3=q := ix ▸ hq
    have selected := group1 ⟨q/8-104,by omega⟩ (id.symm ▸ trial)
    change 8*(q/8-104+104)+3∈_ at selected
    rw [id] at selected
    simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
    rcases selected with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h0 := seed 41233 ep41233 (by decide) (by decide) (by decide +kernel)
      have h1 := follow 389 (by norm_num) (by decide) (by decide) _ h0 (by decide)
      exact noFive _ h1 (by decide)
    · exact witness 3533 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    · exact witness 267301538121080056247956934369 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    · exact witness 189401 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    · exact witness 19421 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    · have h0 := seed 61141 ep61141 (by decide) (by decide) (by decide +kernel)
      have h1 := follow 1609 (by norm_num) (by decide) (by decide) _ h0 (by decide)
      exact noFive _ h1 (by decide)
    · exact witness 92489 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    · have h0 := seed 13093 ep13093 (by decide) (by decide) (by decide +kernel)
      have h1 := follow 6547 ep6547 (by decide) (by decide) _ h0 (by decide)
      have h2 := follow 1637 (by norm_num) (by decide) (by decide) _ h1 (by decide)
      exact (show 1637≠5 by decide) (hThree _ h2 (by decide))
    · exact witness 4493 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  by_cases bound2 : q/8<184
  · have ix : q/8-145+145=q/8 := by omega
    have id : 8*(q/8-145+145)+3=q := ix ▸ hq
    have selected := group2 ⟨q/8-145,by omega⟩ (id.symm ▸ trial)
    change 8*(q/8-145+145)+3∈_ at selected
    rw [id] at selected
    simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
    rcases selected with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact witness 37217 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    · exact witness 2384970647060589977 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    · exact witness 9497 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    · exact witness 28277141 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    · exact witness 790966569629 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    · exact witness 5024694586458429351986046167371826130316951956646312584533 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    · exact witness 684869 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    · exact witness 713501 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    · exact witness 133493 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    · exact witness 30277164043193 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  have ix : q/8-184+184=q/8 := by omega
  have id : 8*(q/8-184+184)+3=q := ix ▸ hq
  have selected := group3 ⟨q/8-184,by omega⟩ (id.symm ▸ trial)
  change 8*(q/8-184+184)+3∈_ at selected
  rw [id] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact witness 88843448429056637 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact witness 36123396542237915182866917 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact witness 108020109149 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact witness 108970457 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact witness 691241 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact witness 6317 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact witness 12953 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact witness 45557 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact witness 38180969 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact witness 67961 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · have h0 := seed 2099331561841897633 ep2099331561841897633 (by decide) (by decide) (by decide +kernel)
    have h1 := follow 17 (by norm_num) (by decide) (by decide) _ h0 (by decide)
    exact (show 17≠5 by decide) (hThree _ h1 (by decide))
  · exact witness 27953 (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · have h0 := seed 1329529 ep1329529 (by decide) (by decide) (by decide +kernel)
    exact noFive _ h0 (by decide)

private theorem binary_alternative1811 {a : ℕ} (lb : 12≤a) (res : a%16=6)
    (rough : ∀ q : ℕ, q.Prime → q∣a/2 → 1811≤q ∧ q%8=3) :
    (∃ q : ℕ, q.Prime ∧ 1811≤q ∧ q%8=3 ∧ a=2*q) ∨ 11879149462≤a := by
  let m := a/2
  have mp : 1 < m := by dsimp [m]; omega
  have mres : m%8=3 := by dsimp [m]; omega
  have twice : a=2*m := by dsimp [m]; omega
  by_cases pm : m.Prime
  · have h := rough m pm (dvd_refl m)
    exact Or.inl ⟨m,pm,h.1,h.2,twice⟩
  right
  let q := m.minFac
  have qp : q.Prime := Nat.minFac_prime (by omega)
  have qd : q∣m := Nat.minFac_dvd m
  obtain ⟨ql,qr⟩ := rough q qp qd
  have small : q < m := (Nat.not_prime_iff_minFac_lt (by omega)).mp pm
  obtain ⟨k,hk⟩ := qd
  have kp : 1 < k := by
    by_contra! bad
    interval_cases k <;> simp_all
  have kd : k∣m := by rw [hk]; exact dvd_mul_left k q
  have comp : ¬k.Prime := by
    intro pk
    have r := (rough k pk kd).2
    rw [hk,Nat.mul_mod,qr,r] at mres
    contradiction
  have pk := Nat.minFac_prime (by omega : k≠1)
  have lower := (rough k.minFac pk ((Nat.minFac_dvd k).trans kd)).1
  have sq := Nat.minFac_sq_le_self (by omega) comp
  have kl : 1811^2≤k := (Nat.pow_le_pow_left lower 2).trans sq
  have bound := Nat.mul_le_mul ql kl
  rw [←hk] at bound
  omega

private theorem congruence_label {n m p c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ u : ℕ, u.Prime ∧ u≠2 ∧ u^2∣n ↔ u=11) (ha : padicValNat 2 n%4=2)
    (ml : 151 ≤ m) (odd : Odd m) (no3 : ¬3∣m) (pp : p.Prime)
    (small : p∣(c^2)^m+1) (ord : orderOf (-((c^2:ℕ):ZMod p))=m)
    (src : p∣2^padicValNat 2 n+1 ∨ p∣11^n.factorization 11+1) :
    p∣n ∧ n.factorization p=1 ∧ 12*m∣p-1 := by
  have dd := label_dvd pp (by omega : 0 < m) ord
  have hp := pp.two_le
  have lb := Nat.le_of_dvd (by omega : 0<p-1) dd
  let _ : Fact p.Prime := ⟨pp⟩
  have z := (ZMod.natCast_eq_zero_iff _ p).mpr small
  push_cast at z
  have sq : ((c:ZMod p)^m)^2=-1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul]; linear_combination z
  have mod4 := ZMod.mod_four_ne_three_of_sq_eq_neg_one sq
  have po := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  obtain ⟨pd,sp,_,rm,_⟩ := large_root hn hu ha ml pp dd src
  have twelve : 12∣p-1 := by omega
  have cop2 := Nat.prime_two.coprime_iff_not_dvd.mpr (by have := Nat.odd_iff.mp odd; omega : ¬2∣m)
  have cop3 := Nat.prime_three.coprime_iff_not_dvd.mpr no3
  have cop : Nat.Coprime 12 m := Nat.coprime_mul_iff_left.mpr ⟨cop2.pow_left 2,cop3⟩
  exact ⟨pd,sp,cop.mul_dvd_of_dvd_of_dvd twelve dd⟩

private theorem full_orders {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ u : ℕ, u.Prime ∧ u≠2 ∧ u^2∣n ↔ u=11) (ha : padicValNat 2 n%4=2)
    (he : n.factorization 11%4=2) (amin : 12≤padicValNat 2 n) (bmin : 6≤n.factorization 11)
    (ar : ∀ q : ℕ, q.Prime → q∣padicValNat 2 n/2 → 1811≤q)
    (br : ∀ q : ℕ, q.Prime → q∣n.factorization 11/2 → 151≤q) :
    ∃ p r : ℕ, p≠r ∧ p.Prime ∧ r.Prime ∧ p∣n ∧ r∣n ∧ n.factorization p=1 ∧ n.factorization r=1 ∧
      p∣2^padicValNat 2 n+1 ∧ r∣11^n.factorization 11+1 ∧
      orderOf (-4:ZMod p)=padicValNat 2 n/2 ∧ orderOf (-121:ZMod r)=n.factorization 11/2 ∧
      6*padicValNat 2 n∣p-1 ∧ 6*n.factorization 11∣r-1 := by
  let s := padicValNat 2 n/2
  let t := n.factorization 11/2
  have so : Odd s := Nat.odd_iff.mpr (by dsimp [s]; omega)
  have to' : Odd t := Nat.odd_iff.mpr (by dsimp [t]; omega)
  have s1 : 1 < s := by dsimp [s]; omega
  have t1 : 1 < t := by dsimp [t]; omega
  have lower {v L : ℕ} (l : 1 < v) (h : ∀ q : ℕ,q.Prime → q∣v → L≤q) : L≤v ∧ (3<L → ¬3∣v) := by
    have lo := h v.minFac (Nat.minFac_prime l.ne') (Nat.minFac_dvd v)
    exact ⟨lo.trans (Nat.minFac_le (by omega)),fun big d => (Nat.not_le_of_gt big) (h 3 Nat.prime_three d)⟩
  obtain ⟨sl,s3⟩ := lower (v:=s) s1 ar
  obtain ⟨tl,t3⟩ := lower (v:=t) t1 br
  have aeq : 12*s=6*padicValNat 2 n := by dsimp [s]; omega
  have beq : 12*t=6*n.factorization 11 := by dsimp [t]; omega
  have la : 4^s+1∣2^padicValNat 2 n+1 := lift_square_seed (M:=2) ha (dvd_refl _)
  have lb : 121^t+1∣11^n.factorization 11+1 := lift_square_seed (M:=11) he (dvd_refl _)
  have sf := seeds_sf hn hu ha he
  obtain ⟨p,pp,_,pd,po⟩ := primitive_squarefree (M:=4) (by decide) so s1 (sf.1.squarefree_of_dvd la)
  obtain ⟨r,rp,_,rd,ro⟩ := primitive_squarefree (M:=121) (by decide) to' t1 (sf.2.squarefree_of_dvd lb)
  have aD := pd.trans la
  have bD := rd.trans lb
  obtain ⟨pn,ps,co⟩ := congruence_label (c:=2) hn hu ha (by omega : 151 ≤ s) so (s3 (by decide)) pp pd po (Or.inl aD)
  obtain ⟨rn,rs,co'⟩ := congruence_label (c:=11) hn hu ha tl to' (t3 (by decide)) rp rd ro (Or.inr bD)
  have dd := label_dvd rp (by omega : 0 < t) ro
  obtain ⟨_,_,_,_,dis⟩ := large_root hn hu ha tl rp dd (Or.inr bD)
  exact ⟨p,r,(fun h => dis bD (h ▸ aD)),pp,rp,pn,rn,ps,rs,aD,bD,po,ro,aeq ▸ co,beq ▸ co'⟩


section LeastPrimeLabel
open Polynomial
private noncomputable def leastBinaryPrime (a : ℕ) : ℕ := ((cyclotomic a ℤ).eval (4:ℤ)).natAbs.minFac

private theorem named_binary {m : ℕ} (odd : Odd m) (mm : 1 < m) (sf : Squarefree (4^m+1)) :
    (leastBinaryPrime (2*m)).Prime ∧ leastBinaryPrime (2*m)∣4^m+1 ∧
    orderOf (-4:ZMod (leastBinaryPrime (2*m)))=m := by
  classical
  let M : ℕ := 4
  have big : 4≤M := by decide
  let C := (cyclotomic (2*m) ℤ).eval (M:ℤ)
  let B := M^m
  have bg : 1 < B := Nat.one_lt_pow (by omega) (by omega)
  have cg := sub_one_lt_natAbs_cyclotomic_eval (q:=M) (n:=2*m) (by omega) (by omega)
  have cl : 2 < C.natAbs := by dsimp [C]; omega
  have natB : (B:ℤ)=(M:ℤ)^m := by simp [B]
  have fac := factor_at (M:=M) (m:=2*m) (d:=m) (dvd_mul_left m 2) (by omega)
  have facEq : (M:ℤ)^(2*m)-1=((B:ℤ)-1)*((B:ℤ)+1) := by rw [natB,Nat.mul_comm 2 m,pow_mul]; ring
  have old : ((B:ℤ)-1)≠0 := by omega
  change ((M:ℤ)^m-1)*C ∣ (M:ℤ)^(2*m)-1 at fac
  rw [←natB,facEq] at fac
  obtain ⟨w,hw⟩ := fac
  have cdz : C∣(B:ℤ)+1 := ⟨w,mul_left_cancel₀ old (by simpa [mul_assoc] using hw)⟩
  have cd : C.natAbs∣B+1 := by
    have z : C∣((B+1:ℕ):ℤ) := by exact_mod_cast cdz
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr z
  let p := C.natAbs.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have pc : p∣C.natAbs := Nat.minFac_dvd _
  have pd := pc.trans cd
  have ne : p≠2 := by
    intro eq
    have even : 2∣4^m := (by decide : 2∣4).trans (dvd_pow_self 4 (by omega))
    have wrong : 2∣4^m+1 := eq ▸ pd
    omega
  have test (j : ℕ) (od : Odd j) : (-(M:ZMod p))^j=1 ↔ p∣M^j+1 := by
    rw [od.neg_pow,←ZMod.natCast_eq_zero_iff]; push_cast
    constructor <;> intro h <;> linear_combination -h
  let k := orderOf (-(M:ZMod p))
  have km : k∣m := orderOf_dvd_iff_pow_eq_one.mpr ((test m odd).mpr pd)
  refine ⟨pp,pd,?_⟩
  change k=m
  by_contra unequal
  have lt : k < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) km) unequal
  have small := (test k (odd.of_dvd_nat km)).mp (pow_orderOf_eq_one _)
  have smallz : (p:ℤ)∣(M:ℤ)^k+1 := by exact_mod_cast small
  have fact2 := factor_at (M:=M) (mul_dvd_mul_left 2 km) (by omega : 2*k < 2*m)
  have lp : (p:ℤ)∣(M:ℤ)^(2*k)-1 := by
    have eq : (M:ℤ)^(2*k)-1=((M:ℤ)^k-1)*((M:ℤ)^k+1) := by rw [Nat.mul_comm 2 k,pow_mul]; ring
    rw [eq]; exact smallz.mul_left _
  have pcz : (p:ℤ)∣C := Int.natAbs_dvd_natAbs.mp (by simpa using pc)
  have two := (mul_dvd_mul lp pcz).trans fact2
  rw [facEq] at two
  have nb : ((B-1:ℕ):ℤ)=(B:ℤ)-1 := by rw [Nat.cast_sub (by omega : 1≤B)]; norm_num
  rw [←nb] at two
  have powdiv : p^2∣(B-1)*(B+1) := by simpa [pow_two] using (show p*p∣(B-1)*(B+1) by exact_mod_cast two)
  have no : ¬p∣B-1 := by
    intro h
    have div := Nat.dvd_sub pd h
    have p2 : p∣2 := by simpa [show B+1-(B-1)=2 by omega] using div
    exact ne ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp p2)
  have cop := (pp.coprime_iff_not_dvd.mpr no).pow_left 2
  exact (Nat.squarefree_iff_prime_squarefree.mp sf) p pp (by simpa [pow_two] using cop.dvd_of_dvd_mul_left powdiv)


end LeastPrimeLabel
private theorem least_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ u : ℕ, u.Prime ∧ u≠2 ∧ u^2∣n ↔ u=11) (ha : padicValNat 2 n%4=2)
    (he : n.factorization 11%4=2) (amin : 12≤padicValNat 2 n)
    (ar : ∀ q : ℕ, q.Prime → q∣padicValNat 2 n/2 → 1811≤q) :
    let a := padicValNat 2 n
    let p := leastBinaryPrime a
    p.Prime ∧ p∣2^a+1 ∧ p∣n ∧ n.factorization p=1 ∧ orderOf (-4:ZMod p)=a/2 ∧
      6*a∣p-1 ∧ 6*a+1≤p ∧ p≤2^a+1 := by
  let a := padicValNat 2 n
  let s := a/2
  let p := leastBinaryPrime a
  have ae : 2*s=a := by dsimp [s,a]; omega
  have od : Odd s := Nat.odd_iff.mpr (by dsimp [s,a]; omega)
  have lb : 1 < s := by dsimp [s,a]; omega
  have smf := Nat.minFac_prime lb.ne'
  have su := (ar s.minFac smf (Nat.minFac_dvd s)).trans (Nat.minFac_le (by omega))
  have no3 : ¬3∣s := fun h => (by decide : ¬1811≤3) (ar 3 Nat.prime_three h)
  have lift : 4^s+1∣2^a+1 := lift_square_seed (M:=2) ha (dvd_refl _)
  obtain ⟨pp,root,ord⟩ := named_binary od lb ((seeds_sf hn hu ha he).1.squarefree_of_dvd lift)
  rw [ae] at pp root ord
  have sd := root.trans lift
  obtain ⟨pn,ps,div⟩ := congruence_label (c:=2) hn hu ha (by omega : 151 ≤ s) od no3 pp root ord (Or.inl sd)
  have dd : 6*a∣p-1 := by change 6*a∣leastBinaryPrime a-1; simpa [show 12*s=6*a by omega] using div
  have primeBound : 2≤p := pp.two_le
  have raw := Nat.le_of_dvd (by omega : 0<p-1) dd
  have point : 6*a+1≤p := by omega
  exact ⟨pp,sd,pn,ps,ord,dd,point,Nat.le_of_dvd (Nat.succ_pos _) sd⟩

namespace Terminal
private theorem small_factor {p q : ℕ} (hp : p.Prime) (p2 : p ≠ 2)
    (hq : q ∈ (p+1).primeFactorsList) : q < p := by
  have qp := Nat.prime_of_mem_primeFactorsList hq
  have qd := Nat.dvd_of_mem_primeFactorsList hq
  have qle := Nat.le_of_dvd (Nat.succ_pos p) qd
  have non : q ≠ p+1 := by
    intro h
    have e := hp.eq_two_or_odd.resolve_left p2
    have := qp.eq_two_or_odd
    have := hp.two_le
    omega
  have qp' : q ≠ p := by
    intro h
    subst q
    have one : p ∣ 1 := by simpa using (Nat.dvd_add_right (dvd_refl p)).mp qd
    exact hp.not_dvd_one one
  omega

private def baseWeight (p : ℕ) : ℕ :=
  if _h : p.Prime ∧ p ≠ 2 ∧ p ≠ 11 then
    ((p+1).primeFactorsList.attach.map (fun q => baseWeight q.val)).prod
  else p
termination_by p
decreasing_by exact small_factor _h.1 _h.2.1 q.property

private def weight (n : ℕ) : ℕ :=
  if n = 0 then 0 else (n.primeFactorsList.map baseWeight).prod

private theorem weight_prime {p : ℕ} (hp : p.Prime) : weight p = baseWeight p := by
  simp [weight,hp.ne_zero,Nat.primeFactorsList_prime hp]

private theorem weight_mul (a b : ℕ) : weight (a*b) = weight a * weight b := by
  rcases eq_or_ne a 0 with rfl|ha
  · simp [weight]
  rcases eq_or_ne b 0 with rfl|hb
  · simp [weight]
  simp only [weight, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
  simpa using ((Nat.perm_primeFactorsList_mul ha hb).map baseWeight).prod_eq

private def ordinaryWeight : ℕ →* ℕ where
  toFun := weight
  map_one' := by simp [weight]
  map_mul' := weight_mul

private theorem ordinary {p : ℕ} (h : p.Prime) (h2 : p≠2) (h11 : p≠11) : ordinaryWeight p = ordinaryWeight (p+1) := by
  change weight p = weight (p+1)
  rw [weight_prime h]
  conv_lhs => rw [baseWeight]
  simp [h,h2,h11,weight]

private theorem weight2 : ordinaryWeight 2 = 2 := by
  change weight 2 = 2
  rw [weight_prime Nat.prime_two]
  conv_lhs => rw [baseWeight]
  simp

private theorem weight11 : ordinaryWeight 11 = 11 := by
  change weight 11 = 11
  rw [weight_prime (by decide)]
  conv_lhs => rw [baseWeight]
  simp

private theorem list_bound {l : List ℕ} (good : ∀ q∈l, q≤baseWeight q) :
    l.prod ≤ (l.map baseWeight).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    exact Nat.mul_le_mul (good a (by simp)) (ih (fun q hq => good q (by simp [hq])))

private theorem core_bound (p : ℕ) : p ≤ baseWeight p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h : p.Prime ∧ p ≠ 2 ∧ p ≠ 11
    · have hb := list_bound (l:=(p+1).primeFactorsList) (fun q hq => ih q (small_factor h.1 h.2.1 hq))
      rw [Nat.prod_primeFactorsList (Nat.succ_ne_zero p)] at hb
      conv_rhs => rw [baseWeight]
      simp only [dif_pos h, List.attach_map_val]
      omega
    · conv_rhs => rw [baseWeight]
      simp [h]

private theorem weight_bound (n : ℕ) : n≤ordinaryWeight n := by
  rcases eq_or_ne n 0 with rfl|hn
  · exact Nat.zero_le _
  have hb := list_bound (l:=n.primeFactorsList) (fun q _ => core_bound q)
  rw [Nat.prod_primeFactorsList hn] at hb
  simpa [ordinaryWeight,weight,hn] using hb

private theorem weight5 : ordinaryWeight 5 = 8 := by
  have h3 := ordinary Nat.prime_three (by decide) (by decide)
  rw [show 3+1=2*2 by decide,map_mul,weight2] at h3
  rw [ordinary (by decide) (by decide) (by decide),show 5+1=2*3 by decide,map_mul,weight2,h3]

private theorem weight61 : ordinaryWeight 61 = 64 := by
  have h31 := ordinary (p:=31) (by decide) (by decide) (by decide)
  rw [show 31+1=2^5 by decide,map_pow,weight2] at h31
  rw [ordinary (by decide) (by decide) (by decide),show 61+1=2*31 by decide,map_mul,weight2,h31]
  decide

private theorem weight_window {a b : ℕ} {P : Finset ℕ}
    (hp : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠11)
    (balance : (2^a+1)*(1+11^b)*(∏p∈P,(p+1)) = 2^(a+1)*11^b*(∏p∈P,p))
    (five : 5∣2^a+1) (sixtyone : 61∣1+11^b) :
    ordinaryWeight (2^a+1)*ordinaryWeight (1+11^b) = 2^(a+1)*11^b ∧
    8*2^a < 5*ordinaryWeight (2^a+1) ∧ 32*ordinaryWeight (2^a+1) < 61*2^a := by
  have same : (∏p∈P,ordinaryWeight (p+1)) = ∏p∈P,ordinaryWeight p := Finset.prod_congr rfl
    (fun p hm => (ordinary (hp p hm).1 (hp p hm).2.1 (hp p hm).2.2).symm)
  have b' := congrArg ordinaryWeight balance
  simp only [map_mul,map_prod ordinaryWeight (fun p => p+1) P,map_prod ordinaryWeight (fun p => p) P,map_pow,weight2,weight11,same] at b'
  have pos : 0 < ∏p∈P,ordinaryWeight p := Finset.prod_pos (fun p hp' => (hp p hp').1.pos.trans_le (weight_bound p))
  have clean := Nat.eq_of_mul_eq_mul_right pos b'
  refine ⟨clean,?_,?_⟩
  · obtain ⟨k,hk⟩ := five
    have hw : ordinaryWeight (2^a+1) = 8*ordinaryWeight k := by rw [hk,map_mul,weight5]
    have := weight_bound k
    omega
  · obtain ⟨k,hk⟩ := sixtyone
    have hw : ordinaryWeight (1+11^b) = 64*ordinaryWeight k := by rw [hk,map_mul,weight61]
    have why : 64*(11^b) < 61*ordinaryWeight (1+11^b) := by have := weight_bound k; omega
    have pw : 0<ordinaryWeight (2^a+1) := (Nat.succ_pos _).trans_le (weight_bound _)
    have st := Nat.mul_lt_mul_of_pos_left why pw
    have eq : ordinaryWeight (2^a+1)*(61*ordinaryWeight (1+11^b)) = 61*(2^a*2)*11^b := by
      rw [show ordinaryWeight (2^a+1)*(61*ordinaryWeight (1+11^b))=61*(ordinaryWeight (2^a+1)*ordinaryWeight (1+11^b)) by ring,clean,pow_succ]
      ring
    rw [eq] at st
    have t : (32*ordinaryWeight (2^a+1))*(2*11^b) < (61*2^a)*(2*11^b) := by
      convert st using 1 <;> ring
    exact Nat.lt_of_mul_lt_mul_right t



private def adjust (K : Finset ℕ) (p : ℕ) : ℚ :=
  if p∈K then (p:ℚ)/(p+1) else 1

private def baseResidual (K : Finset ℕ) (p : ℕ) : ℚ :=
  if _h : p.Prime ∧ p≠2 ∧ p≠11 then
    adjust K p * ((p+1).primeFactorsList.attach.map (fun q => baseResidual K q.val)).prod
  else p
termination_by p
decreasing_by exact small_factor _h.1 _h.2.1 q.property

private def residual (K : Finset ℕ) (n : ℕ) : ℚ :=
  if n = 0 then 0 else (n.primeFactorsList.map (baseResidual K)).prod

private theorem residual_prime (K : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    residual K p = baseResidual K p := by
  simp [residual,hp.ne_zero,Nat.primeFactorsList_prime hp]

private theorem residual_mul (K : Finset ℕ) (a b : ℕ) :
    residual K (a*b) = residual K a * residual K b := by
  rcases eq_or_ne a 0 with rfl|ha
  · simp [residual]
  rcases eq_or_ne b 0 with rfl|hb
  · simp [residual]
  simp only [residual, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
  simpa using ((Nat.perm_primeFactorsList_mul ha hb).map (baseResidual K)).prod_eq

private def residualWeight (K : Finset ℕ) : ℕ →* ℚ where
  toFun := residual K
  map_one' := by simp [residual]
  map_mul' := residual_mul K

private theorem residualOrdinary (K : Finset ℕ) {p : ℕ} (h : p.Prime) (h2 : p≠2) (h11 : p≠11) :
    residualWeight K p = adjust K p * residualWeight K (p+1) := by
  change residual K p = adjust K p * residual K (p+1)
  rw [residual_prime K h]
  conv_lhs => rw [baseResidual]
  simp [h,h2,h11,residual]

private theorem residual2 (K : Finset ℕ) : residualWeight K 2 = 2 := by
  change residual K 2 = 2
  rw [residual_prime K Nat.prime_two]
  conv_lhs => rw [baseResidual]
  simp

private theorem residual11 (K : Finset ℕ) : residualWeight K 11 = 11 := by
  change residual K 11 = 11
  rw [residual_prime K (by decide)]
  conv_lhs => rw [baseResidual]
  simp

private theorem list_residual_bound {K : Finset ℕ} {l : List ℕ} (good : ∀ q∈l, (q:ℚ)≤baseResidual K q) :
    (l.prod:ℚ) ≤ (l.map (baseResidual K)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.prod_cons,List.map_cons,Nat.cast_mul]
    exact mul_le_mul (good a (by simp)) (ih (fun q hq => good q (by simp [hq])))
      (by positivity) ((Nat.cast_nonneg a).trans (good a (by simp)))

private theorem residualCoreBound (K : Finset ℕ) (p : ℕ) : (p:ℚ) ≤ baseResidual K p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h : p.Prime ∧ p ≠ 2 ∧ p ≠ 11
    · have hb := list_residual_bound (K:=K) (l:=(p+1).primeFactorsList)
        (fun q hq => ih q (small_factor h.1 h.2.1 hq))
      rw [Nat.prod_primeFactorsList (Nat.succ_ne_zero p)] at hb
      push_cast at hb
      conv_rhs => rw [baseResidual]
      simp only [dif_pos h, List.attach_map_val]
      by_cases hit : p∈K
      · rw [adjust,if_pos hit]
        calc (p:ℚ) = (p:ℚ)/(p+1)*(p+1) := by field_simp
             _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
      · rw [adjust,if_neg hit,one_mul]
        linarith
    · conv_rhs => rw [baseResidual]
      simp [h]

private theorem residual_bound (K : Finset ℕ) (n : ℕ) : (n:ℚ)≤residualWeight K n := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp [residualWeight,residual]
  have hb := list_residual_bound (K:=K) (l:=n.primeFactorsList) (fun q _ => residualCoreBound K q)
  rw [Nat.prod_primeFactorsList hn] at hb
  simpa [residualWeight,residual,hn] using hb

private def cost (p : ℕ) : ℚ := ((p:ℚ)+1)/p

private theorem residual_product {K P : Finset ℕ} (hp : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠11) (sub : K⊆P) :
    (∏p∈P,residualWeight K (p+1)) = (∏p∈K,cost p)*(∏p∈P,residualWeight K p) := by
  let mask := fun p : ℕ => if p∈K then cost p else 1
  have each (p : ℕ) (mem : p∈P) : residualWeight K (p+1) = mask p * residualWeight K p := by
    obtain ⟨prime,p2,p11⟩ := hp p mem
    rw [residualOrdinary K prime p2 p11]
    have pos : (0:ℚ)<p := by exact_mod_cast prime.pos
    by_cases hit : p∈K
    · simp only [mask,adjust,if_pos hit,cost]
      field_simp
    · simp [mask,adjust,hit]
  have masks : (∏p∈P,mask p) = ∏p∈K,cost p := by
    calc (∏p∈P,mask p) = ∏p∈K,mask p :=
           (Finset.prod_subset sub (fun p _ pk => by simp [mask,pk])).symm
         _ = _ := Finset.prod_congr rfl (fun p pk => by simp [mask,pk])
  rw [Finset.prod_congr rfl each, Finset.prod_mul_distrib, masks]

private theorem residual_window {K P : Finset ℕ} {a b : ℕ}
    (hp : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠11) (sub : K⊆P)
    (balance : (2^a+1)*(1+11^b)*(∏p∈P,(p+1)) = 2^(a+1)*11^b*(∏p∈P,p)) :
    (∏p∈K,cost p)*residualWeight K (2^a+1)*residualWeight K (1+11^b) = (2:ℚ)^(a+1)*11^b ∧
    (2:ℚ)^a < residualWeight K (2^a+1) ∧ (∏p∈K,cost p)*residualWeight K (2^a+1) < (2:ℚ)^(a+1) := by
  have lhs := congrArg (residualWeight K) balance
  simp only [map_mul,map_prod (residualWeight K) (fun p => p+1) P,map_prod (residualWeight K) (fun p=>p) P,map_pow,residual2,residual11] at lhs
  rw [residual_product hp sub] at lhs
  have pc : 0 < ∏p∈P,residualWeight K p := Finset.prod_pos fun p pm =>
    (show 0<(p:ℚ) by exact_mod_cast (hp p pm).1.pos).trans_le (residual_bound K p)
  have eq : (∏p∈K,cost p)*residualWeight K (2^a+1)*residualWeight K (1+11^b) = (2:ℚ)^(a+1)*11^b := by
    apply mul_right_cancel₀ pc.ne'
    convert lhs using 1; ring
  have x := residual_bound K (2^a+1)
  have y := residual_bound K (1+11^b)
  push_cast at x y
  have bl : (2:ℚ)^a < residualWeight K (2^a+1) := by linarith
  refine ⟨eq,bl,?_⟩
  have pos : 0<(∏p∈K,cost p)*residualWeight K (2^a+1) := by
    apply mul_pos (Finset.prod_pos (fun p pm => ?_)) ((by positivity : (0:ℚ) < 2^a).trans bl)
    have hg : 0<(p:ℚ) := by exact_mod_cast (hp p (sub pm)).1.pos
    exact div_pos (by positivity) hg
  apply lt_of_mul_lt_mul_right (a:=(11:ℚ)^b)
  · rw [←eq]
    exact mul_lt_mul_of_pos_left (by linarith) pos
  · positivity



private theorem residual_divisor (K : Finset ℕ) {m d : ℕ} (dm : d∣m) :
    (m:ℚ)*residualWeight K d ≤ (d:ℚ)*residualWeight K m := by
  obtain ⟨k,rfl⟩ := dm
  rw [map_mul,Nat.cast_mul]
  have hd : 0 ≤ (d:ℚ)*residualWeight K d := mul_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (residual_bound K d))
  nlinarith only [mul_le_mul_of_nonneg_left (residual_bound K k) hd]

private theorem binary_terminal_test {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (ha : padicValNat 2 n%4=2) (he : n.factorization 11%4=2) :
    let a := padicValNat 2 n
    let b := n.factorization 11
    ordinaryWeight (2^a+1)*ordinaryWeight (1+11^b)=2^(a+1)*11^b ∧
    8*2^a<5*ordinaryWeight (2^a+1) ∧ 32*ordinaryWeight (2^a+1)<61*2^a ∧
    ∀ K ⊆ (n.primeFactors.erase 2).erase 11,
      (∏p∈K,cost p)*residualWeight K (2^a+1)<(2:ℚ)^(a+1) := by
  let a := padicValNat 2 n
  let b := n.factorization 11
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({11}:Finset ℕ))
  obtain ⟨h11,simples⟩ := simple_of_unique_repeated hn.2.ne' hu
  have mem11 := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,h11,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn mem11 (by decide) simples
  rw [Nat.factorization_def n Nat.prime_two] at E
  change (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p) at E
  change ∀p∈P,p.Prime ∧ p≠2 at hP
  have primes : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠11 := by
    intro p pm
    exact ⟨(hP p pm).1,(hP p pm).2,by simpa using (Finset.mem_filter.mp pm).2⟩
  have d5 := five_dvd_two_pow_add_one ha
  have d61 : 61∣1+11^b := (by decide : 61∣1+11^2).trans (one_add_pow_dvd_of_odd_mul (e0:=2) he)
  obtain ⟨eq,lo,hi⟩ := weight_window primes E d5 d61
  refine ⟨eq,lo,hi,?_⟩
  intro K sub
  have sk : K⊆P := by
    intro p pm
    obtain ⟨p11,other⟩ := Finset.mem_erase.mp (sub pm)
    exact Finset.mem_filter.mpr ⟨other,by simpa using p11⟩
  exact (residual_window primes sk E).2.2

theorem exists_terminal_weight (K : Finset ℕ) :
    ∃ F : ℕ →* ℚ, F 2=2 ∧ F 11=11 ∧ ∀ p : ℕ, p.Prime → p≠2 → p≠11 →
      F p=(if p∈K then (p:ℚ)/(p+1) else 1)*F (p+1) :=
  ⟨residualWeight K,residual2 K,residual11 K,fun _ h h2 h11 => residualOrdinary K h h2 h11⟩

private theorem primes_determine_weight {F G : ℕ →* ℚ} {n : ℕ} (nz : n≠0)
    (agree : ∀ p ∈ n.primeFactorsList, F p=G p) : F n=G n := by
  have step : (n.primeFactorsList.map F).prod=(n.primeFactorsList.map G).prod :=
    congrArg List.prod (List.map_congr_left agree)
  simpa only [←map_list_prod,Nat.prod_primeFactorsList nz] using step

theorem unique_terminal_weight {K : Finset ℕ} {F : ℕ →* ℚ}
    (f2 : F 2=2) (f11 : F 11=11)
    (fn : ∀ p : ℕ, p.Prime → p≠2 → p≠11 → F p=(if p∈K then (p:ℚ)/(p+1) else 1)*F (p+1))
    {n : ℕ} (nz : n≠0) : F n=residualWeight K n := by
  have primes (p : ℕ) (pr : p.Prime) : F p=residualWeight K p := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      rcases eq_or_ne p 2 with rfl|p2
      · rw [f2,residual2]
      rcases eq_or_ne p 11 with rfl|p11
      · rw [f11,residual11]
      rw [fn p pr p2 p11,residualOrdinary K pr p2 p11]
      exact congrArg (fun z => adjust K p*z) (primes_determine_weight (Nat.succ_ne_zero p)
        (fun q hq => ih q (small_factor pr p2 hq) (Nat.prime_of_mem_primeFactorsList hq)))
  exact primes_determine_weight nz (fun q hq => primes q (Nat.prime_of_mem_primeFactorsList hq))

theorem terminal_obstruction {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (ha : padicValNat 2 n%4=2) (he : n.factorization 11%4=2) :
    let a := padicValNat 2 n
    ∀ K ⊆ (n.primeFactors.erase 2).erase 11, ∀ F : ℕ →* ℚ, F 2=2 → F 11=11 →
    (∀ p : ℕ, p.Prime → p≠2 → p≠11 → F p=(if p∈K then (p:ℚ)/(p+1) else 1)*F (p+1)) →
    (2:ℚ)^a<F (2^a+1) ∧ (∏p∈K,((p:ℚ)+1)/p)*F (2^a+1)<(2:ℚ)^(a+1) := by
  intro a K sub F f2 f11 fn
  rw [unique_terminal_weight f2 f11 fn (Nat.succ_ne_zero (2^a))]
  have lo := residual_bound K (2^a+1)
  push_cast at lo
  exact ⟨by linarith,(binary_terminal_test hn hu ha he).2.2.2 K sub⟩

end Terminal

def H1 : Prop := ∀ q : ℕ, q.Prime → 5<q → ∀ i : ℕ,
    ∃ p r : ℕ, p≠r ∧ p.Prime ∧ r.Prime ∧ p ∣ 4^(q^(i+1))+1 ∧ r ∣ 4^(q^(i+1))+1 ∧
      orderOf (-4:ZMod p)=q^(i+1) ∧ orderOf (-4:ZMod r)=q^(i+1)

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let b := n.factorization 11
    let s := a/2
    let t := b/2
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    6 ≤ b → b % 4 = 2 →
    a % 4 = 2 → a % 20 ≠ 10 →
    a % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    12 ≤ a → 127 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 127∣p+1 ∧ 77977≤p) →
    223 ∣ n →
    a % 16 = 6 →
    2 ^ a ≡ 64 [MOD 257] →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ a → 131 ≤ q ∧ (q % 8 = 1 ∨ q % 8 = 3)) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ a → q % 8 = 3) →
    (∀ q i : ℕ, q.Prime → q≠2 → q^(i+1) ∣ a / 2 →
      ∃ p : ℕ, p.Prime ∧ p ∣ 2^a+1 ∧ p∣n ∧ n.factorization p=1 ∧
        orderOf (-4:ZMod p)=q^(i+1) ∧ 12*q^(i+1) ∣ p-1) →
    (∀ q : ℕ, q.Prime → q∣s → 1811≤q) →
    ((∃ q : ℕ, q.Prime ∧ 1811≤q ∧ q%8=3 ∧ a=2*q) ∨ 11879149462≤a) →
    (∀ q : ℕ, q.Prime → q∣t → 151≤q) →
    ((2*(∑ q ∈ (s).primeFactors,(s).factorization q)+((s).primeFactors.filter fun q => (q%8=3 ∧ q%243≠1)).card)+
      (∑ q ∈ (t).primeFactors,(t).factorization q) ≤
      (n.primeFactors.filter fun p => n.factorization p=1 ∧ 1813≤p ∧ p%12=1).card) →
    ((((s).divisors.erase 1).card+2*(∑ q ∈ (s).primeFactors,(s).factorization q))+
      (((t).divisors.erase 1).card+(∑ q ∈ (t).primeFactors,(t).factorization q)) ≤
      (n.primeFactors.filter fun p => n.factorization p=1 ∧ 1813≤p ∧ p%3=1).card) →
    (∃ p r : ℕ, p≠r ∧ p.Prime ∧ r.Prime ∧ p∣n ∧ r∣n ∧ n.factorization p=1 ∧ n.factorization r=1 ∧
      p∣2^a+1 ∧ r∣11^b+1 ∧
      orderOf (-4:ZMod p)=s ∧ orderOf (-121:ZMod r)=t ∧
      6*a∣p-1 ∧ 6*b∣r-1) →
    (∀ K ⊆ (n.primeFactors.erase 2).erase 11, ∀ F : ℕ →* ℚ, F 2=2 → F 11=11 →
      (∀ p : ℕ, p.Prime → p≠2 → p≠11 → F p=(if p∈K then (p:ℚ)/(p+1) else 1)*F (p+1)) →
      (2:ℚ)^a<F (2^a+1) ∧ (∏p∈K,((p:ℚ)+1)/p)*F (2^a+1)<(2:ℚ)^(a+1)) →
    ((Polynomial.cyclotomic (a) ℤ).eval (4:ℤ)).natAbs.minFac ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1_H1_R1.H2 := by
  rintro twins ⟨A,rem⟩
  refine ⟨A,?_⟩
  intro n hn hu h6 he ha h20 h28 h7 h13 h12 h127 supplier h223 h16 h257 hall res labels
  have rough := rough_half_e hn hu he ha h13 h223
  have binaryRough (q : ℕ) (qp : q.Prime) (q2 : q≠2) (qd : q∣padicValNat 2 n) : 1811≤q :=
    rough1811 hn hu ha h13 qp (rough_a hn hu ha h13 qp (hall q qp q2 qd).1 (res q qp q2 qd) qd) (res q qp q2 qd) qd
  have halfRule (q : ℕ) (qp : q.Prime) (qd : q∣padicValNat 2 n/2) : 1811≤q ∧ q%8=3 := by
    have q2 : q≠2 := by rintro rfl; omega
    have twice : padicValNat 2 n=(padicValNat 2 n/2)*2 := by omega
    have full := qd.trans (show padicValNat 2 n/2 ∣ padicValNat 2 n from ⟨2,twice⟩)
    exact ⟨binaryRough q qp q2 full,res q qp q2 full⟩
  have alt := binary_alternative1811 h12 h16 halfRule
  have counts := coupled hn hu he ha h13 h223 (fun q qp q2 qd => le_trans (by decide : 151≤1811) (binaryRough q qp q2 qd)) rough twins
  have allCounts := mixed_universal hn hu he ha h13 h223 (fun q p d => ⟨le_trans (by decide : 523≤1811) (halfRule q p d).1,(halfRule q p d).2⟩) rough twins
  have full := full_orders hn hu ha he h12 h6 (fun q qp d => (halfRule q qp d).1) rough
  have named := least_bound hn hu ha he h12 (fun q qp d => (halfRule q qp d).1)
  have limit := rem n hn hu h6 he ha h20 h28 h7 h13 h12 h127 supplier h223 h16 h257 hall res labels (fun q qp d => (halfRule q qp d).1) alt rough counts allCounts full (Terminal.terminal_obstruction hn hu ha he)
  change leastBinaryPrime (padicValNat 2 n)≤A at limit
  have lower : 6*padicValNat 2 n+1≤leastBinaryPrime (padicValNat 2 n) := named.2.2.2.2.2.2.1
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1_H1_R1_H2_R1
