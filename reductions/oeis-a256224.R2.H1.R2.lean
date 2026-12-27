import OMAReductions.R_oeis_a256224_R2
import Mathlib

/-!
# A256224. Finite exceptions at a fixed least prime

Original statement by @max-otc at https://oeis.org/A256224. Target
from @jh005479-sudo's R2. The approach by @TheBeems in R2.H1.R1
exchanges a support using a single covered support above it. Here
we first obtain coverage outside a finite set, conditional on a
frequency gap. The last step only needs a visit from a full upper
region at the same minimum, with the two smaller primes allowed
to stay fixed. See the source line below for reused arguments.

H1 supplies uniform control of large terms and an unconditional
reciprocal-sum criterion. H2 counts the loss to a second obstacle
exactly once. H3 asks only about frequencies of individual primes.
Together these give a common linear time bound for every choice of
exponents on all but finitely many triples at each fixed minimum p.
H4 is then used in a descending induction on the greatest prime.
-/

namespace OMA.R_oeis_a256224_R2_H1_R2

open OMA.S_oeis_a256224 Finset Filter

/-- Tightness and a linear visit bound with a single distinguished prime.
All other prime divisors share one reciprocal budget. -/
def H1 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ᶠ N : ℕ in atTop,
      (((range N).filter (fun i => C*N < a (i+1))).card:ℝ) ≤ ε*N) ∧
  (∀ p : ℕ, p.Prime → ∃ E : ℕ, 0 < E ∧
    ∀ m : ℕ, 0 < m → p ∣ m → (E:ℝ)*(∑ r ∈ m.primeFactors.erase p, (1:ℝ)/r) ≤ 1 →
      ∃ n, 1 ≤ n ∧ n ≤ E*m ∧ a n = m)

/-- Two distinguished primes. A q-position costs only once, even though
it could in principle block from either of the two preceding places. -/
def H2 : Prop :=
  ∀ p q m N K : ℕ, p.Prime → 0 < m → p ∣ m →
    (∀ n, 1 ≤ n → n ≤ N+3 → a n ≠ m) →
    ((range N).filter (fun i => p ∣ a (i+2))).card ≤ m +
      ((range (N+1)).filter (fun i => q ∣ a (i+2))).card +
      2*(((range (N+3)).filter (fun i => K < a (i+1))).card +
         ∑ r ∈ (m.primeFactors.erase p).erase q, K/r)

/-- Separation of the frequencies at two fixed primes. -/
def H3 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q →
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      N + D*((range (N+1)).filter (fun i => q ∣ a (i+2))).card ≤
        D*((range N).filter (fun i => p ∣ a (i+2))).card

/-- Terminal exchange. All supports with the same least prime and
larger greatest prime are available, with every choice of exponents.
Obtain arbitrarily late visits to this particular three-prime support. -/
def H4 : Prop :=
  ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → p < q → q < r →
    (∀ u t : ℕ, u.Prime → t.Prime → p < u → u < t → r < t →
      ∀ m : ℕ, 0 < m → m.primeFactors = {p,u,t} → ∃ n : ℕ, 1 ≤ n ∧ a n = m) →
    ∀ B : ℕ, ∃ n : ℕ, B < n ∧ (a n).primeFactors = {p,q,r}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e1b62f8f6e82e268ae4022e615d5e8766a0b9fe0/reductions/oeis-a256224.R2.H1.R1.lean
-- Credit: @TheBeems for cofinal coverage, support transfer and sorting.
-- The list and greedy facts adapt @jh005479-sudo's R2 and @perturbedmuffin's R1.
theorem greedy_facts :
    (∀ k : ℕ, IsPrimePow (Nat.gcd (a (k + 2)) (a (k + 4)))) ∧
    (∀ k : ℕ, Nat.gcd (a (k + 2)) (a (k + 3)) = 1) ∧
    (∀ k m : ℕ, (∀ i < k + 3, a (i + 1) ≠ m) →
      IsPrimePow (Nat.gcd (a (k + 2)) m) →
      Nat.gcd (a (k + 3)) m = 1 → a (k + 4) ≤ m) ∧
    (∀ B : ℕ, ∃ K : ℕ, ∀ n ≥ K, B < a (n + 1)) ∧
    (∀ n : ℕ, 0 < a (n + 1)) := by
  classical
  have adm_nonempty (L : List ℕ) (hy : 2 ≤ L.getD 1 0)
      (hxy : Nat.gcd (L.getD 0 0) (L.getD 1 0) = 1) :
      {m : ℕ | m ∉ L ∧ IsPrimePow (Nat.gcd (L.getD 1 0) m) ∧
        Nat.gcd (L.getD 0 0) m = 1}.Nonempty := by
    set x := L.getD 0 0
    set y := L.getD 1 0
    obtain ⟨q, hq, hqy⟩ := Nat.exists_prime_and_dvd (show y ≠ 1 by omega)
    have hqx : ¬ q ∣ x := by
      intro hqx
      have := Nat.dvd_gcd hqx hqy
      rw [hxy] at this
      exact hq.not_dvd_one this
    set E := L.sum + 1 with hE
    refine ⟨q ^ E, ?_, ?_, ?_⟩
    · intro hmem
      have h1 := List.le_sum_of_mem hmem
      have h2 : E < q ^ E := Nat.lt_pow_self hq.one_lt
      omega
    · obtain ⟨j, hj, hjd⟩ := (Nat.dvd_prime_pow hq).mp (Nat.gcd_dvd_right y (q ^ E))
      have hj0 : 0 < j := by
        rcases Nat.eq_zero_or_pos j with h | h
        · exfalso
          rw [h, pow_zero] at hjd
          have := Nat.dvd_gcd hqy (dvd_pow_self q (show E ≠ 0 by omega))
          rw [hjd] at this
          exact hq.not_dvd_one this
        · exact h
      rw [hjd]
      exact ⟨q, j, hq.prime, hj0, rfl⟩
    · exact Nat.Coprime.pow_right E ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqx).symm

  have f_succ (k : ℕ) : f (k + 1) =
      sInf {m : ℕ | m ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) m) ∧
        Nat.gcd ((f k).getD 0 0) m = 1} :: f k := rfl

  have inv (k : ℕ) : (f k).Nodup ∧ (∀ z ∈ f k, 1 ≤ z) ∧ 1 ∈ f k ∧ (f k).length = k + 3 ∧
      2 ≤ (f k).getD 0 0 ∧ 2 ≤ (f k).getD 1 0 ∧ Nat.gcd ((f k).getD 0 0) ((f k).getD 1 0) = 1 := by
    induction k with
    | zero => refine ⟨by decide, by decide, by decide, rfl, by decide, by decide, by decide⟩
    | succ k ih =>
      obtain ⟨hnd, hpos, h1, hlen, hx, hy, hxy⟩ := ih
      have hs := Nat.sInf_mem (adm_nonempty (f k) hy hxy)
      rw [f_succ]
      set m := sInf {m : ℕ | m ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) m) ∧
        Nat.gcd ((f k).getD 0 0) m = 1} with hm
      obtain ⟨hmL, _, hmx⟩ := hs
      have hm2 : 2 ≤ m := by
        rcases Nat.lt_or_ge m 2 with h | h
        · exfalso
          interval_cases m
          · rw [Nat.gcd_zero_right] at hmx
            omega
          · exact hmL h1
        · exact h
      refine ⟨List.nodup_cons.mpr ⟨hmL, hnd⟩, ?_, List.mem_cons_of_mem _ h1, ?_, ?_, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · omega
        · exact hpos z hz
      · rw [List.length_cons, hlen]
      · simpa using hm2
      · simpa using hx
      · simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [Nat.gcd_comm]
        exact hmx

  let v (i : ℕ) : ℕ := match i with
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | k+3 => (f (k+1)).headD 0

  let rule (x y m : ℕ) : Prop := IsPrimePow (Nat.gcd x m) ∧ y.Coprime m

  let unused (n m : ℕ) : Prop := ∀ i < n, v i ≠ m

  have history (k : ℕ) : (f k).reverse=(List.range (k+3)).map v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [f_succ,List.reverse_cons,ih,show k+1+3=(k+3)+1 by omega,(List.range_succ : List.range (k+3+1) = _),List.map_append]
      rfl

  have original (i : ℕ) : a (i+1)=v i := by
    unfold a
    rw [history,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp;omega)]
    simp

  have earlier (k m : ℕ) : m ∉ f k ↔ unused (k+3) m := by
    have eq : m ∈ f k ↔ ∃ i < k+3,v i=m := by
      rw [←List.mem_reverse,history,List.mem_map];simp only [List.mem_range]
    unfold unused
    rw [eq];push Not;rfl

  have shape (k : ℕ) : ∃ l,f k=v (k+2)::v (k+1)::l := by
    induction k with
    | zero => exact ⟨[1],rfl⟩
    | succ k ih =>
      obtain ⟨l,hl⟩:=ih
      exact ⟨v (k+1)::l,by change v (k+3)::f k = v (k+3)::v (k+2)::v (k+1)::l;rw [hl]⟩

  have greedy (k : ℕ) : (rule (v (k+1)) (v (k+2)) (v (k+3)) ∧ unused (k+3) (v (k+3))) ∧
      ∀ m,rule (v (k+1)) (v (k+2)) m → unused (k+3) m → v (k+3) ≤ m := by
    let S := {m : ℕ | m ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) m) ∧ Nat.gcd ((f k).getD 0 0) m=1}
    have h : S.Nonempty:=adm_nonempty _ (inv k).2.2.2.2.2.1 (inv k).2.2.2.2.2.2
    have eq : v (k+3)=sInf S := rfl
    have ef (m : ℕ) : m ∈ S ↔ unused (k+3) m ∧ rule (v (k+1)) (v (k+2)) m := by
      change (_ ∧ _ ∧ _) ↔ _
      rw [earlier]
      obtain ⟨l,hl⟩:=shape k
      rw [hl];rfl
    have hx := (ef _).mp (Nat.sInf_mem h)
    rw [eq]
    exact ⟨⟨hx.2,hx.1⟩,fun m r u => Nat.sInf_le ((ef _).mpr ⟨u,r⟩)⟩

  have positive (i : ℕ) : 0<v i := by
    have h : v i ∈ f i := by rw [←List.mem_reverse,history,List.mem_map];exact ⟨i,List.mem_range.mpr (by omega),rfl⟩
    exact (inv i).2.1 _ h

  have adjacent (i : ℕ) : (v i).Coprime (v (i+1)) := by
    rcases i with _|i
    · decide
    rcases i with _|i
    · decide
    exact (greedy i).1.1.2

  have v_inj : Function.Injective v := by
    intro i j h
    let k:=max i j
    have nd := List.nodup_reverse.mpr (inv k).1
    rw [history,List.nodup_map_iff_inj_on List.nodup_range] at nd
    exact nd i (List.mem_range.mpr (by dsimp [k];omega)) j (List.mem_range.mpr (by dsimp [k];omega)) h

  have large (B : ℕ) : ∃ K, ∀ n ≥ K, B < v n := by
    induction B with
    | zero => exact ⟨0,fun i _ => positive i⟩
    | succ B ih =>
      obtain ⟨K,hK⟩ := ih
      rcases Classical.em (∃ j ≥ K,v j=B+1) with h|h
      · obtain ⟨j,hj,eq⟩ := h
        refine ⟨j+1,?_⟩
        intro i hi
        have ne : v i ≠ v j := fun e => (by omega : i ≠ j) (v_inj e)
        have := hK i (by omega)
        omega
      · refine ⟨K,fun i hi => ?_⟩
        have ne : v i ≠ B+1 := fun e => h ⟨i,hi,e⟩
        have := hK i hi
        omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    change IsPrimePow (Nat.gcd (a ((k + 1) + 1)) (a ((k + 3) + 1)))
    rw [original, original]
    exact (greedy k).1.1.1
  · intro k
    change Nat.gcd (a ((k + 1) + 1)) (a (((k + 1) + 1) + 1)) = 1
    rw [original, original]
    exact adjacent (k + 1)
  · intro k m missing hg hc
    change a ((k + 3) + 1) ≤ m
    rw [original]
    apply (greedy k).2 m
    · change IsPrimePow (Nat.gcd (v (k + 1)) m) ∧ Nat.gcd (v (k + 2)) m = 1
      refine ⟨?_, ?_⟩
      · rw [← original (k + 1)]
        exact hg
      · rw [← original (k + 2)]
        exact hc
    · intro i hi
      rw [← original i]
      exact missing i hi
  · intro B
    obtain ⟨K, hK⟩ := large B
    refine ⟨K, ?_⟩
    intro n hn
    rw [original]
    exact hK n hn
  · intro n
    rw [original]
    exact positive n

theorem gap_gcd (k : ℕ) : IsPrimePow (Nat.gcd (a (k + 2)) (a (k + 4))) :=
  greedy_facts.1 k

theorem step_coprime (k : ℕ) : Nat.gcd (a (k + 2)) (a (k + 3)) = 1 :=
  greedy_facts.2.1 k

theorem greedy_bound (k m : ℕ) (_hm : 0 < m) (miss : ∀ i ≥ 1, a i ≠ m)
    (hgap : IsPrimePow (Nat.gcd (a (k + 2)) m)) (hcop : Nat.gcd (a (k + 3)) m = 1) :
    a (k + 4) ≤ m :=
  greedy_facts.2.2.1 k m (fun i _ => miss (i + 1) (by omega)) hgap hcop

theorem smaller_seen (k m : ℕ) (hlt : m < a (k + 4))
    (hgap : IsPrimePow (Nat.gcd (a (k + 2)) m)) (hcop : Nat.gcd (a (k + 3)) m = 1) :
    ∃ i < k + 3, a (i + 1) = m := by
  by_contra absent
  have unused (i : ℕ) (hi : i < k + 3) : a (i + 1) ≠ m := fun e => absent ⟨i, hi, e⟩
  exact hlt.not_ge (greedy_facts.2.2.1 k m unused hgap hcop)

theorem sequence_large (B : ℕ) : ∃ K : ℕ, ∀ n ≥ K, B < a (n + 1) :=
  greedy_facts.2.2.2.1 B

theorem term_pos (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = i + 1 := ⟨n - 1, by omega⟩
  exact greedy_facts.2.2.2.2 i

theorem eventually_large (B : ℕ) : ∃ K : ℕ, ∀ n : ℕ, K ≤ n → B < a n := by
  obtain ⟨K, hK⟩ := sequence_large B
  refine ⟨K + 1, ?_⟩
  intro n hn
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = i + 1 := ⟨n - 1, by omega⟩
  exact hK i (by omega)

theorem same_rule {x y m z : ℕ} (hm : 0 < m) (hz : 0 < z)
    (hs : m.primeFactors = z.primeFactors) (hg : IsPrimePow (Nat.gcd x z))
    (hc : Nat.gcd y z = 1) : IsPrimePow (Nat.gcd x m) ∧ Nat.gcd y m = 1 := by
  have sameDvd {l : ℕ} (hl : l.Prime) : l ∣ m ↔ l ∣ z := by
    constructor
    · intro h
      apply Nat.dvd_of_mem_primeFactors
      rw [← hs]
      exact hl.mem_primeFactors h hm.ne'
    · intro h
      apply Nat.dvd_of_mem_primeFactors
      rw [hs]
      exact hl.mem_primeFactors h hz.ne'
  obtain ⟨p, ⟨hp, hpd⟩, huniq⟩ := isPrimePow_iff_unique_prime_dvd.mp hg
  have hpx : p ∣ x := hpd.trans (Nat.gcd_dvd_left x z)
  have hpm : p ∣ m := (sameDvd hp).mpr (hpd.trans (Nat.gcd_dvd_right x z))
  constructor
  · refine isPrimePow_iff_unique_prime_dvd.mpr ⟨p, ⟨hp, Nat.dvd_gcd hpx hpm⟩, ?_⟩
    rintro l ⟨hl, hld⟩
    exact huniq l ⟨hl, Nat.dvd_gcd (hld.trans (Nat.gcd_dvd_left x m))
      ((sameDvd hl).mp (hld.trans (Nat.gcd_dvd_right x m)))⟩
  · by_contra hn
    obtain ⟨l, hl, hld⟩ := Nat.exists_prime_and_dvd hn
    have h₁ : l ∣ Nat.gcd y z := Nat.dvd_gcd (hld.trans (Nat.gcd_dvd_left y m))
      ((sameDvd hl).mp (hld.trans (Nat.gcd_dvd_right y m)))
    rw [hc] at h₁
    exact hl.not_dvd_one h₁

private theorem cofinal_coverage (S : Finset ℕ)
    (first : ∃ n : ℕ, 1 ≤ n ∧ (a n).primeFactors = S)
    (again : ∀ n : ℕ, 1 ≤ n → (a n).primeFactors = S →
      ∃ j : ℕ, n < j ∧ (a j).primeFactors = S) :
    ∀ m : ℕ, 0 < m → m.primeFactors = S → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  intro m hm hs
  have recur (k : ℕ) : ∃ n : ℕ, k ≤ n ∧ 1 ≤ n ∧ (a n).primeFactors = S := by
    induction k with
    | zero =>
      obtain ⟨n, hn, hsn⟩ := first
      exact ⟨n, Nat.zero_le _, hn, hsn⟩
    | succ k ih =>
      obtain ⟨n, hn, hn1, hsn⟩ := ih
      obtain ⟨j, hj, hjs⟩ := again n hn1 hsn
      exact ⟨j, by omega, by omega, hjs⟩
  obtain ⟨K, hK⟩ := eventually_large m
  obtain ⟨n, hn, _, hsn⟩ := recur (K + 4)
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 4 := ⟨n - 4, by omega⟩
  have hz := term_pos (k + 4) (by omega)
  have hr := same_rule (x := a (k+2)) (y := a (k+3)) hm hz (hs.trans hsn.symm)
    (gap_gcd k) (step_coprime (k+1))
  obtain ⟨i, _, hi⟩ := smaller_seen k m (hK (k+4) (by omega)) hr.1 hr.2
  exact ⟨i+1, by omega, hi⟩

private theorem sort_three (m : ℕ) (hc : m.primeFactors.card = 3) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
      m.primeFactors = {p,q,r} := by
  let E := m.primeFactors.orderIsoOfFin hc
  let P : Fin 3 → ℕ := fun i => (E i : ℕ)
  have mono : StrictMono P := fun _ _ h => E.strictMono h
  have pf (i : Fin 3) : (P i).Prime := Nat.prime_of_mem_primeFactors (E i).property
  refine ⟨P 0, P 1, P 2, pf 0, pf 1, pf 2, mono (by decide : (0 : Fin 3) < 1),
    mono (by decide : (1 : Fin 3) < 2), ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := E.surjective (⟨x, hx⟩ : ↥m.primeFactors)
    have hix : P i = x := congrArg Subtype.val hi
    fin_cases i <;> aesop
  · rintro (rfl | rfl | rfl) <;> exact (E _).property


private theorem one_prime {m p q r E : ℕ} (pq : p < q) (qr : q < r)
    (eq : m.primeFactors = {p,q,r}) (qe : 2*E ≤ q) :
    (E:ℝ)*(∑ s ∈ m.primeFactors.erase p, (1:ℝ)/s) ≤ 1 := by
  have n : p < r := pq.trans qr
  simp only [eq,erase_insert (show p ∉ ({q,r} : Finset ℕ) by
    simp [pq.ne,n.ne]),sum_insert (show q ∉ ({r} : Finset ℕ) by simp [qr.ne]),sum_singleton]
  have q0 : (0:ℝ) < q := by exact_mod_cast Nat.zero_lt_of_lt pq
  have qr' : (q:ℝ) ≤ r := by exact_mod_cast qr.le
  have h : 2*(E:ℝ) ≤ q := by exact_mod_cast qe
  have eqr := one_div_le_one_div_of_le q0 qr'
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl eqr) (Nat.cast_nonneg E)) ?_
  field_simp
  linarith

private theorem third_fee {D N C r : ℕ}
    (rn : 16*D*C ≤ r) (r0 : 0 < r) (late : 3 ≤ N) :
    8*D*(C*(N+3)/r) ≤ N := by
  apply le_of_mul_le_mul_right _ r0
  rw [mul_assoc]
  calc
    8*D*(C*(N+3)/r*r) ≤ 8*D*(C*(N+3)) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ ≤ 8*D*(C*(2*N)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = N*(16*D*C) := by ring
    _ ≤ N*r := Nat.mul_le_mul_left N rn

private theorem budget_contra {N D m P Q L T : ℕ}
    (miss : P ≤ m+Q+2*(L+T)) (gap : N + D*Q ≤ D*P)
    (money : 4*D*m ≤ N) (u : 8*D*L ≤ N) (v : 8*D*T ≤ N) (pos : 0 < N) :
    False := by
  have b := Nat.mul_le_mul_left D miss
  nlinarith only [b,gap,money,u,v,pos]

/-- Once two primes are fixed, a frequency gap yields a single time
constant and a single cutoff for every possible third prime. -/
theorem two_prime {p q : ℕ} (h1 : H1) (h2 : H2) (h3 : H3)
    (hp : p.Prime) (hq : q.Prime) (pq : p < q) :
    ∃ B : ℕ, ∀ r : ℕ, q < r → B ≤ r → ∀ m : ℕ, 0 < m →
      m.primeFactors = {p,q,r} → ∃ n : ℕ, 1 ≤ n ∧ n ≤ B*m ∧ a n = m := by
  obtain ⟨D,d,g⟩ := h3 p q hp hq pq
  have dd : (0:ℝ) < 16*D := by positivity
  obtain ⟨C,t⟩ := h1.1 (1/(16*D)) (by positivity)
  obtain ⟨X,hX⟩ := eventually_atTop.1 g
  obtain ⟨Y,hY⟩ := eventually_atTop.1 t
  let R := 16*D*C
  let K := 4*D + X + Y + 3 + R
  refine ⟨K+3,?_⟩
  intro r qr br m hm he
  let N := K*m
  have lt : K ≤ N := Nat.le_mul_of_pos_right _ hm
  have late : 3 ≤ N := by unfold K at lt; omega
  have kx : X ≤ N := by unfold K at lt; omega
  have ky : Y ≤ N+3 := by unfold K at lt; omega
  have rn : 16*D*C ≤ r := by unfold K R at br; omega
  have fund : 4*D*m ≤ N := Nat.mul_le_mul_right _ (show 4*D ≤ K by unfold K; omega)
  by_contra! no
  have missed : ∀ n, 1 ≤ n → n ≤ N+3 → a n ≠ m := by
    intro n hn nl
    apply no n hn
    exact nl.trans (by rw [add_mul K]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hm) _)
  have div := Nat.dvd_of_mem_primeFactors (show p ∈ m.primeFactors by simp [he])
  have b := h2 p q m N (C*(N+3)) hp hm div missed
  have e : (m.primeFactors.erase p).erase q = {r} := by
    rw [he,erase_insert (by simp [pq.ne,(pq.trans qr).ne]),erase_insert (by simp [qr.ne])]
  rw [e,sum_singleton] at b
  have tc := hY (N+3) ky
  rw [one_div,inv_mul_eq_div] at tc
  have tr := (le_div_iff₀ dd).mp tc
  have twice : ((N+3:ℕ):ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast (show N+3 ≤ 2*N by omega)
  have fee : 8*(D:ℝ)*(((range (N+3)).filter (fun i => C*(N+3) < a (i+1))).card:ℝ) ≤ N := by
    linarith only [twice,tr]
  exact budget_contra b (hX _ kx) fund (by exact_mod_cast fee)
    (third_fee rn (by omega) late) (by omega)

/-- With only the first three hypotheses, at each fixed minimum p,
even the linear time bound has just finitely many possible exceptional
three-prime supports. The constant is uniform in both other primes. -/
theorem finite_exceptions (h1 : H1) (h2 : H2) (h3 : H3) (p : ℕ) (hp : p.Prime) :
    ∃ B : ℕ, ∀ q r : ℕ, q.Prime → p < q → q < r → B ≤ r →
      ∀ m : ℕ, 0 < m → m.primeFactors = {p,q,r} →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ B*m ∧ a n = m := by
  obtain ⟨E,_,he⟩ := h1.2 p hp
  have each (q : ℕ) : ∃ b : ℕ, q.Prime → p < q →
      ∀ r : ℕ, q < r → b ≤ r → ∀ m : ℕ, 0 < m →
      m.primeFactors = {p,q,r} → ∃ n : ℕ, 1 ≤ n ∧ n ≤ b*m ∧ a n = m := by
    by_cases g : q.Prime ∧ p < q
    · obtain ⟨b,hb⟩ := two_prime h1 h2 h3 hp g.1 g.2
      exact ⟨b,fun _ _ => hb⟩
    · exact ⟨0,fun h i => (g ⟨h,i⟩).elim⟩
  choose b hb using each
  let B := E + (range (2*E)).sup b
  refine ⟨B,?_⟩
  intro q r hq pq qr rb m hm h
  have lift (w : ℕ) (le : w ≤ B)
      (u : ∃ n, 1 ≤ n ∧ n ≤ w*m ∧ a n = m) : ∃ n, 1 ≤ n ∧ n ≤ B*m ∧ a n = m := by
    obtain ⟨n,n1,nm,eq⟩ := u
    exact ⟨n,n1,nm.trans (Nat.mul_le_mul_right _ le),eq⟩
  rcases lt_or_ge q (2*E) with ql | qg
  · have l : b q ≤ B := le_trans (le_sup (f:=b) (mem_range.mpr ql)) (Nat.le_add_left _ _)
    exact lift _ l (hb q hq pq r qr (l.trans rb) m hm h)
  · have dvd := Nat.dvd_of_mem_primeFactors (show p ∈ m.primeFactors by simp [h])
    exact lift _ (Nat.le_add_right E _) (he m hm dvd (one_prime pq qr h qg))

/-- Descend in the largest prime, keeping the smallest prime fixed. -/
private theorem down (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (p : ℕ) (hp : p.Prime) :
    ∀ q r : ℕ, q.Prime → r.Prime → p < q → q < r →
      ∀ m : ℕ, 0 < m → m.primeFactors = {p,q,r} → ∃ n, 1 ≤ n ∧ a n = m := by
  obtain ⟨B,hB⟩ := finite_exceptions h1 h2 h3 p hp
  have loop (d : ℕ) : ∀ q r : ℕ, q.Prime → r.Prime → p < q → q < r → B ≤ r+d →
      ∀ m : ℕ, 0 < m → m.primeFactors = {p,q,r} → ∃ n, 1 ≤ n ∧ a n = m := by
    induction d with
    | zero =>
      intro q r hq _ pq qr h m hm e
      obtain ⟨n,n1,_,ne⟩ := hB q r hq pq qr h m hm e
      exact ⟨n,n1,ne⟩
    | succ d ih =>
      intro q r hq hr pq qr le
      have inf := h4 p q r hp hq hr pq qr (fun u t hu ht pu ut rt =>
        ih u t hu ht pu ut (by omega))
      apply cofinal_coverage
      · obtain ⟨n,t,w⟩ := inf 0
        exact ⟨n,t,w⟩
      · exact fun n _ _ => inf n
  exact fun q r hq hr pq qr => loop B q r hq hr pq qr (by omega)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a256224_R2.H1 := by
  intro h1 h2 h3 h4 m hm card
  obtain ⟨p,q,r,hp,hq,hr,pq,qr,e⟩ := sort_three m card
  exact down h1 h2 h3 h4 p hp q r hq hr pq qr m hm e

end OMA.R_oeis_a256224_R2_H1_R2
