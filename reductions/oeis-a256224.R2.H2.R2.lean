import OMAReductions.R_oeis_a256224_R2
import Mathlib

/-!
# A256224. From two-prime estimates to arbitrary support sizes

Original statement by @max-otc at https://oeis.org/A256224, R2 by
@jh005479-sudo. Compare @TheBeems' exchange on triples in R2.H1.R1,
@vavo's notes 2965837 and 2965885 on blocking after removing a prime,
and our earlier finite-exception reduction on triples in PR 383051.

H1 gives a linear time bound after excluding TWO primes from a reciprocal
sum. The multiplier depends only on the first prime. The proof in this
batch includes the frequency gap even for 2 and 3. No bound on the number
of other primes or on the exponents is needed.

H2 is a sufficient condition on transitions at outputs NOT divisible by r.
Its premise allows arbitrary nonempty sets of large added primes with
small total reciprocal sum. Its conclusion asks for a two-back contact
either on a retained prime, with r absent, or outside the retained set,
with r present. It does not prescribe the exponents or added factors.

Induct on the number of primes in a fixed core containing the smallest two.
Keep a positive margin for all sufficiently large additional primes.
On inserting the next required prime, halve the previous margin. Half
pays for the existing extra factors and half funds new extensions.
-/

namespace OMA.R_oeis_a256224_R2_H2_R2
open OMA.S_oeis_a256224 Finset

/-- One time multiplier for all further primes, support sizes and powers. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ B : ℕ, 0 < B ∧ ∀ q : ℕ, q.Prime → p < q →
    ∀ m : ℕ, 0 < m → p ∣ m →
    (B:ℝ)*(∑ r ∈ (m.primeFactors.erase p).erase q, (1:ℝ)/r) ≤ 1 →
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ B*m ∧ a n = m

/-- An escape from blocking on a family of enlarged supports.
Exactly two retained primes are smaller than the deleted prime r.
The tested output is required to omit r. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (p q r : ℕ), 3 ≤ S.card → (∀ s ∈ S, Nat.Prime s) →
    p ∈ S → q ∈ S → p < q → q < r → r.Prime → r ∉ S →
    (∀ s ∈ S, s ≠ p → s ≠ q → r < s) →
    ∀ (L : ℕ) (δ : ℝ), 0 < δ →
    (∀ z : ℕ, 0 < z → S ⊂ z.primeFactors →
      (∀ t ∈ z.primeFactors \ S, L < t) →
      (∑ t ∈ z.primeFactors \ S, (1:ℝ)/t) ≤ δ →
      ∃ n : ℕ, 1 ≤ n ∧ a n = z) →
    ∀ M : ℕ, ∃ k : ℕ, M < a (k+4) ∧ S ⊆ (a (k+4)).primeFactors ∧
      ¬ r ∣ a (k+4) ∧ ¬ r ∣ a (k+3) ∧
      (r ∣ a (k+2) ↔ ∀ s ∈ S, ¬ s ∣ a (k+2))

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

private theorem contact {S : Finset ℕ} {x y z m r : ℕ}
    (hm : 0 < m) (hr : r.Prime)
    (hs : m.primeFactors = insert r S) (zs : S ⊆ z.primeFactors)
    (hy : ¬ r ∣ y) (hx : r ∣ x ↔ ∀ s ∈ S, ¬ s ∣ x)
    (g : IsPrimePow (Nat.gcd x z)) (c : Nat.gcd y z = 1) :
    IsPrimePow (Nat.gcd x m) ∧ Nat.gcd y m = 1 := by
  have side {p : ℕ} (pS : p ∈ S) : p ∣ z := Nat.dvd_of_mem_primeFactors (zs pS)
  have into {p : ℕ} (pS : p ∈ S) : p ∣ m :=
    Nat.dvd_of_mem_primeFactors (by rw [hs]; exact mem_insert_of_mem pS)
  have test {p : ℕ} (hp : p.Prime) (hd : p ∣ m) : p = r ∨ p ∈ S := by
    have u := hp.mem_primeFactors hd hm.ne'
    rwa [hs,mem_insert] at u
  constructor
  · apply isPrimePow_iff_unique_prime_dvd.mpr
    by_cases rx : r ∣ x
    · have rm : r ∣ m := Nat.dvd_of_mem_primeFactors (by rw [hs]; exact mem_insert_self _ _)
      refine ⟨r,⟨hr,Nat.dvd_gcd rx rm⟩,?_⟩
      rintro l ⟨hl,hd⟩
      rcases test hl (hd.trans (Nat.gcd_dvd_right x m)) with e|u
      · exact e
      exact (hx.mp rx _ u (hd.trans (Nat.gcd_dvd_left x m))).elim
    · have some_hit := mt hx.mpr rx
      push Not at some_hit
      obtain ⟨p,ps,px⟩ := some_hit
      have hp := Nat.prime_of_mem_primeFactors (zs ps)
      obtain ⟨d,_,uniq⟩ := isPrimePow_iff_unique_prime_dvd.mp g
      have pd := uniq p ⟨hp,Nat.dvd_gcd px (side ps)⟩
      refine ⟨p,⟨hp,Nat.dvd_gcd px (into ps)⟩,?_⟩
      rintro l ⟨hl,hd⟩
      have lx := hd.trans (Nat.gcd_dvd_left x m)
      rcases test hl (hd.trans (Nat.gcd_dvd_right x m)) with e|s
      · exact (rx (e ▸ lx)).elim
      exact (uniq l ⟨hl,Nat.dvd_gcd lx (side s)⟩).trans pd.symm
  · by_contra no
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd no
    have py := hd.trans (Nat.gcd_dvd_left y m)
    rcases test hp (hd.trans (Nat.gcd_dvd_right y m)) with e|s
    · exact hy (e ▸ py)
    · have d := Nat.dvd_gcd py (side s)
      rw [c] at d
      exact hp.not_dvd_one d

private theorem extend (h : H2) {S : Finset ℕ} {p q r : ℕ}
    (card : 3 ≤ S.card) (pr : ∀ s ∈ S, Nat.Prime s)
    (ps : p ∈ S) (qs : q ∈ S) (pq : p < q) (qr : q < r)
    (hr : r.Prime) (nr : r ∉ S) (hi : ∀ s ∈ S, s ≠ p → s ≠ q → r < s)
    (L : ℕ) (δ : ℝ) (pos : 0 < δ)
    (vis : ∀ z : ℕ, 0 < z → S ⊂ z.primeFactors →
      (∀ t ∈ z.primeFactors \ S, L < t) →
      (∑ t ∈ z.primeFactors \ S, (1:ℝ)/t) ≤ δ →
      ∃ n : ℕ, 1 ≤ n ∧ a n = z)
    (m : ℕ) (hm : 0 < m) (eq : m.primeFactors = insert r S) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  obtain ⟨k,hk,zs,_,hy,hx⟩ := h S p q r card pr ps qs pq qr hr nr hi L δ pos vis m
  have g := contact hm hr eq zs hy hx (gap_gcd k) (step_coprime (k+1))
  obtain ⟨i,_,e⟩ := smaller_seen k m hk g.1 g.2
  exact ⟨i+1,by omega,e⟩


private theorem reserve {R Z W : Finset ℕ} {r : ℕ} {δ : ℝ}
    (rR : r ∈ R) (RZ : R ⊆ Z)
    (tall : ∀ s ∈ Z \ R, R.sup id < s)
    (small : (∑ s ∈ Z \ R, (1:ℝ)/s) ≤ δ/2)
    (large : ∀ s ∈ W \ Z.erase r, Z.sup id < s)
    (other : (∑ s ∈ W \ Z.erase r, (1:ℝ)/s) ≤ δ/2) :
    (∀ s ∈ W \ R.erase r, (R.erase r).sup id < s) ∧
    (∑ s ∈ W \ R.erase r, (1:ℝ)/s) ≤ δ := by
  have cut : W \ R.erase r ⊆ (Z \ R) ∪ (W \ Z.erase r) := by
    intro s hs
    obtain ⟨sw,sn⟩ := mem_sdiff.mp hs
    by_cases sz : s ∈ Z.erase r
    · obtain ⟨ne,z⟩ := mem_erase.mp sz
      exact mem_union_left _ (mem_sdiff.mpr ⟨z,fun u => sn (mem_erase.mpr ⟨ne,u⟩)⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨sw,sz⟩)
  have sep : Disjoint (Z \ R) (W \ Z.erase r) := by
    apply disjoint_left.mpr
    intro s hs hw
    obtain ⟨sz,sn⟩ := mem_sdiff.mp hs
    have ne : s ≠ r := fun e => sn (e.symm ▸ rR)
    exact (mem_sdiff.mp hw).2 (mem_erase.mpr ⟨ne,sz⟩)
  constructor
  · intro s hs
    have sub : (R.erase r).sup id ≤ R.sup id := sup_mono (erase_subset _ _)
    apply sub.trans_lt
    rcases mem_union.mp (cut hs) with a|b
    · exact tall s a
    exact (sup_mono RZ).trans_lt (large s b)
  · refine (sum_le_sum_of_subset_of_nonneg cut (by intros; positivity)).trans ?_
    rw [sum_union sep]
    linarith only [small,other]

/-- The core can always absorb a sufficiently sparse extra set.
The number of primes in the extra set is unbounded at every stage. -/
private theorem advance (h1 : H1) (h2 : H2) {p q : ℕ} (pq : p < q)
    (R : Finset ℕ) (ps : p ∈ R) (qs : q ∈ R)
    (pr : ∀ s ∈ R, Nat.Prime s) (low : ∀ s ∈ R, s ≠ p → s ≠ q → q < s) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m : ℕ, 0 < m → 4 ≤ m.primeFactors.card →
      R ⊆ m.primeFactors →
      (∀ s ∈ m.primeFactors \ R, R.sup id < s) →
      (∑ s ∈ m.primeFactors \ R, (1:ℝ)/s) ≤ ε →
      ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases ne : ((R.erase p).erase q).Nonempty
    · let r := ((R.erase p).erase q).min' ne
      have mem : r ∈ (R.erase p).erase q := min'_mem _ _
      obtain ⟨rq,rp0⟩ := mem_erase.mp mem
      obtain ⟨rp,rr⟩ := mem_erase.mp rp0
      have qr := low _ rr rp rq
      have ls : R.erase r ⊆ R := erase_subset _ _
      have pm : p ∈ R.erase r := mem_erase.mpr ⟨rp.symm,ps⟩
      have qm : q ∈ R.erase r := mem_erase.mpr ⟨rq.symm,qs⟩
      obtain ⟨δ,pos,charge⟩ := ih (R.erase r) (erase_ssubset rr) pm qm
        (fun i hi => pr i (ls hi)) (fun i hi => low i (ls hi))
      refine ⟨δ/2,by positivity,?_⟩
      intro m hm card sub extra fee
      let Z := m.primeFactors
      let S := Z.erase r
      have rz : r ∈ Z := sub rr
      have sz : S ⊆ Z := erase_subset _ _
      have core : R.erase r ⊆ S := by
        intro s hs
        exact mem_erase.mpr ⟨(mem_erase.mp hs).1,sub (ls hs)⟩
      have enough : 3 ≤ S.card := by
        have eq : S.card = m.primeFactors.card - 1 := card_erase_of_mem rz
        omega
      have late : ∀ i ∈ S, i ≠ p → i ≠ q → r < i := by
        intro i hi ip iq
        by_cases h : i ∈ R
        · have ir := (mem_erase.mp hi).1
          have in0 : i ∈ (R.erase p).erase q := mem_erase.mpr ⟨iq,mem_erase.mpr ⟨ip,h⟩⟩
          exact lt_of_le_of_ne (min'_le _ _ in0) ir.symm
        exact (le_sup (f:=id) rr).trans_lt (extra i (mem_sdiff.mpr ⟨sz hi,h⟩))
      refine extend h2 enough (fun i hi => Nat.prime_of_mem_primeFactors (sz hi))
        (core pm) (core qm) pq qr (pr _ rr) (notMem_erase _ _) late
        (Z.sup id) (δ/2) (by positivity) ?_ m hm (insert_erase rz).symm
      intro w hw sw tall light
      obtain ⟨hi,small⟩ := reserve rr sub extra fee tall light
      have cw : 4 ≤ w.primeFactors.card := by
        have strict := card_lt_card sw
        omega
      exact charge _ hw cw (core.trans sw.1) hi small
    · obtain ⟨B,b,all⟩ := h1 p (pr p ps)
      have Bpos : 0 < (B:ℝ) := by exact_mod_cast b
      refine ⟨1/B,by positivity,?_⟩
      intro m hm _ sub _ fee
      have same : (m.primeFactors.erase p).erase q = m.primeFactors \ R := by
        ext i
        simp only [mem_erase,mem_sdiff]
        constructor
        · rintro ⟨iq,ip,im⟩
          exact ⟨im,fun h => ne ⟨i,mem_erase.mpr ⟨iq,mem_erase.mpr ⟨ip,h⟩⟩⟩⟩
        · rintro ⟨im,h⟩
          exact ⟨fun e => h (e.symm ▸ qs),fun e => h (e.symm ▸ ps),im⟩
      rw [← same,le_div_iff₀ Bpos,mul_comm] at fee
      obtain ⟨n,hn,_,eq⟩ := all q (pr q qs) pq m hm
        (Nat.dvd_of_mem_primeFactors (sub ps)) fee
      exact ⟨n,hn,eq⟩

theorem main : H1 → H2 → OMA.R_oeis_a256224_R2.H2 := by
  intro h1 h2 m hm hc
  let S := m.primeFactors
  have hS : 4 ≤ S.card := hc
  let p := S.min' (card_pos.mp (by omega))
  have ps : p ∈ S := min'_mem _ _
  let T := S.erase p
  have ct : T.card = S.card - 1 := card_erase_of_mem ps
  let q := T.min' (card_pos.mp (by omega))
  have qt : q ∈ T := min'_mem _ _
  have pq : p < q := lt_of_le_of_ne (S.min'_le q (mem_of_mem_erase qt))
    (Ne.symm (mem_erase.mp qt).1)
  have low : ∀ i ∈ S, i ≠ p → i ≠ q → q < i := by
    intro i hi ip iq
    exact lt_of_le_of_ne (T.min'_le i (mem_erase.mpr ⟨ip,hi⟩)) iq.symm
  obtain ⟨ε,pos,all⟩ := advance h1 h2 pq S ps (mem_of_mem_erase qt)
    (fun _ h => Nat.prime_of_mem_primeFactors h) low
  exact all m hm hc (Subset.refl S) (by simp [S]) (by simpa [S] using pos.le)

end OMA.R_oeis_a256224_R2_H2_R2
