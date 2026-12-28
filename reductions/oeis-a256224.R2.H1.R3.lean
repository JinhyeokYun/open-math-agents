import OMAReductions.R_oeis_a256224_R2
import Mathlib

/-!
# A reciprocal threshold and a three-term inequality for A256224

For a putative missed triple p < q < r, freeze the ratio p/q+p/r < 2.
The threshold bounds the possible least primes of *all* missed triples
below that ratio. Choose the largest one. Two consecutive greedy rules
then make a certain local imbalance eventually nonpositive, contrary
to H2 for this maximal obstruction.

The list facts, support translation and ordering lemma are excerpted from
the reduction by @TheBeems, crediting @jh005479-sudo and @perturbedmuffin.
Source: https://github.com/lefttosolve2/open-math-agents/blob/e1b62f8f6e82e268ae4022e615d5e8766a0b9fe0/reductions/oeis-a256224.R2.H1.R1.lean
-/

namespace OMA.R_oeis_a256224_R2_H1_R3
open OMA.S_oeis_a256224

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f38022c6c237c63e73c0904b82354516aa0bb48/reductions/oeis-a256224.R2.lean#L32-L181 (via LTS Wiki)
-- Credit: @jh005479-sudo, with the list invariants adapted from @perturbedmuffin's R1.
private theorem greedy_facts :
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

theorem step_coprime (k : ℕ) : Nat.gcd (a (k + 2)) (a (k + 3)) = 1 :=
  greedy_facts.2.1 k

theorem greedy_bound (k m : ℕ) (_hm : 0 < m) (miss : ∀ i ≥ 1, a i ≠ m)
    (hgap : IsPrimePow (Nat.gcd (a (k + 2)) m)) (hcop : Nat.gcd (a (k + 3)) m = 1) :
    a (k + 4) ≤ m :=
  greedy_facts.2.2.1 k m (fun i _ => miss (i + 1) (by omega)) hgap hcop

theorem sequence_large (B : ℕ) : ∃ K : ℕ, ∀ n ≥ K, B < a (n + 1) :=
  greedy_facts.2.2.2.1 B

theorem term_pos (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = i + 1 := ⟨n - 1, by omega⟩
  exact greedy_facts.2.2.2.2 i

/-- Translate the two support conditions into the gcd tests of the greedy rule. -/
theorem factor_rule {x y m : ℕ} (_hx : 0 < x) (hy : 0 < y) (hm : 0 < m)
    (p : ℕ) (hp : p.Prime) (hpx : p ∣ x) (hpm : p ∣ m)
    (huniq : ∀ l : ℕ, l.Prime → l ∣ x → l ∣ m → l = p)
    (hdisj : ∀ l : ℕ, l.Prime → l ∣ m → ¬ l ∣ y) :
    IsPrimePow (Nat.gcd x m) ∧ Nat.gcd y m = 1 := by
  constructor
  · refine isPrimePow_iff_unique_prime_dvd.mpr ⟨p, ⟨hp, Nat.dvd_gcd hpx hpm⟩, ?_⟩
    rintro l ⟨hl, hld⟩
    exact huniq l hl (hld.trans (Nat.gcd_dvd_left x m)) (hld.trans (Nat.gcd_dvd_right x m))
  · change y.Coprime m
    apply (Nat.disjoint_primeFactors hy.ne' hm.ne').mp
    apply Finset.disjoint_left.mpr
    intro l hly hlm
    exact hdisj l (Nat.prime_of_mem_primeFactors hlm)
      (Nat.dvd_of_mem_primeFactors hlm) (Nat.dvd_of_mem_primeFactors hly)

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


open Finset

def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ P : ℕ, ∀ m p : ℕ, 0 < m → p ∈ m.primeFactors →
    (∀ q ∈ m.primeFactors, P ≤ q) →
    (p:ℝ) * (∑ q ∈ m.primeFactors.erase p, (1:ℝ)/q) ≤ 2-δ →
    ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- A residual three-position imbalance. The coefficient at a repeated p
is charged only when the middle term has q or r. The second charge on
mixed p-terms is used only on departure from the marked set. -/
def H2 : Prop :=
  ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → p < q → q < r →
    (∀ u v w : ℕ, u.Prime → v.Prime → w.Prime → p < u → u < v → v < w →
      (u:ℝ)*(1/v+1/w) ≤ (p:ℝ)*(1/q+1/r) →
      ∀ m : ℕ, 0 < m → m.primeFactors = {u,v,w} → ∃ n : ℕ, 1 ≤ n ∧ a n = m) →
    let A := fun t : ℕ => p ∣ t ∨ q ∣ t ∨ r ∣ t
    let D := fun t : ℕ => (p ∣ t ∧ (q ∣ t ∨ r ∣ t)) ∨ (q ∣ t ∧ r ∣ t)
    let f := fun i : ℕ =>
      let x := a (i+2)
      let y := a (i+3)
      let z := a (i+4)
      (if p ∣ x then (1:ℤ) else 0) + (if p ∣ y then 1 else 0) + (if p ∣ z then 1 else 0)
        - (if p ∣ x ∧ p ∣ z ∧ (q ∣ y ∨ r ∣ y) then 1 else 0)
        - (if A z then 1 else 0) - (if D y then 1 else 0)
        - (if p ∣ x ∧ (q ∣ x ∨ r ∣ x) ∧ ¬ A y then 1 else 0)
    ∀ C : ℤ, ∃ N : ℕ, C < ∑ i ∈ range N, f i

section LocalEstimates

private theorem pressure_step (p q r x y z : ℕ)
    (xy : p ∣ x → ¬p ∣ y) (yz : p ∣ y → ¬p ∣ z) :
    let A := fun t : ℕ => p ∣ t ∨ q ∣ t ∨ r ∣ t
    let D := fun t : ℕ => (p ∣ t ∧ (q ∣ t ∨ r ∣ t)) ∨ (q ∣ t ∧ r ∣ t)
    (A x → ¬A y → D x) → (A y → ¬A z → D y) →
      (if p ∣ x then (1:ℤ) else 0) + (if p ∣ y then 1 else 0) + (if p ∣ z then 1 else 0)
        - (if p ∣ x ∧ p ∣ z ∧ (q ∣ y ∨ r ∣ y) then 1 else 0)
        - (if A z then 1 else 0) - (if D y then 1 else 0)
        - (if p ∣ x ∧ (q ∣ x ∨ r ∣ x) ∧ ¬ A y then 1 else 0) ≤ 0 := by
  intro A D h₁ h₂
  by_cases b : A y
  · have h : (if p ∣ x then (1:ℤ) else 0) + (if p ∣ y then 1 else 0) +
        (if p ∣ z then 1 else 0) - (if p ∣ x ∧ p ∣ z ∧ (q ∣ y ∨ r ∣ y) then 1 else 0) ≤ 1 := by
      change p ∣ y ∨ q ∣ y ∨ r ∣ y at b
      split_ifs <;> omega
    have k : (1:ℤ) ≤ (if A z then 1 else 0) + (if D y then 1 else 0) := by
      split_ifs <;> omega
    have t : (0:ℤ) ≤ (if p ∣ x ∧ (q ∣ x ∨ r ∣ x) ∧ ¬ A y then 1 else 0) := by
      split <;> norm_num
    omega
  have v : ¬ p ∣ y := fun h => b (Or.inl h)
  have h : (if p ∣ x then (1:ℤ) else 0) ≤
      (if p ∣ x ∧ (q ∣ x ∨ r ∣ x) ∧ ¬A y then 1 else 0) := by
    by_cases u : p ∣ x
    · have a : D x := h₁ (.inl u) b
      change (p ∣ x ∧ (q ∣ x ∨ r ∣ x)) ∨ (q ∣ x ∧ r ∣ x) at a
      have o : q ∣ x ∨ r ∣ x := by tauto
      simp [u,o,b]
    simp [u]
  have k : (if p ∣ z then (1:ℤ) else 0) ≤ (if A z then 1 else 0) := by
    by_cases t : p ∣ z
    · simp [t,show A z from .inl t]
    simp [t]; split <;> omega
  rw [if_neg v]
  have u : (0:ℤ) ≤ (if p ∣ x ∧ p ∣ z ∧ (q ∣ y ∨ r ∣ y) then 1 else 0) := by
    split <;> norm_num
  have d : (0:ℤ) ≤ (if D y then 1 else 0) := by split <;> norm_num
  omega

private theorem mixed_exit {m p q r : ℕ} (hm : 0 < m)
    (hs : m.primeFactors = {p,q,r})
    (absent : ∀ i ≥ 1, a i ≠ m) {k : ℕ} (hi : m < a (k+4)) :
    let A := fun t : ℕ => p ∣ t ∨ q ∣ t ∨ r ∣ t
    let D := fun t : ℕ => (p ∣ t ∧ (q ∣ t ∨ r ∣ t)) ∨ (q ∣ t ∧ r ∣ t)
    A (a (k+2)) → ¬A (a (k+3)) → D (a (k+2)) := by
  intro A D h b
  by_contra d
  unfold A at h b
  unfold D at d
  have mem : ∀ s, s.Prime → s ∣ m → s=p ∨ s=q ∨ s=r := by
    intro s ps ds
    have u := Nat.mem_primeFactors.mpr ⟨ps,ds,hm.ne'⟩
    simpa only [hs,mem_insert,mem_singleton] using u
  have goal (u : ℕ) (hu : u=p ∨ u=q ∨ u=r) (du : u ∣ a (k+2))
      (same : ∀ s : ℕ, s=p ∨ s=q ∨ s=r → s ∣ a (k+2) → s=u) : False := by
    have um : u ∈ m.primeFactors := by simpa only [hs,mem_insert,mem_singleton] using hu
    obtain ⟨g,c⟩ := factor_rule (term_pos (k+2) (by omega)) (term_pos (k+3) (by omega))
      hm u (Nat.prime_of_mem_primeFactors um) du (Nat.dvd_of_mem_primeFactors um)
      (fun s ps ds es => same s (mem s ps es) ds)
      (by
        intro s ps ds es
        rcases mem s ps ds with rfl|rfl|rfl <;> tauto)
    exact hi.not_ge (greedy_bound k m hm absent g c)
  rcases h with u|u|u
  · apply goal p (.inl rfl) u
    rintro s (rfl|rfl|rfl) t <;> tauto
  · apply goal q (.inr (.inl rfl)) u
    rintro s (rfl|rfl|rfl) t <;> tauto
  · apply goal r (.inr (.inr rfl)) u
    rintro s (rfl|rfl|rfl) t <;> tauto

private theorem bounded {f : ℕ → ℤ} {K : ℕ} (h : ∀ i ≥ K, f i ≤ 0) :
    ∃ C : ℤ, ∀ N, ∑ i ∈ range N, f i ≤ C := by
  let g (n : ℕ) := ∑ i ∈ range n, f i
  obtain ⟨m,_,top⟩ := exists_max_image (range (K+1)) g (nonempty_range_iff.mpr (by omega))
  refine ⟨g m,fun n => ?_⟩
  by_cases t : n ≤ K
  · exact top n (mem_range.mpr (by omega))
  have u : K ≤ n := by omega
  clear t
  induction n,u using Nat.le_induction with
  | base => exact top K (mem_range.mpr (by omega))
  | succ n u ih =>
    rw [sum_range_succ]
    exact (add_le_of_nonpos_right (h n u)).trans ih

private theorem pressure_cover (step : H2) {m p q r : ℕ}
    (hm : 0 < m) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p < q) (qr : q < r)
    (hs : m.primeFactors = {p,q,r})
    (upp : ∀ u v w : ℕ, u.Prime → v.Prime → w.Prime → p < u → u < v → v < w →
      (u:ℝ)*(1/v+1/w) ≤ (p:ℝ)*(1/q+1/r) →
      ∀ n : ℕ, 0 < n → n.primeFactors = {u,v,w} → ∃ j : ℕ, 1 ≤ j ∧ a j = n) :
    ∃ i, 1 ≤ i ∧ a i = m := by
  by_contra! absent
  obtain ⟨K,hK⟩ := sequence_large m
  have off (i : ℕ) (h : p ∣ a (i+2)) : ¬p ∣ a (i+3) :=
    fun d => hp.not_dvd_one ((step_coprime i) ▸ Nat.dvd_gcd h d)
  have high := step p q r hp hq hr pq qr upp
  let A := fun t : ℕ => p ∣ t ∨ q ∣ t ∨ r ∣ t
  let D := fun t : ℕ => (p ∣ t ∧ (q ∣ t ∨ r ∣ t)) ∨ (q ∣ t ∧ r ∣ t)
  let f := fun i : ℕ =>
    let x := a (i+2)
    let y := a (i+3)
    let z := a (i+4)
    (if p ∣ x then (1:ℤ) else 0) + (if p ∣ y then 1 else 0) + (if p ∣ z then 1 else 0)
      - (if p ∣ x ∧ p ∣ z ∧ (q ∣ y ∨ r ∣ y) then 1 else 0)
      - (if A z then 1 else 0) - (if D y then 1 else 0)
      - (if p ∣ x ∧ (q ∣ x ∨ r ∣ x) ∧ ¬ A y then 1 else 0)
  have weak : ∀ i ≥ K, f i ≤ 0 := by
    intro i hi
    exact pressure_step p q r (a (i+2)) (a (i+3)) (a (i+4)) (off i) (off (i+1))
      (mixed_exit hm hs absent (k:=i) (hK (i+3) (by omega)))
      (mixed_exit hm hs absent (k:=i+1) (hK (i+4) (by omega)))
  obtain ⟨C,b⟩ := bounded weak
  obtain ⟨N,gt⟩ := high C
  exact gt.not_ge (b N)

end LocalEstimates

theorem main : H1 → H2 → OMA.R_oeis_a256224_R2.H1 := by
  intro base step m hm sz
  obtain ⟨p,q,r,hp,hq,hr,pq,qr,hs⟩ := sort_three m sz
  let t := (p:ℝ)*(1/q+1/r)
  have small : t < 2 := by
    have u : (p:ℝ) < q := by exact_mod_cast pq
    have v : (p:ℝ) < r := by exact_mod_cast pq.trans qr
    have g := (div_lt_one (by exact_mod_cast hq.pos : 0 < (q:ℝ))).2 u
    have f := (div_lt_one (by exact_mod_cast hr.pos : 0 < (r:ℝ))).2 v
    unfold t
    rw [mul_add,mul_one_div,mul_one_div]
    linarith only [g,f]
  obtain ⟨P,hit⟩ := base (2-t) (sub_pos.mpr small)
  let bad := fun u : ℕ => ∃ v w n : ℕ, u.Prime ∧ v.Prime ∧ w.Prime ∧ u < v ∧ v < w ∧
    (u:ℝ)*(1/v+1/w) ≤ t ∧ 0 < n ∧ n.primeFactors = {u,v,w} ∧ ∀ i ≥ 1, a i ≠ n
  have below (u : ℕ) (h : bad u) : u < P := by
    by_contra! up
    obtain ⟨v,w,n,_,_,_,uv,vw,c,d,e,f⟩ := h
    have am : u ∈ n.primeFactors := e.symm ▸ mem_insert_self _ _
    have e₁ : ∀ l ∈ n.primeFactors, P ≤ l := by
      rw [e]
      intro l k
      simp only [mem_insert,mem_singleton] at k
      rcases k with rfl|rfl|rfl <;> omega
    have e₂ : (u:ℝ)*(∑ l ∈ n.primeFactors.erase u, (1:ℝ)/l) ≤ 2-(2-t) := by
      have out : u ∉ ({v,w} : Finset ℕ) := by simp [uv.ne,(uv.trans vw).ne]
      rw [e,erase_insert out,sum_insert (show v ∉ ({w} : Finset ℕ) by simp [vw.ne]),
        sum_singleton,sub_sub_cancel]
      exact c
    obtain ⟨i,g,x⟩ := hit n u d am e₁ e₂
    exact f i g x
  by_contra! abs
  classical
  have m0 : bad p := ⟨q,r,m,hp,hq,hr,pq,qr,le_rfl,hm,hs,abs⟩
  obtain ⟨u,h,top⟩ := exists_max_image ((range P).filter bad) id
    ⟨p,mem_filter.mpr ⟨mem_range.mpr (below p m0),m0⟩⟩
  obtain ⟨v,w,n,pu,pv,pw,uv,vw,c,d,e,f⟩ := (mem_filter.mp h).2
  suffices ∃ i, 1 ≤ i ∧ a i = n by
    obtain ⟨i,gi,eq⟩ := this
    exact f i gi eq
  apply pressure_cover step d pu pv pw uv vw e
  intro j l s a₁ a₂ a₃ uj jl ls b M hM hS
  by_contra! missing
  have m1 : bad j := ⟨l,s,M,a₁,a₂,a₃,jl,ls,b.trans c,hM,hS,missing⟩
  exact uj.not_ge (top j (mem_filter.mpr ⟨mem_range.mpr (below j m1),m1⟩))

end OMA.R_oeis_a256224_R2_H1_R3
