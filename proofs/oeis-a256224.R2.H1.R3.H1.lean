import OMAReductions.R_oeis_a256224_R2_H1_R3
import Mathlib

/-!
# A256224. Conditional pressure on simultaneous missed supports

Sequence from https://oeis.org/A256224, formalized by @max-otc.
Original list invariants by @perturbedmuffin and @jh005479-sudo.
The prefix controls and finite mask comparisons through fit_insert
are reused from our earlier proof in PR 384497. See @vavo's notes
3164128 and 3164129 for prefix demands and @TheBeems for the
support criterion in R2.H1.R1.

The new argument in namespace Crowd takes a common limiting average
of finite windows without independence assumptions. Conditional on
meeting each missed support in a fixed disjoint family, the relative
exit mass is at most their total reciprocal weight. Inserting each
distinguished prime while holding the other support events gives
positive joint mass and large conditional frequencies. The sum of
their three-position counts can exceed the family size by at most
one in total, by the exact gcd rule. This forces a finite set meeting
all missed supports with normalized reciprocal weight bounded strictly
below three, with unrestricted exponents and number of prime factors.

Source: https://github.com/lefttosolve2/open-math-agents/blob/e1b62f8f6e82e268ae4022e615d5e8766a0b9fe0/reductions/oeis-a256224.R2.lean
Source: https://github.com/lefttosolve2/open-math-agents/blob/e1b62f8f6e82e268ae4022e615d5e8766a0b9fe0/reductions/oeis-a256224.R2.H1.R1.lean
Source: https://github.com/lefttosolve2/open-math-agents/blob/55666ca6bd9e34d5793741bc33662620a6510ab2/proofs/oeis-a256224.R2.H1.R2.H1.lean
Source: https://github.com/lefttosolve2/open-math-agents/blob/722bf5cbcaff063631e4fed5147d4f76eef9a14d/proofs/oeis-a256224.R2.H2.R2.H1.lean
-/

namespace PrimeStream
open OMA.S_oeis_a256224
noncomputable section

theorem adm_nonempty (L : List ℕ) (hy : 2 ≤ L.getD 1 0)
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

theorem f_succ (k : ℕ) : f (k + 1) =
    sInf {m : ℕ | m ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) m) ∧
      Nat.gcd ((f k).getD 0 0) m = 1} :: f k := rfl

theorem inv (k : ℕ) : (f k).Nodup ∧ (∀ z ∈ f k, 1 ≤ z) ∧ 1 ∈ f k ∧ (f k).length = k + 3 ∧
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

def v (i : ℕ) : ℕ := match i with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | k+3 => (f (k+1)).headD 0

def rule (x y m : ℕ) : Prop := IsPrimePow (Nat.gcd x m) ∧ y.Coprime m

def unused (n m : ℕ) : Prop := ∀ i < n, v i ≠ m

theorem history (k : ℕ) : (f k).reverse=(List.range (k+3)).map v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [f_succ,List.reverse_cons,ih,show k+1+3=(k+3)+1 by omega,(List.range_succ : List.range (k+3+1) = _),List.map_append]
    rfl

theorem original (i : ℕ) : a (i+1)=v i := by
  unfold a
  rw [history,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp;omega)]
  simp

theorem earlier (k m : ℕ) : m ∉ f k ↔ unused (k+3) m := by
  have eq : m ∈ f k ↔ ∃ i < k+3,v i=m := by
    rw [←List.mem_reverse,history,List.mem_map];simp only [List.mem_range]
  unfold unused
  rw [eq];push Not;rfl

theorem shape (k : ℕ) : ∃ l,f k=v (k+2)::v (k+1)::l := by
  induction k with
  | zero => exact ⟨[1],rfl⟩
  | succ k ih =>
    obtain ⟨l,hl⟩:=ih
    exact ⟨v (k+1)::l,by change v (k+3)::f k = v (k+3)::v (k+2)::v (k+1)::l;rw [hl]⟩

theorem greedy (k : ℕ) : (rule (v (k+1)) (v (k+2)) (v (k+3)) ∧ unused (k+3) (v (k+3))) ∧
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

theorem positive (i : ℕ) : 0<v i := by
  have h : v i ∈ f i := by rw [←List.mem_reverse,history,List.mem_map];exact ⟨i,List.mem_range.mpr (by omega),rfl⟩
  exact (inv i).2.1 _ h

theorem adjacent (i : ℕ) : (v i).Coprime (v (i+1)) := by
  rcases i with _|i
  · decide
  rcases i with _|i
  · decide
  exact (greedy i).1.1.2

theorem v_inj : Function.Injective v := by
  intro i j h
  let k:=max i j
  have nd := List.nodup_reverse.mpr (inv k).1
  rw [history,List.nodup_map_iff_inj_on List.nodup_range] at nd
  exact nd i (List.mem_range.mpr (by dsimp [k];omega)) j (List.mem_range.mpr (by dsimp [k];omega)) h

theorem multiple_rule {r x y z : ℕ} (hr : r.Prime) (hd : r ∣ x)
    (xy : x.Coprime y) (zx : z.Coprime x) (zy : z.Coprime y) : rule x y (z*r) := by
  refine ⟨?_,zy.symm.mul_right ((xy.coprime_dvd_left hd).symm)⟩
  rw [Nat.gcd_comm,Nat.gcd_mul_of_coprime_of_dvd zx hd];exact hr.isPrimePow

theorem common (k : ℕ) : ∃ r : ℕ,r.Prime ∧ r ∣ v (k+1) ∧ r ∣ v (k+3) :=
  Nat.Prime.not_coprime_iff_dvd.mp (greedy k).1.1.1.ne_one

end
end PrimeStream

namespace PrimeStream
open Finset OMA.S_oeis_a256224
noncomputable section

def scarce (N K : ℕ) : Finset ℕ :=
  (range N).filter fun j => K < v j

def touches (F : Finset ℕ) (N : ℕ) : Finset ℕ :=
  F.biUnion fun q => (range N).filter fun j => q ∣ v j

def waiting (p N : ℕ) : Finset ℕ :=
  (range N).filter fun i => p ∣ v (i+1)

def near (F : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (range N).filter fun i => i+1 ∈ touches F (N+3) ∨ i+2 ∈ touches F (N+3)

theorem touches_bound (F : Finset ℕ) (N K : ℕ) :
    (touches F N).card ≤ (scarce N K).card + ∑ q ∈ F, K / q := by
  let piece (q : ℕ) := (range N).filter fun j => v j ≤ K ∧ q ∣ v j
  have card (q : ℕ) : (piece q).card ≤ K / q := by
    rw [← Nat.card_multiples']
    apply card_le_card_of_injOn v _ v_inj.injOn
    intro i hi
    obtain ⟨_, h, e⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), (positive i).ne', e⟩
  have sub : touches F N ⊆ scarce N K ∪ F.biUnion piece := by
    intro i hi
    obtain ⟨q,hq,hj⟩ := mem_biUnion.mp hi
    obtain ⟨hN,d⟩ := mem_filter.mp hj
    rcases lt_or_ge K (v i) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hN,h⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hN,h,d⟩⟩)
  exact (card_le_card sub).trans <| (card_union_le _ _).trans <|
    Nat.add_le_add_left ((card_biUnion_le).trans (sum_le_sum fun q _ => card q)) _

theorem near_bound (F : Finset ℕ) (N : ℕ) :
    (near F N).card ≤ 2*(touches F (N+3)).card := by
  let A (d : ℕ) := (range N).filter fun i => i+d ∈ touches F (N+3)
  have b (d : ℕ) : (A d).card ≤ (touches F (N+3)).card := by
    apply card_le_card_of_injOn (fun i => i+d)
    · exact fun _ hi => (mem_filter.mp hi).2
    · exact fun _ _ _ _ h => Nat.add_right_cancel h
  have sub : near F N ⊆ A 1 ∪ A 2 := by
    intro i hi
    obtain ⟨hN,h|h⟩ := mem_filter.mp hi
    · exact mem_union_left _ (mem_filter.mpr ⟨hN,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hN,h⟩)
  rw [two_mul]
  exact (card_le_card sub).trans <| (card_union_le _ _).trans (Nat.add_le_add (b _) (b _))

theorem free_choice {m p x y : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hpm : p ∣ m) (hpx : p ∣ x) (hxy : x.Coprime y)
    (ht : ∀ q ∈ m.primeFactors.erase p, ¬ q ∣ x ∧ ¬ q ∣ y) :
    rule x y m := by
  refine ⟨isPrimePow_iff_unique_prime_dvd.mpr ⟨p,⟨hp, Nat.dvd_gcd hpx hpm⟩,?_⟩,?_⟩
  · rintro q ⟨hq,hd⟩
    by_contra hn
    have d := hd.trans (Nat.gcd_dvd_right x m)
    exact (ht q (mem_erase.mpr ⟨hn, Nat.mem_primeFactors.mpr ⟨hq,d,hm.ne'⟩⟩)).1
      (hd.trans (Nat.gcd_dvd_left x m))
  · by_contra h
    obtain ⟨q,hq,hqy,hqm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    by_cases hn : q = p
    · subst q
      have dvd := Nat.dvd_gcd hpx hqy
      rw [hxy] at dvd
      exact hp.not_dvd_one dvd
    exact (ht q (mem_erase.mpr ⟨hn, Nat.mem_primeFactors.mpr ⟨hq,hqm,hm.ne'⟩⟩)).2 hqy

/-- A common prefix must either have met m or have lost enough positions to the
other divisors of m, counted once across all the prime divisors. -/
theorem scarcity {N p m : ℕ} (hm : 0 < m) (hp : p.Prime) (hpm : p ∣ m)
    (miss : unused (N+3) m) :
    (waiting p N).card ≤ m + 2*(touches (m.primeFactors.erase p) (N+3)).card := by
  let T := m.primeFactors.erase p
  let G := waiting p N \ near T N
  have small : G.card ≤ m := by
    rw [← card_range m]
    apply card_le_card_of_injOn (fun i => v (i+3))
    · intro i hi
      obtain ⟨hw,he⟩ := mem_sdiff.mp hi
      obtain ⟨hin,hpx⟩ := mem_filter.mp hw
      have hlt := mem_range.mp hin
      have clean : ∀ q ∈ T, ¬ q ∣ v (i+1) ∧ ¬ q ∣ v (i+2) := by
        intro q hq
        constructor
        · intro d
          exact he (mem_filter.mpr ⟨hin, Or.inl (mem_biUnion.mpr
            ⟨q,hq,mem_filter.mpr ⟨mem_range.mpr (by omega),d⟩⟩)⟩)
        · intro d
          exact he (mem_filter.mpr ⟨hin, Or.inr (mem_biUnion.mpr
            ⟨q,hq,mem_filter.mpr ⟨mem_range.mpr (by omega),d⟩⟩)⟩)
      have choice := free_choice hm hp hpm hpx (adjacent _) clean
      have upper := (greedy i).2 m choice (fun j hj => miss j (by omega))
      exact mem_range.mpr (lt_of_le_of_ne upper (miss _ (by omega)))
    · exact fun _ _ _ _ h => Nat.add_right_cancel (v_inj h)
  have sub : waiting p N ⊆ G ∪ near T N :=
    fun i hi => by
      by_cases he : i ∈ near T N
      · exact mem_union_right _ he
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,he⟩)
  exact (card_le_card sub).trans <| (card_union_le _ _).trans <|
    Nat.add_le_add small (near_bound _ _)

theorem finite_hit {m p N K : ℕ} (hm : 0 < m) (hp : p.Prime) (hpm : p ∣ m)
    (h : m + 2*((scarce (N+3) K).card + ∑ q ∈ m.primeFactors.erase p, K/q)
        < (waiting p N).card) :
    ∃ n, 1 ≤ n ∧ n ≤ N+3 ∧ a n = m := by
  by_contra! hn
  have miss : unused (N+3) m := by
    intro i hi
    rw [← original]
    exact hn _ (by omega) (by omega)
  exact (not_lt_of_ge ((scarcity hm hp hpm miss).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (touches_bound _ _ _)) _))) h

end
end PrimeStream

namespace PrimeStream
open Finset OMA.S_oeis_a256224
noncomputable section

def cost (p m : ℕ) : ℝ :=
  ∑ q ∈ m.primeFactors.erase p, (1:ℝ)/q

theorem quot_cost {p m : ℕ} (K : ℕ) :
    ((∑ q ∈ m.primeFactors.erase p, K/q : ℕ) : ℝ) ≤ K * cost p m := by
  rw [cost, mul_sum, Nat.cast_sum]
  apply sum_le_sum
  intro q hq
  have h0 := (Nat.mem_primeFactors.mp (mem_erase.mp hq).2).1.pos
  rw [← mul_div_assoc,mul_one]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < q)).mpr
  exact_mod_cast Nat.div_mul_le_self K q

/-- An explicit finite version of the linear coverage theorem under the
two counting inequalities. Only the single prefix of length N is tested. -/
theorem rate_hit {m p N A D : ℕ} (hm : 0 < m) (hp : p.Prime) (hpm : p ∣ m)
    (hd : 0 < D) (hmN : 4*D*m ≤ N)
    (wait : N ≤ D*(waiting p N).card)
    (tail : 8*D*(scarce (N+3) (A*N)).card ≤ N)
    (small : (8:ℝ)*D*A*cost p m ≤ 1) :
    ∃ n, 1 ≤ n ∧ n ≤ N+3 ∧ a n = m := by
  apply finite_hit (N := N) (K := A*N) hm hp hpm
  have totals : 8*D*(∑ q ∈ m.primeFactors.erase p, (A*N)/q) ≤ N := by
    have h := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α:=ℝ) N)
    have h' := mul_le_mul_of_nonneg_left (quot_cost (p:=p) (m:=m) (A*N))
      (by positivity : (0:ℝ) ≤ 8*D)
    rw [Nat.cast_mul] at h'
    have t : (8:ℝ)*D*((∑ q ∈ m.primeFactors.erase p, (A*N)/q : ℕ):ℝ) ≤ N := by
      linarith
    exact_mod_cast t
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (8*D))
  have hN : 0 < N := lt_of_lt_of_le (by positivity) hmN
  nlinarith

theorem linear_hit {p N₀ A D : ℕ} (hp : p.Prime) (hd : 0 < D)
    (wait : ∀ N ≥ N₀, N ≤ D*(waiting p N).card)
    (tail : ∀ N ≥ N₀, 8*D*(scarce (N+3) (A*N)).card ≤ N) :
    ∀ m : ℕ, 0 < m → p ∣ m → (8:ℝ)*D*A*cost p m ≤ 1 →
      ∃ n, 1 ≤ n ∧ n ≤ (N₀ + 4*D + 3)*m ∧ a n = m := by
  intro m hm hp' small
  let N := (N₀ + 4*D)*m
  have h₀ : N₀ ≤ N := by unfold N; nlinarith
  have hmN : 4*D*m ≤ N := Nat.mul_le_mul_right m (Nat.le_add_left _ _)
  obtain ⟨n,hn,nN,e⟩ := rate_hit hm hp hp' hd hmN (wait N h₀) (tail N h₀) small
  exact ⟨n,hn,nN.trans (by unfold N; nlinarith),e⟩

end
end PrimeStream

/-! A scale-free overlap estimate for A256224. -/
namespace PrimeStream.Packing
open Finset
noncomputable section

/-- Count pairs of demands at a prefix value, allowing repeated demand
sets. The ambient prefix may have values carrying no demands at all. -/
theorem overlap {ι α : Type*} [DecidableEq α] (P : Finset α)
    (R : Finset ι) (E : ι → Finset α) (sub : ∀ r ∈ R, E r ⊆ P) :
    (∑ r ∈ R, ((E r).card : ℝ)) ^ 2 ≤
      (P.card : ℝ) * ∑ r ∈ R, ∑ q ∈ R, ((E r ∩ E q).card : ℝ) := by
  let f (x : α) (r : ι) : ℝ := if x ∈ E r then 1 else 0
  have total : (∑ r ∈ R, ((E r).card : ℝ)) =
      ∑ x ∈ P, ∑ r ∈ R, f x r := by
    rw [sum_comm (s := P)]
    apply sum_congr rfl
    intro r hr
    have eq : P.filter (fun x => x ∈ E r) = E r := by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp fun h => sub r hr h)
    unfold f
    rw [← sum_filter, eq]
    simp
  have second : (∑ r ∈ R, ∑ q ∈ R, ((E r ∩ E q).card : ℝ)) =
      ∑ x ∈ P, (∑ r ∈ R, f x r)^2 := by
    simp_rw [sq, sum_mul_sum]
    rw [sum_comm (s := P)]
    apply sum_congr rfl
    intro r hr
    rw [sum_comm (s := P)]
    apply sum_congr rfl
    intro q hq
    have eq : P.filter (fun x => x ∈ E r ∩ E q) = E r ∩ E q := by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp fun h => sub r hr (mem_inter.mp h).1)
    have both (x : α) : f x r * f x q =
        if x ∈ E r ∩ E q then (1:ℝ) else 0 := by
      by_cases xr : x ∈ E r <;> simp [f, xr]
    simp_rw [both]
    rw [← sum_filter, eq]
    simp
  rw [total, second]
  exact sq_sum_le_card_mul_sum_sq

/-- A set of distinct positive integers, all divisible by q, and at most
T/2 has at most T/(2q) elements. -/
lemma sparse {S : Finset ℕ} {q T : ℕ} (hq : 0 < q)
    (bound : ∀ x ∈ S, 0 < x ∧ q ∣ x ∧ 2*x ≤ T) :
    2 * q * S.card ≤ T := by
  have h : S.card ≤ (Ioc 0 (T/(2*q))).card := by
    apply card_le_card_of_injOn (fun x => x/q)
    · intro x hx
      obtain ⟨pos,d,m⟩ := bound x hx
      have e := Nat.mul_div_cancel' d
      apply mem_Ioc.mpr
      constructor
      · by_contra! he
        rw [Nat.eq_zero_of_le_zero he,mul_zero] at e
        omega
      · rw [Nat.le_div_iff_mul_le (by omega : 0 < 2*q)]
        calc
          x/q*(2*q) = 2 * (q*(x/q)) := by ring
          _ ≤ T := by rwa [e]
    · intro x hx y hy h
      have d := (bound x hx).2.1
      have e := (bound y hy).2.1
      change x/q = y/q at h
      exact (Nat.mul_div_cancel' d).symm.trans ((congrArg (q*·) h).trans (Nat.mul_div_cancel' e))
  rw [Nat.card_Ioc, Nat.sub_zero, Nat.le_div_iff_mul_le (by omega : 0 < 2*q)] at h
  rwa [mul_comm]

def Demand (E : ℕ → Finset ℕ) (T : ℕ → ℕ) (P : Finset ℕ) (j r : ℕ) : Prop :=
  r.Prime ∧ E r ⊆ P ∧ T r ≤ 2*j*(E r).card ∧
    ∀ x ∈ E r, 0 < x ∧ r ∣ x ∧ 2*x ≤ r*T r

lemma second_bound {R P : Finset ℕ} {E : ℕ → Finset ℕ} {T : ℕ → ℕ} {j : ℕ}
    (hs : (∑ r ∈ R, 1/(r:ℝ)) ≤ 3/2)
    (h : ∀ r ∈ R, Demand E T P j r) (r : ℕ) (hr : r ∈ R) :
    (∑ q ∈ R, ((E r ∩ E q).card : ℝ)) ≤ 5/4 * T r := by
  obtain ⟨pr,_,_,er⟩ := h r hr
  calc
    _ ≤ ∑ q ∈ R, ((if q = r then (T r:ℝ)/2 else 0) +
          (T r:ℝ)/2 * (1/(q:ℝ))) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨pq,_,_,eq⟩ := h q hq
      split_ifs with e
      · subst q
        rw [inter_self]
        have u : 2 * (E r).card ≤ T r := by
          apply le_of_mul_le_mul_left _ pr.pos
          calc
            _ = 2*r*(E r).card := by ring
            _ ≤ r*T r := sparse pr.pos er
        have : 2 * ((E r).card:ℝ) ≤ T r := by exact_mod_cast u
        exact le_add_of_le_of_nonneg (by linarith) (by positivity)
      · have u : 2*q*(E r ∩ E q).card ≤ T r := by
          apply le_of_mul_le_mul_left _ pr.pos
          calc
            _ = 2*(r*q)*(E r ∩ E q).card := by ring
            _ ≤ r*T r := by
              apply sparse (Nat.mul_pos pr.pos pq.pos)
              intro x hx
              obtain ⟨hx1,hx2⟩ := mem_inter.mp hx
              obtain ⟨pos,rd,le⟩ := er x hx1
              exact ⟨pos, ((Nat.coprime_primes pr pq).mpr (Ne.symm e)).mul_dvd_of_dvd_of_dvd
                rd (eq x hx2).2.1, le⟩
        have ub : 2*(q:ℝ)*((E r ∩ E q).card:ℝ) ≤ T r := by exact_mod_cast u
        have po : 0 < (q:ℝ) := by exact_mod_cast pq.pos
        rw [zero_add, ← mul_div_assoc, mul_one, le_div_iff₀ po]
        linarith
    _ ≤ _ := by
      rw [sum_add_distrib, sum_ite_eq', if_pos hr, ← mul_sum]
      nlinarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (T r:ℝ)/2)]

/-- Total cofactor length of any retained selection. The linear size
of the bound is uniform even if many demands use the same values. -/
theorem mass_bound {R P : Finset ℕ} {E : ℕ → Finset ℕ} {T : ℕ → ℕ} {j : ℕ}
    (hs : (∑ r ∈ R, 1/(r:ℝ)) ≤ 3/2)
    (h : ∀ r ∈ R, Demand E T P j r) :
    (∑ r ∈ R, T r) ≤ 5*j^2*P.card := by
  let H : ℝ := ∑ r ∈ R, (T r:ℝ)
  let n : ℝ := ∑ r ∈ R, ((E r).card:ℝ)
  have fst : H ≤ 2 * (j:ℝ) * n := by
    unfold H n
    rw [mul_sum]
    apply sum_le_sum
    intro r hr
    exact_mod_cast (h r hr).2.2.1
  have snd : n^2 ≤ (P.card:ℝ) * (5/4*H) := by
    apply le_trans (overlap P R E (fun r hr => (h r hr).2.1))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold H
    rw [mul_sum]
    exact sum_le_sum (second_bound hs h)
  have main : H ≤ 5*(j:ℝ)^2*P.card := by
    by_cases pos : 0 < H
    · apply le_of_mul_le_mul_right _ pos
      calc
        H*H ≤ (2*j*n)^2 := by rw [← sq]; exact pow_le_pow_left₀ pos.le fst _
        _ = 4*(j:ℝ)^2*n^2 := by ring
        _ ≤ 4*(j:ℝ)^2*(P.card*(5/4*H)) := by gcongr
        _ = _ := by ring
    · exact (le_of_not_gt pos).trans (by positivity)
  unfold H at main
  exact_mod_cast main

end
end PrimeStream.Packing

namespace PrimeStream.Packing
open Finset
noncomputable section

/-- Take largest maxima until a reciprocal budget has been reached.
No distinctness assumption on the maxima is needed. -/
theorem select (S : Finset ℕ) (z : ℕ → ℕ)
    (prime : ∀ p ∈ S, p.Prime) (b : ℝ) (hb : 0 < b) :
    ∃ R ⊆ S, (∑ r ∈ R, 1/(r:ℝ)) ≤ b + 1/2 ∧
      ∀ p ∈ S, p ∉ R → b ≤ (∑ r ∈ R, 1/(r:ℝ)) ∧ ∀ r ∈ R, z p ≤ z r := by
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with e|ne
    · subst S
      refine ⟨∅, Subset.rfl, ?_, by simp⟩
      simpa only [sum_empty] using (by positivity : (0:ℝ) ≤ b + 1/2)
    obtain ⟨r,hr,top⟩ := S.exists_max_image z ne
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast (prime r hr).two_le
    have rx : 1/(r:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hr2
    by_cases u : b ≤ 1/(r:ℝ)
    · refine ⟨{r}, singleton_subset_iff.mpr hr, ?_, ?_⟩
      · rw [sum_singleton]
        linarith
      intro p hp _
      rw [sum_singleton]
      exact ⟨u,fun q hq => by rw [mem_singleton.mp hq]; exact top p hp⟩
    obtain ⟨R,hR,hcap,outside⟩ :=
      ih (S.erase r) (erase_ssubset hr) (fun p hp => prime p (mem_erase.mp hp).2)
        (b-1/r) (sub_pos.mpr (not_le.mp u))
    have out : r ∉ R := fun h => (mem_erase.mp (hR h)).1 rfl
    refine ⟨insert r R, insert_subset hr (hR.trans (erase_subset _ _)), ?_, ?_⟩
    · rw [sum_insert out]
      linarith
    intro p hp h
    have np : p ≠ r := fun e => h (mem_insert.mpr (Or.inl e))
    have nr : p ∉ R := fun he => h (mem_insert_of_mem he)
    obtain ⟨mass,lt⟩ := outside p (mem_erase.mpr ⟨np,hp⟩) nr
    rw [sum_insert out]
    refine ⟨by linarith,?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl|mem
    · exact top p hp
    · exact lt q mem

theorem select_cover {S P : Finset ℕ} {T : ℕ → ℕ}
    {E : ℕ → Finset ℕ} {j : ℕ}
    (h : ∀ r ∈ S, Demand E T P j r) :
    ∃ R ⊆ S, (∑ r ∈ R, T r) ≤ 5*j^2*P.card ∧
      ∀ p ∈ S, p ∉ R → p*T p ≤ ∑ r ∈ R, T r := by
  obtain ⟨R,sub,mass,omitted⟩ := select S (fun p => p*T p)
    (fun p hp => (h p hp).1) 1 one_pos
  refine ⟨R,sub,mass_bound (by linarith only [mass]) (fun r hr => h r (sub hr)),?_⟩
  intro p hp np
  obtain ⟨enough,larger⟩ := omitted p hp np
  have goal : ((p*T p:ℕ):ℝ) ≤ ∑ r ∈ R, (T r:ℝ) := by
    calc
      _ ≤ ((p*T p:ℕ):ℝ) * ∑ r ∈ R, 1/(r:ℝ) := le_mul_of_one_le_right (by positivity) enough
      _ ≤ _ := by
        rw [mul_sum]
        apply sum_le_sum
        intro r hr
        have rp : 0 < (r:ℝ) := by exact_mod_cast (h r (sub hr)).1.pos
        have ht : p*T p ≤ T r * r := by rw [mul_comm (T r)]; exact larger r hr
        rw [← mul_div_assoc, mul_one, div_le_iff₀ rp]
        exact_mod_cast ht
  exact_mod_cast goal

/-- Thin cofactor families at each retained prime and a thin set of
small outputs suffice. Only the attained maxima are tested. -/
theorem collapse {S P Z : Finset ℕ} {T : ℕ → ℕ}
    {E : ℕ → Finset ℕ} {j : ℕ} (d : ℝ) (hd : 0 ≤ d)
    (r : ℕ → ℕ)
    (h : ∀ q ∈ S, Demand E T P j q)
    (bound : ∀ z ∈ Z, r z ∈ S ∧ z ≤ r z * T (r z))
    (thin : ∀ q ∈ S, ((Z.filter (fun z => r z = q)).card:ℝ) ≤ d*T q)
    (low : ∀ q ∈ S, ((Z.filter (fun z => z ≤ q*T q)).card:ℝ) ≤ d*(q*T q)) :
    (Z.card:ℝ) ≤ 10*d*j^2*P.card := by
  obtain ⟨R,sub,small,omitted⟩ := select_cover h
  let H := ∑ q ∈ R, T q
  let outside := S \ R
  have fst : ((Z.filter fun z => r z ∈ R).card:ℝ) ≤ d*H := by
    rw [← sum_card_fiberwise_eq_card_filter Z R r, Nat.cast_sum]
    unfold H
    rw [Nat.cast_sum, mul_sum]
    exact sum_le_sum fun q hq => thin q (sub hq)
  have snd : ((Z.filter fun z => r z ∉ R).card:ℝ) ≤ d*H := by
    rcases eq_empty_or_nonempty outside with e|ne
    · have no : Z.filter (fun z => r z ∉ R) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro z hz
        obtain ⟨zi,zo⟩ := mem_filter.mp hz
        have xx : r z ∈ outside := mem_sdiff.mpr ⟨(bound z zi).1,zo⟩
        rw [e] at xx
        exact notMem_empty _ xx
      rw [no, card_empty, Nat.cast_zero]
      positivity
    obtain ⟨q,hq,cap⟩ := outside.exists_max_image (fun p => p*T p) ne
    obtain ⟨inc,exc⟩ := mem_sdiff.mp hq
    have aux : Z.filter (fun z => r z ∉ R) ⊆ Z.filter (fun z => z ≤ q*T q) := by
      intro z hz
      obtain ⟨zi,zo⟩ := mem_filter.mp hz
      obtain ⟨mem,le⟩ := bound z zi
      exact mem_filter.mpr ⟨zi,le.trans (cap (r z) (mem_sdiff.mpr ⟨mem,zo⟩))⟩
    apply le_trans (Nat.cast_le.mpr (card_le_card aux))
    apply le_trans (low q inc)
    apply mul_le_mul_of_nonneg_left _ hd
    exact_mod_cast omitted q inc exc
  have equality := card_filter_add_card_filter_not (s:=Z) (fun z => r z ∈ R)
  have Hle : (H:ℝ) ≤ 5*(j:ℝ)^2*P.card := by exact_mod_cast small
  calc
    _ = ((Z.filter fun z => r z ∈ R).card:ℝ) + ((Z.filter fun z => r z ∉ R).card:ℝ) := by
      exact_mod_cast equality.symm
    _ ≤ d*H+d*H := add_le_add fst snd
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left Hle hd]

end
end PrimeStream.Packing

/-! Apply the packing estimate to actual greedy choices.
BirthBase uses the original statement of @max-otc with the stream
invariants extracted from @jh005479-sudo, including @perturbedmuffin's
list argument. The output ordering, selected prime estimate and its
application here are new local work. -/

namespace PrimeStream.Packing
open Finset OMA.S_oeis_a256224
noncomputable section

def values (N : ℕ) : Finset ℕ := (range N).image v

def candidates (k t : ℕ) : Finset ℕ :=
  (Ioc 0 (t/2)).filter fun u => u.Coprime (v (k+1)) ∧ u.Coprime (v (k+2))

def asked (k t r : ℕ) : Finset ℕ := (candidates k t).image (· * r)

theorem demand_at {N j k t r : ℕ} (time : k+3 < N)
    (p : r.Prime) (fromX : r ∣ v (k+1)) (exactZ : v (k+3) = r*t)
    (volume : t ≤ 2*j*(candidates k t).card) :
    Demand (fun _ => asked k t r) (fun _ => t) (values N) j r := by
  refine ⟨p,?_,?_,?_⟩
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨mem,cx,cy⟩ := mem_filter.mp hu
    obtain ⟨pos,small⟩ := mem_Ioc.mp mem
    have lt : u*r < v (k+3) := by
      rw [exactZ,mul_comm r]
      exact Nat.mul_lt_mul_of_pos_right (by omega) p.pos
    have old : ¬unused (k+3) (u*r) :=
      fun h => (not_le_of_gt lt) ((greedy k).2 _ (multiple_rule p fromX (adjacent (k+1)) cx cy) h)
    unfold unused at old
    push Not at old
    obtain ⟨i,hi,eq⟩ := old
    exact mem_image.mpr ⟨i,mem_range.mpr (hi.trans time),eq⟩
  · have e : (asked k t r).card = (candidates k t).card := by
      apply card_image_iff.mpr
      intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_right p.pos h
    rw [e]; exact volume
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨pos,small⟩ := mem_Ioc.mp (mem_filter.mp hu).1
    refine ⟨Nat.mul_pos pos p.pos, dvd_mul_left _ _,?_⟩
    calc
      _ = r*(2*u) := by ring
      _ ≤ r*t := Nat.mul_le_mul_left _ (by omega)

/-- For a finite set of maxima, one common representative can be chosen
for each fiber. -/
theorem top_each (Z : Finset ℕ) (r : ℕ → ℕ) :
    ∃ x : ℕ → ℕ, ∀ q ∈ Z.image r, x q ∈ Z ∧ r (x q) = q ∧
      ∀ z ∈ Z, r z = q → z ≤ x q := by
  have h (q : ℕ) : ∃ y : ℕ, q ∈ Z.image r → y ∈ Z ∧ r y = q ∧
      ∀ z ∈ Z, r z = q → z ≤ y := by
    by_cases qi : q ∈ Z.image r
    · obtain ⟨z,m,e⟩ := mem_image.mp qi
      have ne : (Z.filter (fun t => r t = q)).Nonempty :=
        ⟨z,mem_filter.mpr ⟨m,e⟩⟩
      obtain ⟨y,my,top⟩ := exists_max_image _ id ne
      exact ⟨y,fun _ => ⟨(mem_filter.mp my).1,(mem_filter.mp my).2,
        fun t i rt => top t (mem_filter.mpr ⟨i,rt⟩)⟩⟩
    exact ⟨0,fun a => (qi a).elim⟩
  exact Classical.axiomOfChoice h

def Thin (d : ℝ) (L : ℕ) (B : ℕ → Prop) : Prop := by
  classical
  exact ∀ n ≥ L, (((Ioc 0 n).filter B).card:ℝ) ≤ d*n

open scoped Classical in
theorem thin_injective {Z : Finset ℕ} {L n : ℕ} {d : ℝ} {B : ℕ → Prop}
    (h : Thin d L B) (low : L ≤ n) (t : ℕ → ℕ) (inj : Set.InjOn t ↑Z)
    (bound : ∀ z ∈ Z, 0 < t z ∧ t z ≤ n ∧ B (t z)) :
    (Z.card:ℝ) ≤ d*n := by
  have e : Z.card ≤ ((Ioc 0 n).filter B).card := by
    apply card_le_card_of_injOn t _ inj
    intro z hz
    obtain ⟨a,b,c⟩ := bound z hz
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨a,b⟩,c⟩
  exact le_trans (Nat.cast_le.mpr e) (h n low)

end
end PrimeStream.Packing

namespace PrimeStream.Packing
open Finset OMA.S_oeis_a256224
noncomputable section

/-- A set of actual outputs in an arbitrary common prefix. At each output
one may choose the shared prime independently. Its cofactor and the
output itself may obey different sparsity tests at the same density. -/
theorem thin_outputs {N j L : ℕ} {d : ℝ} {B C : ℕ → Prop} {Z : Finset ℕ}
    (hd : 0 ≤ d) (thinB : Thin d L B) (thinC : Thin d L C)
    (witness : ∀ z ∈ Z, ∃ k r t : ℕ, k+3 < N ∧ z = v (k+3) ∧ r.Prime ∧ r ∣ v (k+1) ∧
      z = r*t ∧ L ≤ t ∧ B t ∧ C z ∧ t ≤ 2*j*(candidates k t).card) :
    (Z.card:ℝ) ≤ 10*d*j^2*N := by
  classical
  choose! k r t time value prime before e large good thin vol using witness
  let S := Z.image r
  obtain ⟨x,top⟩ := top_each Z r
  let T := fun q => t (x q)
  let E := fun q => asked (k (x q)) (T q) q
  have pos (z : ℕ) (hz : z ∈ Z) : 0 < z := by rw [value z hz]; exact positive _
  have dem (q : ℕ) (hq : q ∈ S) : Demand E T (values N) j q := by
    obtain ⟨hz,eq,_⟩ := top q hq
    have h := demand_at (time _ hz) (prime _ hz) (before _ hz)
      ((value _ hz).symm.trans (e _ hz)) (vol _ hz)
    rw [eq] at h
    exact h
  have cap (q : ℕ) (hq : q ∈ S) : x q = q*T q := by
    obtain ⟨hz,eq,_⟩ := top q hq
    exact (e _ hz).trans (congrArg (· * T q) eq)
  have big (q : ℕ) (hq : q ∈ S) : L ≤ T q := large _ (top q hq).1
  have bound (z : ℕ) (hz : z ∈ Z) : r z ∈ S ∧ z ≤ r z * T (r z) := by
    have i : r z ∈ S := mem_image_of_mem _ hz
    exact ⟨i,((top _ i).2.2 z hz rfl).trans_eq (cap _ i)⟩
  have card : (values N).card = N := by
    rw [values,card_image_of_injective _ v_inj,card_range]
  suffices h : (Z.card:ℝ) ≤ 10*d*j^2*(values N).card by rwa [card] at h
  apply collapse d hd r dem bound
  · intro q hq
    apply thin_injective thinB (big q hq) t
    · intro z hz w hw ht
      obtain ⟨zi,ze⟩ := mem_filter.mp hz
      obtain ⟨wi,we⟩ := mem_filter.mp hw
      change t z = t w at ht
      exact (e _ zi).trans ((congrArg₂ (· * ·) (ze.trans we.symm) ht).trans (e _ wi).symm)
    · intro z hz
      obtain ⟨zi,ze⟩ := mem_filter.mp hz
      have e1 : 0 < t z := Nat.pos_of_ne_zero fun he => by
        have it := e z zi
        rw [he,mul_zero] at it
        exact (pos z zi).ne' it
      refine ⟨e1,?_,good _ zi⟩
      apply le_of_mul_le_mul_left _ (dem q hq).1.pos
      have loc := (bound z zi).2
      rw [ze] at loc
      exact le_trans (le_of_eq (by rw [← ze]; exact (e _ zi).symm)) loc
  · intro q hq
    have po := (dem q hq).1.pos
    have lb : L ≤ q*T q := (big _ hq).trans (Nat.le_mul_of_pos_left _ po)
    have m : (Z.filter (fun z => z ≤ q*T q)).card ≤
        ((Ioc 0 (q*T q)).filter C).card := by
      classical
      apply card_le_card
      intro z hz
      obtain ⟨zi,le⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pos z zi,le⟩,thin z zi⟩
    rw [← Nat.cast_mul]
    exact (Nat.cast_le.mpr m).trans (thinC _ lb)

end
end PrimeStream.Packing

/-! Counting a simultaneous coprimality test with a square-root floor
error. The only use of primeness is the effect of deleting one prime. -/
namespace PrimeStream.Sieve
open Finset Real
noncomputable section

def clear (s : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ s, ¬p ∣ n

open scoped Classical in
def sift (s : Finset ℕ) (x : ℝ) : Finset ℕ :=
  (Ioc 0 ⌊x⌋₊).filter (clear s)

def density (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1-1/(p:ℝ))

def err (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1+1/√(p:ℝ))

def primes (s : Finset ℕ) : Prop := ∀ p ∈ s, Nat.Prime p

lemma density_pos {s : Finset ℕ} (h : primes s) : 0 < density s := by
  apply prod_pos
  intro p hp
  have gt : (1:ℝ) < p := by exact_mod_cast (h p hp).one_lt
  rw [sub_pos, div_lt_iff₀ (by linarith : (0:ℝ) < p), one_mul]
  exact gt

lemma density_le {s : Finset ℕ} (h : primes s) : density s ≤ 1 := by
  apply prod_le_one
  · intro p hp
    have ge : (1:ℝ) ≤ p := by exact_mod_cast (h p hp).one_le
    rw [sub_nonneg, div_le_iff₀ (by linarith : (0:ℝ) < p), one_mul]
    exact ge
  · intro p _
    exact sub_le_self _ (by positivity)

lemma mem_sift {s : Finset ℕ} {x : ℝ} (hx : 0 ≤ x) {n : ℕ} :
    n ∈ sift s x ↔ 0 < n ∧ (n:ℝ) ≤ x ∧ clear s n := by
  simp only [sift, mem_filter, mem_Ioc, Nat.le_floor_iff hx, and_assoc]

lemma discard {s : Finset ℕ} {p : ℕ} (hp : p.Prime) (out : p ∉ s) (h : primes s)
    {x : ℝ} (hx : 0 ≤ x) :
    (sift (insert p s) x).card + (sift s (x/p)).card = (sift s x).card := by
  classical
  have ppos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have Q : sift (insert p s) x = (sift s x).filter (fun n => ¬p ∣ n) := by
    ext n
    simp only [sift,mem_filter,clear,forall_mem_insert]
    tauto
  have R : (sift s (x/p)).image (· * p) = (sift s x).filter (fun n => p ∣ n) := by
    ext n
    constructor
    · intro hn
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
      obtain ⟨pa,small,ok⟩ := (mem_sift (by positivity : 0 ≤ x/p)).mp ha
      apply mem_filter.mpr
      refine ⟨(mem_sift hx).mpr ⟨Nat.mul_pos pa hp.pos,?_,?_⟩,dvd_mul_left _ _⟩
      · rw [Nat.cast_mul]
        exact (le_div_iff₀ ppos).mp small
      intro q hq e
      rcases (h q hq).dvd_mul.mp e with d|d
      · exact ok q hq d
      · have eq := (Nat.prime_dvd_prime_iff_eq (h q hq) hp).mp d
        exact out (eq ▸ hq)
    · intro hn
      obtain ⟨hz,div⟩ := mem_filter.mp hn
      obtain ⟨a,sm,free⟩ := (mem_sift hx).mp hz
      refine mem_image.mpr ⟨n/p,(mem_sift (by positivity : 0 ≤ x/p)).mpr ?_,Nat.div_mul_cancel div⟩
      refine ⟨?_,?_,?_⟩
      · exact Nat.div_pos (Nat.le_of_dvd a div) hp.pos
      · rw [le_div_iff₀ ppos,← Nat.cast_mul, Nat.div_mul_cancel div]
        exact sm
      intro q hq e
      exact free q hq (by simpa only [Nat.div_mul_cancel div] using dvd_mul_of_dvd_left e p)
  have same : (sift s (x/p)).card = ((sift s x).filter (fun n => p ∣ n)).card := by
    rw [← R,card_image_of_injective]
    exact fun _ _ he => Nat.eq_of_mul_eq_mul_right hp.pos he
  rw [Q,same,add_comm]
  exact card_filter_add_card_filter_not _

theorem discrepancy {s : Finset ℕ} (h : primes s) {x : ℝ} (hx : 0 ≤ x) :
    |((sift s x).card:ℝ) - x*density s| ≤ √x * err s := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have e : sift ∅ x = Ioc 0 ⌊x⌋₊ := by ext; simp [sift, clear]
    rw [e,Nat.card_Ioc,Nat.sub_zero]
    simp only [density,err,prod_empty,mul_one,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hx))]
    apply Real.le_sqrt_of_sq_le
    have H := Nat.floor_le hx
    have L := Nat.lt_floor_add_one x
    have h0 : 0 ≤ (⌊x⌋₊:ℝ) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr H) (show 0 ≤ 1 - (x-⌊x⌋₊) by linarith)]
  | insert p s out ih =>
    have hp := h p (mem_insert_self _ _)
    have hs : primes s := fun q hq => h q (mem_insert_of_mem hq)
    have eq : ((sift (insert p s) x).card:ℝ) + (sift s (x/p)).card = (sift s x).card :=
      by exact_mod_cast discard hp out hs hx
    have DP : density (insert p s) = (1-1/(p:ℝ))*density s := prod_insert out
    have ER : err (insert p s) = (1+1/√(p:ℝ))*err s := prod_insert out
    have I := ih hs hx
    have J := ih hs (by positivity : 0 ≤ x/p)
    have split : ((sift (insert p s) x).card:ℝ) - x*density (insert p s) =
        ((sift s x).card - x*density s) - ((sift s (x/p)).card - x/p*density s) := by
      rw [DP, ← eq]
      ring
    rw [split, ER]
    refine (abs_sub _ _).trans ((add_le_add I J).trans ?_)
    rw [Real.sqrt_div hx]
    exact le_of_eq (by ring)

end
end PrimeStream.Sieve

namespace PrimeStream.Sieve
open Finset Real Filter
noncomputable section

def thru (k : ℕ) := (k+1).primesBelow
lemma thru_prime (k : ℕ) : primes (thru k) := fun _ mem => Nat.prime_of_mem_primesBelow mem

lemma mem_thru {p k : ℕ} : p ∈ thru k ↔ p ≤ k ∧ Nat.Prime p := by
  simpa only [thru, Nat.lt_succ_iff] using (Nat.mem_primesBelow (n:=p) (k:=k+1))

lemma thru_card (k : ℕ) : (thru k).card = Nat.primeCounting k :=
  Nat.primesBelow_card_eq_primeCounting' _

theorem prime_scarce (c : ℝ) (hc : 0 < c) :
    ∀ᶠ k : ℕ in Filter.atTop, ((thru k).card:ℝ) ≤ c*k := by
  have L : Filter.Tendsto (fun k : ℕ => Real.log (k:ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have T : Filter.Tendsto (fun k : ℕ => (k:ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have e := Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1)
  filter_upwards [L.eventually (Filter.eventually_ge_atTop ((Real.log 4+1)/c)),
      L.eventually (Filter.eventually_gt_atTop 0), T.eventually e] with k hk pos bound
  rw [Nat.floor_natCast] at bound
  rw [thru_card]
  refine bound.trans ?_
  rw [div_le_iff₀ pos]
  have a := (div_le_iff₀ hc).mp hk
  calc
    _ ≤ Real.log k * c * k := mul_le_mul_of_nonneg_right a (by positivity)
    _ = _ := by ring

lemma dense_est {s : Finset ℕ} (h : primes s) :
    1 - ∑ p ∈ s, 1/(p:ℝ) ≤ density s := by
  induction s using Finset.induction_on with
  | empty => simp [density]
  | insert p s hp ih =>
    have good : primes s := fun q hq => h q (mem_insert_of_mem hq)
    have q := density_le good
    have u := ih good
    have id : density (insert p s) = (1-1/(p:ℝ))*density s := prod_insert hp
    rw [id,sum_insert hp]
    nlinarith only [u,mul_le_mul_of_nonneg_left q (by positivity : (0:ℝ) ≤ 1/p)]

lemma relative {x y : ℕ} (xy : x ≤ y) (pos : 0 < x)
    (small : 2 * (thru y).card ≤ x) :
    density (thru x) ≤ 2 * density (thru y) := by
  let V := thru y \ thru x
  have sub : thru x ⊆ thru y := Nat.primesBelow_mono (Nat.succ_le_succ xy)
  have thin : (∑ p ∈ V, 1/(p:ℝ)) ≤ 1/2 := by
    calc
      _ ≤ ∑ _p ∈ V, 1/(x:ℝ) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨m,o⟩ := mem_sdiff.mp hp
        have lt : x < p := by
          by_contra! e
          exact o (mem_thru.mpr ⟨e,(mem_thru.mp m).2⟩)
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast lt.le)
      _ ≤ 1/2 := by
        have n : 2 * V.card ≤ x :=
          le_trans (Nat.mul_le_mul_left _ (card_le_card sdiff_subset)) small
        have xr : (0:ℝ) < x := by exact_mod_cast pos
        rw [sum_const,nsmul_eq_mul, ← mul_div_assoc, mul_one, div_le_div_iff₀ xr (by norm_num : (0:ℝ)<2)]
        rw [mul_comm,one_mul]
        exact_mod_cast n
  have ok : primes V := fun p hp => thru_prime y p (mem_sdiff.mp hp).1
  have low : (1:ℝ) ≤ 2*density V := by linarith [dense_est ok]
  have fac : density V * density (thru x) = density (thru y) := prod_sdiff sub
  rw [← fac, ← mul_assoc]
  exact le_mul_of_one_le_left (density_pos (thru_prime x)).le low

/-- At every sufficiently large level, exclusion of the small primes
still leaves at least a fixed positive multiple of 1/j. -/
theorem density_scale :
    ∃ A : ℕ, 0 < A ∧ ∀ᶠ j : ℕ in Filter.atTop,
      4 ≤ (A:ℝ)*j*density (thru ((2*j)^10)) := by
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.1
    ((prime_scarce (1/(2*3^10)) (by norm_num)).and (Filter.eventually_ge_atTop 1))
  have base (n : ℕ) : ∃ a : ℕ, (4:ℝ) < a*density (thru n) := by
    have d := density_pos (thru_prime n)
    obtain ⟨a,h⟩ := exists_nat_gt (4/density (thru n))
    exact ⟨a,(div_lt_iff₀ d).mp h⟩
  have uni : ∃ A : ℕ, 0 < A ∧ ∀ n ≤ (4*K)^10, (4:ℝ) ≤ A*density (thru n) := by
    choose f hf using base
    let A := 1+(range ((4*K)^10+1)).sup f
    refine ⟨A, by unfold A; omega,?_⟩
    intro n hn
    have le : f n ≤ A := (le_sup (f:=f) (mem_range.mpr (Nat.lt_succ_of_le hn))).trans (Nat.le_add_left _ _)
    exact (hf n).le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le) (density_pos (thru_prime _)).le)
  obtain ⟨A,pos,glob⟩ := uni
  refine ⟨A,pos,Filter.eventually_atTop.2 ⟨K,?_⟩⟩
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro lo
    have jp : 1 ≤ j := (hK j lo).2
    by_cases sm : j < 2*K
    · have aux : (2*j)^10 ≤ (4*K)^10 := Nat.pow_le_pow_left (by omega) _
      refine le_trans (glob _ aux) ?_
      gcongr
      · exact (density_pos (thru_prime _)).le
      · simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left (by exact_mod_cast jp : (1:ℝ) ≤ j) (by positivity : (0:ℝ) ≤ A))
    let k := j/2
    have step : k < j := by unfold k; omega
    have ks : K ≤ k := by unfold k; omega
    have step2 : 2*k ≤ j := by unfold k; omega
    have step3 : j ≤ 3*k := by unfold k; have := (hK (j/2) (by omega)).2; omega
    have small : 2 * (thru ((2*j)^10)).card ≤ (2*k)^10 := by
      have big : K ≤ (2*j)^10 := by
        exact lo.trans (le_trans (by omega : j ≤ 2*j) (Nat.le_self_pow (by decide : 10 ≠ 0) _))
      have e := (hK _ big).1
      have y : (2*j)^10 ≤ 3^10 * (2*k)^10 := by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left (by omega) _
      have eh : 2*3^10*((thru ((2*j)^10)).card:ℝ) ≤ ((2*j)^10 : ℕ) := by
        linarith only [e]
      have eh' : 2*3^10*(thru ((2*j)^10)).card ≤ (2*j)^10 := by exact_mod_cast eh
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^10 by decide)
      exact le_trans (le_of_eq (by ring)) (eh'.trans y)
    have rel := relative (Nat.pow_le_pow_left (show 2*k ≤ 2*j by omega) 10)
      (by have kp := (hK k ks).2; positivity) small
    calc
      4 ≤ _ := ih k step ks
      _ ≤ (A:ℝ)*k*(2*density (thru ((2*j)^10))) := by gcongr
      _ = (A:ℝ)*(2*k)*density (thru ((2*j)^10)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast step2) (by positivity))
        (density_pos (thru_prime _)).le
end
end PrimeStream.Sieve

namespace PrimeStream.Sieve
open Finset Real Filter
noncomputable section

/-- Suppress the square-root divisor error with an elementary split at K^6. -/
theorem bound_sum {s : Finset ℕ} {k : ℕ} (hk : 0 < k)
    (p : primes s) (sub : ∀ r ∈ s, r ≤ k^10) :
    (∑ r ∈ s, 1/√(r:ℝ)) ≤ 2 * (k:ℝ)^7 := by
  let A := s.filter (fun r => r ≤ k^6)
  let B := s.filter (fun r => ¬ r ≤ k^6)
  have card (t : Finset ℕ) (inc : t ⊆ s) (n : ℕ) (h : ∀ r ∈ t, r ≤ n) :
      (t.card:ℝ) ≤ n := by
    have c : t.card ≤ (Ioc 0 n).card :=
      card_le_card fun r hr => mem_Ioc.mpr ⟨(p r (inc hr)).pos,h r hr⟩
    rw [Nat.card_Ioc, Nat.sub_zero] at c
    exact_mod_cast c
  have small : (∑ r ∈ A, 1/√(r:ℝ)) ≤ (k:ℝ)^6 := by
    calc
      _ ≤ ∑ _ ∈ A, (1:ℝ) := by
        apply sum_le_sum
        intro r hr
        have lo : (1:ℝ) ≤ √(r:ℝ) :=
          Real.le_sqrt_of_sq_le (by simpa using (show (1:ℝ) ≤ r by
            exact_mod_cast (p r (mem_filter.mp hr).1).one_le))
        rw [div_le_iff₀ (by linarith : 0 < √(r:ℝ)), one_mul]
        exact lo
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_one,← Nat.cast_pow]
        exact card A (filter_subset _ _) _ fun _ hr => (mem_filter.mp hr).2
  have big : (∑ r ∈ B, 1/√(r:ℝ)) ≤ (k:ℝ)^7 := by
    calc
      _ ≤ ∑ _ ∈ B, 1/(k:ℝ)^3 := by
        apply sum_le_sum
        intro r hr
        have lt : k^6 < r := not_le.mp (mem_filter.mp hr).2
        apply one_div_le_one_div_of_le (by positivity)
        apply Real.le_sqrt_of_sq_le
        rw [← pow_mul]
        exact_mod_cast lt.le
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity : 0 < (k:ℝ)^3)]
        rw [← pow_add, ← Nat.cast_pow]
        exact card B (filter_subset _ _) _ fun r hr => sub r (mem_filter.mp hr).1
  have km : (k:ℝ)^6 ≤ (k:ℝ)^7 :=
    pow_le_pow_right₀ (by exact_mod_cast hk : (1:ℝ) ≤ k) (by decide)
  rw [← sum_filter_add_sum_filter_not s (fun r => r ≤ k^6)]
  exact (add_le_add (small.trans km) big).trans_eq (two_mul _).symm

theorem err_growth {s : Finset ℕ} {k : ℕ} (hk : 0 < k)
    (p : primes s) (sub : ∀ r ∈ s, r ≤ k^10) : err s ≤ (2:ℝ)^(4*k^7) := by
  calc
    err s ≤ ∏ r ∈ s, Real.exp (1/√(r:ℝ)) := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro r _
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = Real.exp (∑ r ∈ s, 1/√(r:ℝ)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (2 * (k:ℝ)^7) := Real.exp_le_exp.mpr (bound_sum hk p sub)
    _ = (Real.exp 1)^(2*k^7) := by rw [← Real.exp_nat_mul]; push_cast; rw [mul_one]
    _ ≤ ((2:ℝ)^2)^(2*k^7) :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) _
    _ = _ := by rw [← pow_mul]; congr 1; ring
end
end PrimeStream.Sieve

namespace PrimeStream.Sieve
open Finset Real Filter
noncomputable section

theorem loss_bound {x : ℝ} {A j : ℕ} (large : 2048 ≤ j) (upper : A ≤ j)
    (hx : (2:ℝ)^(j^8) ≤ 2*x) {s : Finset ℕ} (p : primes s)
    (sub : ∀ r ∈ s, r ≤ (2*j)^10) :
    (A:ℝ)*j * (√x * err s) ≤ x := by
  have poss : 0 < (2:ℝ)^(j^8) := by positivity
  have pos : 0 < x := by linarith
  have jp : 0 < j := by omega
  have exp : 2 * (j+j+4*(2*j)^7) + 1 ≤ j^8 := by
    have e : j ≤ j^7 := Nat.le_self_pow (by decide) j
    have c := Nat.mul_le_mul_right (j^7) large
    nlinarith only [c,e,jp]
  have ub : (A:ℝ)*j*err s ≤ (2:ℝ)^(j+j+4*(2*j)^7) := by
    have jp2 : (j:ℝ) ≤ (2:ℝ)^j := by exact_mod_cast (Nat.lt_two_pow_self (n:=j)).le
    have ap2 : (A:ℝ) ≤ (2:ℝ)^j := le_trans (by exact_mod_cast upper) jp2
    have er := err_growth (show 0 < 2*j by omega) p sub
    rw [pow_add,pow_add _ j]
    exact (mul_le_mul_of_nonneg_left er (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul ap2 jp2 (by positivity) (by positivity)) (by positivity))
  have prod : (A:ℝ)*j*err s ≤ √x := by
    apply le_trans ub
    apply Real.le_sqrt_of_sq_le
    have h := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) exp).trans hx
    rw [← pow_mul,mul_comm _ 2]
    rw [pow_succ] at h
    linarith
  calc
    _ = (A:ℝ)*j*err s * √x := by ring
    _ ≤ √x * √x := mul_le_mul_of_nonneg_right prod (by positivity)
    _ = x := Real.mul_self_sqrt pos.le
end
end PrimeStream.Sieve

namespace PrimeStream.Sieve
open Finset
noncomputable section

def far (j z : ℕ) := z.primeFactors.filter (j^10 < ·)
def tail (j z : ℕ) : ℝ := ∑ q ∈ far j z, 1/(q:ℝ)
def bad (j z : ℕ) : Prop := 1 < (j:ℝ)^2*tail j z
def weakBad (j z : ℕ) : Prop := 1 < 2*(j:ℝ)^2*tail j z

lemma mult_card (p N : ℕ) :
    (((Ioc 0 N).filter (p ∣ ·)).card:ℝ) ≤ (N:ℝ)/p := by
  have e : (Ioc 0 N).filter (p ∣ ·) =
      (range N.succ).filter fun k => k ≠ 0 ∧ p ∣ k := by
    ext k
    simp only [mem_filter, mem_Ioc, mem_range, Nat.lt_succ_iff,Nat.pos_iff_ne_zero]
    tauto
  rw [e, Nat.card_multiples']
  exact Nat.cast_div_le

lemma reciprocal_tail (K N : ℕ) (pos : 0 < K) :
    (∑ p ∈ Ioc K (K+N), 1/(p:ℝ)^2) ≤ 1/(K:ℝ) - 1/((K:ℝ)+N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have e : Ioc K (K+n.succ) = insert (K+n+1) (Ioc K (K+n)) := by
      ext x
      simp only [mem_Ioc, mem_insert]
      omega
    rw [e,sum_insert (by simp)]
    push_cast
    have po : 0 < (K:ℝ)+n := by positivity
    have h : 1/((K:ℝ)+n+1)^2 ≤ 1/((K:ℝ)+n)-1/((K:ℝ)+n+1) := by
      set t := (K:ℝ)+n
      have a : 0 < t+1 := by linarith
      field_simp
      nlinarith
    rw [← add_assoc (K:ℝ)]
    linarith

lemma tail_average (j N : ℕ) (pos : 0 < j) :
    (∑ z ∈ Ioc 0 N, tail j z) ≤ N/(j:ℝ)^10 := by
  let K := j^10
  let R := Ioc K (K+N)
  calc
    _ ≤ ∑ z ∈ Ioc 0 N, ∑ p ∈ R, (if p ∣ z then 1/(p:ℝ) else 0) := by
      apply sum_le_sum
      intro z hz
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro p hp
      obtain ⟨pc,hp⟩ := mem_filter.mp hp
      obtain ⟨_,d,_⟩ := Nat.mem_primeFactors.mp pc
      obtain ⟨po,sm⟩ := mem_Ioc.mp hz
      have b := Nat.le_of_dvd po d
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp,by omega⟩,d⟩
    _ = ∑ p ∈ R, (((Ioc 0 N).filter (p ∣ ·)).card:ℝ) * (1/(p:ℝ)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ R, (N:ℝ)*(1/(p:ℝ)^2) := by
      apply sum_le_sum
      intro p _
      apply le_trans (mul_le_mul_of_nonneg_right (mult_card p N) (by positivity))
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      have ub := reciprocal_tail K N (by unfold K; positivity)
      have use : (∑ p ∈ R, 1/(p:ℝ)^2) ≤ 1/(K:ℝ) :=
        ub.trans (sub_le_self _ (by positivity))
      rw [← Nat.cast_pow,show (N:ℝ)/↑(j^10) = N*(1/(K:ℝ)) by unfold K; ring]
      exact mul_le_mul_of_nonneg_left use (by positivity)
end
end PrimeStream.Sieve

namespace PrimeStream.Sieve
open Finset Packing
noncomputable section

lemma tail_nonneg (j z : ℕ) : 0 ≤ tail j z :=
  sum_nonneg (fun _ _ => by positivity)

lemma weak_of_bad {j z : ℕ} (h : bad j z) : weakBad j z := by
  unfold bad at h
  unfold weakBad
  linarith

theorem thin_weak (j : ℕ) (pos : 0 < j) (L : ℕ) : Thin (2/(j:ℝ)^8) L (weakBad j) := by
  classical
  intro n _
  let F := (Ioc 0 n).filter (weakBad j)
  calc
    (F.card:ℝ) = ∑ _ ∈ F, (1:ℝ) := by simp
    _ ≤ ∑ z ∈ F, 2*(j:ℝ)^2*tail j z := by
      apply sum_le_sum
      intro z hz
      exact le_of_lt (show weakBad j z from (mem_filter.mp hz).2)
    _ ≤ 2*(j:ℝ)^2*(n/(j:ℝ)^10) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z _ _ => tail_nonneg _ z)).trans
        (tail_average j n pos)) (by positivity)
    _ = _ := by field_simp

lemma far_mul {r t : ℕ} (pr : r.Prime) (j : ℕ) :
    far j (r*t) ⊆ insert r (far j t) := by
  intro p hp
  obtain ⟨mem,gt⟩ := mem_filter.mp hp
  obtain ⟨pp,d,ne⟩ := Nat.mem_primeFactors.mp mem
  rcases pp.dvd_mul.mp d with hr|ht
  · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq pp pr).mp hr))
  · exact mem_insert_of_mem (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨pp,ht,right_ne_zero_of_mul ne⟩,gt⟩)

lemma tail_card {j z : ℕ} (hj : 2 ≤ j) (badz : bad j z) :
    j^8 < (far j z).card := by
  have jp : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  have h : tail j z ≤ (far j z).card / (j:ℝ)^10 := by
    calc
      _ ≤ ∑ _ ∈ far j z, 1/(j:ℝ)^10 := by
        apply sum_le_sum
        intro p hp
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast (le_of_lt (mem_filter.mp hp).2 : j^10 ≤ p))
      _ = _ := by rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  have y := lt_of_lt_of_le badz (mul_le_mul_of_nonneg_left h (sq_nonneg (j:ℝ)))
  have u : (j:ℝ)^8 < (far j z).card := by
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity : 0 < (j:ℝ)^10), one_mul] at y
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (j:ℝ))
    rwa [← pow_add]
  exact_mod_cast u

lemma cofactor_large {j r t : ℕ} (hj : 2 ≤ j) (pr : r.Prime)
    (badz : bad j (r*t)) (pt : 0 < t) : 2^(j^8) ≤ t := by
  have lg := tail_card hj badz
  have ct := (card_le_card (far_mul (t:=t) pr j)).trans (card_insert_le _ _)
  have sm := card_le_card (show far j t ⊆ t.primeFactors from filter_subset _ _)
  have sz : j^8 ≤ t.primeFactors.card := by omega
  calc
    _ ≤ 2^t.primeFactors.card := Nat.pow_le_pow_right (by decide) sz
    _ = ∏ _ ∈ t.primeFactors, 2 := (prod_const _).symm
    _ ≤ ∏ p ∈ t.primeFactors, p := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      exact fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
    _ ≤ t := Nat.le_of_dvd pt (Nat.prod_primeFactors_dvd _)

lemma cofactor_weak {j r t : ℕ} (hj : 2 ≤ j) (pr : r.Prime)
    (badz : bad j (r*t)) : weakBad j t := by
  let S := far j (r*t)
  have hsub : S.erase r ⊆ far j t := by
    intro q hq
    obtain ⟨he,hi⟩ := mem_erase.mp hq
    exact (mem_insert.mp (far_mul pr j hi)).resolve_left he
  have ub : (∑ p ∈ S.erase r, 1/(p:ℝ)) ≤ tail j t :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have tp : tail j (r*t) ≤ tail j t + 1/(j:ℝ)^10 := by
    by_cases mem : r ∈ S
    · have lo : j^10 < r := (mem_filter.mp mem).2
      have p : 0 < j := by omega
      rw [tail,← sum_erase_add _ _ mem]
      exact add_le_add ub (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast lo.le))
    · rw [erase_eq_of_notMem mem] at ub
      exact le_add_of_le_of_nonneg ub (by positivity)
  have j2 : (2:ℝ) ≤ j := by exact_mod_cast hj
  have jp : (0:ℝ) < j := by linarith
  have hsmall : (j:ℝ)^2*(1/(j:ℝ)^10) ≤ 1/2 := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2),one_mul]
    have e : (2:ℝ) ≤ (j:ℝ)^8 := by exact_mod_cast hj.trans (Nat.le_self_pow (by decide : 8 ≠ 0) j)
    exact (mul_le_mul_of_nonneg_left e (sq_nonneg _)).trans_eq (by ring)
  have total := mul_le_mul_of_nonneg_left tp (sq_nonneg (j:ℝ))
  unfold bad at badz
  unfold weakBad
  linarith

end
end PrimeStream.Sieve

namespace PrimeStream.Sieve
open Finset Filter Packing
noncomputable section

def extraHits (j n z : ℕ) : Finset ℕ :=
  (far j z).biUnion fun p => (Ioc 0 n).filter (p ∣ ·)

lemma hit_bound (j n z : ℕ) :
    ((extraHits j n z).card:ℝ) ≤ n*tail j z := by
  calc
    _ ≤ ((∑ p ∈ far j z, ((Ioc 0 n).filter (p ∣ ·)).card : ℕ):ℝ) :=
      Nat.cast_le.mpr card_biUnion_le
    _ ≤ _ := by
      rw [Nat.cast_sum,tail,mul_sum]
      apply sum_le_sum
      intro p _
      rw [← mul_div_assoc,mul_one]
      exact mult_card _ _

lemma outside_coprime {j n z u : ℕ} (nz : 0 < z) (iu : u ∈ Ioc 0 n)
    (clean : clear (thru (j^10)) u) (free : u ∉ extraHits j n z) :
    u.Coprime z := by
  by_contra bad
  obtain ⟨p,hp,pu,pz⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  rcases le_or_gt p (j^10) with le|gt
  · exact clean p (mem_thru.mpr ⟨le,hp⟩) pu
  · exact free (mem_biUnion.mpr ⟨p,mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,pz,nz.ne'⟩,gt⟩,mem_filter.mpr ⟨iu,pu⟩⟩)

lemma account {j k t : ℕ} :
    ((sift (thru (j^10)) ((t:ℝ)/2)).card:ℝ) ≤
      (candidates k t).card + ((t:ℝ)/2)*(tail j (v (k+1))+tail j (v (k+2))) := by
  let A := candidates k t
  let B := extraHits j (t/2) (v (k+1))
  let C := extraHits j (t/2) (v (k+2))
  let S := sift (thru (j^10)) ((t:ℝ)/2)
  have sub : S ⊆ A ∪ (B ∪ C) := by
    intro u hu
    by_cases e : u ∈ B ∪ C
    · exact mem_union_right _ e
    rw [mem_union,not_or] at e
    obtain ⟨p,le,clean⟩ := (mem_sift (by positivity : 0 ≤ (t:ℝ)/2)).mp hu
    have small : u ≤ t/2 := by
      apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr
      exact_mod_cast (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp le
    have iu : u ∈ Ioc 0 (t/2) := mem_Ioc.mpr ⟨p,small⟩
    exact mem_union_left _ (mem_filter.mpr ⟨iu,outside_coprime (positive _) iu clean e.1,
      outside_coprime (positive _) iu clean e.2⟩)
  have first : S.card ≤ A.card + (B.card+C.card) :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have more (z : ℕ) :
      ((extraHits j (t/2) z).card:ℝ) ≤ ((t:ℝ)/2)*tail j z := by
    apply (hit_bound _ _ _).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.cast_div_le (α:=ℝ) (m:=t) (n:=2)))
      (by unfold tail; exact sum_nonneg fun _ _ => by positivity)
  have ee : (S.card:ℝ) ≤ (A.card:ℝ)+((B.card:ℝ)+C.card) := by exact_mod_cast first
  rw [mul_add]
  exact ee.trans (add_le_add le_rfl (add_le_add (more _) (more _)))

def Level (A j : ℕ) : Prop :=
  0 < A ∧ 2048 ≤ j ∧ A ≤ j ∧ 4 ≤ (A:ℝ)*j*density (thru ((2*j)^10))

theorem levels : ∃ A : ℕ, ∀ᶠ j : ℕ in atTop, Level A j := by
  obtain ⟨A,pos,ev⟩ := density_scale
  refine ⟨A,?_⟩
  filter_upwards [eventually_ge_atTop 2048,eventually_ge_atTop A,ev] with j hj jA h
  exact ⟨pos,hj,jA,h⟩

lemma vacancy {A j k t : ℕ} (h : Level A j)
    (x : ¬ bad (2*j) (v (k+1))) (y : ¬ bad (2*j) (v (k+2)))
    (size : 2^(j^8) ≤ t) :
    t ≤ 2*(A*j)*(candidates k t).card := by
  obtain ⟨pa,hj,low,d⟩ := h
  have pj : 0 < j := by omega
  let S := thru ((2*j)^10)
  let w := (t:ℝ)/2
  have wx : 0 ≤ w := by unfold w; positivity
  have po : 0 < (A:ℝ)*j := by positivity
  have small (z : ℕ) (good : ¬bad (2*j) z) : (A:ℝ)*j*tail (2*j) z ≤ 1/2 := by
    unfold bad at good
    push_cast at good
    have um : (j:ℝ)^2 * tail (2*j) z ≤ 1/4 := by linarith only [good]
    have lt : (A:ℝ) ≤ j := by exact_mod_cast low
    have ht : 0 ≤ tail (2*j) z := sum_nonneg fun _ _ => by positivity
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right lt (by positivity)) ht) (by linarith only [um])
  have hit : (A:ℝ)*j * (w*(tail (2*j) (v (k+1))+tail (2*j) (v (k+2)))) ≤ w := by
    have le : (A:ℝ)*j*tail (2*j) (v (k+1)) + (A:ℝ)*j*tail (2*j) (v (k+2)) ≤ 1 :=
      by linarith only [small _ x, small _ y]
    linarith only [mul_le_mul_of_nonneg_right le wx]
  have hx : (2:ℝ)^(j^8) ≤ 2*w := by
    have e : 2*w = (t:ℝ) := by unfold w; ring
    rw [e]
    exact_mod_cast size
  have loss : (A:ℝ)*j*(√w*err S) ≤ w :=
    loss_bound hj low hx (thru_prime _) (fun _ hp => (mem_thru.mp hp).1)
  have ee : w*density S - ((sift S w).card:ℝ) ≤ √w*err S :=
    (abs_sub_le_iff.mp (discrepancy (thru_prime _) wx)).2
  have step : ((sift S w).card:ℝ) ≤ (candidates k t).card +
      w*(tail (2*j) (v (k+1))+tail (2*j) (v (k+2))) := account
  have d' : 4 ≤ (A:ℝ)*j*density S := d
  have final : (2:ℝ)*w ≤ (A:ℝ)*j*(candidates k t).card := by
    linarith only [mul_le_mul_of_nonneg_left ee po.le, mul_le_mul_of_nonneg_left step po.le,
      mul_le_mul_of_nonneg_right d' wx,loss,hit]
  have hd : (t:ℝ) ≤ 2*((A:ℝ)*j)*(candidates k t).card := by
    unfold w at final
    linarith only [final, (show 0 ≤ (A:ℝ)*j*(candidates k t).card by positivity)]
  exact_mod_cast hd
end
end PrimeStream.Sieve

/-! Uniform reciprocal-tail control at every finite prefix. -/
namespace PrimeStream.Sieve
open Finset Filter Packing
noncomputable section
open scoped Classical

def sick (j N : ℕ) := (range N).filter fun i => bad j (v i)

def safe (j k : ℕ) : Prop :=
  ¬ bad (2*j) (v (k+1)) ∧ ¬ bad (2*j) (v (k+2))

def spoilt (j N : ℕ) := (range N).filter fun k => k+3 < N ∧ ¬safe j k

lemma spoilt_count (j N : ℕ) : (spoilt j N).card ≤ 2*(sick (2*j) N).card := by
  let side (d : ℕ) := (range N).filter fun i => i+d ∈ sick (2*j) N
  have b (d : ℕ) : (side d).card ≤ (sick (2*j) N).card := by
    apply card_le_card_of_injOn (·+d)
    · exact fun _ h => (mem_filter.mp h).2
    · exact fun _ _ _ _ h => Nat.add_right_cancel h
  have sub : spoilt j N ⊆ side 1 ∪ side 2 := by
    intro k hk
    obtain ⟨m,lt,ns⟩ := mem_filter.mp hk
    by_cases h : bad (2*j) (v (k+1))
    · exact mem_union_left _ (mem_filter.mpr ⟨m,mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩⟩)
    · have q : bad (2*j) (v (k+2)) := Classical.byContradiction fun no => ns ⟨h,no⟩
      exact mem_union_right _ (mem_filter.mpr ⟨m,mem_filter.mpr ⟨mem_range.mpr (by omega),q⟩⟩)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (b 1) (b 2)))

lemma good_small {j z : ℕ} (h : z ≤ j^10) : ¬bad j z := by
  have e : far j z = ∅ := by
    apply eq_empty_of_forall_notMem
    intro q hq
    obtain ⟨mem,gt⟩ := mem_filter.mp hq
    obtain ⟨_,d,nz⟩ := Nat.mem_primeFactors.mp mem
    exact (not_lt.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero nz) d).trans h)) gt
  simp [bad,tail,e]

def selection (j N : ℕ) :=
  (range N).filter fun k => k+3 < N ∧ safe j k ∧ bad j (v (k+3))

lemma decomposition (j N : ℕ) (hj : 2 ≤ j) :
    (sick j N).card ≤ (selection j N).card + 2*(sick (2*j) N).card := by
  have b : (sick j N).card ≤ (selection j N ∪ spoilt j N).card := by
    apply card_le_card_of_injOn (·-3)
    · intro i hi
      obtain ⟨m,h⟩ := mem_filter.mp hi
      have ne : 3 ≤ i := by
        by_contra! z
        have small : v i ≤ 3 := by interval_cases i <;> decide
        have u : 3 ≤ j^10 := le_trans (by decide : 3 ≤ 2^10) (Nat.pow_le_pow_left hj _)
        exact good_small (j:=j) (small.trans u) h
      have im := mem_range.mp m
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' ne
      change k+3-3 ∈ selection j N ∪ spoilt j N
      rw [Nat.add_sub_cancel]
      by_cases ok : safe j k
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),im,ok,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),im,ok⟩)
    · intro a ha b hb eq
      have lo (i : ℕ) (hi : i ∈ sick j N) : 3 ≤ i := by
        by_contra! z
        have small : v i ≤ 3 := by interval_cases i <;> decide
        have u : 3 ≤ j^10 := le_trans (by decide : 3 ≤ 2^10) (Nat.pow_le_pow_left hj _)
        exact good_small (j:=j) (small.trans u) (mem_filter.mp hi).2
      have a3 := lo _ ha
      have b3 := lo _ hb
      change a-3 = b-3 at eq
      omega
  exact b.trans ((card_union_le _ _).trans (Nat.add_le_add_left (spoilt_count _ _) _))

theorem recurrence {A j : ℕ} (level : Level A j) (N : ℕ) :
    (j:ℝ)^6 * (sick j N).card ≤
      2*(j:ℝ)^6*(sick (2*j) N).card + 20*(A:ℝ)^2*N := by
  have hj : 2 ≤ j := le_trans (by decide : 2 ≤ 2048) level.2.1
  have pos : 0 < j := by omega
  let F := selection j N
  let Z := F.image (fun k => v (k+3))
  have hit : (Z.card:ℝ) ≤ 10*(2/(j:ℝ)^8)*((A*j:ℕ):ℝ)^2*N := by
    apply thin_outputs (by positivity) (thin_weak j pos 0) (thin_weak j pos 0)
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    obtain ⟨_,lt,ok,b⟩ := mem_filter.mp hk
    obtain ⟨r,pr,d,div⟩ := common k
    obtain ⟨t,e⟩ := div
    have pt : 0 < t := Nat.pos_of_ne_zero fun he =>
      (positive (k+3)).ne' (by rw [e,he,mul_zero])
    have bc : bad j (r*t) := e ▸ b
    exact ⟨k,r,t,lt,rfl,pr,d,e,Nat.zero_le _,cofactor_weak hj pr bc,weak_of_bad b,
      vacancy level ok.1 ok.2 (cofactor_large hj pr bc pt)⟩
  have count : Z.card = F.card := by
    apply card_image_of_injective
    exact fun _ _ e => Nat.add_right_cancel (v_inj e)
  rw [count,Nat.cast_mul] at hit
  have sz : (sick j N).card ≤ F.card + 2*(sick (2*j) N).card := decomposition j N hj
  have cast : ((sick j N).card:ℝ) ≤ F.card + 2*((sick (2*j) N).card:ℝ) := by
    exact_mod_cast sz
  have out : (j:ℝ)^6*F.card ≤ 20*(A:ℝ)^2*N := by
    apply le_trans (mul_le_mul_of_nonneg_left hit (by positivity : (0:ℝ) ≤ (j:ℝ)^6))
    exact le_of_eq (by field_simp; ring)
  linarith only [out,mul_le_mul_of_nonneg_left cast (by positivity : (0:ℝ) ≤ (j:ℝ)^6)]


theorem uniform_tail_at {A K : ℕ} (lev : ∀ j ≥ K, Level A j) (N : ℕ) :
    ∀ j ≥ K, (j:ℝ)^6*(sick j N).card ≤ 21*(A:ℝ)^2*N := by
  let M := (range N).sup v
  have large (j : ℕ) (big : M ≤ j) : sick j N = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨m,b⟩ := mem_filter.mp hi
    have e : v i ≤ M := le_sup (f:=v) m
    exact good_small ((e.trans big).trans (Nat.le_self_pow (by decide) _)) b
  have aux (l : ℕ) : ∀ j ≥ K, M ≤ j+l →
      (j:ℝ)^6*(sick j N).card ≤ 21*(A:ℝ)^2*N := by
    induction l with
    | zero =>
      intro j hj h
      rw [large _ (by omega), card_empty,Nat.cast_zero,mul_zero]
      positivity
    | succ l ih =>
      intro j hj h
      have pos := (lev _ hj).2.1
      have hh := ih (2*j) (by omega) (by omega)
      push_cast at hh
      refine (recurrence (lev j hj) N).trans ?_
      linarith only [hh,(by positivity : (0:ℝ) ≤ (A:ℝ)^2*N)]
  exact fun j hj => aux M j hj (by omega)

/-- Uniform bound over the actual sequence, including the exceptional
prefixes before any fixed prime has appeared. -/
theorem uniform_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ N : ℕ,
      (j:ℝ)^6 * (sick j N).card ≤ C*N := by
  obtain ⟨A,ev⟩ := levels
  obtain ⟨K,hK⟩ := eventually_atTop.1 ev
  have pos := (hK K le_rfl).1
  exact ⟨21*(A:ℝ)^2,by positivity,eventually_atTop.2
    ⟨K,fun j hj N => uniform_tail_at hK N j hj⟩⟩
end
end PrimeStream.Sieve

/-! Counting introductions of new prime divisors. The observation
that the first q-term has the form rq already appears in the public
notes of @vavo. We combine it with the uniform bound at good steps. -/
namespace PrimeStream.Sieve
open Finset Filter Packing
noncomputable section
open scoped Classical

def appeared (N : ℕ) := (range N).biUnion fun i => (v i).primeFactors
def birth (q k : ℕ) : Prop :=
  Nat.Prime q ∧ q ∣ v (k+3) ∧ ∀ i < k+3, ¬q ∣ v i

lemma has_birth {q N : ℕ} (mem : q ∈ appeared N) (hi : 3 < q) :
    ∃ k, k+3 < N ∧ birth q k := by
  obtain ⟨i,small,div⟩ := mem_biUnion.mp mem
  obtain ⟨pq,d,_⟩ := Nat.mem_primeFactors.mp div
  have ex : ∃ t, q ∣ v t := ⟨i,d⟩
  let m := Nat.find ex
  have b : m ≤ i := Nat.find_min' ex d
  have e : q ∣ v m := Nat.find_spec ex
  have big : 3 ≤ m := by
    by_contra! h
    have upper : v m ≤ 3 := by interval_cases m <;> decide
    exact (not_lt.mpr ((Nat.le_of_dvd (positive _) e).trans upper)) hi
  have pre : ∀ l < m, ¬q ∣ v l := fun _ hl => Nat.find_min ex hl
  obtain ⟨k,mk⟩ := Nat.exists_eq_add_of_le' big
  rw [mk] at b pre e
  exact ⟨k,b.trans_lt (mem_range.mp small),pq,e,pre⟩

lemma shape_birth {q k : ℕ} (b : birth q k) :
    ∃ r : ℕ, r.Prime ∧ r ∣ v (k+1) ∧ v (k+3) = r*q := by
  obtain ⟨pq,d,first⟩ := b
  obtain ⟨r,pr,dx,dz⟩ := common k
  have ne : q ≠ r := by
    intro e
    exact first (k+1) (by omega) (e.symm ▸ dx)
  have elig := multiple_rule pr dx (adjacent (k+1))
    (pq.coprime_iff_not_dvd.mpr (first _ (by omega)))
    (pq.coprime_iff_not_dvd.mpr (first _ (by omega)))
  have unusedNow : unused (k+3) (q*r) := by
    intro i hi e
    exact first _ hi (by rw [e]; exact dvd_mul_right _ _)
  have up := (greedy k).2 _ elig unusedNow
  have dn := ((Nat.coprime_primes pr pq).mpr ne.symm).mul_dvd_of_dvd_of_dvd dz d
  exact ⟨r,pr,dx,le_antisymm (by rwa [mul_comm]) (Nat.le_of_dvd (positive _) dn)⟩

lemma unique_birth {p q k : ℕ} (b : birth q k) (a : birth p k) : p = q := by
  obtain ⟨r,_,d,e⟩ := shape_birth b
  have di := a.2.1
  rw [e] at di
  rcases a.1.dvd_mul.mp di with left|right
  · exact (a.2.2 (k+1) (by omega) (left.trans d)).elim
  exact (Nat.prime_dvd_prime_iff_eq a.1 b.1).mp right

lemma choice_bound {A j N k r t : ℕ} (level : Level A j)
    (time : k+3 < N) (pr : r.Prime) (dx : r ∣ v (k+1))
    (e : v (k+3) = r*t) (ok : safe j k) (lg : 2^(j^8) ≤ t) :
    t ≤ 2*(A*j)*N := by
  have den := vacancy level ok.1 ok.2 lg
  have h := demand_at time pr dx e den
  have c : (values N).card = N := by
    rw [values,card_image_of_injective _ v_inj,card_range]
  have bd := (card_le_card h.2.1).trans_eq c
  exact h.2.2.1.trans (Nat.mul_le_mul_left _ bd)

lemma distinct_bound {A j N : ℕ} (level : Level A j)
    (big : 3 ≤ 2*(A*j)*N) (many : 2^(j^8) ≤ 2*(A*j)*N) :
    (appeared N).card ≤ (thru (2*(A*j)*N)).card + (spoilt j N).card := by
  let L := 2*(A*j)*N
  let Q := appeared N \ thru L
  have step (q : ℕ) (hq : q ∈ Q) : ∃ k ∈ spoilt j N, birth q k := by
    obtain ⟨m,o⟩ := mem_sdiff.mp hq
    have p : q.Prime := by
      obtain ⟨_,_,h⟩ := mem_biUnion.mp m
      exact (Nat.mem_primeFactors.mp h).1
    have lt : L < q := not_le.mp (fun h => o (mem_thru.mpr ⟨h,p⟩))
    obtain ⟨k,sm,b⟩ := has_birth m (big.trans_lt lt)
    refine ⟨k,mem_filter.mpr ⟨mem_range.mpr (by omega),sm,?_⟩,b⟩
    intro ok
    obtain ⟨r,pr,dx,e⟩ := shape_birth b
    exact (not_le_of_gt lt) (choice_bound level sm pr dx e ok (many.trans lt.le))
  choose! k hk bk using step
  have small : Q.card ≤ (spoilt j N).card := by
    apply card_le_card_of_injOn k (fun _ h => hk _ h)
    intro p hp q hq e
    have bp := bk p hp
    rw [e] at bp
    exact unique_birth (bk q hq) bp
  have inc : appeared N ⊆ thru L ∪ Q := by
    intro q hq
    by_cases m : q ∈ thru L
    · exact mem_union_left _ m
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hq,m⟩)
  exact (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add_left small _))
end
end PrimeStream.Sieve

namespace PrimeStream.Sieve
open Finset Filter Packing
noncomputable section

/-- Fix the level once. This covers every prefix, not just sufficiently
long prefixes. -/
lemma choose_level {δ : ℝ} (pos : 0 < δ) :
    ∃ A j : ℕ, Level A j ∧ ∀ N, ((spoilt j N).card:ℝ) ≤ δ*N := by
  obtain ⟨C,_,z⟩ := uniform_tail
  obtain ⟨A,y⟩ := levels
  obtain ⟨K,hK⟩ := eventually_atTop.1 z
  have a := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).eventually (eventually_ge_atTop (2*C/δ))
  obtain ⟨j,hj,hk,large⟩ := (y.and ((eventually_ge_atTop K).and a)).exists
  refine ⟨A,j,hj,?_⟩
  intro N
  have lo : (0:ℝ) < j := by have := hj.2.1; exact_mod_cast (show 0 < j by omega)
  have high : 2*C ≤ (j:ℝ)*δ := (div_le_iff₀ pos).mp large
  have jo : j ≤ (2*j)^6 :=
    le_trans (by omega : j ≤ 2*j) (Nat.le_self_pow (by decide) _)
  have c : (j:ℝ) ≤ ((↑(2*j:ℕ)):ℝ)^6 := by exact_mod_cast jo
  have b := (mul_le_mul_of_nonneg_right c (by positivity :
      (0:ℝ) ≤ (sick (2*j) N).card)).trans (hK (2*j) (by omega) N)
  have count : ((spoilt j N).card:ℝ) ≤ 2*(sick (2*j) N).card := by
    exact_mod_cast spoilt_count j N
  apply le_of_mul_le_mul_left _ lo
  linarith only [b, mul_le_mul_of_nonneg_left count lo.le,
    mul_le_mul_of_nonneg_right high (by positivity : (0:ℝ) ≤ N)]

/-- There are sublinearly many prime divisors among all terms of
a prefix, even though the terms have no a priori common size bound. -/
theorem sparse_births {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ((appeared N).card:ℝ) ≤ δ*N := by
  obtain ⟨A,j,hj,hbad⟩ := choose_level (half_pos pos)
  let L := 2*(A*j)
  have lp : 0 < L := by
    have p := hj.1
    have q : 0 < j := lt_of_lt_of_le (by decide : 0 < 2048) hj.2.1
    unfold L
    positivity
  have lr : 0 < (L:ℝ) := by exact_mod_cast lp
  obtain ⟨K,hK⟩ := eventually_atTop.1
    (prime_scarce (δ/2/L) (by positivity))
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop 3, eventually_ge_atTop (2^(j^8))]
    with N big three large
  have step : N ≤ L*N := Nat.le_mul_of_pos_left _ lp
  have b := distinct_bound (N:=N) hj (three.trans step) (large.trans step)
  have a := hK (L*N) (big.trans step)
  rw [Nat.cast_mul L N] at a
  have e : δ/2/L*((L:ℝ)*N) = δ/2*N := by field_simp
  rw [e] at a
  have up : ((appeared N).card:ℝ) ≤ (thru (L*N)).card + ((spoilt j N).card:ℝ) := by
    exact_mod_cast b
  linarith only [a,hbad N,up]
end
end PrimeStream.Sieve

namespace PrimeStream.Sieve
open Finset Filter Packing
noncomputable section
open scoped Classical

lemma reciprocal_density {s : Finset ℕ} (ps : primes s) :
    density s * ∑ p ∈ s, 1/(p:ℝ) ≤ 1 - density s := by
  induction s using Finset.induction_on with
  | empty => simp [density]
  | insert p s hp ih =>
    have h : primes s := fun q hq => ps q (mem_insert_of_mem hq)
    have ip := ih h
    have e : density (insert p s) = (1-1/(p:ℝ))*density s := prod_insert hp
    have lo : density (insert p s) ≤ density s := by
      rw [e]
      exact mul_le_of_le_one_left (density_pos h).le (sub_le_self _ (by positivity))
    rw [sum_insert hp]
    have nn : (0:ℝ) ≤ 1/(p:ℝ) + ∑ q ∈ s, 1/(q:ℝ) :=
      add_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity))
    apply (mul_le_mul_of_nonneg_right lo nn).trans
    rw [e]
    linarith only [ip]

lemma tiny_density {δ : ℝ} (pos : 0 < δ) :
    ∃ s : Finset ℕ, primes s ∧ density s < δ := by
  by_contra! h
  apply Nat.Primes.not_summable_one_div
  apply summable_of_sum_le (c:=1/δ) (by intro i; exact Nat.one_div_cast_nonneg _)
  intro u
  let s := u.image (fun p : Nat.Primes => (p:ℕ))
  have prime : primes s := by
    intro q hq
    obtain ⟨p,_,rfl⟩ := mem_image.mp hq
    exact p.prop
  have den := h s prime
  have e : (∑ p ∈ s, 1/(p:ℝ)) = ∑ p ∈ u, 1/((p:ℕ):ℝ) :=
    sum_image (fun _ _ _ _ he => Subtype.ext he)
  rw [← e, le_div_iff₀ pos,mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_right den (sum_nonneg (fun _ _ => by positivity)))
  exact (reciprocal_density prime).trans (sub_le_self _ (density_pos prime).le)

/-- Any small target density for ordinary integers is obtained by
excluding some fixed finite list of prime factors. -/
theorem thin_rough {δ : ℝ} (pos : 0 < δ) :
    ∃ (s : Finset ℕ) (L : ℕ), primes s ∧ Thin δ L (clear s) := by
  obtain ⟨s,hp,sm⟩ := tiny_density pos
  have d := sub_pos.mpr sm
  obtain ⟨L,ge⟩ := exists_nat_gt ((err s / (δ-density s))^2)
  refine ⟨s,L,hp,?_⟩
  intro n hn
  have e : sift s n = (Ioc 0 n).filter (clear s) := by
    simp only [sift,Nat.floor_natCast]
  rw [← e]
  have high : err s / (δ-density s) ≤ √(n:ℝ) :=
    Real.le_sqrt_of_sq_le (ge.le.trans (by exact_mod_cast hn))
  have est := mul_le_mul_of_nonneg_left ((div_le_iff₀ d).mp high) (Real.sqrt_nonneg (n:ℝ))
  rw [← mul_assoc,Real.mul_self_sqrt (by positivity)] at est
  have ub := (abs_le.mp (discrepancy hp (by positivity : 0 ≤ (n:ℝ)))).2
  linarith only [est,ub]
end
end PrimeStream.Sieve

namespace PrimeStream.Sieve
open Finset Packing Filter
noncomputable section
open scoped Classical

def rough (s : Finset ℕ) (N : ℕ) := (values N).filter (clear s)
def early (j N : ℕ) := values 3 ∪ (spoilt j N).image (fun k => v (k+3))
def smallTimes (T N : ℕ) := (appeared N ×ˢ Ioc 0 T).image (fun b => b.1*b.2)

lemma values_size (N : ℕ) : (values N).card = N := by
  rw [values,card_image_of_injective _ v_inj,card_range]

lemma before_bound (j N : ℕ) : (early j N).card ≤ 3+(spoilt j N).card := by
  apply le_trans (card_union_le _ _)
  exact Nat.add_le_add (values_size _).le card_image_le

lemma large_step {j N z : ℕ} (hz : z ∈ values N) (old : z ∉ early j N) :
    ∃ k, k+3 < N ∧ z = v (k+3) ∧ safe j k := by
  obtain ⟨i,h,m⟩ := mem_image.mp hz
  have small := mem_range.mp h
  have le : 3 ≤ i := by
    by_contra! e
    exact old (mem_union_left _ (mem_image.mpr ⟨i,mem_range.mpr e,m⟩))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' le
  refine ⟨k,small,m.symm,?_⟩
  by_contra nope
  exact old (mem_union_right _ (mem_image.mpr ⟨k,mem_filter.mpr
    ⟨mem_range.mpr (by omega),small,nope⟩,m⟩))

lemma split_estimate (Z E H : Finset ℕ) :
    (Z.card:ℝ) ≤ (E.card:ℝ) + H.card + ((Z \ (E ∪ H)).card:ℝ) := by
  have sub : Z ⊆ (E ∪ H) ∪ (Z \ (E ∪ H)) := by
    intro x h
    by_cases y : x ∈ E ∪ H
    · exact mem_union_left _ y
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,y⟩)
  have hc : Z.card ≤ E.card + H.card + (Z \ (E ∪ H)).card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  exact_mod_cast hc

theorem rough_bound {j A L T : ℕ} {d : ℝ} {s : Finset ℕ} (lev : Level A j)
    (hd : 0 ≤ d) (thin : Thin d L (clear s)) (tl : L ≤ T) (large : 2^(j^8) ≤ T) (N : ℕ) :
    ((rough s N).card:ℝ) ≤ ((3:ℝ) + (spoilt j N).card) + (appeared N).card*(T:ℝ)
      + 10*d*((A*j:ℕ):ℝ)^2*N := by
  let Z := rough s N \ (early j N ∪ smallTimes T N)
  have sm : (smallTimes T N).card ≤ (appeared N).card*T := by
    apply le_trans card_image_le
    rw [card_product,Nat.card_Ioc,Nat.sub_zero]
  apply le_trans (split_estimate _ (early j N) (smallTimes T N))
  apply add_le_add (add_le_add (by exact_mod_cast before_bound j N) (by exact_mod_cast sm))
  apply thin_outputs hd thin thin
  intro z hz
  obtain ⟨hr,mem⟩ := mem_sdiff.mp hz
  obtain ⟨hit,clearZ⟩ := mem_filter.mp hr
  obtain ⟨k,time,zv,ok⟩ := large_step hit (fun e => mem (mem_union_left _ e))
  obtain ⟨r,pr,dx,div⟩ := common k
  obtain ⟨t,e⟩ := div
  have eq := zv.trans e
  have pos : 0 < t := Nat.pos_of_ne_zero fun he =>
    (positive _).ne' (e.trans (by rw [he,mul_zero]))
  have seen : r ∈ appeared N := mem_biUnion.mpr ⟨k+1,mem_range.mpr (by omega),
    Nat.mem_primeFactors.mpr ⟨pr,dx,(positive _).ne'⟩⟩
  have ge : T ≤ t := by
    by_contra! less
    exact mem (mem_union_right _ (mem_image.mpr ⟨(r,t),
      mem_product.mpr ⟨seen,mem_Ioc.mpr ⟨pos,less.le⟩⟩,eq.symm⟩))
  refine ⟨k,r,t,time,zv,pr,dx,eq,tl.trans ge,?_,clearZ,vacancy lev ok.1 ok.2 (large.trans ge)⟩
  intro p hp dp
  exact clearZ p hp (eq.symm ▸ dvd_mul_of_dvd_right dp r)
end
end PrimeStream.Sieve

namespace PrimeStream.Sieve
open Finset Filter Packing
noncomputable section
open scoped Classical

lemma late_constant (c : ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c ≤ ε*n := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (eventually_ge_atTop (c/ε))] with n hn
  rw [mul_comm]
  exact (div_le_iff₀ pos).mp hn

/-- For each target error one finite set of primes suffices to hit all
but that fraction of the values, on every sufficiently long prefix. -/
theorem rare_rough {δ : ℝ} (pos : 0 < δ) :
    ∃ s : Finset ℕ, primes s ∧
      ∀ᶠ N : ℕ in atTop, ((rough s N).card:ℝ) ≤ δ*N := by
  let e := δ/4
  have ep : 0 < e := by unfold e; positivity
  obtain ⟨A,j,hj,hbad⟩ := choose_level ep
  let D : ℝ := ((A*j:ℕ):ℝ)
  have dp : 0 < D := by
    have x := hj.1
    have y : 0 < j := lt_of_lt_of_le (by decide) hj.2.1
    unfold D
    positivity
  let d := e/(10*D^2)
  have hp : 0 < d := by unfold d; positivity
  obtain ⟨s,L,prime,thin⟩ := thin_rough hp
  let T := max L (2^(j^8))
  have lg : 2^(j^8) ≤ T := le_max_right _ _
  have tr : (0:ℝ) < T := by exact_mod_cast lt_of_lt_of_le (by positivity) lg
  refine ⟨s,prime,?_⟩
  filter_upwards [sparse_births (show 0 < e/T by positivity), late_constant 3 ep]
    with N small late
  have a : ((appeared N).card:ℝ) * T ≤ e*N := by
    apply le_trans (mul_le_mul_of_nonneg_right small tr.le)
    exact le_of_eq (by field_simp)
  have b : 10*d*D^2*N = e*N := by unfold d; field_simp
  refine (rough_bound hj hp.le thin (le_max_left _ _) lg N).trans ?_
  change (3+(spoilt j N).card:ℝ) + (appeared N).card*(T:ℝ) + 10*d*D^2*N ≤ δ*N
  have eh : e*N + e*N + e*N + e*N = δ*N := by unfold e; ring
  linarith only [a,b,hbad N,late,eh]
end
end PrimeStream.Sieve

namespace PrimeStream.Sieve
open Finset Packing
noncomputable section
open scoped Classical

/-- At a good step we can try any prime divisor of the first
predecessor, whether or not it actually divides the output. -/
lemma trial {A j r N k t : ℕ} (lev : Level A j) (time : k+3 < N)
    (ok : safe j k) (pr : r.Prime) (d : r ∣ v (k+1))
    (lg : 2^(j^8) ≤ t) (many : 2*(A*j)*N < t) :
    v (k+3) < r*t := by
  by_contra! high
  have sub : asked k t r ⊆ values N := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨i,cx,cy⟩ := mem_filter.mp hu
    obtain ⟨pos,le⟩ := mem_Ioc.mp i
    have lt : u*r < v (k+3) := by
      refine lt_of_lt_of_le ?_ high
      rw [mul_comm r]
      exact Nat.mul_lt_mul_of_pos_right (by omega) pr.pos
    have old : ¬unused (k+3) (u*r) :=
      fun h => (not_le_of_gt lt) ((greedy k).2 _ (multiple_rule pr d (adjacent (k+1)) cx cy) h)
    unfold unused at old
    push Not at old
    obtain ⟨i,hi,eq⟩ := old
    exact mem_image.mpr ⟨i,mem_range.mpr (hi.trans time),eq⟩
  have card : (asked k t r).card = (candidates k t).card :=
    card_image_of_injective _ fun _ _ h => Nat.eq_of_mul_eq_mul_right pr.pos h
  have m := card_le_card sub
  rw [card, values_size] at m
  exact (not_le_of_gt many)
    ((vacancy lev ok.1 ok.2 lg).trans (Nat.mul_le_mul_left _ m))

def high (C N : ℕ) := (range N).filter (fun i => C*N < v i)

theorem height_count {A j N : ℕ} {s : Finset ℕ} (h : Level A j) (ps : primes s)
    (lg : 2^(j^8) ≤ N) :
    (high (s.sup id * (2*(A*j)+1)) N).card ≤
      3+(spoilt j N).card+(rough s N).card := by
  let C := s.sup id * (2*(A*j)+1)
  let I := high C N
  let F := I.filter (fun i => v i ∈ early j N)
  let G := I.filter (fun i => v i ∉ early j N)
  have eq : F.card+G.card = I.card := card_filter_add_card_filter_not _
  have fst : F.card ≤ (early j N).card :=
    card_le_card_of_injOn v (fun _ h => (mem_filter.mp h).2) v_inj.injOn
  have snd : G.card ≤ (rough s N).card := by
    apply card_le_card_of_injOn (fun i => v (i-2)) _ _
    · intro i hi
      obtain ⟨it,free⟩ := mem_filter.mp hi
      obtain ⟨m,lt⟩ := mem_filter.mp it
      obtain ⟨k,time,e,ok⟩ := large_step (mem_image_of_mem v m) free
      have ei := v_inj e
      subst i
      have a : k+3-2 = k+1 := by omega
      change v (k+3-2) ∈ rough s N
      rw [a]
      refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_range.mpr (by omega)),?_⟩
      intro r hr d
      let t := (2*(A*j)+1)*N
      have po := lt_of_lt_of_le (by positivity : 0 < 2^(j^8)) lg
      have many : 2*(A*j)*N < t := by unfold t; rw [add_mul,one_mul]; omega
      have big : 2^(j^8) ≤ t :=
        lg.trans (Nat.le_mul_of_pos_left N (by positivity))
      have win := trial h time ok (ps r hr) d big many
      have ub : r * t ≤ C*N := by
        unfold C t
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_sup (f:=id) hr))
      exact (not_le_of_gt lt) (win.le.trans ub)
    · intro i hi b hb eq
      have gi (x : ℕ) (hx : x ∈ G) : 3 ≤ x := by
        obtain ⟨m,nn⟩ := mem_filter.mp hx
        obtain ⟨_,_,e,_⟩ := large_step (mem_image_of_mem v (mem_filter.mp m).1) nn
        have := v_inj e
        omega
      have a := gi i hi
      have d := gi b hb
      have k : i-2 = b-2 := v_inj eq
      omega
  exact eq.ge.trans (Nat.add_le_add (fst.trans (before_bound _ _)) snd)
end
end PrimeStream.Sieve

namespace PrimeStream.Sieve
open Finset Filter Packing OMA.S_oeis_a256224
noncomputable section

/-- Tightness of all normalized empirical distributions of A256224.
One cutoff works at every sufficiently large prefix length, chosen
before that length is specified. No hypothesis on missing terms. -/
theorem tight : ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ᶠ N : ℕ in atTop,
    (((range N).filter (fun i => C*N < a (i+1))).card:ℝ) ≤ ε*N := by
  intro ε pos
  let δ := ε/3
  have p : 0 < δ := by unfold δ; positivity
  obtain ⟨A,j,lev,ok⟩ := choose_level p
  obtain ⟨s,ps,few⟩ := rare_rough p
  let C := s.sup id * (2*(A*j)+1)
  refine ⟨C,?_⟩
  filter_upwards [eventually_ge_atTop (2^(j^8)),few,late_constant 3 p] with N lg f hc
  have cap : ((high C N).card:ℝ) ≤ 3+((spoilt j N).card:ℝ)+(rough s N).card := by
    exact_mod_cast height_count lev ps lg
  have eq : (range N).filter (fun i => C*N < a (i+1)) = high C N := by
    ext i
    simp only [high,mem_filter,original]
  rw [eq]
  have z := ok N
  unfold δ at z f hc
  linarith only [cap,z,f,hc]

end
end PrimeStream.Sieve

namespace PrimeStream.Clean
open Finset Filter Sieve OMA.S_oeis_a256224
noncomputable section
open scoped Classical

def weight (S : Finset ℕ) : ℝ := ∑ p ∈ S, 1/(p:ℝ)

lemma weight_nonneg (S : Finset ℕ) : 0 ≤ weight S :=
  sum_nonneg fun _ _ => by positivity

def hits (W : Finset ℕ) (p : ℕ) := W.filter (p ∣ ·)

lemma grid_floor {p : ℕ} (hp : 0 < p) (V : ℕ) :
    (V:ℝ)/p ≤ ((hits (Ioc 0 V) p).card:ℝ)+1 := by
  have he : hits (Ioc 0 V) p =
      (range V.succ).filter fun k => k ≠ 0 ∧ p ∣ k := by
    ext k
    simp only [hits,mem_filter, mem_Ioc, mem_range, Nat.lt_succ_iff,Nat.pos_iff_ne_zero]
    tauto
  rw [he, Nat.card_multiples']
  apply (div_le_iff₀ (by positivity : 0 < (p:ℝ))).mpr
  have h : V ≤ (V/p+1)*p := by
    have b := Nat.mod_lt V hp
    have c := Nat.mod_add_div V p
    rw [Nat.add_mul,Nat.one_mul,mul_comm (V/p)]
    omega
  exact_mod_cast h

lemma grid_pair {T : Finset ℕ} {V p q : ℕ} (hT : T ⊆ Ioc 0 V)
    (hp : p.Prime) (hq : q.Prime) :
    ((hits T p ∩ hits T q).card:ℝ) ≤
       (if p = q then (V:ℝ)/p else 0) + (V:ℝ)/p/q := by
  by_cases e : p = q
  · rw [if_pos e,←e, inter_self]
    have h : hits T p ⊆ hits (Ioc 0 V) p :=
      filter_subset_filter _ hT
    exact le_trans (Nat.cast_le.mpr (card_le_card h)) <|
      le_trans (mult_card p V) (le_add_of_nonneg_right (by positivity))
  rw [if_neg e,zero_add]
  have cop := hp.coprime_iff_not_dvd.mpr
    (fun d => e ((Nat.prime_dvd_prime_iff_eq hp hq).mp d))
  have h : hits T p ∩ hits T q ⊆ hits (Ioc 0 V) (p*q) := by
    intro z hz
    obtain ⟨i,j⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨hT (mem_filter.mp i).1,
      cop.mul_dvd_of_dvd_of_dvd (mem_filter.mp i).2 (mem_filter.mp j).2⟩
  apply le_trans (Nat.cast_le.mpr (card_le_card h))
  apply le_trans (mult_card (p*q) V)
  rw [Nat.cast_mul,div_div]

lemma grid_variance {T S : Finset ℕ} {V : ℕ} (hT : T ⊆ Ioc 0 V) (ps : primes S) :
    (∑ p ∈ S, ((hits T p).card:ℝ))^2 ≤
      (T.card:ℝ)*((V:ℝ)*weight S + (V:ℝ)*weight S^2) := by
  apply le_trans (Packing.overlap T S (hits T) (fun _ _ => filter_subset _ _))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ p ∈ S, ∑ q ∈ S, ((if p=q then (V:ℝ)/p else 0) + (V:ℝ)/p/q) :=
      sum_le_sum fun p hp => sum_le_sum fun q hq => grid_pair hT (ps p hp) (ps q hq)
    _ = _ := by
      have h (p : ℕ) (hp : p ∈ S) :
          (∑ q ∈ S, ((if p=q then (V:ℝ)/p else 0) + (V:ℝ)/p/q)) =
            (V:ℝ)*(1/p)+(V:ℝ)*(1/p)*weight S := by
        rw [sum_add_distrib,sum_ite_eq,if_pos hp,weight,mul_sum]
        simp only [div_eq_mul_inv,one_mul]
      rw [sum_congr rfl h,sum_add_distrib,←sum_mul,←mul_sum]
      unfold weight
      ring

lemma grid_algebra {v w n m L d : ℝ}
    (hv : 0 < v) (hw : 0 ≤ w) (hl : 0 < L)
    (fst : v*L ≤ n+m+d) (snd : n^2 ≤ (v-w)*(v*L+v*L^2)) :
    w*L ≤ 2*m+2*d+v := by
  have u : 2*n ≤ 2*v*L-w*L+v := by
    apply le_of_mul_le_mul_left _ (mul_pos hv hl)
    nlinarith only [snd,sq_nonneg (n-v*L),show 0 ≤ w*v*L by positivity]
  linarith only [u,fst]

/-- First and second moments on all integers through V force an
arbitrary exceptional set to meet a heavy family of primes. -/
theorem grid_count {W S : Finset ℕ} {V : ℕ} (hW : W ⊆ Ioc 0 V)
    (ps : primes S) (pv : 0 < V) (pw : 0 < weight S) :
    (W.card:ℝ)*weight S ≤
      2*(∑ p ∈ S, ((hits W p).card:ℝ)) + 2*(S.card:ℝ) + V := by
  let T := Ioc 0 V \ W
  have bound := grid_variance (T:=T) (V:=V) sdiff_subset ps
  have he : (T.card:ℝ) = V-(W.card:ℝ) := by
    apply eq_sub_of_add_eq
    have eq := card_sdiff_add_card_eq_card hW
    rw [Nat.card_Ioc, Nat.sub_zero] at eq
    exact_mod_cast eq
  rw [he] at bound
  apply grid_algebra (by positivity) (by positivity) pw _ bound
  have vol : (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) := by simp
  rw [weight,mul_sum,vol,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro p hp
  rw [mul_one_div]
  have partition : (hits T p).card + (hits W p).card = (hits (Ioc 0 V) p).card := by
    have sub : hits W p ⊆ hits (Ioc 0 V) p := filter_subset_filter _ hW
    have eq : hits T p = hits (Ioc 0 V) p \ hits W p := by
      ext n
      simp only [hits,T,mem_filter,Finset.mem_sdiff]
      tauto
    rw [eq,card_sdiff_add_card_eq_card sub]
  rw [←Nat.cast_add,partition]
  exact grid_floor (ps p hp).pos V

lemma weight_mono {T S : Finset ℕ} (h : T ⊆ S) : weight T ≤ weight S :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

/-- One arbitrarily heavy finite menu of primes away from a fixed cutoff. -/
theorem weight_large (F : Finset ℕ) (B : ℝ) :
    ∃ Q : Finset ℕ, primes Q ∧ Disjoint Q F ∧ B < weight Q := by
  by_contra! h
  apply Nat.Primes.not_summable_one_div
  apply summable_of_sum_le (c:=B+weight F) (by intro x; dsimp; positivity)
  intro U
  let S := U.image (fun p : Nat.Primes => p.val)
  have ps : primes S := by
    intro q hq
    obtain ⟨p,_,rfl⟩ := mem_image.mp hq
    exact p.property
  have ss : weight S = ∑ p ∈ U, 1 / ((p:ℕ):ℝ) := by
    unfold S weight
    rw [sum_image]
    intro x _ y _ eq
    exact Subtype.ext eq
  rw [←ss]
  have hj := h (S \ (S ∩ F)) (fun p hp => ps p (Finset.mem_sdiff.mp hp).1)
      (by
        apply disjoint_left.mpr
        intro p hq hf
        have hm := Finset.mem_sdiff.mp hq
        exact hm.2 (mem_inter.mpr ⟨hm.1,hf⟩))
  have g : weight (S \ (S ∩ F)) + weight (S ∩ F) = weight S :=
    sum_sdiff inter_subset_left
  exact (le_of_eq g.symm).trans (add_le_add hj (weight_mono inter_subset_right))

def met (Q X : Finset ℕ) := Q.filter (fun p => ∃ x ∈ X, p ∣ x)

theorem heavy_met {C N : ℕ} {Q X : Finset ℕ} {γ L : ℝ}
    (ps : primes Q) (size : L + ((C:ℝ)+1)/γ < weight Q)
    (hg : 0 < γ) (pp : 0 < C) (pn : 0 < N)
    (large : 2*Q.card ≤ N) (low : γ*N ≤ (X.card:ℝ))
    (sub : X ⊆ Ioc 0 (C*N)) :
    L < weight (met Q X) := by
  let R := Q \ met Q X
  have h : weight R ≤ ((C:ℝ)+1)/γ := by
    apply (le_div_iff₀ hg).mpr
    rcases (weight_nonneg R).eq_or_lt with hz|hz
    · rw [←hz,zero_mul]
      positivity
    have h0 := grid_count sub (S:=R) (fun p hp => ps p (Finset.mem_sdiff.mp hp).1)
      (Nat.mul_pos pp pn) hz
    have zero : ∀ p ∈ R, ((hits X p).card:ℝ) = 0 := by
      intro p hp
      obtain ⟨hq,hm⟩ := Finset.mem_sdiff.mp hp
      have emp : hits X p = ∅ := eq_empty_of_forall_notMem fun x hx => by
        obtain ⟨a,b⟩ := mem_filter.mp hx
        exact hm (mem_filter.mpr ⟨hq,x,a,b⟩)
      simp [emp]
    rw [sum_eq_zero zero,Nat.cast_mul] at h0
    have n : 2*(R.card:ℝ) ≤ N := by
      exact_mod_cast (Nat.mul_le_mul_left 2 (card_le_card
        (show R ⊆ Q from sdiff_subset))).trans large
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (N:ℝ))
    linarith only [n,h0,mul_le_mul_of_nonneg_right low hz.le]
  have eq : weight R + weight (met Q X) = weight Q := sum_sdiff (filter_subset _ _)
  linarith only [h,size,eq]

theorem grid_small {W S : Finset ℕ} {V H D e : ℝ} (ps : primes S)
    (pw : 1 ≤ weight S) (hV : 0 ≤ V) (size : V ≤ e*weight S)
    (ph : 0 ≤ H) (pd : 0 ≤ D)
    (sub : W ⊆ Ioc 0 ⌊V⌋₊)
    (cost : ∀ p ∈ S, ((hits W p).card:ℝ) ≤ H*(1/p)+D) :
    (W.card:ℝ) ≤ 2*H+2*(S.card:ℝ)*(D+1)+e := by
  have pe : 0 ≤ e := nonneg_of_mul_nonneg_left (hV.trans size) (by linarith)
  by_cases hv : 0 < ⌊V⌋₊
  · have base := grid_count sub ps hv (by linarith)
    have ss : (∑ p ∈ S, ((hits W p).card:ℝ)) ≤ H*weight S + (S.card:ℝ)*D := by
      rw [weight,mul_sum]
      simpa only [sum_add_distrib,sum_const,nsmul_eq_mul] using (sum_le_sum cost)
    have scale := mul_le_mul_of_nonneg_left pw (show 0 ≤ (S.card:ℝ)*(D+1) by positivity)
    apply le_of_mul_le_mul_right _ (by linarith only [pw] : 0 < weight S)
    linarith only [base,ss,scale,(Nat.floor_le hV).trans size]
  have q := card_le_card sub
  rw [Nat.card_Ioc,Nat.sub_zero] at q
  have hw : W.card = 0 := by omega
  rw [hw,Nat.cast_zero]
  positivity

theorem variance_unit {C N : ℕ} {Q X : Finset ℕ} {γ a m V : ℝ}
    (ps : primes Q) (size : (1/a/γ+1)+((C:ℝ)+1)/γ < weight Q)
    (hg : 0 < γ) (pp : 0 < C) (pn : 0 < N)
    (large : 2*Q.card ≤ N) (low : γ*N ≤ (X.card:ℝ))
    (sub : X ⊆ Ioc 0 (C*N)) (ha : 0 < a) (hm : m ≤ N) (v : V ≤ m / a) :
    1 ≤ weight (met Q X) ∧ V ≤ (γ*N)*weight (met Q X) := by
  have l := (heavy_met ps size hg pp pn large low sub).le
  have k : 1/a/γ ≤ weight (met Q X) := by linarith only [l]
  constructor
  · exact le_trans (by linarith [show 0 ≤ 1/a/γ by positivity]) l
  calc
    V ≤ (N:ℝ)/a := v.trans (div_le_div_of_nonneg_right hm ha.le)
    _ = γ*N*(1/a/γ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left k (by positivity)

def mask (F : Finset ℕ) (n : ℕ) := F.filter (· ∣ n)
def box (F A : Finset ℕ) (x : ℝ) :=
  (Ioc 0 ⌊x⌋₊).filter fun n => mask F n = A
def mass (F A : Finset ℕ) : ℝ :=
  ∏ p ∈ F, (if p ∈ A then 1/(p:ℝ) else 1-1/(p:ℝ))

lemma mass_pos {F : Finset ℕ} (ps : primes F) (A : Finset ℕ) :
    0 < mass F A := by
  apply prod_pos
  intro p hp
  have h : (1:ℝ) < p := by exact_mod_cast (ps p hp).one_lt
  split
  · positivity
  · rw [sub_pos,div_lt_iff₀ (by positivity : 0 < (p:ℝ)),one_mul]
    exact h

lemma mass_le {F : Finset ℕ} (ps : primes F) (A : Finset ℕ) :
    mass F A ≤ 1 := by
  apply prod_le_one
  · intro p hp
    have h : (1:ℝ) < p := by exact_mod_cast (ps p hp).one_lt
    split
    · positivity
    · rw [sub_nonneg,div_le_iff₀ (by positivity : 0 < (p:ℝ)),one_mul]
      exact h.le
  intro p hp
  have h : (1:ℝ) < p := by exact_mod_cast (ps p hp).one_lt
  split
  · rw [div_le_iff₀ (by positivity : 0 < (p:ℝ)),one_mul]
    exact h.le
  · exact sub_le_self _ (by positivity)

lemma mem_box {F A : Finset ℕ} {x : ℝ} (hx : 0 ≤ x) {z : ℕ} :
    z ∈ box F A x ↔ 0 < z ∧ (z:ℝ) ≤ x ∧ mask F z = A := by
  simp only [box,mem_filter,mem_Ioc,Nat.le_floor_iff hx,and_assoc]

lemma mask_mul {F : Finset ℕ} {p : ℕ} (ps : primes F) (hp : p.Prime) (out : p ∉ F)
    (z : ℕ) : mask F (z*p) = mask F z := by
  ext s
  simp only [mask,mem_filter]
  constructor
  · rintro ⟨i,e⟩
    refine ⟨i,?_⟩
    rcases (ps s i).dvd_mul.mp e with a|a
    · exact a
    exact (out ((Nat.prime_dvd_prime_iff_eq (ps s i) hp).mp a ▸ i)).elim
  · rintro ⟨i,d⟩
    exact ⟨i,dvd_mul_of_dvd_left d p⟩

lemma scaled_box {F : Finset ℕ} {p : ℕ} (ps : primes F) (hp : p.Prime) (out : p ∉ F)
    (A : Finset ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ((box F A x).filter (p ∣ ·)).card = (box F A (x/p)).card := by
  have ep : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have eq : (box F A x).filter (p ∣ ·) = (box F A (x/p)).image (· * p) := by
    ext n
    constructor
    · intro hn
      obtain ⟨h,d⟩ := mem_filter.mp hn
      obtain ⟨a,sm,ma⟩ := (mem_box hx).mp h
      refine mem_image.mpr ⟨n/p,(mem_box (by positivity : 0 ≤ x/p)).mpr ?_, Nat.div_mul_cancel d⟩
      refine ⟨Nat.div_pos (Nat.le_of_dvd a d) hp.pos,?_,?_⟩
      · rwa [le_div_iff₀ ep,← Nat.cast_mul,Nat.div_mul_cancel d]
      · rwa [← mask_mul ps hp out,Nat.div_mul_cancel d]
    · intro hn
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
      obtain ⟨pa,small,ok⟩ := (mem_box (by positivity : 0 ≤ x/p)).mp ha
      refine mem_filter.mpr ⟨(mem_box hx).mpr ⟨Nat.mul_pos pa hp.pos,?_,?_⟩,dvd_mul_left _ _⟩
      · rw [Nat.cast_mul]
        exact (le_div_iff₀ ep).mp small
      rwa [mask_mul ps hp out]
  rw [eq,card_image_of_injective]
  exact fun _ _ he => Nat.eq_of_mul_eq_mul_right hp.pos he

lemma mask_insert {F A : Finset ℕ} {p : ℕ} (hp : p ∉ F)
    (n : ℕ) :
    mask (insert p F) n = A ↔ mask F n = A.erase p ∧ (p ∣ n ↔ p ∈ A) := by
  have h : (mask (insert p F) n).erase p = mask F n := by
    ext s
    by_cases e : s = p
    · simp [e,mask,hp]
    simp [mask,e]
  constructor
  · intro eq
    refine ⟨by rw [←eq,h], ?_⟩
    rw [←eq]
    simp [mask]
  · rintro ⟨eq,m⟩
    rw [←h] at eq
    ext s
    by_cases e : s = p
    · simp [e,mask,m]
    have := (Finset.ext_iff.mp eq) s
    simpa [e] using this

lemma mass_step {F : Finset ℕ} {p : ℕ} (hp : p ∉ F) (A : Finset ℕ) :
    mass (insert p F) A = (if p ∈ A then 1/(p:ℝ) else 1-1/(p:ℝ)) *
      mass F (A.erase p) := by
  unfold mass
  rw [prod_insert hp]
  congr 1
  apply prod_congr rfl
  intro q hq
  have hn : q ≠ p := fun e => hp (e ▸ hq)
  simp [hn]

theorem mass_ratio {F A : Finset ℕ} {p : ℕ} (hp : p ∈ F) (a : p ∈ A)
    (pp : p.Prime) : mass F (A.erase p) = ((p:ℝ)-1)*mass F A := by
  have r := mass_step (F:=F.erase p) (notMem_erase p F) A
  have s := mass_step (F:=F.erase p) (notMem_erase p F) (A.erase p)
  rw [insert_erase hp, if_pos a] at r
  rw [insert_erase hp, if_neg (notMem_erase _ _),erase_idem] at s
  have h : 0 < (p:ℝ) := by exact_mod_cast pp.pos
  rw [s,r]
  field_simp

lemma box_error {F A : Finset ℕ} (ps : primes F) (sub : A ⊆ F) {x : ℝ} (hx : 0 ≤ x) :
    |((box F A x).card:ℝ)-x*mass F A| ≤ 2^F.card := by
  induction F using Finset.induction_on generalizing A x with
  | empty =>
    have ha : A = ∅ := Finset.Subset.antisymm sub (empty_subset _)
    simpa [ha,box,mask,mass] using
      (show |(⌊x⌋₊:ℝ)-x| ≤ 1 from
        abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one x],by linarith [Nat.floor_le hx]⟩)
  | @insert p F out ih =>
    have hp := ps p (mem_insert_self _ _)
    have h : primes F := fun s hs => ps s (mem_insert_of_mem hs)
    have sub' : A.erase p ⊆ F := by
      intro s hs
      exact (mem_insert.mp (sub (mem_erase.mp hs).2)).resolve_left (mem_erase.mp hs).1
    have ep : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have h1 := ih h sub' hx
    have h2 := ih h sub' (by positivity : 0 ≤ x/p)
    rw [card_insert_of_notMem out,pow_succ,mass_step out]
    by_cases he : p ∈ A
    · have eq : box (insert p F) A x = (box F (A.erase p) x).filter (p ∣ ·) := by
        ext n
        simp only [box,mem_filter,mask_insert out, he]
        tauto
      rw [if_pos he,eq,scaled_box h hp out _ hx,←mul_assoc,mul_one_div]
      exact h2.trans (by linarith [abs_nonneg ((↑(box F (A.erase p) (x/p)).card:ℝ)-x/p*mass F (A.erase p))])
    have eq : box (insert p F) A x =
        (box F (A.erase p) x).filter (fun n => ¬p ∣ n) := by
      ext n
      simp only [box,mem_filter,mask_insert out,he]
      tauto
    have s := card_filter_add_card_filter_not (s:=box F (A.erase p) x) (p ∣ ·)
    rw [scaled_box h hp out _ hx,←eq] at s
    have ss : ((box F (A.erase p) (x/p)).card:ℝ) + (box (insert p F) A x).card =
        (box F (A.erase p) x).card := by exact_mod_cast s
    rw [if_neg he]
    have expr : x * ((1-1/(p:ℝ))*mass F (A.erase p)) =
        x*mass F (A.erase p)-x/p*mass F (A.erase p) := by ring
    rw [expr]
    rcases abs_le.mp h1 with ⟨s1,s2⟩
    rcases abs_le.mp h2 with ⟨s3,s4⟩
    apply abs_le.mpr
    constructor <;> linarith

def panel (j : ℕ) := thru ((2*j)^10)
theorem panel_prime (j : ℕ) : primes (panel j) := thru_prime _

def fit (F β : Finset ℕ) (x y : ℕ) : Prop :=
  (mask F x ∩ β).card ≤ 1 ∧ mask F y ∩ β = ∅

lemma fit_of_rule {F : Finset ℕ} (ps : primes F) {x y z : ℕ} (px : 0 < x)
    (pz : 0 < z) (hr : rule x y z) : fit F (mask F z) x y := by
  constructor
  · have eq := isPrimePow_iff_card_primeFactors_eq_one.mp hr.1
    rw [Nat.primeFactors_gcd px.ne' pz.ne'] at eq
    apply le_trans _ eq.le
    apply card_le_card
    intro p hp
    obtain ⟨hx,hz⟩ := mem_inter.mp hp
    obtain ⟨i,d⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨ps p i,d,px.ne'⟩,
      Nat.mem_primeFactors.mpr ⟨ps p i,(mem_filter.mp hz).2,pz.ne'⟩⟩
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨hy,hz⟩ := mem_inter.mp hp
  obtain ⟨i,d⟩ := mem_filter.mp hy
  exact (ps p i).not_dvd_one (hr.2.gcd_eq_one ▸
    Nat.dvd_gcd d (mem_filter.mp hz).2)

lemma fit_sub {F α β : Finset ℕ} {x y : ℕ} (h : fit F α x y) (sub : β ⊆ α) :
    fit F β x y := by
  constructor
  · apply le_trans _ h.1
    apply card_le_card
    intro p hp
    exact mem_inter.mpr ⟨(mem_inter.mp hp).1,sub (mem_inter.mp hp).2⟩
  apply eq_empty_of_forall_notMem
  intro p hp
  have hx := mem_inter.mp hp
  have : p ∈ mask F y ∩ α := mem_inter.mpr ⟨hx.1,sub hx.2⟩
  rw [h.2] at this
  exact notMem_empty _ this

lemma cut_inter {j x u : ℕ} (px : 0 < x) (pu : 0 < u)
    (h : ∀ p ∈ far (2*j) x, ¬p ∣ u) :
    x.primeFactors ∩ u.primeFactors = mask (panel j) x ∩ mask (panel j) u := by
  ext p
  constructor
  · intro hp
    obtain ⟨xi,ui⟩ := mem_inter.mp hp
    obtain ⟨P,X,_⟩ := Nat.mem_primeFactors.mp xi
    have U := (Nat.mem_primeFactors.mp ui).2.1
    have A : p ∈ panel j := mem_thru.mpr ⟨le_of_not_gt
      (fun b => h p (mem_filter.mpr ⟨xi,b⟩) U), P⟩
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨A,X⟩, mem_filter.mpr ⟨A,U⟩⟩
  intro hp
  obtain ⟨hx,hu⟩ := mem_inter.mp hp
  obtain ⟨i,d⟩ := mem_filter.mp hx
  have P := panel_prime j p i
  exact mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨P,d,px.ne'⟩,
    Nat.mem_primeFactors.mpr ⟨P,(mem_filter.mp hu).2,pu.ne'⟩⟩

lemma coprime_of_no_inter {x u : ℕ} (px : 0 < x) (pu : 0 < u)
    (eq : x.primeFactors ∩ u.primeFactors = ∅) : x.Coprime u := by
  by_contra bad
  obtain ⟨p,hp,hx,hu⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have : p ∈ x.primeFactors ∩ u.primeFactors := mem_inter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hx,px.ne'⟩,Nat.mem_primeFactors.mpr ⟨hp,hu,pu.ne'⟩⟩
  rw [eq] at this
  exact notMem_empty _ this

def clouds (j x y : ℕ) := far (2*j) x ∪ far (2*j) y
def blocked (j x y : ℕ) (β : Finset ℕ) (V : ℝ) :=
  (clouds j x y).biUnion fun p => (box (panel j) β V).filter (p ∣ ·)

lemma rule_or {j x y u : ℕ} {β : Finset ℕ} {V : ℝ} (hV : 0 ≤ V)
    (px : 0 < x) (py : 0 < y) (hxy : fit (panel j) β x y)
    (hu : u ∈ box (panel j) β V) (no : u ∉ blocked j x y β V) :
    (0 < (mask (panel j) x ∩ β).card → rule x y u) ∧
    ((mask (panel j) x ∩ β).card = 0 → u.Coprime x ∧ u.Coprime y) := by
  obtain ⟨pu,_,m⟩ := (mem_box hV).mp hu
  have ex := cut_inter (j:=j) px pu (fun p hp d => no
    (mem_biUnion.mpr ⟨p,mem_union_left _ hp,mem_filter.mpr ⟨hu,d⟩⟩))
  have ey := cut_inter (j:=j) py pu (fun p hp d => no
    (mem_biUnion.mpr ⟨p,mem_union_right _ hp,mem_filter.mpr ⟨hu,d⟩⟩))
  rw [m] at ex ey
  have ycp := coprime_of_no_inter py pu (ey.trans hxy.2)
  constructor
  · intro pos
    refine ⟨isPrimePow_iff_card_primeFactors_eq_one.mpr ?_,ycp⟩
    rw [Nat.primeFactors_gcd px.ne' pu.ne',ex]
    exact le_antisymm hxy.1 pos
  intro eq
  exact ⟨(coprime_of_no_inter px pu (ex.trans (card_eq_zero.mp eq))).symm,ycp.symm⟩

def X (i : ℕ) := v (i-2)
def Y (i : ℕ) := v (i-1)
def good (j i : ℕ) := 3 ≤ i ∧ safe j (i-3)
def tax (j : ℕ) : ℝ := 1/((j:ℝ)^2)
def waste (j N : ℕ) : ℝ := (appeared N).card * (2:ℝ)^(panel j).card

theorem tax_pos {j : ℕ} (hj : 0 < j) : 0 < tax j := by
  unfold tax
  positivity
theorem tax_le {j : ℕ} (hj : 0 < j) : tax j ≤ 1 := by
  unfold tax
  rw [div_le_iff₀ (by positivity : 0 < (j:ℝ)^2),one_mul]
  exact one_le_pow₀ (show (1:ℝ) ≤ j by exact_mod_cast hj)
theorem waste_nonneg (j N : ℕ) : 0 ≤ waste j N := by unfold waste; positivity

theorem shift {j i : ℕ} (g : good j i) :
    (X i).Coprime (Y i) ∧ rule (X i) (Y i) (v i) ∧
    (∀ m, rule (X i) (Y i) m → unused i m → v i ≤ m) ∧
    ¬bad (2*j) (X i) ∧ ¬bad (2*j) (Y i) := by
  have h := g.1
  obtain ⟨k,rfl⟩ : ∃ k, i=k+3 := ⟨i-3,by omega⟩
  exact ⟨adjacent (k+1),(greedy k).1.1,(greedy k).2,g.2⟩

theorem clouds_bound {j i : ℕ} (hj : 0 < j) (g : good j i) :
    weight (clouds j (X i) (Y i)) ≤ tax j / 2 := by
  have h := (shift g).2.2.2
  have hx := le_of_not_gt h.1
  have hy := le_of_not_gt h.2
  push_cast at hx hy
  have hu : weight (clouds j (X i) (Y i)) ≤ tail (2*j) (X i) + tail (2*j) (Y i) := by
    have z : weight (clouds j (X i) (Y i)) +
        weight (far (2*j) (X i) ∩ far (2*j) (Y i)) =
        tail (2*j) (X i) + tail (2*j) (Y i) := sum_union_inter
    exact le_of_le_of_eq (le_add_of_nonneg_right (weight_nonneg _)) z
  refine hu.trans ?_
  unfold tax
  field_simp
  linarith only [hx,hy]

theorem clouds_size {j i N : ℕ} (hi : i < N) :
    (clouds j (X i) (Y i)).card ≤ (appeared N).card := by
  apply card_le_card
  intro p hp
  rcases mem_union.mp hp with hx|hy
  · exact mem_biUnion.mpr ⟨i-2,mem_range.mpr (by omega),(mem_filter.mp hx).1⟩
  exact mem_biUnion.mpr ⟨i-1,mem_range.mpr (by omega),(mem_filter.mp hy).1⟩

theorem blocked_bound {j i N : ℕ} {β : Finset ℕ} {V : ℝ} (hj : 0 < j)
    (hi : i < N) (g : good j i) (hs : β ⊆ panel j) (hV : 0 ≤ V) :
    ((blocked j (X i) (Y i) β V).card:ℝ) ≤
      tax j / 2 * mass (panel j) β * V + waste j N := by
  let U := clouds j (X i) (Y i)
  let F := panel j
  have mp := mass_pos (panel_prime j) β
  have pU : ∀ p ∈ U, Nat.Prime p ∧ p ∉ F := by
    intro p hp
    have z : ∀ z, p ∈ far (2*j) z → Nat.Prime p ∧ p ∉ F := by
      intro z h
      obtain ⟨iz,L⟩ := mem_filter.mp h
      exact ⟨(Nat.mem_primeFactors.mp iz).1,fun eq => L.not_ge (mem_thru.mp eq).1⟩
    exact (mem_union.mp hp).elim (z _) (z _)
  calc
    _ ≤ ∑ p ∈ U, (((box F β V).filter (p ∣ ·)).card:ℝ) := by
      unfold blocked
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ p ∈ U, ((1/(p:ℝ))*mass F β*V+2^F.card) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨pp,out⟩ := pU p hp
      rw [scaled_box (panel_prime j) pp out _ hV]
      have e : 0 < (p:ℝ) := by exact_mod_cast pp.pos
      have h := (abs_le.mp (box_error (panel_prime j) hs (by positivity : 0 ≤ V/p))).2
      change ((box (panel j) β (V/p)).card:ℝ) ≤ (1/(p:ℝ))*mass (panel j) β*V+2^(panel j).card
      rw [show (1/(p:ℝ))*mass (panel j) β*V = V/p*mass (panel j) β by ring]
      linarith only [h]
    _ = weight U * mass F β * V + (U.card:ℝ)*2^F.card := by
      rw [sum_add_distrib,←sum_mul,←sum_mul,sum_const,nsmul_eq_mul,weight]
    _ ≤ _ := by
      apply add_le_add
      · gcongr
        exact clouds_bound hj g
      unfold waste
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (clouds_size (j:=j) hi)) (by positivity)

theorem missed_incompatible {i N : ℕ} {β W : Finset ℕ} {j : ℕ}
    {V : ℝ} (g : good j i) (hi : i < N)
    (sub : W ⊆ box (panel j) β V)
    (none : ∀ w ∈ W, unused N w) (hV : 0 ≤ V) (above : V < (v i:ℝ)) :
    ∀ w ∈ W, ¬ rule (X i) (Y i) w := by
  intro w hw ok
  have alt := (shift g).2.2.1 w ok (fun t ht => none w hw t (ht.trans hi))
  exact above.not_ge ((show (v i:ℝ) ≤ w by exact_mod_cast alt).trans
    ((mem_box hV).mp (sub hw)).2.1)

theorem one_bound {j i N : ℕ} {β W : Finset ℕ} {V : ℝ} (hj : 0 < j)
    (g : good j i) (hi : i < N) (hs : β ⊆ panel j) (hV : 0 ≤ V)
    (sub : W ⊆ box (panel j) β V) (ad : fit (panel j) β (X i) (Y i))
    (no : ∀ w ∈ W, ¬rule (X i) (Y i) w)
    (pos : 0 < (mask (panel j) (X i) ∩ β).card) :
    (W.card:ℝ) ≤ tax j / 2 * mass (panel j) β * V + waste j N := by
  refine le_trans ?_ (blocked_bound hj hi g hs hV)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  by_contra bad
  exact no w hw ((rule_or hV (positive _) (positive _) ad (sub hw) bad).1 pos)

theorem zero_bound {j i N s : ℕ} {β W : Finset ℕ} {V : ℝ} (hj : 0 < j)
    (g : good j i) (hi : i < N) (hs : β ⊆ panel j) (hV : 0 ≤ V)
    (sub : W ⊆ box (panel j) β V) (ad : fit (panel j) β (X i) (Y i))
    (no : ∀ w ∈ W, ¬rule (X i) (Y i) w)
    (zero : (mask (panel j) (X i) ∩ β).card = 0)
    (sp : s.Prime) (out : s ∉ panel j) (d : s ∣ X i) :
    ((hits W s).card:ℝ) ≤ tax j / 2 * mass (panel j) β * V * (1/s) + waste j N := by
  have ss : 0 < (s:ℝ) := by exact_mod_cast sp.pos
  rw [mul_one_div,mul_div_assoc]
  refine le_trans ?_ (blocked_bound hj hi g hs (by positivity : 0 ≤ V/s))
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun w => w/s)
  · intro w hw
    obtain ⟨inW,dw⟩ := mem_filter.mp hw
    obtain ⟨pos,small,eq⟩ := (mem_box hV).mp (sub inW)
    have iu : w/s ∈ box (panel j) β (V/s) := by
      apply (mem_box (by positivity : 0 ≤ V/s)).mpr
      refine ⟨Nat.div_pos (Nat.le_of_dvd pos dw) sp.pos,?_,?_⟩
      · rwa [le_div_iff₀ ss,←Nat.cast_mul,Nat.div_mul_cancel dw]
      rwa [←mask_mul (panel_prime j) sp out,Nat.div_mul_cancel dw]
    by_contra fail
    obtain ⟨px,py⟩ := (rule_or (by positivity : 0 ≤ V/s) (positive _) (positive _)
      ad iu fail).2 zero
    have hr := multiple_rule sp d (shift g).1 px py
    rw [Nat.div_mul_cancel dw] at hr
    exact no w inW hr
  intro u hu w hw eq
  calc u = u/s*s := (Nat.div_mul_cancel (mem_filter.mp hu).2).symm
       _ = w/s*s := congrArg (fun t => t*s) eq
       _ = w := Nat.div_mul_cancel (mem_filter.mp hw).2

/-- Number of missing alternatives below V once γN large outputs
with distinct two-back positions have been retained. -/
theorem missed_large {j C N : ℕ} {β W Q R : Finset ℕ} {γ a m V : ℝ}
    (hj : 0 < j) (ps : primes Q) (dis : Disjoint Q (panel j))
    (size : (1/a/γ+1)+((C:ℝ)+1)/γ < weight Q)
    (hg : 0 < γ) (pp : 0 < C) (pn : 0 < N) (large : 2*Q.card ≤ N)
    (ha : 0 < a) (hm : m ≤ N) (vmax : V ≤ m / a) (hV : 0 ≤ V)
    (hs : β ⊆ panel j) (sub : W ⊆ box (panel j) β V)
    (none : ∀ w ∈ W, unused N w)
    (low : γ*N ≤ (R.card:ℝ))
    (valid : ∀ i ∈ R, i < N ∧ good j i ∧ fit (panel j) β (X i) (Y i) ∧
      X i ≤ C*N ∧ V < (v i:ℝ)) :
    (W.card:ℝ) ≤ tax j * mass (panel j) β * V +
      (2*(Q.card:ℝ)+1)*(waste j N+1) + γ*N := by
  have w := waste_nonneg j N
  have mp := mass_pos (panel_prime j) β
  have pt := tax_pos hj
  by_cases common : ∃ i ∈ R, 0 < (mask (panel j) (X i) ∩ β).card
  · obtain ⟨i,ir,pos⟩ := common
    obtain ⟨hi,g,ok,_,up⟩ := valid i ir
    have b := one_bound hj g hi hs hV sub ok (missed_incompatible g hi sub none hV up) pos
    linarith only [b,show 0 ≤ tax j * mass (panel j) β * V by positivity,
      show 0 ≤ (Q.card:ℝ)*(waste j N+1) by positivity,
      show 0 ≤ γ*N by positivity]
  let U := R.image X
  let S := met Q U
  have inj : Set.InjOn X (↑R : Set ℕ) := by
    intro i hi k hk eq
    have h1 := (valid i hi).2.1.1
    have h2 := (valid k hk).2.1.1
    have h3 := v_inj eq
    omega
  have low' : γ*N ≤ (U.card:ℝ) := by rw [show U.card = R.card from card_image_of_injOn inj]; exact low
  have sb : U ⊆ Ioc 0 (C*N) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_Ioc.mpr ⟨positive _,(valid i hi).2.2.2.1⟩
  obtain ⟨big,vs⟩ := variance_unit ps size hg pp pn large low' sb ha hm vmax
  have subQ : S ⊆ Q := filter_subset _ _
  have subW : W ⊆ Ioc 0 ⌊V⌋₊ := sub.trans (filter_subset _ _)
  have charged : ∀ p ∈ S, ((hits W p).card:ℝ) ≤
      tax j / 2 * mass (panel j) β * V * (1/p) + waste j N := by
    intro p hp
    obtain ⟨pq,x,hx,d⟩ := mem_filter.mp hp
    obtain ⟨i,ir,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,g,ok,_,up⟩ := valid i ir
    have z : (mask (panel j) (X i) ∩ β).card = 0 :=
      Nat.eq_zero_of_not_pos (fun l => common ⟨i,ir,l⟩)
    exact zero_bound hj g hi hs hV sub ok (missed_incompatible g hi sub none hV up)
      z (ps _ pq) (disjoint_left.mp dis pq) d
  have b := grid_small (fun p hp => ps p (subQ hp)) big hV vs
    (by positivity : 0 ≤ tax j / 2 * mass (panel j) β * V) w subW charged
  have scale := mul_le_mul_of_nonneg_right
    (show (S.card:ℝ) ≤ (Q.card:ℝ) by exact_mod_cast card_le_card subQ)
    (show 0 ≤ waste j N + 1 by positivity)
  linarith only [b,scale,w]

/-- f ≤ g up to an arbitrarily small positive linear error. -/
def LeN (f g : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, f N ≤ g N + ε*N

namespace LeN
variable {f g u w : ℕ → ℝ}

lemma of_le (h : ∀ᶠ N in atTop, f N ≤ g N) : LeN f g := by
  intro ε e
  filter_upwards [h] with N hn
  exact hn.trans (le_add_of_nonneg_right (by positivity))

lemma refl (f : ℕ → ℝ) : LeN f f := of_le (Eventually.of_forall fun _ => le_rfl)

lemma trans (h : LeN f g) (k : LeN g u) : LeN f u := by
  intro ε e
  filter_upwards [h (ε/2) (by positivity),k (ε/2) (by positivity)] with N a b
  linarith only [a,b]

lemma add (h : LeN f g) (k : LeN u w) :
    LeN (fun N => f N + u N) (fun N => g N + w N) := by
  intro ε e
  filter_upwards [h (ε/2) (by positivity),k (ε/2) (by positivity)] with N a b
  linarith only [a,b]

lemma mul {c : ℝ} (h : LeN f g) (m : 0 ≤ c) :
    LeN (fun N => c*f N) (fun N => c*g N) := by
  intro ε e
  filter_upwards [h (ε/(c+1)) (by positivity)] with N a
  have b : c * (ε/(c+1)) ≤ ε := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity : 0 < c+1)]
    linarith only [e]
  linarith only [mul_le_mul_of_nonneg_left a m,
    mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ (N:ℝ))]

lemma sum {ι : Type} {s : Finset ι} {x y : ι → ℕ → ℝ} (h : ∀ a ∈ s, LeN (x a) (y a)) :
    LeN (fun N => ∑ a ∈ s, x a N) (fun N => ∑ a ∈ s, y a N) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (refl fun _ => (0:ℝ))
  | @insert a s ha ih =>
    have g := (h a (mem_insert_self _ _)).add (ih fun b hb => h b (mem_insert_of_mem hb))
    simpa only [sum_insert ha] using g

lemma const_zero (c : ℝ) : LeN (fun _ => c) (fun _ => 0) := by
  intro ε e
  obtain ⟨n,h⟩ := exists_nat_gt (c/ε)
  filter_upwards [eventually_ge_atTop n] with N hn
  rw [zero_add,mul_comm]
  exact (div_le_iff₀ e).mp (h.le.trans (by exact_mod_cast hn))

lemma waste_zero (j : ℕ) : LeN (waste j) (fun _ => 0) := by
  have b : LeN (fun N => (↑(appeared N).card:ℝ)) (fun _ => 0) := by
    intro ε e
    simpa only [zero_add] using sparse_births e
  change LeN (fun N => (↑(appeared N).card:ℝ)*2^(panel j).card) _
  simpa only [mul_zero,zero_mul,mul_comm] using
    b.mul (by positivity : 0 ≤ (2:ℝ)^(panel j).card)
end LeN

/-- Remove each of the two disqualifying tests by a separate injection. -/
theorem retain {j N C : ℕ} {α M : Finset ℕ} {V : ℝ}
    (hV : 0 ≤ V) (hi : ∀ i ∈ M, i<N ∧ good j i ∧ mask (panel j) (v i)=α) :
    M.card ≤ (M.filter fun i => X i ≤ C*N ∧ V < (v i:ℝ)).card +
      (box (panel j) α V).card +
      ((range N).filter (fun i => C*N < a (i+1))).card := by
  let U := M.filter (fun i => X i ≤ C*N)
  have hc := card_filter_add_card_filter_not (s:=M) (fun i => X i ≤ C*N)
  have hw := card_filter_add_card_filter_not (s:=U) (fun i => V < (v i:ℝ))
  have hu : U.filter (fun i => V < (v i:ℝ)) =
      M.filter (fun i => X i ≤ C*N ∧ V < (v i:ℝ)) := by
    ext i
    simp [U,and_assoc]
  rw [hu] at hw
  have sml : (U.filter fun i => ¬ V < (v i:ℝ)).card ≤ (box (panel j) α V).card := by
    apply card_le_card_of_injOn v _ v_inj.injOn
    intro i hm
    obtain ⟨iu,le⟩ := mem_filter.mp hm
    exact (mem_box hV).mpr ⟨positive _,le_of_not_gt le,(hi i (mem_filter.mp iu).1).2.2⟩
  have big : (M.filter fun i => ¬ X i ≤ C*N).card ≤
      ((range N).filter fun i => C*N < a (i+1)).card := by
    apply card_le_card_of_injOn (fun i => i-2)
    · intro i hm
      obtain ⟨im,f⟩ := mem_filter.mp hm
      have n := (hi i im).1
      exact mem_filter.mpr ⟨mem_range.mpr (show i-2 < N by omega),by
        rw [original]
        exact lt_of_not_ge f⟩
    intro i iM k kM e
    change i-2=k-2 at e
    have x := (hi i (mem_filter.mp iM).1).2.1.1
    have y := (hi k (mem_filter.mp kM).1).2.1.1
    omega
  change U.card + _ = _ at hc
  omega

def count (F α : Finset ℕ) (N : ℕ) :=
  ((range N).filter fun i => mask F (v i) = α).card

lemma unused_deficit {j N : ℕ} {β : Finset ℕ} {V : ℝ} (hV : 0 ≤ V) (hs : β ⊆ panel j) :
    V * mass (panel j) β ≤ (count (panel j) β N:ℝ) +
      (((box (panel j) β V).filter (unused N)).card:ℝ)+2^(panel j).card := by
  let B := box (panel j) β V
  let R := (range N).filter fun i => mask (panel j) (v i) = β
  have sub : B.filter (fun w => ¬unused N w) ⊆ R.image v := by
    intro w hw
    obtain ⟨hb,h⟩ := mem_filter.mp hw
    unfold unused at h
    push Not at h
    obtain ⟨k,hk,rfl⟩ := h
    exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_range.mpr hk,((mem_box hV).mp hb).2.2⟩,rfl⟩
  have eq := card_filter_add_card_filter_not (s:=B) (unused N)
  have e : (B.card:ℝ) ≤ (count (panel j) β N:ℝ) + ((B.filter (unused N)).card:ℝ) := by
    have small := (card_le_card sub).trans card_image_le
    change (B.card:ℝ) ≤ (R.card:ℝ) + ((B.filter (unused N)).card:ℝ)
    exact_mod_cast (show B.card ≤ R.card + (B.filter (unused N)).card by omega)
  have den := (abs_le.mp (box_error (panel_prime j) hs hV)).1
  dsimp [B] at e
  linarith only [e,den]

lemma comparison_arith {a b m n t E V u d : ℝ}
    (ma : a ≤ 1) (pa : 0 < a) (pb : 0 < b) (mb : b ≤ 1)
    (pt : 0 < t) (_mt : t ≤ 1) (pe : 0 ≤ E)
    (v : V*a = m-4*E)
    (miss : u ≤ t*b*V + d + E) (defect : V*b ≤ n+u+(E-d)) :
    (1-t)*b*m ≤ a*n+6*E := by
  have db : (1-t)*b ≤ 1 := (mul_le_of_le_one_left pb.le (by linarith)).trans mb
  have c : (1-t)*b*V ≤ n+2*E := by linarith only [miss,defect]
  have s : (1-t)*b*V*a ≤ (n+2*E)*a := mul_le_mul_of_nonneg_right c pa.le
  rw [mul_assoc _ V a,v] at s
  linarith only [s,mul_le_mul_of_nonneg_right db pe,mul_le_mul_of_nonneg_right ma pe]

lemma budget_zero (j : ℕ) (Q : Finset ℕ) :
    LeN (fun N => (2*(Q.card:ℝ)+1)*(waste j N+1)+2^(panel j).card)
      (fun _ => 0) := by
  simpa only [zero_add,mul_zero] using
    (((LeN.waste_zero j).add (LeN.const_zero 1)).mul
      (by positivity : 0 ≤ 2*(Q.card:ℝ)+1)).add (LeN.const_zero (2^(panel j).card))

/-- An alternative pattern replaces all selected outputs up to a
relative tax uniformly controlled by the level j. -/
theorem compare_masks {j : ℕ} {α β : Finset ℕ} (hj : 0 < j)
    (ha : α ⊆ panel j) (hb : β ⊆ panel j)
    (M : ℕ → Finset ℕ)
    (sel : ∀ N i, i ∈ M N → i < N ∧ good j i ∧ mask (panel j) (v i)=α ∧
      fit (panel j) β (X i) (Y i)) :
    LeN (fun N => (1-tax j)*mass (panel j) β*((M N).card:ℝ))
      (fun N => mass (panel j) α*(count (panel j) β N:ℝ)) := by
  intro ε ep
  let γ := ε/6
  have hg : 0 < γ := by unfold γ; positivity
  obtain ⟨C,cap⟩ := tight γ hg
  obtain ⟨Q,ps,dis,size⟩ := weight_large (panel j)
    ((1/mass (panel j) α/γ+1)+(((C+1:ℕ):ℝ)+1)/γ)
  have mp := mass_pos (panel_prime j) α
  have ma := mass_le (panel_prime j) α
  have bp := mass_pos (panel_prime j) β
  have mb := mass_le (panel_prime j) β
  have tp := tax_pos hj
  have tm := tax_le hj
  filter_upwards [cap,eventually_ge_atTop 1,eventually_ge_atTop (2*Q.card),
    budget_zero j Q γ hg] with N hc pn large budget
  rw [zero_add] at budget
  let m := ((M N).card:ℝ)
  let E := γ*(N:ℝ)
  have Epos : 0 ≤ E := by unfold E; positivity
  have Eeq : ε*(N:ℝ) = 6*E := by unfold E γ; ring
  rw [Eeq]
  by_cases small : m ≤ 4*E
  · have b1 : (1-tax j)*mass (panel j) β ≤ 1 :=
      (mul_le_of_le_one_left bp.le (by linarith only [tp])).trans mb
    have u := mul_le_mul_of_nonneg_right b1 (show 0 ≤ m by unfold m; positivity)
    have nn : 0 ≤ mass (panel j) α*(count (panel j) β N:ℝ) := by positivity
    change (1-tax j)*mass (panel j) β*m ≤ _
    linarith only [u,small,Epos,nn]
  let V := (m-4*E) / mass (panel j) α
  have hV : 0 ≤ V := div_nonneg (by linarith only [small]) mp.le
  have veq : V*mass (panel j) α = m-4*E := div_mul_cancel₀ _ mp.ne'
  have mv : V ≤ m / mass (panel j) α :=
    div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) mp.le
  have mN : m ≤ N := by
    have sub : M N ⊆ range N := fun i hi => mem_range.mpr (sel N i hi).1
    unfold m
    exact_mod_cast (show (M N).card ≤ N by simpa using card_le_card sub)
  let R := (M N).filter fun i => X i ≤ C*N ∧ V < (v i:ℝ)
  have low : γ*N ≤ (R.card:ℝ) := by
    have r := retain (j:=j) (N:=N) (C:=C) (M:=M N) (α:=α) hV (by
      intro i hi
      obtain ⟨n,g,e,_⟩ := sel N i hi
      exact ⟨n,g,e⟩)
    have a : m ≤ (R.card:ℝ) + (box (panel j) α V).card +
        ((range N).filter (fun i => C*N < a (i+1))).card := by
      unfold m R
      exact_mod_cast r
    have lev := (abs_le.mp (box_error (panel_prime j) ha hV)).2
    have rest : 0 ≤ (2*(Q.card:ℝ)+1)*(waste j N+1) := by
      have w := waste_nonneg j N
      positivity
    unfold E at veq
    linarith only [a,lev,hc,veq,budget,rest]
  let W := (box (panel j) β V).filter (unused N)
  have valid : ∀ i ∈ R, i < N ∧ good j i ∧ fit (panel j) β (X i) (Y i) ∧
      X i ≤ (C+1)*N ∧ V < (v i:ℝ) := by
    intro i ir
    obtain ⟨im,b,y⟩ := mem_filter.mp ir
    obtain ⟨n,g,_,q⟩ := sel N i im
    exact ⟨n,g,q,b.trans (Nat.mul_le_mul_right _ (Nat.le_succ C)),y⟩
  have miss := missed_large (W:=W) hj ps dis size hg (Nat.succ_pos C) pn large mp mN mv hV
    hb (filter_subset _ _) (fun _ hw => (mem_filter.mp hw).2) low valid
  refine comparison_arith ma mp bp mb tp tm Epos veq miss ?_
  have b := unused_deficit (N:=N) hV hb
  dsimp [W,E]
  linarith only [b,budget]

def H (p N : ℕ) := ((range N).filter fun i => p ∣ v i).card

def freq (P : ℕ → Prop) (N : ℕ) := ((range N).filter P).card

def Marked (F : Finset ℕ) (P : ℕ → Prop) : Prop :=
  ∀ x y : ℕ, mask F x = mask F y → (P x ↔ P y)

lemma mask_mono {F G : Finset ℕ} {x y : ℕ} (hs : F ⊆ G) (h : mask G x = mask G y) :
    mask F x = mask F y := by
  ext p
  by_cases hp : p ∈ F
  · have h' := Finset.ext_iff.mp h p
    simpa only [mask,mem_filter,hp,hs hp] using h'
  simp [mask,hp]

lemma marked_dvd {F : Finset ℕ} {p : ℕ} (hp : p ∈ F) : Marked F (p ∣ ·) := by
  intro x y eq
  simpa only [mask,mem_filter,hp,true_and] using (Finset.ext_iff.mp eq p)

def fibres (F : Finset ℕ) (P : ℕ → Prop) :=
  F.powerset.filter fun α => ∃ i, P i ∧ mask F (v i) = α

def parts (F : Finset ℕ) (P : ℕ → Prop) (α : Finset ℕ) (N : ℕ) :=
  ((range N).filter P).filter fun i => mask F (v i) = α

lemma parts_total (F : Finset ℕ) (P : ℕ → Prop) (N : ℕ) :
    ∑ α ∈ fibres F P, ((parts F P α N).card:ℝ) = freq P N := by
  have h : ((range N).filter P).card =
      ∑ α ∈ fibres F P, (parts F P α N).card := by
    apply card_eq_sum_card_fiberwise (f:=fun i => mask F (v i))
    intro i hi
    exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),
      i,(mem_filter.mp hi).2,rfl⟩
  unfold freq
  exact_mod_cast h.symm

lemma parts_target {F : Finset ℕ} {P B : ℕ → Prop} {T : Finset ℕ → Finset ℕ}
    (inj : ∀ i k, P i → P k → T (mask F (v i)) = T (mask F (v k)) →
      mask F (v i) = mask F (v k))
    (img : ∀ i k, P i → T (mask F (v i)) = mask F (v k) → B k)
    (N : ℕ) :
    ∑ α ∈ fibres F P, (count F (T α) N:ℝ) ≤ freq B N := by
  have js : Set.InjOn T ((fibres F P : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    intro α ha β hb eq
    obtain ⟨i,pi,rfl⟩ := (mem_filter.mp ha).2
    obtain ⟨k,pk,rfl⟩ := (mem_filter.mp hb).2
    exact inj i k pi pk eq
  have b : (∑ α ∈ fibres F P, count F (T α) N) ≤ freq B N := by
    rw [←sum_image (f:=fun β => count F β N) js]
    unfold count freq
    rw [sum_card_fiberwise_eq_card_filter]
    apply card_le_card
    intro k hk
    obtain ⟨r,t⟩ := mem_filter.mp hk
    obtain ⟨α,hα,e⟩ := mem_image.mp t
    obtain ⟨i,pi,rfl⟩ := (mem_filter.mp hα).2
    exact mem_filter.mpr ⟨r,img i k pi e⟩
  exact_mod_cast b

theorem transfer {j : ℕ} (hj : 0 < j) {P B : ℕ → Prop} {T : Finset ℕ → Finset ℕ}
    {a b : ℝ} (bp : 0 ≤ b)
    (sel : ∀ i, P i → good j i ∧ T (mask (panel j) (v i)) ⊆ panel j ∧
      fit (panel j) (T (mask (panel j) (v i))) (X i) (Y i) ∧
      b * mass (panel j) (T (mask (panel j) (v i))) = a * mass (panel j) (mask (panel j) (v i)))
    (inj : ∀ i k, P i → P k → T (mask (panel j) (v i)) = T (mask (panel j) (v k)) →
      mask (panel j) (v i) = mask (panel j) (v k))
    (img : ∀ i k, P i → T (mask (panel j) (v i)) = mask (panel j) (v k) → B k) :
    LeN (fun N => (1-tax j)*a*freq P N) (fun N => b*freq B N) := by
  let F := panel j
  have base : ∀ α ∈ fibres F P, LeN
      (fun N => (1-tax j)*a*(parts F P α N).card) (fun N => b*count F (T α) N) := by
    intro α hα
    obtain ⟨p,u⟩ := mem_filter.mp hα
    obtain ⟨i,hi,rfl⟩ := u
    obtain ⟨_,bs,_,r⟩ := sel i hi
    have z := compare_masks hj (mem_powerset.mp p) bs (parts F P (mask F (v i))) (by
      intro N k hk
      obtain ⟨h,e⟩ := mem_filter.mp hk
      obtain ⟨kr,pk⟩ := mem_filter.mp h
      have q := (sel k pk)
      refine ⟨mem_range.mp kr,q.1,e,?_⟩
      rw [←e]
      exact q.2.2.1)
    have mp := mass_pos (panel_prime j) (mask F (v i))
    intro ε e
    filter_upwards [(z.mul bp) (ε*mass F (mask F (v i))) (by exact mul_pos e mp)] with N y
    apply le_of_mul_le_mul_right _ mp
    have eq : b * ((1-tax j) * mass F (T (mask F (v i))) *
        ((parts F P (mask F (v i)) N).card:ℝ)) =
        (1-tax j)*a*(parts F P (mask F (v i)) N).card*mass F (mask F (v i)) := by
      rw [show b * ((1-tax j) * mass F (T (mask F (v i))) *
          ((parts F P (mask F (v i)) N).card:ℝ)) =
        (1-tax j)*(b*mass F (T (mask F (v i))))*((parts F P (mask F (v i)) N).card:ℝ) by ring,r]
      ring
    change (1-tax j)*a*(parts F P (mask F (v i)) N).card * _ ≤ _
    rw [←eq]
    dsimp [F] at y ⊢
    linarith only [y]
  intro ε e
  filter_upwards [LeN.sum (s:=fibres F P)
    (x:=fun α N => (1-tax j)*a*(parts F P α N).card)
    (y:=fun α N => b*count F (T α) N) base ε e] with N h
  rw [←mul_sum,←mul_sum,parts_total] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (parts_target inj img N) bp) le_rfl)

lemma freq_le (P : ℕ → Prop) (N : ℕ) : (freq P N:ℝ) ≤ N := by
  exact_mod_cast (show freq P N ≤ N by
    unfold freq
    exact (card_le_card (filter_subset _ _)).trans (card_range _).le)

lemma freq_mono {P Q : ℕ → Prop} (h : ∀ i, P i → Q i) (N : ℕ) : freq P N ≤ freq Q N :=
  card_le_card (fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,h i (mem_filter.mp hi).2⟩)

lemma freq_and (P Q : ℕ → Prop) [DecidablePred Q] (N : ℕ) :
    freq (fun i => P i ∧ Q i) N = (((range N).filter P).filter Q).card := by
  unfold freq
  congr 1
  ext i
  simp [and_assoc]

lemma freq_split (P Q : ℕ → Prop) (N : ℕ) :
    (freq (fun i => P i ∧ Q i) N:ℝ) + (freq (fun i => P i ∧ ¬ Q i) N:ℝ) =
      freq P N := by
  have h := card_filter_add_card_filter_not (s:=(range N).filter P) Q
  rw [freq_and P Q,freq_and P (fun i => ¬ Q i)]
  unfold freq
  exact_mod_cast h

lemma good_freq (j N : ℕ) (P : ℕ → Prop) :
    freq P N ≤ freq (fun i => P i ∧ good j i) N + 2*(sick (2*j) N).card + 3 := by
  let D := ((range N).filter P).filter fun i => ¬good j i
  have sub : D ⊆ ((spoilt j N).image (· + 3)) ∪ range 3 := by
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    have t := mem_range.mp (mem_filter.mp a).1
    by_cases l : 3 ≤ i
    · refine mem_union_left _ (mem_image.mpr ⟨i-3,?_,by omega⟩)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,fun s => b ⟨l,s⟩⟩
    exact mem_union_right _ (mem_range.mpr (by omega))
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at h
  have eq := card_filter_add_card_filter_not (s:=(range N).filter P) (good j)
  have eq' : freq (fun i => P i ∧ good j i) N + D.card = freq P N := by
    rw [freq_and P (good j)]
    exact eq
  have hs := spoilt_count j N
  have hq : ((spoilt j N).image (· + 3)).card ≤ (spoilt j N).card := card_image_le
  omega

def usable (j : ℕ) : Prop :=
  0 < j ∧ ∀ N : ℕ, 2*((sick (2*j) N).card:ℝ) ≤ tax j*N

theorem usable_often : ∀ᶠ j in atTop, usable j := by
  obtain ⟨C,_,h⟩ := uniform_tail
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  obtain ⟨m,hm⟩ := exists_nat_gt C
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop k,eventually_ge_atTop 1] with j jm jk jp
  refine ⟨jp,?_⟩
  intro N
  have s := hk (2*j) (by omega) N
  push_cast at s
  have t : 1 ≤ (j:ℝ) := by exact_mod_cast jp
  have cl : C ≤ (j:ℝ) := hm.le.trans (by exact_mod_cast jm)
  have bound : 2*(j:ℝ)^3 ≤ (2*(j:ℝ))^6 := by
    have u : (j:ℝ)^3 ≤ (j:ℝ)^6 := pow_le_pow_right₀ t (by decide)
    linarith only [u,show 0 ≤ (j:ℝ)^6 by positivity]
  have r := (mul_le_mul_of_nonneg_right bound
    (by positivity : 0 ≤ ((sick (2*j) N).card:ℝ))).trans
    (s.trans (mul_le_mul_of_nonneg_right cl (by positivity : 0 ≤ (N:ℝ))))
  unfold tax
  field_simp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (j:ℝ))
  linarith only [r]

theorem panel_event {F : Finset ℕ} (ps : primes F) : ∀ᶠ j in atTop, F ⊆ panel j := by
  filter_upwards [eventually_ge_atTop (F.sup id)] with j h
  intro p hp
  have q : p ≤ j := (show p ≤ F.sup id from le_sup (f:=id) hp).trans h
  have z : 2*j ≤ (2*j)^10 := Nat.le_self_pow (by decide) _
  exact mem_thru.mpr ⟨by omega,ps p hp⟩

theorem prime_event {p : ℕ} (hp : p.Prime) : ∀ᶠ j in atTop, p ∈ panel j := by
  filter_upwards [panel_event (F:={p}) (by simpa [primes] using hp)] with j hj
  exact hj (mem_singleton_self _)

lemma transfer_full {j : ℕ} (hj : usable j) {P B : ℕ → Prop} {T : Finset ℕ → Finset ℕ}
    {a b : ℝ} (ap : 0 ≤ a) (bp : 0 ≤ b)
    (sel : ∀ i, P i → good j i → T (mask (panel j) (v i)) ⊆ panel j ∧
      fit (panel j) (T (mask (panel j) (v i))) (X i) (Y i) ∧
      b * mass (panel j) (T (mask (panel j) (v i))) = a * mass (panel j) (mask (panel j) (v i)))
    (inj : ∀ i k, P i → P k → T (mask (panel j) (v i)) = T (mask (panel j) (v k)) →
      mask (panel j) (v i) = mask (panel j) (v k))
    (img : ∀ i k, P i → T (mask (panel j) (v i)) = mask (panel j) (v k) → B k) :
    LeN (fun N => a*freq P N) (fun N => b*freq B N + a*2*tax j*N) := by
  let D := fun i => P i ∧ good j i
  have base := transfer hj.1 (P:=D) (B:=B) (T:=T) (a:=a) bp
    (fun i h => ⟨h.2,sel i h.1 h.2⟩) (fun i k h t => inj i k h.1 t.1)
    (fun i k h => img i k h.1)
  have eps := base.add (LeN.const_zero (a*3))
  intro ε ep
  filter_upwards [eps ε ep] with N z
  have h : (freq P N:ℝ) ≤ (freq D N:ℝ)+2*(sick (2*j) N).card+3 := by
    unfold D
    exact_mod_cast good_freq j N P
  have u : (freq P N:ℝ) ≤ (1-tax j)*freq D N + 2*tax j*N + 3 := by
    linarith only [h,hj.2 N,mul_le_mul_of_nonneg_left (freq_le D N) (tax_pos hj.1).le]
  linarith only [z,mul_le_mul_of_nonneg_left u ap]

theorem tax_event (C ε : ℝ) (he : 0 < ε) : ∀ᶠ j : ℕ in atTop, C * tax j ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (C/ε)
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop 1] with j jn jp
  have j1 : (1:ℝ) ≤ j := by exact_mod_cast jp
  have hj : C/ε ≤ (j:ℝ)^2 := hn.le.trans
    ((show (n:ℝ) ≤ j by exact_mod_cast jn).trans (by nlinarith))
  unfold tax
  rw [mul_one_div,div_le_iff₀ (by positivity : 0 < (j:ℝ)^2),mul_comm]
  exact (div_le_iff₀ he).mp hj

lemma erase_preserves {F G : Finset ℕ} {x y p : ℕ} (fg : F ⊆ G) (out : p ∉ F)
    (h : (mask G x).erase p = mask G y) : mask F x = mask F y := by
  ext q
  by_cases hq : q ∈ F
  · have ne : q ≠ p := fun e => out (e ▸ hq)
    have t := Finset.ext_iff.mp h q
    simpa [mask,hq,fg hq,ne] using t
  simp [mask,hq]

theorem delete_at {j p : ℕ} {F : Finset ℕ} {P : ℕ → Prop}
    (hj : usable j) (hp : p.Prime) (hit : p ∈ panel j)
    (fs : F ⊆ panel j) (out : p ∉ F) (pm : Marked F P) :
    LeN (fun N => ((p:ℝ)-1)*freq (fun i => P (v i) ∧ p ∣ v i) N)
      (fun N => 1*freq (fun i => P (v i) ∧ ¬p ∣ v i) N + ((p:ℝ)-1)*2*tax j*N) := by
  have a : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
  apply transfer_full hj (T:=fun α => α.erase p) (sub_nonneg.mpr a) zero_le_one
  · intro i h g
    have pmem : p ∈ mask (panel j) (v i) := mem_filter.mpr ⟨hit,h.2⟩
    refine ⟨(erase_subset _ _).trans (filter_subset _ _),?_,?_⟩
    · exact fit_sub (fit_of_rule (panel_prime j) (positive _) (positive _) (shift g).2.1)
        (erase_subset _ _)
    rw [one_mul]
    exact mass_ratio hit pmem hp
  · intro i k pi pk h
    have x : p ∈ mask (panel j) (v i) := mem_filter.mpr ⟨hit,pi.2⟩
    have y : p ∈ mask (panel j) (v k) := mem_filter.mpr ⟨hit,pk.2⟩
    exact (insert_erase x).symm.trans ((congrArg (insert p) h).trans (insert_erase y))
  intro i k pi h
  refine ⟨(pm _ _ (erase_preserves fs out h)).mp pi.1,?_⟩
  intro d
  have y : p ∈ mask (panel j) (v k) := mem_filter.mpr ⟨hit,d⟩
  rw [←h] at y
  exact notMem_erase _ _ y

/-- Deleting p from every label refining a fixed finite pattern.
The other prime indicators may be arbitrarily correlated. -/
theorem deletion {p : ℕ} {F : Finset ℕ} {P : ℕ → Prop}
    (hp : p.Prime) (ps : primes F) (out : p ∉ F) (pm : Marked F P) :
    LeN (fun N => (p:ℝ)*freq (fun i => P (v i) ∧ p ∣ v i) N)
      (fun N => (freq (fun i => P (v i)) N:ℝ)) := by
  intro ε e
  obtain ⟨j,⟨⟨uj,pj⟩,fj⟩,tj⟩ :=
    (((usable_often.and (prime_event hp)).and (panel_event ps)).and
      (tax_event (((p:ℝ)-1)*2) (ε/2) (by positivity))).exists
  filter_upwards [delete_at uj hp pj fj out pm (ε/2) (by positivity)] with N h
  have sp := freq_split (fun i => P (v i)) (fun i => p ∣ v i) N
  linarith only [sp,h,mul_le_mul_of_nonneg_right tj (by positivity : 0 ≤ (N:ℝ))]

theorem insert_at {j p : ℕ} {P B : ℕ → Prop} (hj : usable j) (hp : p.Prime)
    (hit : p ∈ panel j)
    (sel : ∀ i, P i → ¬ p ∣ v i)
    (fits : ∀ i, P i → good j i → fit (panel j) (insert p (mask (panel j) (v i))) (X i) (Y i))
    (img : ∀ i k, P i → insert p (mask (panel j) (v i)) = mask (panel j) (v k) → B k) :
    LeN (fun N => (freq P N:ℝ)) (fun N => ((p:ℝ)-1)*freq B N + 2*tax j*N) := by
  have a : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
  have T : ∀ i, P i → (insert p (mask (panel j) (v i))).erase p = mask (panel j) (v i) := by
    intro i hi
    exact erase_insert (fun h => sel i hi (mem_filter.mp h).2)
  have m := transfer_full hj (T:=insert p) (a:=1) (P:=P) (B:=B)
    zero_le_one (sub_nonneg.mpr a) (by
      intro i hi g
      refine ⟨insert_subset hit (filter_subset _ _),fits i hi g,?_⟩
      have eq := mass_ratio hit (mem_insert_self p (mask (panel j) (v i))) hp
      rw [T i hi] at eq
      exact eq.symm.trans (one_mul _).symm)
    (by
      intro i k pi pk h
      exact (T i pi).symm.trans ((congrArg (fun α : Finset ℕ => α.erase p) h).trans (T k pk)))
    img
  simpa only [one_mul] using m

lemma freq_congr {P Q : ℕ → Prop} (h : ∀ i, P i ↔ Q i) : freq P = freq Q := by
  rw [show P = Q from funext fun i => propext (h i)]

lemma freq_hits (p : ℕ) : freq (fun i => p ∣ v i) = H p := by
  funext N
  unfold freq H
  congr 1
  ext i
  simp

lemma freq_true (N : ℕ) : freq (fun _ => True) N = N := by
  unfold freq
  refine (congrArg card (show _ = range N from ?_)).trans (card_range N)
  ext i
  simp

theorem hit_upper {p : ℕ} (hp : p.Prime) :
    LeN (fun N => (p:ℝ)*H p N) (fun N => (N:ℝ)) := by
  have h := deletion (F:=∅) (P:=fun _ => True) hp (by simp [primes])
    (notMem_empty p) (by intro a b _; trivial)
  simpa only [true_and,freq_hits,freq_true] using h

theorem retain_absent {p : ℕ} {F : Finset ℕ} {P : ℕ → Prop}
    (hp : p.Prime) (ps : primes F) (out : p ∉ F) (pm : Marked F P) :
    LeN (fun N => (1-1/(p:ℝ))*freq (fun i => P (v i)) N)
      (fun N => (freq (fun i => P (v i) ∧ ¬ p ∣ v i) N:ℝ)) := by
  have pos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have h := (deletion hp ps out pm).mul (by positivity : 0 ≤ 1/(p:ℝ))
  intro ε e
  filter_upwards [h ε e] with N t
  have u := freq_split (fun i => P (v i)) (fun i => p ∣ v i) N
  rw [←mul_assoc,one_div,inv_mul_cancel₀ pos.ne',one_mul] at t
  rw [one_div]
  linarith only [t,u]

theorem retain_many {P : ℕ → Prop} {F G : Finset ℕ}
    (ps : primes F) (gs : primes G) (dis : Disjoint F G) (pm : Marked G P) :
    LeN (fun N => density F * freq (fun i => P (v i)) N)
      (fun N => (freq (fun i => P (v i) ∧ mask F (v i) = ∅) N:ℝ)) := by
  induction F using Finset.induction_on with
  | empty =>
    simp only [density,prod_empty,one_mul,mask,filter_empty,and_true]
    exact LeN.refl _
  | @insert p F out ih =>
    obtain ⟨pn,dj⟩ := disjoint_insert_left.mp dis
    have fs : primes F := fun _ h => ps _ (mem_insert_of_mem h)
    have hp := ps p (mem_insert_self _ _)
    have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have lo : 0 ≤ 1-1/(p:ℝ) := by
      rw [sub_nonneg,div_le_iff₀ pp,one_mul]
      exact_mod_cast hp.one_lt.le
    have h := (ih fs dj).mul lo
    have hU : primes (F ∪ G) := fun q hq =>
      (mem_union.mp hq).elim (fs q) (gs q)
    have hu : p ∉ F ∪ G := fun hq => (mem_union.mp hq).elim out pn
    have m : Marked (F ∪ G) (fun z => P z ∧ mask F z = ∅) := by
      intro x y eq
      dsimp only
      rw [pm x y (mask_mono subset_union_right eq),mask_mono subset_union_left eq]
    have b := h.trans (retain_absent (P:=fun z => P z ∧ mask F z = ∅) hp hU hu m)
    have dt : density (insert p F) = (1-1/(p:ℝ))*density F := by unfold density; rw [prod_insert out]
    have f : freq (fun i => (P (v i) ∧ mask F (v i) = ∅) ∧ ¬p ∣ v i) =
        freq (fun i => P (v i) ∧ mask (insert p F) (v i) = ∅) := by
      apply freq_congr
      intro i
      rw [mask_insert out]
      simp [and_assoc]
    simpa only [f,dt,mul_assoc] using b

def atom (p : ℕ) (F : Finset ℕ) (z : ℕ) : Prop :=
  p ∣ z ∧ mask (F.erase p) z = ∅

theorem atom_lower {p : ℕ} {F : Finset ℕ} (hp : p.Prime)
    (hit : p ∈ F) (ps : primes F) :
    LeN (fun N => density F * H p N)
      (fun N => (freq (fun i => atom p F (v i)) N:ℝ)) := by
  have es : primes (F.erase p) := fun q h => ps q (mem_erase.mp h).2
  have g : primes {p} := by simpa [primes] using hp
  have t := retain_many es g (by simp : Disjoint (F.erase p) {p})
    (marked_dvd (mem_singleton_self p))
  have den : density F = (1-1/(p:ℝ))*density (F.erase p) := by
    have eq : density (insert p (F.erase p)) = (1-1/(p:ℝ))*density (F.erase p) := by
      unfold density
      rw [prod_insert (notMem_erase _ _)]
    rwa [insert_erase hit] at eq
  have h : density F ≤ density (F.erase p) := by
    rw [den]
    exact mul_le_of_le_one_left (density_pos es).le (sub_le_self _ (by positivity))
  apply LeN.trans _ t
  apply LeN.of_le
  apply Eventually.of_forall
  intro N
  rw [freq_hits]
  exact mul_le_mul_of_nonneg_right h (by positivity)

def opportunity (p : ℕ) (F : Finset ℕ) (i : ℕ) : Prop :=
  ¬p ∣ v i ∧ ¬p ∣ Y i ∧ (¬p ∣ X i ∨ atom p F (X i))

lemma fit_insert {F : Finset ℕ} {x y z p : ℕ} (ps : primes F)
    (px : 0 < x) (pz : 0 < z) (run : rule x y z)
    (fy : ¬ p ∣ y) (fx : ¬ p ∣ x ∨ atom p F x) :
    fit F (insert p (mask F z)) x y := by
  have f := fit_of_rule ps px pz run
  constructor
  · rcases fx with nx|a
    · refine le_trans (card_le_card ?_) f.1
      intro q hq
      obtain ⟨u,w⟩ := mem_inter.mp hq
      refine mem_inter.mpr ⟨u,(mem_insert.mp w).resolve_left ?_⟩
      rintro rfl
      exact nx (mem_filter.mp u).2
    apply le_trans _ (card_singleton p).le
    apply card_le_card
    intro q hq
    rw [mem_singleton]
    by_contra hn
    obtain ⟨m,d⟩ := mem_filter.mp (mem_inter.mp hq).1
    have h : q ∈ mask (F.erase p) x := mem_filter.mpr ⟨mem_erase.mpr ⟨hn,m⟩,d⟩
    rw [a.2] at h
    exact notMem_empty _ h
  apply eq_empty_of_forall_notMem
  intro q hq
  obtain ⟨u,w⟩ := mem_inter.mp hq
  rcases mem_insert.mp w with rfl|w
  · exact fy (mem_filter.mp u).2
  have h : q ∈ mask F y ∩ mask F z := mem_inter.mpr ⟨u,w⟩
  exact (show q ∉ mask F y ∩ mask F z by rw [f.2]; simp) h

end
end PrimeStream.Clean

namespace PrimeStream.Clean.Match
open Finset Filter Sieve OMA.S_oeis_a256224
noncomputable section
open scoped Classical

def joint (p q : ℕ) (i : ℕ) := p ∣ v i ∧ q ∣ v i

def mixed (F : Finset ℕ) (i : ℕ) :=
  ∃ x ∈ F, ∃ y ∈ F, x ≠ y ∧ joint x y i

lemma finite_event {α : Type*} {F : Finset α} {P : α → ℕ → Prop}
    (h : ∀ a ∈ F, ∀ᶠ N in atTop, P a N) :
    ∀ᶠ N in atTop, ∀ a ∈ F, P a N := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    filter_upwards [h a (mem_insert_self _ _),
      ih (fun b hb => h b (mem_insert_of_mem hb))] with n e d
    intro b hb
    rcases mem_insert.mp hb with rfl|k
    · exact e
    · exact d b k

def Fails (S : Finset ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m.primeFactors = S ∧ ∀ n : ℕ, 1 ≤ n → a n ≠ m

def mark (I : Finset ℕ) (i : ℕ) : Prop := ∃ p ∈ I, p ∣ v i

def bright (I : Finset ℕ) (i : ℕ) : Prop := mark I i ∧ 2 ∣ v i

/-- The support test is the greedy rule, as in @TheBeems' factor_rule. -/
lemma follows {F S : Finset ℕ} (sub : S ⊆ F) (miss : Fails S) :
    ∀ᶠ i in atTop, ¬mixed F i → mark S i → mark S (i+1) := by
  obtain ⟨m,hm,rfl,bad⟩ := miss
  obtain ⟨K,hK⟩ := eventually_atTop.mp (v_inj.nat_tendsto_atTop.eventually
    (eventually_gt_atTop m))
  filter_upwards [eventually_ge_atTop (K+1)] with i hi
  obtain ⟨k,rfl⟩ : ∃ k, i=k+1 := ⟨i-1,by omega⟩
  rintro simple ⟨p,hp,dx⟩
  by_contra ny
  have ru : rule (v (k+1)) (v (k+2)) m := by
    constructor
    · refine isPrimePow_iff_unique_prime_dvd.mpr
        ⟨p,⟨Nat.prime_of_mem_primeFactors hp,Nat.dvd_gcd dx (Nat.dvd_of_mem_primeFactors hp)⟩,?_⟩
      rintro q ⟨hq,b⟩
      obtain ⟨x,y⟩ := Nat.dvd_gcd_iff.mp b
      by_contra ne
      exact simple ⟨q,sub (Nat.mem_primeFactors.mpr ⟨hq,y,hm.ne'⟩),p,sub hp,ne,x,dx⟩
    apply (Nat.disjoint_primeFactors (positive _).ne' hm.ne').mp
    exact Finset.disjoint_left.mpr fun q z u => ny ⟨q,u,Nat.dvd_of_mem_primeFactors z⟩
  apply (hK (k+3) (by omega)).not_ge
  apply (greedy k).2 m ru
  intro j _ eq
  exact bad (j+1) (by omega) ((original _).trans eq)

lemma no_adjacent {i p : ℕ} (hp : p.Prime) (h : p ∣ v i) : ¬p ∣ v (i+1) := by
  intro t
  exact hp.not_dvd_one ((adjacent i).gcd_eq_one ▸ Nat.dvd_gcd h t)

end
end PrimeStream.Clean.Match

/-!
A common invariant average for the actual greedy sequence, extending
the finite-prefix comparison of CleanFrequency. No probabilistic
assumption on adjacent values is made.
-/
namespace PrimeStream.Clean.Crowd
open Finset Filter Topology Match
noncomputable section
open scoped Classical

def U := Ultrafilter.of (atTop : Filter ℕ)
def raw (P : ℕ → Prop) (N : ℕ) : ℝ := freq P N / (N:ℝ)

lemma atU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
lemma large : Tendsto (fun n : ℕ => (n:ℝ)) (U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.mono_left atU

lemma has_rate (P : ℕ → Prop) :
    ∃ w ∈ Set.Icc (0:ℝ) 1, Tendsto (raw P) (U : Filter ℕ) (𝓝 w) := by
  refine isCompact_Icc.ultrafilter_le_nhds (U.map (raw P)) ?_
  change Filter.map (raw P) (U : Filter ℕ) ≤ _
  apply le_principal_iff.mpr
  apply Filter.mem_map.mpr
  apply Eventually.of_forall
  intro n
  rcases n with _|n
  · simp [raw]
  exact ⟨by unfold raw; positivity, (div_le_iff₀ (by positivity)).mpr
    (by rw [one_mul]; exact freq_le _ _)⟩

def density (P : ℕ → Prop) := (has_rate P).choose
lemma raw_tendsto (P : ℕ → Prop) :
    Tendsto (raw P) (U : Filter ℕ) (𝓝 (density P)) := (has_rate P).choose_spec.2
lemma nonneg (P : ℕ → Prop) : 0 ≤ density P := (has_rate P).choose_spec.1.1

def E (f : ℕ → ℝ) (x : ℝ) : Prop :=
  Tendsto (fun n => (∑ i ∈ range n, f i) / (n:ℝ)) (U : Filter ℕ) (𝓝 x)
def bit (P : ℕ → Prop) (i : ℕ) : ℝ := if P i then 1 else 0

lemma bit_event (P : ℕ → Prop) : E (bit P) (density P) := by
  simp only [E,bit,sum_boole]
  exact raw_tendsto P

variable {f g : ℕ → ℝ} {x y : ℝ}
lemma E.add (hf : E f x) (hg : E g y) : E (fun i => f i+g i) (x+y) := by
  unfold E at *
  simpa only [sum_add_distrib,add_div] using hf.add hg
lemma E.mul (hf : E f x) (c : ℝ) : E (fun i => c*f i) (c*x) := by
  unfold E at *
  simpa only [← mul_sum,mul_div_assoc] using hf.const_mul c
lemma E.sum {α : Type} {I : Finset α} {F : α → ℕ → ℝ} {v : α → ℝ}
    (h : ∀ i ∈ I, E (F i) (v i)) : E (fun j => ∑ i ∈ I, F i j) (∑ i ∈ I, v i) := by
  unfold E at *
  convert tendsto_finsetSum I h using 1
  funext n
  rw [sum_comm,sum_div]

lemma E.mono (a : E f x) (b : E g y) (h : ∀ᶠ n in atTop, f n ≤ g n) : x ≤ y := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  let c := (∑ i ∈ range k, f i) - ∑ i ∈ range k, g i
  have step : ∀ n ≥ k, (∑ i ∈ range n, f i) ≤ (∑ i ∈ range n, g i) + c := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => dsimp [c]; linarith
    | succ n hn ih =>
      rw [sum_range_succ,sum_range_succ]
      linarith only [ih,hk n hn]
  unfold E at *
  have tiny := (tendsto_const_nhds (x:=c)).div_atTop large
  rw [← add_zero y]
  refine le_of_tendsto_of_tendsto a (b.add tiny) ?_
  exact (show ∀ᶠ n in atTop, (∑ i ∈ range n, f i)/(n:ℝ) ≤
      (∑ i ∈ range n, g i)/(n:ℝ)+c/n from by
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [←add_div]
    exact div_le_div_of_nonneg_right (step n hn) (by positivity)).filter_mono atU

lemma constants (c : ℝ) : E (fun _ => c) c := by
  apply tendsto_const_nhds.congr'
  filter_upwards [(eventually_gt_atTop 0).filter_mono atU] with n hn
  simp only [sum_const,card_range,nsmul_eq_mul]
  field_simp

lemma bit_shift (P : ℕ → Prop) : E (fun i => bit P (i+1)) (density P) := by
  have base := bit_event P
  have lo : Tendsto (fun n => (bit P n - bit P 0) / (n:ℝ)) (U : Filter ℕ) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      ((tendsto_const_nhds (x:=(-1:ℝ))).div_atTop large)
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop large) ?_ ?_
    · intro n
      exact div_le_div_of_nonneg_right (by unfold bit; split_ifs <;> norm_num) (by positivity)
    · intro n
      exact div_le_div_of_nonneg_right (by unfold bit; split_ifs <;> norm_num) (by positivity)
  unfold E at *
  rw [←add_zero (density P)]
  apply (base.add lo).congr
  intro n
  rw [←add_div]
  congr 1
  have h := sum_range_succ' (bit P) n
  rw [sum_range_succ] at h
  linarith only [h]

lemma stationary (P : ℕ → Prop) : density (fun i => P (i+1)) = density P :=
  tendsto_nhds_unique (bit_event _) (bit_shift P)

lemma bit_two (P : ℕ → Prop) : E (fun i => bit P (i+2)) (density P) := by
  rw [← stationary P]
  exact bit_shift (fun i => P (i+1))

lemma rate_le {P Q : ℕ → Prop} {a b : ℝ}
    (h : LeN (fun N => a*freq P N) (fun N => b*freq Q N)) :
    a * density P ≤ b * density Q := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  apply le_of_tendsto_of_tendsto ((raw_tendsto P).const_mul a)
    (((raw_tendsto Q).const_mul b).add_const ε)
  filter_upwards [(h ε hε).filter_mono atU,
    (eventually_gt_atTop 0).filter_mono atU] with N hh hN
  unfold raw
  rw [← mul_div_assoc,← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (N:ℝ))]
  rwa [add_mul,div_mul_cancel₀ _ (by positivity)]

lemma density_mono {P Q : ℕ → Prop} (h : ∀ i, P i → Q i) : density P ≤ density Q := by
  exact (bit_event P).mono (bit_event Q) (Eventually.of_forall fun i => by
    unfold bit
    by_cases pi : P i
    · simp [pi,h i pi]
    · simp [pi]; split <;> norm_num)

lemma density_union {α : Type} {I : Finset α} {P : ℕ → Prop} (F : α → ℕ → Prop)
    (h : ∀ᶠ i in atTop, P i → ∃ t ∈ I, F t i) :
    density P ≤ ∑ t ∈ I, density (F t) := by
  apply (bit_event P).mono (E.sum (I:=I) (F:=fun t => bit (F t)) (v:=fun t => density (F t))
    fun _ _ => bit_event _)
  filter_upwards [h] with i hi
  have nh : ∀ t ∈ I, 0 ≤ bit (F t) i := by intro _ _; unfold bit; split <;> norm_num
  by_cases pi : P i
  · obtain ⟨t,ht,hf⟩ := hi pi
    refine le_trans ?_ (single_le_sum (f:=fun t => bit (F t) i) nh ht)
    simp [bit,pi,hf]
  rw [show bit P i = 0 from if_neg pi]
  exact sum_nonneg nh

lemma density_top (P : ℕ → Prop) (h : ∀ i, P i) : density P = 1 := by
  have e : E (bit P) 1 := by
    rw [show bit P = fun _ => 1 from funext fun i => if_pos (h i)]
    exact constants 1
  exact tendsto_nhds_unique (bit_event P) e

end
end PrimeStream.Clean.Crowd
/-! Insertion conditional on a rare finite mask event. -/
namespace PrimeStream.Clean.Crowd
open Finset Filter Match Sieve
noncomputable section
open scoped Classical

def obs (B : ℕ → Prop) (i : ℕ) : Prop := B (v i)
def hit (B : ℕ → Prop) (p i : ℕ) : Prop := B (v i) ∧ p ∣ v i
def exit (P : ℕ → Prop) (i : ℕ) : Prop := P i ∧ ¬ P (i + 1)
def ready (B : ℕ → Prop) (p i : ℕ) : Prop :=
  B (v i) ∧ ¬ p ∣ v i ∧ ¬ p ∣ Y i ∧ ¬ p ∣ X i

variable {B : ℕ → Prop} {p : ℕ} {F : Finset ℕ}

lemma upper (hp : p.Prime) (ps : primes F) (out : p ∉ F) (hm : Marked F B) :
    density (hit B p) ≤ (1/(p:ℝ)) * density (obs B) := by
  have k := rate_le (P:=hit B p) (Q:=obs B) (a:=(p:ℝ)) (b:=1)
    (by simp only [one_mul]; exact deletion hp ps out hm)
  have pos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [one_div,inv_mul_eq_div,le_div_iff₀ pos,mul_comm]
  simpa only [one_mul] using k

lemma insertion (hp : p.Prime) (ps : primes F) (out : p ∉ F) (hm : Marked F B) :
    density (ready B p) ≤ ((p:ℝ)-1)*density (hit B p) := by
  rw [← one_mul (density (ready B p))]
  apply rate_le
  intro ε he
  obtain ⟨j,⟨⟨uj,pj⟩,fj⟩,tj⟩ :=
    (((usable_often.and (prime_event hp)).and (panel_event ps)).and
      (tax_event 2 (ε/2) (by positivity))).exists
  have t := insert_at (P:=ready B p) (B:=hit B p) uj hp pj
    (fun i e => e.2.1)
    (fun i e g => fit_insert (panel_prime j) (positive _) (positive _)
      (shift g).2.1 e.2.2.1 (.inl e.2.2.2))
    (by
      intro i k bi eq
      constructor
      · suffices mask F (v i) = mask F (v k) from (hm _ _ this).mp bi.1
        ext q
        by_cases h : q ∈ F
        · have nq : q ≠ p := fun e => out (e ▸ h)
          simpa only [mem_insert,nq,false_or,mask,mem_filter,h,fj h,true_and] using
            Finset.ext_iff.mp eq q
        simp only [mask,mem_filter,h,false_and]
      have h : p ∈ mask (panel j) (v k) := eq ▸ mem_insert_self _ _
      exact (mem_filter.mp h).2)
  filter_upwards [t (ε/2) (by positivity)] with n hn
  linarith only [hn,mul_le_mul_of_nonneg_right tj (by positivity : 0 ≤ (n:ℝ))]

lemma ready_count (B : ℕ → Prop) (p : ℕ) :
    density (obs B) ≤ density (ready B p) +
      (density (hit B p)+density (hit B p)+density (hit B p)) +
      (density (exit (obs B))+density (exit (obs B))) := by
  apply (bit_event (obs B)).mono (((bit_two (ready B p)).add
    (((bit_event (hit B p)).add (bit_shift (hit B p))).add (bit_two (hit B p)))).add
      ((bit_event (exit (obs B))).add (bit_shift (exit (obs B)))))
  apply Eventually.of_forall
  intro i
  have aux : obs B i → ready B p (i+2) ∨ hit B p i ∨ hit B p (i+1) ∨
      hit B p (i+2) ∨ exit (obs B) i ∨ exit (obs B) (i+1) := by
    simp only [obs,ready,hit,exit,X,Y,show i+2-1=i+1 by omega,Nat.add_sub_cancel]
    tauto
  unfold bit
  split_ifs <;> first | norm_num; done | exfalso; tauto

lemma lower {L : ℝ}
    (hp : p.Prime) (ps : primes F) (out : p ∉ F) (hm : Marked F B)
    (he : density (exit (obs B)) ≤ L*density (obs B)) (hL : 1/(p:ℝ) ≤ L) :
    (1-4*L)*density (obs B) ≤ p*density (hit B p) := by
  have b := nonneg (obs B)
  linarith only [insertion hp ps out hm,ready_count B p,upper hp ps out hm,he,
    mul_le_mul_of_nonneg_right hL b]

end
end PrimeStream.Clean.Crowd
/-! A relative exit bound for simultaneous activity. -/
namespace PrimeStream.Clean.Crowd
open Finset Filter Match Sieve
noncomputable section
open scoped Classical

def width (T : Finset ℕ) : ℝ := ∑ q ∈ T, (1:ℝ)/q
def active (I : Finset ℕ) (S : ℕ → Finset ℕ) (n : ℕ) : Prop :=
  ∀ p ∈ I, ∃ q ∈ S p, q ∣ n
def without (I : Finset ℕ) (S : ℕ → Finset ℕ) (r n : ℕ) : Prop :=
  ∀ p ∈ I, ∃ q ∈ S p, q ≠ r ∧ q ∣ n

structure Pack (I : Finset ℕ) (S : ℕ → Finset ℕ) : Prop where
  missed : ∀ p ∈ I, Fails (S p)
  anchor : ∀ p ∈ I, p ∈ S p
  apart : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → Disjoint (S p) (S q)

variable {I J : Finset ℕ} {S : ℕ → Finset ℕ} {p q r : ℕ}

lemma active_mark (I : Finset ℕ) (S : ℕ → Finset ℕ) :
    Marked (I.biUnion S) (active I S) := by
  intro x y e
  unfold active
  refine forall_congr' fun p => forall_congr' fun hp =>
    exists_congr fun q => ?_
  by_cases hq : q ∈ S p
  · exact and_congr_right fun _ => marked_dvd (mem_biUnion.mpr ⟨p,hp,hq⟩) x y e
  simp [hq]

lemma without_mark (I : Finset ℕ) (S : ℕ → Finset ℕ) (r : ℕ) :
    Marked ((I.biUnion S).erase r) (without I S r) := by
  intro x y e
  unfold without
  refine forall_congr' fun p => forall_congr' fun hp =>
    exists_congr fun q => ?_
  by_cases hq : q ∈ S p
  · by_cases qr : q ≠ r
    · exact and_congr_right fun _ => and_congr_right fun _ =>
        marked_dvd (mem_erase.mpr ⟨qr,mem_biUnion.mpr ⟨p,hp,hq⟩⟩) x y e
    simp [qr]
  simp [hq]

lemma Pack.prime (K : Pack I S) {p q : ℕ} (hp : p ∈ I) (hq : q ∈ S p) : q.Prime := by
  obtain ⟨m,_,e,_⟩ := K.missed p hp
  exact Nat.prime_of_mem_primeFactors (e.symm ▸ hq : q ∈ m.primeFactors)

lemma Pack.factors (K : Pack I S) : primes (I.biUnion S) := by
  intro q h
  obtain ⟨p,hp,hq⟩ := mem_biUnion.mp h
  exact K.prime hp hq

lemma Pack.sub (K : Pack I S) (s : J ⊆ I) : Pack J S :=
  ⟨fun p hp => K.missed p (s hp),fun p hp => K.anchor p (s hp),
    fun p hp q hq => K.apart p (s hp) q (s hq)⟩

lemma Pack.few (K : Pack I S) (h : r ∈ I.biUnion S) :
    density (hit (without I S r) r) ≤ (1/(r:ℝ)) * density (obs (active I S)) := by
  have u := upper (K.factors r h)
    (fun t ht => K.factors t (mem_erase.mp ht).2) (notMem_erase r (I.biUnion S))
    (without_mark I S r)
  apply u.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply density_mono
  intro i hi p hp
  obtain ⟨q,hq,_,d⟩ := hi p hp
  exact ⟨q,hq,d⟩

lemma Pack.escape (K : Pack I S) :
    ∀ᶠ i in atTop, exit (obs (active I S)) i →
        ∃ r ∈ I.biUnion S, hit (without I S r) r i := by
  have core : ∀ p ∈ I, ∀ᶠ i in atTop,
      ¬ mixed (S p) i → mark (S p) i → mark (S p) (i+1) :=
    fun p h => follows (Subset.refl _) (K.missed p h)
  filter_upwards [finite_event core] with i ok
  rintro ⟨a,b⟩
  obtain ⟨p,hp,mp⟩ : ∃ p ∈ I, mixed (S p) i := by
    by_contra! no
    exact b (fun p hp => ok p hp (no p hp) (a p hp))
  obtain ⟨r,hr,t,ht,ne,hrv,htv⟩ := mp
  refine ⟨r,mem_biUnion.mpr ⟨p,hp,hr⟩,?_,hrv⟩
  intro q hq
  by_cases eq : p=q
  · subst q
    exact ⟨t,ht,Ne.symm ne,htv⟩
  obtain ⟨z,hz,d⟩ := a q hq
  exact ⟨z,hz,(fun e => disjoint_left.mp (K.apart p hp q hq eq) hr (e ▸ hz)),d⟩

lemma Pack.boundary (K : Pack I S) :
    density (exit (obs (active I S))) ≤ width (I.biUnion S)*density (obs (active I S)) := by
  unfold width
  rw [sum_mul]
  exact (density_union (fun r => hit (without I S r) r) K.escape).trans
    (sum_le_sum fun _ h => K.few h)

lemma Pack.out (K : Pack I S) (s : J ⊆ I) (h : p ∈ I) (t : p ∉ J) (h' : q ∈ S p) :
    q ∉ J.biUnion S := by
  intro a
  obtain ⟨r,hr,hq⟩ := mem_biUnion.mp a
  exact disjoint_left.mp (K.apart p h r (s hr) (fun e => t (e ▸ hr))) h' hq

lemma width_mono (s : J ⊆ I) : width J ≤ width I :=
  sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => by positivity)

lemma Pack.conditional (K : Pack I S) (s : J ⊆ I) (h : p ∈ I) (t : p ∉ J) :
    (1-4*width (I.biUnion S))*density (obs (active J S)) ≤
      p*density (hit (active J S) p) := by
  have hj := K.sub s
  have hp := K.anchor p h
  apply lower (K.prime h hp) hj.factors (K.out s h t hp) (active_mark J S)
  · refine hj.boundary.trans (mul_le_mul_of_nonneg_right (width_mono ?_) (nonneg _))
    intro r h
    obtain ⟨x,hx,hz⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨x,s hx,hz⟩
  · unfold width
    exact single_le_sum (f:=fun r : ℕ => 1/(r:ℝ)) (fun _ _ => by positivity)
      (mem_biUnion.mpr ⟨p,h,hp⟩)

lemma Pack.positive_joint (K : Pack I S) (slim : 4*width (I.biUnion S)<1) :
    0 < density (obs (active I S)) := by
  suffices ∀ J ⊆ I, 0 < density (obs (active J S)) from this I (Subset.refl _)
  intro J
  induction J using Finset.induction_on with
  | empty =>
    intro _
    rw [density_top (obs (active ∅ S)) (fun _ p hp => False.elim (notMem_empty _ hp))]
    exact zero_lt_one
  | @insert p J np ih =>
    intro s
    have h := s (mem_insert_self p J)
    have jt := (subset_insert p J).trans s
    have u := K.conditional jt h np
    have pp := lt_of_lt_of_le (mul_pos (sub_pos.mpr slim) (ih jt)) u
    have ph := pos_of_mul_pos_right pp (by positivity : (0:ℝ) ≤ p)
    apply ph.trans_le
    apply density_mono
    intro i hi q hq
    rcases mem_insert.mp hq with rfl|m
    · exact ⟨q,K.anchor q h,hi.2⟩
    exact hi.1 q m

end
end PrimeStream.Clean.Crowd
/-! One lag-two exception for a whole family of distinguished primes. -/
namespace PrimeStream.Clean.Crowd
open Finset Filter Match Sieve
noncomputable section
open scoped Classical

variable {I : Finset ℕ} {S : ℕ → Finset ℕ} {p : ℕ}

def tally (B : ℕ → Prop) (I : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ I, bit (hit B p) n

lemma lag (B : ℕ → Prop) (pr : primes I) {i : ℕ} (hi : 1 ≤ i) :
    tally B I i + tally B I (i+1) + tally B I (i+2) ≤ I.card + (1:ℝ) := by
  obtain ⟨n,rfl⟩ : ∃ n, i=n+1 := ⟨i-1,by omega⟩
  obtain ⟨c,_,one⟩ := isPrimePow_iff_unique_prime_dvd.mp (greedy n).1.1.1
  unfold tally
  rw [←sum_add_distrib,←sum_add_distrib]
  have step : ∀ p ∈ I,
      bit (hit B p) (n+1) + bit (hit B p) (n+2) + bit (hit B p) (n+3)
        ≤ 1 + (if p=c then (1:ℝ) else 0) := by
    intro p hp
    have h₁ : hit B p (n+1) → ¬ hit B p (n+2) :=
      fun a b => no_adjacent (pr _ hp) a.2 b.2
    have h₂ : hit B p (n+2) → ¬ hit B p (n+3) :=
      fun a b => no_adjacent (pr _ hp) a.2 b.2
    have h₃ : hit B p (n+1) → hit B p (n+3) → p=c :=
      fun a b => one p ⟨pr p hp,Nat.dvd_gcd a.2 b.2⟩
    unfold bit
    split_ifs <;> first | norm_num; done | exfalso; tauto
  apply (sum_le_sum step).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  gcongr
  rw [sum_boole]
  suffices #(I.filter fun p => p=c) ≤ 1 by exact_mod_cast this
  refine le_trans (card_le_card ?_) (card_singleton c).le
  intro q hq
  exact mem_singleton.mpr (mem_filter.mp hq).2

lemma no_tally {i : ℕ} {B : ℕ → Prop} (n : ¬obs B i) : tally B I i = 0 := by
  unfold tally
  apply sum_eq_zero
  intro p hp
  exact if_neg (fun h => n h.1)

lemma gated (B : ℕ → Prop) (pr : primes I) {i : ℕ} (hi : 1 ≤ i) :
    tally B I i + tally B I (i+1) + tally B I (i+2) ≤
    ((I.card:ℝ)+1) * (bit (obs B) (i+2) + bit (exit (obs B)) i +
      bit (exit (obs B)) (i+1)) := by
  by_cases h : obs B i ∨ obs B (i+1) ∨ obs B (i+2)
  · apply (lag B pr hi).trans
    apply le_mul_of_one_le_right (by positivity)
    unfold bit exit
    split_ifs <;> first | norm_num; done | exfalso; tauto
  push Not at h
  rw [no_tally h.1,no_tally h.2.1,no_tally h.2.2]
  simp [bit,exit,h.1,h.2.1,h.2.2]

lemma total (B : ℕ → Prop) (pr : primes I) :
    3*(∑ p ∈ I, density (hit B p)) ≤
      ((I.card:ℝ)+1)*(density (obs B) + 2*density (exit (obs B))) := by
  let v := ∑ p ∈ I, density (hit B p)
  have m₀ : E (tally B I) v :=
    E.sum (F:=fun p => bit (hit B p)) (v:=fun p => density (hit B p)) fun _ _ => bit_event _
  have m₁ : E (fun i => tally B I (i+1)) v :=
    E.sum (F:=fun p i => bit (hit B p) (i+1)) (v:=fun p => density (hit B p))
      fun _ _ => bit_shift _
  have m₂ : E (fun i => tally B I (i+2)) v :=
    E.sum (F:=fun p i => bit (hit B p) (i+2)) (v:=fun p => density (hit B p))
      fun _ _ => bit_two _
  have rhs := (((bit_two (obs B)).add (bit_event (exit (obs B)))).add
    (bit_shift (exit (obs B)))).mul ((I.card:ℝ)+1)
  have b := ((m₀.add m₁).add m₂).mono rhs
    ((eventually_ge_atTop 1).mono fun _ hn => gated B pr hn)
  rw [show 3*v=v+v+v by ring,show density (obs B)+2*density (exit (obs B))=
      density (obs B)+density (exit (obs B))+density (exit (obs B)) by ring]
  exact b

lemma Pack.joint_upper (K : Pack I S) (h : p ∈ I) :
    density (obs (active I S)) ≤ width (S p) * density (obs (active (I.erase p) S)) := by
  let J := I.erase p
  have j : J ⊆ I := erase_subset _ _
  have out : p ∉ J := notMem_erase _ _
  have a : ∀ i, obs (active I S) i → ∃ q ∈ S p, hit (active J S) q i := by
    intro i t
    obtain ⟨q,hq,w⟩ := t p h
    exact ⟨q,hq,(fun r hr => t r (j hr)),w⟩
  unfold width
  rw [sum_mul]
  apply (density_union (fun q => hit (active J S) q) (Eventually.of_forall a)).trans
  exact sum_le_sum fun q hq =>
    upper (K.prime h hq) (K.sub j).factors (K.out j h out hq) (active_mark J S)

lemma Pack.hit_lower (K : Pack I S) (h : p ∈ I) (slim : 4*width (I.biUnion S)<1)
    {s : ℝ} (cap : (p:ℝ)*width (S p) ≤ s) :
    (1-4*width (I.biUnion S))*density (obs (active I S)) ≤ s*density (hit (active I S) p) := by
  have ht := K.conditional (erase_subset p I) h (notMem_erase p I)
  have sz : 0 ≤ width (S p) := by unfold width; positivity
  have he : density (hit (active (I.erase p) S) p) ≤ density (hit (active I S) p) := by
    apply density_mono
    rintro i ⟨a,b⟩
    refine ⟨?_,b⟩
    intro r hr
    by_cases eq : r=p
    · subst r
      exact ⟨p,K.anchor p h,b⟩
    exact a r (mem_erase.mpr ⟨eq,hr⟩)
  apply (mul_le_mul_of_nonneg_left (K.joint_upper h) (sub_nonneg.mpr slim.le)).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left ht sz).trans
  rw [←mul_assoc,mul_comm (width (S p))]
  exact mul_le_mul cap he (nonneg _) ((mul_nonneg (Nat.cast_nonneg p) sz).trans cap)

lemma Pack.pressure (K : Pack I S) (slim : 4*width (I.biUnion S)<1)
    {s : ℝ} (ns : 0 ≤ s) (cap : ∀ p ∈ I, (p:ℝ)*width (S p) ≤ s) :
    3*(I.card:ℝ)*(1-4*width (I.biUnion S)) ≤ s*(I.card+1)*(1+2*width (I.biUnion S)) := by
  have pr : primes I := fun p h => K.prime h (K.anchor p h)
  have low := sum_le_sum (s:=I) fun p hp => K.hit_lower hp slim (cap p hp)
  rw [sum_const,nsmul_eq_mul,←mul_sum] at low
  have h := total (active I S) pr
  let a := density (obs (active I S))
  let L := width (I.biUnion S)
  apply (mul_le_mul_iff_left₀ (K.positive_joint slim)).mp
  calc
    _ = 3*((I.card:ℝ)*((1-4*L)*a)) := by dsimp [a,L]; ring
    _ ≤ 3*(s*∑ p ∈ I, density (hit (active I S) p)) :=
      mul_le_mul_of_nonneg_left low (by norm_num)
    _ = s*(3*∑ p ∈ I, density (hit (active I S) p)) := by ring
    _ ≤ s*((I.card+1)*(a+2*density (exit (obs (active I S))))) :=
      mul_le_mul_of_nonneg_left h ns
    _ ≤ s*((I.card+1)*(a+2*(L*a))) := by
      apply mul_le_mul_of_nonneg_left _ ns
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left K.boundary (by norm_num))
    _ = _ := by dsimp [a,L]; ring

end
end PrimeStream.Clean.Crowd
/-! A fixed minimum cutoff for every reciprocal budget strictly below three.
The size of a support and the exponent on each prime are arbitrary. -/
namespace PrimeStream.Clean.Crowd
open Finset Match OMA.S_oeis_a256224
noncomputable section
open scoped Classical

def Hits (s : ℝ) (F : Finset ℕ) : Prop :=
  ∀ (T : Finset ℕ) (p : ℕ), Fails T → p ∈ T → p*width T ≤ s → ¬ Disjoint T F

lemma more {s : ℝ} (h : ¬∃ F, Hits s F) (D : Finset ℕ) {ε : ℝ} (e : 0 < ε) :
    ∃ T p, Fails T ∧ p ∈ T ∧ p*width T ≤ s ∧ Disjoint T D ∧ width T ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (s/ε)
  have bad : ¬ Hits s (D ∪ range (n+1)) := fun c => h ⟨_,c⟩
  unfold Hits at bad
  push Not at bad
  obtain ⟨T,p,m,z,b,d⟩ := bad
  refine ⟨T,p,m,z,b,disjoint_left.mpr fun q hq k => disjoint_left.mp d hq
    (mem_union.mpr (.inl k)),?_⟩
  have np : n < p := by
    by_contra! no
    exact disjoint_left.mp d z (mem_union.mpr (.inr (mem_range.mpr (by omega))))
  have nt : (n:ℝ) < p := by exact_mod_cast np
  have pt : 0 < (p:ℝ) := lt_of_le_of_lt (Nat.cast_nonneg n) nt
  have a := (div_lt_iff₀ e).mp (hn.trans nt)
  exact le_of_lt ((mul_lt_mul_iff_right₀ pt).mp (b.trans_lt a))

lemma large_pack {s : ℝ} (h : ¬∃ F, Hits s F) (b : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∃ (I : Finset ℕ) (S : ℕ → Finset ℕ), Pack I S ∧ I.card = b ∧
      (∀ p ∈ I, p*width (S p) ≤ s) ∧ width (I.biUnion S) ≤ ε := by
  induction b generalizing ε with
  | zero => exact ⟨∅,fun _ => ∅,⟨by simp,by simp,by simp⟩,rfl,by simp,by simpa [width] using e.le⟩
  | succ b ih =>
    obtain ⟨I,S,K,nb,bd,sz⟩ := ih (ε:=ε/2) (by positivity)
    obtain ⟨T,p,f,hp,cap,di,t⟩ := more h (I.biUnion S) (ε:=ε/2) (by positivity)
    have np : p ∉ I := fun a => disjoint_left.mp di hp (mem_biUnion.mpr ⟨p,a,K.anchor p a⟩)
    let S' (q : ℕ) := if q=p then T else S q
    have now : S' p = T := if_pos rfl
    have old : ∀ q ∈ I, S' q = S q := fun q hq => if_neg (fun e : q=p => np (e ▸ hq))
    have sep : ∀ q ∈ I, Disjoint T (S q) := by
      intro q hq
      exact disjoint_left.mpr fun x hx k => disjoint_left.mp di hx
        (mem_biUnion.mpr ⟨q,hq,k⟩)
    refine ⟨insert p I,S',⟨?_,?_,?_⟩,(card_insert_of_notMem np).trans (by rw [nb]),?_,?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl|a
      · rwa [now]
      rw [old _ a]
      exact K.missed _ a
    · intro q hq
      rcases mem_insert.mp hq with rfl|a
      · rwa [now]
      rw [old _ a]
      exact K.anchor _ a
    · intro q hq r hr ne
      rcases mem_insert.mp hq with rfl|a
      · have m := (mem_insert.mp hr).resolve_left ne.symm
        rw [now,old _ m]
        exact sep _ m
      rcases mem_insert.mp hr with rfl|m
      · rw [now,old _ a]
        exact (sep _ a).symm
      rw [old _ a,old _ m]
      exact K.apart _ a _ m ne
    · intro q hq
      rcases mem_insert.mp hq with rfl|a
      · rwa [now]
      rw [old _ a]
      exact bd _ a
    have union : I.biUnion S' = I.biUnion S := by
      ext x
      simp only [mem_biUnion]
      exact exists_congr fun q => and_congr_right fun m => by rw [old q m]
    rw [biUnion_insert,now,union]
    unfold width at *
    rw [sum_union di]
    linarith only [sz,t]

theorem finite_barrier {s : ℝ} (ns : 0 ≤ s) (small : s < 3) :
    ∃ F, Hits s F := by
  by_contra fail
  let ε : ℝ := (3-s)/36
  have he : 0 < ε := by dsimp [ε]; linarith
  have gap : 0 < 3-s-18*ε := by dsimp [ε]; linarith
  obtain ⟨b,hb⟩ := exists_nat_gt (s*(1+2*ε)/(3-s-18*ε))
  obtain ⟨I,S,K,k,cap,w⟩ := large_pack fail b he
  have slim : 4*width (I.biUnion S) < 1 := by dsimp [ε] at w; linarith
  have r := K.pressure slim ns cap
  rw [k] at r
  have t : 3*(b:ℝ)*(1-4*ε) ≤ s*(b+1)*(1+2*ε) := by
    apply le_trans _ (r.trans ?_)
    · exact mul_le_mul_of_nonneg_left (by linarith only [w]) (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith only [w]) (by positivity)
  linarith only [t,(div_lt_iff₀ gap).mp hb,
    mul_le_mul_of_nonneg_right small.le (show 0 ≤ (b:ℝ)*ε by positivity)]

theorem hits_large {s : ℝ} (ns : 0 ≤ s) (small : s < 3) :
    ∃ P : ℕ, ∀ m p : ℕ, 0 < m → p ∈ m.primeFactors →
      (∀ q ∈ m.primeFactors, P ≤ q) → p*width m.primeFactors ≤ s →
      ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  obtain ⟨F,h⟩ := finite_barrier ns small
  refine ⟨F.sup id + 1,?_⟩
  intro m p hm hp big cap
  by_contra! absent
  apply h m.primeFactors p ⟨m,hm,rfl,absent⟩ hp cap
  apply disjoint_left.mpr
  intro q hq k
  have hi : q ≤ F.sup id := le_sup (f:=id) k
  exact (Nat.not_succ_le_self _) ((big q hq).trans hi)

theorem reciprocal {δ : ℝ} (hd : 0 < δ) :
    ∃ P : ℕ, ∀ m p : ℕ, 0 < m → p ∈ m.primeFactors →
      (∀ q ∈ m.primeFactors, P ≤ q) →
      (p:ℝ) * (∑ q ∈ m.primeFactors.erase p, (1:ℝ)/q) ≤ 2-δ →
      ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  obtain ⟨P,w⟩ := hits_large (s:=max 0 (3-δ)) (le_max_left _ _)
    (max_lt (by norm_num) (by linarith))
  refine ⟨P,fun m p hm hp b h => w m p hm hp b ?_⟩
  have pp : (p:ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  apply le_trans _ (le_max_right _ _)
  unfold width
  rw [← add_sum_erase _ _ hp,mul_add,mul_one_div,div_self pp]
  linarith only [h]

end
end PrimeStream.Clean.Crowd

theorem OMA.solution : OMA.R_oeis_a256224_R2_H1_R3.H1 :=
  fun _ hd => PrimeStream.Clean.Crowd.reciprocal hd
