import OMAReductions.R_oeis_a256224_R1_H2_R2
import Mathlib

/-!
# A256224: two deterministic charges on the actual greedy word

Source https://oeis.org/A256224. Statement by @max-otc. This uses
@perturbedmuffin's list invariant (R1). The zero-based stream and
greedy rule below adapt the elementary stream description of
@jh005479-sudo (R2). See also @TheBeems' exact-support exchanges and
@vavo's report on blocking a candidate. The count with both
predecessors and the resulting two inequalities are the point here.

Label each term by the primes it shares with the missed number.
Eventually a singleton is always followed by a nonempty label.
A singleton p is thus followed by a label counted in C. If an
empty output is not counted in G, its preceding two positions
include p. Either one gives a mixed label, or the earlier is
the singleton p and the later must have size at least two.
The two shifts cost at most 2D and this last case costs E.
-/

namespace PrimeStream
open OMA.S_oeis_a256224 OMA.R_oeis_a256224_R1
open Finset
noncomputable section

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

end
end PrimeStream

/-!
# A three-position obstruction to an omitted term in A256224

The stream definitions are by @max-otc and the elementary invariants in
BirthBase adapt R2 by @jh005479-sudo. The public work of @vavo uses an
individual pair. Here the last two terms preceding a clean output control
an excess count. These are deterministic implications for the actual stream.
-/
namespace PrimeStream.Charge
open Finset Filter OMA.S_oeis_a256224
noncomputable section
open scoped Classical

def label (m i : ℕ) := m.primeFactors.filter fun r => r ∣ v i

def blank (m i : ℕ) := (label m i).card = 0
def only (p m i : ℕ) := p ∈ label m i ∧ (label m i).card = 1
def other (p m i : ℕ) := p ∉ label m i ∧ 1 ≤ (label m i).card
def mixed (p m i : ℕ) := p ∈ label m i ∧ 2 ≤ (label m i).card
def many (p m i : ℕ) := p ∉ label m i ∧ 2 ≤ (label m i).card
def free (p m i : ℕ) := blank m i ∧ p ∉ label m (i-1) ∧ p ∉ label m (i-2)

theorem away {p m i : ℕ} (h : p ∈ label m i) : p ∉ label m (i+1) := by
  obtain ⟨hp,d⟩ := mem_filter.mp h
  intro h'
  have g := Nat.dvd_gcd d (mem_filter.mp h').2
  rw [show Nat.gcd (v i) (v (i+1)) = 1 from adjacent i] at g
  exact (Nat.mem_primeFactors.mp hp).1.not_dvd_one g

theorem legal {m i : ℕ} (hm : 0 < m)
    (hs : (label m i).card = 1) (hb : blank m (i+1)) : rule (v i) (v (i+1)) m := by
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hs
  have mem : p ∈ label m i := by rw [hp]; exact mem_singleton_self _
  obtain ⟨h1,hd⟩ := mem_filter.mp mem
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp h1
  refine free_choice hm pr dv hd (adjacent i) ?_
  intro q hq
  obtain ⟨ne,hq⟩ := mem_erase.mp hq
  constructor
  · intro he
    have h : q ∈ label m i := mem_filter.mpr ⟨hq,he⟩
    exact ne (mem_singleton.mp (hp ▸ h : q ∈ ({p} : Finset ℕ)))
  · intro he
    have h : q ∈ label m (i+1) := mem_filter.mpr ⟨hq,he⟩
    have h' := Finset.card_pos.mpr ⟨_,h⟩
    exact h'.ne' hb

def shield (m i : ℕ) := (label m i).card = 1 → 1 ≤ (label m (i+1)).card

theorem eventually_shield {m : ℕ} (hm : 0 < m) (miss : ∀ i, v i ≠ m) :
    ∃ K, ∀ i ≥ K, shield m i := by
  have lim : Tendsto v atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using v_inj.tendsto_cofinite
  obtain ⟨K,hK⟩ := eventually_atTop.1 (lim.eventually (eventually_gt_atTop m))
  refine ⟨K+1,?_⟩
  rintro (_|i) hi h
  · omega
  by_contra h'
  have hb : blank m (i+1+1) := by unfold blank; omega
  have lo := (greedy i).2 m (legal hm h hb) (fun j _ => miss j)
  exact (not_le_of_gt (hK (i+3) (by omega))) lo

def count (P : ℕ → Prop) (n : ℕ) := ((range n).filter P).card

theorem count_succ (P : ℕ → Prop) (n : ℕ) :
    count P (n+1) = count P n + if P n then 1 else 0 := by
  unfold count
  rw [range_add_one,filter_insert]
  split <;> simp [*]

end
end PrimeStream.Charge

namespace PrimeStream.Charge
open Finset Filter OMA.S_oeis_a256224
noncomputable section
open scoped Classical

theorem block_next {p m i : ℕ} (hi : shield m i) (h : only p m i) : other p m (i+1) :=
  ⟨away h.1, hi h.2⟩

/-- If neither of the last two positions is mixed and the most recent
one does not carry at least two other primes, an empty output must have
had both inputs free of p. -/
theorem block_blank {p m i : ℕ} (hi : shield m i) (hj : shield m (i+1))
    (h : blank m (i+2)) :
    free p m (i+2) ∨ mixed p m i ∨ mixed p m (i+1) ∨ many p m (i+1) := by
  have nc : (label m (i+1)).card ≠ 1 := by
    intro e
    have ho := hj e
    change (label m (i+1+1)).card = 0 at h
    omega
  by_cases d : 2 ≤ (label m (i+1)).card
  · by_cases t : p ∈ label m (i+1)
    · exact Or.inr (Or.inr (Or.inl ⟨t,d⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨t,d⟩))
  have e : (label m (i+1)).card = 0 := by omega
  have a : p ∉ label m (i+1) := by rw [Finset.card_eq_zero.mp e]; simp
  by_cases b : p ∈ label m i
  · have lo : 0 < (label m i).card := card_pos.mpr ⟨p,b⟩
    unfold shield at hi
    exact Or.inr (Or.inl ⟨b,by omega⟩)
  · exact Or.inl ⟨h,a,b⟩

theorem count_le (P : ℕ → Prop) (n : ℕ) : count P n ≤ n :=
  (card_le_card (filter_subset P _)).trans (le_of_eq (card_range n))

theorem mono_count (P : ℕ → Prop) {n N : ℕ} (hn : n ≤ N) : count P n ≤ count P N :=
  card_le_card (filter_subset_filter _ (range_mono hn))

theorem cost_only {p m K : ℕ} (hs : ∀ i ≥ K, shield m i) (n : ℕ) (h : K ≤ n) :
    count (only p m) n ≤ count (other p m) (n+1) + K := by
  induction n, h using Nat.le_induction with
  | base => exact (count_le _ _).trans (Nat.le_add_left _ _)
  | succ n hn ih =>
    rw [count_succ, count_succ (other p m) (n+1)]
    by_cases b : only p m n
    · rw [if_pos b, if_pos (block_next (hs n hn) b)]; omega
    · rw [if_neg b]; omega

theorem cost_blank {p m K : ℕ} (hs : ∀ i ≥ K, shield m i) (n : ℕ) (h : K ≤ n) :
    count (blank m) (n+2) ≤ count (free p m) (n+2) +
      count (mixed p m) n + count (mixed p m) (n+1) + count (many p m) (n+1) + K+2 := by
  induction n, h using Nat.le_induction with
  | base =>
    have := count_le (blank m) (K+2)
    omega
  | succ n hn ih =>
    rw [count_succ (blank m) (n+2), count_succ (free p m) (n+2),
        count_succ (mixed p m) (n+1), count_succ (mixed p m) n, count_succ (many p m) (n+1)]
    rw [count_succ (mixed p m) n] at ih
    by_cases b : blank m (n+2)
    · rw [if_pos b]
      rcases block_blank (p:=p) (hs n hn) (hs (n+1) (by omega)) b with b|b|b|b <;>
        simp only [if_pos b] at ih ⊢ <;> omega
    · rw [if_neg b]; omega

theorem charge {m : ℕ} (p : ℕ) (hm : 0 < m)
    (miss : ∀ n, 1 ≤ n → a n ≠ m) :
    ∃ K : ℕ, ∀ n ≥ K,
      count (only p m) n ≤ count (other p m) n + K ∧
      count (blank m) n ≤ count (free p m) n +
        2 * count (mixed p m) n + count (many p m) n + K := by
  have h : ∀ i, v i ≠ m := fun i => by rw [← original]; exact miss _ (by omega)
  obtain ⟨k,hk⟩ := eventually_shield hm h
  refine ⟨k+2,?_⟩
  rintro (_|(_|n)) hn
  · omega
  · omega
  change count (only p m) (n+2) ≤ count (other p m) (n+2) + (k+2) ∧
    count (blank m) (n+2) ≤ count (free p m) (n+2) + 2 * count (mixed p m) (n+2) + count (many p m) (n+2) + (k+2)
  have h' : k ≤ n := by omega
  have h₁ := cost_only (p:=p) hk (n+2) (by omega)
  rw [count_succ (other p m) (n+2)] at h₁
  have h₂ := cost_blank (p:=p) hk n h'
  have h₃ := mono_count (mixed p m) (show n ≤ n+2 by omega)
  have h₄ := mono_count (mixed p m) (show n+1 ≤ n+2 by omega)
  have h₅ := mono_count (many p m) (show n+1 ≤ n+2 by omega)
  constructor
  · split at h₁ <;> omega
  · omega

end
end PrimeStream.Charge

namespace PrimeStream.Charge
open Finset Filter OMA.S_oeis_a256224
open scoped Classical

theorem replace_support {x y z m : ℕ} (h : rule x y z)
    (hz : 0 < z) (hm : 0 < m) (eq : z.primeFactors = m.primeFactors) :
    rule x y m := by
  have equiv (r : ℕ) (hr : r.Prime) : r ∣ z ↔ r ∣ m := by
    constructor
    · intro hd
      have h' := Nat.mem_primeFactors.mpr ⟨hr,hd,hz.ne'⟩
      rw [eq] at h'
      exact (Nat.mem_primeFactors.mp h').2.1
    · intro hd
      have h' := Nat.mem_primeFactors.mpr ⟨hr,hd,hm.ne'⟩
      rw [← eq] at h'
      exact (Nat.mem_primeFactors.mp h').2.1
  obtain ⟨p,⟨pr,hd⟩,hu⟩ := isPrimePow_iff_unique_prime_dvd.mp h.1
  constructor
  · refine isPrimePow_iff_unique_prime_dvd.mpr ⟨p,⟨pr,Nat.dvd_gcd
      (hd.trans (Nat.gcd_dvd_left _ _))
      ((equiv p pr).mp (hd.trans (Nat.gcd_dvd_right _ _)))⟩,?_⟩
    rintro r ⟨hr,dr⟩
    exact hu r ⟨hr,Nat.dvd_gcd (dr.trans (Nat.gcd_dvd_left _ _))
      ((equiv r hr).mpr (dr.trans (Nat.gcd_dvd_right _ _)))⟩
  · by_contra hy
    obtain ⟨r,hr,dy,dm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hy
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,hr,dy,(equiv r hr).mpr dm⟩) h.2

theorem eventually_other {m : ℕ} (hm : 0 < m) (miss : ∀ n, 1 ≤ n → a n ≠ m) :
    ∃ K : ℕ, ∀ i ≥ K, (a (i+1)).primeFactors ≠ m.primeFactors := by
  have lim : Tendsto v atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using v_inj.tendsto_cofinite
  obtain ⟨K,hK⟩ := eventually_atTop.1 (lim.eventually (eventually_gt_atTop m))
  refine ⟨K+3,?_⟩
  intro i hi h
  rw [original] at h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ i by omega)
  have h' : ∀ k, v k ≠ m := fun k => by rw [← original]; exact miss _ (by omega)
  have adm := replace_support (greedy j).1.1 (positive _) hm h
  exact not_le_of_gt (hK (j+3) (by omega)) ((greedy j).2 m adm (fun k _ => h' k))

end PrimeStream.Charge

open PrimeStream PrimeStream.Charge

theorem OMA.solution : OMA.R_oeis_a256224_R1_H2_R2.H1 := by
  intro m hm miss
  refine ⟨eventually_other hm miss, ?_⟩
  intro p mask
  have eq : mask = label m := by
    funext i
    dsimp only [mask, label]
    rw [original]
  rw [eq]
  exact charge p hm miss
