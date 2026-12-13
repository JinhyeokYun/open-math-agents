import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1
import Mathlib

-- Credit: @JinhyeokYun
/- Recover missing lower bounds by periodic induction. The sparse-divisor and energy estimates reuse our previously submitted proofs in PR #278486. -/
namespace Law396
open Finset Filter
open scoped Classical Topology

def Smooth (u T n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p^u ≤ T

noncomputable def hit (u T : ℕ) (A : Finset ℕ) (n : ℕ) : ℝ :=
  if ∀ a ∈ A, Smooth u T (n+1+a) then 1 else 0

noncomputable def err (u q T : ℕ) (d : ℝ) (A : Finset ℕ) (G : ℕ → Prop) : ℝ :=
  ∑ n ∈ range (q*T), if G (n+1) then hit u T A n - d^A.card else 0

def Upper (u : ℕ) (d : ℝ) : Prop :=
  ∀ (A : Finset ℕ) (q : ℕ), 0 < q → ∀ (G : ℕ → Prop) (P : ℕ), 0 < P →
    (∀ n, G (n+P) ↔ G n) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℕ in atTop, err u q T d A G ≤ ε*T

def Full (u : ℕ) (d : ℝ) : Prop :=
  ∀ (A : Finset ℕ) (q : ℕ), 0 < q → ∀ (G : ℕ → Prop) (P : ℕ), 0 < P →
    (∀ n, G (n+P) ↔ G n) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℕ in atTop, |err u q T d A G| ≤ ε*T

def Single (u : ℕ) (d : ℝ) : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ (G : ℕ → Prop) (P : ℕ), 0 < P →
    (∀ n, G (n+P) ↔ G n) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℕ in atTop, |err u q T d {0} G| ≤ ε*T

end Law396

namespace Upper396
open Finset Filter
open scoped Classical

def hitP (p n : ℕ) : ℝ := if p ∣ n then 1 else 0
noncomputable def prMean (P : Finset ℕ) : ℝ := ∑ p ∈ P, 1 / (p : ℝ)
def prCount (P : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ P, hitP p n

lemma richPrimes (B : ℝ) : ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ B < prMean P := by
  by_contra! h
  apply not_summable_one_div_on_primes
  apply summable_of_sum_le (c := B)
  · intro n
    simp only [Set.indicator, Pi.zero_apply]
    split <;> positivity
  intro S
  have v := h (S.filter Nat.Prime) (fun p hp => (mem_filter.mp hp).2)
  simpa [prMean, sum_filter, Set.indicator] using v

lemma exactHit (p N : ℕ) (pos : 0 < p) (dv : p ∣ N) :
    ∑ n ∈ Icc 1 N, hitP p n = (N : ℝ) * (1 / p) := by
  have eq : (Icc 1 N).filter (fun n => p ∣ n) =
      (Icc 1 (N/p)).image (fun m => m*p) := by
    ext n
    simp only [mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨hn,hl⟩,hd⟩
      exact ⟨n/p, ⟨Nat.div_pos (Nat.le_of_dvd hn hd) pos, Nat.div_le_div_right hl⟩,
        Nat.div_mul_cancel hd⟩
    · rintro ⟨m, ⟨hm,h⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hm pos,(Nat.le_div_iff_mul_le pos).mp h⟩, dvd_mul_left _ _⟩
  unfold hitP
  rw [sum_boole, eq, card_image_of_injective _ (mul_left_injective₀ (Nat.ne_of_gt pos)),
    Nat.card_Icc, Nat.add_sub_cancel, mul_one_div]
  apply (eq_div_iff (by exact_mod_cast pos.ne' : (p:ℝ) ≠ 0)).mpr
  exact_mod_cast Nat.div_mul_cancel dv

lemma crossed (p q N : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (d1 : p ∣ N) (d2 : q ∣ N) :
    ∑ n ∈ Icc 1 N, (hitP p n - 1 / (p:ℝ)) * (hitP q n - 1 / (q:ℝ)) ≤
      if q = p then (N : ℝ) * (1 / p) else 0 := by
  simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum,
    exactHit p N hp.pos d1, exactHit q N hq.pos d2, sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul]
  by_cases h : q = p
  · subst q
    rw [if_pos rfl]
    have t : ∀ n, hitP p n * hitP p n = hitP p n := by
      intro n
      unfold hitP
      split <;> simp
    simp only [t,exactHit p N hp.pos d1]
    nlinarith [show 0 ≤ (N:ℝ) * (1 / p) * (1 / p) by positivity]
  · rw [if_neg h]
    have co := (Nat.coprime_primes hp hq).mpr (Ne.symm h)
    have he : ∀ n, hitP p n * hitP q n = hitP (p*q) n := by
      intro n
      have iff : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
        ⟨fun v => ⟨dvd_of_mul_right_dvd v,dvd_of_mul_left_dvd v⟩,
         fun v => co.mul_dvd_of_dvd_of_dvd v.1 v.2⟩
      simp only [hitP,iff]
      by_cases a : p ∣ n <;> by_cases b : q ∣ n <;> simp [a,b]
    simp only [he,exactHit (p*q) N (Nat.mul_pos hp.pos hq.pos)
      (co.mul_dvd_of_dvd_of_dvd d1 d2), Nat.cast_mul, one_div, mul_inv]
    exact le_of_eq (by ring)

lemma blockVar (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (N : ℕ) (hm : ∀ p ∈ P, p ∣ N) :
    ∑ n ∈ Icc 1 N, (prCount P n - prMean P)^2 ≤ (N:ℝ) * prMean P := by
  simp only [prCount, prMean, ← sum_sub_distrib, sq, sum_mul_sum]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro p pp
  rw [sum_comm]
  calc
    _ ≤ ∑ q ∈ P, if q = p then (N:ℝ) * (1 / p) else 0 := by
      apply sum_le_sum
      intro q pq
      exact crossed p q N (hp p pp) (hp q pq) (hm p pp) (hm q pq)
    _ = _ := by simp [pp]



noncomputable def exceptional (P : Finset ℕ) (μ : ℝ) (N : ℕ) :=
  (Icc 1 N).filter (fun n => μ / 8 ≤ |prCount P n - prMean P|)

lemma few (P S : Finset ℕ) (hs : S ⊆ P) (hp : ∀ p ∈ P, Nat.Prime p)
    (μ : ℝ) (eq : μ = prMean P) (hμ : 0 < μ)
    (N : ℕ) (hn : ∏ p ∈ P, p ≤ N) :
    ((exceptional S μ N).card : ℝ) * μ ≤ 128 * N := by
  let M := ∏ p ∈ P, p
  let L := N / M * M + M
  have md : M ∣ L := dvd_add (dvd_mul_left M _) (dvd_refl M)
  have nL : N ≤ L := by
    have hmp : 0 < M := prod_pos fun p h => (hp p h).pos
    have hi := Nat.mod_lt N hmp
    have he := Nat.mod_add_div N M
    dsimp [L]; rw [mul_comm (N/M)]; omega
  have up : (L:ℝ) ≤ 2 * N := by
    have v : L ≤ 2 * N := by
      dsimp [L]; rw [mul_comm (N/M)]
      have ht := Nat.mul_div_le N M
      change M ≤ N at hn
      omega
    exact_mod_cast v
  have eqs : prMean S ≤ μ := by
    rw [eq]
    exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
  have sub : exceptional S μ N ⊆ Icc 1 L :=
    fun _ h => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp h).1).1,
      (mem_Icc.mp (mem_filter.mp h).1).2.trans nL⟩
  have bound : ((exceptional S μ N).card:ℝ) * (μ/8)^2 ≤ 2 * N * μ := by
    calc
      _ = ∑ _n ∈ exceptional S μ N, (μ/8)^2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ n ∈ exceptional S μ N, (prCount S n - prMean S)^2 := by
        apply sum_le_sum
        intro n h
        rw [← sq_abs (prCount S n - prMean S)]
        exact pow_le_pow_left₀ (by positivity) (mem_filter.mp h).2 2
      _ ≤ ∑ n ∈ Icc 1 L, (prCount S n - prMean S)^2 :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
      _ ≤ L * prMean S := blockVar S (fun p h => hp p (hs h)) L
        (fun p h => dvd_trans (dvd_prod_of_mem id (hs h)) md)
      _ ≤ _ := mul_le_mul up eqs (by unfold prMean; positivity) (by positivity)
  apply le_of_mul_le_mul_right _ hμ
  linarith only [bound]

def restP (P : Finset ℕ) (k : ℕ) := P.filter (fun p => ¬p ∣ k)

lemma factorShift (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (k m : ℕ) :
    prCount (restP P k) m - prMean (restP P k) + prCount P k / 2 ≤
    prCount P (k*m) - prMean P := by
  simp only [prCount, prMean, restP, sum_filter, sum_div, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro p h
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
  by_cases d : p ∣ k
  · have v : 1 / (p:ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    simp only [hitP,if_pos d,if_pos (dvd_mul_of_dvd_left d m),if_neg (not_not.mpr d)]
    linarith
  · simp [hitP,(hp p h).dvd_mul,d]



lemma productSupport (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (μ : ℝ) (eq : μ = prMean P) (hμ : 0 < μ)
    (K : Finset ℕ) (Q T : ℕ) (qp : 0 < Q)
    (hk : ∀ k ∈ K, Q ≤ k ∧ μ/2 ≤ prCount P k)
    (mt : ∏ p ∈ P, p ≤ T) (hc : K.card ≤ 2*Q) :
    (((range (Q*T)).filter fun n => ∃ k ∈ K, k ∣ n+1).card:ℝ) * μ ≤
    384 * ((Q*T:ℕ):ℝ) := by
  let E := exceptional P μ (Q*T)
  let G := fun k => (exceptional (restP P k) μ T).image (fun m => k*m)
  let A := (range (Q*T)).filter fun n => ∃ k ∈ K, k ∣ n+1
  have inc : (A.image (fun n => n+1)) ⊆ E ∪ K.biUnion G := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨hn', k, h, dv⟩ := mem_filter.mp hn
    have xle : n+1 ≤ Q*T := mem_range.mp hn'
    obtain ⟨qk,w⟩ := hk k h
    let m := (n+1)/k
    have km : k*m = n+1 := Nat.mul_div_cancel' dv
    have mp : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) dv) (qp.trans_le qk)
    have ml : m ≤ T := by
      apply le_of_mul_le_mul_left _ (qp.trans_le qk)
      rw [km]
      exact xle.trans (Nat.mul_le_mul_right T qk)
    by_cases high : μ/8 ≤ |prCount P (n+1) - prMean P|
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,xle⟩,high⟩)
    refine mem_union_right _ (mem_biUnion.mpr ⟨k,h,mem_image.mpr ⟨m,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨mp,ml⟩,?_⟩,km⟩⟩)
    have v := factorShift P hp k m
    rw [km] at v
    apply le_trans _ (neg_le_abs _)
    linarith only [v,w,(abs_lt.mp (lt_of_not_ge high)).2]
  have cnt := (card_le_card inc).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  rw [card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)] at cnt
  have lT : T ≤ Q*T := by simpa using Nat.mul_le_mul_right T qp
  have e : (E.card:ℝ) * μ ≤ 128 * (Q*T:ℕ) :=
    few P P (Subset.refl _) hp μ eq hμ (Q*T) (mt.trans lT)
  have g (k : ℕ) : ((G k).card:ℝ) * μ ≤ 128 * T := by
    have sub : restP P k ⊆ P := filter_subset _ _
    have z := few P (restP P k) sub hp μ eq hμ T mt
    exact le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr card_image_le) hμ.le) z
  change (A.card:ℝ) * μ ≤ _
  calc
    _ ≤ ((E.card:ℝ) + ∑ k ∈ K, ((G k).card:ℝ)) * μ := by
      apply mul_le_mul_of_nonneg_right _ hμ.le
      exact_mod_cast cnt
    _ ≤ 128 * (Q*T:ℕ) + ∑ _k ∈ K, (128:ℝ) * T := by
      rw [add_mul,sum_mul]
      exact add_le_add e (sum_le_sum fun k _ => g k)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.cast_mul]
      have w : (K.card:ℝ) ≤ 2*Q := by exact_mod_cast hc
      linarith only [mul_le_mul_of_nonneg_right w (Nat.cast_nonneg (α := ℝ) T)]



theorem table (r : ℕ) (rp : 0 < r) (δ : ℝ) (dp : 0 < δ) :
    ∃ Q : ℕ, 0 < Q ∧ ∃ K : Finset ℕ,
    (∀ k ∈ K, Q ≤ k ∧ r*k ≤ (r+1)*Q) ∧ (Q:ℝ) ≤ 2*r*K.card ∧
    ∀ᶠ T : ℕ in atTop, (((range (Q*T)).filter fun n => ∃ k ∈ K, k ∣ n+1).card:ℝ)
      ≤ δ*((Q*T:ℕ):ℝ) := by
  obtain ⟨P,hp,hg⟩ := richPrimes (max (512*(r:ℝ)) (384/δ))
  let μ := prMean P
  have hg1 : 512*(r:ℝ) < μ := (le_max_left _ _).trans_lt hg
  have hg2 : 384 < μ*δ := (div_lt_iff₀ dp).mp ((le_max_right _ _).trans_lt hg)
  have hμ : 0 < μ := lt_trans (by positivity) hg1
  let M := ∏ p ∈ P, p
  let Q := r*M
  let I := Icc Q (Q+M)
  let K := I.filter fun k => μ/2 ≤ prCount P k
  have mp : 0 < M := prod_pos fun p h => (hp p h).pos
  have qp := Nat.mul_pos rp mp
  have lq : M ≤ Q := by simpa using Nat.mul_le_mul_right M rp
  have fit (k : ℕ) (h : k ∈ I) : Q ≤ k ∧ k ≤ 2*Q := by
    obtain ⟨a,b⟩ := mem_Icc.mp h
    exact ⟨a,by omega⟩
  have wide : K ⊆ Icc 1 (2*Q) := by
    intro k h
    obtain ⟨a,b⟩ := fit k (mem_filter.mp h).1
    exact mem_Icc.mpr ⟨le_trans qp a,b⟩
  have hc : K.card ≤ 2*Q := by
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card wide
  refine ⟨Q,qp,K,?_,?_,?_⟩
  · intro k hk
    obtain ⟨a,b⟩ := mem_Icc.mp (mem_filter.mp hk).1
    refine ⟨a,(Nat.mul_le_mul_left r b).trans ?_⟩
    rw [mul_add,add_mul,one_mul]
  · let E := exceptional P μ (2*Q)
    have sub : I ⊆ K ∪ E := by
      intro k h
      by_cases ok : μ/2 ≤ prCount P k
      · exact mem_union_left _ (mem_filter.mpr ⟨h,ok⟩)
      have j := fit k h
      refine mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨le_trans qp j.1,j.2⟩,?_⟩)
      change μ/8 ≤ |prCount P k - μ|
      exact le_trans (by linarith : μ/8 ≤ -(prCount P k - μ)) (neg_le_abs _)
    have bound : (E.card:ℝ)*μ ≤ 128*(2*Q:ℕ) := few P P (Subset.refl _) hp μ rfl hμ
      (2*Q) (show M ≤ 2*Q by omega)
    have b : (E.card:ℝ)*2 ≤ M := by
      apply le_of_mul_le_mul_right _ hμ
      have v := mul_le_mul_of_nonneg_left hg1.le (Nat.cast_nonneg (α:=ℝ) M)
      dsimp [Q] at bound
      push_cast at bound
      linarith only [bound,v]
    have cc : M ≤ K.card + E.card := by
      have cnt := (card_le_card sub).trans (card_union_le _ _)
      unfold I at cnt
      rw [Nat.card_Icc] at cnt
      omega
    have mc : (M:ℝ) ≤ (K.card:ℝ) + E.card := by exact_mod_cast cc
    change ((r*M:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul]
    have sk : (M:ℝ) ≤ 2*K.card := by linarith
    linarith only [mul_le_mul_of_nonneg_left sk (Nat.cast_nonneg (α:=ℝ) r)]
  · filter_upwards [eventually_ge_atTop M] with T ht
    apply le_of_mul_le_mul_right _ hμ
    apply (productSupport P hp μ rfl hμ K Q T qp
      (fun k hk => ⟨(fit k (mem_filter.mp hk).1).1,(mem_filter.mp hk).2⟩) ht hc).trans
    linarith only [mul_le_mul_of_nonneg_right hg2.le (Nat.cast_nonneg (α:=ℝ) (Q*T))]

end Upper396

/- Uniform control of the total allowance for common divisors. -/
namespace Upper396
open Finset

theorem square_gcd (K : Finset ℕ) (X : ℕ) (bound : ∀ k ∈ K, 0 < k ∧ k ≤ X) :
    (∑ k ∈ K, ∑ l ∈ K, (Nat.gcd k l : ℝ)^2) ≤ (X:ℝ)^3 := by
  let w (d k : ℕ) := if d ∣ k then d else 0
  have each (k : ℕ) (hk : k ∈ K) (l : ℕ) (_ : l ∈ K) :
      (Nat.gcd k l)^2 ≤ ∑ d ∈ Icc 1 X, w d k * w d l := by
    have mem : Nat.gcd k l ∈ Icc 1 X := mem_Icc.mpr
      ⟨Nat.gcd_pos_of_pos_left _ (bound k hk).1,
       (Nat.le_of_dvd (bound k hk).1 (Nat.gcd_dvd_left k l)).trans (bound k hk).2⟩
    have h := single_le_sum (f:=fun d => w d k * w d l) (fun d _ => Nat.zero_le _) mem
    simpa only [w,if_pos (Nat.gcd_dvd_left k l),if_pos (Nat.gcd_dvd_right k l),sq] using h
  have one (d : ℕ) : ∑ k ∈ K, w d k ≤ X := by
    have sub : K.filter (fun k => d ∣ k) ⊆ (range X.succ).filter (fun k => k ≠ 0 ∧ d ∣ k) := by
      intro k hk
      obtain ⟨a,h⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bound k a).2),
        (bound k a).1.ne',h⟩
    have c := card_le_card sub
    rw [Nat.card_multiples'] at c
    unfold w
    rw [←sum_filter,sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul_right d c).trans (Nat.div_mul_le_self _ _)
  have result : (∑ k ∈ K, ∑ l ∈ K, (Nat.gcd k l)^2) ≤ X^3 := by
    calc
      _ ≤ ∑ k ∈ K, ∑ l ∈ K, ∑ d ∈ Icc 1 X, w d k * w d l :=
        sum_le_sum fun k hk => sum_le_sum (each k hk)
      _ = ∑ d ∈ Icc 1 X, (∑ k ∈ K, w d k)^2 := by
        simp_rw [sum_comm (s:=K) (t:=Icc 1 X)]
        simp_rw [sq,sum_mul_sum]
      _ ≤ ∑ _d ∈ Icc 1 X, X^2 := sum_le_sum fun d _ => Nat.pow_le_pow_left (one d) _
      _ = _ := by rw [sum_const,smul_eq_mul,Nat.card_Icc]; simp; ring
  exact_mod_cast result

end Upper396

namespace Upper396
open Finset

theorem energy {Q T r : ℕ} {K : Finset ℕ} {C : ℝ} (F : ℕ → ℕ → ℝ)
    (qp : 0 < Q) (cp : 0 ≤ C) (kbound : ∀ k ∈ K, 0 < k ∧ k ≤ 2*Q)
    (size : (Q:ℝ) ≤ 2*r*K.card)
    (on : ∀ k ∈ K, ∑ n ∈ range (Q*T), F k n * F k n ≤ (T:ℝ))
    (off : ∀ k ∈ K, ∀ l ∈ K, k ≠ l →
      ∑ n ∈ range (Q*T), F k n * F l n ≤ C*T*(Nat.gcd k l:ℝ)^2/(Q:ℝ)^2) :
    (∑ n ∈ range (Q*T), (∑ k ∈ K, F k n)^2) ≤ (1+16*C*r)*K.card*T := by
  let a := C*T/(Q:ℝ)^2
  have ap : 0 ≤ a := by unfold a; positivity
  have pair (k : ℕ) (hk : k ∈ K) (l : ℕ) (hl : l ∈ K) :
      (∑ n ∈ range (Q*T), F k n * F l n) ≤
        (if l=k then (T:ℝ) else 0) + a*(Nat.gcd k l:ℝ)^2 := by
    by_cases e : l=k
    · subst l
      rw [if_pos rfl]
      exact (on k hk).trans (le_add_of_nonneg_right (by positivity))
    · rw [if_neg e,zero_add]
      refine (off k hk l hl (Ne.symm e)).trans_eq ?_
      unfold a
      ring
  have budget : a*(↑(2*Q:ℕ) : ℝ)^3 ≤ 16*C*r*K.card*T := by
    calc
      _ = (8*C*T)*Q := by unfold a; rw [Nat.cast_mul,Nat.cast_ofNat]; field_simp; ring
      _ ≤ (8*C*T)*(2*r*K.card) := mul_le_mul_of_nonneg_left size (by positivity)
      _ = _ := by ring
  calc
    _ = ∑ k ∈ K, ∑ l ∈ K, ∑ n ∈ range (Q*T), F k n * F l n := by
      simp_rw [sq,sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ k ∈ K, ∑ l ∈ K, ((if l=k then (T:ℝ) else 0) + a*(Nat.gcd k l:ℝ)^2) :=
      sum_le_sum fun k hk => sum_le_sum (pair k hk)
    _ = (K.card:ℝ)*T+a*(∑ k ∈ K, ∑ l ∈ K, (Nat.gcd k l:ℝ)^2) := by
      simp_rw [sum_add_distrib,←mul_sum]
      congr 1
      simp
    _ ≤ (K.card:ℝ)*T + 16*C*r*K.card*T :=
      add_le_add (le_refl _) ((mul_le_mul_of_nonneg_left (square_gcd K (2*Q) kbound) ap).trans budget)
    _ = _ := by ring

end Upper396

/- A short multiplicative range preserves a first moment on the same scale. -/
namespace Upper396
open Finset

noncomputable def lifted (f : ℕ → ℝ) (k n : ℕ) : ℝ :=
  if k ∣ n+1 then f ((n+1)/k-1) else 0

theorem lift_sum (f : ℕ → ℝ) (k X : ℕ) (kp : 0 < k) :
    (∑ n ∈ range X, lifted f k n) = ∑ t ∈ range (X/k), f t := by
  unfold lifted
  rw [←sum_filter]
  refine sum_bij' (fun n _ => (n+1)/k-1) (fun t _ => k*(t+1)-1)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    obtain ⟨nt,dv⟩ := mem_filter.mp hn
    have le : (n+1)/k ≤ X/k := Nat.div_le_div_right (show n+1 ≤ X from mem_range.mp nt)
    have gt : 0 < (n+1)/k := Nat.div_pos (Nat.le_of_dvd (by omega) dv) kp
    exact mem_range.mpr (by omega)
  · intro t ht
    have le := (Nat.le_div_iff_mul_le kp).mp (show t+1 ≤ X/k from mem_range.mp ht)
    rw [Nat.mul_comm] at le
    have h : 0 < k*(t+1) := by positivity
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [Nat.sub_add_cancel h]; exact dvd_mul_right _ _⟩
  · intro n hn
    have dv := (mem_filter.mp hn).2
    have gt : 0 < (n+1)/k := Nat.div_pos (Nat.le_of_dvd (by omega) dv) kp
    rw [Nat.sub_add_cancel gt,Nat.mul_div_cancel' dv,Nat.add_sub_cancel]
  · intro t _
    rw [Nat.sub_add_cancel (by positivity : 0 < k*(t+1)),Nat.mul_div_cancel_left _ kp,
        Nat.add_sub_cancel]

theorem diag (Q T k : ℕ) (f : ℕ → ℝ) (qp : 0 < Q) (qk : Q ≤ k)
    (fb : ∀ t, |f t| ≤ 1) :
    (∑ n ∈ range (Q*T), lifted f k n * lifted f k n) ≤ (T:ℝ) := by
  have kp := qp.trans_le qk
  have e : Q*T/k ≤ T := by
    have h : Q*T/k ≤ Q*T/Q := Nat.div_le_div_left qk qp
    rwa [Nat.mul_div_cancel_left _ qp] at h
  calc
    _ = ∑ n ∈ range (Q*T), lifted (fun t => f t * f t) k n := by
      apply sum_congr rfl
      intro n _
      unfold lifted
      split <;> simp
    _ = ∑ t ∈ range (Q*T/k), f t * f t := lift_sum _ k _ kp
    _ ≤ ∑ _t ∈ range (Q*T/k), (1:ℝ) := by
      refine sum_le_sum fun t _ => ?_
      nlinarith only [abs_le.mp (fb t)]
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul,card_range,mul_one]; exact_mod_cast e

theorem nearby (r Q T k : ℕ) (f : ℕ → ℝ) (qp : 0 < Q) (rt : r ≤ T)
    (qk : Q ≤ k) (up : r*k ≤ (r+1)*Q) (fb : ∀ t, |f t| ≤ 1) :
    (r:ℝ)*|(∑ n ∈ range (Q*T), lifted f k n) - ∑ t ∈ range T, f t| ≤ 2*T := by
  have kp := qp.trans_le qk
  let D := Q*T/k
  have low : D ≤ T := by
    have h : Q*T/k ≤ Q*T/Q := Nat.div_le_div_left qk qp
    rwa [Nat.mul_div_cancel_left _ qp] at h
  have up1 : r*T < (r+1)*(D+1) := by
    have a := Nat.mul_le_mul_right T up
    have b : Q*T < (D+1)*k := (Nat.div_lt_iff_lt_mul kp).mp (Nat.lt_succ_self D)
    suffices r*T*k < (r+1)*(D+1)*k from Nat.lt_of_mul_lt_mul_right this
    nlinarith only [a,Nat.mul_lt_mul_of_pos_left b (Nat.succ_pos r)]
  have cnt : r*(T-D) ≤ 2*T := by
    rw [Nat.mul_sub]
    rw [Nat.mul_add,Nat.succ_mul] at up1
    omega
  rw [lift_sum f k _ kp]
  change (r:ℝ)*|(∑ t ∈ range D, f t) - ∑ t ∈ range T, f t| ≤ _
  have shift : (∑ t ∈ range T, f t) = (∑ t ∈ range D, f t) +
      ∑ j ∈ range (T-D), f (D+j) := by
    simpa only [Nat.add_sub_of_le low] using sum_range_add f D (T-D)
  rw [shift,sub_add_cancel_left,abs_neg]
  refine le_trans (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum (fun j _ => fb (D+j)))) (by positivity)) ?_
  rw [sum_const,nsmul_eq_mul,card_range,mul_one]
  exact_mod_cast cnt

end Upper396

/- Cauchy on the union of the divisor rows. -/
namespace Upper396
open Finset
open scoped Classical

theorem small {Q T r : ℕ} {K : Finset ℕ} {A : ℝ} (F : ℕ → ℕ → ℝ)
    (qp : 0 < Q) (_ap : 0 ≤ A) (size : (Q:ℝ) ≤ 2*r*K.card)
    (supp : 2*(r:ℝ)^3*A*(((range (Q*T)).filter fun n => ∃ k ∈ K, k ∣ n+1).card:ℝ)
      ≤ ((Q*T:ℕ):ℝ))
    (zero : ∀ k n, ¬k ∣ n+1 → F k n=0)
    (energy : (∑ n ∈ range (Q*T), (∑ k ∈ K, F k n)^2) ≤ A*K.card*T) :
    (r:ℝ)*|∑ k ∈ K, ∑ n ∈ range (Q*T), F k n| ≤ (K.card:ℝ)*T := by
  let U := (range (Q*T)).filter fun n => ∃ k ∈ K, k ∣ n+1
  let Z := fun n => ∑ k ∈ K, F k n
  have edge : (r:ℝ)^2*A*U.card ≤ (K.card:ℝ)*T := by
    have rp : (0:ℝ) < r := by
      have pos : 0 < (Q:ℝ) := by positivity
      by_contra! h
      exact pos.not_ge (size.trans
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h)
        (by positivity)))
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(r:ℝ))
    change 2*(r:ℝ)^3*A*U.card ≤ ((Q*T:ℕ):ℝ) at supp
    rw [Nat.cast_mul] at supp
    linarith only [supp,mul_le_mul_of_nonneg_right size (by positivity : (0:ℝ) ≤ T)]
  have restrict : (∑ n ∈ U, Z n) = ∑ k ∈ K, ∑ n ∈ range (Q*T), F k n := by
    rw [sum_comm (s:=K) (t:=range (Q*T))]
    refine sum_subset (filter_subset _ _) ?_
    intro n nh ne
    refine sum_eq_zero fun k hk => zero k n ?_
    exact fun dv => ne (mem_filter.mpr ⟨nh,k,hk,dv⟩)
  rw [←restrict]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs]
  have sc : (∑ n ∈ U, Z n)^2 ≤ (U.card:ℝ)*∑ n ∈ U, Z n^2 :=
    sq_sum_le_card_mul_sum_sq
  have sub : (∑ n ∈ U, Z n^2) ≤ A*K.card*T :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans energy
  calc
    _ ≤ (r:ℝ)^2*((U.card:ℝ)*(A*K.card*T)) :=
      mul_le_mul_of_nonneg_left (sc.trans (mul_le_mul_of_nonneg_left sub (by positivity)))
        (by positivity)
    _ = ((r:ℝ)^2*A*U.card)*((K.card:ℝ)*T) := by ring
    _ ≤ _ := by rw [sq ((K.card:ℝ)*T)]; exact mul_le_mul_of_nonneg_right edge (by positivity)

end Upper396

/- Weighted projection of the off-diagonal test. The weight may depend
on the cutoff but must be unchanged under the selected integer scalings. -/
namespace Grid396
open Upper396 Finset
open scoped Classical

theorem weighted (r Q T : ℕ) (rp : 0 < r) (qp : 0 < Q) (rt : r ≤ T)
    (K : Finset ℕ) (band : ∀ k ∈ K, Q ≤ k ∧ r*k ≤ (r+1)*Q)
    (size : (Q:ℝ) ≤ 2*r*K.card) (C : ℝ) (cp : 0 ≤ C)
    (supp : 2*(r:ℝ)^3*(1+16*C*r)*(((range (Q*T)).filter fun n => ∃ k ∈ K, k ∣ n+1).card:ℝ)
        ≤ ((Q*T:ℕ):ℝ))
    (f w : ℕ → ℝ) (fb : ∀ t, |f t| ≤ 1) (wb : ∀ t, |w t| ≤ 1)
    (stable : ∀ k ∈ K, ∀ n, k ∣ n+1 → w ((n+1)/k-1) = w n)
    (off : ∀ k ∈ K, ∀ l ∈ K, k ≠ l →
      ∑ n ∈ range (Q*T), lifted f k n * lifted f l n ≤ C*T*(Nat.gcd k l:ℝ)^2/(Q:ℝ)^2) :
    (r:ℝ)*|∑ t ∈ range T, w t*f t| ≤ 3*T := by
  let F := lifted f
  have qr : (0:ℝ) < Q := by positivity
  have kp : (0:ℝ) < K.card := by
    have h := qr.trans_le size
    by_contra! ne
    exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) ne)
  have interval (k : ℕ) (hk : k ∈ K) : 0 < k ∧ k ≤ 2*Q := by
    obtain ⟨l,u⟩ := band k hk
    exact ⟨qp.trans_le l,by nlinarith⟩
  have on (k : ℕ) (hk : k ∈ K) : ∑ n ∈ range (Q*T), F k n * F k n ≤ (T:ℝ) :=
    diag Q T k f qp (band k hk).1 fb

  let u := fun t => w t*f t
  have ub (t : ℕ) : |u t| ≤ 1 := by
    rw [show u t = w t*f t from rfl,abs_mul]
    exact (mul_le_mul (wb t) (fb t) (abs_nonneg _) zero_le_one).trans (by simp)
  let G := lifted u
  have e (k : ℕ) (hk : k ∈ K) (n : ℕ) : G k n = w n * F k n := by
    unfold G F lifted u
    by_cases v : k ∣ n+1
    · rw [if_pos v,if_pos v,stable k hk n v]
    · rw [if_neg v,if_neg v,mul_zero]
  have factor (n : ℕ) : (∑ k ∈ K, G k n) = w n * ∑ k ∈ K, F k n := by
    rw [mul_sum]
    exact sum_congr rfl fun k hk => e k hk n
  have comparison : ∑ n ∈ range (Q*T), (∑ k ∈ K, G k n)^2 ≤
      ∑ n ∈ range (Q*T), (∑ k ∈ K, F k n)^2 := by
    refine sum_le_sum fun n _ => ?_
    rw [factor,mul_pow]
    have z : w n ^ 2 ≤ 1 := by nlinarith only [abs_le.mp (wb n)]
    exact mul_le_of_le_one_left (sq_nonneg _) z
  have sub := small G qp (by positivity : 0 ≤ 1+16*C*r) size supp
    (fun k n h => if_neg h) (comparison.trans (energy F qp cp interval size on off))
  let D := ∑ t ∈ range T, u t
  have err : (r:ℝ)*|(∑ k ∈ K, ∑ n ∈ range (Q*T), G k n)-(K.card:ℝ)*D| ≤
      (K.card:ℝ)*(2*T) := by
    rw [show (K.card:ℝ)*D = ∑ _k ∈ K, D by rw [sum_const,nsmul_eq_mul],←sum_sub_distrib]
    apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity : (0:ℝ) ≤ r)).trans
    rw [mul_sum]
    simpa only [sum_const,nsmul_eq_mul,lifted,G,D] using sum_le_sum (s:=K)
      (fun k hk => nearby r Q T k u qp rt (band k hk).1 (band k hk).2 ub)
  have split : |(K.card:ℝ)*D| ≤ |∑ k ∈ K, ∑ n ∈ range (Q*T), G k n| +
      |(∑ k ∈ K, ∑ n ∈ range (Q*T), G k n)-(K.card:ℝ)*D| := by
    simpa only [sub_sub_cancel] using abs_sub (∑ k ∈ K, ∑ n ∈ range (Q*T), G k n)
      ((∑ k ∈ K, ∑ n ∈ range (Q*T), G k n)-(K.card:ℝ)*D)
  rw [abs_mul,abs_of_pos kp] at split
  change (r:ℝ)*|D| ≤ 3*T
  apply le_of_mul_le_mul_left _ kp
  linarith only [sub,err,mul_le_mul_of_nonneg_left split (by positivity : (0:ℝ) ≤ r)]


end Grid396

namespace Law396
open Finset Filter Upper396 Grid396
open scoped Classical Topology

def Fits (u : ℕ) (d : ℝ) (A : Finset ℕ) : Prop :=
  ∀ q : ℕ, 0 < q → ∀ (G : ℕ → Prop) (P : ℕ), 0 < P →
    (∀ n, G (n+P) ↔ G n) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℕ in atTop, |err u q T d A G| ≤ ε*T

noncomputable def weight (u T n : ℕ) : ℝ := if Smooth u T (n+1) then 1 else 0

noncomputable def mark (u T : ℕ) (B : Finset ℕ) (d : ℝ) (G : ℕ → Prop) (n : ℕ) : ℝ :=
  if G (n+1) then hit u T B n - d^B.card else 0

theorem bounded (u T : ℕ) (B : Finset ℕ) (d : ℝ) (G : ℕ → Prop)
    (dp : 0 < d) (du : d ≤ 1) (n : ℕ) : |mark u T B d G n| ≤ 1 := by
  have p := pow_nonneg dp.le B.card
  have a : d^B.card ≤ 1 := pow_le_one₀ dp.le du
  unfold mark hit
  split
  · split <;> rw [abs_le] <;> constructor <;> linarith
  · simp

theorem scale {k u T : ℕ} (kp : 0 < k) (sz : k^u ≤ T) (m : ℕ) :
    Smooth u T (k*m) ↔ Smooth u T m := by
  constructor
  · exact fun h p hp dv => h p hp (dvd_mul_of_dvd_right dv k)
  · intro h p hp dv
    rcases hp.dvd_mul.mp dv with hq|hn
    · exact (Nat.pow_le_pow_left (Nat.le_of_dvd kp hq) u).trans sz
    · exact h p hp hn

theorem stable {k u T : ℕ} (kp : 0 < k) (sz : k^u ≤ T) (n : ℕ) (dv : k ∣ n+1) :
    weight u T ((n+1)/k-1) = weight u T n := by
  have pos : 0 < (n+1)/k := Nat.div_pos (Nat.le_of_dvd (by omega) dv) kp
  have e : Smooth u T (n+1) ↔ Smooth u T ((n+1)/k) := by
    simpa only [Nat.mul_div_cancel' dv] using scale kp sz ((n+1)/k)
  unfold weight
  rw [Nat.sub_add_cancel pos,e]


set_option maxHeartbeats 1200000 in
theorem project (u q : ℕ) (qp : 0 < q) (G : ℕ → Prop)
    (B : Finset ℕ) (d : ℝ) (dp : 0 < d) (du : d ≤ 1)
    (h : ℕ) (hp : 0 < h)
    (pairs : ∀ Q : ℕ, 0 < Q → ∀ k l : ℕ, k ≠ l →
      Q ≤ k → Q ≤ l → h*k ≤ (h+1)*Q → h*l ≤ (h+1)*Q →
      ∀ᶠ T : ℕ in atTop,
        ∑ n ∈ range (Q*(q*T)), lifted (mark u T B d G) k n * lifted (mark u T B d G) l n ≤
          ((q*T:ℕ):ℝ)*(Nat.gcd k l:ℝ)^2/(Q:ℝ)^2)
    (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, |∑ n ∈ range (q*T), weight u T n * mark u T B d G n| ≤ ε*T := by
  have growth : Tendsto (fun T => q*T) atTop atTop :=
    tendsto_atTop_mono (fun T => Nat.le_mul_of_pos_left T qp) tendsto_id
  obtain ⟨s,es⟩ := exists_nat_gt (3*q/ε)
  let r := max h s
  have rh : h ≤ r := le_max_left _ _
  have rp := hp.trans_le rh
  have rb : 3*q/ε < (r:ℝ) := es.trans_le (by exact_mod_cast (le_max_right h s))
  let J := 2*(r:ℝ)^3*(1+16*(1:ℝ)*r)
  have jp : 0 < J := by unfold J; positivity
  obtain ⟨Q,qp,K,kb,ks,small⟩ := table r rp (1/J) (by positivity)
  have narrow (k : ℕ) (hk : k ∈ K) : h*k ≤ (h+1)*Q := by
    obtain ⟨lk,uk⟩ := kb k hk
    nlinarith
  have allpairs : ∀ᶠ T : ℕ in atTop, ∀ k ∈ K, ∀ l ∈ K, k ≠ l →
      ∑ n ∈ range (Q*(q*T)), lifted (mark u T B d G) k n * lifted (mark u T B d G) l n ≤
        ((q*T:ℕ):ℝ)*(Nat.gcd k l:ℝ)^2/(Q:ℝ)^2 := by
    refine (eventually_all_finset K).mpr fun k hk => (eventually_all_finset K).mpr fun l hl => ?_
    by_cases eq : k=l
    · exact Eventually.of_forall fun _ ne => (ne eq).elim
    · exact (pairs Q qp k l eq (kb k hk).1 (kb l hl).1 (narrow k hk) (narrow l hl)).mono
        (fun _ bound _ => bound)
  filter_upwards [growth.eventually small,allpairs,growth.eventually (eventually_ge_atTop r),
    eventually_ge_atTop ((K.sup id)^u)] with T tiny off big large
  have tp := rp.trans_le big

  have fb := bounded u T B d G dp du
  have wb (t : ℕ) : |weight u T t| ≤ 1 := by unfold weight; split <;> simp
  have support : J*(((range (Q*(q*T))).filter fun n => ∃ k ∈ K, k ∣ n+1).card:ℝ)
        ≤ ((Q*(q*T):ℕ):ℝ) := by
    apply (mul_le_mul_of_nonneg_left tiny jp.le).trans_eq
    field_simp
  have sz (k : ℕ) (hk : k ∈ K) : k^u ≤ T :=
    (Nat.pow_le_pow_left (le_sup (f:=id) hk) u).trans large
  have kp (k : ℕ) (hk : k ∈ K) : 0 < k := qp.trans_le (kb k hk).1
  have out := weighted r Q ((q*T)) rp qp big K kb ks 1 zero_le_one support
    _ _ fb wb (fun k hk => stable (kp k hk) (sz k hk))
    (fun k hk l hl ne => by
      rw [one_mul]
      exact off k hk l hl ne)

  apply le_of_mul_le_mul_left _ (show (0:ℝ) < r by positivity)
  rw [Nat.cast_mul] at out
  exact out.trans (by
    linarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ ep).mp rb).le (by positivity : (0:ℝ)≤T)])

end Law396

namespace Law396
open Finset
open scoped Classical

def gate (G : ℕ → Prop) (k n : ℕ) : Prop := k ∣ n ∧ G (n/k)
def scaled (B : Finset ℕ) (k : ℕ) : Finset ℕ := B.image (fun a => k*a)

theorem repeats {G : ℕ → Prop} {P : ℕ} (hg : ∀ n, G (n+P) ↔ G n) (n m : ℕ) :
    G (n+m*P) ↔ G n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,hg,ih]

theorem gate_period {G : ℕ → Prop} {k P : ℕ} (kp : 0 < k) (hg : ∀ n, G (n+P) ↔ G n)
    (n : ℕ) : gate G k (n+k*P) ↔ gate G k n := by
  unfold gate
  rw [Nat.dvd_add_left (dvd_mul_right k P),Nat.add_mul_div_left _ _ kp,hg]

theorem combined_period {G : ℕ → Prop} {k l P : ℕ} (kp : 0 < k) (lp : 0 < l)
    (hg : ∀ n, G (n+P) ↔ G n) (n : ℕ) :
    (gate G k (n+(k*P)*(l*P)) ∧ gate G l (n+(k*P)*(l*P))) ↔
    (gate G k n ∧ gate G l n) := by
  refine and_congr ?_ (repeats (gate_period lp hg) n _)
  rw [Nat.mul_comm (k*P)]
  exact repeats (gate_period kp hg) n _

theorem scaled_card (B : Finset ℕ) {k : ℕ} (kp : 0 < k) :
    (scaled B k).card = B.card :=
  card_image_of_injective B (fun _ _ e => Nat.eq_of_mul_eq_mul_left kp e)

theorem apart (B : Finset ℕ) (zero : 0 ∉ B) {h Q k l : ℕ} (big : B.sup id < h)
    (qp : 0 < Q) (ne : k ≠ l) (qk : Q ≤ k) (ql : Q ≤ l)
    (ku : h*k ≤ (h+1)*Q) (lu : h*l ≤ (h+1)*Q) :
    Disjoint (scaled B k) (scaled B l) := by
  have comp (a b i j : ℕ) (ha : a ∈ B) (ab : a < b)
      (hi : h*i ≤ (h+1)*Q) (hj : Q ≤ j) : i*a < j*b := by
    have ah : a < h := lt_of_le_of_lt (show a ≤ B.sup id from le_sup (f:=id) ha) big
    have one : h*(i*a) < h*(Q*(a+1)) := by
      nlinarith only [Nat.mul_le_mul_right a hi,Nat.mul_lt_mul_of_pos_left ah qp]
    exact (Nat.lt_of_mul_lt_mul_left one).trans_le (Nat.mul_le_mul hj ab)
  refine disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,eq⟩ := mem_image.mp hy
  rcases lt_trichotomy a b with h' | h' | h'
  · exact (comp a b k l ha h' ku ql).ne eq.symm
  · subst b
    have pos : 0 < a := Nat.pos_of_ne_zero (fun hz => zero (hz ▸ ha))
    exact ne (Nat.eq_of_mul_eq_mul_right pos eq.symm)
  · exact (comp b a l k hb h' lu qk).ne eq

end Law396

namespace Law396
open Finset Filter
open scoped Classical Topology

set_option maxHeartbeats 650000 in
theorem pair (q T u : ℕ) (d ε : ℝ) (A B : Finset ℕ) (G : ℕ → Prop)
    (dp : 0 < d) (du : d ≤ 1) (ep : 0 < ε) (dis : Disjoint A B)
    (uni : err u q T d (A ∪ B) G ≤ ε/3*T)
    (one : |err u q T d A G| ≤ ε/3*T)
    (two : |err u q T d B G| ≤ ε/3*T) :
    (∑ n ∈ range (q*T), if G (n+1) then
      (hit u T A n - d^A.card)*(hit u T B n - d^B.card) else 0) ≤ ε*T := by
  have combine (n : ℕ) : hit u T (A ∪ B) n = hit u T A n * hit u T B n := by
    simp only [hit, Finset.forall_mem_union]
    split_ifs <;> first | norm_num <;> tauto | tauto
  have lower (V : Finset ℕ) (hV : |err u q T d V G| ≤ ε/3*T) (m : ℕ) :
      -(ε/3*T) ≤ d^m * err u q T d V G := by
    have h : |d^m * err u q T d V G| ≤ ε/3*T := by
      rw [abs_mul,abs_of_nonneg (pow_nonneg dp.le m)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ dp.le du)).trans hV
    exact (abs_le.mp h).1
  have hm : err u q T d (A ∪ B) G - d^B.card * err u q T d A G
      - d^A.card * err u q T d B G ≤ ε*T := by
    linarith only [uni,lower A one B.card,lower B two A.card]
  refine le_trans (le_of_eq ?_) hm
  unfold err
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [combine, card_union_of_disjoint dis, pow_add]
  by_cases g : G (n+1) <;> simp only [g,if_true,if_false] <;> ring

end Law396

namespace Law396
open Finset Filter Upper396
open scoped Classical Topology

theorem move_mask (u T k : ℕ) (G : ℕ → Prop) (B : Finset ℕ) (d : ℝ)
    (kp : 0 < k) (sz : k^u ≤ T) (n : ℕ) :
    lifted (mark u T B d G) k n = mark u T (scaled B k) d (gate G k) n := by
  unfold lifted mark gate
  rw [scaled_card B kp]
  by_cases dv : k ∣ n+1
  · let t := (n+1)/k
    have pos : 0 < t := Nat.div_pos (Nat.le_of_dvd (by omega) dv) kp
    have eq : n+1 = k*t := (Nat.mul_div_cancel' dv).symm
    have m (i : ℕ) : Smooth u T (n+1+k*i) ↔ Smooth u T (t+i) := by
      rw [eq,←Nat.mul_add,scale kp sz]
    rw [if_pos dv,Nat.sub_add_cancel pos]
    simp only [dv,true_and,hit,scaled,forall_mem_image,
      show ((n+1)/k-1)+1 = t from Nat.sub_add_cancel pos,m]
    rfl
  · simp [dv]

set_option maxHeartbeats 1000000 in
theorem cross (u q : ℕ) (qp : 0 < q) (G : ℕ → Prop) (P : ℕ)
    (pp : 0 < P) (hg : ∀ n, G (n+P) ↔ G n) (B : Finset ℕ)
    (zero : 0 ∉ B) (d : ℝ) (dp : 0 < d) (du : d ≤ 1)
    (up : Upper u d) (prior : ∀ A : Finset ℕ, A.card = B.card → Fits u d A)
    (Q : ℕ) (qp' : 0 < Q) (k l : ℕ) (ne : k ≠ l)
    (qk : Q ≤ k) (ql : Q ≤ l)
    (ku : (B.sup id+1)*k ≤ (B.sup id+1+1)*Q)
    (lu : (B.sup id+1)*l ≤ (B.sup id+1+1)*Q) :
    ∀ᶠ T : ℕ in atTop,
      (∑ n ∈ range (Q*(q*T)), lifted (mark u T B d G) k n * lifted (mark u T B d G) l n) ≤
      ((q*T:ℕ):ℝ)*(Nat.gcd k l:ℝ)^2/(Q:ℝ)^2 := by
  have kp := qp'.trans_le qk
  have lp := qp'.trans_le ql
  have dis := apart B zero (Nat.lt_succ_self _) qp' ne qk ql ku lu
  let H (m : ℕ) := gate G k m ∧ gate G l m
  let R := (k*P)*(l*P)
  have rp : 0 < R := by unfold R; positivity
  have hh (n : ℕ) : H (n+R) ↔ H n := combined_period kp lp hg n
  let ε := (q:ℝ)/(Q:ℝ)^2
  have ep : 0 < ε := by unfold ε; positivity
  have ep3 : 0 < ε/3 := by positivity
  have pos : 0 < Q*q := by positivity
  filter_upwards [up (scaled B k ∪ scaled B l) (Q*q) pos H R rp hh (ε/3) ep3,
    prior (scaled B k) (scaled_card B kp) (Q*q) pos H R rp hh (ε/3) ep3,
    prior (scaled B l) (scaled_card B lp) (Q*q) pos H R rp hh (ε/3) ep3,
    eventually_ge_atTop (k^u),eventually_ge_atTop (l^u)] with T un one two sk sl
  have b := pair (Q*q) T u d ε _ _ H dp du ep dis un one two
  have b1 : ε*T ≤ ((q*T:ℕ):ℝ)*(Nat.gcd k l:ℝ)^2/(Q:ℝ)^2 := by
    have g : (1:ℝ) ≤ Nat.gcd k l := by exact_mod_cast (Nat.gcd_pos_of_pos_left l kp)
    have gg : (1:ℝ) ≤ (Nat.gcd k l:ℝ)^2 := one_le_pow₀ g
    unfold ε
    rw [Nat.cast_mul,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) gg) (by positivity)
  rw [←Nat.mul_assoc]
  refine le_trans (le_of_eq ?_) (b.trans b1)
  refine sum_congr rfl fun n _ => ?_
  rw [move_mask _ _ _ _ _ _ kp sk,move_mask _ _ _ _ _ _ lp sl]
  unfold H mark
  by_cases a : gate G k (n+1) <;> by_cases c : gate G l (n+1) <;> simp [a,c]

end Law396

namespace Law396
open Finset Filter
open scoped Classical Topology

-- The translated interval bound follows the endpoint argument of our #277906.
private lemma interval_shift (f : ℕ → ℝ) (bound : ∀ n, |f n| ≤ 1) (T s : ℕ) :
    |(∑ n ∈ range T, f (n+s)) - ∑ n ∈ range T, f n| ≤ 2 * (s:ℝ) := by
  have ends (m : ℕ) : |∑ n ∈ range s, f (m+n)| ≤ (s:ℝ) := by
    apply (abs_sum_le_sum_abs ..).trans
    simpa using sum_le_sum (s := range s) (fun n _ => bound (m+n))
  have e := sum_range_add f T s
  rw [add_comm T s, sum_range_add] at e
  have he : (∑ n ∈ range T, f (n+s)) - ∑ n ∈ range T, f n =
      (∑ n ∈ range s, f (T+n)) - ∑ n ∈ range s, f n := by
    simp_rw [add_comm _ s]
    linarith
  rw [he]
  apply (abs_sub ..).trans
  have h := ends 0
  simp only [zero_add] at h
  linarith [ends T]


def Lower (u : ℕ) (d : ℝ) : Prop :=
  ∀ q : ℕ, 0 < q → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T : ℕ in atTop, -(ε*T) ≤ err u q T d {0} (fun _ => True)

theorem calibrate (u : ℕ) (d : ℝ) (up : Upper u d) (lo : Lower u d) : Single u d := by
  intro q qp G P pp hg ε ep
  let H := fun n => ¬ G n
  have hh (n : ℕ) : H (n+P) ↔ H n := not_congr (hg n)
  filter_upwards [up {0} q qp G P pp hg ε ep,up {0} q qp H P pp hh (ε/2) (by positivity),
    lo q qp (ε/2) (by positivity)] with T gu hu low
  have whole : err u q T d {0} (fun _ => True) =
      err u q T d {0} G + err u q T d {0} H := by
    unfold err
    rw [←sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : G (n+1) <;> simp [H,h]
  exact abs_le.mpr ⟨by linarith only [whole,hu,low],gu⟩

theorem moved (u : ℕ) (d : ℝ) (dp : 0 < d) (du : d ≤ 1) (A : Finset ℕ)
    (z : ℕ) (small : ∀ a ∈ A, z ≤ a)
    (good : Fits u d (A.image fun a => a-z)) :
    Fits u d A := by
  intro q qp G P pp hg ε ep
  let B := A.image fun a => a-z
  have card : B.card = A.card := by
    refine card_image_of_injOn ?_
    intro a ha b hb eq
    have x := small a ha
    have y := small b hb
    change a-z = b-z at eq
    omega
  let H := fun n => G (n+(z*P-z))
  have hh (n : ℕ) : H (n+P) ↔ H n := by
    unfold H
    rw [show n+P+(z*P-z)=n+(z*P-z)+P by omega,hg]
  have hp (n : ℕ) : H (n+z+1) ↔ G (n+1) := by
    have zle := Nat.le_mul_of_pos_right z pp
    unfold H
    rw [show n+z+1+(z*P-z)=n+1+z*P by omega]
    exact repeats hg (n+1) z
  obtain ⟨J,hJ⟩ := exists_nat_gt (4*z/ε)
  filter_upwards [good q qp H P pp hh (ε/2) (by positivity),eventually_ge_atTop J] with T lim big
  have pe (n : ℕ) : hit u T B (n+z) = hit u T A n := by
    have e : (∀ b ∈ B, Smooth u T (n+z+1+b)) ↔
        (∀ a ∈ A, Smooth u T (n+1+a)) := by
      unfold B
      rw [forall_mem_image]
      exact forall_congr' fun a => forall_congr' fun ha =>
        by rw [show n+z+1+(a-z)=n+1+a by have := small a ha; omega]
    unfold hit
    simp only [e]
  have me (n : ℕ) : mark u T B d H (n+z) = mark u T A d G n := by
    unfold mark
    simp only [hp,pe,card]
  have bd := interval_shift (mark u T B d H) (bounded u T B d H dp du) (q*T) z
  simp_rw [me] at bd
  change |err u q T d A G - err u q T d B H| ≤ _ at bd
  have budget : 4*z < (T:ℝ)*ε := (div_lt_iff₀ ep).mp (hJ.trans_le (by exact_mod_cast big))
  change |err u q T d B H| ≤ _ at lim
  rw [abs_le] at bd lim ⊢
  constructor <;> linarith

end Law396

namespace Law396
open Finset Filter
open scoped Classical Topology

theorem split_zero (u T q : ℕ) (d : ℝ) (B : Finset ℕ) (zero : 0 ∉ B) (G : ℕ → Prop) :
    err u q T d (insert 0 B) G =
      (∑ n ∈ range (q*T), weight u T n * mark u T B d G n) +
      d^B.card * err u q T d {0} G := by
  unfold err
  rw [mul_sum,←sum_add_distrib,card_insert_of_notMem zero,pow_succ,card_singleton,pow_one]
  refine sum_congr rfl fun n _ => ?_
  unfold mark hit weight
  simp only [forall_mem_insert,Finset.mem_singleton,forall_eq,Nat.add_zero]
  by_cases g : G (n+1) <;> by_cases w : Smooth u T (n+1) <;> simp [g,w] <;> ring

theorem anchored (u : ℕ) (d : ℝ) (dp : 0 < d) (du : d ≤ 1) (up : Upper u d)
    (cal : Single u d) (A : Finset ℕ) (az : 0 ∈ A)
    (prior : ∀ C : Finset ℕ, C.card < A.card → Fits u d C) :
    Fits u d A := by
  let B := A.erase 0
  have z : 0 ∉ B := notMem_erase _ _
  have prev (C : Finset ℕ) (eq : C.card = B.card) : Fits u d C :=
    prior C (eq.trans_lt (card_erase_lt_of_mem az))
  intro q qp G P pp hg ε ep
  have half : 0 < ε/2 := by positivity
  have mix := project u q qp G B d dp du (B.sup id+1) (by omega)
    (cross u q qp G P pp hg B z d dp du up prev) (ε/2) half
  filter_upwards [mix,cal q qp G P pp hg (ε/2) half] with T weighted single
  have eq : insert 0 B = A := insert_erase az
  rw [←eq,split_zero u T q d B z G]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonneg (pow_nonneg dp.le _)]
  have ub : d^B.card ≤ 1 := pow_le_one₀ dp.le du
  have b := (mul_le_of_le_one_left (abs_nonneg _) ub).trans single
  linarith only [b,weighted]

theorem recover (u : ℕ) (d : ℝ) (dp : 0 < d) (du : d ≤ 1)
    (up : Upper u d) (lo : Lower u d) : Full u d := by
  have cal := calibrate u d up lo
  intro A
  change Fits u d A
  induction A using (measure (fun F : Finset ℕ => F.card)).wf.induction with
  | h A ih =>
    rcases eq_empty_or_nonempty A with eq|ne
    · subst A
      intro q qp G P pp hg ε ep
      exact Eventually.of_forall fun T => by simp [err,hit]; positivity
    let z := A.min' ne
    let B := A.image fun a => a-z
    have small (a : ℕ) (ha : a ∈ A) : z ≤ a := min'_le A a ha
    have bz : 0 ∈ B := mem_image.mpr ⟨z,min'_mem A ne,Nat.sub_self z⟩
    apply moved u d dp du A z small
    refine anchored u d dp du up cal B bz ?_
    intro C cc
    exact ih C (show C.card < A.card from cc.trans_le card_image_le)

end Law396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1.H2 := Law396.recover
