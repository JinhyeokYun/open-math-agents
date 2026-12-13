import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2
import Mathlib

-- Credit: @JinhyeokYun
/-! Sparse unions of multiples in a short divisor interval. -/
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

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2.H1 := Upper396.table
