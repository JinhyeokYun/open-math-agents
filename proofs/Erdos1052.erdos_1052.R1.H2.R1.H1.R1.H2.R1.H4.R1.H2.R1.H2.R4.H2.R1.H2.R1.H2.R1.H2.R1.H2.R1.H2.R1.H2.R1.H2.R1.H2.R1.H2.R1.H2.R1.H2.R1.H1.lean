import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
For every repeated prime p, the divisors h with v_p(h) = 1 inject
into the second layer by h ↦ h p. Summing this together with the
involution h ↦ m/h forces the positive parts of v_p(h)-1 to contribute
at least one sixth of tau(m) v_p(m). An allowed price pays for
each such term. This argument uses one price function per repeated
prime, without adding their costs against a single shared budget.
-/

namespace PowerPrice
open Finset

theorem spare {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (sq : p^2 ∣ m) :
    m.factorization p * m.divisors.card ≤ 6 * ∑ h ∈ m.divisors,(h.factorization p - 1) := by
  let j (h : ℕ) := h.factorization p
  have high : 2 ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization hm.ne').mp sq
  have counts : (m.divisors.filter fun h => j h = 1).card ≤
      (m.divisors.filter fun h => j h = 2).card := by
    apply card_le_card_of_injOn (fun h => h*p)
    · intro h hh
      obtain ⟨mem,one⟩ := mem_filter.mp hh
      have hd := Nat.dvd_of_mem_divisors mem
      have hy := Nat.pos_of_mem_divisors mem
      have hdiv := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd) hm
      have pos : 1 ≤ (m/h).factorization p := by
        rw [Nat.factorization_div hd,Finsupp.tsub_apply]
        unfold j at one
        omega
      have div : p ∣ m/h := by
        simpa using (hp.pow_dvd_iff_le_factorization hdiv.ne').mpr pos
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hd).mp div,hm.ne'⟩,?_⟩
      have pp : p.factorization p = 1 := by
        simpa using (Nat.factorization_pow_self (n := 1) hp)
      unfold j at *
      rw [Nat.factorization_mul hy.ne' hp.ne_zero,Finsupp.add_apply,pp,one]
    · intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_right hp.pos h
  have rhs : (∑ h ∈ m.divisors, j h) ≤ 3 * ∑ h ∈ m.divisors, (j h - 1) := by
    have each (h : ℕ) (_ : h∈m.divisors) :
        j h + (if j h = 2 then 1 else 0) ≤ 3*(j h-1)+(if j h = 1 then 1 else 0) := by
      split_ifs <;> omega
    have total := sum_le_sum each
    simp only [sum_add_distrib, sum_boole, Nat.cast_id, ← mul_sum] at total
    omega
  have identity : (∑ h ∈ m.divisors, j h) + (∑ h ∈ m.divisors, j h) =
      m.factorization p * m.divisors.card := by
    nth_rw 1 [← Nat.sum_div_divisors m j]
    rw [← sum_add_distrib]
    calc
      _ = ∑ _h ∈ m.divisors, m.factorization p := by
        refine sum_congr rfl ?_
        intro h hd
        have eu := Nat.dvd_of_mem_divisors hd
        have hr := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd eu) hm
        unfold j
        rw [← Finsupp.add_apply,
          ← Nat.factorization_mul hr.ne' (Nat.pos_of_mem_divisors hd).ne',
          Nat.div_mul_cancel eu]
      _ = _ := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
  change _ ≤ 6 * ∑ h ∈ m.divisors, (j h - 1)
  omega

def budget (m T : ℕ) : Prop :=
  ∀ w : ℕ → ℕ, (∀ h ∈ m.divisors.erase 1,
     w h=1 ∨ (∃ p k:ℕ, p.Prime∧p^(k+1)∣h∧3^(w h)+1≤20*p^k)) →
     (∑ h ∈ m.divisors.erase 1, w h) ≤ T

theorem single {m p T : ℕ} (hm : 0 < m) (hp : p.Prime) (sq : p^2 ∣ m)
    (bd : budget m T) : (p ^ m.factorization p) ^ m.divisors.card ≤ 3 ^ (6*T) := by
  let k (h : ℕ) := h.factorization p - 1
  let w (h : ℕ) := if p ∣ h then Nat.log 3 (20*p^(k h)-1) else 1
  have big (h : ℕ) : 0 < p ^ (k h) := pow_pos hp.pos _
  have price : ∀ h ∈ m.divisors.erase 1,
      w h=1 ∨ (∃ p k:ℕ, p.Prime∧p^(k+1)∣h∧3^(w h)+1≤20*p^k) := by
    intro h hm'
    have hn := Nat.pos_of_mem_divisors (mem_erase.mp hm').2
    by_cases ph : p ∣ h
    · have j : 1 ≤ h.factorization p :=
        (hp.pow_dvd_iff_le_factorization hn.ne').mp (by simpa)
      refine Or.inr ⟨p,k h,hp,(hp.pow_dvd_iff_le_factorization hn.ne').mpr ?_,?_⟩
      · unfold k
        omega
      · have bh := big h
        have ub := Nat.pow_log_le_self 3 (x := 20*p^(k h)-1) (by omega)
        dsimp [w]
        rw [if_pos ph]
        omega
    · exact Or.inl (if_neg ph)
  have cost : p ^ (∑ h ∈ m.divisors,k h) ≤ 3 ^ T := by
    have k1 : k 1 = 0 := by simp [k]
    have hbound (h : ℕ) (_ : h ∈ m.divisors.erase 1) : p ^ (k h) ≤ 3 ^ w h := by
      dsimp [w]
      split
      next ph =>
        have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (20*p^(k h)-1)
        rw [pow_succ] at hh
        omega
      next ph =>
        simp [k,Nat.factorization_eq_zero_of_not_dvd ph]
    have power := Nat.pow_le_pow_right (by decide : 0 < 3) (bd w price)
    apply le_trans _ power
    rw [← sum_erase_add _ k (Nat.one_mem_divisors.mpr hm.ne'),k1,add_zero,
      ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum]
    exact prod_le_prod' hbound
  calc
    _ = p ^ (m.factorization p * m.divisors.card) := by rw [pow_mul]
    _ ≤ p ^ (6 * ∑ h ∈ m.divisors,k h) :=
      Nat.pow_le_pow_right hp.pos (spare hm hp sq)
    _ = (p ^ (∑ h ∈ m.divisors,k h)) ^ 6 := by rw [Nat.mul_comm, pow_mul]
    _ ≤ (3^T)^6 := Nat.pow_le_pow_left cost _
    _ = _ := by rw [← pow_mul,Nat.mul_comm]
end PowerPrice

namespace PowerPrice
open Finset

theorem covered {m U T : ℕ} (hm : 0 < m) (dvd : U ∣ m) (bd : budget m T)
    (cover : ∀ q ∈ U.primeFactors, ∃ p : ℕ, p.Prime ∧ p^2 ∣ m ∧ q ≤ p) :
    U^m.divisors.card ≤ 3^(6*T*U.primeFactors.card) := by
  have hu := Nat.pos_of_dvd_of_pos dvd hm
  have every (q : ℕ) (hq : q ∈ U.primeFactors) :
      (q ^ U.factorization q) ^ m.divisors.card ≤ 3^(6*T) := by
    have qp := Nat.prime_of_mem_primeFactors hq
    by_cases sq : q^2 ∣ m
    · have mono : U.factorization q ≤ m.factorization q :=
        (Nat.factorization_le_iff_dvd hu.ne' hm.ne').mpr dvd q
      exact le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right qp.pos mono) _)
        (single hm qp sq bd)
    · obtain ⟨p,hp,ps,le⟩ := cover q hq
      have few : U.factorization q ≤ 1 := by
        by_contra! h
        exact sq (dvd_trans ((qp.pow_dvd_iff_le_factorization hu.ne').mpr h) dvd)
      have many : 2 ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization hm.ne').mp ps
      have power : q ^ U.factorization q ≤ p ^ m.factorization p := by
        exact le_trans (Nat.pow_le_pow_left le _)
          (Nat.pow_le_pow_right hp.pos (by omega))
      exact le_trans (Nat.pow_le_pow_left power _) (single hm hp ps bd)
  have total := prod_le_prod' every
  rw [prod_const, prod_pow, ← Nat.prod_primeFactors_pow_factorization hu.ne', ← pow_mul] at total
  exact total

theorem combine {m U V D K T Q r : ℕ} (eq : m = U*V)
    (l : U^Q ≤ 3^(6*T*r)) (u : V^(2*D) ≤ 2^(2*T)*U^(K*D)) :
    m^(2*D*Q) ≤ 2^(2*T*Q)*3^(6*T*r*(D*(2+K))) := by
  calc
    _ = U^(2*D*Q) * (V^(2*D))^Q := by rw [eq,mul_pow,pow_mul V]
    _ ≤ U^(2*D*Q) * (2^(2*T)*U^(K*D))^Q :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u Q)
    _ = 2^(2*T*Q)*(U^Q)^(D*(2+K)) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_left_comm, ← pow_add]
      congr 2
      ring
    _ ≤ 2^(2*T*Q)*(3^(6*T*r))^(D*(2+K)) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _)
    _ = _ := by rw [←pow_mul]
end PowerPrice

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m T hm bd U V eq cover
  have dv : U ∣ m := ⟨V,eq⟩
  have ub := PowerPrice.covered hm dv bd cover
  exact ⟨ub,fun upper => PowerPrice.combine eq ub upper⟩
