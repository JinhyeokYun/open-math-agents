import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @JinhyeokYun
/- Control the union of all shifted diagonals by a single squared sum. -/
namespace OMA.P_396_DilatedCopies
open Finset OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
open scoped Classical
/-- The centered indicator for the entire dilated pattern. -/
noncomputable def sample (u T q : ℕ) (A : Finset ℕ) (b : ℝ) (n : ℕ) : ℝ :=
  (if ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ n+q*(1+a) → p^u ≤ T then (1:ℝ) else 0) - b

/-- Signed total over distinct copies, on an ordinary interval of integers. -/
noncomputable def cross (u T q : ℕ) (A S : Finset ℕ) (b : ℝ) : ℝ :=
  ∑ s ∈ S, ∑ t ∈ S.erase s, ∑ n ∈ range (q*T),
    sample u T q A b (n+q*s) * sample u T q A b (n+q*t)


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

private lemma scaled (u T q n : ℕ) (A : Finset ℕ) (b : ℝ) (qp : 0 < q) (size : q^u ≤ T) :
   sample u T q A b (q*n) =
   (if ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ n+1+a → p^u ≤ T then (1:ℝ) else 0) - b := by
  have eq : (∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ q*n+q*(1+a) → p^u ≤ T) ↔
      (∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ n+1+a → p^u ≤ T) := by
    simp_rw [← Nat.mul_add, ← Nat.add_assoc]
    constructor
    · exact fun h a ha p hp dv => h a ha p hp (dvd_mul_of_dvd_right dv q)
    · intro h a ha p hp dv
      rcases hp.dvd_mul.mp dv with hq|hn
      · exact (Nat.pow_le_pow_left (Nat.le_of_dvd qp hq) u).trans size
      · exact h a ha p hp hn
  simp only [sample,eq]

private lemma second_moment (g : ℕ → ℝ) (q T : ℕ) (S : Finset ℕ)
    (bounded : ∀ n, |g n| ≤ 1) :
    ∑ n ∈ range (q*T), (∑ s ∈ S, g (n+q*s))^2 ≤
    (S.card:ℝ)*q*T + ∑ s ∈ S, ∑ t ∈ S.erase s, ∑ n ∈ range (q*T),
      g (n+q*s)*g (n+q*t) := by
  let h s t := ∑ n ∈ range (q*T), g (n+q*s)*g (n+q*t)
  have diag (s : ℕ) : h s s ≤ (q:ℝ)*T := by
    calc
      h s s ≤ ∑ _ ∈ range (q*T), (1:ℝ) := by
        apply sum_le_sum
        intro n _
        obtain ⟨lo,hi⟩ := abs_le.mp (bounded (n+q*s))
        nlinarith
      _ = _ := by simp
  calc
    _ = ∑ s ∈ S, ∑ t ∈ S, h s t := by
      simp_rw [sq,sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ s ∈ S, ((q:ℝ)*T + ∑ t ∈ S.erase s, h s t) := by
      refine sum_le_sum (fun s hs => ?_)
      rw [← add_sum_erase _ _ hs]
      exact add_le_add_left (diag s) _
    _ = _ := by rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_assoc]

theorem transfer : H1 := by
  intro u T q A S b qp tp size sp blo bhi
  dsimp only
  let g := sample u T q A b
  have bound (n : ℕ) : |g n| ≤ 1 := by
    unfold g sample
    split <;> rw [abs_le] <;> constructor <;> linarith
  let f (n : ℕ) := g (q*n)
  let G (n : ℕ) := ∑ s ∈ S, g (n+q*s)
  let D := ∑ n ∈ range T, f n
  let B := ∑ n ∈ range T, G (q*n)
  let R := ((S.sup id:ℕ):ℝ)
  let L := (S.card:ℝ)
  have sqB : B^2 ≤ (T:ℝ)*(L*q*T+cross u T q A S b) := by
    have cs : B^2 ≤ (T:ℝ)*∑ t ∈ range T, G (q*t)^2 := by
      simpa [B] using sum_mul_sq_le_sq_mul_sq (range T) (fun _ => (1:ℝ)) (fun t => G (q*t))
    have inj : Function.Injective (fun t : ℕ => q*t) :=
      fun _ _ h => Nat.eq_of_mul_eq_mul_left qp h
    have sub : (range T).image (fun t => q*t) ⊆ range (q*T) := by
      intro n hn
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
      exact mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp ht) qp)
    refine cs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← sum_image (f := fun n => G n ^ 2) (g := fun t => q*t) inj.injOn]
    exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans
      (second_moment g q T S bound)
  have diff : |B-L*D| ≤ 2*L*R := by
    have key (s : ℕ) (hs : s ∈ S) :
        |(∑ t ∈ range T, g (q*t+q*s)) - D| ≤ 2*R := by
      have h : (s:ℝ) ≤ R := by
        unfold R
        exact_mod_cast (show s ≤ S.sup id from le_sup (f:=id) hs)
      simp_rw [←Nat.mul_add]
      exact (interval_shift f (fun n => bound _) T s).trans (by linarith)
    unfold B G L
    rw [sum_comm, ←nsmul_eq_mul, ←sum_const, ←sum_sub_distrib]
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum key).trans_eq (by
      rw [sum_const,nsmul_eq_mul]
      ring))
  have lp : 0 < L := by unfold L; positivity
  have rt : 0 < (T:ℝ) := by positivity
  have cent : (∑ n ∈ range T, if ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ n+1+a → p^u ≤ T
      then (1:ℝ) else 0) / T - b = D/T := by
    unfold D f g
    simp_rw [scaled u T q _ A b qp size]
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    field_simp
  have e := sq_le_sq.mpr (diff.trans (le_abs_self _))
  have big : (L*D)^2 ≤ 2*(T:ℝ)*(L*q*T+cross u T q A S b)+8*(L*R)^2 := by
    nlinarith only [e,sqB,sq_nonneg (2*B-L*D)]
  rw [cent]
  change (D/T)^2 ≤ 2*q/L + 2*cross u T q A S b/(T*L^2)+8*(R/T)^2
  field_simp
  nlinarith only [big]

end OMA.P_396_DilatedCopies

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := OMA.P_396_DilatedCopies.transfer
