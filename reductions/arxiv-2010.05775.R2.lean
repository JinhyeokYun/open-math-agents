import OMAStatements.S_arxiv_2010_05775
import Mathlib

-- Credit: @JinhyeokYun
-- The Châtelet-fibre argument appeared in zhoubobby's desk note 724484.
-- The local solubility and the choice of the irreducible fibre are proved here.

namespace Sun4422.RationalDescent

/-- A point at the real place of the very same signed affine fibre. -/
theorem real_point (b : ℕ) {C : ℚ} (hc : 0≤C) :
    ∃ x y z : ℝ, y^2+z^2=(C:ℝ)-(b:ℝ)*x^4 := by
  refine ⟨0,Real.sqrt C,0,?_⟩
  simpa using Real.sq_sqrt (show 0 ≤ (C:ℝ) by exact_mod_cast hc)

/-- The numerator after multiplying a positive rational target by its
denominator to the fourth power is the integer |num| * den^3. -/
theorem clear_target {r : ℚ} (hr : 0<r) :
    0 < r.num.natAbs*r.den^3 ∧
    ((r.num.natAbs*r.den^3 : ℕ) : ℚ) = r*(r.den:ℚ)^4 := by
  have pn := Rat.num_pos.mpr hr
  have pd := r.pos
  have npos := Int.natAbs_pos.mpr pn.ne'
  have ncast : (r.num.natAbs:ℚ) = r.num := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ)) (Int.natAbs_of_nonneg pn.le)
  have dn : (r.den:ℚ)≠0 := by exact_mod_cast pd.ne'
  have eq := (eq_div_iff dn).mp r.num_div_den.symm
  refine ⟨Nat.mul_pos npos (pow_pos pd _),?_⟩
  push_cast
  rw [ncast,←eq]
  ring

theorem remove_fourth {a b r d w x y z : ℚ} (hd : d≠0)
    (eq : r*d^4=a*w^4+b*x^4+y^2+z^2) :
    r=a*(w/d)^4+b*(x/d)^4+(y/d^2)^2+(z/d^2)^2 := by
  apply mul_right_cancel₀ (pow_ne_zero 4 hd)
  rw [eq]
  field_simp

/-- The exact contest conclusion, from positive integral targets and an odd
first coefficient. The zero target uses the origin. -/
theorem original
    (h : ∀ a b m : ℕ, 0<a → 0<b → Nat.Coprime a b → Odd a → 0 < m →
      ∃ w x y z : ℚ, (m:ℚ)=a*w^4+b*x^4+y^2+z^2) :
    ∀ a b : ℕ, 0<a → 0<b → Nat.Coprime a b →
      ∀ r : ℚ, 0≤r → ∃ w x y z : ℚ, r=a*w^4+b*x^4+y^2+z^2 := by
  intro a b ha hb cop r hr
  rcases hr.eq_or_lt with hzero|pos
  · exact ⟨0,0,0,0,by simp [← hzero]⟩
  have ⟨mp,scale⟩ := clear_target pos
  let m := r.num.natAbs*r.den^3
  have reps : ∃ w x y z : ℚ, (m:ℚ)=a*w^4+b*x^4+y^2+z^2 := by
    by_cases oa : Odd a
    · exact h a b m ha hb cop oa mp
    · have ob : Odd b := by
        by_contra nb
        have da : 2∣a := even_iff_two_dvd.mp ((Nat.not_odd_iff_even).mp oa)
        have db : 2∣b := even_iff_two_dvd.mp ((Nat.not_odd_iff_even).mp nb)
        exact Nat.prime_two.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd da db)
      obtain ⟨x,w,y,z,rep⟩ := h b a m hb ha cop.symm ob mp
      exact ⟨w,x,y,z,by rw [rep]; ring⟩
  obtain ⟨w,x,y,z,rep⟩ := reps
  refine ⟨w/r.den,x/r.den,y/(r.den:ℚ)^2,z/(r.den:ℚ)^2,?_⟩
  exact remove_fourth (by exact_mod_cast r.den_ne_zero) (scale.symm.trans rep)

end Sun4422.RationalDescent

namespace OMA.R_arxiv_2010_05775_R2
open Polynomial

/-- CTSSD II, Theorem 8.11(b), specialized to the displayed affine surfaces. -/
def H1 : Prop :=
  ∀ (b : ℕ) (C₀ : ℚ), 0<b → Irreducible (C C₀-C (b:ℚ)*X^4) →
    (∃ x y z : ℝ, y^2+z^2=(C₀:ℝ)-(b:ℝ)*x^4) →
    (∀ (p : ℕ) [Fact p.Prime], ∃ x y z : ℚ_[p],
      y^2+z^2=(C₀:ℚ_[p])-(b:ℚ_[p])*x^4) →
    ∃ x y z : ℚ, y^2+z^2=C₀-(b:ℚ)*x^4

/-- The same irreducible quartic has a real point and a point at every prime. -/
def H2 : Prop :=
  ∀ a b r : ℕ, 0<a → 0<b → 0<r → a.Coprime b → Odd a →
    ∃ w : ℚ, let T := (r:ℚ)-(a:ℚ)*w^4
      Irreducible (C T-C (b:ℚ)*X^4) ∧
      (∃ x y z : ℝ, y^2+z^2=(T:ℝ)-(b:ℝ)*x^4) ∧
      (∀ (p : ℕ) [Fact p.Prime], ∃ x y z : ℚ_[p],
        y^2+z^2=(T:ℚ_[p])-(b:ℚ_[p])*x^4)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2010_05775.main := by
  intro hasse selectFibre
  apply Sun4422.RationalDescent.original
  intro a b r ha hb cop oa hr
  obtain ⟨w,irr,real,loc⟩ := selectFibre a b r ha hb hr cop oa
  obtain ⟨x,y,z,rep⟩ := hasse b _ hb irr real loc
  exact ⟨w,x,y,z,by linarith⟩

end OMA.R_arxiv_2010_05775_R2
