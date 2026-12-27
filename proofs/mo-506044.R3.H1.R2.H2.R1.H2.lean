import OMAReductions.R_mo_506044_R3_H1_R2_H2_R1
import Mathlib

/-!
# A triangle is optimal on the upper cells

Source: https://mathoverflow.net/questions/506044 (Brendan McKay).
Credit: @SantaDemolisher for the formal statement, @Falcury for the parent.
The preceding single-edge and two-class work includes contributions by
@a458312, @xor2k, @Jianxiang21, @samuelmichelich and @holoiii.
Our proofs for the 9k-13 range and for triples use related arguments.
Source: https://github.com/lefttosolve2/open-math-agents/pull/375249
Source: https://github.com/lefttosolve2/open-math-agents/pull/387280

In the interval 6(k-2) ≤ n-2 and 63(n-2) ≤ 500(k-2)+125 we only need
the triangle contact profile. The auxiliary linear constraints complete
the triangle equations to an injective system.

Here h = 1/(n-2) and p = (k-2)h. We compare quartic forms by symmetrizing
on four edges and computing the 23 overlap types. A stationary triangle
is obtained by contraction on an explicit box. The exact value of its
fourth moment divided by its squared second moment, in units of the
single-edge value, determines the required coefficient.

The power-series estimates are integer estimates on whole cells. Numerals
specify dyadic trial coefficients and preconditioners. Matrix entries of
the linear equations are computed from the moment and incidence formulas.
The certificate checks the entry residuals, proves a bound for the correction
and verifies positivity after correction. Only cells whose integer data
are impossible are discarded. All checks are Lean proofs.
-/

noncomputable section
open OMA.S_mo_506044
section
open Finset
namespace McKayReflection
theorem profile_score {v: ℕ} (A W: Finset (Fin v)) (u t z: ℝ) :
    (∑ e ∈ W.powersetCard 2, (if e ⊆ A then u else if Disjoint e A then z else t)) =
      (let s: ℝ:= W.card
       let j: ℝ:= (W ∩ A).card
       z * s * (s - 1) / 2 + (t - z) * (s - 1) * j +
         (u - 2*t + z) * j * (j - 1) / 2):= by
  classical
  have hin: (W.powersetCard 2).filter (fun e => e ⊆ A) = (W ∩ A).powersetCard 2:= by
    ext e
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨hw, hc⟩, ha⟩
      exact ⟨fun x hx => mem_inter.mpr ⟨hw hx, ha hx⟩, hc⟩
    · rintro ⟨hi, hc⟩
      exact ⟨⟨fun x hx => (mem_inter.mp (hi hx)).1, hc⟩, fun x hx => (mem_inter.mp (hi hx)).2⟩
  have hout: (W.powersetCard 2).filter (fun e => Disjoint e A) = (W \ A).powersetCard 2:= by
    ext e
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨hw, hc⟩, ha⟩
      exact ⟨fun x hx => mem_sdiff.mpr ⟨hw hx, disjoint_left.mp ha hx⟩, hc⟩
    · rintro ⟨hi, hc⟩
      exact ⟨⟨fun x hx => (mem_sdiff.mp (hi hx)).1, hc⟩,
        disjoint_left.mpr (fun _ hx => (mem_sdiff.mp (hi hx)).2)⟩
  have hsplit (e: Finset (Fin v)) (he: e ∈ W.powersetCard 2) :
      (if e ⊆ A then u else if Disjoint e A then z else t) = t + (if e ⊆ A then u - t else 0) +
        (if Disjoint e A then z - t else 0):= by
    by_cases h: e ⊆ A
    · have ne: e.Nonempty:= card_pos.mp (by rw [(mem_powersetCard.mp he).2]; decide)
      obtain ⟨x, hx⟩ := ne
      have hn: ¬Disjoint e A:= fun hd => disjoint_left.mp hd hx (h hx)
      simp [h, hn]
    · by_cases hd: Disjoint e A <;> simp [h, hd]
  have count (P: Finset (Fin v) → Prop) [DecidablePred P] (α: ℝ) :
      (∑ e ∈ W.powersetCard 2, if P e then α else 0) =
        (((W.powersetCard 2).filter P).card: ℝ) * α:= by
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul]
  have hs: ((W \ A).card: ℝ) + ((W ∩ A).card: ℝ) = (W.card: ℝ):= by
    exact_mod_cast card_sdiff_add_card_inter W A
  have hd: ((W \ A).card: ℝ) = (W.card: ℝ) - ((W ∩ A).card: ℝ):= by linarith
  rw [Finset.sum_congr rfl hsplit, sum_add_distrib, sum_add_distrib,
    count (fun e => e ⊆ A), count (fun e => Disjoint e A), hin, hout, sum_const]
  simp only [card_powersetCard, nsmul_eq_mul, Nat.cast_choose_two ℝ, hd]
  ring
end McKayReflection
end
section
namespace SliceSharp
open OMA.S_mo_506044
theorem least {v k: ℕ} (w: Finset (Fin v) → ℝ) (hp: 0 < moment k 2 w)
    (ub: ∀ a: Finset (Fin v) → ℝ,
      moment k 4 a ≤ (moment k 4 w / (moment k 2 w)^2) * (moment k 2 a)^2) :
    IsLeast (admissible v k) (moment k 4 w / (moment k 2 w)^2):=
  ⟨ub, fun _ hc => (div_le_iff₀ (sq_pos_of_pos hp)).mpr (hc w)⟩
end SliceSharp
end
section
namespace MOnine
open Finset
variable {ι: Type} [DecidableEq ι]
lemma addEdge2 (x0 x1: ι) (F: Finset ι → Prop)
    (p01: F {x0,x1})
    (p0: ∀ y, x0 ≠ y → x1 ≠ y → F {x0,y})
    (p1: ∀ y, x0 ≠ y → x1 ≠ y → F {x1,y})
    (fresh: ∀ y z, x0 ≠ y → x0 ≠ z → x1 ≠ y → x1 ≠ z → y ≠ z → F {y,z})
    (E: Finset ι) (he: E.card = 2): F E:= by
  obtain ⟨y,z,hyz,rfl⟩ := card_eq_two.mp he
  have one (v: ι) (g0: x0 ≠ v) (g1: x1 ≠ v) (w: ι) (hvw: v ≠ w): F {v,w}:= by
    by_cases e0: x0 = w
    · rw [← e0,pair_comm]
      exact p0 v g0 g1
    by_cases e1: x1 = w
    · rw [← e1,pair_comm]
      exact p1 v g0 g1
    exact fresh v w g0 e0 g1 e1 hvw
  by_cases a0: x0 = y
  · subst y
    have b0:= hyz
    by_cases b1: x1 = z
    · rw [← b1]; exact p01
    exact p0 z b0 b1
  by_cases a1: x1 = y
  · subst y
    by_cases b0: x0 = z
    · rw [← b0,pair_comm]; exact p01
    have b1:= hyz
    exact p1 z b0 b1
  exact one y a0 a1 z hyz
lemma addEdge3 (x0 x1 x2: ι) (F: Finset ι → Prop)
    (p01: F {x0,x1})
    (p02: F {x0,x2})
    (p12: F {x1,x2})
    (p0: ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → F {x0,y})
    (p1: ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → F {x1,y})
    (p2: ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → F {x2,y})
    (fresh: ∀ y z, x0 ≠ y → x0 ≠ z → x1 ≠ y → x1 ≠ z → x2 ≠ y → x2 ≠ z → y ≠ z → F {y,z})
    (E: Finset ι) (he: E.card = 2): F E:= by
  obtain ⟨y,z,hyz,rfl⟩ := card_eq_two.mp he
  have one (v: ι) (g0: x0 ≠ v) (g1: x1 ≠ v) (g2: x2 ≠ v) (w: ι) (hvw: v ≠ w): F {v,w}:= by
    by_cases e0: x0 = w
    · rw [← e0,pair_comm]
      exact p0 v g0 g1 g2
    by_cases e1: x1 = w
    · rw [← e1,pair_comm]
      exact p1 v g0 g1 g2
    by_cases e2: x2 = w
    · rw [← e2,pair_comm]
      exact p2 v g0 g1 g2
    exact fresh v w g0 e0 g1 e1 g2 e2 hvw
  by_cases a0: x0 = y
  · subst y
    have b0:= hyz
    by_cases b1: x1 = z
    · rw [← b1]; exact p01
    by_cases b2: x2 = z
    · rw [← b2]; exact p02
    exact p0 z b0 b1 b2
  by_cases a1: x1 = y
  · subst y
    by_cases b0: x0 = z
    · rw [← b0,pair_comm]; exact p01
    have b1:= hyz
    by_cases b2: x2 = z
    · rw [← b2]; exact p12
    exact p1 z b0 b1 b2
  by_cases a2: x2 = y
  · subst y
    by_cases b0: x0 = z
    · rw [← b0,pair_comm]; exact p02
    by_cases b1: x1 = z
    · rw [← b1,pair_comm]; exact p12
    have b2:= hyz
    exact p2 z b0 b1 b2
  exact one y a0 a1 a2 z hyz
lemma addEdge4 (x0 x1 x2 x3: ι) (F: Finset ι → Prop)
    (p01: F {x0,x1})
    (p02: F {x0,x2})
    (p03: F {x0,x3})
    (p12: F {x1,x2})
    (p13: F {x1,x3})
    (p23: F {x2,x3})
    (p0: ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → F {x0,y})
    (p1: ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → F {x1,y})
    (p2: ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → F {x2,y})
    (p3: ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → F {x3,y})
    (fresh: ∀ y z, x0 ≠ y → x0 ≠ z → x1 ≠ y → x1 ≠ z → x2 ≠ y → x2 ≠ z → x3 ≠ y → x3 ≠ z → y ≠ z → F {y,z})
    (E: Finset ι) (he: E.card = 2): F E:= by
  obtain ⟨y,z,hyz,rfl⟩ := card_eq_two.mp he
  have one (v: ι) (g0: x0 ≠ v) (g1: x1 ≠ v) (g2: x2 ≠ v) (g3: x3 ≠ v) (w: ι) (hvw: v ≠ w): F {v,w}:= by
    by_cases e0: x0 = w
    · rw [← e0,pair_comm]
      exact p0 v g0 g1 g2 g3
    by_cases e1: x1 = w
    · rw [← e1,pair_comm]
      exact p1 v g0 g1 g2 g3
    by_cases e2: x2 = w
    · rw [← e2,pair_comm]
      exact p2 v g0 g1 g2 g3
    by_cases e3: x3 = w
    · rw [← e3,pair_comm]
      exact p3 v g0 g1 g2 g3
    exact fresh v w g0 e0 g1 e1 g2 e2 g3 e3 hvw
  by_cases a0: x0 = y
  · subst y
    have b0:= hyz
    by_cases b1: x1 = z
    · rw [← b1]; exact p01
    by_cases b2: x2 = z
    · rw [← b2]; exact p02
    by_cases b3: x3 = z
    · rw [← b3]; exact p03
    exact p0 z b0 b1 b2 b3
  by_cases a1: x1 = y
  · subst y
    by_cases b0: x0 = z
    · rw [← b0,pair_comm]; exact p01
    have b1:= hyz
    by_cases b2: x2 = z
    · rw [← b2]; exact p12
    by_cases b3: x3 = z
    · rw [← b3]; exact p13
    exact p1 z b0 b1 b2 b3
  by_cases a2: x2 = y
  · subst y
    by_cases b0: x0 = z
    · rw [← b0,pair_comm]; exact p02
    by_cases b1: x1 = z
    · rw [← b1,pair_comm]; exact p12
    have b2:= hyz
    by_cases b3: x3 = z
    · rw [← b3]; exact p23
    exact p2 z b0 b1 b2 b3
  by_cases a3: x3 = y
  · subst y
    by_cases b0: x0 = z
    · rw [← b0,pair_comm]; exact p03
    by_cases b1: x1 = z
    · rw [← b1,pair_comm]; exact p13
    by_cases b2: x2 = z
    · rw [← b2,pair_comm]; exact p23
    have b3:= hyz
    exact p3 z b0 b1 b2 b3
  exact one y a0 a1 a2 a3 z hyz
lemma addEdge5 (x0 x1 x2 x3 x4: ι) (F: Finset ι → Prop)
    (p01: F {x0,x1})
    (p02: F {x0,x2})
    (p03: F {x0,x3})
    (p04: F {x0,x4})
    (p12: F {x1,x2})
    (p13: F {x1,x3})
    (p14: F {x1,x4})
    (p23: F {x2,x3})
    (p24: F {x2,x4})
    (p34: F {x3,x4})
    (p0: ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → F {x0,y})
    (p1: ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → F {x1,y})
    (p2: ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → F {x2,y})
    (p3: ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → F {x3,y})
    (p4: ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → F {x4,y})
    (fresh: ∀ y z, x0 ≠ y → x0 ≠ z → x1 ≠ y → x1 ≠ z → x2 ≠ y → x2 ≠ z → x3 ≠ y → x3 ≠ z → x4 ≠ y → x4 ≠ z → y ≠ z → F {y,z})
    (E: Finset ι) (he: E.card = 2): F E:= by
  obtain ⟨y,z,hyz,rfl⟩ := card_eq_two.mp he
  have one (v: ι) (g0: x0 ≠ v) (g1: x1 ≠ v) (g2: x2 ≠ v) (g3: x3 ≠ v) (g4: x4 ≠ v) (w: ι) (hvw: v ≠ w): F {v,w}:= by
    by_cases e0: x0 = w
    · rw [← e0,pair_comm]
      exact p0 v g0 g1 g2 g3 g4
    by_cases e1: x1 = w
    · rw [← e1,pair_comm]
      exact p1 v g0 g1 g2 g3 g4
    by_cases e2: x2 = w
    · rw [← e2,pair_comm]
      exact p2 v g0 g1 g2 g3 g4
    by_cases e3: x3 = w
    · rw [← e3,pair_comm]
      exact p3 v g0 g1 g2 g3 g4
    by_cases e4: x4 = w
    · rw [← e4,pair_comm]
      exact p4 v g0 g1 g2 g3 g4
    exact fresh v w g0 e0 g1 e1 g2 e2 g3 e3 g4 e4 hvw
  by_cases a0: x0 = y
  · subst y
    have b0:= hyz
    by_cases b1: x1 = z
    · rw [← b1]; exact p01
    by_cases b2: x2 = z
    · rw [← b2]; exact p02
    by_cases b3: x3 = z
    · rw [← b3]; exact p03
    by_cases b4: x4 = z
    · rw [← b4]; exact p04
    exact p0 z b0 b1 b2 b3 b4
  by_cases a1: x1 = y
  · subst y
    by_cases b0: x0 = z
    · rw [← b0,pair_comm]; exact p01
    have b1:= hyz
    by_cases b2: x2 = z
    · rw [← b2]; exact p12
    by_cases b3: x3 = z
    · rw [← b3]; exact p13
    by_cases b4: x4 = z
    · rw [← b4]; exact p14
    exact p1 z b0 b1 b2 b3 b4
  by_cases a2: x2 = y
  · subst y
    by_cases b0: x0 = z
    · rw [← b0,pair_comm]; exact p02
    by_cases b1: x1 = z
    · rw [← b1,pair_comm]; exact p12
    have b2:= hyz
    by_cases b3: x3 = z
    · rw [← b3]; exact p23
    by_cases b4: x4 = z
    · rw [← b4]; exact p24
    exact p2 z b0 b1 b2 b3 b4
  by_cases a3: x3 = y
  · subst y
    by_cases b0: x0 = z
    · rw [← b0,pair_comm]; exact p03
    by_cases b1: x1 = z
    · rw [← b1,pair_comm]; exact p13
    by_cases b2: x2 = z
    · rw [← b2,pair_comm]; exact p23
    have b3:= hyz
    by_cases b4: x4 = z
    · rw [← b4]; exact p34
    exact p3 z b0 b1 b2 b3 b4
  by_cases a4: x4 = y
  · subst y
    by_cases b0: x0 = z
    · rw [← b0,pair_comm]; exact p04
    by_cases b1: x1 = z
    · rw [← b1,pair_comm]; exact p14
    by_cases b2: x2 = z
    · rw [← b2,pair_comm]; exact p24
    by_cases b3: x3 = z
    · rw [← b3,pair_comm]; exact p34
    have b4:= hyz
    exact p4 z b0 b1 b2 b3 b4
  exact one y a0 a1 a2 a3 a4 z hyz
lemma addEdge6 (x0 x1 x2 x3 x4 x5: ι) (F: Finset ι → Prop)
    (p01: F {x0,x1})
    (p02: F {x0,x2})
    (p03: F {x0,x3})
    (p04: F {x0,x4})
    (p05: F {x0,x5})
    (p12: F {x1,x2})
    (p13: F {x1,x3})
    (p14: F {x1,x4})
    (p15: F {x1,x5})
    (p23: F {x2,x3})
    (p24: F {x2,x4})
    (p25: F {x2,x5})
    (p34: F {x3,x4})
    (p35: F {x3,x5})
    (p45: F {x4,x5})
    (p0: ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → x5 ≠ y → F {x0,y})
    (p1: ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → x5 ≠ y → F {x1,y})
    (p2: ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → x5 ≠ y → F {x2,y})
    (p3: ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → x5 ≠ y → F {x3,y})
    (p4: ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → x5 ≠ y → F {x4,y})
    (p5: ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → x5 ≠ y → F {x5,y})
    (fresh: ∀ y z, x0 ≠ y → x0 ≠ z → x1 ≠ y → x1 ≠ z → x2 ≠ y → x2 ≠ z → x3 ≠ y → x3 ≠ z → x4 ≠ y → x4 ≠ z → x5 ≠ y → x5 ≠ z → y ≠ z → F {y,z})
    (E: Finset ι) (he: E.card = 2): F E:= by
  obtain ⟨y,z,hyz,rfl⟩ := card_eq_two.mp he
  have one (v: ι) (g0: x0 ≠ v) (g1: x1 ≠ v) (g2: x2 ≠ v) (g3: x3 ≠ v) (g4: x4 ≠ v) (g5: x5 ≠ v) (w: ι) (hvw: v ≠ w): F {v,w}:= by
    by_cases e0: x0 = w
    · rw [← e0,pair_comm]
      exact p0 v g0 g1 g2 g3 g4 g5
    by_cases e1: x1 = w
    · rw [← e1,pair_comm]
      exact p1 v g0 g1 g2 g3 g4 g5
    by_cases e2: x2 = w
    · rw [← e2,pair_comm]
      exact p2 v g0 g1 g2 g3 g4 g5
    by_cases e3: x3 = w
    · rw [← e3,pair_comm]
      exact p3 v g0 g1 g2 g3 g4 g5
    by_cases e4: x4 = w
    · rw [← e4,pair_comm]
      exact p4 v g0 g1 g2 g3 g4 g5
    by_cases e5: x5 = w
    · rw [← e5,pair_comm]
      exact p5 v g0 g1 g2 g3 g4 g5
    exact fresh v w g0 e0 g1 e1 g2 e2 g3 e3 g4 e4 g5 e5 hvw
  by_cases a0: x0 = y
  · subst y
    have b0:= hyz
    by_cases b1: x1 = z
    · rw [← b1]; exact p01
    by_cases b2: x2 = z
    · rw [← b2]; exact p02
    by_cases b3: x3 = z
    · rw [← b3]; exact p03
    by_cases b4: x4 = z
    · rw [← b4]; exact p04
    by_cases b5: x5 = z
    · rw [← b5]; exact p05
    exact p0 z b0 b1 b2 b3 b4 b5
  by_cases a1: x1 = y
  · subst y
    by_cases b0: x0 = z
    · rw [← b0,pair_comm]; exact p01
    have b1:= hyz
    by_cases b2: x2 = z
    · rw [← b2]; exact p12
    by_cases b3: x3 = z
    · rw [← b3]; exact p13
    by_cases b4: x4 = z
    · rw [← b4]; exact p14
    by_cases b5: x5 = z
    · rw [← b5]; exact p15
    exact p1 z b0 b1 b2 b3 b4 b5
  by_cases a2: x2 = y
  · subst y
    by_cases b0: x0 = z
    · rw [← b0,pair_comm]; exact p02
    by_cases b1: x1 = z
    · rw [← b1,pair_comm]; exact p12
    have b2:= hyz
    by_cases b3: x3 = z
    · rw [← b3]; exact p23
    by_cases b4: x4 = z
    · rw [← b4]; exact p24
    by_cases b5: x5 = z
    · rw [← b5]; exact p25
    exact p2 z b0 b1 b2 b3 b4 b5
  by_cases a3: x3 = y
  · subst y
    by_cases b0: x0 = z
    · rw [← b0,pair_comm]; exact p03
    by_cases b1: x1 = z
    · rw [← b1,pair_comm]; exact p13
    by_cases b2: x2 = z
    · rw [← b2,pair_comm]; exact p23
    have b3:= hyz
    by_cases b4: x4 = z
    · rw [← b4]; exact p34
    by_cases b5: x5 = z
    · rw [← b5]; exact p35
    exact p3 z b0 b1 b2 b3 b4 b5
  by_cases a4: x4 = y
  · subst y
    by_cases b0: x0 = z
    · rw [← b0,pair_comm]; exact p04
    by_cases b1: x1 = z
    · rw [← b1,pair_comm]; exact p14
    by_cases b2: x2 = z
    · rw [← b2,pair_comm]; exact p24
    by_cases b3: x3 = z
    · rw [← b3,pair_comm]; exact p34
    have b4:= hyz
    by_cases b5: x5 = z
    · rw [← b5]; exact p45
    exact p4 z b0 b1 b2 b3 b4 b5
  by_cases a5: x5 = y
  · subst y
    by_cases b0: x0 = z
    · rw [← b0,pair_comm]; exact p05
    by_cases b1: x1 = z
    · rw [← b1,pair_comm]; exact p15
    by_cases b2: x2 = z
    · rw [← b2,pair_comm]; exact p25
    by_cases b3: x3 = z
    · rw [← b3,pair_comm]; exact p35
    by_cases b4: x4 = z
    · rw [← b4,pair_comm]; exact p45
    have b5:= hyz
    exact p5 z b0 b1 b2 b3 b4 b5
  exact one y a0 a1 a2 a3 a4 a5 z hyz
set_option maxHeartbeats 2000000 in
theorem classify (P: Finset ι → Finset ι → Finset ι → Finset ι → Prop)
    (ab: ∀ A B C D, P A B C D → P B A C D)
    (bc: ∀ A B C D, P A B C D → P A C B D)
    (cd: ∀ A B C D, P A B C D → P A B D C)
    (case1: ∀ (x0 x1: ι), x0 ≠ x1 → P {x0,x1} {x0,x1} {x0,x1} {x0,x1})
    (case2: ∀ (x0 x1 x2: ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → P {x0,x1} {x0,x1} {x0,x1} {x0,x2})
    (case3: ∀ (x0 x1 x2 x3: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → P {x0,x1} {x0,x1} {x0,x1} {x2,x3})
    (case4: ∀ (x0 x1 x2: ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → P {x0,x1} {x0,x1} {x0,x2} {x0,x2})
    (case5: ∀ (x0 x1 x2 x3: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → P {x0,x1} {x0,x1} {x0,x2} {x0,x3})
    (case6: ∀ (x0 x1 x2: ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → P {x0,x1} {x0,x1} {x0,x2} {x1,x2})
    (case7: ∀ (x0 x1 x2 x3: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → P {x0,x1} {x0,x1} {x0,x2} {x1,x3})
    (case8: ∀ (x0 x1 x2 x3: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → P {x0,x1} {x0,x1} {x0,x2} {x2,x3})
    (case9: ∀ (x0 x1 x2 x3 x4: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → P {x0,x1} {x0,x1} {x0,x2} {x3,x4})
    (case10: ∀ (x0 x1 x2 x3: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → P {x0,x1} {x0,x1} {x2,x3} {x2,x3})
    (case11: ∀ (x0 x1 x2 x3 x4: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → P {x0,x1} {x0,x1} {x2,x3} {x2,x4})
    (case12: ∀ (x0 x1 x2 x3 x4 x5: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → P {x0,x1} {x0,x1} {x2,x3} {x4,x5})
    (case13: ∀ (x0 x1 x2 x3 x4: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → P {x0,x1} {x0,x2} {x0,x3} {x0,x4})
    (case14: ∀ (x0 x1 x2 x3: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → P {x0,x1} {x0,x2} {x0,x3} {x1,x2})
    (case15: ∀ (x0 x1 x2 x3 x4: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → P {x0,x1} {x0,x2} {x0,x3} {x1,x4})
    (case16: ∀ (x0 x1 x2 x3 x4 x5: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → P {x0,x1} {x0,x2} {x0,x3} {x4,x5})
    (case17: ∀ (x0 x1 x2 x3 x4: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → P {x0,x1} {x0,x2} {x1,x2} {x3,x4})
    (case18: ∀ (x0 x1 x2 x3: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → P {x0,x1} {x0,x2} {x1,x3} {x2,x3})
    (case19: ∀ (x0 x1 x2 x3 x4: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → P {x0,x1} {x0,x2} {x1,x3} {x2,x4})
    (case20: ∀ (x0 x1 x2 x3 x4 x5: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → P {x0,x1} {x0,x2} {x1,x3} {x4,x5})
    (case21: ∀ (x0 x1 x2 x3 x4 x5: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → P {x0,x1} {x0,x2} {x3,x4} {x3,x5})
    (case22: ∀ (x0 x1 x2 x3 x4 x5 x6: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x0 ≠ x6 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x1 ≠ x6 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x2 ≠ x6 → x3 ≠ x4 → x3 ≠ x5 → x3 ≠ x6 → x4 ≠ x5 → x4 ≠ x6 → x5 ≠ x6 → P {x0,x1} {x0,x2} {x3,x4} {x5,x6})
    (case23: ∀ (x0 x1 x2 x3 x4 x5 x6 x7: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x0 ≠ x6 → x0 ≠ x7 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x1 ≠ x6 → x1 ≠ x7 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x2 ≠ x6 → x2 ≠ x7 → x3 ≠ x4 → x3 ≠ x5 → x3 ≠ x6 → x3 ≠ x7 → x4 ≠ x5 → x4 ≠ x6 → x4 ≠ x7 → x5 ≠ x6 → x5 ≠ x7 → x6 ≠ x7 → P {x0,x1} {x2,x3} {x4,x5} {x6,x7})
    (A B C D: Finset ι) (ha: A.card = 2) (hb: B.card = 2)
    (hc: C.card = 2) (hd: D.card = 2): P A B C D:= by
  have flip0 (i j: ι) (B C D: Finset ι): P {i,j} B C D → P {j,i} B C D:= by
    rw [pair_comm i j]; exact id
  have flip1 (i j: ι) (A C D: Finset ι): P A {i,j} C D → P A {j,i} C D:= by
    rw [pair_comm i j]; exact id
  have flip2 (i j: ι) (A B D: Finset ι): P A B {i,j} D → P A B {j,i} D:= by
    rw [pair_comm i j]; exact id
  have flip3 (i j: ι) (A B C: Finset ι): P A B C {i,j} → P A B C {j,i}:= by
    rw [pair_comm i j]; exact id
  have s3_1: ∀ (x0 x1: ι), x0 ≠ x1 → ∀ (D: Finset ι), D.card = 2 → P {x0,x1} {x0,x1} {x0,x1} D:= by
    intro x0 x1 h01 D hd
    refine addEdge2 x0 x1 (fun E => P {x0,x1} {x0,x1} {x0,x1} E) ?_ ?_ ?_ ?_ D hd
    · exact case1 x0 x1 h01
    · intro x2 h02 h12
      exact case2 x0 x1 x2 h01 h02 h12
    · intro x2 h02 h12
      exact flip2 _ _ _ _ _ (flip1 _ _ _ _ _ (flip0 _ _ _ _ _ (case2 x1 x0 x2 (Ne.symm h01) h12 h02)))
    · intro x2 x3 h02 h03 h12 h13 h23
      exact case3 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
  have s3_2: ∀ (x0 x1 x2: ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → ∀ (D: Finset ι), D.card = 2 → P {x0,x1} {x0,x1} {x0,x2} D:= by
    intro x0 x1 x2 h01 h02 h12 D hd
    refine addEdge3 x0 x1 x2 (fun E => P {x0,x1} {x0,x1} {x0,x2} E) ?_ ?_ ?_ ?_ ?_ ?_ ?_ D hd
    · exact cd _ _ _ _ (case2 x0 x1 x2 h01 h02 h12)
    · exact case4 x0 x1 x2 h01 h02 h12
    · exact case6 x0 x1 x2 h01 h02 h12
    · intro x3 h03 h13 h23
      exact case5 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    · intro x3 h03 h13 h23
      exact case7 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    · intro x3 h03 h13 h23
      exact case8 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    · intro x3 x4 h03 h04 h13 h14 h23 h24 h34
      exact case9 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  have s3_3: ∀ (x0 x1 x2 x3: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → ∀ (D: Finset ι), D.card = 2 → P {x0,x1} {x0,x1} {x2,x3} D:= by
    intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 D hd
    refine addEdge4 x0 x1 x2 x3 (fun E => P {x0,x1} {x0,x1} {x2,x3} E) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ D hd
    · exact cd _ _ _ _ (case3 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23)
    · exact cd _ _ _ _ (case8 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23)
    · exact cd _ _ _ _ (flip3 _ _ _ _ _ (case8 x0 x1 x3 x2 h01 h03 h02 h13 h12 (Ne.symm h23)))
    · exact cd _ _ _ _ (flip1 _ _ _ _ _ (flip0 _ _ _ _ _ (case8 x1 x0 x2 x3 (Ne.symm h01) h12 h13 h02 h03 h23)))
    · exact cd _ _ _ _ (flip3 _ _ _ _ _ (flip1 _ _ _ _ _ (flip0 _ _ _ _ _ (case8 x1 x0 x3 x2 (Ne.symm h01) h13 h12 h03 h02 (Ne.symm h23)))))
    · exact case10 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    · intro x4 h04 h14 h24 h34
      exact cd _ _ _ _ (case9 x0 x1 x4 x2 x3 h01 h04 h02 h03 h14 h12 h13 (Ne.symm h24) (Ne.symm h34) h23)
    · intro x4 h04 h14 h24 h34
      exact cd _ _ _ _ (flip1 _ _ _ _ _ (flip0 _ _ _ _ _ (case9 x1 x0 x4 x2 x3 (Ne.symm h01) h14 h12 h13 h04 h02 h03 (Ne.symm h24) (Ne.symm h34) h23)))
    · intro x4 h04 h14 h24 h34
      exact case11 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    · intro x4 h04 h14 h24 h34
      exact flip2 _ _ _ _ _ (case11 x0 x1 x3 x2 x4 h01 h03 h02 h04 h13 h12 h14 (Ne.symm h23) h34 h24)
    · intro x4 x5 h04 h05 h14 h15 h24 h25 h34 h35 h45
      exact case12 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  have s3_4: ∀ (x0 x1 x2 x3: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → ∀ (D: Finset ι), D.card = 2 → P {x0,x1} {x0,x2} {x0,x3} D:= by
    intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 D hd
    refine addEdge4 x0 x1 x2 x3 (fun E => P {x0,x1} {x0,x2} {x0,x3} E) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ D hd
    · exact cd _ _ _ _ (bc _ _ _ _ (case5 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23))
    · exact cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (case5 x0 x2 x1 x3 h02 h01 h03 (Ne.symm h12) h23 h13)))
    · exact bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (case5 x0 x3 x1 x2 h03 h01 h02 (Ne.symm h13) (Ne.symm h23) h12))))
    · exact case14 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    · exact bc _ _ _ _ (case14 x0 x1 x3 x2 h01 h03 h02 h13 h12 (Ne.symm h23))
    · exact ab _ _ _ _ (bc _ _ _ _ (case14 x0 x2 x3 x1 h02 h03 h01 h23 (Ne.symm h12) (Ne.symm h13)))
    · intro x4 h04 h14 h24 h34
      exact case13 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    · intro x4 h04 h14 h24 h34
      exact case15 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    · intro x4 h04 h14 h24 h34
      exact ab _ _ _ _ (case15 x0 x2 x1 x3 x4 h02 h01 h03 h04 (Ne.symm h12) h23 h24 h13 h14 h34)
    · intro x4 h04 h14 h24 h34
      exact bc _ _ _ _ (ab _ _ _ _ (case15 x0 x3 x1 x2 x4 h03 h01 h02 h04 (Ne.symm h13) (Ne.symm h23) h34 h12 h14 h24))
    · intro x4 x5 h04 h05 h14 h15 h24 h25 h34 h35 h45
      exact case16 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  have s3_5: ∀ (x0 x1 x2: ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → ∀ (D: Finset ι), D.card = 2 → P {x0,x1} {x0,x2} {x1,x2} D:= by
    intro x0 x1 x2 h01 h02 h12 D hd
    refine addEdge3 x0 x1 x2 (fun E => P {x0,x1} {x0,x2} {x1,x2} E) ?_ ?_ ?_ ?_ ?_ ?_ ?_ D hd
    · exact cd _ _ _ _ (bc _ _ _ _ (case6 x0 x1 x2 h01 h02 h12))
    · exact cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (flip3 _ _ _ _ _ (case6 x0 x2 x1 h02 h01 (Ne.symm h12)))))
    · exact bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (flip3 _ _ _ _ _ (flip2 _ _ _ _ _ (case6 x1 x2 x0 h12 (Ne.symm h01) (Ne.symm h02)))))))
    · intro x3 h03 h13 h23
      exact cd _ _ _ _ (case14 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23)
    · intro x3 h03 h13 h23
      exact bc _ _ _ _ (cd _ _ _ _ (flip0 _ _ _ _ _ (case14 x1 x0 x2 x3 (Ne.symm h01) h12 h13 h02 h03 h23)))
    · intro x3 h03 h13 h23
      exact ab _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (flip1 _ _ _ _ _ (flip0 _ _ _ _ _ (case14 x2 x0 x1 x3 (Ne.symm h02) (Ne.symm h12) h23 h01 h03 h13)))))
    · intro x3 x4 h03 h04 h13 h14 h23 h24 h34
      exact case17 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  have s3_6: ∀ (x0 x1 x2 x3: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → ∀ (D: Finset ι), D.card = 2 → P {x0,x1} {x0,x2} {x1,x3} D:= by
    intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 D hd
    refine addEdge4 x0 x1 x2 x3 (fun E => P {x0,x1} {x0,x2} {x1,x3} E) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ D hd
    · exact cd _ _ _ _ (bc _ _ _ _ (case7 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23))
    · exact cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (case8 x0 x2 x1 x3 h02 h01 h03 (Ne.symm h12) h23 h13)))
    · exact cd _ _ _ _ (bc _ _ _ _ (case14 x0 x1 x3 x2 h01 h03 h02 h13 h12 (Ne.symm h23)))
    · exact cd _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (flip0 _ _ _ _ _ (case14 x1 x0 x2 x3 (Ne.symm h01) h12 h13 h02 h03 h23))))
    · exact bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (flip2 _ _ _ _ _ (case8 x1 x3 x0 x2 h13 (Ne.symm h01) h12 (Ne.symm h03) (Ne.symm h23) h02)))))
    · exact case18 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    · intro x4 h04 h14 h24 h34
      exact cd _ _ _ _ (case15 x0 x1 x2 x4 x3 h01 h02 h04 h03 h12 h14 h13 h24 h23 (Ne.symm h34))
    · intro x4 h04 h14 h24 h34
      exact bc _ _ _ _ (cd _ _ _ _ (flip0 _ _ _ _ _ (case15 x1 x0 x3 x4 x2 (Ne.symm h01) h13 h14 h12 h03 h04 h02 h34 (Ne.symm h23) (Ne.symm h24))))
    · intro x4 h04 h14 h24 h34
      exact case19 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    · intro x4 h04 h14 h24 h34
      exact bc _ _ _ _ (flip0 _ _ _ _ _ (case19 x1 x0 x3 x2 x4 (Ne.symm h01) h13 h12 h14 h03 h02 h04 (Ne.symm h23) h34 h24))
    · intro x4 x5 h04 h05 h14 h15 h24 h25 h34 h35 h45
      exact case20 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  have s3_7: ∀ (x0 x1 x2 x3 x4: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → ∀ (D: Finset ι), D.card = 2 → P {x0,x1} {x0,x2} {x3,x4} D:= by
    intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 D hd
    refine addEdge5 x0 x1 x2 x3 x4 (fun E => P {x0,x1} {x0,x2} {x3,x4} E) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ D hd
    · exact cd _ _ _ _ (bc _ _ _ _ (case9 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34))
    · exact cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (case9 x0 x2 x1 x3 x4 h02 h01 h03 h04 (Ne.symm h12) h23 h24 h13 h14 h34)))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (case15 x0 x3 x1 x2 x4 h03 h01 h02 h04 (Ne.symm h13) (Ne.symm h23) h34 h12 h14 h24)))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (flip3 _ _ _ _ _ (case15 x0 x4 x1 x2 x3 h04 h01 h02 h03 (Ne.symm h14) (Ne.symm h24) (Ne.symm h34) h12 h13 h23))))
    · exact cd _ _ _ _ (case17 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34)
    · exact cd _ _ _ _ (bc _ _ _ _ (flip0 _ _ _ _ _ (case19 x1 x0 x3 x2 x4 (Ne.symm h01) h13 h12 h14 h03 h02 h04 (Ne.symm h23) h34 h24)))
    · exact cd _ _ _ _ (bc _ _ _ _ (flip3 _ _ _ _ _ (flip0 _ _ _ _ _ (case19 x1 x0 x4 x2 x3 (Ne.symm h01) h14 h12 h13 h04 h02 h03 (Ne.symm h24) (Ne.symm h34) h23))))
    · exact cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (flip0 _ _ _ _ _ (case19 x2 x0 x3 x1 x4 (Ne.symm h02) h23 (Ne.symm h12) h24 h03 h01 h04 (Ne.symm h13) h34 h14))))
    · exact cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (flip3 _ _ _ _ _ (flip0 _ _ _ _ _ (case19 x2 x0 x4 x1 x3 (Ne.symm h02) h24 (Ne.symm h12) h23 h04 h01 h03 (Ne.symm h14) (Ne.symm h34) h13)))))
    · exact bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (case11 x3 x4 x0 x1 x2 h34 (Ne.symm h03) (Ne.symm h13) (Ne.symm h23) (Ne.symm h04) (Ne.symm h14) (Ne.symm h24) h01 h02 h12))))
    · intro x5 h05 h15 h25 h35 h45
      exact cd _ _ _ _ (case16 x0 x1 x2 x5 x3 x4 h01 h02 h05 h03 h04 h12 h15 h13 h14 h25 h23 h24 (Ne.symm h35) (Ne.symm h45) h34)
    · intro x5 h05 h15 h25 h35 h45
      exact cd _ _ _ _ (case20 x0 x1 x2 x5 x3 x4 h01 h02 h05 h03 h04 h12 h15 h13 h14 h25 h23 h24 (Ne.symm h35) (Ne.symm h45) h34)
    · intro x5 h05 h15 h25 h35 h45
      exact cd _ _ _ _ (ab _ _ _ _ (case20 x0 x2 x1 x5 x3 x4 h02 h01 h05 h03 h04 (Ne.symm h12) h25 h23 h24 h15 h13 h14 (Ne.symm h35) (Ne.symm h45) h34))
    · intro x5 h05 h15 h25 h35 h45
      exact case21 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    · intro x5 h05 h15 h25 h35 h45
      exact flip2 _ _ _ _ _ (case21 x0 x1 x2 x4 x3 x5 h01 h02 h04 h03 h05 h12 h14 h13 h15 h24 h23 h25 (Ne.symm h34) h45 h35)
    · intro x5 x6 h05 h06 h15 h16 h25 h26 h35 h36 h45 h46 h56
      exact case22 x0 x1 x2 x3 x4 x5 x6 h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56
  have s3_8: ∀ (x0 x1 x2 x3 x4 x5: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → ∀ (D: Finset ι), D.card = 2 → P {x0,x1} {x2,x3} {x4,x5} D:= by
    intro x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 D hd
    refine addEdge6 x0 x1 x2 x3 x4 x5 (fun E => P {x0,x1} {x2,x3} {x4,x5} E) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ D hd
    · exact cd _ _ _ _ (bc _ _ _ _ (case12 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (case20 x0 x2 x1 x3 x4 x5 h02 h01 h03 h04 h05 (Ne.symm h12) h23 h24 h25 h13 h14 h15 h34 h35 h45)))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (flip2 _ _ _ _ _ (case20 x0 x3 x1 x2 x4 x5 h03 h01 h02 h04 h05 (Ne.symm h13) (Ne.symm h23) h34 h35 h12 h14 h15 h24 h25 h45))))
    · exact cd _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (case20 x0 x4 x1 x5 x2 x3 h04 h01 h05 h02 h03 (Ne.symm h14) h45 (Ne.symm h24) (Ne.symm h34) h15 h12 h13 (Ne.symm h25) (Ne.symm h35) h23))))
    · exact cd _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (flip2 _ _ _ _ _ (case20 x0 x5 x1 x4 x2 x3 h05 h01 h04 h02 h03 (Ne.symm h15) (Ne.symm h45) (Ne.symm h25) (Ne.symm h35) h14 h12 h13 (Ne.symm h24) (Ne.symm h34) h23)))))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (flip1 _ _ _ _ _ (case20 x1 x2 x0 x3 x4 x5 h12 (Ne.symm h01) h13 h14 h15 (Ne.symm h02) h23 h24 h25 h03 h04 h05 h34 h35 h45))))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (flip2 _ _ _ _ _ (flip1 _ _ _ _ _ (case20 x1 x3 x0 x2 x4 x5 h13 (Ne.symm h01) h12 h14 h15 (Ne.symm h03) (Ne.symm h23) h34 h35 h02 h04 h05 h24 h25 h45)))))
    · exact cd _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (flip1 _ _ _ _ _ (case20 x1 x4 x0 x5 x2 x3 h14 (Ne.symm h01) h15 h12 h13 (Ne.symm h04) h45 (Ne.symm h24) (Ne.symm h34) h05 h02 h03 (Ne.symm h25) (Ne.symm h35) h23)))))
    · exact cd _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (flip2 _ _ _ _ _ (flip1 _ _ _ _ _ (case20 x1 x5 x0 x4 x2 x3 h15 (Ne.symm h01) h14 h12 h13 (Ne.symm h05) (Ne.symm h45) (Ne.symm h25) (Ne.symm h35) h04 h02 h03 (Ne.symm h24) (Ne.symm h34) h23))))))
    · exact cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (case12 x2 x3 x0 x1 x4 x5 h23 (Ne.symm h02) (Ne.symm h12) h24 h25 (Ne.symm h03) (Ne.symm h13) h34 h35 h01 h04 h05 h14 h15 h45)))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (case20 x2 x4 x3 x5 x0 x1 h24 h23 h25 (Ne.symm h02) (Ne.symm h12) (Ne.symm h34) h45 (Ne.symm h04) (Ne.symm h14) h35 (Ne.symm h03) (Ne.symm h13) (Ne.symm h05) (Ne.symm h15) h01)))))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (flip2 _ _ _ _ _ (case20 x2 x5 x3 x4 x0 x1 h25 h23 h24 (Ne.symm h02) (Ne.symm h12) (Ne.symm h35) (Ne.symm h45) (Ne.symm h05) (Ne.symm h15) h34 (Ne.symm h03) (Ne.symm h13) (Ne.symm h04) (Ne.symm h14) h01))))))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (flip1 _ _ _ _ _ (case20 x3 x4 x2 x5 x0 x1 h34 (Ne.symm h23) h35 (Ne.symm h03) (Ne.symm h13) (Ne.symm h24) h45 (Ne.symm h04) (Ne.symm h14) h25 (Ne.symm h02) (Ne.symm h12) (Ne.symm h05) (Ne.symm h15) h01))))))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (flip2 _ _ _ _ _ (flip1 _ _ _ _ _ (case20 x3 x5 x2 x4 x0 x1 h35 (Ne.symm h23) h34 (Ne.symm h03) (Ne.symm h13) (Ne.symm h25) (Ne.symm h45) (Ne.symm h05) (Ne.symm h15) h24 (Ne.symm h02) (Ne.symm h12) (Ne.symm h04) (Ne.symm h14) h01)))))))
    · exact bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (case12 x4 x5 x0 x1 x2 x3 h45 (Ne.symm h04) (Ne.symm h14) (Ne.symm h24) (Ne.symm h34) (Ne.symm h05) (Ne.symm h15) (Ne.symm h25) (Ne.symm h35) h01 h02 h03 h12 h13 h23))))
    · intro x6 h06 h16 h26 h36 h46 h56
      exact cd _ _ _ _ (bc _ _ _ _ (case22 x0 x1 x6 x2 x3 x4 x5 h01 h06 h02 h03 h04 h05 h16 h12 h13 h14 h15 (Ne.symm h26) (Ne.symm h36) (Ne.symm h46) (Ne.symm h56) h23 h24 h25 h34 h35 h45))
    · intro x6 h06 h16 h26 h36 h46 h56
      exact cd _ _ _ _ (bc _ _ _ _ (flip0 _ _ _ _ _ (case22 x1 x0 x6 x2 x3 x4 x5 (Ne.symm h01) h16 h12 h13 h14 h15 h06 h02 h03 h04 h05 (Ne.symm h26) (Ne.symm h36) (Ne.symm h46) (Ne.symm h56) h23 h24 h25 h34 h35 h45)))
    · intro x6 h06 h16 h26 h36 h46 h56
      exact cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (case22 x2 x3 x6 x0 x1 x4 x5 h23 h26 (Ne.symm h02) (Ne.symm h12) h24 h25 h36 (Ne.symm h03) (Ne.symm h13) h34 h35 (Ne.symm h06) (Ne.symm h16) (Ne.symm h46) (Ne.symm h56) h01 h04 h05 h14 h15 h45)))
    · intro x6 h06 h16 h26 h36 h46 h56
      exact cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (flip0 _ _ _ _ _ (case22 x3 x2 x6 x0 x1 x4 x5 (Ne.symm h23) h36 (Ne.symm h03) (Ne.symm h13) h34 h35 h26 (Ne.symm h02) (Ne.symm h12) h24 h25 (Ne.symm h06) (Ne.symm h16) (Ne.symm h46) (Ne.symm h56) h01 h04 h05 h14 h15 h45))))
    · intro x6 h06 h16 h26 h36 h46 h56
      exact bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (case22 x4 x5 x6 x0 x1 x2 x3 h45 h46 (Ne.symm h04) (Ne.symm h14) (Ne.symm h24) (Ne.symm h34) h56 (Ne.symm h05) (Ne.symm h15) (Ne.symm h25) (Ne.symm h35) (Ne.symm h06) (Ne.symm h16) (Ne.symm h26) (Ne.symm h36) h01 h02 h03 h12 h13 h23))))
    · intro x6 h06 h16 h26 h36 h46 h56
      exact bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (flip0 _ _ _ _ _ (case22 x5 x4 x6 x0 x1 x2 x3 (Ne.symm h45) h56 (Ne.symm h05) (Ne.symm h15) (Ne.symm h25) (Ne.symm h35) h46 (Ne.symm h04) (Ne.symm h14) (Ne.symm h24) (Ne.symm h34) (Ne.symm h06) (Ne.symm h16) (Ne.symm h26) (Ne.symm h36) h01 h02 h03 h12 h13 h23)))))
    · intro x6 x7 h06 h07 h16 h17 h26 h27 h36 h37 h46 h47 h56 h57 h67
      exact case23 x0 x1 x2 x3 x4 x5 x6 x7 h01 h02 h03 h04 h05 h06 h07 h12 h13 h14 h15 h16 h17 h23 h24 h25 h26 h27 h34 h35 h36 h37 h45 h46 h47 h56 h57 h67
  have s2_1: ∀ (x0 x1: ι), x0 ≠ x1 → ∀ (C D: Finset ι), C.card = 2 → D.card = 2 → P {x0,x1} {x0,x1} C D:= by
    intro x0 x1 h01 C D hc hd
    refine addEdge2 x0 x1 (fun E => P {x0,x1} {x0,x1} E D) ?_ ?_ ?_ ?_ C hc
    · exact s3_1 x0 x1 h01 D hd
    · intro x2 h02 h12
      exact s3_2 x0 x1 x2 h01 h02 h12 D hd
    · intro x2 h02 h12
      exact flip1 _ _ _ _ _ (flip0 _ _ _ _ _ (s3_2 x1 x0 x2 (Ne.symm h01) h12 h02 D hd))
    · intro x2 x3 h02 h03 h12 h13 h23
      exact s3_3 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 D hd
  have s2_2: ∀ (x0 x1 x2: ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → ∀ (C D: Finset ι), C.card = 2 → D.card = 2 → P {x0,x1} {x0,x2} C D:= by
    intro x0 x1 x2 h01 h02 h12 C D hc hd
    refine addEdge3 x0 x1 x2 (fun E => P {x0,x1} {x0,x2} E D) ?_ ?_ ?_ ?_ ?_ ?_ ?_ C hc
    · exact bc _ _ _ _ (s3_2 x0 x1 x2 h01 h02 h12 D hd)
    · exact ab _ _ _ _ (bc _ _ _ _ (s3_2 x0 x2 x1 h02 h01 (Ne.symm h12) D hd))
    · exact s3_5 x0 x1 x2 h01 h02 h12 D hd
    · intro x3 h03 h13 h23
      exact s3_4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 D hd
    · intro x3 h03 h13 h23
      exact s3_6 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 D hd
    · intro x3 h03 h13 h23
      exact ab _ _ _ _ (s3_6 x0 x2 x1 x3 h02 h01 h03 (Ne.symm h12) h23 h13 D hd)
    · intro x3 x4 h03 h04 h13 h14 h23 h24 h34
      exact s3_7 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 D hd
  have s2_3: ∀ (x0 x1 x2 x3: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → ∀ (C D: Finset ι), C.card = 2 → D.card = 2 → P {x0,x1} {x2,x3} C D:= by
    intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 C D hc hd
    refine addEdge4 x0 x1 x2 x3 (fun E => P {x0,x1} {x2,x3} E D) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ C hc
    · exact bc _ _ _ _ (s3_3 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 D hd)
    · exact bc _ _ _ _ (ab _ _ _ _ (s3_6 x0 x2 x1 x3 h02 h01 h03 (Ne.symm h12) h23 h13 D hd))
    · exact bc _ _ _ _ (ab _ _ _ _ (flip2 _ _ _ _ _ (s3_6 x0 x3 x1 x2 h03 h01 h02 (Ne.symm h13) (Ne.symm h23) h12 D hd)))
    · exact bc _ _ _ _ (ab _ _ _ _ (flip1 _ _ _ _ _ (s3_6 x1 x2 x0 x3 h12 (Ne.symm h01) h13 (Ne.symm h02) h23 h03 D hd)))
    · exact bc _ _ _ _ (ab _ _ _ _ (flip2 _ _ _ _ _ (flip1 _ _ _ _ _ (s3_6 x1 x3 x0 x2 h13 (Ne.symm h01) h12 (Ne.symm h03) (Ne.symm h23) h02 D hd))))
    · exact ab _ _ _ _ (bc _ _ _ _ (s3_3 x2 x3 x0 x1 h23 (Ne.symm h02) (Ne.symm h12) (Ne.symm h03) (Ne.symm h13) h01 D hd))
    · intro x4 h04 h14 h24 h34
      exact bc _ _ _ _ (s3_7 x0 x1 x4 x2 x3 h01 h04 h02 h03 h14 h12 h13 (Ne.symm h24) (Ne.symm h34) h23 D hd)
    · intro x4 h04 h14 h24 h34
      exact bc _ _ _ _ (flip0 _ _ _ _ _ (s3_7 x1 x0 x4 x2 x3 (Ne.symm h01) h14 h12 h13 h04 h02 h03 (Ne.symm h24) (Ne.symm h34) h23 D hd))
    · intro x4 h04 h14 h24 h34
      exact ab _ _ _ _ (bc _ _ _ _ (s3_7 x2 x3 x4 x0 x1 h23 h24 (Ne.symm h02) (Ne.symm h12) h34 (Ne.symm h03) (Ne.symm h13) (Ne.symm h04) (Ne.symm h14) h01 D hd))
    · intro x4 h04 h14 h24 h34
      exact ab _ _ _ _ (bc _ _ _ _ (flip0 _ _ _ _ _ (s3_7 x3 x2 x4 x0 x1 (Ne.symm h23) h34 (Ne.symm h03) (Ne.symm h13) h24 (Ne.symm h02) (Ne.symm h12) (Ne.symm h04) (Ne.symm h14) h01 D hd)))
    · intro x4 x5 h04 h05 h14 h15 h24 h25 h34 h35 h45
      exact s3_8 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 D hd
  have s1_1: ∀ (x0 x1: ι), x0 ≠ x1 → ∀ (B C D: Finset ι), B.card = 2 → C.card = 2 → D.card = 2 → P {x0,x1} B C D:= by
    intro x0 x1 h01 B C D hb hc hd
    refine addEdge2 x0 x1 (fun E => P {x0,x1} E C D) ?_ ?_ ?_ ?_ B hb
    · exact s2_1 x0 x1 h01 C D hc hd
    · intro x2 h02 h12
      exact s2_2 x0 x1 x2 h01 h02 h12 C D hc hd
    · intro x2 h02 h12
      exact flip0 _ _ _ _ _ (s2_2 x1 x0 x2 (Ne.symm h01) h12 h02 C D hc hd)
    · intro x2 x3 h02 h03 h12 h13 h23
      exact s2_3 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 C D hc hd
  obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp ha
  exact s1_1 i j ij B C D hb hc hd
end MOnine
end
section
open Finset
noncomputable section
namespace MOthree.Mark
variable {r n: ℕ}
abbrev Slot (r n: ℕ):= Fin r → Fin n
abbrev Pairs (r n: ℕ):= Fin r → Finset (Fin n)
def matching (P: Pairs r n): Prop:=
  (∀ i, (P i).card=2) ∧ ∀ i j, i ≠ j → Disjoint (P i) (P j)
def hit (s t: Slot r n) (P: Pairs r n): Prop:=
  matching P ∧ ∀ i, s i ∈ P i ∧ t i ∈ P i
def separated (s t: Slot r n): Prop:=
  ∀ i j, i ≠ j → Disjoint ({s i,t i}: Finset (Fin n)) {s j,t j}
def equalSlots (s t: Slot r n):= univ.filter (fun i => s i=t i)
def used (s t: Slot r n):= univ.biUnion (fun i => ({s i,t i}: Finset (Fin n)))
abbrev Fill (s t: Slot r n):= (↥(equalSlots s t) ↪ ↥((used s t)ᶜ: Finset (Fin n)))
lemma s_used (s t: Slot r n) (i: Fin r): s i ∈ used s t:=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_insert_self ..⟩
lemma t_used (s t: Slot r n) (i: Fin r): t i ∈ used s t:=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_insert_of_mem (mem_singleton_self _)⟩
lemma hit_sep {s t: Slot r n} {P: Pairs r n} (h: hit s t P): separated s t:= by
  intro i j hij
  exact (h.1.2 i j hij).mono (by simp [insert_subset_iff,h.2 i]) (by simp [insert_subset_iff,h.2 j])
def complete (s t: Slot r n) (f: Fill s t): Pairs r n:=
  fun i => if h: s i=t i then {s i,(f ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩).val} else {s i,t i}
lemma free (s t: Slot r n) (f: Fill s t) (i: ↥(equalSlots s t)) :
    (f i).val ∉ used s t:=
  mem_compl.mp (f i).property
lemma complete_mem {s t: Slot r n} {f: Fill s t} {i: Fin r} {x: Fin n}
    (h: x ∈ complete s t f i) :
    x ∈ ({s i,t i}: Finset (Fin n)) ∨
      ∃ hi: i ∈ equalSlots s t, x = (f ⟨i,hi⟩).val:= by
  unfold complete at h
  split at h
  next he =>
    rw [mem_insert, mem_singleton] at h
    rcases h with rfl|h
    · exact Or.inl (mem_insert_self ..)
    · exact Or.inr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,h⟩
  next => exact Or.inl h
lemma complete_hit {s t: Slot r n} (h: separated s t) (f: Fill s t) :
    hit s t (complete s t f):= by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    unfold complete
    split
    next he =>
      apply card_pair
      intro e
      exact free s t f ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩⟩ (e ▸ s_used s t i)
    next he => exact card_pair he
  · intro i j hij
    rw [disjoint_left]
    intro x hi hj
    rcases complete_mem hi with h₁|⟨h₁,rfl⟩ <;> rcases complete_mem hj with h₂|⟨h₂,he⟩
    · exact disjoint_left.mp (h i j hij) h₁ h₂
    · exact free s t f ⟨j,h₂⟩ (he ▸ (show x ∈ used s t from mem_biUnion.mpr ⟨i,mem_univ _,h₁⟩))
    · exact free s t f ⟨i,h₁⟩ (mem_biUnion.mpr ⟨j,mem_univ _,h₂⟩)
    · exact hij (congrArg Subtype.val (f.injective (Subtype.ext he)))
  · intro i
    unfold complete
    split
    next he => simp [he]
    next => simp
lemma complete_inj (s t: Slot r n): Function.Injective (complete s t):= by
  intro f g h
  ext i: 1
  apply Subtype.ext
  have hi:= (mem_filter.mp i.property).2
  have h' := congrFun h i.val
  unfold complete at h'
  rw [dif_pos hi,dif_pos hi] at h'
  have hf: (f i).val ∈ ({s i.val,(g i).val}: Finset (Fin n)):= by
    rw [← h']
    exact mem_insert_of_mem (mem_singleton_self _)
  rw [mem_insert,mem_singleton] at hf
  exact hf.resolve_left (fun e => free s t f i (e.symm ▸ s_used s t i.val))
end MOthree.Mark
end
end
section
open Finset
noncomputable section
namespace MOthree.Mark
variable {r n: ℕ}
lemma hit_complete {s t: Slot r n} {P: Pairs r n} (h: hit s t P) :
    ∃ f: Fill s t, complete s t f = P:= by
  have h1 (i: Fin r): ∃ q, (P i).erase (s i) = {q}:= by
    apply card_eq_one.mp
    rw [card_erase_of_mem (h.2 i).1,h.1.1 i]
  choose q hq using h1
  have hqm (i: Fin r): q i ≠ s i ∧ q i ∈ P i:= by
    exact mem_erase.mp (show q i ∈ (P i).erase (s i) by rw [hq]; simp)
  have hf (i: ↥(equalSlots s t)): q i.val ∉ used s t:= by
    intro hv
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hv
    rcases eq_or_ne i.val j with e|e
    · subst j
      simp [(mem_filter.mp i.property).2.symm,(hqm i).1] at hj
    · exact disjoint_left.mp (h.1.2 _ _ e) (hqm i).2
        ((show ({s j,t j}: Finset (Fin n)) ⊆ P j by simp [insert_subset_iff,h.2 j]) hj)
  let f: Fill s t:= {
    toFun:= fun i => ⟨q i,mem_compl.mpr (hf i)⟩
    inj' := by
      intro i j e
      have eq: q i=q j:= congrArg Subtype.val e
      apply Subtype.ext
      by_contra ne
      exact disjoint_left.mp (h.1.2 _ _ ne) (hqm i).2 (eq.symm ▸ (hqm j).2) }
  refine ⟨f,?_⟩
  funext i
  apply eq_of_subset_of_card_le
  · unfold complete
    split
    next =>
      change ({s i,q i}: Finset (Fin n)) ⊆ P i
      simp [insert_subset_iff,(h.2 i).1,(hqm i).2]
    next => simp [insert_subset_iff,h.2 i]
  · rw [(complete_hit (hit_sep h) f).1.1, h.1.1]
lemma used_card {s t: Slot r n} (h: separated s t) :
    (used s t).card + (equalSlots s t).card = 2*r:= by
  have g: (↑(univ: Finset (Fin r)): Set (Fin r)).PairwiseDisjoint
      (fun i => ({s i,t i}: Finset (Fin n))):= by
    intro i _ j _ hij; exact h i j hij
  unfold used equalSlots
  rw [card_biUnion g, ← show (∑ i, if s i=t i then (1:ℕ) else 0) =
    (univ.filter (fun i => s i=t i)).card by simpa using
      (sum_boole (R:=ℕ) (fun i => s i=t i) univ), ← sum_add_distrib]
  have hh (i: Fin r): ({s i,t i}: Finset (Fin n)).card +
      (if s i=t i then (1:ℕ) else 0) = 2:= by
    by_cases hi: s i=t i
    · simp [hi]
    · rw [card_pair hi, if_neg hi, add_zero]
  simp [hh,mul_comm]
open scoped Classical in
lemma count_hit {s t: Slot r n} (h: separated s t) :
    (univ.filter (hit s t)).card =
    (n+(equalSlots s t).card-2*r).descFactorial (equalSlots s t).card:= by
  classical
  let f: Fill s t → {P: Pairs r n // hit s t P}:=
    fun z => ⟨complete s t z,complete_hit h z⟩
  have bf: Function.Bijective f:= by
    refine ⟨fun i j h' => complete_inj _ _ (congrArg Subtype.val h'),?_⟩
    intro P
    obtain ⟨z,hz⟩ := hit_complete P.property
    exact ⟨z,Subtype.ext hz⟩
  rw [← Fintype.card_subtype, ← Fintype.card_congr (Equiv.ofBijective f bf),
    Fintype.card_embedding_eq, Fintype.card_coe,Fintype.card_coe,card_compl,Fintype.card_fin]
  have h1:= used_card h
  congr 1
  omega
end MOthree.Mark
end
end
section
open Finset
noncomputable section
namespace MOthree.Mark
variable {r n: ℕ}
def orient (P: Finset (Fin n)) (x: Fin n): ℝ:=
  if x ∈ P then (if ∃ z ∈ P, x<z then 1 else -1) else 0
lemma orient_prod {P: Finset (Fin n)} (hc: P.card=2) (i j: Fin n) :
    orient P i * orient P j =
      (if i=j then (1:ℝ) else -1) * (if i∈P ∧ j∈P then 1 else 0):= by
  by_cases hi: i∈P
  · by_cases hj: j∈P
    · by_cases ij: i=j
      · subst j
        simp only [orient,hi,if_true,and_self,mul_one]
        split <;> norm_num
      have he: ({i,j}: Finset (Fin n)) = P:= by
        apply eq_of_subset_of_card_le (by simp [insert_subset_iff,hi,hj])
        rw [card_pair ij,hc]
      rw [← he]
      rcases lt_or_gt_of_ne ij with h|h
      · simp [orient,ij,h,not_lt.mpr h.le]
      · simp [orient,ij,h,not_lt.mpr h.le]
    · simp [orient,hj]
  · simp [orient,hi]
def signRow (P: Pairs r n) (s: Slot r n): ℝ:=
  ∏ i, orient (P i) (s i)
open scoped Classical in
def kernel (s t: Slot r n): ℝ:=
  if separated s t then
    (-1:ℝ)^(r-(equalSlots s t).card) *
      ((n+(equalSlots s t).card-2*r).descFactorial (equalSlots s t).card: ℝ)
  else 0
lemma sign_coeff (s t: Slot r n) :
    ∏ i, (if s i=t i then (1:ℝ) else -1) =
    (-1:ℝ)^(r-(equalSlots s t).card):= by
  rw [prod_ite (fun _ => (1:ℝ)) (fun _ => (-1:ℝ)), prod_const_one, one_mul, prod_const]
  have e: (univ.filter (fun i => ¬s i=t i)) = (equalSlots s t)ᶜ:= by
    ext i; simp [equalSlots]
  rw [e,card_compl,Fintype.card_fin]
open scoped Classical in
lemma kernel_eq (s t: Slot r n) :
    kernel s t =
      ∑ P ∈ univ.filter (matching (r:=r) (n:=n)), signRow P s * signRow P t:= by
  classical
  have e (P: Pairs r n) :
      (if matching P then signRow P s * signRow P t else 0) =
        (-1:ℝ)^(r-(equalSlots s t).card) * (if hit s t P then 1 else 0):= by
    by_cases hP: matching P
    · rw [if_pos hP,signRow,signRow,← prod_mul_distrib]
      simp only [fun i => orient_prod (hP.1 i) (s i) (t i), prod_mul_distrib,
        sign_coeff,prod_boole,mem_univ,forall_const,hit,hP,true_and]
    · simp [hit,hP]
  rw [sum_filter]
  simp only [e,← mul_sum,sum_boole]
  unfold kernel
  split
  next h => rw [count_hit h]
  next h =>
    have ze: univ.filter (hit s t) = ∅ := by
      ext P
      simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      exact fun he => h (hit_sep he)
    rw [ze,card_empty,Nat.cast_zero,mul_zero]
end MOthree.Mark
end
end
section
open Finset
noncomputable section
namespace MOthree.Mark
variable {r n: ℕ}
open scoped Classical
abbrev Edge (n: ℕ):= Finset (Fin n)
abbrev Vec:= Fin 26 → ℝ
abbrev Block:= Fin 6 → Fin 6 → ℝ
def Positive (B: Block): Prop:=
  ∀ x: Fin 6 → ℝ, 0 ≤ ∑ i, ∑ j, B i j * x i * x j
def slots (r: ℕ) (E: Edge n): Finset (Slot r n):=
  univ.filter (fun s => Function.Injective s ∧ ∀ i, s i ∈ E)
lemma slots_mem {E: Edge n} {s: Slot r n} :
    s ∈ slots r E ↔ Function.Injective s ∧ ∀ i, s i ∈ E:= by simp [slots]
def masks (A: Edge n) (s: Slot r n):= ∑ i, if s i ∈ A then 2^i.val else 0
def index (r d a b: ℕ): Fin 6:=
  match r,d,min a b,max a b with
  | 0,2,_,_ => 0 | 0,3,_,_ => 1 | 0,_,_,_ => 2
  | 1,2,_,_ => 0 | 1,3,0,_ => 1 | 1,3,_,_ => 2 | 1,_,_,_ => 3
  | 2,2,_,_ => 0 | 2,3,1,2 => 1 | 2,3,1,_ => 2 | 2,3,_,_ => 3
  | 2,_,0,_ => 4 | 2,_,_,_ => 5
  | 3,3,3,5 => 0 | 3,3,3,_ => 1 | 3,3,_,_ => 2
  | 3,_,1,_ => 3 | 3,_,2,_ => 4 | 3,_,_,_ => 5
  | _,_,3,_ => 0 | _,_,5,_ => 1 | _,_,_,_ => 2
def role (A B: Edge n) (s: Slot r n): Fin 6:=
  index r (A ∪ B).card (masks A s) (masks B s)
lemma role_comm (A B: Edge n) (s: Slot r n): role A B s = role B A s:= by
  unfold role index
  rw [union_comm A B,min_comm (masks A s),max_comm (masks A s)]
def value (v: ℕ) (s t: Slot r n): ℝ:=
  if separated s t then
    (-1:ℝ)^(r-(equalSlots s t).card) *
      ((v+(equalSlots s t).card-2*r).descFactorial (equalSlots s t).card: ℝ)
  else 0
def gram (v r: ℕ) (H: Block) (A B C D: Edge n): ℝ:=
  ∑ s ∈ slots r (A ∪ B), ∑ t ∈ slots r (C ∪ D),
    H (role A B s) (role C D t) * value v s t
lemma gram_ab (v r: ℕ) (H: Block) (A B C D: Edge n) :
    gram v r H B A C D = gram v r H A B C D:= by
  unfold gram
  simp only [role_comm B A,union_comm B A]
lemma gram_cd (v r: ℕ) (H: Block) (A B C D: Edge n) :
    gram v r H A B D C = gram v r H A B C D:= by
  unfold gram
  simp only [role_comm D C,union_comm D C]
lemma value_swap (v: ℕ) (s t: Slot r n): value v s t = value v t s:= by
  have h: separated s t ↔ separated t s:= by
    unfold separated
    simp only [fun i => pair_comm (s i) (t i)]
  have g: equalSlots s t = equalSlots t s:= by
    ext i; simp [equalSlots,eq_comm]
  simp only [value,h,g]
lemma gram_swap (v r: ℕ) (H: Block) (hs: ∀ i j, H i j=H j i) (A B C D: Edge n) :
    gram v r H C D A B = gram v r H A B C D:= by
  unfold gram
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by rw [hs,value_swap]))
end MOthree.Mark
end
end
section
open Finset
noncomputable section
namespace MOthree.Mark
variable {r n: ℕ}
open scoped Classical
abbrev V6:= Fin 6 → ℝ
def bil (H: Block) (x y: V6):= ∑ i, ∑ j, H i j * x i * y j
lemma bil_left {ι: Type} (H: Block) (e: Finset ι) (x: ι → V6) (a: ι → ℝ) (y: V6) :
    bil H (fun i => ∑ p ∈ e, x p i*a p) y = ∑ p ∈ e, bil H (x p) y*a p:= by
  unfold bil
  simp only [mul_sum,sum_mul]
  rw [sum_comm (s:=e)]
  exact sum_congr rfl (fun i _ => by
    rw [sum_comm (s:=e)]
    exact sum_congr rfl (fun j _ => sum_congr rfl (fun p _ => by ring)))
lemma bil_right {ι: Type} (H: Block) (e: Finset ι) (x: ι → V6) (a: ι → ℝ) (y: V6) :
    bil H y (fun i => ∑ p ∈ e, x p i*a p) = ∑ p ∈ e, bil H y (x p)*a p:= by
  unfold bil
  simp only [mul_sum,sum_mul]
  rw [sum_comm (s:=e)]
  exact sum_congr rfl (fun i _ => by
    rw [sum_comm (s:=e)]
    exact sum_congr rfl (fun j _ => sum_congr rfl (fun p _ => by ring)))
def atom (A B: Edge n) (s: Slot r n): V6:=
  fun i => if i=role A B s then 1 else 0
def feature (P: Pairs r n) (A B: Edge n): V6:=
  fun i => ∑ s ∈ slots r (A ∪ B), atom A B s i * signRow P s
lemma gram_eq (r: ℕ) (H: Block) (A B C D: Edge n) :
    gram n r H A B C D =
      ∑ P ∈ univ.filter (matching (r:=r) (n:=n)),
        bil H (feature P A B) (feature P C D):= by
  have h (P: Pairs r n) :
      bil H (feature P A B) (feature P C D) =
      ∑ s ∈ slots r (A ∪ B), ∑ t ∈ slots r (C ∪ D),
        H (role A B s) (role C D t) * (signRow P s * signRow P t):= by
    unfold feature
    rw [bil_left H _ (atom A B) (signRow P)]
    refine sum_congr rfl (fun s _ => ?_)
    rw [bil_right H _ (atom C D) (signRow P),sum_mul]
    refine sum_congr rfl (fun t _ => ?_)
    simp [bil,atom]
    ring
  simp only [h]
  unfold gram
  rw [sum_comm (s:=univ.filter (matching (r:=r) (n:=n)))]
  refine sum_congr rfl (fun s _ => ?_)
  rw [sum_comm (s:=univ.filter (matching (r:=r) (n:=n)))]
  refine sum_congr rfl (fun t _ => ?_)
  rw [← mul_sum,← kernel_eq]
  rfl
def quad4 (E: Finset (Edge n)) (w: Edge n → ℝ) (G: Edge n → Edge n → Edge n → Edge n → ℝ):=
  ∑ A ∈ E, ∑ B ∈ E, ∑ C ∈ E, ∑ D ∈ E, G A B C D*w A*w B*w C*w D
lemma feature_pos (H: Block) (hH: Positive H) (E: Finset (Edge n))
    (w: Edge n → ℝ) (F: Edge n → Edge n → V6) :
    0 ≤ quad4 E w (fun A B C D => bil H (F A B) (F C D)):= by
  let y: Edge n → V6:= fun A i => ∑ B ∈ E, F A B i*w B
  have hp: 0 ≤ bil H (fun i => ∑ A ∈ E, y A i*w A) (fun i => ∑ A ∈ E, y A i*w A):= hH _
  rw [bil_left H E y w] at hp
  apply le_of_le_of_eq hp
  unfold quad4
  refine sum_congr rfl (fun A _ => ?_)
  unfold y
  rw [bil_left H E (F A) w, sum_mul]
  refine sum_congr rfl (fun B _ => ?_)
  rw [bil_right H E y w, sum_mul,sum_mul]
  refine sum_congr rfl (fun C _ => ?_)
  unfold y
  rw [bil_right H E (F C) w, sum_mul,sum_mul,sum_mul]
  exact sum_congr rfl (fun D _ => by ring)
lemma quad4_sum {ι: Type} (E: Finset (Edge n)) (w: Edge n → ℝ) (s: Finset ι)
    (g: ι → Edge n → Edge n → Edge n → Edge n → ℝ) :
    quad4 E w (fun A B C D => ∑ i ∈ s,g i A B C D) = ∑ i ∈ s, quad4 E w (g i):= by
  simp only [quad4,sum_mul]
  rw [sum_comm (s:=s)]
  refine sum_congr rfl (fun A _ => ?_)
  rw [sum_comm (s:=s)]
  refine sum_congr rfl (fun B _ => ?_)
  rw [sum_comm (s:=s)]
  refine sum_congr rfl (fun C _ => ?_)
  rw [sum_comm (s:=s)]
lemma gram_pos (r: ℕ) (H: Block) (hH: Positive H)
    (E: Finset (Edge n)) (w: Edge n → ℝ) :
    0 ≤ quad4 E w (gram n r H):= by
  have e: gram n r H = fun A B C D =>
      ∑ P ∈ univ.filter (matching (r:=r) (n:=n)),
        bil H (feature P A B) (feature P C D):= by
    funext A B C D; exact gram_eq r H A B C D
  rw [e,quad4_sum E w _ (fun P A B C D => bil H (feature P A B) (feature P C D))]
  exact sum_nonneg (fun P _ => feature_pos H hH E w (feature P))
end MOthree.Mark
end
end
section
open Finset
noncomputable section
namespace MOthree.Mark
variable {r n: ℕ}
open scoped Classical
variable {m: ℕ}
lemma value_inj (v: ℕ) (f: Fin m ↪ Fin n) (s t: Slot r m) :
    value v (f ∘ s) (f ∘ t) = value v s t:= by
  have eq: equalSlots (f ∘ s) (f ∘ t) = equalSlots s t:= by
    ext i; simp [equalSlots]
  have sep: separated (f ∘ s) (f ∘ t) ↔ separated s t:= by
    simp [separated,disjoint_insert_left,disjoint_singleton_left]
  simp only [value,eq,sep]
lemma role_inj (f: Fin m ↪ Fin n) (A B: Edge m) (s: Slot r m) :
    role (A.map f) (B.map f) (f ∘ s) = role A B s:= by
  simp [role, masks,← map_union]
lemma slots_inj (r: ℕ) (f: Fin m ↪ Fin n) (A: Edge m) :
    slots r (A.map f) = (slots r A).image (fun s => f ∘ s):= by
  ext t
  constructor
  · intro h
    obtain ⟨hi,hA⟩ := slots_mem.mp h
    have hE (i: Fin r): ∃ v ∈ A, f v = t i:= mem_map.mp (hA i)
    choose s hs he using hE
    have hij: Function.Injective s:= by
      intro i j eq
      exact hi (by rw [← he i,← he j,eq])
    exact mem_image.mpr ⟨s,slots_mem.mpr ⟨hij,hs⟩,funext he⟩
  · intro h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    obtain ⟨hi,hA⟩ := slots_mem.mp hs
    exact slots_mem.mpr ⟨f.injective.comp hi,fun i => mem_map.mpr ⟨s i,hA i,rfl⟩⟩
lemma gram_inj (v r: ℕ) (H: Block) (f: Fin m ↪ Fin n) (A B C D: Edge m) :
    gram v r H (A.map f) (B.map f) (C.map f) (D.map f) = gram v r H A B C D:= by
  have hi: Function.Injective (fun s: Slot r m => f ∘ s):= by
    intro s t h
    exact funext (fun i => f.injective (congrFun h i))
  simp only [gram,← map_union,slots_inj,sum_image hi.injOn,value_inj,role_inj]
end MOthree.Mark
end
end
section
open Finset
noncomputable section
namespace MOthree.Mark
variable {r n: ℕ}
def consS (x: Fin n) (s: Slot r n): Slot (r+1) n:=
  Fin.cons (α:=fun _ => Fin n) x s
def arrange: (r: ℕ) → List (Fin n) → List (Slot r n)
  | 0, _ => [Fin.elim0]
  | r+1, xs => xs.flatMap (fun x => (arrange r (xs.erase x)).map (consS x))
lemma consS_zero (x: Fin n) (s: Slot r n): consS x s 0 = x:= rfl
lemma consS_succ (x: Fin n) (s: Slot r n) (i: Fin r): consS x s i.succ = s i:= rfl
lemma arrange_nodup (r: ℕ) {xs: List (Fin n)} (hx: xs.Nodup) :
    (arrange r xs).Nodup:= by
  induction r generalizing xs with
  | zero => simp [arrange]
  | succ r ih =>
    rw [arrange,List.nodup_flatMap]
    constructor
    · intro x _
      apply List.Nodup.map _ (ih (hx.erase x))
      intro s t e
      exact funext (fun i => congrFun e i.succ)
    · refine hx.imp ?_
      intro x y h
      intro s a b
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp a
      obtain ⟨v,_,e⟩ := List.mem_map.mp b
      exact h (congrFun e.symm 0)
lemma arrange_mem {r: ℕ} {xs: List (Fin n)} (hx: xs.Nodup) (s: Slot r n) :
    s ∈ arrange r xs ↔ Function.Injective s ∧ ∀ i, s i ∈ xs:= by
  induction r generalizing xs with
  | zero =>
    have h0: s=Fin.elim0:= by funext i; exact Fin.elim0 i
    exact ⟨fun _ => ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun _ => by simp [h0,arrange]⟩
  | succ r ih =>
    rw [arrange,List.mem_flatMap]
    constructor
    · rintro ⟨x,hx',hs⟩
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
      obtain ⟨hi,hj⟩ := (ih (hx.erase x) t).mp ht
      have hh (i: Fin r): t i ≠ x ∧ t i ∈ xs:= hx.mem_erase_iff.mp (hj i)
      constructor
      · intro i j
        refine Fin.cases ?_ (fun p => ?_) i <;> refine Fin.cases ?_ (fun q => ?_) j
        · exact fun _ => rfl
        · exact fun e => False.elim ((hh q).1 e.symm)
        · exact fun e => False.elim ((hh p).1 e)
        · exact fun e => congrArg Fin.succ (hi e)
      · intro i
        exact Fin.cases hx' (fun p => (hh p).2) i
    · rintro ⟨hi,hj⟩
      refine ⟨s 0,hj _,List.mem_map.mpr ⟨fun i => s i.succ,?_,?_⟩⟩
      · refine (ih (hx.erase (s 0)) _).mpr ⟨?_,?_⟩
        · intro i j e
          exact Fin.succ_injective r (hi e)
        · intro i
          exact hx.mem_erase_iff.mpr ⟨fun e => Fin.succ_ne_zero i (hi e),hj _⟩
      · funext i
        exact Fin.cases rfl (fun _ => rfl) i
lemma arrange_slots (r: ℕ) {xs: List (Fin n)} (hx: xs.Nodup) :
    (arrange r xs).toFinset = slots r xs.toFinset:= by
  ext s
  simp [arrange_mem hx,slots_mem]
end MOthree.Mark
end
end
section
open Finset
noncomputable section
namespace MOthree.Mark
variable {r n: ℕ}
def bump {α: Type} [DecidableEq α] (x: α): List (α × ℕ) → List (α × ℕ)
  | [] => [(x,1)]
  | (k,m)::t => if x=k then (k,m+1)::t else (k,m)::bump x t
def freq {α: Type} [DecidableEq α] (xs: List α): List (α × ℕ):=
  xs.foldr bump []
def total {α: Type} (f: α → ℝ) (b: List (α × ℕ)): ℝ:=
  (b.map (fun p => (p.2:ℝ)*f p.1)).sum
lemma bump_total {α: Type} [DecidableEq α] (x: α) (f: α → ℝ)
    (b: List (α × ℕ)) :
    total f (bump x b) = f x + total f b:= by
  unfold total
  induction b with
  | nil => simp [bump]
  | cons p l ih =>
    rcases p with ⟨k,m⟩
    by_cases h: x=k
    · subst k
      simp [bump,add_mul,add_comm,add_assoc,add_left_comm]
    · simp only [bump,if_neg h,List.map_cons,List.sum_cons,ih]
      ring
lemma freq_total {α: Type} [DecidableEq α] (f: α → ℝ) (xs: List α) :
    total f (freq xs) = (xs.map f).sum:= by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show freq (x::xs) = bump x (freq xs) from rfl,bump_total,ih]
    simp
lemma flat_total {α β: Type} (xs: List α) (g: α → List β) (f: β → ℝ) :
    ((xs.flatMap g).map f).sum = (xs.map (fun a => ((g a).map f).sum)).sum:= by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]
abbrev Tag:= Fin 6 × Fin 6 × ℕ
def compatible (s t: Slot r n): Bool:=
  (List.finRange r).all (fun i => (List.finRange r).all (fun j =>
    i==j || (s i != s j && s i != t j && t i != s j && t i != t j)))
lemma compatible_eq (s t: Slot r n): compatible s t = true ↔ separated s t:= by
  simp only [compatible,List.all_eq_true,List.mem_finRange,forall_const,Bool.or_eq_true,
    Bool.and_eq_true,beq_iff_eq,bne_iff_ne,separated]
  constructor
  · intro h i j hij
    obtain ⟨⟨⟨e,f⟩,g⟩,k⟩ := (h i j).resolve_left hij
    simp [Ne.symm e,Ne.symm f,Ne.symm g,Ne.symm k]
  · intro h i j
    rcases eq_or_ne i j with e|e
    · exact Or.inl e
    · have d:= h i j e
      simp at d
      exact Or.inr ⟨⟨⟨Ne.symm d.1.1,Ne.symm d.2.1⟩,Ne.symm d.1.2⟩,Ne.symm d.2.2⟩
def neqSlots (s t: Slot r n):= ((List.finRange r).filter (fun i => s i==t i)).length
lemma neqSlots_eq (s t: Slot r n): neqSlots s t = (equalSlots s t).card:= by
  unfold neqSlots
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange r).filter (fun i => s i==t i))]
  congr 1
  ext i; simp [equalSlots]
def contribution (r v: ℕ) (H: Block) (p: Tag):=
  H p.1 p.2.1 * ((-1:ℝ)^(r-p.2.2) * ((v+p.2.2-2*r).descFactorial p.2.2: ℝ))
def atomList (A B C D: Edge n) (s t: Slot r n): List Tag:=
  if compatible s t then [(role A B s,role C D t,neqSlots s t)] else []
def marks (r: ℕ) (A B C D: Edge n) (xs ys: List (Fin n)): List (Tag × ℕ):=
  freq ((arrange r xs).flatMap fun s =>
    (arrange r ys).flatMap fun t => atomList A B C D s t)
lemma point_total (r v: ℕ) (H: Block) (A B C D: Edge n) (s t: Slot r n) :
    ((atomList A B C D s t).map (contribution r v H)).sum =
      H (role A B s) (role C D t) * value v s t:= by
  classical
  by_cases h: separated s t <;>
    simp [atomList,compatible_eq,h,contribution,neqSlots_eq,value]
lemma marks_eq (r v: ℕ) (H: Block) (A B C D: Edge n)
    (xs ys: List (Fin n)) (hx: xs.Nodup) (hy: ys.Nodup)
    (ex: xs.toFinset=A∪B) (ey: ys.toFinset=C∪D) :
    gram v r H A B C D =
      total (contribution r v H) (marks r A B C D xs ys):= by
  unfold gram marks
  rw [← ex,← ey,← arrange_slots r hx,← arrange_slots r hy,
      List.sum_toFinset _ (arrange_nodup r hx),freq_total,flat_total]
  simp only [flat_total,point_total,List.sum_toFinset _ (arrange_nodup r hy)]
end MOthree.Mark
end
end
section
open Finset
noncomputable section
namespace MOthree.Mark
variable {r n: ℕ}
abbrev Row:= List ℤ
abbrev RSeq:= ℕ → ℝ
abbrev Sparse:= List (ℕ × ℤ)
def sh (x: RSeq): RSeq:= fun i => x (i+1)
def dot: Row → RSeq → ℝ
  | [], _ => 0
  | z::zs, x => z*x 0 + dot zs (sh x)
def plus: Row → Row → Row
  | [], ys => ys
  | xs, [] => xs
  | x::xs,y::ys => (x+y)::plus xs ys
def scale (c: ℤ) (zs: Row):= zs.map (c*·)
def unit: ℕ → Row
  | 0 => [1]
  | i+1 => 0::unit i
lemma dot_unit (i: ℕ) (x: RSeq): dot (unit i) x = x i:= by
  induction i generalizing x with
  | zero => simp [unit,dot]
  | succ i ih => simp [unit,dot,ih,sh]
lemma dot_scale (c: ℤ) (zs: Row) (x: RSeq) :
    dot (scale c zs) x = c*dot zs x:= by
  unfold scale
  induction zs generalizing x with
  | nil => simp [dot]
  | cons z zs ih =>
    simp only [List.map_cons,dot,ih,Int.cast_mul]
    ring
lemma dot_plus (zs ws: Row) (x: RSeq) :
    dot (plus zs ws) x = dot zs x + dot ws x:= by
  induction zs generalizing ws x with
  | nil => simp [plus,dot]
  | cons z zs ih =>
    cases ws with
    | nil => simp [plus,dot]
    | cons w ws =>
      simp only [plus,dot,ih,Int.cast_add]
      ring
def project (M: ℕ → Row): Sparse → Row
  | [] => []
  | (k,c)::qs => plus (scale c (M k)) (project M qs)
def lin (x: RSeq) (a: Sparse):=
  (a.map (fun t => (t.2:ℝ)*x t.1)).sum
lemma dot_project (M: ℕ → Row) (a: Sparse) (x: RSeq) :
    dot (project M a) x = lin (fun i => dot (M i) x) a:= by
  unfold lin
  induction a with
  | nil => rfl
  | cons p qs ih =>
    rcases p with ⟨k,c⟩
    rw [project,dot_plus,dot_scale,ih]
    rfl
lemma dot_lin (a: Sparse) (x: RSeq): dot (project unit a) x = lin x a:= by
  simp only [dot_project,dot_unit]
lemma lin_sum (x: RSeq) {α: Type} (g: α → Sparse) (a: List α) :
    lin x (a.flatMap g) = (a.map (fun p => lin x (g p))).sum:= by
  unfold lin
  exact flat_total _ _ _
lemma lin_add (x: RSeq) (a b: Sparse) :
    lin x (a++b) = lin x a + lin x b:= by simp [lin]
def times (c: ℤ) (a: Sparse): Sparse:=
  a.map (fun t => (t.1,c*t.2))
lemma lin_times (x: RSeq) (c: ℤ) (a: Sparse) :
    lin x (times c a) = c*lin x a:= by
  simp only [lin,times,List.map_map,Function.comp_def,Int.cast_mul,mul_assoc]
  rw [List.sum_map_mul_left]
def candidate (M: ℕ → Row) (d: ℤ) (x: RSeq): RSeq:=
  fun i => dot (M i) x / d
lemma lin_candidate (M: ℕ → Row) (d: ℤ) (a: Sparse) (x: RSeq) :
    lin (candidate M d x) a = dot (project M a) x / d:= by
  rw [dot_project,div_eq_mul_inv]
  simp only [lin,candidate,div_eq_mul_inv,← mul_assoc]
  rw [List.sum_map_mul_right]
end MOthree.Mark
end
end
section
noncomputable section
namespace MOtie
def score (p h A B C: ℝ) (i: ℕ): ℝ:=
  (i.choose 2: ℝ)*A + i*(p+h)*B + (p+h)*(p+2*h)*C
def profile {n: ℕ} (S: Finset (Fin n)) (h A B C: ℝ) (e: Finset (Fin n)): ℝ:=
  if e ⊆ S then A+2*h*B+2*h^2*C
  else if Disjoint e S then 2*h^2*C else h*B+2*h^2*C
def triMoment (p h A B C: ℝ) (q: ℕ): ℝ:=
  let F:= score p h A B C
  (1-p)*(1-p-h)*(1-p-2*h)/((p+h)*(p+2*h))*(F 0)^q +
    3*(1-p)*(1-p-h)/(p+h)*(F 1)^q + 3*(1-p)*(F 2)^q + p*(F 3)^q
end MOtie
end
end
section
noncomputable section
namespace MOtie
open Finset
def qLaw (p h: ℝ) (r: ℕ): ℝ:= ∏ i ∈ range (r-2), (p - i*h)/(1 - i*h)
def form2 {n: ℕ} (p h: ℝ) (w: Finset (Fin n) → ℝ): ℝ:=
  let E:= (univ: Finset (Fin n)).powersetCard 2
  ∑ a ∈ E, ∑ b ∈ E, qLaw p h (a ∪ b).card * w a * w b
def form4 {n: ℕ} (p h: ℝ) (w: Finset (Fin n) → ℝ): ℝ:=
  let E:= (univ: Finset (Fin n)).powersetCard 2
  ∑ a ∈ E, ∑ b ∈ E, ∑ c ∈ E, ∑ d ∈ E,
    qLaw p h ((a ∪ b) ∪ (c ∪ d)).card * w a * w b * w c * w d
end MOtie
end
end
section
noncomputable section
namespace MOtie
open Finset MOthree.Mark
def weight (h: ℝ) (r j: ℕ):=
  (-h)^(r-j) * ∏ i ∈ range j, (1+((3:ℝ)-2*r+i)*h)
open scoped Classical in
def K {r m: ℕ} (h: ℝ) (s t: Slot r m): ℝ:=
  if separated s t then weight h r (equalSlots s t).card else 0
def kernel4 {m: ℕ} (h: ℝ) (H: ℕ → Block) (a b c d: Edge m): ℝ:=
  ∑ r ∈ range 5, ∑ s ∈ slots r (a ∪ b), ∑ t ∈ slots r (c ∪ d),
    H r (role a b s) (role c d t) * K h s t
def difference {m: ℕ} (p h L: ℝ) (H: ℕ → Block) (a b c d: Edge m):=
  L*qLaw p h (a ∪ b).card*qLaw p h (c ∪ d).card -
    qLaw p h ((a ∪ b) ∪ (c ∪ d)).card - kernel4 h H a b c d
def certified (p h L: ℝ): Prop:=
  ∃ H: ℕ → Block, (∀ r, r < 5 → Positive (H r)) ∧
    ∀ a b c d: Edge 8, a.card = 2 → b.card = 2 → c.card = 2 → d.card = 2 →
      difference p h L H a b c d + difference p h L H a c b d +
        difference p h L H a d b c = 0
def chart (p h L: ℝ): Prop:=
  L = 1 ∨ ∃ B C: ℝ, 0 < triMoment p h 1 B C 2 ∧
    L = triMoment p h 1 B C 4 / (triMoment p h 1 B C 2)^2
def compactTransition: Prop:=
  ∀ p h: ℝ, 0 ≤ h → h ≤ 1/12 → 2*h ≤ p → p ≤ 1/6 → 1 ≤ 9*p+3*h →
    ∃ L: ℝ, chart p h L ∧ certified p h L
end MOtie
end
end
section
noncomputable section
namespace MOtie
open Finset MOthree.Mark
variable {m n r: ℕ}
lemma shifted_factor (h: ℝ) (hn: 2*r ≤ n) (hh: ((n:ℝ)-2)*h=1) (j: ℕ) :
    h^j*((n+j-2*r).descFactorial j: ℝ) =
      ∏ i ∈ range j, (1+((3:ℝ)-2*r+i)*h):= by
  induction j with
  | zero => simp
  | succ j ih =>
    have hn' : n + (j + 1) - 2*r = (n+j-2*r)+1:= by omega
    have he: h*((n+j-2*r+1:ℕ):ℝ) = 1+((3:ℝ)-2*r+j)*h:= by
      rw [Nat.cast_add,Nat.cast_sub (by omega: 2*r ≤ n+j)]
      push_cast
      linarith only [hh]
    rw [prod_range_succ,← ih,← he,hn',Nat.succ_descFactorial_succ,Nat.cast_mul,pow_succ]
    ring
lemma scale_value (h: ℝ) (hn: 2*r ≤ n) (hh: ((n:ℝ)-2)*h=1) (s t: Slot r m) :
    K h s t = h^r*value n s t:= by
  classical
  have hle: (equalSlots s t).card ≤ r:= by
    simpa using (card_le_univ (equalSlots s t))
  unfold K value
  by_cases hs: separated s t
  · rw [if_pos hs,if_pos hs,weight,← shifted_factor h hn hh]
    have hp:= pow_add h (r-(equalSlots s t).card) (equalSlots s t).card
    rw [Nat.sub_add_cancel hle] at hp
    rw [hp,show -h=(-1:ℝ)*h by ring,mul_pow]
    ring
  · rw [if_neg hs,if_neg hs,mul_zero]
lemma kernel_scaled (h: ℝ) (hn: 8 ≤ n) (hh: ((n:ℝ)-2)*h=1) (H: ℕ → Block)
    (a b c d: Edge m) :
    kernel4 h H a b c d = ∑ r ∈ range 5, h^r*gram n r (H r) a b c d:= by
  unfold kernel4 gram
  refine sum_congr rfl fun i hi => ?_
  have hp:= mem_range.mp hi
  simp only [scale_value h (show 2*i ≤ n by omega) hh,mul_sum,mul_left_comm]
lemma diff_map (p h L: ℝ) (hn: 8 ≤ n) (hh: ((n:ℝ)-2)*h=1)
    (H: ℕ → Block) (f: Fin m ↪ Fin n) (a b c d: Edge m) :
    difference p h L H (a.map f) (b.map f) (c.map f) (d.map f) =
      difference p h L H a b c d:= by
  simp only [difference,kernel_scaled h hn hh,← map_union,card_map,gram_inj]
lemma supported (a b c d: Edge n) (hn: 8 ≤ n)
    (ha: a.card=2) (hb: b.card=2) (hc: c.card=2) (hd: d.card=2) :
    ∃ (f: Fin 8 ↪ Fin n) (A B C D: Edge 8),
      A.map f = a ∧ B.map f = b ∧ C.map f = c ∧ D.map f = d:= by
  let U:= (a ∪ b) ∪ (c ∪ d)
  have hU: U.card ≤ 8:= by
    unfold U
    have h1:= card_union_le (a ∪ b) (c ∪ d)
    have h2:= card_union_le a b
    have h3:= card_union_le c d
    omega
  obtain ⟨V,hUV,_,hV⟩ := exists_subsuperset_card_eq (subset_univ U) hU
    (by simpa using hn)
  let g:= (equivFinOfCardEq hV).symm
  let f:= g.toEmbedding.trans (Function.Embedding.subtype _)
  have pull (a: Edge n) (ha: a ⊆ U) :
      ∃ A: Edge 8, A.map f = a:= by
    refine ⟨univ.filter (fun i => f i ∈ a),?_⟩
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      exact (mem_filter.mp hj).2
    · intro hi
      obtain ⟨j,hj⟩ := g.surjective ⟨i,hUV (ha hi)⟩
      have he: f j = i:= congrArg Subtype.val hj
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,he.symm ▸ hi⟩,he⟩
  obtain ⟨A,hA⟩ := pull a (by unfold U; exact (subset_union_left).trans subset_union_left)
  obtain ⟨B,hB⟩ := pull b (by unfold U; exact (subset_union_right).trans subset_union_left)
  obtain ⟨C,hC⟩ := pull c (by unfold U; exact (subset_union_left).trans subset_union_right)
  obtain ⟨D,hD⟩ := pull d (by unfold U; exact (subset_union_right).trans subset_union_right)
  exact ⟨f,A,B,C,D,hA,hB,hC,hD⟩
end MOtie
end
end
section
noncomputable section
namespace MOtie
open Finset MOthree.Mark
variable {n: ℕ}
abbrev Quart (n: ℕ):= Edge n → Edge n → Edge n → Edge n → ℝ
lemma swap23 (E: Finset (Edge n)) (w: Edge n → ℝ) (F: Quart n) :
    quad4 E w (fun a b c d => F a c b d) = quad4 E w F:= by
  unfold quad4
  refine sum_congr rfl (fun a _ => ?_)
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring)))
lemma rotate234 (E: Finset (Edge n)) (w: Edge n → ℝ) (F: Quart n) :
    quad4 E w (fun a b c d => F a d b c) = quad4 E w F:= by
  unfold quad4
  refine sum_congr rfl (fun a _ => ?_)
  calc
    _ = ∑ b ∈ E, ∑ d ∈ E, ∑ c ∈ E, F a d b c*w a*w b*w c*w d:=
      sum_congr rfl (fun _ _ => sum_comm)
    _ = _:= by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring)))
lemma quad4_zero (E: Finset (Edge n)) (w: Edge n → ℝ) (F: Quart n)
    (h: ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E, ∀ d ∈ E, F a b c d+F a c b d+F a d b c=0) :
    quad4 E w F = 0:= by
  have hz: quad4 E w (fun a b c d => F a b c d+F a c b d+F a d b c) = 0:= by
    refine sum_eq_zero (fun a ha => sum_eq_zero (fun b hb => sum_eq_zero (fun c hc =>
      sum_eq_zero (fun d hd => ?_))))
    dsimp only
    rw [h a ha b hb c hc d hd]
    ring
  have h1:= swap23 E w F
  have h2:= rotate234 E w F
  simp only [quad4,add_mul,sum_add_distrib] at hz h1 h2 ⊢
  linarith only [hz,h1,h2]
def quad2 (E: Finset (Edge n)) (z: Edge n → ℝ) (F: Edge n → Edge n → ℝ):=
  ∑ A ∈ E, ∑ B ∈ E, F A B*z A*z B
lemma split4 (E: Finset (Edge n)) (z: Edge n → ℝ)
    (F: Edge n → Edge n → ℝ) (l: ℝ) :
    quad4 E z (fun a b c d => l*F a b*F c d) = l*(quad2 E z F)^2:= by
  unfold quad4 quad2
  rw [pow_two]
  simp only [mul_sum,sum_mul]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ =>
    sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))))
lemma compact_bound (hn: 8 ≤ n) (p h L: ℝ) (hh: h=1/((n:ℝ)-2))
    (cert: certified p h L) (w: Finset (Fin n) → ℝ) :
    form4 p h w ≤ L*(form2 p h w)^2:= by
  obtain ⟨H,hH,hF⟩ := cert
  have hn' : (8:ℝ) ≤ n:= by exact_mod_cast hn
  have ph: 0 < (n:ℝ)-2:= by linarith only [hn']
  have hr: 0 ≤ h:= hh.symm ▸ (one_div_nonneg.mpr ph.le)
  have hx: ((n:ℝ)-2)*h=1:= by rw [hh]; exact mul_one_div_cancel ph.ne'
  let E:= (univ: Edge n).powersetCard 2
  have hz: quad4 E w (difference p h L H) = 0:= by
    refine quad4_zero E w _ ?_
    intro a ha b hb c hc d hd
    obtain ⟨f,A,B,C,D,rfl,rfl,rfl,rfl⟩ := supported a b c d hn
      (mem_powersetCard.mp ha).2 (mem_powersetCard.mp hb).2
      (mem_powersetCard.mp hc).2 (mem_powersetCard.mp hd).2
    simp only [diff_map p h L hn hx]
    exact hF A B C D (by simpa using (mem_powersetCard.mp ha).2)
      (by simpa using (mem_powersetCard.mp hb).2)
      (by simpa using (mem_powersetCard.mp hc).2)
      (by simpa using (mem_powersetCard.mp hd).2)
  have hp: 0 ≤ quad4 E w (kernel4 h H):= by
    have he: kernel4 (m:=n) h H =
        fun a b c d => ∑ r ∈ range 5, h^r*gram n r (H r) a b c d:= by
      funext a b c d
      exact kernel_scaled h hn hx H a b c d
    rw [he,quad4_sum E w _ (fun r a b c d => h^r*gram n r (H r) a b c d)]
    refine sum_nonneg (fun r hr' => ?_)
    have hm:= mul_nonneg (pow_nonneg hr r) (gram_pos r (H r) (hH r (mem_range.mp hr')) E w)
    simpa only [quad4,mul_sum,mul_assoc] using hm
  have he: L*(form2 p h w)^2 - form4 p h w - quad4 E w (kernel4 h H) = 0:= by
    change L*(quad2 E w (fun a b => qLaw p h (a∪b).card))^2 -
      form4 p h w - quad4 E w (kernel4 h H) = 0
    rw [← split4]
    simpa only [quad4,difference,form4,E,sub_mul,sum_sub_distrib] using hz
  linarith only [he,hp]
end MOtie
end
end
section
namespace MOtie.Packed
open Finset
abbrev Vec:= ℕ → ℕ
def base: ℕ:= 2^128
def half: ℕ:= 2^127
def cap: ℕ:= 2^60
def scale: ℕ:= 2^44
def length: ℕ:= 97
def live (i: ℕ): Bool:= decide (i / 7 ≤ 6 ∧ i % 7 ≤ i / 7)
def trim (f: Vec): Vec:= fun i => if live i then f i else 0
def mass (f: Vec): ℕ:= ∑ i ∈ range length, f i
def small (f: Vec): Prop:= ∀ i < length, f i < half
def fits (f: Vec): Prop:= ∀ i < length, f i < base
def clean (f: Vec): Prop:= ∀ i < length, live i = false → f i = 0
def packN: ℕ → Vec → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + base * packN n (fun i => f (i+1))
def pack (f: Vec): ℕ:= packN length f
def digit (p i: ℕ): ℕ:= (p / base^i) % base
lemma base_pos: 0 < base:= by decide
lemma base_eq: base = 2 * half:= by decide
lemma half_pos: 0 < half:= by decide
lemma half_lt: half < base:= by decide
lemma cap_lt: cap < half:= by decide
lemma max_mass: cap*cap < half:= by decide
lemma step_pos: 0 < scale:= by decide
lemma packN_sum (n: ℕ) (f: Vec) :
    packN n f = ∑ i ∈ range n, f i * base^i:= by
  induction n generalizing f with
  | zero => simp [packN]
  | succ n ih =>
    rw [packN, sum_range_succ', ih, Finset.mul_sum, pow_zero, mul_one, add_comm]
    congr 1
    exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
lemma pack_sum (f: Vec): pack f = ∑ i ∈ range length, f i * base^i:=
  packN_sum _ _
lemma pack_zero: pack (fun _ => 0) = 0:= by simp [pack_sum]
lemma pack_ext {f g: Vec} (h: ∀ i < length, f i = g i): pack f = pack g:= by
  rw [pack_sum, pack_sum]
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]
lemma pack_add (f g: Vec): pack f + pack g = pack (fun i => f i + g i):= by
  simp only [pack_sum, add_mul, sum_add_distrib]
lemma pack_mul (n: ℕ) (f: Vec): pack f * n = pack (fun i => f i * n):= by
  simp only [pack_sum, sum_mul]
  exact sum_congr rfl fun i _ => by ring
lemma pack_sub {f g: Vec} (h: ∀ i < length, g i ≤ f i) :
    pack f - pack g = pack (fun i => f i - g i):= by
  have he: pack f = pack (fun i => f i - g i) + pack g:= by
    rw [pack_add]
    exact pack_ext fun i hi => (Nat.sub_add_cancel (h i hi)).symm
  rw [he, Nat.add_sub_cancel]
lemma pack_div {f: Vec} {d: ℕ} (hd: 0 < d) (h: ∀ i < length, d ∣ f i) :
    pack f / d = pack (fun i => f i / d):= by
  have he: pack f = pack (fun i => f i / d) * d:= by
    rw [pack_mul]
    exact pack_ext fun i hi => (Nat.div_mul_cancel (h i hi)).symm
  rw [he, Nat.mul_div_cancel _ hd]
lemma mass_add (f g: Vec): mass (fun i => f i + g i) = mass f + mass g:= by
  simp only [mass, sum_add_distrib]
lemma mass_mul (n: ℕ) (f: Vec): mass (fun i => f i * n) = mass f * n:= by
  simp only [mass, sum_mul]
lemma le_mass (f: Vec) {i: ℕ} (hi: i < length): f i ≤ mass f:=
  single_le_sum (f:= f) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
lemma mass_small {f: Vec} (h: mass f < half): small f:=
  fun _ hi => lt_of_le_of_lt (le_mass f hi) h
lemma small.fits {f: Vec} (h: small f): fits f:= fun i hi => (h i hi).trans half_lt
lemma pack_mod_rec (n: ℕ) (f: Vec) :
    packN n f % (base-1) = (∑ i ∈ range n, f i) % (base-1):= by
  have he: base % (base-1) = 1:= by decide
  induction n generalizing f with
  | zero => simp [packN]
  | succ n ih =>
    rw [packN, sum_range_succ', Nat.add_comm _ (f 0), Nat.add_mod, Nat.mul_mod, he, one_mul, ih,
      Nat.mod_mod, ← Nat.add_mod]
lemma pack_mod {f: Vec} (h: mass f < base-1): pack f % (base-1) = mass f:=
  (pack_mod_rec length f).trans (Nat.mod_eq_of_lt h)
lemma mass_pair {f g: Vec} (h: mass f + mass g < half) :
    (pack f + pack g) % (base-1) = mass f + mass g:= by
  rw [pack_add, pack_mod, mass_add]
  rw [mass_add]
  exact h.trans (by decide)
lemma low_mod (x y: ℕ) (hx: x < base): (x + base*y) % base = x:= by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
lemma high_div (x y: ℕ) (hx: x < base): (x + base*y) / base = y:= by
  rw [Nat.add_mul_div_left _ _ base_pos, Nat.div_eq_of_lt hx, zero_add]
lemma packN_digit {n: ℕ} (f: Vec) (h: ∀ i < n, f i < base)
    (i: ℕ) (hi: i < n): digit (packN n f) i = f i:= by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [digit, packN, pow_zero, Nat.div_one]
      exact low_mod _ _ (h 0 (by omega))
    | succ i =>
      rw [digit, packN, pow_succ', ← Nat.div_div_eq_div_mul, high_div _ _ (h 0 (by omega))]
      exact ih (fun j => f (j+1)) (fun j hj => h _ (by omega)) i (by omega)
lemma digit_pack {f: Vec} (hf: fits f) {i: ℕ} (hi: i < length) :
    digit (pack f) i = f i:=
  packN_digit f hf i hi
lemma and_digits (x y z w: ℕ) (hx: x < base) (hz: z < base) :
    (x + base*y) &&& (z + base*w) = (x &&& z) + base * (y &&& w):= by
  have hm: ((x + base*y) &&& (z + base*w)) % base = (x &&& z):= by
    rw [show ((x + base*y) &&& (z + base*w)) % base =
      ((x + base*y) % base) &&& ((z + base*w) % base) from Nat.and_mod_two_pow,
      low_mod _ _ hx, low_mod _ _ hz]
  have hd: ((x + base*y) &&& (z + base*w)) / base = (y &&& w):= by
    rw [show ((x + base*y) &&& (z + base*w)) / base =
      ((x + base*y) / base) &&& ((z + base*w) / base) from Nat.and_div_two_pow,
      high_div _ _ hx, high_div _ _ hz]
  rw [← hm, ← hd, Nat.mod_add_div]
lemma packN_and {n: ℕ} {f g: Vec} (hf: ∀ i < n, f i < base) (hg: ∀ i < n, g i < base) :
    packN n f &&& packN n g = packN n (fun i => f i &&& g i):= by
  induction n generalizing f g with
  | zero => simp [packN]
  | succ n ih =>
    rw [packN, packN, packN, and_digits _ _ _ _ (hf 0 (by omega)) (hg 0 (by omega))]
    rw [ih (f:= fun i => f (i+1)) (g:= fun i => g (i+1))
      (fun i hi => hf _ (by omega)) (fun i hi => hg _ (by omega))]
lemma pack_and {f g: Vec} (hf: fits f) (hg: fits g) :
    pack f &&& pack g = pack (fun i => f i &&& g i):=
  packN_and hf hg
end MOtie.Packed
end
section
namespace MOtie.Packed
open Finset
lemma and_flag {x n: ℕ} (hx: x < 2 * 2^n) :
    x &&& 2^n = if 2^n ≤ x then 2^n else 0:= by
  have hp: 0 < 2^n:= Nat.pow_pos (by decide)
  have hq: (x &&& 2^n) / 2^n = x / 2^n:= by
    have hd: x / 2^n < 2:= (Nat.div_lt_iff_lt_mul hp).mpr hx
    rw [Nat.and_div_two_pow, Nat.div_self hp, Nat.and_one_is_mod, Nat.mod_eq_of_lt hd]
  have hr: (x &&& 2^n) % 2^n = 0:= by
    rw [Nat.and_mod_two_pow, Nat.mod_self, Nat.and_zero]
  have hm:= Nat.mod_add_div (x &&& 2^n) (2^n)
  rw [hr, zero_add, hq] at hm
  split
  next h =>
    have h1: x / 2^n = 1:= by
      have hl: 1 ≤ x / 2^n:= (Nat.le_div_iff_mul_le hp).mpr (by simpa)
      have hu: x / 2^n < 2:= (Nat.div_lt_iff_lt_mul hp).mpr hx
      omega
    rw [h1, Nat.mul_one] at hm
    exact hm.symm
  next h =>
    rw [Nat.div_eq_of_lt (Nat.lt_of_not_ge h), Nat.mul_zero] at hm
    exact hm.symm
lemma and_high {x: ℕ} (hx: x < half) :
    x &&& (half-scale) = x / scale * scale:= by
  have hd: half-scale = (2^83-1)*scale:= by decide
  have hmod: (x &&& (half-scale)) % scale = 0:= by
    rw [show (x &&& (half-scale)) % scale = (x % scale) &&& ((half-scale) % scale)
      from Nat.and_mod_two_pow, hd, Nat.mul_mod_left, Nat.and_zero]
  have hdiv: (x &&& (half-scale)) / scale = x/scale:= by
    rw [show (x &&& (half-scale)) / scale = (x / scale) &&& ((half-scale) / scale)
      from Nat.and_div_two_pow, hd, Nat.mul_div_cancel _ step_pos]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow
      ((Nat.div_lt_iff_lt_mul step_pos).mpr (by exact hx))
  have hm:= Nat.mod_add_div (x &&& (half-scale)) scale
  rw [hmod, zero_add, hdiv, Nat.mul_comm] at hm
  exact hm.symm
def mid: ℕ:= pack (fun _ => half)
def flags: ℕ:= pack (trim (fun _ => half))
def low: ℕ:= pack (trim (fun _ => half-1))
def choosePos (p q: ℕ): ℕ:=
  let h:= p + mid - q
  let f:= h &&& flags
  h &&& (f - (f >>> 127))
def down (p: ℕ): ℕ:= (p &&& pack (fun _ => half-scale)) >>> 44
def cost (z: ℕ): ℕ:= if z % scale = 0 then 0 else 1
def rounds (p: ℕ): ℕ:=
  let k:= pack (fun _ => scale-1)
  ((((p &&& k) + k) &&& pack (fun _ => scale)) >>> 44) % (base-1)
def keepMass (p: ℕ): ℕ:= (p &&& low) % (base-1)
lemma cost_le (z: ℕ): cost z ≤ 1:= by unfold cost; split <;> decide
lemma mask_eq (i: ℕ) (x y: ℕ) (hx: x < half) (hy: y < half) :
    (x+half-y) &&& trim (fun _ => half) i = if live i && decide (y ≤ x) then half else 0:= by
  by_cases hi: live i = true
  · simp only [trim, hi, ↓reduceIte, Bool.true_and, decide_eq_true_eq]
    have he: x+half-y < 2*half:= by omega
    rw [show (x+half-y) &&& half = if half ≤ x+half-y then half else 0
      from and_flag (n:= 127) he]
    split <;> split <;> omega
  · simp [trim, hi]
lemma choose_digit (i x y: ℕ) (hx: x < half) (_hy: y < half) :
    (x+half-y) &&& (if live i && decide (y ≤ x) then half-1 else 0) =
      if live i then x-y else 0:= by
  by_cases hh: live i = true
  · simp only [hh, Bool.true_and, decide_eq_true_eq, ↓reduceIte]
    split
    next h =>
      rw [show x+half-y = x-y+half by omega, show (x-y+half) &&& (half-1) =
        (x-y+half) % half from Nat.and_two_pow_sub_one_eq_mod _ 127, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    next h => simp [Nat.sub_eq_zero_of_le (by omega: x ≤ y)]
  · simp [hh]
lemma choosePos_spec {f g: Vec} (hf: small f) (hg: small g) :
    choosePos (pack f) (pack g) = pack (trim (fun i => f i - g i)):= by
  let h: Vec:= fun i => f i + half - g i
  let b: Vec:= fun i => if live i && decide (g i ≤ f i) then half else 0
  let m: Vec:= fun i => if live i && decide (g i ≤ f i) then half-1 else 0
  have hh: fits h:= by
    intro i hi
    have:= hf i hi
    unfold h
    rw [base_eq]
    omega
  have he: pack f + mid - pack g = pack h:= by
    rw [mid, pack_add, pack_sub]
    intro i hi
    have:= hg i hi
    omega
  have hb: pack h &&& flags = pack b:= by
    have hw: fits (trim (fun _ => half)):= by
      intro i _
      unfold trim
      split
      · exact half_lt
      · exact base_pos
    rw [flags, pack_and hh hw]
    exact pack_ext fun i hi => mask_eq i (f i) (g i) (hf i hi) (hg i hi)
  have hm: pack b - (pack b >>> 127) = pack m:= by
    have hd (i: ℕ) (_: i < length): half ∣ b i:= by
      unfold b
      split <;> simp
    rw [Nat.shiftRight_eq_div_pow, ← half, pack_div half_pos hd,
      pack_sub (fun i _ => Nat.div_le_self (b i) half)]
    apply pack_ext
    intro i _
    unfold b m
    split
    · rw [Nat.div_self half_pos]
    · simp
  have hmf: fits m:= by
    intro i _
    unfold m
    split <;> decide
  unfold choosePos
  dsimp only
  rw [he, hb, hm, pack_and hh hmf]
  exact pack_ext fun i hi => choose_digit i (f i) (g i) (hf i hi) (hg i hi)
lemma down_spec {f: Vec} (hf: small f) :
    down (pack f) = pack (fun i => f i / scale):= by
  have he: pack f &&& pack (fun _ => half-scale) =
      pack (fun i => f i / scale) * scale:= by
    rw [pack_and hf.fits (by intro i _; dsimp only; decide), pack_mul]
    exact pack_ext fun i hi => and_high (hf i hi)
  rw [down, he, Nat.shiftRight_eq_div_pow, ← scale, Nat.mul_div_cancel _ step_pos]
lemma keepMass_spec {f: Vec} (hf: small f) (hm: mass f < half) :
    keepMass (pack f) = mass (trim f):= by
  have he: pack f &&& low = pack (trim f):= by
    have hl: fits (trim (fun _ => half-1)):= by
      intro i _
      unfold trim
      split
      · exact (by decide: half-1 < base)
      · exact base_pos
    rw [low, pack_and hf.fits hl]
    apply pack_ext
    intro i hi
    unfold trim
    split
    · exact Nat.and_two_pow_sub_one_of_lt_two_pow (hf i hi)
    · exact Nat.and_zero _
  rw [keepMass, he, pack_mod]
  apply lt_of_le_of_lt _ (hm.trans (by decide: half < base-1))
  exact sum_le_sum fun i _ => by unfold trim; split <;> simp
lemma round_digit (x: ℕ) :
    ((x % scale + (scale-1)) &&& scale) = cost x * scale:= by
  have hm:= Nat.mod_lt x step_pos
  have hs:= step_pos
  have he: x % scale + (scale-1) < 2 * scale:= by omega
  rw [show (x % scale + (scale-1)) &&& scale =
      if scale ≤ x % scale + (scale-1) then scale else 0 from and_flag (n:= 44) he]
  unfold cost
  split <;> split <;> simp <;> omega
lemma rounds_spec {f: Vec} (hf: small f) :
    rounds (pack f) = mass (fun i => cost (f i)):= by
  have he: pack f &&& pack (fun _ => scale-1) = pack (fun i => f i % scale):= by
    rw [pack_and hf.fits (by intro i _; dsimp only; decide)]
    exact pack_ext fun i _ => Nat.and_two_pow_sub_one_eq_mod _ 44
  have hw: fits (fun i => f i % scale + (scale-1)):= by
    intro i _
    dsimp only
    have h:= Nat.mod_lt (f i) step_pos
    have h2: 2*scale < base:= by decide
    omega
  have hr: (pack (fun i => f i % scale + (scale-1)) &&& pack (fun _ => scale)) =
      pack (fun i => cost (f i)) * scale:= by
    rw [pack_and hw (by intro i _; dsimp only; decide), pack_mul]
    exact pack_ext fun i _ => round_digit _
  unfold rounds
  dsimp only
  rw [he, pack_add, hr, Nat.shiftRight_eq_div_pow, ← scale, Nat.mul_div_cancel _ step_pos, pack_mod]
  apply lt_of_le_of_lt _ (show length < base-1 by decide)
  calc
    mass (fun i => cost (f i)) ≤ ∑ _i ∈ range length, (1:ℕ):=
      sum_le_sum fun _ _ => cost_le _
    _ = length:= by simp
end MOtie.Packed
namespace MOtie.Packed
open Finset
def conv (f g: Vec): Vec:= fun i =>
  ∑ j ∈ range length, ∑ k ∈ range length, if j+k=i then f j * g k else 0
lemma live_add {i j: ℕ} (hi: live i = true) (hj: live j = true) :
    i+j < length:= by
  simp only [live, decide_eq_true_eq] at hi hj
  change i+j < 97
  omega
lemma live_apart {i j: ℕ} (hi: live i = true) (hj: live j = true)
    (hk: live (i+j) = true) :
    (i+j)%7 = i%7 + j%7 ∧
      (i+j)/7 - (i+j)%7 = (i/7-i%7) + (j/7-j%7):= by
  simp only [live, decide_eq_true_eq] at hi hj hk
  omega
def scan {α: Type} [CommSemiring α] (f: Vec) (w: ℕ → α): α:=
  ∑ i ∈ range length, (f i: α) * w i
lemma scan_conv {α: Type} [CommSemiring α] {f g: Vec} (hf: clean f) (hg: clean g)
    (w: ℕ → α) (hw: ∀ i j, live i = true → live j = true → w (i+j) = w i * w j) :
    scan (conv f g) w = scan f w * scan g w:= by
  unfold scan
  rw [Finset.sum_mul_sum]
  simp only [conv, Nat.cast_sum, Nat.cast_ite, Nat.cast_mul, Nat.cast_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun i hi => ?_)
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun j hj => ?_)
  by_cases hu: live i = true
  · by_cases hv: live j = true
    · have hk:= live_add hu hv
      simp only [ite_mul, zero_mul, sum_ite_eq, mem_range, hk, ↓reduceIte, hw i j hu hv]
      ring
    · simp [hg j (mem_range.mp hj) (by simpa using hv)]
  · simp [hf i (mem_range.mp hi) (by simpa using hu)]
lemma conv_pack {f g: Vec} (hf: clean f) (hg: clean g) :
    pack f * pack g = pack (conv f g):= by
  simpa only [scan, Nat.cast_id, pack_sum] using
    (scan_conv hf hg (fun i => base^i) (fun i j _ _ => pow_add _ _ _)).symm
lemma conv_mass {f g: Vec} (hf: clean f) (hg: clean g) :
    mass (conv f g) = mass f * mass g:= by
  simpa only [scan, Nat.cast_id, mul_one, mass] using
    scan_conv hf hg (fun _ => (1:ℕ)) (fun _ _ _ _ => (one_mul _).symm)
def mono (x y: ℝ) (i: ℕ): ℝ:= x^(i/7-i%7) * y^(i%7)
def eval (f: Vec) (x y: ℝ): ℝ:= scan f (mono x y)
def diff (f g: Vec) (x y: ℝ): ℝ:= eval f x y - eval g x y
lemma eval_add (f g: Vec) (x y: ℝ) :
    eval (fun i => f i + g i) x y = eval f x y + eval g x y:= by
  simp only [eval, scan, Nat.cast_add, add_mul, sum_add_distrib]
lemma eval_mul (n: ℕ) (f: Vec) (x y: ℝ) :
    eval (fun i => f i * n) x y = eval f x y * n:= by
  simp only [eval, scan, Nat.cast_mul, sum_mul]
  exact sum_congr rfl fun i _ => by ring
lemma diff_sum (f g: Vec) (x y: ℝ) :
    diff f g x y = ∑ i ∈ range length, ((f i: ℝ) - g i) * mono x y i:= by
  simp only [diff, eval, scan, sub_mul, sum_sub_distrib]
lemma mono_bound {x y: ℝ} (hx: |x| ≤ 1) (hy: |y| ≤ 1) (i: ℕ) :
    |mono x y i| ≤ 1:= by
  rw [mono, abs_mul, abs_pow, abs_pow]
  exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) hx) (by positivity)
    (pow_le_one₀ (abs_nonneg _) hy)
lemma eval_bound (f: Vec) {x y: ℝ} (hx: |x| ≤ 1) (hy: |y| ≤ 1) :
    |eval f x y| ≤ mass f:= by
  rw [eval, scan, mass, Nat.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum (fun i _ => ?_)
  rw [abs_mul, Nat.abs_cast]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (mono_bound hx hy i)
lemma diff_bound (f g: Vec) {x y: ℝ} (hx: |x| ≤ 1) (hy: |y| ≤ 1) :
    |diff f g x y| ≤ ((mass f + mass g: ℕ): ℝ):= by
  rw [diff, Nat.cast_add]
  exact (abs_sub _ _).trans (add_le_add (eval_bound f hx hy) (eval_bound g hx hy))
def clip (f g: Vec): Vec:= trim (fun i => f i - g i)
def removed (f: Vec): Vec:= fun i => if live i then 0 else f i
def quotient (f: Vec) (d: ℕ): Vec:= fun i => f i / d
def residue (f: Vec) (d: ℕ): Vec:= fun i => f i % d
def fees (f: Vec) (d: ℕ): Vec:= fun i => if f i % d = 0 then 0 else 1
lemma clip_clean (f g: Vec): clean (clip f g):= by
  intro i _ hi
  simp [clip, trim, hi]
lemma quotient_clean {f: Vec} (hc: clean f) (d: ℕ): clean (quotient f d):= by
  intro i hi hl
  simp [quotient, hc i hi hl]
lemma clip_mass (f g: Vec): mass (clip f g) ≤ mass f:= by
  refine sum_le_sum fun i _ => ?_
  unfold clip trim
  split <;> simp
lemma quotient_mass (f: Vec) (d: ℕ): mass (quotient f d) ≤ mass f:=
  sum_le_sum fun _ _ => Nat.div_le_self _ _
lemma clean_trim {f: Vec} (hc: clean f) {i: ℕ} (hi: i < length) :
    trim f i = f i:= by
  unfold trim
  split
  · rfl
  next h => exact (hc i hi (by simpa using h)).symm
lemma clean_mass {f: Vec} (hc: clean f): mass (trim f) = mass f:=
  sum_congr rfl fun _ hi => clean_trim hc (mem_range.mp hi)
lemma trim_split (f: Vec): (fun i => trim f i + removed f i) = f:= by
  funext i
  unfold trim removed
  split <;> simp
lemma trim_mass_split (f: Vec): mass (trim f) + mass (removed f) = mass f:= by
  rw [← mass_add, trim_split]
lemma clip_diff (f g: Vec) (x y: ℝ) :
    diff (clip f g) (clip g f) x y = diff (trim f) (trim g) x y:= by
  rw [diff_sum, diff_sum]
  apply sum_congr rfl
  intro i _
  unfold clip trim
  split
  · dsimp only
    rcases le_total (f i) (g i) with hl | hl
    · rw [Nat.sub_eq_zero_of_le hl, Nat.cast_zero, Nat.cast_sub hl]
      ring
    · rw [Nat.sub_eq_zero_of_le hl, Nat.cast_zero, Nat.cast_sub hl]
      ring
  · rfl
lemma clip_diff_clean {f g: Vec} (hf: clean f) (hg: clean g) (x y: ℝ) :
    diff (clip f g) (clip g f) x y = diff f g x y:= by
  rw [clip_diff, diff_sum, diff_sum]
  exact sum_congr rfl fun _ hi => by
    rw [clean_trim hf (mem_range.mp hi), clean_trim hg (mem_range.mp hi)]
lemma scan_double {f g: Vec} (hf: clean f) (hg: clean g) (w: ℕ → ℝ) :
    scan (conv f g) w =
      ∑ i ∈ range length, ∑ j ∈ range length, (f i: ℝ) * g j * w (i+j):= by
  unfold scan
  simp only [conv, Nat.cast_sum, Nat.cast_ite, Nat.cast_mul, Nat.cast_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun i hi => ?_)
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun j hj => ?_)
  by_cases hu: live i = true
  · by_cases hv: live j = true
    · have hk:= live_add hu hv
      simp only [ite_mul, zero_mul, sum_ite_eq, mem_range, hk, ↓reduceIte]
    · simp [hg j (mem_range.mp hj) (by simpa using hv)]
  · simp [hf i (mem_range.mp hi) (by simpa using hu)]
lemma trim_eval (f: Vec) (x y: ℝ) :
    eval (trim f) x y = scan f (fun i => if live i then mono x y i else 0):= by
  unfold eval scan
  apply sum_congr rfl
  intro i _
  simp only [trim]
  split <;> simp
lemma removed_scan (f: Vec) :
    (mass (removed f): ℝ) = scan f (fun i => if live i then 0 else 1):= by
  rw [mass, Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  unfold removed
  dsimp only
  split <;> simp
lemma conv_lost {f g: Vec} (hf: clean f) (hg: clean g) {x y: ℝ}
    (hx: |x| ≤ 1) (hy: |y| ≤ 1) :
    |eval f x y * eval g x y - eval (trim (conv f g)) x y| ≤ mass (removed (conv f g)):= by
  rw [trim_eval, removed_scan, scan_double hf hg, scan_double hf hg]
  unfold eval scan
  rw [Finset.sum_mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum (fun i hi => ?_)
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum (fun j hj => ?_)
  by_cases hu: live i = true
  · by_cases hv: live j = true
    · by_cases hk: live (i+j) = true
      · obtain ⟨hm, hd⟩ := live_apart hu hv hk
        have hw: mono x y (i+j) = mono x y i * mono x y j:= by
          unfold mono
          rw [hd, hm, pow_add, pow_add]
          ring
        rw [if_pos hk, if_pos hk, hw, mul_mul_mul_comm (f i: ℝ), sub_self, abs_zero, mul_zero]
      · rw [if_neg hk, if_neg hk, mul_zero, sub_zero, mul_one, mul_mul_mul_comm (f i: ℝ),
          abs_mul, abs_of_nonneg (show 0 ≤ (f i: ℝ)*g j by positivity)]
        apply mul_le_of_le_one_right (by positivity)
        rw [abs_mul]
        exact mul_le_one₀ (mono_bound hx hy i) (abs_nonneg _) (mono_bound hx hy j)
    · simp [hg j (mem_range.mp hj) (by simpa using hv)]
  · simp [hf i (mem_range.mp hi) (by simpa using hu)]
lemma clip_error (f g: Vec) {x y: ℝ} (hx: |x| ≤ 1) (hy: |y| ≤ 1) :
    |diff f g x y - diff (clip f g) (clip g f) x y| ≤
      ((mass (removed f) + mass (removed g): ℕ): ℝ):= by
  have he (k: Vec): eval (trim k) x y + eval (removed k) x y = eval k x y:= by
    rw [← eval_add, trim_split]
  rw [clip_diff, show diff f g x y - diff (trim f) (trim g) x y =
    diff (removed f) (removed g) x y from by
      unfold diff
      linarith only [he f, he g]]
  exact diff_bound _ _ hx hy
lemma quotient_error (f g: Vec) {x y: ℝ} (hx: |x| ≤ 1) (hy: |y| ≤ 1)
    {d: ℕ} (hd: 0 < d) :
    |diff f g x y - diff (quotient f d) (quotient g d) x y * d| ≤
      ((d * (mass (fees f d) + mass (fees g d)): ℕ): ℝ):= by
  have he (k: Vec): eval (quotient k d) x y * d + eval (residue k d) x y = eval k x y:= by
    rw [← eval_mul, ← eval_add]
    congr 1
    funext i
    change k i / d * d + k i % d = k i
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hr (k: Vec): mass (residue k d) ≤ mass (fees k d) * d:= by
    rw [← mass_mul]
    apply sum_le_sum
    intro i _
    unfold residue fees
    split
    next h => rw [h]; exact Nat.zero_le _
    next => rw [one_mul]; exact (Nat.mod_lt _ hd).le
  rw [show diff f g x y - diff (quotient f d) (quotient g d) x y * d =
    diff (residue f d) (residue g d) x y from by
      unfold diff
      linarith only [he f, he g]]
  apply (diff_bound _ _ hx hy).trans
  rw [Nat.mul_comm, Nat.add_mul]
  exact Nat.cast_le.mpr (Nat.add_le_add (hr f) (hr g))
end MOtie.Packed
namespace MOtie
open Packed
open Finset
structure Jet where
  p: ℕ
  q: ℕ
  e: ℕ
  f: Vec
  g: Vec
  hp: p = pack f
  hq: q = pack g
  cf: clean f
  cg: clean g
  bound: mass f + mass g ≤ cap
namespace Jet
def unit: ℕ:= 2^44
def size (p q: ℕ): ℕ:= (p+q) % (base-1)
def norm (A: Jet): ℕ:= size A.p A.q + A.e
def slot (i: ℕ): ℕ:=
  ([0,7,8,14,15,16,21,22,23,24,28,29,30,31,32,35,36,37,38,39,40,
    42,43,44,45,46,47,48]: List ℕ)[i]?.getD length
def coeff (A: Jet) (i: ℕ): ℤ:= (digit A.p (slot i): ℤ) - digit A.q (slot i)
def pos (A: Jet): Bool:= decide ((A.norm: ℤ) < 2 * A.coeff 0)
def margin (A: Jet): ℕ:= 2 * (A.coeff 0).natAbs - A.norm
def affineError (A: Jet): ℕ:=
  A.norm - ((A.coeff 0).natAbs + (A.coeff 1).natAbs + (A.coeff 2).natAbs)
def poly (A: Jet) (x y: ℝ):= diff A.f A.g x y
def value (A: Jet) (x y: ℝ):= A.poly x y / unit
def Valid (A: Jet) (x y t: ℝ): Prop:=
  |x| ≤ 1 → |y| ≤ 1 → |(unit: ℝ)*t - A.poly x y| ≤ A.e
def cut (A: Jet): Jet:= { A with e:= 0 }
def enlarge (A: Jet) (e: ℕ): Jet:= { A with e:= A.e + e }
def blank (e: ℕ): Jet:=
  ⟨0, 0, e, fun _ => 0, fun _ => 0, pack_zero.symm, pack_zero.symm, by intro _ _ _; rfl,
    by intro _ _ _; rfl, by simp [mass]⟩
theorem size_eq {p q: ℕ} {f g: Vec} (hp: p = pack f) (hq: q = pack g)
    (hb: mass f + mass g < half): size p q = mass f + mass g:= by
  rw [size, hp, hq, mass_pair hb]
def assemble (p q e: ℕ) (f g: Vec) (hp: p = pack f) (hq: q = pack g)
    (cf: clean f) (cg: clean g) (hb: mass f + mass g < half): Jet:=
  if h: size p q ≤ cap then
    ⟨p, q, e, f, g, hp, hq, cf, cg, by rwa [size_eq hp hq hb] at h⟩
  else blank (e + size p q)
theorem norm_eq (A: Jet): A.norm = mass A.f + mass A.g + A.e:= by
  rw [norm, size_eq A.hp A.hq (lt_of_le_of_lt A.bound cap_lt)]
theorem unit_pos: 0 < (unit: ℝ):= by unfold unit; positivity
theorem unit_pos_nat: 0 < unit:= by decide
lemma small_f (A: Jet): small A.f:= mass_small
  (lt_of_le_of_lt ((Nat.le_add_right _ _).trans A.bound) cap_lt)
lemma small_g (A: Jet): small A.g:= mass_small
  (lt_of_le_of_lt ((Nat.le_add_left _ _).trans A.bound) cap_lt)
lemma coeff_eq (A: Jet) {i: ℕ} (hi: slot i < length) :
    A.coeff i = (A.f (slot i): ℤ) - A.g (slot i):= by
  rw [coeff, A.hp, A.hq, digit_pack A.small_f.fits hi, digit_pack A.small_g.fits hi]
lemma abs_sum {a b c d: ℝ} (h: |a| ≤ c) (k: |b| ≤ d): |a+b| ≤ c+d:=
  (abs_add_le _ _).trans (add_le_add h k)
lemma abs_prod {a b c d: ℝ} (h: |a| ≤ c) (k: |b| ≤ d): |a*b| ≤ c*d:= by
  rw [abs_mul]
  exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)
lemma eval_abs_z (z: ℤ): |(z: ℝ)| = (z.natAbs: ℝ):= by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
variable {x y s t: ℝ} {A B: Jet}
theorem poly_bound (A: Jet) (hx: |x| ≤ 1) (hy: |y| ≤ 1) :
    |A.poly x y| ≤ ((mass A.f + mass A.g: ℕ): ℝ):=
  diff_bound _ _ hx hy
theorem Valid.scaled_abs_le (h: A.Valid x y t) (hx: |x| ≤ 1) (hy: |y| ≤ 1) :
    |(unit: ℝ)*t| ≤ A.norm:= by
  rw [norm_eq, Nat.cast_add, add_comm]
  simpa only [sub_add_cancel] using abs_sum (h hx hy) (A.poly_bound hx hy)
theorem Valid.abs_le (h: A.Valid x y t) (hx: |x| ≤ 1) (hy: |y| ≤ 1) :
    |t| ≤ (A.norm: ℝ)/unit:= by
  have hs:= h.scaled_abs_le hx hy
  rw [abs_mul, abs_of_pos unit_pos, mul_comm] at hs
  exact (le_div_iff₀ unit_pos).mpr hs
lemma blank_poly (e: ℕ) (x y: ℝ): (blank e).poly x y = 0:=
  sub_self _
theorem blank_valid {e: ℕ} (h: |x| ≤ 1 → |y| ≤ 1 → |(unit: ℝ) * t| ≤ e) :
    (blank e).Valid x y t:= by
  intro hx hy
  rw [blank_poly, sub_zero]
  exact h hx hy
theorem assemble_valid {p q e: ℕ} {f g: Vec} {hp: p = pack f} {hq: q = pack g}
    {cf: clean f} {cg: clean g} {hb: mass f + mass g < half}
    (h: |x| ≤ 1 → |y| ≤ 1 → |(unit: ℝ)*t - diff f g x y| ≤ e) :
    (assemble p q e f g hp hq cf cg hb).Valid x y t:= by
  unfold assemble
  split
  · exact h
  · apply blank_valid
    intro hx hy
    rw [size_eq hp hq hb, Nat.cast_add]
    simpa only [sub_add_cancel] using abs_sum (h hx hy) (diff_bound f g hx hy)
theorem valid_value (A: Jet) (x y: ℝ): A.Valid x y (A.value x y):= by
  intro _ _
  rw [value, mul_div_cancel₀ _ unit_pos.ne', sub_self, abs_zero]
  exact Nat.cast_nonneg _
theorem valid_cut (A: Jet) (x y: ℝ): A.cut.Valid x y (A.value x y):=
  A.cut.valid_value x y
theorem Valid.enlarge (h: A.Valid x y t) {z: ℕ} (he: |(unit: ℝ) * (s - t)| ≤ z) :
    (A.enlarge z).Valid x y s:= by
  intro hx hy
  change |(unit: ℝ)*s - A.poly x y| ≤ ((A.e + z: ℕ): ℝ)
  rw [Nat.cast_add, show (unit: ℝ)*s - A.poly x y =
    ((unit: ℝ)*t - A.poly x y) + unit*(s - t) by ring]
  exact abs_sum (h hx hy) he
theorem Valid.enlarge_same (h: A.Valid x y t) (z: ℕ): (A.enlarge z).Valid x y t:=
  h.enlarge (by rw [sub_self, mul_zero, abs_zero]; exact Nat.cast_nonneg _)
end Jet
end MOtie
namespace MOtie.Jet
open Packed Finset
variable {x y s t: ℝ} {A B: Jet}
def part (A: Jet) (i: ℕ): ℝ:= (A.f i: ℝ) - A.g i
lemma part_coeff (A: Jet) {i: ℕ} (hi: slot i < length) :
    A.part (slot i) = (A.coeff i: ℝ):= by
  rw [part, A.coeff_eq hi, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
lemma Valid.project (h: A.Valid x y t) (hx: |x| ≤ 1) (hy: |y| ≤ 1)
    (s: Finset ℕ) (hs: s ⊆ range length) :
    |(unit: ℝ)*t - ∑ i ∈ s, A.part i * mono x y i| +
      ∑ i ∈ s, |A.part i| ≤ (A.norm: ℝ):= by
  let w:= fun i => A.part i * mono x y i
  have he: (∑ i ∈ range length \ s, w i) + ∑ i ∈ s, w i = A.poly x y:= by
    rw [sum_sdiff hs]
    exact (diff_sum _ _ _ _).symm
  have hu: |(unit: ℝ)*t - ∑ i ∈ s, w i| ≤
      (A.e: ℝ) + ∑ i ∈ range length \ s, |A.part i| := by
    have hl: |∑ i ∈ range length \ s, w i| ≤ ∑ i ∈ range length \ s, |A.part i| := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      unfold w
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (mono_bound hx hy i)
    have hr:= abs_sum (h hx hy) hl
    rw [show (unit: ℝ)*t - A.poly x y + (∑ i ∈ range length \ s, w i) =
      (unit:ℝ)*t - ∑ i ∈ s, w i by rw [← he]; ring] at hr
    exact hr
  apply (add_le_add_left hu _).trans
  rw [add_assoc, sum_sdiff hs, norm_eq, Nat.cast_add, add_comm _ (A.e: ℝ), Nat.cast_add]
  apply add_le_add le_rfl
  rw [mass, mass, Nat.cast_sum, Nat.cast_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    rw [part]
    simpa only [Nat.abs_cast] using abs_sub (A.f i: ℝ) (A.g i: ℝ)
lemma Valid.center_bound (h: A.Valid x y t) (hx: |x| ≤ 1) (hy: |y| ≤ 1) :
    |(unit: ℝ)*t - A.coeff 0| + |(A.coeff 0: ℝ)| ≤ A.norm:= by
  have hb:= h.project hx hy {0} (by simp [length])
  have h0: A.part 0 = (A.coeff 0: ℝ):= A.part_coeff (i:= 0) (by decide)
  simpa [h0, mono] using hb
theorem Valid.positive (h: A.Valid x y t) (hx: |x| ≤ 1) (hy: |y| ≤ 1)
    (hp: A.pos = true): 0 < t:= by
  have hp' : (A.norm: ℤ) < 2 * A.coeff 0:= of_decide_eq_true hp
  have hR: (A.norm: ℝ) < 2 * (A.coeff 0: ℝ):= by exact_mod_cast hp'
  have hb:= h.center_bound hx hy
  have hs:= neg_le_abs ((unit: ℝ)*t - A.coeff 0)
  have hc:= le_abs_self (A.coeff 0: ℝ)
  exact pos_of_mul_pos_right (by linarith only [hR, hb, hs, hc]: 0 < (unit: ℝ)*t) unit_pos.le
theorem Valid.margin_le (h: A.Valid x y t) (hx: |x| ≤ 1) (hy: |y| ≤ 1) :
    (A.margin: ℝ) ≤ (unit: ℝ)*|t| := by
  by_cases hm: 2 * (A.coeff 0).natAbs ≤ A.norm
  · rw [margin, Nat.sub_eq_zero_of_le hm, Nat.cast_zero]
    exact mul_nonneg unit_pos.le (abs_nonneg _)
  rw [margin, Nat.cast_sub (by omega: A.norm ≤ 2 * (A.coeff 0).natAbs),
    Nat.cast_mul, Nat.cast_ofNat, ← eval_abs_z]
  have hb:= h.center_bound hx hy
  have hc:= abs_sub_abs_le_abs_sub (A.coeff 0: ℝ) ((unit: ℝ)*t)
  rw [abs_sub_comm, abs_mul, abs_of_pos unit_pos] at hc
  linarith only [hb, hc]
theorem Valid.nonzero (h: A.Valid x y t) (hx: |x| ≤ 1) (hy: |y| ≤ 1)
    (hp: 0 < A.margin): t ≠ 0:= by
  have hb:= h.margin_le hx hy
  rintro rfl
  rw [abs_zero, mul_zero] at hb
  exact (not_lt.mpr hb) (by exact_mod_cast hp)
theorem Valid.affine (hA: A.Valid x y t) (hx: |x| ≤ 1) (hy: |y| ≤ 1) :
    |t*2^44 - ((A.coeff 0: ℝ) + A.coeff 1*x + A.coeff 2*y)| ≤ (A.affineError: ℝ):= by
  have h0: A.part 0 = (A.coeff 0: ℝ):= A.part_coeff (i:= 0) (by decide)
  have h1: A.part 7 = (A.coeff 1: ℝ):= A.part_coeff (i:= 1) (by decide)
  have h2: A.part 8 = (A.coeff 2: ℝ):= A.part_coeff (i:= 2) (by decide)
  have hx' : mono x y 7 = x:= by norm_num [mono]
  have hy' : mono x y 8 = y:= by norm_num [mono]
  have hq: mono x y 0 = 1:= by simp [mono]
  have hb:= hA.project hx hy {0,7,8} (by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rw [mem_range]
    change i < 97
    omega)
  simp only [sum_insert (by decide: (0: ℕ) ∉ ({7,8}: Finset ℕ)),
    sum_insert (by decide: (7: ℕ) ∉ ({8}: Finset ℕ)), sum_singleton,
    h0, h1, h2, hx', hy', hq, mul_one, eval_abs_z, ← add_assoc] at hb
  have he: (A.norm: ℝ) ≤ (A.affineError: ℝ) +
      (((A.coeff 0).natAbs: ℝ) + (A.coeff 1).natAbs + (A.coeff 2).natAbs):= by
    exact_mod_cast (show A.norm ≤ A.affineError +
      ((A.coeff 0).natAbs + (A.coeff 1).natAbs + (A.coeff 2).natAbs) by unfold affineError; omega)
  rw [show t*2^44 = (unit: ℝ)*t by rw [unit, Nat.cast_pow, Nat.cast_ofNat, mul_comm]]
  linarith only [hb, he]
end MOtie.Jet
namespace MOtie.Jet
open Packed Finset
variable {x y s t: ℝ} {A B: Jet}
def neg (A: Jet): Jet:=
  ⟨A.q, A.p, A.e, A.g, A.f, A.hq, A.hp, A.cg, A.cf, (add_comm _ _).trans_le A.bound⟩
theorem Valid.neg (h: A.Valid x y t): A.neg.Valid x y (-t):= by
  intro hx hy
  change |(unit: ℝ)*(-t) - (eval A.g x y - eval A.f x y)| ≤ A.e
  rw [show eval A.g x y - eval A.f x y = -(A.poly x y) by rw [poly, diff, neg_sub],
    mul_neg, neg_sub_neg, abs_sub_comm]
  exact h hx hy
def plus (f g: Vec): Vec:= fun i => f i + g i
lemma plus_clean {f g: Vec} (hf: clean f) (hg: clean g): clean (plus f g):= by
  intro i hi hn
  rw [plus, hf _ hi hn, hg _ hi hn, zero_add]
lemma add_bound (A B: Jet) :
    mass (plus A.f B.f) + mass (plus A.g B.g) < half:= by
  have h:= A.bound
  have h' := B.bound
  have hh: 2 * cap < half:= by decide
  unfold plus
  rw [mass_add, mass_add]
  omega
lemma clip_bound {f g: Vec} (h: mass f + mass g < half) :
    mass (clip f g) + mass (clip g f) < half:=
  lt_of_le_of_lt (Nat.add_le_add (clip_mass _ _) (clip_mass _ _)) h
lemma choose_eq {p q: ℕ} {f g: Vec} (hp: p = pack f) (hq: q = pack g)
    (h: mass f + mass g < half) :
    choosePos p q = pack (clip f g):= by
  rw [hp, hq]
  exact choosePos_spec (mass_small (by omega)) (mass_small (by omega))
def add (A B: Jet): Jet:=
  let p:= A.p + B.p
  let q:= A.q + B.q
  let f:= plus A.f B.f
  let g:= plus A.g B.g
  have hf: p = pack f:= by unfold p f plus; rw [A.hp, B.hp, pack_add]
  have hg: q = pack g:= by unfold q g plus; rw [A.hq, B.hq, pack_add]
  have hb: mass f + mass g < half:= add_bound A B
  assemble (choosePos p q) (choosePos q p) (A.e+B.e) (clip f g) (clip g f)
    (choose_eq hf hg hb) (choose_eq hg hf (by omega)) (clip_clean _ _) (clip_clean _ _)
    (clip_bound hb)
def sub (A B: Jet): Jet:= A.add B.neg
theorem Valid.add (h: A.Valid x y s) (k: B.Valid x y t): (A.add B).Valid x y (s+t):= by
  have hp: A.p+B.p = pack (plus A.f B.f):= by unfold plus; rw [A.hp, B.hp, pack_add]
  have hq: A.q+B.q = pack (plus A.g B.g):= by unfold plus; rw [A.hq, B.hq, pack_add]
  have hm:= add_bound A B
  refine assemble_valid (hp:= choose_eq hp hq hm) (hq:= choose_eq hq hp (by omega))
    (cf:= clip_clean _ _) (cg:= clip_clean _ _) (hb:= clip_bound hm) ?_
  intro hx hy
  rw [clip_diff_clean (plus_clean A.cf B.cf) (plus_clean A.cg B.cg)]
  have he: (unit: ℝ)*(s+t) - diff (plus A.f B.f) (plus A.g B.g) x y =
      (unit*s-A.poly x y) + (unit*t-B.poly x y):= by
    unfold plus
    simp only [poly, diff, eval_add]
    ring
  rw [he, Nat.cast_add]
  exact abs_sum (h hx hy) (k hx hy)
theorem Valid.sub (h: A.Valid x y s) (k: B.Valid x y t): (A.sub B).Valid x y (s-t):= by
  rw [sub_eq_add_neg]
  exact h.add k.neg
def timesNat (A: Jet) (k: ℕ): Jet:=
  if h: size A.p A.q * k ≤ cap then
    ⟨A.p*k, A.q*k, A.e*k, fun i => A.f i * k, fun i => A.g i * k,
      by rw [A.hp, pack_mul], by rw [A.hq, pack_mul],
      by intro i hi hn; dsimp only; rw [A.cf i hi hn, zero_mul],
      by intro i hi hn; dsimp only; rw [A.cg i hi hn, zero_mul],
      by
        rw [mass_mul, mass_mul, ← add_mul]
        rwa [size_eq A.hp A.hq (lt_of_le_of_lt A.bound cap_lt)] at h⟩
  else blank (A.norm*k)
def scale (A: Jet) (k: ℤ): Jet:=
  if k < 0 then (A.timesNat k.natAbs).neg else A.timesNat k.natAbs
theorem Valid.timesNat (h: A.Valid x y t) (k: ℕ): (A.timesNat k).Valid x y (t*k):= by
  unfold Jet.timesNat
  split
  · intro hx hy
    change |(unit: ℝ)*(t*k) - diff (fun i => A.f i*k) (fun i => A.g i*k) x y| ≤
      ((A.e*k: ℕ): ℝ)
    rw [diff, eval_mul, eval_mul, ← sub_mul, ← mul_assoc, ← sub_mul, abs_mul,
      Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (h hx hy) (Nat.cast_nonneg _)
  · apply blank_valid
    intro hx hy
    rw [← mul_assoc, abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (h.scaled_abs_le hx hy) (Nat.cast_nonneg _)
theorem Valid.scale (h: A.Valid x y t) (k: ℤ): (A.scale k).Valid x y (t*k):= by
  unfold Jet.scale
  split
  next hk =>
    have he: (k: ℝ) = -(k.natAbs: ℝ):= by
      exact_mod_cast (show k = -(k.natAbs: ℤ) by omega)
    rw [he, mul_neg]
    exact (h.timesNat k.natAbs).neg
  next hk =>
    have he: (k: ℝ) = (k.natAbs: ℝ):= by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega: 0 ≤ k)]
    rw [he]
    exact h.timesNat k.natAbs
end MOtie.Jet
namespace MOtie.Jet
open Packed Finset
def spot (j: ℕ): Vec:= fun i => if j=i then 1 else 0
def point (j: ℕ) (hj: j < length) (hl: live j = true): Jet:=
  ⟨base^j, 0, 0, spot j, fun _ => 0,
    by simp [pack_sum, spot, ite_mul, hj], pack_zero.symm,
    by
      intro i _ hi
      have hne: j ≠ i:= by intro e; rw [← e, hl] at hi; contradiction
      simp [spot, hne],
    by intro _ _ _; rfl,
    by simp [mass, spot, hj]; decide⟩
def raw (v: ℤ): Jet:= (point 0 (by decide) (by decide)).scale v
def num (v: ℤ): Jet:= raw (v * unit)
def varX (v r: ℤ): Jet:= (raw v).add ((point 7 (by decide) (by decide)).scale r)
def varY (v r: ℤ): Jet:= (raw v).add ((point 8 (by decide) (by decide)).scale r)
def readSlot (a: List ℤ) (i: ℕ): ℤ:=
  let d:= i/7
  if live i then a[d*(d+1)/2 + i%7]?.getD 0 else 0
def make (a: List ℤ) (e: ℕ): Jet:=
  let f:= fun i => (readSlot a i).toNat
  let g:= fun i => (-(readSlot a i)).toNat
  if h: mass f + mass g ≤ cap then
    ⟨pack f, pack g, e, f, g, rfl, rfl,
      by intro i _ hi; simp [f, readSlot, hi],
      by intro i _ hi; simp [g, readSlot, hi], h⟩
  else blank (e + mass f + mass g)
theorem valid_point (j: ℕ) (hj: j < length) (hl: live j = true) (x y: ℝ) :
    (point j hj hl).Valid x y (mono x y j / unit):= by
  intro _ _
  change |(unit: ℝ)*(mono x y j / unit) - diff (spot j) (fun _ => 0) x y| ≤ ((0:ℕ):ℝ)
  rw [mul_div_cancel₀ _ unit_pos.ne']
  simp [diff, eval, scan, spot, ite_mul, hj]
theorem valid_raw (z: ℤ) (x y: ℝ): (raw z).Valid x y ((z: ℝ)/unit):= by
  have he: (z: ℝ)/unit = mono x y 0 / unit * z:= by rw [div_mul_eq_mul_div]; simp [mono]
  rw [he]
  exact (valid_point 0 (by decide) (by decide) x y).scale z
theorem valid_num (z: ℤ) (x y: ℝ): (num z).Valid x y (z: ℝ):= by
  have h:= valid_raw (z*unit) x y
  rw [Int.cast_mul, Int.cast_natCast, mul_div_cancel_right₀ _ unit_pos.ne'] at h
  exact h
theorem valid_varX (v r: ℤ) (x y: ℝ) :
    (varX v r).Valid x y (((v: ℝ)+r*x)/unit):= by
  have h:= (valid_raw v x y).add ((valid_point 7 (by decide) (by decide) x y).scale r)
  rw [show mono x y 7 = x by norm_num [mono], div_mul_eq_mul_div,
    mul_comm x, ← add_div] at h
  exact h
theorem valid_varY (v r: ℤ) (x y: ℝ) :
    (varY v r).Valid x y (((v: ℝ)+r*y)/unit):= by
  have h:= (valid_raw v x y).add ((valid_point 8 (by decide) (by decide) x y).scale r)
  rw [show mono x y 8 = y by norm_num [mono], div_mul_eq_mul_div,
    mul_comm y, ← add_div] at h
  exact h
end MOtie.Jet
namespace MOtie.Packed
open Finset
lemma pack_digits (n: ℕ) (p: ℕ) (hp: p < base^n): packN n (digit p) = p:= by
  induction n generalizing p with
  | zero => rw [pow_zero] at hp; rw [packN]; omega
  | succ n ih =>
    have hs: p/base < base^n:= by
      rw [Nat.div_lt_iff_lt_mul base_pos, ← pow_succ]
      exact hp
    have he: (fun i => digit p (i+1)) = digit (p/base):= by
      funext i
      rw [digit, digit, pow_succ', Nat.div_div_eq_div_mul]
    rw [packN, he, ih _ hs, digit, pow_zero, Nat.div_one, Nat.mod_add_div]
def readMask: Vec:= trim (fun _ => 2^61-1)
def inputMask: ℕ:= pack readMask
def inputWord (p: ℕ): ℕ:= (p % base^length) &&& inputMask
def readVec (p: ℕ): Vec:= fun i => digit (p % base^length) i &&& readMask i
lemma inputWord_eq (p: ℕ): inputWord p = pack (readVec p):= by
  let q:= p % base^length
  have hq: q < base^length:= Nat.mod_lt _ (Nat.pow_pos base_pos)
  have hf: fits (digit q):= fun _ _ => Nat.mod_lt _ base_pos
  have hm: fits readMask:= by
    intro i _
    unfold readMask trim
    split
    · exact (by decide: 2^61 - 1 < base)
    · exact base_pos
  have he:= pack_and hf hm
  have hd: pack (digit q) = q:= pack_digits _ _ hq
  rw [hd] at he
  exact he
lemma readVec_clean (p: ℕ): clean (readVec p):= by
  intro i _ hi
  simp [readVec, readMask, trim, hi]
lemma readVec_bound (p: ℕ): mass (readVec p) ≤ length * 2^61:= by
  calc
    mass (readVec p) ≤ ∑ _i ∈ range length, (2^61:ℕ):= by
      apply sum_le_sum
      intro i _
      change _ &&& readMask i ≤ 2^61
      apply Nat.and_le_right.trans
      unfold readMask trim
      split
      · exact (by decide: 2^61-1 ≤ (2^61: ℕ))
      · exact Nat.zero_le _
    _ = length * 2^61:= by simp
end MOtie.Packed
namespace MOtie.Jet
open Packed
def word (p q e: ℕ): Jet:=
  assemble (inputWord p) (inputWord q) e (readVec p) (readVec q)
    (inputWord_eq p) (inputWord_eq q) (readVec_clean p) (readVec_clean q)
    (lt_of_le_of_lt (Nat.add_le_add (readVec_bound p) (readVec_bound q)) (by decide))
def storeList (n: ℕ) (neg: Bool): List ℤ → ℕ
  | [] => 0
  | z :: l =>
      let v:= if neg then (-z).toNat else z.toNat
      ((v % 2^61) <<< (128*slot n)) + storeList (n+1) neg l
def fastMake (a: List ℤ) (e: ℕ): Jet:=
  word (storeList 0 false (a.take 28)) (storeList 0 true (a.take 28)) e
end MOtie.Jet
namespace MOtie.Jet
open Packed Finset
variable {x y s t: ℝ} {A B: Jet}
def ceilp (e d: ℕ): ℕ:= (e + d - 1) / d
theorem ceilp_bound (e: ℕ) {d: ℕ} (hd: 0 < d): e ≤ d * ceilp e d:= by
  have hm:= Nat.mod_lt (e + d - 1) hd
  have he:= Nat.div_add_mod (e + d - 1) d
  unfold ceilp
  omega
def divWord (p d: ℕ): ℕ:=
  if d = unit then down p else pack (fun i => digit p i / d)
def divCost (p d: ℕ): ℕ:=
  if d = unit then rounds p else mass (fees (digit p) d)
lemma divWord_eq {p: ℕ} {f: Vec} (hp: p = pack f) (hf: small f) (d: ℕ) :
    divWord p d = pack (quotient f d):= by
  rw [divWord, hp]
  split
  next hd => rw [hd]; exact down_spec hf
  next =>
    apply pack_ext
    intro i hi
    rw [digit_pack hf.fits hi]
    rfl
lemma divCost_eq {p: ℕ} {f: Vec} (hp: p = pack f) (hf: small f) (d: ℕ) :
    divCost p d = mass (fees f d):= by
  rw [divCost, hp]
  split
  next hd => rw [hd]; exact rounds_spec hf
  next =>
    apply sum_congr rfl
    intro i hi
    rw [fees, digit_pack hf.fits (mem_range.mp hi)]
    rfl
lemma quotient_bound {f g: Vec} (h: mass f + mass g < half) (d: ℕ) :
    mass (quotient f d) + mass (quotient g d) < half:=
  lt_of_le_of_lt (Nat.add_le_add (quotient_mass _ _) (quotient_mass _ _)) h
def divide (p q e d: ℕ) (f g: Vec) (hp: p = pack f) (hq: q = pack g)
    (cf: clean f) (cg: clean g) (hb: mass f + mass g < half): Jet:=
  assemble (divWord p d) (divWord q d) (ceilp e d + (divCost p d + divCost q d))
    (quotient f d) (quotient g d)
    (divWord_eq hp (mass_small (by omega)) d) (divWord_eq hq (mass_small (by omega)) d)
    (quotient_clean cf d) (quotient_clean cg d) (quotient_bound hb d)
theorem divide_valid {p q e d: ℕ} {f g: Vec} {hp: p = pack f} {hq: q = pack g}
    {cf: clean f} {cg: clean g} {hb: mass f + mass g < half}
    (hd: 0 < d) (h: |x| ≤ 1 → |y| ≤ 1 → |(unit: ℝ)*t*d - diff f g x y| ≤ e) :
    (divide p q e d f g hp hq cf cg hb).Valid x y t:= by
  have hf: small f:= mass_small (by omega)
  have hg: small g:= mass_small (by omega)
  refine assemble_valid (hp:= divWord_eq hp hf d) (hq:= divWord_eq hq hg d)
    (cf:= quotient_clean cf d) (cg:= quotient_clean cg d)
    (hb:= quotient_bound hb d) ?_
  intro hx hy
  rw [divCost_eq hp hf, divCost_eq hq hg]
  have hR: (0:ℝ) < d:= by exact_mod_cast hd
  apply (mul_le_mul_iff_left₀ hR).mp
  rw [← abs_of_pos hR, ← abs_mul]
  rw [sub_mul, show (unit:ℝ)*t*d - diff (quotient f d) (quotient g d) x y*d =
    (unit*t*d - diff f g x y) +
      (diff f g x y - diff (quotient f d) (quotient g d) x y*d) by ring]
  apply (abs_sum (h hx hy) (quotient_error f g hx hy hd)).trans
  rw [abs_of_pos hR, mul_comm _ (d: ℝ)]
  have hs (z: ℕ): e + d*z ≤ d*(ceilp e d + z):= by
    rw [Nat.mul_add d (ceilp e d)]
    exact Nat.add_le_add (ceilp_bound e hd) le_rfl
  exact_mod_cast hs (mass (fees f d) + mass (fees g d))
def divNat (A: Jet) (d: ℕ): Jet:=
  divide A.p A.q A.e d A.f A.g A.hp A.hq A.cf A.cg (lt_of_le_of_lt A.bound cap_lt)
theorem Valid.divNat (h: A.Valid x y t) (_hx: |x| ≤ 1) (_hy: |y| ≤ 1)
    {d: ℕ} (hd: 0 < d): (A.divNat d).Valid x y (t/d):= by
  refine divide_valid (hp:= A.hp) (hq:= A.hq) (cf:= A.cf) (cg:= A.cg)
    (hb:= lt_of_le_of_lt A.bound cap_lt) hd ?_
  intro hx hy
  rw [mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast hd.ne' : (d:ℝ) ≠ 0)]
  exact h hx hy
def roundCost (z: ℤ) (d: ℕ): ℕ:= if z.natAbs % d = 0 then 0 else 1
def rat (k: ℤ) (d: ℕ): Jet:=
  let z:= k*unit
  (raw (z.tdiv d)).enlarge (roundCost z d)
lemma remainder_bound (z: ℤ) {d: ℕ} (hd: 0 < d) :
    (z.tmod d).natAbs ≤ d * roundCost z d:= by
  rw [Int.natAbs_tmod, Int.natAbs_natCast, roundCost]
  split
  · simpa using (show z.natAbs % d ≤ 0 by omega)
  · rw [Nat.mul_one]
    exact (Nat.mod_lt _ hd).le
theorem valid_rat (k: ℤ) (_hx: |x| ≤ 1) (_hy: |y| ≤ 1) {d: ℕ} (hd: 0 < d) :
    (rat k d).Valid x y ((k: ℝ)/d):= by
  let z:= k*unit
  let q:= z.tdiv d
  apply (valid_raw q x y).enlarge
  have hu:= unit_pos.ne'
  have hR: (0:ℝ) < d:= by exact_mod_cast hd
  have he: (q: ℝ) * d + ((z.tmod d: ℤ): ℝ) = (k: ℝ)*unit:= by
    exact_mod_cast Int.tdiv_mul_add_tmod z d
  have hs: (unit: ℝ)*(k/d - (q:ℝ)/unit) = ((z.tmod d: ℤ): ℝ)/d:= by
    apply (eq_div_iff hR.ne').mpr
    rw [mul_sub, mul_div_cancel₀ _ hu, sub_mul, mul_assoc, div_mul_cancel₀ _ hR.ne']
    linarith only [he]
  rw [hs, abs_div, abs_of_pos hR, eval_abs_z, div_le_iff₀ hR, mul_comm]
  exact_mod_cast remainder_bound z hd
end MOtie.Jet
namespace MOtie.Jet
open Packed Finset
variable {x y s t: ℝ} {A B: Jet}
def pConv (A B: Jet): Vec:= plus (conv A.f B.f) (conv A.g B.g)
def qConv (A B: Jet): Vec:= plus (conv A.f B.g) (conv A.g B.f)
lemma plus_mass (f g: Vec): mass (plus f g) = mass f + mass g:= mass_add _ _
lemma plus_eval (f g: Vec) (x y: ℝ) :
    eval (plus f g) x y = eval f x y + eval g x y:=
  eval_add _ _ _ _
lemma pConv_eq (A B: Jet): A.p*B.p + A.q*B.q = pack (pConv A B):= by
  rw [A.hp, A.hq, B.hp, B.hq, conv_pack A.cf B.cf, conv_pack A.cg B.cg, pack_add]
  rfl
lemma qConv_eq (A B: Jet): A.p*B.q + A.q*B.p = pack (qConv A B):= by
  rw [A.hp, A.hq, B.hp, B.hq, conv_pack A.cf B.cg, conv_pack A.cg B.cf, pack_add]
  rfl
lemma conv_total (A B: Jet) :
    mass (pConv A B) + mass (qConv A B) =
      (mass A.f + mass A.g) * (mass B.f + mass B.g):= by
  rw [pConv, qConv, plus_mass, plus_mass, conv_mass A.cf B.cf, conv_mass A.cg B.cg,
    conv_mass A.cf B.cg, conv_mass A.cg B.cf]
  ring
lemma conv_bound (A B: Jet): mass (pConv A B) + mass (qConv A B) < half:= by
  rw [conv_total]
  exact lt_of_le_of_lt (Nat.mul_le_mul A.bound B.bound) max_mass
lemma trim_plus (f g: Vec): trim (plus f g) = plus (trim f) (trim g):= by
  funext i
  simp only [trim, plus]
  split <;> simp
lemma removed_plus (f g: Vec): removed (plus f g) = plus (removed f) (removed g):= by
  funext i
  simp only [removed, plus]
  split <;> simp
lemma clip_product (A B: Jet) {x y: ℝ} (hx: |x| ≤ 1) (hy: |y| ≤ 1) :
    |A.poly x y * B.poly x y -
      diff (clip (pConv A B) (qConv A B)) (clip (qConv A B) (pConv A B)) x y| ≤
      ((mass (removed (pConv A B)) + mass (removed (qConv A B)): ℕ): ℝ):= by
  have hp:= abs_sum (conv_lost A.cf B.cf hx hy) (conv_lost A.cg B.cg hx hy)
  have hq:= abs_sum (conv_lost A.cf B.cg hx hy) (conv_lost A.cg B.cf hx hy)
  unfold poly
  rw [clip_diff, pConv, qConv]
  simp only [trim_plus, removed_plus, plus_mass, Nat.cast_add, diff, plus_eval]
  have hm:= (abs_sub _ _).trans (add_le_add hp hq)
  apply le_trans _ hm
  apply le_of_eq
  congr 1
  ring
lemma keep_eq {p q: ℕ} {f g: Vec} (hp: p = pack f) (hq: q = pack g)
    (h: mass f + mass g < half) :
    keepMass (p+q) = mass (trim f) + mass (trim g):= by
  have hm: mass (plus f g) < half:= by rwa [plus_mass]
  have h₀: p+q = pack (plus f g):= by rw [hp, hq, pack_add]; rfl
  have he: trim (plus f g) = plus (trim f) (trim g):= by
    funext i
    simp only [trim, plus]
    split <;> simp
  rw [h₀, keepMass_spec (mass_small hm) hm, he, plus_mass]
def mul (A B: Jet): Jet:=
  let p:= A.p * B.p + A.q * B.q
  let q:= A.p * B.q + A.q * B.p
  let f:= pConv A B
  let g:= qConv A B
  let h:= conv_bound A B
  divide (choosePos p q) (choosePos q p) (A.norm * B.norm - keepMass (p+q)) unit
    (clip f g) (clip g f)
    (choose_eq (pConv_eq A B) (qConv_eq A B) h)
    (choose_eq (qConv_eq A B) (pConv_eq A B) (by rw [add_comm]; exact h))
    (clip_clean _ _) (clip_clean _ _) (clip_bound h)
lemma residual_mass (A B: Jet) :
    A.norm * B.norm - keepMass (A.p*B.p + A.q*B.q + (A.p*B.q + A.q*B.p)) =
      (A.e * B.norm + (mass A.f + mass A.g) * B.e) +
      (mass (removed (pConv A B)) + mass (removed (qConv A B))):= by
  rw [keep_eq (pConv_eq A B) (qConv_eq A B) (conv_bound A B)]
  have h₁:= trim_mass_split (pConv A B)
  have h₂:= trim_mass_split (qConv A B)
  have h₃:= conv_total A B
  have he: A.norm * B.norm = A.e * B.norm + (mass A.f + mass A.g) * B.e +
      (mass (pConv A B) + mass (qConv A B)):= by
    rw [norm_eq, norm_eq, h₃]
    ring
  omega
theorem Valid.mul (h: A.Valid x y s) (k: B.Valid x y t)
    (hx: |x| ≤ 1) (hy: |y| ≤ 1): (A.mul B).Valid x y (s*t):= by
  have hb:= conv_bound A B
  have hb' : mass (qConv A B) + mass (pConv A B) < half:= by omega
  refine divide_valid (hp:= choose_eq (pConv_eq A B) (qConv_eq A B) hb)
    (hq:= choose_eq (qConv_eq A B) (pConv_eq A B) hb')
    (cf:= clip_clean _ _) (cg:= clip_clean _ _) (hb:= clip_bound hb) unit_pos_nat ?_
  intro _ _
  have h₁:= abs_prod (h hx hy) (k.scaled_abs_le hx hy)
  have h₂:= abs_prod (A.poly_bound hx hy) (k hx hy)
  have h₃:= clip_product A B hx hy
  have he: (unit:ℝ)*(s*t)*unit -
      diff (clip (pConv A B) (qConv A B)) (clip (qConv A B) (pConv A B)) x y =
      ((unit*s-A.poly x y)*(unit*t) + A.poly x y*(unit*t-B.poly x y)) +
      (A.poly x y * B.poly x y -
        diff (clip (pConv A B) (qConv A B)) (clip (qConv A B) (pConv A B)) x y):= by ring
  rw [he, residual_mass, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  exact abs_sum (abs_sum h₁ h₂) h₃
end MOtie.Jet
namespace MOtie.Jet
variable {A B: Jet} {x y s t: ℝ}
def residual (A P: Jet): Jet:= (num 1).sub (A.mul P)
def recip (A P: Jet): Jet:= P.enlarge (ceilp ((A.residual P).norm * unit) A.margin)
def improve (A P: Jet): Jet:= (P.mul ((num 2).sub (A.mul P))).cut
def guess (A: Jet) (z: ℤ): Jet:=
  let P:= A.improve (raw z)
  let Q:= A.improve P
  let R:= A.improve Q
  A.improve R
def inv (A: Jet) (z: ℤ): Jet:= A.recip (A.guess z)
theorem Valid.recip (h: A.Valid x y t) (k: B.Valid x y s) (hx: |x| ≤ 1) (hy: |y| ≤ 1)
    (hm: 0 < A.margin): (A.recip B).Valid x y (t⁻¹):= by
  have ht:= h.nonzero hx hy hm
  have h1: (num 1).Valid x y 1:= by simpa only [Int.cast_one] using valid_num 1 x y
  have hs: (A.residual B).Valid x y (1 - t*s):= h1.sub (h.mul k hx hy)
  have hp: (0: ℝ) < A.margin:= by exact_mod_cast hm
  have he: (unit: ℝ)*(t⁻¹ - s)*t = unit*(1 - t*s):= by
    field_simp
  apply k.enlarge
  apply (mul_le_mul_iff_left₀ hp).mp
  calc
    |(unit: ℝ)*(t⁻¹-s)| * A.margin ≤ |(unit: ℝ)*(t⁻¹-s)| * (unit*|t|):=
      mul_le_mul_of_nonneg_left (h.margin_le hx hy) (abs_nonneg _)
    _ = |(unit: ℝ)*(1 - t*s)| * unit:= by
      rw [mul_comm (unit: ℝ) |t|, ← mul_assoc, ← abs_mul, he]
    _ ≤ ((A.residual B).norm: ℝ) * unit:=
      mul_le_mul_of_nonneg_right (hs.scaled_abs_le hx hy) unit_pos.le
    _ ≤ (ceilp ((A.residual B).norm * unit) A.margin: ℝ) * A.margin:= by
      rw [mul_comm _ (A.margin: ℝ)]
      exact_mod_cast ceilp_bound ((A.residual B).norm * unit) hm
theorem Valid.recip_cut (h: A.Valid x y t) (P: Jet) (hx: |x| ≤ 1) (hy: |y| ≤ 1)
    (hm: 0 < A.margin): (A.recip P.cut).Valid x y (t⁻¹):=
  h.recip (P.valid_cut x y) hx hy hm
theorem Valid.inv (h: A.Valid x y t) (z: ℤ) (hx: |x| ≤ 1) (hy: |y| ≤ 1)
    (hm: 0 < A.margin): (A.inv z).Valid x y (t⁻¹):=
  h.recip ((A.guess z).valid_value x y) hx hy hm
theorem Valid.div (h: A.Valid x y s) (k: B.Valid x y t) (z: ℤ)
    (hx: |x| ≤ 1) (hy: |y| ≤ 1) (hm: 0 < B.margin) :
    (A.mul (B.inv z)).Valid x y (s/t):= by
  rw [div_eq_mul_inv]
  exact h.mul (k.inv z hx hy hm) hx hy
end MOtie.Jet
end
section
namespace MOtie.Jet
open Packed
variable {s t x y: ℝ} {A: Jet}
lemma times_clean {f: Vec} (h: clean f) (r: ℕ): clean (fun i => f i * r):= by
  intro i hi hn
  dsimp only
  rw [h i hi hn, zero_mul]
lemma times_bound (A: Jet) {r: ℕ} (hr: r ≤ cap) :
    mass (fun i => A.f i*r) + mass (fun i => A.g i*r) < half:= by
  rw [mass_mul, mass_mul, ← add_mul]
  exact lt_of_le_of_lt (Nat.mul_le_mul A.bound hr) max_mass
lemma times_word {p: ℕ} {f: Vec} (hp: p = pack f) (r: ℕ) :
    p*r = pack (fun i => f i*r):= by rw [hp, pack_mul]
def rawNat (A: Jet) (r: ℕ) (hr: r ≤ cap): Jet:=
  divide (A.p*r) (A.q*r) (A.e*r) unit (fun i => A.f i*r) (fun i => A.g i*r)
    (times_word A.hp r) (times_word A.hq r)
    (times_clean A.cf r) (times_clean A.cg r) (times_bound A hr)
def rawMul (r: ℤ) (A: Jet): Jet:=
  if hr: r.natAbs ≤ cap then
    let Z:= A.rawNat r.natAbs hr
    if r < 0 then Z.neg else Z
  else (raw r).mul A
theorem Valid.rawNat (h: A.Valid x y s) {r: ℕ} (hr: r ≤ cap) :
    (A.rawNat r hr).Valid x y ((r: ℝ) / unit * s):= by
  refine divide_valid (hp:= times_word A.hp r) (hq:= times_word A.hq r)
    (cf:= times_clean A.cf r) (cg:= times_clean A.cg r) (hb:= times_bound A hr)
    unit_pos_nat ?_
  intro hx hy
  rw [diff, eval_mul, eval_mul, ← sub_mul,
    show (unit: ℝ)*(r/unit*s)*unit = ((unit:ℝ)*s)*r by
      rw [← mul_assoc, mul_div_cancel₀ _ unit_pos.ne']; ring,
    ← sub_mul, abs_mul, Nat.abs_cast, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (h hx hy) (Nat.cast_nonneg _)
theorem Valid.rawMul (h: A.Valid x y s) (r: ℤ) (hx: |x| ≤ 1) (hy: |y| ≤ 1) :
    (Jet.rawMul r A).Valid x y ((r: ℝ) / unit * s):= by
  unfold Jet.rawMul
  split
  next hr =>
    dsimp only
    split
    next hn =>
      have he: (r: ℝ) = -(r.natAbs: ℝ):= by
        exact_mod_cast (show r = -(r.natAbs: ℤ) by omega)
      rw [he, neg_div, neg_mul]
      exact (h.rawNat hr).neg
    next hn =>
      rw [show (r: ℝ) = (r.natAbs: ℝ) by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega: 0 ≤ r)]]
      exact h.rawNat hr
  next => exact (valid_raw r x y).mul h hx hy
end MOtie.Jet
end
section
noncomputable section
namespace MOtie
namespace Stat
def y (p h B C: ℝ): ℕ → ℝ
  | 0 => (p+h)*(p+2*h)*C
  | 1 => (p+h)*(B+(p+2*h)*C)
  | 2 => 1+(p+h)*(2*B+(p+2*h)*C)
  | _ => 3+(p+h)*(3*B+(p+2*h)*C)
def z (p h B C: ℝ): ℕ → ℝ
  | 0 => (1-p)*(1-p-h)*(1-p-2*h)*C
  | 1 => 3*(1-p)*(1-p-h)*(B+(p+2*h)*C)
  | 2 => 3*(1-p)*y p h B C 2
  | _ => p*y p h B C 3
def m (p h B C: ℝ): ℝ:=
  let Y:= y p h B C
  let Z:= z p h B C
  Y 0*Z 0 + Y 1*Z 1 + Y 2*Z 2 + Y 3*Z 3
def t (p h B C: ℝ): ℝ:=
  let Y:= y p h B C
  let Z:= z p h B C
  Y 0*Z 0*(Y 0)^2 + Y 1*Z 1*(Y 1)^2 + Y 2*Z 2*(Y 2)^2 + Y 3*Z 3*(Y 3)^2
def r (p h B C: ℝ) (i: ℕ): ℝ:=
  z p h B C i * (m p h B C*(y p h B C i)^2 - t p h B C)
def f₁ (p h B C: ℝ): ℝ:=
  let R:= r p h B C
  R 1 + 2*R 2 + 3*R 3
def f₂ (p h B C: ℝ): ℝ:=
  let R:= r p h B C
  R 0 + R 1 + R 2 + R 3
def grad (p h m: ℝ) (Z: ℕ → ℝ): ℕ → ℝ
  | 0 => 4*m*(Z 2+3*Z 3)
  | 1 => 4*m*(p+h)*(Z 1+2*Z 2+3*Z 3)
  | _ => 4*m*(p+h)*(p+2*h)*(Z 0+Z 1+Z 2+Z 3)
def g (p h B C: ℝ): ℕ → ℝ:= grad p h (m p h B C) (z p h B C)
end Stat
def triangleM (p h B C: ℝ): Fin 3 → ℝ:=
  fun i => Stat.g p h B C i.val
def triangleT (p h B C: ℝ): Fin 3 → ℝ:=
  fun i => Stat.grad p h 1 (fun j => Stat.z p h B C j * (Stat.y p h B C j)^2) i.val
def edgeM (p h: ℝ): Fin 3 → ℝ:=
  fun i => if i.val=0 then 4 else if i.val=1 then 8*(p+h) else 4*(p+h)*(p+2*h)
end MOtie
end
end
section
noncomputable section
namespace MOtie
open Set
open scoped NNReal
private lemma step_deriv (u u₁ u₂: ℝ → ℝ → ℝ)
    (hd: ∀ s t a b, HasDerivAt (fun q: ℝ => u (s+q*a) (t+q*b))
      (u₁ s t*a+u₂ s t*b) 0)
    (s t a b q: ℝ) :
    HasDerivAt (fun z: ℝ => u (s+z*a) (t+z*b))
      (u₁ (s+q*a) (t+q*b)*a+u₂ (s+q*a) (t+q*b)*b) q:= by
  have h:= hd (s+q*a) (t+q*b) a b
  have h' := h.comp_of_eq q ((hasDerivAt_id' q).sub_const q) (sub_self q).symm
  simp only [Function.comp_def,mul_one] at h'
  have he (a x z: ℝ): x + q*a + (z-q)*a = x+z*a:= by ring
  simp only [he] at h'
  exact h'
private lemma segment_in (x r s t q: ℝ) (hs: |s-x| ≤ r) (ht: |t-x| ≤ r)
    (hq: q ∈ Ico (0: ℝ) 1): |s+q*(t-s)-x| ≤ r:= by
  rw [show s+q*(t-s)-x = (1-q)*(s-x) + q*(t-x) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hq.2.le),abs_of_nonneg hq.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hq.2.le))
    (mul_le_mul_of_nonneg_left ht hq.1)).trans (by linarith)
private lemma half_lipschitz (u u₁ u₂: ℝ → ℝ → ℝ) (x y r: ℝ)
    (hd: ∀ s t a b, HasDerivAt (fun q: ℝ => u (s+q*a) (t+q*b))
      (u₁ s t*a+u₂ s t*b) 0)
    (hb: ∀ s t, |s-x| ≤ r → |t-y| ≤ r → |u₁ s t|+|u₂ s t| ≤ 1/2)
    (s t p q: ℝ) (hs: |s-x| ≤ r) (ht: |t-y| ≤ r)
    (hp: |p-x| ≤ r) (hq: |q-y| ≤ r) :
    |u p q - u s t| ≤ 1/2 * max |p-s| |q-t| := by
  have h:= norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f:= fun z: ℝ => u (s+z*(p-s)) (t+z*(q-t)))
    (C:= 1/2 * max |p-s| |q-t|)
    (fun z _ => (step_deriv u u₁ u₂ hd s t (p-s) (q-t) z).hasDerivWithinAt)
  have h' := h (by
    intro z hz
    have hrow:= hb _ _ (segment_in x r s p z hs hp hz) (segment_in y r t q z ht hq hz)
    rw [Real.norm_eq_abs]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_right hrow ((abs_nonneg _).trans (le_max_left _ _)))
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)))
  simpa only [Real.norm_eq_abs,one_mul,zero_mul,add_zero,
    show s+(p-s)=p by ring,show t+(q-t)=q by ring] using h'
private lemma fixed_box {Z: Type*} [MetricSpace Z] [CompleteSpace Z]
    (T: Z → Z) (c: Z) (r: ℝ) (hr: 0 ≤ r)
    (h0: dist (T c) c ≤ r/2)
    (hl: ∀ p q, dist p c ≤ r → dist q c ≤ r →
      dist (T p) (T q) ≤ 1/2 * dist p q) :
    ∃ p, dist p c ≤ r ∧ T p = p:= by
  let C:= Metric.closedBall c r
  have hc: c ∈ C:= Metric.mem_closedBall_self hr
  have hmaps: MapsTo T C C:= by
    intro p hp
    rw [Metric.mem_closedBall]
    apply (dist_triangle (T p) (T c) c).trans
    have hpc:= Metric.mem_closedBall.mp hp
    linarith only [hl p c hpc (Metric.mem_closedBall.mp hc),hpc,h0]
  let k: ℝ≥0:= ⟨1/2,by norm_num⟩
  have htk: ContractingWith k (hmaps.restrict T C C):= by
    refine ⟨?_,LipschitzWith.of_dist_le_mul ?_⟩
    · change (1:ℝ)/2 < 1
      norm_num
    · intro p q
      exact hl p.val q.val (Metric.mem_closedBall.mp p.property)
        (Metric.mem_closedBall.mp q.property)
  obtain ⟨p,hp,hfix,_⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmaps htk hc (edist_ne_top _ _)
  exact ⟨p,Metric.mem_closedBall.mp hp,hfix⟩
theorem stationary_root (f g f₁ f₂ g₁ g₂: ℝ → ℝ → ℝ) (x y r a b c d: ℝ)
    (hr: 0 < r) (hdet: a*d-b*c ≠ 0)
    (hd: ∀ s t u v, HasDerivAt (fun q: ℝ => f (s+q*u) (t+q*v))
      (f₁ s t*u + f₂ s t*v) 0 ∧
      HasDerivAt (fun q: ℝ => g (s+q*u) (t+q*v)) (g₁ s t*u + g₂ s t*v) 0)
    (hF: |a*f x y+b*g x y| ≤ r/2) (hG: |c*f x y+d*g x y| ≤ r/2)
    (hj: ∀ s t, |s-x| ≤ r → |t-y| ≤ r →
      |1-(a*f₁ s t+b*g₁ s t)|+|a*f₂ s t+b*g₂ s t| ≤ 1/2 ∧
      |c*f₁ s t+d*g₁ s t|+|1-(c*f₂ s t+d*g₂ s t)| ≤ 1/2) :
    ∃ s t, |s-x| ≤ r ∧ |t-y| ≤ r ∧ f s t=0 ∧ g s t=0:= by
  let U (s t: ℝ):= s - (a*f s t+b*g s t)
  let V (s t: ℝ):= t - (c*f s t+d*g s t)
  let T (z: ℝ × ℝ):= (U z.1 z.2,V z.1 z.2)
  have hu:= half_lipschitz U (fun s t => 1-(a*f₁ s t+b*g₁ s t))
    (fun s t => -(a*f₂ s t+b*g₂ s t)) x y r (by
      intro s t u v
      obtain ⟨df,dg⟩ := hd s t u v
      have hv:= (((hasDerivAt_id' (0:ℝ)).mul_const u).const_add s).sub
        ((df.const_mul a).add (dg.const_mul b))
      rw [show (1-(a*f₁ s t+b*g₁ s t))*u + -(a*f₂ s t+b*g₂ s t)*v =
        1*u - (a*(f₁ s t*u + f₂ s t*v) + b*(g₁ s t*u + g₂ s t*v)) by ring]
      exact hv)
    (fun s t h1 h2 => by rw [abs_neg]; exact (hj s t h1 h2).1)
  have hv:= half_lipschitz V (fun s t => -(c*f₁ s t+d*g₁ s t))
    (fun s t => 1-(c*f₂ s t+d*g₂ s t)) x y r (by
      intro s t u v
      obtain ⟨df,dg⟩ := hd s t u v
      have hu:= (((hasDerivAt_id' (0:ℝ)).mul_const v).const_add t).sub
        ((df.const_mul c).add (dg.const_mul d))
      rw [show -(c*f₁ s t+d*g₁ s t)*u + (1-(c*f₂ s t+d*g₂ s t))*v =
        1*v - (c*(f₁ s t*u + f₂ s t*v) + d*(g₁ s t*u + g₂ s t*v)) by ring]
      exact hu)
    (fun s t h1 h2 => by rw [abs_neg]; exact (hj s t h1 h2).2)
  have h0: dist (T (x,y)) (x,y) ≤ r/2:= by
    simp only [T,U,V,Prod.dist_eq,Real.dist_eq,sub_right_comm x _ x,
      sub_right_comm y _ y,sub_self,zero_sub,abs_neg]
    exact max_le hF hG
  have hl: ∀ p q, dist p (x,y) ≤ r → dist q (x,y) ≤ r →
      dist (T p) (T q) ≤ 1/2 * dist p q:= by
    intro p q
    simp only [T,Prod.dist_eq,Real.dist_eq,max_le_iff]
    rintro ⟨hp1,hp2⟩ ⟨hq1,hq2⟩
    exact ⟨hu _ _ _ _ hq1 hq2 hp1 hp2,hv _ _ _ _ hq1 hq2 hp1 hp2⟩
  obtain ⟨⟨s,t⟩,hb,he⟩ := fixed_box T (x,y) r hr.le h0 hl
  simp only [Prod.dist_eq,Real.dist_eq,max_le_iff] at hb
  have h1: s - (a*f s t+b*g s t) = s:= congrArg Prod.fst he
  have h2: t - (c*f s t+d*g s t) = t:= congrArg Prod.snd he
  refine ⟨s,t,hb.1,hb.2,?_,?_⟩
  · apply (mul_eq_zero.mp (show (a*d-b*c)*f s t = 0 from ?_)).resolve_left hdet
    linarith only [congrArg (fun z: ℝ => d*z) h1,congrArg (fun z: ℝ => b*z) h2]
  · apply (mul_eq_zero.mp (show (a*d-b*c)*g s t = 0 from ?_)).resolve_left hdet
    linarith only [congrArg (fun z: ℝ => c*z) h1,congrArg (fun z: ℝ => a*z) h2]
end MOtie
end
end
section
noncomputable section
namespace MOtie.Stat
def dy (p h u v: ℝ): ℕ → ℝ
  | 0 => (p+h)*(p+2*h)*v
  | 1 => (p+h)*(u+(p+2*h)*v)
  | 2 => (p+h)*(2*u+(p+2*h)*v)
  | _ => (p+h)*(3*u+(p+2*h)*v)
def dz (p h u v: ℝ): ℕ → ℝ
  | 0 => (1-p)*(1-p-h)*(1-p-2*h)*v
  | 1 => 3*(1-p)*(1-p-h)*(u+(p+2*h)*v)
  | 2 => 3*(1-p)*dy p h u v 2
  | _ => p*dy p h u v 3
def dmTerm (p h B C u v: ℝ) (i: ℕ): ℝ:=
  dy p h u v i * z p h B C i + y p h B C i * dz p h u v i
def dtTerm (p h B C u v: ℝ) (i: ℕ): ℝ:=
  let Y:= y p h B C i
  let Y' := dy p h u v i
  dmTerm p h B C u v i * Y^2 + Y * z p h B C i * (Y'*Y+Y*Y')
def dm (p h B C u v: ℝ): ℝ:=
  let D:= dmTerm p h B C u v
  D 0 + D 1 + D 2 + D 3
def dt (p h B C u v: ℝ): ℝ:=
  let D:= dtTerm p h B C u v
  D 0 + D 1 + D 2 + D 3
def dr (p h B C u v: ℝ) (i: ℕ): ℝ:=
  let Y:= y p h B C i
  let Y' := dy p h u v i
  let M:= m p h B C
  dz p h u v i * (M*Y^2-t p h B C) + z p h B C i *
    (dm p h B C u v * Y^2 + M*(Y'*Y+Y*Y') - dt p h B C u v)
def df₁ (p h B C u v: ℝ): ℝ:=
  let D:= dr p h B C u v
  D 1 + 2*D 2 + 3*D 3
def df₂ (p h B C u v: ℝ): ℝ:=
  let D:= dr p h B C u v
  D 0 + D 1 + D 2 + D 3
theorem deriv_stat (p h B C u v: ℝ) :
    HasDerivAt (fun q: ℝ => f₁ p h (B+q*u) (C+q*v)) (df₁ p h B C u v) 0 ∧
    HasDerivAt (fun q: ℝ => f₂ p h (B+q*u) (C+q*v)) (df₂ p h B C u v) 0:= by
  have hu: HasDerivAt (fun q: ℝ => B+q*u) u 0:= by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const u).const_add B)
  have hv: HasDerivAt (fun q: ℝ => C+q*v) v 0:= by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const v).const_add C)
  have hy (i: ℕ) :
      HasDerivAt (fun q: ℝ => y p h (B+q*u) (C+q*v) i) (dy p h u v i) 0:= by
    rcases i with _|_|_|i
    · exact hv.const_mul _
    · exact (hu.add (hv.const_mul (p+2*h))).const_mul _
    · exact (((hu.const_mul 2).add (hv.const_mul (p+2*h))).const_mul (p+h)).const_add 1
    · exact (((hu.const_mul 3).add (hv.const_mul (p+2*h))).const_mul (p+h)).const_add 3
  have hz (i: ℕ) :
      HasDerivAt (fun q: ℝ => z p h (B+q*u) (C+q*v) i) (dz p h u v i) 0:= by
    rcases i with _|_|_|i
    · exact hv.const_mul _
    · exact (hu.add (hv.const_mul (p+2*h))).const_mul _
    · exact (hy 2).const_mul _
    · exact (hy 3).const_mul _
  have dm0 (i: ℕ) :
      HasDerivAt (fun q: ℝ => y p h (B+q*u) (C+q*v) i * z p h (B+q*u) (C+q*v) i)
        (dmTerm p h B C u v i) 0:= by
    simpa only [dmTerm,zero_mul,add_zero] using! (hy i).mul (hz i)
  have dm1: HasDerivAt (fun q: ℝ => m p h (B+q*u) (C+q*v)) (dm p h B C u v) 0:=
    (((dm0 0).add (dm0 1)).add (dm0 2)).add (dm0 3)
  have dt0 (i: ℕ) :
      HasDerivAt (fun q: ℝ => y p h (B+q*u) (C+q*v) i * z p h (B+q*u) (C+q*v) i *
        (y p h (B+q*u) (C+q*v) i)^2) (dtTerm p h B C u v i) 0:= by
    simpa only [dtTerm,sq,Pi.mul_apply,zero_mul,add_zero] using! (dm0 i).mul ((hy i).mul (hy i))
  have dt1: HasDerivAt (fun q: ℝ => t p h (B+q*u) (C+q*v)) (dt p h B C u v) 0:=
    (((dt0 0).add (dt0 1)).add (dt0 2)).add (dt0 3)
  have dr1 (i: ℕ) :
      HasDerivAt (fun q: ℝ => r p h (B+q*u) (C+q*v) i) (dr p h B C u v i) 0:= by
    simpa only [r,dr,sq,Pi.mul_apply,Pi.sub_apply,zero_mul,add_zero] using!
      (hz i).mul ((dm1.mul ((hy i).mul (hy i))).sub dt1)
  exact ⟨((dr1 1).add ((dr1 2).const_mul 2)).add ((dr1 3).const_mul 3),
    (((dr1 0).add (dr1 1)).add (dr1 2)).add (dr1 3)⟩
theorem jacobian (p h B C u v: ℝ) :
    df₁ p h B C u v = df₁ p h B C 1 0*u + df₁ p h B C 0 1*v ∧
    df₂ p h B C u v = df₂ p h B C 1 0*u + df₂ p h B C 0 1*v:= by
  have hy (i: ℕ): dy p h u v i = dy p h 1 0 i*u + dy p h 0 1 i*v:= by
    rcases i with _|_|_|i <;> simp only [dy] <;> ring
  have hz (i: ℕ): dz p h u v i = dz p h 1 0 i*u + dz p h 0 1 i*v:= by
    rcases i with _|_|_|i <;> simp only [dz,hy] <;> ring
  have hm0 (i: ℕ): dmTerm p h B C u v i =
      dmTerm p h B C 1 0 i*u + dmTerm p h B C 0 1 i*v:= by
    simp only [dmTerm,hy,hz]
    ring
  have ht0 (i: ℕ): dtTerm p h B C u v i =
      dtTerm p h B C 1 0 i*u + dtTerm p h B C 0 1 i*v:= by
    simp only [dtTerm,hy,hm0]
    ring
  have hm: dm p h B C u v = dm p h B C 1 0*u + dm p h B C 0 1*v:= by
    simp only [dm,hm0]
    ring
  have ht: dt p h B C u v = dt p h B C 1 0*u + dt p h B C 0 1*v:= by
    simp only [dt,ht0]
    ring
  have hr (i: ℕ): dr p h B C u v i =
      dr p h B C 1 0 i*u + dr p h B C 0 1 i*v:= by
    simp only [dr,hm,ht,hy,hz]
    ring
  constructor <;> simp only [df₁,df₂,hr] <;> ring
theorem partials (p h B C u v: ℝ) :
    HasDerivAt (fun q: ℝ => f₁ p h (B+q*u) (C+q*v))
      (df₁ p h B C 1 0*u + df₁ p h B C 0 1*v) 0 ∧
    HasDerivAt (fun q: ℝ => f₂ p h (B+q*u) (C+q*v))
      (df₂ p h B C 1 0*u + df₂ p h B C 0 1*v) 0:= by
  rw [← (jacobian p h B C u v).1,← (jacobian p h B C u v).2]
  exact deriv_stat p h B C u v
theorem critical (p h x y r a b c d: ℝ) (hr: 0 < r) (hdet: a*d-b*c ≠ 0)
    (hF: |a*f₁ p h x y+b*f₂ p h x y| ≤ r/2)
    (hG: |c*f₁ p h x y+d*f₂ p h x y| ≤ r/2)
    (hj: ∀ s t, |s-x| ≤ r → |t-y| ≤ r →
      |1-(a*df₁ p h s t 1 0+b*df₂ p h s t 1 0)| +
        |a*df₁ p h s t 0 1+b*df₂ p h s t 0 1| ≤ 1/2 ∧
      |c*df₁ p h s t 1 0+d*df₂ p h s t 1 0| +
        |1-(c*df₁ p h s t 0 1+d*df₂ p h s t 0 1)| ≤ 1/2) :
    ∃ B C, |B-x| ≤ r ∧ |C-y| ≤ r ∧ f₁ p h B C = 0 ∧ f₂ p h B C = 0:=
  stationary_root (f₁ p h) (f₂ p h) (fun s t => df₁ p h s t 1 0)
    (fun s t => df₁ p h s t 0 1) (fun s t => df₂ p h s t 1 0)
    (fun s t => df₂ p h s t 0 1) x y r a b c d hr hdet (partials p h) hF hG hj
end MOtie.Stat
end
end
section
noncomputable section
namespace MOtie.Stat
private lemma moments (p h B C: ℝ) (hu: p+h ≠ 0) (hv: p+2*h ≠ 0) (k: ℕ) :
    triMoment p h 1 B C (k+1) =
      z p h B C 0 * (y p h B C 0)^k + z p h B C 1 * (y p h B C 1)^k +
      z p h B C 2 * (y p h B C 2)^k + z p h B C 3 * (y p h B C 3)^k:= by
  have sy (i: ℕ) (hi: i < 4): score p h 1 B C i = y p h B C i:= by
    interval_cases i <;> norm_num [score,y,Nat.choose] <;> ring
  have e0: z p h B C 0 =
      (1-p)*(1-p-h)*(1-p-2*h)/((p+h)*(p+2*h))*y p h B C 0:= by
    rw [z,y]
    have hv' : p+h*2 ≠ 0:= by rwa [mul_comm h 2]
    field_simp [hv']
  have e1: z p h B C 1 =
      3*(1-p)*(1-p-h)/(p+h)*y p h B C 1:= by
    rw [z,y]
    field_simp
  have e2: z p h B C 2 = 3*(1-p)*y p h B C 2:= rfl
  have e3: z p h B C 3 = p*y p h B C 3:= rfl
  simp only [triMoment,sy 0 (by decide),sy 1 (by decide),sy 2 (by decide),
    sy 3 (by decide),e0,e1,e2,e3,pow_succ]
  ring
theorem m_eq (p h B C: ℝ) (hu: p+h ≠ 0) (hv: p+2*h ≠ 0) :
    m p h B C = triMoment p h 1 B C 2:= by
  rw [moments p h B C hu hv 1]
  unfold m
  ring
theorem t_eq (p h B C: ℝ) (hu: p+h ≠ 0) (hv: p+2*h ≠ 0) :
    t p h B C = triMoment p h 1 B C 4:= by
  rw [moments p h B C hu hv 3]
  unfold t
  ring
private lemma radial (p h B C: ℝ) :
    r p h B C 2 + 3*r p h B C 3 +
      B*(p+h)*f₁ p h B C + C*(p+h)*(p+2*h)*f₂ p h B C = 0:= by
  have hz: y p h B C 0*r p h B C 0 + y p h B C 1*r p h B C 1 +
      y p h B C 2*r p h B C 2 + y p h B C 3*r p h B C 3 = 0:= by
    unfold r m t
    ring
  simp only [y] at hz
  unfold f₁ f₂
  linarith only [hz]
private lemma grad_zeros (p h B C: ℝ)
    (hf: f₁ p h B C = 0) (hg: f₂ p h B C = 0) :
    ∀ i: Fin 3, grad p h 1 (r p h B C) i.val = 0:= by
  have ha:= radial p h B C
  rw [hf,hg,mul_zero,mul_zero,add_zero,add_zero] at ha
  intro i
  fin_cases i
  · change 4*1*(r p h B C 2 + 3*r p h B C 3) = 0
    rw [ha,mul_zero]
  · change 4*1*(p+h)*f₁ p h B C = 0
    rw [hf,mul_zero]
  · change 4*1*(p+h)*(p+2*h)*f₂ p h B C = 0
    rw [hg,mul_zero]
private lemma grad_id (p h L M T: ℝ) (Y Z: ℕ → ℝ) (hL: T = L*M^2)
    (i: Fin 3) :
    M * (L * grad p h M Z i.val -
         grad p h 1 (fun j => Z j*(Y j)^2) i.val) =
      -grad p h 1 (fun j => Z j*(M*(Y j)^2-T)) i.val:= by
  subst T
  fin_cases i <;> norm_num [grad] <;> ring
theorem gradient_zero (p h B C: ℝ) (hm: 0 < m p h B C)
    (hf: f₁ p h B C = 0) (hg: f₂ p h B C = 0) :
    (t p h B C / (m p h B C)^2) • triangleM p h B C - triangleT p h B C = 0:= by
  funext i
  have h0: t p h B C = (t p h B C / (m p h B C)^2) * (m p h B C)^2:=
    (div_mul_cancel₀ _ (pow_ne_zero _ hm.ne')).symm
  have he:= grad_id p h _ _ _ (y p h B C) (z p h B C) h0 i
  change m p h B C * ((t p h B C / (m p h B C)^2) * triangleM p h B C i -
    triangleT p h B C i) = -grad p h 1 (r p h B C) i.val at he
  rw [grad_zeros p h B C hf hg i,neg_zero] at he
  exact (mul_eq_zero.mp he).resolve_left hm.ne'
theorem stat_certificate (p h B C: ℝ) (hu: p+h ≠ 0) (hv: p+2*h ≠ 0)
    (hm: 0 < m p h B C) (hf: f₁ p h B C = 0) (hg: f₂ p h B C = 0) :
    chart p h (t p h B C / (m p h B C)^2) ∧
    (t p h B C / (m p h B C)^2) • triangleM p h B C - triangleT p h B C = 0:= by
  refine ⟨Or.inr ⟨B,C,?_,?_⟩,gradient_zero p h B C hm hf hg⟩
  · rwa [← m_eq p h B C hu hv]
  · rw [m_eq p h B C hu hv,t_eq p h B C hu hv]
end MOtie.Stat
end
end
section
noncomputable section
namespace MOtie
open Finset
variable {n: ℕ}
private lemma evaluate_row (M: (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (z: Fin n → ℝ) (i: Fin n) :
    M z i = ∑ j: Fin n, M (fun k => if k=j then (1:ℝ) else 0) i * z j:= by
  have h: (∑ j: Fin n, z j • (fun k => if k=j then (1:ℝ) else 0)) = z:= by
    ext k
    simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
  calc
    M z i = M (∑ j: Fin n, z j • (fun k => if k=j then (1:ℝ) else 0)) i:=
      congrArg (fun v => M v i) h.symm
    _ = _:= by simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
private lemma weighted_lock (M: (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (a z: Fin n → ℝ) (ha: ∀ i, 0 < a i)
    (hc: ∀ i, |z i - M z i| +
      (∑ j: Fin n, |M (fun k => if k=j then (1:ℝ) else 0) i| * a j) < a i) :
    ∀ i, |z i| < a i:= by
  intro i
  by_contra! h
  let r (j: Fin n):= |z j| / a j
  obtain ⟨k,_,hk⟩ := exists_max_image univ r ⟨i,mem_univ i⟩
  have h1: 1 ≤ r k:=
    le_trans ((le_div_iff₀ (ha i)).mpr (by simpa using h)) (hk i (mem_univ i))
  have h0: 0 < r k:= lt_of_lt_of_le zero_lt_one h1
  have hmax (j: Fin n): |z j| ≤ r k * a j:=
    (div_le_iff₀ (ha j)).mp (hk j (mem_univ j))
  have heq: r k * a k = |z k| := div_mul_cancel₀ _ (ha k).ne'
  have hm: |M z k| ≤ r k *
      ∑ j: Fin n, |M (fun l => if l=j then (1:ℝ) else 0) k| * a j:= by
    rw [evaluate_row M z k, mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j _
    rw [abs_mul,mul_left_comm (r k)]
    exact mul_le_mul_of_nonneg_left (hmax j) (abs_nonneg _)
  have hz: |z k| ≤ |z k - M z k| + |M z k| := by
    simpa using abs_add_le (z k-M z k) (M z k)
  have hdi: |z k-M z k| ≤ r k * |z k-M z k| := by
    simpa using mul_le_mul_of_nonneg_right h1 (abs_nonneg (z k-M z k))
  have hf:= mul_lt_mul_of_pos_left (hc k) h0
  rw [mul_add,heq] at hf
  exact hf.not_ge (hz.trans (add_le_add hdi hm))
theorem linear_root {n: ℕ} (Y R: (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (g t a: Fin n → ℝ) (ha: ∀ i, 0 < a i)
    (hc: ∀ i, |R (g - Y t) i| +
      (∑ j: Fin n, |(if i=j then (1:ℝ) else 0) -
        R (Y (fun k => if k=j then 1 else 0)) i| * a j) < a i) :
    Function.Bijective Y ∧ ∃ x, Y x = g ∧ ∀ i, |x i - t i| ≤ a i:= by
  let M: (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ):= LinearMap.id - R.comp Y
  have hbound (z: Fin n → ℝ)
      (h: ∀ i, |R (Y z) i| ≤ |R (g - Y t) i|): ∀ i, |z i| < a i:= by
    apply weighted_lock M a z ha
    intro i
    have he: z i - M z i = R (Y z) i:= by
      change z i - (z i - R (Y z) i) = _
      ring
    rw [he]
    exact (add_le_add_left (h i) _).trans_lt (hc i)
  have hinj: Function.Injective Y:= by
    apply (injective_iff_map_eq_zero Y).mpr
    intro z hz
    funext i
    change z i = 0
    by_contra hi
    let c:= a i / |z i|
    have hp: 0 < c:= div_pos (ha i) (abs_pos.mpr hi)
    have h0: Y (c • z) = 0:= by rw [map_smul,hz,smul_zero]
    have h1:= hbound (c • z) (by intro j; rw [h0,map_zero]; simp) i
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hp] at h1
    exact h1.ne (div_mul_cancel₀ _ (abs_pos.mpr hi).ne')
  have hsurj: Function.Surjective Y:= LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨x,hx⟩ := hsurj g
  refine ⟨⟨hinj,hsurj⟩,x,hx,fun i => ?_⟩
  exact (hbound (x-t) (by intro j; rw [map_sub,hx]) i).le
end MOtie
end
end
section
namespace MOtie.Jet
variable {x y s t: ℝ} {A: Jet}
theorem valid_zero (x y: ℝ): (num 0).Valid x y 0:= by
  simpa only [Int.cast_zero] using valid_num 0 x y
theorem valid_one (x y: ℝ): (num 1).Valid x y 1:= by
  simpa only [Int.cast_one] using valid_num 1 x y
theorem valid_three (x y: ℝ): (num 3).Valid x y 3:= by
  simpa only [Int.cast_ofNat] using valid_num 3 x y
theorem Valid.twice (h: A.Valid x y s): (A.scale 2).Valid x y (2*s):= by
  rw [mul_comm]
  simpa only [Int.cast_ofNat] using h.scale 2
theorem Valid.thrice (h: A.Valid x y s): (A.scale 3).Valid x y (3*s):= by
  rw [mul_comm]
  simpa only [Int.cast_ofNat] using h.scale 3
theorem Valid.quad (h: A.Valid x y s): (A.scale 4).Valid x y (4*s):= by
  rw [mul_comm]
  simpa only [Int.cast_ofNat] using h.scale 4
theorem Valid.sq (h: A.Valid x y s) (hx: |x| ≤ 1) (hy: |y| ≤ 1) :
    (A.mul A).Valid x y (s^2):= by
  rw [pow_two]
  exact h.mul h hx hy
end MOtie.Jet
namespace MOtie.JetStat
open Jet
structure At (P H U V: Jet) (x y p h B C: ℝ): Prop where
  hx: |x| ≤ 1
  hy: |y| ≤ 1
  hp: P.Valid x y p
  hh: H.Valid x y h
  hb: U.Valid x y B
  hc: V.Valid x y C
structure Dir (R S: Jet) (x y u v: ℝ): Prop where
  hu: R.Valid x y u
  hv: S.Valid x y v
variable {x y p h B C u v: ℝ} {P H U V R S: Jet}
def pick4 {α: Type} (a b c d: α): ℕ → α
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d
def pick3 {α: Type} (a b c: α): ℕ → α
  | 0 => a
  | 1 => b
  | _ => c
lemma valid_pick4 {a b c d: Jet} {r s t w: ℝ}
    (ha: a.Valid x y r) (hb: b.Valid x y s) (hc: c.Valid x y t) (hd: d.Valid x y w) :
    ∀ i: ℕ, (pick4 a b c d i).Valid x y (pick4 r s t w i)
  | 0 => ha
  | 1 => hb
  | 2 => hc
  | _ + 3 => hd
lemma valid_pick3 {a b c: Jet} {r s t: ℝ}
    (ha: a.Valid x y r) (hb: b.Valid x y s) (hc: c.Valid x y t) :
    ∀ i: ℕ, (pick3 a b c i).Valid x y (pick3 r s t i)
  | 0 => ha
  | 1 => hb
  | _ + 2 => hc
def yJ (P H U V: Jet): ℕ → Jet:=
  pick4
    (((P.add H).mul (P.add (H.scale 2))).mul V)
    ((P.add H).mul (U.add ((P.add (H.scale 2)).mul V)))
    ((num 1).add ((P.add H).mul ((U.scale 2).add ((P.add (H.scale 2)).mul V))))
    ((num 3).add ((P.add H).mul ((U.scale 3).add ((P.add (H.scale 2)).mul V))))
theorem At.yJ (e: At P H U V x y p h B C) :
    ∀ i: ℕ, (yJ P H U V i).Valid x y (Stat.y p h B C i):=
  valid_pick4
    (((e.hp.add e.hh).mul (e.hp.add (e.hh.twice)) e.hx e.hy).mul e.hc e.hx e.hy)
    ((e.hp.add e.hh).mul (e.hb.add ((e.hp.add (e.hh.twice)).mul e.hc e.hx e.hy)) e.hx e.hy)
    ((valid_one x y).add ((e.hp.add e.hh).mul ((e.hb.twice).add ((e.hp.add (e.hh.twice)).mul e.hc e.hx e.hy)) e.hx e.hy))
    ((valid_three x y).add ((e.hp.add e.hh).mul ((e.hb.thrice).add ((e.hp.add (e.hh.twice)).mul e.hc e.hx e.hy)) e.hx e.hy))
def zJ (P H U V: Jet): ℕ → Jet:=
  pick4
    (((((num 1).sub P).mul (((num 1).sub P).sub H)).mul (((num 1).sub P).sub (H.scale 2))).mul V)
    (((((num 1).sub P).scale 3).mul (((num 1).sub P).sub H)).mul (U.add ((P.add (H.scale 2)).mul V)))
    ((((num 1).sub P).scale 3).mul (yJ P H U V 2))
    (P.mul (yJ P H U V 3))
theorem At.zJ (e: At P H U V x y p h B C) :
    ∀ i: ℕ, (zJ P H U V i).Valid x y (Stat.z p h B C i):=
  valid_pick4
    (((((valid_one x y).sub e.hp).mul (((valid_one x y).sub e.hp).sub e.hh) e.hx e.hy).mul (((valid_one x y).sub e.hp).sub (e.hh.twice)) e.hx e.hy).mul e.hc e.hx e.hy)
    (((((valid_one x y).sub e.hp).thrice).mul (((valid_one x y).sub e.hp).sub e.hh) e.hx e.hy).mul (e.hb.add ((e.hp.add (e.hh.twice)).mul e.hc e.hx e.hy)) e.hx e.hy)
    ((((valid_one x y).sub e.hp).thrice).mul (e.yJ 2) e.hx e.hy)
    (e.hp.mul (e.yJ 3) e.hx e.hy)
def mJ (P H U V: Jet): Jet:=
  (((((yJ P H U V 0).mul (zJ P H U V 0)).add ((yJ P H U V 1).mul (zJ P H U V 1))).add ((yJ P H U V 2).mul (zJ P H U V 2))).add ((yJ P H U V 3).mul (zJ P H U V 3)))
theorem At.mJ (e: At P H U V x y p h B C) :
    (mJ P H U V).Valid x y (Stat.m p h B C):=
  (((((e.yJ 0).mul (e.zJ 0) e.hx e.hy).add ((e.yJ 1).mul (e.zJ 1) e.hx e.hy)).add ((e.yJ 2).mul (e.zJ 2) e.hx e.hy)).add ((e.yJ 3).mul (e.zJ 3) e.hx e.hy))
def tJ (P H U V: Jet): Jet:=
  ((((((yJ P H U V 0).mul (zJ P H U V 0)).mul ((yJ P H U V 0).mul (yJ P H U V 0))).add (((yJ P H U V 1).mul (zJ P H U V 1)).mul ((yJ P H U V 1).mul (yJ P H U V 1)))).add (((yJ P H U V 2).mul (zJ P H U V 2)).mul ((yJ P H U V 2).mul (yJ P H U V 2)))).add (((yJ P H U V 3).mul (zJ P H U V 3)).mul ((yJ P H U V 3).mul (yJ P H U V 3))))
theorem At.tJ (e: At P H U V x y p h B C) :
    (tJ P H U V).Valid x y (Stat.t p h B C):=
  ((((((e.yJ 0).mul (e.zJ 0) e.hx e.hy).mul ((e.yJ 0).sq e.hx e.hy) e.hx e.hy).add (((e.yJ 1).mul (e.zJ 1) e.hx e.hy).mul ((e.yJ 1).sq e.hx e.hy) e.hx e.hy)).add (((e.yJ 2).mul (e.zJ 2) e.hx e.hy).mul ((e.yJ 2).sq e.hx e.hy) e.hx e.hy)).add (((e.yJ 3).mul (e.zJ 3) e.hx e.hy).mul ((e.yJ 3).sq e.hx e.hy) e.hx e.hy))
def rJ (P H U V: Jet) (i: ℕ): Jet:=
  ((zJ P H U V i).mul (((mJ P H U V).mul ((yJ P H U V i).mul (yJ P H U V i))).sub (tJ P H U V)))
theorem At.rJ (e: At P H U V x y p h B C) (i: ℕ) :
    (rJ P H U V i).Valid x y (Stat.r p h B C i):=
  ((e.zJ i).mul (((e.mJ).mul ((e.yJ i).sq e.hx e.hy) e.hx e.hy).sub (e.tJ)) e.hx e.hy)
def f₁J (P H U V: Jet): Jet:=
  (((rJ P H U V 1).add ((rJ P H U V 2).scale 2)).add ((rJ P H U V 3).scale 3))
theorem At.f₁J (e: At P H U V x y p h B C) :
    (f₁J P H U V).Valid x y (Stat.f₁ p h B C):=
  (((e.rJ 1).add ((e.rJ 2).twice)).add ((e.rJ 3).thrice))
def f₂J (P H U V: Jet): Jet:=
  ((((rJ P H U V 0).add (rJ P H U V 1)).add (rJ P H U V 2)).add (rJ P H U V 3))
theorem At.f₂J (e: At P H U V x y p h B C) :
    (f₂J P H U V).Valid x y (Stat.f₂ p h B C):=
  ((((e.rJ 0).add (e.rJ 1)).add (e.rJ 2)).add (e.rJ 3))
def gJ (P H U V: Jet): ℕ → Jet:=
  pick3
    (((mJ P H U V).scale 4).mul ((zJ P H U V 2).add ((zJ P H U V 3).scale 3)))
    ((((mJ P H U V).scale 4).mul (P.add H)).mul (((zJ P H U V 1).add ((zJ P H U V 2).scale 2)).add ((zJ P H U V 3).scale 3)))
    (((((mJ P H U V).scale 4).mul (P.add H)).mul (P.add (H.scale 2))).mul ((((zJ P H U V 0).add (zJ P H U V 1)).add (zJ P H U V 2)).add (zJ P H U V 3)))
theorem At.gJ (e: At P H U V x y p h B C) :
    ∀ i: ℕ, (gJ P H U V i).Valid x y (Stat.g p h B C i):=
  valid_pick3
    (((e.mJ).quad).mul ((e.zJ 2).add ((e.zJ 3).thrice)) e.hx e.hy)
    ((((e.mJ).quad).mul (e.hp.add e.hh) e.hx e.hy).mul (((e.zJ 1).add ((e.zJ 2).twice)).add ((e.zJ 3).thrice)) e.hx e.hy)
    (((((e.mJ).quad).mul (e.hp.add e.hh) e.hx e.hy).mul (e.hp.add (e.hh.twice)) e.hx e.hy).mul ((((e.zJ 0).add (e.zJ 1)).add (e.zJ 2)).add (e.zJ 3)) e.hx e.hy)
def dyJ (P H R S: Jet): ℕ → Jet:=
  pick4
    (((P.add H).mul (P.add (H.scale 2))).mul S)
    ((P.add H).mul (R.add ((P.add (H.scale 2)).mul S)))
    ((P.add H).mul ((R.scale 2).add ((P.add (H.scale 2)).mul S)))
    ((P.add H).mul ((R.scale 3).add ((P.add (H.scale 2)).mul S)))
theorem At.dyJ (e: At P H U V x y p h B C) (d: Dir R S x y u v) :
    ∀ i: ℕ, (dyJ P H R S i).Valid x y (Stat.dy p h u v i):=
  valid_pick4
    (((e.hp.add e.hh).mul (e.hp.add (e.hh.twice)) e.hx e.hy).mul d.hv e.hx e.hy)
    ((e.hp.add e.hh).mul (d.hu.add ((e.hp.add (e.hh.twice)).mul d.hv e.hx e.hy)) e.hx e.hy)
    ((e.hp.add e.hh).mul ((d.hu.twice).add ((e.hp.add (e.hh.twice)).mul d.hv e.hx e.hy)) e.hx e.hy)
    ((e.hp.add e.hh).mul ((d.hu.thrice).add ((e.hp.add (e.hh.twice)).mul d.hv e.hx e.hy)) e.hx e.hy)
def dzJ (P H R S: Jet): ℕ → Jet:=
  pick4
    (((((num 1).sub P).mul (((num 1).sub P).sub H)).mul (((num 1).sub P).sub (H.scale 2))).mul S)
    (((((num 1).sub P).scale 3).mul (((num 1).sub P).sub H)).mul (R.add ((P.add (H.scale 2)).mul S)))
    ((((num 1).sub P).scale 3).mul (dyJ P H R S 2))
    (P.mul (dyJ P H R S 3))
theorem At.dzJ (e: At P H U V x y p h B C) (d: Dir R S x y u v) :
    ∀ i: ℕ, (dzJ P H R S i).Valid x y (Stat.dz p h u v i):=
  valid_pick4
    (((((valid_one x y).sub e.hp).mul (((valid_one x y).sub e.hp).sub e.hh) e.hx e.hy).mul (((valid_one x y).sub e.hp).sub (e.hh.twice)) e.hx e.hy).mul d.hv e.hx e.hy)
    (((((valid_one x y).sub e.hp).thrice).mul (((valid_one x y).sub e.hp).sub e.hh) e.hx e.hy).mul (d.hu.add ((e.hp.add (e.hh.twice)).mul d.hv e.hx e.hy)) e.hx e.hy)
    ((((valid_one x y).sub e.hp).thrice).mul (e.dyJ d 2) e.hx e.hy)
    (e.hp.mul (e.dyJ d 3) e.hx e.hy)
def dmTermJ (P H U V R S: Jet) (i: ℕ): Jet:=
  (((dyJ P H R S i).mul (zJ P H U V i)).add ((yJ P H U V i).mul (dzJ P H R S i)))
theorem At.dmTermJ (e: At P H U V x y p h B C) (d: Dir R S x y u v) (i: ℕ) :
    (dmTermJ P H U V R S i).Valid x y (Stat.dmTerm p h B C u v i):=
  (((e.dyJ d i).mul (e.zJ i) e.hx e.hy).add ((e.yJ i).mul (e.dzJ d i) e.hx e.hy))
def dtTermJ (P H U V R S: Jet) (i: ℕ): Jet:=
  (((dmTermJ P H U V R S i).mul ((yJ P H U V i).mul (yJ P H U V i))).add (((yJ P H U V i).mul (zJ P H U V i)).mul (((dyJ P H R S i).mul (yJ P H U V i)).add ((yJ P H U V i).mul (dyJ P H R S i)))))
theorem At.dtTermJ (e: At P H U V x y p h B C) (d: Dir R S x y u v) (i: ℕ) :
    (dtTermJ P H U V R S i).Valid x y (Stat.dtTerm p h B C u v i):=
  (((e.dmTermJ d i).mul ((e.yJ i).sq e.hx e.hy) e.hx e.hy).add (((e.yJ i).mul (e.zJ i) e.hx e.hy).mul (((e.dyJ d i).mul (e.yJ i) e.hx e.hy).add ((e.yJ i).mul (e.dyJ d i) e.hx e.hy)) e.hx e.hy))
def dmJ (P H U V R S: Jet): Jet:=
  ((((dmTermJ P H U V R S 0).add (dmTermJ P H U V R S 1)).add (dmTermJ P H U V R S 2)).add (dmTermJ P H U V R S 3))
theorem At.dmJ (e: At P H U V x y p h B C) (d: Dir R S x y u v) :
    (dmJ P H U V R S).Valid x y (Stat.dm p h B C u v):=
  ((((e.dmTermJ d 0).add (e.dmTermJ d 1)).add (e.dmTermJ d 2)).add (e.dmTermJ d 3))
def dtJ (P H U V R S: Jet): Jet:=
  ((((dtTermJ P H U V R S 0).add (dtTermJ P H U V R S 1)).add (dtTermJ P H U V R S 2)).add (dtTermJ P H U V R S 3))
theorem At.dtJ (e: At P H U V x y p h B C) (d: Dir R S x y u v) :
    (dtJ P H U V R S).Valid x y (Stat.dt p h B C u v):=
  ((((e.dtTermJ d 0).add (e.dtTermJ d 1)).add (e.dtTermJ d 2)).add (e.dtTermJ d 3))
def drJ (P H U V R S: Jet) (i: ℕ): Jet:=
  (((dzJ P H R S i).mul (((mJ P H U V).mul ((yJ P H U V i).mul (yJ P H U V i))).sub (tJ P H U V))).add ((zJ P H U V i).mul ((((dmJ P H U V R S).mul ((yJ P H U V i).mul (yJ P H U V i))).add ((mJ P H U V).mul (((dyJ P H R S i).mul (yJ P H U V i)).add ((yJ P H U V i).mul (dyJ P H R S i))))).sub (dtJ P H U V R S))))
theorem At.drJ (e: At P H U V x y p h B C) (d: Dir R S x y u v) (i: ℕ) :
    (drJ P H U V R S i).Valid x y (Stat.dr p h B C u v i):=
  (((e.dzJ d i).mul (((e.mJ).mul ((e.yJ i).sq e.hx e.hy) e.hx e.hy).sub (e.tJ)) e.hx e.hy).add ((e.zJ i).mul ((((e.dmJ d).mul ((e.yJ i).sq e.hx e.hy) e.hx e.hy).add ((e.mJ).mul (((e.dyJ d i).mul (e.yJ i) e.hx e.hy).add ((e.yJ i).mul (e.dyJ d i) e.hx e.hy)) e.hx e.hy)).sub (e.dtJ d)) e.hx e.hy))
def df₁J (P H U V R S: Jet): Jet:=
  (((drJ P H U V R S 1).add ((drJ P H U V R S 2).scale 2)).add ((drJ P H U V R S 3).scale 3))
theorem At.df₁J (e: At P H U V x y p h B C) (d: Dir R S x y u v) :
    (df₁J P H U V R S).Valid x y (Stat.df₁ p h B C u v):=
  (((e.drJ d 1).add ((e.drJ d 2).twice)).add ((e.drJ d 3).thrice))
def df₂J (P H U V R S: Jet): Jet:=
  ((((drJ P H U V R S 0).add (drJ P H U V R S 1)).add (drJ P H U V R S 2)).add (drJ P H U V R S 3))
theorem At.df₂J (e: At P H U V x y p h B C) (d: Dir R S x y u v) :
    (df₂J P H U V R S).Valid x y (Stat.df₂ p h B C u v):=
  ((((e.drJ d 0).add (e.drJ d 1)).add (e.drJ d 2)).add (e.drJ d 3))
end MOtie.JetStat
namespace MOtie.Jet
open JetStat
def rootRow (P H U V A B: Jet): Jet:=
  (A.mul (f₁J P H U V)).add (B.mul (f₂J P H U V))
def rootRadius (P H U V A B C D: Jet): ℕ:=
  2 * max (rootRow P H U V A B).norm (rootRow P H U V C D).norm + 1
def detTest (A B C D: Jet): Bool:=
  let p:= A.mul D
  let q:= B.mul C
  (p.sub q).pos || (q.sub p).pos
def difRow (P H U V A B X R S: Jet): Jet:=
  (X.sub (A.mul (df₁J P H U V R S))).sub (B.mul (df₂J P H U V R S))
def nearTest (P H U V A B X Y: Jet): Bool:=
  let w:= difRow P H U V A B X (num 1) (num 0)
  let z:= difRow P H U V A B Y (num 0) (num 1)
  decide (2 * (w.norm + z.norm) < unit)
def rootTest (P H U V A B C D: Jet): Bool:=
  detTest A B C D &&
    nearTest P H U V A B (num 1) (num 0) &&
    nearTest P H U V C D (num 0) (num 1)
def critical (P H B0 C0: Jet) (ai bi ci di: ℤ): Option (Jet × Jet):=
  let A:= raw ai
  let B:= raw bi
  let C:= raw ci
  let D:= raw di
  let r:= rootRadius P H B0.cut C0.cut A B C D
  let U:= B0.cut.enlarge r
  let V:= C0.cut.enlarge r
  if rootTest P H U V A B C D then some (U, V) else none
end MOtie.Jet
namespace MOtie.Jet
open JetStat
variable {P H U V A B C D X Y R S: Jet}
variable {p h s t x y a b c d u v w z: ℝ}
theorem rootRow_valid (e: At P H U V x y p h s t)
    (ha: A.Valid x y a) (hb: B.Valid x y b) :
    (rootRow P H U V A B).Valid x y (a*Stat.f₁ p h s t + b*Stat.f₂ p h s t):=
  (ha.mul e.f₁J e.hx e.hy).add (hb.mul e.f₂J e.hx e.hy)
theorem detTest_spec (hx: |x| ≤ 1) (hy: |y| ≤ 1)
    (ha: A.Valid x y a) (hb: B.Valid x y b) (hc: C.Valid x y c) (hd: D.Valid x y d)
    (ht: detTest A B C D = true): a*d - b*c ≠ 0:= by
  have hp:= ha.mul hd hx hy
  have hq:= hb.mul hc hx hy
  rcases Bool.or_eq_true_iff.mp ht with hs | hs
  · exact ((hp.sub hq).positive hx hy hs).ne'
  · exact (sub_ne_zero.mpr (ne_of_gt (sub_pos.mp ((hq.sub hp).positive hx hy hs))).symm)
theorem difRow_valid (e: At P H U V x y p h s t) (dr: Dir R S x y u v)
    (ha: A.Valid x y a) (hb: B.Valid x y b) (hw: X.Valid x y w) :
    (difRow P H U V A B X R S).Valid x y
      (w - (a*Stat.df₁ p h s t u v + b*Stat.df₂ p h s t u v)):= by
  rw [← sub_sub]
  exact (hw.sub (ha.mul (e.df₁J dr) e.hx e.hy)).sub (hb.mul (e.df₂J dr) e.hx e.hy)
theorem Valid.pair_half (hx: |x| ≤ 1) (hy: |y| ≤ 1)
    (ha: A.Valid x y a) (hb: B.Valid x y b)
    (hn: 2 * (A.norm + B.norm) ≤ unit): |a| + |b| ≤ 1/2:= by
  have hu:= add_le_add (ha.abs_le hx hy) (hb.abs_le hx hy)
  rw [← add_div] at hu
  apply hu.trans
  rw [div_le_iff₀ unit_pos]
  have hs: 2 * ((A.norm: ℝ) + B.norm) ≤ unit:= by exact_mod_cast hn
  linarith only [hs]
theorem nearTest_spec (e: At P H U V x y p h s t)
    (ha: A.Valid x y a) (hb: B.Valid x y b) (hw: X.Valid x y w) (hz: Y.Valid x y z)
    (ht: nearTest P H U V A B X Y = true) :
    |w - (a*Stat.df₁ p h s t 1 0 + b*Stat.df₂ p h s t 1 0)| +
      |z - (a*Stat.df₁ p h s t 0 1 + b*Stat.df₂ p h s t 0 1)| ≤ 1/2:= by
  have h1:= valid_one x y
  have h0:= valid_zero x y
  exact Valid.pair_half e.hx e.hy (difRow_valid e ⟨h1, h0⟩ ha hb hw)
    (difRow_valid e ⟨h0, h1⟩ ha hb hz) (Nat.le_of_lt (of_decide_eq_true ht))
theorem Valid.norm_le_half {r: ℕ} (ha: A.Valid x y a) (hx: |x| ≤ 1) (hy: |y| ≤ 1)
    (hr: 2 * A.norm ≤ r): |a| ≤ ((r: ℝ) / unit)/2:= by
  apply (ha.abs_le hx hy).trans
  rw [le_div_iff₀ (by norm_num: (0: ℝ)<2), div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right unit_pos, mul_comm]
  exact_mod_cast hr
theorem valid_near {r: ℕ} (U: Jet) (hp: |t - U.value x y| ≤ (r: ℝ)/unit) :
    (U.cut.enlarge r).Valid x y t:= by
  apply (U.valid_cut x y).enlarge
  rw [abs_mul, abs_of_pos unit_pos, mul_comm]
  exact (le_div_iff₀ unit_pos).mp hp
theorem rootTest_spec {r: ℕ} (hx: |x| ≤ 1) (hy: |y| ≤ 1)
    (hp: P.Valid x y p) (hh: H.Valid x y h)
    (ha: A.Valid x y a) (hb: B.Valid x y b) (hc: C.Valid x y c) (hd: D.Valid x y d)
    (hr: r = rootRadius P H U.cut V.cut A B C D)
    (ht: rootTest P H (U.cut.enlarge r) (V.cut.enlarge r) A B C D = true) :
    ∃ s t: ℝ, (U.cut.enlarge r).Valid x y s ∧ (V.cut.enlarge r).Valid x y t ∧
      Stat.f₁ p h s t = 0 ∧ Stat.f₂ p h s t = 0:= by
  have h0:= valid_zero x y
  have h1:= valid_one x y
  have he: At P H U.cut V.cut x y p h (U.value x y) (V.value x y):=
    ⟨hx, hy, hp, hh, U.valid_cut x y, V.valid_cut x y⟩
  have hA:= rootRow_valid he ha hb
  have hB:= rootRow_valid he hc hd
  have hL: 2 * (rootRow P H U.cut V.cut A B).norm ≤ r:= by
    rw [hr, rootRadius]
    exact (Nat.mul_le_mul_left _ (le_max_left _ _)).trans (Nat.le_succ _)
  have hR: 2 * (rootRow P H U.cut V.cut C D).norm ≤ r:= by
    rw [hr, rootRadius]
    exact (Nat.mul_le_mul_left _ (le_max_right _ _)).trans (Nat.le_succ _)
  have hr0: 0 < r:= by rw [hr, rootRadius]; exact Nat.succ_pos _
  have hr' : (0: ℝ) < (r: ℝ) / unit:= div_pos (by exact_mod_cast hr0) unit_pos
  simp only [rootTest, Bool.and_eq_true] at ht
  obtain ⟨⟨hdet, hab⟩, hcd⟩ := ht
  have hdet' := detTest_spec hx hy ha hb hc hd hdet
  have hj: ∀ s t: ℝ, |s - U.value x y| ≤ (r: ℝ) / unit → |t - V.value x y| ≤ (r: ℝ) / unit →
      |1-(a*Stat.df₁ p h s t 1 0 + b*Stat.df₂ p h s t 1 0)| +
        |a*Stat.df₁ p h s t 0 1 + b*Stat.df₂ p h s t 0 1| ≤ 1/2 ∧
      |c*Stat.df₁ p h s t 1 0 + d*Stat.df₂ p h s t 1 0| +
        |1-(c*Stat.df₁ p h s t 0 1 + d*Stat.df₂ p h s t 0 1)| ≤ 1/2:= by
    intro s t hs ht
    have e: At P H (U.cut.enlarge r) (V.cut.enlarge r) x y p h s t:=
      ⟨hx, hy, hp, hh, valid_near U hs, valid_near V ht⟩
    constructor
    · simpa only [zero_sub, abs_neg] using nearTest_spec e ha hb h1 h0 hab
    · simpa only [zero_sub, abs_neg] using nearTest_spec e hc hd h0 h1 hcd
  obtain ⟨s, t, hs, ht, hf, hg⟩ := Stat.critical p h _ _ _ a b c d hr' hdet'
    (hA.norm_le_half hx hy hL) (hB.norm_le_half hx hy hR) hj
  exact ⟨s, t, valid_near U hs, valid_near V ht, hf, hg⟩
theorem critical_spec {B0 C0: Jet} {ai bi ci di: ℤ}
    (hx: |x| ≤ 1) (hy: |y| ≤ 1) (hp: P.Valid x y p) (hh: H.Valid x y h)
    (ht: critical P H B0 C0 ai bi ci di = some (U, V)) :
    ∃ s t: ℝ, U.Valid x y s ∧ V.Valid x y t ∧ Stat.f₁ p h s t = 0 ∧ Stat.f₂ p h s t = 0:= by
  unfold critical at ht
  dsimp only at ht
  split at ht
  next hw =>
    have hres:= rootTest_spec (U:= B0) (V:= C0) hx hy hp hh (valid_raw ai x y)
      (valid_raw bi x y) (valid_raw ci x y) (valid_raw di x y) rfl hw
    obtain ⟨hu, hv⟩ := Prod.mk.inj (Option.some.inj ht)
    rw [← hu, ← hv]
    exact hres
  next => contradiction
end MOtie.Jet
namespace MOtie
theorem Jet.margin_of_pos {A: Jet} (hp: A.pos = true): 0 < A.margin:= by
  have h0: (A.norm: ℤ) < 2 * A.coeff 0:= of_decide_eq_true hp
  have h1:= le_abs_self (A.coeff 0)
  rw [← Int.natCast_natAbs] at h1
  unfold margin
  omega
namespace JetStat
open Jet
variable {P H U V: Jet} {p h x y B C: ℝ}
def insideJ (H U V: Jet): Jet:=
  ((num 1).add ((H.scale 2).mul U)).add (((H.scale 2).mul H).mul V)
def ratioJ (P H U V: Jet) (z: ℤ): Jet:=
  let i:= (JetStat.mJ P H U V).inv z
  (tJ P H U V).mul (i.mul i)
theorem At.inside_valid (e: At P H U V x y p h B C) :
    (insideJ H U V).Valid x y (1 + 2*h*B + 2*h*h*C):=
  ((valid_one x y).add (e.hh.twice.mul e.hb e.hx e.hy)).add
    ((e.hh.twice.mul e.hh e.hx e.hy).mul e.hc e.hx e.hy)
theorem At.inside (e: At P H U V x y p h B C) (hs: (insideJ H U V).pos = true) :
    0 < 1 + 2*h*B + 2*h^2*C:= by
  rw [pow_two, ← mul_assoc 2 h h]
  exact e.inside_valid.positive e.hx e.hy hs
theorem At.ratio (e: At P H U V x y p h B C) (z: ℤ)
    (hm: (JetStat.mJ P H U V).pos = true) :
    (ratioJ P H U V z).Valid x y (Stat.t p h B C / (Stat.m p h B C)^2):= by
  have hi:= e.mJ.inv z e.hx e.hy (margin_of_pos hm)
  rw [div_eq_mul_inv, ← inv_pow]
  exact e.tJ.mul (hi.sq e.hx e.hy) e.hx e.hy
theorem At.certificate (e: At P H U V x y p h B C) (z: ℤ)
    (hu: p+h ≠ 0) (hv: p+2*h ≠ 0) (hs: (insideJ H U V).pos = true)
    (hm: (JetStat.mJ P H U V).pos = true) (hf: Stat.f₁ p h B C = 0) (hg: Stat.f₂ p h B C = 0) :
    ∃ L: ℝ, (ratioJ P H U V z).Valid x y L ∧ chart p h L ∧
      L • triangleM p h B C - triangleT p h B C = 0 ∧
      0 < 1 + 2*h*B + 2*h^2*C ∧ ∀ i: Fin 3,
        (JetStat.gJ P H U V i.val).Valid x y (triangleM p h B C i):= by
  have h0:= e.mJ.positive e.hx e.hy hm
  obtain ⟨hc, hg'⟩ := Stat.stat_certificate p h B C hu hv h0 hf hg
  exact ⟨_, e.ratio z hm, hc, hg', e.inside hs, fun i => e.gJ i.val⟩
end JetStat
end MOtie
namespace MOtie.Jet
def sumSix (f: Fin 6 → Jet): Jet:=
  (f 0).add ((f 1).add ((f 2).add ((f 3).add ((f 4).add (f 5)))))
def totalSix (f: Fin 6 → ℕ): ℕ:= f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5))))
def selectSix (f: Fin 6 → Bool): Bool:= f 0 && f 1 && f 2 && f 3 && f 4 && f 5
def appSix (R: Fin 6 → Fin 6 → ℤ) (b: Fin 6 → Jet) (i: Fin 6): Jet:=
  sumSix fun k => rawMul (R i k) (b k)
def errSix (R: Fin 6 → Fin 6 → ℤ) (A: Fin 6 → Fin 6 → Jet) (i j: Fin 6): Jet:=
  (num (if i=j then 1 else 0)).sub (appSix R (fun k => A k j) i)
def resSix (R: Fin 6 → Fin 6 → ℤ) (A: Fin 6 → Fin 6 → Jet)
    (b t: Fin 6 → Jet) (i: Fin 6): Jet:=
  ((appSix R b i).add (sumSix fun j => (errSix R A i j).mul (t j).cut)).sub (t i).cut
def sumWeight (R: Fin 6 → Fin 6 → ℤ) (A: Fin 6 → Fin 6 → Jet)
    (a: Fin 6 → ℕ) (i: Fin 6): ℕ:=
  totalSix fun j => ceilp ((errSix R A i j).norm * a j) unit
def linearTest (R: Fin 6 → Fin 6 → ℤ) (A: Fin 6 → Fin 6 → Jet)
    (b t: Fin 6 → Jet) (a: Fin 6 → ℕ): Bool:=
  selectSix fun i => decide ((resSix R A b t i).norm + sumWeight R A a i < a i)
end MOtie.Jet
namespace MOtie.Jet
open Finset
variable {x y u: ℝ} {U: Jet}
variable {R: Fin 6 → Fin 6 → ℤ} {A: Fin 6 → Fin 6 → Jet}
variable {b t: Fin 6 → Jet} {a: Fin 6 → ℕ}
variable {Y: (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ)} {g: Fin 6 → ℝ}
theorem sumSix_valid {f: Fin 6 → Jet} {s: Fin 6 → ℝ}
    (h: ∀ j, (f j).Valid x y (s j)) :
    (sumSix f).Valid x y (∑ j, s j):= by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  exact (h 0).add ((h 1).add ((h 2).add ((h 3).add ((h 4).add (h 5)))))
theorem totalSix_eq (f: Fin 6 → ℕ): totalSix f = ∑ j, f j:= by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl
theorem selectSix_spec {f: Fin 6 → Bool} (h: selectSix f = true) (i: Fin 6) :
    f i = true:= by
  simp only [selectSix, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  fin_cases i <;> assumption
def realPre (R: Fin 6 → Fin 6 → ℤ) :
    (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun z i:= ∑ k, (R i k: ℝ) / unit * z k
  map_add' z w:= by
    funext i
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c z:= by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun k _ => by ring
theorem appSix_valid (R: Fin 6 → Fin 6 → ℤ) (hx: |x| ≤ 1) (hy: |y| ≤ 1)
    (hb: ∀ k, (b k).Valid x y (g k)) (i: Fin 6) :
    (appSix R b i).Valid x y (realPre R g i):=
  sumSix_valid (f:= fun k => rawMul (R i k) (b k))
    (s:= fun k => (R i k: ℝ) / unit * g k) (fun k => (hb k).rawMul _ hx hy)
theorem errSix_valid (R: Fin 6 → Fin 6 → ℤ) (hx: |x| ≤ 1) (hy: |y| ≤ 1)
    (hY: ∀ i j, (A i j).Valid x y (Y (fun k => if k=j then 1 else 0) i)) (i j: Fin 6) :
    (errSix R A i j).Valid x y
      ((if i=j then 1 else 0) - realPre R (Y (fun k => if k=j then 1 else 0)) i):= by
  have hd: (num (if i=j then 1 else 0)).Valid x y (if i=j then 1 else 0):= by
    split
    · exact valid_one x y
    · exact valid_zero x y
  exact hd.sub (appSix_valid R hx hy (b:= fun k => A k j)
    (g:= Y (fun k => if k=j then 1 else 0)) (fun k => hY k j) i)
theorem residual_six (L M: (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ)) (g v: Fin 6 → ℝ)
    (i: Fin 6) :
    L (g - M v) i = L g i + (∑ j: Fin 6, ((if i=j then (1:ℝ) else 0) -
      L (M (fun k => if k=j then 1 else 0)) i) * v j) - v i:= by
  have h: (∑ j: Fin 6, v j • (fun k => if k=j then (1:ℝ) else 0)) = v:= by
    funext k
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  have hh: (∑ j: Fin 6, L (M (fun k => if k=j then 1 else 0)) i * v j) = L (M v) i:= by
    have he:= congrArg (fun w => L (M w) i) h
    simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using he
  have hδ: (∑ j: Fin 6, (if i=j then (1:ℝ) else 0) * v j) = v i:= by
    simp [ite_mul]
  simp only [sub_mul, sum_sub_distrib, hh, hδ, map_sub, Pi.sub_apply]
  ring
def centerSix (t: Fin 6 → Jet) (x y: ℝ): Fin 6 → ℝ:=
  fun j => (t j).value x y
theorem resSix_valid (R: Fin 6 → Fin 6 → ℤ) (t: Fin 6 → Jet)
    (hx: |x| ≤ 1) (hy: |y| ≤ 1)
    (hY: ∀ i j, (A i j).Valid x y (Y (fun k => if k=j then 1 else 0) i))
    (hb: ∀ i, (b i).Valid x y (g i)) (i: Fin 6) :
    (resSix R A b t i).Valid x y (realPre R (g - Y (centerSix t x y)) i):= by
  rw [residual_six]
  exact ((appSix_valid R hx hy hb i).add (sumSix_valid
    (f:= fun j => (errSix R A i j).mul (t j).cut)
    (s:= fun j => ((if i=j then (1:ℝ) else 0) -
      realPre R (Y (fun k => if k=j then 1 else 0)) i) * centerSix t x y j)
    (fun j => (errSix_valid R hx hy hY i j).mul ((t j).valid_cut x y) hx hy))).sub
    ((t i).valid_cut x y)
theorem Valid.weighted_bound (h: U.Valid x y u) (hx: |x| ≤ 1) (hy: |y| ≤ 1)
    (w: ℕ) :
    |u| * ((w: ℝ)/unit) ≤ (ceilp (U.norm * w) unit: ℝ)/unit:= by
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ unit_pos.le
  apply (mul_le_mul_of_nonneg_right (h.abs_le hx hy) (Nat.cast_nonneg w)).trans
  rw [div_mul_eq_mul_div, div_le_iff₀ unit_pos, mul_comm _ (unit: ℝ)]
  exact_mod_cast ceilp_bound (U.norm * w) unit_pos_nat
theorem sumWeight_bound (R: Fin 6 → Fin 6 → ℤ) (a: Fin 6 → ℕ)
    (hx: |x| ≤ 1) (hy: |y| ≤ 1)
    (hY: ∀ i j, (A i j).Valid x y (Y (fun k => if k=j then 1 else 0) i))
    (i: Fin 6) :
    (∑ j: Fin 6, |(if i=j then (1:ℝ) else 0) -
      realPre R (Y (fun k => if k=j then 1 else 0)) i| * ((a j: ℝ)/unit)) ≤
      (sumWeight R A a i: ℝ) / unit:= by
  rw [sumWeight, totalSix_eq, Nat.cast_sum]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  simpa only [div_eq_mul_inv] using (errSix_valid R hx hy hY i j).weighted_bound hx hy (a j)
theorem linear_spec (hx: |x| ≤ 1) (hy: |y| ≤ 1)
    (hY: ∀ i j, (A i j).Valid x y (Y (fun k => if k=j then 1 else 0) i))
    (hb: ∀ i, (b i).Valid x y (g i))
    (ht: linearTest R A b t a = true) :
    Function.Bijective Y ∧ ∃ z, Y z = g ∧ ∀ i, ((t i).cut.enlarge (a i)).Valid x y (z i):= by
  have hn (i: Fin 6): (resSix R A b t i).norm + sumWeight R A a i < a i:=
    of_decide_eq_true (selectSix_spec ht i)
  have ha (i: Fin 6): (0: ℝ) < (a i: ℝ)/unit:= by
    have hi: 0 < a i:= lt_of_le_of_lt (Nat.zero_le _) (hn i)
    exact div_pos (by exact_mod_cast hi) unit_pos
  have hq (i: Fin 6): |realPre R (g - Y (centerSix t x y)) i| +
      (∑ j: Fin 6, |(if i=j then (1:ℝ) else 0) -
        realPre R (Y (fun k => if k=j then 1 else 0)) i| * ((a j: ℝ)/unit)) <
      (a i: ℝ)/unit:= by
    apply (add_le_add ((resSix_valid R t hx hy hY hb i).abs_le hx hy)
      (sumWeight_bound R a hx hy hY i)).trans_lt
    rw [← add_div, div_lt_div_iff_of_pos_right unit_pos]
    exact_mod_cast hn i
  obtain ⟨hbij, z, hz, he⟩ :=
    linear_root Y (realPre R) g (centerSix t x y) (fun i => (a i: ℝ)/unit) ha hq
  exact ⟨hbij, z, hz, fun i => valid_near (t i) (he i)⟩
end MOtie.Jet
end
section
noncomputable section
namespace MOtie
def classIndex: ℕ → ℕ → ℕ → ℕ
  | 0,0,0 => 0
  | 0,0,1 => 1
  | 0,0,2 => 2
  | 0,1,1 => 3
  | 0,1,2 => 4
  | 0,2,2 => 5
  | 1,0,0 => 6
  | 1,0,1 => 7
  | 1,0,2 => 8
  | 1,0,3 => 9
  | 1,1,1 => 10
  | 1,1,2 => 11
  | 1,1,3 => 12
  | 1,2,2 => 13
  | 1,2,3 => 14
  | 1,3,3 => 15
  | 2,0,0 => 16
  | 2,0,1 => 17
  | 2,0,2 => 18
  | 2,0,3 => 18
  | 2,0,4 => 19
  | 2,0,5 => 20
  | 2,1,1 => 21
  | 2,1,2 => 22
  | 2,1,3 => 22
  | 2,1,4 => 23
  | 2,1,5 => 24
  | 2,2,2 => 25
  | 2,2,3 => 26
  | 2,2,4 => 27
  | 2,2,5 => 28
  | 2,3,3 => 25
  | 2,3,4 => 27
  | 2,3,5 => 28
  | 2,4,4 => 29
  | 2,4,5 => 30
  | 2,5,5 => 31
  | 3,0,0 => 32
  | 3,0,1 => 33
  | 3,0,2 => 33
  | 3,0,3 => 34
  | 3,0,4 => 35
  | 3,0,5 => 35
  | 3,1,1 => 32
  | 3,1,2 => 33
  | 3,1,3 => 35
  | 3,1,4 => 34
  | 3,1,5 => 35
  | 3,2,2 => 32
  | 3,2,3 => 35
  | 3,2,4 => 35
  | 3,2,5 => 34
  | 3,3,3 => 36
  | 3,3,4 => 37
  | 3,3,5 => 37
  | 3,4,4 => 36
  | 3,4,5 => 37
  | 3,5,5 => 36
  | 4,0,0 => 38
  | 4,0,1 => 39
  | 4,0,2 => 39
  | 4,1,1 => 38
  | 4,1,2 => 39
  | 4,2,2 => 38
  | _,_,_ => 40
def stamp (x: Fin 40 → ℝ) (r: ℕ) (i j: Fin 6): ℝ:=
  let c:= classIndex r (min i.val j.val) (max i.val j.val)
  if h: c < 40 then x ⟨c,h⟩ else 0
lemma stamp_symm (x: Fin 40 → ℝ) (r: ℕ) (i j: Fin 6) :
    stamp x r i j = stamp x r j i:= by
  simp only [stamp,min_comm i.val j.val,max_comm i.val j.val]
def orderTwo (x: Fin 40 → ℝ): Prop:=
  ∀ i: Fin 40, i.val < 16 ∨ 32 ≤ i.val → x i = 0
def act (x: Fin 40 → ℝ) (r: ℕ) (y: Fin 6 → ℝ) (i: Fin 6): ℝ:=
  ∑ j: Fin 6, stamp x r i j * y j
def termD (r: ℕ) (γ: ℝ) (y: Fin 6 → ℝ) (J: Fin 3 → Fin 6 → ℝ)
    (x: Fin 40 → ℝ) (k: Fin 3): ℝ:=
  2*γ*(∑ i: Fin 6, J k i * act x r y i)
def twoLinear (γ: ℝ) (J: Fin 3 → Fin 6 → ℝ)
    (v: Fin 6 → ℝ) (k: Fin 3): ℝ:=
  2*γ*(∑ i: Fin 6, J k i * v i)
def twoSystem (γ: ℝ) (z: Fin 6 → ℝ) (J: Fin 3 → Fin 6 → ℝ)
    (v: Fin 6 → ℝ): Fin 6 → ℝ:=
  fun k => if h: k.val < 3 then twoLinear γ J v ⟨k.val,h⟩
    else if k.val = 3 then ∑ i: Fin 6, z i * v i
    else if k.val = 4 then v 2 - v 3 else v 1
end MOtie
end
end
section
noncomputable section
namespace MOtie
open Finset MOthree.Mark
variable {n r: ℕ}
def exponent (h: ℝ) (X: Fin 40 → ℝ) (i: ℕ): ℝ:=
  h^(i/40)*X ⟨i%40, Nat.mod_lt _ (by decide)⟩
def polynomial: ℕ → ℕ → Sparse
  | 0,0 => [(0,1)]
  | 1,0 => [(1,-1)]
  | 1,1 => [(0,1),(1,1)]
  | 2,0 => [(2,1)]
  | 2,1 => [(1,-1),(2,1)]
  | 2,2 => [(0,1),(1,-1)]
  | 3,0 => [(3,-1)]
  | 3,1 => [(2,1),(3,-3)]
  | 3,2 => [(1,-1),(2,5),(3,-6)]
  | 3,3 => [(0,1),(1,-6),(2,11),(3,-6)]
  | 4,0 => [(4,1)]
  | 4,1 => [(3,-1),(4,5)]
  | 4,2 => [(2,1),(3,-9),(4,20)]
  | 4,3 => [(1,-1),(2,12),(3,-47),(4,60)]
  | 4,4 => [(0,1),(1,-14),(2,71),(3,-154),(4,120)]
  | _,_ => []
set_option maxHeartbeats 2000000 in
lemma polynomial_value (h: ℝ) (r j: ℕ) (hr: r<5) (hj: j≤r) :
    lin (fun i => h^i) (polynomial r j) = weight h r j:= by
  interval_cases r <;> interval_cases j <;>
    norm_num [lin,polynomial,weight,prod_range_succ] <;> ring
def shiftPoly (k: ℕ) (s: Sparse): Sparse:= s.map (fun t => (t.1*40+k,t.2))
lemma shiftPoly_eval (h: ℝ) (X: Fin 40 → ℝ) (k: ℕ) (hk: k<40) (s: Sparse) :
    lin (exponent h X) (shiftPoly k s) = X ⟨k,hk⟩ * lin (fun i => h^i) s:= by
  have he (i: ℕ): exponent h X (i*40+k) = h^i * X ⟨k,hk⟩ := by
    have a: (i*40+k)/40=i:= by omega
    have b: (i*40+k)%40=k:= by omega
    simp [exponent,a,b]
  unfold lin shiftPoly
  rw [List.map_map,← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply,he]
  ring
def packedTag (r: ℕ) (t: Tag × ℕ): Sparse:=
  let i:= t.1.1.val
  let j:= t.1.2.1.val
  let k:= classIndex r (min i j) (max i j)
  if k<40 then times t.2 (shiftPoly k (polynomial r (min t.1.2.2 r)))
  else []
def charge (h: ℝ) (X: Fin 40 → ℝ) (r: ℕ) (t: Tag):=
  stamp X r t.1 t.2.1 * weight h r (min t.2.2 r)
lemma packedTag_eval (h: ℝ) (X: Fin 40 → ℝ) (r: ℕ) (hr: r<5) (t: Tag × ℕ) :
    lin (exponent h X) (packedTag r t) = (t.2:ℝ)*charge h X r t.1:= by
  unfold packedTag charge stamp
  dsimp only
  split
  next hk =>
    rw [lin_times,shiftPoly_eval h X _ hk,polynomial_value h _ _ hr (min_le_right _ _)]
    norm_cast
  next _ => simp [lin]
def supp (A B: Edge n):= (List.finRange n).filter (fun i => i∈A ∨ i∈B)
lemma supp_nd (A B: Edge n): (supp A B).Nodup:= by
  unfold supp
  exact (List.nodup_finRange _).filter _
lemma supp_eq (A B: Edge n): (supp A B).toFinset=A∪B:= by
  ext i
  simp [supp]
def packedOne (A B C D: Edge n): Sparse:=
  (List.range 5).flatMap fun r =>
    (marks r A B C D (supp A B) (supp C D)).flatMap (packedTag r)
lemma charge_eq (h: ℝ) (X: Fin 40 → ℝ) (A B C D: Edge n)
    (s t: Slot r n) :
    ((atomList A B C D s t).map (charge h X r)).sum =
      stamp X r (role A B s) (role C D t) * K h s t:= by
  classical
  have hle: (equalSlots s t).card ≤ r:= by
    simpa using (card_le_univ (equalSlots s t))
  by_cases hs: separated s t <;>
    simp [atomList,compatible_eq,hs,charge,neqSlots_eq,K,min_eq_left hle]
lemma packedOne_eval (h: ℝ) (X: Fin 40 → ℝ) (A B C D: Edge n) :
    lin (exponent h X) (packedOne A B C D) = kernel4 h (stamp X) A B C D:= by
  unfold packedOne kernel4
  rw [lin_sum,← List.sum_toFinset _ (List.nodup_range (n:=5)),List.toFinset_range]
  refine sum_congr rfl fun r hr => ?_
  rw [lin_sum]
  simp only [packedTag_eval h X r (mem_range.mp hr)]
  change total (charge h X r) (marks r A B C D (supp A B) (supp C D)) = _
  unfold marks
  rw [← supp_eq A B,← supp_eq C D,← arrange_slots r (supp_nd A B),
    ← arrange_slots r (supp_nd C D),List.sum_toFinset _ (arrange_nodup r (supp_nd A B)),
    freq_total,flat_total]
  simp only [flat_total,charge_eq,List.sum_toFinset _ (arrange_nodup r (supp_nd C D))]
end MOtie
end
end
section
noncomputable section
namespace MOtie
open MOthree.Mark
abbrev Config:= ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def counts: ℕ → Config
  | 0 => (2,2,2,2,2,2,2)
  | 1 => (3,2,3,2,3,3,2)
  | 2 => (4,2,4,2,4,4,2)
  | 3 => (3,2,2,3,3,3,3)
  | 4 => (4,2,3,3,3,3,3)
  | 5 => (3,2,3,3,3,3,3)
  | 6 => (4,2,4,3,3,3,3)
  | 7 => (4,2,3,3,4,4,3)
  | 8 => (5,2,4,3,4,4,3)
  | 9 => (4,2,2,4,4,4,4)
  | 10 => (5,2,3,4,4,4,4)
  | 11 => (6,2,4,4,4,4,4)
  | 12 => (5,3,3,3,3,3,3)
  | 13 => (4,3,4,3,3,3,3)
  | 14 => (5,3,4,3,4,3,3)
  | 15 => (6,3,4,3,4,4,3)
  | 16 => (5,3,4,3,4,4,3)
  | 17 => (4,3,3,3,3,4,4)
  | 18 => (5,3,4,3,3,4,4)
  | 19 => (6,3,4,3,4,4,4)
  | 20 => (6,3,3,4,4,4,4)
  | 21 => (7,3,4,4,4,4,4)
  | 22 => (8,4,4,4,4,4,4)
  | _ => (0,0,0,0,0,0,0)
def rows: ℕ → Sparse
  | 0 => [(0,3),(6,6),(16,6),(56,-6)]
  | 1 => [(1,3),(8,3),(7,3),(47,-6),(18,6),(58,-12),(98,6),(57,-6),(97,6)]
  | 2 => [(2,3),(9,6),(49,-12),(19,6),(59,-6),(99,12),(60,-24),(100,24)]
  | 3 => [(0,1),(6,1),(46,-2),(56,-2),(96,2),(3,2),(13,2),(53,2),(51,-8),(10,4),(25,8),(65,-16),(105,8),(62,-16),(102,16),(21,4),(61,-4),(32,12),(72,-72),(112,132),(152,-72)]
  | 4 => [(1,1),(8,1),(47,-4),(58,-4),(98,4),(97,4),(3,2),(13,2),(53,2),(51,-8),(10,2),(50,-4),(25,4),(65,-16),(105,12),(62,-8),(102,24),(61,-4),(101,4),(72,-12),(112,60),(152,-72)]
  | 5 => [(1,1),(7,2),(48,-2),(17,2),(57,-2),(58,-4),(98,4),(3,2),(11,4),(53,-2),(10,2),(50,-4),(26,4),(66,-12),(106,8),(22,8),(62,-16),(102,8),(65,-4),(105,4),(61,-4),(101,4),(33,12),(73,-72),(113,132),(153,-72)]
  | 6 => [(2,1),(9,2),(49,-4),(20,2),(60,-6),(100,8),(59,-4),(99,4),(3,2),(11,4),(53,-2),(50,-8),(26,4),(66,-12),(106,12),(62,-16),(102,16),(105,4),(101,8),(73,-12),(113,60),(153,-72)]
  | 7 => [(1,1),(7,1),(47,-2),(48,-2),(58,-2),(98,6),(57,-2),(97,2),(4,2),(14,2),(54,-4),(12,4),(52,-8),(27,4),(67,-12),(107,16),(28,4),(68,-28),(108,32),(24,4),(64,-12),(104,16),(63,-8),(103,8),(35,12),(75,-96),(115,252),(155,-216),(74,-12),(114,60),(154,-72)]
  | 8 => [(2,1),(9,1),(49,-6),(59,-2),(99,6),(60,-4),(100,12),(4,2),(14,2),(54,-4),(12,2),(52,-12),(27,4),(67,-8),(107,20),(68,-24),(108,40),(64,-8),(104,24),(63,-4),(103,12),(75,-24),(115,144),(155,-216),(114,24),(154,-72)]
  | 9 => [(0,1),(46,-4),(96,4),(5,2),(15,8),(55,-16),(29,8),(69,-8),(109,16),(70,-64),(110,64),(31,16),(71,-48),(111,64),(36,48),(76,-336),(116,768),(156,-576),(77,-96),(117,480),(157,-576),(38,48),(78,-672),(118,3408),(158,-7392),(198,5760)]
  | 10 => [(1,1),(48,-2),(47,-4),(98,8),(97,4),(5,2),(15,6),(55,-20),(29,4),(69,-8),(109,20),(70,-48),(110,80),(31,8),(71,-40),(111,80),(36,12),(76,-132),(116,456),(156,-504),(77,-48),(117,360),(157,-648),(78,-48),(118,576),(158,-2256),(198,2880)]
  | 11 => [(2,1),(49,-8),(99,8),(100,16),(5,2),(15,4),(55,-24),(29,4),(69,-4),(109,24),(70,-32),(110,96),(71,-32),(111,96),(76,-48),(116,288),(156,-480),(117,192),(157,-672),(118,96),(158,-864),(198,1920)]
  | 12 => [(3,3),(13,3),(53,3),(51,-12),(50,-12),(65,-24),(105,24),(102,48),(101,12),(112,36),(152,-108)]
  | 13 => [(4,1),(14,1),(54,-2),(12,2),(52,-4),(28,4),(68,-12),(108,16),(67,-8),(107,8),(64,-8),(104,8),(23,2),(63,-2),(103,4),(34,6),(74,-42),(114,96),(154,-72),(75,-12),(115,60),(155,-72),(3,2),(11,2),(51,-4),(53,-2),(10,2),(50,-4),(22,4),(62,-12),(102,16),(66,-8),(106,12),(65,-4),(105,8),(61,-4),(101,4),(73,-12),(113,60),(153,-72)]
  | 14 => [(4,2),(14,2),(54,-4),(12,2),(52,-12),(28,4),(68,-20),(108,40),(67,-12),(107,20),(63,-4),(103,12),(64,-8),(104,24),(75,-12),(115,96),(155,-180),(74,-12),(114,72),(154,-108),(3,1),(11,1),(51,-2),(50,-4),(53,-1),(66,-4),(106,8),(62,-4),(102,12),(101,4),(105,4),(113,12),(153,-36)]
  | 15 => [(4,3),(14,3),(54,-6),(52,-24),(67,-12),(107,36),(68,-24),(108,72),(103,24),(104,48),(115,72),(155,-288),(114,36),(154,-144)]
  | 16 => [(4,3),(54,-12),(12,6),(52,-12),(67,-12),(107,36),(68,-24),(108,72),(23,6),(63,-6),(103,12),(64,-24),(104,24),(74,-36),(114,180),(154,-216),(115,72),(155,-216)]
  | 17 => [(3,2),(51,-8),(53,-2),(10,4),(62,-16),(102,16),(106,8),(65,-8),(105,16),(21,4),(61,-4),(72,-12),(112,60),(152,-72),(5,1),(15,4),(55,-8),(30,8),(70,-24),(110,32),(69,-8),(109,8),(31,4),(71,-28),(111,32),(37,24),(77,-192),(117,504),(157,-432),(76,-24),(116,120),(156,-144),(39,24),(79,-336),(119,1704),(159,-3696),(199,2880)]
  | 18 => [(4,1),(54,-4),(12,2),(52,-4),(68,-8),(108,24),(67,-4),(107,12),(24,2),(64,-6),(104,8),(63,-4),(103,4),(75,-12),(115,72),(155,-108),(114,12),(154,-36),(3,1),(10,1),(50,-2),(51,-4),(53,-1),(65,-2),(105,8),(62,-4),(102,12),(106,6),(61,-2),(101,2),(112,6),(152,-18),(113,6),(153,-18),(5,1),(15,3),(55,-10),(30,4),(70,-20),(110,40),(69,-6),(109,10),(31,2),(71,-22),(111,40),(37,6),(77,-78),(117,318),(157,-414),(76,-12),(116,90),(156,-162),(79,-24),(119,288),(159,-1128),(199,1440)]
  | 19 => [(4,2),(54,-8),(12,2),(52,-12),(67,-4),(107,28),(68,-8),(108,56),(63,-4),(103,12),(64,-8),(104,24),(115,48),(155,-192),(114,24),(154,-96),(5,1),(15,2),(55,-12),(30,2),(70,-14),(110,48),(69,-4),(109,12),(71,-16),(111,48),(77,-24),(117,192),(157,-408),(116,48),(156,-168),(119,48),(159,-432),(199,960)]
  | 20 => [(3,1),(53,-1),(51,-4),(50,-4),(105,8),(106,8),(102,16),(101,4),(152,-12),(153,-24),(5,2),(15,4),(55,-24),(69,-8),(109,24),(70,-32),(110,96),(31,4),(71,-28),(111,96),(76,-24),(116,192),(156,-408),(77,-24),(117,288),(157,-744),(118,48),(158,-432),(198,960),(119,48),(159,-432),(199,960)]
  | 21 => [(4,1),(54,-4),(52,-8),(107,16),(108,32),(103,8),(104,16),(155,-96),(154,-48),(5,2),(15,2),(55,-28),(69,-4),(109,28),(70,-16),(110,112),(71,-16),(111,112),(116,72),(156,-384),(117,144),(157,-768),(158,-96),(198,480),(159,-192),(199,960)]
  | 22 => [(5,3),(55,-48),(109,48),(110,192),(111,192),(156,-576),(157,-1152),(198,576),(199,1152)]
  | _ => []
def targetAt (p h L: ℝ) (a: Config): ℝ:=
  let (u,ab,cd,ac,bd,ad,bc):= a
  let q:= qLaw p h
  L*(q ab*q cd + q ac*q bd + q ad*q bc) - 3*q u
def target (p h L: ℝ) (i: Fin 23): ℝ:= targetAt p h L (counts i.val)
def gramMap (h: ℝ): (Fin 40 → ℝ) →ₗ[ℝ] (Fin 23 → ℝ) where
  toFun X i:= lin (exponent h X) (rows i.val)
  map_add' X Y:= by
    ext i
    simp [lin,exponent,mul_add,List.sum_map_add]
  map_smul' c X:= by
    ext i
    simp only [lin,exponent,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    ring
lemma gramMap_eval (h: ℝ) (X: Fin 40 → ℝ) (i: Fin 23) :
    gramMap h X i = lin (exponent h X) (rows i.val):= rfl
end MOtie
end
end
section
noncomputable section
namespace MOtie
open Finset
def gamma (s r: ℕ) (h: ℝ): ℝ:=
  (s.descFactorial r: ℝ) * ∏ i ∈ range r, (1+((2:ℝ)-s-i)*h)
def orbit: ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ × ℤ)
  | 2,0,0 => [(2,2,2,2),(2,2,3,6),(2,2,4,4),(1,1,1,2),(1,1,2,4),(1,2,2,4),(1,2,3,4),(2,1,2,4),(2,1,3,4),(0,0,0,1),(0,1,1,2),(0,2,2,2),(1,0,1,2),(2,0,2,2)]
  | 2,0,1 => [(2,2,1,4),(2,2,2,12),(2,2,3,8),(1,1,0,2),(1,1,1,8),(1,2,1,8),(1,2,2,8),(2,1,1,8),(2,1,2,8),(0,1,0,2),(0,2,1,4),(1,0,0,2),(2,0,1,4)]
  | 2,0,2 => [(2,2,0,1),(2,2,1,2),(2,2,2,-1),(2,2,3,-2),(1,2,0,2),(1,2,2,-2),(0,2,0,1),(0,2,1,-1),(2,1,0,2),(2,1,2,-2),(1,1,0,2),(1,1,1,-2),(2,0,0,1),(2,0,1,-1)]
  | 2,1,0 => [(1,1,1,1),(1,1,2,2),(1,2,2,2),(2,1,2,2),(0,0,0,1),(0,1,1,2),(0,2,2,2),(1,0,1,2),(2,0,2,2)]
  | 2,1,1 => [(1,1,1,2),(1,1,2,-4),(1,2,2,-4),(2,1,2,-4),(1,2,1,2),(0,1,0,1),(0,1,1,-2),(0,2,1,2),(0,2,2,-4),(1,0,1,-2),(2,0,2,-4),(2,1,1,2),(1,0,0,1),(2,0,1,2)]
  | 2,1,2 => [(1,1,0,1),(1,1,1,3),(1,1,2,-2),(1,2,1,2),(2,1,1,2),(0,1,0,1),(0,2,1,2),(1,0,0,1),(2,0,1,2)]
  | 2,1,3 => [(1,2,0,1),(1,2,1,-3),(1,2,2,2),(0,2,0,1),(0,2,1,-3),(0,2,2,2),(2,1,1,-3),(2,1,2,2),(1,1,0,2),(1,1,1,-6),(1,1,2,4),(2,0,1,-3),(2,0,2,2),(2,1,0,1),(2,0,0,1)]
  | 2,2,0 => [(1,1,2,2),(0,0,0,1),(0,1,1,2),(0,2,2,2),(1,0,1,2),(2,0,2,2)]
  | 2,2,1 => [(1,1,2,-4),(0,1,1,-2),(0,2,2,-4),(1,0,1,-2),(2,0,2,-4),(1,1,1,2)]
  | 2,2,2 => [(1,1,1,2),(1,1,2,-4),(0,1,0,1),(0,1,1,-1),(0,2,1,2),(0,2,2,-2),(1,0,1,-1),(2,0,2,-2),(1,0,0,1),(2,0,1,2)]
  | 2,2,3 => [(1,1,1,2),(1,1,2,-4),(0,1,0,1),(0,1,1,-1),(0,2,1,2),(0,2,2,-2),(1,0,1,-1),(2,0,2,-2),(1,0,0,1),(2,0,1,2)]
  | 2,2,4 => [(0,2,0,1),(0,2,1,-1),(0,2,2,2),(1,1,1,-4),(1,1,2,4),(2,0,2,2),(2,0,0,1),(2,0,1,-1)]
  | 2,2,5 => [(0,2,1,-4),(0,2,2,4),(1,1,0,2),(1,1,1,-6),(1,1,2,8),(2,0,1,-4),(2,0,2,4)]
  | 3,0,0 => [(2,2,2,2),(2,2,3,6),(2,2,4,4),(1,1,1,3),(1,1,2,9),(1,2,2,6),(1,2,3,6),(2,1,2,6),(2,1,3,6),(0,0,0,3),(0,1,1,6),(0,2,2,6),(1,0,1,6),(2,0,2,6)]
  | 3,0,1 => [(2,2,1,4),(2,2,2,12),(2,2,3,8),(1,1,0,3),(1,1,1,21),(1,2,1,12),(1,2,2,12),(2,1,1,12),(2,1,2,12),(0,1,0,6),(0,1,1,6),(0,2,1,12),(1,0,0,6),(1,0,1,6),(2,0,1,12),(0,0,0,6)]
  | 3,0,2 => [(2,2,0,1),(2,2,1,2),(2,2,2,-1),(2,2,3,-2),(1,2,0,3),(1,2,2,-3),(0,2,0,3),(0,2,1,-3),(2,1,0,3),(2,1,2,-3),(1,1,0,6),(1,1,1,-6),(0,1,0,3),(0,1,1,-3),(2,0,0,3),(2,0,1,-3),(1,0,0,3),(1,0,1,-3)]
  | 3,1,0 => [(1,1,1,1),(1,1,2,4),(1,2,2,2),(2,1,2,2),(0,0,0,2),(0,1,1,4),(0,2,2,4),(1,0,1,4),(2,0,2,4)]
  | 3,1,1 => [(1,1,1,6),(1,1,2,-8),(1,2,2,-4),(2,1,2,-4),(1,2,1,2),(0,1,0,2),(0,2,1,4),(0,2,2,-8),(2,0,2,-8),(0,0,0,4),(2,1,1,2),(1,0,0,2),(2,0,1,4)]
  | 3,1,2 => [(1,1,0,1),(1,1,1,5),(1,1,2,-4),(1,2,1,2),(2,1,1,2),(0,1,0,2),(0,1,1,2),(0,2,1,4),(1,0,0,2),(1,0,1,2),(2,0,1,4),(0,0,0,2)]
  | 3,1,3 => [(1,2,0,1),(1,2,1,-3),(1,2,2,2),(0,2,0,2),(0,2,1,-6),(0,2,2,4),(2,1,1,-3),(2,1,2,2),(1,1,0,4),(1,1,1,-12),(1,1,2,8),(0,1,0,3),(0,1,1,-6),(2,0,1,-6),(2,0,2,4),(1,0,0,3),(1,0,1,-6),(2,1,0,1),(2,0,0,2)]
  | 3,2,0 => [(1,1,2,2),(0,0,0,1),(0,1,1,2),(0,2,2,2),(1,0,1,2),(2,0,2,2)]
  | 3,2,1 => [(1,1,2,-4),(0,2,2,-4),(2,0,2,-4),(1,1,1,2),(0,0,0,2)]
  | 3,2,2 => [(1,1,1,2),(1,1,2,-4),(0,1,0,1),(0,1,1,1),(0,2,1,2),(0,2,2,-2),(1,0,1,1),(2,0,2,-2),(0,0,0,2),(1,0,0,1),(2,0,1,2)]
  | 3,2,3 => [(1,1,1,2),(1,1,2,-4),(0,1,0,1),(0,1,1,1),(0,2,1,2),(0,2,2,-2),(1,0,1,1),(2,0,2,-2),(0,0,0,2),(1,0,0,1),(2,0,1,2)]
  | 3,2,4 => [(0,2,0,1),(0,2,1,-1),(0,2,2,2),(1,1,1,-4),(1,1,2,4),(0,1,0,1),(0,1,1,-3),(2,0,2,2),(1,0,1,-3),(2,0,0,1),(2,0,1,-1),(1,0,0,1)]
  | 3,2,5 => [(0,2,1,-4),(0,2,2,4),(1,1,0,2),(1,1,1,-6),(1,1,2,8),(0,1,0,2),(0,1,1,-6),(2,0,1,-4),(2,0,2,4),(1,0,0,2),(1,0,1,-6)]
  | 3,3,0 => [(0,1,1,2),(1,0,1,2),(0,0,0,2)]
  | 3,3,1 => [(0,1,1,2),(1,0,1,2),(0,0,0,2)]
  | 3,3,2 => [(0,1,1,2),(1,0,1,2),(0,0,0,2)]
  | 3,3,3 => [(0,1,1,-4),(1,0,0,1),(1,0,1,-4),(0,1,0,1)]
  | 3,3,4 => [(0,1,0,1),(0,1,1,-4),(1,0,1,-4),(1,0,0,1)]
  | 3,3,5 => [(0,1,0,1),(0,1,1,-4),(1,0,1,-4),(1,0,0,1)]
  | _,_,_ => []
def coordinate (B C: ℝ) (i: ℕ):=
  if i=0 then 1 else if i=1 then B else C
def markY (s r: ℕ) (h B C: ℝ) (i: Fin 6): ℝ:=
  ((orbit s r i.val).map fun q =>
     (q.2.2.2:ℝ)*h^q.2.2.1*coordinate B C q.1*coordinate B C q.2.1).sum
def markJ (s r: ℕ) (h B C: ℝ) (k: Fin 3) (i: Fin 6): ℝ:=
  ((orbit s r i.val).map fun q =>
     (q.2.2.2:ℝ)*h^q.2.2.1*((if q.1=k.val then coordinate B C q.2.1 else 0) +
                              (if q.2.1=k.val then coordinate B C q.1 else 0))).sum
end MOtie
end
end
section
noncomputable section
namespace MOtie
abbrev FaceSel:= ℕ × Fin 6
def labelT: ℕ → FaceSel
  | 0 => (0,0)
  | 1 => (0,1)
  | 2 => (0,2)
  | 3 => (1,0)
  | 4 => (1,1)
  | 5 => (1,2)
  | 6 => (1,3)
  | 7 => (2,0)
  | 8 => (2,1)
  | 9 => (2,2)
  | 10 => (2,4)
  | 11 => (2,5)
  | 12 => (3,0)
  | 13 => (3,3)
  | _ => (0,0)
def labelJoint: ℕ → FaceSel
  | 0 => (0,1)
  | 1 => (0,2)
  | 2 => (1,1)
  | 3 => (1,2)
  | 4 => (1,3)
  | 5 => (2,1)
  | 6 => (2,2)
  | 7 => (2,4)
  | 8 => (2,5)
  | 9 => (3,0)
  | 10 => (3,3)
  | _ => (0,0)
def channel (s: ℕ) (h B C: ℝ) (l: FaceSel): (Fin 40 → ℝ) →ₗ[ℝ] ℝ where
  toFun x:= act x l.1 (markY s l.1 h B C) l.2
  map_add' x y:= by
    simp only [act, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold stamp
    dsimp only
    split <;> simp [add_mul]
  map_smul' c x:= by
    simp only [act, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold stamp
    dsimp only
    split <;> simp [mul_assoc]
def tieStack {a b: ℕ} (U: (Fin 40 → ℝ) →ₗ[ℝ] (Fin a → ℝ))
    (V: (Fin 40 → ℝ) →ₗ[ℝ] (Fin b → ℝ)) :
    (Fin 40 → ℝ) →ₗ[ℝ] (Fin (a+b) → ℝ) where
  toFun X i:= if h: i.val < a then U X ⟨i.val,h⟩ else V X ⟨i.val-a, by omega⟩
  map_add' X Y:= by
    ext i
    simp only [Pi.add_apply,map_add]
    split <;> rfl
  map_smul' c X:= by
    ext i
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply]
    split <;> rfl
def triangleNull (h B C: ℝ): (Fin 40 → ℝ) →ₗ[ℝ] (Fin 14 → ℝ) where
  toFun X i:= channel 3 h B C (labelT i.val) X
  map_add' X Y:= by ext i; simp
  map_smul' c X:= by ext i; simp
def jointNull (h B C: ℝ): (Fin 40 → ℝ) →ₗ[ℝ] (Fin 23 → ℝ) where
  toFun X i:= if i.val < 12 then channel 2 h 0 0 (labelT i.val) X
    else channel 3 h B C (labelJoint (i.val-12)) X
  map_add' X Y:= by ext i; by_cases h: i.val < 12 <;> simp [h]
  map_smul' c X:= by ext i; by_cases h: i.val < 12 <;> simp [h]
def jointMap (h B C: ℝ): (Fin 40 → ℝ) →ₗ[ℝ] (Fin 46 → ℝ):=
  tieStack (gramMap h) (jointNull h B C)
def upperMap (h B C: ℝ) (F: (Fin 40 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ)) :
    (Fin 40 → ℝ) →ₗ[ℝ] (Fin 43 → ℝ):=
  tieStack (gramMap h) (tieStack (triangleNull h B C) F)
end MOtie
end
end
section
namespace MOtie
namespace BoxData
def fieldAt (table index width: ℕ): ℕ:=
  (table >>> (index * width)) &&& (2 ^ width - 1)
def upperR: ℕ:=
  0x85b4f702086bf6b8454fe91bff40b29b2ef6f2000330188f301aa0c2be9183a9017600040408cf694766b1db8f49fb181a002423476170a5604e3fd28126ff61fd940c67f670001fafc0648056fec9fbf38c188d8f0b6036bc82817b09a606fbf3f80010001ffac069826eff15f97c0e578b31781fb6c0c072a72b4deaac1737fdefec1fd240848000feda2e733e086370181fa240977f9f0179ff4402f7f66ff8e493b7288782ffa1e2dc5857b6d0001a5dbea384a4fe55f50c3378014f15208cbff680df01e1d31527f7368c7ba29ac13281190032000408780a305edf5e3ffb7c9508da002bfbc7f10ff7dfe5c0167fcd2529e8444257deb111ddc6beaa800104b6000419480eeff85f6b3f787f8afeee228bbe27d0af5665e2b67e837cfb66011c0537f190002008403675c70f9205b3f998144ff1dfe840307fd0ff1a019402c85bb0005d36bef17c7cf5a632d40006bd4fe46106c1137d5904760003dbd7d890c05e46bf42789f29b9d8c3dab801d0142043424c7ce4fa3dffb40127f8d004dd1645d98080fff20243fdc7fdb00220264f165db9526608ac199954123a608dbfc88000df32006c05489b6f20dce9440a7da1039e0ab3edb8a60f1f5e5d435580eaf8ee156b72e8f7cfe65fbc409580670fa5e77bfe67ef0fe65fe3bf5d8356fd96285be31906f0716015c41ea033377a000400080010b51f0243647972efce15f40647be1053de27cf527274d13e26041118282f7fa26bbd137b92f972099404f8430f8edf0ac1b68974f551fe0c0ae7fcb170db68b6d6758cfb4dd4abe518000e2b600040006a09014df694680831ce37612042417720fcf200e3f4a86a2f8e9fdf3fba7fcb0016069c5f5819cfd29ffa3f7c80f8fe2e01232378e8cff41fa9408a6e52f7edf4d3fbe6d97323a00040007352ff21fbbbeea7ec7007e12940008370f70a18ac24987eee2e22a1b93886a90149fffc0b9810b006e00d3da083f50021ff0404c8025000dfa7c0138056fe65fcf3a9079a8b0d6479c944869707a20003f6b804afb560b6bf1e71d6fa09ff63e608084ff65fc744f67060e6d22bd4759814afbedf9a40777e86fff5f91403b801d0041f6540478074fe01fe240b780bd0131e0f3fd67404f2fa1c4c7f780010001fb6bed97de10001ffc431e816d024a0143a207bbb00022a435f86d88f906011c0177faf0379fb0c020816f27e622840248004ffaa00340138024ffee02f401d7ffcbd75bb5b5e581e70a162abc000800100ce12f3a13815cfe81f733cdc81fcf6a9fe441428266fd3215bbfa18000fdce007bdcc752f20660f3bf127f0b0031ffb3e1881e2fc5e025bfa77fe700aa044403071790751818423285050c5211c40007d4d2011f7cc0e47e32e84dfe340007d5aedfdf72bfcb806b0eadecd3fa682cf0129e7a37807d30fbd60063f5e803d000a582c16880c7010a0013fe57f8b00860202b4c4037467d953cffc6e82fc61ebc3f54800106a5eea417c686ee0e637fb805782f0901fffc12d7e1d004e098bfca7fc90431e0d3ff87c26fd36021bfbd80010001fdec7698350fa4a03b407f7f4303462edb65775452d2a3f2d3638001000203b40248d3cff120303ff5752cef6e1d13f5b7a81038dfd5c0bd81830201f853fe07f64f8fa1bcbedc6ec6ff61fed40017eb10072010bf9e9319045e019c0227ebee476345487182fefffa49b3d977f874db2000400077bd104e13a44ab7ae51209f60c25383e70f11b88453a78b509b200a400687daf03202240c27d19054a001bf66820cfe66003bf4080dd0045fab3f0b71b6f729812494f97cf0ba614b416b880124bdd30411f81c0f575eb3bf537ebf08b9fbbbfe981f8ff71f533c2d849f016e271c39a760d096dfc63ef080c50039f793e838104ff82001bfa27f190362008b6e77a9cd2f2103432e88dae7a1fd3bfcc7dd7463a1003e5c810712d2160be29824b0b82017403079bb0b521b63d397f0cf8d1fa4c1078857058a0333f847fb8f29617e3daa812afbe5fedc06d7b39013db944c94a33911a637dc8a78001014672540007b3f5b75f5d411784e8f662120bec380fb02fe1393b4885b8eeea15ac03c80830b49e9ebf4580e4fb3608b400c801701f9fefbf907dbb029201f405c7f5b32798a6affe727287de150c00480d72d420873f95921ac9c9f703b0d83b6ea2df73bf5b7fa30951d76c2477e8b0576006c05181ccfa91fbb3e847e1b034e003c03a7f31091a00040f37e3efd7607e41769698f0c625dbb18674cfede0004000871b0a12171c214784a795dff240127f62ca39ffc3fe0886cf7adfc9405281d7000605338fc7f8efd41ffabfb480170019f7340038140ff1a025bfcc9516ffde022b37e85d6fe21f75b1f37a89070605dbf6e80010001fe441b180a6a7217d6c0557c5ed6861193ee9889af9b5fe04044806eff85fde3ecc80baee65fd1c0527ff8ffa9fac40307fd2fbf5ffa400696fafeb269d304f5af6d6cd4843e0f7f83004261e3fe07b8526d685cc2c6866efede3f63f11867b0d021283a448670f7860a3c00480af0901ee83f967fa2fc82069c00a80fefe120b04033848afcb1fabbe7d7bf10d9606d46aa9330e6a674bc0007fa8fa5e00043147b330565a6d37809f8c5fd20913ba568010002066bf0b83e6fd35ff840d779a30969fbfbf557fe2ff71ffd400b8069066dfebbceb8024ffb1f924a8c7cd6f9a1b474aa18834e8d6005c18b7e2efd95f91c1d57fbef0a5f2140007ddd03f1fe83fe87190f8062424674865d0081f9cc06c7ad30221f78414b81d30015f7bc059817cfe4e0073f9a80c700ea016cb1e6de3041e677490b4da10001feac4008001010a1643f4e786ce93a0003c05898ef585eeec25d72ab02a1d3a40a97ff4ff623d94647804cf84e023c04780190daa0453f3c7fe6ff91fde3fcb816b0309acc3abc8bab76557debc1180010001f17c03e8184f94a0723ffe7a9af8ee193bfa3902d1365fcac1807c7d03a9f7ac0057fa2fc15fc7bfc492c500e20143ff67f2cffd20493ff8892101ddff43f337e253459cf055338000effdb9c3fb180010c31e3743fd7e8b026e1f940267dd9046a0704085801b05e1d3e4122800103b5ff4c39b746910d204dbfaa80f100fe005c25182a0fd51fbcbfb98014fe85fd0bfd18c6d5ec602757316b9cf5adfcfbf59799d005e046bcee844ce9563beb8028da0f812182c1ad800105a1f4c40317e7d000dfc7bea880f104d1fac405b7fdcffddfe740068bb903c9f6440838084fdf5f733056a3411cb9a06ad38493500f60783ded8000f66dfc9bfc67ff4f6365c33a718074fc09fb4bfc2828af80200040ff807effe606abc5a85d2f10e01440437ff10072027403680a90efa0313fc57ea902bde3b3f6365fd1d223423a5f829907f601a40007f550921fe8648c7bc907a1f08c0d17e84fd91ed8c1c88196f8b604240207cb3130dfc3c0657e6d003602a40067f60ff7e073bf6e8148fdc203e402a80b2f43d80741f9851d09e5c5940008001087e0003fa08356fbfa0d0e36a850ef2ae11ac03580510269edb40717d950085ffdc02084ed04a5fa642d1800f008200340e08038f45dfd141e97fc0ff3e031c0749a44f81e146cd778849276deb63e2f800100020003ee38153021618a5fd189daffd6069c0bf8204ef7e0b4c2857e32fee203bbef482b0fd660afc0767f68ffe9ffdc0a1827f0251eb6c03f7fdd01ddfa5b5d87756ec91dfabff86baf055a121c0568000ff8e11a3f549497254d9e36616820cfdf5fcebef583a4fe9df0ec07a804efc6a1a9bec38164ffedfec40408008ff1e008bed57e4f0aa5fc4c0227fb702922c9be2e7d572852237329d8063000a0ddc000800104f1ff4be8e7bcafdf9f4ec2b17e26fc7a28d4d1b894b0e6a09dc0047fa8fa11fbbbfdf7dd50506035c0087f50ff85ffd40037facff91ff7c04d8092d5f9ffe43986b96dba287540637ea2f8edf48bf957b8cffee0f8c3208179084dd54433e843ef9622a6bfc08786fdf2003412988a50dbe006c0fa7f8aff95ffdc22d7facfe0e01bbf9e80a50101fb9bf8a98f73869d2b2a4d9831167a0004000803d00ea000404e800cf9e603bbfe77f20fdf9acbbbbf8080fdc2083bfb281aefff9ff6404181e702721ea3fe47f91001e01cc013835100fa174400a802902e6038b60a819b0e11a49b75aa35300020003e437bacfd3df0e402a833f0b9a0574247ab330bd61053d1d8186fbfe0d2becd7ff304b220841fd810b0449fc4bfc67ff1068e01abfe37ff7003a017c05c7f08fe12659cb697510c3d660740438001005e05c402380010375ffebe1b7efafeb5f8dc107a2bcefee046be6d81e8fa1605f3ffd7f9afc25feac07685a0ffd5fedc0077f73002a0b4402984d2ffde00640cb80f732924393a956ea7304dd9e3ff67fe1042a060c000826aff8def83ea47eeefa29da7cb80aeb30501f36411c7cd303a5fff3f817c26fd22014c1e48042ff8e0063f567fdd045a01ac1d67fe2ffca066c08880a30349fb93fdd80c4fd7a22c39f78e25000200038dd83cf01760a8bf94807cffca052bfd38440e19a21046406f230aae0823df389a6f36a0873f8580fd0002163bd337c150815f1240ee8020ff65fdb3fe47ca7032e010bf8a8364ff05fc7bfdd7fc0ff91fea3fd28001009200040007ee50541fe140dd774f149e0003fcc8001009604640087fa8ffa214f3aa582ab0006006bfb78040fef200a40008010ffe647237db87eaff11e13c46d7aef0109bb43f55829d0559ed8418e7f4afa06016400a80570059d22d4c36fbebcae465bffe81a6fb8e0cbbff9806b0165fda40027f7d0392005bfc37f02ff5dfe0c02a80490c5a083be6e7fbf0ff1e25c09482c102c6020411681db00c1f9e3fbd817afe521273d3f7ed8f2aa6c8b60d7efb0191fff3fbb7d69012201d404f75b3154e0013fd8804301c5fc7c08e7f70ffedffac026840f00cdd5abf2a7b66f9b616e40dd6fd0fb4209ec1d87bdb020dfd1beb57da505d1eefbf81770b3515d31bade83750002034c1337c50fe120003f9580d50001dcbc4678168ff0e03bbfc4805cffce034ccc165593fba08c40708ffb2a7200040837ddee451f8cc04081fcf7fde60c2537dff020e05c3ddf947aeb71bb145487ff6ff460003bb28a52ffb9f76c143800b1329e473fa17f54fc3a001bf9e8326fe2a27a3d238d11054a014c3dfa3d521ddf80bfad7e67079de7241687c60f5f600840407d09003dd5656b36b6eb4524f7bff983e8efd64053bbf7da2f6ba13040028844f17dec3c2618448fad9fedc08f809912a1cfc37b47940f369e803c0e7fb4e9fdfab3f1e71eb00fdfddc2fb8048f42e080c1207c3efb7603b3fcc8708f6e5fffbfa381bcf71e0adc47b813afdae000beb7825d005a00d35ef8a1d000202bc02d6d18fce60ea3f116b8f2c6603ac0557a77000202ebec0805b05760dc40cd8324f77e1aec20290d2a4ae63d40008047001601b42f88044ffbdfc83f1a80d4ffedff1c0008020ff85fcac00d800efdc1fc233d584949f124814c247f9d18020e5c1eb8000f4620f2c05771bcfa6e0b13e618040fd49fc4487856e4f45a877c42c8006f7360003e287ffefdedf5c40f27ffaff1df3440f27f6d0145fcfc0ef80e10145db342307fbeeceddecc79581710001f3fc08b8000fcf600a40ec829702ce062396881b9029250ca66e7b87000202fc0027ff1088e02b3fdd81813cee0283ffe7ff6ff22012c0037fbd003dffbbfc17f9ac331bd8b60b8165090e1edbe8d805b00f20bd3ac781a8fd220033d16810cf7ee002c090814afd9613dbfc87f1afd820023e1874ab27fa098be777f28fffdffe3e488116fb4e00540127fdb00fe0564049727d066db00c19f864b0cf20bdc09980011439ef340827feae2a9fce40557f02ed71fe34007833702a5f314000823f0009eabb6627c390176002bf5480bafffa74abfa88106ffba0093fe47f1f010a00c2bc744713aada5d51367110fe3df34be1e80010001f40c2cd6f96e9de25a3be57a2d06b602cc1647daafe520973fb67ffd01a1e74c0007d84fab20193fdc80050229ff447748100fe8202040337f7901a6464b5967d3f28ea3d752f57e60ffb5ff03f3b8470ff9a02d3fd574b2ecb21b43f5c78df03ddfcf414380e30001f7fbffe8042fcce0bbbf096bbaffadfeb40027f59013601ebfd099ed0012019402a7eb2d62e3e2cc5e839d0cf2459400080015cca000422a74f11c920e5c4647f9313b5f30c34384571ba965a4a2e811700e5fffc04487dcf6d1fefc0dd7f1700adffec0148052fd81ff73f0780b700d9f6c3e79677d08613e0c96b9992fea229d406284312a29da3c1838078fb95f0c40857c5109b1f783f6a813f0231ed53c26876d000e275c2ce7aaf0001fad3ed881acfff5f443e49815900be008bfdc7e63032602c385e7b4ecf0e0b2423e857ed29dfff40027eb1508a0a03e9882a1136a1fa3e5d821b0ccdff541586ed3162e421ba0b8004f71e000406588f3076608d3e947ffcede21df3e0d804cfa11ff6c084795b01799385040af8119ae66348c0854702ee811401b7d9f5901f5ac05a834cfb7e0b8be9581bb0272235b5328b1af76e0f7bfff81350ac5f263f0d8062fd6203e3ffe81d4fe69fd2bf917e2f020602b404e7f772bd999d30ff744e946610141d281f52f5e0a1c0009068ca020003c3583c4e851fc33f777e270e75b2ac43c82cd012200140408350fbf5fc23e267f130165fff40577ee308a5fd2c1067eccfcba060c20b86a4fd9e2b63f3b7ca0f9fa00040007fc706960d9bfd37fa08a4a01f402a8000d7e2018bfe88cd6de8601ac38b7fcefff600bb8c68348fe91fff40357fe70006020c0047f96ffde00040039460ff26008b77a836d00a200038e580a904b60003f067fe8fd01fb5401c8008c2498ccc00b7dfedd260853ee28b10f74df14c0c180070055fc540008000ec79fc1c0537ffb00ddfd03ff4802101da007c01494b8ff5e63b31bc600cd9fd567bd838229000268140007c9b21ce8fe417c8695002a431befc86890d0a1f534c78b5702260003ffe812309b1ef5bf89809aff2e014bfff8126fda609ac00e8268fe25fb93e967a3d000212c41c188beecfa3b8bf1f80d2f985fb0c0a57edb0331e1db8ce8a228d4a08abb766d2cfdf60b33f2782f8fd8e001403f7ec3000201d3d5a7fc4ffe9fff3fb380df0451fe73f68800d0039fd84a0f8a28f6ddf95c7188b6ad21a0114000846b08d600041107fbd0001f0fbf797d7309b1f74bf1a5cbb4e62174c2318054fff5f863d528018ffd9f6740d87fb3000dfe93fec7fa3000e0253fec7f35013e0284bc57788faf67144bea4f2901f60e143e07ea5075616c3fe47940f141fc33d9787d6f7e5f0fc32c65f71175eba40777ff4febe6cfc0b48098f6720b73fb2800d013601ec0247ed5045dfc5c00280af028995e325a8bd56bc98383b7d8000fa91f97bf197ea0fba9ff1c01b7c5cfd0a051bfd48f550fa1fb442177cb2fbfdfe4400580b8fb1dfeabf579be700e2020bffb80fcfebdf5bc06a7f0f015200f3f877ed346d5daf57cd7c00e8b9a21c0007f090471e7b47ce7ee6ffa619640b480d5027206ec0c07f3f07b1b69425b88dcfdadffd439e70931ebdf1e3fa7826efebe00342b37fccfbc9fee401d802afe21f8a3ff294837389f53db1d68130785fc63f57779700020003cb88728e94e371b9c28efaf936160c1ce80050791ef3bfa87ff5000dfdabde382f302b9f9040578016fff60003fee8cc900c1f86c0617ff2fe3df2fac1cacfd1035870aa783d8702820d8be3e800af1de00640117f0cf3d64ac3b3c7ff0faa1fbfbfc582b2f7edfe8c163800efffa07a3c4d854ceb7200c404f7ff3006601640c47f9517fdfe5bfd97e810331fbd3f9372ab16963243a16840903220ddc01b7f5b04ca007dd777d75009df8641157e7afd95e3ac5ff8000eaf20aa3fff7e911245fea40007e84ff7e01e4001803afe16016bfd380b0ff4201b40338080ea0d9c1c1e284650159d11400080b905aa0294000824afbde0c4dcc482c2f6da08f414080c301fde7b40e88108ffae0003fdb85befc0dfedc4088078fffa0003fe8803ef7cdff2c0867fbaffce0024065965d08021264be582131df1e843ede7deeffea025bef181b8fdce14eda5186faff6a05cc08f820eed420d0c42b7c06fffa0063f7c801b0002065c0aa7efd0009fc7c0ad832900ddf1140427fc300f9fa8bbc1760cfd5df87c0b476c301ce012c1038000fdca03a3f818a271eb9d55de4a812b0081ffc3f3f8285004df37c04e8000ff7e0eabf47800104d9ffcc01180010011ff23ef5800101f5ff6c00c8027014203abf7f8001018e059bef57ff5000201e40688005007dffbc0277f8afff1fe9c0597fc0ff969144483807cff65fff40007faefd4e0003ffe7fd2ff7dffdc0007fe70005ff9c000800efff9ff740098016d33e21b418e638ad0c6c323ff48000ee6600040007b9d013a14e43bf82250ad1decc24f83f4f3426d6bb8483d6fe5e00340708dd4ff89fffc21c7d19015dffd3f90802f0141ffd3f9f804b006dfad3f559b1937c9d03a5a59eab13c2011400282050005ff3407f7ff2fd9e0ae40367e60ffc9c033c0d80eafabe0d2bfff8092ffee00b40e4813300da349bfc27f8b0016006bfe082050022078bfe78013027e04ab886864302cdb9937faa04efffa0173cde7cc10001f48404480f90af206ec1e5a41906ee0aeb9689260f4a20003fe180090322228bfb480250649f91c03d7ff8ff6a00d405d7fdcfe7e00a40567f22fe225a047cb76f2c8e26673d9b8001031e0bebfeb80630406005bed88007001df78c1029e80f4320753c4583fcfe760173ffb7fc2fc0e010c06387bb0085fe840057fc90092064bfc5819aff12003407f81092572234bd0673092a31d09400f802108020323fe781b0ff99fb9bf487f48fb19e23c854a529097dd8d420f7f6d00c1ffe3fc77c79013200dc22a8090ff7200240187fe30146000407c7fcaff9e03e4077
end BoxData
end MOtie
end
section
noncomputable section
namespace MOtie
open Finset
def basis (n r: ℕ) (y: ℝ): ℝ:=
  (n.choose r: ℝ) * y^r * (1-y)^(n-r)
def approx {m n: ℕ} (x y: ℝ) (B: Fin 2 → ℕ → Fin m → Fin n → ℝ)
    (i: Fin m) (j: Fin n): ℝ:=
  (1-x) * (∑ r ∈ range 5, basis 4 r y * B 0 r i j) +
    x * (∑ r ∈ range 5, basis 4 r y * B 1 r i j)
def combined {m n: ℕ} (B: Fin 2 → ℕ → Fin m → Fin n → ℝ)
    (R: Fin 2 → Fin n → Fin m → ℝ) (a: Fin 2) (r: ℕ)
    (i j: Fin n): ℝ:=
  ((5-(r:ℝ))/5) * (∑ k, R 0 i k * B a r k j) +
    ((r:ℝ)/5) * (∑ k, R 1 i k * B a (r-1) k j)
namespace Bernstein
variable {m n: ℕ}
lemma total (y: ℝ): ∑ r ∈ range 6, basis 5 r y = 1:= by
  norm_num [sum_range_succ, basis, Nat.choose]
  ring
lemma elevation (y: ℝ) (f g: ℕ → ℝ) :
    (∑ r ∈ range 6, basis 5 r y * (((5-(r:ℝ))/5)*f r + ((r:ℝ)/5)*g (r-1))) =
      (1-y)*(∑ r ∈ range 5, basis 4 r y * f r) +
        y*(∑ r ∈ range 5, basis 4 r y * g r):= by
  norm_num [sum_range_succ, basis, Nat.choose]
  ring
lemma mix {x u v d: ℝ} (hx: x ∈ Set.Icc (0:ℝ) 1) (hu: |u| ≤ d) (hv: |v| ≤ d) :
    |(1-x)*u+x*v| ≤ d:= by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hx.2),abs_of_nonneg hx.1]
  nlinarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hx.2),
    mul_le_mul_of_nonneg_left hv hx.1]
lemma weighted {y d: ℝ} (hy: y ∈ Set.Icc (0:ℝ) 1) (f: ℕ → ℝ)
    (h: ∀ r: ℕ, r ≤ 5 → |f r| ≤ d) :
    |∑ r ∈ range 6, basis 5 r y * f r| ≤ d:= by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ r ∈ range 6, basis 5 r y * d:= by
      refine sum_le_sum ?_
      intro r hr
      have hb: 0 ≤ basis 5 r y:=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy.1 _))
          (pow_nonneg (sub_nonneg.mpr hy.2) _)
      rw [abs_mul,abs_of_nonneg hb]
      exact mul_le_mul_of_nonneg_left (h _ (by have:= mem_range.mp hr; omega)) hb
    _ = d:= by rw [← sum_mul,total,one_mul]
lemma evaluate (A: (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (v: Fin n → ℝ) (i: Fin m) :
    A v i = ∑ j, A (fun k => if k=j then 1 else 0) i * v j:= by
  have he: v = ∑ j, v j • (fun k: Fin n => if k=j then (1:ℝ) else 0):= by
    funext j
    simp [Finset.sum_apply]
  conv_lhs => rw [he,map_sum,Finset.sum_apply]
  simp [map_smul, mul_comm]
lemma apply_abs {N: ℕ} (u v: Fin N → ℝ) {M: ℝ} (hv: ∀ j, |v j| ≤ M) :
    |∑ j, u j * v j| ≤ (∑ j, |u j|) * M:= by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  exact sum_le_sum (fun j _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _))
def mean (x y: ℝ) (f: Fin 2 → ℕ → ℝ):=
  (1-x) * (∑ r ∈ range 6, basis 5 r y * f 0 r) + x * (∑ r ∈ range 6, basis 5 r y * f 1 r)
lemma mean_add (x y: ℝ) (f g: Fin 2 → ℕ → ℝ) :
    mean x y (fun a r => f a r + g a r) = mean x y f + mean x y g:= by
  simp only [mean,mul_add,sum_add_distrib]
  ring
lemma mean_sub (x y: ℝ) (f g: Fin 2 → ℕ → ℝ) :
    mean x y (fun a r => f a r - g a r) = mean x y f - mean x y g:= by
  simp only [mean,mul_sub,sum_sub_distrib]
  ring
lemma mean_mul (x y: ℝ) (f: Fin 2 → ℕ → ℝ) (z: ℝ) :
    mean x y (fun a r => f a r*z) = mean x y f*z:= by
  simp only [mean,← mul_assoc,← sum_mul]
  ring
lemma mean_const (x y z: ℝ): mean x y (fun _ _ => z) = z:= by
  simp only [mean,← sum_mul,total]
  ring
lemma mean_sum (x y: ℝ) (f: Fin 2 → ℕ → Fin n → ℝ) :
    mean x y (fun a r => ∑ i, f a r i) =
      ∑ i, mean x y (fun a r => f a r i):= by
  unfold mean
  simp only [mul_sum,sum_add_distrib]
  rw [sum_comm (s:=range 6) (t:=(univ: Finset (Fin n))),
      sum_comm (s:=range 6) (t:=(univ: Finset (Fin n)))]
lemma mean_abs (x y d: ℝ) (hx: x ∈ Set.Icc (0:ℝ) 1) (hy: y ∈ Set.Icc (0:ℝ) 1)
    (f: Fin 2 → ℕ → ℝ) (hf: ∀ a, ∀ r ≤ 5, |f a r| ≤ d) :
    |mean x y f| ≤ d:=
  mix hx (weighted hy (f 0) (hf 0)) (weighted hy (f 1) (hf 1))
lemma move_left (y: ℝ) (R: Fin m → ℝ) (U: ℕ → Fin m → ℝ) :
    (∑ r ∈ range 5, basis 4 r y * ∑ k, R k * U r k) =
      ∑ k, R k * (∑ r ∈ range 5, basis 4 r y * U r k):= by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun r _ => by ring
lemma mean_combined (x y: ℝ) (B: Fin 2 → ℕ → Fin m → Fin n → ℝ)
    (R: Fin 2 → Fin n → Fin m → ℝ) (i j: Fin n) :
    mean x y (fun a r => combined B R a r i j) =
      (1-y)*(∑ k, R 0 i k * approx x y B k j) + y*(∑ k, R 1 i k * approx x y B k j):= by
  let V (a t: Fin 2):= ∑ k, R t i k * (∑ r ∈ range 5, basis 4 r y * B a r k j)
  have h1 (a: Fin 2): (∑ r ∈ range 6, basis 5 r y * combined B R a r i j) =
      (1-y) * V a 0 + y * V a 1:= by
    unfold combined V
    rw [elevation y (fun r => ∑ k, R 0 i k * B a r k j)
      (fun r => ∑ k, R 1 i k * B a r k j)]
    rw [move_left y (R 0 i) (fun r k => B a r k j),move_left y (R 1 i) (fun r k => B a r k j)]
  have h2 (t: Fin 2): (∑ k, R t i k * approx x y B k j) = (1-x)*V 0 t + x*V 1 t:= by
    unfold V approx
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [mean,h1,h1,h2,h2]
  ring
lemma act (x y: ℝ) (B: Fin 2 → ℕ → Fin m → Fin n → ℝ)
    (R: Fin 2 → Fin n → Fin m → ℝ) (i: Fin n) (v: Fin n → ℝ) :
    mean x y (fun a r => ∑ j, ((if i=j then 1 else 0) - combined B R a r i j) * v j) =
      v i - ((1-y)*(∑ k, R 0 i k * ∑ j, approx x y B k j * v j) +
        y*(∑ k, R 1 i k * ∑ j, approx x y B k j * v j)):= by
  have hm (t: Fin 2) :
      (∑ j, (∑ k, R t i k * approx x y B k j) * v j) =
       ∑ k, R t i k * ∑ j, approx x y B k j * v j:= by
    simp only [sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  rw [mean_sum]
  simp only [mean_mul,mean_sub,mean_const,mean_combined,sub_mul,add_mul,sum_sub_distrib,
    sum_add_distrib]
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  simp only [mul_assoc,← mul_sum]
  rw [hm,hm]
lemma error_row (A: (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (Y: Fin m → Fin n → ℝ) (v: Fin n → ℝ)
    (M: ℝ) (hM: 0 ≤ M) (hv: ∀ j, |v j| ≤ M)
    (err: Fin m → ℝ)
    (hB: ∀ i, ∑ j, |A (fun k => if k=j then 1 else 0) i - Y i j| ≤ err i)
    (u: Fin m → ℝ) :
    |(∑ i, u i * ∑ j, Y i j * v j) - (∑ i, u i * A v i)| ≤
      (∑ i, |u i| * err i)*M:= by
  rw [abs_sub_comm, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [← mul_sub,abs_mul,mul_assoc, evaluate A v, ← sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simp only [← sub_mul]
  exact (apply_abs (fun j => A (fun k => if k=j then 1 else 0) i - Y i j) v hv).trans
    (mul_le_mul_of_nonneg_right (hB i) hM)
end Bernstein
open Bernstein
theorem bernstein_bound {m: ℕ} (A: (Fin 40 → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (x y b: ℝ) (B: Fin 2 → ℕ → Fin m → Fin 40 → ℝ)
    (R: Fin 2 → Fin 40 → Fin m → ℝ) (err: Fin m → ℝ)
    (hx: x ∈ Set.Icc (0:ℝ) 1) (hy: y ∈ Set.Icc (0:ℝ) 1)
    (hB: ∀ i, ∑ j, |A (fun k => if k=j then 1 else 0) i - approx x y B i j| ≤ err i)
    (hr: ∀ t i, ∑ k, |R t i k| ≤ b)
    (hc: ∀ a: Fin 2, ∀ r: ℕ, r ≤ 5 → ∀ t i,
      (∑ j, |(if i=j then 1 else 0) - combined B R a r i j|) +
        (∑ k, |R t i k| * err k) ≤ 3/5)
    (v: Fin 40 → ℝ) (d: ℝ) (hd: 0 ≤ d) (h: ∀ i, |A v i| ≤ d) :
    ∀ j, |v j| ≤ 5/2*b*d:= by
  obtain ⟨i,_,hi⟩ := exists_max_image (univ: Finset (Fin 40)) (fun j => |v j|) univ_nonempty
  let M:= |v i|
  have hM: 0 ≤ M:= abs_nonneg _
  have hv (j): |v j| ≤ M:= hi j (mem_univ _)
  let U (t: Fin 2):= ∑ k, R t i k * A v k
  let W (t: Fin 2):= ∑ k, R t i k * ∑ j, approx x y B k j * v j
  let Q (a: Fin 2) (r: ℕ):=
    ∑ j, ((if i=j then 1 else 0) - combined B R a r i j) * v j
  have hu (t: Fin 2): |U t| ≤ b*d:=
    (apply_abs (R t i) (A v) h).trans (mul_le_mul_of_nonneg_right (hr t i) hd)
  have hw (t: Fin 2): |W t - U t| ≤ (∑ k, |R t i k| * err k)*M:=
    error_row A (approx x y B) v M hM hv err hB (R t i)
  have hq (t: Fin 2) (a: Fin 2) (r: ℕ) (hr' : r ≤ 5) :
      |Q a r + W t| ≤ 3/5*M + b*d:= by
    rw [show Q a r + W t = Q a r + (W t - U t) + U t by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hu t))
    refine (abs_add_le _ _).trans ?_
    have hg:= apply_abs (fun j => (if i=j then 1 else 0) - combined B R a r i j) v hv
    exact (add_le_add hg (hw t)).trans (by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (hc a r hr' t i) hM)
  have hmean (t: Fin 2) :
      |v i - ((1-y)*W 0 + y*W 1) + W t| ≤ 3/5*M + b*d:= by
    have he:= mean_abs x y (3/5*M+b*d) hx hy (fun a r => Q a r + W t) (hq t)
    rw [mean_add x y Q (fun _ _ => W t), mean_const] at he
    unfold Q at he
    rw [MOtie.Bernstein.act] at he
    exact he
  have hfinal:= mix hy (hmean 0) (hmean 1)
  rw [show (1-y)*(v i-((1-y)*W 0+y*W 1)+W 0)+
       y*(v i-((1-y)*W 0+y*W 1)+W 1) = v i by ring] at hfinal
  change M ≤ 3/5*M + b*d at hfinal
  exact fun j => (hv j).trans (by linarith only [hfinal])
end MOtie
end
end
section
namespace MOtie.Fixed
open Finset MOthree.Mark
def yWord: ℕ:= 0x54ba54ba54bab52fb52fb52f3e1e8153881e881ec2c796898000800072e86bb095a7aee880008000800096b83dc9ca23480248024802c000c000c00041017fc988028802c000a0008000800078c168829004c00080008000800098393987e000585e585e585eb618b618b6183fb2820b8c798c79c231974c800080007029701b9e2eb022800080008000930c4be3cb5e4bd84bd84bd8c000c000c00042317fdf8bd88bd8c000a0008000800076326cf197b0c000800080008000951446d2e00053da53da53dab9a1b9a1b9a14010812b8c6e8c6ec1ce9a248000800072016ef39c58b56280008000800093c04a11d2194bd84bd84bd8c000c000c00042317fdf8bd88bd8c000a0008000800076326cf197b0c000800080008000951446d2e000563256325632b9f7b9f7b9f7414d81698f0b8f0bc1959a728000800070a671eda17eb5e080008000800091b95349d2a04e814e814e81c000c000c00043497fe98e818e81c000a0008000800074ad70259d01c00080008000800093035070e000
def fWord: ℕ:= 0x80c07e80849c83148178872882c082cc7b647b9c7dcc78007c58756c83bc7b907b147b507a5485a484247af8869c80fc80b885a07a4487d083fc76e87f107d7886b47c3081b47a9886707b90862c85b87fc480747bbc7f84801c78607ec07c687f547fb8809c7bb880e870bc7af0838880007e6c872479107eac8110785c81447f187c947b647d608d288a447f9c785480247d147f5c81308724810c84fc836c80347f988208809c7d54892883b87bb4802474e07e587afc794088147e54850875dc7a388a68782083047fe0775082507d5c7fcc82e88b687fc482e87acc811c81187ee87f90817c7d0c81347d6c7dc87fdc80487ff47fa07f7480b080d47e047fe0847c7e14806080f479a0858c812084a880c082d07cac7ec47f607b4883f0847486a48e487f888cb079048384817887587e50828879ec73d87ad878907bd480807efc7e1c82207f04809c800c7ed07b2085507fd081388178881883f080c8863c817c84e471b07c887af874e87c9c829c856c78087d747a4c75b8838880808188804c81ac7aac86d87b9c867485ec7fc8807082887e047ed884dc821c7de485d080c483e0824481ac7bf089b4848c80ac818c847081247ee47f907eec859c7b8073787db47ad0800c70807c987c94852c7bf87c348a7c82e088c07f6c7d4c
def yCorner (up: Bool) (a b r j: ℕ): ℤ:=
  (BoxData.fieldAt yWord (((((if up then 4 else 0) + 2*a+b)*4)+r)*6+j) 16: ℤ) - 32768
def fCorner (i j: ℕ): ℤ:=
  (BoxData.fieldAt fWord (40*i+j) 16: ℤ) - 32768
def den (up: Bool): ℤ:= if up then 7962624 else 24000000000000
def factor (up: Bool): ℤ:= if up then 243 else 732421875
def powerCtrl: Bool → ℕ → ℕ → ℤ
  | false, 0, 0 => 24000000000000
  | false, 1, 0 => 24000000000000
  | false, 1, 1 => 336000000000
  | false, 2, 0 => 24000000000000
  | false, 2, 1 => 672000000000
  | false, 2, 2 => 12544000000
  | false, 3, 0 => 24000000000000
  | false, 3, 1 => 1008000000000
  | false, 3, 2 => 37632000000
  | false, 3, 3 => 1053696000
  | false, 4, 0 => 24000000000000
  | false, 4, 1 => 1344000000000
  | false, 4, 2 => 75264000000
  | false, 4, 3 => 4214784000
  | false, 4, 4 => 236027904
  | true, 0, 0 => 7962624
  | true, 1, 0 => 7962624
  | true, 1, 1 => 165888
  | true, 2, 0 => 7962624
  | true, 2, 1 => 331776
  | true, 2, 2 => 9216
  | true, 3, 0 => 7962624
  | true, 3, 1 => 497664
  | true, 3, 2 => 27648
  | true, 3, 3 => 1152
  | true, 4, 0 => 7962624
  | true, 4, 1 => 663552
  | true, 4, 2 => 55296
  | true, 4, 3 => 4608
  | true, 4, 4 => 384
  | _, _, _ => 0
def gramCtrl (up: Bool) (r j: ℕ): Sparse → ℤ
  | [] => 0
  | p::ps =>
      (if p.1%40=j then p.2 * powerCtrl up r (p.1/40) else 0) + gramCtrl up r j ps
def rawSlot (l: FaceSel) (i: ℕ): ℕ:=
  classIndex l.1 (min l.2.val i) (max l.2.val i)
def faceCtrl (l: FaceSel) (j: ℕ) (v: ℕ → ℤ): ℤ:=
  ([0,1,2,3,4,5].map fun k => if rawSlot l k = j then v k else 0).sum
def bottomCtrl (up: Bool) (a b i j: ℕ): ℤ:=
  if up then
    if i < 37 then
      let l:= labelT (i-23)
      faceCtrl l j (yCorner true a b l.1)
    else fCorner (i-37) j
  else if i < 35 then
    faceCtrl (labelT (i-23)) j (fun k => if k=0 then 8192 else 0)
  else
    let l:= labelJoint (i-35)
    faceCtrl l j (yCorner false a b l.1)
def ctrl (up: Bool) (a r i j: ℕ): ℤ:=
  if i < 23 then gramCtrl up r j (rows i)
  else factor up * ((4-(r:ℤ))*bottomCtrl up a 0 i j + r * bottomCtrl up a 1 i j)
def bz (up: Bool): ℕ → ℕ → ℕ → ℕ → ℤ:= ctrl up
def height (up: Bool): ℕ:= if up then 43 else 46
theorem ctrl_ok (up: Bool) {a r i j: ℕ} (ha: a < 2) (hr: r < 5)
    (hi: i < height up) (hj: j < 40): bz up a r i j = ctrl up a r i j:= by
  rfl
theorem rows_bound (i: Fin 23): ∀ v ∈ rows i.val, v.1/40 ≤ 4:= by
  have ht: ((List.range 23).all fun j => (rows j).all fun v => decide (v.1/40≤4)) = true:= by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at ht
  exact ht i.val i.isLt
end MOtie.Fixed
end

namespace MOtie
open BoxData
def upperBZ:= Fixed.ctrl true
def upperRZ (t i k: ℕ): ℤ:=
  (fieldAt upperR ((40*t+i)*43+k) 15: ℤ) - 16384
def upperB (a: Fin 2) (r: ℕ) (i: Fin 43) (j: Fin 40): ℝ:=
  (upperBZ a.val r i.val j.val: ℝ) / 7962624
def upperErr (i: Fin 43): ℝ:=
  if 23 ≤ i.val ∧ i.val < 37 then 26/200 else 0
end MOtie
section
noncomputable section
namespace MOtie.Fixed
open Finset MOthree.Mark
def cap (up: Bool) (y: ℝ):= if up then y/12 else y*(7/125)
set_option maxHeartbeats 2000000 in
lemma monomial (up: Bool) (y: ℝ) {k: ℕ} (hk: k ≤ 4) :
    (∑ r ∈ range 5, basis 4 r y * ((powerCtrl up r k: ℝ) / den up)) = cap up y ^ k:= by
  cases up <;> interval_cases k <;>
    norm_num [basis,sum_range_succ,Nat.choose,powerCtrl,cap,den] <;> ring
def vec (j: Fin 40): Fin 40 → ℝ:= fun k => if k = j then 1 else 0
lemma gram_exact (up: Bool) (y: ℝ) (j: Fin 40) (s: Sparse) (hs: ∀ v ∈ s, v.1/40 ≤ 4) :
    (∑ r ∈ range 5, basis 4 r y * ((gramCtrl up r j.val s: ℝ) / den up)) =
      lin (exponent (cap up y) (vec j)) s:= by
  induction s with
  | nil => simp [lin,gramCtrl]
  | cons v s ih =>
    have hi:= ih (fun w hw => hs w (List.mem_cons_of_mem v hw))
    have hk:= hs v (by simp)
    rw [show lin (exponent (cap up y) (vec j)) (v :: s) =
          (v.2:ℝ) * exponent (cap up y) (vec j) v.1 + lin (exponent (cap up y) (vec j)) s by
          simp [lin]]
    simp only [gramCtrl, Int.cast_add, add_div,mul_add,sum_add_distrib,hi]
    apply congrArg (· + lin (exponent (cap up y) (vec j)) s)
    by_cases hv: v.1 % 40 = j.val
    · simp only [hv, if_true,Int.cast_mul, exponent,vec,Fin.ext_iff, mul_one]
      rw [← monomial up y hk, Finset.mul_sum]
      apply sum_congr rfl
      intro r _
      ring
    · simp [hv,exponent,vec,Fin.ext_iff]
def BReal (up: Bool) (a: Fin 2) (r: ℕ) (i: Fin (height up)) (j: Fin 40):=
  (bz up a.val r i.val j.val: ℝ)/den up
lemma top (up: Bool) (x y: ℝ) (i: Fin (height up)) (j: Fin 40) (hi: i.val < 23) :
    approx x y (BReal up) i j = gramMap (cap up y) (vec j) ⟨i.val,hi⟩ := by
  have he (a: Fin 2): (∑ r ∈ range 5, basis 4 r y * BReal up a r i j) =
      gramMap (cap up y) (vec j) ⟨i.val,hi⟩ := by
    rw [gramMap_eval,← gram_exact up y _ _ (rows_bound ⟨i.val,hi⟩)]
    apply sum_congr rfl
    intro r hr
    simp only [BReal, ctrl_ok up a.isLt (mem_range.mp hr) i.isLt j.isLt,ctrl, if_pos hi]
  unfold approx
  rw [he,he]
  ring
lemma elevate (up: Bool) (y: ℝ) (v w: ℤ) :
    (∑ r ∈ range 5, basis 4 r y *
      (((factor up * ((4-(r:ℤ))*v + r*w): ℤ):ℝ) / den up)) =
      (1-y)*((v: ℝ)/8192)+ y*((w: ℝ)/8192):= by
  cases up <;> norm_num [basis,sum_range_succ,Nat.choose,factor,den] <;> ring
def mix (x y: ℝ) (f: ℕ → ℕ → ℤ): ℝ:=
  (1-x)*((1-y)*((f 0 0:ℝ)/8192)+y*((f 0 1:ℝ)/8192)) +
  x*((1-y)*((f 1 0:ℝ)/8192)+y*((f 1 1:ℝ)/8192))
lemma bottom (up: Bool) (x y: ℝ) (i: Fin (height up)) (j: Fin 40) (hi: ¬ i.val < 23) :
    approx x y (BReal up) i j = mix x y (fun a b => bottomCtrl up a b i.val j.val):= by
  have he (a: Fin 2): (∑ r ∈ range 5, basis 4 r y * BReal up a r i j) =
      (1-y)*((bottomCtrl up a.val 0 i.val j.val:ℝ)/8192)+
      y*((bottomCtrl up a.val 1 i.val j.val:ℝ)/8192):= by
    rw [← elevate up y]
    apply sum_congr rfl
    intro r hr
    simp only [BReal, ctrl_ok up a.isLt (mem_range.mp hr) i.isLt j.isLt,ctrl, if_neg hi]
  unfold approx
  rw [he,he]
  rfl
end MOtie.Fixed
end
end
section
noncomputable section
namespace MOtie.Fixed
open Finset MOthree.Mark
def hat (up: Bool) (x y: ℝ) (r: ℕ) (j: Fin 6): ℝ:=
  mix x y (fun a b => yCorner up a b r j.val)
def Close (up: Bool) (x y h B C: ℝ): Prop:=
  ∀ r < 4, (∑ i: Fin 6, |markY 3 r h B C i - hat up x y r i|) ≤
          if up then 26/200 else 11/200
lemma slot (l: FaceSel) (j: Fin 40) (k: Fin 6) :
    stamp (vec j) l.1 l.2 k = if rawSlot l k.val = j.val then 1 else 0:= by
  change (if h: rawSlot l k.val < 40 then vec j ⟨rawSlot l k.val,h⟩ else 0) = _
  by_cases hk: rawSlot l k.val < 40
  · simp [hk,vec,Fin.ext_iff]
  · have hn: rawSlot l k.val ≠ j.val:= by omega
    simp [hk,hn]
lemma face_act (l: FaceSel) (j: Fin 40) (v: ℕ → ℤ) :
    (faceCtrl l j.val v: ℝ)/8192 =
      act (vec j) l.1 (fun k => (v k.val:ℝ)/8192) l.2:= by
  have he (k: Fin 6) :
      ((if rawSlot l k.val = j.val then v k.val else 0: ℤ):ℝ) /8192 =
      stamp (vec j) l.1 l.2 k * ((v k.val:ℝ)/8192):= by
    rw [slot]
    split <;> simp
  unfold act
  simp_rw [← he]
  simp [faceCtrl,Fin.sum_univ_succ,add_div]
lemma act_hat (up: Bool) (x y: ℝ) (l: FaceSel) (j: Fin 40) :
    mix x y (fun a b => faceCtrl l j.val (yCorner up a b l.1)) =
      act (vec j) l.1 (hat up x y l.1) l.2:= by
  unfold hat mix
  simp only [face_act,act,Finset.mul_sum,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro k _
  ring
lemma act_err (l: FaceSel) (u v: Fin 6 → ℝ) :
    (∑ j: Fin 40, |act (vec j) l.1 u l.2 - act (vec j) l.1 v l.2|) ≤
      ∑ k: Fin 6, |u k-v k| := by
  calc
    _ ≤ ∑ j: Fin 40, ∑ k: Fin 6, |stamp (vec j) l.1 l.2 k * (u k - v k)| := by
      apply sum_le_sum
      intro j _
      simp only [act,← Finset.sum_sub_distrib,← mul_sub]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ _:= by
      rw [sum_comm]
      apply sum_le_sum
      intro k _
      simp only [slot]
      by_cases hk: rawSlot l k.val < 40
      · let t: Fin 40:= ⟨rawSlot l k.val,hk⟩
        have he: ∀ j: Fin 40, rawSlot l k.val = j.val ↔ t=j:= fun _ => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
        simp [he,ite_mul,apply_ite abs]
      · have hn (j: Fin 40): rawSlot l k.val ≠ j.val:= by omega
        simp [hn]
def F: (Fin 40 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun X i:= ∑ j: Fin 40, (fCorner i.val j.val:ℝ) / 8192 * X j
  map_add' X Y:= by ext i; simp [mul_add,sum_add_distrib]
  map_smul' c X:= by
    ext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    ring
lemma F_vec (i: Fin 6) (j: Fin 40) :
    F (vec j) i = (fCorner i.val j.val:ℝ)/8192:= by
  change (∑ k: Fin 40, (fCorner i.val k.val:ℝ)/8192 * vec j k) = _
  simp [vec,mul_ite]
lemma mix_const (x y: ℝ) (v: ℤ): mix x y (fun _ _ => v) = (v: ℝ)/8192:= by
  unfold mix
  ring
lemma edge (h: ℝ) {r: ℕ} (hr: r < 3) :
    markY 2 r h 0 0 = fun k: Fin 6 => ((if k.val=0 then 8192 else 0: ℤ):ℝ)/8192:= by
  funext k
  interval_cases r <;> fin_cases k <;> norm_num [markY,orbit,coordinate]
end MOtie.Fixed
end
end
section
noncomputable section
namespace MOtie.Fixed
open Finset MOthree.Mark
lemma upper_act (h B C: ℝ) (X: Fin 40 → ℝ) (i: Fin 43) :
    upperMap h B C F X i =
      if hi: i.val < 23 then gramMap h X ⟨i.val,hi⟩
      else if ht: i.val < 37 then
        act X (labelT (i.val-23)).1 (markY 3 (labelT (i.val-23)).1 h B C) (labelT (i.val-23)).2
      else F X ⟨i.val-37,by omega⟩ := by
  have hs: (i.val-23 < 14) ↔ i.val < 37:= by omega
  have ht: i.val - 23 - 14 = i.val - 37:= by omega
  simp only [upperMap,tieStack,LinearMap.coe_mk,AddHom.coe_mk,triangleNull,channel]
  split
  · rfl
  · split <;> split
    · rfl
    · omega
    · omega
    · apply congrArg (F X); exact Fin.ext ht
lemma upper_link (x y B C: ℝ) (hc: Close true x y (cap true y) B C) (i: Fin 43) :
    (∑ j: Fin 40, |upperMap (cap true y) B C F (vec j) i - approx x y upperB i j|) ≤
      upperErr i:= by
  change (∑ j: Fin 40, |upperMap (cap true y) B C F (vec j) i - approx x y (BReal true) i j|) ≤ _
  by_cases hi: i.val < 23
  · simp [upper_act, hi, top true x y i _ hi,upperErr,show ¬23≤ i.val by omega]
  simp only [upper_act,dif_neg hi,bottom true x y i _ hi,bottomCtrl,if_true]
  by_cases ht: i.val < 37
  · let l:= labelT (i.val-23)
    have hp: l.1 < 4:= by
      unfold l
      have hb: i.val-23 ≤ 13:= by omega
      generalize i.val-23=t at *
      interval_cases t <;> decide
    simp only [dif_pos ht,if_pos ht,act_hat]
    exact (act_err l _ _).trans (by simpa [upperErr,show 23≤ i.val by omega,ht] using hc l.1 hp)
  · simp [ht,F_vec,mix_const,upperErr]
end MOtie.Fixed
end
end
section
namespace MOtie
open Module LinearMap
abbrev Line (n: ℕ):= Fin n → ℝ
theorem rank_solution {n m b a t: ℕ}
    (G: Line n →ₗ[ℝ] Line m) (C: Line n →ₗ[ℝ] Line b)
    (D: Line m →ₗ[ℝ] Line a) (F: Line n →ₗ[ℝ] Line t)
    (ha: a ≤ m) (hd: m + b + t = n + a)
    (ho: Function.Surjective D)
    (hz: ∀ x, C x = 0 → D (G x) = 0)
    (hi: ∀ x, G x = 0 → C x = 0 → F x = 0 → x = 0)
    (v: Line m) (hv: D v = 0) (w: Line t) :
    ∃ x, G x = v ∧ C x = 0 ∧ F x = w:= by
  let A: C.ker →ₗ[ℝ] D.ker:=
    (G.comp C.ker.subtype).codRestrict D.ker
      (fun x => mem_ker.mpr (hz x (mem_ker.mp x.property)))
  let H: C.ker →ₗ[ℝ] D.ker × Line t:= A.prod (F.comp C.ker.subtype)
  have hH: Function.Injective H:= by
    intro x y he
    have hp: G x = G y:= congrArg (fun z => (z.1: Line m)) he
    have hq: F x = F y:= congrArg Prod.snd he
    have h:= hi (x.val - y.val)
      (by rw [map_sub, hp, sub_self])
      (by rw [map_sub, mem_ker.mp x.property, mem_ker.mp y.property, sub_self])
      (by rw [map_sub, hq, sub_self])
    exact Subtype.ext (sub_eq_zero.mp h)
  have c:= C.finrank_range_add_finrank_ker
  have d:= D.finrank_range_add_finrank_ker
  have l:= C.range.finrank_le
  rw [range_eq_top.mpr ho] at d
  simp only [Line, finrank_top, finrank_pi, Fintype.card_fin] at c d l
  have eq: finrank ℝ C.ker = finrank ℝ (D.ker × Line t):= by
    refine le_antisymm (finrank_le_finrank_of_injective hH) ?_
    rw [finrank_prod]
    simp only [Line, finrank_pi, Fintype.card_fin]
    omega
  obtain ⟨x,hx⟩ := (injective_iff_surjective_of_finrank_eq_finrank eq).mp hH
    (⟨v,mem_ker.mpr hv⟩,w)
  exact ⟨x,congrArg (fun z => (z.1: Line m)) hx,mem_ker.mp x.property,congrArg Prod.snd hx⟩
end MOtie
end
section
noncomputable section
namespace MOtie
open MOthree.Mark
def radix: ℤ:= 2^24
def mass: Row → ℤ
  | [] => 0
  | c::cs => |c|+mass cs
def roll: Row → ℤ
  | [] => 0
  | c::cs => c+radix*roll cs
lemma mass_ge (z: Row): 0 ≤ mass z:= by
  induction z with
  | nil => exact le_rfl
  | cons c cs h => exact add_nonneg (abs_nonneg c) h
lemma mass_plus (a b: Row): mass (plus a b) ≤ mass a+mass b:= by
  induction a generalizing b with
  | nil => simp [plus,mass]
  | cons c cs h =>
    cases b with
    | nil => simp [plus,mass]
    | cons d ds =>
      simp only [plus,mass]
      linarith only [h ds,abs_add_le c d]
lemma mass_scale (c: ℤ) (a: Row): mass (scale c a) = |c| * mass a:= by
  unfold scale
  induction a with
  | nil => simp [mass]
  | cons d ds h => simp only [List.map_cons,mass,h,abs_mul,mul_add]
lemma roll_plus (a b: Row): roll (plus a b) = roll a+roll b:= by
  induction a generalizing b with
  | nil => simp [plus,roll]
  | cons c cs h =>
    cases b with
    | nil => simp [plus,roll]
    | cons d ds =>
      rw [plus,roll,h,roll,roll]
      ring
lemma roll_scale (c: ℤ) (a: Row): roll (scale c a) = c*roll a:= by
  unfold scale
  induction a with
  | nil => simp [roll]
  | cons d ds h => simp only [List.map_cons,roll,h]; ring
def code (seq: ℕ → ℤ): Sparse → ℤ
  | [] => 0
  | (i,c)::qs => c*seq i+code seq qs
def limit (seq: ℕ → ℤ): Sparse → ℤ
  | [] => 0
  | (i,c)::qs => |c| * seq i+limit seq qs
lemma roll_project (M: ℕ → Row) (a: Sparse) :
    roll (project M a) = code (fun i => roll (M i)) a:= by
  induction a with
  | nil => rfl
  | cons p xs h =>
    rcases p with ⟨i,c⟩
    rw [project,roll_plus,h,roll_scale,code]
lemma mass_project (M: ℕ → Row) (a: Sparse) :
    mass (project M a) ≤ limit (fun i => mass (M i)) a:= by
  induction a with
  | nil => exact le_rfl
  | cons p xs h =>
    rcases p with ⟨i,c⟩
    rw [project,limit]
    apply (mass_plus _ _).trans
    rw [mass_scale]
    exact add_le_add_right h _
lemma radix_inj (z: Row) (h: roll z = 0) (hb: mass z < radix) (x: RSeq) :
    dot z x = 0:= by
  induction z generalizing x with
  | nil => rfl
  | cons c cs ih =>
    rw [roll] at h
    rw [mass] at hb
    have hd: c = radix * (-roll cs):= by linarith only [h]
    have hr: roll cs = 0:= by
      by_contra he
      have h1: (1:ℤ) ≤ |-roll cs| := by
        rw [abs_neg]; exact Int.one_le_abs he
      have hm:= mul_le_mul_of_nonneg_left h1 (show 0 ≤ radix by norm_num [radix])
      have heq: |c| = radix * |-roll cs| := by rw [hd,abs_mul,abs_of_nonneg (by norm_num [radix]: 0 ≤ radix)]
      linarith only [hm,heq,mass_ge cs,hb]
    have hc: c=0:= by rw [hr,mul_zero,add_zero] at h; exact h
    rw [dot,ih (by exact hr) (by linarith only [hb,abs_nonneg c]) (sh x),hc]
    simp
lemma mass_unit (j: ℕ): mass (unit j) = 1:= by
  induction j with
  | zero => simp [mass,unit]
  | succ j ih => simp [mass,unit,ih]
lemma roll_unit (j: ℕ): roll (unit j) = radix^j:= by
  induction j with
  | zero => simp [roll,unit]
  | succ j ih => simp [roll,unit,ih,pow_succ',radix]
def packedEqual (A B: Sparse): Prop:=
  code (fun j => radix^j) A = code (fun j => radix^j) B ∧
  limit (fun _ => 1) A + limit (fun _ => 1) B < radix
noncomputable instance (A B: Sparse): Decidable (packedEqual A B):= by
  unfold packedEqual
  infer_instance
lemma packedEqual.lin_eq {A B: Sparse} (h: packedEqual A B) (x: RSeq) :
    lin x A = lin x B:= by
  let S:= plus (project unit A) (scale (-1) (project unit B))
  have he: roll S = 0:= by
    simpa only [S,roll_plus,roll_scale,roll_project,roll_unit,h.1,neg_one_mul,
      add_neg_cancel] using (rfl: (0:ℤ) = 0)
  have hm: mass S < radix:= by
    refine lt_of_le_of_lt (mass_plus _ _) ?_
    rw [mass_scale,abs_neg,abs_one,one_mul]
    exact lt_of_le_of_lt (add_le_add (mass_project unit A) (mass_project unit B))
      (by simpa only [mass_unit] using h.2)
  have hz:= radix_inj S he hm x
  simp only [S,dot_plus,dot_scale,dot_lin] at hz
  push_cast at hz
  linarith only [hz]
end MOtie
end
end
section
noncomputable section
namespace MOtie.Eval
open MOthree.Mark
def base: ℤ:= 2^64
def digits: Row → ℤ
  | [] => 0
  | c::cs => c+base*digits cs
private lemma digits_plus (a b: Row): digits (plus a b) = digits a + digits b:= by
  induction a generalizing b with
  | nil => simp [plus,digits]
  | cons c cs h =>
    cases b with
    | nil => simp [plus,digits]
    | cons d ds => rw [plus,digits,h,digits,digits]; ring
private lemma digits_scale (c: ℤ) (a: Row): digits (scale c a) = c*digits a:= by
  unfold scale
  induction a with
  | nil => simp [digits]
  | cons d ds h => simp only [List.map_cons,digits,h]; ring
private lemma digits_unit (j: ℕ): digits (unit j) = base^j:= by
  induction j with
  | zero => simp [digits,unit]
  | succ j ih => simp [digits,unit,ih,pow_succ']
private lemma digits_zero (z: Row) (h: digits z = 0) (hb: mass z < base) (x: RSeq) :
    dot z x = 0:= by
  induction z generalizing x with
  | nil => rfl
  | cons c cs ih =>
    rw [digits] at h
    rw [mass] at hb
    have hd: c = base * (-digits cs):= by linarith only [h]
    have hr: digits cs = 0:= by
      by_contra he
      have h1: (1:ℤ) ≤ |-digits cs| := by
        rw [abs_neg]; exact Int.one_le_abs he
      have hm:= mul_le_mul_of_nonneg_left h1 (show 0 ≤ base by norm_num [base])
      have heq: |c| = base * |-digits cs| := by
        rw [hd,abs_mul,abs_of_nonneg (by norm_num [base]: 0 ≤ base)]
      linarith only [hm,heq,mass_ge cs,hb]
    have hc: c=0:= by rw [hr,mul_zero,add_zero] at h; exact h
    rw [dot,ih hr (by linarith only [hb,abs_nonneg c]) (sh x),hc]
    simp
structure J where
  i: ℕ
  j: ℕ
  k: ℕ
  mass: ℤ
  code: ℤ
def tag (i j k l: ℕ): ℕ:= i+17*j+68*k+272*l
def mon (z: ℤ) (i j k l: ℕ): J:= ⟨i,j,k,|z|,z*base^(tag i j k l)⟩
def cst (z: ℤ): J:= ⟨0,0,0,|z|,z⟩
def add (x y: J): J:=
  ⟨max x.i y.i,max x.j y.j,max x.k y.k,x.mass+y.mass,x.code+y.code⟩
def mul (x y: J): J:=
  ⟨x.i+y.i,x.j+y.j,x.k+y.k,x.mass*y.mass,x.code*y.code⟩
noncomputable instance: Add J:= ⟨add⟩
noncomputable instance: Mul J:= ⟨mul⟩
noncomputable instance: Sub J:= ⟨fun a b => a + cst (-1) * b⟩
noncomputable instance (m: ℕ): OfNat J m:= ⟨cst m⟩
def H:= mon 1 1 0 0 0
def B:= mon 1 0 1 0 0
def C:= mon 1 0 0 1 0
def P (l: ℕ):= mon 1 0 0 0 l
def Hpow (i: ℕ):= mon 1 i 0 0 0
private lemma add_mul (x y z: J) :
    (x+y)*z = x*z+y*z:= by
  cases x; cases y; cases z
  change mul (add _ _) _ = add (mul _ _) (mul _ _)
  simp only [mul,add,_root_.add_mul,max_add_add_right]
private lemma mul_add (x y z: J) :
    x*(y+z) = x*y+x*z:= by
  cases x; cases y; cases z
  change mul _ (add _ _) = add (mul _ _) (mul _ _)
  simp only [mul,add,_root_.mul_add,max_add_add_left]
private lemma mul_mon (z w: ℤ) (i j k l a b c d: ℕ) :
    mon z i j k l * mon w a b c d = mon (z*w) (i+a) (j+b) (k+c) (l+d):= by
  have he: tag (i+a) (j+b) (k+c) (l+d) = tag i j k l + tag a b c d:= by
    unfold tag; omega
  change mul _ _ = _
  simp only [mon,mul,abs_mul,he,pow_add]
  congr 1
  ring
structure Env where
  h: ℝ
  b: ℝ
  c: ℝ
  p: ℝ
inductive Rep (e: Env): J → ℝ → Prop
  | term (z: ℤ) (i j k l: ℕ) :
      Rep e (mon z i j k l) (z*e.h^i*e.b^j*e.c^k*e.p^l)
  | sum {x y: J} {u v: ℝ}: Rep e x u → Rep e y v → Rep e (x+y) (u+v)
variable {e: Env} {x y: J} {u v: ℝ}
private lemma Rep.times_term (hu: Rep e x u) (w: ℤ) (a b c d: ℕ) :
    Rep e (x * mon w a b c d) (u*(w*e.h^a*e.b^b*e.c^c*e.p^d)):= by
  induction hu with
  | term z i j k l =>
    rw [mul_mon]
    convert Rep.term (e:=e) (z*w) (i+a) (j+b) (k+c) (l+d) using 1
    push_cast
    simp only [pow_add]
    ring
  | sum _ _ i j => rw [add_mul,_root_.add_mul]; exact i.sum j
lemma Rep.times (hu: Rep e x u) (hv: Rep e y v): Rep e (x*y) (u*v):= by
  induction hv with
  | term w a b c d => exact hu.times_term w a b c d
  | sum _ _ i j => rw [mul_add,_root_.mul_add]; exact i.sum j
lemma const (e: Env) (z: ℤ): Rep e (cst z) z:= by
  have t:= Rep.term (e:=e) z 0 0 0 0
  simpa [mon,tag,cst] using t
lemma Rep.minus (hu: Rep e x u) (hv: Rep e y v): Rep e (x-y) (u-v):= by
  change Rep e (x+cst (-1)*y) _
  simpa only [Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using
    hu.sum ((const e (-1)).times hv)
def seq (e: Env) (n: ℕ):=
  e.h^(n%17)*e.b^(n/17%4)*e.c^(n/68%4)*e.p^(n/272)
def fits (x: J): Prop:= x.i < 17 ∧ x.j < 4 ∧ x.k < 4
private lemma Rep.row (hu: Rep e x u) (hs: fits x) :
    ∃ z: Row, digits z = x.code ∧ mass z ≤ x.mass ∧ dot z (seq e) = u:= by
  induction hu with
  | term z i j k l =>
    change i < 17 ∧ j < 4 ∧ k < 4 at hs
    have h1: tag i j k l % 17 = i:= by unfold tag; omega
    have h2: tag i j k l / 17 % 4 = j:= by unfold tag; omega
    have h3: tag i j k l / 68 % 4 = k:= by unfold tag; omega
    have h4: tag i j k l / 272 = l:= by unfold tag; omega
    refine ⟨scale z (unit (tag i j k l)),?_,?_,?_⟩
    · rw [digits_scale,digits_unit]; rfl
    · rw [mass_scale,mass_unit,mul_one]; exact le_rfl
    · rw [dot_scale,dot_unit]
      simp only [seq,h1,h2,h3,h4]
      ring
  | @sum x y u v _ _ i j =>
    change max x.i y.i < 17 ∧ max x.j y.j < 4 ∧ max x.k y.k < 4 at hs
    simp only [max_lt_iff] at hs
    obtain ⟨a,h1,h2,h3⟩ := i ⟨hs.1.1,hs.2.1.1,hs.2.2.1⟩
    obtain ⟨b,k1,k2,k3⟩ := j ⟨hs.1.2,hs.2.1.2,hs.2.2.2⟩
    refine ⟨plus a b,?_,?_,?_⟩
    · rw [digits_plus,h1,k1]; rfl
    · exact (mass_plus a b).trans (add_le_add h2 k2)
    · rw [dot_plus,h3,k3]
def check (x y: J): Prop:=
  fits (x+y) ∧ x.code = y.code ∧ x.mass+y.mass < base
noncomputable instance (x y: J): Decidable (check x y):= by unfold check fits; infer_instance
lemma Rep.eq (hu: Rep e x u) (hv: Rep e y v) (h: check x y): u = v:= by
  obtain ⟨z,hd,hm,he⟩ := (hu.minus hv).row (by
    change fits (x+cst (-1)*y)
    change max x.i (0+y.i) < 17 ∧ max x.j (0+y.j) < 4 ∧ max x.k (0+y.k) < 4
    rw [zero_add,zero_add,zero_add]
    exact h.1)
  change digits z = x.code + -1*y.code at hd
  change mass z ≤ x.mass + |(-1:ℤ)| * y.mass at hm
  rw [h.2.1,neg_one_mul,add_neg_cancel] at hd
  rw [abs_neg,abs_one,one_mul] at hm
  exact sub_eq_zero.mp (he.symm.trans (digits_zero z hd (hm.trans_lt h.2.2) (seq e)))
lemma rep_nat (e: Env) (n: ℕ): Rep e (cst n) n:= by simpa using const e n
lemma one (e: Env): Rep e 1 1:= by exact_mod_cast rep_nat e 1
lemma zero (e: Env): Rep e 0 0:= by exact_mod_cast rep_nat e 0
lemma two (e: Env): Rep e 2 2:= by exact_mod_cast rep_nat e 2
lemma three (e: Env): Rep e 3 3:= by exact_mod_cast rep_nat e 3
lemma four (e: Env): Rep e 4 4:= by exact_mod_cast rep_nat e 4
lemma eight (e: Env): Rep e 8 8:= by exact_mod_cast rep_nat e 8
lemma h (e: Env): Rep e H e.h:= by simpa [H] using Rep.term (e:=e) 1 1 0 0 0
lemma b (e: Env): Rep e B e.b:= by simpa [B] using Rep.term (e:=e) 1 0 1 0 0
lemma c (e: Env): Rep e C e.c:= by simpa [C] using Rep.term (e:=e) 1 0 0 1 0
lemma p (e: Env): Rep e (P 1) e.p:= by simpa [P] using Rep.term (e:=e) 1 0 0 0 1
lemma hp (e: Env) (i: ℕ): Rep e (Hpow i) (e.h^i):= by
  simpa [Hpow] using Rep.term (e:=e) 1 i 0 0 0
lemma pp (e: Env) (i: ℕ): Rep e (P i) (e.p^i):= by
  simpa [P] using Rep.term (e:=e) 1 0 0 0 i
def fs {α: Type} (a: List α) (f: α → J):= a.foldr (fun i v => f i + v) 0
lemma list {α: Type} {f: α → J} {g: α → ℝ} (a: List α)
    (w: ∀ i, Rep e (f i) (g i)): Rep e (fs a f) (a.map g).sum:= by
  induction a with
  | nil => exact zero e
  | cons i a ih => rw [List.map_cons,List.sum_cons]; exact (w i).sum ih
def vs (n: ℕ) (f: Fin n → J):= fs (List.finRange n) f
lemma vec {n: ℕ} {f: Fin n → J} {g: Fin n → ℝ}
    (w: ∀ i, Rep e (f i) (g i)): Rep e (vs n f) (∑ i, g i):= by
  have t:= list (List.finRange n) w
  rwa [← List.sum_toFinset _ (List.nodup_finRange n),List.toFinset_finRange] at t
end MOtie.Eval
end
namespace MOtie
theorem line_separation {n: ℕ} (f: Line n →ₗ[ℝ] ℝ)
    (h: ∀ x: ℝ, f (fun i => x^i.val) = 0) :
    ∀ v, f v = 0:= by
  classical
  let a (i: Fin n): Line n:= Pi.single i 1
  have expand (v: Line n): f v = ∑ i, v i * f (a i):= by
    have ha: ∑ i, (v i) • a i = v:= by
      ext j
      simp [a,Finset.sum_apply,Pi.single_apply]
    calc
      f v = f (∑ i, (v i) • a i):= congrArg f ha.symm
      _ = _:= by rw [map_sum]; simp [smul_eq_mul]
  let P:= ∑ i: Fin n, Polynomial.C (f (a i)) * Polynomial.X^i.val
  have hp: P = 0:= by
    apply Polynomial.funext
    intro x
    have hx:= h x
    rw [expand] at hx
    simp only [P,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_zero]
    rw [← hx]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hv (j: Fin n): f (a j) = 0:= by
    have hpj:= congrArg (fun q: Polynomial ℝ => q.coeff j.val) hp
    simpa [P,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
      Fin.val_inj] using hpj
  intro v
  simp [expand v,hv]
end MOtie
noncomputable section
namespace MOtie
private def codedSlope: ℕ → ℕ → ℕ → ℕ × ℕ
  | 2,0,0 => (1,2048)
  | 2,1,0 => (1,4097)
  | 2,1,1 => (1,4096)
  | 2,2,0 => (1,4098)
  | 2,2,1 => (1,8193)
  | 2,2,2 => (2,154685933568)
  | 3,0,0 => (10,0x30318024095009019001208400300cc02405300480880090420024044001800)
  | 3,0,1 => (18,0x1202540600c501f81900d80940120210039033028818c0b4053012020c02703201b008806c05200d810802402100fc044012041002404000c000)
  | 3,0,2 => (19,0x24195006071402d1640060310013933006c18c024093004854c012183004e0c80120620048488012082004808401205100124440049410012040004840)
  | 3,0,3 => (16,0x1202540480c501f81900900940120210036033016818c0b4053009020c012032018c08802405200d810800902100d8044009000)
  | 3,0,4 => (24,0x2d06540901c503a859004819402403100b418401204cc05a06303f024c120153024020c02d032024018806312203f014802408200d850801b0310168084024051006c444036041002408001b010)
  | 3,0,5 => (16,0x2d02540900c504801900fc09402d0210075033024018c18c053009020c01b032033c08802405201b010800902101b0044012000)
  | 3,0,6 => (23,0xd8195024071410e164024031009018401444cc0a2063036024c0fc15301b020c03f03201b018805a122036014802408200d85080120310144084024051006c444036041002408001b010)
  | 3,0,7 => (23,0x1f8195048071425216402402501200c403606100ab133075018c168093063054c09008302880c807e0620240488168052012020803614200240c4090021009014401b11100d810401b010)
  | 3,0,8 => (28,0x9002541200c5079819024019406c0710090084018c0cc27f163024064c0fc053024030c09018302524c806c0620090088090092055854802418200d810803183100b418403612101201440240810144504012020004814001b040)
  | 3,0,9 => (15,0x24195004871402d16400482500120c400244cc02d063004824c012153002460c00903200124880120520024208004821)
  | 3,0,10 => (22,0x5102540900c5043819017a194036071002408400900cc195163012014c0480c3004860c036132021c18800902200d824806c152009060801203100364840240510048204004820)
  | 3,0,11 => (21,0x10e19501b071408716406e42500c60c403de18c0ab19300d854c06c1c3006c60c08716200246480630520048308031882005a18400909100d854401b1810024140004880)
  | 3,0,12 => (23,0x4809500c031404806400906500481c40120210012033012058c048193012014c0180c301b060c0151320048588012022009024806c1520090208012061006c484024051000c0c0009020)
  | 3,0,13 => (21,0x1f8195048071422e16402402501200c405a0610099133067818c168093075054c168083021c0c809006202404881d405200d8508012031024008401b11100d810401b010)
  | 3,0,14 => (24,0x12002542400c50f301904801940d8071024008403180cc4fe163048064c1f8053048030c360183045c4c80d806201b00881200920bd054812008201200c405a06102884840fc05100240c0036020)
  | 3,0,15 => (26,0xa206541201c505e85903cc09408403100d818400fc4cc27f06303f064c06c153048070c18c08301ce0c811716201b06480c605200c03080d818200fc4c4009061009024406c151009020400a8300024180012050)
  | 3,0,16 => (22,0x3602540600c502401900fc194024071004808400480cc0c6163012014c0300c301b060c01b13200b418802409201b054802408200481080090310024184024051006c504009040)
  | 3,0,17 => (16,0x2406540481c50240590048094012031004818400904cc07e063012024c048153012020c02403200481880121220120148012021)
  | 3,0,18 => (22,0x14402542400c50ea01905e81940d807101b008402400cc534163048014c1200c30a2060c0d813205a018802402203602481b0152036020804803100901840361210240144012020)
  | 3,0,19 => (26,0x21c06543601c50f30590dc809418c03101b018400d84cc6c0063156064c0d81530d8070c318083018c0c8369162012064818c05202403081b018200d84c406c06101202440d815101202040090300024180024050)
  | 3,0,20 => (21,0x43819506c071421c1641b902503180c403606100361330f7818c2ac19306c070c18c083018c0c821c16200906480480c2036060803613101681840240910090204009030)
  | 3,0,21 => (21,0x9480950d8031421c06449f86507081c403602104651632f1c24c4ec0c3070860c3138620a8c6481681c204ec2080e116100242440240c101686040168600024240009080)
  | 3,0,22 => (12,0x8706540b41c5134425019b0c40fd264c1519c305fa24807f8c2010e6440169c100122400018c0)
  | 3,1,0 => (14,0x3031c036096003031803f0650048254024085005a0d00090640120150001833009008c0120430048048003001)
  | 3,1,1 => (22,0x18031806c06507502540600c50120214048034069c19006c09403f01500d808401c80cc02d06302ac08c144053016810c00603201d408806c01200d81080240110054004003000)
  | 3,1,2 => (25,0x181c600d859407e1950090614024134007e59006c09401685500180c400600cc05106300ea48c01209300d814c024083002450c00c032001218803a822009014801211200480440090410006404001800)
  | 3,1,3 => (21,0x480c601b0194168095012031404808501200d012906401202500fc0540240210043833006c18c0a202302d014c05a04300120c8036022018c0480120420024044012001)
  | 3,1,4 => (30,0x2407181441650b886540b418502404d00a216409902501d4154024031004818400b40cc1b0063036048c07e09302d014c0fc083024050c05a03200d8188087022048014806311201f8108009031014408405a01100481040091010024040009000)
  | 3,1,5 => (20,0x2403180d80650b882540900c502d021409003409b419007e09409001500fc08402400cc01b063057c08c120053031810c051022033c0480120420024044024001)
  | 3,1,6 => (28,0x2407181441650bd06540d818502404d00bd1640a2025021c1540240310024033079818c0f312301b024c144053036020c07e14301b00c801b06202f40880d8052016844806c04200d808405101100481040091010024040009000)
  | 3,1,7 => (28,0x4807182f416518306541f818505a04d00bd16415602504a4154048031009008403600cc396063080448c0b40930ea014c168083031850c090032006c1881e602203f014809011202d010801b02102400440120410024404009000)
  | 3,1,8 => (35,0x1200c60f30194630095024071424008505a00d02d916422e06503cc054048071024018407504cc24496304a408c24009313f854c0900c3024060c07e04301200c814406206f6488048092036014802401202402080ab14200900c400d861025208405a05100d84440240410048040009040)
  | 3,1,9 => (21,0x121c600d85940631950090614012134016825005a154004831001208400240cc036063006c48c009093016814c012083002450c009032006c0880049120024108004811)
  | 3,1,10 => (31,0x900c6087019432a095012071414408502400d01e6164122465021c054024071017a18402d04cc0d816301b008c1440930ca854c0480c3009010c01203202881880a2122006c24810e052002404803608200d850801203100d808400d9110048104004810)
  | 3,1,11 => (32,0x1b07181e616509b465405a0c5043861406c1340b64190457894043855005a0c406e42100c603302f458c23b99307bc14c05a1c302ac60c01b14301b04c8051162013224810e152004830800918200c6108012031006c18400489100b4144009081006c504004840)
  | 3,1,12 => (35,0x300c602401940fc095006071404808500900d005a164055865009005400c0710024184006c4cc06316300d808c048093024054c0180c3012060c024043004e4c802406200fc4880120920090548012012009020803614200240c4009061009014401b11100481040018300024080009010)
  | 3,1,13 => (27,0x1201c60bd059460c19507e061416813402f459055809411705501200c402402100d80330e5818c1cb12302d024c33c05305a020c0ea14302400c801b062065408812005202404480ea04200d80840900110024404009000)
  | 3,1,14 => (35,0x2400c61e60194c60095048071448008509000d05b216445c065079805409007104801840a204cc489163094808c48009327f054c1200c3048060c0fc04300904c82880620d1448809009206c014806c012048020817a14201b00c401b06103600840b4051028844407e041006c080036010)
  | 3,1,15 => (39,0x1201c6129059465419503c031428818503604d06810642cb82502f415403c03103cc08405100cc11296302f448c58e19313f814c0f01c303f060c03614301504c8109962056a0880a209208b85480300c201b060806304200904c403a86102f4484012091004814402408100d850400c030001218001f8200048140009040)
  | 3,1,16 => (28,0x18031816806508702540301c50360214090034051059030619404801500601c403f06100d8133024058c036023036024c18c15300c030c02404301200c806c0620144488012092016814802408200d850801b0210048144012041)
  | 3,1,17 => (22,0x1207180d8165063065409018501b04d016809404805500480c4012021005a033036018c06c123009024c0fc053012020c02414300480c806c02200901480121120090108012011)
  | 3,1,18 => (32,0x90031887006532a02541201c514402142d00341e605912241941d401502401c417a06103f01330d8058c1b0023144024ca68153048030c09004303f00c82880620a2048806c0920b4014802401203602080d814200900c40d802101201440361110120104012010)
  | 3,1,19 => (37,0x3601c63cc05953681950b403148701850d804d16c80648af02507981540b40310dc808418c00cc5e8163028848d1dc193360014c2d01c3156060c06c1430d804c828816204a40882640921b485480900c201206080c604202400c40d80610288484024091036014404808101b050401b0200048140012040)
  | 3,1,20 => (32,0x6c071879816526d06541680c510e06141441342d9019115e09410e05501680c41b9021021c0330bd058c0a212323b864c7bc05305a070c2ac18303844c814416204a408813209210e05480480c2009060806c061028848401209102d014402408100240c001b020)
  | 3,1,21 => (34,0xd803191b80654f502543a81c525202141b003489885928e319410e015021c1c449f8610384133524418dc09893232854c3840c32f1c20c2760320ec45887a5992189c1481441c20a8c6080b413101445840a689107085440240c10024204012030006c18000489000b4140009080)
  | 3,1,22 => (25,0xb41c610e0594438195039c31421c18526881909a209401263104d10841fa458c7e9193034870c3f49830bf41882fd09201a430817e882021c584087191005470404398100241800090900006300004880)
  | 3,2,0 => (15,0x80c8009025c00c0c700d8198024096001031802408600540d401206501201540030340090090012044004804c003002)
  | 3,2,1 => (21,0x400c704802580600c600900d41d40650480254090055008031412008502340d006c06401f80901b0054012011000f033028808c05a013012010c0360120048008006001)
  | 3,2,2 => (26,0x4071c048196002071801213501f85940481550040314048185002a4d006c06400b44900480940020310048084006c0cc012063006c08c048053002444c01214300060c801202200481080090110006404001800)
  | 3,2,3 => (20,0xc031c0d8096012031802403505a01940d809502401540180c50360214063034012019007e024048015004804400240cc05a023016804c0240430048048012002)
  | 3,2,4 => (29,0x601c706c06580301c601b04d42e216505a05540600c506c061403613409901900ea12406c025009015400c03101b008402d051009003301f818c05a02307e014c090113024010c012032024008807e01200901080121020048044012001)
  | 3,2,5 => (20,0x18031c1b009602403180480350b881941b009505a01540300c506c02140cf03401f819012002407e01500b404400240cc090023031804c0240430048048024002)
  | 3,2,6 => (28,0x18071c1b019600c071806c1350bd05941b015501803141b018500fc4d028806404384901b009400c03101b008402405100a203301b018c0a202306c014c07e11301b010c00903201b008806c01200901080121020048044012001)
  | 3,2,7 => (29,0xc01c70d806580601c603f04d460c1650fc05540c00c50d8061403f13415601902521240d802501200540180310360084036051013203302d018c1d40230b4014c0c6113024010c00903201f80880b401201201080121020048044012001)
  | 3,2,8 => (38,0x30031c36009605100d463006506c065448005503c071436008503cc4d08b81640798090360194120055051018402401100c1933090018c27f12306c024c12015301f804c0300c306c020c09014301b00c804806201b008812005202ac448024142004800800483100b4084024011009010401b1010024040009000)
  | 3,2,9 => (22,0x3071c0361960018718012135018c5940481550030314036185016819002d12400d8250024054001831003608400480cc00906300b408c024053002444c0091430024048009042)
  | 3,2,10 => (31,0x600c706c02580b40350ca81940d81950a201540781c506c02140a2134122459010e02406c06502f41540a2061002404401204cc144063065448c0d8093009004c0180c3036020c01214300d80c801b062021c08806c05200d84480241420048044012041)
  | 3,2,11 => (42,0x12071c14419600603180a213509b459410e095087055405a0c505106140f3034115e1900871240438250372054007871025208400fc4cc23b96303de08c10e193055854c01b113004870c144183006c50c01b132013218808712200d824801215200c60480060c200d820803184200240c4004861005a084012051006c44401b1410012040004840)
  | 3,2,12 => (33,0x200c7024025803003503f019404819502401540281c5024021401e13405585900480240240650048154036061004804400844cc048063012048c048093024054c024013002030c04808301b050c00c0320048188012122012014803611200901080030310048084012011)
  | 3,2,13 => (27,0xc01c70d806580601c603f04d460c1650fc05540c00c50d8061403f134156019022e1240d80250120054018031036008405a051013203302d018c19e0230b4014c0ea11305a010c00903202400880ea0120048408012001)
  | 3,2,14 => (33,0x1800c71b00258288035318019436019524001541e01c51b002141e613445c05903cc0241b006509001542880610240044060c4cc48006313f848c360093090054c0fc013018030c3600830d8050c0d803202401880d8022090014817a1120480108009031016808407e011)
  | 3,2,15 => (44,0x30071c360196010031818c13519505942d009514405540f00c50d8061422b0342cb819017a1240b402507980540140710630084036051005b933163858c27f0230b4064c1f815300d844c0301c30d8060c18c04301624c80a2062045c4880900920360548063012004030809008203605080138310048184009021012014403611100901040018300024080009010)
  | 3,2,16 => (34,0x10031c12009601e00d421c06502406541b0055014071412008501b04d0306164024009012019407e05501b01840120110030133036018c0c6123024024c024013004030c09008301b050c024032004818802d0220120148036112009010800600200240840120110024404003000)
  | 3,2,17 => (23,0x301c703606580181c601204d418c16504805540300c5036061416806402404900d809402401500180c4036021004814401200cc02406301f808c090053009044c0480430048088024012)
  | 3,2,18 => (31,0x1800c71b002582d003532a019436019528801541e01c51b0021428813448905903a80241b00650bd015428806101b004404804cc51006314d048c360093024004c0600c30d8020c28814303600c806c06205a00881b005203604480d80420090084048011)
  | 3,2,19 => (43,0x2401c728806580c00c614404d536816521c02550e01550b40314a201851e600d22bc0640f304908700946e401500f01c44a402101b014407e04cd1dc1631b0008c8701932ac054c06c113024070ca201830c6010c0d8132099018836912206c024809015203180480300c206c02081b014201200c402406101b008409005101b04440480410024080012010)
  | 3,2,20 => (38,0x48071c510196018031828813526d059443809521c05541680c514406143cc034457819021c12410e0250dc805401e071094808403605100fc13323b858c3de02310e064c558153012070c510183063010c06c13204c818821c122036024804815200603080d80820360508024031004818405a0210120144024041)
  | 3,2,21 => (46,0x90031ca2009605407185e80354f50194af81954a401542a01c52880214b76134a38c59021c02419506524fc154069031151818403601106db033702618c4651232a3024d78e053015030cec4083070850c13b1321e965883138220f30648546152015070843818204ec10801b131029a1840e112101b0244012051003030406c081016850400903000121800168200048140009040)
  | 3,2,22 => (38,0x1e071c21c196017831816813510e05942b509510e055407e0c5087061433603426881900dc89426881500739c413442102a31331fa458c2761931fa454c3f498303fc0c82fd06204ec2482fd052005430817e88200b44c408716100fc6440871510018704043981000c0c000906000122400090500002300004880)
  | _,_,_ => (0,0)
def profRows (s k i: ℕ): List (ℕ × ℕ × ℕ × ℤ):=
  let (n,v):= codedSlope s k i
  (List.range n).map fun t =>
    let w:= (v >>> (26*t)) % 67108864
    let a: ℤ:= ((w/512: ℕ): ℤ)
    (w%16,(w/16)%4,(w/64)%4,if w/256%2=0 then a else -a)
end MOtie
end
noncomputable section
namespace MOtie
open MOthree.Mark Finset
def slope (s: ℕ) (h B C: ℝ) (k: Fin 3) (i: Fin 23): ℝ:=
  ((profRows s k.val i.val).map fun q =>
    (q.2.2.2:ℝ) * h^q.1 * B^q.2.1 * C^q.2.2.1).sum
def profileD (s: ℕ) (h B C: ℝ): Line 23 →ₗ[ℝ] Line 3 where
  toFun Y k:= (∑ i, slope s h B C k i * Y i)/3
  map_add' X Y:= by
    ext k
    simp only [Pi.add_apply,mul_add,sum_add_distrib,add_div]
  map_smul' c X:= by
    ext k
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [← mul_div_assoc, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring
namespace Eval
def slopeCode (s k i: ℕ): J:=
  fs (profRows s k i) (fun q => mon q.2.2.2 q.1 q.2.1 q.2.2.1 0)
lemma slopeRep (e: Env) (s: ℕ) (k: Fin 3) (i: Fin 23) :
    Rep e (slopeCode s k i) (slope s e.h e.b e.c k i):= by
  unfold slopeCode slope
  apply list
  intro q
  simpa only [pow_zero,mul_one] using Rep.term (e:=e) q.2.2.2 q.1 q.2.1 q.2.2.1 0
def X (p: ℝ): Line 40:= fun i => p^i.val
def gram (i: ℕ): J:=
  fs (rows i) fun t => mon t.2 (t.1/40) 0 0 (t.1%40)
lemma gramRep (e: Env) (i: Fin 23) :
    Rep e (gram i) (gramMap e.h (X e.p) i):= by
  unfold gram
  rw [gramMap_eval]
  unfold lin
  apply list
  intro q
  simpa only [pow_zero,mul_one,mul_assoc,exponent,X] using
    Rep.term (e:=e) q.2 (q.1/40) 0 0 (q.1%40)
def left (s: ℕ) (k: Fin 3): J:=
  vs 23 fun i => slopeCode s k i * gram i
lemma leftRep (e: Env) (s: ℕ) (k: Fin 3) :
    Rep e (left s k) (3*profileD s e.h e.b e.c (gramMap e.h (X e.p)) k):= by
  have hl: Rep e (left s k) (∑ i, slope s e.h e.b e.c k i * gramMap e.h (X e.p) i):=
    vec fun i => (slopeRep e s k i).times (gramRep e i)
  change Rep e (left s k) (3*((∑ i, _)/3))
  rw [mul_div_cancel₀ _ (by norm_num: (3:ℝ) ≠ 0)]
  exact hl
def stampCode (r: ℕ) (i j: Fin 6): J:=
  let k:= classIndex r (min i.val j.val) (max i.val j.val)
  if k < 40 then P k else 0
lemma stampRep (e: Env) (r: ℕ) (i j: Fin 6) :
    Rep e (stampCode r i j) (stamp (X e.p) r i j):= by
  unfold stampCode stamp
  dsimp only
  split <;> first | exact pp e _ | exact zero e
def coord (s: ℕ) (i: ℕ): J:=
  if i=0 then 1 else if s=2 then 0 else if i=1 then B else C
lemma coordRep (e: Env) (s: ℕ) (h0: s = 2 → e.b = 0 ∧ e.c = 0) (i: ℕ) :
    Rep e (coord s i) (coordinate e.b e.c i):= by
  unfold coord coordinate
  by_cases hi: i = 0
  · rw [if_pos hi,if_pos hi]; exact one e
  rw [if_neg hi,if_neg hi]
  by_cases hs: s = 2
  · rw [if_pos hs,(h0 hs).1,(h0 hs).2,ite_self]; exact zero e
  rw [if_neg hs]
  split <;> first | exact b e | exact c e
def Y (s r: ℕ) (i: Fin 6): J:=
  fs (orbit s r i.val) fun q =>
    cst q.2.2.2 * Hpow q.2.2.1 * coord s q.1 * coord s q.2.1
def Z (s r: ℕ) (k: Fin 3) (i: Fin 6): J:=
  fs (orbit s r i.val) fun q =>
    cst q.2.2.2 * Hpow q.2.2.1 *
      ((if q.1=k.val then coord s q.2.1 else 0) +
       (if q.2.1=k.val then coord s q.1 else 0))
lemma YRep (e: Env) (s: ℕ) (h0: s = 2 → e.b = 0 ∧ e.c = 0) (r: ℕ) (i: Fin 6) :
    Rep e (Y s r i) (markY s r e.h e.b e.c i):= by
  unfold Y markY
  apply list
  intro t
  exact (((const e _).times (hp e _)).times (coordRep e s h0 _)).times (coordRep e s h0 _)
lemma ZRep (e: Env) (s: ℕ) (h0: s = 2 → e.b = 0 ∧ e.c = 0)
    (r: ℕ) (k: Fin 3) (i: Fin 6) :
    Rep e (Z s r k i) (markJ s r e.h e.b e.c k i):= by
  unfold Z markJ
  apply list
  intro t
  apply ((const e _).times (hp e _)).times
  apply Rep.sum
  · split <;> first | exact coordRep e s h0 _ | exact zero e
  · split <;> first | exact coordRep e s h0 _ | exact zero e
def prodWeight (s: ℕ): ℕ → J
  | 0 => 1
  | r+1 => prodWeight s r * (1+cst (2-(s:ℤ)-r)*H)
def weight (s r: ℕ): J:= cst (s.descFactorial r) * prodWeight s r
lemma weightRep (e: Env) (s r: ℕ): Rep e (weight s r) (gamma s r e.h):= by
  unfold weight gamma
  apply (rep_nat e _).times
  induction r with
  | zero => rw [prod_range_zero,prodWeight]; exact one e
  | succ r ih =>
    rw [prodWeight,prod_range_succ]
    have q: Rep e (cst (2-(s:ℤ)-r)) ((2:ℝ)-s-r):= by
      simpa using const e (2-(s:ℤ)-r)
    exact ih.times ((one e).sum (q.times (h e)))
def rightPart (s r: ℕ) (k: Fin 3): J:=
  2 * weight s r * vs 6 (fun i => Z s r k i *
      vs 6 fun j => stampCode r i j * Y s r j)
lemma rightPartRep (e: Env) (s: ℕ) (h0: s = 2 → e.b = 0 ∧ e.c = 0)
    (r: ℕ) (k: Fin 3) :
    Rep e (rightPart s r k)
      (termD r (gamma s r e.h) (markY s r e.h e.b e.c)
        (markJ s r e.h e.b e.c) (X e.p) k):=
  ((two e).times (weightRep e s r)).times (vec fun i =>
    (ZRep e s h0 r k i).times (vec fun j =>
      (stampRep e r i j).times (YRep e s h0 r j)))
def right (s: ℕ) (k: Fin 3): J:= 3 * fs (List.range 4) (fun r => rightPart s r k)
lemma rightRep (e: Env) (s: ℕ) (h0: s = 2 → e.b = 0 ∧ e.c = 0) (k: Fin 3) :
    Rep e (right s k)
      (3 * ∑ r ∈ range 4, termD r (gamma s r e.h) (markY s r e.h e.b e.c)
        (markJ s r e.h e.b e.c) (X e.p) k):= by
  have t:= list (List.range 4) (fun r => rightPartRep e s h0 r k)
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range] at t
  exact (three e).times t
end Eval
end MOtie
end
noncomputable section
namespace MOtie
open Finset
private def sLin (r: ℕ) (i j: Fin 6): Line 40 →ₗ[ℝ] ℝ where
  toFun X:= stamp X r i j
  map_add' X Y:= by
    unfold stamp
    dsimp only
    split
    · rfl
    · exact (add_zero _).symm
  map_smul' c X:= by
    unfold stamp
    dsimp only
    split
    · rfl
    · exact (smul_zero _).symm
private def dLin (s: ℕ) (h B C: ℝ) (k: Fin 3): Line 40 →ₗ[ℝ] ℝ:=
  ∑ r ∈ range 4, (2 * gamma s r h) •
    ∑ i, (markJ s r h B C k i) • ∑ j, (markY s r h B C j) • sLin r i j
private theorem dLin_eq (s: ℕ) (h B C: ℝ) (k: Fin 3) (X: Line 40) :
    dLin s h B C k X =
    ∑ r ∈ range 4, termD r (gamma s r h) (markY s r h B C) (markJ s r h B C) X k:= by
  simp only [dLin,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun r _ => ?_
  unfold termD act
  congr 1
  apply sum_congr rfl
  intro i _
  congr 1
  refine sum_congr rfl fun j _ => ?_
  exact mul_comm _ _
def rowIdentity (s: ℕ) (k: Fin 3): Prop:= Eval.check (Eval.left s k) (Eval.right s k)
noncomputable instance (s: ℕ) (k: Fin 3): Decidable (rowIdentity s k):=
  inferInstanceAs (Decidable (Eval.check _ _))
theorem profileD_gram_of (s: ℕ) (h B C: ℝ) (h0: s = 2 → B = 0 ∧ C = 0)
    (D: ∀ k, rowIdentity s k) (X: Line 40) :
    profileD s h B C (gramMap h X) =
      ∑ r ∈ range 4, termD r (gamma s r h) (markY s r h B C) (markJ s r h B C) X:= by
  funext k
  rw [Finset.sum_apply,← dLin_eq]
  let A: Line 40 →ₗ[ℝ] ℝ:=
    (LinearMap.proj k).comp ((profileD s h B C).comp (gramMap h))
  change A X = _
  apply sub_eq_zero.mp
  change (A - dLin s h B C k) X = 0
  apply line_separation
  intro p
  let e: Eval.Env:= ⟨h,B,C,p⟩
  have ht:= (Eval.leftRep e s k).eq (Eval.rightRep e s h0 k) (D k)
  change A (Eval.X p) - dLin s h B C k (Eval.X p) = 0
  rw [dLin_eq]
  exact sub_eq_zero.mpr (mul_left_cancel₀ (by norm_num: (3:ℝ) ≠ 0) ht)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem rowGreen2: ∀ k, rowIdentity 2 k:= by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem rowGreen3: ∀ k, rowIdentity 3 k:= by decide +kernel
theorem profileD_gram {s: ℕ} (hs: s = 2 ∨ s = 3) (h B C: ℝ)
    (h0: s = 2 → B = 0 ∧ C = 0) (X: Line 40) :
    profileD s h B C (gramMap h X) =
      ∑ r ∈ range 4, termD r (gamma s r h) (markY s r h B C) (markJ s r h B C) X:= by
  refine profileD_gram_of s h B C h0 ?_ X
  rcases hs with rfl|rfl
  · exact rowGreen2
  · exact rowGreen3
end MOtie
end
noncomputable section
namespace MOtie
open Finset
def bulk (n r: ℕ) (p h: ℝ):=
  ∏ i ∈ range n, if i < r-2 then p-i*h else 1-i*h
def common (h: ℝ):= bulk 2 2 0 h * bulk 6 2 0 h
def rest (h: ℝ):= ∏ i ∈ range 4, (1-((2+i:ℕ):ℝ)*h)
lemma bulk_nz (n: ℕ) (hn: n ≤ 6) (h: ℝ) (hu: h ≤ 1/12) :
    bulk n 2 0 h ≠ 0:= by
  unfold bulk
  apply prod_ne_zero_iff.mpr
  intro i hi
  simp only [Nat.sub_self,not_lt_zero,↓reduceIte]
  have hi' : (i:ℝ) ≤ 5:= by exact_mod_cast (show i ≤ 5 by have:= mem_range.mp hi; omega)
  have hi0: (0:ℝ) ≤ i:= by positivity
  nlinarith only [hi',hu,hi0]
lemma common_ne (h: ℝ) (hu: h ≤ 1/12): common h ≠ 0:=
  mul_ne_zero (bulk_nz 2 (by decide) h hu) (bulk_nz 6 (by decide) h hu)
lemma bulk_clear (p h: ℝ) (hu: h ≤ 1/12) (n r: ℕ)
    (hn: n ≤ 6) (hr: r ≤ n+2): bulk n 2 0 h * qLaw p h r = bulk n r p h:= by
  have hq: qLaw p h r =
      ∏ i ∈ range n, if i < r-2 then (p-i*h)/(1-i*h) else 1:= by
    unfold qLaw
    rw [← prod_subset (range_mono (by omega: r-2 ≤ n))
      (f:=fun i => if i < r-2 then (p-i*h)/(1-i*h) else 1)
      (by intro i _ hi; rw [if_neg (mt mem_range.mpr hi)])]
    exact prod_congr rfl fun i hi => (if_pos (mem_range.mp hi)).symm
  rw [hq]
  unfold bulk
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have hnz:= (prod_ne_zero_iff.mp (show (∏ j ∈ range n, (1-(j:ℝ)*h)) ≠ 0 by
    simpa [bulk] using bulk_nz n hn h hu)) i hi
  simp only [Nat.sub_self,not_lt_zero,↓reduceIte]
  split
  · exact mul_div_cancel₀ _ hnz
  · exact mul_one _
def massPair (p h: ℝ) (i j: ℕ):= rest h * bulk 2 i p h * bulk 2 j p h
lemma massPair_eq (p h: ℝ) (hu: h ≤ 1/12) {i j: ℕ} (hi: i ≤ 4) (hj: j ≤ 4) :
    massPair p h i j = common h * (qLaw p h i * qLaw p h j):= by
  have h6: bulk 6 2 0 h = bulk 2 2 0 h * rest h:= by
    simp only [bulk,rest,Nat.sub_self,not_lt_zero,↓reduceIte]
    exact prod_range_add (fun i => 1-(i:ℝ)*h) 2 4
  unfold massPair common
  rw [← bulk_clear p h hu 2 i (by decide) hi,
      ← bulk_clear p h hu 2 j (by decide) hj,h6]
  ring
def num2 (p h: ℝ) (a: Config):=
  let (_,ab,cd,ac,bd,ad,bc):= a
  massPair p h ab cd + massPair p h ac bd + massPair p h ad bc
def num4 (p h: ℝ) (a: Config):= 3 * bulk 2 2 0 h * bulk 6 a.1 p h
def admissible (a: Config): Prop:=
  let (u,ab,cd,ac,bd,ad,bc):= a
  u ≤ 8 ∧ ab ≤ 4 ∧ cd ≤ 4 ∧ ac ≤ 4 ∧ bd ≤ 4 ∧ ad ≤ 4 ∧ bc ≤ 4
noncomputable instance (a: Config): Decidable (admissible a):= by
  rcases a with ⟨u,ab,cd,ac,bd,ad,bc⟩
  unfold admissible
  infer_instance
lemma clear_config (p h L: ℝ) (hu: h ≤ 1/12) (a: Config) (ha: admissible a) :
    common h * targetAt p h L a = L * num2 p h a - num4 p h a:= by
  rcases a with ⟨u,ab,cd,ac,bd,ad,bc⟩
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := ha
  unfold targetAt num2 num4
  dsimp only
  rw [massPair_eq p h hu h2 h3,massPair_eq p h hu h4 h5,massPair_eq p h hu h6 h7,
      ← bulk_clear p h hu 6 u (by decide) h1]
  unfold common
  ring
lemma clear_target (p h L: ℝ) (hu: h ≤ 1/12) (i: Fin 23) :
    common h * target p h L i =
      L * num2 p h (counts i.val) - num4 p h (counts i.val):=
  clear_config p h L hu _ ((by decide: ∀ i: Fin 23, admissible (counts i.val)) i)
end MOtie
end
noncomputable section
namespace MOtie.Eval
open Finset
def products (f: ℕ → J): ℕ → J
  | 0 => 1
  | n+1 => products f n * f n
lemma productsRep {e: Env} {f: ℕ → J} {g: ℕ → ℝ} (n: ℕ)
    (hf: ∀ i, Rep e (f i) (g i)) :
    Rep e (products f n) (∏ i ∈ range n, g i):= by
  induction n with
  | zero => rw [products,prod_range_zero]; exact one e
  | succ n h => rw [products,prod_range_succ]; exact h.times (hf n)
def bulkCode (n r: ℕ): J:=
  products (fun i => (if i < r-2 then P 1 else 1)-cst i*H) n
lemma bulkRep (e: Env) (n r: ℕ) :
    Rep e (bulkCode n r) (bulk n r e.p e.h):= by
  unfold bulkCode bulk
  apply productsRep
  intro i
  split <;> first
    | exact (p e).minus ((rep_nat e i).times (h e))
    | exact (one e).minus ((rep_nat e i).times (h e))
lemma denRep (e: Env) (n: ℕ) :
    Rep e (bulkCode n 2) (bulk n 2 0 e.h):= by
  simpa only [bulk,Nat.sub_self,not_lt_zero,↓reduceIte] using bulkRep e n 2
def restCode:= products (fun i => 1 - cst ((2+i:ℕ):ℤ)*H) 4
lemma restRep (e: Env): Rep e restCode (rest e.h):=
  productsRep 4 fun i => (one e).minus ((rep_nat e (2+i)).times (h e))
def commonCode:= bulkCode 2 2 * bulkCode 6 2
lemma commonRep (e: Env): Rep e commonCode (common e.h):=
  (denRep e 2).times (denRep e 6)
def pairCode (i j: ℕ):= restCode * bulkCode 2 i * bulkCode 2 j
lemma pairRep (e: Env) (i j: ℕ): Rep e (pairCode i j) (massPair e.p e.h i j):=
  ((restRep e).times (bulkRep e 2 i)).times (bulkRep e 2 j)
def totalCode (q: Bool) (a: Config):=
  let (u,ab,cd,ac,bd,ad,bc):= a
  if q then pairCode ab cd + pairCode ac bd + pairCode ad bc
  else 3 * bulkCode 2 2 * bulkCode 6 u
def totalValue (q: Bool) (p h: ℝ) (a: Config):=
  if q then num2 p h a else num4 p h a
lemma totalRep (e: Env) (q: Bool) (a: Config) :
    Rep e (totalCode q a) (totalValue q e.p e.h a):= by
  rcases a with ⟨u,ab,cd,ac,bd,ad,bc⟩
  cases q
  · exact ((three e).times (denRep e 2)).times (bulkRep e 6 u)
  · exact ((pairRep e ab cd).sum (pairRep e ac bd)).sum (pairRep e ad bc)
def statY: ℕ → J
  | 0 => (P 1+H)*(P 1+2*H)*C
  | 1 => (P 1+H)*(B+(P 1+2*H)*C)
  | 2 => 1+(P 1+H)*(2*B+(P 1+2*H)*C)
  | _ => 3+(P 1+H)*(3*B+(P 1+2*H)*C)
def statZ: ℕ → J
  | 0 => (1-P 1)*(1-P 1-H)*(1-P 1-2*H)*C
  | 1 => 3*(1-P 1)*(1-P 1-H)*(B+(P 1+2*H)*C)
  | 2 => 3*(1-P 1)*statY 2
  | _ => P 1 * statY 3
lemma statYRep (e: Env) (i: ℕ) :
    Rep e (statY i) (Stat.y e.p e.h e.b e.c i):= by
  have a:= (p e).sum (h e)
  have d:= (p e).sum ((two e).times (h e))
  match i with
  | 0 => exact (a.times d).times (c e)
  | 1 => exact a.times ((b e).sum (d.times (c e)))
  | 2 => exact (one e).sum (a.times (((two e).times (b e)).sum (d.times (c e))))
  | _+3 => exact (three e).sum (a.times (((three e).times (b e)).sum (d.times (c e))))
lemma statZRep (e: Env) (i: ℕ) :
    Rep e (statZ i) (Stat.z e.p e.h e.b e.c i):= by
  have a:= (one e).minus (p e)
  have d:= (p e).sum ((two e).times (h e))
  match i with
  | 0 => exact ((a.times (a.minus (h e))).times (a.minus ((two e).times (h e)))).times (c e)
  | 1 => exact (((three e).times a).times (a.minus (h e))).times ((b e).sum (d.times (c e)))
  | 2 => exact ((three e).times a).times (statYRep e 2)
  | _+3 => exact (p e).times (statYRep e 3)
def statM:= statY 0*statZ 0 + statY 1*statZ 1 + statY 2*statZ 2 + statY 3*statZ 3
lemma statMRep (e: Env): Rep e statM (Stat.m e.p e.h e.b e.c):= by
  have a (i: ℕ):= (statYRep e i).times (statZRep e i)
  exact (((a 0).sum (a 1)).sum (a 2)).sum (a 3)
def gradCode (M: J) (Z: ℕ → J): ℕ → J
  | 0 => 4*M*(Z 2+3*Z 3)
  | 1 => 4*M*(P 1+H)*(Z 1+2*Z 2+3*Z 3)
  | _ => 4*M*(P 1+H)*(P 1+2*H)*(Z 0+Z 1+Z 2+Z 3)
lemma gradRep {e: Env} {M: J} {m: ℝ} {Z: ℕ → J} {z: ℕ → ℝ}
    (hm: Rep e M m) (hz: ∀ i, Rep e (Z i) (z i)) (i: ℕ) :
    Rep e (gradCode M Z i) (Stat.grad e.p e.h m z i):= by
  have a:= (four e).times hm
  have d:= a.times ((p e).sum (h e))
  match i with
  | 0 => exact a.times ((hz 2).sum ((three e).times (hz 3)))
  | 1 => exact d.times (((hz 1).sum ((two e).times (hz 2))).sum ((three e).times (hz 3)))
  | _+2 => exact (d.times ((p e).sum ((two e).times (h e)))).times ((((hz 0).sum (hz 1)).sum (hz 2)).sum (hz 3))
def edgeCode (k: Fin 3):=
  if k.val=0 then 4 else if k.val=1 then 8*(P 1+H) else 4*(P 1+H)*(P 1+2*H)
def aimCode (s: ℕ) (q: Bool) (k: Fin 3): J:=
  if s=2 then edgeCode k else if q then gradCode statM statZ k.val
  else gradCode 1 (fun i => statZ i * (statY i * statY i)) k.val
def aim (s: ℕ) (q: Bool) (p h B C: ℝ): Line 3:=
  if s=2 then edgeM p h else if q then triangleM p h B C else triangleT p h B C
lemma aimRep (e: Env) (s: ℕ) (q: Bool) (k: Fin 3) :
    Rep e (aimCode s q k) (aim s q e.p e.h e.b e.c k):= by
  unfold aimCode aim
  by_cases hs: s = 2
  · rw [if_pos hs,if_pos hs]
    unfold edgeCode edgeM
    split
    · exact four e
    split
    · exact (eight e).times ((p e).sum (h e))
    exact ((four e).times ((p e).sum (h e))).times ((p e).sum ((two e).times (h e)))
  rw [if_neg hs,if_neg hs]
  cases q
  · simp only [Bool.false_eq_true,↓reduceIte,triangleT,pow_two]
    exact gradRep (one e) (fun i => (statZRep e i).times ((statYRep e i).times (statYRep e i))) k.val
  · exact gradRep (statMRep e) (statZRep e) k.val
def tin (s: ℕ) (q: Bool) (k: Fin 3):=
  vs 23 (fun i => slopeCode s k i * totalCode q (counts i.val))
def tout (s: ℕ) (q: Bool) (k: Fin 3):= 3 * commonCode * aimCode s q k
lemma tinRep (e: Env) (s: ℕ) (q: Bool) (k: Fin 3) :
    Rep e (tin s q k)
      (∑ i, slope s e.h e.b e.c k i * totalValue q e.p e.h (counts i.val)):=
  vec fun i => (slopeRep e s k i).times (totalRep e q (counts i.val))
lemma toutRep (e: Env) (s: ℕ) (q: Bool) (k: Fin 3) :
    Rep e (tout s q k) (3 * common e.h * aim s q e.p e.h e.b e.c k):=
  ((three e).times (commonRep e)).times (aimRep e s q k)
end MOtie.Eval
end
noncomputable section
namespace MOtie
open Finset Eval
def slopeCheck (s: ℕ) (q: Bool) (k: Fin 3):= Eval.check (tin s q k) (tout s q k)
noncomputable instance (s: ℕ) (q: Bool) (k: Fin 3): Decidable (slopeCheck s q k):=
  inferInstanceAs (Decidable (Eval.check (tin s q k) (tout s q k)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem slopeGreen2: ∀ q k, slopeCheck 2 q k:= by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem slopeGreen3: ∀ q k, slopeCheck 3 q k:= by decide +kernel
theorem profileD_target {p h B C L: ℝ} (hu: h ≤ 1/12) (s: ℕ)
    (hd: ∀ q k, slopeCheck s q k) :
    profileD s h B C (target p h L) =
      L • aim s true p h B C - aim s false p h B C:= by
  funext k
  let e: Eval.Env:= ⟨h,B,C,p⟩
  let f:= slope s h B C k
  have hg (q: Bool) :
      (∑ i, f i * totalValue q p h (counts i.val)) = 3 * common h * aim s q p h B C k:=
    (tinRep e s q k).eq (toutRep e s q k) (hd q k)
  have ht: common h * (∑ i, f i * target p h L i) =
      L * (∑ i, f i * totalValue true p h (counts i.val)) -
      ∑ i, f i * totalValue false p h (counts i.val):= by
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm,clear_target p h L hu]
    simp only [totalValue,↓reduceIte,Bool.false_eq_true]
    ring
  rw [hg,hg] at ht
  change (∑ i, f i * target p h L i)/3 =
    L * aim s true p h B C k - aim s false p h B C k
  apply mul_left_cancel₀ (common_ne h hu)
  rw [← mul_div_assoc,ht]
  ring
theorem profileD_triangle {p h B C L: ℝ} (_hh: 0 ≤ h) (hu: h ≤ 1/12) :
    profileD 3 h B C (target p h L) = L • triangleM p h B C - triangleT p h B C:=
  profileD_target hu 3 slopeGreen3
theorem profileD_edge {p h L: ℝ} (_hh: 0 ≤ h) (hu: h ≤ 1/12) :
    profileD 2 h 0 0 (target p h L) = (L - 1) • edgeM p h:= by
  rw [profileD_target hu 2 slopeGreen2,sub_smul,one_smul]
  rfl
end MOtie
end
end
section
noncomputable section
namespace MOtie
open Finset
private def twoArray (A: Fin 6 → Fin 6 → ℝ) (i: Fin 40): ℝ:=
  if 16 ≤ i.val ∧ i.val < 32 then
    match i.val with
    | 16 => A 0 0
    | 17 => A 0 1
    | 18 => A 0 2
    | 19 => A 0 4
    | 20 => A 0 5
    | 21 => A 1 1
    | 22 => A 1 2
    | 23 => A 1 4
    | 24 => A 1 5
    | 25 => A 2 2
    | 26 => A 2 2
    | 27 => A 2 4
    | 28 => A 2 5
    | 29 => A 4 4
    | 30 => A 4 5
    | 31 => A 5 5
    | _ => 0
  else 0
private theorem twoArray_order (A: Fin 6 → Fin 6 → ℝ): orderTwo (twoArray A):= by
  intro i hi
  exact if_neg (by omega: ¬(16 ≤ i.val ∧ i.val < 32))
private theorem twoArray_get (A: Fin 6 → Fin 6 → ℝ)
    (hs: ∀ i j, A i j = A j i) (he: ∀ j, A 2 j = A 3 j)
    (i j: Fin 6): stamp (twoArray A) 2 i j = A i j:= by
  have he' (i: Fin 6): A i 2 = A i 3:=
    (hs i 2).trans ((he i).trans (hs 3 i))
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · rfl
  · change A 0 2 = A 0 3
    rw [← he']
  · rfl
  · rfl
  · change A 0 1 = A 1 0
    exact hs _ _
  · rfl
  · rfl
  · change A 1 2 = A 1 3
    rw [← he']
  · rfl
  · rfl
  · change A 0 2 = A 2 0
    exact hs _ _
  · change A 1 2 = A 2 1
    exact hs _ _
  · rfl
  · change A 2 2 = A 2 3
    rw [← he']
  · rfl
  · rfl
  · change A 0 2 = A 3 0
    rw [← he]
    exact hs _ _
  · change A 1 2 = A 3 1
    rw [← he]
    exact hs _ _
  · change A 2 2 = A 3 2
    rw [← he]
  · change A 2 2 = A 3 3
    rw [← he, ← he']
  · change A 2 4 = A 3 4
    rw [← he]
  · change A 2 5 = A 3 5
    rw [← he]
  · change A 0 4 = A 4 0
    exact hs _ _
  · change A 1 4 = A 4 1
    exact hs _ _
  · change A 2 4 = A 4 2
    exact hs _ _
  · change A 2 4 = A 4 3
    rw [← he']
    exact hs _ _
  · rfl
  · rfl
  · change A 0 5 = A 5 0
    exact hs _ _
  · change A 1 5 = A 5 1
    exact hs _ _
  · change A 2 5 = A 5 2
    exact hs _ _
  · change A 2 5 = A 5 3
    rw [← he']
    exact hs _ _
  · change A 4 5 = A 5 4
    exact hs _ _
  · rfl
theorem two_correction {y z l: Line 6}
    (horth: ∑ i, z i * l i = 0) (hsym: l 2 = l 3)
    (hd: 0 < ∑ i, y i * l i) :
    ∃ X: Line 40, orderTwo X ∧ act X 2 y = l ∧ act X 2 z = 0 ∧
      ∀ i j, stamp X 2 i j = l i * l j / (∑ k, y k * l k):= by
  let d:= ∑ i, y i * l i
  let A (i j: Fin 6):= l i * l j / d
  have ha:= twoArray_get A (by intro i j; unfold A; rw [mul_comm])
    (by intro i; unfold A; rw [hsym])
  have eval (v: Line 6) (i: Fin 6) :
      act (twoArray A) 2 v i = l i * (∑ j, v j * l j) / d:= by
    unfold act
    rw [mul_sum, sum_div]
    refine sum_congr rfl ?_
    intro j _
    rw [ha]
    unfold A
    ring
  refine ⟨twoArray A,twoArray_order A,?_,?_,ha⟩
  · funext i
    rw [eval]
    exact mul_div_cancel_right₀ (l i) hd.ne'
  · funext i
    rw [eval,horth,mul_zero,zero_div]
    rfl
private theorem two_interpolate {y z l: Line 6}
    (hind: y 0 * z 1 - y 1 * z 0 ≠ 0)
    (horth: ∑ i, z i * l i = 0) (hsym: l 2 = l 3) :
    ∃ X: Line 40, orderTwo X ∧ act X 2 y = l ∧ act X 2 z = 0:= by
  let d:= y 0 * z 1 - y 1 * z 0
  let b (i: Fin 6):= if i = 0 then z 1/d else if i = 1 then -z 0/d else 0
  have hb: b 2 = b 3:= by simp [b]
  have hd: d ≠ 0:= hind
  have by' : ∑ i, y i * b i = 1:= by
    simp [Fin.sum_univ_succ,b]
    field_simp
    unfold d
    ring
  have bz: ∑ i, z i * b i = 0:= by
    simp [Fin.sum_univ_succ,b]
    ring
  let c:= ∑ i, y i * l i
  let A (i j: Fin 6):= l i * b j + b i * l j - c * b i * b j
  have ha:= twoArray_get A (by intro i j; unfold A; ring)
    (by intro i; unfold A; rw [hsym,hb])
  have eval (v: Line 6) (i: Fin 6) :
      act (twoArray A) 2 v i =
        l i * (∑ j, v j * b j) + b i * (∑ j, v j * l j)
          - c * b i * (∑ j, v j * b j):= by
    unfold act
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro j _
    rw [ha]
    unfold A
    ring
  refine ⟨twoArray A,twoArray_order A,?_,?_⟩
  · funext i
    rw [eval,by']
    unfold c
    ring
  · funext i
    rw [eval,bz,horth]
    simp
theorem two_surj {y z: Line 6} {J: Fin 3 → Line 6} {γ: ℝ}
    (hind: y 0 * z 1 - y 1 * z 0 ≠ 0)
    (hs: Function.Surjective (twoSystem γ z J)) :
    ∀ v: Line 3, ∃ X: Line 40, orderTwo X ∧ termD 2 γ y J X = v ∧ act X 2 z = 0:= by
  intro v
  let t: Line 6:= fun i => if h: i.val < 3 then v ⟨i.val,h⟩ else 0
  obtain ⟨l,hl⟩ := hs t
  have ho: ∑ i, z i * l i = 0:= congrFun hl 3
  have he: l 2 = l 3:= sub_eq_zero.mp (congrFun hl 4)
  obtain ⟨X,hX,hy,hz⟩ := two_interpolate hind ho he
  refine ⟨X,hX,?_,hz⟩
  funext k
  unfold termD
  rw [hy]
  exact (show twoLinear γ J l k = v k by
    simpa [twoSystem,t,k.isLt] using congrFun hl (⟨k.val,by omega⟩ : Fin 6))
end MOtie
end
end
section
noncomputable section
namespace MOtie
open Finset
theorem act_six (X: Line 40) (r: ℕ) (y: Line 6) (i: Fin 6) :
    act X r y i =
      stamp X r i 0*y 0 + stamp X r i 1*y 1 + stamp X r i 2*y 2 +
      stamp X r i 3*y 3 + stamp X r i 4*y 4 + stamp X r i 5*y 5:= by
  unfold act
  simp [Fin.sum_univ_succ]
  ring
theorem act_out (X: Line 40) (r: ℕ) (y: Line 6) (i: Fin 6)
    (hx: (r = 0 ∧ 3 ≤ i.val) ∨ (r = 1 ∧ 4 ≤ i.val)) :
    act X r y i = 0:= by
  apply sum_eq_zero
  intro j _
  have ht: ∀ (s: Fin 2) (a b: Fin 6),
      ((s.val = 0 ∧ 3 ≤ a.val) ∨ (s.val = 1 ∧ 4 ≤ a.val)) →
        classIndex s.val (min a.val b.val) (max a.val b.val) = 40:= by decide +kernel
  have hs: r < 2:= by omega
  simp [stamp,ht ⟨r,hs⟩ i j hx]
private def tw: Fin 6 ≃ Fin 6:= Equiv.swap 2 3
private def cyc: Fin 6 ≃ Fin 6:=
  (Equiv.swap 0 2).trans ((Equiv.swap 0 1).trans ((Equiv.swap 3 5).trans (Equiv.swap 3 4)))
private lemma equiv_act (X: Line 40) (r: ℕ) (y: Line 6)
    (e: Fin 6 ≃ Fin 6) (hy: ∀ i, y (e i) = y i)
    (hc: ∀ i j, classIndex r (min (e i).val (e j).val) (max (e i).val (e j).val) =
        classIndex r (min i.val j.val) (max i.val j.val)) (i: Fin 6) :
    act X r y (e i) = act X r y i:= by
  unfold act
  symm
  apply Fintype.sum_equiv e
  intro j
  simp [stamp,hc,hy]
theorem act_tw (X: Line 40) (y: Line 6) (hy: y 2 = y 3) :
    act X 2 y 3 = act X 2 y 2:= by
  have h (i: Fin 6): y (tw i) = y i:= by
    fin_cases i <;> first | rfl | exact hy | exact hy.symm
  exact equiv_act X 2 y tw h (by decide +kernel) 2
theorem act_trip (X: Line 40) (h B C: ℝ)
    (ha: act X 3 (markY 3 3 h B C) 0 = 0)
    (hb: act X 3 (markY 3 3 h B C) 3 = 0) :
    act X 3 (markY 3 3 h B C) = 0:= by
  let y:= markY 3 3 h B C
  have hy (i: Fin 6): y (cyc i) = y i:= by
    fin_cases i
    · rfl
    · rfl
    · rfl
    · change markY 3 3 h B C 5 = markY 3 3 h B C 3
      simp [markY,orbit,coordinate]; ring
    · change markY 3 3 h B C 3 = markY 3 3 h B C 4
      simp [markY,orbit,coordinate]; ring
    · rfl
  have u:= equiv_act X 3 y cyc hy (by decide +kernel)
  have h2: act X 3 y 2 = 0:= (u 0).trans ha
  have h1: act X 3 y 1 = 0:= (u 2).trans h2
  have h5: act X 3 y 5 = 0:= (u 3).trans hb
  have h4: act X 3 y 4 = 0:= (u 5).trans h5
  funext i
  fin_cases i
  · exact ha
  · exact h1
  · exact h2
  · exact hb
  · exact h4
  · exact h5
theorem edge_orbit (h: ℝ) (r: ℕ) (hr: r < 4) (i: Fin 6) :
    markY 2 r h 0 0 i =
      if i = 0 then (if r = 3 then 0 else 1) else 0:= by
  interval_cases r <;> fin_cases i <;> norm_num [markY,orbit,coordinate]
theorem edge_vanish (X: Line 40) (h: ℝ) (r: ℕ) (hr: r < 3)
    (a: act X r (markY 2 r h 0 0) = 0) (y: Line 6) :
    act X r y 0 = 0:= by
  apply sum_eq_zero
  intro j _
  have e: stamp X r j 0 = 0:= by
    simpa [act,edge_orbit h r (by omega),show r ≠ 3 by omega] using congrFun a j
  rw [stamp_symm,e,zero_mul]
theorem orderTwo_out {X: Line 40} (ho: orderTwo X) (r: ℕ)
    (hr: r < 4) (hne: r ≠ 2) (y: Line 6) :
    act X r y = 0:= by
  funext i
  apply sum_eq_zero
  intro j _
  have hrange: ∀ (s: Fin 4) (a b: Fin 6), s.val ≠ 2 →
      let m:= classIndex s.val (min a.val b.val) (max a.val b.val)
      m < 16 ∨ 32 ≤ m:= by decide +kernel
  unfold stamp
  dsimp only
  split
  · rw [ho _ (hrange ⟨r,hr⟩ i j hne),zero_mul]
  · rw [zero_mul]
theorem D_on_two {X: Line 40} (ho: orderTwo X)
    {s: ℕ} (hs: s = 2 ∨ s = 3) (h B C: ℝ) (h0: s = 2 → B = 0 ∧ C = 0) :
    profileD s h B C (gramMap h X) =
      twoLinear (gamma s 2 h) (markJ s 2 h B C) (act X 2 (markY s 2 h B C)):= by
  rw [profileD_gram hs h B C h0 X]
  rw [sum_eq_single_of_mem 2 (by decide: 2 ∈ range 4)]
  · rfl
  · intro r hr hr2
    funext k
    simp [termD,orderTwo_out ho r (mem_range.mp hr) hr2]
theorem D_on_zero {X: Line 40} {s: ℕ} (hs: s = 2 ∨ s = 3) (h B C: ℝ)
    (h0: s = 2 → B = 0 ∧ C = 0)
    (hz: ∀ r < 4, act X r (markY s r h B C) = 0) :
    profileD s h B C (gramMap h X) = 0:= by
  rw [profileD_gram hs h B C h0 X]
  apply sum_eq_zero
  intro r hr
  funext k
  simp [termD,hz r (mem_range.mp hr)]
end MOtie
end
end
section
noncomputable section
namespace MOtie
private theorem restore (X: Line 40) (y: ℕ → Line 6) (h2: y 2 2 = y 2 3)
    (hs: ∀ i: Fin 12, act X (labelT i.val).1 (y (labelT i.val).1) (labelT i.val).2 = 0) :
    ∀ r < 3, act X r (y r) = 0:= by
  intro r hr
  funext i
  interval_cases r <;> fin_cases i
  · exact hs 0
  · exact hs 1
  · exact hs 2
  · exact act_out X 0 (y 0) 3 (by decide)
  · exact act_out X 0 (y 0) 4 (by decide)
  · exact act_out X 0 (y 0) 5 (by decide)
  · exact hs 3
  · exact hs 4
  · exact hs 5
  · exact hs 6
  · exact act_out X 1 (y 1) 4 (by decide)
  · exact act_out X 1 (y 1) 5 (by decide)
  · exact hs 7
  · exact hs 8
  · exact hs 9
  · exact (act_tw X (y 2) h2).trans (hs 9)
  · exact hs 10
  · exact hs 11
theorem triangle_all {h B C: ℝ} {X: Line 40} (hz: triangleNull h B C X = 0) :
    ∀ r < 4, act X r (markY 3 r h B C) = 0:= by
  intro r hr
  rcases (show r = 3 ∨ r < 3 by omega) with h3 | h3
  · subst r
    exact act_trip X h B C (congrFun hz 12) (congrFun hz 13)
  · exact restore X (fun r => markY 3 r h B C) rfl
      (fun i => congrFun hz ⟨i.val,by omega⟩) r h3
theorem joint_all {h B C: ℝ} {X: Line 40} (hz: jointNull h B C X = 0) :
    (∀ r < 4, act X r (markY 2 r h 0 0) = 0) ∧
    (∀ r < 4, act X r (markY 3 r h B C) = 0):= by
  have edge: ∀ r < 3, act X r (markY 2 r h 0 0) = 0:= by
    apply restore X (fun r => markY 2 r h 0 0) rfl
    intro i
    have a:= congrFun hz ⟨i.val,by omega⟩
    change (if i.val < 12 then channel 2 h 0 0 (labelT i.val) X
      else channel 3 h B C (labelJoint (i.val-12)) X) = 0 at a
    rw [if_pos i.isLt] at a
    exact a
  constructor
  · intro r hr
    by_cases h3: r = 3
    · subst r
      funext i
      simp [act,edge_orbit h 3 (by decide)]
    · exact edge r (by omega)
  · apply triangle_all
    funext i
    fin_cases i
    · exact edge_vanish X h 0 (by decide) (edge 0 (by decide)) (markY 3 0 h B C)
    · exact congrFun hz 12
    · exact congrFun hz 13
    · exact edge_vanish X h 1 (by decide) (edge 1 (by decide)) (markY 3 1 h B C)
    · exact congrFun hz 14
    · exact congrFun hz 15
    · exact congrFun hz 16
    · exact edge_vanish X h 2 (by decide) (edge 2 (by decide)) (markY 3 2 h B C)
    · exact congrFun hz 17
    · exact congrFun hz 18
    · exact congrFun hz 19
    · exact congrFun hz 20
    · exact congrFun hz 21
    · exact congrFun hz 22
theorem stack_zero {a b: ℕ} {U: Line 40 →ₗ[ℝ] Line a} {V: Line 40 →ₗ[ℝ] Line b}
    {X: Line 40} (h₁: U X = 0) (h₂: V X = 0): tieStack U V X = 0:= by
  funext i
  change (if g: i.val < a then U X ⟨i.val,g⟩ else V X ⟨i.val-a,by omega⟩) = 0
  rw [h₁,h₂]
  split <;> rfl
end MOtie
end
end
section
noncomputable section
namespace MOtie
open Finset
private theorem act_sub_local (X W: Line 40) (r: ℕ) (y: Line 6) :
    act (X-W) r y = act X r y - act W r y:= by
  funext i
  simp only [Pi.sub_apply,act,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold stamp
  dsimp only
  split <;> simp [sub_mul]
theorem two_single {y l: Line 6} (hy: y 0 ≠ 0) (hl: l 2 = l 3) :
    ∃ X: Line 40, orderTwo X ∧ act X 2 y = l:= by
  let d:= ∑ i, y i * l i
  let b: Line 6:= Pi.single 0 ((1+|d|)/y 0)
  have hb: b 2 = b 3:= by simp [b,Pi.single_apply]
  have he: ∑ i, y i * b i = 1+|d| := by
    simp [b,Pi.single_apply,mul_div_cancel₀ _ hy]
  have h1: 0 < ∑ i, y i * b i:= by rw [he]; positivity
  have h2: 0 < ∑ i, y i * (l+b) i:= by
    simp only [Pi.add_apply,mul_add,sum_add_distrib,he]
    change 0 < d + (1+|d|)
    linarith only [neg_le_abs d]
  have h3: (l+b) 2 = (l+b) 3:= by simp only [Pi.add_apply,hl,hb]
  obtain ⟨X,hX,hx,_,_⟩ := two_correction (z:=0) (by simp) h3 h2
  obtain ⟨Y,hY,hy',_,_⟩ := two_correction (z:=0) (by simp) hb h1
  refine ⟨X-Y,fun i hi => ?_,?_⟩
  · simp only [Pi.sub_apply,hX i hi,hY i hi,sub_zero]
  · rw [act_sub_local,hx,hy',add_sub_cancel_right]
def joint (h B C: ℝ): Line 23 →ₗ[ℝ] Line 6 where
  toFun x i:= if u: i.val < 3 then profileD 2 h 0 0 x ⟨i,u⟩
    else profileD 3 h B C x ⟨i.val-3,by omega⟩
  map_add' x y:= by
    funext i
    simp only [map_add,Pi.add_apply]
    split <;> rfl
  map_smul' r x:= by
    funext i
    simp only [map_smul,RingHom.id_apply,Pi.smul_apply]
    split <;> rfl
theorem joint_zero {x: Line 23} {h B C: ℝ}
    (a: profileD 2 h 0 0 x = 0) (b: profileD 3 h B C x = 0) :
    joint h B C x = 0:= by
  ext i
  change (if u: i.val < 3 then profileD 2 h 0 0 x ⟨i,u⟩
    else profileD 3 h B C x ⟨i.val-3,by omega⟩) = 0
  rw [a,b]
  split <;> rfl
theorem joint_surjective {h B C: ℝ}
    (hind: markY 2 2 h 0 0 0 * markY 3 2 h B C 1 -
            markY 2 2 h 0 0 1 * markY 3 2 h B C 0 ≠ 0)
    (he: Function.Surjective
      (twoSystem (gamma 2 2 h) (markY 3 2 h B C) (markJ 2 2 h 0 0)))
    (ht: Function.Surjective
      (twoSystem (gamma 3 2 h) (markY 2 2 h 0 0) (markJ 3 2 h B C))) :
    Function.Surjective (joint h B C):= by
  intro v
  let a: Line 3:= fun i => v ⟨i.val,by omega⟩
  let b: Line 3:= fun i => v ⟨i.val+3,by omega⟩
  obtain ⟨E,hE,e1,e2⟩ := two_surj hind he a
  have hind' : markY 3 2 h B C 0 * markY 2 2 h 0 0 1 -
      markY 3 2 h B C 1 * markY 2 2 h 0 0 0 ≠ 0:= by
    intro heq
    apply hind
    linarith only [heq]
  obtain ⟨T,hT,t2,t1⟩ := two_surj hind' ht b
  have H1:= D_on_two hE (Or.inl rfl) h 0 0 (by simp)
  have H2:= D_on_two hE (Or.inr rfl) h B C (by simp)
  have H3:= D_on_two hT (Or.inl rfl) h 0 0 (by simp)
  have H4:= D_on_two hT (Or.inr rfl) h B C (by simp)
  have H5: profileD 2 h 0 0 (gramMap h E) = a:= H1.trans e1
  have H6: profileD 3 h B C (gramMap h T) = b:= H4.trans t2
  rw [e2] at H2
  rw [t1] at H3
  have zero (r: ℝ) (J: Fin 3 → Line 6): twoLinear r J 0 = 0:= by
    funext i
    simp [twoLinear]
  rw [zero] at H2 H3
  refine ⟨gramMap h E + gramMap h T,?_⟩
  funext i
  change (if u: i.val < 3 then profileD 2 h 0 0 (gramMap h E + gramMap h T) ⟨i,u⟩
    else profileD 3 h B C (gramMap h E + gramMap h T) ⟨i.val-3,by omega⟩) = _
  rw [map_add,map_add,H5,H6,H2,H3,add_zero,zero_add]
  split
  · rfl
  · apply congrArg v
    exact Fin.ext (by simp; omega)
theorem mono_surjective {h B C: ℝ} (hy: markY 3 2 h B C 0 ≠ 0)
    (hs: ∀ v: Line 3, ∃ l: Line 6, l 2 = l 3 ∧
      twoLinear (gamma 3 2 h) (markJ 3 2 h B C) l = v) :
    Function.Surjective (profileD 3 h B C):= by
  intro v
  obtain ⟨l,hl,he⟩ := hs v
  obtain ⟨X,hX,hx⟩ := two_single hy hl
  refine ⟨gramMap h X,?_⟩
  rw [D_on_two hX (Or.inr rfl) h B C (by simp),hx,he]
end MOtie
end
end
section
noncomputable section
namespace MOtie
private def scaleJ (h: ℝ):= 2*(h+1)*(3*h-1)*(4*h-1)
private def liftJ (h x y z: ℝ) (i: Fin 6):=
  if i.val = 0 then 0
  else if i.val = 1 then
    -(h-1)*(3*h-1)*(4*h-1)*x-(2*h-1)*(3*h-1)*y-(3*h-1)*z
  else if i.val = 4 then
    -4*h^2*(h-1)*(4*h-1)*x-2*h*(4*h^2-3*h+1)*y+(4*h^2-3*h+1)*z
  else if i.val = 5 then
    h*(2*h^2-h+1)*(4*h-1)*x+4*h^2*(h-1)*y-2*h*(h-1)*z
  else (2*h*(3*h-1)*(4*h-1)*x+(2*h-1)*(3*h-1)*y+(3*h-1)*z)/2
set_option maxHeartbeats 2000000 in
private theorem inverseJ (h B C x y z: ℝ) (k: Fin 3) :
    ∑ i, markJ 3 2 h B C k i * liftJ h x y z i =
      scaleJ h * (if k.val=0 then 2*x+B*y+C*z else if k.val=1 then y else z):= by
  fin_cases k <;>
    norm_num [markJ,orbit,coordinate,liftJ,scaleJ,Fin.sum_univ_succ] <;> ring
theorem triangle_direction {h B C: ℝ} (hh: 0 ≤ h) (hu: h ≤ 1/12) (v: Line 3) :
    ∃ l: Line 6, l 2 = l 3 ∧ twoLinear (gamma 3 2 h) (markJ 3 2 h B C) l = v:= by
  have hs: scaleJ h ≠ 0:= by
    unfold scaleJ
    have h1: h+1 ≠ 0:= by linarith
    have h2: 3*h-1 ≠ 0:= by linarith
    have h3: 4*h-1 ≠ 0:= by linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h1) h2) h3
  have hg: gamma 3 2 h ≠ 0:= by
    have h1: 1-h ≠ 0:= by linarith
    have h2: 1-2*h ≠ 0:= by linarith
    have e: gamma 3 2 h = 6*(1-h)*(1-2*h):= by
      norm_num [gamma,Nat.descFactorial,Finset.prod_range_succ]
      ring
    rw [e]
    exact mul_ne_zero (mul_ne_zero (by norm_num) h1) h2
  let g:= gamma 3 2 h
  let x:= (v 0 - B * v 1 - C * v 2)/2
  refine ⟨fun i => liftJ h x (v 1) (v 2) i / (2*g*scaleJ h),rfl,?_⟩
  funext k
  have hv: (if k.val=0 then 2*x+B*v 1+C*v 2 else if k.val=1 then v 1 else v 2) = v k:= by
    fin_cases k <;> first | rfl | (norm_num [x]; ring)
  unfold twoLinear
  simp only [← mul_div_assoc,← Finset.sum_div]
  rw [inverseJ,hv]
  unfold g
  field_simp
end MOtie
end
end
section
noncomputable section
namespace MOtie
theorem joint_solution {h B C: ℝ}
    (hy: markY 3 2 h B C 1 ≠ 0)
    (he: Function.Surjective
      (twoSystem (gamma 2 2 h) (markY 3 2 h B C) (markJ 2 2 h 0 0)))
    (ht: Function.Surjective
      (twoSystem (gamma 3 2 h) (markY 2 2 h 0 0) (markJ 3 2 h B C)))
    (hi: Function.Injective (jointMap h B C)) (v: Line 23)
    (hv₁: profileD 2 h 0 0 v = 0) (hv₂: profileD 3 h B C v = 0) :
    ∃ X: Line 40, gramMap h X = v ∧ jointNull h B C X = 0 ∧
      (∀ r < 4, act X r (markY 2 r h 0 0) = 0) ∧
      ∀ r < 4, act X r (markY 3 r h B C) = 0:= by
  have ho:= joint_surjective (by simpa [edge_orbit h 2 (by decide)] using hy) he ht
  have zero (X: Line 40) (hz: jointNull h B C X = 0) :
      joint h B C (gramMap h X) = 0:= by
    obtain ⟨he',ht'⟩ := joint_all hz
    exact joint_zero (D_on_zero (Or.inl rfl) h 0 0 (by simp) he')
      (D_on_zero (Or.inr rfl) h B C (by simp) ht')
  obtain ⟨X,hG,hC,_⟩ := rank_solution (gramMap h) (jointNull h B C) (joint h B C)
    (0: Line 40 →ₗ[ℝ] Line 0) (by decide) (by decide) ho zero
    (fun x hx hz _ => hi (by rw [map_zero]; exact stack_zero hx hz))
    v (joint_zero hv₁ hv₂) 0
  exact ⟨X,hG,hC,joint_all hC⟩
theorem upper_solution {h B C: ℝ} (hh: 0 ≤ h) (hu: h ≤ 1/12)
    (hy: markY 3 2 h B C 0 ≠ 0) (F: Line 40 →ₗ[ℝ] Line 6)
    (hi: Function.Injective (upperMap h B C F)) (v: Line 23)
    (hv: profileD 3 h B C v = 0) (w: Line 6) :
    ∃ X: Line 40, gramMap h X = v ∧ triangleNull h B C X = 0 ∧ F X = w ∧
      ∀ r < 4, act X r (markY 3 r h B C) = 0:= by
  have ho:= mono_surjective hy (triangle_direction hh hu)
  obtain ⟨X,hG,hC,hF⟩ := rank_solution (gramMap h) (triangleNull h B C) (profileD 3 h B C)
    F (by decide) (by decide) ho
    (fun _ hz => D_on_zero (Or.inr rfl) h B C (by simp) (triangle_all hz))
    (fun x hx hz hf => hi (by rw [map_zero]; exact stack_zero hx (stack_zero hz hf)))
    v hv w
  exact ⟨X,hG,hC,hF,triangle_all hC⟩
end MOtie
end
end
section
noncomputable section
namespace MOtie
open Finset MOthree.Mark
private theorem two_positive {Q: Line 40} {l: Line 6} {d: ℝ}
    (ho: orderTwo Q) (hd: 0 < d) (hq: ∀ i j, stamp Q 2 i j = l i * l j / d) :
    ∀ r < 5, Positive (stamp Q r):= by
  intro r hr x
  by_cases he: r = 2
  · subst r
    have e: (∑ i, ∑ j, stamp Q 2 i j * x i * x j) = (∑ i, l i * x i)^2 / d:= by
      rw [sq,sum_mul_sum,sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [hq]
      ring
    rw [e]
    exact div_nonneg (sq_nonneg _) hd.le
  · have hq0 (i j: Fin 6): stamp Q r i j = 0:= by
      have hrange: ∀ (s: Fin 5) (a b: Fin 6), s.val ≠ 2 →
          let m:= classIndex s.val (min a.val b.val) (max a.val b.val)
          m < 16 ∨ 32 ≤ m:= by decide +kernel
      unfold stamp
      dsimp only
      split
      · exact ho _ (hrange ⟨r,hr⟩ i j he)
      · rfl
    simp [hq0]
theorem lifted_correction {s t: ℕ} {h b c B C a: ℝ} {l: Line 6} {v: Line 3}
    (hs: s = 2 ∨ s = 3) (hs₀: s = 2 → b = 0 ∧ c = 0)
    (ht: t = 2 ∨ t = 3) (ht₀: t = 2 → B = 0 ∧ C = 0)
    (he: twoSystem (gamma s 2 h) (markY t 2 h B C) (markJ s 2 h b c) l =
      fun i => if g: i.val < 3 then v ⟨i.val,g⟩ else if i.val = 5 then a else 0)
    (hd: 0 < ∑ i, markY s 2 h b c i * l i) :
    ∃ Q: Line 40, profileD s h b c (gramMap h Q) = v ∧
      profileD t h B C (gramMap h Q) = 0 ∧ orderTwo Q ∧
      (∀ i j, stamp Q 2 i j = l i * l j / (∑ k, markY s 2 h b c k * l k)) ∧
      ∀ r < 5, Positive (stamp Q r):= by
  have orth: ∑ i, markY t 2 h B C i * l i = 0:= congrFun he 3
  have symm: l 2 = l 3:= sub_eq_zero.mp (congrFun he 4)
  obtain ⟨Q,ho,ha,hz,hq⟩ := two_correction orth symm hd
  refine ⟨Q,?_,?_,ho,hq,two_positive ho hd hq⟩
  · rw [D_on_two ho hs h b c hs₀,ha]
    funext k
    simpa [twoSystem,k.isLt] using congrFun he (⟨k.val,by omega⟩ : Fin 6)
  · rw [D_on_two ho ht h B C ht₀,hz]
    funext i
    simp [twoLinear]
end MOtie
end
end
section
noncomputable section
namespace MOtie
open Finset MOthree.Mark
def first (up: Bool) (r: ℕ): ℕ:= if r ≥ 4 then 0 else if up || r == 3 then 1 else 2
def shape: ℕ → ℕ
  | 0 => 3
  | 1 => 4
  | 2 => 6
  | 3 => 6
  | _ => 3
def trimmed (up: Bool) (r: ℕ) (w: Line 40) (i j: Fin 6): ℝ:=
  if i.val < first up r ∨ j.val < first up r ∨ shape r ≤ i.val ∨ shape r ≤ j.val then
    (if i = j then 1 else 0)
  else stamp w r i j
private def quadratic (A: Block) (x: Line 6): ℝ:=
  ∑ i, ∑ j, A i j * x i * x j
private theorem quadratic_move {w: Line 40} {r: ℕ} {y: Line 6} (h: act w r y = 0)
    (x: Line 6) (a: ℝ) :
    quadratic (stamp w r) (x - a • y) = quadratic (stamp w r) x:= by
  have u (z: Line 6) :
      (∑ i, ∑ j, stamp w r i j * z i * y j) = 0:= by
    apply sum_eq_zero
    intro i _
    have hz:= congrFun h i
    calc
      _ = z i * act w r y i:= by
        rw [act,mul_sum]
        exact sum_congr rfl fun j _ => by ring
      _ = 0:= by rw [hz]; simp
  have v: (∑ i, ∑ j, stamp w r i j * y i * x j) = 0:= by
    rw [sum_comm,← u x]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [stamp_symm w r j i]
    ring
  calc
    _ = quadratic (stamp w r) x -
        a * (∑ i, ∑ j, stamp w r i j * (x - a • y) i * y j) -
        a * (∑ i, ∑ j, stamp w r i j * y i * x j):= by
      simp only [quadratic,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    _ = _:= by rw [u,v]; simp
private theorem tail_stamp (w: Line 40) (r: ℕ) (hr: r < 5) (i j: Fin 6)
    (ha: shape r ≤ i.val ∨ shape r ≤ j.val): stamp w r i j = 0:= by
  have ht: ∀ (s: Fin 5) (a b: Fin 6), (shape s.val ≤ a.val ∨ shape s.val ≤ b.val) →
      classIndex s.val (min a.val b.val) (max a.val b.val) = 40:= by decide +kernel
  simp [stamp,ht ⟨r,hr⟩ i j ha]
private theorem trimmed_test {up: Bool} {w: Line 40} {r: ℕ} (hr: r < 5)
    (hp: Positive (trimmed up r w)) (x: Line 6) (hx: ∀ i: Fin 6, i.val < first up r → x i = 0) :
    0 ≤ quadratic (stamp w r) x:= by
  let z: Line 6:= fun i => if shape r ≤ i.val then 0 else x i
  refine (hp z).trans_eq ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi: shape r ≤ i.val
  · simp [tail_stamp w r hr i j (Or.inl hi),z,hi]
  by_cases hj: shape r ≤ j.val
  · simp [tail_stamp w r hr i j (Or.inr hj),z,hj]
  by_cases ha: i.val < first up r
  · simp [z,hx i ha]
  by_cases hb: j.val < first up r
  · simp [z,hx j hb]
  simp [z,hi,hj,ha,hb,trimmed]
theorem untrim (up: Bool) {h B C: ℝ} {w: Line 40}
    (hT: ∀ r < 4, act w r (markY 3 r h B C) = 0)
    (ht: ∀ r < 4, markY 3 r h B C 0 ≠ 0)
    (hE: up = false → ∀ r < 4, act w r (markY 2 r h 0 0) = 0)
    (he: up = false → ∀ r < 3, markY 3 r h B C 1 ≠ 0)
    (hp: ∀ r < 5, Positive (trimmed up r w)): ∀ r < 5, Positive (stamp w r):= by
  intro r hr x
  change 0 ≤ quadratic (stamp w r) x
  by_cases h4: 4 ≤ r
  · apply trimmed_test hr (hp r hr)
    simp [first,h4]
  have h3: r < 4:= by omega
  let y:= markY 3 r h B C
  by_cases hu: up = true ∨ r = 3
  · rw [← quadratic_move (hT r h3) x (x 0/y 0)]
    apply trimmed_test hr (hp r hr)
    intro i hi
    have hu' : (up || r == 3) = true:= by simpa using hu
    have hi' : i.val < 1:= by simpa [first,h4,hu'] using hi
    have hi0: i = 0:= Fin.ext (by simp; omega)
    subst i
    change x 0 - (x 0/y 0)*y 0 = 0
    rw [div_mul_cancel₀ _ (ht r h3),sub_self]
  · have hup: up = false:= Bool.eq_false_iff.mpr (fun e => hu (Or.inl e))
    have hr' : r < 3:= by omega
    let z:= x - (x 1/y 1) • y
    have hz: z 1 = 0:= by
      change x 1 - (x 1/y 1)*y 1 = 0
      rw [div_mul_cancel₀ _ (he hup r hr'),sub_self]
    rw [← quadratic_move (hT r h3) x (x 1/y 1)]
    change 0 ≤ quadratic (stamp w r) z
    rw [← quadratic_move (hE hup r h3) z (z 0)]
    apply trimmed_test hr (hp r hr)
    intro i hi
    have hi' : i.val < 2:= by simpa [first,h4,hup,show r ≠ 3 by omega] using hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      simp [edge_orbit h r h3,show r ≠ 3 by omega,hz]
end MOtie
end
end
section
noncomputable section
namespace MOtie
open MOthree.Mark Finset
variable {m n r: ℕ}
lemma K_map (h: ℝ) (f: Fin m ↪ Fin n) (s t: Slot r m) :
    K h (f ∘ s) (f ∘ t) = K h s t:= by
  have eq: equalSlots (f ∘ s) (f ∘ t) = equalSlots s t:= by
    ext i; simp [equalSlots]
  have sep: separated (f ∘ s) (f ∘ t) ↔ separated s t:= by
    simp [separated]
  by_cases hs: separated s t
  · simp only [K,eq,if_pos hs,if_pos (sep.mpr hs)]
  · simp only [K,if_neg hs,if_neg (mt sep.mp hs)]
lemma difference_map (p h L: ℝ) (X: Fin 40 → ℝ)
    (f: Fin m ↪ Fin n) (a b c d: Edge m) :
    difference p h L (stamp X) (a.map f) (b.map f) (c.map f) (d.map f) =
      difference p h L (stamp X) a b c d:= by
  have hi (i: ℕ): Function.Injective (fun s: Slot i m => f ∘ s):= by
    intro s t e
    exact funext (fun j => f.injective (congrFun e j))
  simp only [difference,kernel4,← map_union,card_map,slots_inj,sum_image (hi _).injOn,K_map,role_inj]
def shapeOf (a b c d: Edge n): Config:=
  (((a∪b)∪(c∪d)).card,(a∪b).card,(c∪d).card,(a∪c).card,
    (b∪d).card,(a∪d).card,(b∪c).card)
def dataOf (a b c d: Edge n): Sparse:=
  packedOne a b c d ++ packedOne a c b d ++ packedOne a d b c
def checkSample (i: ℕ) (a b c d: Edge n): Prop:=
  shapeOf a b c d = counts i ∧ packedEqual (dataOf a b c d) (rows i)
noncomputable instance (i: ℕ) (a b c d: Edge n): Decidable (checkSample i a b c d):= by
  unfold checkSample
  infer_instance
def fits4 (p h L: ℝ) (X: Fin 40 → ℝ) (a b c d: Edge n):=
  difference p h L (stamp X) a b c d + difference p h L (stamp X) a c b d +
    difference p h L (stamp X) a d b c = 0
lemma fitSample (p h L: ℝ) (X: Fin 40 → ℝ)
    (he: gramMap h X = target p h L)
    (f: Fin m ↪ Fin n) (i: Fin 23) (a b c d: Edge m)
    (hc: checkSample i.val a b c d) :
    fits4 p h L X (a.map f) (b.map f) (c.map f) (d.map f):= by
  have hz: lin (exponent h X) (dataOf a b c d) = targetAt p h L (shapeOf a b c d):= by
    rw [hc.2.lin_eq,hc.1,← gramMap_eval,he]
    rfl
  simp only [dataOf,lin_add,packedOne_eval,shapeOf,targetAt] at hz
  have hc1: (a∪c)∪(b∪d) = (a∪b)∪(c∪d):= by ac_rfl
  have hc2: (a∪d)∪(b∪c) = (a∪b)∪(c∪d):= by ac_rfl
  simp only [fits4,difference_map]
  simp only [difference,hc1,hc2]
  linarith only [hz]
end MOtie
end
end
section
noncomputable section
namespace MOtie
open MOthree.Mark
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data0: checkSample 0 ({0,1}: Edge 2) ({0,1}: Edge 2) ({0,1}: Edge 2) ({0,1}: Edge 2):= by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data1: checkSample 1 ({0,1}: Edge 3) ({0,1}: Edge 3) ({0,1}: Edge 3) ({0,2}: Edge 3):= by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data2: checkSample 2 ({0,1}: Edge 4) ({0,1}: Edge 4) ({0,1}: Edge 4) ({2,3}: Edge 4):= by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data3: checkSample 3 ({0,1}: Edge 3) ({0,1}: Edge 3) ({0,2}: Edge 3) ({0,2}: Edge 3):= by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data4: checkSample 4 ({0,1}: Edge 4) ({0,1}: Edge 4) ({0,2}: Edge 4) ({0,3}: Edge 4):= by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data5: checkSample 5 ({0,1}: Edge 3) ({0,1}: Edge 3) ({0,2}: Edge 3) ({1,2}: Edge 3):= by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data6: checkSample 6 ({0,1}: Edge 4) ({0,1}: Edge 4) ({0,2}: Edge 4) ({1,3}: Edge 4):= by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data7: checkSample 7 ({0,1}: Edge 4) ({0,1}: Edge 4) ({0,2}: Edge 4) ({2,3}: Edge 4):= by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data8: checkSample 8 ({0,1}: Edge 5) ({0,1}: Edge 5) ({0,2}: Edge 5) ({3,4}: Edge 5):= by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data9: checkSample 9 ({0,1}: Edge 4) ({0,1}: Edge 4) ({2,3}: Edge 4) ({2,3}: Edge 4):= by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data10: checkSample 10 ({0,1}: Edge 5) ({0,1}: Edge 5) ({2,3}: Edge 5) ({2,4}: Edge 5):= by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data11: checkSample 11 ({0,1}: Edge 6) ({0,1}: Edge 6) ({2,3}: Edge 6) ({4,5}: Edge 6):= by decide +kernel
end MOtie
end
end
section
noncomputable section
namespace MOtie
open MOthree.Mark
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data12: checkSample 12 ({0,1}: Edge 5) ({0,2}: Edge 5) ({0,3}: Edge 5) ({0,4}: Edge 5):= by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data13: checkSample 13 ({0,1}: Edge 4) ({0,2}: Edge 4) ({0,3}: Edge 4) ({1,2}: Edge 4):= by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data14: checkSample 14 ({0,1}: Edge 5) ({0,2}: Edge 5) ({0,3}: Edge 5) ({1,4}: Edge 5):= by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data15: checkSample 15 ({0,1}: Edge 6) ({0,2}: Edge 6) ({0,3}: Edge 6) ({4,5}: Edge 6):= by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data16: checkSample 16 ({0,1}: Edge 5) ({0,2}: Edge 5) ({1,2}: Edge 5) ({3,4}: Edge 5):= by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data17: checkSample 17 ({0,1}: Edge 4) ({0,2}: Edge 4) ({1,3}: Edge 4) ({2,3}: Edge 4):= by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data18: checkSample 18 ({0,1}: Edge 5) ({0,2}: Edge 5) ({1,3}: Edge 5) ({2,4}: Edge 5):= by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data19: checkSample 19 ({0,1}: Edge 6) ({0,2}: Edge 6) ({1,3}: Edge 6) ({4,5}: Edge 6):= by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data20: checkSample 20 ({0,1}: Edge 6) ({0,2}: Edge 6) ({3,4}: Edge 6) ({3,5}: Edge 6):= by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data21: checkSample 21 ({0,1}: Edge 7) ({0,2}: Edge 7) ({3,4}: Edge 7) ({5,6}: Edge 7):= by decide +kernel
end MOtie
end
end
section
noncomputable section
namespace MOtie
open MOthree.Mark
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data22: checkSample 22 ({0,1}: Edge 8) ({2,3}: Edge 8) ({4,5}: Edge 8) ({6,7}: Edge 8):= by decide +kernel
end MOtie
end
end
section
noncomputable section
namespace MOtie
open MOthree.Mark Finset
variable {n r: ℕ}
lemma K_swap (h: ℝ) (s t: Slot r n): K h s t = K h t s:= by
  have sep: separated s t ↔ separated t s:= by
    unfold separated
    simp only [fun i => pair_comm (s i) (t i)]
  have eq: equalSlots s t = equalSlots t s:= by
    ext i; simp [equalSlots,eq_comm]
  by_cases hs: separated s t
  · simp only [K,eq,if_pos hs,if_pos (sep.mp hs)]
  · simp only [K,if_neg hs,if_neg (mt sep.mpr hs)]
lemma kernel4_swap (h: ℝ) (x: Fin 40 → ℝ) (a b c d: Edge n) :
    kernel4 h (stamp x) c d a b = kernel4 h (stamp x) a b c d:= by
  unfold kernel4
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl (fun s _ => sum_congr rfl (fun t _ => ?_))
  rw [K_swap h t s,stamp_symm x i (role c d t)]
lemma diffAB (p h L: ℝ) (x: Fin 40 → ℝ) (a b c d: Edge n) :
    difference p h L (stamp x) b a c d = difference p h L (stamp x) a b c d:= by
  simp only [difference,kernel4,role_comm b a,union_comm b a]
lemma diffCD (p h L: ℝ) (x: Fin 40 → ℝ) (a b c d: Edge n) :
    difference p h L (stamp x) a b d c = difference p h L (stamp x) a b c d:= by
  simp only [difference,kernel4,role_comm d c,union_comm d c]
lemma diffSwap (p h L: ℝ) (x: Fin 40 → ℝ) (a b c d: Edge n) :
    difference p h L (stamp x) c d a b = difference p h L (stamp x) a b c d:= by
  simp only [difference,kernel4_swap h x a b c d,union_comm (c∪d) (a∪b)]
  ring
lemma permAB (p h L: ℝ) (x: Fin 40 → ℝ) (a b c d: Edge n) :
    fits4 p h L x a b c d → fits4 p h L x b a c d:= by
  unfold fits4
  rw [diffAB _ _ _ _ a b c d,diffSwap _ _ _ _ a d b c,diffSwap _ _ _ _ a c b d]
  intro e
  linarith only [e]
lemma permBC (p h L: ℝ) (x: Fin 40 → ℝ) (a b c d: Edge n) :
    fits4 p h L x a b c d → fits4 p h L x a c b d:= by
  unfold fits4
  rw [diffCD _ _ _ _ a d b c]
  intro e
  linarith only [e]
lemma permCD (p h L: ℝ) (x: Fin 40 → ℝ) (a b c d: Edge n) :
    fits4 p h L x a b c d → fits4 p h L x a b d c:= by
  unfold fits4
  rw [diffCD _ _ _ _ a b c d]
  intro e
  linarith only [e]
def label2 {n: ℕ} (x0 x1: Fin n) (h01:x0 ≠ x1): Fin 2 ↪ Fin n where
  toFun:= ![x0,x1]
  inj' := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | (simp at e; grind)
def label3 {n: ℕ} (x0 x1 x2: Fin n) (h01:x0 ≠ x1) (h02:x0 ≠ x2) (h12:x1 ≠ x2): Fin 3 ↪ Fin n where
  toFun:= ![x0,x1,x2]
  inj' := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | (simp at e; grind)
def label4 {n: ℕ} (x0 x1 x2 x3: Fin n) (h01:x0 ≠ x1) (h02:x0 ≠ x2) (h03:x0 ≠ x3) (h12:x1 ≠ x2) (h13:x1 ≠ x3) (h23:x2 ≠ x3): Fin 4 ↪ Fin n where
  toFun:= ![x0,x1,x2,x3]
  inj' := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | (simp at e; grind)
def label5 {n: ℕ} (x0 x1 x2 x3 x4: Fin n) (h01:x0 ≠ x1) (h02:x0 ≠ x2) (h03:x0 ≠ x3) (h04:x0 ≠ x4) (h12:x1 ≠ x2) (h13:x1 ≠ x3) (h14:x1 ≠ x4) (h23:x2 ≠ x3) (h24:x2 ≠ x4) (h34:x3 ≠ x4): Fin 5 ↪ Fin n where
  toFun:= ![x0,x1,x2,x3,x4]
  inj' := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | (simp at e; grind)
def label6 {n: ℕ} (x0 x1 x2 x3 x4 x5: Fin n) (h01:x0 ≠ x1) (h02:x0 ≠ x2) (h03:x0 ≠ x3) (h04:x0 ≠ x4) (h05:x0 ≠ x5) (h12:x1 ≠ x2) (h13:x1 ≠ x3) (h14:x1 ≠ x4) (h15:x1 ≠ x5) (h23:x2 ≠ x3) (h24:x2 ≠ x4) (h25:x2 ≠ x5) (h34:x3 ≠ x4) (h35:x3 ≠ x5) (h45:x4 ≠ x5): Fin 6 ↪ Fin n where
  toFun:= ![x0,x1,x2,x3,x4,x5]
  inj' := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | (simp at e; grind)
def label7 {n: ℕ} (x0 x1 x2 x3 x4 x5 x6: Fin n) (h01:x0 ≠ x1) (h02:x0 ≠ x2) (h03:x0 ≠ x3) (h04:x0 ≠ x4) (h05:x0 ≠ x5) (h06:x0 ≠ x6) (h12:x1 ≠ x2) (h13:x1 ≠ x3) (h14:x1 ≠ x4) (h15:x1 ≠ x5) (h16:x1 ≠ x6) (h23:x2 ≠ x3) (h24:x2 ≠ x4) (h25:x2 ≠ x5) (h26:x2 ≠ x6) (h34:x3 ≠ x4) (h35:x3 ≠ x5) (h36:x3 ≠ x6) (h45:x4 ≠ x5) (h46:x4 ≠ x6) (h56:x5 ≠ x6): Fin 7 ↪ Fin n where
  toFun:= ![x0,x1,x2,x3,x4,x5,x6]
  inj' := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | (simp at e; grind)
def label8 {n: ℕ} (x0 x1 x2 x3 x4 x5 x6 x7: Fin n) (h01:x0 ≠ x1) (h02:x0 ≠ x2) (h03:x0 ≠ x3) (h04:x0 ≠ x4) (h05:x0 ≠ x5) (h06:x0 ≠ x6) (h07:x0 ≠ x7) (h12:x1 ≠ x2) (h13:x1 ≠ x3) (h14:x1 ≠ x4) (h15:x1 ≠ x5) (h16:x1 ≠ x6) (h17:x1 ≠ x7) (h23:x2 ≠ x3) (h24:x2 ≠ x4) (h25:x2 ≠ x5) (h26:x2 ≠ x6) (h27:x2 ≠ x7) (h34:x3 ≠ x4) (h35:x3 ≠ x5) (h36:x3 ≠ x6) (h37:x3 ≠ x7) (h45:x4 ≠ x5) (h46:x4 ≠ x6) (h47:x4 ≠ x7) (h56:x5 ≠ x6) (h57:x5 ≠ x7) (h67:x6 ≠ x7): Fin 8 ↪ Fin n where
  toFun:= ![x0,x1,x2,x3,x4,x5,x6,x7]
  inj' := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | (simp at e; grind)
set_option maxHeartbeats 1200000 in
theorem certify_rows (p h L: ℝ) (x: Fin 40 → ℝ)
    (he: gramMap h x = target p h L) (hp: ∀ r, r < 5 → Positive (stamp x r)) :
    certified p h L:= by
  refine ⟨stamp x,hp,?_⟩
  refine MOnine.classify (fits4 (n:=8) p h L x) (permAB _ _ _ _) (permBC _ _ _ _) (permCD _ _ _ _)
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_
  · intro x0 x1 h01
    let j:= label2 x0 x1 h01
    have e:= fitSample p h L x he j 0 _ _ _ _ data0
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 h01 h02 h12
    let j:= label3 x0 x1 x2 h01 h02 h12
    have e:= fitSample p h L x he j 1 _ _ _ _ data1
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    let j:= label4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    have e:= fitSample p h L x he j 2 _ _ _ _ data2
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 h01 h02 h12
    let j:= label3 x0 x1 x2 h01 h02 h12
    have e:= fitSample p h L x he j 3 _ _ _ _ data3
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    let j:= label4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    have e:= fitSample p h L x he j 4 _ _ _ _ data4
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 h01 h02 h12
    let j:= label3 x0 x1 x2 h01 h02 h12
    have e:= fitSample p h L x he j 5 _ _ _ _ data5
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    let j:= label4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    have e:= fitSample p h L x he j 6 _ _ _ _ data6
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    let j:= label4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    have e:= fitSample p h L x he j 7 _ _ _ _ data7
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    let j:= label5 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    have e:= fitSample p h L x he j 8 _ _ _ _ data8
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    let j:= label4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    have e:= fitSample p h L x he j 9 _ _ _ _ data9
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    let j:= label5 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    have e:= fitSample p h L x he j 10 _ _ _ _ data10
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    let j:= label6 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    have e:= fitSample p h L x he j 11 _ _ _ _ data11
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    let j:= label5 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    have e:= fitSample p h L x he j 12 _ _ _ _ data12
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    let j:= label4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    have e:= fitSample p h L x he j 13 _ _ _ _ data13
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    let j:= label5 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    have e:= fitSample p h L x he j 14 _ _ _ _ data14
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    let j:= label6 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    have e:= fitSample p h L x he j 15 _ _ _ _ data15
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    let j:= label5 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    have e:= fitSample p h L x he j 16 _ _ _ _ data16
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    let j:= label4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    have e:= fitSample p h L x he j 17 _ _ _ _ data17
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    let j:= label5 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    have e:= fitSample p h L x he j 18 _ _ _ _ data18
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    let j:= label6 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    have e:= fitSample p h L x he j 19 _ _ _ _ data19
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    let j:= label6 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    have e:= fitSample p h L x he j 20 _ _ _ _ data20
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 x4 x5 x6 h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56
    let j:= label7 x0 x1 x2 x3 x4 x5 x6 h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56
    have e:= fitSample p h L x he j 21 _ _ _ _ data21
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 x4 x5 x6 x7 h01 h02 h03 h04 h05 h06 h07 h12 h13 h14 h15 h16 h17 h23 h24 h25 h26 h27 h34 h35 h36 h37 h45 h46 h47 h56 h57 h67
    let j:= label8 x0 x1 x2 x3 x4 x5 x6 x7 h01 h02 h03 h04 h05 h06 h07 h12 h13 h14 h15 h16 h17 h23 h24 h25 h26 h27 h34 h35 h36 h37 h45 h46 h47 h56 h57 h67
    have e:= fitSample p h L x he j 22 _ _ _ _ data22
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
end MOtie
end
end
section
noncomputable section
namespace MOtie.Fixed
open Finset MOthree.Mark
def beta (up: Bool): ℝ:= if up then 15/2 else 20
def tiling (up: Bool) (x y: ℝ): ℝ:=
  if up then (126/1000-cap up y/4)*(1-x)+x/6 else 106/1000+x/50-cap up y/4
def Stable {m: ℕ} (A: Line 40 →ₗ[ℝ] Line m) (c: ℝ): Prop:=
  ∀ v d, 0 ≤ d → (∀ i, |A v i| ≤ d) → ∀ j, |v j| ≤ c*d
def Residual (up: Bool) (p h B C L: ℝ) (Z: Line 40): Prop:=
  ∃ (w: Line 40) (d: ℝ), 0 ≤ d ∧
    (∀ i, |gramMap h (w+Z) i - target p h L i| ≤ d) ∧
    (if up then ∀ i, |triangleNull h B C w i| ≤ d
     else ∀ i, |jointNull h B C w i| ≤ d) ∧
    ∀ w' : Line 40, (∀ j, |w' j - w j| ≤ beta up*d) →
      ∀ r < 5, Positive (trimmed up r w')
def edgeSys (h B C: ℝ):= twoSystem (gamma 2 2 h) (markY 3 2 h B C) (markJ 2 2 h 0 0)
def triSys (h B C: ℝ):= twoSystem (gamma 3 2 h) (markY 2 2 h 0 0) (markJ 3 2 h B C)
def edgeRight (p h: ℝ) (i: Fin 6):=
  if g: i.val < 3 then edgeM p h ⟨i.val,g⟩ else if i.val = 5 then -7/20 else 0
def triRight (p h B C: ℝ) (i: Fin 6):=
  if g: i.val < 3 then triangleM p h B C ⟨i.val,g⟩ else if i.val = 5 then 1/2 else 0
def denominator (s: ℕ) (h B C: ℝ) (v: Line 6):= ∑ i, markY s 2 h B C i * v i
def Match (h B C L: ℝ) (e t: Line 6) (Q: Line 40): Prop:=
  orderTwo Q ∧ ∀ i j, stamp Q 2 i j =
    if 1 ≤ L then e i * e j / denominator 2 h 0 0 e
    else t i * t j / denominator 3 h B C t
def Joint (p h B C L: ℝ): Prop:=
  (∀ r < 3, markY 3 r h B C 1 ≠ 0) ∧
  Function.Surjective (edgeSys h B C) ∧ Function.Surjective (triSys h B C) ∧
  ∃ (e t: Line 6), edgeSys h B C e = edgeRight p h ∧ triSys h B C t = triRight p h B C ∧
    0 < denominator 2 h 0 0 e ∧ 0 < denominator 3 h B C t ∧
    ∀ Q: Line 40, Match h B C L e t Q →
      Residual false p h B C (max 1 L) (|L-1| • Q)
def Local (up: Bool) (x y p h: ℝ): Prop:=
  ∃ B C L: ℝ, chart p h L ∧ L • triangleM p h B C - triangleT p h B C = 0 ∧
    (∀ r < 4, markY 3 r h B C 0 ≠ 0) ∧ Close up x y h B C ∧
    (if up then Residual true p h B C L 0 else Joint p h B C L)
def Square (up: Bool): Prop:=
  ∀ x y: ℝ, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
    Local up x y (tiling up x y) (cap up y)
lemma Stable.inj {m: ℕ} {A: Line 40 →ₗ[ℝ] Line m} {c: ℝ} (h: Stable A c) :
    Function.Injective A:= by
  intro X Y hxy
  have hv (i: Fin m): |A (X-Y) i| ≤ 0:= by simp [map_sub,hxy]
  funext j
  have hj:= h (X-Y) 0 le_rfl hv j
  simpa [sub_eq_zero] using hj
lemma stack_bound {m n: ℕ} (A: Line 40 →ₗ[ℝ] Line m) (B: Line 40 →ₗ[ℝ] Line n)
    (v: Line 40) (d: ℝ) (ha: ∀ i, |A v i| ≤ d) (hb: ∀ i, |B v i| ≤ d) :
    ∀ i, |tieStack A B v i| ≤ d:= by
  intro i
  simp only [tieStack,LinearMap.coe_mk,AddHom.coe_mk]
  split
  · exact ha _
  · exact hb _
lemma near_gram (p h L: ℝ) (w w' Z: Line 40) (d: ℝ)
    (hw: ∀ i, |gramMap h (w+Z) i - target p h L i| ≤ d)
    (he: gramMap h (w'+Z) = target p h L): ∀ i, |gramMap h (w'-w) i| ≤ d:= by
  intro i
  rw [show w'-w=(w'+Z)-(w+Z) by abel,map_sub,he,Pi.sub_apply,abs_sub_comm]
  exact hw i
lemma near_null {m: ℕ} (A: Line 40 →ₗ[ℝ] Line m) (w w' : Line 40) (d: ℝ)
    (hw: ∀ i, |A w i| ≤ d) (he: A w' = 0): ∀ i, |A (w'-w) i| ≤ d:= by
  intro i
  simpa [map_sub,he] using hw i
lemma upper_done {p h B C L: ℝ} (hh: 0 ≤ h) (hu: h ≤ 1/12)
    (hs: Stable (upperMap h B C F) (beta true))
    (hc: L • triangleM p h B C - triangleT p h B C = 0)
    (hy: ∀ r < 4, markY 3 r h B C 0 ≠ 0)
    (hr: Residual true p h B C L 0): certified p h L:= by
  obtain ⟨w,d,hd,hg,hn,hp⟩ := hr
  obtain ⟨w',he,hb,hf,ht⟩ := upper_solution hh hu (hy 2 (by decide)) F hs.inj
      (target p h L) ((profileD_triangle hh hu).trans hc) (F w)
  have h1:= near_gram p h L w w' 0 d hg (by simpa using he)
  have h2:= near_null (triangleNull h B C) w w' d hn hb
  have h3 (i: Fin 6): |F (w'-w) i| ≤ d:= by simpa [map_sub,hf] using hd
  have hv:= hs (w'-w) d hd (stack_bound _ _ _ d h1 (stack_bound _ _ _ d h2 h3))
  exact certify_rows p h L w' he (untrim true ht hy (by simp) (by simp) (hp w' hv))
end MOtie.Fixed
end
end
section
namespace MOtie
abbrev IntBlock:= Fin 6 → Fin 6 → ℤ
abbrev NatBlock:= Fin 6 → Fin 6 → ℕ
def sum6 {α: Type} [Add α] (f: Fin 6 → α): α:=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5
def rotate (R c: IntBlock) (i j: Fin 6): ℤ:=
  sum6 fun k => R i k * sum6 (fun l => c k l * R j l)
def radRotate (R: IntBlock) (e: NatBlock) (i j: Fin 6): ℕ:=
  sum6 fun k => (R i k).natAbs * sum6 (fun l => e k l * (R j l).natAbs)
def diagRow (R c cx cy: IntBlock) (e: NatBlock) (i: Fin 6): Prop:=
  sum6 (fun j => (rotate R c i j).natAbs + (rotate R cx i j).natAbs +
    (rotate R cy i j).natAbs + radRotate R e i j) < (2 * rotate R c i i).toNat
noncomputable instance (R c cx cy: IntBlock) (e: NatBlock) (i: Fin 6) :
    Decidable (diagRow R c cx cy e i):= by unfold diagRow; infer_instance
def diagCheck (R c cx cy: IntBlock) (e: NatBlock): Prop:=
  diagRow R c cx cy e 0 ∧ diagRow R c cx cy e 1 ∧ diagRow R c cx cy e 2 ∧
  diagRow R c cx cy e 3 ∧ diagRow R c cx cy e 4 ∧ diagRow R c cx cy e 5
noncomputable instance (R c cx cy: IntBlock) (e: NatBlock): Decidable (diagCheck R c cx cy e):= by
  unfold diagCheck
  infer_instance
end MOtie
noncomputable section
namespace MOtie
open Finset MOthree.Mark
def transform (R A: Block) (i j: Fin 6): ℝ:=
  ∑ k, R i k * ∑ l, A k l * R j l
def back (R: Block): Line 6 →ₗ[ℝ] Line 6 where
  toFun x k:= ∑ i, R i k * x i
  map_add' x y:= by funext i; simp [mul_add,sum_add_distrib]
  map_smul' a x:= by
    funext k
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
theorem transform_symm (R A: Block) (hs: ∀ i j, A i j = A j i) (i j: Fin 6) :
    transform R A i j = transform R A j i:= by
  simp only [transform,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [hs k l]
  ring
theorem transform_apply (R A: Block) (x: Line 6) :
    (∑ i, ∑ j, transform R A i j * x i * x j) =
      ∑ k, ∑ l, A k l * back R x k * back R x l:= by
  have row (i: Fin 6): (∑ j, transform R A i j * x i * x j) =
      ∑ k, ∑ l, A k l * (R i k * x i) * back R x l:= by
    simp only [transform,back,LinearMap.coe_mk,AddHom.coe_mk,mul_sum,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by ring
  simp only [row]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  change _ = A k l * (∑ i, R i k * x i) * back R x l
  rw [mul_sum,sum_mul]
theorem strict_quadratic (T: Block) (hs: ∀ i j, T i j = T j i)
    (hd: ∀ i, (∑ j, |T i j|) < 2 * T i i) (x: Line 6) (hx: x ≠ 0) :
    0 < ∑ i, ∑ j, T i j * x i * x j:= by
  let p (i j: Fin 6):=
    (if i = j then 2*T i i * x i^2 else 0) - |T i j| * x i^2
  have r (i: Fin 6): ∑ j, p i j = (2*T i i - ∑ j, |T i j|) * x i^2:= by
    simp [p,sum_sub_distrib,← sum_mul,sub_mul]
  have h1: 0 < ∑ i, ∑ j, p i j:= by
    simp only [r]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    change x i ≠ 0 at hi
    exact sum_pos' (fun j _ => mul_nonneg (sub_nonneg.mpr (hd j).le) (sq_nonneg _))
      ⟨i,mem_univ _,mul_pos (sub_pos.mpr (hd i)) (sq_pos_of_ne_zero hi)⟩
  have row (i j: Fin 6): p i j + p j i ≤ 2 * (T i j * x i * x j):= by
    by_cases h: i = j
    · subst j
      simp only [p,↓reduceIte]
      linarith only [mul_le_mul_of_nonneg_right (le_abs_self (T i i)) (sq_nonneg (x i))]
    · simp only [p,if_neg h,if_neg (Ne.symm h),hs j i]
      rcases le_total 0 (T i j) with hT|hT
      · rw [abs_of_nonneg hT]
        linarith only [mul_nonneg hT (sq_nonneg (x i + x j))]
      · rw [abs_of_nonpos hT]
        linarith only [mul_nonneg (neg_nonneg.mpr hT) (sq_nonneg (x i - x j))]
  have h2: (∑ i, ∑ j, (p i j + p j i)) ≤ ∑ i, ∑ j, 2 * (T i j * x i * x j):=
    sum_le_sum fun i _ => sum_le_sum fun j _ => row i j
  simp only [sum_add_distrib,← mul_sum] at h2
  rw [sum_comm (f:=fun i j => p j i)] at h2
  linarith only [h1,h2]
theorem transform_positive (R A: Block) (hs: ∀ i j, A i j = A j i)
    (hd: ∀ i, (∑ j, |transform R A i j|) < 2 * transform R A i i): Positive A:= by
  have hpos (x: Line 6) (hx: x ≠ 0):=
    strict_quadratic (transform R A) (transform_symm R A hs) hd x hx
  have hker (x: Line 6) (h0: back R x = 0): x = 0:= by
    by_contra hx
    have h:= hpos x hx
    rw [transform_apply,h0] at h
    simp at h
  have hinj: Function.Injective (back R):= by
    intro x y h
    exact sub_eq_zero.mp (hker (x-y) (by rw [map_sub,h,sub_self]))
  intro x
  obtain ⟨z,rfl⟩ := (LinearMap.injective_iff_surjective.mp hinj) x
  rw [← transform_apply]
  by_cases hz: z = 0
  · simp [hz]
  exact (hpos z hz).le
end MOtie
end
noncomputable section
namespace MOtie
open Finset MOthree.Mark
theorem sum6_eq {α: Type} [AddCommMonoid α] (f: Fin 6 → α): sum6 f = ∑ i, f i:= by
  simp [sum6,Fin.sum_univ_succ,add_assoc]
def asReal (R: IntBlock): Block:= fun i j => R i j
private theorem rotate_cast (R c: IntBlock) (i j: Fin 6) :
    (rotate R c i j: ℝ) = transform (asReal R) (asReal c) i j:= by
  simp only [rotate,sum6_eq,transform,asReal,Int.cast_sum,Int.cast_mul]
private theorem cast_abs (a: ℤ): (a.natAbs: ℝ) = |(a: ℝ)| := by
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
private theorem radRotate_cast (R: IntBlock) (e: NatBlock) (i j: Fin 6) :
    (radRotate R e i j: ℝ) =
      ∑ k, |asReal R i k| * ∑ l, (e k l: ℝ) * |asReal R j l| := by
  simp only [radRotate,sum6_eq,Nat.cast_sum,Nat.cast_mul,cast_abs,asReal]
private theorem rotate_estimate (R: IntBlock) {U: Block} {e: NatBlock}
    (hu: ∀ i j, |U i j| ≤ (e i j: ℝ)) (i j: Fin 6) :
    |transform (asReal R) U i j| ≤ (radRotate R e i j: ℝ):= by
  rw [radRotate_cast]
  unfold transform
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hu k l) (abs_nonneg _)
private theorem rotate_main (R c cx cy: IntBlock) {U: Block} {e: NatBlock} {x y: ℝ}
    (hx: |x| ≤ 1) (hy: |y| ≤ 1)
    (hu: ∀ i j, |U i j - ((c i j: ℝ) + cx i j * x + cy i j * y)| ≤ (e i j: ℝ))
    (i j: Fin 6) :
    |transform (asReal R) U i j - (rotate R c i j: ℝ)| ≤
      |(rotate R cx i j: ℝ)| + |(rotate R cy i j: ℝ)| + radRotate R e i j:= by
  rw [rotate_cast,rotate_cast,rotate_cast]
  let E: Block:= fun k l => U k l - ((c k l: ℝ) + cx k l * x + cy k l * y)
  have eq: transform (asReal R) U i j - transform (asReal R) (asReal c) i j =
      transform (asReal R) (asReal cx) i j * x + transform (asReal R) (asReal cy) i j * y +
      transform (asReal R) E i j:= by
    simp only [transform,asReal,E,Finset.mul_sum,Finset.sum_mul,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    ring
  rw [eq]
  refine (abs_add_le _ _).trans (add_le_add ?_ (rotate_estimate R (U:=E) hu i j))
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hx)
    (mul_le_of_le_one_right (abs_nonneg _) hy)
private theorem diag_row_real {R c cx cy: IntBlock} {e: NatBlock}
    (hd: diagCheck R c cx cy e) (i: Fin 6) :
    (∑ j, (|(rotate R c i j: ℝ)| +
      (|(rotate R cx i j: ℝ)| + |(rotate R cy i j: ℝ)| + radRotate R e i j))) <
      2 * (rotate R c i i: ℝ):= by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hd
  have h: diagRow R c cx cy e i:= by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  unfold diagRow at h
  rw [sum6_eq,Int.lt_toNat] at h
  have hr:= (Int.cast_lt (R:=ℝ)).mpr h
  rw [Int.cast_natCast] at hr
  simpa only [Int.cast_mul,Int.cast_ofNat,Nat.cast_sum,Nat.cast_add,
    cast_abs,add_assoc] using hr
theorem strict_row {a b e: Line 6} {i: Fin 6}
    (hb: ∀ j, |a j - b j| ≤ e j) (hd: (∑ j, (|b j| + e j)) < 2 * b i) :
    (∑ j, |a j|) < 2 * a i:= by
  have hsingle:= single_le_sum (f:=fun j => |b j| + e j)
    (fun j _ => add_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hb j))) (mem_univ i)
  have hl:= (abs_le.mp (hb i)).1
  have ha: 0 ≤ a i:= by linarith only [hl,hd,hsingle,le_abs_self (b i)]
  have bound: (∑ j, (|a j| - if j=i then 2*a i else 0)) ≤
      ∑ j, (|b j| + e j - if j=i then 2*b i else 0):= by
    refine sum_le_sum fun j _ => ?_
    by_cases h: j = i
    · subst j
      rw [if_pos rfl,if_pos rfl,abs_of_nonneg ha]
      linarith only [hl,le_abs_self (b i)]
    · simp only [if_neg h,sub_zero]
      calc
        |a j| = |b j + (a j - b j)| := by congr 1; ring
        _ ≤ _:= (abs_add_le _ _).trans (add_le_add le_rfl (hb j))
  simp only [sum_sub_distrib,sum_ite_eq',mem_univ,↓reduceIte] at bound
  linarith only [bound,hd]
theorem diag_positive {A: Block} {R c cx cy: IntBlock} {e: NatBlock} {x y: ℝ}
    (hs: ∀ i j, A i j = A j i) (hx: |x| ≤ 1) (hy: |y| ≤ 1)
    (hb: ∀ i j, |A i j * 2^44 - ((c i j: ℝ) + cx i j * x + cy i j * y)| ≤ (e i j: ℝ))
    (hd: diagCheck R c cx cy e): Positive A:= by
  let U: Block:= fun i j => A i j * 2^44
  have h: Positive U:= by
    apply transform_positive (asReal R) U (fun i j => by unfold U; rw [hs i j])
    intro i
    exact strict_row (i:=i) (rotate_main R c cx cy (U:=U) hx hy hb i) (diag_row_real hd i)
  intro x
  have hmul: (∑ i, ∑ j, U i j * x i * x j) = (∑ i, ∑ j, A i j * x i * x j) * 2^44:= by
    simp only [U,sum_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  exact nonneg_of_mul_nonneg_left (hmul ▸ h x) (by positivity: (0:ℝ) < 2^44)
end MOtie
end
noncomputable section
namespace MOtie
open MOthree.Mark
theorem trimmed_symm (up: Bool) (r: ℕ) (w: Line 40) (i j: Fin 6) :
    trimmed up r w i j = trimmed up r w j i:= by
  unfold trimmed
  have heq: (i.val < first up r ∨ j.val < first up r ∨ shape r ≤ i.val ∨ shape r ≤ j.val) ↔
      (j.val < first up r ∨ i.val < first up r ∨ shape r ≤ j.val ∨ shape r ≤ i.val):= by tauto
  by_cases h: i.val < first up r ∨ j.val < first up r ∨ shape r ≤ i.val ∨ shape r ≤ j.val
  · rw [if_pos h,if_pos (heq.mp h)]
    by_cases hij: i = j
    · subst j; rfl
    · rw [if_neg hij,if_neg (Ne.symm hij)]
  · rw [if_neg h,if_neg (mt heq.mpr h),stamp_symm]
end MOtie
end
namespace MOtie
open MOthree.Mark
def trimJet (up: Bool) (r: ℕ) (w: Fin 40 → Jet) (i j: Fin 6): Jet:=
  if i.val < first up r ∨ j.val < first up r ∨ shape r ≤ i.val ∨ shape r ≤ j.val then
    (if i = j then Jet.num 1 else Jet.num 0)
  else
    let c:= classIndex r (min i.val j.val) (max i.val j.val)
    if g: c < 40 then w ⟨c,g⟩ else Jet.num 0
def trimTest (up: Bool) (r: ℕ) (w: Fin 40 → Jet) (R: IntBlock): Prop:=
  diagCheck R (fun i j => (trimJet up r w i j).coeff 0)
    (fun i j => (trimJet up r w i j).coeff 1)
    (fun i j => (trimJet up r w i j).coeff 2)
    (fun i j => (trimJet up r w i j).affineError)
noncomputable instance (up: Bool) (r: ℕ) (w: Fin 40 → Jet) (R: IntBlock) :
    Decidable (trimTest up r w R):= by unfold trimTest; infer_instance
theorem trim_positive {up: Bool} {r: ℕ} {w: Fin 40 → Jet} {R: IntBlock}
    {x y: ℝ} {a: Line 40} (hx: |x| ≤ 1) (hy: |y| ≤ 1)
    (hw: ∀ k, (w k).Valid x y (a k)) (hd: trimTest up r w R) :
    Positive (trimmed up r a):= by
  have H (i j: Fin 6): (trimJet up r w i j).Valid x y (trimmed up r a i j):= by
    have h0: (Jet.num 0).Valid x y 0:= by simpa using Jet.valid_num 0 x y
    have h1: (Jet.num 1).Valid x y 1:= by simpa using Jet.valid_num 1 x y
    unfold trimJet trimmed stamp
    dsimp only
    split
    · split
      · exact h1
      · exact h0
    · split
      · exact hw _
      · exact h0
  unfold trimTest at hd
  exact diag_positive (trimmed_symm _ _ _) hx hy (fun i j => (H i j).affine hx hy) hd
end MOtie
namespace MOtie
open MOthree.Mark
def diagBundle (up: Bool) (R: ℕ → IntBlock) (W: Fin 40 → Jet) (d: ℕ): Prop:=
  trimTest up 0 (fun i => (W i).cut.enlarge d) (R 0) ∧
  trimTest up 1 (fun i => (W i).cut.enlarge d) (R 1) ∧
  trimTest up 2 (fun i => (W i).cut.enlarge d) (R 2) ∧
  trimTest up 3 (fun i => (W i).cut.enlarge d) (R 3) ∧
  trimTest up 4 (fun i => (W i).cut.enlarge d) (R 4)
noncomputable instance (up: Bool) (R: ℕ → IntBlock) (W: Fin 40 → Jet) (d: ℕ) :
    Decidable (diagBundle up R W d):= by unfold diagBundle; infer_instance
theorem diagBundle_spec {up: Bool} {R: ℕ → IntBlock} {W: Fin 40 → Jet} {d: ℕ}
    {x y: ℝ} {w' : Line 40} (hx: |x| ≤ 1) (hy: |y| ≤ 1)
    (ht: diagBundle up R W d) (hw: ∀ j, |w' j - (W j).value x y| ≤ (d:ℝ)/Jet.unit) :
    ∀ r < 5, Positive (trimmed up r w'):= by
  have hv (j: Fin 40): ((W j).cut.enlarge d).Valid x y (w' j):= by
    apply (Jet.valid_cut (W j) x y).enlarge
    rw [abs_mul,abs_of_pos Jet.unit_pos,mul_comm]
    exact (le_div_iff₀ Jet.unit_pos).mp (hw j)
  obtain ⟨h0,h1,h2,h3,h4⟩ := ht
  intro r hr
  have q: trimTest up r (fun i => (W i).cut.enlarge d) (R r):= by
    interval_cases r
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  exact trim_positive hx hy hv q
end MOtie
namespace MOtie
def readSigned (shift z: ℕ): ℤ:=
  if z % 2 = 0 then (↑((z / 2) <<< shift): ℤ) else -(↑(((z+1)/2) <<< shift): ℤ)
def readGroup (shift b: ℕ): ℕ → ℕ → List ℤ → List ℤ
  | 0, _, rest => rest
  | d+1, w, rest => readSigned shift (w % (2^b)) :: readGroup shift b d (w >>> b) rest
def readGroups (shift t: ℕ): ℕ → ℕ → ℕ → ℕ → List ℤ
  | 0, _, _, _ => []
  | n+1, d, h, w =>
    let b:= h % (2^t)
    readGroup shift b d w (readGroups shift t n (d+1) (h >>> t) (w >>> (d*b)))
def unpackRow (shift bits: ℕ): Jet:=
  let t:= 5 + bits%2
  Jet.fastMake (readGroups shift t 7 1 (bits >>> 1) (bits >>> (1+7*t))) 0
end MOtie
namespace MOtie
def spinOffset (up: Bool): ℕ → ℕ
  | 0 => 0
  | 1 => if up then 3 else 1
  | 2 => if up then 9 else 4
  | 3 => if up then 24 else 14
  | _ => if up then 39 else 29
def unpackSpin (up: Bool) (bits r: ℕ): IntBlock:= fun i j =>
  let f:= first up r
  if i.val < f ∨ j.val < f ∨ shape r ≤ i.val ∨ shape r ≤ j.val then
    if i = j then 1 else 0
  else if i.val < j.val then 0
  else
    let u:= i.val - f
    let k:= spinOffset up r + u*(u+1)/2 + (j.val-f)
    let b:= bits%64
    readSigned 0 ((bits >>> (6+b*k)) % (2^b))
def slotsBelow (m: ℕ): ℕ:=
  let a:= m - ((m >>> 1) &&& 0x555555555)
  let b:= (a &&& 0x333333333) + ((a >>> 2) &&& 0x333333333)
  let c:= (b + (b >>> 4)) &&& 0x0f0f0f0f0f
  ((c * 0x0101010101) >>> 32) % 256
def unpackMatrix (shift bits: ℕ): IntBlock:= fun i j =>
  let n:= 6*i.val+j.val
  if (bits >>> (6+n))%2 = 0 then 0
  else
    let k:= slotsBelow ((bits >>> 6) % (2^n))
    let b:= bits%64
    readSigned shift ((bits >>> (42+b*k)) % (2^b))
end MOtie
namespace MOtie.Fixed.Eval
open Jet JetStat Finset
variable {P H U V X Y: Jet} {p h B C x y u v: ℝ}
def total {α: Type} (s: List α) (g: α → Jet):= s.foldr (fun t R => (g t).add R) (num 0)
lemma foldControl {α β: Type} (s: List α) (g: α → β) (f: α → ℝ)
    (h: β → β → β) (z: β) (rel: β → ℝ → Prop) (hz: rel z 0)
    (ht: ∀ a b i j, rel a i → rel b j → rel (h a b) (i+j)) (hc: ∀ t, rel (g t) (f t)) :
    rel (s.foldr (fun i w => h (g i) w) z) (s.map f).sum:= by
  induction s with
  | nil => exact hz
  | cons a s ih =>
    simp only [List.foldr_cons,List.map_cons,List.sum_cons]
    exact ht _ _ _ _ (hc a) ih
lemma total_valid {α: Type} (s: List α) {g: α → Jet} {f: α → ℝ}
    (hc: ∀ t, (g t).Valid x y (f t)): (total s g).Valid x y (s.map f).sum:=
  foldControl s g f Jet.add (num 0) (fun a i => a.Valid x y i) (valid_zero _ _)
    (fun _ _ _ _ hi hj => hi.add hj) hc
def powJ (H: Jet) (d: ℕ): Jet:=
  if d = 4 then (H.mul H).mul (H.mul H) else Nat.rec (num 1) (fun _ T => T.mul H) d
lemma powJ_valid (hx: |x| ≤ 1) (hy: |y| ≤ 1) (hh: H.Valid x y h) (d: ℕ) :
    (powJ H d).Valid x y (h^d):= by
  unfold powJ
  split
  · subst d
    rw [show h^4=(h^2)^2 by ring]
    exact (hh.sq hx hy).sq hx hy
  · clear * - hx hy hh
    induction d with
    | zero => rw [pow_zero]; exact valid_one _ _
    | succ n ih => rw [pow_succ]; exact ih.mul hh hx hy
def coordJ (U V: Jet) (i: ℕ): Jet:= if i=0 then num 1 else if i=1 then U else V
lemma coordJ_valid (hb: U.Valid x y B) (hc: V.Valid x y C) (i: ℕ) :
    (coordJ U V i).Valid x y (coordinate B C i):= by
  unfold coordJ coordinate
  split
  · exact valid_one _ _
  · split
    · exact hb
    · exact hc
def yProj (s r: ℕ) (H U V: Jet) (i: Fin 6): Jet:=
  total (orbit s r i.val) fun q =>
    (((powJ H q.2.2.1).scale q.2.2.2).mul (coordJ U V q.1)).mul (coordJ U V q.2.1)
def jProj (s: ℕ) (H U V: Jet) (k: Fin 3) (i: Fin 6): Jet:=
  total (orbit s 2 i.val) fun q =>
    let a:= (powJ H q.2.2.1).scale q.2.2.2
    (if q.1=k.val then a.mul (coordJ U V q.2.1) else num 0).add
      (if q.2.1=k.val then a.mul (coordJ U V q.1) else num 0)
lemma yProj_valid (e: At P H U V x y p h B C) (s r: ℕ) (i: Fin 6) :
    (yProj s r H U V i).Valid x y (markY s r h B C i):= by
  apply total_valid
  intro q
  rw [mul_comm (q.2.2.2:ℝ)]
  exact ((((powJ_valid e.hx e.hy e.hh _).scale _).mul
    (coordJ_valid e.hb e.hc _) e.hx e.hy).mul (coordJ_valid e.hb e.hc _) e.hx e.hy)
lemma jProj_valid (e: At P H U V x y p h B C) (s: ℕ) (k: Fin 3) (i: Fin 6) :
    (jProj s H U V k i).Valid x y (markJ s 2 h B C k i):= by
  apply total_valid
  intro q
  rw [mul_comm (q.2.2.2:ℝ),mul_add]
  have hv:= (powJ_valid e.hx e.hy e.hh q.2.2.1).scale q.2.2.2
  apply Valid.add
  · split
    · exact hv.mul (coordJ_valid e.hb e.hc _) e.hx e.hy
    · rw [mul_zero]; exact valid_zero _ _
  · split
    · exact hv.mul (coordJ_valid e.hb e.hc _) e.hx e.hy
    · rw [mul_zero]; exact valid_zero _ _
def mixJ (X Y: Jet) (f: ℕ → ℕ → ℤ): Jet:=
  let g a b:= rat (f a b) 8192
  let atX a:= (((num 1).sub Y).mul (g a 0)).add (Y.mul (g a 1))
  (((num 1).sub X).mul (atX 0)).add (X.mul (atX 1))
lemma mixJ_valid (hx: |x| ≤ 1) (hy: |y| ≤ 1) (hu: X.Valid x y u) (hv: Y.Valid x y v)
    (f: ℕ → ℕ → ℤ): (mixJ X Y f).Valid x y (mix u v f):= by
  have he (a b: ℕ): (rat (f a b) 8192).Valid x y ((f a b:ℝ)/8192):= by
    simpa only [Nat.cast_ofNat] using valid_rat (f a b) hx hy (d:=8192) (by decide)
  have h0:= valid_one x y
  exact ((h0.sub hu).mul ((((h0.sub hv).mul (he 0 0) hx hy).add
    (hv.mul (he 0 1) hx hy))) hx hy).add (hu.mul
      (((h0.sub hv).mul (he 1 0) hx hy).add (hv.mul (he 1 1) hx hy)) hx hy)
def closeTest (up: Bool) (X Y H U V: Jet): Bool:=
  (List.range 4).all fun r =>
    let Z:= yProj 3 r H U V
    let gap:= totalSix fun i =>
      ((Z i).sub (mixJ X Y (fun a b => yCorner up a b r i.val))).norm
    decide (gap*200 ≤ (if up then 26 else 11)*Jet.unit) &&
    decide (0 < (Z 0).margin) &&
    (up || r==3 || decide (0 < (Z 1).margin))
theorem closeTest_spec {up: Bool} (e: At P H U V x y p h B C)
    (hu: X.Valid x y u) (hv: Y.Valid x y v) (ht: closeTest up X Y H U V = true) :
    Close up u v h B C ∧ (∀ r < 4, markY 3 r h B C 0 ≠ 0) ∧
      (up = false → ∀ r < 3, markY 3 r h B C 1 ≠ 0):= by
  simp only [closeTest,List.all_eq_true,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at ht
  refine ⟨?_,?_,?_⟩
  · intro r hr
    let W (i: Fin 6):= (yProj 3 r H U V i).sub
      (mixJ X Y (fun a b => yCorner up a b r i.val))
    have hw (i: Fin 6): (W i).Valid x y
        (markY 3 r h B C i - hat up u v r i):=
      (yProj_valid e 3 r i).sub (mixJ_valid e.hx e.hy hu hv _)
    have h1: totalSix (fun i => (W i).norm)*200 ≤ (if up then 26 else 11)*Jet.unit:=
      (ht r hr).1.1
    rw [totalSix_eq] at h1
    apply le_trans (sum_le_sum (fun i _ => (hw i).abs_le e.hx e.hy))
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
    simp only [← div_eq_mul_inv]
    cases up <;> simp only [Bool.false_eq_true,if_true,if_false] at h1 ⊢ <;>
      rw [div_le_div_iff₀ Jet.unit_pos (by norm_num)] <;> exact_mod_cast h1
  · intro r hr; exact (yProj_valid e 3 r 0).nonzero e.hx e.hy (ht r hr).1.2
  · rintro rfl r hr
    apply (yProj_valid e 3 r 1).nonzero e.hx e.hy
    exact ((ht r (by omega)).2).resolve_left (by simp;omega)
end MOtie.Fixed.Eval
namespace MOtie.Fixed.Eval
open Jet JetStat Finset
variable {P H U V X Y: Jet} {p h B C x y u v: ℝ}
def systemLin (γ: ℝ) (z: Line 6) (J: Fin 3 → Line 6) :
    Line 6 →ₗ[ℝ] Line 6 where
  toFun:= twoSystem γ z J
  map_add' a b:= by
    ext i
    simp only [twoSystem, twoLinear, Pi.add_apply]
    split
    · simp [mul_add,sum_add_distrib]
    · split
      · simp [mul_add,sum_add_distrib]
      · split
        · ring
        · rfl
  map_smul' c v:= by
    ext i
    simp only [twoSystem,twoLinear,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split
    · simp only [Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    · split
      · rw [Finset.mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      · split
        · ring
        · rfl
def sysJ (G: Jet) (Z: Fin 6 → Jet) (D: Fin 3 → Fin 6 → Jet) (i j: Fin 6): Jet:=
  if g: i.val < 3 then (D ⟨i.val,g⟩ j).mul G else
  if i.val = 3 then Z j else
  if i.val = 4 then (num (if 2=j then 1 else 0)).sub (num (if 3=j then 1 else 0))
  else num (if 1=j then 1 else 0)
lemma sysJ_valid {G: Jet} {Z: Fin 6 → Jet} {D: Fin 3 → Fin 6 → Jet}
    {γ: ℝ} {z: Line 6} {J: Fin 3 → Line 6} (hx: |x| ≤ 1) (hy: |y| ≤ 1)
    (hg: G.Valid x y (2*γ)) (hz: ∀ i, (Z i).Valid x y (z i))
    (hd: ∀ k i, (D k i).Valid x y (J k i)) (i j: Fin 6) :
    (sysJ G Z D i j).Valid x y (systemLin γ z J (fun k => if k=j then 1 else 0) i):= by
  change (sysJ G Z D i j).Valid x y (twoSystem γ z J (fun k => if k=j then 1 else 0) i)
  have hn (k: Fin 6): (num (if k=j then 1 else 0)).Valid x y (if k=j then 1 else 0):= by
    split
    · exact valid_one _ _
    · exact valid_zero _ _
  unfold sysJ twoSystem
  split
  · simp only [twoLinear,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true]
    rw [mul_comm]
    exact (hd _ _).mul hg hx hy
  · split
    · simpa [mul_ite] using hz j
    · split
      · exact (hn 2).sub (hn 3)
      · exact hn 1
def gammaE (H: Jet):= ((num 1).sub H).scale 4
def gammaT (H: Jet):= (((num 1).sub H).scale 12).mul ((num 1).sub (H.scale 2))
lemma gammaE_valid (e: At P H U V x y p h B C) :
    (gammaE H).Valid x y (2*gamma 2 2 h):= by
  rw [show 2*gamma 2 2 h = 4*(1-h) by
    norm_num [gamma,prod_range_succ,Nat.descFactorial];ring]
  exact ((valid_one x y).sub e.hh).quad
lemma gammaT_valid (e: At P H U V x y p h B C) :
    (gammaT H).Valid x y (2*gamma 3 2 h):= by
  rw [show 2*gamma 3 2 h = ((1-h)*(12:ℤ))*(1-2*h) by
    norm_num [gamma,prod_range_succ,Nat.descFactorial];ring]
  exact (((valid_one x y).sub e.hh).scale 12).mul ((valid_one x y).sub e.hh.twice) e.hx e.hy
def matrixE (H U V: Jet):= sysJ (gammaE H) (yProj 3 2 H U V) (jProj 2 H (num 0) (num 0))
def matrixT (H U V: Jet):= sysJ (gammaT H) (yProj 2 2 H (num 0) (num 0)) (jProj 3 H U V)
def linE (h B C: ℝ):=
  systemLin (gamma 2 2 h) (markY 3 2 h B C) (markJ 2 2 h 0 0)
def linT (h B C: ℝ):=
  systemLin (gamma 3 2 h) (markY 2 2 h 0 0) (markJ 3 2 h B C)
lemma zeroAt (e: At P H U V x y p h B C): At P H (num 0) (num 0) x y p h 0 0:=
  ⟨e.hx,e.hy,e.hp,e.hh,valid_zero _ _,valid_zero _ _⟩
lemma matrixE_valid (e: At P H U V x y p h B C) (i j: Fin 6) :
    (matrixE H U V i j).Valid x y (linE h B C (fun k => if k=j then 1 else 0) i):=
  sysJ_valid e.hx e.hy (gammaE_valid e) (yProj_valid e 3 2)
    (jProj_valid (zeroAt e) 2) i j
lemma matrixT_valid (e: At P H U V x y p h B C) (i j: Fin 6) :
    (matrixT H U V i j).Valid x y (linT h B C (fun k => if k=j then 1 else 0) i):=
  sysJ_valid e.hx e.hy (gammaT_valid e) (yProj_valid (zeroAt e) 2 2)
    (jProj_valid e 3) i j
def rhsE (P H: Jet) (i: Fin 6): Jet:=
  if i.val < 3 then
    if i.val = 0 then num 4 else if i.val = 1 then (P.add H).scale 8 else
      ((P.add H).scale 4).mul (P.add (H.scale 2))
  else if i.val = 5 then rat (-7) 20 else num 0
def rhsT (P H U V: Jet) (i: Fin 6): Jet:=
  if i.val < 3 then gJ P H U V i.val else if i.val = 5 then rat 1 2 else num 0
lemma rhsE_valid (e: At P H U V x y p h B C) (i: Fin 6) :
    (rhsE P H i).Valid x y (edgeRight p h i):= by
  simp only [rhsE,edgeRight,edgeM]
  split
  · split
    · simpa using valid_num 4 x y
    · split
      · rw [mul_comm]
        simpa using (e.hp.add e.hh).scale 8
      · exact (e.hp.add e.hh).quad.mul (e.hp.add e.hh.twice) e.hx e.hy
  · split
    · simpa using valid_rat (-7) e.hx e.hy (d:=20) (by decide)
    · exact valid_zero _ _
lemma rhsT_valid (e: At P H U V x y p h B C) (i: Fin 6) :
    (rhsT P H U V i).Valid x y (triRight p h B C i):= by
  unfold rhsT triRight
  by_cases hi: i.val < 3
  · rw [if_pos hi,dif_pos hi]
    exact e.gJ _
  · rw [if_neg hi,dif_neg hi]
    split
    · simpa using valid_rat 1 e.hx e.hy (d:=2) (by decide)
    · exact valid_zero _ _
end MOtie.Fixed.Eval
namespace MOtie.Fixed.Eval
open Jet JetStat Finset
variable {P H U V X Y: Jet} {p h B C x y u v: ℝ}
structure Six where
  R: Fin 6 → Fin 6 → ℤ
  T: Fin 6 → Jet
  a: Fin 6 → ℕ
  z: ℤ
def Six.value (D: Six) (i: Fin 6): Jet:= (D.T i).cut.enlarge (D.a i)
def Six.den (D: Six) (s: ℕ) (H U V: Jet): Jet:=
  sumSix fun i => (yProj s 2 H U V i).mul (D.value i)
def Six.testE (D: Six) (P H U V: Jet):=
  linearTest D.R (matrixE H U V) (rhsE P H) D.T D.a && (D.den 2 H (num 0) (num 0)).pos
def Six.testT (D: Six) (P H U V: Jet):=
  linearTest D.R (matrixT H U V) (rhsT P H U V) D.T D.a && (D.den 3 H U V).pos
lemma Six.den_valid {D: Six} {v: Line 6} (e: At P H U V x y p h B C) (s: ℕ)
    (hv: ∀ i, (D.value i).Valid x y (v i)) :
    (D.den s H U V).Valid x y (denominator s h B C v):= by
  exact sumSix_valid (fun i => (yProj_valid e s 2 i).mul (hv i) e.hx e.hy)
lemma Six.edge_spec {D: Six} (e: At P H U V x y p h B C)
    (ht: D.testE P H U V = true) :
    Function.Surjective (edgeSys h B C) ∧
    ∃ v, edgeSys h B C v = edgeRight p h ∧ 0 < denominator 2 h 0 0 v ∧
        ∀ i, (D.value i).Valid x y (v i):= by
  obtain ⟨ht,hp⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨hs,v,he,hv⟩ := linear_spec e.hx e.hy (matrixE_valid e) (rhsE_valid e) ht
  exact ⟨hs.2,v,he,(Six.den_valid (D:=D) (zeroAt e) 2 hv).positive e.hx e.hy hp,hv⟩
lemma Six.triangle_spec {D: Six} (e: At P H U V x y p h B C)
    (ht: D.testT P H U V = true) :
    Function.Surjective (triSys h B C) ∧
    ∃ v, triSys h B C v = triRight p h B C ∧ 0 < denominator 3 h B C v ∧
        ∀ i, (D.value i).Valid x y (v i):= by
  obtain ⟨ht,hp⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨hs,v,he,hv⟩ := linear_spec e.hx e.hy (matrixT_valid e) (rhsT_valid e) ht
  exact ⟨hs.2,v,he,(Six.den_valid (D:=D) e 3 hv).positive e.hx e.hy hp,hv⟩
def position: ℕ → Fin 6 × Fin 6
  | 16 => (0,0)
  | 17 => (0,1)
  | 18 => (0,2)
  | 19 => (0,4)
  | 20 => (0,5)
  | 21 => (1,1)
  | 22 => (1,2)
  | 23 => (1,4)
  | 24 => (1,5)
  | 25 => (2,2)
  | 26 => (2,3)
  | 27 => (2,4)
  | 28 => (2,5)
  | 29 => (4,4)
  | 30 => (4,5)
  | _ => (5,5)
lemma locate (Q: Line 40) (j: Fin 40) (hj: 16 ≤ j.val ∧ j.val < 32) :
    stamp Q 2 (position j.val).1 (position j.val).2 = Q j:= by
  rcases j with ⟨j,hj'⟩
  change 16 ≤ j ∧ j < 32 at hj
  obtain ⟨lo,hi⟩ := hj
  interval_cases j <;> rfl
def Six.shift (D: Six) (s: ℕ) (H U V G: Jet) (j: Fin 40): Jet:=
  if 16 ≤ j.val ∧ j.val < 32 then
    let k:= position j.val
    (((D.value k.1).mul (D.value k.2)).mul ((D.den s H U V).inv D.z)).mul G
  else num 0
lemma Six.shift_valid {D: Six} (s: ℕ) {v: Line 6} {Q: Line 40} {G: Jet} {g: ℝ}
    (e: At P H U V x y p h B C) (hv: ∀ i, (D.value i).Valid x y (v i))
    (hp: (D.den s H U V).pos = true) (hg: G.Valid x y g) (ho: orderTwo Q)
    (hq: ∀ i j, stamp Q 2 i j = v i*v j/denominator s h B C v) (j: Fin 40) :
    (D.shift s H U V G j).Valid x y ((g • Q) j):= by
  rw [Pi.smul_apply,smul_eq_mul,mul_comm]
  unfold Six.shift
  split
  next h =>
    rw [← locate Q j h,hq]
    exact (((hv _).mul (hv _) e.hx e.hy).div (den_valid e s hv) D.z e.hx e.hy
      (margin_of_pos hp)).mul hg e.hx e.hy
  next h =>
    rw [ho j (by omega),zero_mul]
    exact valid_zero _ _
lemma joint_spec {E T: Six} {R: Jet} {L: ℝ} (a: At P H U V x y p h B C)
    (hr: R.Valid x y L) (hy: ∀ r < 3, markY 3 r h B C 1 ≠ 0)
    (he: E.testE P H U V = true) (ht: T.testT P H U V = true)
    (left: (R.sub (num 1)).pos ≠ true →
      ∀ Z: Line 40, (∀ j, (T.shift 3 H U V ((num 1).sub R) j).Valid x y (Z j)) →
        Residual false p h B C 1 Z)
    (right: ((num 1).sub R).pos ≠ true →
      ∀ Z: Line 40, (∀ j, (E.shift 2 H (num 0) (num 0) (R.sub (num 1)) j).Valid x y (Z j)) →
        Residual false p h B C L Z) :
    Joint p h B C L:= by
  obtain ⟨se,e,eqE,peq,ev⟩ := Six.edge_spec a he
  obtain ⟨st,t,eqT,ptq,tv⟩ := Six.triangle_spec a ht
  refine ⟨hy,se,st,e,t,eqE,eqT,peq,ptq,?_⟩
  rintro Q ⟨qo,qv⟩
  by_cases hL: 1 ≤ L
  · rw [max_eq_right hL, abs_of_nonneg (sub_nonneg.mpr hL)]
    refine right ?_ _ ?_
    · exact fun h => (not_lt.mpr hL)
        (sub_pos.mp (((valid_one _ _).sub hr).positive a.hx a.hy h))
    · exact Six.shift_valid (D:=E) 2 (zeroAt a) ev (Bool.and_eq_true_iff.mp he).2
        (hr.sub (valid_one _ _)) qo (fun i j => (qv i j).trans (if_pos hL))
  · have hl:= (lt_of_not_ge hL).le
    rw [max_eq_left hl, abs_of_nonpos (sub_nonpos.mpr hl),neg_sub]
    refine left ?_ _ ?_
    · exact fun h => (not_lt.mpr hl)
        (sub_pos.mp ((hr.sub (valid_one _ _)).positive a.hx a.hy h))
    · exact Six.shift_valid (D:=T) 3 a tv (Bool.and_eq_true_iff.mp ht).2
        ((valid_one _ _).sub hr) qo (fun i j => (qv i j).trans (if_neg hL))
end MOtie.Fixed.Eval
namespace MOtie.Fixed.Eval
open Jet JetStat Finset MOthree.Mark
variable {P H U V X Y R: Jet} {p h B C x y u v L: ℝ}
def denominatorJ (H: Jet) (i: ℕ):= (num 1).sub (H.scale i)
def qCheck (H: Jet):= (List.range 6).all fun i => decide (0 < (denominatorJ H i).margin)
def qStep (P H: Jet) (z: ℕ → ℤ): ℕ → Jet
  | 0 => num 1
  | i+1 => ((qStep P H z i).mul (P.sub (H.scale i))).mul ((denominatorJ H i).inv (z i))
def qJ (P H: Jet) (z: ℕ → ℤ) (i: ℕ):= qStep P H z (i-2)
lemma natScale (hh: H.Valid x y h) (i: ℕ): (H.scale i).Valid x y (i*h):= by
  rw [mul_comm]
  simpa using hh.scale i
lemma qJ_valid {z: ℕ → ℤ} (e: At P H U V x y p h B C) (hq: qCheck H = true)
    (i: ℕ) (hi: i ≤ 8): (qJ P H z i).Valid x y (qLaw p h i):= by
  simp only [qCheck,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hq
  unfold qJ qLaw
  have h0: i-2 ≤ 6:= by omega
  generalize i-2 = d at *
  induction d with
  | zero => rw [qStep,prod_range_zero]; exact valid_one _ _
  | succ j ih =>
    rw [qStep,prod_range_succ,← mul_div_assoc]
    exact ((ih (by omega)).mul (e.hp.sub (natScale e.hh j)) e.hx e.hy).div
      ((valid_one _ _).sub (natScale e.hh j)) (z j) e.hx e.hy (hq j (by omega))
def targetJ (P H R: Jet) (z: ℕ → ℤ) (a: Config): Jet:=
  let (u,i,j,k,l,m,n):= a
  let q:= qJ P H z
  (R.mul ((((q i).mul (q j)).add ((q k).mul (q l))).add ((q m).mul (q n)))).sub
    ((q u).scale 3)
lemma config_bound (i: Fin 23) :
    let (u,j,k,l,m,n,s):= counts i.val
    u ≤ 8 ∧ j ≤ 8 ∧ k ≤ 8 ∧ l ≤ 8 ∧ m ≤ 8 ∧ n ≤ 8 ∧ s ≤ 8:= by
  fin_cases i <;> decide
lemma targetJ_valid {z: ℕ → ℤ} (e: At P H U V x y p h B C)
    (hr: R.Valid x y L) (hq: qCheck H = true) (i: Fin 23) :
    (targetJ P H R z (counts i.val)).Valid x y (target p h L i):= by
  have hb:= config_bound i
  unfold target
  generalize counts i.val = t at *
  obtain ⟨u,j,k,l,m,n,s⟩ := t
  obtain ⟨hu,hj,hk,hl,hm,hn,hs⟩ := hb
  have q:= qJ_valid (z:=z) e hq
  exact (hr.mul ((((q j hj).mul (q k hk) e.hx e.hy).add
    ((q l hl).mul (q m hm) e.hx e.hy)).add
    ((q n hn).mul (q s hs) e.hx e.hy)) e.hx e.hy).sub (q u hu).thrice
def gramJ (H: Jet) (W Z: Fin 40 → Jet) (i: Fin 23): Jet:=
  total (rows i.val) fun a =>
    let j: Fin 40:= ⟨a.1%40,Nat.mod_lt _ (by decide)⟩
    ((powJ H (a.1/40)).scale a.2).mul ((W j).cut.add (Z j))
def center (W: Fin 40 → Jet) (x y: ℝ): Fin 40 → ℝ:=
  fun j => (W j).value x y
lemma gramJ_valid {Z: Fin 40 → Jet} {v: Fin 40 → ℝ} (e: At P H U V x y p h B C)
    (W: Fin 40 → Jet) (hz: ∀ j, (Z j).Valid x y (v j)) (i: Fin 23) :
    (gramJ H W Z i).Valid x y (gramMap h (center W x y + v) i):= by
  rw [gramMap_eval]
  apply total_valid
  intro a
  unfold exponent
  rw [← mul_assoc,mul_comm (a.2:ℝ)]
  exact ((powJ_valid e.hx e.hy e.hh _).scale _).mul
    ((valid_cut _ x y).add (hz _)) e.hx e.hy
def slotJ (W: Fin 40 → Jet) (l: FaceSel) (k: Fin 6): Jet:=
  if hk: rawSlot l k.val < 40 then (W ⟨_,hk⟩).cut else num 0
lemma slotJ_valid (W: Fin 40 → Jet) (x y: ℝ) (l: FaceSel) (k: Fin 6) :
    (slotJ W l k).Valid x y (stamp (center W x y) l.1 l.2 k):= by
  change (slotJ W l k).Valid x y
    (if hk: rawSlot l k.val < 40 then center W x y ⟨_,hk⟩ else 0)
  unfold slotJ
  split
  · exact valid_cut _ _ _
  · exact valid_zero _ _
def channelJ (s: ℕ) (H U V: Jet) (l: FaceSel) (W: Fin 40 → Jet): Jet:=
  sumSix fun i => (slotJ W l i).mul (yProj s l.1 H U V i)
lemma channelJ_valid (e: At P H U V x y p h B C)
    (s: ℕ) (l: FaceSel) (W: Fin 40 → Jet) :
    (channelJ s H U V l W).Valid x y (channel s h B C l (center W x y)):= by
  change (channelJ s H U V l W).Valid x y (act (center W x y) l.1 (markY s l.1 h B C) l.2)
  exact sumSix_valid (fun i => (slotJ_valid W x y l i).mul (yProj_valid e s l.1 i) e.hx e.hy)
end MOtie.Fixed.Eval
namespace MOtie.Fixed.Eval
open Jet JetStat Finset
variable {P H U V X Y R: Jet} {p h B C x y u v L: ℝ}
def nullJ (up: Bool) (H U V: Jet) (W: Fin 40 → Jet) (i: ℕ): Jet:=
  if up then channelJ 3 H U V (labelT i) W
  else if i < 12 then channelJ 2 H (num 0) (num 0) (labelT i) W
  else channelJ 3 H U V (labelJoint (i-12)) W
lemma dualJ_valid (e: At P H U V x y p h B C) (W: Fin 40 → Jet) (i: Fin 23) :
    (nullJ false H U V W i.val).Valid x y (jointNull h B C (center W x y) i):= by
  simp only [jointNull,nullJ,LinearMap.coe_mk,AddHom.coe_mk,Bool.false_eq_true,if_false]
  split
  · exact channelJ_valid (zeroAt e) 2 _ W
  · exact channelJ_valid e 3 _ W
lemma singleJ_valid (e: At P H U V x y p h B C) (W: Fin 40 → Jet) (i: Fin 14) :
    (nullJ true H U V W i.val).Valid x y (triangleNull h B C (center W x y) i):= by
  simp only [nullJ,if_true,triangleNull,LinearMap.coe_mk,AddHom.coe_mk]
  exact channelJ_valid e 3 (labelT i.val) W
structure Candidate where
  W: Fin 40 → Jet
  d: ℕ
  R: ℕ → IntBlock
def gramTest (P H R: Jet) (z: ℕ → ℤ) (Z: Fin 40 → Jet) (D: Candidate): Bool:=
  (List.finRange 23).all fun i =>
    decide (((gramJ H D.W Z i).sub (targetJ P H R z (counts i.val))).norm ≤ D.d)
def nullTest (up: Bool) (H U V: Jet) (D: Candidate): Bool:=
  (List.range (if up then 14 else 23)).all fun i =>
    decide ((nullJ up H U V D.W i).norm ≤ D.d)
def widen (up: Bool) (d: ℕ): ℕ:= ((if up then 15 else 40)*d+1)/2
def candidateTest (up: Bool) (P H U V R: Jet) (z: ℕ → ℤ) (Z: Fin 40 → Jet)
    (D: Candidate): Bool:=
  gramTest P H R z Z D && nullTest up H U V D && decide (diagBundle up D.R D.W (widen up D.d))
lemma norm_le {A: Jet} {s: ℝ} {d: ℕ} (hA: A.Valid x y s)
    (hx: |x| ≤ 1) (hy: |y| ≤ 1) (hd: A.norm ≤ d) :
    |s| ≤ (d:ℝ)/Jet.unit:=
  (hA.abs_le hx hy).trans (div_le_div_of_nonneg_right (by exact_mod_cast hd) Jet.unit_pos.le)
lemma widen_le (up: Bool) (d: ℕ) :
    beta up * ((d: ℝ)/Jet.unit) ≤ (widen up d:ℝ)/Jet.unit:= by
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ Jet.unit_pos.le
  have hu: (if up then 15 else 40)*d ≤ 2*widen up d:= by unfold widen; omega
  cases up
  · norm_num [beta] at *
    have h' : (40:ℝ)*d ≤ 2*widen false d:= by exact_mod_cast hu
    linarith
  · norm_num [beta] at *
    have h' : (15:ℝ)*d ≤ 2*widen true d:= by exact_mod_cast hu
    linarith
theorem candidate_spec {up: Bool} {D: Candidate} {z: ℕ → ℤ}
    {Z: Fin 40 → Jet} {v: Line 40} (e: At P H U V x y p h B C)
    (hr: R.Valid x y L) (hz: ∀ i, (Z i).Valid x y (v i))
    (hq: qCheck H = true) (ht: candidateTest up P H U V R z Z D = true) :
    Residual up p h B C L v:= by
  simp only [candidateTest,Bool.and_eq_true,decide_eq_true_eq,gramTest,
    nullTest,List.all_eq_true,List.mem_finRange,List.mem_range,true_implies] at ht
  refine ⟨center D.W x y,D.d / (Jet.unit:ℝ), div_nonneg (Nat.cast_nonneg _) Jet.unit_pos.le,?_,?_,?_⟩
  · intro i
    exact norm_le ((gramJ_valid e D.W hz i).sub (targetJ_valid (z:=z) e hr hq i))
      e.hx e.hy (ht.1.1 i)
  · cases up
    · exact fun i => norm_le (dualJ_valid e D.W i) e.hx e.hy (ht.1.2 i.val i.isLt)
    · exact fun i => norm_le (singleJ_valid e D.W i) e.hx e.hy (ht.1.2 i.val i.isLt)
  · intro w hw
    exact diagBundle_spec e.hx e.hy ht.2 (fun j => (hw j).trans (widen_le up D.d))
end MOtie.Fixed.Eval
namespace MOtie
abbrev Cell:= ℤ × ℤ × ℕ
def coversAt (cells: List Cell): ℕ → ℤ → ℤ → ℕ → Bool
  | 0, i, j, r => decide ((i,j,r) ∈ cells)
  | depth+1, i, j, r =>
    let s:= r/2
    decide ((i,j,r) ∈ cells) || (decide (r%2 = 0) &&
      coversAt cells depth (i-s) (j-s) s &&
      coversAt cells depth (i-s) (j+s) s &&
      coversAt cells depth (i+s) (j-s) s &&
      coversAt cells depth (i+s) (j+s) s)
def covers (cells: List Cell): Bool:=
  coversAt cells 43 (Jet.unit/2: ℕ) (Jet.unit/2: ℕ) (Jet.unit/2)
private theorem split_box {x: ℝ} {i: ℤ} {r: ℕ} (hr: r%2 = 0)
    (hx: |x - i| ≤ (r: ℝ)) :
    |x - ((i - ↑(r/2): ℤ): ℝ)| ≤ ((r/2: ℕ): ℝ) ∨
    |x - ((i + ↑(r/2): ℤ): ℝ)| ≤ ((r/2: ℕ): ℝ):= by
  have he: (r: ℝ) = ((r/2: ℕ): ℝ) + ((r/2: ℕ): ℝ):= by
    exact_mod_cast (show r = r/2 + r/2 by omega)
  rw [abs_le] at hx
  rw [Int.cast_sub,Int.cast_add,Int.cast_natCast]
  rcases le_total x (i: ℝ) with h|h
  · left; rw [abs_le]; constructor <;> linarith
  · right; rw [abs_le]; constructor <;> linarith
private theorem cover_hit {cells: List Cell} {x y: ℝ} (d: ℕ) (i j: ℤ) (r: ℕ)
    (hc: coversAt cells d i j r = true) (hr: 0 < r)
    (hx: |x - i| ≤ (r: ℝ)) (hy: |y - j| ≤ (r: ℝ)) :
    ∃ c ∈ cells, 0 < c.2.2 ∧ |x - c.1| ≤ (c.2.2: ℝ) ∧ |y - c.2.1| ≤ (c.2.2: ℝ):= by
  induction d generalizing i j r with
  | zero =>
    exact ⟨(i,j,r),of_decide_eq_true hc,hr,hx,hy⟩
  | succ d ih =>
    simp only [coversAt,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases hc with hm|⟨⟨⟨⟨he,h00⟩,h01⟩,h10⟩,h11⟩
    · exact ⟨(i,j,r),hm,hr,hx,hy⟩
    have hs: 0 < r/2:= by omega
    rcases split_box he hx with a|a <;> rcases split_box he hy with b|b
    · exact ih _ _ _ h00 hs a b
    · exact ih _ _ _ h01 hs a b
    · exact ih _ _ _ h10 hs a b
    · exact ih _ _ _ h11 hs a b
private theorem full_box (x: ℝ) (hx: x ∈ Set.Icc (0: ℝ) 1) :
    |(Jet.unit: ℝ)*x - (↑(↑(Jet.unit/2: ℕ): ℤ): ℝ)| ≤ (↑(Jet.unit/2: ℕ): ℝ):= by
  rw [Int.cast_natCast,abs_le]
  obtain ⟨a,b⟩ := hx
  norm_num [Jet.unit]
  constructor <;> linarith
private theorem param_box {x: ℝ} {i: ℤ} {r: ℕ} (hr: 0 < r)
    (hx: |(Jet.unit: ℝ)*x - i| ≤ (r: ℝ)) :
    ∃ a: ℝ, |a| ≤ 1 ∧ x = ((i: ℝ) + r*a)/Jet.unit:= by
  have hr' : 0 < (r: ℝ):= by exact_mod_cast hr
  refine ⟨(Jet.unit*x - i) / r,?_,?_⟩
  · rw [abs_div,abs_of_pos hr',div_le_one hr']
    exact hx
  · rw [mul_div_cancel₀ _ hr'.ne',eq_div_iff (by norm_num [Jet.unit]: (Jet.unit:ℝ) ≠ 0)]
    ring
theorem cover_range {cells: List Cell} (hc: covers cells = true) (x y: ℝ)
    (hx: x ∈ Set.Icc (0:ℝ) 1) (hy: y ∈ Set.Icc (0:ℝ) 1) :
    ∃ c ∈ cells, ∃ a b: ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧
      x = ((c.1: ℝ) + c.2.2*a)/Jet.unit ∧ y = ((c.2.1: ℝ) + c.2.2*b)/Jet.unit:= by
  unfold covers at hc
  obtain ⟨c,hm,hr,hx',hy'⟩ :=
    cover_hit _ _ _ _ hc (by decide) (full_box x hx) (full_box y hy)
  obtain ⟨a,ha,he⟩ := param_box hr hx'
  obtain ⟨b,hb,hf⟩ := param_box hr hy'
  exact ⟨c,hm,a,b,ha,hb,he,hf⟩
end MOtie
namespace MOtie.Fixed.Eval
open Jet JetStat Finset
variable {P H U V X Y R: Jet} {p h B C x y u v L: ℝ}
def hInput (up: Bool) (Y: Jet): Jet:=
  if up then Y.divNat 12 else Y.mul (rat 56 1000)
def pInput (up: Bool) (X H: Jet): Jet:=
  if up then (((rat 126 1000).sub (H.divNat 4)).mul ((num 1).sub X)).add (X.divNat 6)
  else ((rat 106 1000).add (X.divNat 50)).sub (H.divNat 4)
lemma hInput_valid (up: Bool) (hx: |x| ≤ 1) (hy: |y| ≤ 1) (hv: Y.Valid x y v) :
    (hInput up Y).Valid x y (cap up v):= by
  cases up
  · have he: (rat 56 1000).Valid x y (7/125):= by
      have hw:= valid_rat 56 hx hy (d:=1000) (by decide)
      norm_num at hw ⊢
      exact hw
    simpa only [hInput,cap,Bool.false_eq_true,if_false] using hv.mul he hx hy
  · simpa [cap,hInput] using hv.divNat hx hy (d:=12) (by decide)
lemma pInput_valid (up: Bool) (hx: |x| ≤ 1) (hy: |y| ≤ 1)
    (hu: X.Valid x y u) (hh: H.Valid x y (cap up v)) :
    (pInput up X H).Valid x y (tiling up u v):= by
  have hs:= hh.divNat hx hy (d:=4) (by decide)
  cases up
  · have hz:= valid_rat 106 hx hy (d:=1000) (by decide)
    simpa [pInput,tiling] using (hz.add (hu.divNat hx hy (d:=50) (by decide))).sub hs
  · have hz:= valid_rat 126 hx hy (d:=1000) (by decide)
    simpa [pInput,tiling] using
      ((hz.sub hs).mul ((valid_one _ _).sub hu) hx hy).add (hu.divNat hx hy (d:=6) (by decide))
inductive Evidence where
  | direct (D: Candidate)
  | joint (E T: Six) (left right: Candidate)
def verifyEvidence (up: Bool) (P H U V R: Jet) (z: ℕ → ℤ) (data: Evidence): Bool:=
  match data with
  | .direct D => up && candidateTest true P H U V R z (fun _ => num 0) D
  | .joint E T left right =>
    (!up) && E.testE P H U V && T.testT P H U V &&
      ((R.sub (num 1)).pos ||
        candidateTest false P H U V (num 1) z (T.shift 3 H U V ((num 1).sub R)) left) &&
      (((num 1).sub R).pos ||
        candidateTest false P H U V R z (E.shift 2 H (num 0) (num 0) (R.sub (num 1))) right)
lemma verifyEvidence_spec {up: Bool} {z: ℕ → ℤ} {data: Evidence}
    (e: At P H U V x y p h B C)
    (hr: R.Valid x y L) (hq: qCheck H = true)
    (h1: up = false → ∀ r < 3, markY 3 r h B C 1 ≠ 0)
    (ht: verifyEvidence up P H U V R z data = true) :
    if up then Residual true p h B C L 0 else Joint p h B C L:= by
  cases data with
  | direct D =>
    obtain ⟨rfl,hd⟩ := Bool.and_eq_true_iff.mp ht
    exact candidate_spec e hr (v:=0) (fun _ => valid_zero _ _) hq hd
  | joint E T left right =>
    simp only [verifyEvidence,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at ht
    obtain ⟨⟨⟨⟨hup,he⟩,ht⟩,hl⟩,hr'⟩ := ht
    subst up
    refine joint_spec e hr (h1 rfl) he ht ?_ ?_
    · intro hs Z hz
      exact candidate_spec e (valid_one _ _) hz hq (hl.resolve_left hs)
    · intro hs Z hz
      exact candidate_spec e hr hz hq (hr'.resolve_left hs)
structure Seed where
  b0: Jet
  c0: Jet
  ma: ℤ
  mb: ℤ
  mc: ℤ
  md: ℤ
  zm: ℤ
  zq: ℕ → ℤ
def regularTest (up: Bool) (X Y P H U V: Jet) (s: Seed) (a: Evidence): Bool:=
  (P.add H).pos && (P.add (H.scale 2)).pos && (insideJ H U V).pos &&
  (mJ P H U V).pos && closeTest up X Y H U V && qCheck H &&
  verifyEvidence up P H U V (ratioJ P H U V s.zm) s.zq a
def Rich (up: Bool) (u v p h: ℝ): Prop:=
  ∃ B C L: ℝ, 0 < triMoment p h 1 B C 2 ∧
    L = triMoment p h 1 B C 4 / (triMoment p h 1 B C 2)^2 ∧
    0 < 1+2*h*B+2*h^2*C ∧ L • triangleM p h B C - triangleT p h B C = 0 ∧
    (∀ r < 4, markY 3 r h B C 0 ≠ 0) ∧ Close up u v h B C ∧
    (if up then Residual true p h B C L 0 else Joint p h B C L)
lemma Rich.localize {up: Bool} (hr: Rich up u v p h): Local up u v p h:= by
  obtain ⟨B,C,L,hm,hL,_,h⟩ := hr
  exact ⟨B,C,L,Or.inr ⟨B,C,hm,hL⟩,h⟩
lemma regular_spec {up: Bool} {s: Seed} {a: Evidence}
    (e: At P H U V x y p h B C) (hu: X.Valid x y u) (hv: Y.Valid x y v)
    (hf: Stat.f₁ p h B C = 0) (hg: Stat.f₂ p h B C = 0)
    (ht: regularTest up X Y P H U V s a = true) :
    Rich up u v p h:= by
  simp only [regularTest,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨⟨h1,h2⟩,hi⟩,hm⟩,hclose⟩,hq⟩,hw⟩ := ht
  have h1' := ((e.hp.add e.hh).positive e.hx e.hy h1).ne'
  have h2' := ((e.hp.add e.hh.twice).positive e.hx e.hy h2).ne'
  have he:= e.mJ.positive e.hx e.hy hm
  have hr:= e.ratio s.zm hm
  obtain ⟨hc,h0,ha⟩ := closeTest_spec e hu hv hclose
  refine ⟨B,C,_,?_,?_,e.inside hi,Stat.gradient_zero p h B C he hf hg,h0,hc,
    verifyEvidence_spec e hr hq ha hw⟩
  · rwa [← Stat.m_eq p h B C h1' h2']
  · rw [← Stat.m_eq p h B C h1' h2',← Stat.t_eq p h B C h1' h2']
def checked {α: Type} (o: Option α) (f: α → Bool): Bool:=
  match o with
  | none => false
  | some a => f a
lemma checked_spec {α: Type} {o: Option α} {f: α → Bool} (ht: checked o f = true) :
    ∃ a, o = some a ∧ f a = true:= by
  cases o with
  | none => contradiction
  | some a => exact ⟨a,rfl,ht⟩
def pointCore (up: Bool) (X Y P H: Jet) (s: Seed) (a: Evidence): Bool:=
  checked (critical P H s.b0 s.c0 s.ma s.mb s.mc s.md)
    (fun t => regularTest up X Y P H t.1 t.2 s a)
def pointTest (up: Bool) (X Y: Jet) (s: Seed) (a: Evidence): Bool:=
  pointCore up X Y (pInput up X (hInput up Y)) (hInput up Y) s a
lemma point_core {up: Bool} {s: Seed} {a: Evidence}
    (hx: |x| ≤ 1) (hy: |y| ≤ 1) (hu: X.Valid x y u) (hv: Y.Valid x y v)
    (hp: P.Valid x y p) (hh: H.Valid x y h)
    (ht: pointCore up X Y P H s a = true) :
    Rich up u v p h:= by
  obtain ⟨t,hr,hw⟩ := checked_spec ht
  obtain ⟨B,C,hb,hc,hf,hg⟩ := critical_spec (U:=t.1) (V:=t.2) hx hy hp hh hr
  exact regular_spec ⟨hx,hy,hp,hh,hb,hc⟩ hu hv hf hg hw
lemma point_spec {up: Bool} {s: Seed} {a: Evidence}
    (hx: |x| ≤ 1) (hy: |y| ≤ 1) (hu: X.Valid x y u) (hv: Y.Valid x y v)
    (ht: pointTest up X Y s a = true) :
    Rich up u v (tiling up u v) (cap up v):= by
  have hh:= hInput_valid up hx hy hv
  have hp:= pInput_valid up hx hy hu hh
  exact point_core hx hy hu hv hp hh (s:=s) (a:=a) ht
def cellTest (up: Bool) (c: Cell) (s: Seed) (a: Evidence): Bool:=
  pointTest up (varX c.1 c.2.2) (varY c.2.1 c.2.2) s a
def Solved (up: Bool) (c: Cell): Prop:=
  ∃ (s: Seed) (a: Evidence), cellTest up c s a = true
end MOtie.Fixed.Eval
end
section
namespace MOtie.Fixed.Eval
def activeBox (up: Bool) (c: Cell): Prop:=
  let U: ℤ:= Jet.unit
  let m: ℤ:= if up then 1 else 7
  let b: ℤ:= if up then 12 else 125
  let t: ℤ:= if up then 1500 else 500
  let a: ℤ:= if up then 189 else 53
  let f: ℤ:= if up then 61 else 10
  let g: ℤ:= if up then 375 else 125
  let j: ℤ:= if up then 375 else 0
  ∃ D K: ℤ, 2 ≤ K ∧ 6*K ≤ D ∧ D ≤ 9*K+2 ∧
    (c.2.1-c.2.2)*(m*D) ≤ b*U ∧ b*U ≤ (c.2.1+c.2.2)*(m*D) ∧
    (c.1-c.2.2)*(f*D+j) ≤ t*U*K+g*U-a*U*D ∧
    t*U*K+g*U-a*U*D ≤ (c.1+c.2.2)*(f*D+j)
private theorem within {i: ℤ} {r: ℕ} {x u: ℝ} (hx: |x| ≤ 1)
    (hu: u = ((i:ℝ)+r*x)/Jet.unit) :
    (i:ℝ)-r ≤ (Jet.unit:ℝ)*u ∧ (Jet.unit:ℝ)*u ≤ (i:ℝ)+r:= by
  rw [hu,mul_div_cancel₀ _ Jet.unit_pos.ne']
  rw [abs_le] at hx
  exact ⟨by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (sub_nonneg.mpr hx.1)],
    by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (sub_nonneg.mpr hx.2)]⟩
private theorem scaled {i: ℤ} {r: ℕ} {x u: ℝ} (hx: |x| ≤ 1)
    (hu: u = ((i:ℝ)+r*x)/Jet.unit) (w b: ℤ)
    (hw: 0 ≤ w) (e: (w:ℝ)*u*Jet.unit = b) :
    (i-r)*w ≤ b ∧ b ≤ (i+r)*w:= by
  obtain ⟨hu₀,hu₁⟩ := within hx hu
  have hw' : 0 ≤ (w:ℝ):= by exact_mod_cast hw
  rw [show (w:ℝ)*u*Jet.unit=Jet.unit*u*w by ring] at e
  have l:= mul_le_mul_of_nonneg_right hu₀ hw'
  have r' := mul_le_mul_of_nonneg_right hu₁ hw'
  rw [e] at l r'
  exact ⟨by exact_mod_cast l, by exact_mod_cast r'⟩
theorem active_of_slice {up: Bool} {c: Cell} {x y u v: ℝ}
    (hx: |x| ≤ 1) (hy: |y| ≤ 1)
    (hu: u = ((c.1:ℝ)+c.2.2*x)/Jet.unit)
    (hv: v = ((c.2.1:ℝ)+c.2.2*y)/Jet.unit)
    (D K: ℤ) (hk: 2 ≤ K) (hd: 6*K ≤ D) (hd' : D ≤ 9*K+2)
    (hh: (D:ℝ)*cap up v = 1) (hp: (D:ℝ)*tiling up u v = K): activeBox up c:= by
  have h: 0 ≤ D:= by omega
  let U: ℤ:= Jet.unit
  refine ⟨D,K,hk,hd,hd',?_⟩
  cases up
  · simp only [tiling,cap,Bool.false_eq_true,if_false] at hh hp ⊢
    have e:= scaled hy hv (7*D) (125*U) (by omega) (by
      dsimp only [U]
      push_cast
      linear_combination (125*(Jet.unit:ℝ))*hh)
    exact ⟨e.1,e.2,scaled hx hu _ _ (by omega) (by
      push_cast
      linear_combination (500*(Jet.unit:ℝ))*hp + (125*(Jet.unit:ℝ))*hh)⟩
  · simp only [tiling,cap,if_true] at hh hp ⊢
    have e:= scaled hy hv (1*D) (12*U) (by omega) (by
      dsimp only [U]
      push_cast
      linear_combination (12*(Jet.unit:ℝ))*hh)
    exact ⟨e.1,e.2,scaled hx hu _ _ (by omega) (by
      push_cast
      linear_combination (1500*(Jet.unit:ℝ))*hp + (375*(1-u)*(Jet.unit:ℝ))*hh)⟩
def Relevant (up: Bool) (c: Cell): Prop:= activeBox up c → Solved up c
def Slices (up: Bool): Prop:=
  ∀ u v: ℝ, u ∈ Set.Icc (0:ℝ) 1 → v ∈ Set.Icc (0:ℝ) 1 →
    ∀ D K: ℤ, 2 ≤ K → 6*K ≤ D → D ≤ 9*K+2 →
    (D:ℝ)*cap up v = 1 → (D:ℝ)*tiling up u v = K →
    Rich up u v (tiling up u v) (cap up v)
open MOtie.Jet in
theorem cells_to_slices {up: Bool} {cells: List Cell} (hc: covers cells = true)
    (hs: ∀ c ∈ cells, Relevant up c): Slices up:= by
  intro u v hu hv D K hk hd hd' hh hp
  obtain ⟨c,hc',x,y,hx,hy,hu',hv'⟩ := cover_range hc u v hu hv
  have yes: activeBox up c:= active_of_slice hx hy hu' hv' D K hk hd hd' hh hp
  obtain ⟨s,a,ht⟩ := hs c hc' yes
  have hX: (varX c.1 c.2.2).Valid x y u:= by
    rw [hu']
    simpa only [Int.cast_natCast] using valid_varX c.1 c.2.2 x y
  have hY: (varY c.2.1 c.2.2).Valid x y v:= by
    rw [hv']
    simpa only [Int.cast_natCast] using valid_varY c.2.1 c.2.2 x y
  exact point_spec hx hy hX hY ht
end MOtie.Fixed.Eval
end
section
namespace MOtie
def wideGroup (b: ℕ): ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, w => w % (2^b) + (wideGroup b n (w >>> b) <<< 128)
def wideRows (t: ℕ): ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | n+1, d, h, w =>
    let b:= h % (2^t)
    let c:= if b = 0 then 0 else wideGroup b d w
    c + (wideRows t n (d+1) (h >>> t) (w >>> (d*b)) <<< 896)
def trialWord (shift bits: ℕ): Jet:=
  let t:= 5 + bits%2
  let w:= wideRows t 7 1 (bits >>> 1) (bits >>> (1+7*t))
  let v:= (w >>> 1) &&& Packed.inputMask
  let flags:= w &&& (Packed.inputMask / (2^61-1))
  let n:= v &&& (flags * (2^61-1))
  Jet.word ((v - n) <<< shift) ((n + flags) <<< shift) 0
end MOtie
namespace MOtie.Fixed.Eval
def trial (s b c bits: ℕ): Seed:=
  let word i:= (bits >>> (27*(i:ℕ)))%2^27
  let M i:= readSigned 19 (word i)
  ⟨trialWord s b,trialWord s c,M 0,M 1,M 2,M 3,readSigned 22 (word 4),fun i => readSigned 22 (word (i+5))⟩
def sixlit (r: ℕ) (t a: List ℕ) (z: ℤ): Six:=
  ⟨unpackMatrix 31 r,fun j => trialWord 18 (t[j.val]?.getD 0),fun j => a[j.val]?.getD 0,z⟩
def cand (up: Bool) (s: ℕ) (t: List ℕ) (d b: ℕ): Candidate:=
  ⟨fun i => trialWord s (t[i.val]?.getD 0),d,unpackSpin up b⟩
def unused: Candidate:= cand false 0 [] 0 0
private theorem hi0: Relevant true (1099511627776,1099511627776,1099511627776):= fun _ => ⟨(trial 17 0x4002ea5101a90dd8844cae46fc8532eb6dd7734901d380811004cb8578 0x20001de60c20110d6e458a752e89934575c0492ee12d2efc24008cb8578 0x20db098415c990820820102b1dc202ae4040000002ebb9418f6c4a2c85a500c43c504397e5),(.direct (cand true 18 [0x940188b810f68a602966f5626334800004763e4,0x2a0072531c0cd4143fef723c0252e1e0006763e6,0x18009d011198241ad5184ce6cf00046535c,0x1980016aab3e061b6254f459e9e3e876b0000886428,0xc00c6e8189f972a78048a938000664b52,0x2012e140afcb00848de0f4cb0ae0004653a0,0x12e012b59686937b2b17fbd06937ff4000675be4,0x1cc0012c61684952ba5209b7cefb43f000685ba4,0x22d087e94e60896e9137aef55124664ec000876426,0x130154b946a7300273dbe150408000465362,0x441d47350116d165e0176344dab68000465be8,0xa900511e70731aa80be94c2e5ae17cb420008963e4,0x3208250869d0524117714299000000475322,0x289000487701ea6f49a59359fc1d49177a72000a9646a,0x2e03cc1e00377222bd0cda24740858000475be6,0x654800aea240d8841c98ba5082000065be4,0x19d0074548085206a90d501c2a1a8294f549407ca0006a852a,0x110013eb616004a4b523f0134bd60639bf1d0006874e8,0x34a008cf383e50486c34376df040d3ad000885c20,0x6101af9125bdfe5209322e8bc9000664b60,0x604010db02cad871283b9ec2be1f00087535c,0x8c05448513fd1a99311802be2694bf8000684ca8,0x3001a41201a33b2a102a93926af69000475be4,0x13052979879538dee8f6f78f050004652e2,0x42040b845e6a30eb69ab41383ab220006753e4,0x23028a525eedb26470b5aa2d2da41a40000675c6c,0x57000b35454b430312549fe00e7c87b72d0008963e6,0x2401cb905b41606f00f9ce84f31e000455be6,0x4c08d6aa0d88f89ed9ded5aa1c40000465ba4,0x902b61c0659850464abd24696c2c2000465c26,0x260a52d31809397be3aed8a4f000465318,0xc40e23386d0c9540d57a0fc54745e0006753e6,0x4f014413a8f4fd101981c20f48a4fd0769e0006864ae,0x3082f9f91ce5ec6eb38c6722a5216700066542c,0xe1029ac8223da53ab0db9f523d63b1000675ba8,0x4673a686ae44573712b50a7ec60002553e8,0x170e7d88d43337151d3625b62fe94e000465c28,0x643279874bb434087f980174c510004653a4,0x2000460a8880fee0f484be09c8354b914bc00068646a,0x209612808572c9c39009aa50b780d1000276424] 71760772 0x2501806092050903301a0e00c05cca0c019040dc0d4351682a141e80c041104dd510350d4161f81e0b07a090ee9105d09c980a4c4da0003e0a)),by decide +kernel⟩
private theorem hi1: Relevant true (1099511627776,3298534883328,1099511627776):= fun _ => ⟨(trial 17 0x120001405e181b8fdf7059cb3770ced6ccb83f2b4cb6bd6f9589008eb8578 0x20001f70142310af465b0adaaf9716dbf715294669ad6565ce008cb8578 0x22b63c84444440864b8a1084210208208040000003012141afa4e62fc68b00eeb1904a3fc3),(.direct (cand true 18 [0x9601a90850fca3c0616ebdadd39f4c0004763e4,0xa901c9a4902d5cc15d9fa446d35ab2c000676426,0x30017b4222f5d885f072f9e07100046535e,0x17a0005ecd4e061cf06c94414b69890058000886428,0x620c87c100b844b6f5c82c3b9d00066535c,0x4012885816d5da1618232b7504220004753a2,0x8f00135758037d0e86fb1a7a8804065e0008763e6,0x1cc0096d11985367bf0a1d39427f6ad000685ba4,0x23e084c436b006c7e3196b0df5fe8724b2000886426,0x2e02da1386e45606702a4ddd414e000465ba2,0x4c1d87b703e82d83e0406ac0e2bf2000465be8,0xc9005116c8870f22496259a243e5ac9532000896be6,0x184080d388a386a52df8971dab44000675322,0x28d000083c02ba6a41572a5ed39f74da5dc0000a9646a,0xaa01ed21040810e02611252a0a4902a0006763e6,0x65c900c0a7d0fa9b08bdb2dfdc000065be4,0x19d0084988886a075d1f2820561c42d721995bdbc0006a852a,0x110013ec81a00123bb29e81335da8d5a0c150006874e8,0x71c819c718b493abfb28788bd8f14765000885c22,0x308068610d1be3181a3c2e44aded000675360,0x1830005fb1153f3beca1bf7e4fa9000874b5e,0x6602a1470be305256d13912bdae9e0160006854a8,0x7001d4b281aba932f05ed020eab19000475be4,0x5c1507272558244b2ec39980f0004652a2,0x8c0a1748dd447ae915dc819344fd00006753e6,0x25028c6072fc352520bd513068a7000c000675c6c,0xb6801a7aa49b072e95b2a7f4ee26a8adb30008963e8,0x240091d185a4960d70c4a13c57678000465be6,0x4c09276c0ee9f0bb5d6cfb5a5382000465ba4,0x9019007826d5bf83a51522aef7fabe000475c26,0x130641a9cde568eed2b27a987800046535a,0xcc1027909db46f56d82990ca52ac00006753e6,0x34b0174f4c9457e01c207c74b88b3ed4c0c60008864ae,0x3881726917dfce29236e8e7d8a6cb1300067542c,0xf30323dc2e4e2d2b52ca2ff65dcd61000675ba8,0x983a294898b6055f7ea3190b554e0004653e8,0x2e1146822ae4776387d200d2811a52c000475c2a,0x308433c8b603fb5602a39cf7572d0006653a4,0x18002d864540673424505ef24303da3c5dbe000686c6a,0x300c732c1076334c4302312b07775f7000476424] 71861787 0x45013026224088881800501800b02f2fc1581881c344194328b00a0279d20420f61ece7a500ce19c140f207814875040398fe851841244174c05a004c788b)),by decide +kernel⟩
private theorem hi2: Relevant true (3298534883328,1099511627776,1099511627776):= fun _ => ⟨(trial 19 0xb1c0160fbe0f4b35a5bd1a8e69872228f575be30008974f4 0x2e001c12bc8f8acaa0f91b9e1d591c64b54eb1a0008974f4 0x20db098415c990820820102b1dc202ae4040000002f06c6192cf862ca01500cc2ea043df03),(.direct (cand true 20 [0x58a21b2100262315faf942000055360,0x80a44c2346832d0a386985ac000255362,0xf057e22bce829a2d000033ad8,0x1804bee052423ed67c8bca67f60004553a4,0x21a077d720945e2d6000043314,0x1b98373189295117345800004431c,0x30283588ebb18e648e4cfe82000454b60,0x10007e587c475e8eb1c7f677000454b20,0x4030780f59d06af114dede8800004553a2,0x1419246a0747b3f1509e00004431e,0x255d0394d278c54edb9736000044b64,0x24041e01d148e7bdaaf4da9cab6000475360,0x9b8e266dcdfa326af6000043ade,0x840001306a51ce4dd7fc228065e680006753e6,0x300807dbc2c514a50525bc000054b62,0x9480c4910da570a62a80e000044b60,0x2501a191c241e682603c31dd329016a30da0004874a8,0x4002980c0510e64bc1b47a76dd16d1000466466,0x12008c02bda5701b9fff4472a00046439e,0x11a13f06c4c3c09859000043ada,0x8002904af60f03dfceef0004542d0,0x5f0a4f0d28447b2b5f3b02a000054424,0x19a832b023c6a1601d57f000044b60,0x449489eae9073ce725000043a9e,0x831660222a6603a8efc0000044360,0x451d6faec35af223110964fc000244be8,0x300a1bb01ba5104eaf5549cf9b000465362,0xcc1d7803c819c8d597e000034362,0x26b642ee7f882b1c9f72000044320,0x4c10725f8494312585d5a6000044ba2,0x8925a354d91497374000043ad4,0x1010101cf4836596137d2ec4000454362,0x2331735707492b05608fa73909000025542a,0x39c3e7b254c96e8a88f87d0000443a8,0xa78c9ba643f26b3f70f1000044324,0x9aa929e3dd88273ab450000034364,0x2324abd6e24efc0acd426c0000044ba6,0x9e04eab4d1bef19e2270000442e0,0x1004428607d84684f7e503a1e37420004653e6,0x12e6004d59878271c84329630000553a2] 194954433 0x48204241091a08201033018182381428c0c29b060e1c7a60a1411008107043118585240cc6400787)),by decide +kernel⟩
private theorem hi3: Relevant true (3298534883328,3298534883328,1099511627776):= fun _ => ⟨(trial 19 0xb2481607d613cb7ba6754d0ec44f36edf65f2a10008974f4 0x6e84200cd2940b28a1f14d9e7519309436334120008974f4 0x22b63c84444440864b8a1084210208208040000003068561b381e22fe25c80f7c6204a887b),(.direct (cand true 20 [0xc244384d40ccb4b4e91d26000055362,0x2029730854111aa9c41d5af0c0002553a2,0x12c0b7262d20a25facd00004431a,0x18010952042885056c29efa95340004653a4,0x4047c0365b287d0ecdd1000443b18,0xd2301f904187013124c9a000054b1e,0x60548b93dbe40d5f22fd2718000454b62,0x2404588d128df3d2ee44708db000464b22,0x180f1741d3a4125ffab74a269e0004553a4,0x152a287d035114d763b000004431e,0x255e0999d3d8f954abbaa8000044b64,0x24041e42318105df2dbcf99f708000475360,0x224069cf919292a3730c0000542de,0x8c0005709a51d162d923a61f722e80006753e6,0x8191401c4002854fac794f4a000255362,0x9880d8a80fabe0cd4d0a6000044b60,0x2501a39342c20e8b004591fccad368b273e0004874a8,0x40029a0c0490425841aadafb8d4cc5000466466,0x12008d049dc05281f6f00d29a0000464bdc,0x27c29e8f0aa75ca26b000043adc,0x8000c04bf81a04be61a97000454314,0x909b02d390e8c4c02b5b3d50c000454424,0x19ec34c72b483d315ce11000044b60,0x8d68b118e6b4b9e6ff00004425e,0x8103d3055356b07791894000054362,0x44541b0cfd3d312834e2a2584000254be8,0x600928670435aa85dd8b4da0607000475364,0x21487d0a09cbd20817e78000044b62,0x145b1320c9799ed10b18e000044b20,0x9c60f8d9082c1a57c22a16000044ba4,0x235a7cf98729340e46000043ad8,0x1010142d9494763d95bd5e06000454362,0xc3bdd56083d9971c44927b4a13000045542a,0x201b605ff8270d8ae9de960f70004543a8,0x4026c8a2e8bac3c8733f8fe9000454b24,0x9baa8b64bec12c8aecd4000034364,0x2bb4b25a231fb78c5449c3a000044ba6,0x29a14ad144277899e829000044320,0x802c1c5026c0a7063c42843cf0742000465be6,0x136600798e890210d3e332790000553a2] 176442688 0x48204240891804181033018182341428c0c299060a147a40a1410e081070430f0483240cc5204707)),by decide +kernel⟩
private theorem hi4: Relevant true (1099511627776,5497558138880,1099511627776):= fun _ => ⟨(trial 19 0x126880d0e6301ccb8dc70daeae6adf655c76a227d000aa74f4 0x3f8414102291d8b4ac279aede1dd55e773674ab80008a74f4 0x24ca59047711e08ad8f210e10e020db0984000000317c2e1d329ce33577f811eba50519e4d),(.direct (cand true 18 [0x4b02e4a448825f90569db040ce41200000476426,0x1d00c5f4b0296921d1a054533262b20000476426,0xc000e661115e44828da4c39a2df0006653a0,0x15a00254e96205de56883429ad1e698704000886428,0xc40a4b48106d4fa85e6f1fdf8eb00067535e,0x2009503009ea4da1bdf623c8172e4000475ba2,0x93400d0932a43bd49c913374b1d849ab40008863e6,0xc18019adf1d832a01c904677621c3baf0008863a6,0x1278c2e7a3de812920e213b24d70c97eb34000886c26,0x2e014662487554a10f1ee61098572000475ba2,0x4c10710da09a9c9a4610f73b4eae56000475be8,0x32c01441c827443ca35a0d38474807d6e36000896c26,0x610200de2aa81b9a152b1a85cf92000675362,0x14780020fe121d49a872a91263a4215f5d679c000aa6c6a,0xaa01f4370c01d3e41b514db33451a0c0006763e6,0x10076c902d52e0120b460e87b8758000465be4,0x18f0084e08d8820821321824b61e321972ad791260006a852a,0x110033ed81e002e2c13068133bdef53a58ed0006874e8,0x724819efd8f481c97ea08157ca51c46b000885c22,0x39806bec1121ed5a7a792948d389000675360,0x3060004b283251aa57f1967115667900088539e,0x214067f68e672d4d1f15e12b90ea85b40008754a8,0xe003eb2601ba108f5449ec3cea3870004763a4,0x5c0a551c92d1cc54a57116197e3000475322,0xcc0c1b991dc894ffd89f0083509960006753e6,0xa502906e870b38b5eec57133d62a056a000675c6c,0x2da006a23027e21dc58f6b866779069b293000896428,0x2600c27205a53e163176a6235ff64000465be6,0x1701184534422d236f429d25aa922a000475be4,0xb81d38e843b681c044b0de64f294e0e000476428,0x5c0e5504940da44abc26ce4491600047535e,0xcc1027e8de7449725b3111835f7ee0006753e6,0x36c01a60659a60e17a2b9cd10489b5d962e00008864ae,0x7981b7751df3c69c0ba8fe7f9a890c100067542c,0x1c180ebfd8f986de7091682cbf1e2d29000875be8,0xb842abcaae3f66b7d0138e0c3eec0004653e8,0x15c2a9d44735645012ac0778f29d38f7000047646a,0x184147f0079e89ba72042ac03f55ed000675ba4,0x100221dc3a320787c15b83b620c808f3604452000886cac,0xb00822458109fbb244e045831eb75c41000486424] 60177222 0x2081004080038802d00e0a80a05cb409817030c60c43115828131c20583b0ecf1440310c4101d01e09070070e07084706c8a0ccbc9781e3a8a)),by decide +kernel⟩
private theorem hi5: Relevant true (1099511627776,7696581394432,1099511627776):= fun _ => ⟨(trial 17 0x1700024e92300f43567a895cbe9f2a4df943b22f37e77bde2f03b008ec8578 0x610080c9942c1583ea704970bc3b19c1f85f9e7fd7705edd6594200cec8578 0x27223e04aed4508fb82411422842135f78400000032fb821fa65c637422d81551fa059ca81),(.direct (cand true 18 [0x4f04f4c478886e30839fc64da748cf0000476426,0x1d0031478c029757258a0fb611b6adce000486426,0x600021b60c44e458da9f0544bee13000675ba0,0x13c1044aff7a04df90a6f4146efd2a0aee000886428,0x18814a76011d33d7f3a3e9d3b4b1000675360,0x1004b018050eb1e1109dc8a52a004a000475be4,0xdb8211458ecc41592cbcf566bd3f53df80008863e6,0xc18829fef21841a76d5c4a03a95c83c10008863a6,0x45c861f6d7734040a5a15bccc95083e8b64e000a86c68,0x25802588e607e6821fb3cf7885d0d2000675ba2,0x230108135d0feba1c9629d7e62f3544000675be8,0xab40143bdd2d44b0b33bae3cb952b9e5808000896c26,0x398142fb1b3083020a6991dcdfea6000675b62,0x2d310041eccc4c9380c6569ad0f64615a097fc000aa6c6c,0xbc01fb511804b7540a91443dfa5a4840006763e6,0x2010f9405d76a6295a0ca33d4497e000465be6,0xc12008528908a608e94620293a20531beabd985100008a852a,0x110033ee622007e1cb37601365e33dfaa6210006874e8,0x7ac810859714434da6e5c111af680249b7000896424,0x3830070fb19287bbdaac222c4fd43000875360,0x30a4006b6c4628c4f4463d0e42a8273000885ba0,0x10a033dd48aaf2a689b1876ab06ab3ee2000875ca8,0x38011359c07494649b32c7dc698a7000476364,0x3818cab94359141a0a3521198c9f000475b62,0x66070bf8ad9915d9b9ba880c0dda7e000675be6,0xa702947ea31a3d36dace0937842d2c46000675c6c,0x17e103531bd4a09d5d3129f8f8393e2ac843000896c28,0x2e00f35285d61221b22c2bc668dda000465be6,0x17011f533c48b404074b315602d8e6000475be4,0x950218178840e97800bc05e767cabf08000676428,0x1703994f2c972012e3938210689ca000475ba0,0x6604846488dd3046939e9e11f16ded6000685be6,0x222a00e9d509226b13233a1d36e48527de65fc000a964ae,0x1c1807b8c512c2940efd3e8ae7612a74e3000885c2c,0xe94049de68ac7822854c9317db73e80750008863e8,0x170969f9cc7a5721d85a8417ed3e50000465c28,0x15c32ad9493df4f4186c7a99179d5af4800047646a,0x1841897409a6abe6958ccaeb5f453f000675ba4,0x1802213e118840bef219d84a68f020a6f64efcc000896cac,0x54205946280c35c891858073f39e272e77000686c24] 54410973 0x7800b80b87780a8770a980a023809816ca982181740a8bb82fc2fc5382584a9b400c0394394fbcfc82ec2ec0d07001c82086c8190d8191840419c84836cb9a068248e48c)),by decide +kernel⟩
private theorem hi6: Relevant true (3298534883328,5497558138880,1099511627776):= fun _ => ⟨(trial 19 0xbac81602f0194bc3a6a585af214b4bc1774e53f0008974f4 0x6f042406eb9a0b8ea281857ecfe544dc371d64c0008974f4 0x24ca59047711e08ad8f210e10e020db098400000031dec01d78d223374378129107051e691),(.direct (cand true 21 [0x6280f2cc17a50fd4a24a000044b20,0x15a820b417d645320ed44000044b60,0x1605f74953d27f725000033ada,0x2008ab00d6464adfad15617a000454b62,0x21a002da226824f790000432d8,0xa9023aa07a4710f365e00004431c,0x4165d1621455c0aaa8aa4e000444b20,0x3a1c549fd2869558e350000542e0,0x10081d81b41c19c373591342a000455362,0x19a2c9403b717a3c9e0000342dc,0xb5c40fd572bd6f5efa2000034322,0x9020e84c382460cc408e3932e000465320,0x150ac8d62f8ca3ece000043a9c,0x48005b1a94eb7c3496a71bf850000464ba4,0x5190624c20b0ad44bd4e000044b20,0x59078c224cc07d28002000034320,0x2093148708e4a204fa43dec6cc61708000276c66,0x2b84043e96603446decec0c9000055424,0x4004e0a7247808c7ffc42a000454356,0x4e04cb38d82cbd6e1000043a9a,0xc02677501f768add000053ad4,0x2b27655e78a30ac79fe30000043be2,0xd2839bcce9ebf2e2810000442de,0xa74da9478e08f211000033a5c,0x414770464c341eaa34e000043b20,0x9a9d21104666a4e3f57736000044ba6,0x1804a9d013b7317cd70591f45000464b22,0x11822960f9f893ad2ac000034320,0x2785928b35cbcf63040000342de,0x1408447b06605998d4324000044362,0x2954a98f61c228e7c000033ad8,0x41879a55edf6600c96c000043b20,0x8894cdae012266b724dbae4fa000254be8,0x2f471a4495d31aa94e8b9000044366,0x3e18e54b6727f37d6af0000442e2,0x51ac1a16c098ca9954a000033b62,0x1a1cb9bb90623c384a8f240000443a4,0x15c577f5c25699f5ed000033ade,0x803c3183081941f86bc13d7ff1c0004553e4,0x289002ee68a82f78539cd3000054b60] 243157785 0x40102200881604181032c18182301428a08298040a148a00a1400e08107022cd8483200cb4608707)),by decide +kernel⟩
private theorem hi7: Relevant true (3298534883328,7696581394432,1099511627776):= fun _ => ⟨(trial 19 0xbbc80b03216204c0da62dc50f8097609078436010008a74f4 0x2d804140020b208bfea2b1c39f2e095930380d4f6000aa74f4 0x27223e04aed4508fb82411422842135f784000000336bc21ff5cc2375f1d8160d8e05a0f7f),(.direct (cand true 21 [0x1ce040ce0956912d6b7e2000044b60,0x2bd041923eae92c35040a000044b62,0x2e0c7a9ebfe856263000033adc,0x2008bb80d847bae632e57892000454b62,0x438046bf43f07f80d0000432da,0x1620506a125bc2db4ae600004431e,0xc177e1928073d80cf0c3d0000444b20,0x11e121b1ac82b89b398af000054ae0,0x10192dc184a023c6a3e4956b2000455362,0x50a465641b9d39648c40000442de,0x16f8ba62e67e324202e8000034324,0x90206e5c4027660d32a13ac98000465320,0x22c3613b7769df457c000043a9e,0x48005f224b3b9326dd56bc463ca0004653a6,0x63905aa414b66fbcd3c4000044b20,0x282086de28eba9749b72000044320,0x209495890994f085a2487cd9f06a356000276c66,0x2bc4033c3748335efd7edaaf000055424,0x9009f1cd52fd934ff86e4b000454358,0x4f04fc1b9bcbd5d5b000043a9a,0x190cee6e45af3c541000053ad6,0x2b673c89451619556213640000443e4,0xd683decfabab08dd210000442de,0x124940c55e06242efb000043a9c,0x458b9867adb61fcbd32000043b20,0x9aa5352a506b48f5b5e028000044ba6,0x1804cb5417c23c3e3741d3cc7000464b22,0x1aa24aa19a82a7ae722000034320,0xde195434b1546d6e9800003431e,0xa8c1311a026951da97582000044b62,0x53aad725d785a1820000033ada,0x41c7ca678fa6694e6fe000043b20,0x308b651de292dea422489b86cc000454be8,0x33c73a06c5f87ab952567000044366,0x53ca459f10d4f227e47d000044322,0x52adde9cc708e6db728000033b62,0xd1250a8714e61e403ad768000044ba4,0x4f0279327810b26f6470000442de,0x1005028a07a83c85344002e9c92f00004653e6,0x24c8010a170c013bc379ef9000055360] 262320998 0x40209008e5021020d41030981452842ae08515178514038408e096c070d0156f04686)),by decide +kernel⟩
private theorem hi8: Relevant true (6597069766656,2199023255552,2199023255552):= fun _ => ⟨(trial 19 0xad00008209cc380c45f2968764b1d60f5d0ec3dd53e22ff76c0cb50110c8534 0x30c0115f3d0682f0a3d188f02b2eff2d0f47c833a16bc3692c36010ec7d34 0x21c21c042c8590842108105726420563b84000000302fae1a912922e77a100ee972047aba7),(.direct (cand true 19 [0x28122ae3072485f1c15620f8022c2fd7eeaa57a008a96be4,0x440211b80403d4cd7a3a6fa81dbd8e9c54be3e600cc863e4,0x10001c0202346806dc71528a699036e6e9008a7539c,0xa00100cf0183d512d790e771223cb98f408c5cc0800cc96426,0x9000307093124c032d45b5c8c448aebf008a84b90,0xe82036440cc0a8e683e176efa98e0a1440008963a0,0xc20220fa053cd031ac61ab00031c54ce74a7e0000cc863e4,0xb40407270c1e18ad3b49eba6fcd16bac11f2d7008c95ba2,0x31800a1662c0d70202f8bf1aee109525954d650acc00cc96c26,0xc04cfc08b80548c635d102c1ca502e976008875ba0,0xc38013239beb8da414d1b3871cb17b8c0000a85be6,0x2800032eb204320d2b485c5342b483a556209f99c7600cea6be2,0x9020ed0108cac3b5f17c16b5d83ab10248008885b62,0x48002113ab8202146ea9092952a52448b7e195d10f6076010ea7468,0x600043e0200c80c1032ee9e2ded26565e2f48200ca863e4,0x24210206025023c354c0e96064674dc0820008863e2,0x2800984556105b7faafe29c712bf7c08e04dd57297baa5302000ceb852c,0x2d050007b75a80a41bb7156afc0c839a3a6f2400f000ca74ea,0x5c00158d8c083ce78a73df7763c1a61c57320324008c95c64,0x2402092443a11083aa08e73f585fea5189008a8535a,0x1804b88b1036988902c376a188689e0a5e3610008c9639c,0x10800d43a22867546a9073159823122caa262b885000ca964a8,0x6001de00682b54e2849323973cdd7cc629a70088863e4,0x6006be08453bbaac25291c9e1043e145008875360,0x2404a75c0ca172d74c9242dca76c68da268a008a75be4,0x20944f88fa917add1ed1361e966659b85d4c7b2004a86c6a,0x1c0000cdea02044309cdae1070b8ac9ca320f6bb17900cea63e4,0xcb00527352899389013aa38f0c3323a000875be4,0x400c7909446e7a15c5fe5337354b8d9048004a75ba2,0x4224a021510880c3f6380875dd42a2e47a08004886426,0xc0113c12146975f33ece0e6688d1c2200887535a,0x1042b54074b56c8b62ba12a8cedccc1ad11c004a85be4,0x38010652f02e68d464e98f64ea8d3e15304be9666d9000cc96cac,0x24027a440a2f31497116df43618fc3589d159e5008a8642a,0x48013298009ce893c3a5857211f95121f3da5008a85be6,0x97c1e3e9a52aa43a37fe0511ff5da1e000675be6,0x40634540928e951acbaa2e235fb8c54f6944d4008a86428,0x427c903586e252ad284984fcf55bf605004875b62,0x2102824b0409a08d1840188605e905c72eb023a3d0390008ca7468,0x4057308016c99a80c0e7b0588c0d0ce557f411f004a96c24] 180677648 0x983030902890c01838081cc0301c10d03434602851783834345518343400701818701899e0542c8814ba8800d88)),by decide +kernel⟩
private theorem hi9: Relevant true (6597069766656,6597069766656,2199023255552):= fun _ => ⟨(trial 19 0x1f0000450d4e300624898dc5e2b68fe2dda74814c2a632df8baac30110c7d74 0x2070020abdd40b83b0e8e0f97d2da4f2c96887f491a55123881da40150c7d34 0x25ed09849249208d3dcc1111110210842040000003341901f3437e35abab01558bd0567f5d),(.direct (cand true 19 [0x2804abd9826af2e4b861cabd03d5e172162b7ed400ca96c24,0x280845ec180cea99b187513241efbd844a084cb62008c96c26,0x24003c1c22adb4406f9e4a992d54487b828d008a85ba0,0xa100810b901400b2bcdc83390d4394bcf150026b92400ce96c26,0x480014078226174201e180dd7d485e47048a7008c9539e,0x20148c601d2d880095c469712e64be5c21402e008a963e2,0x1c080418860092c43127147d0eb60edfc7d4d8b5dc6010e963e4,0xb4040a37143e1cf152c73503ac728c176e23e15008c963a4,0x1d402723d2601dc04a38302427c1355e5f72d866c3c00cc97426,0xc00489e006134769082119818df4f68e157e800ca863a2,0x18f202a5943e8390d29e06c3643f285e0a000a85be8,0x5000065dc4186c2b6dd708f38789698c4302d4a531600cea6be4,0x24042d5403925f0be6fd0588e522f56e53db0008a863a2,0x920042aa7f0c058bf4ee3be5575fa8cda7a3836e253082a010eb746a,0x300022fe1007c209f0caa4402aaebede883d3b800ca86be4,0xa908963d1601a5437e89d20791306aa1a0000886424,0x21c004ea4c90819926cd3e23620ce901e0be74fbd7b1f102c91d000cec8d2c,0x4023c05020cb21f00cc17d641ee970bb41b0fb33c33b004ca74ea,0xaa0005c5e502037ccc4fa59a8e51d120f6439985f600cca6462,0x16008b02611983f21dc6233fb5cc7f4043cb008c8535e,0xc026ccb8c2b246885e35f89899c138203d4556008c963de,0x2c02622ac22c41c7af11866a390f12b1299fec1a74008c964a8,0x60006b41053c7db91585932a1a8ba959fe29b008a863e2,0x200927411f1b5dad4325ccdd652cb1dcabb008a85b60,0x580442d1807cf1794fa01de408d5f08052e456008c85be4,0x3008c129112399c3fd50d4462517022a02f9820c4008c86c6a,0xc10000d0f90606458dc6700c4873215ba86432948041010ea6be6,0x6006dc039b2fa82f28840a5bf492ec3e69a0088763e4,0x3000d1b08b1a29e39d975675fd90660df930008a85ba2,0x60222680b065268552f7a205b708f37f961588008a86426,0x40023e804a4c9b58b38b8960d8f8495611a008a85b9e,0x3008462100986c8a1f5c723311ca02290c13b804008c96424,0xb88144a2b20730b87e585f2e266993e84ee4fa06b038e00ce96cac,0x58024c4e80cf5be8f357295c64ddc5f703530e83008c8642a,0xb008b8210014b381214487cba55170d7b4fcb63008c95be6,0x6042fa1ad2bda4e0d51942c84916bb6e1a2008875c26,0x8146bc039961d2650c66560ece6c446bbcb73d2008a86c68,0x43265101c4acb1fa46d1a880ce596ee177f004a85ba4,0xc48026112a0c042a1c628402ea7845e84db2142064230d0be00ceb74aa,0x80938c2001a49a4201c00fed78c78d967227fac3b004ca6c24] 189703013 0x4041101105821820d61830981452842aa10514b78514038208e092c090ce0d6e82606)),by decide +kernel⟩
private theorem hi10: Relevant true (1099511627776,9895604649984,1099511627776):= by
  intro h
  unfold activeBox at h
  obtain ⟨d,k,ha,hb,hc,h1,h2,h3,h4⟩ := h
  norm_num [Jet.unit] at h1 h2 h3 h4
  exfalso
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 by omega) with h|h|h <;> omega
private theorem hi11: Relevant true (1099511627776,12094627905536,1099511627776):= fun _ => ⟨(trial 17 0xac00035ce25811c277240f24cb3f4196ac73e3627b1e07e5c40f100cec8578 0x730080d7e4541a839b11cf38ce0b37baa81fcfb31a994ee4d309000cec8578 0x2cd8c285306eb09a90e8121212021f1db0400000036411e25602f24052d781d8cc706cf993),(.direct (cand true 17 [0x8241da09460f6490a723b20f452351b4b4b3a94008897468,0x814a01cbeab8f00e88d88e592269a05f0f76920008974a8,0x1a2109a7b012251dcf3cec22b57c73d590008863e4,0x10c3c182836462ae001718b3ab63fba4c901618fe000aa74aa,0x103801051a505c69247607af97caee3f97000a963a4,0x314051061402944538416e73fb48e0707d0000696c26,0x1800429881061e0a6d3a14225984fbd9ec970d2d6e12008ca7468,0xecb181a52cb0588705cdbd8255279a73a4301000aa6c28,0x480150ec784eec4b6f00263b3524a2650959da949e98008ca74aa,0x1136001102889504c13ba28fb0445c854ff94000a96c26,0x12c08e4c62ca0e6a00111750984cefa0bbf6000886c6c,0x4a7420382bc183ae2c3336bed947013568b0cb26000ab746a,0x4092402013d90b282c0e597d42a90f7506ce000a963e6,0x100030d440041c71b1ed140022ba197725ed2d5e4edc24004cb7cae,0x48a84058f4846c0f3fbd0aed096164d4d6926000a96c68,0x1080495c4c068fe8f60d0a233ccac6c5284000686c68,0x100c4742082dd22b20a0a70b8cf0c904252a485630bbb5fc004ab8dac,0x58834edf02d0183fe7c6500a2ebadcef688df00069752a,0x10016684605149d9911055da0fc80921fb69a6cce1004ca6c66,0x2013a7880ee7cb18c6d7466ef381f8a16c12f004a963a4,0x1ed120125ac04408c099afa6295d8a89941b000aa63e2,0x568803ce1a530cd992091480f498a4ead9eac8000a96cea,0x2b6001a725a4e0785c99a6f448a1e4f029000896b66,0x1e0186eef3a484bfe9b56261287297830006863e4,0x3ac44013b11f5f30de795a2bd00f6ff975a000896468,0xc89883088a13ad39529e919704b4ffb767cb88000a96cae,0x246f0806cb348531c32bcf09a7ed311760b1a62ff000cb746a,0x25b000d75d9206421744599da2e838f78b4000886c28,0x12d880abbdd305391a459daf7e73d370452000886c26,0x1114005110688993a1a26138f20fa8ca9c0b2c000a96c6a,0x1f02470db3e64eb6e8afeba1a2c28da00006863e4,0x6580a03b8a38c96041f434db608fa920fa800089646a,0x18025b578125ab2dc4e483a9e6c655f123d1c107d37280008ca74f0,0x274f108e9bc03ecf6e66eb947a928d365d4847000a964ae,0x2093e9888563ff25cbc1a9585709c1e1aabdebbb004a96c6a,0x136c09c4d6b9c4326a936ed15315f99f180c00088646a,0xc5302a26346481576ccb2776cf2c5c86356826000896cac,0x10f1c16b1fd90cfe51673e825af57dedc82d000886c26,0x800c002c50a4e0530fe06f37108ed078fe80e03911e2ef46008cb7cee,0xd11980a4f78503862a5dda1a11079537e6cf01b000a974a6] 25431945 0x3380a028ce028ce4b8040c80e0ad2e0c82b0415015c5727046233420146d1b61f6d8551540a348380c8ca09992a30630bcf41f566c48506d0a)),by decide +kernel⟩
private theorem hi12: Relevant true (3298534883328,9895604649984,1099511627776):= fun _ => ⟨(trial 19 0x4e8900d0625028cc5da4fe0b4fe2477544f93e73b000aa74f4 0x2d90c1601e41290c7aa26a085f8fdd6d82b903394000aa74f4 0x29cbc184ec4ec094f20a11a7b982192e28400000035114422b6c8a3bade701a00b10631cbd),(.direct (cand true 21 [0x2824044eb0dd89d646cf76000054b60,0xa89845ba4fb0a32c91bda000054b62,0x78033912ed92c76f2d0000442dc,0x2006bc011a093aedb9298fe2000454b62,0x3c239ed88262ce069000043adc,0xb90161081670b3c8646a000044b1e,0xc0a5571cb0099f2afaee06c000454b20,0x4011f162323d52f7a31a407000454ae0,0xc068f90554f0c692e48257abe0004553a2,0x154a1d6b0eba5459567a00004431e,0xa1e0fad326b3b772179a000044324,0x9020726c4a296c0e46b57c806000465320,0x2140670a91520a304db80000542de,0x48001482e4d3cd74729589d4d3f60004753a6,0x192412c100976d290eae6000044b60,0x544094800ba1dcb52bb0e000044b60,0x2095968d0a454486564d74ee5873938000276c66,0x88040239d84032af1b06f42d000065424,0x12005c848bcef3853afb0a271000464b5c,0x4012c06a6bf681a5424d9000453adc,0x23b0c856268f5f368970000542d8,0x2029a948b3371829506a2a7c0004443e4,0x6d40f4412ed8a05d6dd000044ade,0x125a4ae9af1a5929e9000043a9c,0x22e5721096f64218da42000044320,0xa32d49485b703909364de6000044ba6,0xc02666c06e9c487fdb89d5bc9000465322,0x1ba28c225b1abe6fcb6000034320,0x34a1c613db7f5227bb600004431e,0xb1c9514203f34a25dac98000044b62,0x4d299385ddd4e6a472000043adc,0x8122c1274c4638e590824000054362,0x1829a84a860ae3d6e36238bc37980004653e8,0x100d722d798c14442a9f567010004543a6,0x4026d0a55ff50c1b5c3f12d000454322,0x4dd404623ce81079dc80000034362,0x1156536991aeaa0493b280c000044ba4,0x8f46a1729c563d0f4b50000442de,0x803614502740930678968370d4590000465be6,0xd92085e9cc3802820c19f090000553a0] 255223940 0x38208e08e5001000d41030961452842ac08515170514038208c096b070d0156d04686)),by decide +kernel⟩
private theorem hi13: Relevant true (3298534883328,12094627905536,1099511627776):= by
  intro h
  unfold activeBox at h
  obtain ⟨d,k,ha,hb,hc,h1,h2,h3,h4⟩ := h
  norm_num [Jet.unit] at h1 h2 h3 h4
  exfalso
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 by omega) with h|h|h <;> omega
private theorem hi14: Relevant true (1099511627776,14293651161088,1099511627776):= by
  intro h
  unfold activeBox at h
  obtain ⟨d,k,ha,hb,hc,h1,h2,h3,h4⟩ := h
  norm_num [Jet.unit] at h1 h2 h3 h4
  exfalso
  omega
private theorem hi15: Relevant true (549755813888,15942918602752,549755813888):= by
  intro h
  unfold activeBox at h
  obtain ⟨d,k,ha,hb,hc,h1,h2,h3,h4⟩ := h
  norm_num [Jet.unit] at h1 h2 h3 h4
  exfalso
  omega
private theorem hi16: Relevant true (549755813888,17042430230528,549755813888):= by
  intro h
  unfold activeBox at h
  obtain ⟨d,k,ha,hb,hc,h1,h2,h3,h4⟩ := h
  norm_num [Jet.unit] at h1 h2 h3 h4
  exfalso
  omega
private theorem hi17: Relevant true (1649267441664,15942918602752,549755813888):= by
  intro h
  unfold activeBox at h
  obtain ⟨d,k,ha,hb,hc,h1,h2,h3,h4⟩ := h
  norm_num [Jet.unit] at h1 h2 h3 h4
  exfalso
  omega
private theorem hi18: Relevant true (1649267441664,17042430230528,549755813888):= by
  intro h
  unfold activeBox at h
  obtain ⟨d,k,ha,hb,hc,h1,h2,h3,h4⟩ := h
  norm_num [Jet.unit] at h1 h2 h3 h4
  exfalso
  omega
private theorem hi19: Relevant true (3298534883328,14293651161088,1099511627776):= by
  intro h
  unfold activeBox at h
  obtain ⟨d,k,ha,hb,hc,h1,h2,h3,h4⟩ := h
  norm_num [Jet.unit] at h1 h2 h3 h4
  exfalso
  omega
private theorem hi20: Relevant true (3298534883328,16492674416640,1099511627776):= by
  intro h
  unfold activeBox at h
  obtain ⟨d,k,ha,hb,hc,h1,h2,h3,h4⟩ := h
  norm_num [Jet.unit] at h1 h2 h3 h4
  exfalso
  omega
private theorem hi21: Relevant true (6597069766656,10995116277760,2199023255552):= fun _ => ⟨(trial 17 0xf10000059ac8280649419da96007098e1d082422bb89e33af56821c50fa9ecffeb2d7f719d4e8df8 0xaa00010698c4302c29bafda15e13312abc0ca468c32ae226744ce11db828fc62ea1f2ba19d4e8df8 0x2b4482050d794097b42611dc47821c21c0400000036b9b424e04c23e5a6201d9711068a9f5),(.direct (cand true 19 [0x5811d9e5079a48ea38e69b78166c9695b284896800ca96c26,0xa8106478283108c2ca87dd70434ec5075f125d066008c96c26,0x12808701a187d13140ac77d12d222ff9393fda9008c95be0,0x14810202a424163218f8383a53c251cc04762447b384008ea6c26,0x202348c8222226406e468a65928654a7e8f3f004c95ba0,0x8054228482f025044e609e10dba61e93ae23b96008a96c24,0xb4201883dc835015ca7ed14b1382160d11f3ab747c8a010e96c26,0xa900403292242d0829472cb2521be2b1d1991297d900cea63a4,0x61c80903f59081b0709ed50b9d465045cd48297c47fdc0010ea7466,0x7001110d401f6651c42b35cb008d16a9171e6fc00cc863e2,0x109b01536ab7e96a26922c756c540a91f7e000a863e8,0xa400031643828360f5091ec9480ac5e34e7d4513b27f000d0b6be4,0x580c3491803a575c9328bd548da99f17c6995c2008c963a2,0x159000062d568501e3819218696b9b2549c90a7043a0d705560110b74aa,0x3800887f210112858a306516660d9414a514a4cc8a00cc96c26,0x180846a9a18018ba09240cb2ae59b0dbcd94000896c24,0x20d0005124f3081b555cf8e3a625c0a3f80f8051f173b8d9b4fa36010ec8d2c,0x2029d38209cac4560f811a58772b50b0c9bcbff52ebb004ab74ea,0xbc0000488e48141a7644550dcdb3ff8b44f2a4ee30800cea6460,0x468025e1188491ee00e2edc73e32a19dd5287d300cc95ba0,0x5c068d519421833200d25ef95516010fecd646c2008ca63de,0x150025b0f4231204cd593b49b38f1154828946cb8d800cc964a8,0x8020df84063b57d445dda00f379fe654f8637008a963a2,0x8002ae84362744d0d689fa545995845192fb008a95ba0,0x300887310498a8913f60897e979a2078a693d63e008c96424,0x7809003718b53c3d5858c18822c77b8d25c15bce6c008c96c6a,0x1a2000064f940a03a2024eb7211f8e03187c66c5d055b2b0110b6be6,0xc0006cd803d195a947694e8357b3b2f484b27400ca863e6,0x18012198042892fdc44c294a54f981d0e3a7f7a008c863e4,0x18008546a027c822f44ccf696e01261f1891e88046000cc96c68,0x2000a3a1243070c37668890f63431042d2b2008a85be0,0x60108d5e0169017a67c8c55138150692b2e4d7e2008c96426,0x13d081035be905661f0d85449db01e22e47115c506ff0946c010ea74ac,0x1280097a5e11fde39e62ebe8b82d7479bd7ccd5192900cc9646a,0x9c020dcb90860ffd237c412cb5f0216ac227853d700cc963e8,0xc06366418264cb4098669c3c5b1543946821da008a86428,0x208246dd83326b54cad6927dc17bf081c880ce2a4a008a96c68,0x23136d81f34791ad0e2574e58069d5fe25e9004a863a4,0x30540027884b40c0bd517d246036bbd0d630847aa7d08f9f651820110b7caa,0x14200547042808d9c79300e0371495887433758753c173100cea7466] 310197670 0x71033066370140d92560442380e0694ac2183582253c3146294611c49a5b0301562acc8b4015a2b40198e0a00e8c302e47d3787888336c25d535680c8b88b)),by decide +kernel⟩
private theorem hi22: Relevant true (5497558138880,14293651161088,1099511627776):= fun _ => ⟨(trial 19 0x12aa4024668f0d331b5e0f95da271dd75e67c0c119000aa7534 0xa6c306845894d63509e7493ee1d9b16e483bc2dee000aa7534 0x3060c1857c57c0a0a0a012818ac2252f3040000003950dc29afe7e45e5df024b1d7078bbaf),(.direct (cand true 22 [0x14290f2242d996e8aa078000044b20,0x13e20e259890ed4c696000034320,0x1e0966ac9f68fec0f000033adc,0x8f4218106f69e51006a000044322,0x81180a377c91863000043a5a,0x14103f66105d2366616000004431e,0x828ba60d647b889d4a78e000444320,0x738d865d7a6be5f5f00004429e,0x202968458408b362e411214000444b62,0x4b187c27702f047f8000033ade,0x11c69aadf7cde5331a000033ae2,0x802b445c10af414057fba0000254b1e,0x4506b2b5479517b916000043adc,0x400d12258d06b21be90132234000264ba4,0x1ac16dc077eec76a686000034320,0x59066b01cc6686e94c8000034320,0x4160e9223d72046243c68984670c4000266466,0x92101acf5a12bf944662bb000054be4,0x1d0e3a27846618bc7df000054356,0x4e852a1a1a1a39b27000043a9a,0x8e1a191b0a2df2ba000043ad0,0x11dd65f52344500d806e000033ba2,0x2f05a0967564de4a100003429c,0x2ab2cbfd78a09e1000033298,0x450b29a4e9f02b493b8000043b20,0x169dab81220785393c4f40000343a4,0x1002664172d4dfeab60c395000454ae0,0x8d1ed46f9472ea4c2000033ae0,0x4b146687562d55a32000033ade,0x2d53b5e08cba16552c3a000034362,0x95511b35b7877a81e000033adc,0x45075295ab905d2b5b2000043b20,0x110caa2e06e51f1b8937ec4aa000254ba6,0x2b47e50d2a47ad32e879000043b64,0x12e28d43b3367c1f10f50000442e2,0x12ab04a5b9b093523f8000033b22,0x8472e4a247e392a8a0a94000044364,0x11e2fb4b02cd2c7ee3000033adc,0x40190e3810a843831943c165f8c30000465be4,0x24c401b6cc4c0fbad3f65b000054b5e] 456995983 0x602043010c22001810544182824c2c594104a5001224eb012240180808c024910687342554a10b87)),by decide +kernel⟩
private theorem hi23: Relevant true (5497558138880,16492674416640,1099511627776):= by
  intro h
  unfold activeBox at h
  obtain ⟨d,k,ha,hb,hc,h1,h2,h3,h4⟩ := h
  norm_num [Jet.unit] at h1 h2 h3 h4
  exfalso
  omega
private theorem hi24: Relevant true (7696581394432,14293651161088,1099511627776):= fun _ => ⟨(trial 19 0x26f402a1b94b32df560983923411d52ca7cbe0d1000897534 0xe030c1876ab432616c281862ad594ba9bc712a6000a97534 0x3060c1857c57c0a0a0a012818ac2252f30400000039f2de2a4ac26464341025e5da0795539),(.direct (cand true 23 [0x42937e1b74b7d5e74000033ade,0x230a623346b6d7180000033ade,0x8aee95f9977f3000022a9a,0x460ca886466ca8e7e000033ae0,0x50221edda8b61000032a18,0xa2123512d44eab7c0000033adc,0x1231b580fa124a5d30000033ade,0x6635042e1ff2ce3000033a5c,0x1041abc127e8ba4a02e000034320,0x267360352b6a9c000002329c,0x267ae7e112dc9fda0000232e0,0x512696768987dbf96000043adc,0xa163a824cb1218400003329c,0x131c690a524af29e9b834000044b62,0x988640d323205fb6000023ade,0x81c5a21b9239530c000023ade,0x1626517d6089b96984270446dc000055c26,0x544111f682f9df8f93b30000443a2,0x1023cc4e31fa18ef2000043b18,0x2154083631cbe1000033258,0x628f57087e171c000033296,0xb5a7a45dd384e7ce000023360,0x319a430f27742f00002329a,0x6d3afd810cc7000022a56,0x14d13314e0ec4d1a0000232de,0x10379d0744895adf7d0000033b62,0x9a12033f7e2be095000043a9e,0x4895c4fedb4595c00002329e,0x265a8570699324a00002329c,0x14902a05a26578a128000023b20,0x3489238512558a00002329a,0x14d9c418a9c0614c0000232de,0x93cc2103be59294f4eb8000034364,0x986082394aac61685b000033b22,0x11848c6489e5d8dd50000332a0,0x84c9c47561fa96400000232e0,0x2263b443bd9899d0f66000033b22,0x996ab40528163cb00002329c,0x10068a304182983323c0663c01c0004553a2,0x1490036a8b116d40d08500004431e] 886805119 0x32682c20b08c4c08d8c1843e80a80f280a60d2d0f60e98353032132817ac5eb26e0424233225c02404f913e4c475cc051b146c0692e9824804d8b6c03f90d08490693114cc9213fd4408a482c255c8e)),by decide +kernel⟩
private theorem hi25: Relevant true (7696581394432,16492674416640,1099511627776):= by
  intro h
  unfold activeBox at h
  obtain ⟨d,k,ha,hb,hc,h1,h2,h3,h4⟩ := h
  norm_num [Jet.unit] at h1 h2 h3 h4
  exfalso
  omega
private theorem hi26: Relevant true (10995116277760,2199023255552,2199023255552):= fun _ => ⟨(trial 19 0x3e000825551401c6190082fa9f1efaab9b682b769e479f7c23f700cec7d74 0xa0c01138360483256ff4cc2270ab784e6dffea49d825b78e100010eb7d34 0x21c21c042c8590842108105726420563b8400000030d64e1b311962ef53d81015d7048a295),(.direct (cand true 20 [0x20041e22dd8a32759fe08040c663a9b3cc008875be2,0x80020d040a504949fb820ac8990e0426196008a75be4,0x4216fe03daff2c573c1d92fb000654b5a,0x804406020de06dc5b2fc0768c5cf45361d0008a75be4,0x16616db60437baca146720b12000664358,0xd90449a3c06b293f06e4e147ce6c98000685b9e,0x8089385262a0f9e75f8349e4240617aee008875ba2,0x80112e1053226811678241177750ad763004a85360,0x2044830cc0703446eeac2badc9172d335d00048863e4,0x1004b05b29907cba2393e3d5509c48008665360,0x82015420f62c98a9dd5089d440b5e000874ba6,0x18002096802028122267124f1d2c5916a8ebb0008c95ba0,0x24b8196951d873fa2ea57d2f6a340000675360,0x18042153840c83360f26e8d3e16521faccaba92b82008c96c68,0x20022a00d61e0c495f40d7439465e1d9c2008875be2,0xa2414685812455ee1f5db33b29179e000675ba2,0x3025334c222350cfc452afdcbd09c9aacf09c965cad72004ca7cea,0xe84003e59c2130f12afebe62580e60cfe1011000a96ca8,0x20263905034609aabc44998426e570222b4004885c24,0xa8c16f4c5bdc9772a867f9b1600066435a,0x168486609b8203272c225172c6f48a0000885b5e,0x40480d0245dd5a79bf55380c427d3cfe853a6004a85c68,0x9c003657535dc51aeb9e69cb79f50008653a2,0xc0483a2f561186f410b4f848d000864b20,0x20305849823addcbb04d654208931800048653a2,0x4043d051393d351e8a4023de447192b44e2004876428,0x2000002d8102979af015344873ab492cbe3af00cc853a2,0x2103bc362eda406d8a83cddd5760006553a2,0xa059807865a84017925032ea5c000865360,0x43092100033431307ad458b0d2936c000475be4,0x8602a20b7a0e1e82fe26010fde000865318,0x1088ac10483085a1486109e053a659fce004875ba2,0xc0813c1e273765aa0cde0c3fe0937af2024200887642a,0x84ce2d8508e4fc2600770a6be67fe6b004665be6,0x8025202cab4a21f9b728832f77bb33004864ba4,0x218f4aa8b69a42affc03bab0dd40004553a4,0x25609ca988cd9908068c37613524f358000675c26,0x2ec37e112e7544dc177b313e7000454b22,0x40050e50024c5f188020cc3bb05ce27e0a5be5b3e008a96c26,0xb4000bb93a021f7a251285e9318b631790008863e4] 257858165 0xb06060983890b81838081cb8381c10d03c3c602859583834343d08343400701818701081b8542c7814ba3004c88)),by decide +kernel⟩
private theorem hi27: Relevant true (10995116277760,6597069766656,2199023255552):= fun _ => ⟨(trial 19 0x1940007a077240207892344929dae8d7cada87aaca10d9f9d707f010ec7d74 0x2830083daf82209c64f18e4a4a1fa7fc4a5b84cb520326b997406010ec7d74 0x25ed09849249208d3dcc111111021084204000000341886200af6e364f7d816eae9057b06b),(.direct (cand true 20 [0x50220ec41e8e08564469fe11ca1410ee244cc008a863e4,0x4002078211681f829e84e0ac9df51d5af544008a763e4,0x100d49a7e44c6e9e94de1b0a6c6b900466535e,0x10042050020ca4194c5d38908897c5284bf3d8008c85be4,0x404870311aa0d3d79a79faf3dd5c9004874b1a,0x1432026642a06742f7c5b20531c36d32c000885be0,0x80421606cb65ec9333c92529b38b6c20468008a75be4,0x4008df085a11d5d88d8cc591af3ceaf077004a85b60,0x901131c235a09209591d61d540423e9242476008886c26,0x4004180e79544a2a40134a011d6ae308008865ba0,0x4340c270bd136550a8e40cbe9467380008753a6,0x3000213b0440622d5f5416084edcf242915674008c95ba2,0x21224814d8e96a7ab0447b7e1c64d1b2004875b60,0x1804315d841693409ba750f691dba585903f2b6742008c96c68,0x40010a400da212827094c22a9a250fea6a54008a763e4,0x289036823608b45f00ad4fa8565da1f4000685be2,0x1c0263d842138f521087918e881321aed613217620a261a6008cb84ec,0x1644002e86418170d4221afb621f1e8747f2d93000aa6ca8,0xc0090690307310a535e6876835b74479f712008a85c22,0x2084383757cabb64d526a7d6bb70004864b54,0x20ae2911af4d01827c7910d235948b6c3400488639e,0x4040d30242bcfb98119a3d443b2d35408915a004a85c68,0x8004f0027bdf0d641a282ef05a6f44d9008865ba2,0x47411030e1160e851d8552af5fd00086531e,0x40181102aa83eafad3f00dd11284197ae004a753a2,0x823162261a9ef3626a12087f4c88436d173e004a76428,0x4000087f82048a4a74a3573d31f8553ce6514900cc953a4,0x704a41d6743d00ab7ca96123e560006653a4,0x10010f01a3c1e844d770231fd2b412a8a0088753a2,0x49c0d230f057639c06cfeb0e6437c42000675be4,0x86828491c3022c04bc1c04cb59a00086535c,0x10421440aaa227f07adf0be95649dc225f6004a75be4,0x301811b068139c552124539082ce9e14f0743992008a86c6a,0x208b68733c9cdd57240bb87adf888cabd004865be8,0x8425e00eaf7e1dd56875266839c0cd70048653a6,0x8382c4213bb47a0e3998049db99c20006653e4,0x22f86a652cb47526c0a6d31017cb61efc000676426,0x44d70a6ac3e534fe2730660432e41004665362,0x4a048696001fe4f9540198c2d784f62e6c1df983162008c96c68,0x2009984006c549c04245db51b06f8777369851004a963e4] 316478700 0x4882101905021800d41830981c73042a610514770514030208c090b0714e0d6c82586)),by decide +kernel⟩
private theorem hi28: Relevant true (14293651161088,1099511627776,1099511627776):= fun _ => ⟨(trial 19 0xa3010e59c468bd9a2b03a16454d91677ea003000686d34 0x4c004cf924c89693630360a290d323b7b43b2000686d34 0x20db098415c990820820102b1dc202ae404000000308c6e1a9f3b62dc3c500f7cf3046250b),(.direct (cand true 21 [0x50c886820ea468c84ee02000044b60,0x9a2e741e4cb1c314890000034362,0x3d5c8a9224ae50000032d4,0x9b1d66224db9f01cc4a000034362,0x14406992f0e20f62000033298,0x129030a886a8c8fa380a00004431c,0xa20a1b692a1048c6c6ca000044360,0x27c0e44a6665f5a09000033ade,0xb20961ea327fd2f11c326000044b62,0x2902240114592cb564400003431e,0x516c2e22b39182089c000033324,0x2247f85facec6257793c000243b1e,0x60697e0d66a4b5a90000033ade,0x102022a19af0d930819514e6180002553e6,0x6c0b10c1c4d21a09016e000034b62,0x5909ec21efea7609294000034320,0x21556a199166212fb384a3a4111a8600026646a,0x36e08ba8bd762dff8ced895b9000055428,0x160a7e07c075cc61857e0000343a2,0xa0f8b24db09fd8000022ada,0x1a602ef822de984b11a0000442dc,0xdba6db0fba1eb2565509000000443e6,0x44fb101694df9ec27000023b20,0x10512411d182cc1b00002329e,0x15f78d15ade3b49982000023b20,0x295d47a15f2a8d645bcec0000343a6,0x10031875cf0e0b0c7e97d000443b20,0x40cb30cd2a76ef480000023b20,0x1251a5439eca0979c6000033ade,0x280505f076e515454f2c000034362,0x115e20567002482000023296,0x509708801fd46e8d5e0000034320,0x681681be10e7b260f85092000034ba8,0xf918613a27d4bba8bb000014364,0x393c8d5824afdafb000013322,0x282d2c1ff94631813e000023b22,0x222349c04617c22aa737a0000343a4,0x51b5161cac18e970000132e0,0x102841c83d84ebfc14ceef70000054ba4,0x19402dc6445d83f0f3cef000044b22] 251835008 0x78b16282091808201033020182341c38c0c315080e1c3a20a1400e04107021ce04871c0cb4402607)),by decide +kernel⟩
private theorem hi29: Relevant true (14293651161088,3298534883328,1099511627776):= fun _ => ⟨(trial 19 0x15810f9b45a8938b2b6e21eee4e242f8f74f1000486d34 0xc008d7a25c8a886136a612c70dbf0b8bb766000686d34 0x22b63c84444440864b8a1084210208208040000003224f01ce68ca3130b3012a62004d1289),(.direct (cand true 21 [0xa1912524235189d551490000044b62,0xdb307f235291ffd705e000034362,0x412e2b23862e73000003ad8,0x2441d70295152259f40c000044362,0xa20770c7373e7fc000033296,0x36207067126bb2ac4f9e00004431e,0xa2925be172570a96e9fc000044360,0x10e40f05e67ec95d43000043ade,0x2e822da1e1da2c06e4a05d60000453a4,0x2912748154eb35368c600003431e,0x28b407c32ec132a1f10000033b24,0x2111334e906beaa5bc956c000254320,0xb02b12c11bb2d4670e0000342de,0x10a023a29d00e54179cd0582920002553e6,0x6c8b9262252d1e692968000034b62,0x12102bb78925008feb4f2000044360,0x21567a19af6b6168b6c426e9d2c38200026646a,0x6de12cbafb02b2990f58eedf000054c28,0x45009bf098117d03182600000443a2,0x504c4d271b81b1a0000232da,0x34c022900b9e4a0b3fa8000044b1c,0xd3ea936ff618fa4c4516d20000443e6,0x44f360378ad2bde05000023b20,0x10581c231971c9ad00002329e,0xa37b921dc763f0b0cc000033b20,0x14b575021bf830e5e6324a000034ba6,0x1000aa03e8b05d0628f060d000454322,0x81c6e1dbf90890fa4000023b22,0x928f2e228904c28a04000033b20,0x28057660778b185988e4000034362,0x454c243223026bf6000023ad8,0x1425f2680e35880af756000034360,0x10809ce6884206227bf8cb24000044be8,0xd5a18015b5ad8d3d3b5000024364,0x1c6c3095de5abf0af000013b22,0x80c8c08c5106e9a246000023b62,0x3223c1e0564fe2652b9e00000343a4,0x51bd1610b3396f50000132e0,0xa1c608c8990673e419274f0c0000553a4,0x6d00cb431541163c75bf1000044b62] 309352636 0x6924942125822020d61830981c73062a818514778514038208e08ec8914e0d6e80586)),by decide +kernel⟩
private theorem hi30: Relevant true (15942918602752,549755813888,549755813888):= fun _ => ⟨(trial 17 0x11e5e1e8198b6ac421b09a67111dfd8f2f000076d78 0x1ad9207f684c2c3e0ea6464254deff26a000076d78 0x206c13040ac7708102041015720201563840000003064841a58c862d333300f2ff5044f61b),(.direct (cand true 21 [0x409221299c65ef794000023b20,0x35f25434e6d5418000003322,0xf52a5c5aae000002290,0x421c2d471001d9ee000023322,0x15271e4148200000225a,0x832a86a607d38c00000232dc,0xa24e948a44a0cbdc000023320,0x52287fc52d3000002a5e,0x2061f8d44417c1d61a000023b62,0x251112696e5a440000032de,0xcc8ae490a09d00000022e4,0x1a0b4bbd8c178360000132de,0x2de05fd185e64000002a9e,0x10246a0a500cc8550a9c0000243a6,0xc461d484d250b1a000003b22,0x28c088363ac958a000003320,0x2941a580126dd6d0fe52514800003542a,0x9038fb70c79c3c594d13000033be8,0x2700701ba66dbefa000003b62,0x1d90fb72964000001a9c,0x404200a838bfb65c000023adc,0xd1d3c874921a573ac0000133a6,0x2181372e23049f000002ae2,0x10c472bed11300000225e,0x1611ea71ac9970000002ae0,0x55c1fd0466d5c774000003366,0xa1c5a38a874e2630000232e0,0xcd13643b2f8ee000002ae0,0x7615009147c1e000002ade,0x51705c0ca69510c000003322,0xe64c604b08000002254,0x1c80181434cd802000003320,0x33370db7e958ffbbe000003b66,0x8e0165ee9537f87000003324,0x1e8585233d8ed0000022e2,0x2ca1fd82d57dce000002ae2,0x34683854108a6f76000003364,0xd19155f90850000022a0,0x101a8f83a620a5ed244000023b64,0x4330447fbe9b4bd7000013ae2] 255266391 0xa311522a2b0278981820642180b04b2fc1d827820354234468ca0b02d95008e0ea1d436a140d61ac048dc0540c86c0281b8de8558791cc0d4b344805e5e0b)),by decide +kernel⟩
private theorem hi31: Relevant true (15942918602752,1649267441664,549755813888):= fun _ => ⟨(trial 19 0x286067fe0eaf487c3e692f787d803000055cf4 0xdb91fefc2f184a84662ab843f280000554f4 0x214d020421084083126e104104020408104000000312e781b73dc62edb57010b5720484aa9),(.direct (cand true 21 [0xa13482945cdd50b5e000023b22,0x20d40294fcf6968ae000023b22,0x7a95a6284bd000002296,0x421d314f50e5ee9e000023322,0x2626f66d0fc00000225a,0x106d7118092543f00000232de,0xa26f96936518ddb6000023320,0x416990b1053e3000012a9e,0x1419420e47519c5f8fe000024362,0x292153919163c20000032de,0xee8b5097214e80000022e4,0x3498a79f1b0866a0000132e0,0xb4406b13864ba00000329e,0x10256e0a5254d5d55bcc0000243a6,0xc4a2154ce412002000003b22,0x2ad088de412a69c000003320,0x29c1b588142e4211c053320a00003542a,0x9036df90c0bc4b397e1d000033be8,0x27088007a76dbf86000003b62,0x61915baa73c00000229c,0x403a30a8b0e13ed0000023adc,0xcee3e86411ed57a6c0000133a6,0x10d09da6dffd77000002ae0,0x14c494b9d00b00000225e,0x1a126d71b2a46a000002ae0,0x59c23db26a560228000003366,0xa1c5b39a868f0af0000232e0,0x1dc26fe7cd06b6000002ae2,0xec321c2588458000002ae0,0x55809d58b296dbe000003322,0x8189c80e65e000002a56,0x1e88188a38ce89e000003320,0x6c6a1ba4931f8345e000003b68,0x9601e83ea539311000003324,0x1f859526fe4090000022e2,0xc2870682fd8dda000002b22,0x367038bf1162919a000003364,0xd190d7b95110000022a0,0x101d9185b410b66fd84000023b64,0x10dc5150cafa75c39000013b22] 302923515 0x9a08142926022020d820309a1c73063282071c580514038208e08ed091ce0d6f81606)),by decide +kernel⟩
private theorem hi32: Relevant true (16767552323584,274877906944,274877906944):= fun _ => ⟨(trial 19 0x507b84aaa1d3b324077faa4d000024cb4 0x19ebf2a610b630ce37c3e200000144b4 0x2035af04055c80808080100ab1c200aae04000000304fdc1a360522cec9f80f093e0446201),(.direct (cand true 21 [0xa9127833afc54000002ae0,0xd0352e75159e0000002ae2,0x34a38ca86000001254,0x273540829e0dc0000022e2,0x15bb2971a00000121a,0x328a9e3eb91200000229c,0xa81a36260ce82000002ae0,0x129aed4fd5000001a1e,0x1900d19cbf1df4a000003322,0x2414bcb95c4000000229e,0x48abc4b20a86000001aa4,0x225f043e769600000229e,0xd018a88601c00000225e,0x25a0947c63651bc8000003366,0xd2254a6990fc4000002ae2,0x2b0a161d696e80000022e0,0x1b5d11b92684bd2e2860000043ea,0x43b633c61399a507000002ba8,0x2c080e5341db7e000002b22,0xa40dd2e3c00000125c,0x480a365fb8b6000002a9c,0x137a1c48e65a7bc000002366,0x260e171310f9000001aa2,0x141d5dd38700000121e,0x181a70c8993c000001aa0,0x571f4b3245cbf6000002326,0x10ce1c7cddc90000022a0,0x130dc9d8fb0e000001aa0,0x9a418907d66000001a9e,0x56071252951c60000022e2,0x44b103a66000001a14,0x22020919ad8d40000022e0,0x34d16b149ffd248000002b26,0x78192745b6b7d0000022e4,0x1965913d7c70000012a2,0x321f41597bf6000001aa2,0x31821388126d44000002324,0x325aaf916d000001260,0x1a386858526c426000002b24,0x2f942171352910000022e2] 141157105 0xd99322c28a1808201033020282342448c0c3150a0e1c2a20a1400e04107021ce04871c0cb4406607)),by decide +kernel⟩
private theorem hi33: Relevant true (16767552323584,824633720832,274877906944):= fun _ => ⟨(trial 19 0x507b80ac21f2b32c3783e6b7000024cb4 0x19ebdabe129e314ab8061720000144b4 0x20a3300410410081848e10204082020200400000030b43e1ac17f62dbd4a00fc857046042b),(.direct (cand true 21 [0x15225146b90656000002ae2,0xd035487916456000002ae2,0x1a55c61700000124a,0x903550865eb6c000002ae2,0x15b73556000000121a,0x3b0ad243be8000000229c,0xa81a4927ed782000002ae0,0x129af15041000001a1e,0x1900d204c71f118000003322,0x2514e0c2610e00000229e,0x48ac84ca100c000001aa4,0x225f24427daa00000229e,0xd01a28f634800000225e,0x25b094c866b5450c000003366,0xd225646e11a72000002ae2,0x2b0a2b1ee9f680000022e0,0x1b5e12ba0087a9355ac0000043ea,0x437832d61739beaf000002ba8,0x2c080bd385dc4e000002b22,0xa41de2d3400000125c,0x480a4867bd32000002a9c,0x137e19e8da5ab1c000002366,0x260ea6fb0d63000001aa2,0x14215cd30b00000121e,0x181ad0ca9e8c000001aa0,0x571f603315e94c000002326,0x10ce3c7ce4e30000022a0,0x265bf3cd01fe000001aa2,0x1348692c818a000001aa0,0x56073c55560120000022e2,0x44b484bfa000001a14,0x2202181aae1160000022e0,0x34d16e54adfed74000002b26,0x98196f49b74c90000022e4,0x3967923dd650000012a2,0xc840016583de000001ae2,0x398220884a7e14000002324,0x325ab793c9000001260,0x1a386a00566d8bc000002b24,0x2f943b7535aef0000022e2] 177708853 0xd172e2c2891808201033020282341c38c0c315080e1c2a00a1400e04107021cd84871c0cb4202607)),by decide +kernel⟩
private theorem hi34: Relevant true (17317308137472,274877906944,274877906944):= fun _ => ⟨(trial 17 0x2285e1fe69c87d0f31983e04e6bf000045538 0x1e49daf1a9b84a8e3025adf707ac000045538 0x2035af04055c80808080100ab1c200aae040000003063281a4d07e2d02f780f2e3e0448a0f),(.direct (cand true 16 [0x1224ca402828959a64a05b1800003542c,0x122362122c2a7b1deeac28aa00003542c,0xf29c8529a33a5d78000003b9e,0x2648ef5342ae8a169bd23ba000034c2c,0x406a922d92cc4308d8000023b64,0x590d4548695930ffa7614c000034be6,0x520987e15522f49d05a6aaa000034c2a,0x3c21d2fcbcb8729c6e3000024368,0x34068a020ce90df30873d6a2c000035c6c,0x509a9211a6f82f54be582000024be8,0x2ab56ec56129367419cf6000023bee,0x412e8a306878850956eebb0000044be8,0x20beea0bccaa1d4c473c0000243a8,0x31299b4307ea72798fb8a6964c000035cb0,0x1203524c1c2b739acd22cd2a00003542c,0x510a96407d1120774135332000034c2a,0x676426dab671275d4b720e57a6cd5d4000056d34,0x1dc5006eb711a56d837bb3ce4530000454f2,0xa0a187074093a4d77bdd9ae00002546c,0x401ed21fe7785624e20000233a6,0x1c81410809d2ad986e7772c0000353e6,0x4fcd3f27e90d5a23200b96318000034cb0,0x2290c2207391c3a6301a30000243ec,0x88e3878f5d725a9fa3000023368,0x46d905a9d3902fc1358920000243ea,0x11b52ca257abdcc6a2bb0e60000024c70,0x2988624cc70e52b51b9427000044bea,0x10366a106fd07701fd82c0000243ea,0xa9b339aa1882580ff6120000243e8,0x414cba05b94794ae2addd2000024c2c,0x223734598ce13750f4000023b5e,0x149d5d437084c65cdb80a400002442a,0x892ce1b910b51892709f7f9f6000035470,0x2a3efa20c839d0f16c2b0b000014c2e,0xc87f8fb5224617b1bcf000013bec,0xb24e1bfb7054c2fa9ae0000043ec,0x80cc338330b6c20124e293a000024c6e,0x16f33349acdf25a41000003baa,0x6646548084740cc14f0d831a000003546e,0xf0dff8902203dc13eb33d3000024c2c] 15797498 0x14264c2c28a1808201033020282342448c0c3150a0e1c2a20a1400e04107021ce04871c0cb4406607)),by decide +kernel⟩
private theorem hi35: Relevant true (17317308137472,824633720832,274877906944):= fun _ => ⟨(trial 19 0xa1dfd6b2212332157857a170000244b4 0x19dbaaae147e309cb81e90c0000144b4 0x20a3300410410081848e10204082020200400000030c82e1ad97be2dd49180feee90462dc3),(.direct (cand true 18 [0x284e942aa729b88869240000243a8,0x836882ead49efab5ff80000243a8,0x1d492b346223c000002b14,0x1093f36ade2262f9f4e000023ba8,0x8b2355ceeb4c0000002ae0,0x41bad0eba122b20526000023b64,0x142741164b24a516e49a0000243a6,0x827b12e395a74a30000132e4,0x506a840da50a3290fed0e000024be8,0xa2612a0c31ab20f4000003b64,0x39ed5a013d9093d0000002b6a,0x690c6de680a1bf400000013b64,0xc3e0f6223b32c20000003324,0x409ad407aa6419ce2af64a000024c2c,0x2036961eb121bf690b040000243a8,0xada0846f87da51a6a000003ba6,0xa706fae113576e8219ce9ee5c6000035cb0,0x240fd9f80675d8452d009cf00003446e,0x9e20781ff4e86f7f060000043e8,0x1d48037bd813a000002322,0x20268a169a5351203c4000024364,0x34dd7fc30622ebae7234000013c2c,0x93221e01bd78a2f5000003368,0x41c84516b6a3d3000002ae4,0x600ab59c2f9500a2000003366,0x55b327eda4c9d2fafe4000013bec,0x2878ad5c7d2be71dc1000023b66,0x736238c4f4c82e60000003368,0x39a391324e441f7a000003366,0x152f06ea5956ab2b52000003ba8,0x79ccd4c2da116000002adc,0x1e783c3f06987232a0000033a6,0xd26b12dae52a77ed61e0000043ec,0x24be232a0d1e9b5421000003baa,0x1e10ed8e4a3ef461000003368,0x2e5058088574c29fa0000033a8,0xd4d02c47a20e1411a2000003bea,0x1b2cd1ae9ca9d9000002b26,0x406a2184d37215fb6b0060000243ea,0x8e7f908b95d0fb11dd000013ba8] 45513975 0x11f2234462b82a89817c0602200a04f2f41e02881e34c23c478ca0b02d94808c0ea1d434a040d21a4048da0540c06b0281a8d605387b1c00d4b240405a5b8b)),by decide +kernel⟩
private theorem hi36: Relevant true (17042430230528,1649267441664,549755813888):= fun _ => ⟨(trial 13 0xd1a415a055a4226efcfe06f6c81117f553324bdf162bac2800085a0cc1 0x42bc2011c9d73230f0c5ca856b930b316031a30f70ec9b3a000085a0cc1 0x214d020421084083126e10410402040810400000031583c1ba61122f0b9981106d1048a0dd),(.direct (cand true 17 [0x92a213c4c82c9584ce7b519840000055c2a,0x4ea28d845430d606d01b9786de000055c2a,0x47eaa8f5bf62c1415100001439e,0x1986235ff3915e6d1b69ffe9800005542a,0x2410256624691692537b4000044362,0x2b0a072d860fd987134e48a500000553e6,0x695089f21c17e9b90574ee841e000055c28,0xa6f0842332611e324ff95000054b66,0x1720234e8801c29705354621331000005646c,0x255128d371494bc1a506a2d20000453e6,0x688af8fcc8b8a8a15219c620000443ec,0x21049614d0f8dcfb280ed2890f80002653e8,0x5826c341c0af35d363699720000453a6,0x10b8b5a686cd07b55bf8d8055918960002564ae,0x50808d74d620d678cec192e83c000055c2a,0x1b982ccd888a948a4340aee24000045428,0x2167dd429c6179f1496f02b116e5944b7ec000277532,0x797823d0c47938c752c3237a05f6f000065cf0,0x26c026311883028ba7f09e733c000045c6a,0x6401e013905bbf92d2500000343a4,0x766088a48416d3981d7e46038000055be6,0x41b8c9432e6e0f856a116c15c11fc000065cae,0xe5a219c203e7ada830b2d9000034bea,0x10c920cc88a02b2bd2e67000034366,0xc5ab9602afed85186ea7a4c000044be8,0x18914d9da5293e1e867f561c73200005546e,0x800099c21c24dab9d492e8ef2010004653e8,0x1489c5bc24734a7ef50e938000034bea,0x4950e8d339235028b88938e000044be8,0x240056586059e1b0b3f578f1e00004542a,0xcb4821a8c5d4c18d6a9c000034b5e,0x4ddfcbf4438ca637e4efa8c000034c28,0x73336d06a6233971d300780e3c4000045c70,0xaeb99de822e74469cf37e09500003542c,0xdac931b14db6f2803e6815000034bea,0x880bc2a07309142dfd90c88000034c2a,0x2904b746b03b8d9a111da9a37a00004546c,0x3502ed37984587b9813f0000243a8,0x101e281cd123853b1d20bbd6f7b9c000065c6c,0xb1400ecc431251e0af60b6bbe7000055c2a] 19515996 0xd6312c49522892a5d02e21014135721d0510799e2348d320562d280208711c4697d86719c09358280b8d2098d6cd8a11dcdc0dd62f18235a8a)),by decide +kernel⟩
private theorem hi37: Relevant true (15942918602752,2748779069440,549755813888):= fun _ => ⟨(trial 17 0x8240c44df87de7242230766b2ebe4170db000276578 0x20137ba51ff3b7320e169dc68142e324698000476578 0x223a7904384380853408106d84c206c130400000031fece1c9d77230973981253d804bca33),(.direct (cand true 22 [0x5262ab13c090280000032e0,0x32232b941cbf080000032e0,0x3958911553000001a56,0x11e755e8e901ea000002ae2,0x1416ad46c8000002216,0x1ed137255a86a000002a9c,0x291193a167785e0000032de,0xc920c9aa7700000225c,0xd461d29cdf10eb6000003b22,0xaa1a9a6db6ec000002a9c,0x110979279103a0000022a2,0x54cbf8c784a9a000012a9e,0x3240ee56b5e4000002a5c,0x9b90aa9438f2d7a4000003b64,0x32622c33dc9ad80000032e0,0xb709321205c84000002ade,0x5872c915dd634a1aa0cd0000024be8,0x50d63b173f161cd6b90000233a6,0x9888017a1edfb8000003320,0x11236fd286000001a5a,0x1a61a4882a3dc00000329c,0x8b6e10ac46e2c01e000013364,0x4713f5aafae500000229e,0x6497ace75d000001a1c,0x712e186e581800000229e,0x18f27cd1b7b1f20000002b24,0x2063c756177f9f000022a9e,0x8e2e6a0e8a740000022a0,0x463470a2468000000229e,0x16d0bd62fcc5e0000002ae0,0x1445060a51a000002256,0x8483208f47d16000002ade,0x1c3227b84e2c382e000003326,0x2701d55ad5d3e5000002ae2,0x78b44adf7a1000001aa0,0x3186250cacf500000022e0,0xf3832604915aba000002b22,0x731f65cccb000001a5e,0x202113078703239636000023b22,0x3651a35c33b6b90000032e0] 399717509 0x1179c93925084891f2d40ac3e0120975a03704d83664c44488988154582710e61b636c6dbd219632c079a80a4160d00483698a09b8e13681dd5f72205eb48b)),by decide +kernel⟩
private theorem hi38: Relevant true (15942918602752,3848290697216,549755813888):= fun _ => ⟨(trial 19 0x50c15f1e6f5689bc26d0d798f02d0000554f4 0xdb9a02dfb4f86a7869e1b94f41c0000554f4 0x23358c04508a108767ac109afbc20981b0400000032d5c61dd677e3267f58140cd004f772d),(.direct (cand true 22 [0x52832d940e9b3c0000032e0,0x3a432d3462ca200000032e0,0x72b561c887000001a58,0x440757e9690cc40000032e2,0x24165dc528000002216,0x81e1bec63afc600000329c,0x5243a9d312827e0000032e0,0xcb20cf2afb00000225c,0xd4821368f0d21b8000003b22,0xaa1ac477bc48000002a9c,0x15498b29d16440000022a2,0xd8ecfe086524e000012a9e,0xca020c6039ca000002a9c,0x9bb0aadf3c93028c000003b64,0x3a82add42ca6160000032e0,0xc78d4913d666e000002ade,0x5876cd17de494d46a8424000024be8,0x50d57d166b191ced8d0000233a6,0x988a03da60df62000003320,0x1923f0d168000001a5a,0x1a81a6095a88400000329c,0x8976309645fac2a0000013364,0x4714359df6d100000229e,0x649dabe689000001a1c,0x712e88705e6600000229e,0x18f27e49c6b3de4000002b24,0x50c7aeec268707000022aa0,0x8e2ee22c91c80000022a0,0x4734b0af4b1000000229e,0x5b4280632ed592000002b20,0x14852c0d74c000002256,0x109066220c865c000002ae0,0x78c890584fcc57f6000003366,0x2ae1da7b11dee3000002ae2,0x191b6cbffd4f0000022a0,0x39863e0d6d8160000022e0,0x407033504c96d92000003322,0x731f6dcf0b000001a5e,0x20241507a94377afb4000023b22,0x3e71a53c81bfcb0000032e0] 489032584 0x209a1a1388919602878104560684c19888484c050b2606864646dd85c5c04d02828c820dae8946cd83d5b480d608)),by decide +kernel⟩
private theorem hi39: Relevant true (17042430230528,2748779069440,549755813888):= fun _ => ⟨(trial 17 0x342b84dd777f706a26b5a68199e4ea511000076578 0x39ae51e2b5bb02e1a26865024e3f17ae000076578 0x223a7904384380853408106d84c206c1304000000322b501cd3eda30cb83012ac2504c2707),(.direct (cand true 19 [0x14c94946325b1cfb74bea2000034ba6,0x4c8dd22365b8113763b84000034ba6,0x412a231fc4d2851000003b1c,0x9a122187eb3aa5788585c000034ba8,0x1031e298f6c9411c0000232de,0x2c87b6e1274f968d594e000034362,0xa64a8911aa970600bf156000034ba4,0x2b09138973f4142dd000033ae2,0x8403623c1e276c39a28e71c0000453e8,0x502b53175831cd5d37a000034362,0x55468cdb03ca9a8964a000023b68,0x22995442eff6b10d260a8000044364,0x40cd1c0bff5589c4ba000024322,0xcda71c106d60ace5d97a1fa00003542a,0x480dd46255d4d000515a2000034ba6,0x1442f3a09a8024a4308a60000343a4,0x1a1f09d6608167bdd8d22d554fd020000564ae,0x19013baabb22ff1c3db68db67000054c6c,0xa023c609005829057a0ba000034be6,0x80199441fc3eac5c000023320,0xe807d361a527a22d4046000034b62,0x459137c063211d112f17182e000044c2a,0x8a16c250aad3ec0c69000023b66,0x115530a31eac745fb0000232e2,0x11bc0037c36186acdbe000023b64,0x56de6b2dfb5a6b499659a0000243ea,0xa8210aeeeb8933bf6df000044364,0x81e7429dbc861474dc000023b66,0x54fb73e94c2c1a4924000023b64,0x505965067de8c0665eee0000243a6,0x454a38721a03faa60000023b1c,0x52c2430aca5077e406f20000243a6,0x4497299a26f3bd3696125a2000034bec,0xfa17625a6f6abee49230000143a8,0x1c9cd1b7292c9fc80d000013b66,0xc8b06c54c30a686e6000003ba6,0x203b1b83e52f11f6af9fe0000243e8,0x403f3e605a667359000013324,0x8310800a105f0400cf1c98300000453e8,0xd40fb23144b5707adf861000034ba6] 71869968 0x2faaaa9489921682880104d68704c19908484c858b268786c6c65e0646404d02828d028db089474d835637815608)),by decide +kernel⟩
private theorem hi40: Relevant true (17042430230528,3848290697216,549755813888):= fun _ => ⟨(trial 19 0x52c15cfcef348a97269c879c4b6f0000554f4 0xda99e4c8b2f877b466a1b9836120000554f4 0x23358c04508a108767ac109afbc20981b040000003305261e1180632a0900146c9904fdb13),(.direct (cand true 20 [0x2a56ac38c0b441a8e2a000024364,0xa238983cbdf498b4c60000034364,0x212c4d8a20a12d0000032dc,0x144491c8d7089e8459aa000034366,0x101d11574e15a8400002329a,0x144211e85a13868ccbdc000034360,0xa0589a3ab0834b22370000034364,0xd0a4f458c16a2d90000232e0,0x440dd2c20523cf8e4c416000034ba6,0xa175835770fc10078000023b22,0x45450e6532cc463d8000023326,0x16971241c0684bd4fd8000034362,0x40d27038cc5f6f322000023b20,0x2129ee8062d503d06c83c8000034be8,0x2838ac2ac1a4542ba56000024364,0x20c9f0a5611471add4000023b62,0x2444279b141897f6e4bc12c74b6000055c6c,0xd00e923d05c3311e74cbbf00004442a,0x208640a0024a883d1300000243a4,0xd94857245208000002ade,0x281aa61cac29ccb536000024320,0x274ae2e541d643aeb942e0000243e8,0x41c151b199ff505000003322,0x618c7aa999f85000002aa0,0x17813fa406218032000013322,0x793731fcc1baad2fa6000013ba8,0xd0441a0bbf49c21927000034324,0x83c2bd6236258a4000003324,0x545d4539cbe537aa000023322,0x5ed41a0e833536fd6000003ba4,0x142084ce139e320000032da,0x51a30d9d1201a29ae000013b64,0x4078318a40984f3b110500000243ea,0x2ab82b62dae974f9b000003b66,0x62eb26efcc6ffb5b000013324,0x3458790f0cdb66e2000003364,0x80fce03ce2c4b65c940000023ba6,0x423cbf71f432f0000032e2,0x3102385906e8f0391eb0bc000034ba6,0x18439d169edc6a722df000024364] 128363371 0x15254a504912c084010958384846044898145a50e1a346ba162c09a0818d04357088d341d66602b07)),by decide +kernel⟩
private theorem hi41: Relevant true (14293651161088,5497558138880,1099511627776):= fun _ => ⟨(trial 19 0x12a01a1b90de1a7d87dda276ccea767a08e7b000686534 0x1c019bf64e2313c1bd5e1b7c0e3e3b9c705e000686534 0x24ca59047711e08ad8f210e10e020db098400000033d7c81f6b8ca34f1d20163a03054b89b),(.direct (cand true 21 [0xa2193946295afa2253faa000044b62,0x1a20c5142a58a241d9b28000044b62,0x88a64675705dc0f000023ada,0x6883ef462aa24c021da2000044364,0x1640c4a39a6e010c000033a92,0x6e60804005d1343936e32000044b5e,0x122914d183854c194911d8000044b62,0x8116c1fe726af40608f000243ade,0xea22f2562225a6801a4e380000453a4,0x2992c511a58f3eb7db200003431e,0x48b529c4335155a3788000033b24,0x2119355ca67fffe6f2b40c000254320,0x2c0b0580542f376765400003431e,0x10a405a39f30e952f2093627a60002553e6,0x2208c1422a58c23355448000044b62,0x121030bf0b2ac4ad6dcc6000044360,0x20c5d1429cf7101aaba422a5b14877000027646a,0x2a4012a303ee2875944f94277000064c28,0x248023c10b81afd4297ccc000044ba2,0x6207e0e2a3c256080000332da,0x620025421f3fd5484f3e000044b1e,0x65f511b6e32158a3f95225a000044be6,0x108eb905874c4bce07000033b20,0x105f1834c964c5c700002329e,0x92b803229e54444cb8a000034320,0x24f5991223fe48f696ad7a000034ba6,0x1000b28429b31e0a3bb2397000454322,0x2a9f7821dc92592c80000023b22,0x9491b1289905809c1c000033b20,0x12017db81d0801badc8080000343a2,0xaab858859009d5c2000023ada,0x285c65604cee929d1cb4000034362,0xa204800c503a42f2957954240000453e8,0x1af6af02f965b97403c5000024366,0x1b8f9e02ca4da606c7000023b24,0x80e4c89cbb87adc670000023b62,0x1915124006e8fe2a3307c4000034ba4,0x2888e1e01bb99f1d000013ae0,0xd2460af0bf087db21e87c0460000553a4,0x7500e7791a47e693f7e27000044b62] 355887900 0x6104122105821800d41830981c73042a418514770514030208c08eb0714e0d6c00586)),by decide +kernel⟩
private theorem hi42: Relevant true (14293651161088,7696581394432,1099511627776):= fun _ => ⟨(trial 19 0x9540d1dd88684169dc5122fc1cf19efb1eb51000686d34 0x6214e7be888f269f444624560eaf53ad6f86000686d34 0x27223e04aed4508fb82411422842135f78400000035a71c2235fbe39110381a476f05d2d31),(.direct (cand true 22 [0x52456b630ca69e0b7d8000034320,0x124349632bdea28e486000034320,0x129a443d0035ef0000032da,0x24c410c756415012492000034322,0xa12c10b4f5a8f000023254,0x1420484e0f55d2574a6200004431e,0x5325e9c44bf877a9f74000034320,0x4e83908cdff1b1fb000033a9c,0x2188c54827514a4ed4e3e000044b62,0x128995a4192a4a4aac000033ade,0x909960572060529460000332e2,0x225d697a5c622156ac4000043b1e,0x405a660d3ea1a4452000033ade,0x2a07252180eaca292736ace0000453a4,0x12232b034bdea1ec118000034320,0x5106c901ac4c6788558000034320,0x83313867cbb81f57c06b7eab342c000265c28,0xaa4227266344bde5c0cc869000054be6,0x2807e28e046f616ba7a000034360,0x142fd05ef4083a000022a98,0x32000b026825a6afb40000342dc,0x11ec01de7428c8c4a965e0000343a4,0x13de072bad7de1b0000232de,0x10530826eab3ffd00002325a,0xad9488cc1f12e7528000023b1e,0x2bdc250ae140421b97880000243a4,0x40036115763e3941a113000443ae0,0x1022802bfa512a5a2000023ae0,0x1551a3157193582e0000232de,0xa0d1d834838fa1068c000023b62,0x416c715c707d13000002329a,0x14b3b007b0455ea334000023b20,0x320a3c5d0350d0ab5cf696000034ba6,0x6e570378d702a1cc3000013b24,0xe4de0db74170eab0000132e2,0x10100d0ba6821ef712000023b20,0x4044e2207db28b95af1e000034362,0xa3521bd714d37d00001329e,0x1228c1ba3b8564fe129e23bc000054ba4,0x192041dd1e9f3be7d1fd000044320] 575067517 0x58e3901905021800d41830961c73042a210514768514030208c08ea0714c0d4a80586)),by decide +kernel⟩
private theorem hi43: Relevant true (16492674416640,5497558138880,1099511627776):= fun _ => ⟨(trial 13 0x565800e40254ac5812b46058ad18eeeadbe085fc72445c88ea6dd0fff4f4c14c80212724d41 0x9a940340712cb8560af3a937749950fbc25ee29c2dfc445f1c6a976a746a7a1300212724d41 0x24ca59047711e08ad8f210e10e020db0984000000343f301febe0a356a298170dcf0558c9f),(.direct (cand true 16 [0x40223b822651b04d057e2d703bd32d8895332c696e008a974ac,0x213b800e39b10ec37ea7543feb0e5e9db33819ea000a974ac,0x1e2eb3f6374c2c3c3c4e42b9b70e1000656424,0x4466821c6f6d21449b48589425d56d4ec248ad90000a974ae,0x20e0fab0b8751b2990b6aaeeeca4ee8c0006863e0,0xaa90181cc6a0623608c586509a610fce4fa77e0008974a8,0x402251833453360645c728f8427af190746f259f72008a974ac,0x10008d84102942fb73056b58fdf19dba1cca9a63004c96428,0x1a80c51ec9f058da14fb423d953cf2235c520db4000897cee,0x1328102e3c0d98717663dd63c922e2d1c72c000886c6a,0x4540cd28e59d6dd650d69af4c5dee48544c00088646e,0x80089f2009c3a5476a994865b41b310fd0f94d7e788004ca74aa,0x88e40db388535b4d5cc057cde89bcf5087c8000886c6a,0x20422f98442fa496ca9f23d410602b8f8884d7ad56c5c004c97d30,0x40024a000f4a2d44c38c2d1e30f31b0c9832af1be4008a974ac,0x14881ea24800934cd0c00bcd769f2e349e650e0006974aa,0xc0822a97042fc9052b614a7e2ccfdc1bb460851ea29f62e3f376004ec8db4,0x25910011d7042c0a4d303f9ffe0157bde31d934c68ed000ab7572,0x3668ba3bc01c7ff9258b3004d335bfcba4c240006874ec,0x18c47b8e1b24fa51742400e79c452cc000475c26,0x1b0a2fc79c02011e2c042122a76971aacaac8000697468,0x247880e63d65f31c65d904681906d128673ab5b3ba000aa7530,0x9500774bba3de7481044ad7b0dbbcd33f00087646a,0x2504a1b62d7824d8b62829520796575000875be8,0x1afc0dc628ca6620828c464f4e70d921a68d8000896c6a,0x116e81b8c15960ea03b4cd8d824c03ad18dd3994000896d30,0x200046bc0807022ce9c8471057e17af65f8b46a48b25008ca746c,0x5b0496a728850fec2f4fdb04bd9a7e44800067646c,0x13701b265a4e49373e4575327196cd4fc9400088646a,0x11462fc402e2b376019a8aea0705cbc7d3c000476cec,0x9282c2ed962ed8fd9002e290562ad60c000876424,0x453e0acfd56db2809c70ecea098480725e20c000886cac,0x1860802384a22202050186109ad1b4a8a3b7b2039cc000a97d32,0x456c38c9ef86ea2dba2b6e1fdb6a467abd1d000876cae,0x77a02f2732da60f7b650b7af7390cc1b69b00088646e,0x9225121a4b9217e884669f41c66b9b9fa0004764ac,0x203862191a91454477805334fa68a2ce638f280006874ee,0x4df0335c16e09d33e483260afb0f4d7a500067642a,0x71e90032a5ec9300aa4e1a43087fe102882b7f60f10000aa7cee,0x3f60037ee544044816cad19f29aff9e91f4d3450008974ac] 14956641 0x81a6922105022000d41830981c73062a418514570514030208c08ea8714c0d6b80586)),by decide +kernel⟩
private theorem hi44: Relevant true (16492674416640,7696581394432,1099511627776):= fun _ => ⟨(trial 19 0xa0224b20edc86757f2235804e11c7b9353f000686534 0xc029ceecf202a823e3e2a218daa83b484f8000686534 0x27223e04aed4508fb82411422842135f784000000361b8822cbed2399d2e01b3f8905e213b),(.direct (cand true 19 [0x280ab38897e65848dc49ab4f663e2000665be6,0x28047b890ec5624d1a3eac927cdfa000665be6,0x1326cb4ca1a8aec092aef3000234ba0,0x500cf7941409f4b0b1125d2c9d524000665be8,0x48c18ac0d419104b086ace000254b58,0x1406a12009402ac106c00ca54aa1c2000475be4,0x44082e84419c5cc519a98a29157c48000675be6,0x38099bee0132d318c6ee715997000465362,0x200909702386af6294b7c69dc2ba34e000476428,0x2821a98a6eb4e4f3862a472a3040004653a4,0x43a8ee6fb64f4f0d9a9297c62000454ba8,0xf02885dd2740eb4cf96084bf38c08000675be4,0x2470ab7832607ee2486ba66080002553a4,0x3e054262e4a61052036618f252a1da58a000676c6a,0xa04a3838ee63e3ddaa9abfe6b178000465be6,0x1099209d64c01c1ae61b914959e000065be6,0x15980d12d590da1e1b2220bf1481abf9864e0540008974ee,0x80255a3830c40a4e4309f1f8e18ead7eb0004864ac,0x1968011b7388d20446dbb873c06000065c26,0x7e4324c30c89d3de277a4000044b5e,0xd81e102160628560f737dec28000065ba2,0x94384679d04338ecf82f2206f16cf6a000475c6a,0x1003224f4f613a93cb46f4bc7000454ba4,0x8a1ce94120e9c6d35714a5000444b22,0x18e4295e7422965873039abcaec0002653e4,0xc71d8b7d37d107c4a08fa7ddbe1c00026546a,0x480021345e12a08e7a7fba2ab50ed5000875ba6,0x4266324d160e90f2150b57fa00004453e6,0x10856b150fc51ae7674d2f774000454ba4,0x1d010366ed83897dc3f588b236000055428,0x10a341db84c27badc3c88f06000454b60,0x332198d295914f775949356dfa0002553e6,0x8a862148fa2ed0ac9eae2a6b665f4a00046646c,0x4f4c5fa1b2066ee55bbb5027b10002553ea,0x306b989c79a7dc3f51878970f000254ba8,0x610a40c6308b53687dd7d92e0000453e6,0x1e31cd3d0fb061ba5e2c88dd3ae000055c28,0x112294862e25b90ec94ebf71000254b64,0x2120431e8b806a9210858c8020501f0d09600068646a,0x208c530014fe8d1f9745edb0f4a9f000275be6] 98597095 0x6945122105021800d41830961c73042a210514768514030208c08e98714c0d4a00506)),by decide +kernel⟩
private theorem hi45: Relevant true (9895604649984,9895604649984,1099511627776):= fun _ => ⟨(trial 19 0x49240041558d2a4f9faddca28bd5220e7b2c7d9000896d34 0x7420e32d1cd4af09fd5cc61df691af33ae6156000896d34 0x29cbc184ec4ec094f20a11a7b982192e284000000369210241aeba3c928581cc589064bed5),(.direct (cand true 22 [0x58c48be06b0ca68a782000034320,0x10c2a9a03a4aa8ed1e2000034320,0x112b69489117dcd0000232da,0x20c2d041331955d0f9a000034322,0xa032683c372c9f000033258,0x141041500f53627d4c4800004431e,0x5145a8a20b246f299fe000034320,0x29c7ce689061a45e5000033ade,0x21108d401f42525692904000044b62,0x289852256f23644c8000023ade,0x9199790f187952a620000332e2,0x811b576abdf626d67a6000243ade,0x242ab41e8291fbbcc000033adc,0x20ac91ca122c263c9573288e0002453a4,0x11226a6229eaa10aeb2000034320,0x51066921abae6ca82d2000034320,0x1249451989222096214d88e8f408000066428,0xd2109a072a1dbb58afa787000054be4,0x2051deac49da6f5d2a000043b5e,0x442ca9046b5f799000033296,0x15808c91a15ed09aaa0000342da,0x47949fcc43c9a9a0972000023ba4,0x38d4c4305a4ec053000023ade,0x358527232276e300002329a,0x5038ce8544f1867af0000033b1e,0x142db2f0060584a6b92a80000343a4,0x8005e3eff795a3ba77d0004432e0,0x11208c07b9572a020000023ae0,0x4651b174b9ac561a0000332de,0x52364202472913109aa000024362,0x10dd245c3a0c17f40000232da,0x15333418a9c5f2a1ea000023b20,0x34f2703714dcacac6da3e8000034ba6,0xb3b5610858b1ea6d09000023b64,0x320f2e50559f100d0000232e2,0x212524276045a902b6000023b22,0x44d572f0fe090e4dc46a000034362,0x132a6a61f34fcd0d00002329e,0xd1c6095077076eec131e8a320000553a4,0x59006e3e226c3ee7ad8b000044b20] 666025831 0x40618e10e4821800d21030961452842a408514968514030208c09098714e0d4a82586)),by decide +kernel⟩
private theorem hi46: Relevant true (9895604649984,12094627905536,1099511627776):= by
  intro h
  unfold activeBox at h
  obtain ⟨d,k,ha,hb,hc,h1,h2,h3,h4⟩ := h
  norm_num [Jet.unit] at h1 h2 h3 h4
  exfalso
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 by omega) with h|h|h <;> omega
private theorem hi47: Relevant true (12094627905536,9895604649984,1099511627776):= fun _ => ⟨(trial 19 0x9740247478b6941788d4923175d0bc97bb7db1000696d34 0x3020e37c3cb8a187a7537626bf104f2bb6df60000896d34 0x29cbc184ec4ec094f20a11a7b982192e28400000037136024ade163d0b7181dcba306592c5),(.direct (cand true 22 [0x59452be1ec86ab0bc88000034320,0x11630981ab7aab8e714000034320,0x113a274b9097ea10000232da,0x22c3d0c3d5255b12502000034322,0x284b46b0fe6943000023258,0x14204956115dc2bc56b600004431e,0x52460963ac407aaa888000034320,0x10e26b0633729bceb000033adc,0x2188a950284c927a14f7c000044b62,0x2a9a5839992654df8000023ade,0x909c745f8c6dd318c0000332e2,0x2240f6de024602ce725c000243b1e,0x1445972253c26f4530000033ade,0x20a6921a361caa889e7b75b40002453a4,0x1222cae30b3eab4c36c000034320,0x510709a1ccda73690d2000034320,0x41a0a451de88422b73bed020a9cce000266428,0xa2421b2f668427e8b7c4f29000054be6,0x589ff92878761e8830000033b60,0x34af03100e5dab000023292,0x2b00daa30535d2a87a0000342dc,0x10ac49864438c926a54c60000343a4,0x18e422729283ca05000023ade,0x415820f2b29794b00002329a,0xa1731c0b9123088114000033b20,0x146dd2c06e1c6497bb7b20000343a4,0x8010e47d53cfa91ac830004432e0,0x11248813fd578ab06000023ae0,0x4259a11661a75cb20000332de,0x503840034b311591aee000024362,0x105e1c045808d8920000232da,0x1434b706b72630ae18000023b20,0x32727c4f08db98b02d7842000034ba6,0x1bbda00827b26253ef000013b64,0xa2e665734ff15510000132e2,0x21251e1f6885190812000023b22,0x44559290ce348d65d23e000034362,0x12286222c340d22b00002329e,0xc1c6091887076dec14fe802a0000553a4,0xda00ce26248f5e5bcad1000044b20] 554279296 0x48821010e4821800d21030961452842a208514768514030208c08e98714c0d4982586)),by decide +kernel⟩
private theorem hi48: Relevant true (12094627905536,12094627905536,1099511627776):= by
  intro h
  unfold activeBox at h
  obtain ⟨d,k,ha,hb,hc,h1,h2,h3,h4⟩ := h
  norm_num [Jet.unit] at h1 h2 h3 h4
  exfalso
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 by omega) with h|h|h <;> omega
private theorem hi49: Relevant true (10995116277760,15393162788864,2199023255552):= fun _ => ⟨(trial 19 0x4002b78206201d92640269c94d898a9d05751f26891780a51c47e3b9cb1110c7d74 0x804d564140807906218470337e99cb9d9a5e6ff18f8c9245bebde7a440910c7d74 0x325c5405a5a5a0a3d70a12bb514228450840000003c00dc2d56a4a49f2a382af372080c4db),(.direct (cand true 22 [0x221a24b6174663de103cedd76f518000865360,0x41402920180725ec1266a37911786000875362,0x46070e0371dbe032cc73f99b00066431c,0x45022920c944d5481f5a2b65d4f62000875362,0x146047aa3cc932661dbb711df000664ada,0x2a0d50442ad4fd0ca8a0128297780004753a0,0x100001804c1e2d0a0ab18f480194bae5b6008a753a0,0xb441983d6cb3be582aae6b4ce3000874b1e,0x820c1424ca09d6542ed4dd69699cbc000875ba2,0x804491e85688ed0ac66b6cfe000854b5e,0x220878792496834ced940158a2000464b62,0xa60042020a73f268432a190189b94000a85360,0x4950a54e368e4e04c6ac7485bf400066531e,0x100216440cc0ad0e44d4ac6156be326b424ec004a863e6,0x200a02224a83134233b109c0af1e0000865360,0x220eb90121eca89287f94d6d25e0004653a0,0x20115a88614ed095c846a508bfb3f04a0854c0fe2004a974a8,0x310092ea2100e49ef1d0e5bd78ac47ad000685c26,0xb7400a563e3ac0cfb15b77d75a2200067539e,0x1941a24c9dfc85d70fe5d27b0006642da,0xc68882802cabaa1520d6512a8cc00067535c,0x8a412497ecd64ee5515552022462c0008653e4,0xe0188cc06a99286bc1b5ec75000664b1c,0x301893d72132fc5410dfa3000654316,0x7064405f7ec101f09c928b222000664b60,0x27c296439c7dcd0ff302168f456720006653e6,0x80000e84000a4b4c4f89aae0827add099008a84b60,0xc0051e49ea001e4d4dc8cfc0000654b60,0x1c02389a19d0c0df4447278e4000664b1e,0x705ad354893701f7402d9d79920006553a2,0x40a3275342d0c77e054b432000654b1c,0x3831c32766230173a3d10ae77e000665360,0x8102f82616b2e35e0af237e4016f1e96ce008875be6,0x13844d7a590c84152b0d6af2bf0d0006653a4,0x4412905973ab1b4ecdd4eef9f2d31004864b22,0x86344aab809437f5a0d754576000454b62,0xc1a1108271d0b8d30c583dc465a59a4000675be4,0x422881b2956e4fc680c3d1d2f1000664ade,0x1090050692101ca4190c012421e383be79b043e7b61a00cc96c24,0x401110800b763c08327878d04d36b3de7f7004a85ba0] 633878333 0x198888980617a081880106e08786c1a50bcbd38811be018949546b09c9c0d6040216019e3c0bca570a673b032788)),by decide +kernel⟩
private theorem hi50: Relevant true (14293651161088,9895604649984,1099511627776):= by
  intro h
  unfold activeBox at h
  obtain ⟨d,k,ha,hb,hc,h1,h2,h3,h4⟩ := h
  norm_num [Jet.unit] at h1 h2 h3 h4
  exfalso
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 by omega) with h|h|h <;> omega
private theorem hi51: Relevant true (14293651161088,12094627905536,1099511627776):= fun _ => ⟨(trial 19 0x740931e4be805450d40a4002cfc947d56a15000686d34 0x10224e3bec098e4d2525636c60f664bd046c6000886d34 0x2cd8c285306eb09a90e8121212021f1db0400000039a4e628c02ee4298920241643070e9e3),(.direct (cand true 23 [0xa9a7045f2342780e000023ade,0x4a1eb48b6665c8bb2000033ae0,0xa94d5f8374ad000002a9a,0x4a14a4a31166aa9a6000033ae0,0xa0e98c2ad9b6f000023254,0xa216b818fccf43f86000033adc,0x1289e6061e828c6ace000033ade,0x138772e43d09ae100002329a,0x12032c434bb6c0ad2d8000034320,0xaa0d9880cc4b3980000232dc,0x229241a431f8a4ac0000232e0,0x4fc5e635497648b60000332de,0x10a2881368c1ade6000023a9c,0xc694a681ac5f5b321370000034b64,0x288e6a4db034879e8000033ade,0xa8857094052415ee8000023b1e,0x8ec8c904202af19935d16a27e000055be6,0x1280789ec88639a9e87df0000443a4,0xa0174130c5e1a57dc000033b1e,0xdb2a1bec9c000002a50,0x281390e1e4991fd2000023ada,0x8d24f6f863a12150a6000023b62,0x23a006cc96e4c900002329c,0x5a10b1ca5b3f000022a58,0x12dcf275b8c54d920000232de,0x15b12b2194726021202000023b64,0x2412bf90cc7fe0b10000432de,0x2930d2418a63d80000032de,0xa6a0436481b82600002329c,0x14102204ada4e4aae8000023b20,0x14450d5f07d18800002329a,0x12e1d0fb79c26a400000232de,0x80ab42b00c9b2daed5be000034364,0x4fec0f1cecdd2e41000013322,0x1c3845c0d77930f0000132a0,0x80b0e173014492920000232e0,0x21352617c786e90a8a000023b22,0x22ba362deed41000012a5c,0x205082dc6109edb070f6c32000054b62,0x1e816ce8b316c02ff2d00003431e] 857999552 0x40a28e10e4821800d21030141452842a008514758514030208c08e80514c154800506)),by decide +kernel⟩
private theorem hi52: Relevant true (16492674416640,9895604649984,1099511627776):= fun _ => ⟨(trial 19 0x540d29948a6f53c4c56a3c8b4e574fcafd8d000686d34 0x621ce3729084e41c441e324a8df37bc5f67c000686d34 0x29cbc184ec4ec094f20a11a7b982192e2840000003817d825fd98e3e3c8b02001df067a207),(.direct (cand true 21 [0x208c829a1c4587d9b201d4a0000454b62,0x4091061faf0b6e12646229de000454b64,0xcf321279403fe4f000013b1c,0x9106162bcd0ced679aa7a8000054b64,0xa084fa107097d0e8f0000442d0,0x6928568ce153a9cd44dda6000054b60,0x8ca19cda26478028bd9798000054b62,0x409fe02e56a3275357f10002442de,0x149c03a3022fb186b4c348460000553a4,0x26c47cee64fecc08c6ba000044320,0x464884824487b1e4a7f04000044364,0x844cf50888b2d2c0b750a66000254b62,0x281386e80bd84a1cb290000044320,0x10a4f895c8b000336f52c0831c0000255be8,0x4c818f9ba4d7243295e396000054b62,0x129020d58217b1a0a15f00000044b62,0x1a0e518c4a46715268c983af70db727000047646a,0x352608b213e8c24d98f0db028d000065428,0x268115d40f4174e0c9c9e8000044ba2,0x3013f48d2d7f0d8a8000033ada,0x6d0005cf18163d1909142000044b60,0xc1aa44545c88649f2f5b9d4000054ba6,0x963c8218b42a49bd63000034320,0x849609249a491fcdb000033adc,0x225bd91a37ce107e11716000044362,0x44d7804213f21d10a97fc90000044be6,0xa002f704e03bb4244295643b000454b62,0x291294c1248a175182f8000034362,0x2286608a60d04854d672000044320,0x2403cbf84298c47027bfe0000343a4,0x2527e58c24d051343e000033b1c,0x49edc5f1be8b97658d14000034362,0xc026a08b70c2c692bdda3fd00000453e8,0xcd7d2b47bf0bc1a44477000034366,0x5f47e2cb72e557e3eaf000034324,0x802943211bb1114a22d8000034364,0x104256c4106f3e8308bd74e000044ba4,0x2ac8ede7630d5fb8c5000033ae0,0x802e4c7022014f0735c5062ccd29c000465be6,0x16a60317e24cd0fe9a603f7000054b64] 309595467 0x61041018e4821800d21830961c72842a010514760514030208c08e88714c0d4880506)),by decide +kernel⟩
private theorem hi53: Relevant true (16492674416640,12094627905536,1099511627776):= fun _ => ⟨(trial 19 0xd4092d8ca66d7299cbaa43714e8a47dcfd95000686d34 0x96228d76aa88b033d49e63ac68e2e3bd7aa7e000686d34 0x2cd8c285306eb09a90e8121212021f1db040000003a36cc298bb464355c802569c40722ca7),(.direct (cand true 22 [0x1343397d3445a1cb90b66000044362,0x490c8998d9e2dc293216000044322,0x69340b2e0869b10000132dc,0x490c6580f1b51cc56e68000044322,0xa029a91003f1af3000033a90,0x1298b23d0d233c8648f0c000044360,0x9b120ba9ea1d0beaebaa000044360,0x13c8385ac6ff32cc9000043a9c,0x2a00f1a6376a6b37dd77c000044b62,0x124123431f47f380744a00004431e,0x125274c4d3388ad518c000033b22,0x2109b14a4ecdb7036e9af4000254320,0xa1299080ff7b0367e60000342de,0x455365c4a008ec756ee482800002453a6,0xd4885e8c1e8dced0f58000044322,0x164243009a314994d064000034360,0x8429c8a9c3b32d39c72cc3eee896000265c28,0xaa8228006dc44663d7da4c5000054be6,0x48046d91838798ee1b6000034360,0x6167038dec1c9320000232d8,0x15007ee1c2b653953a600003431e,0x40b524a3dd0ff77a2e06c000044364,0x50f441d87250d2f7000033ade,0x56442d932278e500002329a,0x95791243b3c236a080000033b20,0x25dc7462fcca88dd448d00000343a6,0x800a521502dc89b0a6c303000454320,0x54b29169be672d448000023b20,0x291b4a71d3a5d7902000033ade,0x504344045b093cd697e000024362,0x11518d1eb4c34a458000023adc,0x15f9b425e9c6a0e234000023b20,0x20012d05b0d6370b52d7df0000044ba6,0x5f8128238bab1ba432d000024364,0xeb1f4d0e9f6932c4d000033ae2,0x202b18139e44b92a08000023b22,0xc0ad44411e831a5a228e000034364,0xb51d0c8c1395e0a1000023a9e,0x20080d140b00d709753a1ea6c9a60004653a4,0x3d403bcac5dd87eaf1dc1000044b22] 580559704 0x50e38e18e4821800d21830141c728429e08514758514030208a08e80514a154780486)),by decide +kernel⟩
private theorem hi54: Relevant true (14293651161088,14293651161088,1099511627776):= by
  intro h
  unfold activeBox at h
  obtain ⟨d,k,ha,hb,hc,h1,h2,h3,h4⟩ := h
  norm_num [Jet.unit] at h1 h2 h3 h4
  exfalso
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 by omega) with h|h|h <;> omega
private theorem hi55: Relevant true (14293651161088,16492674416640,1099511627776):= fun _ => ⟨(trial 19 0x3240335d5027ff1eae2fa4ffd502d17f9ea2b000886d34 0x45423ccba704aa831f600e4ae38fe4dbf45128000886d34 0x34834805d17460a72f0612f684c22b63c840000003e344e30de8da4e3854030c05808941f5),(.direct (cand true 23 [0x51442882c9948729a9e000034320,0x4a26d4b3eb7e4a8e2000033ae0,0x392a37d0d6117000012a9c,0x521ccccb727d8c3a0000033ae0,0x29538483687bb9000023294,0x2d0384d115862ef653000003431e,0x96933a469b86be8d52000033b20,0x468bd425aea5d5900003329a,0x24469d089aa5ec104e0000034322,0x2893424947a0145d2000033ade,0x22ab022e329cb9360000232e0,0x8ed34c839d9fd603e000043ade,0x142cac049510f3dd8000023adc,0xc7962c414db56fd27bac000034b64,0x1488bf367ae85c96b0000033b20,0x2213b916a5461a8384000033b20,0x10442114a649a39f4033e897cee8000265be6,0x12885827707939c2ea7b30000443a4,0xa11379a0eeec95102000033b1e,0x6fc7357294bf000012a96,0x4405f6282bd9a267c000033adc,0x2bd135de4bdf4d5854000023b22,0x119103a03af8a900002329a,0x5e1126c27f55000022a94,0x13f163bc290f666a0000232de,0x15f5322fa732bd260ba000023b64,0x1b0499a122cb4f237000043ade,0x1295154f1da77740000232de,0x5393290f94647640000232de,0x14142602d1e602dab0000023b20,0x154615f70d1ed200002329a,0x4aea40d88c48888fc000023b20,0xc0ce82b05fcc306f46d0000034364,0x2669413642d89562f000013b22,0x25c8b4dc2e199f570000232a0,0x80f8c1ffe178af1c0000232e0,0x4044b1408c8888254ace000034362,0x9172b143783ef7100002329c,0x10040586050c5384355d0b17f59a0004653a2,0x1d2041ed1e7e5b0d9b1d000044320] 809904584 0x38c6611900100381060914aa2238218d3418c0a10140770a55165a0485)),by decide +kernel⟩
private theorem hi56: Relevant true (16492674416640,14293651161088,1099511627776):= by
  intro h
  unfold activeBox at h
  obtain ⟨d,k,ha,hb,hc,h1,h2,h3,h4⟩ := h
  norm_num [Jet.unit] at h1 h2 h3 h4
  exfalso
  omega
private theorem hi57: Relevant true (16492674416640,16492674416640,1099511627776):= fun _ => ⟨(trial 19 0x1e80e42e1bcdaa095af64a21f9d70bc01a1a7000686d36 0x4490244b342e09e61ab54ae4d400e7bf3fbe778000886d34 0x34834805d17460a72f0612f684c22b63c840000003ee8ca31f18b64f372b032905e08aee0d),(.direct (cand true 23 [0x534489846ab4958ac58000034320,0x148abd468ba8cab97e000033b20,0x39287870a6171000012a9c,0x1488ba4e7be8d8d440000033b20,0x85af0a2aa54bc000023290,0x2d03e541462733a717e00003431e,0x24a452925caba8029c04000044320,0x2b41aa9227cf9771000033a9a,0xd81f7e253cda0f924b8000034362,0x2c9552616ca554e74000033ade,0x22bb25b142dabea20000232e0,0x4f654690bbe13566ce0000442de,0x295b560f56219464e000023ade,0xd7992a01ff0f6f72b3a0000034b64,0x1342894488bc956a856000034320,0x2215bc1ab3e67a9018000033b20,0x20864a29668107bec5975928c1a4000265be8,0x5300708b8877b8e4ef2570000443a4,0x280ba96089f286ce8000023b1e,0x1bf8cb8cf52000012a8a,0x9057b24481c0b3e8000023adc,0x9564c970e3bdb6d75c0000034322,0x51d219c3387c4d00002329a,0x2bc484e03cc73000022a96,0x17f8f63d60be6a100000232de,0x9575a843ace282a75c4000033b64,0x198120d2d28c31736d0000442de,0x52d825659f67f0e0000232de,0x153d74d241814ce80000232de,0x1414a606db6612e6c2000023b20,0x15520a40a149fd80000232da,0xb7ef9d91243091be000023320,0xc04e62f0ef9c30372e96000034364,0x2e68e335fecf548e9000013b22,0x27c2f5fdde71a3d50000232a0,0x203c28581415cb1ee000023320,0x4044b1106c9b07a552ae000034362,0x956313c978f73b900002329c,0x10079a304d85c83f4ac0c1fe9fc0004553a2,0x3b205be3209b7a8fb0bb000044320] 1004846239 0x4108611900100381060914aa2238218cf418c0a10140768a5516580485)),by decide +kernel⟩
theorem upper_region: Slices true:= by
  let cs: List Cell:= [(1099511627776,1099511627776,1099511627776),(1099511627776,3298534883328,1099511627776),(3298534883328,1099511627776,1099511627776),(3298534883328,3298534883328,1099511627776),(1099511627776,5497558138880,1099511627776),(1099511627776,7696581394432,1099511627776),(3298534883328,5497558138880,1099511627776),(3298534883328,7696581394432,1099511627776),(6597069766656,2199023255552,2199023255552),(6597069766656,6597069766656,2199023255552),(1099511627776,9895604649984,1099511627776),(1099511627776,12094627905536,1099511627776),(3298534883328,9895604649984,1099511627776),(3298534883328,12094627905536,1099511627776),(1099511627776,14293651161088,1099511627776),(549755813888,15942918602752,549755813888),(549755813888,17042430230528,549755813888),(1649267441664,15942918602752,549755813888),(1649267441664,17042430230528,549755813888),(3298534883328,14293651161088,1099511627776),(3298534883328,16492674416640,1099511627776),(6597069766656,10995116277760,2199023255552),(5497558138880,14293651161088,1099511627776),(5497558138880,16492674416640,1099511627776),(7696581394432,14293651161088,1099511627776),(7696581394432,16492674416640,1099511627776),(10995116277760,2199023255552,2199023255552),(10995116277760,6597069766656,2199023255552),(14293651161088,1099511627776,1099511627776),(14293651161088,3298534883328,1099511627776),(15942918602752,549755813888,549755813888),(15942918602752,1649267441664,549755813888),(16767552323584,274877906944,274877906944),(16767552323584,824633720832,274877906944),(17317308137472,274877906944,274877906944),(17317308137472,824633720832,274877906944),(17042430230528,1649267441664,549755813888),(15942918602752,2748779069440,549755813888),(15942918602752,3848290697216,549755813888),(17042430230528,2748779069440,549755813888),(17042430230528,3848290697216,549755813888),(14293651161088,5497558138880,1099511627776),(14293651161088,7696581394432,1099511627776),(16492674416640,5497558138880,1099511627776),(16492674416640,7696581394432,1099511627776),(9895604649984,9895604649984,1099511627776),(9895604649984,12094627905536,1099511627776),(12094627905536,9895604649984,1099511627776),(12094627905536,12094627905536,1099511627776),(10995116277760,15393162788864,2199023255552),(14293651161088,9895604649984,1099511627776),(14293651161088,12094627905536,1099511627776),(16492674416640,9895604649984,1099511627776),(16492674416640,12094627905536,1099511627776),(14293651161088,14293651161088,1099511627776),(14293651161088,16492674416640,1099511627776),(16492674416640,14293651161088,1099511627776),(16492674416640,16492674416640,1099511627776)]
  apply cells_to_slices (cells:=cs)
  · decide +kernel
  · simp only [cs,List.forall_mem_cons]
    exact ⟨hi0,hi1,hi2,hi3,hi4,hi5,hi6,hi7,hi8,hi9,hi10,hi11,hi12,hi13,hi14,hi15,hi16,hi17,hi18,hi19,hi20,hi21,hi22,hi23,hi24,hi25,hi26,hi27,hi28,hi29,hi30,hi31,hi32,hi33,hi34,hi35,hi36,hi37,hi38,hi39,hi40,hi41,hi42,hi43,hi44,hi45,hi46,hi47,hi48,hi49,hi50,hi51,hi52,hi53,hi54,hi55,hi56,hi57,by simp⟩
end MOtie.Fixed.Eval
end
section
namespace Kronecker
open Finset
def digits (B: ℕ) (f: ℕ → ℕ) (n: ℕ): ℕ:=
  ∑ j ∈ range n, f j * B^j
private lemma bound {B M n: ℕ} (f: ℕ → ℕ) (hf: ∀ j < n, f j ≤ M) :
    digits B f n * B ≤ digits B f n + M * B^n:= by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    specialize ih (fun j hj => hf j (by omega))
    have he: digits B f (n+1) = digits B f n + f n * B^n:= sum_range_succ _ _
    rw [he,pow_succ]
    by_cases h: 0 < B
    · have ht:= hf n (by omega)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht
      rw [hd] at ih ⊢
      have h0:= Nat.mul_le_mul_left (d*B^n) h
      nlinarith only [ih,h0]
    · have: B = 0:= by omega
      simp [this]
private lemma split_digits (B: ℕ) (y: ℕ → ℕ) (r i: ℕ) :
    digits B y (r+1+i) = digits B y r +
      (y r + digits B (fun j => y (r+1+j)) i * B) * B^r:= by
  unfold digits
  rw [sum_range_add, sum_range_succ, sum_mul]
  simp only [pow_add,pow_one]
  simp only [← mul_assoc]
  rw [add_assoc, add_mul, sum_mul]
  congr 2
  apply sum_congr rfl
  intro j _
  ring
theorem central_digit {B M n: ℕ} (x y: ℕ → ℕ)
    (hx: ∀ i < n, x i ≤ M) (hy: ∀ i < n, y i ≤ M)
    (hs: n * (M*M) + 1 < B) :
    (digits B x n * digits B y n / B^(n-1)) % B =
      ∑ i ∈ range n, x i * y (n-1-i):= by
  have hB: 0 < B:= by omega
  let P:= B^(n-1)
  have hp: 0 < P:= pow_pos hB _
  let mid i:= x i * y (n-1-i)
  let low i:= x i * B^i * digits B y (n-1-i)
  let high (i: ℕ):= x i * digits B (fun j => y (n-1-i+1+j)) i
  have he (i: ℕ) (hi: i ∈ range n) :
      x i * B^i * digits B y n = low i + (mid i + high i * B) * P:= by
    have hi' := mem_range.mp hi
    have ha:= split_digits B y (n-1-i) i
    rw [show n-1-i+1+i = n by omega] at ha
    have hpi: P = B^(n-1-i)*B^i:= by rw [← pow_add,show n-1-i+i = n-1 by omega]
    rw [ha,hpi]
    unfold low mid high
    ring
  have lo (i: ℕ) (hi: i ∈ range n): low i * B ≤ low i + M*M*P:= by
    have hi' := mem_range.mp hi
    have h:= bound (B:=B) (n:=n-1-i) y (fun j hj => hy j (by omega))
    have h₁:= Nat.mul_le_mul_left (x i * B^i) h
    have h₂:= Nat.mul_le_mul_right (B^i * M * B^(n-1-i)) (hx i hi')
    have hpi: P = B^(n-1-i)*B^i:= by rw [← pow_add,show n-1-i+i = n-1 by omega]
    unfold low
    rw [hpi]
    nlinarith only [h₁,h₂]
  have hl: ∑ i ∈ range n, low i < P:= by
    have ha:= sum_le_sum lo
    rw [← sum_mul, sum_add_distrib,sum_const,card_range,nsmul_eq_mul, Nat.cast_id,← mul_assoc] at ha
    by_contra! h
    have hc:= Nat.mul_le_mul_left (n*(M*M)) h
    have hb:= Nat.mul_lt_mul_of_pos_left hs (hp.trans_le h)
    nlinarith only [ha,hc,hb]
  have hm: ∑ i ∈ range n, mid i < B:= by
    have le (i: ℕ) (hi: i ∈ range n): mid i ≤ M*M:= by
      have hi' := mem_range.mp hi
      exact Nat.mul_le_mul (hx i hi') (hy _ (by omega))
    have ha:= sum_le_sum le
    rw [sum_const,card_range,nsmul_eq_mul, Nat.cast_id] at ha
    omega
  have ha:= sum_congr rfl he
  rw [← sum_mul, sum_add_distrib, ← sum_mul, sum_add_distrib, ← sum_mul] at ha
  change (digits B x n * digits B y n / P) % B = _
  rw [show digits B x n * digits B y n = _ from ha, Nat.add_mul_div_right _ _ hp,
    Nat.div_eq_of_lt hl, zero_add, Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hm]
def bias: ℤ:= 2^60
def base: ℕ:= 2^128
def enc (x: ℤ): ℕ:= (x + bias).toNat
def pack: List ℤ → ℕ
  | [] => 0
  | x::xs => enc x + (pack xs <<< 128)
def dot (x y: List ℤ): ℤ:=
  let a:= (pack x * pack y.reverse) >>> (128*(x.length-1))
  ((a &&& (base-1): ℕ): ℤ) - bias*(x.sum + y.sum) - x.length*bias^2
def mul (rows cols: List (List ℤ)): List (List ℤ):=
  rows.map fun r => cols.map fun c => dot r c
def ok (x: List ℤ): Prop:= ∀ i < x.length, |x.getD i 0| ≤ bias
theorem pack_eq (xs: List ℤ) :
    pack xs = digits base (fun j => enc (xs.getD j 0)) xs.length:= by
  unfold digits
  induction xs with
  | nil =>
    rw [List.length_nil, range_zero, sum_empty]
    rfl
  | cons z zs ih =>
    have recp: pack (z::zs) = enc z + (pack zs <<< 128):= rfl
    rw [recp, Nat.shiftLeft_eq, ih, List.length_cons, sum_range_succ', sum_mul,add_comm]
    have hz: (z::zs).getD 0 0 = z:= rfl
    simp only [List.getD_cons_succ, hz, pow_succ, pow_zero, mul_one, mul_assoc]
    rfl
lemma sum_getD (xs: List ℤ) :
    ∑ i ∈ range xs.length, xs.getD i 0 = xs.sum:= by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    rw [List.length_cons,sum_range_succ']
    simp only [List.getD_cons_succ,ih]
    simp [List.getD,add_comm]
lemma bound_enc {a: ℤ} (ha: |a| ≤ bias): enc a ≤ 2^61:= by
  have ht:= (abs_le.mp ha).2
  unfold bias at ht
  unfold enc bias
  omega
lemma enc_bias {a: ℤ} (ha: |a| ≤ bias): (enc a: ℤ) = a + bias:=
  Int.toNat_of_nonneg (by have:= (abs_le.mp ha).1; omega)
theorem dot_spec (x y: List ℤ) (len: x.length = y.length)
    (size: x.length ≤ 55) (hx: ok x) (hy: ok y) :
    dot x y = ∑ i ∈ range x.length, x.getD i 0 * y.getD i 0:= by
  have hn: x.length * (2^61 * 2^61) + 1 < base:= by unfold base; omega
  let a (i: ℕ):= enc (x.getD i 0)
  let b (i: ℕ):= enc (y.reverse.getD i 0)
  have ha (i: ℕ) (hi: i < x.length): a i ≤ 2^61:= bound_enc (hx i hi)
  have hb (i: ℕ) (hi: i < x.length): b i ≤ 2^61:= by
    unfold b
    rw [List.getD_reverse i (by omega)]
    exact bound_enc (hy _ (by omega))
  have ht:= central_digit a b ha hb hn
  have hu (i: ℕ) (hi: i ∈ range x.length) :
      ((a i * b (x.length-1-i): ℕ): ℤ) =
        x.getD i 0 * y.getD i 0 + bias * (x.getD i 0 + y.getD i 0) + bias^2:= by
    have hi' := mem_range.mp hi
    unfold a b
    rw [List.getD_reverse _ (by omega), show y.length-1-(x.length-1-i) = i by omega,
      Nat.cast_mul, enc_bias (hx i hi'), enc_bias (hy i (by omega))]
    ring
  unfold dot
  simp only [pack_eq, List.length_reverse, ← len, Nat.shiftRight_eq_div_pow,
    pow_mul, base, Nat.and_two_pow_sub_one_eq_mod]
  change ((digits base a x.length * digits base b x.length / base^(x.length-1) % base: ℕ): ℤ)
    - bias*(x.sum + y.sum) - x.length*bias^2 = _
  rw [ht, Nat.cast_sum, sum_congr rfl hu, sum_add_distrib, sum_add_distrib, ← mul_sum,
    sum_add_distrib, sum_getD x, len, sum_getD y, sum_const, card_range, nsmul_eq_mul]
  ring
lemma entry (rows cols: List (List ℤ)) (i j: ℕ)
    (hi: i < rows.length) (hj: j < cols.length) :
    ((mul rows cols).getD i []).getD j 0 = dot (rows.getD i []) (cols.getD j []):= by
  unfold mul
  rw [List.getD_eq_getElem (n:=i) _ _ (by simpa using hi),List.getElem_map,
      List.getD_eq_getElem (n:=j) _ _ (by simpa using hj),List.getElem_map,
      List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj]
theorem mul_spec (rows cols: List (List ℤ)) (i j: ℕ)
    (hi: i < rows.length) (hj: j < cols.length)
    (len: (rows.getD i []).length = (cols.getD j []).length)
    (size: (rows.getD i []).length ≤ 55) (hx: ok (rows.getD i [])) (hy: ok (cols.getD j [])) :
    ((mul rows cols).getD i []).getD j 0 =
      ∑ t ∈ range (rows.getD i []).length, (rows.getD i []).getD t 0 * (cols.getD j []).getD t 0:= by
  rw [entry rows cols i j hi hj, dot_spec _ _ len size hx hy]
end Kronecker
end
section
namespace MOtie.BoxCheck
structure Input where
  m: ℕ
  unit: ℤ
  b: ℤ
  R: ℕ → ℕ → ℕ → ℤ
  B: ℕ → ℕ → ℕ → ℕ → ℤ
  e: ℕ → ℤ
def upper: Input:=
  ⟨43,7962624,3,upperRZ,upperBZ,fun k => if 23 ≤ k ∧ k < 37 then 26 else 0⟩
def every (n: ℕ) (p: ℕ → Bool):= (List.range n).all p
def total (n: ℕ) (f: ℕ → ℤ):= ((List.range n).map f).sum
def vec (n: ℕ) (f: ℕ → ℤ):= (List.range n).map f
def mag (x: ℤ): ℤ:= x.natAbs
def small (n: ℕ) (f: ℕ → ℤ):= every n fun k => decide (mag (f k) ≤ Kronecker.bias)
namespace Input
def D (T: Input):= 5*T.unit*16384
def product (T: Input) (a r t i j: ℕ): ℤ:=
  Kronecker.dot (vec T.m (T.R t i)) (vec T.m (fun k => T.B a r k j))
def q (T: Input) (a r i: ℕ): ℤ:=
  total 40 fun j => mag ((if i=j then T.D else 0) -
    ((5 - (r:ℤ))*T.product a r 0 i j + (r:ℤ)*T.product a (r-1) 1 i j))
def cost (T: Input) (t i: ℕ): ℤ:=
  total T.m fun k => mag (T.R t i k) * T.e k
def dims (T: Input): Bool:=
  every 2 fun t => every 40 fun i => small T.m (T.R t i) &&
    decide (total T.m (fun k => mag (T.R t i k)) ≤ T.b*16384)
def block (T: Input) (a r: ℕ): Bool:=
  (every 40 fun j => small T.m (fun k => T.B a r k j) &&
    small T.m (fun k => T.B a (r-1) k j)) &&
  (every 40 fun i =>
    let val:= T.q a r i
    every 2 fun t => decide (200*val + 5*T.unit*T.cost t i ≤ 120*T.D))
def valid (T: Input): Bool:=
  T.dims && every 2 (fun a => every 6 (fun r => T.block a r))
end Input
end MOtie.BoxCheck
end
section
namespace MOtie
namespace BoxCheck
open Finset
lemma all_range {n: ℕ} {f: ℕ → Bool} :
    every n f = true ↔ ∀ i < n, f i = true:= by
  simp [every, List.all_eq_true]
lemma total_sum (f: ℕ → ℤ) (n: ℕ) :
    total n f = ∑ k ∈ range n, f k:= by
  unfold total
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]
lemma real_total (f: ℕ → ℤ) (n: ℕ) :
    (total n f: ℝ) = ∑ k: Fin n, (f k.val: ℝ):= by
  rw [total_sum,← Fin.sum_univ_eq_sum_range,Int.cast_sum]
lemma real_mag (z: ℤ): (mag z: ℝ) = |(z:ℝ)| := by
  rw [mag,← Int.abs_eq_natAbs,Int.cast_abs]
lemma vec_len (n: ℕ) (v: ℕ → ℤ): (vec n v).length = n:= by simp [vec]
lemma vec_at {n: ℕ} (v: ℕ → ℤ) (i: ℕ) (hi: i < n): (vec n v).getD i 0 = v i:= by
  rw [List.getD_eq_getElem _ _ (by simpa [vec] using hi)]
  simp [vec]
lemma vec_ok {n: ℕ} {v: ℕ → ℤ} (hv: small n v = true) :
    Kronecker.ok (vec n v):= by
  intro i hi
  rw [vec_len] at hi
  rw [vec_at _ _ hi, Int.abs_eq_natAbs]
  exact of_decide_eq_true ((all_range.mp hv) i hi)
noncomputable section
namespace Input
variable (T: Input)
def Rreal (t: Fin 2) (i: Fin 40) (k: Fin T.m): ℝ:=
  (T.R t.val i.val k.val: ℝ) / 16384
def Breal (a: Fin 2) (r: ℕ) (k: Fin T.m) (j: Fin 40): ℝ:=
  (T.B a.val r k.val j.val: ℝ) / (T.unit:ℝ)
def ereal (k: Fin T.m): ℝ:= (T.e k.val: ℝ) / 200
lemma r_ok (hc: T.dims = true) (t: Fin 2) (i: Fin 40) :
    small T.m (T.R t.val i.val) = true ∧
      total T.m (fun k => mag (T.R t.val i.val k)) ≤ T.b * 16384:= by
  have h:= all_range.mp (all_range.mp hc _ t.isLt) _ i.isLt
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using h
lemma real_norm (hc: T.dims = true) (t: Fin 2) (i: Fin 40) :
    ∑ k, |T.Rreal t i k| ≤ (T.b:ℝ):= by
  have h:= (T.r_ok hc t i).2
  have hr: (total T.m (fun k => mag (T.R t.val i.val k)): ℝ) ≤ (T.b:ℝ)*16384:= by
    exact_mod_cast h
  rw [real_total] at hr
  simp only [real_mag] at hr
  simp only [Rreal, abs_div, abs_of_pos (by norm_num: (0:ℝ)<16384), ← sum_div]
  exact (div_le_iff₀ (by norm_num: (0:ℝ)<16384)).mpr hr
lemma prod_real (hs: T.m ≤ 55) (a: Fin 2) (r: ℕ) (t: Fin 2)
    (i j: Fin 40) (hc: T.dims = true)
    (hb: small T.m (fun k => T.B a.val r k j.val) = true) :
    (∑ k, T.Rreal t i k * T.Breal a r k j) =
      (T.product a.val r t.val i.val j.val: ℝ)/(16384*(T.unit:ℝ)):= by
  let v:= T.R t.val i.val
  let u:= fun k => T.B a.val r k j.val
  have he:= Kronecker.dot_spec (vec T.m v) (vec T.m u)
    (by rw [vec_len, vec_len]) (by rw [vec_len]; exact hs)
    (vec_ok (T.r_ok hc t i).1) (vec_ok hb)
  rw [vec_len] at he
  have hsum: T.product a.val r t.val i.val j.val = total T.m (fun k => v k * u k):= by
    rw [total_sum]
    exact he.trans (sum_congr rfl fun k hk => by
      rw [vec_at _ _ (mem_range.mp hk),vec_at _ _ (mem_range.mp hk)])
  rw [hsum,real_total]
  simp only [Rreal,Breal,v,u,Int.cast_mul, div_mul_div_comm, ← sum_div]
lemma cost_real (t: Fin 2) (i: Fin 40) :
    (∑ k, |T.Rreal t i k| * T.ereal k) =
      (T.cost t.val i.val: ℝ)/(16384*200):= by
  unfold cost
  rw [real_total]
  simp only [Rreal,ereal,Int.cast_mul,abs_div,abs_of_pos (by norm_num: (0:ℝ)<16384),
    real_mag,div_mul_div_comm,← sum_div]
lemma block_cols (a: Fin 2) (r: ℕ) (j: Fin 40)
    (h: T.block a.val r = true) :
    small T.m (fun k => T.B a.val r k j.val) = true ∧
    small T.m (fun k => T.B a.val (r-1) k j.val) = true:= by
  unfold block at h
  rw [Bool.and_eq_true] at h
  have hj:= all_range.mp h.1 j.val j.isLt
  rwa [Bool.and_eq_true] at hj
lemma block_at (a: Fin 2) (r: ℕ) (t: Fin 2) (i: Fin 40)
    (h: T.block a.val r = true) :
    200*T.q a.val r i.val + 5*T.unit*T.cost t.val i.val ≤ 120*T.D:= by
  unfold block at h
  rw [Bool.and_eq_true] at h
  have hi:= all_range.mp h.2 _ i.isLt
  exact of_decide_eq_true (all_range.mp hi _ t.isLt)
lemma real_q (hs: T.m ≤ 55) (hu: 0 < (T.unit:ℝ)) (a: Fin 2) (r: ℕ)
    (i: Fin 40) (hd: T.dims = true) (hb: T.block a.val r = true) :
    (∑ j, |(if i=j then 1 else 0) - combined T.Breal T.Rreal a r i j|) =
      (T.q a.val r i.val: ℝ) / (T.D:ℝ):= by
  have hd' : (T.D:ℝ) = 5*(T.unit:ℝ)*16384:= by simp [D]
  have hpos: 0 < (T.D:ℝ):= hd' ▸ by positivity
  rw [eq_div_iff hpos.ne',sum_mul,q,real_total]
  apply sum_congr rfl
  intro j _
  obtain ⟨hc0,hc1⟩ := T.block_cols a r j hb
  rw [combined, T.prod_real hs a r 0 i j hd hc0, T.prod_real hs a (r-1) 1 i j hd hc1,
      real_mag, ← abs_of_pos hpos, ← abs_mul]
  congr 1
  rw [hd']
  by_cases e: i = j
  · subst j
    simp only [if_true, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, hd',
      Fin.val_zero,Fin.val_one]
    field_simp
  · simp only [if_neg e,if_neg (mt Fin.ext e), Int.cast_zero, Int.cast_sub, Int.cast_add,
      Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,Fin.val_zero,Fin.val_one]
    field_simp
    ring
lemma contraction (hs: T.m ≤ 55) (hu: 0 < (T.unit:ℝ)) (hc: T.valid = true)
    (a: Fin 2) (r: ℕ) (hr: r ≤ 5) (t: Fin 2) (i: Fin 40) :
    (∑ j, |(if i=j then 1 else 0) - combined T.Breal T.Rreal a r i j|) +
      (∑ k, |T.Rreal t i k| * T.ereal k) ≤ 3/5:= by
  unfold valid at hc
  rw [Bool.and_eq_true] at hc
  have hb:= all_range.mp (all_range.mp hc.2 _ a.isLt) r (by omega)
  rw [T.real_q hs hu a r i hc.1 hb, T.cost_real]
  have hI:= T.block_at a r t i hb
  have he: (200:ℝ)*(T.q a.val r i.val:ℝ) +
      5*(T.unit:ℝ)*(T.cost t.val i.val:ℝ) ≤ 120 * (T.D:ℝ):= by exact_mod_cast hI
  have hd' : (T.D:ℝ) = 5*(T.unit:ℝ)*16384:= by simp [D]
  rw [hd'] at he ⊢
  field_simp
  linarith only [he]
lemma bound (hs: T.m ≤ 55) (hu: 0 < (T.unit:ℝ)) (hc: T.valid = true)
    (A: (Fin 40 → ℝ) →ₗ[ℝ] (Fin T.m → ℝ)) (x y: ℝ)
    (hx: x ∈ Set.Icc (0:ℝ) 1) (hy: y ∈ Set.Icc (0:ℝ) 1)
    (hB: ∀ i, ∑ j, |A (fun k => if k=j then 1 else 0) i - approx x y T.Breal i j| ≤ T.ereal i)
    (v: Fin 40 → ℝ) (d: ℝ) (hd: 0 ≤ d) (h: ∀ i, |A v i| ≤ d) :
    ∀ j, |v j| ≤ 5/2*T.b*d:= by
  have hdims: T.dims = true:= by
    unfold valid at hc
    rw [Bool.and_eq_true] at hc
    exact hc.1
  exact bernstein_bound A x y T.b T.Breal T.Rreal T.ereal hx hy hB
    (T.real_norm hdims) (T.contraction hs hu hc) v d hd h
end Input
end
end BoxCheck
end MOtie
end
section
namespace MOtie.BoxCheck
set_option maxRecDepth 16000 in
private theorem upper_00: upper.block 0 0 = true:= by decide +kernel
set_option maxRecDepth 16000 in
private theorem upper_01: upper.block 0 1 = true:= by decide +kernel
set_option maxRecDepth 16000 in
private theorem upper_02: upper.block 0 2 = true:= by decide +kernel
set_option maxRecDepth 16000 in
private theorem upper_03: upper.block 0 3 = true:= by decide +kernel
set_option maxRecDepth 16000 in
private theorem upper_04: upper.block 0 4 = true:= by decide +kernel
set_option maxRecDepth 16000 in
private theorem upper_05: upper.block 0 5 = true:= by decide +kernel
set_option maxRecDepth 16000 in
private theorem upper_10: upper.block 1 0 = true:= by decide +kernel
set_option maxRecDepth 16000 in
private theorem upper_11: upper.block 1 1 = true:= by decide +kernel
set_option maxRecDepth 16000 in
private theorem upper_12: upper.block 1 2 = true:= by decide +kernel
set_option maxRecDepth 16000 in
private theorem upper_13: upper.block 1 3 = true:= by decide +kernel
set_option maxRecDepth 16000 in
private theorem upper_14: upper.block 1 4 = true:= by decide +kernel
set_option maxRecDepth 16000 in
private theorem upper_15: upper.block 1 5 = true:= by decide +kernel
theorem upper_valid: upper.valid = true:= by
  rw [Input.valid, Bool.and_eq_true]
  refine ⟨?_,?_⟩
  · decide +kernel
  · apply all_range.mpr
    intro a ha
    apply all_range.mpr
    intro r hr
    interval_cases a <;> interval_cases r
    · exact upper_00
    · exact upper_01
    · exact upper_02
    · exact upper_03
    · exact upper_04
    · exact upper_05
    · exact upper_10
    · exact upper_11
    · exact upper_12
    · exact upper_13
    · exact upper_14
    · exact upper_15
end MOtie.BoxCheck
end
section
open Finset
namespace MOtie
open BoxCheck
theorem upper_bound (A: (Fin 40 → ℝ) →ₗ[ℝ] (Fin 43 → ℝ))
    (x y: ℝ) (hx: x ∈ Set.Icc (0:ℝ) 1) (hy: y ∈ Set.Icc (0:ℝ) 1)
    (hB: ∀ i, ∑ j, |A (fun k => if k=j then 1 else 0) i - approx x y upperB i j| ≤ upperErr i)
    (v: Fin 40 → ℝ) (d: ℝ) (hd: 0 ≤ d) (h: ∀ i, |A v i| ≤ d) :
    ∀ j, |v j| ≤ 15/2*d:= by
  have hu: (0:ℝ) < (upper.unit:ℝ):= by change (0:ℝ) < ((7962624:ℤ):ℝ); norm_num
  have hmat: upper.Breal = upperB:= by
    funext a r i j
    simp only [Input.Breal,upperB,upper, Int.cast_ofNat]
  have herr: upper.ereal = upperErr:= by
    funext i
    simp only [Input.ereal,upperErr,upper]
    split <;> norm_num
  have h' : ∀ i, ∑ j, |A (fun k => if k=j then 1 else 0) i - approx x y upper.Breal i j| ≤
      upper.ereal i:= by
    rw [hmat,herr]
    exact hB
  have he:= upper.bound (by decide) hu upper_valid A x y hx hy h' v d hd h
  intro j
  refine (he j).trans_eq ?_
  rw [show upper.b = 3 by rfl]
  norm_num
end MOtie
end
section
open Finset OMA.S_mo_506044
noncomputable section
namespace MOtie
variable {n k: ℕ}
def extCount (n k r: ℕ): ℝ:=
  if r ≤ k then ((n-r).choose (k-r): ℝ) else 0
lemma count_succ (r: ℕ) (hr: r < n) :
    extCount n k (r+1) = extCount n k r * ((k:ℝ)-r) / ((n:ℝ)-r):= by
  unfold extCount
  rcases lt_trichotomy r k with h|h|h
  · rw [if_pos (show r + 1 ≤ k by omega), if_pos h.le]
    have hn: ((n:ℝ) - r) ≠ 0:= sub_ne_zero.mpr (by exact_mod_cast hr.ne')
    apply (eq_div_iff hn).mpr
    have key:= Nat.add_one_mul_choose_eq (n-(r+1)) (k-(r+1))
    rw [show n-(r+1)+1=n-r by omega,show k-(r+1)+1=k-r by omega] at key
    rw [← Nat.cast_sub hr.le, ← Nat.cast_sub h.le, mul_comm _ ((n-r:ℕ):ℝ)]
    exact_mod_cast key
  · subst k
    simp
  · rw [if_neg (by omega), if_neg (by omega),zero_mul,zero_div]
theorem countLaw_core (hn: 2 < n) (hk: 2 ≤ k) (p h: ℝ)
    (hh: h = 1 / ((n: ℝ)-2)) (hp: p = ((k: ℝ)-2)*h)
    (r: ℕ) (hr: 2 ≤ r) (hr' : r ≤ n) :
    extCount n k r = ((n-2).choose (k-2): ℝ) * qLaw p h r:= by
  induction r, hr using Nat.le_induction with
  | base => simp [extCount,hk,qLaw]
  | succ r hr ih =>
    have he: (p - (r-2: ℕ)*h)/(1 - (r-2: ℕ)*h) =
        ((k:ℝ)-r)/((n:ℝ)-r):= by
      have hnr: (n:ℝ)-r ≠ 0:= sub_ne_zero.mpr (by exact_mod_cast (show r < n by omega).ne')
      have hn2: (n:ℝ)-2 ≠ 0:= sub_ne_zero.mpr (by exact_mod_cast hn.ne')
      rw [hp, hh, Nat.cast_sub hr, Nat.cast_ofNat]
      rw [show ((k:ℝ)-2)*(1/((n:ℝ)-2)) - (r-2:ℝ)*(1/((n:ℝ)-2)) =
          ((k:ℝ)-r)/((n:ℝ)-2) by ring,
          show 1 - (r-2:ℝ)*(1/((n:ℝ)-2)) = ((n:ℝ)-r)/((n:ℝ)-2) by
            field_simp; ring]
      field_simp
    rw [count_succ r (by omega), ih (by omega)]
    unfold qLaw
    rw [show r+1-2 = r-2+1 by omega, prod_range_succ, he]
    ring
theorem countLaw (hk: 3 ≤ k) (hn: 2*k+2 ≤ n) (p h: ℝ)
    (hh: h = 1 / ((n: ℝ)-2)) (hp: p = ((k: ℝ)-2)*h)
    (r: ℕ) (hr: 2 ≤ r) (hr' : r ≤ 8) :
    ((n-r).choose (k-r): ℝ) * (if r ≤ k then 1 else 0) =
      ((n-2).choose (k-2): ℝ) * qLaw p h r:= by
  rw [← countLaw_core (by omega) (by omega) p h hh hp r hr (by omega)]
  by_cases hc: r ≤ k <;> simp [extCount,hc]
end MOtie
end
open Finset OMA.S_mo_506044
noncomputable section
namespace MOtie
variable {n k: ℕ}
lemma extend_score (hk: 3 ≤ k) (hn: 2*k+2 ≤ n) (p t: ℝ)
    (hh: t = 1 / ((n: ℝ)-2)) (hp: p = ((k: ℝ)-2)*t) (D: Finset (Fin n))
    (h: 2 ≤ D.card) (h' : D.card ≤ 8) (c: ℝ) :
    (∑ W ∈ (univ: Finset (Fin n)).powersetCard k, if D ⊆ W then c else 0) =
      ((n-2).choose (k-2):ℝ) * (qLaw p t D.card * c):= by
  rw [← mul_assoc, ← countLaw_core (by omega) (by omega) p t hh hp D.card h (by omega), ← sum_filter, sum_const, nsmul_eq_mul]
  unfold extCount
  split
  · next ht =>
      rw [card_filter_powersetCard_subset D _ k (subset_univ _) ht, card_univ, Fintype.card_fin]
  · next ht =>
      have he: (((univ: Finset (Fin n)).powersetCard k).filter (D ⊆ ·)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro W hW
        obtain ⟨hW,hd⟩ := mem_filter.mp hW
        exact ht ((card_le_card hd).trans_eq (mem_powersetCard.mp hW).2)
      simp [he]
lemma block_sum (W: Finset (Fin n)) (w: Finset (Fin n) → ℝ) :
    ∑ e ∈ W.powersetCard 2, w e =
      ∑ e ∈ (univ: Finset (Fin n)).powersetCard 2, if e ⊆ W then w e else 0:= by
  rw [← sum_filter]
  exact sum_congr (by ext e; simp [and_comm]) (fun _ _ => rfl)
lemma sq_block (W: Finset (Fin n)) (w: Finset (Fin n) → ℝ) :
    (∑ e ∈ W.powersetCard 2, w e)^2 =
      ∑ A ∈ (univ: Finset (Fin n)).powersetCard 2,
        ∑ B ∈ (univ: Finset (Fin n)).powersetCard 2, if A ∪ B ⊆ W then w A*w B else 0:= by
  rw [block_sum, sq, sum_mul]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun B _ => ?_
  by_cases ha: A ⊆ W <;> by_cases hb: B ⊆ W <;> simp [ha,hb,union_subset_iff]
lemma fourth_block (W: Finset (Fin n)) (w: Finset (Fin n) → ℝ) :
    (∑ e ∈ W.powersetCard 2, w e)^4 =
      ∑ A ∈ (univ: Finset (Fin n)).powersetCard 2,
      ∑ B ∈ (univ: Finset (Fin n)).powersetCard 2,
      ∑ C ∈ (univ: Finset (Fin n)).powersetCard 2,
      ∑ D ∈ (univ: Finset (Fin n)).powersetCard 2,
        if A ∪ B ∪ C ∪ D ⊆ W then w A*w B*w C*w D else 0:= by
  rw [show (4:ℕ)=2+2 by rfl, pow_add, sq_block,sum_mul]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun B _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun C _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun D _ => ?_
  rw [union_assoc (A ∪ B) C D]
  have h: A ∪ B ∪ (C ∪ D) ⊆ W ↔ A ∪ B ⊆ W ∧ C ∪ D ⊆ W:= union_subset_iff
  simp only [h]
  by_cases ha: A ∪ B ⊆ W <;> by_cases hb: C ∪ D ⊆ W <;> simp [ha,hb,mul_assoc]
theorem normalized2 (hk: 3 ≤ k) (hn: 2*k+2 ≤ n) (p h: ℝ)
    (hh: h = 1 / ((n: ℝ)-2)) (hp: p = ((k: ℝ)-2)*h)
    (w: Finset (Fin n) → ℝ) :
    moment k 2 w = ((n-2).choose (k-2): ℝ) * form2 p h w:= by
  unfold form2
  unfold moment
  simp_rw [sq_block]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun A ha => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun B hb => ?_
  have h1: 2 ≤ (A ∪ B).card:= (mem_powersetCard.mp ha).2.symm.le.trans (card_le_card subset_union_left)
  have h2:= card_union_le A B
  rw [(mem_powersetCard.mp ha).2, (mem_powersetCard.mp hb).2] at h2
  rw [extend_score hk hn p h hh hp _ h1 (by omega), mul_assoc (qLaw _ _ _)]
theorem normalized4 (hk: 3 ≤ k) (hn: 2*k+2 ≤ n) (p h: ℝ)
    (hh: h = 1 / ((n: ℝ)-2)) (hp: p = ((k: ℝ)-2)*h)
    (w: Finset (Fin n) → ℝ) :
    moment k 4 w = ((n-2).choose (k-2): ℝ) * form4 p h w:= by
  unfold form4
  unfold moment
  simp_rw [fourth_block]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun A ha => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun B hb => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun C hc => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun D hd => ?_
  have h1: 2 ≤ (A ∪ B ∪ C ∪ D).card:=
    (mem_powersetCard.mp hd).2.symm.le.trans (card_le_card subset_union_right)
  have h2:= card_union_le A B
  have h3:= card_union_le (A ∪ B) C
  have h4:= card_union_le (A ∪ B ∪ C) D
  rw [(mem_powersetCard.mp ha).2,(mem_powersetCard.mp hb).2] at h2
  rw [(mem_powersetCard.mp hc).2] at h3
  rw [(mem_powersetCard.mp hd).2] at h4
  rw [extend_score hk hn p h hh hp _ h1 (by omega)]
  rw [← union_assoc (A ∪ B) C D]
  simp only [mul_assoc]
end MOtie
end
open Finset OMA.S_mo_506044
noncomputable section
namespace MOtie
variable {n: ℕ}
lemma marked_count (A: Finset (Fin n)) (k i: ℕ) (hi: i ≤ k) :
    (((univ: Finset (Fin n)).powersetCard k).filter
      (fun W => (W ∩ A).card = i)).card =
        A.card.choose i * (n - A.card).choose (k-i):= by
  have ht (W: Finset (Fin n)): W ∩ A ∪ (W ∩ Aᶜ) = W:= by
    ext x; simp; tauto
  have hu (s t: Finset (Fin n)) (hs: s ⊆ A) (ht: t ⊆ Aᶜ) :
      (s ∪ t) ∩ A = s ∧ (s ∪ t) ∩ Aᶜ = t:= by
    have h (x: Fin n): x ∈ t → x ∉ A:= by simpa using (@ht x)
    constructor <;> ext x <;> simp <;> grind
  have hd (s t: Finset (Fin n)) (hs: s ⊆ A) (ht: t ⊆ Aᶜ) :
      Disjoint s t:= by
    rw [disjoint_left]
    intro x hx hxt
    exact (mem_compl.mp (ht hxt)) (hs hx)
  have cc: (Aᶜ).card = n-A.card:= by rw [Finset.card_compl, Fintype.card_fin]
  rw [← cc, ← card_powersetCard, ← card_powersetCard, ← card_product]
  apply card_bij (fun W _ => (W ∩ A,W ∩ Aᶜ))
  · intro W hW
    obtain ⟨hW,he⟩ := mem_filter.mp hW
    have hcard:= card_union_of_disjoint
      (hd (W ∩ A) (W ∩ Aᶜ) inter_subset_right inter_subset_right)
    rw [ht, he, (mem_powersetCard.mp hW).2] at hcard
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,he⟩,
      mem_powersetCard.mpr ⟨inter_subset_right, by change (W ∩ Aᶜ).card = k-i; omega⟩⟩
  · intro W _ Z _ h
    simpa only [ht] using congrArg (fun p: Finset (Fin n) × Finset (Fin n) => p.1 ∪ p.2) h
  · rintro ⟨s,t⟩ hst
    obtain ⟨h1,h2⟩ := mem_product.mp hst
    obtain ⟨hs,es⟩ := mem_powersetCard.mp h1
    obtain ⟨ht,et⟩ := mem_powersetCard.mp h2
    obtain ⟨e,f⟩ := hu s t hs ht
    refine ⟨s ∪ t, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩,?_⟩
    · rw [card_union_of_disjoint (hd s t hs ht),es,et]; omega
    · rw [e,es]
    · simp only [e,f]
lemma profile_evaluate (A W: Finset (Fin n)) (h A₀ B₀ C₀: ℝ) :
    ∑ e ∈ W.powersetCard 2, profile A h A₀ B₀ C₀ e =
      (W.card.choose 2: ℝ) * (h*B₀+2*h^2*C₀) + ((W ∩ A).card.choose 2: ℝ)*(A₀+h*B₀)
        + ((W.card-(W ∩ A).card).choose 2: ℝ)*(-(h*B₀)):= by
  have dis (e: Finset (Fin n)): Disjoint e A ↔ e ⊆ Aᶜ:= by
    simp [Finset.disjoint_left,Finset.subset_iff]
  have count (s: Finset (Fin n)) (z: ℝ) :
      (∑ e ∈ W.powersetCard 2, if e ⊆ s then z else 0) =
        ((W ∩ s).card.choose 2: ℝ) * z:= by
    have h: ((W.powersetCard 2).filter fun e => e ⊆ s) =
        (W ∩ s).powersetCard 2:= by
      ext; simp [Finset.subset_inter_iff]; tauto
    rw [← sum_filter,h,sum_const,card_powersetCard,nsmul_eq_mul]
  have wc: (W ∩ Aᶜ).card = W.card - (W ∩ A).card:= by
    have hu: W ∩ A ∪ (W ∩ Aᶜ) = W:= by ext; simp; tauto
    have hd: Disjoint (W ∩ A) (W ∩ Aᶜ):= by
      rw [disjoint_left]; simp; grind
    have hcard:= card_union_of_disjoint hd
    rw [hu] at hcard; omega
  trans ∑ e ∈ W.powersetCard 2, (h*B₀+2*h^2*C₀ + (if e ⊆ A then A₀+h*B₀ else 0) +
    (if e ⊆ Aᶜ then -(h*B₀) else 0))
  · refine sum_congr rfl fun e he => ?_
    unfold profile
    simp only [dis]
    by_cases hx: e ⊆ A
    · have ne: ¬e ⊆ Aᶜ:= by
        intro h'
        obtain ⟨x,hx₁⟩ := Finset.card_pos.mp (show 0 < e.card by rw [(mem_powersetCard.mp he).2]; decide)
        exact (mem_compl.mp (h' hx₁)) (hx hx₁)
      rw [if_pos hx,if_pos hx,if_neg ne]; ring
    · by_cases z: e ⊆ Aᶜ <;> simp [hx,z]
  · rw [sum_add_distrib,sum_add_distrib,count,count,wc,sum_const,nsmul_eq_mul,card_powersetCard]
lemma profile_score {k: ℕ} (S W: Finset (Fin n)) (hw: W.card = k)
    (p h A B C: ℝ) (hp: p = ((k:ℝ)-2)*h) :
    ∑ e ∈ W.powersetCard 2, profile S h A B C e =
      score p h A B C (W ∩ S).card:= by
  have hi: (W ∩ S).card ≤ k:= hw ▸ card_le_card inter_subset_left
  rw [profile_evaluate,hw,hp,score]
  simp only [Nat.cast_choose_two,Nat.cast_sub hi]
  ring
lemma profile_split {k: ℕ} (hk: 3 ≤ k) (S: Finset (Fin n)) (hS: S.card = 3)
    (p h A B C: ℝ) (hp: p = ((k:ℝ)-2)*h) (q: ℕ) :
    moment k q (profile S h A B C) =
      let F:= score p h A B C
      ((n-3).choose k: ℝ) * (F 0)^q + 3*((n-3).choose (k-1): ℝ) * (F 1)^q +
        3*((n-3).choose (k-2): ℝ) * (F 2)^q + ((n-3).choose (k-3): ℝ) * (F 3)^q:= by
  let T:= (univ: Finset (Fin n)).powersetCard k
  let F:= score p h A B C
  let f (W: Finset (Fin n)):= (W ∩ S).card
  have hf: ∀ W ∈ T, f W ∈ range 4:= by
    intro W _
    have: (W ∩ S).card ≤ S.card:= card_le_card inter_subset_right
    rw [mem_range]; unfold f; omega
  unfold moment
  rw [← sum_fiberwise_of_maps_to hf]
  trans ∑ i ∈ range 4, ((3:ℕ).choose i: ℝ)*((n-3).choose (k-i): ℝ)*F i^q
  · refine sum_congr rfl fun i hi => ?_
    have hc:= marked_count S k i (by have:= mem_range.mp hi; omega)
    rw [hS] at hc
    trans ∑ _W ∈ T.filter (fun W => f W = i), F i^q
    · refine sum_congr rfl fun W hW => ?_
      obtain ⟨hw,he⟩ := mem_filter.mp hW
      unfold f at he
      rw [profile_score S W (mem_powersetCard.mp hw).2 p h A B C hp,he]
    · rw [sum_const,nsmul_eq_mul,hc,Nat.cast_mul]
  · simp [sum_range_succ,F]
end MOtie
end
open Finset OMA.S_mo_506044
noncomputable section
namespace MOtie
lemma triple_counts {n k: ℕ} (hk: 3 ≤ k) (hn: 2*k+2 ≤ n)
    (p h: ℝ) (hh: h = 1 / ((n:ℝ)-2)) (hp: p = ((k:ℝ)-2)*h) :
    let N:= ((n-2).choose (k-2): ℝ)
    ((n-3).choose k: ℝ) = N * ((1-p)*(1-p-h)*(1-p-2*h) / ((p+h)*(p+2*h))) ∧
    ((n-3).choose (k-1): ℝ) = N * ((1-p)*(1-p-h) / (p+h)) ∧
    ((n-3).choose (k-2): ℝ) = N * (1-p) ∧
    ((n-3).choose (k-3): ℝ) = N * p:= by
  let N:= ((n-2).choose (k-2): ℝ)
  let c2:= ((n-3).choose (k-2): ℝ)
  let c1:= ((n-3).choose (k-1): ℝ)
  have en: (n:ℝ) > 2:= by exact_mod_cast (show 2 < n by omega)
  have ek: (k:ℝ) ≥ 3:= by exact_mod_cast hk
  have hpos: 0 < h:= hh.symm ▸ one_div_pos.mpr (sub_pos.mpr en)
  have ppos: 0 < p:= by rw [hp]; exact mul_pos (by linarith) hpos
  have h0: ((n:ℝ)-2)*h = 1:= by rw [hh]; field_simp [sub_ne_zero.mpr en.ne']
  have hc2: c2 * ((n:ℝ)-2) = N * ((n:ℝ)-k):= by
    have hz:= Nat.choose_mul_succ_eq (n-3) (k-2)
    rw [show n-3+1 = n-2 by omega, show n-2-(k-2) = n-k by omega] at hz
    have hz' := congrArg (fun x: ℕ => (x:ℝ)) hz
    simpa only [N,c1,c2,Nat.cast_mul,Nat.cast_sub (by omega: 2 ≤ n),
      Nat.cast_sub (by omega: k ≤ n),Nat.cast_ofNat,Nat.cast_one] using hz'
  have hc1: c1 * ((k:ℝ)-1) = c2 * ((n:ℝ)-k-1):= by
    have hz:= Nat.choose_succ_right_eq (n-3) (k-2)
    rw [show k-2+1 = k-1 by omega, show n-3-(k-2) = n-k-1 by omega] at hz
    have hz' := congrArg (fun x: ℕ => (x:ℝ)) hz
    simpa only [N,c1,c2,Nat.cast_mul,Nat.cast_sub (by omega: 1 ≤ k),
      Nat.cast_sub (by omega: k ≤ n),
      Nat.cast_sub (by omega: 1 ≤ n-k),Nat.cast_ofNat,Nat.cast_one] using hz'
  have hc0: ((n-3).choose k: ℝ) * (k:ℝ) = c1 * ((n:ℝ)-k-2):= by
    have hz:= Nat.choose_succ_right_eq (n-3) (k-1)
    rw [show k-1+1 = k by omega, show n-3-(k-1) = n-k-2 by omega] at hz
    have hz' := congrArg (fun x: ℕ => (x:ℝ)) hz
    simpa only [N,c1,c2,Nat.cast_mul,Nat.cast_sub (by omega: k ≤ n),
      Nat.cast_sub (by omega: 2 ≤ n-k),Nat.cast_ofNat,Nat.cast_one] using hz'
  have h2: c2 = N * (1-p):= by
    rw [hp]
    linear_combination h * hc2 + (N-c2)*h0
  have h1: c1 = N * ((1-p)*(1-p-h) / (p+h)):= by
    have eq: c1 * (p+h) = c2 * (1-p-h):= by
      rw [hp]
      linear_combination h * hc1 + c2*h0
    rw [← mul_div_assoc]
    apply (eq_div_iff (by positivity: p+h ≠ 0)).mpr
    rw [eq,h2]; ring
  refine ⟨?_,h1,h2,?_⟩
  · have eq: ((n-3).choose k: ℝ)*(p+2*h) = c1 * (1-p-2*h):= by
      rw [hp]
      linear_combination h * hc0 + c1*h0
    rw [← mul_div_assoc, ← div_div]
    apply (eq_div_iff (by positivity: p+2*h ≠ 0)).mpr
    rw [eq,h1]; ring
  · have hz:= Nat.choose_succ_succ' (n-3) (k-3)
    rw [show n-3+1=n-2 by omega, show k-3+1=k-2 by omega] at hz
    have hz' : N = ((n-3).choose (k-3): ℝ) + c2:= by
      unfold N c2
      exact_mod_cast hz
    change _ = N * p
    linear_combination -hz' - h2
theorem triple_value {n k: ℕ} (hk: 3 ≤ k) (hn: 2*k+2 ≤ n)
    (S: Finset (Fin n)) (hS: S.card = 3) (p h A B C: ℝ)
    (hh: h = 1 / ((n:ℝ)-2)) (hp: p = ((k:ℝ)-2)*h) (q: ℕ) :
    moment k q (profile S h A B C) = ((n-2).choose (k-2): ℝ) * triMoment p h A B C q:= by
  obtain ⟨h0,h1,h2,h3⟩ := triple_counts hk hn p h hh hp
  rw [profile_split (by omega) S hS p h A B C hp q]
  simp only [h0,h1,h2,h3,triMoment]
  ring
end MOtie
end
open Finset OMA.S_mo_506044
noncomputable section
namespace MOtie
lemma comparison {n k: ℕ} (hk: 3 ≤ k) (hn: 2*k+2 ≤ n) (p h L: ℝ)
    (hh: h = 1/((n:ℝ)-2)) (hp: p = ((k:ℝ)-2)*h) (cert: certified p h L)
    (w: Finset (Fin n) → ℝ) :
    moment k 4 w ≤ (L / ((n-2).choose (k-2): ℝ))*(moment k 2 w)^2:= by
  let N:= ((n-2).choose (k-2): ℝ)
  have hN: 0 < N:= by
    unfold N
    exact_mod_cast Nat.choose_pos (show k-2 ≤ n-2 by omega)
  rw [normalized4 hk hn p h hh hp, normalized2 hk hn p h hh hp]
  refine (mul_le_mul_of_nonneg_left (compact_bound (by omega) p h L hh cert w) hN.le).trans_eq ?_
  change N*(L*(form2 p h w)^2) = L/N*(N*form2 p h w)^2
  field_simp
end MOtie
end
noncomputable section
namespace SharpSix
open Finset OMA.S_mo_506044 MOtie MOtie.Fixed MOtie.Fixed.Eval
variable {n k: ℕ}
def Optimal (k: ℕ) (w: Finset (Fin n) → ℝ): Prop:=
  0 < moment k 2 w ∧
    IsLeast (OMA.S_mo_506044.admissible n k) (moment k 4 w / moment k 2 w ^ 2)
lemma hit (w: Finset (Fin n) → ℝ) (hw: 0 < moment k 2 w)
    {c: ℝ} (hw' : moment k 4 w / moment k 2 w ^ 2 = c)
    (hb: ∀ z: Finset (Fin n) → ℝ, moment k 4 z ≤ c * moment k 2 z ^ 2) :
    Optimal k w:= by
  refine ⟨hw,SliceSharp.least w hw ?_⟩
  rw [hw']
  exact hb
def inside (h B C: ℝ):= 1+2*h*B+2*h^2*C
def cross (h B C: ℝ):= (h*B+2*h^2*C)/inside h B C
def outer (h B C: ℝ):= 2*h^2*C/inside h B C
lemma scale (A: Finset (Fin n)) (h B C: ℝ) (hi: 0 < inside h B C)
    (k q: ℕ) :
    moment k q (twoClass A (cross h B C) (outer h B C)) * inside h B C ^ q =
    moment k q (profile A h 1 B C):= by
  have he (e: Finset (Fin n)) :
      twoClass A (cross h B C) (outer h B C) e * inside h B C =
        profile A h 1 B C e:= by
    unfold twoClass profile
    split_ifs
    · rw [one_mul]
      rfl
    · exact div_mul_cancel₀ _ hi.ne'
    · exact div_mul_cancel₀ _ hi.ne'
  unfold moment
  rw [sum_mul]
  refine sum_congr rfl fun W _ => ?_
  rw [← mul_pow,sum_mul]
  simp only [he]
lemma normalized_triple (A: Finset (Fin n)) (ha: A.card = 3)
    (hk: 3 ≤ k) (hn: 2*k+2 ≤ n) (p h B C: ℝ)
    (hh: h = 1/((n:ℝ)-2)) (hp: p = ((k:ℝ)-2)*h)
    (hi: 0 < inside h B C) (hm: 0 < triMoment p h 1 B C 2) :
    let w:= twoClass A (cross h B C) (outer h B C)
    0 < moment k 2 w ∧
      moment k 4 w / moment k 2 w ^ 2 =
      (triMoment p h 1 B C 4 / triMoment p h 1 B C 2 ^ 2) /
        ((n-2).choose (k-2): ℝ):= by
  let w:= twoClass A (cross h B C) (outer h B C)
  let N:= ((n-2).choose (k-2): ℝ)
  have hN: 0 < N:= by
    unfold N
    exact_mod_cast Nat.choose_pos (show k-2 ≤ n-2 by omega)
  have he (q: ℕ): moment k q w = (N * triMoment p h 1 B C q) / inside h B C ^ q:=
    (eq_div_iff (pow_ne_zero q hi.ne')).mpr
      ((scale A h B C hi k q).trans (triple_value hk hn A ha p h 1 B C hh hp q))
  dsimp only
  change 0 < moment k 2 w ∧ moment k 4 w / moment k 2 w ^ 2 =
    (triMoment p h 1 B C 4 / triMoment p h 1 B C 2 ^ 2) / N
  rw [he 4,he 2]
  exact ⟨div_pos (mul_pos hN hm) (pow_pos hi _),by field_simp⟩
theorem sharp_strip (n k: ℕ) (hk: 4 ≤ k) (hn: 6*k ≤ n+10)
    (hn' : n+13 < 9*k)
    (sep: 63*(n-2) ≤ 500*(k-2)+125) :
    ∃ (A: Finset (Fin n)) (a b: ℝ), A.card = 3 ∧ Optimal k (twoClass A a b):= by
  let h:= 1/((n:ℝ)-2)
  let p:= ((k:ℝ)-2)*h
  have h0: 14 ≤ (n:ℝ):= by exact_mod_cast (show 14 ≤ n by omega)
  have hk' : 4 ≤ (k:ℝ):= by exact_mod_cast hk
  have hm: 6*(k:ℝ) ≤ n+10:= by exact_mod_cast hn
  have hm' : (n:ℝ)+13 < 9*k:= by exact_mod_cast hn'
  have hd: 0 < (n:ℝ)-2:= by linarith
  have hpos: 0 < h:= by unfold h; positivity
  have he: ((n:ℝ)-2)*h = 1:= by unfold h; field_simp
  have h1: h ≤ 1/12:= by nlinarith only [mul_le_mul_of_nonneg_right h0 hpos.le,he]
  have h2: 2*h ≤ p:= mul_le_mul_of_nonneg_right (by linarith) hpos.le
  have h3: p ≤ 1/6:= by
    unfold p
    nlinarith only [mul_le_mul_of_nonneg_right hm hpos.le,he]
  have h4: 1 ≤ 9*p+3*h:= by
    unfold p
    nlinarith only [mul_le_mul_of_nonneg_right hm'.le hpos.le,he]
  have bound: 126/1000-h/4 ≤ p:= by
    have sep' : 63*((n:ℝ)-2) ≤ 500*((k:ℝ)-2)+125:= by
      have sn: 2 ≤ n:= by omega
      have sk: 2 ≤ k:= by omega
      have g: 63*((n-2:ℕ):ℝ) ≤ 500*((k-2:ℕ):ℝ)+125:= by exact_mod_cast sep
      rw [Nat.cast_sub sn,Nat.cast_sub sk] at g
      push_cast at g
      exact g
    unfold p
    nlinarith only [mul_le_mul_of_nonneg_right sep' hpos.le,he]
  have coord: ∃ x y: ℝ, x ∈ Set.Icc (0:ℝ) 1 ∧ y ∈ Set.Icc (0:ℝ) 1 ∧
      p = tiling true x y ∧ h = cap true y:= by
    have hz: 0 < 1/6-(126/1000-h/4):= by linarith
    let x:= (p-(126/1000-h/4))/(1/6-(126/1000-h/4))
    refine ⟨x,12*h,⟨div_nonneg (sub_nonneg.mpr bound) hz.le,
      (div_le_one hz).mpr (by linarith)⟩,⟨by linarith,by linarith⟩,?_,?_⟩
    · have hx: x*(1/6-(126/1000-h/4)) = p-(126/1000-h/4):= div_mul_cancel₀ _ hz.ne'
      simp only [tiling,cap,if_true,show 12*h/12 = h by ring]
      linarith only [hx]
    · norm_num [cap]
  obtain ⟨x,y,hx,hy,ep,eh⟩ := coord
  have rich: Rich true x y p h:= by
    let D: ℤ:= n-2
    let K: ℤ:= k-2
    have hd: (D:ℝ) * cap true y = 1:= by
      rw [← eh]
      simpa only [D,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] using he
    have hp: (D:ℝ)*tiling true x y = K:= by
      rw [← ep]
      dsimp only [D,K,p]
      push_cast
      rw [show ((n:ℝ)-2)*(((k:ℝ)-2)*h) = ((k:ℝ)-2)*(((n:ℝ)-2)*h) by ring,he,mul_one]
    have a: 2 ≤ K:= by unfold K; omega
    have b: 6*K ≤ D:= by unfold D K; omega
    have c: D ≤ 9*K+2:= by unfold D K; omega
    rw [ep,eh]
    exact upper_region x y hx hy D K a b c hd hp
  obtain ⟨B,C,L,hM,hL,hi,hc,hy',ha,hr⟩ := rich
  have st: Stable (upperMap (cap true y) B C F) (beta true):=
    upper_bound _ x y hx hy (upper_link x y B C (by rw [← eh]; exact ha))
  rw [← eh] at st
  have hb:= upper_done hpos.le h1 st hc hy' hr
  obtain ⟨A,_,hA⟩ := exists_subset_card_eq (s:= (univ: Finset (Fin n))) (n:= 3)
    (by simpa using (show 3 ≤ n by omega))
  obtain ⟨ha',har⟩ := normalized_triple A hA (show 3 ≤ k by omega) (by omega)
    p h B C rfl rfl hi hM
  rw [← hL] at har
  refine ⟨A,cross h B C,outer h B C,hA,hit _ ha' har ?_⟩
  exact comparison (show 3 ≤ k by omega) (by omega) p h L rfl rfl hb
end SharpSix
end
end
end

theorem OMA.solution : OMA.R_mo_506044_R3_H1_R2_H2_R1.H2 := by
  intro n k hk hn sep
  exact SharpSix.sharp_strip n k hk hn (by omega) sep
