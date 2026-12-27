import OMAReductions.R_mo_506044_R3_H1_R2_H2_R1
import Mathlib

/-!
# The sharp sparse alternative on the lower cells

Source: https://mathoverflow.net/questions/506044 (Brendan McKay).
Credit: @SantaDemolisher for the formal statement, @Falcury for the parent.
The preceding single-edge and two-class work includes contributions by
@a458312, @xor2k, @Jianxiang21, @samuelmichelich and @holoiii.
Our proofs for the 9k-13 range and for triples use related arguments.
Source: https://github.com/lefttosolve2/open-math-agents/pull/375249
Source: https://github.com/lefttosolve2/open-math-agents/pull/387280

For 500(k-2)+125 ≤ 63(n-2) the two contact profiles are the edge and
the triangle. Their common system compares the two values even on a
cell containing a tie. For n+13 ≥ 9k the edge is optimal directly.
If we use a triangle it strictly improves on the edge.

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
def lowerR: ℕ:=
  0x7f37404f614aefd1e81f63d94200e900367fd2400b9ffc6f7398205bf196119900008000400020306fffb7ff940342000103a7783e423ae20a4ed078258c02820000ff05808cc0149ff47006e7ffdc030dffaf00077fca3fe320008ffb98003c000200010000800140091ff63001e7e7f40e7a042afbea838f40085fca303377fee400020bdafa277dddc024a0a16f8947ecdc0875edbb09897fdc40159ffd6ffff7fba3ff95ffff008d8268bd96a04d2fff880013ffda0003002e800040101ff00ffff800040001e5f6ff4b809a3fc4e1bdcf8b679dfbff95feef0ab080003f142021500047498c2bbe245b00008014c0001fffcf7d78cf53dc15dad7082e8060bff2e00cb0148802cbfc1e01baff4d80003fc2601acfff97fffbfed6000900158041bfffe000100057ff43ff8e00b4ffdf834e3eee1fb570a217bf13fd420970fca7801ebfffdece9065481c340065db410ed07fcd3eb4a2062f50d8048bfe3a0030ffff80bfc0116000eff567d3bc130200d10014800040025fffaffca7fff3fcde0115000080c1bffd1e74d006880003ffe1f7cf027a7f87c12d1f58909357fa34029a016f00038602bf1f9f72affff7d2d41d0e0000fcdd83dcbed1202c4ff4a80014002a0560fca27fe5c00c600ccff887fff3e5ba0d48ffd180014004a0006fff48000400021bf102b87ff7c0001eca700fe924fba111cfa4ffe67fcf3ef7610110000801a3fe45840b21b8954440001fe56ff5a800abe76e20f6fa987abfc171e0118fcb48343bdd1a0f38fbb57f5040602004904347da140829fed5012b7fc9bfafa02dd001186f2c464dfd26ffef7facc188a195efc3e7c46c04f9fc950073817a40969f5aafcd77684400021c77000080003f1fe0366fb4687ecbe6cde94b05268042bff8203f300007fc5bf475fd3501468010bfeba006b000d800041ab1f95eff7e7ff6401fe000100007a77c00020896f2577bb9bf166027301ea7f2dc2649ffcef93a85c0c193e1ea313f87d2fc0001f63d12777e27bf80a0bb6fc5181073faf1ffe700127e0140dca01170459803fbfdb9fff6ffbf80183fed20002f1f9835740002001cff03800040001f8a5006480003ff7df1b302d27f723beaa13b5040d7d9ac00020035000083ce3ed420429000094f5b93c5fff108897849422c9f38b031e8010bff65fac7000a8008c025dfcf1017d8003bfdfa0054fff5800040082000300c88000400020000ffd97ffd408160177000365303f6f5f196f7407fcac291da15eff627ff64001a5edb03e9860440002000101277ffdc3345d616fa7b8750c18f6005100327b73bff0dffccffb17fb63fff60002ff3380003ff6e0014ffe68003c1ff60000ffff7ffb3fffe000100028002c0025eb36fee97f50bb105f6f7008b7d2a3fb3a00030000890bc066204d300059249c2019ffd509e47756be569fe51006c8002c0029fa4eff6280003ff0a17df030d800b3feba0006fffe80003ffe2000100ef801ac00020001001080a0c0599fd3d00186ef63ba41ff54ef608228429ad8585000080003ffea00011d437f814000218aaf4068001c1171ff8eff8b7f8d4000a0002ff8177fac2a22032efdd17fdebffee0000fe418072403de0010ff4f7ffd42a32006b0001801840005ffeb02687ff2c0001b47301b97fa8bc87dfd0d0c5b6978c04460047000086dfbf6a200010000800040a220001044f7fcabfb4dfee900128001bff41e1ccfdf67ffbc00cdff80ffe88000432ea037cfff380004004e000107c47fed40001ffeb00008000401aa068efff97ec82df9e0d50ed9580abb8af602e6ff6a7efa3ff8dc9fb7d7f79a5400023e2d00aa8008c066604c30032806f4005a0000ffe07b5b3f81dffecf795800b400020000fe257ff8c455e0212fc637ff0c0131ff0300057ff6c0001ffdd010381b9bffdddb9ef0936f643cba1f4f70756702b3f68a000d00d381b8c2d367261000089a9c0001ff01028f80573fe760034fff980003fea1f58affbb80013d0ddffdafff580003fb520004ff9a7ffec33b601cd05608036bff79fe40ff9a8d6e40001ff88ffdb8436c2571fd66f7888330babc2000100007feec0051e4aaeffc8115c00022f42edbb7ff7c1979e24b08e47d84c0ae20014fff0826c3ebfdff0d01387f6240566000900008000bfe0a0045004a800bbfff60018fffd80854088e070d094d7f29c03619e12fc167cb5be4c9fef7037d69c1bfe420152ffa796aec126617a30000800040002006706ea7c8ebf89a00010217800641c11f540fb4f813a3fc4dfe73002280013f7b6000100e37fa4c0389ff410679802cc0039f99efffc804840002332300587233c00020750f6f08220c3b619526fd427f6e3ff86049b0cac805bc000200010000800cc0ec5f96500e880aabfa4dffb8ff907ae4c1c3e054301ab8013bfea1ffeefdba80fb3f6960000fdcd7ff042511f91d00057f9bbff5631ecffec7ac3c7bfa284d08d57e9e3f1e208d2eab1800040001cdff00186e143ac0e01af000084743b555ffd904937909c224df7eb02aa80063ff121384f7607f79401d5fddd014b8002c01e1ff7900aa800ac050e0037000c80d4bfff2000100008000400020001000080004000200010000800050002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000a00040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200014000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000280010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080005000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100007fe840005fecd00007fffc0001e8eafffe7f72c344206dd00778000400020005000089f5c000203c300006ed7bda49fffcf54a816cc0e2a0f3301b880044008dfeff002880084002a01ef006a800140032003affff800040026000100008000c0001fff0ffdd80003fef60000fff482893e18a00d3273b8101bff4e05fd00007ffcc0015ee6f0d217f65c0001312efaa57ffebf3a9f62aff6e7f6e3ff75ffff002387f341aa20080feff7ff3bffee0001035980314009e001effbf8002bfe4a0000ffff7fff400020001000080003fffe00010d327fa8c455651d2ffee8022c3159ff45002b80003a4f60fc900006997a5735ffcefed87ed53fec1feaeffec80003fff2028d0082800444625ffe4fffd8000400e2000d00098000c1aba005afff57efabffe600a2fffe80033f4d5ffb100009b4d3f3c200b5168b812c3aa32c93f0000800040002000105437f9ac0001efb4f9b280003e5a600c10188806dc00f6000301118327c0d0a0082ff9b802e400a60003025780144000e0004ffde80003bb2e000b00007ffac001e002aff77800040002014d3f44800045736245eff84812bc1169ffc500107f842588e042f00006375342f1ffeefe647e4cbfed9fe28ffea8000400ae0ddd02ec801bc1c95ffc8fffe80004066e004b0034800040b160022ffb37fa63fff6002900227fffbfac6000100008d4dc6ef678ad15568565bd39a657134fd7e75c00160000eff65b4f40001c2ab00007ffebf089fd29007f7ff64002e0001006e834ac0ba600b30341800fc0032000101c08009c00f9ffef01d48002bdd4dec44ffff80004000200010000800040002000100008000400020001000080004000200010000a0004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001400080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400028001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000500020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200030000800040001fe4300087ff443b6602eefffb8000400020001000080cfbffd2005d00006c8f3f059ffff06d386a8c07b6069d00588000c00360135002980004001a00ef001e8000c0052000500018000400060001000080004000200010000800140005ffff00007ffec00020000dcf280413fff9fffd000080004000200010000800040002b368fea580004092e099d00aa808c4005e00010004802ec0066000300028015c002a0001000d8000c0002000100008000400020001000080004000200030000800040001fffd000080003c985af50ffff8000400020001000080004000200010000917c5a09e000100e480ee4012200db000980004000a0049000a8000c0006001b000380004001600030000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002800100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800050002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000a00040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000806fbfcbe0b9cfff18120bea0600010150803cc007a00a6fae28000400020a6f001880253fcce004300007fc7c0395ffe502947adfc15121372f5c88155c00c1ff6d00e87fbec01b20006fffd8000401adff32ff8380243fe620033000c7fcb3fff1ffdcffeb7ff3400020013000080223ff1dff7cfdf08185400a6000100007ff940099ff03001080504000207f6fb6a7f5ec05c5f50d0544800fbffda0000fffd8011400160003000e8152beae202a3000080003ffe2000effe28001c0005fffefffa800740055eae4ff37800c400261bacf69c799c4010dfc5f0a85814fbeafa0038fffa72f4c3fc62e250000800040ab60006f74c8e983d629d3ab0ab280004010e007f021980003f8bdfff500028000400d9ffef00057ffcbfff5fff4ffb2806e4000600750012801f3fef60000ffff802e3ff9dff9707657ce0c000203b4fe298006c00020001000080003fff5df950c6e8001beb3e20ccf5647faf400820001001b80004003dffe2ffe17d55c15560001001b7ff8c0019fff500237ffebfeee009d00007fc640141ea4cffbb7ff8c006df65703257fddc0cd9f8a30aa28000400020022fff3875abe64df69500007dcc4160a000efc4884d3bebb9ffe6ffe4800040002039cfc87801dc01de001efff180003e9ee0b11001c7ff2c009dffe7000b80014000a23930003811840001ed1100009049ba0a5cf27001e7e72bf0361314fe7b800040001816b297b98a5400020001061580003e20e314cf7607657426a60000fe6f8244bf192097cface7ecb409aa000105fe7d09c0385ffff00b57fffbf99a03ab0000880bc3d31fd89000080004142e194afc387c98c04f9fcc101b181e83f9fdf500fd7874e04071e1b4100007fb13f792027ef9b68b483daf9dddf08888000401e2006f02d57f4e3f659fb9d022f8000404e1fd92ffc5801dc1421faf2ff5e8020401b5fccb00007acabfbde0594f57f7bd1bf6ee009b01417f1542c420000ff72853f414ca21891072800040001f87511107eb03f60e0f2efbdf804bbfcd6000100247e3f4095201130350801abff2e0000ffa98044bfeb60004f53782a0400a1ff42ff20800040025ffdafffe80003ffc20001001f8006bc896153d000d7f54400b2002cffff80003fd5e0001000094a43807600030d2e7055c3ec5fff3000080004000200010000800140021ffc1002080004000a000500037ffebfffdffff00377ffcc000200ef00137ff8c0002000100065d3cc0029ffdef5757ffc40001a25100008002bfff6b66700008028c00021039002a800144ed1ad12ffa68f8ec016a0001000b794ac00a9ffbf00007ff840042000100227feec001dfff500067ffec1f3e0001000180044003dff890008800840001ff55000280043b4b1ffa300357e8cc000200110000800040001ffc300009389c03fe00070e19706b3fe8e0001000480003fff5ffb300138000c00021fb1001f800040042000300037ffdc0011fffb007f7ffec0002000100007ffec0051ff7cfffd6eae3b8f9fffef0b2818d3ffd1865500367ffcc000210f723958000400021f16f6c4800041b1df5e4fff08000400020000fff176b243f2a0030fc967fff400060000fffc80004001e0000ffe9800042882000500007fff3fffdfff9000080003fff1b969005b80093ca9a002f00046caec0001ffe5000087f9bfc2dffdb00008266c0002000106787d6abff760002ffff800040001de2b000080004005dffdf001180004400200010000800040002000106717fffc0001ffe6ffeb8007c0002000100077fec2e0f20222f2547e1d37fc6000100007ffcc0009c1218fe37eea4000231bf0a987ffec0bf2001f000080053ffe6000100017c40c0019fffcf35a7ffc3fffa000100327fffc40020000ff9980023fffe0009000080004000200010000800040001e31aeb176e883cfc9f2510000718e3fc32000100008000463d28acd00008adc41022000103ff7efd3fffe00010000800040001f5ff000080003c57e0001000080004000200010000800043f56000104d18014c0002000100008ff8bfdd6000cfff086c4c1dd60002f88e83713804207290000800840001d056f1198000400022f82eb4b800042719c98d0f037fc4400020001002e83b33e6620001013c7ff6c004a0001003380003fffe0000ffff80003fdf5ffff0000807ec0002003f08828000400017e8affa37fe03db65fff0ffe1676a3ffd200010000ace3c02d2019f00008438c011e00010afe77a73fe020dc9008a800041f89e8c7006e7fec3ffb9ffc3002180003fa61ff590000800040002000106c7800140001f63efef47fcc4000237feffa770d8c00020968f7238236c199d942afad97fd3c00b61c090e5d7ffd4000206a700077ff5418adec31025282843f5f20000ff8b79b542aaa02bd01d88050bfd7e0000feae80ac3f40600b2fd108016c23f5f862fff98045c02ce3c8b00007a82480ce300905947ebb3f2f6094adec78194c0001c08affe2681ebb782001d000084fb3acda001f0729742fc37f1fefb0047800040016192af4c9800040011ffc1001e80004003e0001017a7fe2405e9ffc4ff7980eac0016000100008000400020001000080004000200010000800050002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000a0004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001400080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400028001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000500020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100b2800040001fba2ffcf7fe24446a00ed000080004000200010000829bc018600f30000667b3fac20000e9768d71c0336039b000080003ff15ff73000080003ffda0078ffed80003ff62000100008000400020000ffe28000400020001000c7ffe3fe2e001b00057f8d3fe260001253080003fffe0001000080003fffa00010170800040001204b00008000be611fcfd00377ff2c0002000100278a874001e0000ffe88002c00020001001680004000dfff900087fff40041fffd00008004bffe9ffd2ffec8002bff59ffed00258001c3c564cb1001c800040002004d000080003f83e0000ffff695ba33960002fd347fc640096000100058000400260022fff27ffdc552e00070001800040001fff6fffd80014006a000100037fff40002000100008001bfef200570000a296bfe8e00011a248000c000ebfccffd58000c0001aa7b00bb8000c0001c2a5000080003cf6a12e7002880003fff60001001e8608c0159ffd8ffe88002c00020001001180003fff5fffeffff80003c04200010000800040001ffe50000800040001ff51462b7f5cc4d1a28ed000e8000400020001000080441cd3604e900006310b08a60000fbfb7fc9c003e0001000080003ffe60e4d0003800042f1e001b000080004000200010000800040252000100008000400020001000080003ff9a000100008cf1496927eb915cd863cc00025f113851800040001f74cd0b84eb8c0001ac92f69580003e2fe0763000080004000200010009847c40002000107538001c0002000100058000400020001002880003e061ed3b000080004000200010000800040002000100008000400020001000080004000200010000a000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000140008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002800100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800050002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100007fffc0002000100218000c0002002700008000407f1ffc9000080004000200010000800040002000100007d1d400020001127081e0bff5dffa2ffff80003ffd600110000800040001ffd5000080003ffe2000100008000400020000fffb80004000200010000800040002000100008000400020000da607ff9400020001000080004000200010000800040002e1d7002b800041ad60282ffe680004000200010000800040002000100007ffb40002000100008000400020001000080004000200010000800040002000100008000400020003000080003c711b1370000800040002000100007fffc000200010000955c5d8c20001028680423ffc60001000080004000200010000800040001fff9000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002800100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800050002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000a00040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000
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
def lowerBZ:= Fixed.ctrl false
def lowerRZ (t i k: ℕ): ℤ:=
  (fieldAt lowerR ((40*t+i)*46+k) 17: ℤ) - 65536
def lowerB (a: Fin 2) (r: ℕ) (i: Fin 46) (j: Fin 40): ℝ:=
  (lowerBZ a.val r i.val j.val: ℝ) / 24000000000000
def lowerErr (i: Fin 46): ℝ:= if 35 ≤ i.val then 11/200 else 0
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
lemma joint_act (h B C: ℝ) (X: Fin 40 → ℝ) (i: Fin 46) :
    jointMap h B C X i =
      if hi: i.val < 23 then gramMap h X ⟨i.val,hi⟩
      else if i.val < 35 then
        act X (labelT (i.val-23)).1 (markY 2 (labelT (i.val-23)).1 h 0 0) (labelT (i.val-23)).2
      else
        let l:= labelJoint (i.val-35)
        act X l.1 (markY 3 l.1 h B C) l.2:= by
  have hs: (i.val-23 < 12) ↔ i.val < 35:= by omega
  have ht: i.val - 23 - 12 = i.val - 35:= by omega
  simp only [jointMap,tieStack,LinearMap.coe_mk,AddHom.coe_mk,jointNull,channel,hs,ht]
lemma lower_link (x y B C: ℝ) (hc: Close false x y (cap false y) B C) (i: Fin 46) :
    (∑ j: Fin 40, |jointMap (cap false y) B C (vec j) i - approx x y lowerB i j|) ≤
      lowerErr i:= by
  change (∑ j: Fin 40, |jointMap (cap false y) B C (vec j) i - approx x y (BReal false) i j|) ≤ _
  by_cases hi: i.val < 23
  · have ht: ¬ 35 ≤ i.val:= by omega
    simp [joint_act, hi, top false x y i _ hi,lowerErr,ht]
  simp only [joint_act,dif_neg hi,bottom false x y i _ hi,bottomCtrl,Bool.false_eq_true,if_false]
  by_cases ht: i.val < 35
  · have hp: (labelT (i.val - 23)).1 < 3:= by
      have hb: i.val-23 ≤ 11:= by omega
      generalize i.val-23=t at *
      interval_cases t <;> decide
    simp only [if_pos ht,mix_const,face_act,edge _ hp,sub_self,abs_zero,sum_const_zero]
    simp [lowerErr,show ¬35≤ i.val by omega]
  · let l:= labelJoint (i.val-35)
    have hp: l.1 < 4:= by
      unfold l
      have hb: i.val-35 ≤ 10:= by omega
      generalize i.val-35=t at *
      interval_cases t <;> decide
    simp only [if_neg ht,act_hat]
    exact (act_err l _ _).trans (by simpa [lowerErr,show 35≤ i.val by omega] using hc l.1 hp)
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
open MOthree.Mark
theorem joint_corrected {p h B C L: ℝ} (hh: 0 ≤ h) (hu: h ≤ 1/12)
    (hc: L • triangleM p h B C - triangleT p h B C = 0)
    (hy: markY 3 2 h B C 1 ≠ 0)
    (he: Function.Surjective
      (twoSystem (gamma 2 2 h) (markY 3 2 h B C) (markJ 2 2 h 0 0)))
    (ht: Function.Surjective
      (twoSystem (gamma 3 2 h) (markY 2 2 h 0 0) (markJ 3 2 h B C)))
    (hi: Function.Injective (jointMap h B C))
    (e t: Line 6)
    (heq: twoSystem (gamma 2 2 h) (markY 3 2 h B C) (markJ 2 2 h 0 0) e =
      fun i => if g: i.val < 3 then edgeM p h ⟨i.val,g⟩ else if i.val = 5 then -7/20 else 0)
    (htq: twoSystem (gamma 3 2 h) (markY 2 2 h 0 0) (markJ 3 2 h B C) t =
      fun i => if g: i.val < 3 then triangleM p h B C ⟨i.val,g⟩ else if i.val = 5 then 1/2 else 0)
    (hde: 0 < ∑ i, markY 2 2 h 0 0 i * e i) (hdt: 0 < ∑ i, markY 3 2 h B C i * t i) :
    ∃ w Q: Line 40, gramMap h (w + |L-1| • Q) = target p h (max 1 L) ∧
      jointNull h B C w = 0 ∧ (∀ r < 4, act w r (markY 2 r h 0 0) = 0) ∧
      (∀ r < 4, act w r (markY 3 r h B C) = 0) ∧ orderTwo Q ∧
      (∀ i j, stamp Q 2 i j = if 1 ≤ L then e i * e j / (∑ k, markY 2 2 h 0 0 k * e k)
        else t i * t j / (∑ k, markY 3 2 h B C k * t k)) ∧
      ∀ r < 5, Positive (stamp Q r):= by
  have hq: ∃ Q: Line 40,
      profileD 2 h 0 0 (target p h (max 1 L) - |L-1| • gramMap h Q) = 0 ∧
      profileD 3 h B C (target p h (max 1 L) - |L-1| • gramMap h Q) = 0 ∧ orderTwo Q ∧
      (∀ i j, stamp Q 2 i j = if 1 ≤ L then e i * e j / (∑ k, markY 2 2 h 0 0 k * e k)
        else t i * t j / (∑ k, markY 3 2 h B C k * t k)) ∧
      ∀ r < 5, Positive (stamp Q r):= by
    by_cases hL: 1 ≤ L
    · obtain ⟨Q,qe,qt,qo,qs,qp⟩ :=
        lifted_correction (Or.inl rfl) (by simp) (Or.inr rfl) (by simp) heq hde
      refine ⟨Q,?_,?_,qo,fun i j => (qs i j).trans (if_pos hL).symm,qp⟩
      · rw [max_eq_right hL,abs_of_nonneg (sub_nonneg.mpr hL),map_sub,map_smul,
          profileD_edge hh hu,qe,sub_self]
      · rw [max_eq_right hL,map_sub,map_smul,profileD_triangle hh hu,hc,qt,smul_zero,sub_zero]
    · obtain ⟨Q,qt,qe,qo,qs,qp⟩ :=
        lifted_correction (Or.inr rfl) (by simp) (Or.inl rfl) (by simp) htq hdt
      have hL' : L ≤ 1:= (lt_of_not_ge hL).le
      refine ⟨Q,?_,?_,qo,fun i j => (qs i j).trans (if_neg hL).symm,qp⟩
      · rw [max_eq_left hL',map_sub,map_smul,profileD_edge hh hu,qe,sub_self,zero_smul,
          smul_zero,sub_zero]
      · rw [max_eq_left hL',abs_of_nonpos (sub_nonpos.mpr hL'),neg_sub,map_sub,map_smul,
          profileD_triangle hh hu,qt,sub_smul,sub_eq_zero.mp hc,sub_self]
  obtain ⟨Q,q1,q2,qo,qs,qp⟩ := hq
  obtain ⟨w,hw,hn,he',ht'⟩ := joint_solution hy he ht hi _ q1 q2
  refine ⟨w,Q,?_,hn,he',ht',qo,qs,qp⟩
  rw [map_add,map_smul,hw,sub_add_cancel]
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
lemma supplement (w Q: Line 40) (c: ℝ) (hc: 0 ≤ c)
    (hw: ∀ r < 5, Positive (stamp w r)) (hq: ∀ r < 5, Positive (stamp Q r)) :
    ∀ r < 5, Positive (stamp (w+c • Q) r):= by
  intro r hr z
  have he (i j: Fin 6) :
      stamp (w+c • Q) r i j*z i*z j = stamp w r i j*z i*z j + c*(stamp Q r i j*z i*z j):= by
    unfold stamp
    dsimp only
    split <;> simp [add_mul,mul_assoc]
  simp only [he,sum_add_distrib,← Finset.mul_sum]
  exact add_nonneg (hw r hr z) (mul_nonneg hc (hq r hr z))
lemma lower_done {p h B C L: ℝ} (hh: 0 ≤ h) (hu: h ≤ 1/12)
    (hs: Stable (jointMap h B C) (beta false))
    (hc: L • triangleM p h B C - triangleT p h B C = 0)
    (hy: ∀ r < 4, markY 3 r h B C 0 ≠ 0)
    (hr: Joint p h B C L): certified p h (max 1 L):= by
  obtain ⟨hy1,se,st,e,t,he,ht,pe,pt,m⟩ := hr
  obtain ⟨w',Q,heq,hb,hE,hT,hq,hf,hpos⟩ := joint_corrected hh hu hc
    (hy1 2 (by decide)) se st hs.inj e t he ht pe pt
  obtain ⟨w,d,hd,hg,hn,hp⟩ := m Q ⟨hq,hf⟩
  have h1:= near_gram p h (max 1 L) w w' (|L-1| • Q) d hg heq
  have h2:= near_null (jointNull h B C) w w' d hn hb
  have hv:= hs (w'-w) d hd (stack_bound _ _ _ d h1 h2)
  have hw:= untrim false hT hy (fun _ => hE) (fun _ => hy1) (hp w' hv)
  exact certify_rows p h _ _ heq (supplement w' Q _ (abs_nonneg _) hw hpos)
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
def lower: Input:=
  ⟨46,24000000000000,8,lowerRZ,lowerBZ,fun k => if 35 ≤ k then 11 else 0⟩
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
private theorem lower_00: lower.block 0 0 = true:= by decide +kernel
set_option maxRecDepth 16000 in
private theorem lower_01: lower.block 0 1 = true:= by decide +kernel
set_option maxRecDepth 16000 in
private theorem lower_02: lower.block 0 2 = true:= by decide +kernel
set_option maxRecDepth 16000 in
private theorem lower_03: lower.block 0 3 = true:= by decide +kernel
set_option maxRecDepth 16000 in
private theorem lower_04: lower.block 0 4 = true:= by decide +kernel
set_option maxRecDepth 16000 in
private theorem lower_05: lower.block 0 5 = true:= by decide +kernel
set_option maxRecDepth 16000 in
private theorem lower_10: lower.block 1 0 = true:= by decide +kernel
set_option maxRecDepth 16000 in
private theorem lower_11: lower.block 1 1 = true:= by decide +kernel
set_option maxRecDepth 16000 in
private theorem lower_12: lower.block 1 2 = true:= by decide +kernel
set_option maxRecDepth 16000 in
private theorem lower_13: lower.block 1 3 = true:= by decide +kernel
set_option maxRecDepth 16000 in
private theorem lower_14: lower.block 1 4 = true:= by decide +kernel
set_option maxRecDepth 16000 in
private theorem lower_15: lower.block 1 5 = true:= by decide +kernel
theorem lower_valid: lower.valid = true:= by
  rw [Input.valid, Bool.and_eq_true]
  refine ⟨?_,?_⟩
  · decide +kernel
  · apply all_range.mpr
    intro a ha
    apply all_range.mpr
    intro r hr
    interval_cases a <;> interval_cases r
    · exact lower_00
    · exact lower_01
    · exact lower_02
    · exact lower_03
    · exact lower_04
    · exact lower_05
    · exact lower_10
    · exact lower_11
    · exact lower_12
    · exact lower_13
    · exact lower_14
    · exact lower_15
end MOtie.BoxCheck
end
section
open Finset
namespace MOtie
open BoxCheck
theorem lower_bound (A: (Fin 40 → ℝ) →ₗ[ℝ] (Fin 46 → ℝ))
    (x y: ℝ) (hx: x ∈ Set.Icc (0:ℝ) 1) (hy: y ∈ Set.Icc (0:ℝ) 1)
    (hB: ∀ i, ∑ j, |A (fun k => if k=j then 1 else 0) i - approx x y lowerB i j| ≤ lowerErr i)
    (v: Fin 40 → ℝ) (d: ℝ) (hd: 0 ≤ d) (h: ∀ i, |A v i| ≤ d) :
    ∀ j, |v j| ≤ 20*d:= by
  have hu: (0:ℝ) < (lower.unit:ℝ):= by change (0:ℝ) < ((24000000000000:ℤ):ℝ); norm_num
  have hmat: lower.Breal = lowerB:= by
    funext a r i j
    simp only [Input.Breal,lowerB,lower, Int.cast_ofNat]
  have herr: lower.ereal = lowerErr:= by
    funext i
    simp only [Input.ereal,lowerErr,lower]
    split <;> norm_num
  have h' : ∀ i, ∑ j, |A (fun k => if k=j then 1 else 0) i - approx x y lower.Breal i j| ≤
      lower.ereal i:= by
    rw [hmat,herr]
    exact hB
  have he:= lower.bound (by decide) hu lower_valid A x y hx hy h' v d hd h
  intro j
  refine (he j).trans_eq ?_
  rw [show lower.b = 8 by rfl]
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
namespace MOtie.Fixed.Eval
private theorem lo0: Relevant false (2199023255552,2199023255552,2199023255552):= by
  intro h
  unfold activeBox at h
  obtain ⟨d,k,ha,hb,hc,h1,h2,h3,h4⟩ := h
  norm_num [Jet.unit] at h1 h2 h3 h4
  exfalso
  omega
private theorem lo1: Relevant false (2199023255552,6597069766656,2199023255552):= by
  intro h
  unfold activeBox at h
  obtain ⟨d,k,ha,hb,hc,h1,h2,h3,h4⟩ := h
  norm_num [Jet.unit] at h1 h2 h3 h4
  exfalso
  omega
private theorem lo2: Relevant false (6597069766656,2199023255552,2199023255552):= fun _ => ⟨(trial 19 0x3544273f4ab297bb1dada27f6d6376731b413000686d34 0x2e24c7deaad1b4b3d5b561d5415e4e32fe5c4000686d34 0x21291e841d7f8082bee4103a2882039bf840000002e1eb218d7ffe2d080000b50000443fff),(.joint (sixlit 0x218821490004072020901e001da2070007801e00e87ffc207000d00e88000207000d8000203afbf3ce004f [0x180001a3c000001d13e0000040737f20000564f6,0x2cccccb000000034,0x17d00169f2bc0015143d4c516eff800000564ee,0x17d00169f2bc0015143d4c516eff800000564ee,0x43065d02bd78387030d92ca448ac73db8000267ce6,0x2113640003c15049d0dc478b03434af84ff000485d30] [284475,131074,569055,569055,1423699,3658578] 34938082557952) (sixlit 0x1e9d1d90032e06600a5821602080ae8002000b199e7ffc366810d02180120667a0000d9a0434086004880010002fbfffe020f [0x0,0x4000000000000036,0x1e269b9858bd4c553c72a9de8402ffaff53e2000486d30,0x1e269b9858bd4c553c72a9de8402ffaff53e2000486d30,0x21a044c5a2900f09b17bd004a4a6f2863b976db2000698526,0x970280030b19cc37316013dbe909c6068cd6b0cd000697d70] [1,1,3750784,3750784,2192079,8354725] 13416953544704) (cand false 19 [0x0,0x0,0x0,0x283860493082876000023298,0x68849270660031d6000000342da,0xe81017e7b093ea92a392c000054b1c,0x0,0x0,0x0,0x0,0x5f0caeee313888a51b114e61365aa90000476426,0xe0cfa624817a55ac79dabdb087220000465c28,0x21285f91010f7d1e636511c50000454b62,0x2213a0016d24004c267f483f6cd97c000266468,0x1d68327432b05be6294362000054b62,0x28c18262340368220c0ecec00000553a0,0x0,0x0,0x0,0x0,0x0,0xa007c1d060178db14ff3bd4392f5040004763e4,0x2801839c2b4ba03d20ea7d3be87000455ba2,0x110012a9b071a01078df4696b5807000675362,0x1400108600809797951da8d3d725242000485be4,0x282ba4217e08070dc145008df1bacc000465c6a,0x14106449e013b6da79b87a0a3901d7000465c28,0xfc804ca3b71d20f3dd3de000053ba2,0x14045030eaa4a4978bfd8b3b8c40004653da,0x683b6f0710000ca9ac5d22cdf0000454be4,0x880053c983a1057464d477339931000675360,0x1401138640412b64931d780ca3a779a000485be4,0x10092306039f366140941e0dd0e916e6000475c6c,0x2d043fb84f1b0042250b2b355000054c2a,0x282098745414558eac3be7bea635000465b66,0x801321821596e0c6475d838dac90000465ba6,0x10044ca2076cdb8d3e6109056f3140004653e6,0x2000862102c84474000476ef39fb4f000675bde,0x102001802e180103416480d243042d05dbc9a000886c68,0x21008604a0028244058c342632eb182f000676424] 91239049 0x481818481048700c08100c68080408801c1c301828a8380c0cb02424482041381c4a208) unused),by decide +kernel⟩
private theorem lo3: Relevant false (6597069766656,6597069766656,2199023255552):= fun _ => ⟨(trial 19 0x10a4251dc58c336dc28e3223af8d6f637433f43000896d34 0x3e22c2243cc92aabbf636e2f81169cb3411876000696d34 0x23c112845de760889b3010b393020afb9040000002fd74e1b97ffe31980000ee00004d9fff),(.joint (sixlit 0x21ac20f9001807581ed05a605862160018805402c07ffc216002b02c08000216002b800020b2fbf3ce004f [0x1a0001b60000001dea500000415f71c0000564f6,0x2cccccb000000034,0x19d0017c33900015cdcd55e36447600000564ee,0x19d0017c33900015cdcd55e36447600000564ee,0x422055d0ab5f83e70291e9fac44f16b5fb000467ce6,0x2114a480044dcc05d0dc4db503392c817bb000485d30] [371526,131074,1071803,1071803,1902116,5667494] 34445499301888) (sixlit 0x1e901b74035e06c00aa865005c40b700060023197a7ffc3c681270240013065ea0000f1a049c090004c80010002fbfffe020f [0x0,0x4000000000000036,0x3e4f38b071bd43a288e2d2fea00869512b546000486d32,0x3e4f38b071bd43a288e2d2fea00869512b546000486d32,0xc281d2668203b6705d7000517557492d47b1910006884e6,0x1702600f1d15c893313c0b2bc3d90637de994c25000697d70] [1,1,4905069,4905069,2599774,11276490] 13829308153856) (cand false 20 [0x0,0x0,0x0,0x4044705a02d6fe000023256,0xa0b4c0444423d238000023ada,0x22083aa7062ca0daaf7400004431c,0x0,0x0,0x0,0x0,0x12844b2bc42c0ccd619798692f334000465be4,0x2130824293925b4e13b2d14ae7a0002653e6,0xc0f2828d5e54ec7c9718000044320,0x889c04e12485b524a25887ab94000055c26,0x4d70bfdb1c3cd80c9d24000044320,0x14c217040062b086f08cfe000044b60,0x0,0x0,0x0,0x0,0x0,0x4003f40202bc18d7e5540f9f4220004653a2,0x80461652805458ca0b02b5000055362,0x400be90ca91e91763aefbf5b000454b20,0x400090681023428efb2d4319961e0004753a2,0xa09c63610236f78a9c03c79ea7c000455428,0x1043c238c9a2daf33d6ba8d1be70004553e6,0x7d012d0ec5b07c90d3e000043362,0x404c202c2c123432580972c000454b94,0x845520881241772516bdbf8e000254ba2,0x2005b28694b34e8e2640ce2b000454b1e,0x4004a87010790f8c7b502779a83e0004753a2,0x40295080f65ff14d43ec28835c13a00046542a,0x78830d11306212892b9ddd5000044be8,0x829801dac74e3d024c9f759c9000455364,0x9e10066d30ca9a7484efb62000055364,0x3094825442c478a241c73fb0e0000553e4,0x10057830a5e628050ce74f9cd2d00046539e,0x6000860f0800ac619b028b63219818237a000686428,0x9033e5c011d5886e84d3a07d9799000465be2] 136057849 0x10081080420600820404c020208e070e2820a4820081501c390103a00521a87) unused),by decide +kernel⟩
private theorem lo4: Relevant false (2199023255552,10995116277760,2199023255552):= by
  intro h
  unfold activeBox at h
  obtain ⟨d,k,ha,hb,hc,h1,h2,h3,h4⟩ := h
  norm_num [Jet.unit] at h1 h2 h3 h4
  exfalso
  omega
private theorem lo5: Relevant false (2199023255552,15393162788864,2199023255552):= by
  intro h
  unfold activeBox at h
  obtain ⟨d,k,ha,hb,hc,h1,h2,h3,h4⟩ := h
  norm_num [Jet.unit] at h1 h2 h3 h4
  exfalso
  omega
private theorem lo6: Relevant false (6597069766656,10995116277760,2199023255552):= fun _ => ⟨(trial 19 0x10e4271fcd8e3455ca5ec524ed8d7bca75565f1000896d34 0x4f0232254b4e53bec4c6c6642b1975cfb52e086000896d34 0x26c9b284a6b2a08f044a11344d021291e8400000031b1241ebbffe36c80001320000587fff),(.joint (sixlit 0x21dc20bb003007901d209740922225802a808804a47ffc226004b04a48000226004b8000212afbf3ce004f [0x1a0001c98000001eca20000042523d00000564f6,0x2cccccb000000034,0x19e0018ff46c001690cd5fe15930200000564ee,0x19e0018ff46c001690cd5fe15930200000564ee,0x621cde9ab1984310219203621038975ff5000457d2a,0x3116654024de044a50dc638303416e0c643000485d30] [285263,131074,738280,738280,2071421,5251068] 33952920240128) (sixlit 0x1e8b1970039207300af8aa2091c0c0000b003b19727ffc42881450268015065ca00010a2051409a005480010002fbfffe020f [0x0,0x4000000000000036,0x1f24554e000fc14a31c0e212127c0a4712541e4000497532,0x1f24554e000fc14a31c0e212127c0a4712541e4000497532,0x6150b9355900d6462de400719cb058246ff6650006884a8,0xb81280d9788628a987400f9d03803347b5e2c31000697d6e] [1,1,4861628,4861628,3069804,9670781] 14276878139392) (cand false 21 [0x0,0x0,0x0,0xa2051a1e568000002a56,0x2836704b90c4e1c000023298,0x9108c600ef3098a4d60000342dc,0x0,0x0,0x0,0x0,0x119f560ce28c8423f60e584620002553a2,0x388c8bfa65a195ad6ba8cd0000054ba4,0x32e334140fcada520e000033ade,0x48b0205230d15af950c47ef80000453e6,0x2ac28c28369b88495400003429e,0x6806b26056f02025f0c00003431e,0x0,0x0,0x0,0x0,0x0,0x892081f3f09f879a713688000064b62,0x50085ad8048590329267000044b20,0x100bb13cf2a252f1ee4b10004342de,0x141c103d58fec29dad0146000064362,0x2e858803edb260011dd8408000044be6,0x8910264b0d9654fbabed9dd000054ba4,0x61021c8584c23697aa000043320,0x1730b67c1e80572de000044306,0x36a8522b87e5e8a691052000044362,0x80548ac815370dc862b30004342dc,0xb040255749ef810dd0b46000063b62,0x6684087a5c15ac7205c7b8a4e0000553e8,0x1c849952dc88e22dd353d0000343a6,0x640438a2c63675d5b7a985000054b22,0x148401f7a8d1510af791d8000054b22,0x1019417a4b8b67ca09c247a4000054ba4,0x200690404828380c0bec596b6500046535c,0x1000310b0c03a50f303dd0d8740cdfca000675be6,0x240aa0f0078cf88b03d6e08cf4d0004653a0] 327292952 0xe04087021c580820404b020208d050a2820a4018081481c3901039b0321507) unused),by decide +kernel⟩
private theorem lo7: Relevant false (6597069766656,15393162788864,2199023255552):= fun _ => ⟨(trial 19 0x15242b20d6907553d27f69263ab588b0f682f5d000896d34 0x45342382853d094face5765e570a9826736546a4000896d34 0x2a625504f9a1c0960f0211bd05021a6170400000033afde225bffe3cb0000183000064ffff),(.joint (sixlit 0x22172093005007c81b70d4c0cb2235003d80b606987ffc236006d06988000236006d800021aafbf3ce004f [0x1c0001de0000001fb3e80000434c2e40000564f6,0x2cccccb000000034,0x1bf001a4b55400175df56a514db4de0000564ee,0x1bf001a4b55400175df56a514db4de0000564ee,0xc414bd4561908ba0342968941e4caabbdf000457d2c,0x189c532032abe914c513c8a39035f0f9b111000486530] [334766,131074,827645,827645,2406754,6660534] 33460336984064) (sixlit 0x1e8f178603ce07b00b68f0e0c140ca000f0057198a7ffc489816702980168662a0001226059c0a6005a80010002fbfffe020f [0x0,0x4000000000000036,0x2d8c4fd920c12cf4a1ab0e390f1f00b7b936c8c4000697532,0x2d8c4fd920c12cf4a1ab0e390f1f00b7b936c8c4000697532,0x402904099b88169451688009eb79abba711884100088846a,0x6e0940ad0c2f0684c1701f9dfb071a667a534ed000697d6c] [1,1,5355334,5355334,3887329,11763745] 14763874582528) (cand false 22 [0x0,0x0,0x0,0x310ae09bf8000002214,0x81013cc82a64000003258,0xa0a4e844fe339b2e000023ada,0x0,0x0,0x0,0x0,0x8b6c2121c283217cac5f4000044b60,0xc9933c1572c6b7fd5e34000044362,0x44c46322aeaa7addc000033a9c,0x1b0668f0ead2c5d3a981a000024ba4,0x4a1f9606393e20c2000023a9c,0x507a58122f0953f28000023b1c,0x0,0x0,0x0,0x0,0x0,0xa2802ea88ee85a4b93c000053b20,0xc00666027fecd516100003429e,0x40568aa4a2e9725f000023a9c,0x2c804d787129b9e000050b20,0x6c6304aae6e8044f0daa0000343a4,0x2520a545d6c6bf1279157000044362,0x620bd407a4af53d400003329e,0x2100f2705c74617ee0000442d0,0x13919238de28226a302000033b20,0x505c8aa59341bc73000023ad8,0x5a501cd88e5243aa1e0000053320,0x11010271681761f8027e2278000054ba6,0x6214512b9ac87d6c015000033b64,0x1a886c0d626255fdcebb0000442e0,0x5800288f0dae80abd3fa000044ae0,0x50087a278ddd081394ed6000044362,0x96104b55805072cab60f000054ada,0x800120384014204a814968c2136f45a000675be4,0x8046920327f0ae0bcd4d677f000454b5e] 417110931 0x681010681068a804100814a8101408c02c2c502848e8180405003434784069700c72288) unused),by decide +kernel⟩
private theorem lo8: Relevant false (10995116277760,2199023255552,2199023255552):= fun _ => ⟨(trial 19 0x3344243b4972f39dcd34232b954db773c7787000686d34 0x1e25051aa9921a97253ae27a694871b3a7f7c000686d34 0x21291e841d7f8082bee4103a2882039bf840000002e648218f7ffe2d000000bc0000445fff),(.joint (sixlit 0x42c2424606c020701de01da2070007801e00e87ffc207000d00e88000207000d8000203abbf3ce004f [0x180001a3c000001d13e0000040737f20000564f6,0x2cccccb000000034,0x17d00163b2bc0014c9454c517430c40000564ee,0x17d00163b2bc0014c9454c517430c40000564ee,0x860cb2057e307ee062b29568977686680000267ce8,0x2113240103425040c63c48a50215caf2fe1000485d30] [284475,131074,710145,710145,1597898,4927630] 34938082557952) (sixlit 0x1ebe1dae032a06580a5821402040ae8002000b186e7ffc34281130220011061ba0000d0a044c088004480010002fbfffe020f [0x0,0x4000000000000036,0x1e06db78a8bd84d4b869a9f38404b82ffcfbe000486d30,0x1e06db78a8bd84d4b869a9f38404b82ffcfbe000486d30,0x42c08a9045601e0c42ecc008c8ef9d0c9b48fede000698528,0x9704f07fb95cc4729480f5beeb2461816ca916d000687d70] [1,1,5090364,5090364,2324726,11474331] 13576098021376) (cand false 19 [0x0,0x0,0x0,0x283a6849f89298c000023298,0x6884d2a066a238194c0000342da,0x74080cf4284d1a829f4310000054b5e,0x0,0x0,0x0,0x0,0x27510d376819980fdfb11d4775875a82000676426,0xe07658828a37b861e8896d542a04c6000475c28,0x211816510e99b8a13cbe8556aa000464b62,0x2253220173a6104ba8cf488b2de626000266468,0x5f783a3812c10ce8dd6ae4000054b62,0x28c1827a2f8368858ce6e7b40000553a0,0x0,0x0,0x0,0x0,0x0,0x14003a3a0c333f9929d2192fc391bc000475be4,0xa01706711129008eb067a3e625000455b62,0x220064d3617206787e0c716f8561000674b62,0x1400910640839b35937bf51291aebd2000485be4,0x1101110f258dc69f77c05803cfb1986c000675c6a,0xa2092003221dbc3e0daa81b80fa5a47000675c28,0xfca04f24d71d10c1de194000053ba2,0x50198143b593a2ba1ce655bf7730004653de,0x681109e06187e08a92c5db2fca6000464be4,0x11002a3910bec52cdcf47bdbcc2d000674b60,0x14019406c0861afc91fbdf0b79ad802000485be4,0x100a230403c236f1349af30c9768ad4c000475c6c,0x201e045e482757008231e72debb000454c2a,0xa09300d35b11b673aa077d4ef28b000465ba6,0x80232082225720ca5e6551ad51e2000465ba6,0x10048da606fd028d3d718832715820004653e6,0x8802d9840d3a52482388d5be033893000675be2,0x1000017c261c0100814980da38482c33d635e000886c68,0xa100c584a005621d858c11f21c9a044f000676424] 102802952 0x12081090224700060404e040208f070e3030a50280005c2c592184250725f87) unused),by decide +kernel⟩
private theorem lo9: Relevant false (10995116277760,6597069766656,2199023255552):= fun _ => ⟨(trial 19 0x3544a43e0ab3cba21da724618557b774e5a3d000686d34 0x2e25855d2b13169c55aae3a3c9520d34c0660000686d34 0x23c112845de760889b3010b393020afb9040000003025a41bb7ffe31880000f600004d9fff),(.joint (sixlit 0x218320d1001806f81eb05a005822160019805402c07ffc216002b02c08000216002b800020b2fbf3ce004f [0x1a0001b60000001dea500000415f71c0000564f6,0x2cccccb000000034,0x17d00175b39000157f8d55e3699eec0000564ee,0x17d00175b39000157f8d55e3699eec0000564ee,0x4224d70ab74845302b1ec0ac479359cfd000267ce6,0x2114a481038ca403451c4dbf020dec7c3c9000485d30] [371526,131074,1056316,1056316,1472625,4657759] 34445499301888) (sixlit 0x1eb11b90035a06b80aa864a05bc0b70006002118427ffc3a4812d02480128610a0000e9204b4092004a80010002fbfffe020f [0x0,0x4000000000000036,0x3e4fb851119dcca1b8ce9320cc0bcb9135758000486d32,0x3e4fb851119dcca1b8ce9320cc0bcb9135758000486d32,0xc181d68e7e03b5785b6800415e3cc931c565ad0006884e6,0x1702582f0512c8b128ac0763c975c641168cd291000697d70] [1,1,3889021,3889021,2513163,9241883] 14006785933312) (cand false 20 [0x0,0x0,0x0,0x4044805be337be000023256,0xa0bcd044a627d494000023ada,0x22083f298631a8f2b6a800004431c,0x0,0x0,0x0,0x0,0x138657bc457c69d9417b5d9c3cac8000465be4,0x217486432b8b61cfa2b8b95856c0002653e6,0x70a2284cf643f2e00b18e000054320,0x11304009ca660b8adf04dec8448e000255c28,0x4d70d9fd1a5a7878ada8000044320,0x14c217c3d05acfc74c9b3a000044b60,0x0,0x0,0x0,0x0,0x0,0x8001010041a30515f6207bd233840004753a4,0xa4018994801387ea0f0cb7000055322,0xa046d21eeb99f8add4fd791000454320,0x4002947011010c8cb8dd3fa1d76e0004753a2,0xa028943e4e1375589bc105f9d692000465428,0x102530c39519be074ddf183dd6250004653e6,0x3ea013291c7706c51488000043b62,0x406e286f8d227c00089fff6d000454b9c,0x6ba41c0e21f6c61651d6180000543a2,0x280d728630c955823789e9b7000454b1e,0x800d60f02746b4af9692489ce36000474ba2,0x2018a82060340a13d5400237359b44000465c2a,0xf907d4c33e1e98c4f9f3470000443e8,0x282de125e272e731f4ef778801000455364,0x200de100a4d50cccf73b96da66000455364,0x6129047c9a8930b482fc408220000553e6,0x200ef861536ca81900cea13a11b0004653a0,0x3000430685005540bc815598e0c6dff11a000686426,0x4825c2e0102a003742c74cc6fa95000465be0] 188961509 0x10040880220600040404c040208e050a2830a442000050244921439e0521887) unused),by decide +kernel⟩
private theorem lo10: Relevant false (15393162788864,2199023255552,2199023255552):= fun _ => ⟨(trial 19 0x230421f7c87325844cc8a3bc5539c27469451000686d34 0x1c0502d728925a7e44cde304c9346334471ac000686d34 0x21291e841d7f8082bee4103a2882039bf840000002eab48191bffe2d000000c40000447fff),(.joint (sixlit 0x427c4202066820501dc01d62070008801e00e87ffc207000d00e88000207000d8000203abbf3ce004f [0x180001a3c000001d13e0000040737f20000564f6,0x2cccccb000000034,0x15d0015d32bc00147e4d4c517962080000564ee,0x15d0015d32bc00147e4d4c517962080000564ee,0x864baa0581508a6063b2d7d89da699b98000267ce8,0x4264803858d4157d1c4981010f8aefded000285530] [284475,131074,733871,733871,1497869,3997683] 34938082557952) (sixlit 0x1edb1dca032606500a6821202000ae8002000b174e7ffc31f8117022801085d3a0000c7e045c08a004280010002fbfffe020f [0x0,0x4000000000000036,0x3c0e16d1d15b79a7e0c2540fbc0c9b5008076000486d32,0x3c0e16d1d15b79a7e0c2540fbc0c9b5008076000486d32,0x62c08b94c5a01e02c2e180084892b70cbd4a9468000698528,0x9304e0df292cc7321d00b73f362062570be533f000687d70] [1,1,3850348,3850348,2149286,9093694] 13738388226048) (cand false 18 [0x0,0x0,0x0,0x890f0e8556a295586000033ada,0x19481485b073a90faba02000044b1c,0x1e88a0b7c8e8549e78bc09c5a0000653a0,0x0,0x0,0x0,0x0,0x289f4163de22b44188f577bc21b9489892d486000896caa,0x10c881fde8315339f866974bc83bab5790cc00088646a,0x1110d84dd1434244a5e04591e433346000675be4,0xd8a6426015e150a04a95a1023589df878000476caa,0x14006868404297122c0ef3ae6b2a3c000475ba4,0x15385814b0a806e8df06e1204b8000065be4,0x0,0x0,0x0,0x0,0x0,0x88008f2780c372e0f205b41c8f2c84a52000686428,0x540a800078c549c03fc613473c1c970004763a6,0x8400268d310b7d19f97f2d3e9b776750008853a4,0x440042306a051fa59c91ad39d45a26f750000696426,0x3b110a45e55a0a225fc7fe991e0de27ce800068646c,0x2410294e0312905787e7adcca7447f7c65d00088646a,0x83f8b05acecf990ec21dbd7d00004643e4,0x4881ee0807c28aa8c6410f68466252f000675c24,0x54800a6a1033d2060353d717806572c000675426,0x210008a047c2ec6756b124d307f611e30008853e4,0x4400829470042cd51e90ad3de298f65ed4000696426,0x14002c470201f966e912750eb42da9d09a9a0006864ae,0x2805f083f2901bab80498ff8662f0700046546c,0x2991a1d00316828f1add3bdb889decc55000676428,0x2000b640408bb2e88ccbacc47b7a079a0006763e8,0x50131cad01a325e8d5e2c61d72e6942000475c28,0xb200eb58487551a5984e4037b0647f04b000686424,0x1008800bc07c4000fe312c40dd17340ad6fa1796000a96caa,0x16601d4e25801fc7de1628a68a0655f729000686462] 46385749 0x120408902247030a0404e080608f050a3030a4c1830660448961c4230721d07) (cand false 18 [0x0,0x0,0x0,0x910f528657030959a000033ada,0x19cc14a7209bae922ba38000044b1c,0x2020b900b86ad0729f60d749cee0004653a0,0x0,0x0,0x0,0x0,0x135fa0b206eb821036090c580234c501612e8880008974aa,0x239003fab5a4e318d40a57899fd44ed17a9de000886caa,0x1030e03e52035222b32054945db369c000675be4,0xc84f7e9a0462d7cc8aed5dc92ef25e1858000486caa,0x14806a2a4142b6d24c0e85d6232da2000475ba4,0x1416603854f11b0b48f0084e206aa000465be4,0x0,0x0,0x0,0x0,0x0,0x80bd5140a2e6c17264ae820b4f81418000286428,0xc0329b36a27e04a444ae21404af0004653a6,0x6022eeac89c8d62a3f4a5ef5f76ef000475ba4,0x6003ec92009a358192e50ee032d6c892000486426,0x10c229b85d12a601f64a26011a137ce28bea000886cac,0x36415341ed145b82a49b9d9f6e503379b21000686c6a,0x12135f4249c8b11b92603f23da5e0004653e4,0x141cb860dc1c8f932c04fe55600ed000475ba4,0x4e01249f034c3703454a8203465d2c000475426,0x14003d0a2e22a5347b0327fb0256115d000685be4,0x6004629402a7150e89351e806f6e3cb6000486426,0x14852008406e971688dcd9d0fefdd009840004764ae,0x500e93b0b330bf137df6e6e1a5e2b5000465c2c,0x29119c7b0d165c9f3c473f27d423ee66b000676428,0x3b221212b423b38d71577a1958000055be8,0x429317bf03ac0e48ade5684578e7726000475c28,0x8402e847a50038054641d4f186ff169000666424,0x818420600c408024088174018f1a0101c83a30ec000a974aa,0xa900aa2c04009cab343903f1a5d368643000686424] 92072071 0x120408902247030a0404e080608f050a3030a5020204603c7961c4230721d07)),by decide +kernel⟩
private theorem lo11: Relevant false (15393162788864,6597069766656,2199023255552):= fun _ => ⟨(trial 19 0x234461ba09b3fb861d2c24f54d4215f58c02d000686d34 0x1c25c31929d35881252ee432313c5e3563ec2000686d34 0x23c112845de760889b3010b393020afb9040000003074b21be3ffe31880000fe00004dbfff),(.joint (sixlit 0x215f20af001406a01e9059a057a216001a805402c07ffc216002b02c08000216002b800020b2fbf3ce004f [0x1a0001b60000001dea500000415f71c0000564f6,0x2cccccb000000034,0x17d0016ef3900015315555e36ef67a0000564ee,0x17d0016ef3900015315555e36ef67a0000564ee,0x4244d30ab8884ab02cdee4bc4a514793f000267ce6,0x4228c903862e10d3b5c4d89010d4c7927f000485530] [371526,131074,822836,822836,1620186,5143549] 34445499301888) (sixlit 0x1ecf1bac035606b00ab864205b40b700060021171a7ffc3848133025401185c6a0000e1204cc095004680010002fbfffe020f [0x0,0x4000000000000036,0x3c081a0c3619e51a050bb5341e00ede9142d0e000496d32,0x3c081a0c3619e51a050bb5341e00ede9142d0e000496d32,0x60c0ed593d00da182cb80018a3d0e49aa318c90006884e4,0x1304910f78fc8eb20d80423ce0c0646c8804a29000687d70] [1,1,4838366,4838366,2824496,10822726] 14187036147712) (cand false 18 [0x0,0x0,0x0,0x89090440cef471a2580000342dc,0xca40c63804944a2c05cc2000044b5e,0x10486050e96306adc210c0fa82000065ba0,0x0,0x0,0x0,0x0,0x285f21d3365e9437f9d8f3301279472dd33c1e000896caa,0x10c8817e58f933e4dfb68a44a13f0c99d35200088646a,0x4443a1d5422268fe6b0810f9e33c9c000675ba4,0x1a15c5c2009baa170b8adf2250cba38d14000476cac,0x14029cca03db90a1a1f158e0afbfe000465ba4,0x153c3818a8e305abb4c7a62a8aa000065be4,0x0,0x0,0x0,0x0,0x0,0xc8006439040e3b0a1110dc25a76f89c09e000696428,0x1502a80a1638d4b00ebc6bab0c5c35000476366,0x2a4005d6d089bcb73ad6917fe8fd30b0008753a4,0x1900169b1d01919350957b7dc79548561e000695c28,0x5a002269d926950163bce25fa1e7f669fe20008864ac,0x2420285a130f9f6635e64d9ce77b97aa20300088646a,0x3f8a832572147298059546ae6000064be6,0x4880e421805cd8e78b24371a52561c1f000685c24,0x5a04b3ab035c4e623d8f915cd7b0a2000475426,0xa900164d1e27b2ddee30b171db62a770008753e4,0x2c80145b0f408cdd34c95dfde21fb7c5be000695c26,0xb001aab010162e504612b590ec1ea7d5e8e8000686cae,0x2804c2243f5940b8f86c78fb7e83d0b00047546c,0x29905e8c182d88c6efac71dd7988ff2765000686428,0x280039e8000380d5a33482622ecbaff32000676428,0x22006656bc0c502c589ac0398264104b8c00067646a,0xa080095000d06db3b438434639aace7d78d000896424,0xb0440041c168500154702a68169609b0c163f0042000aa74aa,0x12140163118408b512761b98f2aa4a8591fd000886c62] 55885548 0x10000080020682080404d060608e050a3030a4410204543c7941c39d0321707) (cand false 18 [0x0,0x0,0x0,0x990925c10f148aa2820000342dc,0x640c0c9488654703475d34000054b5e,0x10116ca05121bd096ddc139efbb4000465ba0,0x0,0x0,0x0,0x0,0x120f120e9af13710dd626ec17c14354f529356bc000a974aa,0x219102fbb324c3c1c8c26908c3549d4d9f724000886caa,0x1130f0a5f148b214a6c113923cb40f8000675be4,0xd8516a980829c21041aa2e92c6df523be5e0004874ac,0x148128ebc03e193a359eb9b5eb002e000475ba4,0x141670181909830aabcf899baabf6000465be4,0x0,0x0,0x0,0x0,0x0,0x80be5100a2a0f8f288b98826ed97c52000286428,0x6018cf1b2d10c0833997234443bb000465ba6,0xa0026952b112a28cf2e957af2d17d7fd0006863e4,0xc003ef2403322e952a6aea813318192e000486428,0x36219c094faabe3b248462b6210a966b826000686cac,0x364153c185049a8622a28d61e63ed3a5cc9000686c6a,0x48567d870f6a95f2aa09d446e8c000464be6,0xa0d5848665e5e491e8b35de3f043000475ba2,0x5e04aead076d0cc0e5a0c214a7ba68000475426,0xa8022ad15133508f5331107b40062e170006863e4,0x50005709602a8b6b78bc5bdd12b4f981c000686426,0x148621c9c07f47098b2d50790d24d51d420004764ae,0x150bd57edb404c81828ba6c5a7df81000455c6c,0x2911b4ca8cd850951cfb21ebe777f48cd000676428,0x52e0127ac063bbd5c211fb0578000055be8,0x2024665f1c2c6014389ac1050824905f4200067646a,0x8443a7449d4db9f546c2c038a6fee8b000666424,0xc20420438460180355e825e0167649f00d73f2710000aa74aa,0x1390102cc1c00ea351c3686f3abd1e5b7f000686424] 83939005 0x10040880220682080404d060608e050a3030a4418204543c7941c39d0321707)),by decide +kernel⟩
private theorem lo12: Relevant false (10995116277760,10995116277760,2199023255552):= fun _ => ⟨(trial 19 0x3542710c28c74b5a66e25a5a57d61fbf60db63000696d34 0x2e23217404c9434a1d625e4ddf15bfe35e2612000696d34 0x26c9b284a6b2a08f044a11344d021291e840000003209061edfffe36b000013b0000585fff),(.joint (sixlit 0x21b12093003007301cf09680916225002c808604a47ffc226004b04a48000226004b8000212afbf3ce004f [0x1a0001c98000001eca20000042523d00000564f6,0x2cccccb000000034,0x19e00188b46c00163f255fe15eafa60000564ee,0x19e00188b46c00163f255fe15eafa60000564ee,0x6220db92b28849b02512150210c6565813000457d2a,0x2116254103dcb451441c625502182e07133000485d30] [285263,131074,768298,768298,2121786,5260594] 33952920240128) (sixlit 0x1ead198c038e07280b08a9409100c0000a003b18327ffc408814b0274014060ca0001022052c09d005080010002fbfffe020f [0x0,0x4000000000000036,0x1f247d3e0b0ec3da3100ca922b400d9f9260196000497532,0x1f247d3e0b0ec3da3100ca922b400d9f9260196000497532,0x60c0b94b5300d5c42c8a00738615d8078cf3a70006884a8,0xb81201d8986e2a093ec0083d2fcc334ae515961000697d6e] [1,1,4599590,4599590,3113648,10069088] 14474836705280) (cand false 20 [0x0,0x0,0x0,0x202a48495888bd0000023298,0x890e0f85642361f70000033ada,0x8a20963303d0bc29e53ae000044b5e,0x0,0x0,0x0,0x0,0x138747db844cbad1e0dd9d083dd5e000465be4,0x20f596439f365f8dee3b7b5fbd60002653e6,0xe6f0d4bf426a4c6cbbee000044320,0x132b007ea5f0d4b6ca577a9a99a000055c28,0x34b82ee5e088d76489f12000044b20,0x14c21ba4a0539d885ace7a000044b60,0x0,0x0,0x0,0x0,0x0,0x1400a524086cf884f7c867daa168000474ba4,0xac208ad7000f5fa0c923fd000055322,0x504598c7a12ad497f1de4f7000444b20,0x2002544012536caf3e0734a3cfc0004743a4,0xa05ed365a0d327930e1077af354000455428,0x10255182a294bde33fef46de79e10004653e6,0xe0a011c307c60086537f8000054362,0x80688e0518888872117affb6100046535c,0xadac1106e88f166277234ea000054ba4,0xa08701a242d624f8879e497000444b5e,0x1402312205141c8676c8415a37b4000474ba4,0x201cd0206514c8145769011db70024000465c2a,0x3818309363163e78bb5a7edd000054be8,0x281a9081e6e526672567bdf879b000465364,0x200898200c8f70cee5f1eef10fa000465364,0x1004429205d4ab8bf34381b3497900004653e6,0x1004a5080a6621e00d157a2b59c35000475ba0,0x81000c0130c00e681bb040e4c81c0d9867e000886428,0x14201c907c0186bf445454557b6ead5000675be0] 188287516 0xe04087021c600040404c040208d050a2820a3c1800048244901439a031d407) unused),by decide +kernel⟩
private theorem lo13: Relevant false (10995116277760,15393162788864,2199023255552):= fun _ => ⟨(trial 19 0x10e42b10c98e35b5aa9eb1a6f8bd6c847740249000896d34 0x40b023a1846ce957aa7b6ace62b216649b70e77c000896d34 0x2a625504f9a1c0960f0211bd05021a6170400000034127c227fffe3c9000018c000064dfff),(.joint (sixlit 0x21ea206b004c07601b40d3a0ca2235003f80b606987ffc236006d06988000236006d800021aafbf3ce004f [0x1c0001de0000001fb3e80000434c2e40000564f6,0x2cccccb000000034,0x1bf0019d35540017089d6a51535e220000564ee,0x1bf0019d35540017089d6a51535e220000564ee,0xc40cb535627098a03f298d341f3329c5ff000457d2c,0x188c1300822b87154433c87a102372f95843000486530] [334766,131074,517634,517634,2197105,5984701] 33460336984064) (sixlit 0x1eb2179e03ca07a80b68efc0c040ca800f005718427ffc46c816f02a80158610a00011b205bc0aa005680010002fbfffe020f [0x0,0x4000000000000036,0x2d445257a0310d25a1b30c890ff7c0ed31379bc8000697532,0x2d445257a0310d25a1b30c890ff7c0ed31379bc8000697532,0x200c83fc9ce0b4828ad7804b66da1d85edd2b3000878468,0x2f04809e461383be4d8013cf08610d215980a4f000697d6a] [1,1,4904434,4904434,3974624,10582614] 14984767602688) (cand false 22 [0x0,0x0,0x0,0x631611644a000002216,0x204848288eb72000003298,0xa0b0f0557637de88000023ada,0x0,0x0,0x0,0x0,0x8bec2f3eca01a5c2cf9d6000044b60,0xca93db75b302bd9198f4000044362,0x44c4a4e22a6b0b33e000033a9c,0x1f060930eaf7060dac79c000024ba4,0x4a21a606db3c22ac000023a9c,0xa0fcb0248a13343e4000023b1e,0x0,0x0,0x0,0x0,0x0,0x14501eb4ee625d0c4ae000053320,0xc80c68004c6d04e2500003429e,0x1415a2ab02914fa59000023adc,0x58402c886d9a71ea9cc000053320,0x220660aaee7220f9708b80000443a4,0x2630b03cd9cad76afc53d000044362,0x1881f9010c0b056920000332de,0xa9013ab0651867bba30000442d8,0x12915a98dd8e1eca714000033b20,0xa8c1055a9e987553000023ada,0x2e2814ad0cee2460aa78000053b20,0x110002b16c15679c0306228a000054ba6,0x6212552d9858a9ec4b3000033b64,0x8a41c429933e883bdcef000044320,0x16000fa403480e026d374000044b20,0x60087a2c8eda680514f9c000044362,0x1ac20a1ac4026598fe29d000054adc,0x800118384013e04381694501fdee412000675be4,0x402b09025ba05724464eb3ab000454b5c] 393015544 0x1b0080206a0206a2a8010600c054aa06015030be0b42d14824128e00700000108114452004a1a1640446c830a) unused),by decide +kernel⟩
private theorem lo14: Relevant false (15393162788864,10995116277760,2199023255552):= fun _ => ⟨(trial 19 0x3544e13c8af4e1879d99263c1d4a8476b8bef000686d34 0x1e26831b6b14788415986570814487368a6ae000686d34 0x26c9b284a6b2a08f044a11344d021291e840000003261521f0fffe36a80001430000587fff),(.joint (sixlit 0x218b2071002c06d01cd095e090e225002d808604a47ffc226004b04a48000226004b8000212afbf3ce004f [0x1a0001c98000001eca20000042523d00000564f6,0x2cccccb000000034,0x19e00181b46c0015ed755fe1642f2c0000564ee,0x19e00181b46c0015ed755fe1642f2c0000564ee,0x6028b892b3684eb02812281a1160d546eb000457d2a,0x215e541c35b6468399c60e9011d4e03e4f000285d30] [285263,131074,630205,630205,2025165,5352593] 33952920240128) (sixlit 0x1ecc19a4038e07200b18a8809080c0800a003b17067ffc3ea8151028001305c1a0000faa05440a0004c80010002fbfffe020f [0x0,0x4000000000000036,0x1f24a532150dc64e2ed0b5124344109e526f3f6000497532,0x1f24a532150dc64e2ed0b5124344109e526f3f6000497532,0x18302ed7534035468ad2001cf81137ea89f487000688468,0x98238afe45e2c68fd001c3d537633384448891000687d6e] [1,1,4671779,4671779,3289885,10217144] 14675076972544) (cand false 20 [0x0,0x0,0x0,0x202a5049f096cee000023298,0x1121da10ad8476a2fa000033adc,0x8a20a03604125e2dc5ea0000044b5e,0x0,0x0,0x0,0x0,0x8c249e79e2c2a3ee4017a44f64dafa000475c26,0x83e689116c61961e2b41a36f5f4000265426,0x411103920e424dcd74d5cc000054b20,0x1154b007aa790d6c0785acca5bde000255c28,0x44c833ea608b5b66aabc6000044b20,0x15021c84704bc208a6df7a000044b60,0x0,0x0,0x0,0x0,0x0,0x100126240902b1803470673ad520000474ba4,0x4c102425dc0ad3105523650000552e2,0x2839cc615195c9af63d305f9000444b62,0x10022c2009402f8672a471227608000474ba4,0xa00922369c2ab7b93e61dbbac558000465428,0x10299242ae12de2f53cfa76f57910004653e6,0xe0a001d609cac87d14014000054362,0x4044c802b04bc4a914107dfb1300046539e,0xadac0d88589ef7e25024808000054ba4,0x141c6033885af45c13cf8953000444b60,0x1003332205de260276dc403a580e000474ba4,0x2020d0206854d013189c40cef6f0c6000465c2a,0x7240f9e1b5e36f8ef1a99790000543e8,0xa072a309ae921a7c23ea41fcf750004653a4,0x802a600044bdc332478120f04ba0004653a4,0x1404429605b8c28cb28c00ee49cd40004653e6,0x100626080a8c22e03337d2337e207000475ba0,0x81000bc110c00e4218b044e17e1b0994f64000886428,0x5208a01f00832be1132c014d8bfbf000475bdc] 161313741 0x780000780078c010301014b8281410d02c2c582848f8201819386c6c986871901472508) (cand false 20 [0x0,0x0,0x0,0x282c706a08bed02000023298,0x1221e2d10da491a32e000033adc,0x440c0a34606128a36e5f30000054b5e,0x0,0x0,0x0,0x0,0x9c20a65b02b67e7cf01f34db64e370000475c26,0x41f109243af2a701f0b4e0170222000265c26,0x2020ca839b9db8a11044d730000454360,0x4d69022208a21f4c3c47edaa6df8000066428,0x46d834ece1cb4b8ceacf8000044b20,0xa8001d07e0abcc4b58e0d4000054b60,0x0,0x0,0x0,0x0,0x0,0x3e88109899e2a30e249b6be62000065ba4,0x1020532448c0b6f6751ddf000054b22,0x1055a486725b2679f76fb308fb000265362,0x400822800c493e2f2ec2343660ba000275ba4,0x50170c36af95d45995b80c17ace90000465c28,0x280a44223cd9288a7b413e1e7f3df3000475be6,0xbbc2bf47ca20b2540ec000043362,0xd4616a9ce87caf439ee6f000054b1e,0x15d687813c4f02a41d24bae0000543a4,0x82b50c342afd3543559358c0d000265360,0x4048230095889e1d332643fe470e000275ba4,0x3c85824d36d0db765d1b0f6ac22000055c2a,0x706eef0e49e26ca6dca7df1000044be8,0x20d49f1a9a17d8c0f0f937da1f0004553a4,0x10600c4ca8f216e2d7f0162000044ba4,0x100445a20dc4678e32c6076b4a3760004653e6,0x914896c3b95044594001f0710000553e0,0xa4000c2320402e8a1d8025e46a014e95df6000886428,0x480c7618058a0f8302df333984bf000465ba0] 204367535 0x780808780878c018301014b8281410c82c2c582850f8281011306464986071901472508)),by decide +kernel⟩
private theorem lo15: Relevant false (15393162788864,15393162788864,2199023255552):= fun _ => ⟨(trial 19 0x354560ff4c75dd88be10a791fd530877efecf000686d34 0x42e27431decd5c287160ae6c2094ce037bb272000686d34 0x2a625504f9a1c0960f0211bd05021a6170400000034751a22afffe3c80000195000064bfff),(.joint (sixlit 0x21c22047004807001b20d2a0c96235004280b406987ffc236006d06988000236006d800021aafbf3ce004f [0x1c0001de0000001fb3e80000434c2e40000564f6,0x2cccccb000000034,0x1bf00195b5540016b3456a515907660000564ee,0x1bf00195b5540016b3456a515907660000564ee,0xc002fb56330a1e04829b49c204128c847000447d2c,0x108bf300e1cb2918037bc84d101420f9212d000486530] [334766,131074,579850,579850,2619361,7363631] 33460336984064) (sixlit 0x1ed117b603c607a00b78eea0bf80cb000e0057170e7ffc450817502b401505c3a000114205d40ad005480010002fbfffe020f [0x0,0x4000000000000036,0x2b4454d6a0f0ed53e19e0b0110cd011c3138a0fc000697532,0x2b4454d6a0f0ed53e19e0b0110cd011c3138a0fc000697532,0x200c83fdbba0b4590a750047717f9d3c4a269d000878468,0x130238670307c23b1e240b87887c0685f0af36f000697d68] [1,1,6272098,6272098,4746334,13400515] 15207300595712) (cand false 20 [0x0,0x0,0x0,0x4064c099b18529a00002329a,0x244221383a2f09b326c00003431c,0x11481748009af9078e88a4000044b60,0x0,0x0,0x0,0x0,0x8c246e8961eac669200ddc21d4dbea000475c26,0x81e6c8d28ac18019a5436b765ac000265426,0x418f04f9b620920b8ee38c000054b20,0x957a0059a5e0ecc716647ebe3c4000255c28,0x52b8266e609e3339e9210000044b20,0x5300404550212d313c1230a0000453a2,0x0,0x0,0x0,0x0,0x0,0x1401ac2809240c9338b861234232000474ba4,0x4f2024c6b404afbcdd2ba10000552e2,0x22024c106d5115c87668470ed1000654b62,0x1402b32409768d0ab80873e2e090000474ba4,0x2008262e9c4c3339e5a1bdfbf798000465428,0x1025b341bc4c5dd7392fc6bffb1d0004653e6,0x68a00af90049e8b09654c000054362,0x10116280b15810e2e76dd0e41900046535e,0x10cac126bc8ff36c1ae2aabe000054ba4,0x880948c1ce3c56a87eaedfe37000654b5e,0x88021d93028ca040fbef44952cda40006753a4,0x2013400406ee5ba139b544081588fbe000475c2a,0x5a283036931655a8d99b2afd000054be8,0xa0830487db86da04e84aa6fbf2b0004653a4,0x4019700015490433293e0f5b5244000465ba4,0x1406011607a4c78f75dd009fd3dd40004653e6,0x1401eb8282ad0b58086fc9939bc99000475b60,0x1c2001160d840053a60f2817a493c1e73b51ea000896c68,0x142034a89c0306d3c56d0015f6ea63000675bd8] 176082717 0x38000e00e58010205610109814528429c1020a22cb48c3aa04ef86) (cand false 20 [0x0,0x0,0x0,0x50652119f1fd2be00002329a,0x264229c052358c432ca00003431c,0xa91817cad0f301c94c89a4000054b60,0x0,0x0,0x0,0x0,0x8c24767a81dea2f81005ccb704e654000475c26,0x60f115047ec126e1aa851687759e000265c26,0x425105115a4695ceaae558000054b20,0x4d28821a68f023acb4e906ebfd5c000066428,0x54d826f2a02e2f5cc9356000044b20,0x2a02041c9d0593111b1d25300000553a2,0x0,0x0,0x0,0x0,0x0,0x3f84108cb962bb328741f2272000065ba4,0x10607374410482bac127b5000054b22,0x1066a4869473e728f0fc9b14c9000265362,0x4028e2808c6b6a33b1d25d86c14c000275ba4,0x10070e2eb19cd423a0c405c5c0504000465c28,0x280a4a1235153a4ab3225ded3fd72d000475be6,0x58b83b8e64798b8d6570000053362,0x6938aba43c7af77242d63900005531e,0x1074688328678c742e3d62afd6000264ba4,0x20cfc10d4cfacdb194a019843d0002653a0,0x40696380972ace23b8b26ac6b2d6000275ba4,0x202438d02ae34110b9e192877835da000465c2a,0xb40b0b214ae467a738b0b89000044be8,0x2a2060b3f527077d19ad08a7cccb0004653e4,0x14200f6d28ea4da3a6f4786000044ba4,0x1005c4a60fa47d92f61a0684546580004653e6,0xc0d078c3cf4d4832478dd7b10000553e0,0x1c80011e2501805418167006e51e805e2b67a2000896c68,0x2c0513c2804414c41324c9e3fe75f000475b9e] 206647689 0x38000e00e58210205610109814528429c1000222cb48c3aa04ef86)),by decide +kernel⟩
theorem lower_region: Slices false:= by
  let cs: List Cell:= [(2199023255552,2199023255552,2199023255552),(2199023255552,6597069766656,2199023255552),(6597069766656,2199023255552,2199023255552),(6597069766656,6597069766656,2199023255552),(2199023255552,10995116277760,2199023255552),(2199023255552,15393162788864,2199023255552),(6597069766656,10995116277760,2199023255552),(6597069766656,15393162788864,2199023255552),(10995116277760,2199023255552,2199023255552),(10995116277760,6597069766656,2199023255552),(15393162788864,2199023255552,2199023255552),(15393162788864,6597069766656,2199023255552),(10995116277760,10995116277760,2199023255552),(10995116277760,15393162788864,2199023255552),(15393162788864,10995116277760,2199023255552),(15393162788864,15393162788864,2199023255552)]
  apply cells_to_slices (cells:=cs)
  · decide +kernel
  · simp only [cs,List.forall_mem_cons]
    exact ⟨lo0,lo1,lo2,lo3,lo4,lo5,lo6,lo7,lo8,lo9,lo10,lo11,lo12,lo13,lo14,lo15,by simp⟩
end MOtie.Fixed.Eval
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
lemma normalized_pair (A: Finset (Fin n)) (ha: A.card = 2)
    (hk: 2 ≤ k) (hn: k ≤ n) :
    0 < moment k 2 (twoClass A 0 0) ∧
    moment k 4 (twoClass A 0 0) / moment k 2 (twoClass A 0 0)^2 =
      1 / ((n-2).choose (k-2): ℝ):= by
  have he (q: ℕ) (hq: q ≠ 0):= OMA.R_mo_506044_R3_H1_R2.single_moment A ha hk q hq
  rw [he 4 (by decide),he 2 (by decide)]
  have hN: 0 < ((n-2).choose (k-2): ℝ):= by
    exact_mod_cast Nat.choose_pos (show k-2 ≤ n-2 by omega)
  exact ⟨hN, by field_simp⟩
theorem sharp_strip (n k: ℕ) (hk: 4 ≤ k) (hn: 6*k ≤ n+10)
    (hn' : n+13 < 9*k)
    (sep: 500*(k-2)+125 ≤ 63*(n-2)) :
    ∃ (E A: Finset (Fin n)) (a b L: ℝ), E.card = 2 ∧ A.card = 3 ∧
      0 < moment k 2 (twoClass A a b) ∧
      moment k 4 (twoClass A a b) / moment k 2 (twoClass A a b)^2 =
        L / ((n-2).choose (k-2): ℝ) ∧
      (L ≤ 1 → Optimal k (twoClass E 0 0)) ∧
      (1 ≤ L → Optimal k (twoClass A a b)):= by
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
  have bound: p ≤ 126/1000-h/4:= by
    have sep' : 500*((k:ℝ)-2)+125 ≤ 63*((n:ℝ)-2):= by
      have sn: 2 ≤ n:= by omega
      have sk: 2 ≤ k:= by omega
      have g: 500*((k-2:ℕ):ℝ)+125 ≤ 63*((n-2:ℕ):ℝ):= by exact_mod_cast sep
      rw [Nat.cast_sub sn,Nat.cast_sub sk] at g
      push_cast at g
      exact g
    unfold p
    nlinarith only [mul_le_mul_of_nonneg_right sep' hpos.le,he]
  have coord: ∃ x y: ℝ, x ∈ Set.Icc (0:ℝ) 1 ∧ y ∈ Set.Icc (0:ℝ) 1 ∧
      p = tiling false x y ∧ h = cap false y:= by
    refine ⟨50*(p-106/1000+h/4),125*h/7,⟨by linarith,by linarith⟩,
      ⟨by linarith,by linarith⟩,?_,?_⟩ <;> norm_num [tiling,cap] <;> ring
  obtain ⟨x,y,hx,hy,ep,eh⟩ := coord
  have rich: Rich false x y p h:= by
    let D: ℤ:= n-2
    let K: ℤ:= k-2
    have hd: (D:ℝ) * cap false y = 1:= by
      rw [← eh]
      simpa only [D,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] using he
    have hp: (D:ℝ)*tiling false x y = K:= by
      rw [← ep]
      dsimp only [D,K,p]
      push_cast
      rw [show ((n:ℝ)-2)*(((k:ℝ)-2)*h) = ((k:ℝ)-2)*(((n:ℝ)-2)*h) by ring,he,mul_one]
    have a: 2 ≤ K:= by unfold K; omega
    have b: 6*K ≤ D:= by unfold D K; omega
    have c: D ≤ 9*K+2:= by unfold D K; omega
    rw [ep,eh]
    exact lower_region x y hx hy D K a b c hd hp
  obtain ⟨B,C,L,hM,hL,hi,hc,hy',ha,hr⟩ := rich
  have st: Stable (jointMap (cap false y) B C) (beta false):=
    lower_bound _ x y hx hy (lower_link x y B C (by rw [← eh]; exact ha))
  rw [← eh] at st
  have hb:= lower_done hpos.le h1 st hc hy' hr
  obtain ⟨E,_,hE⟩ := exists_subset_card_eq (s:= (univ: Finset (Fin n))) (n:= 2)
    (by simpa using (show 2 ≤ n by omega))
  obtain ⟨A,_,hA⟩ := exists_subset_card_eq (s:= (univ: Finset (Fin n))) (n:= 3)
    (by simpa using (show 3 ≤ n by omega))
  obtain ⟨he',her⟩ := normalized_pair E hE (show 2 ≤ k by omega) (by omega)
  obtain ⟨ha',har⟩ := normalized_triple A hA (show 3 ≤ k by omega) (by omega)
    p h B C rfl rfl hi hM
  rw [← hL] at har
  refine ⟨E,A,cross h B C,outer h B C,L,hE,hA,ha',har,?_,?_⟩
  · intro hl
    apply hit _ he' her
    intro z
    refine (comparison (show 3 ≤ k by omega) (by omega) p h _ rfl rfl hb z).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by simp [hl]) (by positivity)) (sq_nonneg _)
  · intro hl
    apply hit _ ha' har
    have hc' : max 1 L = L:= by simp [max_eq_right hl]
    rw [hc'] at hb
    exact comparison (show 3 ≤ k by omega) (by omega) p h L rfl rfl hb
end SharpSix
end
open Finset
noncomputable section
namespace MOnine
structure Params where
  a: ℝ
  b: ℝ
  c: ℝ
  d: ℝ
  e: ℝ
  f: ℝ
def prob (p: Params) (r: ℕ): ℝ:=
  match r with
  | 2 => 1
  | 3 => p.a
  | 4 => p.b
  | 5 => p.c
  | 6 => p.d
  | 7 => p.e
  | 8 => p.f
  | _ => 0
def law (n k: ℕ): Params:=
  let a:= ((k: ℝ)-2)/((n: ℝ)-2)
  let b:= a*((k: ℝ)-3)/((n: ℝ)-3)
  let c:= b*((k: ℝ)-4)/((n: ℝ)-4)
  let d:= c*((k: ℝ)-5)/((n: ℝ)-5)
  let e:= d*((k: ℝ)-6)/((n: ℝ)-6)
  let f:= e*((k: ℝ)-7)/((n: ℝ)-7)
  ⟨a,b,c,d,e,f⟩
def obj {ι: Type} [DecidableEq ι] (p: Params)
    (s: Finset (Finset ι)) (w: Finset ι → ℝ): ℝ:=
  (∑ A ∈ s, ∑ B ∈ s, prob p (A ∪ B).card * w A * w B)^2 -
    ∑ A ∈ s, ∑ B ∈ s, ∑ C ∈ s, ∑ D ∈ s,
      prob p (A ∪ B ∪ C ∪ D).card * w A * w B * w C * w D
end MOnine
end
open Finset
noncomputable section
namespace MOnine
abbrev Block (n: ℕ):= Fin n → Fin n → ℝ
def Positive {n: ℕ} (M: Block n): Prop:=
  ∀ z: Fin n → ℝ, 0 ≤ ∑ i, ∑ j, M i j * z i * z j
def b0 (p: Params): Block 2:=
  let a:= p.a
  let b:= p.b
  let f:= p.f
  ![![12*(a*a-b),0], ![0,12*(b*b-f)]]
def b1 (p: Params): Block 3:=
  let a:= p.a
  let b:= p.b
  let c:= p.c
  let d:= p.d
  let e:= p.e
  let f:= p.f
  ![![12*(b-c),6*(b-c),12*(a*b-d)],
    ![6*(b-c),6*(b-c),6*(a*b-d)],
    ![12*(a*b-d),6*(a*b-d),6*(a*b-3*e+2*f)]]
def b2 (p: Params): Block 4:=
  let a:= p.a
  let b:= p.b
  let c:= p.c
  let d:= p.d
  let e:= p.e
  let f:= p.f
  let h:= b-2*a*b-3*d+6*e-2*f
  let q:= -4*d+6*e-2*f
  let z:= b-3*c+3*d-a*b
  let w:= b-5*c+6*d-2*a*b
  ![![3*(a-6*b+5*c),0,6*z,3*w],
    ![0,6*(b-c),-12*(c-d),0],
    ![6*z,-12*(c-d),6*h,6*q],
    ![3*w,0,6*q,6*h]]
def a2 (p: Params): ℝ:= 3*(p.a-2*p.b+p.c)
def b3 (p: Params): Block 2:=
  let a:= p.a
  let b:= p.b
  let c:= p.c
  let d:= p.d
  let e:= p.e
  let f:= p.f
  let z:= 4*(a-8*b+11*c-4*d)
  ![![2*(1-9*a+7*b+c),z],
    ![z,2*(a*b+a-3*b-13*c+35*d-27*e+6*f)]]
def a3 (p: Params): Block 2:=
  let a:= p.a
  let b:= p.b
  let c:= p.c
  let d:= p.d
  let z:= -(2*a+5*b-11*c+4*d)
  ![![2*(1-3*a+4*b-2*c),z],
    ![z,2*(4*a*b+a-3*b+2*c-4*d)]]
def b4 (p: Params): ℝ:=
  2*(1+4*p.a*p.b-4*p.a-17*p.b+64*p.c-78*p.d+36*p.e-6*p.f)
def a4 (p: Params): ℝ:= 2*(1-8*p.a*p.b-4*p.a+13*p.b-14*p.c+12*p.d)
structure Valid (p: Params): Prop where
  h0: Positive (b0 p)
  h1: Positive (b1 p)
  h2: Positive (b2 p)
  t2: 0 ≤ a2 p
  h3: Positive (b3 p)
  t3: Positive (a3 p)
  h4: 0 ≤ b4 p
  t4: 0 ≤ a4 p
end MOnine
end
open Finset
noncomputable section
namespace MOnine
variable {ι: Type} [DecidableEq ι]
def t0 (A B: Finset ι): Fin 2:=
  if (A ∩ B).card = 0 then 1 else 0
def t1 (A B R: Finset ι): Fin 3:=
  if (A ∩ B).card = 0 then 2 else if R ⊆ A ∧ R ⊆ B then 0 else 1
def t2 (A B R: Finset ι): Fin 4:=
  if (A ∩ B).card = 0 then (if A ⊆ R ∨ B ⊆ R then 2 else 3)
  else if A ⊆ R ∨ B ⊆ R then 0 else 1
def v2 (A B R: Finset ι) (i: ι): ℝ:=
  if t2 A B R = 0 then (if i ∈ A ∧ i ∈ B then 1 else -1) else 0
def v3 (A B R: Finset ι) (i: ι): ℝ:=
  if (A ∩ B).card = 0 then
    (if (i ∈ A ∧ ¬ A ⊆ R) ∨ (i ∈ B ∧ ¬ B ⊆ R) then 2 else -1)
  else if i ∈ A ∧ i ∈ B then 2 else -1
def v4 (A B: Finset ι) (i j: ι): ℝ:=
  if i = j then 0 else if (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B) then 2 else -1
def atSet (p: Params) (A B C D R: Finset ι): ℝ:=
  match R.card with
  | 0 => b0 p (t0 A B) (t0 C D)
  | 1 => b1 p (t1 A B R) (t1 C D R)
  | 2 => b2 p (t2 A B R) (t2 C D R) +
      (a2 p / 2) * (∑ i ∈ R, v2 A B R i * v2 C D R i)
  | 3 => b3 p (t0 A B) (t0 C D) +
      (a3 p (t0 A B) (t0 C D) / 3) * (∑ i ∈ R, v3 A B R i * v3 C D R i)
  | 4 => b4 p + (a4 p / 12) * (∑ i ∈ R, ∑ j ∈ R, v4 A B i j * v4 C D i j)
  | _ => 0
def gram (p: Params) (A B C D: Finset ι): ℝ:=
  if (A ∩ B).card = 2 ∨ (C ∩ D).card = 2 then 0 else
    ∑ R ∈ ((A ∪ B) ∩ (C ∪ D)).powerset, atSet p A B C D R
def relation (p: Params) (A B C D: Finset ι): Prop:=
  gram p A B C D + gram p A C B D + gram p A D B C =
    12 * (prob p (A ∪ B).card * prob p (C ∪ D).card +
      prob p (A ∪ C).card * prob p (B ∪ D).card +
      prob p (A ∪ D).card * prob p (B ∪ C).card -
      3 * prob p (A ∪ B ∪ C ∪ D).card)
end MOnine
end
open Finset
noncomputable section
namespace MOnine
variable {ι: Type} [DecidableEq ι]
lemma b0_symm (p: Params) (i j: Fin 2): b0 p i j = b0 p j i:= by
  fin_cases i <;> fin_cases j <;> rfl
lemma b1_symm (p: Params) (i j: Fin 3): b1 p i j = b1 p j i:= by
  fin_cases i <;> fin_cases j <;> rfl
lemma b2_symm (p: Params) (i j: Fin 4): b2 p i j = b2 p j i:= by
  fin_cases i <;> fin_cases j <;> rfl
lemma b3_symm (p: Params) (i j: Fin 2): b3 p i j = b3 p j i:= by
  fin_cases i <;> fin_cases j <;> rfl
lemma a3_symm (p: Params) (i j: Fin 2): a3 p i j = a3 p j i:= by
  fin_cases i <;> fin_cases j <;> rfl
lemma gram_ab (p: Params) (A B C D: Finset ι) :
    gram p B A C D = gram p A B C D:= by
  unfold gram
  rw [inter_comm B A, union_comm B A]
  have et: t0 B A = t0 A B:= by simp [t0, inter_comm B A]
  have e1 (R: Finset ι): t1 B A R = t1 A B R:= by
    unfold t1; rw [inter_comm B A]; split_ifs <;> grind
  have e2 (R: Finset ι): t2 B A R = t2 A B R:= by
    unfold t2; rw [inter_comm B A]; split_ifs <;> grind
  have f2 (R: Finset ι) (i: ι): v2 B A R i = v2 A B R i:= by
    unfold v2; rw [e2]; split_ifs <;> grind
  have f3 (R: Finset ι) (i: ι): v3 B A R i = v3 A B R i:= by
    unfold v3; rw [inter_comm B A]; split_ifs <;> grind
  have f4 (i j: ι): v4 B A i j = v4 A B i j:= by
    unfold v4; split_ifs <;> grind
  simp only [atSet, et, e1, e2, f2, f3, f4]
lemma gram_flip (p: Params) (A B C D: Finset ι) :
    gram p C D A B = gram p A B C D:= by
  unfold gram
  rw [inter_comm (C ∪ D) (A ∪ B)]
  split_ifs with h h' h' <;> try grind
  apply sum_congr rfl
  intro R _
  unfold atSet
  split
  · apply b0_symm
  · apply b1_symm
  · simp only [b2_symm p (t2 C D R) (t2 A B R), mul_comm]
  · simp only [b3_symm p (t0 C D) (t0 A B), a3_symm p (t0 C D) (t0 A B), mul_comm]
  · simp only [mul_comm]
  · rfl
lemma gram_cd (p: Params) (A B C D: Finset ι) :
    gram p A B D C = gram p A B C D:= by
  rw [gram_flip p D C A B, gram_ab p C D A B, gram_flip p A B C D]
lemma rel_ab (p: Params) (A B C D: Finset ι) (h: relation p A B C D) :
    relation p B A C D:= by
  unfold relation at *
  rw [gram_ab, gram_flip p A D B C, gram_flip p A C B D, union_comm B A]
  simpa only [mul_comm, add_assoc, add_left_comm, add_comm] using h
lemma rel_bc (p: Params) (A B C D: Finset ι) (h: relation p A B C D) :
    relation p A C B D:= by
  unfold relation at *
  rw [gram_cd p A D B C, union_comm C B]
  simpa only [union_assoc, union_left_comm, union_comm, add_comm, add_assoc,
    add_left_comm] using h
lemma rel_cd (p: Params) (A B C D: Finset ι) (h: relation p A B C D) :
    relation p A B D C:= by
  unfold relation at *
  rw [gram_cd p A B C D]
  simpa only [union_assoc, union_left_comm, union_comm, add_comm, add_assoc,
    add_left_comm] using h
end MOnine
end
open Finset
noncomputable section
namespace MOnine
variable {X Y: Type}
lemma sum_swap2 (s: Finset X) (t: Finset Y) (g: X → X → Y → Y → ℝ) :
    (∑ a ∈ s, ∑ b ∈ s, ∑ i ∈ t, ∑ j ∈ t, g a b i j) =
       ∑ i ∈ t, ∑ j ∈ t, ∑ a ∈ s, ∑ b ∈ s, g a b i j:= by
  simpa only [sum_product] using (Finset.sum_comm (s:=s ×ˢ s) (t:=t ×ˢ t)
    (f:=fun x y => g x.1 x.2 y.1 y.2))
def PSD (K: X → X → ℝ): Prop:=
  ∀ (s: Finset X) (w: X → ℝ), 0 ≤ ∑ x ∈ s, ∑ y ∈ s, K x y * w x * w y
lemma PSD.plus {K L: X → X → ℝ} (hk: PSD K) (hl: PSD L) :
    PSD fun x y => K x y + L x y:= by
  intro s w
  simp only [add_mul, sum_add_distrib]
  exact add_nonneg (hk s w) (hl s w)
lemma PSD.scale {K: X → X → ℝ} (hk: PSD K) {c: ℝ} (hc: 0 ≤ c) :
    PSD fun x y => c * K x y:= by
  intro s w
  simpa only [mul_sum, mul_assoc] using mul_nonneg hc (hk s w)
lemma PSD.modulate {K: X → X → ℝ} (hk: PSD K) (f: X → ℝ) :
    PSD fun x y => K x y * (f x * f y):= by
  intro s w
  have h:= hk s (fun x => f x * w x)
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h
lemma PSD.const {c: ℝ} (hc: 0 ≤ c): PSD (fun (_ _: X) => c):= by
  intro s w
  rw [sum_comm]
  simpa only [sq, mul_sum, sum_mul, mul_assoc] using
    mul_nonneg hc (sq_nonneg (∑ x ∈ s, w x))
lemma PSD.rank (f: X → ℝ): PSD fun x y => f x * f y:= by
  simpa only [one_mul] using (PSD.const (X:=X) (le_rfl.trans zero_le_one)).modulate f
lemma PSD.total (s: Finset Y) (g: Y → X → X → ℝ) (hg: ∀ i ∈ s, PSD (g i)) :
    PSD fun x y => ∑ i ∈ s, g i x y:= by
  intro t w
  simp only [sum_mul]
  simpa only [sum_product] using (show 0 ≤ ∑ p ∈ t ×ˢ t, ∑ i ∈ s,
      g i p.1 p.2 * w p.1 * w p.2 from by
    rw [sum_comm]
    apply sum_nonneg
    intro i hi
    simpa only [sum_product] using hg i hi t w)
lemma PSD.block {m: ℕ} {B: Block m} (h: Positive B) (t: X → Fin m) :
    PSD fun x y => B (t x) (t y):= by
  intro s w
  have z:= h (fun i => ∑ x ∈ s, if t x = i then w x else 0)
  simp only [mul_sum, sum_mul] at z
  rw [sum_swap2 univ s, sum_comm] at z
  simpa only [mul_ite, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    using z
lemma PSD.weightSum {K: X → X → ℝ} (h: PSD K) {c: ℝ} (hc: 0 ≤ c)
    (s: Finset Y) (f: Y → X → ℝ) :
    PSD fun x y => K x y / c * ∑ i ∈ s, f i x * f i y:= by
  have H:= PSD.total s (fun i x y => K x y * (f i x * f i y))
    (fun i _ => h.modulate (f i))
  simpa only [div_eq_mul_inv, mul_sum, mul_assoc, mul_left_comm, mul_comm] using
    H.scale (inv_nonneg.mpr hc)
lemma PSD.gate {K: X → X → ℝ} (h: PSD K) (f: X → Prop) [DecidablePred f] :
    PSD fun x y => if f x ∧ f y then K x y else 0:= by
  intro s w
  have H:= h.modulate (fun x => if f x then 1 else 0) s w
  apply le_trans H
  refine le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_)
  by_cases hx: f x <;> by_cases hy: f y <;> simp [hx,hy]
end MOnine
end
open Finset
noncomputable section
namespace MOnine
variable {ι: Type} [DecidableEq ι]
abbrev Pair (ι: Type):= Finset ι × Finset ι
set_option maxHeartbeats 800000 in
lemma goodAt {p: Params} (hp: Valid p) (R: Finset ι) :
    PSD fun (x y: Pair ι) => atSet p x.1 x.2 y.1 y.2 R:= by
  unfold atSet
  generalize R.card = j
  rcases j with _|_|_|_|_|j
  · exact PSD.block hp.h0 (fun x: Pair ι => t0 x.1 x.2)
  · exact PSD.block hp.h1 (fun x: Pair ι => t1 x.1 x.2 R)
  · apply PSD.plus (PSD.block hp.h2 (fun x: Pair ι => t2 x.1 x.2 R))
    exact (PSD.total R (fun i (x y: Pair ι) => v2 x.1 x.2 R i * v2 y.1 y.2 R i)
      (fun i _ => PSD.rank (fun x: Pair ι => v2 x.1 x.2 R i))).scale (div_nonneg hp.t2 (by norm_num: (0:ℝ) ≤ 2))
  · apply PSD.plus (PSD.block hp.h3 (fun x: Pair ι => t0 x.1 x.2))
    exact (PSD.block hp.t3 (fun x: Pair ι => t0 x.1 x.2)).weightSum
      (by norm_num: (0:ℝ) ≤ 3) R (fun i x => v3 x.1 x.2 R i)
  · apply PSD.plus (PSD.const (X:=Pair ι) hp.h4)
    exact (PSD.total R (fun i (x y: Pair ι) => ∑ j ∈ R, v4 x.1 x.2 i j * v4 y.1 y.2 i j)
      (fun i _ => PSD.total R (fun j (x y: Pair ι) => v4 x.1 x.2 i j * v4 y.1 y.2 i j)
        (fun j _ => PSD.rank (fun x: Pair ι => v4 x.1 x.2 i j)))).scale (div_nonneg hp.t4 (by norm_num: (0:ℝ) ≤ 12))
  · exact PSD.const le_rfl
def covered (R: Finset ι) (x: Pair ι): Prop:=
  (x.1 ∩ x.2).card ≠ 2 ∧ R ⊆ x.1 ∪ x.2
noncomputable instance coveredDec (R: Finset ι): DecidablePred (covered R):=
  fun x => by unfold covered; infer_instance
lemma gram_positive {p: Params} (hp: Valid p) :
    PSD fun (x y: Pair ι) => gram p x.1 x.2 y.1 y.2:= by
  intro s w
  let T:= s.biUnion fun x => (x.1 ∪ x.2).powerset
  have H:= PSD.total T (fun (R: Finset ι) (x y: Pair ι) =>
      if covered R x ∧ covered R y then atSet p x.1 x.2 y.1 y.2 R else 0)
    (fun R _ => (goodAt hp R).gate (covered R)) s w
  apply le_trans H
  refine le_of_eq (sum_congr rfl fun x hx => sum_congr rfl fun y _ => ?_)
  congr 2
  unfold gram
  dsimp only
  split
  next he =>
    apply sum_eq_zero
    intro R _
    rcases he with h|h <;> simp [covered,h]
  next he =>
    rw [← sum_filter]
    have h: (T.filter fun R => covered R x ∧ covered R y) =
        ((x.1 ∪ x.2) ∩ (y.1 ∪ y.2)).powerset:= by
      ext R
      rw [mem_filter, mem_powerset, subset_inter_iff]
      constructor
      · exact fun h => ⟨h.2.1.2,h.2.2.2⟩
      · rintro ⟨h₁,h₂⟩
        exact ⟨mem_biUnion.mpr ⟨x,hx,mem_powerset.mpr h₁⟩,
          ⟨fun h => he (Or.inl h),h₁⟩,⟨fun h => he (Or.inr h),h₂⟩⟩
    rw [h]
end MOnine
end
open Finset
noncomputable section
namespace MOnine
variable {ι: Type} [DecidableEq ι]
lemma pSingle (i: ι) (g: Finset ι → ℝ) :
    ∑ s ∈ ({i}:Finset ι).powerset, g s = g ∅ + g {i}:= by
  simpa using (sum_powerset_insert (s:=∅) (a:=i) (by simp) g)
@[local simp] lemma b0_0_0 (p: Params): b0 p 0 0 = 12*(p.a*p.a-p.b):= rfl
@[local simp] lemma b0_0_1 (p: Params): b0 p 0 1 = 0:= rfl
@[local simp] lemma b0_1_0 (p: Params): b0 p 1 0 = 0:= rfl
@[local simp] lemma b0_1_1 (p: Params): b0 p 1 1 = 12*(p.b*p.b-p.f):= rfl
@[local simp] lemma b1_0_0 (p: Params): b1 p 0 0 = 12*(p.b-p.c):= rfl
@[local simp] lemma b1_0_1 (p: Params): b1 p 0 1 = 6*(p.b-p.c):= rfl
@[local simp] lemma b1_0_2 (p: Params): b1 p 0 2 = 12*(p.a*p.b-p.d):= rfl
@[local simp] lemma b1_1_0 (p: Params): b1 p 1 0 = 6*(p.b-p.c):= rfl
@[local simp] lemma b1_1_1 (p: Params): b1 p 1 1 = 6*(p.b-p.c):= rfl
@[local simp] lemma b1_1_2 (p: Params): b1 p 1 2 = 6*(p.a*p.b-p.d):= rfl
@[local simp] lemma b1_2_0 (p: Params): b1 p 2 0 = 12*(p.a*p.b-p.d):= rfl
@[local simp] lemma b1_2_1 (p: Params): b1 p 2 1 = 6*(p.a*p.b-p.d):= rfl
@[local simp] lemma b1_2_2 (p: Params): b1 p 2 2 = 6*(p.a*p.b-3*p.e+2*p.f):= rfl
@[local simp] lemma b2_0_0 (p: Params): b2 p 0 0 = 3*(p.a-6*p.b+5*p.c):= rfl
@[local simp] lemma b2_0_1 (p: Params): b2 p 0 1 = 0:= rfl
@[local simp] lemma b2_0_2 (p: Params): b2 p 0 2 = 6*(p.b-3*p.c+3*p.d-p.a*p.b):= rfl
@[local simp] lemma b2_0_3 (p: Params): b2 p 0 3 = 3*(p.b-5*p.c+6*p.d-2*p.a*p.b):= rfl
@[local simp] lemma b2_1_0 (p: Params): b2 p 1 0 = 0:= rfl
@[local simp] lemma b2_1_1 (p: Params): b2 p 1 1 = 6*(p.b-p.c):= rfl
@[local simp] lemma b2_1_2 (p: Params): b2 p 1 2 = -12*(p.c-p.d):= rfl
@[local simp] lemma b2_1_3 (p: Params): b2 p 1 3 = 0:= rfl
@[local simp] lemma b2_2_0 (p: Params): b2 p 2 0 = 6*(p.b-3*p.c+3*p.d-p.a*p.b):= rfl
@[local simp] lemma b2_2_1 (p: Params): b2 p 2 1 = -12*(p.c-p.d):= rfl
@[local simp] lemma b2_2_2 (p: Params): b2 p 2 2 = 6*(p.b-2*p.a*p.b-3*p.d+6*p.e-2*p.f):= rfl
@[local simp] lemma b2_2_3 (p: Params): b2 p 2 3 = 6*(-4*p.d+6*p.e-2*p.f):= rfl
@[local simp] lemma b2_3_0 (p: Params): b2 p 3 0 = 3*(p.b-5*p.c+6*p.d-2*p.a*p.b):= rfl
@[local simp] lemma b2_3_1 (p: Params): b2 p 3 1 = 0:= rfl
@[local simp] lemma b2_3_2 (p: Params): b2 p 3 2 = 6*(-4*p.d+6*p.e-2*p.f):= rfl
@[local simp] lemma b2_3_3 (p: Params): b2 p 3 3 = 6*(p.b-2*p.a*p.b-3*p.d+6*p.e-2*p.f):= rfl
@[local simp] lemma b3_0_0 (p: Params): b3 p 0 0 = 2*(1-9*p.a+7*p.b+p.c):= rfl
@[local simp] lemma b3_0_1 (p: Params): b3 p 0 1 = 4*(p.a-8*p.b+11*p.c-4*p.d):= rfl
@[local simp] lemma b3_1_0 (p: Params): b3 p 1 0 = 4*(p.a-8*p.b+11*p.c-4*p.d):= rfl
@[local simp] lemma b3_1_1 (p: Params): b3 p 1 1 = 2*(p.a*p.b+p.a-3*p.b-13*p.c+35*p.d-27*p.e+6*p.f):= rfl
@[local simp] lemma a3_0_0 (p: Params): a3 p 0 0 = 2*(1-3*p.a+4*p.b-2*p.c):= rfl
@[local simp] lemma a3_0_1 (p: Params): a3 p 0 1 = -(2*p.a+5*p.b-11*p.c+4*p.d):= rfl
@[local simp] lemma a3_1_0 (p: Params): a3 p 1 0 = -(2*p.a+5*p.b-11*p.c+4*p.d):= rfl
@[local simp] lemma a3_1_1 (p: Params): a3 p 1 1 = 2*(4*p.a*p.b+p.a-3*p.b+2*p.c-4*p.d):= rfl
set_option maxHeartbeats 1600000 in
lemma id1 (p: Params): ∀ (x0 x1: ι), x0 ≠ x1 → relation p {x0,x1} {x0,x1} {x0,x1} {x0,x1}:= by
  intro x0 x1 h01
  simp [relation, gram, prob,
    card_insert_of_notMem,
    *]
  ring
set_option maxHeartbeats 1600000 in
lemma id2 (p: Params): ∀ (x0 x1 x2: ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → relation p {x0,x1} {x0,x1} {x0,x1} {x0,x2}:= by
  intro x0 x1 x2 h01 h02 h12
  simp [relation, gram, prob,
    insert_union, insert_eq_of_mem,
    card_insert_of_notMem,
    *, h02.symm, h12.symm]
  ring
set_option maxHeartbeats 1600000 in
lemma id3 (p: Params): ∀ (x0 x1 x2 x3: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → relation p {x0,x1} {x0,x1} {x0,x1} {x2,x3}:= by
  intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
  simp [relation, gram, prob,
    insert_union,
    card_insert_of_notMem,
    *, h02.symm, h03.symm, h12.symm, h13.symm]
  ring
set_option maxHeartbeats 1600000 in
lemma id4 (p: Params): ∀ (x0 x1 x2: ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → relation p {x0,x1} {x0,x1} {x0,x2} {x0,x2}:= by
  intro x0 x1 x2 h01 h02 h12
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    sum_insert, insert_subset_iff, *, h01.symm, h02.symm, h12.symm]
  ring
set_option maxHeartbeats 1600000 in
lemma id5 (p: Params): ∀ (x0 x1 x2 x3: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → relation p {x0,x1} {x0,x1} {x0,x2} {x0,x3}:= by
  intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    sum_insert, insert_subset_iff, *, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  ring
set_option maxHeartbeats 1600000 in
lemma id6 (p: Params): ∀ (x0 x1 x2: ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → relation p {x0,x1} {x0,x1} {x0,x2} {x1,x2}:= by
  intro x0 x1 x2 h01 h02 h12
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    sum_insert, insert_subset_iff, *, h01.symm, h02.symm, h12.symm]
  ring
set_option maxHeartbeats 1600000 in
lemma id7 (p: Params): ∀ (x0 x1 x2 x3: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → relation p {x0,x1} {x0,x1} {x0,x2} {x1,x3}:= by
  intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    sum_insert, insert_subset_iff, *, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  ring
set_option maxHeartbeats 1600000 in
lemma id8 (p: Params): ∀ (x0 x1 x2 x3: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → relation p {x0,x1} {x0,x1} {x0,x2} {x2,x3}:= by
  intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    sum_insert, insert_subset_iff, *, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  ring
set_option maxHeartbeats 1600000 in
lemma id9 (p: Params): ∀ (x0 x1 x2 x3 x4: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → relation p {x0,x1} {x0,x1} {x0,x2} {x3,x4}:= by
  intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    insert_subset_iff, *, h01.symm, h02.symm, h03.symm, h04.symm, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm]
  ring
set_option maxHeartbeats 1600000 in
lemma id10 (p: Params): ∀ (x0 x1 x2 x3: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → relation p {x0,x1} {x0,x1} {x2,x3} {x2,x3}:= by
  intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    sum_insert, insert_subset_iff, *, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  ring
set_option maxHeartbeats 1600000 in
lemma id11 (p: Params): ∀ (x0 x1 x2 x3 x4: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → relation p {x0,x1} {x0,x1} {x2,x3} {x2,x4}:= by
  intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    sum_insert, insert_subset_iff, *, h01.symm, h02.symm, h03.symm, h04.symm, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]
  ring
set_option maxHeartbeats 1600000 in
lemma id12 (p: Params): ∀ (x0 x1 x2 x3 x4 x5: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → relation p {x0,x1} {x0,x1} {x2,x3} {x4,x5}:= by
  intro x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    insert_subset_iff, *, h01.symm, h02.symm, h03.symm, h04.symm, h05.symm, h12.symm, h13.symm, h14.symm, h15.symm, h24.symm, h25.symm, h34.symm, h35.symm]
  ring
set_option maxHeartbeats 1600000 in
lemma id13 (p: Params): ∀ (x0 x1 x2 x3 x4: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → relation p {x0,x1} {x0,x2} {x0,x3} {x0,x4}:= by
  intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, pSingle,
    insert_subset_iff, *, h02.symm, h03.symm, h04.symm, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]
  ring
set_option maxHeartbeats 1600000 in
lemma id14 (p: Params): ∀ (x0 x1 x2 x3: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → relation p {x0,x1} {x0,x2} {x0,x3} {x1,x2}:= by
  intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    sum_insert, insert_subset_iff, *, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  ring
set_option maxHeartbeats 1600000 in
lemma id15 (p: Params): ∀ (x0 x1 x2 x3 x4: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → relation p {x0,x1} {x0,x2} {x0,x3} {x1,x4}:= by
  intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    insert_subset_iff, *, h01.symm, h02.symm, h03.symm, h04.symm, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]
  ring
set_option maxHeartbeats 1600000 in
lemma id16 (p: Params): ∀ (x0 x1 x2 x3 x4 x5: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → relation p {x0,x1} {x0,x2} {x0,x3} {x4,x5}:= by
  intro x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, pSingle,
    insert_subset_iff, *, h02.symm, h03.symm, h04.symm, h05.symm, h12.symm, h13.symm, h14.symm, h15.symm, h23.symm, h24.symm, h25.symm, h34.symm, h35.symm]
  ring
set_option maxHeartbeats 1600000 in
lemma id17 (p: Params): ∀ (x0 x1 x2 x3 x4: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → relation p {x0,x1} {x0,x2} {x1,x2} {x3,x4}:= by
  intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    insert_subset_iff, *, h01.symm, h02.symm, h03.symm, h04.symm, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm]
  ring
set_option maxHeartbeats 1600000 in
lemma id18 (p: Params): ∀ (x0 x1 x2 x3: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → relation p {x0,x1} {x0,x2} {x1,x3} {x2,x3}:= by
  intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    sum_insert, insert_subset_iff, *, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  ring
set_option maxHeartbeats 1600000 in
lemma id19 (p: Params): ∀ (x0 x1 x2 x3 x4: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → relation p {x0,x1} {x0,x2} {x1,x3} {x2,x4}:= by
  intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    sum_insert, insert_subset_iff, *, h01.symm, h02.symm, h03.symm, h04.symm, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]
  ring
set_option maxHeartbeats 1600000 in
lemma id20 (p: Params): ∀ (x0 x1 x2 x3 x4 x5: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → relation p {x0,x1} {x0,x2} {x1,x3} {x4,x5}:= by
  intro x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    insert_subset_iff, *, h01.symm, h02.symm, h03.symm, h04.symm, h05.symm, h12.symm, h13.symm, h14.symm, h15.symm, h23.symm, h24.symm, h25.symm, h34.symm, h35.symm]
  ring
set_option maxHeartbeats 1600000 in
lemma id21 (p: Params): ∀ (x0 x1 x2 x3 x4 x5: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → relation p {x0,x1} {x0,x2} {x3,x4} {x3,x5}:= by
  intro x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    insert_subset_iff, *, h01.symm, h02.symm, h03.symm, h04.symm, h05.symm, h12.symm, h13.symm, h14.symm, h15.symm, h23.symm, h24.symm, h25.symm, h34.symm, h35.symm, h45.symm]
  ring
set_option maxHeartbeats 1600000 in
lemma id22 (p: Params): ∀ (x0 x1 x2 x3 x4 x5 x6: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x0 ≠ x6 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x1 ≠ x6 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x2 ≠ x6 → x3 ≠ x4 → x3 ≠ x5 → x3 ≠ x6 → x4 ≠ x5 → x4 ≠ x6 → x5 ≠ x6 → relation p {x0,x1} {x0,x2} {x3,x4} {x5,x6}:= by
  intro x0 x1 x2 x3 x4 x5 x6 h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, pSingle,
    insert_subset_iff, *, h02.symm, h03.symm, h04.symm, h05.symm, h06.symm, h12.symm, h13.symm, h14.symm, h15.symm, h16.symm, h23.symm, h24.symm, h25.symm, h26.symm, h35.symm, h36.symm, h45.symm, h46.symm]
  ring
set_option maxHeartbeats 1600000 in
lemma id23 (p: Params): ∀ (x0 x1 x2 x3 x4 x5 x6 x7: ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x0 ≠ x6 → x0 ≠ x7 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x1 ≠ x6 → x1 ≠ x7 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x2 ≠ x6 → x2 ≠ x7 → x3 ≠ x4 → x3 ≠ x5 → x3 ≠ x6 → x3 ≠ x7 → x4 ≠ x5 → x4 ≠ x6 → x4 ≠ x7 → x5 ≠ x6 → x5 ≠ x7 → x6 ≠ x7 → relation p {x0,x1} {x2,x3} {x4,x5} {x6,x7}:= by
  intro x0 x1 x2 x3 x4 x5 x6 x7 h01 h02 h03 h04 h05 h06 h07 h12 h13 h14 h15 h16 h17 h23 h24 h25 h26 h27 h34 h35 h36 h37 h45 h46 h47 h56 h57 h67
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union,
    card_insert_of_notMem,
    insert_subset_iff, *, h02.symm, h03.symm, h04.symm, h05.symm, h06.symm, h07.symm, h12.symm, h13.symm, h14.symm, h15.symm, h16.symm, h17.symm, h24.symm, h25.symm, h26.symm, h27.symm, h34.symm, h35.symm, h36.symm, h37.symm, h46.symm, h47.symm, h56.symm, h57.symm]
  ring
end MOnine
end
open Finset
noncomputable section
namespace MOnine
variable {ι: Type}
lemma universal [DecidableEq ι] (p: Params) (A B C D: Finset ι)
    (ha: A.card = 2) (hb: B.card = 2) (hc: C.card = 2) (hd: D.card = 2) :
    relation p A B C D:=
  classify (relation p) (rel_ab p) (rel_bc p) (rel_cd p)
    (id1 p) (id2 p) (id3 p) (id4 p) (id5 p) (id6 p) (id7 p) (id8 p)
    (id9 p) (id10 p) (id11 p) (id12 p) (id13 p) (id14 p) (id15 p) (id16 p)
    (id17 p) (id18 p) (id19 p) (id20 p) (id21 p) (id22 p) (id23 p)
    A B C D ha hb hc hd
abbrev Four (ι: Type):= Finset ι → Finset ι → Finset ι → Finset ι → ℝ
variable (s: Finset (Finset ι)) (w: Finset ι → ℝ)
def contract (F: Four ι): ℝ:=
  ∑ A ∈ s, ∑ B ∈ s, ∑ C ∈ s, ∑ D ∈ s, F A B C D * w A * w B * w C * w D
lemma contract_bc (F: Four ι) :
    contract s w (fun A B C D => F A C B D) = contract s w F:= by
  unfold contract
  apply sum_congr rfl
  intro A _
  rw [sum_comm]
  exact sum_congr rfl fun B _ => sum_congr rfl fun C _ => sum_congr rfl fun D _ => by ring
lemma contract_cd (F: Four ι) :
    contract s w (fun A B C D => F A B D C) = contract s w F:= by
  unfold contract
  refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun C _ => sum_congr rfl fun D _ => by ring
lemma contract_db (F: Four ι) :
    contract s w (fun A B C D => F A D B C) = contract s w F:=
  (contract_cd s w (fun A B C D => F A C B D)).trans (contract_bc s w F)
lemma contract_gram [DecidableEq ι] {p: Params} (hp: Valid p): 0 ≤ contract s w (gram p):= by
  have H:= gram_positive hp (s ×ˢ s) (fun x => w x.1 * w x.2)
  simpa only [sum_product,contract,mul_assoc] using H
def secondPair [DecidableEq ι] (p: Params) (A B C D: Finset ι): ℝ:=
  prob p (A ∪ B).card * prob p (C ∪ D).card
def fourthProb [DecidableEq ι] (p: Params) (A B C D: Finset ι): ℝ:=
  prob p (A ∪ B ∪ C ∪ D).card
lemma contract_obj [DecidableEq ι] (p: Params) :
    obj p s w = contract s w (secondPair p) - contract s w (fourthProb p):= by
  unfold obj contract secondPair fourthProb
  congr 1
  rw [sq]
  simp only [sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun A _ => sum_congr rfl fun B _ => sum_congr rfl fun C _ =>
    sum_congr rfl fun D _ => by ring
lemma contract_plus (F G: Four ι) :
    contract s w (fun A B C D => F A B C D + G A B C D) =
      contract s w F + contract s w G:= by
  simp only [contract, add_mul, sum_add_distrib]
lemma contract_minus (F G: Four ι) :
    contract s w (fun A B C D => F A B C D - G A B C D) =
      contract s w F - contract s w G:= by
  simp only [contract, sub_mul, sum_sub_distrib]
lemma contract_factor (c: ℝ) (F: Four ι) :
    contract s w (fun A B C D => c * F A B C D) = c * contract s w F:= by
  simp only [contract, mul_sum, mul_assoc]
def tri (F: Four ι) (A B C D: Finset ι): ℝ:=
  F A B C D + F A C B D + F A D B C
lemma contract_tri (F: Four ι): contract s w (tri F) = 3 * contract s w F:= by
  unfold tri
  rw [contract_plus, contract_plus, contract_bc s w F, contract_db s w F]
  ring
lemma valid_obj [DecidableEq ι] (hs: ∀ e ∈ s, e.card = 2) {p: Params} (hp: Valid p) :
    0 ≤ obj p s w:= by
  have h: contract s w (tri (gram p)) = contract s w
      (fun A B C D => 12 * (tri (secondPair p) A B C D - 3 * fourthProb p A B C D)):= by
    unfold contract
    refine sum_congr rfl fun A ha => sum_congr rfl fun B hb => sum_congr rfl fun C hc =>
      sum_congr rfl fun D hd => ?_
    have eq:= universal p A B C D (hs A ha) (hs B hb) (hs C hc) (hs D hd)
    unfold tri secondPair fourthProb
    unfold relation at eq
    rw [eq]
  rw [contract_tri, contract_factor, contract_minus, contract_tri, contract_factor] at h
  rw [contract_obj]
  linarith only [h, contract_gram s w hp]
end MOnine
end
open Finset
noncomputable section
namespace MOnine
structure Small (p: Params): Prop where
  ha: 0 ≤ p.a
  ha9: 9*p.a ≤ 1
  hb: 0 ≤ p.b
  hba: p.b ≤ p.a^2
  hb9: 9*p.b ≤ p.a
  hab9: 9*(p.a*p.b) ≤ p.b
  hc: 0 ≤ p.c
  hca: p.c ≤ p.a*p.b
  hc9: 9*p.c ≤ p.b
  hd: 0 ≤ p.d
  hd9: 9*p.d ≤ p.c
  he: 0 ≤ p.e
  he9: 9*p.e ≤ p.d
  hf: 0 ≤ p.f
  hf9: 9*p.f ≤ p.e
  hfb: p.f ≤ p.b*p.b
set_option maxHeartbeats 700000 in
lemma law_small {n k: ℕ} (hk: 4 ≤ k) (hn: 9*k ≤ n+13): Small (law n k):= by
  have hk' : (4:ℝ) ≤ k:= by exact_mod_cast hk
  have hn' : 9*(k:ℝ) ≤ n+13:= by exact_mod_cast hn
  have h0: 0 < (n:ℝ)-2:= by linarith
  let p:= law n k
  have ha: 0 ≤ p.a:= div_nonneg (by linarith: 0 ≤ (k:ℝ)-2) h0.le
  have ha9: 9*p.a ≤ 1:= by
    change 9 * (((k:ℝ)-2) / ((n:ℝ)-2)) ≤ 1
    rw [← mul_div_assoc, div_le_iff₀ h0]
    linarith only [hn']
  have step (i x: ℝ) (hi: 2 ≤ i) (hj: i ≤ 7) (hx: 0 ≤ x)
      (hz: (k:ℝ) < i → x = 0) :
      0 ≤ x*((k:ℝ)-i)/((n:ℝ)-i) ∧ x*((k:ℝ)-i)/((n:ℝ)-i) ≤ p.a*x:= by
    have h0' : 0 < (n:ℝ)-i:= by linarith
    rcases lt_or_ge (k:ℝ) i with h|h
    · simp [hz h]
    constructor
    · exact div_nonneg (mul_nonneg hx (sub_nonneg.mpr h)) h0'.le
    rw [mul_div_assoc, mul_comm p.a]
    apply mul_le_mul_of_nonneg_left _ hx
    change ((k:ℝ)-i)/((n:ℝ)-i) ≤ ((k:ℝ)-2)/((n:ℝ)-2)
    rw [div_le_div_iff₀ h0' h0]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi)
      (show 0 ≤ (n:ℝ)-k by linarith)]
  have mul9 (x y: ℝ) (hy: 0 ≤ y) (hxy: x ≤ p.a*y): 9*x ≤ y:= by
    linarith only [hxy,mul_le_mul_of_nonneg_right ha9 hy]
  have hb: 0 ≤ p.b ∧ p.b ≤ p.a*p.a:=
    step 3 p.a (by norm_num) (by norm_num) ha (by intro h; linarith)
  have hc: 0 ≤ p.c ∧ p.c ≤ p.a*p.b:=
    step 4 p.b (by norm_num) (by norm_num) hb.1 (by intro h; linarith)
  have hd: 0 ≤ p.d ∧ p.d ≤ p.a*p.c:= by
    refine step 5 p.c (by norm_num) (by norm_num) hc.1 ?_
    intro h
    have h' : k < 5:= by exact_mod_cast h
    have hk4: k = 4:= by omega
    simp [p,law,hk4]
  have he: 0 ≤ p.e ∧ p.e ≤ p.a*p.d:= by
    refine step 6 p.d (by norm_num) (by norm_num) hd.1 ?_
    intro h
    have h' : k < 6:= by exact_mod_cast h
    unfold p
    interval_cases k <;> norm_num [law]
  have hf: 0 ≤ p.f ∧ p.f ≤ p.a*p.e:= by
    refine step 7 p.e (by norm_num) (by norm_num) he.1 ?_
    intro h
    have h' : k < 7:= by exact_mod_cast h
    unfold p
    interval_cases k <;> norm_num [law]
  have he9:= mul9 _ _ hd.1 he.2
  have hf9:= mul9 _ _ he.1 hf.2
  have hab: p.a*p.a ≤ 2*p.b:= by
    have h3: 0 < (n:ℝ)-3:= by linarith
    have t: p.a ≤ 2*((k:ℝ)-3)/((n:ℝ)-3):= by
      change ((k:ℝ)-2)/((n:ℝ)-2) ≤ _
      rw [div_le_div_iff₀ h0 h3]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hk') h0.le, hk']
    have t' := mul_le_mul_of_nonneg_left t ha
    change p.a*p.a ≤ 2*(p.a*((k:ℝ)-3)/((n:ℝ)-3))
    exact t'.trans_eq (by ring)
  refine ⟨ha,ha9,hb.1,by rw [sq]; exact hb.2,mul9 _ _ ha hb.2,mul9 _ _ hb.1 le_rfl,
    hc.1,hc.2,mul9 _ _ hb.1 hc.2,hd.1,mul9 _ _ hc.1 hd.2,he.1,he9,hf.1,hf9,?_⟩
  change p.f ≤ p.b*p.b
  nlinarith only [hf9,he9,hf.1,hd.2,mul_le_mul_of_nonneg_left hc.2 ha,
    mul_le_mul_of_nonneg_right hab hb.1]
end MOnine
end
noncomputable section
namespace MOnine
lemma weighted_four (A B C Z W D Q x y z w: ℝ)
    (hZ: 0 ≤ Z) (hW: 0 ≤ W) (hD: 0 ≤ D) (hQ: 0 ≤ Q)
    (ha: 0 ≤ 13/18*A-Z-W/2) (hb: 0 ≤ B/4-D)
    (hc: 0 ≤ C-13/18*Z-D/4-Q/2) (hd: 0 ≤ C/2-13/18*W-Q) :
    0 ≤ A*x*x+B*y*y+C*z*z+C*w*w+2*Z*x*z+2*W*x*w-2*D*y*z-2*Q*z*w:= by
  linarith only [
    mul_nonneg ha (sq_nonneg x), mul_nonneg hb (sq_nonneg y),
    mul_nonneg hc (sq_nonneg z), mul_nonneg hd (sq_nonneg w),
    mul_nonneg hZ (sq_nonneg (x+13/18*z)), mul_nonneg hW (sq_nonneg (x/2+13/18*w)),
    mul_nonneg hD (sq_nonneg (y-z/4)), mul_nonneg hQ (sq_nonneg (z/2-w))]
lemma valid_b2 {p: Params}
    (ha: 0 ≤ p.a) (ha9: 9*p.a ≤ 1) (hb: 0 ≤ p.b) (hba: p.b ≤ p.a^2)
    (hc: 0 ≤ p.c) (hca: p.c ≤ p.a*p.b) (hd: 0 ≤ p.d) (hdc: 9*p.d ≤ p.c)
    (he: 0 ≤ p.e) (hed: 9*p.e ≤ p.d) (hf: 0 ≤ p.f) (hfe: 9*p.f ≤ p.e) :
    Positive (b2 p):= by
  have hab: 9*p.a*p.b ≤ p.b:= by
    simpa using mul_le_mul_of_nonneg_right ha9 hb
  have hc9: 9*p.c ≤ p.b:= by linarith only [hab,hca]
  have hb9: 9*p.b ≤ p.a:= by linarith only [hba,mul_le_mul_of_nonneg_right ha9 ha]
  have base: 0 ≤ 13*p.a-123*p.b+54*p.a*p.b:= by
    linarith only [mul_nonneg (sub_nonneg.mpr hb9) (sub_nonneg.mpr ha9),hba,hb9]
  let C:= 6*(p.b-2*p.a*p.b-3*p.d+6*p.e-2*p.f)
  let Z:= 6*(p.b-3*p.c+3*p.d-p.a*p.b)
  let W:= 3*(p.b-5*p.c+6*p.d-2*p.a*p.b)
  let D:= 12*(p.c-p.d)
  let Q:= -(6*(-4*p.d+6*p.e-2*p.f))
  have hZ: 0 ≤ Z:= by unfold Z; linarith only [hb,hc9,hd,hab]
  have hW: 0 ≤ W:= by unfold W; linarith only [hb,hc9,hd,hab]
  have hD: 0 ≤ D:= by unfold D; linarith only [hd,hdc]
  have hQ: 0 ≤ Q:= by unfold Q; linarith only [hd,hed,hf]
  intro s
  have h:= weighted_four (3*(p.a-6*p.b+5*p.c)) (6*(p.b-p.c)) C Z W D Q
    (s 0) (s 1) (s 2) (s 3) hZ hW hD hQ
    (by unfold Z W; linarith only [base,hc,hdc])
    (by unfold D; linarith only [hc9,hd])
    (by unfold C Z D Q; linarith only [hb,hab,hc,hdc,he,hfe])
    (by unfold C W Q; linarith only [hb,hab,hc,hdc,he,hfe])
  simp [b2,Fin.sum_univ_succ]
  unfold C Z W D Q at h
  linarith only [h]
end MOnine
end
noncomputable section
namespace MOnine.Bridge3
def bA (x y: ℝ): ℝ:=
  -x^2 - 8*x*y + 17*x + y^2 - 3*y + 2
def bB (x y: ℝ): ℝ:=
  -6*x^4*y + 21*x^3*y^2 - 45*x^3*y - 14*x^2*y^3 + 140*x^2*y - 2*x*y^4 + 68*x*y^3 - 265*x*y^2 + 199*x*y - 120*x + y^5 - 12*y^4 + 17*y^3 + 90*y^2 - 168*y + 120
def bZ (x y: ℝ): ℝ:=
  4*x^2 - 7*x*y + 9*x + y^2 + 2*y - 7
def bP (x y: ℝ): ℝ:=
  6*x^6*y^2 - 18*x^6*y - 37*x^5*y^3 + 438*x^5*y^2 - 1109*x^5*y + 64*x^4*y^4 - 1089*x^4*y^3 + 3950*x^4*y^2 - 3009*x^4*y - 93*x^3*y^5 + 1673*x^3*y^4 - 8056*x^3*y^3 + 13825*x^3*y^2 - 8153*x^3*y - 360*x^3 + 57*x^2*y^6 - 991*x^2*y^5 + 5167*x^2*y^4 - 10592*x^2*y^3 + 9356*x^2*y^2 - 6453*x^2*y + 6480*x^2 - 14*x*y^7 + 237*x*y^6 - 1270*x*y^5 + 2570*x*y^4 - 874*x*y^3 - 3935*x*y^2 + 7054*x*y - 5400*x + y^8 - 18*y^7 + 100*y^6 - 150*y^5 - 449*y^4 + 2016*y^3 - 3108*y^2 + 2328*y - 720
set_option maxHeartbeats 900000 in
lemma bA_pos (x y: ℝ) (hx: 2 ≤ x) (hy: 9*x+3 ≤ y) :
    0 < bA x y:= by
  let t:= x-2
  let u:= y-(9*x+3)
  have ht: 0 ≤ t:= by unfold t; linarith
  have hu: 0 ≤ u:= by unfold u; linarith
  have e: bA (t+2) (9*t+21+u) = t*(8*t + 10*u + 52) + u*(u + 23) + 74:= by
    unfold bA
    ring
  have ex: t+2=x:= by unfold t; ring
  have ey: 9*t+21+u=y:= by unfold t u; ring
  rw [ex,ey] at e
  rw [e]
  positivity
set_option maxHeartbeats 900000 in
lemma bP_pos (x y: ℝ) (hx: 2 ≤ x) (hy: 9*x+3 ≤ y) :
    0 < bP x y:= by
  let t:= x-2
  let u:= y-(9*x+3)
  have ht: 0 ≤ t:= by unfold t; linarith
  have hu: 0 ≤ u:= by unfold u; linarith
  have e: bP (t+2) (9*t+21+u) = t*(t*(t*(t*(t*(t*(t*(1279152*t + 3504168*u + 22537440) + u*(2481738*u + 53066844) + 168438672) + u*(u*(849851*u + 31993071) + 339725734) + 697411992) + u*(u*(u*(167194*u + 9083297) + 170141837) + 1191619240) + 1744558356) + u*(u*(u*(u*(19995*u + 1423240) + 38508298) + 477668453) + 2471580566) + 2681308680) + u*(u*(u*(u*(u*(1443*u + 127133) + 4508941) + 80919602) + 746274779) + 3027381392) + 2439056148) + u*(u*(u*(u*(u*(u*(58*u + 6093) + 267538) + 6298577) + 84240808) + 614657134) + 2023285944) + 1166733288) + u*(u*(u*(u*(u*(u*(u*(u + 122) + 6388) + 186264) + 3271667) + 34731778) + 208240772) + 567262296) + 209215872:= by
    unfold bP
    ring
  have ex: t+2=x:= by unfold t; ring
  have ey: 9*t+21+u=y:= by unfold t u; ring
  rw [ex,ey] at e
  rw [e]
  positivity
set_option maxHeartbeats 700000 in
lemma entry_link (x y a b c d e f: ℝ)
    (hy: 5 < y) (ha: a = x/y) (hb: b=a*(x-1)/(y-1))
    (hc: c=b*(x-2)/(y-2)) (hd: d=c*(x-3)/(y-3))
    (he: e=d*(x-4)/(y-4)) (hf: f=e*(x-5)/(y-5)) :
    (1-9*a+7*b+c)*(y*(y-1)*(y-2)) = (y-x)*bA x y ∧
    (a*b+a-3*b-13*c+35*d-27*e+6*f)*(y*(y-1)*(y-2)*y*(y-3)*(y-4)*(y-5)) =
      x*(y-x)*bB x y ∧
    (2*(a-8*b+11*c-4*d))*(y*(y-1)*(y-2)*(y-3)) = 2*x*(y-x)*bZ x y:= by
  have h0: 0 < y:= by linarith
  have h1: 0 < y-1:= by linarith
  have h2: 0 < y-2:= by linarith
  have h3: 0 < y-3:= by linarith
  have h4: 0 < y-4:= by linarith
  have h5: 0 < y-5:= by linarith
  subst f e d c b a
  refine ⟨?_,?_,?_⟩
  · unfold bA
    field_simp
    ring
  · unfold bB
    field_simp
    ring
  · unfold bZ
    field_simp
    ring
set_option maxHeartbeats 1000000 in
lemma determinant_link (x y A B Z: ℝ) (hx: 2 ≤ x) (hy: 9*x+3 ≤ y)
    (hA: A*(y*(y-1)*(y-2)) = (y-x)*bA x y)
    (hB: B*(y*(y-1)*(y-2)*y*(y-3)*(y-4)*(y-5)) = x*(y-x)*bB x y)
    (hZ: Z*(y*(y-1)*(y-2)*(y-3)) = 2*x*(y-x)*bZ x y) :
    0 < A ∧ 0 < A*B-Z^2:= by
  let DA:= y*(y-1)*(y-2)
  let DB:= DA*y*(y-3)*(y-4)*(y-5)
  have hy0: 0 < y:= by linarith
  have hy1: 0 < y-1:= by linarith
  have hy2: 0 < y-2:= by linarith
  have hy3: 0 < y-3:= by linarith
  have hy4: 0 < y-4:= by linarith
  have hy5: 0 < y-5:= by linarith
  have hx0: 0 < x:= by linarith
  have hxy: 0 < y-x:= by linarith
  have da: 0 < DA:= by unfold DA; positivity
  have db: 0 < DB:= by unfold DB; positivity
  have hp: A*DA > 0:= by
    rw [show A*DA = _ from hA]
    exact mul_pos hxy (bA_pos x y hx hy)
  refine ⟨pos_of_mul_pos_left hp da.le,?_⟩
  have hi: (A*B-Z^2)*(DA*DB*(y-3)) = x*(y-x)^2*bP x y:= by
    calc
      _ = (A*DA)*(B*DB)*(y-3) - (Z*(DA*(y-3)))^2*y*(y-4)*(y-5):= by
        unfold DB
        ring
      _ = _:= by
        unfold DB DA
        rw [hA,hB,hZ]
        unfold bA bB bZ bP
        ring
  apply pos_of_mul_pos_left _ (show 0 ≤ DA*DB*(y-3) by positivity)
  rw [hi]
  exact mul_pos (by positivity) (bP_pos x y hx hy)
lemma form_pos (A B Z u v: ℝ) (ha: 0 < A) (hd: 0 < A*B-Z^2) :
    0 ≤ 2*A*u*u + 2*Z*u*v + (2*Z*v*u+2*B*v*v):= by
  apply nonneg_of_mul_nonneg_left _ ha
  nlinarith only [sq_nonneg (A*u+Z*v), mul_nonneg hd.le (sq_nonneg v)]
end MOnine.Bridge3
open MOnine.Bridge3 in
lemma MOnine.valid_b3 {n k: ℕ} (hk: 4 ≤ k) (hn: 9*k ≤ n+13) :
    Positive (b3 (law n k)):= by
  let x:= (k:ℝ)-2
  let y:= (n:ℝ)-2
  have hk' : (4:ℝ) ≤ k:= by exact_mod_cast hk
  have hn' : 9*(k:ℝ) ≤ n+13:= by exact_mod_cast hn
  have hx: 2 ≤ x:= by unfold x; linarith
  have hy: 9*x+3 ≤ y:= by unfold x y; linarith
  let p:= law n k
  have hl:= entry_link x y p.a p.b p.c p.d p.e p.f (by linarith) rfl
    (by unfold x y p law; dsimp; ring) (by unfold x y p law; dsimp; ring)
    (by unfold x y p law; dsimp; ring) (by unfold x y p law; dsimp; ring)
    (by unfold x y p law; dsimp; ring)
  obtain ⟨ha,hd⟩ := determinant_link x y _ _ _ hx hy hl.1 hl.2.1 hl.2.2
  intro z
  have h:= form_pos _ _ _ (z 0) (z 1) ha hd
  change 0 ≤ ∑ i, ∑ j, b3 p i j * z i * z j
  simp [b3, Fin.sum_univ_succ]
  linarith only [h]
end
open Finset
noncomputable section
namespace MOnine
variable {p: Params}
lemma Small.valid_b0 (h: Small p): Positive (b0 p):= by
  intro z
  have a: 0 ≤ p.a*p.a-p.b:= by linarith only [h.hba]
  have b: 0 ≤ p.b*p.b-p.f:= sub_nonneg.mpr h.hfb
  simp [b0,Fin.sum_univ_succ]
  linarith only [mul_nonneg a (sq_nonneg (z 0)),mul_nonneg b (sq_nonneg (z 1))]
lemma Small.valid_b1 (h: Small p): Positive (b1 p):= by
  intro z
  have h1: 0 ≤ p.b-p.c:= by linarith only [h.hc9,h.hc]
  have h2: 0 ≤ p.a*p.b-p.d:= by linarith only [h.hca,h.hd9,h.hd]
  have h3: 0 ≤ (p.b-p.c)-2*(p.a*p.b-p.d):= by
    linarith only [h.hb,h.hc9,h.hab9,h.hd]
  have h4: 0 ≤ p.d-3*p.e+2*p.f:= by linarith only [h.he9,h.he,h.hf]
  simp [b1,Fin.sum_univ_succ]
  linarith only [mul_nonneg h1 (sq_nonneg (z 1)),
    mul_nonneg h2 (sq_nonneg (2*z 0+z 1+z 2)),
    mul_nonneg h3 (sq_nonneg (2*z 0+z 1)),
    mul_nonneg h4 (sq_nonneg (z 2))]
lemma Small.valid_a3 (h: Small p): Positive (a3 p):= by
  intro z
  let Q:= 2*p.a + 5*p.b - 11*p.c + 4*p.d
  have h1: 0 ≤ Q:= by
    unfold Q
    linarith only [h.ha,h.hb,h.hc9,h.hd]
  have h2: 0 ≤ 2*(1-3*p.a+4*p.b-2*p.c)-3*Q:= by
    unfold Q
    linarith only [h.ha9,h.hb9,h.hb,h.hc,h.hd9]
  have h3: 0 ≤ 6*(4*p.a*p.b+p.a-3*p.b+2*p.c-4*p.d)-Q:= by
    unfold Q
    linarith only [h.hb9,h.hb,h.hca,h.hc,h.hd9]
  simp [a3,Fin.sum_univ_succ]
  unfold Q at h1 h2 h3
  linarith only [mul_nonneg h1 (sq_nonneg (3*z 0-z 1)),
    mul_nonneg h2 (sq_nonneg (z 0)),mul_nonneg h3 (sq_nonneg (z 1))]
lemma law_valid {n k: ℕ} (hk: 4 ≤ k) (hn: 9*k ≤ n+13): Valid (law n k):= by
  have h:= law_small hk hn
  refine ⟨h.valid_b0, h.valid_b1, valid_b2 h.ha h.ha9 h.hb h.hba h.hc h.hca
    h.hd h.hd9 h.he h.he9 h.hf h.hf9, ?_, valid_b3 hk hn, h.valid_a3, ?_, ?_⟩
  · unfold a2
    linarith only [h.hb,h.hb9,h.hc]
  · unfold b4
    linarith only [h.ha9,h.hb9,h.hc9,h.hd9,h.he9,h.hf9,h.hca,h.hc,h.he]
  · unfold a4
    linarith only [h.ha9,h.hab9,h.hc9,h.hb,h.hd]
theorem bound (n k: ℕ) (hk: 4 ≤ k) (hn: 9*k ≤ n+13)
    {ι: Type} [DecidableEq ι] (s: Finset (Finset ι))
    (hs: ∀ e ∈ s, e.card = 2) (w: Finset ι → ℝ) :
    0 ≤ obj (law n k) s w:=
  valid_obj s w hs (law_valid hk hn)
end MOnine
end
open Finset OMA.S_mo_506044
noncomputable section
namespace MOnine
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
lemma count_law (hn: 8 ≤ n) (hk: 2 ≤ k) (r: ℕ) (hr: 2 ≤ r) (ht: r ≤ 8) :
    extCount n k r = ((n-2).choose (k-2): ℝ) * prob (law n k) r:= by
  have h2: extCount n k 2 = ((n-2).choose (k-2): ℝ):= if_pos hk
  have h3:= count_succ (k:=k) 2 (show 2 < n by omega)
  have h4:= count_succ (k:=k) 3 (show 3 < n by omega)
  have h5:= count_succ (k:=k) 4 (show 4 < n by omega)
  have h6:= count_succ (k:=k) 5 (show 5 < n by omega)
  have h7:= count_succ (k:=k) 6 (show 6 < n by omega)
  have h8:= count_succ (k:=k) 7 (show 7 < n by omega)
  norm_num at h3 h4 h5 h6 h7 h8
  interval_cases r <;> simp only [h8,h7,h6,h5,h4,h3,h2,prob,law] <;> ring
lemma extend_score (hn: 8 ≤ n) (hk: 2 ≤ k) (D: Finset (Fin n))
    (h: 2 ≤ D.card) (h' : D.card ≤ 8) (c: ℝ) :
    (∑ W ∈ (univ: Finset (Fin n)).powersetCard k, if D ⊆ W then c else 0) =
      ((n-2).choose (k-2):ℝ) * (prob (law n k) D.card * c):= by
  rw [← mul_assoc, ← count_law hn hk _ h h', ← sum_filter, sum_const, nsmul_eq_mul]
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
end MOnine
end
open Finset OMA.S_mo_506044
noncomputable section
namespace MOnine
variable {n k: ℕ}
theorem sum_two (hn: 8 ≤ n) (hk: 2 ≤ k) (w: Finset (Fin n) → ℝ) :
    moment k 2 w = ((n-2).choose (k-2): ℝ) *
      ∑ A ∈ (univ: Finset (Fin n)).powersetCard 2,
      ∑ B ∈ (univ: Finset (Fin n)).powersetCard 2, prob (law n k) (A ∪ B).card * w A * w B:= by
  unfold moment
  simp_rw [sq_block]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun A ha => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun B hb => ?_
  have h1: 2 ≤ (A ∪ B).card:= (mem_powersetCard.mp ha).2.symm.le.trans (card_le_card subset_union_left)
  have h2:= card_union_le A B
  rw [(mem_powersetCard.mp ha).2, (mem_powersetCard.mp hb).2] at h2
  rw [extend_score hn hk _ h1 (by omega), mul_assoc (prob _ _)]
theorem sum_four (hn: 8 ≤ n) (hk: 2 ≤ k) (w: Finset (Fin n) → ℝ) :
    moment k 4 w = ((n-2).choose (k-2): ℝ) *
      ∑ A ∈ (univ: Finset (Fin n)).powersetCard 2,
      ∑ B ∈ (univ: Finset (Fin n)).powersetCard 2,
      ∑ C ∈ (univ: Finset (Fin n)).powersetCard 2,
      ∑ D ∈ (univ: Finset (Fin n)).powersetCard 2,
        prob (law n k) (A ∪ B ∪ C ∪ D).card * w A * w B * w C * w D:= by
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
  rw [extend_score hn hk _ h1 (by omega)]
  simp only [mul_assoc]
theorem connect (hn: 8 ≤ n) (hk: 2 ≤ k) (w: Finset (Fin n) → ℝ)
    (h: 0 ≤ obj (law n k) ((univ: Finset (Fin n)).powersetCard 2) w) :
    ((n-2).choose (k-2): ℝ) * moment k 4 w ≤ (moment k 2 w)^2:= by
  rw [sum_two hn hk,sum_four hn hk,mul_pow,← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp h) (sq_nonneg _)
end MOnine
end
namespace MOnine
open Finset OMA.S_mo_506044
theorem single_all {n k: ℕ} (hk: 4 ≤ k) (hn: 9*k ≤ n+13)
    (w: Finset (Fin n) → ℝ) :
    ((n-2).choose (k-2): ℝ) * moment k 4 w ≤ (moment k 2 w)^2:=
  connect (by omega) (by omega) w
    (bound n k hk hn _ (fun e he => (mem_powersetCard.mp he).2) w)
end MOnine
noncomputable section
namespace SharpSix
open Finset OMA.S_mo_506044
lemma sparse_pair (n k: ℕ) (hk: 4 ≤ k) (hn: 9*k ≤ n+13) :
    ∃ E: Finset (Fin n), E.card = 2 ∧ Optimal k (twoClass E 0 0):= by
  obtain ⟨E,_,hE⟩ := exists_subset_card_eq (s:= (univ: Finset (Fin n))) (n:= 2)
    (by simpa using (show 2 ≤ n by omega))
  obtain ⟨he,her⟩ := normalized_pair E hE (show 2 ≤ k by omega) (by omega)
  have hpos: 0 < ((n-2).choose (k-2): ℝ):= by
    exact_mod_cast Nat.choose_pos (show k-2 ≤ n-2 by omega)
  refine ⟨E,hE,hit _ he her ?_⟩
  intro z
  rw [one_div,inv_mul_eq_div,le_div_iff₀ hpos,mul_comm]
  exact MOnine.single_all hk hn z
end SharpSix
end
end
end

open OMA.S_mo_506044
theorem OMA.solution : OMA.R_mo_506044_R3_H1_R2_H2_R1.H1 := by
  intro n k hk sep
  rcases le_or_gt (9*k) (n+13) with far|band
  · obtain ⟨E,hE,best⟩ := SharpSix.sparse_pair n k hk far
    exact ⟨E,0,0,Or.inl ⟨hE,rfl,rfl⟩,best⟩
  obtain ⟨E,A,a,b,L,hE,hA,hp,ratio,edge,triangle⟩ :=
    SharpSix.sharp_strip n k hk (by omega) band sep
  rcases le_or_gt L 1 with lo|hi
  · exact ⟨E,0,0,Or.inl ⟨hE,rfl,rfl⟩,edge lo⟩
  refine ⟨A,a,b,Or.inr ⟨hA,band,?_⟩,triangle hi.le⟩
  have hN : 0 < ((n-2).choose (k-2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show k-2 ≤ n-2 by omega)
  have gap : 1 / ((n-2).choose (k-2) : ℝ) <
      moment k 4 (twoClass A a b) / moment k 2 (twoClass A a b)^2 := by
    rw [ratio]
    exact div_lt_div_of_pos_right hi hN
  have h := (div_lt_div_iff₀ hN (sq_pos_of_pos hp)).mp gap
  rw [one_mul,mul_comm (moment k 4 (twoClass A a b))] at h
  exact h
