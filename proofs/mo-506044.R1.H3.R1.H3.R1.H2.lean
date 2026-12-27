import OMAReductions.R_mo_506044_R1_H3_R1_H3_R1
import Mathlib

/-!
# From two mixed moment tests to complementary optimizers

Brendan McKay's question, https://mathoverflow.net/questions/506044
Formalized by @SantaDemolisher. The stationary step is from @snowmanonice.
We use @holoiii's imported compactness theorem from R1, adapting its
pair-score map to normalized expectations. The pair-class counting lemma
profile_score below is from @samuelmichelich in R4 (Git object
70aa874d428fdd5d55f57188f48f536db644abf8), with two finishing tactics
removed. The reflection argument is inspired by R4 and by @Jianxiang21's
edge avoidance construction in PR 226137.

Two endpoint tests force a gap in the energy of each deletion direction.
For low energies a swap variation then shows that the maximizing score
is constant as soon as the intersection with the high set is fixed.
The energy budget leaves at most eleven vertices there. The small test
compares only these scores with a univariate quadratic. Positivity at
two different arguments supplies normalized optimizers on both slices.
-/

namespace SliceGap
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] {k : ℕ}

/-- Values are unchanged by exchanging any two inactive sites. -/
def Exchangeable (k : ℕ) (I : Finset V) (F : Finset V → ℝ) : Prop :=
  ∀ x y, x ∉ I → y ∉ I → ∀ W : Finset V, W.card = k →
    x ∈ W → y ∉ W → F W = F (insert y (W.erase x))

theorem Exchangeable.agree {I : Finset V} {F : Finset V → ℝ}
    (h : Exchangeable k I F) {A B : Finset V} (ha : A.card = k) (hb : B.card = k)
    (same : ∀ i ∈ I, i ∈ A ↔ i ∈ B) : F A = F B := by
  suffices aux : ∀ n : ℕ, ∀ W : Finset V, (W \ B).card = n → W.card = k →
      (∀ i ∈ I, i ∈ W ↔ i ∈ B) → F W = F B from aux _ A rfl ha same
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W hw hwk tag
    by_cases eq : W = B
    · rw [eq]
    obtain ⟨x,hx⟩ := sdiff_nonempty.mpr
      (show ¬ W ⊆ B from fun s => eq (eq_of_subset_of_card_le s (by omega)))
    obtain ⟨y,hy⟩ := sdiff_nonempty.mpr
      (show ¬ B ⊆ W from fun s => eq (eq_of_subset_of_card_le s (by omega)).symm)
    obtain ⟨xW,xB⟩ := mem_sdiff.mp hx
    obtain ⟨yB,yW⟩ := mem_sdiff.mp hy
    have xi : x ∉ I := fun u => xB ((tag x u).mp xW)
    have yi : y ∉ I := fun u => yW ((tag y u).mpr yB)
    rw [h x y xi yi W hwk xW yW]
    let U := insert y (W.erase x)
    have sub : U \ B ⊂ W \ B := by
      refine ⟨?_,fun a => ?_⟩
      · intro j hj
        obtain ⟨h1,h2⟩ := mem_sdiff.mp hj
        rcases mem_insert.mp h1 with rfl | h1
        · exact (h2 yB).elim
        · exact mem_sdiff.mpr ⟨(mem_erase.mp h1).2,h2⟩
      · rcases mem_insert.mp (mem_sdiff.mp (a hx)).1 with h1 | h1
        · exact xB (h1.symm ▸ yB)
        · exact (mem_erase.mp h1).1 rfl
    have lt : (U \ B).card < n := hw ▸ card_lt_card sub
    apply ih _ lt U rfl
    · have hy' : y ∉ W.erase x := fun t => yW (mem_erase.mp t).2
      have pos := card_pos.mpr ⟨x,xW⟩
      unfold U
      rw [card_insert_of_notMem hy',card_erase_of_mem xW]
      omega
    · intro z hz
      have hx' : z ≠ x := fun e => xi (e ▸ hz)
      have hy' : z ≠ y := fun e => yi (e ▸ hz)
      simp [U,hx',hy',tag z hz]

def score (weight : Finset V → ℝ) (W : Finset V) : ℝ :=
  ∑ e ∈ W.powersetCard 2, weight e

end
end SliceGap

/-!
Local support argument for McKay's sharp fourth moment problem (MO 506044).
The caller supplies moment positivity at two endpoints and the mixed-core bound.
No integrality, compactness or differentiability hypotheses are imposed on a
maximizer. We derive stationarity on each real line from global optimality.
-/

namespace SliceGap
noncomputable section

/-- A one-dimensional test through an optimum. The full score is G + D.
M is its second moment, A is that of D. G and D are orthogonal.
The fourth moments in order are K, L, X, Y and Z. -/
structure OptLine (C M A K L X Y Z : ℝ) : Prop where
  optimal : ∀ t : ℝ, K + 4*t*L + 6*t^2*X + 4*t^3*Y + t^4*Z ≤ C * (M-A+t^2*A)^2
  attain : K + 4*L + 6*X + 4*Y + Z = C * M^2

variable {C M A K L X Y Z : ℝ}

theorem OptLine.stationary (H : OptLine C M A K L X Y Z) :
    L + 3*X + 3*Y + Z = C*M*A := by
  let f (t : ℝ) := K + 4*t*L + 6*t^2*X + 4*t^3*Y + t^4*Z - C * (M-A+t^2*A)^2
  have mx : IsLocalMax f 1 := by
    have atOne : f 1 = 0 := by
      unfold f
      linear_combination H.attain
    exact Filter.Eventually.of_forall fun t => by
      rw [atOne]
      exact sub_nonpos.mpr (H.optimal t)
  have u := hasDerivAt_id' (1 : ℝ)
  have v0 := hasDerivAt_const (1 : ℝ) K
  have v1 := (u.const_mul 4).mul_const L
  have v2 := ((u.pow 2).const_mul 6).mul_const X
  have v3 := ((u.pow 3).const_mul 4).mul_const Y
  have v4 := (u.pow 4).mul_const Z
  have e := (hasDerivAt_const (1 : ℝ) (M-A)).add ((u.pow 2).mul_const A)
  have h := mx.hasDerivAt_eq_zero (((((v0.add v1).add v2).add v3).add v4).sub
    ((e.pow 2).const_mul C))
  norm_num at h
  linear_combination h/4

theorem OptLine.deletion (H : OptLine C M A K L X Y Z) :
    C*(M-3*A/2)*A + Z/2 - 3*X - 4*L ≤ 0 := by
  have h0 := H.optimal 0
  linear_combination (3/2)*h0 - (3/2)*H.attain + 2*H.stationary

theorem OptLine.exchange (H : OptLine C M A K 0 X 0 Z) :
    C*A*(M-A) ≤ 3*X := by
  have h0 := H.optimal 0
  linear_combination h0 - H.attain + H.stationary

/-- The cubic can change concavity with the shapes of the two inputs.
Tests only on the two ends suffice for all interior parameters. -/
theorem cubic_pos {a b c l r h : ℝ} (hc : 0 ≤ c)
    (hl : 0 < l) (hlr : l ≤ r) (hrh : r ≤ h)
    (hleft : 0 < l*(a+b*l^2)-c)
    (hright : 0 < h*(a+b*h^2)-c) :
    0 < r*(a+b*r^2)-c := by
  have hr := hl.trans_le hlr
  have hh := hr.trans_le hrh
  rcases le_or_gt 0 b with bh | bh
  · have hbl : 0 < a+b*l^2 :=
      pos_of_mul_pos_right (by linarith : 0 < l*(a+b*l^2)) hl.le
    have hw := mul_nonneg (mul_nonneg hr.le bh)
      (sub_nonneg.mpr (pow_le_pow_left₀ hl.le hlr 2))
    have hz := mul_nonneg (sub_nonneg.mpr hlr) hbl.le
    linarith only [hleft,hw,hz]
  · rcases hlr.eq_or_lt with h | lt
    · exact h ▸ hleft
    have hp := mul_pos (sub_pos.mpr lt) hright
    have hw := mul_nonneg (sub_nonneg.mpr hrh) hleft.le
    have hz := mul_nonneg (mul_nonneg (neg_nonneg.mpr bh.le) (sub_nonneg.mpr hlr))
      (mul_nonneg (sub_nonneg.mpr hrh) (show 0 ≤ h+r+l by linarith))
    apply pos_of_mul_pos_right _ (sub_nonneg.mpr (hlr.trans hrh))
    have hz' := mul_nonneg (sub_nonneg.mpr (hlr.trans hrh)) hz
    linear_combination hp + hw + hz'

end
end SliceGap

namespace SliceGap
noncomputable section

/-- The endpoint certificate multiplied by t. Here B is the common norm
squared after rescaling, and L, X, Z are moments after rescaling.
The absolute value tests both signs of the residual. -/
def test (c B L X Z t : ℝ) : ℝ :=
  t * (c*B^2 - 3*X + (Z - c*B^2)/2 * t^2) - 4*|L|

def EndTests (l h c M A L X Z : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r^2*(M-A) = A →
    0 < test c (M-A) (L/r) (X/r^2) (Z/r^4) l ∧
    0 < test c (M-A) (L/r) (X/r^2) (Z/r^4) h

/-- The test for a given shape, at its own energy ratio. -/
theorem scaled_identity {M A L X Z r c : ℝ} (hr : 0 < r)
    (hrA : r^2*(M-A) = A) :
    r * test c (M-A) (L/r) (X/r^2) (Z/r^4) r =
      c*(M-3*A/2)*A + Z/2 - 3*X - 4*|L| := by
  unfold test
  rw [abs_div, abs_of_pos hr]
  have h1 : r^2 * (M-A)^2 = A * (M-A) := by rw [sq (M-A), ← mul_assoc, hrA]
  have h2 : r^4 * (M-A)^2 = A^2 := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, ← mul_pow, hrA]
  calc
    _ = c*(r^2*(M-A)^2) - c*(r^4*(M-A)^2)/2 + Z/2 - 3*X - 4*|L| := by
      field_simp
      ring
    _ = _ := by rw [h1,h2]; ring

theorem dichotomy {l c C M A K L X Y Z : ℝ}
    (H : OptLine C M A K L X Y Z) (hM : 0 < M)
    (hc : c ≤ C) (hl : 0 < l)
    (tests : EndTests l (47/100) c M A L X Z) :
    A ≤ l^2*M ∨ 9/50*M < A := by
  by_contra! hb
  obtain ⟨small,large⟩ := hb
  have hA := (show 0 < l^2*M by positivity).trans small
  have hB : 0 < M-A := by linarith
  let r := Real.sqrt (A/(M-A))
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hA hB)
  have hrA : r ^ 2 * (M-A) = A := by
    rw [show r ^ 2 = A/(M-A) from Real.sq_sqrt (by positivity)]
    exact div_mul_cancel₀ _ hB.ne'
  have hlow : l ≤ r := by
    by_contra! h
    have z := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h hr.le (by decide : 2 ≠ 0)) hB
    nlinarith only [z,hrA,small,mul_pos (sq_pos_of_pos hl) hA]
  have hhigh : r ≤ 47/100 := by
    by_contra! h
    have z := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h (by norm_num) (by decide : 2 ≠ 0)) hB
    nlinarith only [z, hrA, large, hM]
  obtain ⟨p,q⟩ := tests r hr hrA
  have pos : 0 < test c (M-A) (L/r) (X/r^2) (Z/r^4) r :=
    cubic_pos (a:=c*(M-A)^2 - 3*(X/r^2)) (b:=(Z/r^4 - c*(M-A)^2)/2)
      (c:=4*|L/r|) (by positivity) hl hlow hhigh p q
  have hp := mul_pos hr pos
  rw [scaled_identity hr hrA] at hp
  have hu := mul_nonneg (mul_nonneg (sub_nonneg.mpr hc)
    (show 0 ≤ M - 3*A/2 by linarith)) hA.le
  apply not_lt.mpr H.deletion
  linear_combination hp + hu + 4 * le_abs_self L

/-- The energy penalized by the two deletion projections, evaluated on an
antisymmetric pair. The input mixed inequality is only needed for X > 0. -/
theorem twins {c C M A K X Z ε cost penalty : ℝ}
    (H : OptLine C M A K 0 X 0 Z)
    (hc : 0 < c) (hC : c ≤ C) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (pen : A > 0 → 2*ε*A < penalty)
    (small : penalty ≤ 2*ε*M)
    (bound : cost ≤ (M-A) + 6*(2*ε*M - penalty))
    (mixed : 0 < X → 3*(1+12*ε)*X < c*cost*A) :
    A = 0 := by
  by_contra hn
  have ha : 0 < A := lt_of_le_of_ne hA (Ne.symm hn)
  have d : 2*ε*A < 2*ε*M := (pen ha).trans_le small
  have hab : A < M := by
    by_contra! w
    exact not_le.mpr d (mul_le_mul_of_nonneg_left w (by positivity))
  have hh : 0 < M-A := sub_pos.mpr hab
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC ha.le) hh.le
  have hx : 0 < 3 * X := (mul_pos (mul_pos hc ha) hh).trans_le (hm.trans H.exchange)
  have hx' : 0 < X := by linarith only [hx]
  have hv : cost ≤ (1+12*ε)*(M-A) := by
    linear_combination bound + 6 * (pen ha).le
  have u := mul_le_mul_of_nonneg_left (hm.trans H.exchange) (show 0 ≤ 1+12*ε by positivity)
  have v := mul_le_mul_of_nonneg_left hv (mul_pos hc ha).le
  have neg : (0:ℝ) < 0 := by
    linear_combination mixed hx' + u + v
  exact (lt_irrefl _) neg


end
end SliceGap

namespace SliceGap
noncomputable section
variable {Ω : Type*} (E : (Ω → ℝ) →ₗ[ℝ] ℝ)

def energy (F : Ω → ℝ) := E fun i => F i ^ 2
def quartic (F : Ω → ℝ) := E fun i => F i ^ 4
def cross (G D : Ω → ℝ) := E fun i => G i * D i
def first (G D : Ω → ℝ) := E fun i => G i ^ 3 * D i
def middle (G D : Ω → ℝ) := E fun i => G i ^ 2 * D i ^ 2

theorem expand2 (G D : Ω → ℝ) (t : ℝ) :
    energy E (fun i => G i + t*D i) =
      energy E G + (2*t)*cross E G D + t^2*energy E D := by
  have g : (fun i => (G i + t*D i)^2) =
      (fun i => G i ^ 2) + (2*t) • (fun i => G i * D i) + (t^2) • (fun i => D i ^ 2) := by
    ext
    simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul]
    ring
  simp only [energy,cross,g,map_add,map_smul,smul_eq_mul]

theorem expand4 (G D : Ω → ℝ) (t : ℝ) :
    quartic E (fun i => G i + t*D i) =
      quartic E G + (4*t)*first E G D + (6*t^2)*middle E G D +
      (4*t^3)*first E D G + t^4*quartic E D := by
  have g : (fun i => (G i + t*D i)^4) =
      (fun i => G i ^ 4) + (4*t) • (fun i => G i ^ 3 * D i) +
        (6*t^2) • (fun i => G i ^ 2 * D i ^ 2) +
        (4*t^3) • (fun i => D i ^ 3 * G i) + (t^4) • (fun i => D i ^ 4) := by
    ext
    simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul]
    ring
  simp only [quartic, first, middle, g, map_add,map_smul,smul_eq_mul]

variable {E} {C : ℝ} {F G D : Ω → ℝ}

theorem line_of_max (opt : ∀ t : ℝ,
      quartic E (fun i => G i + t * D i) ≤ C * energy E (fun i => G i + t * D i)^2)
    (best : quartic E F = C * energy E F ^ 2)
    (eq : ∀ i, F i = G i + D i) (orth : cross E G D = 0) :
    OptLine C (energy E F) (energy E D) (quartic E G)
      (first E G D) (middle E G D) (first E D G) (quartic E D) := by
  have one : (fun i => G i + 1*D i) = F := by ext i; simp only [eq,one_mul]
  have size : energy E F = energy E G + energy E D := by
    have h := expand2 E G D 1
    rw [one,orth] at h
    simpa using h
  constructor
  · intro t
    have h := opt t
    rw [expand4,expand2,orth,mul_zero,add_zero] at h
    rwa [size,add_sub_cancel_right]
  · have h := expand4 E G D 1
    rw [one,best] at h
    simpa using h.symm


end
end SliceGap

/-! Pair scores on a uniform slice. Swapping two vertices is an involution on
the slice and its even and odd parts are again pair scores. -/
namespace SliceGap
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {k : ℕ}

def samples (V : Type*) [Fintype V] (k : ℕ) := (univ : Finset V).powersetCard k

def avg (V : Type*) [Fintype V] (k : ℕ) : (Finset V → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ W ∈ samples V k, f W) / (samples V k).card
  map_add' f g := by simp only [Pi.add_apply, sum_add_distrib, add_div]
  map_smul' c f := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ← mul_sum,mul_div_assoc]

omit [DecidableEq V] in
theorem energy_nonneg (k : ℕ) (f : Finset V → ℝ) : 0 ≤ energy (avg V k) f := by
  change 0 ≤ (∑ W ∈ samples V k, (f W)^2) / (samples V k).card
  exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

omit [DecidableEq V] in
theorem vanish {f : Finset V → ℝ} (h : energy (avg V k) f = 0)
    (W : Finset V) (hw : W.card = k) : f W = 0 := by
  have m : W ∈ samples V k := mem_powersetCard.mpr ⟨subset_univ _,hw⟩
  have hc : 0 < ((samples V k).card : ℝ) := by exact_mod_cast card_pos.mpr ⟨W,m⟩
  change (∑ U ∈ samples V k, (f U)^2) / (samples V k).card = 0 at h
  have h0 := (div_eq_zero_iff.mp h).resolve_right hc.ne'
  have h2 : (f W)^2 ≤ ∑ U ∈ samples V k, (f U)^2 :=
    single_le_sum (f:=fun U => (f U)^2) (fun _ _ => sq_nonneg _) m
  have : (f W)^2 = 0 := le_antisymm (h2.trans_eq h0) (sq_nonneg _)
  exact sq_eq_zero_iff.mp this

omit [DecidableEq V] in
theorem avg_permute (g : V ≃ V) (f : Finset V → ℝ) :
    avg V k (fun W => f (W.map g.toEmbedding)) = avg V k f := by
  suffices hh : (∑ W ∈ samples V k, f (W.map g.toEmbedding)) =
      ∑ W ∈ samples V k, f W by exact congrArg (· / ((samples V k).card : ℝ)) hh
  have h := congrArg (fun T : Finset (Finset V) => ∑ W ∈ T, f W)
      (powersetCard_map g.toEmbedding k (univ : Finset V))
  simpa only [samples,map_univ_equiv,sum_map] using! h.symm

def flip (i j : V) (W : Finset V) := W.map (Equiv.swap i j).toEmbedding

omit [Fintype V] in
theorem flip_flip (i j : V) (W : Finset V) : flip i j (flip i j W) = W := by
  ext a
  simp [flip,mem_map_equiv]

omit [Fintype V] in
theorem flip_out {i j : V} {W : Finset V} (hi : i ∈ W) (hj : j ∉ W) :
    flip i j W = insert j (W.erase i) := by
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  ext z
  by_cases hx : z = i
  · subst z
    simp [flip,mem_map_equiv,hij,hj]
  by_cases hy : z = j
  · subst z
    simp [flip,mem_map_equiv,hi]
  simp [flip,mem_map_equiv,hx,hy,Equiv.swap_apply_of_ne_of_ne hx hy]

omit [Fintype V] in
theorem flip_score (i j : V) (w : Finset V → ℝ) (W : Finset V) :
    score (fun e => w (flip i j e)) W = score w (flip i j W) := by
  unfold score flip
  rw [powersetCard_map,sum_map]
  rfl

omit [Fintype V] [DecidableEq V] in
theorem score_combo (a b : ℝ) (w z : Finset V → ℝ) (W : Finset V) :
    score (fun e => a*w e + b*z e) W = a*score w W + b*score z W := by
  simp only [score,sum_add_distrib,mul_sum]

def evenPart (F : Finset V → ℝ) (i j : V) (W : Finset V) :=
  (F W + F (flip i j W))/2

def oddPart (F : Finset V → ℝ) (i j : V) (W : Finset V) :=
  (F W - F (flip i j W))/2

omit [Fintype V] in
theorem parts (F : Finset V → ℝ) (i j : V) (W : Finset V) :
    F W = evenPart F i j W + oddPart F i j W := by
  unfold evenPart oddPart; ring

theorem odd_zero {f : Finset V → ℝ} {i j : V} (k : ℕ)
    (hf : ∀ W, f (flip i j W) = -f W) : avg V k f = 0 := by
  have h := avg_permute (k:=k) (Equiv.swap i j) f
  have he : (fun W => f (W.map (Equiv.swap i j).toEmbedding)) = -f := funext hf
  rw [he,map_neg] at h
  linarith

theorem exchange_line {w : Finset V → ℝ} {C : ℝ}
    (opt : ∀ z, quartic (avg V k) (score z) ≤ C * energy (avg V k) (score z)^2)
    (best : quartic (avg V k) (score w) = C * energy (avg V k) (score w)^2)
    (i j : V) :
    let G := evenPart (score w) i j
    let D := oddPart (score w) i j
    let E := avg V k
    OptLine C (energy E (score w)) (energy E D) (quartic E G) 0
      (middle E G D) 0 (quartic E D) := by
  intro G D E
  have even (W) : G (flip i j W) = G W := by
    simp only [G,evenPart,flip_flip,add_comm]
  have odd (W) : D (flip i j W) = -D W := by
    simp only [D,oddPart,flip_flip]
    ring
  have orth : cross E G D = 0 := by
    apply odd_zero (i:=i) (j:=j)
    intro W
    rw [even,odd]; ring
  have fst : first E G D = 0 := by
    apply odd_zero (i:=i) (j:=j)
    intro W
    rw [even,odd]; ring
  have snd : first E D G = 0 := by
    apply odd_zero (i:=i) (j:=j)
    intro W
    rw [even,odd]; ring
  have line (t : ℝ) :
      quartic E (fun W => G W + t*D W) ≤ C * energy E (fun W => G W + t*D W)^2 := by
    let z (e : Finset V) := w (flip i j e)
    have eq : (fun W => G W + t*D W) = score (fun e => ((1+t)/2)*w e + ((1-t)/2)*z e) := by
      ext W
      rw [score_combo]
      simp only [z,flip_score,G,D,evenPart,oddPart]
      ring
    rw [eq]
    exact opt _
  have L := line_of_max line best (parts (score w) i j) orth
  rw [fst,snd] at L
  exact L


end
end SliceGap

/-!
Conditional support theorem on actual k-subsets. The open inputs are exactly
a family of deletion directions, its incidence budget, the two endpoint
tests for each direction, and the effective mixed inequality for exchanges.
-/
namespace SliceGap
open Finset
noncomputable section
variable {n k : ℕ}
abbrev Weight (n : ℕ) := Finset (Fin n) → ℝ
def impact (k : ℕ) (δ : Fin n → Weight n) (i : Fin n) : ℝ :=
  energy (avg (Fin n) k) (score (δ i))
def active (k : ℕ) (w : Weight n) (δ : Fin n → Weight n) :=
  univ.filter fun i => 9/50 * energy (avg (Fin n) k) (score w) < impact k δ i

structure Maximum (k : ℕ) (w : Weight n) (C : ℝ) : Prop where
  positive : 0 < energy (avg (Fin n) k) (score w)
  opt : ∀ z, quartic (avg (Fin n) k) (score z) ≤ C * energy (avg (Fin n) k) (score z)^2
  best : quartic (avg (Fin n) k) (score w) = C * energy (avg (Fin n) k) (score w)^2

def residual (w d : Weight n) (W : Finset (Fin n)) := score w W - score d W

structure Certificate (k : ℕ) (w : Weight n) (δ : Fin n → Weight n) (c : ℝ) : Prop where
  budget : (∑ i, impact k δ i) ≤
    2*((n:ℝ)-2)/((n:ℝ)-3) * energy (avg (Fin n) k) (score w)
  orth : ∀ i, cross (avg (Fin n) k) (residual w (δ i)) (score (δ i)) = 0
  endpoints : ∀ i,
    let E := avg (Fin n) k
    let G := residual w (δ i)
    let D := score (δ i)
    EndTests (16/n) (47/100) c (energy E (score w)) (energy E D)
      (first E G D) (middle E G D) (quartic E D)
  pair : ∀ i j : Fin n, i ≠ j →
    let E := avg (Fin n) k
    let M := energy E (score w)
    let ε : ℝ := (16/(n:ℝ))^2
    let G := evenPart (score w) i j
    let D := oddPart (score w) i j
    let A := energy E D
    let X := middle E G D
    let s := impact k δ i + impact k δ j
    ∃ cost penalty : ℝ, (0 < A → 2*ε*A < penalty) ∧ penalty ≤ s ∧
      cost ≤ (M-A) + 6*(s-penalty) ∧
      (0 < X → 3*(1+12*ε)*X < c*cost*A)

variable {C c : ℝ} {w : Weight n} {δ : Fin n → Weight n}

theorem few_active (hn : 300 ≤ n) (hm : Maximum k w C)
    (h : Certificate k w δ c) : (active k w δ).card ≤ 11 := by
  let M := energy (avg (Fin n) k) (score w)
  have hp : 0 < M := hm.positive
  have hn' : (300:ℝ) ≤ n := by exact_mod_cast hn
  have hb : 2*((n:ℝ)-2)/((n:ℝ)-3) < 12*(9/50) := by
    apply (div_lt_iff₀ (show 0 < (n:ℝ)-3 by linarith)).mpr
    linarith
  have htotal : (∑ i, impact k δ i) < 12*(9/50)*M :=
    h.budget.trans_lt (mul_lt_mul_of_pos_right hb hp)
  by_contra! large
  have l : (12:ℝ) ≤ (active k w δ).card := by
    exact_mod_cast (show 12 ≤ (active k w δ).card by omega)
  have lo : 12*(9/50)*M ≤ ∑ i ∈ active k w δ, impact k δ i := by
    calc
      _ = 12*(9/50*M) := by ring
      _ ≤ ((active k w δ).card : ℝ) * (9/50*M) :=
        mul_le_mul_of_nonneg_right l (by positivity)
      _ = ∑ _i ∈ active k w δ, (9/50*M) := by simp
      _ ≤ _ := sum_le_sum fun i hi => (mem_filter.mp hi).2.le
  have hu : (∑ i ∈ active k w δ, impact k δ i) ≤ ∑ i, impact k δ i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => energy_nonneg _ _
  exact htotal.not_ge (lo.trans hu)

theorem low (hn : 300 ≤ n) (hm : Maximum k w C) (hc : c ≤ C)
    (h : Certificate k w δ c) (i : Fin n) (hi : i ∉ active k w δ) :
    impact k δ i ≤ (16/(n:ℝ))^2 * energy (avg (Fin n) k) (score w) := by
  let E := avg (Fin n) k
  let G := residual w (δ i)
  let D := score (δ i)
  have opt (t : ℝ) : quartic E (fun W => G W + t*D W) ≤
      C * energy E (fun W => G W + t*D W)^2 := by
    have eq : (fun W => G W + t*D W) =
        score (fun e => 1*w e + (t-1)*δ i e) := by
      ext W
      rw [score_combo]
      unfold G D residual
      ring
    rw [eq]
    exact hm.opt _
  have z := line_of_max opt hm.best (by intro W; unfold G D residual; ring) (h.orth i)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rcases dichotomy z hm.positive hc (by positivity : 0 < 16/(n:ℝ)) (h.endpoints i) with ls|la
  · exact ls
  · exact (hi (mem_filter.mpr ⟨mem_univ i,la⟩)).elim

theorem swap_low (hn : 300 ≤ n) (hm : Maximum k w C) (hp : 0 < c)
    (hc : c ≤ C) (h : Certificate k w δ c) :
    Exchangeable k (active k w δ) (score w) := by
  intro i j hi hj W hw ai aj
  have ne : i ≠ j := fun e => aj (e ▸ ai)
  let E := avg (Fin n) k
  let M := energy E (score w)
  let ε : ℝ := (16/(n:ℝ))^2
  let D := oddPart (score w) i j
  have total : impact k δ i + impact k δ j ≤ 2*ε*M := by
    rw [mul_assoc,two_mul]
    exact add_le_add (low hn hm hc h i hi) (low hn hm hc h j hj)
  obtain ⟨cost,pen,pg,ps,pc,px⟩ := h.pair i j ne
  have goal : energy E D = 0 := by
    apply twins (exchange_line hm.opt hm.best i j) hp hc (sq_nonneg _)
      (energy_nonneg k D) pg (ps.trans total) _ px
    exact pc.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (sub_le_sub total (le_refl pen)) (by norm_num)))
  have hz := vanish goal W hw
  change (score w W - score w (flip i j W))/2 = 0 at hz
  rw [flip_out ai aj] at hz
  linarith

end
end SliceGap

open Finset
namespace McKayReflection

/-- The three pair classes give a quadratic score in the number of vertices of
the slice in the distinguished class. -/
theorem profile_score {v : ℕ} (A W : Finset (Fin v)) (u t z : ℝ) :
    (∑ e ∈ W.powersetCard 2, (if e ⊆ A then u else if Disjoint e A then z else t)) =
      (let s : ℝ := W.card
       let j : ℝ := (W ∩ A).card
       z * s * (s - 1) / 2 + (t - z) * (s - 1) * j +
         (u - 2*t + z) * j * (j - 1) / 2) := by
  classical
  have hin : (W.powersetCard 2).filter (fun e => e ⊆ A) = (W ∩ A).powersetCard 2 := by
    ext e
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨hw, hc⟩, ha⟩
      exact ⟨fun x hx => mem_inter.mpr ⟨hw hx, ha hx⟩, hc⟩
    · rintro ⟨hi, hc⟩
      exact ⟨⟨fun x hx => (mem_inter.mp (hi hx)).1, hc⟩, fun x hx => (mem_inter.mp (hi hx)).2⟩
  have hout : (W.powersetCard 2).filter (fun e => Disjoint e A) = (W \ A).powersetCard 2 := by
    ext e
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨hw, hc⟩, ha⟩
      exact ⟨fun x hx => mem_sdiff.mpr ⟨hw hx, disjoint_left.mp ha hx⟩, hc⟩
    · rintro ⟨hi, hc⟩
      exact ⟨⟨fun x hx => (mem_sdiff.mp (hi hx)).1, hc⟩,
        disjoint_left.mpr (fun _ hx => (mem_sdiff.mp (hi hx)).2)⟩
  have hsplit (e : Finset (Fin v)) (he : e ∈ W.powersetCard 2) :
      (if e ⊆ A then u else if Disjoint e A then z else t) = t + (if e ⊆ A then u - t else 0) +
        (if Disjoint e A then z - t else 0) := by
    by_cases h : e ⊆ A
    · have ne : e.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp he).2]; decide)
      obtain ⟨x, hx⟩ := ne
      have hn : ¬Disjoint e A := fun hd => disjoint_left.mp hd hx (h hx)
      simp [h, hn]
    · by_cases hd : Disjoint e A <;> simp [h, hd]
  have count (P : Finset (Fin v) → Prop) [DecidablePred P] (α : ℝ) :
      (∑ e ∈ W.powersetCard 2, if P e then α else 0) =
        (((W.powersetCard 2).filter P).card : ℝ) * α := by
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul]
  have hs : ((W \ A).card : ℝ) + ((W ∩ A).card : ℝ) = (W.card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_inter W A
  have hd : ((W \ A).card : ℝ) = (W.card : ℝ) - ((W ∩ A).card : ℝ) := by linarith
  rw [Finset.sum_congr rfl hsplit, sum_add_distrib, sum_add_distrib,
    count (fun e => e ⊆ A), count (fun e => Disjoint e A), hin, hout, sum_const]
  simp only [card_powersetCard, nsmul_eq_mul, Nat.cast_choose_two ℝ, hd]
  ring

end McKayReflection

namespace SliceGap
open Finset OMA.S_mo_506044
noncomputable section

def raw (a b c x : ℝ) := a + b*x + c*x*(x-1)

theorem represent {k a b c : ℝ} (hk : 1 < k) (hp : 0 < raw a b c k) :
    ∃ U α β : ℝ, 0 < U ∧ ∀ x : ℝ, raw a b c x =
      U * (β*k*(k-1)/2 + (α-β)*(k-1)*x + (1-2*α+β)*x*(x-1)/2) := by
  let z := 2*a/(k*(k-1))
  let t := z + b/(k-1)
  let u := 2*c + 2*t - z
  have k0 : 0 < k := by linarith
  have k1 : 0 < k-1 := by linarith
  have val : ∀ x : ℝ, raw a b c x =
      z*k*(k-1)/2 + (t-z)*(k-1)*x + (u-2*t+z)*x*(x-1)/2 := by
    intro x
    dsimp [raw,u,t,z]
    field_simp
    ring
  have ku : raw a b c k = u*k*(k-1)/2 := by rw [val]; ring
  have up : 0 < u := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h k0.le) k1.le
    linarith
  refine ⟨u,t/u,z/u,up,?_⟩
  intro x
  rw [val]
  field_simp

end
end SliceGap

open Finset Filter
namespace SliceGap
open OMA.S_mo_506044
noncomputable section
theorem sample_pos {v k : ℕ} (hv : k ≤ v) : 0 < ((samples (Fin v) k).card : ℝ) := by
  simp only [samples,card_powersetCard,card_univ,Fintype.card_fin]
  exact_mod_cast Nat.choose_pos hv

theorem maximum_exists {v k : ℕ} (hk : 2 ≤ k) (hv : k ≤ v) :
    ∃ (w : Weight v) (C : ℝ), Maximum k w C := by
  classical
  let S := ↥((univ : Finset (Finset (Fin v))).filter (fun W => W.card = k))
  let F (a : Finset (Fin v) → ℝ) (W : S) := ∑ e ∈ W.val.powersetCard 2, a e
  let I : (Finset (Fin v) → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := F
      map_add' := by intro a b; ext; simp [F, sum_add_distrib]
      map_smul' := by intro r a; ext; simp [F, Finset.mul_sum] }
  have sets : (univ : Finset (Finset (Fin v))).filter (fun W => W.card = k) =
      (univ : Finset (Fin v)).powersetCard k := by ext; simp
  have moment_eq (p : ℕ) (w : Finset (Fin v) → ℝ) :
      moment k p w = ∑ W : S, (F w W)^p := by
    unfold moment
    rw [← sets]
    exact (Finset.sum_attach _ _).symm
  have range_nonzero : ∃ y ∈ LinearMap.range I, y ≠ 0 := by
    obtain ⟨W, -, hW⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin v))) (n := k)
      (by simpa using hv)
    let X : S := ⟨W, by simp [hW]⟩
    refine ⟨I (fun _ => 1), ⟨_, rfl⟩, ?_⟩
    intro eq
    have he := congrFun eq X
    have hp : 0 < Nat.choose W.card 2 := Nat.choose_pos (hW ▸ hk)
    change (∑ e ∈ W.powersetCard 2, (1:ℝ)) = 0 at he
    simp [Nat.ne_of_gt hp] at he
  obtain ⟨_, ⟨w, rfl⟩, hy, hmax, _⟩ := QuarticVariation.exists_optimizer _ range_nonzero
  have norm : moment k 2 w = 1 := (moment_eq 2 w).trans hy
  have bd (z : Weight v) : moment k 4 z ≤ moment k 4 w * moment k 2 z ^ 2 := by
    rw [moment_eq,moment_eq,moment_eq]
    exact hmax (I z) ⟨_, rfl⟩
  let N : ℝ := (samples (Fin v) k).card
  have hp : 0 < N := sample_pos hv
  refine ⟨w,N * moment k 4 w,?_,?_,?_⟩
  · change 0 < moment k 2 w / N
    rw [norm]
    positivity
  · intro z
    change moment k 4 z / N ≤ N * moment k 4 w * (moment k 2 z / N) ^ 2
    calc
      _ ≤ (moment k 4 w * moment k 2 z ^ 2)/N := div_le_div_of_nonneg_right (bd _) hp.le
      _ = _ := by field_simp
  · change moment k 4 w / N = N * moment k 4 w * (moment k 2 w / N) ^ 2
    rw [norm]
    field_simp

end
end SliceGap

namespace SliceGap
open Finset OMA.S_mo_506044
noncomputable section
variable {n k : ℕ}
def Conclusion (n k : ℕ) :=
  ∃ (A : Finset (Fin n)) (α β : ℝ),
    0 < moment k 2 (twoClass A α β) ∧
    IsLeast (admissible n k)
      (moment k 4 (twoClass A α β) / (moment k 2 (twoClass A α β)) ^ 2)

theorem attained {w : Weight n} {C : ℝ} {A : Finset (Fin n)} {α β U : ℝ}
    (hm : Maximum k w C) (hkv : k ≤ n) (hu : 0 < U)
    (he : 0 < U^2 * moment k 2 (twoClass A α β) / (samples (Fin n) k).card)
    (ht : C * (U^2 * moment k 2 (twoClass A α β) / (samples (Fin n) k).card) ^ 2 ≤
      U^4 * moment k 4 (twoClass A α β) / (samples (Fin n) k).card) :
    Conclusion n k := by
  let N : ℝ := (samples (Fin n) k).card
  have hp : 0 < N := sample_pos hkv
  let z := twoClass A α β
  have m : 0 < moment k 2 z := by
    change 0 < U^2 * moment k 2 z / N at he
    have pos := (div_pos_iff_of_pos_right hp).mp he
    exact pos_of_mul_pos_right pos (sq_nonneg _)
  refine ⟨A,α,β,m,?_,?_⟩
  · change moment k 4 z / (moment k 2 z)^2 ∈ admissible n k
    have lower : C / N ≤ moment k 4 z / (moment k 2 z)^2 := by
      change C * (U^2 * moment k 2 z / N)^2 ≤ U^4 * moment k 4 z / N at ht
      field_simp at ht ⊢
      nlinarith
    intro x
    refine le_trans ?_ (mul_le_mul_of_nonneg_right lower (sq_nonneg _))
    have hy : moment k 4 x / N ≤ C * (moment k 2 x / N)^2 := hm.opt x
    field_simp at hy ⊢
    exact hy
  · intro d hd
    exact (div_le_iff₀ (sq_pos_of_pos m)).mpr (hd z)

end
end SliceGap

namespace SliceGap
open Finset OMA.S_mo_506044
noncomputable section
variable {n k l : ℕ}

theorem inter_split (A W : Finset (Fin n)) :
    (W ∩ A).card + (W ∩ Aᶜ).card = W.card := by
  rw [← card_union_of_disjoint]
  · simp [← inter_union_distrib_left]
  · exact disjoint_left.mpr (fun _ h h' =>
      (mem_compl.mp (mem_inter.mp h').2) (mem_inter.mp h).2)

theorem overlap (A W : Finset (Fin n)) (h : (Wᶜ).card = l) :
    ((W ∩ A).card : ℝ) = A.card - (l : ℝ) + (Wᶜ ∩ Aᶜ).card := by
  have e := inter_split W A
  rw [inter_comm A W,inter_comm A Wᶜ] at e
  have f := inter_split A Wᶜ
  rw [h] at f
  have e' : ((W ∩ A).card:ℝ) + (Wᶜ ∩ A).card = A.card := by exact_mod_cast e
  have f' : ((Wᶜ ∩ A).card:ℝ) + (Wᶜ ∩ Aᶜ).card = l := by exact_mod_cast f
  linarith

/-- A quadratic in the size of the intersection that always vanishes at
one hit or two hits. The three weights work simultaneously for every edge. -/
theorem avoiding (n : ℕ) (hk : 2 ≤ k) :
    ∃ U α β : ℝ, ∀ (e W : Finset (Fin n)), e.card = 2 → W.card = k →
      U * score (twoClass eᶜ α β) W = if e ⊆ Wᶜ then 1 else 0 := by
  let z : ℝ := k
  have hk' : 1 < z := by unfold z; exact_mod_cast (show 1 < k by omega)
  let a := (z-1)*(z-2)/2
  let b := 2-z
  have poly (x : ℝ) : raw a b (1/2) x = (1-(z-x))*(2-(z-x))/2 := by
    dsimp [raw,a,b]
    ring
  have hp : 0 < raw a b (1/2) z := by rw [poly]; norm_num
  obtain ⟨U,α,β,_,r⟩ := represent hk' hp
  refine ⟨U,α,β,?_⟩
  intro e W he hw
  unfold score twoClass
  rw [McKayReflection.profile_score,hw,← r,poly]
  have hd : e ⊆ Wᶜ ↔ (W ∩ e).card = 0 := by
    rw [subset_compl_iff_disjoint_left,disjoint_iff_inter_eq_empty,card_eq_zero]
  have hs := inter_split e W
  rw [hw,add_comm] at hs
  have ht : z - ((W ∩ eᶜ).card : ℝ) = (W ∩ e).card := by
    apply sub_eq_iff_eq_add.mpr
    dsimp [z]
    rw [add_comm]
    exact_mod_cast hs.symm
  simp only [ht,hd]
  have ge := (card_le_card (inter_subset_right : W ∩ e ⊆ e)).trans he.le
  interval_cases h : (W ∩ e).card <;> norm_num

theorem reflect_weights (hk : 2 ≤ k) (w : Weight n) :
    ∃ z : Weight n, ∀ W : Finset (Fin n), W.card = k → score z W = score w Wᶜ := by
  obtain ⟨U,α,β,h⟩ := avoiding n hk
  let E := (univ : Finset (Fin n)).powersetCard 2
  let z (f : Finset (Fin n)) := ∑ e ∈ E, w e * (U * twoClass eᶜ α β f)
  refine ⟨z,?_⟩
  intro W hw
  have hs : (Wᶜ).powersetCard 2 = E.filter (· ⊆ Wᶜ) := by
    ext e; simp [E,and_comm]
  unfold score at h ⊢
  dsimp [z]
  rw [sum_comm,hs,sum_filter]
  refine sum_congr rfl fun e he => ?_
  rw [← mul_sum,← mul_sum,h e W (mem_powersetCard.mp he).2 hw]
  split <;> simp

theorem reflect_avg (e : n = k + l) (f : Weight n) :
    avg (Fin n) k (fun W => f Wᶜ) = avg (Fin n) l f := by
  have hc : (samples (Fin n) k).card = (samples (Fin n) l).card := by
    simp only [samples,card_powersetCard,card_univ,Fintype.card_fin]
    calc
      _ = n.choose (n-k) := (Nat.choose_symm (by omega : k ≤ n)).symm
      _ = _ := by rw [show n-k=l by omega]
  change (∑ W ∈ samples (Fin n) k, f Wᶜ) / _ = (∑ W ∈ samples (Fin n) l, f W) / _
  rw [hc]
  congr 1
  refine sum_bij' (fun t _ => tᶜ) (fun t _ => tᶜ) ?_ ?_ (by simp) (by simp)
    (fun _ _ => rfl)
  · intro t ht
    simp [samples,card_compl,(mem_powersetCard.mp ht).2,show n-k=l by omega]
  · intro t ht
    simp [samples,card_compl,(mem_powersetCard.mp ht).2,show n-l=k by omega]

theorem same_avg (f g : Weight n)
    (h : ∀ W : Finset (Fin n), W.card = k → f W = g W) :
    avg (Fin n) k f = avg (Fin n) k g := by
  change (∑ W ∈ samples (Fin n) k, f W) / _ = (∑ W ∈ samples (Fin n) k, g W) / _
  exact congrArg (· / ((samples (Fin n) k).card:ℝ))
    (sum_congr rfl fun W hw => h W (mem_powersetCard.mp hw).2)

theorem reflected_max {w : Weight n} {C : ℝ}
    (e : n = k + l) (hk : 2 ≤ k) (hl : 2 ≤ l) (hm : Maximum k w C) :
    ∃ v : Weight n, Maximum l v C := by
  obtain ⟨v,hv⟩ := reflect_weights hl w
  have shift (j h : ℕ) (he : n = j+h) (a b : Weight n)
      (r : ∀ W : Finset (Fin n), W.card = j → score a W = score b Wᶜ)
      (t : ℕ) : avg (Fin n) j (fun W => score a W ^ t) =
                avg (Fin n) h (fun W => score b W ^ t) := by
    rw [← reflect_avg he]
    exact same_avg _ _ fun W hW => congrArg (· ^ t) (r W hW)
  have eq := shift l k (by omega) v w hv
  refine ⟨v,?_,?_,?_⟩
  · unfold energy
    rw [eq 2]
    exact hm.positive
  · intro z
    obtain ⟨u,hu⟩ := reflect_weights hk z
    unfold energy quartic
    rw [← shift k l e u z hu 4, ← shift k l e u z hu 2]
    exact hm.opt u
  · unfold energy quartic
    rw [eq 4,eq 2]
    exact hm.best

end
end SliceGap

namespace SliceGap
open Finset OMA.S_mo_506044
noncomputable section
variable {n k l : ℕ}

def testShape (A : Finset (Fin n)) (a b d : ℝ) (W : Finset (Fin n)) :=
  raw a b d (W ∩ A).card

def ShapeTest (k : ℕ) (w : Weight n) (δ : Fin n → Weight n) (c : ℝ) : Prop :=
  let E := avg (Fin n) k
  let F := score w
  let S := samples (Fin n) k
  ∀ I : Finset (Fin n), I.card ≤ 11 →
    (∀ W ∈ S, ∀ U ∈ S, W ∩ I = U ∩ I → F W = F U) →
    (∀ i ∈ I, 9/50 * energy E F < impact k δ i) →
    quartic E F ≤ c * energy E F ^ 2 ∨
      ∃ (A : Finset (Fin n)) (a b d : ℝ),
        let G := testShape A a b d
        0 < raw a b d k ∧ 0 < raw a b d A.card ∧ 0 < energy E G ∧
          quartic E F * energy E G ^ 2 ≤ quartic E G * energy E F ^ 2

theorem shape_direct (A : Finset (Fin n)) {a b d : ℝ}
    (hk : 2 ≤ k) (h : 0 < raw a b d k) :
    ∃ U α β : ℝ, 0 < U ∧ ∀ W : Finset (Fin n), W.card = k →
      testShape A a b d W = U * score (twoClass A α β) W := by
  have hh : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k by omega)
  obtain ⟨U,α,β,hU,q⟩ := represent hh h
  refine ⟨U,α,β,hU,?_⟩
  intro W hW
  unfold testShape score twoClass
  rw [McKayReflection.profile_score,hW,← q]

theorem shape_flip (A : Finset (Fin n)) {a b d : ℝ}
    (hl : 2 ≤ l) (h : 0 < raw a b d A.card) :
    ∃ U α β : ℝ, 0 < U ∧ ∀ W : Finset (Fin n), (Wᶜ).card = l →
      testShape A a b d W = U * score (twoClass Aᶜ α β) Wᶜ := by
  let z := (A.card:ℝ)-l
  let u := raw a b d z
  let t := b+2*d*z
  have eq (x : ℝ) : raw a b d (z+x) = raw u t d x := by
    dsimp [raw,u,t]
    ring
  have pos : 0 < raw u t d l := by
    rw [← eq,show z+l=(A.card:ℝ) by dsimp [z]; ring]
    exact h
  have hl' : 1 < (l:ℝ) := by exact_mod_cast (show 1 < l by omega)
  obtain ⟨U,α,β,hU,q⟩ := represent hl' pos
  refine ⟨U,α,β,hU,?_⟩
  intro W hw
  unfold testShape score twoClass
  rw [McKayReflection.profile_score,hw,← q,overlap A W hw]
  exact eq _

theorem shape_eq {A : Finset (Fin n)} {a b d U α β : ℝ}
    (hz : ∀ W : Finset (Fin n), W.card = k →
      testShape A a b d W = U * score (twoClass A α β) W) (r : ℕ) :
    avg (Fin n) k (fun W => testShape A a b d W ^ r) =
      U^r * moment k r (twoClass A α β) / (samples (Fin n) k).card := by
  change (∑ W ∈ samples (Fin n) k, testShape A a b d W ^ r) / _ = _
  unfold moment
  rw [Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro W hW
  rw [hz W (mem_powersetCard.mp hW).2, mul_pow]
  rfl

theorem reflected_shape_eq {A : Finset (Fin n)} {a b d U α β : ℝ}
    (e : n = k+l)
    (hz : ∀ W : Finset (Fin n), (Wᶜ).card = l →
      testShape A a b d W = U * score (twoClass Aᶜ α β) Wᶜ) (r : ℕ) :
    avg (Fin n) k (fun W => testShape A a b d W ^ r) =
      U^r * moment l r (twoClass Aᶜ α β) / (samples (Fin n) l).card := by
  let f : Weight n := fun W => (U * score (twoClass Aᶜ α β) W)^r
  rw [same_avg _ (fun W => f Wᶜ) (k:=k),reflect_avg e f]
  · change (∑ W ∈ samples (Fin n) l, (U * score (twoClass Aᶜ α β) W)^r) / _ = _
    simp only [mul_pow]
    unfold moment
    rw [Finset.mul_sum]
    rfl
  · intro W hW
    rw [hz W (by simp [card_compl,hW,show n-k=l by omega])]

theorem intersection_bands (hn : 300 ≤ n) (hk : n ≤ 5*k) (hnk : 80*k ≤ 21*n)
    {c : ℝ} (hp : 0 < c)
    (trial : ∃ z : Weight n, c * energy (avg (Fin n) k) (score z)^2 <
      quartic (avg (Fin n) k) (score z))
    (tests : ∀ w : Weight n, 0 < energy (avg (Fin n) k) (score w) →
      ∃ δ, Certificate k w δ c ∧ ShapeTest k w δ c) :
    Conclusion n k ∧ Conclusion n (n-k) := by
  have hv : k ≤ n := by omega
  have hk2 : 2 ≤ k := by omega
  obtain ⟨w,C,hm⟩ := maximum_exists hk2 hv
  obtain ⟨z,hz⟩ := trial
  have less : c < C := by
    by_contra! bad
    exact (not_lt.mpr ((hm.opt z).trans
      (mul_le_mul_of_nonneg_right bad (sq_nonneg _)))) hz
  obtain ⟨δ,t,u⟩ := tests w hm.positive
  let I := active k w δ
  have hi : I.card ≤ 11 := few_active hn hm t
  have ha (i) (h : i ∈ I) : 9/50 * energy (avg (Fin n) k) (score w) < impact k δ i :=
    (mem_filter.mp h).2
  have same : ∀ W ∈ samples (Fin n) k, ∀ V ∈ samples (Fin n) k,
      W ∩ I = V ∩ I → score w W = score w V := by
    intro W hw V hv eq
    apply (swap_low hn hm hp less.le t).agree (mem_powersetCard.mp hw).2
      (mem_powersetCard.mp hv).2
    intro i h
    have hI : i ∈ I := h
    have hh : i ∈ W ∩ I ↔ i ∈ V ∩ I := by rw [eq]
    simpa [hI] using hh
  rcases u I hi same ha with low | good
  · rw [hm.best] at low
    exact False.elim ((not_lt.mpr low) (mul_lt_mul_of_pos_right less (sq_pos_of_pos hm.positive)))
  obtain ⟨A,a,b,d,hk',hm',he,ht⟩ := good
  rw [hm.best,mul_right_comm] at ht
  have comp := le_of_mul_le_mul_right ht (sq_pos_of_pos hm.positive)
  constructor
  · obtain ⟨U,α,β,hu,eq⟩ := shape_direct A hk2 hk'
    apply attained hm hv hu (A:=A) (α:=α) (β:=β)
    · rw [← shape_eq eq]
      exact he
    · rw [← shape_eq eq,
          ← shape_eq eq]
      exact comp
  have e : n = k + (n-k) := by omega
  have hl : 2 ≤ n-k := by omega
  obtain ⟨v,hv2⟩ := reflected_max e hk2 hl hm
  obtain ⟨U,α,β,hu,eq⟩ := shape_flip A hl hm'
  have ref := reflected_shape_eq e eq
  apply attained hv2 (by omega) hu (A:=Aᶜ) (α:=α) (β:=β)
  · rw [← ref 2]
    exact he
  · rw [← ref 2,← ref 4]
    exact comp


end
end SliceGap

open SliceGap

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_mo_506044_R1_H3_R1_H3_R1.H2 := by
  intro n k hn hk hnk V Wt S E F M τ D A Q B Data proj data
  obtain ⟨c,hp,trial,h⟩ := data
  apply intersection_bands hn hk hnk hp trial
  intro w hw
  obtain ⟨ends,pair,localTest⟩ := h w hw
  refine ⟨D w,⟨?_,?_,?_,?_⟩,?_⟩
  · exact (proj w).1
  · exact (proj w).2 w
  · exact ends
  · exact pair
  · exact localTest
