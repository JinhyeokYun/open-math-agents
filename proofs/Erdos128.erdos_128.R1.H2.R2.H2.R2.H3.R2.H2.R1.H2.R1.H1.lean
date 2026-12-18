import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R2_H2_R1_H2_R1

/-
# A missing pair can be budgeted twice on an edge

For adjacent exceptional vertices u and v the ordinary neighbourhoods
are disjoint. The cyclic product sums at u and v therefore bound the
mass of disjoint collections of missing ordinary edges (joint_missing).
Assign each endpoint an account based on ALL missing ordinary edges.
To prove both accounts together pay for a charged edge we can now
double the coefficient of each local cyclic product (local_awards).
This removes the need to reserve a fixed fraction of the missing
contacts separately for every possible exceptional edge.

At a single site with few contacts on its assigned pair of sides,
small_scalar uses the other two maximality inequalities and a
two-variable positive quadratic. All constants are rational.
The ten profiles and rounding are as in our earlier 63/64 argument
in this batch. The high-density consequence starts the search from
a maximum-degree vertex and uses the replacement bound of our same
batch. The independent-set and fractional completion lemmas are
from R1.H2.R2.H2.R2. See Norin and Yepremyan, arXiv 1311.5818, for
the stability strategy based on a pentagon.
-/

open Finset

namespace PentagonalCore
variable {V : Type}

/-! We count ordered pairs, using rational weights. The notation D for the
missing mass in the ordinary classes also counts both orientations. -/

def side (i j : Fin 5) : ℚ := if i + 1 = j ∨ j + 1 = i then 1 else 0

lemma side_symm (i j : Fin 5) : side i j = side j i := by
  simp [side, or_comm]

lemma side_box (i j : Fin 5) : 0 ≤ side i j ∧ side i j ≤ 1 := by
  unfold side
  split <;> norm_num

lemma turn (f : Fin 5 → ℚ) (i : Fin 5) :
    (∑ j, f (j + i)) = ∑ j, f j :=
  Equiv.sum_comp (Equiv.addRight i) f

lemma wheel (f : Fin 5 → ℚ) (i : Fin 5) :
    (∑ j, f j) = f i + f (i+1) + f (i+2) + f (i+3) + f (i+4) := by
  rw [← Equiv.sum_comp (Equiv.addLeft i) f]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero,
    Equiv.coe_addLeft]
  change f i + (f (i+1) + (f (i+2) + (f (i+3) + f (i+4)))) = _
  ring

/-- The two prescribed neighbours of class i. -/
def hood (f : Fin 5 → ℚ) (i : Fin 5) := f (i+1) + f (i+4)

lemma side_dot (f : Fin 5 → ℚ) (i : Fin 5) :
    (∑ j, side i j * f j) = hood f i := by
  have aux : ∀ k : Fin 5,
      side k k = 0 ∧ side k (k+1) = 1 ∧ side k (k+2) = 0 ∧
        side k (k+3) = 0 ∧ side k (k+4) = 1 := by decide
  obtain ⟨a,b,c,d,e⟩ := aux i
  rw [wheel _ i]
  simp only [a,b,c,d,e,zero_mul,one_mul,zero_add,add_zero,hood]

lemma hood_total (f : Fin 5 → ℚ) :
    (∑ i, hood f i) = 2 * ∑ i, f i := by
  simp only [hood, sum_add_distrib, turn, two_mul]

lemma cycle_cost (f : Fin 5 → ℚ) :
    (∑ i, ∑ j, side i j * (f i * f j)) =
      2 * ∑ i, f i * f (i+1) := by
  have calcRow (i : Fin 5) :
      (∑ j, side i j * (f i * f j)) = f i * hood f i := by
    rw [← side_dot, mul_sum]
    refine sum_congr rfl (fun j _ ↦ ?_)
    ring
  have shift : (∑ i : Fin 5, f i * f (i+4)) =
      ∑ i : Fin 5, f i * f (i+1) := by
    rw [← turn (fun i ↦ f i * f (i+1)) 4]
    refine sum_congr rfl (fun i _ ↦ ?_)
    have h : ∀ j : Fin 5, j + 4 + 1 = j := by decide
    rw [h, mul_comm]
  simp only [calcRow, hood, mul_add, sum_add_distrib, shift, two_mul]

def pile (T : Finset V) (φ : V → Fin 5) (a : V → ℚ) (i : Fin 5) : ℚ :=
  ∑ v ∈ T, if φ v = i then a v else 0

def size (T : Finset V) (φ : V → Fin 5) := pile T φ (fun _ ↦ 1)

lemma pile_total (T : Finset V) (φ : V → Fin 5) (a : V → ℚ) :
    (∑ i, pile T φ a i) = ∑ v ∈ T, a v := by
  unfold pile
  rw [sum_comm]
  simp

lemma size_total (T : Finset V) (φ : V → Fin 5) :
    (∑ i, size T φ i) = (T.card : ℚ) := by
  simp [size, pile_total]

lemma size_nonneg (T : Finset V) (φ : V → Fin 5) (i : Fin 5) :
    0 ≤ size T φ i := by
  unfold size pile
  exact sum_nonneg (fun _ _ ↦ by split <;> norm_num)

lemma pile_dot (T : Finset V) (φ : V → Fin 5) (a : V → ℚ) (b : Fin 5 → ℚ) :
    (∑ v ∈ T, a v * b (φ v)) = ∑ i, pile T φ a i * b i := by
  simp only [pile, sum_mul]
  rw [sum_comm (s := (univ : Finset (Fin 5))) (t := T)]
  refine sum_congr rfl (fun v _ ↦ ?_)
  simp [ite_mul]

lemma size_dot (T : Finset V) (φ : V → Fin 5) (b : Fin 5 → ℚ) :
    (∑ v ∈ T, b (φ v)) = ∑ i, size T φ i * b i := by
  simpa only [size, one_mul] using pile_dot T φ (fun _ ↦ 1) b

lemma pile_pairs (T : Finset V) (φ : V → Fin 5) (a : V → ℚ) :
    (∑ u ∈ T, ∑ v ∈ T, side (φ u) (φ v) * (a u * a v)) =
      2 * ∑ i, pile T φ a i * pile T φ a (i+1) := by
  rw [← cycle_cost]
  have row (u : V) : (∑ v ∈ T, side (φ u) (φ v) * (a u * a v)) =
      a u * hood (pile T φ a) (φ u) := by
    rw [← side_dot]
    have h := pile_dot T φ a (side (φ u))
    simp only [mul_comm (pile T φ a _) _] at h
    rw [← h, mul_sum]
    refine sum_congr rfl (fun v _ ↦ ?_)
    ring
  simp only [row]
  rw [pile_dot T φ a (hood (pile T φ a))]
  refine sum_congr rfl (fun i _ ↦ ?_)
  rw [← side_dot, mul_sum]
  refine sum_congr rfl (fun j _ ↦ ?_)
  ring

/-! The ten profiles. Both orientations of k take k+1 and k+3 in full.
The partial class is either k or k+4. -/

abbrev Index := Fin 5 × Bool

def mean (f : Index → ℚ) : ℚ := (∑ q, f q) / 10

lemma mean_const (x : ℚ) : (mean fun _ ↦ x) = x := by
  norm_num [mean, Fintype.card_prod]

lemma mean_mono {f g : Index → ℚ} (h : ∀ q, f q ≤ g q) : mean f ≤ mean g := by
  exact div_le_div_of_nonneg_right (sum_le_sum (fun q _ ↦ h q)) (by norm_num)

lemma mean_sum (T : Finset V) (f : Index → V → ℚ) :
    (mean fun q ↦ ∑ v ∈ T, f q v) = ∑ v ∈ T, mean fun q ↦ f q v := by
  unfold mean
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul]

lemma mean_add (f g : Index → ℚ) :
    (mean fun q ↦ f q + g q) = mean f + mean g := by
  unfold mean
  rw [sum_add_distrib, add_div]

lemma mean_mul (x : ℚ) (f : Index → ℚ) :
    (mean fun q ↦ x * f q) = x * mean f := by
  unfold mean
  rw [← mul_sum, mul_div_assoc]

lemma mean_pair (f : Index → ℚ) :
    mean f = (∑ i : Fin 5, (f (i,true) + f (i,false))) / 10 := by
  simp [mean, Fintype.sum_prod_type, add_comm]

lemma unfold_mean (f : Index → ℚ) :
    mean f = ((f (0,true) + f (0,false)) + (f (1,true) + f (1,false)) +
      (f (2,true) + f (2,false)) + (f (3,true) + f (3,false)) +
      (f (4,true) + f (4,false))) / 10 := by
  rw [mean_pair, wheel _ 0]
  rfl

def part (q : Index) := if q.2 then q.1 else q.1+4

def prof (q : Index) (z : ℚ) (i : Fin 5) : ℚ :=
  if i = q.1+1 ∨ i = q.1+3 then 1 else if i = part q then z else 0

lemma prof_mono (q : Index) (i : Fin 5) {x y : ℚ} (h : x ≤ y) :
    prof q x i ≤ prof q y i := by
  unfold prof
  split_ifs <;> linarith

lemma prof_box (q : Index) (i : Fin 5) {x : ℚ} (h : 0 ≤ x ∧ x ≤ 1) :
    0 ≤ prof q x i ∧ prof q x i ≤ 1 := by
  unfold prof
  split_ifs <;> first | exact h | norm_num

def tariff (i j : Fin 5) : ℚ := if i = j then 241/500 else 41/125

def correction (i j : Fin 5) (e : ℚ) : ℚ :=
  (1 - side i j) * tariff i j * e - (727/10000) * side i j * (1 - e)

lemma correction_symm (i j : Fin 5) (e : ℚ) :
    correction i j e = correction j i e := by
  unfold correction tariff
  simp only [side_symm i j, eq_comm (a := i)]

/- The bounds for the one-point probabilities, and for occupation
products on sides and on non-sides, respectively. -/
set_option maxHeartbeats 1600000 in
lemma price_table : (∀ i : Fin 5, (mean fun q ↦ prof q (7/11) i) ≤ 29/55) ∧
    (∀ i j : Fin 5, side i j = 1 →
      727/10000 ≤ mean fun q ↦ prof q (4/11) i * prof q (4/11) j) ∧
    (∀ i j : Fin 5, side i j = 0 →
      (mean fun q ↦ prof q (7/11) i * prof q (7/11) j) ≤ tariff i j) := by
  simp only [unfold_mean]
  decide +kernel

lemma prof_mean (z : Index → ℚ) (hz : ∀ q, z q ≤ 7/11) (i : Fin 5) :
    (mean fun q ↦ prof q (z q) i) ≤ 29/55 :=
  (mean_mono (fun q ↦ prof_mono q i (hz q))).trans (price_table.1 i)

/-- The mean edge cost minus its template counterpart is at most
its correction. On a prescribed side the correction records a saving. -/
lemma pair_mean (z : Index → ℚ) (hz : ∀ q, 4/11 ≤ z q ∧ z q ≤ 7/11)
    (i j : Fin 5) (e : ℚ) (he : 0 ≤ e ∧ e ≤ 1) :
    (mean fun q ↦ e * (prof q (z q) i * prof q (z q) j)) ≤
    (mean fun q ↦ side i j * (prof q (z q) i * prof q (z q) j)) +
      correction i j e := by
  rw [mean_mul, mean_mul]
  have box (q : Index) (k : Fin 5) : 0 ≤ prof q (z q) k :=
    (prof_box q k ⟨by linarith [(hz q).1], by linarith [(hz q).2]⟩).1
  have dich : side i j = 1 ∨ side i j = 0 := by
    unfold side
    split <;> simp
  rcases dich with h|h
  · have hl : 727/10000 ≤ mean fun q ↦ prof q (z q) i * prof q (z q) j := by
      apply (price_table.2.1 i j h).trans
      apply mean_mono
      intro q
      exact mul_le_mul (prof_mono q i (hz q).1) (prof_mono q j (hz q).1)
        (prof_box q j (x:=4/11) (by norm_num)).1 (box q i)
    unfold correction
    rw [h]
    linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr he.2)]
  · have hu : (mean fun q ↦ prof q (z q) i * prof q (z q) j) ≤ tariff i j := by
      apply le_trans _ (price_table.2.2 i j h)
      apply mean_mono
      intro q
      exact mul_le_mul (prof_mono q i (hz q).2) (prof_mono q j (hz q).2)
        (box q j) (prof_box q i (x:=7/11) (by norm_num)).1
    unfold correction
    rw [h]
    linarith only [mul_le_mul_of_nonneg_left hu he.1]

def pairMass (x : Fin 5 → ℚ) (i : Fin 5) := x (i+1) + x (i+3)

lemma pair_total (x : Fin 5 → ℚ) :
    (∑ i, pairMass x i) = 2 * ∑ i, x i := by
  simp only [pairMass, sum_add_distrib, turn, two_mul]

def opposite (q : Index) := if q.2 then q.1 + 1 else q.1 + 4

lemma mass_decomp (x : Fin 5 → ℚ) (q : Index) :
    (∑ i, x i) = pairMass x q.1 + x (part q) + pairMass x (opposite q) := by
  rcases q with ⟨i,b⟩
  rw [wheel _ i]
  have h : ∀ j : Fin 5,
      j+1+1=j+2 ∧ j+1+3=j+4 ∧ j+4+1=j ∧ j+4+3=j+2 := by decide
  obtain ⟨h1,h2,h3,h4⟩ := h i
  cases b <;> simp [part,pairMass,opposite,h1,h2,h3,h4] <;> ring

lemma fill_profiles {n l r : ℚ} (hn : 0 < n) (hl : 0 ≤ l) (hr : 50*r ≤ n)
    (x : Fin 5 → ℚ) (hx : (∑ i, x i) = n-l)
    (hp : ∀ i, 2*n/5-2*r ≤ pairMass x i ∧ pairMass x i ≤ 2*n/5+r-l) :
    ∃ z : Index → ℚ, (∀ q, 4/11 ≤ z q ∧ z q ≤ 7/11) ∧
      ∀ q, x (part q) * z q = n/2 - l - pairMass x q.1 := by
  let z : Index → ℚ := fun q ↦ (n/2 - l - pairMass x q.1) / x (part q)
  have info (q : Index) : 0 < x (part q) ∧
      4/11*x (part q) ≤ n/2-l-pairMass x q.1 ∧
      n/2-l-pairMass x q.1 ≤ 7/11*x (part q) := by
    have e := mass_decomp x q
    obtain ⟨h1,h2⟩ := hp q.1
    obtain ⟨h3,h4⟩ := hp (opposite q)
    constructor
    · linarith
    constructor <;> linarith
  refine ⟨z,fun q ↦ ?_,fun q ↦ ?_⟩
  · obtain ⟨a,b,c⟩ := info q
    exact ⟨(le_div_iff₀ a).mpr b, (div_le_iff₀ a).mpr c⟩
  · exact mul_div_cancel₀ _ (info q).1.ne'

lemma entries (z : ℚ) : ∀ i : Fin 5, ∀ a : Bool,
      prof (i,a) z i = (if a then z else 0) ∧
      prof (i,a) z (i+1) = 1 ∧ prof (i,a) z (i+2) = 0 ∧
      prof (i,a) z (i+3) = 1 ∧ prof (i,a) z (i+4) = (if a then 0 else z) := by
    intro i a
    fin_cases i <;> cases a <;> simp [prof,part] <;> try rfl

lemma profile_sum (x : Fin 5 → ℚ) (q : Index) (z : ℚ) :
    (∑ i, x i * prof q z i) = pairMass x q.1 + x (part q) * z := by
  rcases q with ⟨k,b⟩
  obtain ⟨h0,h1,h2,h3,h4⟩ := entries z k b
  rw [wheel _ k]
  simp only [h0,h1,h2,h3,h4,pairMass,part]
  cases b <;> simp <;> ring

def profileCost (x : Fin 5 → ℚ) (q : Index) (z : ℚ) :=
  2 * ∑ i : Fin 5, (x i * prof q z i) * (x (i+1) * prof q z (i+1))

lemma profile_eval (x : Fin 5 → ℚ) (k : Fin 5) (b : Bool) (z : ℚ) :
    profileCost x (k,b) z =
    2 * (x (part (k,b)) * z) * (if b then x (k+1) else x (k+3)) := by
  have h : ∀ i : Fin 5, i+1+1=i+2 ∧ i+2+1=i+3 ∧ i+3+1=i+4 ∧ i+4+1=i := by decide
  obtain ⟨a₁,a₂,a₃,a₄⟩ := h k
  obtain ⟨h0,h1,h2,h3,h4⟩ := entries z k b
  unfold profileCost
  rw [wheel _ k]
  simp only [a₁,a₂,a₃,a₄,h0,h1,h2,h3,h4,part]
  cases b <;> simp <;> ring

lemma concave_five (n l : ℚ) (h : Fin 5 → ℚ)
    (hs : (∑ i, h i) = 2*(n-l)) :
    (∑ i, (n/2 - l - h i) * h i) / 5 ≤
      n^2/25 - 7*n*l/25 + 6*l^2/25 := by
  have a (i : Fin 5) :
      (n/2 - l - h i) * h i ≤ (n/2-l-4*(n-l)/5)*h i + (2*(n-l)/5)^2 := by
    linarith [sq_nonneg (h i - 2*(n-l)/5)]
  have b := sum_le_sum (s:=univ) (fun i _ ↦ a i)
  rw [sum_add_distrib, ← mul_sum, hs, sum_const, card_univ, Fintype.card_fin] at b
  rw [nsmul_eq_mul] at b
  push_cast at b
  linarith

lemma template_estimate {n l : ℚ} (x : Fin 5 → ℚ) (hx : (∑ i, x i) = n-l)
    (z : Index → ℚ) (hz : ∀ q, x (part q) * z q = n/2 - l - pairMass x q.1) :
    (mean fun q ↦ profileCost x q (z q)) ≤ n^2/25 - 7*n*l/25 + 6*l^2/25 := by
  have h : (∑ i, pairMass x i) = 2*(n-l) := by rw [pair_total, hx]
  apply le_trans _ (concave_five n l (pairMass x) h)
  rw [mean_pair]
  have aux (k : Fin 5) :
      profileCost x (k,true) (z (k,true)) + profileCost x (k,false) (z (k,false)) =
        2 * ((n/2 - l - pairMass x k) * pairMass x k) := by
    rw [profile_eval,profile_eval,hz,hz]
    simp [pairMass]
    <;> ring
  simp only [aux, ← mul_sum]
  linarith

/-- A symmetric rational adjacency matrix. Triangle-freeness is only
needed for the missing-edge estimates. -/
structure Net (U : Type) where
  e : U → U → ℚ
  bounds : ∀ v w, 0 ≤ e v w ∧ e v w ≤ 1
  sym : ∀ v w, e v w = e w v
  tri : ∀ v w u, e v w = 0 ∨ e v u = 0 ∨ e w u = 0

def arrow (B : Net V) (f : V → ℚ) (u v : V) := B.e u v * (f u * f v)

def fee (B : Net V) (φ : V → Fin 5) (u v : V) :=
  correction (φ u) (φ v) (B.e u v)

def without (B : Net V) (φ : V → Fin 5) (u v : V) :=
  side (φ u) (φ v) * (1 - B.e u v)

def weight (T : Finset V) (φ : V → Fin 5) (B : Net V) (u : V) :=
  pile T φ (B.e u)

def miss (T : Finset V) (φ : V → Fin 5) (B : Net V) (u : V) :=
  hood (size T φ) (φ u) - hood (weight T φ B u) (φ u)

lemma fee_sym (B : Net V) (φ : V → Fin 5) (u v : V) :
    fee B φ u v = fee B φ v u := by
  unfold fee
  rw [B.sym u v, correction_symm]

lemma arrow_sym (B : Net V) (f : V → ℚ) (u v : V) :
    arrow B f u v = arrow B f v u := by
  unfold arrow
  rw [B.sym u v, mul_comm (f u)]

lemma weight_bounds (T : Finset V) (φ : V → Fin 5) (B : Net V)
    (u : V) (i : Fin 5) : 0 ≤ weight T φ B u i ∧ weight T φ B u i ≤ size T φ i := by
  unfold weight size pile
  constructor
  · apply sum_nonneg
    intro v _
    split
    · exact (B.bounds u v).1
    · exact le_rfl
  · apply sum_le_sum
    intro v _
    split
    · exact (B.bounds u v).2
    · exact le_rfl

lemma miss_nonneg (T : Finset V) (φ : V → Fin 5) (B : Net V)
    (u : V) : 0 ≤ miss T φ B u := by
  exact sub_nonneg.mpr (add_le_add (weight_bounds T φ B u _).2
    (weight_bounds T φ B u _).2)

lemma ordinary_exact (B : Net V) (φ : V → Fin 5) (T : Finset V)
    (ht : ∀ u ∈ T, ∀ v ∈ T, B.e u v ≠ 0 → side (φ u) (φ v) = 1) :
    (∑ u ∈ T, ∑ v ∈ T, fee B φ u v) =
      -(727/10000) * (∑ u ∈ T, ∑ v ∈ T, without B φ u v) := by
  simp only [mul_sum]
  refine sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦ ?_
  unfold fee correction without
  by_cases h : B.e u v = 0
  · rw [h]
    ring
  · rw [ht u hu v hv h]
    ring

lemma missing_budget (B : Net V) (φ : V → Fin 5) (T : Finset V) (u : V) :
    2 * (∑ i, weight T φ B u i * weight T φ B u (i+1)) ≤
      ∑ v ∈ T, ∑ w ∈ T, without B φ v w := by
  unfold weight
  rw [← pile_pairs]
  refine sum_le_sum fun v _ ↦ sum_le_sum fun w _ ↦ ?_
  apply mul_le_mul_of_nonneg_left _ (side_box (φ v) (φ w)).1
  rcases B.tri u v w with a|a|a
  · rw [a, zero_mul]
    exact sub_nonneg.mpr (B.bounds v w).2
  · rw [a, mul_zero]
    exact sub_nonneg.mpr (B.bounds v w).2
  · rw [a, sub_zero]
    exact mul_le_one₀ (B.bounds u v).2 (B.bounds u w).1 (B.bounds u w).2

lemma no_double (B : Net V) (φ : V → Fin 5) (T : Finset V)
    {u v : V} (ha : B.e u v ≠ 0) (i : Fin 5) :
    weight T φ B u i + weight T φ B v i ≤ size T φ i := by
  unfold weight size pile
  rw [← sum_add_distrib]
  refine sum_le_sum fun w _ ↦ ?_
  split
  · rcases B.tri u v w with h|h|h
    · exact (ha h).elim
    · rw [h,zero_add]
      exact (B.bounds v w).2
    · rw [h,add_zero]
      exact (B.bounds u w).2
  · norm_num

def spare (i j : Fin 5) := (1 - side i j) * tariff i j

lemma bill (i : Fin 5) (w : Fin 5 → ℚ) :
    (∑ j, w j * spare i j) =
      241/500 * w i + 41/125 * (w (i+2) + w (i+3)) := by
  have h : ∀ k : Fin 5, spare k k = 241/500 ∧ spare k (k+1) = 0 ∧
      spare k (k+2) = 41/125 ∧ spare k (k+3) = 41/125 ∧ spare k (k+4) = 0 := by
    decide +kernel
  obtain ⟨a,b,c,d,e⟩ := h i
  rw [wheel _ i]
  simp only [a,b,c,d,e]
  ring

lemma fee_row (B : Net V) (φ : V → Fin 5) (T : Finset V) (u : V) :
    (∑ v ∈ T, fee B φ u v) =
      241/500 * weight T φ B u (φ u) +
      41/125 * (weight T φ B u (φ u+2) + weight T φ B u (φ u+3)) -
      (727/10000) * miss T φ B u := by
  have h (v : V) : fee B φ u v =
      B.e u v * spare (φ u) (φ v) -
        727/10000 * (side (φ u) (φ v) - B.e u v * side (φ u) (φ v)) := by
    unfold fee correction spare
    ring
  have h' (w : Fin 5 → ℚ) :
      (∑ j, w j * side (φ u) j) = hood w (φ u) := by
    rw [← side_dot]
    exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp only [h,sum_sub_distrib,← mul_sum]
  rw [pile_dot T φ (B.e u) (spare (φ u)), size_dot T φ (side (φ u)),
    pile_dot T φ (B.e u) (side (φ u)), h',h',bill]
  rfl

lemma cycle_at (f : Fin 5 → ℚ) (i : Fin 5) :
    (∑ j, f j * f (j+1)) = (f (i+4)+f (i+1))*f i +
      f (i+4)*f (i+3) + f (i+1)*f (i+2) + f (i+2)*f (i+3) := by
  have h : ∀ j : Fin 5, j+1+1=j+2 ∧ j+2+1=j+3 ∧ j+3+1=j+4 ∧ j+4+1=j := by decide
  obtain ⟨a,b,c,d⟩ := h i
  rw [wheel _ i]
  simp only [a,b,c,d]
  ring

/- The single-vertex account uses the full number of missing sides.
For two adjacent vertices we will use twice the coefficient on
each local deficit, since their ordinary neighbour sets are disjoint. -/

def credit (n T a : ℚ) : ℚ := min (7/1000*n^2) (727/10000*n*(T-a))

lemma credit_nonneg {n T a : ℚ} (hn : 0 < n) (ha : a ≤ T) :
    0 ≤ credit n T a := by
  exact le_min (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr ha))

lemma share {n T a b : ℚ} (hn : 0 < n) (ht : 9*n/50 ≤ T) (ha : a ≤ T)
    (hb : b ≤ T) (hab : a+b ≤ T) :
    7/1000*n^2 ≤ credit n T a + credit n T b := by
  have h1 := credit_nonneg hn ha
  have h2 := credit_nonneg hn hb
  by_cases h : 7/1000*n^2 ≤ 727/10000*n*(T-a)
  · unfold credit
    rw [min_eq_left h]
    exact le_add_of_nonneg_right h2
  by_cases h' : 7/1000*n^2 ≤ 727/10000*n*(T-b)
  · unfold credit
    rw [min_eq_left h']
    exact le_add_of_nonneg_left h1
  unfold credit
  rw [min_eq_right (le_of_not_ge h),min_eq_right (le_of_not_ge h')]
  linarith only [mul_le_mul_of_nonneg_left ht hn.le, mul_le_mul_of_nonneg_left hab hn.le,
    sq_nonneg n]

lemma double_side {n T a d : ℚ} (hn : 0 < n) (ht : 9*n/50 ≤ T)
    (hd : 0 ≤ d) (hda : d ≤ a) :
    credit n T a ≤ 727/10000*n*(T-a) + (363/50*a - 41/125*n)*d := by
  by_cases h : 41/125*n ≤ 363/50*a
  · exact (min_le_right _ _).trans <| le_add_of_nonneg_right <|
      mul_nonneg (sub_nonneg.mpr h) hd
  apply (min_le_left _ _).trans
  linarith only [mul_le_mul_of_nonneg_left ht hn.le,
    mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hda),
    sq_nonneg (145200*a - 4007*n),sq_nonneg n]

lemma single_side {n T a d : ℚ} (hn : 0 < n) (ht : 9*n/50 ≤ T)
    (ha : a ≤ T) (hd : 0 ≤ d) (hda : d ≤ a) :
    0 ≤ 727/10000*n*(T-a) + (363/100*a - 41/125*n)*d := by
  by_cases h : 41/125*n ≤ 363/100*a
  · exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ha))
      (mul_nonneg (sub_nonneg.mpr h) hd)
  linarith only [mul_le_mul_of_nonneg_left ht hn.le,
    mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hda),
    sq_nonneg (72600*a - 4007*n),sq_nonneg n]

lemma small_scalar {n p v : ℚ} (hn : 0 < n) (hp : 12*n/125 ≤ p) :
    0 ≤ 727/10000*n*(9*n/25-p) - (241/500*n - 363/100*p)*(p-v/2)
      + 363/100*(3/4*v^2) - 41/125*n*v := by
  linarith only [sq_nonneg (10890*v-3630*p-174*n),
    sq_nonneg (p-12*n/125),sq_nonneg n,mul_le_mul_of_nonneg_left hp hn.le]

lemma row_estimate {n ta tb a b c d u D : ℚ} (hn : 0 < n)
    (ht : 9*n/50 ≤ ta) (hs : 9*n/50 ≤ tb) (ha : a ≤ ta) (hb : b ≤ tb)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (hda : d ≤ a) (hcb : c ≤ b) (hp : 12*n/125 ≤ a+b)
    (hu' : 2*u+c+d ≤ 2*(a+b))
    (hD : 2*((a+b)*u + a*d + b*c + c*d) ≤ D) :
    n*((241/500)*u + (41/125)*(c+d) - 727/10000*(ta+tb-(a+b))) ≤
      (363/200)*D := by
  by_cases h : 241/500*n ≤ 363/100*(a+b)
  · linarith only [single_side hn ht ha hd hda,single_side hn hs hb hc hcb,
      mul_le_mul_of_nonneg_right h hu, mul_nonneg hc hd, hD]
  have hq : 3/4*(c+d)^2 ≤ a*d + b*c + c*d := by
    linarith only [mul_le_mul_of_nonneg_right hda hd,
      mul_le_mul_of_nonneg_right hcb hc,sq_nonneg (c-d)]
  have hg : 0 ≤ 241/500*n - 363/100*(a+b) := sub_nonneg.mpr (le_of_not_ge h)
  linarith only [small_scalar (v:=c+d) hn hp, mul_le_mul_of_nonneg_left hu' hg,
    mul_le_mul_of_nonneg_left ht hn.le, mul_le_mul_of_nonneg_left hs hn.le, hq,hD]

lemma row_doubled {n ta tb a b c d u : ℚ} (hn : 0 < n)
    (ht : 9*n/50 ≤ ta) (hs : 9*n/50 ≤ tb) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (hda : d ≤ a) (hcb : c ≤ b) (hp : 12*n/125 ≤ a+b) :
    n*((241/500)*u + (41/125)*(c+d) - 727/10000*(ta+tb-(a+b))) +
        (credit n ta a + credit n tb b) ≤
      (363/50)*((a+b)*u + a*d + b*c + c*d) := by
  have h : 241/500*n ≤ 363/50*(a+b) := by linarith only [hp,hn]
  linarith only [double_side hn ht hd hda, double_side hn hs hc hcb,
    mul_le_mul_of_nonneg_right h hu, mul_nonneg hc hd]

lemma best_sum (f : Fin 5 → ℚ) (i : Fin 5)
    (hi : ∀ j, hood f j ≤ hood f i) :
    f (i+3) ≤ f (i+4) ∧ f (i+2) ≤ f (i+1) ∧
      2 * (∑ j, f j) ≤ 5 * hood f i := by
  have h : ∀ j : Fin 5, j + 2 + 1 = j + 3 ∧ j + 2 + 4 = j + 1 ∧
      j + 3 + 1 = j + 4 ∧ j + 3 + 4 = j + 2 := by decide
  obtain ⟨a,b,c,d⟩ := h i
  have h1 := hi (i+2)
  have h2 := hi (i+3)
  simp only [hood,a,b,c,d] at h1 h2
  refine ⟨by linarith only [h1],by linarith only [h2],?_⟩
  rw [← hood_total]
  simpa using (sum_le_sum (s:=univ) (fun j _ ↦ hi j))

lemma small_contacts (f : Fin 5 → ℚ) (i : Fin 5)
    (hi : ∀ j, hood f j ≤ hood f i) :
    2*f i + f (i+2) + f (i+3) ≤ 2*(f (i+4)+f (i+1)) := by
  have h : ∀ j : Fin 5, j+1+1=j+2 ∧ j+1+4=j ∧ j+4+1=j ∧ j+4+4=j+3 := by decide
  obtain ⟨a,b,c,d⟩ := h i
  have h1 := hi (i+1)
  have h2 := hi (i+4)
  simp only [hood,a,b,c,d] at h1 h2
  linarith only [h1,h2]

lemma joint_missing (B : Net V) (φ : V → Fin 5) (T : Finset V) {u x : V} (hux : B.e u x ≠ 0) :
    2 * (∑ i, weight T φ B u i * weight T φ B u (i+1)) +
    2 * (∑ i, weight T φ B x i * weight T φ B x (i+1)) ≤
      ∑ v ∈ T, ∑ w ∈ T, without B φ v w := by
  unfold weight
  rw [← pile_pairs,← pile_pairs,← sum_add_distrib]
  refine sum_le_sum fun v _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun w _ ↦ ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (side_box (φ v) (φ w)).1
  have bound (y : V) : B.e y v * B.e y w ≤ 1 - B.e v w := by
    rcases B.tri y v w with a|a|a
    · rw [a, zero_mul]
      exact sub_nonneg.mpr (B.bounds v w).2
    · rw [a, mul_zero]
      exact sub_nonneg.mpr (B.bounds v w).2
    · rw [a, sub_zero]
      exact mul_le_one₀ (B.bounds y v).2 (B.bounds y w).1 (B.bounds y w).2
  rcases B.tri u x v with h|h|h
  · exact (hux h).elim
  · rw [h,zero_mul,zero_add]
    exact bound x
  · rw [h,zero_mul,add_zero]
    exact bound u

def fund (B : Net V) (φ : V → Fin 5) (T : Finset V) (n : ℚ) (u : V) :=
  363/200 * (∑ v ∈ T, ∑ w ∈ T, without B φ v w) - n * ∑ v ∈ T, fee B φ u v

def token (T : Finset V) (φ : V → Fin 5) (B : Net V) (n : ℚ) (u : V) (i : Fin 5) :=
  credit n (size T φ i) (weight T φ B u i)

def awards (T : Finset V) (φ : V → Fin 5) (B : Net V) (n : ℚ) (u : V) :=
  token T φ B n u (φ u+4) + token T φ B n u (φ u+1)

lemma best_contact (B : Net V) (φ : V → Fin 5) (T : Finset V) (u : V) (n : ℚ)
    (hd : 6*n/25 ≤ ∑ v ∈ T, B.e u v)
    (hi : ∀ j, hood (weight T φ B u) j ≤ hood (weight T φ B u) (φ u)) :
    12*n/125 ≤ weight T φ B u (φ u+4) + weight T φ B u (φ u+1) := by
  have hp := (best_sum _ _ hi).2.2
  have hx : (∑ i, weight T φ B u i) = ∑ v ∈ T, B.e u v := pile_total T φ _
  unfold hood at hp
  linarith only [hp,hx,hd]

lemma solvent (B : Net V) (φ : V → Fin 5) (T : Finset V) (u : V)
    (n : ℚ) (hn : 0 < n) (ht : ∀ i, 9*n/50 ≤ size T φ i)
    (hd : 6*n/25 ≤ ∑ v ∈ T, B.e u v)
    (hi : ∀ j, hood (weight T φ B u) j ≤ hood (weight T φ B u) (φ u)) :
    0 ≤ fund B φ T n u := by
  obtain ⟨hda,hcb,_⟩ := best_sum _ _ hi
  have hb := missing_budget B φ T u
  rw [cycle_at _ (φ u)] at hb
  have h := row_estimate hn (ht (φ u+4)) (ht (φ u+1))
    (weight_bounds T φ B u _).2 (weight_bounds T φ B u _).2
    (weight_bounds T φ B u _).1 (weight_bounds T φ B u _).1
    (weight_bounds T φ B u _).1 hda hcb (best_contact B φ T u n hd hi)
    (small_contacts _ _ hi) hb
  unfold fund
  rw [fee_row]
  unfold miss hood
  linarith only [h]

lemma local_awards (B : Net V) (φ : V → Fin 5) (T : Finset V) (u : V)
    (n : ℚ) (hn : 0 < n) (ht : ∀ i, 9*n/50 ≤ size T φ i)
    (hd : 6*n/25 ≤ ∑ v ∈ T, B.e u v)
    (hi : ∀ j, hood (weight T φ B u) j ≤ hood (weight T φ B u) (φ u)) :
    n * (∑ v ∈ T, fee B φ u v) + awards T φ B n u ≤
      363/50 * (∑ i, weight T φ B u i * weight T φ B u (i+1)) := by
  obtain ⟨hda,hcb,_⟩ := best_sum _ _ hi
  rw [cycle_at _ (φ u),fee_row]
  have h := row_doubled (u:=weight T φ B u (φ u)) hn (ht (φ u+4)) (ht (φ u+1))
    (weight_bounds T φ B u _).1 (weight_bounds T φ B u _).1
    (weight_bounds T φ B u _).1 hda hcb (best_contact B φ T u n hd hi)
  unfold miss hood awards token
  linarith only [h]

lemma token_le (T : Finset V) (φ : V → Fin 5) (B : Net V)
    (n : ℚ) (hn : 0 < n) (u : V) (k : Fin 5)
    (hk : k = φ u + 1 ∨ k = φ u + 4) :
    token T φ B n u k ≤ awards T φ B n u := by
  have hh (i : Fin 5) : 0 ≤ token T φ B n u i :=
    credit_nonneg hn (weight_bounds T φ B u i).2
  unfold awards
  rcases hk with rfl|rfl
  · exact le_add_of_nonneg_left (hh _)
  · exact le_add_of_nonneg_right (hh _)

/-- A positive price is paid from the accounts at the two endpoints.
On a non-edge we use nonnegativity of each account. -/
lemma shared_neighbour (T : Finset V) (φ : V → Fin 5) (B : Net V)
    (u v : V) (n : ℚ) (hn : 0 < n) (ht : ∀ i, 9*n/50 ≤ size T φ i)
    (du : 6*n/25 ≤ ∑ w ∈ T, B.e u w)
    (dv : 6*n/25 ≤ ∑ w ∈ T, B.e v w)
    (iu : ∀ j, hood (weight T φ B u) j ≤ hood (weight T φ B u) (φ u))
    (iv : ∀ j, hood (weight T φ B v) j ≤ hood (weight T φ B v) (φ v)) :
    n^2 / 50 * fee B φ u v ≤ fund B φ T n u + fund B φ T n v := by
  have hz := (side_box (φ u) (φ v)).1
  have h0 := (B.bounds u v).2
  have trivialFee : fee B φ u v ≤ 0 →
      n^2 / 50 * fee B φ u v ≤ fund B φ T n u + fund B φ T n v := by
    intro h
    apply (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans
    exact add_nonneg (solvent B φ T u n hn ht du iu) (solvent B φ T v n hn ht dv iv)
  by_cases he : B.e u v = 0
  · apply trivialFee
    unfold fee correction
    rw [he]
    linarith only [hz]
  by_cases hs : side (φ u) (φ v) = 1
  · apply trivialFee
    unfold fee correction
    rw [hs]
    linarith only [h0]
  have hs' : side (φ u) (φ v) = 0 := by
    exact (by decide : ∀ i j : Fin 5, side i j ≠ 1 → side i j = 0) _ _ hs
  have hf : fee B φ u v ≤ tariff (φ u) (φ v) := by
    unfold fee correction
    rw [hs']
    have h : 0 ≤ tariff (φ u) (φ v) := by unfold tariff; split <;> norm_num
    linarith only [mul_le_mul_of_nonneg_left h0 h]
  have hf' := mul_le_mul_of_nonneg_left hf (sq_nonneg n)
  have ha : awards T φ B n u + awards T φ B n v ≤
      fund B φ T n u + fund B φ T n v := by
    unfold fund
    linarith only [joint_missing B φ T he,
      local_awards B φ T u n hn ht du iu,local_awards B φ T v n hn ht dv iv]
  have h (k : Fin 5) :
      7/1000*n^2 ≤ token T φ B n u k + token T φ B n v k :=
    share hn (ht k) (weight_bounds T φ B u k).2 (weight_bounds T φ B v k).2
      (no_double B φ T he k)
  apply le_trans _ ha
  by_cases huv : φ u = φ v
  · simp only [tariff,huv,if_true] at hf'
    unfold awards
    rw [huv]
    linarith only [sq_nonneg n,h (φ v+1), h (φ v+4),hf']
  · have common : ∀ i j : Fin 5, side i j ≠ 1 →
        ∃ k : Fin 5, (k = i+1 ∨ k = i+4) ∧ (k = j+1 ∨ k = j+4) := by decide
    obtain ⟨k,hk,hk'⟩ := common (φ u) (φ v) hs
    simp only [tariff,huv,if_false] at hf'
    linarith only [sq_nonneg n,h k,hf',token_le T φ B n hn u k hk,
      token_le T φ B n hn v k hk']

lemma union_square [DecidableEq V] (T U : Finset V) (h : Disjoint T U)
    (a : V → V → ℚ) (hs : ∀ v w, a v w = a w v) :
    (∑ v ∈ T ∪ U, ∑ w ∈ T ∪ U, a v w) =
      (∑ v ∈ T, ∑ w ∈ T, a v w) +
      2*(∑ v ∈ T, ∑ w ∈ U, a v w) + (∑ v ∈ U, ∑ w ∈ U, a v w) := by
  have swap : (∑ v ∈ U, ∑ w ∈ T, a v w) = (∑ v ∈ T, ∑ w ∈ U, a v w) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ hs _ _
  simp only [sum_union h, sum_add_distrib,swap]
  ring

lemma pay_scalar (n r D F a b c : ℚ) (hn : 0 < n) (hr : 50*r ≤ n)
    (hd : 0 ≤ D) (hf : 0 ≤ F) (ha : a = -(727/10000)*D)
    (hb : F = r*(363/200*D)-n*b) (hc : n^2/50*c ≤ 2*r*F) :
    c + 2*b + a ≤ 0 := by
  have h1 : n*c ≤ 2*F := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [hc,mul_le_mul_of_nonneg_right hr hf]
  have h2 := mul_nonneg (show 0 ≤ 727/10000*n - 363/100*r by linarith only [hr,hn]) hd
  apply nonpos_of_mul_nonpos_right _ hn
  rw [ha]
  linarith only [h1,h2,hb]

lemma paid [DecidableEq V] (B : Net V) (φ : V → Fin 5) (T R : Finset V)
    (n : ℚ) (hn : 0 < n) (hr : 50*(R.card : ℚ) ≤ n) (hRT : Disjoint R T)
    (ht : ∀ i, 9*n/50 ≤ size T φ i)
    (hadj : ∀ u ∈ T, ∀ v ∈ T, B.e u v ≠ 0 → side (φ u) (φ v) = 1)
    (hd : ∀ u ∈ R, 6*n/25 ≤ ∑ v ∈ T, B.e u v)
    (hi : ∀ u ∈ R, ∀ j, hood (weight T φ B u) j ≤ hood (weight T φ B u) (φ u)) :
    (∑ u ∈ R ∪ T, ∑ v ∈ R ∪ T, fee B φ u v) ≤ 0 := by
  rw [union_square R T hRT _ (fee_sym B φ)]
  have D0 : 0 ≤ ∑ u ∈ T, ∑ v ∈ T, without B φ u v :=
    sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦
      mul_nonneg (side_box _ _).1 (sub_nonneg.mpr (B.bounds u v).2)
  let f := fund B φ T n
  have hf : 0 ≤ ∑ u ∈ R, f u :=
    sum_nonneg fun u hu ↦ solvent B φ T u n hn ht (hd u hu) (hi u hu)
  have hh := sum_le_sum (s:=R) (fun u hu ↦ sum_le_sum (s:=R) fun v hv ↦
    shared_neighbour T φ B u v n hn ht (hd u hu) (hd v hv) (hi u hu) (hi v hv))
  have h : (∑ u ∈ R, ∑ v ∈ R, (f u + f v)) =
      2*(R.card : ℚ)*(∑ v ∈ R, f v) := by
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    ring
  simp only [← mul_sum] at hh
  unfold f at h
  rw [h] at hh
  apply pay_scalar _ _ _ _ _ _ _ hn hr D0 hf (ordinary_exact B φ T hadj) _ hh
  simp only [f, fund, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]

lemma pile_const_profile (T : Finset V) (φ : V → Fin 5) (b : Fin 5 → ℚ) (i : Fin 5) :
    pile T φ (fun v ↦ b (φ v)) i = size T φ i * b i := by
  unfold pile size
  rw [pile, sum_mul]
  refine sum_congr rfl fun v _ ↦ ?_
  by_cases h : φ v = i <;> simp [h]

lemma profile_edges (T : Finset V) (φ : V → Fin 5) (b : Fin 5 → ℚ) :
    (∑ u ∈ T, ∑ v ∈ T, side (φ u) (φ v) * (b (φ u) * b (φ v))) =
    2 * ∑ i : Fin 5, (size T φ i * b i) * (size T φ (i+1) * b (i+1)) := by
  rw [pile_pairs T φ (fun v ↦ b (φ v))]
  simp only [pile_const_profile]

lemma outside_low_mean (K : Finset V) (φ : V → Fin 5) (B : Net V)
    (f : Index → V → ℚ) (z : Index → ℚ) (hz : ∀ q, 4/11 ≤ z q ∧ z q ≤ 7/11)
    (hf : ∀ q u, u ∈ K → f q u = prof q (z q) (φ u)) :
    (mean fun q ↦ ∑ u ∈ K, ∑ v ∈ K, arrow B (f q) u v) ≤
      (mean fun q ↦ profileCost (size K φ) q (z q)) +
      ∑ u ∈ K, ∑ v ∈ K, fee B φ u v := by
  have h (q : Index) :
      profileCost (size K φ) q (z q) =
      ∑ u ∈ K, ∑ v ∈ K, side (φ u) (φ v) *
        (prof q (z q) (φ u) * prof q (z q) (φ v)) :=
    (profile_edges K φ (prof q (z q))).symm
  simp only [h,mean_sum]
  rw [← sum_add_distrib]
  refine sum_le_sum fun u hu ↦ ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun v hv ↦ ?_
  simp only [arrow,hf _ u hu,hf _ v hv]
  exact pair_mean z hz _ _ _ (B.bounds u v)

lemma incident_mean (L K : Finset V) (φ : V → Fin 5) (B : Net V)
    (f : Index → V → ℚ) (z : Index → ℚ) (hz : ∀ q, 4/11 ≤ z q ∧ z q ≤ 7/11)
    (hf : ∀ q u, u ∈ K → f q u = prof q (z q) (φ u))
    (hl : ∀ q u, u ∈ L → f q u = 1)
    (a : ℚ) (ha : ∀ u ∈ L, (∑ v ∈ K, B.e u v) ≤ a) :
    (mean fun q ↦ ∑ u ∈ L, ∑ v ∈ K, arrow B (f q) u v) ≤
      (L.card : ℚ) * ((29/55)*a) := by
  simp only [mean_sum]
  have h (u : V) (hu : u ∈ L) :
      (∑ v ∈ K, mean fun q ↦ arrow B (f q) u v) ≤ (29/55)*a := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (ha u hu) (show (0 : ℚ) ≤ 29/55 by norm_num))
    rw [mul_sum]
    refine sum_le_sum fun v hv ↦ ?_
    simp only [arrow,hl _ u hu,hf _ v hv,one_mul,mean_mul]
    rw [mul_comm (29/55 : ℚ)]
    exact mul_le_mul_of_nonneg_left (prof_mean z (fun q ↦ (hz q).2) _) (B.bounds u v).1
  simpa [nsmul_eq_mul] using (sum_le_sum (s:=L) h)

lemma inside_low_mean (L : Finset V) (B : Net V) (f : Index → V → ℚ)
    (hl : ∀ q u, u ∈ L → f q u = 1) :
    (mean fun q ↦ ∑ u ∈ L, ∑ v ∈ L, arrow B (f q) u v) ≤ (L.card : ℚ)^2 := by
  rw [← mean_const ((L.card : ℚ)^2)]
  apply mean_mono
  intro q
  have h (u : V) (hu : u ∈ L) (v : V) (hv : v ∈ L) :
      arrow B (f q) u v ≤ 1 := by
    simpa only [arrow,hl q u hu,hl q v hv,mul_one] using (B.bounds u v).2
  simpa only [sum_const,nsmul_eq_mul, mul_one, sq] using
    sum_le_sum (s:=L) fun u hu ↦ sum_le_sum (s:=L) fun v hv ↦ h u hu v hv

lemma low_scalar (n l r : ℚ) (hn : 0 < n) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : 50*r ≤ n) :
    l^2 + 2*(l*(29/55*(6*n/25+r-l))) +
      (n^2/25-7*n*l/25+6*l^2/25) ≤ n^2/25 := by
  have h : 0 ≤ 7*n/50 - 29/55*(6*n/25+r) - (31/50-29/55)*l := by
    linarith
  linarith only [mul_nonneg hl h]

lemma all_mean [DecidableEq V] (B : Net V) (L K : Finset V)
    (n r : ℚ) (hn : 0 < n) (hlr : (L.card : ℚ) ≤ r) (hr : 50*r ≤ n)
    (hLK : Disjoint L K) (φ : V → Fin 5)
    (hd : ∀ u ∈ L, (∑ v ∈ K, B.e u v) ≤ 6*n/25+r-L.card)
    (hfees : (∑ u ∈ K, ∑ v ∈ K, fee B φ u v) ≤ 0)
    (f : Index → V → ℚ) (z : Index → ℚ)
    (hz : ∀ q, 4/11 ≤ z q ∧ z q ≤ 7/11)
    (hf : ∀ q u, u ∈ K → f q u = prof q (z q) (φ u))
    (hl : ∀ q u, u ∈ L → f q u = 1)
    (hx : (mean fun q ↦ profileCost (size K φ) q (z q)) ≤
      n^2/25 - 7*n*L.card/25 + 6*(L.card : ℚ)^2/25) :
    (mean fun q ↦ ∑ u ∈ L ∪ K, ∑ v ∈ L ∪ K, arrow B (f q) u v) ≤ n^2/25 := by
  have hsplit (q : Index) := union_square L K hLK _ (arrow_sym B (f q))
  simp only [hsplit,mean_add,mean_mul]
  have h1 := inside_low_mean L B f hl
  have h2 := incident_mean L K φ B f z hz hf hl _ hd
  have h3 := outside_low_mean K φ B f z hz hf
  have h4 := low_scalar n L.card r hn (by positivity) hlr hr
  linarith only [h1,h2,h3,h4,hfees,hx]

lemma extract_mean (f : Index → ℚ) (a : ℚ) (h : mean f ≤ a) :
    ∃ q, f q ≤ a := by
  by_contra! hne
  have hx : (∑ q : Index, a) < ∑ q : Index, f q :=
    sum_lt_sum_of_nonempty univ_nonempty (fun q _ ↦ hne q)
  have hc := mean_const a
  unfold mean at h hc
  linarith only [hx,hc,h]

/-- After the comparison on K it suffices to bound the rows from L
and the five masses of pairs of nonconsecutive classes. -/
lemma realize [Fintype V] [DecidableEq V] (B : Net V) (L K : Finset V)
    (n r : ℚ) (hn : 0 < n) (hlr : (L.card : ℚ) ≤ r) (hr : 50*r ≤ n)
    (hLK : Disjoint L K) (hU : L ∪ K = univ) (hk : (K.card : ℚ) = n-L.card)
    (φ : V → Fin 5)
    (hd : ∀ u ∈ L, (∑ v ∈ K, B.e u v) ≤ 6*n/25+r-L.card)
    (hfees : (∑ u ∈ K, ∑ v ∈ K, fee B φ u v) ≤ 0)
    (hp : ∀ i, 2*n/5-2*r ≤ pairMass (size K φ) i ∧
      pairMass (size K φ) i ≤ 2*n/5+r-L.card) :
    ∃ g : V → ℚ, (∀ v, 0 ≤ g v ∧ g v ≤ 1) ∧
      (∑ v, g v) = n/2 ∧ (∑ v, ∑ w, arrow B g v w) ≤ n^2/25 := by
  have hx : (∑ i, size K φ i) = n-L.card := (size_total K φ).trans hk
  obtain ⟨z,hz,hm⟩ := fill_profiles hn (by positivity) hr (size K φ) hx hp
  let f (q : Index) (v : V) : ℚ := if v ∈ L then 1 else prof q (z q) (φ v)
  have hf (q : Index) (v : V) (hv : v ∈ K) :
      f q v = prof q (z q) (φ v) := by
    have h : v ∉ L := fun h ↦ disjoint_left.mp hLK h hv
    exact if_neg h
  have hl (q : Index) (v : V) (hv : v ∈ L) : f q v = 1 := if_pos hv
  have hall := all_mean B L K n r hn hlr hr hLK φ hd hfees f z hz hf hl
    (template_estimate _ hx z hm)
  rw [hU] at hall
  obtain ⟨q,hq⟩ := extract_mean _ _ hall
  refine ⟨f q,fun v ↦ ?_,?_,hq⟩
  · by_cases h : v ∈ L
    · rw [hl q v h]
      norm_num
    · have hq' : f q v = prof q (z q) (φ v) := if_neg h
      rw [hq']
      exact prof_box _ _ ⟨by linarith only [(hz q).1], by linarith only [(hz q).2]⟩
  · have hL : (∑ v ∈ L, f q v) = (L.card : ℚ) := by
      calc
        _ = ∑ _v ∈ L, (1 : ℚ) := sum_congr rfl (hl q)
        _ = _ := by simp
    have hK : (∑ v ∈ K, f q v) = pairMass (size K φ) q.1 + size K φ (part q) * z q := by
      calc
        _ = ∑ v ∈ K, prof q (z q) (φ v) := sum_congr rfl (hf q)
        _ = _ := (size_dot K φ (prof q (z q))).trans (profile_sum _ _ _)
    rw [← hU,sum_union hLK,hL,hK,hm]
    ring

lemma mass_with_hole (x : Fin 5 → ℚ) (i : Fin 5) :
    (∑ j, x j) = x i + pairMass x i + pairMass x (i+1) := by
  have h : ∀ j : Fin 5, j+1+1=j+2 ∧ j+1+3=j+4 := by decide
  rw [wheel _ i]
  unfold pairMass
  rw [(h i).1, (h i).2]
  ring

lemma pair_le_total (T : Finset V) (φ : V → Fin 5) (i : Fin 5) :
    pairMass (size T φ) i ≤ (T.card : ℚ) := by
  have h := mass_with_hole (size T φ) i
  rw [size_total] at h
  unfold pairMass at *
  linarith only [h,size_nonneg T φ i,size_nonneg T φ (i+1+1),size_nonneg T φ (i+1+3)]

lemma size_bounds [DecidableEq V] {T R : Finset V} {φ : V → Fin 5} {n r l : ℚ}
    (hn : 0 < n) (hr : 50*r ≤ n) (ht : (T.card : ℚ) = n-r)
    (hR : (R.card : ℚ) = r-l) (hx : Disjoint R T)
    (hp : ∀ i, pairMass (size T φ) i ≤ 2*n/5) :
    (∀ i, 9*n/50 ≤ size T φ i) ∧
    (∀ i, 2*n/5-2*r ≤ pairMass (size (R ∪ T) φ) i ∧
      pairMass (size (R ∪ T) φ) i ≤ 2*n/5+r-l) := by
  have hmin (i : Fin 5) : n/5-r ≤ size T φ i := by
    have h := mass_with_hole (size T φ) i
    rw [size_total,ht] at h
    linarith only [hp i,hp (i+1),h]
  constructor
  · intro i
    linarith only [hr,hn,hmin i]
  intro i
  have u (j : Fin 5) :
      size (R ∪ T) φ j = size R φ j + size T φ j := sum_union hx
  have v : pairMass (size (R ∪ T) φ) i = pairMass (size R φ) i + pairMass (size T φ) i := by
    unfold pairMass
    rw [u,u]
    ring
  rw [v]
  constructor
  · unfold pairMass
    linarith only [hmin (i+1),hmin (i+3),size_nonneg R φ (i+1),size_nonneg R φ (i+3)]
  · linarith only [pair_le_total R φ i,hp i,hR]

lemma best_extension [DecidableEq V] (T : Finset V) (ψ : V → Fin 5) (B : Net V) :
    ∃ φ : V → Fin 5, (∀ v ∈ T, φ v = ψ v) ∧ size T φ = size T ψ ∧
      ∀ v ∉ T, ∀ j, hood (weight T φ B v) j ≤ hood (weight T φ B v) (φ v) := by
  have hbest (v : V) : ∃ i : Fin 5,
      ∀ j, hood (weight T ψ B v) j ≤ hood (weight T ψ B v) i := by
    obtain ⟨i,_,hi⟩ := exists_max_image univ (hood (weight T ψ B v)) univ_nonempty
    exact ⟨i,fun j ↦ hi j (mem_univ _)⟩
  choose b hb using hbest
  let φ : V → Fin 5 := fun v ↦ if v ∈ T then ψ v else b v
  have h (v : V) (hv : v ∈ T) : φ v = ψ v := if_pos hv
  have cong (a : V → ℚ) : pile T φ a = pile T ψ a := by
    funext i
    unfold pile
    refine sum_congr rfl fun v hv ↦ ?_
    rw [h v hv]
  refine ⟨φ,h,cong _,fun v hv j ↦ ?_⟩
  have h' : φ v = b v := if_neg hv
  unfold weight
  rw [h',cong]
  exact hb v j

lemma extend [Fintype V] [DecidableEq V] (B : Net V) (T : Finset V) (ψ : V → Fin 5)
    (n : ℚ) (hn : 0 < n) (hn' : (Fintype.card V : ℚ) = n)
    (hlarge : 49*n ≤ 50*(T.card : ℚ))
    (hp : ∀ i, pairMass (size T ψ) i ≤ 2*n/5)
    (hadj : ∀ u ∈ T, ∀ v ∈ T, B.e u v ≠ 0 → side (ψ u) (ψ v) = 1) :
    ∃ g : V → ℚ, (∀ v, 0 ≤ g v ∧ g v ≤ 1) ∧
      (∑ v, g v) = n/2 ∧ (∑ v, ∑ w, arrow B g v w) ≤ n^2/25 := by
  let O := univ \ T
  let R := O.filter (fun u ↦ 6*n/25 < ∑ v ∈ T, B.e u v)
  let L := O \ R
  have hO : O ∪ T = univ := sdiff_union_of_subset (subset_univ _)
  have hR : R ⊆ O := filter_subset _ _
  have hL : L ∪ R = O := sdiff_union_of_subset hR
  have hOT : Disjoint O T := sdiff_disjoint
  have hLR : Disjoint L R := sdiff_disjoint
  have hRT := Disjoint.mono_left hR hOT
  have hLT : Disjoint L T := Disjoint.mono_left sdiff_subset hOT
  have hLK : Disjoint L (R ∪ T) := disjoint_union_right.mpr ⟨hLR,hLT⟩
  have hU : L ∪ (R ∪ T) = univ := by rw [← union_assoc, hL,hO]
  have cO : (O.card : ℚ) + T.card = n := by
    rw [← Nat.cast_add,← card_union_of_disjoint hOT,hO,card_univ,hn']
  have cL : (L.card : ℚ) + R.card = O.card := by
    rw [← Nat.cast_add,← card_union_of_disjoint hLR,hL]
  have cK : ((R ∪ T).card : ℚ) = n-L.card := by
    rw [card_union_of_disjoint hRT,Nat.cast_add]
    linarith only [cO,cL]
  have h64 : 50*(O.card : ℚ) ≤ n := by linarith only [hlarge,cO]
  have r64 : 50*(R.card : ℚ) ≤ n := by
    linarith only [h64,cL,show (0:ℚ) ≤ L.card by positivity]
  have lO : (L.card : ℚ) ≤ O.card := by
    linarith only [cL,show (0:ℚ) ≤ R.card by positivity]
  obtain ⟨φ,hφ,hsize,hbest⟩ := best_extension T ψ B
  rw [← hsize] at hp
  obtain ⟨ht,hp'⟩ := size_bounds (l:=(L.card : ℚ)) hn h64
    (show (T.card : ℚ) = n-O.card by linarith only [cO])
    (show (R.card : ℚ) = O.card-(L.card : ℚ) by linarith only [cL]) hRT hp
  refine realize B L (R ∪ T) n O.card hn lO h64 hLK hU cK φ ?_ ?_ hp'
  · intro u hu
    have hsmall : (∑ v ∈ T, B.e u v) ≤ 6*n/25 := by
      by_contra! hh
      exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,hh⟩)
    have hR' : (∑ v ∈ R, B.e u v) ≤ (R.card : ℚ) := by
      simpa using sum_le_sum (s:=R) (fun v _ ↦ (B.bounds u v).2)
    rw [sum_union hRT]
    linarith only [hsmall,hR',cL]
  · refine paid B φ T R n hn r64 hRT ht ?_ ?_ ?_
    · intro u hu v hv h
      rw [hφ u hu,hφ v hv]
      exact hadj u hu v hv h
    · intro u hu
      exact (mem_filter.mp hu).2.le
    · intro u hu
      exact hbest u (fun hv ↦ disjoint_left.mp hRT hu hv)

/-- In a counterexample the union of each two nonconsecutive classes
is small, because it is independent. -/
lemma from_independence [Fintype V] (G : SimpleGraph V) (T : Finset V) (φ : V → Fin 5)
    (hc : ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → φ u+1=φ v ∨ φ v+1=φ u)
    (ha : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (i : Fin 5) :
    pairMass (size T φ) i ≤ 2*(Fintype.card V : ℚ)/5 := by
  let S := T.filter (fun v ↦ φ v = i+1 ∨ φ v = i+3)
  have algebra : ∀ a b k : Fin 5, (a = k+1 ∨ a = k+3) → (b = k+1 ∨ b = k+3) →
      ¬(a+1=b ∨ b+1=a) := by decide
  have hs : G.IsIndepSet (S : Set V) := by
    intro u hu v hv _ huv
    obtain ⟨hut,hu'⟩ := mem_filter.mp (show u ∈ S from hu)
    obtain ⟨hvt,hv'⟩ := mem_filter.mp (show v ∈ S from hv)
    exact algebra _ _ i hu' hv' (hc u hut v hvt huv)
  have hcard := ha S hs
  rw [Set.ncard_coe_finset] at hcard
  have hx : pairMass (size T φ) i = (S.card : ℚ) := by
    unfold pairMass size pile
    rw [← sum_add_distrib]
    unfold S
    rw [← sum_boole]
    refine sum_congr rfl fun v _ ↦ ?_
    have ax : ∀ j k : Fin 5, ((if j = k+1 then (1:ℚ) else 0) +
        (if j = k+3 then 1 else 0)) = (if j = k+1 ∨ j = k+3 then 1 else 0) := by decide +kernel
    exact ax _ _
  have hq : 5*(S.card : ℚ) < 2*(Fintype.card V : ℚ) := by exact_mod_cast hcard
  linarith only [hx,hq]

/-- Delete at most one vertex in 50 and map the remaining graph to a
pentagon. Arbitrary adjacencies incident to the deleted vertices are allowed. -/
theorem close_to_pentagon [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (T : Finset V) (φ : V → Fin 5) (hlarge : 49*Fintype.card V ≤ 50*T.card)
    (hc : ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → φ u+1=φ v ∨ φ v+1=φ u) :
    ∃ W : Set V, 2 * W.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce W).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  by_contra! hbad
  have ha := OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.five_mul_indep_lt_two_mul_card G hG hbad
  have hn : 0 < (Fintype.card V : ℚ) := by
    have h := ha ∅ (by simp [SimpleGraph.IsIndepSet])
    have hm : 0 < Fintype.card V := by omega
    exact_mod_cast hm
  let B : Net V := {
    e := fun u v ↦ if G.Adj u v then 1 else 0
    bounds := by intro u v; split <;> norm_num
    sym := by
      intro u v
      by_cases h : G.Adj u v
      · rw [if_pos h,if_pos h.symm]
      · rw [if_neg h,if_neg (fun e ↦ h (SimpleGraph.Adj.symm e))]
    tri := by
      intro u v w
      by_cases uv : G.Adj u v
      · by_cases uw : G.Adj u w
        · have vw : ¬G.Adj v w := fun h ↦
            OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.not_adj_of_cliqueFree_three hG uv h uw
          exact Or.inr (Or.inr (if_neg vw))
        · exact Or.inr (Or.inl (if_neg uw))
      · exact Or.inl (if_neg uv)
  }
  have hadj (u : V) (hu : u ∈ T) (v : V) (hv : v ∈ T) (h : B.e u v ≠ 0) :
      side (φ u) (φ v) = 1 := by
    have e : G.Adj u v := by
      by_contra he
      exact h (if_neg he)
    exact if_pos (hc u hu v hv e)
  have hq : 49*(Fintype.card V : ℚ) ≤ 50*(T.card : ℚ) := by exact_mod_cast hlarge
  obtain ⟨g,hbox,hm,hcost⟩ := extend B T φ _ hn rfl hq
    (from_independence G T φ hc ha) hadj
  apply (show ¬ ∃ W : Set V, 2 * W.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce W).edgeSet.ncard ≤ Fintype.card V ^ 2 from
        fun ⟨W,hw,he⟩ ↦ (hbad W hw).not_ge he)
  apply OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.fractional_sparse_half_half G g hbox hm.ge
  have he (u v : V) : arrow B g u v = if G.Adj u v then g u * g v else 0 := by
    simp [arrow,B,ite_mul]
  simp only [he] at hcost
  linarith only [hcost]

end PentagonalCore

open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace HighCycle
variable {V : Type}

/-- In the absence of a high pentagon, the points two steps from each
fixed point in H form an independent set. Two such sets suffice. -/
lemma high_walk [Fintype V] (G : SimpleGraph V) (hf : G.CliqueFree 3)
    (ha : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (H : Finset V) (hh : 107*Fintype.card V < 125*H.card)
    (x : V) (hx : x ∈ H) (hx' : 991*Fintype.card V ≤ 2500*(G.neighborSet x).ncard)
    (hd : ∀ x ∈ H, 3*Fintype.card V ≤ 8*(G.neighborSet x).ncard) :
    ∃ a : Fin 5 → V, (∀ i, G.Adj (a i) (a (i+1))) ∧ ∀ i, a i ∈ H := by
  classical
  by_contra! hno
  let S (x : V) := H.filter (fun z ↦ ∃ w ∈ H, G.Adj x w ∧ G.Adj w z)
  have indep (x : V) (hx : x ∈ H) : G.IsIndepSet (S x : Set V) := by
    intro u hu v hv _ huv
    obtain ⟨hu',y,hy,hxy,hyu⟩ := mem_filter.mp (show u ∈ S x from hu)
    obtain ⟨hv',z,hz,hxz,hzv⟩ := mem_filter.mp (show v ∈ S x from hv)
    let a : Fin 5 → V := ![x,y,u,v,z]
    have h1 : ∀ i, G.Adj (a i) (a (i+1)) := by
      intro i
      fin_cases i
      · exact hxy
      · exact hyu
      · exact huv
      · exact hzv.symm
      · exact hxz.symm
    obtain ⟨i,hi⟩ := hno a h1
    apply hi
    fin_cases i
    · exact hx
    · exact hy
    · exact hu'
    · exact hv'
    · exact hz
  have edge : ∃ y ∈ H, G.Adj x y := by
    by_contra! h
    have hsub : univ.filter (G.Adj x) ⊆ univ \ H := by
      intro v hv
      exact mem_sdiff.mpr ⟨mem_univ _,fun he ↦ h v he (mem_filter.mp hv).2⟩
    have hc := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ H),card_univ,← ncard_neighborSet_eq_card_filter] at hc
    have hsize := card_le_univ H
    omega
  obtain ⟨y,hy,hxy⟩ := edge
  have h1 := ha (S x) (indep x hx)
  have h2 := ha (S y) (indep y hy)
  rw [Set.ncard_coe_finset] at h1 h2
  have escape : ∃ z ∈ H, z ∉ S x ∧ z ∉ S y := by
    by_contra! h
    have sub : H ⊆ S x ∪ S y := by
      intro z hz
      exact mem_union.mpr (or_iff_not_imp_left.mpr (h z hz))
    have hb := (card_le_card sub).trans (card_union_le _ _)
    omega
  obtain ⟨z,hz,hzx,hzy⟩ := escape
  let N (u : V) := univ.filter (G.Adj u)
  have hN (u : V) : (N u).card = (G.neighborSet u).ncard :=
    (ncard_neighborSet_eq_card_filter G u).symm
  have dis : Disjoint (N x) (N y) := by
    refine disjoint_left.mpr fun w hw hw' ↦ ?_
    exact not_adj_of_cliqueFree_three hf hxy (mem_filter.mp hw').2 (mem_filter.mp hw).2
  have sub : (N x ∪ N y) ∩ N z ⊆ univ \ H := by
    intro w hw
    obtain ⟨hw₁,hw₂⟩ := mem_inter.mp hw
    have hwz := (mem_filter.mp hw₂).2.symm
    refine mem_sdiff.mpr ⟨mem_univ _,fun h ↦ ?_⟩
    rcases mem_union.mp hw₁ with h'|h'
    · exact hzx (mem_filter.mpr ⟨hz,w,h,(mem_filter.mp h').2,hwz⟩)
    · exact hzy (mem_filter.mpr ⟨hz,w,h,(mem_filter.mp h').2,hwz⟩)
  have h3 := card_le_card sub
  rw [card_sdiff_of_subset (subset_univ H),card_univ] at h3
  have h4 := card_union_add_card_inter (N x ∪ N y) (N z)
  rw [card_union_of_disjoint dis,hN,hN,hN] at h4
  have h5 := card_le_univ ((N x ∪ N y) ∪ N z)
  have h6 := card_le_univ H
  have h7 := hd x hx
  have h8 := hd y hy
  have h9 := hd z hz
  omega

lemma top_walk [Fintype V] (G : SimpleGraph V) (hf : G.CliqueFree 3)
    (ha : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (he : 991*(Fintype.card V)^2 ≤ 5000*G.edgeSet.ncard) :
    ∃ a : Fin 5 → V, (∀ i, G.Adj (a i) (a (i+1))) ∧
      15*Fintype.card V ≤ 8*(∑ i, (G.neighborSet (a i)).ncard) ∧
      ∀ b : Fin 5 → V, (∀ i, G.Adj (b i) (b (i+1))) →
        (∑ i, (G.neighborSet (b i)).ncard) ≤ ∑ i, (G.neighborSet (a i)).ncard := by
  classical
  let n := Fintype.card V
  let d (v : V) := (G.neighborSet v).ncard
  have hn : 0 < n := by
    have h := ha ∅ (by simp [SimpleGraph.IsIndepSet])
    unfold n
    omega
  let H := univ.filter (fun v ↦ 3*n ≤ 8*d v)
  have hstep (v : V) : 40*d v < 15*n + (if v ∈ H then n else 0) := by
    by_cases h : v ∈ H
    · rw [if_pos h]
      have hc : 5*d v < 2*n := deg_lt_two_fifths_of_alpha G hf ha v
      omega
    · rw [if_neg h]
      have hx : ¬3*n ≤ 8*d v := fun x ↦ h (mem_filter.mpr ⟨mem_univ _,x⟩)
      omega
  have ne : (univ : Finset V).Nonempty := card_pos.mp (by rw [card_univ]; exact hn)
  have hs := sum_lt_sum_of_nonempty ne (fun v _ ↦ hstep v)
  have hd : 2*G.edgeSet.ncard = ∑ v, d v := two_mul_edgeSet_ncard G
  have hH : (∑ v, if v ∈ H then n else 0) = H.card*n := by
    rw [← sum_filter]
    simp
  rw [← mul_sum,← hd,sum_add_distrib,hH,sum_const,card_univ,smul_eq_mul] at hs
  have hh : 107*n < 125*H.card := by
    by_contra! h
    have h' := Nat.mul_le_mul_right n h
    change 40*(2*G.edgeSet.ncard) < n*(15*n) + H.card*n at hs
    change 991*n^2 ≤ 5000*G.edgeSet.ncard at he
    linarith only [h',hs,he]
  obtain ⟨x,_,hmax⟩ := exists_max_image univ d ne
  have hx : 991*n ≤ 2500*d x := by
    have hm := sum_le_sum (s:=univ) (fun v hv ↦ hmax v hv)
    rw [← hd,sum_const,card_univ,smul_eq_mul] at hm
    change 991*n^2 ≤ 5000*G.edgeSet.ncard at he
    change 2*G.edgeSet.ncard ≤ n*d x at hm
    apply Nat.le_of_mul_le_mul_left _ hn
    linarith only [he,hm]
  have hxH : x ∈ H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  obtain ⟨a,hadj,hhigh⟩ := high_walk G hf ha H hh x hxH hx (fun x hx ↦ (mem_filter.mp hx).2)
  let W := (univ : Finset (Fin 5 → V)).filter (fun a ↦ ∀ i, G.Adj (a i) (a (i+1)))
  have hw : a ∈ W := mem_filter.mpr ⟨mem_univ _,hadj⟩
  obtain ⟨b,hb,hbest⟩ := exists_max_image W (fun a ↦ ∑ i, d (a i)) ⟨a,hw⟩
  refine ⟨b,(mem_filter.mp hb).2,?_,fun c hc ↦ hbest c (mem_filter.mpr ⟨mem_univ _,hc⟩)⟩
  have hs' := sum_le_sum (s:=univ) (fun i _ ↦ (mem_filter.mp (hhigh i)).2)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum] at hs'
  change 15*n ≤ 8*(∑ i, d (b i))
  linarith only [hs', hbest a hw]

end HighCycle

namespace HighCycle
variable {V : Type}

lemma unfold_five (f : Fin 5 → ℕ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp only [Fin.sum_univ_succ, univ_eq_empty, sum_empty, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + f 4))) = _
  omega

/-- For each i, losing the contact at both i+2 and i+3 leaves
at most one contact, unless this point can replace i. -/
lemma contact_rows (b : Fin 5 → Bool)
    (hb : ∀ i : Fin 5, b i = true → b (i+1) ≠ true) :
    (∀ i : Fin 5, (∑ j, (b j).toNat) ≤
      1 + (b (i+2)).toNat + (b (i+3)).toNat + (b (i+1) && b (i+4)).toNat) ∧
      (∑ i : Fin 5, (b (i+1) && b (i+4)).toNat) ≤ 1 := by
  have tab : ∀ a₀ a₁ a₂ a₃ a₄ : Bool,
      let f : Fin 5 → Bool := ![a₀,a₁,a₂,a₃,a₄]
      let s (i : Fin 5) := (f (i+1) && f (i+4)).toNat
      (∀ i, f i = true → f (i+1) ≠ true) →
      (∀ i, a₀.toNat+a₁.toNat+a₂.toNat+a₃.toNat+a₄.toNat ≤
        1+(f (i+2)).toNat+(f (i+3)).toNat+s i) ∧
      s 0+s 1+s 2+s 3+s 4 ≤ 1 := by decide +kernel
  have bf : ![b 0,b 1,b 2,b 3,b 4] = b := by
    funext i
    fin_cases i <;> rfl
  have ht := tab (b 0) (b 1) (b 2) (b 3) (b 4)
  dsimp only at ht
  rw [bf] at ht
  simp only [unfold_five]
  exact ht hb

lemma exchange [Fintype V] (G : SimpleGraph V) (a : Fin 5 → V)
    (h : ∀ i, G.Adj (a i) (a (i+1)))
    (hmax : ∀ b : Fin 5 → V, (∀ i, G.Adj (b i) (b (i+1))) →
        (∑ i, (G.neighborSet (b i)).ncard) ≤ ∑ i, (G.neighborSet (a i)).ncard)
    (i : Fin 5) (v : V) (h1 : G.Adj (a (i+1)) v) (h4 : G.Adj (a (i+4)) v) :
    (G.neighborSet v).ncard ≤ (G.neighborSet (a i)).ncard := by
  classical
  let d (x : V) := (G.neighborSet x).ncard
  let b (j : Fin 5) := if j = i then v else a j
  have hb : ∀ j, G.Adj (b j) (b (j+1)) := by
    intro j
    unfold b
    by_cases hj : j = i
    · subst j
      have hne : ∀ k : Fin 5, k+1 ≠ k := by decide
      rw [if_pos rfl,if_neg (hne i)]
      exact h1.symm
    rw [if_neg hj]
    by_cases he : j+1 = i
    · rw [if_pos he]
      have hx : j = i+4 := (by decide : ∀ k l : Fin 5, k+1=l → k=l+4) j i he
      rw [hx]
      exact h4
    · rw [if_neg he]
      exact h j
  have eq (j : Fin 5) : d (b j) + (if j=i then d (a i) else 0) =
      d (a j) + (if j=i then d v else 0) := by
    by_cases he : j=i <;> simp [b, he, add_comm]
  have hh := sum_congr (show (univ : Finset (Fin 5)) = univ from rfl) (fun j _ ↦ eq j)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] at hh
  have hm : (∑ j, d (b j)) ≤ ∑ j, d (a j) := hmax b hb
  change d v ≤ d (a i)
  omega

end HighCycle

namespace HighCycle
variable {V : Type}

lemma sum_defect [Fintype V] (G : SimpleGraph V)
    (hd : ∀ v, 5*(G.neighborSet v).ncard < 2*Fintype.card V) :
    (∑ v, (2*Fintype.card V-5*(G.neighborSet v).ncard)) +
        10*G.edgeSet.ncard = 2*(Fintype.card V)^2 := by
  classical
  have h : (∑ v, ((2*Fintype.card V - 5*(G.neighborSet v).ncard) +
      5*(G.neighborSet v).ncard)) = ∑ _ : V, 2*Fintype.card V :=
    sum_congr rfl (fun v _ ↦ Nat.sub_add_cancel (hd v).le)
  rw [sum_add_distrib,← mul_sum,← two_mul_edgeSet_ncard G,sum_const,card_univ,smul_eq_mul] at h
  linarith only [h]

lemma cycle_defect [Fintype V] (G : SimpleGraph V) (a : Fin 5 → V)
    (hd : ∀ v, 5*(G.neighborSet v).ncard < 2*Fintype.card V) :
    (∑ i, (2*Fintype.card V - 5*(G.neighborSet (a i)).ncard)) =
       5*(2*Fintype.card V - ∑ i, (G.neighborSet (a i)).ncard) := by
  have h : (∑ i, ((2*Fintype.card V-5*(G.neighborSet (a i)).ncard) +
      5*(G.neighborSet (a i)).ncard)) = ∑ _ : Fin 5, 2*Fintype.card V :=
    sum_congr rfl (fun i _ ↦ Nat.sub_add_cancel (hd (a i)).le)
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  omega

lemma defect_transfer (n p D : ℕ) [Fintype V] (r : V → ℕ) (g : Fin 5 → ℕ)
    (m : V → Fin 5 → ℕ) (h1 : (∑ v, r v) = D)
    (h2 : (∑ i, g i) = 5*(2*n-p)) (h3 : ∀ i, 5*p ≤ 9*n + 5*(∑ v, m v i))
    (h4 : ∀ v, (∑ i, m v i) ≤ 1) (h5 : ∀ v i, m v i ≠ 0 → g i ≤ r v) :
    (2*n-p)*(5*p-9*n) ≤ D := by
  have row (v : V) : (∑ i, g i*m v i) ≤ r v := by
    calc
      _ ≤ ∑ i, r v * m v i := by
        refine sum_le_sum fun i _ ↦ ?_
        by_cases h : m v i = 0
        · rw [h]
          simp
        exact Nat.mul_le_mul_right _ (h5 v i h)
      _ = r v * ∑ i, m v i := (mul_sum _ _ _).symm
      _ ≤ r v := by simpa using Nat.mul_le_mul_left (r v) (h4 v)
  have hh := sum_le_sum (s:=univ) (fun v _ ↦ row v)
  rw [sum_comm,h1] at hh
  have col (i : Fin 5) : g i*(5*p-9*n) ≤ 5*(∑ v, g i*m v i) := by
    have h : 5*p - 9*n ≤ 5*(∑ v, m v i) := by have := h3 i; omega
    rw [← mul_sum]
    calc
      _ ≤ g i*(5*(∑ v, m v i)) := Nat.mul_le_mul_left _ h
      _ = _ := by ring
  have h := sum_le_sum (s:=univ) fun i _ ↦ col i
  rw [← sum_mul,h2, ← mul_sum,mul_assoc] at h
  omega

end HighCycle

namespace HighCycle
variable {V : Type}

/-- A quantitative inequality for a pentagon of maximum degree sum p.
The inequality also applies to low densities, where it may be vacuous. -/
lemma anchor_bound [Fintype V] (G : SimpleGraph V) (hf : G.CliqueFree 3)
    (ha : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (a : Fin 5 → V) (h : ∀ i, G.Adj (a i) (a (i+1)))
    (hmax : ∀ b : Fin 5 → V, (∀ i, G.Adj (b i) (b (i+1))) →
        (∑ i, (G.neighborSet (b i)).ncard) ≤ ∑ i, (G.neighborSet (a i)).ncard) :
    let p := ∑ i, (G.neighborSet (a i)).ncard
    (2*Fintype.card V-p)*(5*p-9*Fintype.card V) +
      10*G.edgeSet.ncard ≤ 2*(Fintype.card V)^2 := by
  classical
  let n := Fintype.card V
  let d (v : V) := (G.neighborSet v).ncard
  let p := ∑ i, d (a i)
  let r (v : V) := 2*n-5*d v
  let b (v : V) (i : Fin 5) := decide (G.Adj (a i) v)
  let m (v : V) (i : Fin 5) := (b v (i+1) && b v (i+4)).toNat
  have hd (v : V) : 5*d v < 2*n := deg_lt_two_fifths_of_alpha G hf ha v
  have hb (v : V) : ∀ i, b v i = true → b v (i+1) ≠ true := by
    intro i h1 h2
    exact not_adj_of_cliqueFree_three hf (h i) (of_decide_eq_true h2) (of_decide_eq_true h1)
  have hv (i : Fin 5) : (∑ v, (b v i).toNat) = d (a i) := by
    unfold d
    rw [ncard_neighborSet_eq_card_filter]
    have eq (v : V) : (b v i).toNat = if G.Adj (a i) v then 1 else 0 := by
      by_cases h' : G.Adj (a i) v <;> simp [b,h']
    simp [eq]
  have H3 (i : Fin 5) : 5*p ≤ 9*n + 5*(∑ v, m v i) := by
    have hc := sum_le_sum (s:=univ) fun v _ ↦ (contact_rows _ (hb v)).1 i
    rw [sum_comm] at hc
    simp only [sum_add_distrib,hv,sum_const,card_univ,smul_eq_mul,mul_one] at hc
    change p ≤ n + d (a (i+2)) + d (a (i+3)) + ∑ v, m v i at hc
    have h1 := hd (a (i+2))
    have h2 := hd (a (i+3))
    omega
  have H4 (v : V) : (∑ i, m v i) ≤ 1 := (contact_rows _ (hb v)).2
  have H5 (v : V) (i : Fin 5) (hi : m v i ≠ 0) : r (a i) ≤ r v := by
    have adj₁ : G.Adj (a (i+1)) v := by
      by_contra h'
      simp [m,b,h'] at hi
    have adj₄ : G.Adj (a (i+4)) v := by
      by_contra h'
      simp [m,b,h'] at hi
    have he : d v ≤ d (a i) := exchange G a h hmax i v adj₁ adj₄
    unfold r
    omega
  have hx := defect_transfer n p (∑ v, r v) r (fun i ↦ r (a i)) m rfl
    (cycle_defect G a hd) H3 H4 H5
  have hy : (∑ v, r v) + 10 * G.edgeSet.ncard = 2*n^2 := sum_defect G hd
  exact (Nat.add_le_add_right hx _).trans hy.le

lemma anchor_scalar {n p e : ℕ} (hn : 0 < n) (hp : 15*n ≤ 8*p) (ht : 50*p < 99*n)
    (h : (2*n-p)*(5*p-9*n)+10*e ≤ 2*n^2) : 5000*e < 991*n^2 := by
  have hp' : p ≤ 2*n := by omega
  have hp'' : 9*n ≤ 5*p := by omega
  have hu : 0 < 50*p - 91*n := by omega
  have hv : 0 < 99*n - 50*p := by omega
  have hpos := Nat.mul_pos hu hv
  zify [hp',hp'',show 91*n ≤ 50*p by omega,ht.le] at hpos h ⊢
  linarith only [hpos,h]

end HighCycle

namespace HighCycle
variable {V : Type}

/-- Large edge count forces the large induced pentagon mapping of the
preceding reduction if all independent sets have size below two fifths. -/
theorem dense_map [Fintype V] (G : SimpleGraph V) (hf : G.CliqueFree 3)
    (ha : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (he : 991*(Fintype.card V)^2 ≤ 5000*G.edgeSet.ncard) :
    ∃ (T : Finset V) (φ : V → Fin 5), 49*Fintype.card V ≤ 50*T.card ∧
      ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → φ u+1=φ v ∨ φ v+1=φ u := by
  have hn : 0 < Fintype.card V := by
    have h := ha ∅ (by simp [SimpleGraph.IsIndepSet])
    omega
  obtain ⟨a,h,hang,hbest⟩ := top_walk G hf ha he
  have hb := anchor_bound G hf ha a h hbest
  obtain ⟨T,φ,hφ,hs⟩ := OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R2.two_contacts G hf a h
  refine ⟨T,φ,?_,hφ⟩
  by_contra! ht
  have ht' : 50*(∑ i, (G.neighborSet (a i)).ncard) < 99*Fintype.card V := by omega
  exact he.not_gt (anchor_scalar hn hang ht' hb)

/-- The unconditional sparse-half density corollary. -/
theorem dense_half [Fintype V] (G : SimpleGraph V) (hf : G.CliqueFree 3)
    (he : 991*(Fintype.card V)^2 ≤ 5000*G.edgeSet.ncard) :
    ∃ W : Set V, 2 * W.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce W).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  by_contra! hbad
  have ha := OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.five_mul_indep_lt_two_mul_card G hf hbad
  obtain ⟨T,φ,ht,hφ⟩ := dense_map G hf ha he
  obtain ⟨W,hw,he'⟩ := PentagonalCore.close_to_pentagon G hf T φ ht hφ
  exact (hbad W hw).not_ge he'



end HighCycle

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R2_H2_R1_H2_R1.H1 := by
  intro V _ G hG h
  rcases h with he|⟨T,φ,hT,hφ⟩
  · exact HighCycle.dense_half G hG he
  · exact PentagonalCore.close_to_pentagon G hG T φ hT hφ
