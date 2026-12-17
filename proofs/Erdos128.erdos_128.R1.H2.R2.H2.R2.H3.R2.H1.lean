import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R2

/-
# Sparse halves with a large pentagonal induced subgraph

Write T for the given induced subgraph. If there is no sparse half,
two nonconsecutive classes together have fewer than 2n/5 vertices by
the independent-set theorem in the ancestor. Hence each class has
at least 9n/50 vertices.

Every vertex outside T with at most 6n/25 neighbours in T is included
in all ten occupations. Assign every remaining vertex to the class
maximizing its contacts with the two prescribed neighbouring classes.
The five pairs of full classes each allow two choices to complete the half.
Compared with the complete cyclic template, the missing side edges
pay for all additional edges, even within the newly assigned set.

The proof uses ordered pairs. Each missing side saves at least 5/64.
For a single vertex with contact vector w, the missing side count in T
bounds twice the cyclic sum of w(i)*w(i+1), by triangle-freeness.
The lemmas one_side and selected_row convert this to a bound for
additional edges to T. For edges between assigned vertices use a
common prescribed neighbouring class instead (shared_neighbour).
All probabilities and payments are exact rationals. The final rounding
and the independent-set bound use the ancestor reduction R1.H2.R2.H2.R2.

Background on five-cycle stability and random halves: Norin and Yepremyan,
arXiv 1311.5818. The argument below uses only the stated induced mapping,
with no minimum degree, edge count, or colouring hypothesis.
-/

open Finset

namespace PentagonalCore

variable {V : Type}

/- We count ordered pairs, using rational weights. The notation D for the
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

/- The ten profiles. Both orientations of k take k+1 and k+3 in full.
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

def tariff (i j : Fin 5) : ℚ := if i = j then 12/25 else 13/40

def correction (i j : Fin 5) (e : ℚ) : ℚ :=
  (1 - side i j) * tariff i j * e - (5/64) * side i j * (1 - e)

lemma correction_symm (i j : Fin 5) (e : ℚ) :
    correction i j e = correction j i e := by
  unfold correction tariff
  simp only [side_symm i j, eq_comm (a := i)]

/- The bounds for the one-point probabilities, and for occupation
products on sides and on non-sides, respectively. -/
set_option maxHeartbeats 1000000 in
lemma price_table : (∀ i : Fin 5, (mean fun q ↦ prof q (39/64) i) ≤ 21/40) ∧
    (∀ i j : Fin 5, side i j = 1 →
      5/64 ≤ mean fun q ↦ prof q (25/64) i * prof q (25/64) j) ∧
    (∀ i j : Fin 5, side i j = 0 →
      (mean fun q ↦ prof q (39/64) i * prof q (39/64) j) ≤ tariff i j) := by
  simp only [unfold_mean]
  decide +kernel

lemma prof_mean (z : Index → ℚ) (hz : ∀ q, z q ≤ 39/64) (i : Fin 5) :
    (mean fun q ↦ prof q (z q) i) ≤ 21/40 :=
  (mean_mono (fun q ↦ prof_mono q i (hz q))).trans (price_table.1 i)

/-- The mean edge cost minus its template counterpart is at most
its correction. On a prescribed side the correction records a saving. -/
lemma pair_mean (z : Index → ℚ) (hz : ∀ q, 25/64 ≤ z q ∧ z q ≤ 39/64)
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
  · have hl : 5/64 ≤ mean fun q ↦ prof q (z q) i * prof q (z q) j := by
      apply (price_table.2.1 i j h).trans
      apply mean_mono
      intro q
      exact mul_le_mul (prof_mono q i (hz q).1) (prof_mono q j (hz q).1)
        (prof_box q j (x:=25/64) (by norm_num)).1 (box q i)
    unfold correction
    rw [h]
    linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr he.2)]
  · have hu : (mean fun q ↦ prof q (z q) i * prof q (z q) j) ≤ tariff i j := by
      apply le_trans _ (price_table.2.2 i j h)
      apply mean_mono
      intro q
      exact mul_le_mul (prof_mono q i (hz q).2) (prof_mono q j (hz q).2)
        (box q j) (prof_box q i (x:=39/64) (by norm_num)).1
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

lemma fill_profiles {n l r : ℚ} (hn : 0 < n) (hl : 0 ≤ l) (hr : 64*r ≤ n)
    (x : Fin 5 → ℚ) (hx : (∑ i, x i) = n-l)
    (hp : ∀ i, 2*n/5-2*r ≤ pairMass x i ∧ pairMass x i ≤ 2*n/5+r-l) :
    ∃ z : Index → ℚ, (∀ q, 25/64 ≤ z q ∧ z q ≤ 39/64) ∧
      ∀ q, x (part q) * z q = n/2 - l - pairMass x q.1 := by
  let z : Index → ℚ := fun q ↦ (n/2 - l - pairMass x q.1) / x (part q)
  have info (q : Index) : 0 < x (part q) ∧
      25/64*x (part q) ≤ n/2-l-pairMass x q.1 ∧
      n/2-l-pairMass x q.1 ≤ 39/64*x (part q) := by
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
    fin_cases i <;> cases a <;> simp [prof,part]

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

lemma one_side {n T a d : ℚ} (hn : 0 < n) (ht : 9*n/50 ≤ T)
    (ha : a ≤ T) (hd : 0 ≤ d) (hda : d ≤ a) :
    (13/40)*n*d ≤ 5*a*d + (1/25)*n*(T-a) := by
  have h0 := mul_nonneg hn.le (sub_nonneg.mpr ha)
  by_cases h : 13*n/40 ≤ 5*a
  · linarith [mul_le_mul_of_nonneg_right h hd]
  have h1 := mul_nonneg (sub_nonneg.mpr (le_of_not_ge h))
      (sub_nonneg.mpr hda)
  have h2 := mul_le_mul_of_nonneg_left ht hn.le
  linarith only [h1,h2,sq_nonneg (2000*a - 73*n),sq_nonneg n]

lemma row_estimate {n ta tb a b c d u D : ℚ} (hn : 0 < n)
    (ht : 9*n/50 ≤ ta) (hs : 9*n/50 ≤ tb) (ha : a ≤ ta) (hb : b ≤ tb)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (hda : d ≤ a) (hcb : c ≤ b) (hp : 12*n/125 ≤ a+b)
    (hD : 2*((a+b)*u + a*d + b*c + c*d) ≤ D) :
    n*((12/25)*u + (13/40)*(c+d)) ≤
      (5/2)*D + (1/25)*n*(ta+tb-(a+b)) := by
  linarith only [one_side hn ht ha hd hda, one_side hn hs hb hc hcb,
    mul_le_mul_of_nonneg_right hp hu, mul_nonneg hc hd, hD]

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
      -(5/64) * (∑ u ∈ T, ∑ v ∈ T, without B φ u v) := by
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
    (f : Index → V → ℚ) (z : Index → ℚ) (hz : ∀ q, 25/64 ≤ z q ∧ z q ≤ 39/64)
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
    (f : Index → V → ℚ) (z : Index → ℚ) (hz : ∀ q, 25/64 ≤ z q ∧ z q ≤ 39/64)
    (hf : ∀ q u, u ∈ K → f q u = prof q (z q) (φ u))
    (hl : ∀ q u, u ∈ L → f q u = 1)
    (a : ℚ) (ha : ∀ u ∈ L, (∑ v ∈ K, B.e u v) ≤ a) :
    (mean fun q ↦ ∑ u ∈ L, ∑ v ∈ K, arrow B (f q) u v) ≤
      (L.card : ℚ) * ((21/40)*a) := by
  simp only [mean_sum]
  have h (u : V) (hu : u ∈ L) :
      (∑ v ∈ K, mean fun q ↦ arrow B (f q) u v) ≤ (21/40)*a := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (ha u hu) (show (0 : ℚ) ≤ 21/40 by norm_num))
    rw [mul_sum]
    refine sum_le_sum fun v hv ↦ ?_
    simp only [arrow,hl _ u hu,hf _ v hv,one_mul,mean_mul]
    rw [mul_comm (21/40 : ℚ)]
    exact mul_le_mul_of_nonneg_left (prof_mean z (fun q ↦ (hz q).2) _) (B.bounds u v).1
  simpa [nsmul_eq_mul] using (sum_le_sum (s:=L) h)

def spare (i j : Fin 5) := (1 - side i j) * tariff i j

lemma bill (i : Fin 5) (w : Fin 5 → ℚ) :
    (∑ j, w j * spare i j) =
      12/25 * w i + 13/40 * (w (i+2) + w (i+3)) := by
  have h : ∀ k : Fin 5, spare k k = 12/25 ∧ spare k (k+1) = 0 ∧
      spare k (k+2) = 13/40 ∧ spare k (k+3) = 13/40 ∧ spare k (k+4) = 0 := by
    decide +kernel
  obtain ⟨a,b,c,d,e⟩ := h i
  rw [wheel _ i]
  simp only [a,b,c,d,e]
  ring

lemma fee_row (B : Net V) (φ : V → Fin 5) (T : Finset V) (u : V) :
    (∑ v ∈ T, fee B φ u v) =
      12/25 * weight T φ B u (φ u) +
      13/40 * (weight T φ B u (φ u+2) + weight T φ B u (φ u+3)) -
      (5/64) * miss T φ B u := by
  have h (v : V) : fee B φ u v =
      B.e u v * spare (φ u) (φ v) -
        5/64 * (side (φ u) (φ v) - B.e u v * side (φ u) (φ v)) := by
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

lemma selected_row (B : Net V) (φ : V → Fin 5) (T : Finset V) (u : V)
    (n : ℚ) (hn : 0 < n) (ht : ∀ i, 9*n/50 ≤ size T φ i)
    (hd : 6*n/25 ≤ ∑ v ∈ T, B.e u v)
    (hi : ∀ j, hood (weight T φ B u) j ≤ hood (weight T φ B u) (φ u)) :
    n * (∑ v ∈ T, fee B φ u v) ≤
      (5/2) * (∑ v ∈ T, ∑ w ∈ T, without B φ v w) +
      (1/25-5/64)*n*miss T φ B u := by
  obtain ⟨hda,hcb,hp⟩ := best_sum _ _ hi
  have hb := missing_budget B φ T u
  rw [cycle_at _ (φ u)] at hb
  have hx : (∑ i, weight T φ B u i) = ∑ v ∈ T, B.e u v :=
    pile_total T φ _
  have hs : 12*n/125 ≤ weight T φ B u (φ u+4) + weight T φ B u (φ u+1) := by
    unfold hood at hp
    linarith only [hp,hx,hd]
  have h := row_estimate hn (ht (φ u+4)) (ht (φ u+1))
    (weight_bounds T φ B u _).2 (weight_bounds T φ B u _).2
    (weight_bounds T φ B u _).1 (weight_bounds T φ B u _).1
    (weight_bounds T φ B u _).1 hda hcb hs hb
  rw [fee_row]
  unfold miss hood
  linarith only [h]

lemma miss_at (T : Finset V) (φ : V → Fin 5) (B : Net V)
    (u : V) (k : Fin 5) (hk : k = φ u + 1 ∨ k = φ u + 4) :
    size T φ k - weight T φ B u k ≤ miss T φ B u := by
  unfold miss hood
  rcases hk with h|h
  · rw [h]
    linarith only [(weight_bounds T φ B u (φ u+4)).2]
  · rw [h]
    linarith only [(weight_bounds T φ B u (φ u+1)).2]

lemma shared_neighbour (T : Finset V) (φ : V → Fin 5) (B : Net V)
    (u v : V) (n : ℚ) (hn : 0 < n) (ht : ∀ i, 9*n/50 ≤ size T φ i) :
    n * fee B φ u v ≤ 2*(miss T φ B u + miss T φ B v) := by
  have hz := (side_box (φ u) (φ v)).1
  have h0 := (B.bounds u v).2
  have hm := add_nonneg (miss_nonneg T φ B u) (miss_nonneg T φ B v)
  have trivialFee : fee B φ u v ≤ 0 → n * fee B φ u v ≤
      2*(miss T φ B u + miss T φ B v) := by
    intro h
    exact (mul_nonpos_of_nonneg_of_nonpos hn.le h).trans (by linarith only [hm])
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
  have h := mul_le_mul_of_nonneg_left hf hn.le
  by_cases huv : φ u = φ v
  · have hm' : 2*(9*n/50) ≤ miss T φ B u + miss T φ B v := by
      unfold miss hood
      rw [huv]
      linarith only [ht (φ v+1),ht (φ v+4), no_double B φ T he (φ v+1),
        no_double B φ T he (φ v+4)]
    simp only [tariff,huv,if_true] at h
    linarith only [hn,hm',h]
  · have common : ∀ i j : Fin 5, side i j ≠ 1 →
        ∃ k : Fin 5, (k = i+1 ∨ k = i+4) ∧ (k = j+1 ∨ k = j+4) := by decide
    obtain ⟨k,hk,hk'⟩ := common (φ u) (φ v) hs
    have hm' : 9*n/50 ≤ miss T φ B u + miss T φ B v := by
      linarith only [ht k, no_double B φ T he k, miss_at T φ B u k hk, miss_at T φ B v k hk']
    simp only [tariff,huv,if_false] at h
    linarith only [hn,hm',h]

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

lemma total_shared (B : Net V) (φ : V → Fin 5) (T R : Finset V)
    (n : ℚ) (hn : 0 < n) (ht : ∀ i, 9*n/50 ≤ size T φ i) :
    n * (∑ u ∈ R, ∑ v ∈ R, fee B φ u v) ≤
    4*(R.card : ℚ)*(∑ u ∈ R, miss T φ B u) := by
  have hh := sum_le_sum (s:=R) (fun u _ ↦ sum_le_sum (s:=R) fun v _ ↦
    shared_neighbour T φ B u v n hn ht)
  have h : (∑ u ∈ R, ∑ v ∈ R, (miss T φ B u + miss T φ B v)) =
      2*(R.card : ℚ)*(∑ v ∈ R, miss T φ B v) := by
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    ring
  simp only [← mul_sum] at hh
  rw [h] at hh
  linarith only [hh]

lemma pay_scalar (n r D M a b c : ℚ) (hn : 0 < n) (hr : 64*r ≤ n)
    (hd : 0 ≤ D) (hm : 0 ≤ M) (ha : a = -(5/64)*D)
    (hb : n*b ≤ r*((5/2)*D)+(1/25-5/64)*n*M) (hc : n*c ≤ 4*r*M) :
    c + 2*b + a ≤ 0 := by
  have h1 := mul_nonneg (show 0 ≤ 5/64*n - 5*r by linarith) hd
  have h2 := mul_nonneg (show 0 ≤ 2*(5/64-1/25)*n - 4*r by linarith) hm
  apply nonpos_of_mul_nonpos_right _ hn
  rw [ha]
  linarith only [h1,h2,hb,hc]

lemma paid [DecidableEq V] (B : Net V) (φ : V → Fin 5) (T R : Finset V)
    (n : ℚ) (hn : 0 < n) (hr : 64*(R.card : ℚ) ≤ n) (hRT : Disjoint R T)
    (ht : ∀ i, 9*n/50 ≤ size T φ i)
    (hadj : ∀ u ∈ T, ∀ v ∈ T, B.e u v ≠ 0 → side (φ u) (φ v) = 1)
    (hd : ∀ u ∈ R, 6*n/25 ≤ ∑ v ∈ T, B.e u v)
    (hi : ∀ u ∈ R, ∀ j, hood (weight T φ B u) j ≤ hood (weight T φ B u) (φ u)) :
    (∑ u ∈ R ∪ T, ∑ v ∈ R ∪ T, fee B φ u v) ≤ 0 := by
  rw [union_square R T hRT _ (fee_sym B φ)]
  have D0 : 0 ≤ ∑ u ∈ T, ∑ v ∈ T, without B φ u v :=
    sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦
      mul_nonneg (side_box _ _).1 (sub_nonneg.mpr (B.bounds u v).2)
  have D1 : 0 ≤ ∑ u ∈ R, miss T φ B u :=
    sum_nonneg fun u _ ↦ miss_nonneg T φ B u
  have row := sum_le_sum (s:=R) fun u hu ↦ selected_row B φ T u n hn ht (hd u hu) (hi u hu)
  rw [← mul_sum, sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at row
  exact pay_scalar _ _ _ _ _ _ _ hn hr D0 D1 (ordinary_exact B φ T hadj) row
    (total_shared B φ T R n hn ht)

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

lemma low_scalar (n l r : ℚ) (hn : 0 < n) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : 64*r ≤ n) :
    l^2 + 2*(l*(21/40*(6*n/25+r-l))) +
      (n^2/25-7*n*l/25+6*l^2/25) ≤ n^2/25 := by
  have h : 0 ≤ 7*n/50 - 21/40*(6*n/25+r) - (31/50-21/40)*l := by
    linarith
  linarith only [mul_nonneg hl h]

lemma all_mean [DecidableEq V] (B : Net V) (L K : Finset V)
    (n r : ℚ) (hn : 0 < n) (hlr : (L.card : ℚ) ≤ r) (hr : 64*r ≤ n)
    (hLK : Disjoint L K) (φ : V → Fin 5)
    (hd : ∀ u ∈ L, (∑ v ∈ K, B.e u v) ≤ 6*n/25+r-L.card)
    (hfees : (∑ u ∈ K, ∑ v ∈ K, fee B φ u v) ≤ 0)
    (f : Index → V → ℚ) (z : Index → ℚ)
    (hz : ∀ q, 25/64 ≤ z q ∧ z q ≤ 39/64)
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
    (n r : ℚ) (hn : 0 < n) (hlr : (L.card : ℚ) ≤ r) (hr : 64*r ≤ n)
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
    (hn : 0 < n) (hr : 64*r ≤ n) (ht : (T.card : ℚ) = n-r)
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
    (hlarge : 63*n ≤ 64*(T.card : ℚ))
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
  have h64 : 64*(O.card : ℚ) ≤ n := by linarith only [hlarge,cO]
  have r64 : 64*(R.card : ℚ) ≤ n := by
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

/-- Delete at most one vertex in 64 and map the remaining graph to a
pentagon. Arbitrary adjacencies incident to the deleted vertices are allowed. -/
theorem close_to_pentagon [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (T : Finset V) (φ : V → Fin 5) (hlarge : 63*Fintype.card V ≤ 64*T.card)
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
  have hq : 63*(Fintype.card V : ℚ) ≤ 64*(T.card : ℚ) := by exact_mod_cast hlarge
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

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R2.H1 := by
  intro V _ G h T φ ht hc
  exact PentagonalCore.close_to_pentagon G h T φ ht hc
