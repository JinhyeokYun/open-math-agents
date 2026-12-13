import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1_H3_R1
import Mathlib

-- Credit: @JinhyeokYun
/-
A violation at a fixed pattern forces many signed correlations at a single
higher order. Pairing two rows makes all tuple contributions nonnegative,
so the loss from repetitions can be bounded before retaining distinct sites.
-/
namespace OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1
open Finset Filter
open scoped Classical Topology

/-- Repetitions of a single biased centered product force an aggregate
lower bound at one prescribed order, without repeated positions. -/
def H1 : Prop := ∀ (X B m s : ℕ) (S : Finset ℕ) (η : ℝ) (f : ℕ → ℕ → ℝ),
  0 < X → 2 ≤ s → B ≤ s → m.factorial ∣ s →
  S ⊆ range B → S.Nonempty → S.card ≤ m →
  0 < η → 100 ≤ (s:ℝ)*η^4 →
  (∀ n a, |f n a| ≤ 1) →
  (∀ i < s^3, η*X ≤ ∑ n ∈ range X, ∏ a ∈ S, f n (B*i+a)) →
    (s:ℝ)^(s/m) * (X:ℝ)^2 <
      ∑ U ∈ (range (s^4)).powersetCard (2*s), (∑ n ∈ range X, ∏ a ∈ U, f n a)^2

/-- A single order of centered moments, summed over all subsets
of a consecutive window. The empirical center uses a fixed dilation. -/
def H2 : Prop := ∀ L : ℕ, ∃ u : ℕ, L ≤ u ∧ 1 ≤ u ∧
  let Smooth (T n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p^u ≤ T
  ∀ m M : ℕ, 0 < m → ∃ s : ℕ, M ≤ s ∧ m.factorial ∣ s ∧
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0 < q → ∀ᶠ T : ℕ in atTop,
      let d : ℝ := (((range (q*T)).filter fun n => Smooth T (n+1)).card:ℝ) / (q*T:ℕ)
      (∑ U ∈ (range (s^4)).powersetCard (2*s),
        (∑ n ∈ range X, ∏ a ∈ U, ((if Smooth X (n+1+a) then (1:ℝ) else 0) - d))^2)
      ≤ (s:ℝ)^(s/m) * (X:ℝ)^2

theorem extract_strong (X : ℕ) (A : Finset ℕ) {d δ : ℝ} (hd : 0≤d) (P : ℕ → ℕ → Prop)
    (fail : (((range X).filter fun n => ∀ a∈A, P n a).card : ℝ) > (d+δ)^A.card * X) :
    ∃ S ⊆ A, S.Nonempty ∧ δ^S.card * X <
      ∑ n ∈ range X, ∏ a ∈ S, ((if P n a then (1:ℝ) else 0) - d) := by
  let f (n a : ℕ) := (if P n a then (1:ℝ) else 0) - d
  by_contra! bad
  apply fail.not_ge
  calc
    _ = ∑ n ∈ range X, ∏ a ∈ A, (f n a + d) := by
      simp only [f,sub_add_cancel,prod_boole,sum_boole]
    _ = ∑ S∈A.powerset, (∑ n∈range X, ∏ a∈S, f n a)*d^(A \ S).card := by
      simp only [Finset.prod_add,prod_const,sum_mul]
      exact sum_comm
    _ ≤ ∑ S∈A.powerset, (δ^S.card*X)*d^(A \ S).card := by
      refine sum_le_sum ?_
      intro S hs
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hd _)
      by_cases ne:S.Nonempty
      · exact bad S (mem_powerset.mp hs) ne
      rw [not_nonempty_iff_eq_empty.mp ne]
      simp
    _ = (d+δ)^A.card * X := by
      have e := Finset.prod_add (fun _ : ℕ => δ) (fun _ => d) A
      simp only [prod_const,add_comm δ d] at e
      rw [e,sum_mul]
      exact sum_congr rfl fun _ _ => by ring

theorem extract (X : ℕ) (A : Finset ℕ) {d δ : ℝ} (hd : 0≤d) (_hd1 : d≤1)
    (hp : 0<δ) (P : ℕ → ℕ → Prop)
    (fail : (((range X).filter fun n => ∀ a∈A, P n a).card : ℝ) > (d+δ)^A.card * X) :
    ∃ S ⊆ A, S.Nonempty ∧ (δ^A.card / (2:ℝ)^A.card) * X <
      ∑ n ∈ range X, ∏ a ∈ S, ((if P n a then (1:ℝ) else 0) - d) := by
  have hu : δ≤1 := by
    by_contra! h
    apply fail.not_ge
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith)))
    exact_mod_cast (card_filter_le _ _).trans (card_range X).le
  obtain ⟨S,sub,ne,big⟩ := extract_strong X A hd P fail
  refine ⟨S,sub,ne,lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (by positivity)) big⟩
  exact (div_le_self (pow_nonneg hp.le _) (one_le_pow₀ (by norm_num))).trans
    (pow_le_pow_of_le_one hp.le hu (card_le_card sub))


theorem slide (g : ℕ → ℝ) (bound : ∀ n, |g n| ≤ 1) (X h : ℕ) :
    (∑ n ∈ range X, g n) ≤ (∑ n ∈ range X, g (h+n)) + 2*h := by
  have start : ∑ n ∈ range h, g n ≤ (h:ℝ) := by
    simpa using sum_le_sum (s := range h) (fun n _ => (abs_le.mp (bound n)).2)
  have last : -(h:ℝ) ≤ ∑ n ∈ range h, g (X+n) := by
    simpa using sum_le_sum (s := range h) (fun n _ => (abs_le.mp (bound (X+n))).1)
  have eq := sum_range_add g X h
  rw [Nat.add_comm X, sum_range_add] at eq
  linarith

theorem move (S : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (small : ∀ n a, |f n a| ≤ 1) (shift : ∀ h n a, f (h+n) a = f n (h+a))
    {η : ℝ} {X H : ℕ} (cost : 2*(H:ℝ) ≤ η*X)
    (freq : 2*η*X < ∑ n ∈ range X, ∏ a ∈ S, f n a)
    (h : ℕ) (hh : h ≤ H) :
    η*X ≤ ∑ n ∈ range X, ∏ a ∈ S, f n (h+a) := by
  let g := fun n => ∏ a ∈ S, f n a
  have gb : ∀ n, |g n| ≤ 1 := by
    intro n
    unfold g
    rw [Finset.abs_prod]
    exact prod_le_one (fun _ _ => abs_nonneg _) (fun a _ => small n a)
  have tail := slide g gb X h
  have h' : (h:ℝ) ≤ H := by exact_mod_cast hh
  dsimp only [g] at tail
  simp_rw [shift] at tail
  linarith

theorem scaled_set {D j : ℕ} {B : Finset ℕ} (js : 1 ≤ j)
    (incl : B ⊆ range (D*j)) (sz : B.card = j) :
    (B.image (fun a => j*a)).card = j ∧
    (B.image (fun a => j*a)) ⊆ range (j*(D*j)) := by
  constructor
  · rw [card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left js h), sz]
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp (incl hb)) js)

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1_H3_R1.H2 := by
  intro energy upper L
  obtain ⟨u,hu,pos,law⟩ := upper L
  refine ⟨u,hu,pos,?_⟩
  intro Smooth D δ dp
  filter_upwards [eventually_ge_atTop 1] with j js
  let η := (δ^j / (2:ℝ)^j) / 2
  have ep : 0 < η := by unfold η; positivity
  let W := j*(D*j)
  obtain ⟨M,hM⟩ := exists_nat_gt (100 / η^4)
  obtain ⟨s,hs,fact,bd⟩ := law j (max (max 2 W) M) js
  have ws : W ≤ s := by omega
  have se : 100 ≤ (s:ℝ)*η^4 := by
    apply (div_le_iff₀ (by positivity : 0 < η^4)).mp
    exact hM.le.trans (by exact_mod_cast (show M ≤ s by omega))
  obtain ⟨N,hN⟩ := exists_nat_gt (2*((s^4:ℕ):ℝ)/η)
  filter_upwards [bd, eventually_ge_atTop (max 1 N)] with X lawX hx
  have large : 2*((s^4:ℕ):ℝ) ≤ η*X := by
    rw [mul_comm η]
    exact (div_le_iff₀ ep).mp (hN.le.trans (by exact_mod_cast (show N ≤ X by omega)))
  intro B inc sz q qp
  filter_upwards [lawX q qp,eventually_ge_atTop 1] with T lawT tp
  let d := (((range (q*T)).filter fun n => Smooth T (n+1)).card:ℝ) / (q*T:ℕ)
  have lo : 0 ≤ d := by unfold d; positivity
  have hi : d ≤ 1 := by
    apply (div_le_one (by positivity : 0 < ((q*T:ℕ):ℝ))).mpr
    exact_mod_cast (card_filter_le _ _).trans_eq (card_range _)
  let A := B.image (fun a => j*a)
  let P := fun n a : ℕ => Smooth X (n+1+a)
  let f := fun n a => (if P n a then (1:ℝ) else 0) - d
  have small : ∀ n a, |f n a| ≤ 1 := by
    intro n a
    unfold f
    split <;> rw [abs_le] <;> constructor <;> linarith
  have shift : ∀ h n a, f (h+n) a = f n (h+a) := by
    intro h n a
    simp only [f,P,show h+n+1+a=n+1+(h+a) by omega]
  obtain ⟨cnt,sub⟩ := scaled_set js inc sz
  by_contra! bad
  have fail : (((range X).filter fun n => ∀ a∈A, P n a).card : ℝ) > (d+δ)^A.card * X := by
    have eq : (range X).filter (fun n => ∀ a∈A, P n a) =
        (range X).filter (fun n => ∀ b∈B, Smooth X (n+1+j*b)) := by
      ext n
      simp [A,P]
    rw [eq,show A.card=j from cnt]
    exact bad
  obtain ⟨S,hS,ne,bias⟩ := extract X A lo hi dp P fail
  have size : S.card ≤ j := (card_le_card hS).trans_eq cnt
  have strong : 2*η*X < ∑ n ∈ range X, ∏ a ∈ S, f n a := by
    rw [show 2*η=δ^A.card/(2:ℝ)^A.card by rw [show A.card=j from cnt]; unfold η; ring]
    exact bias
  apply (not_lt_of_ge lawT)
  apply energy X W j s S η f (by omega) (by omega) ws fact (hS.trans sub) ne size ep se small
  intro i hi'
  apply move S f small shift large strong
  calc
    W*i ≤ s*s^3 := Nat.mul_le_mul ws hi'.le
    _ = s^4 := by ring

end OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1
