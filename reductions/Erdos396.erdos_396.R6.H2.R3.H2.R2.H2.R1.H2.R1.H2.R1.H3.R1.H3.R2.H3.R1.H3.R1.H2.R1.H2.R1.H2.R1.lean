import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @JinhyeokYun
/-!
A positive statistic of two translated rows at a fixed noise level.
Average over a nonempty shift set which may be chosen after the
arithmetic scales. A square expansion and translation turn
subexponential growth into control of every fixed word.
-/
namespace OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
open Finset Filter
open scoped Classical

/-- An arbitrarily small fixed exponential rate suffices for each
required moment accuracy. The starting point may be translated
throughout an interval, with the displayed boundary allowance. -/
def H1 : Prop := ∀ W : ℕ, 0 < W → ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧
    ∀ X H : ℕ, 0 < X → W ≤ H → 4*(H:ℝ) ≤ ε*X →
    ∀ f : ℕ → ℝ, (∀ n, |f n| ≤ 1) →
      (∑ n ∈ range X, ∑ m ∈ range X, ∏ i ∈ range H, (1+f (n+i)*f (m+i))) ≤
        (X:ℝ)^2*(1+s)^H →
    ∀ S ⊆ range W, S.Nonempty →
      |∑ n ∈ range X, ∏ i ∈ S, f (n+i)| ≤ ε*X

/-- For a positive product kernel, sampling two cyclic shifts of the
same row dominates independent uniform sampling. -/
def H2 : Prop := ∀ (X H : ℕ) (A : Finset ℕ), 0 < X → ∀ f : ℕ → ℕ → ℝ,
    (A.card:ℝ)^2 * (∑ n ∈ range X, ∑ m ∈ range X,
        ∏ j ∈ range H, (1+f n j*f m j)) ≤
    (X:ℝ) * ∑ n ∈ range X, ∑ a ∈ A, ∑ b ∈ A, ∏ j ∈ range H,
      (1+f ((n+a)%X) j*f ((n+b)%X) j)

/-- Use just one fixed positive noise coefficient per exponent.
Only a cofinal family of lengths is needed. The choice of shifts
may depend on all scales and may have arbitrarily small density. -/
def H3 : Prop := ∀ L : ℕ, ∃ u : ℕ, L ≤ u ∧ 1 ≤ u ∧
  ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
  let Smooth (T n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p^u ≤ T
  ∀ s : ℝ, 0 < s → ∀ M : ℕ, ∃ H : ℕ, M ≤ H ∧
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0 < q → ∀ᶠ T : ℕ in atTop,
      let d : ℝ := (((range (q*T)).filter fun n => Smooth T (n+1)).card:ℝ) / (q*T:ℕ)
      let Y (n : ℕ) : Bool := if Smooth X (n+1) then true else false
      let f (n : ℕ) : ℝ := c*((if Y n then 1 else 0) - d)
      ∃ A : Finset ℕ, A.Nonempty ∧
        (∑ n ∈ range X, ∑ a ∈ A, ∑ b ∈ A, ∏ j ∈ range H,
            (1+f ((n+a)%X+j)*f ((n+b)%X+j))) ≤
          (X:ℝ)*A.card^2*(1+s)^H

theorem recover (X B r : ℕ) (Y : ℕ → Bool) (d ε : ℝ)
    (dp : 0 ≤ d) (du : d ≤ 1) (ep : 0 < ε)
    (mom : ∀ S ⊆ range (B*r), S.Nonempty →
      |∑ n ∈ range X, ∏ a ∈ S, ((if Y (n+a) then (1:ℝ) else 0) - d)| ≤ ε*X)
    (w : Fin r → Fin B → Bool) :
    |((((range X).filter fun n => ∀ i : Fin r, ∀ j : Fin B,
       w i j = Y (n+B*i.val+j.val)).card:ℝ) -
       ((X:ℝ) * ∏ i, ∏ j, if w i j then d else 1-d))| ≤ 2^(B*r)*ε*X := by
  let I := Fin r × Fin B
  let pos : I → ℕ := fun u => B*u.1.val+u.2.val
  have lt (u : I) : pos u < B*(u.1.val+1) := by
    unfold pos
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_lt_add_left u.2.isLt _
  have inj : Function.Injective pos := by
    intro u v h
    have aux (s t : I) (e : pos s = pos t) : t.1.val ≤ s.1.val := by
      by_contra! bad
      have l := (lt s).trans_le (Nat.mul_le_mul_left B bad)
      rw [e] at l
      unfold pos at l
      omega
    have e := le_antisymm (aux _ _ h.symm) (aux _ _ h)
    refine Prod.ext (Fin.ext e) (Fin.ext ?_)
    unfold pos at h
    rwa [e,Nat.add_right_inj] at h
  let p : I → ℝ := fun u => if w u.1 u.2 then d else 1-d
  let sgn : I → ℝ := fun u => if w u.1 u.2 then 1 else -1
  let f (n a : ℕ) : ℝ := (if Y (n+a) then 1 else 0) - d
  let c (S : Finset I) := (∏ u∈S,sgn u)*(∏ u∈Sᶜ,p u)
  let L (S : Finset I) := (∑ n∈range X, ∏ u∈S,f n (pos u))*c S
  have point (n : ℕ) (u : I) :
      (if w u.1 u.2 = Y (n+B*u.1.val+u.2.val) then (1:ℝ) else 0) =
        f n (pos u)*sgn u+p u := by
    simp only [f,pos,sgn,p,← Nat.add_assoc]
    cases w u.1 u.2 <;> cases Y (n+B*u.1.val+u.2.val) <;> simp
  have iden : (((range X).filter fun n => ∀ i : Fin r, ∀ j : Fin B,
        w i j = Y (n+B*i.val+j.val)).card:ℝ) = ∑ S∈(univ : Finset I).powerset, L S := by
    calc
      _ = ∑ n∈range X, ∏ u : I,(f n (pos u)*sgn u+p u) := by
        simp_rw [←point]
        simp [I,prod_boole,Prod.forall,sum_boole]
      _ = _ := by
        simp only [Finset.prod_add,Finset.prod_mul_distrib,L,c,Finset.sum_mul,Finset.compl_eq_univ_sdiff]
        rw [Finset.sum_comm]
        simp only [mul_assoc]
  have nil : L ∅ = (X:ℝ) * ∏ i, ∏ j, if w i j then d else 1-d := by
    simp [L,c,p,I,Fintype.prod_prod_type]
  have bound (S : Finset I) (ne : S.Nonempty) : |L S| ≤ ε*X := by
    have hs : S.image pos ⊆ range (B*r) := by
      intro a ha
      obtain ⟨u,_,rfl⟩ := mem_image.mp ha
      exact mem_range.mpr ((lt u).trans_le (Nat.mul_le_mul_left B u.1.isLt))
    have e := mom (S.image pos) hs (ne.image pos)
    simp_rw [prod_image inj.injOn] at e
    have cc : |c S| ≤ 1 := by
      unfold c
      rw [abs_mul,abs_prod,abs_prod]
      apply mul_le_one₀ _ (by positivity) _
      · apply prod_le_one (fun _ _ => abs_nonneg _)
        intro u _
        simp only [sgn]
        split <;> norm_num
      · apply prod_le_one (fun _ _ => abs_nonneg _)
        intro u _
        simp only [p,abs_le]
        split <;> constructor <;> linarith
    unfold L
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) cc).trans e
  let U := (univ : Finset I).powerset
  have hm : (∅ : Finset I) ∈ U := by simp [U]
  rw [iden,←nil,←add_sum_erase U L hm,add_sub_cancel_left]
  calc
    _ ≤ ∑ S∈U.erase ∅, |L S| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _S∈U.erase ∅, ε*X :=
      sum_le_sum (fun S h => bound S (nonempty_iff_ne_empty.mpr (ne_of_mem_erase h)))
    _ ≤ ∑ _S∈U, ε*X :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by
      simp [U,I,Nat.mul_comm r B]
      ring



set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro control sparse test L
  obtain ⟨u,hu,up,c,cp,cu,law⟩ := test L
  refine ⟨u,hu,up,?_⟩
  intro Smooth B bp t tp th
  obtain ⟨r,hr⟩ := exists_nat_gt (1/t^2)
  have rp : 1 ≤ (r:ℝ)*t^2 := ((div_lt_iff₀ (by positivity)).mp hr).le
  have rpos : 0 < r := by
    by_contra! h
    rw [show r = 0 by omega] at rp
    norm_num at rp
  refine ⟨r,rp,?_⟩
  let W := B*r
  let ε : ℝ := t/((2:ℝ)^W)^2
  let η := c^W*ε
  have wp : 0 < W := Nat.mul_pos bp rpos
  have ep : 0 < ε := by unfold ε; positivity
  have hp : 0 < η := by unfold η; positivity
  obtain ⟨s,sp,core⟩ := control W wp η hp
  obtain ⟨H,hh,hyp⟩ := law s sp W
  obtain ⟨N,hn⟩ := exists_nat_gt (4*(H:ℝ)/η)
  filter_upwards [hyp,eventually_ge_atTop N,eventually_ge_atTop 1] with X hx hX xp
  have size : 4*(H:ℝ) ≤ η*X := by
    rw [mul_comm η]
    exact (div_le_iff₀ hp).mp (hn.le.trans (by exact_mod_cast hX))
  intro q qp
  filter_upwards [hx q qp,eventually_ge_atTop 1] with T ht tp'
  let d : ℝ := (((range (q*T)).filter fun n => Smooth T (n+1)).card:ℝ) / (q*T:ℕ)
  let Y (n : ℕ) : Bool := if Smooth X (n+1) then true else false
  let f (n : ℕ) : ℝ := c*((if Y n then 1 else 0) - d)
  have dp : 0 ≤ d := by unfold d; positivity
  have du : d ≤ 1 := by
    unfold d
    apply (div_le_one (by positivity : (0:ℝ) < (q*T:ℕ))).mpr
    exact_mod_cast (card_filter_le (range (q*T)) _).trans_eq (card_range _)
  have fb (n : ℕ) : |f n| ≤ 1 := by
    dsimp [f]
    rw [abs_mul,abs_of_pos cp]
    apply (mul_le_of_le_one_right cp.le _).trans cu
    split <;> rw [abs_le] <;> constructor <;> linarith
  obtain ⟨A,ne,loc⟩ := ht
  have g := sparse X H A xp (fun n j => f (n+j))
  have uniform : (∑ n ∈ range X, ∑ m ∈ range X, ∏ i ∈ range H, (1+f (n+i)*f (m+i))) ≤
      (X:ℝ)^2*(1+s)^H := by
    have ap := card_pos.mpr ne
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (A.card:ℝ)^2 by positivity)
    refine g.trans ?_
    apply (mul_le_mul_of_nonneg_left loc (Nat.cast_nonneg X (α:=ℝ))).trans
    exact le_of_eq (by ring)
  have mom : ∀ S ⊆ range (B*r), S.Nonempty →
      |∑ n ∈ range X, ∏ a ∈ S, ((if Y (n+a) then (1:ℝ) else 0) - d)| ≤ ε*X := by
    intro S sub nz
    have bound := core X H xp hh size f fb uniform S sub nz
    have cnt : S.card ≤ W := (card_le_card sub).trans_eq (card_range _)
    have le : c^W ≤ c^S.card := pow_le_pow_of_le_one cp.le cu cnt
    simp only [f,prod_mul_distrib,prod_const,← mul_sum,abs_mul,abs_of_pos (pow_pos cp _)] at bound
    apply le_of_mul_le_mul_left _ (pow_pos cp S.card)
    apply bound.trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le ep.le) (Nat.cast_nonneg _)
  have each (w : Fin r → Fin B → Bool) :
      max ( (((range X).filter fun n => ∀ i : Fin r, ∀ j : Fin B,
         w i j = Y (n+B*i.val+j.val)).card:ℝ) -
        (1+t^2)^r * ((X:ℝ) * ∏ i, ∏ j, if w i j then d else 1-d)) 0 ≤
          2^W*ε*X := by
    have hh := recover X B r Y d ε dp du ep mom w
    have pq : 0 ≤ (X:ℝ) * ∏ i, ∏ j, if w i j then d else 1-d := by
      apply mul_nonneg (Nat.cast_nonneg X)
      exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => by split <;> linarith
    have ge := le_mul_of_one_le_left pq (one_le_pow₀ (by nlinarith : (1:ℝ) ≤ 1+t^2) (n:=r))
    exact max_le ((sub_le_sub_left ge _).trans ((le_abs_self _).trans hh)) (by positivity)
  apply (sum_le_sum (s := univ) (fun w _ => each w)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  have card : Fintype.card (Fin r → Fin B → Bool) = 2^W := by
    simp [W,pow_mul]
  rw [card]
  push_cast
  exact le_of_eq (by unfold ε; field_simp)

end OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
