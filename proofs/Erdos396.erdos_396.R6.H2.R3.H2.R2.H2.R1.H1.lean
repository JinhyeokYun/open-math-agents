import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1
import Mathlib

-- Credit: @JinhyeokYun

/- Kummer digit masks on a fixed set of multiplier slopes have a
polynomial-size list. All phases are represented by natural fractions. -/
namespace Joint396.Mask
open Finset

def digit (r a b : ℕ) := 2 * r * a / b

def code (R : Finset ℕ) (a b : ℕ) := ∑ r ∈ R, digit r a b

def half (R : Finset ℕ) (a b : ℕ) :=
  R.filter fun r => 2 * (r*a % b) < b

private lemma parity (a b : ℕ) (hb : 0 < b) :
    2 * (a % b) < b ↔ (2*a/b) % 2 = 0 := by
  have h := Nat.mod_lt a hb
  have eq : 2*a/b = 2*(a%b)/b + 2*(a/b) := by
    have h' : 2*a = 2*(a%b)+b*(2*(a/b)) := by
      linarith only [Nat.mod_add_div a b]
    rw [h',Nat.add_mul_div_left _ _ hb]
  rw [eq,Nat.add_mul_mod_self_left]
  by_cases cut : 2*(a%b) < b
  · simp [cut,Nat.div_eq_of_lt cut]
  · have he : 2*(a%b)/b = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    simp [he,cut]

private lemma digit_mono (r a b c d : ℕ) (hb : 0 < b) (hd : 0 < d)
    (h : a*d ≤ c*b) : digit r a b ≤ digit r c d := by
  unfold digit
  apply (Nat.le_div_iff_mul_le hd).mpr
  apply Nat.le_of_mul_le_mul_right _ hb
  calc
    _ = (2*r*a/b*b)*d := by ring
    _ ≤ (2*r*a)*d := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ = 2*r*(a*d) := by ring
    _ ≤ 2*r*(c*b) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

private lemma same_mask_aux {R : Finset ℕ} {a b c d : ℕ}
    (hb : 0 < b) (hd : 0 < d) (h : a*d ≤ c*b) (eq : code R a b = code R c d) :
    half R a b = half R c d := by
  ext r
  by_cases hr : r ∈ R
  · have e : digit r a b = digit r c d := by
      by_contra ne
      have lt : code R a b < code R c d :=
        sum_lt_sum (fun s _ => digit_mono s _ _ _ _ hb hd h)
          ⟨r,hr,lt_of_le_of_ne (digit_mono r _ _ _ _ hb hd h) ne⟩
      exact lt.ne eq
    simp only [half,mem_filter,parity _ _ hb,parity _ _ hd]
    rw [←mul_assoc,←mul_assoc 2 r c]
    exact and_congr_right fun _ => by rw [←digit,←digit,e]
  · simp [half,hr]

lemma same_mask {R : Finset ℕ} {a b c d : ℕ}
    (hb : 0 < b) (hd : 0 < d) (eq : code R a b = code R c d) :
    half R a b = half R c d := by
  rcases le_total (a*d) (c*b) with h|h
  · exact same_mask_aux hb hd h eq
  · exact (same_mask_aux hd hb h eq.symm).symm

lemma small_code (H : ℕ) (R : Finset ℕ) (hR : R ⊆ range (2*H))
    (a b : ℕ) (hab : a < b) : code R a b ≤ R.card * (4*H) := by
  have hb : 0 < b := by omega
  have each (r : ℕ) (hr : r ∈ R) : digit r a b ≤ 4*H := by
    unfold digit
    have h := mem_range.mp (hR hr)
    have hh : 2*r*a ≤ 4*H*b := Nat.mul_le_mul (by omega) hab.le
    exact (Nat.div_le_div_right hh).trans (by simp [Nat.mul_div_cancel _ hb])
  simpa [code] using sum_le_sum each

/-- One half-circle test on all slopes has at most 4HN+1 patterns. -/
theorem half_list (H : ℕ) (R : Finset ℕ) (hR : R ⊆ range (2*H)) :
    ∃ F : Finset (Finset ℕ), F.card ≤ R.card*(4*H)+1 ∧
      ∀ a b : ℕ, 0 < b → half R a b ∈ F := by
  classical
  let P (k : ℕ) (z : ℕ × ℕ) := 0 < z.2 ∧ code R z.1 z.2 = k
  let choose (k : ℕ) := if h : ∃ z, P k z then h.choose else (0,1)
  let f (k : ℕ) := half R (choose k).1 (choose k).2
  refine ⟨(range (R.card*(4*H)+1)).image f,card_image_le.trans_eq (card_range _),?_⟩
  intro a b hb
  let k := code R (a%b) b
  have h : ∃ z, P k z := ⟨(a%b,b),hb,rfl⟩
  have hc : P k (choose k) := by
    dsimp only [choose]
    rw [dif_pos h]
    exact h.choose_spec
  refine mem_image.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le
    (small_code H R hR _ _ (Nat.mod_lt a hb))),?_⟩
  refine (same_mask (R:=R) hc.1 hb (show code _ _ _ = code R (a%b) b from hc.2)).trans ?_
  ext r
  simp only [half,mem_filter,Nat.mul_mod_mod]


def fold_family (op : Finset ℕ → Finset ℕ → Finset ℕ) (A : Finset ℕ)
    (F : Finset (Finset ℕ)) : ℕ → Finset (Finset ℕ)
  | 0 => {A}
  | k+1 => ((fold_family op A F k) ×ˢ F).image fun p => op p.1 p.2

lemma fold_size (op : Finset ℕ → Finset ℕ → Finset ℕ) (A : Finset ℕ)
    (F : Finset (Finset ℕ)) (k : ℕ) : (fold_family op A F k).card ≤ F.card ^ k := by
  induction k with
  | zero => simp [fold_family]
  | succ k ih =>
    rw [fold_family,pow_succ]
    refine card_image_le.trans ?_
    rw [card_product]
    exact Nat.mul_le_mul_right _ ih

lemma fold_step {op : Finset ℕ → Finset ℕ → Finset ℕ} {A B C : Finset ℕ}
    {F : Finset (Finset ℕ)} {k : ℕ} (b : B ∈ fold_family op A F k) (c : C ∈ F) :
    op B C ∈ fold_family op A F (k+1) := by
  rw [fold_family]
  exact mem_image.mpr ⟨(B,C),mem_product.mpr ⟨b,c⟩,rfl⟩

def box (R : Finset ℕ) (p x l : ℕ) :=
  R.filter fun r => ∀ j < l, 2 * ((r*(x/p)) % p^(j+1)) < p^(j+1)

lemma box_member {F : Finset (Finset ℕ)} {R : Finset ℕ}
    (all : ∀ a b : ℕ, 0 < b → half R a b ∈ F)
    (p x l : ℕ) (hp : 0 < p) :
    box R p x l ∈ fold_family (· ∩ ·) R F l := by
  induction l with
  | zero => simp [fold_family,box]
  | succ l ih =>
    have eq : box R p x (l+1) = box R p x l ∩ half R (x/p) (p^(l+1)) := by
      ext r
      simp only [box,mem_filter,half,mem_inter,Nat.forall_lt_succ_right]
      tauto
    rw [eq]
    exact fold_step ih (all _ _ (by positivity))

def marked (R P : Finset ℕ) (x l : ℕ) := P.biUnion fun p => box R p x l

lemma union_member {P R : Finset ℕ} {G : Finset (Finset ℕ)} {x l : ℕ}
    (h : ∀ p ∈ P, box R p x l ∈ G) :
    marked R P x l ∈ fold_family (· ∪ ·) ∅ G P.card := by
  induction P using Finset.induction_on with
  | empty => simp [marked,fold_family]
  | @insert p P hp ih =>
    have eq : marked R (insert p P) x l = marked R P x l ∪ box R p x l := by
      rw [marked,biUnion_insert,union_comm]
      rfl
    rw [eq,card_insert_of_notMem hp]
    exact fold_step (ih fun t ht => h t (mem_insert_of_mem ht)) (h p (mem_insert_self ..))

lemma pad {G : Finset (Finset ℕ)} (he : ∅ ∈ G) {u v : ℕ} (h : u ≤ v) :
    fold_family (· ∪ ·) ∅ G u ⊆ fold_family (· ∪ ·) ∅ G v := by
  induction v, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ n hn ih =>
    intro B hb
    simpa using fold_step (ih hb) he

/-- A common list controls all centers and all choices of at most v
positive prime factors. The list does not depend on the size of x or p. -/
theorem polynomial_list (H : ℕ) (R : Finset ℕ) (hR : R ⊆ range (2*H)) (l v : ℕ) :
    ∃ F : Finset (Finset ℕ), F.card ≤ ((R.card*(4*H)+1)^l+1)^v ∧
      ∀ (x : ℕ) (P : Finset ℕ), P.card ≤ v → (∀ p ∈ P, 0 < p) → marked R P x l ∈ F := by
  obtain ⟨B,hB,cov⟩ := half_list H R hR
  let C := fold_family (· ∩ ·) R B l
  let G := insert (∅ : Finset ℕ) C
  refine ⟨fold_family (· ∪ ·) ∅ G v,?_,?_⟩
  · refine (fold_size _ _ _ _).trans (Nat.pow_le_pow_left ?_ _)
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((fold_size _ _ _ _).trans (Nat.pow_le_pow_left hB _)) _)
  · intro x P hc hp
    apply pad (G:=G) (mem_insert_self ..) hc
    exact union_member (fun p hm => mem_insert_of_mem (box_member cov p x l (hp p hm)))

def shell (T x v : ℕ) := x.primeFactors.filter fun p => p^v ≤ T ∧ T < p^(v+1)

lemma shell_size {T x : ℕ} (v : ℕ) (hx : 0 < x) (hT : x ≤ T) :
    (shell T x v).card ≤ v := by
  let P := shell T x v
  have hp (p : ℕ) (h : p ∈ P) := Nat.mem_primeFactors.mp (mem_filter.mp h).1
  have dv : (∏ p ∈ P,p) ∣ x :=
    prod_primes_dvd x (fun p h => (hp p h).1.prime) (fun p h => (hp p h).2.1)
  by_contra! bad
  have contra : (T+1)^(v+1) ≤ T^(v+1) := by
    calc
      _ ≤ (T+1)^P.card := Nat.pow_le_pow_right (Nat.succ_pos _) bad
      _ = ∏ _ ∈ P,(T+1) := by rw [prod_const]
      _ ≤ ∏ p ∈ P,p^(v+1) := prod_le_prod' fun p h => (mem_filter.mp h).2.2
      _ = (∏ p ∈ P,p)^(v+1) := prod_pow ..
      _ ≤ T^(v+1) := Nat.pow_le_pow_left ((Nat.le_of_dvd hx dv).trans hT) _
  exact (Nat.pow_lt_pow_left (Nat.lt_succ_self T) (Nat.succ_pos v).ne').not_ge contra

end Joint396.Mask



/- Uniform upper deviations for a finite collection of subsets.
The sample x can choose its subset after seeing every outcome. -/
namespace Tilt396
open Finset Real
open scoped Classical

theorem tilt {K Q N : ℕ} {ε μ : ℝ} (he : 0 < ε) (hm : 0 ≤ μ)
    (hk : K ≤ N) (excess : μ*Q + ε*N ≤ K) :
    exp (ε^2 * N/4) * (1+ε/2*μ)^Q ≤ (1+ε/2)^K := by
  let t := ε/2
  have ht : 0 < t := by unfold t; positivity
  have ht' : 0 < 1+t := by positivity
  have hm' : 0 < 1+t*μ := by positivity
  have l : t - t^2 ≤ log (1+t) := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos ht')
    rw [le_sub_comm,inv_le_iff_one_le_mul₀ ht']
    nlinarith [show 0 ≤ t^3 by positivity]
  have r : log (1+t*μ) ≤ t*μ := by linarith [log_le_sub_one_of_pos hm']
  have k0 : (K:ℝ) ≤ N := by exact_mod_cast hk
  have c : ε^2 * N/4 + (Q:ℝ)*log (1+t*μ) ≤ (K:ℝ)*log (1+t) := by
    have b := mul_le_mul_of_nonneg_left excess ht.le
    have x := mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (K:ℝ))
    have y := mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ (Q:ℝ))
    have z := mul_le_mul_of_nonneg_left k0 (sq_nonneg t)
    have e : ε = 2*t := by unfold t; ring
    rw [e] at b ⊢
    linarith only [b,x,y,z]
  have f := exp_le_exp.mpr c
  rw [exp_add,exp_nat_mul,exp_nat_mul,exp_log ht',exp_log hm'] at f
  exact f

/-- Explicit uniform bound without any independence of the subset selector. -/
theorem simultaneous (P X : Finset ℕ) (F : Finset (Finset ℕ))
    (Z : Finset ℕ → ℕ → ℕ) {ε μ : ℝ} (he : 0 < ε) (hm : 0 ≤ μ)
    (bound : ∀ A ∈ F, ∀ x ∈ X, Z A x ≤ P.card)
    (moment : ∀ A ∈ F, (∑ x ∈ X, (1+ε/2)^(Z A x)) ≤
      2*(X.card:ℝ)*(1+ε/2*μ)^A.card) :
    ((X.filter (fun x => ∃ A ∈ F, μ*A.card + ε*P.card ≤ Z A x)).card:ℝ) ≤
      2*X.card*F.card*exp (-(ε^2*P.card/4)) := by
  let B := fun A : Finset ℕ => X.filter fun x => μ*A.card + ε*P.card ≤ Z A x
  let a := ε^2*P.card/4
  have localbound (A : Finset ℕ) (ha : A ∈ F) : ((B A).card:ℝ) ≤ 2*X.card*exp (-a) := by
    let w := (1+ε/2*μ)^A.card
    have lo : (∑ _ ∈ B A, exp a*w) ≤ 2*(X.card:ℝ)*w := by
      refine le_trans ?_ (moment A ha)
      have hx : B A ⊆ X := filter_subset ..
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hx (fun _ _ _ => by positivity))
      exact sum_le_sum fun x hx => tilt he hm (bound A ha x (mem_filter.mp hx).1) (mem_filter.mp hx).2
    rw [sum_const,nsmul_eq_mul,←mul_assoc] at lo
    have pos : 0 < w := by unfold w; positivity
    rw [exp_neg,←div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    exact le_of_mul_le_mul_right lo pos
  have sub : (X.filter fun x => ∃ A ∈ F, μ*A.card + ε*P.card ≤ Z A x) ⊆ F.biUnion B := by
    intro x hx
    obtain ⟨hx,A,ha,h⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨A,ha,mem_filter.mpr ⟨hx,h⟩⟩
  have u := (card_le_card sub).trans card_biUnion_le
  refine (Nat.cast_le (α:=ℝ) |>.mpr u).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum localbound).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  unfold a
  ring

end Tilt396

namespace Neighbor396
open Finset Joint396.Mask
open scoped Classical

lemma exceptions {B E : Finset ℕ} {f g : ℕ → ℝ} {N : ℝ} (hn : 0 ≤ N)
    (bound : ∀ x ∈ B, f x ≤ N) (pos : ∀ x ∈ B, 0 ≤ g x)
    (good : ∀ x ∈ B, x ∉ E → f x ≤ g x) :
    (∑ x ∈ B, f x) ≤ (∑ x ∈ B, g x) + N*E.card := by
  have m : (B.filter fun x => x ∈ E) ⊆ E := fun _ hx => (mem_filter.mp hx).2
  calc
    _ ≤ ∑ x ∈ B, (g x + if x ∈ E then N else 0) := by
      apply sum_le_sum
      intro x hx
      split
      · exact (bound x hx).trans (le_add_of_nonneg_left (pos x hx))
      · rw [add_zero]
        exact good x hx ‹_›
    _ ≤ _ := by
      rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_comm N]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card m)) hn)

theorem block : ∀ (P : Finset ℕ) (T Y H v : ℕ) (B : Finset ℕ)
    (D : ℕ → ℕ → Prop) (μ b ε : ℝ), Y ≤ T → P ⊆ range (2*H) →
    B ⊆ range Y → 0 ≤ μ → 0 ≤ b → 0 < ε →
    let A := fun x : ℕ => P.filter fun r => ∃ p ∈ (x+1).primeFactors, p^v ≤ T ∧ T < p^(v+1) ∧
      ∀ j < v-2, 2*(r*((x+1)/p)%p^(j+1)) < p^(j+1)
    let Z := fun (L : Finset ℕ) x => (L.filter (D x)).card
    (∀ L ⊆ P, (∑ x ∈ range Y, (1+ε/2)^(Z L x)) ≤ 2*Y*(1+ε/2*μ)^L.card) →
    (∑ x ∈ B, (Z (A x) x : ℝ)) ≤ μ*b*B.card +
      μ*P.card*((range Y).filter fun x => b < (A x).card).card + ε*P.card*Y +
      2*P.card*Y*(↑(((P.card*(4*H)+1)^(v-2)+1)^v:ℕ):ℝ)*Real.exp (-(ε^2*P.card/4)) := by
  intro P T Y H v B D μ b ε yt sub by' hm hb he A Z moment
  let L := (range Y).filter fun x => b < (A x).card
  let E := (range Y).filter fun x => μ*(A x).card + ε*P.card ≤ Z (A x) x
  have A_sub (x : ℕ) : A x ⊆ P := by
    intro r hr
    simp only [A,mem_filter] at hr
    exact hr.1
  have Z_sub (K : Finset ℕ) (x : ℕ) : Z K x ≤ K.card := card_filter_le ..
  have size : (∑ x ∈ B, ((A x).card:ℝ)) ≤ (B.card:ℝ)*b + P.card*(L.card:ℝ) := by
    have h := exceptions (B:=B) (E:=L) (f:=fun x => ((A x).card:ℝ)) (g:=fun _ => b)
      (Nat.cast_nonneg (α:=ℝ) P.card)
      (fun x _ => Nat.cast_le.mpr (card_le_card (A_sub x))) (fun _ _ => hb)
      (fun x hx e => le_of_not_gt (fun l => e (mem_filter.mpr ⟨by' hx,l⟩)))
    rwa [sum_const,nsmul_eq_mul] at h
  have nn : 0 ≤ ε*(P.card:ℝ) := by positivity
  have y : ε*P.card*B.card ≤ ε*P.card*(Y:ℝ) := mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr ((card_le_card by').trans_eq (card_range _))) nn
  have s := exceptions (B:=B) (E:=E) (f:=fun x => (Z (A x) x:ℝ))
    (g:=fun x => μ*(A x).card + ε*P.card) (Nat.cast_nonneg (α:=ℝ) P.card)
    (fun x _ => Nat.cast_le.mpr ((Z_sub ..).trans (card_le_card (A_sub x))))
    (fun _ _ => by positivity) (fun x hx e => le_of_not_gt
      (fun l => e (mem_filter.mpr ⟨by' hx,l.le⟩)))
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at s
  obtain ⟨F,hF,cov⟩ := polynomial_list H P sub (v-2) v
  let G := F.filter (· ⊆ P)
  have mask (x : ℕ) (hx : x ∈ range Y) : A x ∈ G := by
    have lt : x+1 ≤ T := (Nat.succ_le_of_lt (mem_range.mp hx)).trans yt
    have eq : A x = marked P (shell T (x+1) v) (x+1) (v-2) := by
      ext r
      simp only [A,marked,Joint396.Mask.box,shell,mem_biUnion,mem_filter]
      constructor
      · rintro ⟨hr,p,hp,p1,p2,d⟩
        exact ⟨p,⟨hp,p1,p2⟩,hr,d⟩
      · rintro ⟨p,⟨hp,p1,p2⟩,hr,d⟩
        exact ⟨hr,p,hp,p1,p2,d⟩
    refine mem_filter.mpr ⟨?_,A_sub x⟩
    rw [eq]
    exact cov _ _ (shell_size v (Nat.succ_pos x) lt) (fun p hp =>
      (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.pos)
  have concentration := Tilt396.simultaneous P (range Y) G Z he hm
    (fun K hk x _ => (Z_sub K x).trans (card_le_card (mem_filter.mp hk).2))
    (fun K hk => by simpa only [card_range] using moment K (mem_filter.mp hk).2)
  rw [card_range] at concentration
  have inclusion : E ⊆ ((range Y).filter fun x => ∃ K ∈ G,
      μ*K.card + ε*P.card ≤ Z K x) := by
    intro x hx
    obtain ⟨h,l⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h,A x,mask x h,l⟩
  have inc : G.card ≤ ((P.card*(4*H)+1)^(v-2)+1)^v := (card_filter_le ..).trans hF
  have ex : (E.card:ℝ) ≤ 2*Y*(↑(((P.card*(4*H)+1)^(v-2)+1)^v:ℕ):ℝ)*
      Real.exp (-(ε^2*P.card/4)) := by
    refine (Nat.cast_le.mpr (card_le_card inclusion)).trans (concentration.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr inc)
      (by positivity)) (by positivity)
  change (∑ x ∈ B, (Z (A x) x:ℝ)) ≤ μ*b*B.card + μ*P.card*L.card + ε*P.card*Y +
    2*P.card*Y*(↑(((P.card*(4*H)+1)^(v-2)+1)^v:ℕ):ℝ)*Real.exp (-(ε^2*P.card/4))
  linarith only [s,mul_le_mul_of_nonneg_left size hm,y,
    mul_le_mul_of_nonneg_left ex (Nat.cast_nonneg P.card)]

end Neighbor396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1.H1 := Neighbor396.block
