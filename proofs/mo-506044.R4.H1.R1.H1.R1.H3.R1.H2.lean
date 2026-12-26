import OMAReductions.R_mo_506044_R4_H1_R1_H1_R1_H3_R1
import Mathlib

/-!
# Sharp fourth moments on triples of 8 through 12 vertices

Brendan McKay, https://mathoverflow.net/questions/506044.
Original formalization by @SantaDemolisher. We use @samuelmichelich's R4,
@a458312's R4.H1.R1 (#344183), and the preceding reductions of @JinhyeokYun.
See also @xor2k, @Jianxiang21 in R2 and @Falcury in R3.H1.R2 (#300916).

All five optimizers have a distinguished triangle. We first take an interior
maximum in a two-variable box, then change edge coordinates so that this
optimizer is the indicator of the triangle. The three stationary equations
remove exactly the three residual coefficient identities in a quartic sum
of squares. The remaining identities hold as polynomial identities.

The Gram certificate uses ordered marks on unions of two edges. Each block
is positive by factoring the marking kernel through signed matchings and
checking small symmetric matrices by exact integer elimination. The final
tables index all 23 multigraphs of four loopless edges, including repeated
edges. All polynomial identities, error bounds, and integer certificates
are verified in the kernel. No assumption on the symmetry of the competitor
is used.
-/

open Finset OMA.S_mo_506044

namespace MOthree
variable {n : ℕ}

lemma marked_count (A : Finset (Fin n)) (k i : ℕ) (hi : i ≤ k) :
    (((univ : Finset (Fin n)).powersetCard k).filter
      (fun W => (W ∩ A).card = i)).card =
        A.card.choose i * (n - A.card).choose (k-i) := by
  have ht (W : Finset (Fin n)) : W ∩ A ∪ (W ∩ Aᶜ) = W := by
    ext x; simp; tauto
  have hu (s t : Finset (Fin n)) (hs : s ⊆ A) (ht : t ⊆ Aᶜ) :
      (s ∪ t) ∩ A = s ∧ (s ∪ t) ∩ Aᶜ = t := by
    have h (x : Fin n) : x ∈ t → x ∉ A := by simpa using (@ht x)
    constructor <;> ext x <;> simp <;> grind
  have hd (s t : Finset (Fin n)) (hs : s ⊆ A) (ht : t ⊆ Aᶜ) :
      Disjoint s t := by
    rw [disjoint_left]
    intro x hx hxt
    exact (mem_compl.mp (ht hxt)) (hs hx)
  have cc : (Aᶜ).card = n-A.card := by rw [Finset.card_compl, Fintype.card_fin]
  rw [← cc, ← card_powersetCard, ← card_powersetCard, ← card_product]
  apply card_bij (fun W _ => (W ∩ A,W ∩ Aᶜ))
  · intro W hW
    obtain ⟨hW,he⟩ := mem_filter.mp hW
    have hcard := card_union_of_disjoint
      (hd (W ∩ A) (W ∩ Aᶜ) inter_subset_right inter_subset_right)
    rw [ht, he, (mem_powersetCard.mp hW).2] at hcard
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,he⟩,
      mem_powersetCard.mpr ⟨inter_subset_right, by change (W ∩ Aᶜ).card = k-i; omega⟩⟩
  · intro W _ Z _ h
    simpa only [ht] using congrArg (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ∪ p.2) h
  · rintro ⟨s,t⟩ hst
    obtain ⟨h1,h2⟩ := mem_product.mp hst
    obtain ⟨hs,es⟩ := mem_powersetCard.mp h1
    obtain ⟨ht,et⟩ := mem_powersetCard.mp h2
    obtain ⟨e,f⟩ := hu s t hs ht
    refine ⟨s ∪ t, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩,?_⟩
    · rw [card_union_of_disjoint (hd s t hs ht),es,et]; omega
    · rw [e,es]
    · simp only [e,f]

lemma two_profile (A W : Finset (Fin n)) (v u : ℝ) :
    ∑ e ∈ W.powersetCard 2, twoClass A v u e =
      (W.card.choose 2 : ℝ) * v + ((W ∩ A).card.choose 2 : ℝ)*(1-v)
        + ((W.card-(W ∩ A).card).choose 2 : ℝ)*(u-v) := by
  have dis (e : Finset (Fin n)) : Disjoint e A ↔ e ⊆ Aᶜ := by
    simp [Finset.disjoint_left,Finset.subset_iff]
  have count (s : Finset (Fin n)) (z : ℝ) :
      (∑ e ∈ W.powersetCard 2, if e ⊆ s then z else 0) =
        ((W ∩ s).card.choose 2 : ℝ) * z := by
    have h : ((W.powersetCard 2).filter fun e => e ⊆ s) =
        (W ∩ s).powersetCard 2 := by
      ext; simp [Finset.subset_inter_iff]; tauto
    rw [← sum_filter,h,sum_const,card_powersetCard,nsmul_eq_mul]
  have wc : (W ∩ Aᶜ).card = W.card - (W ∩ A).card := by
    have hu : W ∩ A ∪ (W ∩ Aᶜ) = W := by ext; simp; tauto
    have hd : Disjoint (W ∩ A) (W ∩ Aᶜ) := by
      rw [disjoint_left]; simp; grind
    have hcard := card_union_of_disjoint hd
    rw [hu] at hcard; omega
  trans ∑ e ∈ W.powersetCard 2, (v + (if e ⊆ A then 1-v else 0) +
    (if e ⊆ Aᶜ then u-v else 0))
  · refine sum_congr rfl fun e he => ?_
    unfold twoClass
    simp only [dis]
    by_cases h : e ⊆ A
    · have ne : ¬e ⊆ Aᶜ := by
        intro h'
        obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < e.card by rw [(mem_powersetCard.mp he).2]; decide)
        exact (mem_compl.mp (h' hx)) (h hx)
      rw [if_pos h,if_pos h,if_neg ne]; ring
    · by_cases z : e ⊆ Aᶜ <;> simp [h,z]
  · rw [sum_add_distrib,sum_add_distrib,count,count,wc,sum_const,nsmul_eq_mul,card_powersetCard]

theorem profile_moment (A : Finset (Fin n)) (hA : A.card = 3) (v u : ℝ) (p : ℕ) :
    moment 3 p (twoClass A v u) =
      ((n-3).choose 3 : ℝ) * (3*u)^p + 3*((n-3).choose 2 : ℝ) * (u+2*v)^p +
        3*((n-3:ℕ):ℝ) * (1+2*v)^p + 3^p := by
  let T := (univ : Finset (Fin n)).powersetCard 3
  let F (i : ℕ) : ℝ := 3*v + (i.choose 2 : ℝ)*(1-v) + ((3-i).choose 2 : ℝ)*(u-v)
  let f (W : Finset (Fin n)) := (W ∩ A).card
  have hf : ∀ W ∈ T, f W ∈ range 4 := by
    intro W hW
    have : (W ∩ A).card ≤ A.card := card_le_card inter_subset_right
    rw [mem_range]; unfold f; omega
  unfold moment
  rw [← sum_fiberwise_of_maps_to hf]
  trans ∑ i ∈ range 4, ((3:ℕ).choose i : ℝ)*((n-3).choose (3-i) : ℝ)*F i^p
  · refine sum_congr rfl fun i hi => ?_
    have h := marked_count A 3 i (by have := mem_range.mp hi; omega)
    rw [hA] at h
    trans ∑ _W ∈ T.filter (fun W => f W = i), F i^p
    · refine sum_congr rfl fun W hW => ?_
      obtain ⟨hw,he⟩ := mem_filter.mp hW
      unfold f at he
      rw [two_profile,he,(mem_powersetCard.mp hw).2]
      norm_num [F,Nat.choose]
    · rw [sum_const,nsmul_eq_mul,h,Nat.cast_mul]
  · have f0 : F 0 = 3*u := by norm_num [F,Nat.choose]; ring
    have f1 : F 1 = u+2*v := by norm_num [F,Nat.choose]; ring
    have f2 : F 2 = 1+2*v := by norm_num [F,Nat.choose]; ring
    have f3 : F 3 = 3 := by norm_num [F,Nat.choose]; ring
    simp [sum_range_succ,f0,f1,f2,f3]

end MOthree

noncomputable section
namespace MOthree

def U : ℕ → ℝ
  | 8 => 9598371253126
  | 9 => 6147609978718
  | 10 => 4226745394316
  | 11 => 3053056418254
  | 12 => 2288174210544
  | _ => 0

def V : ℕ → ℝ
  | 8 => -19196742506252
  | 9 => -15453012793615
  | 10 => -12766425860075
  | 11 => -10757168430704
  | 12 => -9208500521845
  | _ => 0

def profile (n p : ℕ) (i v u : ℝ) : ℝ :=
  ((n-3).choose 3:ℝ)*(3*u)^p + 3*((n-3).choose 2:ℝ)*(u+2*v)^p +
    3*((n-3:ℕ):ℝ)*(i+2*v)^p + (3*i)^p

def station (n : ℕ) (u v l : ℝ) : Prop :=
  ∀ a b c : ℝ, HasDerivAt (fun t:ℝ =>
    l*(profile n 2 (1+a*t) (v+b*t) (u+c*t))^2 -
    profile n 4 (1+a*t) (v+b*t) (u+c*t)) 0 0

end MOthree
end

/-!


Brendan McKay's question MO 506044, for triples. The scaled integer
centers U and V use a common denominator of 10^14. In the square of
radius 100 in scaled coordinates, the quotient at the center exceeds
its value on the boundary. All five checks expand the quartic exactly.
The quadratic part is bounded below using (x+y)^2 ≥ 0 and the other
terms by their monomial bounds. We maximize on the compact square.

For each three-parameter variation of the profile, the internal
coefficient i=1+at stays nonzero near the origin. Homogeneity lets us
divide by i to return to the interior of the square. Fermat's theorem
then gives the required directional derivative with its exact value.
-/

noncomputable section
namespace MOthree
open Filter Topology Set

def strictEdge (n : ℕ) : Prop :=
  ∀ x y : ℝ, |x| ≤ 100 → |y| ≤ 100 → 10000 ≤ x^2+y^2 →
    (profile n 4 (10^14) (V n+y) (U n+x)) * (profile n 2 (10^14) (V n) (U n))^2 <
      (profile n 4 (10^14) (V n) (U n)) * (profile n 2 (10^14) (V n+y) (U n+x))^2

set_option maxHeartbeats 2000000 in
theorem edge_bound (n : ℕ) (hn : 8 ≤ n) (hn' : n ≤ 12) : strictEdge n := by
  intro x y hx hy he
  have hm (i j : ℕ) : -(100^i*100^j) ≤ x^i*y^j ∧ x^i*y^j ≤ 100^i*100^j := by
    rw [←abs_le,abs_mul,abs_pow,abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx i) (pow_le_pow_left₀ (abs_nonneg _) hy j)
      (by positivity) (by positivity)
  have hq : 0 ≤ x^2+2*(x*y)+y^2 := by nlinarith [sq_nonneg (x+y)]
  have h₁ := abs_le.mp hx
  have h₂ := abs_le.mp hy
  have h₃ := hm 3 0
  have h₄ := hm 2 1
  have h₅ := hm 1 2
  have h₆ := hm 0 3
  have h₇ := hm 4 0
  have h₈ := hm 3 1
  have h₉ := hm 2 2
  have h₁₀ := hm 1 3
  have h₁₁ := hm 0 4
  norm_num at h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
  interval_cases n <;> norm_num [profile,U,V,Nat.choose] <;> ring_nf <;>
    linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,hq,he,sq_nonneg x,sq_nonneg y]

private def ratio (n : ℕ) (i v u : ℝ) : ℝ :=
  profile n 4 i v u / (profile n 2 i v u)^2

private def chart (n : ℕ) (z : ℝ × ℝ) : ℝ :=
  ratio n (10^14) (V n + z.2) (U n + z.1)

private lemma positive (n : ℕ) (i v u : ℝ) (hi : i ≠ 0) :
    0 < profile n 2 i v u := by
  unfold profile
  positivity

private lemma chart_continuous (n : ℕ) : Continuous (chart n) := by
  unfold chart ratio
  apply Continuous.div
  · unfold profile
    fun_prop
  · unfold profile
    fun_prop
  · intro z
    exact pow_ne_zero _ (positive _ _ _ _ (by norm_num)).ne'

private lemma scale_profile (n k : ℕ) (a i v u : ℝ) :
    profile n k (a*i) (a*v) (a*u) = a^k * profile n k i v u := by
  unfold profile
  rw [show 3*(a*u) = a*(3*u) by ring,show a*u+2*(a*v) = a*(u+2*v) by ring,
    show a*i+2*(a*v) = a*(i+2*v) by ring,show 3*(a*i) = a*(3*i) by ring]
  simp only [mul_pow]
  ring

private lemma chart_ratio (n : ℕ) (i v u : ℝ) (hi : i ≠ 0) :
    chart n (10^14*u/i-U n,10^14*v/i-V n) = ratio n i v u := by
  unfold chart ratio
  simp only [show ∀ a b : ℝ, a + (b-a)=b by intros;ring]
  rw [show (10:ℝ)^14*u/i = (10^14/i)*u by ring,show (10:ℝ)^14*v/i = (10^14/i)*v by ring]
  have hs (k : ℕ) : profile n k (10^14) ((10^14/i)*v) ((10^14/i)*u) =
      (10^14/i)^k*profile n k i v u := by
    have h := scale_profile n k (10^14/i) i v u
    rw [div_mul_cancel₀ _ hi] at h
    exact h
  rw [hs,hs,mul_pow,← pow_mul]
  exact mul_div_mul_left _ _ (by positivity : (10^14/i:ℝ)^4 ≠ 0)

private def box : Set (ℝ × ℝ) := Icc (-100,-100) (100,100)

private lemma mem_box (x y : ℝ) : (x,y) ∈ box ↔ |x| ≤ 100 ∧ |y| ≤ 100 := by
  simp only [box,Set.mem_Icc,Prod.mk_le_mk,abs_le]
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩

private lemma box_optimum (n : ℕ) (hedge : strictEdge n) :
    ∃ x y : ℝ, |x| < 100 ∧ |y| < 100 ∧ IsMaxOn (chart n) box (x,y) := by
  have hc : IsCompact box := isCompact_Icc
  have h0 : ((0,0) : ℝ × ℝ) ∈ box := (mem_box ..).mpr (by norm_num)
  obtain ⟨⟨x,y⟩,hxy,hmax⟩ := hc.exists_isMaxOn ⟨_,h0⟩ (chart_continuous n).continuousOn
  obtain ⟨hx,hy⟩ := (mem_box ..).mp hxy
  have h : x^2+y^2 < 10000 := by
    by_contra! hh
    have h1 : chart n (x,y) < chart n (0,0) := by
      unfold chart ratio
      simp only [add_zero]
      exact (div_lt_div_iff₀ (pow_pos (positive _ _ _ _ (by norm_num)) _)
        (pow_pos (positive _ _ _ _ (by norm_num)) _)).mpr (hedge x y hx hy hh)
    exact (not_lt_of_ge (hmax h0)) h1
  refine ⟨x,y,?_,?_,hmax⟩
  · rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg y]
  · rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg x]

private lemma coord (z y a b : ℝ) :
    ContinuousAt (fun h : ℝ => 10^14*(y+b*h)/(1+a*h)-z) 0 := by
  fun_prop (disch := norm_num)

private lemma stationary (n : ℕ) (x y u v : ℝ) (hx : |x| < 100) (hy : |y| < 100)
    (hu : 10^14*u-U n = x) (hv : 10^14*v-V n = y) (hmax : IsMaxOn (chart n) box (x,y)) :
    station n u v (ratio n 1 v u) := by
  intro a b c
  let F := fun t : ℝ =>
    ratio n 1 v u * (profile n 2 (1+a*t) (v+b*t) (u+c*t))^2 -
      profile n 4 (1+a*t) (v+b*t) (u+c*t)
  have hF : F 0 = 0 := by
    simp only [F,mul_zero,add_zero,ratio]
    rw [div_mul_cancel₀ _ (pow_ne_zero _ (positive _ _ _ _ one_ne_zero).ne'),sub_self]
  have h₀ : chart n (x,y) = ratio n 1 v u := by
    simpa only [div_one,hu,hv] using chart_ratio n 1 v u one_ne_zero
  have hX : ∀ᶠ t : ℝ in 𝓝 0, |10^14*(u+c*t)/(1+a*t)-U n| < 100 :=
    (coord (U n) u a c).abs.eventually_lt continuousAt_const
      (by simpa only [mul_zero,add_zero,div_one,hu] using hx)
  have hY : ∀ᶠ t : ℝ in 𝓝 0, |10^14*(v+b*t)/(1+a*t)-V n| < 100 :=
    (coord (V n) v a b).abs.eventually_lt continuousAt_const
      (by simpa only [mul_zero,add_zero,div_one,hv] using hy)
  have hi : ∀ᶠ t : ℝ in 𝓝 0, 1+a*t ≠ 0 :=
    (show ContinuousAt (fun t : ℝ => 1+a*t) 0 by fun_prop).eventually_ne (by simp)
  have hl : IsLocalMin F 0 := by
    change ∀ᶠ t : ℝ in 𝓝 0, F 0 ≤ F t
    filter_upwards [hX,hY,hi] with t hu' hv' hi'
    have hq : chart n (10^14*(u+c*t)/(1+a*t)-U n,10^14*(v+b*t)/(1+a*t)-V n) ≤
        chart n (x,y) := hmax ((mem_box ..).mpr ⟨hu'.le,hv'.le⟩)
    rw [chart_ratio _ _ _ _ hi',h₀] at hq
    rw [hF]
    exact sub_nonneg.mpr ((div_le_iff₀ (pow_pos (positive n _ _ _ hi') _)).mp hq)
  have hf : DifferentiableAt ℝ F 0 := by
    unfold F profile
    fun_prop
  simpa only [hl.deriv_eq_zero] using hf.hasDerivAt

theorem local_solutions (n : ℕ) (hn : 8 ≤ n) (hn' : n ≤ 12) :
    ∃ u v : ℝ, |10^14*u - U n| ≤ 100 ∧ |10^14*v - V n| ≤ 100 ∧
      station n u v (profile n 4 1 v u / (profile n 2 1 v u)^2) := by
  obtain ⟨x,y,hx,hy,hmax⟩ := box_optimum n (edge_bound n hn hn')
  let u := (U n + x)/10^14
  let v := (V n + y)/10^14
  have hu : 10^14*u-U n=x := by unfold u;ring
  have hv : 10^14*v-V n=y := by unfold v;ring
  exact ⟨u,v,by rw [hu]; exact hx.le,by rw [hv]; exact hy.le,stationary n x y u v hx hy hu hv hmax⟩

end MOthree
end

noncomputable section
namespace MOthree

def g (u v : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then u else if m = 1 then v else 1

end MOthree
end

/-!


Let T be any triple and g_F be the function T ↦ g u v |F ∩ T|.
The sum of g_F over edges incident to i equals C+B·1(i∈T).
Summing over i gives the constant K=nC+3B. These two identities
recover first the constant function and then every vertex indicator.
Finally

  g_F = u + (v−u)∑_{i∈F} 1(i∈T) + A·1(F⊆T).

We recover each edge indicator and take their linear combination.
Thus the orbit coordinates generate the triple scores of all weights.
The three denominators are positive on the entire certified rectangle.
-/

noncomputable section
namespace MOthree
namespace Change
open Finset

variable {n : ℕ}

private def edges (n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard 2

private def chi (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ S then 1 else 0

private def A (u v : ℝ) : ℝ := 1-2*v+u
private def B (n : ℕ) (u v : ℝ) : ℝ := 2+((n:ℝ)-6)*v-((n:ℝ)-4)*u
private def C (n : ℕ) (u v : ℝ) : ℝ := 3*v+((n:ℝ)-4)*u
private def K (n : ℕ) (u v : ℝ) : ℝ := (n:ℝ)*C n u v+3*B n u v

private lemma positive (n : ℕ) (hn : 8 ≤ n) (hn' : n ≤ 12)
    (u v : ℝ) (hu : |10^14*u - U n| ≤ 100) (hv : |10^14*v - V n| ≤ 100) :
    0 < A u v ∧ 0 < B n u v ∧ 0 < K n u v := by
  rw [abs_le] at hu hv
  interval_cases n <;> norm_num [K,B,C,A,U,V] at hu hv ⊢ <;>
    refine ⟨?_,?_,?_⟩ <;> linarith only [hu,hv]

private lemma chi_sum (S F : Finset (Fin n)) :
    ∑ i ∈ F, chi S i = ((F ∩ S).card : ℝ) := by
  have h : F.filter (fun i => i ∈ S) = F ∩ S := by ext;simp
  simp only [chi,←sum_filter,h,sum_const,nsmul_eq_mul,mul_one]

private lemma edge_expansion (u v : ℝ) (e T : Finset (Fin n)) (he : e.card=2) :
    g u v (e ∩ T).card = u + (v-u)*(∑ i ∈ e, chi T i) +
      A u v * (if e ⊆ T then 1 else 0) := by
  rw [chi_sum]
  have he' : e ⊆ T ↔ (e ∩ T).card = 2 := by
    constructor
    · intro h
      rwa [inter_eq_left.mpr h]
    · intro h
      exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by omega))
  simp only [he']
  have h : (e ∩ T).card ≤ 2 := (card_le_card inter_subset_left).trans he.le
  generalize (e ∩ T).card = k at h ⊢
  interval_cases k <;> norm_num [g,A]
  ring

private lemma over_star (i : Fin n) (f : Finset (Fin n) → ℝ) :
    ∑ e ∈ edges n, f e * chi e i = ∑ j ∈ univ.erase i, f {j,i} := by
  simp only [chi,mul_ite,mul_one,mul_zero,←sum_filter]
  have hs : (edges n).filter (fun e => i ∈ e) =
      (univ.erase i).image (fun j => ({j,i} : Finset (Fin n))) := by
    ext e
    simp only [edges,mem_filter,mem_powersetCard,subset_univ,true_and,
      mem_image,mem_erase,mem_univ,and_true]
    constructor
    · rintro ⟨he,hi⟩
      obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp he
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact ⟨b,hab.symm,pair_comm _ _⟩
      · exact ⟨a,hab,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨card_pair_eq_two_iff.mpr hj,by simp⟩
  rw [hs,Finset.sum_image]
  intro j hj k _ h
  exact (insert_inj (show j ∉ ({i} : Finset (Fin n)) by
    simpa using (mem_erase.mp hj).1)).mp h

private lemma incident_sum (T : Finset (Fin n)) (ht : T.card=3) (i : Fin n) (x y : ℝ) :
    ∑ j ∈ univ.erase i, (if j ∈ T then x else y) =
      3*x + ((n:ℝ)-3)*y - (if i ∈ T then x else y) := by
  rw [eq_sub_iff_add_eq,Finset.sum_erase_add _ _ (mem_univ i)]
  have h (j : Fin n) : (if j ∈ T then x else y) = (x-y)*chi T j+y := by
    by_cases hj : j ∈ T <;> simp [chi,hj]
  simp only [h,sum_add_distrib,←Finset.mul_sum,chi_sum,univ_inter,ht,sum_const,
    nsmul_eq_mul,card_univ,Fintype.card_fin]
  push_cast
  ring

private lemma star_moment (T : Finset (Fin n)) (ht : T.card=3) (u v : ℝ) (i : Fin n) :
    ∑ e ∈ edges n, g u v (e ∩ T).card * chi e i =
      C n u v + B n u v * chi T i := by
  rw [over_star]
  by_cases hi : i ∈ T
  · rw [show ∑ j ∈ univ.erase i, g u v (({j,i} : Finset (Fin n)) ∩ T).card =
        ∑ j ∈ univ.erase i, (if j ∈ T then 1 else v) by
      apply sum_congr rfl
      intro j hj
      have hji := (mem_erase.mp hj).1
      rw [edge_expansion _ _ _ _ (card_pair_eq_two_iff.mpr hji)]
      by_cases h : j ∈ T <;> simp [A,chi,insert_subset_iff,hji,hi,h]
      ring]
    rw [incident_sum T ht]
    simp [chi,hi,B,C]
    ring
  · rw [show ∑ j ∈ univ.erase i, g u v (({j,i} : Finset (Fin n)) ∩ T).card =
        ∑ j ∈ univ.erase i, (if j ∈ T then v else u) by
      apply sum_congr rfl
      intro j hj
      have hji := (mem_erase.mp hj).1
      rw [edge_expansion _ _ _ _ (card_pair_eq_two_iff.mpr hji)]
      by_cases h : j ∈ T <;> simp [A,chi,insert_subset_iff,hi,h]]
    rw [incident_sum T ht]
    simp [chi,hi,C]
    ring

private def cstVec (u v : ℝ) (e : Finset (Fin n)) : ℝ :=
  (∑ i : Fin n, chi e i) / K n u v

private def pointVec (u v : ℝ) (i : Fin n) (e : Finset (Fin n)) : ℝ :=
  (chi e i - C n u v * cstVec u v e) / B n u v

private def deltaVec (u v : ℝ) (d e : Finset (Fin n)) : ℝ :=
  ((if e = d then 1 else 0) - u * cstVec u v e -
    (v-u) * (∑ i ∈ d, pointVec u v i e)) / A u v

private lemma cst_image (T : Finset (Fin n)) (ht : T.card=3)
    (u v : ℝ) (hk : 0 < K n u v) :
    ∑ e ∈ edges n, g u v (e ∩ T).card * cstVec u v e = 1 := by
  simp only [cstVec,←mul_div_assoc,←Finset.sum_div,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [star_moment T ht,sum_add_distrib,←Finset.mul_sum,chi_sum,univ_inter,ht,
    sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  rw [div_eq_iff hk.ne']
  unfold K
  push_cast
  ring

private lemma point_image (T : Finset (Fin n)) (ht : T.card=3) (u v : ℝ)
    (hb : 0 < B n u v) (hk : 0 < K n u v) (i : Fin n) :
    ∑ e ∈ edges n, g u v (e ∩ T).card * pointVec u v i e = chi T i := by
  simp only [pointVec,←mul_div_assoc,←Finset.sum_div,mul_sub,
    mul_left_comm _ (C n u v),Finset.sum_sub_distrib]
  rw [← Finset.mul_sum,star_moment T ht,cst_image T ht u v hk,div_eq_iff hb.ne']
  ring

private lemma delta_image (T : Finset (Fin n)) (ht : T.card=3) (u v : ℝ)
    (ha : 0 < A u v) (hb : 0 < B n u v) (hk : 0 < K n u v)
    (d : Finset (Fin n)) (hd : d ∈ edges n) :
    ∑ e ∈ edges n, g u v (e ∩ T).card * deltaVec u v d e =
      if d ⊆ T then 1 else 0 := by
  have hsum : ∑ e ∈ edges n, g u v (e ∩ T).card * (∑ i ∈ d, pointVec u v i e) =
      ∑ i ∈ d, chi T i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [point_image T ht u v hb hk]
  simp only [deltaVec,←mul_div_assoc,←Finset.sum_div,mul_sub,
    mul_left_comm _ u (cstVec u v _),mul_left_comm _ (v-u) (∑ i ∈ d, pointVec u v i _),
    Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,sum_ite_eq',if_pos hd]
  rw [← Finset.mul_sum,← Finset.mul_sum,cst_image T ht u v hk,hsum,
    edge_expansion u v d T (mem_powersetCard.mp hd).2,div_eq_iff ha.ne']
  ring

theorem move (n : ℕ) (hn : 8 ≤ n) (hn' : n ≤ 12)
    (u v : ℝ) (hu : |10^14*u - U n| ≤ 100) (hv : |10^14*v - V n| ≤ 100)
    (w : Finset (Fin n) → ℝ) :
    ∃ z : Finset (Fin n) → ℝ, ∀ T : Finset (Fin n), T.card = 3 →
      (∑ e ∈ T.powersetCard 2, w e) =
        ∑ e ∈ (univ : Finset (Fin n)).powersetCard 2, g u v (e ∩ T).card * z e := by
  obtain ⟨ha,hb,hk⟩ := positive n hn hn' u v hu hv
  refine ⟨fun e => ∑ d ∈ edges n, deltaVec u v d e * w d,?_⟩
  intro T ht
  have hs : T.powersetCard 2 = (edges n).filter (fun d => d ⊆ T) := by
    ext d
    simp only [edges,mem_filter,mem_powersetCard,subset_univ,true_and,and_comm]
  rw [hs,Finset.sum_filter]
  change _ = ∑ e ∈ edges n, _
  simp only [Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [←Finset.sum_mul,delta_image T ht u v ha hb hk d hd]
  simp

end Change

theorem move_weights (n : ℕ) (hn : 8 ≤ n) (hn' : n ≤ 12)
    (u v : ℝ) (hu : |10^14*u - U n| ≤ 100) (hv : |10^14*v - V n| ≤ 100)
    (w : Finset (Fin n) → ℝ) :
    ∃ z : Finset (Fin n) → ℝ, ∀ T : Finset (Fin n), T.card = 3 →
      (∑ e ∈ T.powersetCard 2, w e) =
        ∑ e ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, g u v (e ∩ T).card * z e :=
  Change.move n hn hn' u v hu hv w

end MOthree
end

/-!


Each trace S of a k-set along f has exactly choose(n−m,k−|S|)
extensions when |S|≤k. The other extensions are impossible.
-/

noncomputable section
namespace MOthree
open Finset

variable {m n : ℕ}

private def traceSet (f : Fin m ↪ Fin n) (T : Finset (Fin n)) :=
  (univ : Finset (Fin m)).filter (fun x => f x ∈ T)

private lemma trace_iff (f : Fin m ↪ Fin n) (T : Finset (Fin n)) (S : Finset (Fin m))
    (he : traceSet f T = S) (x : Fin m) : f x ∈ T ↔ x ∈ S := by
  rw [←he]
  simp [traceSet]

private lemma trace_subset (f : Fin m ↪ Fin n) (T : Finset (Fin n)) (S : Finset (Fin m))
    (he : traceSet f T = S) : S.map f ⊆ T := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  exact (trace_iff f T S he x).mpr hx

private lemma trace_card (f : Fin m ↪ Fin n) (S : Finset (Fin m)) (k : ℕ) (hs : S.card ≤ k) :
    (((univ : Finset (Fin n)).powersetCard k).filter (fun T => traceSet f T = S)).card =
      (n-m).choose (k-S.card) := by
  let E := ((univ : Finset (Fin m)).map f)ᶜ
  have hc : E.card = n-m := by simp [E,card_compl]
  have hU (x : Fin m) : f x ∉ E := by simp [E,mem_map']
  rw [← hc,← card_powersetCard]
  refine card_bij (fun T _ => T \ S.map f) ?_ ?_ ?_
  · intro T hT
    obtain ⟨hT,he⟩ := mem_filter.mp hT
    have hsT := trace_subset f T S he
    refine mem_powersetCard.mpr ⟨?_,?_⟩
    · intro y hy
      obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
      apply mem_compl.mpr
      intro h
      obtain ⟨x,_,rfl⟩ := mem_map.mp h
      exact hn (mem_map_of_mem f ((trace_iff f T S he x).mp hy))
    · rw [card_sdiff_of_subset hsT,card_map,(mem_powersetCard.mp hT).2]
  · intro T hT T' hT' he
    have h₁ := trace_subset f T S (mem_filter.mp hT).2
    have h₂ := trace_subset f T' S (mem_filter.mp hT').2
    have h := congrArg (fun F => S.map f ∪ F) he
    simp only [union_sdiff_self_eq_union,union_eq_right.mpr h₁,union_eq_right.mpr h₂] at h
    exact h
  · intro U hU'
    obtain ⟨hu,hu'⟩ := mem_powersetCard.mp hU'
    have hd : Disjoint (S.map f) U := by
      apply disjoint_left.mpr
      intro y hy hy'
      obtain ⟨x,_,rfl⟩ := mem_map.mp hy
      exact hU x (hu hy')
    refine ⟨S.map f ∪ U,?_,union_sdiff_cancel_left hd⟩
    apply mem_filter.mpr
    constructor
    · refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
      rw [card_union_of_disjoint hd,card_map,hu',Nat.add_sub_of_le hs]
    · ext x
      have h : f x ∉ U := fun hx => hU x (hu hx)
      simp [traceSet,mem_map',h]

theorem pull_sets (k : ℕ) (f : Fin m ↪ Fin n) (h : Finset (Fin m) → ℝ) :
    (∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
      h ((univ : Finset (Fin m)).filter (fun x => f x ∈ T))) =
    ∑ S ∈ (univ : Finset (Fin m)).powerset,
      (if S.card ≤ k then ((n-m).choose (k-S.card) : ℝ) * h S else 0) := by
  have he : ∀ T ∈ (univ : Finset (Fin n)).powersetCard k,
      traceSet f T ∈ (univ : Finset (Fin m)).powerset :=
    fun _ _ => mem_powerset.mpr (subset_univ _)
  refine (sum_fiberwise_of_maps_to' he h).symm.trans ?_
  apply sum_congr rfl
  intro S _
  by_cases hs : S.card ≤ k
  · rw [if_pos hs,sum_const,nsmul_eq_mul,trace_card f S k hs]
  · rw [if_neg hs]
    apply sum_eq_zero
    intro T hT
    obtain ⟨hT,he⟩ := mem_filter.mp hT
    have hw := card_le_card (trace_subset f T S he)
    rw [card_map,(mem_powersetCard.mp hT).2] at hw
    exact (hs hw).elim

lemma pull_triples (f : Fin m ↪ Fin n) (h : Finset (Fin m) → ℝ) :
    (∑ T ∈ (univ : Finset (Fin n)).powersetCard 3,
      h ((univ : Finset (Fin m)).filter (fun x => f x ∈ T))) =
    ∑ S ∈ (univ : Finset (Fin m)).powerset,
      (if S.card ≤ 3 then ((n-m).choose (3-S.card) : ℝ) * h S else 0) :=
  pull_sets 3 f h

end MOthree
end

noncomputable section
namespace MOthree

def dsum (n p : ℕ) (u v a b c : ℝ) : ℝ :=
  ((n-3).choose 3:ℝ)*(3*u)^p*(3*c) + 3*((n-3).choose 2:ℝ)*(u+2*v)^p*(c+2*b) +
    3*((n-3:ℕ):ℝ)*(1+2*v)^p*(a+2*b) + 3^p*(3*a)

lemma profile_deriv (n p : ℕ) (u v a b c : ℝ) :
    HasDerivAt (fun t : ℝ => profile n (p+1) (1+a*t) (v+b*t) (u+c*t))
      (((p:ℝ)+1)*dsum n p u v a b c) 0 := by
  have h (x y : ℝ) : HasDerivAt (fun t : ℝ => x+y*t) y 0 := by
    simpa only [mul_one] using (((hasDerivAt_id' (0:ℝ)).const_mul y).const_add x)
  have h₁ := (((h u c).const_mul 3).pow (p+1)).const_mul ((n-3).choose 3 : ℝ)
  have h₂ := (((h u c).add ((h v b).const_mul 2)).pow (p+1)).const_mul (3*((n-3).choose 2:ℝ))
  have h₃ := (((h 1 a).add ((h v b).const_mul 2)).pow (p+1)).const_mul (3*((n-3:ℕ):ℝ))
  have h₄ := ((h 1 a).const_mul 3).pow (p+1)
  have hs := ((h₁.add h₂).add h₃).add h₄
  convert hs using 1 <;> try rfl
  unfold dsum
  simp only [Pi.add_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,
    mul_zero,add_zero,mul_one]
  ring

theorem station_coeff {n : ℕ} {u v l : ℝ} (h : station n u v l) (a b c : ℝ) :
    l*profile n 2 1 v u * dsum n 1 u v a b c - dsum n 3 u v a b c = 0 := by
  have h₂ := ((profile_deriv n 1 u v a b c).pow 2).const_mul l
  have h₄ := profile_deriv n 3 u v a b c
  have he := (h₂.sub h₄).unique (h a b c)
  norm_num at he
  linarith only [he]

end MOthree
end

noncomputable section
namespace MOthree

def L (n : ℕ) : ℝ :=
  profile n 4 1 (V n / 10^14) (U n / 10^14) /
    (profile n 2 1 (V n / 10^14) (U n / 10^14))^2

set_option maxHeartbeats 3000000 in
private lemma center_error (n : ℕ) (hn : 8 ≤ n) (hn' : n ≤ 12)
    (x y : ℝ) (hx : |x| ≤ 100) (hy : |y| ≤ 100) :
    |profile n 4 1 ((V n+y)/10^14) ((U n+x)/10^14) -
      L n * (profile n 2 1 ((V n+y)/10^14) ((U n+x)/10^14))^2| ≤ 81/10^12 := by
  have hm (i j : ℕ) : -(100^i*100^j) ≤ x^i*y^j ∧ x^i*y^j ≤ 100^i*100^j := by
    rw [←abs_le,abs_mul,abs_pow,abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx i) (pow_le_pow_left₀ (abs_nonneg _) hy j)
      (by positivity) (by positivity)
  have h₁ := abs_le.mp hx
  have h₂ := abs_le.mp hy
  have h₃ := hm 3 0
  have h₄ := hm 2 1
  have h₅ := hm 1 2
  have h₆ := hm 0 3
  have h₇ := hm 4 0
  have h₈ := hm 3 1
  have h₉ := hm 2 2
  have h₁₀ := hm 1 3
  have h₁₁ := hm 0 4
  have h₁₂ := hm 2 0
  have h₁₃ := hm 1 1
  have h₁₄ := hm 0 2
  norm_num at h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄
  rw [abs_le]
  interval_cases n <;> norm_num [L,profile,U,V,Nat.choose] <;> ring_nf <;> constructor <;>
    linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄]

lemma l_close (n : ℕ) (hn : 8 ≤ n) (hn' : n ≤ 12) (u v : ℝ)
    (hu : |10^14*u-U n| ≤ 100) (hv : |10^14*v-V n| ≤ 100) :
    |profile n 4 1 v u / (profile n 2 1 v u)^2 - L n| ≤ (1:ℝ)/10^12 ∧ |L n| ≤ 1/2 := by
  constructor
  · have h := center_error n hn hn' _ _ hu hv
    rw [show (U n+(10^14*u-U n))/10^14=u by ring,
      show (V n+(10^14*v-V n))/10^14=v by ring] at h
    have h9 : 9 ≤ profile n 2 1 v u := by
      unfold profile
      apply le_add_of_nonneg_of_le (by positivity)
      norm_num
    have hp : 0 < (profile n 2 1 v u)^2 := by
      exact pow_pos (by linarith only [h9]) _
    rw [div_sub' hp.ne',mul_comm ((profile n 2 1 v u)^2) (L n),abs_div,abs_of_pos hp,div_le_iff₀ hp]
    refine h.trans ?_
    have hel := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9) h9 2
    linarith only [hel]
  · interval_cases n <;> norm_num [L,profile,U,V,Nat.choose]

end MOthree
end

/-! An exhaustive classification of multisets of four two-element sets.
The only equivalences used are relabeling, permuting the four sets, and
reversing the order in which a two-element set is written. -/

namespace MOnine
open Finset
variable {ι : Type} [DecidableEq ι]

lemma addEdge2 (x0 x1 : ι) (F : Finset ι → Prop)
    (p01 : F {x0,x1})
    (p0 : ∀ y, x0 ≠ y → x1 ≠ y → F {x0,y})
    (p1 : ∀ y, x0 ≠ y → x1 ≠ y → F {x1,y})
    (fresh : ∀ y z, x0 ≠ y → x0 ≠ z → x1 ≠ y → x1 ≠ z → y ≠ z → F {y,z})
    (E : Finset ι) (he : E.card = 2) : F E := by
  obtain ⟨y,z,hyz,rfl⟩ := card_eq_two.mp he
  have one (v : ι) (g0 : x0 ≠ v) (g1 : x1 ≠ v) (w : ι) (hvw : v ≠ w) : F {v,w} := by
    by_cases e0 : x0 = w
    · rw [← e0,pair_comm]
      exact p0 v g0 g1
    by_cases e1 : x1 = w
    · rw [← e1,pair_comm]
      exact p1 v g0 g1
    exact fresh v w g0 e0 g1 e1 hvw
  by_cases a0 : x0 = y
  · subst y
    have b0 := hyz
    by_cases b1 : x1 = z
    · rw [← b1]; exact p01
    exact p0 z b0 b1
  by_cases a1 : x1 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p01
    have b1 := hyz
    exact p1 z b0 b1
  exact one y a0 a1 z hyz

lemma addEdge3 (x0 x1 x2 : ι) (F : Finset ι → Prop)
    (p01 : F {x0,x1})
    (p02 : F {x0,x2})
    (p12 : F {x1,x2})
    (p0 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → F {x0,y})
    (p1 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → F {x1,y})
    (p2 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → F {x2,y})
    (fresh : ∀ y z, x0 ≠ y → x0 ≠ z → x1 ≠ y → x1 ≠ z → x2 ≠ y → x2 ≠ z → y ≠ z → F {y,z})
    (E : Finset ι) (he : E.card = 2) : F E := by
  obtain ⟨y,z,hyz,rfl⟩ := card_eq_two.mp he
  have one (v : ι) (g0 : x0 ≠ v) (g1 : x1 ≠ v) (g2 : x2 ≠ v) (w : ι) (hvw : v ≠ w) : F {v,w} := by
    by_cases e0 : x0 = w
    · rw [← e0,pair_comm]
      exact p0 v g0 g1 g2
    by_cases e1 : x1 = w
    · rw [← e1,pair_comm]
      exact p1 v g0 g1 g2
    by_cases e2 : x2 = w
    · rw [← e2,pair_comm]
      exact p2 v g0 g1 g2
    exact fresh v w g0 e0 g1 e1 g2 e2 hvw
  by_cases a0 : x0 = y
  · subst y
    have b0 := hyz
    by_cases b1 : x1 = z
    · rw [← b1]; exact p01
    by_cases b2 : x2 = z
    · rw [← b2]; exact p02
    exact p0 z b0 b1 b2
  by_cases a1 : x1 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p01
    have b1 := hyz
    by_cases b2 : x2 = z
    · rw [← b2]; exact p12
    exact p1 z b0 b1 b2
  by_cases a2 : x2 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p02
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p12
    have b2 := hyz
    exact p2 z b0 b1 b2
  exact one y a0 a1 a2 z hyz

lemma addEdge4 (x0 x1 x2 x3 : ι) (F : Finset ι → Prop)
    (p01 : F {x0,x1})
    (p02 : F {x0,x2})
    (p03 : F {x0,x3})
    (p12 : F {x1,x2})
    (p13 : F {x1,x3})
    (p23 : F {x2,x3})
    (p0 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → F {x0,y})
    (p1 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → F {x1,y})
    (p2 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → F {x2,y})
    (p3 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → F {x3,y})
    (fresh : ∀ y z, x0 ≠ y → x0 ≠ z → x1 ≠ y → x1 ≠ z → x2 ≠ y → x2 ≠ z → x3 ≠ y → x3 ≠ z → y ≠ z → F {y,z})
    (E : Finset ι) (he : E.card = 2) : F E := by
  obtain ⟨y,z,hyz,rfl⟩ := card_eq_two.mp he
  have one (v : ι) (g0 : x0 ≠ v) (g1 : x1 ≠ v) (g2 : x2 ≠ v) (g3 : x3 ≠ v) (w : ι) (hvw : v ≠ w) : F {v,w} := by
    by_cases e0 : x0 = w
    · rw [← e0,pair_comm]
      exact p0 v g0 g1 g2 g3
    by_cases e1 : x1 = w
    · rw [← e1,pair_comm]
      exact p1 v g0 g1 g2 g3
    by_cases e2 : x2 = w
    · rw [← e2,pair_comm]
      exact p2 v g0 g1 g2 g3
    by_cases e3 : x3 = w
    · rw [← e3,pair_comm]
      exact p3 v g0 g1 g2 g3
    exact fresh v w g0 e0 g1 e1 g2 e2 g3 e3 hvw
  by_cases a0 : x0 = y
  · subst y
    have b0 := hyz
    by_cases b1 : x1 = z
    · rw [← b1]; exact p01
    by_cases b2 : x2 = z
    · rw [← b2]; exact p02
    by_cases b3 : x3 = z
    · rw [← b3]; exact p03
    exact p0 z b0 b1 b2 b3
  by_cases a1 : x1 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p01
    have b1 := hyz
    by_cases b2 : x2 = z
    · rw [← b2]; exact p12
    by_cases b3 : x3 = z
    · rw [← b3]; exact p13
    exact p1 z b0 b1 b2 b3
  by_cases a2 : x2 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p02
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p12
    have b2 := hyz
    by_cases b3 : x3 = z
    · rw [← b3]; exact p23
    exact p2 z b0 b1 b2 b3
  by_cases a3 : x3 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p03
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p13
    by_cases b2 : x2 = z
    · rw [← b2,pair_comm]; exact p23
    have b3 := hyz
    exact p3 z b0 b1 b2 b3
  exact one y a0 a1 a2 a3 z hyz

lemma addEdge5 (x0 x1 x2 x3 x4 : ι) (F : Finset ι → Prop)
    (p01 : F {x0,x1})
    (p02 : F {x0,x2})
    (p03 : F {x0,x3})
    (p04 : F {x0,x4})
    (p12 : F {x1,x2})
    (p13 : F {x1,x3})
    (p14 : F {x1,x4})
    (p23 : F {x2,x3})
    (p24 : F {x2,x4})
    (p34 : F {x3,x4})
    (p0 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → F {x0,y})
    (p1 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → F {x1,y})
    (p2 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → F {x2,y})
    (p3 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → F {x3,y})
    (p4 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → F {x4,y})
    (fresh : ∀ y z, x0 ≠ y → x0 ≠ z → x1 ≠ y → x1 ≠ z → x2 ≠ y → x2 ≠ z → x3 ≠ y → x3 ≠ z → x4 ≠ y → x4 ≠ z → y ≠ z → F {y,z})
    (E : Finset ι) (he : E.card = 2) : F E := by
  obtain ⟨y,z,hyz,rfl⟩ := card_eq_two.mp he
  have one (v : ι) (g0 : x0 ≠ v) (g1 : x1 ≠ v) (g2 : x2 ≠ v) (g3 : x3 ≠ v) (g4 : x4 ≠ v) (w : ι) (hvw : v ≠ w) : F {v,w} := by
    by_cases e0 : x0 = w
    · rw [← e0,pair_comm]
      exact p0 v g0 g1 g2 g3 g4
    by_cases e1 : x1 = w
    · rw [← e1,pair_comm]
      exact p1 v g0 g1 g2 g3 g4
    by_cases e2 : x2 = w
    · rw [← e2,pair_comm]
      exact p2 v g0 g1 g2 g3 g4
    by_cases e3 : x3 = w
    · rw [← e3,pair_comm]
      exact p3 v g0 g1 g2 g3 g4
    by_cases e4 : x4 = w
    · rw [← e4,pair_comm]
      exact p4 v g0 g1 g2 g3 g4
    exact fresh v w g0 e0 g1 e1 g2 e2 g3 e3 g4 e4 hvw
  by_cases a0 : x0 = y
  · subst y
    have b0 := hyz
    by_cases b1 : x1 = z
    · rw [← b1]; exact p01
    by_cases b2 : x2 = z
    · rw [← b2]; exact p02
    by_cases b3 : x3 = z
    · rw [← b3]; exact p03
    by_cases b4 : x4 = z
    · rw [← b4]; exact p04
    exact p0 z b0 b1 b2 b3 b4
  by_cases a1 : x1 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p01
    have b1 := hyz
    by_cases b2 : x2 = z
    · rw [← b2]; exact p12
    by_cases b3 : x3 = z
    · rw [← b3]; exact p13
    by_cases b4 : x4 = z
    · rw [← b4]; exact p14
    exact p1 z b0 b1 b2 b3 b4
  by_cases a2 : x2 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p02
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p12
    have b2 := hyz
    by_cases b3 : x3 = z
    · rw [← b3]; exact p23
    by_cases b4 : x4 = z
    · rw [← b4]; exact p24
    exact p2 z b0 b1 b2 b3 b4
  by_cases a3 : x3 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p03
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p13
    by_cases b2 : x2 = z
    · rw [← b2,pair_comm]; exact p23
    have b3 := hyz
    by_cases b4 : x4 = z
    · rw [← b4]; exact p34
    exact p3 z b0 b1 b2 b3 b4
  by_cases a4 : x4 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p04
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p14
    by_cases b2 : x2 = z
    · rw [← b2,pair_comm]; exact p24
    by_cases b3 : x3 = z
    · rw [← b3,pair_comm]; exact p34
    have b4 := hyz
    exact p4 z b0 b1 b2 b3 b4
  exact one y a0 a1 a2 a3 a4 z hyz

lemma addEdge6 (x0 x1 x2 x3 x4 x5 : ι) (F : Finset ι → Prop)
    (p01 : F {x0,x1})
    (p02 : F {x0,x2})
    (p03 : F {x0,x3})
    (p04 : F {x0,x4})
    (p05 : F {x0,x5})
    (p12 : F {x1,x2})
    (p13 : F {x1,x3})
    (p14 : F {x1,x4})
    (p15 : F {x1,x5})
    (p23 : F {x2,x3})
    (p24 : F {x2,x4})
    (p25 : F {x2,x5})
    (p34 : F {x3,x4})
    (p35 : F {x3,x5})
    (p45 : F {x4,x5})
    (p0 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → x5 ≠ y → F {x0,y})
    (p1 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → x5 ≠ y → F {x1,y})
    (p2 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → x5 ≠ y → F {x2,y})
    (p3 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → x5 ≠ y → F {x3,y})
    (p4 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → x5 ≠ y → F {x4,y})
    (p5 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → x5 ≠ y → F {x5,y})
    (fresh : ∀ y z, x0 ≠ y → x0 ≠ z → x1 ≠ y → x1 ≠ z → x2 ≠ y → x2 ≠ z → x3 ≠ y → x3 ≠ z → x4 ≠ y → x4 ≠ z → x5 ≠ y → x5 ≠ z → y ≠ z → F {y,z})
    (E : Finset ι) (he : E.card = 2) : F E := by
  obtain ⟨y,z,hyz,rfl⟩ := card_eq_two.mp he
  have one (v : ι) (g0 : x0 ≠ v) (g1 : x1 ≠ v) (g2 : x2 ≠ v) (g3 : x3 ≠ v) (g4 : x4 ≠ v) (g5 : x5 ≠ v) (w : ι) (hvw : v ≠ w) : F {v,w} := by
    by_cases e0 : x0 = w
    · rw [← e0,pair_comm]
      exact p0 v g0 g1 g2 g3 g4 g5
    by_cases e1 : x1 = w
    · rw [← e1,pair_comm]
      exact p1 v g0 g1 g2 g3 g4 g5
    by_cases e2 : x2 = w
    · rw [← e2,pair_comm]
      exact p2 v g0 g1 g2 g3 g4 g5
    by_cases e3 : x3 = w
    · rw [← e3,pair_comm]
      exact p3 v g0 g1 g2 g3 g4 g5
    by_cases e4 : x4 = w
    · rw [← e4,pair_comm]
      exact p4 v g0 g1 g2 g3 g4 g5
    by_cases e5 : x5 = w
    · rw [← e5,pair_comm]
      exact p5 v g0 g1 g2 g3 g4 g5
    exact fresh v w g0 e0 g1 e1 g2 e2 g3 e3 g4 e4 g5 e5 hvw
  by_cases a0 : x0 = y
  · subst y
    have b0 := hyz
    by_cases b1 : x1 = z
    · rw [← b1]; exact p01
    by_cases b2 : x2 = z
    · rw [← b2]; exact p02
    by_cases b3 : x3 = z
    · rw [← b3]; exact p03
    by_cases b4 : x4 = z
    · rw [← b4]; exact p04
    by_cases b5 : x5 = z
    · rw [← b5]; exact p05
    exact p0 z b0 b1 b2 b3 b4 b5
  by_cases a1 : x1 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p01
    have b1 := hyz
    by_cases b2 : x2 = z
    · rw [← b2]; exact p12
    by_cases b3 : x3 = z
    · rw [← b3]; exact p13
    by_cases b4 : x4 = z
    · rw [← b4]; exact p14
    by_cases b5 : x5 = z
    · rw [← b5]; exact p15
    exact p1 z b0 b1 b2 b3 b4 b5
  by_cases a2 : x2 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p02
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p12
    have b2 := hyz
    by_cases b3 : x3 = z
    · rw [← b3]; exact p23
    by_cases b4 : x4 = z
    · rw [← b4]; exact p24
    by_cases b5 : x5 = z
    · rw [← b5]; exact p25
    exact p2 z b0 b1 b2 b3 b4 b5
  by_cases a3 : x3 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p03
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p13
    by_cases b2 : x2 = z
    · rw [← b2,pair_comm]; exact p23
    have b3 := hyz
    by_cases b4 : x4 = z
    · rw [← b4]; exact p34
    by_cases b5 : x5 = z
    · rw [← b5]; exact p35
    exact p3 z b0 b1 b2 b3 b4 b5
  by_cases a4 : x4 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p04
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p14
    by_cases b2 : x2 = z
    · rw [← b2,pair_comm]; exact p24
    by_cases b3 : x3 = z
    · rw [← b3,pair_comm]; exact p34
    have b4 := hyz
    by_cases b5 : x5 = z
    · rw [← b5]; exact p45
    exact p4 z b0 b1 b2 b3 b4 b5
  by_cases a5 : x5 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p05
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p15
    by_cases b2 : x2 = z
    · rw [← b2,pair_comm]; exact p25
    by_cases b3 : x3 = z
    · rw [← b3,pair_comm]; exact p35
    by_cases b4 : x4 = z
    · rw [← b4,pair_comm]; exact p45
    have b5 := hyz
    exact p5 z b0 b1 b2 b3 b4 b5
  exact one y a0 a1 a2 a3 a4 a5 z hyz

set_option maxHeartbeats 2000000 in
theorem classify (P : Finset ι → Finset ι → Finset ι → Finset ι → Prop)
    (ab : ∀ A B C D, P A B C D → P B A C D)
    (bc : ∀ A B C D, P A B C D → P A C B D)
    (cd : ∀ A B C D, P A B C D → P A B D C)
    (case1 : ∀ (x0 x1 : ι), x0 ≠ x1 → P {x0,x1} {x0,x1} {x0,x1} {x0,x1})
    (case2 : ∀ (x0 x1 x2 : ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → P {x0,x1} {x0,x1} {x0,x1} {x0,x2})
    (case3 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → P {x0,x1} {x0,x1} {x0,x1} {x2,x3})
    (case4 : ∀ (x0 x1 x2 : ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → P {x0,x1} {x0,x1} {x0,x2} {x0,x2})
    (case5 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → P {x0,x1} {x0,x1} {x0,x2} {x0,x3})
    (case6 : ∀ (x0 x1 x2 : ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → P {x0,x1} {x0,x1} {x0,x2} {x1,x2})
    (case7 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → P {x0,x1} {x0,x1} {x0,x2} {x1,x3})
    (case8 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → P {x0,x1} {x0,x1} {x0,x2} {x2,x3})
    (case9 : ∀ (x0 x1 x2 x3 x4 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → P {x0,x1} {x0,x1} {x0,x2} {x3,x4})
    (case10 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → P {x0,x1} {x0,x1} {x2,x3} {x2,x3})
    (case11 : ∀ (x0 x1 x2 x3 x4 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → P {x0,x1} {x0,x1} {x2,x3} {x2,x4})
    (case12 : ∀ (x0 x1 x2 x3 x4 x5 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → P {x0,x1} {x0,x1} {x2,x3} {x4,x5})
    (case13 : ∀ (x0 x1 x2 x3 x4 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → P {x0,x1} {x0,x2} {x0,x3} {x0,x4})
    (case14 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → P {x0,x1} {x0,x2} {x0,x3} {x1,x2})
    (case15 : ∀ (x0 x1 x2 x3 x4 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → P {x0,x1} {x0,x2} {x0,x3} {x1,x4})
    (case16 : ∀ (x0 x1 x2 x3 x4 x5 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → P {x0,x1} {x0,x2} {x0,x3} {x4,x5})
    (case17 : ∀ (x0 x1 x2 x3 x4 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → P {x0,x1} {x0,x2} {x1,x2} {x3,x4})
    (case18 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → P {x0,x1} {x0,x2} {x1,x3} {x2,x3})
    (case19 : ∀ (x0 x1 x2 x3 x4 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → P {x0,x1} {x0,x2} {x1,x3} {x2,x4})
    (case20 : ∀ (x0 x1 x2 x3 x4 x5 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → P {x0,x1} {x0,x2} {x1,x3} {x4,x5})
    (case21 : ∀ (x0 x1 x2 x3 x4 x5 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → P {x0,x1} {x0,x2} {x3,x4} {x3,x5})
    (case22 : ∀ (x0 x1 x2 x3 x4 x5 x6 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x0 ≠ x6 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x1 ≠ x6 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x2 ≠ x6 → x3 ≠ x4 → x3 ≠ x5 → x3 ≠ x6 → x4 ≠ x5 → x4 ≠ x6 → x5 ≠ x6 → P {x0,x1} {x0,x2} {x3,x4} {x5,x6})
    (case23 : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x0 ≠ x6 → x0 ≠ x7 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x1 ≠ x6 → x1 ≠ x7 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x2 ≠ x6 → x2 ≠ x7 → x3 ≠ x4 → x3 ≠ x5 → x3 ≠ x6 → x3 ≠ x7 → x4 ≠ x5 → x4 ≠ x6 → x4 ≠ x7 → x5 ≠ x6 → x5 ≠ x7 → x6 ≠ x7 → P {x0,x1} {x2,x3} {x4,x5} {x6,x7})
    (A B C D : Finset ι) (ha : A.card = 2) (hb : B.card = 2)
    (hc : C.card = 2) (hd : D.card = 2) : P A B C D := by
  have flip0 (i j : ι) (B C D : Finset ι) : P {i,j} B C D → P {j,i} B C D := by
    rw [pair_comm i j]; exact id
  have flip1 (i j : ι) (A C D : Finset ι) : P A {i,j} C D → P A {j,i} C D := by
    rw [pair_comm i j]; exact id
  have flip2 (i j : ι) (A B D : Finset ι) : P A B {i,j} D → P A B {j,i} D := by
    rw [pair_comm i j]; exact id
  have flip3 (i j : ι) (A B C : Finset ι) : P A B C {i,j} → P A B C {j,i} := by
    rw [pair_comm i j]; exact id
  have s3_1 : ∀ (x0 x1 : ι), x0 ≠ x1 → ∀ (D : Finset ι), D.card = 2 → P {x0,x1} {x0,x1} {x0,x1} D := by
    intro x0 x1 h01 D hd
    refine addEdge2 x0 x1 (fun E => P {x0,x1} {x0,x1} {x0,x1} E) ?_ ?_ ?_ ?_ D hd
    · exact case1 x0 x1 h01
    · intro x2 h02 h12
      exact case2 x0 x1 x2 h01 h02 h12
    · intro x2 h02 h12
      exact flip2 _ _ _ _ _ (flip1 _ _ _ _ _ (flip0 _ _ _ _ _ (case2 x1 x0 x2 (Ne.symm h01) h12 h02)))
    · intro x2 x3 h02 h03 h12 h13 h23
      exact case3 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
  have s3_2 : ∀ (x0 x1 x2 : ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → ∀ (D : Finset ι), D.card = 2 → P {x0,x1} {x0,x1} {x0,x2} D := by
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
  have s3_3 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → ∀ (D : Finset ι), D.card = 2 → P {x0,x1} {x0,x1} {x2,x3} D := by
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
  have s3_4 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → ∀ (D : Finset ι), D.card = 2 → P {x0,x1} {x0,x2} {x0,x3} D := by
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
  have s3_5 : ∀ (x0 x1 x2 : ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → ∀ (D : Finset ι), D.card = 2 → P {x0,x1} {x0,x2} {x1,x2} D := by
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
  have s3_6 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → ∀ (D : Finset ι), D.card = 2 → P {x0,x1} {x0,x2} {x1,x3} D := by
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
  have s3_7 : ∀ (x0 x1 x2 x3 x4 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → ∀ (D : Finset ι), D.card = 2 → P {x0,x1} {x0,x2} {x3,x4} D := by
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
  have s3_8 : ∀ (x0 x1 x2 x3 x4 x5 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → ∀ (D : Finset ι), D.card = 2 → P {x0,x1} {x2,x3} {x4,x5} D := by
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
  have s2_1 : ∀ (x0 x1 : ι), x0 ≠ x1 → ∀ (C D : Finset ι), C.card = 2 → D.card = 2 → P {x0,x1} {x0,x1} C D := by
    intro x0 x1 h01 C D hc hd
    refine addEdge2 x0 x1 (fun E => P {x0,x1} {x0,x1} E D) ?_ ?_ ?_ ?_ C hc
    · exact s3_1 x0 x1 h01 D hd
    · intro x2 h02 h12
      exact s3_2 x0 x1 x2 h01 h02 h12 D hd
    · intro x2 h02 h12
      exact flip1 _ _ _ _ _ (flip0 _ _ _ _ _ (s3_2 x1 x0 x2 (Ne.symm h01) h12 h02 D hd))
    · intro x2 x3 h02 h03 h12 h13 h23
      exact s3_3 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 D hd
  have s2_2 : ∀ (x0 x1 x2 : ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → ∀ (C D : Finset ι), C.card = 2 → D.card = 2 → P {x0,x1} {x0,x2} C D := by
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
  have s2_3 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → ∀ (C D : Finset ι), C.card = 2 → D.card = 2 → P {x0,x1} {x2,x3} C D := by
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
  have s1_1 : ∀ (x0 x1 : ι), x0 ≠ x1 → ∀ (B C D : Finset ι), B.card = 2 → C.card = 2 → D.card = 2 → P {x0,x1} B C D := by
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

open Finset
noncomputable section
namespace MOthree.Mark
variable {r n : ℕ}


abbrev Slot (r n : ℕ) := Fin r → Fin n
abbrev Pairs (r n : ℕ) := Fin r → Finset (Fin n)
def matching (P : Pairs r n) : Prop :=
  (∀ i, (P i).card=2) ∧ ∀ i j, i ≠ j → Disjoint (P i) (P j)
def hit (s t : Slot r n) (P : Pairs r n) : Prop :=
  matching P ∧ ∀ i, s i ∈ P i ∧ t i ∈ P i

def separated (s t : Slot r n) : Prop :=
  ∀ i j, i ≠ j → Disjoint ({s i,t i} : Finset (Fin n)) {s j,t j}

def equalSlots (s t : Slot r n) := univ.filter (fun i => s i=t i)
def used (s t : Slot r n) := univ.biUnion (fun i => ({s i,t i} : Finset (Fin n)))
abbrev Fill (s t : Slot r n) := (↥(equalSlots s t) ↪ ↥((used s t)ᶜ : Finset (Fin n)))

lemma s_used (s t : Slot r n) (i : Fin r) : s i ∈ used s t :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_insert_self ..⟩
lemma t_used (s t : Slot r n) (i : Fin r) : t i ∈ used s t :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_insert_of_mem (mem_singleton_self _)⟩

lemma hit_sep {s t : Slot r n} {P : Pairs r n} (h : hit s t P) : separated s t := by
  intro i j hij
  exact (h.1.2 i j hij).mono (by simp [insert_subset_iff,h.2 i]) (by simp [insert_subset_iff,h.2 j])

def complete (s t : Slot r n) (f : Fill s t) : Pairs r n :=
  fun i => if h : s i=t i then {s i,(f ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩).val} else {s i,t i}

lemma free (s t : Slot r n) (f : Fill s t) (i : ↥(equalSlots s t)) :
    (f i).val ∉ used s t :=
  mem_compl.mp (f i).property

lemma complete_mem {s t : Slot r n} {f : Fill s t} {i : Fin r} {x : Fin n}
    (h : x ∈ complete s t f i) :
    x ∈ ({s i,t i} : Finset (Fin n)) ∨
      ∃ hi : i ∈ equalSlots s t, x = (f ⟨i,hi⟩).val := by
  unfold complete at h
  split at h
  next he =>
    rw [mem_insert, mem_singleton] at h
    rcases h with rfl|h
    · exact Or.inl (mem_insert_self ..)
    · exact Or.inr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,h⟩
  next => exact Or.inl h

lemma complete_hit {s t : Slot r n} (h : separated s t) (f : Fill s t) :
    hit s t (complete s t f) := by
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

lemma complete_inj (s t : Slot r n) : Function.Injective (complete s t) := by
  intro f g h
  ext i : 1
  apply Subtype.ext
  have hi := (mem_filter.mp i.property).2
  have h' := congrFun h i.val
  unfold complete at h'
  rw [dif_pos hi,dif_pos hi] at h'
  have hf : (f i).val ∈ ({s i.val,(g i).val} : Finset (Fin n)) := by
    rw [← h']
    exact mem_insert_of_mem (mem_singleton_self _)
  rw [mem_insert,mem_singleton] at hf
  exact hf.resolve_left (fun e => free s t f i (e.symm ▸ s_used s t i.val))

end MOthree.Mark
end

open Finset
noncomputable section
namespace MOthree.Mark
variable {r n : ℕ}


lemma hit_complete {s t : Slot r n} {P : Pairs r n} (h : hit s t P) :
    ∃ f : Fill s t, complete s t f = P := by
  have h1 (i : Fin r) : ∃ q, (P i).erase (s i) = {q} := by
    apply card_eq_one.mp
    rw [card_erase_of_mem (h.2 i).1,h.1.1 i]
  choose q hq using h1
  have hqm (i : Fin r) : q i ≠ s i ∧ q i ∈ P i := by
    exact mem_erase.mp (show q i ∈ (P i).erase (s i) by rw [hq]; simp)
  have hf (i : ↥(equalSlots s t)) : q i.val ∉ used s t := by
    intro hv
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hv
    rcases eq_or_ne i.val j with e|e
    · subst j
      simp [(mem_filter.mp i.property).2.symm,(hqm i).1] at hj
    · exact disjoint_left.mp (h.1.2 _ _ e) (hqm i).2
        ((show ({s j,t j} : Finset (Fin n)) ⊆ P j by simp [insert_subset_iff,h.2 j]) hj)
  let f : Fill s t := {
    toFun := fun i => ⟨q i,mem_compl.mpr (hf i)⟩
    inj' := by
      intro i j e
      have eq : q i=q j := congrArg Subtype.val e
      apply Subtype.ext
      by_contra ne
      exact disjoint_left.mp (h.1.2 _ _ ne) (hqm i).2 (eq.symm ▸ (hqm j).2) }
  refine ⟨f,?_⟩
  funext i
  apply eq_of_subset_of_card_le
  · unfold complete
    split
    next =>
      change ({s i,q i} : Finset (Fin n)) ⊆ P i
      simp [insert_subset_iff,(h.2 i).1,(hqm i).2]
    next => simp [insert_subset_iff,h.2 i]
  · rw [(complete_hit (hit_sep h) f).1.1, h.1.1]

lemma used_card {s t : Slot r n} (h : separated s t) :
    (used s t).card + (equalSlots s t).card = 2*r := by
  have g : (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
      (fun i => ({s i,t i} : Finset (Fin n))) := by
    intro i _ j _ hij; exact h i j hij
  unfold used equalSlots
  rw [card_biUnion g, ← show (∑ i, if s i=t i then (1:ℕ) else 0) =
    (univ.filter (fun i => s i=t i)).card by simpa using
      (sum_boole (R:=ℕ) (fun i => s i=t i) univ), ← sum_add_distrib]
  have hh (i : Fin r) : ({s i,t i} : Finset (Fin n)).card +
      (if s i=t i then (1:ℕ) else 0) = 2 := by
    by_cases hi : s i=t i
    · simp [hi]
    · rw [card_pair hi, if_neg hi, add_zero]
  simp [hh,mul_comm]

open scoped Classical in
lemma count_hit {s t : Slot r n} (h : separated s t) :
    (univ.filter (hit s t)).card =
    (n+(equalSlots s t).card-2*r).descFactorial (equalSlots s t).card := by
  classical
  let f : Fill s t → {P : Pairs r n // hit s t P} :=
    fun z => ⟨complete s t z,complete_hit h z⟩
  have bf : Function.Bijective f := by
    refine ⟨fun i j h' => complete_inj _ _ (congrArg Subtype.val h'),?_⟩
    intro P
    obtain ⟨z,hz⟩ := hit_complete P.property
    exact ⟨z,Subtype.ext hz⟩
  rw [← Fintype.card_subtype, ← Fintype.card_congr (Equiv.ofBijective f bf),
    Fintype.card_embedding_eq, Fintype.card_coe,Fintype.card_coe,card_compl,Fintype.card_fin]
  have h1 := used_card h
  congr 1
  omega

end MOthree.Mark
end

open Finset
noncomputable section
namespace MOthree.Mark
variable {r n : ℕ}


/-- The signed incidence of a vertex with an ordered two-element set. -/
def orient (P : Finset (Fin n)) (x : Fin n) : ℝ :=
  if x ∈ P then (if ∃ z ∈ P, x<z then 1 else -1) else 0

lemma orient_prod {P : Finset (Fin n)} (hc : P.card=2) (i j : Fin n) :
    orient P i * orient P j =
      (if i=j then (1:ℝ) else -1) * (if i∈P ∧ j∈P then 1 else 0) := by
  by_cases hi : i∈P
  · by_cases hj : j∈P
    · by_cases ij : i=j
      · subst j
        simp only [orient,hi,if_true,and_self,mul_one]
        split <;> norm_num
      have he : ({i,j} : Finset (Fin n)) = P := by
        apply eq_of_subset_of_card_le (by simp [insert_subset_iff,hi,hj])
        rw [card_pair ij,hc]
      rw [← he]
      rcases lt_or_gt_of_ne ij with h|h
      · simp [orient,ij,h,not_lt.mpr h.le]
      · simp [orient,ij,h,not_lt.mpr h.le]
    · simp [orient,hj]
  · simp [orient,hi]

def signRow (P : Pairs r n) (s : Slot r n) : ℝ :=
  ∏ i, orient (P i) (s i)

open scoped Classical in
def kernel (s t : Slot r n) : ℝ :=
  if separated s t then
    (-1:ℝ)^(r-(equalSlots s t).card) *
      ((n+(equalSlots s t).card-2*r).descFactorial (equalSlots s t).card : ℝ)
  else 0

lemma sign_coeff (s t : Slot r n) :
    ∏ i, (if s i=t i then (1:ℝ) else -1) =
    (-1:ℝ)^(r-(equalSlots s t).card) := by
  rw [prod_ite (fun _ => (1:ℝ)) (fun _ => (-1:ℝ)), prod_const_one, one_mul, prod_const]
  have e : (univ.filter (fun i => ¬s i=t i)) = (equalSlots s t)ᶜ := by
    ext i; simp [equalSlots]
  rw [e,card_compl,Fintype.card_fin]

open scoped Classical in
lemma kernel_eq (s t : Slot r n) :
    kernel s t =
      ∑ P ∈ univ.filter (matching (r:=r) (n:=n)), signRow P s * signRow P t := by
  classical
  have e (P : Pairs r n) :
      (if matching P then signRow P s * signRow P t else 0) =
        (-1:ℝ)^(r-(equalSlots s t).card) * (if hit s t P then 1 else 0) := by
    by_cases hP : matching P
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
    have ze : univ.filter (hit s t) = ∅ := by
      ext P
      simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      exact fun he => h (hit_sep he)
    rw [ze,card_empty,Nat.cast_zero,mul_zero]

end MOthree.Mark
end

open Finset
noncomputable section
namespace MOthree.Mark
variable {r n : ℕ}


open scoped Classical

abbrev Edge (n : ℕ) := Finset (Fin n)
abbrev Vec := Fin 26 → ℝ
abbrev Block := Fin 6 → Fin 6 → ℝ

def Positive (B : Block) : Prop :=
  ∀ x : Fin 6 → ℝ, 0 ≤ ∑ i, ∑ j, B i j * x i * x j

def slots (r : ℕ) (E : Edge n) : Finset (Slot r n) :=
  univ.filter (fun s => Function.Injective s ∧ ∀ i, s i ∈ E)

lemma slots_mem {E : Edge n} {s : Slot r n} :
    s ∈ slots r E ↔ Function.Injective s ∧ ∀ i, s i ∈ E := by simp [slots]

def masks (A : Edge n) (s : Slot r n) := ∑ i, if s i ∈ A then 2^i.val else 0

def index (r d a b : ℕ) : Fin 6 :=
  match r,d,min a b,max a b with
  | 0,2,_,_ => 0 | 0,3,_,_ => 1 | 0,_,_,_ => 2
  | 1,2,_,_ => 0 | 1,3,0,_ => 1 | 1,3,_,_ => 2 | 1,_,_,_ => 3
  | 2,2,_,_ => 0 | 2,3,1,2 => 1 | 2,3,1,_ => 2 | 2,3,_,_ => 3
  | 2,_,0,_ => 4 | 2,_,_,_ => 5
  | 3,3,3,5 => 0 | 3,3,3,_ => 1 | 3,3,_,_ => 2
  | 3,_,1,_ => 3 | 3,_,2,_ => 4 | 3,_,_,_ => 5
  | _,_,3,_ => 0 | _,_,5,_ => 1 | _,_,_,_ => 2

def role (A B : Edge n) (s : Slot r n) : Fin 6 :=
  index r (A ∪ B).card (masks A s) (masks B s)

lemma role_comm (A B : Edge n) (s : Slot r n) : role A B s = role B A s := by
  unfold role index
  rw [union_comm A B,min_comm (masks A s),max_comm (masks A s)]

def value (v : ℕ) (s t : Slot r n) : ℝ :=
  if separated s t then
    (-1:ℝ)^(r-(equalSlots s t).card) *
      ((v+(equalSlots s t).card-2*r).descFactorial (equalSlots s t).card : ℝ)
  else 0

def gram (v r : ℕ) (H : Block) (A B C D : Edge n) : ℝ :=
  ∑ s ∈ slots r (A ∪ B), ∑ t ∈ slots r (C ∪ D),
    H (role A B s) (role C D t) * value v s t

lemma gram_ab (v r : ℕ) (H : Block) (A B C D : Edge n) :
    gram v r H B A C D = gram v r H A B C D := by
  unfold gram
  simp only [role_comm B A,union_comm B A]

lemma gram_cd (v r : ℕ) (H : Block) (A B C D : Edge n) :
    gram v r H A B D C = gram v r H A B C D := by
  unfold gram
  simp only [role_comm D C,union_comm D C]

lemma value_swap (v : ℕ) (s t : Slot r n) : value v s t = value v t s := by
  have h : separated s t ↔ separated t s := by
    unfold separated
    simp only [fun i => pair_comm (s i) (t i)]
  have g : equalSlots s t = equalSlots t s := by
    ext i; simp [equalSlots,eq_comm]
  simp only [value,h,g]

lemma gram_swap (v r : ℕ) (H : Block) (hs : ∀ i j, H i j=H j i) (A B C D : Edge n) :
    gram v r H C D A B = gram v r H A B C D := by
  unfold gram
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by rw [hs,value_swap]))

end MOthree.Mark
end

open Finset
noncomputable section
namespace MOthree.Mark
variable {r n : ℕ}


open scoped Classical

abbrev V6 := Fin 6 → ℝ
def bil (H : Block) (x y : V6) := ∑ i, ∑ j, H i j * x i * y j

lemma bil_left {ι : Type} (H : Block) (e : Finset ι) (x : ι → V6) (a : ι → ℝ) (y : V6) :
    bil H (fun i => ∑ p ∈ e, x p i*a p) y = ∑ p ∈ e, bil H (x p) y*a p := by
  unfold bil
  simp only [mul_sum,sum_mul]
  rw [sum_comm (s:=e)]
  exact sum_congr rfl (fun i _ => by
    rw [sum_comm (s:=e)]
    exact sum_congr rfl (fun j _ => sum_congr rfl (fun p _ => by ring)))

lemma bil_right {ι : Type} (H : Block) (e : Finset ι) (x : ι → V6) (a : ι → ℝ) (y : V6) :
    bil H y (fun i => ∑ p ∈ e, x p i*a p) = ∑ p ∈ e, bil H y (x p)*a p := by
  unfold bil
  simp only [mul_sum,sum_mul]
  rw [sum_comm (s:=e)]
  exact sum_congr rfl (fun i _ => by
    rw [sum_comm (s:=e)]
    exact sum_congr rfl (fun j _ => sum_congr rfl (fun p _ => by ring)))

def atom (A B : Edge n) (s : Slot r n) : V6 :=
  fun i => if i=role A B s then 1 else 0
def feature (P : Pairs r n) (A B : Edge n) : V6 :=
  fun i => ∑ s ∈ slots r (A ∪ B), atom A B s i * signRow P s

lemma gram_eq (r : ℕ) (H : Block) (A B C D : Edge n) :
    gram n r H A B C D =
      ∑ P ∈ univ.filter (matching (r:=r) (n:=n)),
        bil H (feature P A B) (feature P C D) := by
  have h (P : Pairs r n) :
      bil H (feature P A B) (feature P C D) =
      ∑ s ∈ slots r (A ∪ B), ∑ t ∈ slots r (C ∪ D),
        H (role A B s) (role C D t) * (signRow P s * signRow P t) := by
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

def quad4 (E : Finset (Edge n)) (w : Edge n → ℝ) (G : Edge n → Edge n → Edge n → Edge n → ℝ) :=
  ∑ A ∈ E, ∑ B ∈ E, ∑ C ∈ E, ∑ D ∈ E, G A B C D*w A*w B*w C*w D

lemma feature_pos (H : Block) (hH : Positive H) (E : Finset (Edge n))
    (w : Edge n → ℝ) (F : Edge n → Edge n → V6) :
    0 ≤ quad4 E w (fun A B C D => bil H (F A B) (F C D)) := by
  let y : Edge n → V6 := fun A i => ∑ B ∈ E, F A B i*w B
  have hp : 0 ≤ bil H (fun i => ∑ A ∈ E, y A i*w A) (fun i => ∑ A ∈ E, y A i*w A) := hH _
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

lemma quad4_sum {ι : Type} (E : Finset (Edge n)) (w : Edge n → ℝ) (s : Finset ι)
    (g : ι → Edge n → Edge n → Edge n → Edge n → ℝ) :
    quad4 E w (fun A B C D => ∑ i ∈ s,g i A B C D) = ∑ i ∈ s, quad4 E w (g i) := by
  simp only [quad4,sum_mul]
  rw [sum_comm (s:=s)]
  refine sum_congr rfl (fun A _ => ?_)
  rw [sum_comm (s:=s)]
  refine sum_congr rfl (fun B _ => ?_)
  rw [sum_comm (s:=s)]
  refine sum_congr rfl (fun C _ => ?_)
  rw [sum_comm (s:=s)]

lemma gram_pos (r : ℕ) (H : Block) (hH : Positive H)
    (E : Finset (Edge n)) (w : Edge n → ℝ) :
    0 ≤ quad4 E w (gram n r H) := by
  have e : gram n r H = fun A B C D =>
      ∑ P ∈ univ.filter (matching (r:=r) (n:=n)),
        bil H (feature P A B) (feature P C D) := by
    funext A B C D; exact gram_eq r H A B C D
  rw [e,quad4_sum E w _ (fun P A B C D => bil H (feature P A B) (feature P C D))]
  exact sum_nonneg (fun P _ => feature_pos H hH E w (feature P))

end MOthree.Mark
end

open Finset
noncomputable section
namespace MOthree.Mark
variable {r n : ℕ}


open scoped Classical
variable {m : ℕ}

lemma value_inj (v : ℕ) (f : Fin m ↪ Fin n) (s t : Slot r m) :
    value v (f ∘ s) (f ∘ t) = value v s t := by
  have eq : equalSlots (f ∘ s) (f ∘ t) = equalSlots s t := by
    ext i; simp [equalSlots]
  have sep : separated (f ∘ s) (f ∘ t) ↔ separated s t := by
    simp [separated,disjoint_insert_left,disjoint_singleton_left]
  simp only [value,eq,sep]

lemma role_inj (f : Fin m ↪ Fin n) (A B : Edge m) (s : Slot r m) :
    role (A.map f) (B.map f) (f ∘ s) = role A B s := by
  simp [role, masks,← map_union]

lemma slots_inj (r : ℕ) (f : Fin m ↪ Fin n) (A : Edge m) :
    slots r (A.map f) = (slots r A).image (fun s => f ∘ s) := by
  ext t
  constructor
  · intro h
    obtain ⟨hi,hA⟩ := slots_mem.mp h
    have hE (i : Fin r) : ∃ v ∈ A, f v = t i := mem_map.mp (hA i)
    choose s hs he using hE
    have hij : Function.Injective s := by
      intro i j eq
      exact hi (by rw [← he i,← he j,eq])
    exact mem_image.mpr ⟨s,slots_mem.mpr ⟨hij,hs⟩,funext he⟩
  · intro h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    obtain ⟨hi,hA⟩ := slots_mem.mp hs
    exact slots_mem.mpr ⟨f.injective.comp hi,fun i => mem_map.mpr ⟨s i,hA i,rfl⟩⟩

lemma gram_inj (v r : ℕ) (H : Block) (f : Fin m ↪ Fin n) (A B C D : Edge m) :
    gram v r H (A.map f) (B.map f) (C.map f) (D.map f) = gram v r H A B C D := by
  have hi : Function.Injective (fun s : Slot r m => f ∘ s) := by
    intro s t h
    exact funext (fun i => f.injective (congrFun h i))
  simp only [gram,← map_union,slots_inj,sum_image hi.injOn,value_inj,role_inj]

end MOthree.Mark
end

open Finset
noncomputable section
namespace MOthree.Mark
variable {r n : ℕ}


/-- Enumerate injections into a short list of distinct labels. -/
def consS (x : Fin n) (s : Slot r n) : Slot (r+1) n :=
  Fin.cons (α:=fun _ => Fin n) x s

def arrange : (r : ℕ) → List (Fin n) → List (Slot r n)
  | 0, _ => [Fin.elim0]
  | r+1, xs => xs.flatMap (fun x => (arrange r (xs.erase x)).map (consS x))

lemma consS_zero (x : Fin n) (s : Slot r n) : consS x s 0 = x := rfl
lemma consS_succ (x : Fin n) (s : Slot r n) (i : Fin r) : consS x s i.succ = s i := rfl

lemma arrange_nodup (r : ℕ) {xs : List (Fin n)} (hx : xs.Nodup) :
    (arrange r xs).Nodup := by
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

lemma arrange_mem {r : ℕ} {xs : List (Fin n)} (hx : xs.Nodup) (s : Slot r n) :
    s ∈ arrange r xs ↔ Function.Injective s ∧ ∀ i, s i ∈ xs := by
  induction r generalizing xs with
  | zero =>
    have h0 : s=Fin.elim0 := by funext i; exact Fin.elim0 i
    exact ⟨fun _ => ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun _ => by simp [h0,arrange]⟩
  | succ r ih =>
    rw [arrange,List.mem_flatMap]
    constructor
    · rintro ⟨x,hx',hs⟩
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
      obtain ⟨hi,hj⟩ := (ih (hx.erase x) t).mp ht
      have hh (i : Fin r) : t i ≠ x ∧ t i ∈ xs := hx.mem_erase_iff.mp (hj i)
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

lemma arrange_slots (r : ℕ) {xs : List (Fin n)} (hx : xs.Nodup) :
    (arrange r xs).toFinset = slots r xs.toFinset := by
  ext s
  simp [arrange_mem hx,slots_mem]

end MOthree.Mark
end

open Finset
noncomputable section
namespace MOthree.Mark
variable {r n : ℕ}


/-- Count repetitions before taking a linear combination over the reals. -/
def bump {α : Type} [DecidableEq α] (x : α) : List (α × ℕ) → List (α × ℕ)
  | [] => [(x,1)]
  | (k,m)::t => if x=k then (k,m+1)::t else (k,m)::bump x t

def freq {α : Type} [DecidableEq α] (xs : List α) : List (α × ℕ) :=
  xs.foldr bump []

def total {α : Type} (f : α → ℝ) (b : List (α × ℕ)) : ℝ :=
  (b.map (fun p => (p.2:ℝ)*f p.1)).sum

lemma bump_total {α : Type} [DecidableEq α] (x : α) (f : α → ℝ)
    (b : List (α × ℕ)) :
    total f (bump x b) = f x + total f b := by
  unfold total
  induction b with
  | nil => simp [bump]
  | cons p l ih =>
    rcases p with ⟨k,m⟩
    by_cases h : x=k
    · subst k
      simp [bump,add_mul,add_comm,add_assoc,add_left_comm]
    · simp only [bump,if_neg h,List.map_cons,List.sum_cons,ih]
      ring

lemma freq_total {α : Type} [DecidableEq α] (f : α → ℝ) (xs : List α) :
    total f (freq xs) = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show freq (x::xs) = bump x (freq xs) from rfl,bump_total,ih]
    simp

lemma flat_total {α β : Type} (xs : List α) (g : α → List β) (f : β → ℝ) :
    ((xs.flatMap g).map f).sum = (xs.map (fun a => ((g a).map f).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

abbrev Tag := Fin 6 × Fin 6 × ℕ

def compatible (s t : Slot r n) : Bool :=
  (List.finRange r).all (fun i => (List.finRange r).all (fun j =>
    i==j || (s i != s j && s i != t j && t i != s j && t i != t j)))

lemma compatible_eq (s t : Slot r n) : compatible s t = true ↔ separated s t := by
  simp only [compatible,List.all_eq_true,List.mem_finRange,forall_const,Bool.or_eq_true,
    Bool.and_eq_true,beq_iff_eq,bne_iff_ne,separated]
  constructor
  · intro h i j hij
    obtain ⟨⟨⟨e,f⟩,g⟩,k⟩ := (h i j).resolve_left hij
    simp [Ne.symm e,Ne.symm f,Ne.symm g,Ne.symm k]
  · intro h i j
    rcases eq_or_ne i j with e|e
    · exact Or.inl e
    · have d := h i j e
      simp at d
      exact Or.inr ⟨⟨⟨Ne.symm d.1.1,Ne.symm d.2.1⟩,Ne.symm d.1.2⟩,Ne.symm d.2.2⟩

def neqSlots (s t : Slot r n) := ((List.finRange r).filter (fun i => s i==t i)).length

lemma neqSlots_eq (s t : Slot r n) : neqSlots s t = (equalSlots s t).card := by
  unfold neqSlots
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange r).filter (fun i => s i==t i))]
  congr 1
  ext i; simp [equalSlots]

def contribution (r v : ℕ) (H : Block) (p : Tag) :=
  H p.1 p.2.1 * ((-1:ℝ)^(r-p.2.2) * ((v+p.2.2-2*r).descFactorial p.2.2 : ℝ))

def atomList (A B C D : Edge n) (s t : Slot r n) : List Tag :=
  if compatible s t then [(role A B s,role C D t,neqSlots s t)] else []

def marks (r : ℕ) (A B C D : Edge n) (xs ys : List (Fin n)) : List (Tag × ℕ) :=
  freq ((arrange r xs).flatMap fun s =>
    (arrange r ys).flatMap fun t => atomList A B C D s t)

lemma point_total (r v : ℕ) (H : Block) (A B C D : Edge n) (s t : Slot r n) :
    ((atomList A B C D s t).map (contribution r v H)).sum =
      H (role A B s) (role C D t) * value v s t := by
  classical
  by_cases h : separated s t <;>
    simp [atomList,compatible_eq,h,contribution,neqSlots_eq,value]

lemma marks_eq (r v : ℕ) (H : Block) (A B C D : Edge n)
    (xs ys : List (Fin n)) (hx : xs.Nodup) (hy : ys.Nodup)
    (ex : xs.toFinset=A∪B) (ey : ys.toFinset=C∪D) :
    gram v r H A B C D =
      total (contribution r v H) (marks r A B C D xs ys) := by
  unfold gram marks
  rw [← ex,← ey,← arrange_slots r hx,← arrange_slots r hy,
      List.sum_toFinset _ (arrange_nodup r hx),freq_total,flat_total]
  simp only [flat_total,point_total,List.sum_toFinset _ (arrange_nodup r hy)]

end MOthree.Mark
end

open Finset
noncomputable section
namespace MOthree.Mark
variable {r n : ℕ}


/-- Dense rows, with zero entries implicitly padded at the right. -/
abbrev Row := List ℤ
abbrev RSeq := ℕ → ℝ
abbrev Sparse := List (ℕ × ℤ)

def sh (x : RSeq) : RSeq := fun i => x (i+1)
def dot : Row → RSeq → ℝ
  | [], _ => 0
  | z::zs, x => z*x 0 + dot zs (sh x)

def plus : Row → Row → Row
  | [], ys => ys
  | xs, [] => xs
  | x::xs,y::ys => (x+y)::plus xs ys

def scale (c : ℤ) (zs : Row) := zs.map (c*·)

def unit : ℕ → Row
  | 0 => [1]
  | i+1 => 0::unit i

lemma dot_unit (i : ℕ) (x : RSeq) : dot (unit i) x = x i := by
  induction i generalizing x with
  | zero => simp [unit,dot]
  | succ i ih => simp [unit,dot,ih,sh]

lemma dot_scale (c : ℤ) (zs : Row) (x : RSeq) :
    dot (scale c zs) x = c*dot zs x := by
  unfold scale
  induction zs generalizing x with
  | nil => simp [dot]
  | cons z zs ih =>
    simp only [List.map_cons,dot,ih,Int.cast_mul]
    ring

lemma dot_plus (zs ws : Row) (x : RSeq) :
    dot (plus zs ws) x = dot zs x + dot ws x := by
  induction zs generalizing ws x with
  | nil => simp [plus,dot]
  | cons z zs ih =>
    cases ws with
    | nil => simp [plus,dot]
    | cons w ws =>
      simp only [plus,dot,ih,Int.cast_add]
      ring

def project (M : ℕ → Row) : Sparse → Row
  | [] => []
  | (k,c)::qs => plus (scale c (M k)) (project M qs)

def lin (x : RSeq) (a : Sparse) :=
  (a.map (fun t => (t.2:ℝ)*x t.1)).sum

lemma dot_project (M : ℕ → Row) (a : Sparse) (x : RSeq) :
    dot (project M a) x = lin (fun i => dot (M i) x) a := by
  unfold lin
  induction a with
  | nil => rfl
  | cons p qs ih =>
    rcases p with ⟨k,c⟩
    rw [project,dot_plus,dot_scale,ih]
    rfl

lemma dot_lin (a : Sparse) (x : RSeq) : dot (project unit a) x = lin x a := by
  simp only [dot_project,dot_unit]

lemma lin_sum (x : RSeq) {α : Type} (g : α → Sparse) (a : List α) :
    lin x (a.flatMap g) = (a.map (fun p => lin x (g p))).sum := by
  unfold lin
  exact flat_total _ _ _

lemma lin_add (x : RSeq) (a b : Sparse) :
    lin x (a++b) = lin x a + lin x b := by simp [lin]

def times (c : ℤ) (a : Sparse) : Sparse :=
  a.map (fun t => (t.1,c*t.2))

lemma lin_times (x : RSeq) (c : ℤ) (a : Sparse) :
    lin x (times c a) = c*lin x a := by
  simp only [lin,times,List.map_map,Function.comp_def,Int.cast_mul,mul_assoc]
  rw [List.sum_map_mul_left]

def candidate (M : ℕ → Row) (d : ℤ) (x : RSeq) : RSeq :=
  fun i => dot (M i) x / d

lemma lin_candidate (M : ℕ → Row) (d : ℤ) (a : Sparse) (x : RSeq) :
    lin (candidate M d x) a = dot (project M a) x / d := by
  rw [dot_project,div_eq_mul_inv]
  simp only [lin,candidate,div_eq_mul_inv,← mul_assoc]
  rw [List.sum_map_mul_right]

end MOthree.Mark
end

open Finset
noncomputable section
namespace MOthree.Mark

def slotsRow : ℕ → ℕ → ℕ → Sparse
  | 0,0,0 => [(0,4)]
  | 0,0,1 => [(0,-2)]
  | 0,0,2 => [(1,-2)]
  | 0,1,1 => [(0,1)]
  | 0,1,2 => [(1,1)]
  | 0,2,2 => [(2,1)]
  | 1,0,0 => [(3,4),(4,4),(6,1)]
  | 1,0,1 => [(3,-2),(4,-1)]
  | 1,0,2 => [(4,-2),(6,-1)]
  | 1,0,3 => [(5,-2),(7,-1)]
  | 1,1,1 => [(3,1)]
  | 1,1,2 => [(4,1)]
  | 1,1,3 => [(5,1)]
  | 1,2,2 => [(6,1)]
  | 1,2,3 => [(7,1)]
  | 1,3,3 => [(8,1)]
  | 2,0,0 => [(9,4),(10,16),(13,8),(14,8)]
  | 2,0,1 => [(9,-2),(10,-4)]
  | 2,0,2 => [(10,-2),(13,-2),(14,-2)]
  | 2,0,3 => [(10,-2),(13,-2),(14,-2)]
  | 2,0,4 => [(11,-2),(15,-4)]
  | 2,0,5 => [(12,-2),(16,-4)]
  | 2,1,1 => [(9,1)]
  | 2,1,2 => [(10,1)]
  | 2,1,3 => [(10,1)]
  | 2,1,4 => [(11,1)]
  | 2,1,5 => [(12,1)]
  | 2,2,2 => [(13,1)]
  | 2,2,3 => [(14,1)]
  | 2,2,4 => [(15,1)]
  | 2,2,5 => [(16,1)]
  | 2,3,3 => [(13,1)]
  | 2,3,4 => [(15,1)]
  | 2,3,5 => [(16,1)]
  | 2,4,4 => [(17,1)]
  | 2,4,5 => [(18,1)]
  | 2,5,5 => [(19,1)]
  | 3,0,0 => [(20,-2)]
  | 3,0,1 => [(20,1)]
  | 3,0,2 => [(20,1)]
  | 3,0,3 => [(21,-2)]
  | 3,0,4 => [(21,1)]
  | 3,0,5 => [(21,1)]
  | 3,1,1 => [(20,-2)]
  | 3,1,2 => [(20,1)]
  | 3,1,3 => [(21,1)]
  | 3,1,4 => [(21,-2)]
  | 3,1,5 => [(21,1)]
  | 3,2,2 => [(20,-2)]
  | 3,2,3 => [(21,1)]
  | 3,2,4 => [(21,1)]
  | 3,2,5 => [(21,-2)]
  | 3,3,3 => [(22,1)]
  | 3,3,4 => [(23,1)]
  | 3,3,5 => [(23,1)]
  | 3,4,4 => [(22,1)]
  | 3,4,5 => [(23,1)]
  | 3,5,5 => [(22,1)]
  | 4,0,0 => [(24,1)]
  | 4,0,1 => [(25,1)]
  | 4,0,2 => [(25,1)]
  | 4,1,1 => [(24,1)]
  | 4,1,2 => [(25,1)]
  | 4,2,2 => [(24,1)]
  | _,_,_ => []

def weights (r : ℕ) (i j : Fin 6) := slotsRow r (min i.val j.val) (max i.val j.val)
def stamp (x : RSeq) (r : ℕ) : Block := fun i j => lin x (weights r i j)

lemma stamp_symm (x : RSeq) (r : ℕ) (i j : Fin 6) :
    stamp x r i j = stamp x r j i := by
  unfold stamp weights
  rw [min_comm,max_comm]

variable {n : ℕ}

def certificate (v : ℕ) (x : RSeq) (A B C D : Edge n) : ℝ :=
  ∑ r ∈ range 5, gram v r (stamp x r) A B C D

def coef (r v : ℕ) (p : Tag × ℕ) : Sparse :=
  let e := p.1.2.2
  times (p.2 * (-1:ℤ)^(r-e) * ((v+e-2*r).descFactorial e))
    (weights r p.1.1 p.1.2.1)

def whole (v : ℕ) (A B C D : Edge n) (xs ys : List (Fin n)) : Sparse :=
  (List.range 5).flatMap (fun r => (marks r A B C D xs ys).flatMap (coef r v))

lemma whole_eq (v : ℕ) (x : RSeq) (A B C D : Edge n) (xs ys : List (Fin n))
    (hx : xs.Nodup) (hy : ys.Nodup) (ex : xs.toFinset=A∪B) (ey : ys.toFinset=C∪D) :
    certificate v x A B C D = lin x (whole v A B C D xs ys) := by
  unfold certificate whole
  rw [lin_sum,← List.sum_toFinset _ List.nodup_range,show (List.range 5).toFinset = range 5 by ext i; simp]
  refine sum_congr rfl (fun r _ => ?_)
  rw [marks_eq r v _ A B C D xs ys hx hy ex ey,lin_sum]
  unfold total
  congr 1
  apply List.map_congr_left
  rintro ⟨⟨i,j,d⟩,m⟩ _
  simp only [coef,lin_times,contribution,stamp,Int.cast_mul,Int.cast_pow,Int.cast_neg,
    Int.cast_one,Int.cast_natCast]
  ring

lemma certificate_pos (x : RSeq) (hp : ∀ r, r<5 → Positive (stamp x r))
    (E : Finset (Edge n)) (w : Edge n → ℝ) :
    0 ≤ quad4 E w (certificate n x) := by
  unfold certificate
  rw [quad4_sum E w (range 5) (fun r => gram n r (stamp x r))]
  exact sum_nonneg (fun r hr => gram_pos r _ (hp r (mem_range.mp hr)) E w)

lemma cert_inj {m : ℕ} (v : ℕ) (x : RSeq) (f : Fin m ↪ Fin n) (A B C D : Edge m) :
    certificate v x (A.map f) (B.map f) (C.map f) (D.map f) = certificate v x A B C D := by
  simp only [certificate,gram_inj]

lemma cert_ab (v : ℕ) (x : RSeq) (A B C D : Edge n) :
    certificate v x B A C D = certificate v x A B C D := by
  simp only [certificate,gram_ab _ _ _ A B C D]

lemma cert_cd (v : ℕ) (x : RSeq) (A B C D : Edge n) :
    certificate v x A B D C = certificate v x A B C D := by
  simp only [certificate,gram_cd _ _ _ A B C D]

lemma cert_swap (v : ℕ) (x : RSeq) (A B C D : Edge n) :
    certificate v x C D A B = certificate v x A B C D := by
  exact sum_congr rfl (fun r _ => gram_swap _ _ _ (stamp_symm _ _) _ _ _ _)
end MOthree.Mark
end

open Finset
noncomputable section
namespace MOthree.Mark

/- The five stamps have known null directions. Delete them using the exact coordinate
   changes in reducedVec and reducedEq. On each smaller block the integer test
   subtracts 1000 from the diagonal, then completes squares without division.
   The shift absorbs the entrywise error 200 in dimension at most five. -/

private abbrev StampI := ℕ → ℕ → ℤ

private def nextBlock (M : StampI) : StampI :=
  fun i j => M 0 0 * M (i+1) (j+1) - M (i+1) 0 * M 0 (j+1)

private def schurOK : ℕ → StampI → Bool
  | 0, _ => true
  | n+1, M => decide (0 < M 0 0) && schurOK n (nextBlock M)

private def reducedDim : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 4 => 3
  | _ => 5

private def reducedSlot (r i j : ℕ) : ℕ × ℤ :=
  let d := if r=4 then 0 else 1
  (slotsRow r (min i j + d) (max i j + d)).headD (0,0)

private def centerEntry (q : List ℤ) (r : ℕ) : StampI := fun i j =>
  let p := reducedSlot r i j
  p.2 * q[p.1]?.getD 0

private def lowerBlock (q : List ℤ) (r : ℕ) : StampI := fun i j =>
  centerEntry q r i j - if i = j then 1000 else 0

def positive_test (q : List ℤ) : Bool :=
  (List.range 5).all (fun r => schurOK (reducedDim r) (lowerBlock q r))

private def qvalue (d : ℕ) (M : ℕ → ℕ → ℝ) (y : ℕ → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, M i j * y i * y j

private def qinteger (d : ℕ) (M : StampI) (y : ℕ → ℝ) : ℝ :=
  qvalue d (fun i j => (M i j : ℝ)) y

private lemma reducedBounds :
    ∀ r i j : Fin 5,
      (reducedSlot r i j).1 < 26 ∧
       -2 ≤ (reducedSlot r i j).2 ∧ (reducedSlot r i j).2 ≤ 2 := by
  decide +kernel

private lemma lowerSymm (q : List ℤ) (r i j : ℕ) :
    lowerBlock q r i j = lowerBlock q r j i := by
  unfold lowerBlock centerEntry reducedSlot
  rw [min_comm, max_comm]
  simp only [eq_comm (a := i)]

private lemma reducedDim_le (r : ℕ) (hr : r < 5) : reducedDim r ≤ 5 := by
  interval_cases r <;> decide

private lemma lowerOK (q : List ℤ) (r : ℕ) (hr : r < 5)
    (ht : positive_test q = true) : schurOK (reducedDim r) (lowerBlock q r) = true :=
  List.all_eq_true.mp ht r (List.mem_range.mpr hr)

private lemma schurIdentity (n : ℕ) (M : StampI) (hs : ∀ i j, M i j = M j i)
    (y : ℕ → ℝ) :
    (M 0 0 : ℝ) * qinteger (n+1) M y =
      ((M 0 0 : ℝ) * y 0 + ∑ i : Fin n, (M 0 (i.val+1) : ℝ) * y (i.val+1))^2 +
        qinteger n (nextBlock M) (fun i => y (i+1)) := by
  have h0 (j : ℕ) : M (j+1) 0 = M 0 (j+1) := hs _ _
  have h1 (i j : ℕ) :
      ((nextBlock M i j : ℤ) : ℝ) * y (i+1) * y (j+1) =
        (M 0 0 : ℝ) * ((M (i+1) (j+1) : ℝ) * y (i+1) * y (j+1)) -
          (M 0 (i+1) : ℝ) * y (i+1) * ((M 0 (j+1) : ℝ) * y (j+1)) := by
    simp only [nextBlock,Int.cast_sub,Int.cast_mul,h0]
    ring
  have h2 (j : ℕ) :
      (M 0 (j+1) : ℝ) * y 0 * y (j+1) = (M 0 (j+1) : ℝ) * y (j+1) * y 0 := by ring
  simp only [qinteger,qvalue,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,h1,h0,h2,
    sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul]
  ring

private lemma schurNonneg (n : ℕ) (M : StampI)
    (hs : ∀ i j, M i j = M j i) (hc : schurOK n M = true) (y : ℕ → ℝ) :
    0 ≤ qinteger n M y := by
  induction n generalizing M y with
  | zero => simp [qinteger,qvalue]
  | succ n ih =>
    simp only [schurOK,Bool.and_eq_true,decide_eq_true_eq] at hc
    have hs' (i j : ℕ) : nextBlock M i j = nextBlock M j i := by
      unfold nextBlock
      rw [hs (i+1) (j+1), hs (i+1) 0, hs (j+1) 0, mul_comm (M 0 (i+1))]
    have hp : 0 < (M 0 0 : ℝ) := by exact_mod_cast hc.1
    apply nonneg_of_mul_nonneg_right _ hp
    rw [schurIdentity n M hs y]
    exact add_nonneg (sq_nonneg _) (ih _ hs' hc.2 _)

private def reducedReal (x : RSeq) (r i j : ℕ) : ℝ :=
  let p := reducedSlot r i j
  (p.2 : ℝ) * x p.1

private def reducedVec (z : Fin 6 → ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => z 1 - 2*z 0
  | 1, 0 => z 1 - 2*z 0
  | 1, 1 => z 2 - z 0
  | 2, 0 => z 1 - 2*z 0
  | 2, 1 => z 2 - 2*z 0
  | 2, 2 => z 3 - 2*z 0
  | 3, 0 => z 1 - z 0
  | 3, 1 => z 2 - z 0
  | 4, i => z ⟨i%6, Nat.mod_lt _ (by decide)⟩
  | _, i => z ⟨(i+1)%6, Nat.mod_lt _ (by decide)⟩

private lemma entryError (q : List ℤ) (x : RSeq)
    (hb : ∀ i : Fin 26, |(10:ℝ)^8*x i.val - (q[i.val]?.getD 0 : ℤ)| ≤ 100)
    (r : ℕ) (hr : r < 5) (i j : ℕ) (hi : i < 5) (hj : j < 5) :
    |(centerEntry q r i j : ℝ) - 10^8*reducedReal x r i j| ≤ 200 := by
  obtain ⟨hk,ha,hb'⟩ := reducedBounds ⟨r,hr⟩ ⟨i,hi⟩ ⟨j,hj⟩
  let p := reducedSlot r i j
  have h0 : |(p.2 : ℝ)| ≤ 2 := abs_le.mpr ⟨by exact_mod_cast ha, by exact_mod_cast hb'⟩
  have h1 : |(10:ℝ)^8*x p.1 - (q[p.1]?.getD 0 : ℤ)| ≤ 100 := hb ⟨p.1,hk⟩
  change |((p.2 * q[p.1]?.getD 0 : ℤ) : ℝ) - _ * ((p.2:ℝ)*x p.1)| ≤ 200
  rw [Int.cast_mul,abs_sub_comm,mul_left_comm,←mul_sub,abs_mul]
  exact (mul_le_mul h0 h1 (abs_nonneg _) (by norm_num)).trans (by norm_num)

private lemma edgeError (c d y z : ℝ) (h : |c - 10^8*d| ≤ 200) :
    c*y*z ≤ 10^8*(d*y*z) + 100*(y^2+z^2) := by
  have h1 : |y*z| ≤ (y^2+z^2)/2 :=
    abs_le.mpr ⟨by linarith only [sq_nonneg (y+z)], by linarith only [sq_nonneg (y-z)]⟩
  have h2 := mul_le_mul h h1 (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h2
  linarith only [(abs_le.mp h2).2]

private lemma subtractDiag (n : ℕ) (q : List ℤ) (r : ℕ) (y : ℕ → ℝ) :
    qinteger n (lowerBlock q r) y =
      qinteger n (centerEntry q r) y - 1000 * ∑ i : Fin n, (y i)^2 := by
  simp [qinteger,qvalue,lowerBlock,sub_mul,sum_sub_distrib,
    ← Fin.ext_iff,ite_mul,← mul_sum,mul_assoc,sq]

private lemma totalError (q : List ℤ) (x : RSeq)
    (hb : ∀ i : Fin 26, |(10:ℝ)^8*x i.val - (q[i.val]?.getD 0 : ℤ)| ≤ 100)
    (r : ℕ) (hr : r < 5) (n : ℕ) (hn : n ≤ 5) (y : ℕ → ℝ) :
    qinteger n (centerEntry q r) y ≤
      10^8*qvalue n (reducedReal x r) y + 1000 * ∑ i : Fin n, (y i)^2 := by
  have h (i j : Fin n) := edgeError _ _ (y i) (y j)
    (entryError q x hb r hr i j (i.isLt.trans_le hn) (j.isLt.trans_le hn))
  have g := sum_le_sum (s := (univ : Finset (Fin n)))
    fun i _ => sum_le_sum (s := (univ : Finset (Fin n))) fun j _ => h i j
  change (∑ i : Fin n, ∑ j : Fin n, (centerEntry q r i j : ℝ) * y i * y j) ≤ _
  refine g.trans ?_
  simp only [qvalue,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  have h0 : (n : ℝ) ≤ 5 := by exact_mod_cast hn
  have h1 : 0 ≤ ∑ i : Fin n, y i ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right h0 h1]

/- Each change gives the full quadratic identity on an explicit list of coordinates.
   Lean checks both sides against the original definitions by reduction. -/
set_option maxHeartbeats 2500000 in
private lemma reducedEq (x : RSeq) (z : Fin 6 → ℝ) (r : ℕ) (hr : r < 5) :
    (∑ i, ∑ j, stamp x r i j * z i * z j) =
      qvalue (reducedDim r) (reducedReal x r) (reducedVec z r) := by
  interval_cases r <;>
    simp only [reducedDim] <;>
    simp only [qvalue,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ]
  · change ((((((4:ℤ):ℝ)*x 0) + 0)*z 0*z 0 + (((((-2:ℤ):ℝ)*x 0) + 0)*z 0*z 1 + (((((-2:ℤ):ℝ)*x 1) + 0)*z 0*z 2 + (0*z 0*z 3 + (0*z 0*z 4 + (0*z 0*z 5 + 0))))))
       + ((((((-2:ℤ):ℝ)*x 0) + 0)*z 1*z 0 + (((((1:ℤ):ℝ)*x 0) + 0)*z 1*z 1 + (((((1:ℤ):ℝ)*x 1) + 0)*z 1*z 2 + (0*z 1*z 3 + (0*z 1*z 4 + (0*z 1*z 5 + 0))))))
       + ((((((-2:ℤ):ℝ)*x 1) + 0)*z 2*z 0 + (((((1:ℤ):ℝ)*x 1) + 0)*z 2*z 1 + (((((1:ℤ):ℝ)*x 2) + 0)*z 2*z 2 + (0*z 2*z 3 + (0*z 2*z 4 + (0*z 2*z 5 + 0))))))
       + ((0*z 3*z 0 + (0*z 3*z 1 + (0*z 3*z 2 + (0*z 3*z 3 + (0*z 3*z 4 + (0*z 3*z 5 + 0))))))
       + ((0*z 4*z 0 + (0*z 4*z 1 + (0*z 4*z 2 + (0*z 4*z 3 + (0*z 4*z 4 + (0*z 4*z 5 + 0))))))
       + ((0*z 5*z 0 + (0*z 5*z 1 + (0*z 5*z 2 + (0*z 5*z 3 + (0*z 5*z 4 + (0*z 5*z 5 + 0))))))
       + 0)))))) =
      (((((1:ℤ):ℝ)*x 0)*(z 1-2*z 0)*(z 1-2*z 0) + ((((1:ℤ):ℝ)*x 1)*(z 1-2*z 0)*z 2 + 0))
       + (((((1:ℤ):ℝ)*x 1)*z 2*(z 1-2*z 0) + ((((1:ℤ):ℝ)*x 2)*z 2*z 2 + 0))
       + 0))
    norm_num
    ring
  · change ((((((4:ℤ):ℝ)*x 3) + ((((4:ℤ):ℝ)*x 4) + ((((1:ℤ):ℝ)*x 6) + 0)))*z 0*z 0 + (((((-2:ℤ):ℝ)*x 3) + ((((-1:ℤ):ℝ)*x 4) + 0))*z 0*z 1 + (((((-2:ℤ):ℝ)*x 4) + ((((-1:ℤ):ℝ)*x 6) + 0))*z 0*z 2 + (((((-2:ℤ):ℝ)*x 5) + ((((-1:ℤ):ℝ)*x 7) + 0))*z 0*z 3 + (0*z 0*z 4 + (0*z 0*z 5 + 0))))))
       + ((((((-2:ℤ):ℝ)*x 3) + ((((-1:ℤ):ℝ)*x 4) + 0))*z 1*z 0 + (((((1:ℤ):ℝ)*x 3) + 0)*z 1*z 1 + (((((1:ℤ):ℝ)*x 4) + 0)*z 1*z 2 + (((((1:ℤ):ℝ)*x 5) + 0)*z 1*z 3 + (0*z 1*z 4 + (0*z 1*z 5 + 0))))))
       + ((((((-2:ℤ):ℝ)*x 4) + ((((-1:ℤ):ℝ)*x 6) + 0))*z 2*z 0 + (((((1:ℤ):ℝ)*x 4) + 0)*z 2*z 1 + (((((1:ℤ):ℝ)*x 6) + 0)*z 2*z 2 + (((((1:ℤ):ℝ)*x 7) + 0)*z 2*z 3 + (0*z 2*z 4 + (0*z 2*z 5 + 0))))))
       + ((((((-2:ℤ):ℝ)*x 5) + ((((-1:ℤ):ℝ)*x 7) + 0))*z 3*z 0 + (((((1:ℤ):ℝ)*x 5) + 0)*z 3*z 1 + (((((1:ℤ):ℝ)*x 7) + 0)*z 3*z 2 + (((((1:ℤ):ℝ)*x 8) + 0)*z 3*z 3 + (0*z 3*z 4 + (0*z 3*z 5 + 0))))))
       + ((0*z 4*z 0 + (0*z 4*z 1 + (0*z 4*z 2 + (0*z 4*z 3 + (0*z 4*z 4 + (0*z 4*z 5 + 0))))))
       + ((0*z 5*z 0 + (0*z 5*z 1 + (0*z 5*z 2 + (0*z 5*z 3 + (0*z 5*z 4 + (0*z 5*z 5 + 0))))))
       + 0)))))) =
      (((((1:ℤ):ℝ)*x 3)*(z 1-2*z 0)*(z 1-2*z 0) + ((((1:ℤ):ℝ)*x 4)*(z 1-2*z 0)*(z 2-z 0) + ((((1:ℤ):ℝ)*x 5)*(z 1-2*z 0)*z 3 + 0)))
       + (((((1:ℤ):ℝ)*x 4)*(z 2-z 0)*(z 1-2*z 0) + ((((1:ℤ):ℝ)*x 6)*(z 2-z 0)*(z 2-z 0) + ((((1:ℤ):ℝ)*x 7)*(z 2-z 0)*z 3 + 0)))
       + (((((1:ℤ):ℝ)*x 5)*z 3*(z 1-2*z 0) + ((((1:ℤ):ℝ)*x 7)*z 3*(z 2-z 0) + ((((1:ℤ):ℝ)*x 8)*z 3*z 3 + 0)))
       + 0)))
    norm_num
    ring
  · change ((((((4:ℤ):ℝ)*x 9) + ((((16:ℤ):ℝ)*x 10) + ((((8:ℤ):ℝ)*x 13) + ((((8:ℤ):ℝ)*x 14) + 0))))*z 0*z 0 + (((((-2:ℤ):ℝ)*x 9) + ((((-4:ℤ):ℝ)*x 10) + 0))*z 0*z 1 + (((((-2:ℤ):ℝ)*x 10) + ((((-2:ℤ):ℝ)*x 13) + ((((-2:ℤ):ℝ)*x 14) + 0)))*z 0*z 2 + (((((-2:ℤ):ℝ)*x 10) + ((((-2:ℤ):ℝ)*x 13) + ((((-2:ℤ):ℝ)*x 14) + 0)))*z 0*z 3 + (((((-2:ℤ):ℝ)*x 11) + ((((-4:ℤ):ℝ)*x 15) + 0))*z 0*z 4 + (((((-2:ℤ):ℝ)*x 12) + ((((-4:ℤ):ℝ)*x 16) + 0))*z 0*z 5 + 0))))))
       + ((((((-2:ℤ):ℝ)*x 9) + ((((-4:ℤ):ℝ)*x 10) + 0))*z 1*z 0 + (((((1:ℤ):ℝ)*x 9) + 0)*z 1*z 1 + (((((1:ℤ):ℝ)*x 10) + 0)*z 1*z 2 + (((((1:ℤ):ℝ)*x 10) + 0)*z 1*z 3 + (((((1:ℤ):ℝ)*x 11) + 0)*z 1*z 4 + (((((1:ℤ):ℝ)*x 12) + 0)*z 1*z 5 + 0))))))
       + ((((((-2:ℤ):ℝ)*x 10) + ((((-2:ℤ):ℝ)*x 13) + ((((-2:ℤ):ℝ)*x 14) + 0)))*z 2*z 0 + (((((1:ℤ):ℝ)*x 10) + 0)*z 2*z 1 + (((((1:ℤ):ℝ)*x 13) + 0)*z 2*z 2 + (((((1:ℤ):ℝ)*x 14) + 0)*z 2*z 3 + (((((1:ℤ):ℝ)*x 15) + 0)*z 2*z 4 + (((((1:ℤ):ℝ)*x 16) + 0)*z 2*z 5 + 0))))))
       + ((((((-2:ℤ):ℝ)*x 10) + ((((-2:ℤ):ℝ)*x 13) + ((((-2:ℤ):ℝ)*x 14) + 0)))*z 3*z 0 + (((((1:ℤ):ℝ)*x 10) + 0)*z 3*z 1 + (((((1:ℤ):ℝ)*x 14) + 0)*z 3*z 2 + (((((1:ℤ):ℝ)*x 13) + 0)*z 3*z 3 + (((((1:ℤ):ℝ)*x 15) + 0)*z 3*z 4 + (((((1:ℤ):ℝ)*x 16) + 0)*z 3*z 5 + 0))))))
       + ((((((-2:ℤ):ℝ)*x 11) + ((((-4:ℤ):ℝ)*x 15) + 0))*z 4*z 0 + (((((1:ℤ):ℝ)*x 11) + 0)*z 4*z 1 + (((((1:ℤ):ℝ)*x 15) + 0)*z 4*z 2 + (((((1:ℤ):ℝ)*x 15) + 0)*z 4*z 3 + (((((1:ℤ):ℝ)*x 17) + 0)*z 4*z 4 + (((((1:ℤ):ℝ)*x 18) + 0)*z 4*z 5 + 0))))))
       + ((((((-2:ℤ):ℝ)*x 12) + ((((-4:ℤ):ℝ)*x 16) + 0))*z 5*z 0 + (((((1:ℤ):ℝ)*x 12) + 0)*z 5*z 1 + (((((1:ℤ):ℝ)*x 16) + 0)*z 5*z 2 + (((((1:ℤ):ℝ)*x 16) + 0)*z 5*z 3 + (((((1:ℤ):ℝ)*x 18) + 0)*z 5*z 4 + (((((1:ℤ):ℝ)*x 19) + 0)*z 5*z 5 + 0))))))
       + 0)))))) =
      (((((1:ℤ):ℝ)*x 9)*(z 1-2*z 0)*(z 1-2*z 0) + ((((1:ℤ):ℝ)*x 10)*(z 1-2*z 0)*(z 2-2*z 0) + ((((1:ℤ):ℝ)*x 10)*(z 1-2*z 0)*(z 3-2*z 0) + ((((1:ℤ):ℝ)*x 11)*(z 1-2*z 0)*z 4 + ((((1:ℤ):ℝ)*x 12)*(z 1-2*z 0)*z 5 + 0)))))
       + (((((1:ℤ):ℝ)*x 10)*(z 2-2*z 0)*(z 1-2*z 0) + ((((1:ℤ):ℝ)*x 13)*(z 2-2*z 0)*(z 2-2*z 0) + ((((1:ℤ):ℝ)*x 14)*(z 2-2*z 0)*(z 3-2*z 0) + ((((1:ℤ):ℝ)*x 15)*(z 2-2*z 0)*z 4 + ((((1:ℤ):ℝ)*x 16)*(z 2-2*z 0)*z 5 + 0)))))
       + (((((1:ℤ):ℝ)*x 10)*(z 3-2*z 0)*(z 1-2*z 0) + ((((1:ℤ):ℝ)*x 14)*(z 3-2*z 0)*(z 2-2*z 0) + ((((1:ℤ):ℝ)*x 13)*(z 3-2*z 0)*(z 3-2*z 0) + ((((1:ℤ):ℝ)*x 15)*(z 3-2*z 0)*z 4 + ((((1:ℤ):ℝ)*x 16)*(z 3-2*z 0)*z 5 + 0)))))
       + (((((1:ℤ):ℝ)*x 11)*z 4*(z 1-2*z 0) + ((((1:ℤ):ℝ)*x 15)*z 4*(z 2-2*z 0) + ((((1:ℤ):ℝ)*x 15)*z 4*(z 3-2*z 0) + ((((1:ℤ):ℝ)*x 17)*z 4*z 4 + ((((1:ℤ):ℝ)*x 18)*z 4*z 5 + 0)))))
       + (((((1:ℤ):ℝ)*x 12)*z 5*(z 1-2*z 0) + ((((1:ℤ):ℝ)*x 16)*z 5*(z 2-2*z 0) + ((((1:ℤ):ℝ)*x 16)*z 5*(z 3-2*z 0) + ((((1:ℤ):ℝ)*x 18)*z 5*z 4 + ((((1:ℤ):ℝ)*x 19)*z 5*z 5 + 0)))))
       + 0)))))
    norm_num
    ring
  · change ((((((-2:ℤ):ℝ)*x 20) + 0)*z 0*z 0 + (((((1:ℤ):ℝ)*x 20) + 0)*z 0*z 1 + (((((1:ℤ):ℝ)*x 20) + 0)*z 0*z 2 + (((((-2:ℤ):ℝ)*x 21) + 0)*z 0*z 3 + (((((1:ℤ):ℝ)*x 21) + 0)*z 0*z 4 + (((((1:ℤ):ℝ)*x 21) + 0)*z 0*z 5 + 0))))))
       + ((((((1:ℤ):ℝ)*x 20) + 0)*z 1*z 0 + (((((-2:ℤ):ℝ)*x 20) + 0)*z 1*z 1 + (((((1:ℤ):ℝ)*x 20) + 0)*z 1*z 2 + (((((1:ℤ):ℝ)*x 21) + 0)*z 1*z 3 + (((((-2:ℤ):ℝ)*x 21) + 0)*z 1*z 4 + (((((1:ℤ):ℝ)*x 21) + 0)*z 1*z 5 + 0))))))
       + ((((((1:ℤ):ℝ)*x 20) + 0)*z 2*z 0 + (((((1:ℤ):ℝ)*x 20) + 0)*z 2*z 1 + (((((-2:ℤ):ℝ)*x 20) + 0)*z 2*z 2 + (((((1:ℤ):ℝ)*x 21) + 0)*z 2*z 3 + (((((1:ℤ):ℝ)*x 21) + 0)*z 2*z 4 + (((((-2:ℤ):ℝ)*x 21) + 0)*z 2*z 5 + 0))))))
       + ((((((-2:ℤ):ℝ)*x 21) + 0)*z 3*z 0 + (((((1:ℤ):ℝ)*x 21) + 0)*z 3*z 1 + (((((1:ℤ):ℝ)*x 21) + 0)*z 3*z 2 + (((((1:ℤ):ℝ)*x 22) + 0)*z 3*z 3 + (((((1:ℤ):ℝ)*x 23) + 0)*z 3*z 4 + (((((1:ℤ):ℝ)*x 23) + 0)*z 3*z 5 + 0))))))
       + ((((((1:ℤ):ℝ)*x 21) + 0)*z 4*z 0 + (((((-2:ℤ):ℝ)*x 21) + 0)*z 4*z 1 + (((((1:ℤ):ℝ)*x 21) + 0)*z 4*z 2 + (((((1:ℤ):ℝ)*x 23) + 0)*z 4*z 3 + (((((1:ℤ):ℝ)*x 22) + 0)*z 4*z 4 + (((((1:ℤ):ℝ)*x 23) + 0)*z 4*z 5 + 0))))))
       + ((((((1:ℤ):ℝ)*x 21) + 0)*z 5*z 0 + (((((1:ℤ):ℝ)*x 21) + 0)*z 5*z 1 + (((((-2:ℤ):ℝ)*x 21) + 0)*z 5*z 2 + (((((1:ℤ):ℝ)*x 23) + 0)*z 5*z 3 + (((((1:ℤ):ℝ)*x 23) + 0)*z 5*z 4 + (((((1:ℤ):ℝ)*x 22) + 0)*z 5*z 5 + 0))))))
       + 0)))))) =
      (((((-2:ℤ):ℝ)*x 20)*(z 1-z 0)*(z 1-z 0) + ((((1:ℤ):ℝ)*x 20)*(z 1-z 0)*(z 2-z 0) + ((((1:ℤ):ℝ)*x 21)*(z 1-z 0)*z 3 + ((((-2:ℤ):ℝ)*x 21)*(z 1-z 0)*z 4 + ((((1:ℤ):ℝ)*x 21)*(z 1-z 0)*z 5 + 0)))))
       + (((((1:ℤ):ℝ)*x 20)*(z 2-z 0)*(z 1-z 0) + ((((-2:ℤ):ℝ)*x 20)*(z 2-z 0)*(z 2-z 0) + ((((1:ℤ):ℝ)*x 21)*(z 2-z 0)*z 3 + ((((1:ℤ):ℝ)*x 21)*(z 2-z 0)*z 4 + ((((-2:ℤ):ℝ)*x 21)*(z 2-z 0)*z 5 + 0)))))
       + (((((1:ℤ):ℝ)*x 21)*z 3*(z 1-z 0) + ((((1:ℤ):ℝ)*x 21)*z 3*(z 2-z 0) + ((((1:ℤ):ℝ)*x 22)*z 3*z 3 + ((((1:ℤ):ℝ)*x 23)*z 3*z 4 + ((((1:ℤ):ℝ)*x 23)*z 3*z 5 + 0)))))
       + (((((-2:ℤ):ℝ)*x 21)*z 4*(z 1-z 0) + ((((1:ℤ):ℝ)*x 21)*z 4*(z 2-z 0) + ((((1:ℤ):ℝ)*x 23)*z 4*z 3 + ((((1:ℤ):ℝ)*x 22)*z 4*z 4 + ((((1:ℤ):ℝ)*x 23)*z 4*z 5 + 0)))))
       + (((((1:ℤ):ℝ)*x 21)*z 5*(z 1-z 0) + ((((-2:ℤ):ℝ)*x 21)*z 5*(z 2-z 0) + ((((1:ℤ):ℝ)*x 23)*z 5*z 3 + ((((1:ℤ):ℝ)*x 23)*z 5*z 4 + ((((1:ℤ):ℝ)*x 22)*z 5*z 5 + 0)))))
       + 0)))))
    norm_num
    ring
  · change ((((((1:ℤ):ℝ)*x 24) + 0)*z 0*z 0 + (((((1:ℤ):ℝ)*x 25) + 0)*z 0*z 1 + (((((1:ℤ):ℝ)*x 25) + 0)*z 0*z 2 + (0*z 0*z 3 + (0*z 0*z 4 + (0*z 0*z 5 + 0))))))
       + ((((((1:ℤ):ℝ)*x 25) + 0)*z 1*z 0 + (((((1:ℤ):ℝ)*x 24) + 0)*z 1*z 1 + (((((1:ℤ):ℝ)*x 25) + 0)*z 1*z 2 + (0*z 1*z 3 + (0*z 1*z 4 + (0*z 1*z 5 + 0))))))
       + ((((((1:ℤ):ℝ)*x 25) + 0)*z 2*z 0 + (((((1:ℤ):ℝ)*x 25) + 0)*z 2*z 1 + (((((1:ℤ):ℝ)*x 24) + 0)*z 2*z 2 + (0*z 2*z 3 + (0*z 2*z 4 + (0*z 2*z 5 + 0))))))
       + ((0*z 3*z 0 + (0*z 3*z 1 + (0*z 3*z 2 + (0*z 3*z 3 + (0*z 3*z 4 + (0*z 3*z 5 + 0))))))
       + ((0*z 4*z 0 + (0*z 4*z 1 + (0*z 4*z 2 + (0*z 4*z 3 + (0*z 4*z 4 + (0*z 4*z 5 + 0))))))
       + ((0*z 5*z 0 + (0*z 5*z 1 + (0*z 5*z 2 + (0*z 5*z 3 + (0*z 5*z 4 + (0*z 5*z 5 + 0))))))
       + 0)))))) =
      (((((1:ℤ):ℝ)*x 24)*z 0*z 0 + ((((1:ℤ):ℝ)*x 25)*z 0*z 1 + ((((1:ℤ):ℝ)*x 25)*z 0*z 2 + 0)))
       + (((((1:ℤ):ℝ)*x 25)*z 1*z 0 + ((((1:ℤ):ℝ)*x 24)*z 1*z 1 + ((((1:ℤ):ℝ)*x 25)*z 1*z 2 + 0)))
       + (((((1:ℤ):ℝ)*x 25)*z 2*z 0 + ((((1:ℤ):ℝ)*x 25)*z 2*z 1 + ((((1:ℤ):ℝ)*x 24)*z 2*z 2 + 0)))
       + 0)))
    norm_num

theorem stamps_positive (q : List ℤ) (x : RSeq) (hc : positive_test q = true)
    (hb : ∀ i : Fin 26, |(10:ℝ)^8*x i.val - (q[i.val]?.getD 0 : ℤ)| ≤ 100)
    (r : ℕ) (hr : r < 5) : Positive (stamp x r) := by
  intro z
  rw [reducedEq x z r hr]
  have h0 := schurNonneg _ _ (lowerSymm q r) (lowerOK q r hr hc) (reducedVec z r)
  rw [subtractDiag] at h0
  have h1 := totalError q x hb r hr _ (reducedDim_le r hr) (reducedVec z r)
  linarith only [h0,h1]


end MOthree.Mark
end

open Finset
noncomputable section
namespace MOthree.Mark
variable {r n : ℕ}


abbrev Exponent := ℕ × ℕ
abbrev Graph (n : ℕ) := List (Edge n)
abbrev ExpData := List (Exponent × ℤ)
abbrev StatData := List ((ℕ × Exponent) × ℕ)

def vr (u v : ℝ) (e : Exponent) : ℝ := u^e.1*v^e.2
def powerSeq (u v l : ℝ) : RSeq := fun i =>
  (if 15 ≤ i then l else 1) *
  match i%15 with
  | 0 => 1
  | 1 => u | 2 => v
  | 3 => u^2 | 4 => u*v | 5 => v^2
  | 6 => u^3 | 7 => u^2*v | 8 => u*v^2 | 9 => v^3
  | 10 => u^4 | 11 => u^3*v | 12 => u^2*v^2 | 13 => u*v^3
  | _ => v^4

def packExp (e : Exponent) : ℕ :=
  let d := e.1+e.2
  d*(d+1)/2+e.2

lemma pe_pair (u v l : ℝ) (e : Exponent) (he : e.1+e.2 ≤ 4) :
    powerSeq u v l (packExp e) = vr u v e ∧
    powerSeq u v l (15+packExp e) = l*vr u v e := by
  rcases e with ⟨i,j⟩
  change i+j ≤ 4 at he
  have h : i ≤ 4 := by omega
  have h' : j ≤ 4 := by omega
  interval_cases i <;> interval_cases j <;> first | omega | norm_num [powerSeq,packExp,vr]

def countExp (G : Graph n) (T : Edge n) : Exponent :=
  ((G.filter (fun e => (e∩T).card == 0)).length,
   (G.filter (fun e => (e∩T).card == 1)).length)

def valueAt (u v : ℝ) (G : Graph n) (T : Edge n) : ℝ :=
  (G.map fun e => g u v (e ∩ T).card).prod

lemma countExp_eq (u v : ℝ) (G : Graph n) (T : Edge n) :
    valueAt u v G T = vr u v (countExp G T) ∧
      (countExp G T).1+(countExp G T).2 ≤ G.length := by
  induction G with
  | nil => simp [valueAt,vr,countExp]
  | cons e es ih =>
    unfold valueAt at ih ⊢
    unfold vr countExp at ih ⊢
    rw [List.map_cons,List.prod_cons,ih.1]
    by_cases he : (e∩T).card = 0
    · simp only [List.filter_cons,List.length_cons,he,
        beq_self_eq_true,↓reduceIte,show ((0:ℕ)==1)=false by decide,Bool.false_eq_true,pow_succ,g]
      exact ⟨by ring,by omega⟩
    by_cases hf : (e∩T).card = 1
    · simp only [List.filter_cons,List.length_cons,hf,
        beq_self_eq_true,↓reduceIte,show ((1:ℕ)==0)=false by decide,Bool.false_eq_true,pow_succ,g,
        one_ne_zero]
      exact ⟨by ring,by omega⟩
    · have he' : ((e∩T).card == 0) = false := by exact beq_eq_false_iff_ne.mpr he
      have hf' : ((e∩T).card == 1) = false := by exact beq_eq_false_iff_ne.mpr hf
      simp only [List.filter_cons,List.length_cons,g,he,hf,he',hf',one_mul,if_false,Bool.false_eq_true]
      exact ⟨trivial,by omega⟩

def allSubs (n : ℕ) : List (Edge n) :=
  (List.finRange n).sublists.map List.toFinset

lemma allSubs_eq (n : ℕ) :
    (allSubs n).toFinset = (univ : Edge n).powerset := by
  ext T
  simp only [allSubs,List.mem_toFinset,List.mem_map,mem_powerset,subset_univ,iff_true]
  refine ⟨(List.finRange n).filter (fun i => i∈T),List.mem_sublists.mpr
    List.filter_sublist,?_⟩
  ext i; simp

lemma allSubs_nd (n : ℕ) : (allSubs n).Nodup := by
  change (↑(allSubs n) : Multiset (Finset (Fin n))).Nodup
  rw [← Multiset.toFinset_card_eq_card_iff_nodup]
  change (allSubs n).toFinset.card = (allSubs n).length
  rw [allSubs_eq,card_powerset,card_univ,Fintype.card_fin]
  simp [allSubs,List.length_sublists]

def stats (G : Graph n) : StatData :=
  freq ((allSubs n).map (fun T => (T.card,countExp G T)))

def countData (N d : ℕ) (z : StatData) : ExpData :=
  z.map (fun p => (p.1.2,if p.1.1 ≤ 3 then (p.2:ℤ)*((N-d).choose (3-p.1.1)) else 0))

def evalE (u v : ℝ) (a : ExpData) :=
  (a.map (fun t => (t.2:ℝ)*vr u v t.1)).sum

def pullVal (N : ℕ) (u v : ℝ) (G : Graph n) :=
  evalE u v (countData N n (stats G))

def tv (u v : ℝ) (G : Graph n) :=
  ∑ T ∈ (univ : Edge n).powersetCard 3, valueAt u v G T

lemma card_trace {m n : ℕ} (f : Fin m ↪ Fin n) (E : Edge m) (T : Edge n) :
    (E.map f ∩ T).card =
      (E ∩ (univ.filter (fun x => f x ∈ T))).card := by
  have h : E.map f ∩ T = (E ∩ (univ.filter (fun x => f x ∈ T))).map f := by
    ext i
    simp [Finset.mem_map, and_assoc]
    grind
  rw [h,card_map]

lemma pull_eq {m n : ℕ} (f : Fin m ↪ Fin n) (u v : ℝ) (G : Graph m) :
    tv u v (G.map (Finset.map f)) = pullVal n u v G := by
  have hs (T : Edge n) :
      valueAt u v (G.map (Finset.map f)) T =
      valueAt u v G (univ.filter (fun i => f i ∈ T)) := by
    simp only [valueAt,List.map_map,Function.comp_def,card_trace]
  unfold tv
  simp only [hs]
  rw [pull_triples f (valueAt u v G),← allSubs_eq,List.sum_toFinset _ (allSubs_nd m)]
  let F : ℕ × Exponent → ℝ := fun p =>
    if p.1 ≤ 3 then ((n-m).choose (3-p.1) : ℝ)*vr u v p.2 else 0
  trans total F (stats G)
  · rw [stats,freq_total,List.map_map]
    exact congrArg List.sum (List.map_congr_left (fun T _ => by simp [F,(countExp_eq u v G T).1]))
  · unfold total pullVal evalE countData
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left ?_)
    rintro ⟨⟨r,e⟩,k⟩ _
    by_cases hr : r≤3 <;> simp [F,hr,mul_assoc]

end MOthree.Mark
end

open Finset
noncomputable section
namespace MOthree.Mark
variable {r n : ℕ}


def short (d : ℕ) (a : ExpData) := ∀ p ∈ a, p.1.1+p.1.2 ≤ d

lemma short_stats (N : ℕ) (G : Graph n) :
    short G.length (countData N n (stats G)) := by
  have mem (s : List (ℕ × Exponent)) (p : (ℕ × Exponent) × ℕ) (hp : p ∈ freq s) :
      p.1 ∈ s := by
    have h (p : (ℕ × Exponent) × ℕ) (x : ℕ × Exponent) (l : StatData) (ht : p ∈ bump x l) :
        p.1=x ∨ ∃ q ∈ l, q.1=p.1 := by
      induction l with
      | nil =>
        simp only [bump,List.mem_singleton] at ht
        exact Or.inl (by rw [ht])
      | cons z ys ih =>
        rcases z with ⟨k,m⟩
        by_cases h : x=k
        · simp only [bump,if_pos h,List.mem_cons] at ht
          rcases ht with rfl|ht
          · exact Or.inl h.symm
          · exact Or.inr ⟨p,List.mem_cons_of_mem _ ht,rfl⟩
        · simp only [bump,if_neg h,List.mem_cons] at ht
          rcases ht with rfl|ht
          · exact Or.inr ⟨_,List.mem_cons_self ..,rfl⟩
          rcases ih ht with hv|⟨q,hq,hv⟩
          · exact Or.inl hv
          · exact Or.inr ⟨q,List.mem_cons_of_mem _ hq,hv⟩
    induction s generalizing p with
    | nil => exact False.elim (List.not_mem_nil hp)
    | cons z s ih =>
      rcases h p z (freq s) hp with v|⟨q,hq,v⟩
      · exact List.mem_cons.mpr (.inl v)
      · exact List.mem_cons.mpr (.inr (v ▸ ih q hq))
  intro p hp
  rcases List.mem_map.mp hp with ⟨q,hq,rfl⟩
  have hs := mem _ q hq
  rcases List.mem_map.mp hs with ⟨T,_,ht⟩
  have hv := (countExp_eq 0 0 G T).2
  change q.1.2.1+q.1.2.2 ≤ G.length
  rw [← ht]
  exact hv

def oneE (a : ExpData) : Sparse :=
  a.map (fun p => (packExp p.1,p.2))

def twoE (a b : ExpData) : Sparse :=
  a.flatMap (fun p => b.map (fun q =>
    (15+packExp (p.1.1+q.1.1,p.1.2+q.1.2),p.2*q.2)))

lemma oneE_eq (u v l : ℝ) (a : ExpData) (ha : short 4 a) :
    lin (powerSeq u v l) (oneE a) = evalE u v a := by
  unfold oneE lin evalE
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left (fun t ht => ?_))
  exact congrArg ((t.2:ℝ)*·) (pe_pair u v l t.1 (ha t ht)).1

lemma twoE_eq (u v l : ℝ) (a b : ExpData) (ha : short 2 a) (hb : short 2 b) :
    lin (powerSeq u v l) (twoE a b) = l * evalE u v a * evalE u v b := by
  unfold twoE
  rw [lin_sum]
  unfold evalE
  rw [← List.sum_map_mul_left a (fun t => (t.2:ℝ)*vr u v t.1) l,← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left (fun p hp => ?_))
  unfold lin
  rw [List.map_map,← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left (fun q hq => ?_))
  have hv : p.1.1+q.1.1+(p.1.2+q.1.2) ≤ 4 := by
    have := ha p hp
    have := hb q hq
    omega
  simp only [Function.comp_apply,(pe_pair u v l (p.1.1+q.1.1,p.1.2+q.1.2) hv).2,
    vr,pow_add,Int.cast_mul]
  ring

end MOthree.Mark
end

open Finset
noncomputable section
namespace MOthree.Mark
variable {r n : ℕ}


variable {m : ℕ}

def supp (A B : Edge n) : List (Fin n) :=
  (List.finRange n).filter (fun i => i∈A ∨ i∈B)

lemma supp_nd (A B : Edge n) : (supp A B).Nodup :=
  (List.nodup_finRange n).filter _

lemma supp_eq (A B : Edge n) : (supp A B).toFinset=A∪B := by
  ext i
  simp [supp]

def raw (N : ℕ) (A B C D : Edge n) : Sparse :=
  twoE (countData N n (stats [A,B])) (countData N n (stats [C,D]))

def monRows (N : ℕ) (A B C D : Edge n) : Sparse :=
  raw N A B C D ++ raw N A C B D ++ raw N A D B C ++
    times (-3) (oneE (countData N n (stats [A,B,C,D])))

def hitRows (N : ℕ) (A B C D : Edge n) : Sparse :=
  whole N A B C D (supp A B) (supp C D) ++
  whole N A C B D (supp A C) (supp B D) ++
  whole N A D B C (supp A D) (supp B C)

def err (u v l : ℝ) (x : RSeq) (A B C D : Edge n) :=
  l*tv u v [A,B]*tv u v [C,D] - tv u v [A,B,C,D] - certificate n x A B C D

def matchAll (u v l : ℝ) (x : RSeq) (A B C D : Edge n) : Prop :=
  err u v l x A B C D + err u v l x A C B D + err u v l x A D B C = 0

lemma err_ab (u v l : ℝ) (x : RSeq) (A B C D : Edge n) :
    err u v l x B A C D = err u v l x A B C D := by
  simp [err,tv,valueAt,cert_ab _ _ A B C D,mul_comm,mul_assoc,mul_left_comm]

lemma err_cd (u v l : ℝ) (x : RSeq) (A B C D : Edge n) :
    err u v l x A B D C = err u v l x A B C D := by
  simp [err,tv,valueAt,cert_cd _ _ A B C D,mul_comm,mul_assoc,mul_left_comm]

lemma err_swap (u v l : ℝ) (x : RSeq) (A B C D : Edge n) :
    err u v l x C D A B = err u v l x A B C D := by
  simp [err,tv,valueAt,cert_swap _ _ A B C D,mul_comm,mul_assoc,mul_left_comm]

lemma matchAB (u v l : ℝ) (x : RSeq) (A B C D : Edge n) :
    matchAll u v l x A B C D → matchAll u v l x B A C D := by
  unfold matchAll
  rw [err_ab _ _ _ _ A B C D,err_swap _ _ _ _ A D B C,err_swap _ _ _ _ A C B D]
  intro h; linarith only [h]

lemma matchBC (u v l : ℝ) (x : RSeq) (A B C D : Edge n) :
    matchAll u v l x A B C D → matchAll u v l x A C B D := by
  unfold matchAll
  rw [err_cd _ _ _ _ A D B C]
  intro h; linarith only [h]

lemma matchCD (u v l : ℝ) (x : RSeq) (A B C D : Edge n) :
    matchAll u v l x A B C D → matchAll u v l x A B D C := by
  unfold matchAll
  rw [err_cd _ _ _ _ A B C D]
  intro h; linarith only [h]

lemma gram_inj_all (f : Fin m ↪ Fin n) (x : RSeq) (A B C D : Edge m) :
    certificate n x (A.map f) (B.map f) (C.map f) (D.map f) =
      lin x (whole n A B C D (supp A B) (supp C D)) := by
  rw [cert_inj]
  exact whole_eq _ _ _ _ _ _ _ _ (supp_nd _ _) (supp_nd _ _) (supp_eq _ _) (supp_eq _ _)

lemma raw_eq (f : Fin m ↪ Fin n) (u v l : ℝ) (A B C D : Edge m) :
    lin (powerSeq u v l) (raw n A B C D) =
    l*tv u v [A.map f,B.map f]*tv u v [C.map f,D.map f] := by
  unfold raw
  rw [twoE_eq _ _ _ _ _ (short_stats n [A,B]) (short_stats n [C,D])]
  rw [show tv u v [A.map f,B.map f] = _ from pull_eq f u v [A,B],
    show tv u v [C.map f,D.map f] = _ from pull_eq f u v [C,D]]
  rfl

def checkRow (N : ℕ) (M : ℕ → Row) (d : ℤ) (A B C D : Edge m) : Row :=
  plus (scale d (project unit (monRows N A B C D)))
    (scale (-1) (project M (hitRows N A B C D)))

lemma realize_check (f : Fin m ↪ Fin n) (u v l : ℝ)
    (M : ℕ → Row) (d : ℤ) (hd : d ≠ 0) (A B C D : Edge m)
    (h : dot (checkRow n M d A B C D) (powerSeq u v l) = 0) :
    matchAll u v l (candidate M d (powerSeq u v l))
      (A.map f) (B.map f) (C.map f) (D.map f) := by
  have hn : (d:ℝ) ≠ 0 := by exact_mod_cast hd
  have eq : lin (powerSeq u v l) (monRows n A B C D) =
      lin (candidate M d (powerSeq u v l)) (hitRows n A B C D) := by
    rw [checkRow,dot_plus,dot_scale,dot_scale,dot_lin,Int.cast_neg,Int.cast_one] at h
    rw [lin_candidate,eq_div_iff hn]
    linarith only [h]
  have h4 : lin (powerSeq u v l) (oneE (countData n m (stats [A,B,C,D]))) =
      tv u v [A.map f,B.map f,C.map f,D.map f] := by
    rw [oneE_eq _ _ _ _ (short_stats n [A,B,C,D])]
    exact (pull_eq f u v [A,B,C,D]).symm
  simp only [monRows,hitRows,lin_add,raw_eq f,lin_times,h4] at eq
  norm_num only [Int.cast_ofNat,Int.cast_neg] at eq
  have hq1 : tv u v [A.map f,C.map f,B.map f,D.map f] =
      tv u v [A.map f,B.map f,C.map f,D.map f] := by
    simp [tv,valueAt,mul_comm,mul_assoc,mul_left_comm]
  have hq2 : tv u v [A.map f,D.map f,B.map f,C.map f] =
      tv u v [A.map f,B.map f,C.map f,D.map f] := by
    simp [tv,valueAt,mul_comm,mul_assoc,mul_left_comm]
  unfold matchAll err
  rw [hq1,hq2,gram_inj_all,gram_inj_all,gram_inj_all]
  linarith only [eq]

end MOthree.Mark
end

open Finset
noncomputable section
namespace MOthree.Mark
variable {r n : ℕ}


/- Separate the 30 integer coefficients using positional notation.
A checked absolute coefficient bound excludes all possible carries. -/
def radix : ℤ := 10^40

def mass : Row → ℤ
  | [] => 0
  | c::cs => |c|+mass cs

def roll : Row → ℤ
  | [] => 0
  | c::cs => c+radix*roll cs

lemma mass_ge (z : Row) : 0 ≤ mass z := by
  induction z with
  | nil => exact le_rfl
  | cons c cs h => exact add_nonneg (abs_nonneg c) h

lemma mass_plus (a b : Row) : mass (plus a b) ≤ mass a+mass b := by
  induction a generalizing b with
  | nil => simp [plus,mass]
  | cons c cs h =>
    cases b with
    | nil => simp [plus,mass]
    | cons d ds =>
      simp only [plus,mass]
      linarith only [h ds,abs_add_le c d]

lemma mass_scale (c : ℤ) (a : Row) : mass (scale c a) = |c| * mass a := by
  unfold scale
  induction a with
  | nil => simp [mass]
  | cons d ds h => simp only [List.map_cons,mass,h,abs_mul,mul_add]

lemma roll_plus (a b : Row) : roll (plus a b) = roll a+roll b := by
  induction a generalizing b with
  | nil => simp [plus,roll]
  | cons c cs h =>
    cases b with
    | nil => simp [plus,roll]
    | cons d ds =>
      rw [plus,roll,h,roll,roll]
      ring

lemma roll_scale (c : ℤ) (a : Row) : roll (scale c a) = c*roll a := by
  unfold scale
  induction a with
  | nil => simp [roll]
  | cons d ds h => simp only [List.map_cons,roll,h]; ring

def code (seq : ℕ → ℤ) : Sparse → ℤ
  | [] => 0
  | (i,c)::qs => c*seq i+code seq qs

def limit (seq : ℕ → ℤ) : Sparse → ℤ
  | [] => 0
  | (i,c)::qs => |c| * seq i+limit seq qs

lemma roll_project (M : ℕ → Row) (a : Sparse) :
    roll (project M a) = code (fun i => roll (M i)) a := by
  induction a with
  | nil => rfl
  | cons p xs h =>
    rcases p with ⟨i,c⟩
    rw [project,roll_plus,h,roll_scale,code]

lemma mass_project (M : ℕ → Row) (a : Sparse) :
    mass (project M a) ≤ limit (fun i => mass (M i)) a := by
  induction a with
  | nil => exact le_rfl
  | cons p xs h =>
    rcases p with ⟨i,c⟩
    rw [project,limit]
    apply (mass_plus _ _).trans
    rw [mass_scale]
    exact add_le_add_right h _

lemma radix_inj (z : Row) (h : roll z = 0) (hb : mass z < radix) (x : RSeq) :
    dot z x = 0 := by
  induction z generalizing x with
  | nil => rfl
  | cons c cs ih =>
    rw [roll] at h
    rw [mass] at hb
    have hd : c = radix * (-roll cs) := by linarith only [h]
    have hr : roll cs = 0 := by
      by_contra he
      have h1 : (1:ℤ) ≤ |-roll cs| := by
        rw [abs_neg]; exact Int.one_le_abs he
      have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ radix by norm_num [radix])
      have heq : |c| = radix * |-roll cs| := by rw [hd,abs_mul,abs_of_nonneg (by norm_num [radix] : 0 ≤ radix)]
      linarith only [hm,heq,mass_ge cs,hb]
    have hc : c=0 := by rw [hr,mul_zero,add_zero] at h; exact h
    rw [dot,ih (by exact hr) (by linarith only [hb,abs_nonneg c]) (sh x),hc]
    simp

def agrees (R S : Sparse) (M : ℕ → Row) (d : ℤ) (z : Row) : Prop :=
  d*code (fun j => roll (unit j)) R - code (fun j => roll (M j)) S - roll z = 0 ∧
  |d| * limit (fun j => mass (unit j)) R + limit (fun j => mass (M j)) S + mass z < radix

instance agreesDec (R S : Sparse) (M : ℕ → Row) (d : ℤ) (z : Row) :
    Decidable (agrees R S M d z) := by unfold agrees; infer_instance

lemma agrees_dot (R S : Sparse) (M : ℕ → Row) (d : ℤ) (z : Row)
    (h : agrees R S M d z) (x : RSeq) :
    dot (plus (scale d (project unit R)) (scale (-1) (project M S))) x = dot z x := by
  let a := plus (scale d (project unit R)) (scale (-1) (project M S))
  have he : roll (plus a (scale (-1) z)) = 0 := by
    unfold a
    simp only [roll_plus,roll_scale,roll_project]
    linarith only [h.1]
  have hm : mass (plus a (scale (-1) z)) < radix := by
    unfold a
    refine lt_of_le_of_lt (mass_plus _ _) ?_
    refine lt_of_le_of_lt (add_le_add_left (mass_plus _ _) _) ?_
    simp only [mass_scale,abs_neg,abs_one,one_mul]
    have ht := mul_le_mul_of_nonneg_left (mass_project unit R) (abs_nonneg d)
    linarith only [ht,mass_project M S,h.2]
  have hx := radix_inj _ he hm x
  rw [dot_plus,dot_scale,Int.cast_neg,Int.cast_one] at hx
  change dot a x = _
  linarith only [hx]

end MOthree.Mark
end

open Finset
noncomputable section
namespace MOthree.Mark
variable {r n : ℕ}


abbrev MarkData := List (ℕ × Tag × ℕ)
abbrev WordData := StatData × StatData × StatData × StatData × StatData × StatData × StatData

def oneMarks (A B C D : Edge n) : MarkData :=
  (List.range 5).flatMap (fun r =>
    (marks r A B C D (supp A B) (supp C D)).map (fun p => (r,p)))

def collect (A B C D : Edge n) : MarkData :=
  oneMarks A B C D ++ oneMarks A C B D ++ oneMarks A D B C

def process (N : ℕ) (a : MarkData) : Sparse :=
  a.flatMap fun p => coef p.1 N p.2

def catalog (A B C D : Edge n) : WordData :=
  (stats [A,B],stats [C,D],stats [A,C],stats [B,D],stats [A,D],stats [B,C],stats [A,B,C,D])

def emit (N n : ℕ) (a : WordData) : Sparse :=
  let k := countData N n
  let (ab,cd,ac,bd,ad,bc,g) := a
  twoE (k ab) (k cd) ++ twoE (k ac) (k bd) ++ twoE (k ad) (k bc) ++ times (-3) (oneE (k g))

lemma collect_eq (N : ℕ) (A B C D : Edge n) :
    hitRows N A B C D = process N (collect A B C D) := by
  simp [process,collect,oneMarks,hitRows,whole,List.flatMap_assoc,List.flatMap_map]

lemma catalog_eq (N : ℕ) (A B C D : Edge n) :
    monRows N A B C D = emit N n (catalog A B C D) := rfl

set_option synthInstance.maxSize 2048 in
structure Case where
  dim : ℕ
  words : WordData
  signs : MarkData
deriving DecidableEq

def sample (A B C D : Edge n) : Case := ⟨n,catalog A B C D,collect A B C D⟩

def fits (N : ℕ) (M : ℕ → Row) (d : ℤ) (z : Row) (c : Case) : Prop :=
  agrees (emit N c.dim c.words) (process N c.signs) M d z

instance fitsDec (N : ℕ) (M : ℕ → Row) (d : ℤ) (z : Row) (c : Case) :
    Decidable (fits N M d z c) := by unfold fits; infer_instance

lemma applies {m : ℕ} (f : Fin m ↪ Fin n) (u v l : ℝ) (M : ℕ → Row) (d : ℤ)
    (hd : 0 < d) (z : Row) (hz : dot z (powerSeq u v l) = 0)
    (A B C D : Edge m) (c : Case) (hc : sample A B C D=c) (hs : fits n M d z c) :
    matchAll u v l (candidate M d (powerSeq u v l))
      (A.map f) (B.map f) (C.map f) (D.map f) := by
  apply realize_check _ _ _ _ _ _ hd.ne'
  unfold checkRow
  rw [collect_eq,catalog_eq]
  subst c
  exact (agrees_dot _ _ _ _ _ hs _).trans hz

end MOthree.Mark
end

open Finset
noncomputable section
namespace MOthree.Mark
variable {r n : ℕ}


def close (a b : ℝ) : Prop :=
  |a| ≤ 1 ∧ |b| ≤ 1 ∧ |a-b| ≤ 1/10^12

lemma close_pow (a b : ℝ) (h : close a b) (j : ℕ) :
    |a^j-b^j| ≤ j*(1/10^12:ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h0 : |a^j| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) h.1
    rw [pow_succ,pow_succ,show a^j*a-b^j*b=a^j*(a-b)+(a^j-b^j)*b by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h1 := mul_le_mul h0 h.2.2 (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul ih h.2.1 (abs_nonneg _) (by positivity)
    rw [Nat.cast_succ]
    linarith only [h1,h2]

lemma close_monom (u v l U V L : ℝ) (hu : close u U) (hv : close v V) (hl : close l L)
    (i j : ℕ) (h : i+j≤4) :
    |l*(u^i*v^j)-L*(U^i*V^j)| ≤ 5/10^12 := by
  have hu' : |u^i| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hu.1
  have hU' : |U^i| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hu.2.1
  have hV' : |V^j| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hv.2.1
  have h1 := mul_le_mul hu' (close_pow v V hv j) (abs_nonneg _) (by norm_num)
  have h2 := mul_le_mul (close_pow u U hu i) hV' (abs_nonneg _) (by positivity)
  have h3 : |u^i*v^j-U^i*V^j| ≤ 4/10^12 := by
    rw [show u^i*v^j-U^i*V^j=u^i*(v^j-V^j)+(u^i-U^i)*V^j by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have hh : (i:ℝ)+j ≤ 4 := by exact_mod_cast h
    linarith only [h1,h2,hh]
  rw [show l*(u^i*v^j)-L*(U^i*V^j)=l*(u^i*v^j-U^i*V^j)+(l-L)*(U^i*V^j) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul]
  have h4 := mul_le_mul hl.1 h3 (abs_nonneg _) (by norm_num)
  have h5 := mul_le_mul hl.2.2 (mul_le_mul hU' hV' (abs_nonneg _) (by norm_num))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
  linarith only [h4,h5]

lemma close_seq (u v l U V L : ℝ) (hu : close u U) (hv : close v V) (hl : close l L)
    (i : ℕ) :
    |powerSeq u v l i - powerSeq U V L i| ≤ 5/10^12 := by
  let a := if 15 ≤ i then l else 1
  let b := if 15 ≤ i then L else 1
  have hh : close a b := by
    by_cases h : 15 ≤ i
    · simpa [a,b,h] using hl
    · norm_num [a,b,h,close]
  have hm := close_monom u v a U V b hu hv hh
  have hv' : i%15≤14 := by omega
  unfold powerSeq
  change |a * _ - b * _| ≤ _
  interval_cases (i%15)
  · simpa only [pow_zero,pow_one,mul_one,one_mul] using hm 0 0 (by decide)
  · simpa only [pow_zero,pow_one,mul_one,one_mul] using hm 1 0 (by decide)
  · simpa only [pow_zero,pow_one,mul_one,one_mul] using hm 0 1 (by decide)
  · simpa only [pow_zero,pow_one,mul_one,one_mul] using hm 2 0 (by decide)
  · simpa only [pow_zero,pow_one,mul_one,one_mul] using hm 1 1 (by decide)
  · simpa only [pow_zero,pow_one,mul_one,one_mul] using hm 0 2 (by decide)
  · simpa only [pow_zero,pow_one,mul_one,one_mul] using hm 3 0 (by decide)
  · simpa only [pow_zero,pow_one,mul_one,one_mul] using hm 2 1 (by decide)
  · simpa only [pow_zero,pow_one,mul_one,one_mul] using hm 1 2 (by decide)
  · simpa only [pow_zero,pow_one,mul_one,one_mul] using hm 0 3 (by decide)
  · simpa only [pow_zero,pow_one,mul_one,one_mul] using hm 4 0 (by decide)
  · simpa only [pow_zero,pow_one,mul_one,one_mul] using hm 3 1 (by decide)
  · simpa only [pow_zero,pow_one,mul_one,one_mul] using hm 2 2 (by decide)
  · simpa only [pow_zero,pow_one,mul_one,one_mul] using hm 1 3 (by decide)
  · simpa only [pow_zero,pow_one,mul_one,one_mul] using hm 0 4 (by decide)

lemma close_uv (j : ℕ) (hj : 8≤j) (hj' : j≤12) (u v : ℝ)
    (hu : |10^14*u-U j| ≤ 100) (hv : |10^14*v-V j| ≤ 100) :
    close u (U j/10^14) ∧ close v (V j/10^14) ∧
    close (profile j 4 1 v u / (profile j 2 1 v u)^2) (L j) := by
  obtain ⟨hl,hL⟩ := l_close j hj hj' u v hu hv
  have hU : |U j| ≤ 10^14/2 := by interval_cases j <;> norm_num [U]
  have hV : |V j| ≤ 10^14/2 := by interval_cases j <;> norm_num [V]
  have e (a b : ℝ) (he : |10^14*a-b|≤100) (hb : |b|≤10^14/2) : close a (b/10^14) := by
    unfold close
    rw [abs_le] at he hb
    simp only [abs_le]
    refine ⟨?_,?_,?_⟩ <;> constructor <;> linarith
  refine ⟨e _ _ hu hU,e _ _ hv hV,?_,by linarith only [hL],hl⟩
  rw [abs_le] at hL hl ⊢
  constructor <;> linarith only [hL,hl]

end MOthree.Mark
end

open Finset
noncomputable section
namespace MOthree.Mark
variable {r n : ℕ}


def scalePow (a b s t : ℤ) (i : ℕ) : ℤ :=
  (if 15 ≤ i then t else s) *
    match i%15 with
    | 0 => 10^56
    | 1 => a*10^42 | 2 => b*10^42
    | 3 => a^2*10^28 | 4 => a*b*10^28 | 5 => b^2*10^28
    | 6 => a^3*10^14 | 7 => a^2*b*10^14 | 8 => a*b^2*10^14 | 9 => b^3*10^14
    | 10 => a^4 | 11 => a^3*b | 12 => a^2*b^2 | 13 => a*b^3
    | _ => b^4

set_option maxHeartbeats 1000000 in
lemma scalePow_eq (a b s t : ℤ) (hs : 0 < s) (i : ℕ) :
    (scalePow a b s t i : ℝ) =
      (10^56*(s:ℝ))*powerSeq (a/10^14) (b/10^14) (t/s) i := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hi : i%15≤14 := by omega
  unfold scalePow powerSeq
  by_cases h : 15 ≤ i
  · rw [if_pos h,if_pos h]
    interval_cases (i%15) <;> norm_num <;> field_simp <;> ring
  · rw [if_neg h,if_neg h]
    interval_cases (i%15) <;> norm_num <;> ring

def prodRow : Row → (ℕ → ℤ) → ℤ
  | [], _ => 0
  | c::cs,z => c*z 0 + prodRow cs (fun j => z (j+1))

lemma prodRow_eq (a : Row) (z : ℕ → ℤ) (y : RSeq) (r : ℝ)
    (he : ∀ i, (z i : ℝ) = r*y i) :
    (prodRow a z : ℝ) = r*dot a y := by
  induction a generalizing z y with
  | nil => simp [prodRow,dot]
  | cons c cs ih =>
    rw [prodRow,dot,Int.cast_add,Int.cast_mul,he,ih _ (sh y) (fun j => he (j+1))]
    ring

lemma dot_close (a : Row) (x y : RSeq) (h : ∀ i, |x i-y i| ≤ 5/10^12) :
    |dot a x-dot a y| ≤ (mass a:ℝ)*(5/10^12) := by
  induction a generalizing x y with
  | nil => simp [dot,mass]
  | cons c cs ih =>
    rw [dot,dot,show (c:ℝ)*x 0+dot cs (sh x)-((c:ℝ)*y 0+dot cs (sh y)) =
      c*(x 0-y 0)+(dot cs (sh x)-dot cs (sh y)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,mass,Int.cast_add,Int.cast_abs,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h 0) (abs_nonneg _))
      (ih (sh x) (sh y) (fun j => h (j+1)))

def closeCheck (a b s t d : ℤ) (M : ℕ → Row) (q : Row) : Bool :=
  (List.range 26).all fun i =>
    decide (mass (M i) ≤ 150000*d ∧
      |10^8 * prodRow (M i) (scalePow a b s t) - (q[i]?.getD 0)*d*(10^56*s)| ≤ d*(10^56*s))

lemma close_check_lemma (a b s t d : ℤ) (hs : 0 < s) (hd : 0 < d)
    (M : ℕ → Row) (q : Row) (H : closeCheck a b s t d M q = true)
    (x : RSeq) (hx : ∀ i, |x i - powerSeq (a/10^14) (b/10^14) (t/s) i| ≤ 5/10^12) :
    ∀ i:Fin 26, |(10:ℝ)^8*candidate M d x i.val - (q[i.val]?.getD 0 : ℤ)| ≤ 100 := by
  intro i
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  let Z := M i.val
  let Q := q[i.val]?.getD 0
  obtain ⟨hm,he⟩ := of_decide_eq_true
    (List.all_eq_true.mp H i.val (List.mem_range.mpr i.isLt))
  have hm' : (mass Z:ℝ) ≤ 150000*d := by exact_mod_cast hm
  let y := powerSeq (a/10^14) (b/10^14) ((t:ℝ)/s)
  have hv : |(10:ℝ)^8 * prodRow Z (scalePow a b s t) - (Q:ℝ)*(d:ℝ)*(10^56*(s:ℝ))| ≤ (d:ℝ)*(10^56*(s:ℝ)) := by
    exact_mod_cast he
  rw [prodRow_eq _ _ y _ (scalePow_eq a b s t hs),
    show (10:ℝ)^8*(10^56*s*dot Z y)-Q*d*(10^56*s) =
      (10^8*dot Z y-Q*d)*(10^56*s) by ring,abs_mul,abs_of_pos
        (show (0:ℝ) < 10^56*s by positivity)] at hv
  have h1 := (mul_le_mul_iff_left₀ (show (0:ℝ) < 10^56*s by positivity)).mp hv
  have h2 := dot_close Z x y hx
  change |10^8*(dot Z x/d) - Q| ≤ (100:ℝ)
  rw [← mul_div_assoc,div_sub' hd'.ne',abs_div,abs_of_pos hd',div_le_iff₀ hd']
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith only [h1,h2,hm',hd']

end MOthree.Mark
end

open Finset
noncomputable section
namespace MOthree.Mark
variable {r n : ℕ}


abbrev Quart (n : ℕ) := Edge n → Edge n → Edge n → Edge n → ℝ

lemma swap23 (E : Finset (Edge n)) (w : Edge n → ℝ) (F : Quart n) :
    quad4 E w (fun a b c d => F a c b d) = quad4 E w F := by
  unfold quad4
  refine sum_congr rfl (fun a _ => ?_)
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring)))

lemma rotate234 (E : Finset (Edge n)) (w : Edge n → ℝ) (F : Quart n) :
    quad4 E w (fun a b c d => F a d b c) = quad4 E w F := by
  unfold quad4
  refine sum_congr rfl (fun a _ => ?_)
  calc
    _ = ∑ b ∈ E, ∑ d ∈ E, ∑ c ∈ E, F a d b c*w a*w b*w c*w d :=
      sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring)))

lemma quad4_zero (E : Finset (Edge n)) (w : Edge n → ℝ) (F : Quart n)
    (h : ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E, ∀ d ∈ E, F a b c d+F a c b d+F a d b c=0) :
    quad4 E w F = 0 := by
  have hz : quad4 E w (fun a b c d => F a b c d+F a c b d+F a d b c) = 0 := by
    refine sum_eq_zero (fun a ha => sum_eq_zero (fun b hb => sum_eq_zero (fun c hc =>
      sum_eq_zero (fun d hd => ?_))))
    dsimp only
    rw [h a ha b hb c hc d hd]
    ring
  have h1 := swap23 E w F
  have h2 := rotate234 E w F
  simp only [quad4,add_mul,sum_add_distrib] at hz h1 h2 ⊢
  linarith only [hz,h1,h2]

def quad2 (E : Finset (Edge n)) (z : Edge n → ℝ) (F : Edge n → Edge n → ℝ) :=
  ∑ A ∈ E, ∑ B ∈ E, F A B*z A*z B

lemma split4 (E : Finset (Edge n)) (z : Edge n → ℝ)
    (F : Edge n → Edge n → ℝ) (l : ℝ) :
    quad4 E z (fun a b c d => l*F a b*F c d) = l*(quad2 E z F)^2 := by
  unfold quad4 quad2
  rw [pow_two]
  simp only [mul_sum,sum_mul]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ =>
    sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))))

def block (T : Edge n) (u v : ℝ) (A : Edge n) := g u v (A∩T).card
def blockValue (E : Finset (Edge n)) (z : Edge n → ℝ) (u v : ℝ)
    (T : Edge n) := ∑ A ∈ E, block T u v A * z A

lemma split2 (E : Finset (Edge n)) (z : Edge n → ℝ) (u v : ℝ) (T : Edge n) :
    quad2 E z (fun A B => block T u v A * block T u v B) =
      blockValue E z u v T ^ 2 := by
  unfold quad2 blockValue
  rw [pow_two]
  simp only [mul_sum,sum_mul]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

def momentBlock (E : Finset (Edge n)) (z : Edge n → ℝ) (u v : ℝ) (p : ℕ) :=
  ∑ T ∈ (univ : Edge n).powersetCard 3, blockValue E z u v T ^ p

lemma block2 (E : Finset (Edge n)) (z : Edge n → ℝ) (u v : ℝ) :
    quad2 E z (fun A B => tv u v [A,B]) = momentBlock E z u v 2 := by
  have e (A B : Edge n) :
      tv u v [A,B] = ∑ T ∈ (univ : Edge n).powersetCard 3,
        block T u v A * block T u v B := by simp [tv,valueAt,block]
  unfold momentBlock
  simp only [e,← split2,quad2,sum_mul]
  rw [sum_comm (s:=(univ : Edge n).powersetCard 3)]
  exact sum_congr rfl (fun _ _ => sum_comm)

lemma block4 (E : Finset (Edge n)) (z : Edge n → ℝ) (u v : ℝ) :
    quad4 E z (fun A B C D => tv u v [A,B,C,D]) = momentBlock E z u v 4 := by
  let K (T : Edge n) (A B : Edge n) := block T u v A * block T u v B
  have e (A B C D : Edge n) :
      tv u v [A,B,C,D] = ∑ T ∈ (univ : Edge n).powersetCard 3,
        1*K T A B*K T C D := by simp [tv,valueAt,K,block,mul_assoc]
  simp only [e]
  rw [quad4_sum E z _ (fun T a b c d => 1*K T a b*K T c d)]
  refine sum_congr rfl (fun T _ => ?_)
  rw [split4,one_mul]
  unfold K
  rw [split2]
  ring

def hasCertificate (n : ℕ) (u v l : ℝ) : Prop :=
  ∃ x : RSeq, (∀ r, r<5 → Positive (stamp x r)) ∧
    ∀ A B C D : Edge n, A.card=2 → B.card=2 → C.card=2 → D.card=2 →
      matchAll u v l x A B C D

lemma block_bound (u v l : ℝ) (hc : hasCertificate n u v l)
    (z : Edge n → ℝ) :
    let E := (univ : Edge n).powersetCard 2
    momentBlock E z u v 4 ≤ l*(momentBlock E z u v 2)^2 := by
  intro E
  obtain ⟨x,hx,hm⟩ := hc
  have hz := quad4_zero E z (err u v l x) (fun a ha b hb c hc d hd =>
    hm _ _ _ _ (mem_powersetCard.mp ha).2 (mem_powersetCard.mp hb).2
       (mem_powersetCard.mp hc).2 (mem_powersetCard.mp hd).2)
  have e : l*(momentBlock E z u v 2)^2 - momentBlock E z u v 4 -
      quad4 E z (certificate n x) = 0 := by
    rw [← block2,← split4,← block4]
    simpa only [quad4,err,sub_mul,sum_sub_distrib] using hz
  linarith only [e,certificate_pos _ hx E z]

end MOthree.Mark
end

open Finset
noncomputable section
namespace MOthree.Mark
variable {r n : ℕ}


open OMA.S_mo_506044

def optimalTest (n : ℕ) : Prop :=
  ∀ u v l : ℝ, |10^14*u-U n| ≤ 100 → |10^14*v-V n| ≤ 100 →
    l = profile n 4 1 v u / (profile n 2 1 v u)^2 → station n u v l →
      hasCertificate n u v l

lemma ready_positive (n : ℕ) (hn : 8 ≤ n) (hn' : n ≤ 12)
    (M : ℕ → Row) (d a b s t : ℤ) (q : Row) (hd : 0 < d) (hs : 0 < s)
    (ha : (a:ℝ)=U n) (hb : (b:ℝ)=V n) (hl : (t:ℝ)/(s:ℝ)=L n)
    (hc : closeCheck a b s t d M q=true) (hp : positive_test q=true)
    (u v l : ℝ) (hu : |10^14*u-U n| ≤ 100) (hv : |10^14*v-V n| ≤ 100)
    (leq : l=profile n 4 1 v u / (profile n 2 1 v u)^2) :
    ∀ r, r<5 → Positive (stamp (candidate M d (powerSeq u v l)) r) := by
  apply stamps_positive q _ hp
  apply close_check_lemma a b s t d hs hd M q hc
  rw [ha,hb,hl,leq]
  obtain ⟨h1,h2,h3⟩ := close_uv n hn hn' u v hu hv
  exact close_seq _ _ _ _ _ _ h1 h2 h3

lemma wins (n : ℕ) (hn : 8 ≤ n) (hn' : n ≤ 12)
    (u v l : ℝ) (hu : |10^14*u-U n| ≤ 100) (hv : |10^14*v-V n| ≤ 100)
    (hc : hasCertificate n u v l) :
    l ∈ admissible n 3 := by
  intro w
  obtain ⟨z,hz⟩ := move_weights n hn hn' u v hu hv w
  have h (p : ℕ) : moment 3 p w =
      momentBlock ((univ : Edge n).powersetCard 2) z u v p := by
    refine sum_congr rfl (fun T hT => ?_)
    rw [hz T (mem_powersetCard.mp hT).2]
    rfl
  rw [h,h]
  exact block_bound u v l hc z

lemma finish_five
    (profileID : ∀ {v : ℕ} (A : Finset (Fin v)), A.card=3 → ∀ t z : ℝ, ∀ p : ℕ,
      moment 3 p (twoClass A t z) = profile v p 1 t z)
    (good : ∀ v : ℕ, 8 ≤ v → v ≤ 12 → optimalTest v) :
    ∀ v : ℕ, 8 ≤ v → v ≤ 12 →
      ∃ (A : Finset (Fin v)) (u t z : ℝ),
        let w := fun e : Finset (Fin v) => if e ⊆ A then u else if Disjoint e A then z else t
        0 < moment 3 2 w ∧ IsLeast (admissible v 3) (moment 3 4 w / moment 3 2 w ^ 2) := by
  intro n hn hn'
  obtain ⟨u,v,hu,hv,hs⟩ := local_solutions n hn hn'
  have hl := wins n hn hn' u v _ hu hv (good n hn hn' u v _ hu hv rfl hs)
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq
    (s:=(univ : Edge n)) (n:=3) (by simp; omega)
  refine ⟨A,1,v,u,?_⟩
  change 0 < moment 3 2 (twoClass A v u) ∧
    IsLeast (admissible n 3) (moment 3 4 (twoClass A v u) / moment 3 2 (twoClass A v u) ^ 2)
  have hp : 0 < moment 3 2 (twoClass A v u) := by
    rw [profileID A ha]
    unfold profile
    positivity
  refine ⟨hp,?_,?_⟩
  · rw [profileID A ha,profileID A ha]
    exact hl
  · intro t ht
    exact (div_le_iff₀ (pow_pos hp 2)).mpr (ht _)

end MOthree.Mark
end

noncomputable section
namespace MOthree.Mark

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c0 : Case := ⟨2,
  ([((2,0,0),1),((1,0,2),2),((0,2,0),1)],[((2,0,0),1),((1,0,2),2),((0,2,0),1)],[((2,0,0),1),((1,0,2),2),((0,2,0),1)],[((2,0,0),1),((1,0,2),2),((0,2,0),1)],[((2,0,0),1),((1,0,2),2),((0,2,0),1)],[((2,0,0),1),((1,0,2),2),((0,2,0),1)],[((2,0,0),1),((1,0,4),2),((0,4,0),1)]),
  [(0,(0,0,0),1),(1,(0,0,1),2),(1,(0,0,0),2),(2,(0,0,2),2),(0,(0,0,0),1),(1,(0,0,1),2),(1,(0,0,0),2),(2,(0,0,2),2),(0,(0,0,0),1),(1,(0,0,1),2),(1,(0,0,0),2),(2,(0,0,2),2)]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma sample0 : sample ({0,1} : Edge 2) {0,1} {0,1} {0,1} = c0 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c1 : Case := ⟨3,
  ([((3,0,0),1),((2,0,2),2),((1,2,0),1),((2,0,0),1),((1,0,2),2),((0,2,0),1)],[((3,0,0),1),((2,0,2),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((3,0,0),1),((2,0,2),2),((1,2,0),1),((2,0,0),1),((1,0,2),2),((0,2,0),1)],[((3,0,0),1),((2,0,2),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((3,0,0),1),((2,0,2),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((3,0,0),1),((2,0,2),2),((1,2,0),1),((2,0,0),1),((1,0,2),2),((0,2,0),1)],[((3,0,0),1),((2,0,4),1),((2,0,3),1),((1,3,1),1),((2,0,1),1),((1,1,3),1),((1,0,4),1),((0,4,0),1)]),
  [(0,(0,1,0),1),(1,(0,1,0),3),(1,(0,1,1),1),(1,(0,2,0),1),(1,(0,2,1),1),(2,(0,3,1),1),(2,(0,1,1),2),(2,(0,3,2),1),(2,(0,2,1),1),(2,(0,2,2),1),(0,(0,1,0),1),(1,(0,1,0),3),(1,(0,1,1),1),(1,(0,2,0),1),(1,(0,2,1),1),(2,(0,3,1),1),(2,(0,1,1),2),(2,(0,3,2),1),(2,(0,2,1),1),(2,(0,2,2),1),(0,(1,0,0),1),(1,(1,0,0),3),(1,(1,0,1),1),(1,(2,0,0),1),(1,(2,0,1),1),(2,(1,0,1),2),(2,(3,0,1),1),(2,(3,0,2),1),(2,(2,0,1),1),(2,(2,0,2),1)]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma sample1 : sample ({0,1} : Edge 3) {0,1} {0,1} {0,2} = c1 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c2 : Case := ⟨4,
  ([((4,0,0),1),((3,0,2),2),((2,2,0),1),((3,0,0),2),((2,0,2),4),((1,2,0),2),((2,0,0),1),((1,0,2),2),((0,2,0),1)],[((4,0,0),1),((3,0,1),4),((2,1,0),2),((2,0,2),4),((1,1,1),4),((0,2,0),1)],[((4,0,0),1),((3,0,2),2),((2,2,0),1),((3,0,0),2),((2,0,2),4),((1,2,0),2),((2,0,0),1),((1,0,2),2),((0,2,0),1)],[((4,0,0),1),((3,0,1),4),((2,1,0),2),((2,0,2),4),((1,1,1),4),((0,2,0),1)],[((4,0,0),1),((3,0,1),4),((2,1,0),2),((2,0,2),4),((1,1,1),4),((0,2,0),1)],[((4,0,0),1),((3,0,2),2),((2,2,0),1),((3,0,0),2),((2,0,2),4),((1,2,0),2),((2,0,0),1),((1,0,2),2),((0,2,0),1)],[((4,0,0),1),((3,0,3),2),((2,3,0),1),((3,0,1),2),((2,0,4),4),((1,3,1),2),((2,1,0),1),((1,1,3),2),((0,4,0),1)]),
  [(0,(0,2,0),1),(1,(0,3,0),6),(1,(0,3,1),2),(2,(0,4,0),4),(2,(0,5,1),8),(2,(0,4,2),2),(0,(0,2,0),1),(1,(0,3,0),6),(1,(0,3,1),2),(2,(0,4,0),4),(2,(0,5,1),8),(2,(0,4,2),2),(0,(2,0,0),1),(1,(3,0,0),6),(1,(3,0,1),2),(2,(4,0,0),4),(2,(5,0,1),8),(2,(4,0,2),2)]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma sample2 : sample ({0,1} : Edge 4) {0,1} {0,1} {2,3} = c2 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c3 : Case := ⟨3,
  ([((3,0,0),1),((2,0,2),2),((1,2,0),1),((2,0,0),1),((1,0,2),2),((0,2,0),1)],[((3,0,0),1),((2,0,2),2),((2,0,0),1),((1,0,2),2),((1,2,0),1),((0,2,0),1)],[((3,0,0),1),((2,0,2),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((3,0,0),1),((2,0,2),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((3,0,0),1),((2,0,2),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((3,0,0),1),((2,0,2),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((3,0,0),1),((2,0,4),1),((2,0,2),2),((1,2,2),2),((1,0,4),1),((0,4,0),1)]),
  [(0,(0,0,0),1),(1,(0,0,0),3),(1,(0,0,1),1),(2,(0,0,1),2),(0,(1,1,0),1),(1,(1,1,1),2),(1,(1,1,0),2),(1,(1,2,0),2),(1,(2,1,0),2),(1,(2,2,1),1),(2,(1,1,2),2),(2,(1,3,1),2),(2,(1,2,1),2),(2,(3,1,1),2),(2,(3,3,2),2),(2,(3,3,1),2),(2,(2,1,1),2),(2,(2,2,2),2),(2,(2,2,1),2),(3,(2,2,3),2),(3,(1,1,3),2),(3,(0,0,3),2),(0,(1,1,0),1),(1,(1,1,1),2),(1,(1,1,0),2),(1,(1,2,0),2),(1,(2,1,0),2),(1,(2,2,1),1),(2,(1,1,2),2),(2,(1,3,1),2),(2,(1,2,1),2),(2,(3,1,1),2),(2,(3,3,2),2),(2,(3,3,1),2),(2,(2,1,1),2),(2,(2,2,2),2),(2,(2,2,1),2),(3,(2,2,3),2),(3,(1,1,3),2),(3,(0,0,3),2)]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma sample3 : sample ({0,1} : Edge 3) {0,1} {0,2} {0,2} = c3 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c4 : Case := ⟨4,
  ([((4,0,0),1),((3,0,2),2),((2,2,0),1),((3,0,0),2),((2,0,2),4),((1,2,0),2),((2,0,0),1),((1,0,2),2),((0,2,0),1)],[((4,0,0),1),((3,0,2),1),((3,0,0),1),((2,0,2),2),((3,0,1),2),((2,1,1),2),((2,0,1),2),((1,1,1),2),((1,2,0),1),((1,0,2),1),((0,2,0),1)],[((4,0,0),1),((3,0,2),1),((3,0,1),2),((2,1,1),2),((2,0,2),2),((1,2,0),1),((3,0,0),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((4,0,0),1),((3,0,2),1),((3,0,1),2),((2,1,1),2),((3,0,0),1),((2,0,2),2),((2,0,1),2),((1,1,1),2),((1,2,0),1),((1,0,2),1),((0,2,0),1)],[((4,0,0),1),((3,0,2),1),((3,0,1),2),((2,1,1),2),((3,0,0),1),((2,0,2),2),((2,0,1),2),((1,1,1),2),((1,2,0),1),((1,0,2),1),((0,2,0),1)],[((4,0,0),1),((3,0,2),1),((3,0,1),2),((2,1,1),2),((2,0,2),2),((1,2,0),1),((3,0,0),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((4,0,0),1),((3,0,4),1),((3,0,2),1),((2,2,2),1),((3,0,1),2),((2,1,3),2),((2,0,3),2),((1,3,1),2),((2,0,2),1),((1,2,2),1),((1,0,4),1),((0,4,0),1)]),
  [(0,(0,1,0),1),(1,(0,1,0),4),(1,(0,2,0),1),(1,(0,2,1),1),(2,(0,1,0),4),(2,(0,3,1),2),(2,(0,2,1),2),(0,(1,1,0),1),(1,(1,1,0),3),(1,(1,2,0),2),(1,(1,1,1),1),(1,(2,1,0),2),(1,(2,2,1),1),(2,(1,1,1),2),(2,(1,3,0),2),(2,(1,2,0),2),(2,(1,2,1),1),(2,(3,1,0),2),(2,(3,3,1),3),(2,(1,3,1),1),(2,(3,1,1),1),(2,(3,3,2),1),(2,(2,1,0),2),(2,(2,2,1),3),(2,(2,1,1),1),(2,(2,2,2),1),(3,(2,2,2),2),(3,(1,1,2),2),(3,(0,0,2),2),(0,(1,1,0),1),(1,(1,1,0),3),(1,(1,2,0),2),(1,(1,1,1),1),(1,(2,1,0),2),(1,(2,2,1),1),(2,(1,1,1),2),(2,(1,3,0),2),(2,(1,2,0),2),(2,(1,2,1),1),(2,(3,1,0),2),(2,(3,3,1),3),(2,(1,3,1),1),(2,(3,1,1),1),(2,(3,3,2),1),(2,(2,1,0),2),(2,(2,2,1),3),(2,(2,1,1),1),(2,(2,2,2),1),(3,(2,2,2),2),(3,(1,1,2),2),(3,(0,0,2),2)]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma sample4 : sample ({0,1} : Edge 4) {0,1} {0,2} {0,3} = c4 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c5 : Case := ⟨3,
  ([((3,0,0),1),((2,0,2),2),((1,2,0),1),((2,0,0),1),((1,0,2),2),((0,2,0),1)],[((3,0,0),1),((2,0,1),2),((1,0,2),1),((2,0,2),1),((1,1,1),2),((0,2,0),1)],[((3,0,0),1),((2,0,2),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((3,0,0),1),((2,0,1),2),((2,0,2),1),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((3,0,0),1),((2,0,1),2),((2,0,2),1),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((3,0,0),1),((2,0,2),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((3,0,0),1),((2,0,3),2),((1,2,2),1),((2,0,2),1),((1,1,3),2),((0,4,0),1)]),
  [(0,(0,1,0),1),(1,(0,2,0),2),(1,(0,1,1),2),(1,(0,1,0),2),(2,(0,2,1),2),(2,(0,3,1),2),(2,(0,1,2),2),(0,(1,1,0),1),(1,(1,1,1),1),(1,(1,2,0),1),(1,(1,1,0),3),(1,(1,2,1),1),(1,(2,1,0),1),(1,(2,2,0),1),(1,(2,1,1),1),(2,(1,3,2),1),(2,(1,1,1),2),(2,(1,3,1),1),(2,(3,3,1),1),(2,(3,1,2),1),(2,(3,2,1),2),(2,(1,2,2),1),(2,(1,2,1),1),(2,(3,1,1),1),(2,(3,2,2),1),(2,(2,2,1),1),(2,(2,1,2),1),(2,(2,3,1),2),(2,(2,1,1),1),(2,(2,3,2),1),(3,(2,1,3),1),(3,(1,2,3),1),(3,(2,0,3),1),(3,(1,0,3),1),(3,(0,2,3),1),(3,(0,1,3),1),(0,(1,1,0),1),(1,(1,1,1),1),(1,(1,1,0),3),(1,(1,2,0),1),(1,(2,1,0),1),(1,(2,1,1),1),(1,(2,2,0),1),(1,(1,2,1),1),(2,(3,1,2),1),(2,(3,3,1),1),(2,(3,2,1),2),(2,(1,1,1),2),(2,(1,3,2),1),(2,(1,3,1),1),(2,(2,1,2),1),(2,(2,3,1),2),(2,(2,2,1),1),(2,(2,1,1),1),(2,(2,3,2),1),(2,(1,2,2),1),(2,(1,2,1),1),(2,(3,1,1),1),(2,(3,2,2),1),(3,(1,2,3),1),(3,(2,1,3),1),(3,(0,2,3),1),(3,(0,1,3),1),(3,(2,0,3),1),(3,(1,0,3),1)]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma sample5 : sample ({0,1} : Edge 3) {0,1} {0,2} {1,2} = c5 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c6 : Case := ⟨4,
  ([((4,0,0),1),((3,0,2),2),((2,2,0),1),((3,0,0),2),((2,0,2),4),((1,2,0),2),((2,0,0),1),((1,0,2),2),((0,2,0),1)],[((4,0,0),1),((3,0,1),4),((2,0,2),4),((2,1,0),2),((1,1,1),4),((0,2,0),1)],[((4,0,0),1),((3,0,2),1),((3,0,1),2),((2,1,1),2),((2,0,2),2),((1,2,0),1),((3,0,0),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((4,0,0),1),((3,0,1),2),((3,0,2),1),((2,1,1),2),((3,0,0),1),((2,0,1),2),((2,0,2),2),((1,1,1),2),((1,2,0),1),((1,0,2),1),((0,2,0),1)],[((4,0,0),1),((3,0,1),2),((3,0,2),1),((2,1,1),2),((3,0,0),1),((2,0,1),2),((2,0,2),2),((1,1,1),2),((1,2,0),1),((1,0,2),1),((0,2,0),1)],[((4,0,0),1),((3,0,2),1),((3,0,1),2),((2,1,1),2),((2,0,2),2),((1,2,0),1),((3,0,0),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((4,0,0),1),((3,0,3),2),((2,2,2),1),((3,0,1),2),((2,1,2),2),((2,0,4),2),((1,3,1),2),((2,0,2),1),((1,1,3),2),((0,4,0),1)]),
  [(0,(0,2,0),1),(1,(0,3,0),6),(1,(0,3,1),2),(2,(0,5,0),4),(2,(0,5,1),4),(2,(0,4,1),4),(2,(0,5,2),2),(0,(1,1,0),1),(1,(1,1,0),4),(1,(1,2,0),1),(1,(1,2,1),1),(1,(2,1,0),1),(1,(2,2,0),1),(1,(2,1,1),1),(2,(1,3,1),2),(2,(1,1,0),4),(2,(3,3,0),1),(2,(3,1,1),2),(2,(3,2,0),1),(2,(3,2,1),2),(2,(1,2,1),2),(2,(3,2,2),1),(2,(2,3,0),1),(2,(2,2,0),1),(2,(2,1,1),2),(2,(2,3,1),2),(2,(2,3,2),1),(3,(2,1,2),1),(3,(1,2,2),1),(3,(2,0,2),1),(3,(1,0,2),1),(3,(0,2,2),1),(3,(0,1,2),1),(0,(1,1,0),1),(1,(1,1,0),4),(1,(1,2,0),1),(1,(2,1,0),1),(1,(2,1,1),1),(1,(2,2,0),1),(1,(1,2,1),1),(2,(3,1,1),2),(2,(3,3,0),1),(2,(3,2,0),1),(2,(3,2,1),2),(2,(1,1,0),4),(2,(1,3,1),2),(2,(2,3,0),1),(2,(2,1,1),2),(2,(2,3,1),2),(2,(2,2,0),1),(2,(2,3,2),1),(2,(1,2,1),2),(2,(3,2,2),1),(3,(1,2,2),1),(3,(2,1,2),1),(3,(0,2,2),1),(3,(0,1,2),1),(3,(2,0,2),1),(3,(1,0,2),1)]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma sample6 : sample ({0,1} : Edge 4) {0,1} {0,2} {1,3} = c6 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c7 : Case := ⟨4,
  ([((4,0,0),1),((3,0,2),2),((2,2,0),1),((3,0,0),2),((2,0,2),4),((1,2,0),2),((2,0,0),1),((1,0,2),2),((0,2,0),1)],[((4,0,0),1),((3,0,1),2),((3,0,0),1),((2,0,1),2),((3,0,2),1),((2,1,1),2),((2,0,2),2),((1,1,1),2),((1,0,2),1),((1,2,0),1),((0,2,0),1)],[((4,0,0),1),((3,0,2),1),((3,0,1),2),((2,1,1),2),((2,0,2),2),((1,2,0),1),((3,0,0),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((4,0,0),1),((3,0,1),4),((2,1,0),2),((2,0,2),4),((1,1,1),4),((0,2,0),1)],[((4,0,0),1),((3,0,1),4),((2,1,0),2),((2,0,2),4),((1,1,1),4),((0,2,0),1)],[((4,0,0),1),((3,0,2),1),((3,0,1),2),((2,1,1),2),((2,0,2),2),((1,2,0),1),((3,0,0),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((4,0,0),1),((3,0,3),1),((3,0,2),2),((2,2,1),1),((2,1,3),1),((2,0,4),2),((1,3,1),1),((3,0,1),1),((2,0,3),1),((1,2,2),2),((2,1,1),1),((1,1,3),1),((0,4,0),1)]),
  [(0,(0,1,0),1),(1,(0,1,0),3),(1,(0,2,0),2),(1,(0,1,1),1),(2,(0,3,0),2),(2,(0,1,1),2),(2,(0,2,0),2),(2,(0,2,1),1),(2,(0,3,1),1),(0,(1,2,0),1),(1,(1,3,0),6),(1,(1,3,1),2),(1,(2,3,0),3),(1,(2,3,1),1),(2,(1,5,1),4),(2,(1,5,0),4),(2,(1,4,1),4),(2,(1,5,2),2),(2,(3,5,0),2),(2,(3,5,1),6),(2,(3,4,1),2),(2,(3,5,2),1),(2,(3,4,0),2),(2,(3,4,2),1),(2,(2,4,1),2),(2,(2,5,0),2),(2,(2,5,1),6),(2,(2,5,2),1),(2,(2,4,0),2),(2,(2,4,2),1),(3,(2,3,2),2),(3,(2,5,2),2),(3,(2,4,2),2),(3,(2,3,3),1),(3,(1,3,2),2),(3,(1,5,2),2),(3,(1,4,2),2),(3,(1,3,3),1),(3,(2,4,3),1),(3,(1,5,3),1),(3,(0,5,2),2),(3,(0,4,2),2),(3,(0,3,2),2),(3,(0,4,3),1),(3,(0,5,3),1),(0,(2,1,0),1),(1,(3,1,0),6),(1,(3,2,0),3),(1,(3,1,1),2),(1,(3,2,1),1),(2,(4,1,1),4),(2,(4,3,0),2),(2,(4,2,1),2),(2,(4,2,0),2),(2,(5,1,1),4),(2,(5,3,0),2),(2,(5,2,0),2),(2,(5,2,1),6),(2,(5,1,0),4),(2,(5,3,1),6),(2,(4,3,1),2),(2,(5,1,2),2),(2,(5,3,2),1),(2,(4,3,2),1),(2,(5,2,2),1),(2,(4,2,2),1),(3,(5,0,2),2),(3,(5,2,2),2),(3,(4,0,2),2),(3,(3,2,2),2),(3,(4,1,2),2),(3,(3,1,2),2),(3,(5,1,2),2),(3,(4,2,2),2),(3,(3,2,3),1),(3,(3,1,3),1),(3,(4,2,3),1),(3,(5,1,3),1),(3,(3,0,2),2),(3,(4,0,3),1),(3,(5,0,3),1)]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma sample7 : sample ({0,1} : Edge 4) {0,1} {0,2} {2,3} = c7 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c8 : Case := ⟨5,
  ([((5,0,0),1),((4,0,2),2),((3,2,0),1),((4,0,0),3),((3,0,2),6),((2,2,0),3),((3,0,0),3),((2,0,2),6),((1,2,0),3),((2,0,0),1),((1,0,2),2),((0,2,0),1)],[((5,0,0),1),((4,0,1),4),((4,0,0),1),((3,0,1),4),((3,1,0),2),((2,1,0),2),((3,0,2),4),((2,0,2),4),((2,1,1),4),((1,1,1),4),((1,2,0),1),((0,2,0),1)],[((5,0,0),1),((4,0,2),1),((4,0,1),2),((3,1,1),2),((3,0,2),3),((2,2,0),1),((4,0,0),2),((3,0,1),4),((2,1,1),4),((2,0,2),3),((1,2,0),2),((3,0,0),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((5,0,0),1),((4,0,1),4),((3,1,0),2),((4,0,0),1),((3,0,1),4),((2,1,0),2),((3,0,2),4),((2,1,1),4),((2,0,2),4),((1,1,1),4),((1,2,0),1),((0,2,0),1)],[((5,0,0),1),((4,0,1),4),((3,1,0),2),((4,0,0),1),((3,0,1),4),((2,1,0),2),((3,0,2),4),((2,1,1),4),((2,0,2),4),((1,1,1),4),((1,2,0),1),((0,2,0),1)],[((5,0,0),1),((4,0,2),1),((4,0,1),2),((3,1,1),2),((3,0,2),3),((2,2,0),1),((4,0,0),2),((3,0,1),4),((2,1,1),4),((2,0,2),3),((1,2,0),2),((3,0,0),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((5,0,0),1),((4,0,3),1),((4,0,2),1),((3,2,1),1),((4,0,1),3),((3,1,2),1),((3,0,3),3),((2,3,0),1),((3,0,4),2),((2,2,2),2),((3,0,2),2),((2,1,3),3),((2,0,4),2),((1,3,1),3),((3,1,0),1),((2,1,2),1),((2,1,1),1),((1,2,2),1),((1,1,3),1),((0,4,0),1)]),
  [(0,(0,2,0),1),(1,(0,3,0),7),(1,(0,3,1),1),(2,(0,4,0),4),(2,(0,5,0),8),(2,(0,5,1),4),(2,(0,4,1),2),(0,(1,2,0),1),(1,(1,3,0),7),(1,(1,3,1),1),(1,(2,3,0),3),(1,(2,3,1),1),(2,(1,4,0),4),(2,(1,5,1),4),(2,(1,5,0),8),(2,(1,4,1),2),(2,(3,4,0),4),(2,(3,5,0),4),(2,(3,5,1),6),(2,(3,4,1),1),(2,(3,4,2),1),(2,(2,4,0),4),(2,(2,5,0),4),(2,(2,5,1),6),(2,(2,4,1),1),(2,(2,4,2),1),(3,(2,5,1),4),(3,(2,4,1),2),(3,(2,3,2),2),(3,(1,5,1),2),(3,(1,4,1),4),(3,(1,3,2),2),(3,(2,3,1),2),(3,(2,4,2),2),(3,(1,3,1),2),(3,(1,5,2),2),(3,(0,5,1),2),(3,(0,3,1),4),(3,(0,4,2),2),(3,(0,4,1),2),(3,(0,5,2),2),(0,(2,1,0),1),(1,(3,1,0),7),(1,(3,2,0),3),(1,(3,1,1),1),(1,(3,2,1),1),(2,(4,1,0),4),(2,(4,3,0),4),(2,(4,2,0),4),(2,(5,1,1),4),(2,(5,3,0),4),(2,(5,2,0),4),(2,(5,2,1),6),(2,(5,1,0),8),(2,(5,3,1),6),(2,(4,3,1),1),(2,(4,1,1),2),(2,(4,3,2),1),(2,(4,2,1),1),(2,(4,2,2),1),(3,(5,1,1),2),(3,(5,0,1),2),(3,(5,2,1),4),(3,(4,2,1),2),(3,(4,0,1),2),(3,(3,2,2),2),(3,(4,1,1),4),(3,(3,1,2),2),(3,(3,2,1),2),(3,(3,1,1),2),(3,(4,2,2),2),(3,(5,1,2),2),(3,(3,0,1),4),(3,(4,0,2),2),(3,(5,0,2),2)]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma sample8 : sample ({0,1} : Edge 5) {0,1} {0,2} {3,4} = c8 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c9 : Case := ⟨4,
  ([((4,0,0),1),((3,0,2),2),((2,2,0),1),((3,0,0),2),((2,0,2),4),((1,2,0),2),((2,0,0),1),((1,0,2),2),((0,2,0),1)],[((4,0,0),1),((3,0,0),2),((2,0,0),1),((3,0,2),2),((2,0,2),4),((1,0,2),2),((2,2,0),1),((1,2,0),2),((0,2,0),1)],[((4,0,0),1),((3,0,1),4),((2,1,0),2),((2,0,2),4),((1,1,1),4),((0,2,0),1)],[((4,0,0),1),((3,0,1),4),((2,1,0),2),((2,0,2),4),((1,1,1),4),((0,2,0),1)],[((4,0,0),1),((3,0,1),4),((2,1,0),2),((2,0,2),4),((1,1,1),4),((0,2,0),1)],[((4,0,0),1),((3,0,1),4),((2,1,0),2),((2,0,2),4),((1,1,1),4),((0,2,0),1)],[((4,0,0),1),((3,0,2),4),((2,2,0),2),((2,0,4),4),((1,2,2),4),((0,4,0),1)]),
  [(0,(0,0,0),1),(1,(0,0,0),4),(2,(0,0,0),4),(0,(2,2,0),1),(1,(3,3,1),4),(1,(3,3,0),12),(2,(4,4,2),4),(2,(4,5,1),16),(2,(4,4,0),8),(2,(5,4,1),16),(2,(5,5,2),8),(2,(5,5,1),16),(2,(5,5,0),16),(3,(5,5,3),8),(3,(5,5,2),8),(3,(5,3,2),8),(3,(5,4,2),8),(3,(4,4,3),8),(3,(4,3,2),8),(3,(4,4,2),8),(3,(4,5,2),8),(3,(3,5,2),8),(3,(3,4,2),8),(3,(3,3,3),8),(3,(3,3,2),8),(4,(0,0,4),8),(4,(1,1,4),8),(4,(2,2,4),8),(0,(2,2,0),1),(1,(3,3,1),4),(1,(3,3,0),12),(2,(4,4,2),4),(2,(4,5,1),16),(2,(4,4,0),8),(2,(5,4,1),16),(2,(5,5,2),8),(2,(5,5,1),16),(2,(5,5,0),16),(3,(5,5,3),8),(3,(5,5,2),8),(3,(5,3,2),8),(3,(5,4,2),8),(3,(4,4,3),8),(3,(4,3,2),8),(3,(4,4,2),8),(3,(4,5,2),8),(3,(3,5,2),8),(3,(3,4,2),8),(3,(3,3,3),8),(3,(3,3,2),8),(4,(0,0,4),8),(4,(1,1,4),8),(4,(2,2,4),8)]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma sample9 : sample ({0,1} : Edge 4) {0,1} {2,3} {2,3} = c9 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c10 : Case := ⟨5,
  ([((5,0,0),1),((4,0,2),2),((3,2,0),1),((4,0,0),3),((3,0,2),6),((2,2,0),3),((3,0,0),3),((2,0,2),6),((1,2,0),3),((2,0,0),1),((1,0,2),2),((0,2,0),1)],[((5,0,0),1),((4,0,0),2),((3,0,0),1),((4,0,2),1),((3,0,2),3),((2,0,2),3),((4,0,1),2),((3,0,1),4),((2,0,1),2),((3,1,1),2),((2,1,1),4),((1,1,1),2),((1,0,2),1),((2,2,0),1),((1,2,0),2),((0,2,0),1)],[((5,0,0),1),((4,0,1),4),((3,1,0),2),((3,0,2),4),((2,1,1),4),((1,2,0),1),((4,0,0),1),((3,0,1),4),((2,1,0),2),((2,0,2),4),((1,1,1),4),((0,2,0),1)],[((5,0,0),1),((4,0,1),4),((3,1,0),2),((3,0,2),4),((2,1,1),4),((4,0,0),1),((3,0,1),4),((2,1,0),2),((2,0,2),4),((1,1,1),4),((1,2,0),1),((0,2,0),1)],[((5,0,0),1),((4,0,1),4),((3,1,0),2),((3,0,2),4),((2,1,1),4),((4,0,0),1),((3,0,1),4),((2,1,0),2),((2,0,2),4),((1,1,1),4),((1,2,0),1),((0,2,0),1)],[((5,0,0),1),((4,0,1),4),((3,1,0),2),((3,0,2),4),((2,1,1),4),((1,2,0),1),((4,0,0),1),((3,0,1),4),((2,1,0),2),((2,0,2),4),((1,1,1),4),((0,2,0),1)],[((5,0,0),1),((4,0,2),3),((3,2,0),1),((3,0,4),2),((2,2,2),1),((4,0,1),2),((3,0,3),4),((2,2,1),2),((3,1,1),2),((2,1,3),4),((1,3,1),2),((3,0,2),1),((2,0,4),2),((1,2,2),3),((2,2,0),1),((0,4,0),1)]),
  [(0,(0,1,0),1),(1,(0,1,0),4),(1,(0,2,0),2),(2,(0,1,0),4),(2,(0,3,0),4),(2,(0,2,0),4),(0,(2,2,0),1),(1,(3,3,0),13),(1,(3,3,1),3),(2,(4,4,1),2),(2,(4,5,0),8),(2,(4,5,1),12),(2,(4,4,0),8),(2,(5,4,0),8),(2,(5,5,1),16),(2,(5,5,0),24),(2,(5,4,1),12),(2,(5,5,2),4),(2,(4,4,2),2),(3,(5,5,2),10),(3,(5,5,1),4),(3,(5,3,1),10),(3,(5,4,1),10),(3,(5,4,2),4),(3,(4,4,2),10),(3,(4,3,1),10),(3,(4,4,1),4),(3,(4,5,1),10),(3,(4,5,2),4),(3,(3,5,1),10),(3,(3,4,1),10),(3,(3,3,2),10),(3,(5,3,2),4),(3,(4,3,2),4),(3,(3,5,2),4),(3,(3,4,2),4),(3,(3,3,3),2),(3,(3,3,1),4),(3,(4,4,3),2),(3,(5,5,3),2),(4,(0,0,3),8),(4,(1,1,3),8),(4,(2,2,3),8),(0,(2,2,0),1),(1,(3,3,0),13),(1,(3,3,1),3),(2,(4,4,1),2),(2,(4,5,0),8),(2,(4,5,1),12),(2,(4,4,0),8),(2,(5,4,0),8),(2,(5,5,1),16),(2,(5,5,0),24),(2,(5,4,1),12),(2,(5,5,2),4),(2,(4,4,2),2),(3,(5,5,2),10),(3,(5,5,1),4),(3,(5,3,1),10),(3,(5,4,1),10),(3,(5,4,2),4),(3,(4,4,2),10),(3,(4,3,1),10),(3,(4,4,1),4),(3,(4,5,1),10),(3,(4,5,2),4),(3,(3,5,1),10),(3,(3,4,1),10),(3,(3,3,2),10),(3,(5,3,2),4),(3,(4,3,2),4),(3,(3,5,2),4),(3,(3,4,2),4),(3,(3,3,3),2),(3,(3,3,1),4),(3,(4,4,3),2),(3,(5,5,3),2),(4,(0,0,3),8),(4,(1,1,3),8),(4,(2,2,3),8)]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma sample10 : sample ({0,1} : Edge 5) {0,1} {2,3} {2,4} = c10 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c11w0 : StatData := [((6,0,0),1),((5,0,2),2),((4,2,0),1),((5,0,0),4),((4,0,2),8),((3,2,0),4),((4,0,0),6),((3,0,2),12),((2,2,0),6),((3,0,0),4),((2,0,2),8),((1,2,0),4),((2,0,0),1),((1,0,2),2),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c11w1 : StatData := [((6,0,0),1),((5,0,0),2),((4,0,0),1),((5,0,1),4),((4,0,1),8),((3,0,1),4),((4,1,0),2),((3,1,0),4),((2,1,0),2),((4,0,2),4),((3,0,2),8),((2,0,2),4),((3,1,1),4),((2,1,1),8),((1,1,1),4),((2,2,0),1),((1,2,0),2),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c11w2 : StatData := [((6,0,0),1),((5,0,1),4),((4,1,0),2),((4,0,2),4),((3,1,1),4),((2,2,0),1),((5,0,0),2),((4,0,1),8),((3,1,0),4),((3,0,2),8),((2,1,1),8),((1,2,0),2),((4,0,0),1),((3,0,1),4),((2,1,0),2),((2,0,2),4),((1,1,1),4),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c11w3 : StatData := [((6,0,0),1),((5,0,1),4),((4,1,0),2),((5,0,0),2),((4,0,1),8),((3,1,0),4),((4,0,0),1),((3,0,1),4),((2,1,0),2),((4,0,2),4),((3,1,1),4),((3,0,2),8),((2,1,1),8),((2,0,2),4),((1,1,1),4),((2,2,0),1),((1,2,0),2),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c11w6 : StatData := [((6,0,0),1),((5,0,2),2),((4,2,0),1),((5,0,1),4),((4,0,3),8),((3,2,1),4),((4,1,0),2),((3,1,2),4),((2,3,0),2),((4,0,2),4),((3,0,4),8),((2,2,2),4),((3,1,1),4),((2,1,3),8),((1,3,1),4),((2,2,0),1),((1,2,2),2),((0,4,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c11s0 : MarkData := [(0,(0,2,0),1),(1,(0,3,0),8),(2,(0,4,0),8),(2,(0,5,0),16)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c11s1 : MarkData := [(0,(2,2,0),1),(1,(3,3,0),14),(1,(3,3,1),2),(2,(4,4,0),12),(2,(4,5,0),16),(2,(5,4,0),16),(2,(5,5,1),16),(2,(5,5,0),32),(2,(5,4,1),8),(2,(4,5,1),8),(2,(4,4,2),2),(3,(5,5,1),8),(3,(5,5,0),8),(3,(5,4,0),8),(3,(5,3,1),16),(3,(5,3,0),8),(3,(5,4,1),16),(3,(4,5,0),8),(3,(4,4,1),8),(3,(4,3,1),16),(3,(4,4,0),8),(3,(4,3,0),8),(3,(4,5,1),16),(3,(3,5,1),16),(3,(3,4,1),16),(3,(3,3,2),8),(3,(3,5,0),8),(3,(3,4,0),8),(3,(3,3,1),8),(3,(3,3,0),8),(3,(4,4,2),8),(3,(5,5,2),8),(4,(0,0,2),16),(4,(1,1,2),16),(4,(2,2,2),16)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c11s2 : MarkData := [(0,(2,2,0),1),(1,(3,3,0),14),(1,(3,3,1),2),(2,(4,4,0),12),(2,(4,5,0),16),(2,(5,4,0),16),(2,(5,5,1),16),(2,(5,5,0),32),(2,(5,4,1),8),(2,(4,5,1),8),(2,(4,4,2),2),(3,(5,5,1),8),(3,(5,5,0),8),(3,(5,4,0),8),(3,(5,3,1),16),(3,(5,3,0),8),(3,(5,4,1),16),(3,(4,5,0),8),(3,(4,4,1),8),(3,(4,3,1),16),(3,(4,4,0),8),(3,(4,3,0),8),(3,(4,5,1),16),(3,(3,5,1),16),(3,(3,4,1),16),(3,(3,3,2),8),(3,(3,5,0),8),(3,(3,4,0),8),(3,(3,3,1),8),(3,(3,3,0),8),(3,(4,4,2),8),(3,(5,5,2),8),(4,(0,0,2),16),(4,(1,1,2),16),(4,(2,2,2),16)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c11 : Case := ⟨6,(c11w0,c11w1,c11w2,c11w3,c11w3,c11w2,c11w6),c11s0++c11s1++c11s2⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c11w0_eq : stats ([{0,1},{0,1}] : Graph 6) = c11w0 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c11w1_eq : stats ([{2,3},{4,5}] : Graph 6) = c11w1 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c11w2_eq : stats ([{0,1},{2,3}] : Graph 6) = c11w2 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c11w3_eq : stats ([{0,1},{4,5}] : Graph 6) = c11w3 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c11w6_eq : stats ([{0,1},{0,1},{2,3},{4,5}] : Graph 6) = c11w6 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c11s0_eq : oneMarks ({0,1} : Edge 6) {0,1} {2,3} {4,5} = c11s0 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c11s1_eq : oneMarks ({0,1} : Edge 6) {2,3} {0,1} {4,5} = c11s1 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c11s2_eq : oneMarks ({0,1} : Edge 6) {4,5} {0,1} {2,3} = c11s2 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma sample11 : sample ({0,1} : Edge 6) {0,1} {2,3} {4,5} = c11 := by
  unfold sample catalog collect
  rw [c11w0_eq,c11w1_eq,c11w2_eq,c11w3_eq,c11w6_eq,c11s0_eq,c11s1_eq,c11s2_eq]
  rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c12 : Case := ⟨5,
  ([((5,0,0),1),((4,0,2),1),((4,0,1),2),((3,1,1),2),((3,0,2),3),((2,2,0),1),((4,0,0),2),((3,0,1),4),((2,1,1),4),((2,0,2),3),((1,2,0),2),((3,0,0),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((5,0,0),1),((4,0,2),1),((4,0,0),2),((3,0,2),3),((3,0,0),1),((2,0,2),3),((4,0,1),2),((3,1,1),2),((3,0,1),4),((2,1,1),4),((2,0,1),2),((1,1,1),2),((2,2,0),1),((1,2,0),2),((1,0,2),1),((0,2,0),1)],[((5,0,0),1),((4,0,2),1),((4,0,1),2),((3,1,1),2),((4,0,0),2),((3,0,2),3),((3,0,1),4),((2,1,1),4),((2,2,0),1),((2,0,2),3),((1,2,0),2),((3,0,0),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((5,0,0),1),((4,0,2),1),((4,0,0),2),((3,0,2),3),((4,0,1),2),((3,1,1),2),((3,0,1),4),((2,1,1),4),((3,0,0),1),((2,0,2),3),((2,0,1),2),((1,1,1),2),((2,2,0),1),((1,2,0),2),((1,0,2),1),((0,2,0),1)],[((5,0,0),1),((4,0,2),1),((4,0,1),2),((3,1,1),2),((4,0,0),2),((3,0,2),3),((3,0,1),4),((2,1,1),4),((3,0,0),1),((2,0,2),3),((2,0,1),2),((1,1,1),2),((2,2,0),1),((1,2,0),2),((1,0,2),1),((0,2,0),1)],[((5,0,0),1),((4,0,2),1),((4,0,0),2),((3,0,2),3),((4,0,1),2),((3,1,1),2),((3,0,1),4),((2,1,1),4),((2,2,0),1),((2,0,2),3),((1,2,0),2),((3,0,0),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((5,0,0),1),((4,0,4),1),((4,0,1),4),((3,1,3),4),((3,0,2),6),((2,2,2),6),((2,0,3),4),((1,3,1),4),((1,0,4),1),((0,4,0),1)]),
  [(0,(1,1,0),1),(1,(1,1,0),4),(1,(1,2,0),2),(1,(2,1,0),2),(1,(2,2,1),1),(2,(1,1,0),4),(2,(1,3,0),4),(2,(1,2,0),4),(2,(3,1,0),4),(2,(3,3,1),4),(2,(2,1,0),4),(2,(2,2,1),4),(3,(2,2,1),4),(3,(1,1,1),4),(3,(0,0,1),4),(0,(1,1,0),1),(1,(1,1,0),4),(1,(1,2,0),2),(1,(2,1,0),2),(1,(2,2,1),1),(2,(1,1,0),4),(2,(1,3,0),4),(2,(1,2,0),4),(2,(3,1,0),4),(2,(3,3,1),4),(2,(2,1,0),4),(2,(2,2,1),4),(3,(2,2,1),4),(3,(1,1,1),4),(3,(0,0,1),4),(0,(1,1,0),1),(1,(1,1,0),4),(1,(1,2,0),2),(1,(2,1,0),2),(1,(2,2,1),1),(2,(1,1,0),4),(2,(1,3,0),4),(2,(1,2,0),4),(2,(3,1,0),4),(2,(3,3,1),4),(2,(2,1,0),4),(2,(2,2,1),4),(3,(2,2,1),4),(3,(1,1,1),4),(3,(0,0,1),4)]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma sample12 : sample ({0,1} : Edge 5) {0,2} {0,3} {0,4} = c12 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c13 : Case := ⟨4,
  ([((4,0,0),1),((3,0,2),1),((3,0,1),2),((2,1,1),2),((2,0,2),2),((1,2,0),1),((3,0,0),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((4,0,0),1),((3,0,1),4),((2,0,2),4),((2,1,0),2),((1,1,1),4),((0,2,0),1)],[((4,0,0),1),((3,0,2),1),((3,0,1),2),((2,1,1),2),((3,0,0),1),((2,0,2),2),((2,0,1),2),((1,1,1),2),((1,2,0),1),((1,0,2),1),((0,2,0),1)],[((4,0,0),1),((3,0,1),2),((2,0,2),2),((3,0,2),1),((2,1,1),2),((1,2,0),1),((3,0,0),1),((2,0,1),2),((1,0,2),1),((1,1,1),2),((0,2,0),1)],[((4,0,0),1),((3,0,1),2),((3,0,2),1),((2,1,1),2),((2,0,2),2),((1,2,0),1),((3,0,0),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((4,0,0),1),((3,0,2),1),((3,0,0),1),((2,0,2),2),((3,0,1),2),((2,1,1),2),((2,0,1),2),((1,1,1),2),((1,2,0),1),((1,0,2),1),((0,2,0),1)],[((4,0,0),1),((3,0,3),1),((3,0,2),2),((2,1,3),2),((2,1,2),2),((1,3,1),1),((3,0,1),1),((2,0,3),2),((1,2,2),2),((1,1,3),1),((0,4,0),1)]),
  [(0,(1,2,0),1),(1,(1,3,0),6),(1,(1,3,1),2),(1,(2,3,0),3),(1,(2,3,1),1),(2,(1,5,1),8),(2,(1,4,0),4),(2,(1,4,2),2),(2,(3,5,0),4),(2,(3,4,1),4),(2,(3,5,1),4),(2,(3,5,2),2),(2,(2,5,1),4),(2,(2,5,0),4),(2,(2,4,1),4),(2,(2,5,2),2),(3,(2,4,2),2),(3,(2,3,2),2),(3,(2,5,2),2),(3,(2,5,3),2),(3,(1,5,2),2),(3,(1,4,2),2),(3,(1,3,2),2),(3,(1,4,3),2),(3,(0,3,2),2),(3,(0,5,2),2),(3,(0,4,2),2),(3,(0,3,3),2),(0,(1,1,0),1),(1,(1,2,0),2),(1,(1,1,0),3),(1,(1,1,1),1),(1,(2,2,0),1),(1,(2,1,0),1),(1,(2,1,1),1),(2,(1,2,1),1),(2,(1,2,0),2),(2,(1,3,0),2),(2,(1,1,1),2),(2,(3,2,0),1),(2,(3,2,1),2),(2,(3,3,0),1),(2,(3,1,1),1),(2,(1,3,1),1),(2,(3,3,1),1),(2,(3,1,2),1),(2,(2,2,0),1),(2,(2,3,0),1),(2,(2,3,1),2),(2,(2,1,1),1),(2,(2,2,1),1),(2,(2,1,2),1),(3,(2,0,2),1),(3,(1,0,2),1),(3,(2,1,2),1),(3,(1,2,2),1),(3,(0,1,2),1),(3,(0,2,2),1),(0,(1,1,0),1),(1,(1,1,0),3),(1,(1,1,1),1),(1,(1,2,0),1),(1,(2,1,0),2),(1,(2,2,0),1),(1,(1,2,1),1),(2,(3,3,0),1),(2,(3,1,1),1),(2,(3,3,1),1),(2,(3,2,0),1),(2,(1,3,1),1),(2,(1,1,1),2),(2,(1,3,2),1),(2,(2,1,1),1),(2,(2,3,0),1),(2,(2,2,0),1),(2,(2,2,1),1),(2,(2,1,0),2),(2,(2,3,1),2),(2,(1,2,1),1),(2,(1,2,2),1),(2,(3,1,0),2),(2,(3,2,1),2),(3,(1,2,2),1),(3,(2,1,2),1),(3,(0,2,2),1),(3,(0,1,2),1),(3,(2,0,2),1),(3,(1,0,2),1)]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma sample13 : sample ({0,1} : Edge 4) {0,2} {0,3} {1,2} = c13 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c14 : Case := ⟨5,
  ([((5,0,0),1),((4,0,2),1),((4,0,1),2),((3,1,1),2),((3,0,2),3),((2,2,0),1),((4,0,0),2),((3,0,1),4),((2,1,1),4),((2,0,2),3),((1,2,0),2),((3,0,0),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((5,0,0),1),((4,0,1),4),((3,0,2),4),((4,0,0),1),((3,0,1),4),((2,0,2),4),((3,1,0),2),((2,1,1),4),((2,1,0),2),((1,1,1),4),((1,2,0),1),((0,2,0),1)],[((5,0,0),1),((4,0,2),1),((4,0,1),2),((3,1,1),2),((4,0,0),2),((3,0,2),3),((3,0,1),4),((2,1,1),4),((2,2,0),1),((2,0,2),3),((1,2,0),2),((3,0,0),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((5,0,0),1),((4,0,1),4),((3,0,2),4),((3,1,0),2),((2,1,1),4),((4,0,0),1),((3,0,1),4),((2,0,2),4),((2,1,0),2),((1,1,1),4),((1,2,0),1),((0,2,0),1)],[((5,0,0),1),((4,0,1),2),((4,0,2),1),((3,1,1),2),((4,0,0),2),((3,0,1),4),((3,0,2),3),((2,1,1),4),((3,0,0),1),((2,0,1),2),((2,0,2),3),((1,1,1),2),((2,2,0),1),((1,2,0),2),((1,0,2),1),((0,2,0),1)],[((5,0,0),1),((4,0,2),1),((4,0,0),2),((3,0,2),3),((4,0,1),2),((3,1,1),2),((3,0,1),4),((2,1,1),4),((2,2,0),1),((2,0,2),3),((1,2,0),2),((3,0,0),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((5,0,0),1),((4,0,3),1),((4,0,2),1),((3,1,3),1),((4,0,1),3),((3,1,2),2),((3,0,3),2),((2,2,2),3),((3,0,2),3),((2,2,1),1),((2,0,4),1),((1,3,1),3),((3,0,4),1),((3,1,1),1),((2,1,3),2),((2,1,2),2),((2,0,3),1),((1,2,2),1),((1,1,3),1),((0,4,0),1)]),
  [(0,(1,2,0),1),(1,(1,3,0),7),(1,(1,3,1),1),(1,(2,3,0),3),(1,(2,3,1),1),(2,(1,5,0),8),(2,(1,4,1),2),(2,(1,5,1),4),(2,(1,4,0),4),(2,(3,5,0),6),(2,(3,4,0),2),(2,(3,5,1),4),(2,(3,4,1),3),(2,(3,5,2),1),(2,(2,5,0),6),(2,(2,4,0),2),(2,(2,5,1),4),(2,(2,4,1),3),(2,(2,5,2),1),(3,(2,3,1),3),(3,(2,5,1),2),(3,(2,5,2),2),(3,(2,4,1),3),(3,(2,4,2),1),(3,(1,4,1),2),(3,(1,3,1),3),(3,(1,4,2),2),(3,(1,5,1),3),(3,(1,5,2),1),(3,(2,3,2),1),(3,(1,3,2),1),(3,(0,4,1),3),(3,(0,3,1),2),(3,(0,3,2),2),(3,(0,5,1),3),(3,(0,5,2),1),(3,(0,4,2),1),(0,(1,2,0),1),(1,(1,3,0),7),(1,(1,3,1),1),(1,(2,3,0),3),(1,(2,3,1),1),(2,(1,5,0),8),(2,(1,4,1),2),(2,(1,5,1),4),(2,(1,4,0),4),(2,(3,5,0),6),(2,(3,4,0),2),(2,(3,5,1),4),(2,(3,4,1),3),(2,(3,5,2),1),(2,(2,5,0),6),(2,(2,4,0),2),(2,(2,5,1),4),(2,(2,4,1),3),(2,(2,5,2),1),(3,(2,3,1),3),(3,(2,5,1),2),(3,(2,5,2),2),(3,(2,4,1),3),(3,(2,4,2),1),(3,(1,4,1),2),(3,(1,3,1),3),(3,(1,4,2),2),(3,(1,5,1),3),(3,(1,5,2),1),(3,(2,3,2),1),(3,(1,3,2),1),(3,(0,4,1),3),(3,(0,3,1),2),(3,(0,3,2),2),(3,(0,5,1),3),(3,(0,5,2),1),(3,(0,4,2),1),(0,(1,1,0),1),(1,(1,1,0),4),(1,(1,2,0),1),(1,(2,1,0),2),(1,(2,2,0),1),(1,(1,2,1),1),(2,(3,1,0),4),(2,(3,3,0),2),(2,(3,2,0),2),(2,(1,1,0),4),(2,(1,3,1),2),(2,(2,1,0),4),(2,(2,3,0),2),(2,(2,2,0),2),(2,(2,3,1),2),(2,(1,2,1),2),(2,(3,2,1),2),(3,(1,2,1),2),(3,(2,1,1),2),(3,(0,2,1),2),(3,(0,1,1),2),(3,(2,0,1),2),(3,(1,0,1),2)]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma sample14 : sample ({0,1} : Edge 5) {0,2} {0,3} {1,4} = c14 := by decide +kernel

end MOthree.Mark
end

noncomputable section
namespace MOthree.Mark

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c15w0 : StatData := [((6,0,0),1),((5,0,2),1),((5,0,1),2),((4,1,1),2),((4,0,2),4),((3,2,0),1),((5,0,0),3),((4,0,1),6),((3,1,1),6),((3,0,2),6),((2,2,0),3),((4,0,0),3),((3,0,1),6),((2,1,1),6),((2,0,2),4),((1,2,0),3),((3,0,0),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c15w1 : StatData := [((6,0,0),1),((5,0,1),4),((5,0,0),2),((4,0,1),8),((4,0,0),1),((3,0,1),4),((4,1,0),2),((3,1,0),4),((2,1,0),2),((4,0,2),4),((3,0,2),8),((2,0,2),4),((3,1,1),4),((2,1,1),8),((1,1,1),4),((2,2,0),1),((1,2,0),2),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c15w2 : StatData := [((6,0,0),1),((5,0,2),1),((5,0,1),2),((4,1,1),2),((5,0,0),3),((4,0,2),4),((4,0,1),6),((3,1,1),6),((3,2,0),1),((3,0,2),6),((2,2,0),3),((4,0,0),3),((3,0,1),6),((2,1,1),6),((2,0,2),4),((1,2,0),3),((3,0,0),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c15w3 : StatData := [((6,0,0),1),((5,0,1),4),((5,0,0),2),((4,0,1),8),((4,1,0),2),((3,1,0),4),((4,0,0),1),((3,0,1),4),((2,1,0),2),((4,0,2),4),((3,0,2),8),((3,1,1),4),((2,1,1),8),((2,0,2),4),((1,1,1),4),((2,2,0),1),((1,2,0),2),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c15w4 : StatData := [((6,0,0),1),((5,0,1),4),((4,1,0),2),((5,0,0),2),((4,0,1),8),((3,1,0),4),((4,0,0),1),((3,0,1),4),((2,1,0),2),((4,0,2),4),((3,1,1),4),((3,0,2),8),((2,1,1),8),((2,0,2),4),((1,1,1),4),((2,2,0),1),((1,2,0),2),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c15w5 : StatData := [((6,0,0),1),((5,0,2),1),((5,0,0),3),((4,0,2),4),((5,0,1),2),((4,1,1),2),((4,0,1),6),((3,1,1),6),((3,2,0),1),((3,0,2),6),((2,2,0),3),((4,0,0),3),((3,0,1),6),((2,1,1),6),((2,0,2),4),((1,2,0),3),((3,0,0),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c15w6 : StatData := [((6,0,0),1),((5,0,3),1),((5,0,1),5),((4,1,2),3),((4,0,2),9),((3,2,1),3),((3,0,3),7),((2,3,0),1),((4,0,4),2),((3,1,3),7),((2,2,2),9),((2,0,4),2),((1,3,1),5),((4,1,0),1),((3,1,1),3),((2,1,2),3),((1,1,3),1),((0,4,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c15s0 : MarkData := [(0,(1,2,0),1),(1,(1,3,0),8),(1,(2,3,0),3),(1,(2,3,1),1),(2,(1,4,0),8),(2,(1,5,0),16),(2,(3,4,0),4),(2,(3,5,0),8),(2,(3,5,1),4),(2,(3,4,1),2),(2,(2,4,0),4),(2,(2,5,0),8),(2,(2,5,1),4),(2,(2,4,1),2),(3,(2,5,0),4),(3,(2,5,1),4),(3,(2,4,0),4),(3,(2,3,1),4),(3,(2,3,0),4),(3,(2,4,1),4),(3,(1,5,0),4),(3,(1,4,0),4),(3,(1,4,1),4),(3,(1,3,1),4),(3,(1,3,0),4),(3,(1,5,1),4),(3,(0,5,0),4),(3,(0,4,0),4),(3,(0,3,0),4),(3,(0,3,1),4),(3,(0,4,1),4),(3,(0,5,1),4)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c15s1 : MarkData := [(0,(1,2,0),1),(1,(1,3,0),8),(1,(2,3,0),3),(1,(2,3,1),1),(2,(1,4,0),8),(2,(1,5,0),16),(2,(3,4,0),4),(2,(3,5,0),8),(2,(3,5,1),4),(2,(3,4,1),2),(2,(2,4,0),4),(2,(2,5,0),8),(2,(2,5,1),4),(2,(2,4,1),2),(3,(2,5,0),4),(3,(2,5,1),4),(3,(2,4,0),4),(3,(2,3,1),4),(3,(2,3,0),4),(3,(2,4,1),4),(3,(1,5,0),4),(3,(1,4,0),4),(3,(1,4,1),4),(3,(1,3,1),4),(3,(1,3,0),4),(3,(1,5,1),4),(3,(0,5,0),4),(3,(0,4,0),4),(3,(0,3,0),4),(3,(0,3,1),4),(3,(0,4,1),4),(3,(0,5,1),4)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c15s2 : MarkData := [(0,(2,1,0),1),(1,(3,1,0),8),(1,(3,2,0),3),(1,(3,2,1),1),(2,(4,1,0),8),(2,(4,3,0),4),(2,(4,2,0),4),(2,(5,1,0),16),(2,(5,3,0),8),(2,(5,2,0),8),(2,(5,3,1),4),(2,(4,3,1),2),(2,(5,2,1),4),(2,(4,2,1),2),(3,(5,2,0),4),(3,(5,1,0),4),(3,(5,0,0),4),(3,(5,2,1),4),(3,(4,2,0),4),(3,(4,1,0),4),(3,(4,0,0),4),(3,(3,2,1),4),(3,(4,1,1),4),(3,(3,1,1),4),(3,(3,2,0),4),(3,(3,1,0),4),(3,(3,0,0),4),(3,(4,2,1),4),(3,(5,1,1),4),(3,(3,0,1),4),(3,(4,0,1),4),(3,(5,0,1),4)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c15 : Case := ⟨6,(c15w0,c15w1,c15w2,c15w3,c15w4,c15w5,c15w6),c15s0++c15s1++c15s2⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c15w0_eq : stats ([{0,1},{0,2}] : Graph 6) = c15w0 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c15w1_eq : stats ([{0,3},{4,5}] : Graph 6) = c15w1 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c15w2_eq : stats ([{0,1},{0,3}] : Graph 6) = c15w2 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c15w3_eq : stats ([{0,2},{4,5}] : Graph 6) = c15w3 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c15w4_eq : stats ([{0,1},{4,5}] : Graph 6) = c15w4 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c15w5_eq : stats ([{0,2},{0,3}] : Graph 6) = c15w5 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c15w6_eq : stats ([{0,1},{0,2},{0,3},{4,5}] : Graph 6) = c15w6 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c15s0_eq : oneMarks ({0,1} : Edge 6) {0,2} {0,3} {4,5} = c15s0 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c15s1_eq : oneMarks ({0,1} : Edge 6) {0,3} {0,2} {4,5} = c15s1 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c15s2_eq : oneMarks ({0,1} : Edge 6) {4,5} {0,2} {0,3} = c15s2 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma sample15 : sample ({0,1} : Edge 6) {0,2} {0,3} {4,5} = c15 := by
  unfold sample catalog collect
  rw [c15w0_eq,c15w1_eq,c15w2_eq,c15w3_eq,c15w4_eq,c15w5_eq,c15w6_eq,c15s0_eq,c15s1_eq,c15s2_eq]
  rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c16 : Case := ⟨5,
  ([((5,0,0),1),((4,0,2),1),((4,0,1),2),((3,1,1),2),((3,0,2),3),((2,2,0),1),((4,0,0),2),((3,0,1),4),((2,1,1),4),((2,0,2),3),((1,2,0),2),((3,0,0),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((5,0,0),1),((4,0,0),1),((4,0,1),4),((3,0,1),4),((3,1,0),2),((2,1,0),2),((3,0,2),4),((2,0,2),4),((2,1,1),4),((1,1,1),4),((1,2,0),1),((0,2,0),1)],[((5,0,0),1),((4,0,1),2),((4,0,2),1),((3,1,1),2),((3,0,2),3),((2,2,0),1),((4,0,0),2),((3,0,1),4),((2,1,1),4),((2,0,2),3),((1,2,0),2),((3,0,0),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((5,0,0),1),((4,0,1),4),((4,0,0),1),((3,0,1),4),((3,1,0),2),((2,1,0),2),((3,0,2),4),((2,0,2),4),((2,1,1),4),((1,1,1),4),((1,2,0),1),((0,2,0),1)],[((5,0,0),1),((4,0,1),4),((3,1,0),2),((4,0,0),1),((3,0,1),4),((2,1,0),2),((3,0,2),4),((2,1,1),4),((2,0,2),4),((1,1,1),4),((1,2,0),1),((0,2,0),1)],[((5,0,0),1),((4,0,1),2),((3,0,2),3),((4,0,2),1),((3,1,1),2),((2,2,0),1),((4,0,0),2),((3,0,1),4),((2,0,2),3),((2,1,1),4),((1,2,0),2),((3,0,0),1),((2,0,1),2),((1,0,2),1),((1,1,1),2),((0,2,0),1)],[((5,0,0),1),((4,0,2),3),((3,1,2),3),((2,3,0),1),((4,0,1),2),((3,0,3),6),((2,1,3),6),((1,3,1),2),((3,1,0),1),((2,1,2),3),((1,2,2),3),((0,4,0),1)]),
  [(0,(1,2,0),1),(1,(1,3,0),6),(1,(1,3,1),2),(1,(2,3,0),4),(2,(1,4,0),4),(2,(1,5,1),8),(2,(1,4,2),2),(2,(3,4,0),4),(2,(3,5,0),8),(2,(3,5,1),4),(2,(3,4,1),2),(2,(2,4,0),4),(2,(2,5,1),4),(2,(2,5,0),8),(2,(2,4,1),2),(3,(2,4,1),4),(3,(2,3,1),4),(3,(2,5,2),4),(3,(1,5,1),4),(3,(1,3,1),4),(3,(1,4,2),4),(3,(0,5,1),4),(3,(0,4,1),4),(3,(0,3,2),4),(0,(1,2,0),1),(1,(1,3,0),6),(1,(1,3,1),2),(1,(2,3,0),4),(2,(3,4,0),4),(2,(3,5,0),8),(2,(3,5,1),4),(2,(3,4,1),2),(2,(1,4,0),4),(2,(1,5,1),8),(2,(1,4,2),2),(2,(2,4,0),4),(2,(2,5,1),4),(2,(2,5,0),8),(2,(2,4,1),2),(3,(1,5,1),4),(3,(1,3,1),4),(3,(1,4,2),4),(3,(2,4,1),4),(3,(2,3,1),4),(3,(2,5,2),4),(3,(0,5,1),4),(3,(0,4,1),4),(3,(0,3,2),4),(0,(2,1,0),1),(1,(3,2,0),4),(1,(3,1,0),6),(1,(3,1,1),2),(2,(4,2,0),4),(2,(4,3,0),4),(2,(4,1,0),4),(2,(5,2,1),4),(2,(5,2,0),8),(2,(5,3,0),8),(2,(5,1,1),8),(2,(5,3,1),4),(2,(4,2,1),2),(2,(4,3,1),2),(2,(4,1,2),2),(3,(5,0,1),4),(3,(5,1,1),4),(3,(4,0,1),4),(3,(4,2,1),4),(3,(3,0,2),4),(3,(3,1,1),4),(3,(3,2,1),4),(3,(4,1,2),4),(3,(5,2,2),4)]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma sample16 : sample ({0,1} : Edge 5) {0,2} {1,2} {3,4} = c16 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c17 : Case := ⟨4,
  ([((4,0,0),1),((3,0,2),1),((3,0,1),2),((2,1,1),2),((2,0,2),2),((1,2,0),1),((3,0,0),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((4,0,0),1),((3,0,0),1),((3,0,1),2),((2,0,1),2),((2,0,2),2),((1,0,2),1),((3,0,2),1),((2,1,1),2),((1,1,1),2),((1,2,0),1),((0,2,0),1)],[((4,0,0),1),((3,0,1),2),((3,0,2),1),((2,1,1),2),((3,0,0),1),((2,0,1),2),((2,0,2),2),((1,1,1),2),((1,2,0),1),((1,0,2),1),((0,2,0),1)],[((4,0,0),1),((3,0,1),2),((3,0,0),1),((2,0,1),2),((3,0,2),1),((2,1,1),2),((2,0,2),2),((1,1,1),2),((1,0,2),1),((1,2,0),1),((0,2,0),1)],[((4,0,0),1),((3,0,1),4),((2,1,0),2),((2,0,2),4),((1,1,1),4),((0,2,0),1)],[((4,0,0),1),((3,0,1),4),((2,0,2),4),((2,1,0),2),((1,1,1),4),((0,2,0),1)],[((4,0,0),1),((3,0,2),4),((2,1,2),4),((2,0,4),2),((1,2,2),4),((0,4,0),1)]),
  [(0,(1,1,0),1),(1,(1,2,0),2),(1,(1,1,1),2),(1,(1,1,0),2),(1,(2,2,0),1),(1,(2,1,0),2),(2,(1,2,1),2),(2,(1,3,1),2),(2,(1,1,2),2),(2,(3,2,0),2),(2,(3,3,1),2),(2,(3,1,1),2),(2,(3,3,0),2),(2,(2,2,1),2),(2,(2,2,0),2),(2,(2,3,0),2),(2,(2,1,1),2),(3,(2,2,2),2),(3,(1,1,2),2),(3,(0,0,2),2),(0,(1,1,0),1),(1,(1,1,1),2),(1,(1,2,0),2),(1,(1,1,0),2),(1,(2,1,0),2),(1,(2,2,0),1),(2,(3,3,1),2),(2,(3,1,1),2),(2,(3,2,0),2),(2,(3,3,0),2),(2,(1,3,1),2),(2,(1,1,2),2),(2,(1,2,1),2),(2,(2,2,1),2),(2,(2,2,0),2),(2,(2,1,1),2),(2,(2,3,0),2),(3,(1,1,2),2),(3,(2,2,2),2),(3,(0,0,2),2),(0,(2,2,0),1),(1,(3,3,1),4),(1,(3,3,0),12),(2,(4,5,2),4),(2,(4,4,1),8),(2,(4,5,1),8),(2,(4,5,0),8),(2,(5,5,1),24),(2,(5,4,2),4),(2,(5,4,0),8),(2,(5,4,1),8),(2,(5,5,2),4),(2,(5,5,0),8),(3,(5,4,3),4),(3,(5,3,2),8),(3,(5,4,2),8),(3,(5,5,2),8),(3,(5,3,3),4),(3,(4,5,3),4),(3,(4,5,2),8),(3,(4,3,2),8),(3,(4,4,2),8),(3,(3,3,2),8),(3,(3,5,2),8),(3,(3,5,3),4),(3,(3,4,2),8),(3,(4,3,3),4),(3,(3,4,3),4),(4,(0,1,4),4),(4,(0,2,4),4),(4,(1,0,4),4),(4,(2,0,4),4),(4,(1,2,4),4),(4,(2,1,4),4)]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma sample17 : sample ({0,1} : Edge 4) {0,2} {1,3} {2,3} = c17 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c18 : Case := ⟨5,
  ([((5,0,0),1),((4,0,2),1),((4,0,1),2),((3,1,1),2),((3,0,2),3),((2,2,0),1),((4,0,0),2),((3,0,1),4),((2,1,1),4),((2,0,2),3),((1,2,0),2),((3,0,0),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((5,0,0),1),((4,0,0),1),((4,0,1),4),((3,0,1),4),((3,0,2),4),((2,0,2),4),((3,1,0),2),((2,1,0),2),((2,1,1),4),((1,1,1),4),((1,2,0),1),((0,2,0),1)],[((5,0,0),1),((4,0,1),2),((4,0,2),1),((3,1,1),2),((4,0,0),2),((3,0,1),4),((3,0,2),3),((2,1,1),4),((2,2,0),1),((2,0,2),3),((1,2,0),2),((3,0,0),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)],[((5,0,0),1),((4,0,1),2),((4,0,0),2),((3,0,1),4),((4,0,2),1),((3,1,1),2),((3,0,2),3),((2,1,1),4),((3,0,0),1),((2,0,1),2),((2,0,2),3),((1,1,1),2),((2,2,0),1),((1,2,0),2),((1,0,2),1),((0,2,0),1)],[((5,0,0),1),((4,0,1),4),((3,1,0),2),((3,0,2),4),((2,1,1),4),((4,0,0),1),((3,0,1),4),((2,1,0),2),((2,0,2),4),((1,1,1),4),((1,2,0),1),((0,2,0),1)],[((5,0,0),1),((4,0,1),4),((3,0,2),4),((3,1,0),2),((2,1,1),4),((1,2,0),1),((4,0,0),1),((3,0,1),4),((2,0,2),4),((2,1,0),2),((1,1,1),4),((0,2,0),1)],[((5,0,0),1),((4,0,2),3),((3,1,2),2),((3,0,4),1),((2,2,2),1),((4,0,1),2),((3,0,3),4),((3,1,1),2),((2,2,1),2),((2,1,3),4),((1,3,1),2),((3,0,2),1),((2,0,4),1),((2,1,2),2),((1,2,2),3),((0,4,0),1)]),
  [(0,(1,2,0),1),(1,(1,3,0),6),(1,(1,3,1),2),(1,(2,3,0),4),(2,(1,5,0),4),(2,(1,5,1),4),(2,(1,4,1),4),(2,(1,5,2),2),(2,(3,5,0),8),(2,(3,4,0),4),(2,(3,4,1),2),(2,(3,5,1),4),(2,(2,5,0),8),(2,(2,4,1),2),(2,(2,5,1),4),(2,(2,4,0),4),(3,(2,3,1),2),(3,(2,5,1),4),(3,(2,4,1),2),(3,(2,4,2),2),(3,(2,3,2),2),(3,(1,3,1),2),(3,(1,4,1),4),(3,(1,5,1),2),(3,(1,5,2),2),(3,(1,3,2),2),(3,(0,3,1),4),(3,(0,5,1),2),(3,(0,5,2),2),(3,(0,4,1),2),(3,(0,4,2),2),(0,(1,1,0),1),(1,(1,1,0),3),(1,(1,2,0),2),(1,(2,1,0),2),(1,(2,2,0),1),(1,(1,1,1),1),(2,(3,3,0),3),(2,(3,1,0),2),(2,(3,2,0),3),(2,(1,3,0),2),(2,(1,1,1),2),(2,(1,2,0),2),(2,(1,2,1),1),(2,(2,3,0),3),(2,(2,1,0),2),(2,(2,2,0),3),(2,(2,1,1),1),(2,(2,2,1),1),(2,(1,3,1),1),(2,(3,1,1),1),(2,(3,3,1),1),(3,(1,1,1),2),(3,(1,0,1),1),(3,(2,2,1),2),(3,(2,0,1),1),(3,(0,1,1),1),(3,(0,0,1),2),(3,(0,2,1),1),(3,(2,1,1),1),(3,(1,2,1),1),(0,(2,2,0),1),(1,(3,3,0),13),(1,(3,3,1),3),(2,(4,5,1),8),(2,(4,4,0),4),(2,(4,5,0),12),(2,(4,4,1),6),(2,(5,5,0),20),(2,(5,4,1),8),(2,(5,5,1),20),(2,(5,4,0),12),(2,(5,5,2),2),(2,(5,4,2),2),(2,(4,5,2),2),(3,(5,4,2),7),(3,(5,3,1),7),(3,(5,4,1),7),(3,(5,5,1),10),(3,(5,5,2),4),(3,(5,3,2),7),(3,(4,5,2),7),(3,(4,5,1),7),(3,(4,3,1),7),(3,(4,4,1),10),(3,(4,4,2),4),(3,(3,3,1),10),(3,(3,5,1),7),(3,(3,5,2),7),(3,(3,4,1),7),(3,(3,4,2),7),(3,(4,3,2),7),(3,(3,3,2),4),(3,(3,4,3),1),(3,(3,5,3),1),(3,(4,3,3),1),(3,(5,3,3),1),(3,(4,5,3),1),(3,(5,4,3),1),(4,(0,1,3),4),(4,(0,2,3),4),(4,(1,0,3),4),(4,(2,0,3),4),(4,(1,2,3),4),(4,(2,1,3),4)]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma sample18 : sample ({0,1} : Edge 5) {0,2} {1,3} {2,4} = c18 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c19w0 : StatData := [((6,0,0),1),((5,0,2),1),((5,0,1),2),((4,1,1),2),((4,0,2),4),((3,2,0),1),((5,0,0),3),((4,0,1),6),((3,1,1),6),((3,0,2),6),((2,2,0),3),((4,0,0),3),((3,0,1),6),((2,1,1),6),((2,0,2),4),((1,2,0),3),((3,0,0),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c19w1 : StatData := [((6,0,0),1),((5,0,0),2),((5,0,1),4),((4,0,1),8),((4,0,0),1),((3,0,1),4),((4,1,0),2),((3,1,0),4),((2,1,0),2),((4,0,2),4),((3,0,2),8),((2,0,2),4),((3,1,1),4),((2,1,1),8),((1,1,1),4),((2,2,0),1),((1,2,0),2),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c19w2 : StatData := [((6,0,0),1),((5,0,1),2),((5,0,2),1),((4,1,1),2),((5,0,0),3),((4,0,1),6),((4,0,2),4),((3,1,1),6),((3,2,0),1),((3,0,2),6),((2,2,0),3),((4,0,0),3),((3,0,1),6),((2,1,1),6),((2,0,2),4),((1,2,0),3),((3,0,0),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c19w3 : StatData := [((6,0,0),1),((5,0,1),4),((5,0,0),2),((4,0,1),8),((4,1,0),2),((3,1,0),4),((4,0,0),1),((3,0,1),4),((2,1,0),2),((4,0,2),4),((3,0,2),8),((3,1,1),4),((2,1,1),8),((2,0,2),4),((1,1,1),4),((2,2,0),1),((1,2,0),2),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c19w4 : StatData := [((6,0,0),1),((5,0,1),4),((4,1,0),2),((5,0,0),2),((4,0,1),8),((3,1,0),4),((4,0,0),1),((3,0,1),4),((2,1,0),2),((4,0,2),4),((3,1,1),4),((3,0,2),8),((2,1,1),8),((2,0,2),4),((1,1,1),4),((2,2,0),1),((1,2,0),2),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c19w5 : StatData := [((6,0,0),1),((5,0,1),4),((4,0,2),4),((4,1,0),2),((3,1,1),4),((2,2,0),1),((5,0,0),2),((4,0,1),8),((3,0,2),8),((3,1,0),4),((2,1,1),8),((1,2,0),2),((4,0,0),1),((3,0,1),4),((2,0,2),4),((2,1,0),2),((1,1,1),4),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c19w6 : StatData := [((6,0,0),1),((5,0,2),2),((4,1,2),1),((5,0,1),4),((4,1,1),2),((4,0,3),6),((3,2,1),2),((4,0,2),5),((3,1,2),8),((2,3,0),1),((3,1,3),2),((3,0,4),4),((2,2,2),5),((3,0,3),2),((2,1,3),6),((1,3,1),4),((4,1,0),1),((3,1,1),2),((2,2,1),2),((2,1,2),1),((1,2,2),2),((0,4,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c19s0 : MarkData := [(0,(1,2,0),1),(1,(1,3,0),7),(1,(1,3,1),1),(1,(2,3,0),4),(2,(1,4,0),4),(2,(1,5,0),8),(2,(1,5,1),4),(2,(1,4,1),2),(2,(3,4,0),6),(2,(3,5,0),12),(2,(3,5,1),2),(2,(3,4,1),1),(2,(2,4,0),6),(2,(2,5,0),12),(2,(2,5,1),2),(2,(2,4,1),1),(3,(2,5,0),4),(3,(2,4,0),4),(3,(2,4,1),4),(3,(2,3,1),4),(3,(2,3,0),4),(3,(2,5,1),4),(3,(1,5,0),4),(3,(1,5,1),4),(3,(1,4,0),4),(3,(1,3,1),4),(3,(1,3,0),4),(3,(1,4,1),4),(3,(0,5,0),4),(3,(0,5,1),4),(3,(0,4,0),4),(3,(0,3,1),4),(3,(0,3,0),4),(3,(0,4,1),4)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c19s1 : MarkData := [(0,(1,2,0),1),(1,(1,3,0),7),(1,(2,3,0),4),(1,(1,3,1),1),(2,(3,4,0),6),(2,(3,5,0),12),(2,(1,4,0),4),(2,(1,5,0),8),(2,(1,5,1),4),(2,(1,4,1),2),(2,(2,4,0),6),(2,(2,5,0),12),(2,(2,5,1),2),(2,(2,4,1),1),(2,(3,5,1),2),(2,(3,4,1),1),(3,(1,5,0),4),(3,(1,5,1),4),(3,(1,4,0),4),(3,(1,3,1),4),(3,(1,3,0),4),(3,(1,4,1),4),(3,(2,5,0),4),(3,(2,4,0),4),(3,(2,4,1),4),(3,(2,3,1),4),(3,(2,3,0),4),(3,(2,5,1),4),(3,(0,5,0),4),(3,(0,5,1),4),(3,(0,4,0),4),(3,(0,3,1),4),(3,(0,3,0),4),(3,(0,4,1),4)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c19s2 : MarkData := [(0,(2,2,0),1),(1,(3,3,0),14),(1,(3,3,1),2),(2,(4,5,0),20),(2,(4,4,0),8),(2,(5,5,0),32),(2,(5,4,1),8),(2,(5,5,1),16),(2,(5,4,0),16),(2,(4,5,1),4),(2,(4,4,1),4),(2,(4,5,2),2),(3,(5,4,1),12),(3,(5,3,0),8),(3,(5,3,1),12),(3,(5,4,0),8),(3,(5,5,0),8),(3,(5,5,1),16),(3,(4,3,0),8),(3,(4,5,1),12),(3,(4,4,0),8),(3,(4,3,1),12),(3,(4,4,1),16),(3,(4,5,0),8),(3,(3,3,1),16),(3,(3,5,1),12),(3,(3,5,2),4),(3,(3,4,1),12),(3,(3,4,2),4),(3,(3,3,0),8),(3,(3,4,0),8),(3,(3,5,0),8),(3,(4,5,2),4),(3,(4,3,2),4),(3,(5,4,2),4),(3,(5,3,2),4),(4,(0,1,2),8),(4,(0,2,2),8),(4,(1,0,2),8),(4,(1,2,2),8),(4,(2,0,2),8),(4,(2,1,2),8)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c19 : Case := ⟨6,(c19w0,c19w1,c19w2,c19w3,c19w4,c19w5,c19w6),c19s0++c19s1++c19s2⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c19w0_eq : stats ([{0,1},{0,2}] : Graph 6) = c19w0 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c19w1_eq : stats ([{1,3},{4,5}] : Graph 6) = c19w1 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c19w2_eq : stats ([{0,1},{1,3}] : Graph 6) = c19w2 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c19w3_eq : stats ([{0,2},{4,5}] : Graph 6) = c19w3 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c19w4_eq : stats ([{0,1},{4,5}] : Graph 6) = c19w4 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c19w5_eq : stats ([{0,2},{1,3}] : Graph 6) = c19w5 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c19w6_eq : stats ([{0,1},{0,2},{1,3},{4,5}] : Graph 6) = c19w6 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c19s0_eq : oneMarks ({0,1} : Edge 6) {0,2} {1,3} {4,5} = c19s0 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c19s1_eq : oneMarks ({0,1} : Edge 6) {1,3} {0,2} {4,5} = c19s1 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c19s2_eq : oneMarks ({0,1} : Edge 6) {4,5} {0,2} {1,3} = c19s2 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma sample19 : sample ({0,1} : Edge 6) {0,2} {1,3} {4,5} = c19 := by
  unfold sample catalog collect
  rw [c19w0_eq,c19w1_eq,c19w2_eq,c19w3_eq,c19w4_eq,c19w5_eq,c19w6_eq,c19s0_eq,c19s1_eq,c19s2_eq]
  rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c20w0 : StatData := [((6,0,0),1),((5,0,2),1),((5,0,1),2),((4,1,1),2),((4,0,2),4),((3,2,0),1),((5,0,0),3),((4,0,1),6),((3,1,1),6),((3,0,2),6),((2,2,0),3),((4,0,0),3),((3,0,1),6),((2,1,1),6),((2,0,2),4),((1,2,0),3),((3,0,0),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c20w1 : StatData := [((6,0,0),1),((5,0,0),3),((4,0,0),3),((3,0,0),1),((5,0,2),1),((4,0,2),4),((3,0,2),6),((2,0,2),4),((5,0,1),2),((4,0,1),6),((3,0,1),6),((2,0,1),2),((4,1,1),2),((3,1,1),6),((2,1,1),6),((1,1,1),2),((1,0,2),1),((3,2,0),1),((2,2,0),3),((1,2,0),3),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c20w2 : StatData := [((6,0,0),1),((5,0,1),4),((4,1,0),2),((5,0,0),2),((4,0,1),8),((3,1,0),4),((4,0,2),4),((3,1,1),4),((3,0,2),8),((2,1,1),8),((2,2,0),1),((1,2,0),2),((4,0,0),1),((3,0,1),4),((2,1,0),2),((2,0,2),4),((1,1,1),4),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c20w3 : StatData := [((6,0,0),1),((5,0,1),4),((5,0,0),2),((4,0,1),8),((4,1,0),2),((3,1,0),4),((4,0,2),4),((3,0,2),8),((3,1,1),4),((2,1,1),8),((4,0,0),1),((3,0,1),4),((2,1,0),2),((2,0,2),4),((1,1,1),4),((2,2,0),1),((1,2,0),2),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c20w4 : StatData := [((6,0,0),1),((5,0,1),4),((4,1,0),2),((5,0,0),2),((4,0,1),8),((3,1,0),4),((4,0,2),4),((3,1,1),4),((3,0,2),8),((2,1,1),8),((4,0,0),1),((3,0,1),4),((2,1,0),2),((2,0,2),4),((1,1,1),4),((2,2,0),1),((1,2,0),2),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c20w5 : StatData := [((6,0,0),1),((5,0,1),4),((5,0,0),2),((4,0,1),8),((4,1,0),2),((3,1,0),4),((4,0,2),4),((3,0,2),8),((3,1,1),4),((2,1,1),8),((2,2,0),1),((1,2,0),2),((4,0,0),1),((3,0,1),4),((2,1,0),2),((2,0,2),4),((1,1,1),4),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c20w6 : StatData := [((6,0,0),1),((5,0,2),2),((5,0,1),4),((4,1,1),4),((4,0,2),6),((3,2,0),2),((4,0,4),1),((4,0,3),4),((3,1,3),4),((3,0,4),2),((2,2,2),6),((3,1,2),8),((3,0,3),4),((2,2,1),4),((2,1,3),4),((1,3,1),4),((2,0,4),1),((1,2,2),2),((0,4,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c20s0 : MarkData := [(0,(1,1,0),1),(1,(1,1,0),4),(1,(1,2,0),2),(1,(2,1,0),2),(1,(2,2,0),1),(2,(1,1,0),4),(2,(1,3,0),4),(2,(1,2,0),4),(2,(3,1,0),4),(2,(3,3,0),4),(2,(3,2,0),4),(2,(2,1,0),4),(2,(2,3,0),4),(2,(2,2,0),4),(3,(2,2,0),4),(3,(2,1,0),4),(3,(2,0,0),4),(3,(1,2,0),4),(3,(1,1,0),4),(3,(1,0,0),4),(3,(0,2,0),4),(3,(0,1,0),4),(3,(0,0,0),4)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c20s1 : MarkData := [(0,(2,2,0),1),(1,(3,3,0),14),(1,(3,3,1),2),(2,(4,4,1),4),(2,(4,5,0),16),(2,(4,5,1),8),(2,(4,4,0),8),(2,(5,4,0),16),(2,(5,5,0),36),(2,(5,5,1),12),(2,(5,4,1),8),(2,(5,5,2),2),(3,(5,5,1),12),(3,(5,3,0),8),(3,(5,4,0),8),(3,(5,3,1),14),(3,(5,4,1),14),(3,(5,5,0),8),(3,(5,5,2),4),(3,(5,4,2),2),(3,(4,4,1),12),(3,(4,3,0),8),(3,(4,3,1),14),(3,(4,4,0),8),(3,(4,5,0),8),(3,(4,5,1),14),(3,(3,5,0),8),(3,(3,5,1),14),(3,(3,4,0),8),(3,(3,3,1),12),(3,(3,3,0),8),(3,(3,4,1),14),(3,(4,4,2),4),(3,(4,5,2),2),(3,(5,3,2),2),(3,(3,5,2),2),(3,(3,3,2),4),(3,(4,3,2),2),(3,(3,4,2),2),(4,(0,0,2),8),(4,(0,2,2),4),(4,(0,1,2),4),(4,(1,1,2),8),(4,(1,2,2),4),(4,(2,2,2),8),(4,(2,1,2),4),(4,(1,0,2),4),(4,(2,0,2),4)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c20s2 : MarkData := [(0,(2,2,0),1),(1,(3,3,0),14),(1,(3,3,1),2),(2,(4,4,1),4),(2,(4,5,0),16),(2,(4,5,1),8),(2,(4,4,0),8),(2,(5,4,0),16),(2,(5,5,0),36),(2,(5,5,1),12),(2,(5,4,1),8),(2,(5,5,2),2),(3,(5,5,1),12),(3,(5,3,0),8),(3,(5,4,0),8),(3,(5,3,1),14),(3,(5,4,1),14),(3,(5,5,0),8),(3,(5,5,2),4),(3,(5,4,2),2),(3,(4,4,1),12),(3,(4,3,0),8),(3,(4,3,1),14),(3,(4,4,0),8),(3,(4,5,0),8),(3,(4,5,1),14),(3,(3,5,0),8),(3,(3,5,1),14),(3,(3,4,0),8),(3,(3,3,1),12),(3,(3,3,0),8),(3,(3,4,1),14),(3,(4,4,2),4),(3,(4,5,2),2),(3,(5,3,2),2),(3,(3,5,2),2),(3,(3,3,2),4),(3,(4,3,2),2),(3,(3,4,2),2),(4,(0,0,2),8),(4,(0,2,2),4),(4,(0,1,2),4),(4,(1,1,2),8),(4,(1,2,2),4),(4,(2,2,2),8),(4,(2,1,2),4),(4,(1,0,2),4),(4,(2,0,2),4)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c20 : Case := ⟨6,(c20w0,c20w1,c20w2,c20w3,c20w4,c20w5,c20w6),c20s0++c20s1++c20s2⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c20w0_eq : stats ([{0,1},{0,2}] : Graph 6) = c20w0 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c20w1_eq : stats ([{3,4},{3,5}] : Graph 6) = c20w1 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c20w2_eq : stats ([{0,1},{3,4}] : Graph 6) = c20w2 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c20w3_eq : stats ([{0,2},{3,5}] : Graph 6) = c20w3 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c20w4_eq : stats ([{0,1},{3,5}] : Graph 6) = c20w4 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c20w5_eq : stats ([{0,2},{3,4}] : Graph 6) = c20w5 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c20w6_eq : stats ([{0,1},{0,2},{3,4},{3,5}] : Graph 6) = c20w6 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c20s0_eq : oneMarks ({0,1} : Edge 6) {0,2} {3,4} {3,5} = c20s0 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c20s1_eq : oneMarks ({0,1} : Edge 6) {3,4} {0,2} {3,5} = c20s1 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c20s2_eq : oneMarks ({0,1} : Edge 6) {3,5} {0,2} {3,4} = c20s2 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma sample20 : sample ({0,1} : Edge 6) {0,2} {3,4} {3,5} = c20 := by
  unfold sample catalog collect
  rw [c20w0_eq,c20w1_eq,c20w2_eq,c20w3_eq,c20w4_eq,c20w5_eq,c20w6_eq,c20s0_eq,c20s1_eq,c20s2_eq]
  rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c21w0 : StatData := [((7,0,0),1),((6,0,2),1),((6,0,1),2),((5,1,1),2),((5,0,2),5),((4,2,0),1),((6,0,0),4),((5,0,1),8),((4,1,1),8),((4,0,2),10),((3,2,0),4),((5,0,0),6),((4,0,1),12),((3,1,1),12),((3,0,2),10),((2,2,0),6),((4,0,0),4),((3,0,1),8),((2,1,1),8),((2,0,2),5),((1,2,0),4),((3,0,0),1),((2,0,1),2),((1,1,1),2),((1,0,2),1),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c21w1 : StatData := [((7,0,0),1),((6,0,0),3),((5,0,0),3),((4,0,0),1),((6,0,1),4),((5,0,1),12),((4,0,1),12),((3,0,1),4),((5,1,0),2),((4,1,0),6),((3,1,0),6),((2,1,0),2),((5,0,2),4),((4,0,2),12),((3,0,2),12),((2,0,2),4),((4,1,1),4),((3,1,1),12),((2,1,1),12),((1,1,1),4),((3,2,0),1),((2,2,0),3),((1,2,0),3),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c21w2 : StatData := [((7,0,0),1),((6,0,1),4),((5,1,0),2),((6,0,0),3),((5,0,1),12),((4,1,0),6),((5,0,2),4),((4,1,1),4),((4,0,2),12),((3,1,1),12),((3,2,0),1),((2,2,0),3),((5,0,0),3),((4,0,1),12),((3,1,0),6),((3,0,2),12),((2,1,1),12),((1,2,0),3),((4,0,0),1),((3,0,1),4),((2,1,0),2),((2,0,2),4),((1,1,1),4),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c21w3 : StatData := [((7,0,0),1),((6,0,1),4),((6,0,0),3),((5,0,1),12),((5,1,0),2),((4,1,0),6),((5,0,0),3),((4,0,1),12),((3,1,0),6),((4,0,0),1),((3,0,1),4),((2,1,0),2),((5,0,2),4),((4,0,2),12),((4,1,1),4),((3,1,1),12),((3,0,2),12),((2,1,1),12),((2,0,2),4),((1,1,1),4),((3,2,0),1),((2,2,0),3),((1,2,0),3),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c21w4 : StatData := [((7,0,0),1),((6,0,1),4),((5,1,0),2),((6,0,0),3),((5,0,1),12),((4,1,0),6),((5,0,0),3),((4,0,1),12),((3,1,0),6),((4,0,0),1),((3,0,1),4),((2,1,0),2),((5,0,2),4),((4,1,1),4),((4,0,2),12),((3,1,1),12),((3,0,2),12),((2,1,1),12),((2,0,2),4),((1,1,1),4),((3,2,0),1),((2,2,0),3),((1,2,0),3),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c21w5 : StatData := [((7,0,0),1),((6,0,1),4),((6,0,0),3),((5,0,1),12),((5,1,0),2),((4,1,0),6),((5,0,2),4),((4,0,2),12),((4,1,1),4),((3,1,1),12),((3,2,0),1),((2,2,0),3),((5,0,0),3),((4,0,1),12),((3,1,0),6),((3,0,2),12),((2,1,1),12),((1,2,0),3),((4,0,0),1),((3,0,1),4),((2,1,0),2),((2,0,2),4),((1,1,1),4),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c21w6 : StatData := [((7,0,0),1),((6,0,2),1),((6,0,1),6),((5,1,1),2),((5,0,2),13),((4,2,0),1),((5,0,3),4),((4,1,2),10),((4,0,3),12),((3,2,1),8),((5,1,0),2),((4,1,1),8),((3,1,2),10),((2,3,0),2),((4,0,4),4),((3,1,3),12),((3,0,4),4),((2,2,2),13),((2,1,3),4),((1,3,1),6),((3,2,0),1),((2,2,1),2),((1,2,2),1),((0,4,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c21s0 : MarkData := [(0,(1,2,0),1),(1,(1,3,0),8),(1,(2,3,0),4),(2,(1,4,0),8),(2,(1,5,0),16),(2,(3,4,0),8),(2,(3,5,0),16),(2,(2,4,0),8),(2,(2,5,0),16),(3,(2,5,0),16),(3,(2,4,0),16),(3,(2,3,0),16),(3,(1,5,0),16),(3,(1,4,0),16),(3,(1,3,0),16),(3,(0,5,0),16),(3,(0,4,0),16),(3,(0,3,0),16)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c21s1 : MarkData := [(0,(2,2,0),1),(1,(3,3,0),15),(1,(3,3,1),1),(2,(4,4,0),12),(2,(4,5,0),24),(2,(5,4,0),24),(2,(5,5,0),48),(2,(5,5,1),8),(2,(5,4,1),4),(2,(4,5,1),4),(2,(4,4,1),2),(3,(5,5,0),28),(3,(5,4,0),28),(3,(5,3,0),28),(3,(5,5,1),12),(3,(5,3,1),12),(3,(5,4,1),12),(3,(4,5,0),28),(3,(4,4,0),28),(3,(4,3,0),28),(3,(3,5,0),28),(3,(3,5,1),12),(3,(3,4,0),28),(3,(3,3,1),12),(3,(3,3,0),28),(3,(3,4,1),12),(3,(4,4,1),12),(3,(4,3,1),12),(3,(4,5,1),12),(4,(0,0,1),16),(4,(0,1,1),16),(4,(0,2,1),16),(4,(1,0,1),16),(4,(1,1,1),16),(4,(1,2,1),16),(4,(2,0,1),16),(4,(2,2,1),16),(4,(2,1,1),16)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c21s2 : MarkData := [(0,(2,2,0),1),(1,(3,3,0),15),(1,(3,3,1),1),(2,(4,4,0),12),(2,(4,5,0),24),(2,(5,4,0),24),(2,(5,5,0),48),(2,(5,5,1),8),(2,(5,4,1),4),(2,(4,5,1),4),(2,(4,4,1),2),(3,(5,5,0),28),(3,(5,4,0),28),(3,(5,3,0),28),(3,(5,5,1),12),(3,(5,3,1),12),(3,(5,4,1),12),(3,(4,5,0),28),(3,(4,4,0),28),(3,(4,3,0),28),(3,(3,5,0),28),(3,(3,5,1),12),(3,(3,4,0),28),(3,(3,3,1),12),(3,(3,3,0),28),(3,(3,4,1),12),(3,(4,4,1),12),(3,(4,3,1),12),(3,(4,5,1),12),(4,(0,0,1),16),(4,(0,1,1),16),(4,(0,2,1),16),(4,(1,0,1),16),(4,(1,1,1),16),(4,(1,2,1),16),(4,(2,0,1),16),(4,(2,2,1),16),(4,(2,1,1),16)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c21 : Case := ⟨7,(c21w0,c21w1,c21w2,c21w3,c21w4,c21w5,c21w6),c21s0++c21s1++c21s2⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c21w0_eq : stats ([{0,1},{0,2}] : Graph 7) = c21w0 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c21w1_eq : stats ([{3,4},{5,6}] : Graph 7) = c21w1 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c21w2_eq : stats ([{0,1},{3,4}] : Graph 7) = c21w2 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c21w3_eq : stats ([{0,2},{5,6}] : Graph 7) = c21w3 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c21w4_eq : stats ([{0,1},{5,6}] : Graph 7) = c21w4 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c21w5_eq : stats ([{0,2},{3,4}] : Graph 7) = c21w5 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c21w6_eq : stats ([{0,1},{0,2},{3,4},{5,6}] : Graph 7) = c21w6 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c21s0_eq : oneMarks ({0,1} : Edge 7) {0,2} {3,4} {5,6} = c21s0 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c21s1_eq : oneMarks ({0,1} : Edge 7) {3,4} {0,2} {5,6} = c21s1 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c21s2_eq : oneMarks ({0,1} : Edge 7) {5,6} {0,2} {3,4} = c21s2 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma sample21 : sample ({0,1} : Edge 7) {0,2} {3,4} {5,6} = c21 := by
  unfold sample catalog collect
  rw [c21w0_eq,c21w1_eq,c21w2_eq,c21w3_eq,c21w4_eq,c21w5_eq,c21w6_eq,c21s0_eq,c21s1_eq,c21s2_eq]
  rfl

end MOthree.Mark
end

noncomputable section
namespace MOthree.Mark

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c22w0 : StatData := [((8,0,0),1),((7,0,1),4),((6,1,0),2),((6,0,2),4),((5,1,1),4),((4,2,0),1),((7,0,0),4),((6,0,1),16),((5,1,0),8),((5,0,2),16),((4,1,1),16),((3,2,0),4),((6,0,0),6),((5,0,1),24),((4,1,0),12),((4,0,2),24),((3,1,1),24),((2,2,0),6),((5,0,0),4),((4,0,1),16),((3,1,0),8),((3,0,2),16),((2,1,1),16),((1,2,0),4),((4,0,0),1),((3,0,1),4),((2,1,0),2),((2,0,2),4),((1,1,1),4),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c22w1 : StatData := [((8,0,0),1),((7,0,0),4),((6,0,0),6),((5,0,0),4),((4,0,0),1),((7,0,1),4),((6,0,1),16),((5,0,1),24),((4,0,1),16),((3,0,1),4),((6,1,0),2),((5,1,0),8),((4,1,0),12),((3,1,0),8),((2,1,0),2),((6,0,2),4),((5,0,2),16),((4,0,2),24),((3,0,2),16),((2,0,2),4),((5,1,1),4),((4,1,1),16),((3,1,1),24),((2,1,1),16),((1,1,1),4),((4,2,0),1),((3,2,0),4),((2,2,0),6),((1,2,0),4),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c22w2 : StatData := [((8,0,0),1),((7,0,1),4),((6,1,0),2),((7,0,0),4),((6,0,1),16),((5,1,0),8),((6,0,0),6),((5,0,1),24),((4,1,0),12),((6,0,2),4),((5,1,1),4),((5,0,2),16),((4,1,1),16),((4,0,2),24),((3,1,1),24),((4,2,0),1),((3,2,0),4),((2,2,0),6),((5,0,0),4),((4,0,1),16),((3,1,0),8),((3,0,2),16),((2,1,1),16),((1,2,0),4),((4,0,0),1),((3,0,1),4),((2,1,0),2),((2,0,2),4),((1,1,1),4),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c22w3 : StatData := [((8,0,0),1),((7,0,0),4),((6,0,0),6),((7,0,1),4),((6,0,1),16),((5,0,1),24),((6,1,0),2),((5,1,0),8),((4,1,0),12),((5,0,0),4),((4,0,1),16),((3,1,0),8),((4,0,0),1),((3,0,1),4),((2,1,0),2),((6,0,2),4),((5,0,2),16),((4,0,2),24),((5,1,1),4),((4,1,1),16),((3,1,1),24),((3,0,2),16),((2,1,1),16),((2,0,2),4),((1,1,1),4),((4,2,0),1),((3,2,0),4),((2,2,0),6),((1,2,0),4),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c22w4 : StatData := [((8,0,0),1),((7,0,1),4),((6,1,0),2),((7,0,0),4),((6,0,1),16),((5,1,0),8),((6,0,0),6),((5,0,1),24),((4,1,0),12),((5,0,0),4),((4,0,1),16),((3,1,0),8),((4,0,0),1),((3,0,1),4),((2,1,0),2),((6,0,2),4),((5,1,1),4),((5,0,2),16),((4,1,1),16),((4,0,2),24),((3,1,1),24),((3,0,2),16),((2,1,1),16),((2,0,2),4),((1,1,1),4),((4,2,0),1),((3,2,0),4),((2,2,0),6),((1,2,0),4),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c22w5 : StatData := [((8,0,0),1),((7,0,0),4),((6,0,0),6),((7,0,1),4),((6,0,1),16),((5,0,1),24),((6,1,0),2),((5,1,0),8),((4,1,0),12),((6,0,2),4),((5,0,2),16),((4,0,2),24),((5,1,1),4),((4,1,1),16),((3,1,1),24),((4,2,0),1),((3,2,0),4),((2,2,0),6),((5,0,0),4),((4,0,1),16),((3,1,0),8),((3,0,2),16),((2,1,1),16),((1,2,0),4),((4,0,0),1),((3,0,1),4),((2,1,0),2),((2,0,2),4),((1,1,1),4),((0,2,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c22w6 : StatData := [((8,0,0),1),((7,0,1),8),((6,1,0),4),((6,0,2),24),((5,1,1),24),((4,2,0),6),((5,0,3),32),((4,1,2),48),((3,2,1),24),((2,3,0),4),((4,0,4),16),((3,1,3),32),((2,2,2),24),((1,3,1),8),((0,4,0),1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c22s0 : MarkData := [(0,(2,2,0),1),(1,(3,3,0),16),(2,(4,4,0),16),(2,(4,5,0),32),(2,(5,4,0),32),(2,(5,5,0),64),(3,(5,5,0),64),(3,(5,4,0),64),(3,(5,3,0),64),(3,(4,5,0),64),(3,(4,4,0),64),(3,(4,3,0),64),(3,(3,5,0),64),(3,(3,4,0),64),(3,(3,3,0),64),(4,(0,0,0),64),(4,(0,1,0),64),(4,(0,2,0),64),(4,(1,0,0),64),(4,(1,1,0),64),(4,(1,2,0),64),(4,(2,0,0),64),(4,(2,1,0),64),(4,(2,2,0),64)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c22s1 : MarkData := [(0,(2,2,0),1),(1,(3,3,0),16),(2,(4,4,0),16),(2,(4,5,0),32),(2,(5,4,0),32),(2,(5,5,0),64),(3,(5,5,0),64),(3,(5,4,0),64),(3,(5,3,0),64),(3,(4,5,0),64),(3,(4,4,0),64),(3,(4,3,0),64),(3,(3,5,0),64),(3,(3,4,0),64),(3,(3,3,0),64),(4,(0,0,0),64),(4,(0,1,0),64),(4,(0,2,0),64),(4,(1,0,0),64),(4,(1,1,0),64),(4,(1,2,0),64),(4,(2,0,0),64),(4,(2,1,0),64),(4,(2,2,0),64)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c22s2 : MarkData := [(0,(2,2,0),1),(1,(3,3,0),16),(2,(4,4,0),16),(2,(4,5,0),32),(2,(5,4,0),32),(2,(5,5,0),64),(3,(5,5,0),64),(3,(5,4,0),64),(3,(5,3,0),64),(3,(4,5,0),64),(3,(4,4,0),64),(3,(4,3,0),64),(3,(3,5,0),64),(3,(3,4,0),64),(3,(3,3,0),64),(4,(0,0,0),64),(4,(0,1,0),64),(4,(0,2,0),64),(4,(1,0,0),64),(4,(1,1,0),64),(4,(1,2,0),64),(4,(2,0,0),64),(4,(2,1,0),64),(4,(2,2,0),64)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def c22 : Case := ⟨8,(c22w0,c22w1,c22w2,c22w3,c22w4,c22w5,c22w6),c22s0++c22s1++c22s2⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c22w0_eq : stats ([{0,1},{2,3}] : Graph 8) = c22w0 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c22w1_eq : stats ([{4,5},{6,7}] : Graph 8) = c22w1 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c22w2_eq : stats ([{0,1},{4,5}] : Graph 8) = c22w2 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c22w3_eq : stats ([{2,3},{6,7}] : Graph 8) = c22w3 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c22w4_eq : stats ([{0,1},{6,7}] : Graph 8) = c22w4 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c22w5_eq : stats ([{2,3},{4,5}] : Graph 8) = c22w5 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c22w6_eq : stats ([{0,1},{2,3},{4,5},{6,7}] : Graph 8) = c22w6 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c22s0_eq : oneMarks ({0,1} : Edge 8) {2,3} {4,5} {6,7} = c22s0 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c22s1_eq : oneMarks ({0,1} : Edge 8) {4,5} {2,3} {6,7} = c22s1 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma c22s2_eq : oneMarks ({0,1} : Edge 8) {6,7} {2,3} {4,5} = c22s2 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma sample22 : sample ({0,1} : Edge 8) {2,3} {4,5} {6,7} = c22 := by
  unfold sample catalog collect
  rw [c22w0_eq,c22w1_eq,c22w2_eq,c22w3_eq,c22w4_eq,c22w5_eq,c22w6_eq,c22s0_eq,c22s1_eq,c22s2_eq]
  rfl

end MOthree.Mark
end

noncomputable section
namespace MOthree.Mark


set_option maxHeartbeats 800000 in
def label2 {n : ℕ} (x0 x1 : Fin n) (h01:x0 ≠ x1) : Fin 2 ↪ Fin n where
  toFun := ![x0,x1]
  inj' := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | (simp at e; grind)

set_option maxHeartbeats 800000 in
def label3 {n : ℕ} (x0 x1 x2 : Fin n) (h01:x0 ≠ x1) (h02:x0 ≠ x2) (h12:x1 ≠ x2) : Fin 3 ↪ Fin n where
  toFun := ![x0,x1,x2]
  inj' := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | (simp at e; grind)

set_option maxHeartbeats 800000 in
def label4 {n : ℕ} (x0 x1 x2 x3 : Fin n) (h01:x0 ≠ x1) (h02:x0 ≠ x2) (h03:x0 ≠ x3) (h12:x1 ≠ x2) (h13:x1 ≠ x3) (h23:x2 ≠ x3) : Fin 4 ↪ Fin n where
  toFun := ![x0,x1,x2,x3]
  inj' := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | (simp at e; grind)

set_option maxHeartbeats 800000 in
def label5 {n : ℕ} (x0 x1 x2 x3 x4 : Fin n) (h01:x0 ≠ x1) (h02:x0 ≠ x2) (h03:x0 ≠ x3) (h04:x0 ≠ x4) (h12:x1 ≠ x2) (h13:x1 ≠ x3) (h14:x1 ≠ x4) (h23:x2 ≠ x3) (h24:x2 ≠ x4) (h34:x3 ≠ x4) : Fin 5 ↪ Fin n where
  toFun := ![x0,x1,x2,x3,x4]
  inj' := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | (simp at e; grind)

set_option maxHeartbeats 800000 in
def label6 {n : ℕ} (x0 x1 x2 x3 x4 x5 : Fin n) (h01:x0 ≠ x1) (h02:x0 ≠ x2) (h03:x0 ≠ x3) (h04:x0 ≠ x4) (h05:x0 ≠ x5) (h12:x1 ≠ x2) (h13:x1 ≠ x3) (h14:x1 ≠ x4) (h15:x1 ≠ x5) (h23:x2 ≠ x3) (h24:x2 ≠ x4) (h25:x2 ≠ x5) (h34:x3 ≠ x4) (h35:x3 ≠ x5) (h45:x4 ≠ x5) : Fin 6 ↪ Fin n where
  toFun := ![x0,x1,x2,x3,x4,x5]
  inj' := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | (simp at e; grind)

set_option maxHeartbeats 800000 in
def label7 {n : ℕ} (x0 x1 x2 x3 x4 x5 x6 : Fin n) (h01:x0 ≠ x1) (h02:x0 ≠ x2) (h03:x0 ≠ x3) (h04:x0 ≠ x4) (h05:x0 ≠ x5) (h06:x0 ≠ x6) (h12:x1 ≠ x2) (h13:x1 ≠ x3) (h14:x1 ≠ x4) (h15:x1 ≠ x5) (h16:x1 ≠ x6) (h23:x2 ≠ x3) (h24:x2 ≠ x4) (h25:x2 ≠ x5) (h26:x2 ≠ x6) (h34:x3 ≠ x4) (h35:x3 ≠ x5) (h36:x3 ≠ x6) (h45:x4 ≠ x5) (h46:x4 ≠ x6) (h56:x5 ≠ x6) : Fin 7 ↪ Fin n where
  toFun := ![x0,x1,x2,x3,x4,x5,x6]
  inj' := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | (simp at e; grind)

set_option maxHeartbeats 800000 in
def label8 {n : ℕ} (x0 x1 x2 x3 x4 x5 x6 x7 : Fin n) (h01:x0 ≠ x1) (h02:x0 ≠ x2) (h03:x0 ≠ x3) (h04:x0 ≠ x4) (h05:x0 ≠ x5) (h06:x0 ≠ x6) (h07:x0 ≠ x7) (h12:x1 ≠ x2) (h13:x1 ≠ x3) (h14:x1 ≠ x4) (h15:x1 ≠ x5) (h16:x1 ≠ x6) (h17:x1 ≠ x7) (h23:x2 ≠ x3) (h24:x2 ≠ x4) (h25:x2 ≠ x5) (h26:x2 ≠ x6) (h27:x2 ≠ x7) (h34:x3 ≠ x4) (h35:x3 ≠ x5) (h36:x3 ≠ x6) (h37:x3 ≠ x7) (h45:x4 ≠ x5) (h46:x4 ≠ x6) (h47:x4 ≠ x7) (h56:x5 ≠ x6) (h57:x5 ≠ x7) (h67:x6 ≠ x7) : Fin 8 ↪ Fin n where
  toFun := ![x0,x1,x2,x3,x4,x5,x6,x7]
  inj' := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | (simp at e; grind)

set_option maxHeartbeats 800000 in
structure FitsAll (n : ℕ) (M : ℕ → Row) (d : ℤ) (z0 z1 z2 : Row) : Prop where
  e0 : fits n M d z0 c0
  e1 : fits n M d z1 c1
  e2 : fits n M d z2 c2
  e3 : fits n M d [] c3
  e4 : fits n M d [] c4
  e5 : fits n M d [] c5
  e6 : fits n M d [] c6
  e7 : fits n M d [] c7
  e8 : fits n M d [] c8
  e9 : fits n M d [] c9
  e10 : fits n M d [] c10
  e11 : fits n M d [] c11
  e12 : fits n M d [] c12
  e13 : fits n M d [] c13
  e14 : fits n M d [] c14
  e15 : fits n M d [] c15
  e16 : fits n M d [] c16
  e17 : fits n M d [] c17
  e18 : fits n M d [] c18
  e19 : fits n M d [] c19
  e20 : fits n M d [] c20
  e21 : fits n M d [] c21
  e22 : fits n M d [] c22

set_option maxHeartbeats 800000 in
lemma from_samples (n : ℕ) (M : ℕ → Row) (d : ℤ) (z0 z1 z2 : Row)
    (hd : 0 < d) (h : FitsAll n M d z0 z1 z2)
    (u v l : ℝ)
    (h0 : dot z0 (powerSeq u v l) = 0)
    (h1 : dot z1 (powerSeq u v l) = 0)
    (h2 : dot z2 (powerSeq u v l) = 0) :
    ∀ A B C D : Edge n, A.card=2 → B.card=2 → C.card=2 → D.card=2 →
      matchAll u v l (candidate M d (powerSeq u v l)) A B C D := by
  refine MOnine.classify _ (matchAB _ _ _ _) (matchBC _ _ _ _) (matchCD _ _ _ _)
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ 
  · intro x0 x1 h01
    let j := label2 x0 x1 h01
    have e := applies j u v l M d hd z0 h0 _ _ _ _ _ sample0 h.e0
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 h01 h02 h12
    let j := label3 x0 x1 x2 h01 h02 h12
    have e := applies j u v l M d hd z1 h1 _ _ _ _ _ sample1 h.e1
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    let j := label4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    have e := applies j u v l M d hd z2 h2 _ _ _ _ _ sample2 h.e2
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 h01 h02 h12
    let j := label3 x0 x1 x2 h01 h02 h12
    have e := applies j u v l M d hd [] rfl _ _ _ _ _ sample3 h.e3
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    let j := label4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    have e := applies j u v l M d hd [] rfl _ _ _ _ _ sample4 h.e4
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 h01 h02 h12
    let j := label3 x0 x1 x2 h01 h02 h12
    have e := applies j u v l M d hd [] rfl _ _ _ _ _ sample5 h.e5
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    let j := label4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    have e := applies j u v l M d hd [] rfl _ _ _ _ _ sample6 h.e6
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    let j := label4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    have e := applies j u v l M d hd [] rfl _ _ _ _ _ sample7 h.e7
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    let j := label5 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    have e := applies j u v l M d hd [] rfl _ _ _ _ _ sample8 h.e8
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    let j := label4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    have e := applies j u v l M d hd [] rfl _ _ _ _ _ sample9 h.e9
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    let j := label5 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    have e := applies j u v l M d hd [] rfl _ _ _ _ _ sample10 h.e10
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    let j := label6 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    have e := applies j u v l M d hd [] rfl _ _ _ _ _ sample11 h.e11
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    let j := label5 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    have e := applies j u v l M d hd [] rfl _ _ _ _ _ sample12 h.e12
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    let j := label4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    have e := applies j u v l M d hd [] rfl _ _ _ _ _ sample13 h.e13
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    let j := label5 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    have e := applies j u v l M d hd [] rfl _ _ _ _ _ sample14 h.e14
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    let j := label6 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    have e := applies j u v l M d hd [] rfl _ _ _ _ _ sample15 h.e15
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    let j := label5 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    have e := applies j u v l M d hd [] rfl _ _ _ _ _ sample16 h.e16
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    let j := label4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    have e := applies j u v l M d hd [] rfl _ _ _ _ _ sample17 h.e17
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    let j := label5 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    have e := applies j u v l M d hd [] rfl _ _ _ _ _ sample18 h.e18
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    let j := label6 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    have e := applies j u v l M d hd [] rfl _ _ _ _ _ sample19 h.e19
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    let j := label6 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    have e := applies j u v l M d hd [] rfl _ _ _ _ _ sample20 h.e20
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 x4 x5 x6 h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56
    let j := label7 x0 x1 x2 x3 x4 x5 x6 h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56
    have e := applies j u v l M d hd [] rfl _ _ _ _ _ sample21 h.e21
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro x0 x1 x2 x3 x4 x5 x6 x7 h01 h02 h03 h04 h05 h06 h07 h12 h13 h14 h15 h16 h17 h23 h24 h25 h26 h27 h34 h35 h36 h37 h45 h46 h47 h56 h57 h67
    let j := label8 x0 x1 x2 x3 x4 x5 x6 x7 h01 h02 h03 h04 h05 h06 h07 h12 h13 h14 h15 h16 h17 h23 h24 h25 h26 h27 h34 h35 h36 h37 h45 h46 h47 h56 h57 h67
    have e := applies j u v l M d hd [] rfl _ _ _ _ _ sample22 h.e22
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e

set_option maxHeartbeats 800000 in
theorem from_tables (n : ℕ) (hn : 8 ≤ n) (hn' : n ≤ 12)
    (M : ℕ → Row) (d a b s t : ℤ) (q z0 z1 z2 : Row) (hd : 0 < d) (hs : 0 < s)
    (ha : (a:ℝ)=U n) (hb : (b:ℝ)=V n) (hl : (t:ℝ)/(s:ℝ)=L n)
    (hc : closeCheck a b s t d M q=true) (hp : positive_test q=true)
    (h : FitsAll n M d z0 z1 z2)
    (h0 : ∀ u v l, station n u v l → dot z0 (powerSeq u v l) = 0)
    (h1 : ∀ u v l, station n u v l → dot z1 (powerSeq u v l) = 0)
    (h2 : ∀ u v l, station n u v l → dot z2 (powerSeq u v l) = 0) :
    optimalTest n := by
  intro u v l hu hv he hst
  exact ⟨_,ready_positive n hn hn' M d a b s t q hd hs ha hb hl hc hp u v l hu hv he,
    from_samples n M d z0 z1 z2 hd h u v l (h0 _ _ _ hst) (h1 _ _ _ hst) (h2 _ _ _ hst)⟩

end MOthree.Mark
end

noncomputable section
namespace MOthree.Mark

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def y8 : ℕ → Row
  | 0 => [-27099643888800,-2160000000000,-89856000000000,12960000000000,0,-277344000000000,55440000000000,-163728000000000,-560736000000000,-287424000000000,-42624000000000,-1010304000000000,-514512000000000,-622656000000000,-406872000000000,27072000000000,601344000000000,876672000000000,865152000000000,4459392000000000,7473888000000000,3006720000000000,13412160000000000,29214720000000000,17487360000000000,5160960000000000,26824320000000000,46952640000000000,43994880000000000,17249760000000000]
  | 1 => [13164495498720,-10800000000000,-40896000000000,41040000000000,-159840000000000,-162864000000000,-45840000000000,-341568000000000,-536256000000000,-376224000000000,-53184000000000,-786144000000000,-780192000000000,-989376000000000,-366432000000000,8832000000000,566784000000000,854592000000000,723072000000000,7888512000000000,5688768000000000,5253120000000000,18975360000000000,33553920000000000,19632960000000000,4604160000000000,28273920000000000,56144640000000000,55025280000000000,20208960000000000]
  | 2 => [-6372374492160,0,73728000000000,-164160000000000,-86400000000000,127872000000000,-182400000000000,-501696000000000,-554112000000000,-104448000000000,-71808000000000,423552000000000,-1249344000000000,-890112000000000,-240384000000000,52224000000000,27648000000000,33024000000000,4245504000000000,4061184000000000,1320576000000000,4008960000000000,25094400000000000,26465280000000000,7522560000000000,1536000000000000,11481600000000000,43756800000000000,46425600000000000,17020800000000000]
  | 3 => [5209643087775,315000000000,-8295000000000,11418750000000,-10080000000000,-18033750000000,3132500000000,-18453750000000,-14542500000000,-37467500000000,-26162500000000,-41860000000000,-34728750000000,-81620000000000,-11217500000000,-2450000000000,13860000000000,149030000000000,85330000000000,360430000000000,533207500000000,69300000000000,1089025000000000,1724800000000000,1572900000000000,487900000000000,2178050000000000,3240475000000000,3353700000000000,1227712500000000]
  | 4 => [-5220721752750,5040000000000,-3360000000000,-787500000000,-6930000000000,787500000000,10045000000000,-1942500000000,29505000000000,-12565000000000,-44135000000000,58030000000000,-13702500000000,-20860000000000,5915000000000,22820000000000,-47880000000000,58660000000000,183260000000000,-98140000000000,219065000000000,-239400000000000,-58450000000000,-582400000000000,121800000000000,345800000000000,-116900000000000,275450000000000,-474600000000000,329175000000000]
  | 5 => [3511520969040,-1260000000000,-5586000000000,5040000000000,-8190000000000,-17514000000000,10640000000000,-25998000000000,-11676000000000,-26264000000000,-8764000000000,-77854000000000,6048000000000,-77756000000000,-18032000000000,-3248000000000,28224000000000,116312000000000,60592000000000,359632000000000,437248000000000,141120000000000,955360000000000,1597120000000000,1309560000000000,384160000000000,1910720000000000,2855440000000000,3042480000000000,1128960000000000]
  | 6 => [-6934414731300,3780000000000,3612000000000,-7245000000000,-2520000000000,-20727000000000,-1750000000000,26481000000000,112182000000000,-61502000000000,-49882000000000,71288000000000,-90531000000000,42112000000000,-2366000000000,49336000000000,-121968000000000,137816000000000,400456000000000,-273224000000000,484414000000000,-609840000000000,-153020000000000,-1379840000000000,304080000000000,768880000000000,-306040000000000,469420000000000,-1221360000000000,586530000000000]
  | 7 => [6255897976440,-3780000000000,3444000000000,-1260000000000,-16380000000000,-20664000000000,-11060000000000,1932000000000,-21336000000000,-58744000000000,-17864000000000,-50204000000000,-107352000000000,-69496000000000,-31192000000000,-7168000000000,88704000000000,139552000000000,60032000000000,678272000000000,594608000000000,443520000000000,1470560000000000,2683520000000000,1817760000000000,479360000000000,2941120000000000,4454240000000000,4966080000000000,1910160000000000]
  | 8 => [-4778959510080,0,9408000000000,-13860000000000,-2520000000000,11592000000000,-5320000000000,55524000000000,15288000000000,1792000000000,-13888000000000,77672000000000,-52164000000000,86128000000000,1456000000000,19264000000000,-44352000000000,-41776000000000,93184000000000,-283136000000000,-140504000000000,-221760000000000,-679280000000000,-1453760000000000,-824880000000000,-15680000000000,-1358560000000000,-1667120000000000,-2315040000000000,-451080000000000]
  | 9 => [301248195120,1080000000000,-2736000000000,-540000000000,1080000000000,-1404000000000,2640000000000,1692000000000,-7416000000000,5136000000000,-384000000000,-2904000000000,-7452000000000,14784000000000,-8112000000000,672000000000,-6336000000000,8832000000000,9312000000000,-10848000000000,23928000000000,-31680000000000,18960000000000,-7680000000000,56160000000000,29760000000000,37920000000000,57840000000000,17280000000000,7560000000000]
  | 10 => [772016477760,900000000000,-4500000000000,0,-1620000000000,-540000000000,2940000000000,-3960000000000,-3600000000000,-12120000000000,600000000000,-23700000000000,-3780000000000,-12120000000000,-3840000000000,-2400000000000,2880000000000,32640000000000,6240000000000,78240000000000,109560000000000,14400000000000,253200000000000,422400000000000,367200000000000,91200000000000,506400000000000,706800000000000,777600000000000,232200000000000]
  | 11 => [-1738752324480,-720000000000,3456000000000,-2160000000000,4320000000000,5184000000000,-5040000000000,14688000000000,3456000000000,8064000000000,-4896000000000,41184000000000,-6048000000000,20736000000000,9792000000000,4608000000000,-13824000000000,-35712000000000,4608000000000,-133632000000000,-128448000000000,-69120000000000,-351360000000000,-645120000000000,-466560000000000,-92160000000000,-702720000000000,-973440000000000,-1140480000000000,-336960000000000]
  | 12 => [-1809345801960,540000000000,1368000000000,-540000000000,1080000000000,3132000000000,660000000000,3744000000000,9648000000000,7872000000000,-3768000000000,27192000000000,1296000000000,19248000000000,4776000000000,4704000000000,-18432000000000,-22416000000000,13344000000000,-127776000000000,-88464000000000,-92160000000000,-288480000000000,-572160000000000,-352080000000000,-50880000000000,-576960000000000,-793920000000000,-980640000000000,-287280000000000]
  | 13 => [-1062346716612,540000000000,-2522400000000,-2061000000000,720000000000,-120600000000,1202000000000,1165800000000,1935600000000,864400000000,-1051600000000,-6025600000000,1096200000000,4729600000000,-7866800000000,4868800000000,-2390400000000,8964800000000,38036800000000,7172800000000,46049200000000,-11952000000000,6244000000000,-61952000000000,19824000000000,68464000000000,12488000000000,134476000000000,3792000000000,131634000000000]
  | 14 => [2035988264052,540000000000,-3429600000000,1341000000000,720000000000,-11687400000000,1958000000000,-421800000000,-14847600000000,-12592400000000,-12996400000000,-15702400000000,-26800200000000,-21881600000000,-10437200000000,635200000000,1238400000000,71259200000000,51947200000000,148091200000000,253646800000000,6192000000000,476476000000000,712192000000000,709296000000000,243856000000000,952952000000000,1448404000000000,1437168000000000,560286000000000]
  | 15 => [-813012168960,-1080000000000,768000000000,-360000000000,-1440000000000,-1368000000000,-3880000000000,2064000000000,-3072000000000,2512000000000,-2368000000000,2432000000000,-7344000000000,-5312000000000,-6464000000000,1984000000000,16128000000000,-736000000000,15424000000000,71104000000000,29056000000000,80640000000000,65920000000000,144640000000000,28320000000000,27520000000000,131840000000000,287680000000000,298560000000000,213120000000000]
  | 16 => [-958645239480,0,2412000000000,-1080000000000,3780000000000,108000000000,-1560000000000,8676000000000,2232000000000,7608000000000,-5232000000000,28068000000000,-4536000000000,15672000000000,5304000000000,3936000000000,-16128000000000,-16464000000000,12576000000000,-105504000000000,-67056000000000,-80640000000000,-229920000000000,-464640000000000,-274320000000000,-35520000000000,-459840000000000,-631680000000000,-790560000000000,-231120000000000]
  | 17 => [-394862503680,0,-1536000000000,-1440000000000,-1440000000000,-3744000000000,-1600000000000,192000000000,-2496000000000,2176000000000,416000000000,-12064000000000,-2592000000000,-6656000000000,-10112000000000,1792000000000,13824000000000,10112000000000,20992000000000,82432000000000,62848000000000,69120000000000,127360000000000,229120000000000,130560000000000,60160000000000,254720000000000,461440000000000,468480000000000,264960000000000]
  | 18 => [147467053440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 19 => [798445771200,0,-1440000000000,-540000000000,1080000000000,-2700000000000,4440000000000,-6300000000000,2520000000000,-5520000000000,1200000000000,-16440000000000,4860000000000,-6240000000000,-1920000000000,-480000000000,-2880000000000,17760000000000,8160000000000,22560000000000,56040000000000,-14400000000000,106800000000000,153600000000000,172800000000000,52800000000000,213600000000000,301200000000000,302400000000000,91800000000000]
  | 20 => [-271459823040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 21 => [-28028851200,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 22 => [156484319040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 23 => [56485961280,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 24 => [-232185018240,0,1008000000000,0,0,1512000000000,-840000000000,1764000000000,3528000000000,2352000000000,-1218000000000,10752000000000,756000000000,4368000000000,2856000000000,1344000000000,-4032000000000,-10416000000000,1344000000000,-38976000000000,-37464000000000,-20160000000000,-102480000000000,-188160000000000,-136080000000000,-26880000000000,-204960000000000,-283920000000000,-332640000000000,-98280000000000]
  | 25 => [-72907490880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | _ => []
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def d8 : ℤ := 60480000000000
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def z8_0 : Row := [-4354560000000000,-5806080000000000,26127360000000000,0,4354560000000000,26127360000000000,-17418240000000000,13063680000000000,34836480000000000,60963840000000000,27578880000000000,108864000000000000,69672960000000000,69672960000000000,43545600000000000,0,0,-261273600000000000,-174182400000000000,-522547200000000000,-914457600000000000,0,-1741824000000000000,-2612736000000000000,-2612736000000000000,-870912000000000000,-3483648000000000000,-5225472000000000000,-5225472000000000000,-1959552000000000000]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def z8_1 : Row := [-181440000000000,725760000000000,-4173120000000000,0,-544320000000000,-5987520000000000,2177280000000000,-1632960000000000,-4354560000000000,-11249280000000000,-9797760000000000,-15422400000000000,-14152320000000000,-15966720000000000,-10886400000000000,4354560000000000,0,54432000000000000,65318400000000000,108864000000000000,206841600000000000,0,326592000000000000,435456000000000000,489888000000000000,217728000000000000,653184000000000000,1088640000000000000,979776000000000000,489888000000000000]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def z8_2 : Row := [0,-2177280000000000,-362880000000000,0,-3265920000000000,-2177280000000000,-5080320000000000,-1088640000000000,-8709120000000000,-5806080000000000,-2177280000000000,-14152320000000000,-13063680000000000,-21772800000000000,-11612160000000000,0,34836480000000000,17418240000000000,17418240000000000,191600640000000000,113218560000000000,174182400000000000,304819200000000000,609638400000000000,304819200000000000,87091200000000000,609638400000000000,1001548800000000000,1132185600000000000,522547200000000000]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def q8 : Row := [1821430,-718813,728577,1506280,809581,-555510,1615789,-465423,598974,870404,-105554,501,-85393,1037656,40186,-173121,-106545,444713,243828,268795,-448842,-46344,258737,93396,562785,-120548]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma centered8 : closeCheck 9598371253126 (-19196742506252) 32434851387492781729522873084649340146404684771401375360000 8343571826898670317300307267995491680934191333837560382080 d8 y8 q8 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma positive8 : positive_test q8 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma stationary8_0 (u v l : ℝ) (h : station 8 u v l) :
    dot z8_0 (powerSeq u v l) = 0 := by
  have he := station_coeff h (60480000000000+(80640000000000)*u+(-241920000000000)*v) (-48384000000000+(-64512000000000)*u+(12096000000000)*v) (24192000000000+(-28224000000000)*u+(-96768000000000)*v)
  norm_num [z8_0,dot,sh,powerSeq,profile,dsum,Nat.choose] at he ⊢
  linear_combination he

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma stationary8_1 (u v l : ℝ) (h : station 8 u v l) :
    dot z8_1 (powerSeq u v l) = 0 := by
  have he := station_coeff h (0+(-10080000000000)*u+(30240000000000)*v) (6048000000000+(8064000000000)*u+(6048000000000)*v) (-3024000000000+(11088000000000)*u+(12096000000000)*v)
  norm_num [z8_1,dot,sh,powerSeq,profile,dsum,Nat.choose] at he ⊢
  linear_combination he

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma stationary8_2 (u v l : ℝ) (h : station 8 u v l) :
    dot z8_2 (powerSeq u v l) = 0 := by
  have he := station_coeff h (0+(20160000000000)*u+(0)*v) (0+(8064000000000)*u+(12096000000000)*v) (6048000000000+(2016000000000)*u+(12096000000000)*v)
  norm_num [z8_2,dot,sh,powerSeq,profile,dsum,Nat.choose] at he ⊢
  linear_combination he
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma ratio8 : (8343571826898670317300307267995491680934191333837560382080:ℝ) / 32434851387492781729522873084649340146404684771401375360000 = L 8 := by norm_num [L,U,V,profile,Nat.choose]

end MOthree.Mark
end

noncomputable section
namespace MOthree.Mark

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def y9 : ℕ → Row
  | 0 => [354390473052,-157500000000,-5325600000000,330750000000,283500000000,-13516650000000,4518675000000,-11368350000000,-36722700000000,-19063800000000,-8051400000000,-100285500000000,-33881400000000,-43293600000000,-28767900000000,-3592181250000,44485875000000,57553650000000,58263187500000,395970750000000,472153500000000,370715625000000,1585127250000000,2654032500000000,1464737400000000,1043683593750000,4333533750000000,5759743500000000,4907448000000000,1513556100000000]
  | 1 => [178691322096,-315000000000,-1344000000000,1323000000000,-5670000000000,-5229000000000,-3748500000000,-12285000000000,-25704000000000,-13608000000000,-9292500000000,-47334000000000,-50778000000000,-43596000000000,-16338000000000,685125000000,23152500000000,30555000000000,56621250000000,419265000000000,242424000000000,457537500000000,1376235000000000,2107350000000000,996660000000000,688865625000000,3104325000000000,4950540000000000,3933720000000000,1226862000000000]
  | 2 => [-335366563392,0,2822400000000,-5670000000000,-3024000000000,4989600000000,-10357200000000,-30693600000000,-16027200000000,-604800000000,-2192400000000,8568000000000,-74390400000000,-49593600000000,-5342400000000,2438100000000,1134000000000,-3477600000000,247401000000000,179172000000000,36288000000000,463050000000000,1920996000000000,1519560000000000,280022400000000,229162500000000,1636740000000000,4427136000000000,3453408000000000,943185600000000]
  | 3 => [-23113800384,-18000000000,172000000000,396000000000,-324000000000,-120000000000,-552000000000,720000000000,504000000000,-288000000000,-2211000000000,5152000000000,-2730000000000,-840000000000,904000000000,463500000000,-1170000000000,1164000000000,5505000000000,-3720000000000,5070000000000,-9750000000000,-4020000000000,-21240000000000,1824000000000,13687500000000,-19800000000000,-1470000000000,-28200000000000,8736000000000]
  | 4 => [-301947244224,144000000000,205600000000,-36000000000,-216000000000,362400000000,175200000000,309600000000,2383200000000,604800000000,-2223600000000,7900000000000,398400000000,333600000000,1470400000000,1400400000000,-3384000000000,-1478400000000,10464000000000,-22872000000000,-4020000000000,-28200000000000,-69216000000000,-128160000000000,-57158400000000,-10050000000000,-201240000000000,-192396000000000,-237648000000000,-29769600000000]
  | 5 => [57867495552,-36000000000,-63600000000,216000000000,-432000000000,-338400000000,316800000000,-831600000000,-43200000000,-820800000000,-1148400000000,-1680000000000,-230400000000,-2973600000000,-254400000000,-59400000000,864000000000,3254400000000,3906000000000,13032000000000,13752000000000,7200000000000,45936000000000,60480000000000,45734400000000,36675000000000,122040000000000,158616000000000,138528000000000,48585600000000]
  | 6 => [-369889260000,108000000000,486400000000,-198000000000,-108000000000,-404400000000,-298200000000,1292400000000,6184800000000,-1684800000000,-2414400000000,8332000000000,-2150400000000,3638400000000,865600000000,2489850000000,-7191000000000,2204400000000,24058500000000,-35238000000000,10020000000000,-59925000000000,-76074000000000,-183780000000000,-45105600000000,27581250000000,-250110000000000,-198444000000000,-314112000000000,-12986400000000]
  | 7 => [96937849728,-108000000000,280800000000,0,-756000000000,-280800000000,-572400000000,280800000000,-86400000000,-1749600000000,-1414800000000,-756000000000,-4168800000000,-2419200000000,-604800000000,-105300000000,3078000000000,3088800000000,4347000000000,25164000000000,16200000000000,25650000000000,62532000000000,98280000000000,53308800000000,43537500000000,181980000000000,234792000000000,219456000000000,76507200000000]
  | 8 => [-70896056256,0,172800000000,-486000000000,-108000000000,205200000000,237600000000,1252800000000,-86400000000,-129600000000,-388800000000,1080000000000,-928800000000,1900800000000,-388800000000,502200000000,-972000000000,172800000000,4752000000000,-5076000000000,1674000000000,-8100000000000,-14688000000000,-32400000000000,-10627200000000,4725000000000,-44820000000000,-32778000000000,-53784000000000,907200000000]
  | 9 => [17410883985,30375000000,-98550000000,-15187500000,30375000000,-71887500000,126056250000,-9112500000,-321975000000,68850000000,-46575000000,-448875000000,-299700000000,380700000000,-363825000000,-23160937500,-129093750000,618637500000,477140625000,815062500000,2116125000000,-1075781250000,6596437500000,6834375000000,7731450000000,5584570312500,15415312500000,19328625000000,15714000000000,4833675000000]
  | 10 => [20492774334,25312500000,-118462500000,0,-45562500000,-3037500000,104793750000,-133650000000,-100237500000,-400950000000,-99225000000,-926437500000,-154912500000,-427275000000,-139725000000,-92264062500,68343750000,1066162500000,444234375000,3052687500000,3827250000000,569531250000,14625562500000,18680625000000,15418350000000,10109179687500,37133437500000,44469000000000,40459500000000,11099025000000]
  | 11 => [-20209154292,-20250000000,43200000000,-60750000000,121500000000,64800000000,-109350000000,340200000000,-48600000000,129600000000,-36450000000,877500000000,-178200000000,421200000000,172800000000,85050000000,-243000000000,-550800000000,40500000000,-2754000000000,-2106000000000,-2025000000000,-9882000000000,-14580000000000,-9460800000000,-5568750000000,-26730000000000,-30942000000000,-30456000000000,-7711200000000]
  | 12 => [-25431725763,15187500000,-3375000000,-15187500000,30375000000,25312500000,68343750000,45562500000,151875000000,141750000000,-63281250000,624375000000,-20250000000,526500000000,16875000000,104414062500,-493593750000,-207562500000,537890625000,-3315937500000,-1042875000000,-4113281250000,-8226562500000,-15035625000000,-6459750000000,-2768554687500,-24679687500000,-27084375000000,-29970000000000,-6733125000000]
  | 13 => [-9043025616,15187500000,-109050000000,-57375000000,20250000000,-92700000000,121275000000,-152550000000,-35100000000,-76275000000,-48543750000,-1000500000000,187425000000,-175050000000,-446325000000,104878125000,119812500000,865575000000,2190656250000,2842875000000,4082625000000,998437500000,9192375000000,9888750000000,9578700000000,10972265625000,23979375000000,37294875000000,27301500000000,14386050000000]
  | 14 => [52787014488,15187500000,-100650000000,37125000000,20250000000,-363600000000,48825000000,55350000000,-564300000000,-492075000000,-854943750000,-664500000000,-1311975000000,-880650000000,-412725000000,-20334375000,72562500000,2648475000000,3143531250000,7032375000000,10382625000000,604687500000,31840875000000,37293750000000,34199100000000,27608203125000,80206875000000,105460875000000,87529500000000,31408650000000]
  | 15 => [-7985685294,-30375000000,-3600000000,-10125000000,-70875000000,-76275000000,-117450000000,12150000000,-178200000000,9450000000,-120150000000,-397125000000,-349650000000,-426600000000,-297900000000,30881250000,779625000000,268650000000,1034437500000,5089500000000,2372625000000,6496875000000,8822250000000,15997500000000,5972400000000,6475781250000,28552500000000,39180375000000,36760500000000,14817600000000]
  | 16 => [-7511539860,0,28687500000,-30375000000,106312500000,-55687500000,-7593750000,182250000000,-15187500000,101250000000,-134156250000,615937500000,-146812500000,293625000000,84375000000,77835937500,-417656250000,-35437500000,525234375000,-2455312500000,-384750000000,-3480468750000,-5138437500000,-10479375000000,-3503250000000,-1028320312500,-16326562500000,-17415000000000,-20452500000000,-4323375000000]
  | 17 => [12753030960,0,-90000000000,-70875000000,-40500000000,-175500000000,-40500000000,0,-324000000000,-108000000000,-37125000000,-1332000000000,-297000000000,-540000000000,-522000000000,-25312500000,810000000000,945000000000,1333125000000,6952500000000,4792500000000,6750000000000,17955000000000,27540000000000,15660000000000,12867187500000,51637500000000,66892500000000,61830000000000,21735000000000]
  | 18 => [2057064660,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 19 => [5938502769,0,-16200000000,-15187500000,30375000000,-39487500000,132131250000,-142762500000,139725000000,-109350000000,-39487500000,-192375000000,97200000000,24300000000,-34425000000,19364062500,-250593750000,343237500000,497390625000,-561937500000,1063125000000,-2088281250000,1655437500000,-455625000000,3001050000000,2800195312500,2050312500000,3857625000000,486000000000,978075000000]
  | 20 => [-4925898684,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 21 => [-312625656,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 22 => [2096711568,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 23 => [533766996,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 24 => [-4055640624,0,12600000000,0,0,18900000000,-14175000000,28350000000,56700000000,37800000000,-4725000000,220500000000,18900000000,75600000000,50400000000,24806250000,-70875000000,-160650000000,11812500000,-803250000000,-614250000000,-590625000000,-2882250000000,-4252500000000,-2759400000000,-1624218750000,-7796250000000,-9024750000000,-8883000000000,-2249100000000]
  | 25 => [-334679688,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | _ => []
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def d9 : ℤ := 2268000000000
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def z9_0 : Row := [-170100000000000,-217728000000000,979776000000000,0,163296000000000,1143072000000000,-870912000000000,653184000000000,1632960000000000,2939328000000000,2973348000000000,6205248000000000,4082400000000000,3919104000000000,2286144000000000,183708000000000,0,-12737088000000000,-14084280000000000,-31842720000000000,-48988800000000000,0,-151865280000000000,-176359680000000000,-164602368000000000,-130126500000000000,-379663200000000000,-494786880000000000,-411505920000000000,-144027072000000000]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def z9_1 : Row := [-6804000000000,27216000000000,-163296000000000,0,-20412000000000,-265356000000000,108864000000000,-81648000000000,-204120000000000,-530712000000000,-843696000000000,-877716000000000,-816480000000000,-898128000000000,-571536000000000,183708000000000,0,2694384000000000,5205060000000000,6735960000000000,11451132000000000,0,28168560000000000,29393280000000000,30862944000000000,30618000000000000,70421400000000000,103182660000000000,77157360000000000,36006768000000000]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def z9_2 : Row := [0,-88452000000000,-13608000000000,0,-163296000000000,-81648000000000,-251748000000000,-40824000000000,-408240000000000,-217728000000000,-285768000000000,-1034208000000000,-816480000000000,-1197504000000000,-544320000000000,0,1837080000000000,734832000000000,1837080000000000,12247200000000000,5633712000000000,15309000000000000,23269680000000000,41640480000000000,16656192000000000,15309000000000000,73483200000000000,96752880000000000,93078720000000000,34292160000000000]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def q9 : Row := [1955756,-651538,484041,989785,368706,-373127,874863,-228628,348625,500300,-66985,11740,-30300,583640,10847,-55522,-24733,205991,90700,101017,-217191,-13784,92448,23535,125710,-14757]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma centered9 : closeCheck 6147609978718 (-15453012793615) 44233834585536752000591619975253171270169602469708289000000 8529457797941137706804385067639875584570974956355285446240 d9 y9 q9 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma positive9 : positive_test q9 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma stationary9_0 (u v l : ℝ) (h : station 9 u v l) :
    dot z9_0 (powerSeq u v l) = 0 := by
  have he := station_coeff h (2268000000000+(3024000000000)*u+(-9072000000000)*v) (-1512000000000+(-2268000000000)*u+(0)*v) (604800000000+(-1663200000000)*u+(-2721600000000)*v)
  norm_num [z9_0,dot,sh,powerSeq,profile,dsum,Nat.choose] at he ⊢
  linear_combination he

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma stationary9_1 (u v l : ℝ) (h : station 9 u v l) :
    dot z9_1 (powerSeq u v l) = 0 := by
  have he := station_coeff h (0+(-378000000000)*u+(1134000000000)*v) (189000000000+(283500000000)*u+(283500000000)*v) (-75600000000+(491400000000)*u+(340200000000)*v)
  norm_num [z9_1,dot,sh,powerSeq,profile,dsum,Nat.choose] at he ⊢
  linear_combination he

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma stationary9_2 (u v l : ℝ) (h : station 9 u v l) :
    dot z9_2 (powerSeq u v l) = 0 := by
  have he := station_coeff h (0+(756000000000)*u+(0)*v) (0+(378000000000)*u+(378000000000)*v) (151200000000+(151200000000)*u+(453600000000)*v)
  norm_num [z9_2,dot,sh,powerSeq,profile,dsum,Nat.choose] at he ⊢
  linear_combination he
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma ratio9 : (8529457797941137706804385067639875584570974956355285446240:ℝ) / 44233834585536752000591619975253171270169602469708289000000 = L 9 := by norm_num [L,U,V,profile,Nat.choose]

end MOthree.Mark
end

noncomputable section
namespace MOthree.Mark

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def y10 : ℕ → Row
  | 0 => [325017966900480,-47040000000000,-1632960000000000,47040000000000,117600000000000,-3743040000000000,1807680000000000,-4196640000000000,-12673920000000000,-6740160000000000,-6930840000000000,-45884160000000000,-12290880000000000,-16403520000000000,-10849440000000000,-2394000000000000,17068800000000000,20005440000000000,23563680000000000,176084160000000000,163262400000000000,215066880000000000,895876800000000000,1229343360000000000,635228160000000000,942505200000000000,3117764160000000000,3460309440000000000,2670366720000000000,697132800000000000]
  | 1 => [89657876495040,-58800000000000,-463680000000000,258720000000000,-1223040000000000,-1354080000000000,-1107120000000000,-3239040000000000,-8148000000000000,-3699360000000000,-5391120000000000,-21201600000000000,-17693760000000000,-13140960000000000,-5342400000000000,-168000000000000,6888000000000000,9508800000000000,23553600000000000,146489280000000000,73893120000000000,229037760000000000,634804800000000000,855375360000000000,357127680000000000,560528640000000000,2006867520000000000,2603569920000000000,1806712320000000000,483571200000000000]
  | 2 => [-172802368220160,0,806400000000000,-1223040000000000,-658560000000000,1397760000000000,-3729600000000000,-9024960000000000,-1868160000000000,1075200000000000,-275520000000000,2130240000000000,-25455360000000000,-13305600000000000,537600000000000,1125600000000000,-873600000000000,-4273920000000000,82541760000000000,32040960000000000,-4287360000000000,243008640000000000,723851520000000000,414516480000000000,5644800000000000,112825440000000000,879459840000000000,2051226240000000000,1197073920000000000,253639680000000000]
  | 3 => [-24447162725181,-8268750000000,84275100000000,85664250000000,-66150000000000,16603650000000,-244909350000000,403250400000000,229672800000000,96005700000000,-599649750000000,2661567300000000,-946937250000000,187998300000000,436237200000000,207159750000000,-541107000000000,-311875200000000,1735379100000000,-4615153200000000,-876619800000000,-6817948200000000,-18233056800000000,-27105094800000000,-11947924800000000,-11022905250000000,-68335066800000000,-59268547800000000,-60085368000000000,-7833571200000000]
  | 4 => [-79677560991798,26460000000000,88773300000000,-9261000000000,-42997500000000,122906700000000,-1234800000000,140105700000000,805442400000000,357915600000000,-381685500000000,3428730900000000,372424500000000,339746400000000,645447600000000,466578000000000,-1153656000000000,-1066161600000000,3246112800000000,-11043345600000000,-3440858400000000,-14536065600000000,-46956974400000000,-65701238400000000,-32238158400000000,-33172902000000000,-169943054400000000,-153532562400000000,-148398264000000000,-22661049600000000]
  | 5 => [2275320363120,-6615000000000,9733500000000,52920000000000,-115762500000000,-26743500000000,44919000000000,-141088500000000,81648000000000,-126378000000000,-439425000000000,155515500000000,-185692500000000,-636552000000000,65142000000000,20160000000000,117180000000000,465948000000000,1331316000000000,2194668000000000,2303532000000000,1476468000000000,9160452000000000,9504432000000000,7193592000000000,13573980000000000,30434292000000000,38054772000000000,26830440000000000,10428768000000000]
  | 6 => [-100050394645404,19845000000000,165866400000000,-34398000000000,-26460000000000,-31676400000000,-145013400000000,417765600000000,1862179200000000,-230605200000000,-392836500000000,3850207200000000,-167454000000000,1472461200000000,461260800000000,770049000000000,-2368548000000000,-183052800000000,8046032400000000,-16655284800000000,403552800000000,-29843704800000000,-54008035200000000,-92353867200000000,-30878467200000000,-20872971000000000,-221711515200000000,-178142479200000000,-198746352000000000,-18718156800000000]
  | 7 => [-2880951876180,-19845000000000,97713000000000,6615000000000,-191835000000000,24192000000000,-189693000000000,161217000000000,176904000000000,-243684000000000,-419580000000000,602469000000000,-929880000000000,-382536000000000,71316000000000,62055000000000,540540000000000,76104000000000,1561518000000000,3903984000000000,1520316000000000,6810804000000000,5493096000000000,10467576000000000,1982736000000000,9823275000000000,30100896000000000,38277036000000000,30164400000000000,12305664000000000]
  | 8 => [-12093283510560,0,34020000000000,-105840000000000,-26460000000000,44415000000000,117180000000000,166320000000000,-37800000000000,-7560000000000,-121432500000000,226800000000000,-40635000000000,272160000000000,-83160000000000,108675000000000,-189000000000000,86940000000000,1506330000000000,-1024380000000000,759780000000000,-2381400000000000,-3942540000000000,-7885080000000000,-2010960000000000,1726515000000000,-16590420000000000,-8387820000000000,-14500080000000000,1693440000000000]
  | 9 => [3814053991650,5512500000000,-19530000000000,-2756250000000,5512500000000,-15513750000000,31342500000000,-9607500000000,-74340000000000,1890000000000,-32484375000000,-151515000000000,-73631250000000,64260000000000,-89460000000000,-11550000000000,-18900000000000,167160000000000,153720000000000,372960000000000,619290000000000,-238140000000000,3192840000000000,2928240000000000,2766540000000000,3770550000000000,9102240000000000,10138590000000000,7452900000000000,2128560000000000]
  | 10 => [3690660600900,4593750000000,-20763750000000,0,-8268750000000,551250000000,23213750000000,-28848750000000,-19110000000000,-84402500000000,-54665625000000,-224603750000000,-39506250000000,-98122500000000,-33565000000000,-22356250000000,11025000000000,228340000000000,154717500000000,759990000000000,860685000000000,138915000000000,4980360000000000,5134710000000000,4088560000000000,5498718750000000,15218910000000000,16325085000000000,12759600000000000,3320240000000000]
  | 11 => [-1900602118800,-3675000000000,4200000000000,-11025000000000,22050000000000,6300000000000,-16975000000000,55650000000000,-21000000000000,15400000000000,4200000000000,130900000000000,-33600000000000,63000000000000,22400000000000,11375000000000,-31500000000000,-64400000000000,-1050000000000,-407400000000000,-254100000000000,-396900000000000,-1881600000000000,-2322600000000000,-1391600000000000,-1819125000000000,-6438600000000000,-6512100000000000,-5586000000000000,-1254400000000000]
  | 12 => [-2239557378975,2756250000000,-4567500000000,-2756250000000,5512500000000,-1338750000000,20711250000000,-157500000000,10710000000000,14490000000000,-13387500000000,82372500000000,-16931250000000,95760000000000,-17010000000000,14043750000000,-89775000000000,22260000000000,151357500000000,-543690000000000,47565000000000,-1131165000000000,-1040760000000000,-2297610000000000,-364560000000000,-322481250000000,-5384610000000000,-4513635000000000,-5115600000000000,-693840000000000]
  | 13 => [-155530881915,2756250000000,-22191000000000,-10342500000000,3675000000000,-26146500000000,35427250000000,-55539000000000,-11748000000000,-24824500000000,-40243125000000,-332593000000000,61597500000000,-79615500000000,-118352000000000,16221250000000,46995000000000,238832000000000,751756500000000,1036062000000000,1197393000000000,592137000000000,4364388000000000,4302018000000000,3493868000000000,6896846250000000,14277438000000000,18557973000000000,12586980000000000,5310592000000000]
  | 14 => [9271554073365,2756250000000,-19599000000000,6667500000000,3675000000000,-73288500000000,9075250000000,19629000000000,-133572000000000,-117380500000000,-299038125000000,-197377000000000,-357172500000000,-228979500000000,-104528000000000,-14558750000000,27555000000000,622448000000000,1068628500000000,2054718000000000,2628177000000000,347193000000000,12093732000000000,11759202000000000,10043852000000000,15776066250000000,36975582000000000,43433397000000000,31366020000000000,10463488000000000]
  | 15 => [14402262000,-5512500000000,-3360000000000,-1837500000000,-18375000000000,-17902500000000,-22802500000000,-5565000000000,-47880000000000,-8645000000000,-55912500000000,-189980000000000,-98437500000000,-133455000000000,-76720000000000,87500000000,208950000000000,95620000000000,401415000000000,1707720000000000,725130000000000,2632770000000000,4077780000000000,6282780000000000,2348080000000000,5043937500000000,17498880000000000,19667130000000000,16405200000000000,5119520000000000]
  | 16 => [71095551975,0,1811250000000,-5512500000000,19293750000000,-15198750000000,4095000000000,24963750000000,-10710000000000,2047500000000,-33468750000000,80246250000000,-32681250000000,31027500000000,5985000000000,8925000000000,-75600000000000,51240000000000,151830000000000,-360360000000000,161910000000000,-952560000000000,-194040000000000,-1252440000000000,261660000000000,496125000000000,-2487240000000000,-1583190000000000,-2601900000000000,-129360000000000]
  | 17 => [5526335236800,0,-22680000000000,-18375000000000,-7350000000000,-41370000000000,-4620000000000,-3570000000000,-110040000000000,-53760000000000,-60900000000000,-521640000000000,-108150000000000,-181440000000000,-150360000000000,-24675000000000,243600000000000,303660000000000,505470000000000,2567460000000000,1519140000000000,3069360000000000,9028740000000000,11718840000000000,6279840000000000,10286325000000000,33224940000000000,36194340000000000,29752800000000000,8420160000000000]
  | 18 => [210781947600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 19 => [490723543800,0,-2205000000000,-2756250000000,5512500000000,-6063750000000,27930000000000,-25357500000000,26460000000000,-19110000000000,-17915625000000,-10290000000000,8268750000000,26460000000000,-11760000000000,5512500000000,-66150000000000,70560000000000,152145000000000,-238140000000000,238140000000000,-833490000000000,370440000000000,-555660000000000,679140000000000,1041862500000000,-555660000000000,370440000000000,-926100000000000,246960000000000]
  | 20 => [-632668125600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 21 => [-36070272000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 22 => [225961520400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 23 => [51831435600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 24 => [-442558922400,0,1260000000000,0,0,1890000000000,-1785000000000,3465000000000,6930000000000,4620000000000,2362500000000,32655000000000,3150000000000,10080000000000,6720000000000,3412500000000,-9450000000000,-19320000000000,-315000000000,-122220000000000,-76230000000000,-119070000000000,-564480000000000,-696780000000000,-417480000000000,-545737500000000,-1931580000000000,-1953630000000000,-1675800000000000,-376320000000000]
  | 25 => [-14970538800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | _ => []
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def d10 : ℤ := 529200000000000
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def z10_0 : Row := [-41277600000000000,-50803200000000000,228614400000000000,0,38102400000000000,304819200000000000,-254016000000000000,190512000000000000,457228800000000000,838252800000000000,1451066400000000000,2032128000000000000,1371686400000000000,1295481600000000000,711244800000000000,95256000000000000,0,-3734035200000000000,-6134486400000000000,-11202105600000000000,-15469574400000000000,0,-70946668800000000000,-67212633600000000000,-59744563200000000000,-92417371200000000000,-212840006400000000000,-250180358400000000000,-179233689600000000000,-59744563200000000000]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def z10_1 : Row := [-1587600000000000,6350400000000000,-39690000000000000,0,-4762800000000000,-71442000000000000,31752000000000000,-23814000000000000,-57153600000000000,-149234400000000000,-373086000000000000,-287355600000000000,-271479600000000000,-295293600000000000,-177811200000000000,47628000000000000,0,800150400000000000,2267092800000000000,2400451200000000000,3734035200000000000,0,13069123200000000000,11202105600000000000,11202105600000000000,21003948000000000000,39207369600000000000,52276492800000000000,33606316800000000000,14936140800000000000]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def z10_2 : Row := [0,-22226400000000000,-3175200000000000,0,-47628000000000000,-19051200000000000,-73029600000000000,-9525600000000000,-114307200000000000,-50803200000000000,-158760000000000000,-396900000000000000,-285768000000000000,-381024000000000000,-152409600000000000,0,571536000000000000,190512000000000000,952560000000000000,4457980800000000000,1676505600000000000,7201353600000000000,9868521600000000000,16003008000000000000,5334336000000000000,12002256000000000000,44008272000000000000,49075891200000000000,41607820800000000000,12802406400000000000]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def q10 : Row := [806114,-156681,229920,545170,522923,-165528,1024639,-231739,185920,317904,-60601,7094,3090,403528,-63068,-28314,-22893,102892,39830,57011,-119552,-6816,42699,9794,45483,-2829]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma centered10 : closeCheck 4226745394316 (-12766425860075) 57926349163504720948151753846255810690704111272697999540224 8759657785993359215642171157287489203871068839581839192128 d10 y10 q10 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma positive10 : positive_test q10 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma stationary10_0 (u v l : ℝ) (h : station 10 u v l) :
    dot z10_0 (powerSeq u v l) = 0 := by
  have he := station_coeff h (529200000000000+(705600000000000)*u+(-2116800000000000)*v) (-302400000000000+(-504000000000000)*u+(-75600000000000)*v) (100800000000000+(-478800000000000)*u+(-504000000000000)*v)
  norm_num [z10_0,dot,sh,powerSeq,profile,dsum,Nat.choose] at he ⊢
  linear_combination he

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma stationary10_1 (u v l : ℝ) (h : station 10 u v l) :
    dot z10_1 (powerSeq u v l) = 0 := by
  have he := station_coeff h (0+(-88200000000000)*u+(264600000000000)*v) (37800000000000+(63000000000000)*u+(75600000000000)*v) (-12600000000000+(126000000000000)*u+(63000000000000)*v)
  norm_num [z10_1,dot,sh,powerSeq,profile,dsum,Nat.choose] at he ⊢
  linear_combination he

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma stationary10_2 (u v l : ℝ) (h : station 10 u v l) :
    dot z10_2 (powerSeq u v l) = 0 := by
  have he := station_coeff h (0+(176400000000000)*u+(0)*v) (0+(100800000000000)*u+(75600000000000)*v) (25200000000000+(50400000000000)*u+(100800000000000)*v)
  norm_num [z10_2,dot,sh,powerSeq,profile,dsum,Nat.choose] at he ⊢
  linear_combination he
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma ratio10 : (8759657785993359215642171157287489203871068839581839192128:ℝ) / 57926349163504720948151753846255810690704111272697999540224 = L 10 := by norm_num [L,U,V,profile,Nat.choose]

end MOthree.Mark
end

noncomputable section
namespace MOthree.Mark

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def y11 : ℕ → Row
  | 0 => [1360276505045568,-137214000000000,-5070146400000000,56133000000000,411642000000000,-10917066600000000,6949443600000000,-15411448800000000,-44145129600000000,-23991422400000000,-46102834800000000,-197913553200000000,-45994311000000000,-63019360800000000,-41194850400000000,-11397582900000000,65368749600000000,70223630400000000,101011957200000000,762790089600000000,574471893600000000,1164752265600000000,4763950329600000000,5557775731200000000,2722645094400000000,7418816697600000000,20168082950400000000,19619885577600000000,13807939622400000000,3178449331200000000]
  | 1 => [435487177052928,-124740000000000,-1703116800000000,548856000000000,-2893968000000000,-4101451200000000,-3065554800000000,-10150509600000000,-27885211200000000,-11970604800000000,-30428729100000000,-97319930400000000,-63243180000000000,-44941881600000000,-19771012800000000,-2196186300000000,23756317200000000,34964344800000000,100577723400000000,561741919200000000,253833703200000000,1156765579200000000,3103568899200000000,3699054374400000000,1433119564800000000,4323052087200000000,12719151244800000000,13971516451200000000,8771291020800000000,2064017894400000000]
  | 2 => [-658568306525184,0,2404512000000000,-2943864000000000,-1596672000000000,4105728000000000,-13737636000000000,-27012744000000000,261360000000000,6028704000000000,1716165000000000,5231160000000000,-90176328000000000,-35826912000000000,7050384000000000,4927725000000000,-6494796000000000,-21427560000000000,287601930000000000,27315288000000000,-50479704000000000,1228971744000000000,2706979968000000000,1090083456000000000,-256531968000000000,448911540000000000,4555283040000000000,9274690656000000000,4055812992000000000,644998464000000000]
  | 3 => [-80036063216640,-27720000000000,270408000000000,206640000000000,-152460000000000,90612000000000,-878692000000000,1529616000000000,758472000000000,561928000000000,-1261789000000000,10654004000000000,-3203820000000000,1377976000000000,1639888000000000,768493000000000,-1980132000000000,-1898008000000000,5509126000000000,-22304072000000000,-6020912000000000,-35282352000000000,-117623072000000000,-138899264000000000,-65912448000000000,-145824392000000000,-517527808000000000,-427522592000000000,-360302208000000000,-53097984000000000]
  | 4 => [-216985409792640,55440000000000,287880000000000,-25200000000000,-97020000000000,368820000000000,-98360000000000,500280000000000,2636040000000000,1413800000000000,247810000000000,13466380000000000,1816020000000000,1593800000000000,2480000000000000,1594010000000000,-3927000000000000,-4418960000000000,10321220000000000,-46525360000000000,-14464480000000000,-69972000000000000,-253946560000000000,-292942720000000000,-144695040000000000,-322173040000000000,-1098728960000000000,-919468480000000000,-763472640000000000,-117642240000000000]
  | 5 => [-14625751203360,-13860000000000,68970000000000,138600000000000,-318780000000000,23760000000000,33770000000000,-214170000000000,430980000000000,-137720000000000,-1378382500000000,2322980000000000,-855360000000000,-1373240000000000,530200000000000,172727500000000,25410000000000,441980000000000,4555705000000000,1747900000000000,3399220000000000,452760000000000,3480400000000000,-529760000000000,3030720000000000,26335540000000000,13539680000000000,41900320000000000,12270720000000000,17202240000000000]
  | 6 => [-280539082373760,41580000000000,505848000000000,-67410000000000,-69300000000000,18522000000000,-573412000000000,1398936000000000,5736192000000000,-219632000000000,527996000000000,15775004000000000,534870000000000,5605096000000000,1862728000000000,2524753000000000,-7981512000000000,-2051728000000000,27841996000000000,-70307552000000000,-2501912000000000,-142216032000000000,-298569152000000000,-411926144000000000,-146915328000000000,-305484032000000000,-1471640128000000000,-1112055392000000000,-1036629888000000000,-107581824000000000]
  | 7 => [-52326478749600,-41580000000000,309804000000000,27720000000000,-512820000000000,222156000000000,-645326000000000,691548000000000,939576000000000,-182116000000000,-776979500000000,4463932000000000,-2126520000000000,-346852000000000,834944000000000,450906500000000,797874000000000,-1482404000000000,5423033000000000,1122044000000000,-2311276000000000,14216664000000000,-49259056000000000,-34848352000000000,-36826944000000000,-46528636000000000,-129756704000000000,-94664416000000000,-76669824000000000,-1121472000000000]
  | 8 => [-32838549978960,0,92928000000000,-256410000000000,-69300000000000,132462000000000,409508000000000,191136000000000,-5808000000000,97768000000000,-352759000000000,1217084000000000,216810000000000,461296000000000,-57992000000000,317383000000000,-538692000000000,10472000000000,5057206000000000,-4223912000000000,1632928000000000,-9598512000000000,-23489312000000000,-33475904000000000,-11561088000000000,-10654952000000000,-111008128000000000,-65401952000000000,-75723648000000000,1748736000000000]
  | 9 => [7975839615480,11434500000000,-42253200000000,-5717250000000,11434500000000,-34793550000000,81711300000000,-34412400000000,-183169800000000,-15391200000000,-160101150000000,-473243100000000,-198470250000000,119862600000000,-235369200000000,-40029825000000,-33541200000000,455347200000000,524970600000000,1328434800000000,1769479800000000,-597643200000000,13449004800000000,10716921600000000,9318355200000000,22062994800000000,45278587200000000,46105936800000000,30418819200000000,8248521600000000]
  | 10 => [7901100084042,9528750000000,-42198750000000,0,-17151750000000,2450250000000,57081750000000,-69968250000000,-42743250000000,-200013000000000,-230346187500000,-602307750000000,-111078000000000,-255007500000000,-91113000000000,-60144562500000,20963250000000,557749500000000,539009625000000,2117923500000000,2176729500000000,373527000000000,17954706000000000,15500100000000000,12013848000000000,28699324500000000,63962052000000000,63098112000000000,43420608000000000,10898712000000000]
  | 11 => [-2621702290680,-7623000000000,5227200000000,-22869000000000,45738000000000,7840800000000,-31798800000000,108464400000000,-57499200000000,22651200000000,23794650000000,233481600000000,-71874000000000,114998400000000,35719200000000,18567450000000,-50311800000000,-94525200000000,-12959100000000,-728758800000000,-375922800000000,-896464800000000,-4159108800000000,-4415241600000000,-2488147200000000,-6125842800000000,-17246275200000000,-15685084800000000,-12001651200000000,-2446329600000000]
  | 12 => [-1750575663144,5717250000000,-14483700000000,-5717250000000,11434500000000,-10291050000000,59522925000000,-15627150000000,-8385300000000,9655800000000,-59062368750000,90586650000000,-68607000000000,197181600000000,-78008700000000,17993456250000,-190765575000000,159955950000000,484473412500000,-948936450000000,594721050000000,-3399095700000000,451789800000000,-3080708400000000,1542895200000000,2919736050000000,-8616022800000000,-2909953200000000,-7086340800000000,603741600000000]
  | 13 => [737826149115,5717250000000,-48265800000000,-21353062500000,7623000000000,-69323512500000,99432575000000,-168731475000000,-27778575000000,-69079175000000,-213282850000000,-1028852275000000,183304687500000,-265118975000000,-326004800000000,29771293750000,146615700000000,653298800000000,2705545150000000,3446142700000000,3488093950000000,2612425200000000,17917715200000000,15591822400000000,11636116800000000,38755878700000000,70549278800000000,81965468200000000,50323072800000000,18979250400000000]
  | 14 => [19135824291045,5717250000000,-42919800000000,13730062500000,7623000000000,-166553887500000,20133575000000,59141775000000,-343860825000000,-303189425000000,-1069923662500000,-626343025000000,-1024557187500000,-654263225000000,-289473800000000,-58437706250000,95160450000000,1616915300000000,3783766525000000,6411836200000000,7235639950000000,1695586200000000,46844921200000000,39017994400000000,31544620800000000,85973087200000000,169043982800000000,181620254200000000,116634856800000000,36685202400000000]
  | 15 => [2159630939664,-11434500000000,-10744800000000,-3811500000000,-49549500000000,-42797700000000,-50251300000000,-27297600000000,-130825200000000,-38937800000000,-259920100000000,-709894900000000,-295663500000000,-408326600000000,-210636800000000,-13709300000000,592561200000000,293400800000000,1587447400000000,5713523200000000,2152493200000000,10558363200000000,17300483200000000,23163078400000000,8326348800000000,32637959200000000,92226780800000000,90298331200000000,67928044800000000,17835206400000000]
  | 16 => [1779038832186,0,-381150000000,-11434500000000,40020750000000,-37733850000000,18993975000000,37352700000000,-33922350000000,-26426400000000,-117410081250000,89697300000000,-85758750000000,17024700000000,-7368900000000,7162443750000,-161417025000000,215095650000000,492032887500000,-523827150000000,814009350000000,-2876157900000000,2877936600000000,-505150800000000,2994314400000000,6493144350000000,1444304400000000,6239679600000000,-85377600000000,2030767200000000]
  | 17 => [16574208102144,0,-56918400000000,-49549500000000,-15246000000000,-100623600000000,-1863400000000,-17278800000000,-339477600000000,-185662400000000,-391652800000000,-1861367200000000,-365904000000000,-588156800000000,-449926400000000,-104350400000000,743496600000000,922552400000000,1982064700000000,9109315600000000,4626991600000000,13247757600000000,40592305600000000,45515747200000000,23108870400000000,68446747600000000,181816342400000000,175062025600000000,129546278400000000,31760467200000000]
  | 18 => [115948574280,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 19 => [990987342840,0,-5009400000000,-5717250000000,11434500000000,-13231350000000,68588850000000,-56301300000000,47480400000000,-44576400000000,-67985362500000,-2686200000000,-7350750000000,85450200000000,-45665400000000,11030662500000,-171898650000000,195402900000000,489333075000000,-675651900000000,735692100000000,-3062921400000000,2011455600000000,-1424992800000000,2475950400000000,5216927100000000,-2148669600000000,2971953600000000,-2585721600000000,1521115200000000]
  | 20 => [-1013391252720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 21 => [-23292076500,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 22 => [312094615140,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 23 => [66004050420,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 24 => [-601168249440,0,1633500000000,0,0,2450250000000,-2790562500000,5308875000000,10617750000000,7078500000000,9818015625000,58669875000000,6125625000000,16879500000000,11162250000000,5802328125000,-15722437500000,-29539125000000,-4049718750000,-227737125000000,-117475875000000,-280145250000000,-1299721500000000,-1379763000000000,-777546000000000,-1914325875000000,-5389461000000000,-4901589000000000,-3750516000000000,-764478000000000]
  | 25 => [-5697125280,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | _ => []
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def d11 : ℤ := 1372140000000000
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def z11_0 : Row := [-111143340000000000,-131725440000000000,592764480000000000,0,98794080000000000,889146720000000000,-790352640000000000,592764480000000000,1383117120000000000,2568646080000000000,6701531760000000000,7014379680000000000,4840909920000000000,4544527680000000000,2371057920000000000,407525580000000000,0,-11855289600000000000,-26970783840000000000,-41493513600000000000,-52163274240000000000,0,-331948108800000000000,-265558487040000000000,-227621560320000000000,-609954649920000000000,-1161818380800000000000,-1261402813440000000000,-796675461120000000000,-256074255360000000000]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def z11_1 : Row := [-4116420000000000,16465680000000000,-107026920000000000,0,-12349260000000000,-209937420000000000,98794080000000000,-74095560000000000,-172889640000000000,-452806200000000000,-1630102320000000000,-992057220000000000,-950893020000000000,-1029105000000000000,-592764480000000000,135841860000000000,0,2568646080000000000,10027599120000000000,8990261280000000000,12991421520000000000,0,60857153280000000000,44259747840000000000,42679042560000000000,135545477760000000000,213000036480000000000,264175369920000000000,149376648960000000000,64018563840000000000]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def z11_2 : Row := [0,-61746300000000000,-8232840000000000,0,-148191120000000000,-49397040000000000,-226403100000000000,-24698520000000000,-345779280000000000,-131725440000000000,-802701900000000000,-1531308240000000000,-1037337840000000000,-1284323040000000000,-461039040000000000,0,1901786040000000000,543367440000000000,4754465100000000000,16943184720000000000,5384277360000000000,33886369440000000000,42876630720000000000,63623387520000000000,18178110720000000000,84715923600000000000,251727315840000000000,246194847360000000000,188103928320000000000,49792216320000000000]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def q11 : Row := [291359,16880,140211,730934,677223,-52385,989958,-167636,59254,164203,-47292,-16476,7974,264402,-92344,-11530,-26817,45559,8450,34584,-73855,-1698,22745,4810,20992,-415]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma centered11 : closeCheck 3053056418254 (-10757168430704) 73531341523985335616294917182422404089383530718309600430336 9020845534318894476791364468266452433681585956580078303424 d11 y11 q11 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma positive11 : positive_test q11 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma stationary11_0 (u v l : ℝ) (h : station 11 u v l) :
    dot z11_0 (powerSeq u v l) = 0 := by
  have he := station_coeff h (1372140000000000+(1829520000000000)*u+(-5488560000000000)*v) (-686070000000000+(-1257795000000000)*u+(-343035000000000)*v) (196020000000000+(-1404810000000000)*u+(-1078110000000000)*v)
  norm_num [z11_0,dot,sh,powerSeq,profile,dsum,Nat.choose] at he ⊢
  linear_combination he

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma stationary11_1 (u v l : ℝ) (h : station 11 u v l) :
    dot z11_1 (powerSeq u v l) = 0 := by
  have he := station_coeff h (0+(-228690000000000)*u+(686070000000000)*v) (85758750000000+(157224375000000)*u+(214396875000000)*v) (-24502500000000+(347118750000000)*u+(134763750000000)*v)
  norm_num [z11_1,dot,sh,powerSeq,profile,dsum,Nat.choose] at he ⊢
  linear_combination he

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma stationary11_2 (u v l : ℝ) (h : station 11 u v l) :
    dot z11_2 (powerSeq u v l) = 0 := by
  have he := station_coeff h (0+(457380000000000)*u+(0)*v) (0+(285862500000000)*u+(171517500000000)*v) (49005000000000+(163350000000000)*u+(245025000000000)*v)
  norm_num [z11_2,dot,sh,powerSeq,profile,dsum,Nat.choose] at he ⊢
  linear_combination he
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma ratio11 : (9020845534318894476791364468266452433681585956580078303424:ℝ) / 73531341523985335616294917182422404089383530718309600430336 = L 11 := by norm_num [L,U,V,profile,Nat.choose]

end MOthree.Mark
end

noncomputable section
namespace MOthree.Mark

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def y12 : ℕ → Row
  | 0 => [328345483696200,-26460000000000,-1048680000000000,0,90720000000000,-2162700000000000,1715580000000000,-3694410000000000,-10155780000000000,-5621400000000000,-17317530000000000,-54144180000000000,-11459070000000000,-15946200000000000,-10280250000000000,-3222180000000000,16394400000000000,16306920000000000,28881360000000000,212777280000000000,133259580000000000,393465600000000000,1587800880000000000,1613442240000000000,756750600000000000,3447256320000000000,7925065920000000000,6957517680000000000,4502498400000000000,937615500000000000]
  | 1 => [120049089563160,-18900000000000,-402000000000000,79380000000000,-476280000000000,-863820000000000,-537900000000000,-2267280000000000,-6439680000000000,-2743320000000000,-10800840000000000,-28439160000000000,-15072120000000000,-10714560000000000,-5004600000000000,-879120000000000,5731200000000000,8804880000000000,28448640000000000,146675520000000000,59677920000000000,377049600000000000,1000969920000000000,1062495360000000000,392029200000000000,2027393280000000000,5033076480000000000,4845381120000000000,2802427200000000000,593038800000000000]
  | 2 => [-148876949041920,0,475680000000000,-498960000000000,-272160000000000,804240000000000,-3310080000000000,-5428440000000000,936720000000000,1652640000000000,1160520000000000,277680000000000,-21225960000000000,-6335520000000000,2410320000000000,1324080000000000,-2079360000000000,-5816160000000000,67181760000000000,-10045440000000000,-16291440000000000,397163520000000000,660640320000000000,175461120000000000,-115296480000000000,99256320000000000,1548806400000000000,2718411840000000000,884476800000000000,93780720000000000]
  | 3 => [-16241149043658,-5717250000000,53534250000000,35083125000000,-24948000000000,20270250000000,-196985250000000,351221062500000,156704625000000,147609000000000,-79391812500000,2625517125000000,-709848562500000,405924750000000,384874875000000,180093375000000,-455301000000000,-506756250000000,1156963500000000,-6124734000000000,-1595892375000000,-10927224000000000,-40088317500000000,-40153806000000000,-19174097250000000,-75966660000000000,-204062166000000000,-158266993500000000,-117673479000000000,-17342758125000000]
  | 4 => [-40107665730726,8316000000000,58014000000000,-4677750000000,-15592500000000,71428500000000,-32868000000000,110743875000000,564522750000000,333729000000000,452566125000000,3343502250000000,501818625000000,426739500000000,600707250000000,362414250000000,-883278000000000,-1077961500000000,2177901000000000,-12261348000000000,-3452996250000000,-21198672000000000,-82124361000000000,-81113076000000000,-39658855500000000,-156480984000000000,-413292132000000000,-322772769000000000,-238130442000000000,-35903958750000000]
  | 5 => [-5761996910802,-2079000000000,17935500000000,24948000000000,-59251500000000,15988500000000,-8844000000000,-11484000000000,114246000000000,9636000000000,-236824500000000,841021500000000,-226264500000000,-181599000000000,166485000000000,57321000000000,-53064000000000,-55440000000000,1021284000000000,-699336000000000,159093000000000,-1273536000000000,-7157700000000000,-7208784000000000,-3466584000000000,-8506080000000000,-33724944000000000,-20496564000000000,-18642096000000000,-277695000000000]
  | 6 => [-52902446789808,6237000000000,99099000000000,-9355500000000,-12474000000000,14553000000000,-137907000000000,309251250000000,1179832500000000,19404000000000,610359750000000,4021132500000000,289500750000000,1363131000000000,455647500000000,558211500000000,-1787940000000000,-621621000000000,6440742000000000,-18577944000000000,-766111500000000,-42910560000000000,-97434414000000000,-114112152000000000,-41195385000000000,-166952016000000000,-561379896000000000,-397309374000000000,-325696140000000000,-33757762500000000]
  | 7 => [-15431747088978,-6237000000000,62733000000000,6237000000000,-93555000000000,59796000000000,-144177000000000,174438000000000,249084000000000,45474000000000,51315000000000,1454871000000000,-308385000000000,73326000000000,280632000000000,141966000000000,20592000000000,-562716000000000,1207800000000000,-2065536000000000,-1504998000000000,494208000000000,-30077784000000000,-23047200000000000,-16835148000000000,-52785216000000000,-118334304000000000,-95009112000000000,-65487312000000000,-10029690000000000]
  | 8 => [-6521118666480,0,18546000000000,-43659000000000,-12474000000000,27819000000000,87648000000000,940500000000,26829000000000,42834000000000,-39484500000000,431871000000000,78655500000000,66462000000000,32901000000000,70983000000000,-122760000000000,-65142000000000,1136124000000000,-1365408000000000,128997000000000,-2946240000000000,-9849708000000000,-10725264000000000,-4475790000000000,-13619232000000000,-51183792000000000,-33134508000000000,-28951560000000000,-1522125000000000]
  | 9 => [1174126135806,1701000000000,-6435000000000,-850500000000,1701000000000,-5400000000000,14571000000000,-7121250000000,-31252500000000,-4959000000000,-45141750000000,-96439500000000,-37185750000000,15003000000000,-42790500000000,-8545500000000,-4428000000000,84105000000000,120258000000000,296568000000000,336973500000000,-106272000000000,3556710000000000,2487672000000000,2053917000000000,7808400000000000,13801752000000000,13091382000000000,7817148000000000,2038972500000000]
  | 10 => [1210957678314,1417500000000,-6196500000000,0,-2551500000000,486000000000,9841500000000,-11967750000000,-6925500000000,-33534000000000,-59028750000000,-112752000000000,-21687750000000,-46818000000000,-17374500000000,-11299500000000,2916000000000,96957000000000,123930000000000,414072000000000,387463500000000,69984000000000,4360878000000000,3236760000000000,2456001000000000,9482832000000000,17723448000000000,16363134000000000,10086444000000000,2465842500000000]
  | 11 => [-245929535208,-1134000000000,504000000000,-3402000000000,6804000000000,756000000000,-4410000000000,15498000000000,-9828000000000,2520000000000,5166000000000,30744000000000,-10962000000000,15624000000000,4284000000000,2268000000000,-6048000000000,-10584000000000,-3024000000000,-96768000000000,-41580000000000,-145152000000000,-662256000000000,-616896000000000,-331128000000000,-1378944000000000,-3229632000000000,-2694384000000000,-1868832000000000,-351540000000000]
  | 12 => [63760650255,850500000000,-2655000000000,-850500000000,1701000000000,-2281500000000,11263500000000,-4428000000000,-5454000000000,-1368000000000,-18729000000000,-1089000000000,-16065000000000,28422000000000,-18315000000000,810000000000,-29376000000000,40446000000000,107784000000000,-102600000000000,165456000000000,-705024000000000,824904000000000,-57024000000000,688014000000000,2120256000000000,479520000000000,1977048000000000,108216000000000,588870000000000]
  | 13 => [228101529738,850500000000,-7356500000000,-3165750000000,1134000000000,-12310500000000,18524500000000,-32784375000000,-4143750000000,-12559000000000,-62354125000000,-208628750000000,35277375000000,-55188500000000,-61396250000000,3939750000000,29310000000000,121033500000000,651963000000000,747924000000000,684590250000000,703440000000000,4645089000000000,3588372000000000,2531767500000000,13377816000000000,21394116000000000,22862169000000000,12764970000000000,4467768750000000]
  | 14 => [2834595172788,850500000000,-6641500000000,2031750000000,1134000000000,-26830500000000,3234500000000,11476875000000,-61151250000000,-54029000000000,-253520375000000,-133086250000000,-200053875000000,-129053500000000,-55318750000000,-13632750000000,20730000000000,293128500000000,897153000000000,1359084000000000,1374042750000000,497520000000000,11938419000000000,8700732000000000,6739762500000000,29384136000000000,49743756000000000,49725819000000000,28824750000000000,8646806250000000]
  | 15 => [574499764224,-1701000000000,-2004000000000,-567000000000,-9072000000000,-6975000000000,-7899000000000,-6381000000000,-24102000000000,-8886000000000,-74379000000000,-163230000000000,-60417000000000,-82752000000000,-39714000000000,-4482000000000,114768000000000,57960000000000,411192000000000,1264752000000000,421614000000000,2754432000000000,4647240000000000,5501088000000000,1894968000000000,12450240000000000,29606688000000000,26063208000000000,17908992000000000,4119390000000000]
  | 16 => [458175515391,0,-463500000000,-1701000000000,5953500000000,-6223500000000,4329000000000,3577500000000,-6453000000000,-8271000000000,-30033000000000,-328500000000,-16254000000000,-5175000000000,-4365000000000,-810000000000,-25056000000000,48006000000000,109944000000000,-33480000000000,195156000000000,-601344000000000,1297944000000000,383616000000000,924534000000000,3105216000000000,2786400000000000,3901608000000000,1443096000000000,839970000000000]
  | 17 => [3129078558240,0,-9600000000000,-9072000000000,-2268000000000,-16668000000000,1056000000000,-4248000000000,-67464000000000,-38928000000000,-129072000000000,-421980000000000,-79884000000000,-124800000000000,-90672000000000,-25056000000000,151488000000000,183456000000000,511200000000000,2097216000000000,919008000000000,3635712000000000,11362464000000000,11206080000000000,5436288000000000,26701056000000000,59992704000000000,52464672000000000,35379072000000000,7784640000000000]
  | 18 => [14268010680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 19 => [200960582040,0,-891000000000,-850500000000,1701000000000,-2187000000000,11988000000000,-9294750000000,5224500000000,-7857000000000,-17516250000000,-1498500000000,-5528250000000,15633000000000,-10975500000000,1093500000000,-30132000000000,39123000000000,107406000000000,-114696000000000,160258500000000,-723168000000000,742122000000000,-134136000000000,646623000000000,1947888000000000,75816000000000,1640250000000000,-125388000000000,544927500000000]
  | 20 => [-122247944280,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 21 => [1323740880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 22 => [30611445480,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 23 => [4019372280,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 24 => [-62935788960,0,165000000000,0,0,247500000000,-330000000000,618750000000,1237500000000,825000000000,2062500000000,7837500000000,866250000000,2145000000000,1402500000000,742500000000,-1980000000000,-3465000000000,-990000000000,-31680000000000,-13612500000000,-47520000000000,-216810000000000,-201960000000000,-108405000000000,-451440000000000,-1057320000000000,-882090000000000,-611820000000000,-115087500000000]
  | 25 => [530394480,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | _ => []
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def d12 : ℤ := 249480000000000
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def z12_0 : Row := [-20956320000000000,-23950080000000000,107775360000000000,0,17962560000000000,179625600000000000,-167650560000000000,125737920000000000,287400960000000000,538876800000000000,1963906560000000000,1634592960000000000,1149603840000000000,1077753600000000000,538876800000000000,107775360000000000,0,-2586608640000000000,-7759825920000000000,-10346434560000000000,-11963064960000000000,0,-100877736960000000000,-69838433280000000000,-58198694400000000000,-248314429440000000000,-403510947840000000000,-411270773760000000000,-232794777600000000000,-72748368000000000000]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def z12_1 : Row := [-748440000000000,2993760000000000,-20207880000000000,0,-2245320000000000,-42661080000000000,20956320000000000,-15717240000000000,-35925120000000000,-94303440000000000,-461039040000000000,-231267960000000000,-224532000000000000,-242494560000000000,-134719200000000000,26943840000000000,0,565820640000000000,2909934720000000000,2263282560000000000,3071597760000000000,0,18429586560000000000,11639738880000000000,10912255200000000000,54318781440000000000,73718346240000000000,86328063360000000000,43649020800000000000,18187092000000000000]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def z12_2 : Row := [0,-11975040000000000,-1496880000000000,0,-31434480000000000,-8981280000000000,-47900160000000000,-4490640000000000,-71850240000000000,-23950080000000000,-251475840000000000,-387691920000000000,-251475840000000000,-293388480000000000,-95800320000000000,0,431101440000000000,107775360000000000,1508855040000000000,4311014400000000000,1185528960000000000,10346434560000000000,12286391040000000000,16812956160000000000,4203239040000000000,36212520960000000000,90531302400000000000,79538215680000000000,55612085760000000000,12933043200000000000]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
def q12 : Row := [50873,-89666,234990,764443,851790,-147759,1010451,-209613,100363,73594,-42428,-5494,20692,195836,-115063,2244,-15874,29096,5719,22362,-49001,531,12270,1611,11235,213]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma centered12 : closeCheck 2288174210544 (-9208500521845) 91058767298129700915848143006521616431575138415523679813136 9303581184774977970884622189838918361209961958117531403632 d12 y12 q12 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma positive12 : positive_test q12 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma stationary12_0 (u v l : ℝ) (h : station 12 u v l) :
    dot z12_0 (powerSeq u v l) = 0 := by
  have he := station_coeff h (249480000000000+(332640000000000)*u+(-997920000000000)*v) (-110880000000000+(-221760000000000)*u+(-83160000000000)*v) (27720000000000+(-277200000000000)*u+(-166320000000000)*v)
  norm_num [z12_0,dot,sh,powerSeq,profile,dsum,Nat.choose] at he ⊢
  linear_combination he

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma stationary12_1 (u v l : ℝ) (h : station 12 u v l) :
    dot z12_1 (powerSeq u v l) = 0 := by
  have he := station_coeff h (0+(-41580000000000)*u+(124740000000000)*v) (13860000000000+(27720000000000)*u+(41580000000000)*v) (-3465000000000+(65835000000000)*u+(20790000000000)*v)
  norm_num [z12_1,dot,sh,powerSeq,profile,dsum,Nat.choose] at he ⊢
  linear_combination he

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma stationary12_2 (u v l : ℝ) (h : station 12 u v l) :
    dot z12_2 (powerSeq u v l) = 0 := by
  have he := station_coeff h (0+(83160000000000)*u+(0)*v) (0+(55440000000000)*u+(27720000000000)*v) (6930000000000+(34650000000000)*u+(41580000000000)*v)
  norm_num [z12_2,dot,sh,powerSeq,profile,dsum,Nat.choose] at he ⊢
  linear_combination he
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma ratio12 : (9303581184774977970884622189838918361209961958117531403632:ℝ) / 91058767298129700915848143006521616431575138415523679813136 = L 12 := by norm_num [L,U,V,profile,Nat.choose]

end MOthree.Mark
end

noncomputable section
namespace MOthree.Mark

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit8_0 : fits 8 y8 d8 z8_0 c0 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit8_1 : fits 8 y8 d8 z8_1 c1 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit8_2 : fits 8 y8 d8 z8_2 c2 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit8_3 : fits 8 y8 d8 [] c3 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit8_4 : fits 8 y8 d8 [] c4 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit8_5 : fits 8 y8 d8 [] c5 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit8_6 : fits 8 y8 d8 [] c6 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit8_7 : fits 8 y8 d8 [] c7 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit8_8 : fits 8 y8 d8 [] c8 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit8_9 : fits 8 y8 d8 [] c9 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit8_10 : fits 8 y8 d8 [] c10 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit8_11 : fits 8 y8 d8 [] c11 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit8_12 : fits 8 y8 d8 [] c12 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit8_13 : fits 8 y8 d8 [] c13 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit8_14 : fits 8 y8 d8 [] c14 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit8_15 : fits 8 y8 d8 [] c15 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit8_16 : fits 8 y8 d8 [] c16 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit8_17 : fits 8 y8 d8 [] c17 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit8_18 : fits 8 y8 d8 [] c18 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit8_19 : fits 8 y8 d8 [] c19 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit8_20 : fits 8 y8 d8 [] c20 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit8_21 : fits 8 y8 d8 [] c21 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit8_22 : fits 8 y8 d8 [] c22 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem ready8 : optimalTest 8 :=
  from_tables 8 (by decide) (by decide) y8 d8 9598371253126 (-19196742506252) 32434851387492781729522873084649340146404684771401375360000 8343571826898670317300307267995491680934191333837560382080
    q8 z8_0 z8_1 z8_2 (by decide) (by decide)
    (by norm_num [U]) (by norm_num [V]) ratio8 centered8 positive8
    ⟨fit8_0,fit8_1,fit8_2,fit8_3,fit8_4,fit8_5,fit8_6,fit8_7,fit8_8,fit8_9,fit8_10,fit8_11,fit8_12,fit8_13,fit8_14,fit8_15,fit8_16,fit8_17,fit8_18,fit8_19,fit8_20,fit8_21,fit8_22⟩
    stationary8_0 stationary8_1 stationary8_2

end MOthree.Mark
end

noncomputable section
namespace MOthree.Mark

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit9_0 : fits 9 y9 d9 z9_0 c0 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit9_1 : fits 9 y9 d9 z9_1 c1 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit9_2 : fits 9 y9 d9 z9_2 c2 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit9_3 : fits 9 y9 d9 [] c3 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit9_4 : fits 9 y9 d9 [] c4 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit9_5 : fits 9 y9 d9 [] c5 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit9_6 : fits 9 y9 d9 [] c6 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit9_7 : fits 9 y9 d9 [] c7 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit9_8 : fits 9 y9 d9 [] c8 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit9_9 : fits 9 y9 d9 [] c9 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit9_10 : fits 9 y9 d9 [] c10 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit9_11 : fits 9 y9 d9 [] c11 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit9_12 : fits 9 y9 d9 [] c12 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit9_13 : fits 9 y9 d9 [] c13 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit9_14 : fits 9 y9 d9 [] c14 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit9_15 : fits 9 y9 d9 [] c15 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit9_16 : fits 9 y9 d9 [] c16 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit9_17 : fits 9 y9 d9 [] c17 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit9_18 : fits 9 y9 d9 [] c18 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit9_19 : fits 9 y9 d9 [] c19 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit9_20 : fits 9 y9 d9 [] c20 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit9_21 : fits 9 y9 d9 [] c21 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit9_22 : fits 9 y9 d9 [] c22 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem ready9 : optimalTest 9 :=
  from_tables 9 (by decide) (by decide) y9 d9 6147609978718 (-15453012793615) 44233834585536752000591619975253171270169602469708289000000 8529457797941137706804385067639875584570974956355285446240
    q9 z9_0 z9_1 z9_2 (by decide) (by decide)
    (by norm_num [U]) (by norm_num [V]) ratio9 centered9 positive9
    ⟨fit9_0,fit9_1,fit9_2,fit9_3,fit9_4,fit9_5,fit9_6,fit9_7,fit9_8,fit9_9,fit9_10,fit9_11,fit9_12,fit9_13,fit9_14,fit9_15,fit9_16,fit9_17,fit9_18,fit9_19,fit9_20,fit9_21,fit9_22⟩
    stationary9_0 stationary9_1 stationary9_2

end MOthree.Mark
end

noncomputable section
namespace MOthree.Mark

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit10_0 : fits 10 y10 d10 z10_0 c0 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit10_1 : fits 10 y10 d10 z10_1 c1 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit10_2 : fits 10 y10 d10 z10_2 c2 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit10_3 : fits 10 y10 d10 [] c3 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit10_4 : fits 10 y10 d10 [] c4 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit10_5 : fits 10 y10 d10 [] c5 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit10_6 : fits 10 y10 d10 [] c6 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit10_7 : fits 10 y10 d10 [] c7 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit10_8 : fits 10 y10 d10 [] c8 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit10_9 : fits 10 y10 d10 [] c9 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit10_10 : fits 10 y10 d10 [] c10 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit10_11 : fits 10 y10 d10 [] c11 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit10_12 : fits 10 y10 d10 [] c12 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit10_13 : fits 10 y10 d10 [] c13 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit10_14 : fits 10 y10 d10 [] c14 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit10_15 : fits 10 y10 d10 [] c15 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit10_16 : fits 10 y10 d10 [] c16 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit10_17 : fits 10 y10 d10 [] c17 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit10_18 : fits 10 y10 d10 [] c18 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit10_19 : fits 10 y10 d10 [] c19 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit10_20 : fits 10 y10 d10 [] c20 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit10_21 : fits 10 y10 d10 [] c21 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit10_22 : fits 10 y10 d10 [] c22 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem ready10 : optimalTest 10 :=
  from_tables 10 (by decide) (by decide) y10 d10 4226745394316 (-12766425860075) 57926349163504720948151753846255810690704111272697999540224 8759657785993359215642171157287489203871068839581839192128
    q10 z10_0 z10_1 z10_2 (by decide) (by decide)
    (by norm_num [U]) (by norm_num [V]) ratio10 centered10 positive10
    ⟨fit10_0,fit10_1,fit10_2,fit10_3,fit10_4,fit10_5,fit10_6,fit10_7,fit10_8,fit10_9,fit10_10,fit10_11,fit10_12,fit10_13,fit10_14,fit10_15,fit10_16,fit10_17,fit10_18,fit10_19,fit10_20,fit10_21,fit10_22⟩
    stationary10_0 stationary10_1 stationary10_2

end MOthree.Mark
end

noncomputable section
namespace MOthree.Mark

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit11_0 : fits 11 y11 d11 z11_0 c0 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit11_1 : fits 11 y11 d11 z11_1 c1 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit11_2 : fits 11 y11 d11 z11_2 c2 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit11_3 : fits 11 y11 d11 [] c3 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit11_4 : fits 11 y11 d11 [] c4 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit11_5 : fits 11 y11 d11 [] c5 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit11_6 : fits 11 y11 d11 [] c6 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit11_7 : fits 11 y11 d11 [] c7 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit11_8 : fits 11 y11 d11 [] c8 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit11_9 : fits 11 y11 d11 [] c9 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit11_10 : fits 11 y11 d11 [] c10 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit11_11 : fits 11 y11 d11 [] c11 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit11_12 : fits 11 y11 d11 [] c12 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit11_13 : fits 11 y11 d11 [] c13 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit11_14 : fits 11 y11 d11 [] c14 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit11_15 : fits 11 y11 d11 [] c15 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit11_16 : fits 11 y11 d11 [] c16 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit11_17 : fits 11 y11 d11 [] c17 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit11_18 : fits 11 y11 d11 [] c18 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit11_19 : fits 11 y11 d11 [] c19 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit11_20 : fits 11 y11 d11 [] c20 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit11_21 : fits 11 y11 d11 [] c21 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit11_22 : fits 11 y11 d11 [] c22 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem ready11 : optimalTest 11 :=
  from_tables 11 (by decide) (by decide) y11 d11 3053056418254 (-10757168430704) 73531341523985335616294917182422404089383530718309600430336 9020845534318894476791364468266452433681585956580078303424
    q11 z11_0 z11_1 z11_2 (by decide) (by decide)
    (by norm_num [U]) (by norm_num [V]) ratio11 centered11 positive11
    ⟨fit11_0,fit11_1,fit11_2,fit11_3,fit11_4,fit11_5,fit11_6,fit11_7,fit11_8,fit11_9,fit11_10,fit11_11,fit11_12,fit11_13,fit11_14,fit11_15,fit11_16,fit11_17,fit11_18,fit11_19,fit11_20,fit11_21,fit11_22⟩
    stationary11_0 stationary11_1 stationary11_2

end MOthree.Mark
end

noncomputable section
namespace MOthree.Mark

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit12_0 : fits 12 y12 d12 z12_0 c0 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit12_1 : fits 12 y12 d12 z12_1 c1 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit12_2 : fits 12 y12 d12 z12_2 c2 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit12_3 : fits 12 y12 d12 [] c3 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit12_4 : fits 12 y12 d12 [] c4 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit12_5 : fits 12 y12 d12 [] c5 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit12_6 : fits 12 y12 d12 [] c6 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit12_7 : fits 12 y12 d12 [] c7 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit12_8 : fits 12 y12 d12 [] c8 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit12_9 : fits 12 y12 d12 [] c9 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit12_10 : fits 12 y12 d12 [] c10 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit12_11 : fits 12 y12 d12 [] c11 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit12_12 : fits 12 y12 d12 [] c12 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit12_13 : fits 12 y12 d12 [] c13 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit12_14 : fits 12 y12 d12 [] c14 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit12_15 : fits 12 y12 d12 [] c15 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit12_16 : fits 12 y12 d12 [] c16 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit12_17 : fits 12 y12 d12 [] c17 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit12_18 : fits 12 y12 d12 [] c18 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit12_19 : fits 12 y12 d12 [] c19 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit12_20 : fits 12 y12 d12 [] c20 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit12_21 : fits 12 y12 d12 [] c21 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fit12_22 : fits 12 y12 d12 [] c22 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem ready12 : optimalTest 12 :=
  from_tables 12 (by decide) (by decide) y12 d12 2288174210544 (-9208500521845) 91058767298129700915848143006521616431575138415523679813136 9303581184774977970884622189838918361209961958117531403632
    q12 z12_0 z12_1 z12_2 (by decide) (by decide)
    (by norm_num [U]) (by norm_num [V]) ratio12 centered12 positive12
    ⟨fit12_0,fit12_1,fit12_2,fit12_3,fit12_4,fit12_5,fit12_6,fit12_7,fit12_8,fit12_9,fit12_10,fit12_11,fit12_12,fit12_13,fit12_14,fit12_15,fit12_16,fit12_17,fit12_18,fit12_19,fit12_20,fit12_21,fit12_22⟩
    stationary12_0 stationary12_1 stationary12_2

end MOthree.Mark
end

theorem OMA.solution : OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R1.H2 := by
  refine MOthree.Mark.finish_five ?_ ?_
  · intro v A hA t z p
    simpa only [MOthree.profile,mul_one] using MOthree.profile_moment A hA t z p
  · intro v hv hv'
    interval_cases v
    · exact MOthree.Mark.ready8
    · exact MOthree.Mark.ready9
    · exact MOthree.Mark.ready10
    · exact MOthree.Mark.ready11
    · exact MOthree.Mark.ready12
