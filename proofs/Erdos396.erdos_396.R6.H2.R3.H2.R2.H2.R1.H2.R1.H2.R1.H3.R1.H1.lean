import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @JinhyeokYun
namespace Choose396
open Finset

private theorem block_mass (M : ℕ) (A : ℝ) : ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ M < p) ∧
    A < ∑ p ∈ S, (p:ℝ)⁻¹ := by
  classical
  let f := Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1:ℝ)/n)
  have ns : ¬Summable (fun n => f (n+(M+1))) := by
    intro h
    exact not_summable_one_div_on_primes ((summable_nat_add_iff (M+1)).mp h)
  have some : ∃ s : Finset ℕ, A < ∑ i ∈ s, f (i+(M+1)) := by
    by_contra! h
    apply ns
    apply summable_of_sum_le _ h
    intro i
    exact Set.indicator_nonneg (fun _ _ => by positivity) _
  obtain ⟨s,big⟩ := some
  let T := s.image (fun i => i+(M+1))
  refine ⟨T.filter Nat.Prime,?_,?_⟩
  · intro p hp
    obtain ⟨mem,prime⟩ := mem_filter.mp hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp mem
    exact ⟨prime,by omega⟩
  · rw [sum_filter]
    unfold T
    rw [sum_image (by intro i _ j _ eq; exact Nat.add_right_cancel eq)]
    simpa [f,Set.indicator,one_div] using big

private lemma block_drop (n N : ℕ) (thin : ¬ 2^n ≤ N^2) :
    (N:ℝ)/(2:ℝ)^n ≤ (3/4:ℝ)^n := by
  rw [div_le_iff₀ (by positivity), ← mul_pow]
  have h : (N:ℝ)^2 ≤ 2^n := by exact_mod_cast (not_le.mp thin).le
  have h' : (2:ℝ)^n ≤ ((3/4*2:ℝ)^n)^2 := by
    rw [pow_right_comm]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp (h.trans h')

theorem blocks (L : ℕ) (A : ℝ) :
    ∃ (B R : Finset ℕ) (P : ℕ → Finset ℕ),
      (∀ b ∈ B, L ≤ b ∧ b ≤ (P b).card^2 ∧
        (∀ r ∈ P b, r.Prime ∧ b ≤ r ∧ r < 2*b)) ∧
      (∀ r ∈ R, ∃ b ∈ B, r ∈ P b) ∧
      A ≤ (∑ r ∈ R,(r:ℝ)⁻¹) ∧
      (∑ b ∈ B, ((P b).card:ℝ)/b) ≤ 2*(∑ r ∈ R,(r:ℝ)⁻¹) := by
  classical
  obtain ⟨S,prime,big⟩ := block_mass (2*L) (A+4)
  let T := S.image (Nat.log 2)
  let Q := fun n : ℕ => S.filter (fun r => Nat.log 2 r = n)
  let P := fun b : ℕ => Q (Nat.log 2 b)
  let W := fun n : ℕ => ∑ r ∈ Q n,(r:ℝ)⁻¹
  have log2 (n : ℕ) : Nat.log 2 (2^n) = n := Nat.log_pow (by decide) _
  have idP (n : ℕ) : P (2^n) = Q n := by simp only [P,log2]
  have loc (n : ℕ) (r : ℕ) (hr : r ∈ Q n) :
      r.Prime ∧ 2*L < r ∧ 2^n ≤ r ∧ r < 2*2^n := by
    obtain ⟨inS,rfl⟩ := mem_filter.mp hr
    obtain ⟨pr,lo⟩ := prime r inS
    exact ⟨pr,lo,Nat.pow_log_le_self 2 pr.ne_zero,
      by simpa only [pow_succ',mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) r⟩
  let E := T.filter fun n => 2^n ≤ (Q n).card^2
  let R := E.biUnion Q
  have Wsum : ∑ r ∈ R,(r:ℝ)⁻¹ = ∑ n ∈ E, W n := by
    apply sum_biUnion
    intro n _ m _ hne
    apply disjoint_left.mpr
    intro r hn hm
    exact hne ((mem_filter.mp hn).2.symm.trans (mem_filter.mp hm).2)
  have whole : ∑ n ∈ T, W n = ∑ r ∈ S, (r:ℝ)⁻¹ := by
    exact sum_fiberwise_of_maps_to (fun r hr => mem_image_of_mem (Nat.log 2) hr) _
  have small : ∑ n ∈ T with ¬ 2^n ≤ (Q n).card^2, W n ≤ 4 := by
    calc
      _ ≤ ∑ n ∈ T with ¬ 2^n ≤ (Q n).card^2, (3/4:ℝ)^n := by
        apply sum_le_sum
        intro n hn
        apply le_trans _ (block_drop n (Q n).card (mem_filter.mp hn).2)
        calc
          _ ≤ ∑ _r ∈ Q n, ((2:ℝ)^n)⁻¹ := by
            apply sum_le_sum
            intro r hr
            have lo : (2:ℝ)^n ≤ r := by exact_mod_cast (loc n r hr).2.2.1
            exact (inv_le_inv₀ (lt_of_lt_of_le (by positivity) lo) (by positivity)).mpr lo
          _ = _ := by rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]
      _ ≤ ∑' n : ℕ, (3/4:ℝ)^n :=
        (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).sum_le_tsum
          _ (fun _ _ => by positivity)
      _ = 4 := by
        rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)]
        norm_num
  refine ⟨E.image (fun n => 2^n),R,P,?_,?_,?_,?_⟩
  · intro b hb
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hb
    rw [idP]
    obtain ⟨hn,large⟩ := mem_filter.mp hn
    obtain ⟨r,hr,he⟩ := mem_image.mp hn
    have both := (loc n r (mem_filter.mpr ⟨hr,he⟩)).2
    refine ⟨by omega,large,fun p hp => ?_⟩
    exact ⟨(loc n p hp).1,(loc n p hp).2.2⟩
  · intro r hr
    obtain ⟨n,hn,h⟩ := mem_biUnion.mp hr
    exact ⟨2^n,mem_image_of_mem _ hn,by rw [idP]; exact h⟩
  · rw [Wsum]
    have parts := sum_filter_add_sum_filter_not T (fun n => 2^n ≤ (Q n).card^2) W
    change A ≤ ∑ n ∈ T with 2^n ≤ (Q n).card^2, W n
    linarith only [parts,small,whole,big]
  · rw [Wsum,sum_image (pow_right_strictMono₀ (by decide : (1:ℕ) < 2)).injective.injOn,mul_sum]
    apply sum_le_sum
    intro n _
    rw [idP]
    unfold W
    rw [mul_sum]
    calc
      _ = ∑ _r ∈ Q n, ((↑(2^n : ℕ):ℝ))⁻¹ := by rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]
      _ ≤ _ := by
        apply sum_le_sum
        intro r hr
        have hi : (r:ℝ) ≤ 2*(↑(2^n : ℕ):ℝ) := by exact_mod_cast (loc n r hr).2.2.2.le
        have pos : 0 < (r:ℝ) := by exact_mod_cast (loc n r hr).1.pos
        rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) pos,one_mul]
        exact hi

end Choose396

namespace Choose396
open Finset Filter
open scoped Topology

lemma weight (u V : ℕ) (hu : 3 ≤ u) (hV : u ≤ V) :
    (∑ v ∈ Icc u V, (v:ℝ)*(1/2:ℝ)^(v-2)) ≤ 8*(u+1:ℝ)*(1/2:ℝ)^u := by
  have eq : (∑ v ∈ Icc u V, (v:ℝ)*(1/2:ℝ)^(v-2)) =
      8*(u+1:ℝ)*(1/2:ℝ)^u - 8*(V+2:ℝ)*(1/2:ℝ)^(V+1) := by
    induction V, hV using Nat.le_induction with
    | base =>
      rw [Icc_self,sum_singleton,pow_succ]
      have d : (1/2:ℝ)^u = (1/2:ℝ)^(u-2)*(1/2:ℝ)^2 :=
        (congrArg ((1/2:ℝ)^·) (show u=u-2+2 by omega)).trans (pow_add ..)
      rw [d]
      ring
    | succ n hn ih =>
      have eq : Icc u (n+1) = insert (n+1) (Icc u n) := by
        ext x
        simp only [mem_Icc,mem_insert]
        omega
      rw [eq,sum_insert (by simp),ih,pow_succ _ (n+1)]
      have e : (1/2:ℝ)^(n+1) = (1/2:ℝ)^(n+1-2)*(1/2:ℝ)^2 :=
        (congrArg ((1/2:ℝ)^·) (show n+1=n+1-2+2 by omega)).trans (pow_add ..)
      rw [e]
      push_cast
      ring
  rw [eq]
  exact sub_le_self _ (by positivity)

lemma tune (u : ℕ) (δ : ℝ) (hd : 0 < δ) : ∃ V : ℕ, u ≤ V ∧
    6*(V+3:ℝ)*(2/3:ℝ)^(V-1) ≤ δ ∧
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (∑ v ∈ Icc u V, (2*(v:ℝ)+3))*ε ≤ δ := by
  have t := ((tendsto_self_mul_const_pow_of_lt_one (r:=(2/3:ℝ)) (by norm_num) (by norm_num)).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(2/3:ℝ)) (by norm_num) (by norm_num)).const_mul 4)).const_mul 6
  rw [mul_zero,add_zero,mul_zero] at t
  obtain ⟨n,hn,hl⟩ := ((eventually_ge_atTop u).and (t.eventually (gt_mem_nhds hd))).exists
  refine ⟨n+1,by omega,?_,?_⟩
  · simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    change 6*((n:ℝ)*(2/3:ℝ)^n+4*(2/3:ℝ)^n) < δ at hl
    linarith only [hl]
  · let w := ∑ v ∈ Icc u (n+1), (2*(v:ℝ)+3)
    have hw : 0 ≤ w := by unfold w; positivity
    refine ⟨min 1 (δ/(1+w)),by positivity,min_le_left _ _,?_⟩
    change w * min 1 (δ/(1+w)) ≤ δ
    calc
      _ ≤ (1+w) * (δ/(1+w)) := by gcongr; linarith; exact min_le_right .. 
      _ = δ := by field_simp

end Choose396

namespace Choose396
open Finset Filter
open scoped Topology

private lemma exp_small (v : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, b ≤ n^2 →
      2*(↑(((n*(4*b)+1)^(v-2)+1)^v:ℕ):ℝ)*Real.exp (-(ε^2*n/4)) ≤ ε := by
  let c := Real.exp (-(ε^2/4))
  have hc : c < 1 := Real.exp_lt_one_iff.mpr (by exact neg_neg_of_pos (by positivity))
  let a := 2*((5:ℝ)^(v-2)+1)^v
  let l := 3*((v-2)*v)
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one l
    (le_of_lt (Real.exp_pos _)) hc).const_mul a
  rw [mul_zero] at h
  filter_upwards [eventually_ge_atTop (1:ℕ),h.eventually (gt_mem_nhds he)] with n hn hlim
  intro b hb
  have x : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have y : (b:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hb
  have base : (n:ℝ)*(4*b)+1 ≤ 5*n^3 := by
    linarith only [mul_le_mul_of_nonneg_left y (show 0 ≤ (n:ℝ) by positivity),
      one_le_pow₀ x (n:=3)]
  have p : ((n:ℝ)*(4*b)+1)^(v-2)+1 ≤ (5^(v-2)+1)*(n^3)^(v-2) := by
    have h0 := pow_le_pow_left₀ (by positivity) base (v-2)
    rw [mul_pow] at h0
    linarith only [h0, one_le_pow₀ (one_le_pow₀ x (n:=3)) (n:=v-2)]
  have eq : Real.exp (-(ε^2*n/4)) = c^n := by
    unfold c
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  push_cast
  rw [eq]
  refine le_trans ?_ hlim.le
  have r := pow_le_pow_left₀ (by positivity) p v
  rw [mul_pow, ←pow_mul, ←pow_mul] at r
  change _ ≤ a * ((n:ℝ)^l * c^n)
  unfold a l
  linarith only [mul_le_mul_of_nonneg_right r (show 0 ≤ c^n by unfold c; positivity)]

lemma small_errors (v : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ n : ℕ, b ≤ n^2 → n ≤ 2*b →
      2*(v:ℝ)*(n+(n:ℝ)^2*(↑(v-2):ℝ)*(16/b))/(ε*n)^2 ≤ ε ∧
      2*(↑(((n*(4*b)+1)^(v-2)+1)^v:ℕ):ℝ)*Real.exp (-(ε^2*n/4)) ≤ ε := by
  obtain ⟨l,hl⟩ := eventually_atTop.1 (exp_small v ε he)
  obtain ⟨j,hj⟩ := exists_nat_gt (2*(v:ℝ)*(1+32*(↑(v-2):ℝ))/ε^3)
  filter_upwards [eventually_ge_atTop ((l+j+1)^2)] with b hb
  intro n hn hn'
  have k : l+j+1 ≤ n := by
    by_contra! lt
    exact (not_lt_of_ge (hb.trans hn)) (Nat.pow_lt_pow_left lt (by decide))
  refine ⟨?_,hl n (by omega) b hn⟩
  have bp : 0 < b := lt_of_lt_of_le (by positivity) hb
  have np : 0 < n := by omega
  have nb : (n:ℝ) ≤ 2*(b:ℝ) := by exact_mod_cast hn'
  have h1 : 2*(v:ℝ)*(1+32*(↑(v-2):ℝ)) ≤ n*ε^3 :=
    (div_le_iff₀ (by positivity : 0 < ε^3)).mp
      (hj.le.trans (by exact_mod_cast (show j ≤ n by omega)))
  have h2 : (n:ℝ)^2*(↑(v-2):ℝ)*(16/b) ≤ n*(↑(v-2):ℝ)*32 := by
    rw [←mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right nb (show 0 ≤ (n:ℝ)*(↑(v-2):ℝ) by positivity)]
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ (v:ℝ) by positivity),
    mul_le_mul_of_nonneg_right h1 (show 0 ≤ (n:ℝ) by positivity)]

end Choose396

namespace Choose396
open Finset Filter

noncomputable def part (k : ℕ) (d ε z : ℝ) (n b v y : ℕ) : ℝ :=
  let N := (n:ℝ)
  d^k*(v*N*((1/2:ℝ)^(v-2)+ε))*z +
    d^k*N*(2*(y:ℝ)*v*(N+N^2*(↑(v-2):ℝ)*(16/b))/(ε*N)^2) + ε*N*y +
    2*N*y*(↑(((n*(4*b)+1)^(v-2)+1)^v:ℕ):ℝ)*Real.exp (-(ε^2*N/4))

lemma term_le (k : ℕ) (d ε z : ℝ) (n b v X : ℕ) (hd : 0 < d) (hu : d ≤ 1)
    (he : 0 < ε) (_hb : 0 < b) (hz : z ≤ 2*d*(↑(X/b):ℝ))
    (first : 2*(v:ℝ)*(n+(n:ℝ)^2*(↑(v-2):ℝ)*(16/b))/(ε*n)^2 ≤ ε)
    (second : 2*(↑(((n*(4*b)+1)^(v-2)+1)^v:ℕ):ℝ)*Real.exp (-(ε^2*n/4)) ≤ ε) :
    part k d ε z n b v (X/b) ≤ (n:ℝ)/b*X*
      (2*d^(k+1)*((v:ℝ)*(1/2:ℝ)^(v-2))+(2*(v:ℝ)+3)*ε) := by
  let y := X/b
  have rs : (↑(X/b):ℝ) ≤ (X:ℝ)/b := Nat.cast_div_le
  have r : (n:ℝ)*y ≤ (n:ℝ)/b*X := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left rs (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right r (by positivity))
  have h1 := mul_le_mul_of_nonneg_left hz
    (show 0 ≤ d^k*(v*(n:ℝ)*((1/2:ℝ)^(v-2)+ε)) by positivity)
  have h2 := mul_le_mul_of_nonneg_left first (show 0 ≤ d^k*n*(y:ℝ) by positivity)
  have h3 := mul_le_mul_of_nonneg_left second (show 0 ≤ (n:ℝ)*y by positivity)
  have h4 := mul_le_mul_of_nonneg_right (pow_le_one₀ hd.le hu (n:=k))
    (show 0 ≤ (n:ℝ)*y*ε by positivity)
  have h5 := mul_le_mul_of_nonneg_right (pow_le_one₀ hd.le hu (n:=k+1))
    (show 0 ≤ (n:ℝ)*y*ε*v by positivity)
  unfold part
  dsimp only
  unfold y at *
  simp only [pow_succ d k,div_eq_mul_inv] at *
  linarith only [h1,h2,h3,h4,h5]

lemma tail_le (X V : ℕ) (δ : ℝ) (R : Finset ℕ)
    (tail : 6*(V+3:ℝ)*(2/3:ℝ)^(V-1) ≤ δ) :
    (∑ r ∈ R, 6*(↑(X/r):ℝ)*(V+3:ℝ)*(2/3:ℝ)^(V-1)) ≤ δ*X*(∑ r ∈ R,(r:ℝ)⁻¹) := by
  rw [mul_sum]
  refine sum_le_sum fun r _ => ?_
  have h0 : (↑(X/r):ℝ) ≤ (X:ℝ)/r := Nat.cast_div_le
  have h := mul_le_mul_of_nonneg_right h0
    (show 0 ≤ 6*(V+3:ℝ)*(2/3:ℝ)^(V-1) by positivity)
  have hh := mul_le_mul_of_nonneg_left tail (show 0 ≤ (X:ℝ)/r by positivity)
  simp only [div_eq_mul_inv] at h hh
  linarith only [h,hh]

lemma finish (k M T : ℕ) (D s W δ A Z r : ℝ) (hp : 0 < M) (hδ : 0 < δ)
    (hw : 2 ≤ δ*W) (hc : 512*((k:ℝ)+1)*M^2*δ = D)
    (ha : A ≤ δ*(↑(M*T):ℝ)*W) (hz : Z ≤ 6*δ*(↑(M*T):ℝ)*W)
    (hr : 2*r ≤ (T:ℝ)) (hs : D*T ≤ 8*(M:ℝ)*s) :
    2*((k:ℝ)+1)*(2*(A+Z) + (↑(M*T):ℝ) + 2*r) ≤ W*s := by
  have wp : 0 ≤ W := nonneg_of_mul_nonneg_right (by linarith only [hw] : 0 ≤ δ*W) hδ
  have cap : 2*r ≤ (M:ℝ)*T :=
    hr.trans (by exact_mod_cast Nat.le_mul_of_pos_left T hp)
  have a := mul_le_mul_of_nonneg_right hw (show 0 ≤ (M:ℝ)*T by positivity)
  rw [Nat.cast_mul] at ha hz ⊢
  have b : 2*(A+Z) + (M:ℝ)*T + 2*r ≤ 15*δ*M*T*W := by linarith only [a,cap,ha,hz]
  apply (mul_le_mul_iff_right₀ (show 0 < (8:ℝ)*M by positivity)).mp
  rw [←hc] at hs
  have g := mul_le_mul_of_nonneg_right hs wp
  have l := mul_le_mul_of_nonneg_left b (show 0 ≤ (8:ℝ)*M*(2*((k:ℝ)+1)) by positivity)
  linarith only [l,g,show 0 ≤ δ*((k:ℝ)+1)*M^2*T*W by positivity]

end Choose396

namespace Choose396
open Finset Filter
open scoped Topology

lemma levels (k u V : ℕ) (d ε δ : ℝ) (hu : 3 ≤ u) (hV : u ≤ V)
    (hd : 0 < d) (dd : d ≤ 1) (he : 0 < ε)
    (hmain : d^(k+1)*(8*(u+1:ℝ)*(1/2:ℝ)^u) ≤ δ)
    (herr : (∑ v ∈ Icc u V, (2*(v:ℝ)+3))*ε ≤ δ) :
    ∀ᶠ b : ℕ in atTop, ∀ n : ℕ, b ≤ n^2 → n ≤ 2*b → ∀ (X : ℕ) (z : ℝ),
      z ≤ 2*d*(↑(X/b):ℝ) →
      (∑ v ∈ Icc u V, part k d ε z n b v (X/b)) ≤ 3*δ*X*((n:ℝ)/b) := by
  have h := (eventually_all_finset (Icc u V)).mpr fun v _ => small_errors v ε he
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with b H hb
  intro n hn nh X z hz
  calc
    _ ≤ ∑ v ∈ Icc u V, (n:ℝ)/b*X*
      (2*d^(k+1)*((v:ℝ)*(1/2:ℝ)^(v-2))+(2*(v:ℝ)+3)*ε) := by
      exact sum_le_sum fun v hv =>
        term_le k d ε z n b v X hd dd he hb hz (H v hv n hn nh).1 (H v hv n hn nh).2
    _ ≤ (n:ℝ)/b*X*(3*δ) := by
      rw [←mul_sum,sum_add_distrib,←mul_sum,←sum_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have main := mul_le_mul_of_nonneg_left (weight u V hu hV)
        (show 0 ≤ d^(k+1) by positivity)
      linarith only [main,hmain,herr]
    _ = _ := by ring

lemma readiness (k M : ℕ) :
    ∀ᶠ u : ℕ in atTop, 512*((k:ℝ)+1)*M^2*(8*(u+1:ℝ)*(1/2:ℝ)^u) ≤ 1 := by
  have h := ((tendsto_self_mul_const_pow_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num))).const_mul
      (512*((k:ℝ)+1)*M^2*8)
  rw [add_zero,mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with u hu
  linarith only [hu]

lemma floor_pair (M b T : ℕ) (hp : 0 < M) (hb : M ≤ b) (ht : b ≤ T) :
    M*T/b ≤ T ∧ T ≤ 2*b*(M*T/b) := by
  have bp := hp.trans_le hb
  have q := Nat.mul_div_le (M*T) b
  have w : T ≤ M*T := Nat.le_mul_of_pos_left _ hp
  have pos := Nat.div_pos (ht.trans w) bp
  have z := Nat.le_mul_of_pos_right b pos
  have h := Nat.mod_lt (M*T) bp
  have x := Nat.mod_add_div (M*T) b
  refine ⟨(Nat.le_of_mul_le_mul_left (q.trans (Nat.mul_le_mul_right T hb)) bp),?_⟩
  rw [Nat.mul_assoc]
  omega

lemma collect (B I : Finset ℕ) (P : ℕ → Finset ℕ) (k X : ℕ) (d ε δ W : ℝ) (z : ℕ → ℝ)
    (hp : 0 < δ) (mass : (∑ b ∈ B, ((P b).card:ℝ)/b) ≤ 2*W)
    (bound : ∀ b ∈ B, (∑ v ∈ I, part k d ε (z b) (P b).card b v (X/b)) ≤
      3*δ*X*(((P b).card:ℝ)/b)) :
    (∑ g ∈ (B ×ˢ I).image Nat.pairEquiv, let b := (Nat.unpair g).1;
      part k d ε (z b) (P b).card b (Nat.unpair g).2 (X/b)) ≤ 6*δ*X*W := by
  rw [sum_image Nat.pairEquiv.injective.injOn,sum_product]
  have q (b v : ℕ) : Nat.unpair (Nat.pairEquiv (b,v)) = (b,v) := Nat.unpair_pair b v
  simp only [q]
  refine (sum_le_sum bound).trans ?_
  rw [←mul_sum]
  linarith only [mul_le_mul_of_nonneg_left mass (show 0 ≤ 3*δ*X by positivity)]

end Choose396

namespace Choose396
open Finset Filter
open scoped Topology

theorem parameters : ∀ k M : ℕ, k+2 ≤ M → ∃ U : ℕ, ∀ u : ℕ, U ≤ u → ∀ d : ℝ, 0 < d → d ≤ 1 →
  ∃ (C V m : ℕ) (R G : Finset ℕ) (P : ℕ → Finset ℕ) (H v : ℕ → ℕ) (ε : ℝ),
    let W := ∑ r ∈ R, (r:ℝ)⁻¹
    0 < u ∧ 2 ≤ V ∧ k < C ∧ 0 < ε ∧ 0 < W ∧
    (∀ r ∈ R, r.Prime ∧ 6*r ≤ C) ∧
    (∀ r ∈ R, ∀ z ∈ Icc u V, ∃ g ∈ G, v g = z ∧ r ∈ P g) ∧
    (∀ g ∈ G, 2 ≤ H g ∧ 2 ≤ v g ∧ 0 < (P g).card ∧
      (∀ r ∈ P g, r.Prime ∧ k < r ∧ H g ≤ r ∧ r < 2*H g) ∧
      2*(1+ε)^(P g).card ≤ (2:ℝ)^(m+1)) ∧
    ∀ᶠ T : ℕ in atTop,
      let Y := fun g => M*T/H g
      (∀ r ∈ R, M*T/r ≤ T ∧ T ≤ 2*r*(M*T/r)) ∧
      (∀ g ∈ G, Y g ≤ T ∧ T ≤ 2*H g*Y g ∧ (H g^4)^(v g+1) ≤ T) ∧
      ∀ (s : ℝ) (z : ℕ → ℝ), d^(k+1)*T ≤ 8*(M:ℝ)*s →
      (∀ g ∈ G, z (H g) ≤ 2*d*(Y g:ℝ)) →
      2*((k:ℝ)+1)*(2*((∑ r ∈ R, 6*(↑(M*T/r):ℝ)*(V+3:ℝ)*(2/3:ℝ)^(V-1)) +
       ∑ g ∈ G, let N := ((P g).card:ℝ);
         d^k*(v g*N*((1/2:ℝ)^(v g-2)+ε))*z (H g) +
         d^k*N*(2*(Y g:ℝ)*v g*(N+N^2*(↑(v g-2):ℝ)*(16/H g))/(ε*N)^2) + ε*N*Y g +
         2*N*Y g*(↑((((P g).card*(4*H g)+1)^(v g-2)+1)^(v g):ℕ):ℝ)*
          Real.exp (-(ε^2*N/4))) + (↑(M*T):ℝ) + 2*R.card) ≤ W*s := by
  intro k M hm
  have mp : 0 < M := by omega
  obtain ⟨U,hU⟩ := eventually_atTop.mp ((eventually_ge_atTop 3).and (readiness k M))
  refine ⟨U,?_⟩
  intro u hu d hd dd
  obtain ⟨up,ok⟩ := hU u hu
  let D := d^(k+1)
  let c := 512*((k:ℝ)+1)*M^2
  let δ := D/c
  have dp : 0 < D := by unfold D; positivity
  have cp : 0 < c := by unfold c; positivity
  have sp : 0 < δ := div_pos dp cp
  have cs : c*δ = D := by unfold δ; field_simp
  have hmain : d^(k+1)*(8*(u+1:ℝ)*(1/2:ℝ)^u) ≤ δ := by
    have q : c*(8*(u+1:ℝ)*(1/2:ℝ)^u) ≤ 1 := ok
    change D * _ ≤ D/c
    rw [le_div_iff₀ cp]
    linarith only [mul_le_mul_of_nonneg_right q dp.le]
  obtain ⟨V,uv,tail,ε,he,cap,err⟩ := tune u δ sp
  obtain ⟨L,hL⟩ := eventually_atTop.mp (levels k u V d ε δ up uv hd dd he hmain err)
  obtain ⟨B,R,Q,rich,full,large,mass⟩ := blocks (L+M) (2/δ)
  let W := ∑ r ∈ R, (r:ℝ)⁻¹
  have wp : 0 < W := (show 0 < 2/δ by positivity).trans_le large
  have hw : 2 ≤ δ*W := by rw [mul_comm]; exact (div_le_iff₀ sp).mp large
  let I := Icc u V
  let G := (B ×ˢ I).image Nat.pairEquiv
  let H (g : ℕ) := (Nat.unpair g).1
  let v (g : ℕ) := (Nat.unpair g).2
  let P (g : ℕ) := Q (H g)
  let m := B.sup fun b => (Q b).card
  let C := k+1+6*R.sup id
  have inside (g : ℕ) (hg : g ∈ G) : H g ∈ B ∧ v g ∈ I := by
    obtain ⟨⟨b,w⟩,h,rfl⟩ := mem_image.mp hg
    change (Nat.unpair (Nat.pair b w)).1 ∈ B ∧ (Nat.unpair (Nat.pair b w)).2 ∈ I
    rw [Nat.unpair_pair]
    exact mem_product.mp h
  have outside (b w : ℕ) (hb : b ∈ B) (h : w ∈ I) : Nat.pair b w ∈ G :=
    mem_image_of_mem Nat.pairEquiv (show (b,w) ∈ B ×ˢ I from mem_product.mpr ⟨hb,h⟩)
  have bt (b : ℕ) (hb : b ∈ B) : M ≤ b := (Nat.le_add_left _ _).trans (rich b hb).1
  refine ⟨C,V,m,R,G,P,H,v,ε,by omega,by omega,by unfold C; omega,he,wp,?_,?_,?_,?_⟩
  · intro r hr
    obtain ⟨b,hb,q⟩ := full r hr
    have l : r ≤ R.sup id := le_sup (f:=id) hr
    exact ⟨((rich b hb).2.2 r q).1,by unfold C; omega⟩
  · intro r hr w hw
    obtain ⟨b,hb,q⟩ := full r hr
    refine ⟨Nat.pair b w,outside b w hb hw,?_,?_⟩
    · simp [v]
    · simpa [P,H] using q
  · intro g hg
    obtain ⟨bg,vv⟩ := inside g hg
    have hn := bt _ bg
    have vn := (mem_Icc.mp vv).1
    obtain ⟨_,size,mem⟩ := rich _ bg
    change H g ≤ (P g).card^2 at size
    refine ⟨by omega,by omega,?_,?_,?_⟩
    · by_contra! hn'
      rw [show (P g).card = 0 by omega] at size
      norm_num at size
      omega
    · intro r hr
      obtain ⟨pr,l,h⟩ := mem r hr
      exact ⟨pr,by omega,l,h⟩
    · have ht : (P g).card ≤ m := le_sup (f:=fun b => (Q b).card) bg
      rw [pow_succ,mul_comm _ 2]
      have low : 1+ε ≤ 2 := by linarith only [cap]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) low _).trans
        (pow_le_pow_right₀ (by norm_num) ht)) (by norm_num)
  · have rsize : ∀ᶠ T : ℕ in atTop, ∀ r ∈ R, M*T/r ≤ T ∧ T ≤ 2*r*(M*T/r) := by
      refine (eventually_all_finset _).mpr fun r hr => ?_
      obtain ⟨b,hb,q⟩ := full r hr
      filter_upwards [eventually_ge_atTop r] with T hT
      exact floor_pair M r T mp ((bt b hb).trans ((rich b hb).2.2 r q).2.1) hT
    have gsize : ∀ᶠ T : ℕ in atTop, ∀ g ∈ G, M*T/H g ≤ T ∧ T ≤ 2*H g*(M*T/H g) ∧
        (H g^4)^(v g+1) ≤ T := by
      refine (eventually_all_finset _).mpr fun g hg => ?_
      filter_upwards [eventually_ge_atTop (H g),eventually_ge_atTop ((H g^4)^(v g+1))] with T hT big
      obtain ⟨a,b⟩ := floor_pair M (H g) T mp (bt _ (inside g hg).1) hT
      exact ⟨a,b,big⟩
    filter_upwards [rsize,gsize,eventually_ge_atTop (2*R.card)] with T hr hg ht
    refine ⟨hr,hg,?_⟩
    intro s z hs hz
    refine finish k M T D s W δ _ _ R.card mp sp hw cs (tail_le (M*T) V δ R tail) ?_
      (by exact_mod_cast ht) hs
    refine collect B I Q k (M*T) d ε δ W z sp mass ?_
    intro b hb
    obtain ⟨lb,hn,mem⟩ := rich b hb
    have nh : (Q b).card ≤ 2*b := by
      have sub : Q b ⊆ range (2*b) := fun r hr => mem_range.mpr (mem r hr).2.2
      exact (card_le_card sub).trans_eq (card_range _)
    refine hL b (by omega) _ hn nh _ _ ?_
    have h := hz _ (outside b u hb (mem_Icc.mpr ⟨le_rfl,uv⟩))
    simpa only [H,Nat.unpair_pair] using h

end Choose396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1.H1 := Choose396.parameters
