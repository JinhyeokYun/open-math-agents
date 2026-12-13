import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1
import Mathlib

-- Credit: @JinhyeokYun
/- Sampling disjoint copies on sparse grids to control all fixed periodic subsets. -/
namespace Law396
open Finset Filter
open scoped Classical Topology

def Smooth (u T n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p^u ≤ T

noncomputable def hit (u T : ℕ) (A : Finset ℕ) (n : ℕ) : ℝ :=
  if ∀ a ∈ A, Smooth u T (n+1+a) then 1 else 0

noncomputable def err (u q T : ℕ) (d : ℝ) (A : Finset ℕ) (G : ℕ → Prop) : ℝ :=
  ∑ n ∈ range (q*T), if G (n+1) then hit u T A n - d^A.card else 0

def Upper (u : ℕ) (d : ℝ) : Prop :=
  ∀ (A : Finset ℕ) (q : ℕ), 0 < q → ∀ (G : ℕ → Prop) (P : ℕ), 0 < P →
    (∀ n, G (n+P) ↔ G n) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℕ in atTop, err u q T d A G ≤ ε*T

def Full (u : ℕ) (d : ℝ) : Prop :=
  ∀ (A : Finset ℕ) (q : ℕ), 0 < q → ∀ (G : ℕ → Prop) (P : ℕ), 0 < P →
    (∀ n, G (n+P) ↔ G n) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℕ in atTop, |err u q T d A G| ≤ ε*T

def Single (u : ℕ) (d : ℝ) : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ (G : ℕ → Prop) (P : ℕ), 0 < P →
    (∀ n, G (n+P) ↔ G n) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℕ in atTop, |err u q T d {0} G| ≤ ε*T

end Law396

/- Finite sampling without replacement from a family of indicator tests. -/
namespace Grid396
open Finset
open scoped Classical

variable {ι κ : Type*} [DecidableEq κ] (p : ι → κ → Prop)

omit [DecidableEq κ] in
theorem exchange (S : Finset ι) (U : Finset κ) :
    (∑ t ∈ S, ((U.filter (p t)).card:ℝ)) =
      ∑ i ∈ U, ((S.filter (fun t => p t i)).card:ℝ) := by
  have count (t : ι) : ((U.filter (p t)).card:ℝ) =
      ∑ i ∈ U, if p t i then (1:ℝ) else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp_rw [count]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem extract (S : Finset ι) (U : Finset κ) (e : ℕ) (β : ℝ) (bp : 0 ≤ β)
    (fit : e ≤ U.card)
    (good : ∀ t ∈ S, β*U.card + e ≤ ((U.filter (p t)).card:ℝ)) :
    ∃ C ⊆ U, C.card = e ∧
      β^e*S.card ≤ ((S.filter fun t => ∀ i ∈ C, p t i).card:ℝ) := by
  induction e generalizing S U with
  | zero => exact ⟨∅,empty_subset _,by simp⟩
  | succ e ih =>
    have pick : ∃ i ∈ U, β*S.card ≤ ((S.filter fun t => p t i).card:ℝ) := by
      by_contra! neg
      have h := sum_lt_sum_of_nonempty (card_pos.mp (by omega : 0 < U.card)) neg
      rw [←exchange,sum_const,nsmul_eq_mul] at h
      have low := sum_le_sum good
      rw [sum_const,nsmul_eq_mul] at low
      linarith only [h,low,show (0:ℝ) ≤ (S.card:ℝ)*(↑(e+1:ℕ):ℝ) by positivity]
    obtain ⟨i,hi,hi'⟩ := pick
    let T := S.filter fun t => p t i
    have next (t : ι) (ht : t ∈ T) : β*(U.erase i).card + e ≤
        (((U.erase i).filter (p t)).card:ℝ) := by
      obtain ⟨hs,hp⟩ := mem_filter.mp ht
      have a := good t hs
      have b := mul_le_mul_of_nonneg_left
        (show ((U.erase i).card:ℝ) ≤ U.card by exact_mod_cast card_le_card (erase_subset i U)) bp
      have dec := card_erase_add_one (s:=U.filter (p t)) (a:=i) (mem_filter.mpr ⟨hi,hp⟩)
      have d : (((U.erase i).filter (p t)).card:ℝ) + 1 = (U.filter (p t)).card := by
        rw [filter_erase]
        exact_mod_cast dec
      rw [Nat.cast_succ] at a
      linarith only [a,b,d]
    obtain ⟨C,sub,ce,many⟩ := ih T (U.erase i)
      (by rw [card_erase_of_mem hi]; omega) next
    have ni : i ∉ C := fun h => (mem_erase.mp (sub h)).1 rfl
    refine ⟨insert i C,insert_subset hi (sub.trans (erase_subset i _)),by
      rw [card_insert_of_notMem ni,ce],?_⟩
    have inc : (T.filter fun t => ∀ j ∈ C, p t j) ⊆
        S.filter fun t => ∀ j ∈ insert i C, p t j := by
      intro t ht
      obtain ⟨m,h⟩ := mem_filter.mp ht
      obtain ⟨s,v⟩ := mem_filter.mp m
      refine mem_filter.mpr ⟨s,fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl|w
      · exact v
      · exact h j w
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hi' (pow_nonneg bp e)).trans
      (many.trans (by exact_mod_cast card_le_card inc))

theorem resample (S : Finset ι) (U : Finset κ) (e : ℕ) (α β γ : ℝ)
    (up : 0 < U.card) (fit : e ≤ U.card) (ap : 0 ≤ α) (bp : 0 ≤ β)
    (room : β*U.card + e ≤ α*U.card)
    (hits : γ*S.card*U.card ≤ ∑ t ∈ S, ((U.filter (p t)).card:ℝ)) :
    ∃ C ⊆ U, C.card = e ∧
      β^e*((γ-α)*S.card) ≤ ((S.filter fun t => ∀ i ∈ C, p t i).card:ℝ) := by
  let T := S.filter fun t => α*U.card ≤ ((U.filter (p t)).card:ℝ)
  have many : (γ-α)*S.card ≤ (T.card:ℝ) := by
    have upper (t : ι) (_ : t ∈ S) :
        ((U.filter (p t)).card:ℝ) ≤ α*U.card +
        (if α*U.card ≤ ((U.filter (p t)).card:ℝ) then (U.card:ℝ) else 0) := by
      split
      · exact (show ((U.filter (p t)).card:ℝ) ≤ U.card by
          exact_mod_cast card_le_card (filter_subset _ _)).trans (le_add_of_nonneg_left (by positivity))
      · linarith
    have a := hits.trans (sum_le_sum upper)
    rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul] at a
    apply le_of_mul_le_mul_right _ (show 0 < (U.card:ℝ) by positivity)
    unfold T
    linarith only [a]
  obtain ⟨C,sub,ce,b⟩ := extract p T U e β bp fit
    (fun _ ht => room.trans (mem_filter.mp ht).2)
  refine ⟨C,sub,ce,(mul_le_mul_of_nonneg_left many (pow_nonneg bp _)).trans (b.trans ?_)⟩
  have inc : (T.filter fun t => ∀ i ∈ C, p t i) ⊆ S.filter fun t => ∀ i ∈ C, p t i := by
    intro t ht
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ht).1).1,(mem_filter.mp ht).2⟩
  exact_mod_cast card_le_card inc

end Grid396

namespace Law396
open Finset Filter
open scoped Classical Topology

def Grid (u : ℕ) (d : ℝ) : Prop :=
  ∀ D : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
    ∀ B ⊆ range (D*j), B.card = j →
      (((range X).filter fun n => ∀ b ∈ B, Smooth u X (n+1+j*b)).card:ℝ) ≤ (d+δ)^j*X

private theorem chooseScale (d β c : ℝ) (m : ℕ) (dp : 0<d) (gap : d^m<β) (cp : 0<c)
    (q : ℕ) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ e : ℕ in atTop, (d+δ)^(m*e)*((m*e:ℕ):ℝ)*q < β^e*c := by
  have bp := lt_trans (pow_pos dp m) gap
  have ct : ContinuousAt (fun x : ℝ => (d+x)^m) 0 := by fun_prop
  obtain ⟨t,tp,near⟩ := Metric.continuousAt_iff.mp ct (β-d^m) (by linarith)
  let δ := t/2
  have de : 0<δ := by unfold δ;positivity
  have small := near (show dist δ 0 < t by rw [Real.dist_eq,sub_zero,abs_of_pos de];unfold δ;linarith)
  simp only [Real.dist_eq,add_zero] at small
  have bound : (d+δ)^m < β := by linarith [(abs_lt.mp small).2]
  let r := (d+δ)^m/β
  have rp : 0≤r := by unfold r;positivity
  have ru : r<1 := (div_lt_one bp).mpr bound
  have lim : Tendsto (fun e : ℕ => (e:ℝ)*r^e*m*q) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_const_mul_const_pow_of_lt_one 1 rp ru).mul_const (m:ℝ)).mul_const (q:ℝ)
  refine ⟨δ,de,?_⟩
  filter_upwards [lim.eventually (gt_mem_nhds cp)] with e he
  change (e:ℝ)*r^e*m*q < c at he
  unfold r at he
  rw [div_pow] at he
  rw [pow_mul,Nat.cast_mul]
  field_simp at he
  nlinarith only [he]

private theorem spread (u T R B H : ℕ) (A : Finset ℕ) (G : ℕ → Prop)
    (per : ∀ n, G (n+B) ↔ G n) (i : ℕ) (hi : i < H) :
    let S := (range R).filter fun n => G (n+1)
    let p := fun n k => ∀ a ∈ A, Smooth u T (n+B*k+1+a)
    (S.filter fun n => ∀ a ∈ A, Smooth u T (n+1+a)).card ≤
      (S.filter fun n => p n i).card + B*H := by
  intro S p
  have block (x j : ℕ) : G (x+B*j) ↔ G x := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ,←add_assoc,per,ih]
  let V := S.filter fun n => p n i
  have sub : (S.filter fun n => ∀ a ∈ A, Smooth u T (n+1+a)) ⊆
      V.image (fun n => n+B*i) ∪ range (B*H) := by
    intro n hn
    obtain ⟨ns,mask⟩ := mem_filter.mp hn
    obtain ⟨rn,gn⟩ := mem_filter.mp ns
    rw [mem_range] at rn
    by_cases lt : n<B*i
    · exact mem_union.mpr (.inr (mem_range.mpr (lt.trans_le (Nat.mul_le_mul_left B hi.le))))
    have back : n-B*i+B*i=n := by omega
    refine mem_union.mpr (.inl (mem_image.mpr ⟨n-B*i,mem_filter.mpr ⟨?_,?_⟩,back⟩))
    · refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
      apply (block _ i).mp
      rwa [show n-B*i+1+B*i=n+1 by omega]
    · unfold p
      rwa [back]
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le (card_range _).le))

private theorem pack (u T R j e H B : ℕ) (A C S : Finset ℕ)
    (jp : 0<j) (large : j^u≤T) (size : T≤R) (start : S ⊆ range R)
    (sub : C ⊆ range H) (ce : C.card=e) (tot : A.card*e=j)
    (width : ∀ a∈A,a<B) :
    ∃ W ⊆ range (B*H), W.card=j ∧
      (S.filter fun n => ∀ k∈C, ∀ a∈A, Smooth u T (n+B*k+1+a)).card ≤
        ((range (j*R)).filter fun n => ∀ w∈W, Smooth u (j*R) (n+1+j*w)).card := by
  let f := fun z : ℕ × ℕ => B*z.1+z.2
  let W := (C ×ˢ A).image f
  have pair (i k a b : ℕ) (ha : a<B) (hb : b<B) (eq : B*i+a=B*k+b) : i=k := by
    rcases lt_trichotomy i k with h|h|h
    · have t := Nat.mul_le_mul_left B (show i+1 ≤ k by omega)
      rw [Nat.mul_succ] at t;omega
    · exact h
    · have t := Nat.mul_le_mul_left B (show k+1 ≤ i by omega)
      rw [Nat.mul_succ] at t;omega
  refine ⟨W,?_,?_,?_⟩
  · intro w hw
    obtain ⟨⟨i,a⟩,src,rfl⟩ := mem_image.mp hw
    obtain ⟨ic,aa⟩ := mem_product.mp src
    have t := Nat.mul_le_mul_left B (show i+1 ≤ H from mem_range.mp (sub ic))
    rw [Nat.mul_succ] at t
    exact mem_range.mpr ((Nat.add_lt_add_left (width a aa) (B*i)).trans_le t)
  · have inj : Set.InjOn f ↑(C ×ˢ A) := by
      rintro ⟨i,a⟩ hi ⟨k,b⟩ hk eq
      have e := pair i k a b (width a (mem_product.mp hi).2) (width b (mem_product.mp hk).2) eq
      subst k
      exact Prod.ext rfl (Nat.add_left_cancel eq)
    unfold W
    rw [card_image_of_injOn inj,card_product,ce,mul_comm,tot]
  · refine card_le_card_of_injOn (fun n => j*(n+1)-1) ?_ ?_
    · intro n hn
      obtain ⟨s,h⟩ := mem_filter.mp hn
      have pos : 0<j*(n+1) := by positivity
      have le := Nat.mul_le_mul_left j (show n+1≤R from mem_range.mp (start s))
      refine mem_filter.mpr ⟨mem_range.mpr (by change j*(n+1)-1<j*R; omega),?_⟩
      intro w hw
      obtain ⟨⟨i,a⟩,src,rfl⟩ := mem_image.mp hw
      obtain ⟨ic,aa⟩ := mem_product.mp src
      change Smooth u (j*R) (j*(n+1)-1+1+j*(B*i+a))
      rw [Nat.sub_add_cancel pos,←mul_add,show n+1+(B*i+a)=n+B*i+1+a by omega]
      intro p hp dvd
      apply le_trans _ (size.trans (Nat.le_mul_of_pos_left _ jp))
      rcases hp.dvd_mul.mp dvd with h0|h0
      · exact (Nat.pow_le_pow_left (Nat.le_of_dvd jp h0) u).trans large
      · exact h i ic a aa p hp h0
    · intro n _ m _ eq
      have a : 0<j*(n+1) := by positivity
      have b : 0<j*(m+1) := by positivity
      change j*(n+1)-1=j*(m+1)-1 at eq
      have same : j*(n+1)=j*(m+1) := by omega
      exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left jp same)

set_option maxHeartbeats 900000 in
private theorem many (u q T B H e : ℕ) (A : Finset ℕ) (G : ℕ → Prop)
    (per : ∀ n, G (n+B) ↔ G n)
    (d ε η : ℝ) (dp : 0<d) (et : 0<η) (scale : 4*η*q=ε)
    (hp : 0<H) (eh : e≤H) (room : (e:ℝ) ≤ η*H)
    (large : ((B*H:ℕ):ℝ) ≤ η*q*T)
    (bad : ε*T < err u q T d A G) :
    let S := (range (q*T)).filter fun n => G (n+1)
    ∃ C ⊆ range H, C.card=e ∧ (d^A.card+η)^e*(η*ε*T) ≤
      ((S.filter fun n => ∀ k∈C, ∀ a∈A, Smooth u T (n+B*k+1+a)).card:ℝ) := by
  intro S
  let β := d^A.card+η
  let α := β+η
  let γ := α+η
  let p := fun n k => ∀ a∈A, Smooth u T (n+B*k+1+a)
  let F := S.filter fun n => ∀ a∈A, Smooth u T (n+1+a)
  have eb : err u q T d A G = (F.card:ℝ)-S.card*d^A.card := by
    unfold err F S hit
    rw [←sum_filter,sum_sub_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  rw [eb] at bad
  have fc : (F.card:ℝ) ≤ S.card := by exact_mod_cast card_le_card (filter_subset _ _)
  have sc : (S.card:ℝ) ≤ q*(T:ℝ) := by
    exact_mod_cast (card_le_card (filter_subset _ _)).trans (card_range _).le
  have low : ε*T ≤ S.card := by linarith only [fc,bad,show 0 ≤ (S.card:ℝ)*d^A.card by positivity]
  have high : γ*S.card + (↑(B*H:ℕ):ℝ) ≤ (F.card:ℝ) := by
    unfold γ α β
    rw [←scale] at bad
    linarith only [large,bad,mul_le_mul_of_nonneg_left sc et.le]
  have rows : γ*S.card*(↑(range H).card:ℝ) ≤ ∑ t∈S, ((@Finset.filter ℕ (p t) (fun i => Classical.propDecidable (p t i)) (range H)).card:ℝ) := by
    rw [Grid396.exchange p]
    have col (i : ℕ) (hi : i∈range H) : γ*S.card ≤ ((@Finset.filter ℕ (fun n => p n i) (fun n => Classical.propDecidable (p n i)) S).card:ℝ) := by
      have h : (F.card:ℝ) ≤ ((S.filter (fun n => p n i)).card:ℝ)+(↑(B*H:ℕ):ℝ) := by
        exact_mod_cast spread u T (q*T) B H A G per i (mem_range.mp hi)
      have same : S.filter (fun n => p n i) =
          @Finset.filter ℕ (fun n => p n i) (fun n => Classical.propDecidable (p n i)) S := by
        ext n
        simp
      rw [same] at h
      linarith only [high,h]
    have s := sum_le_sum col
    rwa [sum_const,nsmul_eq_mul,mul_comm (↑(range H).card:ℝ)] at s
  obtain ⟨C,sub,ce,some⟩ := Grid396.resample p S (range H) e α β γ
    (by simpa using hp) (by simpa using eh) (by unfold α β;positivity) (by unfold β;positivity)
    (by rw [card_range];unfold α;linarith) rows
  refine ⟨C,sub,ce,le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by positivity : 0 ≤ d^A.card+η) e)) (some.trans ?_)⟩
  · unfold γ
    rw [add_sub_cancel_left,mul_assoc]
    exact mul_le_mul_of_nonneg_left low et.le
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro t ht
    simp only [mem_filter] at ht ⊢
    exact ht

set_option maxHeartbeats 1000000 in
theorem grid (u : ℕ) (d : ℝ) (dp : 0 < d) (_du : d ≤ 1) (bound : Grid u d) :
    Upper u d := by
  intro A q qp G P pp mask ε ep
  by_cases emp : A=∅
  · exact Eventually.of_forall fun T => by simp [err,emp,hit];positivity
  have mp : 0 < A.card := card_pos.mpr (nonempty_iff_ne_empty.mpr emp)
  let η := ε/(4*q)
  have et : 0<η := by unfold η;positivity
  have scale : 4*η*q=ε := by unfold η;field_simp
  obtain ⟨δ,de,small⟩ := chooseScale d (d^A.card+η) (η*ε) A.card dp (by linarith)
    (by positivity) q
  obtain ⟨K,hK⟩ := exists_nat_gt (1/η)
  have kp : 0<K := by exact_mod_cast (show (0:ℝ)<K by exact (by positivity : (0:ℝ)<1/η).trans hK)
  let B := P*(A.sup id + 1)
  have width (a : ℕ) (ha : a∈A) : a<B :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (le_sup (f:=id) ha)) (Nat.le_mul_of_pos_left _ pp)
  have per (n : ℕ) : G (n+B) ↔ G n := by
    have h (j : ℕ) : G (n+P*j) ↔ G n := by
      induction j with
      | zero => simp
      | succ j ih => rw [Nat.mul_succ,←add_assoc,mask,ih]
    exact h _
  have grow : Tendsto (fun e : ℕ => A.card*e) atTop atTop :=
    tendsto_atTop_mono (fun e => Nat.le_mul_of_pos_left e mp) tendsto_id
  obtain ⟨e,he,g,epos⟩ := (small.and ((grow.eventually (bound (B*K) δ de)).and
    (eventually_ge_atTop 1))).exists
  let j := A.card*e
  let H := K*e
  have pe : 0<e := epos
  have jp : 0<j := Nat.mul_pos mp pe
  have eh : e≤H := Nat.le_mul_of_pos_left _ kp
  have hp : 0<H := pe.trans_le eh
  have room : (e:ℝ) ≤ η*H := by
    unfold H
    rw [Nat.cast_mul,←mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by linarith [(div_lt_iff₀ et).mp hK])
  have grow' : Tendsto (fun T : ℕ => j*(q*T)) atTop atTop :=
    tendsto_atTop_mono (fun T => (Nat.le_mul_of_pos_left T qp).trans
      (Nat.le_mul_of_pos_left _ jp)) tendsto_id
  obtain ⟨N,nb⟩ := exists_nat_gt (((B*H:ℕ):ℝ)/(η*q))
  filter_upwards [grow'.eventually g,eventually_ge_atTop N,eventually_ge_atTop (j^u),
    eventually_ge_atTop 1] with T all tn sz tp
  have large : ((B*H:ℕ):ℝ) ≤ η*q*T := by
    have t : (↑(B*H:ℕ):ℝ)/(η*q) ≤ T := nb.le.trans (by exact_mod_cast tn)
    rw [mul_comm (η*q)]
    exact (div_le_iff₀ (by positivity : (0:ℝ)<η*q)).mp t
  by_contra! bad
  let S := (range (q*T)).filter fun n => G (n+1)
  obtain ⟨C,sub,ce,low⟩ := many u q T B H e A G per d ε η dp et scale hp eh room large bad
  obtain ⟨W,sW,cW,high⟩ := pack u T (q*T) j e H B A C S jp sz (Nat.le_mul_of_pos_left _ qp)
    (filter_subset _ _) sub ce rfl width
  have wh : W ⊆ range (B*K*j) := sW.trans (range_mono (by
    unfold H j
    rw [←mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ mp)))
  have top := all W wh cW
  have upper := low.trans ((Nat.cast_le.mpr high).trans top)
  change (d^A.card+η)^e*(η*ε*T) ≤ (d+δ)^j*((j*(q*T):ℕ):ℝ) at upper
  push_cast at upper
  change (d+δ)^j * j*q < (d^A.card+η)^e*(η*ε) at he
  have no := mul_lt_mul_of_pos_right he (show (0:ℝ)<T by exact_mod_cast tp)
  linarith only [upper,no]

end Law396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1.H1 := Law396.grid
