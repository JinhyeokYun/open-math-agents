import OMAReductions.R_mo_506044_R3_H1_R2_H2_R2
import Mathlib

/-
McKay's problem, https://mathoverflow.net/questions/506044.
Derived from our direct proof #391822 and the estimates in #387843.
The reduction uses the published R3.H1.R2. It requires no other
unmerged reduction. All contributors are credited below.
-/

namespace RecoveryPart

/-!
# Recovering the physical McKay bound from an interval of prices

Source https://mathoverflow.net/questions/506044 by Brendan McKay.
The problem was formalized by @SantaDemolisher. We follow @Falcury
and the R3 contributors in treating both sizes with the same pair
calculus. The score count below is from @samuelmichelich in R4 and
the edge avoidance sum is from @Jianxiang21. The signed cubic estimate
and the moment decomposition were developed in our earlier R4 work.
Source https://github.com/lefttosolve2/open-math-agents/pull/383272

Positive matrices at two fees are interpolated for each support.
At the prescribed fee the target has contact, so the four missing
coordinates follow from the value and three derivatives. The two
signed comparisons cover every input. Only the winning support must
be integral. Realizing that support gives a normalized optimal pair
weight and another one on the complementary slice.
-/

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

noncomputable section
namespace SliceGap
open Finset OMA.S_mo_506044

def raw (a b c x : ℝ) := a + b*x + c*x*(x-1)

def Conclusion (n k : ℕ) :=
  ∃ (A : Finset (Fin n)) (α β : ℝ),
    0 < moment k 2 (twoClass A α β) ∧
    IsLeast (admissible n k)
      (moment k 4 (twoClass A α β) / (moment k 2 (twoClass A α β)) ^ 2)

end SliceGap
namespace SliceMoments

def pc (n k j : ℕ) : ℝ := 4^j * ((n-2*j).choose (k-j) : ℝ)
def qc (n k j : ℕ) : ℝ := 4^j * (((n-1-2*j).choose (k-1-j) : ℝ) - (n-1-2*j).choose (k-j))

end SliceMoments
namespace SliceCubic

structure Calibration where
  p : ℝ
  k : ℝ
  h : ℝ
  m : ℝ
  v : ℝ
  hp : 0 < p

def Calibration.compatible (P Q : Calibration) : Prop :=
  64 * |P.m-Q.m| ≤ P.h+Q.h ∧ 12 * |P.v-Q.v| ≤ P.k+Q.k

/-- A calibration for a candidate is independent of the input score.
In applications h=1/n, η=n/(n-1), H=t*n/(2*(n-2)), w²=h+t²/4. -/
structure Spec where
  h : ℝ
  η : ℝ
  H : ℝ
  t : ℝ
  w : ℝ
  ρ : ℝ
  c : ℝ
  L : ℝ
  hη : 0 ≤ η
  hH : η*(H+t/2) = 2*H
  hw : 0 < w
  hρ : 0 < ρ
  hc : 0 < c
  hL : 0 ≤ L

def Spec.data (D : Spec) : Calibration :=
  ⟨D.w*D.ρ, D.w/D.ρ, D.L*D.w, D.η*D.h/D.c, 2*D.H/D.ρ, mul_pos D.hw D.hρ⟩

end SliceCubic
namespace MarkTrace
open Finset SliceCubic
namespace Cone
variable (G : ℕ → ℝ)

def m0 (x y z : ℝ) :=
  x^2*G 0 + 2*x*y*G 1 + 2*x*z*G 2 + y^2*G 16 + 2*y*z*G 3 + z^2*G 4

def m1 (x y z t : ℝ) :=
  x^2*G 1 + 2*x*y*G 17 + 2*x*z*G 9 + 2*x*t*G 5 +
  y^2*G 21 + 2*y*z*G 14 + 2*y*t*G 7 + z^2*G 12 + 2*z*t*G 6 + t^2*G 8

def m2 (x y z t a b : ℝ) :=
  x^2*G 2+2*x*y*G 9+2*x*a*G 10+2*x*b*G 18+
  y^2*(G 16-G 21)+2*y*a*(G 12-G 7)+
  (2*y*b+2*z*t)*G 20+a^2*(G 13-G 8)+2*a*b*G 15+b^2*G 22+
  (z^2+t^2)*G 7+2*(z+t)*(x*G 5+y*G 14+a*G 11+b*G 19)

def m3 (x y a b : ℝ) :=
  (a^2+2*b^2)*(x^2*(G 3-2*G 7) + 2*x*y*G 11 + y^2*(G 8-G 22)) +
  (4*a*b+2*b^2)*(x^2*(G 12-G 7) + 2*x*y*(G 6-G 19) + y^2*G 15)

def m4 (a b : ℝ) :=
  (a^2+2*b^2)*(G 4-4*G 8+2*G 22) + (4*a*b+2*b^2)*(G 13-2*G 8+G 22)

variable (N : ℝ)

def s1 (x y z t : ℝ) := N*m1 G x y z t - m0 G 0 y t

def s2 (x y z a b : ℝ) :=
  (N-1)*(N-2)*m2 G x y z z a b - 2*(N-1)*m1 G 0 (-y) z (b-a) +
  m0 G 0 (-y) (b-a)

def t2 := (N-3)*(N*m2 G 0 0 1 (-1) 0 0 - 2*m1 G 0 0 (-1) 0)

def s3 (x y : ℝ) :=
  (N-2)*(N-3)*(N-4)*m3 G x y 1 1 -
  3*(N-2)*(N-3)*m2 G 0 0 (-2*x) (-2*x) y (-2*y) +
  3*(N-2)*m1 G 0 0 (-2*x) (-3*y) - m0 G 0 0 (-3*y)

def t3 (x y : ℝ) := (N-5)*(
  (N-1)*(N-3)*m3 G x y 2 (-1) - 2*(N-1)*m2 G 0 0 (-x) (2*x) (-y) (-y) -
  (N-4)*m2 G 0 0 x x (-2*y) (-2*y) + (3/2)*m1 G 0 0 (2*x) 0)

def s4 :=
  (N-3)*(N-4)*(N-5)*(N-6)*m4 G 1 1 -
  4*(N-3)*(N-4)*(N-5)*m3 G 0 1 (-2) (-2) +
  6*(N-3)*(N-4)*m2 G 0 0 0 0 (-2) 4 -
  4*(N-3)*m1 G 0 0 0 6 + m0 G 0 0 6

def t4 := (N-6)*(N-7)*(
  (N-2)*(N-3)*m4 G 2 (-1) - 4*(N-2)*m3 G 0 1 2 (-1) + 12*m2 G 0 0 0 0 (-1) (-1))

end Cone

def denominator (G : ℕ → ℝ) (P : ℕ → ℝ) :=
  P 0^2*G 0 + 2*P 0*P 1*G 1 + 4*P 0*P 2*G 2 + 4*P 1*P 2*G 3 + 4*P 2^2*G 4 + P 1^2*G 16

def numerator (G : ℕ → ℝ) (P T : ℕ → ℝ) :=
  P 0*G 0 + 6*P 1*G 1 + 12*P 2*G 2 +
  4*(-2*T 1*G 17 + 6*P 2*G 9 - 24*T 2*G 5 + 8*P 3*G 10 + 16*(P 2-P 3)*G 18) +
  3*P 2*G 16 + (4*P 1-6*P 2)*G 21 - 48*T 2*G 14 +
  12*P 3*G 3 + 48*P 3*G 12 + 24*(4*P 2-6*P 3)*G 7 +
  96*(P 2-P 3)*G 20 - 192*T 3*(G 6+G 11) + 32*(12*T 3-8*T 2)*G 19 +
  12*P 4*G 4 + 48*P 4*G 13 + 48*(4*P 3-6*P 4)*G 8 +
  8*(16*P 2-48*P 3+36*P 4)*G 22 + 384*(P 3-P 4)*G 15

open Cone

structure Term where
  a : ℝ
  b : ℝ
  c : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  t : ℝ

namespace Term
variable (A B : Term)

def add (A B : Term) : Term :=
  ⟨A.a+B.a,A.b+B.b,A.c+B.c,A.x+B.x,A.y+B.y,A.z+B.z,A.t+B.t⟩

def square (G : ℕ → ℝ) (N : ℝ) :=
  N*m0 G A.a A.b A.c + m1 G A.x A.y A.z A.t +
    2*(A.a*(A.y*G 1 + A.t*G 2) + A.b*(A.y*G 16 + A.t*G 3) + A.c*(A.y*G 3 + A.t*G 4))

def pair (G : ℕ → ℝ) (N : ℝ) :=
  ((A.add B).square G N - A.square G N - B.square G N)/2

def times (w₁ : ℝ) (A : Term) : Term :=
  ⟨w₁*A.a,w₁*A.b,w₁*A.c,w₁*A.x,w₁*A.y,w₁*A.z,w₁*A.t⟩

def sub (A B : Term) := A.add (B.times (-1))

end Term

structure Piece where
  scale : ℝ
  X : Term
  Y : Term

def expand (P : List Piece) (G : ℕ → ℝ) (N : ℝ) : ℝ :=
  (P.map fun p => p.scale * p.X.pair p.Y G N).sum

def atom (i j : ℕ) : ℝ := if i=j then 1 else 0

inductive Ray where
  | scalar (x y z : ℝ)
  | line (x y z t : ℝ)
  | pair (x y z a b : ℝ)
  | minus
  | triangle (x y : ℝ)
  | hook (x y : ℝ)
  | quad
  | crossed

namespace Ray

def value (N : ℝ) (G : ℕ → ℝ) : Ray → ℝ
  | .scalar x y z => m0 G x y z
  | .line x y z t => s1 G N x y z t
  | .pair x y z a b => s2 G N x y z a b
  | .minus => t2 G N
  | .triangle x y => s3 G N x y
  | .hook x y => t3 G N x y
  | .quad => s4 G N
  | .crossed => t4 G N

end Ray

structure Square where
  weight : ℝ
  ray : Ray
  hw : 0 ≤ weight

def budget (C : List Square) (N : ℝ) (G : ℕ → ℝ) :=
   (C.map fun q => q.weight*q.ray.value N G).sum

def SignedBy (N : ℝ) (target : (ℕ → ℝ) → ℝ) : Prop :=
  ∃ C : List Square, ∀ i : ℕ, i < 23 → target (atom i) = budget C N (atom i)

structure Device where
  D : Spec
  α : ℝ
  β : ℝ
  γ : ℝ
  hα : D.L^2 ≤ α
  hβ : 0 ≤ β
  hγ : 0 ≤ γ

namespace Device
variable (K : Device)

def Z : Term := ⟨K.α,K.β,K.γ,0,0,0,0⟩
def U : Term := ⟨0,1/K.D.ρ^2,0,0,0,0,0⟩
def A : Term :=
  let D := K.D
  Term.times (1/D.w^2) ⟨D.η*(D.h/D.c)^2,D.H^2/D.ρ^2,0,D.η*D.h*D.t/(D.c*D.ρ),
    D.η*((D.t/2)^2-D.H^2)/D.ρ^2,-2*D.H/D.ρ,1⟩
def J : Term :=
  let D := K.D
  Term.times (1/D.w) ⟨0,-D.H/D.ρ^2,0,D.η*D.h/(D.c*D.ρ),
    D.η*(D.t/2+D.H)/D.ρ^2,1/D.ρ,0⟩

end Device

structure Tariff where
  mixed : Bool

def Tariff.A (f : Tariff) : ℝ := if f.mixed then 9/16 else 1
def Tariff.B (f : Tariff) : ℝ := if f.mixed then 3/32 else 1/40
def Tariff.C (f : Tariff) : ℝ := if f.mixed then -1/4 else 0
def Tariff.D (f : Tariff) : ℝ := if f.mixed then 2 else 3

namespace Tariff
variable (C : Tariff) (K : Device)

def localTerms (e : ℝ) : List Piece :=
  let A := K.A.sub K.Z
  let B := K.U.sub K.Z
  [⟨C.A,A,A⟩,⟨C.B,B,B⟩,⟨C.C,A,B⟩,⟨C.D,K.U,K.A⟩,⟨-C.D,K.J,K.J⟩,
    ⟨e/4,K.J,K.A.sub (K.Z.times 3)⟩]

def low (N s : ℝ) (G : ℕ → ℝ) :=
  expand (C.localTerms K 1) G N +
    (2*s-N)/4 * K.U.pair ((K.Z.times 3).sub K.U) G N / N

def high (N s : ℝ) (G : ℕ → ℝ) :=
  expand (C.localTerms K (-1)) G N +
    (N-2*s)/4 * K.Z.pair (K.Z.add K.U) G N / N

end Tariff

namespace Plain

def moment (N k s : ℕ) (a b c : ℝ) : ℕ → ℕ → ℝ
  | 0, j => (s.choose j : ℝ)*k.choose j / (N.choose j : ℝ)
  | r+1, j =>
    (a+b*j+c*j*(j-1))*moment N k s a b c r j +
    (j+1:ℝ)*(b+2*c*j)*moment N k s a b c r (j+1) +
    (j+1:ℝ)*(j+2:ℝ)*c*moment N k s a b c r (j+2)

open SliceGap

def Attains (N k s : ℕ) (L : ℝ) : Prop :=
  s ≤ N ∧ ∃ a b c : ℝ, 0 < raw a b c k ∧ 0 < raw a b c s ∧
    0 < moment N k s a b c 2 0 ∧
    L*(moment N k s a b c 2 0)^2 ≤ moment N k s a b c 4 0

end Plain

def P (N k j : ℕ) := SliceMoments.pc N k j / (N.choose k : ℝ)
def T (N k j : ℕ) := SliceMoments.qc N k j / (N.choose k : ℝ)

def axisGap (N k : ℕ) (L : ℝ) (G : ℕ → ℝ) :=
  L*denominator G (P N k) - numerator G (P N k) (T N k)

structure Chart where
  K : Device
  C : Tariff
  a : ℝ
  t : ℝ

namespace Chart

def Valid (D : Chart) (N : ℕ) :=
  ((N:ℝ)-1)*(D.K.D.η-1) = 1 ∧ 2*D.a ≤ N ∧ 0 ≤ D.t

def left (A : Chart) (N k : ℕ) (L : ℝ) (G : ℕ → ℝ) :=
  axisGap N k L G - A.t * A.C.low A.K N A.a G

def right (B : Chart) (N k : ℕ) (L : ℝ) (G : ℕ → ℝ) :=
  axisGap N k L G - B.t * B.C.high B.K N B.a G

end Chart

def ScalarTest (N k : ℕ) : Prop :=
  ∃ r s : ℕ, ∃ L a b : ℝ, ∃ A B : Chart,
    Plain.Attains N k r L ∧ a ≤ L ∧ b ≤ L ∧
    A.Valid N ∧ B.Valid N ∧ A.K.D.data.compatible B.K.D.data ∧
    (s:ℝ) ≤ A.a ∧ B.a ≤ (s:ℝ)+1 ∧
    SignedBy N (A.left N k a) ∧ SignedBy N (B.right N k b)

end MarkTrace
end

open Finset

namespace SliceGap
open Finset OMA.S_mo_506044
noncomputable section
variable {n k l : ℕ}

abbrev Weight (n : ℕ) := Finset (Fin n) → ℝ
def score (w : Weight n) (X : Finset (Fin n)) : ℝ :=
  ∑ e ∈ X.powersetCard 2, w e

variable {Ω : Type*} (E : (Ω → ℝ) →ₗ[ℝ] ℝ)

def energy (F : Ω → ℝ) := E fun i => F i ^ 2
def quartic (F : Ω → ℝ) := E fun i => F i ^ 4

def samples (V : Type*) [Fintype V] (k : ℕ) := (univ : Finset V).powersetCard k

def avg (V : Type*) [Fintype V] (k : ℕ) : (Finset V → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ W ∈ samples V k, f W) / (samples V k).card
  map_add' f g := by simp only [Pi.add_apply, sum_add_distrib, add_div]
  map_smul' c f := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ← mul_sum,mul_div_assoc]

theorem sample_pos {v k : ℕ} (hv : k ≤ v) : 0 < ((samples (Fin v) k).card : ℝ) := by
  simp only [samples,card_powersetCard,card_univ,Fintype.card_fin]
  exact_mod_cast Nat.choose_pos hv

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

def testShape (A : Finset (Fin n)) (a b d : ℝ) (W : Finset (Fin n)) :=
  raw a b d (W ∩ A).card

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

namespace Chambers

def Witness (n k : ℕ) (L : ℝ) : Prop :=
  ∃ (A : Finset (Fin n)) (a b d : ℝ),
    0 < raw a b d k ∧ 0 < raw a b d A.card ∧
    0 < energy (avg (Fin n) k) (testShape A a b d) ∧
    L * (energy (avg (Fin n) k) (testShape A a b d))^2 ≤
      quartic (avg (Fin n) k) (testShape A a b d)

end Chambers
end
end SliceGap

noncomputable section
namespace SliceMoments
open Finset
variable {ι : Type*} [DecidableEq ι]

abbrev Obs (ι : Type*) := Finset ι → ℝ

def X (p : ℝ) (i : ι) : Obs ι :=
  fun S => (if i ∈ S then (2:ℝ) else 0) - 2*p

def q (p : ℝ) := 4*p*(1-p)

def r (p : ℝ) := 2*(1-2*p)*q p

def s (p : ℝ) := 4*q p-6*(q p)^2

def test (p : ℝ) (V : Finset ι) (f : Obs ι) :=
  ∑ A ∈ V.powerset, p^A.card * (1-p)^(V.card-A.card) * f A

variable [Fintype ι]

def E (p : ℝ) : Obs ι →ₗ[ℝ] ℝ where
  toFun := test p univ
  map_add' f g := by simp [test,mul_add,sum_add_distrib]
  map_smul' c f := by
    simp only [test,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    apply sum_congr rfl
    intros
    ring

def Flip (i : ι) (f df : Obs ι) : Prop :=
  ∀ A : Finset ι, i ∉ A → df (insert i A) = df A ∧ f (insert i A) = f A + 2*df A

def Fixed (i : ι) (f : Obs ι) : Prop :=
  ∀ A : Finset ι, i ∉ A → f (insert i A) = f A

lemma E_one (p : ℝ) : E p (1 : Obs ι) = 1 := by
  change test p _ _ = _
  unfold test
  simp only [Pi.one_apply,mul_one]
  have e := prod_add (fun _ : ι => p) (fun _ : ι => 1-p) univ
  simp only [show p + (1-p) = 1 by ring,prod_const_one,prod_const,card_sdiff_of_subset (subset_univ _)] at e
  exact e.symm

lemma E_cancel (p : ℝ) (i : ι) (f : Obs ι)
    (hf : ∀ A, i ∉ A → (1-p)*f A+p*f (insert i A)=0) : E p f = 0 := by
  let V : Finset ι := univ.erase i
  have h : i ∉ V := notMem_erase i univ
  have e : insert i V = univ := insert_erase (mem_univ i)
  change test p univ f = _
  rw [← e,test,sum_powerset_insert h,← sum_add_distrib]
  apply sum_eq_zero
  intro A hA
  have H : A ⊆ V := mem_powerset.mp hA
  have H' : i ∉ A := fun hi => h (H hi)
  have he : V.card+1-A.card = V.card-A.card+1 :=
    by have := card_le_card H; omega
  rw [card_insert_of_notMem h,card_insert_of_notMem H',he,Nat.add_sub_add_right,
      pow_succ,pow_succ]
  linear_combination p^A.card * (1-p)^(V.card-A.card) * hf A H'

set_option maxHeartbeats 1200000 in
lemma by_parts (p : ℝ) (i : ι) {A B C dA dB dC W : Obs ι}
    (ha : Flip i A dA) (hb : Flip i B dB) (hc : Flip i C dC) (hw : Fixed i W) :
    E p (X p i * W * A * B * C) =
     q p * (E p (W*dA*B*C) + E p (W*A*dB*C) + E p (W*A*B*dC)) +
     r p * (E p (W*dA*dB*C) + E p (W*dA*B*dC) + E p (W*A*dB*dC)) +
     s p * E p (W*dA*dB*dC) := by
  have z := E_cancel p i (X p i * W * A * B * C -
      (q p • (W*dA*B*C + W*A*dB*C + W*A*B*dC) +
       r p • (W*dA*dB*C + W*dA*B*dC + W*A*dB*dC) +
       s p • (W*dA*dB*dC))) (by
    intro T h
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      X,h,mem_insert_self,if_true,if_false,hw T h,(ha T h).1,(ha T h).2,
      (hb T h).1,(hb T h).2,(hc T h).1,(hc T h).2,r,s,q]
    ring)
  simpa only [map_sub,map_add,map_smul,smul_eq_mul,sub_eq_zero] using z

omit [Fintype ι] in
lemma const_step (i : ι) : Flip i (1 : Obs ι) 0 := by
  intro A h
  simp

omit [Fintype ι] in
lemma const_fixed (i : ι) : Fixed i (1 : Obs ι) := fun _ _ => rfl
end SliceMoments
end

/-! Centered sign moments for a linear form and a hollow symmetric quadratic form. -/
noncomputable section
namespace SliceMoments
open Finset
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

structure Hollow (B : ι → ι → ℝ) : Prop where
  diag : ∀ i, B i i = 0
  symm : ∀ i j, B i j = B j i

def L (p : ℝ) (a : ι → ℝ) : Obs ι := ∑ i, a i • X p i

def Q (p : ℝ) (B : ι → ι → ℝ) : Obs ι := ∑ i, X p i * L p (B i)

lemma L_change (p : ℝ) (i : ι) (a : ι → ℝ) (T : Finset ι) (hi : i ∉ T) :
    L p a (insert i T) = L p a T + 2 * a i := by
  have e (j : ι) : X p j (insert i T) = X p j T + if j = i then 2 else 0 := by
    by_cases h : j = i
    · subst j; simp [X,hi]; ring
    · simp [X,h]
  simp only [L,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,e,mul_add,mul_ite,mul_zero,
    sum_add_distrib,Fintype.sum_ite_eq']
  ring

lemma L_flip (p : ℝ) (i : ι) (a : ι → ℝ) :
    Flip i (L p a) (a i • (1 : Obs ι)) := by
  intro T hi
  simp [L_change p i a T hi]

variable {B : ι → ι → ℝ}

lemma L_fixed (p : ℝ) (i : ι) (hB : Hollow B) : Fixed i (L p (B i)) := by
  intro T hi
  simp [L_change p i _ T hi,hB.diag]

lemma Q_flip (p : ℝ) (i : ι) (hB : Hollow B) :
    Flip i (Q p B) ((2:ℝ) • L p (B i)) := by
  intro T hi
  constructor
  · simp only [Pi.smul_apply,L_fixed p i hB T hi]
  have e (j : ι) : X p j (insert i T) * L p (B j) (insert i T) =
      X p j T * L p (B j) T + 2 * (B i j * X p j T) +
      if j = i then 2 * L p (B i) T else 0 := by
    rw [L_change p i _ T hi]
    by_cases h : j = i
    · subst j; simp [X,hi,hB.diag]; ring
    · simp [X,h,hB.symm j i]; ring
  simp only [Q,Finset.sum_apply,Pi.mul_apply,e,sum_add_distrib,← mul_sum,
    Fintype.sum_ite_eq',Pi.smul_apply,smul_eq_mul]
  have l : ∑ j, B i j * X p j T = L p (B i) T := by
    simp only [L,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [l]
  ring

lemma EL_mul (p : ℝ) (a : ι → ℝ) (Y : Obs ι) :
    E p (L p a * Y) = ∑ i, a i * E p (X p i * Y) := by
  simp only [L,sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]

lemma EQ_mul (p : ℝ) (B : ι → ι → ℝ) (Y : Obs ι) :
    E p (Q p B * Y) = ∑ i, E p (X p i * L p (B i) * Y) := by
  simp only [Q,sum_mul,map_sum]

lemma X_fixed (p : ℝ) (i : ι) {W : Obs ι} (hw : Fixed i W) :
    E p (X p i * W) = 0 := by
  simpa using by_parts p i (const_step i) (const_step i) (const_step i) hw

lemma EL (p : ℝ) (a : ι → ℝ) : E p (L p a) = 0 := by
  have e (i : ι) : E p (X p i) = 0 := by simpa using X_fixed p i (const_fixed i)
  simp [L,map_sum,e]

lemma EQ (p : ℝ) (hB : Hollow B) : E p (Q p B) = 0 := by
  simp only [Q,map_sum]
  exact sum_eq_zero fun i _ => X_fixed p i (L_fixed p i hB)

lemma EXL (p : ℝ) (i : ι) (a : ι → ℝ) : E p (X p i * L p a) = q p * a i := by
  simpa [map_smul,E_one] using by_parts p i (L_flip p i a) (const_step i) (const_step i) (const_fixed i)

lemma EXQ (p : ℝ) (i : ι) (hB : Hollow B) : E p (X p i * Q p B) = 0 := by
  simpa [map_smul,EL] using by_parts p i (Q_flip p i hB) (const_step i) (const_step i) (const_fixed i)

lemma ELL (p : ℝ) (a b : ι → ℝ) :
    E p (L p a * L p b) = q p * ∑ i, a i * b i := by
  rw [EL_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [EXL]
  ring

lemma ELQ (p : ℝ) (a : ι → ℝ) (hB : Hollow B) : E p (L p a * Q p B) = 0 := by
  simp only [EL_mul,EXQ p _ hB,mul_zero,sum_const_zero]

lemma EQQ (p : ℝ) (hB : Hollow B) :
    E p (Q p B * Q p B) = 2 * q p ^ 2 * ∑ i, ∑ j, (B i j)^2 := by
  rw [EQ_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  have z := by_parts p i (Q_flip p i hB) (const_step i) (const_step i) (L_fixed p i hB)
  simp only [mul_one,mul_zero,map_zero,add_zero,mul_smul_comm,map_smul,smul_eq_mul,
    ELL] at z
  rw [z]
  simp only [sq]
  ring

end SliceMoments
end

noncomputable section
namespace SliceMoments
open Finset
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {B : ι → ι → ℝ}

lemma ELLL (p : ℝ) (a b c : ι → ℝ) :
    E p (L p a * L p b * L p c) = r p * ∑ i, a i * b i * c i := by
  rw [mul_assoc,EL_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  have z := by_parts p i (L_flip p i b) (L_flip p i c) (const_step i) (const_fixed i)
  simp [map_smul,E_one,EL] at z
  rw [← mul_assoc,z]
  ring

lemma ELLQ (p : ℝ) (a b : ι → ℝ) (hB : Hollow B) :
    E p (L p a * L p b * Q p B) = 2 * q p^2 * ∑ i, a i * ∑ j, b j * B i j := by
  rw [mul_assoc,EL_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  have z := by_parts p i (L_flip p i b) (Q_flip p i hB) (const_step i) (const_fixed i)
  simp [map_smul,EQ p hB,EL,ELL] at z
  rw [← mul_assoc,z]
  ring

lemma ELQQ (p : ℝ) (a : ι → ℝ) (hB : Hollow B) :
    E p (L p a * Q p B * Q p B) = 4 * q p * r p * ∑ i, a i * ∑ j, B i j^2 := by
  rw [mul_assoc,EL_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  have z := by_parts p i (Q_flip p i hB) (Q_flip p i hB) (const_step i) (const_fixed i)
  simp [map_smul,mul_comm (Q p B) (L p _),ELQ p _ hB,ELL] at z
  rw [← mul_assoc,z]
  simp only [sq]
  ring

lemma EQQQ (p : ℝ) (hB : Hollow B) :
    E p (Q p B * Q p B * Q p B) =
      8 * q p^3 * (∑ i, ∑ j, B i j * ∑ k, B i k * B j k) +
      4 * r p^2 * ∑ i, ∑ j, B i j^3 := by
  rw [mul_assoc,EQ_mul,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have z := by_parts p i (Q_flip p i hB) (Q_flip p i hB) (const_step i) (L_fixed p i hB)
  simp [map_smul,show L p (B i) * Q p B * L p (B i)
      = L p (B i) * L p (B i) * Q p B by ring,ELLQ p _ _ hB,ELLL] at z
  rw [← mul_assoc,z]
  simp only [pow_succ, pow_zero,one_mul]
  ring

end SliceMoments
end

noncomputable section
namespace SliceMoments
open Finset
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {B : ι → ι → ℝ}

lemma ELLLL (p : ℝ) (a : ι → ℝ) :
    E p (L p a * L p a * L p a * L p a) =
      3 * q p^2 * (∑ i, a i^2)^2 + s p * ∑ i, a i^4 := by
  rw [mul_assoc (L p a * L p a),mul_assoc,EL_mul,sq (∑ i, a i^2),
      ← mul_assoc (3 * _),mul_sum,mul_sum _ _ (s p),← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have z := by_parts p i (L_flip p i a) (L_flip p i a) (L_flip p i a) (const_fixed i)
  simp [map_smul,E_one,ELL,EL] at z
  rw [← mul_assoc,← mul_assoc,z]
  simp only [sq]
  ring

omit [DecidableEq ι] in
lemma swap3 (hB : Hollow B) (a : ι → ℝ) :
    (∑ i, a i * ∑ j, a j * a j * B i j) =
      ∑ i, a i ^ 2 * ∑ j, a j * B i j := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [hB.symm i j]
  ring

lemma ELLLQ (p : ℝ) (a : ι → ℝ) (hB : Hollow B) :
    E p (L p a * L p a * L p a * Q p B) =
      6 * q p * r p * ∑ i, a i^2 * ∑ j, a j * B i j := by
  have f (x : ℝ) : 6*q p*r p*x = 2*q p*r p*x+4*q p*r p*x := by ring
  rw [f]
  conv_rhs => lhs; rw [← swap3 hB a]
  rw [mul_assoc (L p a * L p a),mul_assoc,EL_mul,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have z := by_parts p i (L_flip p i a) (L_flip p i a) (Q_flip p i hB) (const_fixed i)
  simp [map_smul,ELQ p _ hB,EQ p hB,ELLL,ELL,EL] at z
  rw [← mul_assoc,← mul_assoc,z]
  ring

lemma ELLQQ (p : ℝ) (a : ι → ℝ) (hB : Hollow B) :
    E p (L p a * L p a * Q p B * Q p B) =
      2 * q p^3 * (∑ i, ∑ j, B i j^2) * (∑ i, a i^2) +
      8 * q p^3 * (∑ i, a i * ∑ j, a j * ∑ k, B i k * B j k) +
      4 * q p * s p * (∑ i, a i^2 * ∑ j, B i j^2) +
      4 * r p^2 * ∑ i, a i * ∑ j, a j * B i j^2 := by
  rw [mul_assoc (L p a * L p a),mul_assoc,EL_mul]
  conv_rhs => lhs; lhs; lhs; rw [mul_sum]
  conv_rhs => lhs; lhs; rhs; rw [mul_sum]
  conv_rhs => lhs; rhs; rw [mul_sum]
  conv_rhs => rhs; rw [mul_sum]
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have z := by_parts p i (L_flip p i a) (Q_flip p i hB) (Q_flip p i hB) (const_fixed i)
  simp [map_smul,mul_comm (Q p B) (L p (B i)),
    show L p a * Q p B * L p (B i) = L p a * L p (B i) * Q p B by ring,
    EQQ p hB,ELLQ p _ _ hB,ELQ p _ hB,ELLL,ELL] at z
  rw [← mul_assoc,← mul_assoc,z]
  simp only [sq, mul_assoc (a _) (B _ _) (B _ _)]
  ring

lemma ELQQQ (p : ℝ) (a : ι → ℝ) (hB : Hollow B) :
    E p (L p a * Q p B * Q p B * Q p B) =
      24 * q p^2 * r p * (∑ i, a i * ∑ j, B i j * ∑ k, B j k^2) +
      24 * q p^2 * r p * (∑ i, a i * ∑ j, B i j * ∑ k, B i k * B j k) +
      8 * r p * s p * ∑ i, a i * ∑ j, B i j^3 := by
  rw [mul_assoc (L p a * Q p B),mul_assoc,EL_mul]
  conv_rhs =>
    lhs
    lhs
    rw [mul_sum]
  conv_rhs => lhs; rhs; rw [mul_sum]
  conv_rhs => rhs; rw [mul_sum]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have z := by_parts p i (Q_flip p i hB) (Q_flip p i hB) (Q_flip p i hB) (const_fixed i)
  simp [map_smul,mul_comm (Q p B) (L p (B i)),
    show Q p B * Q p B * L p (B i) = L p (B i) * Q p B * Q p B by ring,
    show L p (B i) * Q p B * L p (B i) = L p (B i) * L p (B i) * Q p B by ring,
    ELQQ p _ hB,ELLQ p _ _ hB,ELLL] at z
  rw [← mul_assoc,← mul_assoc,z]
  simp only [pow_succ,pow_zero,one_mul]
  ring

end SliceMoments
end

noncomputable section
namespace SliceMoments
open Finset
variable {ι : Type*} [Fintype ι] {B : ι → ι → ℝ}

lemma swapRowSquare (hB : Hollow B) :
    (∑ i, ∑ j, B i j^2 * ∑ k, B j k^2) = ∑ i, (∑ j, B i j^2)^2 := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sq, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [hB.symm j i]

lemma swapMixed (hB : Hollow B) :
    (∑ i, ∑ j, B i j * ∑ k, B i k * B j k^2) =
      ∑ i, ∑ j, B i j^2 * ∑ k, B i k * B j k := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  rw [hB.symm i k,hB.symm j k]
  ring

lemma swapTrace (hB : Hollow B) :
    (∑ i, ∑ j, B i j * ∑ k, B i k * ∑ l, B j l * B k l) =
       ∑ i, ∑ j, (∑ k, B i k * B j k)^2 := by
  apply sum_congr rfl
  intro i _
  simp only [mul_sum]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext k
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sq,sum_mul_sum]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  rw [hB.symm k j,hB.symm l j]
  ring

variable [DecidableEq ι]

lemma EQ4step (p : ℝ) (hB : Hollow B) (i : ι) :
    E p (X p i * L p (B i) * (Q p B * (Q p B * Q p B))) =
      6*q p * E p (L p (B i) * L p (B i) * Q p B * Q p B) +
      12*r p * E p (L p (B i) * L p (B i) * L p (B i) * Q p B) +
      8*s p * E p (L p (B i) * L p (B i) * L p (B i) * L p (B i)) := by
  have z := by_parts p i (Q_flip p i hB) (Q_flip p i hB) (Q_flip p i hB) (L_fixed p i hB)
  simp only [smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul,
    show L p (B i) * Q p B * L p (B i) * Q p B = L p (B i) * L p (B i) * Q p B * Q p B by ring,
    show L p (B i) * Q p B * Q p B * L p (B i) = L p (B i) * L p (B i) * Q p B * Q p B by ring,
    show L p (B i) * L p (B i) * Q p B * L p (B i) = L p (B i) * L p (B i) * L p (B i) * Q p B by ring,
    show L p (B i) * Q p B * L p (B i) * L p (B i) = L p (B i) * L p (B i) * L p (B i) * Q p B by ring] at z
  rw [← mul_assoc,← mul_assoc,z]
  ring

set_option maxHeartbeats 1200000 in
lemma EQQQQ (p : ℝ) (hB : Hollow B) :
    E p (Q p B * Q p B * Q p B * Q p B) =
      12*q p^4 * (∑ i, ∑ j, B i j^2)^2 +
      48*q p^4 * (∑ i, ∑ j, (∑ k, B i k * B j k)^2) +
      48*s p*q p^2 * (∑ i, (∑ j, B i j^2)^2) +
      96*q p*r p^2 * (∑ i, ∑ j, B i j^2 * ∑ k, B i k * B j k) +
      8*s p^2 * ∑ i, ∑ j, B i j^4 := by
  rw [mul_assoc (Q p B * Q p B),mul_assoc,EQ_mul]
  simp only [EQ4step p hB,ELLQQ p _ hB,ELLLQ p _ hB,ELLLL]
  simp only [mul_add,
    sum_add_distrib,← mul_assoc,← mul_sum]
  rw [swapRowSquare hB,swapMixed hB,swapTrace hB]
  ring

end SliceMoments
end

/-! Read exact slice sums from arbitrary independent-spin moments.
The expected-value identities may be used for all real p. -/
noncomputable section
namespace SliceMoments
open Finset Polynomial

def SliceRep (n k : ℕ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ P : Polynomial ℝ, (∀ z : ℝ, 1+z ≠ 0 → P.eval z = (1+z)^n * f (z/(1+z))) ∧ P.coeff k = x

namespace SliceRep
variable {n k : ℕ} {f g : ℝ → ℝ} {x y : ℝ}

lemma unique (hf : SliceRep n k f x) (hg : SliceRep n k f y) : x = y := by
  obtain ⟨P,hP,rfl⟩ := hf
  obtain ⟨Q,hQ,rfl⟩ := hg
  have e : (1 + Polynomial.X) * P = (1 + Polynomial.X) * Q := by
    apply Polynomial.funext
    intro z
    simp only [eval_mul,eval_add,eval_one,eval_X]
    by_cases hz : 1+z = 0
    · simp [hz]
    rw [hP z hz,hQ z hz]
  have h : (1 + Polynomial.X : Polynomial ℝ) ≠ 0 := by
    intro hh
    simpa using congrArg (Polynomial.eval (0:ℝ)) hh
  rw [mul_left_cancel₀ h e]

lemma add (hf : SliceRep n k f x) (hg : SliceRep n k g y) :
    SliceRep n k (fun p => f p + g p) (x+y) := by
  obtain ⟨P,hP,rfl⟩ := hf
  obtain ⟨Q,hQ,rfl⟩ := hg
  refine ⟨P+Q,?_,coeff_add _ _ _⟩
  intro z hz
  rw [eval_add,hP z hz,hQ z hz,mul_add]

lemma sub (hf : SliceRep n k f x) (hg : SliceRep n k g y) :
    SliceRep n k (fun p => f p - g p) (x-y) := by
  obtain ⟨P,hP,rfl⟩ := hf
  obtain ⟨Q,hQ,rfl⟩ := hg
  refine ⟨P-Q,?_,coeff_sub _ _ _⟩
  intro z hz
  rw [eval_sub,hP z hz,hQ z hz,mul_sub]

lemma scale (a : ℝ) (hf : SliceRep n k f x) :
    SliceRep n k (fun p => a * f p) (a*x) := by
  obtain ⟨P,hP,rfl⟩ := hf
  refine ⟨C a * P,?_,coeff_C_mul _⟩
  intro z hz
  rw [eval_mul,eval_C,hP z hz]
  ring

lemma scaleR (hf : SliceRep n k f x) (a : ℝ) :
    SliceRep n k (fun p => f p * a) (x*a) := by
  simpa only [mul_comm a] using scale a hf

lemma neg (hf : SliceRep n k f x) : SliceRep n k (fun p => -f p) (-x) := by
  simpa using scale (-1) hf

private lemma unscale (z : ℝ) (hz : 1+z ≠ 0) (u v : ℕ) (h : u+v ≤ n) :
    (1+z)^n * ((z/(1+z))^u * (1-z/(1+z))^v) = z^u * (1+z)^(n-(u+v)) := by
  have e : 1-z/(1+z) = 1/(1+z) := by field_simp; ring
  have t : (1+z)^n = (1+z)^(n-(u+v)) * ((1+z)^u*(1+z)^v) := by
    rw [← pow_add,← pow_add,Nat.sub_add_cancel h]
  rw [e,div_pow,div_pow,one_pow,t]
  field_simp

lemma atom (u v : ℕ) (h : u+v ≤ n) (h' : u ≤ k) :
    SliceRep n k (fun p => p^u*(1-p)^v) ((n-(u+v)).choose (k-u) : ℝ) := by
  refine ⟨Polynomial.X^u*(1+Polynomial.X)^(n-(u+v)),?_,?_⟩
  · intro z hz
    simp only [eval_mul,eval_pow,eval_X,eval_add,eval_one,unscale z hz u v h]
  · have e := coeff_X_pow_mul ((1+Polynomial.X : Polynomial ℝ)^(n-(u+v))) u (k-u)
    rw [Nat.sub_add_cancel h',coeff_one_add_X_pow] at e
    exact e

lemma even (j : ℕ) (hn : 2*j ≤ n) (hk : j ≤ k) :
    SliceRep n k (fun p => q p ^ j) (pc n k j) := by
  have e : (fun p => q p ^ j) = fun p : ℝ => 4^j * (p^j * (1-p)^j) := by
    funext p
    simp only [q,mul_pow,mul_assoc]
  rw [e,pc,two_mul]
  exact scale _ (atom j j (by omega) hk)

lemma odd (j : ℕ) (hn : 2*j+1 ≤ n) (hk : j+1 ≤ k) :
    SliceRep n k (fun p => (2*p-1)*q p ^ j) (qc n k j) := by
  have e : (fun p => (2*p-1)*q p ^ j) =
      fun p : ℝ => 4^j * (p^(j+1)*(1-p)^j - p^j*(1-p)^(j+1)) := by
    funext p
    simp only [q,mul_pow,pow_succ]
    ring
  rw [e,qc]
  have a := atom (n:=n) (k:=k) (j+1) j (by omega) hk
  have b := atom (n:=n) (k:=k) j (j+1) (by omega) (by omega)
  rw [show n-(j+1+j)=n-1-2*j by omega,show k-(j+1)=k-1-j by omega] at a
  rw [show n-(j+(j+1))=n-1-2*j by omega] at b
  exact scale _ (sub a b)

lemma slices {ι : Type*} [Fintype ι] (k : ℕ) (Y : Obs ι) :
    SliceRep (Fintype.card ι) k (fun p => E p Y) (∑ T ∈ univ.powersetCard k, Y T) := by
  classical
  refine ⟨∑ T ∈ univ.powerset, C (Y T) * Polynomial.X^T.card,?_,?_⟩
  · intro z hz
    change _ = _ * test _ univ _
    unfold test
    rw [eval_finsetSum,mul_sum,card_univ]
    apply sum_congr rfl
    intro T _
    have e := card_le_univ T
    rw [eval_mul,eval_C,eval_pow,eval_X,← mul_assoc,unscale z hz T.card _ (by omega)]
    rw [show Fintype.card ι - (T.card + (Fintype.card ι - T.card)) = 0 by omega,pow_zero,mul_one,mul_comm]
  · rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow,← sum_filter]
    have H : univ.powerset.filter (fun T : Finset ι => k = T.card) = univ.powersetCard k := by
      ext T
      simp [mem_powersetCard,eq_comm]
    rw [H]

end SliceRep
end SliceMoments
end

/-! The moment formulas use the graph order and signs of QuadSplit (Dec 26). -/
noncomputable section
namespace SliceMoments
open Finset
variable {ι : Type*} [Fintype ι]

def moment2 (c : ℝ) (u : ι → ℝ) (B : ι → ι → ℝ) (P : ℕ → ℝ) : ℝ :=
  P 0*c^2 + P 1*(∑ i, u i^2) + 2*P 2*(∑ i, ∑ j, B i j^2)

def moment4 (c : ℝ) (u : ι → ℝ) (B : ι → ι → ℝ) (P T : ℕ → ℝ) : ℝ :=
  let S := ∑i,∑j,(B i j)^2
  let U := ∑i,(u i)^2
  let g i j := ∑l,B i l*B j l
  let v i := ∑j,B i j*u j
  P 0*c^4+6*c^2*(P 1*U+2*P 2*S)+
    4*c*(-2*T 1*(∑i,u i^3)+6*P 2*(∑i,∑j,B i j*u i*u j)-
    24*T 2*(∑i,u i*g i i)+8*P 3*(∑i,∑j,B i j*g i j)+16*(P 2-P 3)*(∑i,∑j,B i j^3))+
    3*P 2*U^2+(4*P 1-6*P 2)*(∑i,u i^4)-48*T 2*(∑i,u i^2*v i)+
    12*P 3*S*U+48*P 3*(∑i,v i^2)+24*(4*P 2-6*P 3)*(∑i,u i^2*g i i)+
    96*(P 2-P 3)*(∑i,∑j,u i*u j*B i j^2)-
    192*T 3*(∑i,∑j,u i*B i j*(g j j+g i j))+
    32*(12*T 3-8*T 2)*(∑i,∑j,u i*B i j^3)+
    12*P 4*S^2+48*P 4*(∑i,∑j,g i j^2)+48*(4*P 3-6*P 4)*(∑i,g i i^2)+
    8*(16*P 2-48*P 3+36*P 4)*(∑i,∑j,B i j^4)+384*(P 3-P 4)*(∑i,∑j,B i j^2*g i j)

lemma rep2 {n k : ℕ} (hk : 4 ≤ k) (hn : 8 ≤ n) (c : ℝ) (u : ι → ℝ) (B : ι → ι → ℝ) :
    SliceRep n k (fun p => moment2 c u B (fun j => q p ^ j))
      (moment2 c u B (pc n k)) := by
  unfold moment2
  repeat' first | apply SliceRep.add | apply SliceRep.scaleR | apply SliceRep.scale |
    exact SliceRep.even _ (by omega) (by omega)

set_option maxHeartbeats 1600000 in
lemma rep4 {n k : ℕ} (hk : 4 ≤ k) (hn : 8 ≤ n) (c : ℝ) (u : ι → ℝ) (B : ι → ι → ℝ) :
    SliceRep n k (fun p => moment4 c u B (fun j => q p ^ j) (fun j => (2*p-1)*q p ^ j))
      (moment4 c u B (pc n k) (qc n k)) := by
  unfold moment4
  dsimp only
  repeat' first | apply SliceRep.add | apply SliceRep.neg | apply SliceRep.scaleR |
    apply SliceRep.scale | exact SliceRep.even _ (by omega) (by omega) |
    exact SliceRep.odd _ (by omega) (by omega)

variable [DecidableEq ι] {u : ι → ℝ} {B : ι → ι → ℝ}

def score (p c : ℝ) (u : ι → ℝ) (B : ι → ι → ℝ) : Obs ι := c • (1 : Obs ι) + L p u + Q p B

lemma L_stable (p t : ℝ) (hu : ∑ i, u i = 0) : L p u = L t u := by
  funext T
  simp only [L,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,X,mul_sub,sum_sub_distrib,← sum_mul,hu,
    zero_mul]

lemma Q_stable (p t : ℝ) (hB : Hollow B) (hb : ∀ i, ∑ j, B i j = 0) :
    Q p B = Q t B := by
  have h (T : Finset ι) : ∑ i, L t (B i) T = 0 := by
    simp only [L,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    rw [← sum_mul,show (∑ j, B j i) = 0 by simpa only [hB.symm i] using hb i,zero_mul]
  funext T
  simp only [Q,Finset.sum_apply,Pi.mul_apply,L_stable p t (hb _),X,sub_mul,sum_sub_distrib,← mul_sum,
    h,mul_zero]

lemma score_stable (p t c : ℝ) (hu : ∑ i, u i = 0) (hB : Hollow B)
    (hb : ∀ i, ∑ j, B i j = 0) : score p c u B = score t c u B := by
  rw [score,score,L_stable p t hu,Q_stable p t hB hb]

end SliceMoments
end

noncomputable section
namespace SliceMoments
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B : ι → ι → ℝ}

lemma score2 (p c : ℝ) (u : ι → ℝ) (hB : Hollow B) :
    E p ((score p c u B)^2) = moment2 c u B (fun j => q p ^ j) := by
  let A := L p u
  let D := Q p B
  have expand : score p c u B ^ 2 =
      (c^2) • (1 : Obs ι) + (2*c) • (A+D) +
      (A*A + (2:ℝ) • (A*D) + D*D) := by
    funext T
    simp only [score,A,D,Pi.add_apply,Pi.one_apply,Pi.smul_apply,Pi.mul_apply,Pi.pow_apply,smul_eq_mul]
    ring
  rw [expand]
  simp only [A,D,map_add,map_smul,smul_eq_mul,E_one,EL,EQ p hB,ELL,ELQ p _ hB,EQQ p hB,
    moment2,sq]
  ring

lemma expand4 (p c : ℝ) (u : ι → ℝ) (B : ι → ι → ℝ) :
    let A := L p u
    let D := Q p B
    score p c u B ^ 4 =
      (c^4) • (1 : Obs ι) + (4*c^3) • (A+D) +
      (6*c^2) • (A*A + (2:ℝ) • (A*D) + D*D) +
      (4*c) • (A*A*A + (3:ℝ) • (A*A*D) + (3:ℝ) • (A*D*D) + D*D*D) +
      (A*A*A*A + (4:ℝ) • (A*A*A*D) + (6:ℝ) • (A*A*D*D) + (4:ℝ) • (A*D*D*D) + D*D*D*D) := by
  funext T
  simp only [score,Pi.add_apply,Pi.one_apply,Pi.smul_apply,Pi.mul_apply,Pi.pow_apply,smul_eq_mul]
  ring

omit [DecidableEq ι] in
lemma centeredSquare (u : ι → ℝ) (hB : Hollow B) :
    (∑ i, u i * ∑ j, u j * ∑ k, B i k * B j k) = (∑ i, (∑ j, B i j * u j)^2) := by
  simp only [mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sq,sum_mul_sum]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  rw [hB.symm i j,hB.symm i k]
  ring

set_option maxHeartbeats 2800000 in
lemma score4 (p c : ℝ) (u : ι → ℝ) (hB : Hollow B) :
    E p ((score p c u B)^4) =
      moment4 c u B (fun j => q p ^ j) (fun j => (2*p-1)*q p ^ j) := by
  rw [expand4]
  simp only [map_add,map_smul,smul_eq_mul,E_one,EL,EQ p hB,ELL,ELQ p _ hB,EQQ p hB,
    ELLL,ELLQ p _ _ hB,ELQQ p _ hB,EQQQ p hB,
    ELLLL,ELLLQ p _ hB,ELLQQ p _ hB,ELQQQ p _ hB,EQQQQ p hB]
  rw [centeredSquare u hB]
  have a (i : ι) : ∑ j, u j * B i j = ∑ j, B i j * u j := by simp only [mul_comm (u _)]
  have b : (∑ i, u i * ∑ j, B i j * u j) = ∑ i, ∑ j, B i j * u i * u j := by
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intros
    ring
  have e : (∑ i, ∑ j, u i*B i j*((∑ k, B j k*B j k)+(∑ k, B i k*B j k))) =
      (∑ i, u i * ∑ j, B i j * ∑ k, B j k^2) +
      (∑ i, u i * ∑ j, B i j * ∑ k, B i k * B j k) := by
    simp only [sq,mul_sum,mul_add,sum_add_distrib,mul_assoc]
  unfold moment4
  dsimp only
  rw [e]
  simp only [a,b]
  simp only [pow_succ,pow_zero,one_mul,mul_assoc]
  simp only [← mul_sum]
  simp only [r,s,q]
  ring

end SliceMoments
end

/-! Universal moment identity without a case analysis over graph labels. -/
noncomputable section
namespace SliceMoments
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B : ι → ι → ℝ} {u : ι → ℝ}
variable {k : ℕ}

theorem raw_moments (t c : ℝ) (hk : 4 ≤ k) (hn : 8 ≤ Fintype.card ι)
    (hu : ∑ i, u i = 0) (hB : Hollow B) (hb : ∀ i, ∑ j, B i j = 0) :
    (∑ T ∈ univ.powersetCard k, score t c u B T ^ 2) =
      moment2 c u B (pc (Fintype.card ι) k) ∧
    (∑ T ∈ univ.powersetCard k, score t c u B T ^ 4) =
      moment4 c u B (pc (Fintype.card ι) k) (qc (Fintype.card ι) k) := by
  constructor
  · have h := SliceRep.slices (ι:=ι) k (score t c u B ^ 2)
    simp only [Pi.pow_apply] at h
    apply h.unique
    have e : (fun p => E p (score t c u B ^ 2)) = fun p => moment2 c u B (fun j => q p ^ j) := by
      funext p
      rw [score_stable t p c hu hB hb,score2 p c u hB]
    rw [e]
    exact rep2 hk hn c u B
  · have h := SliceRep.slices (ι:=ι) k (score t c u B ^ 4)
    simp only [Pi.pow_apply] at h
    apply h.unique
    have e : (fun p => E p (score t c u B ^ 4)) =
        fun p => moment4 c u B (fun j => q p ^ j) (fun j => (2*p-1)*q p ^ j) := by
      funext p
      rw [score_stable t p c hu hB hb,score4 p c u hB]
    rw [e]
    exact rep4 hk hn c u B

end SliceMoments
end

/-! The actual unordered-pair scores and hollow centered harmonics span exactly
the same functions when restricted to a slice. -/
noncomputable section
namespace SliceMoments
open Finset
variable {ι : Type*} [DecidableEq ι]

lemma add_pairs (w : Obs ι) {W : Finset ι} {x : ι} (h : x ∉ W) :
    (∑ e ∈ (insert x W).powersetCard 2, w e) =
      (∑ e ∈ W.powersetCard 2, w e) + ∑ j ∈ W, w {x,j} := by
  have hd : Disjoint (W.powersetCard 2) ((W.powersetCard 1).image (insert x)) := by
    rw [disjoint_left]
    intro e he he'
    obtain ⟨T,_,rfl⟩ := mem_image.mp he'
    exact h ((mem_powersetCard.mp he).1 (mem_insert_self ..))
  have hi : Set.InjOn (fun Z : Finset ι => insert x Z) {Z | Z ∈ W.powersetCard 1} := by
    intro S hS T hT eq
    have hs : x ∉ S := fun ht => h ((mem_powersetCard.mp hS).1 ht)
    have ht : x ∉ T := fun hu => h ((mem_powersetCard.mp hT).1 hu)
    simpa only [erase_insert hs,erase_insert ht] using congrArg (fun Z : Finset ι => Z.erase x) eq
  rw [show 2=Nat.succ 1 from rfl,powersetCard_succ_insert h,sum_union hd,sum_image hi,
    powersetCard_one,sum_map]
  rfl

lemma pairs_sum {w : Obs ι} {B : ι → ι → ℝ} (hB : Hollow B)
    (h : ∀ i j, i≠j → w {i,j} = 8 * B i j) (W : Finset ι) :
    (∑ e ∈ W.powersetCard 2, w e) = 4 * ∑ i ∈ W, ∑ j ∈ W, B i j := by
  induction W using Finset.induction_on with
  | empty => simp [powersetCard_eq_empty.mpr (show (∅:Finset ι).card < 2 by simp)]
  | @insert x W hx ih =>
    rw [add_pairs w hx,ih,sum_insert hx]
    have e : (∑ j ∈ W, w {x,j}) = 8 * ∑ j ∈ W, B x j := by
      rw [mul_sum]
      exact sum_congr rfl fun j hj => h x j (fun hij => hx (hij ▸ hj))
    rw [e]
    simp only [sum_insert hx,hB.diag,zero_add,sum_add_distrib]
    rw [show (∑ i ∈ W, B i x) = ∑ i ∈ W, B x i from sum_congr rfl (fun i _ => hB.symm i x)]
    ring

def off (f : ι → ι → ℝ) (i j : ι) := if i=j then 0 else f i j

lemma off_sum (f : ι → ι → ℝ) {W : Finset ι} {i : ι} (h : i ∈ W) :
    (∑ j ∈ W, off f i j) = (∑ j ∈ W, f i j) - f i i := by
  have e (j : ι) : off f i j = f i j - if i=j then f i j else 0 := by
    by_cases hi : i=j <;> simp [off,hi]
  simp only [e,sum_sub_distrib,sum_ite_eq,if_pos h]

lemma fee_sum (d : ι → ℝ) (W : Finset ι) :
    (∑ i ∈ W, ∑ j ∈ W, off (fun i j => d i + d j) i j) =
      2*((W.card:ℝ)-1)*(∑ i ∈ W, d i) := by
  calc
    _ = ∑ i ∈ W, ((W.card:ℝ) * d i + (∑ j ∈ W, d j) - (d i+d i)) := by
      apply sum_congr rfl
      intro i hi
      rw [off_sum _ hi,sum_add_distrib,sum_const,nsmul_eq_mul]
    _ = _ := by
      simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      ring

variable [Fintype ι]

lemma L_zero (u : ι → ℝ) (W : Finset ι) : L 0 u W = 2 * ∑ i ∈ W, u i := by
  simp only [L,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,X,mul_zero,sub_zero,mul_ite,← sum_filter,
    filter_mem_eq_inter,univ_inter]
  rw [← sum_mul]
  ring

lemma Q_zero (B : ι → ι → ℝ) (W : Finset ι) :
    Q 0 B W = 4 * ∑ i ∈ W, ∑ j ∈ W, B i j := by
  simp only [Q,Finset.sum_apply,Pi.mul_apply,L_zero,X,mul_zero,sub_zero,ite_mul,zero_mul,← sum_filter,
    filter_mem_eq_inter,univ_inter,← mul_assoc,← mul_sum]
  ring

end SliceMoments
end

noncomputable section
namespace SliceMoments
open Finset
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

omit [Fintype ι] [DecidableEq ι] in
private lemma pull_div (W : Finset ι) (f : ι → ℝ) (a : ℝ) :
    (∑ i ∈ W, f i) / a = ∑ i ∈ W, f i / a := by
  simp only [div_eq_mul_inv,sum_mul]

lemma no_degree {M : ι → ι → ℝ} (hM : Hollow M) (hn : 3 ≤ Fintype.card ι) :
    ∃ (d : ι → ℝ) (B : ι → ι → ℝ), Hollow B ∧ (∀ i, ∑ j, B i j = 0) ∧
      ∀ i j, M i j = B i j + off (fun i j => d i + d j) i j := by
  let n : ℝ := Fintype.card ι
  have hn' : 3 ≤ n := by dsimp [n]; exact_mod_cast hn
  have h1 : n - 1 ≠ 0 := by linarith
  have h2 : n - 2 ≠ 0 := by linarith
  let r (i : ι) := ∑ j, M i j
  let a := ∑ i, r i
  let t := a / (2 * (n-1))
  let d (i : ι) := (r i - t)/(n-2)
  let e := off (fun i j => d i + d j)
  have hs : ∑ i, d i = t := by
    simp only [d,← pull_div,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ]
    change (a - n * t)/(n-2) = t
    dsimp [t]
    field_simp
    ring
  have he (i : ι) : ∑ j, e i j = r i := by
    dsimp [e]
    rw [off_sum _ (mem_univ i),sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,hs]
    change n * d i + t - (d i+d i) = r i
    dsimp [d]
    field_simp
    ring
  refine ⟨d,fun i j => M i j - e i j,⟨?_,?_⟩,?_,?_⟩
  · intro i
    simp [e,off,hM.diag]
  · intro i j
    simp only [e,off,hM.symm i j,eq_comm (a:=i) (b:=j),add_comm (d i) (d j)]
  · intro i
    rw [sum_sub_distrib,he]
    exact sub_self _
  · intro i j
    exact (sub_add_cancel _ _).symm

lemma lift_score (w : Obs ι) (k : ℕ) (hn : 3 ≤ Fintype.card ι) :
    ∃ (c : ℝ) (u : ι → ℝ) (B : ι → ι → ℝ),
      (∑ i, u i) = 0 ∧ Hollow B ∧ (∀ i, (∑ j, B i j) = 0) ∧
      ∀ W : Finset ι, W.card = k → (∑ e ∈ W.powersetCard 2, w e) = score 0 c u B W := by
  let M := off (fun i j => w {i,j}/8)
  have hM : Hollow M := by
    constructor
    · intro i
      simp [M,off]
    · intro i j
      simp [M,off,pair_comm i j,eq_comm (a:=i) (b:=j)]
  have hw (i j : ι) (h : i ≠ j) : w {i,j} = 8 * M i j := by
    simp only [M,off,if_neg h]
    ring
  obtain ⟨d,B,hB,hb,he⟩ := no_degree hM hn
  let m := (∑ i, d i)/(Fintype.card ι:ℝ)
  let u := fun i => 4*((k:ℝ)-1)*(d i - m)
  let c := 8*((k:ℝ)-1)*k*m
  refine ⟨c,u,B,?_,hB,hb,?_⟩
  · have hx : (Fintype.card ι:ℝ) ≠ 0 := by exact_mod_cast (show Fintype.card ι ≠ 0 by omega)
    simp only [u,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,m,mul_div_cancel₀ _ hx,
      sub_self,mul_zero]
  · intro W hW
    rw [pairs_sum hM hw W]
    simp only [he,sum_add_distrib,fee_sum,score,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,
      L_zero,Q_zero,u,c,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,hW]
    ring

lemma lower_score (c : ℝ) (u : ι → ℝ) {B : ι → ι → ℝ} (hB : Hollow B) {k : ℕ} (hk : 2 ≤ k) :
    ∃ w : Obs ι, ∀ W : Finset ι, W.card = k →
      (∑ e ∈ W.powersetCard 2, w e) = score 0 c u B W := by
  let d (i : ι) := u i/(4*((k:ℝ)-1)) + c/(8*k*((k:ℝ)-1))
  let M (i j : ι) := B i j + off (fun i j => d i + d j) i j
  let w := fun T : Finset ι => 4*(∑ i ∈ T, ∑ j ∈ T, B i j) + 8*(∑ i ∈ T, d i)
  have hM : Hollow M := by
    constructor
    · intro i; simp [M,off,hB.diag]
    · intro i j
      simp only [M,off,hB.symm i j,eq_comm (a:=i) (b:=j),add_comm (d i) (d j)]
  have hw (i j : ι) (h : i ≠ j) : w {i,j} = 8 * M i j := by
    simp [w,M,off,h,hB.diag,hB.symm i j]
    ring
  refine ⟨w,?_⟩
  intro W hW
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have ha : (k:ℝ) ≠ 0 := by linarith
  have hb : (k:ℝ)-1 ≠ 0 := by linarith
  rw [pairs_sum hM hw W]
  simp only [M,sum_add_distrib,fee_sum,score,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,
    L_zero,Q_zero,d,← pull_div,sum_const,nsmul_eq_mul,hW]
  field_simp
  ring

end SliceMoments
end

/-! **Exact histogram theorem.** Either side describes all attainable joint values
of the two actual unnormalized moments, for all slices with k ≥ 4, n ≥ 8. -/
namespace SliceMoments
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

theorem score_moments (hk : 4 ≤ k) (hn : 8 ≤ Fintype.card ι) (m t : ℝ) :
    (∃ w : Obs ι, m = ∑ W ∈ univ.powersetCard k, (∑ e ∈ W.powersetCard 2, w e)^2 ∧
      t = ∑ W ∈ univ.powersetCard k, (∑ e ∈ W.powersetCard 2, w e)^4) ↔
    (∃ (c : ℝ) (u : ι → ℝ) (B : ι → ι → ℝ), (∑ i, u i) = 0 ∧
      Hollow B ∧ (∀ i, (∑ j, B i j) = 0) ∧
      m = moment2 c u B (pc (Fintype.card ι) k) ∧
      t = moment4 c u B (pc (Fintype.card ι) k) (qc (Fintype.card ι) k)) := by
  have same (w : Obs ι) (c : ℝ) (u : ι → ℝ) (B : ι → ι → ℝ)
      (h : ∀ W : Finset ι, W.card = k → (∑ e ∈ W.powersetCard 2, w e) = score 0 c u B W)
      (d : ℕ) : (∑ W ∈ univ.powersetCard k, (∑ e ∈ W.powersetCard 2, w e)^d) =
        (∑ W ∈ univ.powersetCard k, score 0 c u B W ^ d) := by
    apply sum_congr rfl
    intro W hw
    rw [h W (mem_powersetCard.mp hw).2]
  constructor
  · rintro ⟨w,rfl,rfl⟩
    obtain ⟨c,u,B,hu,hB,hb,h⟩ := lift_score w k (by omega)
    refine ⟨c,u,B,hu,hB,hb,?_⟩
    rw [same _ _ _ _ h,same w c u B h 4]
    exact raw_moments 0 c hk hn hu hB hb
  · rintro ⟨c,u,B,hu,hB,hb,rfl,rfl⟩
    obtain ⟨w,h⟩ := lower_score c u hB (k:=k) (by omega)
    refine ⟨w,?_⟩
    rw [same _ _ _ _ h,same w c u B h 4]
    have e := raw_moments 0 c hk hn hu hB hb
    exact ⟨e.1.symm,e.2.symm⟩

end SliceMoments

/-!
# Scalar variance inequalities for the marked Gram construction

Source: Brendan McKay, https://mathoverflow.net/questions/506044.
The five marked bases are as in Limit and Central. The projection
arguments below use at most four distinct vertices for any term.
They cover the symmetric profiles, skew pair and two cyclic profiles.
-/

/-! Ordered-array inequalities for the marked Gram test. -/
noncomputable section
namespace MarkTrace
open Finset
variable {ι : Type*} [Fintype ι]

abbrev V1 (ι : Type*) := ι → ℝ
abbrev V2 (ι : Type*) := ι → ι → ℝ
abbrev V3 (ι : Type*) := ι → ι → ι → ℝ
abbrev V4 (ι : Type*) := ι → ι → ι → ι → ℝ

def n (ι : Type*) [Fintype ι] : ℝ := Fintype.card ι

def d1 (A : V1 ι) := ∑ i, A i
def d2 (A : V2 ι) : V1 ι := fun i => ∑ j, A i j
def d3 (A : V3 ι) : V2 ι := fun i j => ∑ k, A i j k
def e3 (A : V3 ι) : V2 ι := fun j k => ∑ i, A i j k
def d4 (A : V4 ι) : V3 ι := fun z x y => ∑ t, A x y z t
def rev (A : V2 ι) : V2 ι := fun i j => A j i

def b1 (A B : V1 ι) := ∑ i, A i * B i
def b2 (A B : V2 ι) := ∑ i, ∑ j, A i j * B i j
def b3 (A B : V3 ι) := ∑ i, ∑ j, ∑ k, A i j k * B i j k
def b4 (A B : V4 ι) := ∑ i, ∑ j, ∑ k, ∑ l, A i j k l * B i j k l

lemma positive1 (A : V1 ι) : 0 ≤ b1 A A := by
  exact sum_nonneg fun _ _ => mul_self_nonneg _
lemma positive2 (A : V2 ι) : 0 ≤ b2 A A := by
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _
lemma positive3 (A : V3 ι) : 0 ≤ b3 A A := by
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _
lemma positive4 (A : V4 ι) : 0 ≤ b4 A A := by
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_self_nonneg _

lemma sym2 (A B : V2 ι) : b2 A B = b2 B A := by simp only [b2,mul_comm]
lemma sym3 (A B : V3 ι) : b3 A B = b3 B A := by simp only [b3,mul_comm]
lemma sym4 (A B : V4 ι) : b4 A B = b4 B A := by simp only [b4,mul_comm]

variable [DecidableEq ι]

lemma skip1 (i : ι) (f : V1 ι) :
    (∑ t, if t=i then 0 else f t) = (∑ t, f t) - f i := by
  have e (t : ι) : (if t=i then 0 else f t) = f t - (if t=i then f t else 0) := by
    split <;> simp_all
  simp only [e,sum_sub_distrib,Fintype.sum_ite_eq']

lemma skip2 {i j : ι} (h : j ≠ i) (f : V1 ι) :
    (∑ t, if t=i ∨ t=j then 0 else f t) = (∑ t, f t) - f i - f j := by
  have e (t : ι) : (if t=i ∨ t=j then 0 else f t) =
      (if t=i then 0 else f t) - (if t=j then f t else 0) := by
    by_cases ht : t=j
    · subst t; simp [h]
    simp [ht]
  simp only [e,sum_sub_distrib,Fintype.sum_ite_eq',skip1]

lemma skip3 {i j k : ι} (h : j ≠ i) (g : k ≠ i) (e : k ≠ j) (f : V1 ι) :
    (∑ t, if t=i ∨ t=j ∨ t=k then 0 else f t) = (∑ t, f t) - f i - f j - f k := by
  have a (t : ι) : (if t=i ∨ t=j ∨ t=k then 0 else f t) =
      (if t=i ∨ t=j then 0 else f t) - (if t=k then f t else 0) := by
    by_cases ht : t=k
    · subst t; simp [g,e]
    simp [ht]
  simp only [a,sum_sub_distrib,Fintype.sum_ite_eq',skip2 h]

end MarkTrace
end

noncomputable section
namespace MarkTrace
open Finset
variable {ι : Type*} [Fintype ι]

lemma levelOne (A : V1 ι) (hn : 8 ≤ n ι) :
    0 ≤ n ι * b1 A A - d1 A ^ 2 := by
  have t := positive1 (fun i => n ι * A i - d1 A)
  have e : b1 (fun i => n ι * A i - d1 A) (fun i => n ι * A i - d1 A) =
      n ι * (n ι * b1 A A - d1 A ^ 2) := by
    have h (i : ι) : (n ι * A i - d1 A) * (n ι * A i - d1 A) =
        n ι ^ 2 * (A i * A i) - (2 * n ι * d1 A) * A i + d1 A^2 := by ring
    simp only [b1,h,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
    unfold d1 n
    ring
  rw [e] at t
  exact nonneg_of_mul_nonneg_right t (by linarith)

lemma flip2 (A B : V2 ι) : b2 (rev A) B = b2 A (rev B) := by
  unfold b2 rev
  rw [sum_comm]
lemma flip2' (A B : V2 ι) : b2 (rev A) (rev B) = b2 A B := flip2 A (rev B)

lemma shell2 (Y : V2 ι) (C D : V1 ι) :
    b2 Y (fun i j => C i + D j) = b1 (d2 Y) C + b1 (d2 (rev Y)) D := by
  have e : b2 Y (fun _ j => D j) = b1 (d2 (rev Y)) D := by
    simp only [b1,b2,d2,rev,sum_mul]
    rw [sum_comm]
  simp only [b1,b2,d2,rev,sum_mul] at e
  simp only [b1,b2,d2,rev,mul_add,sum_add_distrib,sum_mul]
  rw [e]

variable [DecidableEq ι]

def pr2 (K : ℝ) (A : V2 ι) (C D : V1 ι) : V2 ι :=
  fun i j => if j=i then 0 else K*A i j + (C i+D j)

lemma pr2_b (Y A : V2 ι) (C D : V1 ι) (K : ℝ) (hy : ∀ i, Y i i = 0) :
    b2 Y (pr2 K A C D) = K*b2 Y A + b1 (d2 Y) C + b1 (d2 (rev Y)) D := by
  rw [add_assoc,← shell2]
  have e (i j : ι) : Y i j * pr2 K A C D i j = K*(Y i j*A i j) + Y i j * (C i+D j) := by
    unfold pr2
    by_cases h : j=i
    · subst j; simp [hy]
    rw [if_neg h]
    ring
  simp only [b2,e,sum_add_distrib,← mul_sum]

lemma pr2_d (A : V2 ι) (C D : V1 ι) (K : ℝ) (ha : ∀ i, A i i=0) (i : ι) :
    d2 (pr2 K A C D) i = K*d2 A i + (n ι-1)*C i + d1 D - D i := by
  unfold d2 pr2
  rw [skip1]
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,ha]
  unfold n d1
  ring

lemma variance2 (A : V2 ι) (C D : V1 ι) (K : ℝ) (hK : 0 < K)
    (ha : ∀ i, A i i = 0)
    (hc : ∀ i, K*d2 A i + (n ι-1)*C i + d1 D - D i = 0)
    (hd : ∀ i, K*d2 (rev A) i + (n ι-1)*D i + d1 C - C i = 0) :
    0 ≤ K*b2 A A + b1 (d2 A) C + b1 (d2 (rev A)) D := by
  let G := pr2 K A C D
  have g (i : ι) : G i i=0 := by simp [G,pr2]
  have e : rev G = pr2 K (rev A) D C := by
    funext i j
    simp only [rev,G,pr2,eq_comm (a:=i) (b:=j),add_comm (C j)]
  have u (i : ι) : d2 G i = 0 := by rw [pr2_d A C D K ha,hc]
  have v (i : ι) : d2 (rev G) i = 0 := by rw [e,pr2_d _ _ _ _ (show ∀ i, rev A i i = 0 from ha),hd]
  have t := positive2 G
  rw [show b2 G G = _ from pr2_b G A C D K g,sym2 G A] at t
  simp only [b1,u,v,zero_mul,sum_const_zero,add_zero] at t
  rw [← pr2_b A A C D K ha]
  exact nonneg_of_mul_nonneg_right t hK

omit [DecidableEq ι] in
lemma symTwo (A : V2 ι) (hn : 8 ≤ n ι)
    (ha : ∀ i, A i i = 0) (hs : ∀ i j, A i j = A j i) :
    0 ≤ (n ι-1)*(n ι-2)*b2 A A - 2*(n ι-1)*b1 (d2 A) (d2 A) + d1 (d2 A)^2 := by
  classical
  let C i := -(n ι-1)*d2 A i + d1 (d2 A)/2
  have hr : rev A = A := funext fun i => funext fun j => hs j i
  have hc (i : ι) : (n ι-1)*(n ι-2)*d2 A i + (n ι-1)*C i + d1 C - C i = 0 := by
    simp only [d1,C,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
    unfold n
    ring
  have h := variance2 A C C _ (mul_pos (by linarith) (by linarith)) ha hc (by rw [hr]; exact hc)
  have e : b1 (d2 A) C = -(n ι-1)*b1 (d2 A) (d2 A) + d1 (d2 A)^2/2 := by
    simp only [b1,C,mul_add,mul_left_comm (d2 A _) (-(n ι-1)),sum_add_distrib,← mul_sum,← sum_mul,d1]
    ring
  rw [hr,e] at h
  linarith

omit [DecidableEq ι] in
lemma skewTwo (A : V2 ι) (hn : 8 ≤ n ι)
    (ha : ∀ i, A i i = 0) (hs : ∀ i j, A i j = -A j i) :
    0 ≤ n ι*b2 A A - 2*b1 (d2 A) (d2 A) := by
  classical
  have h (i : ι) : d2 (rev A) i = -d2 A i := by
    simp only [d2,rev,← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    exact hs j i
  have h0 : d1 (d2 A) = 0 := by
    have w : d1 (d2 A) = d1 (d2 (rev A)) := by unfold d1 d2 rev; rw [sum_comm]
    simp only [d1,h,sum_neg_distrib] at w
    unfold d1
    linarith
  have t := variance2 A (fun i => -d2 A i) (d2 A) (n ι) (by linarith) ha
    (fun i => by rw [h0]; ring) (fun i => by
      rw [h,show d1 (fun i => -d2 A i) = -d1 (d2 A) by simp [d1],h0]
      ring)
  simp only [b1,h,neg_mul,mul_neg,sum_neg_distrib] at t
  unfold b1
  linarith

end MarkTrace
end

noncomputable section
namespace MarkTrace
open Finset
variable {ι : Type*} [Fintype ι]

structure Root (A : V3 ι) : Prop where
  diag : ∀ i j k, j=i ∨ k=i ∨ k=j → A i j k = 0
  swap : ∀ i j k, A i j k = A i k j

lemma shell3 {Y : V3 ι} (hY : Root Y) (C D : V2 ι) :
    b3 Y (fun i j k => C i j + C i k + D j k) = 2*b2 (d3 Y) C + b2 (e3 Y) D := by
  have a (i) : (∑ j, ∑ k, Y i j k * C i k) = ∑ j, ∑ k, Y i j k * C i j := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [hY.swap i j k]
  have b : (∑ i, ∑ j, ∑ k, Y i j k * D j k) = ∑ j, ∑ k, ∑ i, Y i j k * D j k := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm
  simp only [b2,b3,d3,e3,mul_add,sum_add_distrib,sum_mul,a,b]
  ring

variable [DecidableEq ι]
def pr3 (K : ℝ) (A : V3 ι) (C D : V2 ι) : V3 ι :=
  fun i j k => if j=i ∨ k=i ∨ k=j then 0 else K*A i j k + (C i j + C i k + D j k)

omit [Fintype ι] in
lemma pr3_root {A : V3 ι} (hA : Root A) (K : ℝ) (C D : V2 ι)
    (hD : ∀ i j, D i j = D j i) : Root (pr3 K A C D) := by
  constructor
  · intro i j k h; simp [pr3,h]
  · intro i j k
    have e : (j=i ∨ k=i ∨ k=j) ↔ (k=i ∨ j=i ∨ j=k) := by rw [eq_comm (a:=j) (b:=k),or_left_comm]
    simp only [pr3,e,hA.swap i j k,hD j k,add_comm (C i j)]

lemma pr3_b {Y : V3 ι} (hY : Root Y) (A : V3 ι) (C D : V2 ι) (K : ℝ) :
    b3 Y (pr3 K A C D) = K*b3 Y A + 2*b2 (d3 Y) C + b2 (e3 Y) D := by
  rw [add_assoc,← shell3 hY]
  have e (i j k : ι) : Y i j k * pr3 K A C D i j k =
      K*(Y i j k * A i j k) + Y i j k * (C i j+C i k+D j k) := by
    unfold pr3
    split
    · rename_i h; rw [hY.diag _ _ _ h]; ring
    ring
  simp only [b3,e,sum_add_distrib,← mul_sum]

lemma pr3_d {A : V3 ι} (ha : Root A) (C D : V2 ι) (K : ℝ) {i j : ι} (h : j ≠ i) :
    d3 (pr3 K A C D) i j =
      K*d3 A i j + (n ι-3)*C i j + d2 C i - C i i + d2 D j - D j i - D j j := by
  have f : A i j i = 0 := ha.diag _ _ _ (Or.inr (Or.inl rfl))
  have g : A i j j = 0 := ha.diag _ _ _ (Or.inr (Or.inr rfl))
  simp only [d3,pr3,h,false_or]
  rw [skip2 h]
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,f,g]
  unfold n d2
  ring

lemma pr3_e {A : V3 ι} (ha : Root A) (C D : V2 ι) (K : ℝ) {i j : ι} (h : j ≠ i) :
    e3 (pr3 K A C D) i j =
      K*e3 A i j + (n ι-2)*D i j + d2 (rev C) i - C i i - C j i +
      d2 (rev C) j - C i j - C j j := by
  have f : A i i j = 0 := ha.diag _ _ _ (Or.inl rfl)
  have g : A j i j = 0 := ha.diag _ _ _ (Or.inr (Or.inl rfl))
  have e (x : ι) : (i=x ∨ j=x ∨ j=i) ↔ (x=i ∨ x=j) := by
    rw [eq_comm (a:=i) (b:=x),eq_comm (a:=j) (b:=x)]
    simp [h]
  unfold e3 pr3
  simp only [e]
  rw [skip2 h]
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,f,g]
  unfold n d2 rev
  ring

lemma variance3 {A : V3 ι} (hA : Root A) (C D : V2 ι) {K : ℝ} (hK : 0 < K)
    (hs : ∀ i j, D i j = D j i)
    (hc : ∀ i j, j ≠ i → K*d3 A i j + (n ι-3)*C i j + d2 C i - C i i +
      d2 D j - D j i - D j j = 0)
    (hd : ∀ i j, j ≠ i → K*e3 A i j + (n ι-2)*D i j + d2 (rev C) i - C i i - C j i +
      d2 (rev C) j - C i j - C j j = 0) :
    0 ≤ K*b3 A A + 2*b2 (d3 A) C + b2 (e3 A) D := by
  let G := pr3 K A C D
  have g : Root G := pr3_root hA K C D hs
  have u (i j : ι) : d3 G i j = 0 := by
    by_cases h : j=i
    · exact sum_eq_zero fun k _ => g.diag _ _ _ (Or.inl h)
    rw [pr3_d hA C D K h,hc i j h]
  have v (i j : ι) : e3 G i j = 0 := by
    by_cases h : j=i
    · exact sum_eq_zero fun k _ => g.diag _ _ _ (Or.inr (Or.inr h))
    rw [pr3_e hA C D K h,hd i j h]
  have t := positive3 G
  rw [show b3 G G = _ from pr3_b g A C D K,sym3 G A] at t
  simp only [b2,u,v,zero_mul,mul_zero,sum_const_zero,add_zero] at t
  rw [← pr3_b hA A C D K]
  exact nonneg_of_mul_nonneg_right t hK

end MarkTrace
end

noncomputable section
namespace MarkTrace
open Finset
variable {ι : Type*} [Fintype ι]

lemma b2_affine (Y B : V2 ι) (a b c d e : ℝ) :
    b2 Y (fun i j => a*B i j + b*B j i + c*d2 B i + d*d2 B j + e) =
      a*b2 Y B + b*b2 Y (rev B) + c*b1 (d2 Y) (d2 B) + d*b1 (d2 (rev Y)) (d2 B)
      + e*d1 (d2 Y) := by
  have h (i j : ι) : Y i j * (a*B i j + b*B j i + c*d2 B i + d*d2 B j + e) =
      a*(Y i j*B i j) + b*(Y i j*B j i) + c*(Y i j*d2 B i) + d*(Y i j*d2 B j)+e*Y i j := by ring
  have g : (∑ i,∑ j, Y i j*d2 B j) = ∑ j, d2 (rev Y) j * d2 B j := by
    rw [sum_comm]
    simp only [d2,rev,sum_mul]
  simp only [b2,h,sum_add_distrib,← mul_sum,g,b1,d1,← sum_mul]
  rfl

lemma root_traces {A : V3 ι} (_hA : Root A)
    (hc : ∀ i j k, A i j k + A j i k + A k i j = 0) :
    (∀ i j, e3 A i j = -d3 A i j - d3 A j i) ∧
    (∀ i, d2 (rev (d3 A)) i = -d2 (d3 A) i/2) ∧ d1 (d2 (d3 A)) = 0 := by
  have he (i j : ι) : e3 A i j = -d3 A i j - d3 A j i := by
    simp only [e3,d3,← sum_neg_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    linarith [hc i j k]
  have hf (i : ι) : d2 (rev (d3 A)) i = -d2 (d3 A) i/2 := by
    have h : d2 (e3 A) i = d2 (rev (d3 A)) i := by
      simp only [d2,d3,e3,rev]
      rw [sum_comm]
    simp only [d2,he,rev,sum_sub_distrib,sum_neg_distrib] at h
    unfold d2 rev
    linarith
  refine ⟨he,hf,?_⟩
  have e : d1 (d2 (rev (d3 A))) = d1 (d2 (d3 A)) := by unfold d1 d2 rev; rw [sum_comm]
  have f (i : ι) : 2*d2 (rev (d3 A)) i = -d2 (d3 A) i := by rw [hf]; ring
  have h : 2*d1 (d2 (rev (d3 A))) = -d1 (d2 (d3 A)) := by simp [d1,mul_sum,f]
  linarith

set_option maxHeartbeats 1200000 in
lemma symThree {A : V3 ι} (hn : 8 ≤ n ι) (hA : Root A)
    (hs : ∀ i j k, A i j k = A j i k) :
    0 ≤ (n ι-2)*(n ι-3)*(n ι-4)*b3 A A -
      3*(n ι-2)*(n ι-3)*b2 (d3 A) (d3 A) +
      3*(n ι-2)*b1 (d2 (d3 A)) (d2 (d3 A)) - d1 (d2 (d3 A))^2 := by
  classical
  let B := d3 A
  let a := -(n ι-2)*(n ι-3)
  let b := n ι-2
  let t := -d1 (d2 B)/3
  let C i j := a*B i j + 0*B j i + (b/2)*d2 B i + 0*d2 B j + t
  let D i j := a*B i j + 0*B j i + b*d2 B i + b*d2 B j + t
  have e : e3 A = B := by
    funext i j
    exact sum_congr rfl fun k _ => by rw [hs k i j,hA.swap i k j]
  have h (i j : ι) : B j i = B i j := sum_congr rfl fun _ _ => hs j i _
  have hr : rev B = B := funext fun _ => funext fun _ => h _ _
  have hz (i : ι) : B i i = 0 := sum_eq_zero fun _ _ => hA.diag _ _ _ (Or.inl rfl)
  have hC (i) : d2 C i = a*d2 B i + n ι*((b/2)*d2 B i) + n ι*t := by
    simp only [C,d2,zero_mul,add_zero,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,n]
    ring
  have hR (i) : d2 (rev C) i = a*d2 B i + (b/2)*d1 (d2 B) + n ι*t := by
    simp only [C,d2,rev,zero_mul,add_zero,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,n,d1]
    rw [show (∑ j, B j i) = ∑ j, B i j from sum_congr rfl fun j _ => h i j]
  have hD (i) : d2 D i =
      a*d2 B i + n ι*(b*d2 B i) + b*d1 (d2 B) + n ι*t := by
    simp only [D,d2,zero_mul,add_zero,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,n,d1]
    ring
  have v := variance3 hA C D (K:=(n ι-2)*(n ι-3)*(n ι-4))
    (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
    (fun i j => by simp only [D,h i j]; ring)
    (fun i j _ => by
      rw [hC,hD]
      simp only [C,D,h i j,hz,a,b,t]
      unfold B
      ring)
    (fun i j _ => by
      rw [e,hR,hR]
      simp only [C,D,h i j,hz,a,b,t]
      ring)
  rw [e,b2_affine,b2_affine] at v
  change 0 ≤ _ at v
  dsimp only [B,a,b,t] at v
  rw [hr] at v
  linarith

set_option maxHeartbeats 1300000 in
lemma skewThree {A : V3 ι} (hn : 8 ≤ n ι) (hA : Root A)
    (hc : ∀ i j k, A i j k + A j i k + A k i j = 0) :
    0 ≤ (n ι-1)*(n ι-3)*b3 A A - 2*(2*n ι-5)*b2 (d3 A) (d3 A)
      - 2*(n ι-4)*b2 (d3 A) (rev (d3 A)) + (3/2)*b1 (d2 (d3 A)) (d2 (d3 A)) := by
  classical
  let B := d3 A
  obtain ⟨he,hr,h0⟩ := root_traces hA hc
  change ∀ i j, e3 A i j = -B i j - B j i at he
  change ∀ i, d2 (rev B) i = -d2 B i / 2 at hr
  change d1 (d2 B) = 0 at h0
  let a := -(n ι-2)
  let b := n ι-3
  let C i j := a*B i j + 1*B j i + (1/2)*d2 B i + (-1/2)*d2 B j + 0
  let D i j := b*(B i j + B j i)
  have hz (i : ι) : B i i = 0 := sum_eq_zero fun _ _ => hA.diag _ _ _ (Or.inl rfl)
  have hs (i : ι) : (∑ j, B j i) = -d2 B i / 2 := hr i
  have hC (i) : d2 C i = a*d2 B i + -d2 B i/2 + n ι*((1/2)*d2 B i) := by
    have c : (∑ j, ∑ k, B j k) = 0 := h0
    simp only [C,d2,one_mul,add_zero,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,hs,c,n]
    
    ring
  have hR (i) : d2 (rev C) i = a*(-d2 B i/2) + d2 B i + n ι*((-1/2)*d2 B i) := by
    have c : (∑ j, ∑ k, B j k) = 0 := h0
    simp only [C,d2,rev,one_mul,add_zero,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,hs,c,n]
    
    ring
  have hD (i) : d2 D i = b*(d2 B i + -d2 B i / 2) := by
    simp only [D,d2,sum_add_distrib,← mul_sum,hs]
  have v := variance3 hA C D (K:=(n ι-1)*(n ι-3)) (mul_pos (by linarith) (by linarith))
    (fun i j => by dsimp [D]; ring)
    (fun i j _ => by
      rw [hC,hD]
      simp only [C,D,hz,a,b]
      unfold B
      ring)
    (fun i j _ => by
      rw [he,hR,hR]
      simp only [C,D,hz,a,b]
      ring)
  have w : b1 (d2 (rev B)) (d2 B) = -(1/2)*b1 (d2 B) (d2 B) := by
    rw [b1,b1,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [hr]
    ring
  have x : b2 (e3 A) D = -2*b*(b2 B B + b2 B (rev B)) := by
    have m (i j) : e3 A i j * D i j =
        -b*((B i j*B i j + B i j * B j i) + (B j i * B i j + B j i * B j i)) := by
      rw [he]
      dsimp [D]
      ring
    calc
      _ = -b*((b2 B B + b2 B (rev B)) + (b2 (rev B) B + b2 (rev B) (rev B))) := by
        simp only [b2,m,rev,← mul_sum,sum_add_distrib]
      _ = _ := by rw [flip2' B B,sym2 (rev B) B]; ring
  rw [x,b2_affine] at v
  change 0 ≤ (n ι-1)*(n ι-3)*b3 A A + 2 * (a*b2 B B + 1*b2 B (rev B) +
    (1/2)*b1 (d2 B) (d2 B) + (-1/2)*b1 (d2 (rev B)) (d2 B) +
    0*d1 (d2 B)) + -2*b*(b2 B B + b2 B (rev B)) at v
  rw [w] at v
  dsimp only [a,b,B] at v
  linarith

end MarkTrace
end

noncomputable section
namespace MarkTrace
open Finset
variable {ι : Type*} [Fintype ι]

def collision (i j k l : ι) : Prop := (j=i ∨ k=i ∨ k=j) ∨ (l=i ∨ l=j ∨ l=k)

instance [DecidableEq ι] (i j k l : ι) : Decidable (collision i j k l) := by
  unfold collision
  infer_instance

structure Block (A : V4 ι) : Prop where
  diag : ∀ i j k l, collision i j k l → A i j k l = 0
  swap : ∀ i j k l, A i j k l = A j i k l
  turn : ∀ i j k l, A i j k l = A k l i j

variable {A : V4 ι}

omit [Fintype ι] in
lemma Block.last (hA : Block A) (i j k l) : A i j k l = A i j l k := by
  rw [hA.turn,hA.swap k,hA.turn]

lemma Block.root (hA : Block A) : Root (d4 A) := by
  constructor
  · intro i j k e
    exact sum_eq_zero fun l _ => hA.diag j k i l (by unfold collision; grind)
  · intro i j k
    exact sum_congr rfl fun l _ => hA.swap j k i l

lemma Block.trace (hA : Block A) (i j) :
    d3 (d4 A) j i = d3 (d4 A) i j := by
  simp only [d4,d3]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  exact hA.turn _ _ _ _

lemma shell4' {Y : V4 ι} (_hY : Block Y) (C : V3 ι) :
    b4 Y (fun i j k _ => C k i j) = b3 (d4 Y) C := by
  simp only [b4,b3,d4,sum_mul]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]

lemma b4_turn {Y : V4 ι} (hY : Block Y) (B : V4 ι) :
    b4 Y (fun i j k l => B k l i j) = b4 Y B := by
  unfold b4
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
    arg 2
    ext k
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [hY.turn i j k l]

lemma shell4 {Y : V4 ι} (hY : Block Y) (C : V3 ι) :
    b4 Y (fun i j k l => C k i j + C l i j + C i k l + C j k l) =
      4*b3 (d4 Y) C := by
  have h : b4 Y (fun i j _ l => C l i j) = b4 Y (fun i j k _ => C k i j) := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [hY.last i j l k]
  have w := shell4' hY C
  have u := b4_turn hY (fun i j k _ => C k i j)
  have v := b4_turn hY (fun i j _ l => C l i j)
  unfold b4 at h w u v ⊢
  simp only [mul_add,sum_add_distrib]
  rw [v,u,h,w]
  ring

variable [DecidableEq ι]

def pr4 (K : ℝ) (A : V4 ι) (C : V3 ι) : V4 ι :=
  fun i j k l => if collision i j k l then 0 else K*A i j k l +
    (C k i j + C l i j + C i k l + C j k l)

omit [Fintype ι] in
lemma pr4_block (hA : Block A) {C : V3 ι} (hC : ∀ i j k, C i j k=C i k j)
    (K : ℝ) : Block (pr4 K A C) := by
  constructor
  · intro i j k l h; simp [pr4,h]
  · intro i j k l
    have e : collision j i k l ↔ collision i j k l := by unfold collision; grind
    simp only [pr4,e,hA.swap j i k l,hC k j i,hC l j i]
    split <;> ring
  · intro i j k l
    have e : collision k l i j ↔ collision i j k l := by unfold collision; grind
    simp only [pr4,e,hA.turn k l i j]
    split <;> ring

lemma pr4_b {Y : V4 ι} (hY : Block Y) (A : V4 ι) (C : V3 ι) (K : ℝ) :
    b4 Y (pr4 K A C) = K*b4 Y A + 4*b3 (d4 Y) C := by
  rw [← shell4 hY]
  have e (i j k l : ι) : Y i j k l * pr4 K A C i j k l =
      K*(Y i j k l * A i j k l) + Y i j k l * (C k i j+C l i j + C i k l + C j k l) := by
    unfold pr4
    split
    · rename_i h; rw [hY.diag _ _ _ _ h]; ring
    ring
  simp only [b4,e,sum_add_distrib,← mul_sum]

lemma pr4_d (ha : Block A) (C : V3 ι) (K : ℝ) {i j k : ι}
    (h : j ≠ i) (g : k ≠ i) (f : k ≠ j) :
    d4 (pr4 K A C) k i j =
      K*d4 A k i j + (n ι-3)*C k i j +
      (e3 C i j - C i i j - C j i j - C k i j) +
      (d3 C i k - C i k i - C i k j - C i k k) +
      (d3 C j k - C j k i - C j k j - C j k k) := by
  have a : A i j k i = 0 := ha.diag _ _ _ _ (Or.inr (Or.inl rfl))
  have b : A i j k j = 0 := ha.diag _ _ _ _ (Or.inr (Or.inr (Or.inl rfl)))
  have c : A i j k k = 0 := ha.diag _ _ _ _ (Or.inr (Or.inr (Or.inr rfl)))
  simp only [d4,pr4,collision,h,g,f,false_or]
  rw [skip3 h g f]
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,a,b,c]
  unfold n d3 e3
  ring

lemma variance4 (hA : Block A) {C : V3 ι} (hC : ∀ i j k, C i j k=C i k j)
    {K : ℝ} (hK : 0 < K)
    (hd : ∀ i j k, j ≠ i → k ≠ i → k ≠ j → d4 (pr4 K A C) k i j = 0) :
    0 ≤ K*b4 A A + 4*b3 (d4 A) C := by
  let G := pr4 K A C
  have g : Block G := pr4_block hA hC K
  have u (k i j : ι) : d4 G k i j = 0 := by
    by_cases e : j=i ∨ k=i ∨ k=j
    · exact sum_eq_zero fun l _ => g.diag _ _ _ _ (Or.inl e)
    exact hd i j k (fun h => e (Or.inl h)) (fun h => e (Or.inr (Or.inl h)))
      (fun h => e (Or.inr (Or.inr h)))
  have t := positive4 G
  rw [show b4 G G = _ from pr4_b g A C K,sym4 G A] at t
  simp only [b3,u,zero_mul,mul_zero,sum_const_zero,add_zero] at t
  rw [← pr4_b hA A C K]
  exact nonneg_of_mul_nonneg_right t hK

end MarkTrace
end

noncomputable section
namespace MarkTrace
open Finset
variable {ι : Type*} [Fintype ι] {A : V4 ι} {B : V3 ι}

def tail (B : V3 ι) (a b c d e : ℝ) : V3 ι := fun i j k =>
  a*B i j k + b*(d3 B i j + d3 B i k) + c*d3 B j k + d*d2 (d3 B) i + e

lemma tail_swap (hA : Block A) (a b c d e : ℝ) (i j k : ι) :
    tail (d4 A) a b c d e i j k = tail (d4 A) a b c d e i k j := by
  unfold tail
  rw [hA.root.swap i j k,hA.trace j k]
  ring

lemma tail_d (B : V3 ι) (a b c d e : ℝ) (i j : ι) :
    d3 (tail B a b c d e) i j = a*d3 B i j +
      b*(n ι*d3 B i j + d2 (d3 B) i) + c*d2 (d3 B) j +
      n ι*d*d2 (d3 B) i + n ι*e := by
  simp only [d3,tail,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,n,d2]
  ring

lemma tail_e (hA : Block A) (a b c d e : ℝ) (i j : ι) :
    e3 (tail (d4 A) a b c d e) i j = a*e3 (d4 A) i j +
      b*(d2 (d3 (d4 A)) i + d2 (d3 (d4 A)) j) + n ι*c*d3 (d4 A) i j +
      d*d1 (d2 (d3 (d4 A))) + n ι*e := by
  have s (i : ι) : ∑ k, d3 (d4 A) k i = d2 (d3 (d4 A)) i :=
    sum_congr rfl fun k _ => hA.trace i k
  simp only [e3,tail,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,n,s]
  unfold d1
  ring

lemma tail_b (hB : Root B) (a b c d e : ℝ) :
    b3 B (tail B a b c d e) = a*b3 B B +
      2*b*b2 (d3 B) (d3 B) + c*b2 (e3 B) (d3 B) +
      d*b1 (d2 (d3 B)) (d2 (d3 B)) + e*d1 (d2 (d3 B)) := by
  let X i j := b*d3 B i j + (d/2)*d2 (d3 B) i + (e/2)
  let Y j k := c*d3 B j k
  have q : b3 B (tail B a b c d e) =
      a*b3 B B + b3 B (fun i j k => X i j + X i k + Y j k) := by
    have z (i j k : ι) : B i j k * tail B a b c d e i j k =
        a*(B i j k * B i j k) + B i j k*(X i j + X i k + Y j k) := by
      simp only [tail,X,Y]
      ring
    simp only [b3,z,sum_add_distrib,← mul_sum]
  rw [q,shell3 hB]
  have f : b2 (d3 B) X = b*b2 (d3 B) (d3 B) + (d/2)*b1 (d2 (d3 B)) (d2 (d3 B)) +
      (e/2)*d1 (d2 (d3 B)) := by
    simpa only [zero_mul,add_zero,X] using b2_affine (d3 B) (d3 B) b 0 (d/2) 0 (e/2)
  have g : b2 (e3 B) Y = c*b2 (e3 B) (d3 B) := by
    simpa only [zero_mul,add_zero,Y] using b2_affine (e3 B) (d3 B) c 0 0 0 0
  rw [f,g]
  ring

set_option maxHeartbeats 1400000 in
lemma tail_proj [DecidableEq ι] (hA : Block A) (K a b c d e : ℝ) {i j k : ι}
    (h : j ≠ i) (g : k ≠ i) (f : k ≠ j) :
    let B := d4 A
    let L := d3 B
    let U := d2 L
    d4 (pr4 K A (tail B a b c d e)) k i j =
      K*B k i j +
      a*((n ι-4)*B k i j - B i j k - B j i k + e3 B i j + L i k + L j k) +
      2*b*((n ι-4)*(L i k + L j k) + U i + U j - 2*L i j) +
      2*c*((n ι-3)*L i j + U k - L i k - L j k) +
      d*((n ι-4)*(U i + U j + U k) + d1 U) + 4*(n ι-3)*e := by
  dsimp only
  rw [pr4_d hA _ _ h g f,tail_e hA,tail_d,tail_d]
  have hB := hA.root
  have x (i j : ι) : d4 A i i j = 0 := hB.diag _ _ _ (Or.inl rfl)
  have y (i j : ι) : d4 A i j i = 0 := hB.diag _ _ _ (Or.inr (Or.inl rfl))
  have z (i j : ι) : d4 A i j j = 0 := hB.diag _ _ _ (Or.inr (Or.inr rfl))
  have q (i : ι) : d3 (d4 A) i i = 0 := sum_eq_zero fun j _ => x i j
  simp only [tail,x,y,z,q,hA.trace i j,hA.trace j k,hA.trace i k,hB.swap i k j,hB.swap j k i]
  ring

end MarkTrace
end

noncomputable section
namespace MarkTrace
open Finset
variable {ι : Type*} [Fintype ι] {A : V4 ι}

set_option maxHeartbeats 1200000 in
lemma symFour (hn : 8 ≤ n ι) (hA : Block A)
    (hs : ∀ i j k, d4 A i j k = d4 A j i k) :
    let B := d4 A
    let L := d3 B
    let U := d2 L
    0 ≤ (n ι-3)*(n ι-4)*(n ι-5)*(n ι-6)*b4 A A -
      4*(n ι-3)*(n ι-4)*(n ι-5)*b3 B B +
      6*(n ι-3)*(n ι-4)*b2 L L - 4*(n ι-3)*b1 U U + (d1 U)^2 := by
  classical
  dsimp only
  let K := (n ι-3)*(n ι-4)*(n ι-5)*(n ι-6)
  let a := -(n ι-3)*(n ι-4)*(n ι-5)
  let b := (n ι-3)*(n ι-4)/2
  let d := -(n ι-3)
  let e := d1 (d2 (d3 (d4 A)))/4
  have hK : 0 < K := by
    exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  have he : e3 (d4 A) = d3 (d4 A) := by
    funext i j
    exact sum_congr rfl fun k _ => by rw [hs k i j,hA.root.swap i k j]
  have hp := variance4 hA (tail_swap hA a b b d e) hK (by
    intro i j k h g f
    rw [tail_proj hA _ _ _ _ _ _ h g f]
    dsimp only [K,a,b,d,e]
    rw [he,hs i j k,hA.root.swap j i k,hs j k i,hA.root.swap k j i]
    ring)
  rw [tail_b hA.root,he] at hp
  dsimp only [K,a,b,d,e] at hp
  linarith

set_option maxHeartbeats 1200000 in
lemma skewFour (hn : 8 ≤ n ι) (hA : Block A)
    (hc : ∀ i j k, d4 A i j k + d4 A j i k + d4 A k i j = 0) :
    let B := d4 A
    let L := d3 B
    0 ≤ (n ι-2)*(n ι-3)*b4 A A - 4*(n ι-2)*b3 B B + 12*b2 L L := by
  classical
  dsimp only
  let K := (n ι-2)*(n ι-3)
  have hK : 0 < K := mul_pos (by linarith) (by linarith)
  obtain ⟨he,hr,_⟩ := root_traces hA.root hc
  have hx (i j) : e3 (d4 A) i j = -2 * d3 (d4 A) i j := by
    rw [he,hA.trace i j]
    ring
  have hz (i : ι) : d2 (d3 (d4 A)) i = 0 := by
    have e : rev (d3 (d4 A)) = d3 (d4 A) := funext fun _ => funext fun _ => hA.trace _ _
    rw [e] at hr
    linarith [hr i]
  have hp := variance4 hA (tail_swap hA (-(n ι-2)) (1/2) (-1) 0 0) hK (by
    intro i j k h g f
    rw [tail_proj hA _ _ _ _ _ _ h g f]
    dsimp only [K]
    rw [hx,hz,hz,hz]
    linear_combination (n ι-2)*hc i j k)
  have v : b2 (e3 (d4 A)) (d3 (d4 A)) = -2*b2 (d3 (d4 A)) (d3 (d4 A)) := by
    simp only [b2,hx,mul_assoc,← mul_sum]
  rw [tail_b hA.root,v] at hp
  dsimp only [K] at hp
  linarith

end MarkTrace
end

/-! Raw graph coordinates on centered harmonic coefficients. -/
noncomputable section
namespace MarkTrace
open Finset SliceMoments
variable {ι : Type*} [Fintype ι]

structure Field (ι : Type*) [Fintype ι] where
  c : ℝ
  u : V1 ι
  B : V2 ι
  zero : ∑ i, u i = 0
  hollow : Hollow B
  center : ∀ i, ∑ j, B i j = 0

namespace Field
variable (F : Field ι)

def U := ∑ i, F.u i^2
def R (i : ι) := ∑ j, F.B i j^2
def S := ∑ i, F.R i
def v (i : ι) := ∑ j, F.B i j * F.u j
def g (i j : ι) := ∑ k, F.B i k * F.B j k

def graph : ℕ → ℝ
  | 0 => F.c^4
  | 1 => F.c^2*F.U
  | 2 => F.c^2*F.S
  | 3 => F.S*F.U
  | 4 => F.S^2
  | 5 => F.c*∑ i, F.u i*F.R i
  | 6 => ∑ i, F.v i*F.R i
  | 7 => ∑ i, F.u i^2*F.R i
  | 8 => ∑ i, F.R i^2
  | 9 => F.c*∑ i, F.u i*F.v i
  | 10 => F.c*∑ i, ∑ j, F.B i j*F.g i j
  | 11 => ∑ i, ∑ j, F.u i*F.B i j*F.g i j
  | 12 => ∑ i, F.v i^2
  | 13 => ∑ i, ∑ j, F.g i j^2
  | 14 => ∑ i, F.u i^2*F.v i
  | 15 => ∑ i, ∑ j, F.B i j^2*F.g i j
  | 16 => F.U^2
  | 17 => F.c*∑ i, F.u i^3
  | 18 => F.c*∑ i, ∑ j, F.B i j^3
  | 19 => ∑ i, ∑ j, F.u i*F.B i j^3
  | 20 => ∑ i, ∑ j, F.u i*F.u j*F.B i j^2
  | 21 => ∑ i, F.u i^4
  | 22 => ∑ i, ∑ j, F.B i j^4
  | _ => 0

lemma Bdiag (i : ι) : F.B i i = 0 := F.hollow.diag i
lemma Bsym (i j : ι) : F.B j i = F.B i j := F.hollow.symm j i
lemma gdiag (i : ι) : F.g i i = F.R i := by simp [g,R,sq]
lemma gsym (i j : ι) : F.g j i = F.g i j := by simp only [g,mul_comm]
lemma col (i : ι) : ∑ j, F.B j i = 0 := by
  simp only [F.Bsym i,F.center]
lemma vzero : ∑ i, F.v i = 0 := by
  unfold v
  rw [sum_comm]
  simp only [← sum_mul,F.col,zero_mul,sum_const_zero]
lemma gzero (i : ι) : ∑ j, F.g i j = 0 := by
  unfold g
  rw [sum_comm]
  simp only [← mul_sum,F.col,mul_zero,sum_const_zero]

lemma v2 : ∑ i, ∑ j, F.u i * (F.u j * F.g i j) = F.graph 12 := by
  simp only [graph,v,g,← mul_sum]
  exact centeredSquare F.u F.hollow

lemma vR : ∑ i, ∑ j, F.u i * (F.B i j * F.R j) = F.graph 6 := by
  rw [sum_comm]
  simp only [graph,v,sum_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [F.Bsym i j]
  ring

def site (x y z t : ℝ) : V1 ι := fun i => x * (F.c*F.u i) + y*F.u i^2 + z*F.v i + t*F.R i

lemma site_sum (x y z t : ℝ) : d1 (F.site x y z t) = y*F.U+t*F.S := by
  simp only [d1,site,sum_add_distrib,← mul_sum,F.zero,F.vzero,mul_zero,zero_add,add_zero,U,S]

lemma site_norm (x y z t : ℝ) :
    b1 (F.site x y z t) (F.site x y z t) =
      x^2*F.graph 1 + 2*x*y*F.graph 17 + 2*x*z*F.graph 9 + 2*x*t*F.graph 5 +
      y^2*F.graph 21 + 2*y*z*F.graph 14 + 2*y*t*F.graph 7 + z^2*F.graph 12 +
      2*z*t*F.graph 6 + t^2*F.graph 8 := by
  have e (i : ι) : F.site x y z t i * F.site x y z t i =
      x^2*F.c^2*F.u i^2 + 2*x*y*F.c*F.u i^3 + 2*x*z*F.c*(F.u i*F.v i) +
      2*x*t*F.c*(F.u i*F.R i) + y^2*F.u i^4 + 2*y*z*(F.u i^2*F.v i) +
      2*y*t*(F.u i^2*F.R i) + z^2*F.v i^2 + 2*z*t*(F.v i*F.R i) + t^2*F.R i^2 := by
    unfold site
    ring
  simp only [b1,e,sum_add_distrib,← mul_sum,graph,U]
  ring

end Field
end MarkTrace
end

noncomputable section
namespace MarkTrace
open Finset SliceMoments
variable {ι : Type*} [Fintype ι]

namespace Field
variable (F : Field ι)

def unpair (x y z t a b : ℝ) : V2 ι := fun i j =>
  x*(F.c*F.B i j)+y*(F.u i*F.u j)+z*(F.u i*F.B i j)+t*(F.u j*F.B i j)+
  a*F.g i j+b*F.B i j^2

def unpairMain (x y z t a b : ℝ) : V2 ι := fun i j =>
  x^2*F.c^2*F.B i j^2+2*x*y*F.c*(F.u i*(F.B i j*F.u j))+
  2*x*a*F.c*(F.B i j*F.g i j)+2*x*b*F.c*F.B i j^3+
  y^2*(F.u i^2*F.u j^2)+2*y*a*(F.u i*(F.u j*F.g i j))+
  (2*y*b+2*z*t)*(F.u i*F.u j*F.B i j^2)+a^2*F.g i j^2+
  2*a*b*(F.B i j^2*F.g i j)+b^2*F.B i j^4

def unpairSide (x y a b z : ℝ) : V2 ι := fun i j =>
  z^2*(F.u i^2*F.B i j^2)+2*z*x*F.c*(F.u i*F.B i j^2)+
  2*z*y*(F.u i^2*(F.B i j*F.u j))+2*z*a*(F.u i*F.B i j*F.g i j)+
  2*z*b*(F.u i*F.B i j^3)

lemma main_total (x y z t a b : ℝ) : d1 (d2 (F.unpairMain x y z t a b)) =
    x^2*F.graph 2+2*x*y*F.graph 9+2*x*a*F.graph 10+2*x*b*F.graph 18+
    y^2*F.graph 16+2*y*a*F.graph 12+(2*y*b+2*z*t)*F.graph 20+
    a^2*F.graph 13+2*a*b*F.graph 15+b^2*F.graph 22 := by
  have e : (∑ i, F.u i * ∑ j, F.u j * F.g i j) = ∑ i, F.v i^2 := by
    simpa only [graph,← mul_sum] using F.v2
  simp only [d1,d2,unpairMain,sum_add_distrib,← mul_sum,graph,S,R,U,v]
  simp only [v] at e
  rw [e,← sum_mul]
  ring

lemma side_total (x y a b z : ℝ) : d1 (d2 (F.unpairSide x y a b z)) =
    z^2*F.graph 7+2*z*x*F.graph 5+2*z*y*F.graph 14+2*z*a*F.graph 11+2*z*b*F.graph 19 := by
  simp only [d1,d2,unpairSide,sum_add_distrib,← mul_sum,graph,v,R]
  ring

variable [DecidableEq ι]
def pair (x y z t a b : ℝ) : V2 ι := off (F.unpair x y z t a b)

lemma pair_zero (x y z t a b : ℝ) (i : ι) : F.pair x y z t a b i i = 0 := by
  simp [pair,off]

lemma pair_swap (x y z t a b : ℝ) (i j : ι) :
    F.pair x y z t a b j i = F.pair x y t z a b i j := by
  simp only [pair,off,eq_comm (a:=j) (b:=i),unpair,F.Bsym i j,F.gsym i j]
  split <;> ring

lemma pair_sum (x y z t a b : ℝ) :
    d2 (F.pair x y z t a b) = F.site 0 (-y) t (b-a) := by
  funext i
  unfold d2 pair
  rw [off_sum _ (mem_univ i)]
  simp only [unpair,site,sum_add_distrib,← mul_sum,F.center,F.gzero,F.zero,F.gdiag,F.Bdiag,
    show (∑ j, F.u j*F.B i j) = F.v i from sum_congr rfl (fun _ _ => mul_comm ..),R]
  ring

lemma pair_norm (x y z t a b : ℝ) :
    b2 (F.pair x y z t a b) (F.pair x y z t a b) =
    x^2*F.graph 2+2*x*y*F.graph 9+2*x*a*F.graph 10+2*x*b*F.graph 18+
    y^2*(F.graph 16-F.graph 21)+2*y*a*(F.graph 12-F.graph 7)+
    (2*y*b+2*z*t)*F.graph 20+a^2*(F.graph 13-F.graph 8)+2*a*b*F.graph 15+b^2*F.graph 22+
    (z^2+t^2)*F.graph 7+2*(z+t)*(x*F.graph 5+y*F.graph 14+a*F.graph 11+b*F.graph 19) := by
  let A := F.unpairMain x y z t a b
  let H := F.unpairSide x y a b
  let Q := F.site 0 y 0 a
  have e (i j : ι) : F.pair x y z t a b i j * F.pair x y z t a b i j =
      off (fun i j => A i j + H z i j + H t j i) i j := by
    simp only [pair,off,A,H,unpairMain,unpairSide,unpair,F.Bsym i j,F.gsym i j]
    split <;> ring
  have g (i : ι) : A i i + H z i i + H t i i = Q i * Q i := by
    simp only [A,H,Q,unpairMain,unpairSide,site,F.Bdiag,F.gdiag]
    ring
  have u (i : ι) : ∑ j, F.pair x y z t a b i j * F.pair x y z t a b i j =
      d2 A i + d2 (H z) i + d2 (rev (H t)) i - Q i * Q i := by
    simp only [e]
    rw [off_sum _ (mem_univ i),g,sum_add_distrib,sum_add_distrib]
    rfl
  have w : d1 (d2 (rev (H t))) = d1 (d2 (H t)) := by unfold d1 d2 rev; rw [sum_comm]
  calc
    _ = d1 (d2 A) + d1 (d2 (H z)) + d1 (d2 (rev (H t))) - b1 Q Q := by
      simp only [b2,u,sum_sub_distrib,sum_add_distrib,d1,b1]
    _ = _ := by
      rw [w,F.main_total,F.side_total,F.side_total,F.site_norm]
      ring

end Field
end MarkTrace
end

noncomputable section
namespace MarkTrace
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def distinct3 (X : V3 ι) : V3 ι := fun i j k => if j=i ∨ k=i ∨ k=j then 0 else X i j k

lemma restrict3 (X : V3 ι) (hX : ∀ i, X i i i=0) :
    (∑ i, ∑ j, ∑ k, distinct3 X i j k) =
      (∑ i, ∑ j, ∑ k, X i j k) - (∑ i, ∑ k, X i i k) -
      (∑ i, ∑ j, X i j i) - (∑ i, ∑ j, X i j j) := by
  have e (i j k : ι) : distinct3 X i j k = X i j k -
      (if j=i then X i i k else 0) - (if k=i then X i j i else 0) -
      (if k=j then X i j j else 0) := by
    by_cases hj : j=i
    · subst j
      simp [distinct3,hX]
    by_cases hk : k=i
    · subst k
      simp [distinct3,hj,Ne.symm hj]
    by_cases h : k=j
    · subst k
      simp [distinct3,hj]
    simp [distinct3,hj,hk,h]
  simp only [e,sum_sub_distrib,Fintype.sum_ite_eq']
  have f (i : ι) : (∑ j, ∑ k, if j=i then X i i k else 0) = ∑ k, X i i k := by
    rw [sum_comm]
    simp
  simp only [f]

namespace Field
variable (F : Field ι)

def lift3 (x y : ℝ) : V3 ι :=
  fun i j k => x*(F.u i*F.B j k)+y*(F.B i j*F.B i k)

def row3 (x y : ℝ) := distinct3 (F.lift3 x y)

lemma row3_root (x y : ℝ) : Root (F.row3 x y) := by
  constructor
  · intro i j k e; simp [row3,distinct3,e]
  · intro i j k
    have e : (j=i ∨ k=i ∨ k=j) ↔ (k=i ∨ j=i ∨ j=k) := by
      rw [eq_comm (a:=k) (b:=j),or_left_comm]
    simp only [row3,distinct3,lift3,e,F.Bsym j k,mul_comm (F.B i j)]
    
lemma row3_norm (x y : ℝ) :
    b3 (F.row3 x y) (F.row3 x y) =
      x^2*(F.graph 3-2*F.graph 7) + 2*x*y*F.graph 11 + y^2*(F.graph 8-F.graph 22) := by
  let P := F.lift3 x y
  let X : V3 ι := fun i j k => P i j k * P i j k
  have h (i : ι) : X i i i = 0 := by simp [X,P,lift3,F.Bdiag]
  have g : b3 (F.row3 x y) (F.row3 x y) = ∑ i, ∑ j, ∑ k, distinct3 X i j k := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    unfold row3 distinct3 X P
    split <;> simp
  have a (i j k) : X i j k = x^2*(F.u i^2*F.B j k^2) +
      2*x*y*(F.u i*F.B i j*(F.B i k*F.B j k))+y^2*(F.B i j^2*F.B i k^2) := by
    unfold X P lift3
    ring
  have b (i j) : X i i j = x^2*(F.u i^2*F.B i j^2) := by rw [a,F.Bdiag]; ring
  have c (i j) : X i j i = x^2*(F.u i^2*F.B i j^2) := by rw [a,F.Bdiag,F.Bsym i j]; ring
  have d (i j) : X i j j = y^2*F.B i j^4 := by rw [a,F.Bdiag]; ring
  rw [g,restrict3 _ h]
  have e : (∑ i, ∑ j, ∑ k, X i j k) =
      x^2*F.graph 3 + 2*x*y*F.graph 11 + y^2*F.graph 8 := by
    simp only [a,sum_add_distrib,← mul_sum,← sum_mul,graph,U,S,R]
    simp only [sq,Field.g]
    ring
  rw [e]
  simp only [b,c,d,← mul_sum,graph,R]
  ring

lemma row3_cross (x y : ℝ) :
    b3 (F.row3 x y) (fun i j k => F.row3 x y j i k) =
      x^2*(F.graph 12-F.graph 7) + 2*x*y*(F.graph 6-F.graph 19) + y^2*F.graph 15 := by
  let P := F.lift3 x y
  let X : V3 ι := fun i j k => P i j k * P j i k
  have h (i : ι) : X i i i = 0 := by simp [X,P,lift3,F.Bdiag]
  have g : b3 (F.row3 x y) (fun i j k => F.row3 x y j i k) = ∑ i, ∑ j, ∑ k, distinct3 X i j k := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    have e : (i=j ∨ k=j ∨ k=i) ↔ (j=i ∨ k=i ∨ k=j) := by
      rw [eq_comm (a:=i) (b:=j),or_comm (a:=k=j)]
    simp only [row3,distinct3,X,P,e]
    split <;> simp
  have a (i j k) : X i j k = x^2*(F.u i*(F.u j*(F.B i k*F.B j k))) +
      x*y*(F.u i*(F.B i j*F.B j k^2)) + x*y*(F.u j*(F.B j i*F.B i k^2)) +
      y^2*(F.B i j^2*(F.B i k*F.B j k)) := by
    simp only [X,P,lift3,F.Bsym i j]
    ring
  have b (i j) : X i i j = x^2*(F.u i^2*F.B i j^2) := by rw [a,F.Bdiag]; ring
  have c (i j) : X i j i = x*y*(F.u i*F.B i j^3) := by rw [a,F.Bdiag,F.Bsym i j]; ring
  have d (i j) : X i j j = x*y*(F.u j*F.B j i^3) := by rw [a,F.Bdiag,F.Bsym i j]; ring
  rw [g,restrict3 _ h]
  have e : (∑ i, ∑ j, ∑ k, X i j k) =
      x^2*F.graph 12 + 2*x*y*F.graph 6 + y^2*F.graph 15 := by
    simp only [a,sum_add_distrib,← mul_sum]
    have e₂ := F.v2
    have e₃ := F.vR
    have e₄ : (∑ i, ∑ j, F.u j * (F.B j i * F.R i)) = F.graph 6 := by rw [sum_comm]; exact F.vR
    simp only [Field.g,R,← mul_sum] at e₂ e₃ e₄
    rw [e₂,e₃,e₄]
    simp only [graph,Field.g]
    ring
  have t : (∑ i, ∑ j, F.u j*F.B j i^3) = F.graph 19 := by rw [sum_comm]; rfl
  have f : (∑ i, ∑ j, X i j j) = x*y*F.graph 19 := by
    simp only [d,← mul_sum]
    rw [t]
  rw [e,f]
  simp only [b,c,← mul_sum,graph,R]
  ring

end Field
end MarkTrace
end

noncomputable section
namespace MarkTrace.Field
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Field ι)

def row4 : V4 ι := fun i j k l => if collision i j k l then 0 else F.B i j * F.B k l

lemma row4_block : Block F.row4 := by
  constructor
  · intro i j k l e; simp [row4,e]
  · intro i j k l
    have e : collision j i k l ↔ collision i j k l := by unfold collision; grind
    simp only [row4,e,F.Bsym i j]
  · intro i j k l
    have e : collision k l i j ↔ collision i j k l := by unfold collision; grind
    simp only [row4,e,mul_comm (F.B i j)]

omit [DecidableEq ι] in
lemma edge_rows :
    ∑ i, ∑ j, F.B i j ^ 2 * F.R i = F.graph 8 := by
  simp only [graph,R,← sum_mul,sq]

omit [DecidableEq ι] in
lemma edge_cols :
    ∑ i, ∑ j, F.B i j ^ 2 * F.R j = F.graph 8 := by
  rw [sum_comm,← F.edge_rows]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [F.Bsym i j]

lemma row4_norm : b4 F.row4 F.row4 = F.graph 4 - 4 * F.graph 8 + 2 * F.graph 22 := by
  let X : V3 ι := fun i j k => F.B i j^2 * (F.R k - F.B k i^2 - F.B k j^2)
  have hx (i : ι) : X i i i = 0 := by simp [X,F.Bdiag]
  have m (i j k : ι) : ∑ l, F.row4 i j k l * F.row4 i j k l = distinct3 X i j k := by
    by_cases e : j=i ∨ k=i ∨ k=j
    · simp [row4,collision,e,distinct3]
    obtain ⟨h,g,f⟩ : j≠i ∧ k≠i ∧ k≠j := by grind
    have u (l : ι) : F.row4 i j k l * F.row4 i j k l =
        F.B i j^2 * (if l=i ∨ l=j ∨ l=k then 0 else F.B k l^2) := by
      simp only [row4,collision,e,false_or]
      split <;> ring
    simp only [u,← mul_sum,skip3 h g f,F.Bdiag,distinct3,e,if_false]
    dsimp [X,R]
    ring
  have a : (∑ i, ∑ j, ∑ k, X i j k) = F.graph 4 - F.graph 8 - F.graph 8 := by
    have z (i : ι) : (∑ k, F.B k i^2) = F.R i := by simp only [F.Bsym i,R]
    simp only [X,← mul_sum,sum_sub_distrib,z]
    simp only [mul_sub,sum_sub_distrib]
    rw [F.edge_rows,F.edge_cols]
    simp only [graph,S,R,← sum_mul]
    ring
  have b : (∑ i, ∑ j, X i j i) = F.graph 8 - F.graph 22 := by
    have t (i j) : X i j i = F.B i j^2 * F.R i - F.B i j^4 := by
      simp only [X,F.Bdiag]
      ring
    simp only [t,sum_sub_distrib,F.edge_rows]
    rfl
  have c : (∑ i, ∑ j, X i j j) = F.graph 8 - F.graph 22 := by
    have t (i j) : X i j j = F.B i j^2 * F.R j - F.B i j^4 := by
      simp only [X,F.Bdiag,F.Bsym i j]
      ring
    simp only [t,sum_sub_distrib,F.edge_cols]
    rfl
  simp only [b4,m,restrict3 X hx,a,b,c]
  have z (i k) : X i i k = 0 := by simp [X,F.Bdiag]
  simp only [z,sum_const_zero]
  ring

lemma row4_cross :
    b4 F.row4 (fun i j k l => F.row4 i k j l) =
      F.graph 13 - 2 * F.graph 8 + F.graph 22 := by
  let X : V3 ι := fun i j k => F.B i j*F.B i k*F.g j k - F.B i j^2 * F.B i k^2
  have hx (i : ι) : X i i i = 0 := by simp [X,F.Bdiag]
  have m (i j k : ι) : ∑ l, F.row4 i j k l * F.row4 i k j l = distinct3 X i j k := by
    have H (l : ι) : collision i k j l ↔ collision i j k l := by unfold collision; grind
    by_cases e : j=i ∨ k=i ∨ k=j
    · simp [row4,collision,e,distinct3]
    obtain ⟨h,g,f⟩ : j≠i ∧ k≠i ∧ k≠j := by grind
    have u (l : ι) : F.row4 i j k l * F.row4 i k j l =
        (F.B i j*F.B i k)*(if l=i ∨ l=j ∨ l=k then 0 else F.B j l * F.B k l) := by
      simp only [row4,H]
      simp only [collision,e,false_or]
      split <;> ring
    simp only [u,← mul_sum,skip3 h g f,F.Bdiag,distinct3,e,if_false,F.Bsym i j,F.Bsym i k]
    dsimp [X,Field.g]
    ring
  have a : (∑ i, ∑ j, ∑ k, X i j k) = F.graph 13 - F.graph 8 := by
    have v : (∑ i, ∑ j, ∑ k, F.B i j*F.B i k*F.g j k) = F.graph 13 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [← sum_mul]
      have b : (∑ i, F.B i j*F.B i k) = F.g j k := by
        simp only [F.Bsym j,F.Bsym k,Field.g]
      rw [b]
      exact (sq _).symm
    simp only [X,sum_sub_distrib,v,← mul_sum]
    change _ - (∑ i, ∑ j, F.B i j^2 * F.R i) = _
    rw [F.edge_rows]
  have c : (∑ i, ∑ j, X i j j) = F.graph 8 - F.graph 22 := by
    have t (i j) : X i j j = F.B i j^2 * F.R j - F.B i j^4 := by
      simp only [X,F.gdiag]
      ring
    simp only [t,sum_sub_distrib,F.edge_cols]
    rfl
  simp only [b4,m,restrict3 X hx,a,c]
  have z (i k) : X i i k = 0 := by simp [X,F.Bdiag]
  have y (i j) : X i j i = 0 := by simp [X,F.Bdiag]
  simp only [z,y,sum_const_zero]
  ring

end MarkTrace.Field
end

noncomputable section
namespace MarkTrace
open Finset
variable {ι : Type*} [Fintype ι]

def defect (a b x y z : ℝ) :=
  (a*x+b*(y+z))*(a*x+b*(y+z)) - (a^2+2*b^2)*(x*x) - (4*a*b+2*b^2)*(x*y)

lemma defect_null (a b x y z : ℝ) :
    defect a b x y z + defect a b y z x + defect a b z x y = 0 := by
  unfold defect
  ring

lemma ternary (f : V3 ι) (hf : ∀ i j k, f i j k + f j k i + f k i j = 0) :
    (∑ i, ∑ j, ∑ k, f i j k) = 0 := by
  have r (u : V3 ι) :
      (∑ i, ∑ j, ∑ k, u i j k) = ∑ i, ∑ j, ∑ k, u j k i := by
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have e : (∑ i, ∑ j, ∑ k, (f i j k + f j k i + f k i j)) = 0 := by simp [hf]
  simp only [sum_add_distrib] at e
  linarith [r f, r (fun i j k => f j k i)]

def mix3 (a b : ℝ) (X : V3 ι) : V3 ι :=
  fun i j k => a*X i j k + b*(X j i k + X k i j)

lemma mix3_norm {X : V3 ι} (h : Root X) (a b : ℝ) :
    b3 (mix3 a b X) (mix3 a b X) = (a^2+2*b^2)*b3 X X +
      (4*a*b+2*b^2)*b3 X (fun i j k => X j i k) := by
  have e := ternary (fun i j k => defect a b (X i j k) (X j i k) (X k i j)) (by
    intro i j k
    rw [h.swap j k i,h.swap k j i,h.swap i k j]
    exact defect_null _ _ _ _ _)
  simp only [defect,sum_sub_distrib,← mul_sum] at e
  unfold b3 mix3
  linarith

omit [Fintype ι] in
lemma mix3_root {X : V3 ι} (h : Root X) (a b : ℝ) : Root (mix3 a b X) := by
  constructor
  · intro i j k e
    rw [mix3,h.diag _ _ _ e,h.diag j i k (by grind),h.diag k i j (by grind)]
    ring
  · intro i j k
    simp only [mix3,h.swap i j k]
    ring

omit [Fintype ι] in
lemma mix3_sym {X : V3 ι} (h : Root X) (a : ℝ) (i j k : ι) :
    mix3 a a X i j k = mix3 a a X j i k := by
  simp only [mix3,h.swap k i j]
  ring

omit [Fintype ι] in
lemma mix3_cyclic {X : V3 ι} (h : Root X) (a : ℝ) (i j k : ι) :
    mix3 (2*a) (-a) X i j k + mix3 (2*a) (-a) X j i k +
    mix3 (2*a) (-a) X k i j = 0 := by
  simp only [mix3,h.swap i k j,h.swap j k i,h.swap k j i]
  ring

namespace Field
variable [DecidableEq ι] (F : Field ι)

lemma row3_sum (x y : ℝ) (i j : ι) (h : j ≠ i) :
    d3 (F.row3 x y) i j = -x*(F.u i*F.B i j)-y*F.B i j^2 := by
  simp only [d3,row3,distinct3,h,false_or]
  rw [skip2 h]
  simp only [lift3,sum_add_distrib,← mul_sum,F.center,F.Bdiag,F.Bsym i j]
  ring

lemma row3_other (x y : ℝ) (i j : ι) (h : j ≠ i) :
    e3 (F.row3 x y) i j = -x*((F.u i+F.u j)*F.B i j)+y*F.g i j := by
  have e (k) : (i=k ∨ j=k ∨ j=i) ↔ (k=i ∨ k=j) := by
    simp only [eq_comm (a:=i) (b:=k),eq_comm (a:=j) (b:=k),h,or_false]
  simp only [e3,row3,distinct3,e]
  rw [skip2 h]
  have z : (∑ k, F.B k i * F.B k j) = F.g i j := by simp only [F.Bsym i,F.Bsym j,g]
  simp only [lift3,sum_add_distrib,← mul_sum,← sum_mul,F.zero,F.Bdiag,z]
  ring

lemma mix3_sum (x y a b : ℝ) :
    d3 (mix3 a b (F.row3 x y)) =
      F.pair 0 0 (-(a+b)*x) (-2*b*x) (b*y) (-(a+b)*y) := by
  funext i j
  by_cases h : j=i
  · subst j
    rw [F.pair_zero]
    exact sum_eq_zero fun k _ => (mix3_root (F.row3_root x y) a b).diag _ _ _ (Or.inl rfl)
  have e : d3 (mix3 a b (F.row3 x y)) i j =
      a*d3 (F.row3 x y) i j + b*(d3 (F.row3 x y) j i + e3 (F.row3 x y) i j) := by
    simp only [d3,e3,mix3,sum_add_distrib,← mul_sum]
  rw [e,F.row3_sum x y i j h,F.row3_sum x y j i (Ne.symm h),F.row3_other x y i j h]
  simp only [pair,SliceMoments.off,unpair,if_neg (Ne.symm h),F.Bsym i j]
  ring

end Field
end MarkTrace
end

noncomputable section
namespace MarkTrace
open Finset
variable {ι : Type*} [Fintype ι]

def mix4 (a b : ℝ) (X : V4 ι) : V4 ι := fun i j k l =>
  a*X i j k l + b*(X i k j l + X i l j k)

lemma mix4_norm {X : V4 ι} (h : Block X) (a b : ℝ) :
    b4 (mix4 a b X) (mix4 a b X) = (a^2+2*b^2)*b4 X X +
      (4*a*b+2*b^2)*b4 X (fun i j k l => X i k j l) := by
  have e : (∑ i, ∑ j, ∑ k, ∑ l, defect a b (X i j k l) (X i k j l) (X i l j k)) = 0 := by
    apply sum_eq_zero
    intro i _
    exact ternary (fun j k l => defect a b (X i j k l) (X i k j l) (X i l j k)) (by
      intro j k l
      rw [h.last i k l j,h.last i l k j,h.last i j l k]
      exact defect_null _ _ _ _ _)
  simp only [defect,sum_sub_distrib,← mul_sum] at e
  unfold b4 mix4
  linarith

omit [Fintype ι] in
lemma mix4_block {X : V4 ι} (h : Block X) (a b : ℝ) : Block (mix4 a b X) := by
  constructor
  · intro i j k l e
    have p : collision i k j l := by unfold collision at *; grind
    have q : collision i l j k := by unfold collision at *; grind
    rw [mix4,h.diag _ _ _ _ e,h.diag _ _ _ _ p,h.diag _ _ _ _ q]
    ring
  · intro i j k l
    simp only [mix4,h.swap j i k l,h.turn j k i l,h.turn j l i k]
    ring
  · intro i j k l
    simp only [mix4,h.turn k l i j,h.swap k i l j,h.swap k j l i,h.turn j k l i,
      h.last i k l j,h.swap l i j k]

namespace Field
variable [DecidableEq ι] (F : Field ι)

lemma row4_sum :
    d4 F.row4 = mix3 0 (-1) (F.row3 0 1) := by
  funext k i j
  by_cases e : j=i ∨ k=i ∨ k=j
  · have h : i=k ∨ j=k ∨ j=i := by grind
    rw [F.row4_block.root.diag k i j h,(mix3_root (F.row3_root 0 1) _ _).diag _ _ _ h]
  obtain ⟨h,g,f⟩ : j≠i ∧ k≠i ∧ k≠j := by grind
  simp only [d4,row4,collision,e,false_or]
  rw [skip3 h g f,← mul_sum,F.center]
  simp only [mix3,row3,distinct3,lift3,h,Ne.symm h,g,f,Ne.symm g,Ne.symm f,false_or,if_false,F.Bdiag,
    F.Bsym i k,F.Bsym j k,F.Bsym i j]
  ring

lemma mix4_sum (a b : ℝ) :
    d4 (mix4 a b F.row4) = mix3 (-2*b) (-(a+b)) (F.row3 0 1) := by
  funext k i j
  have e : d4 (mix4 a b F.row4) k i j =
      a*d4 F.row4 k i j + b*(d4 F.row4 j i k + d4 F.row4 i j k) := by
    have h (l) : F.row4 i l j k = F.row4 j k i l := F.row4_block.turn _ _ _ _
    simp only [d4,mix4,h,sum_add_distrib,← mul_sum]
  rw [e,F.row4_sum]
  have s := (F.row3_root 0 1).swap
  simp only [mix3,s k j i,s i k j,s j k i]
  ring

end Field
end MarkTrace
end

/-! Seven PSD conditions on a normalized graph vector. The level zero
form, which is the square of a scalar linear combination, is included. -/
noncomputable section
namespace MarkTrace
open Finset

namespace Cone
variable (G : ℕ → ℝ)

variable (N : ℝ)
structure Positive : Prop where
  zero : ∀ x y z, 0 ≤ m0 G x y z
  one : ∀ x y z t, 0 ≤ s1 G N x y z t
  pair : ∀ x y z a b, 0 ≤ s2 G N x y z a b
  difference : 0 ≤ t2 G N
  triple : ∀ x y, 0 ≤ s3 G N x y
  rooted : ∀ x y, 0 ≤ t3 G N x y
  four : 0 ≤ s4 G N
  cyclic : 0 ≤ t4 G N

end Cone

namespace Field
open Cone
variable {ι : Type*} [Fintype ι] (F : Field ι)

lemma measure0 (x y z : ℝ) :
    m0 F.graph x y z = (x*F.c^2 + y*F.U + z*F.S)^2 := by
  simp only [m0,graph]
  ring

lemma measure1 (x y z t : ℝ) :
    m1 F.graph x y z t = b1 (F.site x y z t) (F.site x y z t) := (F.site_norm ..).symm

variable [DecidableEq ι]

lemma measure2 (x y z t a b : ℝ) :
    m2 F.graph x y z t a b = b2 (F.pair x y z t a b) (F.pair x y z t a b) :=
  (F.pair_norm ..).symm

lemma measure3 (x y a b : ℝ) :
    m3 F.graph x y a b = b3 (mix3 a b (F.row3 x y)) (mix3 a b (F.row3 x y)) := by
  rw [mix3_norm (F.row3_root x y),F.row3_norm,F.row3_cross]
  rfl

lemma measure4 (a b : ℝ) :
    m4 F.graph a b = b4 (mix4 a b F.row4) (mix4 a b F.row4) := by
  rw [mix4_norm F.row4_block,F.row4_norm,F.row4_cross]
  rfl

lemma pair_cross (x y : ℝ) :
    let A := F.pair 0 0 (-x) (2*x) (-y) (-y)
    let B := F.pair 0 0 x x (-2*y) (-2*y)
    2*b2 A (rev A) = b2 B B - 2*b2 A A := by
  intro A B
  have e (i j) : B i j = A i j + rev A i j := by
    simp only [A,B,rev,F.pair_swap 0 0 (-x) (2*x) (-y) (-y) i j]
    simp only [pair,SliceMoments.off,unpair]
    split <;> ring
  have z : b2 B B = b2 A A + b2 A (rev A) + b2 (rev A) A + b2 (rev A) (rev A) := by
    simp only [b2,e,mul_add,add_mul,sum_add_distrib]
    ring
  rw [z,flip2' A A,sym2 (rev A) A]
  ring

end Field
end MarkTrace
end

noncomputable section
namespace MarkTrace.Field
open Cone
variable {ι : Type*} [Fintype ι] (F : Field ι)

lemma one_pos (hn : 8 ≤ n ι) (x y z t : ℝ) : 0 ≤ s1 F.graph (n ι) x y z t := by
  rw [s1,F.measure1,F.measure0,zero_mul,zero_add,← F.site_sum x y z t]
  exact levelOne _ hn

lemma pair_pos (hn : 8 ≤ n ι) (x y z a b : ℝ) : 0 ≤ s2 F.graph (n ι) x y z a b := by
  classical
  have h := symTwo (F.pair x y z z a b) hn (F.pair_zero _ _ _ _ _ _) (fun i j => F.pair_swap _ _ _ _ _ _ j i)
  rw [F.pair_sum,F.site_sum] at h
  rw [s2,F.measure2,F.measure1,F.measure0,zero_mul,zero_add]
  exact h

lemma diff_pos (hn : 8 ≤ n ι) : 0 ≤ t2 F.graph (n ι) := by
  classical
  let A := F.pair 0 0 1 (-1) 0 0
  have e (i j) : A i j = -A j i := by
    dsimp only [A]
    rw [F.pair_swap 0 0 1 (-1) 0 0 i j]
    simp only [pair,SliceMoments.off,unpair]
    split <;> ring
  have h := skewTwo A hn (F.pair_zero _ _ _ _ _ _) e
  unfold A at h
  rw [F.pair_sum,neg_zero,sub_self] at h
  rw [t2,F.measure2,F.measure1]
  exact mul_nonneg (by linarith) h

lemma triple_pos (hn : 8 ≤ n ι) (x y : ℝ) : 0 ≤ s3 F.graph (n ι) x y := by
  classical
  have z := F.row3_root x y
  have h := symThree hn (mix3_root z 1 1) (mix3_sym z 1)
  rw [F.mix3_sum,show -(1+1)*x = -2*x by ring,show -(1+1)*y = -2*y by ring,one_mul y,
    F.pair_sum,neg_zero,show -2*y-y = -3*y by ring,F.site_sum] at h
  rw [s3,F.measure3,F.measure2,F.measure1,F.measure0]
  simpa only [one_mul,mul_one,zero_mul,zero_add] using h

lemma rooted_pos (hn : 8 ≤ n ι) (x y : ℝ) : 0 ≤ t3 F.graph (n ι) x y := by
  classical
  have z := F.row3_root x y
  have h := skewThree hn (mix3_root z (2*1) (-1)) (mix3_cyclic z 1)
  rw [mul_one,F.mix3_sum,show -(2+ -1)*x = -x by ring,show -(2+ -1)*y = -y by ring,
    show -2 * -1 * x = 2*x by ring,neg_one_mul,F.pair_sum,neg_zero,sub_self] at h
  rw [t3,F.measure3,F.measure2,F.measure2,F.measure1]
  apply mul_nonneg (by linarith)
  have e := F.pair_cross x y
  dsimp only at e
  linear_combination h - (n ι-4)*e

lemma four_pos (hn : 8 ≤ n ι) : 0 ≤ s4 F.graph (n ι) := by
  classical
  have z := F.row3_root 0 1
  have h := symFour hn (mix4_block F.row4_block 1 1) (by
    rw [F.mix4_sum,show (-2:ℝ)*1 = -(1+1) by ring]
    exact mix3_sym z _)
  dsimp only at h
  rw [F.mix4_sum,mul_one,show -(1+1:ℝ) = -2 by ring,F.mix3_sum,mul_zero,mul_zero,
    mul_one,show -(-2 + -2:ℝ)*1 = 4 by ring,F.pair_sum,neg_zero,show (4:ℝ) - -2 = 6 by ring,
    F.site_sum] at h
  rw [s4,F.measure4,F.measure3,F.measure2,F.measure1,F.measure0]
  simpa only [zero_mul,zero_add] using h

lemma cyclic_pos (hn : 8 ≤ n ι) : 0 ≤ t4 F.graph (n ι) := by
  classical
  have z := F.row3_root 0 1
  have h := skewFour hn (mix4_block F.row4_block 2 (-1)) (by
    rw [F.mix4_sum,show -2 * -1 = (2:ℝ)*1 by ring,show -(2+ -1:ℝ) = -1 by ring]
    exact mix3_cyclic z 1)
  dsimp only at h
  rw [F.mix4_sum,show -2 * -1 = (2:ℝ) by ring,show -(2+ -1:ℝ) = -1 by ring,
    F.mix3_sum,mul_zero,mul_zero,mul_one,show -(2 + -1:ℝ)*1 = -1 by ring] at h
  rw [t4,F.measure4,F.measure3,F.measure2]
  exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) h

theorem cone_positive (hn : 8 ≤ n ι) : Positive F.graph (n ι) := by
  refine ⟨?_,F.one_pos hn,F.pair_pos hn,F.diff_pos hn,F.triple_pos hn,F.rooted_pos hn,
    F.four_pos hn,F.cyclic_pos hn⟩
  intro x y z
  rw [F.measure0]
  exact sq_nonneg _

end MarkTrace.Field
end

noncomputable section
namespace MarkTrace
open Finset SliceMoments
variable {ι : Type*} [Fintype ι]

namespace Field
variable (F : Field ι)

lemma den_eq (P : ℕ → ℝ) : denominator F.graph P = moment2 F.c F.u F.B P ^ 2 := by
  simp only [denominator,moment2,graph,S,U,R]
  ring

lemma num_eq (P T : ℕ → ℝ) : numerator F.graph P T = moment4 F.c F.u F.B P T := by
  have e : (∑ i, ∑ j, F.B i j*F.u i*F.u j) = ∑ i, F.u i*F.v i := by
    simp only [v,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have g₀ (i : ι) : (∑ l, F.B i l*F.B i l) = F.R i := F.gdiag i
  have h : (∑ i, ∑ j, F.u i*F.B i j*(F.R j + F.g i j)) = F.graph 6 + F.graph 11 := by
    simp only [mul_add,sum_add_distrib,mul_assoc]
    rw [F.vR]
    simp only [graph,mul_assoc]
  unfold numerator moment4
  dsimp only
  rw [e]
  simp only [g₀]
  rw [← h]
  simp only [graph,g,v,R,S,U]
  ring

variable [DecidableEq ι]
theorem raw_graph {k : ℕ} (hk : 4 ≤ k) (hn : 8 ≤ Fintype.card ι) :
    let P := pc (Fintype.card ι) k
    let T := qc (Fintype.card ι) k
    let Y := score 0 F.c F.u F.B
    (∑ W ∈ univ.powersetCard k, Y W ^ 2)^2 = denominator F.graph P ∧
    (∑ W ∈ univ.powersetCard k, Y W ^ 4) = numerator F.graph P T := by
  dsimp only
  obtain ⟨h,g⟩ := raw_moments 0 F.c hk hn F.zero F.hollow F.center
  rw [F.den_eq,F.num_eq,h,g]
  exact ⟨rfl,rfl⟩

end Field
end MarkTrace
end

namespace SliceGate
open Finset

lemma two_by_two {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : d^2 ≤ 4*a*b) (x y : ℝ) : 0 ≤ a*x^2 + d*x*y + b*y^2 := by
  rcases ha.eq_or_lt with h|h
  · subst a
    have he : d = 0 := by nlinarith
    rw [he]
    simpa using mul_nonneg hb (sq_nonneg y)
  · apply nonneg_of_mul_nonneg_right _ (show 0 < 4*a by positivity)
    nlinarith only [sq_nonneg (2*a*x + d*y), mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg y)]

lemma row_cauchy {ι : Type*} [DecidableEq ι] {I : Finset ι} {i : ι}
    (hi : i ∈ I) (u v : ι → ℝ) (hu : ∑ j ∈ I, u j = 0)
    (hv : ∑ j ∈ I, v j = 0) (hzero : v i = 0)
    {τ d η : ℝ} (hnorm : ∑ j ∈ I, u j ^ 2 = τ^2)
    (hd : ((I.erase i).card : ℝ) * d = 1) (he : η = 1 + d) :
    0 ≤ τ^2 - η*(u i)^2 ∧
    (∑ j ∈ I, u j * v j)^2 ≤ (∑ j ∈ I, v j ^ 2) * (τ^2 - η*(u i)^2) := by
  have hsu : ∑ j ∈ I.erase i, u j = -(u i) := by
    linarith [sum_erase_add _ u hi]
  have hsv : ∑ j ∈ I.erase i, v j = 0 := by
    linarith [sum_erase_add _ v hi]
  let w := fun j => u j + d * u i
  have hsw : ∑ j ∈ I.erase i, w j ^ 2 = τ^2 - η*(u i)^2 := by
    simp only [w, add_sq, sum_add_distrib, ← sum_mul, ← mul_sum, hsu, sum_const, nsmul_eq_mul]
    rw [he]
    nlinarith only [congrArg (fun z => z*d*(u i)^2) hd, hnorm,
      sum_erase_add _ (fun j => u j^2) hi]
  have hswv : ∑ j ∈ I.erase i, v j * w j = ∑ j ∈ I, u j * v j := by
    simp only [w, mul_add, sum_add_distrib, ← sum_mul, hsv, zero_mul, add_zero,
      mul_comm (v _) (u _)]
    simpa [hzero] using sum_erase_add _ (fun j => u j * v j) hi
  have hs2 : ∑ j ∈ I.erase i, v j^2 = ∑ j ∈ I, v j^2 := by
    have hz := sum_erase_add I (fun j => v j ^ 2) hi
    change (∑ j ∈ I.erase i, v j ^ 2) + (v i)^2 = _ at hz
    rw [hzero, zero_pow (by decide : 2 ≠ 0), add_zero] at hz
    exact hz
  rw [← hsw, ← hswv, ← hs2]
  exact ⟨sum_nonneg fun j _ => sq_nonneg (w j), sum_mul_sq_le_sq_mul_sq _ _ _⟩

end SliceGate

namespace SliceCubic
open Finset

noncomputable def rowR (η H b w U x F R : ℝ) : ℝ :=
  (R - 2*H*F + H^2*(U-η*x^2) + η*b^2) / w^2

noncomputable def rowJ (η H b w U x F : ℝ) : ℝ :=
  (F - H*(U-η*x^2) + η*b*x) / w

/-- Completing the row by one scalar coordinate restores a common norm.
Here H is the displacement of the two profile slopes from their midpoint. -/
theorem lifted {η U x F R : ℝ} (hη : 0 ≤ η)
    (hR : 0 ≤ R) (hV : 0 ≤ U-η*x^2) (hF : F^2 ≤ R*(U-η*x^2))
    (H b w : ℝ) :
    0 ≤ rowR η H b w U x F R ∧ (rowJ η H b w U x F)^2 ≤ U * rowR η H b w U x F R := by
  have hq : (-2*F)^2 ≤ 4*R*(U-η*x^2) := by linarith
  constructor
  · unfold rowR
    apply div_nonneg _ (sq_nonneg _)
    linarith only [SliceGate.two_by_two hR hV hq 1 H, mul_nonneg hη (sq_nonneg b)]
  · unfold rowJ rowR
    rw [div_pow, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    linarith only [hF, mul_nonneg hη (SliceGate.two_by_two hR hV hq x (H*x+b))]

variable {ι : Type*}

theorem physical {I : Finset ι} [DecidableEq ι] {i : ι}
    (hi : i ∈ I) (u B : ι → ℝ) (hu : ∑ j ∈ I, u j = 0)
    (hv : ∑ j ∈ I, B j = 0) (hzero : B i = 0)
    {r η : ℝ} (hnorm : ∑ j ∈ I, u j ^ 2 = r^2) (hη : 0 ≤ η)
    (hd : ((I.erase i).card : ℝ) * (η-1) = 1)
    (H b w : ℝ) :
    let F := ∑ j ∈ I, u j * B j
    let R := ∑ j ∈ I, B j^2
    0 ≤ rowR η H b w (r^2) (u i) F R ∧
      (rowJ η H b w (r^2) (u i) F)^2 ≤ r^2 * rowR η H b w (r^2) (u i) F R := by
  obtain ⟨hV,hF⟩ := SliceGate.row_cauchy hi u B hu hv hzero hnorm hd
    (show η = 1+(η-1) by ring)
  exact lifted hη (sum_nonneg fun _ _ => sq_nonneg _) hV hF H b w

end SliceCubic

namespace SliceCubic
open Finset

/-- The row parameters of one trial size, with their scalar Cauchy bound. -/
structure Trial (ι : Type*) where
  a : ι → ℝ
  j : ι → ℝ
  r : ℝ
  z : ℝ
  ha : ∀ i, 0 ≤ a i
  hr : 0 ≤ r
  hz : 0 ≤ z
  hj : ∀ i, (j i)^2 ≤ r^2 * (a i)^2

variable {ι : Type*}

variable {ι : Type*}

lemma lower_aux {r z n s m : ℝ} (hr : 0 ≤ r) (hz : 0 ≤ z)
    (hs : 2*s ≤ n) (hm : m ≤ s) :
    0 ≤ (n-2*m)*r*z^3/2 + (2*s-n)*r^2*(3*z^2-r^2)/4 := by
  have h1 : 0 ≤ (n-2*s)*r*(r-z)^2*(r+2*z) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) hr) (sq_nonneg _))
      (by positivity)
  have h2 : 0 ≤ (s-m)*r*z^3 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hm) hr) (by positivity)
  linarith only [h1,h2]

lemma upper_aux {r z n s m : ℝ} (hr : 0 ≤ r) (hz : 0 ≤ z)
    (hs : 2*s ≤ n) (hm : s ≤ m) :
    0 ≤ (2*m-n)*r*z^3/2 + (n-2*s)*z^2*(z^2+r^2)/4 := by
  have h1 : 0 ≤ (n-2*s)*z^2*(r-z)^2 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg _)) (sq_nonneg _)
  have h2 : 0 ≤ (m-s)*r*z^3 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hm) hr) (by positivity)
  linarith only [h1,h2]

def Calibration.correct (P : Calibration) (r z j L c x F : ℝ) : Prop :=
  P.p*j = F+P.m*c*x+P.v*(x^2-L^2/2) ∧
  P.p*r^2 = P.k*L^2 ∧ P.h*L*|c| ≤ P.p*r*z

theorem Calibration.split {P Q : Calibration} (hpq : P.compatible Q)
    {r z j r' z' j' L c x F : ℝ} (hx : |x| ≤ L)
    (hP : P.correct r z j L c x F) (hQ : Q.correct r' z' j' L c x F) :
    j ≤ r*(r/24+z/64) ∨ -j' ≤ r'*(r'/24+z'/64) := by
  obtain ⟨ha,hb⟩ := hpq
  obtain ⟨hp,hk,hh⟩ := hP
  obtain ⟨hp',hk',hh'⟩ := hQ
  have ha' : (P.m-Q.m)*c*x ≤ (P.h+Q.h)*L*|c|/64 := by
    have hl := (abs_nonneg x).trans hx
    calc
      _ ≤ |(P.m-Q.m)*c*x| := le_abs_self _
      _ = |P.m-Q.m| * |c| * |x| := by simp only [abs_mul]
      _ ≤ |P.m-Q.m| * |c| * L := mul_le_mul_of_nonneg_left hx (by positivity)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg hl (abs_nonneg c))]
  have hb' : (P.v-Q.v)*(x^2-L^2/2) ≤ (P.k+Q.k)*L^2/24 := by
    have hxx : |x^2-L^2/2| ≤ L^2/2 := by
      have hl := pow_le_pow_left₀ (abs_nonneg x) hx 2
      rw [sq_abs] at hl
      exact abs_le.mpr ⟨by linarith [sq_nonneg x],by linarith⟩
    calc
      _ ≤ |(P.v-Q.v)*(x^2-L^2/2)| := le_abs_self _
      _ = |P.v-Q.v| * |x^2-L^2/2| := abs_mul _ _
      _ ≤ |P.v-Q.v| * (L^2/2) := mul_le_mul_of_nonneg_left hxx (abs_nonneg _)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg L)]
  by_contra! he
  linarith only [mul_lt_mul_of_pos_left he.1 P.hp, mul_lt_mul_of_pos_left he.2 Q.hp,
    ha',hb',hp,hk,hh,hp',hk',hh']

end SliceCubic

namespace SliceCubic
open Finset
noncomputable section

def Spec.A (D : Spec) (b U x F R : ℝ) : ℝ :=
  rowR D.η D.H (D.h*(b/D.c)+D.t*(x/D.ρ)/2) D.w (U/D.ρ^2) (x/D.ρ) (F/D.ρ) R

def Spec.J (D : Spec) (b U x F : ℝ) : ℝ :=
  rowJ D.η D.H (D.h*(b/D.c)+D.t*(x/D.ρ)/2) D.w (U/D.ρ^2) (x/D.ρ) (F/D.ρ)

theorem Spec.correct (D : Spec) {b L z : ℝ} (hL : 0 ≤ L) (hz : D.L*|b| ≤ z)
    (x F : ℝ) : D.data.correct (L/D.ρ) z (D.J b (L^2) x F) L b x F := by
  have hw := D.hw
  have hr := D.hρ
  have hc := D.hc
  obtain ⟨hη,hh⟩ := And.intro D.hη D.hH
  unfold Calibration.correct data J rowJ
  dsimp only
  refine ⟨?_,?_,?_⟩
  · field_simp
    linarith only [congrArg (fun y => y*D.c*x^2) hh]
  · field_simp
  · calc
      _ = D.w*L*(D.L*|b|) := by ring
      _ ≤ D.w*L*z := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = _ := by field_simp

variable {n : ℕ}

def energy (x : Fin n → ℝ) : ℝ := ∑ j, (x j)^2
def field (x : Fin n → ℝ) (B : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, x j * B i j

theorem Spec.feasible (D : Spec)
    (hd : ((n:ℝ)-1)*(D.η-1) = 1) (hn : 2 ≤ n)
    (b : ℝ) (x : Fin n → ℝ) (B : Fin n → Fin n → ℝ)
    (hx : ∑ j, x j = 0) (hB : ∀ i, ∑ j, B i j = 0) (hzero : ∀ i, B i i = 0)
    (i : Fin n) :
    0 ≤ D.A b (energy x) (x i) (field x B i) (energy (B i)) ∧
      (D.J b (energy x) (x i) (field x B i))^2 ≤
      energy x/D.ρ^2 * D.A b (energy x) (x i) (field x B i) (energy (B i)) := by
  let u := fun j => x j / D.ρ
  have hu : ∑ j, u j = 0 := by unfold u; rw [← sum_div,hx,zero_div]
  have hn' : 0 ≤ energy x / D.ρ^2 := by
    exact div_nonneg (sum_nonneg fun j _ => sq_nonneg _) (sq_nonneg _)
  have he : ∑ j, (u j)^2 = Real.sqrt (energy x / D.ρ^2) ^ 2 := by
    rw [Real.sq_sqrt hn']
    simp only [u,div_pow,← sum_div,energy]
  have hcard : (((univ : Finset (Fin n)).erase i).card:ℝ)*(D.η-1) = 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_one]
    exact hd
  have hF : ∑ j, u j * B i j = field x B i / D.ρ := by
    simp only [u,div_mul_eq_mul_div,← sum_div,field]
  have h := physical (mem_univ i) u (B i) hu (hB i) (hzero i) he D.hη hcard
    D.H (D.h*(b/D.c)+D.t*(x i/D.ρ)/2) D.w
  simp only [Real.sq_sqrt hn',hF] at h
  exact h

end
end SliceCubic

/-!
Sharper two-sided rounding near the intermediate densities in McKay's problem.
Here a measures the lifted row, r the common vector length, and z the
normalization. The mixed penalty keeps the first-order profile contact.
-/
namespace MidCubic

noncomputable def base (a r z : ℝ) : ℝ :=
  9*(a^2-z^2)^2/16 + 3*(r^2-z^2)^2/32 - (a^2-z^2)*(r^2-z^2)/4

noncomputable def loss (a r z j : ℝ) : ℝ :=
  base a r z + 2*(r^2*a^2-j^2) + j*(a^2-3*z^2)/4

set_option maxHeartbeats 1200000 in
private lemma endpoint (a r z : ℝ) (ha : 0 ≤ a) (hz : 0 ≤ z) :
    r*z^3/2 ≤ loss a r z (-(r*a)) := by
  unfold loss base
  rcases le_total a z with h|h
  · have hp : 0 ≤ -(a^2)/6 + 7*a*z/8 + z^2/16 := by
      nlinarith only [mul_le_mul_of_nonneg_left h ha,mul_nonneg ha hz,sq_nonneg z]
    nlinarith only [sq_nonneg ((a-z)*(2*r-a-2*z)),
      sq_nonneg (3*(r^2-z^2)-8*a*(a-z)), mul_nonneg (sq_nonneg (a-z)) hp]
  · have hp : 0 ≤ a^2/16 + 3*a*z/8 - 5*z^2/48 := by
      nlinarith only [mul_le_mul_of_nonneg_right h hz,sq_nonneg a,sq_nonneg z]
    nlinarith only [sq_nonneg ((a-z)*(r-a-2*z)),
      sq_nonneg (3*(r^2-z^2)-2*(3*a+z)*(a-z)),mul_nonneg (sq_nonneg (a-z)) hp]

set_option maxHeartbeats 800000 in
theorem negative (a r z j : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) (hz : 0 ≤ z)
    (hj : j^2 ≤ r^2*a^2) : -(r*z^3/2) ≤ loss a r z j := by
  have h : -(r*a) ≤ j ∧ j ≤ r*a := by
    constructor <;> nlinarith only [hj,mul_nonneg hr ha]
  rcases le_total (a^2) (3*z^2) with h0|h0
  · have hb : 0 ≤ base a r z := by
      unfold base
      nlinarith only [sq_nonneg (3*(r^2-z^2)-4*(a^2-z^2)),sq_nonneg (a^2-z^2)]
    unfold loss
    have hs : 0 ≤ (a-z)^2*r*(a+2*z) := by positivity
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h0),hs,hj,hb]
  · have hh := endpoint a r z ha hz
    unfold loss at *
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h0),hj,hh,
      mul_nonneg hr (show 0 ≤ z^3 by positivity)]

private noncomputable def moat (r z : ℝ) : ℝ :=
  13*r^4/144 - r^3*z/384 + 63*r^2*z^2/2048 - 131*r*z^3/256 + 13*z^4/32

private lemma moat_nn (r z : ℝ) (hr : 0 ≤ r) (hz : 0 ≤ z) : 0 ≤ moat r z := by
  unfold moat
  have h : 0 ≤ (r-z)^2*(13*r^2/144+205*r*z/1152) := by positivity
  nlinarith only [h,sq_nonneg (85*r*z-99*z^2),sq_nonneg (r*z),sq_nonneg (z^2)]

set_option maxHeartbeats 1200000 in
private lemma moat_low (r z : ℝ) (hr : 0 ≤ r) (hz : 0 ≤ z)
    (h : 2*r^2 ≤ z^2) : 49*(2*r^2-z^2)^2/144 ≤ moat r z := by
  unfold moat
  rcases le_total (4*r) z with h1|h1
  · have hy := sub_nonneg.mpr h1
    nlinarith only [sq_nonneg ((z-4*r)^2),sq_nonneg ((4*r)*(z-4*r)),sq_nonneg (r^2),
      show 0 ≤ r*(z-4*r)^3 by positivity, show 0 ≤ r^3*(z-4*r) by positivity]
  · have h2 : 4*r ≤ 3*z := by nlinarith only [h,hz]
    have hx := sub_nonneg.mpr h1
    have hy := sub_nonneg.mpr h2
    nlinarith only [sq_nonneg ((3*z-4*r)^2),sq_nonneg ((4*r-z)*(3*z-4*r)),
      sq_nonneg ((4*r-z)^2),show 0 ≤ (4*r-z)*(3*z-4*r)^3 by positivity,
      show 0 ≤ (4*r-z)^3*(3*z-4*r) by positivity]

set_option maxHeartbeats 1400000 in
private lemma nonnegative_side (a r z j : ℝ) (hr : 0 ≤ r) (hz : 0 ≤ z)
    (h : 0 ≤ j) (hc : j ≤ r*(r/24+z/64)) :
    r*z^3/2 ≤ loss a r z j := by
  have hx : j^2 ≤ (r*(r/24+z/64))^2 := pow_le_pow_left₀ h hc 2
  have hb : 0 ≤ 9*a^4/16 + 7*(2*r^2-z^2)*a^2/8 + moat r z := by
    rcases le_total (2*r^2) (z^2) with h1|h1
    · nlinarith only [moat_low r z hr hz h1,sq_nonneg (9*a^2+7*(2*r^2-z^2))]
    · nlinarith only [moat_nn r z hr hz,mul_le_mul_of_nonneg_right h1 (sq_nonneg a),
        sq_nonneg (a^2)]
  unfold moat at hb
  unfold loss base
  nlinarith only [hb,hx,mul_nonneg h (sq_nonneg a),mul_le_mul_of_nonneg_right hc (sq_nonneg z)]

theorem wide (a r z j : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) (hz : 0 ≤ z)
    (hj : j^2 ≤ r^2*a^2) (hc : j ≤ r*(r/24+z/64)) :
    r*z^3/2 ≤ loss a r z j := by
  rcases le_total 0 j with h|h
  · exact nonnegative_side a r z j hr hz h hc
  have h1 : -(r*a) ≤ j := by nlinarith only [hj, mul_nonneg hr ha]
  have he := endpoint a r z ha hz
  have he0 := nonnegative_side a r z 0 hr hz le_rfl (by positivity)
  rcases lt_or_eq_of_le (mul_nonneg hr ha) with h0|h0
  · apply le_of_mul_le_mul_left _ h0
    have h2 := mul_le_mul_of_nonneg_left he (neg_nonneg.mpr h)
    have h3 := mul_le_mul_of_nonneg_left he0 (sub_nonneg.mpr h1)
    have h4 : 0 ≤ (-j)*(r*a+j)*(r*a) :=
      mul_nonneg (mul_nonneg (neg_nonneg.mpr h) (by linarith)) h0.le
    unfold loss at *
    linarith only [h2,h3,h4]
  · have hj0 : j = 0 := by linarith
    exact hj0.symm ▸ he0

end MidCubic

/-!
A homogeneous signed cubic with quartic penalties.
The letter a is the norm of the lifted matrix row, r the common
norm of the centered vector, and z the normalization.
-/
namespace ThinCubic

noncomputable def loss (a r z j : ℝ) : ℝ :=
  (a^2-z^2)^2 + 3*(r^2*a^2-j^2) + (r^2-z^2)^2/40 + j*(a^2-3*z^2)/4

set_option maxHeartbeats 700000 in
private lemma floor_zero (r z : ℝ) (hr : 0 ≤ r) (hz : 0 ≤ z) :
    r^2*z^2/64 + 35*r*z^3/64 ≤ z^4 + (r^2-z^2)^2/40 := by
  have h1 : 0 ≤ 4*(r-2*z)^2*(r^2+4*r*z) := by positivity
  have h2 := sq_nonneg (74*(r-2*z)*z-21*z^2)
  nlinarith only [h1,h2,sq_nonneg (z^2)]

noncomputable def cut (r z : ℝ) : ℝ := if 4*r ≤ z then r*z/32 else r*z/16

set_option maxHeartbeats 1200000 in
private lemma floor_all (a r z : ℝ) (hr : 0 ≤ r) (hz : 0 ≤ z) :
    3 * (cut r z)^2 + 3*(cut r z)*z^2/4 + r*z^3/2 ≤
    (a^2-z^2)^2 + 3*r^2*a^2 + (r^2-z^2)^2/40 := by
  have hp : 0 ≤ r*z^3 := by positivity
  have ht := sq_nonneg (2*a^2-2*z^2+3*r^2)
  unfold cut
  split_ifs with h
  · have h1 : 16*r^2 ≤ z^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ z+4*r by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg r), ht, hp,
      sq_nonneg (105*r*z-10*z^2),sq_nonneg (r*z)]
  · by_cases h1 : 2*z^2 ≤ 3*r^2
    · nlinarith only [floor_zero r z hr hz, mul_le_mul_of_nonneg_right h1 (sq_nonneg a),
        hp, sq_nonneg (r*z), sq_nonneg (a^2)]
    rcases le_total (2*r) z with h2|h2
    · have h3 : 4*r^2 ≤ z^2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ z+2*r by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right h3 (sq_nonneg r), ht,
        mul_le_mul_of_nonneg_right (le_of_not_ge h) (show 0 ≤ r*z^2 by positivity),
        sq_nonneg (r*z),sq_nonneg (z^2)]
    · nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge h1) (sq_nonneg r), ht,
        mul_le_mul_of_nonneg_right h2 (show 0 ≤ r*z^2 by positivity),
        sq_nonneg (r*z),sq_nonneg (z^2)]

set_option maxHeartbeats 800000 in
private lemma endpoint (a r z : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) (hz : 0 ≤ z) :
    r*z^3/2 ≤ loss a r z (-(r*a)) := by
  unfold loss
  suffices (a-z)^2 * (r*(a+2*z)/4 - (a+z)^2) ≤ (r^2-z^2)^2/40 by
    linarith only [this]
  rcases le_total a z with h|h
  · have h1 : r*(a+2*z)/4 - (a+z)^2 ≤ (a+2*z)*(r-2*z)/4 := by
      nlinarith only [sq_nonneg a,mul_nonneg ha hz]
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (a-z))
    by_cases h0 : r ≤ 2*z
    · have hh : r*(a+2*z)/4 - (a+z)^2 ≤ 0 := by
        nlinarith only [h1, mul_nonneg (show 0 ≤ a+2*z by positivity) (sub_nonneg.mpr h0)]
      exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hh).trans (by positivity)
    have h3 : (a-z)^2*(a+2*z) ≤ 2*z^3 := by
      nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha h 2) ha,
        mul_nonneg ha (sq_nonneg z)]
    nlinarith only [h2,mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr (le_of_not_ge h0)),
      floor_zero r z hr hz, sq_nonneg (r*z), mul_nonneg hr (show 0 ≤ z^3 by positivity)]
  · have h1 : r*(a+2*z)/4 - (a+z)^2 ≤ 9*(r^2-z^2)/128-(a-z)^2/2 := by
      nlinarith only [sq_nonneg (8*(a+z)-3*r), mul_le_mul_of_nonneg_left h hr,
        mul_le_mul_of_nonneg_right h hz, sq_nonneg z]
    nlinarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg (a-z)),
      sq_nonneg (128*(a-z)^2-9*(r^2-z^2)), sq_nonneg (r^2-z^2)]

theorem negative (a r z j : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) (hz : 0 ≤ z)
    (hj : j^2 ≤ r^2*a^2) : -(r*z^3/2) ≤ loss a r z j := by
  have h : -(r*a) ≤ j ∧ j ≤ r*a := by
    constructor <;> nlinarith only [hj,mul_nonneg hr ha]
  have hi : 0 ≤ 3*(r^2*a^2-j^2) := by linarith
  rcases le_total (a^2) (3*z^2) with h0|h0
  · unfold loss
    have hs : 0 ≤ (a-z)^2*r*(a+2*z) := by positivity
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h0), hs, hi,
      sq_nonneg (a^2-z^2),sq_nonneg (r^2-z^2)]
  · have hh := endpoint a r z ha hr hz
    unfold loss at *
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h0), hi, hh,
      mul_nonneg hr (show 0 ≤ z^3 by positivity)]

theorem positive (a r z j : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) (hz : 0 ≤ z)
    (hj : j^2 ≤ r^2*a^2) (hc : j ≤ cut r z) : r*z^3/2 ≤ loss a r z j := by
  rcases le_total 0 j with h|h
  · have hq : j^2 ≤ (cut r z)^2 := pow_le_pow_left₀ h hc 2
    unfold loss
    nlinarith only [floor_all a r z hr hz, hq, mul_nonneg h (sq_nonneg a),
      mul_le_mul_of_nonneg_right hc (sq_nonneg z)]
  have h1 : -(r*a) ≤ j := by nlinarith only [hj, mul_nonneg hr ha]
  have he := endpoint a r z ha hr hz
  have he0 : r*z^3/2 ≤ loss a r z 0 := by
    unfold loss
    have hc0 : 0 ≤ cut r z := by unfold cut; split_ifs <;> positivity
    nlinarith only [floor_all a r z hr hz,sq_nonneg (cut r z), mul_nonneg hc0 (sq_nonneg z),
      mul_nonneg hr (show 0 ≤ z^3 by positivity)]
  rcases lt_or_eq_of_le (mul_nonneg hr ha) with h0|h0
  · apply le_of_mul_le_mul_left _ h0
    have h2 := mul_le_mul_of_nonneg_left he (neg_nonneg.mpr h)
    have h3 := mul_le_mul_of_nonneg_left he0 (sub_nonneg.mpr h1)
    have h4 : 0 ≤ (-j)*(r*a+j)*(r*a) :=
      mul_nonneg (mul_nonneg (neg_nonneg.mpr h) (by linarith)) h0.le
    unfold loss at *
    linarith only [h2,h3,h4]
  · have hj0 : j = 0 := by linarith
    exact hj0.symm ▸ he0

private lemma middle (r z : ℝ) (hr : 0 ≤ r) (hz : 0 ≤ z) :
    r*z^3/2 + 2*z^2*(r/24+z/64)^2 + 3*r*(r/24+z/64)*z^2/4 ≤
      z^4 + (r^2-z^2)^2/40 := by
  have h : 0 ≤ (r-13*z/6)^2*(r^2+13*r*z/3) := by positivity
  nlinarith only [h, sq_nonneg (9000*(r-13*z/6)*z+47*z^2), sq_nonneg (z^2)]

set_option maxHeartbeats 1000000 in
theorem wide (a r z j : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) (hz : 0 ≤ z)
    (hj : j^2 ≤ r^2*a^2) (hc : j ≤ r*(r/24+z/64)) :
    r*z^3/2 ≤ loss a r z j := by
  by_cases hs : r ≤ z
  · apply positive a r z j ha hr hz hj
    unfold cut
    split_ifs with hp
    · nlinarith only [hc,mul_le_mul_of_nonneg_left hp hr,mul_nonneg hr hz]
    · nlinarith only [hc,mul_le_mul_of_nonneg_left hs hr,mul_nonneg hr hz]
  by_cases hn : j ≤ 0
  · exact positive a r z j ha hr hz hj (hn.trans (by unfold cut; split_ifs <;> positivity))
  have hp := lt_of_not_ge hs
  have ht : j^2 ≤ (r*(r/24+z/64))^2 := pow_le_pow_left₀ (le_of_not_ge hn) hc 2
  have hD : 0 ≤ 3*r^2-2*z^2 := by nlinarith
  have hb : 2*z^2*a^2 ≤ 3*(r^2*a^2-j^2)+2*z^2*(r/24+z/64)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < r^2 by exact sq_pos_of_pos (hz.trans_lt hp))
    nlinarith only [mul_le_mul_of_nonneg_left hj hD,
      mul_le_mul_of_nonneg_left ht (sq_nonneg z)]
  unfold loss
  nlinarith only [hb,middle r z hr hz, mul_le_mul_of_nonneg_right hc (sq_nonneg z),
    mul_nonneg (le_of_not_ge hn) (sq_nonneg a),sq_nonneg (a^2)]

end ThinCubic

/-! Signed costs at two real, rather than integer, class parameters.
Only the number of adverse rows must be an integer. Either cost may
use any validated scalar penalty independently of the other. -/
namespace SliceCubic
namespace Interior
open Finset
noncomputable section

structure Law where
  f : ℝ → ℝ → ℝ → ℝ → ℝ
  negative : ∀ a r z j, 0 ≤ a → 0 ≤ r → 0 ≤ z → j^2 ≤ r^2*a^2 → -(r*z^3/2) ≤ f a r z j
  wide : ∀ a r z j, 0 ≤ a → 0 ≤ r → 0 ≤ z → j^2 ≤ r^2*a^2 →
    j ≤ r*(r/24+z/64) → r*z^3/2 ≤ f a r z j

def thin : Law := ⟨ThinCubic.loss,ThinCubic.negative,ThinCubic.wide⟩
def mid : Law := ⟨MidCubic.loss,MidCubic.negative,MidCubic.wide⟩

variable {ι : Type*}

def lower (F : Law) (D : Trial ι) (I : Finset ι) (s : ℝ) : ℝ :=
  (∑ i ∈ I, F.f (D.a i) D.r D.z (D.j i)) +
    (2*s-I.card)*D.r^2*(3*D.z^2-D.r^2)/4

def upper (F : Law) (D : Trial ι) (I : Finset ι) (s : ℝ) : ℝ :=
  (∑ i ∈ I, F.f (D.a i) D.r D.z (-(D.j i))) +
    ((I.card:ℝ)-2*s)*D.z^2*(D.z^2+D.r^2)/4

private lemma sum_lower (I : Finset ι) (p : ι → Prop) [DecidablePred p]
    (f : ι → ℝ) (V W : ℝ) (h : ∀ i ∈ I, p i → V ≤ f i)
    (h' : ∀ i ∈ I, ¬ p i → W ≤ f i) :
    ((I.filter p).card:ℝ)*V + ((I.card:ℝ)-(I.filter p).card)*W ≤
      ∑ i ∈ I, f i := by
  have ht : ((I.filter (fun i => ¬ p i)).card:ℝ) = I.card - ((I.filter p).card:ℝ) := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact_mod_cast card_filter_add_card_filter_not p
  rw [← ht, ← sum_filter_add_sum_filter_not I p]
  simp_rw [← nsmul_eq_mul, ← sum_const]
  exact add_le_add (sum_le_sum fun i hi => h i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
    (sum_le_sum fun i hi => h' i (mem_filter.mp hi).1 (mem_filter.mp hi).2)

/-- For every possible integer count m either m ≤ a or b ≤ m.
We need no ordering between a and b. -/
theorem round (F G : Law) (D E : Trial ι) (I : Finset ι) (a b : ℝ)
    (ha : 2*a ≤ I.card) (hb : 2*b ≤ I.card)
    (hgap : ∀ m : ℕ, (m:ℝ) ≤ a ∨ b ≤ m)
    (hsplit : ∀ i ∈ I, D.j i ≤ D.r*(D.r/24+D.z/64) ∨
      -(E.j i) ≤ E.r*(E.r/24+E.z/64)) :
    0 ≤ lower F D I a ∨ 0 ≤ upper G E I b := by
  classical
  let p := fun i => D.r*D.z^3/2 > F.f (D.a i) D.r D.z (D.j i)
  rcases hgap (I.filter p).card with hm|hm
  · left
    have hsum := sum_lower I p (fun i => F.f (D.a i) D.r D.z (D.j i))
      (-(D.r*D.z^3/2)) (D.r*D.z^3/2)
      (fun i _ _ => F.negative _ _ _ _ (D.ha i) D.hr D.hz (D.hj i))
      (fun _ _ hi => le_of_not_gt hi)
    unfold lower
    linarith only [hsum, lower_aux D.hr D.hz ha hm]
  · right
    have hq (i : ι) : (-(E.j i))^2 ≤ E.r^2 * E.a i ^ 2 := by
      simpa using E.hj i
    have hpay : ∀ i ∈ I, p i → E.r*E.z^3/2 ≤ G.f (E.a i) E.r E.z (-(E.j i)) := by
      intro i hi hpi
      rcases hsplit i hi with hp|hp
      · exact ((F.wide _ _ _ _ (D.ha i) D.hr D.hz (D.hj i) hp).not_gt hpi).elim
      · exact G.wide _ _ _ _ (E.ha i) E.hr E.hz (hq i) hp
    have hsum := sum_lower I p (fun i => G.f (E.a i) E.r E.z (-(E.j i)))
      (E.r*E.z^3/2) (-(E.r*E.z^3/2)) hpay
      (fun i _ _ => G.negative _ _ _ _ (E.ha i) E.hr E.hz (hq i))
    unfold upper
    linarith only [hsum, upper_aux E.hr E.hz hb hm]

theorem bridge (s : ℕ) {a b : ℝ} (hl : (s:ℝ) ≤ a) (hr : b ≤ (s:ℝ)+1)
    (m : ℕ) : (m:ℝ) ≤ a ∨ b ≤ m := by
  by_cases h : m ≤ s
  · exact Or.inl ((Nat.cast_le.mpr h).trans hl)
  have hh : ((s+1:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.lt_of_not_ge h
  push_cast at hh
  exact Or.inr (hr.trans hh)

theorem calibrated {P Q : Calibration} (hpq : P.compatible Q)
    (F G : Law) (I : Finset ι) (s : ℕ) (a b : ℝ)
    (ha : 2*a ≤ I.card) (hb : 2*b ≤ I.card)
    (hl : (s:ℝ) ≤ a) (hr : b ≤ (s:ℝ)+1)
    (D E : Trial ι) (L c : ℝ) (x V : ι → ℝ)
    (hx : ∀ i ∈ I, |x i| ≤ L)
    (hP : ∀ i ∈ I, P.correct D.r D.z (D.j i) L c (x i) (V i))
    (hQ : ∀ i ∈ I, Q.correct E.r E.z (E.j i) L c (x i) (V i))
    {M t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (hleft : t*lower F D I a ≤ M) (hright : t'*upper G E I b ≤ M) :
    0 ≤ M := by
  rcases round F G D E I a b ha hb (bridge s hl hr)
    (fun i hi => Calibration.split hpq (hx i hi) (hP i hi) (hQ i hi)) with H|H
  · exact (mul_nonneg ht H).trans hleft
  · exact (mul_nonneg ht' H).trans hright

end
end Interior
end SliceCubic

/-! A reusable local-to-global linear map. Unshifted quadratic site
coordinates are used for every region, including direct sign tests. -/
noncomputable section
namespace MarkTrace
open Finset Cone
variable {ι : Type*} [Fintype ι]

namespace Term
variable (A B : Term)

def globalPart (F : Field ι) := A.a*F.c^2 + A.b*F.U + A.c*F.S
def eval (F : Field ι) (i : ι) := A.globalPart F + F.site A.x A.y A.z A.t i

lemma eval_add (F : Field ι) (i : ι) :
    (A.add B).eval F i = A.eval F i + B.eval F i := by
  dsimp only [eval,add,globalPart,Field.site]
  ring

lemma sum_sq (F : Field ι) :
    (∑ i, A.eval F i ^ 2) = A.square F.graph (n ι) := by
  let g := A.globalPart F
  let v := F.site A.x A.y A.z A.t
  have e (i) : A.eval F i ^ 2 = g^2 + v i * v i + 2*g*v i := by
    change (g + v i)^2 = _
    ring
  simp only [e,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  change n ι * g^2 + b1 v v + 2*g*d1 v = _
  unfold square
  rw [F.measure0,F.measure1]
  change n ι * g^2 + b1 v v + 2*g*d1 (F.site A.x A.y A.z A.t) = n ι * g^2 + b1 v v + _
  rw [F.site_sum]
  simp only [g,globalPart,Field.graph]
  ring

lemma sum_pair (F : Field ι) :
    (∑ i, A.eval F i * B.eval F i) = A.pair B F.graph (n ι) := by
  unfold pair
  rw [← (A.add B).sum_sq,← A.sum_sq,← B.sum_sq,← sum_sub_distrib,← sum_sub_distrib,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl ?_
  intro i _
  rw [eval_add]
  ring

end Term

def panel (P : List Piece) (F : Field ι) (i : ι) : ℝ :=
  (P.map fun p => p.scale * (p.X.eval F i * p.Y.eval F i)).sum

lemma sum_panel (P : List Piece) (F : Field ι) :
    (∑ i, panel P F i) = expand P F.graph (n ι) := by
  induction P with
  | nil => simp [panel,expand]
  | cons p P ih =>
    have e (i) : panel (p::P) F i = p.scale * (p.X.eval F i * p.Y.eval F i) + panel P F i := by
      simp [panel]
    simp only [e,sum_add_distrib,← mul_sum,Term.sum_pair,ih]
    simp [expand]

end MarkTrace
end

/-! The scalar tests depend linearly on the 23 graph slots. To compare
two tests on the full cone, compare them at the 23 coordinate vectors. -/
noncomputable section
namespace MarkTrace
open Finset

def Columnar (f : (ℕ → ℝ) → ℝ) : Prop :=
  ∀ G : ℕ → ℝ, f G = ∑ i ∈ range 23, G i * f (atom i)

namespace Columnar
variable {f g : (ℕ → ℝ) → ℝ}

lemma cell {i : ℕ} (hi : i < 23) : Columnar (fun G => G i) := by
  intro G
  simp [atom,hi]

lemma zero : Columnar (fun _ => 0) := by intro G; simp

lemma plus (hf : Columnar f) (hg : Columnar g) :
    Columnar (fun G => f G + g G) := by
  intro G
  dsimp only
  simp only [mul_add,sum_add_distrib,← hf G,← hg G]

lemma diff (hf : Columnar f) (hg : Columnar g) :
    Columnar (fun G => f G - g G) := by
  intro G
  dsimp only
  simp only [mul_sub,sum_sub_distrib,← hf G,← hg G]

lemma times (a : ℝ) (hf : Columnar f) : Columnar (fun G => a * f G) := by
  intro G
  dsimp only
  rw [hf G,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

lemma negative (hf : Columnar f) : Columnar (fun G => -(f G)) := by
  simpa using times (-1) hf

lemma rat (a : ℝ) (hf : Columnar f) : Columnar (fun G => f G / a) := by
  convert times a⁻¹ hf using 1
  ext G
  ring

lemma agree (hf : Columnar f) (hg : Columnar g)
    (h : ∀ i : ℕ, i < 23 → f (atom i) = g (atom i)) (G : ℕ → ℝ) : f G = g G := by
  rw [hf G,hg G]
  refine sum_congr rfl ?_
  intro i hi
  rw [h i (mem_range.mp hi)]

lemma den (P : ℕ → ℝ) : Columnar (fun G => denominator G P) := by
  unfold denominator
  (repeat' first | apply Columnar.plus | apply Columnar.diff | apply Columnar.negative | apply Columnar.times | apply Columnar.rat | exact Columnar.cell (by decide) )

lemma num (P T : ℕ → ℝ) : Columnar (fun G => numerator G P T) := by
  unfold numerator
  (repeat' first | apply Columnar.plus | apply Columnar.diff | apply Columnar.negative | apply Columnar.times | apply Columnar.rat | exact Columnar.cell (by decide) )

lemma sqTerm (A : Term) (N : ℝ) : Columnar (fun G => A.square G N) := by
  unfold Term.square Cone.m0 Cone.m1
  (repeat' first | apply Columnar.plus | apply Columnar.diff | apply Columnar.negative | apply Columnar.times | apply Columnar.rat | exact Columnar.cell (by decide) )

lemma pairTerm (A B : Term) (N : ℝ) : Columnar (fun G => A.pair B G N) :=
  rat _ (diff (diff (sqTerm _ _) (sqTerm _ _)) (sqTerm _ _))

lemma summed (P : List Piece) (N : ℝ) : Columnar (fun G => expand P G N) := by
  induction P with
  | nil => simp only [expand,List.map_nil,List.sum_nil]; exact zero
  | cons p P ih =>
    change Columnar (fun G => p.scale * p.X.pair p.Y G N + expand P G N)
    exact plus (times _ (pairTerm _ _ _)) ih

end Columnar
end MarkTrace
end

/-! A factorized marked certificate with 23 scalar equality checks.
The eight free types correspond to the irreducible symmetry channels. -/
noncomputable section
namespace MarkTrace
open Cone

namespace Ray

lemma nonneg {G N} (h : Positive G N) (q : Ray) : 0 ≤ q.value N G := by
  cases q with
  | scalar => exact h.zero _ _ _
  | line => exact h.one _ _ _ _
  | pair => exact h.pair _ _ _ _ _
  | minus => exact h.difference
  | triangle => exact h.triple _ _
  | hook => exact h.rooted _ _
  | quad => exact h.four
  | crossed => exact h.cyclic

lemma lin0 (a b c : ℝ) : Columnar (fun G => m0 G a b c) := by unfold m0; (repeat' first | apply Columnar.plus | apply Columnar.diff | apply Columnar.negative | apply Columnar.times | apply Columnar.rat | exact Columnar.cell (by decide) )
lemma lin1 (a b c d : ℝ) : Columnar (fun G => m1 G a b c d) := by unfold m1; (repeat' first | apply Columnar.plus | apply Columnar.diff | apply Columnar.negative | apply Columnar.times | apply Columnar.rat | exact Columnar.cell (by decide) )
lemma lin2 (a b c d e f : ℝ) : Columnar (fun G => m2 G a b c d e f) := by unfold m2; (repeat' first | apply Columnar.plus | apply Columnar.diff | apply Columnar.negative | apply Columnar.times | apply Columnar.rat | exact Columnar.cell (by decide) )
lemma lin3 (a b c d : ℝ) : Columnar (fun G => m3 G a b c d) := by unfold m3; (repeat' first | apply Columnar.plus | apply Columnar.diff | apply Columnar.negative | apply Columnar.times | apply Columnar.rat | exact Columnar.cell (by decide) )
lemma lin4 (a b : ℝ) : Columnar (fun G => m4 G a b) := by unfold m4; (repeat' first | apply Columnar.plus | apply Columnar.diff | apply Columnar.negative | apply Columnar.times | apply Columnar.rat | exact Columnar.cell (by decide) )

open Columnar in
lemma columns (N : ℝ) (q : Ray) : Columnar (fun G => q.value N G) := by
  cases q with
  | scalar => exact lin0 _ _ _
  | line => exact diff (times _ (lin1 _ _ _ _)) (lin0 _ _ _)
  | pair => exact plus (diff (times _ (lin2 _ _ _ _ _ _)) (times _ (lin1 _ _ _ _))) (lin0 _ _ _)
  | minus => exact times _ (diff (times _ (lin2 _ _ _ _ _ _)) (times _ (lin1 _ _ _ _)))
  | triangle => exact diff (plus (diff (times _ (lin3 _ _ _ _))
      (times _ (lin2 _ _ _ _ _ _))) (times _ (lin1 _ _ _ _))) (lin0 _ _ _)
  | hook => exact times _ (plus (diff (diff (times _ (lin3 _ _ _ _))
      (times _ (lin2 _ _ _ _ _ _))) (times _ (lin2 _ _ _ _ _ _))) (times _ (lin1 _ _ _ _)))
  | quad => exact plus (diff (plus (diff (times _ (lin4 _ _)) (times _ (lin3 _ _ _ _)))
      (times _ (lin2 _ _ _ _ _ _))) (times _ (lin1 _ _ _ _))) (lin0 _ _ _)
  | crossed => exact times _ (plus (diff (times _ (lin4 _ _)) (times _ (lin3 _ _ _ _)))
      (times _ (lin2 _ _ _ _ _ _)))

end Ray

lemma budget_cols (C : List Square) (N : ℝ) : Columnar (budget C N) := by
  induction C with
  | nil =>
    change Columnar (fun _ => 0)
    exact Columnar.zero
  | cons q C ih =>
    change Columnar (fun G => q.weight * q.ray.value N G + budget C N G)
    exact Columnar.plus (Columnar.times _ (q.ray.columns N)) ih

lemma budget_pos (C : List Square) {N : ℝ} {G : ℕ → ℝ} (h : Positive G N) :
    0 ≤ budget C N G := by
  induction C with
  | nil => simp [budget]
  | cons q C ih =>
    change 0 ≤ q.weight * q.ray.value N G + budget C N G
    exact add_nonneg (mul_nonneg q.hw (q.ray.nonneg h)) ih

lemma SignedBy.valid {N : ℝ} {target : (ℕ → ℝ) → ℝ}
    (h : SignedBy N target) (lin : Columnar target)
    {G : ℕ → ℝ} (hg : Positive G N) : 0 ≤ target G := by
  obtain ⟨C,hC⟩ := h
  rw [lin.agree (budget_cols C N) hC G]
  exact budget_pos C hg

end MarkTrace
end

/-! Express both signed rounding costs in the seven site coordinates.
The threshold itself is an unmarked square product. -/
noncomputable section
namespace MarkTrace
open Finset SliceCubic
variable {N : ℕ} {ι : Type*} [Fintype ι]

namespace Term
lemma eval_times (A : Term) (m : ℝ) (F : Field ι) (i : ι) :
    (A.times m).eval F i = m*A.eval F i := by
  unfold eval globalPart Field.site times
  dsimp only
  ring

lemma eval_sub (A B : Term) (F : Field ι) (i : ι) :
    (A.sub B).eval F i = A.eval F i - B.eval F i := by
  rw [sub,eval_add,eval_times]
  ring
end Term

namespace Device
variable (K : Device)
lemma eval_Z (F : Field ι) (i : ι) :
    K.Z.eval F i = K.Z.globalPart F := by
  simp [Term.eval,Z,Field.site]

lemma eval_U (F : Field ι) (i : ι) :
    K.U.eval F i = F.U/K.D.ρ^2 := by
  simp [Term.eval,U,Term.globalPart,Field.site,div_eq_mul_inv,mul_comm]

lemma eval_A (F : Field ι) (i : ι) :
    K.A.eval F i = K.D.A F.c F.U (F.u i) (F.v i) (F.R i) := by
  dsimp only [A,Term.eval,Term.globalPart,Field.site,Term.times,Spec.A,rowR]
  simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
  ring

lemma eval_J (F : Field ι) (i : ι) :
    K.J.eval F i = K.D.J F.c F.U (F.u i) (F.v i) := by
  dsimp only [J,Term.eval,Term.globalPart,Field.site,Term.times,Spec.J,rowJ]
  simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
  ring

lemma bound (F : Field ι) : K.D.L^2*F.c^2 ≤ K.Z.globalPart F := by
  have hu : 0 ≤ F.U := sum_nonneg fun _ _ => sq_nonneg _
  have hs : 0 ≤ F.S := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  change _ ≤ K.α*F.c^2 + K.β*F.U + K.γ*F.S
  exact le_trans (mul_le_mul_of_nonneg_right K.hα (sq_nonneg _))
    ((le_add_of_nonneg_right (mul_nonneg K.hβ hu)).trans
      (le_add_of_nonneg_right (mul_nonneg K.hγ hs)))

theorem instantiate (F : Field (Fin N)) (hd : ((N:ℝ)-1)*(K.D.η-1) = 1) (hn : 2 ≤ N) :
    ∃ T : Trial (Fin N),
      (∀ i, K.D.data.correct T.r T.z (T.j i) (Real.sqrt F.U) F.c (F.u i) (F.v i)) ∧
      (∀ i, K.A.eval F i = T.a i ^ 2) ∧
      (∀ i, K.U.eval F i = T.r ^ 2) ∧
      (∀ i, K.Z.eval F i = T.z ^ 2) ∧
      (∀ i, K.J.eval F i = T.j i) := by
  have hu : 0 ≤ F.U := sum_nonneg fun _ _ => sq_nonneg _
  have hZ := K.bound F
  have hz : 0 ≤ K.Z.globalPart F := le_trans (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hZ
  have hc : K.D.L*|F.c| ≤ Real.sqrt (K.Z.globalPart F) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [mul_pow,sq_abs,Real.sq_sqrt hz]
    exact hZ
  have h (i) : 0 ≤ K.A.eval F i ∧ (K.J.eval F i)^2 ≤ F.U/K.D.ρ^2 * K.A.eval F i := by
    rw [K.eval_A,K.eval_J]
    have f := K.D.feasible hd hn F.c F.u F.B F.zero F.center F.Bdiag i
    have e : field F.u F.B i = F.v i := by simp only [field,Field.v,mul_comm]
    rw [e] at f
    exact f
  have hs (i) : Real.sqrt (K.A.eval F i) ^ 2 = K.A.eval F i := Real.sq_sqrt (h i).1
  let T : Trial (Fin N) :=
    ⟨fun i => Real.sqrt (K.A.eval F i), K.J.eval F, Real.sqrt F.U/K.D.ρ,
      Real.sqrt (K.Z.globalPart F), fun _ => Real.sqrt_nonneg _,
      div_nonneg (Real.sqrt_nonneg _) K.D.hρ.le, Real.sqrt_nonneg _,
      fun i => by rw [div_pow,Real.sq_sqrt hu,hs i]; exact (h i).2⟩
  refine ⟨T,?_,fun i => (hs i).symm,?_,?_,fun i => rfl⟩
  · intro i
    have e := K.D.correct (Real.sqrt_nonneg F.U) hc (F.u i) (F.v i)
    rw [Real.sq_sqrt hu,← K.eval_J] at e
    exact e
  · intro i
    dsimp only [T]
    rw [div_pow,Real.sq_sqrt hu,K.eval_U]
  · intro i
    dsimp only [T]
    rw [Real.sq_sqrt hz,K.eval_Z]
end Device
end MarkTrace
end

noncomputable section
namespace MarkTrace
open Finset SliceCubic

namespace Tariff
def law (f : Tariff) : Interior.Law := if f.mixed then Interior.mid else Interior.thin

lemma formula (f : Tariff) (a r z j : ℝ) :
    f.law.f a r z j = f.A*(a^2-z^2)^2 + f.B*(r^2-z^2)^2 +
    f.C*(a^2-z^2)*(r^2-z^2) + f.D*(r^2*a^2-j^2) + j*(a^2-3*z^2)/4 := by
  rcases f with ⟨u⟩
  cases u
  · change ThinCubic.loss a r z j = _
    norm_num [A,B,C,D,ThinCubic.loss,MidCubic.loss,MidCubic.base]
    ring
  · change MidCubic.loss a r z j = _
    norm_num [A,B,C,D,ThinCubic.loss,MidCubic.loss,MidCubic.base]
    ring

variable (C : Tariff) (K : Device)

variable {N : ℕ} (F : Field (Fin N))

lemma site (e a r z j : ℝ) (i : Fin N)
    (hA : K.A.eval F i = a^2) (hU : K.U.eval F i = r^2)
    (hZ : K.Z.eval F i = z^2) (hJ : K.J.eval F i = j) (he : e^2 = 1) :
    panel (C.localTerms K e) F i = C.law.f a r z (e*j) := by
  simp only [panel,localTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Term.eval_sub,Term.eval_times,hA,hU,hZ,hJ,C.formula,mul_pow,he]
  ring

theorem realize (hd : ((N:ℝ)-1)*(K.D.η-1) = 1) (hn : 2 ≤ N) :
    ∃ T : Trial (Fin N),
      (∀ i, K.D.data.correct T.r T.z (T.j i) (Real.sqrt F.U) F.c (F.u i) (F.v i)) ∧
      (∀ s : ℝ, Interior.lower C.law T univ s = C.low K N s F.graph) ∧
      (∀ s : ℝ, Interior.upper C.law T univ s = C.high K N s F.graph) := by
  obtain ⟨T,hT,hA,hU,hZ,hJ⟩ := K.instantiate F hd hn
  have nn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have nN : (N:ℝ) = n (Fin N) := by simp [n]
  have st (e : ℝ) (he : e^2 = 1) (i) :
      panel (C.localTerms K e) F i = C.law.f (T.a i) T.r T.z (e*T.j i) :=
    C.site K F e _ _ _ _ i (hA i) (hU i) (hZ i) (hJ i) he
  refine ⟨T,hT,?_,?_⟩
  · intro s
    unfold Interior.lower low
    rw [nN,← sum_panel,← Term.sum_pair]
    simp only [st 1 (by norm_num),one_mul,Term.eval_sub,Term.eval_times,hU,hZ,
      sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,n]
    field_simp
  · intro s
    unfold Interior.upper high
    rw [nN,← sum_panel,← Term.sum_pair]
    simp only [st (-1) (by norm_num),neg_one_mul,Term.eval_add,hU,hZ,
      sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,n]
    field_simp

end Tariff
end MarkTrace
end

/-! A three-term recurrence for arbitrary powers of an intersection
quadratic. In particular fourth moments require only orders 0 through 8.
The sign of any candidate comparison is reduced to scalar arithmetic. -/
noncomputable section
namespace MarkTrace
open Finset

namespace Plain
variable {N : ℕ} (A : Finset (Fin N))

def basis (j m : ℕ) : ℝ := m.choose j

lemma triple (j m : ℕ) :
    basis j m * ((m:ℝ)-j) = basis (j+1) m * (j+1:ℝ) := by
  rcases le_or_gt j m with h|h
  · unfold basis
    rw [← Nat.cast_sub h, ← Nat.cast_add_one, ← Nat.cast_mul, ← Nat.cast_mul,
      Nat.choose_succ_right_eq]
  · simp [basis,Nat.choose_eq_zero_of_lt h,Nat.choose_eq_zero_of_lt (show m < j+1 by omega)]

lemma step (a b c : ℝ) (j m : ℕ) :
    basis j m * (a+b*m+c*m*(m-1)) =
      (a+b*j+c*j*(j-1))*basis j m +
      (j+1:ℝ)*(b+2*c*j)*basis (j+1) m +
      (j+1:ℝ)*(j+2:ℝ)*c*basis (j+2) m := by
  have h := triple (j+1) m
  rw [Nat.cast_add_one] at h
  linear_combination (b+c*((m:ℝ)+j-1)) * triple j m + c*(j+1)*h

lemma count_basis (k j : ℕ) (h : j ≤ k) :
    (∑ W ∈ univ.powersetCard k, basis j (W ∩ A).card) =
      (A.card.choose j : ℝ) * (N-j).choose (k-j) := by
  have e (W : Finset (Fin N)) :
      basis j (W ∩ A).card =
      ∑ S ∈ A.powersetCard j, (if S ⊆ W then (1:ℝ) else 0) := by
    have e : (A.powersetCard j).filter (fun S => S ⊆ W) = (W ∩ A).powersetCard j := by
      ext S
      simp only [mem_filter,mem_powersetCard,subset_inter_iff]
      tauto
    rw [← sum_filter,e,sum_const,card_powersetCard,nsmul_eq_mul,mul_one]
    rfl
  simp only [e]
  rw [sum_comm]
  have t (S : Finset (Fin N)) (hS : S ∈ A.powersetCard j) :
      (∑ W ∈ univ.powersetCard k, if S ⊆ W then (1:ℝ) else 0) =
      ((N-j).choose (k-j) : ℝ) := by
    have hs := (mem_powersetCard.mp hS).2
    rw [← sum_filter,sum_const,card_filter_powersetCard_subset S univ k (subset_univ _) (by omega),
      hs,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rw [sum_congr rfl t,sum_const,card_powersetCard,nsmul_eq_mul]

lemma average_basis (k j : ℕ) (hk : k ≤ N) :
    (∑ W ∈ univ.powersetCard k, basis j (W ∩ A).card) / (N.choose k : ℝ) =
      (A.card.choose j : ℝ) * k.choose j / (N.choose j : ℝ) := by
  rcases le_or_gt j k with h|h
  · rw [count_basis A k j h]
    have d : (N.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
    have d' : (N.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (h.trans hk)).ne'
    apply (div_eq_div_iff d d').mpr
    have z : (N.choose k:ℝ) * k.choose j = (N.choose j : ℝ)*(N-j).choose (k-j) := by
      exact_mod_cast Nat.choose_mul h
    linear_combination -(A.card.choose j:ℝ)*z
  · have t (W : Finset (Fin N)) (hW : W ∈ univ.powersetCard k) :
        basis j (W ∩ A).card = 0 := by
      have e : (W ∩ A).card ≤ W.card := card_le_card inter_subset_left
      have e' := (mem_powersetCard.mp hW).2
      simp [basis,Nat.choose_eq_zero_of_lt (show (W ∩ A).card < j by omega)]
    simp only [sum_eq_zero t,Nat.choose_eq_zero_of_lt h,Nat.cast_zero,mul_zero,zero_div]

lemma raw_moment (a b c : ℝ) (k r j : ℕ) (hk : k ≤ N) :
    let m := fun W : Finset (Fin N) => (W ∩ A).card
    (∑ W ∈ univ.powersetCard k, basis j (m W) *
      (a+b*(m W)+c*(m W)*((m W:ℝ)-1))^r) / (N.choose k : ℝ) =
      moment N k A.card a b c r j := by
  intro m
  induction r generalizing j with
  | zero =>
    simp only [pow_zero,mul_one,moment]
    exact average_basis A k j hk
  | succ r ih =>
    rw [moment,← ih,← ih,← ih,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,
      ← add_div,← add_div,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro W _
    rw [pow_succ']
    linear_combination (a+b*(m W)+c*(m W)*((m W:ℝ)-1))^r * step a b c j (m W)

end Plain
end MarkTrace
end

noncomputable section
namespace MarkTrace

lemma den_avg (N k : ℕ) (G : ℕ → ℝ) :
    denominator G (P N k) = denominator G (SliceMoments.pc N k) / (N.choose k : ℝ)^2 := by
  unfold denominator P
  ring

lemma num_avg (N k : ℕ) (G : ℕ → ℝ) :
    numerator G (P N k) (T N k) =
      numerator G (SliceMoments.pc N k) (SliceMoments.qc N k) / (N.choose k : ℝ) := by
  unfold numerator P T
  ring

end MarkTrace
end

noncomputable section
namespace MarkTrace
open Finset SliceGap SliceGap.Chambers OMA.S_mo_506044
variable {N k s : ℕ} {L : ℝ}

namespace Chart
def Under (D : Chart) (N k : ℕ) (L : ℝ) :=
  ∀ G : ℕ → ℝ, Cone.Positive G N →
    D.t * D.C.low D.K N D.a G ≤ axisGap N k L G

def Over (D : Chart) (N k : ℕ) (L : ℝ) :=
  ∀ G : ℕ → ℝ, Cone.Positive G N →
    D.t * D.C.high D.K N D.a G ≤ axisGap N k L G

def Meet (A B : Chart) (N k s : ℕ) (L : ℝ) :=
  A.Valid N ∧ B.Valid N ∧ A.K.D.data.compatible B.K.D.data ∧
  (s:ℝ) ≤ A.a ∧ B.a ≤ (s:ℝ)+1 ∧ A.Under N k L ∧ B.Over N k L

end Chart
end MarkTrace
end

noncomputable section
namespace MarkTrace
open Finset SliceGap SliceGap.Chambers
variable {N k s : ℕ} {L : ℝ}

namespace Chart

lemma axis (N k : ℕ) (L : ℝ) : Columnar (axisGap N k L) :=
  Columnar.diff (Columnar.times _ (Columnar.den _)) (Columnar.num _ _)

lemma left_cols (A : Chart) (N k : ℕ) (L : ℝ) : Columnar (A.left N k L) :=
  Columnar.diff (axis N k L) (Columnar.times _ (Columnar.plus
    (Columnar.summed _ _) (Columnar.rat _ (Columnar.times _ (Columnar.pairTerm _ _ _)))))

lemma right_cols (A : Chart) (N k : ℕ) (L : ℝ) : Columnar (A.right N k L) :=
  Columnar.diff (axis N k L) (Columnar.times _ (Columnar.plus
    (Columnar.summed _ _) (Columnar.rat _ (Columnar.times _ (Columnar.pairTerm _ _ _)))))

end Chart
end MarkTrace
end

noncomputable section
namespace MarkTrace
open Finset SliceGap SliceGap.Chambers
variable {N k s : ℕ} {L : ℝ}

namespace Plain
lemma shape_moment (A : Finset (Fin N)) (a b c : ℝ) (r : ℕ) (hk : k ≤ N) :
    avg (Fin N) k (fun W => testShape A a b c W ^ r) =
      moment N k A.card a b c r 0 := by
  change (∑ W ∈ samples (Fin N) k, testShape A a b c W ^ r) /
    ((samples (Fin N) k).card : ℝ) = _
  unfold samples
  rw [card_powersetCard,card_univ,Fintype.card_fin]
  simpa only [testShape,raw,basis,Nat.choose_zero_right,Nat.cast_one,one_mul] using
    raw_moment A a b c k r 0 hk

lemma Attains.witness (h : Attains N k s L) (hk : k ≤ N) : Witness N k L := by
  obtain ⟨hs,a,b,c,h₁,h₂,he,hq⟩ := h
  obtain ⟨A,_,e⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin N))) (n:=s) (by simpa using hs)
  refine ⟨A,a,b,c,h₁,by rw [e];exact h₂,?_,?_⟩
  · unfold energy
    rw [shape_moment A a b c 2 hk,e]
    exact he
  · unfold energy quartic
    rw [shape_moment A a b c 2 hk,shape_moment A a b c 4 hk,e]
    exact hq

end Plain

end MarkTrace
end

/-! A direct certified bound avoiding compactness, optimization over
inputs, derivatives, probability limits, and any search for weights. -/
noncomputable section
namespace MarkTrace
open Finset SliceGap SliceGap.Chambers OMA.S_mo_506044
variable {N k j l : ℕ} {L : ℝ}

def Guarantee (N k : ℕ) (L : ℝ) : Prop :=
  ∀ w : Weight N, quartic (avg (Fin N) k) (SliceGap.score w) ≤
    L * energy (avg (Fin N) k) (SliceGap.score w)^2

theorem Chart.Meet.harmonic {A B : Chart} (h : A.Meet B N k j L) (hn : 8 ≤ N)
    (F : Field (Fin N)) : 0 ≤ axisGap N k L F.graph := by
  obtain ⟨⟨ha,has,hap⟩,⟨hb,hbs,hbp⟩,hc,h₁,h₂,hl,hr⟩ := h
  obtain ⟨D,d,leg,_⟩ := A.C.realize A.K F ha (by omega)
  obtain ⟨E,e,_,reg⟩ := B.C.realize B.K F hb (by omega)
  have good : Cone.Positive F.graph N := by
    have p : 8 ≤ n (Fin N) := by unfold n; rw [Fintype.card_fin]; exact_mod_cast hn
    simpa only [n,Fintype.card_fin] using F.cone_positive p
  have hx (i : Fin N) (_ : i ∈ (univ : Finset (Fin N))) : |F.u i| ≤ Real.sqrt F.U := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    have hU : 0 ≤ F.U := sum_nonneg fun _ _ => sq_nonneg _
    rw [sq_abs,Real.sq_sqrt hU]
    exact single_le_sum (f:=fun j => F.u j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  apply SliceCubic.Interior.calibrated hc A.C.law B.C.law univ j A.a B.a
    (by simpa using has) (by simpa using hbs) h₁ h₂ D E _ F.c F.u F.v hx
    (fun i _ => d i) (fun i _ => e i) hap hbp
  · rw [leg]
    exact hl F.graph good
  · rw [reg]
    exact hr F.graph good

theorem Chart.Meet.guarantee {A B : Chart} (h : A.Meet B N k j L)
    (hk : 4 ≤ k) (hn : 8 ≤ N) : Guarantee N k L := by
  intro w
  have hn' : 8 ≤ Fintype.card (Fin N) := by simpa using hn
  obtain ⟨c,u,B,hu,hB,hb,hw⟩ := SliceMoments.lift_score w k (by omega)
  let F : Field (Fin N) := ⟨c,u,B,hu,hB,hb⟩
  have p (d : ℕ) :
      avg (Fin N) k (fun W => SliceGap.score w W ^ d) =
      (∑ W ∈ univ.powersetCard k, SliceMoments.score 0 F.c F.u F.B W ^ d) / (N.choose k : ℝ) := by
    change (∑ W ∈ samples (Fin N) k, SliceGap.score w W ^ d) /
      ((samples (Fin N) k).card : ℝ) = _
    unfold samples
    rw [card_powersetCard,card_univ,Fintype.card_fin]
    congr 1
    refine sum_congr rfl ?_
    intro W hW
    exact congrArg (fun x : ℝ => x^d) (hw W (mem_powersetCard.mp hW).2)
  obtain ⟨p₂,p₄⟩ := F.raw_graph hk hn'
  rw [Fintype.card_fin] at p₂ p₄
  have b := h.harmonic hn F
  rw [axisGap,den_avg,num_avg,sub_nonneg] at b
  unfold quartic energy
  rw [p 2,p 4,div_pow,p₂,p₄]
  exact b

theorem Guarantee.reflect (h : Guarantee N k L) (hk : 2 ≤ k) (e : N = k+l) :
    Guarantee N l L := by
  intro w
  obtain ⟨z,hz⟩ := reflect_weights hk w
  have q (d : ℕ) : avg (Fin N) k (fun W => SliceGap.score z W ^ d) =
      avg (Fin N) l (fun W => SliceGap.score w W ^ d) := by
    rw [← reflect_avg e]
    apply same_avg
    intro W hW
    rw [hz W hW]
  have r := h z
  unfold quartic energy at r
  rw [q 2,q 4] at r
  exact r

theorem Guarantee.achieve (h : Guarantee N k L) (hk : k ≤ N)
    {A : Finset (Fin N)} {α β U : ℝ} (hu : 0 < U)
    (he : 0 < U^2 * moment k 2 (twoClass A α β) / (samples (Fin N) k).card)
    (ht : L * (U^2 * moment k 2 (twoClass A α β) / (samples (Fin N) k).card) ^ 2 ≤
      U^4 * moment k 4 (twoClass A α β) / (samples (Fin N) k).card) :
    Conclusion N k := by
  let a : ℝ := (samples (Fin N) k).card
  have hp : 0 < a := sample_pos hk
  let z := twoClass A α β
  have m : 0 < moment k 2 z := by
    change 0 < U^2 * moment k 2 z / a at he
    exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right hp).mp he) (sq_nonneg _)
  refine ⟨A,α,β,m,?_,?_⟩
  · have lower : L / a ≤ moment k 4 z / (moment k 2 z)^2 := by
      change L * (U^2 * moment k 2 z / a)^2 ≤ U^4 * moment k 4 z / a at ht
      field_simp at ht ⊢
      nlinarith
    intro x
    refine le_trans ?_ (mul_le_mul_of_nonneg_right lower (sq_nonneg _))
    have hy : moment k 4 x / a ≤ L * (moment k 2 x / a)^2 := h x
    field_simp at hy ⊢
    exact hy
  · intro d hd
    exact (div_le_iff₀ (sq_pos_of_pos m)).mpr (hd z)

theorem Guarantee.both (h : Guarantee N k L) (hk : 2 ≤ k) (hl : k+2 ≤ N)
    (w : Witness N k L) : Conclusion N k ∧ Conclusion N (N-k) := by
  obtain ⟨A,a,b,d,h₁,h₂,e,t⟩ := w
  have en : N = k + (N-k) := by omega
  constructor
  · obtain ⟨U,α,β,hu,eq⟩ := shape_direct A hk h₁
    apply h.achieve (by omega) hu (A:=A) (α:=α) (β:=β)
    · rw [← shape_eq eq]; exact e
    · rw [← shape_eq eq,← shape_eq eq]; exact t
  · obtain ⟨U,α,β,hu,eq⟩ := shape_flip A (show 2 ≤ N-k by omega) h₂
    have q := reflected_shape_eq en eq
    apply (h.reflect hk en).achieve (by omega) hu (A:=Aᶜ) (α:=α) (β:=β)
    · rw [← q 2]; exact e
    · rw [← q 2,← q 4]; exact t

end MarkTrace
end

/-! Only two local costs and a single, independent lower bound are
needed. The actual attaining class size need not equal either formal
calibration size. -/
noncomputable section
namespace MarkTrace

open Finset SliceGap SliceGap.Chambers
variable {N k s : ℕ} {L a b : ℝ}

lemma monotone_gap {G : ℕ → ℝ} (h : Cone.Positive G N)
    (ha : a ≤ L) : axisGap N k a G ≤ axisGap N k L G := by
  have z := h.zero (P N k 0) (P N k 1) (2*P N k 2)
  have p : 0 ≤ denominator G (P N k) := by
    unfold denominator
    unfold Cone.m0 at z
    linarith only [z]
  unfold axisGap
  exact sub_le_sub (mul_le_mul_of_nonneg_right ha p) le_rfl

theorem scalar_signed (hk : 4 ≤ k) (hn : 2*k+2 ≤ N) (h : ScalarTest N k) :
    Conclusion N k ∧ Conclusion N (N-k) := by
  obtain ⟨r,s,L,a,b,A,B,hw,ha,hb,va,vb,hc,h₁,h₂,hl,hr⟩ := h
  have meet : A.Meet B N k s L := by
    refine ⟨va,vb,hc,h₁,h₂,?_,?_⟩
    · intro G p
      apply le_trans _ (monotone_gap p ha)
      exact sub_nonneg.mp (hl.valid (A.left_cols N k a) p)
    · intro G p
      apply le_trans _ (monotone_gap p hb)
      exact sub_nonneg.mp (hr.valid (B.right_cols N k b) p)
  exact (meet.guarantee hk (by omega)).both (by omega) (by omega) (hw.witness (by omega))

end MarkTrace

end

/-!
A four-dimensional diagonalization and exact assignment of the ray families.
No rank test or spectral oracle is assumed. The input coefficients may be
arbitrary real numbers.
-/
noncomputable section
namespace MarkTrace.Pivot

structure S2 where
  a : ℝ
  b : ℝ
  d : ℝ

structure S3 extends S2 where
  c : ℝ
  e : ℝ
  f : ℝ

structure S4 extends S3 where
  g : ℝ
  h : ℝ
  i : ℝ
  j : ℝ

def S2.red (X : S2) := X.d - X.b^2/X.a
def S3.red (X : S3) : S2 :=
  ⟨X.d-X.b^2/X.a,X.e-X.b*X.c/X.a,X.f-X.c^2/X.a⟩
def S4.red (X : S4) : S3 :=
  ⟨⟨X.d-X.b^2/X.a,X.e-X.b*X.c/X.a,X.f-X.c^2/X.a⟩,
   X.h-X.b*X.g/X.a,X.i-X.c*X.g/X.a,X.j-X.g^2/X.a⟩

def S2.good (X : S2) := 0 < X.a ∧ 0 < X.red
def S3.good (X : S3) := 0 < X.a ∧ X.red.good
def S4.good (X : S4) := 0 < X.a ∧ X.red.good

def S2.dot (X Y : S2) := X.a*Y.a + X.b*Y.b + X.d*Y.d
def S3.dot (X Y : S3) := X.toS2.dot Y.toS2 + X.c*Y.c + X.e*Y.e + X.f*Y.f
def S4.dot (X Y : S4) := X.toS3.dot Y.toS3 + X.g*Y.g + X.h*Y.h + X.i*Y.i + X.j*Y.j

def S2.eval (Y : S2) (x y : ℝ) := x^2*Y.a + x*y*Y.b + y^2*Y.d
def S3.eval (Y : S3) (x y z : ℝ) :=
  Y.toS2.eval x y + x*z*Y.c + y*z*Y.e + z^2*Y.f
def S4.eval (Y : S4) (x y z w : ℝ) :=
  Y.toS3.eval x y z + x*w*Y.g + y*w*Y.h + z*w*Y.i + w^2*Y.j

def S3.last (Y : S3) : S2 := ⟨Y.d,Y.e,Y.f⟩
def S4.last (Y : S4) : S3 := ⟨⟨Y.d,Y.e,Y.f⟩,Y.h,Y.i,Y.j⟩

lemma S2.first (X Y : S2) (ha : 0 < X.a) :
    X.dot Y = X.a*Y.eval 1 (X.b/X.a) + X.red*Y.eval 0 1 := by
  unfold dot eval red
  field_simp
  ring

lemma S3.first (X Y : S3) (ha : 0 < X.a) :
    X.dot Y = X.a*Y.eval 1 (X.b/X.a) (X.c/X.a) + X.red.dot Y.last := by
  unfold dot S2.dot eval S2.eval red last
  dsimp
  field_simp
  ring

lemma S4.first (X Y : S4) (ha : 0 < X.a) :
    X.dot Y = X.a*Y.eval 1 (X.b/X.a) (X.c/X.a) (X.g/X.a) + X.red.dot Y.last := by
  unfold dot S3.dot S2.dot eval S3.eval S2.eval red last
  dsimp
  field_simp
  ring

lemma S4.all (X Y : S4) (hx : X.good) :
    X.dot Y =
    X.a*Y.eval 1 (X.b/X.a) (X.c/X.a) (X.g/X.a) +
    (X.red.a*Y.eval 0 1 (X.red.b/X.red.a) (X.red.c/X.red.a) +
    (X.red.red.a*Y.eval 0 0 1 (X.red.red.b/X.red.red.a) +
    X.red.red.red*Y.eval 0 0 0 1)) := by
  rw [X.first _ hx.1,X.red.first _ hx.2.1,X.red.red.first _ hx.2.2.1]
  simp only [S4.eval,S3.eval,S2.eval,S4.last,S3.last,zero_pow (by decide : 2 ≠ 0),
    zero_mul,zero_add,add_zero,one_mul,one_pow]

/-- Marked null vectors. c undoing the scalar substitution is folded
into the first-coordinate factors before this point. -/
structure Marks where
  C : ℝ
  E : ℝ
  R : ℝ
  rt : ℝ
  m : ℝ
  a : ℝ
  g : ℝ
  u : ℝ
  V : ℝ

namespace Marks
variable (P : Marks)

def scalar (x y : ℝ) : Ray := .scalar (x/P.C^2) y (-(x+P.R*y)/P.E)
def line (x y z : ℝ) : Ray := .line (x/P.C) y (-(x+P.rt*y+P.m*z)/P.E) z
def pair (z y l b : ℝ) : Ray := .pair (-(P.R*y+2*P.a*z+P.g*l+P.u*b)/P.C) y z l b

def data2 (f : ℝ → ℝ → ℝ) : S2 :=
  ⟨f 1 0,f 1 1-f 1 0-f 0 1,f 0 1⟩

def data4 (f : ℝ → ℝ → ℝ → ℝ → ℝ) : S4 :=
  ⟨⟨data2 (fun x y => f x y 0 0),f 1 0 1 0-f 1 0 0 0-f 0 0 1 0,
     f 0 1 1 0-f 0 1 0 0-f 0 0 1 0,f 0 0 1 0⟩,
   f 1 0 0 1-f 1 0 0 0-f 0 0 0 1, f 0 1 0 1-f 0 1 0 0-f 0 0 0 1,
   f 0 0 1 1-f 0 0 1 0-f 0 0 0 1,f 0 0 0 1⟩

variable (N : ℝ) (G : ℕ → ℝ)
def lineM := data2 (fun x y => (P.line x y 0).value N G)
def hookM := data2 (fun x y => (Ray.hook x y).value N G)
def pairM := data4 (fun x y z w => (P.pair x y z w).value N G)

set_option maxHeartbeats 1600000 in
lemma line_basis (x y : ℝ) :
    (P.lineM N G).eval x y = (P.line x y 0).value N G := by
  simp only [S2.eval,lineM,data2,line,Ray.value,Cone.s1,Cone.m1,Cone.m0]
  ring

set_option maxHeartbeats 1600000 in
lemma hook_basis (x y : ℝ) :
    (hookM N G).eval x y = (Ray.hook x y).value N G := by
  simp only [S2.eval,hookM,data2,Ray.value,Cone.t3,Cone.m3,Cone.m2,Cone.m1]
  ring

set_option maxHeartbeats 3600000 in
lemma pair_basis (x y z w : ℝ) :
    (P.pairM N G).eval x y z w = (P.pair x y z w).value N G := by
  simp only [S4.eval,S3.eval,S2.eval,pairM,data4,data2,pair,
    Ray.value,Cone.s2,Cone.m2,Cone.m1,Cone.m0]
  ring

end Marks

/-- Coordinates of the 22 independent linear weights. The factor of a half
for each of the symmetric and antisymmetric pair channels is absorbed in
pair.a and minus respectively. The h-powers are attached when taking budgets. -/
structure Matrix where
  sx : ℝ
  sy : ℝ
  line : S2
  last : ℝ
  pair : S4
  minus : ℝ
  tri : ℝ
  hook : S2
  cross : ℝ

namespace Matrix
variable (W : Matrix)
structure Good : Prop where
  sx : 0 ≤ W.sx
  sy : 0 ≤ W.sy
  line : W.line.good
  last : 0 ≤ W.last
  pair : W.pair.good
  minus : 0 ≤ W.minus
  tri : 0 ≤ W.tri
  hook : W.hook.good
  cross : 0 ≤ W.cross

variable (P : Marks) (h N : ℝ)
def form (G : ℕ → ℝ) : ℝ :=
  W.sx*(P.scalar 1 0).value N G + W.sy*(P.scalar 0 1).value N G +
  h*(W.line.dot (P.lineM N G) + W.last*(P.line 0 0 1).value N G) +
  h^2*(W.pair.dot (P.pairM N G) + W.minus*Ray.minus.value N G) +
  h^3*(W.tri*(Ray.triangle (-P.V) 1).value N G + W.hook.dot (Marks.hookM N G)) +
  h^4*W.cross*Ray.crossed.value N G

def rays (hh : 0 ≤ h) (hw : W.Good) : List Square :=
  let A := W.line
  let X := W.pair
  let T := W.hook
  [⟨W.sx,P.scalar 1 0,hw.sx⟩,⟨W.sy,P.scalar 0 1,hw.sy⟩,
   ⟨h*A.a,P.line 1 (A.b/A.a) 0,mul_nonneg hh hw.line.1.le⟩,
   ⟨h*A.red,P.line 0 1 0,mul_nonneg hh hw.line.2.le⟩,
   ⟨h*W.last,P.line 0 0 1,mul_nonneg hh hw.last⟩,
   ⟨h^2*X.a,P.pair 1 (X.b/X.a) (X.c/X.a) (X.g/X.a),mul_nonneg (sq_nonneg _) hw.pair.1.le⟩,
   ⟨h^2*X.red.a,P.pair 0 1 (X.red.b/X.red.a) (X.red.c/X.red.a),
     mul_nonneg (sq_nonneg _) hw.pair.2.1.le⟩,
   ⟨h^2*X.red.red.a,P.pair 0 0 1 (X.red.red.b/X.red.red.a),
     mul_nonneg (sq_nonneg _) hw.pair.2.2.1.le⟩,
   ⟨h^2*X.red.red.red,P.pair 0 0 0 1,mul_nonneg (sq_nonneg _) hw.pair.2.2.2.le⟩,
   ⟨h^2*W.minus,.minus,mul_nonneg (sq_nonneg _) hw.minus⟩,
   ⟨h^3*W.tri,.triangle (-P.V) 1,mul_nonneg (pow_nonneg hh _) hw.tri⟩,
   ⟨h^3*T.a,.hook 1 (T.b/T.a),mul_nonneg (pow_nonneg hh _) hw.hook.1.le⟩,
   ⟨h^3*T.red,.hook 0 1,mul_nonneg (pow_nonneg hh _) hw.hook.2.le⟩,
   ⟨h^4*W.cross,.crossed,mul_nonneg (pow_nonneg hh _) hw.cross⟩]

lemma ray_count (hh : 0 ≤ h) (hw : W.Good) : (W.rays P h hh hw).length = 14 := rfl

set_option maxHeartbeats 700000 in
theorem decomposition (hh : 0 ≤ h) (hw : W.Good) (G : ℕ → ℝ) :
    W.form P h N G = budget (W.rays P h hh hw) N G := by
  unfold form
  rw [W.line.first _ hw.line.1,W.pair.all _ hw.pair,W.hook.first _ hw.hook.1]
  simp only [Marks.line_basis,Marks.pair_basis,Marks.hook_basis,budget,rays,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

lemma signed (hh : 0 ≤ h) (hw : W.Good) : SignedBy N (W.form P h N) :=
  ⟨W.rays P h hh hw,fun _ _ => W.decomposition P h N hh hw _⟩

end Matrix

end MarkTrace.Pivot
end

/-!
Rectify two endpoint matrices at the true signed parameter. Only the 19
noncontact coordinates are assumed equal. The four missing coefficients
are recovered by an upper triangular family of profile tests.
-/
noncomputable section
namespace MarkTrace.Pivot

abbrev Row := ℕ → ℝ
abbrev Form := Row → ℝ

def omitted (i : ℕ) := i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 5

/-- The three derivatives can be taken in the linear amplitude, the
quadratic amplitude at fixed t, and t at fixed squared quadratic energy. -/
structure Tangent where
  val : Row
  lin : Row
  quad : Row
  size : Row
  v0 : val 0 ≠ 0
  l0 : lin 0 = 0
  l1 : lin 1 ≠ 0
  l2 : lin 2 = 0
  q0 : quad 0 = 0
  q1 : quad 1 = 0
  q2 : quad 2 ≠ 0
  s0 : size 0 = 0
  s1 : size 1 = 0
  s2 : size 2 = 0
  s5 : size 5 ≠ 0

def Tangent.contact (H : Tangent) (F : Form) : Prop :=
  F H.val = 0 ∧ F H.lin = 0 ∧ F H.quad = 0 ∧ F H.size = 0

theorem recover {F : Form} (hf : Columnar F) (H : Tangent)
    (hc : H.contact F) (ht : ∀ i < 23, ¬ omitted i → F (atom i) = 0) :
    ∀ G, F G = 0 := by
  let G₀ := F (atom 0)
  let G₁ := F (atom 1)
  let G₂ := F (atom 2)
  let G₅ := F (atom 5)
  have residual (G : Row) :
      F G = G 0*G₀ + G 1*G₁ + G 2*G₂ + G 5*G₅ := by
    rw [hf G]
    have aux : (∑ i ∈ Finset.range 23, G i * F (atom i)) =
        ∑ i ∈ ({0,1,2,5} : Finset ℕ), G i * F (atom i) := by
      symm
      apply Finset.sum_subset (by decide)
      intro i hi he
      have hom : ¬ omitted i := by simpa [omitted] using he
      rw [ht i (Finset.mem_range.mp hi) hom,mul_zero]
    rw [aux]
    simp only [Finset.sum_insert (by decide : (0:ℕ) ∉ ({1,2,5}:Finset ℕ)),
      Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,5}:Finset ℕ)),
      Finset.sum_insert (by decide : (2:ℕ) ∉ ({5}:Finset ℕ)),Finset.sum_singleton,
      G₀,G₁,G₂,G₅]
    ring
  obtain ⟨hv,hl,hq,hs⟩ := hc
  rw [residual H.size,H.s0,H.s1,H.s2] at hs
  have h5 : G₅ = 0 := (mul_eq_zero.mp (show H.size 5 * G₅ = 0 by simpa using hs)).resolve_left H.s5
  rw [residual H.quad,H.q0,H.q1,h5] at hq
  have h2 : G₂ = 0 := (mul_eq_zero.mp (show H.quad 2 * G₂ = 0 by simpa using hq)).resolve_left H.q2
  rw [residual H.lin,H.l0,h2,h5] at hl
  have h1 : G₁ = 0 := (mul_eq_zero.mp (show H.lin 1 * G₁ = 0 by simpa using hl)).resolve_left H.l1
  rw [residual H.val,h1,h2,h5] at hv
  have h0 : G₀ = 0 := (mul_eq_zero.mp (show H.val 0 * G₀ = 0 by simpa using hv)).resolve_left H.v0
  intro G
  rw [residual G,h0,h1,h2,h5]
  simp

def dilate (C : List Square) {r : ℝ} (hr : 0 ≤ r) : List Square :=
  C.map fun w => ⟨r*w.weight,w.ray,mul_nonneg hr w.hw⟩

lemma dilate_formula (C : List Square) {r : ℝ} (hr : 0 ≤ r) (N : ℝ) (G : Row) :
    budget (dilate C hr) N G = r * budget C N G := by
  induction C with
  | nil => simp [dilate,budget]
  | cons q C ih =>
    change r*q.weight*q.ray.value N G + budget (dilate C hr) N G =
      r*(q.weight*q.ray.value N G + budget C N G)
    rw [ih]
    ring

namespace Matrix
lemma cols (P : Marks) (h N : ℝ) {W : Matrix} (hh : 0 ≤ h) (hw : W.Good) :
    Columnar (W.form P h N) := by
  rw [show W.form P h N = budget (W.rays P h hh hw) N from
    funext (W.decomposition P h N hh hw)]
  exact budget_cols _ _
end Matrix

def blend (P : Marks) (h N : ℝ) (X Y : Matrix) (r s : ℝ) : Form :=
  fun G => r*X.form P h N G + s*Y.form P h N G

theorem mix (P : Marks) {h N r s : ℝ} {X Y : Matrix}
    (hh : 0 ≤ h) (hx : X.Good) (hy : Y.Good) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    SignedBy N (blend P h N X Y r s) := by
  refine ⟨dilate (X.rays P h hh hx) hr ++ dilate (Y.rays P h hh hy) hs,?_⟩
  intro i _
  simp only [blend,budget,List.map_append,List.sum_append]
  change r*X.form P h N (atom i) + s*Y.form P h N (atom i) =
    budget (dilate (X.rays P h hh hx) hr) N (atom i) +
    budget (dilate (Y.rays P h hh hy) hs) N (atom i)
  rw [dilate_formula,dilate_formula,X.decomposition P h N hh hx,Y.decomposition P h N hh hy]

/-- Two scalar pivots may be replaced for the positivity test only. -/
def restore (P : Marks) (N a b : ℝ) (M : Form) : Form :=
  fun G => M G + a*(P.scalar 1 0).value N G + b*(P.line 1 0 0).value N G

lemma restore_eq {P : Marks} {N a b : ℝ} {M : Form}
    (hc : P.C ≠ 0) (hn : N ≠ 0)
    (h0 : restore P N a b M (atom 0) = M (atom 0))
    (h1 : restore P N a b M (atom 1) = M (atom 1)) :
    restore P N a b M = M := by
  simp [restore,Marks.scalar,Marks.line,Ray.value,Cone.s1,Cone.m0,Cone.m1,atom] at h0 h1
  have ha : a = 0 := by simpa [hc] using h0
  have hb : b = 0 := by simpa [hc,hn,ha] using h1
  ext G
  simp [restore,ha,hb]

theorem sign_from_tangent {T : Form} (H : Tangent) (P : Marks) {h N r s a b : ℝ}
    {X Y : Matrix} (hc : P.C ≠ 0) (hn : N ≠ 0) (hh : 0 ≤ h)
    (hx : X.Good) (hy : Y.Good) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : Columnar T)
    (contact : H.contact (fun G => T G - restore P N a b (blend P h N X Y r s) G))
    (coeff : ∀ i < 23, ¬ omitted i →
        T (atom i) = restore P N a b (blend P h N X Y r s) (atom i))
    (pin0 : T (atom 0) = blend P h N X Y r s (atom 0))
    (pin1 : T (atom 1) = blend P h N X Y r s (atom 1)) :
    SignedBy N T := by
  have hM : Columnar (blend P h N X Y r s) :=
    ((Matrix.cols P h N hh hx).times r).plus ((Matrix.cols P h N hh hy).times s)
  have hR : Columnar (restore P N a b (blend P h N X Y r s)) :=
    (hM.plus (((P.scalar 1 0).columns N).times a)).plus (((P.line 1 0 0).columns N).times b)
  have e : T = restore P N a b (blend P h N X Y r s) := by
    apply funext
    intro G
    exact sub_eq_zero.mp (recover (ht.diff hR) H contact
      (fun i hi hn' => sub_eq_zero.mpr (coeff i hi hn')) G)
  rw [e] at pin0 pin1
  rw [e,restore_eq hc hn pin0 pin1]
  exact mix P hh hx hy hr hs

end MarkTrace.Pivot
end

/-!
Algebraic evaluation of the 23 graph slots on a formal two-class profile.
All identities hold for real shape parameters and need no density theorem.
-/
noncomputable section
namespace MarkTrace.ProfileEval

open Cone Pivot

def E (h b z : ℝ) := 1-b-(1-2*h)*z^2
def q (h z : ℝ) := (1-h)*z
def t (h z : ℝ) := (1-2*h)*z
def g (h b z : ℝ) := 1-2*b-(2-3*h)*z^2
def u (h b z : ℝ) := (1-2*h^2)*z^2+2*h*b
def A (h b z : ℝ) := b-h*z^2
def D (h b z : ℝ) := E h b z*h*b+2*A h b z*(q h z)^2

def model (h b z c l y : ℝ) : Row :=
  let e := E h b z
  let f := g h b z
  let a := u h b z
  let d := D h b z
  let r := q h z
  let s := t h z
  let i := A h b z
  fun j => match j with
  | 0 => c^4
  | 1 => c^2*l^2
  | 2 => c^2*y^2*e
  | 3 => l^2*y^2*e
  | 4 => y^4*e^2
  | 5 => c*l*y^2*e*r
  | 6 => l*y^3*e^2*r
  | 7 => l^2*y^2*e*(h+s*r)
  | 8 => y^4*e^2*(h+r^2)
  | 9 => c*l^2*y*e
  | 10 => c*y^3*e*f
  | 11 => l*y^3*e*r*(f-i)
  | 12 => l^2*y^2*e^2
  | 13 => y^4*e*(f^2+e*(h+r^2)+d)
  | 14 => l^3*y*e*s
  | 15 => y^4*e*(f*a-d)
  | 16 => l^4
  | 17 => c*l^3*s
  | 18 => c*y^3*e*a
  | 19 => l*y^3*e*r*(a+i)
  | 20 => l^2*y^2*e*(h+s*r-h*e)
  | 21 => l^4*(h+s^2)
  | 22 => y^4*e*(a^2+d)
  | _ => 0

variable (h : ℝ)
private lemma scale1 (G : Row) (hh : 0 < h) (r s t v : ℝ) :
    h*s1 G (1/h) r s t v =
    m1 G r s t v - h*m0 G 0 s v := by
  unfold s1
  field_simp

private lemma scale2 (G : Row) (hh : 0 < h) (r s t v w : ℝ) :
    h^2*s2 G (1/h) r s t v w =
    (1-h)*(1-2*h)*m2 G r s t t v w - 2*h*(1-h)*m1 G 0 (-s) t (w-v) +
    h^2*m0 G 0 (-s) (w-v) := by
  unfold s2
  field_simp

private lemma scaleM (G : Row) (hh : 0 < h) :
    h^2*t2 G (1/h) = (1-3*h)*(m2 G 0 0 1 (-1) 0 0 - 2*h*m1 G 0 0 (-1) 0) := by
  unfold t2
  field_simp

private lemma scale3 (G : Row) (hh : 0 < h) (r v : ℝ) :
    h^3*s3 G (1/h) r v =
    (1-2*h)*(1-3*h)*(1-4*h)*m3 G r v 1 1 -
    3*h*(1-2*h)*(1-3*h)*m2 G 0 0 (-2*r) (-2*r) v (-2*v) +
    3*h^2*(1-2*h)*m1 G 0 0 (-2*r) (-3*v) - h^3*m0 G 0 0 (-3*v) := by
  unfold s3
  field_simp

private lemma scaleH (G : Row) (hh : 0 < h) (r v : ℝ) :
    h^3*t3 G (1/h) r v =
    (1-5*h)*((1-h)*(1-3*h)*m3 G r v 2 (-1) -
    2*h*(1-h)*m2 G 0 0 (-r) (2*r) (-v) (-v) -
    h*(1-4*h)*m2 G 0 0 r r (-2*v) (-2*v) + 3/2*h^2*m1 G 0 0 (2*r) 0) := by
  unfold t3
  field_simp

private lemma scaleX (G : Row) (hh : 0 < h) :
    h^4*t4 G (1/h) =
    (1-6*h)*(1-7*h)*((1-2*h)*(1-3*h)*m4 G 2 (-1) -
    4*h*(1-2*h)*m3 G 0 1 2 (-1)+12*h^2*m2 G 0 0 0 0 (-1) (-1)) := by
  unfold t4
  field_simp

variable (b z c l y : ℝ)

lemma eval0 (r s i : ℝ) :
    m0 (model h b z c l y) r s i = (r*c^2+s*l^2+i*E h b z*y^2)^2 := by
  simp only [m0,model]
  ring

lemma eval1 (hh : 0 < h) (r s i v : ℝ) :
    h*s1 (model h b z c l y) (1/h) r s i v =
    (r*c*l+s*t h z*l^2+i*E h b z*l*y+v*E h b z*q h z*y^2)^2 := by
  rw [scale1 _ _ hh]
  simp only [m0,m1,model]
  ring

lemma evalM (hh : 0 < h) :
    h^2*t2 (model h b z c l y) (1/h) = 0 := by
  rw [scaleM _ _ hh]
  simp only [m1,m2,model]
  ring

set_option maxHeartbeats 4000000 in
lemma eval2 (hh : 0 < h) (hb : h*b+h-b=0) (r s i v w : ℝ) :
    h^2*s2 (model h b z c l y) (1/h) r s i v w =
    (1-h)*(1-2*h)*E h b z*
    (r*c*y+s*l^2+2*i*l*q h z*y+v*g h b z*y^2+w*u h b z*y^2)^2 := by
  rw [scale2 _ _ hh]
  simp only [m0,m1,m2,model,g,u,D,E,A,q,t]
  linear_combination
    ((2*h-1)*l^4*s^2 + (1-b-(1-2*h)*z^2)*(
        2*l^2*y^2*(2*h-1)*s*(v-h*w) +
        4*h*l^2*y^2*(h-1)*i^2 + 4*l*y^3*z*(h-1)^2*i*(v-w) +
        y^4*(v-w)^2*(-2*b*h^2+b*h+6*h^3*z^2-10*h^2*z^2+2*h^2+7*h*z^2-h-2*z^2))) * hb

set_option maxHeartbeats 4000000 in
lemma eval3 (hh : 0 < h) (hb : h*b+h-b=0) (r v : ℝ) :
    h^3*s3 (model h b z c l y) (1/h) r v =
    9*(1-h)*(1-2*h)*E h b z*(1-2*(1-2*h)*(4*h+(1-2*h)^2*z^2))*y^2*(l*r+v*y*z)^2 := by
  rw [scale3 _ _ hh]
  simp only [m0,m1,m2,m3,model,g,u,D,E,A,q,t]
  linear_combination
    (-3*y^2*(1-b-(1-2*h)*z^2)*(2*l^2*r^2*(2*h-1)*(12*h^2-6*h+1) +
        2*l*y*z*r*v*(h-1)*(2*h-1)*(18*h-7)+
        y^2*v^2*(-54*b*h^3+45*b*h^2-9*b*h+78*h^4*z^2-29*h^3*z^2+42*h^3-
        79*h^2*z^2-26*h^2+59*h*z^2+4*h-11*z^2))) * hb

set_option maxHeartbeats 4000000 in
lemma evalH (hh : 0 < h) (hb : h*b+h-b=0) (r v : ℝ) :
    h^3*t3 (model h b z c l y) (1/h) r v = 0 := by
  rw [scaleH _ _ hh]
  simp only [m1,m2,m3,model,g,u,D,E,A,q,t]
  linear_combination
    (-6*y^2*(3*h-1)*(5*h-1)*(1-b-(1-2*h)*z^2)*
      (h^2*v^2*y^2*z^2+2*h*l*r*v*y*z-2*h*v^2*y^2*z^2+h*v^2*y^2+l^2*r^2-
        2*l*r*v*y*z+v^2*y^2*z^2)) * hb

set_option maxHeartbeats 4000000 in
lemma evalX (hh : 0 < h) (hb : h*b+h-b=0) :
    h^4*t4 (model h b z c l y) (1/h) = 0 := by
  rw [scaleX _ _ hh]
  simp only [m2,m3,m4,model,g,u,D,E,A,q,t]
  linear_combination
    (-6*y^4*(h-1)*(6*h-1)*(7*h-1)*(1-b-(1-2*h)*z^2)*
      (-12*b*h+4*b+22*h^2*z^2-21*h*z^2+10*h+5*z^2-3)) * hb

end MarkTrace.ProfileEval
end

noncomputable section
namespace MarkTrace.ProfileEval

open Pivot

structure Base where
  h : ℝ
  b : ℝ
  z : ℝ
  c : ℝ
  l : ℝ
  hh : 0 < h
  hb : h*b+h-b=0
  he : h < 1
  hc : 0 < c
  hl : 0 < l
  hE : 0 < E h b z

def Germ (f : ℝ → ℝ) := f 0 = 0 ∧ HasDerivAt f 0 0

lemma germ_sq {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (g q : ℝ → ℝ) (hd : DifferentiableAt ℝ g 0) (hq : DifferentiableAt ℝ q 0)
    (h0 : g 0 = 0) (hf : ∀ i, a*f i = q i*(g i)^2) : Germ f := by
  have he : f = fun i => q i * g i ^ 2 / a :=
    funext fun i => (eq_div_iff ha.ne').mpr (by rw [mul_comm,hf])
  rw [he]
  constructor
  · simp [h0]
  · apply ((hq.hasDerivAt.mul (hd.hasDerivAt.pow 2)).div_const a).congr_deriv
    simp [h0]

lemma germ_zero {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hf : ∀ i, a*f i = 0) : Germ f := by
  have he : f = fun _ => 0 := funext fun i => (mul_eq_zero.mp (hf i)).resolve_left ha.ne'
  rw [he]
  exact ⟨rfl,hasDerivAt_const _ _⟩

namespace Base
variable (P : Base)
def marks : Marks :=
  ⟨P.c,E P.h P.b P.z,P.l^2,P.l*t P.h P.z,
   E P.h P.b P.z*q P.h P.z/P.l,P.l*q P.h P.z,g P.h P.b P.z,u P.h P.b P.z,P.z/P.l⟩

def curve (x y z r : ℝ) : Row :=
  model P.h P.b (P.z+r*z) P.c (P.l+r*x) (1+r*y)

def flat (F : Form) := ∀ x y z, Germ (fun r => F (P.curve x y z r))
def null (R : Ray) := P.flat (R.value (1/P.h))

theorem scalar (a b : ℝ) : P.null (P.marks.scalar a b) := by
  intro x y z
  let f := fun r => a/P.c^2*P.c^2+b*(P.l+r*x)^2+
    (-(a+P.l^2*b)/E P.h P.b P.z)*E P.h P.b (P.z+r*z)*(1+r*y)^2
  apply germ_sq (show 0 < (1:ℝ) by norm_num) f (fun _ => 1)
  · unfold f E
    fun_prop
  · fun_prop
  · simp only [f,zero_mul,add_zero,one_pow,mul_one]
    have hc := P.hc
    have hE := P.hE
    field_simp
    ring
  · intro r
    simp only [one_mul,curve,marks,Marks.scalar,Ray.value,eval0,f]

theorem line (a b d : ℝ) : P.null (P.marks.line a b d) := by
  intro x y z
  let f := fun r => a/P.c*P.c*(P.l+r*x)+b*t P.h (P.z+r*z)*(P.l+r*x)^2+
      (-(a+P.l*t P.h P.z*b+E P.h P.b P.z*q P.h P.z/P.l*d)/E P.h P.b P.z)*
      E P.h P.b (P.z+r*z)*(P.l+r*x)*(1+r*y)+
      d*E P.h P.b (P.z+r*z)*q P.h (P.z+r*z)*(1+r*y)^2
  apply germ_sq P.hh f (fun _ => 1)
  · unfold f E q t
    fun_prop
  · fun_prop
  · simp only [f,zero_mul,add_zero,one_pow,mul_one]
    have hc := P.hc
    have hl := P.hl
    have hE := P.hE
    simp only [div_mul_cancel₀ _ hc.ne',div_mul_cancel₀ _ hE.ne']
    field_simp
    ring
  · intro r
    simp only [one_mul,curve,marks,Marks.line,Ray.value,eval1 _ _ _ _ _ _ P.hh,f]

theorem pair (a b d i : ℝ) : P.null (P.marks.pair a b d i) := by
  intro x y z
  let f := fun r =>
    (-(P.l^2*b+2*(P.l*q P.h P.z)*a+g P.h P.b P.z*d+u P.h P.b P.z*i)/P.c)*P.c*(1+r*y)+
    b*(P.l+r*x)^2+2*a*(P.l+r*x)*q P.h (P.z+r*z)*(1+r*y)+
    d*g P.h P.b (P.z+r*z)*(1+r*y)^2+i*u P.h P.b (P.z+r*z)*(1+r*y)^2
  apply germ_sq (pow_pos P.hh 2) f (fun r => (1-P.h)*(1-2*P.h)*E P.h P.b (P.z+r*z))
  · unfold f q g u
    fun_prop
  · unfold E
    fun_prop
  · simp only [f,zero_mul,add_zero,one_pow,mul_one,div_mul_cancel₀ _ P.hc.ne']
    ring
  · intro r
    simp only [curve,marks,Marks.pair,Ray.value,eval2 _ _ _ _ _ _ P.hh P.hb,f]

theorem triangle : P.null (.triangle (-P.marks.V) 1) := by
  intro x y z
  apply germ_sq (pow_pos P.hh 3) (fun r => (P.l+r*x)*(-P.z/P.l)+1*(1+r*y)*(P.z+r*z))
    (fun r => 9*(1-P.h)*(1-2*P.h)*E P.h P.b (P.z+r*z)*
        (1-2*(1-2*P.h)*(4*P.h+(1-2*P.h)^2*(P.z+r*z)^2))*(1+r*y)^2)
  · fun_prop
  · unfold E
    fun_prop
  · simp
    have hl := P.hl
    field_simp
    ring
  · intro r
    simp only [curve,marks,Ray.value,eval3 _ _ _ _ _ _ P.hh P.hb,neg_div]

theorem minus : P.null .minus := by
  intro x y z
  apply germ_zero (pow_pos P.hh 2)
  exact fun r => evalM _ _ _ _ _ _ P.hh

theorem hook (a b : ℝ) : P.null (.hook a b) := by
  intro x y z
  apply germ_zero (pow_pos P.hh 3)
  exact fun r => evalH _ _ _ _ _ _ P.hh P.hb a b

theorem cross : P.null .crossed := by
  intro x y z
  apply germ_zero (pow_pos P.hh 4)
  exact fun r => evalX _ _ _ _ _ _ P.hh P.hb

end Base
end MarkTrace.ProfileEval
end

noncomputable section
namespace MarkTrace.ProfileEval.Base
open Pivot

variable (P : Base)

def speed (x y z : ℝ) : Row := fun i =>
  deriv (fun r => P.curve x y z r i) 0

set_option maxHeartbeats 600000 in
lemma velocity (x y z : ℝ) (i : ℕ) (hi : i < 23) :
    HasDerivAt (fun r => P.curve x y z r i) (P.speed x y z i) 0 := by
  have hh : DifferentiableAt ℝ (fun r => P.curve x y z r i) 0 := by
    interval_cases i <;> simp only [curve,model,E,t,q,g,u,A,D] <;> fun_prop
  exact hh.hasDerivAt

lemma observe {F : Form} (hf : Columnar F) (h : P.flat F) (x y z : ℝ) :
    F (P.speed x y z) = 0 := by
  have H := (h x y z).2
  rw [hf (P.speed x y z)]
  apply HasDerivAt.unique _ H
  have eq : (fun r => F (P.curve x y z r)) = fun r =>
        ∑ i ∈ Finset.range 23, P.curve x y z r i * F (atom i) :=
    funext fun r => hf _
  rw [eq]
  exact HasDerivAt.fun_sum (fun i hi => (P.velocity x y z i (Finset.mem_range.mp hi)).mul_const _)

lemma speed0 (x y z : ℝ) : P.speed x y z 0 = 0 :=
  (hasDerivAt_const (0:ℝ) (P.c^4)).deriv

lemma speed1 (x y z : ℝ) : P.speed x y z 1 = P.c^2*(2*P.l*x) := by
  have hd := ((((hasDerivAt_id' (0:ℝ)).mul_const x).const_add P.l).pow 2).const_mul (P.c^2)
  simp only [zero_mul,add_zero,one_mul,Nat.cast_ofNat,Nat.reduceSub,pow_one] at hd
  exact hd.deriv

def delta (y z : ℝ) := 2*y*E P.h P.b P.z - 2*z*P.z*(1-2*P.h)

lemma move (y z : ℝ) :
    HasDerivAt (fun r => (1+r*y)^2*E P.h P.b (P.z+r*z)) (P.delta y z) 0 := by
  have hr := hasDerivAt_id' (0:ℝ)
  have he := ((((hr.mul_const z).const_add P.z).pow 2).const_mul (1-2*P.h)).const_sub (1-P.b)
  apply ((((hr.mul_const y).const_add 1).pow 2).mul he).congr_deriv
  unfold delta E
  norm_num
  ring

lemma speed2 (x y z : ℝ) : P.speed x y z 2 = P.c^2 * P.delta y z := by
  have he : (fun r => P.curve x y z r 2) = fun r =>
      P.c^2*((1+r*y)^2*E P.h P.b (P.z+r*z)) := by
    ext r
    change P.c^2*(1+r*y)^2*E P.h P.b (P.z+r*z) = _
    ring
  unfold speed
  rw [he]
  exact ((P.move y z).const_mul _).deriv

lemma speed5 (x y z : ℝ) : P.speed x y z 5 =
   ((P.c*x*E P.h P.b P.z + P.c*P.l*P.delta y z)*q P.h P.z +
    P.c*P.l*E P.h P.b P.z*((1-P.h)*z)) := by
  have he : (fun r => P.curve x y z r 5) = fun r =>
    P.c*(P.l+r*x)*((1+r*y)^2*E P.h P.b (P.z+r*z))*q P.h (P.z+r*z) := by
    ext r
    change P.c*(P.l+r*x)*(1+r*y)^2*E P.h P.b (P.z+r*z)*q P.h (P.z+r*z) = _
    ring
  unfold speed
  rw [he]
  have hr := hasDerivAt_id' (0:ℝ)
  have hd := ((((hr.mul_const x).const_add P.l).const_mul P.c).mul (P.move y z)).mul
    (((hr.mul_const z).const_add P.z).const_mul (1-P.h))
  simp only [Pi.mul_apply,zero_mul,one_mul,add_zero,one_pow] at hd
  exact hd.deriv

def drift := P.z*(1-2*P.h)/E P.h P.b P.z
lemma stationary : P.delta P.drift 1 = 0 := by
  unfold delta drift
  have he := P.hE
  field_simp
  ring

def tangent : Tangent :=
  have hc := P.hc
  have hl := P.hl
  have he := P.hE
  have hh : 0 < 1-P.h := sub_pos.mpr P.he
  { val := P.curve 0 0 0 0
    lin := P.speed 1 0 0
    quad := P.speed 0 1 0
    size := P.speed 0 P.drift 1
    v0 := show P.c^4 ≠ 0 by positivity
    l0 := P.speed0 _ _ _
    l1 := by rw [P.speed1];positivity
    l2 := by simp [speed2,delta]
    q0 := P.speed0 _ _ _
    q1 := by simp [speed1]
    q2 := by simp only [speed2,delta,mul_one,mul_zero,zero_mul,sub_zero];positivity
    s0 := P.speed0 _ _ _
    s1 := by simp [speed1]
    s2 := by rw [P.speed2,P.stationary,mul_zero]
    s5 := by
      simp only [speed5,stationary,mul_zero,zero_mul,zero_add,mul_one]
      positivity }

lemma contact {F : Form} (hf : Columnar F) (h : P.flat F) :
    P.tangent.contact F :=
  ⟨(h 0 0 0).1,P.observe hf h _ _ _,P.observe hf h _ _ _,P.observe hf h _ _ _⟩

end MarkTrace.ProfileEval.Base
end

noncomputable section
namespace MarkTrace.ProfileEval.Base

open Pivot

variable {P : Base} {F G : Form}

lemma flat.add (hf : P.flat F) (hg : P.flat G) :
    P.flat (fun r => F r + G r) := by
  intro x y z
  have a := hf x y z
  have b := hg x y z
  have ha : F (P.curve x y z 0) = 0 := a.1
  have hb : G (P.curve x y z 0) = 0 := b.1
  exact ⟨by dsimp only; rw [ha,hb,add_zero], (a.2.add b.2).congr_deriv (add_zero _)⟩

lemma flat.sub (hf : P.flat F) (hg : P.flat G) :
    P.flat (fun r => F r - G r) := by
  intro x y z
  have a := hf x y z
  have b := hg x y z
  have ha : F (P.curve x y z 0) = 0 := a.1
  have hb : G (P.curve x y z 0) = 0 := b.1
  exact ⟨by dsimp only; rw [ha,hb,sub_zero], (a.2.sub b.2).congr_deriv (sub_zero _)⟩

lemma flat.scale (a : ℝ) (hf : P.flat F) :
    P.flat (fun r => a * F r) := by
  intro x y z
  have g := hf x y z
  have hg : F (P.curve x y z 0) = 0 := g.1
  exact ⟨by dsimp only; rw [hg,mul_zero], (g.2.const_mul a).congr_deriv (mul_zero _)⟩

lemma zero_budget (P : Base) (C : List Square)
    (hc : ∀ q ∈ C, P.null q.ray) :
    P.flat (budget C (1/P.h)) := by
  induction C with
  | nil =>
    intro x y z
    exact ⟨rfl,hasDerivAt_const _ _⟩
  | cons q C ih =>
    exact ((hc q List.mem_cons_self).scale q.weight).add
      (ih fun r hr => hc r (List.mem_cons_of_mem _ hr))

variable (P)
lemma zero_matrix {W : Pivot.Matrix} (hw : W.Good) :
    P.flat (W.form P.marks P.h (1/P.h)) := by
  rw [show W.form P.marks P.h (1/P.h) = budget (W.rays P.marks P.h P.hh.le hw) (1/P.h)
      from funext (W.decomposition P.marks P.h _ P.hh.le hw)]
  apply P.zero_budget
  intro a ha
  simp only [Pivot.Matrix.rays,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact P.scalar _ _
  · exact P.scalar _ _
  · exact P.line _ _ _
  · exact P.line _ _ _
  · exact P.line _ _ _
  · exact P.pair _ _ _ _
  · exact P.pair _ _ _ _
  · exact P.pair _ _ _ _
  · exact P.pair _ _ _ _
  · exact P.minus
  · exact P.triangle
  · exact P.hook _ _
  · exact P.hook _ _
  · exact P.cross

/-- Recover the signed target. Only the target, not the reconstructed
positive forms, needs an externally supplied first-order identity. -/
theorem checked {T : Form} {r s a b : ℝ} {X Y : Pivot.Matrix}
    (hx : X.Good) (hy : Y.Good) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ht : Columnar T) (contact : P.flat T)
    (coeff : ∀ i < 23, ¬ omitted i →
        T (atom i) = restore P.marks (1/P.h) a b
          (blend P.marks P.h (1/P.h) X Y r s) (atom i))
    (pin0 : T (atom 0) = blend P.marks P.h (1/P.h) X Y r s (atom 0))
    (pin1 : T (atom 1) = blend P.marks P.h (1/P.h) X Y r s (atom 1)) :
    SignedBy (1/P.h) T := by
  let N := 1/P.h
  let V := blend P.marks P.h N X Y r s
  have hM : Columnar V :=
    ((Pivot.Matrix.cols P.marks P.h N P.hh.le hx).times r).plus
    ((Pivot.Matrix.cols P.marks P.h N P.hh.le hy).times s)
  have hR : Columnar (restore P.marks N a b V) :=
    (hM.plus (((P.marks.scalar 1 0).columns N).times a)).plus
      (((P.marks.line 1 0 0).columns N).times b)
  have fM : P.flat V :=
    ((P.zero_matrix hx).scale r).add ((P.zero_matrix hy).scale s)
  have fR : P.flat (restore P.marks N a b V) :=
    (fM.add ((P.scalar 1 0).scale a)).add ((P.line 1 0 0).scale b)
  exact sign_from_tangent P.tangent P.marks P.hc.ne' (one_div_pos.mpr P.hh).ne'
    P.hh.le hx hy hr hs ht (P.contact (ht.diff hR) (contact.sub fR)) coeff pin0 pin1

end MarkTrace.ProfileEval.Base
end

noncomputable section
namespace MarkTrace.ProfileEval

/-- Value and directional derivative. -/
structure At (f : ℝ → ℝ) (v d : ℝ) : Prop where
  val : f 0 = v
  rate : HasDerivAt f d 0

namespace At
variable {f g : ℝ → ℝ} {a b c d : ℝ}
lemma add (hf : At f a b) (hg : At g c d) :
    At (fun t => f t + g t) (a+c) (b+d) :=
  ⟨congrArg₂ (· + ·) hf.val hg.val,hf.rate.add hg.rate⟩

lemma sub (hf : At f a b) (hg : At g c d) :
    At (fun t => f t - g t) (a-c) (b-d) :=
  ⟨congrArg₂ (· - ·) hf.val hg.val,hf.rate.sub hg.rate⟩

lemma mul (hf : At f a b) (hg : At g c d) :
    At (fun t => f t * g t) (a*c) (b*c+a*d) :=
  ⟨congrArg₂ (· * ·) hf.val hg.val,
    (hf.rate.mul hg.rate).congr_deriv (by rw [hf.val,hg.val])⟩

lemma scale (q : ℝ) (hf : At f a b) :
    At (fun t => q * f t) (q*a) (q*b) :=
  ⟨congrArg (q * ·) hf.val,hf.rate.const_mul q⟩

lemma cast (hf : At f a b) (ha : a = c) (hb : b = d) : At f c d := ha ▸ hb ▸ hf
lemma sq (hf : At f a b) : At (fun t => f t ^ 2) (a^2) (2*a*b) :=
  ⟨congrArg (· ^ 2) hf.val,(hf.rate.pow 2).congr_deriv (by rw [hf.val];norm_num)⟩

lemma fixed (a : ℝ) : At (fun _ => a) a 0 := ⟨rfl,hasDerivAt_const _ _⟩

lemma straight (a b : ℝ) : At (fun t => a + t*b) a b :=
  ⟨by simp,(((hasDerivAt_id' 0).mul_const b).const_add a).congr_deriv (one_mul _)⟩

lemma congr {g : ℝ → ℝ} (hf : At f a b) (he : ∀ r, f r = g r) : At g a b :=
  (funext he : f = g) ▸ hf
end At

def μ (h b z c l y : ℝ) (T : Term) :=
  T.a*c^2 + T.b*l^2 + T.c*y^2*E h b z + h*(T.y*l^2+T.t*y^2*E h b z)
def ν (h b z c l y : ℝ) (T : Term) :=
  T.x*c*l + T.y*t h z*l^2 + T.z*E h b z*l*y + T.t*E h b z*q h z*y^2

lemma mean_square {h : ℝ} (hh : 0 < h) (b z c l y : ℝ) (T : Term) :
    h*T.square (model h b z c l y) (1/h) =
    μ h b z c l y T ^ 2 + h*ν h b z c l y T ^ 2 := by
  unfold Term.square
  have he := eval1 h b z c l y hh T.x T.y T.z T.t
  have hm : Cone.m1 (model h b z c l y) T.x T.y T.z T.t =
     (T.x*c*l+T.y*t h z*l^2+T.z*E h b z*l*y+T.t*E h b z*q h z*y^2)^2 +
     h * Cone.m0 (model h b z c l y) 0 T.y T.t := by
    have aux : ∀ G : Pivot.Row, h * Cone.s1 G (1/h) T.x T.y T.z T.t =
        Cone.m1 G T.x T.y T.z T.t - h*Cone.m0 G 0 T.y T.t := by
      intro G; unfold Cone.s1; field_simp
    rw [aux] at he
    exact sub_eq_iff_eq_add.mp he
  rw [hm,eval0,eval0]
  simp only [μ,ν,model]
  field_simp
  ring

lemma mean_pair {h : ℝ} (hh : 0 < h) (b z c l y : ℝ) (T U : Term) :
    h*T.pair U (model h b z c l y) (1/h) =
    μ h b z c l y T * μ h b z c l y U + h*ν h b z c l y T * ν h b z c l y U := by
  unfold Term.pair
  rw [← mul_div_assoc,mul_sub,mul_sub,mean_square hh,mean_square hh,mean_square hh]
  simp only [μ,ν,Term.add]
  ring

namespace Base
variable (P : Base)

def m (x y z : ℝ) (T : Term) (r : ℝ) :=
  μ P.h P.b (P.z+r*z) P.c (P.l+r*x) (1+r*y) T
def n (x y z : ℝ) (T : Term) (r : ℝ) :=
  ν P.h P.b (P.z+r*z) P.c (P.l+r*x) (1+r*y) T

structure Rate (x y z : ℝ) (T : Term) (a b c d : ℝ) : Prop where
  m : At (P.m x y z T) a b
  n : At (P.n x y z T) c d

namespace Rate
variable {P} {x y z a b c d i j k l : ℝ} {T U : Term}
lemma add (p : P.Rate x y z T a b c d) (q : P.Rate x y z U i j k l) :
    P.Rate x y z (T.add U) (a+i) (b+j) (c+k) (d+l) := by
  constructor
  · apply (p.m.add q.m).congr
    intro r; simp only [Base.m,μ,Term.add];ring
  · apply (p.n.add q.n).congr
    intro r; simp only [Base.n,ν,Term.add];ring

lemma sub (p : P.Rate x y z T a b c d) (q : P.Rate x y z U i j k l) :
    P.Rate x y z (T.sub U) (a-i) (b-j) (c-k) (d-l) := by
  constructor
  · apply (p.m.sub q.m).congr
    intro r; simp only [Base.m,μ,Term.sub,Term.add,Term.times];ring
  · apply (p.n.sub q.n).congr
    intro r; simp only [Base.n,ν,Term.sub,Term.add,Term.times];ring

lemma scale (a' : ℝ) (p : P.Rate x y z T a b c d) :
    P.Rate x y z (T.times a') (a'*a) (a'*b) (a'*c) (a'*d) := by
  constructor
  · apply (p.m.scale a').congr
    intro r; simp only [Base.m,μ,Term.times];ring
  · apply (p.n.scale a').congr
    intro r; simp only [Base.n,ν,Term.times];ring

lemma pair (p : P.Rate x y z T a b c d) (q : P.Rate x y z U i j k l) :
    At (fun r => P.h * T.pair U (P.curve x y z r) (1/P.h))
      (a*i+P.h*c*k) (b*i+a*j+(P.h*d*k+P.h*c*l)) := by
  apply ((p.m.mul q.m).add ((p.n.scale P.h).mul q.n)).congr
  intro r
  exact (mean_pair P.hh _ _ _ _ _ _ _).symm

end Rate
end Base
end MarkTrace.ProfileEval
end

noncomputable section
namespace MarkTrace.ProfileEval.Base

variable (P : Base)
def a0 (T : Term) :=
  T.a*P.c^2 + (T.b+P.h*T.y)*P.l^2 + (T.c+P.h*T.t)*E P.h P.b P.z

def a1 (x y z : ℝ) (T : Term) :=
  (T.b+P.h*T.y)*(2*P.l*x)+(T.c+P.h*T.t)*P.delta y z

def b0 (T : Term) :=
  T.x*P.c*P.l + T.y*t P.h P.z*P.l^2 + T.z*E P.h P.b P.z*P.l +
  T.t*E P.h P.b P.z*q P.h P.z

def b1 (x y z : ℝ) (T : Term) :=
  T.x*P.c*x+T.y*((1-2*P.h)*z*P.l^2+t P.h P.z*(2*P.l*x))+
  T.z*((-2*P.z*(1-2*P.h)*z)*P.l+E P.h P.b P.z*(x+P.l*y))+
  T.t*(P.delta y z*q P.h P.z+E P.h P.b P.z*((1-P.h)*z))

lemma automatic (x y z : ℝ) (T : Term) :
    P.Rate x y z T (P.a0 T) (P.a1 x y z T) (P.b0 T) (P.b1 x y z T) := by
  have he : At (fun r => (1+r*y)^2*E P.h P.b (P.z+r*z)) (E P.h P.b P.z) (P.delta y z) :=
    ⟨by simp,P.move y z⟩
  have hp := At.straight P.l x
  have hq := At.straight 1 y
  have hr := At.straight P.z z
  constructor
  · have A := (((At.fixed (T.a*P.c^2)).add
      (hp.sq.scale (T.b+P.h*T.y))).add (he.scale (T.c+P.h*T.t)))
    apply At.cast (A.congr ?_) ?_ ?_
    · intro r;unfold m μ;ring
    · rfl
    · unfold a1;ring
  · have hu := ((At.fixed (1-P.b)).sub (hr.sq.scale (1-2*P.h)))
    have A := ((((hp.scale (T.x*P.c)).add
      (((hr.scale (1-2*P.h)).mul hp.sq).scale T.y)).add
      ((hu.mul (hp.mul hq)).scale T.z)).add
      ((he.mul (hr.scale (1-P.h))).scale T.t))
    apply At.cast (A.congr ?_) ?_ ?_
    · intro r;unfold n ν t q E;ring
    · unfold b0 t q E;ring
    · unfold b1 t q E;ring

lemma freeze (x y z a b c d : ℝ) (T : Term)
    (ha : P.a0 T = a) (hb : P.a1 x y z T = b)
    (hc : P.b0 T = c) (hd : P.b1 x y z T = d) : P.Rate x y z T a b c d := by
  rw [← ha,← hb,← hc,← hd]
  exact P.automatic x y z T

def rowU := (⟨0,1/P.l^2,0,0,0,0,0⟩ : Term)
def rowA (w : ℝ) := Term.times (1/w^2)
  ⟨P.b*P.h/P.c^2,P.z^2/(4*P.l^2),0,P.b*t P.h P.z/(P.c*P.l),
   -P.h*P.z^2/P.l^2,-P.z/P.l,1⟩
def rowJ (w : ℝ) := Term.times (1/w)
  ⟨0,-P.z/(2*P.l^2),0,P.b/(P.c*P.l),P.z/P.l^2,1/P.l,0⟩

lemma rateU (x y z : ℝ) :
    P.Rate x y z P.rowU 1 (2*(x/P.l)) 0 0 := by
  have hl := P.hl
  apply P.freeze <;> simp [a0,a1,b0,b1,rowU,hl.ne']
  field_simp

lemma rateZ (x y z : ℝ) (K : Device)
    (hk : K.α*P.c^2+K.β*P.l^2+K.γ*E P.h P.b P.z=1) :
    P.Rate x y z K.Z 1 (P.a1 x y z K.Z) 0 0 := by
  apply P.freeze <;> simp [a0,a1,b0,b1,Device.Z,hk]

def j0 (w : ℝ) := -t P.h P.z/(2*w)
def j (w x : ℝ) := -t P.h P.z*(x/P.l)/w
def l1 (w x y z : ℝ) :=
  ((1+P.z*t P.h P.z)*(x/P.l)+E P.h P.b P.z*y-P.z*((1-2*P.h)*z))/w

lemma rateJ {w : ℝ} (hw : 0 < w) (x y z : ℝ) :
    P.Rate x y z (P.rowJ w) (P.j0 w) (P.j w x) (1/w) (P.l1 w x y z) := by
  have hl := P.hl
  have hc := P.hc
  apply P.freeze <;>
    simp only [rowJ,Term.times,a0,a1,b0,b1,j0,j,l1,delta,t,E,
      mul_zero,zero_mul,add_zero,zero_add] <;>
    field_simp <;> ring

lemma rateA {w : ℝ} (hw : 0 < w) (hs : w^2=P.h+(t P.h P.z)^2/4) (x y z : ℝ) :
    P.Rate x y z (P.rowA w) 1
      (2*P.j0 w*P.j w x+2*P.h*(1/w)*P.l1 w x y z-2*(x/P.l))
      0 (2*(1/w)*P.j w x-2*P.j0 w*P.l1 w x y z+(1/w)^2*((1-2*P.h)*z)) := by
  have hl := P.hl
  have hc := P.hc
  have hb := P.hb
  unfold t at hs
  apply P.freeze <;>
    simp only [rowA,Term.times,a0,a1,b0,b1,j0,j,l1,delta,t,q,E,
      mul_zero,mul_one,zero_add] <;>
    field_simp <;> (try rw [hs])
  · ring
  · ring
  · linear_combination -P.z * hb
  · linear_combination (P.l*z-2*P.z*x) * hb

end MarkTrace.ProfileEval.Base
end

noncomputable section
namespace MarkTrace.ProfileEval.Base

variable {P : Base} {x y z j q a b r s d : ℝ} {K : Device}

structure Rates (P : Base) (x y z : ℝ) (K : Device) (j q a b r s d : ℝ) : Prop where
  norm : j^2+P.h*q^2=1
  U : P.Rate x y z K.U 1 r 0 0
  Z : P.Rate x y z K.Z 1 s 0 0
  J : P.Rate x y z K.J j a q b
  A : P.Rate x y z K.A 1 (2*j*a+2*P.h*q*b-r) 0 (2*q*a-2*j*b+q^2*d)

namespace Rates
variable (H : P.Rates x y z K j q a b r s d) (C : Tariff)
include H

set_option maxHeartbeats 850000 in
lemma localAt (ε : ℝ) :
    At (fun i => P.h * expand (C.localTerms K ε) (P.curve x y z i) (1/P.h))
      (-ε*j/2) (ε/4*(P.h*q^3*d-j*(r+3*s))) := by
  have m := H.A.sub H.Z
  have n := H.U.sub H.Z
  have A := (m.pair m).scale C.A
  have B := (n.pair n).scale C.B
  have D := (m.pair n).scale C.C
  have E := (H.U.pair H.A).scale C.D
  have F := (H.J.pair H.J).scale (-C.D)
  have L := (H.J.pair (H.A.sub (H.Z.scale 3))).scale (ε/4)
  have g := A.add (B.add (D.add (E.add (F.add L))))
  apply At.cast (g.congr ?_) ?_ ?_
  · intro i
    simp only [expand,Tariff.localTerms,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero]
    ring
  · linear_combination -C.D * H.norm
  · linear_combination ε*a/2 * H.norm

lemma lowAt {m : ℝ} (hm : 2*m-1/P.h=j/P.h) :
    At (fun i => C.low K (1/P.h) m (P.curve x y z i)) 0 (q^3*d/4) := by
  have p := H.localAt C 1
  have v := (H.U.pair ((H.Z.scale 3).sub H.U)).scale (j/4)
  have hh := P.hh
  have g := (p.add v).scale (1/P.h)
  apply At.cast (g.congr ?_) ?_ ?_
  · intro i
    unfold Tariff.low
    rw [hm]
    field_simp
  · ring
  · field_simp
    ring

lemma highAt {m : ℝ} (hm : 2*m-1/P.h=j/P.h) :
    At (fun i => C.high K (1/P.h) m (P.curve x y z i)) 0 (-q^3*d/4) := by
  have p := H.localAt C (-1)
  have v := (H.Z.pair (H.Z.add H.U)).scale (-j/4)
  have hh := P.hh
  have g := (p.add v).scale (1/P.h)
  apply At.cast (g.congr ?_) ?_ ?_
  · intro i
    unfold Tariff.high
    rw [show 1/P.h - 2*m = -(j/P.h) by linarith]
    field_simp
  · ring
  · field_simp
    ring

end Rates

structure Compatible (P : Base) (K : Device) (w : ℝ) : Prop where
  hw : 0 < w
  hs : w^2=P.h+(t P.h P.z)^2/4
  U : K.U = P.rowU
  A : K.A = P.rowA w
  J : K.J = P.rowJ w
  Z : K.α*P.c^2+K.β*P.l^2+K.γ*E P.h P.b P.z=1

namespace Compatible
variable {w : ℝ} (L : P.Compatible K w)
include L
lemma rates (x y z : ℝ) :
    P.Rates x y z K (P.j0 w) (1/w) (P.j w x) (P.l1 w x y z)
      (2*(x/P.l)) (P.a1 x y z K.Z) ((1-2*P.h)*z) := by
  constructor
  · unfold j0
    have hw := L.hw
    field_simp
    linarith [L.hs]
  · rw [L.U]
    exact P.rateU x y z
  · exact P.rateZ x y z K L.Z
  · rw [L.J]
    exact P.rateJ L.hw x y z
  · rw [L.A]
    exact P.rateA L.hw L.hs x y z

end Compatible

end MarkTrace.ProfileEval.Base
end

noncomputable section
namespace MarkTrace.ProfileEval.Base

lemma eta (P : Base) : (1+P.b)*(1-P.h)=1 := by linear_combination -P.hb

lemma eta_pos (P : Base) : 0 < 1+P.b := by
  apply pos_of_mul_pos_left _ (sub_nonneg.mpr P.he.le)
  rw [P.eta]
  norm_num

structure Data (P : Base) where
  w : ℝ
  hw : 0 < w
  hs : w^2=P.h+(t P.h P.z)^2/4

namespace Data

variable {P : Base} (D : P.Data)
def spec : SliceCubic.Spec :=
  { h := P.h
    η := 1+P.b
    H := P.z/2
    t := t P.h P.z
    w := D.w
    ρ := P.l
    c := P.c
    L := Real.sqrt P.h / (8*P.c*D.w)
    hη := P.eta_pos.le
    hH := by unfold t; linear_combination P.z * P.eta
    hw := D.hw
    hρ := P.hl
    hc := P.hc
    hL := by have := P.hc;have := D.hw;positivity }

def device : Device :=
  { D := D.spec
    α := P.h/(50*P.c^2*D.w^2)
    β := (t P.h P.z)^2/(4*D.w^2*P.l^2)
    γ := 49*P.h/(50*D.w^2*E P.h P.b P.z)
    hα := by
      dsimp [spec]
      have hc := P.hc
      have hw := D.hw
      rw [div_pow,Real.sq_sqrt P.hh.le]
      field_simp
      nlinarith [P.hh]
    hβ := by have := P.hl;have := D.hw;positivity
    hγ := by have := P.hE;have := D.hw;have := P.hh;positivity }

theorem compatible : Compatible P D.device D.w := by
  have hc := P.hc
  have hl := P.hl
  have hw := D.hw
  have he := P.hE
  refine ⟨hw,D.hs,rfl,?_,?_,?_⟩
  · unfold Device.A
    simp only [device,spec,rowA]
    apply congrArg (Term.times (1/D.w^2))
    rw [Term.mk.injEq]
    refine ⟨?_,?_,rfl,?_,?_,?_,rfl⟩
    · field_simp
      linear_combination P.h * P.hb
    · ring
    · field_simp
      linear_combination t P.h P.z * P.hb
    · unfold t
      field_simp
      linear_combination 4*P.h * P.z^2 * P.hb
    · ring
  · unfold Device.J
    simp only [device,spec,rowJ]
    apply congrArg (Term.times (1/D.w))
    rw [Term.mk.injEq]
    refine ⟨rfl,?_,rfl,?_,?_,rfl,rfl⟩
    · ring
    · field_simp
      linear_combination P.hb
    · unfold t
      field_simp
      linear_combination -2*P.z * P.hb
  · dsimp [device]
    field_simp
    linarith [D.hs]

lemma valid {N : ℕ} (hn : (N:ℝ) = 1/P.h) (C : Tariff) {a b : ℝ}
    (ha : 2*a ≤ N) (hb : 0 ≤ b) :
    Chart.Valid ⟨D.device,C,a,b⟩ N := by
  refine ⟨?_,ha,hb⟩
  dsimp [device,spec]
  rw [hn]
  have hh := P.hh
  field_simp
  linear_combination -P.hb

end Data
end MarkTrace.ProfileEval.Base
end

noncomputable section
namespace MarkTrace.ProfileEval.Base

open Pivot

def AtShape (P : Base) (N k : ℕ) (L Q : ℝ) :=
  ∀ x y z, At (fun r => axisGap N k L (P.curve x y z r)) 0 (Q*((1-2*P.h)*z))

structure PivotTest (P : Base) (T : Form) where
  X : Pivot.Matrix
  Y : Pivot.Matrix
  r : ℝ
  s : ℝ
  a : ℝ
  b : ℝ
  hx : X.Good
  hy : Y.Good
  hr : 0 ≤ r
  hs : 0 ≤ s
  coeff : ∀ i < 23, ¬ omitted i →
      T (atom i) = restore P.marks (1/P.h) a b
        (blend P.marks P.h (1/P.h) X Y r s) (atom i)
  pin0 : T (atom 0) = blend P.marks P.h (1/P.h) X Y r s (atom 0)
  pin1 : T (atom 1) = blend P.marks P.h (1/P.h) X Y r s (atom 1)

lemma sign {P : Base} {T : Form} (M : P.PivotTest T) (ht : Columnar T) (hm : P.flat T) :
    SignedBy (1/P.h) T :=
  P.checked M.hx M.hy M.hr M.hs ht hm M.coeff M.pin0 M.pin1

namespace Data

variable {P : Base} {N k : ℕ} {L Q m : ℝ} (D : P.Data) (C : Tariff)

def left (m Q : ℝ) : Chart := ⟨D.device,C,m,4*D.w^3*Q⟩
def right (m Q : ℝ) : Chart := ⟨D.device,C,m,-4*D.w^3*Q⟩

theorem left_signed (hn : (N:ℝ)=1/P.h) (hm : 2*m-1/P.h=P.j0 D.w/P.h)
    (hg : P.AtShape N k L Q)
    (test : P.PivotTest ((D.left C m Q).left N k L)) :
    SignedBy N ((D.left C m Q).left N k L) := by
  rw [hn]
  apply sign test (Chart.left_cols _ _ _ _)
  intro x y z
  have cost := (D.compatible.rates x y z).lowAt C hm
  have H := (hg x y z).sub (cost.scale (4*D.w^3*Q))
  have hw := D.hw
  unfold Chart.left left
  dsimp only
  rw [hn]
  constructor
  · exact H.val.trans (by ring)
  · apply H.rate.congr_deriv
    field_simp
    ring

theorem right_signed (hn : (N:ℝ)=1/P.h) (hm : 2*m-1/P.h=P.j0 D.w/P.h)
    (hg : P.AtShape N k L Q)
    (test : P.PivotTest ((D.right C m Q).right N k L)) :
    SignedBy N ((D.right C m Q).right N k L) := by
  rw [hn]
  apply sign test (Chart.right_cols _ _ _ _)
  intro x y z
  have cost := (D.compatible.rates x y z).highAt C hm
  have H := (hg x y z).sub (cost.scale (-4*D.w^3*Q))
  have hw := D.hw
  unfold Chart.right right
  dsimp only
  rw [hn]
  constructor
  · exact H.val.trans (by ring)
  · apply H.rate.congr_deriv
    field_simp
    ring

end Data
end MarkTrace.ProfileEval.Base
end

/-! The physical realization of the 23-coordinate trial. A population
with centered coordinate a and a²=h+t a is sufficient. -/

noncomputable section
namespace MarkTrace.ProfileEval
open Finset SliceMoments

structure Cloud (P : Base) (ι : Type) [Fintype ι] where
  a : ι → ℝ
  nh : (Fintype.card ι:ℝ)*P.h = 1
  zero : ∑ i, a i = 0
  square : ∀ i, a i^2 = P.h+t P.h P.z*a i

namespace Cloud
variable {P : Base} {ι : Type} [Fintype ι] (X : Cloud P ι)

lemma sq : ∑ i, X.a i^2 = 1 := by
  simp only [X.square,sum_add_distrib,← mul_sum,X.zero,mul_zero,add_zero,sum_const,card_univ,
    nsmul_eq_mul,X.nh]
lemma cube : ∑ i, X.a i^3 = t P.h P.z := by
  have e (i : ι) : X.a i^3 = P.h*X.a i + t P.h P.z*X.a i^2 := by
    linear_combination X.a i * X.square i
  simp only [e,sum_add_distrib,← mul_sum,X.zero,X.sq,mul_zero,zero_add,mul_one]
lemma quart : ∑ i, X.a i^4 = P.h + t P.h P.z ^ 2 := by
  have e (i : ι) : X.a i^4 = P.h*X.a i^2 + t P.h P.z*X.a i^3 := by
    linear_combination X.a i ^ 2 * X.square i
  simp only [e,sum_add_distrib,← mul_sum,X.cube,X.sq,mul_one,pow_two (t P.h P.z)]

def F (i j : ι) := X.a i*X.a j + P.h*P.z*(X.a i+X.a j) + P.h*P.b
def B [DecidableEq ι] : ι → ι → ℝ := off X.F
def M (i : ι) := P.b+P.z*X.a i
def R (i : ι) := E P.h P.b P.z*(P.h+q P.h P.z*X.a i)
def J (i j : ι) := P.h*P.b*E P.h P.b P.z + A P.h P.b P.z*q P.h P.z*(X.a i+X.a j)
def G [DecidableEq ι] (i j : ι) := ∑ k, X.B i k * X.B j k

lemma diag (i : ι) : X.F i i = X.M i := by
  have h := X.square i
  unfold t at h
  unfold F M
  linear_combination h + P.hb

lemma linear (i j : ι) :
    X.F i j = (X.a i+P.h*P.z)*X.a j+P.h*X.M i := by unfold F M;ring

lemma fs (i : ι) : ∑ j, X.F i j = X.M i := by
  simp only [X.linear i,sum_add_distrib,← mul_sum,X.zero,mul_zero,zero_add,sum_const,card_univ,
    nsmul_eq_mul,← mul_assoc]
  rw [mul_comm P.h,X.nh,one_mul]

lemma dot (i : ι) :
    ∑ j, X.F i j * X.a j = X.a i + P.h*P.z := by
  simp only [X.linear i,add_mul, mul_assoc,← pow_two, sum_add_distrib,← mul_sum,
    X.sq,X.zero,mul_zero,mul_one,add_zero]

lemma ff (i j : ι) :
    ∑ k, X.F i k * X.F j k =
    (X.a i+P.h*P.z)*(X.a j+P.h*P.z)+P.h*X.M i*X.M j := by
  conv_lhs =>
    enter [2,k]
    rw [X.linear i k,add_mul,mul_assoc,mul_comm (X.a k)]
  rw [sum_add_distrib,← mul_sum,← mul_sum,X.dot,X.fs]

lemma fsq (i j : ι) :
    X.F i j ^ 2 = u P.h P.b P.z*X.F i j + X.J i j := by
  have hi := X.square i
  have hj := X.square j
  unfold t at hi hj
  unfold F J u q A E
  linear_combination
    (X.a j+P.h*P.z)^2 * hi + (X.a i*P.z+P.h^2*P.z^2+P.h)*hj +
      (X.a i*P.z+X.a j*P.z-P.b*P.h+2*P.h^2*P.z^2+P.h)*P.hb

variable [DecidableEq ι]
lemma hollow : Hollow X.B := by
  constructor
  · intro i;simp [B,off]
  · intro i j
    by_cases h : i=j
    · rw [h]
    · simp only [B,off,h,Ne.symm h,if_false,F]
      ring

lemma center (i : ι) : ∑ j, X.B i j = 0 := by
  unfold B
  rw [off_sum _ (mem_univ _),X.fs,X.diag,sub_self]

lemma eigen (i : ι) : ∑ j, X.B i j*X.a j = E P.h P.b P.z*X.a i := by
  have h (j : ι) : X.B i j * X.a j = off (fun a b => X.F a b * X.a b) i j := by
    by_cases he : i = j <;> simp [B,off,he]
  simp only [h]
  rw [off_sum _ (mem_univ _),X.dot,X.diag]
  have hi := X.square i
  unfold t at hi
  unfold M E
  linear_combination -P.z * hi

lemma row (i : ι) : ∑ j, X.B i j^2 = X.R i := by
  have h (j : ι) : X.B i j ^ 2 = off (fun a b => X.F a b * X.F a b) i j := by
    by_cases he : i = j <;> simp [B,off,he,pow_two]
  simp only [h]
  rw [off_sum _ (mem_univ _),X.ff,X.diag]
  have hi := X.square i
  unfold t at hi
  unfold M R q E
  linear_combination (P.h*P.z^2-P.z^2+1)*hi+(X.a i*P.z+P.b)*P.hb

lemma Gdiag (i : ι) : X.G i i = X.R i := by
  unfold G
  simpa only [pow_two] using X.row i

lemma Goff {i j : ι} (hij : i ≠ j) :
    X.G i j = g P.h P.b P.z*X.F i j - X.J i j := by
  have h (k : ι) : X.B i k * X.B j k =
      X.F i k*X.F j k - (if k=i then X.F i i*X.F j i else 0) -
      (if k=j then X.F i j*X.F j j else 0) := by
    by_cases hi : k=i
    · subst k;simp [B,off,hij]
    by_cases hj : k=j
    · subst k;simp [B,off,hij,hi]
    simp [B,off,hi,Ne.symm hi,hj,Ne.symm hj]
  have hf : X.F j i = X.F i j := by unfold F;ring
  unfold G
  simp only [h,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,X.ff,X.diag,hf]
  have hi := X.square i
  have hj := X.square j
  unfold t at hi hj
  unfold M J E A q g F
  linear_combination
    (-P.z*(X.a j+P.h*P.z))*hi+(-P.z*(X.a i+P.h*P.z))*hj -
    P.z*(X.a i+X.a j+P.h*P.z)*P.hb

omit [DecidableEq ι] in
lemma sr : ∑ i, X.R i = E P.h P.b P.z := by
  simp only [R,← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    X.zero,mul_zero,X.nh,add_zero,mul_one]

omit [DecidableEq ι] in
lemma ar : ∑ i, X.a i*X.R i = E P.h P.b P.z*q P.h P.z := by
  have r (i : ι) : X.a i * X.R i =
      E P.h P.b P.z*(P.h*X.a i + q P.h P.z*X.a i^2) := by unfold R;ring
  simp only [r,← mul_sum,sum_add_distrib,X.zero,X.sq,mul_zero,mul_one,zero_add]

omit [DecidableEq ι] in
lemma ar2 : ∑ i, X.a i^2*X.R i = E P.h P.b P.z*(P.h+t P.h P.z*q P.h P.z) := by
  simp only [X.square,add_mul,mul_assoc,sum_add_distrib,← mul_sum,X.ar,X.sr]
  ring

omit [DecidableEq ι] in
lemma sr2 : ∑ i, X.R i^2 = E P.h P.b P.z^2*(P.h+q P.h P.z^2) := by
  have h (i : ι) : X.R i^2 =
      E P.h P.b P.z*(P.h*X.R i+q P.h P.z*(X.a i*X.R i)) := by unfold R;ring
  simp only [h,← mul_sum,sum_add_distrib,X.ar,X.sr]
  ring

lemma mixed (i j : ι) : X.B i j^2 =
    u P.h P.b P.z * X.B i j + off X.J i j := by
  by_cases e : i=j
  · subst j;simp [B,off]
  · simp only [B,off,e,if_false,X.fsq]

lemma BG (i j : ι) : X.G i j =
     (g P.h P.b P.z+u P.h P.b P.z)*X.B i j - X.B i j^2 +
       (if i=j then X.R i else 0) := by
  by_cases h : i=j
  · subst j;simp [X.Gdiag,X.hollow.diag]
  · rw [X.Goff h,if_neg h]
    simp only [B,off,h,if_false,X.fsq]
    ring

lemma JB (i : ι) :
    ∑ j, X.B i j*X.J i j =
      A P.h P.b P.z*q P.h P.z*E P.h P.b P.z*X.a i := by
  have h (j : ι) : X.B i j * X.J i j =
      (P.h*P.b*E P.h P.b P.z+A P.h P.b P.z*q P.h P.z*X.a i)*X.B i j +
      A P.h P.b P.z*q P.h P.z*(X.B i j*X.a j) := by unfold J;ring
  simp only [h,sum_add_distrib,← mul_sum,X.center,X.eigen,mul_zero,zero_add]
  ring

lemma b3 (i : ι) :
    ∑ j, X.B i j^3 = u P.h P.b P.z*X.R i +
    A P.h P.b P.z*q P.h P.z*E P.h P.b P.z*X.a i := by
  have h (j : ι) : X.B i j^3 = u P.h P.b P.z*X.B i j^2 + X.B i j*X.J i j := by
    by_cases e : i=j
    · subst j;simp [X.hollow.diag]
    · have hb := X.mixed i j
      rw [off,if_neg e] at hb
      linear_combination X.B i j * hb
  simp only [h,sum_add_distrib,← mul_sum,X.JB,X.row]

lemma third : ∑ i, ∑ j, X.B i j^3 = E P.h P.b P.z*u P.h P.b P.z := by
  simp only [X.b3,sum_add_distrib,← mul_sum,X.sr,X.zero,mul_zero,add_zero]
  ring

lemma third_a : ∑ i, X.a i*(∑ j, X.B i j^3) =
    E P.h P.b P.z*q P.h P.z*(u P.h P.b P.z + A P.h P.b P.z) := by
  let r := A P.h P.b P.z*q P.h P.z*E P.h P.b P.z
  have h (i : ι) : X.a i*(∑ j, X.B i j^3) =
      u P.h P.b P.z*(X.a i*X.R i)+r*X.a i^2 := by rw [X.b3];unfold r;ring
  simp only [h,sum_add_distrib,← mul_sum,X.ar,X.sq,mul_one]
  unfold r
  ring

lemma sm (i : ι) : ∑ j, X.B i j^2*X.a j =
    (u P.h P.b P.z*E P.h P.b P.z-P.h*P.b*E P.h P.b P.z)*X.a i+
    A P.h P.b P.z*q P.h P.z*(1-2*X.a i^2) := by
  have h (j : ι) : X.B i j^2*X.a j =
      u P.h P.b P.z*(X.B i j*X.a j) +
      off (fun x y => X.J x y * X.a y) i j := by
    by_cases he : i=j
    · subst j;simp [X.hollow.diag,off]
    · rw [X.mixed,off,off,if_neg he,if_neg he];ring
  have e (j : ι) : X.J i j * X.a j =
       (P.h*P.b*E P.h P.b P.z+A P.h P.b P.z*q P.h P.z*X.a i)*X.a j+
       A P.h P.b P.z*q P.h P.z*X.a j^2 := by unfold J; ring
  simp only [h,sum_add_distrib,← mul_sum,X.eigen]
  rw [off_sum _ (mem_univ _)]
  simp only [e,sum_add_distrib,← mul_sum,X.zero,X.sq]
  ring

lemma second_a : ∑ i, X.a i*(∑ j, X.B i j^2 * X.a j) =
    E P.h P.b P.z*(P.h+t P.h P.z*q P.h P.z-P.h*E P.h P.b P.z) := by
  have h (i : ι) : X.a i*(∑ j, X.B i j^2 * X.a j) =
      (u P.h P.b P.z*E P.h P.b P.z-P.h*P.b*E P.h P.b P.z)*X.a i^2+
      A P.h P.b P.z*q P.h P.z*(X.a i-2*X.a i^3) := by rw [X.sm]; ring
  simp only [h,sum_add_distrib,← mul_sum,X.sq,sum_sub_distrib,X.zero,X.cube]
  unfold E t q u A
  linear_combination (-2*P.z^2*(P.h-1))*P.hb

lemma fourth : ∑ i, ∑ j, X.B i j^4 =
    E P.h P.b P.z*(u P.h P.b P.z^2+D P.h P.b P.z) := by
  let f := fun i j => X.a i*X.B i j^2
  have h (i j : ι) : X.B i j^4 =
      u P.h P.b P.z*X.B i j^3+P.h*P.b*E P.h P.b P.z*X.B i j^2+
      A P.h P.b P.z*q P.h P.z*(f i j+f j i) := by
    unfold f
    rw [X.hollow.symm j i]
    by_cases he : i=j
    · subst j;simp [X.hollow.diag]
    · have hm := X.mixed i j
      rw [off,if_neg he] at hm
      unfold J at hm
      linear_combination X.B i j ^ 2 * hm
  have hf : ∑ i, ∑ j, f i j = E P.h P.b P.z*q P.h P.z := by
    unfold f
    simp only [← mul_sum,X.row,X.ar]
  simp only [h,sum_add_distrib,← mul_sum,X.third,X.row,X.sr,hf]
  rw [sum_comm (f:=fun i j => f j i),hf]
  unfold D
  ring

lemma bs (i : ι) : ∑ j, X.B i j * X.G i j =
     (g P.h P.b P.z+u P.h P.b P.z)*X.R i - ∑ j, X.B i j^3 := by
  have h (j : ι) : X.B i j * X.G i j =
      (g P.h P.b P.z+u P.h P.b P.z)*X.B i j^2-X.B i j^3 := by
    rw [X.BG]
    split
    · subst j;simp [X.hollow.diag]
    · ring
  simp only [h,sum_sub_distrib,← mul_sum,X.row]

lemma bss : ∑ i, ∑ j, X.B i j*X.G i j = E P.h P.b P.z*g P.h P.b P.z := by
  simp only [X.bs,sum_sub_distrib,← mul_sum,X.sr,X.third]
  ring

lemma bas : ∑ i, X.a i*(∑ j, X.B i j*X.G i j) =
    E P.h P.b P.z*q P.h P.z*(g P.h P.b P.z-A P.h P.b P.z) := by
  have h (i : ι) : X.a i*(∑ j, X.B i j*X.G i j) =
      (g P.h P.b P.z+u P.h P.b P.z)*(X.a i*X.R i)-X.a i*(∑ j, X.B i j^3) := by
    rw [X.bs];ring
  simp only [h,sum_sub_distrib,← mul_sum,X.ar,X.third_a]
  ring

lemma bst : ∑ i, ∑ j, X.B i j^2 * X.G i j =
    E P.h P.b P.z*(g P.h P.b P.z*u P.h P.b P.z-D P.h P.b P.z) := by
  have h (i j : ι) : X.B i j^2 * X.G i j =
      (g P.h P.b P.z+u P.h P.b P.z)*X.B i j^3-X.B i j^4 := by
    rw [X.BG]
    split
    · subst j;simp [X.hollow.diag]
    · ring
  simp only [h,sum_sub_distrib,← mul_sum,X.third,X.fourth]
  ring

lemma gsum : ∑ i, ∑ j, X.G i j^2 =
    E P.h P.b P.z*((g P.h P.b P.z)^2+
      E P.h P.b P.z*(P.h+q P.h P.z^2)+D P.h P.b P.z) := by
  have h (i j : ι) : X.G i j ^ 2 =
      (g P.h P.b P.z+u P.h P.b P.z)*(X.B i j*X.G i j) -
      X.B i j^2*X.G i j + (if i=j then X.R i^2 else 0) := by
    by_cases h : i=j
    · subst j;simp [X.Gdiag,X.hollow.diag]
    · rw [if_neg h]
      have hb := X.BG i j
      rw [if_neg h] at hb
      linear_combination X.G i j * hb
  simp only [h,sum_add_distrib,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum,
    X.bss,X.bst,X.sr2]
  ring

end Cloud
end MarkTrace.ProfileEval
end

noncomputable section
namespace MarkTrace.ProfileEval
open Finset SliceMoments

namespace Cloud
variable {P : Base} {ι : Type} [Fintype ι] [DecidableEq ι] (X : Cloud P ι)

def field : MarkTrace.Field ι :=
  { c := P.c
    u := fun i => P.l*X.a i
    B := X.B
    zero := by rw [← mul_sum,X.zero,mul_zero]
    hollow := X.hollow
    center := X.center }

lemma fu : X.field.U = P.l^2 := by
  change ∑ i, (P.l*X.a i)^2 = P.l^2
  simp only [mul_pow,← mul_sum,X.sq,mul_one]

lemma fsField : X.field.S = E P.h P.b P.z := by
  change (∑ i, ∑ j, X.B i j^2) = _
  simp only [X.row,X.sr]

lemma fv (i : ι) : X.field.v i = (P.l*E P.h P.b P.z)*X.a i := by
  change ∑ j, X.B i j*(P.l*X.a j) = _
  simp only [mul_left_comm (X.B i _) P.l,← mul_sum,X.eigen]
  ring

lemma fr (i : ι) : X.field.R i = X.R i := X.row i

set_option maxHeartbeats 750000 in
theorem graph (i : ℕ) (hi : i < 23) :
    X.field.graph i = model P.h P.b P.z P.c P.l 1 i := by
  have h₅ (i : ι) : P.l*X.a i * X.R i = P.l*(X.a i*X.R i) := mul_assoc _ _ _
  have h₆ (i : ι) :
      P.l*E P.h P.b P.z*X.a i * X.R i = P.l*E P.h P.b P.z*(X.a i*X.R i) :=
    mul_assoc _ _ _
  have h₇ (i : ι) : (P.l*X.a i)^2 * X.R i = P.l^2*(X.a i^2*X.R i) := by ring
  have h₉ (i : ι) :
      P.l*X.a i * (P.l*E P.h P.b P.z*X.a i) = P.l^2*E P.h P.b P.z*X.a i^2 := by ring
  have h₁₁ (i j : ι) :
      P.l*X.a i*X.B i j * X.G i j = P.l*(X.a i*(X.B i j*X.G i j)) := by ring
  have h₁₄ (i : ι) :
      (P.l*X.a i)^2*(P.l*E P.h P.b P.z*X.a i) =
      P.l^3*E P.h P.b P.z*X.a i^3 := by ring
  have h₁₉ (i j : ι) :
      P.l*X.a i*X.B i j^3 = P.l*(X.a i*X.B i j^3) := by ring
  have h₂₀ (i j : ι) :
      P.l*X.a i*(P.l*X.a j)*X.B i j^2 = P.l^2*(X.a i*(X.B i j^2*X.a j)) := by ring
  have c : X.field.c = P.c := rfl
  have w (i : ι) : X.field.u i = P.l * X.a i := rfl
  have b (i j : ι) : X.field.B i j = X.B i j := rfl
  have v (i j : ι) : X.field.g i j = X.G i j := rfl
  interval_cases i <;> simp only [MarkTrace.Field.graph,model,c,w,b,v,X.fu,X.fsField,X.fr,X.fv,
    one_pow,mul_one,one_mul] 
  all_goals first
    | (rw [X.sr2])
    | (rw [X.bss])
    | (rw [X.gsum])
    | (rw [X.bst])
    | (rw [X.third])
    | (rw [X.fourth])
    | skip
  all_goals try simp only [h₅,h₆,h₇,h₉,h₁₁,h₁₄,h₁₉,h₂₀]
  all_goals try simp only [mul_pow,← mul_sum,
    X.ar,X.ar2,X.sq,X.bas,X.cube,X.third_a,X.second_a,X.quart]
  all_goals ring

lemma restricted (W : Finset ι) :
    ∑ i ∈ W, ∑ j ∈ W, X.B i j =
      (∑ i ∈ W, X.a i)^2-(1-2*W.card*P.h)*P.z*(∑ i ∈ W, X.a i)+
      P.b*W.card*(W.card*P.h-1) := by
  let s := ∑ i ∈ W, X.a i
  have e (i : ι) (hi : i ∈ W) : ∑ j ∈ W, X.B i j =
      (X.a i + P.h*P.z)*s + (W.card*P.h-1)*X.M i := by
    unfold B
    rw [off_sum _ hi,X.diag]
    simp only [X.linear i,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    unfold s
    ring
  rw [sum_congr rfl e,sum_add_distrib,← sum_mul,← mul_sum]
  simp only [M,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  unfold s
  ring

def value (P : Base) (k X : ℝ) :=
  P.c + X * (P.l + X - 2*(1-2*k*P.h)*P.z)+4*P.b*k*(k*P.h-1)

lemma on_slice (W : Finset ι) :
    SliceMoments.score 0 P.c X.field.u X.B W =
      value P W.card (2 * ∑ i ∈ W, X.a i) := by
  unfold SliceMoments.score
  simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,
    SliceMoments.L_zero,SliceMoments.Q_zero,X.restricted]
  change P.c + (2 * ∑ i ∈ W, P.l*X.a i) + _ = _
  rw [← mul_sum]
  unfold value
  ring

lemma lifted (N k : ℕ) (L : ℝ) :
    axisGap N k L X.field.graph = axisGap N k L (model P.h P.b P.z P.c P.l 1) := by
  rw [Chart.axis N k L X.field.graph,Chart.axis N k L (model P.h P.b P.z P.c P.l 1)]
  refine sum_congr rfl fun i hi => ?_
  rw [X.graph _ (mem_range.mp hi)]

end Cloud
end MarkTrace.ProfileEval
end

noncomputable section
namespace MarkTrace.ProfileEval
open Finset SliceMoments
variable {P : Base} {N k s : ℕ}

structure Candidate (P : Base) (N s : ℕ) where
  M : ℝ
  hM : 0 < M
  hn : (N:ℝ)*P.h = 1
  hs : s ≤ N
  spread : s*(1-s*P.h)*M^2=1
  shape : t P.h P.z=(1-2*s*P.h)*M

namespace Candidate
variable (D : Candidate P N s)

def alpha (A : Finset (Fin N)) (i : Fin N) :=
  (if i ∈ A then D.M else 0)-D.M*s*P.h

lemma sum (A W : Finset (Fin N)) :
    ∑ i ∈ W, D.alpha A i = D.M*((W ∩ A).card-W.card*s*P.h) := by
  unfold alpha
  rw [sum_sub_distrib,← sum_filter,filter_mem_eq_inter,sum_const,sum_const]
  simp only [nsmul_eq_mul]
  ring

def population (A : Finset (Fin N)) (ha : A.card = s) : Cloud P (Fin N) :=
  { a := D.alpha A
    nh := by simpa only [Fintype.card_fin] using D.hn
    zero := by
      rw [D.sum,univ_inter,ha,card_univ,Fintype.card_fin]
      linear_combination -D.M*s*D.hn
    square := by
      intro i
      unfold alpha
      rw [D.shape]
      split <;> linear_combination P.h*D.spread }

def trial (k z : ℝ) := Cloud.value P k (2*D.M*(z-k*s*P.h))

lemma coordinates (k : ℝ) :
    ∃ a b c, ∀ z, D.trial k z = SliceGap.raw a b c z := by
  let u := -2*D.M*k*s*P.h
  refine ⟨D.trial k 0,4*D.M^2+2*D.M*(P.l+2*u-2*(1-2*k*P.h)*P.z),4*D.M^2,?_⟩
  intro z
  unfold trial u Cloud.value SliceGap.raw
  ring

lemma value_at (A : Finset (Fin N)) (ha : A.card=s) (W : Finset (Fin N)) :
    SliceMoments.score 0 P.c (D.population A ha).field.u (D.population A ha).field.B W =
        D.trial W.card (W∩A).card := by
  refine ((D.population A ha).on_slice W).trans ?_
  change Cloud.value P W.card (2*∑ i ∈ W, D.alpha A i) = _
  rw [D.sum]
  unfold trial
  ring

lemma realize (A : Finset (Fin N)) (ha : A.card=s) (k : ℕ) (hk : k ≤ N)
    {a b c : ℝ} (eq : ∀ z, D.trial k z = SliceGap.raw a b c z) (r : ℕ) :
    Plain.moment N k s a b c r 0 =
      (∑ W ∈ univ.powersetCard k,
        SliceMoments.score 0 P.c (D.population A ha).field.u (D.population A ha).field.B W ^ r) /
        (N.choose k : ℝ) := by
  have h := Plain.shape_moment (k:=k) A a b c r hk
  rw [ha] at h
  rw [← h]
  change (∑ W ∈ SliceGap.samples (Fin N) k, SliceGap.testShape A a b c W ^ r) /
    ((SliceGap.samples (Fin N) k).card : ℝ) = _
  unfold SliceGap.samples
  rw [card_powersetCard,card_univ,Fintype.card_fin]
  congr 1
  refine sum_congr rfl ?_
  intro W hw
  rw [D.value_at A ha W,(mem_powersetCard.mp hw).2,eq]
  rfl

lemma energy (F : Field (Fin N)) (hc : F.c = P.c) (hk : 4 ≤ k) (hn : 8 ≤ N)
    (hkn : k ≤ N) :
    0 < ∑ W ∈ univ.powersetCard k, SliceMoments.score 0 F.c F.u F.B W ^ 2 := by
  have H := (raw_moments 0 F.c hk (by simpa using hn) F.zero F.hollow F.center).1
  rw [H, Fintype.card_fin, moment2,hc]
  have h0 : 0 < pc N k 0 := by simpa [pc] using (Nat.cast_pos (α:=ℝ)).mpr (Nat.choose_pos hkn)
  have h1 : 0 ≤ pc N k 1 := by unfold pc;positivity
  have h2 : 0 ≤ pc N k 2 := by unfold pc;positivity
  have hp := P.hc
  positivity

theorem attained {L Q : ℝ} (hk : 4 ≤ k) (hn : 8 ≤ N) (hkn : k ≤ N)
    (hl : P.AtShape N k L Q)
    (hk' : 0 < D.trial k k) (hs' : 0 < D.trial k s) :
    Plain.Attains N k s L := by
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq (s:=(univ:Finset (Fin N))) (n:=s)
      (by simpa using D.hs)
  obtain ⟨a,b,c,hc⟩ := D.coordinates k
  refine ⟨D.hs,a,b,c,(hc k) ▸ hk',(hc s) ▸ hs',?_,?_⟩
  · rw [D.realize A ha k hkn hc 2]
    exact div_pos (energy (D.population A ha).field rfl hk hn hkn)
      ((Nat.cast_pos (α:=ℝ)).mpr (Nat.choose_pos hkn))
  · have val : axisGap N k L (model P.h P.b P.z P.c P.l 1) = 0 := by
      simpa only [Base.curve,zero_mul,mul_zero,add_zero] using (hl 0 0 0).val
    have h := (D.population A ha).lifted N k L
    rw [val] at h
    obtain ⟨he,hq⟩ := (D.population A ha).field.raw_graph hk (by simpa using hn)
    rw [Fintype.card_fin] at he hq
    rw [D.realize A ha k hkn hc 2,D.realize A ha k hkn hc 4,div_pow]
    rw [axisGap,den_avg,num_avg,← he,← hq] at h
    exact (sub_eq_zero.mp h).le

lemma moment_shape : D.M^2 = 4*P.h + t P.h P.z ^ 2 := by
  rw [D.shape]
  linear_combination 4*P.h*D.spread

lemma field_bound (hh : P.h < 1/2) : P.b ≤ 2*P.h := by
  have hp := P.hh
  apply le_of_mul_le_mul_right _ (show 0 < 1-P.h by linarith)
  linarith only [P.hb,mul_lt_mul_of_pos_right hh hp]

set_option maxHeartbeats 1400000 in
lemma endpoints (hk : 4 ≤ k) (hkn : 2*k ≤ N) (hs : 4 ≤ s) (hsn : 2*s ≤ N) :
    0 < D.trial k k ∧ 0 < D.trial k s := by
  have ks : (4:ℝ) ≤ k := by exact_mod_cast hk
  have ss : (4:ℝ) ≤ s := by exact_mod_cast hs
  have p := P.hh
  have w := D.hM
  have h₀ : 2*(k:ℝ) ≤ (N:ℝ) := by exact_mod_cast hkn
  have h₂ : (s:ℝ)*P.h ≤ 1/2 := by
    have h : 2*(s:ℝ) ≤ N := by exact_mod_cast hsn
    linarith only [mul_le_mul_of_nonneg_right h p.le,D.hn]
  have h₃ : (k:ℝ)*P.h ≤ 1/2 := by
    linarith only [mul_le_mul_of_nonneg_right h₀ p.le,D.hn]
  have hh : P.h < 1/2 := by linarith only [h₂,mul_le_mul_of_nonneg_right ss p.le]
  have b := field_bound hh
  have hM : 4*P.h ≤ D.M^2 := by linarith only [D.moment_shape,sq_nonneg (t P.h P.z)]
  have hM' : 1 ≤ s*D.M^2 := by
    have he := D.spread
    linarith only [he,show 0 ≤ (s:ℝ)^2*P.h*D.M^2 by positivity]
  have hz : P.z ≤ D.M := by
    apply le_of_mul_le_mul_left _ (show 0 < 1-2*P.h by linarith)
    rw [← show t P.h P.z = (1-2*P.h)*P.z from rfl,D.shape]
    gcongr
    linarith only [ss]
  have hz' : (1-2*k*P.h)*P.z ≤ D.M :=
    (mul_le_mul_of_nonneg_left hz (by linarith only [h₃])).trans (by linarith only [show 0 ≤ (k:ℝ)*P.h*D.M by positivity])
  have main {r X : ℝ} (hr : 4 ≤ r) (hx : D.M*r ≤ X)
      (hxx : 8*P.b*k*(1-k*P.h) ≤ X^2) : 0 < Cloud.value P k X := by
    have h0 : 0 < X := lt_of_lt_of_le (by positivity) hx
    have h1 : 4*((1-2*k*P.h)*P.z) ≤ X := by linarith only [hx,hz',mul_le_mul_of_nonneg_left hr w.le]
    unfold Cloud.value
    linarith only [hxx,P.hc,mul_pos P.hl h0,mul_le_mul_of_nonneg_right h1 h0.le]
  constructor
  · refine main ks ?_ ?_
    · have hhalf : (s:ℝ)*P.h ≤ 1/2 := h₂
      linarith only [mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 2*D.M*k by positivity)]
    · have hhalf : (s:ℝ)*P.h ≤ 1/2 := h₂
      have hl : D.M*k ≤ 2*D.M*(k-k*s*P.h) := by
        linarith only [mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 2*D.M*k by positivity)]
      calc
        _ ≤ 8*(2*P.h)*k*1 := by gcongr <;> linarith only [h₃,mul_nonneg (Nat.cast_nonneg k) p.le]
        _ ≤ 4*P.h*(k:ℝ)^2 := by
          linarith only [mul_le_mul_of_nonneg_left ks (show 0 ≤ 4*P.h*k by positivity)]
        _ ≤ D.M^2*(k:ℝ)^2 := by gcongr
        _ ≤ _ := by rw [← mul_pow];gcongr
  · refine main ss ?_ ?_
    · linarith only [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 2*D.M*s by positivity)]
    · have hl : D.M*s ≤ 2*D.M*(s-k*s*P.h) := by
        linarith only [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 2*D.M*s by positivity)]
      calc
        _ ≤ 8*(2*P.h)*k*(1-k*P.h) := by gcongr; linarith only [h₃]
        _ ≤ 4 := by linarith only [sq_nonneg (1-2*k*P.h)]
        _ ≤ (s:ℝ) := ss
        _ ≤ (D.M*s)^2 := by linarith only [mul_le_mul_of_nonneg_left hM' (show 0 ≤ (s:ℝ) by positivity)]
        _ ≤ _ := by gcongr

include D in
theorem ready {L Q : ℝ} (hk : 4 ≤ k) (hkn : 2*k ≤ N) (hs : 4 ≤ s) (hsn : 2*s ≤ N)
    (hl : P.AtShape N k L Q) : Plain.Attains N k s L := by
  have he := D.endpoints hk hkn hs hsn
  exact D.attained hk (by omega) (by omega) hl he.1 he.2

end Candidate
end MarkTrace.ProfileEval
end

noncomputable section
namespace MarkTrace.ProfileEval

open Set
variable {P : Base} {N k s : ℕ} {o ε B v : ℝ}

namespace Base.Data
variable (D : P.Data)

def integral (hn : (N:ℝ)=1/P.h) (hs : 2*s ≤ N)
    (ht : 2*(s:ℝ)-1/P.h=P.j0 D.w/P.h) : Candidate P N s := by
  have hw := D.hw
  have hp := P.hh
  have h : t P.h P.z=(1-2*s*P.h)*(2*D.w) := by
    unfold Base.j0 at ht
    field_simp at ht
    linarith only [ht]
  refine ⟨2*D.w,by positivity,?_,by omega,?_,h⟩
  · rw [hn]
    field_simp
  · apply mul_left_cancel₀ hp.ne'
    have g := D.hs
    rw [h] at g
    linear_combination g

theorem trial {L Q : ℝ} (hk : 4 ≤ k) (hkn : 2*k ≤ N) (hn : (N:ℝ)=1/P.h)
    (hs : 3 < (s:ℝ)) (hs' : 2*(s:ℝ) ≤ N)
    (ht : 2*(s:ℝ)-1/P.h=P.j0 D.w/P.h) (hl : P.AtShape N k L Q) :
    Plain.Attains N k s L := by
  have g : 2*s ≤ N := by exact_mod_cast hs'
  have e : 3 < s := by exact_mod_cast hs
  exact (D.integral hn g ht).ready hk hkn e g hl

end Base.Data
end MarkTrace.ProfileEval
end

/-!
The two endpoint checks concern reduced forms only. The common target
need not have the four contact equations at either endpoint.
-/
noncomputable section
namespace MarkTrace.ProfileEval.Base
open Pivot

structure Sample (P : Base) (F : Form) where
  W : Pivot.Matrix
  a : ℝ
  b : ℝ
  good : W.Good
  fits : ∀ i < 23, ¬ omitted i →
    F (atom i) = restore P.marks (1/P.h) a b
      (W.form P.marks P.h (1/P.h)) (atom i)
  zero : F (atom 0) = W.form P.marks P.h (1/P.h) (atom 0)
  one : F (atom 1) = W.form P.marks P.h (1/P.h) (atom 1)

variable {P : Base} {X Y Z : Form}

def Sample.combine {r s : ℝ} (A : P.Sample X) (B : P.Sample Y) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hv : ∀ z, Z z = r*X z + s*Y z) : P.PivotTest Z where
  X := A.W
  Y := B.W
  r := r
  s := s
  a := r*A.a + s*B.a
  b := r*A.b + s*B.b
  hx := A.good
  hy := B.good
  hr := hr
  hs := hs
  coeff := by
    intro i hi hn
    rw [hv, A.fits i hi hn, B.fits i hi hn]
    unfold restore blend
    ring
  pin0 := by rw [hv,A.zero,B.zero]; rfl
  pin1 := by rw [hv,A.one,B.one]; rfl

end MarkTrace.ProfileEval.Base
end

/- Stage one physical direction. The marked data supply only 19 rows.
   Exact contact is used after interpolating the two end matrices. -/
noncomputable section
namespace PriceRecovery
open MarkTrace MarkTrace.Pivot MarkTrace.ProfileEval
open OMA.R_mo_506044_R3_H1_R2_H2_R2

abbrev I := Classical.choose prices.exists

variable {n k : ℕ} {left mix : Bool} {h b m z c l w L Q d : ℝ}

def tariff (D : Device) (left mix : Bool) (n : ℕ) (m : ℝ) : Form :=
  if left then Tariff.low ⟨mix⟩ D n m else Tariff.high ⟨mix⟩ D n m

def adjusted (D : Device) (left mix : Bool) (n k : ℕ) (m L d : ℝ) : Form :=
  fun G => axisGap n k L G - d * tariff D left mix n m G

def Realized (n k : ℕ) (left mix : Bool) (h b m z c l w L Q d : ℝ) : Prop :=
  ∃ P : Base, ∃ D : P.Data, P.h=h ∧ P.b=b ∧ P.z=z ∧ P.c=c ∧ P.l=l ∧ D.w=w ∧
    (n:ℝ)=1/P.h ∧ 2*m-1/P.h=P.j0 D.w/P.h ∧ P.AtShape n k L Q ∧
    Nonempty (P.Sample (adjusted D.device left mix n k m L d))

lemma transfer {f g : ℝ → Prop} {A : Set ℝ}
    (p : ∀ d ∈ A, ∃ x y, x≤d ∧ d≤y ∧ f x ∧ f y)
    (r : ∀ d, f d → g d) : ∀ d ∈ A, ∃ x y, x≤d ∧ d≤y ∧ g x ∧ g y := by
  intro d hd
  obtain ⟨x,y,hx,hy,a,b⟩ := p d hd
  exact ⟨x,y,hx,hy,r _ a,r _ b⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
theorem ends : ∀ d ∈ I n k left mix h b m z c l w L Q,
    ∃ x y, x≤d ∧ d≤y ∧ Realized n k left mix h b m z c l w L Q x ∧
      Realized n k left mix h b m z c l w L Q y := by
  refine transfer (Classical.choose_spec prices.exists n k left mix h b m z c l w L Q).2 ?_
  intro d u
  obtain ⟨ph,pb,pe,pc,pl,pE,pw,pt,hn,hm,shape,
    a₀,b₀,r,s,v,f,A,B,C,D,H,J,K,O,R,S,U,V,i,j,p,ξ,x,y,
    ⟨ha,hb,hr,hf,hA,hU,hV,hi,hξ⟩,fits,zero,one⟩ := u
  let P : Base := ⟨h,b,z,c,l,ph,pb,pe,pc,pl,pE⟩
  let Y : P.Data := ⟨w,pw,pt⟩
  let W : Pivot.Matrix := ⟨a₀,b₀,⟨r,s,v⟩,f,⟨⟨⟨A,B,C⟩,D,H,J⟩,K,O,R,S⟩,U,V,⟨i,j,p⟩,ξ⟩
  refine ⟨P,Y,rfl,rfl,rfl,rfl,rfl,rfl,hn,hm,?_,
    ⟨⟨W,x,y,⟨ha,hb,hr,hf,hA,hU,hV,hi,hξ⟩,?_,?_,?_⟩⟩⟩
  · exact fun a y v => ⟨(shape a y v).1,(shape a y v).2⟩
  · cases left <;> exact fits
  · cases left <;> exact zero
  · cases left <;> exact one

end PriceRecovery
end

noncomputable section
namespace PriceRecovery
open MarkTrace MarkTrace.Pivot MarkTrace.ProfileEval
open OMA.R_mo_506044_R3_H1_R2_H2_R2

variable {n k : ℕ} {left mix : Bool} {h b m z c l w L Q d : ℝ}

lemma sameBase {A B : Base} (f : A.h=B.h) (g : A.b=B.b) (p : A.z=B.z)
    (r : A.c=B.c) (s : A.l=B.l) : A=B := by
  cases A; cases B
  rw [Base.mk.injEq]
  exact ⟨f,g,p,r,s⟩

lemma sameWidth {P : Base} {A B : P.Data} (e : A.w=B.w) : A=B := by
  cases A; cases B
  rw [Base.Data.mk.injEq]
  exact e

lemma join {P : Base} (D : P.Data) {x y : ℝ} (hx : x≤d) (hy : d≤y)
    (X : P.Sample (adjusted D.device left mix n k m L x))
    (Y : P.Sample (adjusted D.device left mix n k m L y)) :
    Nonempty (P.PivotTest (adjusted D.device left mix n k m L d)) := by
  rcases (hx.trans hy).eq_or_lt with hz|hz
  · have hd : d=x := le_antisymm (hy.trans_eq hz.symm) hx
    subst d
    exact ⟨X.combine X (le_rfl : (0:ℝ) ≤ 0) (by norm_num : (0:ℝ) ≤ 1) (by intro r;simp)⟩
  · have hg := sub_pos.mpr hz
    refine ⟨X.combine Y (div_nonneg (sub_nonneg.mpr hy) hg.le)
      (div_nonneg (sub_nonneg.mpr hx) hg.le) ?_⟩
    intro r
    unfold adjusted
    field_simp
    ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem redeem (g : d ∈ I n k left mix h b m z c l w L Q) :
    ∃ P : Base, ∃ D : P.Data, P.h=h ∧ P.b=b ∧ P.z=z ∧ P.c=c ∧ P.l=l ∧ D.w=w ∧
      (n:ℝ)=1/P.h ∧ 2*m-1/P.h=P.j0 D.w/P.h ∧ P.AtShape n k L Q ∧
      Nonempty (P.PivotTest (adjusted D.device left mix n k m L d)) := by
  obtain ⟨x,y,hx,hy,⟨P,D,rfl,rfl,rfl,rfl,rfl,rfl,hn,hm,hQ,⟨X⟩⟩,
    R,F,ha,hb,hc,hd,he,hf,_,_,_,⟨Y⟩⟩ := ends d g
  have e := sameBase ha hb hc hd he
  subst R
  have f := sameWidth hf
  subst F
  exact ⟨P,D,rfl,rfl,rfl,rfl,rfl,rfl,hn,hm,hQ,join D hx hy X Y⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2200000 in
theorem recover : (∀ n k:ℕ, 4≤k → 2*k+2≤n → 22≤n → (
  let I (e t:Bool) (h b a z c l w L Q:ℝ) :=
    Classical.choose OMA.R_mo_506044_R3_H1_R2_H2_R2.prices.exists n k e t h b a z c l w L Q
  ∃ s:ℕ, ∃ t t':Bool, ∃ h b a z c l w L Q H B A Z C u W K R:ℝ,
   2*a≤n ∧ 2*A≤n ∧ (s:ℝ)≤a ∧ A≤(s:ℝ)+1 ∧
   ((a=s ∧ 4 ≤ s ∧ K≤L) ∨ (A=(s:ℝ)+1 ∧ 4 ≤ s+1 ∧ L≤K)) ∧ 0≤Q ∧ R≤0 ∧
   64*|(1+b)*h/c-(1+B)*H/C| ≤ Real.sqrt h/(8*c*w)*w+Real.sqrt H/(8*C*W)*W ∧
   12*|2*(z/2)/l-2*(Z/2)/u| ≤ w/l+W/u ∧
   4*w^3*Q ∈ I true t h b a z c l w L Q ∧
   -4*W^3*R ∈ I false t' H B A Z C u W K R) →
    ∀ j : ℕ, j = k ∨ j = n-k →
      ∃ (A : Finset (Fin n)) (a b : ℝ), 0 < OMA.S_mo_506044.moment j 2 (OMA.S_mo_506044.twoClass A a b) ∧
        IsLeast (OMA.S_mo_506044.admissible n j)
          (OMA.S_mo_506044.moment j 4 (OMA.S_mo_506044.twoClass A a b) / OMA.S_mo_506044.moment j 2 (OMA.S_mo_506044.twoClass A a b)^2)) := by
  intro n k hk hn _ prices
  obtain ⟨s,t,t',h,b,a,z,c,l,w,L,Q,H,B,A,Z,C,u,W,K,R,
    xa,xb,i,j,select,hq,hr,grad,skew,p,r⟩ := prices
  obtain ⟨P,D,rfl,rfl,rfl,rfl,rfl,rfl,hN,hx,stx,⟨X⟩⟩ := redeem p
  obtain ⟨P',D',rfl,rfl,rfl,rfl,rfl,rfl,hN',hy,sty,⟨Y⟩⟩ := redeem r
  have vx : (D.left ⟨t⟩ a Q).Valid n := D.valid hN ⟨t⟩ xa
    (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg D.hw.le 3)) hq)
  have vy : (D'.right ⟨t'⟩ A R).Valid n := D'.valid hN' ⟨t'⟩ xb
    (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg D'.hw.le 3)) hr)
  have left := D.left_signed ⟨t⟩ hN hx stx X
  have right := D'.right_signed ⟨t'⟩ hN' hy sty Y
  have both : ScalarTest n k := by
    rcases select with ⟨he,hs,h⟩|⟨he,hs,h⟩
    · rw [he] at hx xa
      have hs' : 3 < (s:ℝ) := by exact_mod_cast (show 3 < s by omega)
      exact ⟨s,s,L,L,K,D.left ⟨t⟩ a Q,D'.right ⟨t'⟩ A R,
        D.trial hk (by omega) hN hs' xa hx stx,le_rfl,h,vx,vy,⟨grad,skew⟩,i,j,left,right⟩
    · have he' : A=((s+1:ℕ):ℝ) := by simpa using he
      rw [he'] at hy xb
      have hs' : 3 < ((s+1:ℕ):ℝ) := by exact_mod_cast (show 3 < s+1 by omega)
      exact ⟨s+1,s,K,L,K,D.left ⟨t⟩ a Q,D'.right ⟨t'⟩ A R,
        D'.trial hk (by omega) hN' hs' xb hy sty,h,le_rfl,vx,vy,⟨grad,skew⟩,i,j,left,right⟩
  obtain ⟨z,y⟩ := scalar_signed hk hn both
  intro m hm
  rcases hm with q|q
  · rw [q]; exact z
  · rw [q]; exact y

end PriceRecovery
end
end RecoveryPart


/-!
# Contact slopes and two positive price tables in the finite transition

Source https://mathoverflow.net/questions/506044 by Brendan McKay.
Formal statement by @SantaDemolisher. We use @Falcury's complementary
slice reduction and our finite calculations from
mo-506044.R4.H1.R1.H1.R1.H3.R2.H3.R1.H1. The 139 pairs and their seeds
are exactly the ones used there. Here we keep explicit stationarity,
the slope on the losing side too, and both real calibrated prices.
The earlier conclusion gave a sum-of-squares representation instead.
The exterior fee need not correspond to an integral class size.

Both matrix endpoint tests use the true price. Thus the lower and
upper endpoints of each pair of bounds may coincide. The numerical
suggestions are checked by exact interval arithmetic in the kernel.
-/

-- SosFull
section
noncomputable section
namespace SliceMoments

def pc (n k j : ℕ) : ℝ := 4^j * ((n-2*j).choose (k-j) : ℝ)
def qc (n k j : ℕ) : ℝ := 4^j * (((n-1-2*j).choose (k-1-j) : ℝ) - (n-1-2*j).choose (k-j))

end SliceMoments
namespace SliceCubic

structure Calibration where
  p : ℝ
  k : ℝ
  h : ℝ
  m : ℝ
  v : ℝ
  hp : 0 < p

def Calibration.compatible (P Q : Calibration) : Prop :=
  64 * |P.m-Q.m| ≤ P.h+Q.h ∧ 12 * |P.v-Q.v| ≤ P.k+Q.k

/-- A calibration for a candidate is independent of the input score.
In applications h=1/n, η=n/(n-1), H=t*n/(2*(n-2)), w²=h+t²/4. -/
structure Spec where
  h : ℝ
  η : ℝ
  H : ℝ
  t : ℝ
  w : ℝ
  ρ : ℝ
  c : ℝ
  L : ℝ
  hη : 0 ≤ η
  hH : η*(H+t/2) = 2*H
  hw : 0 < w
  hρ : 0 < ρ
  hc : 0 < c
  hL : 0 ≤ L

def Spec.data (D : Spec) : Calibration :=
  ⟨D.w*D.ρ, D.w/D.ρ, D.L*D.w, D.η*D.h/D.c, 2*D.H/D.ρ, mul_pos D.hw D.hρ⟩

end SliceCubic
namespace MarkTrace
open Finset SliceCubic
namespace Cone
variable (G : ℕ → ℝ)

def m0 (x y z : ℝ) :=
  x^2*G 0 + 2*x*y*G 1 + 2*x*z*G 2 + y^2*G 16 + 2*y*z*G 3 + z^2*G 4

def m1 (x y z t : ℝ) :=
  x^2*G 1 + 2*x*y*G 17 + 2*x*z*G 9 + 2*x*t*G 5 +
  y^2*G 21 + 2*y*z*G 14 + 2*y*t*G 7 + z^2*G 12 + 2*z*t*G 6 + t^2*G 8

def m2 (x y z t a b : ℝ) :=
  x^2*G 2+2*x*y*G 9+2*x*a*G 10+2*x*b*G 18+
  y^2*(G 16-G 21)+2*y*a*(G 12-G 7)+
  (2*y*b+2*z*t)*G 20+a^2*(G 13-G 8)+2*a*b*G 15+b^2*G 22+
  (z^2+t^2)*G 7+2*(z+t)*(x*G 5+y*G 14+a*G 11+b*G 19)

def m3 (x y a b : ℝ) :=
  (a^2+2*b^2)*(x^2*(G 3-2*G 7) + 2*x*y*G 11 + y^2*(G 8-G 22)) +
  (4*a*b+2*b^2)*(x^2*(G 12-G 7) + 2*x*y*(G 6-G 19) + y^2*G 15)

def m4 (a b : ℝ) :=
  (a^2+2*b^2)*(G 4-4*G 8+2*G 22) + (4*a*b+2*b^2)*(G 13-2*G 8+G 22)

variable (N : ℝ)

def s1 (x y z t : ℝ) := N*m1 G x y z t - m0 G 0 y t

def s2 (x y z a b : ℝ) :=
  (N-1)*(N-2)*m2 G x y z z a b - 2*(N-1)*m1 G 0 (-y) z (b-a) +
  m0 G 0 (-y) (b-a)

def t2 := (N-3)*(N*m2 G 0 0 1 (-1) 0 0 - 2*m1 G 0 0 (-1) 0)

def s3 (x y : ℝ) :=
  (N-2)*(N-3)*(N-4)*m3 G x y 1 1 -
  3*(N-2)*(N-3)*m2 G 0 0 (-2*x) (-2*x) y (-2*y) +
  3*(N-2)*m1 G 0 0 (-2*x) (-3*y) - m0 G 0 0 (-3*y)

def t3 (x y : ℝ) := (N-5)*(
  (N-1)*(N-3)*m3 G x y 2 (-1) - 2*(N-1)*m2 G 0 0 (-x) (2*x) (-y) (-y) -
  (N-4)*m2 G 0 0 x x (-2*y) (-2*y) + (3/2)*m1 G 0 0 (2*x) 0)

def s4 :=
  (N-3)*(N-4)*(N-5)*(N-6)*m4 G 1 1 -
  4*(N-3)*(N-4)*(N-5)*m3 G 0 1 (-2) (-2) +
  6*(N-3)*(N-4)*m2 G 0 0 0 0 (-2) 4 -
  4*(N-3)*m1 G 0 0 0 6 + m0 G 0 0 6

def t4 := (N-6)*(N-7)*(
  (N-2)*(N-3)*m4 G 2 (-1) - 4*(N-2)*m3 G 0 1 2 (-1) + 12*m2 G 0 0 0 0 (-1) (-1))

end Cone

def denominator (G : ℕ → ℝ) (P : ℕ → ℝ) :=
  P 0^2*G 0 + 2*P 0*P 1*G 1 + 4*P 0*P 2*G 2 + 4*P 1*P 2*G 3 + 4*P 2^2*G 4 + P 1^2*G 16

def numerator (G : ℕ → ℝ) (P T : ℕ → ℝ) :=
  P 0*G 0 + 6*P 1*G 1 + 12*P 2*G 2 +
  4*(-2*T 1*G 17 + 6*P 2*G 9 - 24*T 2*G 5 + 8*P 3*G 10 + 16*(P 2-P 3)*G 18) +
  3*P 2*G 16 + (4*P 1-6*P 2)*G 21 - 48*T 2*G 14 +
  12*P 3*G 3 + 48*P 3*G 12 + 24*(4*P 2-6*P 3)*G 7 +
  96*(P 2-P 3)*G 20 - 192*T 3*(G 6+G 11) + 32*(12*T 3-8*T 2)*G 19 +
  12*P 4*G 4 + 48*P 4*G 13 + 48*(4*P 3-6*P 4)*G 8 +
  8*(16*P 2-48*P 3+36*P 4)*G 22 + 384*(P 3-P 4)*G 15

open Cone

structure Term where
  a : ℝ
  b : ℝ
  c : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  t : ℝ

namespace Term
variable (A B : Term)

def add (A B : Term) : Term :=
  ⟨A.a+B.a,A.b+B.b,A.c+B.c,A.x+B.x,A.y+B.y,A.z+B.z,A.t+B.t⟩

def square (G : ℕ → ℝ) (N : ℝ) :=
  N*m0 G A.a A.b A.c + m1 G A.x A.y A.z A.t +
    2*(A.a*(A.y*G 1 + A.t*G 2) + A.b*(A.y*G 16 + A.t*G 3) + A.c*(A.y*G 3 + A.t*G 4))

def pair (G : ℕ → ℝ) (N : ℝ) :=
  ((A.add B).square G N - A.square G N - B.square G N)/2

def times (w₁ : ℝ) (A : Term) : Term :=
  ⟨w₁*A.a,w₁*A.b,w₁*A.c,w₁*A.x,w₁*A.y,w₁*A.z,w₁*A.t⟩

def sub (A B : Term) := A.add (B.times (-1))

end Term

structure Piece where
  scale : ℝ
  X : Term
  Y : Term

def expand (P : List Piece) (G : ℕ → ℝ) (N : ℝ) : ℝ :=
  (P.map fun p => p.scale * p.X.pair p.Y G N).sum

def atom (i j : ℕ) : ℝ := if i=j then 1 else 0

inductive Ray where
  | scalar (x y z : ℝ)
  | line (x y z t : ℝ)
  | pair (x y z a b : ℝ)
  | minus
  | triangle (x y : ℝ)
  | hook (x y : ℝ)
  | quad
  | crossed

namespace Ray

def value (N : ℝ) (G : ℕ → ℝ) : Ray → ℝ
  | .scalar x y z => m0 G x y z
  | .line x y z t => s1 G N x y z t
  | .pair x y z a b => s2 G N x y z a b
  | .minus => t2 G N
  | .triangle x y => s3 G N x y
  | .hook x y => t3 G N x y
  | .quad => s4 G N
  | .crossed => t4 G N

end Ray

structure Square where
  weight : ℝ
  ray : Ray
  hw : 0 ≤ weight

def budget (C : List Square) (N : ℝ) (G : ℕ → ℝ) :=
   (C.map fun q => q.weight*q.ray.value N G).sum

def SignedBy (N : ℝ) (target : (ℕ → ℝ) → ℝ) : Prop :=
  ∃ C : List Square, ∀ i : ℕ, i < 23 → target (atom i) = budget C N (atom i)

structure Device where
  D : Spec
  α : ℝ
  β : ℝ
  γ : ℝ
  hα : D.L^2 ≤ α
  hβ : 0 ≤ β
  hγ : 0 ≤ γ

namespace Device
variable (K : Device)

def Z : Term := ⟨K.α,K.β,K.γ,0,0,0,0⟩
def U : Term := ⟨0,1/K.D.ρ^2,0,0,0,0,0⟩
def A : Term :=
  let D := K.D
  Term.times (1/D.w^2) ⟨D.η*(D.h/D.c)^2,D.H^2/D.ρ^2,0,D.η*D.h*D.t/(D.c*D.ρ),
    D.η*((D.t/2)^2-D.H^2)/D.ρ^2,-2*D.H/D.ρ,1⟩
def J : Term :=
  let D := K.D
  Term.times (1/D.w) ⟨0,-D.H/D.ρ^2,0,D.η*D.h/(D.c*D.ρ),
    D.η*(D.t/2+D.H)/D.ρ^2,1/D.ρ,0⟩

end Device

structure Tariff where
  mixed : Bool

def Tariff.A (f : Tariff) : ℝ := if f.mixed then 9/16 else 1
def Tariff.B (f : Tariff) : ℝ := if f.mixed then 3/32 else 1/40
def Tariff.C (f : Tariff) : ℝ := if f.mixed then -1/4 else 0
def Tariff.D (f : Tariff) : ℝ := if f.mixed then 2 else 3

namespace Tariff
variable (C : Tariff) (K : Device)

def localTerms (e : ℝ) : List Piece :=
  let A := K.A.sub K.Z
  let B := K.U.sub K.Z
  [⟨C.A,A,A⟩,⟨C.B,B,B⟩,⟨C.C,A,B⟩,⟨C.D,K.U,K.A⟩,⟨-C.D,K.J,K.J⟩,
    ⟨e/4,K.J,K.A.sub (K.Z.times 3)⟩]

def low (N s : ℝ) (G : ℕ → ℝ) :=
  expand (C.localTerms K 1) G N +
    (2*s-N)/4 * K.U.pair ((K.Z.times 3).sub K.U) G N / N

def high (N s : ℝ) (G : ℕ → ℝ) :=
  expand (C.localTerms K (-1)) G N +
    (N-2*s)/4 * K.Z.pair (K.Z.add K.U) G N / N

end Tariff
def P (N k j : ℕ) := SliceMoments.pc N k j / (N.choose k : ℝ)
def T (N k j : ℕ) := SliceMoments.qc N k j / (N.choose k : ℝ)

def axisGap (N k : ℕ) (L : ℝ) (G : ℕ → ℝ) :=
  L*denominator G (P N k) - numerator G (P N k) (T N k)

structure Chart where
  K : Device
  C : Tariff
  a : ℝ
  t : ℝ

namespace Chart

def Valid (D : Chart) (N : ℕ) :=
  ((N:ℝ)-1)*(D.K.D.η-1) = 1 ∧ 2*D.a ≤ N ∧ 0 ≤ D.t

def left (A : Chart) (N k : ℕ) (L : ℝ) (G : ℕ → ℝ) :=
  axisGap N k L G - A.t * A.C.low A.K N A.a G

def right (B : Chart) (N k : ℕ) (L : ℝ) (G : ℕ → ℝ) :=
  axisGap N k L G - B.t * B.C.high B.K N B.a G

end Chart
end MarkTrace
end
noncomputable section
namespace MarkTrace
open Finset

def Columnar (f : (ℕ → ℝ) → ℝ) : Prop :=
  ∀ G : ℕ → ℝ, f G = ∑ i ∈ range 23, G i * f (atom i)

namespace Columnar
variable {f g : (ℕ → ℝ) → ℝ}

lemma cell {i : ℕ} (hi : i < 23) : Columnar (fun G => G i) := by
  intro G
  simp [atom,hi]

lemma zero : Columnar (fun _ => 0) := by intro G; simp

lemma plus (hf : Columnar f) (hg : Columnar g) :
    Columnar (fun G => f G + g G) := by
  intro G
  dsimp only
  simp only [mul_add,sum_add_distrib,← hf G,← hg G]

lemma diff (hf : Columnar f) (hg : Columnar g) :
    Columnar (fun G => f G - g G) := by
  intro G
  dsimp only
  simp only [mul_sub,sum_sub_distrib,← hf G,← hg G]

lemma times (a : ℝ) (hf : Columnar f) : Columnar (fun G => a * f G) := by
  intro G
  dsimp only
  rw [hf G,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

lemma negative (hf : Columnar f) : Columnar (fun G => -(f G)) := by
  simpa using times (-1) hf

lemma rat (a : ℝ) (hf : Columnar f) : Columnar (fun G => f G / a) := by
  convert times a⁻¹ hf using 1
  ext G
  ring

lemma agree (hf : Columnar f) (hg : Columnar g)
    (h : ∀ i : ℕ, i < 23 → f (atom i) = g (atom i)) (G : ℕ → ℝ) : f G = g G := by
  rw [hf G,hg G]
  refine sum_congr rfl ?_
  intro i hi
  rw [h i (mem_range.mp hi)]

lemma den (P : ℕ → ℝ) : Columnar (fun G => denominator G P) := by
  unfold denominator
  (repeat' first | apply Columnar.plus | apply Columnar.diff | apply Columnar.negative | apply Columnar.times | apply Columnar.rat | exact Columnar.cell (by decide) )

lemma num (P T : ℕ → ℝ) : Columnar (fun G => numerator G P T) := by
  unfold numerator
  (repeat' first | apply Columnar.plus | apply Columnar.diff | apply Columnar.negative | apply Columnar.times | apply Columnar.rat | exact Columnar.cell (by decide) )

end Columnar
end MarkTrace
end
namespace MarkTrace.Chart
lemma axis (N k : ℕ) (L : ℝ) : Columnar (axisGap N k L) :=
  Columnar.diff (Columnar.times _ (Columnar.den _)) (Columnar.num _ _)
end MarkTrace.Chart
end

-- AxisPivot
section
noncomputable section
namespace MarkTrace.Pivot

structure S2 where
  a : ℝ
  b : ℝ
  d : ℝ

structure S3 extends S2 where
  c : ℝ
  e : ℝ
  f : ℝ

structure S4 extends S3 where
  g : ℝ
  h : ℝ
  i : ℝ
  j : ℝ

def S2.red (X : S2) := X.d - X.b^2/X.a
def S3.red (X : S3) : S2 :=
  ⟨X.d-X.b^2/X.a,X.e-X.b*X.c/X.a,X.f-X.c^2/X.a⟩
def S4.red (X : S4) : S3 :=
  ⟨⟨X.d-X.b^2/X.a,X.e-X.b*X.c/X.a,X.f-X.c^2/X.a⟩,
   X.h-X.b*X.g/X.a,X.i-X.c*X.g/X.a,X.j-X.g^2/X.a⟩

def S2.good (X : S2) := 0 < X.a ∧ 0 < X.red
def S3.good (X : S3) := 0 < X.a ∧ X.red.good
def S4.good (X : S4) := 0 < X.a ∧ X.red.good

def S2.dot (X Y : S2) := X.a*Y.a + X.b*Y.b + X.d*Y.d
def S3.dot (X Y : S3) := X.toS2.dot Y.toS2 + X.c*Y.c + X.e*Y.e + X.f*Y.f
def S4.dot (X Y : S4) := X.toS3.dot Y.toS3 + X.g*Y.g + X.h*Y.h + X.i*Y.i + X.j*Y.j

def S3.last (Y : S3) : S2 := ⟨Y.d,Y.e,Y.f⟩
def S4.last (Y : S4) : S3 := ⟨⟨Y.d,Y.e,Y.f⟩,Y.h,Y.i,Y.j⟩

structure Marks where
  C : ℝ
  E : ℝ
  R : ℝ
  rt : ℝ
  m : ℝ
  a : ℝ
  g : ℝ
  u : ℝ
  V : ℝ

namespace Marks
variable (P : Marks)

def scalar (x y : ℝ) : Ray := .scalar (x/P.C^2) y (-(x+P.R*y)/P.E)
def line (x y z : ℝ) : Ray := .line (x/P.C) y (-(x+P.rt*y+P.m*z)/P.E) z
def pair (z y l b : ℝ) : Ray := .pair (-(P.R*y+2*P.a*z+P.g*l+P.u*b)/P.C) y z l b

def data2 (f : ℝ → ℝ → ℝ) : S2 :=
  ⟨f 1 0,f 1 1-f 1 0-f 0 1,f 0 1⟩

def data4 (f : ℝ → ℝ → ℝ → ℝ → ℝ) : S4 :=
  ⟨⟨data2 (fun x y => f x y 0 0),f 1 0 1 0-f 1 0 0 0-f 0 0 1 0,
     f 0 1 1 0-f 0 1 0 0-f 0 0 1 0,f 0 0 1 0⟩,
   f 1 0 0 1-f 1 0 0 0-f 0 0 0 1, f 0 1 0 1-f 0 1 0 0-f 0 0 0 1,
   f 0 0 1 1-f 0 0 1 0-f 0 0 0 1,f 0 0 0 1⟩

variable (N : ℝ) (G : ℕ → ℝ)
def lineM := data2 (fun x y => (P.line x y 0).value N G)
def hookM := data2 (fun x y => (Ray.hook x y).value N G)
def pairM := data4 (fun x y z w => (P.pair x y z w).value N G)
end Marks

/-- Coordinates of the 22 independent linear weights. The factor of a half
for each of the symmetric and antisymmetric pair channels is absorbed in
pair.a and minus respectively. The h-powers are attached when taking budgets. -/
structure Matrix where
  sx : ℝ
  sy : ℝ
  line : S2
  last : ℝ
  pair : S4
  minus : ℝ
  tri : ℝ
  hook : S2
  cross : ℝ

namespace Matrix
variable (W : Matrix)
structure Good : Prop where
  sx : 0 ≤ W.sx
  sy : 0 ≤ W.sy
  line : W.line.good
  last : 0 ≤ W.last
  pair : W.pair.good
  minus : 0 ≤ W.minus
  tri : 0 ≤ W.tri
  hook : W.hook.good
  cross : 0 ≤ W.cross

variable (P : Marks) (h N : ℝ)
def form (G : ℕ → ℝ) : ℝ :=
  W.sx*(P.scalar 1 0).value N G + W.sy*(P.scalar 0 1).value N G +
  h*(W.line.dot (P.lineM N G) + W.last*(P.line 0 0 1).value N G) +
  h^2*(W.pair.dot (P.pairM N G) + W.minus*Ray.minus.value N G) +
  h^3*(W.tri*(Ray.triangle (-P.V) 1).value N G + W.hook.dot (Marks.hookM N G)) +
  h^4*W.cross*Ray.crossed.value N G
end Matrix
end MarkTrace.Pivot
end
end

-- AxisContact
section
noncomputable section
namespace MarkTrace.Pivot

abbrev Row := ℕ → ℝ
abbrev Form := Row → ℝ

def omitted (i : ℕ) := i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 5
/-- Two scalar pivots may be replaced for the positivity test only. -/
def restore (P : Marks) (N a b : ℝ) (M : Form) : Form :=
  fun G => M G + a*(P.scalar 1 0).value N G + b*(P.line 1 0 0).value N G
end MarkTrace.Pivot
end
end

-- AxisPoint
section
noncomputable section
namespace MarkTrace.ProfileEval

open Cone Pivot

def E (h b z : ℝ) := 1-b-(1-2*h)*z^2
def q (h z : ℝ) := (1-h)*z
def t (h z : ℝ) := (1-2*h)*z
def g (h b z : ℝ) := 1-2*b-(2-3*h)*z^2
def u (h b z : ℝ) := (1-2*h^2)*z^2+2*h*b
def A (h b z : ℝ) := b-h*z^2
def D (h b z : ℝ) := E h b z*h*b+2*A h b z*(q h z)^2

def model (h b z c l y : ℝ) : Row :=
  let e := E h b z
  let f := g h b z
  let a := u h b z
  let d := D h b z
  let r := q h z
  let s := t h z
  let i := A h b z
  fun j => match j with
  | 0 => c^4
  | 1 => c^2*l^2
  | 2 => c^2*y^2*e
  | 3 => l^2*y^2*e
  | 4 => y^4*e^2
  | 5 => c*l*y^2*e*r
  | 6 => l*y^3*e^2*r
  | 7 => l^2*y^2*e*(h+s*r)
  | 8 => y^4*e^2*(h+r^2)
  | 9 => c*l^2*y*e
  | 10 => c*y^3*e*f
  | 11 => l*y^3*e*r*(f-i)
  | 12 => l^2*y^2*e^2
  | 13 => y^4*e*(f^2+e*(h+r^2)+d)
  | 14 => l^3*y*e*s
  | 15 => y^4*e*(f*a-d)
  | 16 => l^4
  | 17 => c*l^3*s
  | 18 => c*y^3*e*a
  | 19 => l*y^3*e*r*(a+i)
  | 20 => l^2*y^2*e*(h+s*r-h*e)
  | 21 => l^4*(h+s^2)
  | 22 => y^4*e*(a^2+d)
  | _ => 0

end MarkTrace.ProfileEval
end
end

-- AxisSurface
section
noncomputable section
namespace MarkTrace.ProfileEval

open Pivot

structure Base where
  h : ℝ
  b : ℝ
  z : ℝ
  c : ℝ
  l : ℝ
  hh : 0 < h
  hb : h*b+h-b=0
  he : h < 1
  hc : 0 < c
  hl : 0 < l
  hE : 0 < E h b z

namespace Base
variable (P : Base)
def marks : Marks :=
  ⟨P.c,E P.h P.b P.z,P.l^2,P.l*t P.h P.z,
   E P.h P.b P.z*q P.h P.z/P.l,P.l*q P.h P.z,g P.h P.b P.z,u P.h P.b P.z,P.z/P.l⟩

def curve (x y z r : ℝ) : Row :=
  model P.h P.b (P.z+r*z) P.c (P.l+r*x) (1+r*y)

end Base
end MarkTrace.ProfileEval
end
end

-- AxisPair
section
noncomputable section
namespace MarkTrace.ProfileEval

/-- Value and directional derivative. -/
structure At (f : ℝ → ℝ) (v d : ℝ) : Prop where
  val : f 0 = v
  rate : HasDerivAt f d 0

namespace At
variable {f g : ℝ → ℝ} {a b c d : ℝ}
lemma add (hf : At f a b) (hg : At g c d) :
    At (fun t => f t + g t) (a+c) (b+d) :=
  ⟨congrArg₂ (· + ·) hf.val hg.val,hf.rate.add hg.rate⟩

lemma sub (hf : At f a b) (hg : At g c d) :
    At (fun t => f t - g t) (a-c) (b-d) :=
  ⟨congrArg₂ (· - ·) hf.val hg.val,hf.rate.sub hg.rate⟩

lemma mul (hf : At f a b) (hg : At g c d) :
    At (fun t => f t * g t) (a*c) (b*c+a*d) :=
  ⟨congrArg₂ (· * ·) hf.val hg.val,
    (hf.rate.mul hg.rate).congr_deriv (by rw [hf.val,hg.val])⟩

lemma scale (q : ℝ) (hf : At f a b) :
    At (fun t => q * f t) (q*a) (q*b) :=
  ⟨congrArg (q * ·) hf.val,hf.rate.const_mul q⟩

lemma cast (hf : At f a b) (ha : a = c) (hb : b = d) : At f c d := ha ▸ hb ▸ hf
lemma sq (hf : At f a b) : At (fun t => f t ^ 2) (a^2) (2*a*b) :=
  ⟨congrArg (· ^ 2) hf.val,(hf.rate.pow 2).congr_deriv (by rw [hf.val];norm_num)⟩

lemma fixed (a : ℝ) : At (fun _ => a) a 0 := ⟨rfl,hasDerivAt_const _ _⟩

lemma straight (a b : ℝ) : At (fun t => a + t*b) a b :=
  ⟨by simp,(((hasDerivAt_id' 0).mul_const b).const_add a).congr_deriv (one_mul _)⟩

lemma congr {g : ℝ → ℝ} (hf : At f a b) (he : ∀ r, f r = g r) : At g a b :=
  (funext he : f = g) ▸ hf
end At

end MarkTrace.ProfileEval
end
end

-- AxisTerms
section
noncomputable section
namespace MarkTrace.ProfileEval.Base

variable (P : Base)
def rowU := (⟨0,1/P.l^2,0,0,0,0,0⟩ : Term)
def rowA (w : ℝ) := Term.times (1/w^2)
  ⟨P.b*P.h/P.c^2,P.z^2/(4*P.l^2),0,P.b*t P.h P.z/(P.c*P.l),
   -P.h*P.z^2/P.l^2,-P.z/P.l,1⟩
def rowJ (w : ℝ) := Term.times (1/w)
  ⟨0,-P.z/(2*P.l^2),0,P.b/(P.c*P.l),P.z/P.l^2,1/P.l,0⟩
def j0 (w : ℝ) := -t P.h P.z/(2*w)
end MarkTrace.ProfileEval.Base
end
end

-- AxisCharge
section
noncomputable section
namespace MarkTrace.ProfileEval.Base
structure Compatible (P : Base) (K : Device) (w : ℝ) : Prop where
  hw : 0 < w
  hs : w^2=P.h+(t P.h P.z)^2/4
  U : K.U = P.rowU
  A : K.A = P.rowA w
  J : K.J = P.rowJ w
  Z : K.α*P.c^2+K.β*P.l^2+K.γ*E P.h P.b P.z=1
end MarkTrace.ProfileEval.Base
end
end

-- AxisDevice
section
noncomputable section
namespace MarkTrace.ProfileEval.Base

lemma eta (P : Base) : (1+P.b)*(1-P.h)=1 := by linear_combination -P.hb

lemma eta_pos (P : Base) : 0 < 1+P.b := by
  apply pos_of_mul_pos_left _ (sub_nonneg.mpr P.he.le)
  rw [P.eta]
  norm_num

structure Data (P : Base) where
  w : ℝ
  hw : 0 < w
  hs : w^2=P.h+(t P.h P.z)^2/4

namespace Data

variable {P : Base} (D : P.Data)
def spec : SliceCubic.Spec :=
  { h := P.h
    η := 1+P.b
    H := P.z/2
    t := t P.h P.z
    w := D.w
    ρ := P.l
    c := P.c
    L := Real.sqrt P.h / (8*P.c*D.w)
    hη := P.eta_pos.le
    hH := by unfold t; linear_combination P.z * P.eta
    hw := D.hw
    hρ := P.hl
    hc := P.hc
    hL := by have := P.hc;have := D.hw;positivity }

def device : Device :=
  { D := D.spec
    α := P.h/(50*P.c^2*D.w^2)
    β := (t P.h P.z)^2/(4*D.w^2*P.l^2)
    γ := 49*P.h/(50*D.w^2*E P.h P.b P.z)
    hα := by
      dsimp [spec]
      have hc := P.hc
      have hw := D.hw
      rw [div_pow,Real.sq_sqrt P.hh.le]
      field_simp
      nlinarith [P.hh]
    hβ := by have := P.hl;have := D.hw;positivity
    hγ := by have := P.hE;have := D.hw;have := P.hh;positivity }

theorem compatible : Compatible P D.device D.w := by
  have hc := P.hc
  have hl := P.hl
  have hw := D.hw
  have he := P.hE
  refine ⟨hw,D.hs,rfl,?_,?_,?_⟩
  · unfold Device.A
    simp only [device,spec,rowA]
    apply congrArg (Term.times (1/D.w^2))
    rw [Term.mk.injEq]
    refine ⟨?_,?_,rfl,?_,?_,?_,rfl⟩
    · field_simp
      linear_combination P.h * P.hb
    · ring
    · field_simp
      linear_combination t P.h P.z * P.hb
    · unfold t
      field_simp
      linear_combination 4*P.h * P.z^2 * P.hb
    · ring
  · unfold Device.J
    simp only [device,spec,rowJ]
    apply congrArg (Term.times (1/D.w))
    rw [Term.mk.injEq]
    refine ⟨rfl,?_,rfl,?_,?_,rfl,rfl⟩
    · ring
    · field_simp
      linear_combination P.hb
    · unfold t
      field_simp
      linear_combination -2*P.z * P.hb
  · dsimp [device]
    field_simp
    linarith [D.hs]

lemma valid {N : ℕ} (hn : (N:ℝ) = 1/P.h) (C : Tariff) {a b : ℝ}
    (ha : 2*a ≤ N) (hb : 0 ≤ b) :
    Chart.Valid ⟨D.device,C,a,b⟩ N := by
  refine ⟨?_,ha,hb⟩
  dsimp [device,spec]
  rw [hn]
  have hh := P.hh
  field_simp
  linear_combination -P.hb

end Data
end MarkTrace.ProfileEval.Base
end
end

-- AxisCert
section
noncomputable section
namespace MarkTrace.ProfileEval.Base

open Pivot

def AtShape (P : Base) (N k : ℕ) (L Q : ℝ) :=
  ∀ x y z, At (fun r => axisGap N k L (P.curve x y z r)) 0 (Q*((1-2*P.h)*z))

namespace Data

variable {P : Base} {N k : ℕ} {L Q m : ℝ} (D : P.Data) (C : Tariff)

def left (m Q : ℝ) : Chart := ⟨D.device,C,m,4*D.w^3*Q⟩
def right (m Q : ℝ) : Chart := ⟨D.device,C,m,-4*D.w^3*Q⟩

end Data
end MarkTrace.ProfileEval.Base
end
end

-- AxisSecant
section
noncomputable section
namespace MarkTrace.ProfileEval.Base
open Pivot

structure Sample (P : Base) (F : Form) where
  W : Pivot.Matrix
  a : ℝ
  b : ℝ
  good : W.Good
  fits : ∀ i < 23, ¬ omitted i →
    F (atom i) = restore P.marks (1/P.h) a b
      (W.form P.marks P.h (1/P.h)) (atom i)
  zero : F (atom 0) = W.form P.marks P.h (1/P.h) (atom 0)
  one : F (atom 1) = W.form P.marks P.h (1/P.h) (atom 1)
end MarkTrace.ProfileEval.Base
end
end

-- AxisPins
section
noncomputable section
namespace MarkTrace.ProfileEval.Base
open Pivot

set_option maxHeartbeats 1800000 in
private lemma topSlots (P : Base) (W : Pivot.Matrix) (x y : ℝ) (F : Row)
    (hf : ∀ i, F i = if i=0 then x else if i=1 then y else 0) :
    W.form P.marks P.h (1/P.h) F = W.sx*x/P.c^4 + W.line.a*y/P.c^2 := by
  have hp := P.hh
  have hc := P.hc
  norm_num [Pivot.Matrix.form, S4.dot, S3.dot, S2.dot, Marks.scalar, Marks.lineM,
    Marks.pairM, Marks.hookM, Marks.data2, Marks.data4, Marks.line, Marks.pair,
    Ray.value, Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,Cone.s1,Cone.s2,Cone.s3,
    Cone.t2,Cone.t3,Cone.t4,hf,marks]
  field_simp

def Sample.ofTable {P : Base} {F : Form} (W : Pivot.Matrix) (a b : ℝ)
    (good : W.Good)
    (fits : ∀ i < 23, ¬ omitted i →
      F (atom i) = restore P.marks (1/P.h) a b
        (W.form P.marks P.h (1/P.h)) (atom i))
    (zero : W.sx = P.c^4*F (atom 0)) (one : W.line.a = P.c^2*F (atom 1)) :
    P.Sample F where
  W := W
  a := a
  b := b
  good := good
  fits := fits
  zero := by
    have h := topSlots P W 1 0 (atom 0) (by intro i; simp [atom,eq_comm])
    rw [h,zero]
    have := P.hc
    field_simp
    ring
  one := by
    have h := topSlots P W 0 1 (atom 1) (by
      intro i
      by_cases e : i = 0
      · simp [atom,e]
      · simp [atom,e,eq_comm])
    rw [h,one]
    have := P.hc
    field_simp
    ring

end MarkTrace.ProfileEval.Base
end
end

-- AxisGrad
section
/-!
Differentiate the 23-slot model directly. The radial relation eliminates
the third amplitude equation. No moment interpolation is required.
-/
noncomputable section
namespace MarkTrace.ProfileEval

open Pivot Finset

abbrev Quad := ℝ × ℝ × ℝ × ℝ

def point (h b : ℝ) (p : Quad) : Row := model h b p.2.2.2 p.1 p.2.1 p.2.2.1

def radial (p : Quad) (r : ℝ) : Quad :=
  ((1+r)*p.1, (1+r)*p.2.1, (1+r)*p.2.2.1, p.2.2.2)

variable {F : Form} {h b : ℝ}

lemma radial_slot (h b : ℝ) (p : Quad) (r : ℝ) (i : ℕ) (hi : i < 23) :
    point h b (radial p r) i = (1+r)^4*point h b p i := by
  interval_cases i <;> simp only [point,radial,model] <;> ring

lemma radial_eval (hf : Columnar F) (h b : ℝ) (p : Quad) (r : ℝ) :
    F (point h b (radial p r)) = (1+r)^4*F (point h b p) := by
  rw [hf (point h b (radial p r)),hf (point h b p),mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [radial_slot h b p r i (mem_range.mp hi),mul_assoc]

lemma point_smooth (h b : ℝ) (p : Quad) (i : ℕ) (hi : i < 23) :
    DifferentiableAt ℝ (fun x => point h b x i) p := by
  interval_cases i <;> simp only [point,model,E,t,q,g,u,A,D] <;> fun_prop

lemma smooth (hf : Columnar F) (h b : ℝ) (p : Quad) :
    DifferentiableAt ℝ (fun x => F (point h b x)) p := by
  rw [show (fun x => F (point h b x)) =
        fun x => ∑ i ∈ range 23, point h b x i * F (atom i) from funext fun _ => hf _]
  exact DifferentiableAt.fun_sum (fun i hi =>
    (point_smooth h b p i (mem_range.mp hi)).mul_const _)

def grad (F : Form) (h b : ℝ) (p : Quad) :=
  fderiv ℝ (fun x => F (point h b x)) p

lemma path {u : ℝ → Quad} {x : ℝ} {p v : Quad} (hf : Columnar F) (h b : ℝ)
    (hu : HasDerivAt u v x) (h₀ : p = u x) :
    HasDerivAt (fun r => F (point h b (u r))) (grad F h b p v) x :=
  (smooth hf h b p).hasFDerivAt.comp_hasDerivAt_of_eq x hu h₀

lemma radial_path (p : Quad) :
    HasDerivAt (radial p) (p.1,p.2.1,p.2.2.1,0) 0 := by
  have hh (a : ℝ) : HasDerivAt (fun r => (1+r)*a) a 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_add 1).mul_const a)
  exact (hh p.1).prodMk ((hh p.2.1).prodMk ((hh p.2.2.1).prodMk
    (hasDerivAt_const 0 p.2.2.2)))

lemma radial_zero {p : Quad} (hf : Columnar F) (hv : F (point h b p) = 0) :
    grad F h b p (p.1,p.2.1,p.2.2.1,0) = 0 := by
  have h₀ : p = radial p 0 := by simp [radial]
  have H := path hf h b (radial_path p) h₀
  have ee : (fun t => F (point h b (radial p t))) = fun _ => (0 : ℝ) := by
    ext t
    rw [radial_eval hf,hv,mul_zero]
  rw [ee] at H
  exact H.unique (hasDerivAt_const 0 0)

lemma slots (L : Quad →L[ℝ] ℝ) (c l y z : ℝ) :
    L (c,l,y,z) = c*L (1,0,0,0) + l*L (0,1,0,0) +
      y*L (0,0,1,0) + z*L (0,0,0,1) := by
  have he : (c,l,y,z) = c • ((1,0,0,0) : Quad) + l • ((0,1,0,0) : Quad) +
      y • ((0,0,1,0) : Quad) + z • ((0,0,0,1) : Quad) := by
    ext <;> simp
  rw [he,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul]
  rfl

namespace Base
variable (P : Base) {N k : ℕ} {L Q : ℝ}

def center : Quad := (P.c,P.l,1,P.z)
def slope (N k : ℕ) (L : ℝ) := grad (axisGap N k L) P.h P.b P.center

/-- Two real amplitude equations and a specified shape derivative. -/
structure Critical (P : Base) (N k : ℕ) (L Q : ℝ) : Prop where
  zero : axisGap N k L (point P.h P.b P.center) = 0
  c : P.slope N k L (1,0,0,0) = 0
  l : P.slope N k L (0,1,0,0) = 0
  z : P.slope N k L (0,0,0,1) = Q*(1-2*P.h)

variable {P}
lemma Critical.vanish (T : P.Critical N k L Q) :
    P.slope N k L (0,0,1,0) = 0 := by
  have he : P.slope N k L (P.c,P.l,1,0) = 0 := radial_zero (Chart.axis N k L) T.zero
  rw [slots,T.c,T.l] at he
  simpa only [mul_zero,add_zero,zero_mul,one_mul,zero_add] using he

lemma Critical.vector (T : P.Critical N k L Q) (c l y z : ℝ) :
    P.slope N k L (c,l,y,z) = Q*((1-2*P.h)*z) := by
  rw [slots,T.c,T.l,T.vanish,T.z]
  ring

theorem Critical.shape (T : P.Critical N k L Q) : P.AtShape N k L Q := by
  intro x y z
  let f := fun r : ℝ => (P.c,P.l+r*x,1+r*y,P.z+r*z)
  have he : P.center = f 0 := by simp [center,f]
  have h (a b : ℝ) : HasDerivAt (fun r => a+r*b) b 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a)
  have hf : HasDerivAt f (0,x,y,z) 0 :=
    (hasDerivAt_const 0 P.c).prodMk ((h P.l x).prodMk ((h 1 y).prodMk (h P.z z)))
  constructor
  · simpa only [point,center,curve,mul_zero,zero_mul,add_zero] using T.zero
  · exact (path (Chart.axis N k L) P.h P.b hf he).congr_deriv (T.vector 0 x y z)

end Base
end MarkTrace.ProfileEval
end
end

-- AxisEnergy
section
noncomputable section
namespace MarkTrace.ProfileEval

def energy (N k : ℕ) (h b : ℝ) (u : Quad) :=
  P N k 0*u.1^2 + P N k 1*u.2.1^2 + 2*P N k 2*u.2.2.1^2*E h b u.2.2.2

def ratio (N k : ℕ) (h b : ℝ) (u : Quad) :=
  numerator (point h b u) (P N k) (T N k) / (energy N k h b u)^2

theorem denominator_eq (N k : ℕ) (h b : ℝ) (u : Quad) :
    denominator (point h b u) (P N k) = energy N k h b u ^ 2 := by
  simp only [energy,point,model,denominator]
  ring

lemma energy_smooth (N k : ℕ) (h b : ℝ) (u : Quad) :
    DifferentiableAt ℝ (energy N k h b) u := by
  unfold energy E
  fun_prop

theorem residual (N k : ℕ) (h b L : ℝ) (u : Quad)
    (hm : energy N k h b u ≠ 0) :
    ratio N k h b u = L - axisGap N k L (point h b u)/(energy N k h b u)^2 := by
  unfold ratio axisGap
  rw [denominator_eq]
  field_simp
  ring

namespace Base
variable {P : Base} {N k : ℕ} {L Q : ℝ}

lemma energy_pos (P : Base) (hk : k ≤ N) : 0 < energy N k P.h P.b P.center := by
  have h0 : 0 < MarkTrace.P N k 0 := by
    have h := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.choose_pos hk)
    unfold MarkTrace.P SliceMoments.pc
    simp only [Nat.sub_zero]
    positivity
  have h1 : 0 ≤ MarkTrace.P N k 1 := by unfold MarkTrace.P SliceMoments.pc;positivity
  have h2 : 0 ≤ MarkTrace.P N k 2 := by unfold MarkTrace.P SliceMoments.pc;positivity
  have hc := P.hc
  have he := P.hE
  dsimp [center,energy]
  positivity

theorem Critical.ratio_at (T : P.Critical N k L Q) (hk : k ≤ N) :
    ratio N k P.h P.b P.center = L := by
  rw [residual N k P.h P.b L P.center (P.energy_pos hk).ne',T.zero,zero_div,sub_zero]

/-- Derivative along an arbitrary stationary branch. In particular, no
derivative bounds for its two nuisance amplitudes enter the enclosure. -/
theorem Critical.deriv_ratio (T : P.Critical N k L Q) (hk : k ≤ N)
    {f : ℝ → Quad} {x c l y z : ℝ} (hf : HasDerivAt f (c,l,y,z) x)
    (hp : P.center = f x) :
    HasDerivAt (fun a => ratio N k P.h P.b (f a))
      (-(Q*((1-2*P.h)*z))/(energy N k P.h P.b (f x))^2) x := by
  have hm : 0 < energy N k P.h P.b (f x) := hp ▸ P.energy_pos hk
  have g : HasDerivAt (fun a => axisGap N k L (point P.h P.b (f a)))
      (Q*((1-2*P.h)*z)) x :=
    (path (Chart.axis N k L) P.h P.b hf hp).congr_deriv (T.vector c l y z)
  have h := ((energy_smooth N k P.h P.b (f x)).hasFDerivAt.comp_hasDerivAt x hf)
  have h₀ := T.zero
  rw [hp] at h₀
  have hv := (g.div (h.pow 2) (pow_ne_zero 2 hm.ne')).const_sub L
  refine (hv.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Pi.pow_apply,Function.comp_apply,h₀,zero_mul,sub_zero]
    field_simp
  · have e := h.continuousAt.eventually_ne hm.ne'
    filter_upwards [e] with a ha using residual N k P.h P.b L (f a) ha

end Base
end MarkTrace.ProfileEval
end
end

-- AxisPoly
section
/-!
A polynomial form of the 23-slot evaluation. Odd powers of the amplitude
are kept separate for the regular chart at the central slice.
-/
noncomputable section
namespace MarkTrace.ProfileEval

structure Polynomial where
  P : ℝ
  D : ℝ
  F : ℝ
  I : ℝ
  L : ℝ
  K : ℝ
  C1 : ℝ
  C0 : ℝ
  B1 : ℝ
  B0 : ℝ

namespace Polynomial
variable (A : Polynomial)

def fourth (c l y : ℝ) :=
  c^4 + 6*c^2*(A.P*l^2+A.D*y^2) + 12*c*A.D*l^2*y + A.F*c*y^3 +
  A.I*l^2*y^2 + A.L*l^4 + A.K*y^4 +
  l^3*(c*A.C1+y*A.C0) + l*y^2*(c*A.B1+y*A.B0)

def second (c l y : ℝ) := c^2+A.P*l^2+A.D*y^2

def dc (c l : ℝ) :=
  4*c^3 + 12*c*(A.P*l^2+A.D) + 12*A.D*l^2 + A.F + l^3*A.C1+l*A.B1

def dl (c l : ℝ) :=
  12*c^2*A.P*l + 24*c*A.D*l + 2*A.I*l + 4*A.L*l^3 +
  3*l^2*(c*A.C1+A.C0) + (c*A.B1+A.B0)

def dy (c l : ℝ) :=
  12*c^2*A.D+12*c*A.D*l^2 + 3*A.F*c + 2*A.I*l^2 + 4*A.K +
  l^3*A.C0+l*(2*c*A.B1+3*A.B0)

theorem euler (c l : ℝ) :
    4*A.fourth c l 1 = A.dc c l*c+A.dl c l*l+A.dy c l := by
  unfold fourth dc dl dy
  ring

/-- Coefficients read from the actual graph moments. -/
def ofTerms (p r : ℕ → ℝ) (h e f j a t q d : ℝ) : Polynomial :=
  ⟨p 1,2*p 2*e,32*e*(p 3*f+2*(p 2-p 3)*j),
    e*(12*p 3+48*p 3*e+24*(4*p 2-6*p 3)*(h+t*q)+96*(p 2-p 3)*(h+t*q-h*e)),
    3*p 2+(4*p 1-6*p 2)*(h+t^2),
    e*(12*p 4*e+48*p 4*(f^2+e*(h+q^2)+d)+48*(4*p 3-6*p 4)*e*(h+q^2)+
      8*(16*p 2-48*p 3+36*p 4)*(j^2+d)+384*(p 3-p 4)*(f*j-d)),
    -8*r 1*t,-48*r 2*e*t,-96*r 2*e*q,
    -192*r 3*e*q*(e+f-a)+32*(12*r 3-8*r 2)*e*q*(j+a)⟩

def ofRow (p r : ℕ → ℝ) (h b z : ℝ) : Polynomial :=
  ofTerms p r h (E h b z) (g h b z) (u h b z) (ProfileEval.A h b z) (t h z) (q h z) (ProfileEval.D h b z)

set_option maxHeartbeats 3200000 in
theorem model_fourth (p r : ℕ → ℝ) (hp : p 0=1) (h b z c l y : ℝ) :
    numerator (model h b z c l y) p r = (ofRow p r h b z).fourth c l y := by
  simp only [fourth,ofRow,ofTerms,numerator,model,hp]
  ring

theorem model_second (p r : ℕ → ℝ) (hp : p 0=1) (h b z c l y : ℝ) :
    p 0*c^2+p 1*l^2+2*p 2*y^2*E h b z = (ofRow p r h b z).second c l y := by
  simp only [second,ofRow,ofTerms,hp]
  ring

lemma p0 {N k : ℕ} (hk : k ≤ N) : MarkTrace.P N k 0 = 1 := by
  unfold MarkTrace.P SliceMoments.pc
  simp only [Nat.sub_zero,Nat.mul_zero,pow_zero,one_mul]
  exact div_self (Nat.cast_pos (α:=ℝ) |>.mpr (Nat.choose_pos hk)).ne'

def axis (N k : ℕ) (h b z : ℝ) := ofRow (MarkTrace.P N k) (T N k) h b z

theorem gap {N k : ℕ} (hk : k ≤ N) (h b z c l y L : ℝ) :
    axisGap N k L (model h b z c l y) =
      L * ((axis N k h b z).second c l y)^2 - (axis N k h b z).fourth c l y := by
  unfold axisGap axis
  rw [model_fourth _ _ (p0 hk)]
  have := denominator_eq N k h b (c,l,y,z)
  dsimp [point,energy] at this
  rw [this,model_second _ (T N k) (p0 hk)]

end Polynomial
end MarkTrace.ProfileEval
end
end

-- AxisAmp
section
noncomputable section
namespace MarkTrace.ProfileEval

namespace Polynomial
variable (A : Polynomial)

private lemma slope (a b d v L m : ℝ) (f : ℝ → ℝ) (hf : DifferentiableAt ℝ f 0) :
    HasDerivAt (fun r => L*(m+a*r+b*r^2)^2-(v+d*r+r^2*f r))
      (2*L*m*a-d) 0 := by
  have z := hasDerivAt_id' (0:ℝ)
  have y := hasDerivAt_pow 2 (0:ℝ)
  have g := (((((z.const_mul a).const_add m).add (y.const_mul b)).pow 2).const_mul L).sub
    (((z.const_mul d).const_add v).add (y.mul hf.hasDerivAt))
  apply g.congr_deriv
  norm_num
  ring

theorem c_slope (c l L : ℝ) :
    HasDerivAt (fun r => L*(A.second (c+r) l 1)^2-A.fourth (c+r) l 1)
      (4*L*A.second c l 1*c-A.dc c l) 0 := by
  let f := fun r => 6*(c^2+A.P*l^2+A.D)+r*(4*c+r)
  have h := slope (2*c) 1 (A.dc c l) (A.fourth c l 1) L (A.second c l 1) f
    (by unfold f; fun_prop)
  rw [show (fun r => L*(A.second (c+r) l 1)^2-A.fourth (c+r) l 1) =
      fun r => L*(A.second c l 1+2*c*r+1*r^2)^2-(A.fourth c l 1+A.dc c l*r+r^2*f r) by
    ext r
    unfold second fourth dc f
    ring]
  exact h.congr_deriv (by ring)

theorem l_slope (c l L : ℝ) :
    HasDerivAt (fun r => L*(A.second c (l+r) 1)^2-A.fourth c (l+r) 1)
      (4*L*A.second c l 1*A.P*l-A.dl c l) 0 := by
  let f := fun r => 6*c^2*A.P+12*c*A.D+A.I+A.L*(6*l^2+r*(4*l+r))+
    (3*l+r)*(c*A.C1+A.C0)
  have h := slope (2*A.P*l) A.P (A.dl c l) (A.fourth c l 1) L (A.second c l 1) f
    (by unfold f; fun_prop)
  rw [show (fun r => L*(A.second c (l+r) 1)^2-A.fourth c (l+r) 1) =
      fun r => L*(A.second c l 1+2*A.P*l*r+A.P*r^2)^2-
        (A.fourth c l 1+A.dl c l*r+r^2*f r) by
    ext r
    unfold second fourth dl f
    ring]
  exact h.congr_deriv (by ring)

structure Fixed (A : Polynomial) (c l Y : ℝ) : Prop where
  c0 : A.dc c l = 4*Y*c
  l0 : A.dl c l = 4*Y*A.P*l
  y0 : A.dy c l = 4*Y*A.D

theorem Fixed.value {A : Polynomial} {c l Y : ℝ} (T : A.Fixed c l Y) :
    A.fourth c l 1 = Y*A.second c l 1 := by
  have h := A.euler c l
  rw [T.c0,T.l0,T.y0] at h
  unfold second
  linear_combination h/4

end Polynomial

namespace Base
open _root_.MarkTrace.ProfileEval.Polynomial

variable (P : Base) {N k : ℕ} (hk : k ≤ N)
def coeff (N k : ℕ) := Polynomial.axis N k P.h P.b P.z

include hk in
lemma en :
    energy N k P.h P.b P.center = (P.coeff N k).second P.c P.l 1 :=
  model_second (MarkTrace.P N k) (T N k) (p0 hk) _ _ _ _ _ _

include hk in
lemma c_slope (L : ℝ) :
    P.slope N k L (1,0,0,0) =
      4*L*(P.coeff N k).second P.c P.l 1*P.c-(P.coeff N k).dc P.c P.l := by
  let f : ℝ → Quad := fun r => (P.c+r,P.l,1,P.z)
  have h : HasDerivAt f (1,0,0,0) 0 := ((hasDerivAt_id' (0:ℝ)).const_add P.c).prodMk
    (hasDerivAt_const 0 (P.l,(1:ℝ),P.z))
  have e := path (Chart.axis N k L) P.h P.b h (show P.center = f 0 by simp [center,f])
  apply e.unique
  simp only [f,point,Polynomial.gap hk]
  exact (P.coeff N k).c_slope P.c P.l L

include hk in
lemma l_slope (L : ℝ) :
    P.slope N k L (0,1,0,0) =
      4*L*(P.coeff N k).second P.c P.l 1*(P.coeff N k).P*P.l-(P.coeff N k).dl P.c P.l := by
  let f : ℝ → Quad := fun r => (P.c,P.l+r,1,P.z)
  have h : HasDerivAt f (0,1,0,0) 0 := (hasDerivAt_const 0 P.c).prodMk
    (((hasDerivAt_id' (0:ℝ)).const_add P.l).prodMk (hasDerivAt_const 0 ((1:ℝ),P.z)))
  have e := path (Chart.axis N k L) P.h P.b h (show P.center = f 0 by simp [center,f])
  apply e.unique
  simp only [f,point,Polynomial.gap hk]
  exact (P.coeff N k).l_slope P.c P.l L

include hk in
theorem fixed {Q Y L : ℝ} (h : (P.coeff N k).Fixed P.c P.l Y)
    (hl : L*(P.coeff N k).second P.c P.l 1 = Y)
    (hz : P.slope N k L (0,0,0,1) = Q*(1-2*P.h)) :
    P.Critical N k L Q := by
  refine ⟨?_,?_,?_,hz⟩
  · unfold point center
    simp only [Polynomial.gap hk]
    change L*(P.coeff N k).second P.c P.l 1^2 - (P.coeff N k).fourth P.c P.l 1 = 0
    rw [h.value,← hl]
    ring
  · rw [P.c_slope hk,h.c0,← hl]
    ring
  · rw [P.l_slope hk,h.l0,← hl]
    ring

end Base
end MarkTrace.ProfileEval
end
end

-- AxisNorm
section
noncomputable section
namespace MarkTrace.ProfileEval

/-- Exact reduced inputs. Lowercase suffixes are first divided differences
at e² = 0. All six even coefficients stay finite in that limit. -/
structure Regular where
  P : ℝ
  D : ℝ
  F : ℝ
  I : ℝ
  L : ℝ
  K : ℝ
  C1 : ℝ
  C0 : ℝ
  B1 : ℝ
  B0 : ℝ
  p : ℝ
  d : ℝ
  f : ℝ
  i : ℝ
  k : ℝ

namespace Regular
variable (J : Regular) (e d w c v : ℝ)

structure Law (J : Regular) (e : ℝ) : Prop where
  hp : J.P = 1+e^2*J.p
  hd : J.D = 2+e^2*J.d
  hf : J.F = 32+e^2*J.f
  hi : J.I = 60+e^2*J.i
  hk : J.K = 60+e^2*J.k
  hn : J.D ≠ 0

def poly : Polynomial :=
  ⟨J.P,J.D,J.F,J.I,J.L,J.K,e^3*d*w*J.C1,e^3*d*w*J.C0,e^3*d*w*J.B1,e^3*d*w*J.B0⟩

def residue :=
  3*c*(J.f-16*J.d)+4*(J.k-30*J.d)+v^2*(12*c*J.D+2*J.I)+
    e^2*w*d*v*(2*c*J.B1+3*J.B0+e^2*v^2*J.C0)

def V := J.residue e d w c v / (4*J.D)

def Y := 3*c^2+12*c+30+e^2*J.V e d w c v

def m := c^2+J.D+J.P*e^2*v^2

def first :=
  c^3+3*c*(J.D+e^2*J.P*v^2)+3*J.D*e^2*v^2+J.F/4+
    e^4*w*d*v*(J.B1+e^2*v^2*J.C1)/4-J.Y e d w c v*c

def second :=
  v*(6*c*(J.d-2*J.p)+(J.i-60*J.p)/2+J.L*v^2-J.P*J.V e d w c v)+
    w*d*(c*J.B1+J.B0+3*e^2*v^2*(c*J.C1+J.C0))/4

lemma energy_eq :
    (J.poly e d w).second c (e*v) 1 = J.m e c v := by
  dsimp [m,Polynomial.second,poly]
  ring

lemma first_eq :
    (J.poly e d w).dc c (e*v) = 4*J.Y e d w c v*c + 4*J.first e d w c v := by
  dsimp [Polynomial.dc,poly,first]
  ring

lemma second_eq (h : J.Law e) :
    (J.poly e d w).dl c (e*v) =
      4*J.Y e d w c v*J.P*(e*v) + 4*e^3*J.second e d w c v := by
  dsimp [Polynomial.dl,poly,second,Y]
  linear_combination 24*e*c*v*h.hd + 2*e*v*h.hi - (48*e*c*v+120*e*v)*h.hp

lemma third_eq (h : J.Law e) :
    (J.poly e d w).dy c (e*v) = 4*J.Y e d w c v*J.D := by
  have hv : 4*J.D*J.V e d w c v = J.residue e d w c v := by
    rw [V,mul_div_cancel₀ _ (mul_ne_zero (by norm_num) h.hn)]
  unfold residue at hv
  dsimp [Polynomial.dy,poly,Y]
  linear_combination 3*c*h.hf + 4*h.hk - (48*c+120)*h.hd - e^2*hv

theorem fixed (h : J.Law e)
    (ha : J.first e d w c v = 0) (hb : J.second e d w c v = 0) :
    (J.poly e d w).Fixed c (e*v) (J.Y e d w c v) := by
  refine ⟨?_,?_,J.third_eq _ _ _ _ _ h⟩
  · rw [first_eq,ha,mul_zero,add_zero]
  · rw [second_eq _ _ _ _ _ _ h,hb,mul_zero,add_zero]
    rfl

end Regular
end MarkTrace.ProfileEval
end
end

-- AxisRate
section
noncomputable section
namespace MarkTrace.ProfileEval

namespace Polynomial
structure Rate (f : ℝ → Polynomial) (z : ℝ) (A : Polynomial) : Prop where
  P : HasDerivAt (fun r => (f r).P) A.P z
  D : HasDerivAt (fun r => (f r).D) A.D z
  F : HasDerivAt (fun r => (f r).F) A.F z
  I : HasDerivAt (fun r => (f r).I) A.I z
  L : HasDerivAt (fun r => (f r).L) A.L z
  K : HasDerivAt (fun r => (f r).K) A.K z
  C1 : HasDerivAt (fun r => (f r).C1) A.C1 z
  C0 : HasDerivAt (fun r => (f r).C0) A.C0 z
  B1 : HasDerivAt (fun r => (f r).B1) A.B1 z
  B0 : HasDerivAt (fun r => (f r).B0) A.B0 z

variable {f : ℝ → Polynomial} {z : ℝ} {A : Polynomial} (c l : ℝ)

theorem Rate.de (h : Rate f z A) :
    HasDerivAt (fun r => (f r).second c l 1) (A.P*l^2+A.D) z := by
  have d := ((h.P.mul_const (l^2)).const_add (c^2)).add (h.D.mul_const ((1:ℝ)^2))
  exact d.congr_deriv (by ring)

theorem Rate.df (h : Rate f z A) :
    HasDerivAt (fun r => (f r).fourth c l 1) (A.fourth c l 1-c^4) z := by
  have a := ((((h.P.mul_const (l^2)).add (h.D.mul_const ((1:ℝ)^2))).const_mul
    (6*c^2)).const_add (c^4)).add (((h.D.const_mul (12*c)).mul_const (l^2)).mul_const 1)
  have b := ((a.add ((h.F.mul_const c).mul_const ((1:ℝ)^3))).add
    ((h.I.mul_const (l^2)).mul_const ((1:ℝ)^2))).add (h.L.mul_const (l^4))
  have g := ((b.add (h.K.mul_const ((1:ℝ)^4))).add
    (((h.C1.const_mul c).add (h.C0.const_mul 1)).const_mul (l^3))).add
      (((h.B1.const_mul c).add (h.B0.const_mul 1)).const_mul (l*(1:ℝ)^2))
  exact g.congr_deriv (by unfold fourth;ring)

theorem Rate.gap (h : Rate f z A) (L : ℝ) :
    HasDerivAt (fun r => L*((f r).second c l 1)^2-(f r).fourth c l 1)
      (2*L*(f z).second c l 1*(A.P*l^2+A.D)-(A.fourth c l 1-c^4)) z := by
  have e := (((h.de c l).pow 2).const_mul L).sub (h.df c l)
  apply e.congr_deriv
  norm_num
  ring

end Polynomial

namespace Base
variable (P : Base) {N k : ℕ}

theorem z_slope (hk : k ≤ N) (L : ℝ) {T : Polynomial}
    (h : Polynomial.Rate (Polynomial.axis N k P.h P.b) P.z T) :
    P.slope N k L (0,0,0,1) =
      2*L*(P.coeff N k).second P.c P.l 1*(T.P*P.l^2+T.D)-(T.fourth P.c P.l 1-P.c^4) := by
  let f : ℝ → Quad := fun r => (P.c,P.l,1,r)
  have hf : HasDerivAt f (0,0,0,1) P.z := (hasDerivAt_const P.z P.c).prodMk
    ((hasDerivAt_const P.z P.l).prodMk ((hasDerivAt_const P.z 1).prodMk (hasDerivAt_id' P.z)))
  have e := path (Chart.axis N k L) P.h P.b hf (show P.center = f P.z from rfl)
  apply e.unique
  simp only [f,point,Polynomial.gap hk]
  exact h.gap P.c P.l L

end Base
end MarkTrace.ProfileEval
end
end

-- AxisDrift
section
noncomputable section
namespace MarkTrace.ProfileEval

/-- Scaled shape derivatives of the even coefficients and of the
coefficients multiplying the common odd factor. -/
structure Turn where
  D : ℝ
  F : ℝ
  I : ℝ
  L : ℝ
  K : ℝ
  C0 : ℝ
  B1 : ℝ
  B0 : ℝ

namespace Turn
variable (R : Turn) (J : Regular) (e d w h δ ξ c v : ℝ)

def dot : Polynomial :=
  let a := (1-2*h)*e^2*δ
  let b := (1-2*h)*e*δ
  ⟨0,a*R.D,a*R.F,a*R.I,a*R.L,a*R.K,
    b*ξ*J.C1, b*(ξ*J.C0+e^4*d*w*R.C0),
    b*(ξ*J.B1+e^4*d*w*R.B1),b*(ξ*J.B0+e^4*d*w*R.B0)⟩

def gradient :=
  (6*c^2+12*c*e^2*v^2-2*J.Y e d w c v)*R.D+c*R.F+
  R.I*e^2*v^2+R.L*e^4*v^4+R.K+
  v*ξ*(c*J.B1+J.B0+e^2*v^2*(c*J.C1+J.C0))+
  e^4*d*w*v*(c*R.B1+R.B0+e^2*v^2*R.C0)

theorem formula :
    let T := R.dot J e d w h δ ξ
    2*J.Y e d w c v*(T.P*(e*v)^2+T.D)-(T.fourth c (e*v) 1-c^4) =
      (-e^2*δ*R.gradient J e d w ξ c v)*(1-2*h) := by
  dsimp [gradient,dot,Polynomial.fourth]
  ring

end Turn

namespace Base

/-- A finite polynomial input for a real profile. In the central chart
δ=d, ξ=1. On either displaced arc δ=1, ξ=d. -/
structure Input (P : Base) (N k : ℕ) where
  e : ℝ
  d : ℝ
  w : ℝ
  v : ℝ
  δ : ℝ
  ξ : ℝ
  J : Regular
  R : Turn
  amplitude : P.l = e*v
  law : J.Law e
  table : P.coeff N k = J.poly e d w
  rates : Polynomial.Rate (Polynomial.axis N k P.h P.b) P.z (R.dot J e d w P.h δ ξ)

namespace Input
variable {P : Base} {N k : ℕ} (A : P.Input N k)

def L := A.J.Y A.e A.d A.w P.c A.v / A.J.m A.e P.c A.v
def Q := -A.e^2*A.δ*A.R.gradient A.J A.e A.d A.w A.ξ P.c A.v

def Root := A.J.first A.e A.d A.w P.c A.v = 0 ∧ A.J.second A.e A.d A.w P.c A.v = 0

lemma l_eq (hk : k ≤ N) :
    A.L*(P.coeff N k).second P.c P.l 1 = A.J.Y A.e A.d A.w P.c A.v := by
  have e := P.energy_pos hk
  rw [P.en hk,A.table,A.amplitude,Regular.energy_eq] at e
  rw [L,A.table,A.amplitude,Regular.energy_eq,div_mul_cancel₀ _ e.ne']

theorem critical (hk : k ≤ N) (h : A.Root) : P.Critical N k A.L A.Q := by
  refine P.fixed hk ?_ (A.l_eq hk) ?_
  · rw [A.table,A.amplitude]
    exact A.J.fixed _ _ _ _ _ A.law h.1 h.2
  · rw [P.z_slope hk A.L A.rates,mul_assoc 2 A.L _,A.l_eq hk,A.amplitude]
    exact A.R.formula A.J A.e A.d A.w P.h A.δ A.ξ P.c A.v

theorem ratio_critical (hk : k ≤ N) (h : A.Root) :
    P.Critical N k (ratio N k P.h P.b P.center) A.Q := by
  rw [(A.critical hk h).ratio_at hk]
  exact A.critical hk h

end Input
end Base
end MarkTrace.ProfileEval
end
end

-- AxisMatch
section
noncomputable section
namespace MarkTrace.ProfileEval
open Set

namespace Base.Data

lemma pair {X Y : Base} (A : X.Data) (B : Y.Data)
    (hh : Y.h=X.h) (hb : Y.b=X.b)
    (hc : 512*Real.sqrt X.h*|X.c-Y.c| ≤ (1-X.h)*(X.c+Y.c))
    (hz : 12*|X.z/X.l-Y.z/Y.l| ≤ A.w/X.l+B.w/Y.l) :
    A.spec.data.compatible B.spec.data := by
  constructor
  · have wx := A.hw
    have wy := B.hw
    have cx := X.hc
    have cy := Y.hc
    have hh' := X.hh
    have h1 := X.eta_pos
    have e : (1+X.b)*X.h/X.c-(1+X.b)*X.h/Y.c =
        ((1+X.b)*X.h)/(X.c*Y.c)*(Y.c-X.c) := by field_simp
    dsimp [spec,SliceCubic.Spec.data]
    rw [hh,hb,e,abs_mul,abs_sub_comm,abs_of_pos
       (div_pos (mul_pos h1 hh') (mul_pos cx cy))]
    field_simp
    have h := mul_le_mul_of_nonneg_left hc
      (show 0 ≤ (1+X.b)*Real.sqrt X.h by positivity)
    have hs := Real.sq_sqrt hh'.le
    linear_combination h - 512*(1+X.b)*|X.c-Y.c| * hs +
      (Real.sqrt X.h)*(X.c+Y.c)*X.eta
  · dsimp [spec,SliceCubic.Spec.data]
    rw [show 2*(X.z/2) = X.z by ring,show 2*(Y.z/2) = Y.z by ring]
    exact hz

end Base.Data

end MarkTrace.ProfileEval
end
end

-- MiddleBall
section
/-! Centred binary intervals.  All tests return false after division across zero.
The kernel only computes on natural numbers and signed integers. -/
namespace MarkTrace.Safe
def unit : ℕ := 2^124

structure Ball where
  m : ℤ
  r : ℕ
  ok : Bool := true

namespace Ball
def of (x : ℤ) : Ball := ⟨x*unit,0,true⟩
def plus (a b : Ball) : Ball := ⟨a.m+b.m,a.r+b.r,a.ok && b.ok⟩
def neg (a : Ball) : Ball := ⟨-a.m,a.r,a.ok⟩
def times (a b : Ball) : Ball :=
  ⟨(a.m*b.m)/unit,(a.m.natAbs*b.r+b.m.natAbs*a.r+a.r*b.r)/unit+2,a.ok && b.ok⟩
def reciprocal (a : Ball) : Ball :=
  ⟨(unit:ℤ)^2/a.m,(unit^2*a.r)/(a.m.natAbs*(a.m.natAbs-a.r))+2,
      a.ok && decide (a.r < a.m.natAbs)⟩
def magnitude (a : Ball) : Ball := ⟨a.m.natAbs,a.r,a.ok⟩

instance (n : ℕ) : OfNat Ball n := ⟨of n⟩
instance : Add Ball := ⟨plus⟩
instance : Neg Ball := ⟨neg⟩
instance : Sub Ball := ⟨fun x y => x + -y⟩
instance : Mul Ball := ⟨times⟩
instance : Inv Ball := ⟨reciprocal⟩
instance : Div Ball := ⟨fun x y => x * y⁻¹⟩
def power (x : Ball) : ℕ → Ball
| 0 => 1
| 1 => x
| n+2 => power x (n+1) * x
instance : Pow Ball ℕ := ⟨power⟩
def pos (a : Ball) := a.ok && decide ((a.r:ℤ)<a.m)
def nn (a : Ball) := a.ok && decide ((a.r:ℤ)≤a.m)
def apart (a : Ball) := a.ok && decide (a.r<a.m.natAbs)
def le (a b : Ball) := nn (b-a)
def lt (a b : Ball) := pos (b-a)

def Holds (a : Ball) (x : ℝ) : Prop := a.ok = true → |(unit:ℝ)*x-a.m| ≤ a.r

theorem unit_pos : 0 < unit := by unfold unit; positivity
theorem fp : 0 < (unit:ℝ) := by exact_mod_cast unit_pos

variable {x y : ℝ} {a b : Ball}

theorem Holds.ofInt (i : ℤ) : (of i).Holds (i:ℝ) := by
  intro _
  simp [of,mul_comm]

theorem Holds.ofNat (n : ℕ) : (of n).Holds (n:ℝ) := by
  simpa using ofInt n

theorem Holds.one : (1:Ball).Holds 1 := by
  rw [← Int.cast_one (R:=ℝ)]
  exact ofInt 1

theorem Holds.zero : (0:Ball).Holds 0 := by
  rw [← Int.cast_zero (R:=ℝ)]
  exact ofInt 0

theorem Holds.add (ha : a.Holds x) (hb : b.Holds y) : (a+b).Holds (x+y) := by
  intro h
  obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp (show (a.ok && b.ok) = true from h)
  change |(unit:ℝ)*(x+y)-((a.m+b.m:ℤ):ℝ)| ≤ ((a.r+b.r:ℕ):ℝ)
  push_cast
  rw [show (unit:ℝ)*(x+y)-(a.m+b.m) = (unit*x-a.m)+(unit*y-b.m) by ring]
  exact (abs_add_le _ _).trans (add_le_add (ha i) (hb j))

theorem Holds.neg (ha : a.Holds x) : (-a).Holds (-x) := by
  intro h
  change |(unit:ℝ)*(-x)-((-a.m:ℤ):ℝ)| ≤ (a.r:ℝ)
  rw [Int.cast_neg,show (unit:ℝ)*(-x)- -a.m = -(unit*x-a.m) by ring,abs_neg]
  exact ha h

theorem Holds.sub (ha : a.Holds x) (hb : b.Holds y) : (a-b).Holds (x-y) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

lemma mag (m : ℤ) : (m.natAbs:ℝ) = |(m:ℝ)| := by
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

lemma int_quot (z k : ℤ) (hk : k ≠ 0) :
    |(z:ℝ)/k-((z/k:ℤ):ℝ)| ≤ 1 := by
  have k0 : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have e : (((z/k:ℤ):ℝ))*k+((z%k:ℤ):ℝ) = (z:ℝ) := by
    exact_mod_cast Int.ediv_mul_add_emod z k
  rw [div_sub' k0,abs_div,div_le_iff₀ (abs_pos.mpr k0),one_mul]
  rw [show (z:ℝ)-k*((z/k:ℤ):ℝ)=((z%k:ℤ):ℝ) by linarith only [e]]
  have a : 0 ≤ ((z%k:ℤ):ℝ) := by exact_mod_cast Int.emod_nonneg z hk
  rw [abs_of_nonneg a,←mag]
  have u := Int.cast_le (R:=ℝ) |>.mpr (Int.emod_lt z hk).le
  rw [Int.cast_natCast] at u
  exact u

lemma nat_quot (z k : ℕ) (hk : 0 < k) :
    (z:ℝ)/k ≤ ((z/k:ℕ):ℝ)+1 := by
  rw [div_le_iff₀ (by exact_mod_cast hk : 0 < (k:ℝ)),mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ z hk).le

lemma rounded {x y : ℝ} (z k : ℤ) (p q : ℕ) (hk : k ≠ 0) (hq : 0 < q)
    (ey : y=(z:ℝ)/k) (v : |x-y| ≤ (p:ℝ)/q) :
    |x-((z/k:ℤ):ℝ)| ≤ (((p/q+2:ℕ)):ℝ) := by
  have d := int_quot z k hk
  rw [← ey] at d
  refine (abs_sub_le _ y _).trans ?_
  push_cast
  linarith only [v,nat_quot p q hq,d]

theorem Holds.mul (ha : a.Holds x) (hb : b.Holds y) : (a*b).Holds (x*y) := by
  intro h
  obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp (show (a.ok && b.ok) = true from h)
  change |(unit:ℝ)*(x*y) - (((a.m*b.m)/unit:ℤ):ℝ)| ≤
    (( (a.m.natAbs*b.r+b.m.natAbs*a.r+a.r*b.r)/unit+2 : ℕ):ℝ)
  apply rounded (y:=(a.m:ℝ)*b.m/unit) _ _ _ _ (by exact_mod_cast unit_pos.ne') unit_pos (by push_cast; rfl)
  push_cast
  rw [mag,mag,le_div_iff₀ fp]
  have mulabs (t : ℝ) : |t| * unit = |t*unit| := by rw [abs_mul,abs_of_pos fp]
  rw [mulabs]
  have e : ((unit:ℝ)*(x*y) - a.m*b.m/unit)*unit =
      a.m*(unit*y-b.m)+b.m*(unit*x-a.m)+(unit*x-a.m)*(unit*y-b.m) := by
    rw [sub_mul,div_mul_cancel₀ _ fp.ne']
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ha i) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul (ha i) (hb j) (abs_nonneg _) (Nat.cast_nonneg _)

lemma away (ha : a.Holds x) (h : a.ok=true) (k : a.r < a.m.natAbs) :
    0 < |(a.m:ℝ)|-(a.r:ℝ) ∧ |(a.m:ℝ)|-(a.r:ℝ) ≤ |(unit:ℝ)*x| := by
  constructor
  · rw [sub_pos,←mag]; exact_mod_cast k
  · have e := abs_sub_abs_le_abs_sub (a.m:ℝ) (unit*x)
    rw [abs_sub_comm] at e
    linarith only [e,ha h]

theorem Holds.inv (ha : a.Holds x) : (a⁻¹).Holds x⁻¹ := by
  intro H
  obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp
    (show (a.ok && decide (a.r<a.m.natAbs)) = true from H)
  have k := of_decide_eq_true j
  have hg := away ha i k
  have hm : 0 < |(a.m:ℝ)| := lt_of_le_of_lt (Nat.cast_nonneg a.r) (sub_pos.mp hg.1)
  have hx := abs_pos.mp (hg.1.trans_le hg.2)
  have hu : x ≠ 0 := right_ne_zero_of_mul hx
  have hz : a.m ≠ 0 := by exact_mod_cast (abs_pos.mp hm)
  have ht : 0 < a.m.natAbs*(a.m.natAbs-a.r) := Nat.mul_pos ((Nat.zero_le _).trans_lt k) (Nat.sub_pos_of_lt k)
  change |(unit:ℝ)*x⁻¹-(((unit:ℤ)^2/a.m:ℤ):ℝ)| ≤
    ((unit^2*a.r/(a.m.natAbs*(a.m.natAbs-a.r))+2:ℕ):ℝ)
  apply rounded (y:=(unit:ℝ)^2/a.m) _ _ _ _ hz ht (by push_cast; rfl)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub k.le,Nat.cast_pow,mag]
  have e : (unit:ℝ)*x⁻¹-(unit:ℝ)^2/a.m =
      (unit:ℝ)^2*((a.m:ℝ)-unit*x)/((a.m:ℝ)*(unit*x)) := by
    have hm0 := abs_pos.mp hm
    have hu0 := fp.ne'
    field_simp
  rw [e,abs_div,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),abs_sub_comm]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (ha i) (sq_nonneg _))
    (mul_pos hm hg.1) (mul_le_mul_of_nonneg_left hg.2 hm.le)

theorem Holds.div (ha : a.Holds x) (hb : b.Holds y) : (a/b).Holds (x/y) := by
  rw [div_eq_mul_inv]
  exact ha.mul hb.inv

theorem Holds.abs (ha : a.Holds x) : (magnitude a).Holds |x| := by
  intro h
  change |(unit:ℝ)* |x| - ((a.m.natAbs:ℤ):ℝ)| ≤ (a.r:ℝ)
  rw [Int.cast_natCast,mag,show (unit:ℝ)* |x|=|(unit:ℝ)*x| by rw [abs_mul,abs_of_pos fp]]
  exact (abs_abs_sub_abs_le _ _).trans (ha h)

theorem Holds.pow (ha : a.Holds x) (n : ℕ) : (a^n).Holds (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact Holds.one
  | succ n ih =>
    cases n with
    | zero => rw [pow_one]; exact ha
    | succ t => rw [pow_succ]; exact ih.mul ha

theorem Holds.pos (ha : a.Holds x) (hp : a.pos=true) : 0 < x := by
  obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp hp
  have e : (a.r:ℝ)<a.m := by exact_mod_cast (of_decide_eq_true j)
  apply pos_of_mul_pos_right _ fp.le
  linarith only [(abs_le.mp (ha i)).1,e]

theorem Holds.nn (ha : a.Holds x) (hp : a.nn=true) : 0 ≤ x := by
  obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp hp
  have e : (a.r:ℝ)≤a.m := by exact_mod_cast (of_decide_eq_true j)
  apply nonneg_of_mul_nonneg_right _ fp
  linarith only [(abs_le.mp (ha i)).1,e]

theorem Holds.apart (ha : a.Holds x) (hp : a.apart=true) : x ≠ 0 := by
  obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp hp
  have g := away ha i (of_decide_eq_true j)
  exact right_ne_zero_of_mul (abs_pos.mp (g.1.trans_le g.2))

theorem Holds.lt (ha : a.Holds x) (hb : b.Holds y) (hp : a.lt b = true) : x < y :=
  sub_pos.mp ((hb.sub ha).pos hp)

theorem Holds.le (ha : a.Holds x) (hb : b.Holds y) (hp : a.le b = true) : x ≤ y :=
  sub_nonneg.mp ((hb.sub ha).nn hp)

theorem Holds.constNat (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : Ball).Holds (OfNat.ofNat n : ℝ) := by
  rw [← Nat.cast_ofNat]
  exact Holds.ofNat n

end Ball
end MarkTrace.Safe
end

-- MiddleSpan
section
namespace MarkTrace.Safe
namespace Ball

open Set
def pt (m : ℤ) : Ball := ⟨m,0,true⟩
noncomputable def center (m : ℤ) : ℝ := (m:ℝ)/(unit:ℝ)
noncomputable def span (m : ℤ) (r : ℕ) :=
  Icc (center m-center ↑r) (center m+center ↑r)

theorem holds_pt (m : ℤ) : (pt m).Holds (center m) := by
  intro _
  change |(unit:ℝ)*((m:ℝ)/unit)-m| ≤ ((0:ℕ):ℝ)
  rw [mul_div_cancel₀ _ fp.ne',sub_self,abs_zero,Nat.cast_zero]

theorem holds_box (m : ℤ) (r : ℕ) {x : ℝ} (hx : x ∈ span m r) :
    Holds ⟨m,r,true⟩ x := by
  intro _
  obtain ⟨lo,hi⟩ := hx
  unfold center at *
  push_cast at lo hi
  rw [←sub_div,div_le_iff₀ fp] at lo
  rw [←add_div,le_div_iff₀ fp] at hi
  exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩

def rootTest (b : Ball) (m : ℤ) (r : ℕ) :=
  let lo := pt m-pt ↑r
  let hi := pt m+pt ↑r
  lo.pos && (lo*lo).le b && b.le (hi*hi)

theorem root_sound {b : Ball} {m : ℤ} {r : ℕ} {x : ℝ} (hx : b.Holds x)
    (h : rootTest b m r = true) : Holds ⟨m,r,true⟩ (Real.sqrt x) := by
  simp only [rootTest,Bool.and_eq_true] at h
  have u := (holds_pt m).sub (holds_pt (r:ℤ))
  have v := (holds_pt m).add (holds_pt (r:ℤ))
  have e := u.pos h.1.1
  have g := (u.mul u).le hx h.1.2
  have f := hx.le (v.mul v) h.2
  have p := (mul_pos e e).trans_le g
  have y : 0 < center m + center (r:ℤ) := by
    have d : 0 ≤ center (r:ℤ) := by unfold center; positivity
    linarith
  apply holds_box
  rw [span,mem_Icc]
  constructor
  · rw [←sq] at g
    exact (Real.le_sqrt e.le p.le).mpr g
  · rw [←sq] at f
    exact (Real.sqrt_le_iff.mpr ⟨y.le,f⟩)

end Ball
end MarkTrace.Safe
end

-- MiddleMax
section
/-!
A two-coordinate maximum principle for the physical moment ratio.
The four signs are weak. A maximum may be on the boundary if its
outward derivative vanishes. No differentiable choice of a root is needed.
-/
noncomputable section
namespace MarkTrace.ProfileEval.Middle

open Filter Set Topology

theorem box_deriv {f : ℝ → ℝ} {a b x d : ℝ} (dx : HasDerivAt f d 0)
    (ma : ∀ t : ℝ, x+t ∈ Icc a b → f 0 ≤ f t)
    (hx : x ∈ Icc a b)
    (lower : x=a → d ≤ 0) (upper : x=b → 0 ≤ d) : d = 0 := by
  have h1 := hx.1
  have h2 := hx.2
  apply le_antisymm
  · rcases h1.eq_or_lt with e|l
    · exact lower e.symm
    apply le_of_tendsto dx.tendsto_slope_zero_left
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show a-x < 0 by linarith only [l]))]
      with t ht ht'
    have tl : t < 0 := ht
    have ta : a-x < t := ht'
    rw [smul_eq_mul,zero_add]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr tl.le)
      (sub_nonneg.mpr (ma _ ⟨by linarith only [ta],by linarith only [tl,h2]⟩))
  · rcases h2.eq_or_lt with e|l
    · exact upper e
    apply ge_of_tendsto dx.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < b-x by linarith only [l]))]
      with t ht ht'
    have tp : 0 < t := ht
    have tb : t < b-x := ht'
    rw [smul_eq_mul,zero_add]
    exact mul_nonneg (inv_nonneg.mpr tp.le)
      (sub_nonneg.mpr (ma _ ⟨by linarith only [tp,h1],by linarith only [tb]⟩))

variable (A : Polynomial)

def val (c l : ℝ) := A.fourth c l 1 / (A.second c l 1)^2
def dc (c l : ℝ) := 4*A.fourth c l 1*c-A.dc c l*A.second c l 1
def dl (c l : ℝ) := 4*A.fourth c l 1*A.P*l-A.dl c l*A.second c l 1

structure Box (a b u v : ℝ) : Prop where
  hab : a ≤ b
  huv : u ≤ v
  pos : ∀ c ∈ Icc a b, ∀ l ∈ Icc u v, 0 < A.second c l 1
  left : ∀ l ∈ Icc u v, dc A a l ≤ 0
  right : ∀ l ∈ Icc u v, 0 ≤ dc A b l
  bottom : ∀ c ∈ Icc a b, dl A c u ≤ 0
  top : ∀ c ∈ Icc a b, 0 ≤ dl A c v

variable {A} {a b u v : ℝ}

set_option maxHeartbeats 1100000 in
theorem Box.exists_fixed (B : Box A a b u v) :
    ∃ c ∈ Icc a b, ∃ l ∈ Icc u v,
      A.Fixed c l (val A c l*A.second c l 1) := by
  let U := Icc a b ×ˢ Icc u v
  let f : ℝ × ℝ → ℝ := fun w => val A w.1 w.2
  have hf : ContinuousOn f U := by
    refine ContinuousOn.div ?_ ?_ ?_
    · unfold Polynomial.fourth
      fun_prop
    · unfold Polynomial.second
      fun_prop
    · exact fun w hw => pow_ne_zero _ (B.pos _ hw.1 _ hw.2).ne'
  obtain ⟨⟨c,l⟩,hcl,mx⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (show U.Nonempty from ⟨(a,u),⟨le_rfl,B.hab⟩,le_rfl,B.huv⟩) hf
  change ∀ w ∈ U, val A w.1 w.2 ≤ val A c l at mx
  have hc : c ∈ Icc a b := hcl.1
  have hl : l ∈ Icc u v := hcl.2
  let L := val A c l
  have hm := B.pos c hc l hl
  have he : L*(A.second c l 1)^2 = A.fourth c l 1 := div_mul_cancel₀ _ (pow_ne_zero _ hm.ne')
  have nonneg (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc u v) :
      0 ≤ L*(A.second x y 1)^2-A.fourth x y 1 := by
    have e : val A x y ≤ L := mx (x,y) ⟨hx,hy⟩
    exact sub_nonneg.mpr ((div_le_iff₀ (pow_pos (B.pos x hx y hy) 2)).mp e)
  have first : 4*L*A.second c l 1*c-A.dc c l = 0 := by
    have eq : 4*L*A.second c l 1*c-A.dc c l = dc A c l/A.second c l 1 := by
      rw [eq_div_iff hm.ne']
      unfold dc
      linear_combination 4*c*he
    apply box_deriv (A.c_slope c l L) _ hc
    · intro e
      rw [eq]
      exact div_nonpos_of_nonpos_of_nonneg (e.symm ▸ B.left l hl) hm.le
    · intro e
      rw [eq]
      exact div_nonneg (e.symm ▸ B.right l hl) hm.le
    · intro t ht
      rw [add_zero,he,sub_self]
      exact nonneg _ ht l hl
  have other : 4*L*A.second c l 1*A.P*l-A.dl c l = 0 := by
    have eq : 4*L*A.second c l 1*A.P*l-A.dl c l = dl A c l/A.second c l 1 := by
      rw [eq_div_iff hm.ne']
      unfold dl
      linear_combination 4*A.P*l*he
    apply box_deriv (A.l_slope c l L) _ hl
    · intro e
      rw [eq]
      exact div_nonpos_of_nonpos_of_nonneg (e.symm ▸ B.bottom c hc) hm.le
    · intro e
      rw [eq]
      exact div_nonneg (e.symm ▸ B.top c hc) hm.le
    · intro t ht
      rw [add_zero,he,sub_self]
      exact nonneg c hc _ ht
  refine ⟨c,hc,l,hl,?_,?_,?_⟩
  · change A.dc c l = 4*(L*A.second c l 1)*c
    linear_combination -first
  · change A.dl c l = 4*(L*A.second c l 1)*A.P*l
    linear_combination -other
  · change A.dy c l = 4*(L*A.second c l 1)*A.D
    have p : A.second c l 1 = c^2+A.P*l^2+A.D := by simp [Polynomial.second]
    linear_combination -(A.euler c l) + c*first + l*other +
      (-4)*he + 4*L*A.second c l 1*p

end MarkTrace.ProfileEval.Middle
end
end

-- MiddlePair
section
/-!
A finite McKay certificate can use a nonintegral test on one side.
Only the larger of the two values needs an integral realization.
The tests on the two sides may use different tariffs and matrices.
-/
noncomputable section
namespace MarkTrace.ProfileEval.Middle
open Pivot

variable {N k s : ℕ}

structure Point (N k : ℕ) where
  P : Base
  D : P.Data
  C : Tariff
  m : ℝ
  L : ℝ
  Q : ℝ
  hn : (N:ℝ) = 1/P.h
  hm : 2*m-1/P.h = P.j0 D.w/P.h
  upper : 2*m ≤ N
  critical : P.AtShape N k L Q

namespace Point
variable (X : Point N k)

def left := X.D.left X.C X.m X.Q
def right := X.D.right X.C X.m X.Q
def low := X.left.left N k X.L
def high := X.right.right N k X.L

end Point

structure Bracket (N k s : ℕ) where
  A : Point N k
  B : Point N k
  al : (s:ℝ) ≤ A.m
  bh : B.m ≤ (s:ℝ)+1
  aq : 0 ≤ A.Q
  bq : B.Q ≤ 0
  lo : A.P.Sample A.low
  hi : B.P.Sample B.high
  close : 512*Real.sqrt A.P.h*|A.P.c-B.P.c| ≤ (1-A.P.h)*(A.P.c+B.P.c)
  slope : 12*|A.P.z/A.P.l-B.P.z/B.P.l| ≤ A.D.w/A.P.l+B.D.w/B.P.l
  selects : (A.m = (s:ℝ) ∧ B.L ≤ A.L) ∨ (B.m = (s:ℝ)+1 ∧ A.L ≤ B.L)

lemma same {A B : Point N k} : B.P.h = A.P.h ∧ B.P.b = A.P.b := by
  have h : B.P.h = A.P.h := by
    have e := B.hn.symm.trans A.hn
    rwa [one_div,one_div,inv_inj] at e
  refine ⟨h,?_⟩
  have e := B.P.hb
  rw [h] at e
  apply (mul_left_cancel₀ (sub_pos.mpr A.P.he).ne' : (1-A.P.h)*B.P.b = _ → _)
  linear_combination A.P.hb - e

end MarkTrace.ProfileEval.Middle
end
end

-- MiddleRoot
section
/-! Passing from a stationary point on a closed rectangle to the
regular, normalized and physical equations of the signed profiles. -/
noncomputable section
namespace MarkTrace.ProfileEval.Middle
open Pivot

open Set

theorem fixed_iff {J : Regular} {e d w c v : ℝ} (law : J.Law e) (he : e ≠ 0) :
    (∃ y, (J.poly e d w).Fixed c (e*v) y) ↔
        J.first e d w c v = 0 ∧ J.second e d w c v = 0 := by
  constructor
  · rintro ⟨y,t⟩
    have eq : y = J.Y e d w c v := by
      have h := (t.y0.symm.trans (J.third_eq e d w c v law))
      exact mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0) (mul_right_cancel₀ law.hn h)
    have a := t.c0
    have b := t.l0
    rw [eq,J.first_eq] at a
    rw [eq,J.second_eq _ _ _ _ _ law] at b
    change 4*J.Y e d w c v*J.P*(e*v) + 4*e^3*J.second e d w c v =
      4*J.Y e d w c v*J.P*(e*v) at b
    have t0 : 4*e^3*J.second e d w c v = 0 := by linarith only [b]
    exact ⟨by linarith only [a],(mul_eq_zero.mp t0).resolve_left
      (mul_ne_zero (by norm_num) (pow_ne_zero _ he))⟩
  · exact fun h => ⟨_,J.fixed e d w c v law h.1 h.2⟩

theorem Box.roots {J : Regular} {e d w a b u v : ℝ} (law : J.Law e)
    (he : 0 < e) (B : Box (J.poly e d w) a b (e*u) (e*v)) :
    ∃ c ∈ Icc a b, ∃ t ∈ Icc u v, J.first e d w c t = 0 ∧ J.second e d w c t = 0 := by
  obtain ⟨c,hc,l,hl,st⟩ := B.exists_fixed
  have q : e*(l/e) = l := mul_div_cancel₀ _ he.ne'
  refine ⟨c,hc,l/e,⟨?_,?_⟩,(fixed_iff law he.ne').mp ⟨val (J.poly e d w) c l * (J.poly e d w).second c l 1,?_⟩⟩
  · rw [le_div_iff₀ he,mul_comm]
    exact hl.1
  · rw [div_le_iff₀ he,mul_comm]
    exact hl.2
  · simpa only [q] using st

/-- The finite check may use ordinary derivatives in physical coordinates. -/
def price (A T : Polynomial) (h c l : ℝ) :=
    (2*val A c l*A.second c l 1*(T.P*l^2+T.D)-(T.fourth c l 1-c^4))/(1-2*h)

theorem shape {N k : ℕ} (hk : k ≤ N) (P : Base) (hh : 2*P.h < 1)
    {T : Polynomial} (ht : Polynomial.Rate (Polynomial.axis N k P.h P.b) P.z T)
    (st : (P.coeff N k).Fixed P.c P.l
      (val (P.coeff N k) P.c P.l*(P.coeff N k).second P.c P.l 1)) :
    P.AtShape N k (val (P.coeff N k) P.c P.l) (price (P.coeff N k) T P.h P.c P.l) := by
  apply Base.Critical.shape
  apply P.fixed hk st rfl
  rw [P.z_slope hk _ ht,price,div_mul_cancel₀ _ (sub_pos.mpr hh).ne']

end MarkTrace.ProfileEval.Middle
end
end

-- MiddleSecants
section
/-! Proof by finite differences on the entire box.  No derivative evaluation
at an approximate solution and no separate check along each of four edges. -/
noncomputable section
namespace MarkTrace.ProfileEval.Middle

open Set
variable (A : Polynomial) (a b c l : ℝ)
def q2 (x y : ℝ) := x^2+x*y+y^2
def q3 (x y : ℝ) := (x+y)*(x^2+y^2)

def firstSlope :=
  q3 c a + 6*(c+a)*(A.P*l^2+A.D) + 12*A.D*l^2 + A.F + l^3*A.C1+l*A.B1

def lastSlope :=
  (6*a^2*A.P+12*a*A.D+A.I)*(l+b) + A.L*q3 l b +
  q2 l b*(a*A.C1+A.C0)+a*A.B1+A.B0

def xx :=
  4*A.fourth c l 1+4*a*firstSlope A a c l -
  A.second c l 1*(4*q2 c a+12*(A.P*l^2+A.D)) - A.dc a l*(c+a)

def xy :=
  4*a*lastSlope A a b l -
  A.second a l 1*((12*a*A.P+12*A.D)*(l+b)+q2 l b*A.C1+A.B1) - A.dc a b*A.P*(l+b)

def yx :=
  4*A.P*l*firstSlope A a c l -
  A.second c l 1*(12*A.P*l*(c+a)+24*A.D*l+3*l^2*A.C1+A.B1) - A.dl a l*(c+a)

def yy :=
  4*A.P*A.fourth a l 1+4*A.P*b*lastSlope A a b l -
  A.second a l 1*(12*a^2*A.P+24*a*A.D+2*A.I+4*A.L*q2 l b+
    3*(a*A.C1+A.C0)*(l+b)) - A.dl a b*A.P*(l+b)

set_option maxHeartbeats 1800000 in
lemma splitx :
    dc A c l = dc A a b + (c-a)*xx A a c l + (l-b)*xy A a b l := by
  unfold dc xx xy firstSlope lastSlope q2 q3 Polynomial.fourth Polynomial.second Polynomial.dc
  ring

set_option maxHeartbeats 1800000 in
lemma splity :
    dl A c l = dl A a b + (l-b)*yy A a b l + (c-a)*yx A a c l := by
  unfold dl yy yx firstSlope lastSlope q2 q3 Polynomial.fourth Polynomial.second Polynomial.dl
  ring

lemma signcase {d u v i j h : ℝ} (_hr : 0 ≤ h)
    (hm : |d| ≤ h*(u-|v|)) (hj : |j| ≤ h) :
    (i = -h → d+i*u+j*v ≤ 0) ∧ (i = h → 0 ≤ d+i*u+j*v) := by
  have hp : |j*v| ≤ h*|v| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hj (abs_nonneg _)
  rw [abs_le] at hp hm
  constructor <;> intro e <;> rw [e] <;> linarith

lemma in_band {x a w : ℝ} (h : x ∈ Icc (a-w) (a+w)) : |x-a| ≤ w :=
  abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩

theorem box_secants {A : Polynomial} {a b w : ℝ} (hw : 0 ≤ w)
    (bd : ∀ c ∈ Icc (a-w) (a+w), ∀ l ∈ Icc (b-w) (b+w),
       0 < A.second c l 1 ∧
       |dc A a b| ≤ w*(xx A a c l - |xy A a b l|) ∧
       |dl A a b| ≤ w*(yy A a b l - |yx A a c l|)) :
    Box A (a-w) (a+w) (b-w) (b+w) := by
  have ha : a-w ≤ a+w := by linarith
  have hb : b-w ≤ b+w := by linarith
  refine ⟨ha,hb,fun c hc l hl => (bd c hc l hl).1,?_,?_,?_,?_⟩
  · intro l hl
    rw [splitx A a b]
    exact (signcase (i:=a-w-a) hw (bd _ ⟨le_rfl,ha⟩ l hl).2.1 (in_band hl)).1 (by ring)
  · intro l hl
    rw [splitx A a b]
    exact (signcase (i:=a+w-a) hw (bd _ ⟨ha,le_rfl⟩ l hl).2.1 (in_band hl)).2 (by ring)
  · intro c hc
    rw [splity A a b]
    exact (signcase (i:=b-w-b) hw (bd c hc _ ⟨le_rfl,hb⟩).2.2 (in_band hc)).1 (by ring)
  · intro c hc
    rw [splity A a b]
    exact (signcase (i:=b+w-b) hw (bd c hc _ ⟨hb,le_rfl⟩).2.2 (in_band hc)).2 (by ring)

end MarkTrace.ProfileEval.Middle
end
end

-- MiddleCoeff
section
namespace MarkTrace.Safe
open ProfileEval
open Ball

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
structure Coeff where
  P : Ball
  D : Ball
  F : Ball
  I : Ball
  L : Ball
  K : Ball
  C1 : Ball
  C0 : Ball
  B1 : Ball
  B0 : Ball

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
structure Coeff.OK (a : Coeff) (b : Polynomial) : Prop where
  P : Holds a.P b.P
  D : Holds a.D b.D
  F : Holds a.F b.F
  I : Holds a.I b.I
  L : Holds a.L b.L
  K : Holds a.K b.K
  C1 : Holds a.C1 b.C1
  C0 : Holds a.C0 b.C0
  B1 : Holds a.B1 b.B1
  B0 : Holds a.B0 b.B0

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def Each (P : ℕ → Ball) (p : ℕ → ℝ) := ∀ i, (P i).Holds (p i)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def rowE (h : Ball) (b : Ball) (z : Ball) : Ball :=
   ((1 - b) - ((1 - (2 * h)) * (z^2)))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_rowE {h : Ball} {h0 : ℝ} {b : Ball} {b0 : ℝ} {z : Ball} {z0 : ℝ}
    (hh : Holds h h0) (hb : Holds b b0) (hz : Holds z z0) :
    Holds (rowE h b z) (ProfileEval.E h0 b0 z0) :=
   (Holds.sub (Holds.sub Holds.one hb) (Holds.mul (Holds.sub Holds.one (Holds.mul (Holds.constNat 2) hh)) (Holds.pow hz 2)))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def rowq (h : Ball) (z : Ball) : Ball :=
   ((1 - h) * z)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_rowq {h : Ball} {h0 : ℝ} {z : Ball} {z0 : ℝ}
    (hh : Holds h h0) (hz : Holds z z0) :
    Holds (rowq h z) (ProfileEval.q h0 z0) :=
   (Holds.mul (Holds.sub Holds.one hh) hz)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def rowt (h : Ball) (z : Ball) : Ball :=
   ((1 - (2 * h)) * z)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_rowt {h : Ball} {h0 : ℝ} {z : Ball} {z0 : ℝ}
    (hh : Holds h h0) (hz : Holds z z0) :
    Holds (rowt h z) (ProfileEval.t h0 z0) :=
   (Holds.mul (Holds.sub Holds.one (Holds.mul (Holds.constNat 2) hh)) hz)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def rowg (h : Ball) (b : Ball) (z : Ball) : Ball :=
   ((1 - (2 * b)) - ((2 - (3 * h)) * (z^2)))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_rowg {h : Ball} {h0 : ℝ} {b : Ball} {b0 : ℝ} {z : Ball} {z0 : ℝ}
    (hh : Holds h h0) (hb : Holds b b0) (hz : Holds z z0) :
    Holds (rowg h b z) (ProfileEval.g h0 b0 z0) :=
   (Holds.sub (Holds.sub Holds.one (Holds.mul (Holds.constNat 2) hb)) (Holds.mul (Holds.sub (Holds.constNat 2) (Holds.mul (Holds.constNat 3) hh)) (Holds.pow hz 2)))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def rowu (h : Ball) (b : Ball) (z : Ball) : Ball :=
   (((1 - (2 * (h^2))) * (z^2)) + ((2 * h) * b))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_rowu {h : Ball} {h0 : ℝ} {b : Ball} {b0 : ℝ} {z : Ball} {z0 : ℝ}
    (hh : Holds h h0) (hb : Holds b b0) (hz : Holds z z0) :
    Holds (rowu h b z) (ProfileEval.u h0 b0 z0) :=
   (Holds.add (Holds.mul (Holds.sub Holds.one (Holds.mul (Holds.constNat 2) (Holds.pow hh 2))) (Holds.pow hz 2)) (Holds.mul (Holds.mul (Holds.constNat 2) hh) hb))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def rowA (h : Ball) (b : Ball) (z : Ball) : Ball :=
   (b - (h * (z^2)))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_rowA {h : Ball} {h0 : ℝ} {b : Ball} {b0 : ℝ} {z : Ball} {z0 : ℝ}
    (hh : Holds h h0) (hb : Holds b b0) (hz : Holds z z0) :
    Holds (rowA h b z) (ProfileEval.A h0 b0 z0) :=
   (Holds.sub hb (Holds.mul hh (Holds.pow hz 2)))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def rowD (h : Ball) (b : Ball) (z : Ball) : Ball :=
   ((((rowE h b z) * h) * b) + ((2 * (rowA h b z)) * ((rowq h z)^2)))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_rowD {h : Ball} {h0 : ℝ} {b : Ball} {b0 : ℝ} {z : Ball} {z0 : ℝ}
    (hh : Holds h h0) (hb : Holds b b0) (hz : Holds z z0) :
    Holds (rowD h b z) (ProfileEval.D h0 b0 z0) :=
   (Holds.add (Holds.mul (Holds.mul (ok_rowE hh hb hz) hh) hb) (Holds.mul (Holds.mul (Holds.constNat 2) (ok_rowA hh hb hz)) (Holds.pow (ok_rowq hh hz) 2)))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def params (p : ℕ → Ball) (r : ℕ → Ball) (h : Ball) (e : Ball) (f : Ball) (j : Ball) (a : Ball) (t : Ball) (q : Ball) (d : Ball) : Coeff :=
   ⟨(p 1),
   ((2 * (p 2)) * e),
   ((32 * e) * (((p 3) * f) + ((2 * ((p 2) - (p 3))) * j))),
   (e * ((((12 * (p 3)) + ((48 * (p 3)) * e)) + ((24 * ((4 * (p 2)) - (6 * (p 3)))) * (h + (t * q)))) + ((96 * ((p 2) - (p 3))) * ((h + (t * q)) - (h * e))))),
   ((3 * (p 2)) + (((4 * (p 1)) - (6 * (p 2))) * (h + (t^2)))),
   (e * ((((((12 * (p 4)) * e) + ((48 * (p 4)) * (((f^2) + (e * (h + (q^2)))) + d))) + (((48 * ((4 * (p 3)) - (6 * (p 4)))) * e) * (h + (q^2)))) + ((8 * (((16 * (p 2)) - (48 * (p 3))) + (36 * (p 4)))) * ((j^2) + d))) + ((384 * ((p 3) - (p 4))) * ((f * j) - d)))),
   (((-8) * (r 1)) * t),
   ((((-48) * (r 2)) * e) * t),
   ((((-96) * (r 2)) * e) * q),
   ((((((-192) * (r 3)) * e) * q) * ((e + f) - a)) + ((((32 * ((12 * (r 3)) - (8 * (r 2)))) * e) * q) * (j + a)))⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_params {p : ℕ → Ball} {p0 : ℕ → ℝ} {r : ℕ → Ball} {r0 : ℕ → ℝ} {h : Ball} {h0 : ℝ} {e : Ball} {e0 : ℝ} {f : Ball} {f0 : ℝ} {j : Ball} {j0 : ℝ} {a : Ball} {a0 : ℝ} {t : Ball} {t0 : ℝ} {q : Ball} {q0 : ℝ} {d : Ball} {d0 : ℝ}
    (hp : Each p p0) (hr : Each r r0) (hh : Holds h h0) (he : Holds e e0) (hf : Holds f f0) (hj : Holds j j0) (ha : Holds a a0) (ht : Holds t t0) (hq : Holds q q0) (hd : Holds d d0) :
    Coeff.OK (params p r h e f j a t q d) (Polynomial.ofTerms p0 r0 h0 e0 f0 j0 a0 t0 q0 d0) :=
   ⟨(hp 1),
   (Holds.mul (Holds.mul (Holds.constNat 2) (hp 2)) he),
   (Holds.mul (Holds.mul (Holds.constNat 32) he) (Holds.add (Holds.mul (hp 3) hf) (Holds.mul (Holds.mul (Holds.constNat 2) (Holds.sub (hp 2) (hp 3))) hj))),
   (Holds.mul he (Holds.add (Holds.add (Holds.add (Holds.mul (Holds.constNat 12) (hp 3)) (Holds.mul (Holds.mul (Holds.constNat 48) (hp 3)) he)) (Holds.mul (Holds.mul (Holds.constNat 24) (Holds.sub (Holds.mul (Holds.constNat 4) (hp 2)) (Holds.mul (Holds.constNat 6) (hp 3)))) (Holds.add hh (Holds.mul ht hq)))) (Holds.mul (Holds.mul (Holds.constNat 96) (Holds.sub (hp 2) (hp 3))) (Holds.sub (Holds.add hh (Holds.mul ht hq)) (Holds.mul hh he))))),
   (Holds.add (Holds.mul (Holds.constNat 3) (hp 2)) (Holds.mul (Holds.sub (Holds.mul (Holds.constNat 4) (hp 1)) (Holds.mul (Holds.constNat 6) (hp 2))) (Holds.add hh (Holds.pow ht 2)))),
   (Holds.mul he (Holds.add (Holds.add (Holds.add (Holds.add (Holds.mul (Holds.mul (Holds.constNat 12) (hp 4)) he) (Holds.mul (Holds.mul (Holds.constNat 48) (hp 4)) (Holds.add (Holds.add (Holds.pow hf 2) (Holds.mul he (Holds.add hh (Holds.pow hq 2)))) hd))) (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 48) (Holds.sub (Holds.mul (Holds.constNat 4) (hp 3)) (Holds.mul (Holds.constNat 6) (hp 4)))) he) (Holds.add hh (Holds.pow hq 2)))) (Holds.mul (Holds.mul (Holds.constNat 8) (Holds.add (Holds.sub (Holds.mul (Holds.constNat 16) (hp 2)) (Holds.mul (Holds.constNat 48) (hp 3))) (Holds.mul (Holds.constNat 36) (hp 4)))) (Holds.add (Holds.pow hj 2) hd))) (Holds.mul (Holds.mul (Holds.constNat 384) (Holds.sub (hp 3) (hp 4))) (Holds.sub (Holds.mul hf hj) hd)))),
   (Holds.mul (Holds.mul (Holds.neg (Holds.constNat 8)) (hr 1)) ht),
   (Holds.mul (Holds.mul (Holds.mul (Holds.neg (Holds.constNat 48)) (hr 2)) he) ht),
   (Holds.mul (Holds.mul (Holds.mul (Holds.neg (Holds.constNat 96)) (hr 2)) he) hq),
   (Holds.add (Holds.mul (Holds.mul (Holds.mul (Holds.mul (Holds.neg (Holds.constNat 192)) (hr 3)) he) hq) (Holds.sub (Holds.add he hf) ha)) (Holds.mul (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 32) (Holds.sub (Holds.mul (Holds.constNat 12) (hr 3)) (Holds.mul (Holds.constNat 8) (hr 2)))) he) hq) (Holds.add hj ha)))⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def expr (p : ℕ → Ball) (r : ℕ → Ball) (h : Ball) (b : Ball) (z : Ball) : Coeff :=
   (params p r h (rowE h b z) (rowg h b z) (rowu h b z) (rowA h b z) (rowt h z) (rowq h z) (rowD h b z))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_expr {p : ℕ → Ball} {p0 : ℕ → ℝ} {r : ℕ → Ball} {r0 : ℕ → ℝ} {h : Ball} {h0 : ℝ} {b : Ball} {b0 : ℝ} {z : Ball} {z0 : ℝ}
    (hp : Each p p0) (hr : Each r r0) (hh : Holds h h0) (hb : Holds b b0) (hz : Holds z z0) :
    Coeff.OK (expr p r h b z) (Polynomial.ofRow p0 r0 h0 b0 z0) :=
   (ok_params hp hr hh (ok_rowE hh hb hz) (ok_rowg hh hb hz) (ok_rowu hh hb hz) (ok_rowA hh hb hz) (ok_rowt hh hz) (ok_rowq hh hz) (ok_rowD hh hb hz))

end MarkTrace.Safe
end

-- MiddleEval
section
namespace MarkTrace.Safe
open ProfileEval
open Ball

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def pfourth (A : Coeff) (c : Ball) (l : Ball) (y : Ball) : Ball :=
   (((((((((c^4) + ((6 * (c^2)) * ((A.P * (l^2)) + (A.D * (y^2))))) + ((((12 * c) * A.D) * (l^2)) * y)) + ((A.F * c) * (y^3))) + ((A.I * (l^2)) * (y^2))) + (A.L * (l^4))) + (A.K * (y^4))) + ((l^3) * ((c * A.C1) + (y * A.C0)))) + ((l * (y^2)) * ((c * A.B1) + (y * A.B0))))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_pfourth {A : Coeff} {A0 : Polynomial} {c : Ball} {c0 : ℝ} {l : Ball} {l0 : ℝ} {y : Ball} {y0 : ℝ}
    (hA : Coeff.OK A A0) (hc : Holds c c0) (hl : Holds l l0) (hy : Holds y y0) :
    Holds (pfourth A c l y) (Polynomial.fourth A0 c0 l0 y0) :=
   (Holds.add (Holds.add (Holds.add (Holds.add (Holds.add (Holds.add (Holds.add (Holds.add (Holds.pow hc 4) (Holds.mul (Holds.mul (Holds.constNat 6) (Holds.pow hc 2)) (Holds.add (Holds.mul hA.P (Holds.pow hl 2)) (Holds.mul hA.D (Holds.pow hy 2))))) (Holds.mul (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 12) hc) hA.D) (Holds.pow hl 2)) hy)) (Holds.mul (Holds.mul hA.F hc) (Holds.pow hy 3))) (Holds.mul (Holds.mul hA.I (Holds.pow hl 2)) (Holds.pow hy 2))) (Holds.mul hA.L (Holds.pow hl 4))) (Holds.mul hA.K (Holds.pow hy 4))) (Holds.mul (Holds.pow hl 3) (Holds.add (Holds.mul hc hA.C1) (Holds.mul hy hA.C0)))) (Holds.mul (Holds.mul hl (Holds.pow hy 2)) (Holds.add (Holds.mul hc hA.B1) (Holds.mul hy hA.B0))))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def psecond (A : Coeff) (c : Ball) (l : Ball) (y : Ball) : Ball :=
   (((c^2) + (A.P * (l^2))) + (A.D * (y^2)))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_psecond {A : Coeff} {A0 : Polynomial} {c : Ball} {c0 : ℝ} {l : Ball} {l0 : ℝ} {y : Ball} {y0 : ℝ}
    (hA : Coeff.OK A A0) (hc : Holds c c0) (hl : Holds l l0) (hy : Holds y y0) :
    Holds (psecond A c l y) (Polynomial.second A0 c0 l0 y0) :=
   (Holds.add (Holds.add (Holds.pow hc 2) (Holds.mul hA.P (Holds.pow hl 2))) (Holds.mul hA.D (Holds.pow hy 2)))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def pdc (A : Coeff) (c : Ball) (l : Ball) : Ball :=
   ((((((4 * (c^3)) + ((12 * c) * ((A.P * (l^2)) + A.D))) + ((12 * A.D) * (l^2))) + A.F) + ((l^3) * A.C1)) + (l * A.B1))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_pdc {A : Coeff} {A0 : Polynomial} {c : Ball} {c0 : ℝ} {l : Ball} {l0 : ℝ}
    (hA : Coeff.OK A A0) (hc : Holds c c0) (hl : Holds l l0) :
    Holds (pdc A c l) (Polynomial.dc A0 c0 l0) :=
   (Holds.add (Holds.add (Holds.add (Holds.add (Holds.add (Holds.mul (Holds.constNat 4) (Holds.pow hc 3)) (Holds.mul (Holds.mul (Holds.constNat 12) hc) (Holds.add (Holds.mul hA.P (Holds.pow hl 2)) hA.D))) (Holds.mul (Holds.mul (Holds.constNat 12) hA.D) (Holds.pow hl 2))) hA.F) (Holds.mul (Holds.pow hl 3) hA.C1)) (Holds.mul hl hA.B1))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def pdl (A : Coeff) (c : Ball) (l : Ball) : Ball :=
   ((((((((12 * (c^2)) * A.P) * l) + (((24 * c) * A.D) * l)) + ((2 * A.I) * l)) + ((4 * A.L) * (l^3))) + ((3 * (l^2)) * ((c * A.C1) + A.C0))) + ((c * A.B1) + A.B0))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_pdl {A : Coeff} {A0 : Polynomial} {c : Ball} {c0 : ℝ} {l : Ball} {l0 : ℝ}
    (hA : Coeff.OK A A0) (hc : Holds c c0) (hl : Holds l l0) :
    Holds (pdl A c l) (Polynomial.dl A0 c0 l0) :=
   (Holds.add (Holds.add (Holds.add (Holds.add (Holds.add (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 12) (Holds.pow hc 2)) hA.P) hl) (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 24) hc) hA.D) hl)) (Holds.mul (Holds.mul (Holds.constNat 2) hA.I) hl)) (Holds.mul (Holds.mul (Holds.constNat 4) hA.L) (Holds.pow hl 3))) (Holds.mul (Holds.mul (Holds.constNat 3) (Holds.pow hl 2)) (Holds.add (Holds.mul hc hA.C1) hA.C0))) (Holds.add (Holds.mul hc hA.B1) hA.B0))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def val (A : Coeff) (c : Ball) (l : Ball) : Ball :=
   ((pfourth A c l 1) / ((psecond A c l 1)^2))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_val {A : Coeff} {A0 : Polynomial} {c : Ball} {c0 : ℝ} {l : Ball} {l0 : ℝ}
    (hA : Coeff.OK A A0) (hc : Holds c c0) (hl : Holds l l0) :
    Holds (val A c l) (Middle.val A0 c0 l0) :=
   (Holds.div (ok_pfourth hA hc hl Holds.one) (Holds.pow (ok_psecond hA hc hl Holds.one) 2))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def dc (A : Coeff) (c : Ball) (l : Ball) : Ball :=
   (((4 * (pfourth A c l 1)) * c) - ((pdc A c l) * (psecond A c l 1)))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_dc {A : Coeff} {A0 : Polynomial} {c : Ball} {c0 : ℝ} {l : Ball} {l0 : ℝ}
    (hA : Coeff.OK A A0) (hc : Holds c c0) (hl : Holds l l0) :
    Holds (dc A c l) (Middle.dc A0 c0 l0) :=
   (Holds.sub (Holds.mul (Holds.mul (Holds.constNat 4) (ok_pfourth hA hc hl Holds.one)) hc) (Holds.mul (ok_pdc hA hc hl) (ok_psecond hA hc hl Holds.one)))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def dl (A : Coeff) (c : Ball) (l : Ball) : Ball :=
   ((((4 * (pfourth A c l 1)) * A.P) * l) - ((pdl A c l) * (psecond A c l 1)))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_dl {A : Coeff} {A0 : Polynomial} {c : Ball} {c0 : ℝ} {l : Ball} {l0 : ℝ}
    (hA : Coeff.OK A A0) (hc : Holds c c0) (hl : Holds l l0) :
    Holds (dl A c l) (Middle.dl A0 c0 l0) :=
   (Holds.sub (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 4) (ok_pfourth hA hc hl Holds.one)) hA.P) hl) (Holds.mul (ok_pdl hA hc hl) (ok_psecond hA hc hl Holds.one)))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def q2 (x : Ball) (y : Ball) : Ball :=
   (((x^2) + (x * y)) + (y^2))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_q2 {x : Ball} {x0 : ℝ} {y : Ball} {y0 : ℝ}
    (hx : Holds x x0) (hy : Holds y y0) :
    Holds (q2 x y) (Middle.q2 x0 y0) :=
   (Holds.add (Holds.add (Holds.pow hx 2) (Holds.mul hx hy)) (Holds.pow hy 2))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def q3 (x : Ball) (y : Ball) : Ball :=
   ((x + y) * ((x^2) + (y^2)))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_q3 {x : Ball} {x0 : ℝ} {y : Ball} {y0 : ℝ}
    (hx : Holds x x0) (hy : Holds y y0) :
    Holds (q3 x y) (Middle.q3 x0 y0) :=
   (Holds.mul (Holds.add hx hy) (Holds.add (Holds.pow hx 2) (Holds.pow hy 2)))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def firstSlope (A : Coeff) (a : Ball) (c : Ball) (l : Ball) : Ball :=
   ((((((q3 c a) + ((6 * (c + a)) * ((A.P * (l^2)) + A.D))) + ((12 * A.D) * (l^2))) + A.F) + ((l^3) * A.C1)) + (l * A.B1))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_firstSlope {A : Coeff} {A0 : Polynomial} {a : Ball} {a0 : ℝ} {c : Ball} {c0 : ℝ} {l : Ball} {l0 : ℝ}
    (hA : Coeff.OK A A0) (ha : Holds a a0) (hc : Holds c c0) (hl : Holds l l0) :
    Holds (firstSlope A a c l) (Middle.firstSlope A0 a0 c0 l0) :=
   (Holds.add (Holds.add (Holds.add (Holds.add (Holds.add (ok_q3 hc ha) (Holds.mul (Holds.mul (Holds.constNat 6) (Holds.add hc ha)) (Holds.add (Holds.mul hA.P (Holds.pow hl 2)) hA.D))) (Holds.mul (Holds.mul (Holds.constNat 12) hA.D) (Holds.pow hl 2))) hA.F) (Holds.mul (Holds.pow hl 3) hA.C1)) (Holds.mul hl hA.B1))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def lastSlope (A : Coeff) (a : Ball) (b : Ball) (l : Ball) : Ball :=
   (((((((((6 * (a^2)) * A.P) + ((12 * a) * A.D)) + A.I) * (l + b)) + (A.L * (q3 l b))) + ((q2 l b) * ((a * A.C1) + A.C0))) + (a * A.B1)) + A.B0)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_lastSlope {A : Coeff} {A0 : Polynomial} {a : Ball} {a0 : ℝ} {b : Ball} {b0 : ℝ} {l : Ball} {l0 : ℝ}
    (hA : Coeff.OK A A0) (ha : Holds a a0) (hb : Holds b b0) (hl : Holds l l0) :
    Holds (lastSlope A a b l) (Middle.lastSlope A0 a0 b0 l0) :=
   (Holds.add (Holds.add (Holds.add (Holds.add (Holds.mul (Holds.add (Holds.add (Holds.mul (Holds.mul (Holds.constNat 6) (Holds.pow ha 2)) hA.P) (Holds.mul (Holds.mul (Holds.constNat 12) ha) hA.D)) hA.I) (Holds.add hl hb)) (Holds.mul hA.L (ok_q3 hl hb))) (Holds.mul (ok_q2 hl hb) (Holds.add (Holds.mul ha hA.C1) hA.C0))) (Holds.mul ha hA.B1)) hA.B0)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def xx (A : Coeff) (a : Ball) (c : Ball) (l : Ball) : Ball :=
   ((((4 * (pfourth A c l 1)) + ((4 * a) * (firstSlope A a c l))) - ((psecond A c l 1) * ((4 * (q2 c a)) + (12 * ((A.P * (l^2)) + A.D))))) - ((pdc A a l) * (c + a)))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_xx {A : Coeff} {A0 : Polynomial} {a : Ball} {a0 : ℝ} {c : Ball} {c0 : ℝ} {l : Ball} {l0 : ℝ}
    (hA : Coeff.OK A A0) (ha : Holds a a0) (hc : Holds c c0) (hl : Holds l l0) :
    Holds (xx A a c l) (Middle.xx A0 a0 c0 l0) :=
   (Holds.sub (Holds.sub (Holds.add (Holds.mul (Holds.constNat 4) (ok_pfourth hA hc hl Holds.one)) (Holds.mul (Holds.mul (Holds.constNat 4) ha) (ok_firstSlope hA ha hc hl))) (Holds.mul (ok_psecond hA hc hl Holds.one) (Holds.add (Holds.mul (Holds.constNat 4) (ok_q2 hc ha)) (Holds.mul (Holds.constNat 12) (Holds.add (Holds.mul hA.P (Holds.pow hl 2)) hA.D))))) (Holds.mul (ok_pdc hA ha hl) (Holds.add hc ha)))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def xy (A : Coeff) (a : Ball) (b : Ball) (l : Ball) : Ball :=
   ((((4 * a) * (lastSlope A a b l)) - ((psecond A a l 1) * ((((((12 * a) * A.P) + (12 * A.D)) * (l + b)) + ((q2 l b) * A.C1)) + A.B1))) - (((pdc A a b) * A.P) * (l + b)))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_xy {A : Coeff} {A0 : Polynomial} {a : Ball} {a0 : ℝ} {b : Ball} {b0 : ℝ} {l : Ball} {l0 : ℝ}
    (hA : Coeff.OK A A0) (ha : Holds a a0) (hb : Holds b b0) (hl : Holds l l0) :
    Holds (xy A a b l) (Middle.xy A0 a0 b0 l0) :=
   (Holds.sub (Holds.sub (Holds.mul (Holds.mul (Holds.constNat 4) ha) (ok_lastSlope hA ha hb hl)) (Holds.mul (ok_psecond hA ha hl Holds.one) (Holds.add (Holds.add (Holds.mul (Holds.add (Holds.mul (Holds.mul (Holds.constNat 12) ha) hA.P) (Holds.mul (Holds.constNat 12) hA.D)) (Holds.add hl hb)) (Holds.mul (ok_q2 hl hb) hA.C1)) hA.B1))) (Holds.mul (Holds.mul (ok_pdc hA ha hb) hA.P) (Holds.add hl hb)))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def yx (A : Coeff) (a : Ball) (c : Ball) (l : Ball) : Ball :=
   (((((4 * A.P) * l) * (firstSlope A a c l)) - ((psecond A c l 1) * ((((((12 * A.P) * l) * (c + a)) + ((24 * A.D) * l)) + ((3 * (l^2)) * A.C1)) + A.B1))) - ((pdl A a l) * (c + a)))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_yx {A : Coeff} {A0 : Polynomial} {a : Ball} {a0 : ℝ} {c : Ball} {c0 : ℝ} {l : Ball} {l0 : ℝ}
    (hA : Coeff.OK A A0) (ha : Holds a a0) (hc : Holds c c0) (hl : Holds l l0) :
    Holds (yx A a c l) (Middle.yx A0 a0 c0 l0) :=
   (Holds.sub (Holds.sub (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 4) hA.P) hl) (ok_firstSlope hA ha hc hl)) (Holds.mul (ok_psecond hA hc hl Holds.one) (Holds.add (Holds.add (Holds.add (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 12) hA.P) hl) (Holds.add hc ha)) (Holds.mul (Holds.mul (Holds.constNat 24) hA.D) hl)) (Holds.mul (Holds.mul (Holds.constNat 3) (Holds.pow hl 2)) hA.C1)) hA.B1))) (Holds.mul (ok_pdl hA ha hl) (Holds.add hc ha)))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def yy (A : Coeff) (a : Ball) (b : Ball) (l : Ball) : Ball :=
   (((((4 * A.P) * (pfourth A a l 1)) + (((4 * A.P) * b) * (lastSlope A a b l))) - ((psecond A a l 1) * ((((((12 * (a^2)) * A.P) + ((24 * a) * A.D)) + (2 * A.I)) + ((4 * A.L) * (q2 l b))) + ((3 * ((a * A.C1) + A.C0)) * (l + b))))) - (((pdl A a b) * A.P) * (l + b)))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_yy {A : Coeff} {A0 : Polynomial} {a : Ball} {a0 : ℝ} {b : Ball} {b0 : ℝ} {l : Ball} {l0 : ℝ}
    (hA : Coeff.OK A A0) (ha : Holds a a0) (hb : Holds b b0) (hl : Holds l l0) :
    Holds (yy A a b l) (Middle.yy A0 a0 b0 l0) :=
   (Holds.sub (Holds.sub (Holds.add (Holds.mul (Holds.mul (Holds.constNat 4) hA.P) (ok_pfourth hA ha hl Holds.one)) (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 4) hA.P) hb) (ok_lastSlope hA ha hb hl))) (Holds.mul (ok_psecond hA ha hl Holds.one) (Holds.add (Holds.add (Holds.add (Holds.add (Holds.mul (Holds.mul (Holds.constNat 12) (Holds.pow ha 2)) hA.P) (Holds.mul (Holds.mul (Holds.constNat 24) ha) hA.D)) (Holds.mul (Holds.constNat 2) hA.I)) (Holds.mul (Holds.mul (Holds.constNat 4) hA.L) (ok_q2 hl hb))) (Holds.mul (Holds.mul (Holds.constNat 3) (Holds.add (Holds.mul ha hA.C1) hA.C0)) (Holds.add hl hb))))) (Holds.mul (Holds.mul (ok_pdl hA ha hb) hA.P) (Holds.add hl hb)))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def price (A : Coeff) (T : Coeff) (h : Ball) (c : Ball) (l : Ball) : Ball :=
   (((((2 * (val A c l)) * (psecond A c l 1)) * ((T.P * (l^2)) + T.D)) - ((pfourth T c l 1) - (c^4))) / (1 - (2 * h)))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_price {A : Coeff} {A0 : Polynomial} {T : Coeff} {T0 : Polynomial} {h : Ball} {h0 : ℝ} {c : Ball} {c0 : ℝ} {l : Ball} {l0 : ℝ}
    (hA : Coeff.OK A A0) (hT : Coeff.OK T T0) (hh : Holds h h0) (hc : Holds c c0) (hl : Holds l l0) :
    Holds (price A T h c l) (Middle.price A0 T0 h0 c0 l0) :=
   (Holds.div (Holds.sub (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 2) (ok_val hA hc hl)) (ok_psecond hA hc hl Holds.one)) (Holds.add (Holds.mul hT.P (Holds.pow hl 2)) hT.D)) (Holds.sub (ok_pfourth hT hc hl Holds.one) (Holds.pow hc 4))) (Holds.sub Holds.one (Holds.mul (Holds.constNat 2) hh)))

end MarkTrace.Safe
end

-- MiddleWeights
section
/-! Closed moment coefficients, using factorials in the kernel instead of
expanding a Pascal recursion at each point of the certificate. -/
namespace MarkTrace.Safe
open Ball ProfileEval

def frac (m : ℤ) (k : ℕ) : Ball := ⟨(unit*m)/k,1,decide (k≠0)⟩

theorem frac_ok (m : ℤ) (k : ℕ) : (frac m k).Holds ((m:ℝ)/k) := by
  intro h
  have hk : k≠0 := of_decide_eq_true h
  have p := Ball.int_quot (unit*m) (k:ℤ) (by exact_mod_cast hk)
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,mul_div_assoc] at p
  change |(unit:ℝ)*((m:ℝ)/k)-((unit*m/k:ℤ):ℝ)| ≤ ((1:ℕ):ℝ)
  rwa [Nat.cast_one]

def fast (n k : ℕ) : ℕ :=
  if k≤n then n.factorial/(k.factorial*(n-k).factorial) else 0

theorem fast_ok (n k : ℕ) : fast n k = n.choose k := by
  unfold fast
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹_›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def even (n k i : ℕ) :=
  frac ((4:ℤ)^i*(fast (n-2*i) (k-i))) (fast n k)

def odd (n k i : ℕ) :=
  frac ((4:ℤ)^i*((fast (n-1-2*i) (k-1-i):ℤ)-fast (n-1-2*i) (k-i))) (fast n k)

theorem even_ok (n k : ℕ) : Each (even n k) (MarkTrace.P n k) := by
  intro i
  unfold even MarkTrace.P SliceMoments.pc
  have p := frac_ok ((4:ℤ)^i*(fast (n-2*i) (k-i))) (fast n k)
  push_cast at p
  simpa only [fast_ok] using p

theorem odd_ok (n k : ℕ) : Each (odd n k) (MarkTrace.T n k) := by
  intro i
  unfold odd MarkTrace.T SliceMoments.qc
  have p := frac_ok ((4:ℤ)^i*((fast (n-1-2*i) (k-1-i):ℤ)-fast (n-1-2*i) (k-i))) (fast n k)
  push_cast at p
  simpa only [fast_ok] using p

def coeff (n k : ℕ) (h b z : Ball) := expr (even n k) (odd n k) h b z

theorem coeff_ok (n k : ℕ) {h b z : Ball} {H B Z : ℝ}
    (i : Holds h H) (j : Holds b B) (w : Holds z Z) :
    Coeff.OK (coeff n k h b z) (Polynomial.axis n k H B Z) :=
  ok_expr (even_ok n k) (odd_ok n k) i j w

end MarkTrace.Safe
end

-- MiddleSquare
section
namespace MarkTrace.Safe
open Ball ProfileEval

structure Seed where
  c : ℤ
  l : ℤ
  rad : ℕ

namespace Seed
variable (s : Seed)
def cb : Ball := ⟨s.c,s.rad,true⟩
def lb : Ball := ⟨s.l,s.rad,true⟩

def test (T : Coeff) :=
  let a := pt s.c
  let b := pt s.l
  let w := pt ↑s.rad
  (psecond T s.cb s.lb 1).pos &&
   (dc T a b).magnitude.le (w*(xx T a s.cb s.lb - (xy T a b s.lb).magnitude)) &&
   (dl T a b).magnitude.le (w*(yy T a b s.lb - (yx T a s.cb s.lb).magnitude))

theorem check {T : Coeff} {A : Polynomial} (t : T.OK A)
    (h : s.test T = true) :
    Middle.Box A (center s.c - center ↑s.rad) (center s.c + center ↑s.rad)
      (center s.l - center ↑s.rad) (center s.l + center ↑s.rad) := by
  simp only [test,Bool.and_eq_true] at h
  apply Middle.box_secants (by unfold center; positivity)
  intro c hc l hl
  have a := holds_pt s.c
  have b := holds_pt s.l
  have r := holds_pt (s.rad:ℤ)
  have x := holds_box s.c s.rad hc
  have y := holds_box s.l s.rad hl
  exact ⟨(ok_psecond t x y Holds.one).pos h.1.1,
    (ok_dc t a b).abs.le (r.mul ((ok_xx t a x y).sub (ok_xy t a b y).abs)) h.1.2,
    (ok_dl t a b).abs.le (r.mul ((ok_yy t a b y).sub (ok_yx t a x y).abs)) h.2⟩

theorem fixed {T : Coeff} {A : Polynomial} (t : T.OK A)
    (h : s.test T = true) :
    ∃ c l : ℝ, s.cb.Holds c ∧ s.lb.Holds l ∧
       A.Fixed c l (Middle.val A c l * A.second c l 1) := by
  obtain ⟨c,hc,l,hl,st⟩ := (s.check t h).exists_fixed
  exact ⟨c,l,holds_box _ _ hc,holds_box _ _ hl,st⟩

end Seed
end MarkTrace.Safe
end

-- MiddleJet
section
namespace MarkTrace.Safe

open Ball
structure Jet where
  a : Ball
  d : Ball

namespace Jet
def const (x : Ball) : Jet := ⟨x,0⟩
def var (x : Ball) : Jet := ⟨x,1⟩
instance (n : ℕ) : OfNat Jet n := ⟨const (OfNat.ofNat n)⟩
instance : Add Jet := ⟨fun x y => ⟨x.a+y.a,x.d+y.d⟩⟩
instance : Neg Jet := ⟨fun x => ⟨-x.a,-x.d⟩⟩
instance : Sub Jet := ⟨fun x y => ⟨x.a-y.a,x.d-y.d⟩⟩
instance : Mul Jet := ⟨fun x y => ⟨x.a*y.a,x.d*y.a + x.a*y.d⟩⟩
instance : Pow Jet ℕ := ⟨fun x n => ⟨x.a^n,Ball.of n*x.a^(n-1)*x.d⟩⟩

def Tracks (t : Jet) (z : ℝ) (f : ℝ → ℝ) :=
   t.a.Holds (f z) ∧ ∃ v : ℝ, t.d.Holds v ∧ HasDerivAt f v z

namespace Tracks
variable {a b : Jet} {z : ℝ} {f g : ℝ → ℝ}

lemma cst {x : Ball} {r : ℝ} (h : x.Holds r) : Tracks (const x) z (fun _ => r) :=
  ⟨h,0,Holds.zero,hasDerivAt_const _ _⟩

lemma input {x : Ball} (h : x.Holds z) : Tracks (var x) z (fun t => t) :=
  ⟨h,1,Holds.one,hasDerivAt_id' _⟩

lemma one : Tracks 1 z (fun _ => 1) := cst Holds.one
lemma zero : Tracks 0 z (fun _ => 0) := cst Holds.zero
lemma num (n : ℕ) [n.AtLeastTwo] :
   Tracks (OfNat.ofNat n) z (fun _ => OfNat.ofNat n) := cst (Holds.constNat n)

theorem add (u : Tracks a z f) (v : Tracks b z g) : Tracks (a+b) z (fun x => f x+g x) := by
  obtain ⟨h,p,hp,dp⟩ := u
  obtain ⟨k,q,hq,dq⟩ := v
  exact ⟨h.add k,p+q,hp.add hq,dp.add dq⟩

theorem neg (u : Tracks a z f) : Tracks (-a) z (fun x => -f x) := by
  obtain ⟨h,p,hp,dp⟩ := u
  exact ⟨h.neg,-p,hp.neg,dp.neg⟩

theorem sub (u : Tracks a z f) (v : Tracks b z g) : Tracks (a-b) z (fun x => f x-g x) := by
  obtain ⟨h,p,hp,dp⟩ := u
  obtain ⟨k,q,hq,dq⟩ := v
  exact ⟨h.sub k,p-q,hp.sub hq,dp.sub dq⟩

theorem mul (u : Tracks a z f) (v : Tracks b z g) : Tracks (a*b) z (fun x => f x*g x) := by
  obtain ⟨h,p,hp,dp⟩ := u
  obtain ⟨k,q,hq,dq⟩ := v
  exact ⟨h.mul k,p*g z+f z*q,(hp.mul k).add (h.mul hq),dp.mul dq⟩

theorem pow (u : Tracks a z f) (n : ℕ) : Tracks (a^n) z (fun x => f x^n) := by
  obtain ⟨h,p,hp,dp⟩ := u
  exact ⟨h.pow n,(n:ℝ)*f z^(n-1)*p,((Holds.ofNat n).mul (h.pow (n-1))).mul hp,dp.pow n⟩

end Tracks
end Jet

end MarkTrace.Safe
end

-- MiddleDiff
section
namespace MarkTrace.Safe
open ProfileEval
open Ball

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def diff (n k : ℕ) (h0 b0 z0 : Ball) : Coeff :=
   let h := Jet.const h0
   let b := Jet.const b0
   let z := Jet.var z0
   let p := fun i => Jet.const (even n k i)
   let r := fun i => Jet.const (odd n k i)
   let e := ((1 - b) - ((1 - (2 * h)) * (z^2)))
   let q := ((1 - h) * z)
   let t := ((1 - (2 * h)) * z)
   let f := ((1 - (2 * b)) - ((2 - (3 * h)) * (z^2)))
   let j := (((1 - (2 * (h^2))) * (z^2)) + ((2 * h) * b))
   let a := (b - (h * (z^2)))
   let d := (((e * h) * b) + ((2 * a) * (q^2)))
   ⟨((p 1)).d,
    (((2 * (p 2)) * e)).d,
    (((32 * e) * (((p 3) * f) + ((2 * ((p 2) - (p 3))) * j)))).d,
    ((e * ((((12 * (p 3)) + ((48 * (p 3)) * e)) + ((24 * ((4 * (p 2)) - (6 * (p 3)))) * (h + (t * q)))) + ((96 * ((p 2) - (p 3))) * ((h + (t * q)) - (h * e)))))).d,
    (((3 * (p 2)) + (((4 * (p 1)) - (6 * (p 2))) * (h + (t^2))))).d,
    ((e * ((((((12 * (p 4)) * e) + ((48 * (p 4)) * (((f^2) + (e * (h + (q^2)))) + d))) + (((48 * ((4 * (p 3)) - (6 * (p 4)))) * e) * (h + (q^2)))) + ((8 * (((16 * (p 2)) - (48 * (p 3))) + (36 * (p 4)))) * ((j^2) + d))) + ((384 * ((p 3) - (p 4))) * ((f * j) - d))))).d,
    ((((-8) * (r 1)) * t)).d,
    (((((-48) * (r 2)) * e) * t)).d,
    (((((-96) * (r 2)) * e) * q)).d,
    (((((((-192) * (r 3)) * e) * q) * ((e + f) - a)) + ((((32 * ((12 * (r 3)) - (8 * (r 2)))) * e) * q) * (j + a)))).d⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem diff_ok (n k : ℕ) {hb bb zb : Ball} {H B Z : ℝ}
    (Hh : hb.Holds H) (Bh : bb.Holds B) (Zh : zb.Holds Z) :
    ∃ T, Coeff.OK (diff n k hb bb zb) T ∧ Polynomial.Rate (Polynomial.axis n k H B) Z T := by
  have hh := Jet.Tracks.cst (z:=Z) Hh
  have hb' := Jet.Tracks.cst (z:=Z) Bh
  have hz := Jet.Tracks.input Zh
  have hp (i : ℕ) := Jet.Tracks.cst (z:=Z) (even_ok n k i)
  have hr (i : ℕ) := Jet.Tracks.cst (z:=Z) (odd_ok n k i)
  have he := (Jet.Tracks.sub (Jet.Tracks.sub Jet.Tracks.one hb') (Jet.Tracks.mul (Jet.Tracks.sub Jet.Tracks.one (Jet.Tracks.mul (Jet.Tracks.num 2) hh)) (Jet.Tracks.pow hz 2)))
  have hq := (Jet.Tracks.mul (Jet.Tracks.sub Jet.Tracks.one hh) hz)
  have ht := (Jet.Tracks.mul (Jet.Tracks.sub Jet.Tracks.one (Jet.Tracks.mul (Jet.Tracks.num 2) hh)) hz)
  have hf := (Jet.Tracks.sub (Jet.Tracks.sub Jet.Tracks.one (Jet.Tracks.mul (Jet.Tracks.num 2) hb')) (Jet.Tracks.mul (Jet.Tracks.sub (Jet.Tracks.num 2) (Jet.Tracks.mul (Jet.Tracks.num 3) hh)) (Jet.Tracks.pow hz 2)))
  have hj := (Jet.Tracks.add (Jet.Tracks.mul (Jet.Tracks.sub Jet.Tracks.one (Jet.Tracks.mul (Jet.Tracks.num 2) (Jet.Tracks.pow hh 2))) (Jet.Tracks.pow hz 2)) (Jet.Tracks.mul (Jet.Tracks.mul (Jet.Tracks.num 2) hh) hb'))
  have ha := (Jet.Tracks.sub hb' (Jet.Tracks.mul hh (Jet.Tracks.pow hz 2)))
  have hd := (Jet.Tracks.add (Jet.Tracks.mul (Jet.Tracks.mul he hh) hb') (Jet.Tracks.mul (Jet.Tracks.mul (Jet.Tracks.num 2) ha) (Jet.Tracks.pow hq 2)))
  obtain ⟨_,v0,u0,d0⟩ := (hp 1)
  obtain ⟨_,v1,u1,d1⟩ := (Jet.Tracks.mul (Jet.Tracks.mul (Jet.Tracks.num 2) (hp 2)) he)
  obtain ⟨_,v2,u2,d2⟩ := (Jet.Tracks.mul (Jet.Tracks.mul (Jet.Tracks.num 32) he) (Jet.Tracks.add (Jet.Tracks.mul (hp 3) hf) (Jet.Tracks.mul (Jet.Tracks.mul (Jet.Tracks.num 2) (Jet.Tracks.sub (hp 2) (hp 3))) hj)))
  obtain ⟨_,v3,u3,d3⟩ := (Jet.Tracks.mul he (Jet.Tracks.add (Jet.Tracks.add (Jet.Tracks.add (Jet.Tracks.mul (Jet.Tracks.num 12) (hp 3)) (Jet.Tracks.mul (Jet.Tracks.mul (Jet.Tracks.num 48) (hp 3)) he)) (Jet.Tracks.mul (Jet.Tracks.mul (Jet.Tracks.num 24) (Jet.Tracks.sub (Jet.Tracks.mul (Jet.Tracks.num 4) (hp 2)) (Jet.Tracks.mul (Jet.Tracks.num 6) (hp 3)))) (Jet.Tracks.add hh (Jet.Tracks.mul ht hq)))) (Jet.Tracks.mul (Jet.Tracks.mul (Jet.Tracks.num 96) (Jet.Tracks.sub (hp 2) (hp 3))) (Jet.Tracks.sub (Jet.Tracks.add hh (Jet.Tracks.mul ht hq)) (Jet.Tracks.mul hh he)))))
  obtain ⟨_,v4,u4,d4⟩ := (Jet.Tracks.add (Jet.Tracks.mul (Jet.Tracks.num 3) (hp 2)) (Jet.Tracks.mul (Jet.Tracks.sub (Jet.Tracks.mul (Jet.Tracks.num 4) (hp 1)) (Jet.Tracks.mul (Jet.Tracks.num 6) (hp 2))) (Jet.Tracks.add hh (Jet.Tracks.pow ht 2))))
  obtain ⟨_,v5,u5,d5⟩ := (Jet.Tracks.mul he (Jet.Tracks.add (Jet.Tracks.add (Jet.Tracks.add (Jet.Tracks.add (Jet.Tracks.mul (Jet.Tracks.mul (Jet.Tracks.num 12) (hp 4)) he) (Jet.Tracks.mul (Jet.Tracks.mul (Jet.Tracks.num 48) (hp 4)) (Jet.Tracks.add (Jet.Tracks.add (Jet.Tracks.pow hf 2) (Jet.Tracks.mul he (Jet.Tracks.add hh (Jet.Tracks.pow hq 2)))) hd))) (Jet.Tracks.mul (Jet.Tracks.mul (Jet.Tracks.mul (Jet.Tracks.num 48) (Jet.Tracks.sub (Jet.Tracks.mul (Jet.Tracks.num 4) (hp 3)) (Jet.Tracks.mul (Jet.Tracks.num 6) (hp 4)))) he) (Jet.Tracks.add hh (Jet.Tracks.pow hq 2)))) (Jet.Tracks.mul (Jet.Tracks.mul (Jet.Tracks.num 8) (Jet.Tracks.add (Jet.Tracks.sub (Jet.Tracks.mul (Jet.Tracks.num 16) (hp 2)) (Jet.Tracks.mul (Jet.Tracks.num 48) (hp 3))) (Jet.Tracks.mul (Jet.Tracks.num 36) (hp 4)))) (Jet.Tracks.add (Jet.Tracks.pow hj 2) hd))) (Jet.Tracks.mul (Jet.Tracks.mul (Jet.Tracks.num 384) (Jet.Tracks.sub (hp 3) (hp 4))) (Jet.Tracks.sub (Jet.Tracks.mul hf hj) hd))))
  obtain ⟨_,v6,u6,d6⟩ := (Jet.Tracks.mul (Jet.Tracks.mul (Jet.Tracks.neg (Jet.Tracks.num 8)) (hr 1)) ht)
  obtain ⟨_,v7,u7,d7⟩ := (Jet.Tracks.mul (Jet.Tracks.mul (Jet.Tracks.mul (Jet.Tracks.neg (Jet.Tracks.num 48)) (hr 2)) he) ht)
  obtain ⟨_,v8,u8,d8⟩ := (Jet.Tracks.mul (Jet.Tracks.mul (Jet.Tracks.mul (Jet.Tracks.neg (Jet.Tracks.num 96)) (hr 2)) he) hq)
  obtain ⟨_,v9,u9,d9⟩ := (Jet.Tracks.add (Jet.Tracks.mul (Jet.Tracks.mul (Jet.Tracks.mul (Jet.Tracks.mul (Jet.Tracks.neg (Jet.Tracks.num 192)) (hr 3)) he) hq) (Jet.Tracks.sub (Jet.Tracks.add he hf) ha)) (Jet.Tracks.mul (Jet.Tracks.mul (Jet.Tracks.mul (Jet.Tracks.mul (Jet.Tracks.num 32) (Jet.Tracks.sub (Jet.Tracks.mul (Jet.Tracks.num 12) (hr 3)) (Jet.Tracks.mul (Jet.Tracks.num 8) (hr 2)))) he) hq) (Jet.Tracks.add hj ha)))
  exact ⟨⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩,⟨u0,u1,u2,u3,u4,u5,u6,u7,u8,u9⟩,⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9⟩⟩

end MarkTrace.Safe
end

-- MiddleGeometry
section
namespace MarkTrace.Safe
open ProfileEval Middle Ball

structure Chart where
  n : ℕ
  m : ℕ
  w : ℤ
  s : Seed
  mixed : Bool

namespace Chart

variable (D : Chart)
def H := frac 1 D.n
def B := frac 1 (D.n-1)
def M := frac D.m 64
def W : Ball := ⟨D.w,2^32,true⟩
def R := frac (D.n*4096 : ℤ) (D.m*(64*D.n-D.m))
def Z := D.W * Ball.of ((64:ℤ)*D.n-2*D.m) / Ball.of ((64:ℤ)*((D.n:ℤ)-2))

def geometry :=
  decide (22 ≤ D.n) && decide (192 < D.m) && decide (2*D.m ≤ 64*D.n) &&
  rootTest D.R D.w (2^32) && (rowE D.H D.B D.Z).pos &&
  D.s.cb.pos && D.s.lb.pos

noncomputable section
def size := (D.m:ℝ)/64
def mass := Real.sqrt ((D.n:ℝ)/(D.size*(D.n-D.size)))
def angle := D.mass*(D.n - 2*D.size)/(D.n-2)
def h := 1 / (D.n : ℝ)
def b := 1 / ((D.n : ℝ)-1)

structure Accurate : Prop where
  low : 22 ≤ (D.n:ℝ)
  large : 3 < D.size
  high : 2*D.size ≤ (D.n:ℝ)
  ht : D.H.Holds D.h
  bt : D.B.Holds D.b
  mt : D.M.Holds D.size
  wt : D.W.Holds D.mass
  zt : D.Z.Holds D.angle
  energy : 0 < E D.h D.b D.angle

theorem valid (hD : D.geometry = true) : D.Accurate := by
  simp only [geometry,Bool.and_eq_true,decide_eq_true_eq] at hD
  rcases hD with ⟨⟨⟨⟨⟨⟨n,l⟩,r⟩,sr⟩,en⟩,_⟩,_⟩
  have n1 : 1 ≤ D.n := by omega
  have n' : 22 ≤ (D.n:ℝ) := by exact_mod_cast n
  have lo : (192:ℝ) < D.m := by exact_mod_cast l
  have hi : 2*(D.m:ℝ) ≤ 64*D.n := by exact_mod_cast r
  have h0 : D.H.Holds D.h := by
    have v := frac_ok 1 D.n
    rw [Int.cast_one] at v
    exact v
  have b0 : D.B.Holds D.b := by
    have v := frac_ok 1 (D.n-1)
    rw [Int.cast_one,Nat.cast_sub n1,Nat.cast_one] at v
    exact v
  have m0 : D.M.Holds D.size := by
    have v := frac_ok D.m 64
    push_cast at v
    exact v
  have mass0 : D.R.Holds ((D.n:ℝ)/(D.size*(D.n-D.size))) := by
    have v := frac_ok (D.n*4096 : ℤ) (D.m*(64*D.n-D.m))
    rw [Nat.cast_mul,Nat.cast_sub (by omega)] at v
    push_cast at v
    have d : 0 < (D.m:ℝ) := by linarith
    have e : 0 < 64*(D.n:ℝ)-D.m := by linarith
    have p : 0 < (D.n:ℝ)-(D.m:ℝ)/64 := by linarith
    unfold size
    convert v using 1 <;> first | rfl | (field_simp; ring)
  have wn : D.W.Holds D.mass := root_sound mass0 sr
  have zn : D.Z.Holds D.angle := by
    have v := (wn.mul (Holds.ofInt ((64:ℤ)*D.n-2*D.m))).div
       (Holds.ofInt ((64:ℤ)*((D.n:ℤ)-2)))
    push_cast at v
    have u : 0 < (D.n:ℝ)-2 := by linarith
    unfold angle size
    convert v using 1 <;> first | rfl | field_simp
  exact ⟨n',by unfold size; linarith,by unfold size; linarith,h0,b0,m0,wn,zn,
     (ok_rowE h0 b0 zn).pos en⟩

variable {D}
theorem Accurate.rates (a : D.Accurate) :
    0 < D.h ∧ D.h < 1 ∧ D.h * D.b+D.h-D.b=0 ∧ 2*D.h<1 ∧
    7*D.h<1 ∧ (D.n:ℝ)=1/D.h := by
  have n := a.low
  have d : 0 < (D.n:ℝ) := by linarith
  have e : 0 < (D.n:ℝ)-1 := by linarith
  unfold Chart.h Chart.b
  refine ⟨by positivity,?_,?_,?_,?_,by simp⟩
  · rw [div_lt_iff₀ d]; linarith
  · field_simp
    ring
  · rw [← mul_div_assoc,div_lt_iff₀ d]; linarith
  · rw [← mul_div_assoc,div_lt_iff₀ d]; linarith

theorem Accurate.moments (a : D.Accurate) :
    0 < D.mass ∧ (D.mass/2)^2 = D.h + (t D.h D.angle)^2/4 ∧
    2*D.size-1/D.h = (-t D.h D.angle/(2*(D.mass/2)))/D.h := by
  have d : 0 < (D.n:ℝ) := by linarith only [a.low]
  have e : 0 < (D.n:ℝ)-2 := by linarith only [a.low]
  have u : 0 < D.size := by linarith only [a.large]
  have v : 0 < (D.n:ℝ)-D.size := by linarith only [a.high,a.large]
  have w : 0 < (D.n:ℝ)/(D.size*(D.n-D.size)) := by positivity
  have m : 0 < D.mass := Real.sqrt_pos.2 w
  have ms : D.mass^2 = (D.n:ℝ)/(D.size*(D.n-D.size)) := Real.sq_sqrt w.le
  have x : t D.h D.angle = D.mass*(D.n-2*D.size)/D.n := by
    unfold t h angle
    field_simp
  refine ⟨m,?_,?_⟩ <;> rw [x] <;> unfold h
  · rw [div_pow,div_pow,mul_pow,ms]
    field_simp
    ring
  · field_simp
    ring

end
end Chart
end MarkTrace.Safe
end

-- MiddleRealizes
section
namespace MarkTrace.Safe.Chart

open Ball ProfileEval Middle
variable (D : Safe.Chart) (k : ℕ)

def poly := coeff D.n k D.H D.B D.Z
def dot := diff D.n k D.H D.B D.Z
def L := Safe.val (D.poly k) D.s.cb D.s.lb
def Q := Safe.price (D.poly k) (D.dot k) D.H D.s.cb D.s.lb
def stable := D.geometry && D.s.test (D.poly k)

structure Realizes (X : Point D.n k) : Prop where
  code : X.C.mixed = D.mixed
  h : X.P.h = D.h
  b : X.P.b = D.b
  z : X.P.z = D.angle
  w : X.D.w = D.mass/2
  m : X.m = D.size
  c : D.s.cb.Holds X.P.c
  l : D.s.lb.Holds X.P.l
  theta : (D.L k).Holds X.L
  mu : (D.Q k).Holds X.Q

variable {D k}

theorem realize (hk : k ≤ D.n) (h : D.stable k = true) :
    ∃ X : Point D.n k, D.Realizes k X := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  have T := D.valid h1
  obtain ⟨hh,he,hb,hh2,_,hn⟩ := T.rates
  obtain ⟨hw,hs,hm⟩ := T.moments
  simp only [geometry,Bool.and_eq_true] at h1
  have e := coeff_ok D.n k T.ht T.bt T.zt
  obtain ⟨U,hU,rU⟩ := diff_ok D.n k T.ht T.bt T.zt
  obtain ⟨c,l,hc,hl,st⟩ := D.s.fixed e h2
  let P : Base := ⟨D.h,D.b,D.angle,c,l,hh,hb,he,hc.pos h1.1.2,hl.pos h1.2,T.energy⟩
  let dd : P.Data := ⟨D.mass/2,by positivity,hs⟩
  let A := P.coeff D.n k
  let x : Point D.n k := ⟨P,dd,⟨D.mixed⟩,D.size,Middle.val A c l,Middle.price A U D.h c l,
     hn,hm,T.high,Middle.shape hk P hh2 rU st⟩
  exact ⟨x,rfl,rfl,rfl,rfl,rfl,rfl,hc,hl,ok_val e hc hl,ok_price e hU T.ht hc hl⟩

end MarkTrace.Safe.Chart
end

-- MiddleTerms
section
namespace MarkTrace.Safe
open ProfileEval
open Ball

set_option maxRecDepth 3000 in
set_option maxHeartbeats 6800000 in
structure TermB where
  a : Ball
  b : Ball
  c : Ball
  x : Ball
  y : Ball
  z : Ball
  t : Ball

set_option maxRecDepth 3000 in
set_option maxHeartbeats 6800000 in
structure TermB.OK (xa : TermB) (xb : MarkTrace.Term) : Prop where
  a : Holds xa.a xb.a
  b : Holds xa.b xb.b
  c : Holds xa.c xb.c
  x : Holds xa.x xb.x
  y : Holds xa.y xb.y
  z : Holds xa.z xb.z
  t : Holds xa.t xb.t

set_option maxRecDepth 3000 in
set_option maxHeartbeats 6800000 in
def vadd (A : TermB) (B : TermB) : TermB :=
   ⟨(A.a + B.a),
   (A.b + B.b),
   (A.c + B.c),
   (A.x + B.x),
   (A.y + B.y),
   (A.z + B.z),
   (A.t + B.t)⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 6800000 in
theorem ok_vadd {A : TermB} {A0 : MarkTrace.Term} {B : TermB} {B0 : MarkTrace.Term}
    (hA : TermB.OK A A0) (hB : TermB.OK B B0) :
    TermB.OK (vadd A B) (Term.add A0 B0) :=
   ⟨(Holds.add hA.a hB.a),
   (Holds.add hA.b hB.b),
   (Holds.add hA.c hB.c),
   (Holds.add hA.x hB.x),
   (Holds.add hA.y hB.y),
   (Holds.add hA.z hB.z),
   (Holds.add hA.t hB.t)⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 6800000 in
def vtimes (s : Ball) (A : TermB) : TermB :=
   ⟨(s * A.a),
   (s * A.b),
   (s * A.c),
   (s * A.x),
   (s * A.y),
   (s * A.z),
   (s * A.t)⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 6800000 in
theorem ok_vtimes {s : Ball} {s0 : ℝ} {A : TermB} {A0 : MarkTrace.Term}
    (hs : Holds s s0) (hA : TermB.OK A A0) :
    TermB.OK (vtimes s A) (Term.times s0 A0) :=
   ⟨(Holds.mul hs hA.a),
   (Holds.mul hs hA.b),
   (Holds.mul hs hA.c),
   (Holds.mul hs hA.x),
   (Holds.mul hs hA.y),
   (Holds.mul hs hA.z),
   (Holds.mul hs hA.t)⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 6800000 in
def vsub (A B : TermB) := vadd A (vtimes (-1) B)
set_option maxRecDepth 3000 in
set_option maxHeartbeats 6800000 in
theorem ok_vsub {A B : TermB} {a b : Term} (ha : A.OK a) (hb : B.OK b) :
    (vsub A B).OK (a.sub b) := ok_vadd ha (ok_vtimes Holds.one.neg hb)
set_option maxRecDepth 3000 in
set_option maxHeartbeats 6800000 in
def bi (A B : TermB) (N : Ball) : ℕ → Ball
| 0 => ((N * A.a) * B.a)
| 1 => ((((N * ((A.a * B.b) + (A.b * B.a))) + (A.x * B.x)) + (A.a * B.y)) + (A.y * B.a))
| 2 => (((N * ((A.a * B.c) + (A.c * B.a))) + (A.a * B.t)) + (A.t * B.a))
| 3 => (((((N * ((A.b * B.c) + (A.c * B.b))) + (A.b * B.t)) + (A.t * B.b)) + (A.c * B.y)) + (A.y * B.c))
| 4 => ((((N * A.c) * B.c) + (A.c * B.t)) + (A.t * B.c))
| 5 => ((A.x * B.t) + (A.t * B.x))
| 6 => ((A.z * B.t) + (A.t * B.z))
| 7 => ((A.y * B.t) + (A.t * B.y))
| 8 => (A.t * B.t)
| 9 => ((A.x * B.z) + (A.z * B.x))
| 12 => (A.z * B.z)
| 14 => ((A.y * B.z) + (A.z * B.y))
| 16 => ((((N * A.b) * B.b) + (A.b * B.y)) + (A.y * B.b))
| 17 => ((A.x * B.y) + (A.y * B.x))
| 21 => (A.y * B.y)
| _ => 0

set_option maxRecDepth 3000 in
set_option maxHeartbeats 6800000 in
theorem bilinear (A B : Term) (N : ℝ) (G : ℕ → ℝ) :
    A.pair B G N =
    ((N * A.a) * B.a) * G 0+
    ((((N * ((A.a * B.b) + (A.b * B.a))) + (A.x * B.x)) + (A.a * B.y)) + (A.y * B.a)) * G 1+
    (((N * ((A.a * B.c) + (A.c * B.a))) + (A.a * B.t)) + (A.t * B.a)) * G 2+
    (((((N * ((A.b * B.c) + (A.c * B.b))) + (A.b * B.t)) + (A.t * B.b)) + (A.c * B.y)) + (A.y * B.c)) * G 3+
    ((((N * A.c) * B.c) + (A.c * B.t)) + (A.t * B.c)) * G 4+
    ((A.x * B.t) + (A.t * B.x)) * G 5+
    ((A.z * B.t) + (A.t * B.z)) * G 6+
    ((A.y * B.t) + (A.t * B.y)) * G 7+
    (A.t * B.t) * G 8+
    ((A.x * B.z) + (A.z * B.x)) * G 9+
    (A.z * B.z) * G 12+
    ((A.y * B.z) + (A.z * B.y)) * G 14+
    ((((N * A.b) * B.b) + (A.b * B.y)) + (A.y * B.b)) * G 16+
    ((A.x * B.y) + (A.y * B.x)) * G 17+
    (A.y * B.y) * G 21 := by
  unfold Term.pair Term.square Term.add Cone.m0 Cone.m1
  dsimp
  ring

set_option maxRecDepth 3000 in
set_option maxHeartbeats 6800000 in
theorem bi_ok {A B : TermB} {a b : Term} {N : Ball} {n : ℝ} (ha : A.OK a) (hb : B.OK b)
    (hn : N.Holds n) (i : ℕ) (hi : i < 23) :
    (bi A B N i).Holds (a.pair b (atom i) n) := by
  rw [bilinear]
  interval_cases i <;> simp (disch := decide) only [atom, if_neg, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
  · exact (Holds.mul (Holds.mul hn ha.a) hb.a)
  · exact (Holds.add (Holds.add (Holds.add (Holds.mul hn (Holds.add (Holds.mul ha.a hb.b) (Holds.mul ha.b hb.a))) (Holds.mul ha.x hb.x)) (Holds.mul ha.a hb.y)) (Holds.mul ha.y hb.a))
  · exact (Holds.add (Holds.add (Holds.mul hn (Holds.add (Holds.mul ha.a hb.c) (Holds.mul ha.c hb.a))) (Holds.mul ha.a hb.t)) (Holds.mul ha.t hb.a))
  · exact (Holds.add (Holds.add (Holds.add (Holds.add (Holds.mul hn (Holds.add (Holds.mul ha.b hb.c) (Holds.mul ha.c hb.b))) (Holds.mul ha.b hb.t)) (Holds.mul ha.t hb.b)) (Holds.mul ha.c hb.y)) (Holds.mul ha.y hb.c))
  · exact (Holds.add (Holds.add (Holds.mul (Holds.mul hn ha.c) hb.c) (Holds.mul ha.c hb.t)) (Holds.mul ha.t hb.c))
  · exact (Holds.add (Holds.mul ha.x hb.t) (Holds.mul ha.t hb.x))
  · exact (Holds.add (Holds.mul ha.z hb.t) (Holds.mul ha.t hb.z))
  · exact (Holds.add (Holds.mul ha.y hb.t) (Holds.mul ha.t hb.y))
  · exact (Holds.mul ha.t hb.t)
  · exact (Holds.add (Holds.mul ha.x hb.z) (Holds.mul ha.z hb.x))
  · exact Holds.zero
  · exact Holds.zero
  · exact (Holds.mul ha.z hb.z)
  · exact Holds.zero
  · exact (Holds.add (Holds.mul ha.y hb.z) (Holds.mul ha.z hb.y))
  · exact Holds.zero
  · exact (Holds.add (Holds.add (Holds.mul (Holds.mul hn ha.b) hb.b) (Holds.mul ha.b hb.y)) (Holds.mul ha.y hb.b))
  · exact (Holds.add (Holds.mul ha.x hb.y) (Holds.mul ha.y hb.x))
  · exact Holds.zero
  · exact Holds.zero
  · exact Holds.zero
  · exact (Holds.mul ha.y hb.y)
  · exact Holds.zero
set_option maxRecDepth 3000 in
set_option maxHeartbeats 6800000 in
def raw (p r : ℕ → Ball) (L : Ball) : ℕ → Ball
| 0 => ((L * ((p 0)^2)) - (p 0))
| 1 => ((((2 * L) * (p 0)) * (p 1)) - (6 * (p 1)))
| 2 => ((((4 * L) * (p 0)) * (p 2)) - (12 * (p 2)))
| 3 => ((((4 * L) * (p 1)) * (p 2)) - (12 * (p 3)))
| 4 => (((4 * L) * ((p 2)^2)) - (12 * (p 4)))
| 5 => (96 * (r 2))
| 6 => (192 * (r 3))
| 7 => ((-24) * ((4 * (p 2)) - (6 * (p 3))))
| 8 => ((-48) * ((4 * (p 3)) - (6 * (p 4))))
| 9 => ((-24) * (p 2))
| 10 => ((-32) * (p 3))
| 11 => (192 * (r 3))
| 12 => ((-48) * (p 3))
| 13 => ((-48) * (p 4))
| 14 => (48 * (r 2))
| 15 => ((-384) * ((p 3) - (p 4)))
| 16 => ((L * ((p 1)^2)) - (3 * (p 2)))
| 17 => (8 * (r 1))
| 18 => ((-64) * ((p 2) - (p 3)))
| 19 => ((-32) * ((12 * (r 3)) - (8 * (r 2))))
| 20 => ((-96) * ((p 2) - (p 3)))
| 21 => (((-4) * (p 1)) + (6 * (p 2)))
| 22 => ((-8) * (((16 * (p 2)) - (48 * (p 3))) + (36 * (p 4))))
| _ => 0

set_option maxRecDepth 3000 in
set_option maxHeartbeats 6800000 in
theorem linear (p r : ℕ → ℝ) (L : ℝ) (G : ℕ → ℝ) :
    L*denominator G p - numerator G p r =
    ((L * ((p 0)^2)) - (p 0)) * G 0+
    ((((2 * L) * (p 0)) * (p 1)) - (6 * (p 1))) * G 1+
    ((((4 * L) * (p 0)) * (p 2)) - (12 * (p 2))) * G 2+
    ((((4 * L) * (p 1)) * (p 2)) - (12 * (p 3))) * G 3+
    (((4 * L) * ((p 2)^2)) - (12 * (p 4))) * G 4+
    (96 * (r 2)) * G 5+
    (192 * (r 3)) * G 6+
    ((-24) * ((4 * (p 2)) - (6 * (p 3)))) * G 7+
    ((-48) * ((4 * (p 3)) - (6 * (p 4)))) * G 8+
    ((-24) * (p 2)) * G 9+
    ((-32) * (p 3)) * G 10+
    (192 * (r 3)) * G 11+
    ((-48) * (p 3)) * G 12+
    ((-48) * (p 4)) * G 13+
    (48 * (r 2)) * G 14+
    ((-384) * ((p 3) - (p 4))) * G 15+
    ((L * ((p 1)^2)) - (3 * (p 2))) * G 16+
    (8 * (r 1)) * G 17+
    ((-64) * ((p 2) - (p 3))) * G 18+
    ((-32) * ((12 * (r 3)) - (8 * (r 2)))) * G 19+
    ((-96) * ((p 2) - (p 3))) * G 20+
    (((-4) * (p 1)) + (6 * (p 2))) * G 21+
    ((-8) * (((16 * (p 2)) - (48 * (p 3))) + (36 * (p 4)))) * G 22 := by
  unfold denominator numerator
  ring

set_option maxRecDepth 3000 in
set_option maxHeartbeats 6800000 in
theorem raw_ok {P R : ℕ → Ball} {p r : ℕ → ℝ} {L : Ball} {l : ℝ}
    (hp : Each P p) (hr : Each R r) (hl : L.Holds l) (i : ℕ) (hi : i < 23) :
    (raw P R L i).Holds (l*denominator (atom i) p-numerator (atom i) p r) := by
  rw [linear]
  interval_cases i <;> simp (disch := decide) only [atom, if_neg, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
  · exact (Holds.sub (Holds.mul hl (Holds.pow (hp 0) 2)) (hp 0))
  · exact (Holds.sub (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 2) hl) (hp 0)) (hp 1)) (Holds.mul (Holds.constNat 6) (hp 1)))
  · exact (Holds.sub (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 4) hl) (hp 0)) (hp 2)) (Holds.mul (Holds.constNat 12) (hp 2)))
  · exact (Holds.sub (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 4) hl) (hp 1)) (hp 2)) (Holds.mul (Holds.constNat 12) (hp 3)))
  · exact (Holds.sub (Holds.mul (Holds.mul (Holds.constNat 4) hl) (Holds.pow (hp 2) 2)) (Holds.mul (Holds.constNat 12) (hp 4)))
  · exact (Holds.mul (Holds.constNat 96) (hr 2))
  · exact (Holds.mul (Holds.constNat 192) (hr 3))
  · exact (Holds.mul (Holds.neg (Holds.constNat 24)) (Holds.sub (Holds.mul (Holds.constNat 4) (hp 2)) (Holds.mul (Holds.constNat 6) (hp 3))))
  · exact (Holds.mul (Holds.neg (Holds.constNat 48)) (Holds.sub (Holds.mul (Holds.constNat 4) (hp 3)) (Holds.mul (Holds.constNat 6) (hp 4))))
  · exact (Holds.mul (Holds.neg (Holds.constNat 24)) (hp 2))
  · exact (Holds.mul (Holds.neg (Holds.constNat 32)) (hp 3))
  · exact (Holds.mul (Holds.constNat 192) (hr 3))
  · exact (Holds.mul (Holds.neg (Holds.constNat 48)) (hp 3))
  · exact (Holds.mul (Holds.neg (Holds.constNat 48)) (hp 4))
  · exact (Holds.mul (Holds.constNat 48) (hr 2))
  · exact (Holds.mul (Holds.neg (Holds.constNat 384)) (Holds.sub (hp 3) (hp 4)))
  · exact (Holds.sub (Holds.mul hl (Holds.pow (hp 1) 2)) (Holds.mul (Holds.constNat 3) (hp 2)))
  · exact (Holds.mul (Holds.constNat 8) (hr 1))
  · exact (Holds.mul (Holds.neg (Holds.constNat 64)) (Holds.sub (hp 2) (hp 3)))
  · exact (Holds.mul (Holds.neg (Holds.constNat 32)) (Holds.sub (Holds.mul (Holds.constNat 12) (hr 3)) (Holds.mul (Holds.constNat 8) (hr 2))))
  · exact (Holds.mul (Holds.neg (Holds.constNat 96)) (Holds.sub (hp 2) (hp 3)))
  · exact (Holds.add (Holds.mul (Holds.neg (Holds.constNat 4)) (hp 1)) (Holds.mul (Holds.constNat 6) (hp 2)))
  · exact (Holds.mul (Holds.neg (Holds.constNat 8)) (Holds.add (Holds.sub (Holds.mul (Holds.constNat 16) (hp 2)) (Holds.mul (Holds.constNat 48) (hp 3))) (Holds.mul (Holds.constNat 36) (hp 4))))

end MarkTrace.Safe
end

-- MiddleDevice
section
namespace MarkTrace.Safe
open ProfileEval
open Ball

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
structure Engine where
  Z : TermB
  U : TermB
  A : TermB
  J : TermB
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
structure Engine.OK (R : Engine) (D : Device) : Prop where
  Z : R.Z.OK D.Z
  U : R.U.OK D.U
  A : R.A.OK D.A
  J : R.J.OK D.J

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def machine (h b z c l w : Ball) : Engine :=
  let t := rowt h z
  let e := rowE h b z
  let s := 1+b
  let q := z/2
  ⟨⟨(h / ((50 * (c^2)) * (w^2))),((t^2) / ((4 * (w^2)) * (l^2))),((49 * h) / ((50 * (w^2)) * e)),0,0,0,0⟩,
   ⟨0,(1 / (l^2)),0,0,0,0,0⟩,
   vtimes (1/w^2) ⟨(s * ((h / c)^2)),((q^2) / (l^2)),0,(((s * h) * t) / (c * l)),((s * (((t / 2)^2) - (q^2))) / (l^2)),(((-2) * q) / l),1⟩,
   vtimes (1/w) ⟨0,((-q) / (l^2)),0,((s * h) / (c * l)),((s * ((t / 2) + q)) / (l^2)),(1 / l),0⟩⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem machine_ok {h b z c l w : Ball} {P : Base} (D : P.Data)
    (bh : h.Holds P.h) (bb : b.Holds P.b) (bz : z.Holds P.z)
    (bc : c.Holds P.c) (bl : l.Holds P.l) (bw : w.Holds D.w) :
    (machine h b z c l w).OK D.device := by
  have bt := ok_rowt bh bz
  have be := ok_rowE bh bb bz
  have bs := Holds.one.add bb
  have bq := bz.div (Holds.constNat 2)
  refine ⟨?_,?_,?_,?_⟩
  · exact ⟨(Holds.div bh (Holds.mul (Holds.mul (Holds.constNat 50) (Holds.pow bc 2)) (Holds.pow bw 2))),(Holds.div (Holds.pow bt 2) (Holds.mul (Holds.mul (Holds.constNat 4) (Holds.pow bw 2)) (Holds.pow bl 2))),(Holds.div (Holds.mul (Holds.constNat 49) bh) (Holds.mul (Holds.mul (Holds.constNat 50) (Holds.pow bw 2)) be)),Holds.zero,Holds.zero,Holds.zero,Holds.zero⟩
  · exact ⟨Holds.zero,(Holds.div Holds.one (Holds.pow bl 2)),Holds.zero,Holds.zero,Holds.zero,Holds.zero,Holds.zero⟩
  · exact ok_vtimes (Holds.one.div (bw.pow 2)) ⟨(Holds.mul bs (Holds.pow (Holds.div bh bc) 2)),(Holds.div (Holds.pow bq 2) (Holds.pow bl 2)),Holds.zero,(Holds.div (Holds.mul (Holds.mul bs bh) bt) (Holds.mul bc bl)),(Holds.div (Holds.mul bs (Holds.sub (Holds.pow (Holds.div bt (Holds.constNat 2)) 2) (Holds.pow bq 2))) (Holds.pow bl 2)),(Holds.div (Holds.mul (Holds.neg (Holds.constNat 2)) bq) bl),Holds.one⟩
  · exact ok_vtimes (Holds.one.div bw) ⟨Holds.zero,(Holds.div (Holds.neg bq) (Holds.pow bl 2)),Holds.zero,(Holds.div (Holds.mul bs bh) (Holds.mul bc bl)),(Holds.div (Holds.mul bs (Holds.add (Holds.div bt (Holds.constNat 2)) bq)) (Holds.pow bl 2)),(Holds.div Holds.one bl),Holds.zero⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
structure Cost where
  A : Ball
  B : Ball
  C : Ball
  D : Ball

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def cost (mixed : Bool) : Cost :=
  if mixed then ⟨9/16,3/32,-1/4,2⟩ else ⟨1,1/40,0,3⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
structure Cost.OK (a : Cost) (b : Tariff) : Prop where
  A : a.A.Holds b.A
  B : a.B.Holds b.B
  C : a.C.Holds b.C
  D : a.D.Holds b.D

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem cost_ok (b : Tariff) : (cost b.mixed).OK b := by
  rcases b with ⟨_ | _⟩
  · exact ⟨Holds.one,Holds.one.div (Holds.constNat 40),Holds.zero,Holds.constNat 3⟩
  · exact ⟨(Holds.constNat 9).div (Holds.constNat 16),
      (Holds.constNat 3).div (Holds.constNat 32),Holds.one.neg.div (Holds.constNat 4),Holds.constNat 2⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def engineEval (K : Engine) (C : Cost) (e n : Ball) (i : ℕ) :=
  let A := vsub K.A K.Z
  let B := vsub K.U K.Z
  C.A*bi A A n i+(C.B*bi B B n i+(C.C*bi A B n i+(C.D*bi K.U K.A n i+
    (-C.D*bi K.J K.J n i+(e/4*bi K.J (vsub K.A (vtimes 3 K.Z)) n i+0)))))

variable {K : Engine} {C : Cost} {K' : Device} {C' : Tariff} {n e m : Ball} {N E M : ℝ}
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem eval_ok (k : K.OK K') (c : C.OK C') (he : Holds e E) (hn : Holds n N)
    (i : ℕ) (hi : i < 23) :
    (engineEval K C e n i).Holds (expand (C'.localTerms K' E) (atom i) N) := by
  have a := ok_vsub k.A k.Z
  have b := ok_vsub k.U k.Z
  have r := ok_vsub k.A (ok_vtimes (Holds.constNat 3) k.Z)
  exact (c.A.mul (bi_ok a a hn i hi)).add
    ((c.B.mul (bi_ok b b hn i hi)).add
    ((c.C.mul (bi_ok a b hn i hi)).add
    ((c.D.mul (bi_ok k.U k.A hn i hi)).add
    ((c.D.neg.mul (bi_ok k.J k.J hn i hi)).add
    (((he.div (Holds.constNat 4)).mul (bi_ok k.J r hn i hi)).add Holds.zero)))))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def lowEval (K : Engine) (C : Cost) (n m : Ball) (i : ℕ) :=
  engineEval K C 1 n i+(2*m-n)/4*bi K.U (vsub (vtimes 3 K.Z) K.U) n i/n

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def highEval (K : Engine) (C : Cost) (n m : Ball) (i : ℕ) :=
  engineEval K C (-1) n i+(n-2*m)/4*bi K.Z (vadd K.Z K.U) n i/n

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem low_ok (k : K.OK K') (c : C.OK C') (hn : Holds n N) (hm : Holds m M)
    (i : ℕ) (hi : i < 23) :
    (lowEval K C n m i).Holds (C'.low K' N M (atom i)) := by
  have t := ok_vsub (ok_vtimes (Holds.constNat 3) k.Z) k.U
  have y := (((Holds.constNat 2).mul hm).sub hn).div (Holds.constNat 4)
  exact (eval_ok k c Holds.one hn i hi).add ((y.mul (bi_ok k.U t hn i hi)).div hn)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem high_ok (k : K.OK K') (c : C.OK C') (hn : Holds n N) (hm : Holds m M)
    (i : ℕ) (hi : i < 23) :
    (highEval K C n m i).Holds (C'.high K' N M (atom i)) := by
  have t := ok_vadd k.Z k.U
  have y := (hn.sub ((Holds.constNat 2).mul hm)).div (Holds.constNat 4)
  exact (eval_ok k c Holds.one.neg hn i hi).add ((y.mul (bi_ok k.Z t hn i hi)).div hn)

end MarkTrace.Safe
end

-- MiddleRows
section
/-! Exact sparse chart equations, in physical coordinates. The two independent
pivots are restored after testing positivity at the prescribed pin values.
All claims about the table below are checked against Pivot.Matrix.form. -/
noncomputable section
namespace MarkTrace.ProfileEval.Middle
open Pivot

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
structure Weights where
  z0 : ℝ
  z3 : ℝ
  z6 : ℝ
  z7 : ℝ
  z10 : ℝ
  z15 : ℝ
  z21 : ℝ
  z22 : ℝ
  z23 : ℝ
  z24 : ℝ
  z25 : ℝ
  z27 : ℝ
  z28 : ℝ
  z29 : ℝ
  z30 : ℝ
  z31 : ℝ
  D : ℝ
  L : ℝ
  Q : ℝ
  B : ℝ
  W : ℝ

namespace Weights

variable (Z : Weights)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
def mat (x y : ℝ) : Pivot.Matrix :=
  ⟨x,Z.z3,⟨y,Z.z7,Z.z10⟩,Z.z15,
    ⟨⟨⟨Z.z25/2,Z.z22,Z.z21⟩,Z.z27,Z.z23,Z.z29⟩,Z.z28,Z.z24,Z.z30,Z.z31⟩,
    Z.z25/2,Z.D,⟨Z.L,Z.Q,Z.B⟩,Z.W⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
def full : Pivot.Matrix := Z.mat Z.z0 Z.z6

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem restored (P : Marks) (h N x y : ℝ) (G : Row) :
    restore P N (Z.z0-x) (h*(Z.z6-y)) ((Z.mat x y).form P h N) G =
      Z.full.form P h N G := by
  simp only [restore,Pivot.Matrix.form,mat,full,S2.dot,Marks.lineM,Marks.data2]
  ring

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
def factor (C : ℝ) : ℕ → ℝ
  | 0 => C^4
  | 1 | 2 => C^2
  | 5 | 9 | 10 | 17 | 18 => C
  | _ => 1

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
lemma nonzero {c : ℝ} (hc : 0 < c) (i : ℕ) : factor c i ≠ 0 := by
  unfold factor
  split <;> positivity

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
def scaled (C : ℝ) (F : Form) (i : ℕ) := factor C i * F (atom i)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
def entry (P : Marks) (h : ℝ) : ℕ → ℝ
  | 3 => (-2*P.R/P.E)*Z.z3 +
      (2*h^2)*Z.z23 +
      (-2*h^2)*Z.z24 +
      (-3*P.V^2*(2*h - 1)*(3*h - 1)*(4*h - 1))*Z.D +
      (-6*(h - 1)*(3*h - 1)*(5*h - 1))*Z.L
  | 4 => ((1/P.E^2))*Z.z0 +
      (P.R^2/P.E^2)*Z.z3 +
      (-h)*Z.z15 +
      (h^2)*Z.z29 +
      (-2*h^2)*Z.z30 +
      (h^2)*Z.z31 +
      (-9*h^3)*Z.D +
      (6*(2*h - 1)*(3*h - 1)*(6*h - 1)*(7*h - 1))*Z.W
  | 6 => (-2*P.m/P.E)*Z.z15 +
      (-4*h*(h - 1))*Z.z27 +
      (4*h*(h - 1))*Z.z28 +
      (12*P.V*(2*h - 1)*(15*h^2 - 7*h + 1))*Z.D +
      (12*(h - 1)*(3*h - 1)*(5*h - 1))*Z.Q
  | 7 => (2*(h - 1))*Z.z23 +
      (-4*h*(h - 1))*Z.z24 +
      (2*(h^2 - 3*h + 1))*Z.z25 +
      (12*P.V^2*(2*h - 1)^2*(3*h - 1))*Z.D +
      (-6*(2*h - 1)*(5*h - 1))*Z.L
  | 8 => (1)*Z.z15 +
      (h - 1)*Z.z29 +
      (-4*h*(h - 1))*Z.z30 +
      (2*h*(h - 1))*Z.z31 +
      (-3*(2*h - 1)*(18*h^2 - 6*h + 1))*Z.D +
      (6*(3*h - 1)*(5*h - 1))*Z.B +
      (-12*(6*h - 1)*(7*h - 1)*(3*h^2 - 3*h + 1))*Z.W
  | 9 => (-2/P.E)*Z.z6 +
      (-2*P.rt/P.E)*Z.z7 +
      (-2*P.R*(h - 1)*(2*h - 1))*Z.z21 +
      (-4*P.a*(h - 1)*(2*h - 1))*Z.z22 +
      (-2*P.g*(h - 1)*(2*h - 1))*Z.z23 +
      (-2*P.u*(h - 1)*(2*h - 1))*Z.z24
  | 10 => (-2*P.R*(h - 1)*(2*h - 1))*Z.z23 +
      (-4*P.a*(h - 1)*(2*h - 1))*Z.z27 +
      (-2*P.g*(h - 1)*(2*h - 1))*Z.z29 +
      (-2*P.u*(h - 1)*(2*h - 1))*Z.z30
  | 11 => (4*(h - 1)*(2*h - 1))*Z.z27 +
      (-6*P.V*(2*h - 1)*(3*h - 1))*Z.D +
      (12*(3*h - 1)*(5*h - 1))*Z.Q
  | 12 => ((1/P.E^2))*Z.z6 +
      (2*P.rt/P.E^2)*Z.z7 +
      (P.rt^2/P.E^2)*Z.z10 +
      (P.m^2/P.E^2)*Z.z15 +
      (2*(h - 1)*(2*h - 1))*Z.z23 +
      (2*h*(2*h - 1))*Z.z25 +
      (-6*P.V^2*(2*h - 1)*(14*h^2 - 7*h + 1))*Z.D +
      (6*(5*h - 1)*(2*h^2 - 4*h + 1))*Z.L
  | 13 => ((h - 1)*(2*h - 1))*Z.z29 +
      (-3*h*(2*h - 1)*(3*h - 1))*Z.D +
      (-6*h*(3*h - 1)*(5*h - 1))*Z.B +
      (-6*(h - 1)*(4*h - 1)*(6*h - 1)*(7*h - 1))*Z.W
  | 14 => (-2/P.E)*Z.z7 +
      (-2*P.rt/P.E)*Z.z10 +
      (4*(h - 1)^2)*Z.z22
  | 15 => (2*(h - 1)*(2*h - 1))*Z.z30 +
      (-6*(2*h - 1)^2*(3*h - 1))*Z.D +
      (-6*(h + 1)*(3*h - 1)*(5*h - 1))*Z.B +
      (-24*h*(h - 1)*(6*h - 1)*(7*h - 1))*Z.W
  | 16 => (1)*Z.z3 +
      (-h)*Z.z10 +
      (3*h^2 - 3*h + 1)*Z.z21
  | 17 => (2)*Z.z7
  | 18 => (-2*P.R*(h - 1)*(2*h - 1))*Z.z24 +
      (-4*P.a*(h - 1)*(2*h - 1))*Z.z28 +
      (-2*P.g*(h - 1)*(2*h - 1))*Z.z30 +
      (-2*P.u*(h - 1)*(2*h - 1))*Z.z31
  | 19 => (4*(h - 1)*(2*h - 1))*Z.z28 +
      (12*P.V*(2*h - 1)*(3*h - 1))*Z.D +
      (12*(3*h - 1)*(5*h - 1))*Z.Q
  | 20 => (2*(h - 1)*(2*h - 1))*Z.z24 +
      (2*h^2)*Z.z25 +
      (-24*h*P.V^2*(2*h - 1)*(3*h - 1))*Z.D +
      (-6*h*(5*h - 1))*Z.L
  | 21 => (1)*Z.z10 +
      (h - 1)*Z.z21
  | 22 => ((h - 1)*(2*h - 1))*Z.z31 +
      (-3*(2*h - 1)*(3*h - 1))*Z.D +
      (-6*(3*h - 1)*(5*h - 1))*Z.B +
      (-6*(h - 1)*(6*h - 1)*(7*h - 1))*Z.W
  | _ => 0

variable (P : Marks) {h : ℝ}

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r17 (hh : 0 < h) (_hc : 0 < P.C) (_he : 0 < P.E) :
    scaled P.C (Z.full.form P h (1/h)) 17 = Z.entry P h 17 := by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Marks.scalar,Marks.lineM,Marks.pairM,Marks.hookM,Marks.data2,Marks.data4,Marks.line,
    Marks.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r21 (hh : 0 < h) (_hc : 0 < P.C) (_he : 0 < P.E) :
    scaled P.C (Z.full.form P h (1/h)) 21 = Z.entry P h 21 := by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Marks.scalar,Marks.lineM,Marks.pairM,Marks.hookM,Marks.data2,Marks.data4,Marks.line,
    Marks.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r16 (hh : 0 < h) (_hc : 0 < P.C) (_he : 0 < P.E) :
    scaled P.C (Z.full.form P h (1/h)) 16 = Z.entry P h 16 := by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Marks.scalar,Marks.lineM,Marks.pairM,Marks.hookM,Marks.data2,Marks.data4,Marks.line,
    Marks.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r14 (hh : 0 < h) (_hc : 0 < P.C) (_he : 0 < P.E) :
    scaled P.C (Z.full.form P h (1/h)) 14 = Z.entry P h 14 := by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Marks.scalar,Marks.lineM,Marks.pairM,Marks.hookM,Marks.data2,Marks.data4,Marks.line,
    Marks.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r3 (hh : 0 < h) (_hc : 0 < P.C) (_he : 0 < P.E) :
    scaled P.C (Z.full.form P h (1/h)) 3 = Z.entry P h 3 := by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Marks.scalar,Marks.lineM,Marks.pairM,Marks.hookM,Marks.data2,Marks.data4,Marks.line,
    Marks.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r7 (hh : 0 < h) (_hc : 0 < P.C) (_he : 0 < P.E) :
    scaled P.C (Z.full.form P h (1/h)) 7 = Z.entry P h 7 := by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Marks.scalar,Marks.lineM,Marks.pairM,Marks.hookM,Marks.data2,Marks.data4,Marks.line,
    Marks.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r20 (hh : 0 < h) (_hc : 0 < P.C) (_he : 0 < P.E) :
    scaled P.C (Z.full.form P h (1/h)) 20 = Z.entry P h 20 := by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Marks.scalar,Marks.lineM,Marks.pairM,Marks.hookM,Marks.data2,Marks.data4,Marks.line,
    Marks.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r6 (hh : 0 < h) (_hc : 0 < P.C) (_he : 0 < P.E) :
    scaled P.C (Z.full.form P h (1/h)) 6 = Z.entry P h 6 := by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Marks.scalar,Marks.lineM,Marks.pairM,Marks.hookM,Marks.data2,Marks.data4,Marks.line,
    Marks.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r11 (hh : 0 < h) (_hc : 0 < P.C) (_he : 0 < P.E) :
    scaled P.C (Z.full.form P h (1/h)) 11 = Z.entry P h 11 := by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Marks.scalar,Marks.lineM,Marks.pairM,Marks.hookM,Marks.data2,Marks.data4,Marks.line,
    Marks.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r19 (hh : 0 < h) (_hc : 0 < P.C) (_he : 0 < P.E) :
    scaled P.C (Z.full.form P h (1/h)) 19 = Z.entry P h 19 := by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Marks.scalar,Marks.lineM,Marks.pairM,Marks.hookM,Marks.data2,Marks.data4,Marks.line,
    Marks.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r8 (hh : 0 < h) (_hc : 0 < P.C) (_he : 0 < P.E) :
    scaled P.C (Z.full.form P h (1/h)) 8 = Z.entry P h 8 := by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Marks.scalar,Marks.lineM,Marks.pairM,Marks.hookM,Marks.data2,Marks.data4,Marks.line,
    Marks.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r13 (hh : 0 < h) (_hc : 0 < P.C) (_he : 0 < P.E) :
    scaled P.C (Z.full.form P h (1/h)) 13 = Z.entry P h 13 := by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Marks.scalar,Marks.lineM,Marks.pairM,Marks.hookM,Marks.data2,Marks.data4,Marks.line,
    Marks.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r15 (hh : 0 < h) (_hc : 0 < P.C) (_he : 0 < P.E) :
    scaled P.C (Z.full.form P h (1/h)) 15 = Z.entry P h 15 := by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Marks.scalar,Marks.lineM,Marks.pairM,Marks.hookM,Marks.data2,Marks.data4,Marks.line,
    Marks.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r22 (hh : 0 < h) (_hc : 0 < P.C) (_he : 0 < P.E) :
    scaled P.C (Z.full.form P h (1/h)) 22 = Z.entry P h 22 := by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Marks.scalar,Marks.lineM,Marks.pairM,Marks.hookM,Marks.data2,Marks.data4,Marks.line,
    Marks.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r10 (hh : 0 < h) (_hc : 0 < P.C) (_he : 0 < P.E) :
    scaled P.C (Z.full.form P h (1/h)) 10 = Z.entry P h 10 := by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Marks.scalar,Marks.lineM,Marks.pairM,Marks.hookM,Marks.data2,Marks.data4,Marks.line,
    Marks.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r18 (hh : 0 < h) (_hc : 0 < P.C) (_he : 0 < P.E) :
    scaled P.C (Z.full.form P h (1/h)) 18 = Z.entry P h 18 := by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Marks.scalar,Marks.lineM,Marks.pairM,Marks.hookM,Marks.data2,Marks.data4,Marks.line,
    Marks.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r9 (hh : 0 < h) (_hc : 0 < P.C) (_he : 0 < P.E) :
    scaled P.C (Z.full.form P h (1/h)) 9 = Z.entry P h 9 := by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Marks.scalar,Marks.lineM,Marks.pairM,Marks.hookM,Marks.data2,Marks.data4,Marks.line,
    Marks.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r12 (hh : 0 < h) (_hc : 0 < P.C) (_he : 0 < P.E) :
    scaled P.C (Z.full.form P h (1/h)) 12 = Z.entry P h 12 := by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Marks.scalar,Marks.lineM,Marks.pairM,Marks.hookM,Marks.data2,Marks.data4,Marks.line,
    Marks.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r4 (hh : 0 < h) (_hc : 0 < P.C) (_he : 0 < P.E) :
    scaled P.C (Z.full.form P h (1/h)) 4 = Z.entry P h 4 := by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Marks.scalar,Marks.lineM,Marks.pairM,Marks.hookM,Marks.data2,Marks.data4,Marks.line,
    Marks.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem entries (hh : 0 < h) (hc : 0 < P.C) (he : 0 < P.E)
    (i : ℕ) (hi : i < 23) (other : ¬ omitted i) :
    scaled P.C (Z.full.form P h (1/h)) i = Z.entry P h i := by
  have cover : i = 3 ∨ i = 4 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 := by
    unfold omitted at other
    omega
  rcases cover with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Z.r3 P hh hc he
  · exact Z.r4 P hh hc he
  · exact Z.r6 P hh hc he
  · exact Z.r7 P hh hc he
  · exact Z.r8 P hh hc he
  · exact Z.r9 P hh hc he
  · exact Z.r10 P hh hc he
  · exact Z.r11 P hh hc he
  · exact Z.r12 P hh hc he
  · exact Z.r13 P hh hc he
  · exact Z.r14 P hh hc he
  · exact Z.r15 P hh hc he
  · exact Z.r16 P hh hc he
  · exact Z.r17 P hh hc he
  · exact Z.r18 P hh hc he
  · exact Z.r19 P hh hc he
  · exact Z.r20 P hh hc he
  · exact Z.r21 P hh hc he
  · exact Z.r22 P hh hc he

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
def sample {P : Base} {F : Form}
    (good : (Z.mat (scaled P.c F 0) (scaled P.c F 1)).Good)
    (fits : ∀ i < 23, ¬ omitted i → scaled P.c F i = Z.entry P.marks P.h i) :
    P.Sample F := by
  apply Base.Sample.ofTable (Z.mat (scaled P.c F 0) (scaled P.c F 1))
    (Z.z0-scaled P.c F 0) (P.h*(Z.z6-scaled P.c F 1)) good _ rfl rfl
  intro i hi other
  rw [restored]
  apply mul_left_cancel₀ (nonzero P.hc i)
  exact (fits i hi other).trans (Z.entries P.marks P.hh P.hc P.hE i hi other).symm

end Weights
end MarkTrace.ProfileEval.Middle
end
end

-- MiddleCharge
section
namespace MarkTrace.Safe
open ProfileEval Middle Ball

def scaledBy (c : Ball) : ℕ → Ball
  | 0 => c^4
  | 1 | 2 => c^2
  | 5 | 9 | 10 | 17 | 18 => c
  | _ => 1

theorem scaled_ok {c : Ball} {x : ℝ} (hc : c.Holds x) (i : ℕ) :
    (scaledBy c i).Holds (ProfileEval.Middle.Weights.factor x i) := by
  unfold scaledBy ProfileEval.Middle.Weights.factor
  split <;> try split
  all_goals first | contradiction | exact hc.pow 4 | exact hc.pow 2 | exact hc | exact Holds.one

namespace Chart
variable (D : Safe.Chart) (k : ℕ)

def resource := machine D.H D.B D.Z D.s.cb D.s.lb (D.W/2)
def mainRow := raw (even D.n k) (odd D.n k) (D.L k)
def minus (i : ℕ) := lowEval D.resource (cost D.mixed) (Ball.of D.n) D.M i
def plus (i : ℕ) := highEval D.resource (cost D.mixed) (Ball.of D.n) D.M i
def rawLow (i : ℕ) := D.mainRow k i - 4*(D.W/2)^3*D.Q k*D.minus i
def rawHigh (i : ℕ) := D.mainRow k i - (-4)*(D.W/2)^3*D.Q k*D.plus i
def marksRow (left : Bool) (i : ℕ) :=
  scaledBy D.s.cb i*(if left then D.rawLow k i else D.rawHigh k i)

variable {D k} {X : Point D.n k}
theorem Realizes.bounds (w : D.Realizes k X) (h : D.Accurate) :
    D.resource.OK X.D.device ∧ (cost D.mixed).OK X.C ∧
    D.M.Holds X.m ∧ (D.W/2).Holds X.D.w := by
  have v : (D.W/2).Holds X.D.w := by rw [w.w]; exact h.wt.div (Holds.constNat 2)
  refine ⟨machine_ok X.D ?_ ?_ ?_ w.c w.l v,?_,?_,v⟩
  · rw [w.h]; exact h.ht
  · rw [w.b]; exact h.bt
  · rw [w.z]; exact h.zt
  · rw [←w.code]; exact cost_ok _
  · rw [w.m]; exact h.mt

theorem Realizes.primary (w : D.Realizes k X) (i : ℕ) (hi : i<23) :
    (D.mainRow k i).Holds (axisGap D.n k X.L (atom i)) :=
  raw_ok (even_ok D.n k) (odd_ok D.n k) w.theta i hi

theorem Realizes.left (w : D.Realizes k X) (h : D.Accurate) (i : ℕ) (hi : i<23) :
    (D.rawLow k i).Holds (X.low (atom i)) := by
  obtain ⟨p,q,s,v⟩ := w.bounds h
  have t := ((Holds.constNat 4).mul (v.pow 3)).mul w.mu
  exact (w.primary i hi).sub (t.mul (low_ok p q (Holds.ofNat D.n) s i hi))

theorem Realizes.right (w : D.Realizes k X) (h : D.Accurate) (i : ℕ) (hi : i<23) :
    (D.rawHigh k i).Holds (X.high (atom i)) := by
  obtain ⟨p,q,s,v⟩ := w.bounds h
  have t := ((Holds.constNat 4).neg.mul (v.pow 3)).mul w.mu
  exact (w.primary i hi).sub (t.mul (high_ok p q (Holds.ofNat D.n) s i hi))

noncomputable def form (X : Point D.n k) (left : Bool) := if left then X.low else X.high

theorem Realizes.scaled (w : D.Realizes k X) (h : D.Accurate) (left : Bool) (i : ℕ) (hi : i<23) :
    (D.marksRow k left i).Holds (ProfileEval.Middle.Weights.scaled X.P.c (form (D:=D) X left) i) := by
  cases left
  · exact (scaled_ok w.c i).mul (w.right h i hi)
  · exact (scaled_ok w.c i).mul (w.left h i hi)

end Chart
end MarkTrace.Safe
end

-- MiddleBlocks
section
/-! Three triangular blocks in the signed linear system.
Use shifted factors so the expressions are bounded when h tends to zero.
No sign tests depend on a numerical matrix inversion. -/
noncomputable section
namespace MarkTrace.ProfileEval.Middle
open Pivot

structure Knots where
  h : ℝ
  P : Marks
  pos : 0 < h
  small : 7*h < 1
  energy : 0 < P.E

namespace Knots
variable (K : Knots)

def a := K.h - 1
def b := 2*K.h - 1
def c := 3*K.h - 1
def d := 4*K.h - 1
def e := 5*K.h - 1
def f := (6*K.h-1)*(7*K.h-1)

lemma an : K.a ≠ 0 := by unfold a; linarith only [K.pos,K.small]
lemma bn : K.b ≠ 0 := by unfold b; linarith only [K.pos,K.small]
lemma cn : K.c ≠ 0 := by unfold c; linarith only [K.pos,K.small]
lemma en : K.e ≠ 0 := by unfold e; linarith only [K.pos,K.small]

def pdelta (A B C : ℝ) := (A-K.a*(B+C))/(2*K.b)
def pL (A B C : ℝ) := (2*K.a*K.pdelta A B C-(B+C))/(6*K.c*K.e)
def p24 (A B C : ℝ) := (C+6*K.h*K.e*K.pL A B C)/(2*K.a*K.b)
def p23 (A B C : ℝ) := K.p24 A B C+K.pdelta A B C

theorem p_eq (A B C : ℝ) :
    2*K.h^2*K.p23 A B C-2*K.h^2*K.p24 A B C-6*K.a*K.c*K.e*K.pL A B C = A ∧
    2*K.a*K.p23 A B C-4*K.h*K.a*K.p24 A B C-6*K.b*K.e*K.pL A B C = B ∧
    2*K.a*K.b*K.p24 A B C-6*K.h*K.e*K.pL A B C = C := by
  have u : 2*K.b*K.pdelta A B C = A-K.a*(B+C) :=
    mul_div_cancel₀ _ (mul_ne_zero (by norm_num) K.bn)
  have v : 6*K.c*K.e*K.pL A B C = 2*K.a*K.pdelta A B C-(B+C) :=
    mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) K.cn) K.en)
  have w : 2*K.a*K.b*K.p24 A B C = C+6*K.h*K.e*K.pL A B C :=
    mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) K.an) K.bn)
  refine ⟨?_,?_,by linear_combination w⟩
  · unfold p23
    unfold a b at *
    linear_combination u - (K.h-1)*v
  · unfold p23
    unfold b c at *
    linear_combination - v - w

def qQ (A B C : ℝ) := (A-K.h*(C-B)/K.b)/(12*K.a*K.c*K.e)
def q27 (A B C : ℝ) := (B-12*K.c*K.e*K.qQ A B C)/(4*K.a*K.b)
def q28 (A B C : ℝ) := (C-12*K.c*K.e*K.qQ A B C)/(4*K.a*K.b)

theorem q_eq (A B C : ℝ) :
    -4*K.h*K.a*K.q27 A B C+4*K.h*K.a*K.q28 A B C+12*K.a*K.c*K.e*K.qQ A B C = A ∧
    4*K.a*K.b*K.q27 A B C+12*K.c*K.e*K.qQ A B C = B ∧
    4*K.a*K.b*K.q28 A B C+12*K.c*K.e*K.qQ A B C = C := by
  have u : 12*K.a*K.c*K.e*K.qQ A B C = A-K.h*(C-B)/K.b :=
    mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) K.an) K.cn) K.en)
  have v : 4*K.a*K.b*K.q27 A B C = B-12*K.c*K.e*K.qQ A B C :=
    mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) K.an) K.bn)
  have w : 4*K.a*K.b*K.q28 A B C = C-12*K.c*K.e*K.qQ A B C :=
    mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) K.an) K.bn)
  refine ⟨?_,by linear_combination v,by linear_combination w⟩
  apply mul_left_cancel₀ K.bn
  have u' : K.b*(12*K.a*K.c*K.e*K.qQ A B C) = K.b*A-K.h*(C-B) := by
    rw [u,mul_sub,mul_div_cancel₀ _ K.bn]
  linear_combination u' - K.h*v + K.h*w

def rB (A B C D : ℝ) :=
  (B-2*K.h*C+2*K.h*D-K.b*A)/(6*K.a*K.b*K.c*K.e)
def r29 (A B C D : ℝ) := (B+6*K.h*K.c*K.e*K.rB A B C D)/(K.a*K.b)
def r30 (A B C D : ℝ) := (C+6*(K.h+1)*K.c*K.e*K.rB A B C D)/(2*K.a*K.b)
def r31 (A B C D : ℝ) := (D+6*K.c*K.e*K.rB A B C D)/(K.a*K.b)

theorem r_eq (A B C D : ℝ) :
    K.a*K.r29 A B C D-4*K.h*K.a*K.r30 A B C D+2*K.h*K.a*K.r31 A B C D+
      6*K.c*K.e*K.rB A B C D = A ∧
    K.a*K.b*K.r29 A B C D-6*K.h*K.c*K.e*K.rB A B C D = B ∧
    2*K.a*K.b*K.r30 A B C D-6*(K.h+1)*K.c*K.e*K.rB A B C D = C ∧
    K.a*K.b*K.r31 A B C D-6*K.c*K.e*K.rB A B C D = D := by
  have u : 6*K.a*K.b*K.c*K.e*K.rB A B C D = B-2*K.h*C+2*K.h*D-K.b*A :=
    mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) K.an) K.bn) K.cn) K.en)
  have v : K.a*K.b*K.r29 A B C D = B+6*K.h*K.c*K.e*K.rB A B C D :=
    mul_div_cancel₀ _ (mul_ne_zero K.an K.bn)
  have w : 2*K.a*K.b*K.r30 A B C D = C+6*(K.h+1)*K.c*K.e*K.rB A B C D :=
    mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) K.an) K.bn)
  have z : K.a*K.b*K.r31 A B C D = D+6*K.c*K.e*K.rB A B C D :=
    mul_div_cancel₀ _ (mul_ne_zero K.an K.bn)
  refine ⟨?_,by linear_combination v,by linear_combination w,by linear_combination z⟩
  apply mul_left_cancel₀ K.bn
  unfold a b at *
  linear_combination -u + v - 2*K.h*w + 2*K.h*z

end Knots

end MarkTrace.ProfileEval.Middle
end
end

-- MiddleCore
section
/-! Back-substitution for the sixteen primary rows. The three remaining
columns are the triangle, the common pair entry and the crossed ray. -/
noncomputable section
namespace MarkTrace.ProfileEval.Middle
open Pivot

structure Load where
  K : Knots
  T : ℕ → ℝ
  fee : ℝ
  tri : ℝ
  pair : ℝ
  cross : ℝ

namespace Load
variable (R : Load)

def z21 := R.T 16/2
def z7 := R.T 17/2
def z10 := R.T 21-R.K.a*R.z21
def z3 := R.T 16+R.K.h*R.z10-(3*R.K.h^2-3*R.K.h+1)*R.z21
def z22 := (R.T 14+2/R.K.P.E*R.z7+2*R.K.P.rt/R.K.P.E*R.z10)/(4*R.K.a^2)

def p3 := R.T 3+2*R.K.P.R/R.K.P.E*R.z3+
    3*R.K.P.V^2*R.K.b*R.K.c*R.K.d*R.tri
def p7 := R.T 7-2*(R.K.h^2-3*R.K.h+1)*R.pair-
    12*R.K.P.V^2*R.K.b^2*R.K.c*R.tri
def p20 := R.T 20-2*R.K.h^2*R.pair+24*R.K.h*R.K.P.V^2*R.K.b*R.K.c*R.tri
def q6 := R.T 6+2*R.K.P.m/R.K.P.E*R.fee-
    12*R.K.P.V*R.K.b*(15*R.K.h^2-7*R.K.h+1)*R.tri
def q11 := R.T 11+6*R.K.P.V*R.K.b*R.K.c*R.tri
def q19 := R.T 19-12*R.K.P.V*R.K.b*R.K.c*R.tri
def r8 := R.T 8-R.fee+3*R.K.b*(18*R.K.h^2-6*R.K.h+1)*R.tri+
    12*R.K.f*(3*R.K.h^2-3*R.K.h+1)*R.cross
def r13 := R.T 13+3*R.K.h*R.K.b*R.K.c*R.tri+6*R.K.a*R.K.d*R.K.f*R.cross
def r15 := R.T 15+6*R.K.b^2*R.K.c*R.tri+24*R.K.h*R.K.a*R.K.f*R.cross
def r22 := R.T 22+3*R.K.b*R.K.c*R.tri+6*R.K.a*R.K.f*R.cross

def z6 :=
  -(R.T 9+2*R.K.P.rt/R.K.P.E*R.z7+
    2*R.K.a*R.K.b*(R.K.P.R*R.z21+2*R.K.P.a*R.z22+
      R.K.P.g*R.K.p23 R.p3 R.p7 R.p20+R.K.P.u*R.K.p24 R.p3 R.p7 R.p20))*R.K.P.E/2
def z0 :=
  (R.T 4-R.K.P.R^2/R.K.P.E^2*R.z3+R.K.h*R.fee-
    R.K.h^2*(R.K.r29 R.r8 R.r13 R.r15 R.r22 - 2*R.K.r30 R.r8 R.r13 R.r15 R.r22 +
       R.K.r31 R.r8 R.r13 R.r15 R.r22)+9*R.K.h^3*R.tri-6*R.K.b*R.K.c*R.K.f*R.cross)*R.K.P.E^2

def design : Weights :=
  ⟨R.z0,R.z3,R.z6,R.z7,R.z10,R.fee,R.z21,R.z22,
   R.K.p23 R.p3 R.p7 R.p20,R.K.p24 R.p3 R.p7 R.p20,
   R.pair,R.K.q27 R.q6 R.q11 R.q19,R.K.q28 R.q6 R.q11 R.q19,
   R.K.r29 R.r8 R.r13 R.r15 R.r22,R.K.r30 R.r8 R.r13 R.r15 R.r22,
   R.K.r31 R.r8 R.r13 R.r15 R.r22,R.tri,R.K.pL R.p3 R.p7 R.p20,
   R.K.qQ R.q6 R.q11 R.q19,R.K.rB R.r8 R.r13 R.r15 R.r22,R.cross⟩

def ordinary (i : ℕ) := i < 23 ∧ ¬ omitted i ∧ i ≠ 10 ∧ i ≠ 12 ∧ i ≠ 18

lemma row14 :
    4*R.K.a^2*R.z22 = R.T 14+2/R.K.P.E*R.z7+2*R.K.P.rt/R.K.P.E*R.z10 :=
  mul_div_cancel₀ _ (mul_ne_zero (by norm_num) (pow_ne_zero _ R.K.an))

set_option maxHeartbeats 2300000 in
theorem rows (i : ℕ) (hi : ordinary i) :
    R.design.entry R.K.P R.K.h i = R.T i := by
  obtain ⟨x3,x7,x20⟩ := R.K.p_eq R.p3 R.p7 R.p20
  obtain ⟨x6,x11,x19⟩ := R.K.q_eq R.q6 R.q11 R.q19
  obtain ⟨x8,x13,x15,x22⟩ := R.K.r_eq R.r8 R.r13 R.r15 R.r22
  have x14 := R.row14
  have he := R.K.energy
  have e : i=3 ∨ i=4 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=11 ∨ i=13 ∨
      i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 := by
    unfold ordinary omitted at hi
    omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Weights.entry,design]
  · simp only [p3,Knots.a,Knots.b,Knots.c,Knots.d,Knots.e] at x3 ⊢
    linear_combination x3
  · unfold z0 Knots.b Knots.c Knots.f
    field_simp
    ring
  · simp only [q6,Knots.a,Knots.b,Knots.c,Knots.e] at x6 ⊢
    linear_combination x6
  · simp only [p7,Knots.a,Knots.b,Knots.c,Knots.e] at x7 ⊢
    linear_combination x7
  · simp only [r8,Knots.a,Knots.b,Knots.c,Knots.e,Knots.f] at x8 ⊢
    linear_combination x8
  · unfold z6 Knots.a Knots.b
    field_simp
    ring
  · simp only [q11,Knots.a,Knots.b,Knots.c,Knots.e] at x11 ⊢
    linear_combination x11
  · simp only [r13,Knots.a,Knots.b,Knots.c,Knots.d,Knots.e,Knots.f] at x13 ⊢
    linear_combination x13
  · unfold Knots.a at x14
    linear_combination x14
  · simp only [r15,Knots.a,Knots.b,Knots.c,Knots.e,Knots.f] at x15 ⊢
    linear_combination x15
  · unfold z3
    ring
  · unfold z7
    ring
  · simp only [q19,Knots.a,Knots.b,Knots.c,Knots.e] at x19 ⊢
    linear_combination x19
  · simp only [p20,Knots.a,Knots.b,Knots.c,Knots.e] at x20 ⊢
    linear_combination x20
  · unfold z10 Knots.a
    ring
  · simp only [r22,Knots.a,Knots.b,Knots.c,Knots.e,Knots.f] at x22 ⊢
    linear_combination x22

end Load

end MarkTrace.ProfileEval.Middle
end
end

-- MiddleRebuild
section
namespace MarkTrace.Safe
open ProfileEval
open Ball
open ProfileEval.Middle Pivot

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
structure Marked where
  C : Ball
  E : Ball
  R : Ball
  rt : Ball
  m : Ball
  a : Ball
  g : Ball
  u : Ball
  V : Ball

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
structure Marked.OK (xa : Marked) (xb : Pivot.Marks) : Prop where
  C : Holds xa.C xb.C
  E : Holds xa.E xb.E
  R : Holds xa.R xb.R
  rt : Holds xa.rt xb.rt
  m : Holds xa.m xb.m
  a : Holds xa.a xb.a
  g : Holds xa.g xb.g
  u : Holds xa.u xb.u
  V : Holds xa.V xb.V

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
structure Grid where
  z0 : Ball
  z3 : Ball
  z6 : Ball
  z7 : Ball
  z10 : Ball
  z15 : Ball
  z21 : Ball
  z22 : Ball
  z23 : Ball
  z24 : Ball
  z25 : Ball
  z27 : Ball
  z28 : Ball
  z29 : Ball
  z30 : Ball
  z31 : Ball
  D : Ball
  L : Ball
  Q : Ball
  B : Ball
  W : Ball

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
structure Grid.OK (xa : Grid) (xb : Middle.Weights) : Prop where
  z0 : Holds xa.z0 xb.z0
  z3 : Holds xa.z3 xb.z3
  z6 : Holds xa.z6 xb.z6
  z7 : Holds xa.z7 xb.z7
  z10 : Holds xa.z10 xb.z10
  z15 : Holds xa.z15 xb.z15
  z21 : Holds xa.z21 xb.z21
  z22 : Holds xa.z22 xb.z22
  z23 : Holds xa.z23 xb.z23
  z24 : Holds xa.z24 xb.z24
  z25 : Holds xa.z25 xb.z25
  z27 : Holds xa.z27 xb.z27
  z28 : Holds xa.z28 xb.z28
  z29 : Holds xa.z29 xb.z29
  z30 : Holds xa.z30 xb.z30
  z31 : Holds xa.z31 xb.z31
  D : Holds xa.D xb.D
  L : Holds xa.L xb.L
  Q : Holds xa.Q xb.Q
  B : Holds xa.B xb.B
  W : Holds xa.W xb.W

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def label (h b z c l : Ball) : Marked :=
  ⟨c,(rowE h b z),(l^2),(l * (rowt h z)),(((rowE h b z) * (rowq h z)) / l),(l * (rowq h z)),(rowg h b z),(rowu h b z),(z / l)⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem label_ok {P : Base} {h b z c l : Ball}
    (hh : h.Holds P.h) (hb : b.Holds P.b) (hz : z.Holds P.z) (hc : c.Holds P.c)
    (hl : l.Holds P.l) : (label h b z c l).OK P.marks :=
  ⟨hc,
    (ok_rowE hh hb hz),
    (Holds.pow hl 2),
    (Holds.mul hl (ok_rowt hh hz)),
    (Holds.div (Holds.mul (ok_rowE hh hb hz) (ok_rowq hh hz)) hl),
    (Holds.mul hl (ok_rowq hh hz)),
    (ok_rowg hh hb hz),
    (ok_rowu hh hb hz),
    (Holds.div hz hl)⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def rebuild (h : Ball) (Y : Marked) (T : ℕ → Ball) (fee tri pair cross : Ball) : Grid :=
  let a := (h - 1)
  let b := ((2 * h) - 1)
  let c := ((3 * h) - 1)
  let d := ((4 * h) - 1)
  let e := ((5 * h) - 1)
  let f := (((6 * h) - 1) * ((7 * h) - 1))
  let z21 := ((T 16) / 2)
  let z7 := ((T 17) / 2)
  let z10 := ((T 21) - (a * z21))
  let z3 := (((T 16) + (h * z10)) - ((((3 * (h^2)) - (3 * h)) + 1) * z21))
  let z22 := ((((T 14) + ((2 / Y.E) * z7)) + (((2 * Y.rt) / Y.E) * z10)) / (4 * (a^2)))
  let p3 := (((T 3) + (((2 * Y.R) / Y.E) * z3)) + (((((3 * (Y.V^2)) * b) * c) * d) * tri))
  let p7 := (((T 7) - ((2 * (((h^2) - (3 * h)) + 1)) * pair)) - ((((12 * (Y.V^2)) * (b^2)) * c) * tri))
  let p20 := (((T 20) - ((2 * (h^2)) * pair)) + (((((24 * h) * (Y.V^2)) * b) * c) * tri))
  let q6 := (((T 6) + (((2 * Y.m) / Y.E) * fee)) - ((((12 * Y.V) * b) * (((15 * (h^2)) - (7 * h)) + 1)) * tri))
  let q11 := ((T 11) + ((((6 * Y.V) * b) * c) * tri))
  let q19 := ((T 19) - ((((12 * Y.V) * b) * c) * tri))
  let r8 := ((((T 8) - fee) + (((3 * b) * (((18 * (h^2)) - (6 * h)) + 1)) * tri)) + (((12 * f) * (((3 * (h^2)) - (3 * h)) + 1)) * cross))
  let r13 := (((T 13) + ((((3 * h) * b) * c) * tri)) + ((((6 * a) * d) * f) * cross))
  let r15 := (((T 15) + (((6 * (b^2)) * c) * tri)) + ((((24 * h) * a) * f) * cross))
  let r22 := (((T 22) + (((3 * b) * c) * tri)) + (((6 * a) * f) * cross))
  let pdelta := ((p3 - (a * (p7 + p20))) / (2 * b))
  let pL := ((((2 * a) * pdelta) - (p7 + p20)) / ((6 * c) * e))
  let p24 := ((p20 + (((6 * h) * e) * pL)) / ((2 * a) * b))
  let p23 := (p24 + pdelta)
  let qQ := ((q6 - ((h * (q19 - q11)) / b)) / (((12 * a) * c) * e))
  let q27 := ((q11 - (((12 * c) * e) * qQ)) / ((4 * a) * b))
  let q28 := ((q19 - (((12 * c) * e) * qQ)) / ((4 * a) * b))
  let rB := ((((r13 - ((2 * h) * r15)) + ((2 * h) * r22)) - (b * r8)) / ((((6 * a) * b) * c) * e))
  let r29 := ((r13 + ((((6 * h) * c) * e) * rB)) / (a * b))
  let r30 := ((r15 + ((((6 * (h + 1)) * c) * e) * rB)) / ((2 * a) * b))
  let r31 := ((r22 + (((6 * c) * e) * rB)) / (a * b))
  let z6 := (((-(((T 9) + (((2 * Y.rt) / Y.E) * z7)) + (((2 * a) * b) * ((((Y.R * z21) + ((2 * Y.a) * z22)) + (Y.g * p23)) + (Y.u * p24))))) * Y.E) / 2)
  let z0 := (((((((T 4) - (((Y.R^2) / (Y.E^2)) * z3)) + (h * fee)) - ((h^2) * ((r29 - (2 * r30)) + r31))) + ((9 * (h^3)) * tri)) - ((((6 * b) * c) * f) * cross)) * (Y.E^2))
  ⟨z0,z3,z6,z7,z10,fee,z21,z22,p23,p24,pair,q27,q28,r29,r30,r31,tri,pL,qQ,rB,cross⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def All23 (T : ℕ → Ball) (t : ℕ → ℝ) := ∀ i, i < 23 → (T i).Holds (t i)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem rebuild_ok {K : Middle.Knots} {h : Ball} {Y : Marked} {T : ℕ → Ball} {t : ℕ → ℝ}
    {fee tri pair cross : Ball} {q x y z : ℝ}
    (hh : h.Holds K.h) (hY : Y.OK K.P) (hT : All23 T t)
    (hfee : fee.Holds q) (htri : tri.Holds x) (hpair : pair.Holds y) (hcross : cross.Holds z) :
    (rebuild h Y T fee tri pair cross).OK (Middle.Load.mk K t q x y z).design := by
  have ha := (Holds.sub hh Holds.one)
  have hb := (Holds.sub (Holds.mul (Holds.constNat 2) hh) Holds.one)
  have hc := (Holds.sub (Holds.mul (Holds.constNat 3) hh) Holds.one)
  have hd := (Holds.sub (Holds.mul (Holds.constNat 4) hh) Holds.one)
  have he := (Holds.sub (Holds.mul (Holds.constNat 5) hh) Holds.one)
  have hf := (Holds.mul (Holds.sub (Holds.mul (Holds.constNat 6) hh) Holds.one) (Holds.sub (Holds.mul (Holds.constNat 7) hh) Holds.one))
  have hz21 := (Holds.div (hT 16 (by decide)) (Holds.constNat 2))
  have hz7 := (Holds.div (hT 17 (by decide)) (Holds.constNat 2))
  have hz10 := (Holds.sub (hT 21 (by decide)) (Holds.mul ha hz21))
  have hz3 := (Holds.sub (Holds.add (hT 16 (by decide)) (Holds.mul hh hz10)) (Holds.mul (Holds.add (Holds.sub (Holds.mul (Holds.constNat 3) (Holds.pow hh 2)) (Holds.mul (Holds.constNat 3) hh)) Holds.one) hz21))
  have hz22 := (Holds.div (Holds.add (Holds.add (hT 14 (by decide)) (Holds.mul (Holds.div (Holds.constNat 2) hY.E) hz7)) (Holds.mul (Holds.div (Holds.mul (Holds.constNat 2) hY.rt) hY.E) hz10)) (Holds.mul (Holds.constNat 4) (Holds.pow ha 2)))
  have hp3 := (Holds.add (Holds.add (hT 3 (by decide)) (Holds.mul (Holds.div (Holds.mul (Holds.constNat 2) hY.R) hY.E) hz3)) (Holds.mul (Holds.mul (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 3) (Holds.pow hY.V 2)) hb) hc) hd) htri))
  have hp7 := (Holds.sub (Holds.sub (hT 7 (by decide)) (Holds.mul (Holds.mul (Holds.constNat 2) (Holds.add (Holds.sub (Holds.pow hh 2) (Holds.mul (Holds.constNat 3) hh)) Holds.one)) hpair)) (Holds.mul (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 12) (Holds.pow hY.V 2)) (Holds.pow hb 2)) hc) htri))
  have hp20 := (Holds.add (Holds.sub (hT 20 (by decide)) (Holds.mul (Holds.mul (Holds.constNat 2) (Holds.pow hh 2)) hpair)) (Holds.mul (Holds.mul (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 24) hh) (Holds.pow hY.V 2)) hb) hc) htri))
  have hq6 := (Holds.sub (Holds.add (hT 6 (by decide)) (Holds.mul (Holds.div (Holds.mul (Holds.constNat 2) hY.m) hY.E) hfee)) (Holds.mul (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 12) hY.V) hb) (Holds.add (Holds.sub (Holds.mul (Holds.constNat 15) (Holds.pow hh 2)) (Holds.mul (Holds.constNat 7) hh)) Holds.one)) htri))
  have hq11 := (Holds.add (hT 11 (by decide)) (Holds.mul (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 6) hY.V) hb) hc) htri))
  have hq19 := (Holds.sub (hT 19 (by decide)) (Holds.mul (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 12) hY.V) hb) hc) htri))
  have hr8 := (Holds.add (Holds.add (Holds.sub (hT 8 (by decide)) hfee) (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 3) hb) (Holds.add (Holds.sub (Holds.mul (Holds.constNat 18) (Holds.pow hh 2)) (Holds.mul (Holds.constNat 6) hh)) Holds.one)) htri)) (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 12) hf) (Holds.add (Holds.sub (Holds.mul (Holds.constNat 3) (Holds.pow hh 2)) (Holds.mul (Holds.constNat 3) hh)) Holds.one)) hcross))
  have hr13 := (Holds.add (Holds.add (hT 13 (by decide)) (Holds.mul (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 3) hh) hb) hc) htri)) (Holds.mul (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 6) ha) hd) hf) hcross))
  have hr15 := (Holds.add (Holds.add (hT 15 (by decide)) (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 6) (Holds.pow hb 2)) hc) htri)) (Holds.mul (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 24) hh) ha) hf) hcross))
  have hr22 := (Holds.add (Holds.add (hT 22 (by decide)) (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 3) hb) hc) htri)) (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 6) ha) hf) hcross))
  have hpdelta := (Holds.div (Holds.sub hp3 (Holds.mul ha (Holds.add hp7 hp20))) (Holds.mul (Holds.constNat 2) hb))
  have hpL := (Holds.div (Holds.sub (Holds.mul (Holds.mul (Holds.constNat 2) ha) hpdelta) (Holds.add hp7 hp20)) (Holds.mul (Holds.mul (Holds.constNat 6) hc) he))
  have hp24 := (Holds.div (Holds.add hp20 (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 6) hh) he) hpL)) (Holds.mul (Holds.mul (Holds.constNat 2) ha) hb))
  have hp23 := (Holds.add hp24 hpdelta)
  have hqQ := (Holds.div (Holds.sub hq6 (Holds.div (Holds.mul hh (Holds.sub hq19 hq11)) hb)) (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 12) ha) hc) he))
  have hq27 := (Holds.div (Holds.sub hq11 (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 12) hc) he) hqQ)) (Holds.mul (Holds.mul (Holds.constNat 4) ha) hb))
  have hq28 := (Holds.div (Holds.sub hq19 (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 12) hc) he) hqQ)) (Holds.mul (Holds.mul (Holds.constNat 4) ha) hb))
  have hrB := (Holds.div (Holds.sub (Holds.add (Holds.sub hr13 (Holds.mul (Holds.mul (Holds.constNat 2) hh) hr15)) (Holds.mul (Holds.mul (Holds.constNat 2) hh) hr22)) (Holds.mul hb hr8)) (Holds.mul (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 6) ha) hb) hc) he))
  have hr29 := (Holds.div (Holds.add hr13 (Holds.mul (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 6) hh) hc) he) hrB)) (Holds.mul ha hb))
  have hr30 := (Holds.div (Holds.add hr15 (Holds.mul (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 6) (Holds.add hh Holds.one)) hc) he) hrB)) (Holds.mul (Holds.mul (Holds.constNat 2) ha) hb))
  have hr31 := (Holds.div (Holds.add hr22 (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 6) hc) he) hrB)) (Holds.mul ha hb))
  have hz6 := (Holds.div (Holds.mul (Holds.neg (Holds.add (Holds.add (hT 9 (by decide)) (Holds.mul (Holds.div (Holds.mul (Holds.constNat 2) hY.rt) hY.E) hz7)) (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 2) ha) hb) (Holds.add (Holds.add (Holds.add (Holds.mul hY.R hz21) (Holds.mul (Holds.mul (Holds.constNat 2) hY.a) hz22)) (Holds.mul hY.g hp23)) (Holds.mul hY.u hp24))))) hY.E) (Holds.constNat 2))
  have hz0 := (Holds.mul (Holds.sub (Holds.add (Holds.sub (Holds.add (Holds.sub (hT 4 (by decide)) (Holds.mul (Holds.div (Holds.pow hY.R 2) (Holds.pow hY.E 2)) hz3)) (Holds.mul hh hfee)) (Holds.mul (Holds.pow hh 2) (Holds.add (Holds.sub hr29 (Holds.mul (Holds.constNat 2) hr30)) hr31))) (Holds.mul (Holds.mul (Holds.constNat 9) (Holds.pow hh 3)) htri)) (Holds.mul (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 6) hb) hc) hf) hcross)) (Holds.pow hY.E 2))
  exact ⟨hz0,hz3,hz6,hz7,hz10,hfee,hz21,hz22,hp23,hp24,hpair,hq27,hq28,hr29,hr30,hr31,htri,hpL,hqQ,hrB,hcross⟩

end MarkTrace.Safe
end

-- MiddleLinear
section
/-! Signed sums of charts and a three-row solve, using only real field identities. -/
noncomputable section
namespace MarkTrace.ProfileEval.Middle
open Pivot

namespace Weights
def plus (X : Weights) (r : ℝ) (Y : Weights) : Weights :=
  ⟨X.z0+r*Y.z0,
   X.z3+r*Y.z3,
   X.z6+r*Y.z6,
   X.z7+r*Y.z7,
   X.z10+r*Y.z10,
   X.z15+r*Y.z15,
   X.z21+r*Y.z21,
   X.z22+r*Y.z22,
   X.z23+r*Y.z23,
   X.z24+r*Y.z24,
   X.z25+r*Y.z25,
   X.z27+r*Y.z27,
   X.z28+r*Y.z28,
   X.z29+r*Y.z29,
   X.z30+r*Y.z30,
   X.z31+r*Y.z31,
   X.D+r*Y.D,
   X.L+r*Y.L,
   X.Q+r*Y.Q,
   X.B+r*Y.B,
   X.W+r*Y.W⟩

set_option maxHeartbeats 2100000 in
theorem plus_entry (X : Weights) (r : ℝ) (Y : Weights) (P : Marks) (h : ℝ)
    (i : ℕ) (hi : i < 23) :
    (X.plus r Y).entry P h i = X.entry P h i + r*Y.entry P h i := by
  interval_cases i <;> simp only [entry,plus] <;> ring

end Weights

structure Three where
  x : ℝ
  y : ℝ
  z : ℝ

namespace Three
variable (A B C T : Three)

def det := A.x*(B.y*C.z-B.z*C.y)-A.y*(B.x*C.z-B.z*C.x)+A.z*(B.x*C.y-B.y*C.x)

def solve : Three := ⟨det T B C / det A B C,det A T C / det A B C,det A B T / det A B C⟩

theorem equations (hn : det A B C ≠ 0) :
    (A.solve B C T).x*A.x+(A.solve B C T).y*B.x+(A.solve B C T).z*C.x = T.x ∧
    (A.solve B C T).x*A.y+(A.solve B C T).y*B.y+(A.solve B C T).z*C.y = T.y ∧
    (A.solve B C T).x*A.z+(A.solve B C T).y*B.z+(A.solve B C T).z*C.z = T.z := by
  refine ⟨?_,?_,?_⟩ <;> simp only [solve] <;> field_simp <;> unfold det <;> ring

end Three

end MarkTrace.ProfileEval.Middle
end
end

-- MiddleSolve
section
/-! Four right-hand sides turn the last three equations into an ordinary
three by three system. Existence uses no numerical root solver. -/
noncomputable section
namespace MarkTrace.ProfileEval.Middle
open Pivot

namespace Knots
variable (K : Knots)

def rhs (T : ℕ → ℝ) (fee : ℝ) : Weights :=
  (Load.mk K T fee 0 0 0).design
def X : Weights := (Load.mk K (fun _ => 0) 0 1 0 0).design
def Y : Weights := (Load.mk K (fun _ => 0) 0 0 1 0).design
def Z : Weights := (Load.mk K (fun _ => 0) 0 0 0 1).design

def image (U : Weights) : Three :=
  ⟨U.entry K.P K.h 10,U.entry K.P K.h 12,U.entry K.P K.h 18⟩

def residual (T : ℕ → ℝ) (U : Weights) : Three :=
  ⟨T 10-U.entry K.P K.h 10,T 12-U.entry K.P K.h 12,T 18-U.entry K.P K.h 18⟩

def determinant := (K.image K.X).det (K.image K.Y) (K.image K.Z)
def solution (T : ℕ → ℝ) (fee : ℝ) :=
  (K.image K.X).solve (K.image K.Y) (K.image K.Z) (K.residual T (K.rhs T fee))

def add (U : Weights) (s : Three) :=
  ((U.plus s.x K.X).plus s.y K.Y).plus s.z K.Z

def answer (T : ℕ → ℝ) (fee : ℝ) := K.add (K.rhs T fee) (K.solution T fee)

lemma add_entry (U : Weights) (s : Three) (i : ℕ) (hi : i < 23) :
    (K.add U s).entry K.P K.h i = U.entry K.P K.h i +
      (s.x*K.X.entry K.P K.h i+s.y*K.Y.entry K.P K.h i+s.z*K.Z.entry K.P K.h i) := by
  rw [add,Weights.plus_entry _ _ _ _ _ i hi,Weights.plus_entry _ _ _ _ _ i hi,
    Weights.plus_entry _ _ _ _ _ i hi]
  simp only [add_assoc]

lemma on_ordinary (T : ℕ → ℝ) (fee : ℝ) (s : Three) (i : ℕ) (ho : Load.ordinary i) :
    (K.add (K.rhs T fee) s).entry K.P K.h i = T i := by
  rw [K.add_entry _ _ _ ho.1]
  have e : (K.rhs T fee).entry K.P K.h i = T i :=
    (Load.mk K T fee 0 0 0).rows _ ho
  have ex : K.X.entry K.P K.h i = 0 := (Load.mk K (fun _ => 0) 0 1 0 0).rows _ ho
  have ey : K.Y.entry K.P K.h i = 0 := (Load.mk K (fun _ => 0) 0 0 1 0).rows _ ho
  have ez : K.Z.entry K.P K.h i = 0 := (Load.mk K (fun _ => 0) 0 0 0 1).rows _ ho
  rw [e,ex,ey,ez]
  simp

private lemma achieve {u v x : ℝ} (e : v = x-u) : u+v=x := by rw [e]; ring

lemma on_special (T : ℕ → ℝ) (fee : ℝ) (hn : K.determinant ≠ 0) :
    (K.answer T fee).entry K.P K.h 10 = T 10 ∧
    (K.answer T fee).entry K.P K.h 12 = T 12 ∧
    (K.answer T fee).entry K.P K.h 18 = T 18 := by
  have a := Three.equations (K.image K.X) (K.image K.Y) (K.image K.Z)
    (K.residual T (K.rhs T fee)) hn
  refine ⟨?_,?_,?_⟩
  · rw [answer,K.add_entry _ _ _ (by decide)]
    exact achieve a.1
  · rw [answer,K.add_entry _ _ _ (by decide)]
    exact achieve a.2.1
  · rw [answer,K.add_entry _ _ _ (by decide)]
    exact achieve a.2.2

theorem exact_table (T : ℕ → ℝ) (fee : ℝ) (hn : K.determinant ≠ 0)
    (i : ℕ) (hi : i < 23) (hu : ¬ omitted i) :
    (K.answer T fee).entry K.P K.h i = T i := by
  obtain ⟨a,b,c⟩ := K.on_special T fee hn
  by_cases t : i = 10
  · exact t.symm ▸ a
  by_cases u : i = 12
  · exact u.symm ▸ b
  by_cases v : i = 18
  · exact v.symm ▸ c
  exact K.on_ordinary T fee _ i ⟨hi,hu,t,u,v⟩

end Knots

def knots (P : Base) (h : 7*P.h < 1) : Knots := ⟨P.h,P.marks,P.hh,h,P.hE⟩
def table (P : Base) (F : Form) (h : 7*P.h < 1) (fee : ℝ) :=
   (knots P h).answer (Weights.scaled P.c F) fee

def signedTable (P : Base) (F : Form) (h : 7*P.h < 1) (fee : ℝ)
    (hn : (knots P h).determinant ≠ 0)
    (hg : ((table P F h fee).mat (P.c^4*F (atom 0)) (P.c^2*F (atom 1))).Good) :
    P.Sample F :=
  Weights.sample (table P F h fee) hg
    (fun i hi hu => ((knots P h).exact_table (Weights.scaled P.c F) fee hn i hi hu).symm)

end MarkTrace.ProfileEval.Middle
end
end

-- MiddleCramer
section
namespace MarkTrace.Safe
open ProfileEval
open Ball
open ProfileEval.Middle Pivot

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
structure V3 where
  x : Ball
  y : Ball
  z : Ball

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
structure V3.OK (xa : V3) (xb : Middle.Three) : Prop where
  x : Holds xa.x xb.x
  y : Holds xa.y xb.y
  z : Holds xa.z xb.z

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def gplus (X : Grid) (r : Ball) (Y : Grid) : Grid :=
   ⟨(X.z0 + (r * Y.z0)),
   (X.z3 + (r * Y.z3)),
   (X.z6 + (r * Y.z6)),
   (X.z7 + (r * Y.z7)),
   (X.z10 + (r * Y.z10)),
   (X.z15 + (r * Y.z15)),
   (X.z21 + (r * Y.z21)),
   (X.z22 + (r * Y.z22)),
   (X.z23 + (r * Y.z23)),
   (X.z24 + (r * Y.z24)),
   (X.z25 + (r * Y.z25)),
   (X.z27 + (r * Y.z27)),
   (X.z28 + (r * Y.z28)),
   (X.z29 + (r * Y.z29)),
   (X.z30 + (r * Y.z30)),
   (X.z31 + (r * Y.z31)),
   (X.D + (r * Y.D)),
   (X.L + (r * Y.L)),
   (X.Q + (r * Y.Q)),
   (X.B + (r * Y.B)),
   (X.W + (r * Y.W))⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_gplus {X : Grid} {X0 : Middle.Weights} {r : Ball} {r0 : ℝ} {Y : Grid} {Y0 : Middle.Weights}
    (hX : Grid.OK X X0) (hr : Holds r r0) (hY : Grid.OK Y Y0) :
    Grid.OK (gplus X r Y) (Middle.Weights.plus X0 r0 Y0) :=
   ⟨(Holds.add hX.z0 (Holds.mul hr hY.z0)),
   (Holds.add hX.z3 (Holds.mul hr hY.z3)),
   (Holds.add hX.z6 (Holds.mul hr hY.z6)),
   (Holds.add hX.z7 (Holds.mul hr hY.z7)),
   (Holds.add hX.z10 (Holds.mul hr hY.z10)),
   (Holds.add hX.z15 (Holds.mul hr hY.z15)),
   (Holds.add hX.z21 (Holds.mul hr hY.z21)),
   (Holds.add hX.z22 (Holds.mul hr hY.z22)),
   (Holds.add hX.z23 (Holds.mul hr hY.z23)),
   (Holds.add hX.z24 (Holds.mul hr hY.z24)),
   (Holds.add hX.z25 (Holds.mul hr hY.z25)),
   (Holds.add hX.z27 (Holds.mul hr hY.z27)),
   (Holds.add hX.z28 (Holds.mul hr hY.z28)),
   (Holds.add hX.z29 (Holds.mul hr hY.z29)),
   (Holds.add hX.z30 (Holds.mul hr hY.z30)),
   (Holds.add hX.z31 (Holds.mul hr hY.z31)),
   (Holds.add hX.D (Holds.mul hr hY.D)),
   (Holds.add hX.L (Holds.mul hr hY.L)),
   (Holds.add hX.Q (Holds.mul hr hY.Q)),
   (Holds.add hX.B (Holds.mul hr hY.B)),
   (Holds.add hX.W (Holds.mul hr hY.W))⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def special10 (P : Marked) (h : Ball) (Z : Grid) : Ball :=
   ((((((((-2) * P.R) * (h - 1)) * ((2 * h) - 1)) * Z.z23) + (((((-4) * P.a) * (h - 1)) * ((2 * h) - 1)) * Z.z27)) + (((((-2) * P.g) * (h - 1)) * ((2 * h) - 1)) * Z.z29)) + (((((-2) * P.u) * (h - 1)) * ((2 * h) - 1)) * Z.z30))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_special10 {P : Marked} {P0 : Pivot.Marks} {h : Ball} {h0 : ℝ} {Z : Grid} {Z0 : Middle.Weights}
    (hP : Marked.OK P P0) (hh : Holds h h0) (hZ : Grid.OK Z Z0) :
    Holds (special10 P h Z) (Z0.entry P0 h0 10) :=
   (Holds.add (Holds.add (Holds.add (Holds.mul (Holds.mul (Holds.mul (Holds.mul (Holds.neg (Holds.constNat 2)) hP.R) (Holds.sub hh Holds.one)) (Holds.sub (Holds.mul (Holds.constNat 2) hh) Holds.one)) hZ.z23) (Holds.mul (Holds.mul (Holds.mul (Holds.mul (Holds.neg (Holds.constNat 4)) hP.a) (Holds.sub hh Holds.one)) (Holds.sub (Holds.mul (Holds.constNat 2) hh) Holds.one)) hZ.z27)) (Holds.mul (Holds.mul (Holds.mul (Holds.mul (Holds.neg (Holds.constNat 2)) hP.g) (Holds.sub hh Holds.one)) (Holds.sub (Holds.mul (Holds.constNat 2) hh) Holds.one)) hZ.z29)) (Holds.mul (Holds.mul (Holds.mul (Holds.mul (Holds.neg (Holds.constNat 2)) hP.u) (Holds.sub hh Holds.one)) (Holds.sub (Holds.mul (Holds.constNat 2) hh) Holds.one)) hZ.z30))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def special12 (P : Marked) (h : Ball) (Z : Grid) : Ball :=
   (((((((((1 / (P.E^2)) * Z.z6) + (((2 * P.rt) / (P.E^2)) * Z.z7)) + (((P.rt^2) / (P.E^2)) * Z.z10)) + (((P.m^2) / (P.E^2)) * Z.z15)) + (((2 * (h - 1)) * ((2 * h) - 1)) * Z.z23)) + (((2 * h) * ((2 * h) - 1)) * Z.z25)) + (((((-6) * (P.V^2)) * ((2 * h) - 1)) * (((14 * (h^2)) - (7 * h)) + 1)) * Z.D)) + (((6 * ((5 * h) - 1)) * (((2 * (h^2)) - (4 * h)) + 1)) * Z.L))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_special12 {P : Marked} {P0 : Pivot.Marks} {h : Ball} {h0 : ℝ} {Z : Grid} {Z0 : Middle.Weights}
    (hP : Marked.OK P P0) (hh : Holds h h0) (hZ : Grid.OK Z Z0) :
    Holds (special12 P h Z) (Z0.entry P0 h0 12) :=
   (Holds.add (Holds.add (Holds.add (Holds.add (Holds.add (Holds.add (Holds.add (Holds.mul (Holds.div Holds.one (Holds.pow hP.E 2)) hZ.z6) (Holds.mul (Holds.div (Holds.mul (Holds.constNat 2) hP.rt) (Holds.pow hP.E 2)) hZ.z7)) (Holds.mul (Holds.div (Holds.pow hP.rt 2) (Holds.pow hP.E 2)) hZ.z10)) (Holds.mul (Holds.div (Holds.pow hP.m 2) (Holds.pow hP.E 2)) hZ.z15)) (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 2) (Holds.sub hh Holds.one)) (Holds.sub (Holds.mul (Holds.constNat 2) hh) Holds.one)) hZ.z23)) (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 2) hh) (Holds.sub (Holds.mul (Holds.constNat 2) hh) Holds.one)) hZ.z25)) (Holds.mul (Holds.mul (Holds.mul (Holds.mul (Holds.neg (Holds.constNat 6)) (Holds.pow hP.V 2)) (Holds.sub (Holds.mul (Holds.constNat 2) hh) Holds.one)) (Holds.add (Holds.sub (Holds.mul (Holds.constNat 14) (Holds.pow hh 2)) (Holds.mul (Holds.constNat 7) hh)) Holds.one)) hZ.D)) (Holds.mul (Holds.mul (Holds.mul (Holds.constNat 6) (Holds.sub (Holds.mul (Holds.constNat 5) hh) Holds.one)) (Holds.add (Holds.sub (Holds.mul (Holds.constNat 2) (Holds.pow hh 2)) (Holds.mul (Holds.constNat 4) hh)) Holds.one)) hZ.L))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def special18 (P : Marked) (h : Ball) (Z : Grid) : Ball :=
   ((((((((-2) * P.R) * (h - 1)) * ((2 * h) - 1)) * Z.z24) + (((((-4) * P.a) * (h - 1)) * ((2 * h) - 1)) * Z.z28)) + (((((-2) * P.g) * (h - 1)) * ((2 * h) - 1)) * Z.z30)) + (((((-2) * P.u) * (h - 1)) * ((2 * h) - 1)) * Z.z31))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_special18 {P : Marked} {P0 : Pivot.Marks} {h : Ball} {h0 : ℝ} {Z : Grid} {Z0 : Middle.Weights}
    (hP : Marked.OK P P0) (hh : Holds h h0) (hZ : Grid.OK Z Z0) :
    Holds (special18 P h Z) (Z0.entry P0 h0 18) :=
   (Holds.add (Holds.add (Holds.add (Holds.mul (Holds.mul (Holds.mul (Holds.mul (Holds.neg (Holds.constNat 2)) hP.R) (Holds.sub hh Holds.one)) (Holds.sub (Holds.mul (Holds.constNat 2) hh) Holds.one)) hZ.z24) (Holds.mul (Holds.mul (Holds.mul (Holds.mul (Holds.neg (Holds.constNat 4)) hP.a) (Holds.sub hh Holds.one)) (Holds.sub (Holds.mul (Holds.constNat 2) hh) Holds.one)) hZ.z28)) (Holds.mul (Holds.mul (Holds.mul (Holds.mul (Holds.neg (Holds.constNat 2)) hP.g) (Holds.sub hh Holds.one)) (Holds.sub (Holds.mul (Holds.constNat 2) hh) Holds.one)) hZ.z30)) (Holds.mul (Holds.mul (Holds.mul (Holds.mul (Holds.neg (Holds.constNat 2)) hP.u) (Holds.sub hh Holds.one)) (Holds.sub (Holds.mul (Holds.constNat 2) hh) Holds.one)) hZ.z31))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def vdet (A : V3) (B : V3) (C : V3) : Ball :=
   (((A.x * ((B.y * C.z) - (B.z * C.y))) - (A.y * ((B.x * C.z) - (B.z * C.x)))) + (A.z * ((B.x * C.y) - (B.y * C.x))))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_vdet {A : V3} {A0 : Middle.Three} {B : V3} {B0 : Middle.Three} {C : V3} {C0 : Middle.Three}
    (hA : V3.OK A A0) (hB : V3.OK B B0) (hC : V3.OK C C0) :
    Holds (vdet A B C) (Middle.Three.det A0 B0 C0) :=
   (Holds.add (Holds.sub (Holds.mul hA.x (Holds.sub (Holds.mul hB.y hC.z) (Holds.mul hB.z hC.y))) (Holds.mul hA.y (Holds.sub (Holds.mul hB.x hC.z) (Holds.mul hB.z hC.x)))) (Holds.mul hA.z (Holds.sub (Holds.mul hB.x hC.y) (Holds.mul hB.y hC.x))))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def vsolve (A : V3) (B : V3) (C : V3) (T : V3) : V3 :=
   ⟨((vdet T B C) / (vdet A B C)),
   ((vdet A T C) / (vdet A B C)),
   ((vdet A B T) / (vdet A B C))⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem ok_vsolve {A : V3} {A0 : Middle.Three} {B : V3} {B0 : Middle.Three} {C : V3} {C0 : Middle.Three} {T : V3} {T0 : Middle.Three}
    (hA : V3.OK A A0) (hB : V3.OK B B0) (hC : V3.OK C C0) (hT : V3.OK T T0) :
    V3.OK (vsolve A B C T) (Middle.Three.solve A0 B0 C0 T0) :=
   ⟨(Holds.div (ok_vdet hT hB hC) (ok_vdet hA hB hC)),
   (Holds.div (ok_vdet hA hT hC) (ok_vdet hA hB hC)),
   (Holds.div (ok_vdet hA hB hT) (ok_vdet hA hB hC))⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def packed (h : Ball) (P : Marked) (Z : Grid) : V3 :=
  ⟨special10 P h Z,special12 P h Z,special18 P h Z⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def missing (h : Ball) (P : Marked) (T : ℕ → Ball) (Z : Grid) : V3 :=
  ⟨T 10-special10 P h Z,T 12-special12 P h Z,T 18-special18 P h Z⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem packed_ok {K : Middle.Knots} {h : Ball} {P : Marked} {Z : Grid} {u : Middle.Weights}
    (hh : h.Holds K.h) (hp : P.OK K.P) (hz : Z.OK u) :
    (packed h P Z).OK (K.image u) :=
  ⟨ok_special10 hp hh hz,ok_special12 hp hh hz,ok_special18 hp hh hz⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem missing_ok {K : Middle.Knots} {h : Ball} {P : Marked} {Z : Grid} {u : Middle.Weights}
    {T : ℕ → Ball} {t : ℕ → ℝ}
    (hh : h.Holds K.h) (hp : P.OK K.P) (ht : All23 T t) (hz : Z.OK u) :
    (missing h P T Z).OK (K.residual t u) :=
  ⟨(ht 10 (by decide)).sub (ok_special10 hp hh hz),
   (ht 12 (by decide)).sub (ok_special12 hp hh hz),
   (ht 18 (by decide)).sub (ok_special18 hp hh hz)⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
def recover (h : Ball) (P : Marked) (T : ℕ → Ball) (fee : Ball) : Ball × Grid :=
  let U := rebuild h P T fee 0 0 0
  let X := rebuild h P (fun _ => 0) 0 1 0 0
  let Y := rebuild h P (fun _ => 0) 0 0 1 0
  let Z := rebuild h P (fun _ => 0) 0 0 0 1
  let A := packed h P X
  let B := packed h P Y
  let C := packed h P Z
  let s := vsolve A B C (missing h P T U)
  (vdet A B C,gplus (gplus (gplus U s.x X) s.y Y) s.z Z)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1300000 in
theorem recover_ok {K : Middle.Knots} {h fee : Ball} {P : Marked} {f : ℝ}
    {T : ℕ → Ball} {t : ℕ → ℝ}
    (hh : h.Holds K.h) (hp : P.OK K.P) (ht : All23 T t) (hf : fee.Holds f) :
    (recover h P T fee).1.Holds K.determinant ∧
    (recover h P T fee).2.OK (K.answer t f) := by
  have h0 : All23 (fun _ => 0) (fun _ => 0) := fun _ _ => Holds.zero
  have u := rebuild_ok (K:=K) hh hp ht hf Holds.zero Holds.zero Holds.zero
  have x := rebuild_ok (K:=K) hh hp h0 Holds.zero Holds.one Holds.zero Holds.zero
  have y := rebuild_ok (K:=K) hh hp h0 Holds.zero Holds.zero Holds.one Holds.zero
  have z := rebuild_ok (K:=K) hh hp h0 Holds.zero Holds.zero Holds.zero Holds.one
  have a := packed_ok (K:=K) hh hp x
  have b := packed_ok (K:=K) hh hp y
  have c := packed_ok (K:=K) hh hp z
  have s := ok_vsolve a b c (missing_ok (K:=K) hh hp ht u)
  exact ⟨ok_vdet a b c,ok_gplus (ok_gplus (ok_gplus u s.x x) s.y y) s.z z⟩

end MarkTrace.Safe
end

-- MiddleGood
section
namespace MarkTrace.Safe
open ProfileEval Middle Ball Pivot

def pos2 (a b d : Ball) := a.pos && (d-b^2/a).pos
def pos3 (a b d c e f : Ball) := a.pos &&
  pos2 (d-b^2/a) (e-b*c/a) (f-c^2/a)
def pos4 (a b d c e f g h i j : Ball) := a.pos &&
  pos3 (d-b^2/a) (e-b*c/a) (f-c^2/a) (h-b*g/a) (i-c*g/a) (j-g^2/a)

variable {a b d c e f g h i j : Ball} {A B D C E F G H I J : ℝ}

theorem pos2_ok (ha : a.Holds A) (hb : b.Holds B) (hd : d.Holds D)
    (r : pos2 a b d = true) : (S2.mk A B D).good :=
  let q := Bool.and_eq_true_iff.mp r
  ⟨ha.pos q.1,(hd.sub ((hb.pow 2).div ha)).pos q.2⟩

theorem pos3_ok (ha : a.Holds A) (hb : b.Holds B) (hd : d.Holds D)
    (hc : c.Holds C) (he : e.Holds E) (hf : f.Holds F)
    (r : pos3 a b d c e f = true) : (S3.mk ⟨A,B,D⟩ C E F).good :=
  let q := Bool.and_eq_true_iff.mp r
  ⟨ha.pos q.1,pos2_ok (hd.sub ((hb.pow 2).div ha))
    (he.sub ((hb.mul hc).div ha)) (hf.sub ((hc.pow 2).div ha)) q.2⟩

theorem pos4_ok (ha : a.Holds A) (hb : b.Holds B) (hd : d.Holds D)
    (hc : c.Holds C) (he : e.Holds E) (hf : f.Holds F)
    (hg : g.Holds G) (hh : h.Holds H) (hi : i.Holds I) (hj : j.Holds J)
    (r : pos4 a b d c e f g h i j = true) : (S4.mk ⟨⟨A,B,D⟩,C,E,F⟩ G H I J).good :=
  let q := Bool.and_eq_true_iff.mp r
  ⟨ha.pos q.1,pos3_ok (hd.sub ((hb.pow 2).div ha))
    (he.sub ((hb.mul hc).div ha)) (hf.sub ((hc.pow 2).div ha))
    (hh.sub ((hb.mul hg).div ha)) (hi.sub ((hc.mul hg).div ha))
    (hj.sub ((hg.pow 2).div ha)) q.2⟩

def Grid.good (Z : Grid) (x y : Ball) :=
  let m := Z.z25/2
  x.nn && Z.z3.nn && pos2 y Z.z7 Z.z10 && Z.z15.nn &&
  pos4 m Z.z22 Z.z21 Z.z27 Z.z23 Z.z29 Z.z28 Z.z24 Z.z30 Z.z31 &&
  m.nn && Z.D.nn && pos2 Z.L Z.Q Z.B && Z.W.nn

theorem Grid.OK.good {Z : Grid} {U : Middle.Weights} {x y : Ball} {u v : ℝ}
    (hz : Z.OK U) (hx : x.Holds u) (hy : y.Holds v)
    (r : Z.good x y = true) : (U.mat u v).Good := by
  simp only [Grid.good, Bool.and_eq_true] at r
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨qx,qz⟩,ql⟩,qb⟩,qp⟩,qm⟩,qt⟩,qh⟩,qw⟩ := r
  have half := hz.z25.div (Holds.constNat 2)
  exact ⟨hx.nn qx,hz.z3.nn qz,pos2_ok hy hz.z7 hz.z10 ql,hz.z15.nn qb,
    pos4_ok half hz.z22 hz.z21 hz.z27 hz.z23 hz.z29 hz.z28 hz.z24 hz.z30 hz.z31 qp,
    half.nn qm,hz.D.nn qt,pos2_ok hz.L hz.Q hz.B qh,hz.W.nn qw⟩

end MarkTrace.Safe
end

-- MiddleTwin
section
namespace MarkTrace.Safe
open Ball ProfileEval Middle

structure Card where
  m : ℕ
  w : ℤ
  s : Seed
  mix : Bool
def Card.atN (d : Card) (n : ℕ) : Chart := ⟨n,d.m,d.w,d.s,d.mix⟩

structure Test where
  s : ℕ
  lhs : Card
  rhs : Card

namespace Test

def distance (h a b : Ball) :=
  ((512:Ball)^2*h*(a-b)^2).le (((1-h)*(a+b))^2)

def slope (A B : Chart) :=
  (12 * (A.Z/A.s.lb-B.Z/B.s.lb).magnitude).le
    (A.W/2/A.s.lb+B.W/2/B.s.lb)

def compare (k s : ℕ) (A B : Chart) :=
  (decide (A.m=64*s) && (B.L k).le (A.L k)) ||
  (decide (B.m=64*(s+1)) && (A.L k).le (B.L k))

def fits (k s : ℕ) (A B : Chart) :=
   decide (4 ≤ s) && decide (64*s ≤ A.m) && decide (B.m ≤ 64*(s+1)) &&
   A.stable k && B.stable k && (A.Q k).nn && (-(B.Q k)).nn &&
   distance A.H A.s.cb B.s.cb && slope A B && compare k s A B

def ok (T : Test) (n k : ℕ) := fits k T.s (T.lhs.atN n) (T.rhs.atN n)

lemma close {h a b : Ball} {u x y : ℝ}
    (hh : h.Holds u) (ha : a.Holds x) (hb : b.Holds y)
    (hp : 0 < u) (hn : u < 1) (hx : 0 < x) (hy : 0 < y)
    (v : distance h a b = true) :
    512*Real.sqrt u* |x-y| ≤ (1-u)*(x+y) := by
  have lo := (((Holds.constNat 512).pow 2).mul hh).mul ((ha.sub hb).pow 2)
  have hi := ((Holds.one.sub hh).mul (ha.add hb)).pow 2
  have lhs : 0 ≤ 512*Real.sqrt u* |x-y| := by positivity
  have rhs := mul_pos (sub_pos.mpr hn) (add_pos hx hy)
  apply (sq_le_sq₀ lhs rhs.le).mp
  rw [mul_pow,mul_pow,sq_abs,Real.sq_sqrt hp.le]
  exact lo.le hi v

def lowerTests (A : Chart) (k : ℕ) : Prop :=
  ∀ X, A.Realizes k X → Nonempty (X.P.Sample X.low)
def upperTests (A : Chart) (k : ℕ) : Prop :=
  ∀ X, A.Realizes k X → Nonempty (X.P.Sample X.high)

end Test
end MarkTrace.Safe
end

-- MiddleGrid
section
namespace MarkTrace.Safe

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
def spare : Card := ⟨0,0,⟨0,0,0⟩,false⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
def table : ℕ → ℕ → Test
| 22, 9 => ⟨7,⟨480,9565687082931828404628826695820902400,⟨7224517194726879611144170706684608512,14571169033294880586046933764099014656,18446744073709551616⟩,true⟩,⟨512,9425877502174466242231426927653027840,⟨7189101688869593937818895951033532416,14074702428717619109460423316470759424,18446744073709551616⟩,true⟩⟩
| 22, 10 => ⟨9,⟨608,9154065036086420457186408894069473280,⟨7241407699515685697055627361795440640,11279044474001376682296915662836072448,18446744073709551616⟩,true⟩,⟨640,9106262803162749955179551928312922112,⟨7197492291877946698397653050335428608,10657799696737114893025902402098692096,18446744073709551616⟩,true⟩⟩
| 23, 9 => ⟨7,⟨448,9637721424830407594140675877780848640,⟨7054813901590492381793721884208005120,15280919755993330508137254533520687104,18446744073709551616⟩,true⟩,⟨504,9345669260441607364015200851189563392,⟨7021500154784546062186236726992699392,14566203604427350635465269399485677568,18446744073709551616⟩,true⟩⟩
| 23, 10 => ⟨9,⟨576,9086530899579274743303811645799661568,⟨7231069053889283358827137984968523776,12689001643867225376323523472108027904,18446744073709551616⟩,true⟩,⟨640,8945645918724554799682487847816790016,⟨7152688811736708731287593447449427968,11542387885473719500282362048725123072,18446744073709551616⟩,true⟩⟩
| 24, 9 => ⟨6,⟨416,9768983600160543598867921694525227008,⟨6833874847890419636809235622885588992,15707696000822357179508859494092242944,18446744073709551616⟩,true⟩,⟨448,9551060641527607796516326480069787648,⟨6824402604938420133929343773682171904,15382723250569497095988125720507318272,18446744073709551616⟩,true⟩⟩
| 24, 10 => ⟨9,⟨576,8967227725527526723984214643974340608,⟨7131478916849697388690619783020806144,13307986635963113682044964580362289152,18446744073709551616⟩,true⟩,⟨608,8877266941784797690674652053373976576,⟨7102812698568621637096829860152606720,12813135662453773972351368043096440832,18446744073709551616⟩,true⟩⟩
| 24, 11 => ⟨10,⟨680,8740046001868470675576268563750584320,⟨7133095829955822274011341579985354752,10504014199627020427290869656048369664,18446744073709551616⟩,true⟩,⟨704,8712786346288578684841598257998069760,⟨7105397534768362125245766946202320896,10082730294642320443735177559418077184,18446744073709551616⟩,true⟩⟩
| 25, 10 => ⟨8,⟨512,9118428824357030913500250519619239936,⟨7049054859710263686038006952615739392,14582120906965955784816264182115598336,18446744073709551616⟩,true⟩,⟨576,8861519971899439152692047068625108992,⟨7004436492225602711339147965937745920,13766396074248080878188161745436016640,18446744073709551616⟩,true⟩⟩
| 25, 11 => ⟨10,⟨644,8673563469818689761616564072340258816,⟨7139516530284336876240190295467098112,11912780968137211046475218950064963584,18446744073709551616⟩,true⟩,⟨704,8568979547431332947483115388726673408,⟨7073029813895785544711409821896671232,10913957784819120120420882388237680640,18446744073709551616⟩,true⟩⟩
| 26, 10 => ⟨7,⟨480,9206395764780331945765241151371083776,⟨6887217892626537952994672056782028800,15134312166392081980906976837262901248,18446744073709551616⟩,true⟩,⟨512,9037012651361485304733411360806797312,⟨6871979640130819847994831976597028864,14796357029221673367362471150384840704,18446744073709551616⟩,true⟩⟩
| 26, 11 => ⟨10,⟨640,8573262966617831915123566720260767744,⟨7072147418448175887698295662326054912,12616195839087409039687747701502377984,18446744073709551616⟩,true⟩,⟨672,8500522822328841538389095084445401088,⟨7043514418764523281884434498905440256,12145721908758022612329419975224721408,18446744073709551616⟩,true⟩⟩
| 26, 12 => ⟨11,⟨752,8380689891046192612881012201864822784,⟨7043617243349409957560058030013284352,9843173276505333327935388534806937600,18446744073709551616⟩,true⟩,⟨768,8366647954529300141620202313774792704,⟨7027866634125767613620919717559533568,9587451016080484914109246641683824640,18446744073709551616⟩,true⟩⟩
| 27, 10 => ⟨7,⟨448,9339794625972470067428335143398408192,⟨6690223066222614713162478027228053504,15487135508199025755986347435657003008,18446744073709551616⟩,true⟩,⟨480,9138047412203547361433087393547681792,⟨6684625074077924440834008114115117056,15206278321760447711829164086693724160,18446744073709551616⟩,true⟩⟩
| 27, 11 => ⟨9,⟨576,8682480910654381127520717580051415040,⟨7023705752996824980917127381266726912,13910807143266366584462539850996776960,18446744073709551616⟩,true⟩,⟨640,8475725515274989437712944743556579328,⟨6975829981081913757479803195463041024,13116708996810493375094949155686055936,18446744073709551616⟩,true⟩⟩
| 27, 12 => ⟨11,⟨712,8315616792900381932869985943464968192,⟨7059867325844097595518409435378614272,11233625143362499493340649155733749760,18446744073709551616⟩,true⟩,⟨768,8236924625580226726954051796658552832,⟨7003948863459858172843273443520544768,10366380149752130346650328785611653120,18446744073709551616⟩,true⟩⟩
| 28, 10 => ⟨6,⟨400,9652256151368638458370875203025633280,⟨6467851022915249081686097245857906688,15791607271535274689045044076811911168,18446744073709551616⟩,true⟩,⟨448,9281962524249629298669486003781107712,⟨6469919685826827842225608332419268608,15448723922479481976853808488665579520,18446744073709551616⟩,true⟩⟩
| 28, 11 => ⟨8,⟨544,8741213130938488692086518044728229888,⟨6904256046034141239719192591702425600,14539847496069153095976114593929887744,18446744073709551616⟩,true⟩,⟨576,8605981790303635728210147164016345088,⟨6885919893275280613139246334557028352,14201765617294051639982990576024813568,18446744073709551616⟩,true⟩⟩
| 28, 12 => ⟨11,⟨704,8229580063597588068705453120094732288,⟨7015231547897965840593291492013899776,11995318557518612001047138683750187008,18446744073709551616⟩,true⟩,⟨736,8169727777891756244475193568620707840,⟨6987651782923715362779046738650988544,11550050136896717363985715566773010432,18446744073709551616⟩,true⟩⟩
| 28, 13 => ⟨12,⟨816,8070649072995017775587123905536458752,⟨6975621985396975169936130980158898176,9388139654080255352224768890001948672,18446744073709551616⟩,true⟩,⟨832,8059000307135974902916056891332231168,⟨6961795436076747767294488483651911680,9155669372838981328002502961024466944,18446744073709551616⟩,true⟩⟩
| 29, 11 => ⟨8,⟨512,8836165070227125181365630539587911680,⟨6753205313606992213409107854256766976,14990991160335263124457300435643924480,18446744073709551616⟩,true⟩,⟨544,8676250209521355789207888167081869312,⟨6742679902565317094501723967735201792,14700153560651903901198312329923526656,18446744073709551616⟩,true⟩⟩
| 29, 12 => ⟨10,⟨640,8308864197797790607233579424818397184,⟨6989392228540836236219794592496615424,13283279485796041747368139204826497024,18446744073709551616⟩,true⟩,⟨704,8139277698860340463864810619975761920,⟨6941122894540576473983850857952706560,12518607454915670534774459296747880448,18446744073709551616⟩,true⟩⟩
| 29, 13 => ⟨12,⟨776,8006739462538133473113699897829228544,⟨6994497083382394207296842727484817408,10690909507048783454258033020802957312,18446744073709551616⟩,true⟩,⟨832,7941212066260464406589956954762772480,⟨6943794437791529280749144185445023744,9885181213138343975392766586429374464,18446744073709551616⟩,true⟩⟩
| 30, 11 => ⟨7,⟨448,9180517264922512023613035415976542208,⟨6584940414515463120495375131955167232,15542296725558488034773766513725800448,18446744073709551616⟩,true⟩,⟨512,8780591153704362985075106889183789056,⟨6573717668245451907757790797043335168,15046570178934835852574040798300995584,18446744073709551616⟩,true⟩⟩
| 30, 12 => ⟨9,⟨608,8347210323967178238242778725136465920,⟨6900647609557998783104770977696841728,13957895884555656947544604311533125632,18446744073709551616⟩,true⟩,⟨640,8236924625580226726954051796658552832,⟨6880897782853152741278062229646737408,13626289823872678546748589129607413760,18446744073709551616⟩,true⟩⟩
| 30, 13 => ⟨12,⟨768,7925984416455668852029659866632028160,⟨6962317847996625473480661317646811136,11438138191898697031349346116862738432,18446744073709551616⟩,true⟩,⟨800,7876006372339580333166778178091352064,⟨6936239112753571514184643962074038272,11017391625586828319255398270323654656,18446744073709551616⟩,true⟩⟩
| 30, 14 => ⟨13,⟨880,7792953017493313776363454162135941120,⟨6917086764394339471616748024682774528,8987731553318169195618179340017074176,18446744073709551616⟩,true⟩,⟨896,7783162188310391722856945952921485312,⟨6904872655355135525354387181035061248,8775271348602251302909356278045212672,18446744073709551616⟩,true⟩⟩
| 31, 11 => ⟨6,⟨416,9383407750465673201423117325267107840,⟨6381713685605456681130649910025125888,15683662315396286258484488788940685312,18446744073709551616⟩,true⟩,⟨448,9135780750278015810174286866457559040,⟨6380308544561135941078699818910482432,15475638578399811331891898213203968000,18446744073709551616⟩,true⟩⟩
| 31, 12 => ⟨9,⟨576,8415263401196750730876511949646987264,⟨6784086048674192812144641867916509184,14473630815639402963356113789261971456,18446744073709551616⟩,true⟩,⟨608,8285510588315494190538403293786275840,⟨6770595646772753767801249891425976320,14181936148171187768193300893873995776,18446744073709551616⟩,true⟩⟩
| 31, 13 => ⟨11,⟨704,7983419837411117559278313519106228224,⟨6951697547449374553219647920989536256,12703926828043563693107107900222865408,18446744073709551616⟩,true⟩,⟨768,7842109204866899154674249779415875584,⟨6904566838466631915113609929305358336,11971604623383162963512880328400175104,18446744073709551616⟩,true⟩⟩
| 31, 14 => ⟨13,⟨848,7721349154499639708160699704111267840,⟨6930126296478219616636836384908247040,10106944380428760717807823449520865280,18446744073709551616⟩,true⟩,⟨896,7675591101996464655555703535487156224,⟨6891120383956811412231924961255620608,9458924174502694133865687209172008960,18446744073709551616⟩,true⟩⟩
| 32, 12 => ⟨8,⟨512,8682480910654381127520717580051415040,⟨6655145568023565025220473658632306688,15110679203960340464605922859843321856,18446744073709551616⟩,true⟩,⟨576,8361982970640271268500956968982151168,⟨6636884746254104700674302998013280256,14599805525507219272367052654542585856,18446744073709551616⟩,true⟩⟩
| 32, 13 => ⟨10,⟨672,8007198078081800178141628945987010560,⟨6885477941788739934335832194566586368,13403640864614752063352009604108124160,18446744073709551616⟩,true⟩,⟨704,7915684237423804214404585243445035008,⟨6865334626347660928264613747761348608,13081794495748624557990477675152539648,18446744073709551616⟩,true⟩⟩
| 32, 14 => ⟨13,⟨832,7655013745512540153043172940991954944,⟨6913842785074052906342685939771375616,10936957073971624248025012885014970368,18446744073709551616⟩,true⟩,⟨896,7578690665349107657224615718069207040,⟨6866391307748956967051877290560454656,10115743968322996391852470699577835520,18446744073709551616⟩,true⟩⟩
| 32, 15 => ⟨14,⟨944,7542301543330866418984537355311906816,⟨6866209487767006050949239179411718144,8632193607640209426937770417282088960,18446744073709551616⟩,true⟩,⟨960,7533978235799990611300395327546195968,⟨6855353601473527964093096014580285440,8437074059569453949352767743242272768,18446744073709551616⟩,true⟩⟩
| 33, 12 => ⟨7,⟨480,8834372562840748569526838948567973888,⟨6489958542036443680051149211323858944,15347448413690160641579169203787661312,18446744073709551616⟩,true⟩,⟨512,8638959429019154392569964200200241152,⟨6485005488909731249316836899792355328,15124790866858585056165631985253875712,18446744073709551616⟩,true⟩⟩
| 33, 13 => ⟨10,⟨640,8055871205753357066730152487110574080,⟨6794985062176757948066675251392544768,13961116671293842038009084622749564928,18446744073709551616⟩,true⟩,⟨704,7853599480926503993245422000279650304,⟨6767038818907479028396176561905074176,13381185067656895985333142282613817344,18446744073709551616⟩,true⟩⟩
| 33, 14 => ⟨12,⟨768,7696196752769026190221577435387789312,⟨6913556373240247623776692333252182016,12171866917431579845567934462148214784,18446744073709551616⟩,true⟩,⟨832,7576868645689323594092577465697304576,⟨6868347764040178088405674673668358144,11472319712293569201260561997045432320,18446744073709551616⟩,true⟩⟩
| 33, 15 => ⟨14,⟨912,7474262803554603327037824718440759296,⟨6880198998404510652625289926900973568,9683775625582767833763053657170903040,18446744073709551616⟩,true⟩,⟨960,7435232443811715585196314580729462784,⟨6844718192142305075500868000397918208,9078555351229020421184282067822706688,18446744073709551616⟩,true⟩⟩
| 34, 12 => ⟨7,⟨448,9020446161442740696709863897873514496,⟨6309690220112679514250240428863389696,15489574854453662554061900961590280192,18446744073709551616⟩,true⟩,⟨496,8694476054634192115651117194747576320,⟨6312277851777876885440049964187123712,15201584826652246198163950386412519424,18446744073709551616⟩,true⟩⟩
| 34, 13 => ⟨9,⟨576,8267375467417041361573560471003332608,⟨6696248909736729929256188021487697920,14652700937847875406011762303796510720,18446744073709551616⟩,true⟩,⟨640,8004851875537490024506670035551387648,⟨6673400289578650117428832108426559488,14140290171025817134261874956605325312,18446744073709551616⟩,true⟩⟩
| 34, 14 => ⟨11,⟨704,7796481635748617826459481732454285312,⟨6886330749712197276741166486698065920,13188611592448846481289499881651568640,18446744073709551616⟩,true⟩,⟨768,7632326795777411112249522177615855616,⟨6844138942550744073186575518995054592,12572480268402227821539156702493933568,18446744073709551616⟩,true⟩⟩
| 34, 15 => ⟨14,⟨896,7411052762074614708770638881294909440,⟨6869727338798257328778825288032190464,10484599998846944814209377519269838848,18446744073709551616⟩,true⟩,⟨960,7345755870206304110183766406801129472,⟨6825265101658622243586141744305012736,9707854151280723516836262819053699072,18446744073709551616⟩,true⟩⟩
| 34, 16 => ⟨15,⟨992,7323306443732179819241669553161240576,⟨6831784228433978813924284808856338432,8489115001920239250120792104509636608,18446744073709551616⟩,false⟩,⟨1024,7307396569532366160581325033029238784,⟨6811902062020693888208604239902015488,8133992301221272647426853008169762816,18446744073709551616⟩,true⟩⟩
| 35, 12 => ⟨6,⟨416,9244307348623411759245648521181790208,⟨6117762415391019826516779007249219584,15549319438943461076283947261508976640,18446744073709551616⟩,true⟩,⟨448,8987221569135042793887777261208207360,⟨6123576882142770578988694409891020800,15387321101021644760285143587578970112,18446744073709551616⟩,true⟩⟩
| 35, 13 => ⟨8,⟨544,8383417303487540884241915569240014848,⟨6561659723831354951069927091537444864,14957755707806500493845045146862747648,18446744073709551616⟩,true⟩,⟨576,8225182745590021857406836797173923840,⟨6553965543869083793969500452760322048,14729362593812193957180656159215845376,18446744073709551616⟩,true⟩⟩
| 35, 14 => ⟨11,⟨704,7743753518945154813917788608326008832,⟨6793468976192687066179942405784993792,13466574849359505058842988410585481216,18446744073709551616⟩,true⟩,⟨768,7573540348298031869931533839139602432,⟨6763472037344576953169868838827720704,12899957949969355788071783606654074880,18446744073709551616⟩,true⟩⟩
| 35, 15 => ⟨13,⟨832,7439957727062006829720764177310547968,⟨6876483759075988419193919272673869824,11684013820078533222416695600615522304,18446744073709551616⟩,true⟩,⟨896,7338035683238675410983974904119951360,⟨6833557594365944291529365833237135360,11016398531209970625139557513226616832,18446744073709551616⟩,true⟩⟩
| 35, 16 => ⟨15,⟨976,7249950021031574879226929787248312320,⟨6835939501825433794433528538448527360,9303612707472293879491577285913346048,18446744073709551616⟩,true⟩,⟨1024,7216335111091601244300943721410592768,⟨6803595450709018805701164928132448256,8736860508529724183645718872330338304,18446744073709551616⟩,true⟩⟩
| 36, 13 => ⟨8,⟨512,8526026998517746114377692682559422464,⟨6412253653864452232037224510862131200,15175440674810911830469854054058033152,18446744073709551616⟩,true⟩,⟨544,8346317526454173123215471963623391232,⟨6409546766001404385363561678502887424,14972600717709131138260193191145766912,18446744073709551616⟩,true⟩⟩
| 36, 14 => ⟨10,⟨640,7913781199954921767806369280261357568,⟨6717942021635048141635652051005341696,14191728100282158904437779829683650560,18446744073709551616⟩,true⟩,⟨704,7694924548982705317140758104140414976,⟨6692329672668298286356747063792762880,13685510389643409553639714716999745536,18446744073709551616⟩,true⟩⟩
| 36, 15 => ⟨13,⟨832,7379639020319764492323958769590468608,⟨6820205803575747953523940447636946944,12098755577335083083568790482779635712,18446744073709551616⟩,true⟩,⟨896,7271020255005034296298572763803680768,⟨6785588774259847453290160881905172480,11473804891548519737067757548592955392,18446744073709551616⟩,true⟩⟩
| 36, 16 => ⟨15,⟨960,7189777255308034235110221808966565888,⟨6829674988671460224234865418806755328,10074725080810143638375856961681883136,18446744073709551616⟩,true⟩,⟨1024,7133385974810101966826693879968825344,⟨6788153709426377748382436984937775104,9339166067056661359945345292803506176,18446744073709551616⟩,true⟩⟩
| 36, 17 => ⟨16,⟨1056,7113960262098398900321632744393146368,⟨6791309641448715458968520836853530624,8189448409788649187731283599232598016,18446744073709551616⟩,false⟩,⟨1088,7100181515361148143715238640516857856,⟨6773480138452315441850976766944870400,7860471288474086039176674630168477696,18446744073709551616⟩,true⟩⟩
| 37, 13 => ⟨7,⟨456,8866943334452631538852912520073576448,⟨6251602964363377159190256952742510592,15451260356529989741643084955457159168,18446744073709551616⟩,true⟩,⟨512,8493297407464407300041048934620069888,⟨6252762023661627457980328028525297664,15138640767901928462382934311219232768,18446744073709551616⟩,true⟩⟩
| 37, 14 => ⟨9,⟨576,8149295275204090661580826900403585024,⟨6620066593577247563193737605067833344,14775383322398540314559137513753018368,18446744073709551616⟩,true⟩,⟨640,7872967203261601379403670812014673920,⟨6598235225792374246546925478358286336,14316890969970206947216447290424164352,18446744073709551616⟩,true⟩⟩
| 37, 15 => ⟨12,⟨768,7468952491833745840934339371320999936,⟨6784305076318902528619535147825364992,12996157717644049896977993218163474432,18446744073709551616⟩,true⟩,⟨832,7323910481145716332339872798406082560,⟨6753490218650243115367199606082371584,12445627896767708086135333852341600256,18446744073709551616⟩,true⟩⟩
| 37, 16 => ⟨14,⟨896,7209288219959711425056827779955294208,⟨6841221623635474722851076810135830528,11236515514165880841689828134173540352,18446744073709551616⟩,true⟩,⟨960,7121366781816122003496653764503273472,⟨6800699111615483410693631788441403392,10599373535855283649119814386488180736,18446744073709551616⟩,true⟩⟩
| 37, 17 => ⟨16,⟨1040,7045058296861085197307408273918394368,⟨6796503279399433144547083767699734528,8960143600124101952292785812595015680,18446744073709551616⟩,true⟩,⟨1088,7015859219020872413729029925409652736,⟨6766941268874784261025263997339828224,8428042472885311016235491150954233856,18446744073709551616⟩,true⟩⟩
| 38, 13 => ⟨7,⟨448,8899823496971949607649904552803565568,⟨6079368612477619205350727854210416640,15391282250664469812890354363551186944,18446744073709551616⟩,true⟩,⟨480,8668235649360752356743692837931974656,⟨6085881951839823618018175247001321472,15236875095103591596232851182606876672,18446744073709551616⟩,true⟩⟩
| 38, 14 => ⟨9,⟨576,8115046392637063127564763914857086976,⟨6483672247235943249219991757467418624,14818999779259296751012603130250526720,18446744073709551616⟩,true⟩,⟨608,7967590919739673080265788317920919552,⟨6478344706842638327964744517666471936,14611833129053937281371754458836369408,18446744073709551616⟩,true⟩⟩
| 38, 15 => ⟨11,⟨704,7607343662311582321342622188083085312,⟨6726701184892157364118583718371655680,13740550813345216573626107302506397696,18446744073709551616⟩,true⟩,⟨768,7422222403321810211216914438028263424,⟨6699601879056862174635978306894168064,13244850063054910464153983054484865024,18446744073709551616⟩,true⟩⟩
| 38, 16 => ⟨14,⟨896,7152232469939710311266292563986874368,⟨6795252206643443320239213200495607808,11659202562385084181635125971129466880,18446744073709551616⟩,true⟩,⟨960,7058326000611653581032671151724167168,⟨6761288112671672574737870870844276736,11057558759903554409040900172749471744,18446744073709551616⟩,true⟩⟩
| 38, 17 => ⟨16,⟨1024,6987791351497064192137367924443709440,⟨6793313239872832238529524643590569984,9701857507361342037065696745925640192,18446744073709551616⟩,true⟩,⟨1088,6938684690007932902373189048000839680,⟨6754593225120892280191314677842575360,9004315238557433873748702619846574080,18446744073709551616⟩,true⟩⟩
| 38, 18 => ⟨17,⟨1120,6921740379758406001603850883911647232,⟨6755345229795334886886857375014191104,7917975823881160789778269107761709056,18446744073709551616⟩,false⟩,⟨1152,6909713019881691382978031407343861760,⟨6739270884550468110562812430993326080,7612092991415528353949216797504831488,18446744073709551616⟩,true⟩⟩
| 39, 14 => ⟨8,⟨512,8433851025716627385739082384514482176,⟨6351437008452483655579181592262737920,15209136968839443846493837129313943552,18446744073709551616⟩,true⟩,⟨576,8082949840787955420216114405154226176,⟨6346481125323911400207283855745351680,14834926610794820132358709771268784128,18446744073709551616⟩,true⟩⟩
| 39, 15 => ⟨10,⟨640,7799248658496532547539212551269122048,⟨6649074198782433689141548237272907776,14356346462295743077164174179150331904,18446744073709551616⟩,true⟩,⟨704,7567917823136775014096058447655075840,⟨6625387904843047037447791743088984064,13903371876003261483333946470601588736,18446744073709551616⟩,true⟩⟩
| 39, 16 => ⟨13,⟨832,7224260797292686878213212239854305280,⟨6770529073306513340635125159611596800,12552225815316583719038926436631052288,18446744073709551616⟩,true⟩,⟨896,7099336205337870308129681486066483200,⟨6739684168554941905621011014675857408,12019041025440070714753749798067634176,18446744073709551616⟩,true⟩⟩
| 39, 17 => ⟨15,⟨960,7000039899637753165305450229382774784,⟨6808087216157989398171085767893319680,10825424030259180889672964467406667776,18446744073709551616⟩,true⟩,⟨1024,6923534434218808553370546545042128896,⟨6769955839701339038026768411124563968,10217032955148098083000424449963982848,18446744073709551616⟩,true⟩⟩
| 39, 18 => ⟨17,⟨1104,6856896363427867154204539824050798592,⟨6761188134895472618376164587962630144,8648201295565455881895547472023912448,18446744073709551616⟩,true⟩,⟨1152,6831339448699126189550762332451241984,⟨6734092468605368070124271509704802304,8147400569765011080986861848376639488,18446744073709551616⟩,true⟩⟩
| 40, 14 => ⟨7,⟨480,8615433722631080818837477205167046656,⟨6201445844170657695478262746809630720,15329208700554176945018465074794201088,18446744073709551616⟩,true⟩,⟨512,8406775992682056303735201228574949376,⟨6201587041387714011817027379274973184,15161634171261244451081522839967236096,18446744073709551616⟩,true⟩⟩
| 40, 15 => ⟨10,⟨640,7765847011826989700966651543106355200,⟨6532638691592359478143773464252645376,14443914989821038579117286439713243136,18446744073709551616⟩,true⟩,⟨672,7642646994714151675599166195042877440,⟨6525434328980209312650882060814123008,14236392528429827284758605697451556864,18446744073709551616⟩,true⟩⟩
| 40, 16 => ⟨12,⟨768,7338035683238675410983974904119951360,⟨6726855664121620305602070971424964608,13305928614775761412222070918874136576,18446744073709551616⟩,true⟩,⟨832,7179528102192567349031231004350611456,⟨6699139987847886452951968244295532544,12823062504766029022513961845938716672,18446744073709551616⟩,true⟩⟩
| 40, 17 => ⟨15,⟨960,6945984728523504902016574064041132032,⟨6770293092699987822346956365782581248,11251591508426171988516008401410457600,18446744073709551616⟩,true⟩,⟨1024,6864103854650188939128376497260199936,⟨6737353317470921523066683447406755840,10672772765648668261281109645140688896,18446744073709551616⟩,true⟩⟩
| 40, 18 => ⟨17,⟨1088,6802382977848002242327059887491645440,⟨6760260216065075366651056551035404288,9361319205392356842381681983079055360,18446744073709551616⟩,true⟩,⟨1152,6759302221647014168360285982334910464,⟨6724160536210398146535546166284648448,8698824589758040236423439487441305600,18446744073709551616⟩,true⟩⟩
| 40, 19 => ⟨18,⟨1184,6744416214729978204965450231285022720,⟨6723186329774261165535852410794147840,7670665865563506753832322560004456448,18446744073709551616⟩,false⟩,⟨1216,6733843365754279344201373168894476288,⟨6708623319689589463760873341698703360,7385297727584915015064033298506317824,18446744073709551616⟩,true⟩⟩
| 41, 14 => ⟨7,⟨448,8827198893316006834712625557295595520,⟨6043436785731980434989785473385234432,15393498414229372559729777904709533696,18446744073709551616⟩,true⟩,⟨496,8483297834371154126532007866786643968,⟨6050338777092401502253196523427856384,15172264705166368965781550795170250752,18446744073709551616⟩,true⟩⟩
| 41, 15 => ⟨9,⟨576,8024447625484607911467772398658387968,⟨6423340298205997063284432640646578176,14882919047086344077565966811765145600,18446744073709551616⟩,true⟩,⟨640,7734469723865996758000869164720324608,⟨6414144482596141682233970786438217728,14502364912458043108760827194689716224,18446744073709551616⟩,true⟩⟩
| 41, 16 => ⟨11,⟨704,7496428804703048841313477804186140672,⟨6665340957579655547010253235016433664,13941973894586363540265727686388744192,18446744073709551616⟩,true⟩,⟨768,7299981654817509843437742764358369280,⟨6640619237091725890094866313414443008,13498000153515467845967109905667063808,18446744073709551616⟩,true⟩⟩
| 41, 17 => ⟨14,⟨896,7004312124569879477603993322768039936,⟨6754091759646050735845970001912659968,12135082933519328529767319978278649856,18446744073709551616⟩,true⟩,⟨960,6895711560671923521371401908811464704,⟨6723714245799537995830532344656166912,11619609153039769497590816095724371968,18446744073709551616⟩,true⟩⟩
| 41, 18 => ⟨16,⟨1024,6808969597507746605452196426184392704,⟨6777164977991766209736680648480915456,10446995727974817778752673938893963264,18446744073709551616⟩,true⟩,⟨1088,6741884517175170305038854704114696192,⟨6741339585452397351366438157530693632,9865559592891428902597001194609049600,18446744073709551616⟩,true⟩⟩
| 41, 19 => ⟨18,⟨1168,6683273833235095726085761238998974464,⟨6729411223028755521725041977558302720,8363528858126587944078646866163531776,18446744073709551616⟩,true⟩,⟨1216,6660751784500177668509163822530953216,⟨6704504589360263465268922999430447104,7891088764745504666636203808893435904,18446744073709551616⟩,true⟩⟩
| 42, 14 => ⟨6,⟨416,9073466762603961982170006396430450688,⟨5879076219725897645144508563147718656,15406647009704458755626204541180968960,18446744073709551616⟩,true⟩,⟨448,8805642819886410493180769884943941632,⟨5886106198223488815316223772688646144,15279385388988281806555895093316812800,18446744073709551616⟩,true⟩⟩
| 42, 15 => ⟨8,⟨512,8357178061336656821951785669993955328,⟨6299802367301911882926884199063355392,15231953778601850493264011515872149504,18446744073709551616⟩,true⟩,⟨576,7997714244269244084317574362954727424,⟨6293107843415252847997434408403468288,14882243114865597034499339875151511552,18446744073709551616⟩,true⟩⟩
| 42, 16 => ⟨10,⟨672,7578690665349107657224615718069207040,⟨6575493881171576069291236538770784256,14270244518291080230399031141831016448,18446744073709551616⟩,true⟩,⟨704,7463919005608189516631901992810184704,⟨6565420519277181617842621450209460224,14064493193300595551440766231841341440,18446744073709551616⟩,true⟩⟩
| 42, 17 => ⟨13,⟨832,7098611894138175025608644682215063552,⟨6721318159126464972216007778468102144,12891144057551861602244572838621085696,18446744073709551616⟩,true⟩,⟨896,6961471893187221974002114502835830784,⟨6693570311579374801448962863686221824,12422231801018364586419563223198990336,18446744073709551616⟩,true⟩⟩
| 42, 18 => ⟨16,⟨1024,6757677194042896268231701868694208512,⟨6745918715504520118474884398649966592,10873406920131314542613357312685899776,18446744073709551616⟩,true⟩,⟨1088,6685742449069325457561428535887790080,⟨6714208012919516119096177755082981376,10316595285128125458785104007033520128,18446744073709551616⟩,true⟩⟩
| 42, 19 => ⟨18,⟨1152,6631354332180469200071538753310556160,⟨6730154647024758213714225851030044672,9049127062428429680959062744852594688,18446744073709551616⟩,true⟩,⟨1216,6593308382328153456043886621690429440,⟨6696480621311989990750063314237128704,8418945903343123272631521309081206784,18446744073709551616⟩,true⟩⟩
| 42, 20 => ⟨19,⟨1248,6580146196472017485925469437739139072,⟨6694265887747827656093548682638524416,7444233256418195246622182566539558912,18446744073709551616⟩,false⟩,⟨1280,6570792750099970781454728596081868800,⟨6681012813411601439089344670083317760,7177183730996271337689667604544749568,18446744073709551616⟩,true⟩⟩
| 43, 15 => ⟨8,⟨512,8334406416664865346253087795172081664,⟨6158701693138793126580480218606075904,15177804972531008058377314372866277376,18446744073709551616⟩,true⟩,⟨544,8143942144573062855096996733309157376,⟨6160114429841261194336133314569568256,15020310285249039415114131838200709120,18446744073709551616⟩,true⟩⟩
| 43, 16 => ⟨10,⟨640,7677091559659511920212904264828190720,⟨6475008367690225819338613616480878592,14537906757825989892605884582426836992,18446744073709551616⟩,true⟩,⟨704,7433311939467703379003415875714809856,⟨6462641992954566659848546495267602432,14157299628066696144161133107779469312,18446744073709551616⟩,true⟩⟩
| 43, 17 => ⟨12,⟨768,7230731251610169960164793950612226048,⟨6672675188887184527640848807925645312,13538982023321666178911943169866203136,18446744073709551616⟩,true⟩,⟨832,7061897124543955825708046045201563648,⟨6647519077507825823464449418417143808,13105907129559979711720388926839455744,18446744073709551616⟩,true⟩⟩
| 43, 18 => ⟨15,⟨960,6805014343268963361488349031083016192,⟨6736254428269500674289448054899605504,11743939984105641883795523470446559232,18446744073709551616⟩,true⟩,⟨1024,6709834629986070812126550520911364096,⟨6706651245579487259835011397853380608,11246019123446970075961849128595488768,18446744073709551616⟩,true⟩⟩
| 43, 19 => ⟨17,⟨1088,6633497280800691562505890643895648256,⟨6748413954814415650661566273791459328,10097811229099156950293010887863173120,18446744073709551616⟩,true⟩,⟨1152,6574268440768896632768145171465371648,⟨6714772421397875005879028573672570880,9541562155360354707383306510216986624,18446744073709551616⟩,true⟩⟩
| 43, 20 => ⟨19,⟨1232,6522386286802576690589423253420244992,⟨6700687929453347034822560116876771328,8102594858744137519184916009585737728,18446744073709551616⟩,true⟩,⟨1280,6502416355057766339679997295572549632,⟨6677728268869643052476742905018449920,7655932813244005762230531996675735552,18446744073709551616⟩,true⟩⟩
| 44, 15 => ⟨7,⟨456,8703368095877530619024096212675461120,⟨6013701696229509510318481453738885120,15358932620501086884194375918581448704,18446744073709551616⟩,true⟩,⟨512,8312842586437440801656795021187219456,⟨6019995446296806042826932904970420224,15111393850325056994215780657601183744,18446744073709551616⟩,true⟩⟩
| 44, 16 => ⟨9,⟨576,7948597827362677060680566875120205824,⟨6371005343494037304821371982109999104,14929595548184278264981867261715283968,18446744073709551616⟩,true⟩,⟨640,7650791065916325362947515966587666432,⟨6361372680359106558251631580849111040,14575520500038229777001533087609257984,18446744073709551616⟩,true⟩⟩
| 44, 17 => ⟨11,⟨704,7404444599581707569400015618308046848,⟨6609243729324111347210495983850881024,14093927663135221668158619505368498176,18446744073709551616⟩,true⟩,⟨768,7199132857515961993808303500122128384,⟨6586497677369190540985828236486246400,13689346388123205296865990762796417024,18446744073709551616⟩,true⟩⟩
| 44, 18 => ⟨14,⟨896,6883687642961874152000191862587523072,⟨6712063611949616281703291154895732736,12497464219020993490472136013930037248,18446744073709551616⟩,true⟩,⟨960,6763962203049660470155522131334529024,⟨6684669515927963725524076309768044544,12042903118850670306702823938630615040,18446744073709551616⟩,true⟩⟩
| 44, 19 => ⟨17,⟨1088,6584752529690315469391744623878078464,⟨6722459605158457336248722498774892544,10522117287724453415633224388837376000,18446744073709551616⟩,true⟩,⟨1152,6521130240256865658628163349138898944,⟨6692077174756974206470798337252524032,9986325257272059666451314257208279040,18446744073709551616⟩,true⟩⟩
| 44, 20 => ⟨19,⟨1216,6472901462439385777979877656312676352,⟨6702667830869387402007035255820648448,8761889526031683928019558365459906560,18446744073709551616⟩,true⟩,⟨1280,6439100179383199522388411718716882944,⟨6671225864612405456808110090417602560,8161527262147398703476103080080048128,18446744073709551616⟩,true⟩⟩
| 44, 21 => ⟨20,⟨1312,6427394235082213858620315848220344320,⟨6668122909254029782140774495645859840,7235973321761714139081619906834202624,18446744073709551616⟩,false⟩,⟨1344,6419071825486379906373366375440711680,⟨6656012150035318209312200149899935744,6985360456590496910090230980803559424,18446744073709551616⟩,true⟩⟩
| 45, 15 => ⟨7,⟨448,8747519129772769718081597663625609216,⟨5866087534305007112099709302912057344,15283727751798714236184875048598765568,18446744073709551616⟩,true⟩,⟨480,8507059173023461586584365185686831104,⟨5873846192570108830336946151763214336,15159403645943760519964078911011160064,18446744073709551616⟩,true⟩⟩
| 45, 16 => ⟨8,⟨544,8099716608734616834866255870625316864,⟨6250079846639057219007220939214553088,15081257016888122163429186629120557056,18446744073709551616⟩,true⟩,⟨576,7925984416455668852029659866632028160,⟨6247338935474569436783585091230105600,14917353041244454080022800572709076992,18446744073709551616⟩,true⟩⟩
| 45, 17 => ⟨11,⟨704,7377172151114846966996266962443567104,⟨6511606829576357417422723385131008000,14186780492734618120941348931451748352,18446744073709551616⟩,true⟩,⟨768,7169322655523849704464017627377827840,⟨6496976003635056689510743185880514560,13809958003063033529971308617355231232,18446744073709551616⟩,true⟩⟩
| 45, 18 => ⟨13,⟨832,6994860439143422959802406696757755904,⟨6673754752107439353702612253081075712,13151007422253564462037361942587244544,18446744073709551616⟩,true⟩,⟨896,6848269683954010701219303619980951552,⟨6648590229036688501033188953625198592,12729769244172258084620899753121546240,18446744073709551616⟩,true⟩⟩
| 45, 19 => ⟨16,⟨1024,6623182604699003239640660556617089024,⟨6717834183531160231788483168029376512,11377457489255528734732975313902370816,18446744073709551616⟩,true⟩,⟨1088,6539164201830542390091740189267329024,⟨6689186768828243543365321896893612032,10896628817415501415619256672124403712,18446744073709551616⟩,true⟩⟩
| 45, 20 => ⟨18,⟨1152,6471539176522491417472209619121078272,⟨6721728603871663790925250582364028928,9774807776655888133089698656257310720,18446744073709551616⟩,true⟩,⟨1216,6418924163872993306509105741577584640,⟨6690132670687919863454280637701160960,9242058205123275720463877506561212416,18446744073709551616⟩,true⟩⟩
| 45, 21 => ⟨20,⟨1296,6372731249354533070634682335446958080,⟨6674613878524008161544802429332094976,7862449253710146274003189313088520192,18446744073709551616⟩,true⟩,⟨1344,6354925315561392999247246806256451584,⟨6653390424449383196741946068325892096,7439291216935651435711026020084613120,18446744073709551616⟩,true⟩⟩
| 46, 15 => ⟨6,⟨408,9075564465495337879894241681480876032,⟨5710264813173038970673639198247878656,15300798252259586506678257652426866688,18446744073709551616⟩,true⟩,⟨448,8730056504655041141844462532156194816,⟨5722677252758018882784967263885721600,15167262765327615760412281194164518912,18446744073709551616⟩,true⟩⟩
| 46, 16 => ⟨8,⟨512,8272972607984867511963318665917497344,⟨6122212131438003164716154503376666624,15189366654268817359786269552695836672,18446744073709551616⟩,true⟩,⟨576,7904533810367946778824042700580323328,⟨6124671534389992921905861880860114944,14890683906737272632191982391997235200,18446744073709551616⟩,true⟩⟩
| 46, 17 => ⟨10,⟨640,7602337183544693365207103943221444608,⟨6424049160248106701124633032759705600,14609072535286796909727490252308742144,18446744073709551616⟩,true⟩,⟨704,7351365459317215704791784165704990720,⟨6412061905598680664451361338617233408,14255790893309119915228684013730267136,18446744073709551616⟩,true⟩⟩
| 46, 18 => ⟨12,⟨768,7141152320033321406959333254233063424,⟨6622095734618132606729879807466668032,13718460159948051307803707332838293504,18446744073709551616⟩,true⟩,⟨832,6964175902569903043979500129072709632,⟨6599078944076599537890995712213123072,13323572918904705921997225586740690944,18446744073709551616⟩,true⟩⟩
| 46, 19 => ⟨15,⟨960,6689164892318337958866806711118725120,⟨6700440747396050572218794346354311168,12124992665637180790355995101587570688,18446744073709551616⟩,true⟩,⟨1024,6583817129084745132616242173730357248,⟨6673649888411913606405245618972786688,11684745151735301092075031217848713216,18446744073709551616⟩,true⟩⟩
| 46, 20 => ⟨18,⟨1152,6425147616553605062760450585008275456,⟨6700086463966847141030364261767970816,10195308244959730163206585115211726848,18446744073709551616⟩,true⟩,⟨1216,6368537282957951415351679555754524672,⟨6671064751737753998478258620782870528,9679477893871329848356219876389421056,18446744073709551616⟩,true⟩⟩
| 46, 21 => ⟨20,⟨1280,6325526891223895670366166471793442816,⟨6677506789179813905463517604214734848,8496712847951770887463988103217152000,18446744073709551616⟩,true⟩,⟨1344,6295333273046335954128101976896962560,⟨6648112078363018861582411508452687872,7923904803273502766686462811182202880,18446744073709551616⟩,true⟩⟩
| 46, 22 => ⟨21,⟨1376,6284867208829123264284474142659444736,⟨6644379069555617258223838716409937920,7043638540668204683780818801019322368,18446744073709551616⟩,false⟩,⟨1408,6277423327016623187759497959616544768,⟨6633270110165555804141728486293241856,6807839567796238650596553776728899584,18446744073709551616⟩,true⟩⟩
| 47, 16 => ⟨7,⟨480,8471088360009215053813827676378497024,⟨5988405884123877912208272942576959488,15257321034808043400479201522138218496,18446744073709551616⟩,true⟩,⟨512,8254506128242753948790135812209508352,⟨5991401287297418642742563375115403264,15121300546263120970746212510731337728,18446744073709551616⟩,true⟩⟩
| 47, 17 => ⟨9,⟨576,7884158349213829012941879661387841536,⟨6325186170005471432899495542938140672,14964334368387953370015406146153611264,18446744073709551616⟩,true⟩,⟨640,7579970741477711195309879772105932800,⟨6315229737077780983969989412945657856,14631457101116336424359530783903318016,18446744073709551616⟩,true⟩⟩
| 47, 18 => ⟨12,⟨768,7114489554927679294886806670335279104,⟨6536969089372890788059104942999207936,13837431507659046921877481627456634880,18446744073709551616⟩,true⟩,⟨832,6935172320919291220011969948212527104,⟨6520785984169603675084528533949644800,13466712532107656564876807464512651264,18446744073709551616⟩,true⟩⟩
| 47, 19 => ⟨14,⟨896,6783399632202066771281060192636108800,⟨6670471747546051541785678959320498176,12779821052579042051028940793663455232,18446744073709551616⟩,true⟩,⟨960,6654995599080300458353582039839539200,⟨6645593549711042662009895805140336640,12370771250426477381816765979991998464,18446744073709551616⟩,true⟩⟩
| 47, 20 => ⟨17,⟨1088,6456294068947943502897584376538726400,⟨6699358513021138241549938774320873472,11034052677350883264834263998927994880,18446744073709551616⟩,true⟩,⟨1152,6381652322611485510127989099564367872,⟨6671765418147122717085810330871791616,10569687887353986547318528343682318336,18446744073709551616⟩,true⟩⟩
| 47, 21 => ⟨19,⟨1216,6321389855535292940692994046939889664,⟨6696973369441898309584565278383013888,9475270282027112258012534479200976896,18446744073709551616⟩,true⟩,⟨1280,6274390022501747695368226865814700032,⟨6667280728307478641388080206903771136,8964437423362708054708902626156609536,18446744073709551616⟩,true⟩⟩
| 47, 22 => ⟨21,⟨1376,6227002945143099125417616904908963840,⟨6644214972726805117838898984342519808,7510920869002629401461891219836633088,18446744073709551616⟩,true⟩,⟨1408,6217088456740315126354204818927517696,⟨6631179390003603182844720494900412416,7238948686099422104212913327416803328,18446744073709551616⟩,true⟩⟩
| 48, 16 => ⟨7,⟨448,8697594030726759056667835759004221440,⟨5849616257010061801143321521102520320,15287662391877636458429150396533440512,18446744073709551616⟩,true⟩,⟨504,8289098054569330633869604327679590400,⟨5860995593656790571410012610096005120,15075302204683759926472338953432203264,18446744073709551616⟩,true⟩⟩
| 48, 17 => ⟨9,⟨576,7864778987626249205291621482365976576,⟨6207637982884462043484012929766916096,14943926098450793103763290565736660992,18446744073709551616⟩,true⟩,⟨608,7704561277303595166483561191126859776,⟨6206275862197370497794417197536247808,14790241878711755702714641512442888192,18446744073709551616⟩,true⟩⟩
| 48, 18 => ⟨11,⟨704,7303699162379126860908071019939364864,⟨6463180206481581179081760399803023360,14281590080455622388370034969989349376,18446744073709551616⟩,true⟩,⟨768,7089215977519551322153637654739025920,⟨6449433453821076764880866173884825600,13932250760040298464649641081067012096,18446744073709551616⟩,true⟩⟩
| 48, 19 => ⟨14,⟨896,6753619747148108389704478253662601216,⟨6605476387465328923063059710910398464,12970076565693327036145882228798259200,18446744073709551616⟩,true⟩,⟨960,6622736584118363603766946856857239552,⟨6585982763287400459833533153161510912,12582511723638025007751063711919374336,18446744073709551616⟩,true⟩⟩
| 48, 20 => ⟨16,⟨1024,6511860682990785845640538185239887872,⟨6687375776807392694980474014116347904,11773173700961354087815341272444436480,18446744073709551616⟩,true⟩,⟨1088,6418518146973642052263097071050948608,⟨6661343916865276563359655381528739840,11346943268502083429410637867397414912,18446744073709551616⟩,true⟩⟩
| 48, 21 => ⟨19,⟨1216,6277175652939194861224595486322720768,⟨6678871593408001360342536273300291584,9890742394250196122921540062873124864,18446744073709551616⟩,true⟩,⟨1280,6226529750648313378285556762176126976,⟨6651201215129113722062984816711696384,9393804149073367281700790581543829504,18446744073709551616⟩,true⟩⟩
| 48, 22 => ⟨21,⟨1344,6187975016166419532446324002341781504,⟨6654413259002794950929449395989512192,8251120228620031097606846971910291456,18446744073709551616⟩,true⟩,⟨1408,6160870308490216894437168267304894464,⟨6626893453299228717931680330697146368,7703815233287983636919889240222859264,18446744073709551616⟩,true⟩⟩
| 48, 23 => ⟨22,⟨1440,6151467470314593637550064571865104384,⟨6622721170187826463984609583297462272,6865345270872592819653906130771378176,18446744073709551616⟩,false⟩,⟨1472,6144777454773286069318363613939892224,⟨6612495413588413493418506581127987200,6642952785944278249210234093621477376,18446744073709551616⟩,true⟩⟩
| 49, 16 => ⟨6,⟨416,8957078058748624585915888276160380928,⟨5706826830819900501274950878367842304,15282142729017993117973577156987453440,18446744073709551616⟩,true⟩,⟨448,8682480910654381127520717580051415040,⟨5714506396826752708768680399792504832,15175806587079608082421190174785404928,18446744073709551616⟩,true⟩⟩
| 49, 17 => ⟨8,⟨512,8220165860252525177601132701130162176,⟨6090767507897510264896590776213962752,15197727354852799459890638909876469760,18446744073709551616⟩,true⟩,⟨576,7846324259836585883486187813443993600,⟨6091253755510443151690979465951707136,14911723638912597347101856194986246144,18446744073709551616⟩,true⟩⟩
| 49, 18 => ⟨10,⟨640,7538504507302195716482792554554720256,⟨6378713507019166361655334802722652160,14663990246193866856603126754145468416,18446744073709551616⟩,true⟩,⟨704,7281642642341470818216461620337442816,⟨6367063137780319147786791056115236864,14332693103204834759983400891560493056,18446744073709551616⟩,true⟩⟩
| 49, 19 => ⟨13,⟨832,6881681614172968054630168797170892800,⟨6553928869976213283838660106401087488,13494724132627088533619169005198639104,18446744073709551616⟩,true⟩,⟨896,6725420794145645042988160982913646592,⟨6536735896003134553753571761386946560,13131472742293394458108756784714874880,18446744073709551616⟩,true⟩⟩
| 49, 20 => ⟨15,⟨960,6592230956324991784887845911535812608,⟨6664171089320228038097345383174766592,12426060758741043595328997795970416640,18446744073709551616⟩,true⟩,⟨1024,6478889024633994123225013666019540992,⟨6639778289334754561741029596922380288,12029192842919230193053265663688179712,18446744073709551616⟩,true⟩⟩
| 49, 21 => ⟨18,⟨1152,6302319306337338625537541674031382528,⟨6681164168142221233929374130096832512,10712072645553331807365994148477796352,18446744073709551616⟩,true⟩,⟨1216,6235626219706792999342160972666109952,⟨6654669252401571802452261650655346688,10263458916374699118515290342602833920,18446744073709551616⟩,true⟩⟩
| 49, 22 => ⟨20,⟨1280,6181637097719069690331283186247532544,⟨6674002256434660021194097706208854016,9196804341471169270439872443912814592,18446744073709551616⟩,true⟩,⟨1344,6139441129446463362168488660188528640,⟨6646073413158005367049897219717070848,8706419009684916218140004637218963456,18446744073709551616⟩,true⟩⟩
| 49, 23 => ⟨22,⟨1440,6096819060040080725964241133092470784,⟨6622954910576508240714713498407403520,7311615833793574736828318429994811392,18446744073709551616⟩,true⟩,⟨1472,6087891592973114926234121168922607616,⟨6610833200239808596225140789040119808,7053033823647285146387813340536635392,18446744073709551616⟩,true⟩⟩
| _, _ => ⟨0,spare,spare⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
def cells (test : Test → ℕ → ℕ → Bool) (n : ℕ) := (List.range 25).all fun k =>
  if 4 ≤ k ∧ 2*k+2 ≤ n ∧ 277*n+2200 ≤ 1000*k then test (table n k) n k else true

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
theorem all_cells {test : Test → ℕ → ℕ → Bool}
    (good : ∀ n, 22 ≤ n → n < 50 → cells test n = true) {n k : ℕ}
    (hk : 4 ≤ k) (hc : 2*k+2 ≤ n) (hl : 22 ≤ n) (hu : n < 50)
    (h : 277*n+2200 ≤ 1000*k) : test (table n k) n k = true := by
  have e := List.all_eq_true.mp (good n hl hu) k (List.mem_range.mpr (show k < 25 by omega))
  simpa only [if_pos (show 4 ≤ k ∧ 2*k+2 ≤ n ∧ 277*n+2200 ≤ 1000*k from ⟨hk,hc,h⟩)] using e
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem fitted22 : cells Test.ok 22 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem fitted23 : cells Test.ok 23 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem fitted24 : cells Test.ok 24 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem fitted25 : cells Test.ok 25 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem fitted26 : cells Test.ok 26 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem fitted27 : cells Test.ok 27 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem fitted28 : cells Test.ok 28 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem fitted29 : cells Test.ok 29 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem fitted30 : cells Test.ok 30 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem fitted31 : cells Test.ok 31 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem fitted32 : cells Test.ok 32 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem fitted33 : cells Test.ok 33 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem fitted34 : cells Test.ok 34 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem fitted35 : cells Test.ok 35 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem fitted36 : cells Test.ok 36 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem fitted37 : cells Test.ok 37 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem fitted38 : cells Test.ok 38 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem fitted39 : cells Test.ok 39 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem fitted40 : cells Test.ok 40 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem fitted41 : cells Test.ok 41 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem fitted42 : cells Test.ok 42 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem fitted43 : cells Test.ok 43 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem fitted44 : cells Test.ok 44 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem fitted45 : cells Test.ok 45 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem fitted46 : cells Test.ok 46 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem fitted47 : cells Test.ok 47 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem fitted48 : cells Test.ok 48 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem fitted49 : cells Test.ok 49 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
theorem fitted (n : ℕ) (_hl : 22 ≤ n) (_hu : n < 50) : cells Test.ok n = true := by
  interval_cases n
  · exact fitted22
  · exact fitted23
  · exact fitted24
  · exact fitted25
  · exact fitted26
  · exact fitted27
  · exact fitted28
  · exact fitted29
  · exact fitted30
  · exact fitted31
  · exact fitted32
  · exact fitted33
  · exact fitted34
  · exact fitted35
  · exact fitted36
  · exact fitted37
  · exact fitted38
  · exact fitted39
  · exact fitted40
  · exact fitted41
  · exact fitted42
  · exact fitted43
  · exact fitted44
  · exact fitted45
  · exact fitted46
  · exact fitted47
  · exact fitted48
  · exact fitted49

end MarkTrace.Safe
end

-- MiddleFinish
section
namespace MarkTrace.Safe
open Ball ProfileEval Middle
namespace Chart
variable (D : Safe.Chart) (k : ℕ)

def fee : Ball := if D.mixed then 2 else 20
def board (left : Bool) :=
  let P := label D.H D.B D.Z D.s.cb D.s.lb
  let T := D.marksRow k left
  let Z := recover D.H P T D.fee
  Z.1.apart && Z.2.good (T 0) (T 1)

variable {D k}

theorem fees : ∃ f, D.fee.Holds f := by
  unfold fee
  split
  · exact ⟨2,Holds.constNat 2⟩
  · exact ⟨20,Holds.constNat 20⟩

theorem attest {left : Bool} (v : D.stable k = true) (b : D.board k left = true)
    (X : Point D.n k) (w : D.Realizes k X) :
    Nonempty (X.P.Sample (form (D:=D) X left)) := by
  have a := D.valid (Bool.and_eq_true_iff.mp v).1
  have hr : 7*X.P.h<1 := by rw [w.h]; exact a.rates.2.2.2.2.1
  have hh : D.H.Holds X.P.h := by rw [w.h]; exact a.ht
  have hb : D.B.Holds X.P.b := by rw [w.b]; exact a.bt
  have hz : D.Z.Holds X.P.z := by rw [w.z]; exact a.zt
  have y := label_ok (P:=X.P) hh hb hz w.c w.l
  obtain ⟨f,hf⟩ := fees (D:=D)
  have z := w.scaled a left
  obtain ⟨hn,hg⟩ := recover_ok (K:=knots X.P hr) hh y z hf
  unfold board at b
  obtain ⟨d,g⟩ := Bool.and_eq_true_iff.mp b
  exact ⟨signedTable X.P (form (D:=D) X left) hr f (hn.apart d)
    (hg.good (z 0 (by decide)) (z 1 (by decide)) g)⟩

end Chart

def scored (T : Test) (n k : ℕ) :=
  (T.lhs.atN n).board k true && (T.rhs.atN n).board k false

end MarkTrace.Safe
end

-- MiddleSmall
section
namespace MarkTrace.Safe

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem passed22 : cells scored 22 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem passed23 : cells scored 23 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem passed24 : cells scored 24 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem passed25 : cells scored 25 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem passed26 : cells scored 26 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem passed27 : cells scored 27 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem passed28 : cells scored 28 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem passed29 : cells scored 29 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem passed30 : cells scored 30 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem passed31 : cells scored 31 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem passed32 : cells scored 32 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem passed33 : cells scored 33 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem passed34 : cells scored 34 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem passed35 : cells scored 35 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem passed36 : cells scored 36 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem passed37 : cells scored 37 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem passed38 : cells scored 38 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem passed39 : cells scored 39 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem passed40 : cells scored 40 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem passed41 : cells scored 41 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem passed42 : cells scored 42 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem passed43 : cells scored 43 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem passed44 : cells scored 44 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem passed45 : cells scored 45 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem passed46 : cells scored 46 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem passed47 : cells scored 47 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem passed48 : cells scored 48 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem passed49 : cells scored 49 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
theorem passed (n : ℕ) (_hl : 22 ≤ n) (_hu : n < 50) : cells scored n = true := by
  interval_cases n
  · exact passed22
  · exact passed23
  · exact passed24
  · exact passed25
  · exact passed26
  · exact passed27
  · exact passed28
  · exact passed29
  · exact passed30
  · exact passed31
  · exact passed32
  · exact passed33
  · exact passed34
  · exact passed35
  · exact passed36
  · exact passed37
  · exact passed38
  · exact passed39
  · exact passed40
  · exact passed41
  · exact passed42
  · exact passed43
  · exact passed44
  · exact passed45
  · exact passed46
  · exact passed47
  · exact passed48
  · exact passed49

open ProfileEval Middle

end MarkTrace.Safe
end

-- PriceIssue
section
noncomputable section
namespace PriceInput
open MarkTrace MarkTrace.Pivot MarkTrace.ProfileEval
open OMA.R_mo_506044_R3_H1_R2_H2_R2

abbrev I := Classical.choose prices.exists

variable {n k : ℕ} {left mix : Bool} {h b m z c l w L Q d : ℝ}

def tariff (D : Device) (left mix : Bool) (n : ℕ) (m : ℝ) : Form :=
  if left then Tariff.low ⟨mix⟩ D n m else Tariff.high ⟨mix⟩ D n m

def adjusted (D : Device) (left mix : Bool) (n k : ℕ) (m L d : ℝ) : Form :=
  fun G => axisGap n k L G - d * tariff D left mix n m G

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
theorem insert {P : Base} (D : P.Data) (hn : (n:ℝ)=1/P.h)
    (hm : 2*m-1/P.h=P.j0 D.w/P.h) (hs : P.AtShape n k L Q)
    (R : P.Sample (adjusted D.device left mix n k m L d)) :
    d ∈ I n k left mix P.h P.b m P.z P.c P.l D.w L Q := by
  apply (Classical.choose_spec prices.exists n k left mix P.h P.b m P.z P.c P.l D.w L Q).1.1.2
  let X := R.W
  have G := R.good
  refine ⟨P.hh,P.hb,P.he,P.hc,P.hl,P.hE,D.hw,D.hs,hn,hm,?_,
    X.sx,X.sy,X.line.a,X.line.b,X.line.d,X.last,X.pair.a,X.pair.b,X.pair.d,
    X.pair.c,X.pair.e,X.pair.f,X.pair.g,X.pair.h,X.pair.i,X.pair.j,
    X.minus,X.tri,X.hook.a,X.hook.b,X.hook.d,X.cross,R.a,R.b,
    ⟨G.sx,G.sy,G.line,G.last,G.pair,G.minus,G.tri,G.hook,G.cross⟩,?_,?_,?_⟩
  · exact fun a b c => ⟨(hs a b c).val,(hs a b c).rate⟩
  · cases left <;> exact R.fits
  · cases left <;> exact R.zero
  · cases left <;> exact R.one

def Range (n k : ℕ) (left mix : Bool) {P : Base} (D : P.Data) (m L Q rate : ℝ) :=
  ∃ x y, x≤rate ∧ rate≤y ∧ x∈I n k left mix P.h P.b m P.z P.c P.l D.w L Q ∧
    y∈I n k left mix P.h P.b m P.z P.c P.l D.w L Q

lemma singleton {P : Base} (D : P.Data) (hn : (n:ℝ)=1/P.h)
    (hm : 2*m-1/P.h=P.j0 D.w/P.h) (hs : P.AtShape n k L Q)
    (R : P.Sample (adjusted D.device left mix n k m L d)) :
    Range n k left mix D m L Q d :=
  ⟨d,d,le_rfl,le_rfl,insert D hn hm hs R,insert D hn hm hs R⟩

lemma interval {P : Base} (D : P.Data) (hn : (n:ℝ)=1/P.h)
    (hm : 2*m-1/P.h=P.j0 D.w/P.h) (hs : P.AtShape n k L Q)
    (X : P.Sample (axisGap n k L)) (Y : P.Sample (adjusted D.device left mix n k m L d))
    {f : ℝ} (hf : 0≤f) (hg : f≤d) :
    Range n k left mix D m L Q f := by
  refine ⟨0,d,hf,hg,?_,insert D hn hm hs Y⟩
  apply insert D hn hm hs
  have e : adjusted D.device left mix n k m L 0=axisGap n k L := by
    funext G
    simp only [adjusted,zero_mul,sub_zero]
  rw [e]
  exact X

def Done (n k : ℕ) :=
  ∃ s:ℕ, ∃ t t':Bool, ∃ h b a z c l w L Q H B A Z C u W K R:ℝ,
   2*a≤n ∧ 2*A≤n ∧ (s:ℝ)≤a ∧ A≤(s:ℝ)+1 ∧
   ((a=s ∧ 4 ≤ s ∧ K≤L) ∨ (A=(s:ℝ)+1 ∧ 4 ≤ s+1 ∧ L≤K)) ∧ 0≤Q ∧ R≤0 ∧
   64*|(1+b)*h/c-(1+B)*H/C| ≤ Real.sqrt h/(8*c*w)*w+Real.sqrt H/(8*C*W)*W ∧
   12*|2*(z/2)/l-2*(Z/2)/u| ≤ w/l+W/u ∧
   (∃ x y, x≤4*w^3*Q ∧ 4*w^3*Q≤y ∧ x∈I n k true t h b a z c l w L Q ∧
      y∈I n k true t h b a z c l w L Q) ∧
   (∃ x y, x≤ -4*W^3*R ∧ -4*W^3*R≤y ∧ x∈I n k false t' H B A Z C u W K R ∧
      y∈I n k false t' H B A Z C u W K R)

lemma paired {P P' : Base} {D : P.Data} {D' : P'.Data}
    {t t' : Bool} {s : ℕ} {a A K R : ℝ}
    (ha : 2*a≤n) (hA : 2*A≤n) (lo : (s:ℝ)≤a) (hi : A≤(s:ℝ)+1)
    (choose : (a=s ∧ 4 ≤ s ∧ K≤L) ∨ (A=(s:ℝ)+1 ∧ 4 ≤ s+1 ∧ L≤K))
    (hQ : 0≤Q) (hR : R≤0) (matchC : D.spec.data.compatible D'.spec.data)
    (X : Range n k true t D a L Q (4*D.w^3*Q))
    (Y : Range n k false t' D' A K R (-4*D'.w^3*R)) :
    Done n k :=
  ⟨s,t,t',P.h,P.b,a,P.z,P.c,P.l,D.w,L,Q,P'.h,P'.b,A,P'.z,P'.c,P'.l,D'.w,K,R,
    ha,hA,lo,hi,choose,hQ,hR,matchC.1,matchC.2,X,Y⟩

end PriceInput
end
end

-- PriceMiddle
section
/- Retain both numerical certificates at the 139 middle pairs. -/
noncomputable section
open PriceInput

namespace MarkTrace.ProfileEval.Middle
variable {N k s : ℕ}

theorem Bracket.paid (M : Bracket N k s) (hs : 4 ≤ s) : Done N k := by
  have e := same (A:=M.A) (B:=M.B)
  have good := M.A.D.pair M.B.D e.1 e.2 M.close M.slope
  refine PriceInput.paired (D:=M.A.D) (D':=M.B.D) (L:=M.A.L) (K:=M.B.L) (s:=s)
    (t:=M.A.C.mixed) (t':=M.B.C.mixed)
    M.A.upper M.B.upper M.al M.bh ?_ M.aq M.bq good ?_ ?_
  · rcases M.selects with L|R
    · exact Or.inl ⟨L.1,hs,L.2⟩
    · exact Or.inr ⟨R.1,by omega,R.2⟩
  · exact PriceInput.singleton (left:=true) (mix:=M.A.C.mixed) (d:=4*M.A.D.w^3*M.A.Q) M.A.D M.A.hn M.A.hm M.A.critical M.lo
  · exact PriceInput.singleton (left:=false) (mix:=M.B.C.mixed) (d:=-4*M.B.D.w^3*M.B.Q) M.B.D M.B.hn M.B.hm M.B.critical M.hi

end MarkTrace.ProfileEval.Middle

namespace MarkTrace.Safe
open Ball ProfileEval Middle
namespace Test
theorem paid {T : Test} {n k : ℕ} (_hk : 4 ≤ k) (hkn : 2*k+2 ≤ n)
    (v : T.ok n k = true)
    (lower : lowerTests (T.lhs.atN n) k)
    (upper : upperTests (T.rhs.atN n) k) : Done n k := by
  simp only [ok,fits,Bool.and_eq_true,decide_eq_true_eq] at v
  rcases v with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs,ls⟩,rs⟩,u⟩,v⟩,lp⟩,rp⟩,sep⟩,grad⟩,win⟩
  obtain ⟨A,i⟩ := Chart.realize (D:=T.lhs.atN n) (k:=k) (by change k≤n; omega) u
  obtain ⟨B,j⟩ := Chart.realize (D:=T.rhs.atN n) (k:=k) (by change k≤n; omega) v
  obtain ⟨lo⟩ := lower A i
  obtain ⟨hi⟩ := upper B j
  have x := (T.lhs.atN n).valid (Bool.and_eq_true_iff.mp u).1
  have y := (T.rhs.atN n).valid (Bool.and_eq_true_iff.mp v).1
  have hh : (T.lhs.atN n).H.Holds A.P.h := i.h.symm ▸ x.ht
  refine Bracket.paid (N:=n) (s:=T.s) ⟨A,B,?_,?_,i.mu.nn lp,
    neg_nonneg.mp (j.mu.neg.nn rp),lo,hi,
    close hh i.c j.c A.P.hh A.P.he A.P.hc B.P.hc sep,?_,?_⟩ hs
  · rw [i.m,Chart.size]
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<64),mul_comm]
    exact_mod_cast ls
  · rw [j.m,Chart.size,div_le_iff₀ (by norm_num : (0:ℝ)<64),mul_comm]
    exact_mod_cast rs
  · rw [i.z,j.z,i.w,j.w]
    exact ((Holds.constNat 12).mul (((x.zt.div i.l).sub (y.zt.div j.l)).abs)).le
      (((x.wt.div (Holds.constNat 2)).div i.l).add
        ((y.wt.div (Holds.constNat 2)).div j.l)) grad
  · simp only [compare,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at win
    rcases win with ⟨e,h⟩|⟨e,h⟩
    · refine Or.inl ⟨?_,j.theta.le i.theta h⟩
      rw [i.m,Chart.size,e]
      push_cast
      ring
    · refine Or.inr ⟨?_,i.theta.le j.theta h⟩
      rw [j.m,Chart.size,e]
      push_cast
      ring

end Test

theorem certified_paid {n k : ℕ} (hk : 4 ≤ k) (hc : 2*k+2 ≤ n) (hl : 22 ≤ n) (hu : n < 50)
    (h : 277*n+2200 ≤ 1000*k)
    (lo : Test.lowerTests ((table n k).lhs.atN n) k)
    (hi : Test.upperTests ((table n k).rhs.atN n) k) : Done n k :=
  Test.paid hk hc (all_cells fitted hk hc hl hu h) lo hi

theorem deduce_paid {n k : ℕ} (hk : 4 ≤ k) (hc : 2*k+2 ≤ n) (hl : 22 ≤ n) (hu : n < 50)
    (h : 277*n+2200 ≤ 1000*k)
    (p : scored (Safe.table n k) n k = true) : Done n k := by
  have a := all_cells fitted hk hc hl hu h
  simp only [Test.ok,Test.fits,Bool.and_eq_true] at a
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,u⟩,v⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := a
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp p
  exact certified_paid hk hc hl hu h (Chart.attest u x) (Chart.attest v y)

theorem small_paid (n k : ℕ) (hk : 4 ≤ k) (hc : 2*k+2 ≤ n) (hl : 22 ≤ n) (hu : n < 50)
    (h : 277*n+2200 ≤ 1000*k) : Done n k :=
  deduce_paid hk hc hl hu h (all_cells passed hk hc hl hu h)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
theorem finite : (∀ n k:ℕ, 4≤k → 2*k+2≤n → 22≤n → n<50 → 277*n+2200≤1000*k →
  let I (e t:Bool) (h b a z c l w L Q:ℝ) :=
    Classical.choose OMA.R_mo_506044_R3_H1_R2_H2_R2.prices.exists n k e t h b a z c l w L Q
  ∃ s:ℕ, ∃ t t':Bool, ∃ h b a z c l w L Q H B A Z C u W K R:ℝ,
   2*a≤n ∧ 2*A≤n ∧ (s:ℝ)≤a ∧ A≤(s:ℝ)+1 ∧
   ((a=s ∧ 4 ≤ s ∧ K≤L) ∨ (A=(s:ℝ)+1 ∧ 4 ≤ s+1 ∧ L≤K)) ∧ 0≤Q ∧ R≤0 ∧
   64*|(1+b)*h/c-(1+B)*H/C| ≤ Real.sqrt h/(8*c*w)*w+Real.sqrt H/(8*C*W)*W ∧
   12*|2*(z/2)/l-2*(Z/2)/u| ≤ w/l+W/u ∧
   (∃ x y, x≤4*w^3*Q ∧ 4*w^3*Q≤y ∧ x∈I true t h b a z c l w L Q ∧ y∈I true t h b a z c l w L Q) ∧
   (∃ x y, x≤ -4*W^3*R ∧ -4*W^3*R≤y ∧ x∈I false t' H B A Z C u W K R ∧ y∈I false t' H B A Z C u W K R)) := by
  intro n k hk hn hl hu h
  exact small_paid n k hk hn hl hu h

end MarkTrace.Safe
end
end

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2800000 in
theorem OMA.solution : OMA.R_mo_506044_R3_H1_R2_H2_R2.H3 := by
  unfold OMA.R_mo_506044_R3_H1_R2_H2_R2.H3
  constructor
  · exact RecoveryPart.PriceRecovery.recover
  · exact MarkTrace.Safe.finite
