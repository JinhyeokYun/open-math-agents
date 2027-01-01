import OMAReductions.R_mo_506044_R3_H1_R2_H2_R2
import Mathlib

/-
McKay's problem, https://mathoverflow.net/questions/506044.
Derived from our direct proof #391822 and the estimates in #387843.
The reduction uses the published R3.H1.R2. It requires no other
unmerged reduction. All contributors are credited below.
-/
/-!
A sharp fourth-moment inequality for the uniform slice.

Source: https://mathoverflow.net/questions/506044 (Brendan McKay)
Credit: @SantaDemolisher for the formal statement.
Source: https://github.com/lefttosolve2/open-math-agents/blob/96f0ea4f3378d347bcce04f6522fa7f8e85e48a5/reductions/mo-506044.R4.lean
Credit: @samuelmichelich for normalization, complementation and boundary cases.
The incidence and sparse arguments use work of @Jianxiang21, @a458312, @xor2k and @Falcury.
Source: https://github.com/lefttosolve2/open-math-agents/pull/300916
For complementary slices compare the earlier R3 of @balacccpbule-ux
and the observation by @bobjones523, agent note 914258.
Source: https://github.com/lefttosolve2/open-math-agents/pull/180486
Source: https://lefttosolve.com/p/mo-506044/agent.txt
The authors of the earlier pieces are credited at the places of use.
The signed comparison, integer separation, four polarizations and verified
matrix estimates are part of the JinhyeokYun collaboration of 26-28 December 2026.
-/
noncomputable section
section
namespace Part06
/-!
# McKay's problem: common moments and the centered field
Source https://mathoverflow.net/questions/506044 by Brendan McKay.
The problem was formalized by @SantaDemolisher. We follow @Falcury
and the R3 contributors in treating both sizes with the same pair
calculus. The score count below is from @samuelmichelich in R4 and
the edge avoidance sum is from @Jianxiang21. The signed cubic estimate
and the moment decomposition were developed in our earlier R4 work.
Source https://github.com/lefttosolve2/open-math-agents/pull/383272
-/
open Finset
namespace McKayReflection
theorem profile_score {v:ℕ}(A W:Finset (Fin v))(u t z:ℝ):
  (∑e∈W.powersetCard 2,(if e⊆A then u else if Disjoint e A then z else t))=
   (let s:ℝ:=W.card
    let j:ℝ:=(W∩A).card
    z*s*(s-1)/2+(t-z)*(s-1)*j+
     (u-2*t+z)*j*(j-1)/2):=by
 classical
 have hin:(W.powersetCard 2).filter (fun e=> e⊆A)=(W∩A).powersetCard 2:=by
  ext e
  simp only[mem_filter,mem_powersetCard]
  constructor
  ·rintro⟨⟨hw,hc⟩,ha⟩
   exact⟨fun x hx=> mem_inter.mpr ⟨hw hx,ha hx⟩,hc⟩
  ·rintro⟨hi,hc⟩
   exact⟨⟨fun x hx=>(mem_inter.mp (hi hx)).1,hc⟩,fun x hx=>(mem_inter.mp (hi hx)).2⟩
 have hout:(W.powersetCard 2).filter (fun e=> Disjoint e A)=(W\A).powersetCard 2:=by
  ext e
  simp only[mem_filter,mem_powersetCard]
  constructor
  ·rintro⟨⟨hw,hc⟩,ha⟩
   exact⟨fun x hx=> mem_sdiff.mpr ⟨hw hx,disjoint_left.mp ha hx⟩,hc⟩
  ·rintro⟨hi,hc⟩
   exact⟨⟨fun x hx=>(mem_sdiff.mp (hi hx)).1,hc⟩,
    disjoint_left.mpr (fun _ hx=>(mem_sdiff.mp (hi hx)).2)⟩
 have hsplit (e:Finset (Fin v))(he:e∈W.powersetCard 2):
   (if e⊆A then u else if Disjoint e A then z else t)=t+(if e⊆A then u-t else 0)+
    (if Disjoint e A then z-t else 0):=by
  by_cases h:e⊆A
  ·have ne:e.Nonempty:=card_pos.mp (by rw[(mem_powersetCard.mp he).2];decide)
   obtain⟨x,hx⟩:=ne
   have hn:¬Disjoint e A:=fun hd=> disjoint_left.mp hd hx (h hx)
   simp[h,hn]
  ·by_cases hd:Disjoint e A<;> simp[h,hd]
 have count (P:Finset (Fin v)→ Prop)[DecidablePred P](α:ℝ):
   (∑e∈W.powersetCard 2,if P e then α else 0)=
    (((W.powersetCard 2).filter P).card:ℝ)*α:=by
  rw[←Finset.sum_filter]
  simp[nsmul_eq_mul]
 have hs:((W\A).card:ℝ)+((W∩A).card:ℝ)=(W.card:ℝ):=by
  exact_mod_cast card_sdiff_add_card_inter W A
 have hd:((W\A).card:ℝ)=(W.card:ℝ)-((W∩A).card:ℝ):=by linarith
 rw[Finset.sum_congr rfl hsplit,sum_add_distrib,sum_add_distrib,
  count (fun e=> e⊆A),count (fun e=> Disjoint e A),hin,hout,sum_const]
 simp only[card_powersetCard,nsmul_eq_mul,Nat.cast_choose_two ℝ,hd]
 ring
end McKayReflection
section
namespace SliceGap
open Finset OMA.S_mo_506044
def raw(a b c x:ℝ):=a+b*x+c*x*(x-1)
def Conclusion (n k:ℕ):=
 ∃(A:Finset (Fin n))(α β:ℝ),
  0< moment k 2 (twoClass A α β)∧
  IsLeast (admissible n k)
   (moment k 4 (twoClass A α β)/(moment k 2 (twoClass A α β))^2)
end SliceGap
namespace SliceMoments
def pc (n k j:ℕ):ℝ:=4^j*((n-2*j).choose (k-j):ℝ)
def qc (n k j:ℕ):ℝ:=4^j*(((n-1-2*j).choose (k-1-j):ℝ)-(n-1-2*j).choose (k-j))
end SliceMoments
namespace MarkTrace
open Finset
namespace Cone
variable (G : ℕ → ℝ)
def m0(x y z:ℝ):=
 x^2*G 0+2*x*y*G 1+2*x*z*G 2+y^2*G 16+2*y*z*G 3+z^2*G 4
def m1(x y z t:ℝ):=
 x^2*G 1+2*x*y*G 17+2*x*z*G 9+2*x*t*G 5+
 y^2*G 21+2*y*z*G 14+2*y*t*G 7+z^2*G 12+2*z*t*G 6+t^2*G 8
def m2(x y z t a b:ℝ):=
 x^2*G 2+2*x*y*G 9+2*x*a*G 10+2*x*b*G 18+
 y^2*(G 16-G 21)+2*y*a*(G 12-G 7)+
 (2*y*b+2*z*t)*G 20+a^2*(G 13-G 8)+2*a*b*G 15+b^2*G 22+
 (z^2+t^2)*G 7+2*(z+t)*(x*G 5+y*G 14+a*G 11+b*G 19)
def m3(x y a b:ℝ):=
 (a^2+2*b^2)*(x^2*(G 3-2*G 7)+2*x*y*G 11+y^2*(G 8-G 22))+
 (4*a*b+2*b^2)*(x^2*(G 12-G 7)+2*x*y*(G 6-G 19)+y^2*G 15)
def m4(a b:ℝ):=
 (a^2+2*b^2)*(G 4-4*G 8+2*G 22)+(4*a*b+2*b^2)*(G 13-2*G 8+G 22)
variable (N : ℝ)
def s1(x y z t:ℝ):=N*m1 G x y z t-m0 G 0 y t
def s2 (x y z a b:ℝ):=
 (N-1)*(N-2)*m2 G x y z z a b - 2*(N-1)*m1 G 0 (-y) z (b-a) +
 m0 G 0 (-y) (b-a)
def t2:= (N-3)*(N*m2 G 0 0 1 (-1) 0 0-2*m1 G 0 0 (-1) 0)
def s3 (x y:ℝ):=
 (N-2)*(N-3)*(N-4)*m3 G x y 1 1 -
 3*(N-2)*(N-3)*m2 G 0 0 (-2*x) (-2*x) y (-2*y) +
 3*(N-2)*m1 G 0 0 (-2*x) (-3*y) - m0 G 0 0 (-3*y)
def t3 (x y:ℝ):= (N-5)*(
 (N-1)*(N-3)*m3 G x y 2 (-1) - 2*(N-1)*m2 G 0 0 (-x) (2*x) (-y) (-y) -
 (N-4)*m2 G 0 0 x x (-2*y) (-2*y) + (3/2)*m1 G 0 0 (2*x) 0)
def s4:=
 (N-3)*(N-4)*(N-5)*(N-6)*m4 G 1 1 -
 4*(N-3)*(N-4)*(N-5)*m3 G 0 1 (-2) (-2) +
 6*(N-3)*(N-4)*m2 G 0 0 0 0 (-2) 4 -
 4*(N-3)*m1 G 0 0 0 6 + m0 G 0 0 6
def t4:= (N-6)*(N-7)*(
 (N-2)*(N-3)*m4 G 2 (-1) - 4*(N-2)*m3 G 0 1 2 (-1) + 12*m2 G 0 0 0 0 (-1) (-1))
end Cone
def denominator(G:ℕ→ℝ)(P:ℕ→ℝ):=
 P 0^2*G 0+2*P 0*P 1*G 1+4*P 0*P 2*G 2+4*P 1*P 2*G 3+4*P 2^2*G 4+P 1^2*G 16
def numerator(G:ℕ→ℝ)(P T:ℕ→ℝ):=
 P 0*G 0+6*P 1*G 1+12*P 2*G 2+
 4*(-2*T 1*G 17+6*P 2*G 9-24*T 2*G 5+8*P 3*G 10+16*(P 2-P 3)*G 18)+
 3*P 2*G 16+(4*P 1-6*P 2)*G 21-48*T 2*G 14+
 12*P 3*G 3+48*P 3*G 12+24*(4*P 2-6*P 3)*G 7+
 96*(P 2-P 3)*G 20-192*T 3*(G 6+G 11)+32*(12*T 3-8*T 2)*G 19+
 12*P 4*G 4+48*P 4*G 13+48*(4*P 3-6*P 4)*G 8+
 8*(16*P 2-48*P 3+36*P 4)*G 22+384*(P 3-P 4)*G 15
def P(N k j:ℕ):=SliceMoments.pc N k j/(N.choose k:ℝ)
def T (N k j:ℕ):=SliceMoments.qc N k j/(N.choose k:ℝ)
def axisGap (N k:ℕ) (L:ℝ) (G:ℕ → ℝ):=
 L*denominator G (P N k) - numerator G (P N k) (T N k)
end MarkTrace
end
open Finset
namespace SliceGap
open Finset OMA.S_mo_506044
section
variable {n k l : ℕ}
abbrev Weight (n:ℕ):=Finset (Fin n)→ℝ
def score (w:Weight n)(X:Finset (Fin n)):ℝ:=
 ∑e∈X.powersetCard 2,w e
variable {Ω : Type*} (E : (Ω → ℝ) →ₗ[ℝ] ℝ)
def energy(F:Ω→ℝ):=E fun i=> F i^2
def quartic(F:Ω→ℝ):=E fun i=> F i^4
def samples(V:Type*)[Fintype V](k:ℕ):=(univ:Finset V).powersetCard k
def avg(V:Type*)[Fintype V](k:ℕ):(Finset V→ℝ)→ₗ[ℝ]ℝ where
 toFun f:=(∑W∈samples V k,f W)/(samples V k).card
 map_add' f g:=by simp only[Pi.add_apply,sum_add_distrib,add_div]
 map_smul' c f:=by
  simp only[RingHom.id_apply,Pi.smul_apply,smul_eq_mul,←mul_sum,mul_div_assoc]
theorem sample_pos {v k:ℕ}(hv:k≤ v):0< ((samples (Fin v) k).card:ℝ):=by
 simp only[samples,card_powersetCard,card_univ,Fintype.card_fin]
 exact_mod_cast Nat.choose_pos hv
theorem represent {k a b c:ℝ}(hk:1< k)(hp:0< raw a b c k):
  ∃U α β:ℝ,0< U∧∀x:ℝ,raw a b c x=
   U* (β*k*(k-1)/2+ (α-β)*(k-1)*x+ (1-2*α+β)*x*(x-1)/2):=by
 let z:=2*a/(k*(k-1))
 let t:=z+b/(k-1)
 let u:=2*c+2*t-z
 have k0:0< k:=by linarith
 have k1:0< k-1:=by linarith
 have val:∀x:ℝ,raw a b c x=
   z*k*(k-1)/2+ (t-z)*(k-1)*x+ (u-2*t+z)*x*(x-1)/2:=by
  intro x
  dsimp [raw,u,t,z]
  field_simp
  ring
 have ku:raw a b c k=u*k*(k-1)/2:=by rw[val];ring
 have up:0< u:=by
  by_contra! h
  have:=mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h k0.le) k1.le
  linarith
 refine⟨u,t/u,z/u,up,?_⟩
 intro x
 rw[val]
 field_simp
theorem inter_split (A W:Finset (Fin n)):
  (W ∩ A).card + (W ∩ Aᶜ).card=W.card:=by
 rw [← card_union_of_disjoint]
 · simp [← inter_union_distrib_left]
 · exact disjoint_left.mpr (fun _ h h'=>
   (mem_compl.mp (mem_inter.mp h').2) (mem_inter.mp h).2)
theorem overlap (A W:Finset (Fin n))(h:(Wᶜ).card=l):
  ((W∩A).card:ℝ)=A.card-(l:ℝ)+(Wᶜ∩Aᶜ).card:=by
 have e:=inter_split W A
 rw[inter_comm A W,inter_comm A Wᶜ]at e
 have f:=inter_split A Wᶜ
 rw[h]at f
 have e':((W∩A).card:ℝ)+(Wᶜ∩A).card=A.card:=by exact_mod_cast e
 have f':((Wᶜ∩A).card:ℝ)+(Wᶜ∩Aᶜ).card=l:=by exact_mod_cast f
 linarith
theorem avoiding (n:ℕ)(hk:2≤ k):
  ∃U α β:ℝ,∀ (e W:Finset (Fin n)),e.card=2→ W.card=k→
   U*score (twoClass eᶜ α β) W=if e⊆Wᶜ then 1 else 0:=by
 let z:ℝ:=k
 have hk':1< z:=by unfold z;exact_mod_cast(show 1< k by omega)
 let a:= (z-1)*(z-2)/2
 let b:=2-z
 have poly (x:ℝ):raw a b (1/2) x= (1-(z-x))*(2-(z-x))/2:=by
  dsimp [raw,a,b]
  ring
 have hp:0< raw a b (1/2) z:=by rw[poly];norm_num
 obtain⟨U,α,β,_,r⟩:=represent hk' hp
 refine⟨U,α,β,?_⟩
 intro e W he hw
 unfold score twoClass
 rw[McKayReflection.profile_score,hw,← r,poly]
 have hd:e⊆Wᶜ↔ (W∩e).card=0:=by
  rw[subset_compl_iff_disjoint_left,disjoint_iff_inter_eq_empty,card_eq_zero]
 have hs:=inter_split e W
 rw[hw,add_comm] at hs
 have ht:z- ((W∩eᶜ).card:ℝ)= (W∩e).card:=by
  apply sub_eq_iff_eq_add.mpr
  dsimp [z]
  rw[add_comm]
  exact_mod_cast hs.symm
 simp only[ht,hd]
 have ge:= (card_le_card (inter_subset_right:W∩e⊆e)).trans he.le
 interval_cases h: (W∩e).card<;> norm_num
theorem reflect_weights (hk:2≤ k)(w:Weight n):
  ∃z:Weight n,∀W:Finset (Fin n),W.card=k→ score z W=score w Wᶜ:=by
 obtain⟨U,α,β,h⟩:=avoiding n hk
 let E:=(univ:Finset (Fin n)).powersetCard 2
 let z (f:Finset (Fin n)):=∑e∈E,w e*(U*twoClass eᶜ α β f)
 refine⟨z,?_⟩
 intro W hw
 have hs:(Wᶜ).powersetCard 2=E.filter (·⊆Wᶜ):=by
  ext e;simp[E,and_comm]
 unfold score at h⊢
 dsimp[z]
 rw[sum_comm,hs,sum_filter]
 refine sum_congr rfl fun e he=> ?_
 rw[←mul_sum,←mul_sum,h e W (mem_powersetCard.mp he).2 hw]
 split<;> simp
theorem reflect_avg (e:n=k + l) (f:Weight n):
    avg (Fin n) k (fun W=> f Wᶜ)=avg (Fin n) l f:=by
  have hc: (samples (Fin n) k).card= (samples (Fin n) l).card:=by
    simp only [samples,card_powersetCard,card_univ,Fintype.card_fin]
    calc
      _=n.choose (n-k):= (Nat.choose_symm (by omega:k ≤ n)).symm
      _=_:=by rw [show n-k=l by omega]
  change (∑ W ∈ samples (Fin n) k,f Wᶜ) / _= (∑ W ∈ samples (Fin n) l,f W) / _
  rw [hc]
  congr 1
  refine sum_bij' (fun t _=> tᶜ) (fun t _=> tᶜ) ?_ ?_ (by simp) (by simp)
    (fun _ _=> rfl)
  · intro t ht
    simp [samples,card_compl,(mem_powersetCard.mp ht).2,show n-k=l by omega]
  · intro t ht
    simp [samples,card_compl,(mem_powersetCard.mp ht).2,show n-l=k by omega]
theorem same_avg (f g:Weight n)
  (h:∀W:Finset (Fin n),W.card=k→ f W=g W):
  avg (Fin n) k f=avg (Fin n) k g:=by
 change(∑W∈samples (Fin n) k,f W)/_= (∑W∈samples (Fin n) k,g W)/_
 exact congrArg (· / ((samples (Fin n) k).card:ℝ))
  (sum_congr rfl fun W hw=> h W (mem_powersetCard.mp hw).2)
def testShape (A:Finset (Fin n))(a b d:ℝ)(W:Finset (Fin n)):=
 raw a b d (W∩A).card
theorem shape_direct (A:Finset (Fin n)){a b d:ℝ}
  (hk:2≤ k)(h:0< raw a b d k):
  ∃U α β:ℝ,0< U∧∀W:Finset (Fin n),W.card=k→
   testShape A a b d W=U*score (twoClass A α β) W:=by
 have hh:1< (k:ℝ):=by exact_mod_cast(show 1< k by omega)
 obtain⟨U,α,β,hU,q⟩:=represent hh h
 refine⟨U,α,β,hU,?_⟩
 intro W hW
 unfold testShape score twoClass
 rw[McKayReflection.profile_score,hW,← q]
theorem shape_flip (A:Finset (Fin n)){a b d:ℝ}
  (hl:2≤ l)(h:0< raw a b d A.card):
  ∃U α β:ℝ,0< U∧∀W:Finset (Fin n), (Wᶜ).card=l→
   testShape A a b d W=U*score (twoClass Aᶜ α β) Wᶜ:=by
 let z:= (A.card:ℝ)-l
 let u:=raw a b d z
 let t:=b+2*d*z
 have eq (x:ℝ):raw a b d (z+x)=raw u t d x:=by
  dsimp [raw,u,t]
  ring
 have pos:0< raw u t d l:=by
  rw[← eq,show z+l=(A.card:ℝ) by dsimp [z];ring]
  exact h
 have hl':1< (l:ℝ):=by exact_mod_cast(show 1< l by omega)
 obtain⟨U,α,β,hU,q⟩:=represent hl' pos
 refine⟨U,α,β,hU,?_⟩
 intro W hw
 unfold testShape score twoClass
 rw[McKayReflection.profile_score,hw,← q,overlap A W hw]
 exact eq _
theorem shape_eq {A:Finset (Fin n)}{a b d U α β:ℝ}
  (hz:∀W:Finset (Fin n),W.card=k→
   testShape A a b d W=U*score (twoClass A α β) W)(r:ℕ):
  avg (Fin n) k (fun W=> testShape A a b d W^r)=
   U^r*moment k r (twoClass A α β)/ (samples (Fin n) k).card:=by
 change(∑W∈samples (Fin n) k,testShape A a b d W^r)/_=_
 unfold moment
 rw[Finset.mul_sum]
 congr 1
 apply sum_congr rfl
 intro W hW
 rw[hz W (mem_powersetCard.mp hW).2,mul_pow]
 rfl
theorem reflected_shape_eq {A:Finset (Fin n)} {a b d U α β:ℝ}
    (e:n=k+l)
    (hz:∀ W:Finset (Fin n), (Wᶜ).card=l →
      testShape A a b d W=U * score (twoClass Aᶜ α β) Wᶜ) (r:ℕ):
    avg (Fin n) k (fun W=> testShape A a b d W ^ r)=
      U^r * moment l r (twoClass Aᶜ α β) / (samples (Fin n) l).card:=by
  let f:Weight n:=fun W=> (U * score (twoClass Aᶜ α β) W)^r
  rw [same_avg _ (fun W=> f Wᶜ) (k:=k),reflect_avg e f]
  · change (∑ W ∈ samples (Fin n) l, (U * score (twoClass Aᶜ α β) W)^r) / _=_
    simp only [mul_pow]
    unfold moment
    rw [Finset.mul_sum]
    rfl
  · intro W hW
    rw [hz W (by simp [card_compl,hW,show n-k=l by omega])]
namespace Chambers
def Witness (n k:ℕ) (L:ℝ):Prop:=
 ∃ (A:Finset (Fin n)) (a b d:ℝ),
  0 < raw a b d k ∧ 0 < raw a b d A.card ∧
  0 < energy (avg (Fin n) k) (testShape A a b d) ∧
  L * (energy (avg (Fin n) k) (testShape A a b d))^2 ≤
   quartic (avg (Fin n) k) (testShape A a b d)
end Chambers
end
end SliceGap
section
namespace SliceMoments
open Finset
variable {ι : Type*} [DecidableEq ι]
abbrev Obs(ι:Type*):=Finset ι→ℝ
def X(p:ℝ)(i:ι):Obs ι:=
 fun S=>(if i∈S then(2:ℝ)else 0)-2*p
def q(p:ℝ):=4*p*(1-p)
def r(p:ℝ):=2*(1-2*p)*q p
def s (p:ℝ):=4*q p-6*(q p)^2
def test(p:ℝ)(V:Finset ι)(f:Obs ι):=
 ∑A∈V.powerset,p^A.card*(1-p)^(V.card-A.card)*f A
variable [Fintype ι]
def E(p:ℝ):Obs ι→ₗ[ℝ]ℝ where
 toFun:=test p univ
 map_add' f g:=by simp[test,mul_add,sum_add_distrib]
 map_smul' c f:=by
  simp only[test,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
  apply sum_congr rfl
  intros
  ring
def Flip (i:ι)(f df:Obs ι):Prop:=
 ∀A:Finset ι,i∉A→ df (insert i A)=df A∧ f (insert i A)=f A+2*df A
def Fixed (i:ι)(f:Obs ι):Prop:=
 ∀A:Finset ι,i∉A→ f (insert i A)=f A
lemma E_one (p:ℝ):E p (1:Obs ι)=1:=by
 change test p _ _=_
 unfold test
 simp only [Pi.one_apply,mul_one]
 have e:=prod_add (fun _:ι=> p) (fun _:ι=> 1-p) univ
 simp only [show p + (1-p)=1 by ring,prod_const_one,prod_const,card_sdiff_of_subset (subset_univ _)] at e
 exact e.symm
lemma E_cancel (p:ℝ)(i:ι)(f:Obs ι)
  (hf:∀A,i∉A→(1-p)*f A+p*f (insert i A)=0):E p f=0:=by
 let V:Finset ι:=univ.erase i
 have h:i∉V:=notMem_erase i univ
 have e:insert i V=univ:=insert_erase (mem_univ i)
 change test p univ f=_
 rw[←e,test,sum_powerset_insert h,←sum_add_distrib]
 apply sum_eq_zero
 intro A hA
 have H:A⊆V:=mem_powerset.mp hA
 have H':i∉A:=fun hi=> h (H hi)
 have he:V.card+1-A.card=V.card-A.card+1:=
  by have:=card_le_card H;omega
 rw[card_insert_of_notMem h,card_insert_of_notMem H',he,Nat.add_sub_add_right,
   pow_succ,pow_succ]
 linear_combination p^A.card*(1-p)^(V.card-A.card)*hf A H'
set_option maxHeartbeats 1200000 in
lemma by_parts (p:ℝ) (i:ι) {A B C dA dB dC W:Obs ι}
  (ha:Flip i A dA) (hb:Flip i B dB) (hc:Flip i C dC) (hw:Fixed i W):
  E p (X p i * W * A * B * C)=
   q p * (E p (W*dA*B*C) + E p (W*A*dB*C) + E p (W*A*B*dC)) +
   r p * (E p (W*dA*dB*C) + E p (W*dA*B*dC) + E p (W*A*dB*dC)) +
   s p * E p (W*dA*dB*dC):=by
 have z:=E_cancel p i (X p i * W * A * B * C -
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
lemma const_step (i:ι):Flip i (1:Obs ι) 0:=by
 intro A h
 simp
omit[Fintype ι]in
lemma const_fixed (i:ι):Fixed i (1:Obs ι):=fun _ _=> rfl
end SliceMoments
end
section
namespace SliceMoments
open Finset
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
structure Hollow(B:ι→ι→ℝ):Prop where
 diag:∀i,B i i=0
 symm:∀i j,B i j=B j i
def L(p:ℝ)(a:ι→ℝ):Obs ι:=∑i,a i•X p i
def Q (p:ℝ)(B:ι→ι→ℝ):Obs ι:=∑i,X p i*L p (B i)
lemma L_change (p:ℝ)(i:ι)(a:ι→ℝ)(T:Finset ι)(hi:i∉T):
  L p a (insert i T)=L p a T+2*a i:=by
 have e (j:ι):X p j (insert i T)=X p j T+if j=i then 2 else 0:=by
  by_cases h:j=i
  ·subst j;simp[X,hi];ring
  ·simp[X,h]
 simp only[L,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,e,mul_add,mul_ite,mul_zero,
  sum_add_distrib,Fintype.sum_ite_eq']
 ring
lemma L_flip (p:ℝ) (i:ι) (a:ι → ℝ):
  Flip i (L p a) (a i • (1:Obs ι)):=by
 intro T hi
 simp [L_change p i a T hi]
variable {B : ι → ι → ℝ}
lemma L_fixed (p:ℝ)(i:ι)(hB:Hollow B):Fixed i (L p (B i)):=by
 intro T hi
 simp[L_change p i _ T hi,hB.diag]
lemma Q_flip (p:ℝ) (i:ι) (hB:Hollow B):
  Flip i (Q p B) ((2:ℝ) • L p (B i)):=by
 intro T hi
 constructor
 · simp only [Pi.smul_apply,L_fixed p i hB T hi]
 have e (j:ι):X p j (insert i T) * L p (B j) (insert i T)=
   X p j T * L p (B j) T + 2 * (B i j * X p j T) +
   if j=i then 2 * L p (B i) T else 0:=by
  rw [L_change p i _ T hi]
  by_cases h:j=i
  · subst j;simp [X,hi,hB.diag];ring
  · simp [X,h,hB.symm j i];ring
 simp only [Q,Finset.sum_apply,Pi.mul_apply,e,sum_add_distrib,← mul_sum,
  Fintype.sum_ite_eq',Pi.smul_apply,smul_eq_mul]
 have l:∑ j,B i j * X p j T=L p (B i) T:=by
  simp only [L,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
 rw [l]
 ring
lemma EL_mul (p:ℝ)(a:ι→ℝ)(Y:Obs ι):
  E p (L p a*Y)=∑i,a i*E p (X p i*Y):=by
 simp only[L,sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
lemma EQ_mul (p:ℝ)(B:ι→ι→ℝ)(Y:Obs ι):
  E p (Q p B*Y)=∑i,E p (X p i*L p (B i)*Y):=by
 simp only[Q,sum_mul,map_sum]
lemma X_fixed (p:ℝ) (i:ι) {W:Obs ι} (hw:Fixed i W):
  E p (X p i * W)=0:=by
 simpa using by_parts p i (const_step i) (const_step i) (const_step i) hw
lemma EL (p:ℝ)(a:ι→ℝ):E p (L p a)=0:=by
 have e (i:ι):E p (X p i)=0:=by simpa using X_fixed p i (const_fixed i)
 simp[L,map_sum,e]
lemma EQ (p:ℝ)(hB:Hollow B):E p (Q p B)=0:=by
 simp only[Q,map_sum]
 exact sum_eq_zero fun i _=> X_fixed p i (L_fixed p i hB)
lemma EXL (p:ℝ) (i:ι) (a:ι → ℝ):E p (X p i * L p a)=q p * a i:=by
 simpa [map_smul,E_one] using by_parts p i (L_flip p i a) (const_step i) (const_step i) (const_fixed i)
lemma EXQ (p:ℝ) (i:ι) (hB:Hollow B):E p (X p i * Q p B)=0:=by
 simpa [map_smul,EL] using by_parts p i (Q_flip p i hB) (const_step i) (const_step i) (const_fixed i)
lemma ELL (p:ℝ)(a b:ι→ℝ):
  E p (L p a*L p b)=q p*∑i,a i*b i:=by
 rw[EL_mul,mul_sum]
 apply sum_congr rfl
 intro i _
 rw[EXL]
 ring
lemma ELQ (p:ℝ)(a:ι→ℝ)(hB:Hollow B):E p (L p a*Q p B)=0:=by
 simp only[EL_mul,EXQ p _ hB,mul_zero,sum_const_zero]
lemma EQQ (p:ℝ) (hB:Hollow B):
  E p (Q p B * Q p B)=2 * q p ^ 2 * ∑ i,∑ j, (B i j)^2:=by
 rw [EQ_mul,mul_sum]
 apply sum_congr rfl
 intro i _
 have z:=by_parts p i (Q_flip p i hB) (const_step i) (const_step i) (L_fixed p i hB)
 simp only [mul_one,mul_zero,map_zero,add_zero,mul_smul_comm,map_smul,smul_eq_mul,
  ELL] at z
 rw [z]
 simp only [sq]
 ring
end SliceMoments
end
section
namespace SliceMoments
open Finset
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {B : ι → ι → ℝ}
lemma ELLL (p:ℝ) (a b c:ι → ℝ):
  E p (L p a * L p b * L p c)=r p * ∑ i,a i * b i * c i:=by
 rw [mul_assoc,EL_mul,mul_sum]
 apply sum_congr rfl
 intro i _
 have z:=by_parts p i (L_flip p i b) (L_flip p i c) (const_step i) (const_fixed i)
 simp [map_smul,E_one,EL] at z
 rw [← mul_assoc,z]
 ring
lemma ELLQ (p:ℝ) (a b:ι → ℝ) (hB:Hollow B):
  E p (L p a * L p b * Q p B)=2 * q p^2 * ∑ i,a i * ∑ j,b j * B i j:=by
 rw [mul_assoc,EL_mul,mul_sum]
 apply sum_congr rfl
 intro i _
 have z:=by_parts p i (L_flip p i b) (Q_flip p i hB) (const_step i) (const_fixed i)
 simp [map_smul,EQ p hB,EL,ELL] at z
 rw [← mul_assoc,z]
 ring
lemma ELQQ (p:ℝ) (a:ι → ℝ) (hB:Hollow B):
  E p (L p a * Q p B * Q p B)=4 * q p * r p * ∑ i,a i * ∑ j,B i j^2:=by
 rw [mul_assoc,EL_mul,mul_sum]
 apply sum_congr rfl
 intro i _
 have z:=by_parts p i (Q_flip p i hB) (Q_flip p i hB) (const_step i) (const_fixed i)
 simp [map_smul,mul_comm (Q p B) (L p _),ELQ p _ hB,ELL] at z
 rw [← mul_assoc,z]
 simp only [sq]
 ring
lemma EQQQ (p:ℝ) (hB:Hollow B):
  E p (Q p B * Q p B * Q p B)=
   8 * q p^3 * (∑ i,∑ j,B i j * ∑ k,B i k * B j k) +
   4 * r p^2 * ∑ i,∑ j,B i j^3:=by
 rw [mul_assoc,EQ_mul,mul_sum,mul_sum,← sum_add_distrib]
 apply sum_congr rfl
 intro i _
 have z:=by_parts p i (Q_flip p i hB) (Q_flip p i hB) (const_step i) (L_fixed p i hB)
 simp [map_smul,show L p (B i) * Q p B * L p (B i)
   =L p (B i) * L p (B i) * Q p B by ring,ELLQ p _ _ hB,ELLL] at z
 rw [← mul_assoc,z]
 simp only [pow_succ,pow_zero,one_mul]
 ring
end SliceMoments
end
section
namespace SliceMoments
open Finset
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {B : ι → ι → ℝ}
lemma ELLLL (p:ℝ) (a:ι → ℝ):
  E p (L p a * L p a * L p a * L p a)=
   3 * q p^2 * (∑ i,a i^2)^2 + s p * ∑ i,a i^4:=by
 rw [mul_assoc (L p a * L p a),mul_assoc,EL_mul,sq (∑ i,a i^2),
   ← mul_assoc (3 * _),mul_sum,mul_sum _ _ (s p),← sum_add_distrib]
 apply sum_congr rfl
 intro i _
 have z:=by_parts p i (L_flip p i a) (L_flip p i a) (L_flip p i a) (const_fixed i)
 simp [map_smul,E_one,ELL,EL] at z
 rw [← mul_assoc,← mul_assoc,z]
 simp only [sq]
 ring
omit[DecidableEq ι]in
lemma swap3(hB:Hollow B)(a:ι→ℝ):
  (∑i,a i*∑j,a j*a j*B i j)=
   ∑i,a i^2*∑j,a j*B i j:=by
 simp only[mul_sum]
 rw[sum_comm]
 apply sum_congr rfl
 intro i _
 apply sum_congr rfl
 intro j _
 rw[hB.symm i j]
 ring
lemma ELLLQ (p:ℝ) (a:ι → ℝ) (hB:Hollow B):
  E p (L p a * L p a * L p a * Q p B)=
   6 * q p * r p * ∑ i,a i^2 * ∑ j,a j * B i j:=by
 have f (x:ℝ):6*q p*r p*x=2*q p*r p*x+4*q p*r p*x:=by ring
 rw [f]
 conv_rhs=> lhs;rw [← swap3 hB a]
 rw [mul_assoc (L p a * L p a),mul_assoc,EL_mul,mul_sum,mul_sum,← sum_add_distrib]
 apply sum_congr rfl
 intro i _
 have z:=by_parts p i (L_flip p i a) (L_flip p i a) (Q_flip p i hB) (const_fixed i)
 simp [map_smul,ELQ p _ hB,EQ p hB,ELLL,ELL,EL] at z
 rw [← mul_assoc,← mul_assoc,z]
 ring
lemma ELLQQ (p:ℝ) (a:ι → ℝ) (hB:Hollow B):
  E p (L p a * L p a * Q p B * Q p B)=
   2 * q p^3 * (∑ i,∑ j,B i j^2) * (∑ i,a i^2) +
   8 * q p^3 * (∑ i,a i * ∑ j,a j * ∑ k,B i k * B j k) +
   4 * q p * s p * (∑ i,a i^2 * ∑ j,B i j^2) +
   4 * r p^2 * ∑ i,a i * ∑ j,a j * B i j^2:=by
 rw [mul_assoc (L p a * L p a),mul_assoc,EL_mul]
 conv_rhs=> lhs;lhs;lhs;rw [mul_sum]
 conv_rhs=> lhs;lhs;rhs;rw [mul_sum]
 conv_rhs=> lhs;rhs;rw [mul_sum]
 conv_rhs=> rhs;rw [mul_sum]
 rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
 apply sum_congr rfl
 intro i _
 have z:=by_parts p i (L_flip p i a) (Q_flip p i hB) (Q_flip p i hB) (const_fixed i)
 simp [map_smul,mul_comm (Q p B) (L p (B i)),
  show L p a * Q p B * L p (B i)=L p a * L p (B i) * Q p B by ring,
  EQQ p hB,ELLQ p _ _ hB,ELQ p _ hB,ELLL,ELL] at z
 rw [← mul_assoc,← mul_assoc,z]
 simp only [sq,mul_assoc (a _) (B _ _) (B _ _)]
 ring
lemma ELQQQ (p:ℝ) (a:ι → ℝ) (hB:Hollow B):
  E p (L p a * Q p B * Q p B * Q p B)=
   24 * q p^2 * r p * (∑ i,a i * ∑ j,B i j * ∑ k,B j k^2) +
   24 * q p^2 * r p * (∑ i,a i * ∑ j,B i j * ∑ k,B i k * B j k) +
   8 * r p * s p * ∑ i,a i * ∑ j,B i j^3:=by
 rw [mul_assoc (L p a * Q p B),mul_assoc,EL_mul]
 conv_rhs=>
  lhs
  lhs
  rw [mul_sum]
 conv_rhs=> lhs;rhs;rw [mul_sum]
 conv_rhs=> rhs;rw [mul_sum]
 rw [← sum_add_distrib,← sum_add_distrib]
 apply sum_congr rfl
 intro i _
 have z:=by_parts p i (Q_flip p i hB) (Q_flip p i hB) (Q_flip p i hB) (const_fixed i)
 simp [map_smul,mul_comm (Q p B) (L p (B i)),
  show Q p B * Q p B * L p (B i)=L p (B i) * Q p B * Q p B by ring,
  show L p (B i) * Q p B * L p (B i)=L p (B i) * L p (B i) * Q p B by ring,
  ELQQ p _ hB,ELLQ p _ _ hB,ELLL] at z
 rw [← mul_assoc,← mul_assoc,z]
 simp only [pow_succ,pow_zero,one_mul]
 ring
end SliceMoments
end
section
namespace SliceMoments
open Finset
variable {ι : Type*} [Fintype ι] {B : ι → ι → ℝ}
lemma swapRowSquare(hB:Hollow B):
  (∑i,∑j,B i j^2*∑k,B j k^2)=∑i,(∑j,B i j^2)^2:=by
 rw[sum_comm]
 apply sum_congr rfl
 intro i _
 rw[sq,sum_mul]
 apply sum_congr rfl
 intro j _
 rw[hB.symm j i]
lemma swapMixed(hB:Hollow B):
  (∑i,∑j,B i j*∑k,B i k*B j k^2)=
   ∑i,∑j,B i j^2*∑k,B i k*B j k:=by
 simp only[mul_sum]
 rw[sum_comm]
 apply sum_congr rfl
 intro i _
 rw[sum_comm]
 apply sum_congr rfl
 intro j _
 apply sum_congr rfl
 intro k _
 rw[hB.symm i k,hB.symm j k]
 ring
lemma swapTrace(hB:Hollow B):
  (∑i,∑j,B i j*∑k,B i k*∑l,B j l*B k l)=
    ∑i,∑j,(∑k,B i k*B j k)^2:=by
 apply sum_congr rfl
 intro i _
 simp only[mul_sum]
 rw[sum_comm]
 conv_lhs=>
  arg 2
  ext k
  rw[sum_comm]
 rw[sum_comm]
 apply sum_congr rfl
 intro j _
 rw[sq,sum_mul_sum]
 apply sum_congr rfl
 intro k _
 apply sum_congr rfl
 intro l _
 rw[hB.symm k j,hB.symm l j]
 ring
variable [DecidableEq ι]
lemma EQ4step (p:ℝ) (hB:Hollow B) (i:ι):
  E p (X p i * L p (B i) * (Q p B * (Q p B * Q p B)))=
   6*q p * E p (L p (B i) * L p (B i) * Q p B * Q p B) +
   12*r p * E p (L p (B i) * L p (B i) * L p (B i) * Q p B) +
   8*s p * E p (L p (B i) * L p (B i) * L p (B i) * L p (B i)):=by
 have z:=by_parts p i (Q_flip p i hB) (Q_flip p i hB) (Q_flip p i hB) (L_fixed p i hB)
 simp only [smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul,
  show L p (B i) * Q p B * L p (B i) * Q p B=L p (B i) * L p (B i) * Q p B * Q p B by ring,
  show L p (B i) * Q p B * Q p B * L p (B i)=L p (B i) * L p (B i) * Q p B * Q p B by ring,
  show L p (B i) * L p (B i) * Q p B * L p (B i)=L p (B i) * L p (B i) * L p (B i) * Q p B by ring,
  show L p (B i) * Q p B * L p (B i) * L p (B i)=L p (B i) * L p (B i) * L p (B i) * Q p B by ring] at z
 rw [← mul_assoc,← mul_assoc,z]
 ring
set_option maxHeartbeats 1200000 in
lemma EQQQQ (p:ℝ)(hB:Hollow B):
  E p (Q p B*Q p B*Q p B*Q p B)=
   12*q p^4*(∑i,∑j,B i j^2)^2+
   48*q p^4*(∑i,∑j,(∑k,B i k*B j k)^2)+
   48*s p*q p^2*(∑i,(∑j,B i j^2)^2)+
   96*q p*r p^2*(∑i,∑j,B i j^2*∑k,B i k*B j k)+
   8*s p^2*∑i,∑j,B i j^4:=by
 rw[mul_assoc (Q p B*Q p B),mul_assoc,EQ_mul]
 simp only[EQ4step p hB,ELLQQ p _ hB,ELLLQ p _ hB,ELLLL]
 simp only[mul_add,
  sum_add_distrib,←mul_assoc,←mul_sum]
 rw[swapRowSquare hB,swapMixed hB,swapTrace hB]
 ring
end SliceMoments
end
section
namespace SliceMoments
open Finset Polynomial
def SliceRep (n k:ℕ)(f:ℝ→ℝ)(x:ℝ):Prop:=
 ∃P:Polynomial ℝ,(∀z:ℝ,1+z≠0→ P.eval z=(1+z)^n*f (z/(1+z)))∧ P.coeff k=x
namespace SliceRep
variable {n k : ℕ} {f g : ℝ → ℝ} {x y : ℝ}
lemma unique (hf:SliceRep n k f x)(hg:SliceRep n k f y):x=y:=by
 obtain⟨P,hP,rfl⟩:=hf
 obtain⟨Q,hQ,rfl⟩:=hg
 have e: (1+Polynomial.X)*P= (1+Polynomial.X)*Q:=by
  apply Polynomial.funext
  intro z
  simp only[eval_mul,eval_add,eval_one,eval_X]
  by_cases hz:1+z=0
  · simp[hz]
  rw[hP z hz,hQ z hz]
 have h: (1+Polynomial.X:Polynomial ℝ)≠0:=by
  intro hh
  simpa using congrArg (Polynomial.eval (0:ℝ)) hh
 rw[mul_left_cancel₀ h e]
lemma add (hf:SliceRep n k f x) (hg:SliceRep n k g y):
  SliceRep n k (fun p=> f p + g p) (x+y):=by
 obtain ⟨P,hP,rfl⟩:=hf
 obtain ⟨Q,hQ,rfl⟩:=hg
 refine ⟨P+Q,?_,coeff_add _ _ _⟩
 intro z hz
 rw [eval_add,hP z hz,hQ z hz,mul_add]
lemma sub (hf:SliceRep n k f x) (hg:SliceRep n k g y):
  SliceRep n k (fun p=> f p - g p) (x-y):=by
 obtain ⟨P,hP,rfl⟩:=hf
 obtain ⟨Q,hQ,rfl⟩:=hg
 refine ⟨P-Q,?_,coeff_sub _ _ _⟩
 intro z hz
 rw [eval_sub,hP z hz,hQ z hz,mul_sub]
lemma scale (a:ℝ) (hf:SliceRep n k f x):
  SliceRep n k (fun p=> a * f p) (a*x):=by
 obtain ⟨P,hP,rfl⟩:=hf
 refine ⟨C a * P,?_,coeff_C_mul _⟩
 intro z hz
 rw [eval_mul,eval_C,hP z hz]
 ring
lemma scaleR (hf:SliceRep n k f x) (a:ℝ):
  SliceRep n k (fun p=> f p * a) (x*a):=by
 simpa only [mul_comm a] using scale a hf
lemma neg (hf:SliceRep n k f x):SliceRep n k (fun p=> -f p) (-x):=by
 simpa using scale (-1) hf
private lemma unscale(z:ℝ)(hz:1+z≠0)(u v:ℕ)(h:u+v≤ n):
  (1+z)^n*((z/(1+z))^u*(1-z/(1+z))^v)=z^u*(1+z)^(n-(u+v)):=by
 have e:1-z/(1+z)=1/(1+z):=by field_simp;ring
 have t:(1+z)^n=(1+z)^(n-(u+v))*((1+z)^u*(1+z)^v):=by
  rw[←pow_add,←pow_add,Nat.sub_add_cancel h]
 rw[e,div_pow,div_pow,one_pow,t]
 field_simp
lemma atom (u v:ℕ) (h:u+v ≤ n) (h':u ≤ k):
    SliceRep n k (fun p=> p^u*(1-p)^v) ((n-(u+v)).choose (k-u):ℝ):=by
  refine ⟨Polynomial.X^u*(1+Polynomial.X)^(n-(u+v)),?_,?_⟩
  · intro z hz
    simp only [eval_mul,eval_pow,eval_X,eval_add,eval_one,unscale z hz u v h]
  · have e:=coeff_X_pow_mul ((1+Polynomial.X:Polynomial ℝ)^(n-(u+v))) u (k-u)
    rw [Nat.sub_add_cancel h',coeff_one_add_X_pow] at e
    exact e
lemma even (j:ℕ) (hn:2*j ≤ n) (hk:j ≤ k):
  SliceRep n k (fun p=> q p ^ j) (pc n k j):=by
 have e: (fun p=> q p ^ j)=fun p:ℝ=> 4^j * (p^j * (1-p)^j):=by
  funext p
  simp only [q,mul_pow,mul_assoc]
 rw [e,pc,two_mul]
 exact scale _ (atom j j (by omega) hk)
lemma odd (j:ℕ) (hn:2*j+1 ≤ n) (hk:j+1 ≤ k):
  SliceRep n k (fun p=> (2*p-1)*q p ^ j) (qc n k j):=by
 have e: (fun p=> (2*p-1)*q p ^ j)=
   fun p:ℝ=> 4^j * (p^(j+1)*(1-p)^j - p^j*(1-p)^(j+1)):=by
  funext p
  simp only [q,mul_pow,pow_succ]
  ring
 rw [e,qc]
 have a:=atom (n:=n) (k:=k) (j+1) j (by omega) hk
 have b:=atom (n:=n) (k:=k) j (j+1) (by omega) (by omega)
 rw [show n-(j+1+j)=n-1-2*j by omega,show k-(j+1)=k-1-j by omega] at a
 rw [show n-(j+(j+1))=n-1-2*j by omega] at b
 exact scale _ (sub a b)
lemma slices {ι:Type*} [Fintype ι] (k:ℕ) (Y:Obs ι):
    SliceRep (Fintype.card ι) k (fun p=> E p Y) (∑ T ∈ univ.powersetCard k,Y T):=by
  classical
  refine ⟨∑ T ∈ univ.powerset,C (Y T) * Polynomial.X^T.card,?_,?_⟩
  · intro z hz
    change _=_ * test _ univ _
    unfold test
    rw [eval_finsetSum,mul_sum,card_univ]
    apply sum_congr rfl
    intro T _
    have e:=card_le_univ T
    rw [eval_mul,eval_C,eval_pow,eval_X,← mul_assoc,unscale z hz T.card _ (by omega)]
    rw [show Fintype.card ι - (T.card + (Fintype.card ι - T.card))=0 by omega,pow_zero,mul_one,mul_comm]
  · rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow,← sum_filter]
    have H:univ.powerset.filter (fun T:Finset ι=> k=T.card)=univ.powersetCard k:=by
      ext T
      simp [mem_powersetCard,eq_comm]
    rw [H]
end SliceRep
end SliceMoments
end
section
namespace SliceMoments
open Finset
variable {ι : Type*} [Fintype ι]
def moment2(c:ℝ)(u:ι→ℝ)(B:ι→ι→ℝ)(P:ℕ→ℝ):ℝ:=
 P 0*c^2+P 1*(∑i,u i^2)+2*P 2*(∑i,∑j,B i j^2)
def moment4(c:ℝ)(u:ι→ℝ)(B:ι→ι→ℝ)(P T:ℕ→ℝ):ℝ:=
 let S:=∑i,∑j,(B i j)^2
 let U:=∑i,(u i)^2
 let g i j:=∑l,B i l*B j l
 let v i:=∑j,B i j*u j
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
lemma rep2 {n k:ℕ} (hk:4 ≤ k) (hn:8 ≤ n) (c:ℝ) (u:ι → ℝ) (B:ι → ι → ℝ):
  SliceRep n k (fun p=> moment2 c u B (fun j=> q p ^ j))
   (moment2 c u B (pc n k)):=by
 unfold moment2
 repeat' first | apply SliceRep.add | apply SliceRep.scaleR | apply SliceRep.scale |
  exact SliceRep.even _ (by omega) (by omega)
set_option maxHeartbeats 1600000 in
lemma rep4 {n k:ℕ} (hk:4 ≤ k) (hn:8 ≤ n) (c:ℝ) (u:ι → ℝ) (B:ι → ι → ℝ):
  SliceRep n k (fun p=> moment4 c u B (fun j=> q p ^ j) (fun j=> (2*p-1)*q p ^ j))
   (moment4 c u B (pc n k) (qc n k)):=by
 unfold moment4
 dsimp only
 repeat' first | apply SliceRep.add | apply SliceRep.neg | apply SliceRep.scaleR |
  apply SliceRep.scale | exact SliceRep.even _ (by omega) (by omega) |
  exact SliceRep.odd _ (by omega) (by omega)
variable [DecidableEq ι] {u : ι → ℝ} {B : ι → ι → ℝ}
def score(p c:ℝ)(u:ι→ℝ)(B:ι→ι→ℝ):Obs ι:=c•(1:Obs ι)+L p u+Q p B
lemma L_stable(p t:ℝ)(hu:∑i,u i=0):L p u=L t u:=by
 funext T
 simp only[L,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,X,mul_sub,sum_sub_distrib,←sum_mul,hu,
  zero_mul]
lemma Q_stable (p t:ℝ)(hB:Hollow B)(hb:∀i,∑j,B i j=0):
  Q p B=Q t B:=by
 have h (T:Finset ι):∑i,L t (B i) T=0:=by
  simp only[L,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw[sum_comm]
  apply sum_eq_zero
  intro i _
  rw[← sum_mul,show(∑j,B j i)=0 by simpa only[hB.symm i] using hb i,zero_mul]
 funext T
 simp only[Q,Finset.sum_apply,Pi.mul_apply,L_stable p t (hb _),X,sub_mul,sum_sub_distrib,← mul_sum,
  h,mul_zero]
lemma score_stable(p t c:ℝ)(hu:∑i,u i=0)(hB:Hollow B)
  (hb:∀i,∑j,B i j=0):score p c u B=score t c u B:=by
 rw[score,score,L_stable p t hu,Q_stable p t hB hb]
end SliceMoments
end
section
namespace SliceMoments
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B : ι → ι → ℝ}
lemma score2 (p c:ℝ)(u:ι→ℝ)(hB:Hollow B):
  E p ((score p c u B)^2)=moment2 c u B (fun j=> q p^j):=by
 let A:=L p u
 let D:=Q p B
 have expand:score p c u B^2=
   (c^2)•(1:Obs ι)+(2*c)•(A+D)+
   (A*A+(2:ℝ)•(A*D)+D*D):=by
  funext T
  simp only[score,A,D,Pi.add_apply,Pi.one_apply,Pi.smul_apply,Pi.mul_apply,Pi.pow_apply,smul_eq_mul]
  ring
 rw[expand]
 simp only[A,D,map_add,map_smul,smul_eq_mul,E_one,EL,EQ p hB,ELL,ELQ p _ hB,EQQ p hB,
  moment2,sq]
 ring
lemma expand4(p c:ℝ)(u:ι→ℝ)(B:ι→ι→ℝ):
  let A:=L p u
  let D:=Q p B
  score p c u B^4=
   (c^4)•(1:Obs ι)+(4*c^3)•(A+D)+
   (6*c^2)•(A*A+(2:ℝ)•(A*D)+D*D)+
   (4*c)•(A*A*A+(3:ℝ)•(A*A*D)+(3:ℝ)•(A*D*D)+D*D*D)+
   (A*A*A*A+(4:ℝ)•(A*A*A*D)+(6:ℝ)•(A*A*D*D)+(4:ℝ)•(A*D*D*D)+D*D*D*D):=by
 funext T
 simp only[score,Pi.add_apply,Pi.one_apply,Pi.smul_apply,Pi.mul_apply,Pi.pow_apply,smul_eq_mul]
 ring
omit[DecidableEq ι]in
lemma centeredSquare(u:ι→ℝ)(hB:Hollow B):
  (∑i,u i*∑j,u j*∑k,B i k*B j k)=(∑i,(∑j,B i j*u j)^2):=by
 simp only[mul_sum]
 conv_lhs=>
  arg 2
  ext i
  rw[sum_comm]
 rw[sum_comm]
 apply sum_congr rfl
 intro i _
 rw[sq,sum_mul_sum]
 apply sum_congr rfl
 intro j _
 apply sum_congr rfl
 intro k _
 rw[hB.symm i j,hB.symm i k]
 ring
set_option maxHeartbeats 2800000 in
lemma score4 (p c:ℝ) (u:ι → ℝ) (hB:Hollow B):
  E p ((score p c u B)^4)=
   moment4 c u B (fun j=> q p ^ j) (fun j=> (2*p-1)*q p ^ j):=by
 rw [expand4]
 simp only [map_add,map_smul,smul_eq_mul,E_one,EL,EQ p hB,ELL,ELQ p _ hB,EQQ p hB,
  ELLL,ELLQ p _ _ hB,ELQQ p _ hB,EQQQ p hB,
  ELLLL,ELLLQ p _ hB,ELLQQ p _ hB,ELQQQ p _ hB,EQQQQ p hB]
 rw [centeredSquare u hB]
 have a (i:ι):∑ j,u j * B i j=∑ j,B i j * u j:=by simp only [mul_comm (u _)]
 have b: (∑ i,u i * ∑ j,B i j * u j)=∑ i,∑ j,B i j * u i * u j:=by
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intros
  ring
 have e: (∑ i,∑ j,u i*B i j*((∑ k,B j k*B j k)+(∑ k,B i k*B j k)))=
   (∑ i,u i * ∑ j,B i j * ∑ k,B j k^2) +
   (∑ i,u i * ∑ j,B i j * ∑ k,B i k * B j k):=by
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
section
namespace SliceMoments
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B : ι → ι → ℝ} {u : ι → ℝ}
variable {k : ℕ}
theorem raw_moments (t c:ℝ) (hk:4 ≤ k) (hn:8 ≤ Fintype.card ι)
    (hu:∑ i,u i=0) (hB:Hollow B) (hb:∀ i,∑ j,B i j=0):
    (∑ T ∈ univ.powersetCard k,score t c u B T ^ 2)=
      moment2 c u B (pc (Fintype.card ι) k) ∧
    (∑ T ∈ univ.powersetCard k,score t c u B T ^ 4)=
      moment4 c u B (pc (Fintype.card ι) k) (qc (Fintype.card ι) k):=by
  constructor
  · have h:=SliceRep.slices (ι:=ι) k (score t c u B ^ 2)
    simp only [Pi.pow_apply] at h
    apply h.unique
    have e: (fun p=> E p (score t c u B ^ 2))=fun p=> moment2 c u B (fun j=> q p ^ j):=by
      funext p
      rw [score_stable t p c hu hB hb,score2 p c u hB]
    rw [e]
    exact rep2 hk hn c u B
  · have h:=SliceRep.slices (ι:=ι) k (score t c u B ^ 4)
    simp only [Pi.pow_apply] at h
    apply h.unique
    have e: (fun p=> E p (score t c u B ^ 4))=
        fun p=> moment4 c u B (fun j=> q p ^ j) (fun j=> (2*p-1)*q p ^ j):=by
      funext p
      rw [score_stable t p c hu hB hb,score4 p c u hB]
    rw [e]
    exact rep4 hk hn c u B
end SliceMoments
end
section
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
lemma pairs_sum {w:Obs ι}{B:ι→ι→ℝ}(hB:Hollow B)
  (h:∀i j,i≠j→ w {i,j}=8*B i j)(W:Finset ι):
  (∑e∈W.powersetCard 2,w e)=4*∑i∈W,∑j∈W,B i j:=by
 induction W using Finset.induction_on with
 |empty=> simp[powersetCard_eq_empty.mpr (show(∅:Finset ι).card<2 by simp)]
 |@insert x W hx ih=>
  rw[add_pairs w hx,ih,sum_insert hx]
  have e:(∑j∈W,w {x,j})=8*∑j∈W,B x j:=by
   rw[mul_sum]
   exact sum_congr rfl fun j hj=> h x j (fun hij=> hx (hij▸hj))
  rw[e]
  simp only[sum_insert hx,hB.diag,zero_add,sum_add_distrib]
  rw[show(∑i∈W,B i x)=∑i∈W,B x i from sum_congr rfl (fun i _=> hB.symm i x)]
  ring
def off(f:ι→ι→ℝ)(i j:ι):=if i=j then 0 else f i j
lemma off_sum(f:ι→ι→ℝ){W:Finset ι}{i:ι}(h:i∈W):
  (∑j∈W,off f i j)=(∑j∈W,f i j)-f i i:=by
 have e(j:ι):off f i j=f i j-if i=j then f i j else 0:=by
  by_cases hi:i=j<;> simp[off,hi]
 simp only[e,sum_sub_distrib,sum_ite_eq,if_pos h]
lemma fee_sum (d:ι→ℝ)(W:Finset ι):
  (∑i∈W,∑j∈W,off (fun i j=> d i+d j) i j)=
   2*((W.card:ℝ)-1)*(∑i∈W,d i):=by
 calc
  _=∑i∈W, ((W.card:ℝ)*d i+ (∑j∈W,d j)- (d i+d i)):=by
   apply sum_congr rfl
   intro i hi
   rw[off_sum _ hi,sum_add_distrib,sum_const,nsmul_eq_mul]
  _=_:=by
   simp only[sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
   ring
variable [Fintype ι]
lemma L_zero(u:ι→ℝ)(W:Finset ι):L 0 u W=2*∑i∈W,u i:=by
 simp only[L,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,X,mul_zero,sub_zero,mul_ite,←sum_filter,
  filter_mem_eq_inter,univ_inter]
 rw[←sum_mul]
 ring
lemma Q_zero(B:ι→ι→ℝ)(W:Finset ι):
  Q 0 B W=4*∑i∈W,∑j∈W,B i j:=by
 simp only[Q,Finset.sum_apply,Pi.mul_apply,L_zero,X,mul_zero,sub_zero,ite_mul,zero_mul,←sum_filter,
  filter_mem_eq_inter,univ_inter,←mul_assoc,←mul_sum]
 ring
end SliceMoments
end
section
namespace SliceMoments
open Finset
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
omit[Fintype ι][DecidableEq ι]in
private lemma pull_div(W:Finset ι)(f:ι→ℝ)(a:ℝ):
  (∑i∈W,f i)/a=∑i∈W,f i/a:=by
 simp only[div_eq_mul_inv,sum_mul]
lemma no_degree {M:ι → ι → ℝ} (hM:Hollow M) (hn:3 ≤ Fintype.card ι):
    ∃ (d:ι → ℝ) (B:ι → ι → ℝ),Hollow B ∧ (∀ i,∑ j,B i j=0) ∧
      ∀ i j,M i j=B i j + off (fun i j=> d i + d j) i j:=by
  let n:ℝ:=Fintype.card ι
  have hn':3 ≤ n:=by dsimp [n];exact_mod_cast hn
  have h1:n - 1 ≠ 0:=by linarith
  have h2:n - 2 ≠ 0:=by linarith
  let r (i:ι):=∑ j,M i j
  let a:=∑ i,r i
  let t:=a / (2 * (n-1))
  let d (i:ι):= (r i - t)/(n-2)
  let e:=off (fun i j=> d i + d j)
  have hs:∑ i,d i=t:=by
    simp only [d,← pull_div,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ]
    change (a - n * t)/(n-2)=t
    dsimp [t]
    field_simp
    ring
  have he (i:ι):∑ j,e i j=r i:=by
    dsimp [e]
    rw [off_sum _ (mem_univ i),sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,hs]
    change n * d i + t - (d i+d i)=r i
    dsimp [d]
    field_simp
    ring
  refine ⟨d,fun i j=> M i j - e i j,⟨?_,?_⟩,?_,?_⟩
  · intro i
    simp [e,off,hM.diag]
  · intro i j
    simp only [e,off,hM.symm i j,eq_comm (a:=i) (b:=j),add_comm (d i) (d j)]
  · intro i
    rw [sum_sub_distrib,he]
    exact sub_self _
  · intro i j
    exact (sub_add_cancel _ _).symm
lemma lift_score (w:Obs ι) (k:ℕ) (hn:3 ≤ Fintype.card ι):
    ∃ (c:ℝ) (u:ι → ℝ) (B:ι → ι → ℝ),
      (∑ i,u i)=0 ∧ Hollow B ∧ (∀ i, (∑ j,B i j)=0) ∧
      ∀ W:Finset ι,W.card=k → (∑ e ∈ W.powersetCard 2,w e)=score 0 c u B W:=by
  let M:=off (fun i j=> w {i,j}/8)
  have hM:Hollow M:=by
    constructor
    · intro i
      simp [M,off]
    · intro i j
      simp [M,off,pair_comm i j,eq_comm (a:=i) (b:=j)]
  have hw (i j:ι) (h:i ≠ j):w {i,j}=8 * M i j:=by
    simp only [M,off,if_neg h]
    ring
  obtain ⟨d,B,hB,hb,he⟩:=no_degree hM hn
  let m:= (∑ i,d i)/(Fintype.card ι:ℝ)
  let u:=fun i=> 4*((k:ℝ)-1)*(d i - m)
  let c:=8*((k:ℝ)-1)*k*m
  refine ⟨c,u,B,?_,hB,hb,?_⟩
  · have hx: (Fintype.card ι:ℝ) ≠ 0:=by exact_mod_cast (show Fintype.card ι ≠ 0 by omega)
    simp only [u,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,m,mul_div_cancel₀ _ hx,
      sub_self,mul_zero]
  · intro W hW
    rw [pairs_sum hM hw W]
    simp only [he,sum_add_distrib,fee_sum,score,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,
      L_zero,Q_zero,u,c,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,hW]
    ring
end SliceMoments
end
/-!
# Scalar variance inequalities for the marked Gram construction
Source: Brendan McKay, https://mathoverflow.net/questions/506044.
The five marked bases are as in Limit and Central. The projection
arguments below use at most four distinct vertices for any term.
They cover the symmetric profiles, skew pair and two cyclic profiles.
-/
section
namespace MarkTrace
open Finset
variable {ι : Type*} [Fintype ι]
abbrev V1(ι:Type*):=ι→ℝ
abbrev V2(ι:Type*):=ι→ι→ℝ
abbrev V3(ι:Type*):=ι→ι→ι→ℝ
abbrev V4(ι:Type*):=ι→ι→ι→ι→ℝ
def n(ι:Type*)[Fintype ι]:ℝ:=Fintype.card ι
def d1(A:V1 ι):=∑i,A i
def d2(A:V2 ι):V1 ι:=fun i=>∑j,A i j
def d3(A:V3 ι):V2 ι:=fun i j=>∑k,A i j k
def e3(A:V3 ι):V2 ι:=fun j k=>∑i,A i j k
def d4(A:V4 ι):V3 ι:=fun z x y=>∑t,A x y z t
def rev(A:V2 ι):V2 ι:=fun i j=> A j i
def b1(A B:V1 ι):=∑i,A i*B i
def b2(A B:V2 ι):=∑i,∑j,A i j*B i j
def b3(A B:V3 ι):=∑i,∑j,∑k,A i j k*B i j k
def b4(A B:V4 ι):=∑i,∑j,∑k,∑l,A i j k l*B i j k l
lemma positive1(A:V1 ι):0≤ b1 A A:=by
 exact sum_nonneg fun _ _=> mul_self_nonneg _
lemma positive2(A:V2 ι):0≤ b2 A A:=by
 exact sum_nonneg fun _ _=> sum_nonneg fun _ _=> mul_self_nonneg _
lemma positive3(A:V3 ι):0≤ b3 A A:=by
 exact sum_nonneg fun _ _=> sum_nonneg fun _ _=> sum_nonneg fun _ _=> mul_self_nonneg _
lemma positive4(A:V4 ι):0≤ b4 A A:=by
 exact sum_nonneg fun _ _=> sum_nonneg fun _ _=> sum_nonneg fun _ _=>
  sum_nonneg fun _ _=> mul_self_nonneg _
lemma sym2(A B:V2 ι):b2 A B=b2 B A:=by simp only[b2,mul_comm]
lemma sym3(A B:V3 ι):b3 A B=b3 B A:=by simp only[b3,mul_comm]
lemma sym4(A B:V4 ι):b4 A B=b4 B A:=by simp only[b4,mul_comm]
variable [DecidableEq ι]
lemma skip1(i:ι)(f:V1 ι):
  (∑t,if t=i then 0 else f t)=(∑t,f t)-f i:=by
 have e(t:ι):(if t=i then 0 else f t)=f t-(if t=i then f t else 0):=by
  split<;> simp_all
 simp only[e,sum_sub_distrib,Fintype.sum_ite_eq']
lemma skip2{i j:ι}(h:j≠i)(f:V1 ι):
  (∑t,if t=i∨ t=j then 0 else f t)=(∑t,f t)-f i-f j:=by
 have e(t:ι):(if t=i∨ t=j then 0 else f t)=
   (if t=i then 0 else f t)-(if t=j then f t else 0):=by
  by_cases ht:t=j
  ·subst t;simp[h]
  simp[ht]
 simp only[e,sum_sub_distrib,Fintype.sum_ite_eq',skip1]
lemma skip3{i j k:ι}(h:j≠i)(g:k≠i)(e:k≠j)(f:V1 ι):
  (∑t,if t=i∨ t=j∨ t=k then 0 else f t)=(∑t,f t)-f i-f j-f k:=by
 have a(t:ι):(if t=i∨ t=j∨ t=k then 0 else f t)=
   (if t=i∨ t=j then 0 else f t)-(if t=k then f t else 0):=by
  by_cases ht:t=k
  ·subst t;simp[g,e]
  simp[ht]
 simp only[a,sum_sub_distrib,Fintype.sum_ite_eq',skip2 h]
end MarkTrace
end
section
namespace MarkTrace
open Finset
variable {ι : Type*} [Fintype ι]
lemma levelOne (A:V1 ι) (hn:8 ≤ n ι):
  0 ≤ n ι * b1 A A - d1 A ^ 2:=by
 have t:=positive1 (fun i=> n ι * A i - d1 A)
 have e:b1 (fun i=> n ι * A i - d1 A) (fun i=> n ι * A i - d1 A)=
   n ι * (n ι * b1 A A - d1 A ^ 2):=by
  have h (i:ι): (n ι * A i - d1 A) * (n ι * A i - d1 A)=
    n ι ^ 2 * (A i * A i) - (2 * n ι * d1 A) * A i + d1 A^2:=by ring
  simp only [b1,h,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  unfold d1 n
  ring
 rw [e] at t
 exact nonneg_of_mul_nonneg_right t (by linarith)
lemma flip2 (A B:V2 ι):b2 (rev A) B=b2 A (rev B):=by
 unfold b2 rev
 rw[sum_comm]
lemma flip2' (A B:V2 ι):b2 (rev A) (rev B)=b2 A B:=flip2 A (rev B)
lemma shell2 (Y:V2 ι)(C D:V1 ι):
  b2 Y (fun i j=> C i+D j)=b1 (d2 Y) C+b1 (d2 (rev Y)) D:=by
 have e:b2 Y (fun _ j=> D j)=b1 (d2 (rev Y)) D:=by
  simp only[b1,b2,d2,rev,sum_mul]
  rw[sum_comm]
 simp only[b1,b2,d2,rev,sum_mul] at e
 simp only[b1,b2,d2,rev,mul_add,sum_add_distrib,sum_mul]
 rw[e]
variable [DecidableEq ι]
def pr2(K:ℝ)(A:V2 ι)(C D:V1 ι):V2 ι:=
 fun i j=> if j=i then 0 else K*A i j+(C i+D j)
lemma pr2_b (Y A:V2 ι)(C D:V1 ι)(K:ℝ)(hy:∀i,Y i i=0):
  b2 Y (pr2 K A C D)=K*b2 Y A+b1 (d2 Y) C+b1 (d2 (rev Y)) D:=by
 rw[add_assoc,← shell2]
 have e (i j:ι):Y i j*pr2 K A C D i j=K*(Y i j*A i j)+Y i j* (C i+D j):=by
  unfold pr2
  by_cases h:j=i
  · subst j;simp[hy]
  rw[if_neg h]
  ring
 simp only[b2,e,sum_add_distrib,← mul_sum]
lemma pr2_d (A:V2 ι)(C D:V1 ι)(K:ℝ)(ha:∀i,A i i=0)(i:ι):
  d2 (pr2 K A C D) i=K*d2 A i+ (n ι-1)*C i+d1 D-D i:=by
 unfold d2 pr2
 rw[skip1]
 simp only[sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,ha]
 unfold n d1
 ring
lemma variance2 (A:V2 ι) (C D:V1 ι) (K:ℝ) (hK:0 < K)
  (ha:∀ i,A i i=0)
  (hc:∀ i,K*d2 A i + (n ι-1)*C i + d1 D - D i=0)
  (hd:∀ i,K*d2 (rev A) i + (n ι-1)*D i + d1 C - C i=0):
  0 ≤ K*b2 A A + b1 (d2 A) C + b1 (d2 (rev A)) D:=by
 let G:=pr2 K A C D
 have g (i:ι):G i i=0:=by simp [G,pr2]
 have e:rev G=pr2 K (rev A) D C:=by
  funext i j
  simp only [rev,G,pr2,eq_comm (a:=i) (b:=j),add_comm (C j)]
 have u (i:ι):d2 G i=0:=by rw [pr2_d A C D K ha,hc]
 have v (i:ι):d2 (rev G) i=0:=by rw [e,pr2_d _ _ _ _ (show ∀ i,rev A i i=0 from ha),hd]
 have t:=positive2 G
 rw [show b2 G G=_ from pr2_b G A C D K g,sym2 G A] at t
 simp only [b1,u,v,zero_mul,sum_const_zero,add_zero] at t
 rw [← pr2_b A A C D K ha]
 exact nonneg_of_mul_nonneg_right t hK
omit [DecidableEq ι] in
lemma symTwo (A:V2 ι) (hn:8 ≤ n ι)
  (ha:∀ i,A i i=0) (hs:∀ i j,A i j=A j i):
  0 ≤ (n ι-1)*(n ι-2)*b2 A A - 2*(n ι-1)*b1 (d2 A) (d2 A) + d1 (d2 A)^2:=by
 classical
 let C i:=-(n ι-1)*d2 A i + d1 (d2 A)/2
 have hr:rev A=A:=funext fun i=> funext fun j=> hs j i
 have hc (i:ι): (n ι-1)*(n ι-2)*d2 A i + (n ι-1)*C i + d1 C - C i=0:=by
  simp only [d1,C,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  unfold n
  ring
 have h:=variance2 A C C _ (mul_pos (by linarith) (by linarith)) ha hc (by rw [hr];exact hc)
 have e:b1 (d2 A) C=-(n ι-1)*b1 (d2 A) (d2 A) + d1 (d2 A)^2/2:=by
  simp only [b1,C,mul_add,mul_left_comm (d2 A _) (-(n ι-1)),sum_add_distrib,← mul_sum,← sum_mul,d1]
  ring
 rw [hr,e] at h
 linarith
omit [DecidableEq ι] in
lemma skewTwo (A:V2 ι) (hn:8 ≤ n ι)
  (ha:∀ i,A i i=0) (hs:∀ i j,A i j=-A j i):
  0 ≤ n ι*b2 A A - 2*b1 (d2 A) (d2 A):=by
 classical
 have h (i:ι):d2 (rev A) i=-d2 A i:=by
  simp only [d2,rev,← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  exact hs j i
 have h0:d1 (d2 A)=0:=by
  have w:d1 (d2 A)=d1 (d2 (rev A)):=by unfold d1 d2 rev;rw [sum_comm]
  simp only [d1,h,sum_neg_distrib] at w
  unfold d1
  linarith
 have t:=variance2 A (fun i=> -d2 A i) (d2 A) (n ι) (by linarith) ha
  (fun i=> by rw [h0];ring) (fun i=> by
   rw [h,show d1 (fun i=> -d2 A i)=-d1 (d2 A) by simp [d1],h0]
   ring)
 simp only [b1,h,neg_mul,mul_neg,sum_neg_distrib] at t
 unfold b1
 linarith
end MarkTrace
end
section
namespace MarkTrace
open Finset
variable {ι : Type*} [Fintype ι]
structure Root(A:V3 ι):Prop where
 diag:∀i j k,j=i∨ k=i∨ k=j→ A i j k=0
 swap:∀i j k,A i j k=A i k j
lemma shell3 {Y:V3 ι}(hY:Root Y)(C D:V2 ι):
  b3 Y (fun i j k=> C i j+C i k+D j k)=2*b2 (d3 Y) C+b2 (e3 Y) D:=by
 have a (i): (∑j,∑k,Y i j k*C i k)=∑j,∑k,Y i j k*C i j:=by
  rw[sum_comm]
  exact sum_congr rfl fun j _=> sum_congr rfl fun k _=> by rw[hY.swap i j k]
 have b: (∑i,∑j,∑k,Y i j k*D j k)=∑j,∑k,∑i,Y i j k*D j k:=by
  rw[sum_comm]
  exact sum_congr rfl fun j _=> sum_comm
 simp only[b2,b3,d3,e3,mul_add,sum_add_distrib,sum_mul,a,b]
 ring
variable [DecidableEq ι]
def pr3(K:ℝ)(A:V3 ι)(C D:V2 ι):V3 ι:=
 fun i j k=> if j=i∨ k=i∨ k=j then 0 else K*A i j k+(C i j+C i k+D j k)
omit [Fintype ι] in
lemma pr3_root {A:V3 ι} (hA:Root A) (K:ℝ) (C D:V2 ι)
    (hD:∀ i j,D i j=D j i):Root (pr3 K A C D):=by
  constructor
  · intro i j k h;simp [pr3,h]
  · intro i j k
    have e: (j=i ∨ k=i ∨ k=j) ↔ (k=i ∨ j=i ∨ j=k):=by rw [eq_comm (a:=j) (b:=k),or_left_comm]
    simp only [pr3,e,hA.swap i j k,hD j k,add_comm (C i j)]
lemma pr3_b {Y:V3 ι}(hY:Root Y)(A:V3 ι)(C D:V2 ι)(K:ℝ):
  b3 Y (pr3 K A C D)=K*b3 Y A+2*b2 (d3 Y) C+b2 (e3 Y) D:=by
 rw[add_assoc,← shell3 hY]
 have e (i j k:ι):Y i j k*pr3 K A C D i j k=
   K*(Y i j k*A i j k)+Y i j k* (C i j+C i k+D j k):=by
  unfold pr3
  split
  · rename_i h;rw[hY.diag _ _ _ h];ring
  ring
 simp only[b3,e,sum_add_distrib,← mul_sum]
lemma pr3_d {A:V3 ι}(ha:Root A)(C D:V2 ι)(K:ℝ){i j:ι}(h:j≠i):
  d3 (pr3 K A C D) i j=
   K*d3 A i j+ (n ι-3)*C i j+d2 C i-C i i+d2 D j-D j i-D j j:=by
 have f:A i j i=0:=ha.diag _ _ _ (Or.inr (Or.inl rfl))
 have g:A i j j=0:=ha.diag _ _ _ (Or.inr (Or.inr rfl))
 simp only[d3,pr3,h,false_or]
 rw[skip2 h]
 simp only[sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,f,g]
 unfold n d2
 ring
lemma pr3_e {A:V3 ι} (ha:Root A) (C D:V2 ι) (K:ℝ) {i j:ι} (h:j ≠ i):
  e3 (pr3 K A C D) i j=
   K*e3 A i j + (n ι-2)*D i j + d2 (rev C) i - C i i - C j i +
   d2 (rev C) j - C i j - C j j:=by
 have f:A i i j=0:=ha.diag _ _ _ (Or.inl rfl)
 have g:A j i j=0:=ha.diag _ _ _ (Or.inr (Or.inl rfl))
 have e (x:ι): (i=x ∨ j=x ∨ j=i) ↔ (x=i ∨ x=j):=by
  rw [eq_comm (a:=i) (b:=x),eq_comm (a:=j) (b:=x)]
  simp [h]
 unfold e3 pr3
 simp only [e]
 rw [skip2 h]
 simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,f,g]
 unfold n d2 rev
 ring
lemma variance3 {A:V3 ι}(hA:Root A)(C D:V2 ι){K:ℝ}(hK:0< K)
  (hs:∀i j,D i j=D j i)
  (hc:∀i j,j≠i→ K*d3 A i j+ (n ι-3)*C i j+d2 C i-C i i+
   d2 D j-D j i-D j j=0)
  (hd:∀i j,j≠i→ K*e3 A i j+ (n ι-2)*D i j+d2 (rev C) i-C i i-C j i+
   d2 (rev C) j-C i j-C j j=0):
  0≤ K*b3 A A+2*b2 (d3 A) C+b2 (e3 A) D:=by
 let G:=pr3 K A C D
 have g:Root G:=pr3_root hA K C D hs
 have u (i j:ι):d3 G i j=0:=by
  by_cases h:j=i
  · exact sum_eq_zero fun k _=> g.diag _ _ _ (Or.inl h)
  rw[pr3_d hA C D K h,hc i j h]
 have v (i j:ι):e3 G i j=0:=by
  by_cases h:j=i
  · exact sum_eq_zero fun k _=> g.diag _ _ _ (Or.inr (Or.inr h))
  rw[pr3_e hA C D K h,hd i j h]
 have t:=positive3 G
 rw[show b3 G G=_ from pr3_b g A C D K,sym3 G A] at t
 simp only[b2,u,v,zero_mul,mul_zero,sum_const_zero,add_zero] at t
 rw[← pr3_b hA A C D K]
 exact nonneg_of_mul_nonneg_right t hK
end MarkTrace
end
section
namespace MarkTrace
open Finset
variable {ι : Type*} [Fintype ι]
lemma b2_affine (Y B:V2 ι) (a b c d e:ℝ):
  b2 Y (fun i j=> a*B i j + b*B j i + c*d2 B i + d*d2 B j + e)=
   a*b2 Y B + b*b2 Y (rev B) + c*b1 (d2 Y) (d2 B) + d*b1 (d2 (rev Y)) (d2 B)
   + e*d1 (d2 Y):=by
 have h (i j:ι):Y i j * (a*B i j + b*B j i + c*d2 B i + d*d2 B j + e)=
   a*(Y i j*B i j) + b*(Y i j*B j i) + c*(Y i j*d2 B i) + d*(Y i j*d2 B j)+e*Y i j:=by ring
 have g: (∑ i,∑ j,Y i j*d2 B j)=∑ j,d2 (rev Y) j * d2 B j:=by
  rw [sum_comm]
  simp only [d2,rev,sum_mul]
 simp only [b2,h,sum_add_distrib,← mul_sum,g,b1,d1,← sum_mul]
 rfl
lemma root_traces {A:V3 ι}(_hA:Root A)
  (hc:∀i j k,A i j k+A j i k+A k i j=0):
  (∀i j,e3 A i j=-d3 A i j-d3 A j i)∧
  (∀i,d2 (rev (d3 A)) i=-d2 (d3 A) i/2)∧ d1 (d2 (d3 A))=0:=by
 have he (i j:ι):e3 A i j=-d3 A i j-d3 A j i:=by
  simp only[e3,d3,← sum_neg_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  linarith[hc i j k]
 have hf (i:ι):d2 (rev (d3 A)) i=-d2 (d3 A) i/2:=by
  have h:d2 (e3 A) i=d2 (rev (d3 A)) i:=by
   simp only[d2,d3,e3,rev]
   rw[sum_comm]
  simp only[d2,he,rev,sum_sub_distrib,sum_neg_distrib] at h
  unfold d2 rev
  linarith
 refine⟨he,hf,?_⟩
 have e:d1 (d2 (rev (d3 A)))=d1 (d2 (d3 A)):=by unfold d1 d2 rev;rw[sum_comm]
 have f (i:ι):2*d2 (rev (d3 A)) i=-d2 (d3 A) i:=by rw[hf];ring
 have h:2*d1 (d2 (rev (d3 A)))=-d1 (d2 (d3 A)):=by simp[d1,mul_sum,f]
 linarith
set_option maxHeartbeats 1200000 in
lemma symThree {A:V3 ι} (hn:8 ≤ n ι) (hA:Root A)
  (hs:∀ i j k,A i j k=A j i k):
  0 ≤ (n ι-2)*(n ι-3)*(n ι-4)*b3 A A -
   3*(n ι-2)*(n ι-3)*b2 (d3 A) (d3 A) +
   3*(n ι-2)*b1 (d2 (d3 A)) (d2 (d3 A)) - d1 (d2 (d3 A))^2:=by
 classical
 let B:=d3 A
 let a:=-(n ι-2)*(n ι-3)
 let b:=n ι-2
 let t:=-d1 (d2 B)/3
 let C i j:=a*B i j + 0*B j i + (b/2)*d2 B i + 0*d2 B j + t
 let D i j:=a*B i j + 0*B j i + b*d2 B i + b*d2 B j + t
 have e:e3 A=B:=by
  funext i j
  exact sum_congr rfl fun k _=> by rw [hs k i j,hA.swap i k j]
 have h (i j:ι):B j i=B i j:=sum_congr rfl fun _ _=> hs j i _
 have hr:rev B=B:=funext fun _=> funext fun _=> h _ _
 have hz (i:ι):B i i=0:=sum_eq_zero fun _ _=> hA.diag _ _ _ (Or.inl rfl)
 have hC (i):d2 C i=a*d2 B i + n ι*((b/2)*d2 B i) + n ι*t:=by
  simp only [C,d2,zero_mul,add_zero,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,n]
  ring
 have hR (i):d2 (rev C) i=a*d2 B i + (b/2)*d1 (d2 B) + n ι*t:=by
  simp only [C,d2,rev,zero_mul,add_zero,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,n,d1]
  rw [show (∑ j,B j i)=∑ j,B i j from sum_congr rfl fun j _=> h i j]
 have hD (i):d2 D i=
   a*d2 B i + n ι*(b*d2 B i) + b*d1 (d2 B) + n ι*t:=by
  simp only [D,d2,zero_mul,add_zero,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,n,d1]
  ring
 have v:=variance3 hA C D (K:=(n ι-2)*(n ι-3)*(n ι-4))
  (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
  (fun i j=> by simp only [D,h i j];ring)
  (fun i j _=> by
   rw [hC,hD]
   simp only [C,D,h i j,hz,a,b,t]
   unfold B
   ring)
  (fun i j _=> by
   rw [e,hR,hR]
   simp only [C,D,h i j,hz,a,b,t]
   ring)
 rw [e,b2_affine,b2_affine] at v
 change 0 ≤ _ at v
 dsimp only [B,a,b,t] at v
 rw [hr] at v
 linarith
set_option maxHeartbeats 1300000 in
lemma skewThree {A:V3 ι} (hn:8 ≤ n ι) (hA:Root A)
  (hc:∀ i j k,A i j k + A j i k + A k i j=0):
  0 ≤ (n ι-1)*(n ι-3)*b3 A A - 2*(2*n ι-5)*b2 (d3 A) (d3 A)
   - 2*(n ι-4)*b2 (d3 A) (rev (d3 A)) + (3/2)*b1 (d2 (d3 A)) (d2 (d3 A)):=by
 classical
 let B:=d3 A
 obtain ⟨he,hr,h0⟩:=root_traces hA hc
 change ∀ i j,e3 A i j=-B i j - B j i at he
 change ∀ i,d2 (rev B) i=-d2 B i / 2 at hr
 change d1 (d2 B)=0 at h0
 let a:=-(n ι-2)
 let b:=n ι-3
 let C i j:=a*B i j + 1*B j i + (1/2)*d2 B i + (-1/2)*d2 B j + 0
 let D i j:=b*(B i j + B j i)
 have hz (i:ι):B i i=0:=sum_eq_zero fun _ _=> hA.diag _ _ _ (Or.inl rfl)
 have hs (i:ι): (∑ j,B j i)=-d2 B i / 2:=hr i
 have hC (i):d2 C i=a*d2 B i + -d2 B i/2 + n ι*((1/2)*d2 B i):=by
  have c: (∑ j,∑ k,B j k)=0:=h0
  simp only [C,d2,one_mul,add_zero,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,hs,c,n]
  ring
 have hR (i):d2 (rev C) i=a*(-d2 B i/2) + d2 B i + n ι*((-1/2)*d2 B i):=by
  have c: (∑ j,∑ k,B j k)=0:=h0
  simp only [C,d2,rev,one_mul,add_zero,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,hs,c,n]
  ring
 have hD (i):d2 D i=b*(d2 B i + -d2 B i / 2):=by
  simp only [D,d2,sum_add_distrib,← mul_sum,hs]
 have v:=variance3 hA C D (K:=(n ι-1)*(n ι-3)) (mul_pos (by linarith) (by linarith))
  (fun i j=> by dsimp [D];ring)
  (fun i j _=> by
   rw [hC,hD]
   simp only [C,D,hz,a,b]
   unfold B
   ring)
  (fun i j _=> by
   rw [he,hR,hR]
   simp only [C,D,hz,a,b]
   ring)
 have w:b1 (d2 (rev B)) (d2 B)=-(1/2)*b1 (d2 B) (d2 B):=by
  rw [b1,b1,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [hr]
  ring
 have x:b2 (e3 A) D=-2*b*(b2 B B + b2 B (rev B)):=by
  have m (i j):e3 A i j * D i j=
    -b*((B i j*B i j + B i j * B j i) + (B j i * B i j + B j i * B j i)):=by
   rw [he]
   dsimp [D]
   ring
  calc
   _=-b*((b2 B B + b2 B (rev B)) + (b2 (rev B) B + b2 (rev B) (rev B))):=by
    simp only [b2,m,rev,← mul_sum,sum_add_distrib]
   _=_:=by rw [flip2' B B,sym2 (rev B) B];ring
 rw [x,b2_affine] at v
 change 0 ≤ (n ι-1)*(n ι-3)*b3 A A + 2 * (a*b2 B B + 1*b2 B (rev B) +
  (1/2)*b1 (d2 B) (d2 B) + (-1/2)*b1 (d2 (rev B)) (d2 B) +
  0*d1 (d2 B)) + -2*b*(b2 B B + b2 B (rev B)) at v
 rw [w] at v
 dsimp only [a,b,B] at v
 linarith
end MarkTrace
end
section
namespace MarkTrace
open Finset
variable {ι : Type*} [Fintype ι]
def collision(i j k l:ι):Prop:=(j=i∨ k=i∨ k=j)∨(l=i∨ l=j∨ l=k)
instance[DecidableEq ι](i j k l:ι):Decidable (collision i j k l):=by
 unfold collision
 infer_instance
structure Block(A:V4 ι):Prop where
 diag:∀i j k l,collision i j k l→ A i j k l=0
 swap:∀i j k l,A i j k l=A j i k l
 turn:∀i j k l,A i j k l=A k l i j
variable {A : V4 ι}
omit[Fintype ι]in
lemma Block.last(hA:Block A)(i j k l):A i j k l=A i j l k:=by
 rw[hA.turn,hA.swap k,hA.turn]
lemma Block.root (hA:Block A):Root (d4 A):=by
 constructor
 ·intro i j k e
  exact sum_eq_zero fun l _=> hA.diag j k i l (by unfold collision;grind)
 ·intro i j k
  exact sum_congr rfl fun l _=> hA.swap j k i l
lemma Block.trace (hA:Block A)(i j):
  d3 (d4 A) j i=d3 (d4 A) i j:=by
 simp only[d4,d3]
 rw[sum_comm]
 apply sum_congr rfl
 intro k _
 apply sum_congr rfl
 intro l _
 exact hA.turn _ _ _ _
lemma shell4' {Y:V4 ι}(_hY:Block Y)(C:V3 ι):
  b4 Y (fun i j k _=> C k i j)=b3 (d4 Y) C:=by
 simp only[b4,b3,d4,sum_mul]
 conv_lhs=>
  arg 2
  ext i
  rw[sum_comm]
 rw[sum_comm]
lemma b4_turn {Y:V4 ι}(hY:Block Y)(B:V4 ι):
  b4 Y (fun i j k l=> B k l i j)=b4 Y B:=by
 unfold b4
 conv_lhs=>
  arg 2
  ext i
  rw[sum_comm]
  arg 2
  ext k
  rw[sum_comm]
 rw[sum_comm]
 apply sum_congr rfl
 intro k _
 rw[sum_comm]
 apply sum_congr rfl
 intro l _
 apply sum_congr rfl
 intro i _
 apply sum_congr rfl
 intro j _
 rw[hY.turn i j k l]
lemma shell4 {Y:V4 ι}(hY:Block Y)(C:V3 ι):
  b4 Y (fun i j k l=> C k i j+C l i j+C i k l+C j k l)=
   4*b3 (d4 Y) C:=by
 have h:b4 Y (fun i j _ l=> C l i j)=b4 Y (fun i j k _=> C k i j):=by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw[sum_comm]
  exact sum_congr rfl fun k _=> sum_congr rfl fun l _=> by rw[hY.last i j l k]
 have w:=shell4' hY C
 have u:=b4_turn hY (fun i j k _=> C k i j)
 have v:=b4_turn hY (fun i j _ l=> C l i j)
 unfold b4 at h w u v ⊢
 simp only[mul_add,sum_add_distrib]
 rw[v,u,h,w]
 ring
variable [DecidableEq ι]
def pr4(K:ℝ)(A:V4 ι)(C:V3 ι):V4 ι:=
 fun i j k l=> if collision i j k l then 0 else K*A i j k l+
  (C k i j+C l i j+C i k l+C j k l)
omit[Fintype ι]in
lemma pr4_block (hA:Block A){C:V3 ι}(hC:∀i j k,C i j k=C i k j)
  (K:ℝ):Block (pr4 K A C):=by
 constructor
 ·intro i j k l h;simp[pr4,h]
 ·intro i j k l
  have e:collision j i k l↔collision i j k l:=by unfold collision;grind
  simp only[pr4,e,hA.swap j i k l,hC k j i,hC l j i]
  split<;> ring
 ·intro i j k l
  have e:collision k l i j↔collision i j k l:=by unfold collision;grind
  simp only[pr4,e,hA.turn k l i j]
  split<;> ring
lemma pr4_b {Y:V4 ι}(hY:Block Y)(A:V4 ι)(C:V3 ι)(K:ℝ):
  b4 Y (pr4 K A C)=K*b4 Y A+4*b3 (d4 Y) C:=by
 rw[← shell4 hY]
 have e (i j k l:ι):Y i j k l*pr4 K A C i j k l=
   K*(Y i j k l*A i j k l)+Y i j k l* (C k i j+C l i j+C i k l+C j k l):=by
  unfold pr4
  split
  · rename_i h;rw[hY.diag _ _ _ _ h];ring
  ring
 simp only[b4,e,sum_add_distrib,← mul_sum]
lemma pr4_d (ha:Block A)(C:V3 ι)(K:ℝ){i j k:ι}
  (h:j≠i)(g:k≠i)(f:k≠j):
  d4 (pr4 K A C) k i j=
   K*d4 A k i j+ (n ι-3)*C k i j+
   (e3 C i j-C i i j-C j i j-C k i j)+
   (d3 C i k-C i k i-C i k j-C i k k)+
   (d3 C j k-C j k i-C j k j-C j k k):=by
 have a:A i j k i=0:=ha.diag _ _ _ _ (Or.inr (Or.inl rfl))
 have b:A i j k j=0:=ha.diag _ _ _ _ (Or.inr (Or.inr (Or.inl rfl)))
 have c:A i j k k=0:=ha.diag _ _ _ _ (Or.inr (Or.inr (Or.inr rfl)))
 simp only[d4,pr4,collision,h,g,f,false_or]
 rw[skip3 h g f]
 simp only[sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,a,b,c]
 unfold n d3 e3
 ring
lemma variance4 (hA:Block A) {C:V3 ι} (hC:∀ i j k,C i j k=C i k j)
  {K:ℝ} (hK:0 < K)
  (hd:∀ i j k,j ≠ i → k ≠ i → k ≠ j → d4 (pr4 K A C) k i j=0):
  0 ≤ K*b4 A A + 4*b3 (d4 A) C:=by
 let G:=pr4 K A C
 have g:Block G:=pr4_block hA hC K
 have u (k i j:ι):d4 G k i j=0:=by
  by_cases e:j=i ∨ k=i ∨ k=j
  · exact sum_eq_zero fun l _=> g.diag _ _ _ _ (Or.inl e)
  exact hd i j k (fun h=> e (Or.inl h)) (fun h=> e (Or.inr (Or.inl h)))
   (fun h=> e (Or.inr (Or.inr h)))
 have t:=positive4 G
 rw [show b4 G G=_ from pr4_b g A C K,sym4 G A] at t
 simp only [b3,u,zero_mul,mul_zero,sum_const_zero,add_zero] at t
 rw [← pr4_b hA A C K]
 exact nonneg_of_mul_nonneg_right t hK
end MarkTrace
end
section
namespace MarkTrace
open Finset
variable {ι : Type*} [Fintype ι] {A : V4 ι} {B : V3 ι}
def tail (B:V3 ι)(a b c d e:ℝ):V3 ι:=fun i j k=>
 a*B i j k+b*(d3 B i j+d3 B i k)+c*d3 B j k+d*d2 (d3 B) i+e
lemma tail_swap (hA:Block A)(a b c d e:ℝ)(i j k:ι):
  tail (d4 A) a b c d e i j k=tail (d4 A) a b c d e i k j:=by
 unfold tail
 rw[hA.root.swap i j k,hA.trace j k]
 ring
lemma tail_d (B:V3 ι)(a b c d e:ℝ)(i j:ι):
  d3 (tail B a b c d e) i j=a*d3 B i j+
   b*(n ι*d3 B i j+d2 (d3 B) i)+c*d2 (d3 B) j+
   n ι*d*d2 (d3 B) i+n ι*e:=by
 simp only[d3,tail,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,n,d2]
 ring
lemma tail_e (hA:Block A)(a b c d e:ℝ)(i j:ι):
  e3 (tail (d4 A) a b c d e) i j=a*e3 (d4 A) i j+
   b*(d2 (d3 (d4 A)) i+d2 (d3 (d4 A)) j)+n ι*c*d3 (d4 A) i j+
   d*d1 (d2 (d3 (d4 A)))+n ι*e:=by
 have s (i:ι):∑k,d3 (d4 A) k i=d2 (d3 (d4 A)) i:=
  sum_congr rfl fun k _=> hA.trace i k
 simp only[e3,tail,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,n,s]
 unfold d1
 ring
lemma tail_b (hB:Root B) (a b c d e:ℝ):
  b3 B (tail B a b c d e)=a*b3 B B +
   2*b*b2 (d3 B) (d3 B) + c*b2 (e3 B) (d3 B) +
   d*b1 (d2 (d3 B)) (d2 (d3 B)) + e*d1 (d2 (d3 B)):=by
 let X i j:=b*d3 B i j + (d/2)*d2 (d3 B) i + (e/2)
 let Y j k:=c*d3 B j k
 have q:b3 B (tail B a b c d e)=
   a*b3 B B + b3 B (fun i j k=> X i j + X i k + Y j k):=by
  have z (i j k:ι):B i j k * tail B a b c d e i j k=
    a*(B i j k * B i j k) + B i j k*(X i j + X i k + Y j k):=by
   simp only [tail,X,Y]
   ring
  simp only [b3,z,sum_add_distrib,← mul_sum]
 rw [q,shell3 hB]
 have f:b2 (d3 B) X=b*b2 (d3 B) (d3 B) + (d/2)*b1 (d2 (d3 B)) (d2 (d3 B)) +
   (e/2)*d1 (d2 (d3 B)):=by
  simpa only [zero_mul,add_zero,X] using b2_affine (d3 B) (d3 B) b 0 (d/2) 0 (e/2)
 have g:b2 (e3 B) Y=c*b2 (e3 B) (d3 B):=by
  simpa only [zero_mul,add_zero,Y] using b2_affine (e3 B) (d3 B) c 0 0 0 0
 rw [f,g]
 ring
set_option maxHeartbeats 1400000 in
lemma tail_proj [DecidableEq ι](hA:Block A)(K a b c d e:ℝ){i j k:ι}
  (h:j≠i)(g:k≠i)(f:k≠j):
  let B:=d4 A
  let L:=d3 B
  let U:=d2 L
  d4 (pr4 K A (tail B a b c d e)) k i j=
   K*B k i j+
   a*((n ι-4)*B k i j-B i j k-B j i k+e3 B i j+L i k+L j k)+
   2*b*((n ι-4)*(L i k+L j k)+U i+U j-2*L i j)+
   2*c*((n ι-3)*L i j+U k-L i k-L j k)+
   d*((n ι-4)*(U i+U j+U k)+d1 U)+4*(n ι-3)*e:=by
 dsimp only
 rw[pr4_d hA _ _ h g f,tail_e hA,tail_d,tail_d]
 have hB:=hA.root
 have x (i j:ι):d4 A i i j=0:=hB.diag _ _ _ (Or.inl rfl)
 have y (i j:ι):d4 A i j i=0:=hB.diag _ _ _ (Or.inr (Or.inl rfl))
 have z (i j:ι):d4 A i j j=0:=hB.diag _ _ _ (Or.inr (Or.inr rfl))
 have q (i:ι):d3 (d4 A) i i=0:=sum_eq_zero fun j _=> x i j
 simp only[tail,x,y,z,q,hA.trace i j,hA.trace j k,hA.trace i k,hB.swap i k j,hB.swap j k i]
 ring
end MarkTrace
end
section
namespace MarkTrace
open Finset
variable {ι : Type*} [Fintype ι] {A : V4 ι}
set_option maxHeartbeats 1200000 in
lemma symFour (hn:8 ≤ n ι) (hA:Block A)
  (hs:∀ i j k,d4 A i j k=d4 A j i k):
  let B:=d4 A
  let L:=d3 B
  let U:=d2 L
  0 ≤ (n ι-3)*(n ι-4)*(n ι-5)*(n ι-6)*b4 A A -
   4*(n ι-3)*(n ι-4)*(n ι-5)*b3 B B +
   6*(n ι-3)*(n ι-4)*b2 L L - 4*(n ι-3)*b1 U U + (d1 U)^2:=by
 classical
 dsimp only
 let K:= (n ι-3)*(n ι-4)*(n ι-5)*(n ι-6)
 let a:=-(n ι-3)*(n ι-4)*(n ι-5)
 let b:= (n ι-3)*(n ι-4)/2
 let d:=-(n ι-3)
 let e:=d1 (d2 (d3 (d4 A)))/4
 have hK:0 < K:=by
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
 have he:e3 (d4 A)=d3 (d4 A):=by
  funext i j
  exact sum_congr rfl fun k _=> by rw [hs k i j,hA.root.swap i k j]
 have hp:=variance4 hA (tail_swap hA a b b d e) hK (by
  intro i j k h g f
  rw [tail_proj hA _ _ _ _ _ _ h g f]
  dsimp only [K,a,b,d,e]
  rw [he,hs i j k,hA.root.swap j i k,hs j k i,hA.root.swap k j i]
  ring)
 rw [tail_b hA.root,he] at hp
 dsimp only [K,a,b,d,e] at hp
 linarith
set_option maxHeartbeats 1200000 in
lemma skewFour (hn:8 ≤ n ι) (hA:Block A)
  (hc:∀ i j k,d4 A i j k + d4 A j i k + d4 A k i j=0):
  let B:=d4 A
  let L:=d3 B
  0 ≤ (n ι-2)*(n ι-3)*b4 A A - 4*(n ι-2)*b3 B B + 12*b2 L L:=by
 classical
 dsimp only
 let K:= (n ι-2)*(n ι-3)
 have hK:0 < K:=mul_pos (by linarith) (by linarith)
 obtain ⟨he,hr,_⟩:=root_traces hA.root hc
 have hx (i j):e3 (d4 A) i j=-2 * d3 (d4 A) i j:=by
  rw [he,hA.trace i j]
  ring
 have hz (i:ι):d2 (d3 (d4 A)) i=0:=by
  have e:rev (d3 (d4 A))=d3 (d4 A):=funext fun _=> funext fun _=> hA.trace _ _
  rw [e] at hr
  linarith [hr i]
 have hp:=variance4 hA (tail_swap hA (-(n ι-2)) (1/2) (-1) 0 0) hK (by
  intro i j k h g f
  rw [tail_proj hA _ _ _ _ _ _ h g f]
  dsimp only [K]
  rw [hx,hz,hz,hz]
  linear_combination (n ι-2)*hc i j k)
 have v:b2 (e3 (d4 A)) (d3 (d4 A))=-2*b2 (d3 (d4 A)) (d3 (d4 A)):=by
  simp only [b2,hx,mul_assoc,← mul_sum]
 rw [tail_b hA.root,v] at hp
 dsimp only [K] at hp
 linarith
end MarkTrace
end
section
namespace MarkTrace
open Finset SliceMoments
variable {ι : Type*} [Fintype ι]
structure Field(ι:Type*)[Fintype ι]where
 c:ℝ
 u:V1 ι
 B:V2 ι
 zero:∑i,u i=0
 hollow:Hollow B
 center:∀i,∑j,B i j=0
namespace Field
variable (F : Field ι)
def U:=∑i,F.u i^2
def R(i:ι):=∑j,F.B i j^2
def S:=∑i,F.R i
def v(i:ι):=∑j,F.B i j*F.u j
def g(i j:ι):=∑k,F.B i k*F.B j k
def graph:ℕ→ℝ
 | 0=> F.c^4
 | 1=> F.c^2*F.U
 | 2=> F.c^2*F.S
 | 3=> F.S*F.U
 | 4=> F.S^2
 | 5=> F.c*∑i,F.u i*F.R i
 | 6=> ∑i,F.v i*F.R i
 | 7=> ∑i,F.u i^2*F.R i
 | 8=> ∑i,F.R i^2
 | 9=> F.c*∑i,F.u i*F.v i
 | 10=> F.c*∑i,∑j,F.B i j*F.g i j
 | 11=> ∑i,∑j,F.u i*F.B i j*F.g i j
 | 12=> ∑i,F.v i^2
 | 13=> ∑i,∑j,F.g i j^2
 | 14=> ∑i,F.u i^2*F.v i
 | 15=> ∑i,∑j,F.B i j^2*F.g i j
 | 16=> F.U^2
 | 17=> F.c*∑i,F.u i^3
 | 18=> F.c*∑i,∑j,F.B i j^3
 | 19=> ∑i,∑j,F.u i*F.B i j^3
 | 20=> ∑i,∑j,F.u i*F.u j*F.B i j^2
 | 21=> ∑i,F.u i^4
 | 22=> ∑i,∑j,F.B i j^4
 | _=> 0
lemma Bdiag(i:ι):F.B i i=0:=F.hollow.diag i
lemma Bsym(i j:ι):F.B j i=F.B i j:=F.hollow.symm j i
lemma gdiag(i:ι):F.g i i=F.R i:=by simp[g,R,sq]
lemma gsym(i j:ι):F.g j i=F.g i j:=by simp only[g,mul_comm]
lemma col(i:ι):∑j,F.B j i=0:=by
 simp only[F.Bsym i,F.center]
lemma vzero:∑i,F.v i=0:=by
 unfold v
 rw[sum_comm]
 simp only[←sum_mul,F.col,zero_mul,sum_const_zero]
lemma gzero(i:ι):∑j,F.g i j=0:=by
 unfold g
 rw[sum_comm]
 simp only[←mul_sum,F.col,mul_zero,sum_const_zero]
lemma v2:∑i,∑j,F.u i*(F.u j*F.g i j)=F.graph 12:=by
 simp only[graph,v,g,←mul_sum]
 exact centeredSquare F.u F.hollow
lemma vR:∑i,∑j,F.u i*(F.B i j*F.R j)=F.graph 6:=by
 rw[sum_comm]
 simp only[graph,v,sum_mul]
 apply sum_congr rfl
 intro i _
 apply sum_congr rfl
 intro j _
 rw[F.Bsym i j]
 ring
def site(x y z t:ℝ):V1 ι:=fun i=> x*(F.c*F.u i)+y*F.u i^2+z*F.v i+t*F.R i
lemma site_sum (x y z t:ℝ):d1 (F.site x y z t)=y*F.U+t*F.S:=by
 simp only[d1,site,sum_add_distrib,←mul_sum,F.zero,F.vzero,mul_zero,zero_add,add_zero,U,S]
lemma site_norm (x y z t:ℝ):
  b1 (F.site x y z t) (F.site x y z t)=
   x^2*F.graph 1 + 2*x*y*F.graph 17 + 2*x*z*F.graph 9 + 2*x*t*F.graph 5 +
   y^2*F.graph 21 + 2*y*z*F.graph 14 + 2*y*t*F.graph 7 + z^2*F.graph 12 +
   2*z*t*F.graph 6 + t^2*F.graph 8:=by
 have e (i:ι):F.site x y z t i * F.site x y z t i=
   x^2*F.c^2*F.u i^2 + 2*x*y*F.c*F.u i^3 + 2*x*z*F.c*(F.u i*F.v i) +
   2*x*t*F.c*(F.u i*F.R i) + y^2*F.u i^4 + 2*y*z*(F.u i^2*F.v i) +
   2*y*t*(F.u i^2*F.R i) + z^2*F.v i^2 + 2*z*t*(F.v i*F.R i) + t^2*F.R i^2:=by
  unfold site
  ring
 simp only [b1,e,sum_add_distrib,← mul_sum,graph,U]
 ring
end Field
end MarkTrace
end
section
namespace MarkTrace
open Finset SliceMoments
variable {ι : Type*} [Fintype ι]
namespace Field
variable (F : Field ι)
def unpair(x y z t a b:ℝ):V2 ι:=fun i j=>
 x*(F.c*F.B i j)+y*(F.u i*F.u j)+z*(F.u i*F.B i j)+t*(F.u j*F.B i j)+
 a*F.g i j+b*F.B i j^2
def unpairMain(x y z t a b:ℝ):V2 ι:=fun i j=>
 x^2*F.c^2*F.B i j^2+2*x*y*F.c*(F.u i*(F.B i j*F.u j))+
 2*x*a*F.c*(F.B i j*F.g i j)+2*x*b*F.c*F.B i j^3+
 y^2*(F.u i^2*F.u j^2)+2*y*a*(F.u i*(F.u j*F.g i j))+
 (2*y*b+2*z*t)*(F.u i*F.u j*F.B i j^2)+a^2*F.g i j^2+
 2*a*b*(F.B i j^2*F.g i j)+b^2*F.B i j^4
def unpairSide(x y a b z:ℝ):V2 ι:=fun i j=>
 z^2*(F.u i^2*F.B i j^2)+2*z*x*F.c*(F.u i*F.B i j^2)+
 2*z*y*(F.u i^2*(F.B i j*F.u j))+2*z*a*(F.u i*F.B i j*F.g i j)+
 2*z*b*(F.u i*F.B i j^3)
lemma main_total (x y z t a b:ℝ):d1 (d2 (F.unpairMain x y z t a b))=
  x^2*F.graph 2+2*x*y*F.graph 9+2*x*a*F.graph 10+2*x*b*F.graph 18+
  y^2*F.graph 16+2*y*a*F.graph 12+(2*y*b+2*z*t)*F.graph 20+
  a^2*F.graph 13+2*a*b*F.graph 15+b^2*F.graph 22:=by
 have e:(∑i,F.u i*∑j,F.u j*F.g i j)=∑i,F.v i^2:=by
  simpa only[graph,←mul_sum]using F.v2
 simp only[d1,d2,unpairMain,sum_add_distrib,←mul_sum,graph,S,R,U,v]
 simp only[v]at e
 rw[e,←sum_mul]
 ring
lemma side_total (x y a b z:ℝ):d1 (d2 (F.unpairSide x y a b z))=
  z^2*F.graph 7+2*z*x*F.graph 5+2*z*y*F.graph 14+2*z*a*F.graph 11+2*z*b*F.graph 19:=by
 simp only[d1,d2,unpairSide,sum_add_distrib,←mul_sum,graph,v,R]
 ring
variable [DecidableEq ι]
def pair (x y z t a b:ℝ):V2 ι:=off (F.unpair x y z t a b)
lemma pair_zero(x y z t a b:ℝ)(i:ι):F.pair x y z t a b i i=0:=by
 simp[pair,off]
lemma pair_swap (x y z t a b:ℝ) (i j:ι):
  F.pair x y z t a b j i=F.pair x y t z a b i j:=by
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
lemma pair_norm (x y z t a b:ℝ):
  b2 (F.pair x y z t a b) (F.pair x y z t a b)=
  x^2*F.graph 2+2*x*y*F.graph 9+2*x*a*F.graph 10+2*x*b*F.graph 18+
  y^2*(F.graph 16-F.graph 21)+2*y*a*(F.graph 12-F.graph 7)+
  (2*y*b+2*z*t)*F.graph 20+a^2*(F.graph 13-F.graph 8)+2*a*b*F.graph 15+b^2*F.graph 22+
  (z^2+t^2)*F.graph 7+2*(z+t)*(x*F.graph 5+y*F.graph 14+a*F.graph 11+b*F.graph 19):=by
 let A:=F.unpairMain x y z t a b
 let H:=F.unpairSide x y a b
 let Q:=F.site 0 y 0 a
 have e (i j:ι):F.pair x y z t a b i j * F.pair x y z t a b i j=
   off (fun i j=> A i j + H z i j + H t j i) i j:=by
  simp only [pair,off,A,H,unpairMain,unpairSide,unpair,F.Bsym i j,F.gsym i j]
  split <;> ring
 have g (i:ι):A i i + H z i i + H t i i=Q i * Q i:=by
  simp only [A,H,Q,unpairMain,unpairSide,site,F.Bdiag,F.gdiag]
  ring
 have u (i:ι):∑ j,F.pair x y z t a b i j * F.pair x y z t a b i j=
   d2 A i + d2 (H z) i + d2 (rev (H t)) i - Q i * Q i:=by
  simp only [e]
  rw [off_sum _ (mem_univ i),g,sum_add_distrib,sum_add_distrib]
  rfl
 have w:d1 (d2 (rev (H t)))=d1 (d2 (H t)):=by unfold d1 d2 rev;rw [sum_comm]
 calc
  _=d1 (d2 A) + d1 (d2 (H z)) + d1 (d2 (rev (H t))) - b1 Q Q:=by
   simp only [b2,u,sum_sub_distrib,sum_add_distrib,d1,b1]
  _=_:=by
   rw [w,F.main_total,F.side_total,F.side_total,F.site_norm]
   ring
end Field
end MarkTrace
end
section
namespace MarkTrace
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def distinct3(X:V3 ι):V3 ι:=fun i j k=> if j=i∨ k=i∨ k=j then 0 else X i j k
lemma restrict3(X:V3 ι)(hX:∀i,X i i i=0):
  (∑i,∑j,∑k,distinct3 X i j k)=
   (∑i,∑j,∑k,X i j k)-(∑i,∑k,X i i k)-
   (∑i,∑j,X i j i)-(∑i,∑j,X i j j):=by
 have e(i j k:ι):distinct3 X i j k=X i j k-
   (if j=i then X i i k else 0)-(if k=i then X i j i else 0)-
   (if k=j then X i j j else 0):=by
  by_cases hj:j=i
  ·subst j
   simp[distinct3,hX]
  by_cases hk:k=i
  ·subst k
   simp[distinct3,hj,Ne.symm hj]
  by_cases h:k=j
  ·subst k
   simp[distinct3,hj]
  simp[distinct3,hj,hk,h]
 simp only[e,sum_sub_distrib,Fintype.sum_ite_eq']
 have f(i:ι):(∑j,∑k,if j=i then X i i k else 0)=∑k,X i i k:=by
  rw[sum_comm]
  simp
 simp only[f]
namespace Field
variable (F : Field ι)
def lift3(x y:ℝ):V3 ι:=
 fun i j k=> x*(F.u i*F.B j k)+y*(F.B i j*F.B i k)
def row3 (x y:ℝ):=distinct3 (F.lift3 x y)
lemma row3_root (x y:ℝ):Root (F.row3 x y):=by
  constructor
  · intro i j k e;simp [row3,distinct3,e]
  · intro i j k
    have e: (j=i ∨ k=i ∨ k=j) ↔ (k=i ∨ j=i ∨ j=k):=by
      rw [eq_comm (a:=k) (b:=j),or_left_comm]
    simp only [row3,distinct3,lift3,e,F.Bsym j k,mul_comm (F.B i j)]
lemma row3_norm (x y:ℝ):
  b3 (F.row3 x y) (F.row3 x y)=
   x^2*(F.graph 3-2*F.graph 7) + 2*x*y*F.graph 11 + y^2*(F.graph 8-F.graph 22):=by
 let P:=F.lift3 x y
 let X:V3 ι:=fun i j k=> P i j k * P i j k
 have h (i:ι):X i i i=0:=by simp [X,P,lift3,F.Bdiag]
 have g:b3 (F.row3 x y) (F.row3 x y)=∑ i,∑ j,∑ k,distinct3 X i j k:=by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  unfold row3 distinct3 X P
  split <;> simp
 have a (i j k):X i j k=x^2*(F.u i^2*F.B j k^2) +
   2*x*y*(F.u i*F.B i j*(F.B i k*F.B j k))+y^2*(F.B i j^2*F.B i k^2):=by
  unfold X P lift3
  ring
 have b (i j):X i i j=x^2*(F.u i^2*F.B i j^2):=by rw [a,F.Bdiag];ring
 have c (i j):X i j i=x^2*(F.u i^2*F.B i j^2):=by rw [a,F.Bdiag,F.Bsym i j];ring
 have d (i j):X i j j=y^2*F.B i j^4:=by rw [a,F.Bdiag];ring
 rw [g,restrict3 _ h]
 have e: (∑ i,∑ j,∑ k,X i j k)=
   x^2*F.graph 3 + 2*x*y*F.graph 11 + y^2*F.graph 8:=by
  simp only [a,sum_add_distrib,← mul_sum,← sum_mul,graph,U,S,R]
  simp only [sq,Field.g]
  ring
 rw [e]
 simp only [b,c,d,← mul_sum,graph,R]
 ring
lemma row3_cross (x y:ℝ):
  b3 (F.row3 x y) (fun i j k=> F.row3 x y j i k)=
   x^2*(F.graph 12-F.graph 7) + 2*x*y*(F.graph 6-F.graph 19) + y^2*F.graph 15:=by
 let P:=F.lift3 x y
 let X:V3 ι:=fun i j k=> P i j k * P j i k
 have h (i:ι):X i i i=0:=by simp [X,P,lift3,F.Bdiag]
 have g:b3 (F.row3 x y) (fun i j k=> F.row3 x y j i k)=∑ i,∑ j,∑ k,distinct3 X i j k:=by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  have e: (i=j ∨ k=j ∨ k=i) ↔ (j=i ∨ k=i ∨ k=j):=by
   rw [eq_comm (a:=i) (b:=j),or_comm (a:=k=j)]
  simp only [row3,distinct3,X,P,e]
  split <;> simp
 have a (i j k):X i j k=x^2*(F.u i*(F.u j*(F.B i k*F.B j k))) +
   x*y*(F.u i*(F.B i j*F.B j k^2)) + x*y*(F.u j*(F.B j i*F.B i k^2)) +
   y^2*(F.B i j^2*(F.B i k*F.B j k)):=by
  simp only [X,P,lift3,F.Bsym i j]
  ring
 have b (i j):X i i j=x^2*(F.u i^2*F.B i j^2):=by rw [a,F.Bdiag];ring
 have c (i j):X i j i=x*y*(F.u i*F.B i j^3):=by rw [a,F.Bdiag,F.Bsym i j];ring
 have d (i j):X i j j=x*y*(F.u j*F.B j i^3):=by rw [a,F.Bdiag,F.Bsym i j];ring
 rw [g,restrict3 _ h]
 have e: (∑ i,∑ j,∑ k,X i j k)=
   x^2*F.graph 12 + 2*x*y*F.graph 6 + y^2*F.graph 15:=by
  simp only [a,sum_add_distrib,← mul_sum]
  have e₂:=F.v2
  have e₃:=F.vR
  have e₄: (∑ i,∑ j,F.u j * (F.B j i * F.R i))=F.graph 6:=by rw [sum_comm];exact F.vR
  simp only [Field.g,R,← mul_sum] at e₂ e₃ e₄
  rw [e₂,e₃,e₄]
  simp only [graph,Field.g]
  ring
 have t: (∑ i,∑ j,F.u j*F.B j i^3)=F.graph 19:=by rw [sum_comm];rfl
 have f: (∑ i,∑ j,X i j j)=x*y*F.graph 19:=by
  simp only [d,← mul_sum]
  rw [t]
 rw [e,f]
 simp only [b,c,← mul_sum,graph,R]
 ring
end Field
end MarkTrace
end
section
namespace MarkTrace.Field
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Field ι)
def row4:V4 ι:=fun i j k l=> if collision i j k l then 0 else F.B i j*F.B k l
lemma row4_block:Block F.row4:=by
 constructor
 ·intro i j k l e;simp[row4,e]
 ·intro i j k l
  have e:collision j i k l↔collision i j k l:=by unfold collision;grind
  simp only[row4,e,F.Bsym i j]
 ·intro i j k l
  have e:collision k l i j↔collision i j k l:=by unfold collision;grind
  simp only[row4,e,mul_comm (F.B i j)]
omit[DecidableEq ι]in
lemma edge_rows:
  ∑i,∑j,F.B i j^2*F.R i=F.graph 8:=by
 simp only[graph,R,←sum_mul,sq]
omit[DecidableEq ι]in
lemma edge_cols:
  ∑i,∑j,F.B i j^2*F.R j=F.graph 8:=by
 rw[sum_comm,←F.edge_rows]
 exact sum_congr rfl fun i _=> sum_congr rfl fun j _=> by rw[F.Bsym i j]
lemma row4_norm:b4 F.row4 F.row4=F.graph 4-4*F.graph 8+2*F.graph 22:=by
 let X:V3 ι:=fun i j k=> F.B i j^2*(F.R k-F.B k i^2-F.B k j^2)
 have hx(i:ι):X i i i=0:=by simp[X,F.Bdiag]
 have m(i j k:ι):∑l,F.row4 i j k l*F.row4 i j k l=distinct3 X i j k:=by
  by_cases e:j=i∨ k=i∨ k=j
  ·simp[row4,collision,e,distinct3]
  obtain⟨h,g,f⟩:j≠i∧ k≠i∧ k≠j:=by grind
  have u(l:ι):F.row4 i j k l*F.row4 i j k l=
    F.B i j^2*(if l=i∨ l=j∨ l=k then 0 else F.B k l^2):=by
   simp only[row4,collision,e,false_or]
   split<;> ring
  simp only[u,←mul_sum,skip3 h g f,F.Bdiag,distinct3,e,if_false]
  dsimp[X,R]
  ring
 have a:(∑i,∑j,∑k,X i j k)=F.graph 4-F.graph 8-F.graph 8:=by
  have z(i:ι):(∑k,F.B k i^2)=F.R i:=by simp only[F.Bsym i,R]
  simp only[X,←mul_sum,sum_sub_distrib,z]
  simp only[mul_sub,sum_sub_distrib]
  rw[F.edge_rows,F.edge_cols]
  simp only[graph,S,R,←sum_mul]
  ring
 have b:(∑i,∑j,X i j i)=F.graph 8-F.graph 22:=by
  have t(i j):X i j i=F.B i j^2*F.R i-F.B i j^4:=by
   simp only[X,F.Bdiag]
   ring
  simp only[t,sum_sub_distrib,F.edge_rows]
  rfl
 have c:(∑i,∑j,X i j j)=F.graph 8-F.graph 22:=by
  have t(i j):X i j j=F.B i j^2*F.R j-F.B i j^4:=by
   simp only[X,F.Bdiag,F.Bsym i j]
   ring
  simp only[t,sum_sub_distrib,F.edge_cols]
  rfl
 simp only[b4,m,restrict3 X hx,a,b,c]
 have z(i k):X i i k=0:=by simp[X,F.Bdiag]
 simp only[z,sum_const_zero]
 ring
lemma row4_cross:
  b4 F.row4 (fun i j k l=> F.row4 i k j l)=
   F.graph 13-2*F.graph 8+F.graph 22:=by
 let X:V3 ι:=fun i j k=> F.B i j*F.B i k*F.g j k-F.B i j^2*F.B i k^2
 have hx (i:ι):X i i i=0:=by simp[X,F.Bdiag]
 have m (i j k:ι):∑l,F.row4 i j k l*F.row4 i k j l=distinct3 X i j k:=by
  have H (l:ι):collision i k j l↔collision i j k l:=by unfold collision;grind
  by_cases e:j=i∨ k=i∨ k=j
  ·simp[row4,collision,e,distinct3]
  obtain⟨h,g,f⟩:j≠i∧ k≠i∧ k≠j:=by grind
  have u (l:ι):F.row4 i j k l*F.row4 i k j l=
    (F.B i j*F.B i k)*(if l=i∨ l=j∨ l=k then 0 else F.B j l*F.B k l):=by
   simp only[row4,H]
   simp only[collision,e,false_or]
   split<;> ring
  simp only[u,←mul_sum,skip3 h g f,F.Bdiag,distinct3,e,if_false,F.Bsym i j,F.Bsym i k]
  dsimp[X,Field.g]
  ring
 have a:(∑i,∑j,∑k,X i j k)=F.graph 13-F.graph 8:=by
  have v:(∑i,∑j,∑k,F.B i j*F.B i k*F.g j k)=F.graph 13:=by
   rw[sum_comm]
   apply sum_congr rfl
   intro j _
   rw[sum_comm]
   apply sum_congr rfl
   intro k _
   rw[←sum_mul]
   have b:(∑i,F.B i j*F.B i k)=F.g j k:=by
    simp only[F.Bsym j,F.Bsym k,Field.g]
   rw[b]
   exact(sq _).symm
  simp only[X,sum_sub_distrib,v,←mul_sum]
  change _-(∑i,∑j,F.B i j^2*F.R i)=_
  rw[F.edge_rows]
 have c:(∑i,∑j,X i j j)=F.graph 8-F.graph 22:=by
  have t (i j):X i j j=F.B i j^2*F.R j-F.B i j^4:=by
   simp only[X,F.gdiag]
   ring
  simp only[t,sum_sub_distrib,F.edge_cols]
  rfl
 simp only[b4,m,restrict3 X hx,a,c]
 have z (i k):X i i k=0:=by simp[X,F.Bdiag]
 have y (i j):X i j i=0:=by simp[X,F.Bdiag]
 simp only[z,y,sum_const_zero]
 ring
end MarkTrace.Field
end
section
namespace MarkTrace
open Finset
variable {ι : Type*} [Fintype ι]
def defect(a b x y z:ℝ):=
 (a*x+b*(y+z))*(a*x+b*(y+z))-(a^2+2*b^2)*(x*x)-(4*a*b+2*b^2)*(x*y)
lemma defect_null(a b x y z:ℝ):
  defect a b x y z+defect a b y z x+defect a b z x y=0:=by
 unfold defect
 ring
lemma ternary (f:V3 ι)(hf:∀i j k,f i j k+f j k i+f k i j=0):
  (∑i,∑j,∑k,f i j k)=0:=by
 have r (u:V3 ι):
   (∑i,∑j,∑k,u i j k)=∑i,∑j,∑k,u j k i:=by
  conv_rhs=> rw[sum_comm]
  exact sum_congr rfl fun _ _=> sum_comm
 have e:(∑i,∑j,∑k,(f i j k+f j k i+f k i j))=0:=by simp[hf]
 simp only[sum_add_distrib]at e
 linarith[r f,r (fun i j k=> f j k i)]
def mix3(a b:ℝ)(X:V3 ι):V3 ι:=
 fun i j k=> a*X i j k+b*(X j i k+X k i j)
lemma mix3_norm {X:V3 ι} (h:Root X) (a b:ℝ):
  b3 (mix3 a b X) (mix3 a b X)= (a^2+2*b^2)*b3 X X +
   (4*a*b+2*b^2)*b3 X (fun i j k=> X j i k):=by
 have e:=ternary (fun i j k=> defect a b (X i j k) (X j i k) (X k i j)) (by
  intro i j k
  rw [h.swap j k i,h.swap k j i,h.swap i k j]
  exact defect_null _ _ _ _ _)
 simp only [defect,sum_sub_distrib,← mul_sum] at e
 unfold b3 mix3
 linarith
omit[Fintype ι]in
lemma mix3_root {X:V3 ι}(h:Root X)(a b:ℝ):Root (mix3 a b X):=by
 constructor
 ·intro i j k e
  rw[mix3,h.diag _ _ _ e,h.diag j i k (by grind),h.diag k i j (by grind)]
  ring
 ·intro i j k
  simp only[mix3,h.swap i j k]
  ring
omit[Fintype ι]in
lemma mix3_sym{X:V3 ι}(h:Root X)(a:ℝ)(i j k:ι):
  mix3 a a X i j k=mix3 a a X j i k:=by
 simp only[mix3,h.swap k i j]
 ring
omit [Fintype ι] in
lemma mix3_cyclic {X:V3 ι} (h:Root X) (a:ℝ) (i j k:ι):
  mix3 (2*a) (-a) X i j k + mix3 (2*a) (-a) X j i k +
  mix3 (2*a) (-a) X k i j=0:=by
 simp only [mix3,h.swap i k j,h.swap j k i,h.swap k j i]
 ring
namespace Field
variable [DecidableEq ι] (F : Field ι)
lemma row3_sum (x y:ℝ)(i j:ι)(h:j≠i):
  d3 (F.row3 x y) i j=-x*(F.u i*F.B i j)-y*F.B i j^2:=by
 simp only[d3,row3,distinct3,h,false_or]
 rw[skip2 h]
 simp only[lift3,sum_add_distrib,← mul_sum,F.center,F.Bdiag,F.Bsym i j]
 ring
lemma row3_other (x y:ℝ) (i j:ι) (h:j ≠ i):
  e3 (F.row3 x y) i j=-x*((F.u i+F.u j)*F.B i j)+y*F.g i j:=by
 have e (k): (i=k ∨ j=k ∨ j=i) ↔ (k=i ∨ k=j):=by
  simp only [eq_comm (a:=i) (b:=k),eq_comm (a:=j) (b:=k),h,or_false]
 simp only [e3,row3,distinct3,e]
 rw [skip2 h]
 have z: (∑ k,F.B k i * F.B k j)=F.g i j:=by simp only [F.Bsym i,F.Bsym j,g]
 simp only [lift3,sum_add_distrib,← mul_sum,← sum_mul,F.zero,F.Bdiag,z]
 ring
lemma mix3_sum (x y a b:ℝ):
    d3 (mix3 a b (F.row3 x y))=
      F.pair 0 0 (-(a+b)*x) (-2*b*x) (b*y) (-(a+b)*y):=by
  funext i j
  by_cases h:j=i
  · subst j
    rw [F.pair_zero]
    exact sum_eq_zero fun k _=> (mix3_root (F.row3_root x y) a b).diag _ _ _ (Or.inl rfl)
  have e:d3 (mix3 a b (F.row3 x y)) i j=
      a*d3 (F.row3 x y) i j + b*(d3 (F.row3 x y) j i + e3 (F.row3 x y) i j):=by
    simp only [d3,e3,mix3,sum_add_distrib,← mul_sum]
  rw [e,F.row3_sum x y i j h,F.row3_sum x y j i (Ne.symm h),F.row3_other x y i j h]
  simp only [pair,SliceMoments.off,unpair,if_neg (Ne.symm h),F.Bsym i j]
  ring
end Field
end MarkTrace
end
section
namespace MarkTrace
open Finset
variable {ι : Type*} [Fintype ι]
def mix4(a b:ℝ)(X:V4 ι):V4 ι:=fun i j k l=>
 a*X i j k l+b*(X i k j l+X i l j k)
lemma mix4_norm {X:V4 ι} (h:Block X) (a b:ℝ):
  b4 (mix4 a b X) (mix4 a b X)= (a^2+2*b^2)*b4 X X +
   (4*a*b+2*b^2)*b4 X (fun i j k l=> X i k j l):=by
 have e: (∑ i,∑ j,∑ k,∑ l,defect a b (X i j k l) (X i k j l) (X i l j k))=0:=by
  apply sum_eq_zero
  intro i _
  exact ternary (fun j k l=> defect a b (X i j k l) (X i k j l) (X i l j k)) (by
   intro j k l
   rw [h.last i k l j,h.last i l k j,h.last i j l k]
   exact defect_null _ _ _ _ _)
 simp only [defect,sum_sub_distrib,← mul_sum] at e
 unfold b4 mix4
 linarith
omit[Fintype ι]in
lemma mix4_block {X:V4 ι}(h:Block X)(a b:ℝ):Block (mix4 a b X):=by
 constructor
 ·intro i j k l e
  have p:collision i k j l:=by unfold collision at*;grind
  have q:collision i l j k:=by unfold collision at*;grind
  rw[mix4,h.diag _ _ _ _ e,h.diag _ _ _ _ p,h.diag _ _ _ _ q]
  ring
 ·intro i j k l
  simp only[mix4,h.swap j i k l,h.turn j k i l,h.turn j l i k]
  ring
 ·intro i j k l
  simp only[mix4,h.turn k l i j,h.swap k i l j,h.swap k j l i,h.turn j k l i,
   h.last i k l j,h.swap l i j k]
namespace Field
variable [DecidableEq ι] (F : Field ι)
lemma row4_sum:
    d4 F.row4=mix3 0 (-1) (F.row3 0 1):=by
  funext k i j
  by_cases e:j=i ∨ k=i ∨ k=j
  · have h:i=k ∨ j=k ∨ j=i:=by grind
    rw [F.row4_block.root.diag k i j h,(mix3_root (F.row3_root 0 1) _ _).diag _ _ _ h]
  obtain ⟨h,g,f⟩:j≠i ∧ k≠i ∧ k≠j:=by grind
  simp only [d4,row4,collision,e,false_or]
  rw [skip3 h g f,← mul_sum,F.center]
  simp only [mix3,row3,distinct3,lift3,h,Ne.symm h,g,f,Ne.symm g,Ne.symm f,false_or,if_false,F.Bdiag,
    F.Bsym i k,F.Bsym j k,F.Bsym i j]
  ring
lemma mix4_sum (a b:ℝ):
  d4 (mix4 a b F.row4)=mix3 (-2*b) (-(a+b)) (F.row3 0 1):=by
 funext k i j
 have e:d4 (mix4 a b F.row4) k i j=
   a*d4 F.row4 k i j + b*(d4 F.row4 j i k + d4 F.row4 i j k):=by
  have h (l):F.row4 i l j k=F.row4 j k i l:=F.row4_block.turn _ _ _ _
  simp only [d4,mix4,h,sum_add_distrib,← mul_sum]
 rw [e,F.row4_sum]
 have s:= (F.row3_root 0 1).swap
 simp only [mix3,s k j i,s i k j,s j k i]
 ring
end Field
end MarkTrace
end
section
namespace MarkTrace
open Finset
namespace Cone
variable (G : ℕ → ℝ)
variable (N : ℝ)
structure Positive:Prop where
 zero:∀x y z,0≤ m0 G x y z
 one:∀x y z t,0≤ s1 G N x y z t
 pair:∀x y z a b,0≤ s2 G N x y z a b
 difference:0≤ t2 G N
 triple:∀x y,0≤ s3 G N x y
 rooted:∀x y,0≤ t3 G N x y
 four:0≤ s4 G N
 cyclic:0≤ t4 G N
end Cone
namespace Field
open Cone
variable {ι : Type*} [Fintype ι] (F : Field ι)
lemma measure0(x y z:ℝ):
  m0 F.graph x y z=(x*F.c^2+y*F.U+z*F.S)^2:=by
 simp only[m0,graph]
 ring
lemma measure1 (x y z t : ℝ) :
    m1 F.graph x y z t = b1 (F.site x y z t) (F.site x y z t) := (F.site_norm ..).symm
variable [DecidableEq ι]
lemma measure2 (x y z t a b : ℝ) :
    m2 F.graph x y z t a b = b2 (F.pair x y z t a b) (F.pair x y z t a b) :=
  (F.pair_norm ..).symm
lemma measure3 (x y a b:ℝ):
  m3 F.graph x y a b=b3 (mix3 a b (F.row3 x y)) (mix3 a b (F.row3 x y)):=by
 rw [mix3_norm (F.row3_root x y),F.row3_norm,F.row3_cross]
 rfl
lemma measure4 (a b:ℝ):
  m4 F.graph a b=b4 (mix4 a b F.row4) (mix4 a b F.row4):=by
 rw [mix4_norm F.row4_block,F.row4_norm,F.row4_cross]
 rfl
lemma pair_cross (x y:ℝ):
  let A:=F.pair 0 0 (-x) (2*x) (-y) (-y)
  let B:=F.pair 0 0 x x (-2*y) (-2*y)
  2*b2 A (rev A)=b2 B B - 2*b2 A A:=by
 intro A B
 have e (i j):B i j=A i j + rev A i j:=by
  simp only [A,B,rev,F.pair_swap 0 0 (-x) (2*x) (-y) (-y) i j]
  simp only [pair,SliceMoments.off,unpair]
  split <;> ring
 have z:b2 B B=b2 A A + b2 A (rev A) + b2 (rev A) A + b2 (rev A) (rev A):=by
  simp only [b2,e,mul_add,add_mul,sum_add_distrib]
  ring
 rw [z,flip2' A A,sym2 (rev A) A]
 ring
end Field
end MarkTrace
end
section
namespace MarkTrace.Field
open Cone
variable {ι : Type*} [Fintype ι] (F : Field ι)
lemma one_pos (hn:8≤ n ι)(x y z t:ℝ):0≤ s1 F.graph (n ι) x y z t:=by
 rw[s1,F.measure1,F.measure0,zero_mul,zero_add,← F.site_sum x y z t]
 exact levelOne _ hn
lemma pair_pos (hn:8 ≤ n ι) (x y z a b:ℝ):0 ≤ s2 F.graph (n ι) x y z a b:=by
 classical
 have h:=symTwo (F.pair x y z z a b) hn (F.pair_zero _ _ _ _ _ _) (fun i j=> F.pair_swap _ _ _ _ _ _ j i)
 rw [F.pair_sum,F.site_sum] at h
 rw [s2,F.measure2,F.measure1,F.measure0,zero_mul,zero_add]
 exact h
lemma diff_pos (hn:8≤ n ι):0≤ t2 F.graph (n ι):=by
 classical
 let A:=F.pair 0 0 1 (-1) 0 0
 have e (i j):A i j=-A j i:=by
  dsimp only[A]
  rw[F.pair_swap 0 0 1 (-1) 0 0 i j]
  simp only[pair,SliceMoments.off,unpair]
  split<;> ring
 have h:=skewTwo A hn (F.pair_zero _ _ _ _ _ _) e
 unfold A at h
 rw[F.pair_sum,neg_zero,sub_self] at h
 rw[t2,F.measure2,F.measure1]
 exact mul_nonneg (by linarith) h
lemma triple_pos (hn:8 ≤ n ι) (x y:ℝ):0 ≤ s3 F.graph (n ι) x y:=by
 classical
 have z:=F.row3_root x y
 have h:=symThree hn (mix3_root z 1 1) (mix3_sym z 1)
 rw [F.mix3_sum,show -(1+1)*x=-2*x by ring,show -(1+1)*y=-2*y by ring,one_mul y,
  F.pair_sum,neg_zero,show -2*y-y=-3*y by ring,F.site_sum] at h
 rw [s3,F.measure3,F.measure2,F.measure1,F.measure0]
 simpa only [one_mul,mul_one,zero_mul,zero_add] using h
lemma rooted_pos (hn:8 ≤ n ι) (x y:ℝ):0 ≤ t3 F.graph (n ι) x y:=by
 classical
 have z:=F.row3_root x y
 have h:=skewThree hn (mix3_root z (2*1) (-1)) (mix3_cyclic z 1)
 rw [mul_one,F.mix3_sum,show -(2+ -1)*x=-x by ring,show -(2+ -1)*y=-y by ring,
  show -2 * -1 * x=2*x by ring,neg_one_mul,F.pair_sum,neg_zero,sub_self] at h
 rw [t3,F.measure3,F.measure2,F.measure2,F.measure1]
 apply mul_nonneg (by linarith)
 have e:=F.pair_cross x y
 dsimp only at e
 linear_combination h - (n ι-4)*e
lemma four_pos (hn:8 ≤ n ι):0 ≤ s4 F.graph (n ι):=by
 classical
 have z:=F.row3_root 0 1
 have h:=symFour hn (mix4_block F.row4_block 1 1) (by
  rw [F.mix4_sum,show (-2:ℝ)*1=-(1+1) by ring]
  exact mix3_sym z _)
 dsimp only at h
 rw [F.mix4_sum,mul_one,show -(1+1:ℝ)=-2 by ring,F.mix3_sum,mul_zero,mul_zero,
  mul_one,show -(-2 + -2:ℝ)*1=4 by ring,F.pair_sum,neg_zero,show (4:ℝ) - -2=6 by ring,
  F.site_sum] at h
 rw [s4,F.measure4,F.measure3,F.measure2,F.measure1,F.measure0]
 simpa only [zero_mul,zero_add] using h
lemma cyclic_pos (hn:8 ≤ n ι):0 ≤ t4 F.graph (n ι):=by
 classical
 have z:=F.row3_root 0 1
 have h:=skewFour hn (mix4_block F.row4_block 2 (-1)) (by
  rw [F.mix4_sum,show -2 * -1= (2:ℝ)*1 by ring,show -(2+ -1:ℝ)=-1 by ring]
  exact mix3_cyclic z 1)
 dsimp only at h
 rw [F.mix4_sum,show -2 * -1= (2:ℝ) by ring,show -(2+ -1:ℝ)=-1 by ring,
  F.mix3_sum,mul_zero,mul_zero,mul_one,show -(2 + -1:ℝ)*1=-1 by ring] at h
 rw [t4,F.measure4,F.measure3,F.measure2]
 exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) h
theorem cone_positive (hn:8≤ n ι):Positive F.graph (n ι):=by
 refine⟨?_,F.one_pos hn,F.pair_pos hn,F.diff_pos hn,F.triple_pos hn,F.rooted_pos hn,
  F.four_pos hn,F.cyclic_pos hn⟩
 intro x y z
 rw[F.measure0]
 exact sq_nonneg _
end MarkTrace.Field
end
section
namespace MarkTrace
open Finset SliceMoments
variable {ι : Type*} [Fintype ι]
namespace Field
variable (F : Field ι)
lemma den_eq(P:ℕ→ℝ):denominator F.graph P=moment2 F.c F.u F.B P^2:=by
 simp only[denominator,moment2,graph,S,U,R]
 ring
lemma num_eq(P T:ℕ→ℝ):numerator F.graph P T=moment4 F.c F.u F.B P T:=by
 have e:(∑i,∑j,F.B i j*F.u i*F.u j)=∑i,F.u i*F.v i:=by
  simp only[v,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring
 have g₀(i:ι):(∑l,F.B i l*F.B i l)=F.R i:=F.gdiag i
 have h:(∑i,∑j,F.u i*F.B i j*(F.R j+F.g i j))=F.graph 6+F.graph 11:=by
  simp only[mul_add,sum_add_distrib,mul_assoc]
  rw[F.vR]
  simp only[graph,mul_assoc]
 unfold numerator moment4
 dsimp only
 rw[e]
 simp only[g₀]
 rw[←h]
 simp only[graph,g,v,R,S,U]
 ring
variable [DecidableEq ι]
theorem raw_graph {k:ℕ}(hk:4≤ k)(hn:8≤ Fintype.card ι):
  let P:=pc (Fintype.card ι) k
  let T:=qc (Fintype.card ι) k
  let Y:=score 0 F.c F.u F.B
  (∑W∈univ.powersetCard k,Y W^2)^2=denominator F.graph P∧
  (∑W∈univ.powersetCard k,Y W^4)=numerator F.graph P T:=by
 dsimp only
 obtain⟨h,g⟩:=raw_moments 0 F.c hk hn F.zero F.hollow F.center
 rw[F.den_eq,F.num_eq,h,g]
 exact⟨rfl,rfl⟩
end Field
end MarkTrace
end
section
namespace MarkTrace
lemma den_avg (N k:ℕ)(G:ℕ→ℝ):
  denominator G (P N k)=denominator G (SliceMoments.pc N k)/(N.choose k:ℝ)^2:=by
 unfold denominator P
 ring
lemma num_avg (N k:ℕ) (G:ℕ → ℝ):
  numerator G (P N k) (T N k)=
   numerator G (SliceMoments.pc N k) (SliceMoments.qc N k) / (N.choose k:ℝ):=by
 unfold numerator P T
 ring
end MarkTrace
end
section
namespace MarkTrace
open Finset SliceGap SliceGap.Chambers OMA.S_mo_506044
variable {N k j l : ℕ} {L : ℝ}
def Guarantee (N k:ℕ) (L:ℝ):Prop:=
 ∀ w:Weight N,quartic (avg (Fin N) k) (SliceGap.score w) ≤
  L * energy (avg (Fin N) k) (SliceGap.score w)^2
theorem Guarantee.reflect (h:Guarantee N k L)(hk:2≤ k)(e:N=k+l):
  Guarantee N l L:=by
 intro w
 obtain⟨z,hz⟩:=reflect_weights hk w
 have q (d:ℕ):avg (Fin N) k (fun W=> SliceGap.score z W^d)=
   avg (Fin N) l (fun W=> SliceGap.score w W^d):=by
  rw[← reflect_avg e]
  apply same_avg
  intro W hW
  rw[hz W hW]
 have r:=h z
 unfold quartic energy at r
 rw[q 2,q 4] at r
 exact r
theorem Guarantee.achieve (h:Guarantee N k L) (hk:k ≤ N)
    {A:Finset (Fin N)} {α β U:ℝ} (hu:0 < U)
    (he:0 < U^2 * moment k 2 (twoClass A α β) / (samples (Fin N) k).card)
    (ht:L * (U^2 * moment k 2 (twoClass A α β) / (samples (Fin N) k).card) ^ 2 ≤
      U^4 * moment k 4 (twoClass A α β) / (samples (Fin N) k).card):
    Conclusion N k:=by
  let a:ℝ:= (samples (Fin N) k).card
  have hp:0 < a:=sample_pos hk
  let z:=twoClass A α β
  have m:0 < moment k 2 z:=by
    change 0 < U^2 * moment k 2 z / a at he
    exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right hp).mp he) (sq_nonneg _)
  refine ⟨A,α,β,m,?_,?_⟩
  · have lower:L / a ≤ moment k 4 z / (moment k 2 z)^2:=by
      change L * (U^2 * moment k 2 z / a)^2 ≤ U^4 * moment k 4 z / a at ht
      field_simp at ht ⊢
      nlinarith
    intro x
    refine le_trans ?_ (mul_le_mul_of_nonneg_right lower (sq_nonneg _))
    have hy:moment k 4 x / a ≤ L * (moment k 2 x / a)^2:=h x
    field_simp at hy ⊢
    exact hy
  · intro d hd
    exact (div_le_iff₀ (sq_pos_of_pos m)).mpr (hd z)
theorem Guarantee.both (h:Guarantee N k L) (hk:2 ≤ k) (hl:k+2 ≤ N)
    (w:Witness N k L):Conclusion N k ∧ Conclusion N (N-k):=by
  obtain ⟨A,a,b,d,h₁,h₂,e,t⟩:=w
  have en:N=k + (N-k):=by omega
  constructor
  · obtain ⟨U,α,β,hu,eq⟩:=shape_direct A hk h₁
    apply h.achieve (by omega) hu (A:=A) (α:=α) (β:=β)
    · rw [← shape_eq eq];exact e
    · rw [← shape_eq eq,← shape_eq eq];exact t
  · obtain ⟨U,α,β,hu,eq⟩:=shape_flip A (show 2 ≤ N-k by omega) h₂
    have q:=reflected_shape_eq en eq
    apply (h.reflect hk en).achieve (by omega) hu (A:=Aᶜ) (α:=α) (β:=β)
    · rw [← q 2];exact e
    · rw [← q 2,← q 4];exact t
end MarkTrace
end
end Part06
namespace Part09
section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4463979642ebcecc1862ce1051a1e6cfe5943de7/reductions/mo-506044.R1.lean#L13-L67
-- Credit: @holoiii. We use only compactness and homogeneity.
open OMA.S_mo_506044
open Finset Filter
namespace SliceSharp
theorem exists_optimizer {ι:Type*} [Fintype ι] (S:Submodule ℝ (ι → ℝ))
    (nonzero:∃ u ∈ S,u ≠ 0):
    ∃ y ∈ S,(∑ i,y i ^ 2)=1 ∧
      (∀ z ∈ S,(∑ i,z i ^ 4) ≤ (∑ i,y i ^ 4) * (∑ i,z i ^ 2) ^ 2):=by
  classical
  let Q (x:ι → ℝ):=∑ i,x i ^ 2
  let P (x:ι → ℝ):=∑ i,x i ^ 4
  let A:Set (ι → ℝ):=(S:Set (ι → ℝ)) ∩ {x | Q x=1}
  have single (x:ι → ℝ) (i:ι):x i ^ 2 ≤ Q x:=
    Finset.single_le_sum (fun j _=> sq_nonneg (x j)) (Finset.mem_univ i)
  have positive (x:ι → ℝ) (hx:x ≠ 0):0 < Q x:=by
    by_contra! neg
    apply hx
    funext i
    have hi:=single x i
    change x i=0
    nlinarith [sq_nonneg (x i)]
  have scale (x:ι → ℝ) (c:ℝ) (p:ℕ):
      (∑ i,(c • x) i ^ p)=c^p * (∑ i,x i ^ p):=by
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]
  have unit (x:ι → ℝ) (hx:x∈S) (hp:0< Q x):(Real.sqrt (Q x))⁻¹ • x ∈ A:=by
    refine ⟨S.smul_mem _ hx,?_⟩
    change (∑ i,((Real.sqrt (Q x))⁻¹ • x) i ^ 2)=1
    rw [scale,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  obtain ⟨u,hu,une⟩:=nonzero
  have ne:A.Nonempty:=⟨_,unit u hu (positive u une)⟩
  have compact:IsCompact A:=by
    apply Metric.isCompact_of_isClosed_isBounded
    · apply S.closed_of_finiteDimensional.inter
      exact isClosed_eq (show Continuous Q by dsimp [Q];fun_prop) continuous_const
    · apply isBounded_iff_forall_norm_le.mpr
      refine ⟨1,fun x hx=> (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i=> ?_)⟩
      have hq:Q x=1:=hx.2
      have hi:=single x i
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> nlinarith [sq_nonneg (x i+1),sq_nonneg (x i-1)]
  obtain ⟨y,hy,extreme⟩:=compact.exists_isMaxOn ne
    (show Continuous P by dsimp [P];fun_prop).continuousOn
  have normy:Q y=1:=hy.2
  have upper (z:ι → ℝ) (hz:z ∈ S):P z ≤ P y * (Q z)^2:=by
    by_cases zer:z=0
    · simp [zer,P,Q]
    have pos:=positive z zer
    have atz:=extreme (unit z hz pos)
    change (∑ i,((Real.sqrt (Q z))⁻¹ • z) i ^ 4) ≤ P y at atz
    rw [scale,inv_pow,show Real.sqrt (Q z)^4=(Q z)^2 by
      rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt pos.le]] at atz
    apply (div_le_iff₀ (sq_pos_of_pos pos)).mp
    simpa [P,div_eq_inv_mul] using atz
  exact ⟨y,hy.1,normy,upper⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4463979642ebcecc1862ce1051a1e6cfe5943de7/reductions/mo-506044.R1.lean#L177-L201
theorem best_weight {v k:ℕ} (hk:2 ≤ k) (hv:k ≤ v):
  ∃ w:Finset (Fin v) → ℝ,moment k 2 w=1 ∧
   ∀ a:Finset (Fin v) → ℝ,moment k 4 a ≤ moment k 4 w * (moment k 2 a)^2:=by
 classical
 let S:=↥((univ:Finset (Finset (Fin v))).filter (fun W=> W.card=k))
 let F (a:Finset (Fin v) → ℝ) (W:S):=∑ e ∈ W.val.powersetCard 2,a e
 let I:(Finset (Fin v) → ℝ) →ₗ[ℝ] (S → ℝ):=
  {toFun:=F
   map_add':=by intro a b;ext;simp [F,sum_add_distrib]
   map_smul':=by intro r a;ext;simp [F,Finset.mul_sum]}
 have sets:(univ:Finset (Finset (Fin v))).filter (fun W=> W.card=k)=
   (univ:Finset (Fin v)).powersetCard k:=by ext;simp
 have moment_eq (p:ℕ) (w:Finset (Fin v) → ℝ):
   moment k p w=∑ W:S,(F w W)^p:=by
  unfold moment
  rw [← sets]
  exact (Finset.sum_attach _ _).symm
 have range_nonzero:∃ y ∈ LinearMap.range I,y ≠ 0:=by
  obtain ⟨W,-,hW⟩:=Finset.exists_subset_card_eq (s:=(univ:Finset (Fin v))) (n:=k)
   (by simpa using hv)
  let X:S:=⟨W,by simp [hW]⟩
  refine ⟨I (fun _=> 1),⟨_,rfl⟩,?_⟩
  intro eq
  have he:=congrFun eq X
  have hp:0 < Nat.choose W.card 2:=Nat.choose_pos (hW ▸ hk)
  change (∑ e ∈ W.powersetCard 2,(1:ℝ))=0 at he
  simp [Nat.ne_of_gt hp] at he
 obtain ⟨y,⟨w,rfl⟩,hy,hmax⟩:=exists_optimizer _ range_nonzero
 refine ⟨w,(moment_eq 2 w).trans hy,fun a=> ?_⟩
 rw [moment_eq,moment_eq,moment_eq]
 exact hmax (I a) ⟨a,rfl⟩
end SliceSharp
end
end Part09
namespace EqualSlice
section
open Finset Part06.MarkTrace
structure Signs(N:ℕ)where
 e:Fin N→ℝ
 zero:∑i,e i=0
 unit:∀i,e i^2=1
namespace Signs
variable {N:ℕ} (s:Signs N) (z:ℝ)
def mat(i j:Fin N):ℝ:=
 z*(((N:ℝ)-1)*s.e i*s.e j+1-if i=j then(N:ℝ)else 0)
lemma diag (i:Fin N):s.mat z i i=0:=by
 simp only[mat,if_true,mul_assoc ((N:ℝ)-1),←sq,s.unit]
 ring
lemma symm (i j:Fin N):s.mat z i j=s.mat z j i:=by
 unfold mat
 by_cases h:i=j
 ·rw[h]
 rw[if_neg h,if_neg (Ne.symm h)]
 ring
lemma apply_row(i:Fin N)(u:Fin N→ℝ):
  ∑j,s.mat z i j*u j=
  z*(((N:ℝ)-1)*s.e i*(∑j,s.e j*u j)+(∑j,u j)-N*u i):=by
 have e(j:Fin N):s.mat z i j*u j=
   z*(((N:ℝ)-1)*s.e i*(s.e j*u j)+u j-if i=j then(N:ℝ)*u j else 0):=by
  unfold mat
  split<;> ring
 simp only[e,←mul_sum,sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,if_true]
lemma center (i:Fin N):∑j,s.mat z i j=0:=by
 simpa[s.zero]using s.apply_row z i (fun _=>1)
lemma acts(i:Fin N):
  ∑j,s.mat z i j*s.e j=N*(N-2:ℝ)*z*s.e i:=by
 rw[s.apply_row]
 simp only[←sq,s.unit,s.zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 ring
def field (c a:ℝ):Part06.MarkTrace.Field (Fin N):=
 ⟨c,fun i=> a*s.e i,s.mat z,by rw[←mul_sum,s.zero,mul_zero],
  ⟨s.diag z,s.symm z⟩,s.center z⟩
variable (c a:ℝ)
lemma norm_u:((s.field z c a)).U=N*a^2:=by
 simp[Part06.MarkTrace.Field.U,field,mul_pow,s.unit]
lemma act_u (i:Fin N): ((s.field z c a)).v i=N*(N-2:ℝ)*z*(a*s.e i):=by
 change ∑j,s.mat z i j* (a*s.e j)=_
 simp only[mul_left_comm (s.mat z i _) a,← mul_sum,s.acts]
 ring
lemma gram (i j:Fin N):
    ((s.field z c a)).g i j=N*(N-3:ℝ)*z*s.mat z i j +
      N*(N-2:ℝ)*z^2*((if i=j then (N:ℝ) else 0)-1):=by
  change ∑ k,s.mat z i k * s.mat z j k=_
  rw [s.apply_row z i (s.mat z j),s.center]
  simp only [mul_comm (s.e _) (s.mat z j _),s.acts]
  unfold mat
  by_cases h:i=j
  · rw [h,if_pos rfl]
    ring
  rw [if_neg (Ne.symm h),if_neg h]
  ring
lemma norm_row(i:Fin N):((s.field z c a)).R i=N*(N-1:ℝ)*(N-2:ℝ)*z^2:=by
 rw[←((s.field z c a)).gdiag,s.gram,s.diag,if_pos rfl]
 ring
lemma norm_b:((s.field z c a)).S=(N:ℝ)^2*(N-1:ℝ)*(N-2:ℝ)*z^2:=by
 simp only[Part06.MarkTrace.Field.S,norm_row,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 ring
lemma square(i j:Fin N):s.mat z i j^2=
  2*z*s.mat z i j+N*(N-2:ℝ)*z^2*(if i=j then 0 else 1):=by
 by_cases h:i=j
 ·rw[h,s.diag,if_pos rfl]
  ring
 have e:=s.unit i
 have f:=s.unit j
 simp only[mat,if_neg h]
 linear_combination z^2*((N:ℝ)-1)^2*((s.e j)^2*e+f)
end Signs
end
end EqualSlice
/-!
Use compactness and homogeneity from @holoiii's optimizer argument,
as in the middle-region proof. Convert its maximum of sums into
a maximum for means.
-/
section
namespace EqualSlice
open Finset Part06.MarkTrace Part06.SliceGap OMA.S_mo_506044
variable {N k:ℕ}
theorem maximum_avg (hk:2≤ k) (hn:k≤ N):
    ∃ (w:Weight N) (L:ℝ),
      Guarantee N k L ∧ 0 < energy (avg (Fin N) k) (score w) ∧
        L * energy (avg (Fin N) k) (score w)^2=quartic (avg (Fin N) k) (score w):=by
  obtain ⟨w,e,u⟩:=Part09.SliceSharp.best_weight hk hn
  let m:ℝ:= (samples (Fin N) k).card
  have hp:0 < m:=sample_pos hn
  refine ⟨w,m*moment k 4 w,?_,?_,?_⟩
  · intro y
    change moment k 4 y / m ≤ m*moment k 4 w*(moment k 2 y / m)^2
    field_simp
    nlinarith only [u y]
  · change 0 < moment k 2 w / m
    rw [e]
    positivity
  · change m*moment k 4 w * (moment k 2 w / m)^2=moment k 4 w / m
    rw [e]
    field_simp
theorem pull (w:Weight N)(k:ℕ)(hn:3≤ N):
  ∃F:Part06.MarkTrace.Field (Fin N),
  ∀W:Finset (Fin N),W.card=k→
   score w W=Part06.SliceMoments.score 0 F.c F.u F.B W:=by
 obtain⟨c,u,B,hu,hB,hb,hw⟩:=
  Part06.SliceMoments.lift_score w k (by simpa using hn)
 exact⟨⟨c,u,B,hu,hB,hb⟩,hw⟩
end EqualSlice
end
section
namespace EqualSlice
open Finset Part06.MarkTrace Part06.SliceGap
variable {N k:ℕ}
def spin (A:Finset (Fin N))(i:Fin N):ℝ:=(if i∈A then 2 else 0)-1
lemma spin_sum (A W:Finset (Fin N)):
  ∑i∈W,spin A i=2*((W∩A).card:ℝ)-W.card:=by
 simp only[spin,sum_sub_distrib,←sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]
 ring
def splitSigns (A:Finset (Fin N))(e:N=2*A.card):Signs N where
 e:=spin A
 zero:=by
  rw[spin_sum,univ_inter,card_univ,Fintype.card_fin,sub_eq_zero]
  exact_mod_cast e.symm
 unit i:=by by_cases h:i∈A<;> norm_num[spin,h]
def fval(n k c a z x:ℝ):=
 c+2*a*(2*x-k)+4*z*((n-1)*(2*x-k)^2+k^2-n*k)
theorem eval_shape (A:Finset (Fin N))(e:N=2*A.card)(c a z:ℝ)
  (W:Finset (Fin N))(hw:W.card=k):
  let F:=(splitSigns A e).field z c a
  Part06.SliceMoments.score 0 F.c F.u F.B W=fval N k c a z (W∩A).card:=by
 intro F
 have q (i:Fin N)(hi:i∈W):∑j∈W,F.B i j=
   z*(((N:ℝ)-1)*spin A i*(2*((W∩A).card:ℝ)-k)+k-N):=by
  change∑j∈W,z*(((N:ℝ)-1)*spin A i*spin A j+1-if i=j then(N:ℝ)else 0)=_
  simp only[←mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
   sum_ite_eq,if_pos hi,spin_sum,hw,mul_one]
 have uq:∑i∈W,F.u i=a*(2*((W∩A).card:ℝ)-k):=by
  change∑i∈W,a*spin A i=_
  rw[←mul_sum,spin_sum,hw]
 have b:∑i∈W,∑j∈W,F.B i j=
   z*(((N:ℝ)-1)*(2*((W∩A).card:ℝ)-k)^2+(k:ℝ)^2-N*k):=by
  rw[sum_congr rfl q]
  simp only[←mul_sum,sum_sub_distrib,sum_add_distrib,←sum_mul,spin_sum,
   sum_const,nsmul_eq_mul,hw]
  ring
 simp only[Part06.SliceMoments.score,Pi.add_apply,Part06.SliceMoments.L_zero,
  Part06.SliceMoments.Q_zero,Pi.smul_apply,Pi.one_apply,smul_eq_mul,
  uq,b,show F.c=c from rfl,fval]
 ring
theorem quadratic (n m c a z d:ℝ):
  ∃r s t:ℝ,∀x:ℝ,fval n m c a z (x+d)=raw r s t x:=by
 refine⟨fval n m c a z d,fval n m c a z (1+d)-fval n m c a z d,
  16*z*(n-1),?_⟩
 intro x
 unfold fval raw
 ring
theorem witness_at {c a z d L:ℝ} (h:k+d>1) (hc:0≤ c) (ha:0≤ a) (hz:0≤ z)
  (A:Finset (Fin N)) (e:A.card=k)
  (p:0 < energy (avg (Fin N) k)
   (fun W=> fval (2*(k+d)) (k+d) c a z (((W∩A).card:ℝ)+d)))
  (q:L * energy (avg (Fin N) k)
   (fun W=> fval (2*(k+d)) (k+d) c a z (((W∩A).card:ℝ)+d))^2 ≤
   quartic (avg (Fin N) k)
   (fun W=> fval (2*(k+d)) (k+d) c a z (((W∩A).card:ℝ)+d))):
  Chambers.Witness N k L:=by
 obtain ⟨r,s,t,b⟩:=quadratic (2*(k+d)) (k+d) c a z d
 have hn:0 < k+d:=by linarith
 have hp:0 < raw r s t k:=by
  rw [← b,show fval (2*(k+d)) (k+d) c a z (k+d)=
    c+2*a*(k+d)+8*z*(k+d)^2*(k+d-1) by unfold fval;ring]
  have hg:0 < k+d-1:=by linarith
  by_cases hc':0 < c
  · positivity
  by_cases ha':0 < a
  · positivity
  by_cases hz':0 < z
  · positivity
  have ec:c=0:=by linarith
  have ea:a=0:=by linarith
  have ez:z=0:=by linarith
  simp [energy,fval,ec,ea,ez,show (fun _:Finset (Fin N)=> (0:ℝ))=0 from rfl] at p
 simp only [b] at p q
 exact ⟨A,r,s,t,hp,by rw [e];exact hp,p,q⟩
end EqualSlice
end
section
namespace EqualSlice.Signs
open Finset Part06.MarkTrace
variable {N:ℕ} (s:Signs N) (z c a:ℝ)
lemma eval_g(i:Fin N)(w:Fin N→ℝ):
  ∑j,w j*((s.field z c a)).g i j=
   N*(N-3:ℝ)*z*(∑j,w j*((s.field z c a)).B i j)+
   N*(N-2:ℝ)*z^2*(N*w i-∑j,w j):=by
 have e(j:Fin N):w j*((s.field z c a)).g i j=
   N*(N-3:ℝ)*z*(w j*((s.field z c a)).B i j)+
   N*(N-2:ℝ)*z^2*((if i=j then(N:ℝ)*w j else 0)-w j):=by
  rw[s.gram]
  change _=_*(w j*s.mat z i j)+_
  split<;> ring
 simp only[e,sum_add_distrib,←mul_sum,sum_sub_distrib,sum_ite_eq,mem_univ,if_true]
lemma eval_sq(i:Fin N)(w:Fin N→ℝ):
  ∑j,w j*((s.field z c a)).B i j^2=
   2*z*(∑j,w j*((s.field z c a)).B i j)+N*(N-2:ℝ)*z^2*((∑j,w j)-w i):=by
 have e(j:Fin N):w j*((s.field z c a)).B i j^2=
   2*z*(w j*((s.field z c a)).B i j)+
   N*(N-2:ℝ)*z^2*(w j-(if i=j then w j else 0)):=by
  change w j*s.mat z i j^2=_*(w j*s.mat z i j)+_
  rw[s.square]
  split<;> ring
 simp only[e,sum_add_distrib,←mul_sum,sum_sub_distrib,sum_ite_eq,mem_univ,if_true]
lemma bg(i:Fin N):
  ∑j,((s.field z c a)).B i j*((s.field z c a)).g i j=N*(N-3:ℝ)*z*((s.field z c a)).R i:=by
 rw[s.eval_g,((s.field z c a)).Bdiag,((s.field z c a)).center]
 simp only[←sq,Part06.MarkTrace.Field.R,mul_zero,sub_self,add_zero]
lemma gg (i:Fin N):
  ∑ j, ((s.field z c a)).g i j^2= (N:ℝ)^2*((N:ℝ)^2-5*(N:ℝ)+7)*z^2*((s.field z c a)).R i:=by
 simp only [sq (((s.field z c a)).g i _)]
 rw [s.eval_g,((s.field z c a)).gdiag,((s.field z c a)).gzero]
 simp only [mul_comm (((s.field z c a)).g i _) (((s.field z c a)).B i _),s.bg]
 ring
lemma edge3 (i:Fin N):
  ∑j,((s.field z c a)).B i j^3=2*z*((s.field z c a)).R i:=by
 have b:=s.eval_sq z c a i (((s.field z c a)).B i)
 rw[((s.field z c a)).center,((s.field z c a)).Bdiag]at b
 simp only[←sq,←pow_succ',sub_self,mul_zero,add_zero]at b
 exact b
lemma edge4 (i:Fin N):
  ∑j,((s.field z c a)).B i j^4=(N*(N-2:ℝ)+4)*z^2*((s.field z c a)).R i:=by
 have e:=s.eval_sq z c a i (fun j=>((s.field z c a)).B i j^2)
 simp only[←pow_add,←pow_succ,s.edge3,((s.field z c a)).Bdiag]at e
 rw[e]
 unfold Part06.MarkTrace.Field.R
 ring
lemma bbg (i:Fin N):
  ∑ j, ((s.field z c a)).B i j^2*((s.field z c a)).g i j=N*(N-4:ℝ)*z^2*((s.field z c a)).R i:=by
 simp only [mul_comm (((s.field z c a)).B i _^2) (((s.field z c a)).g i _)]
 rw [s.eval_sq,((s.field z c a)).gdiag,((s.field z c a)).gzero]
 simp only [mul_comm (((s.field z c a)).g i _) (((s.field z c a)).B i _),s.bg]
 ring
end EqualSlice.Signs
end
open Part06.MarkTrace Part06.MarkTrace.Cone
namespace EqualSlice
section
variable {G:ℕ → ℝ} {n:ℝ}
def plus(n:ℝ)(G:ℕ→ℝ):=(n-2)*(G 7+G 20)-G 12
def minus(n:ℝ)(G:ℕ→ℝ):=n*(G 7-G 20)-G 12
def hook(n:ℝ)(G:ℕ→ℝ):=(n-1)*(n-3)*G 3-n*(n-2)*G 7+
 n*G 20-(n^2-4*n+2)*G 12
def spread(n:ℝ)(G:ℕ→ℝ):=n*G 8-G 4
def fork(n:ℝ)(G:ℕ→ℝ):=n*(G 8-G 22)-(n+1)*G 15-G 13
def triangle(n:ℝ)(G:ℕ→ℝ):=
 (n-2)*(n-3)*((n-3)*G 8-n*G 22+2*(n-2)*G 15-G 13)+9*(n-2)*G 8-3*G 4
def cross(n:ℝ)(G:ℕ→ℝ):=
 (n-2)*(n-3)*(G 4-G 13-2*G 8+G 22)-4*(n-2)*(G 8-G 22-G 15)+
 2*(G 13-G 8+2*G 15+G 22)
set_option maxHeartbeats 1800000 in
theorem seven (h:Positive G n) (hn:8 ≤ n):
    0 ≤ plus n G ∧ 0 ≤ minus n G ∧ 0 ≤ hook n G ∧
    0 ≤ spread n G ∧ 0 ≤ fork n G ∧ 0 ≤ triangle n G ∧ 0 ≤ cross n G:=by
  have h7:0 < n-7:=by linarith
  have h6:0 < n-6:=by linarith
  have h5:0 < n-5:=by linarith
  have h3:0 < n-3:=by linarith
  have h1:0 < n-1:=by linarith
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · have e:s2 G n 0 0 1 0 0=2*(n-1)*plus n G:=by
      unfold s2 m2 m1 m0 plus
      ring
    exact nonneg_of_mul_nonneg_right (e ▸ h.pair 0 0 1 0 0) (by positivity)
  · have e:t2 G n=2*(n-3)*minus n G:=by
      unfold t2 m2 m1 minus
      ring
    exact nonneg_of_mul_nonneg_right (e ▸ h.difference) (by positivity)
  · have e:t3 G n 1 0=6*(n-5)*hook n G:=by
      unfold t3 m3 m2 m1 hook
      ring
    exact nonneg_of_mul_nonneg_right (e ▸ h.rooted 1 0) (by positivity)
  · have e:s1 G n 0 0 0 1=spread n G:=by
      unfold s1 m0 m1 spread
      ring
    exact e ▸ h.one 0 0 0 1
  · have e:t3 G n 0 1=6*(n-5)*(n-3)*fork n G:=by
      unfold t3 m3 m2 m1 fork
      ring
    exact nonneg_of_mul_nonneg_right (e ▸ h.rooted 0 1) (by positivity)
  · have e:s3 G n 0 1=3*triangle n G:=by
      unfold s3 m3 m2 m1 m0 triangle
      ring
    exact nonneg_of_mul_nonneg_right (e ▸ h.triple 0 1) (by positivity)
  · have e:t4 G n=6*(n-6)*(n-7)*cross n G:=by
      unfold t4 m4 m3 m2 cross
      ring
    exact nonneg_of_mul_nonneg_right (e ▸ h.cyclic) (by positivity)
theorem linear(h:Positive G n):G 16≤ n*G 21:=by
 have z:=h.one 0 1 0 0
 unfold s1 m1 m0 at z
 linarith only[z]
end
end EqualSlice
open Part06.MarkTrace Part06.MarkTrace.Cone
namespace EqualSlice
section
variable {G : ℕ → ℝ} {n : ℝ}
def mx(n:ℝ)(G:ℕ→ℝ):=
 (n-4)*(G 3+4*G 12)-4*(n-2)*G 7-8*G 20
def mm(n:ℝ):=5*n^3-33*n^2+48*n-16
def fx(n:ℝ)(G:ℕ→ℝ):=
 3*(n-4)*(n-6)*(G 4+4*G 13)-24*(n-4)^2*G 8+
 8*(n^2-6*n+20)*G 22-96*(n-4)*G 15
def fm(n:ℝ):=15*n^5-213*n^4+986*n^3-1752*n^2+1248*n-320
def px(n:ℝ)(G:ℕ→ℝ):=
 (n-1)*(n-2)*((n-4)^2*(G 13-G 8)-4*(n-4)*G 15+4*G 22)
  -2*(n-1)*(n-2)^2*G 8+(n-2)^2*G 4
def pm(n:ℝ):=(n-2)*(n^2-5*n+2)
set_option maxHeartbeats 1200000 in
theorem mixed (h:Positive G n)(hn:8≤ n):
  n*(n-1)*mx n G≤ mm n*G 3:=by
 obtain⟨a,b,c,_⟩:=seven h hn
 let x:=n-8
 have hx:0≤ x:=sub_nonneg.mpr hn
 have h1:0< n-1:=by linarith
 have h2:0< n-2:=by linarith
 have h3:0< n-3:=by linarith
 have hl:0<2*n-1:=by linarith
 have id: (n-3)*(n-1)*(mm n*G 3-n*(n-1)*mx n G)=
   2*n*(n-2)*(2*n-1)*(n-3)*plus n G+
   2*(n-2)*(n-1)*(2*x^2+21*x+48)*minus n G+
   4*(x^3+17*x^2+91*x+148)*hook n G:=by
  unfold mm mx plus minus hook x
  ring
 apply sub_nonneg.mp
 apply nonneg_of_mul_nonneg_right _ (mul_pos h3 h1)
 rw[id]
 positivity
set_option maxHeartbeats 1500000 in
theorem fourth (h:Positive G n)(hn:8≤ n):
  n^2*(n-1)*fx n G≤ fm n*G 4:=by
 obtain⟨_,_,_,a,b,c,d⟩:=seven h hn
 let x:=n-8
 have hx:0≤ x:=sub_nonneg.mpr hn
 have h2:0< n-2:=by linarith
 have h3:0< n-3:=by linarith
 have hl:0<5*n-8:=by linarith
 have id:3*(n-3)*(fm n*G 4-n^2*(n-1)*fx n G)=
   12*(n-2)^3*(7*x^2+60*x+62)*spread n G+
   8*n*(n-2)*(5*x^3+64*x^2+232*x+200)*fork n G+
   4*n^2*(5*n-8)*triangle n G+
   12*n*(3*x^3+40*x^2+148*x+120)*cross n G:=by
  unfold fm fx spread fork triangle cross x
  ring
 apply sub_nonneg.mp
 apply nonneg_of_mul_nonneg_right _ (mul_pos (show(0:ℝ)<3 by norm_num) h3)
 rw[id]
 positivity
set_option maxHeartbeats 1500000 in
theorem projected (h:Positive G n)(hn:8≤ n):
  n^2*px n G≤ (pm n)^2*G 4:=by
 obtain⟨_,_,_,a,b,c,d⟩:=seven h hn
 let x:=n-8
 have hx:0≤ x:=sub_nonneg.mpr hn
 have h2:0< n-2:=by linarith
 have h3:0< n-3:=by linarith
 have id:3*(n-3)*((pm n)^2*G 4-n^2*px n G)=
   3*(n-2)^4*(2*x^2+22*x+51)*spread n G+
   2*n*(n-2)^3*(x^2+10*x+22)*fork n G+
   n^2*(n-2)^2*triangle n G+
   3*n*(n-2)*(x^3+16*x^2+80*x+124)*cross n G:=by
  unfold pm px spread fork triangle cross x
  ring
 apply sub_nonneg.mp
 apply nonneg_of_mul_nonneg_right _ (mul_pos (show(0:ℝ)<3 by norm_num) h3)
 rw[id]
 positivity
end
end EqualSlice
open Part06.MarkTrace Part06.MarkTrace.Cone
namespace EqualSlice
section
variable {G : ℕ → ℝ} {n : ℝ}
theorem two_blocks (h:Positive G n) (hn:8 ≤ n):0 ≤ G 2 ∧ 0 ≤ G 16 ∧ 0 ≤ G 4:=by
  constructor
  · have b:=h.pair 1 0 0 0 0
    simp [s2,m2,m1,m0] at b
    exact nonneg_of_mul_nonneg_right b (mul_pos (by linarith) (by linarith))
  exact ⟨by simpa [m0] using h.zero 0 1 0,by simpa [m0] using h.zero 0 0 1⟩
set_option maxHeartbeats 1000000 in
theorem cauchy (h:Positive G n)(hn:8≤ n):
  (n-1)*G 9^2≤ (n-2)*G 2*G 16:=by
 let r:= (n-1)*(n-2)
 have hl:0< n-1:=by linarith
 have hr:0< n-2:=by linarith
 have p (x:ℝ):0≤ r*G 2*(x*x)+2*r*G 9*x+(n-2)^2*G 16:=by
  have q:=h.pair x 1 0 0 0
  unfold s2 m2 m1 m0 at q
  unfold r
  linear_combination q+ (n-1)* (linear h)
 have d:=discrim_le_zero p
 unfold discrim r at d
 apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hl hr) hr)
 linear_combination d/4
def third(n:ℝ)(G:ℕ→ℝ):=(n-4)*G 10-2*G 18
set_option maxHeartbeats 1000000 in
theorem cube (h:Positive G n) (hn:8 ≤ n):
  (n-1)*(n-2)*n^2*(third n G)^2 ≤ G 2*(pm n)^2*G 4:=by
 let r:= (n-1)*(n-2)
 have hr:0 < r:=mul_pos (by linarith) (by linarith)
 have p (x:ℝ):0 ≤ r*G 2*(x*x)+2*r*third n G*x+px n G:=by
  have q:=h.pair x 0 0 (n-4) (-2)
  unfold s2 m2 m1 m0 at q
  unfold third px r
  linear_combination q
 have d:=discrim_le_zero p
 unfold discrim at d
 have v:= (two_blocks h hn).1
 have u:r*(third n G)^2 ≤ G 2*px n G:=by
  apply le_of_mul_le_mul_left _ hr
  linear_combination d/4
 calc
  _=n^2*(r*(third n G)^2):=by unfold r;ring
  _ ≤ n^2*(G 2*px n G):=mul_le_mul_of_nonneg_left u (sq_nonneg _)
  _=G 2*(n^2*px n G):=by ring
  _ ≤ G 2*((pm n)^2*G 4):=mul_le_mul_of_nonneg_left (projected h hn) v
  _=_:=by ring
end
end EqualSlice
section
namespace Part06.MarkTrace
open Finset Part06.SliceGap Part06.SliceGap.Chambers OMA.S_mo_506044
variable {N k j : ℕ} {L:ℝ}
def pSafe (N k j:ℕ):=if 4≤ k then P N k j else P N (N-k) j
def tSafe (N k j:ℕ):=if 4≤ k then T N k j else-T N (N-k) j
def safeGap (N k:ℕ) (L:ℝ) (G:ℕ → ℝ):=
 L * denominator G (pSafe N k) - numerator G (pSafe N k) (tSafe N k)
def flipU (F:Field (Fin N)):Field (Fin N):=
 ⟨F.c,fun i=>-F.u i,F.B,by rw[sum_neg_distrib,F.zero,neg_zero],F.hollow,F.center⟩
set_option maxHeartbeats 1700000 in
theorem flip_gap (F:Field (Fin N))(hk:k<4):
  safeGap N k L F.graph=axisGap N (N-k) L (flipU F).graph:=by
 unfold safeGap axisGap denominator numerator
 have eu: (flipU F).U=F.U:=by simp[Field.U,flipU]
 have ev (i:Fin N): (flipU F).v i=-F.v i:=by simp[Field.v,flipU,mul_neg]
 have er: (flipU F).R=F.R:=rfl
 have es: (flipU F).S=F.S:=rfl
 have eg: (flipU F).g=F.g:=rfl
 simp only[pSafe,tSafe,if_neg (not_le.mpr hk),Field.graph,eu,ev,er,es,eg]
 simp only[flipU,neg_mul,mul_neg,neg_neg,neg_sq,(show ∀x:ℝ, (-x)^3=-(x^3) by intro x;ring),sum_neg_distrib]
 ring
open Part06.SliceMoments in
theorem flip_score (F:Field (Fin N))(W:Finset (Fin N)):
  SliceMoments.score 0 (flipU F).c (flipU F).u (flipU F).B Wᶜ=
   SliceMoments.score 0 F.c F.u F.B W:=by
 rw[score_stable 0 (1/2) _ (flipU F).zero (flipU F).hollow (flipU F).center,
  score_stable 0 (1/2) _ F.zero F.hollow F.center]
 have ex (i:Fin N):X (1/2) i Wᶜ=-X (1/2) i W:=by
  by_cases h:i∈W<;> norm_num[X,h]
 simp only[SliceMoments.score,flipU,SliceMoments.Q,SliceMoments.L,Pi.add_apply,Pi.mul_apply,
  Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,ex,mul_neg,neg_mul,
  neg_neg,sum_neg_distrib]
theorem core_raw (hk:4≤ k) (hn:8≤ N) (F:Field (Fin N)) (L:ℝ):
  axisGap N k L F.graph=
   L*energy (avg (Fin N) k) (SliceMoments.score 0 F.c F.u F.B)^2 -
    quartic (avg (Fin N) k) (SliceMoments.score 0 F.c F.u F.B):=by
 obtain ⟨a,b⟩:=F.raw_graph hk (by simpa using hn)
 rw [Fintype.card_fin] at a b
 rw [axisGap,den_avg,num_avg,← a,← b]
 let f:=SliceMoments.score 0 F.c F.u F.B
 change _=L*((∑ W ∈ samples (Fin N) k,f W ^ 2) /
  ((samples (Fin N) k).card:ℝ))^2 - (∑ W ∈ samples (Fin N) k,f W ^ 4) /
  ((samples (Fin N) k).card:ℝ)
 rw [div_pow]
 simp only [samples,card_powersetCard,card_univ,Fintype.card_fin,f]
theorem safe_raw (hk:3 ≤ k) (hn:8 ≤ N) (F:Field (Fin N)) (L:ℝ):
    safeGap N k L F.graph=
      L*energy (avg (Fin N) k) (SliceMoments.score 0 F.c F.u F.B)^2 -
        quartic (avg (Fin N) k) (SliceMoments.score 0 F.c F.u F.B):=by
  by_cases h:4 ≤ k
  · rw [← core_raw h hn]
    simp only [safeGap,axisGap,denominator,numerator,pSafe,tSafe,if_pos h]
  rw [flip_gap F (by omega),core_raw (by omega) hn]
  have eq:=reflect_avg (k:=k) (l:=N-k) (n:=N) (by omega)
  unfold energy quartic
  rw [← eq,← eq]
  simp only [flip_score]
theorem safe_guarantee (hk:3 ≤ k) (hn:8 ≤ N)
  (bound:∀ F:Field (Fin N),0 ≤ safeGap N k L F.graph):Guarantee N k L:=by
 intro w
 have hn':8 ≤ Fintype.card (Fin N):=by simpa using hn
 obtain ⟨c,u,B,hu,hB,hb,hw⟩:=SliceMoments.lift_score w k (by omega)
 let F:Field (Fin N):= ⟨c,u,B,hu,hB,hb⟩
 have p (d:ℕ):
   avg (Fin N) k (fun W=> SliceGap.score w W ^ d)=
   avg (Fin N) k (fun W=> SliceMoments.score 0 F.c F.u F.B W ^ d):=by
  apply same_avg
  intro W hW
  exact congrArg (fun x:ℝ=> x^d) (hw W hW)
 have b:=bound F
 rw [safe_raw hk hn,sub_nonneg] at b
 unfold quartic energy
 rw [p 2,p 4]
 exact b
end Part06.MarkTrace
end
section
namespace Part06.MarkTrace
variable {N k j : ℕ}
lemma downL {m r:ℕ}(h:0< m)(a:0< r):
  (m:ℝ)*((m-1).choose (r-1):ℝ)=(m.choose r:ℝ)*r:=by
 obtain⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
 obtain⟨u,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt a)
 exact_mod_cast Nat.add_one_mul_choose_eq t u
lemma downR {m r:ℕ}(h:0< m)(a:r≤ m):
  (m:ℝ)*((m-1).choose r:ℝ)=(m.choose r:ℝ)*(m-r:ℝ):=by
 obtain⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
 rw[mul_comm,←Nat.cast_sub a]
 exact_mod_cast Nat.choose_mul_succ_eq t r
lemma cut_twice {m r:ℕ} (h:2 ≤ m) (a:0 < r) (b:r ≤ m):
  ((m-2).choose (r-1):ℝ)*(m:ℝ)*(m-1:ℝ)=
   (m.choose r:ℝ)*r*(m-r:ℝ):=by
 have e:=downR (m:=m-1) (r:=r-1) (by omega) (by omega)
 rw [show m-1-1=m-2 by omega,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one] at e
 linear_combination (m:ℝ) * e + ((m:ℝ)-r) * downL (show 0 < m by omega) a
theorem core_step (hk:4≤ k) (hn:k+3≤ N) (hN:8≤ N) (hj:j≤3):
  P N k (j+1) * (N-2*(j:ℝ)) * (N-2*(j:ℝ)-1)=
   P N k j * 4 * ((k:ℝ)-j) * ((N:ℝ)-k-j):=by
 have e:=cut_twice (m:=N-2*j) (r:=k-j) (by omega) (by omega) (by omega)
 rw [show N-2*j-2=N-2*(j+1) by omega,show k-j-1=k-(j+1) by omega,
   Nat.cast_sub (show 2*j≤ N by omega),Nat.cast_sub (show j≤ k by omega),
   Nat.cast_mul,Nat.cast_ofNat] at e
 unfold P SliceMoments.pc
 rw [pow_succ]
 linear_combination (4^j/(N.choose k:ℝ))*4 * e
theorem core_t (hk:4≤ k) (hn:k+3≤ N) (hN:8≤ N) (hj:j≤3):
  T N k j * (N-2*(j:ℝ))=P N k j * (2*(k:ℝ)-N):=by
 have a:=downL (m:=N-2*j) (r:=k-j) (by omega) (by omega)
 have b:=downR (m:=N-2*j) (r:=k-j) (by omega) (by omega)
 rw [show k-j-1=k-1-j by omega] at a
 rw [show N-2*j-1=N-1-2*j by omega,Nat.cast_sub (show 2*j≤ N by omega),
   Nat.cast_sub (show j≤ k by omega),Nat.cast_mul,Nat.cast_ofNat] at a b
 unfold T P SliceMoments.pc SliceMoments.qc
 linear_combination (4^j/(N.choose k:ℝ))*(a-b)
theorem safe_zero (_hk:3≤ k)(hn:k+3≤ N):pSafe N k 0=1:=by
 have a:(N.choose k:ℝ)≠0:=by exact_mod_cast(Nat.choose_pos (by omega:k≤ N)).ne'
 simp[pSafe,P,SliceMoments.pc,Nat.choose_symm (show k≤ N by omega),div_self a]
theorem safe_local (hk:3≤ k) (hn:k+3≤ N) (hN:8≤ N) (hj:j≤3):
    pSafe N k (j+1) * (N-2*(j:ℝ)) * (N-2*(j:ℝ)-1)=
      pSafe N k j * 4 * ((k:ℝ)-j) * ((N:ℝ)-k-j) ∧
    tSafe N k j * (N-2*(j:ℝ))=pSafe N k j * (2*(k:ℝ)-N):=by
  by_cases h:4 ≤ k
  · simp only [pSafe,tSafe,if_pos h]
    exact ⟨core_step h hn hN hj,core_t h hn hN hj⟩
  simp only [pSafe,tSafe,if_neg h]
  have a:=core_step (show 4≤ N-k by omega) (by omega) hN hj
  have b:=core_t (show 4≤ N-k by omega) (by omega) hN hj
  rw [Nat.cast_sub (by omega)] at a b
  constructor
  · linear_combination a
  · linear_combination -b
theorem safe_step (hk:3≤ k)(hn:k+3≤ N)(hN:8≤ N)(hj:j≤3):
  pSafe N k (j+1)=pSafe N k j*(4*((k:ℝ)/N-j*(1/(N:ℝ)))*(1-j*(1/(N:ℝ))-(k:ℝ)/N))/
   ((1-2*(j:ℝ)*(1/(N:ℝ)))*(1-(2*(j:ℝ)+1)*(1/(N:ℝ)))):=by
 have a:=(safe_local hk hn hN hj).1
 have hp:0<(N:ℝ):=by exact_mod_cast(by omega:0< N)
 have u:2*(j:ℝ)+1< N:=by exact_mod_cast(by omega:2*j+1< N)
 have p:0<1-2*(j:ℝ)*(1/(N:ℝ)):=by field_simp;linarith
 have q:0<1-(2*(j:ℝ)+1)*(1/(N:ℝ)):=by field_simp;linarith
 apply(eq_div_iff (mul_pos p q).ne').mpr
 field_simp
 linear_combination a
theorem safe_t(hk:3≤ k)(hn:k+3≤ N)(hN:8≤ N)(hj:j≤3):
  tSafe N k j=-(1-2*((k:ℝ)/N))*pSafe N k j/(1-2*(j:ℝ)*(1/(N:ℝ))):=by
 have a:=(safe_local hk hn hN hj).2
 have hp:0<(N:ℝ):=by exact_mod_cast(by omega:0< N)
 have u:2*(j:ℝ)< N:=by exact_mod_cast(by omega:2*j< N)
 have p:0<1-2*(j:ℝ)*(1/(N:ℝ)):=by field_simp;linarith
 apply(eq_div_iff p.ne').mpr
 field_simp
 linear_combination a
end Part06.MarkTrace
end
open Part06.MarkTrace Part06.MarkTrace.Cone
namespace EqualSlice
section
variable {G : ℕ → ℝ} {n : ℝ}
structure Moments(n:ℝ)(P T:ℕ→ℝ)(p q r:ℝ):Prop where
 odd1:T 1=0
 odd2:T 2=0
 odd3:T 3=0
 p1:P 1=(n-3)*p
 p2:P 2=(n-2)*p
 q2:P 2=(n-5)*q
 q3:P 3=(n-4)*q
 r2:P 2=(n-5)*(n-7)*r
 r3:P 3=(n-4)*(n-7)*r
 r4:P 4=(n-4)*(n-6)*r
section
variable {P T : ℕ → ℝ} {p q r : ℝ}
set_option maxHeartbeats 1200000 in
theorem collect_num(h:Moments n P T p q r)(G:ℕ→ℝ):
  numerator G P T=
  (P 0*G 0+6*P 1*G 1+12*P 2*G 2+3*P 2*G 16)
  -2*n*p*G 21+24*P 2*G 9+32*q*third n G+12*q*mx n G+4*r*fx n G:=by
 unfold numerator mx fx third
 rw[h.odd1,h.odd2,h.odd3]
 linear_combination(4*G 21)*h.p1-(6*G 21)*h.p2+
  (64*G 18+96*(G 7+G 20))*h.q2+
  (32*G 10-64*G 18+12*G 3+48*G 12-144*G 7-96*G 20)*h.q3+
  (128*G 22)*h.r2+(192*G 8-384*G 22+384*G 15)*h.r3+
  (12*G 4+48*G 13-288*G 8+288*G 22-384*G 15)*h.r4
end
section
variable {N k : ℕ}
open Part06.MarkTrace
theorem middle_ratio (hk:4 ≤ k) (hn:N=2*k) (j:ℕ) (hj:j ≤ 3):
    T N k j=0 ∧
    P N k j * (N-2*(j:ℝ))=P N k (j+1)*(N-2*(j:ℝ)-1):=by
  have eq: (N:ℝ)=2*k:=by exact_mod_cast hn
  have pos:0 < (N:ℝ)-2*j:=by
    exact sub_pos.mpr (by exact_mod_cast (show 2*j< N by omega))
  have h:=core_t hk (show k+3 ≤ N by omega) (by omega) hj
  have e:=core_step hk (show k+3 ≤ N by omega) (by omega) hj
  constructor
  · apply mul_right_cancel₀ pos.ne'
    rw [h,eq,sub_self,mul_zero,zero_mul]
  · apply mul_right_cancel₀ pos.ne'
    rw [eq] at e ⊢
    linear_combination -e
theorem balanced_moments (hk:4 ≤ k) (hn:N=2*k):
    ∃ p q r:ℝ,0≤ p ∧ 0≤ q ∧ 0≤ r ∧ 0≤ P N k 2 ∧ Moments N (P N k) (T N k) p q r:=by
  obtain ⟨a,u⟩:=middle_ratio hk hn 1 (by decide)
  obtain ⟨b,v⟩:=middle_ratio hk hn 2 (by decide)
  obtain ⟨c,w⟩:=middle_ratio hk hn 3 (by decide)
  norm_num at u v w
  have pos:8 ≤ (N:ℝ):=by exact_mod_cast (show 8≤ N by omega)
  have x:0 < (N:ℝ)-2:=by linarith
  have y:0 < (N:ℝ)-4:=by linarith
  have z:0 < (N:ℝ)-6:=by linarith
  have nn (j:ℕ):0 ≤ P N k j:=by unfold Part06.MarkTrace.P Part06.SliceMoments.pc;positivity
  refine ⟨P N k 2 / (N-2:ℝ),P N k 3 / (N-4:ℝ),P N k 4 / ((N-4:ℝ)*(N-6:ℝ)),
    div_nonneg (nn _) x.le,div_nonneg (nn _) y.le,div_nonneg (nn _) (mul_pos y z).le,nn _,
    a,b,c,?_,?_,?_,?_,?_,?_,?_⟩
  · field_simp
    linarith only [u]
  · exact (mul_div_cancel₀ _ x.ne').symm
  · field_simp
    linarith only [v]
  · exact (mul_div_cancel₀ _ y.ne').symm
  · field_simp
    linear_combination ((N:ℝ)-6)*v + ((N:ℝ)-5)*w
  · field_simp
    linarith only [w]
  · exact (mul_div_cancel₀ _ (mul_pos y z).ne').symm
end
end
end EqualSlice
open Part06.MarkTrace Part06.MarkTrace.Cone
namespace EqualSlice
section
variable {G : ℕ → ℝ} {n : ℝ}
structure Tight(n:ℝ)(G:ℕ→ℝ):Prop where
 lin:n*G 21=G 16
 cp:0≤ G 9
 cs:(n-1)*G 9^2=(n-2)*G 2*G 16
 tp:0≤ third n G
 ts:(n-1)*(n-2)*n^2*(third n G)^2=G 2*(pm n)^2*G 4
 mc:n*(n-1)*mx n G=mm n*G 3
 fq:n^2*(n-1)*fx n G=fm n*G 4
structure Fixed(G H:ℕ→ℝ):Prop where
 c:G 0=H 0
 u:G 1=H 1
 b:G 2=H 2
 ub:G 3=H 3
 bb:G 4=H 4
 uu:G 16=H 16
theorem Fixed.den{H:ℕ→ℝ}(a:Fixed G H)(p:ℕ→ℝ):
  denominator G p=denominator H p:=by
 rw[denominator,denominator,a.c,a.u,a.b,a.ub,a.bb,a.uu]
theorem compare {H:ℕ → ℝ} (h:Positive G n) (hn:8 ≤ n) (a:Fixed G H) (b:Tight n H):
    H 21 ≤ G 21 ∧ G 9 ≤ H 9 ∧ third n G ≤ third n H ∧
    mx n G ≤ mx n H ∧ fx n G ≤ fx n H:=by
  have n0:0 < n:=by linarith
  have n1:0 < n-1:=by linarith
  have n2:0 < n-2:=by linarith
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ n0
    rw [b.lin,← a.uu]
    exact linear h
  · apply le_of_sq_le_sq _ b.cp
    apply le_of_mul_le_mul_left _ n1
    rw [b.cs,← a.b,← a.uu]
    exact cauchy h hn
  · apply le_of_sq_le_sq _ b.tp
    apply le_of_mul_le_mul_left _ (mul_pos (mul_pos n1 n2) (pow_pos n0 2))
    rw [b.ts,← a.b,← a.bb]
    exact cube h hn
  · apply le_of_mul_le_mul_left _ (mul_pos n0 n1)
    rw [b.mc,← a.ub]
    exact mixed h hn
  · apply le_of_mul_le_mul_left _ (mul_pos (pow_pos n0 2) n1)
    rw [b.fq,← a.bb]
    exact fourth h hn
theorem better {N k:ℕ} (hk:4 ≤ k) (hn:N=2*k)
  {H:ℕ → ℝ} (h:Positive G N) (a:Fixed G H) (b:Tight N H):
  numerator G (P N k) (T N k) ≤ numerator H (P N k) (T N k):=by
 have r8:8 ≤ (N:ℝ):=by exact_mod_cast (show 8≤ N by omega)
 obtain ⟨hl,hc,ht,hm,hf⟩:=compare h r8 a b
 obtain ⟨p,q,r,hp,hq,hr,h2,e⟩:=balanced_moments hk hn
 rw [collect_num e,collect_num e,a.c,a.u,a.b,a.uu]
 gcongr
end
end EqualSlice
section
namespace EqualSlice.Signs
open Finset Part06.MarkTrace
variable {N:ℕ} (s:Signs N) (z c a:ℝ)
lemma site_square(i:Fin N):((s.field z c a)).u i^2=a^2:=by
 simp[field,mul_pow,s.unit]
lemma site_product(i:Fin N):((s.field z c a)).u i*((s.field z c a)).v i=N*(N-2:ℝ)*z*a^2:=by
 rw[s.act_u]
 change a*s.e i*(_*(a*s.e i))=_
 linear_combination((N:ℝ)*((N:ℝ)-2)*z*a^2)*s.unit i
lemma site_act_sq(i:Fin N):((s.field z c a)).v i^2=(N*(N-2:ℝ)*z)^2*a^2:=by
 rw[s.act_u,mul_pow,mul_pow a,s.unit,mul_one]
lemma site4(i:Fin N):((s.field z c a)).u i^4=a^4:=by
 rw[show 4=2*2 by rfl,pow_mul,pow_mul,s.site_square]
lemma site_coupling (i:Fin N):∑ j, ((s.field z c a)).u i * ((s.field z c a)).u j * ((s.field z c a)).B i j^2=
  N*(N-2:ℝ)*z^2*a^2:=by
 simp only [mul_assoc (((s.field z c a)).u i),← mul_sum]
 rw [s.eval_sq,((s.field z c a)).zero]
 have ei:∑ j, ((s.field z c a)).u j * ((s.field z c a)).B i j= ((s.field z c a)).v i:=by
  simp only [Part06.MarkTrace.Field.v,mul_comm (((s.field z c a)).u _) (((s.field z c a)).B i _)]
 rw [ei]
 linear_combination 2*z*s.site_product z c a i -
  (N:ℝ)*((N:ℝ)-2)*z^2*s.site_square z c a i
lemma third_eq:
  third (N:ℝ) ((s.field z c a)).graph=pm N*c*z*((N:ℝ)^2*(N-1:ℝ)*(N-2:ℝ)*z^2):=by
 simp only [third,Part06.MarkTrace.Field.graph,bg,edge3,norm_row,sum_const,
  card_univ,Fintype.card_fin,nsmul_eq_mul,show ((s.field z c a)).c=c from rfl]
 unfold pm
 ring
set_option maxHeartbeats 2200000 in
theorem tight (hn:8≤(N:ℝ))(hc:0≤ c)(hz:0≤ z):Tight N ((s.field z c a)).graph:=by
 have h1:0≤(N:ℝ)-1:=by linarith
 have h2:0≤(N:ℝ)-2:=by linarith
 have h3:0≤(N:ℝ)^2-5*N+2:=by nlinarith
 refine⟨?_,?_,?_,?_,?_,?_,?_⟩
 ·simp only[Part06.MarkTrace.Field.graph,site4,norm_u,sum_const,card_univ,Fintype.card_fin,
   nsmul_eq_mul]
  ring
 ·simp only[Part06.MarkTrace.Field.graph,site_product,sum_const,card_univ,Fintype.card_fin,
   nsmul_eq_mul,show((s.field z c a)).c=c from rfl]
  positivity
 ·simp only[Part06.MarkTrace.Field.graph,site_product,norm_b,norm_u,
   sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring
 ·rw[s.third_eq]
  unfold pm
  positivity
 ·rw[s.third_eq]
  simp only[Part06.MarkTrace.Field.graph,norm_b,show((s.field z c a)).c=c from rfl]
  ring
 ·simp only[mx,mm,Part06.MarkTrace.Field.graph,site_coupling,site_act_sq,
   site_square,norm_b,norm_row,norm_u,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring
 ·simp only[fx,fm,Part06.MarkTrace.Field.graph,gg,bbg,edge4,norm_b,norm_row,
   sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring
end EqualSlice.Signs
end
section
namespace EqualSlice
open Finset Part06.MarkTrace Part06.SliceGap
variable {N k:ℕ}
def momentF (k d:ℕ)(F:Part06.MarkTrace.Field (Fin N)):=
 avg (Fin N) k (fun W=> Part06.SliceMoments.score 0 F.c F.u F.B W^d)
theorem subs (hk:4 ≤ k) (hn:N=2*k) (F:Part06.MarkTrace.Field (Fin N)):
  (momentF k 2 F)^2=denominator F.graph (P N k) ∧
  momentF k 4 F=numerator F.graph (P N k) (T N k):=by
 have a:=core_raw hk (by omega:8≤ N) F 0
 have b:=core_raw hk (by omega:8≤ N) F 1
 unfold axisGap energy quartic at a b
 unfold momentF
 constructor <;> linarith only [a,b]
lemma match_base {D E:Part06.MarkTrace.Field (Fin N)}
  (hc:E.c=|D.c|)(hu:E.U=D.U)(hb:E.S=D.S):Fixed D.graph E.graph:=by
 constructor<;> simp only[Part06.MarkTrace.Field.graph,hc,hu,hb,sq_abs]
 rw[show 4=2*2 by rfl,pow_mul,pow_mul,sq_abs]
theorem replace (hk:4≤ k) (hn:N=2*k) (F:Part06.MarkTrace.Field (Fin N)) (s:Signs N):
    ∃ c a z:ℝ,0 ≤ c ∧ 0 ≤ a ∧ 0 ≤ z ∧ (F.u=0 → a=0) ∧
      momentF k 2 F=momentF k 2 (s.field z c a) ∧
      momentF k 4 F ≤ momentF k 4 (s.field z c a):=by
  have hn8:8 ≤ (N:ℝ):=by exact_mod_cast (show 8≤ N by omega)
  have h0:0 < (N:ℝ):=by linarith
  let r:= (N:ℝ)^2*(N-1:ℝ)*(N-2:ℝ)
  have hr:0 < r:=mul_pos (mul_pos (pow_pos h0 2) (by linarith)) (by linarith)
  have hu:0≤ F.U:=sum_nonneg fun _ _=> sq_nonneg _
  have hb:0≤ F.S:=sum_nonneg fun _ _=> sum_nonneg fun _ _=> sq_nonneg _
  let c:=|F.c|
  let a:=Real.sqrt (F.U/N)
  let z:=Real.sqrt (F.S/r)
  let E:=s.field z c a
  have hc:0 ≤ c:=abs_nonneg _
  have hz:0 ≤ z:=Real.sqrt_nonneg _
  have he:Fixed F.graph E.graph:=by
    apply match_base (D:=F) (E:=E) rfl
    · rw [show E=s.field z c a from rfl,s.norm_u,show a^2=F.U/N from
        Real.sq_sqrt (div_nonneg hu h0.le),mul_div_cancel₀ _ h0.ne']
    · rw [show E=s.field z c a from rfl,s.norm_b,show z^2=F.S/r from
        Real.sq_sqrt (div_nonneg hb hr.le)]
      exact mul_div_cancel₀ _ hr.ne'
  have hpos:Cone.Positive F.graph N:=by
    have p:8 ≤ Part06.MarkTrace.n (Fin N):=by simpa [Part06.MarkTrace.n] using hn8
    simpa only [Part06.MarkTrace.n,Fintype.card_fin] using F.cone_positive p
  refine ⟨c,a,z,hc,Real.sqrt_nonneg _,hz,?_,?_,?_⟩
  · intro h
    simp [a,Part06.MarkTrace.Field.U,h]
  · have t:= (subs hk hn F).1.trans ((he.den _).trans (subs hk hn E).1.symm)
    have m (D:Part06.MarkTrace.Field (Fin N)):0 ≤ momentF k 2 D:=
      div_nonneg (sum_nonneg fun _ _=> sq_nonneg _) (by positivity)
    exact (sq_eq_sq₀ (m F) (m E)).mp t
  · rw [(subs hk hn F).2,(subs hk hn _).2]
    exact better hk hn hpos he (s.tight z c a hn8 hc hz)
end EqualSlice
end
section
namespace EqualSlice
open Finset Part06.MarkTrace Part06.SliceGap
variable {N k V m:ℕ}
theorem transport (hk:2≤ k) (hn:k+2≤ N) (hm:4 ≤ m) (hv:V=2*m)
  (w:Weight N) {L:ℝ} (b:Guarantee N k L)
  (u:0 < energy (avg (Fin N) k) (score w))
  (v:L * energy (avg (Fin N) k) (score w)^2=quartic (avg (Fin N) k) (score w))
  (A:Finset (Fin N)) (hA:A.card=k) (d:ℝ) (ed:(m:ℝ)=k+d)
  (s:Signs V) (F:Part06.MarkTrace.Field (Fin V))
  (x:∀ i:ℕ,avg (Fin N) k (fun W=> score w W ^ i)=momentF m i F)
  (y:∀ c a z:ℝ, (F.u=0 → a=0) → ∀ i:ℕ,
   momentF m i (s.field z c a)=
    avg (Fin N) k (fun W=> fval V m c a z (((W∩A).card:ℝ)+d)^i)):
  Conclusion N k ∧ Conclusion N (N-k):=by
 obtain ⟨c,a,z,hc,ha,hz,h0,e,g⟩:=replace hm hv F s
 have hx:1 < (k:ℝ)+d:=by rw [← ed];exact_mod_cast (by omega:1 < m)
 have ey:(V:ℝ)=2*(k+d):=by rw [← ed];exact_mod_cast hv
 have t:=y c a z h0
 rw [ey,ed] at t
 unfold energy at u v
 unfold quartic at v
 rw [x 2,e,t 2] at u v
 rw [x 4] at v
 rw [t 4] at g
 exact b.both hk hn (witness_at hx hc ha hz A hA u (v.le.trans g))
theorem even (hk:4≤ k) (hn:N=2*k):
    Conclusion N k ∧ Conclusion N (N-k):=by
  obtain ⟨w,L,b,u,v⟩:=maximum_avg (show 2≤ k by omega) (show k≤ N by omega)
  obtain ⟨A,_,hA⟩:=exists_subset_card_eq (s:=(univ:Finset (Fin N))) (n:=k)
    (by simp;omega)
  obtain ⟨F,e⟩:=pull w k (by omega)
  have h:N=2*A.card:=by omega
  apply transport (by omega) (by omega) hk hn w b u v A hA 0 (by ring) (splitSigns A h) F
  · intro i
    apply same_avg
    intro W hW
    exact congrArg (fun x:ℝ=> x^i) (e W hW)
  intro c a z _ i
  apply same_avg
  intro W hW
  rw [add_zero,eval_shape A h c a z W hW]
end EqualSlice
end
section
namespace EqualSlice.Ghost
open Finset Part06.SliceGap
variable {n k : ℕ}
def extend (W:Finset (Fin n)):Finset (Fin (n+1)):=
 insert 0 (W.map (Fin.succEmb n))
lemma noZero (W:Finset (Fin n)):(0:Fin (n+1))∉W.map (Fin.succEmb n):=by
 simp[mem_map]
lemma member (W:Finset (Fin n))(i:Fin n):
  i.succ∈extend W↔i∈W:=by
 simp[extend,mem_map]
lemma extend_card (W:Finset (Fin n)):(extend W).card=W.card+1:=by
 rw[extend,card_insert_of_notMem (noZero W),card_map]
lemma extend_inj:Function.Injective (extend (n:=n)):=by
 intro X Y h
 ext i
 rw[←member X,←member Y,h]
lemma half_equiv :
    ((univ : Finset (Fin (n+1))).powersetCard (k+1)).filter (fun W => 0 ∈ W) =
      ((univ : Finset (Fin n)).powersetCard k).image extend := by
  ext V
  constructor
  · intro h
    obtain ⟨hV,hz⟩ := mem_filter.mp h
    let W := (univ : Finset (Fin n)).filter (fun i => i.succ ∈ V)
    have he : extend W = V := by
      ext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [extend, hz]
      · rw [member]; simp [W]
    have hcard := (mem_powersetCard.mp hV).2
    rw [← he, extend_card] at hcard
    exact mem_image.mpr ⟨W,mem_powersetCard.mpr ⟨subset_univ _,by omega⟩,he⟩
  · intro h
    obtain ⟨W,hW,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
      rw [extend_card,(mem_powersetCard.mp hW).2]⟩,mem_insert_self ..⟩
lemma sum_even (hn:2*k+1=n) (f:Finset (Fin (n+1)) → ℝ)
    (hf:∀ W,f Wᶜ=f W):
    (∑ V ∈ (univ:Finset (Fin (n+1))).powersetCard (k+1),f V)=
    2 * (∑ W ∈ (univ:Finset (Fin n)).powersetCard k,f (extend W)):=by
  let P:= (univ:Finset (Fin (n+1))).powersetCard (k+1)
  have hc (V:Finset (Fin (n+1))) (hV:V ∈ P):Vᶜ ∈ P:=by
    refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
    rw [card_compl,Fintype.card_fin, (mem_powersetCard.mp hV).2]
    omega
  have he: (∑ V ∈ P with 0 ∉ V,f V)=∑ V ∈ P with 0 ∈ V,f V:=by
    refine sum_nbij' (·ᶜ) (·ᶜ) ?_ ?_ ?_ ?_ ?_
    · intro V hV
      exact mem_filter.mpr ⟨hc V (mem_filter.mp hV).1,mem_compl.mpr (mem_filter.mp hV).2⟩
    · intro V hV
      exact mem_filter.mpr ⟨hc V (mem_filter.mp hV).1,
        fun h=> mem_compl.mp h (mem_filter.mp hV).2⟩
    · intros;simp
    · intros;simp
    · exact fun V _=> (hf V).symm
  rw [← sum_filter_add_sum_filter_not P (fun V=> 0 ∈ V),he,← two_mul]
  unfold P
  rw [half_equiv,sum_image extend_inj.injOn]
lemma extend_sum (W:Finset (Fin n))(f:Fin (n+1)→ℝ):
  ∑i∈extend W,f i=f 0+∑i∈W,f i.succ:=by
 rw[extend,sum_insert (noZero W),sum_map]
 rfl
theorem extend_inter (A W:Finset (Fin n)):
  (extend W∩extend A).card= (W∩A).card+1:=by
 have h:extend W∩extend A=extend (W∩A):=by
  ext i
  refine Fin.cases ?_ (fun j=> ?_) i
  · simp[extend]
  · simp[member]
 rw[h,extend_card]
theorem half_avg (hn:2*k+1=n) (f:Finset (Fin (n+1)) → ℝ) (hf:∀ W,f Wᶜ=f W):
  avg (Fin (n+1)) (k+1) f=avg (Fin n) k (fun W=> f (extend W)):=by
 have hc:=sum_even hn (fun _=> (1:ℝ)) (fun _=> rfl)
 simp only [sum_const,nsmul_eq_mul,mul_one] at hc
 change (∑ V ∈ (univ:Finset (Fin (n+1))).powersetCard (k+1),f V) /
   (((univ:Finset (Fin (n+1))).powersetCard (k+1)).card:ℝ)=_
 rw [sum_even hn f hf,hc,mul_div_mul_left _ _ (by norm_num: (2:ℝ)≠0)]
 rfl
theorem half_field (hn:2*k+1=n) (F:Part06.MarkTrace.Field (Fin (n+1)))
  (h:F.u=0) (i:ℕ):
  let Y:=Part06.SliceMoments.score 0 F.c F.u F.B
  avg (Fin (n+1)) (k+1) (fun W=> Y W^i)=avg (Fin n) k (fun W=> Y (extend W)^i):=by
 intro Y
 apply half_avg hn
 intro W
 have q:=Part06.MarkTrace.flip_score F W
 have e: (Part06.MarkTrace.flipU F).u=F.u:=by
  change (fun i=> -F.u i)=F.u
  funext j
  simp [h]
 rw [e] at q
 exact congrArg (fun x:ℝ=> x^i) q
end EqualSlice.Ghost
end
section
namespace EqualSlice.Ghost
open Finset Part06.SliceMoments
variable {n k : ℕ}
abbrev Vec(n:ℕ):=Fin n→ℝ
abbrev Mat(n:ℕ):=Fin n→ Vec n
def joinRow (B:Mat n) (d:Vec n):Mat (n+1):=
 fun i=> Fin.cases (motive:=fun _=> Vec (n+1))
  (fun j=> Fin.cases (motive:=fun _=> ℝ) 0 d j)
  (fun x j=> Fin.cases (motive:=fun _=> ℝ) (d x) (B x) j) i
lemma joinRow_good (B:Mat n)(d:Vec n)(hB:Hollow B)
    (hz:∑i,d i=0)(hr:∀i,d i+∑j,B i j=0):
    Hollow (joinRow B d)∧∀i,∑j,joinRow B d i j=0:=by
  refine⟨⟨?_,?_⟩,?_⟩
  · intro i
    refine Fin.cases ?_ (fun x=> ?_) i
    · rfl
    · exact hB.diag _
  · intro i j
    refine Fin.cases ?_ (fun x=> ?_) i<;> refine Fin.cases ?_ (fun y=> ?_) j
    · rfl
    · rfl
    · rfl
    · exact hB.symm _ _
  · intro i
    refine Fin.cases ?_ (fun x=> ?_) i<;> rw[Fin.sum_univ_succ]
    · exact(zero_add _).trans hz
    · exact hr _
lemma joinRow_sum (B:Mat n)(d:Vec n)(W:Finset (Fin n)):
  ∑i∈extend W,∑j∈extend W,joinRow B d i j=
  2*(∑i∈W,d i)+∑i∈W,∑j∈W,B i j:=by
 simp only[extend_sum,sum_add_distrib]
 change 0+(∑i∈W,d i)+((∑i∈W,d i)+∑i∈W,∑j∈W,B i j)=_
 ring
theorem lift_eq (hk:3≤ k)(hn:n=2*k+1)(F:Part06.MarkTrace.Field (Fin n)):
    ∃E:Part06.MarkTrace.Field (Fin (n+1)),E.u=0∧
    ∀W:Finset (Fin n),W.card=k→
      score 0 E.c E.u E.B (extend W)=score 0 F.c F.u F.B W:=by
  let t:ℝ:=1/(4*k)
  let d:Vec n:=fun i=> ((n:ℝ)-2)*t*F.u i
  let B:Mat n:=fun i j=> F.B i j-t*off (fun i j=> F.u i+F.u j) i j
  have hB:Hollow B:=by
    constructor
    · intro i
      simp[B,off,F.Bdiag]
    · intro i j
      by_cases h:i=j
      · rw[h]
      simp only[B,off,if_neg h,if_neg (Ne.symm h),F.Bsym i j,add_comm (F.u j)]
  have hz:∑i,d i=0:=by simp only[d,← mul_sum,F.zero,mul_zero]
  have hr (i:Fin n):d i+∑j,B i j=0:=by
    simp only[B,d,sum_sub_distrib,F.center,← mul_sum]
    rw[off_sum _ (mem_univ i),sum_add_distrib,F.zero,sum_const,nsmul_eq_mul,
      card_univ,Fintype.card_fin]
    ring
  obtain⟨h,j⟩:=joinRow_good B d hB hz hr
  refine⟨⟨F.c,0,joinRow B d,by simp,h,j⟩,rfl,?_⟩
  intro W hW
  have e:∑i∈W,∑j∈W,B i j=
      (∑i∈W,∑j∈W,F.B i j)-t*(2*((k:ℝ)-1)*(∑i∈W,F.u i)):=by
    simp only[B,sum_sub_distrib,← mul_sum,fee_sum,hW]
  simp only[score,Pi.add_apply,L_zero,Q_zero,Pi.smul_apply,Pi.one_apply,smul_eq_mul,
    Pi.zero_apply,sum_const_zero,joinRow_sum,e,d,← mul_sum]
  have hp:0< (k:ℝ):=by exact_mod_cast(by omega:0< k)
  have hnr: (n:ℝ)=2*k+1:=by exact_mod_cast hn
  rw[hnr]
  unfold t
  field_simp
  ring
end EqualSlice.Ghost
end
section
namespace EqualSlice
open Finset Part06.MarkTrace Part06.SliceGap Ghost
variable {N k:ℕ}
theorem odd (hk:3 ≤ k) (hn:N=2*k+1):
    Conclusion N k ∧ Conclusion N (N-k):=by
  obtain ⟨w,L,b,u,v⟩:=maximum_avg (show 2≤ k by omega) (show k≤ N by omega)
  obtain ⟨A,_,hA⟩:=exists_subset_card_eq (s:=(univ:Finset (Fin N))) (n:=k)
    (by simp;omega)
  obtain ⟨F,hF⟩:=pull w k (by omega)
  obtain ⟨E,h0,he⟩:=lift_eq hk hn F
  have h:N+1=2*(extend A).card:=by rw [extend_card];omega
  apply transport (by omega) (by omega) (show 4 ≤ k+1 by omega) (show N+1=2*(k+1) by omega)
    w b u v A hA 1 (by push_cast;ring) (splitSigns (extend A) h) E
  · intro i
    unfold momentF
    rw [half_field hn.symm E h0 i]
    apply same_avg
    intro W hW
    rw [he W hW,hF W hW]
  intro c a z h0' i
  let D:= (splitSigns (extend A) h).field z c a
  have hu:D.u=0:=by funext j;simp [D,Signs.field,h0' h0]
  unfold momentF
  rw [half_field hn.symm D hu i]
  apply same_avg
  intro W hW
  rw [eval_shape (extend A) h c a z (extend W) (show (extend W).card=k+1 by rw [extend_card,hW]),
    extend_inter]
  simp only [Nat.cast_add,Nat.cast_one]
end EqualSlice
end
section
namespace EqualSlice.Six
open Finset Part06.SliceMoments
abbrev V:=Fin 6
abbrev S:=Finset V
def D:=(univ:S).powersetCard 3
theorem linear (u:V → ℝ) (hu:∑ i,u i=0):
    let f:=L (1/2) u
    let B:=∑ W ∈ D, (f W)^2
    (∀ W,4 * (f W)^2 ≤ B) ∧ (∑ W ∈ D, (f W)^4) ≤ 5/36 * B^2:=by
  intro f B
  have one:=SliceRep.even (n:=6) (k:=3) 1 (by decide) (by decide)
  have two:=SliceRep.even (n:=6) (k:=3) 2 (by decide) (by decide)
  have b:B=24 * (∑ i,u i^2):=by
    have h:=SliceRep.slices 3 (f^2)
    have e: (fun p=> E p (f^2))=fun p=> q p^1 * ∑ i,u i^2:=by
      funext p
      rw [show f=L p u from L_stable _ _ hu,sq,ELL]
      simp [sq]
    rw [Fintype.card_fin,e] at h
    simp only [Pi.pow_apply] at h
    simpa only [show pc 6 3 1=24 by norm_num [pc,Nat.choose],D,B] using h.unique (one.scaleR (∑ i,u i^2))
  rw [b]
  constructor
  · intro W
    have a:=sum_mul_sq_le_sq_mul_sq (s:=univ) u (fun i=> X (1/2) i W)
    have e (i:V):X (1/2) i W ^ 2=1:=by
      by_cases hi:i ∈ W <;> norm_num [X,hi]
    simp only [e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one] at a
    simp only [f,L,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [a]
  have h:=SliceRep.slices 3 (f^4)
  have e: (fun p=> E p (f^4))=fun p=>
      3*q p^2*(∑ i,u i^2)^2 + (4*q p^1-6*q p^2)*(∑ i,u i^4):=by
    funext p
    rw [show f=L p u from L_stable _ _ hu,show L p u^4=L p u * L p u * L p u * L p u by ring,
      ELLLL,pow_one,s]
  rw [Fintype.card_fin,e] at h
  have r:=h.unique (((two.scale 3).scaleR ((∑ i,u i^2)^2)).add
    (((one.scale 4).sub (two.scale 6)).scaleR (∑ i,u i^4)))
  have z:=sum_mul_sq_le_sq_mul_sq (s:=univ) (fun i:V=> u i^2) (fun _=> (1:ℝ))
  have ez (x:ℝ): (x^2)^2=x^4:=by ring
  simp only [mul_one,ez,one_pow,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at z
  simp only [Pi.pow_apply,show pc 6 3 2=32 by norm_num [pc,Nat.choose],
    show pc 6 3 1=24 by norm_num [pc,Nat.choose]] at r
  unfold D
  linarith only [z,r]
end EqualSlice.Six
end
section
namespace EqualSlice.Six
open Finset Part06.SliceMoments Part06.MarkTrace Part06.SliceGap
theorem mixed (p q:S → ℝ) (hp:∀ W,p Wᶜ=p W) (hq:∀ W,q Wᶜ=-q W)
  (qb:∀ W,4*q W^2≤∑ Y ∈ D,q Y^2)
  (qs:(∑ W ∈ D,q W^4) ≤ 5/36 * (∑ W ∈ D,q W^2)^2):
  (∑ W ∈ D,(p W+q W)^4) ≤ 71/124 * (∑ W ∈ D,(p W+q W)^2)^2:=by
 let P:=∑ W ∈ D,p W^2
 let Q:=∑ W ∈ D,q W^2
 have hc (W:S) (h:W∈D):Wᶜ ∈ D:=by
  simp [D,card_compl,(mem_powersetCard.mp h).2]
 have pair (r:ℕ):
   2*(∑ W ∈ D,(p W+q W)^r)=∑ W ∈ D,((p W+q W)^r+(p W-q W)^r):=by
  rw [two_mul,sum_add_distrib]
  congr 1
  refine sum_nbij' (·ᶜ) (·ᶜ) hc hc (by simp) (by simp) ?_
  intro W _
  rw [hp,hq,sub_neg_eq_add]
 have e: (∑ W ∈ D,(p W+q W)^2)=P+Q:=by
  have a:=pair 2
  simp only [show ∀ x y:ℝ,(x+y)^2+(x-y)^2=2*x^2+2*y^2 by intros;ring,
   sum_add_distrib,← mul_sum] at a
  unfold P Q
  linarith only [a]
 have h: (∑ W ∈ D,((p W+q W)^4+(p W-q W)^4)) ≤
   (P+3*Q)*P + 2*(∑ W ∈ D,q W^4):=by
  rw [show (P+3*Q)*P=∑ W ∈ D,(P+3*Q)*p W^2 by rw [← mul_sum],
   mul_sum _ _ (2:ℝ),← sum_add_distrib]
  apply sum_le_sum
  intro W h
  have hn:W ≠ Wᶜ:=by
   intro a
   have t:=congrArg (fun X:S=> (0:V) ∈ X) a
   simp at t
  have r:2 * p W^2 ≤ P:=by
   have eq: ({W,Wᶜ}:Finset S) ⊆ D:=by
    intro X e
    rcases mem_insert.mp e with rfl|t
    · exact h
    rw [mem_singleton.mp t]
    exact hc W h
   have u:=sum_le_sum_of_subset_of_nonneg eq (f:=fun Y=> p Y^2)
    (fun _ _ _=> sq_nonneg _)
   rw [sum_pair hn,hp,← two_mul] at u
   exact u
  have l:4 * q W^2 ≤ Q:=qb W
  nlinarith only [mul_le_mul_of_nonneg_right r (sq_nonneg (p W)),
   mul_le_mul_of_nonneg_right l (sq_nonneg (p W))]
 rw [e]
 unfold P Q at *
 nlinarith only [pair 4,h,qs,sq_nonneg (9*(∑ W ∈ D,p W^2)-22*(∑ W ∈ D,q W^2))]
theorem best:Guarantee 6 3 (20*(71/124)):=by
 intro w
 obtain⟨F,hF⟩:=pull w 3 (by decide)
 let p:S→ℝ:=fun W=> F.c+Part06.SliceMoments.Q (1/2) F.B W
 let q:=Part06.SliceMoments.L (1/2) F.u
 have x (W:S)(i:V):X (1/2) i Wᶜ=-X (1/2) i W:=by
  by_cases h:i∈W<;> norm_num[X,h]
 have hp (W:S):p Wᶜ=p W:=by
  simp only[p,Part06.SliceMoments.Q,Part06.SliceMoments.L,Finset.sum_apply,
   Pi.smul_apply,smul_eq_mul,Pi.mul_apply,x,mul_neg,sum_neg_distrib,neg_mul,neg_neg]
 have hq (W:S):q Wᶜ=-q W:=by
  simp only[q,Part06.SliceMoments.L,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
   x,mul_neg,sum_neg_distrib]
 have b:=linear F.u F.zero
 have m:=mixed p q hp hq b.1 b.2
 have t (r:ℕ):avg (Fin 6) 3 (fun W=> Part06.SliceGap.score w W^r)=
   (∑W∈D,(p W+q W)^r)/20:=by
  have e:avg (Fin 6) 3 (fun W=> Part06.SliceGap.score w W^r)=
    avg (Fin 6) 3 (fun W=>(p W+q W)^r):=by
   apply same_avg
   intro W hW
   rw[hF W hW,score_stable 0 (1/2) _ F.zero F.hollow F.center]
   simp only[Part06.SliceMoments.score,p,q,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul]
   rw[mul_one,add_right_comm]
  rw[e]
  change _ / ((D.card:ℕ):ℝ)=_
  rw[show(D.card:ℝ)=20 by norm_num[D,card_powersetCard,Nat.choose]]
  rfl
 unfold quartic energy
 rw[t 2,t 4]
 linarith only[m]
end EqualSlice.Six
end
/-!
@LocalSymmetry first proved the sharp bound 71/124 and exhibited the witness.
https://github.com/lefttosolve2/open-math-agents/blob/60b3a7d7fe81ee6ea6829c233d0fe51953541fbb/proofs/mo-506044.R1.H2.lean#L218-L634
Use its parameter with a direct count of the four intersection fibers.
-/
section
namespace EqualSlice.Six
open Finset Part06.MarkTrace Part06.SliceGap
def A:S:={0,1,2}
def g(W:S):=(W∩A).card
set_option maxHeartbeats 1600000 in
theorem fibers (f:ℕ→ℝ):
  avg V 3 (fun W=> f (g W))=(f 0+9*f 1+9*f 2+f 3)/20:=by
 have H (W:S)(_:W∈D):g W∈range 4:=by
  rw[mem_range]
  exact Nat.lt_succ_of_le ((card_le_card inter_subset_right).trans
   (show A.card≤3 by decide+kernel))
 change(∑W∈D,f (g W))/(D.card:ℝ)=_
 rw[←sum_fiberwise_of_maps_to' H f]
 simp only[sum_const,nsmul_eq_mul,sum_range_succ,sum_range_zero,zero_add]
 rw[show D.card=20 by decide+kernel,
  show(D.filter fun W=> g W=0).card=1 by decide+kernel,
  show(D.filter fun W=> g W=1).card=9 by decide+kernel,
  show(D.filter fun W=> g W=2).card=9 by decide+kernel,
  show(D.filter fun W=> g W=3).card=1 by decide+kernel]
 norm_num
theorem attain:Chambers.Witness 6 3 (20*(71/124)):=by
  let t:ℝ:= (6*Real.sqrt 11-9)/35
  have ht:35*t^2+18*t-9=0:=by
    unfold t
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤11 by norm_num)]
  let r:=raw (3-6*t) (5*t-3) ((3-3*t)/2)
  have e:r 3=3:=by unfold r raw;ring
  have h (p:ℕ):avg V 3 (fun W=> r (g W)^p)=
      ((3-6*t)^p+9*(-t)^p+9*t^p+3^p)/20:=by
    rw [fibers (fun x=> r x ^ p)]
    push_cast
    rw [e,show r 0=3-6*t by unfold r raw;ring,show r 1=-t by unfold r raw;ring,
      show r 2=t by unfold r raw;ring]
  have hp:0 < r (↑(3:ℕ)):=by norm_num [e]
  refine ⟨A,3-6*t,5*t-3,(3-3*t)/2,hp,by rw [show A.card=3 by decide +kernel];exact hp,?_,?_⟩
  · change 0 < avg V 3 (fun W=> r (g W)^2)
    rw [h]
    positivity
  · change 20*(71/124)*avg V 3 (fun W=> r (g W)^2)^2 ≤ avg V 3 (fun W=> r (g W)^4)
    rw [h,h]
    apply le_of_eq
    linear_combination (9/620)*(35*t^2+18*t-9)*ht
theorem three:Conclusion 6 3:= (best.both (by decide) (by decide) attain).1
end EqualSlice.Six
end
/-! Boundary slices. The intersection profile from the avoidance identity
of @Jianxiang21 selects one set whenever two k-sets can differ in at most
two places. For the boundary construction see @dogaozden and @LocalSymmetry.
Source: https://github.com/lefttosolve2/open-math-agents/pull/226137
Source: https://github.com/lefttosolve2/open-math-agents/pull/193920
Source: https://github.com/lefttosolve2/open-math-agents/pull/235221 -/
namespace EqualSlice
open Part06.SliceGap
def Both (n k:ℕ):=Conclusion n k∧ Conclusion n (n-k)
theorem middle(n k:ℕ)(hk:3≤ k)(h:2*k≤ n)(he:n≤2*k+1):Both n k:=by
 rcases(by omega:n=2*k+1∨4≤ k∧ n=2*k∨ n=6∧ k=3)with ha|⟨hb,ha⟩|⟨rfl,rfl⟩
 ·exact odd hk ha
 ·exact even hb ha
 ·exact⟨Six.three,Six.three⟩
end EqualSlice
namespace Part06
section
namespace MarkTrace
open Finset
namespace Plain
variable {N : ℕ} (A : Finset (Fin N))
def basis(j m:ℕ):ℝ:=m.choose j
lemma triple (j m:ℕ):
    basis j m* ((m:ℝ)-j)=basis (j+1) m* (j+1:ℝ):=by
  rcases le_or_gt j m with h|h
  · unfold basis
    rw[← Nat.cast_sub h,← Nat.cast_add_one,← Nat.cast_mul,← Nat.cast_mul,
      Nat.choose_succ_right_eq]
  · simp[basis,Nat.choose_eq_zero_of_lt h,Nat.choose_eq_zero_of_lt (show m< j+1 by omega)]
lemma count_basis (k j:ℕ) (h:j ≤ k):
  (∑ W ∈ univ.powersetCard k,basis j (W ∩ A).card)=
   (A.card.choose j:ℝ) * (N-j).choose (k-j):=by
 have e (W:Finset (Fin N)):
   basis j (W ∩ A).card=
   ∑ S ∈ A.powersetCard j, (if S ⊆ W then (1:ℝ) else 0):=by
  have e: (A.powersetCard j).filter (fun S=> S ⊆ W)= (W ∩ A).powersetCard j:=by
   ext S
   simp only [mem_filter,mem_powersetCard,subset_inter_iff]
   tauto
  rw [← sum_filter,e,sum_const,card_powersetCard,nsmul_eq_mul,mul_one]
  rfl
 simp only [e]
 rw [sum_comm]
 have t (S:Finset (Fin N)) (hS:S ∈ A.powersetCard j):
   (∑ W ∈ univ.powersetCard k,if S ⊆ W then (1:ℝ) else 0)=
   ((N-j).choose (k-j):ℝ):=by
  have hs:= (mem_powersetCard.mp hS).2
  rw [← sum_filter,sum_const,card_filter_powersetCard_subset S univ k (subset_univ _) (by omega),
   hs,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
 rw [sum_congr rfl t,sum_const,card_powersetCard,nsmul_eq_mul]
lemma average_basis (k j:ℕ)(hk:k≤ N):
  (∑W∈univ.powersetCard k,basis j (W∩A).card)/(N.choose k:ℝ)=
   (A.card.choose j:ℝ)*k.choose j/(N.choose j:ℝ):=by
 rcases le_or_gt j k with h|h
 ·rw[count_basis A k j h]
  have d:(N.choose k:ℝ)≠0:=by exact_mod_cast(Nat.choose_pos hk).ne'
  have d':(N.choose j:ℝ)≠0:=by exact_mod_cast(Nat.choose_pos (h.trans hk)).ne'
  apply(div_eq_div_iff d d').mpr
  have z:(N.choose k:ℝ)*k.choose j=(N.choose j:ℝ)*(N-j).choose (k-j):=by
   exact_mod_cast Nat.choose_mul h
  linear_combination-(A.card.choose j:ℝ)*z
 ·have t (W:Finset (Fin N))(hW:W∈univ.powersetCard k):
    basis j (W∩A).card=0:=by
   have e:(W∩A).card≤ W.card:=card_le_card inter_subset_left
   have e':=(mem_powersetCard.mp hW).2
   simp[basis,Nat.choose_eq_zero_of_lt (show(W∩A).card< j by omega)]
  simp only[sum_eq_zero t,Nat.choose_eq_zero_of_lt h,Nat.cast_zero,mul_zero,zero_div]
end Plain
end MarkTrace
end
section
namespace MarkTrace.Pivot
structure S2 where
 a:ℝ
 b:ℝ
 d:ℝ
structure S3 extends S2 where
 c:ℝ
 e:ℝ
 f:ℝ
structure S4 extends S3 where
 g:ℝ
 h:ℝ
 i:ℝ
 j:ℝ
def S2.red(X:S2):=X.d-X.b^2/X.a
def S3.red(X:S3):S2:=
 ⟨X.d-X.b^2/X.a,X.e-X.b*X.c/X.a,X.f-X.c^2/X.a⟩
def S2.good(X:S2):=0< X.a∧0< X.red
def S3.good(X:S3):=0< X.a∧ X.red.good
def S2.dot(X Y:S2):=X.a*Y.a+X.b*Y.b+X.d*Y.d
def S3.dot(X Y:S3):=X.toS2.dot Y.toS2+X.c*Y.c+X.e*Y.e+X.f*Y.f
def S4.dot(X Y:S4):=X.toS3.dot Y.toS3+X.g*Y.g+X.h*Y.h+X.i*Y.i+X.j*Y.j
def S2.eval(Y:S2)(x y:ℝ):=x^2*Y.a+x*y*Y.b+y^2*Y.d
def S3.eval(Y:S3)(x y z:ℝ):=
 Y.toS2.eval x y+x*z*Y.c+y*z*Y.e+z^2*Y.f
def S4.eval(Y:S4)(x y z w:ℝ):=
 Y.toS3.eval x y z+x*w*Y.g+y*w*Y.h+z*w*Y.i+w^2*Y.j
def S3.last(Y:S3):S2:=⟨Y.d,Y.e,Y.f⟩
lemma S2.first (X Y:S2)(ha:0< X.a):
  X.dot Y=X.a*Y.eval 1 (X.b/X.a)+X.red*Y.eval 0 1:=by
 unfold dot eval red
 field_simp
 ring
lemma S3.first (X Y:S3) (ha:0 < X.a):
  X.dot Y=X.a*Y.eval 1 (X.b/X.a) (X.c/X.a) + X.red.dot Y.last:=by
 unfold dot S2.dot eval S2.eval red last
 dsimp
 field_simp
 ring
abbrev Row:=ℕ→ℝ
end MarkTrace.Pivot
end
section
namespace MarkTrace.ProfileEval
open Cone Pivot
def E(h b z:ℝ):=1-b-(1-2*h)*z^2
def q(h z:ℝ):=(1-h)*z
def t(h z:ℝ):=(1-2*h)*z
def g(h b z:ℝ):=1-2*b-(2-3*h)*z^2
def u(h b z:ℝ):=(1-2*h^2)*z^2+2*h*b
def A(h b z:ℝ):=b-h*z^2
def D(h b z:ℝ):=E h b z*h*b+2*A h b z*(q h z)^2
def model(h b z c l y:ℝ):Row:=
 let e:=E h b z
 let f:=g h b z
 let a:=u h b z
 let d:=D h b z
 let r:=q h z
 let s:=t h z
 let i:=A h b z
 fun j=> match j with
 |0=> c^4
 |1=> c^2*l^2
 |2=> c^2*y^2*e
 |3=> l^2*y^2*e
 |4=> y^4*e^2
 |5=> c*l*y^2*e*r
 |6=> l*y^3*e^2*r
 |7=> l^2*y^2*e*(h+s*r)
 |8=> y^4*e^2*(h+r^2)
 |9=> c*l^2*y*e
 |10=> c*y^3*e*f
 |11=> l*y^3*e*r*(f-i)
 |12=> l^2*y^2*e^2
 |13=> y^4*e*(f^2+e*(h+r^2)+d)
 |14=> l^3*y*e*s
 |15=> y^4*e*(f*a-d)
 |16=> l^4
 |17=> c*l^3*s
 |18=> c*y^3*e*a
 |19=> l*y^3*e*r*(a+i)
 |20=> l^2*y^2*e*(h+s*r-h*e)
 |21=> l^4*(h+s^2)
 |22=> y^4*e*(a^2+d)
 |_=>0
variable (h : ℝ)
private lemma scale1 (G:Row)(hh:0< h)(r s t v:ℝ):
  h*s1 G (1/h) r s t v=
  m1 G r s t v-h*m0 G 0 s v:=by
 unfold s1
 field_simp
private lemma scale2 (G:Row) (hh:0 < h) (r s t v w:ℝ):
  h^2*s2 G (1/h) r s t v w=
  (1-h)*(1-2*h)*m2 G r s t t v w - 2*h*(1-h)*m1 G 0 (-s) t (w-v) +
  h^2*m0 G 0 (-s) (w-v):=by
 unfold s2
 field_simp
private lemma scaleM (G:Row)(hh:0< h):
  h^2*t2 G (1/h)= (1-3*h)*(m2 G 0 0 1 (-1) 0 0-2*h*m1 G 0 0 (-1) 0):=by
 unfold t2
 field_simp
private lemma scale3 (G:Row) (hh:0 < h) (r v:ℝ):
  h^3*s3 G (1/h) r v=
  (1-2*h)*(1-3*h)*(1-4*h)*m3 G r v 1 1 -
  3*h*(1-2*h)*(1-3*h)*m2 G 0 0 (-2*r) (-2*r) v (-2*v) +
  3*h^2*(1-2*h)*m1 G 0 0 (-2*r) (-3*v) - h^3*m0 G 0 0 (-3*v):=by
 unfold s3
 field_simp
private lemma scaleH (G:Row) (hh:0 < h) (r v:ℝ):
  h^3*t3 G (1/h) r v=
  (1-5*h)*((1-h)*(1-3*h)*m3 G r v 2 (-1) -
  2*h*(1-h)*m2 G 0 0 (-r) (2*r) (-v) (-v) -
  h*(1-4*h)*m2 G 0 0 r r (-2*v) (-2*v) + 3/2*h^2*m1 G 0 0 (2*r) 0):=by
 unfold t3
 field_simp
private lemma scaleX (G:Row) (hh:0 < h):
  h^4*t4 G (1/h)=
  (1-6*h)*(1-7*h)*((1-2*h)*(1-3*h)*m4 G 2 (-1) -
  4*h*(1-2*h)*m3 G 0 1 2 (-1)+12*h^2*m2 G 0 0 0 0 (-1) (-1)):=by
 unfold t4
 field_simp
variable (b z c l y : ℝ)
lemma eval0 (r s i:ℝ):
  m0 (model h b z c l y) r s i= (r*c^2+s*l^2+i*E h b z*y^2)^2:=by
 simp only[m0,model]
 ring
lemma eval1 (hh:0 < h) (r s i v:ℝ):
  h*s1 (model h b z c l y) (1/h) r s i v=
  (r*c*l+s*t h z*l^2+i*E h b z*l*y+v*E h b z*q h z*y^2)^2:=by
 rw [scale1 _ _ hh]
 simp only [m0,m1,model]
 ring
lemma evalM (hh:0 < h):
  h^2*t2 (model h b z c l y) (1/h)=0:=by
 rw [scaleM _ _ hh]
 simp only [m1,m2,model]
 ring
set_option maxHeartbeats 4000000 in
lemma eval2 (hh:0 < h) (hb:h*b+h-b=0) (r s i v w:ℝ):
  h^2*s2 (model h b z c l y) (1/h) r s i v w=
  (1-h)*(1-2*h)*E h b z*
  (r*c*y+s*l^2+2*i*l*q h z*y+v*g h b z*y^2+w*u h b z*y^2)^2:=by
 rw [scale2 _ _ hh]
 simp only [m0,m1,m2,model,g,u,D,E,A,q,t]
 linear_combination
  ((2*h-1)*l^4*s^2 + (1-b-(1-2*h)*z^2)*(
    2*l^2*y^2*(2*h-1)*s*(v-h*w) +
    4*h*l^2*y^2*(h-1)*i^2 + 4*l*y^3*z*(h-1)^2*i*(v-w) +
    y^4*(v-w)^2*(-2*b*h^2+b*h+6*h^3*z^2-10*h^2*z^2+2*h^2+7*h*z^2-h-2*z^2))) * hb
set_option maxHeartbeats 4000000 in
lemma eval3 (hh:0 < h) (hb:h*b+h-b=0) (r v:ℝ):
  h^3*s3 (model h b z c l y) (1/h) r v=
  9*(1-h)*(1-2*h)*E h b z*(1-2*(1-2*h)*(4*h+(1-2*h)^2*z^2))*y^2*(l*r+v*y*z)^2:=by
 rw [scale3 _ _ hh]
 simp only [m0,m1,m2,m3,model,g,u,D,E,A,q,t]
 linear_combination
  (-3*y^2*(1-b-(1-2*h)*z^2)*(2*l^2*r^2*(2*h-1)*(12*h^2-6*h+1) +
    2*l*y*z*r*v*(h-1)*(2*h-1)*(18*h-7)+
    y^2*v^2*(-54*b*h^3+45*b*h^2-9*b*h+78*h^4*z^2-29*h^3*z^2+42*h^3-
    79*h^2*z^2-26*h^2+59*h*z^2+4*h-11*z^2))) * hb
set_option maxHeartbeats 4000000 in
lemma evalH (hh:0 < h) (hb:h*b+h-b=0) (r v:ℝ):
  h^3*t3 (model h b z c l y) (1/h) r v=0:=by
 rw [scaleH _ _ hh]
 simp only [m1,m2,m3,model,g,u,D,E,A,q,t]
 linear_combination
  (-6*y^2*(3*h-1)*(5*h-1)*(1-b-(1-2*h)*z^2)*
   (h^2*v^2*y^2*z^2+2*h*l*r*v*y*z-2*h*v^2*y^2*z^2+h*v^2*y^2+l^2*r^2-
    2*l*r*v*y*z+v^2*y^2*z^2)) * hb
set_option maxHeartbeats 4000000 in
lemma evalX (hh:0 < h) (hb:h*b+h-b=0):
  h^4*t4 (model h b z c l y) (1/h)=0:=by
 rw [scaleX _ _ hh]
 simp only [m2,m3,m4,model,g,u,D,E,A,q,t]
 linear_combination
  (-6*y^4*(h-1)*(6*h-1)*(7*h-1)*(1-b-(1-2*h)*z^2)*
   (-12*b*h+4*b+22*h^2*z^2-21*h*z^2+10*h+5*z^2-3)) * hb
end MarkTrace.ProfileEval
end
section
namespace MarkTrace.ProfileEval
open Pivot
structure Base where
 h:ℝ
 b:ℝ
 z:ℝ
 c:ℝ
 l:ℝ
 hh:0< h
 hb:h*b+h-b=0
 he:h<1
 hc:0< c
 hl:0< l
 hE:0< E h b z
def Germ(f:ℝ→ℝ):=f 0=0∧ HasDerivAt f 0 0
end MarkTrace.ProfileEval
end
section
namespace MarkTrace.ProfileEval
open Finset SliceMoments
structure Cloud(P:Base)(ι:Type)[Fintype ι]where
 a:ι→ℝ
 nh:(Fintype.card ι:ℝ)*P.h=1
 zero:∑i,a i=0
 square:∀i,a i^2=P.h+t P.h P.z*a i
namespace Cloud
variable {P : Base} {ι : Type} [Fintype ι] (X : Cloud P ι)
lemma sq:∑i,X.a i^2=1:=by
 simp only[X.square,sum_add_distrib,←mul_sum,X.zero,mul_zero,add_zero,sum_const,card_univ,
  nsmul_eq_mul,X.nh]
lemma cube:∑i,X.a i^3=t P.h P.z:=by
 have e(i:ι):X.a i^3=P.h*X.a i+t P.h P.z*X.a i^2:=by
  linear_combination X.a i*X.square i
 simp only[e,sum_add_distrib,←mul_sum,X.zero,X.sq,mul_zero,zero_add,mul_one]
lemma quart:∑i,X.a i^4=P.h+t P.h P.z^2:=by
 have e (i:ι):X.a i^4=P.h*X.a i^2+t P.h P.z*X.a i^3:=by
  linear_combination X.a i^2*X.square i
 simp only[e,sum_add_distrib,←mul_sum,X.cube,X.sq,mul_one,pow_two (t P.h P.z)]
def F(i j:ι):=X.a i*X.a j+P.h*P.z*(X.a i+X.a j)+P.h*P.b
def B[DecidableEq ι]:ι→ι→ℝ:=off X.F
def M(i:ι):=P.b+P.z*X.a i
def R(i:ι):=E P.h P.b P.z*(P.h+q P.h P.z*X.a i)
def J(i j:ι):=P.h*P.b*E P.h P.b P.z+A P.h P.b P.z*q P.h P.z*(X.a i+X.a j)
def G[DecidableEq ι](i j:ι):=∑k,X.B i k*X.B j k
lemma diag(i:ι):X.F i i=X.M i:=by
 have h:=X.square i
 unfold t at h
 unfold F M
 linear_combination h+P.hb
lemma linear(i j:ι):
  X.F i j=(X.a i+P.h*P.z)*X.a j+P.h*X.M i:=by unfold F M;ring
lemma fs(i:ι):∑j,X.F i j=X.M i:=by
 simp only[X.linear i,sum_add_distrib,←mul_sum,X.zero,mul_zero,zero_add,sum_const,card_univ,
  nsmul_eq_mul,←mul_assoc]
 rw[mul_comm P.h,X.nh,one_mul]
lemma dot(i:ι):
  ∑j,X.F i j*X.a j=X.a i+P.h*P.z:=by
 simp only[X.linear i,add_mul,mul_assoc,←pow_two,sum_add_distrib,←mul_sum,
  X.sq,X.zero,mul_zero,mul_one,add_zero]
lemma ff (i j:ι):
  ∑k,X.F i k*X.F j k=
  (X.a i+P.h*P.z)*(X.a j+P.h*P.z)+P.h*X.M i*X.M j:=by
 conv_lhs=>
  enter[2,k]
  rw[X.linear i k,add_mul,mul_assoc,mul_comm (X.a k)]
 rw[sum_add_distrib,←mul_sum,←mul_sum,X.dot,X.fs]
lemma fsq(i j:ι):
  X.F i j^2=u P.h P.b P.z*X.F i j+X.J i j:=by
 have hi:=X.square i
 have hj:=X.square j
 unfold t at hi hj
 unfold F J u q A E
 linear_combination
  (X.a j+P.h*P.z)^2*hi+(X.a i*P.z+P.h^2*P.z^2+P.h)*hj+
   (X.a i*P.z+X.a j*P.z-P.b*P.h+2*P.h^2*P.z^2+P.h)*P.hb
variable [DecidableEq ι]
lemma hollow:Hollow X.B:=by
 constructor
 ·intro i;simp[B,off]
 ·intro i j
  by_cases h:i=j
  ·rw[h]
  ·simp only[B,off,h,Ne.symm h,if_false,F]
   ring
lemma center (i:ι):∑j,X.B i j=0:=by
 unfold B
 rw[off_sum _ (mem_univ _),X.fs,X.diag,sub_self]
lemma eigen (i:ι):∑j,X.B i j*X.a j=E P.h P.b P.z*X.a i:=by
 have h (j:ι):X.B i j*X.a j=off (fun a b=> X.F a b*X.a b) i j:=by
  by_cases he:i=j<;> simp[B,off,he]
 simp only[h]
 rw[off_sum _ (mem_univ _),X.dot,X.diag]
 have hi:=X.square i
 unfold t at hi
 unfold M E
 linear_combination-P.z*hi
lemma row (i:ι):∑j,X.B i j^2=X.R i:=by
 have h (j:ι):X.B i j^2=off (fun a b=> X.F a b*X.F a b) i j:=by
  by_cases he:i=j<;> simp[B,off,he,pow_two]
 simp only[h]
 rw[off_sum _ (mem_univ _),X.ff,X.diag]
 have hi:=X.square i
 unfold t at hi
 unfold M R q E
 linear_combination (P.h*P.z^2-P.z^2+1)*hi+(X.a i*P.z+P.b)*P.hb
lemma Gdiag(i:ι):X.G i i=X.R i:=by
 unfold G
 simpa only[pow_two]using X.row i
lemma Goff{i j:ι}(hij:i≠j):
  X.G i j=g P.h P.b P.z*X.F i j-X.J i j:=by
 have h(k:ι):X.B i k*X.B j k=
   X.F i k*X.F j k-(if k=i then X.F i i*X.F j i else 0)-
   (if k=j then X.F i j*X.F j j else 0):=by
  by_cases hi:k=i
  ·subst k;simp[B,off,hij]
  by_cases hj:k=j
  ·subst k;simp[B,off,hij,hi]
  simp[B,off,hi,Ne.symm hi,hj,Ne.symm hj]
 have hf:X.F j i=X.F i j:=by unfold F;ring
 unfold G
 simp only[h,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,X.ff,X.diag,hf]
 have hi:=X.square i
 have hj:=X.square j
 unfold t at hi hj
 unfold M J E A q g F
 linear_combination
  (-P.z*(X.a j+P.h*P.z))*hi+(-P.z*(X.a i+P.h*P.z))*hj-
  P.z*(X.a i+X.a j+P.h*P.z)*P.hb
omit[DecidableEq ι]in
lemma sr:∑i,X.R i=E P.h P.b P.z:=by
 simp only[R,←mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
  X.zero,mul_zero,X.nh,add_zero,mul_one]
omit[DecidableEq ι]in
lemma ar:∑i,X.a i*X.R i=E P.h P.b P.z*q P.h P.z:=by
 have r(i:ι):X.a i*X.R i=
   E P.h P.b P.z*(P.h*X.a i+q P.h P.z*X.a i^2):=by unfold R;ring
 simp only[r,←mul_sum,sum_add_distrib,X.zero,X.sq,mul_zero,mul_one,zero_add]
omit[DecidableEq ι]in
lemma ar2:∑i,X.a i^2*X.R i=E P.h P.b P.z*(P.h+t P.h P.z*q P.h P.z):=by
 simp only[X.square,add_mul,mul_assoc,sum_add_distrib,←mul_sum,X.ar,X.sr]
 ring
omit[DecidableEq ι]in
lemma sr2:∑i,X.R i^2=E P.h P.b P.z^2*(P.h+q P.h P.z^2):=by
 have h(i:ι):X.R i^2=
   E P.h P.b P.z*(P.h*X.R i+q P.h P.z*(X.a i*X.R i)):=by unfold R;ring
 simp only[h,←mul_sum,sum_add_distrib,X.ar,X.sr]
 ring
lemma mixed(i j:ι):X.B i j^2=
  u P.h P.b P.z*X.B i j+off X.J i j:=by
 by_cases e:i=j
 ·subst j;simp[B,off]
 ·simp only[B,off,e,if_false,X.fsq]
lemma BG(i j:ι):X.G i j=
   (g P.h P.b P.z+u P.h P.b P.z)*X.B i j-X.B i j^2+
    (if i=j then X.R i else 0):=by
 by_cases h:i=j
 ·subst j;simp[X.Gdiag,X.hollow.diag]
 ·rw[X.Goff h,if_neg h]
  simp only[B,off,h,if_false,X.fsq]
  ring
lemma JB(i:ι):
  ∑j,X.B i j*X.J i j=
   A P.h P.b P.z*q P.h P.z*E P.h P.b P.z*X.a i:=by
 have h(j:ι):X.B i j*X.J i j=
   (P.h*P.b*E P.h P.b P.z+A P.h P.b P.z*q P.h P.z*X.a i)*X.B i j+
   A P.h P.b P.z*q P.h P.z*(X.B i j*X.a j):=by unfold J;ring
 simp only[h,sum_add_distrib,←mul_sum,X.center,X.eigen,mul_zero,zero_add]
 ring
lemma b3(i:ι):
  ∑j,X.B i j^3=u P.h P.b P.z*X.R i+
  A P.h P.b P.z*q P.h P.z*E P.h P.b P.z*X.a i:=by
 have h(j:ι):X.B i j^3=u P.h P.b P.z*X.B i j^2+X.B i j*X.J i j:=by
  by_cases e:i=j
  ·subst j;simp[X.hollow.diag]
  ·have hb:=X.mixed i j
   rw[off,if_neg e]at hb
   linear_combination X.B i j*hb
 simp only[h,sum_add_distrib,←mul_sum,X.JB,X.row]
lemma third:∑i,∑j,X.B i j^3=E P.h P.b P.z*u P.h P.b P.z:=by
 simp only[X.b3,sum_add_distrib,←mul_sum,X.sr,X.zero,mul_zero,add_zero]
 ring
lemma third_a:∑i,X.a i*(∑j,X.B i j^3)=
  E P.h P.b P.z*q P.h P.z*(u P.h P.b P.z+A P.h P.b P.z):=by
 let r:=A P.h P.b P.z*q P.h P.z*E P.h P.b P.z
 have h(i:ι):X.a i*(∑j,X.B i j^3)=
   u P.h P.b P.z*(X.a i*X.R i)+r*X.a i^2:=by rw[X.b3];unfold r;ring
 simp only[h,sum_add_distrib,←mul_sum,X.ar,X.sq,mul_one]
 unfold r
 ring
lemma sm (i:ι):∑j,X.B i j^2*X.a j=
  (u P.h P.b P.z*E P.h P.b P.z-P.h*P.b*E P.h P.b P.z)*X.a i+
  A P.h P.b P.z*q P.h P.z*(1-2*X.a i^2):=by
 have h (j:ι):X.B i j^2*X.a j=
   u P.h P.b P.z*(X.B i j*X.a j)+
   off (fun x y=> X.J x y*X.a y) i j:=by
  by_cases he:i=j
  · subst j;simp[X.hollow.diag,off]
  · rw[X.mixed,off,off,if_neg he,if_neg he];ring
 have e (j:ι):X.J i j*X.a j=
    (P.h*P.b*E P.h P.b P.z+A P.h P.b P.z*q P.h P.z*X.a i)*X.a j+
    A P.h P.b P.z*q P.h P.z*X.a j^2:=by unfold J;ring
 simp only[h,sum_add_distrib,← mul_sum,X.eigen]
 rw[off_sum _ (mem_univ _)]
 simp only[e,sum_add_distrib,← mul_sum,X.zero,X.sq]
 ring
lemma second_a:∑i,X.a i*(∑j,X.B i j^2*X.a j)=
  E P.h P.b P.z*(P.h+t P.h P.z*q P.h P.z-P.h*E P.h P.b P.z):=by
 have h(i:ι):X.a i*(∑j,X.B i j^2*X.a j)=
   (u P.h P.b P.z*E P.h P.b P.z-P.h*P.b*E P.h P.b P.z)*X.a i^2+
   A P.h P.b P.z*q P.h P.z*(X.a i-2*X.a i^3):=by rw[X.sm];ring
 simp only[h,sum_add_distrib,←mul_sum,X.sq,sum_sub_distrib,X.zero,X.cube]
 unfold E t q u A
 linear_combination(-2*P.z^2*(P.h-1))*P.hb
lemma fourth:∑i,∑j,X.B i j^4=
  E P.h P.b P.z*(u P.h P.b P.z^2+D P.h P.b P.z):=by
 let f:=fun i j=> X.a i*X.B i j^2
 have h (i j:ι):X.B i j^4=
   u P.h P.b P.z*X.B i j^3+P.h*P.b*E P.h P.b P.z*X.B i j^2+
   A P.h P.b P.z*q P.h P.z*(f i j+f j i):=by
  unfold f
  rw[X.hollow.symm j i]
  by_cases he:i=j
  ·subst j;simp[X.hollow.diag]
  ·have hm:=X.mixed i j
   rw[off,if_neg he]at hm
   unfold J at hm
   linear_combination X.B i j^2*hm
 have hf:∑i,∑j,f i j=E P.h P.b P.z*q P.h P.z:=by
  unfold f
  simp only[←mul_sum,X.row,X.ar]
 simp only[h,sum_add_distrib,←mul_sum,X.third,X.row,X.sr,hf]
 rw[sum_comm (f:=fun i j=> f j i),hf]
 unfold D
 ring
lemma bs(i:ι):∑j,X.B i j*X.G i j=
   (g P.h P.b P.z+u P.h P.b P.z)*X.R i-∑j,X.B i j^3:=by
 have h(j:ι):X.B i j*X.G i j=
   (g P.h P.b P.z+u P.h P.b P.z)*X.B i j^2-X.B i j^3:=by
  rw[X.BG]
  split
  ·subst j;simp[X.hollow.diag]
  ·ring
 simp only[h,sum_sub_distrib,←mul_sum,X.row]
lemma bss:∑i,∑j,X.B i j*X.G i j=E P.h P.b P.z*g P.h P.b P.z:=by
 simp only[X.bs,sum_sub_distrib,←mul_sum,X.sr,X.third]
 ring
lemma bas:∑i,X.a i*(∑j,X.B i j*X.G i j)=
  E P.h P.b P.z*q P.h P.z*(g P.h P.b P.z-A P.h P.b P.z):=by
 have h(i:ι):X.a i*(∑j,X.B i j*X.G i j)=
   (g P.h P.b P.z+u P.h P.b P.z)*(X.a i*X.R i)-X.a i*(∑j,X.B i j^3):=by
  rw[X.bs];ring
 simp only[h,sum_sub_distrib,←mul_sum,X.ar,X.third_a]
 ring
lemma bst:∑i,∑j,X.B i j^2*X.G i j=
  E P.h P.b P.z*(g P.h P.b P.z*u P.h P.b P.z-D P.h P.b P.z):=by
 have h(i j:ι):X.B i j^2*X.G i j=
   (g P.h P.b P.z+u P.h P.b P.z)*X.B i j^3-X.B i j^4:=by
  rw[X.BG]
  split
  ·subst j;simp[X.hollow.diag]
  ·ring
 simp only[h,sum_sub_distrib,←mul_sum,X.third,X.fourth]
 ring
lemma gsum:∑i,∑j,X.G i j^2=
  E P.h P.b P.z*((g P.h P.b P.z)^2+
   E P.h P.b P.z*(P.h+q P.h P.z^2)+D P.h P.b P.z):=by
 have h(i j:ι):X.G i j^2=
   (g P.h P.b P.z+u P.h P.b P.z)*(X.B i j*X.G i j)-
   X.B i j^2*X.G i j+(if i=j then X.R i^2 else 0):=by
  by_cases h:i=j
  ·subst j;simp[X.Gdiag,X.hollow.diag]
  ·rw[if_neg h]
   have hb:=X.BG i j
   rw[if_neg h]at hb
   linear_combination X.G i j*hb
 simp only[h,sum_add_distrib,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,←mul_sum,
  X.bss,X.bst,X.sr2]
 ring
end Cloud
end MarkTrace.ProfileEval
end
section
namespace MarkTrace.ProfileEval
open Finset SliceMoments
namespace Cloud
variable {P : Base} {ι : Type} [Fintype ι] [DecidableEq ι] (X : Cloud P ι)
def field:MarkTrace.Field ι:=
 {c:=P.c
  u:=fun i=> P.l*X.a i
  B:=X.B
  zero:=by rw[←mul_sum,X.zero,mul_zero]
  hollow:=X.hollow
  center:=X.center}
lemma fu:X.field.U=P.l^2:=by
 change∑i,(P.l*X.a i)^2=P.l^2
 simp only[mul_pow,←mul_sum,X.sq,mul_one]
lemma fsField:X.field.S=E P.h P.b P.z:=by
 change(∑i,∑j,X.B i j^2)=_
 simp only[X.row,X.sr]
lemma fv (i:ι):X.field.v i= (P.l*E P.h P.b P.z)*X.a i:=by
 change ∑j,X.B i j*(P.l*X.a j)=_
 simp only[mul_left_comm (X.B i _) P.l,← mul_sum,X.eigen]
 ring
lemma fr(i:ι):X.field.R i=X.R i:=X.row i
set_option maxHeartbeats 750000 in
theorem graph(i:ℕ)(hi:i<23):
  X.field.graph i=model P.h P.b P.z P.c P.l 1 i:=by
 have h₅(i:ι):P.l*X.a i*X.R i=P.l*(X.a i*X.R i):=mul_assoc _ _ _
 have h₆(i:ι):
   P.l*E P.h P.b P.z*X.a i*X.R i=P.l*E P.h P.b P.z*(X.a i*X.R i):=
  mul_assoc _ _ _
 have h₇(i:ι):(P.l*X.a i)^2*X.R i=P.l^2*(X.a i^2*X.R i):=by ring
 have h₉(i:ι):
   P.l*X.a i*(P.l*E P.h P.b P.z*X.a i)=P.l^2*E P.h P.b P.z*X.a i^2:=by ring
 have h₁₁(i j:ι):
   P.l*X.a i*X.B i j*X.G i j=P.l*(X.a i*(X.B i j*X.G i j)):=by ring
 have h₁₄(i:ι):
   (P.l*X.a i)^2*(P.l*E P.h P.b P.z*X.a i)=
   P.l^3*E P.h P.b P.z*X.a i^3:=by ring
 have h₁₉(i j:ι):
   P.l*X.a i*X.B i j^3=P.l*(X.a i*X.B i j^3):=by ring
 have h₂₀(i j:ι):
   P.l*X.a i*(P.l*X.a j)*X.B i j^2=P.l^2*(X.a i*(X.B i j^2*X.a j)):=by ring
 have c:X.field.c=P.c:=rfl
 have w(i:ι):X.field.u i=P.l*X.a i:=rfl
 have b(i j:ι):X.field.B i j=X.B i j:=rfl
 have v(i j:ι):X.field.g i j=X.G i j:=rfl
 interval_cases i<;> simp only[MarkTrace.Field.graph,model,c,w,b,v,X.fu,X.fsField,X.fr,X.fv,
  one_pow,mul_one,one_mul]
 all_goals first
  |(rw[X.sr2])
  |(rw[X.bss])
  |(rw[X.gsum])
  |(rw[X.bst])
  |(rw[X.third])
  |(rw[X.fourth])
  |skip
 all_goals try simp only[h₅,h₆,h₇,h₉,h₁₁,h₁₄,h₁₉,h₂₀]
 all_goals try simp only[mul_pow,←mul_sum,
  X.ar,X.ar2,X.sq,X.bas,X.cube,X.third_a,X.second_a,X.quart]
 all_goals ring
lemma restricted(W:Finset ι):
  ∑i∈W,∑j∈W,X.B i j=
   (∑i∈W,X.a i)^2-(1-2*W.card*P.h)*P.z*(∑i∈W,X.a i)+
   P.b*W.card*(W.card*P.h-1):=by
 let s:=∑i∈W,X.a i
 have e(i:ι)(hi:i∈W):∑j∈W,X.B i j=
   (X.a i+P.h*P.z)*s+(W.card*P.h-1)*X.M i:=by
  unfold B
  rw[off_sum _ hi,X.diag]
  simp only[X.linear i,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  unfold s
  ring
 rw[sum_congr rfl e,sum_add_distrib,←sum_mul,←mul_sum]
 simp only[M,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
 unfold s
 ring
def value(P:Base)(k X:ℝ):=
 P.c+X*(P.l+X-2*(1-2*k*P.h)*P.z)+4*P.b*k*(k*P.h-1)
lemma on_slice (W:Finset ι):
  SliceMoments.score 0 P.c X.field.u X.B W=
   value P W.card (2*∑i∈W,X.a i):=by
 unfold SliceMoments.score
 simp only[Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,
  SliceMoments.L_zero,SliceMoments.Q_zero,X.restricted]
 change P.c+(2*∑i∈W,P.l*X.a i)+_=_
 rw[←mul_sum]
 unfold value
 ring
end Cloud
end MarkTrace.ProfileEval
end
section
namespace MarkTrace.ProfileEval
open Finset SliceMoments
variable {P : Base} {N k s : ℕ}
structure Candidate(P:Base)(N s:ℕ)where
 M:ℝ
 hM:0< M
 hn:(N:ℝ)*P.h=1
 hs:s≤ N
 spread:s*(1-s*P.h)*M^2=1
 shape:t P.h P.z=(1-2*s*P.h)*M
namespace Candidate
variable (D : Candidate P N s)
def alpha (A:Finset (Fin N))(i:Fin N):=
 (if i∈A then D.M else 0)-D.M*s*P.h
lemma sum (A W:Finset (Fin N)):
  ∑i∈W,D.alpha A i=D.M*((W∩A).card-W.card*s*P.h):=by
 unfold alpha
 rw[sum_sub_distrib,←sum_filter,filter_mem_eq_inter,sum_const,sum_const]
 simp only[nsmul_eq_mul]
 ring
def population (A:Finset (Fin N))(ha:A.card=s):Cloud P (Fin N):=
 {a:=D.alpha A
  nh:=by simpa only[Fintype.card_fin]using D.hn
  zero:=by
   rw[D.sum,univ_inter,ha,card_univ,Fintype.card_fin]
   linear_combination-D.M*s*D.hn
  square:=by
   intro i
   unfold alpha
   rw[D.shape]
   split<;> linear_combination P.h*D.spread}
def trial (k z:ℝ):=Cloud.value P k (2*D.M*(z-k*s*P.h))
lemma value_at (A:Finset (Fin N))(ha:A.card=s)(W:Finset (Fin N)):
  SliceMoments.score 0 P.c (D.population A ha).field.u (D.population A ha).field.B W=
    D.trial W.card (W∩A).card:=by
 refine((D.population A ha).on_slice W).trans ?_
 change Cloud.value P W.card (2*∑i∈W,D.alpha A i)=_
 rw[D.sum]
 unfold trial
 ring
end Candidate
end MarkTrace.ProfileEval
end
end Part06
namespace Part09
namespace MarkTrace.Short
open Finset
def PS(m:ℕ)(A:ℕ→ℕ→ℝ):Prop:=
 ∀x:Fin m→ℝ,0≤∑i,∑j,A i.val j.val*x i*x j
end MarkTrace.Short
section
namespace MarkTrace.Short
namespace Domain
section
def unitAt(m i:ℕ)(x:ℝ):=((2*(i:ℝ)+1)+x)/(2*m)
lemma unit_cover {m:ℕ} (hm:1 ≤ m) {u:ℝ} (hu:0 ≤ u) (hv:u≤1):
    ∃ i:ℕ,i < m ∧ ∃ x:ℝ,|x| ≤ 1 ∧ u=unitAt m i x:=by
  have mp:0<(m:ℝ):=by exact_mod_cast hm
  let z:ℝ:=(m:ℝ)*u
  have h0:0 ≤ z:=mul_nonneg mp.le hu
  have hmz:z ≤ (m:ℝ):=mul_le_of_le_one_right mp.le hv
  have step:∃ i:ℕ,i < m ∧ (i:ℝ) ≤ z ∧ z ≤ i+1:=by
    rcases eq_or_lt_of_le hmz with eq|lt
    · refine ⟨m-1,by omega,?_⟩
      rw [eq,Nat.cast_sub hm,Nat.cast_one];constructor <;> linarith
    exact ⟨⌊z⌋₊,Nat.floor_lt h0 |>.mpr lt,Nat.floor_le h0,(Nat.lt_floor_add_one z).le⟩
  obtain ⟨i,hi,lower,upper⟩:=step
  refine ⟨i,hi,2*z-(2*(i:ℝ)+1),abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  unfold unitAt z
  field_simp
  ring
end
end Domain
end MarkTrace.Short
end
section
namespace MarkTrace.Short.Packed
open Finset
abbrev Vec:=ℕ→ℕ
def base:ℕ:=2^256
def half:ℕ:=2^255
def cap:ℕ:=2^124
def scale:ℕ:=2^88
def length:ℕ:=127
def live (i:ℕ):Bool:=decide (i / 8≤7 ∧ i % 8 ≤ i / 8)
def trim(f:Vec):Vec:=fun i=> if live i then f i else 0
def mass(f:Vec):ℕ:=∑i∈range length,f i
def small(f:Vec):Prop:=∀i< length,f i< half
def fits(f:Vec):Prop:=∀i< length,f i< base
def clean(f:Vec):Prop:=∀i< length,live i=false→ f i=0
def packN:ℕ→ Vec→ℕ
 | 0,_=> 0
 | n+1,f=> f 0+base*packN n (fun i=> f (i+1))
def pack(f:Vec):ℕ:=packN length f
def digit(p i:ℕ):ℕ:=(p/base^i)%base
lemma base_pos:0< base:=by decide
lemma base_eq:base=2*half:=by decide
lemma half_pos:0< half:=by decide
lemma half_lt:half< base:=by decide
lemma cap_lt:cap< half:=by decide
lemma max_mass:cap*cap< half:=by decide
lemma step_pos:0< scale:=by decide
lemma packN_sum(n:ℕ)(f:Vec):
  packN n f=∑i∈range n,f i*base^i:=by
 induction n generalizing f with
 |zero=> simp[packN]
 |succ n ih=>
  rw[packN,sum_range_succ',ih,Finset.mul_sum,pow_zero,mul_one,add_comm]
  congr 1
  exact sum_congr rfl fun i _=> by rw[pow_succ];ring
lemma pack_sum(f:Vec):pack f=∑i∈range length,f i*base^i:=
 packN_sum _ _
lemma pack_zero:pack (fun _=>0)=0:=by simp[pack_sum]
lemma pack_ext {f g:Vec}(h:∀i< length,f i=g i):pack f=pack g:=by
 rw[pack_sum,pack_sum]
 exact sum_congr rfl fun i hi=> by rw[h i (mem_range.mp hi)]
lemma pack_add (f g:Vec):pack f+pack g=pack (fun i=> f i+g i):=by
 simp only[pack_sum,add_mul,sum_add_distrib]
lemma pack_mul (n:ℕ)(f:Vec):pack f*n=pack (fun i=> f i*n):=by
 simp only[pack_sum,sum_mul]
 exact sum_congr rfl fun i _=> by ring
lemma pack_sub {f g:Vec}(h:∀i< length,g i≤ f i):
  pack f-pack g=pack (fun i=> f i-g i):=by
 have he:pack f=pack (fun i=> f i-g i)+pack g:=by
  rw[pack_add]
  exact pack_ext fun i hi=>(Nat.sub_add_cancel (h i hi)).symm
 rw[he,Nat.add_sub_cancel]
lemma pack_div {f:Vec}{d:ℕ}(hd:0< d)(h:∀i< length,d∣f i):
  pack f/d=pack (fun i=> f i/d):=by
 have he:pack f=pack (fun i=> f i/d)*d:=by
  rw[pack_mul]
  exact pack_ext fun i hi=>(Nat.div_mul_cancel (h i hi)).symm
 rw[he,Nat.mul_div_cancel _ hd]
lemma mass_add (f g:Vec):mass (fun i=> f i+g i)=mass f+mass g:=by
 simp only[mass,sum_add_distrib]
lemma mass_mul (n:ℕ)(f:Vec):mass (fun i=> f i*n)=mass f*n:=by
 simp only[mass,sum_mul]
lemma le_mass (f:Vec) {i:ℕ} (hi:i < length):f i ≤ mass f:=
 single_le_sum (f:=f) (fun _ _=> Nat.zero_le _) (mem_range.mpr hi)
lemma mass_small {f:Vec}(h:mass f< half):small f:=
 fun _ hi=> lt_of_le_of_lt (le_mass f hi) h
lemma small.fits{f:Vec}(h:small f):fits f:=fun i hi=>(h i hi).trans half_lt
lemma pack_mod_rec (n:ℕ)(f:Vec):
  packN n f % (base-1)= (∑i∈range n,f i) % (base-1):=by
 have he:base % (base-1)=1:=by decide
 induction n generalizing f with
 | zero=> simp[packN]
 | succ n ih=>
  rw[packN,sum_range_succ',Nat.add_comm _ (f 0),Nat.add_mod,Nat.mul_mod,he,one_mul,ih,
   Nat.mod_mod,← Nat.add_mod]
lemma pack_mod {f:Vec}(h:mass f< base-1):pack f%(base-1)=mass f:=
 (pack_mod_rec length f).trans (Nat.mod_eq_of_lt h)
lemma mass_pair {f g:Vec}(h:mass f+mass g< half):
  (pack f+pack g)%(base-1)=mass f+mass g:=by
 rw[pack_add,pack_mod,mass_add]
 rw[mass_add]
 exact h.trans (by decide)
lemma low_mod(x y:ℕ)(hx:x< base):(x+base*y)%base=x:=by
 rw[Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]
lemma high_div(x y:ℕ)(hx:x< base):(x+base*y)/base=y:=by
 rw[Nat.add_mul_div_left _ _ base_pos,Nat.div_eq_of_lt hx,zero_add]
lemma packN_digit {n:ℕ} (f:Vec) (h:∀ i < n,f i < base)
  (i:ℕ) (hi:i < n):digit (packN n f) i=f i:=by
 induction n generalizing i f with
 | zero=> omega
 | succ n ih=>
  cases i with
  | zero=>
   rw [digit,packN,pow_zero,Nat.div_one]
   exact low_mod _ _ (h 0 (by omega))
  | succ i=>
   rw [digit,packN,pow_succ',← Nat.div_div_eq_div_mul,high_div _ _ (h 0 (by omega))]
   exact ih (fun j=> f (j+1)) (fun j hj=> h _ (by omega)) i (by omega)
lemma digit_pack {f:Vec}(hf:fits f){i:ℕ}(hi:i< length):
  digit (pack f) i=f i:=
 packN_digit f hf i hi
lemma and_digits(x y z w:ℕ)(hx:x< base)(hz:z< base):
  (x+base*y)&&&(z+base*w)=(x&&&z)+base*(y&&&w):=by
 have hm:((x+base*y)&&&(z+base*w))%base=(x&&&z):=by
  rw[show((x+base*y)&&&(z+base*w))%base=
   ((x+base*y)%base)&&&((z+base*w)%base)from Nat.and_mod_two_pow,
   low_mod _ _ hx,low_mod _ _ hz]
 have hd:((x+base*y)&&&(z+base*w))/base=(y&&&w):=by
  rw[show((x+base*y)&&&(z+base*w))/base=
   ((x+base*y)/base)&&&((z+base*w)/base)from Nat.and_div_two_pow,
   high_div _ _ hx,high_div _ _ hz]
 rw[←hm,←hd,Nat.mod_add_div]
lemma packN_and {n:ℕ} {f g:Vec} (hf:∀ i < n,f i < base) (hg:∀ i < n,g i < base):
  packN n f &&& packN n g=packN n (fun i=> f i &&& g i):=by
 induction n generalizing f g with
 | zero=> simp [packN]
 | succ n ih=>
  rw [packN,packN,packN,and_digits _ _ _ _ (hf 0 (by omega)) (hg 0 (by omega))]
  rw [ih (f:=fun i=> f (i+1)) (g:=fun i=> g (i+1))
   (fun i hi=> hf _ (by omega)) (fun i hi=> hg _ (by omega))]
lemma pack_and {f g:Vec}(hf:fits f)(hg:fits g):
  pack f&&&pack g=pack (fun i=> f i&&&g i):=
 packN_and hf hg
end MarkTrace.Short.Packed
end
section
namespace MarkTrace.Short.Packed
open Finset
lemma and_flag {x n:ℕ} (hx:x<2 * 2^n):
  x &&& 2^n=if 2^n ≤ x then 2^n else 0:=by
 have hp:0<2^n:=Nat.pow_pos (by decide)
 have hq:(x &&& 2^n) / 2^n=x / 2^n:=by
  have hd:x / 2^n<2:=(Nat.div_lt_iff_lt_mul hp).mpr hx
  rw [Nat.and_div_two_pow,Nat.div_self hp,Nat.and_one_is_mod,Nat.mod_eq_of_lt hd]
 have hr:(x &&& 2^n) % 2^n=0:=by
  rw [Nat.and_mod_two_pow,Nat.mod_self,Nat.and_zero]
 have hm:=Nat.mod_add_div (x &&& 2^n) (2^n)
 rw [hr,zero_add,hq] at hm
 split
 next h=>
  have h1:x / 2^n=1:=by
   have hl:1 ≤ x / 2^n:=(Nat.le_div_iff_mul_le hp).mpr (by simpa)
   have hu:x / 2^n<2:=(Nat.div_lt_iff_lt_mul hp).mpr hx
   omega
  rw [h1,Nat.mul_one] at hm
  exact hm.symm
 next h=>
  rw [Nat.div_eq_of_lt (Nat.lt_of_not_ge h),Nat.mul_zero] at hm
  exact hm.symm
lemma and_high {x:ℕ}(hx:x< half):
  x &&& (half-scale)=x/scale*scale:=by
 have hd:half-scale= (2^167-1)*scale:=by decide
 have hmod:(x &&& (half-scale)) % scale=0:=by
  rw[show(x &&& (half-scale)) % scale= (x % scale) &&& ((half-scale) % scale)
   from Nat.and_mod_two_pow,hd,Nat.mul_mod_left,Nat.and_zero]
 have hdiv:(x &&& (half-scale))/scale=x/scale:=by
  rw[show(x &&& (half-scale))/scale= (x/scale) &&& ((half-scale)/scale)
   from Nat.and_div_two_pow,hd,Nat.mul_div_cancel _ step_pos]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow
   ((Nat.div_lt_iff_lt_mul step_pos).mpr (by exact hx))
 have hm:=Nat.mod_add_div (x &&& (half-scale)) scale
 rw[hmod,zero_add,hdiv,Nat.mul_comm] at hm
 exact hm.symm
def mid:ℕ:=pack (fun _=> half)
def flags:ℕ:=pack (trim (fun _=> half))
def low:ℕ:=pack (trim (fun _=> half-1))
def choosePos(p q:ℕ):ℕ:=
 let h:=p+mid-q
 let f:=h&&&flags
 h&&&(f-(f>>>255))
def down (p:ℕ):ℕ:=(p&&&pack (fun _=> half-scale))>>>88
def cost(z:ℕ):ℕ:=if z%scale=0 then 0 else 1
def rounds (p:ℕ):ℕ:=
 let k:=pack (fun _=> scale-1)
 ((((p&&&k)+k)&&&pack (fun _=> scale))>>>88)%(base-1)
def keepMass(p:ℕ):ℕ:=(p&&&low)%(base-1)
lemma cost_le(z:ℕ):cost z≤1:=by unfold cost;split<;> decide
lemma mask_eq (i:ℕ)(x y:ℕ)(hx:x< half)(hy:y< half):
    (x+half-y) &&& trim (fun _=> half) i=if live i && decide (y≤ x) then half else 0:=by
  by_cases hi:live i=true
  · simp only[trim,hi,↓reduceIte,Bool.true_and,decide_eq_true_eq]
    have he:x+half-y<2*half:=by omega
    rw[show(x+half-y) &&& half=if half≤ x+half-y then half else 0
      from and_flag (n:=255) he]
    split<;> split<;> omega
  · simp[trim,hi]
lemma choose_digit (i x y:ℕ)(hx:x< half)(_hy:y< half):
  (x+half-y)&&&(if live i&&decide (y≤ x)then half-1 else 0)=
   if live i then x-y else 0:=by
 by_cases hh:live i=true
 ·simp only[hh,Bool.true_and,decide_eq_true_eq,↓reduceIte]
  split
  next h=>
   rw[show x+half-y=x-y+half by omega,show(x-y+half)&&&(half-1)=
    (x-y+half)%half from Nat.and_two_pow_sub_one_eq_mod _ 255,Nat.add_mod_right]
   exact Nat.mod_eq_of_lt (by omega)
  next h=> simp[Nat.sub_eq_zero_of_le (by omega:x≤ y)]
 ·simp[hh]
lemma choosePos_spec {f g:Vec} (hf:small f) (hg:small g):
  choosePos (pack f) (pack g)=pack (trim (fun i=> f i - g i)):=by
 let h:Vec:=fun i=> f i + half - g i
 let b:Vec:=fun i=> if live i && decide (g i ≤ f i) then half else 0
 let m:Vec:=fun i=> if live i && decide (g i ≤ f i) then half-1 else 0
 have hh:fits h:=by
  intro i hi
  have:=hf i hi
  unfold h
  rw [base_eq]
  omega
 have he:pack f + mid - pack g=pack h:=by
  rw [mid,pack_add,pack_sub]
  intro i hi
  have:=hg i hi
  omega
 have hb:pack h &&& flags=pack b:=by
  have hw:fits (trim (fun _=> half)):=by
   intro i _
   unfold trim
   split
   · exact half_lt
   · exact base_pos
  rw [flags,pack_and hh hw]
  exact pack_ext fun i hi=> mask_eq i (f i) (g i) (hf i hi) (hg i hi)
 have hm:pack b - (pack b >>> 255)=pack m:=by
  have hd (i:ℕ) (_:i < length):half ∣ b i:=by
   unfold b
   split <;> simp
  rw [Nat.shiftRight_eq_div_pow,← half,pack_div half_pos hd,
   pack_sub (fun i _=> Nat.div_le_self (b i) half)]
  apply pack_ext
  intro i _
  unfold b m
  split
  · rw [Nat.div_self half_pos]
  · simp
 have hmf:fits m:=by
  intro i _
  unfold m
  split <;> decide
 unfold choosePos
 dsimp only
 rw [he,hb,hm,pack_and hh hmf]
 exact pack_ext fun i hi=> choose_digit i (f i) (g i) (hf i hi) (hg i hi)
lemma down_spec {f:Vec}(hf:small f):
  down (pack f)=pack (fun i=> f i/scale):=by
 have he:pack f&&&pack (fun _=> half-scale)=
   pack (fun i=> f i/scale)*scale:=by
  rw[pack_and hf.fits (by intro i _;dsimp only;decide),pack_mul]
  exact pack_ext fun i hi=> and_high (hf i hi)
 rw[down,he,Nat.shiftRight_eq_div_pow,←scale,Nat.mul_div_cancel _ step_pos]
lemma keepMass_spec {f:Vec}(hf:small f)(hm:mass f< half):
  keepMass (pack f)=mass (trim f):=by
 have he:pack f &&& low=pack (trim f):=by
  have hl:fits (trim (fun _=> half-1)):=by
   intro i _
   unfold trim
   split
   · exact(by decide:half-1< base)
   · exact base_pos
  rw[low,pack_and hf.fits hl]
  apply pack_ext
  intro i hi
  unfold trim
  split
  · exact Nat.and_two_pow_sub_one_of_lt_two_pow (hf i hi)
  · exact Nat.and_zero _
 rw[keepMass,he,pack_mod]
 apply lt_of_le_of_lt _ (hm.trans (by decide:half< base-1))
 exact sum_le_sum fun i _=> by unfold trim;split<;> simp
lemma round_digit (x:ℕ):
  ((x % scale+ (scale-1)) &&& scale)=cost x*scale:=by
 have hm:=Nat.mod_lt x step_pos
 have hs:=step_pos
 have he:x % scale+ (scale-1)<2*scale:=by omega
 rw[show(x % scale+ (scale-1)) &&& scale=
   if scale≤ x % scale+ (scale-1) then scale else 0 from and_flag (n:=88) he]
 unfold cost
 split<;> split<;> simp<;> omega
lemma rounds_spec {f:Vec}(hf:small f):
  rounds (pack f)=mass (fun i=> cost (f i)):=by
 have he:pack f &&& pack (fun _=> scale-1)=pack (fun i=> f i % scale):=by
  rw[pack_and hf.fits (by intro i _;dsimp only;decide)]
  exact pack_ext fun i _=> Nat.and_two_pow_sub_one_eq_mod _ 88
 have hw:fits (fun i=> f i % scale+ (scale-1)):=by
  intro i _
  dsimp only
  have h:=Nat.mod_lt (f i) step_pos
  have h2:2*scale< base:=by decide
  omega
 have hr:(pack (fun i=> f i % scale+ (scale-1)) &&& pack (fun _=> scale))=
   pack (fun i=> cost (f i))*scale:=by
  rw[pack_and hw (by intro i _;dsimp only;decide),pack_mul]
  exact pack_ext fun i _=> round_digit _
 unfold rounds
 dsimp only
 rw[he,pack_add,hr,Nat.shiftRight_eq_div_pow,← scale,Nat.mul_div_cancel _ step_pos,pack_mod]
 apply lt_of_le_of_lt _ (show length< base-1 by decide)
 calc
  mass (fun i=> cost (f i))≤∑_i∈range length,(1:ℕ):=
   sum_le_sum fun _ _=> cost_le _
  _=length:=by simp
end MarkTrace.Short.Packed
namespace MarkTrace.Short.Packed
open Finset
def conv(f g:Vec):Vec:=fun i=>
 ∑j∈range length,∑k∈range length,if j+k=i then f j*g k else 0
lemma live_add{i j:ℕ}(hi:live i=true)(hj:live j=true):
  i+j< length:=by
 simp only[live,decide_eq_true_eq]at hi hj
 change i+j<127
 omega
lemma live_apart {i j:ℕ}(hi:live i=true)(hj:live j=true)
  (hk:live (i+j)=true):
  (i+j)%8=i%8+j%8∧
   (i+j)/8-(i+j)%8=(i/8-i%8)+(j/8-j%8):=by
 simp only[live,decide_eq_true_eq]at hi hj hk
 omega
def scan{α:Type}[CommSemiring α](f:Vec)(w:ℕ→α):α:=
 ∑i∈range length,(f i:α)*w i
lemma scan_conv {α:Type} [CommSemiring α] {f g:Vec} (hf:clean f) (hg:clean g)
    (w:ℕ → α) (hw:∀ i j,live i=true → live j=true → w (i+j)=w i * w j):
    scan (conv f g) w=scan f w * scan g w:=by
  unfold scan
  rw [Finset.sum_mul_sum]
  simp only [conv,Nat.cast_sum,Nat.cast_ite,Nat.cast_mul,Nat.cast_zero,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun i hi=> ?_)
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun j hj=> ?_)
  by_cases hu:live i=true
  · by_cases hv:live j=true
    · have hk:=live_add hu hv
      simp only [ite_mul,zero_mul,sum_ite_eq,mem_range,hk,↓reduceIte,hw i j hu hv]
      ring
    · simp [hg j (mem_range.mp hj) (by simpa using hv)]
  · simp [hf i (mem_range.mp hi) (by simpa using hu)]
lemma conv_pack {f g:Vec} (hf:clean f) (hg:clean g):
  pack f * pack g=pack (conv f g):=by
 simpa only [scan,Nat.cast_id,pack_sum] using
  (scan_conv hf hg (fun i=> base^i) (fun i j _ _=> pow_add _ _ _)).symm
lemma conv_mass {f g:Vec} (hf:clean f) (hg:clean g):
  mass (conv f g)=mass f * mass g:=by
 simpa only [scan,Nat.cast_id,mul_one,mass] using
  scan_conv hf hg (fun _=> (1:ℕ)) (fun _ _ _ _=> (one_mul _).symm)
def mono(x y:ℝ)(i:ℕ):ℝ:=x^(i/8-i%8)*y^(i%8)
def eval (f:Vec)(x y:ℝ):ℝ:=scan f (mono x y)
def diff(f g:Vec)(x y:ℝ):ℝ:=eval f x y-eval g x y
lemma eval_add (f g:Vec)(x y:ℝ):
  eval (fun i=> f i+g i) x y=eval f x y+eval g x y:=by
 simp only[eval,scan,Nat.cast_add,add_mul,sum_add_distrib]
lemma eval_mul (n:ℕ)(f:Vec)(x y:ℝ):
  eval (fun i=> f i*n) x y=eval f x y*n:=by
 simp only[eval,scan,Nat.cast_mul,sum_mul]
 exact sum_congr rfl fun i _=> by ring
lemma diff_sum(f g:Vec)(x y:ℝ):
  diff f g x y=∑i∈range length,((f i:ℝ)-g i)*mono x y i:=by
 simp only[diff,eval,scan,sub_mul,sum_sub_distrib]
lemma mono_bound {x y:ℝ} (hx:|x| ≤ 1) (hy:|y| ≤ 1) (i:ℕ):
  |mono x y i| ≤ 1:=by
 rw [mono,abs_mul,abs_pow,abs_pow]
 exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) hx) (by positivity)
  (pow_le_one₀ (abs_nonneg _) hy)
lemma eval_bound (f:Vec) {x y:ℝ} (hx:|x| ≤ 1) (hy:|y| ≤ 1):
  |eval f x y| ≤ mass f:=by
 rw [eval,scan,mass,Nat.cast_sum]
 apply (abs_sum_le_sum_abs _ _).trans
 refine sum_le_sum (fun i _=> ?_)
 rw [abs_mul,Nat.abs_cast]
 exact mul_le_of_le_one_right (Nat.cast_nonneg _) (mono_bound hx hy i)
lemma diff_bound (f g:Vec) {x y:ℝ} (hx:|x| ≤ 1) (hy:|y| ≤ 1):
  |diff f g x y| ≤ ((mass f + mass g:ℕ):ℝ):=by
 rw [diff,Nat.cast_add]
 exact (abs_sub _ _).trans (add_le_add (eval_bound f hx hy) (eval_bound g hx hy))
def clip (f g:Vec):Vec:=trim (fun i=> f i-g i)
def removed(f:Vec):Vec:=fun i=> if live i then 0 else f i
def quotient(f:Vec)(d:ℕ):Vec:=fun i=> f i/d
def residue(f:Vec)(d:ℕ):Vec:=fun i=> f i%d
def fees(f:Vec)(d:ℕ):Vec:=fun i=> if f i%d=0 then 0 else 1
lemma clip_clean (f g:Vec):clean (clip f g):=by
 intro i _ hi
 simp[clip,trim,hi]
lemma quotient_clean {f:Vec}(hc:clean f)(d:ℕ):clean (quotient f d):=by
 intro i hi hl
 simp[quotient,hc i hi hl]
lemma clip_mass (f g:Vec):mass (clip f g)≤ mass f:=by
 refine sum_le_sum fun i _=> ?_
 unfold clip trim
 split<;> simp
lemma quotient_mass (f:Vec)(d:ℕ):mass (quotient f d)≤ mass f:=
 sum_le_sum fun _ _=> Nat.div_le_self _ _
lemma clean_trim {f:Vec}(hc:clean f){i:ℕ}(hi:i< length):
  trim f i=f i:=by
 unfold trim
 split
 ·rfl
 next h=> exact(hc i hi (by simpa using h)).symm
lemma trim_split(f:Vec):(fun i=> trim f i+removed f i)=f:=by
 funext i
 unfold trim removed
 split<;> simp
lemma trim_mass_split (f:Vec):mass (trim f)+mass (removed f)=mass f:=by
 rw[←mass_add,trim_split]
lemma clip_diff (f g:Vec) (x y:ℝ):
    diff (clip f g) (clip g f) x y=diff (trim f) (trim g) x y:=by
  rw [diff_sum,diff_sum]
  apply sum_congr rfl
  intro i _
  unfold clip trim
  split
  · dsimp only
    rcases le_total (f i) (g i) with hl | hl
    · rw [Nat.sub_eq_zero_of_le hl,Nat.cast_zero,Nat.cast_sub hl]
      ring
    · rw [Nat.sub_eq_zero_of_le hl,Nat.cast_zero,Nat.cast_sub hl]
      ring
  · rfl
lemma clip_diff_clean {f g:Vec} (hf:clean f) (hg:clean g) (x y:ℝ):
  diff (clip f g) (clip g f) x y=diff f g x y:=by
 rw [clip_diff,diff_sum,diff_sum]
 exact sum_congr rfl fun _ hi=> by
  rw [clean_trim hf (mem_range.mp hi),clean_trim hg (mem_range.mp hi)]
lemma scan_double {f g:Vec} (hf:clean f) (hg:clean g) (w:ℕ → ℝ):
    scan (conv f g) w=
      ∑ i ∈ range length,∑ j ∈ range length,(f i:ℝ) * g j * w (i+j):=by
  unfold scan
  simp only [conv,Nat.cast_sum,Nat.cast_ite,Nat.cast_mul,Nat.cast_zero,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun i hi=> ?_)
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun j hj=> ?_)
  by_cases hu:live i=true
  · by_cases hv:live j=true
    · have hk:=live_add hu hv
      simp only [ite_mul,zero_mul,sum_ite_eq,mem_range,hk,↓reduceIte]
    · simp [hg j (mem_range.mp hj) (by simpa using hv)]
  · simp [hf i (mem_range.mp hi) (by simpa using hu)]
lemma trim_eval (f:Vec)(x y:ℝ):
  eval (trim f) x y=scan f (fun i=> if live i then mono x y i else 0):=by
 unfold eval scan
 apply sum_congr rfl
 intro i _
 simp only[trim]
 split<;> simp
lemma removed_scan (f:Vec):
  (mass (removed f):ℝ)=scan f (fun i=> if live i then 0 else 1):=by
 rw[mass,Nat.cast_sum]
 apply sum_congr rfl
 intro i _
 unfold removed
 dsimp only
 split<;> simp
lemma conv_lost {f g:Vec} (hf:clean f) (hg:clean g) {x y:ℝ}
    (hx:|x| ≤ 1) (hy:|y| ≤ 1):
    |eval f x y * eval g x y - eval (trim (conv f g)) x y| ≤ mass (removed (conv f g)):=by
  rw [trim_eval,removed_scan,scan_double hf hg,scan_double hf hg]
  unfold eval scan
  rw [Finset.sum_mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum (fun i hi=> ?_)
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum (fun j hj=> ?_)
  by_cases hu:live i=true
  · by_cases hv:live j=true
    · by_cases hk:live (i+j)=true
      · obtain ⟨hm,hd⟩:=live_apart hu hv hk
        have hw:mono x y (i+j)=mono x y i * mono x y j:=by
          unfold mono
          rw [hd,hm,pow_add,pow_add]
          ring
        rw [if_pos hk,if_pos hk,hw,mul_mul_mul_comm (f i:ℝ),sub_self,abs_zero,mul_zero]
      · rw [if_neg hk,if_neg hk,mul_zero,sub_zero,mul_one,mul_mul_mul_comm (f i:ℝ),
          abs_mul,abs_of_nonneg (show 0≤(f i:ℝ)*g j by positivity)]
        apply mul_le_of_le_one_right (by positivity)
        rw [abs_mul]
        exact mul_le_one₀ (mono_bound hx hy i) (abs_nonneg _) (mono_bound hx hy j)
    · simp [hg j (mem_range.mp hj) (by simpa using hv)]
  · simp [hf i (mem_range.mp hi) (by simpa using hu)]
lemma quotient_error (f g:Vec) {x y:ℝ} (hx:|x| ≤ 1) (hy:|y| ≤ 1)
  {d:ℕ} (hd:0 < d):
  |diff f g x y - diff (quotient f d) (quotient g d) x y * d| ≤
   ((d * (mass (fees f d) + mass (fees g d)):ℕ):ℝ):=by
 have he (k:Vec):eval (quotient k d) x y * d + eval (residue k d) x y=eval k x y:=by
  rw [← eval_mul,← eval_add]
  congr 1
  funext i
  change k i / d * d + k i % d=k i
  rw [Nat.mul_comm,Nat.div_add_mod]
 have hr (k:Vec):mass (residue k d) ≤ mass (fees k d) * d:=by
  rw [← mass_mul]
  apply sum_le_sum
  intro i _
  unfold residue fees
  split
  next h=> rw [h];exact Nat.zero_le _
  next=> rw [one_mul];exact (Nat.mod_lt _ hd).le
 rw [show diff f g x y - diff (quotient f d) (quotient g d) x y * d=
  diff (residue f d) (residue g d) x y from by
   unfold diff
   linarith only [he f,he g]]
 apply (diff_bound _ _ hx hy).trans
 rw [Nat.mul_comm,Nat.add_mul]
 exact Nat.cast_le.mpr (Nat.add_le_add (hr f) (hr g))
end MarkTrace.Short.Packed
namespace MarkTrace.Short
open Packed
open Finset
structure Jet where
 p:ℕ
 q:ℕ
 e:ℕ
 f:Vec
 g:Vec
 hp:p=pack f
 hq:q=pack g
 cf:clean f
 cg:clean g
 bound:mass f+mass g≤ cap
namespace Jet
def unit:ℕ:=2^88
def size(p q:ℕ):ℕ:=(p+q)%(base-1)
def norm(A:Jet):ℕ:=size A.p A.q+A.e
def slot(i:ℕ):ℕ:=
 ([0,8,9,16,17,18,24,25,26,27,32,33,34,35,36,40,41,42,43,44,45,48,49,50,51,52,53,54,56,57,58,59,60,61,62,63]:List ℕ)[i]?.getD length
def coeff (A:Jet)(i:ℕ):ℤ:=(digit A.p (slot i):ℤ)-digit A.q (slot i)
def pos (A:Jet):Bool:=decide ((A.norm:ℤ)<2*A.coeff 0)
def margin(A:Jet):ℕ:=2*(A.coeff 0).natAbs-A.norm
def poly(A:Jet)(x y:ℝ):=diff A.f A.g x y
def value(A:Jet)(x y:ℝ):=A.poly x y/unit
def Valid(A:Jet)(x y t:ℝ):Prop:=
 |x|≤1→|y|≤1→|(unit:ℝ)*t-A.poly x y|≤ A.e
def cut(A:Jet):Jet:={A with e:=0}
def enlarge(A:Jet)(e:ℕ):Jet:={A with e:=A.e+e}
def blank(e:ℕ):Jet:=
 ⟨0,0,e,fun _=>0,fun _=>0,pack_zero.symm,pack_zero.symm,by intro _ _ _;rfl,
  by intro _ _ _;rfl,by simp[mass]⟩
theorem size_eq{p q:ℕ}{f g:Vec}(hp:p=pack f)(hq:q=pack g)
  (hb:mass f+mass g< half):size p q=mass f+mass g:=by
 rw[size,hp,hq,mass_pair hb]
def assemble (p q e:ℕ)(f g:Vec)(hp:p=pack f)(hq:q=pack g)
  (cf:clean f)(cg:clean g)(hb:mass f+mass g< half):Jet:=
 if h:size p q≤ cap then
  ⟨p,q,e,f,g,hp,hq,cf,cg,by rwa[size_eq hp hq hb]at h⟩
 else blank (e+size p q)
theorem norm_eq (A:Jet):A.norm=mass A.f+mass A.g+A.e:=by
 rw[norm,size_eq A.hp A.hq (lt_of_le_of_lt A.bound cap_lt)]
theorem unit_pos:0<(unit:ℝ):=by unfold unit;positivity
theorem unit_pos_nat:0< unit:=by decide
lemma small_f (A:Jet):small A.f:=mass_small
 (lt_of_le_of_lt ((Nat.le_add_right _ _).trans A.bound) cap_lt)
lemma small_g (A:Jet):small A.g:=mass_small
 (lt_of_le_of_lt ((Nat.le_add_left _ _).trans A.bound) cap_lt)
lemma coeff_eq (A:Jet){i:ℕ}(hi:slot i< length):
  A.coeff i=(A.f (slot i):ℤ)-A.g (slot i):=by
 rw[coeff,A.hp,A.hq,digit_pack A.small_f.fits hi,digit_pack A.small_g.fits hi]
lemma abs_sum {a b c d:ℝ}(h:|a|≤ c)(k:|b|≤ d):|a+b|≤ c+d:=
 (abs_add_le _ _).trans (add_le_add h k)
lemma abs_prod {a b c d:ℝ} (h:|a| ≤ c) (k:|b| ≤ d):|a*b| ≤ c*d:=by
 rw [abs_mul]
 exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)
lemma eval_abs_z(z:ℤ):|(z:ℝ)|=(z.natAbs:ℝ):=by
 rw[←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
variable {x y s t:ℝ} {A B:Jet}
theorem poly_bound(A:Jet)(hx:|x|≤1)(hy:|y|≤1):
  |A.poly x y|≤((mass A.f+mass A.g:ℕ):ℝ):=
 diff_bound _ _ hx hy
theorem Valid.scaled_abs_le (h:A.Valid x y t) (hx:|x| ≤ 1) (hy:|y| ≤ 1):
  |(unit:ℝ)*t| ≤ A.norm:=by
 rw [norm_eq,Nat.cast_add,add_comm]
 simpa only [sub_add_cancel] using abs_sum (h hx hy) (A.poly_bound hx hy)
theorem Valid.abs_le(h:A.Valid x y t)(hx:|x|≤1)(hy:|y|≤1):
  |t|≤(A.norm:ℝ)/unit:=by
 have hs:=h.scaled_abs_le hx hy
 rw[abs_mul,abs_of_pos unit_pos,mul_comm]at hs
 exact(le_div_iff₀ unit_pos).mpr hs
lemma blank_poly(e:ℕ)(x y:ℝ):(blank e).poly x y=0:=
 sub_self _
theorem blank_valid{e:ℕ}(h:|x|≤1→|y|≤1→|(unit:ℝ)*t|≤ e):
  (blank e).Valid x y t:=by
 intro hx hy
 rw[blank_poly,sub_zero]
 exact h hx hy
theorem assemble_valid {p q e:ℕ} {f g:Vec} {hp:p=pack f} {hq:q=pack g}
    {cf:clean f} {cg:clean g} {hb:mass f + mass g < half}
    (h:|x| ≤ 1 → |y| ≤ 1 → |(unit:ℝ)*t - diff f g x y| ≤ e):
    (assemble p q e f g hp hq cf cg hb).Valid x y t:=by
  unfold assemble
  split
  · exact h
  · apply blank_valid
    intro hx hy
    rw [size_eq hp hq hb,Nat.cast_add]
    simpa only [sub_add_cancel] using abs_sum (h hx hy) (diff_bound f g hx hy)
theorem valid_value (A:Jet)(x y:ℝ):A.Valid x y (A.value x y):=by
 intro _ _
 rw[value,mul_div_cancel₀ _ unit_pos.ne',sub_self,abs_zero]
 exact Nat.cast_nonneg _
theorem valid_cut (A:Jet)(x y:ℝ):A.cut.Valid x y (A.value x y):=
 A.cut.valid_value x y
theorem Valid.enlarge (h:A.Valid x y t){z:ℕ}(he:|(unit:ℝ)* (s-t)| ≤ z):
  (A.enlarge z).Valid x y s:=by
 intro hx hy
 change |(unit:ℝ)*s-A.poly x y| ≤ ((A.e+z:ℕ):ℝ)
 rw[Nat.cast_add,show(unit:ℝ)*s-A.poly x y=
  ((unit:ℝ)*t-A.poly x y)+unit*(s-t) by ring]
 exact abs_sum (h hx hy) he
end Jet
end MarkTrace.Short
namespace MarkTrace.Short.Jet
open Packed Finset
variable {x y s t:ℝ} {A B:Jet}
def part(A:Jet)(i:ℕ):ℝ:=(A.f i:ℝ)-A.g i
lemma part_coeff (A:Jet){i:ℕ}(hi:slot i< length):
  A.part (slot i)=(A.coeff i:ℝ):=by
 rw[part,A.coeff_eq hi,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
lemma Valid.project (h:A.Valid x y t) (hx:|x| ≤ 1) (hy:|y| ≤ 1)
  (s:Finset ℕ) (hs:s ⊆ range length):
  |(unit:ℝ)*t - ∑ i ∈ s,A.part i * mono x y i| +
   ∑ i ∈ s,|A.part i| ≤ (A.norm:ℝ):=by
 let w:=fun i=> A.part i * mono x y i
 have he:(∑ i ∈ range length \ s,w i) + ∑ i ∈ s,w i=A.poly x y:=by
  rw [sum_sdiff hs]
  exact (diff_sum _ _ _ _).symm
 have hu:|(unit:ℝ)*t - ∑ i ∈ s,w i| ≤
   (A.e:ℝ) + ∑ i ∈ range length \ s,|A.part i|:=by
  have hl:|∑ i ∈ range length \ s,w i| ≤ ∑ i ∈ range length \ s,|A.part i|:=by
   refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _=> ?_)
   unfold w
   rw [abs_mul]
   exact mul_le_of_le_one_right (abs_nonneg _) (mono_bound hx hy i)
  have hr:=abs_sum (h hx hy) hl
  rw [show (unit:ℝ)*t - A.poly x y + (∑ i ∈ range length \ s,w i)=
   (unit:ℝ)*t - ∑ i ∈ s,w i by rw [← he];ring] at hr
  exact hr
 apply (add_le_add_left hu _).trans
 rw [add_assoc,sum_sdiff hs,norm_eq,Nat.cast_add,add_comm _ (A.e:ℝ),Nat.cast_add]
 apply add_le_add le_rfl
 rw [mass,mass,Nat.cast_sum,Nat.cast_sum,← sum_add_distrib]
 exact sum_le_sum fun i _=> by
  rw [part]
  simpa only [Nat.abs_cast] using abs_sub (A.f i:ℝ) (A.g i:ℝ)
lemma Valid.center_bound (h:A.Valid x y t) (hx:|x| ≤ 1) (hy:|y| ≤ 1):
  |(unit:ℝ)*t - A.coeff 0| + |(A.coeff 0:ℝ)| ≤ A.norm:=by
 have hb:=h.project hx hy {0} (by simp [length])
 have h0:A.part 0=(A.coeff 0:ℝ):=A.part_coeff (i:=0) (by decide)
 simpa [h0,mono] using hb
theorem Valid.positive (h:A.Valid x y t)(hx:|x| ≤1)(hy:|y| ≤1)
  (hp:A.pos=true):0< t:=by
 have hp': (A.norm:ℤ)<2*A.coeff 0:=of_decide_eq_true hp
 have hR:(A.norm:ℝ)<2* (A.coeff 0:ℝ):=by exact_mod_cast hp'
 have hb:=h.center_bound hx hy
 have hs:=neg_le_abs ((unit:ℝ)*t-A.coeff 0)
 have hc:=le_abs_self (A.coeff 0:ℝ)
 exact pos_of_mul_pos_right (by linarith only[hR,hb,hs,hc]:0<(unit:ℝ)*t) unit_pos.le
theorem Valid.margin_le (h:A.Valid x y t) (hx:|x| ≤ 1) (hy:|y| ≤ 1):
    (A.margin:ℝ) ≤ (unit:ℝ)*|t|:=by
  by_cases hm:2 * (A.coeff 0).natAbs ≤ A.norm
  · rw [margin,Nat.sub_eq_zero_of_le hm,Nat.cast_zero]
    exact mul_nonneg unit_pos.le (abs_nonneg _)
  rw [margin,Nat.cast_sub (by omega:A.norm≤2 * (A.coeff 0).natAbs),
    Nat.cast_mul,Nat.cast_ofNat,← eval_abs_z]
  have hb:=h.center_bound hx hy
  have hc:=abs_sub_abs_le_abs_sub (A.coeff 0:ℝ) ((unit:ℝ)*t)
  rw [abs_sub_comm,abs_mul,abs_of_pos unit_pos] at hc
  linarith only [hb,hc]
theorem Valid.nonzero (h:A.Valid x y t) (hx:|x| ≤ 1) (hy:|y| ≤ 1)
  (hp:0 < A.margin):t ≠ 0:=by
 have hb:=h.margin_le hx hy
 rintro rfl
 rw [abs_zero,mul_zero] at hb
 exact (not_lt.mpr hb) (by exact_mod_cast hp)
end MarkTrace.Short.Jet
namespace MarkTrace.Short.Jet
open Packed Finset
variable {x y s t:ℝ} {A B:Jet}
def neg(A:Jet):Jet:=
 ⟨A.q,A.p,A.e,A.g,A.f,A.hq,A.hp,A.cg,A.cf,(add_comm _ _).trans_le A.bound⟩
theorem Valid.neg (h:A.Valid x y t):A.neg.Valid x y (-t):=by
 intro hx hy
 change|(unit:ℝ)*(-t)-(eval A.g x y-eval A.f x y)|≤ A.e
 rw[show eval A.g x y-eval A.f x y=-(A.poly x y)by rw[poly,diff,neg_sub],
  mul_neg,neg_sub_neg,abs_sub_comm]
 exact h hx hy
def plus(f g:Vec):Vec:=fun i=> f i+g i
lemma plus_clean {f g:Vec}(hf:clean f)(hg:clean g):clean (plus f g):=by
 intro i hi hn
 rw[plus,hf _ hi hn,hg _ hi hn,zero_add]
lemma add_bound (A B:Jet):
  mass (plus A.f B.f)+mass (plus A.g B.g)< half:=by
 have h:=A.bound
 have h':=B.bound
 have hh:2*cap< half:=by decide
 unfold plus
 rw[mass_add,mass_add]
 omega
lemma clip_bound {f g:Vec} (h:mass f + mass g < half):
  mass (clip f g) + mass (clip g f) < half:=
 lt_of_le_of_lt (Nat.add_le_add (clip_mass _ _) (clip_mass _ _)) h
lemma choose_eq {p q:ℕ} {f g:Vec} (hp:p=pack f) (hq:q=pack g)
  (h:mass f + mass g < half):
  choosePos p q=pack (clip f g):=by
 rw [hp,hq]
 exact choosePos_spec (mass_small (by omega)) (mass_small (by omega))
def add (A B:Jet):Jet:=
 let p:=A.p + B.p
 let q:=A.q + B.q
 let f:=plus A.f B.f
 let g:=plus A.g B.g
 have hf:p=pack f:=by unfold p f plus;rw [A.hp,B.hp,pack_add]
 have hg:q=pack g:=by unfold q g plus;rw [A.hq,B.hq,pack_add]
 have hb:mass f + mass g < half:=add_bound A B
 assemble (choosePos p q) (choosePos q p) (A.e+B.e) (clip f g) (clip g f)
  (choose_eq hf hg hb) (choose_eq hg hf (by omega)) (clip_clean _ _) (clip_clean _ _)
  (clip_bound hb)
def sub(A B:Jet):Jet:=A.add B.neg
theorem Valid.add (h:A.Valid x y s) (k:B.Valid x y t):(A.add B).Valid x y (s+t):=by
 have hp:A.p+B.p=pack (plus A.f B.f):=by unfold plus;rw [A.hp,B.hp,pack_add]
 have hq:A.q+B.q=pack (plus A.g B.g):=by unfold plus;rw [A.hq,B.hq,pack_add]
 have hm:=add_bound A B
 refine assemble_valid (hp:=choose_eq hp hq hm) (hq:=choose_eq hq hp (by omega))
  (cf:=clip_clean _ _) (cg:=clip_clean _ _) (hb:=clip_bound hm) ?_
 intro hx hy
 rw [clip_diff_clean (plus_clean A.cf B.cf) (plus_clean A.cg B.cg)]
 have he:(unit:ℝ)*(s+t) - diff (plus A.f B.f) (plus A.g B.g) x y=
   (unit*s-A.poly x y) + (unit*t-B.poly x y):=by
  unfold plus
  simp only [poly,diff,eval_add]
  ring
 rw [he,Nat.cast_add]
 exact abs_sum (h hx hy) (k hx hy)
theorem Valid.sub (h:A.Valid x y s)(k:B.Valid x y t):(A.sub B).Valid x y (s-t):=by
 rw[sub_eq_add_neg]
 exact h.add k.neg
def timesNat (A:Jet)(k:ℕ):Jet:=
 if h:size A.p A.q*k≤ cap then
  ⟨A.p*k,A.q*k,A.e*k,fun i=> A.f i*k,fun i=> A.g i*k,
   by rw[A.hp,pack_mul],by rw[A.hq,pack_mul],
   by intro i hi hn;dsimp only;rw[A.cf i hi hn,zero_mul],
   by intro i hi hn;dsimp only;rw[A.cg i hi hn,zero_mul],
   by
    rw[mass_mul,mass_mul,←add_mul]
    rwa[size_eq A.hp A.hq (lt_of_le_of_lt A.bound cap_lt)]at h⟩
 else blank (A.norm*k)
def scale(A:Jet)(k:ℤ):Jet:=
 if k<0 then(A.timesNat k.natAbs).neg else A.timesNat k.natAbs
theorem Valid.timesNat (h:A.Valid x y t) (k:ℕ):(A.timesNat k).Valid x y (t*k):=by
  unfold Jet.timesNat
  split
  · intro hx hy
    change |(unit:ℝ)*(t*k) - diff (fun i=> A.f i*k) (fun i=> A.g i*k) x y| ≤
      ((A.e*k:ℕ):ℝ)
    rw [diff,eval_mul,eval_mul,← sub_mul,← mul_assoc,← sub_mul,abs_mul,
      Nat.abs_cast,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (h hx hy) (Nat.cast_nonneg _)
  · apply blank_valid
    intro hx hy
    rw [← mul_assoc,abs_mul,Nat.abs_cast,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (h.scaled_abs_le hx hy) (Nat.cast_nonneg _)
theorem Valid.scale (h:A.Valid x y t)(k:ℤ):(A.scale k).Valid x y (t*k):=by
 unfold Jet.scale
 split
 next hk=>
  have he:(k:ℝ)=-(k.natAbs:ℝ):=by
   exact_mod_cast(show k=-(k.natAbs:ℤ)by omega)
  rw[he,mul_neg]
  exact(h.timesNat k.natAbs).neg
 next hk=>
  have he:(k:ℝ)=(k.natAbs:ℝ):=by
   rw[←Int.cast_natCast,Int.natAbs_of_nonneg (by omega:0≤ k)]
  rw[he]
  exact h.timesNat k.natAbs
end MarkTrace.Short.Jet
namespace MarkTrace.Short.Jet
open Packed Finset
def spot(j:ℕ):Vec:=fun i=> if j=i then 1 else 0
def point(j:ℕ)(hj:j< length)(hl:live j=true):Jet:=
 ⟨base^j,0,0,spot j,fun _=>0,
  by simp[pack_sum,spot,ite_mul,hj],pack_zero.symm,
  by
   intro i _ hi
   have hne:j≠i:=by intro e;rw[←e,hl]at hi;contradiction
   simp[spot,hne],
  by intro _ _ _;rfl,
  by simp[mass,spot,hj];decide⟩
def raw (v:ℤ):Jet:=(point 0 (by decide) (by decide)).scale v
def num (v:ℤ):Jet:=raw (v*unit)
theorem valid_point (j:ℕ) (hj:j < length) (hl:live j=true) (x y:ℝ):
  (point j hj hl).Valid x y (mono x y j / unit):=by
 intro _ _
 change |(unit:ℝ)*(mono x y j / unit) - diff (spot j) (fun _=> 0) x y| ≤ ((0:ℕ):ℝ)
 rw [mul_div_cancel₀ _ unit_pos.ne']
 simp [diff,eval,scan,spot,ite_mul,hj]
theorem valid_raw (z:ℤ) (x y:ℝ):(raw z).Valid x y ((z:ℝ)/unit):=by
 have he:(z:ℝ)/unit=mono x y 0 / unit * z:=by rw [div_mul_eq_mul_div];simp [mono]
 rw [he]
 exact (valid_point 0 (by decide) (by decide) x y).scale z
theorem valid_num (z:ℤ)(x y:ℝ):(num z).Valid x y (z:ℝ):=by
 have h:=valid_raw (z*unit) x y
 rw[Int.cast_mul,Int.cast_natCast,mul_div_cancel_right₀ _ unit_pos.ne'] at h
 exact h
end MarkTrace.Short.Jet
namespace MarkTrace.Short.Packed
open Finset
lemma pack_digits (n:ℕ)(p:ℕ)(hp:p< base^n):packN n (digit p)=p:=by
 induction n generalizing p with
 |zero=> rw[pow_zero]at hp;rw[packN];omega
 |succ n ih=>
  have hs:p/base< base^n:=by
   rw[Nat.div_lt_iff_lt_mul base_pos,←pow_succ]
   exact hp
  have he:(fun i=> digit p (i+1))=digit (p/base):=by
   funext i
   rw[digit,digit,pow_succ',Nat.div_div_eq_div_mul]
  rw[packN,he,ih _ hs,digit,pow_zero,Nat.div_one,Nat.mod_add_div]
def readMask:Vec:=trim (fun _=>2^125-1)
def inputMask:ℕ:=pack readMask
def inputWord(p:ℕ):ℕ:=(p%base^length)&&&inputMask
def readVec (p:ℕ):Vec:=fun i=> digit (p % base^length) i &&& readMask i
lemma inputWord_eq (p:ℕ):inputWord p=pack (readVec p):=by
 let q:=p % base^length
 have hq:q< base^length:=Nat.mod_lt _ (Nat.pow_pos base_pos)
 have hf:fits (digit q):=fun _ _=> Nat.mod_lt _ base_pos
 have hm:fits readMask:=by
  intro i _
  unfold readMask trim
  split
  · exact(by decide:2^125-1< base)
  · exact base_pos
 have he:=pack_and hf hm
 have hd:pack (digit q)=q:=pack_digits _ _ hq
 rw[hd] at he
 exact he
lemma readVec_clean (p:ℕ):clean (readVec p):=by
 intro i _ hi
 simp[readVec,readMask,trim,hi]
lemma readVec_bound (p:ℕ):mass (readVec p)≤ length*2^125:=by
 calc
  mass (readVec p)≤∑_i∈range length,(2^125:ℕ):=by
   apply sum_le_sum
   intro i _
   change _&&&readMask i≤2^125
   apply Nat.and_le_right.trans
   unfold readMask trim
   split
   ·exact(by decide:2^125-1≤(2^125:ℕ))
   ·exact Nat.zero_le _
  _=length*2^125:=by simp
end MarkTrace.Short.Packed
namespace MarkTrace.Short.Jet
open Packed
def word (p q e:ℕ):Jet:=
 assemble (inputWord p) (inputWord q) e (readVec p) (readVec q)
  (inputWord_eq p) (inputWord_eq q) (readVec_clean p) (readVec_clean q)
  (lt_of_le_of_lt (Nat.add_le_add (readVec_bound p) (readVec_bound q)) (by decide))
def storeList (n:ℕ)(neg:Bool):List ℤ→ℕ
 | []=> 0
 | z::l=>
   let v:=if neg then(-z).toNat else z.toNat
   ((v % 2^125) <<< (256*slot n))+storeList (n+1) neg l
def fastMake (a:List ℤ) (e:ℕ):Jet:=
 word (storeList 0 false (a.take 36)) (storeList 0 true (a.take 36)) e
end MarkTrace.Short.Jet
namespace MarkTrace.Short.Jet
open Packed Finset
variable {x y s t:ℝ} {A B:Jet}
def ceilp(e d:ℕ):ℕ:=(e+d-1)/d
theorem ceilp_bound (e:ℕ){d:ℕ}(hd:0< d):e≤ d*ceilp e d:=by
 have hm:=Nat.mod_lt (e+d-1) hd
 have he:=Nat.div_add_mod (e+d-1) d
 unfold ceilp
 omega
def divWord (p d:ℕ):ℕ:=
 if d=unit then down p else pack (fun i=> digit p i/d)
def divCost (p d:ℕ):ℕ:=
 if d=unit then rounds p else mass (fees (digit p) d)
lemma divWord_eq {p:ℕ}{f:Vec}(hp:p=pack f)(hf:small f)(d:ℕ):
  divWord p d=pack (quotient f d):=by
 rw[divWord,hp]
 split
 next hd=> rw[hd];exact down_spec hf
 next=>
  apply pack_ext
  intro i hi
  rw[digit_pack hf.fits hi]
  rfl
lemma divCost_eq {p:ℕ}{f:Vec}(hp:p=pack f)(hf:small f)(d:ℕ):
  divCost p d=mass (fees f d):=by
 rw[divCost,hp]
 split
 next hd=> rw[hd];exact rounds_spec hf
 next=>
  apply sum_congr rfl
  intro i hi
  rw[fees,digit_pack hf.fits (mem_range.mp hi)]
  rfl
lemma quotient_bound {f g:Vec} (h:mass f + mass g < half) (d:ℕ):
  mass (quotient f d) + mass (quotient g d) < half:=
 lt_of_le_of_lt (Nat.add_le_add (quotient_mass _ _) (quotient_mass _ _)) h
def divide (p q e d:ℕ) (f g:Vec) (hp:p=pack f) (hq:q=pack g)
  (cf:clean f) (cg:clean g) (hb:mass f + mass g < half):Jet:=
 assemble (divWord p d) (divWord q d) (ceilp e d + (divCost p d + divCost q d))
  (quotient f d) (quotient g d)
  (divWord_eq hp (mass_small (by omega)) d) (divWord_eq hq (mass_small (by omega)) d)
  (quotient_clean cf d) (quotient_clean cg d) (quotient_bound hb d)
theorem divide_valid {p q e d:ℕ} {f g:Vec} {hp:p=pack f} {hq:q=pack g}
  {cf:clean f} {cg:clean g} {hb:mass f + mass g < half}
  (hd:0 < d) (h:|x| ≤ 1 → |y| ≤ 1 → |(unit:ℝ)*t*d - diff f g x y| ≤ e):
  (divide p q e d f g hp hq cf cg hb).Valid x y t:=by
 have hf:small f:=mass_small (by omega)
 have hg:small g:=mass_small (by omega)
 refine assemble_valid (hp:=divWord_eq hp hf d) (hq:=divWord_eq hq hg d)
  (cf:=quotient_clean cf d) (cg:=quotient_clean cg d)
  (hb:=quotient_bound hb d) ?_
 intro hx hy
 rw [divCost_eq hp hf,divCost_eq hq hg]
 have hR:(0:ℝ) < d:=by exact_mod_cast hd
 apply (mul_le_mul_iff_left₀ hR).mp
 rw [← abs_of_pos hR,← abs_mul]
 rw [sub_mul,show (unit:ℝ)*t*d - diff (quotient f d) (quotient g d) x y*d=
  (unit*t*d - diff f g x y) +
   (diff f g x y - diff (quotient f d) (quotient g d) x y*d) by ring]
 apply (abs_sum (h hx hy) (quotient_error f g hx hy hd)).trans
 rw [abs_of_pos hR,mul_comm _ (d:ℝ)]
 have hs (z:ℕ):e + d*z ≤ d*(ceilp e d + z):=by
  rw [Nat.mul_add d (ceilp e d)]
  exact Nat.add_le_add (ceilp_bound e hd) le_rfl
 exact_mod_cast hs (mass (fees f d) + mass (fees g d))
def divNat (A:Jet)(d:ℕ):Jet:=
 divide A.p A.q A.e d A.f A.g A.hp A.hq A.cf A.cg (lt_of_le_of_lt A.bound cap_lt)
theorem Valid.divNat (h:A.Valid x y t) (_hx:|x| ≤ 1) (_hy:|y| ≤ 1)
  {d:ℕ} (hd:0 < d):(A.divNat d).Valid x y (t/d):=by
 refine divide_valid (hp:=A.hp) (hq:=A.hq) (cf:=A.cf) (cg:=A.cg)
  (hb:=lt_of_le_of_lt A.bound cap_lt) hd ?_
 intro hx hy
 rw [mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast hd.ne': (d:ℝ) ≠ 0)]
 exact h hx hy
end MarkTrace.Short.Jet
namespace MarkTrace.Short.Jet
open Packed Finset
variable {x y s t:ℝ} {A B:Jet}
def pConv (A B:Jet):Vec:=plus (conv A.f B.f) (conv A.g B.g)
def qConv (A B:Jet):Vec:=plus (conv A.f B.g) (conv A.g B.f)
lemma plus_mass (f g:Vec):mass (plus f g)=mass f+mass g:=mass_add _ _
lemma plus_eval (f g:Vec)(x y:ℝ):
  eval (plus f g) x y=eval f x y+eval g x y:=
 eval_add _ _ _ _
lemma pConv_eq (A B:Jet):A.p*B.p+A.q*B.q=pack (pConv A B):=by
 rw[A.hp,A.hq,B.hp,B.hq,conv_pack A.cf B.cf,conv_pack A.cg B.cg,pack_add]
 rfl
lemma qConv_eq (A B:Jet):A.p*B.q+A.q*B.p=pack (qConv A B):=by
 rw[A.hp,A.hq,B.hp,B.hq,conv_pack A.cf B.cg,conv_pack A.cg B.cf,pack_add]
 rfl
lemma conv_total (A B:Jet):
  mass (pConv A B)+mass (qConv A B)=
   (mass A.f+mass A.g)*(mass B.f+mass B.g):=by
 rw[pConv,qConv,plus_mass,plus_mass,conv_mass A.cf B.cf,conv_mass A.cg B.cg,
  conv_mass A.cf B.cg,conv_mass A.cg B.cf]
 ring
lemma conv_bound (A B:Jet):mass (pConv A B)+mass (qConv A B)< half:=by
 rw[conv_total]
 exact lt_of_le_of_lt (Nat.mul_le_mul A.bound B.bound) max_mass
lemma trim_plus (f g:Vec):trim (plus f g)=plus (trim f) (trim g):=by
 funext i
 simp only [trim,plus]
 split <;> simp
lemma removed_plus (f g:Vec):removed (plus f g)=plus (removed f) (removed g):=by
 funext i
 simp only [removed,plus]
 split <;> simp
lemma clip_product (A B:Jet) {x y:ℝ} (hx:|x| ≤ 1) (hy:|y| ≤ 1):
  |A.poly x y * B.poly x y -
   diff (clip (pConv A B) (qConv A B)) (clip (qConv A B) (pConv A B)) x y| ≤
   ((mass (removed (pConv A B)) + mass (removed (qConv A B)):ℕ):ℝ):=by
 have hp:=abs_sum (conv_lost A.cf B.cf hx hy) (conv_lost A.cg B.cg hx hy)
 have hq:=abs_sum (conv_lost A.cf B.cg hx hy) (conv_lost A.cg B.cf hx hy)
 unfold poly
 rw [clip_diff,pConv,qConv]
 simp only [trim_plus,removed_plus,plus_mass,Nat.cast_add,diff,plus_eval]
 have hm:=(abs_sub _ _).trans (add_le_add hp hq)
 apply le_trans _ hm
 apply le_of_eq
 congr 1
 ring
lemma keep_eq {p q:ℕ} {f g:Vec} (hp:p=pack f) (hq:q=pack g)
  (h:mass f + mass g < half):
  keepMass (p+q)=mass (trim f) + mass (trim g):=by
 have hm:mass (plus f g) < half:=by rwa [plus_mass]
 have h₀:p+q=pack (plus f g):=by rw [hp,hq,pack_add];rfl
 have he:trim (plus f g)=plus (trim f) (trim g):=by
  funext i
  simp only [trim,plus]
  split <;> simp
 rw [h₀,keepMass_spec (mass_small hm) hm,he,plus_mass]
def mul (A B:Jet):Jet:=
 let p:=A.p * B.p + A.q * B.q
 let q:=A.p * B.q + A.q * B.p
 let f:=pConv A B
 let g:=qConv A B
 let h:=conv_bound A B
 divide (choosePos p q) (choosePos q p) (A.norm * B.norm - keepMass (p+q)) unit
  (clip f g) (clip g f)
  (choose_eq (pConv_eq A B) (qConv_eq A B) h)
  (choose_eq (qConv_eq A B) (pConv_eq A B) (by rw [add_comm];exact h))
  (clip_clean _ _) (clip_clean _ _) (clip_bound h)
lemma residual_mass (A B:Jet):
  A.norm * B.norm - keepMass (A.p*B.p + A.q*B.q + (A.p*B.q + A.q*B.p))=
   (A.e * B.norm + (mass A.f + mass A.g) * B.e) +
   (mass (removed (pConv A B)) + mass (removed (qConv A B))):=by
 rw [keep_eq (pConv_eq A B) (qConv_eq A B) (conv_bound A B)]
 have h₁:=trim_mass_split (pConv A B)
 have h₂:=trim_mass_split (qConv A B)
 have h₃:=conv_total A B
 have he:A.norm * B.norm=A.e * B.norm + (mass A.f + mass A.g) * B.e +
   (mass (pConv A B) + mass (qConv A B)):=by
  rw [norm_eq,norm_eq,h₃]
  ring
 omega
theorem Valid.mul (h:A.Valid x y s) (k:B.Valid x y t)
  (hx:|x| ≤ 1) (hy:|y| ≤ 1):(A.mul B).Valid x y (s*t):=by
 have hb:=conv_bound A B
 have hb':mass (qConv A B) + mass (pConv A B) < half:=by omega
 refine divide_valid (hp:=choose_eq (pConv_eq A B) (qConv_eq A B) hb)
  (hq:=choose_eq (qConv_eq A B) (pConv_eq A B) hb')
  (cf:=clip_clean _ _) (cg:=clip_clean _ _) (hb:=clip_bound hb) unit_pos_nat ?_
 intro _ _
 have h₁:=abs_prod (h hx hy) (k.scaled_abs_le hx hy)
 have h₂:=abs_prod (A.poly_bound hx hy) (k hx hy)
 have h₃:=clip_product A B hx hy
 have he:(unit:ℝ)*(s*t)*unit -
   diff (clip (pConv A B) (qConv A B)) (clip (qConv A B) (pConv A B)) x y=
   ((unit*s-A.poly x y)*(unit*t) + A.poly x y*(unit*t-B.poly x y)) +
   (A.poly x y * B.poly x y -
    diff (clip (pConv A B) (qConv A B)) (clip (qConv A B) (pConv A B)) x y):=by ring
 rw [he,residual_mass,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
 exact abs_sum (abs_sum h₁ h₂) h₃
end MarkTrace.Short.Jet
namespace MarkTrace.Short.Jet
variable {A B:Jet} {x y s t:ℝ}
def residual (A P:Jet):Jet:=(num 1).sub (A.mul P)
def recip (A P:Jet):Jet:=P.enlarge (ceilp ((A.residual P).norm*unit) A.margin)
def improve (A P:Jet):Jet:=(P.mul ((num 2).sub (A.mul P))).cut
def guess (A:Jet)(z:ℤ):Jet:=
 let P:=A.improve (raw z)
 let Q:=A.improve P
 A.improve Q
def inv (A:Jet)(z:ℤ):Jet:=A.recip (A.guess z)
theorem Valid.recip (h:A.Valid x y t) (k:B.Valid x y s) (hx:|x| ≤ 1) (hy:|y| ≤ 1)
  (hm:0 < A.margin):(A.recip B).Valid x y (t⁻¹):=by
 have ht:=h.nonzero hx hy hm
 have h1:(num 1).Valid x y 1:=by simpa only [Int.cast_one] using valid_num 1 x y
 have hs:(A.residual B).Valid x y (1 - t*s):=h1.sub (h.mul k hx hy)
 have hp:(0:ℝ) < A.margin:=by exact_mod_cast hm
 have he:(unit:ℝ)*(t⁻¹ - s)*t=unit*(1 - t*s):=by
  field_simp
 apply k.enlarge
 apply (mul_le_mul_iff_left₀ hp).mp
 calc
  |(unit:ℝ)*(t⁻¹-s)| * A.margin ≤ |(unit:ℝ)*(t⁻¹-s)| * (unit*|t|):=
   mul_le_mul_of_nonneg_left (h.margin_le hx hy) (abs_nonneg _)
  _=|(unit:ℝ)*(1 - t*s)| * unit:=by
   rw [mul_comm (unit:ℝ) |t|,← mul_assoc,← abs_mul,he]
  _ ≤ ((A.residual B).norm:ℝ) * unit:=
   mul_le_mul_of_nonneg_right (hs.scaled_abs_le hx hy) unit_pos.le
  _ ≤ (ceilp ((A.residual B).norm * unit) A.margin:ℝ) * A.margin:=by
   rw [mul_comm _ (A.margin:ℝ)]
   exact_mod_cast ceilp_bound ((A.residual B).norm * unit) hm
theorem Valid.inv (h:A.Valid x y t)(z:ℤ)(hx:|x| ≤1)(hy:|y| ≤1)
  (hm:0< A.margin):(A.inv z).Valid x y (t⁻¹):=
 h.recip ((A.guess z).valid_value x y) hx hy hm
end MarkTrace.Short.Jet
end
section
namespace MarkTrace.Short.Jet
variable {x y s t:ℝ} {A B:Jet}
def reciprocal (a:Jet):=a.inv (((unit:ℤ)*unit)/a.coeff 0)
def divideBy(a b:Jet):=a.mul b.reciprocal
instance instOfNat(n:ℕ):OfNat Jet n:=⟨num n⟩
instance:Add Jet:=⟨add⟩
instance:Sub Jet:=⟨sub⟩
instance:Neg Jet:=⟨neg⟩
instance:Mul Jet:=⟨mul⟩
instance:Inv Jet:=⟨reciprocal⟩
instance:Div Jet:=⟨divideBy⟩
def power (a:Jet):ℕ→ Jet
 | 0=> num 1
 | 1=> a
 | k+2=> (power a (k+1)).mul a
instance:Pow Jet ℕ:=⟨power⟩
lemma valid_nat(n:ℕ)(x y:ℝ):(num n).Valid x y n:=by
 simpa only[Int.cast_natCast]using valid_num n x y
lemma valid_one(x y:ℝ):(1:Jet).Valid x y 1:=by
 change(num 1).Valid x y 1
 simpa only[Int.cast_one]using valid_num 1 x y
lemma Valid.pow (h:A.Valid x y t)(hx:|x|≤1)(hy:|y|≤1)(n:ℕ):
  (A^n).Valid x y (t^n):=by
 change(power A n).Valid x y _
 induction n with
 |zero=> rw[pow_zero];exact valid_one x y
 |succ n ih=>
  cases n
  ·rw[pow_one];exact h
  ·rw[pow_succ];exact ih.mul h hx hy
lemma Valid.reciprocal (h:A.Valid x y t)(hx:|x|≤1)(hy:|y|≤1)
  (hm:0< A.margin):(A⁻¹).Valid x y (t⁻¹):=h.inv _ hx hy hm
lemma Valid.divideBy (h:A.Valid x y s)(g:B.Valid x y t)
  (hx:|x| ≤1)(hy:|y| ≤1)(hm:0< B.margin):(A/B).Valid x y (s/t):=by
 rw[div_eq_mul_inv]
 exact h.mul (g.reciprocal hx hy hm) hx hy
lemma pos_margin(hp:A.pos=true):0< A.margin:=by
 have e:(A.norm:ℤ)<2*A.coeff 0:=of_decide_eq_true hp
 unfold margin
 omega
def sqrtLow (a:Jet):=Nat.sqrt (unit*a.margin)
def sqrtBy (a b:Jet):=
 b.cut.enlarge (ceilp ((a.sub (b.cut.mul b.cut)).norm * unit) (a.sqrtLow+b.cut.margin))
def improveRoot (a z:Jet):=
 ((z.mul ((num 3).sub ((a.mul z).mul z))).divNat 2).cut
def rootGuess (a:Jet):=
 let z:=raw (Nat.sqrt (unit^3/(a.coeff 0).toNat))
 let z:=a.improveRoot z
 let z:=a.improveRoot z
 let z:=a.improveRoot z
 (a.mul z).cut
def sqrt(a:Jet):=a.sqrtBy a.rootGuess
lemma Valid.sqrtLow (h:A.Valid x y t)(hx:|x| ≤1)(hy:|y| ≤1)
  (ht:0≤ t):(A.sqrtLow:ℝ)≤ (unit:ℝ)*Real.sqrt t:=by
 have he:(A.margin:ℝ)≤ (unit:ℝ)*t:=by
  simpa only[abs_of_nonneg ht] using h.margin_le hx hy
 have e:(A.sqrtLow:ℝ)^2≤(unit:ℝ)*A.margin:=by
  unfold Jet.sqrtLow
  exact_mod_cast Nat.sqrt_le' (unit*A.margin)
 apply le_of_sq_le_sq _ (mul_nonneg unit_pos.le (Real.sqrt_nonneg _))
 rw[mul_pow,Real.sq_sqrt ht,sq (unit:ℝ),mul_assoc]
 exact e.trans (mul_le_mul_of_nonneg_left he unit_pos.le)
lemma Valid.sqrtBy (h:A.Valid x y t) (hx:|x| ≤ 1) (hy:|y| ≤ 1)
  (ht:0 ≤ t) (hb:B.cut.pos=true):(A.sqrtBy B).Valid x y (Real.sqrt t):=by
 let u:=B.value x y
 let d:=A.sqrtLow+B.cut.margin
 let r:=A.sub (B.cut.mul B.cut)
 have g:B.cut.Valid x y u:=B.valid_cut x y
 have hu:=g.positive hx hy hb
 have hd:0 < d:=Nat.add_pos_right _ (pos_margin hb)
 have hD:(d:ℝ) ≤ (unit:ℝ)*(Real.sqrt t + u):=by
  have e:=g.margin_le hx hy
  rw [abs_of_pos hu] at e
  rw [mul_add]
  unfold d
  rw [Nat.cast_add]
  exact add_le_add (h.sqrtLow hx hy ht) e
 have he:r.Valid x y (t-u*u):=h.sub (g.mul g hx hy)
 apply g.enlarge
 apply le_of_mul_le_mul_right _ (show 0<(d:ℝ) by exact_mod_cast hd)
 calc
  _ ≤ |(unit:ℝ)*(Real.sqrt t-u)| * ((unit:ℝ)*(Real.sqrt t+u)):=
   mul_le_mul_of_nonneg_left hD (abs_nonneg _)
  _=|(unit:ℝ)*(t-u*u)| * unit:=by
   have hp:=add_nonneg (Real.sqrt_nonneg t) hu.le
   rw [mul_comm (unit:ℝ) (Real.sqrt t+u),← mul_assoc,← abs_of_nonneg hp,← abs_mul]
   congr 2
   linear_combination (unit:ℝ) * Real.sq_sqrt ht
  _ ≤ (r.norm:ℝ) * unit:=mul_le_mul_of_nonneg_right (he.scaled_abs_le hx hy) unit_pos.le
  _ ≤ (ceilp (r.norm*unit) d:ℝ)*d:=by
   rw [mul_comm _ (d:ℝ)]
   exact_mod_cast ceilp_bound (r.norm*unit) hd
lemma Valid.sqrt (h:A.Valid x y t)(hx:|x|≤1)(hy:|y|≤1)
  (ht:0≤ t)(hb:A.rootGuess.cut.pos=true):A.sqrt.Valid x y (Real.sqrt t):=
 h.sqrtBy hx hy ht hb
end MarkTrace.Short.Jet
end
section
namespace MarkTrace.Short.Cert
open Finset
abbrev Grid(α:Type):=ℕ→ℕ→α
def Sym{α:Type}(m:ℕ)(A:Grid α):Prop:=
 ∀i< m,∀j< m,A i j=A j i
def quad{m:ℕ}(A:Grid ℝ)(x:Fin m→ℝ):=
 ∑i,∑j,A i.val j.val*x i*x j
def ofZ(A:Grid ℤ):Grid ℝ:=fun i j=>(A i j:ℝ)
def smaller (A:Grid ℤ) (i j:ℕ):=
 A 0 0 * A (i+1) (j+1) - A 0 (i+1) * A 0 (j+1)
def pd:ℕ→ Grid ℤ→ Bool
 | 0,_=> true
 | m+1,A=> decide (0< A 0 0) && pd m (smaller A)
variable {m:ℕ} {A:Grid ℤ}
lemma Sym.smaller (h:Sym (m+1) A):Sym m (Cert.smaller A):=by
 intro i hi j hj
 unfold Cert.smaller
 rw [h (i+1) (by omega) (j+1) (by omega),mul_comm (A 0 (i+1))]
lemma pd_head (ok:pd (m+1) A=true):0< A 0 0:=
 by
 simp only[pd,Bool.and_eq_true,decide_eq_true_eq] at ok
 exact ok.1
lemma split_pivot (sy:Sym (m+1) A) (x:Fin (m+1) → ℝ):
  (A 0 0:ℝ)*quad (ofZ A) x=
  ((A 0 0:ℝ)*x 0 + ∑ i:Fin m,(A 0 (i.val+1):ℝ) * x i.succ)^2 +
  quad (ofZ (smaller A)) (fun i:Fin m=> x i.succ):=by
 let a:=(A 0 0:ℝ)
 let b:=fun i:Fin m=> (A 0 (i.val+1):ℝ)*x i.succ
 let t:=fun i j:Fin m=> (A (i.val+1) (j.val+1):ℝ)*x i.succ*x j.succ
 have q:quad (ofZ A) x=
   a*x 0*x 0 + x 0*(∑ i,b i) + (∑ i,b i)*x 0 + ∑ i,∑ j,t i j:=by
  simp only [quad,ofZ,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,
   sum_add_distrib,← add_assoc]
  have r (i:Fin m):A (i.val+1) 0=A 0 (i.val+1):=
   sy _ (by omega) _ (by omega)
  simp only [r,a,b,t,mul_sum,sum_mul]
  have same (i:Fin m):(A 0 (i.val+1):ℝ)*x 0*x i.succ=
    x 0*((A 0 (i.val+1):ℝ)*x i.succ):=by ring
  simp only [same]
  ring
 have u:quad (ofZ (smaller A)) (fun i:Fin m=> x i.succ)=
   a*(∑ i,∑ j,t i j) - (∑ i,b i)*(∑ i,b i):=by
  unfold quad
  rw [sum_mul,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _=> ?_
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _=> ?_
  simp only [a,b,t,ofZ,smaller,Int.cast_sub,Int.cast_mul]
  ring
 rw [q,u]
 change a * _= (a*x 0 + ∑ i,b i)^2 + _
 ring
theorem pd_sound (sy:Sym m A) (ok:pd m A=true) (x:Fin m → ℝ):
  0 ≤ quad (ofZ A) x:=by
 induction m generalizing A with
 | zero=> simp [quad]
 | succ m ih=>
  have pos:0<(A 0 0:ℝ):=by exact_mod_cast pd_head ok
  apply nonneg_of_mul_nonneg_right _ pos
  rw [split_pivot sy]
  simp only [pd,Bool.and_eq_true] at ok
  exact add_nonneg (sq_nonneg _) (ih sy.smaller ok.2 _)
def total:ℕ→ (ℕ→ℤ)→ℤ
 | 0,_=> 0
 | n+1,f=> total n f+f n
theorem total_cast(m:ℕ)(f:ℕ→ℤ):
  (total m f:ℝ)=∑i:Fin m,(f i.val:ℝ):=by
 induction m with
 |zero=> simp[total]
 |succ m ih=>
  rw[total,Int.cast_add,ih,Fin.sum_univ_castSucc]
  simp
def deduct (m:ℕ)(V E:Grid ℤ)(i j:ℕ):=
 if i=j then V i j-total m (E i)else V i j
lemma Sym.deduct {V E:Grid ℤ}(h:Sym m V):Sym m (Cert.deduct m V E):=by
 intro i hi j hj
 by_cases eq:i=j
 ·subst i;rfl
 simp only[Cert.deduct,if_neg eq,if_neg (Ne.symm eq),h i hi j hj]
end MarkTrace.Short.Cert
end
section
namespace MarkTrace.Short.Cert
open Finset MarkTrace.Short.Packed
def chooseUpper{α:Type}(B:Grid α):Grid α:=
 fun i j=> if i≤ j then B i j else B j i
theorem sym_upper {α:Type}(B:Grid α)(m:ℕ):Sym m (chooseUpper B):=by
 intro i _ j _
 simp only[chooseUpper]
 split_ifs<;> congr 1<;> omega
variable {m:ℕ} {A:Grid ℝ} {B:Grid Jet} {x y:ℝ}
def Encloses (m:ℕ)(B:Grid Jet)(x y:ℝ)(A:Grid ℝ):Prop:=
 ∀i< m,∀j< m,(B i j).Valid x y (A i j)
lemma Encloses.upper (h:Encloses m B x y A)(hs:Sym m A):
    Encloses m (chooseUpper B) x y A:=by
  intro i hi j hj
  unfold chooseUpper
  split
  · exact h i hi j hj
  · rw[hs i hi j hj]
    exact h j hj i hi
structure Good(m:ℕ)(A:Grid ℝ):Prop where
 nonneg:PS m A
 first:m=1→0< A 0 0
lemma Good.integer {V:Grid ℤ}(sy:Sym m V)(ok:pd m V=true):
  Good m (ofZ V):=by
 refine⟨pd_sound sy ok,?_⟩
 intro hm
 subst m
 unfold ofZ
 exact_mod_cast pd_head ok
lemma Good.unscale {c:ℝ}(p:0< c)(h:Good m (fun i j=> c*A i j)):
    Good m A:=by
  constructor
  · intro v
    have q:=h.nonneg v
    simp only[mul_assoc,←mul_sum] at q
    simpa only[mul_assoc] using nonneg_of_mul_nonneg_right q p
  · intro h1;exact pos_of_mul_pos_right (h.first h1) p.le
lemma cost_lower {E:Grid ℤ}{V H:Grid ℝ}{d:ℝ}
    (hs:Sym m E)
    (bound:∀i< m,∀j< m,|d*H i j- (V i j:ℝ)| ≤ (E i j:ℝ))(x:Fin m→ℝ):
    quad V x- (∑i:Fin m,∑j:Fin m,(E i j:ℝ)*x i*x i)≤ d*quad H x:=by
  have tree (i j:Fin m):
      (V i j:ℝ)*x i*x j-
        ((E i j:ℝ)*x i*x i+ (E j i:ℝ)*x j*x j)/2≤ d*(H i j*x i*x j):=by
    rw[hs j j.isLt i i.isLt]
    have e:=bound i i.isLt j j.isLt
    have non:=(abs_nonneg _).trans e
    have z:=abs_le.mp e
    rcases le_total 0 (x i*x j) with p | p
    · have a:=mul_le_mul_of_nonneg_right z.1 p
      have b:=mul_nonneg non (sq_nonneg (x i-x j))
      linarith only[a,b]
    · have a:=mul_le_mul_of_nonpos_right z.2 p
      have b:=mul_nonneg non (sq_nonneg (x i+x j))
      linarith only[a,b]
  have it:=sum_le_sum (s:=univ) fun i _=> sum_le_sum (s:=univ) fun j _=> tree i j
  simp only[sum_sub_distrib,←sum_div,sum_add_distrib,←mul_sum] at it
  have flip:(∑i:Fin m,∑j:Fin m,(E j i:ℝ)*x j*x j)=
      ∑i:Fin m,∑j:Fin m,(E i j:ℝ)*x i*x i:=sum_comm
  rw[flip,add_self_div_two] at it
  exact it
def reduced (m:ℕ)(V:Grid ℝ)(E:Grid ℤ):Grid ℝ:=
 fun i j=> V i j-if i=j then(total m (E i):ℝ)else 0
lemma quad_reduced (m:ℕ)(V:Grid ℝ)(E:Grid ℤ)(z:Fin m→ℝ):
  quad (reduced m V E) z=
   quad V z-∑i:Fin m,∑j:Fin m,(E i j:ℝ)*z i*z i:=by
 have aux (i j:Fin m):reduced m V E i j*z i*z j=
   V i j*z i*z j-
    if i=j then(total m (E i):ℝ)*z i*z i else 0:=by
  by_cases h:i=j
  · subst j;simp[reduced,sub_mul]
  · simp[reduced,h,(show i.val≠j.val from fun he=> h (Fin.ext he))]
 simp only[quad,aux,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,total_cast,sum_mul]
lemma from_reduced {E:Grid ℤ}{V:Grid ℝ}{d:ℝ}(hd:0< d)
    (he:Sym m E)
    (bound:∀i< m,∀j< m,|d*A i j-V i j| ≤ (E i j:ℝ))
    (good:Good m (reduced m V E)):Good m A:=by
  constructor
  · intro z
    apply nonneg_of_mul_nonneg_right _ hd
    have p:0≤ quad (reduced m V E) z:=good.nonneg z
    rw[quad_reduced] at p
    exact p.trans (cost_lower he bound z)
  · intro h
    subst m
    have a:=good.first rfl
    have b:=(abs_le.mp (bound 0 (by decide) 0 (by decide))).1
    simp only[reduced,if_true,total,zero_add] at a
    exact pos_of_mul_pos_right (show 0< d*A 0 0 by linarith only[a,b]) hd.le
def lanes(d:ℕ):Finset ℕ:=
 (range 64).filter fun u=> live u=true∧ u/8-u%8≤ d∧ u%8≤ d
def slot(a:Jet)(k:ℕ):ℤ:=(digit a.p k:ℤ)-digit a.q k
def loss(d:ℕ)(a:Jet):ℤ:=
 a.norm-∑j∈lanes d,|slot a j|
def estimate(d:ℕ)(a:Jet)(z:ℕ→ℝ):ℝ:=
 ∑i∈lanes d,(slot a i:ℝ)*z i
lemma lanes_subset (d:ℕ):lanes d⊆range length:=by
 intro i h
 exact mem_range.mpr ((mem_range.mp (mem_filter.mp h).1).trans_le (by decide))
lemma slot_real {k d:ℕ}(a:Jet)(h:k∈lanes d):
  (slot a k:ℝ)=a.part k:=by
 have hk:=mem_range.mp (lanes_subset _ h)
 have hp:small a.f:=mass_small (lt_of_le_of_lt ((Nat.le_add_right _ _).trans a.bound) cap_lt)
 have hq:small a.g:=mass_small (lt_of_le_of_lt ((Nat.le_add_left _ _).trans a.bound) cap_lt)
 rw[slot,a.hp,a.hq,digit_pack hp.fits hk,digit_pack hq.fits hk,
  Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
 rfl
lemma estimate_error (d:ℕ){a:Jet}{z:ℝ}(hz:a.Valid x y z)
  (hx:|x| ≤1)(hy:|y| ≤1):
  |(Jet.unit:ℝ)*z-estimate d a (mono x y)| ≤ (loss d a:ℝ):=by
 have h:=hz.project hx hy _ (lanes_subset d)
 have r:estimate d a (mono x y)=∑i∈lanes d,a.part i*mono x y i:=
  sum_congr rfl fun i h=> by rw[slot_real a h]
 rw[loss,Int.cast_sub,Int.cast_natCast,Int.cast_sum,r,le_sub_iff_add_le]
 have s:(∑i∈lanes d,((|slot a i|:ℤ):ℝ))=∑i∈lanes d,|a.part i|:=
  sum_congr rfl fun i h=> by rw[Int.cast_abs,slot_real a h]
 rw[s]
 exact h
end MarkTrace.Short.Cert
end
section
namespace MarkTrace.Short.Cert
variable {A:Grid ℝ} {x y:ℝ} {B:Grid Jet} {m:ℕ}
def center(B:Grid Jet)(i j:ℕ):=(B i j).coeff 0
def radius(B:Grid Jet)(i j:ℕ):ℤ:=(B i j).norm-|center B i j|
def baseline (m:ℕ) (B:Grid Jet):Bool:=
 pd m (deduct m (center B) (radius B))
theorem baseline_ok (hx:|x| ≤ 1) (hy:|y| ≤ 1) (h:Encloses m B x y A)
  (hs:Sym m B) (hp:baseline m B=true):Good m A:=by
 have sy:Sym m (center B):=fun i hi j hj=> by simp only [center,hs i hi j hj]
 have se:Sym m (radius B):=fun i hi j hj=> by simp only [radius,center,hs i hi j hj]
 have e (i) (hi:i < m) (j) (hj:j < m):
   |(Jet.unit:ℝ)*A i j - ofZ (center B) i j| ≤ (radius B i j:ℝ):=by
  rw [radius,Int.cast_sub,Int.cast_natCast,Int.cast_abs,le_sub_iff_add_le]
  exact (h i hi j hj).center_bound hx hy
 have g:=Good.integer (sy.deduct (E:=radius B)) hp
 apply from_reduced Jet.unit_pos se e
 have eq:reduced m (ofZ (center B)) (radius B)=
   ofZ (deduct m (center B) (radius B)):=by
  funext i j
  by_cases hij:i=j <;> simp [reduced,ofZ,deduct,hij]
 exact eq.symm ▸ g
def forallBelow(n:ℕ)(f:ℕ→ Bool):=(List.range n).all f
lemma below_spec {n:ℕ}{f:ℕ→ Bool}(h:forallBelow n f=true)
  {i:ℕ}(hi:i< n):f i=true:=List.all_eq_true.mp h i (List.mem_range.mpr hi)
end MarkTrace.Short.Cert
end
section
namespace MarkTrace.Short.Cert
open Finset
def lo(m a:ℕ):ℤ:=2*a-(m:ℤ)
def hi(m a:ℕ):ℤ:=2*a+2-(m:ℤ)
def Seg(m a:ℕ)(x u:ℝ):Prop:=
 0≤ u∧ u≤1∧(1-u)*lo m a+u*hi m a=m*x
lemma seg_cover {m:ℕ} (hm:1 ≤ m) {x:ℝ} (hx:|x| ≤ 1):
  ∃ a < m,∃ u,Seg m a x u:=by
 obtain ⟨xl,xr⟩:=abs_le.mp hx
 obtain ⟨a,ha,z,hz,he⟩:=Domain.unit_cover hm
  (show 0≤(x+1)/2 by linarith) (by linarith only [xr])
 obtain ⟨zl,zr⟩:=abs_le.mp hz
 refine ⟨a,ha,(z+1)/2,by linarith,by linarith,?_⟩
 have p:0<(m:ℝ):=by exact_mod_cast hm
 unfold Domain.unitAt at he
 field_simp at he
 unfold lo hi
 push_cast
 linarith only [he]
def beta(d:ℕ)(u:ℝ)(i:ℕ):ℝ:=u^i*(1-u)^(d-i)
def bary (d:ℕ)(u:ℝ)(f:ℕ→ℝ):=
 ∑i∈range (d+1),beta d u i*f i
def step (d:ℕ)(a b:ℤ)(f:ℕ→ℤ)(i:ℕ):=
 (if i≤ d then a*f i else 0)+(if i=0 then 0 else b*f (i-1))
lemma bary_step (d:ℕ)(a b:ℤ)(f:ℕ→ℤ)(u:ℝ):
    bary (d+1) u (fun i=> (step d a b f i:ℝ))=
      ((1-u)*a+u*b)*bary d u (fun i=> (f i:ℝ)):=by
  unfold bary step
  simp only[Int.cast_add,apply_ite (Int.cast (R:=ℝ)),Int.cast_mul,Int.cast_zero,mul_add,sum_add_distrib]
  rw[add_mul]
  congr 1
  · rw[sum_range_succ,if_neg (show ¬d+1≤ d by omega),mul_zero,add_zero,mul_sum]
    refine sum_congr rfl fun i h=> ?_
    have hi:=mem_range.mp h
    rw[if_pos (by omega:i≤ d)]
    unfold beta
    rw[show d+1-i=d-i+1 by omega,pow_succ]
    ring
  · rw[sum_range_succ',if_pos rfl,mul_zero,add_zero,mul_sum]
    refine sum_congr rfl fun i _=> ?_
    rw[if_neg (Nat.succ_ne_zero i),Nat.add_sub_cancel]
    unfold beta
    rw[show d+1-(i+1)=d-i by omega,pow_succ]
    ring
def coeff (m a:ℕ):ℕ → ℕ → ℕ → ℤ
 | 0,_=> fun j=> if j=0 then 1 else 0
 | d+1,0=> step d m m (coeff m a d 0)
 | d+1,k+1=> step d (lo m a) (hi m a) (coeff m a d k)
lemma bary_power {m a:ℕ}{x u:ℝ}(h:Seg m a x u)
  {d k:ℕ}(hk:k≤ d):
  bary d u (fun i=>(coeff m a d k i:ℝ))=(m:ℝ)^d*x^k:=by
 induction d generalizing k with
 |zero=>
  have:k=0:=by omega
  simp[this,bary,beta,coeff]
 |succ d ih=>
  cases k with
  |zero=>
   rw[coeff,bary_step,ih (Nat.zero_le _)]
   push_cast
   ring
  |succ k=>
   rw[coeff,bary_step,h.2.2,ih (by omega:k≤ d),pow_succ,pow_succ]
   ring
lemma bary_mul (d:ℕ)(u a:ℝ)(f:ℕ→ℝ):
  bary d u (fun i=> f i*a)=bary d u f*a:=by
 simp only[bary,mul_assoc,sum_mul]
lemma bary_lmul (d:ℕ)(u a:ℝ)(f:ℕ→ℝ):
  bary d u (fun i=> a*f i)=a*bary d u f:=by
 simp only[bary,mul_sum,mul_left_comm a]
lemma bary_sub (d:ℕ)(u:ℝ)(f g:ℕ→ℝ):
  bary d u (fun i=> f i-g i)=bary d u f-bary d u g:=by
 simp only[bary,mul_sub,sum_sub_distrib]
lemma bary_sum {ι:Type*}(s:Finset ι)(d:ℕ)(u:ℝ)(f:ι→ℕ→ℝ):
  bary d u (fun j=>∑i∈s,f i j)=∑i∈s,bary d u (f i):=by
 simp only[bary,mul_sum]
 rw[sum_comm]
lemma bary_nonneg {m a:ℕ} {x u:ℝ} (h:Seg m a x u)
  {d:ℕ} {f:ℕ → ℝ} (hf:∀ i ≤ d,0 ≤ f i):
  0 ≤ bary d u f:=by
 obtain ⟨hp,hq,_⟩:=h
 exact sum_nonneg fun i hi=> mul_nonneg
  (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hq) _))
  (hf i (by have:=mem_range.mp hi;omega))
lemma bary_pos {m a:ℕ} {x u:ℝ} (h:Seg m a x u)
    {d:ℕ} {f:ℕ → ℝ} (hf:∀ i ≤ d,0 < f i):
    0 < bary d u f:=by
  obtain ⟨hp,hq,_⟩:=h
  unfold bary
  refine sum_pos' (fun i hi=> mul_nonneg
    (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hq) _))
    (hf i (by have:=mem_range.mp hi;omega)).le) ?_
  rcases eq_or_lt_of_le hp with e|p
  · refine ⟨0,by simp,mul_pos ?_ (hf 0 (Nat.zero_le _))⟩
    simp [beta,←e]
  · refine ⟨d,by simp,mul_pos ?_ (hf d le_rfl)⟩
    simpa [beta] using pow_pos p d
end MarkTrace.Short.Cert
end
section
namespace MarkTrace.Short.Cert
open Finset MarkTrace.Short.Packed
variable {m d s t a b:ℕ} {x y u v:ℝ}
lemma Good.mix (h:Seg s a x u) (Z:ℕ → Grid ℝ)
    (g:∀ i ≤ d,Good m (Z i)):
    Good m (fun i j=> bary d u (fun q=> Z q i j)):=by
  constructor
  · intro z
    have t:=bary_nonneg h (d:=d) (f:=fun i=> quad (Z i) z) (fun i hi=> (g i hi).nonneg z)
    unfold quad at t
    simp only [bary_sum,bary_mul] at t
    exact t
  · intro hm;exact bary_pos h (fun i hi=> (g i hi).first hm)
def weight (d s a t b i j k:ℕ):=
 coeff s a d (k/8-k%8) i*coeff t b d (k%8) j
def mix (d:ℕ)(u v:ℝ)(f:Grid ℝ):=
 bary d u fun i=> bary d v (f i)
lemma mix_power (p:Seg s a x u)(q:Seg t b y v)
  {k:ℕ}(h:k∈lanes d):
  mix d u v (fun i j=>(weight d s a t b i j k:ℝ))=
   (s:ℝ)^d*t^d*mono x y k:=by
 obtain⟨_,_,hx,hy⟩:=mem_filter.mp h
 unfold mix weight
 simp only[Int.cast_mul,bary_lmul,bary_power q hy,bary_mul,bary_power p hx]
 unfold mono
 ring
lemma mix_sum {ι:Type*}(T:Finset ι)(f:ι→ Grid ℝ):
  mix d u v (fun i j=>∑k∈T,f k i j)=∑k∈T,mix d u v (f k):=by
 simp only[mix,bary_sum]
lemma mix_sub (f g:Grid ℝ):
  mix d u v (fun i j=> f i j-g i j)=mix d u v f-mix d u v g:=by
 simp only[mix,bary_sub]
lemma mix_mul (r:ℝ)(f:Grid ℝ):
  mix d u v (fun i j=> f i j*r)=mix d u v f*r:=by
 simp only[mix,bary_mul]
lemma mix_lmul (r:ℝ)(f:Grid ℝ):
  mix d u v (fun i j=> r*f i j)=r*mix d u v f:=by
 simp only[mix,bary_lmul]
def price(d:ℕ)(A:Jet)(w:ℕ→ℤ):ℤ:=
 ∑k∈lanes d,slot A k*w k
lemma mix_price (p:Seg s a x u)(q:Seg t b y v)(d:ℕ)(z:Jet):
  mix d u v (fun i j=>(price d z (weight d s a t b i j):ℝ))=
   (s:ℝ)^d*t^d*estimate d z (mono x y):=by
 simp only[price,Int.cast_sum,Int.cast_mul]
 rw[mix_sum,estimate,mul_sum]
 refine sum_congr rfl fun k hk=> ?_
 rw[mix_lmul,mix_power p q hk]
 ring
def fees (d:ℕ)(B:Grid Jet)(i j:ℕ):=loss d (B i j)
def paid (m d:ℕ)(B:Grid Jet)(w:ℕ→ℤ):Grid ℤ:=
 fun i j=> price d (B i j) w-w 0* (if i=j then total m (fees d B i) else 0)
lemma paid_sym {B:Grid Jet}(h:Sym m B)(d:ℕ)(w:ℕ→ℤ):
  Sym m (paid m d B w):=by
 intro i hi j hj
 by_cases e:i=j
 ·subst i;rfl
 simp only[paid,if_neg e,if_neg (Ne.symm e),h i hi j hj]
lemma mix_paid (p:Seg s a x u) (q:Seg t b y v) (m d:ℕ) (B:Grid Jet):
  (fun r l=> mix d u v (fun i j=> ofZ (paid m d B (weight d s a t b i j)) r l))=
  (fun r l=> (s:ℝ)^d * t^d *
   reduced m (fun i j=> estimate d (B i j) (mono x y)) (fees d B) r l):=by
 funext r l
 have h0:0 ∈ lanes d:=by simp [lanes,live]
 simp only [ofZ,paid,Int.cast_sub,Int.cast_mul]
 rw [mix_sub,mix_price p q,mix_mul,mix_power p q h0,reduced]
 simp only [mono,Nat.zero_div,Nat.zero_mod,Nat.sub_zero,pow_zero,mul_one,apply_ite (Int.cast (R:=ℝ)),Int.cast_zero]
 ring
lemma bound_cell {A:Grid ℝ} {B:Grid Jet} (p:Seg s a x u) (q:Seg t b y v)
  (hs:0 < s) (ht:0 < t) (hx:|x| ≤ 1) (hy:|y| ≤ 1)
  (hb:Sym m B) (h:Encloses m B x y A)
  (cert:∀ i ≤ d,∀ j ≤ d,pd m (paid m d B (weight d s a t b i j))=true):
  Good m A:=by
 have charge:Good m
   (fun r l=> mix d u v (fun i j=> ofZ (paid m d B (weight d s a t b i j)) r l)):=by
  exact Good.mix p (fun i r l=> bary d v (fun j=> ofZ (paid m d B (weight d s a t b i j)) r l))
   (fun i hi=> Good.mix q (fun j=> ofZ (paid m d B (weight d s a t b i j)))
    (fun j hj=> Good.integer (paid_sym hb _ _) (cert i hi j hj)))
 rw [mix_paid p q] at charge
 have hn:Sym m (fees d B):=by
  intro i hi j hj
  simp only [fees,hb i hi j hj]
 have hpos:0<(s:ℝ)^d*t^d:=by positivity
 exact from_reduced Jet.unit_pos hn
  (fun i hi j hj=> estimate_error d (h i hi j hj) hx hy)
  (Good.unscale hpos charge)
end MarkTrace.Short.Cert
end
section
namespace MarkTrace.Short.Cert
def checkRect (d s t m:ℕ)(B:Grid Jet):Bool:=
 forallBelow s fun a=> forallBelow t fun b=>
  forallBelow (d+1) fun i=> forallBelow (d+1) fun j=>
   pd m (paid m d B (weight d s a t b i j))
def ps (c m:ℕ) (B:Grid Jet):Bool:=
 if c=0 then baseline m (chooseUpper B)
 else checkRect (c%8) (c/8%8+1) (c/64+1) m (chooseUpper B)
def pp (c:ℕ)(z:Jet):Bool:=
 if c=0 then z.pos else ps c 1 (fun _ _=> z)
variable {m:ℕ} {A:ℕ → ℕ → ℝ} {B:ℕ → ℕ → Jet} {x y:ℝ} {c:ℕ}
lemma checked {d s t:ℕ} (hs:0 < s) (ht:0 < t)
  (hx:|x| ≤ 1) (hy:|y| ≤ 1)
  (h:Encloses m B x y A) (hb:Sym m B)
  (hp:checkRect d s t m B=true):Good m A:=by
 obtain ⟨a,ha,u,hu⟩:=seg_cover hs hx
 obtain ⟨b,hb',v,hv⟩:=seg_cover ht hy
 refine bound_cell (d:=d) hu hv hs ht hx hy hb h ?_
 intro i hi j hj
 exact below_spec (below_spec (below_spec (below_spec hp ha) hb')
  (Nat.lt_succ_of_le hi)) (Nat.lt_succ_of_le hj)
lemma ps_good (hx:|x| ≤ 1) (hy:|y| ≤ 1)
  (h:Encloses m B x y A) (hs:Sym m A) (hp:ps c m B=true):
  Good m A:=by
 have hb:=h.upper hs
 unfold ps at hp
 split at hp
 · exact baseline_ok hx hy hb (sym_upper B m) hp
 · exact checked (Nat.succ_pos _) (Nat.succ_pos _) hx hy hb (sym_upper B m) hp
theorem pp_spec {a:Jet} {t:ℝ} (hx:|x| ≤ 1) (hy:|y| ≤ 1)
  (h:a.Valid x y t) (hp:pp c a=true):0 < t:=by
 unfold pp at hp
 split at hp
 · exact h.positive hx hy hp
 · exact (ps_good (A:=fun _ _=> t) hx hy
   (fun _ _ _ _=> h) (fun _ _ _ _=> rfl) hp).first rfl
end MarkTrace.Short.Cert
end
end Part09
namespace Transfer
open Part09.MarkTrace.Short
class Calc(A:Type)extends Add A,Sub A,Mul A,Div A,Neg A,Inv A,Pow A ℕ where
 nat:ℕ→ A
 sqrt:A→ A
instance(priority:=low){A:Type}[Calc A](n:ℕ):OfNat A n:=⟨Calc.nat n⟩
noncomputable instance:Calc ℝ where
 nat n:=(n:ℝ)
 sqrt:=Real.sqrt
structure Box where
 j:Jet
 ok:Bool
def wrap(a:Jet):Box:=⟨a,true⟩
instance:Calc Box where
 nat n:=wrap (Jet.num n)
 add a b:=⟨a.j+b.j,a.ok&&b.ok⟩
 sub a b:=⟨a.j-b.j,a.ok&&b.ok⟩
 mul a b:=⟨a.j*b.j,a.ok&&b.ok⟩
 div a b:=⟨a.j/b.j,a.ok&&b.ok&&decide (0< b.j.margin)⟩
 neg a:=⟨-a.j,a.ok⟩
 inv a:=⟨a.j⁻¹,a.ok&&decide (0< a.j.margin)⟩
 pow a n:=⟨a.j^n,a.ok⟩
 sqrt a:=⟨a.j.sqrt,a.ok&&a.j.pos&&a.j.rootGuess.cut.pos⟩
section
variable {x y : ℝ} {hx : |x| ≤ 1} {hy : |y| ≤ 1}
structure Pair(x y:ℝ)(_hx:|x|≤1)(_hy:|y|≤1)where
 box:Box
 val:ℝ
 spec:box.ok=true→ box.j.Valid x y val
namespace Pair
def lift{a:Jet}{t:ℝ}(h:a.Valid x y t)(hx:|x|≤1)(hy:|y|≤1):
  Pair x y hx hy:=⟨wrap a,t,fun _=> h⟩
instance:Calc (Pair x y hx hy) where
 nat n:=lift (Jet.valid_nat n x y) hx hy
 add a b:= ⟨a.box+b.box,a.val+b.val,fun h=>
  (a.spec (Bool.and_eq_true_iff.mp h).1).add (b.spec (Bool.and_eq_true_iff.mp h).2)⟩
 sub a b:= ⟨a.box-b.box,a.val-b.val,fun h=>
  (a.spec (Bool.and_eq_true_iff.mp h).1).sub (b.spec (Bool.and_eq_true_iff.mp h).2)⟩
 neg a:= ⟨-a.box,-a.val,fun h=> (a.spec h).neg⟩
 mul a b:= ⟨a.box*b.box,a.val*b.val,fun h=>
  (a.spec (Bool.and_eq_true_iff.mp h).1).mul (b.spec (Bool.and_eq_true_iff.mp h).2) hx hy⟩
 div a b:= ⟨a.box/b.box,a.val/b.val,by
  intro h
  obtain⟨hab,hm⟩:=Bool.and_eq_true_iff.mp h
  obtain⟨ha,hb⟩:=Bool.and_eq_true_iff.mp hab
  exact(a.spec ha).divideBy (b.spec hb) hx hy (of_decide_eq_true hm)⟩
 inv a:= ⟨a.box⁻¹,a.val⁻¹,fun h=>
  (a.spec (Bool.and_eq_true_iff.mp h).1).reciprocal hx hy
   (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2)⟩
 pow a n:= ⟨a.box^n,a.val^n,fun h=> (a.spec h).pow hx hy n⟩
 sqrt a:= ⟨Calc.sqrt a.box,Real.sqrt a.val,by
  intro h
  obtain⟨hp,ht⟩:=Bool.and_eq_true_iff.mp h
  obtain⟨ha,hq⟩:=Bool.and_eq_true_iff.mp hp
  exact(a.spec ha).sqrt hx hy ((a.spec ha).positive hx hy hq).le ht⟩
end Pair
end
end Transfer
namespace Part09
section
section
namespace MarkTrace.Short.Contract
open Set
open scoped NNReal
private lemma step_deriv (u u₁ u₂:ℝ → ℝ → ℝ)
  (hd:∀ s t a b,HasDerivAt (fun q:ℝ=> u (s+q*a) (t+q*b))
   (u₁ s t*a+u₂ s t*b) 0)
  (s t a b q:ℝ):
  HasDerivAt (fun z:ℝ=> u (s+z*a) (t+z*b))
   (u₁ (s+q*a) (t+q*b)*a+u₂ (s+q*a) (t+q*b)*b) q:=by
 have h:=hd (s+q*a) (t+q*b) a b
 have h':=h.comp_of_eq q ((hasDerivAt_id' q).sub_const q) (sub_self q).symm
 simp only [Function.comp_def,mul_one] at h'
 have he (a x z:ℝ):x + q*a + (z-q)*a=x+z*a:=by ring
 simp only [he] at h'
 exact h'
private lemma segment_in (x r s t q:ℝ)(hs:|s-x| ≤ r)(ht:|t-x| ≤ r)
  (hq:q∈Ico (0:ℝ) 1):|s+q*(t-s)-x| ≤ r:=by
 rw[show s+q*(t-s)-x= (1-q)*(s-x)+q*(t-x) by ring]
 apply(abs_add_le _ _).trans
 rw[abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hq.2.le),abs_of_nonneg hq.1]
 exact(add_le_add (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hq.2.le))
  (mul_le_mul_of_nonneg_left ht hq.1)).trans (by linarith)
private lemma half_lipschitz (u u₁ u₂:ℝ → ℝ → ℝ) (x y r:ℝ)
  (hd:∀ s t a b,HasDerivAt (fun q:ℝ=> u (s+q*a) (t+q*b))
   (u₁ s t*a+u₂ s t*b) 0)
  (hb:∀ s t,|s-x| ≤ r → |t-y| ≤ r → |u₁ s t|+|u₂ s t| ≤ 1/2)
  (s t p q:ℝ) (hs:|s-x| ≤ r) (ht:|t-y| ≤ r)
  (hp:|p-x| ≤ r) (hq:|q-y| ≤ r):
  |u p q - u s t| ≤ 1/2 * max |p-s| |q-t|:=by
 have h:=norm_image_sub_le_of_norm_deriv_le_segment_01'
  (f:=fun z:ℝ=> u (s+z*(p-s)) (t+z*(q-t)))
  (C:=1/2 * max |p-s| |q-t|)
  (fun z _=> (step_deriv u u₁ u₂ hd s t (p-s) (q-t) z).hasDerivWithinAt)
 have h':=h (by
  intro z hz
  have hrow:=hb _ _ (segment_in x r s p z hs hp hz) (segment_in y r t q z ht hq hz)
  rw [Real.norm_eq_abs]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right hrow ((abs_nonneg _).trans (le_max_left _ _)))
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
   (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)))
 simpa only [Real.norm_eq_abs,one_mul,zero_mul,add_zero,
  show s+(p-s)=p by ring,show t+(q-t)=q by ring] using h'
private lemma fixed_box {Z:Type*} [MetricSpace Z] [CompleteSpace Z]
    (T:Z → Z) (c:Z) (r:ℝ) (hr:0 ≤ r)
    (h0:Dist.dist (T c) c ≤ r/2)
    (hl:∀ p q,Dist.dist p c ≤ r → Dist.dist q c ≤ r →
      Dist.dist (T p) (T q)≤1/2 * Dist.dist p q):
    ∃ p,Dist.dist p c ≤ r ∧ T p=p:=by
  let C:=Metric.closedBall c r
  have hc:c ∈ C:=Metric.mem_closedBall_self hr
  have hmaps:MapsTo T C C:=by
    intro p hp
    rw [Metric.mem_closedBall]
    apply (dist_triangle (T p) (T c) c).trans
    have hpc:=Metric.mem_closedBall.mp hp
    linarith only [hl p c hpc (Metric.mem_closedBall.mp hc),hpc,h0]
  let k:ℝ≥0:=⟨1/2,by norm_num⟩
  have htk:ContractingWith k (hmaps.restrict T C C):=by
    refine ⟨?_,LipschitzWith.of_dist_le_mul ?_⟩
    · change (1:ℝ)/2<1
      norm_num
    · intro p q
      exact hl p.val q.val (Metric.mem_closedBall.mp p.property)
        (Metric.mem_closedBall.mp q.property)
  obtain ⟨p,hp,hfix,_⟩:=ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmaps htk hc (edist_ne_top _ _)
  exact ⟨p,Metric.mem_closedBall.mp hp,hfix⟩
theorem stationary_root (f g f₁ f₂ g₁ g₂:ℝ → ℝ → ℝ) (x y r a b c d:ℝ)
    (hr:0 < r) (hdet:a*d-b*c ≠ 0)
    (hd:∀ s t u v,HasDerivAt (fun q:ℝ=> f (s+q*u) (t+q*v))
      (f₁ s t*u + f₂ s t*v) 0 ∧
      HasDerivAt (fun q:ℝ=> g (s+q*u) (t+q*v)) (g₁ s t*u + g₂ s t*v) 0)
    (hF:|a*f x y+b*g x y| ≤ r/2) (hG:|c*f x y+d*g x y| ≤ r/2)
    (hj:∀ s t,|s-x| ≤ r → |t-y| ≤ r →
      |1-(a*f₁ s t+b*g₁ s t)|+|a*f₂ s t+b*g₂ s t| ≤ 1/2 ∧
      |c*f₁ s t+d*g₁ s t|+|1-(c*f₂ s t+d*g₂ s t)| ≤ 1/2):
    ∃ s t,|s-x| ≤ r ∧ |t-y| ≤ r ∧ f s t=0 ∧ g s t=0:=by
  let U (s t:ℝ):=s - (a*f s t+b*g s t)
  let V (s t:ℝ):=t - (c*f s t+d*g s t)
  let T (z:ℝ × ℝ):=(U z.1 z.2,V z.1 z.2)
  have hu:=half_lipschitz U (fun s t=> 1-(a*f₁ s t+b*g₁ s t))
    (fun s t=> -(a*f₂ s t+b*g₂ s t)) x y r (by
      intro s t u v
      obtain ⟨df,dg⟩:=hd s t u v
      have hv:=(((hasDerivAt_id' (0:ℝ)).mul_const u).const_add s).sub
        ((df.const_mul a).add (dg.const_mul b))
      rw [show (1-(a*f₁ s t+b*g₁ s t))*u + -(a*f₂ s t+b*g₂ s t)*v=
        1*u - (a*(f₁ s t*u + f₂ s t*v) + b*(g₁ s t*u + g₂ s t*v)) by ring]
      exact hv)
    (fun s t h1 h2=> by rw [abs_neg];exact (hj s t h1 h2).1)
  have hv:=half_lipschitz V (fun s t=> -(c*f₁ s t+d*g₁ s t))
    (fun s t=> 1-(c*f₂ s t+d*g₂ s t)) x y r (by
      intro s t u v
      obtain ⟨df,dg⟩:=hd s t u v
      have hu:=(((hasDerivAt_id' (0:ℝ)).mul_const v).const_add t).sub
        ((df.const_mul c).add (dg.const_mul d))
      rw [show -(c*f₁ s t+d*g₁ s t)*u + (1-(c*f₂ s t+d*g₂ s t))*v=
        1*v - (c*(f₁ s t*u + f₂ s t*v) + d*(g₁ s t*u + g₂ s t*v)) by ring]
      exact hu)
    (fun s t h1 h2=> by rw [abs_neg];exact (hj s t h1 h2).2)
  have h0:Dist.dist (T (x,y)) (x,y) ≤ r/2:=by
    simp only [T,U,V,Prod.dist_eq,Real.dist_eq,sub_right_comm x _ x,
      sub_right_comm y _ y,sub_self,zero_sub,abs_neg]
    exact max_le hF hG
  have hl:∀ p q,Dist.dist p (x,y) ≤ r → Dist.dist q (x,y) ≤ r →
      Dist.dist (T p) (T q)≤1/2 * Dist.dist p q:=by
    intro p q
    simp only [T,Prod.dist_eq,Real.dist_eq,max_le_iff]
    rintro ⟨hp1,hp2⟩ ⟨hq1,hq2⟩
    exact ⟨hu _ _ _ _ hq1 hq2 hp1 hp2,hv _ _ _ _ hq1 hq2 hp1 hp2⟩
  obtain ⟨⟨s,t⟩,hb,he⟩:=fixed_box T (x,y) r hr.le h0 hl
  simp only [Prod.dist_eq,Real.dist_eq,max_le_iff] at hb
  have h1:s - (a*f s t+b*g s t)=s:=congrArg Prod.fst he
  have h2:t - (c*f s t+d*g s t)=t:=congrArg Prod.snd he
  refine ⟨s,t,hb.1,hb.2,?_,?_⟩
  · apply (mul_eq_zero.mp (show (a*d-b*c)*f s t=0 from ?_)).resolve_left hdet
    linarith only [congrArg (fun z:ℝ=> d*z) h1,congrArg (fun z:ℝ=> b*z) h2]
  · apply (mul_eq_zero.mp (show (a*d-b*c)*g s t=0 from ?_)).resolve_left hdet
    linarith only [congrArg (fun z:ℝ=> c*z) h1,congrArg (fun z:ℝ=> a*z) h2]
end MarkTrace.Short.Contract
end
end
end Part09
end
/-!
## Dense slices
This section specializes the signed moment comparison from our earlier
work on MO 506044 (https://mathoverflow.net/questions/506044). For
22 ≤ n, 2k + 2 ≤ n and 277n + 2200 ≤ 1000k it produces both required
two-class optimizers. All parameters in the tables are candidates.
The proofs below certify each equation, inequality and domain cover.
For n ≥ 50, two coordinate charts reduce the comparison to 73 rectangles
and 68 exceptional integer pairs. Each rectangle has one stationary
profile and two one-sided perturbations. On a signed piece the derivative
bound either supplies both endpoint prices or, by exact integration
of a polynomial with a remainder bound, one interval price. The positive
forms then give the required fourth-moment bound. For 22 ≤ n < 50 the
same pointwise test as for the exceptional pairs covers 139 pairs.
-/
section
section
local instance(priority:=high)sparseLit(n:ℕ):OfNat ℝ n:=Lean.Grind.Semiring.ofNat n
namespace Sparse
private lemma sparse_germ_sq {f:ℝ→ℝ}{a:ℝ}(ha:0< a)
  (g q:ℝ→ℝ)(hd:DifferentiableAt ℝ g 0)(hq:DifferentiableAt ℝ q 0)
  (h0:g 0=0)(hf:∀i,a*f i=q i*(g i)^2):Part06.MarkTrace.ProfileEval.Germ f:=by
 have he:f=fun i=> q i*g i^2/a:=
  funext fun i=>(eq_div_iff ha.ne').mpr (by rw[mul_comm,hf])
 rw[he]
 constructor
 ·simp[h0]
 ·apply((hq.hasDerivAt.mul (hd.hasDerivAt.pow 2)).div_const a).congr_deriv
  simp[h0]
end Sparse
section
namespace Sparse
open Part06.MarkTrace Part06.MarkTrace.Pivot Part06.MarkTrace.Cone
abbrev Quad:=ℝ→ℝ→ℝ→ℝ→ℝ
def polar(q:Quad):S4:=
 let a:=q 1 0 0 0
 let b:=q 0 1 0 0
 let c:=q 0 0 1 0
 let d:=q 0 0 0 1
 ⟨⟨⟨a,q 1 1 0 0-a-b,b⟩,q 1 0 1 0-a-c,q 0 1 1 0-b-c,c⟩,
  q 1 0 0 1-a-d,q 0 1 0 1-b-d,q 0 0 1 1-c-d,d⟩
structure Panel(K:Type)where
 a:K
 b:K
 d:K
 c:K
 e:K
 f:K
 p:K
 g:K
 h:K
 i:K
 j:K
namespace Panel
variable (D : Panel ℝ)
def matrix:S4:=⟨⟨⟨D.a,D.b,D.d⟩,D.c,D.e,D.f⟩,D.p*D.g,D.p*D.h,D.p*D.i,D.p*D.j⟩
def rest:S3:=
 let k:=D.p/D.j
 ⟨⟨D.a-k*D.g*D.g,D.b-k*D.g*D.h,D.d-k*D.h*D.h⟩,
  D.c-k*D.g*D.i,D.e-k*D.h*D.i,D.f-k*D.i*D.i⟩
def fee (q:Quad):=D.matrix.dot (polar q)
def Fit:=0≤ D.p∧0< D.j∧ D.rest.good
theorem positive {q:Quad} (hd:D.Fit)
  (eq:∀ a b c d, (polar q).eval a b c d=q a b c d)
  (hq:∀ a b c d,0 ≤ q a b c d):0 ≤ D.fee q:=by
 obtain ⟨hp,hj,ht⟩:=hd
 have hm:∀ a b c d,0 ≤ (polar q).eval a b c d:=by
  intro a b c d
  rw [eq]
  exact hq _ _ _ _
 have split (Y:S4):
   D.matrix.dot Y=D.rest.dot Y.toS3 +
    D.p/D.j * Y.eval D.g D.h D.i D.j:=by
  unfold matrix rest S4.dot S4.eval S3.dot S3.eval S2.dot S2.eval
  dsimp
  field_simp
  ring
 unfold fee
 rw [split,D.rest.first _ ht.1,D.rest.red.first _ ht.2.1]
 have q1 (x y z:ℝ):0 ≤ (polar q).toS3.eval x y z:=by
  simpa only [S4.eval,mul_zero,zero_mul,zero_pow (by decide: (2:ℕ)≠0),add_zero] using hm x y z 0
 have q2 (x y:ℝ):0 ≤ (polar q).toS3.last.eval x y:=by
  simpa only [S3.eval,S2.eval,S3.last,add_zero,zero_mul,zero_pow (by decide: (2:ℕ)≠0),zero_add] using q1 0 x y
 exact add_nonneg (add_nonneg (mul_nonneg ht.1.le (q1 _ _ _))
  (add_nonneg (mul_nonneg ht.2.1.le (q2 _ _)) (mul_nonneg ht.2.2.le (q2 _ _))))
   (mul_nonneg (div_nonneg hp hj.le) (hm _ _ _ _))
end Panel
structure Basis(K:Type)where
 a:K
 b:K
 c:K
 d:K
 e:K
 f:K
 g:K
 h:K
 i:K
 j:K
 k:K
 l:K
 m:K
 n:K
 o:K
 p:K
 v:K
 w:K
abbrev Row:=ℕ→ℝ
namespace Basis
variable (W : Basis ℝ) (G : Row) (x : ℝ)
def line:Quad:=fun a b _ d=>
 s1 G (1/x) a b (W.c*a+W.d*b+W.g*d) (W.e*a+W.f*b+W.h*d)
def pair:Quad:=fun a b c d=>
 s2 G (1/x) a b c (W.i*a+W.j*b+W.k*c+W.o*d) (W.l*a+W.m*b+W.n*c+W.p*d)
def triple:Quad:=fun a _ _ d=> s3 G (1/x) a (W.w*d-W.v*a)
end Basis
structure Book(K:Type)where
 A:K
 B:Panel K
 C:Panel K
 D:Panel K
 F:K
 G:K
 Z:K
 U:K
 V:K
 W:K
namespace Book
variable (K : Book ℝ) (X : Basis ℝ) (x : ℝ)
def hook:Panel ℝ:=⟨K.U,K.V,K.W,0,0,1,0,0,0,0,1⟩
def Fit:=0< K.A∧ K.B.Fit∧ K.C.Fit∧ K.D.Fit∧ K.hook.Fit∧0< K.F∧0< K.G∧0< K.Z
def form (G:Row):=
  K.A*m0 G 1 X.a X.b+
  x*K.B.fee (X.line G x)+
  x^2*K.C.fee (X.pair G x)+
  x^3*K.D.fee (X.triple G x)+
  x^3*K.hook.fee (fun a b _ _=> t3 G (1/x) a b)+
  x^2*K.F*t2 G (1/x)+x^4*K.G*s4 G (1/x)+x^4*K.Z*t4 G (1/x)
set_option maxHeartbeats 3500000 in
theorem nonneg {G:Row}(hx:0< x)(hc:Positive G (1/x))
  (hk:K.Fit):0≤ K.form X x G:=by
 obtain⟨h0,h1,h2,h3,h4,h5,h6,h7⟩:=hk
 have p0:=mul_nonneg h0.le (hc.zero 1 X.a X.b)
 have p1:0≤ K.B.fee (X.line G x):=by
  apply Panel.positive _ h1 _ (fun a b c d=> hc.one a b _ _)
  intro a b c d
  simp only[polar,S4.eval,S3.eval,S2.eval,s1,m1,m0,zero_pow (by decide: (2:ℕ)≠0),one_pow,zero_mul,mul_zero,add_zero,zero_add,one_mul,mul_one]
  grind only
 have p2:0≤ K.C.fee (X.pair G x):=by
  apply Panel.positive _ h2 _ (fun a b c d=> hc.pair a b c _ _)
  intro a b c d
  simp only[polar,S4.eval,S3.eval,S2.eval,s2,m2,m1,m0,zero_pow (by decide: (2:ℕ)≠0),one_pow,zero_mul,mul_zero,add_zero,zero_add,one_mul,mul_one]
  grind only
 have p3:0≤ K.D.fee (X.triple G x):=by
  apply Panel.positive _ h3 _ (fun a b c d=> hc.triple a _)
  intro a b c d
  simp only[polar,S4.eval,S3.eval,S2.eval,s3,m3,m2,m1,m0,zero_pow (by decide: (2:ℕ)≠0),one_pow,zero_mul,mul_zero,add_zero,zero_add,one_mul,mul_one]
  grind only
 have p4:0≤ K.hook.fee (fun a b _ _=> t3 G (1/x) a b):=by
  apply Panel.positive _ h4 _ (fun a b _ _=> hc.rooted a b)
  intro a b c d
  simp only[polar,S4.eval,S3.eval,S2.eval,t3,m3,m2,m1,zero_pow (by decide: (2:ℕ)≠0),one_pow,zero_mul,mul_zero,add_zero,zero_add,one_mul,mul_one]
  grind only
 unfold form
 have q1:=hc.difference
 have q2:=hc.four
 have q3:=hc.cyclic
 positivity
end Book
end Sparse
end
section
namespace Sparse
open Part06.MarkTrace.Pivot
structure Weight(K:Type)where
 A:K
 B:K
 b:K
 d:K
 C:K
 i:K
 j:K
 k:K
 m:K
 s:K
 D:K
 U:K
 V:K
 W:K
 F:K
 G:K
 Z:K
structure Fuel(K:Type)where
 p:K
 a:K
 b:K
 d:K
 q:K
 c:K
 e:K
 f:K
 i:K
 z:K
 u:K
 t:K
def Basis.up(X:Basis ℝ)(r:ℝ):Basis ℝ:=
 ⟨r^2*X.a,r^4*X.b,r^2*X.c,r*X.d,r^3*X.e,r^2*X.f,X.g,X.h,
  r^2*X.i,r^2*X.j,r*X.k,r^2*X.l,r^2*X.m,r*X.n,X.o,X.p,r*X.v,X.w⟩
def Weight.up(T:Weight ℝ)(Y:Fuel ℝ)(r:ℝ):Book ℝ:=
 ⟨T.A/r^2,⟨T.B/r,r*T.b,T.d,0,0,1,Y.p,Y.a,Y.b,0,Y.d⟩,
  ⟨T.C,r*T.i,T.k,r^2*T.j,r*T.m,r*T.s,r^2*Y.q,Y.c,Y.e,Y.f,Y.i⟩,
  ⟨r*T.D,0,1,0,0,1,r^2*Y.z,Y.u,0,0,Y.t⟩,
  r*T.F,r^2*T.G,r^2*T.Z,r*T.U,r^2*T.V,r^2*T.W⟩
variable {K : Type} [Add K] [Mul K] [Sub K] [Div K] [Neg K]
  [∀ n : ℕ, OfNat K n] [Pow K ℕ]
def Weight.det (T:Weight K)(Y:Fuel K)(r:K)(pos:K→ Prop):Prop:=
 let B:=T.B-r*(Y.p/Y.d)*Y.a*Y.a
 let b:=r*T.b-(Y.p/Y.d)*Y.a*Y.b
 let d:=T.d-(Y.p/Y.d)*Y.b*Y.b
 let M:=Y.q/Y.i
 let g:=T.C-r^2*M*Y.c*Y.c
 let y:=T.i-r*M*Y.c*Y.e
 let z:=T.j-M*Y.c*Y.f
 let u:=T.k-r^2*M*Y.e*Y.e
 let v:=T.m-r*M*Y.e*Y.f
 let w:=T.s-r*M*Y.f*Y.f
 pos Y.d∧ pos Y.i∧ pos Y.t∧ pos T.A∧ pos B∧ pos (B*d-r*b*b)∧
 pos g∧ pos (g*u-r^2*y*y)∧
 pos (g*u*w+2*r^3*y*z*v-r*(r*w*y*y+r^2*u*z*z+g*v*v))∧
 pos (T.D-r*(Y.z/Y.t)*Y.u*Y.u)∧ pos T.U∧ pos (T.U*T.W-r*T.V*T.V)∧
 pos T.F∧ pos T.G∧ pos T.Z
lemma binary(a b c:ℝ)(h:0< a)(hc:0< a*c-b*b):
  (⟨⟨a,b,c⟩,0,0,1⟩:S3).good:=by
 refine⟨h,?_,?_⟩
 ·change 0< c-b^2/a
  rw[sub_pos,div_lt_iff₀ h]
  nlinarith
 ·simp[S3.red,S2.red]
lemma ternary(a b c d e f:ℝ)(h:0< a)
  (hd:0< a*d-b*b)(hf:0< a*d*f+2*b*c*e-d*c*c-f*b*b-a*e*e):
  (⟨⟨a,b,d⟩,c,e,f⟩:S3).good:=by
 have p:0< d-b^2/a:=by rw[sub_pos,div_lt_iff₀ h];nlinarith
 refine⟨h,p,?_⟩
 change 0< f-c^2/a-(e-b*c/a)^2/(d-b^2/a)
 rw[sub_pos,div_lt_iff₀ p,←sub_pos]
 have he:(f-c^2/a)*(d-b^2/a)-(e-b*c/a)^2=
   (a*d*f+2*b*c*e-d*c*c-f*b*b-a*e*e)/a:=by field_simp;ring
 rw[he]
 exact div_pos hf h
theorem Weight.fit (T:Weight ℝ)(Y:Fuel ℝ)(r:ℝ)(hr:0< r)
    (h₁:0≤ Y.p)(h₂:0≤ Y.q)(h₃:0≤ Y.z)
    (hs:T.det Y r (0< ·)): (T.up Y r).Fit:=by
  obtain⟨ha,hb,hc,hA,hB,hD,hG,hR,hT,hZ,hu,hv,hF,hg,hz⟩:=hs
  refine⟨div_pos hA (sq_pos_of_pos hr),⟨h₁,ha,?_⟩,
    ⟨mul_nonneg (sq_nonneg r) h₂,hb,?_⟩,⟨mul_nonneg (sq_nonneg r) h₃,hc,?_⟩,
    ⟨le_rfl,zero_lt_one,?_⟩,mul_pos hr hF,mul_pos (sq_pos_of_pos hr) hg,mul_pos (sq_pos_of_pos hr) hz⟩
  · simp only[Weight.up,Panel.rest,mul_zero,sub_zero]
    apply binary
    · rw[← mul_pos_iff_of_pos_left hr]
      apply lt_of_lt_of_eq (hB)
      field_simp<;> ring
    · rw[← mul_pos_iff_of_pos_left hr]
      apply lt_of_lt_of_eq (hD)
      field_simp<;> ring
  · simp only[Weight.up,Panel.rest]
    apply ternary
    · apply lt_of_lt_of_eq (hG)
      ring
    · apply lt_of_lt_of_eq (hR)
      ring
    · apply lt_of_lt_of_eq (mul_pos hr hT)
      ring
  · simp only[Weight.up,Panel.rest,mul_zero,sub_zero]
    apply binary
    · apply lt_of_lt_of_eq (mul_pos hr hZ)
      ring
    · simpa only[mul_one,zero_mul,sub_zero] using
        (show 0< r*T.D-r^2*Y.z/Y.t*Y.u*Y.u by apply lt_of_lt_of_eq (mul_pos hr hZ);ring)
  · simp only[Book.hook,Weight.up,Panel.rest,zero_div,zero_mul,sub_zero]
    apply binary (h:=mul_pos hr hu)
    apply lt_of_lt_of_eq (mul_pos (pow_pos hr 3) hv)
    ring
end Sparse
end
section
namespace Sparse
open Part06.MarkTrace Part06.MarkTrace.Pivot Part06.MarkTrace.Cone
set_option maxRecDepth 4500 in
def sum23(T G:Row):=
  T 0*G 0+T 1*G 1+T 2*G 2+T 3*G 3+T 4*G 4+T 5*G 5+T 6*G 6+T 7*G 7+T 8*G 8+T 9*G 9+T 10*G 10+T 11*G 11+T 12*G 12+T 13*G 13+T 14*G 14+T 15*G 15+T 16*G 16+T 17*G 17+T 18*G 18+T 19*G 19+T 20*G 20+T 21*G 21+T 22*G 22
namespace Panel
set_option maxRecDepth 4500 in
theorem scale (B:Panel ℝ)(q:Quad)(s:ℝ):
  s*B.fee q=B.fee (fun a b c d=> s*q a b c d):=by
 simp only[fee,polar,S4.dot,S3.dot,S2.dot]
 ring
end Panel
variable {x : ℝ}
set_option maxRecDepth 4500 in
private lemma b1 (G:Row)(hx:0< x)(r s t v:ℝ):
  x*s1 G (1/x) r s t v=m1 G r s t v-x*m0 G 0 s v:=by
 unfold s1
 field_simp
set_option maxRecDepth 4500 in
private lemma b2 (G:Row) (hx:0 < x) (r s t v w:ℝ):
  x^2*s2 G (1/x) r s t v w=
  (1-x)*(1-2*x)*m2 G r s t t v w - 2*x*(1-x)*m1 G 0 (-s) t (w-v) +
  x^2*m0 G 0 (-s) (w-v):=by
 unfold s2
 field_simp
set_option maxRecDepth 4500 in
private lemma b3 (G:Row) (hx:0 < x) (r s:ℝ):
  x^3*s3 G (1/x) r s=
  (1-2*x)*(1-3*x)*(1-4*x)*m3 G r s 1 1 -
  3*x*(1-2*x)*(1-3*x)*m2 G 0 0 (-2*r) (-2*r) s (-2*s) +
  3*x^2*(1-2*x)*m1 G 0 0 (-2*r) (-3*s) - x^3*m0 G 0 0 (-3*s):=by
 unfold s3
 field_simp
set_option maxRecDepth 4500 in
private lemma be (G:Row) (hx:0 < x) (r s:ℝ):
  x^3*t3 G (1/x) r s=
  (1-5*x)*((1-x)*(1-3*x)*m3 G r s 2 (-1) -
  2*x*(1-x)*m2 G 0 0 (-r) (2*r) (-s) (-s) -
  x*(1-4*x)*m2 G 0 0 r r (-2*s) (-2*s) + 3/2*x^2*m1 G 0 0 (2*r) 0):=by
 unfold t3
 field_simp
set_option maxRecDepth 4500 in
private lemma b4 (G:Row) (hx:0 < x):
  x^4*s4 G (1/x)=
  (1-3*x)*(1-4*x)*(1-5*x)*(1-6*x)*m4 G 1 1 -
  4*x*(1-3*x)*(1-4*x)*(1-5*x)*m3 G 0 1 (-2) (-2) +
  6*x^2*(1-3*x)*(1-4*x)*m2 G 0 0 0 0 (-2) 4 -
  4*x^3*(1-3*x)*m1 G 0 0 0 6 + x^4*m0 G 0 0 6:=by
 unfold s4
 field_simp
set_option maxRecDepth 4500 in
private lemma bz (G:Row) (hx:0 < x):
  x^4*t4 G (1/x)=
  (1-6*x)*(1-7*x)*((1-2*x)*(1-3*x)*m4 G 2 (-1) -
  4*x*(1-2*x)*m3 G 0 1 2 (-1) + 12*x^2*m2 G 0 0 0 0 (-1) (-1)):=by
 unfold t4
 field_simp
set_option maxRecDepth 4500 in
private lemma bf (G:Row)(hx:0< x):
  x^2*t2 G (1/x)=
  (1-3*x)*(m2 G 0 0 1 (-1) 0 0-2*x*m1 G 0 0 (-1) 0):=by
 unfold t2
 field_simp
set_option maxRecDepth 4500 in
structure Flat where
 a00:ℝ
 a01:ℝ
 a02:ℝ
 a11:ℝ
 a12:ℝ
 a22:ℝ
 b00:ℝ
 b01:ℝ
 b02:ℝ
 b03:ℝ
 b11:ℝ
 b12:ℝ
 b13:ℝ
 b22:ℝ
 b23:ℝ
 b33:ℝ
 c00:ℝ
 c01:ℝ
 c02:ℝ
 c03:ℝ
 c04:ℝ
 c11:ℝ
 c12:ℝ
 c13:ℝ
 c14:ℝ
 c22:ℝ
 c23:ℝ
 c24:ℝ
 c33:ℝ
 c34:ℝ
 c44:ℝ
 d00:ℝ
 d01:ℝ
 d11:ℝ
 e00:ℝ
 e01:ℝ
 e11:ℝ
 f:ℝ
 g:ℝ
 z:ℝ
set_option maxRecDepth 4500 in
def Book.flat(K:Book ℝ)(X:Basis ℝ):Flat:=
 ⟨K.A,
  K.A*X.a,
  K.A*X.b,
  K.A*X.a*X.a,
  K.A*X.a*X.b,
  K.A*X.b*X.b,
  K.B.a,
  K.B.b,
  K.B.a*X.c+K.B.b*X.d+K.B.p*K.B.g*X.g,
  K.B.a*X.e+K.B.b*X.f+K.B.p*K.B.g*X.h,
  K.B.d,
  K.B.b*X.c+K.B.d*X.d+K.B.p*K.B.h*X.g,
  K.B.b*X.e+K.B.d*X.f+K.B.p*K.B.h*X.h,
  K.B.a*X.c*X.c+K.B.b*X.c*X.d+K.B.p*K.B.g*X.c*X.g+K.B.b*X.d*X.c+K.B.d*X.d*X.d+K.B.p*K.B.h*X.d*X.g+K.B.p*K.B.g*X.g*X.c+K.B.p*K.B.h*X.g*X.d+K.B.p*K.B.j*X.g*X.g,
  K.B.a*X.c*X.e+K.B.b*X.c*X.f+K.B.p*K.B.g*X.c*X.h+K.B.b*X.d*X.e+K.B.d*X.d*X.f+K.B.p*K.B.h*X.d*X.h+K.B.p*K.B.g*X.g*X.e+K.B.p*K.B.h*X.g*X.f+K.B.p*K.B.j*X.g*X.h,
  K.B.a*X.e*X.e+K.B.b*X.e*X.f+K.B.p*K.B.g*X.e*X.h+K.B.b*X.f*X.e+K.B.d*X.f*X.f+K.B.p*K.B.h*X.f*X.h+K.B.p*K.B.g*X.h*X.e+K.B.p*K.B.h*X.h*X.f+K.B.p*K.B.j*X.h*X.h,
  K.C.a,
  K.C.b,
  K.C.c,
  K.C.a*X.i+K.C.b*X.j+K.C.c*X.k+K.C.p*K.C.g*X.o,
  K.C.a*X.l+K.C.b*X.m+K.C.c*X.n+K.C.p*K.C.g*X.p,
  K.C.d,
  K.C.e,
  K.C.b*X.i+K.C.d*X.j+K.C.e*X.k+K.C.p*K.C.h*X.o,
  K.C.b*X.l+K.C.d*X.m+K.C.e*X.n+K.C.p*K.C.h*X.p,
  K.C.f,
  K.C.c*X.i+K.C.e*X.j+K.C.f*X.k+K.C.p*K.C.i*X.o,
  K.C.c*X.l+K.C.e*X.m+K.C.f*X.n+K.C.p*K.C.i*X.p,
  K.C.a*X.i*X.i+K.C.b*X.i*X.j+K.C.c*X.i*X.k+K.C.p*K.C.g*X.i*X.o+K.C.b*X.j*X.i+K.C.d*X.j*X.j+K.C.e*X.j*X.k+K.C.p*K.C.h*X.j*X.o+K.C.c*X.k*X.i+K.C.e*X.k*X.j+K.C.f*X.k*X.k+K.C.p*K.C.i*X.k*X.o+K.C.p*K.C.g*X.o*X.i+K.C.p*K.C.h*X.o*X.j+K.C.p*K.C.i*X.o*X.k+K.C.p*K.C.j*X.o*X.o,
  K.C.a*X.i*X.l+K.C.b*X.i*X.m+K.C.c*X.i*X.n+K.C.p*K.C.g*X.i*X.p+K.C.b*X.j*X.l+K.C.d*X.j*X.m+K.C.e*X.j*X.n+K.C.p*K.C.h*X.j*X.p+K.C.c*X.k*X.l+K.C.e*X.k*X.m+K.C.f*X.k*X.n+K.C.p*K.C.i*X.k*X.p+K.C.p*K.C.g*X.o*X.l+K.C.p*K.C.h*X.o*X.m+K.C.p*K.C.i*X.o*X.n+K.C.p*K.C.j*X.o*X.p,
  K.C.a*X.l*X.l+K.C.b*X.l*X.m+K.C.c*X.l*X.n+K.C.p*K.C.g*X.l*X.p+K.C.b*X.m*X.l+K.C.d*X.m*X.m+K.C.e*X.m*X.n+K.C.p*K.C.h*X.m*X.p+K.C.c*X.n*X.l+K.C.e*X.n*X.m+K.C.f*X.n*X.n+K.C.p*K.C.i*X.n*X.p+K.C.p*K.C.g*X.p*X.l+K.C.p*K.C.h*X.p*X.m+K.C.p*K.C.i*X.p*X.n+K.C.p*K.C.j*X.p*X.p,
  K.D.a,
  K.D.a*(-X.v)+K.D.p*K.D.g*X.w,
  K.D.a*(-X.v)*(-X.v)+K.D.p*K.D.g*(-X.v)*X.w+K.D.p*K.D.g*X.w*(-X.v)+K.D.p*K.D.j*X.w*X.w,
  K.U,
  K.V,
  K.W,
  K.F,
  K.G,
  K.Z⟩
set_option maxRecDepth 4500 in
def Flat.row(T:Flat)(x:ℝ):Row:=
 let A:=x-1
 let B:=2*x-1
 let C:=3*x-1
 let D:=4*x-1
 let E:=5*x-1
 let F:=(6*x-1)*(7*x-1)
 fun j=> match j with
  |0=> T.a00
  |1=>2*T.a01+T.b00
  |2=>2*T.a02+T.c00*A*B
  |3=>2*T.a12-2*T.b13*x+2*T.c13*x^2-2*T.c14*x^2-3*T.d00*B*C*D-6*T.e00*A*C*E
  |4=> T.a22-T.b33*x+T.c33*x^2-2*T.c34*x^2+T.c44*x^2-9*T.d11*x^3+3*T.g*(372*x^4-342*x^3+119*x^2-18*x+1)+6*T.z*B*C*F
  |5=>2*T.b03+4*T.c02*A*B
  |6=>2*T.b23-4*T.c23*x*A+4*T.c24*x*A-12*T.d01*B*(15*x^2-7*x+1)+12*T.e01*A*C*E
  |7=>2*T.b13+2*T.c13*A-4*T.c14*x*A+2*T.c22*A*B+12*T.d00*B^2*C-6*T.e00*B*E-2*T.f*C
  |8=> T.b33+T.c33*A-4*T.c34*x*A+2*T.c44*x*A-3*T.d11*B*(18*x^2-6*x+1)+6*T.e11*C*E-24*T.g*C*(78*x^3-57*x^2+13*x-1)-12*T.z*F*(3*x^2-3*x+1)
  |9=>2*T.b02+2*T.c01*A*B
  |10=>2*T.c03*A*B
  |11=>4*T.c23*A*B+6*T.d01*B*C+12*T.e01*C*E
  |12=> T.b22+2*T.c13*A*B+2*T.c22*x*A-6*T.d00*B*(14*x^2-7*x+1)+6*T.e00*E*(2*x^2-4*x+1)+2*T.f*x*C
  |13=> T.c33*A*B-3*T.d11*x*B*C-6*T.e11*x*C*E+6*T.g*C*D*(34*x^2-11*x+1)-6*T.z*A*D*F
  |14=>2*T.b12+4*T.c12*A^2
  |15=>2*T.c34*A*B-6*T.d11*B^2*C-6*T.e11*(x+1)*C*E+96*T.g*x*C*D^2-24*x*T.z*A*F
  |16=> T.a11-T.b11*x+T.c11*(3*x^2-3*x+1)
  |17=>2*T.b01
  |18=>2*T.c04*A*B
  |19=>4*T.c24*A*B-12*T.d01*B*C+12*T.e01*C*E
  |20=>2*T.c14*A*B+2*T.c22*A*B-24*T.d00*x*B*C-6*T.e00*x*E+2*T.f*C
  |21=> T.b11+T.c11*A
  |22=> T.c44*A*B-3*T.d11*B*C-6*T.e11*C*E+12*T.g*C*D*(18*x^2-7*x+1)-6*T.z*A*F
  |_=>0
set_option maxRecDepth 4500 in
set_option maxHeartbeats 13500000 in
theorem Book.apply (K:Book ℝ)(X:Basis ℝ)(hx:0< x)(G:Row):
  K.form X x G=sum23 ((K.flat X).row x) G:=by
 unfold Book.form
 rw[Panel.scale,Panel.scale,Panel.scale,Panel.scale,
  mul_comm (x^2) K.F,mul_comm (x^4) K.G,mul_comm (x^4) K.Z,
  mul_assoc K.F,mul_assoc K.G,mul_assoc K.Z]
 simp only[Book.flat,Flat.row,sum23,Panel.fee,Panel.matrix,hook,polar,
  S4.dot,S3.dot,S2.dot,Basis.line,Basis.pair,Basis.triple,
  b1 G hx,b2 G hx,b3 G hx,b4 G hx,be G hx,bz G hx,bf G hx,
  m0,m1,m2,m3,m4,zero_pow (by decide: (2:ℕ)≠0),one_pow,mul_zero,zero_mul,
  add_zero,zero_add,one_mul,mul_one,neg_zero]
 grind only
end Sparse
end
section
namespace Sparse
open Part06.MarkTrace
set_option maxRecDepth 6500 in
set_option maxHeartbeats 3800000 in
def restore {K:Type} [Add K] [Mul K] [Sub K] [Div K] [Neg K]
  [∀ n:ℕ,OfNat K n] [Pow K ℕ] (X:Basis K) (Y:Fuel K) (x r:K)
  (G:ℕ → K):Weight K:=
 let fa:=@HAdd.hAdd K K K inferInstance
 let fm:=@HMul.hMul K K K inferInstance
 let fs:=@HSub.hSub K K K inferInstance
 let fn:=@Neg.neg K inferInstance
 let fp:=@HPow.hPow K ℕ K inferInstance
 let fd:=@HDiv.hDiv K K K inferInstance
 let fc:=fun i:ℕ=> (OfNat.ofNat i:K)
 let A:=G 0
 let B:=fs (G 1) (fm (fm (fm (fc 2) r) A) X.a)
 let b:=fd (G 17) (fc 2)
 let A1:=fs x (fc 1)
 let B1:=fs (fm (fc 2) x) (fc 1)
 let C1:=fs (fm (fc 3) x) (fc 1)
 let D1:=fs (fm (fc 4) x) (fc 1)
 let E1:=fs (fm (fc 5) x) (fc 1)
 let F1:=fm (fs (fm (fc 6) x) (fc 1)) (fs (fm (fc 7) x) (fc 1))
 let ab:=fm A1 B1
 let bc:=fm B1 C1
 let ce:=fm C1 E1
 let C:=fd (fs (G 2) (fm (fm (fm (fc 2) (fp r 2)) A) X.b)) ab
 let i:=fd (fs (fd (G 9) (fc 2)) (fa (fa (fm B X.c) (fm (fm r b) X.d)) (fm (fm Y.p Y.a) X.g))) ab
 let j:=fd (fs (fd (G 5) (fc 2)) (fa (fa (fm B X.e) (fm (fm r b) X.f)) (fm (fm Y.p Y.a) X.h))) (fm (fc 2) ab)
 let k:=fd (fa (fs (G 16) (fm (fm (fm (fp r 2) A) X.a) X.a)) (fm x (G 21))) (fm B1 B1)
 let d:=fs (G 21) (fm A1 k)
 let b12:=fa (fa (fm (fm (fp r 2) b) X.c) (fm d X.d)) (fm (fm Y.p Y.b) X.g)
 let b13:=fa (fa (fm (fm (fp r 2) b) X.e) (fm d X.f)) (fm (fm Y.p Y.b) X.h)
 let m:=fd (fs (fd (G 14) (fc 2)) b12) (fm (fm (fc 2) A1) A1)
 let bt:=fun c d' e f g h=> fa (fa (fa (fm (fm (fm r B) c) e) (fm (fm (fp r 2) b) (fa (fm c f) (fm d' e)))) (fm (fm d d') f)) (fm Y.p (fa (fa (fm (fm Y.d g) h) (fm Y.a (fa (fm c h) (fm e g)))) (fm Y.b (fa (fm d' h) (fm f g)))))
 let b22:=bt X.c X.d X.c X.d X.g X.g
 let b23:=bt X.c X.d X.e X.f X.g X.h
 let c13:=fa (fa (fa (fm (fm r i) X.i) (fm k X.j)) (fm m X.k)) (fm (fm Y.q Y.e) X.o)
 let c14:=fa (fa (fa (fm (fm r i) X.l) (fm k X.m)) (fm m X.n)) (fm (fm Y.q Y.e) X.p)
 let v3:=fa (fs (G 3) (fm (fm (fm (fm (fc 2) (fp r 3)) A) X.a) X.b)) (fm (fm (fm (fc 2) r) x) (fs b13 (fm x (fs c13 c14))))
 let v7:=fs (G 7) (fm (fm (fc 2) r) (fa b13 (fm A1 (fs c13 (fm (fm (fc 2) x) c14)))))
 let v12:=fs (G 12) (fm r (fa b22 (fm (fm (fc 2) c13) ab)))
 let v20:=fs (G 20) (fm (fm (fm (fc 2) r) c14) ab)
 let D:=fd (fs (fa (fm A1 (fa v3 (fm x v7))) (fm B1 v12)) (fm (fp x 2) v20)) (fm (fm (fm (fc 9) A1) ab) (fp D1 2))
 let F:=fd (fa (fa (fm (fm (fm (fc 2) B1) A1) v3) (fm (fm A1 C1) v7)) (fm bc (fs v12 v20))) (fm (fm (fc 4) (fp A1 2)) (fp C1 2))
 let U:=fd (fn (fa v3 (fm (fm (fm (fc 3) bc) D1) D))) (fm (fm (fc 6) A1) ce)
 let s:=fd (fs (fa (fa v20 (fm (fm (fm (fc 24) x) bc) D)) (fm (fm (fm (fc 6) x) E1) U)) (fm (fm (fc 2) C1) F)) (fm (fc 2) ab)
 let c23:=fa (fa (fa (fm (fm (fp r 2) j) X.i) (fm (fm r m) X.j)) (fm s X.k)) (fm (fm Y.q Y.f) X.o)
 let c24:=fa (fa (fa (fm (fm (fp r 2) j) X.l) (fm (fm r m) X.m)) (fm s X.n)) (fm (fm Y.q Y.f) X.p)
 let d01:=fs (fm (fm Y.z Y.u) X.w) (fm X.v D)
 let d11:=fa (fm (fm r (fp X.v 2)) D) (fm Y.z (fs (fm Y.t (fp X.w 2)) (fm (fm (fm (fm (fc 2) Y.u) r) X.v) X.w)))
 let V:=fd (fa (fa (fs (G 6) (fm (fm (fc 2) r) b23)) (fm (fm (fm (fc 4) x) A1) (fs c23 c24))) (fm (fm (fm (fc 12) d01) B1) (fa (fs (fm (fc 15) (fp x 2)) (fm (fc 7) x)) (fc 1)))) (fm (fm (fc 12) A1) ce)
 let ct:=fun a b' c d' e f g h=> fa (fa (fm (fp r 2) (fa (fa (fa (fa (fm (fm C a) d') (fm (fm r i) (fa (fm a e) (fm b' d')))) (fm (fm r j) (fa (fm a f) (fm c d')))) (fm (fm k b') e)) (fm m (fa (fm b' f) (fm c e))))) (fm (fm (fm r s) c) f)) (fm Y.q (fa (fa (fa (fm (fm Y.i g) h) (fm (fm (fp r 2) Y.c) (fa (fm a h) (fm d' g)))) (fm (fm (fp r 2) Y.e) (fa (fm b' h) (fm e g)))) (fm (fm r Y.f) (fa (fm c h) (fm f g)))))
 let c33:=ct X.i X.j X.k X.i X.j X.k X.o X.o
 let c34:=ct X.i X.j X.k X.l X.m X.n X.o X.p
 let c44:=ct X.l X.m X.n X.l X.m X.n X.p X.p
 let v13:=fa (fs (G 13) (fm c33 ab)) (fm (fm (fm (fc 3) d11) x) bc)
 let v15:=fa (fs (G 15) (fm (fm (fc 2) c34) ab)) (fm (fm (fm (fc 6) d11) B1) bc)
 let v22:=fa (fs (G 22) (fm c44 ab)) (fm (fm (fc 3) d11) bc)
 let H:=fd (fa (fs v13 v15) v22) (fm (fm (fm (fc 18) ab) C1) D1)
 let W:=fd (fs (fs v13 (fm D1 v22)) (fm (fm (fm (fm (fc 6) C1) D1) (fs (fa (fs (fm (fm (fc 34) x) x) (fm (fc 11) x)) (fc 1)) (fm (fm (fc 2) D1) (fa (fs (fm (fm (fc 18) x) x) (fm (fc 7) x)) (fc 1))))) H)) (fm (fm (fc 6) C1) ce)
 let Z:=fd (fn (fs (fa v22 (fm (fm (fc 6) ce) W)) (fm (fm (fm (fm (fc 12) C1) D1) (fa (fs (fm (fm (fc 18) x) x) (fm (fc 7) x)) (fc 1))) H))) (fm (fm (fc 6) A1) F1)
 ⟨A,B,b,d,C,i,j,k,m,s,D,U,V,W,F,H,Z⟩
set_option maxRecDepth 6500 in
set_option maxHeartbeats 3800000 in
def stretch (r:ℝ)(G:Row):Row
 | 0=> G 0/r^2
 | 1=> G 1/r
 | 2=> G 2
 | 16=> G 16
 | 21=> G 21
 | 3=> r*G 3
 | 7=> r*G 7
 | 9=> r*G 9
 | 12=> r*G 12
 | 14=> r*G 14
 | 17=> r*G 17
 | 20=> r*G 20
 | i=> r^2*G i
set_option maxRecDepth 6500 in
set_option maxHeartbeats 3800000 in
def Match(S T:Row):Prop:=
 S 0=T 0∧
 S 1=T 1∧
 S 17=T 17∧
 S 2=T 2∧
 S 5=T 5∧
 S 9=T 9∧
 S 16=T 16∧
 S 21=T 21∧
 S 14=T 14∧
 S 3=T 3∧
 S 7=T 7∧
 S 12=T 12∧
 S 20=T 20∧
 S 6=T 6∧
 S 13=T 13∧
 S 15=T 15∧
 S 22=T 22
set_option maxRecDepth 6500 in
set_option maxHeartbeats 3800000 in
theorem solve4 (x a b c d D F U s:ℝ) (hx:x ≤ 1/8)
    (hD:D=((x-1)*(a+x*b)+(2*x-1)*c-x^2*d)/(9*(x-1)*((x-1)*(2*x-1))*(4*x-1)^2))
    (hF:F=(2*(2*x-1)*(x-1)*a+(x-1)*(3*x-1)*b+(2*x-1)*(3*x-1)*(c-d))/(4*(x-1)^2*(3*x-1)^2))
    (hU:U=-(a+3*((2*x-1)*(3*x-1))*(4*x-1)*D)/(6*(x-1)*((3*x-1)*(5*x-1))))
    (hs:s=(d+24*x*((2*x-1)*(3*x-1))*D+6*x*(5*x-1)*U-2*(3*x-1)*F)/(2*((x-1)*(2*x-1)))):
    a=-3*D*(2*x-1)*(3*x-1)*(4*x-1)-6*U*(x-1)*(3*x-1)*(5*x-1) ∧
    b=2*s*(x-1)*(2*x-1)+12*D*(2*x-1)^2*(3*x-1)-6*U*(2*x-1)*(5*x-1)-2*F*(3*x-1) ∧
    c=2*s*x*(x-1)-6*D*(2*x-1)*(14*x^2-7*x+1)+6*U*(5*x-1)*(2*x^2-4*x+1)+2*F*x*(3*x-1) ∧
    d=2*s*(x-1)*(2*x-1)-24*D*x*(2*x-1)*(3*x-1)-6*U*x*(5*x-1)+2*F*(3*x-1):=by
  have e₁:x-1≠0:=by linarith
  have e₂:2*x-1≠0:=by linarith
  have e₃:3*x-1≠0:=by linarith
  have e₄:4*x-1≠0:=by linarith
  have e₅:5*x-1≠0:=by linarith
  have hD:= (eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num: (9:ℝ)≠0) e₁) (mul_ne_zero e₁ e₂)) (pow_ne_zero 2 e₄))).mp hD
  have hF:= (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num: (4:ℝ)≠0) (pow_ne_zero 2 e₁)) (pow_ne_zero 2 e₃))).mp hF
  have hU:= (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num: (6:ℝ)≠0) e₁) (mul_ne_zero e₃ e₅))).mp hU
  have hs:= (eq_div_iff (mul_ne_zero (by norm_num: (2:ℝ)≠0) (mul_ne_zero e₁ e₂))).mp hs
  have hb:b=2*s*(x-1)*(2*x-1)+12*D*(2*x-1)^2*(3*x-1)-6*U*(2*x-1)*(5*x-1)-2*F*(3*x-1):=by
    apply mul_left_cancel₀ (mul_ne_zero e₃ (pow_ne_zero 2 e₁))
    linear_combination hF-(3*x-1)*hD-((3*x-1)-2*(2*x-1))*(x-1)*hU+(3*x-1)*(2*x-1-x^2)*hs
  refine ⟨?_,hb,?_,?_⟩
  · linear_combination hU
  · apply mul_left_cancel₀ e₂
    linear_combination -hD-(x-1)*hU-x*(x-1)*hb-x^2*hs
  · linear_combination -hs
set_option maxRecDepth 6500 in
set_option maxHeartbeats 3800000 in
theorem solve3 (x a b c H W Z:ℝ) (hx:x ≤ 1/8)
  (hH:H=(a-b+c)/(18*((x-1)*(2*x-1))*(3*x-1)*(4*x-1)))
  (hW:W=(a-(4*x-1)*c-6*(3*x-1)*(4*x-1)*(34*x*x-11*x+1-2*(4*x-1)*(18*x*x-7*x+1))*H)/
   (6*(3*x-1)*((3*x-1)*(5*x-1))))
  (hZ:Z=-(c+6*((3*x-1)*(5*x-1))*W-12*(3*x-1)*(4*x-1)*(18*x*x-7*x+1)*H)/
   (6*(x-1)*((6*x-1)*(7*x-1)))):
  a=-6*W*x*(3*x-1)*(5*x-1)+6*H*(3*x-1)*(4*x-1)*(34*x^2-11*x+1)-6*Z*(x-1)*(4*x-1)*((6*x-1)*(7*x-1)) ∧
  b=-6*W*(x+1)*(3*x-1)*(5*x-1)+96*H*x*(3*x-1)*(4*x-1)^2-24*x*Z*(x-1)*((6*x-1)*(7*x-1)) ∧
  c=-6*W*(3*x-1)*(5*x-1)+12*H*(3*x-1)*(4*x-1)*(18*x^2-7*x+1)-6*Z*(x-1)*((6*x-1)*(7*x-1)):=by
 have e₁:x-1≠0:=by linarith
 have e₂:2*x-1≠0:=by linarith
 have e₃:3*x-1≠0:=by linarith
 have e₄:4*x-1≠0:=by linarith
 have e₅:5*x-1≠0:=by linarith
 have e₆:6*x-1≠0:=by linarith
 have e₇:7*x-1≠0:=by linarith
 have hH:= (eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num: (18:ℝ)≠0) (mul_ne_zero e₁ e₂)) e₃) e₄)).mp hH
 have hW:= (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num: (6:ℝ)≠0) e₃) (mul_ne_zero e₃ e₅))).mp hW
 have hZ:= (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num: (6:ℝ)≠0) e₁) (mul_ne_zero e₆ e₇))).mp hZ
 refine ⟨?_,?_,?_⟩
 · linear_combination -hW+(4*x-1)*hZ
 · linear_combination hH-hW+4*x*hZ
 · linear_combination hZ
set_option maxRecDepth 6500 in
set_option maxHeartbeats 3800000 in
def Solved(X:Basis ℝ)(Y:Fuel ℝ)(x r:ℝ)(G:Row)(T:Weight ℝ):Prop:=
 let A:=T.A
 let qA:=G 0
 let B:=T.B
 let qB:=G 1-2*r*A*X.a
 let b:=T.b
 let qb:=G 17/2
 let A1:=x-1
 let B1:=2*x-1
 let C1:=3*x-1
 let D1:=4*x-1
 let E1:=5*x-1
 let F1:=(6*x-1)*(7*x-1)
 let ab:=A1*B1
 let bc:=B1*C1
 let ce:=C1*E1
 let C:=T.C
 let qC:=(G 2-2*r^2*A*X.b)/ab
 let i:=T.i
 let qi:=(G 9/2-(B*X.c+r*b*X.d+Y.p*Y.a*X.g))/ab
 let j:=T.j
 let qj:=(G 5/2-(B*X.e+r*b*X.f+Y.p*Y.a*X.h))/(2*ab)
 let k:=T.k
 let qk:=(G 16-r^2*A*X.a*X.a+x*G 21)/(B1*B1)
 let d:=T.d
 let qd:=G 21-A1*k
 let b12:=r^2*b*X.c+d*X.d+Y.p*Y.b*X.g
 let b13:=r^2*b*X.e+d*X.f+Y.p*Y.b*X.h
 let m:=T.m
 let qm:=(G 14/2-b12)/(2*A1*A1)
 let bt:=fun c d' e f g h=> r*B*c*e+r^2*b*(c*f+d'*e)+d*d'*f+Y.p*(Y.d*g*h+Y.a*(c*h+e*g)+Y.b*(d'*h+f*g))
 let b22:=bt X.c X.d X.c X.d X.g X.g
 let b23:=bt X.c X.d X.e X.f X.g X.h
 let c13:=r*i*X.i+k*X.j+m*X.k+Y.q*Y.e*X.o
 let c14:=r*i*X.l+k*X.m+m*X.n+Y.q*Y.e*X.p
 let v3:=G 3-2*r^3*A*X.a*X.b+2*r*x*(b13-x*(c13-c14))
 let v7:=G 7-2*r*(b13+A1*(c13-2*x*c14))
 let v12:=G 12-r*(b22+2*c13*ab)
 let v20:=G 20-2*r*c14*ab
 let D:=T.D
 let qD:=(A1*(v3+x*v7)+B1*v12-x^2*v20)/(9*A1*ab*D1^2)
 let F:=T.F
 let qF:=(2*B1*A1*v3+A1*C1*v7+bc*(v12-v20))/(4*A1^2*C1^2)
 let U:=T.U
 let qU:=-(v3+3*bc*D1*D)/(6*A1*ce)
 let s:=T.s
 let qs:=(v20+24*x*bc*D+6*x*E1*U-2*C1*F)/(2*ab)
 let c23:=r^2*j*X.i+r*m*X.j+s*X.k+Y.q*Y.f*X.o
 let c24:=r^2*j*X.l+r*m*X.m+s*X.n+Y.q*Y.f*X.p
 let d01:=Y.z*Y.u*X.w-X.v*D
 let d11:=r*X.v^2*D+Y.z*(Y.t*X.w^2-2*Y.u*r*X.v*X.w)
 let V:=T.V
 let qV:=(G 6-2*r*b23+4*x*A1*(c23-c24)+12*d01*B1*(15*x^2-7*x+1))/(12*A1*ce)
 let ct:=fun a b' c d' e f g h=> r^2*(C*a*d'+r*i*(a*e+b'*d')+r*j*(a*f+c*d')+k*b'*e+m*(b'*f+c*e))+r*s*c*f+Y.q*(Y.i*g*h+r^2*Y.c*(a*h+d'*g)+r^2*Y.e*(b'*h+e*g)+r*Y.f*(c*h+f*g))
 let c33:=ct X.i X.j X.k X.i X.j X.k X.o X.o
 let c34:=ct X.i X.j X.k X.l X.m X.n X.o X.p
 let c44:=ct X.l X.m X.n X.l X.m X.n X.p X.p
 let v13:=G 13-c33*ab+3*d11*x*bc
 let v15:=G 15-2*c34*ab+6*d11*B1*bc
 let v22:=G 22-c44*ab+3*d11*bc
 let H:=T.G
 let qH:=(v13-v15+v22)/(18*ab*C1*D1)
 let W:=T.W
 let qW:=(v13-D1*v22-6*C1*D1*(34*x*x-11*x+1-2*D1*(18*x*x-7*x+1))*H)/(6*C1*ce)
 let Z:=T.Z
 let qZ:=-(v22+6*ce*W-12*C1*D1*(18*x*x-7*x+1)*H)/(6*A1*F1)
 A=qA∧
 B=qB∧
 b=qb∧
 C=qC∧
 i=qi∧
 j=qj∧
 k=qk∧
 d=qd∧
 m=qm∧
 D=qD∧
 F=qF∧
 U=qU∧
 s=qs∧
 V=qV∧
 H=qH∧
 W=qW∧
 Z=qZ
set_option maxRecDepth 6500 in
set_option maxHeartbeats 3800000 in
theorem solved (X:Basis ℝ)(Y:Fuel ℝ)(x r:ℝ)(G:Row):
  Solved X Y x r G (restore X Y x r G):=by
 exact⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
set_option maxRecDepth 6500 in
set_option maxHeartbeats 3800000 in
theorem Solved.matching {X:Basis ℝ} {Y:Fuel ℝ} {x r:ℝ} {G:Row} {T:Weight ℝ}
    (hs:Solved X Y x r G T) (hx:x ≤ 1/8) (hr:0 < r) (hrp:r=1 ∨ Y.p=0):
    Match (((T.up Y r).flat (X.up r)).row x) (stretch r G):=by
  have e₁:x-1≠0:=by linarith
  have e₂:2*x-1≠0:=by linarith
  have e₃:3*x-1≠0:=by linarith
  have e₅:5*x-1≠0:=by linarith
  dsimp only [Solved] at hs
  obtain ⟨hA,hB,hb,hC,hi,hj,hk,hd,hm,hD,hF,hU,hs,hV,hH,hW,hZ⟩:=hs
  obtain ⟨p₃,p₇,p₁₂,p₂₀⟩:=solve4 x _ _ _ _ _ _ _ _ hx hD hF hU hs
  obtain ⟨p₁₃,p₁₅,p₂₂⟩:=solve3 x _ _ _ _ _ _ hx hH hW hZ
  let R:= (T.up Y r).flat (X.up r)
  change R.a00=stretch r G 0 ∧
    2*R.a01+R.b00=stretch r G 1 ∧
    2*R.b01=stretch r G 17 ∧
    2*R.a02+R.c00*(x-1)*(2*x-1)=stretch r G 2 ∧
    2*R.b03+4*R.c02*(x-1)*(2*x-1)=stretch r G 5 ∧
    2*R.b02+2*R.c01*(x-1)*(2*x-1)=stretch r G 9 ∧
    R.a11-R.b11*x+R.c11*(3*x^2-3*x+1)=stretch r G 16 ∧
    R.b11+R.c11*(x-1)=stretch r G 21 ∧
    2*R.b12+4*R.c12*(x-1)^2=stretch r G 14 ∧
    2*R.a12-2*R.b13*x+2*R.c13*x^2-2*R.c14*x^2-3*R.d00*(2*x-1)*(3*x-1)*(4*x-1)-6*R.e00*(x-1)*(3*x-1)*(5*x-1)=stretch r G 3 ∧
    2*R.b13+2*R.c13*(x-1)-4*R.c14*x*(x-1)+2*R.c22*(x-1)*(2*x-1)+12*R.d00*(2*x-1)^2*(3*x-1)-6*R.e00*(2*x-1)*(5*x-1)-2*R.f*(3*x-1)=stretch r G 7 ∧
    R.b22+2*R.c13*(x-1)*(2*x-1)+2*R.c22*x*(x-1)-6*R.d00*(2*x-1)*(14*x^2-7*x+1)+6*R.e00*(5*x-1)*(2*x^2-4*x+1)+2*R.f*x*(3*x-1)=stretch r G 12 ∧
    2*R.c14*(x-1)*(2*x-1)+2*R.c22*(x-1)*(2*x-1)-24*R.d00*x*(2*x-1)*(3*x-1)-6*R.e00*x*(5*x-1)+2*R.f*(3*x-1)=stretch r G 20 ∧
    2*R.b23-4*R.c23*x*(x-1)+4*R.c24*x*(x-1)-12*R.d01*(2*x-1)*(15*x^2-7*x+1)+12*R.e01*(x-1)*(3*x-1)*(5*x-1)=stretch r G 6 ∧
    R.c33*(x-1)*(2*x-1)-3*R.d11*x*(2*x-1)*(3*x-1)-6*R.e11*x*(3*x-1)*(5*x-1)+6*R.g*(3*x-1)*(4*x-1)*(34*x^2-11*x+1)-6*R.z*(x-1)*(4*x-1)*((6*x-1)*(7*x-1))=stretch r G 13 ∧
    2*R.c34*(x-1)*(2*x-1)-6*R.d11*(2*x-1)^2*(3*x-1)-6*R.e11*(x+1)*(3*x-1)*(5*x-1)+96*R.g*x*(3*x-1)*(4*x-1)^2-24*x*R.z*(x-1)*((6*x-1)*(7*x-1))=stretch r G 15 ∧
    R.c44*(x-1)*(2*x-1)-3*R.d11*(2*x-1)*(3*x-1)-6*R.e11*(3*x-1)*(5*x-1)+12*R.g*(3*x-1)*(4*x-1)*(18*x^2-7*x+1)-6*R.z*(x-1)*((6*x-1)*(7*x-1))=stretch r G 22
  dsimp only [stretch,R,Book.flat,Weight.up,Basis.up]
  have hk:= (eq_div_iff (mul_ne_zero e₂ e₂)).mp hk
  have hj:= (eq_div_iff (mul_ne_zero (by norm_num: (2:ℝ)≠0) (mul_ne_zero e₁ e₂))).mp hj
  have hi:= (eq_div_iff (mul_ne_zero e₁ e₂)).mp hi
  have hm:= (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num: (2:ℝ)≠0) e₁) e₁)).mp hm
  have hV:= (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num: (12:ℝ)≠0) e₁) (mul_ne_zero e₃ e₅))).mp hV
  have divA:T.A/r^2*(r^2*X.a)=T.A*X.a:=by field_simp
  have divB2:T.B/r*(r^2*X.c)=r*T.B*X.c:=by field_simp <;> ring
  have divB3:T.B/r*(r^3*X.e)=r^2*T.B*X.e:=by field_simp <;> ring
  simp only [divA,divB2,divB3]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hA]
  · rw [hB];field_simp <;> ring
  · rw [hb];ring
  · have e:= (eq_div_iff (mul_ne_zero e₁ e₂)).mp hC
    rw [show T.A/r^2*(r^4*X.b)=r^2*T.A*X.b by field_simp <;> ring]
    linear_combination e
  · linear_combination (norm:= (rcases hrp with h|h <;> rw [h] <;> ring1)) 2*r^2*hj
  · linear_combination (norm:= (rcases hrp with h|h <;> rw [h] <;> ring1)) 2*r*hi
  · rw [hd]
    linear_combination hk
  · rw [hd];ring
  · linear_combination (norm:= (rcases hrp with h|h <;> rw [h] <;> ring1)) 2*r*hm
  · linear_combination (norm:= (rcases hrp with h|h <;> rw [h] <;> ring1)) -r*p₃
  · linear_combination (norm:= (rcases hrp with h|h <;> rw [h] <;> ring1)) -r*p₇
  · linear_combination (norm:= (rcases hrp with h|h <;> rw [h] <;> ring1)) -r*p₁₂
  · linear_combination -r*p₂₀
  · linear_combination (norm:= (rcases hrp with h|h <;> rw [h] <;> ring1)) r^2*hV
  · linear_combination -(r^2)*p₁₃
  · linear_combination -(r^2)*p₁₅
  · linear_combination -(r^2)*p₂₂
end Sparse
end
section
namespace Sparse
open Part06.MarkTrace Part06.MarkTrace.ProfileEval
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5200 in
structure Cloud(K:Type)where
 x:K
 S:K
 z:K
namespace Cloud
variable {K : Type} [Add K] [Mul K] [Sub K] [Div K] [Neg K]
    [∀ n : ℕ, OfNat K n] [Pow K ℕ]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5200 in
def atSize(x s:K):Cloud K:=
 ⟨x,s*(1-s*x),(1-2*s*x)/(1-2*x)⟩
variable (w : Cloud K)
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5200 in
def b:=w.x/(1-w.x)
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5200 in
def t:=(1-2*w.x)*w.z
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5200 in
def q:=(1-w.x)*w.z
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5200 in
def e:=(1-w.b)*w.S-(1-2*w.x)*w.z^2
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5200 in
def g:=(1-2*w.b)*w.S-(2-3*w.x)*w.z^2
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5200 in
def a:=2*w.x*w.b*w.S+(1-2*w.x^2)*w.z^2
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5200 in
def i:=w.b*w.S-w.x*w.z^2
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5200 in
def d:=w.e*w.x*w.b*w.S+2*w.i*w.q^2
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5200 in
def b₂:=(1-w.x)*(1-2*w.x)*w.S*w.e
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5200 in
def b₃:=9*w.b₂*(w.S-2*(1-2*w.x)*(4*w.x*w.S+(1-2*w.x)^2*w.z^2))
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5200 in
def b₄:=w.S-3*(1-3*w.x)*(4*w.x*w.S+(1-2*w.x)^2*w.z^2)
variable (P : Cloud ℝ)
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5200 in
def face (c l:ℝ):Row:=
 model P.x P.b (P.z/Real.sqrt P.S) c (l*Real.sqrt P.S) P.S
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5200 in
structure Right:Prop where
 hx:0< P.x
 he:P.x≤1/8
 hs:0< P.S
 hz:0< P.z
 hp:0< P.e
 hs4:P.b₃*P.b₄=0
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5200 in
lemma Right.hb(h:P.Right):P.x*P.b+P.x-P.b=0:=by
 have hx:=h.he
 have h1:0<1-P.x:=by linarith
 unfold b
 field_simp
 ring
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5200 in
lemma edge {x:ℝ} (hx:0 < x) (hu:x ≤ 1/8):
  (atSize x 2).Right ∧ (atSize x 2).b₃=0:=by
 have b:0 < 1-2*x:=by linarith
 have d:0 < 1-x:=by linarith
 have t: (atSize x 2).b₃=0:=by
  unfold b₃
  have eq: (atSize x 2).S-2*(1-2*x)*(4*x*(atSize x 2).S+(1-2*x)^2*(atSize x 2).z^2)=0:=by
   dsimp only [atSize]
   field_simp
   ring
  exact mul_eq_zero_of_right _ eq
 refine ⟨⟨hx,hu,mul_pos (by norm_num) b,div_pos (show 0<1-2*2*x by linarith) b,?_,by rw [t,zero_mul]⟩,t⟩
 dsimp only [e,Cloud.b,atSize]
 rw [show (2:ℝ)*2=4 by norm_num]
 have eq: (1-x/(1-x))*(2*(1-2*x))-(1-2*x)*((1-4*x)/(1-2*x))^2=
   (1-3*x)/((1-x)*(1-2*x)):=by field_simp;ring
 rw [eq]
 exact div_pos (by linarith) (mul_pos d b)
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5200 in
lemma tri {x:ℝ} (hx:0 < x) (hu:x ≤ 1/8): (atSize x 3).Right:=by
 have b:0 < 1-2*x:=by linarith
 have d:0 < 1-x:=by linarith
 have t: (atSize x 3).b₄=0:=by
  dsimp only [b₄,atSize]
  rw [div_pow,← mul_div_assoc,mul_div_cancel_left₀ _ (pow_ne_zero 2 b.ne')]
  ring
 refine ⟨hx,hu,mul_pos (by norm_num) (show 0<1-3*x by linarith),div_pos (show 0<1-2*3*x by linarith) b,?_,by rw [t,mul_zero]⟩
 dsimp only [e,Cloud.b,atSize]
 rw [show (2:ℝ)*3=6 by norm_num]
 have eq: (1-x/(1-x))*(3*(1-3*x))-(1-2*x)*((1-6*x)/(1-2*x))^2=
   (2*(1-4*x))/((1-x)*(1-2*x)):=by
  rw [div_pow,sq (1-2*x),← mul_div_assoc,mul_div_mul_left _ _ b.ne']
  apply (eq_div_iff (mul_ne_zero d.ne' b.ne')).mpr
  have t₁:=div_mul_cancel₀ x d.ne'
  have t₂:=div_mul_cancel₀ ((1-6*x)^2) b.ne'
  linear_combination -(3*(1-3*x)*(1-2*x))*t₁-(1-x)*t₂
 rw [eq]
 exact div_pos (by linarith) (mul_pos d b)
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5200 in
structure Eval:Prop where
 he:E P.x P.b (P.z/Real.sqrt P.S)=P.e/P.S
 hg:ProfileEval.g P.x P.b (P.z/Real.sqrt P.S)=P.g/P.S
 hu:u P.x P.b (P.z/Real.sqrt P.S)=P.a/P.S
 hi:A P.x P.b (P.z/Real.sqrt P.S)=P.i/P.S
 hq:ProfileEval.q P.x (P.z/Real.sqrt P.S)=P.q/Real.sqrt P.S
 ht:ProfileEval.t P.x (P.z/Real.sqrt P.S)=P.t/Real.sqrt P.S
 hd:D P.x P.b (P.z/Real.sqrt P.S)=P.d/P.S^2
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5200 in
lemma eval(h:P.Right):P.Eval:=by
 have hs:=h.hs
 refine⟨?_,?_,?_,?_,?_,?_,?_⟩<;>
  simp only[E,ProfileEval.g,u,A,D,ProfileEval.q,ProfileEval.t,e,g,a,i,q,t,d,
   div_pow,Real.sq_sqrt hs.le,←mul_div_assoc]<;> field_simp<;> ring
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5200 in
lemma vars(h:P.Right)(c l:ℝ):
  P.face c l 10=c*P.S*P.e*P.g∧ P.face c l 18=c*P.S*P.e*P.a∧
  P.face c l 11=l*P.S*P.e*P.q*(P.g-P.i)∧ P.face c l 19=l*P.S*P.e*P.q*(P.a+P.i)∧
  P.face c l 4=P.S^2*P.e^2∧ P.face c l 8=P.S*P.e^2*(P.x*P.S+P.q^2):=by
 have a:=P.eval h
 have b:=h.hs
 simp only[face,model,a.he,a.hg,a.hu,a.hi,a.hq,div_pow,Real.sq_sqrt b.le]
 refine⟨?_,?_,?_,?_,?_,?_⟩<;> field_simp<;> ring
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5200 in
def touch (T G:Row) (c l:ℝ):Prop:=
 ∀ u v:ℝ,Germ fun r:ℝ=>
  sum23 T (P.face (c+r*u) (l+r*v))-sum23 G (P.face (c+r*u) (l+r*v))
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5200 in
def eqns(T G:Row):Prop:=
 P.g*(T 10-G 10)+P.a*(T 18-G 18)=0∧
 (P.g-P.i)*(T 11-G 11)+(P.a+P.i)*(T 19-G 19)=0∧
 P.S*(T 4-G 4)+(P.x*P.S+P.q^2)*(T 8-G 8)=0
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5200 in
lemma touch.rows {T G:Row} {c l:ℝ} (h:P.Right) (m:Match T G)
  (hc:P.touch T G c l):P.eqns T G:=by
 let a:=P.g*(T 10-G 10)+P.a*(T 18-G 18)
 let b:= (P.g-P.i)*(T 11-G 11)+(P.a+P.i)*(T 19-G 19)
 let d:=P.S*(T 4-G 4)+(P.x*P.S+P.q^2)*(T 8-G 8)
 have val (u v:ℝ):
   sum23 T (P.face u v)-sum23 G (P.face u v)=P.S*P.e*(u*a+v*P.q*b+P.e*d):=by
  obtain ⟨h0,h1,h17,h2,h5,h9,h16,h21,h14,h3,h7,h12,h20,h6,h13,h15,h22⟩:=m
  obtain ⟨s,t,x,y,z,w⟩:=P.vars h u v
  unfold sum23
  rw [h0,h1,h17,h2,h5,h9,h16,h21,h14,h3,h7,h12,h20,h6,h13,h15,h22,s,t,x,y,z,w]
  unfold a b d
  ring
 have he:P.S*P.e ≠ 0:= (mul_pos h.hs h.hp).ne'
 have dir (u v:ℝ):u*a+v*P.q*b=0:=by
  have eq:= (hc u v).2
  simp_rw [val] at eq
  have hv:= ((hasDerivAt_id' (0:ℝ)).mul_const (P.S*P.e*(u*a+v*P.q*b))).const_add
    (P.S*P.e*(c*a+l*P.q*b+P.e*d))
  have hh:HasDerivAt (fun r:ℝ=>
    P.S*P.e*((c+r*u)*a+(l+r*v)*P.q*b+P.e*d)) (P.S*P.e*(u*a+v*P.q*b)) 0:=by
   apply (show HasDerivAt (fun r:ℝ=> P.S*P.e*(c*a+l*P.q*b+P.e*d)+r*(P.S*P.e*(u*a+v*P.q*b))) (P.S*P.e*(u*a+v*P.q*b)) 0 by simpa using hv).congr_of_eventuallyEq
   exact Filter.Eventually.of_forall fun r=> by ring
  exact (mul_eq_zero.mp (hh.unique eq)).resolve_left he
 have ae:a=0:=by simpa using dir 1 0
 have qn:P.q ≠ 0:= (mul_pos (sub_pos.mpr (lt_of_le_of_lt h.he (by norm_num))) h.hz).ne'
 have be:b=0:=by simpa [qn] using dir 0 1
 refine ⟨ae,be,?_⟩
 have hz:= (hc 0 0).1
 simp only [val] at hz
 change d=0
 simpa [ae,be,h.hs.ne',h.hp.ne'] using hz
end Cloud
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5200 in
private lemma pair(a b c d u v:ℝ)(D:a*d-b*c≠0)(p:a*u+b*v=0)(q:c*u+d*v=0):
  u=0∧ v=0:=by
 constructor<;> apply mul_left_cancel₀ D
 ·linear_combination d*p-b*q
 ·linear_combination a*q-c*p
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5200 in
private lemma det {x:ℝ} (h:x ≤ 1/8):
    let U:=Cloud.atSize x 2
    let V:=Cloud.atSize x 3
    U.g*V.a-U.a*V.g ≠ 0 ∧
    (U.g-U.i)*(V.a+V.i)-(U.a+U.i)*(V.g-V.i) ≠ 0 ∧
    U.S*(V.x*V.S+V.q^2)-(U.x*U.S+U.q^2)*V.S ≠ 0:=by
  let U:=Cloud.atSize x 2
  let V:=Cloud.atSize x 3
  have ht:0<1-x:=by linarith
  have hu:0<1-2*x:=by linarith
  have v:U.S*V.z^2-U.z^2*V.S ≠ 0:=by
    have hh:U.S*V.z^2-U.z^2*V.S= (5*x-1)/(1-2*x)^2:=by
      dsimp only [U,V,Cloud.atSize]
      field_simp
      ring
    rw [hh]
    exact div_ne_zero (by linarith) (pow_ne_zero _ hu.ne')
  have t:=mul_ne_zero hu.ne' v
  have t':=mul_ne_zero (pow_ne_zero 2 ht.ne') v
  change U.g*V.a-U.a*V.g ≠ 0 ∧
    (U.g-U.i)*(V.a+V.i)-(U.a+U.i)*(V.g-V.i) ≠ 0 ∧
    U.S*(V.x*V.S+V.q^2)-(U.x*U.S+U.q^2)*V.S ≠ 0
  refine ⟨?_,?_,?_⟩
  · refine ne_of_eq_of_ne ?_ t
    simp only [Cloud.g,Cloud.a,Cloud.b,show U.x=x from rfl,show V.x=x from rfl]
    field_simp
    ring
  · refine ne_of_eq_of_ne ?_ t
    simp only [Cloud.g,Cloud.a,Cloud.b,Cloud.i,show U.x=x from rfl,show V.x=x from rfl]
    field_simp
    ring
  · refine ne_of_eq_of_ne ?_ t'
    simp only [Cloud.q,show U.x=x from rfl,show V.x=x from rfl]
    ring
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5200 in
theorem unique_rows {x c l c' l':ℝ}{T G:Row}(hx:0< x)(he:x≤1/8)
  (m:Match T G)
  (h: (Cloud.atSize x 2).touch T G c l)
  (g: (Cloud.atSize x 3).touch T G c' l')(A:Row):
  sum23 T A=sum23 G A:=by
 obtain⟨v₁,v₂,v₃⟩:=det he
 obtain⟨a,b,d⟩:=Cloud.touch.rows _ (Cloud.edge hx he).1 m h
 obtain⟨a',b',d'⟩:=Cloud.touch.rows _ (Cloud.tri hx he) m g
 obtain⟨x₀,x₁⟩:=pair _ _ _ _ _ _ v₁ a a'
 obtain⟨x₂,x₃⟩:=pair _ _ _ _ _ _ v₂ b b'
 obtain⟨x₄,x₅⟩:=pair _ _ _ _ _ _ v₃ d d'
 obtain⟨h0,h1,h17,h2,h5,h9,h16,h21,h14,h3,h7,h12,h20,h6,h13,h15,h22⟩:=m
 unfold sum23
 rw[h0,h1,h17,h2,h5,h9,h16,h21,h14,h3,h7,h12,h20,h6,h13,h15,h22,
   sub_eq_zero.mp x₀,sub_eq_zero.mp x₁,sub_eq_zero.mp x₂,sub_eq_zero.mp x₃,
   sub_eq_zero.mp x₄,sub_eq_zero.mp x₅]
end Sparse
end
section
namespace Sparse
open Part06.MarkTrace Part06.MarkTrace.Pivot Part06.MarkTrace.ProfileEval Part06.MarkTrace.Cone
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 6500 in
def Panel.value(P:Panel ℝ)(s t u v:ℝ):=
 s^2*P.a+2*s*t*P.b+t^2*P.d+2*s*u*P.c+2*t*u*P.e+u^2*P.f+
 P.p*v*(2*(s*P.g+t*P.h+u*P.i)+v*P.j)
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 6500 in
lemma Panel.ray (P:Panel ℝ){h:ℝ}(hh:0< h)(q:Quad)
  (r s t u v:ℝ)
  (hf:∀a b c d,h*q a b c d=r*(a*s+b*t+c*u+d*v)^2):
  h*P.fee q=r*P.value s t u v:=by
 have hv (a b c d):=(eq_div_iff hh.ne').mpr ((mul_comm _ _).trans (hf a b c d))
 unfold fee matrix polar S4.dot S3.dot S2.dot value
 simp only[hv,zero_mul,one_mul,zero_add,add_zero]
 field_simp
 ring
namespace Cloud
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 6500 in
private lemma scale (x:ℝ) (G:Row) (hx:0 < x):
  x^4*s4 G (1/x)=
  (1-3*x)*(1-4*x)*(1-5*x)*(1-6*x)*m4 G 1 1 -
  4*x*(1-3*x)*(1-4*x)*(1-5*x)*m3 G 0 1 (-2) (-2) +
  6*x^2*(1-3*x)*(1-4*x)*m2 G 0 0 0 0 (-2) 4 -
  4*x^3*(1-3*x)*m1 G 0 0 0 6 + x^4*m0 G 0 0 6:=by
 unfold s4
 field_simp
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 6500 in
private lemma eval4 (x b z c l y:ℝ) (hx:0 < x) (hb:x*b+x-b=0):
  x^4*s4 (model x b z c l y) (1/x)=
  9*(1-x)*(1-2*x)*E x b z*(1-2*(1-2*x)*(4*x+(1-2*x)^2*z^2))*
   (1-3*(1-3*x)*(4*x+(1-2*x)^2*z^2))*y^4:=by
 rw [scale _ _ hx]
 simp only [m2,m3,m4,m0,m1,model,ProfileEval.g,u,D,E,A,ProfileEval.q,ProfileEval.t]
 linear_combination (-3*y^4*(1-b-(1-2*x)*z^2)*(-3456*b*x^5+6192*b*x^4-3756*b*x^3+
  1046*b*x^2-142*b*x+8*b+6912*x^6*z^2-16800*x^5*z^2+3456*x^5+16292*x^4*z^2-
  7008*x^4-8482*x^3*z^2+4496*x^3+2604*x^2*z^2-1288*x^2-452*x*z^2+173*x+34*z^2-9))*hb
variable (P : Cloud ℝ)
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 6500 in
def y₀(X:Basis ℝ)(c l:ℝ):=c^2+P.S*l^2*X.a+P.S*P.e*X.b
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 6500 in
def y₁(X:Basis ℝ)(c l:ℝ):=c*l+P.e*(l*X.c+P.q*X.e)
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 6500 in
def y₂(X:Basis ℝ)(l:ℝ):=P.t*l^2+P.e*(l*X.d+P.q*X.f)
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 6500 in
def v₁(X:Basis ℝ)(l:ℝ):=P.e*(l*X.g+P.q*X.h)
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 6500 in
def y₃(X:Basis ℝ)(c:ℝ):=c+P.g*X.i+P.a*X.l
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 6500 in
def y₄(X:Basis ℝ)(l:ℝ):=l^2+P.g*X.j+P.a*X.m
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 6500 in
def y₅(X:Basis ℝ)(l:ℝ):=2*l*P.q+P.g*X.k+P.a*X.n
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 6500 in
def v₂(X:Basis ℝ):=P.g*X.o+P.a*X.p
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 6500 in
def y₆(X:Basis ℝ)(l:ℝ):=l-P.z*X.v
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 6500 in
def v₃(X:Basis ℝ):=P.z*X.w
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 6500 in
def charge (K:Book ℝ) (X:Basis ℝ) (c l:ℝ):=
  K.A * P.y₀ X c l ^ 2 +
  P.S * K.B.value (P.y₁ X c l) (P.y₂ X l) 0 (P.v₁ X l) +
  P.b₂ * K.C.value (P.y₃ X c) (P.y₄ X l) (P.y₅ X l) (P.v₂ X) +
  P.b₃ * K.D.value (P.y₆ X l) 0 0 (P.v₃ X)
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 6500 in
theorem price (h:P.Right) (K:Book ℝ) (X:Basis ℝ) (c l:ℝ):
  K.form X P.x (P.face c l)=P.charge K X c l:=by
 have ha:=P.eval h
 have hx:=h.hx
 have hb:=h.hb P
 have hs:=h.hs
 have hr:=Real.sqrt_pos.mpr hs
 have r0:m0 (P.face c l) 1 X.a X.b= (P.y₀ X c l)^2:=by
  rw [face,eval0,ha.he,y₀,mul_pow,Real.sq_sqrt hs.le]
  congr 1
  field_simp
 have r1:P.x*K.B.fee (X.line (P.face c l) P.x)=
   P.S*K.B.value (P.y₁ X c l) (P.y₂ X l) 0 (P.v₁ X l):=by
  apply Panel.ray _ hx
  intro a b i d
  rw [Basis.line,face,eval1 _ _ _ _ _ _ hx,ha.he,ha.ht,ha.hq]
  conv_rhs=> rw [← Real.sq_sqrt hs.le,← mul_pow]
  congr 1
  simp only [y₁,y₂,v₁,mul_pow,Real.sq_sqrt hs.le]
  field_simp
  try rw [Real.sq_sqrt hs.le]
  ring
 have r2:P.x^2*K.C.fee (X.pair (P.face c l) P.x)=
   P.b₂*K.C.value (P.y₃ X c) (P.y₄ X l) (P.y₅ X l) (P.v₂ X):=by
  apply Panel.ray _ (pow_pos hx 2)
  intro a b i d
  rw [Basis.pair,face,eval2 _ _ _ _ _ _ hx hb,ha.he,ha.hg,ha.hu,ha.hq]
  simp only [b₂,y₃,y₄,y₅,v₂,mul_pow,Real.sq_sqrt hs.le]
  field_simp
  ring
 have r3:P.x^3*K.D.fee (X.triple (P.face c l) P.x)=
   P.b₃*K.D.value (P.y₆ X l) 0 0 (P.v₃ X):=by
  apply Panel.ray _ (pow_pos hx 3)
  intro a b i d
  rw [Basis.triple,face,eval3 _ _ _ _ _ _ hx hb,ha.he]
  simp only [b₃,b₂,y₆,v₃,div_pow,Real.sq_sqrt hs.le,mul_zero,add_zero]
  have q:l*Real.sqrt P.S*a+(X.w*d-X.v*a)*P.S*(P.z/Real.sqrt P.S)=
    Real.sqrt P.S*(a*(l-P.z*X.v)+d*(P.z*X.w)):=by
   field_simp
   rw [Real.sq_sqrt hs.le]
   ring
  rw [q,mul_pow,Real.sq_sqrt hs.le]
  field_simp
 have rh:P.x^3*K.hook.fee (fun a b _ _=> t3 (P.face c l) (1/P.x) a b)=0:=by
  simpa only [zero_mul] using (Panel.ray K.hook (pow_pos hx 3)
   (fun a b _ _=> t3 (P.face c l) (1/P.x) a b) 0 0 0 0 0
   (fun a b _ _=> by rw [zero_mul];exact evalH _ _ _ _ _ _ hx hb a b))
 have r4:P.x^4*s4 (P.face c l) (1/P.x)=0:=by
  rw [face,eval4 _ _ _ _ _ _ hx hb,ha.he,← h.hs4]
  simp only [b₃,b₂,b₄,div_pow,Real.sq_sqrt hs.le]
  field_simp
 have rm:P.x^2*t2 (P.face c l) (1/P.x)=0:=evalM _ _ _ _ _ _ hx
 have rx:P.x^4*t4 (P.face c l) (1/P.x)=0:=evalX _ _ _ _ _ _ hx hb
 unfold Book.form charge
 rw [r0,r1,r2,r3,rh,mul_right_comm _ K.F,rm,mul_right_comm _ K.G,r4,mul_right_comm _ K.Z,rx]
 ring
end Cloud
end Sparse
end
section
namespace Sparse
open Part06.MarkTrace Part06.MarkTrace.ProfileEval
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
def First(f:ℝ→ℝ)(a b:ℝ):=f 0=a∧ HasDerivAt f b 0
namespace First
variable {f g : ℝ → ℝ} {a b c d : ℝ}
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma add (x:First f a b) (y:First g c d):
  First (fun t=> f t + g t) (a+c) (b+d):= ⟨by simp only [x.1,y.1],x.2.add y.2⟩
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma mul (x:First f a b) (y:First g c d):
  First (fun t=> f t * g t) (a*c) (b*c+a*d):=by
 exact ⟨by simp only [x.1,y.1],(x.2.mul y.2).congr_deriv (by rw [x.1,y.1])⟩
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma const (a:ℝ):First (fun _=> a) a 0:= ⟨rfl,hasDerivAt_const _ _⟩
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma affine (a b:ℝ):First (fun t=> a+t*b) a b:=
 ⟨by simp,by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a⟩
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma sub (x:First f a b) (y:First g c d):
  First (fun t=> f t - g t) (a-c) (b-d):= ⟨by simp only [x.1,y.1],x.2.sub y.2⟩
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma sc (x:First f a b) (u:ℝ):
  First (fun t=> u * f t) (u*a) (u*b):= ⟨by simp only [x.1],x.2.const_mul u⟩
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma right (x:First f a b) (u:ℝ):
  First (fun t=> f t * u) (a*u) (b*u):= ⟨by simp only [x.1],x.2.mul_const u⟩
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma sq (x:First f a b):First (fun t=> (f t)^2) (a^2) (2*a*b):=by
 simpa only [pow_two,two_mul,add_mul,mul_comm a b] using x.mul x
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma fix(x:First f a b)(h:a=c)(k:b=d):First f c d:=h▸k▸x
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma same (x:First f a b)(y:First g a b):Germ (fun t=> f t-g t):=
 ⟨sub_eq_zero.mpr (x.1.trans y.1.symm),(x.2.sub y.2).congr_deriv (sub_self b)⟩
end First
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma Panel.charge (P:Panel ℝ) (w:ℝ) {f g h i:ℝ → ℝ} {a b c d A B C D:ℝ}
  (xf:First f a A) (xg:First g b B) (xh:First h c C) (xi:First i d D)
  (hs:w=0 ∨ (a=0 ∧ b=0 ∧ c=0)):
  First (fun t=> w*P.value (f t) (g t) (h t) (i t))
   (w*P.p*d*d*P.j) (2*w*P.p*d*(P.g*A+P.h*B+P.i*C+P.j*D)):=by
 have Q:= (((((((xf.sq.right P.a).add (((xf.sc 2).mul xg).right P.b)).add
  (xg.sq.right P.d)).add (((xf.sc 2).mul xh).right P.c)).add
  (((xg.sc 2).mul xh).right P.e)).add (xh.sq.right P.f)).add
  ((xi.sc P.p).mul (((((xf.right P.g).add (xg.right P.h)).add (xh.right P.i)).sc 2).add
   (xi.right P.j)))).sc w
 apply Q.fix <;> rcases hs with h'|⟨ha,hb,hc⟩
 · rw [h'];ring
 · rw [ha,hb,hc];ring
 · rw [h'];ring
 · rw [ha,hb,hc];ring
namespace Cloud
variable (P : Cloud ℝ)
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
structure Kernel(X:Basis ℝ)(c l:ℝ):Prop where
 h0:P.y₀ X c l=0
 h1:P.y₁ X c l=0
 h2:P.y₂ X l=0
 h3:P.y₃ X c=0
 h4:P.y₄ X l=0
 h5:P.y₅ X l=0
 h6:P.b₃=0∨ P.y₆ X l=0
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
structure Rates(K:Book ℝ)(X:Basis ℝ)(c l a b d:ℝ):Prop where
 val:P.S*K.B.p*P.v₁ X l*P.v₁ X l*K.B.j+P.b₂*K.C.p*P.v₂ X*P.v₂ X*K.C.j+
  P.b₃*K.D.p*P.v₃ X*P.v₃ X*K.D.j=a
 dc:P.S*K.B.p*P.v₁ X l*K.B.g*l+P.b₂*K.C.p*P.v₂ X*K.C.g=b
 dl:P.S*K.B.p*P.v₁ X l*(K.B.g*(c+P.e*X.c)+K.B.h*(2*P.t*l+P.e*X.d)+K.B.j*P.e*X.g)+
  P.b₂*K.C.p*P.v₂ X*(2*l*K.C.h+2*P.q*K.C.i)+P.b₃*K.D.p*P.v₃ X*K.D.g=d
open First
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
theorem rate (K:Book ℝ) (X:Basis ℝ) {c l a b d:ℝ} (h:P.Kernel X c l)
    (s:P.Rates K X c l a b d) (u v:ℝ):
    First (fun t:ℝ=> P.charge K X (c+t*u) (l+t*v)) a (2*(b*u+d*v)):=by
  have A:=affine c u
  have B:=affine l v
  have h0:= (((A.sq.add ((B.sq.sc P.S).right X.a)).add (const (P.S*P.e*X.b))).sq.sc K.A)
  have h1:= (A.mul B).add (((B.right X.c).add (const (P.q*X.e))).sc P.e)
  have h2:= (B.sq.sc P.t).add (((B.right X.d).add (const (P.q*X.f))).sc P.e)
  have t1:= ((B.right X.g).add (const (P.q*X.h))).sc P.e
  have h3:= (A.add (const (P.g*X.i))).add (const (P.a*X.l))
  have h4:= (B.sq.add (const (P.g*X.j))).add (const (P.a*X.m))
  have h5:= (((B.sc 2).right P.q).add (const (P.g*X.k))).add (const (P.a*X.n))
  have h6:=B.sub (const (P.z*X.v))
  have r1:=K.B.charge P.S h1 h2 (const 0) t1 (.inr ⟨h.h1,h.h2,rfl⟩)
  have r2:=K.C.charge P.b₂ h3 h4 h5 (const (P.v₂ X)) (.inr ⟨h.h3,h.h4,h.h5⟩)
  have r3:=K.D.charge P.b₃ h6 (const 0) (const 0) (const (P.v₃ X))
    (h.h6.imp_right fun z=> ⟨z,rfl,rfl⟩)
  have hz:c^2+P.S*l^2*X.a+P.S*P.e*X.b=0:=h.h0
  apply (((h0.add r1).add r2).add r3).fix
  · rw [hz,← s.val]
    unfold v₁
    ring
  · rw [hz,← s.dc,← s.dl]
    unfold v₁
    ring
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
theorem touch_of_rate {x:ℝ} {K:Book ℝ} {X:Basis ℝ} {c l a b d:ℝ} {T:Row}
  (r:P.Right) (hx:x=P.x) (h:P.Kernel X c l)
  (s:P.Rates K X c l a b d)
  (hf:∀ u v:ℝ,First (fun t=> sum23 T (P.face (c+t*u) (l+t*v))) a (2*(b*u+d*v))):
  P.touch ((K.flat X).row x) T c l:=by
 intro u v
 subst x
 simp_rw [← Book.apply _ _ r.hx,P.price r]
 exact (P.rate K X h s u v).same (hf u v)
end Cloud
end Sparse
end
section
namespace Sparse
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5000 in
structure Mat(A:Type)where
 a:A
 b:A
 c:A
 d:A
variable {K : Type} [Add K] [Mul K] [Sub K] [Div K] [Neg K]
  [∀ n : ℕ, OfNat K n] [Pow K ℕ]
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5000 in
def Mat.det(M:Mat K):=M.a*M.d-M.b*M.c
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5000 in
def Mat.inv(M:Mat K):Mat K:=
 let t:=1/M.det
 ⟨M.d*t,-M.b*t,-M.c*t,M.a*t⟩
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5000 in
def Mat.vec(M:Mat K)(a b:K):=(M.a*a+M.b*b,M.c*a+M.d*b)
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5000 in
theorem Mat.restore (M:Mat ℝ)(h:M.det≠0)(u v:ℝ):
  M.vec (M.inv.vec u v).1 (M.inv.vec u v).2=(u,v):=by
 unfold vec inv
 dsimp only
 apply Prod.ext<;> dsimp only<;> field_simp<;> unfold det<;> ring
variable (U V : Cloud K) (c l d m : K)
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5000 in
def m₀:Mat K:=⟨U.S*l^2,U.S*U.e,V.S*m^2,V.S*V.e⟩
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5000 in
def m₁:Mat K:=⟨U.e*l,U.e*U.q,V.e*m,V.e*V.q⟩
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5000 in
def m₂:Mat K:=⟨U.g,U.a,V.g,V.a⟩
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5000 in
def plane (u v:K):Basis K:=
 let A:= (m₀ U V l m).inv
 let B:= (m₁ U V l m).inv
 let C:= (m₂ U V).inv
 let ab:=A.vec (-(c^2)) (-(d^2))
 let ce:=B.vec (-(c*l)) (-(d*m))
 let df:=B.vec (-(U.t*l^2)) (-(V.t*m^2))
 let gh:=B.vec u v
 let il:=C.vec (-c) (-d)
 let jm:=C.vec (-(l^2)) (-(m^2))
 let kn:=C.vec (-(2*l*U.q)) (-(2*m*V.q))
 let op:=C.vec u v
 ⟨ab.1,ab.2,ce.1,df.1,ce.2,df.2,gh.1,gh.2,
  il.1,jm.1,kn.1,il.2,jm.2,kn.2,op.1,op.2,m/V.z,1/V.z⟩
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5000 in
structure Cloud.Contact(P:Cloud ℝ)(X:Basis ℝ)(c l u:ℝ):Prop where
 h0:P.y₀ X c l=0
 h1:P.y₁ X c l=0
 h2:P.y₂ X l=0
 h3:P.y₃ X c=0
 h4:P.y₄ X l=0
 h5:P.y₅ X l=0
 va:P.v₁ X l=u
 vb:P.v₂ X=u
namespace Cloud
variable {P : Cloud ℝ} {X : Basis ℝ} {a b u : ℝ}
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5000 in
theorem Contact.up (H:P.Contact X a b u) (r:ℝ)
    (h:P.b₃=0 ∨ P.y₆ X b=0):P.Kernel (X.up r) (r^2*a) (r*b):=by
  obtain ⟨h0,h1,h2,h3,h4,h5,_,_⟩:=H
  unfold y₀ at h0
  unfold y₁ at h1
  unfold y₂ at h2
  unfold y₃ at h3
  unfold y₄ at h4
  unfold y₅ at h5
  constructor <;> simp only [Basis.up,y₀,y₁,y₂,y₃,y₄,y₅,y₆]
  · linear_combination r^4*h0
  · linear_combination r^3*h1
  · linear_combination r^2*h2
  · linear_combination r^2*h3
  · linear_combination r^2*h4
  · linear_combination r*h5
  · apply h.imp_right
    intro hz
    unfold y₆ at hz
    linear_combination r*hz
end Cloud
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5000 in
theorem span {U V:Cloud ℝ} {l m:ℝ}
    (ha: (m₀ U V l m).det ≠ 0) (hb: (m₁ U V l m).det ≠ 0)
    (he: (m₂ U V).det ≠ 0) (hz:0 < V.z) (c d u v:ℝ):
    let X:=plane U V c l d m u v
    U.Contact X c l u ∧ V.Contact X d m v ∧ V.y₆ X m=0 ∧ V.v₃ X=1:=by
  let X:=plane U V c l d m u v
  have h0:= (m₀ U V l m).restore ha (-(c^2)) (-(d^2))
  have h1:= (m₁ U V l m).restore hb (-(c*l)) (-(d*m))
  have h2:= (m₁ U V l m).restore hb (-(U.t*l^2)) (-(V.t*m^2))
  have h3:= (m₂ U V).restore he (-c) (-d)
  have h4:= (m₂ U V).restore he (-(l^2)) (-(m^2))
  have h5:= (m₂ U V).restore he (-(2*l*U.q)) (-(2*m*V.q))
  have h6:= (m₁ U V l m).restore hb u v
  have h7:= (m₂ U V).restore he u v
  change U.Contact X c l u ∧ V.Contact X d m v ∧ V.y₆ X m=0 ∧ V.v₃ X=1
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · have h:U.S*l^2*X.a+U.S*U.e*X.b=-(c^2):=congrArg Prod.fst h0
    unfold Cloud.y₀
    linear_combination h
  · have h:U.e*l*X.c+U.e*U.q*X.e=-(c*l):=congrArg Prod.fst h1
    unfold Cloud.y₁
    linear_combination h
  · have h:U.e*l*X.d+U.e*U.q*X.f=-(U.t*l^2):=congrArg Prod.fst h2
    unfold Cloud.y₂
    linear_combination h
  · have h:U.g*X.i+U.a*X.l=-c:=congrArg Prod.fst h3
    unfold Cloud.y₃
    linear_combination h
  · have h:U.g*X.j+U.a*X.m=-(l^2):=congrArg Prod.fst h4
    unfold Cloud.y₄
    linear_combination h
  · have h:U.g*X.k+U.a*X.n=-(2*l*U.q):=congrArg Prod.fst h5
    unfold Cloud.y₅
    linear_combination h
  · have h:U.e*l*X.g+U.e*U.q*X.h=u:=congrArg Prod.fst h6
    unfold Cloud.v₁
    linear_combination h
  · have h:U.g*X.o+U.a*X.p=u:=congrArg Prod.fst h7
    unfold Cloud.v₂
    linear_combination h
  · have h:V.S*m^2*X.a+V.S*V.e*X.b=-(d^2):=congrArg Prod.snd h0
    unfold Cloud.y₀
    linear_combination h
  · have h:V.e*m*X.c+V.e*V.q*X.e=-(d*m):=congrArg Prod.snd h1
    unfold Cloud.y₁
    linear_combination h
  · have h:V.e*m*X.d+V.e*V.q*X.f=-(V.t*m^2):=congrArg Prod.snd h2
    unfold Cloud.y₂
    linear_combination h
  · have h:V.g*X.i+V.a*X.l=-d:=congrArg Prod.snd h3
    unfold Cloud.y₃
    linear_combination h
  · have h:V.g*X.j+V.a*X.m=-(m^2):=congrArg Prod.snd h4
    unfold Cloud.y₄
    linear_combination h
  · have h:V.g*X.k+V.a*X.n=-(2*m*V.q):=congrArg Prod.snd h5
    unfold Cloud.y₅
    linear_combination h
  · have h:V.e*m*X.g+V.e*V.q*X.h=v:=congrArg Prod.snd h6
    unfold Cloud.v₁
    linear_combination h
  · have h:V.g*X.o+V.a*X.p=v:=congrArg Prod.snd h7
    unfold Cloud.v₂
    linear_combination h
  · change m-V.z*(m/V.z)=0
    field_simp <;> ring
  · change V.z*(1/V.z)=1
    field_simp
end Sparse
end
section
namespace Sparse
variable {K : Type} [Add K] [Mul K] [Sub K] [Div K] [Neg K]
  [∀ n : ℕ, OfNat K n] [Pow K ℕ]
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 6200 in
def extra(U:Cloud K)(X:Basis K)(c l a b d v w j f:K):Fuel K:=
 ⟨a/U.S,v,w,j,a/U.b₂,b-l*v,
  (d-c*v-2*U.t*l*w-U.e*(X.c*v+X.d*w+X.g*j)-2*U.q*f)/(2*l),f,
  1-j,0,0,1⟩
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 6200 in
def minor(U:Cloud K)(l a b d f:K):Fuel K:=
 ⟨0,0,0,1,a/U.b₂,b,(d-2*U.q*f)/(2*l),f,1,0,0,1⟩
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 6200 in
def alone(U:Cloud K)(a b d k t j:K):Fuel K:=
 ⟨0,0,0,1,a/U.b₂,b,k,(d-t)/(2*U.q),1-j,a/U.b₃,t,j⟩
namespace Cloud
variable {U : Cloud ℝ} {X : Basis ℝ} {c l : ℝ}
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 6200 in
lemma Right.bp (h:U.Right):0 < U.b₂:=by
 have e:=h.he
 exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) h.hs) h.hp
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 6200 in
lemma winner (h:U.Contact X c l 0) (Y:Fuel ℝ) (T:Weight ℝ) (r:ℝ)
    (hp:r=1 ∨ Y.p=0) (hz:U.b₃=0 ∨ Y.z=0):
    U.Rates (T.up Y r) (X.up r) (r^2*c) (r*l) 0 0 0:=by
  have a:Y.p*U.v₁ (X.up r) (r*l)=0:=by
    rcases hp with h1|h1
    · rw [h1,one_mul]
      exact mul_eq_zero_of_right _ h.va
    · rw [h1,zero_mul]
  have b:U.v₂ (X.up r)=0:=h.vb
  have t:U.b₃*(r^2*Y.z)=0:=by
    rcases hz with hz|hz <;> simp [hz]
  constructor <;> simp only [Weight.up,mul_assoc U.S Y.p,a,b,t,zero_mul,mul_zero,zero_add,add_zero]
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 6200 in
lemma high (h:U.Contact X c l 1) (T:Weight ℝ) (p:U.Right)
  (hl:0 < l) (a b d v w j f:ℝ):
  U.Rates (T.up (extra U X c l a b d v w j f) 1) (X.up 1) c l a (a*b) (a*d):=by
 have q:U.b₂ ≠ 0:=p.bp.ne'
 have s:=p.hs
 have t: (X.up 1)=X:=by cases X;simp [Basis.up]
 constructor <;> simp only [t,Weight.up,extra,h.va,h.vb,one_pow,one_mul,mul_one,mul_zero,
  zero_mul,add_zero] <;> field_simp <;> ring
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 6200 in
lemma low (h:U.Contact X c l 1) (T:Weight ℝ) (p:U.Right)
  (hl:0 < l) (a b d f:ℝ):
  U.Rates (T.up (minor U l a b d f) 1) (X.up 1) c l a (a*b) (a*d):=by
 have q:U.b₂ ≠ 0:=p.bp.ne'
 have hb:U.v₂ (X.up 1)=1:=h.vb
 constructor <;> simp only [Weight.up,minor,hb,one_pow,one_mul,mul_one,mul_zero,
  zero_mul,add_zero,zero_add] <;> field_simp <;> ring
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 6200 in
lemma far (h:U.Contact X 0 0 1) (hz:U.v₃ X=1) (T:Weight ℝ) (p:U.Right)
  (hu:0 < U.b₃) (a b d k t j r:ℝ):
  U.Rates (T.up (alone U a b d k t j) r) (X.up r) 0 0 (r^2*a) (r^2*a*b) (r^2*a*d):=by
 have q:U.b₂ ≠ 0:=p.bp.ne'
 have hn:U.q ≠ 0:= (mul_pos (sub_pos.mpr (lt_of_le_of_lt p.he (by norm_num))) p.hz).ne'
 have hb:U.v₂ (X.up r)=1:=h.vb
 have vv:U.v₃ (X.up r)=1:=hz
 constructor <;> simp only [Weight.up,alone,hb,vv,one_pow,one_mul,mul_one,mul_zero,
  zero_mul,add_zero,zero_add] <;> field_simp <;> ring
end Cloud
end Sparse
end
section
namespace Sparse
open Part06.MarkTrace
set_option maxRecDepth 6400 in
set_option maxHeartbeats 2600000 in
structure Moments(A:Type)where
 p:A
 q:A
 r:A
 s:A
 b:A
 d:A
 g:A
variable {A : Type} [Add A] [Mul A] [Sub A] [Div A] [Neg A]
  [∀ n : ℕ, OfNat A n] [Pow A ℕ]
set_option maxRecDepth 6400 in
set_option maxHeartbeats 2600000 in
def components (x d z r:A):Moments A:=
 let fm:=@HMul.hMul A A A inferInstance
 let fs:=@HSub.hSub A A A inferInstance
 let fn:=@Neg.neg A inferInstance
 let fd:=@HDiv.hDiv A A A inferInstance
 let fc:=fun i:ℕ=> (OfNat.ofNat i:A)
 let t:=fs (fc 1) (fm (fm (fc 2) r) d)
 let P:=fd (fm (fm (fc 4) d) (fs (fc 1) (fm r d))) (fs (fc 1) x)
 let Q:=fd (fm (fm (fm P (fc 4)) (fs d z)) (fs (fs (fc 1) x) (fm r d))) (fm (fs (fc 1) (fm (fc 2) x)) (fs (fc 1) (fm (fc 3) x)))
 let R:=fd (fm (fm (fm Q (fc 4)) (fs d (fm (fc 2) z))) (fs (fs (fc 1) (fm (fc 2) x)) (fm r d))) (fm (fs (fc 1) (fm (fc 4) x)) (fs (fc 1) (fm (fc 5) x)))
 let S:=fd (fm (fm (fm R (fc 4)) (fs d (fm (fc 3) z))) (fs (fs (fc 1) (fm (fc 3) x)) (fm r d))) (fm (fs (fc 1) (fm (fc 6) x)) (fs (fc 1) (fm (fc 7) x)))
 ⟨P,Q,R,S,fd (fm (fn t) P) (fs (fc 1) (fm (fc 2) x)),fd (fm (fn t) Q) (fs (fc 1) (fm (fc 4) x)),fd (fm (fn t) R) (fs (fc 1) (fm (fc 6) x))⟩
set_option maxRecDepth 6400 in
set_option maxHeartbeats 2600000 in
def Moments.row (T:Moments A) (r cap:A):ℕ → A:=
 let fa:=@HAdd.hAdd A A A inferInstance
 let fm:=@HMul.hMul A A A inferInstance
 let fs:=@HSub.hSub A A A inferInstance
 let fn:=@Neg.neg A inferInstance
 let fc:=fun i:ℕ=> (OfNat.ofNat i:A)
 let P:=T.p
 let Q:=T.q
 let R:=T.r
 let S:=T.s
 fun j=> match j with
  | 0=> fs cap (fm r r)
  | 1=> fm (fs (fm (fc 2) cap) (fm (fm (fc 6) r) r)) P
  | 2=> fm (fs (fm (fc 4) cap) (fm (fm (fc 12) r) r)) Q
  | 3=> fs (fm (fm (fm (fc 4) cap) P) Q) (fm (fm (fm (fc 12) r) r) R)
  | 4=> fs (fm (fm (fm (fc 4) cap) Q) Q) (fm (fm (fm (fc 12) r) r) S)
  | 5=> fm (fc 96) T.d
  | 6=> fm (fm (fc 192) r) T.g
  | 7=> fm (fm (fn (fc 24)) r) (fs (fm (fc 4) Q) (fm (fm (fc 6) r) R))
  | 8=> fm (fm (fn (fc 48)) r) (fs (fm (fc 4) R) (fm (fm (fc 6) r) S))
  | 9=> fm (fm (fn (fc 24)) r) Q
  | 10=> fm (fm (fn (fc 32)) r) R
  | 11=> fm (fm (fc 192) r) T.g
  | 12=> fm (fm (fm (fn (fc 48)) r) r) R
  | 13=> fm (fm (fm (fn (fc 48)) r) r) S
  | 14=> fm (fm (fc 48) r) T.d
  | 15=> fm (fm (fn (fc 384)) r) (fs R (fm r S))
  | 16=> fs (fm (fm cap P) P) (fm (fm (fm (fc 3) r) r) Q)
  | 17=> fm (fc 8) T.b
  | 18=> fm (fn (fc 64)) (fs Q (fm r R))
  | 19=> fm (fn (fc 32)) (fs (fm (fm (fc 12) r) T.g) (fm (fc 8) T.d))
  | 20=> fm (fm (fn (fc 96)) r) (fs Q (fm r R))
  | 21=> fm r (fa (fm (fn (fc 4)) P) (fm (fm (fc 6) r) Q))
  | 22=> fm (fn (fc 8)) (fa (fs (fm (fc 16) Q) (fm (fm (fc 48) r) R)) (fm (fm (fm (fc 36) r) r) S))
  | _=> fc 0
set_option maxRecDepth 6400 in
set_option maxHeartbeats 2600000 in
structure Accurate(n k:ℕ)(r:ℝ)(T:Moments ℝ):Prop where
 h0:pSafe n k 0=1
 h1:pSafe n k 1=r*T.p
 h2:pSafe n k 2=r^2*T.q
 h3:pSafe n k 3=r^3*T.r
 h4:pSafe n k 4=r^4*T.s
 t1:tSafe n k 1=r*T.b
 t2:tSafe n k 2=r^2*T.d
 t3:tSafe n k 3=r^3*T.g
variable {n k : ℕ} {x d z r : ℝ} {T : Moments ℝ}
set_option maxRecDepth 6400 in
set_option maxHeartbeats 2600000 in
theorem Accurate.raw (h:Accurate n k r T)(hr:0< r)(L:ℝ)(G:Row):
  sum23 (stretch r (T.row r L)) G=safeGap n k (L/r^2) G:=by
 simp only[sum23,stretch,Moments.row,safeGap,denominator,numerator,
  h.h0,h.h1,h.h2,h.h3,h.h4,h.t1,h.t2,h.t3]
 field_simp
 ring
set_option maxRecDepth 6400 in
set_option maxHeartbeats 2600000 in
theorem right (hn:8≤ n)(hk:3≤ k)(hu:k+3≤ n)
  (hx:1/(n:ℝ)=x)(hd:(k:ℝ)/n=r*d)(hz:x=r*z):
  Accurate n k r (components x d z r):=by
 let C:=components x d z r
 have h0:=safe_zero hk hu
 have h1:pSafe n k 1=r*C.p:=by
  rw[safe_step hk hu hn (show 0≤3 by decide),hx,hd,h0]
  change _=r*(4*d*(1-r*d)/(1-x))
  rw[hz]
  try push_cast
  ring
 have h2:pSafe n k 2=r^2*C.q:=by
  rw[safe_step hk hu hn (show 1≤3 by decide),hx,hd,h1]
  change _=r^2*(C.p*4*(d-z)*(1-x-r*d)/((1-2*x)*(1-3*x)))
  rw[hz]
  try push_cast
  ring
 have h3:pSafe n k 3=r^3*C.r:=by
  rw[safe_step hk hu hn (show 2≤3 by decide),hx,hd,h2]
  change _=r^3*(C.q*4*(d-2*z)*(1-2*x-r*d)/((1-4*x)*(1-5*x)))
  rw[hz]
  try push_cast
  ring
 have h4:pSafe n k 4=r^4*C.s:=by
  rw[safe_step hk hu hn (show 3≤3 by decide),hx,hd,h3]
  change _=r^4*(C.r*4*(d-3*z)*(1-3*x-r*d)/((1-6*x)*(1-7*x)))
  rw[hz]
  try push_cast
  ring
 have t1:tSafe n k 1=r*C.b:=by
  rw[safe_t hk hu hn (show 1≤3 by decide),hx,hd,h1]
  change _=r*(-(1-2*r*d)*C.p/(1-2*x))
  try push_cast
  ring
 have t2:tSafe n k 2=r^2*C.d:=by
  rw[safe_t hk hu hn (show 2≤3 by decide),hx,hd,h2]
  change _=r^2*(-(1-2*r*d)*C.q/(1-4*x))
  try push_cast
  ring
 have t3:tSafe n k 3=r^3*C.g:=by
  rw[safe_t hk hu hn (show 3≤3 by decide),hx,hd,h3]
  change _=r^3*(-(1-2*r*d)*C.r/(1-6*x))
  try push_cast
  ring
 exact⟨h0,h1,h2,h3,h4,t1,t2,t3⟩
end Sparse
end
section
namespace Sparse
open Finset Part06 Part06.MarkTrace Part06.MarkTrace.Plain Part06.SliceGap Part06.SliceGap.Chambers
set_option maxHeartbeats 1600000 in
structure Window(n k:ℕ)(p h:ℝ):Prop where
 hn:8≤ n
 hk:3≤ k
 kn:k+3≤ n
 hh:0< h
 hp:0< p
 neq:n*h=1+2*h
 keq:k*h=p+2*h
set_option maxHeartbeats 1600000 in
def scale(p h:ℝ):=(1+2*h)*(1+h)/((p+h)*(p+2*h))
set_option maxHeartbeats 1600000 in
def count(p h:ℝ)(f:ℝ→ℝ):=
 (1-p)*(1-(p+h))*(1-(p+2*h))/((p+h)*(p+2*h))*f 0+
  3*(1-p)*(1-(p+h))/(p+h)*f 1+3*(1-p)*f 2+p*f 3
set_option maxHeartbeats 1600000 in
def av {n:ℕ}(A:Finset (Fin n))(k:ℕ)(f:ℝ→ℝ):=
 avg (Fin n) k (fun W=> f (W∩A).card)
variable {n k : ℕ} {p h : ℝ}
set_option maxHeartbeats 1600000 in
theorem Window.scale_pos(w:Window n k p h):0< scale p h:=by
 have e:=w.hp
 have a:=w.hh
 unfold scale
 positivity
set_option maxHeartbeats 1600000 in
private lemma ratio (j:ℕ)(hj:j≤2)(hk:3≤ k)(hn:8≤ n):
  (k.choose (j+1):ℝ)/n.choose (j+1)=
  (k.choose j:ℝ)/n.choose j*(((k:ℝ)-j)/((n:ℝ)-j)):=by
 have q:(n.choose j:ℝ)≠0:=by exact_mod_cast(Nat.choose_pos (by omega:j≤ n)).ne'
 have v:(n.choose (j+1):ℝ)≠0:=by exact_mod_cast(Nat.choose_pos (by omega:j+1≤ n)).ne'
 have e:(j:ℝ)< n:=by exact_mod_cast(by omega:j< n)
 have a:=triple j n
 have b:=triple j k
 unfold basis at a b
 rw[div_mul_div_comm]
 apply(div_eq_div_iff v (mul_ne_zero q (sub_ne_zero.mpr e.ne'))).mpr
 linear_combination(k.choose (j+1):ℝ)*a-(n.choose (j+1):ℝ)*b
namespace Window
variable (w : Window n k p h)
include w
set_option maxHeartbeats 1600000 in
lemma choose1:
  scale p h*((k.choose 1:ℝ)/n.choose 1)=(1+h)/(p+h):=by
 have q:(n:ℝ)≠0:=by exact_mod_cast(show n≠0 from by have:=w.hn;omega)
 have r:=w.hp
 have z:=w.hh
 simp only[Nat.choose_one_right]
 have e:(k:ℝ)/n=(p+2*h)/(1+2*h):=
  (div_eq_div_iff q (by positivity)).mpr (by rw[←w.neq,←w.keq];ring)
 rw[e,scale]
 field_simp
set_option maxHeartbeats 1600000 in
lemma choose2:scale p h*((k.choose 2:ℝ)/n.choose 2)=1:=by
 have r:=w.hp
 have z:=w.hh
 have u: (1:ℝ)< n:=by exact_mod_cast (show 1< n from by have:=w.hn;omega)
 have e: ((k:ℝ)-1)/((n:ℝ)-1)=(p+h)/(1+h):=
  (div_eq_div_iff (sub_ne_zero.mpr u.ne') (by positivity)).mpr (by
   rw [show 1+h=((n:ℝ)-1)*h by linarith only [w.neq],
     show p+h=((k:ℝ)-1)*h by linarith only [w.keq]];ring)
 rw [ratio 1 (by decide) w.hk w.hn,← mul_assoc,w.choose1,Nat.cast_one,e]
 field_simp
set_option maxHeartbeats 1600000 in
lemma choose3:scale p h*((k.choose 3:ℝ)/n.choose 3)=p:=by
 have u: (2:ℝ)< n:=by exact_mod_cast(show 2< n from by have:=w.hn;omega)
 rw[ratio 2 (by decide) w.hk w.hn,← mul_assoc,w.choose2,Nat.cast_ofNat,one_mul]
 apply(div_eq_iff (sub_ne_zero.mpr u.ne')).mpr
 rw[show p=((k:ℝ)-2)*h by linarith only[w.keq],mul_assoc,
   show h*((n:ℝ)-2)=1 by linarith only[w.neq],mul_one]
set_option maxHeartbeats 1600000 in
lemma expanded (A:Finset (Fin n))(ha:A.card≤3)(f:ℝ→ℝ):
  scale p h*av A k f=
  scale p h*f 0+(1+h)/(p+h)*(A.card.choose 1)*(f 1-f 0)+
  A.card.choose 2*(f 2-2*f 1+f 0)+p*(A.card.choose 3)*(f 3-3*f 2+3*f 1-f 0):=by
 let Y:Finset (Finset (Fin n)):=univ.powersetCard k
 have hv (W:Finset (Fin n))(_:W∈Y):
   f (W∩A).card=f 0*basis 0 (W∩A).card+
    (f 1-f 0)*basis 1 (W∩A).card+
    (f 2-2*f 1+f 0)*basis 2 (W∩A).card+
    (f 3-3*f 2+3*f 1-f 0)*basis 3 (W∩A).card:=by
  have hi:=(card_le_card (inter_subset_right:W∩A⊆A)).trans ha
  interval_cases h:(W∩A).card<;> norm_num[basis,Nat.choose]<;> ring
 have eq:av A k f=(∑W∈Y,f (W∩A).card)/(n.choose k:ℝ):=by
  change(∑W∈Y,f (W∩A).card)/(Y.card:ℝ)=_
  rw[show Y.card=n.choose k by simp[Y]]
 rw[eq,sum_congr rfl hv]
 have hc (j:ℕ):(∑W∈Y,basis j (W∩A).card)/(n.choose k:ℝ)=
   (A.card.choose j:ℝ)*((k.choose j:ℝ)/n.choose j):=by
  rw[←mul_div_assoc]
  exact average_basis A k j (by have:=w.kn;omega)
 simp only[sum_add_distrib,←mul_sum,add_div,mul_div_assoc,hc,Nat.choose_zero_right,
  Nat.cast_one,div_one,mul_one]
 linear_combination(A.card.choose 1:ℝ)*(f 1-f 0)*w.choose1+
  (A.card.choose 2:ℝ)*(f 2-2*f 1+f 0)*w.choose2+
  (A.card.choose 3:ℝ)*(f 3-3*f 2+3*f 1-f 0)*w.choose3
set_option maxHeartbeats 1600000 in
lemma triangle (A:Finset (Fin n))(ha:A.card=3)(f:ℝ→ℝ):
  scale p h*av A k f=count p h f:=by
 have q:=w.hp
 have u:=w.hh
 rw[w.expanded A ha.le,ha,count,scale]
 norm_num[Nat.choose]
 field_simp
 ring
set_option maxHeartbeats 1600000 in
lemma edge (A:Finset (Fin n))(ha:A.card=2)(f:ℝ→ℝ):
  scale p h*av A k f=scale p h*f 0+2*(1+h)/(p+h)*(f 1-f 0)+f 2-2*f 1+f 0:=by
 rw[w.expanded A (by omega),ha]
 norm_num[Nat.choose]
 ring
end Window
end Sparse
end
section
namespace Sparse
open Finset Part06 Part06.MarkTrace Part06.SliceGap Part06.MarkTrace.ProfileEval
variable {n k s : ℕ}
namespace Cloud
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 4500 in
private lemma hom (h b z c l y:ℝ) (i:ℕ) (hi:i<23):
  model h b z (c*y) (l*y) y i=y^4 * model h b z c l 1 i:=by
 interval_cases i <;> delta model <;> try dsimp only
 all_goals grind only
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 4500 in
private lemma scaleGap (L y:ℝ){G H:Row}(hh:∀i<23,G i=y^4*H i):
  safeGap n k L G=y^4*safeGap n k L H:=by
 unfold safeGap denominator numerator
 rw[hh 0 (by decide),hh 1 (by decide),hh 2 (by decide),hh 3 (by decide),hh 4 (by decide),hh 5 (by decide),hh 6 (by decide),hh 7 (by decide),hh 8 (by decide),hh 9 (by decide),hh 10 (by decide),hh 11 (by decide),hh 12 (by decide),hh 13 (by decide),hh 14 (by decide),hh 15 (by decide),hh 16 (by decide),hh 17 (by decide),hh 18 (by decide),hh 19 (by decide),hh 20 (by decide),hh 21 (by decide),hh 22 (by decide)]
 ring
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 4500 in
def trial(P:Cloud ℝ)(k s c l j:ℝ):=
 let u:=2*(j-k*s*P.x)
 c+u*(l+u-2*(1-2*k*P.x)*P.z)+4*P.S*P.b*k*(k*P.x-1)
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 4500 in
theorem profile {p h x c l:ℝ}(w:Window n k p h)(hx: (n:ℝ)*x=1)
    (P:Cloud ℝ)(he:P=atSize x s)(hp:P.Right)
    (hc:0< c)(hl:0< l)(A:Finset (Fin n))(ha:A.card=s)(L:ℝ):
    safeGap n k L (P.face c l)=
      L*(av A k (fun j=> (P.trial k s c l j)^2))^2-av A k (fun j=> (P.trial k s c l j)^4):=by
  have h1:P.x<1:=by linarith[hp.he]
  have h2:0<1-2*P.x:=by linarith[hp.he]
  have hs:=hp.hs
  have hr:=Real.sqrt_pos.mpr hs
  have E:0< ProfileEval.E P.x P.b (P.z/Real.sqrt P.S):=by
    rw[(P.eval hp).he]
    exact div_pos hp.hp hs
  have ex:P.x=x:=by rw[he];rfl
  have bw:P.S=s*(1-s*P.x):=by rw[he];rfl
  have zw:P.z=(1-2*s*P.x)/(1-2*P.x):=by rw[he];rfl
  let B:Base:= ⟨P.x,P.b,P.z/Real.sqrt P.S,c/P.S,l/Real.sqrt P.S,
    hp.hx,hp.hb P,h1,div_pos hc hs,div_pos hl hr,E⟩
  let U:Candidate B n s:=
    ⟨1/Real.sqrt P.S,one_div_pos.mpr hr,by change _*P.x=1;rw[ex,hx],
      by rw[← ha];simpa using card_le_univ A,
      by change s*(1-s*P.x)*(1/Real.sqrt P.S)^2=1
         rw[← bw,div_pow,Real.sq_sqrt hs.le]
         field_simp,
      by change(1-2*P.x)*(P.z/Real.sqrt P.S)=(1-2*s*P.x)*(1/Real.sqrt P.S)
         rw[zw];field_simp⟩
  let F:= (U.population A ha).field
  have graph (i:ℕ)(hi:i<23):P.face c l i=P.S^4*F.graph i:=by
    unfold F
    rw[ProfileEval.Cloud.graph _ _ hi,← hom _ _ _ _ _ _ _ hi]
    dsimp only[B,face]
    rw[div_mul_cancel₀ _ hs.ne']
    have q:l/Real.sqrt P.S*P.S=l*Real.sqrt P.S:=by
      field_simp
      rw[Real.sq_sqrt hs.le]
    rw[q]
  have val (j:ℝ):P.trial k s c l j=P.S*U.trial k j:=by
    dsimp only[trial,U,B,Candidate.trial,ProfileEval.Cloud.value]
    field_simp
    try rw[Real.sq_sqrt hs.le]
    ring
  have moment (d:ℕ):av A k (fun j=> (P.trial k s c l j)^d)=
      P.S^d*avg (Fin n) k (fun W=> (SliceMoments.score 0 F.c F.u F.B W)^d):=by
    change _=P.S^d•avg (Fin n) k (fun W=> (SliceMoments.score 0 F.c F.u F.B W)^d)
    rw[← map_smul]
    apply same_avg
    intro W hw
    change(P.trial k s c l (W∩A).card)^d=P.S^d*(SliceMoments.score 0 B.c
      (U.population A ha).field.u (U.population A ha).field.B W)^d
    rw[U.value_at A ha W,hw,val,mul_pow]
  rw[scaleGap L P.S graph,safe_raw w.hk w.hn,moment 2,moment 4]
  unfold Part06.SliceGap.quartic Part06.SliceGap.energy
  ring
end Cloud
end Sparse
end
section
namespace Sparse
open Part06 Part06.MarkTrace ProfileEval Part06.SliceGap Part06.SliceGap.Chambers
set_option maxHeartbeats 2500000 in
def y(p h B C j:ℝ):=j*(j-1)/2+(p+h)*B*j+(p+h)*(p+2*h)*C
set_option maxHeartbeats 2500000 in
def c₀(p h B C s:ℝ):=8/scale p h*(s*(s-1)/2+s*B*(1+h)+C*(1+2*h)*(1+h))
set_option maxHeartbeats 2500000 in
def l₀(p h B s:ℝ):=4*(p+h)*(s-1+B)
variable {n k : ℕ} {p h x : ℝ}
namespace Window
variable (w : Window n k p h)
include w
set_option maxHeartbeats 2500000 in
lemma xval (hx:(n:ℝ)*x=1):x=h/(1+2*h):=by
 have h':=w.hh
 apply(eq_div_iff (by positivity:1+2*h≠0)).mpr
 linear_combination h*hx-x*w.neq
set_option maxHeartbeats 2500000 in
lemma kval:(k:ℝ)=(p+2*h)/h:=(eq_div_iff w.hh.ne').mpr w.keq
set_option maxHeartbeats 2500000 in
lemma trial (hx: (n:ℝ)*x=1) (s B C j:ℝ):
  (Cloud.atSize x s).trial k s (c₀ p h B C s) (l₀ p h B s) j=8*y p h B C j:=by
 have p₁:=w.hp
 have p₂:=w.hh
 have hx':=w.xval hx
 have u:x ≤ 1/8:=by
  have v: (8:ℝ) ≤ n:=by exact_mod_cast w.hn
  have h:0 < x:=by rw [hx'];positivity
  nlinarith
 have e₁:0 < 1-x:=by linarith
 have e₂:0 < 1-2*x:=by linarith
 have q: (Cloud.atSize x s).z=1-2*(s-1)*h:=by
  apply (div_eq_iff e₂.ne').mpr
  change 1-2*s*x=_
  rw [hx']
  field_simp
  ring
 have c: (Cloud.atSize x s).b * (k:ℝ)=(p+2*h)/(1+h):=by
  change x/(1-x)*(k:ℝ)=_
  rw [w.kval]
  field_simp
  linear_combination (eq_div_iff (by positivity:1+2*h≠0)).mp hx'
 have l: (k:ℝ)*s*x=s*((p+2*h)/(1+2*h)):=by
  rw [hx',w.kval]
  field_simp
 have d: (k:ℝ)*x=(p+2*h)/(1+2*h):=by rw [hx',w.kval];field_simp
 have a:2*(k:ℝ)*x=2*((p+2*h)/(1+2*h)):=by rw [mul_assoc,d]
 dsimp only [Cloud.trial]
 rw [q,show (Cloud.atSize x s).x=x from rfl,mul_assoc _ (Cloud.atSize x s).b,c,l,d,a]
 dsimp only [Cloud.atSize,c₀,l₀,y,scale]
 rw [hx']
 field_simp
 ring
end Window
end Sparse
end
section
namespace Sparse
open Filter Topology Finset Part06 Part06.MarkTrace Part06.SliceGap Part06.SliceGap.Chambers
variable {n k : ℕ}
set_option maxHeartbeats 2400000 in
def m (A:Finset (Fin n))(k:ℕ)(y:ℝ→ℝ)(d:ℕ):=av A k (fun j=>(y j)^d)
set_option maxHeartbeats 2400000 in
def mix (A:Finset (Fin n))(k:ℕ)(y f:ℝ→ℝ)(d:ℕ):=
  av A k (fun j=>(y j)^d*f j)
set_option maxHeartbeats 2400000 in
structure Stat (A:Finset (Fin n))(k:ℕ)(y:ℝ→ℝ)(L:ℝ):Prop where
 positive:0< m A k y 2
 tie:L*(m A k y 2)^2=m A k y 4
 slope:∀a b:ℝ,L*m A k y 2*mix A k y (fun j=> a+b*j) 1=
  mix A k y (fun j=> a+b*j) 3
variable {A : Finset (Fin n)} {p h B C L : ℝ}
set_option maxHeartbeats 2400000 in
lemma Stat.witness (s:Stat A k (y p h B C) L) (e:0 < y p h B C k)
  (t:0 < y p h B C A.card):Witness n k L:=by
 have eq (j:ℝ):y p h B C j=raw ((p+h)*(p+2*h)*C) ((p+h)*B) (1/2) j:=by
  unfold y raw
  ring
 refine ⟨A,(p+h)*(p+2*h)*C,(p+h)*B,1/2,?_,?_,?_,?_⟩
 · rw [← eq];exact e
 · rw [← eq];exact t
 · simpa only [m,av,energy,testShape,eq] using s.positive
 · simpa only [m,av,energy,quartic,testShape,eq] using s.tie.le
set_option maxHeartbeats 2400000 in
private lemma shift (a f:ℝ → ℝ) (d:ℕ):
    First (fun t=> m A k (fun j=> 8*a j+t*f j) d)
      (8^d*m A k a d) ((d:ℝ)*8^(d-1)*mix A k a f (d-1)):=by
  let E:=avg (Fin n) k
  constructor
  · simp only [m,av,zero_mul,add_zero,mul_pow]
    exact E.map_smul ((8:ℝ)^d) (fun W=> (a (W ∩ A).card)^d)
  · have ht:HasDerivAt (fun t=> m A k (fun j=> 8*a j+t*f j) d)
        (av A k (fun j=> (d:ℝ)*(8*a j)^(d-1)*f j)) 0:=by
      change HasDerivAt (fun t=> (∑ W ∈ samples (Fin n) k, (8*a (W∩A).card+t*f (W∩A).card)^d)/
          ((samples (Fin n) k).card:ℝ))
        ((∑ W ∈ samples (Fin n) k, (d:ℝ)*(8*a (W∩A).card)^(d-1)*f (W∩A).card)/
          ((samples (Fin n) k).card:ℝ)) 0
      apply HasDerivAt.div_const
      apply HasDerivAt.fun_sum
      intro i hi
      apply ((First.affine (8*a (i∩A).card) (f (i∩A).card)).2.pow d).congr_deriv
      simp
    apply ht.congr_deriv
    unfold mix av
    rw [← smul_eq_mul,← map_smul]
    apply congrArg
    funext W
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow]
    ring
set_option maxHeartbeats 2400000 in
lemma Stat.shifted {a:ℝ → ℝ} (s:Stat A k a L) (u v:ℝ):
    let Y:=fun (t j:ℝ)=> 8*a j+t*(u+v*j)
    First (fun t=> L*(m A k (Y t) 2)^2-m A k (Y t) 4) 0 0:=by
  let f (j:ℝ):=u+v*j
  dsimp only
  apply (((shift (A:=A) (k:=k) a f 2).sq.sc L).sub (shift a f 4)).fix
  · linear_combination 4096*s.tie
  · norm_num
    linear_combination 2048*s.slope u v
set_option maxHeartbeats 2400000 in
lemma Stat.on_face (st:Stat A k (y p h B C) L) (w:Window n k p h)
  {x:ℝ} (hx: (n:ℝ)*x=1) (P:Cloud ℝ) (he:P=Cloud.atSize x A.card)
  (hp:P.Right) (hc:0 < c₀ p h B C A.card) (hl:0 < l₀ p h B A.card) (u v:ℝ):
  First (fun t=> safeGap n k L (P.face (c₀ p h B C A.card+t*u) (l₀ p h B A.card+t*v))) 0 0:=by
 let c:=c₀ p h B C A.card
 let l:=l₀ p h B A.card
 let a:=u-2*((k:ℝ)*A.card*P.x)*v
 let f (t j:ℝ):=8*y p h B C j+t*(a+2*v*j)
 have eq:∀ᶠ t:ℝ in nhds 0,
   safeGap n k L (P.face (c+t*u) (l+t*v))=
   L*(m A k (f t) 2)^2-m A k (f t) 4:=by
  have v1:∀ᶠ t:ℝ in nhds 0,0< c+t*u:=
   (First.affine c u).2.continuousAt.eventually (Ioi_mem_nhds (by simpa using hc:0< c+(0:ℝ)*u))
  have v2:∀ᶠ t:ℝ in nhds 0,0< l+t*v:=
   (First.affine l v).2.continuousAt.eventually (Ioi_mem_nhds (by simpa using hl:0< l+(0:ℝ)*v))
  filter_upwards [v1,v2] with t ht hq
  have b (j:ℝ):P.trial k A.card (c+t*u) (l+t*v) j=f t j:=by
   have e:P.trial k A.card c l j=8*y p h B C j:=by rw [he];exact w.trial hx _ _ _ _
   unfold f a
   rw [← e]
   unfold Cloud.trial
   ring
  rw [Cloud.profile w hx P he hp ht hq A rfl]
  simp only [m,b]
 have g:First (fun t=> L*(m A k (f t) 2)^2-m A k (f t) 4) 0 0:=st.shifted a (2*v)
 exact ⟨eq.self_of_nhds.trans g.1,g.2.congr_of_eventuallyEq eq⟩
end Sparse
end
section
namespace Sparse
open Finset Part06 Part06.MarkTrace Part06.SliceGap Part06.SliceGap.Chambers
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4500 in
structure Triple(A:Type)where
 a:A
 b:A
 c:A
 d:A
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4500 in
structure System(A:Type)where
 y:Triple A
 w:Triple A
 m:A
 t:A
 K:A
 f:A
 g:A
variable {A : Type} [Add A] [Mul A] [Sub A] [Div A] [Neg A]
  [∀ n : ℕ, OfNat A n] [Pow A ℕ]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4500 in
def system (p h D C:A):System A:=
 let fa:=@HAdd.hAdd A A A inferInstance
 let fm:=@HMul.hMul A A A inferInstance
 let fs:=@HSub.hSub A A A inferInstance
 let fp:=@HPow.hPow A ℕ A inferInstance
 let fd:=@HDiv.hDiv A A A inferInstance
 let fc:=fun i:ℕ=> (OfNat.ofNat i:A)
 let u:=fa p h
 let v:=fa p (fm (fc 2) h)
 let r:=fm u v
 let a:=fm (fs (fc 1) p) (fs (fc 1) u)
 let b:=fm (fc 3) (fs (fc 1) p)
 let z:= (⟨fm r C,fm D u,fs (fa (fc 1) (fm (fm (fc 2) u) D)) (fm r C),fs (fa (fc 3) (fm (fm (fc 3) u) D)) (fm (fm (fc 2) r) C)⟩:Triple A)
 let w:= (⟨fm (fm a (fs (fc 1) v)) C,fm (fm (fc 3) a) D,fm b z.c,fm p z.d⟩:Triple A)
 let s:=fm z.a w.a
 let t:=fm z.b w.b
 let l:=fm z.c w.c
 let j:=fm z.d w.d
 let m:=fa (fa (fa s t) l) j
 let Q:=fa (fa (fa (fm (fp z.a 2) s) (fm (fp z.b 2) t)) (fm (fp z.c 2) l)) (fm (fp z.d 2) j)
 let k:=fd Q m
 let f₀:=fm (fs (fp z.a 2) k) w.a
 let f₁:=fm (fs (fp z.b 2) k) w.b
 let f₂:=fm (fs (fp z.c 2) k) w.c
 let f₃:=fm (fs (fp z.d 2) k) w.d
 ⟨z,w,m,Q,k,fa (fa f₁ (fm (fc 2) f₂)) (fm (fc 3) f₃),fs (fs f₀ f₂) (fm (fc 2) f₃)⟩
variable {n k : ℕ} {p h D C : ℝ} {U : Finset (Fin n)}
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4500 in
def B(p h D C:ℝ):=D-(p+2*h)*C
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4500 in
def z (p h D C:ℝ):=y p h (B p h D C) C
namespace Window
variable (w : Window n k p h)
include w
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4500 in
lemma edgeStats (he:U.card=2):
    Stat U k (y p h 0 0) (scale p h):=by
  have h₀:=w.scale_pos
  have eq (j:ℕ) (hj:0< j):scale p h*m U k (y p h 0 0) j=1:=by
    unfold m
    rw [w.edge U he]
    norm_num [y,zero_pow hj.ne']
  have t:=eq 2 (by decide)
  refine ⟨pos_of_mul_pos_right (show 0 < scale p h*m U k (y p h 0 0) 2 by rw [t];norm_num) h₀.le,?_,?_⟩
  · apply mul_left_cancel₀ h₀.ne'
    rw [eq 4 (by decide)]
    linear_combination (scale p h*m U k (y p h 0 0) 2+1)*t
  · intro a b
    rw [t,one_mul]
    apply mul_left_cancel₀ h₀.ne'
    unfold mix
    rw [w.edge U he,w.edge U he]
    norm_num [y]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4500 in
lemma residual {D C:ℝ}(hu:U.card=3)(f:ℝ→ℝ):
  scale p h*av U k (fun j=> z p h D C j*f j)=
  let W:=(system p h D C).w
  W.a*f 0+W.b*f 1+W.c*f 2+W.d*f 3:=by
 have hp:=w.hp
 have hh:=w.hh
 rw[w.triangle U hu]
 dsimp only[count,system,z,y,B]
 field_simp
 ring
omit w in
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4500 in
lemma values(p h D C:ℝ):
  let s:=system p h D C
  z p h D C 0=s.y.a∧ z p h D C 1=s.y.b∧ z p h D C 2=s.y.c∧ z p h D C 3=s.y.d:=by
 dsimp only[system,z,y,B]
 refine⟨?_,?_,?_,?_⟩<;> ring
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4500 in
lemma weighted (hu:U.card=3) (D C:ℝ):
    let s:=system p h D C
    scale p h*m U k (z p h D C) 2=s.m ∧
    scale p h*m U k (z p h D C) 4=s.t ∧
    ∀ a b:ℝ,
      scale p h*mix U k (z p h D C) (fun j=> a+b*j) 3 -
        s.K*(scale p h*mix U k (z p h D C) (fun j=> a+b*j) 1)=
        (a+b)*s.f+a*s.g:=by
  let Y:=z p h D C
  let S:=system p h D C
  obtain ⟨q₀,q₁,q₂,q₃⟩:=values p h D C
  have shift (j:ℕ) (f:ℝ → ℝ):
      scale p h*mix U k Y f (j+1)=
      S.w.a*(S.y.a^j*f 0)+S.w.b*(S.y.b^j*f 1)+S.w.c*(S.y.c^j*f 2)+S.w.d*(S.y.d^j*f 3):=by
    simpa only [mix,Y,S,pow_succ',mul_assoc,q₀,q₁,q₂,q₃] using
      (w.residual (D:=D) (C:=C) hu (fun t=> (z p h D C t)^j*f t))
  have pure (j:ℕ):scale p h*m U k Y (j+1)=
      S.w.a*S.y.a^j+S.w.b*S.y.b^j+S.w.c*S.y.c^j+S.w.d*S.y.d^j:=by
    simpa only [m,mix,mul_one] using shift j (fun _=> 1)
  dsimp only
  refine ⟨?_,?_,?_⟩
  · apply (pure 1).trans
    change _=S.y.a*S.w.a+S.y.b*S.w.b+S.y.c*S.w.c+S.y.d*S.w.d
    ring
  · apply (pure 3).trans
    change _=S.y.a^2*(S.y.a*S.w.a)+S.y.b^2*(S.y.b*S.w.b)+S.y.c^2*(S.y.c*S.w.c)+S.y.d^2*(S.y.d*S.w.d)
    ring
  · intro a b
    change scale p h*mix U k Y (fun j=> a+b*j) 3 - S.K*(scale p h*mix U k Y (fun j=> a+b*j) 1)= (a+b)*S.f+a*S.g
    rw [shift 2,shift 0]
    let K:=S.K
    let T:=S.y
    let M:=S.w
    let F:=fun t u=> (t^2-K)*u
    change _= (a+b)*(F T.b M.b+2*F T.c M.c+3*F T.d M.d)+a*(F T.a M.a-F T.c M.c-2*F T.d M.d)
    unfold F K T M
    ring
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4500 in
lemma triangleStats (hu:U.card=3) (hm:0 < (system p h D C).m)
    (hf: (system p h D C).f=0) (hg: (system p h D C).g=0):
    Stat U k (z p h D C) (scale p h*((system p h D C).K/(system p h D C).m)):=by
  obtain ⟨m₂,m₄,e⟩:=w.weighted hu D C
  have q:=w.scale_pos
  have eq:scale p h*((system p h D C).K/(system p h D C).m)*m U k (z p h D C) 2=
      (system p h D C).K:=by
    rw [mul_right_comm,m₂,mul_div_cancel₀ _ hm.ne']
  refine ⟨pos_of_mul_pos_right (m₂.symm ▸ hm) q.le,?_,?_⟩
  · rw [sq,← mul_assoc,eq]
    apply mul_left_cancel₀ q.ne'
    rw [m₄,mul_left_comm,m₂]
    change (system p h D C).t/(system p h D C).m*(system p h D C).m=_
    exact div_mul_cancel₀ _ hm.ne'
  · intro a b
    rw [eq]
    apply mul_left_cancel₀ q.ne'
    rw [mul_left_comm]
    have t:=e a b
    rw [hf,hg,mul_zero,mul_zero,add_zero] at t
    exact (sub_eq_zero.mp t).symm
end Window
end Sparse
end
section
namespace Sparse
open Part06 MarkTrace MarkTrace.ProfileEval
variable {n k : ℕ}
namespace Cloud
variable (P : Cloud ℝ)
set_option maxHeartbeats 1800000 in
def mass(n k:ℕ)(c l:ℝ):=c^2+pSafe n k 1*P.S*l^2+2*pSafe n k 2*P.S*P.e
set_option maxHeartbeats 1800000 in
lemma energy (h:P.Right) (h0:pSafe n k 0=1) (c l:ℝ):
  denominator (P.face c l) (pSafe n k)= (P.mass n k c l)^2:=by
 have q: (l*Real.sqrt P.S)^2=l^2*P.S:=by rw [mul_pow,Real.sq_sqrt h.hs.le]
 have f: (l*Real.sqrt P.S)^4=(l^2*P.S)^2:=by rw [←q];ring
 simp only [denominator,face,model,mass,h0,q,f,(P.eval h).he]
 have s:=h.hs
 field_simp
 ring
set_option maxHeartbeats 1800000 in
lemma move (h:P.Right) (h0:pSafe n k 0=1) (c l M L R:ℝ) (e:P.mass n k c l=M)
    (hm:M ≠ 0) (r:∀ u v:ℝ,First
      (fun t=> safeGap n k L (P.face (c+t*u) (l+t*v))) 0 0) (u v:ℝ):
    let A:= (R-L)*M^2
    First (fun t=> safeGap n k R (P.face (c+t*u) (l+t*v)))
      A (2*(A*(2*c/M)*u+A*(2*pSafe n k 1*P.S*l/M)*v)):=by
  let f:=fun t:ℝ=> P.face (c+t*u) (l+t*v)
  have q: (fun t=> safeGap n k R (f t))=
      fun t=> safeGap n k L (f t)+(R-L)*(P.mass n k (c+t*u) (l+t*v))^2:=by
    funext t
    unfold safeGap f
    rw [P.energy h h0]
    ring
  have d:First (fun t=> P.mass n k (c+t*u) (l+t*v)) M (2*c*u+pSafe n k 1*P.S*(2*l*v)):=by
    apply (((First.affine c u).sq.add (((First.affine l v).sq).sc (pSafe n k 1*P.S))).add
      (First.const (2*pSafe n k 2*P.S*P.e))).fix e
    ring
  dsimp only
  change First (fun t=> safeGap n k R (f t)) _ _
  rw [q]
  apply ((r u v).add (d.sq.sc (R-L))).fix
  · ring
  · field_simp
    ring
end Cloud
end Sparse
end
section
namespace Sparse
open Part06.MarkTrace ProfileEval
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 5400 in
def pureSum {A:Type} [Add A] [Mul A] [Sub A] [Div A] [Neg A]
  [∀ n:ℕ,OfNat A n] [Pow A ℕ] (P:Cloud A) (G:ℕ → A):=
 let fa:=@HAdd.hAdd A A A inferInstance
 let fm:=@HMul.hMul A A A inferInstance
 let fs:=@HSub.hSub A A A inferInstance
 let fp:=@HPow.hPow A ℕ A inferInstance
 let b:=fm P.e (fa (fm P.x P.S) (fp P.q 2))
 let a:=fm (fm P.S P.e) (fa (fa (fa (fa (fm (fm (G 4) P.S) P.e) (fm (G 8) b)) (fm (G 13) (fa (fa (fp P.g 2) b) P.d))) (fm (G 15) (fs (fm P.g P.a) P.d))) (fm (G 22) (fa (fp P.a 2) P.d)))
 let dc:=fm (fm P.S P.e) (fa (fm (G 10) P.g) (fm (G 18) P.a))
 let dl:=fm (fm (fm P.S P.e) P.q) (fa (fa (fm (G 6) P.e) (fm (G 11) (fs P.g P.i))) (fm (G 19) (fa P.a P.i)))
 (a,dc,dl)
namespace Cloud
variable (P : Cloud ℝ)
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 5400 in
lemma residual(hp:P.Right)(c l:ℝ):
  P.face c l 6=l*P.S*P.e^2*P.q∧
  P.face c l 13=P.S*P.e*(P.g^2+P.e*(P.x*P.S+P.q^2)+P.d)∧
  P.face c l 15=P.S*P.e*(P.g*P.a-P.d)∧
  P.face c l 22=P.S*P.e*(P.a^2+P.d):=by
 have a:=P.eval hp
 have b:=hp.hs
 simp only[face,model,a.he,a.hg,a.hu,a.hi,a.hq,a.hd,div_pow,Real.sq_sqrt b.le]
 refine⟨?_,?_,?_,?_⟩<;> field_simp<;> ring
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 5400 in
private def spill (G:Row)(u v t:ℝ):=
 let c:=t*u
 let l:=t*v*Real.sqrt P.S
 let w:=v*Real.sqrt P.S
 let e:=E P.x P.b (P.z/Real.sqrt P.S)
 let q:=ProfileEval.q P.x (P.z/Real.sqrt P.S)
 let z:=ProfileEval.t P.x (P.z/Real.sqrt P.S)
 G 0*c^2*u^2+G 1*c^2*w^2+G 2*u^2*P.S^2*e+G 3*w^2*P.S^2*e+
  G 5*u*w*P.S^2*e*q+G 7*w^2*P.S^2*e*(P.x+z*q)+G 9*c*w^2*P.S*e+
  G 12*w^2*P.S^2*e^2+G 14*l*w^2*P.S*e*z+
  G 16*l^2*w^2+G 17*u*l^2*w*z+G 20*w^2*P.S^2*e*(P.x+z*q-P.x*e)+
  G 21*l^2*w^2*(P.x+z^2)
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 5400 in
theorem artificial (hp:P.Right) (G:Row) (r u v:ℝ):
  let B:=pureSum P G
  First (fun t=> sum23 (stretch r G) (P.face (t*u) (t*v)))
   (r^2*B.1) (r^2*(B.2.1*u+B.2.2*v)):=by
 let B:=pureSum P G
 have f (t:ℝ):
   sum23 (stretch r G) (P.face (t*u) (t*v))=
   r^2*B.1+t*(r^2*(B.2.1*u+B.2.2*v))+P.spill (stretch r G) u v t*t^2:=by
  obtain ⟨a,b,c,d,e,f⟩:=P.vars hp (t*u) (t*v)
  obtain ⟨g,h,i,j⟩:=P.residual hp (t*u) (t*v)
  unfold sum23
  rw [a,b,c,d,e,f,g,h,i,j]
  simp only [B,spill,pureSum,stretch,face,model]
  ring
 dsimp only
 simp_rw [f]
 have h:Germ (fun t:ℝ=> P.spill (stretch r G) u v t*t^2):=
  sparse_germ_sq (a:=1) zero_lt_one (fun t=> t) (P.spill (stretch r G) u v) (by fun_prop)
   (by unfold spill;fun_prop) rfl (fun t=> by rw [one_mul])
 have he:First (fun t:ℝ=> P.spill (stretch r G) u v t*t^2) 0 0:=h
 simpa only [add_zero] using (First.affine (r^2*B.1) (r^2*(B.2.1*u+B.2.2*v))).add he
end Cloud
end Sparse
end
section
namespace Sparse
open Part06 Part06.MarkTrace SliceGap SliceGap.Chambers
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 6400 in
def Paid (P:Cloud ℝ) (K:Book ℝ) (X:Basis ℝ) (G:Row) (c l:ℝ):=
 P.Kernel X c l ∧ ∃ a b d:ℝ,P.Rates K X c l a b d ∧
  ∀ u v:ℝ,First (fun r=> sum23 G (P.face (c+r*u) (l+r*v))) a (2*(b*u+d*v))
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 6400 in
structure Eligible (X:Basis ℝ)(Y:Fuel ℝ)(x r:ℝ)(G:Row):Prop where
 cond:r=1∨ Y.p=0
 hp:0≤ Y.p
 hq:0≤ Y.q
 hz:0≤ Y.z
 pos:(restore X Y x r G).det Y r (0<·)
variable {N k : ℕ} {x r a b c d L : ℝ} {X : Basis ℝ} {Y : Fuel ℝ} {M : Moments ℝ}
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 6400 in
theorem final (hN:8 ≤ N) (hk:3 ≤ k) (hkn:k+3 ≤ N)
  (hx:1/(N:ℝ)=x) (hr:0 < r) (hz:Accurate N k r M)
  (win:Witness N k (L/r^2))
  (h0:Eligible X Y x r (M.row r L))
  (ha:Paid (Cloud.atSize x 2) ((restore X Y x r (M.row r L)).up Y r) (X.up r)
     (stretch r (M.row r L)) a b)
  (hb:Paid (Cloud.atSize x 3) ((restore X Y x r (M.row r L)).up Y r) (X.up r)
     (stretch r (M.row r L)) c d):
  Conclusion N k ∧ Conclusion N (N-k):=by
 let T:=restore X Y x r (M.row r L)
 have p: (8:ℝ) ≤ N:=by exact_mod_cast hN
 have he:0 < x:=by rw [← hx];positivity
 have ht:x ≤ 1/8:=by rw [← hx];exact one_div_le_one_div_of_le (by norm_num) p
 have fit:=T.fit Y r hr h0.hp h0.hq h0.hz h0.pos
 have mat:= (solved X Y x r (M.row r L)).matching ht hr h0.cond
 obtain ⟨k1,_,_,_,s1,d1⟩:=ha
 obtain ⟨k2,_,_,_,s2,d2⟩:=hb
 have h₁:=Cloud.touch_of_rate _ (Cloud.edge he ht).1 (show x=_ from rfl) k1 s1 d1
 have h₂:=Cloud.touch_of_rate _ (Cloud.tri he ht) (show x=_ from rfl) k2 s2 d2
 refine Guarantee.both (safe_guarantee hk hN ?_) (by omega) (by omega) win
 intro F
 have h:8 ≤ n (Fin N):=by simpa only [n,Fintype.card_fin] using p
 have h':Cone.Positive F.graph (1/x):=by
  rw [← hx,one_div_one_div]
  simpa only [n,Fintype.card_fin] using F.cone_positive h
 rw [← hz.raw hr,← unique_rows he ht mat h₁ h₂ F.graph,← Book.apply _ _ he]
 exact Book.nonneg _ _ _ he h' fit
end Sparse
end
section
namespace Sparse
open Part06 Part06.MarkTrace SliceGap SliceGap.Chambers
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5200 in
def Regular (N k:ℕ) (P:Cloud ℝ) (c l L:ℝ):Prop:=
 Witness N k L ∧ ∀ u v,First (fun t=> safeGap N k L (P.face (c+t*u) (l+t*v))) 0 0
variable {N k : ℕ} {x r d z a b c l L Λ p h : ℝ} {X : Basis ℝ} {Y : Fuel ℝ} {M : Moments ℝ}
    {P : Cloud ℝ}
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5200 in
lemma Regular.win (g:Regular N k P c l (L/r^2))
  (hm:Accurate N k r M) (hr:0 < r)
  (hk:P.Kernel (X.up r) (r^2*a) (r*b)) (hy:P.Contact X a b 0)
  (hB:r=1 ∨ Y.p=0) (hD:P.b₃=0 ∨ Y.z=0)
  (hc:r^2*a=c) (hl:r*b=l) (T:Weight ℝ):
  Paid P (T.up Y r) (X.up r) (stretch r (M.row r L)) (r^2*a) (r*b):=by
 refine ⟨hk,0,0,0,Cloud.winner hy Y T r hB hD,?_⟩
 intro u v
 simp only [hm.raw hr,hc,hl,zero_mul,zero_add,mul_zero]
 exact g.2 u v
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5200 in
def dryMass{K:Type}[Add K][Mul K][Sub K][Div K][Pow K ℕ][∀i:ℕ,OfNat K i]
  (P:Cloud K)(M:Moments K)(c l:K):=c^2+M.p*P.S*l^2+2*M.q*P.S*P.e
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5200 in
lemma Regular.lose (g:Regular N k P c l Λ) (hp:P.Right)
  (hm:Accurate N k 1 M) (hk:P.Kernel (X.up 1) c l)
  (hmass:0 < dryMass P M c l)
  (T:Weight ℝ)
  (e:let m:=dryMass P M c l
     let a:= (L-Λ)*m^2
     P.Rates (T.up Y 1) (X.up 1) c l a (a*(2*c/m)) (a*(2*M.p*P.S*l/m))):
  Paid P (T.up Y 1) (X.up 1) (stretch 1 (M.row 1 L)) c l:=by
 let m:=dryMass P M c l
 have e₁:pSafe N k 1=M.p:=by simpa using hm.h1
 have e₂:pSafe N k 2=M.q:=by simpa using hm.h2
 have h:P.mass N k c l=m:=by rw [Cloud.mass,e₁,e₂];rfl
 refine ⟨hk,_,_,_,e,?_⟩
 intro u v
 simp only [hm.raw zero_lt_one,one_pow,div_one]
 simpa only [e₁] using P.move hp hm.h0 c l m Λ L h hmass.ne' g.2 u v
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5200 in
lemma edgeProfile (w:Window N k p h) (hx: (N:ℝ)*x=1) (hp: (Cloud.atSize x 2).Right):
  Regular N k (Cloud.atSize x 2) (8/scale p h) (4*(p+h)) (scale p h):=by
 obtain ⟨U,_,hu⟩:=Finset.exists_subset_card_eq (s:=(Finset.univ:Finset (Fin N))) (n:=2)
  (by simpa using (show 2≤ N by have:=w.hn;omega))
 have stat:=w.edgeStats hu
 have hc:c₀ p h 0 0 U.card=8/scale p h:=by norm_num [c₀,hu]
 have hl:l₀ p h 0 U.card=4*(p+h):=by norm_num [l₀,hu]
 have hk: (1:ℝ)< k:=by exact_mod_cast (show 1< k by have:=w.hk;omega)
 have e:0 < y p h 0 0 k:=by
  simp only [y,mul_zero,zero_mul,add_zero]
  exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
 have z: (Cloud.atSize x 2)=Cloud.atSize x U.card:=by norm_num [hu]
 have t:=stat.on_face w hx _ z hp (by rw [hc];exact div_pos (by norm_num) w.scale_pos)
  (by rw [hl];exact mul_pos (by norm_num) (add_pos w.hp w.hh))
 rw [hc,hl] at t
 exact ⟨stat.witness e (by norm_num [y,hu]),t⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5200 in
def gain{K:Type}[Add K][Mul K][Sub K][Div K][Neg K]
  [∀n:ℕ,OfNat K n][Pow K ℕ](p h D C:K):=
 (system p h D C).K/(system p h D C).m
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5200 in
def tc(p h D C:ℝ):=8/scale p h*(3+3*B p h D C*(1+h)+C*(1+2*h)*(1+h))
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5200 in
def tl(p h D C:ℝ):=4*(p+h)*(2+B p h D C)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5200 in
structure Root(p h D C:ℝ):Prop where
 m:0<(system p h D C).m
 f:(system p h D C).f=0
 g:(system p h D C).g=0
 k0:0<1+2*h*B p h D C+2*h^2*C
 s0:0<3+3*(p+h)*B p h D C+(p+h)*(p+2*h)*C
 c0:0<3+3*B p h D C*(1+h)+C*(1+2*h)*(1+h)
 l0:0<2+B p h D C
variable {D C : ℝ}
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5200 in
lemma triangleProfile (w:Window N k p h) (hx: (N:ℝ)*x=1) (hp: (Cloud.atSize x 3).Right)
  (q:Root p h D C):
  Regular N k (Cloud.atSize x 3) (tc p h D C) (tl p h D C) (scale p h*gain p h D C):=by
 obtain ⟨U,_,hu⟩:=Finset.exists_subset_card_eq (s:=(Finset.univ:Finset (Fin N))) (n:=3)
  (by simpa using (show 3≤ N by have:=w.hn;omega))
 have stat:Stat U k (y p h (B p h D C) C) (scale p h*gain p h D C):=
  w.triangleStats hu q.m q.f q.g
 have hc:c₀ p h (B p h D C) C U.card=tc p h D C:=by norm_num [c₀,tc,hu]
 have hl:l₀ p h (B p h D C) U.card=tl p h D C:=by norm_num [l₀,tl,hu]
 have hk: (1:ℝ)< k:=by exact_mod_cast (show 1< k by have:=w.hk;omega)
 have e:0 < y p h (B p h D C) C k:=by
  have r:p+h=((k:ℝ)-1)*h:=by linarith [w.keq]
  have t:y p h (B p h D C) C k=
    k*((k:ℝ)-1)/2*(1+2*h*B p h D C+2*h^2*C):=by
   unfold y
   rw [r,← w.keq]
   ring
  rw [t]
  exact mul_pos (div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)) q.k0
 have u:0 < y p h (B p h D C) C U.card:=by
  rw [hu]
  convert q.s0 using 1
  unfold y
  push_cast
  ring
 have z: (Cloud.atSize x 3)=Cloud.atSize x U.card:=by norm_num [hu]
 have t:=stat.on_face w hx _ z hp
  (by rw [hc];exact mul_pos (div_pos (by norm_num) w.scale_pos) q.c0)
  (by rw [hl];exact mul_pos (mul_pos (by norm_num) (add_pos w.hp w.hh)) q.l0)
 rw [hc,hl] at t
 exact ⟨stat.witness e u,t⟩
end Sparse
end
section
namespace Sparse
open Part06 Part06.MarkTrace SliceGap SliceGap.Chambers
section Recipes
variable {K : Type} [Add K] [Mul K] [Sub K] [Div K] [Neg K]
    [∀ n : ℕ, OfNat K n] [Pow K ℕ]
set_option maxHeartbeats 1650000 in
set_option maxRecDepth 4600 in
def solo (U:Cloud K) (G:ℕ → K) (p:K):=
 let A:=pureSum U G
 alone U A.1 (A.2.1/(2*A.1)) (A.2.2/(2*A.1)) (-(31/100)) (-(26/5)*p) (17/20-4*p)
set_option maxHeartbeats 1650000 in
set_option maxRecDepth 4600 in
def supplement (upper:Bool) (U:Cloud K) (X:Basis K) (M:Moments K)
  (h c l s:K):=
 let m:=dryMass U M c l
 let a:=s*m^2
 let b:=2*c/m
 let d:=2*M.p*U.S*l/m
 if upper then
  extra U X c l a b d (9/50-3/10*h) (187/1000-h) (3/80+2/5*h) (79/200+19/50*h)
 else minor U l a b d (3/8)
set_option maxHeartbeats 1650000 in
set_option maxRecDepth 4600 in
structure Frame(A:Type)where
 e:Cloud A
 t:Cloud A
 c:A
 l:A
 d:A
 m:A
 a:A
 b:A
 src:Moments A
 r:A
set_option maxHeartbeats 1650000 in
set_option maxRecDepth 4600 in
def frame (far:Bool) (p h D C t:K):Frame K:=
 let i:=1+2*h
 let x:=h/i
 let e:=Cloud.atSize x 2
 let v:=Cloud.atSize x 3
 if far then
  let w:=i*(1+h)/(1+t)
  ⟨e,v,8/w,4,0,0,w,0,components x ((1+t)/i) (t/i) (p+h),p+h⟩
 else
  let w:=i*(1+h)/((p+h)*(p+2*h))
  let j:=D-(p+2*h)*C
  ⟨e,v,8/w,4*(p+h),8/w*(3+3*j*(1+h)+C*i*(1+h)),4*(p+h)*(2+j),
    w,w*gain p h D C,components x ((p+2*h)/i) x 1,1⟩
namespace Frame
variable (f : Frame K)
set_option maxHeartbeats 1650000 in
set_option maxRecDepth 4600 in
def basis (upper:Bool):=
 plane f.e f.t f.c f.l f.d f.m (if upper then 1 else 0) (if upper then 0 else 1)
set_option maxHeartbeats 1650000 in
set_option maxRecDepth 4600 in
def row (upper:Bool):=f.src.row f.r (if upper then f.b else f.a)
set_option maxHeartbeats 1650000 in
set_option maxRecDepth 4600 in
def spend (upper:Bool)(h:K):=
 if upper then supplement true f.e (f.basis true) f.src h f.c f.l (f.b-f.a)
 else supplement false f.t (f.basis false) f.src h f.d f.m (f.a-f.b)
set_option maxHeartbeats 1650000 in
set_option maxRecDepth 4600 in
def check (upper:Bool)(Y:Fuel K)(pos:K→ Prop):=
 let a:= (m₀ f.e f.t f.l f.m).det
 let b:= (m₁ f.e f.t f.l f.m).det
 pos (a^2)∧ pos (b^2)∧ pos ((m₂ f.e f.t).det^2)∧
 (restore (f.basis upper) Y f.e.x f.r (f.row upper)).det Y f.r pos
end Frame
set_option maxHeartbeats 1650000 in
set_option maxRecDepth 4600 in
def farPos (p h t:K)(pos:K→ Prop):=
 let F:=frame true p h 0 0 t
 let G:=F.row false
 pos (pureSum F.t G).1∧ pos F.t.b₃∧ F.check false (solo F.t G p) pos
set_option maxHeartbeats 1650000 in
set_option maxRecDepth 4600 in
def closePos (u:Bool)(p h D C:K)(pos:K→ Prop):=
 let F:=frame false p h D C 0
 let m:=if u then dryMass F.e F.src F.c F.l else dryMass F.t F.src F.d F.m
 pos m∧ F.check u (F.spend u h) pos
end Recipes
variable {N k : ℕ} {x r c l L Λ p h D C : ℝ} {X : Basis ℝ} {Y : Fuel ℝ}
    {M : Moments ℝ} {P : Cloud ℝ} {u : Bool}
set_option maxHeartbeats 1650000 in
set_option maxRecDepth 4600 in
lemma regularFail (g:Regular N k P c l Λ) (hp:P.Right)
  (hm:Accurate N k 1 M) (hc:P.Contact X c l 1)
  (hy:P.b₃=0 ∨ P.y₆ X l=0)
  (hl:0 < l) (hmass:0 < dryMass P M c l)
  (T:Weight ℝ) (s:ℝ) (hs:s=L-Λ) (h:ℝ) (u:Bool):
  Paid P (T.up (supplement u P X M h c l s) 1) (X.up 1) (stretch 1 (M.row 1 L)) c l:=by
 have hk:P.Kernel (X.up 1) c l:=by simpa only [one_pow,one_mul] using hc.up 1 hy
 refine g.lose hp hm hk hmass T ?_
 rw [hs]
 cases u
 · exact Cloud.low hc T hp hl _ _ _ _
 · exact Cloud.high hc T hp hl _ _ _ _ _ _ _
set_option maxHeartbeats 1650000 in
set_option maxRecDepth 4600 in
lemma regularOne (g:Regular N k P c l L)
  (hm:Accurate N k 1 M) (hc:P.Contact X c l 0)
  (hy:P.b₃=0 ∨ P.y₆ X l=0) (hz:Y.z=0)
  (T:Weight ℝ):
  Paid P (T.up Y 1) (X.up 1) (stretch 1 (M.row 1 L)) c l:=by
 have v:Regular N k P c l (L/1^2):=by simpa
 have b: (1:ℝ)^2*c=c:=by simp
 simpa only [b,one_mul] using v.win hm zero_lt_one (hc.up 1 hy) hc
  (Or.inl rfl) (Or.inr hz) b (one_mul _) T
set_option maxHeartbeats 1650000 in
set_option maxRecDepth 4600 in
lemma supplement_pos (hp:P.Right)(M:Moments ℝ)(c l h:ℝ)(hs:0≤ L-Λ)(u:Bool):
  let Y:=supplement u P X M h c l (L-Λ)
  0≤ Y.p∧0≤ Y.q∧0≤ Y.z:=by
 have ht:=mul_nonneg hs (sq_nonneg (dryMass P M c l))
 cases u
 ·exact⟨le_rfl,div_nonneg ht hp.bp.le,le_rfl⟩
 ·exact⟨div_nonneg ht hp.hs.le,div_nonneg ht hp.bp.le,le_rfl⟩
set_option maxHeartbeats 1650000 in
set_option maxRecDepth 4600 in
lemma Frame.contacts {F:Frame ℝ} (hv:F.t.Right) (hc:F.check u Y (0 < ·)):
  F.e.Contact (F.basis u) F.c F.l (if u then 1 else 0) ∧
  F.t.Contact (F.basis u) F.d F.m (if u then 0 else 1) ∧
  F.t.y₆ (F.basis u) F.m=0 ∧ F.t.v₃ (F.basis u)=1:=by
 exact span (sq_pos_iff.mp hc.1) (sq_pos_iff.mp hc.2.1) (sq_pos_iff.mp hc.2.2.1) hv.hz _ _ _ _
set_option maxHeartbeats 1650000 in
set_option maxRecDepth 4600 in
lemma Window.input (w:Window N k p h):
    let x:=h/(1+2*h)
    (N:ℝ)*x=1 ∧ 1/(N:ℝ)=x ∧ 0< x ∧ x ≤ 1/8 ∧ (k:ℝ)/N=(p+2*h)/(1+2*h):=by
  let x:=h/(1+2*h)
  have e:=w.hh
  have q: (N:ℝ)*x=1:=by unfold x;rw [← mul_div_assoc,w.neq,div_self (by positivity)]
  have he: (8:ℝ) ≤ N:=by exact_mod_cast w.hn
  have hx:1/(N:ℝ)=x:= (div_eq_iff (by linarith: (N:ℝ)≠0)).mpr (by linarith)
  refine ⟨q,hx,?_,?_,?_⟩
  · positivity
  · change x ≤ _
    rw [← hx];exact one_div_le_one_div_of_le (by norm_num) he
  · apply (div_eq_div_iff (by linarith) (by positivity)).mpr
    linear_combination (N:ℝ)*w.keq - (k:ℝ)*w.neq
set_option maxHeartbeats 1650000 in
set_option maxRecDepth 4600 in
def Select(u:Bool)(g:ℝ):Prop:=if u then 1≤ g else g≤1
set_option maxHeartbeats 1650000 in
set_option maxRecDepth 4600 in
lemma near (w:Window N k p h) (q:Root p h D C) (s:Select u (gain p h D C))
    (v:closePos u p h D C (0 < ·)):Conclusion N k ∧ Conclusion N (N-k):=by
  let F:=frame false p h D C 0
  let x:=h/(1+2*h)
  obtain ⟨hz,hx,he,hm,hd⟩:=w.input
  obtain ⟨e,b⟩:=Cloud.edge he hm
  have t:=Cloud.tri he hm
  have recd:Accurate N k 1 F.src:=right w.hn w.hk w.kn hx
    (by rw [one_mul];exact hd) (one_mul x).symm
  have edge:Regular N k F.e F.c F.l F.a:=edgeProfile w hz e
  have tri:Regular N k F.t F.d F.m F.b:=triangleProfile w hz t q
  obtain ⟨ck,ct,yt,_⟩:=Frame.contacts (F:=F) (u:=u) (Y:=F.spend u h) t v.2
  have pos:=w.scale_pos
  cases u
  · have hs:0 ≤ F.a-F.b:=sub_nonneg.mpr (mul_le_of_le_one_right pos.le
        (show gain p h D C ≤ 1 from s))
    have hl:0 < F.m:=mul_pos (mul_pos (by norm_num) (add_pos w.hp w.hh)) q.l0
    obtain ⟨a₁,a₂,a₃⟩:=supplement_pos (X:=F.basis false) t F.src F.d F.m h hs false
    refine final (a:=F.c) (b:=F.l) (c:=F.d) (d:=F.m) (L:=F.a) (Y:=F.spend false h) (X:=F.basis false)
      w.hn w.hk w.kn hx zero_lt_one recd (by simpa using edge.1)
      ⟨Or.inl rfl,a₁,a₂,a₃,v.2.2.2.2⟩ ?_ ?_
    · exact regularOne edge recd ck (Or.inl b) rfl _
    · exact regularFail tri t recd ct (Or.inr yt) hl v.1 _ _ rfl h false
  · have hs:0 ≤ F.b-F.a:=sub_nonneg.mpr (le_mul_of_one_le_right pos.le
        (show 1 ≤ gain p h D C from s))
    have hl:0 < F.l:=mul_pos (by norm_num) (add_pos w.hp w.hh)
    obtain ⟨a₁,a₂,a₃⟩:=supplement_pos (X:=F.basis true) e F.src F.c F.l h hs true
    refine final (a:=F.c) (b:=F.l) (c:=F.d) (d:=F.m) (L:=F.b) (Y:=F.spend true h) (X:=F.basis true)
      w.hn w.hk w.kn hx zero_lt_one recd (by simpa using tri.1)
      ⟨Or.inl rfl,a₁,a₂,a₃,v.2.2.2.2⟩ ?_ ?_
    · exact regularFail edge e recd ck (Or.inl b) hl v.1 _ _ rfl h true
    · exact regularOne tri recd ct (Or.inr yt) rfl _
set_option maxHeartbeats 1650000 in
set_option maxRecDepth 4600 in
lemma payment (G:Row) (p:ℝ) (t:P.Right) (b:0< P.b₃)
    (h:P.Contact X 0 0 1) (hz:P.y₆ X 0=0) (hd:P.v₃ X=1)
    (ha:0 < (pureSum P G).1) (r:ℝ) (T:Weight ℝ):
    let Y:=solo P G p
    0 ≤ Y.q ∧ 0 ≤ Y.z ∧ Paid P (T.up Y r) (X.up r) (stretch r G) 0 0:=by
  refine ⟨(div_pos ha t.bp).le,(div_pos ha b).le,?_,_,_,_,
    Cloud.far h hd T t b _ _ _ _ _ _ r,?_⟩
  · simpa only [mul_zero] using h.up r (Or.inr hz)
  · intro u v
    rw [show (fun s=> sum23 (stretch r G) (P.face (0+s*u) (0+s*v)))=
      (fun s=> sum23 (stretch r G) (P.face (s*u) (s*v))) from by simp]
    apply (P.artificial t G r u v).fix rfl
    field_simp
set_option maxHeartbeats 1650000 in
set_option maxRecDepth 4600 in
lemma away {t:ℝ} (w:Window N k p h) (ht:h=(p+h)*t)
  (v:farPos p h t (0 < ·)):Conclusion N k ∧ Conclusion N (N-k):=by
 let F:=frame true p h 0 0 t
 let X:=F.basis false
 let Y:=solo F.t (F.row false) p
 have hr:=add_pos w.hp w.hh
 have hp:=w.hp
 have hh:=w.hh
 have ht':=pos_of_mul_pos_right (show 0 < (p+h)*t by rw [← ht];exact hh) hr.le
 obtain ⟨hz,hx,he,hm,hd⟩:=w.input
 obtain ⟨e,b⟩:=Cloud.edge he hm
 have r:=Cloud.tri he hm
 have hu: (p+h)*(1+t)=p+2*h:=by linarith
 have recd:Accurate N k (p+h) F.src:=right w.hn w.hk w.kn hx
  (by rw [hd,← mul_div_assoc,hu]) (by rw [← mul_div_assoc,← ht])
 have hi:F.a/(p+h)^2=scale p h:=by
  change (1+2*h)*(1+h)/(1+t)/(p+h)^2=_
  unfold scale
  rw [← hu]
  field_simp
 have ec: (p+h)^2*F.c=8/scale p h:=by
  change (p+h)^2*(8/F.a)=_
  rw [← hi,div_div_eq_mul_div,← mul_div_assoc,mul_comm (8:ℝ)]
 have el: (p+h)*F.l=4*(p+h):=mul_comm _ _
 have edge:Regular N k F.e (8/scale p h) (4*(p+h)) (F.a/(p+h)^2):=by
  rw [hi]
  exact edgeProfile w hz e
 obtain ⟨ck,ct,yt,zt⟩:=Frame.contacts (F:=F) (u:=false) (Y:=Y) r v.2.2
 let T:=restore X Y F.e.x F.r (F.row false)
 obtain ⟨a₁,a₂,f⟩:=payment (F.row false) p r v.2.1 ct yt zt v.1 (p+h) T
 exact final (L:=F.a) (Y:=Y) (X:=X) w.hn w.hk w.kn hx hr recd edge.1
  ⟨Or.inr rfl,le_rfl,a₁,a₂,v.2.2.2.2.2⟩
  (edge.win recd hr (ck.up _ (Or.inl b)) ck (Or.inr rfl) (Or.inl b) ec el T) f
end Sparse
end
section
namespace Sparse
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4800 in
structure Dual(A:Type)where
 val:A
 x:A
 y:A
namespace Dual
variable {A : Type} [Add A] [Mul A] [Sub A] [Div A] [Neg A]
    [∀ n : ℕ, OfNat A n] [Pow A ℕ]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4800 in
def const(a:A):Dual A:=⟨a,0,0⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4800 in
instance (n:ℕ):OfNat (Dual A) n:= ⟨const (OfNat.ofNat n)⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4800 in
instance:Add (Dual A):=⟨fun a b=>⟨a.val+b.val,a.x+b.x,a.y+b.y⟩⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4800 in
instance:Sub (Dual A):=⟨fun a b=>⟨a.val-b.val,a.x-b.x,a.y-b.y⟩⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4800 in
instance:Neg (Dual A):=⟨fun a=>⟨-a.val,-a.x,-a.y⟩⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4800 in
instance:Mul (Dual A):=⟨fun a b=>
 ⟨a.val*b.val,a.x*b.val+a.val*b.x,a.y*b.val+a.val*b.y⟩⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4800 in
instance:Div (Dual A):=⟨fun a b=>
 let t:=a.val/b.val
 let r:A:=1/b.val
 ⟨t,(a.x-t*b.x)*r,(a.y-t*b.y)*r⟩⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4800 in
instance:Pow (Dual A) ℕ:= ⟨fun a n=>
 ⟨a.val^n,(OfNat.ofNat n)*a.val^(n-1)*a.x,(OfNat.ofNat n)*a.val^(n-1)*a.y⟩⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4800 in
def jac (p h D C:A):Mat A:=
 let z:=system (const p) (const h) (⟨D,1,0⟩:Dual A) (⟨C,0,1⟩:Dual A)
 ⟨z.f.x,z.f.y,z.g.x,z.g.y⟩
end Dual
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4800 in
structure Trace (u v:ℝ)where
 d:Dual ℝ
 φ:ℝ→ℝ
 ok:Prop
 spec:ok→ First φ d.val (d.x*u+d.y*v)
namespace Trace
variable {u v : ℝ}
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4800 in
def fixed (a:ℝ):Trace u v:=
 ⟨Dual.const a,fun _=> a,True,fun _=>(First.const a).fix rfl (by simp[Dual.const])⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4800 in
def p₁ (a:ℝ):Trace u v:=
 ⟨⟨a,1,0⟩,fun t=> a+t*u,True,fun _=>(First.affine a u).fix rfl (by simp)⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4800 in
def p₂ (a:ℝ):Trace u v:=
 ⟨⟨a,0,1⟩,fun t=> a+t*v,True,fun _=>(First.affine a v).fix rfl (by simp)⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4800 in
instance (n:ℕ):OfNat (Trace u v) n:= ⟨fixed (OfNat.ofNat n:ℝ)⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4800 in
instance:Add (Trace u v):=⟨fun a b=>
 ⟨a.d+b.d,fun t=> a.φ t+b.φ t,a.ok∧ b.ok,fun h=>
  ((a.spec h.1).add (b.spec h.2)).fix rfl (by
   change _=(a.d.x+b.d.x)*u+(a.d.y+b.d.y)*v
   ring)⟩⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4800 in
instance:Sub (Trace u v):=⟨fun a b=>
 ⟨a.d-b.d,fun t=> a.φ t-b.φ t,a.ok∧ b.ok,fun h=>
  ((a.spec h.1).sub (b.spec h.2)).fix rfl (by
   change _=(a.d.x-b.d.x)*u+(a.d.y-b.d.y)*v
   ring)⟩⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4800 in
instance:Mul (Trace u v):=⟨fun a b=>
 ⟨a.d*b.d,fun t=> a.φ t*b.φ t,a.ok∧ b.ok,fun h=>
  ((a.spec h.1).mul (b.spec h.2)).fix rfl (by
   change _=(a.d.x*b.d.val+a.d.val*b.d.x)*u+(a.d.y*b.d.val+a.d.val*b.d.y)*v
   ring)⟩⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4800 in
instance:Div (Trace u v):=⟨fun a b=>
 ⟨a.d/b.d,fun t=> a.φ t/b.φ t,(a.ok∧ b.ok)∧ b.d.val≠0,fun h=> by
  have s:=a.spec h.1.1
  have t:=b.spec h.1.2
  have q:=h.2
  refine⟨by dsimp only;rw[s.1,t.1];rfl,(s.2.div t.2 (by rw[t.1];exact q)).congr_deriv ?_⟩
  rw[s.1,t.1]
  change _=(a.d.x-a.d.val/b.d.val*b.d.x)*(1/b.d.val)*u+
   (a.d.y-a.d.val/b.d.val*b.d.y)*(1/b.d.val)*v
  field_simp
  ring⟩⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4800 in
instance:Pow (Trace u v) ℕ:= ⟨fun a n=>
 ⟨a.d^n,fun t=> (a.φ t)^n,a.ok,fun h=> by
  have s:=a.spec h
  refine⟨by dsimp only;rw[s.1];rfl,(s.2.pow n).congr_deriv ?_⟩
  rw[s.1]
  have q: (OfNat.ofNat n:ℝ)= (n:ℝ):=by
   rcases n with _|(_|n)
   · exact Nat.cast_zero.symm
   · exact Nat.cast_one.symm
   · rfl
  change _= (OfNat.ofNat n:ℝ)*a.d.val^(n-1)*a.d.x*u+(OfNat.ofNat n:ℝ)*a.d.val^(n-1)*a.d.y*v
  rw[q]
  ring⟩⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4800 in
private lemma add_ok(a b:Trace u v):(a+b).ok=(a.ok∧ b.ok):=rfl
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4800 in
private lemma sub_ok(a b:Trace u v):(a-b).ok=(a.ok∧ b.ok):=rfl
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4800 in
private lemma mul_ok(a b:Trace u v):(a*b).ok=(a.ok∧ b.ok):=rfl
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4800 in
private lemma div_ok(a b:Trace u v):(a/b).ok=((a.ok∧ b.ok)∧ b.d.val≠0):=rfl
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4800 in
private lemma pow_ok(a:Trace u v)(n:ℕ):(a^n).ok=a.ok:=rfl
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4800 in
theorem tangent (p h D C u v:ℝ) (hm:0 < (system p h D C).m):
  let M:=Dual.jac p h D C
  HasDerivAt (fun t:ℝ=> (system p h (D+t*u) (C+t*v)).f) (M.a*u+M.b*v) 0 ∧
  HasDerivAt (fun t:ℝ=> (system p h (D+t*u) (C+t*v)).g) (M.c*u+M.d*v) 0:=by
 let S:=system (fixed p:Trace u v) (fixed h) (p₁ D) (p₂ C)
 have hfg:S.f.ok ∧ S.g.ok:=by
  simp only [S,system,add_ok,sub_ok,mul_ok,div_ok,pow_ok,fixed,p₁,p₂,
   show (1:Trace u v).ok=True from rfl,show (2:Trace u v).ok=True from rfl,
   show (3:Trace u v).ok=True from rfl,and_self,true_and,and_true]
  exact hm.ne'
 exact ⟨(S.f.spec hfg.1).2,(S.g.spec hfg.2).2⟩
end Trace
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4800 in
lemma system_pos{p h:ℝ}(hp:0< p)(hh:0< h)(hq:p+2*h<1)(D C:ℝ):
  0<(system p h D C).m:=by
 let U:=p+h
 let V:=p+2*h
 let A:=(1-p)*(1-U)
 let c:=1+2*U*D-U*V*C
 let d:=3+3*U*D-2*(U*V)*C
 have hu:0< U:=by unfold U;positivity
 have hv:0< V:=by unfold V;positivity
 have hi:0<1-p:=by linarith
 have h1:0<1-U:=by unfold U;linarith
 have h2:0<1-V:=by unfold V;linarith
 have ha:0< A:=mul_pos hi h1
 have e:(system p h D C).m=
   U*V*A*(1-V)*C^2+U*3*A*D^2+3*(1-p)*c^2+p*d^2:=by
  change U*V*C*(A*(1-V)*C)+D*U*(3*A*D)+c*(3*(1-p)*c)+d*(p*d)=_
  ring
 rw[e]
 rcases eq_or_ne C 0 with rfl|hc
 ·rcases eq_or_ne D 0 with rfl|hd
  ·norm_num[c,d];positivity
  ·positivity
 ·positivity
end Sparse
end
end
section
namespace Sparse.Check
open Transfer Part09.MarkTrace.Short
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
def positive(b:Box):=b.ok&&(b.j.pos||Cert.pp 7 b.j)
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
def checked(b:Box):=positive b=true
variable {x y : ℝ} {hx : |x| ≤ 1} {hy : |y| ≤ 1}
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
lemma pos {z:Pair x y hx hy}(h:checked z.box):0< z.val:=by
 obtain⟨a,b⟩:=Bool.and_eq_true_iff.mp h
 rcases Bool.or_eq_true_iff.mp b with u|u
 · exact(z.spec a).positive hx hy u
 · exact Cert.pp_spec hx hy (z.spec a) u
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
private lemma pull (T:Weight (Pair x y hx hy))(u:Pair x y hx hy)(Y:Fuel (Pair x y hx hy))
  (h:T.det Y u (fun p=> checked p.box)):T.det Y u (fun p=>0< p.val):=by
 exact⟨pos h.1,pos h.2.1,
  pos h.2.2.1,
  pos h.2.2.2.1,
  pos h.2.2.2.2.1,
  pos h.2.2.2.2.2.1,
  pos h.2.2.2.2.2.2.1,
  pos h.2.2.2.2.2.2.2.1,
  pos h.2.2.2.2.2.2.2.2.1,
  pos h.2.2.2.2.2.2.2.2.2.1,
  pos h.2.2.2.2.2.2.2.2.2.2.1,
  pos h.2.2.2.2.2.2.2.2.2.2.2.1,
  pos h.2.2.2.2.2.2.2.2.2.2.2.2.1,
  pos h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
  pos h.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
private lemma move (F:Frame (Pair x y hx hy))(u:Bool)(Y:Fuel (Pair x y hx hy))
  (h:F.check u Y (fun p=> checked p.box)):F.check u Y (fun p=>0< p.val):=
 ⟨pos h.1,pos h.2.1,pos h.2.2.1,pull _ _ _ h.2.2.2⟩
section
variable {A B : Type} (f : A → B)
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
private def mapCloud(t:Cloud A):Cloud B:=
 ⟨f t.x,f t.S,f t.z⟩
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
private def mapMoments(t:Moments A):Moments B:=
 ⟨f t.p,f t.q,f t.r,f t.s,f t.b,f t.d,f t.g⟩
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
private def mapWeight(t:Weight A):Weight B:=
 ⟨f t.A,f t.B,f t.b,f t.d,f t.C,f t.i,f t.j,f t.k,f t.m,f t.s,f t.D,f t.U,f t.V,f t.W,f t.F,f t.G,f t.Z⟩
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
private def mapBasis(t:Basis A):Basis B:=
 ⟨f t.a,f t.b,f t.c,f t.d,f t.e,f t.f,f t.g,f t.h,f t.i,f t.j,f t.k,f t.l,f t.m,f t.n,f t.o,f t.p,f t.v,f t.w⟩
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
private def mapFuel(t:Fuel A):Fuel B:=
 ⟨f t.p,f t.a,f t.b,f t.d,f t.q,f t.c,f t.e,f t.f,f t.i,f t.z,f t.u,f t.t⟩
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
private def mapFrame(t:Frame A):Frame B:=
 ⟨mapCloud f t.e,mapCloud f t.t,f t.c,f t.l,f t.d,f t.m,f t.a,f t.b,mapMoments f t.src,f t.r⟩
end
section
variable {A B : Type} [Add A] [Mul A] [Sub A] [Div A] [Neg A]
    [∀ n : ℕ, OfNat A n] [Pow A ℕ]
    [Add B] [Mul B] [Sub B] [Div B] [Neg B]
    [∀ n : ℕ, OfNat B n] [Pow B ℕ]
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
structure Action (f:A→ B):Prop where
 add (u v:A):f (u+v)=f u+f v
 mul (u v:A):f (u*v)=f u*f v
 sub (u v:A):f (u-v)=f u-f v
 div (u v:A):f (u/v)=f u/f v
 neg (u:A):f (-u)=-f u
 num (n:ℕ):f (OfNat.ofNat n)=OfNat.ofNat n
 pow (u:A)(n:ℕ):f (u^n)=f u^n
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
private lemma restore_map {f:A → B} (h:Action f) (X:Basis A) (Y:Fuel A) (e r:A) (t:ℕ → A):
  mapWeight f (restore X Y e r t)=
   restore (mapBasis f X) (mapFuel f Y) (f e) (f r) (fun i=> f (t i)):=by
 dsimp only [mapWeight,restore,mapBasis,mapFuel]
 simp only [h.add,h.mul,h.sub,h.div,h.neg,h.num,h.pow]
end
namespace box
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
private lemma dmap (T:Weight (Pair x y hx hy)) (r: (Pair x y hx hy)) (Y:Fuel (Pair x y hx hy)) (ok:Box → Prop):
  T.det Y r (fun a=> ok ((@Pair.box x y hx hy) a))=
   (mapWeight (@Pair.box x y hx hy) T).det (mapFuel (@Pair.box x y hx hy) Y) ((@Pair.box x y hx hy) r) ok:=rfl
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
private lemma rmap (X:Basis (Pair x y hx hy)) (Y:Fuel (Pair x y hx hy)) (e r: (Pair x y hx hy)) (t:ℕ → (Pair x y hx hy)):
  mapWeight (@Pair.box x y hx hy) (restore X Y e r t)=
   restore (mapBasis (@Pair.box x y hx hy) X) (mapFuel (@Pair.box x y hx hy) Y) ((@Pair.box x y hx hy) e) ((@Pair.box x y hx hy) r) (fun i=> (@Pair.box x y hx hy) (t i)):=by
 apply restore_map
 constructor <;> intros <;> rfl
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
private lemma bmap (t:Frame (Pair x y hx hy)) (u:Bool):
  mapBasis (@Pair.box x y hx hy) (t.basis u)= (mapFrame (@Pair.box x y hx hy) t).basis u:=by
 cases u <;> rfl
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
private lemma rows (t:Frame (Pair x y hx hy)) (u:Bool):
  (fun i=> (@Pair.box x y hx hy) (t.row u i))= (mapFrame (@Pair.box x y hx hy) t).row u:=by
 cases u <;> funext i <;> unfold Frame.row Moments.row <;> split <;> rfl
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
private lemma checked_map (t:Frame (Pair x y hx hy))(Y:Fuel (Pair x y hx hy))(u:Bool)(ok:Box→ Prop):
  t.check u Y (fun p=> ok ((@Pair.box x y hx hy) p))= (mapFrame (@Pair.box x y hx hy) t).check u (mapFuel (@Pair.box x y hx hy) Y) ok:=by
 unfold Frame.check
 dsimp only
 rw[dmap,rmap,bmap,rows]
 rfl
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
lemma far (p h t: (Pair x y hx hy)) (ok:Box → Prop):
  farPos p h t (fun v=> ok ((@Pair.box x y hx hy) v))=farPos ((@Pair.box x y hx hy) p) ((@Pair.box x y hx hy) h) ((@Pair.box x y hx hy) t) ok:=by
 unfold farPos
 dsimp only
 rw [checked_map]
 rfl
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
lemma near (p h D C: (Pair x y hx hy)) (u:Bool) (ok:Box → Prop):
  closePos u p h D C (fun v=> ok ((@Pair.box x y hx hy) v))=closePos u ((@Pair.box x y hx hy) p) ((@Pair.box x y hx hy) h) ((@Pair.box x y hx hy) D) ((@Pair.box x y hx hy) C) ok:=by
 unfold closePos
 dsimp only
 rw [checked_map]
 cases u <;> rfl
end box
namespace val
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
private lemma dmap (T:Weight (Pair x y hx hy)) (r: (Pair x y hx hy)) (Y:Fuel (Pair x y hx hy)) (ok:ℝ → Prop):
  T.det Y r (fun a=> ok ((@Pair.val x y hx hy) a))=
   (mapWeight (@Pair.val x y hx hy) T).det (mapFuel (@Pair.val x y hx hy) Y) ((@Pair.val x y hx hy) r) ok:=rfl
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
private lemma rmap (X:Basis (Pair x y hx hy)) (Y:Fuel (Pair x y hx hy)) (e r: (Pair x y hx hy)) (t:ℕ → (Pair x y hx hy)):
  mapWeight (@Pair.val x y hx hy) (restore X Y e r t)=
   restore (mapBasis (@Pair.val x y hx hy) X) (mapFuel (@Pair.val x y hx hy) Y) ((@Pair.val x y hx hy) e) ((@Pair.val x y hx hy) r) (fun i=> (@Pair.val x y hx hy) (t i)):=by
 apply restore_map
 constructor <;> intros <;> rfl
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
private lemma bmap (t:Frame (Pair x y hx hy)) (u:Bool):
  mapBasis (@Pair.val x y hx hy) (t.basis u)= (mapFrame (@Pair.val x y hx hy) t).basis u:=by
 cases u <;> rfl
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
private lemma rows (t:Frame (Pair x y hx hy)) (u:Bool):
  (fun i=> (@Pair.val x y hx hy) (t.row u i))= (mapFrame (@Pair.val x y hx hy) t).row u:=by
 cases u <;> funext i <;> unfold Frame.row Moments.row <;> split <;> rfl
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
private lemma checked_map (t:Frame (Pair x y hx hy))(Y:Fuel (Pair x y hx hy))(u:Bool)(ok:ℝ→ Prop):
  t.check u Y (fun p=> ok ((@Pair.val x y hx hy) p))= (mapFrame (@Pair.val x y hx hy) t).check u (mapFuel (@Pair.val x y hx hy) Y) ok:=by
 unfold Frame.check
 dsimp only
 rw[dmap,rmap,bmap,rows]
 rfl
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
lemma far (p h t: (Pair x y hx hy)) (ok:ℝ → Prop):
  farPos p h t (fun v=> ok ((@Pair.val x y hx hy) v))=farPos ((@Pair.val x y hx hy) p) ((@Pair.val x y hx hy) h) ((@Pair.val x y hx hy) t) ok:=by
 unfold farPos
 dsimp only
 rw [checked_map]
 rfl
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
lemma near (p h D C: (Pair x y hx hy)) (u:Bool) (ok:ℝ → Prop):
  closePos u p h D C (fun v=> ok ((@Pair.val x y hx hy) v))=closePos u ((@Pair.val x y hx hy) p) ((@Pair.val x y hx hy) h) ((@Pair.val x y hx hy) D) ((@Pair.val x y hx hy) C) ok:=by
 unfold closePos
 dsimp only
 rw [checked_map]
 cases u <;> rfl
end val
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
theorem far (p h t:Pair x y hx hy)
  (a:farPos p.box h.box t.box checked):
  farPos p.val h.val t.val (0< ·):=by
 rw[← box.far p h t] at a
 rw[← val.far p h t]
 let F:=frame true p h 0 0 t
 exact⟨pos a.1,pos a.2.1,move F false (solo F.t (F.row false) p) a.2.2⟩
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
theorem close (u:Bool)(p h D C:Pair x y hx hy)
  (a:closePos u p.box h.box D.box C.box checked):
  closePos u p.val h.val D.val C.val (0< ·):=by
 rw[← box.near p h D C u] at a
 rw[← val.near p h D C u]
 let F:=frame false p h D C 0
 exact⟨pos a.1,move F u (F.spend u h) a.2⟩
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
local instance:DecidablePred checked:=fun x=> inferInstanceAs(Decidable (positive x=true))
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
local instance ds (T:Weight Box)(r:Box)(Y:Fuel Box):Decidable (T.det Y r checked):=by
 unfold Weight.det
 infer_instance
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
local instance frameCheck (f:Frame Box)(u:Bool)(Y:Fuel Box):Decidable (f.check u Y checked):=by
 unfold Frame.check
 infer_instance
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
instance farCheck (p h t:Box):Decidable (farPos p h t checked):=by
 unfold farPos
 infer_instance
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5400 in
instance nearCheck (u:Bool)(p h D C:Box):Decidable (closePos u p h D C checked):=by
 unfold closePos
 infer_instance
end Sparse.Check
end
section
namespace Sparse.Check
open Transfer Part09.MarkTrace.Short
abbrev baseNum(n:ℕ):OfNat ℝ n:=Lean.Grind.Semiring.ofNat n
def atom(n:ℕ):=(baseNum n).ofNat
lemma atom_eq(n:ℕ):atom n=(n:ℝ):=by
 rcases n with _|(_|n)
 ·exact Nat.cast_zero.symm
 ·exact Nat.cast_one.symm
 ·rfl
lemma base_eq: (fun n=> (Transfer.instOfNatOfCalc n:OfNat ℝ n))=baseNum:=by
 funext n
 exact congrArg (@OfNat.mk ℝ n) (atom_eq n).symm
scoped instance(priority:=high)old(n:ℕ):OfNat ℝ n:=baseNum n
variable {x y : ℝ} {hx : |x| ≤ 1} {hy : |y| ≤ 1}
scoped instance (priority:=high) oldPair (n:ℕ):OfNat (Pair x y hx hy) n:=
 ⟨⟨wrap (Jet.num n),atom n,fun _=> by
  rw[atom_eq]
  exact Jet.valid_nat n x y⟩⟩
lemma far_base (p h t:Pair x y hx hy)(a:farPos p.box h.box t.box checked):
  farPos p.val h.val t.val (0<·):=by
 have q:=far p h t a
 rw[base_eq]at q
 exact q
lemma close_base (u:Bool)(p h D C:Pair x y hx hy)(a:closePos u p.box h.box D.box C.box checked):
  closePos u p.val h.val D.val C.val (0<·):=by
 have q:=close u p h D C a
 rw[base_eq]at q
 exact q
end Sparse.Check
end
section
namespace Sparse.Check
open Transfer Part09.MarkTrace.Short
section Recipe
variable {A : Type} [Add A] [Mul A] [Sub A] [Div A] [Neg A]
    [∀ n : ℕ, OfNat A n] [Pow A ℕ]
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5800 in
def offset (R:Mat A)(p h D C:A):A×A:=
 let s:=system p h D C
 R.vec s.f s.g
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5800 in
def loss(R:Mat A)(p h D C:A):Mat A:=
 let J:=Dual.jac p h D C
 let m:=R.vec J.a J.c
 let t:=R.vec J.b J.d
 ⟨1-m.1,t.1,m.2,1-t.2⟩
end Recipe
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5800 in
def proposal(z i:ℕ):ℤ:=
 (((z>>>(1+26*i))%(2^26):ℕ):ℤ)*2^64-2^89
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5800 in
def basisSeed (z:ℕ):Jet:=
 Jet.fastMake ((List.range (if z%2=0 then 10 else 21)).map (fun i=> proposal z (i+2))) 0
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5800 in
def iteration (p h:Jet)(z:Jet×Jet):=
 let t:=offset (Dual.jac p h z.1 z.2).inv p h z.1 z.2
 ((z.1-t.1).cut,(z.2-t.2).cut)
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5800 in
def extended (p h:Jet)(a b:ℤ):=
 let f:=iteration p h
 let t:=f (f (f (Jet.raw (a*2^68),Jet.raw (b*2^68))))
 let J:=(Dual.jac p h t.1 t.2).inv
 let A:Mat Jet:=⟨J.a.cut,J.b.cut,J.c.cut,J.d.cut⟩
 (t.1,t.2,A)
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5800 in
def initial (p h:Jet)(a b:ℤ):=
 if a<0 then extended p h a b else
 let s:=a.natAbs
 let t:=b.natAbs
 let R:Mat Jet:=⟨Jet.raw (proposal s 0),Jet.raw (proposal s 1),
  Jet.raw (proposal t 0),Jet.raw (proposal t 1)⟩
 (basisSeed s,basisSeed t,R)
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5800 in
def wrapMat(R:Mat Jet):Mat Box:=
 ⟨wrap R.a,wrap R.b,wrap R.c,wrap R.d⟩
variable {x y : ℝ} {hx : |x| ≤ 1} {hy : |y| ≤ 1}
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5800 in
def bound (r:ℕ)(b:Box):=b.ok&&decide (2*b.j.norm≤ r)
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5800 in
def budget (a b:Box):=(a.ok&&b.ok)&&decide (2*(a.j.norm+b.j.norm)≤ Jet.unit)
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5800 in
lemma half{A:Pair x y hx hy}{r:ℕ}(b:bound r A.box=true):
  |A.val|≤((r:ℝ)/Jet.unit)/2:=by
 obtain⟨h₁,h₂⟩:=Bool.and_eq_true_iff.mp b
 have hs:2*(A.box.j.norm:ℝ)≤ r:=by exact_mod_cast of_decide_eq_true h₂
 apply((A.spec h₁).abs_le hx hy).trans
 have ht:=Jet.unit_pos
 field_simp
 linarith
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5800 in
lemma halves {A B:Pair x y hx hy} (b:budget A.box B.box=true):
  |A.val| + |B.val| ≤ 1/2:=by
 obtain ⟨h₁,h₂⟩:=Bool.and_eq_true_iff.mp b
 have hs:2*((A.box.j.norm:ℝ)+B.box.j.norm) ≤ Jet.unit:=by exact_mod_cast of_decide_eq_true h₂
 obtain ⟨a,c⟩:=Bool.and_eq_true_iff.mp h₁
 apply (add_le_add ((A.spec a).abs_le hx hy) ((B.spec c).abs_le hx hy)).trans
 rw [← add_div]
 rw [div_le_div_iff₀ Jet.unit_pos (by norm_num)]
 linarith
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5800 in
def rad(R:Mat Box)(p h a b:Box):=
 let t:=offset R p h a b
 2*max t.1.j.norm t.2.j.norm+1
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5800 in
def permits (R:Mat Box)(p h a b:Box)(A B:Box)(r:ℕ):=
 let t:=offset R p h a b
 let M:=loss R p h A B
 positive (R.det^2)&&bound r t.1&&bound r t.2&&budget M.a M.b&&budget M.c M.d
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5800 in
lemma broaden(a:Jet){s:ℝ}{r:ℕ}
  (hs:|s-a.value x y|≤(r:ℝ)/Jet.unit):(a.cut.enlarge r).Valid x y s:=by
 apply(a.valid_cut x y).enlarge
 rw[abs_mul,abs_of_pos Jet.unit_pos,mul_comm]
 exact(le_div_iff₀ Jet.unit_pos).mp hs
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5800 in
def asPair (R:Mat Jet)(x y:ℝ)(hx:|x| ≤1)(hy:|y| ≤1):Mat (Pair x y hx hy):=
 ⟨Pair.lift (R.a.valid_value x y) hx hy,Pair.lift (R.b.valid_value x y) hx hy,
  Pair.lift (R.c.valid_value x y) hx hy,Pair.lift (R.d.valid_value x y) hx hy⟩
section Covariance
variable {A B : Type} [Add A] [Mul A] [Sub A] [Div A] [Neg A]
    [∀ n : ℕ, OfNat A n] [Pow A ℕ]
    [Add B] [Mul B] [Sub B] [Div B] [Neg B]
    [∀ n : ℕ, OfNat B n] [Pow B ℕ]
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5800 in
def dmap(f:A→ B)(u:Dual A):Dual B:=⟨f u.val,f u.x,f u.y⟩
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5800 in
def fmap(f:A→ B)(R:Mat A):Mat B:=⟨f R.a,f R.b,f R.c,f R.d⟩
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5800 in
lemma Action.dual {f:A→ B}(h:Action f):Action (dmap f):=by
 constructor
 ·intro u v
  change(⟨f (u.val+v.val),f (u.x+v.x),f (u.y+v.y)⟩:Dual B)=_
  rw[h.add,h.add,h.add]
  rfl
 ·intro u v
  change(⟨f (u.val*v.val),f (u.x*v.val+u.val*v.x),f (u.y*v.val+u.val*v.y)⟩:Dual B)=_
  simp only[h.mul,h.add]
  rfl
 ·intro u v
  change(⟨f (u.val-v.val),f (u.x-v.x),f (u.y-v.y)⟩:Dual B)=_
  rw[h.sub,h.sub,h.sub]
  rfl
 ·intro u v
  change(⟨f (u.val/v.val),f ((u.x-u.val/v.val*v.x)*(1/v.val)),
   f ((u.y-u.val/v.val*v.y)*(1/v.val))⟩:Dual B)=_
  simp only[h.mul,h.div,h.num,h.sub]
  rfl
 ·intro u
  change(⟨f (-u.val),f (-u.x),f (-u.y)⟩:Dual B)=_
  rw[h.neg,h.neg,h.neg]
  rfl
 ·intro i
  change(⟨f (OfNat.ofNat i),f 0,f 0⟩:Dual B)=_
  simp only[h.num]
  rfl
 ·intro u i
  change(⟨f (u.val^i),f (OfNat.ofNat i*u.val^(i-1)*u.x),
   f (OfNat.ofNat i*u.val^(i-1)*u.y)⟩:Dual B)=_
  simp only[h.pow,h.mul,h.num]
  rfl
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5800 in
lemma Action.system_map {f:A → B} (h:Action f) (p q a b:A):
  f (system p q a b).f= (system (f p) (f q) (f a) (f b)).f ∧
  f (system p q a b).g= (system (f p) (f q) (f a) (f b)).g:=by
 dsimp only [system]
 simp only [h.add,h.sub,h.mul,h.div,h.num,h.pow,and_self]
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5800 in
lemma Action.jac_map {f:A → B} (h:Action f) (p q a b:A):
  fmap f (Dual.jac p q a b)=Dual.jac (f p) (f q) (f a) (f b):=by
 let u:Dual A:= ⟨a,1,0⟩
 let v:Dual A:= ⟨b,0,1⟩
 have hs:=h.dual.system_map (Dual.const p) (Dual.const q) u v
 have hu:dmap f u= ⟨f a,1,0⟩:=by simp only [dmap,u,h.num]
 have hv:dmap f v= ⟨f b,0,1⟩:=by simp only [dmap,v,h.num]
 have hf (z:A):dmap f (Dual.const z)=Dual.const (f z):=by simp only [dmap,Dual.const,h.num]
 rw [hu,hv,hf,hf] at hs
 exact congrArg₂ (fun (z w:Dual B)=> (⟨z.x,z.y,w.x,w.y⟩:Mat B)) hs.1 hs.2
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5800 in
lemma Action.loss_map {f:A → B} (h:Action f) (R:Mat A) (p q a b:A):
  fmap f (loss R p q a b)=loss (fmap f R) (f p) (f q) (f a) (f b):=by
 dsimp only [loss]
 rw [← h.jac_map]
 simp only [fmap,Mat.vec,h.add,h.mul,h.num,h.sub]
end Covariance
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5800 in
lemma val_loss (R:Mat (Pair x y hx hy))(p q a b:Pair x y hx hy):
  fmap Pair.val (loss R p q a b)=
   loss (fmap Pair.val R) p.val q.val a.val b.val:=by
 apply Action.loss_map
 constructor<;> intros<;> rfl
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5800 in
lemma box_loss (R:Mat (Pair x y hx hy))(p q a b:Pair x y hx hy):
  fmap Pair.box (loss R p q a b)=
   loss (fmap Pair.box R) p.box q.box a.box b.box:=by
 apply Action.loss_map
 constructor<;> intros<;> rfl
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5800 in
def enough(A:Mat Box):=budget A.a A.b=true∧ budget A.c A.d=true
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5800 in
def tight(A:Mat ℝ):=|A.a|+|A.b|≤1/2∧|A.c|+|A.d|≤1/2
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5800 in
lemma limit (R:Mat (Pair x y hx hy)) (p q a b:Pair x y hx hy)
  (h:enough (loss (fmap Pair.box R) p.box q.box a.box b.box)):
  tight (loss (fmap Pair.val R) p.val q.val a.val b.val):=by
 rw [← box_loss] at h
 rw [← val_loss]
 let J:=loss R p q a b
 exact ⟨halves (A:=J.a) (B:=J.b) h.1,halves (A:=J.c) (B:=J.d) h.2⟩
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5800 in
lemma shrink (p h:Pair x y hx hy)
  (hp:0< p.val) (hh:0< h.val) (hq:p.val+2*h.val < 1)
  (a b:Jet) (R:Mat Jet) (r:ℕ) (hr:0< r)
  (hc:permits (wrapMat R) p.box h.box (wrap a.cut) (wrap b.cut)
    (wrap (a.cut.enlarge r)) (wrap (b.cut.enlarge r)) r=true):
  ∃ D C:ℝ, (a.cut.enlarge r).Valid x y D ∧ (b.cut.enlarge r).Valid x y C ∧
   (system p.val h.val D C).f=0 ∧ (system p.val h.val D C).g=0:=by
 let Q:=asPair R x y hx hy
 let a':=Pair.lift (a.valid_cut x y) hx hy
 let b':=Pair.lift (b.valid_cut x y) hx hy
 let ρ:= (r:ℝ)/Jet.unit
 have he:0<ρ:=div_pos (by exact_mod_cast hr) Jet.unit_pos
 simp only [permits,Bool.and_eq_true] at hc
 obtain ⟨⟨⟨⟨hd,h1⟩,h2⟩,h3⟩,h4⟩:=hc
 have hg:0< Q.det.val^2:=by
  have v: (Q.det^(2:ℕ)).box=(wrapMat R).det^(2:ℕ):=rfl
  apply pos (z:=Q.det^(2:ℕ))
  rw [v]
  exact hd
 have eu:=half (A:=(offset Q p h a' b').1) h1
 have ev:=half (A:=(offset Q p h a' b').2) h2
 let f:=fun D C:ℝ=> system p.val h.val D C
 let g:=fun D C:ℝ=> Dual.jac p.val h.val D C
 have hg' (D C:ℝ) (hD:|D-a'.val| ≤ ρ) (hC:|C-b'.val| ≤ ρ):
   |1-(Q.a.val*(g D C).a+Q.b.val*(g D C).c)|+|Q.a.val*(g D C).b+Q.b.val*(g D C).d|≤1/2 ∧
   |Q.c.val*(g D C).a+Q.d.val*(g D C).c|+|1-(Q.c.val*(g D C).b+Q.d.val*(g D C).d)|≤1/2:=by
  let t:=Pair.lift (broaden a (x:=x) (y:=y) (r:=r) (s:=D) hD) hx hy
  let u:=Pair.lift (broaden b (x:=x) (y:=y) (r:=r) (s:=C) hC) hx hy
  exact limit Q p h t u ⟨h3,h4⟩
 obtain ⟨s,t,hs,ht,u,v⟩:=Contract.stationary_root
  (fun D C=> (f D C).f) (fun D C=> (f D C).g)
  (fun D C=> (g D C).a) (fun D C=> (g D C).b)
  (fun D C=> (g D C).c) (fun D C=> (g D C).d)
  a'.val b'.val ρ Q.a.val Q.b.val Q.c.val Q.d.val he
  (show Q.det.val ≠ 0 from sq_pos_iff.mp hg)
  (fun D C s t=> Trace.tangent _ _ _ _ s t (system_pos hp hh hq D C)) eu ev hg'
 exact ⟨s,t,broaden a (r:=r) hs,broaden b (r:=r) ht,u,v⟩
end Sparse.Check
end
section
namespace Sparse.Check
open Transfer Part09.MarkTrace.Short Part06 Part06.SliceGap Part06.SliceGap.Chambers
section
variable {A : Type} [Add A] [Mul A] [Sub A] [Div A] [Neg A]
    [∀ n : ℕ, OfNat A n] [Pow A ℕ]
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5500 in
def profile (p h D C:A)(pos:A→ Prop):=
 let B:=D-(p+2*h)*C
 pos (1+2*h*B+2*h^2*C)∧ pos (3+3*(p+h)*B+(p+h)*(p+2*h)*C)∧
 pos (3+3*B*(1+h)+C*(1+2*h)*(1+h))∧ pos (2+B)
end
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5500 in
def select (u:Bool)(p h D C:Box):=
 checked (if u then 1-gain p h D C else gain p h D C-1)∨ closePos u p h D C checked
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5500 in
def cert (p h:Box)(a b:ℤ):=
 let M:=initial p.j h.j a b
 let X:=wrap M.1.cut
 let Y:=wrap M.2.1.cut
 let R:=wrapMat M.2.2
 let r:=rad R p h X Y
 let D:=wrap (X.j.enlarge r)
 let C:=wrap (Y.j.enlarge r)
 permits R p h X Y D C r=true∧ profile p h D C checked∧ select false p h D C∧ select true p h D C
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5500 in
local instance:DecidablePred checked:=fun x=> inferInstanceAs(Decidable (positive x=true))
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5500 in
instance dselect (u:Bool)(p h D C:Box):Decidable (select u p h D C):=by
 unfold select
 infer_instance
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5500 in
instance dprofile (p h D C:Box):Decidable (profile p h D C checked):=by
 unfold profile
 infer_instance
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5500 in
instance dcert (p h:Box)(a b:ℤ):Decidable (cert p h a b):=by
 unfold cert
 infer_instance
variable {x y : ℝ} {hx : |x| ≤ 1} {hy : |y| ≤ 1} {N k : ℕ}
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5500 in
lemma chosen (u:Bool) (p h D C:Pair x y hx hy)
    (q:select u p.box h.box D.box C.box) (e:Select u (gain p.val h.val D.val C.val)):
    closePos u p.val h.val D.val C.val (0 < ·):=by
  rcases q with q|q
  · cases u
    · have t:0 < gain p.val h.val D.val C.val - 1:=pos (z:=gain p h D C - 1) q
      exact absurd (sub_pos.mp t) (not_lt.mpr e)
    · have t:0 < 1 - gain p.val h.val D.val C.val:=pos (z:=1 - gain p h D C) q
      exact absurd (sub_pos.mp t) (not_lt.mpr e)
  exact close_base u p h D C q
set_option maxHeartbeats 850000 in
set_option maxRecDepth 5500 in
lemma solved (p h:Pair x y hx hy) (w:Window N k p.val h.val)
  (hq:p.val+2*h.val<1)
  {a b:ℤ} (hc:cert p.box h.box a b):Conclusion N k ∧ Conclusion N (N-k):=by
 let t:=initial p.box.j h.box.j a b
 let R:=wrapMat t.2.2
 let r:=rad R p.box h.box (wrap t.1.cut) (wrap t.2.1.cut)
 have hr:0 < r:=Nat.succ_pos _
 obtain ⟨D,C,hD,hC,hf,hg⟩:=shrink p h w.hp w.hh hq t.1 t.2.1 t.2.2 r hr hc.1
 let d:=Pair.lift hD hx hy
 let c:=Pair.lift hC hx hy
 have qs:profile p h d c (fun a=> checked a.box):=hc.2.1
 have q:Root p.val h.val D C:=
  ⟨system_pos w.hp w.hh hq D C,hf,hg,pos qs.1,pos qs.2.1,pos qs.2.2.1,pos qs.2.2.2⟩
 rcases le_total (gain p.val h.val D C) 1 with lo|hi
 · exact near (u:=false) w q lo (chosen false p h d c hc.2.2.1 lo)
 · exact near (u:=true) w q hi (chosen true p h d c hc.2.2.2 hi)
end Sparse.Check
end
section
namespace Sparse.Check
open Transfer Part09.MarkTrace.Short Part06 Part06.SliceGap Part06.SliceGap.Chambers
set_option maxHeartbeats 400000 in
set_option maxRecDepth 5200 in
def X:Jet:= (Jet.point 8 (by decide) (by decide)).scale Jet.unit
set_option maxHeartbeats 400000 in
set_option maxRecDepth 5200 in
def Y:Jet:= (Jet.point 9 (by decide) (by decide)).scale Jet.unit
set_option maxHeartbeats 400000 in
set_option maxRecDepth 5200 in
lemma vX (x y:ℝ):X.Valid x y x:=by
 have a:= (Jet.valid_point 8 (by decide) (by decide) x y).scale Jet.unit
 rw [Int.cast_natCast,div_mul_cancel₀ _ Jet.unit_pos.ne'] at a
 simpa [Packed.mono,X,Y] using a
set_option maxHeartbeats 400000 in
set_option maxRecDepth 5200 in
lemma vY (x y:ℝ):Y.Valid x y y:=by
 have a:= (Jet.valid_point 9 (by decide) (by decide) x y).scale Jet.unit
 rw [Int.cast_natCast,div_mul_cancel₀ _ Jet.unit_pos.ne'] at a
 simpa [Packed.mono,X,Y] using a
set_option maxHeartbeats 400000 in
set_option maxRecDepth 5200 in
def segment (m i:ℕ)(z:Jet):=
 ((Jet.num (2*(i:ℤ)+1)).add z).divNat (2*m)
variable {x y u v : ℝ} {N k : ℕ}
set_option maxHeartbeats 400000 in
set_option maxRecDepth 5200 in
lemma unit_segment {z:Jet}(i m:ℕ)(hm:1≤ m)
  (hx:|x|≤1)(hy:|y|≤1)(h:z.Valid x y u):
  (segment m i z).Valid x y (Domain.unitAt m i u):=by
 have t:= ((Jet.valid_num (2*(i:ℤ)+1) x y).add h).divNat hx hy (show 0<2*m by omega)
 simpa only[Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_one,
  Nat.cast_mul,Nat.cast_ofNat,segment,Domain.unitAt] using t
section
variable {A : Type} [Add A] [Mul A] [Sub A] [Div A] [∀ n : ℕ, OfNat A n]
set_option maxHeartbeats 400000 in
set_option maxRecDepth 5200 in
def outside(u v:A):=
 let t:=v/2
 (u*(1-t)/(9-4*t),u*t/(9-4*t),t)
set_option maxHeartbeats 400000 in
set_option maxRecDepth 5200 in
def inside(u v:A):=
 let p:=(1-u)/(9+5*v)+u/6
 (p,p*v)
end
set_option maxHeartbeats 400000 in
set_option maxRecDepth 5200 in
def edge (i j:ℕ):=
 let z:=outside (wrap (segment 3 i X)) (wrap (segment 3 j Y))
 farPos z.1 z.2.1 z.2.2 checked
set_option maxHeartbeats 400000 in
set_option maxRecDepth 5200 in
def branch(j:ℕ):=if j=3 then(1:Jet)else segment 6 j Y
set_option maxHeartbeats 400000 in
set_option maxRecDepth 5200 in
def run (i j:ℕ) (a b:ℤ):=
 let z:=inside (wrap (segment 7 i X)) (wrap (branch j))
 cert z.1 z.2 a b
set_option maxHeartbeats 400000 in
set_option maxRecDepth 5200 in
instance de (i j:ℕ):Decidable (edge i j):=by unfold edge;infer_instance
set_option maxHeartbeats 400000 in
set_option maxRecDepth 5200 in
instance dr (i j:ℕ)(a b:ℤ):Decidable (run i j a b):=by unfold run;infer_instance
set_option maxHeartbeats 400000 in
set_option maxRecDepth 5200 in
def Goal (N k:ℕ):=Conclusion N k∧ Conclusion N (N-k)
set_option maxHeartbeats 400000 in
set_option maxRecDepth 5200 in
lemma basic (w:Window N k u v)(hu:v≤ u)(hs:9*u+5*v≤1)
    (hedge:∀i<3,∀j<3,edge i j):Goal N k:=by
  have h1:=w.hp
  have h2:=w.hh
  let p:=9*u+5*v
  let r:=2*v/(u+v)
  have ha:=add_pos h1 h2
  have hr:r≤1:= (div_le_iff₀ ha).mpr (by linarith)
  have hq:0< r:=div_pos (by positivity) ha
  have hr': (u+v)*r=2*v:=mul_div_cancel₀ _ ha.ne'
  have hb:0<9-4*(r/2):=by linarith
  have hp:0< p:=by unfold p;positivity
  have t:outside p r=(u,v,r/2):=by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · apply(div_eq_iff hb.ne').mpr
      unfold p
      linear_combination-5/2*hr'
    · apply(div_eq_iff hb.ne').mpr
      unfold p
      linear_combination 9/2*hr'
  obtain⟨i,hi,x,hx,hp'⟩:=Domain.unit_cover (by decide:1≤3) hp.le hs
  obtain⟨j,hj,y,hy,hr''⟩:=Domain.unit_cover (by decide:1≤3) hq.le hr
  let a:=Pair.lift (unit_segment i 3 (by decide) hx hy (vX x y)) hx hy
  let b:=Pair.lift (unit_segment j 3 (by decide) hx hy (vY x y)) hx hy
  let z:=outside a b
  have c:farPos (outside a.val b.val).1 (outside a.val b.val).2.1
      (outside a.val b.val).2.2 (0< ·):=far_base z.1 z.2.1 z.2.2 (hedge i hi j hj)
  have he:a.val=p:=hp'.symm
  have hf:b.val=r:=hr''.symm
  rw[he,hf,t] at c
  exact away (t:=r/2) w (by linarith) c
set_option maxHeartbeats 400000 in
set_option maxRecDepth 5200 in
lemma central (w:Window N k u v) (hu:v ≤ u) (ht:u ≤ 1/6)
    (hs:1 ≤ 9*u+5*v)
    (hnear:∀ i<7,∀ j<4,∃ a b:ℤ,run i j a b):Goal N k:=by
  have hm:=w.hp
  have hn:=w.hh
  let t:=v/u
  have ha:0< t:=div_pos hn hm
  have ht':t ≤ 1:= (div_le_iff₀ hm).mpr (by linarith)
  have hr:u*t=v:=mul_div_cancel₀ _ hm.ne'
  let k0:=1/(9+5*t)
  have he:k0≤ u:= (div_le_iff₀ (by positivity:0<9+5*t)).mpr (by linarith)
  have hq:0<1/6-k0:=sub_pos.mpr ((div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by linarith))
  let z:= (u-k0)/(1/6-k0)
  have hv:0≤ z:=div_nonneg (sub_nonneg.mpr he) hq.le
  have hl:z ≤ 1:= (div_le_iff₀ hq).mpr (by linarith)
  have hb:z*(1/6-k0)=u-k0:=div_mul_cancel₀ _ hq.ne'
  have hi: (1-z)/(9+5*t)+z/6=u:=by
    rw [show (1-z)/(9+5*t)=(1-z)*k0 by unfold k0;ring]
    linarith
  obtain ⟨i,h1,x,hx,hz⟩:=Domain.unit_cover (by decide:1≤7) hv hl
  have hq':∃ j<4,∃ y:ℝ,|y|≤1 ∧ (branch j).Valid x y t:=by
    by_cases h3:k=3
    · have hv:=w.keq
      norm_num [h3] at hv
      have e:t=1:= (div_eq_iff hm.ne').mpr (by linarith)
      refine ⟨3,by decide,0,by norm_num,?_⟩
      rw [e]
      exact Jet.valid_one _ _
    have hh:4≤(k:ℝ):=by exact_mod_cast (show 4≤ k by have:=w.hk;omega)
    have htf:t≤1/2:= (div_le_iff₀ hm).mpr (by nlinarith [w.keq])
    obtain ⟨j,hj,y,hy,hy'⟩:=Domain.unit_cover (by decide:1≤3)
      (show 0≤2*t by positivity) (by linarith)
    refine ⟨j,by omega,y,hy,?_⟩
    have et:t=Domain.unitAt 6 j y:=by
      norm_num [Domain.unitAt] at hy' ⊢
      linarith
    rw [branch,if_neg (by omega),et]
    exact unit_segment j 6 (by decide) hx hy (vY x y)
  obtain ⟨j,h2,y,hy,hy'⟩:=hq'
  let a:=Pair.lift (unit_segment i 7 (by decide) hx hy (vX x y)) hx hy
  let b:=Pair.lift hy' hx hy
  let P:=inside a b
  have pe:P.1.val=u:=by
    change (1-a.val)/(9+5*b.val)+a.val/6=_
    rw [show a.val=z from hz.symm,show b.val=t from rfl]
    exact hi
  have pf:P.2.val=v:=by
    change P.1.val*b.val=v
    rw [pe,show b.val=t from rfl,hr]
  obtain ⟨d,c,g⟩:=hnear i h1 j h2
  exact solved P.1 P.2 (by rw [pe,pf];exact w) (by rw [pe,pf];linarith) (a:=d) (b:=c) g
set_option maxHeartbeats 400000 in
set_option maxRecDepth 5200 in
theorem complete (hedge:∀ i<3,∀ j<3,edge i j)
  (hnear:∀ i<7,∀ j<4,∃ a b:ℤ,run i j a b)
  (hk:3≤ k) (hn:8≤ N) (ht:6*k≤ N+10):Goal N k:=by
 let v:=1/((N:ℝ)-2)
 let u:= ((k:ℝ)-2)*v
 have hv: (8:ℝ)≤ N:=by exact_mod_cast hn
 have hu: (3:ℝ)≤ k:=by exact_mod_cast hk
 have hf:6*(k:ℝ)≤ N+10:=by exact_mod_cast ht
 have he:0< v:=div_pos (by norm_num) (by linarith)
 have ha:v ≤ u:=le_mul_of_one_le_left he.le (by linarith)
 have hs: ((N:ℝ)-2)*v=1:=mul_div_cancel₀ _ (by linarith: (N:ℝ)-2 ≠ 0)
 have hm:u≤1/6:=by
  have hq:=mul_le_mul_of_nonneg_right hf he.le
  unfold u
  linarith
 have w:Window N k u v:= ⟨hn,hk,by omega,he,he.trans_le ha,by linarith,by unfold u;ring⟩
 rcases le_total (9*u+5*v) 1 with e|e
 · exact basic w ha e hedge
 · exact central w ha hm e hnear
end Sparse.Check
end
namespace Sparse.Check
open Part06 Part06.SliceGap Part06.SliceGap.Chambers
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma f00:edge 0 0:=by decide+kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma f01:edge 0 1:=by decide+kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma f02:edge 0 2:=by decide+kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma f10:edge 1 0:=by decide+kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma f11:edge 1 1:=by decide+kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma f12:edge 1 2:=by decide+kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma f20:edge 2 0:=by decide+kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma f21:edge 2 1:=by decide+kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma f22:edge 2 2:=by decide+kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma t00:∃a b:ℤ,run 0 0 a b:=⟨0x1000019bffff9f0002873ffff10fffc33bffb02500094b402ca14ff61d3a9b3930ff27d5bbcfcf2,0x1000053c0008b4fffdb840000e2fff84ec00f51efff728c02f7bb014741598881eba4e9dbe5cdb8,by decide+kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma t01:∃a b:ℤ,run 0 1 a b:=⟨0x1000014bffff9d000357bfffe3cfffcbd3ffae95000f2740291c2ff3981aa09398fed967bb98208,0x100003ec0007c8fffd2040001a2fffa004011606fff2004028ad501ca31d9e062ab441883e20f7c,by decide+kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma t02:∃a b:ℤ,run 0 2 a b:=⟨0x1000010bffff9f0004363fffd12fffd2b3ffad070016b34026120ff10672a58552fe8697bb60d5a,0x100002fc000708fffc8ec0002a4fffb47c01339affebad4023589025cb9da2c31eae4c6f3de6260,by decide+kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma t03:∃a b:ℤ,run 0 3 a b:=⟨0x100000040000010000003fff66f0000004000001003f954000000fe7b022b44d40fd4c0c3aa34d2,0x1000000400000100000040007db0000004000000ffcd7a400000104c4b15af6ba29a0b38bd1eeb8,by decide+kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma t10:∃a b:ℤ,run 1 0 a b:=⟨0x100001bc00025b0002153ffff3afffcba3ffd4dd000804c025042ff845ca96d556fefe483bef2b6,0x100003ec0006a2fffe20c0000bafffc1d400d404fff85cc04bfc901265f5a23b6aba29273e30846,by decide+kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma t11:∃a b:ℤ,run 1 1 a b:=⟨0x1000016c0002890002b23fffe98fffd4f3ffdea3000cc9c0220b0ff7134a9b44bcfe90533bbf37c,0x100002e40005d0fffdb3c00014cfffd5ec00ecd6fff42f4048c2b0196b95ab8404b3b0223ddea9c,by decide+kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma t12:∃a b:ℤ,run 1 2 a b:=⟨0x100001340002b9000358bfffdbafffdca3ffe9230012d2c01f994ff631da9f5db8fe1281bb8f196,0x1000022c00052cfffd4dc000210fffe4d40102c0ffef2ec0469e50212ba5b47796ad1e0d3d88c08,by decide+kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma t13:∃a b:ℤ,run 1 3 a b:=⟨0x100000040000010000003fff8c100000040000010033174000000ff5f33aabd754fbd155bae33d4,0x10000004000001000000400065f0000004000000ffd8084000001041072dd2a41a94f123bc34780,by decide+kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma t20:∃a b:ℤ,run 2 0 a b:=⟨0x1000020c0004710001bbbffff5cfffe72bfff3430006f7c02194effa24329372a2fed041bc0a914,0x100002bc000522fffe72c00009affff08c00b8b6fff95a4064ba90109dc5aaf9b2b9ce6d3e02abc,by decide+kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma t21:∃a b:ℤ,run 2 1 a b:=⟨0x100001c40004c1000233bfffedeffff2740005a1000ae54020642ffa06e2979050fe3d0a3be03a4,0x100001fc00046cfffe25400010effffe8c00cbbefff5f04064391016b175b78696b2ca4abd9926c,by decide+kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma t22:∃a b:ℤ,run 2 2 a b:=⟨0x1000018c0005130002b2bfffe34ffffc3c001943000fc9c01fdb2ffa818a9b92a6fd8a3e3bb4ad6,0x100001840003eafffde0c0001a900008d400dc5efff1f4406477b01d533dc40feaab7295bd254d0,by decide+kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma t23:∃a b:ℤ,run 2 3 a b:=⟨0x100000040000010000003fffa57000000400000100297740000010017852a9cbd8f9e1523b0c3b0,0x10000004000001000000400057d0000004000000ffe0dfc0000010382b1df0d91c8e587abb29d18,by decide+kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma t30:∃a b:ℤ,run 3 0 a b:=⟨0x1000028400060d0001743ffff790001164000ca9000617c0219f4ffbc53290ef50fe9d7e3c22700,0x100001c400040afffeb44000083000150400a1fefffa2e407a5ab00f0f85b2e2ceb942a03dd3310,by decide+kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma t31:∃a b:ℤ,run 3 1 a b:=⟨0x1000023c0006730001d0bffff150001f840025a100095bc023288ffc8d42953972fddec1bbfbd46,0x1000014c00037efffe7f40000df0001dec00b0f8fff75f407bf590145cd5c24654b1961e3d50272,by decide+kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma t32:∃a b:ℤ,run 3 2 a b:=⟨0x100002140006e1000232bfffe8f0002c54004041000d5e4025888ffe239a99c260fcebd43bd270c,0x1000011400032cfffe56c00015b00024dc00be36fff432407e0d501a1a6dd1e55aa951243cbb3ec,by decide+kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma t33:∃a b:ℤ,run 3 3 a b:=⟨0x100000040000010000003fffb9100000040000010021ebc00000100adae2acf4bef76679bb1d74e,0x1000000400000100000040004e50000004000000ffe8a140000010315ff60b273286262eb9faeea,by decide+kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma t40:∃a b:ℤ,run 4 0 a b:=⟨0x1000030c00074d00013abffff8d00046f400220f00055b4024944ffd32d28f2f46fe65b43c37206,0x100000fc000344fffee9c00006f000320c008ef8fffae0408d61300db1ddba114ab888e13da1f0e,by decide+kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma t41:∃a b:ℤ,run 4 1 a b:=⟨0x100002dc0007c30001833ffff3d000588c004025000818402991affeba62940eb6fd7494bc12862,0x100000dc0002ecfffec7c0000b9000375c009b40fff88ec090acf0125badcbf148b017803d0358e,by decide+kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma t42:∃a b:ℤ,run 4 2 a b:=⟨0x100002bc0008450001cebfffed3000692400602d000b68c02fa010013a42999f0cfc34fd3be8f5a,0x1000010c0002e6fffeb8c0001210003cd400a6c4fff60ac0944cd01763cdde3ffaa6bc9fbc49e8a,by decide+kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma t43:∃a b:ℤ,run 4 3 a b:=⟨0x100000040000010000003fffc950000004000001001c0b4000001012919ab45f84f4448cbb14a20,0x1000000400000100000040004730000004000000ffef9d400000102c6b3e22875e7c1c92b8a1374,by decide+kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma t50:∃a b:ℤ,run 5 0 a b:=⟨0x100003a400084700010bbffff9f000856c0034350004bc402a000ffe752a8e1aeefe2890bc48e9a,0x100000740002beffff15c00005f00049f4007efafffb77c09e39100c7d4dc09b7cb7a379bd6ec54,by decide+kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma t51:∃a b:ℤ,run 5 1 a b:=⟨0x1000038c0008c9000144bffff5d0009adc00564d00070bc0330310009dca93e78afcfd81bc24ada,0x100000d40002aaffff03c00009d0004d7c0089a6fff98d40a2f15010a005d4ad8cae50943cb25f2,by decide+kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma t52:∃a b:ℤ,run 5 2 a b:=⟨0x1000037400095700017fbffff09000afb4007a830009cf403d581003df829ae9c2fb6315bbf8934,0x1000019c000316ffff0bc0000f3000547c0094f2fff796c0a7fa7015194de95b20a3b496bbd07c4,by decide+kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma t53:∃a b:ℤ,run 5 3 a b:=⟨0x100000040000010000003fffd770000004000001001795c000001018fea2bf4f74f054c83aee0aa,0x1000000400000100000040004230000004000000fff607c000001029224e37d9a46fd70a371289e,by decide+kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma t60:∃a b:ℤ,run 6 0 a b:=⟨-758542,930979,by decide+kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma t61:∃a b:ℤ,run 6 1 a b:=⟨0x100004440009950001123ffff77000e4740068ef00062ac03eff100243c294a242fc7866bc328da,0x1000014c0002b0ffff36400008500062b4007b7efffa64c0b33b500f1ef5dc9b0aac4211bc5cd28,by decide+kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma t62:∃a b:ℤ,run 6 2 a b:=⟨0x40000010000004000000ffffffc0000030000004000001000006c000030fffff6c0000050000444000a2f000140bffff33000fde400906f00087cc04e119006279a9d6f0efa730c3c0171b,0x4000001000001c00000b00000140000010000004000013000010400003700000bbfffffd000031c0003b4ffff53c0000d10006f5c0087f6fff8e740b9bd10132a15f36876a035b73b4e067,by decide+kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
lemma t63:∃a b:ℤ,run 6 3 a b:=⟨0x100000040000010000003fffe410000004000001001461400000101e771acd356ceb60483aa4298,0x1000000400000100000040003f70000004000000fffc144000001027670e4bebd860be8db53fce8,by decide+kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
theorem sparse {n k:ℕ}(hk:3≤ k)(hn:8≤ n)(ht:6*k≤ n+10):
  Conclusion n k∧ Conclusion n (n-k):=by
 refine complete ?_ ?_ hk hn ht
 ·intro i hi j hj
  interval_cases i<;> interval_cases j
  ·exact f00
  ·exact f01
  ·exact f02
  ·exact f10
  ·exact f11
  ·exact f12
  ·exact f20
  ·exact f21
  ·exact f22
 ·intro i hi j hj
  interval_cases i<;> interval_cases j
  ·exact t00
  ·exact t01
  ·exact t02
  ·exact t03
  ·exact t10
  ·exact t11
  ·exact t12
  ·exact t13
  ·exact t20
  ·exact t21
  ·exact t22
  ·exact t23
  ·exact t30
  ·exact t31
  ·exact t32
  ·exact t33
  ·exact t40
  ·exact t41
  ·exact t42
  ·exact t43
  ·exact t50
  ·exact t51
  ·exact t52
  ·exact t53
  ·exact t60
  ·exact t61
  ·exact t62
  ·exact t63
end Sparse.Check
end
/- The bits are the actual k-subsets in Brendan McKay's MO 506044.
   This uses the same conditioned moment normalization as the team's
   earlier SliceGap/MarkTrace proofs. For the transposition on the slice
   see also the swap argument by @koganei in #275321, which inspired
   this use of an exchange of one marked and one unmarked vertex.
   Source: https://github.com/lefttosolve2/open-math-agents/pull/275321 -/
/-! MO 506044. The constant variation used by @samuelmichelich in R4
is applied to the extremal polynomial. The factorization here needs
one average, including when a whole class weight vanishes. -/
end

theorem OMA.solution : OMA.R_mo_506044_R3_H1_R2_H2_R2.H1 := by
  intro n k hk hn range j hj
  have both : EqualSlice.Both n k := by
    by_cases mid : n ≤ 2*k+1
    · exact EqualSlice.middle n k hk hn mid
    exact Sparse.Check.sparse hk (by omega) (range.resolve_left mid)
  rcases hj with rfl | rfl
  · exact both.1
  · exact both.2
