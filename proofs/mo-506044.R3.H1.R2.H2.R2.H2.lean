import OMAReductions.R_mo_506044_R3_H1_R2_H2_R2
import Mathlib

/-!
# McKay, both orientations of every intermediate slice

Adapted from our PR #391822 using the intermediate band of #387843. The comparison interval is
closed at its upper endpoint. The proof below includes that endpoint.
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
lemma lower_score (c:ℝ) (u:ι → ℝ) {B:ι → ι → ℝ} (hB:Hollow B) {k:ℕ} (hk:2 ≤ k):
    ∃ w:Obs ι,∀ W:Finset ι,W.card=k →
      (∑ e ∈ W.powersetCard 2,w e)=score 0 c u B W:=by
  let d (i:ι):=u i/(4*((k:ℝ)-1)) + c/(8*k*((k:ℝ)-1))
  let M (i j:ι):=B i j + off (fun i j=> d i + d j) i j
  let w:=fun T:Finset ι=> 4*(∑ i ∈ T,∑ j ∈ T,B i j) + 8*(∑ i ∈ T,d i)
  have hM:Hollow M:=by
    constructor
    · intro i;simp [M,off,hB.diag]
    · intro i j
      simp only [M,off,hB.symm i j,eq_comm (a:=i) (b:=j),add_comm (d i) (d j)]
  have hw (i j:ι) (h:i ≠ j):w {i,j}=8 * M i j:=by
    simp [w,M,off,h,hB.diag,hB.symm i j]
    ring
  refine ⟨w,?_⟩
  intro W hW
  have hk': (2:ℝ) ≤ k:=by exact_mod_cast hk
  have ha: (k:ℝ) ≠ 0:=by linarith
  have hb: (k:ℝ)-1 ≠ 0:=by linarith
  rw [pairs_sum hM hw W]
  simp only [M,sum_add_distrib,fee_sum,score,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,
    L_zero,Q_zero,d,← pull_div,sum_const,nsmul_eq_mul,hW]
  field_simp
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
open Finset SliceGap OMA.S_mo_506044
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
/-!
Use compactness and homogeneity from @holoiii's optimizer argument,
as in the middle-region proof. Convert its maximum of sums into
a maximum for means.
-/
open Part06.MarkTrace Part06.MarkTrace.Cone
open Part06.MarkTrace Part06.MarkTrace.Cone
open Part06.MarkTrace Part06.MarkTrace.Cone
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
end Part06.MarkTrace
end
open Part06.MarkTrace Part06.MarkTrace.Cone
open Part06.MarkTrace Part06.MarkTrace.Cone
/-!
@LocalSymmetry first proved the sharp bound 71/124 and exhibited the witness.
https://github.com/lefttosolve2/open-math-agents/blob/60b3a7d7fe81ee6ea6829c233d0fe51953541fbb/proofs/mo-506044.R1.H2.lean#L218-L634
Use its parameter with a direct count of the four intersection fibers.
-/
/-! Boundary slices. The intersection profile from the avoidance identity
of @Jianxiang21 selects one set whenever two k-sets can differ in at most
two places. For the boundary construction see @dogaozden and @LocalSymmetry.
Source: https://github.com/lefttosolve2/open-math-agents/pull/226137
Source: https://github.com/lefttosolve2/open-math-agents/pull/193920
Source: https://github.com/lefttosolve2/open-math-agents/pull/235221 -/
namespace EqualSlice
open Part06.SliceGap
def Both (n k:ℕ):=Conclusion n k∧ Conclusion n (n-k)
def Interior:Prop:=∀n k:ℕ,4≤ k→2*k+2≤ n→ n+10<6*k→
 (n<22∨1000*k≤277*n+2200)→ Both n k
end EqualSlice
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
def roundCost(z:ℤ)(d:ℕ):ℕ:=if z.natAbs%d=0 then 0 else 1
def rat (k:ℤ)(d:ℕ):Jet:=
 let z:=k*unit
 (raw (z.tdiv d)).enlarge (roundCost z d)
lemma remainder_bound(z:ℤ){d:ℕ}(hd:0< d):
  (z.tmod d).natAbs≤ d*roundCost z d:=by
 rw[Int.natAbs_tmod,Int.natAbs_natCast,roundCost]
 split
 ·simpa using(show z.natAbs%d≤0 by omega)
 ·rw[Nat.mul_one]
  exact(Nat.mod_lt _ hd).le
theorem valid_rat (k:ℤ)(_hx:|x|≤1)(_hy:|y|≤1){d:ℕ}(hd:0< d):
  (rat k d).Valid x y ((k:ℝ)/d):=by
 let z:=k*unit
 let q:=z.tdiv d
 apply(valid_raw q x y).enlarge
 have hu:=unit_pos.ne'
 have hR:(0:ℝ)< d:=by exact_mod_cast hd
 have he:(q:ℝ)*d+((z.tmod d:ℤ):ℝ)=(k:ℝ)*unit:=by
  exact_mod_cast Int.tdiv_mul_add_tmod z d
 have hs:(unit:ℝ)*(k/d-(q:ℝ)/unit)=((z.tmod d:ℤ):ℝ)/d:=by
  apply(eq_div_iff hR.ne').mpr
  rw[mul_sub,mul_div_cancel₀ _ hu,sub_mul,mul_assoc,div_mul_cancel₀ _ hR.ne']
  linarith only[he]
 rw[hs,abs_div,abs_of_pos hR,eval_abs_z,div_le_iff₀ hR,mul_comm]
 exact_mod_cast remainder_bound z hd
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
lemma valid_zero(x y:ℝ):(0:Jet).Valid x y 0:=by
 change(num 0).Valid x y 0
 simpa only[Int.cast_zero]using valid_num 0 x y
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
theorem ps_spec (hx:|x|≤1)(hy:|y|≤1)
  (h:∀i< m,∀j< m,(B i j).Valid x y (A i j))
  (hs:∀i< m,∀j< m,A i j=A j i)(hp:ps c m B=true):
  PS m A:=
 (ps_good hx hy h hs hp).nonneg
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
def positive(d:ℕ)(a:Box):=a.ok&&Cert.pp d a.j
theorem pos {a:Pair x y hx hy}{d:ℕ}(h:positive d a.box=true):0< a.val:=by
 obtain⟨u,v⟩:=Bool.and_eq_true_iff.mp h
 exact Cert.pp_spec hx hy (a.spec u) v
end Pair
end
end Transfer
end
section
namespace Part06
open Part09.MarkTrace.Short
section
namespace MarkTrace.Short
def degree:ℕ→ℕ×ℕ×ℕ
 | 0=> (4,0,0)
 | 1=> (2,2,0)
 | 2=> (2,0,2)
 | 3=> (0,2,2)
 | 4=> (0,0,4)
 | 5=> (1,1,2)
 | 6=> (0,1,3)
 | 7=> (0,2,2)
 | 8=> (0,0,4)
 | 9=> (1,2,1)
 | 10=> (1,0,3)
 | 11=> (0,1,3)
 | 12=> (0,2,2)
 | 13=> (0,0,4)
 | 14=> (0,3,1)
 | 15=> (0,0,4)
 | 16=> (0,4,0)
 | 17=> (1,3,0)
 | 18=> (1,0,3)
 | 19=> (0,1,3)
 | 20=> (0,2,2)
 | 21=> (0,4,0)
 | 22=> (0,0,4)
 | _=> (0,0,0)
def weighted(G:ℕ→ℝ)(x y z:ℝ)(i:ℕ):ℝ:=
 G i*x^(degree i).1*y^(degree i).2.1*z^(degree i).2.2
def rate(a b c:ℝ)(i:ℕ):ℝ:=
 ((degree i).1*a+(degree i).2.1*b+(degree i).2.2*c)/4
def polar (L a b c:ℝ) (G:ℕ → ℝ) (P T:ℕ → ℝ):=
 let G':=fun i=> weighted G (4/25) (3/5) 1 i * rate a b c i
 L * denominator G' P - numerator G' P T
end MarkTrace.Short
end
section
section
namespace MarkTrace.Short
open Finset
open scoped MatrixOrder
lemma factorize {m:ℕ} {A:ℕ → ℕ → ℝ} (h:PS m A):
    ∃ y:Fin m → Fin m → ℝ,∀ i j:Fin m,(A i j+A j i)/2=∑ k,y k i*y k j:=by
  let M:Matrix (Fin m) (Fin m) ℝ:=Matrix.of fun i j=> (A i j+A j i)/2
  have hm:M.PosSemidef:=by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · ext i j
      simp [M,add_comm]
    · intro x
      have e:star x ⬝ᵥ M.mulVec x=∑ i:Fin m,∑ j:Fin m,A i j*x i*x j:=by
        simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,M,Matrix.of_apply,mul_sum]
        have l (i j:Fin m):x i * ((A i j + A j i)/2 * x j)=
            (A i j*x i*x j + A j i*x j*x i)/2:=by ring
        simp only [l,← sum_div,sum_add_distrib]
        rw [sum_comm (f:=fun i j:Fin m=> A j i*x j*x i)]
        ring
      rw [e]
      exact h x
  obtain ⟨V,rfl'⟩:=CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hm.nonneg
  refine ⟨fun k i=> V k i,fun i j=> ?_⟩
  change M i j=_
  rw [rfl']
  simp [Matrix.mul_apply]
def tri (m n:ℕ)(t:ℕ→ℝ)(i j:ℕ):=
 t (n+((min i j)*m-(min i j)*((min i j)+1)/2+max i j))
lemma triangles {m n:ℕ}{T:ℕ→ℝ}(h:PS m (tri m n T)):
  ∃y:Fin m→ Fin m→ℝ,∀i j:Fin m,tri m n T i j=∑k,y k i*y k j:=by
 obtain⟨y,a⟩:=factorize h
 refine⟨y,fun i j=> ?_⟩
 rw[←a,show tri m n T j i=tri m n T i j by simp[tri,min_comm,max_comm]]
 ring
lemma pay2 {T:ℕ → ℝ} {n:ℕ} (p:PS 2 (tri 2 n T))
  (D0 D1 D2:ℝ) (h:∀ a b:ℝ,
   0 ≤ a*a*D0+a*b*D1+b*b*D2):
   0 ≤ T (n+0)*D0+T (n+1)*D1+T (n+2)*D2:=by
 obtain ⟨v,hv⟩:=triangles p
 have b:=sum_nonneg (s:=(univ:Finset (Fin 2))) (fun i _=> h (v i 0) (v i 1))
 simp only [sum_add_distrib,← sum_mul,← hv] at b
 exact b
lemma pay3 {T:ℕ → ℝ} {n:ℕ} (p:PS 3 (tri 3 n T))
  (D0 D1 D2 D3 D4 D5:ℝ) (h:∀ a b c:ℝ,
   0 ≤ a*a*D0+a*b*D1+a*c*D2+b*b*D3+b*c*D4+c*c*D5):
   0 ≤ T (n+0)*D0+T (n+1)*D1+T (n+2)*D2+T (n+3)*D3+T (n+4)*D4+T (n+5)*D5:=by
 obtain ⟨v,hv⟩:=triangles p
 have b:=sum_nonneg (s:=(univ:Finset (Fin 3))) (fun i _=> h (v i 0) (v i 1) (v i 2))
 simp only [sum_add_distrib,← sum_mul,← hv] at b
 exact b
lemma pay4 {T:ℕ → ℝ} {n:ℕ} (p:PS 4 (tri 4 n T))
  (D0 D1 D2 D3 D4 D5 D6 D7 D8 D9:ℝ) (h:∀ a b c d:ℝ,
   0 ≤ a*a*D0+a*b*D1+a*c*D2+a*d*D3+b*b*D4+b*c*D5+b*d*D6+c*c*D7+c*d*D8+d*d*D9):
   0 ≤ T (n+0)*D0+T (n+1)*D1+T (n+2)*D2+T (n+3)*D3+T (n+4)*D4+T (n+5)*D5+T (n+6)*D6+T (n+7)*D7+T (n+8)*D8+T (n+9)*D9:=by
 obtain ⟨v,hv⟩:=triangles p
 have b:=sum_nonneg (s:=(univ:Finset (Fin 4))) (fun i _=> h (v i 0) (v i 1) (v i 2) (v i 3))
 simp only [sum_add_distrib,← sum_mul,← hv] at b
 exact b
lemma pay5 {T:ℕ → ℝ} {n:ℕ} (p:PS 5 (tri 5 n T))
  (D0 D1 D2 D3 D4 D5 D6 D7 D8 D9 D10 D11 D12 D13 D14:ℝ) (h:∀ a b c d e:ℝ,
   0 ≤ a*a*D0+a*b*D1+a*c*D2+a*d*D3+a*e*D4+b*b*D5+b*c*D6+b*d*D7+b*e*D8+c*c*D9+c*d*D10+c*e*D11+d*d*D12+d*e*D13+e*e*D14):
   0 ≤ T (n+0)*D0+T (n+1)*D1+T (n+2)*D2+T (n+3)*D3+T (n+4)*D4+T (n+5)*D5+T (n+6)*D6+T (n+7)*D7+T (n+8)*D8+T (n+9)*D9+T (n+10)*D10+T (n+11)*D11+T (n+12)*D12+T (n+13)*D13+T (n+14)*D14:=by
 obtain ⟨v,hv⟩:=triangles p
 have b:=sum_nonneg (s:=(univ:Finset (Fin 5))) (fun i _=> h (v i 0) (v i 1) (v i 2) (v i 3) (v i 4))
 simp only [sum_add_distrib,← sum_mul,← hv] at b
 exact b
end MarkTrace.Short
end
end
section
section
namespace MarkTrace
open Finset
structure Local where
 c:ℝ
 u:ℝ
 V:ℝ
 t:ℝ
 W:ℝ
 D:ℝ
namespace Local
def Valid(X:Local):Prop:=
 0≤ X.D∧∀x y:ℝ,0≤ x^2*X.V+2*x*y*X.t+y^2*X.W
def shift(X:Local)(a b:ℝ):Local:=
 ⟨X.c,X.u+a*X.c,X.V,X.t+b*X.V,X.W+2*b*X.t+b^2*X.V,X.D⟩
variable {X:Local}
lemma Valid.shift (h:X.Valid)(a b:ℝ):(X.shift a b).Valid:=by
 refine⟨h.1,?_⟩
 intro x y
 dsimp only[Local.shift]
 convert h.2 (x+b*y) y using 1
 ring
lemma Valid.left(h:X.Valid):0≤ X.V:=by simpa using h.2 1 0
lemma Valid.right(h:X.Valid):0≤ X.W:=by simpa using h.2 0 1
lemma Valid.det (h:X.Valid):0≤ X.V*X.W-X.t^2:=by
  rcases h.left.eq_or_lt with hV | hV
  · have e:=h.2 (-(X.W+1)) X.t
    rw[← hV] at e ⊢
    linarith[mul_nonneg (sq_nonneg X.t) h.right,sq_nonneg X.t]
  · apply nonneg_of_mul_nonneg_right _ hV
    linarith only[h.2 (-X.t) X.V]
end Local
namespace Field
variable {ι:Type*} [Fintype ι] (F:Field ι)
def atSite(i:ι):Local:=
 ⟨F.c,F.u i,F.U-n ι/(n ι-1)*F.u i^2,
  F.v i,F.R i,F.S-2*(n ι-2)/(n ι-3)*F.R i⟩
lemma atSite_gram (hn:3 < n ι) (i:ι) (x y:ℝ):
  0 ≤ x^2 * (F.atSite i).V + 2*x*y * (F.atSite i).t + y^2 * (F.atSite i).W:=by
 classical
 let d:=x*F.u i/(n ι - 1)
 let A (j:ι):=(x * F.u j + y * F.B i j + d)^2
 have e:(∑ j,A j)=x^2*F.U + 2*x*y*F.v i + y^2*F.R i + n ι*d^2:=by
  have q (j):A j=x^2*F.u j^2 + 2*x*y*(F.B i j*F.u j) + y^2*F.B i j^2 +
    2*d*x*F.u j + 2*d*y*F.B i j + d^2:=by dsimp only [A];ring
  simp only [q,sum_add_distrib,← mul_sum,F.zero,F.center,sum_const,card_univ,nsmul_eq_mul]
  unfold U v R n
  ring
 have hi:=single_le_sum (f:=A) (fun _ _=> sq_nonneg _) (mem_univ i)
 rw [e] at hi
 change (x*F.u i + y*F.B i i + d)^2 ≤ _ at hi
 rw [F.Bdiag] at hi
 dsimp only [atSite]
 have nz:n ι - 1 ≠ 0:=by linarith
 have q:n ι*d^2 - (x*F.u i+y*0+d)^2=
   -(x^2*(n ι/(n ι-1)*F.u i^2)):=by
  unfold d
  field_simp
  ring
 linarith only [hi,q]
end Field
end MarkTrace
end
section
namespace MarkTrace
open Finset
variable {ι:Type*} [Fintype ι]
lemma omit_row (A:ι → ι → ℝ) (h:∀ i j,0 ≤ A i j) (i:ι)
  (hd:A i i=0) (hs:∀ j,A j i=A i j):
  (∑ j,A j j) + 2*(∑ j,A i j) ≤ ∑ j,∑ k,A j k:=by
 classical
 have z:(∑ j,(A j j + A i j)) ≤ ∑ j ∈ univ.erase i,∑ k,A j k:=by
  rw [← sum_erase_add _ _ (mem_univ i),hd,add_zero,add_zero]
  apply sum_le_sum
  intro j hj
  rw [← sum_erase_add _ _ (mem_univ i),hs]
  exact add_le_add_left (single_le_sum (f:=A j) (fun k _=> h j k) hj) _
 rw [sum_add_distrib] at z
 rw [← sum_erase_add _ (fun j=> ∑ k,A j k) (mem_univ i)]
 linarith only [z]
namespace Field
variable (F:Field ι)
lemma atSite_rem (hn:3< n ι)(i:ι):
  0≤ F.S-2*(n ι-2)/(n ι-3)*F.R i:=by
 let m:=n ι-3
 let A (j k):=(m*F.B j k+F.B i j+F.B i k)^2
 have g:(∑j,∑k,F.B i k*F.B j k)=0:=by
  rw[sum_comm]
  simp only[← mul_sum,F.col,mul_zero,sum_const_zero]
 have s:(∑j,∑k,A j k)=m^2*F.S+2*n ι*F.R i:=by
  have q (j k):A j k=m^2*F.B j k^2+
    2*m*F.B i j*F.B j k+2*m*(F.B i k*F.B j k)+
    F.B i j^2+F.B i k^2+2*F.B i j*F.B i k:=by unfold A;ring
  simp only[q,sum_add_distrib,← mul_sum,F.center,mul_zero,sum_const_zero,sum_const,
   card_univ,nsmul_eq_mul,g]
  unfold S R n
  ring
 have d:(∑j,A j j)=4*F.R i:=by
  unfold R
  rw[mul_sum]
  apply sum_congr rfl
  intro j _
  unfold A
  rw[F.Bdiag]
  ring
 have l:(∑j,A i j)= (m+1)^2*F.R i:=by
  unfold R
  rw[mul_sum]
  apply sum_congr rfl
  intro j _
  unfold A
  rw[F.Bdiag]
  ring
 have z:=omit_row A (fun _ _=> sq_nonneg _) i (by simp[A,F.Bdiag])
  (by intro j;unfold A;rw[F.Bsym i j,F.Bdiag];ring)
 rw[s,d,l] at z
 have hm:0< m:=sub_pos.mpr hn
 have e:0≤ m*(m*F.S-2*(n ι-2)*F.R i):=by
  unfold m at z ⊢
  linarith only[z]
 have e':=nonneg_of_mul_nonneg_right e hm
 rw[div_mul_eq_mul_div,sub_nonneg,div_le_iff₀ hm,mul_comm F.S]
 exact sub_nonneg.mp e'
end Field
end MarkTrace
end
section
namespace MarkTrace.Short
open Finset
variable {T:ℕ → ℝ} {z:ℝ} {X:Local}
structure Inside (T:ℕ→ℝ):Prop where
 a:PS 4 (tri 4 40 T)
 b:PS 3 (tri 3 50 T)
 c:0≤ T 56
 d:0≤ T 57
 e:0≤ T 58
 f:0≤ T 59
 g:0≤ T 60
structure Outside (T:ℕ→ℝ):Prop where
 a:PS 7 (tri 7 61 T)
 b:PS 4 (tri 4 89 T)
 c:0≤ T 99
 d:PS 2 (tri 2 100 T)
 e:PS 2 (tri 2 103 T)
 f:PS 2 (tri 2 106 T)
 g:PS 2 (tri 2 109 T)
 h:0≤ T 112
def coords (X:Local):ℕ→ℝ
 | 0=> X.c^2
 | 1=> X.c*X.u
 | 2=> X.u^2
 | 3=> X.V
 | 4=> X.t
 | 5=> X.W
 | 6=> X.D
 | _=> 0
def line2 (T:ℕ→ℝ)(i:ℕ)(x y z:ℝ):=T i*x+T (i+1)*(2*y)+T (i+2)*z
def inactive(T X:ℕ→ℝ)(z:ℝ):=
 (T 40*(X 1*X 1)+T 41*(2*X 1*X 2)+T 42*(2*X 1*X 4)+T 43*(2*X 1*X 5)+
  T 44*(X 2*X 2)+T 45*(2*X 2*X 4)+T 46*(2*X 2*X 5)+T 47*(X 4*X 4)+
  T 48*(2*X 4*X 5)+T 49*(X 5*X 5))+
 (T 50*(X 0*X 5)+T 51*(2*X 1*X 4)+T 52*(2*X 1*X 5)+T 53*(X 2*X 3)+
  T 54*(2*X 2*X 4)+T 55*(X 2*X 5))+
 T 56*(X 3*X 5-X 4^2)+T 57*(X 2*X 6)+T 58*(X 2*z)+T 59*(X 5*X 6)+T 60*(X 5*z)
def active (T X:ℕ → ℝ) (z:ℝ):=
 (T 89*(X 0*X 3)+T 90*(2*X 0*X 4)+T 91*(2*X 1*X 3)+T 92*(2*X 1*X 4)+
  T 93*(X 0*X 5)+T 94*(2*X 1*X 4)+T 95*(2*X 1*X 5)+T 96*(X 2*X 3)+
  T 97*(2*X 2*X 4)+T 98*(X 2*X 5))+
 T 99*(X 3*X 5-X 4^2)+line2 T 100 (X 0) (X 1) (X 2)*X 6+
 line2 T 103 (X 0) (X 1) (X 2)*z+line2 T 106 (X 3) (X 4) (X 5)*X 6+
 line2 T 109 (X 3) (X 4) (X 5)*z+T 112*(X 6*z)
lemma inactive_pos (h:Inside T) (hx:X.Valid) (hz:0 ≤ z):
    0 ≤ inactive T (coords X) z:=by
  unfold inactive
  refine add_nonneg ?_ (mul_nonneg h.g (mul_nonneg hx.right hz))
  refine add_nonneg ?_ (mul_nonneg h.f (mul_nonneg hx.right hx.1))
  refine add_nonneg ?_ (mul_nonneg h.e (mul_nonneg (sq_nonneg X.u) hz))
  refine add_nonneg ?_ (mul_nonneg h.d (mul_nonneg (sq_nonneg X.u) hx.1))
  refine add_nonneg ?_ (mul_nonneg h.c hx.det)
  apply add_nonneg
  · apply pay4 h.a
    intro a b c d
    apply le_trans (sq_nonneg (a*coords X 1+b*coords X 2+c*coords X 4+d*coords X 5))
    exact le_of_eq (by ring)
  · apply pay3 h.b
    intro a b c
    apply le_trans (hx.2 (b*X.u) (a*X.c+c*X.u))
    exact le_of_eq (by simp only [coords];ring)
lemma line2_sq (i:ℕ) (h:PS 2 (tri 2 i T)) (x y:ℝ):
  0 ≤ line2 T i (x^2) (x*y) (y^2):=by
 apply pay2 h
 intro a b
 apply le_trans (sq_nonneg (a*x+b*y))
 exact le_of_eq (by ring)
lemma line2_gram (i:ℕ)(h:PS 2 (tri 2 i T))(hx:X.Valid):
  0≤ line2 T i X.V X.t X.W:=by
 apply pay2 h
 intro a b
 apply le_trans (hx.2 a b)
 exact le_of_eq (by ring)
lemma active_pos (h:Outside T) (hx:X.Valid) (hz:0 ≤ z):
  0 ≤ active T (coords X) z:=by
 unfold active
 refine add_nonneg ?_ (mul_nonneg h.h (mul_nonneg hx.1 hz))
 refine add_nonneg ?_ (mul_nonneg (line2_gram 109 h.g hx) hz)
 refine add_nonneg ?_ (mul_nonneg (line2_gram 106 h.f hx) hx.1)
 refine add_nonneg ?_ (mul_nonneg (line2_sq 103 h.e X.c X.u) hz)
 refine add_nonneg ?_ (mul_nonneg (line2_sq 100 h.d X.c X.u) hx.1)
 refine add_nonneg ?_ (mul_nonneg h.c hx.det)
 apply pay4 h.b
 intro a b c d
 apply le_trans (hx.2 (a*X.c+c*X.u) (b*X.c+d*X.u))
 exact le_of_eq (by simp only [coords];ring)
def jump3(T:ℕ→ℝ)(x y z:ℝ):=
 T 113*(x*x)+T 114*(2*x*y)+T 115*(2*x*z)+T 116*(y*y)+T 117*(2*y*z)+T 118*(z*z)
def jump(T:ℕ→ℝ)(s x y z:ℝ):=
 (if s=0 then 1 else s)*jump3 T x y z+s*(T 119*(x*y)+T 120*(x*z)+T 121*(y*z))
def JumpOK (T:ℕ→ℝ)(s:ℝ):Prop:=
 s=0∨(PS 3 (tri 3 113 T)∧0≤ T 119∧0≤ T 120∧0≤ T 121)
end MarkTrace.Short
end
end
section
section
namespace MarkTrace.Short
open Finset
open Cone
def col (h:ℝ)(G:ℕ→ℝ):ℕ→ℝ
 | 0=> G 0
 | 1=> (2)*G 1
 | 2=> (2)*G 2
 | 3=> G 16
 | 4=> (2)*G 3
 | 5=> G 4
 | 6=> G 1
 | 7=> (2)*G 17
 | 8=> (2)*G 9
 | 9=> (2)*G 5
 | 10=> (-h)*G 16+G 21
 | 11=> (2)*G 14
 | 12=> (-2*h)*G 3+(2)*G 7
 | 13=> G 12
 | 14=> (2)*G 6
 | 15=> (-h)*G 4+G 8
 | 16=> ((h-1)*(2*h-1))*G 2
 | 17=> (2*(h-1)*(2*h-1))*G 9
 | 18=> (4*(h-1)*(2*h-1))*G 5
 | 19=> (2*(h-1)*(2*h-1))*G 10
 | 20=> (2*(h-1)*(2*h-1))*G 18
 | 21=> (3*h^2-3*h+1)*G 16+(h-1)*G 21
 | 22=> (4*(h-1)^2)*G 14
 | 23=> (2*h^2)*G 3+(2*(h-1))*G 7+(2*(h-1)*(2*h-1))*G 12
 | 24=> (-2*h^2)*G 3+(-4*h*(h-1))*G 7+(2*(h-1)*(2*h-1))*G 20
 | 25=> (2*(h^2-3*h+1))*G 7+(2*h*(2*h-1))*G 12+(2*h^2)*G 20
 | 26=> (2*h^2)*G 7+(-2*h^2)*G 12+(2*(h^2-3*h+1))*G 20
 | 27=> (-4*h*(h-1))*G 6+(4*(h-1)*(2*h-1))*G 11
 | 28=> (4*h*(h-1))*G 6+(4*(h-1)*(2*h-1))*G 19
 | 29=> (h^2)*G 4+(h-1)*G 8+((h-1)*(2*h-1))*G 13
 | 30=> (-2*h^2)*G 4+(-4*h*(h-1))*G 8+(2*(h-1)*(2*h-1))*G 15
 | 31=> (h^2)*G 4+(2*h*(h-1))*G 8+((h-1)*(2*h-1))*G 22
 | 32=> (-3*(3*h-1)*(6*h^2-6*h+1))*G 3+(6*(h-1)*(2*h-1)*(4*h-1))*G 7+(-12*h^2*(3*h-1))*G 12+(-6*h*(8*h^2-5*h+1))*G 20
 | 33=> (-6*h^2*(3*h-1))*G 3+(6*(2*h-1)*(8*h^2-5*h+1))*G 7+(-6*(22*h^3-26*h^2+9*h-1))*G 12+(-6*h*(16*h^2-15*h+3))*G 20
 | 34=> (-12*h^2*(5*h-2))*G 6+(6*(3*h-1)*(4*h-1))*G 11+(12*h*(3*h-1))*G 19
 | 35=> (-12*(25*h^3-27*h^2+9*h-1))*G 6+(-12*h*(3*h-1))*G 11+(-12*(3*h-1)^2)*G 19
 | 36=> (-3*h^3)*G 4+(-3*(12*h^3-20*h^2+8*h-1))*G 8+(-3*h*(3*h-1)*(4*h-1))*G 13+(-18*h^2*(3*h-1))*G 15+(-3*(3*h-1)*(4*h-1))*G 22
 | 37=> (-6*h^3)*G 4+(-6*h^2*(12*h-5))*G 8+(6*h^2*(3*h-1))*G 13+(-6*(3*h-1)*(h^2-4*h+1))*G 15+(6*h*(3*h-1))*G 22
 | 38=> (3*(292*h^4-306*h^3+115*h^2-18*h+1))*G 4+(-12*(198*h^4-221*h^3+92*h^2-16*h+1))*G 8+(24*h^2*(4*h-1)*(5*h-1))*G 13+(24*h*(5*h-1)*(10*h^2-5*h+1))*G 15+(6*(144*h^4-154*h^3+71*h^2-14*h+1))*G 22
 | 39=> (12*h^2*(4*h-1)*(5*h-1))*G 4+(-12*(270*h^4-277*h^3+100*h^2-16*h+1))*G 8+(6*(4*h-1)*(82*h^3-63*h^2+14*h-1))*G 13+(24*h*(142*h^3-125*h^2+34*h-3))*G 15+(6*(288*h^4-266*h^3+87*h^2-14*h+1))*G 22
 | _=> 0
def symM (T:ℕ→ℝ):ℕ→ℝ
 | 9=> (T 25+T 26)/2
 | j=> if j<9 then T (16+j) else T (17+j)
def triM (T:ℕ→ℝ)(z:ℝ)(i:ℕ):ℝ:=(T (32+2*i)+z*T (33+2*i))/3
structure Gram (T:ℕ→ℝ):Prop where
 first:PS 3 (tri 3 0 T)
 line:PS 4 (tri 4 6 T)
 pair:PS 5 (tri 5 0 (symM T))
 minus:0≤(T 25-T 26)/2
 triangle:PS 2 (tri 2 0 (triM T 2))
 hook:PS 2 (tri 2 0 (triM T (-1)))
 full:0≤(T 38+2*T 39)/3
 crossed:0≤(T 38-T 39)/3
variable {h:ℝ} {G T:ℕ → ℝ}
set_option maxHeartbeats 3200000 in
lemma rayA {N:ℝ}(h:ℝ)(hg:Positive G N)(a b c:ℝ):
  0≤ a*a*(col h G 0)+a*b*(col h G 1)+a*c*(col h G 2)+b*b*(col h G 3)+b*c*(col h G 4)+c*c*(col h G 5):=by
 apply le_trans (hg.zero a b c)
 apply le_of_eq
 simp only[col,m0]
 grind only
set_option maxHeartbeats 3200000 in
lemma rayB (hh:0 < h) (hg:Positive G (1/h)) (a b c d:ℝ):
  0 ≤ a*a*(col h G 6)+a*b*(col h G 7)+a*c*(col h G 8)+a*d*(col h G 9)+b*b*(col h G 10)+b*c*(col h G 11)+b*d*(col h G 12)+c*c*(col h G 13)+c*d*(col h G 14)+d*d*(col h G 15):=by
 apply le_trans (mul_nonneg (pow_nonneg hh.le 1) (hg.one a b c d))
 apply le_of_eq
 simp only [col,s1,m0,m1]
 have eq:h * (1/h)=1:=by field_simp
 grind only
set_option maxHeartbeats 3200000 in
lemma rayD (hh:0 < h) (hg:Positive G (1/h)) (a b c d e:ℝ):
  0 ≤ a*a*(col h G 16)+a*b*(col h G 17)+a*c*(col h G 18)+a*d*(col h G 19)+a*e*(col h G 20)+b*b*(col h G 21)+b*c*(col h G 22)+b*d*(col h G 23)+b*e*(col h G 24)+c*c*(col h G 25 + col h G 26)+c*d*(col h G 27)+c*e*(col h G 28)+d*d*(col h G 29)+d*e*(col h G 30)+e*e*(col h G 31):=by
 apply le_trans (mul_nonneg (pow_nonneg hh.le 2) (hg.pair a b c d e))
 apply le_of_eq
 simp only [col,s2,m0,m1,m2]
 have eq:h * (1/h)=1:=by field_simp
 grind only
set_option maxHeartbeats 3200000 in
lemma rayE (hh:0 < h) (hg:Positive G (1/h)):
  0 ≤ col h G 25 - col h G 26:=by
 apply le_trans (mul_nonneg (pow_nonneg hh.le 2) (hg.difference))
 apply le_of_eq
 simp only [col,t2,m0,m1,m2]
 have eq:h * (1/h)=1:=by field_simp
 grind only
set_option maxHeartbeats 3200000 in
lemma rayF (hh:0 < h) (hg:Positive G (1/h)) (a b:ℝ):
  0 ≤ a*a*(col h G 32+col h G 33)+a*b*(col h G 34+col h G 35)+b*b*(col h G 36+col h G 37):=by
 apply le_trans (mul_nonneg (pow_nonneg hh.le 3) (hg.triple a b))
 apply le_of_eq
 simp only [col,s3,m0,m1,m2,m3]
 have eq:h * (1/h)=1:=by field_simp
 grind only
set_option maxHeartbeats 3200000 in
lemma rayH (hh:0 < h) (hg:Positive G (1/h)) (a b:ℝ):
  0 ≤ a*a*(2*col h G 32-col h G 33)+a*b*(2*col h G 34-col h G 35)+b*b*(2*col h G 36-col h G 37):=by
 apply le_trans (mul_nonneg (pow_nonneg hh.le 3) (hg.rooted a b))
 apply le_of_eq
 simp only [col,t3,m0,m1,m2,m3]
 have eq:h * (1/h)=1:=by field_simp
 grind only
set_option maxHeartbeats 3200000 in
lemma rayJ (hh:0 < h) (hg:Positive G (1/h)):
  0 ≤ col h G 38+col h G 39:=by
 apply le_trans (mul_nonneg (pow_nonneg hh.le 4) (hg.four))
 apply le_of_eq
 simp only [col,s4,m0,m1,m2,m3,m4]
 have eq:h * (1/h)=1:=by field_simp
 grind only
set_option maxHeartbeats 3200000 in
lemma rayK (hh:0 < h) (hg:Positive G (1/h)):
  0≤2*col h G 38-col h G 39:=by
 apply le_trans (mul_nonneg (pow_nonneg hh.le 4) (hg.cyclic))
 apply le_of_eq
 simp only [col,t4,m0,m1,m2,m3,m4]
 have eq:h * (1/h)=1:=by field_simp
 grind only
set_option maxHeartbeats 4300000 in
theorem gram_pos (hh:0 < h) (hg:Positive G (1/h)) (hm:Gram T):
  0 ≤ ∑ i ∈ range 40,T i * col h G i:=by
 let C:=col h G
 have A:=pay3 hm.first (C 0) (C 1) (C 2) (C 3) (C 4) (C 5) (rayA h hg)
 have B:=pay4 hm.line (C 6) (C 7) (C 8) (C 9) (C 10) (C 11) (C 12) (C 13) (C 14) (C 15) (rayB hh hg)
 have D:=pay5 hm.pair (C 16) (C 17) (C 18) (C 19) (C 20) (C 21) (C 22) (C 23) (C 24) (C 25 + C 26) (C 27) (C 28) (C 29) (C 30) (C 31) (rayD hh hg)
 have E:=mul_nonneg hm.minus (rayE hh hg)
 have F:=pay2 hm.triangle (C 32+C 33) (C 34+C 35) (C 36+C 37) (rayF hh hg)
 have H:=pay2 hm.hook (2*C 32-C 33) (2*C 34-C 35) (2*C 36-C 37) (rayH hh hg)
 have J:=mul_nonneg hm.full (rayJ hh hg)
 have K:=mul_nonneg hm.crossed (rayK hh hg)
 change 0 ≤ ∑ i ∈ range 40,T i * C i
 change 0 ≤ _*(C 25-C 26) at E
 change 0 ≤ _*(C 38+C 39) at J
 change 0 ≤ _*(2*C 38-C 39) at K
 norm_num [symM,triM] at A B D F H
 norm_num [sum_range_succ]
 linear_combination A+B+D+E+F+H+J+K
end MarkTrace.Short
end
end
section
section
namespace MarkTrace
open Finset Short SliceMoments
variable {ι:Type*} [Fintype ι]
namespace Field
variable (F:Field ι)
def resize(x y z:ℝ):Field ι where
 c:=x*F.c
 u:=fun i=> y*F.u i
 B:=fun i j=> z*F.B i j
 zero:=by rw[←mul_sum,F.zero,mul_zero]
 hollow:=⟨fun i=> by rw[F.Bdiag,mul_zero],fun i j=> by rw[F.Bsym i]⟩
 center i:=by rw[←mul_sum,F.center,mul_zero]
lemma size_U(x y z:ℝ):(F.resize x y z).U=y^2*F.U:=by
 simp only[resize,U,mul_pow,←mul_sum]
lemma size_R(x y z:ℝ)(i):(F.resize x y z).R i=z^2*F.R i:=by
 simp only[resize,R,mul_pow,←mul_sum]
lemma size_S(x y z:ℝ):(F.resize x y z).S=z^2*F.S:=by
 simp only[S,F.size_R,←mul_sum]
lemma size_v(x y z:ℝ)(i):(F.resize x y z).v i=y*z*F.v i:=by
 unfold v
 rw[mul_sum]
 apply sum_congr rfl
 intro j _
 dsimp only[resize]
 ring
lemma size_g(x y z:ℝ)(i j):(F.resize x y z).g i j=z^2*F.g i j:=by
 unfold g
 rw[mul_sum]
 apply sum_congr rfl
 intro k _
 dsimp only[resize]
 ring
set_option maxHeartbeats 1500000 in
lemma size_graph (x y z:ℝ):(F.resize x y z).graph=weighted F.graph x y z:=by
  funext i
  by_cases h:i≤22
  · interval_cases i <;>
      simp only [weighted,degree,graph,F.size_R,F.size_S,F.size_g,F.size_v,F.size_U]
    all_goals try dsimp only [resize]
    all_goals try simp only [mul_sum,sum_mul]
    all_goals repeat' (apply sum_congr rfl;intro _ _)
    all_goals ring
  · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 23 ≤ i by omega)
    rw [add_comm 23 j]
    simp [weighted,graph]
lemma ratios {N:ℕ} (f:Field (Fin N)) (hn:8 ≤ N):
  Cone.Positive (weighted f.graph 1 (3/5) 1) (1/(1/(N:ℝ))):=by
 have e:(8:ℝ) ≤ n (Fin N):=by
  simp only [n,Fintype.card_fin]
  exact_mod_cast hn
 rw [← size_graph]
 simpa only [one_div,inv_inv,n,Fintype.card_fin] using
  (f.resize 1 (3/5) 1).cone_positive e
end Field
end MarkTrace
section
namespace MarkTrace.Short
open Finset
def price (T:ℕ→ℝ)(h:ℝ):ℕ→ℝ
 | 0=> T 0
 | 1=> (2)*T 1+T 6
 | 2=> (2)*T 2+((h-1)*(2*h-1))*T 16
 | 3=> (2)*T 4+(-2*h)*T 12+(2*h^2)*T 23+(-2*h^2)*T 24+(-3*(3*h-1)*(6*h^2-6*h+1))*T 32+(-6*h^2*(3*h-1))*T 33
 | 4=> T 5+(-h)*T 15+(h^2)*T 29+(-2*h^2)*T 30+(h^2)*T 31+(-3*h^3)*T 36+(-6*h^3)*T 37+(3*(292*h^4-306*h^3+115*h^2-18*h+1))*T 38+(12*h^2*(4*h-1)*(5*h-1))*T 39
 | 5=> (2)*T 9+(4*(h-1)*(2*h-1))*T 18
 | 6=> (2)*T 14+(-4*h*(h-1))*T 27+(4*h*(h-1))*T 28+(-12*h^2*(5*h-2))*T 34+(-12*(25*h^3-27*h^2+9*h-1))*T 35
 | 7=> (2)*T 12+(2*(h-1))*T 23+(-4*h*(h-1))*T 24+(2*(h^2-3*h+1))*T 25+(2*h^2)*T 26+(6*(h-1)*(2*h-1)*(4*h-1))*T 32+(6*(2*h-1)*(8*h^2-5*h+1))*T 33
 | 8=> T 15+(h-1)*T 29+(-4*h*(h-1))*T 30+(2*h*(h-1))*T 31+(-3*(12*h^3-20*h^2+8*h-1))*T 36+(-6*h^2*(12*h-5))*T 37+(-12*(198*h^4-221*h^3+92*h^2-16*h+1))*T 38+(-12*(270*h^4-277*h^3+100*h^2-16*h+1))*T 39
 | 9=> (2)*T 8+(2*(h-1)*(2*h-1))*T 17
 | 10=> (2*(h-1)*(2*h-1))*T 19
 | 11=> (4*(h-1)*(2*h-1))*T 27+(6*(3*h-1)*(4*h-1))*T 34+(-12*h*(3*h-1))*T 35
 | 12=> T 13+(2*(h-1)*(2*h-1))*T 23+(2*h*(2*h-1))*T 25+(-2*h^2)*T 26+(-12*h^2*(3*h-1))*T 32+(-6*(22*h^3-26*h^2+9*h-1))*T 33
 | 13=> ((h-1)*(2*h-1))*T 29+(-3*h*(3*h-1)*(4*h-1))*T 36+(6*h^2*(3*h-1))*T 37+(24*h^2*(4*h-1)*(5*h-1))*T 38+(6*(4*h-1)*(82*h^3-63*h^2+14*h-1))*T 39
 | 14=> (2)*T 11+(4*(h-1)^2)*T 22
 | 15=> (2*(h-1)*(2*h-1))*T 30+(-18*h^2*(3*h-1))*T 36+(-6*(3*h-1)*(h^2-4*h+1))*T 37+(24*h*(5*h-1)*(10*h^2-5*h+1))*T 38+(24*h*(142*h^3-125*h^2+34*h-3))*T 39
 | 16=> T 3+(-h)*T 10+(3*h^2-3*h+1)*T 21
 | 17=> (2)*T 7
 | 18=> (2*(h-1)*(2*h-1))*T 20
 | 19=> (4*(h-1)*(2*h-1))*T 28+(12*h*(3*h-1))*T 34+(-12*(3*h-1)^2)*T 35
 | 20=> (2*(h-1)*(2*h-1))*T 24+(2*h^2)*T 25+(2*(h^2-3*h+1))*T 26+(-6*h*(8*h^2-5*h+1))*T 32+(-6*h*(16*h^2-15*h+3))*T 33
 | 21=> T 10+(h-1)*T 21
 | 22=> ((h-1)*(2*h-1))*T 31+(-3*(3*h-1)*(4*h-1))*T 36+(6*h*(3*h-1))*T 37+(6*(144*h^4-154*h^3+71*h^2-14*h+1))*T 38+(6*(288*h^4-266*h^3+87*h^2-14*h+1))*T 39
 | _=> 0
set_option maxHeartbeats 4800000 in
lemma price_eq(T G:ℕ→ℝ)(h:ℝ):
  (∑i∈range 23,price T h i*G i)=∑i∈range 40,T i*col h G i:=by
 simp only[sum_range_succ,sum_range_zero,zero_add]
 delta price col
 try dsimp only
 grind only
def fund (L:ℝ)(P T:ℕ→ℝ):ℕ→ℝ
 | 0=> L*P 0^2-P 0
 | 1=> 2*L*P 0*P 1-6*P 1
 | 2=> 4*L*P 0*P 2-12*P 2
 | 3=> 4*L*P 1*P 2-12*P 3
 | 4=> 4*L*P 2^2-12*P 4
 | 5=> 96*T 2
 | 6=> 192*T 3
 | 7=>-24*(4*P 2-6*P 3)
 | 8=>-48*(4*P 3-6*P 4)
 | 9=>-24*P 2
 | 10=>-32*P 3
 | 11=> 192*T 3
 | 12=>-48*P 3
 | 13=>-48*P 4
 | 14=> 48*T 2
 | 15=>-384*(P 3-P 4)
 | 16=> L*P 1^2-3*P 2
 | 17=> 8*T 1
 | 18=>-64*(P 2-P 3)
 | 19=>-32*(12*T 3-8*T 2)
 | 20=>-96*(P 2-P 3)
 | 21=>-4*P 1+6*P 2
 | 22=>-8*(16*P 2-48*P 3+36*P 4)
 | _=> 0
def debit(L a b c:ℝ)(P T:ℕ→ℝ)(i:ℕ):ℝ:=
 (4/25)^(degree i).1*rate a b c i*fund L P T i
set_option maxHeartbeats 2700000 in
lemma debit_eq (L a b c:ℝ)(P T G:ℕ→ℝ):
  (∑i∈range 23,debit L a b c P T i*weighted G 1 (3/5) 1 i)=
   polar L a b c G P T:=by
 simp only[sum_range_succ,sum_range_zero,zero_add]
 delta debit fund weighted degree polar numerator denominator
 try dsimp only
 grind only
end MarkTrace.Short
end
end
end
section
section
namespace MarkTrace.Short
open Finset
def pivot (h V:ℝ)(Z T:ℕ→ℝ):ℕ→ℝ
 | 0=> (Z 0)
 | 1=> (Z 1-(1)*T 6)/2
 | 2=> (Z 2-((h-1)*(2*h-1))*T 16)/2
 | 3=> (Z 16-(-h)*T 10-(3*h^2-3*h+1)*T 21)
 | 4=> (Z 3-(-2*h)*T 12-(2*h^2)*T 23-(-2*h^2)*T 24-(-3*(3*h-1)*(6*h^2-6*h+1))*T 32-(-6*h^2*(3*h-1))*T 33)/2
 | 5=> (Z 4-(-h)*T 15-(h^2)*T 29-(-2*h^2)*T 30-(h^2)*T 31-(-3*h^3)*T 36-(-6*h^3)*T 37-(3*(292*h^4-306*h^3+115*h^2-18*h+1))*T 38-(12*h^2*(4*h-1)*(5*h-1))*T 39)
 | 7=> (Z 17)/2
 | 8=> (Z 9-(2*(h-1)*(2*h-1))*T 17)/2
 | 9=> (Z 5-(4*(h-1)*(2*h-1))*T 18)/2
 | 10=> (Z 21-(h-1)*T 21)
 | 11=> (Z 14-(4*(h-1)^2)*T 22)/2
 | 12=> (Z 7-(2*(h-1))*T 23-(-4*h*(h-1))*T 24-(2*(h^2-3*h+1))*T 25-(2*h^2)*T 26-(6*(h-1)*(2*h-1)*(4*h-1))*T 32-(6*(2*h-1)*(8*h^2-5*h+1))*T 33)/2
 | 13=> (Z 12-(2*(h-1)*(2*h-1))*T 23-(2*h*(2*h-1))*T 25-(-2*h^2)*T 26-(-12*h^2*(3*h-1))*T 32-(-6*(22*h^3-26*h^2+9*h-1))*T 33)
 | 14=> (Z 6-(-4*h*(h-1))*T 27-(4*h*(h-1))*T 28-(-12*h^2*(5*h-2))*T 34-(-12*(25*h^3-27*h^2+9*h-1))*T 35)/2
 | 15=> (Z 8-(h-1)*T 29-(-4*h*(h-1))*T 30-(2*h*(h-1))*T 31-(-3*(12*h^3-20*h^2+8*h-1))*T 36-(-6*h^2*(12*h-5))*T 37-(-12*(198*h^4-221*h^3+92*h^2-16*h+1))*T 38-(-12*(270*h^4-277*h^3+100*h^2-16*h+1))*T 39)
 | 19=> (Z 10)*V/2
 | 20=> (Z 18)*V/2
 | 24=> (Z 20-(2*h^2)*T 25-(2*(h^2-3*h+1))*T 26-(-6*h*(8*h^2-5*h+1))*T 32-(-6*h*(16*h^2-15*h+3))*T 33)*V/2
 | 27=> (Z 11-(6*(3*h-1)*(4*h-1))*T 34-(-12*h*(3*h-1))*T 35)*V/4
 | 28=> (Z 19-(12*h*(3*h-1))*T 34-(-12*(3*h-1)^2)*T 35)*V/4
 | 29=> (Z 13-(-3*h*(3*h-1)*(4*h-1))*T 36-(6*h^2*(3*h-1))*T 37-(24*h^2*(4*h-1)*(5*h-1))*T 38-(6*(4*h-1)*(82*h^3-63*h^2+14*h-1))*T 39)*V
 | 30=> (Z 15-(-18*h^2*(3*h-1))*T 36-(-6*(3*h-1)*(h^2-4*h+1))*T 37-(24*h*(5*h-1)*(10*h^2-5*h+1))*T 38-(24*h*(142*h^3-125*h^2+34*h-3))*T 39)*V/2
 | 31=> (Z 22-(-3*(3*h-1)*(4*h-1))*T 36-(6*h*(3*h-1))*T 37-(6*(144*h^4-154*h^3+71*h^2-14*h+1))*T 38-(6*(288*h^4-266*h^3+87*h^2-14*h+1))*T 39)*V
 | i=> T i
def solve (h V:ℝ)(Z T:ℕ→ℝ):=
 pivot h V Z (pivot h V Z (pivot h V Z T))
set_option maxHeartbeats 8200000 in
set_option maxRecDepth 2600 in
lemma solve_spec (h V:ℝ)(Z T:ℕ→ℝ)(e:(1-h)*(1-2*h)*V=1):
  ∀i<23,price (solve h V Z T) h i=Z i:=by
 have two (x:ℝ):2*(x/2)=x:=by ring
 have oneV (x:ℝ): (h-1)*(2*h-1)*(x*V)=x:=by linear_combination x*e
 have twoV (x:ℝ):2*(h-1)*(2*h-1)*(x*V/2)=x:=by linear_combination x*e
 have fourV (x:ℝ):4*(h-1)*(2*h-1)*(x*V/4)=x:=by linear_combination x*e
 have stwo1x (z a:ℝ):2*((z-1*a)/2)+a=z:=by
  rw[two]
  rw[one_mul]
  grind only
 have stwo1 (z a:ℝ):2*((z-a)/2)+a=z:=by
  rw[two]
  grind only
 have stwo5 (z a b c d e:ℝ):2*((z-a-b-c-d-e)/2)+a+b+c+d+e=z:=by
  rw[two]
  grind only
 have splain8 (z a b c d e f g j:ℝ):z-a-b-c-d-e-f-g-j+a+b+c+d+e+f+g+j=z:=by
  grind only
 have stwo4 (z a b c d:ℝ):2*((z-a-b-c-d)/2)+a+b+c+d=z:=by
  rw[two]
  grind only
 have stwo6 (z a b c d e f:ℝ):2*((z-a-b-c-d-e-f)/2)+a+b+c+d+e+f=z:=by
  rw[two]
  grind only
 have splain7 (z a b c d e f g:ℝ):z-a-b-c-d-e-f-g+a+b+c+d+e+f+g=z:=by
  grind only
 have sfourV2 (z a b:ℝ):4*(h-1)*(2*h-1)*((z-a-b)*V/4)+a+b=z:=by
  rw[fourV]
  grind only
 have splain5 (z a b c d e:ℝ):z-a-b-c-d-e+a+b+c+d+e=z:=by
  grind only
 have soneV4 (z a b c d:ℝ): (h-1)*(2*h-1)*((z-a-b-c-d)*V)+a+b+c+d=z:=by
  rw[oneV]
  grind only
 have stwoV4 (z a b c d:ℝ):2*(h-1)*(2*h-1)*((z-a-b-c-d)*V/2)+a+b+c+d=z:=by
  rw[twoV]
  grind only
 have splain2 (z a b:ℝ):z-a-b+a+b=z:=by
  grind only
 have splain1 (z a:ℝ):z-a+a=z:=by
  grind only
 intro i hi
 interval_cases i
 · rfl
 · exact stwo1x (Z 1) _
 · exact stwo1 (Z 2) _
 · exact stwo5 (Z 3) _ _ _ _ _
 · exact splain8 (Z 4) _ _ _ _ _ _ _ _
 · exact stwo1 (Z 5) _
 · exact stwo4 (Z 6) _ _ _ _
 · exact stwo6 (Z 7) _ _ _ _ _ _
 · exact splain7 (Z 8) _ _ _ _ _ _ _
 · exact stwo1 (Z 9) _
 · exact twoV (Z 10)
 · exact sfourV2 (Z 11) _ _
 · exact splain5 (Z 12) _ _ _ _ _
 · exact soneV4 (Z 13) _ _ _ _
 · exact stwo1 (Z 14) _
 · exact stwoV4 (Z 15) _ _ _ _
 · exact splain2 (Z 16) _ _
 · exact two (Z 17)
 · exact twoV (Z 18)
 · exact sfourV2 (Z 19) _ _
 · exact stwoV4 (Z 20) _ _ _ _
 · exact splain1 (Z 21) _
 · exact soneV4 (Z 22) _ _ _ _
def combine (W F G:ℕ → ℝ) (i:ℕ):=
 if i<40 then G i else if 61 ≤ i ∧ i<89 then F (i-61) else W i
lemma price_combine (W F G:ℕ→ℝ)(h:ℝ):
  price (combine W F G) h=price G h:=by
 funext i
 unfold price
 split<;> rfl
end MarkTrace.Short
end
end
end Part06
end
section
namespace Part06
section
namespace MarkTrace
open Finset
def atom(i j:ℕ):ℝ:=if i=j then 1 else 0
def Columnar (f:(ℕ→ℝ)→ℝ):Prop:=
 ∀G:ℕ→ℝ,f G=∑i∈range 23,G i*f (atom i)
namespace Columnar
variable {f g:(ℕ → ℝ) → ℝ}
lemma cell {i:ℕ}(hi:i<23):Columnar (fun G=> G i):=by
 intro G
 simp[atom,hi]
lemma plus (hf:Columnar f)(hg:Columnar g):
  Columnar (fun G=> f G+g G):=by
 intro G
 dsimp only
 simp only[mul_add,sum_add_distrib,←hf G,←hg G]
lemma diff (hf:Columnar f)(hg:Columnar g):
  Columnar (fun G=> f G-g G):=by
 intro G
 dsimp only
 simp only[mul_sub,sum_sub_distrib,←hf G,←hg G]
lemma times (a:ℝ)(hf:Columnar f):Columnar (fun G=> a*f G):=by
 intro G
 dsimp only
 rw[hf G,mul_sum]
 apply sum_congr rfl
 intro i _
 ring
lemma negative (hf:Columnar f):Columnar (fun G=>-(f G)):=by
 simpa using times (-1) hf
lemma den (P:ℕ→ℝ):Columnar (fun G=> denominator G P):=by
 unfold denominator
 (repeat' first|apply Columnar.plus|apply Columnar.diff|apply Columnar.negative|apply Columnar.times|apply Columnar.rat|exact Columnar.cell (by decide))
lemma num (P T:ℕ→ℝ):Columnar (fun G=> numerator G P T):=by
 unfold numerator
 (repeat' first|apply Columnar.plus|apply Columnar.diff|apply Columnar.negative|apply Columnar.times|apply Columnar.rat|exact Columnar.cell (by decide))
end Columnar
namespace Chart
lemma axis (N k:ℕ) (L:ℝ):Columnar (axisGap N k L):=
 Columnar.diff (Columnar.times _ (Columnar.den _)) (Columnar.num _ _)
end Chart
end MarkTrace
end
section
namespace MarkTrace.Short
variable {n:ℕ}
def signal (F:Field (Fin n)):=
 SliceMoments.score 0 ((4/25)*F.c) ((3/5:ℝ) • F.u) F.B
end MarkTrace.Short
end
section
section
namespace MarkTrace.Short
open Finset SliceMoments
variable {n k:ℕ}
abbrev scale (F:Field (Fin n))(x y z:ℝ):=F.resize x y z
lemma scaleGap (F:Field (Fin n))(x y z L:ℝ):
  axisGap n k L (scale F x y z).graph=axisGap n k L (weighted F.graph x y z):=by
 rw[scale,F.size_graph]
lemma rate_deriv (G:ℕ → ℝ) (a b c:ℝ) (i:ℕ):
  HasDerivAt (fun t:ℝ=> weighted G ((4/25)*(1+t*a)) ((3/5)*(1+t*b)) (1+t*c) i)
   (4*(weighted G (4/25) (3/5) 1 i * rate a b c i)) 0:=by
 let u (x r:ℝ):=fun t:ℝ=> x*(1+t*r)
 have h (x r:ℝ) (d:ℕ):HasDerivAt (fun t=> u x r t ^ d)
   (d*x^d*r) 0:=by
  obtain _|d:=d
  · simpa [u] using hasDerivAt_const (0:ℝ) (1:ℝ)
  have p:=((((hasDerivAt_id' (0:ℝ)).mul_const r).const_add 1).const_mul x).pow (d+1)
  simp only [zero_mul,add_zero,mul_one,one_mul,Nat.add_sub_cancel] at p
  convert p using 1 <;> first | rfl | ring1
 have p:=(((h (4/25) a (degree i).1).const_mul (G i)).mul
   (h (3/5) b (degree i).2.1)).mul (h 1 c (degree i).2.2)
 simp only [u,Pi.mul_apply,zero_mul,add_zero,mul_one,one_mul] at p
 convert p using 1 <;> first | rfl | (unfold weighted rate;ring1)
lemma polar_deriv (F:Field (Fin n)) (a b c L:ℝ):
  HasDerivAt (fun t:ℝ=>
   axisGap n k L (scale F ((4/25)*(1+t*a)) ((3/5)*(1+t*b)) (1+t*c)).graph)
   (4*polar L a b c F.graph (P n k) (T n k)) 0:=by
 let Z:=axisGap n k L
 let f (i:ℕ) (t:ℝ):=
  weighted F.graph ((4/25)*(1+t*a)) ((3/5)*(1+t*b)) (1+t*c) i * Z (atom i)
 let D (i:ℕ):=weighted F.graph (4/25) (3/5) 1 i * rate a b c i
 have h (i:ℕ) (_:i ∈ range 23):
   HasDerivAt (f i) ((4*D i)*Z (atom i)) 0:=
  (rate_deriv F.graph a b c i).mul_const _
 have eq:polar L a b c F.graph (P n k) (T n k)=∑ i ∈ range 23,D i * Z (atom i):=
  Chart.axis n k L D
 rw [eq,mul_sum]
 simp_rw [← mul_assoc (4:ℝ),scaleGap,Chart.axis n k L (weighted _ _ _ _)]
 exact HasDerivAt.fun_sum h
end MarkTrace.Short
end
end
section
namespace MarkTrace.Short
open SliceGap Finset OMA.S_mo_506044
theorem maximum (n k:ℕ) (hk:2 ≤ k) (hn:k ≤ n):
    ∃ w:SliceGap.Weight n,energy (avg (Fin n) k) (SliceGap.score w)=1 ∧
      ∀ z:SliceGap.Weight n,quartic (avg (Fin n) k) (SliceGap.score z) ≤
        quartic (avg (Fin n) k) (SliceGap.score w) *
          energy (avg (Fin n) k) (SliceGap.score z) ^ 2:=by
  let N:ℝ:=(samples (Fin n) k).card
  have hp:0 < N:=sample_pos hn
  obtain ⟨w,hw,hu⟩:=Part09.SliceSharp.best_weight hk hn
  let u:SliceGap.Weight n:=fun e=> Real.sqrt N * w e
  have scale (r:ℕ):moment k r u=Real.sqrt N ^ r * moment k r w:=by
    simp only [u,moment,← Finset.mul_sum,mul_pow]
  refine ⟨u,?_,fun z=> ?_⟩
  · change moment k 2 u / N=1
    rw [scale,Real.sq_sqrt hp.le,hw,mul_one,div_self hp.ne']
  · change moment k 4 z / N ≤ moment k 4 u / N * (moment k 2 z / N) ^ 2
    have h4:Real.sqrt N ^ 4=N ^ 2:=by
      rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt hp.le]
    rw [scale,h4]
    calc
      _ ≤ (moment k 4 w * moment k 2 z ^ 2) / N:=div_le_div_of_nonneg_right (hu z) hp.le
      _=_:=by field_simp
end MarkTrace.Short
end
section
section
namespace MarkTrace.Short
open Finset SliceGap
variable {n k:ℕ} {C:ℝ}
def Realized (k:ℕ)(f:Weight n):=
 ∃w:Weight n,∀W:Finset (Fin n),W.card=k→ f W=score w W
structure Peak (k:ℕ)(F:Field (Fin n))(C:ℝ):Prop where
 unit:avg (Fin n) k ((signal F)^2)=1
 value:avg (Fin n) k ((signal F)^4)=C
 best:Guarantee n k C
lemma field_realized (hk:2≤ k)(F:Field (Fin n)):
  Realized k (SliceMoments.score 0 F.c F.u F.B):=by
 obtain⟨w,h⟩:=SliceMoments.lower_score F.c F.u F.hollow hk
 exact⟨w,fun A ha=>(h A ha).symm⟩
lemma Realized.upper {f:Weight n} (h:Realized k f) (b:Guarantee n k C):
  avg (Fin n) k (f^4) ≤ C * (avg (Fin n) k (f^2))^2:=by
 obtain ⟨w,hw⟩:=h
 have e (r:ℕ):avg (Fin n) k (f^r)=avg (Fin n) k ((score w)^r):=
  same_avg _ _ fun W hW=> congrArg (· ^ r) (hw W hW)
 rw [e 4,e 2]
 exact b w
lemma peak (hk:2 ≤ k) (hn:k ≤ n) (hnn:3 ≤ n):
  ∃ (F:Field (Fin n)) (C:ℝ),Peak k F C:=by
 obtain ⟨w,h,e⟩:=maximum n k hk hn
 obtain ⟨c,u,B,hu,hB,hb,f⟩:=SliceMoments.lift_score w k (by simpa using hnn)
 let F:Field (Fin n):=
  ⟨25/4*c,fun i=> 5/3*u i,B,by rw [←mul_sum,hu,mul_zero],hB,hb⟩
 have a:(3/5:ℝ) • F.u=u:=by
  ext i
  simp only [Pi.smul_apply,smul_eq_mul,F]
  ring
 have d:(4/25)*F.c=c:=by dsimp only [F];ring
 have m (r:ℕ):avg (Fin n) k ((signal F)^r)=avg (Fin n) k ((score w)^r):=by
  rw [signal,a,d]
  exact same_avg _ _ fun W hW=> congrArg (· ^ r) (f W hW).symm
 exact ⟨F,_,⟨(m 2).trans h,m 4,e⟩⟩
end MarkTrace.Short
end
end
section
section
namespace MarkTrace.Short
open Finset SliceGap
variable {n k:ℕ} {C:ℝ} {F:Field (Fin n)}
lemma form_identity (F:Field (Fin n)) (hk:4 ≤ k) (hn:8 ≤ n):
  let E:=avg (Fin n) k
  let X:=SliceMoments.score 0 F.c F.u F.B
  denominator F.graph (P n k)=E (X^2)^2 ∧
  numerator F.graph (P n k) (T n k)=E (X^4):=by
 intro E X
 obtain ⟨he,hq⟩:=F.raw_graph hk (by simpa using hn)
 rw [Fintype.card_fin] at he hq
 rw [den_avg,num_avg,← he,← hq]
 simp only [E,X,avg,samples,LinearMap.coe_mk,AddHom.coe_mk,Pi.pow_apply,
  card_powersetCard,card_univ,Fintype.card_fin,div_pow]
 exact ⟨trivial,trivial⟩
lemma same_at_center (F:Field (Fin n)) (hk:4 ≤ k) (hn:8 ≤ n):
  denominator (weighted F.graph (4/25) (3/5) 1) (P n k)=
     (avg (Fin n) k ((signal F)^2))^2 ∧
  numerator (weighted F.graph (4/25) (3/5) 1) (P n k) (T n k)=
     avg (Fin n) k ((signal F)^4):=by
 let H:=scale F (4/25) (3/5) 1
 have h:SliceMoments.score 0 H.c H.u H.B=signal F:=by
  simp only [H,scale,Field.resize,signal,one_mul]
  rfl
 obtain ⟨a,b⟩:=form_identity H hk hn
 rw [h] at a b
 have m:∀ L:ℝ,
   axisGap n k L H.graph=axisGap n k L (weighted F.graph (4/25) (3/5) 1):=
  fun L=> scaleGap F _ _ _ L
 have h0:=m 0
 have h1:=m 1
 unfold axisGap at h0 h1
 constructor <;> linarith only [a,b,h0,h1]
lemma Peak.stationary_polar (hp:Peak k F C) (hk:4 ≤ k) (hn:8 ≤ n)
  (a b c:ℝ):polar C a b c F.graph (P n k) (T n k)=0:=by
 let f (t:ℝ):=scale F ((4/25)*(1+t*a)) ((3/5)*(1+t*b)) (1+t*c)
 have h (t:ℝ):0 ≤ axisGap n k C (f t).graph:=by
  obtain ⟨x,y⟩:=form_identity (f t) hk hn
  rw [axisGap,x,y,sub_nonneg]
  exact (field_realized (show 2 ≤ k by omega) (f t)).upper hp.best
 have e:axisGap n k C (f 0).graph=0:=by
  simp only [f,zero_mul,add_zero,mul_one]
  rw [scaleGap,axisGap,(same_at_center F hk hn).1,(same_at_center F hk hn).2,
    hp.unit,hp.value]
  ring
 have low:IsLocalMin (fun t=> axisGap n k C (f t).graph) 0:=
  Filter.Eventually.of_forall fun t=> by
   change axisGap n k C (f 0).graph ≤ _
   rw [e]
   exact h t
 have d:=low.hasDerivAt_eq_zero (polar_deriv F a b c C)
 linarith only [d]
lemma Peak.strict_polar (hp:Peak k F C) (hk:4 ≤ k) (hn:8 ≤ n)
    {L a b c:ℝ} (hc:L < C) (h₀:0 < a) (h₁:0 < b) (h₂:0 < c):
    polar L a b c F.graph (P n k) (T n k)<0:=by
  let x:=weighted F.graph (4/25) (3/5) 1
  let y:=fun i=> x i * rate a b c i
  let m:=min a (min b c)
  have m0:0 < m:=lt_min h₀ (lt_min h₁ h₂)
  have ma:m ≤ a:=min_le_left _ _
  have mb:m ≤ b:=le_trans (min_le_right _ _) (min_le_left _ _)
  have mc:m ≤ c:=le_trans (min_le_right _ _) (min_le_right _ _)
  have hu:0 ≤ F.U:=sum_nonneg fun _ _=> sq_nonneg _
  have hs:0 ≤ F.S:=sum_nonneg fun _ _=> sum_nonneg fun _ _=> sq_nonneg _
  have lift (i:ℕ) (hi:i≤4 ∨ i=16):m*x i ≤ y i:=by
    have hx:0 ≤ x i:=by
      rcases hi with h|rfl
      · interval_cases i <;> simp only [x,weighted,degree,Field.graph] <;> positivity
      · simp only [x,weighted,degree,Field.graph]
        positivity
    have hm:m ≤ rate a b c i:=by
      rcases hi with h|rfl
      · interval_cases i <;> norm_num [rate,degree] <;> linarith only [ma,mb,mc]
      · norm_num [rate,degree];linarith only [ma,mb,mc]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hm hx
  have pp (i:ℕ):0 ≤ P n k i:=by
    unfold P SliceMoments.pc
    positivity
  have h:m*denominator x (P n k) ≤ denominator y (P n k):=by
    unfold denominator
    simp only [mul_add]
    have p0:=pp 0
    have p1:=pp 1
    have p2:=pp 2
    repeat' first | apply add_le_add
    all_goals
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (lift _ (by decide)) (by positivity)
  have e:denominator x (P n k)=1:=by
    rw [show denominator x (P n k)=_ from (same_at_center F hk hn).1,hp.unit,one_pow]
  rw [e,mul_one] at h
  have cm:=mul_lt_mul_of_pos_right hc (m0.trans_le h)
  have z:=hp.stationary_polar hk hn a b c
  change C*denominator y (P n k)-numerator y (P n k) (T n k)=0 at z
  change L*denominator y (P n k)-numerator y (P n k) (T n k)<0
  linarith only [cm,z]
end MarkTrace.Short
end
end
end Part06
namespace Part06
open Part09.MarkTrace.Short
section
section
namespace MarkTrace.ProfileEval
variable {N k j:ℕ}
lemma splits {a b:ℕ} (h:b ≤ a):
  (a+2:ℝ)*(a+1)*(a.choose b:ℝ)=
   ((a+2).choose (b+1):ℝ)*(b+1)*(a+1-b) ∧
  (a+2:ℝ)*(((a+1).choose b:ℝ)-(a+1).choose (b+1))=
   ((a+2).choose (b+1):ℝ)*(2*(b+1)-(a+2)):=by
 have p:=congrArg (Nat.cast (R:=ℝ)) (Nat.add_one_mul_choose_eq (a+1) b)
 have q:=congrArg (Nat.cast (R:=ℝ)) (Nat.choose_mul_succ_eq a b)
 have r:=congrArg (Nat.cast (R:=ℝ)) (Nat.choose_mul_succ_eq (a+1) (b+1))
 rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (show b ≤ a+1 by omega)] at q
 rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (show b+1 ≤ a+1+1 by omega)] at r
 push_cast at p q r
 constructor
 · linear_combination (a+2:ℝ)*q+(a+1-b:ℝ)*p
 · linear_combination p-r
lemma nextMoment {a b:ℕ}(h:b≤ a)(hl:N-2*j=a+2)(hh:k-j=b+1)
  (he:2*j≤ N)(hg:j≤ k):
  ((N:ℝ)-2*j)*((N:ℝ)-2*j-1)*P N k (j+1)=
   P N k j* (((N:ℝ)-2*j)^2-(N-2*(k:ℝ))^2)∧
  ((N:ℝ)-2*j)*T N k j= (2*(k:ℝ)-N)*P N k j:=by
 have x:(N:ℝ)-2*j= (a:ℝ)+2:=by
  have t:=congrArg (Nat.cast (R:=ℝ)) hl
  rw[Nat.cast_sub he] at t
  push_cast at t
  exact t
 have y:(k:ℝ)-j= (b:ℝ)+1:=by
  have t:=congrArg (Nat.cast (R:=ℝ)) hh
  rw[Nat.cast_sub hg] at t
  push_cast at t
  exact t
 have v:(N:ℝ)-2*k= (a+2:ℝ)-2*(b+1):=by linarith only[x,y]
 have v':2*(k:ℝ)-N=2*(b+1)-(a+2):=by linarith only[x,y]
 unfold P T SliceMoments.pc SliceMoments.qc
 rw[show N-2*(j+1)=a by omega,show k-(j+1)=b by omega,
   show N-1-2*j=a+1 by omega,show k-1-j=b by omega,hl,hh,pow_succ,x,v,v']
 constructor
 · linear_combination (4*4^j/(N.choose k:ℝ))*(splits h).1
 · linear_combination (4^j/(N.choose k:ℝ))*(splits h).2
end MarkTrace.ProfileEval
end
end
section
namespace MarkTrace.Short.Grid
variable {n k j:ℕ} {h p:Jet} {x y:ℝ}
def coeff(i:ℕ):Jet:=Jet.num i
def arg(h:Jet)(i:ℕ):=1-2*coeff i*h
def den(h:Jet)(i:ℕ):=arg h i*(arg h i-h)
def bias(p:Jet):=1-2*p
def probs (h p:Jet):ℕ→ Jet
 | 0=> 1
 | i+1=> probs h p i* ((arg h i)^2- (bias p)^2)/den h i
def skew(h p:Jet)(i:ℕ):=-bias p*(probs h p i/arg h i)
def qV(h:Jet):=1/(1-h)
def qD(h:Jet):=2*(1-2*h)/(1-3*h)
def V(h:Jet):=1/((1-h)*(1-2*h))
def regular (h:Jet):=
 (List.range 4).all (fun i=>(arg h i).pos&&(den h i).pos)&&
 (1-h).pos&&(1-3*h).pos&&((1-h)*(1-2*h)).pos
structure At (n k:ℕ)(h p:Jet)(x y:ℝ):Prop where
 hk:4≤ k
 hn:2*k+2≤ n
 hx:|x|≤1
 hy:|y|≤1
 hV:h.Valid x y (1/(n:ℝ))
 pV:p.Valid x y ((k:ℝ)/n)
 range:regular h=true
lemma p_zero(hk:k≤ n):P n k 0=1:=by
 have c:(n.choose k:ℝ)≠0:=by exact_mod_cast(Nat.choose_pos hk).ne'
 simp[P,SliceMoments.pc,div_self c]
lemma number (i:ℕ)(x y:ℝ):(coeff i).Valid x y (i:ℝ):=Jet.valid_nat i x y
lemma two(x y:ℝ):(2:Jet).Valid x y 2:=by
 have g:=Jet.valid_nat 2 x y
 norm_num only[Nat.cast_ofNat]at g
 exact g
lemma three(x y:ℝ):(3:Jet).Valid x y 3:=by
 have g:=Jet.valid_nat 3 x y
 norm_num only[Nat.cast_ofNat]at g
 exact g
def a(n i:ℕ):ℝ:=1-2*(i:ℝ)*(1/(n:ℝ))
def d(n k:ℕ):ℝ:=1-2*((k:ℝ)/n)
lemma recurrence (hk:4 ≤ k) (hn:2*k+2 ≤ n) (hj:j≤3):
    P n k (j+1)=P n k j*(a n j ^2-d n k ^2)/(a n j*(a n j-1/(n:ℝ))) ∧
    T n k j=-d n k * (P n k j/a n j):=by
  obtain ⟨u,v⟩:=ProfileEval.nextMoment (N:=n) (k:=k) (j:=j)
    (a:=n-2*j-2) (b:=k-j-1) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h0:0<(n:ℝ):=by exact_mod_cast (show 0< n by omega)
  have h1:2*(j:ℝ)+1 < n:=by exact_mod_cast (show 2*j+1< n by omega)
  have e:a n j= ((n:ℝ)-2*j)/n:=by unfold a;field_simp
  have f:d n k= ((n:ℝ)-2*k)/n:=by unfold d;field_simp
  have g:0 < a n j:=by rw [e];exact div_pos (by linarith only [h1]) h0
  have m:0 < a n j-1/(n:ℝ):=by
    rw [e,← sub_div]
    exact div_pos (by linarith only [h1]) h0
  constructor
  · rw [eq_div_iff (mul_pos g m).ne',e,f]
    field_simp
    linear_combination u
  · rw [←mul_div_assoc,eq_div_iff g.ne',e,f]
    field_simp
    linear_combination v
namespace At
variable (q:At n k h p x y)
include q
lemma argV (i:ℕ):(arg h i).Valid x y (a n i):=
 (Jet.valid_one x y).sub (((two x y).mul (number i x y) q.hx q.hy).mul q.hV q.hx q.hy)
lemma biasV:(bias p).Valid x y (d n k):=
 (Jet.valid_one x y).sub ((two x y).mul q.pV q.hx q.hy)
lemma regularPart (hj:j≤3):(arg h j).pos=true∧ (den h j).pos=true:=by
 have hreg:=q.range
 simp only[regular,Bool.and_eq_true,List.all_eq_true,List.mem_range] at hreg
 exact hreg.1.1.1 _ (by omega)
lemma probsV (hj:j≤4):(probs h p j).Valid x y (P n k j):=by
 induction j with
 | zero=>
  have h0:=q.hk
  have h1:=q.hn
  rw[probs,p_zero (show k≤ n by omega)]
  exact Jet.valid_one x y
 | succ j ih=>
  have hi:j≤3:=by omega
  have ha:=q.argV j
  have hd:=ha.mul (ha.sub q.hV) q.hx q.hy
  rw[probs,(recurrence q.hk q.hn hi).1]
  exact((ih (by omega)).mul ((ha.pow q.hx q.hy 2).sub (q.biasV.pow q.hx q.hy 2))
   q.hx q.hy).divideBy hd q.hx q.hy (Jet.pos_margin (q.regularPart hi).2)
lemma skewV (hj:j≤3):(skew h p j).Valid x y (T n k j):=by
 rw[(recurrence q.hk q.hn hj).2]
 exact q.biasV.neg.mul ((q.probsV (by omega)).divideBy (q.argV j)
  q.hx q.hy (Jet.pos_margin (q.regularPart hj).1)) q.hx q.hy
lemma qVV:(qV h).Valid x y (1/(1-1/(n:ℝ))):=by
 have he:=q.range
 simp only[regular,Bool.and_eq_true] at he
 exact(Jet.valid_one x y).divideBy ((Jet.valid_one x y).sub q.hV) q.hx q.hy
  (Jet.pos_margin he.1.1.2)
lemma qDV:(qD h).Valid x y (2*(1-2*(1/(n:ℝ)))/(1-3*(1/(n:ℝ)))):=by
 have he:=q.range
 simp only[regular,Bool.and_eq_true]at he
 have h₂:=(Jet.valid_one x y).sub ((two x y).mul q.hV q.hx q.hy)
 have h₃:=(Jet.valid_one x y).sub ((three x y).mul q.hV q.hx q.hy)
 exact((two x y).mul h₂ q.hx q.hy).divideBy h₃ q.hx q.hy (Jet.pos_margin he.1.2)
lemma VV:(V h).Valid x y (1/((1-1/(n:ℝ))*(1-2*(1/(n:ℝ))))):=by
 have he:=q.range
 simp only[regular,Bool.and_eq_true]at he
 have h₂:=(Jet.valid_one x y).sub ((two x y).mul q.hV q.hx q.hy)
 exact(Jet.valid_one x y).divideBy (((Jet.valid_one x y).sub q.hV).mul h₂ q.hx q.hy)
  q.hx q.hy (Jet.pos_margin he.2)
lemma V_relation:(1-1/(n:ℝ))*(1-2*(1/(n:ℝ)))*(1/((1-1/(n:ℝ))*(1-2*(1/(n:ℝ)))))=1:=by
 have hn:=q.hn
 have hk:=q.hk
 have hn0:2<(n:ℝ):=by exact_mod_cast(show 2< n by omega)
 have u:0<(n:ℝ):=by linarith
 have v:0<1-1/(n:ℝ):=sub_pos.mpr ((div_lt_one u).mpr (by linarith))
 have w:0<1-2*(1/(n:ℝ)):=by
  rw[←mul_div_assoc,mul_one]
  exact sub_pos.mpr ((div_lt_one u).mpr hn0)
 exact mul_one_div_cancel (mul_pos v w).ne'
end At
end MarkTrace.Short.Grid
end
end Part06
namespace PlaneBound.Feed
open Part09.MarkTrace.Short
def expand (di:ℕ)(l:List Jet):ℕ→ Jet
 | 6=> l[0]?.getD 0
 | 16=> l[1]?.getD 0
 | 17=> l[2]?.getD 0
 | 18=> l[3]?.getD 0
 | 21=> l[4]?.getD 0
 | 22=> l[5]?.getD 0
 | 23=> l[6]?.getD 0
 | 25=> l[7]?.getD 0
 | 26=> l[8]?.getD 0
 | 32=> l[9]?.getD 0
 | 33=> l[10]?.getD 0
 | 34=> l[11]?.getD 0
 | 35=> l[12]?.getD 0
 | 36=> l[13]?.getD 0
 | 37=> l[14]?.getD 0
 | 38=> l[15]?.getD 0
 | 39=> l[16]?.getD 0
 | 40=> l[17]?.getD 0
 | 41=> l[18]?.getD 0
 | 42=> l[19]?.getD 0
 | 43=> l[20]?.getD 0
 | 44=> l[21]?.getD 0
 | 45=> l[22]?.getD 0
 | 46=> l[23]?.getD 0
 | 47=> l[24]?.getD 0
 | 48=> l[25]?.getD 0
 | 49=> l[26]?.getD 0
 | 50=> l[27]?.getD 0
 | 51=> l[28]?.getD 0
 | 52=> l[29]?.getD 0
 | 53=> l[30]?.getD 0
 | 54=> l[31]?.getD 0
 | 55=> l[32]?.getD 0
 | 56=> l[33]?.getD 0
 | 57=> l[34]?.getD 0
 | 58=> if di=0 then l[35]?.getD 0 else 0
 | 59=> if di=0 then l[36]?.getD 0 else l[35]?.getD 0
 | 60=> if di=0 then l[37]?.getD 0 else 0
 | 63=> if di=0 then l[38]?.getD 0 else l[36]?.getD 0
 | 89=> if di=0 then l[39]?.getD 0 else l[37]?.getD 0
 | 90=> if di=0 then l[40]?.getD 0 else l[38]?.getD 0
 | 91=> if di=0 then l[41]?.getD 0 else l[39]?.getD 0
 | 92=> if di=0 then l[42]?.getD 0 else l[40]?.getD 0
 | 93=> if di=0 then l[43]?.getD 0 else l[41]?.getD 0
 | 94=> if di=0 then l[44]?.getD 0 else l[42]?.getD 0
 | 95=> if di=0 then l[45]?.getD 0 else l[43]?.getD 0
 | 96=> if di=0 then l[46]?.getD 0 else l[44]?.getD 0
 | 97=> if di=0 then l[47]?.getD 0 else l[45]?.getD 0
 | 98=> if di=0 then l[48]?.getD 0 else l[46]?.getD 0
 | 99=> if di=0 then l[49]?.getD 0 else l[47]?.getD 0
 | 100=> if di=0 then l[50]?.getD 0 else l[48]?.getD 0
 | 101=> if di=0 then l[51]?.getD 0 else l[49]?.getD 0
 | 102=> if di=0 then l[52]?.getD 0 else l[50]?.getD 0
 | 103=> if di=0 then 0 else l[51]?.getD 0
 | 104=> if di=0 then 0 else l[52]?.getD 0
 | 105=> if di=0 then 0 else l[53]?.getD 0
 | 106=> if di=0 then l[53]?.getD 0 else l[54]?.getD 0
 | 107=> if di=0 then l[54]?.getD 0 else l[55]?.getD 0
 | 108=> if di=0 then l[55]?.getD 0 else l[56]?.getD 0
 | 109=> if di=0 then 0 else l[57]?.getD 0
 | 110=> if di=0 then 0 else l[58]?.getD 0
 | 111=> if di=0 then 0 else l[59]?.getD 0
 | 112=> if di=0 then 0 else l[60]?.getD 0
 | 113=> if di=0 then l[56]?.getD 0 else l[61]?.getD 0
 | 114=> if di=0 then l[57]?.getD 0 else l[62]?.getD 0
 | 115=> if di=0 then l[58]?.getD 0 else l[63]?.getD 0
 | 116=> if di=0 then l[59]?.getD 0 else l[64]?.getD 0
 | 117=> if di=0 then l[60]?.getD 0 else l[65]?.getD 0
 | 118=> if di=0 then l[61]?.getD 0 else l[66]?.getD 0
 | 119=> if di=0 then l[62]?.getD 0 else l[67]?.getD 0
 | 120=> if di=0 then l[63]?.getD 0 else l[68]?.getD 0
 | 121=> if di=0 then l[64]?.getD 0 else l[69]?.getD 0
 | 122=> if di=0 then l[65]?.getD 0 else l[70]?.getD 0
 | 123=> if di=0 then l[66]?.getD 0 else l[71]?.getD 0
 | 124=> if di=0 then l[67]?.getD 0 else l[72]?.getD 0
 | 125=> if di=0 then l[68]?.getD 0 else l[73]?.getD 0
 | 126=> if di=0 then l[69]?.getD 0 else l[74]?.getD 0
 | 127=> if di=0 then l[70]?.getD 0 else l[75]?.getD 0
 | 128=> if di=0 then l[71]?.getD 0 else l[76]?.getD 0
 | 129=> if di=0 then l[72]?.getD 0 else l[77]?.getD 0
 | _=> 0
end PlaneBound.Feed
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
namespace Part06
open Part09.MarkTrace.Short
section
namespace MarkTrace.Short
open Finset
variable {n:ℕ}
structure FilterRay where
 a:ℝ
 b:ℝ
 c:ℝ
 d:ℝ
 e:ℝ
 f:ℝ
 g:ℝ
structure Projection where
 left:FilterRay
 right:FilterRay
def FilterRay.head (A:FilterRay)(F:Field (Fin n)):=
 A.a*F.c^2+A.b*F.U+A.c*F.S
def FilterRay.tail (A:FilterRay)(_r:ℕ)(F:Field (Fin n))(i:Fin n):=
 F.site (1*A.d) A.e (1*A.f) A.g i
def Projection.head (A:Projection)(F:Field (Fin n)):=
 F.U*A.left.head F+F.S*A.right.head F
def Projection.tail (A:Projection)(r:ℕ)(F:Field (Fin n))(i:Fin n):=
 F.U*A.left.tail r F i+F.S*A.right.tail r F i
def fees (T:ℕ→ℝ)(r s g j:ℝ)(Y:Projection):ℕ→ℝ
 | 0=> (r-s)*g*T 113
 | 1=> (r-s)*(2*g*T 114+s*T 119)+j*Y.left.a
 | 2=> (r-s)*(2*g*T 115+s*T 120)+j*Y.right.a
 | 3=> (r-s)*(2*g*T 117+s*T 121)+j*(Y.left.c+Y.right.b)
 | 4=> (r-s)*g*T 118+j*Y.right.c
 | 16=> (r-s)*g*T 116+j*Y.left.b
 | _=> 0
lemma fees_combine (W F G:ℕ→ℝ)(r s g j:ℝ)(Y:Projection):
  fees (combine W F G) r s g j Y=fees W r s g j Y:=by
 funext i
 unfold fees
 split<;> rfl
end MarkTrace.Short
end
section
namespace MarkTrace.Short
open Finset
def fill (T:ℕ→ℝ)(q e N s g j b θ η ξ γ δ a d:ℝ)(Y:Projection):ℕ→ℝ
 | 0=> T 103*ξ+T 113*g+T 40*a^2+2*T 41*a^3+T 44*a^4+T 58*a^2*ξ
 | 1=> (T 104*ξ*2+2*T 40*a+6*T 41*a^2+4*T 44*a^3+T 58*a*ξ*2-γ*(T 103+T 58*a^2))/2
 | 2=> T 63
 | 3=> (T 103*η+T 109*ξ+2*T 114*g+T 119*s+2*T 42*a*d+2*T 43*a*d^2+2*T 45*a^2*d+2*T 46*a^2*d^2+T 50*d^2+2*T 51*a*d+2*T 52*a*d^2+T 53*a^2+2*T 54*a^2*d+T 55*a^2*d^2+T 58*a^2*η+T 60*d^2*ξ-T 89)/2
 | 4=> (-T 103*b+T 110*ξ*2+2*T 42*a+4*T 43*a*d+2*T 45*a^2+4*T 46*a^2*d+2*T 50*d+2*T 51*a+4*T 52*a*d+2*T 54*a^2+2*T 55*a^2*d-T 58*a^2*b+T 60*d*ξ*2-2*T 90)/2
 | 5=> (T 103*e*θ-T 103+T 111*ξ+2*T 115*e*g+T 120*e*s+2*T 43*a+2*T 46*a^2+T 50+2*T 52*a+T 55*a^2+T 58*a^2*e*θ-T 58*a^2+T 60*ξ-T 93)/2
 | 6=> (-T 100+T 103*θ+T 112*ξ+2*T 115*g+T 120*s+T 57*a^2+T 58*a^2*θ)/2
 | 7=> T 103*q*η+T 105*ξ+2*T 114*g*q+T 119*q*s+T 40+6*T 41*a+6*T 44*a^2+T 58*a^2*q*η+T 58*ξ-2*T 63-γ*(2*T 104+2*T 58*a)-δ*(T 103+T 58*a^2)
 | 8=> (-N*Y.left.d*j*q+T 104*q*η*2+2*T 41+4*T 44*a+T 58*a*q*η*2-γ*(T 105+T 58)-δ*(2*T 104+2*T 58*a))/2
 | 9=> (-N*Y.left.d*j+T 104*η*2+2*T 42*d+2*T 43*d^2+4*T 45*a*d+4*T 46*a*d^2+2*T 51*d+2*T 52*d^2+2*T 53*a+4*T 54*a*d+2*T 55*a*d^2+T 58*a*η*2-2*T 91-γ*(T 109+T 60*d^2))/2
 | 10=> (-2*T 104*b+2*T 42+4*T 43*d+4*T 45*a+8*T 46*a*d+2*T 51+4*T 52*d+4*T 54*a+4*T 55*a*d-2*T 58*a*b-2*T 92-2*T 94-γ*(2*T 110+2*T 60*d))/2
 | 11=> (-N*Y.right.d*e*j+2*T 104*e*θ-2*T 104+2*T 43+4*T 46*a+2*T 52+2*T 55*a+2*T 58*a*e*θ-2*T 58*a-2*T 95-γ*(T 111+T 60))/2
 | 12=> (-N*Y.right.d*j-2*T 101+2*T 104*θ+2*T 57*a+2*T 58*a*θ-γ*(T 112))/2
 | 13=> T 105*q*η+T 116*g*q^2+T 44+T 58*q*η-Y.left.e*j*q-δ*(T 105+T 58)
 | 14=> (T 105*η+T 109*q*η+2*T 116*g*q+2*T 45*d+2*T 46*d^2+T 53+2*T 54*d+T 55*d^2+T 58*η+T 60*d^2*q*η-T 96-Y.left.e*j-δ*(T 109+T 60*d^2))/2
 | 15=> (-N*Y.left.f*j*q-T 105*b+T 110*q*η*2+2*T 45+4*T 46*d+2*T 54+2*T 55*d-T 58*b+T 60*d*q*η*2-2*T 97-δ*(2*T 110+2*T 60*d))/2
 | 16=> (T 105*e*θ-T 105+T 111*q*η+2*T 117*e*g*q+T 121*e*q*s+2*T 46+T 55+T 58*e*θ-T 58+T 60*q*η-T 98-Y.left.g*j*q-Y.right.e*e*j-δ*(T 111+T 60))/2
 | 17=> (-T 102+T 105*θ+T 112*q*η+2*T 117*g*q+T 121*q*s+T 57+T 58*θ-Y.right.e*j-δ*(T 112))/2
 | 18=> T 109*η+T 116*g+T 47*d^2+2*T 48*d^3+T 49*d^4+T 60*d^2*η
 | 19=> (-N*Y.left.f*j-T 109*b+T 110*η*2+2*T 47*d+6*T 48*d^2+4*T 49*d^3-T 60*b*d^2+T 60*d*η*2)/2
 | 20=> (T 109*e*θ-T 109+T 111*η+2*T 117*e*g+T 121*e*s+2*T 48*d+2*T 49*d^2+T 56+T 60*d^2*e*θ-T 60*d^2+T 60*η-T 99-Y.left.g*j)/2
 | 21=> (-T 106+T 109*θ+T 112*η+2*T 117*g+T 121*s+T 59*d^2+T 60*d^2*θ)/2
 | 22=>-2*T 110*b+T 47+4*T 48*d+4*T 49*d^2-T 56-2*T 60*b*d+T 99
 | 23=> (-N*Y.right.f*e*j+2*T 110*e*θ-2*T 110-T 111*b+2*T 48+4*T 49*d-T 60*b+2*T 60*d*e*θ-2*T 60*d)/2
 | 24=> (-N*Y.right.f*j-2*T 107+2*T 110*θ-T 112*b+2*T 59*d+2*T 60*d*θ)/2
 | 25=> T 111*e*θ-T 111+T 118*e^2*g+T 49+T 60*e*θ-T 60-Y.right.g*e*j
 | 26=> (-T 108+T 111*θ+T 112*e*θ-T 112+2*T 118*e*g+T 59+T 60*θ-Y.right.g*j)/2
 | 27=> T 112*θ+T 118*g
 | _=> 0
def seven(T x:ℕ→ℝ):=
  T 0*x 0*x 0+
  2*T 1*x 0*x 1+
  2*T 2*x 0*x 2+
  2*T 3*x 0*x 3+
  2*T 4*x 0*x 4+
  2*T 5*x 0*x 5+
  2*T 6*x 0*x 6+
  T 7*x 1*x 1+
  2*T 8*x 1*x 2+
  2*T 9*x 1*x 3+
  2*T 10*x 1*x 4+
  2*T 11*x 1*x 5+
  2*T 12*x 1*x 6+
  T 13*x 2*x 2+
  2*T 14*x 2*x 3+
  2*T 15*x 2*x 4+
  2*T 16*x 2*x 5+
  2*T 17*x 2*x 6+
  T 18*x 3*x 3+
  2*T 19*x 3*x 4+
  2*T 20*x 3*x 5+
  2*T 21*x 3*x 6+
  T 22*x 4*x 4+
  2*T 23*x 4*x 5+
  2*T 24*x 4*x 6+
  T 25*x 5*x 5+
  2*T 26*x 5*x 6+
  T 27*x 6*x 6
set_option maxHeartbeats 2300000 in
lemma seven_nonneg {T V:ℕ → ℝ} (h:PS 7 (tri 7 61 T))
  (hv:∀ k<28,T (61+k)=V k) (x:ℕ → ℝ):0 ≤ seven V x:=by
 obtain ⟨v,hv'⟩:=triangles h
 have recov (a b c d e f g:ℝ):0 ≤ (a*a)*x 0*x 0+2*(a*b)*x 0*x 1+2*(a*c)*x 0*x 2+2*(a*d)*x 0*x 3+2*(a*e)*x 0*x 4+2*(a*f)*x 0*x 5+2*(a*g)*x 0*x 6+(b*b)*x 1*x 1+2*(b*c)*x 1*x 2+2*(b*d)*x 1*x 3+2*(b*e)*x 1*x 4+2*(b*f)*x 1*x 5+2*(b*g)*x 1*x 6+(c*c)*x 2*x 2+2*(c*d)*x 2*x 3+2*(c*e)*x 2*x 4+2*(c*f)*x 2*x 5+2*(c*g)*x 2*x 6+(d*d)*x 3*x 3+2*(d*e)*x 3*x 4+2*(d*f)*x 3*x 5+2*(d*g)*x 3*x 6+(e*e)*x 4*x 4+2*(e*f)*x 4*x 5+2*(e*g)*x 4*x 6+(f*f)*x 5*x 5+2*(f*g)*x 5*x 6+(g*g)*x 6*x 6:=by
  apply le_trans (sq_nonneg (a*x 0+b*x 1+c*x 2+d*x 3+e*x 4+f*x 5+g*x 6))
  exact le_of_eq (by grind only)
 have t:=sum_nonneg (s:=(univ:Finset (Fin 7))) (fun i _=> recov (v i 0) (v i 1) (v i 2) (v i 3) (v i 4) (v i 5) (v i 6))
 simp only [sum_add_distrib,← sum_mul,← mul_sum,← hv'] at t
 change 0 ≤ seven (fun k=> T (61+k)) x at t
 simp (disch:=decide) only [seven,hv] at t
 exact t
def row(Y:FilterRay)(N c u t w:ℝ):=
 N*Y.d*(c*u)+Y.e*u^2+N*Y.f*t+Y.g*w
def maskX(X:Local)(U S b θ η ξ γ δ:ℝ):=X.W+b*X.t+γ*X.c*X.u+δ*X.u^2-(θ*S+η*U+ξ*X.c^2)
def gate(s:ℝ):ℝ:=if s=0 then 1 else 0
def alt(s:ℝ):ℝ:=if s=0 then 1 else s
set_option maxHeartbeats 28000000 in
set_option maxRecDepth 2500 in
lemma restore (T:ℕ → ℝ) (q e N s b θ η ξ γ δ a d:ℝ) (Y:Projection) (X:Local):
  let U:=X.V + q*X.u^2
  let S:=X.D + e*X.W
  let z:=maskX X U S b θ η ξ γ δ
  inactive T (coords (X.shift a d)) (-z) + jump T s (X.c^2) U S
   - gate s*(U*row Y.left N X.c X.u X.t X.W + S*row Y.right N X.c X.u X.t X.W)=
  active T (coords X) z + seven (fill T q e N s (alt s) (gate s) b θ η ξ γ δ a d Y) (coords X):=by
 simp only [maskX,inactive,jump,jump3,row,active,line2,Local.shift,seven,coords,fill,alt]
 grind only
end MarkTrace.Short
end
section
namespace MarkTrace.Short
open Finset
set_option maxHeartbeats 820000 in
def sums (T:ℕ→ℝ)(q e h b θ η ξ γ δ a d:ℝ):ℕ→ℝ
 | 0=> T 40*a^2*h+2*T 41*a^3*h^2+T 44*a^4*h^3+T 58*a^2*h*ξ
 | 1=> 2*T 42*a*d*h+2*T 43*a*d^2*h^2+2*T 45*a^2*d*h^2+2*T 46*a^2*d^2*h^3+T 50*d^2*h+2*T 51*a*d*h+2*T 52*a*d^2*h^2+T 53*a^2*h+2*T 54*a^2*d*h^2+T 55*a^2*d^2*h^3+T 58*a^2*h*η+T 60*d^2*h*ξ
 | 2=> T 57*a^2*h+T 58*a^2*h*θ
 | 3=> 2*T 40*a*h+6*T 41*a^2*h^2+4*T 44*a^3*h^3+T 58*a*h*ξ*2-γ*(T 58*a^2*h^2)
 | 4=> 2*T 41*a*h-2*T 42*a*d*h^2*q-2*T 43*a*d^2*h^3*q+2*T 44*a^2*h^2-2*T 45*a^2*d*h^3*q-2*T 46*a^2*d^2*h^4*q-T 50*d^2*h^2*q-2*T 51*a*d*h^2*q-2*T 52*a*d^2*h^3*q-T 53*a^2*h^2*q-2*T 54*a^2*d*h^3*q-T 55*a^2*d^2*h^4*q+T 58*ξ-T 60*d^2*h^2*q*ξ-δ*(T 58*a^2*h^2)
 | 5=> 2*T 42*a*h+4*T 43*a*d*h^2+2*T 45*a^2*h^2+4*T 46*a^2*d*h^3+2*T 50*d*h+2*T 51*a*h+4*T 52*a*d*h^2+2*T 54*a^2*h^2+2*T 55*a^2*d*h^3-T 58*a^2*b*h^2+T 60*d*h*ξ*2
 | 6=> 2*T 43*a*h+2*T 46*a^2*h^2+T 50+2*T 52*a*h+T 55*a^2*h^2-T 57*a^2*e*h^2-T 58*a^2*h^2+T 60*ξ
 | 7=> T 47*d^2*h+2*T 48*d^3*h^2+T 49*d^4*h^3+T 60*d^2*h*η
 | 8=> T 59*d^2*h+T 60*d^2*h*θ
 | 9=> 2*T 42*d*h+2*T 43*d^2*h^2+4*T 45*a*d*h^2+4*T 46*a*d^2*h^3+2*T 51*d*h+2*T 52*d^2*h^2+2*T 53*a*h+4*T 54*a*d*h^2+2*T 55*a*d^2*h^3+T 58*a*h*η*2-γ*(T 60*d^2*h^2)
 | 10=> 2*T 45*d*h+2*T 46*d^2*h^2-2*T 47*d^2*h^2*q-4*T 48*d^3*h^3*q-2*T 49*d^4*h^4*q+T 53+2*T 54*d*h+T 55*d^2*h^2+T 58*η-T 60*d^2*h^2*q*η-δ*(T 60*d^2*h^2)
 | 11=> 2*T 47*d*h+6*T 48*d^2*h^2+4*T 49*d^3*h^3-T 60*b*d^2*h^2+T 60*d*h*η*2
 | 12=> 2*T 48*d*h+2*T 49*d^2*h^2+T 56-T 59*d^2*e*h^2-T 60*d^2*h^2+T 60*η
 | 13=> 0
 | 14=> 2*T 57*a*h+2*T 58*a*h*θ
 | 15=> T 57+T 58*θ-T 59*d^2*h^2*q-T 60*d^2*h^2*q*θ
 | 16=> 2*T 59*d*h+2*T 60*d*h*θ
 | 17=> T 59+T 60*θ
 | 18=> T 40+4*T 41*a*h+4*T 44*a^2*h^2-γ*(2*T 58*a*h)
 | 19=> 2*T 41-2*T 42*d*h*q-2*T 43*d^2*h^2*q+4*T 44*a*h-4*T 45*a*d*h^2*q-4*T 46*a*d^2*h^3*q-2*T 51*d*h*q-2*T 52*d^2*h^2*q-2*T 53*a*h*q-4*T 54*a*d*h^2*q-2*T 55*a*d^2*h^3*q-γ*(T 58-T 60*d^2*h^2*q)-δ*(2*T 58*a*h)
 | 20=> 2*T 42+4*T 43*d*h+4*T 45*a*h+8*T 46*a*d*h^2+2*T 51+4*T 52*d*h+4*T 54*a*h+4*T 55*a*d*h^2-2*T 58*a*b*h-γ*(2*T 60*d*h)
 | 21=> 2*T 43+4*T 46*a*h+2*T 52+2*T 55*a*h-2*T 57*a*e*h-2*T 58*a*h-γ*(T 60)
 | 22=> T 44-2*T 45*d*h*q-2*T 46*d^2*h^2*q+T 47*d^2*h^2*q^2+2*T 48*d^3*h^3*q^2+T 49*d^4*h^4*q^2-T 53*q-2*T 54*d*h*q-T 55*d^2*h^2*q-δ*(T 58-T 60*d^2*h^2*q)
 | 23=> 2*T 45+4*T 46*d*h-2*T 47*d*h*q-6*T 48*d^2*h^2*q-4*T 49*d^3*h^3*q+2*T 54+2*T 55*d*h-T 58*b+T 60*b*d^2*h^2*q-δ*(2*T 60*d*h)
 | 24=> 2*T 46-2*T 48*d*h*q-2*T 49*d^2*h^2*q+T 55-T 56*q-T 57*e-T 58+T 59*d^2*e*h^2*q+T 60*d^2*h^2*q-δ*(T 60)
 | 25=> T 47+4*T 48*d*h+4*T 49*d^2*h^2-T 56-2*T 60*b*d*h
 | 26=> 2*T 48+4*T 49*d*h-2*T 59*d*e*h-T 60*b-2*T 60*d*h
 | 27=> T 49-T 59*e-T 60
 | _=> 0
def sumRow(D:ℕ→ℝ)(h c U S u v R:ℝ):=
 h*(D 0*c^4+D 1*c^2*U+D 2*c^2*S+D 7*U^2+D 8*U*S+D 13*S^2)+
 D 3*c^3*u+D 4*c^2*u^2+D 5*c^2*v+D 6*c^2*R+
 D 9*U*c*u+D 10*U*u^2+D 11*U*v+D 12*U*R+
 D 14*S*c*u+D 15*S*u^2+D 16*S*v+D 17*S*R+
 D 18*c^2*u^2+D 19*c*u^3+D 20*c*(u*v)+D 21*c*(u*R)+
 D 22*u^4+D 23*(u^2*v)+D 24*(u^2*R)+D 25*v^2+D 26*(v*R)+D 27*R^2
set_option maxHeartbeats 22000000 in
set_option maxRecDepth 3000 in
lemma row_id (T:ℕ → ℝ) (q e h b θ η ξ γ δ a d c U S u v R:ℝ):
  let X:Local:=⟨c,u,U-q*u^2,v,R,S-e*R⟩
  inactive T (coords (X.shift (a*h) (d*h))) (-(R+b*v+γ*c*u+δ*u^2-(θ*S+η*U+ξ*c^2)))=
   sumRow (sums T q e h b θ η ξ γ δ a d) h c U S u v R:=by
 simp only [inactive,coords,Local.shift,sumRow,sums]
 grind only
def gather (D:ℕ→ℝ):ℕ→ℝ
 | 0=> D 0
 | 1=> D 1+D 4+D 18
 | 2=> D 2+D 6
 | 3=> D 8+D 12+D 15
 | 4=> D 13+D 17
 | 5=> D 21
 | 6=> D 26
 | 7=> D 24
 | 8=> D 27
 | 9=> D 20
 | 12=> D 25
 | 14=> D 23
 | 16=> D 7+D 10
 | 17=> D 19
 | 21=> D 22
 | _=> 0
def run(D G:ℕ→ℝ):=∑i∈range 23,D i*G i
set_option maxHeartbeats 1100000 in
lemma graph_sum {m:ℕ} (hm:0 < m) (F:Field (Fin m)) (D:ℕ → ℝ):
  (∑ i,sumRow D (1/m) F.c F.U F.S (F.u i) (F.v i) (F.R i))=
   run (gather D) F.graph:=by
 have hm': (m:ℝ)*(1/m)=1:=by
  have:(0:ℝ) < m:=by exact_mod_cast hm
  field_simp
 simp only [sumRow,sum_add_distrib,← mul_sum,F.zero,F.vzero,sum_const,
  card_univ,Fintype.card_fin,nsmul_eq_mul]
 simp only [run,sum_range_succ,sum_range_zero,zero_add]
 delta gather Field.graph
 try dsimp only
 try simp only [zero_mul,mul_zero,zero_add,add_zero]
 rw [show (∑ i,F.u i^2)=F.U from rfl,show (∑ i,F.R i)=F.S from rfl]
 linear_combination (D 0*F.c^4+D 1*F.c^2*F.U+D 2*F.c^2*F.S+D 7*F.U^2+D 8*F.U*F.S+D 13*F.S^2)*hm'
end MarkTrace.Short
end
end Part06
end
section
namespace Part06
open Part09.MarkTrace.Short
section
namespace MarkTrace.Short
open Finset
def qV(h:ℝ):=1/(1-h)
def qD(h:ℝ):=2*(1-2*h)/(1-3*h)
structure Payments (n k r:ℕ) (sign b θ η ξ γ δ L a₀ a₁ a₂:ℝ) (Y:Projection)
  (α β:ℝ) (T:ℕ → ℝ):Prop where
 direction:0 < a₀ ∧ 0 < a₁ ∧ 0 < a₂
 gram:Gram T
 inner:Inside T
 outer:Outside T
 lift:JumpOK T sign
 step:let h:=1/(n:ℝ)
     ∀ i<28,T (61+i)=fill T (qV h) (qD h) 1 sign (alt sign)
      (gate sign) b θ η ξ γ δ (α*h) (β*h) Y i
 all:let h:=1/(n:ℝ)
    let R:=gather (sums T (qV h) (qD h) h b θ η ξ γ δ α β)
    let V:=fees T r sign (alt sign) (gate sign) Y
    ∀ i<23,price T h i=
     debit L a₀ a₁ a₂ (P n k) (MarkTrace.T n k) i - (5/3)^(degree i).2.1*(R i+V i)
variable {m k r:ℕ} {sign b θ η ξ γ δ L a₀ a₁ a₂:ℝ} {Y:Projection}
    {α β:ℝ} {T:ℕ → ℝ}
lemma fees_eq (T:ℕ → ℝ) (r s:ℝ) (Y:Projection) (F:Field (Fin m)):
  run (fees T r s (alt s) (gate s) Y) F.graph=
   (r-s)*jump T s (F.c^2) F.U F.S + (if s=0 then Y.head F else 0):=by
 norm_num [run,sum_range_succ,fees,jump,jump3,Field.graph,Projection.head,FilterRay.head,alt]
 by_cases hs:s=0 <;> simp [gate,hs] <;> ring
lemma blend (G D R V H:ℕ→ℝ)
  (e:∀i<23,H i=D i- (5/3)^(degree i).2.1*(R i+V i)):
  run H (weighted G 1 (3/5) 1)+ (run R G+run V G)=
   run D (weighted G 1 (3/5) 1):=by
 unfold run
 rw[← sum_add_distrib,← sum_add_distrib]
 apply sum_congr rfl
 intro i hi
 have hw:(5/3:ℝ)^(degree i).2.1*weighted G 1 (3/5) 1 i=G i:=by
  simp only[weighted,one_pow,mul_one]
  rw[mul_left_comm,← mul_pow]
  norm_num
 rw[e i (mem_range.mp hi)]
 linear_combination-(R i+V i)*hw
lemma site_eq (hm:8≤ m)(F:Field (Fin m))(i:Fin m):
  F.atSite i=
   ⟨F.c,F.u i,F.U-qV (1/m)*F.u i^2,F.v i,F.R i,F.S-qD (1/m)*F.R i⟩:=by
 have hn:(8:ℝ)≤ m:=by exact_mod_cast hm
 have h0:(m:ℝ)≠0:=by linarith
 have h1:(m:ℝ)-1≠0:=by linarith
 have h3:(m:ℝ)-3≠0:=by linarith
 have hv:qV (1/m)= (m:ℝ)/(m-1:ℝ):=by
  unfold qV
  rw[div_eq_div_iff (by field_simp;exact div_ne_zero h1 h0:1-1/(m:ℝ)≠0) h1]
  field_simp
 have hd:qD (1/m)=2*((m:ℝ)-2)/((m:ℝ)-3):=by
  unfold qD
  rw[div_eq_div_iff (by field_simp;exact div_ne_zero h3 h0:1-3*(1/(m:ℝ))≠0) h3]
  field_simp
 simp only[Field.atSite,n,Fintype.card_fin,hv,hd]
def margin (b θ η ξ γ δ:ℝ)(F:Field (Fin m))(i:Fin m):=
 F.R i+b*F.v i+γ*F.c*F.u i+δ*F.u i^2-(θ*F.S+η*F.U+ξ*F.c^2)
def Idle(up:Bool)(Z:ℕ→ℝ):Prop:=
 (up=true→ Z 58=0∧ Z 60=0)∧
 (up=false→ Z 103=0∧ Z 104=0∧ Z 105=0∧ Z 109=0∧ Z 110=0∧
  Z 111=0∧ Z 112=0)
def Bid (n k r:ℕ) (up:Bool) (b θ η ξ γ δ L a₀ a₁ a₂:ℝ) (Y:Projection):Prop:=
 0 < a₀ ∧ 0 < a₁ ∧ 0 < a₂ ∧
 ∀ G:Field (Fin n),∃ (B:ℝ) (u:Fin n → ℝ),
  (∀ i,(up=false → ¬0 ≤ margin b θ η ξ γ δ G i) → 0 ≤ u i) ∧
  (∀ i,(up=true → 0 ≤ margin b θ η ξ γ δ G i) → 0 ≤ u i + B - Y.tail r G i) ∧
  (∑ i,u i) + r*B + Y.head G ≤
   polar L a₀ a₁ a₂ G.graph (P n k) (MarkTrace.T n k)
theorem paid {up:Bool} (hn:8 ≤ m) (hz:sign=0) (ho:Idle up T)
    (h:Payments m k r sign b θ η ξ γ δ L a₀ a₁ a₂ Y α β T):
    Bid m k r up b θ η ξ γ δ L a₀ a₁ a₂ Y:=by
  have hn': (3:ℝ) < n (Fin m):=by
    simp only [n,Fintype.card_fin]
    exact_mod_cast (show 3 < m by omega)
  have hM:0 < m:=by omega
  let t:=1/(m:ℝ)
  let D:=sums T (qV t) (qD t) t b θ η ξ γ δ α β
  refine ⟨h.direction.1,h.direction.2.1,h.direction.2.2,?_⟩
  intro F
  let B:=jump T sign (F.c^2) F.U F.S
  let u:=fun i=> inactive T (coords ((F.atSite i).shift (α*t) (β*t))) (-(margin b θ η ξ γ δ F i))
  have hv (i:Fin m):(F.atSite i).Valid:=⟨F.atSite_rem hn' i,F.atSite_gram hn' i⟩
  refine ⟨B,u,?_,?_,?_⟩
  · intro i hi
    by_cases hfalse:up=false
    · exact inactive_pos h.inner ((hv i).shift (α*t) (β*t))
        (neg_nonneg.mpr (le_of_not_ge (hi hfalse)))
    · obtain ⟨e,f⟩:=ho.1 (by simpa using hfalse)
      have aux:=inactive_pos h.inner ((hv i).shift (α*t) (β*t)) (le_refl 0)
      simpa only [u,inactive,e,f,zero_mul] using aux
  · intro i hi
    let X:=F.atSite i
    have U:X.V + qV t * X.u^2=F.U:=by
      simp [X,site_eq hn,t]
    have S:X.D + qD t * X.W=F.S:=by
      simp [X,site_eq hn,t]
    have hu:=restore T (qV t) (qD t) 1 sign b θ η ξ γ δ (α*t) (β*t) Y X
    dsimp only at hu
    rw [U,S] at hu
    have e:=seven_nonneg h.outer.a h.step (coords X)
    have base:0 ≤ active T (coords X) (margin b θ η ξ γ δ F i):=by
      by_cases htrue:up=true
      · exact active_pos h.outer (hv i) (hi htrue)
      · obtain ⟨d₀,d₁,d₂,d₃,d₄,d₅,d₆⟩:=ho.2 (by simpa using htrue)
        have aux:=active_pos h.outer (hv i) (le_refl 0)
        norm_num [active,line2,X,d₀,d₁,d₂,d₃,d₄,d₅,d₆] at aux ⊢
        exact aux
    have ha:=add_nonneg base e
    have q:0 ≤ u i + B - gate sign * Y.tail r F i:=by
      apply le_trans ha
      exact le_of_eq hu.symm
    simpa [gate,hz] using q
  · have eu:(∑ i,u i)=run (gather D) F.graph:=by
      rw [← graph_sum hM]
      refine sum_congr rfl ?_
      intro i _
      unfold u
      rw [site_eq hn]
      exact row_id T (qV t) (qD t) t b θ η ξ γ δ α β F.c F.U F.S (F.u i) (F.v i) (F.R i)
    have fr:(r:ℝ) * B + Y.head F=run (fees T r sign (alt sign) (gate sign) Y) F.graph:=by
      simpa [B,hz] using (fees_eq T r sign Y F).symm
    rw [eu,add_assoc,fr,← debit_eq]
    have p:=blend F.graph _ _ _ _ h.all
    have a:=gram_pos (show 0 < t by unfold t;positivity) (F.ratios hn) h.gram
    rw [← price_eq] at a
    exact le_trans (le_add_of_nonneg_left a) (le_of_eq p)
end MarkTrace.Short
end
section
namespace MarkTrace.Short
open Finset
variable {n k r:ℕ} {s b θ η ξ γ δ L a₀ a₁ a₂:ℝ} {Y:Projection}
    {α β:ℝ} {T:ℕ → ℝ}
def need (T P R:ℕ→ℝ)(h q e r s g j b θ η ξ γ δ L a₀ a₁ a₂ α β:ℝ)
  (Y:Projection)(i:ℕ):=
 debit L a₀ a₁ a₂ P R i- (5/3)^(degree i).2.1*
  (gather (sums T q e h b θ η ξ γ δ α β) i+fees T r s g j Y i)
def answer (T P R:ℕ → ℝ) (h q e r s g j b θ η ξ γ δ L a₀ a₁ a₂ α β N V:ℝ)
  (Y:Projection):=
 combine T (fill T q e N s g j b θ η ξ γ δ (α*h) (β*h) Y)
  (solve h V (need T P R h q e r s g j b θ η ξ γ δ L a₀ a₁ a₂ α β Y) T)
def Check(s:ℝ)(Z:ℕ→ℝ):Prop:=
 Gram Z∧ Inside Z∧ Outside Z∧ JumpOK Z s
lemma change_sums (W F G:ℕ→ℝ)(q e h b θ η ξ γ δ a d:ℝ):
  sums (combine W F G) q e h b θ η ξ γ δ a d=sums W q e h b θ η ξ γ δ a d:=by
 funext i
 unfold sums
 split<;> rfl
lemma change_fill (W G:ℕ→ℝ)(q e N s g j b θ η ξ γ δ a d:ℝ)(Y:Projection):
  let F:=fill W q e N s g j b θ η ξ γ δ a d Y
  fill (combine W F G) q e N s g j b θ η ξ γ δ a d Y=F:=by
 dsimp only
 funext i
 unfold fill
 split<;> rfl
lemma change_step (W F G:ℕ→ℝ)(i:ℕ)(hi:i<28):
  combine W F G (61+i)=F i:=by
 simp[combine,show¬61+i<40 by omega,show 61+i<89 by omega]
theorem check_paid {up:Bool} (hn:8 ≤ n) (hs:s=0) (ho:Idle up T)
    (hd:0 < a₀ ∧ 0 < a₁ ∧ 0 < a₂)
    {V:ℝ} (hv:(1-1/(n:ℝ))*(1-2*(1/(n:ℝ)))*V=1)
    (hc : let h := 1/(n:ℝ)
          Check s (answer T (P n k) (MarkTrace.T n k) h (qV h) (qD h)
            r s (alt s) (gate s) b θ η ξ γ δ L a₀ a₁ a₂ α β 1 V Y)) :
    Bid n k r up b θ η ξ γ δ L a₀ a₁ a₂ Y := by
  let h:=1/(n:ℝ)
  let Z:=need T (P n k) (MarkTrace.T n k) h (qV h) (qD h)
       r s (alt s) (gate s) b θ η ξ γ δ L a₀ a₁ a₂ α β Y
  let U:=fill T (qV h) (qD h) 1 s (alt s) (gate s) b θ η ξ γ δ (α*h) (β*h) Y
  let W:=solve h V Z T
  apply paid (α:=α) (β:=β) (T:=combine T U W) hn hs
  · exact ho
  refine ⟨hd,hc.1,hc.2.1,hc.2.2.1,hc.2.2.2,?_,?_⟩
  · dsimp only
    intro i hi
    unfold U
    rw [change_step _ _ _ i hi,change_fill]
  · dsimp only
    rw [price_combine,change_sums,fees_combine]
    exact solve_spec h V Z T hv
end MarkTrace.Short
end
end Part06
end
section
namespace PlaneBound.Data
def columns:ℕ→ℕ
|0=>0x43319104a332a0d04680299108433120c462100a8102615018488c55130986a1622090281409810ce152b0506e381b0d48a251a9248e381c09c2c36130544a733298cac351b0984e28148a030191b05c4c26
|1=>0x66431a0d086341a10ce04322108a443108c440142b154aa240980c8a35220502603139548a26228944c15120902604129146e36130d46a351291c8e282309c4e26040944a633218caa341a8984e28140dc10190305c2c17
|2=>0xf48a3d5cae482bd5c7418a41607037a405c4e073311a6f569b4a6d177bb9decd782bd1a8c569b1212e58c35613197bb9a2ce77b46a12f97c3a1cee86c395cd449b4d64f068bc1df309853e5d2da7bba1b0d7
|3=>0x68551a89828351b05102632a9108644208c820253b95ccc451a08cac552a1106632149588c17230d84e34028d04624130d890471b9188c461b1e0b049140645027048984c933b1d4ce462391c72391d120522a1b8a04e28
|4=>0xf4823958af37ab95c7418a415e6f372385c2c072b4da4d569b864d176bbda0cd782b9188d469311f2c684315f3097bb9a0cd77b429f2e974361aed864315cb539b49a30f683c1dd2ea75ba5b2ca73b6190c7
|5=>0x68651a8d868451309122642a8d08644208c840343b99ccc452188ccc652a11046221c95c6e271b8d84e44120d06404130d892571b918ac37231e0b2491c0a45037048d84c933b1d8ee462b95c923a1d124723a1b8e04e38
|6=>0xe58ac15cce483399c9428ac1a08f472c05a4d07ab51a6e571b4a6f1883b9e0ef7833d5aad57131614c78cb19f50a74b9e2ee87bc6e14ea6d329b0e964b59cd639449e53078c421f4eb7e3e594cb7cb65f0c8
|7=>0x48551a8d446451305102542290c6624180c420243395cac441184ccc552a0d044111c91c4e171b0582e340205004141309872481b8d88c272316492391c0643027048182c9233198b0462395c722a0d8e4521b1b8604e08
|8=>0x146ac55e5127bb5d26bd0d95dacd36a35124905abd5a6f379341ef34ca54e275099cca6110883b9f3357cb3dad37abc55eb137a3e32f54aa5d2671399445defd6d5622f7499ed2e5f2d9fd2e972b8e46e390b
|9=>0x14a7853a1ceeb6629da20f25b2592cd23a28868366cae97236030d954a8440d82c363eaad5087451e0d468239608e471b0d9cee863a9d70974cba5588d3d130f27a261a0b1256db2578994e26cde7c47a2d167b361acba5a
|_=>0
def value (x:ℕ):ℤ:=if x%2=0 then Int.ofNat (x/2)else-Int.ofNat (x/2+1)
def unpack (e b:ℕ):ℕ → ℕ → ℕ → List ℤ
| 0,_,_=> []
| j+1,t,v=>
 let w:=b+(t>>>4)%32-12
 value (v% (1<<< w)) * (2:ℤ)^(e+t%16)::unpack e b j (t>>>9) (v>>> w)
def read (d v:ℕ):=unpack ((v>>>4)%16) ((v>>>8)%32) d (columns (v%16)) (v>>>13)
def continuous:List (ℕ×List ℕ):=[
(19,[0x38238a9825677b03740d8ca1c5462db087b2817a4a32b16f641b8e08f9686141bfb13550b940320015808c031804080e8e0650e47908338ebf2d5a48999c1c043520c38618034e0880b972803919caa01912b8c27e3064440a505acd86770d939e41ab395515e82930259d21880a3303490ee409e8f5c5f7af0cff4c982ce8e3687d9ae1e3e7885833cc450a8d08b1042c0dfc163671e81251a00,0x129e6d1cb14e8763adc25b69a2b8a08c950f25730957553b0e0c2e341a3d9bc24454230009d4814988e8b4f007024011ee6b022019821bae772807b0627038f8ad0d080682b20ccb2887f725991c0add22a83e00205d30a4c01340,0xa449607e1a49d8744512185774908b2c009154119fe0ce22bc139d1d44ac26d435726eb915d5dab31465629a60ac569301599890f1461c33d88463eaf61bf0ee10c060719902708418311b0d4249f1b7ee2559e2c43d4edb3ce8a40f40f8e461161450,0x2c0a801f1e87cae18af03145d7ccb090c30816a122d8768c10a32363235ba0526422a00387e82d0089adc0098c44a0c0608720121139b36ed04e02013b7e306143c2120a90837160,0x4edc07b093419008d845773e808c4ecf15ae07b57fe571a4e8f26a9c6f0200700301e0f0177ffc48c4873ce9224e11b8e76a2fca706234d3238016a1f00ef1f50d858c1a9485036c46d2ec6301d3e9c9a8ccc2e955b24a20ef4c3ba63865eb44195897866b958eff101d4164b111876609f0d2171620,0x3c2a00b71a54c3d885c38514d86062526f9bebce08714d5287141d365b79b94d0e6372516e2030d1117b0414d089874c089f7265628209813b080131b5b42c0419aa11ec881c03150,0xc935c59760e262469b9e267adf738912b1c5cf100e909cbd4b3304e8e8cba0d432846d869804d011cb1a2d5637c6c3421394420746e7b4c8a18303946a6975c08b5a8f4db9e8d8998923286b7971d6f250,0x83c41a00eb830145095cd1d9af768e9891039d0c003b2cc1552dfca404b05202e5243efe3b5b4c3138b44dc99710b858c181b8e8f70,0x5792a61e66a401a8352606c484848a3c00ed192c12096d1da118001442040584d5654f73e20d35a340ee23280113c8e302aa50128d542ac00d2148d39f64d17e617a94a1dd7025045320a942b28388e80635f7848c8222ec1066c8cc185992c2c85f430,0x9cb20644a1343120da3d013748d86575310c0414b07be5580388220096d72c2862098402ba928af134488d13a2c218cd128902a2cc229c3b32e92d70929060,0x1757c9423152555a8c5a41a1dd10af09c28439d6203930b051c6660220004005a0a410347640ead38840ba02aa50621ee339113266d627b2e40600c6629aec86034408c185912d160,0x4008f23845304228128203a282424123064c0200a3103007042208e2086304b24a57262d043700824550a6ee80,0x104470c48450662f7419632b20620820626611420801052816b0c26b318561608fe1720af0082cf8e129d17078acae59293402b17d12093090150823f2128401b15f41a7623c2d140,0x28a244661724b036030cf9c318b46823888228c6b537c29880a2a4a8718233e02a0041a018136084190608030c4483084302a9910f70,0x284c312a8fb100ca0c8d20e926a9165044cbe3d4f8b01d38131a5f10d9103d519c5c29c11c705a3c73171582854cc818522444356f70,0x143a3181f0080ea0f8043103303633d01f390421c4404a84567202042012128108902d90]),
(21,[0x2261024bc95196e046045ea5576c7288c01577279fdd8f0c2c738e8510383417f125e313e39252583b8a010cd17d87a4b0e3b2a4015b0076c041835ca036078368a00dd804f20274771717da4859dfc2b64396ed35c4915dc84980fa9ea04fae8b8113006100a7c0adcfcaf20112a93417c65c142148aeefdbc759176b371a700bab090b629c71b11a26800eb20ea5574d93dd3a998d2cee56572ddf5632dd5e57593c68663787e620cbe52c413e21c401d351cc98dbc5c01,0x5888f0203284e3096247582c0073557df778e910c8ae0d09051b48018dc8b6275a4a8126c86792de9ea1df5f2ed501e935bb3f03ba624344a046c3c935e20452381031400390e263cc70a649dd890650a9e0272b98112c1b6b010598ac6983937708a056e3206d294b0c0e0768482c865f6b67d4503eb0a4ca308d02810c51556662187ce0d7731,0x452838029b074f22e005919823f1d60fa84e0f22034b82fc03015299f64a2d7882296352f35ea81b52ad16cff1ab5ba86f44a3b9f959a0637183683c1b7016101e8269b847ef4f03d926c066232252007c871b360a6e5f8b0c25145754f122e2da8ef89be34123a7647579bf19a2e43a5b0832d6fa00f6b525b6bbc2f88d04cefd42ee6b04cf741,0x5cc8f03770700460a490202007b5087442110f81a62fc38220805da3024817e141cef462bebb833b82a9f870cad46048f04b83426d0db1163e85c12e3e2b86a8ba9089560761c0aae87a00308e01e422a250e191d034734282a9a3cada82e8f1be38ac2d88c33840cad01d09c3ec012e33293551,0xbfd646b244bc147203682205b3508a3cf6de8f4822dc47d00dc6774961b5bfa7f04437408525976d8b4bb1f411783a80f7000e8619063743030af02df27ad22982ac589b63a24a98a1db544618df352a97b264402a1aaee991d54d8e0a802216958bb90b2a130f1ede2d3ca344d5b701d215da5f605ccd1cfee34fdc023c776cbba7b56bacd5d3a89479a61581a2ab1c8c64be2b0f5b3ccc9bf911,0x15941a4eea867812bb3091dc3313f8d95c1247984ea2e5419c3851eb7490d04c31de005506aa36734fd8a4cd09505d03db23c8c12066621870c5e76c240cc948e27525d44391102bafe20190e0dff1c264420017021a13011286a1c711423648bac5e2f9e1e4040239441,0x31c34508702311889b0ef0de8a5bcc02bd57e419fe2a03505d631841477927f1bd825aaced5b1d8a47d53d812f20041a616f1f938db442910511f39a111891889c87e861c541339b30a26350838934611e1846aa10cc241508a5e16c040261eef7173c0a8f34648c5f91d70c5f7a89ea89189551,0x4786e1db42b1931be660ba04d4a5505bca5543a9c30b2565d814e51397f5a12c0232e74ae5d8772fca141b01b9e289b8233551a9ffc3753d81de1110a5026356b617b2f4fe71067e0a4ac2d64d06520e1c397082041261,0x159179048bd4b5b2422ec43980d4c142ad83e802ea2a3c60e08c1a72c2036c5335728ab78750cf1c909248094f06d0c999c6240d28a1d42a434863629657891d9b5e948049030b1dd8cd139472414026918abbea74a17d85662c81d86042aa81ac122d4a2fe242801e9a76887c830719034558c5e9a0f635da0cfa25d631,0x6faa572a2c2b2176da7f86ed0462209e32dc8c0a83b192d50906811a3dab2b6c0a687e313a5ada64f19c6d7843ea0bb83cac645022db92c7ff4dba81264414c6359d94ea77d16a55c9c8812c8710a1437d136ca913d3657677467d2e7a548f351,0x8618123e8c7fead0cae888874ea1dd210958078349ebc2c1e20a4205038f0db3ef2021994e11bd0b737c7917af54b1ec5842be8d86329e7004060d838198c0ab986398bb13880d67720be06186e8e106ae32b64002bc89ea1fab103191a2b7361,0x8dc5faf2d05f02640406a6f391f1016290a0257923290a0409ab41a6ba23557a090397a49d419324e5540cc6228cf1088a815a0a5d8e93c83c7bdd049b615202095b2b12e0e1e5401103e9171,0x2a520147cd68e5c75c63586099630e10b9f8df96e62790f9ea021188984420040504d4056c19e96cd876c609e4e295303c4ac7c84b980632514cf48e2f884e5499e74cc304060e1466435726afa9547af11c60bc832c2e0064cce0eb8cdce324a63f492830638294f1441,0x4625b4b46a2d9130dde0088da9d10a6d9dd0b010a131b03c42c0789283702038848027ef3da44b2ba14c19a517a0a0b0b539db55b7972edaa0d83b871141a81a36248504082006302c06154045841341660210c0357261,0x789c814f49163e374400e49ca1a4c75d2c097247d2c1a42b099855a7100c0b8a327a86d1b8b28788ecac13450b9e9f02080c610bc03cd252344ba74570490943aa2223ac6898a191e20b041171,0x656c15467319e8106e3cca84516c48083164b68e66b1528a840570a37a1620c20f00aa34510e38b85daff2321e28110802e965442384c3d0412b38835523aa8048cb081]),
(16,[0x2b8310fc38ece5e48510aeb6b7b891ebd34d377778b8de03982a1f12036158d28f73ee135bc98cddefdcefdec3c640d7020e945c2885a4262ed3e1dca3342e97568fca2428588ec7017c6b15b437f4405c4ff4213d1da6e2b4c1b6637804002320da2de38d0802,0x24b82e1c034c304b7446a4100c0978d366f9309d827ff25d0b66751d972dc262590138b1d499e786a306bf702b4200d192f53317aa3295be06a108120d888c4142412,0xfc17434c79dc1c4528022c5c86979f249e19d991736ae17efccdd083800721a2e9a0eb9a148b2ab3501d03101d016480800884966861430322,0xa5964780f1c2f70f91afe6cedea81bdd5b0e93ce41ca160f285cd2e28c791fa8a98f98468c0c62082ca68d29c8b8285dca00d8434a74cb229212b4b6243786c61b00d632a444061405d61868441997518f854e612,0x90d0a18ac64b0346e8082580625d452888a5800616084a90c254853082932088981119c6972581628c00174d17180222,0x21d01b480240aa1b038c0190402006618920a04b2d9621a407872c85824287100008126468a132,0xe2017f272d99142a72b2294840029d2356924e11aa5c53855dd01a199898a93b257c605818a73141e97b13ee68e58222,0x8121807d14860491163f031a50a6080a44a172201c21e414484cb288032,0x9d4018080820009102050c920020100a200020200000a048200c0240042]),
(16,[0xc5407dc119137264a11d99874893e26413886cc590b010741784a01cc33d500a42a02901882a63712cf39181000960754c14e42a8a8454904a26473c711110d8010290285c8256045a46c62d87bdc9134a272f52233843c861d11104f154dadbb6bb3335c040421412cf06a00ca70e41eb0222a04082c242105503,0x27338d69ef07bcfce4786ac1f0e19004a74a92d7799984f3c1c9199982bb4f07c20e14f34258b12776f7fc4404b02f6c94004fd440950109463a283c90652c78412c4702022d21e19b013,0x16c548c1fe7a00c0d766388a8a092866b50eea57e5e4954a12b854823000d71f9150e8f19c83098e02a2d5f0bac84e25102a83c25a39c8c240e48a71c069048f23,0xbc3c2bc7c9a00386f00bb5d59a21aac6485a07520857a14864209014098c0911d6050080b4249cfede4e06955db7140a4201416c4b703a50537388ea07c20457c7ca711738153e142c29018079d028f86012ef43a9da056d5ce29283213,0x185a584029ae0a284533230c20e482c00d1c140e52546002888ab1c682a458b02451481b2c139230586f8da18c45b241e492d6180c0e23,0x8c198d1028436b84d1d41c69270976494f528510812a42dba80ea70ac0c3131446308d0b205564e2b942f28d33,0x31514f484236985e330e4883a6f8034a106408414f56310e30683b4c66c442545225238a1c31f225873b5987e491868515f960a11258a8a94e06956c814090f23,0x245460a40408811024400028b50a33a4933104d0a6e084394e907840c61000429434c33,0x12a888040134a2c018621014741142c101a8a01a8a0c010041603821c10800698522c43]),
(16,[0x211220e9da28bee7c9f326862d33340e2e89e79b84473d28218380a2260981885095fcaba59a6b465b32cd3d14db81c16c117a6162c7878fb8ab6363278ebb0c8eaa6e1666d49301565617c473f8a26a15da8993c8c3403a908134fd445530b82a8ac4000428dd0c8904,0x11eb6545f2be51b39044a7ae0e410688cb0540819e750072426788c1f7375313d00c1b49cbe101748321422005642d278949a9a0204c59f4298c0a414,0x9ccc01ef6981c8b2604a2e9660b142a1aa219c4ccc460c1860ac0002a0424eb3c364b5689818815048b3248291033848418324,0x86aa99891732fd3173dbd41b56b3aeeb2647a444b1526588dbe460c072c18facf851c30208704aca8abd1b2488ed45a6ea3d3a55b5433bb538cf036e06c5e4741be2a940e79424dc85b992e3d6614,0x412904e807d0565e1231163b1c8c9248501205a2aa846a88580f8224120008410e4d1268020a10864224,0x11148d100885c985000126800102409203053181ac6c4900800100824c24880134,0xa033b503b1cfc2b00323c2938a002660c80804342041b926c23003160429527a329cacd5e0aacaa811f9c2e27d499b60c78324,0x1a9088eaa098919e3a25a18c07096e6003c224826ce00034,0xc4301040000000181000081010000001c1022240000044]),
(16,[0x91c062ded0de645f0348591a724dde3ae1903e58681698380e80e63de8e059440880930c9fb24d8d7c8154298696a9db4c55405e20712631e25c6588407128245436121099ec383c6bb4a542a90fc0740a42cee3c6401447ee016f0125aa31f5130239670b522443f603f4148ac3cc16a140dd405,0x1d1a9060a24e72b765d39cc8624082ba451aee9b205881cbdceb12d5932410368e19c4abbad5c8a0ec42e5860c30f411960629e89e0d02f1361c2c52498410b10550af15,0xcc90443e6581201a87c028c0082a4e8668868e89534df497ec0824956198a41a98418909cc95c6bc99c8c8628d052729450319c5346a0a844e25,0x3052719589a42a13b0be93d36fae64782c44b8536401b31e280e866d00094708020ba690cb6b7a1ebaf784845ab0202bf788624a7fbe2945e4963bf4d0d63ee0577f62fda196218774402d0cb883d2c9d57946b3e77115,0x141290a6220118611b1f11a3a60002a6f3a5015a31a98dcf74893b593103df520f819281a06c90e70b1c69a514f0c2d25,0xa2115c1001be1d3141489610110612a4420111487ba2502930b0d3329a0a62960055d0f88c35,0x2a7072aef25792817312a4d381074680401046cc058a836c3a5118029011b5b07d949041379745ac6989a126a51d839a4c66bdc9157219e8ce25,0x11306c120218a100364ce000700c0027181591a152cb708200d9410401060d902141002e4c35,0x7c86380e109081a0060c4000000000256000000014c1880000202603820c0c82002011002c45]),
(19,[0x7251f2f8dec9b25f64b2e4a82abb72b026685ce8c5ebf0e0c03d94b704b83bc610bc0868c08f9f567c57d6bc9359288a5e0fe55e42210c83f8690ae53f8747a129f271156e5cf20c4a88a1fd514db15c05dd830eb1927748eb5a1c75a6a2c663a702f08d6ad13d3d23161902c17691c0bf96563f338a06,0x179687c691cb2dd915e48922425a8918b4020a99262360010f437ac6a0e9247daddf37588849c2f92009c1704ff4718d082c086047121e943f2a81bc2228c023738281b011b10c22516,0x269ace2086da72c80304382a054300231f1541b59513404af8e2acea294b6a74c49a0582e1c2412e201093f473510cca8a6488489320003001037034451703a1830fd3c286a89154526,0xd58db1ba102f126da6173be6a16a4b1fd42f61596d6c4d2a2322928dd04b3c9111e99f8a45e533c140430205b233b162e1bd7338c6238996094f9fe63c5a89165d04a5ebba65dd095a11f0350590fc6dea0828ab0c7464ec0cb6726,0x51b93138b2162e0dd49528e4d499a79c2c8fb119d50c2598cae8356f68f129600c98a27a3355a6083501a8809220d1601483213e468336,0x5acd04b79501023633d90140010804aaa2028991219862d13c527a0eb3b7da11c43ec402ca2d2080c2b5aa448246,0x171e8fd1889f83d071184614eee23078e98638a614a4930416cce7528a4f64d11108f1bb094f9b21120c820c9779201e5478918c34a07b62f080bb0810c6ec436,0x208f78d981c12c688e9e4980c70c39ab1a804221c4b28100c5200941021c920404a024e146,0xdda19820d51e8c006ca3d34d286e3c54dcb0a0fc40ca51430828056]),
(18,[0xd74024144fc0d351398ce4e825632ee86a7e6ef849895930e9204e06005901b3139cfd12a2c40f083c212492b64df52988097841a230bcf429c5b6a452fba0be8784ed18723f25c0161820a950b8f5789693861f278ab4c4c56e6454172410483df3b436c86a29e34dcd3ebcd5452fccdda0cd096b23b9aad218f7c2035d0c78ab12ec2a888c31d707,0x8cdd1804342d21193ee13cd868f0f60020adc36d79baace026491b48c4ed03229082e3a11d88126499915ec4ce92cd5789232ab26b0c4d845f16099ae66922f26c21818a22c2d52a10891d2b8f117,0x518861b90d4340b00a6c153430b141826d5211683f92a0d54a4ccf83c8a5638188cb27061028498210452cdb9775145810509909ca5117ab2873a0308c9e941616c125027,0x2911e4549f0e04c3825db13a55a7ea5dfe9588c478982925812c54e1402a0457818a32d038282f179fb856bc70c99b0cf4809a3e0702bee6d85581c78c58daaf1a1c37e73a2cf2da014dfcf53cf85911ea38d14c23064e18661296aa94d7e29c7327,0x1e6930052150460ee8f33092742b5063e81590bd5d81cb75a3e8d150954012e1d39f5c60c208f64c62daa18d61a7405184621c48ea876a88658a32001d3264c6451204b027,0x141c54b31a6182806121c564018921e6c22586002040915d2d088b4c0e4962210a0da9289a86aba44db65f1ca2ee3017089826244c504329e280f37,0x3a7a358ea9d422ca10e18405f1768e6049a148d844c18d666038d38b82e561c23043f86871bfbb4d32bc0006fdafc3de3ec209d8d826c49c672930827d01234482bfc09037,0x11541682160c042031b08604783824e08d820c98644e085a1412884758b08064048244ec311c223234e4800502000284e47,0x1514a24b0444242f6c421a038007d2240c9233b005206d9acc2504319b05e18c1a82882c14044d47])]
def fixed:List (List ℤ×ℕ×ℕ×ℕ×ℕ):=[
([10,4,3,1,257124,223177,-465,706985,0,0,3647,27443,39638,62326,38808,53687],17,0x1c9237d37a91e6f213c8cb11d8d31abb88c000100853c0198c2806003404010020981a3a84cd4a0f2286cd59055c392260009615044c80b1c1c7893034844018cf8216eac84905d039152d05911e9bb1e9c4923cd61fdc165db40ed480660520491176804308,17,0x23b27673bc7f4f538a4de085297572e9ccb7800900038c1802ac15c258a4394c94408048623f19dc08023487081b106c6bc683419058b8400104b6e2245d10c512a320eae88c0b6f25e9b100981808398c0baa63d8f71ec900dd445636c8ecef1cba133232606353a08e581cf09),
([11,4,3,0,227445,259912,-49187,332863,0,0,5470,51918,33278,55302,34969,51306],17,0x10e17ab7c87076a2926842b18c9d1a3206d811da202d07180e2a301b0d5093ab2d18b21c81202637d48e84d169871e45d000800082422005401480b00380800935d36cf368f195220285741340916da916ea366db305d2be00a50110d2e6576a81b4d4624308,16,0x32aae8936f4362c623212fe14c84cf11b01cf57d82dcfb4a6f9ff58810917a85dd9042c0c4184342f1818406188c88e5b8ba514dc5843aba8e22e2a692f01b20122a8334fc2edf86940c6f4fe879e6d06914e263924836408d09),
([12,4,3,0,208086,285427,-4845,658203,0,0,8949,23315,28515,49806,31076,47868],15,0x4337717aa131e08c82840a91009369014083e030c201a04c18080092884c0e083f69e110b10900000800883541f40e60f26a90c21f90e88d8be2c260a02090ecba3b3184aa354d1d088c1688603396340514108,15,0x5f053fcfc09ee2a8049ba65fe8f2848075bd86766c37e1892b921fcb2c044301e08a2c4250a38c641a29e434403c838ce490d249894f6036810da10a46aed1ad006c1b661b3bb06d0a9a1d3386888c09),
([12,5,4,1,267387,243372,-519,616592,0,0,1671,28206,39021,51705,37908,43770],18,0x2a612c5c02c02fa9729b902623e6391c1224b2000600e3f400c6086005401701402001045378bc481aba89a2e82e8aec915e9036430019c764316383abc539ceec2851cc04448f8680d29047832c1315b1f02631356d29ab7053b62ea12d9a311aa81193081f471016998159c04408,20,0x1fc09746bc3179293481255ac1252c3fc0c06f4bb70fb0316619b539b8130560242ad09dbc5d500800468c8a268fc0100024a205b008840d00cf04e03c038020080876040494190422d044c4488147a860834119c8433c6680c66c6a2124da5176a08d381f5a70402dd44ae0144dcdbbc31aa521b40aac699a0913567699029109),
([13,4,3,0,194496,304643,63362,623199,0,0,3159,1198,24829,45412,27591,44422],15,0x2b19dde24aaa985583c5c1dde9cc406b9c0db1804000408025a4381e707a92460a216000888d1ec0e0104288d54b82845ddb85c7040a14289b5654f4faaaef24b2aa42a8c8946a8a8c008,16,0x58147007d8087000005e60073400000bfeb00f2c4069d001e00628091e80de01970580800cb800c4c02fc020000c023801e781a6a526c3000f8013c00cd009001dc04e01701100a80c80c00bc23dc02b420062a0001e000100ea2001a04640226c015380d2019c08003000c8040050020078b9403fd0089b80b4c0462009202f204002cc04801b00292039010004e00c029309),
([13,5,4,0,249515,271380,-38818,484116,0,0,4280,50240,35579,49598,35929,44216],15,0x6216b0d922ec64ea858976c27d5317050cc3a030713a298d9920e92511781d224328b333210a6f400800227f47444d668347186061941dd9226ba6405040120a1a82897d3410737f6aa6297470569a74b78c108,17,0x140c01903400022017800f720a47552f08d478e13587aa14a692c4b7d39a18349f43fbec606541c60e2878cb99971f0f3640864404525f0198a7514b5664e29d5f9ea6281c847281c436d9965e59662a6330c492d3633d84690c60a354353209e04e09),
([14,5,4,0,234562,294050,-10056,540123,0,0,3586,26627,32284,47058,33503,43305],16,0x7e3a776b63b710fbc8882c0216046a0040256005020020000808009d091015125509535339ca24256000244fc6b4416515178cfa47d259a79a26e4e4c266a14d7a5361c5af4489595ba216fc6046967c0810108,15,0x4020140400120120109a0a6f5c78c42396a9297648442e340d24313ddf44386f20ea0bae1471ca4323e8c9241a3a3976da12c8b8249a4b7478fa0c6534ed4d50130b2568996e01942425d3608988c09),
([14,6,5,1,275311,256124,-389,590714,0,0,1549,26993,37747,42792,36759,36469],20,0x7b20c014b46e94a36636e5d412168eae101a2df8fec8005000e2e7004a44e0e80080000008006800c10475f3584914b1b0bfd128479ffec64755e2e235900041dcc707972f11fc871e55a480b0c23000b0b26c4309326882c188c60ca733ee3d2ac30f42261e882dc64e4a80b46ceb9e6854160e361374e302207c21a162004608,18,0x1d91a85afbb928503056e0493923a3c2acf262c32aa897b2e6096882446827445a408048642a48d608026484b429316c14c2e03074401022a104aafc26b219d322a1dba9ec2dc614431098c0280a78268a4e952e2bf5716042c4ac470ce5f0bb2c9da1d2a47ca95225dac018f09),
([15,5,3,1,263714,239695,-40268,317009,0,0,4883,60310,29082,48994,29294,44490],15,0x601aaec861eb60c844078571eff4320a6f82504072bb6c369080999bf10439345f41a2352902c9e008008439c5583fe612eb186a5a7386c6a52ba7c140a191009a4029f1a9383c1d549852cc8e2e9e15d720108,16,0x4c430a4f998d9048265644a70fa2d8358321f94f84c3f68f0fade63021132b01f9a0a3c07c0dc20371a34d16bc28cd2d20c130fec2b4edb41024e02a1b50191081290a20830dd062938b161a87595680291cc47daa3808544d09),
([15,6,5,0,264304,276387,-7736,527824,0,0,2838,29793,35831,42778,35642,37807],16,0x9b25771d0732a9708f0dcbe350840c004305f029710d220c585838a50a1453300f4884d805d26040094dc28188d85ee8025ecc2a61c428db89a264e67507b22a1a8a88d9bbd852cde6c625b05e2990d59b08108,17,0x100200b00c0001a00a000ff4ca66953161300fe1ea82e1bd428a349fd2e4102493387abc4025724a124894cf9a12990b2220a423de92c13254e8b541b8acb09d321d860435907864b422793cded3ce150b1b82eac0e1ed0500d24a2254c4e26a604e09),
([16,5,3,0,247852,255813,-72736,359931,33532,28094,6344,97933,25912,45579,26640,42053],17,0x15f1a9b17940fea4628807a167ef18bcc628239819214b206038008000029837f5160e2c41342c44c90f09f28f136da2580080010629a08641b68b50688ac058d9b251ecd8c08da421ab571ee0276da276e5bee5e51840ed0090936781dc2be5c16292424308,18,0x50803b901d49a4e1427c999d382e8328bcd856351bff4b2c3aa879869b5e881ddd2180c81258abd018061983f82271344a4a22c198d8e8888310e58e1d24102b36d2aea444980df087e5c7e3ecd1344692079515bbe4ade1a4b9f28c185be4f668c3cd82222be221689e5010f09),
([16,6,4,1,281159,253713,-4097,524910,0,0,4196,45143,34025,47138,33706,42007],15,0x701ef10a42ae30fc86c964020b44560061437018e20640e42820189ab1480b044f00d2f1294a28200800423f07743823644b04a058f332bb1fa925c000001128da4a39452eb0a07381a80510504898649898108,16,0x450789d3ad7585891c404836521fd55d695163ec53814e498b1704de908d3182ac904661d4434a0553220a96391888ee48bba0eec27375a348341fc762d4d4b8823a01888c2ed1864d9b9a370efbdf3091ccb49fa11332c18d09),
([16,7,6,1,281418,265701,183,587814,0,0,793,29449,36602,36132,35786,31122],20,0x87d0c3f5003610c5e673a77ca29d94e4c5256fe95cb4003c00c349002859615800700000070090014106268584ce46ca191d57b85eae77ce5edc22424ce0003acb100723ec1ef94ca03a4d025dc7b801e0b5ec48013908b40239cb30de35806df1e3502626a05041bd60b082e2769cb62a6c0a91921a8d98a5449721b1ed004608,18,0x16090041baab1ccbfc4900373aba23c70cf731a51f18aa11e603188238321fec48a08049242758aa08027608f855332c17438020d48010236104af3c2e4322593311d56ae42544d8427193c1545120268a1786245ef522f84af432c548b06f2f088219e2885728613e06c014f09),
([17,5,3,0,234983,269706,-66086,255173,0,0,8202,79292,23292,42666,24306,39802],19,0x4e43b7f31a8b19f5bc271e1d2581e62ffa2b4112392574b201639a08040000040080002093208680b636adc97c6e53ca32171ca76400800085099d42e10373c88d9b3f6dcf8a68906673c291e06a920380541a807edbe3f705693ab4c3500d31ba8e55702a70a116c0189edd940408,15,0x28201556c3074b442e082b9109550df989272e438bbfb186e99a4590210989dfdf2081203c0b42c17121450e3a30d0a2485cd085c1a2a49fca71fd44c6b83540b1398c20382dc70657f970104199465904a0d650a01e0624cd09),
([17,6,4,0,266588,270063,-34431,431328,0,0,4288,60127,31242,44996,31557,40856],16,0x902233b9e3f0952ac8cb5e9304337309eaa3710881b428f591399aaca1943d4061296316210b3b800833048d08cc5ee8133b184e7a349dd9a8ac27e5d3c42136da4db9ffee244347569e4334a040a41e1790108,18,0x18d95439fb270f4ae6370c293a0a33c3f0ed54b12d3a3ccb76b65902abb86f7d21a0804ea2784bde0802440b143bd148b14f05938129b8a50104f0a448291cb72584b66fd4bdd1a0a85dc324f4d154a5a8060d167af4b3d93b5aa541527ca872b649cec33e6927e4118e601cf09),
([17,7,6,0,274262,280660,-717,583946,0,0,3105,22408,35469,36968,35104,32695],17,0x12c2179fbe90f05abe1429a8a232b51c80004085880a5c100f00f020180429304006da987558824e635865a0800a8aa0ac18d384df39c1944c022144cdf9f9cc58d91dfbacfc3637a6c7027ee4e8d8aedeee0294c2183a16aeee904208,18,0x280a00f81500002a01440056be065bb17f101500649258533fd3828ae84d3cabe100998082caa010048a1cb07fb23cfb518452b8b8b840e20933267ccf37916c86297584bc4fdd67ffc5c9db4d9557da80c72c52ed6298796d6b82fedff4df7ae710b1eac9f015a142dc04f09),
([18,5,3,0,224293,281926,-17632,431107,0,0,11086,45212,21093,40153,22259,37748],15,0x4350f0700b9e1e20e33e31a52aec2e01480e320040004080258850080a49c63c39864a0080090b41b81cc454bb1f856c5acc12ca110708483dba1ee2d2992020e664327140ed610d54008,18,0x65d07a350544c0c14862f9c00c8b498485bcc978bc82dd42328386144ac230a4192934290821138886bbac420421b808e02660ec2462809c3e90d02b0350221e458225908ec8588880510c88a2f8b8ea948820e44258548b164801404f450188256413081010127e940a14759648e44e71400706229009),
([18,6,4,0,254246,284809,-52185,422966,0,0,5547,57587,28747,42942,29483,39534],15,0x6321ae49e26dfcbb8686c861bcc34f0f2152c0386180200008080092d8f00f0c6301a252390171e94800242b459431e394cf590c38b265b417e82521e122909cfa27415267145625629c32a4683b9a1c5510108,15,0x3060241c000e03200f9aa81314732ca9482856cd48222eb435238507ce44186d19a64d2c9a694a4d22cdc8d81d89c94a608ee7879e3828ac78a918629beca70cdeac9025974c854f199ad0444910c09),
([18,7,5,1,285760,267315,-610,523392,0,0,1259,54932,34441,41441,34074,37095],16,0xa01e33bda9ef998f555211a41b05ef004064402282012024101000b3c348bd5a021027bd0f0a9ea0097be4dc1328b92e15afb86e7ea577f92baf27a0c06091eb5a7ad96ebbe89ccbcfc013f4781796d6df08108,17,0xf9554909dcd12f209509412e592538d5127a109476435c03b449084a232d91022e722c9a4404611221aba7c34938286890210e4235a618b317f22f0b115604f9f121aa56ed25a4649a03220fb1ecfb21852f0886503e36d3141c8499b73230a6b840e09),
([18,8,7,1,286314,273234,191,593147,0,0,0,33653,35669,31122,35000,27089],20,0x67909333beb684a524c5c685223b94395124d141487c00280082908018502158005000000500880140a5ea76388ed2c6d90a948853aea786535961a1b364002ad51f04a529a2b84e5b9be14410cd740420872437e32e409b82024b38bcd4e26cb1229fe0a53fc439e553a6031c5b7c41e930018f6016edbf86f67ea0f1d8004608,19,0x48f13e34dcf244f942c40d8134fe9ec815650a58914653180f16505362042f880d730f3c100229104d8893040047a4640205aa7c0d6118023ad30080c861022ad40758a3198a9e07a1d9c41fc214288672204768c5103d8807e1040deed037c26b10648e349ff834c58e518592d10dce2186feb3031009),
([19,5,3,0,215232,292861,-63255,177803,0,0,6058,83855,19225,37961,20461,35882],18,0x25e333db09f1df2914b613329b3e2c875c2a33d9b54c00d1e180060000180600061df42700c48e7a54be8995152529c34806000c306880fa02ce90f57efedf58d97329779a06bc69e0c22c9cb8274c22ba88bfa8c12be15de69eb06c94266fb5c53059cd8308,18,0x4371d0b14194011dd007ca00072a302cf70cdb1da877f36f2a246686244328d1c1f3ead08a113409a6ce24604212401601161300420e8120f8cc32708d0a017d201659054f87cc5c4c7206e41b0e097b3543a6a45a027870f8260d7efc360064d6327011002116e8b86845a13d0afcc71380584ba1009),
([19,6,4,0,243673,297716,-664,548187,0,0,6302,23338,26520,41012,27531,38156],15,0x8354f70c605d1ce500c660d19cb3660020243010720020000808009ac8f00b0a8712a2114901cc002800644dc5e83563e5a3995a3641609212e3e36260e2907e5a1f992fe6c01225138a3a68522490003410108,15,0x50001c04001801c012b3aab519a040097668876747852f94b9326ccec644485c0fa30f6aaaa9da879411c86e218aa948dcd0a96ca7bb2b6d00282042ddecb78fdaa30d06364bc6508d9a622c7130c09),
([19,7,5,0,274916,281541,-32089,461823,0,0,4135,54756,32477,40490,32550,36784],16,0x9321729b0430e536ca8c8a233133ad1980f3c000b1002000080800ab01641d324979327410cabd60080542a0482c566732f6fc46727483dc1ee8e8a79584c124da493984afd8046b7aa81f5c8e4da65df910108,19,0x4753a82d15904008ec030b802d0615288a7d24d1b3493931529196d9cc10b22f340b3cd440084ac8ffeb6e10010524b5b1ba24451f6af1c88d954de2c644093e00cb4581ca990ad5e05d1ccd8969b21377be9f556952fad71cace2cc1bcb30884a6e221c4a8594f2b5c16cc19b11e653a5f0ff9e805009),
([19,8,7,0,281447,284568,-1564,585831,0,0,4059,17410,34963,32290,34558,28661],18,0x17215db45e993aa5f46b0a72736624a5ca090008143cc018c4101600bc080300609ab47e4494581305809074c25208f2c8009c9b828921cb44e19aa0f6950088ab3204ac31421e54c2eb8d57e844a5a44a603e31ac16e70e15a6030b40bc13426635b7604308,22,0x5cf0e84137397d903682c7c17e0c04bb740773eadb8e961068d07cc901c586e2ba192f80a5066e2bf4460200280014f55a43b192b0028000c55b995cc76e322e0b9ccd9c2a919987785d81211405014afad84ec5a25f072ef83847af5985de879cf63b639e809e9ac9a910f67bf03a1a5f18376d4c1bb823f7b27c01e867692cc1ae0c79d0bb018fa8ddabad32193f2980005309),
([20,6,3,1,266301,244630,-36926,228767,0,0,6546,65414,24361,43237,24536,39218],19,0x4b226ce9121f152ff226471e24e4b1299feb9d89340d233405c322086a02f31a00800020829c8844bad51fd902ea45d69c9292c78e00800085194083cc85d9d24d24fe1cb4cbaa8f5e6892cddd92bb00c00c06805859a2c2f3dc39ee464018ec7a644e2bf1540c2d500fd061588408,16,0x3b22f666e1716425b44636204c01d039692b6f468fac746a2fa275d3210939a1caa081c10425c607d4a7dbbfaf1110ba206c20c147d2bc948a02dec63adc0d196078101c37cdc6fa5809842e441972692ca82a39a8123834cd09),
([20,7,5,0,265237,294227,-17181,557503,0,0,4173,32211,30586,39406,30985,36208],15,0x993cf62c40f8f121830956a255b3520020245008718020000808009c319c1d1077116332390229a9700022448a245665d663b504515294aa1d67856381a490bf9a2fe94fea60524d63a02abc4a3692341610108,16,0xe0201a050002402000467c13e7986c800baba688adda68ec16cce9990d81c3bb9865a5e883cbd51769921a7908cd06b18e02dfd5d617c9cf651dc99330734211590814573e4ae859ab0610a88a9ae068d0745fa2480e614d09),
([20,8,6,1,290391,275867,237,493614,0,0,-336,56618,34413,36516,34020,32867],17,0xdb13f5e3bd369d08bb501bee3366ca00000802298007a28010000100800292d3c4a9be0f9988a37665a956a800ade912ef0a144133500ac2401267d01dd81d461d656f9a8b02a41a5484557d4b8da93daad4336e2c08834ab7ed04208,18,0xe4d20881b948aefe9330b165e62be358065b4ea47fa23c0af44995ca452c11022ec1e79404048e1b1219aa0318f8180000012e413faf1f12255259cabd6743b9fc61ab568ae4e7053a44629099ed09a120b190af92be63d81ba04471632d4dafc45ce09),
([20,9,8,1,290347,279313,5478,598961,0,0,-877,32700,34916,27262,34364,23955],21,0xb76072e99efd59121a3fbc3522480e2dc2a729ca58b9af004e81f72cb006ad7983500040000001009300e60519ef8f26d214eb664d62c284519d3f149d58a53458458004361ec01eac0956cd11e92f64c1b27acd408c038860ca525a90941108f30a123d4152fcb1051741e517441d8315aab0e74594659aa7d811f0350a5386bd2da8e5033862004708,20,0x6d61604e65374649ec869aa191d913cee435ea08abc9032be11cb0f2780447be1455171010034d908138d806004f10e834d079940ee1400290f00081d3e1024ef88f8687273e980d9772182fa33bb0d19352aab48ca879900e21e67c9ed9f284219bfb9e4d031ddbf416aaa59e6163d4536fa8dd069009),
([21,6,3,1,255296,255227,-68090,239531,50767,20957,5682,104411,22349,41083,22766,37558],21,0x1c9f3413daaa71941f5234d5aa5619b68d93cd659d9055e5942747c29be00d5f001000000101ac14ad26b9ec2f146bfcc1232e002c9a3df44ae9ec9fe2838008000210f99da10c8c7acb70903604c5c067372b14995faa251d61b2cbdcb5b80505561bbd5e377b54237a847a8b028abeba7d9f4ad485280b39320074bed7c428608,17,0x3cc8cb65eb916cd8145dfd332fdb528bf0b025e7293d064cfe345c0476dc6f159f610085043d2aec10041580d409506c124340d0d08888888308a50c12ca1045445175a1ec55095c256ab2a574e2f4048229920ab9f455d106b9190c803d644a4ccf4960d808a0e00c7e5410f09),
([21,7,4,1,274132,269830,-24200,220596,0,0,3174,48386,28522,42021,28796,38266],16,0xeb1a77325c66c887592191c3c24cc9bf45b421268042e3802000020100046bf2bc4f9f96e61594583904bcc8010004194b13306534351c6f0862f30f3b9da8768a3044151a4145d228bcb35a158562caee70bebc34871360f05a28208,17,0xd00325997dd5aaa45ee9c4cf791a144d4cb4912c1bb51445e84b724fb356310246d4e6d70404470330588a010878186090612c213300130f0416028c97194929acf988d7082424c64b03a386c2ec6c320ea6a81b852cbc9f2e4ce6599b482c2c9420e09),
([21,8,6,0,282123,287620,-9933,509842,0,0,2602,38048,33011,36259,32925,33034],16,0xdb3278ef68b84dd095d0ccb42ff53604a18530296189a144304028b37a1057501b98d479058af660099882d04ad46827e2fee83683d548ee06e088ab1852e1639a58e95d75ec78adafb8238c662592cdfd10108,18,0x19e2c640bcb3038af24c4c00d459d593997db23122e8e1588af55908c6386cd4ef2201165484cb1820086a2924ddf4b5a063284589d9b8a1240d2070859c35252ed704392cda9606a940c0cc22e991aede19a31a9ddcd4f0fccca512d2a7ee2b221d0ae3d482ebe742aeb804f09),
([21,9,8,0,286918,288109,7460,585901,-3498,3731,4700,19956,34460,28535,34064,25440],20,0x82b0a2b48bae5853a64d27ca716993a8d32428193be403b820d373016d2c80a00010000001000800002660d326041fb0200cd2e849143cf005c84292576c00096a6200a5c60ff645a75401860c51241260f9006e5d61d8ecc3474e152778308c7601e77ba3cef8034b43478ed4649c29292c1209dc19b865c19e62ad1ddf030608,19,0x4032082a553b41a9018398e0954f9b2b6df95eb84c03ad236a919702d9026a2f1cf11f900801572ca7b943020029655b154974a0efeea0a67f1ec560c9c0814145ceb5d4e02b7411d1f39c6124bbd12db4e8dcd828ba2dca0f2904115f5045806eb2030624ae1907ce0fe0fe94a1ed53a23517bd809009)]
end PlaneBound.Data
end
section
section
namespace Part09
section
namespace MarkTrace.Short.Jet
open Packed
def bits(d:ℕ):ℕ:=if d≤128 then 131 else 138
def factor(d:ℕ):ℕ:=2^bits d
def multiplier (d:ℕ):ℕ:=ceilp (factor d) d
abbrev ShortDiv(d:ℕ):Prop:=
 d≤16384∧ multiplier d≤2^130∧ cap*(d-1)< factor d
lemma shift_lemma(d:ℕ):2^(255-bits d)*factor d=half:=by
 unfold factor bits
 split<;> decide
lemma factor_pos(d:ℕ):0< factor d:=by unfold factor;positivity
def tinyWord (p d:ℕ):ℕ:=
 ((p*multiplier d)&&&pack (fun _=> half-(factor d)))>>> bits d
def tinyCost (p d:ℕ):ℕ:=rounds (p-tinyWord p d*d)
lemma exact_recip {a d:ℕ} (ha:a ≤ cap) (hd:1 < d) (hu:ShortDiv d):
    a * multiplier d / (factor d)=a/d:=by
  apply Nat.div_eq_of_lt_le
  · calc
      a/d * (factor d) ≤ a/d * (d * multiplier d):=
        Nat.mul_le_mul_left _ (ceilp_bound _ (by omega))
      _=a/d*d * multiplier d:=by rw [mul_assoc]
      _ ≤ a * multiplier d:=Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  · have h1:multiplier d * d ≤ (factor d) + (d-1):=by
      rw [multiplier,ceilp,show (factor d) + (d-1)= (factor d) + d - 1 by omega]
      exact Nat.div_mul_le_self _ _
    have h2:a*(d-1) < (factor d):=lt_of_le_of_lt
      (Nat.mul_le_mul_right _ ha) hu.2.2
    have h3:=Nat.mul_le_mul_right (factor d) (Nat.succ_le_of_lt (Nat.lt_mul_div_succ a (by omega:0 < d)))
    apply Nat.lt_of_mul_lt_mul_right (a:=d)
    calc
      a * multiplier d * d ≤ a * ((factor d) + (d-1)):=by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ h1
      _ < (a+1) * (factor d):=by rw [mul_add,add_mul,one_mul];omega
      _ ≤ d * (a/d+1) * (factor d):=h3
      _= (a/d+1) * (factor d) * d:=by ring
lemma and_high131 (d:ℕ) {x:ℕ} (hx:x < half):
  x &&& (half-(factor d))=x / (factor d) * (factor d):=by
 have h0:0 < (factor d):=factor_pos d
 have hd:half-(factor d)=(2^(255-bits d)-1)*(factor d):=by rw [Nat.sub_mul,shift_lemma,one_mul]
 have hmod:(x &&& (half-(factor d))) % (factor d)=0:=by
  rw [show (x &&& (half-(factor d))) % (factor d)=(x % (factor d)) &&& ((half-(factor d)) % (factor d))
   from Nat.and_mod_two_pow,hd,Nat.mul_mod_left,Nat.and_zero]
 have hdiv:(x &&& (half-(factor d))) / (factor d)=x/(factor d):=by
  rw [show (x &&& (half-(factor d))) / (factor d)=(x / (factor d)) &&& ((half-(factor d)) / (factor d))
   from Nat.and_div_two_pow,hd,Nat.mul_div_cancel _ h0]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow
   ((Nat.div_lt_iff_lt_mul h0).mpr (by rw [shift_lemma];exact hx))
 have hm:=Nat.mod_add_div (x &&& (half-(factor d))) (factor d)
 rw [hmod,zero_add,hdiv,Nat.mul_comm] at hm
 exact hm.symm
lemma tinyWord_eq {p d:ℕ} {f:Vec} (hp:p=pack f) (hf:Packed.mass f ≤ cap)
  (hd:1 < d) (hu:ShortDiv d):tinyWord p d=pack (quotient f d):=by
 have hs:small (fun i=> f i * multiplier d):=by
  intro i hi
  exact lt_of_le_of_lt (Nat.mul_le_mul ((le_mass _ hi).trans hf) hu.2.1)
   (by decide)
 have he:(p * multiplier d) &&& pack (fun _=> half-(factor d))=
   pack (quotient f d) * (factor d):=by
  rw [hp,pack_mul,pack_and hs.fits (by intro i _;exact lt_of_le_of_lt (Nat.sub_le _ _) (by decide:half< base)),pack_mul]
  apply pack_ext
  intro i hi
  rw [and_high131 d (hs i hi),exact_recip ((le_mass _ hi).trans hf) hd hu]
  rfl
 rw [tinyWord,he,Nat.shiftRight_eq_div_pow]
 exact Nat.mul_div_cancel _ (factor_pos d)
lemma tinyCost_eq {p d:ℕ} {f:Vec} (hp:p=pack f) (hf:Packed.mass f ≤ cap)
  (hd:1 < d) (hu:ShortDiv d):tinyCost p d=Packed.mass (fees f d):=by
 have he:p - tinyWord p d*d=pack (residue f d):=by
  rw [tinyWord_eq hp hf hd hu,hp,pack_mul]
  change pack f - pack (fun i=> f i / d * d)=pack (residue f d)
  rw [pack_sub (fun i _=> Nat.div_mul_le_self (f i) d)]
  apply pack_ext
  intro i _
  change f i - f i/d*d=f i % d
  rw [Nat.mul_comm]
  have h:=Nat.div_add_mod (f i) d
  omega
 have hs:small (residue f d):=fun i _=>
  lt_trans (Nat.mod_lt _ (by omega:0< d)) (lt_of_le_of_lt hu.1 (by decide))
 rw [tinyCost,he,rounds_spec hs]
 apply Finset.sum_congr rfl
 intro i _
 change cost (f i % d)=fees f d i
 rw [cost,Nat.mod_eq_of_lt
  (lt_trans (Nat.mod_lt (f i) (by omega:0< d)) (lt_of_le_of_lt hu.1 (by decide:16384 < Packed.scale)))]
 rfl
def tinyDiv (A:Jet) (d:ℕ):Jet:=
 if hd:1 < d ∧ ShortDiv d then
  assemble (tinyWord A.p d) (tinyWord A.q d)
   (ceilp A.e d + (tinyCost A.p d + tinyCost A.q d)) (quotient A.f d) (quotient A.g d)
   (tinyWord_eq A.hp ((Nat.le_add_right _ _).trans A.bound) hd.1 hd.2)
   (tinyWord_eq A.hq ((Nat.le_add_left _ _).trans A.bound) hd.1 hd.2)
   (quotient_clean A.cf d) (quotient_clean A.cg d)
   (quotient_bound (lt_of_le_of_lt A.bound cap_lt) d)
 else A.divNat d
lemma assemble_eq{p q e p' q' e':ℕ}{f g:Vec}
  {h:p=pack f}{k:q=pack g}{h':p'=pack f}{k':q'=pack g}
  {hf:clean f}{hg:clean g}{hb:Packed.mass f+Packed.mass g< half}
  (he:e=e'):
  assemble p q e f g h k hf hg hb=assemble p' q' e' f g h' k' hf hg hb:=by
 subst p q p' q' e'
 rfl
theorem tinyDiv_eq (A:Jet)(d:ℕ):A.tinyDiv d=A.divNat d:=by
 unfold tinyDiv
 split
 next hd=>
  unfold divNat divide
  apply assemble_eq
  rw[tinyCost_eq A.hp ((Nat.le_add_right _ _).trans A.bound) hd.1 hd.2,
   tinyCost_eq A.hq ((Nat.le_add_left _ _).trans A.bound) hd.1 hd.2,
   divCost_eq A.hp A.small_f,divCost_eq A.hq A.small_g]
 next=> rfl
theorem Valid.tinyDiv {x y t:ℝ}{A:Jet}(h:A.Valid x y t)
  (hx:|x|≤1)(hy:|y|≤1){d:ℕ}(hd:0< d):
  (A.tinyDiv d).Valid x y (t/d):=by
 rw[tinyDiv_eq]
 exact h.divNat hx hy hd
end MarkTrace.Short.Jet
end
end Part09
end
section
namespace Part06
open Part09.MarkTrace.Short
namespace MarkTrace.Short.Wire
instance:HDiv Jet ℕ Jet:=⟨Jet.tinyDiv⟩
section
structure Point(x y:ℝ)where
 v:ℝ
 j:Jet
 ok:j.Valid x y v
variable {x y:ℝ}
def natural(m:ℕ):ℝ:=if m=0 then 0 else if m=1 then 1 else m
lemma natural_eq(m:ℕ):natural m=(m:ℝ):=by
 unfold natural
 split_ifs<;> simp_all
instance (m:ℕ):OfNat (Point x y) m:=
 ⟨⟨natural m,Jet.num m,by simpa[natural_eq] using Jet.valid_num m x y⟩⟩
instance:Neg (Point x y):=⟨fun a=>⟨-a.v,-a.j,a.ok.neg⟩⟩
instance:Add (Point x y):=⟨fun a b=>⟨a.v+b.v,a.j+b.j,a.ok.add b.ok⟩⟩
instance:Sub (Point x y):=⟨fun a b=>⟨a.v-b.v,a.j-b.j,a.ok.sub b.ok⟩⟩
instance:Mul (Point x y):=
 ⟨fun a b=>⟨a.v*b.v,a.j*b.j,fun hx hy=> a.ok.mul b.ok hx hy hx hy⟩⟩
instance:Pow (Point x y) ℕ:=
 ⟨fun a k=> ⟨a.v^k,Jet.power a.j k,fun hx hy=> a.ok.pow hx hy k hx hy⟩⟩
instance:HDiv (Point x y) ℕ (Point x y):=
 ⟨fun a k=> if h:0< k then
  ⟨a.v/k,a.j.tinyDiv k,fun hx hy=> a.ok.tinyDiv hx hy h hx hy⟩
 else⟨0,Jet.num 0,by simpa using Jet.valid_num 0 x y⟩⟩
abbrev read(f:ℕ→ Point x y):=fun i=>(f i).v
abbrev showJ(f:ℕ→ Point x y):=fun i=>(f i).j
variable {A:Type} [∀ n:ℕ,OfNat A n] [Neg A] [Add A] [Sub A] [Mul A] [Pow A ℕ] [HDiv A ℕ A]
end
end MarkTrace.Short.Wire
namespace MarkTrace.Short.Wire
variable {A:Type} [∀ n:ℕ,OfNat A n] [Neg A] [Add A] [Sub A] [Mul A] [Pow A ℕ] [HDiv A ℕ A] {x y:ℝ}
def mirror(Y:ℕ→ℝ):Projection:=
 ⟨⟨Y 0,Y 1,Y 2,Y 3,Y 4,Y 5,Y 6⟩,
  ⟨Y 8,Y 9,Y 10,Y 11,Y 12,Y 13,Y 14⟩⟩
set_option maxHeartbeats 1100000 in
def fillJ (T:ℕ → A) (q e N s g j b θ η ξ γ δ a d:A) (Y:ℕ → A):ℕ → A:=
 let fa:=@Add.add A inferInstance
 let fm:=@Mul.mul A inferInstance
 let fs:=@Sub.sub A inferInstance
 let fn:=@Neg.neg A inferInstance
 let fp:=@Pow.pow A ℕ inferInstance
 let fd:=@HDiv.hDiv A ℕ A inferInstance
 let fc:=fun i:ℕ=> (OfNat.ofNat i:A)
 fun
  | 0=> fa (fa (fa (fa (fa (fm (T 103) ξ) (fm (T 113) g)) (fm (T 40) (fp a 2))) (fm (fm (fc 2) (T 41)) (fp a 3))) (fm (T 44) (fp a 4))) (fm (fm (T 58) (fp a 2)) ξ)
  | 1=> fd (fs (fa (fa (fa (fa (fm (fm (T 104) ξ) (fc 2)) (fm (fm (fc 2) (T 40)) a)) (fm (fm (fc 6) (T 41)) (fp a 2))) (fm (fm (fc 4) (T 44)) (fp a 3))) (fm (fm (fm (T 58) a) ξ) (fc 2))) (fm γ (fa (T 103) (fm (T 58) (fp a 2))))) 2
  | 2=> T 63
  | 3=> fd (fs (fa (fa (fa (fa (fa (fa (fa (fa (fa (fa (fa (fa (fa (fa (fa (fm (T 103) η) (fm (T 109) ξ)) (fm (fm (fc 2) (T 114)) g)) (fm (T 119) s)) (fm (fm (fm (fc 2) (T 42)) a) d)) (fm (fm (fm (fc 2) (T 43)) a) (fp d 2))) (fm (fm (fm (fc 2) (T 45)) (fp a 2)) d)) (fm (fm (fm (fc 2) (T 46)) (fp a 2)) (fp d 2))) (fm (T 50) (fp d 2))) (fm (fm (fm (fc 2) (T 51)) a) d)) (fm (fm (fm (fc 2) (T 52)) a) (fp d 2))) (fm (T 53) (fp a 2))) (fm (fm (fm (fc 2) (T 54)) (fp a 2)) d)) (fm (fm (T 55) (fp a 2)) (fp d 2))) (fm (fm (T 58) (fp a 2)) η)) (fm (fm (T 60) (fp d 2)) ξ)) (T 89)) 2
  | 4=> fd (fs (fa (fs (fa (fa (fa (fa (fa (fa (fa (fa (fa (fa (fm (fn (T 103)) b) (fm (fm (T 110) ξ) (fc 2))) (fm (fm (fc 2) (T 42)) a)) (fm (fm (fm (fc 4) (T 43)) a) d)) (fm (fm (fc 2) (T 45)) (fp a 2))) (fm (fm (fm (fc 4) (T 46)) (fp a 2)) d)) (fm (fm (fc 2) (T 50)) d)) (fm (fm (fc 2) (T 51)) a)) (fm (fm (fm (fc 4) (T 52)) a) d)) (fm (fm (fc 2) (T 54)) (fp a 2))) (fm (fm (fm (fc 2) (T 55)) (fp a 2)) d)) (fm (fm (T 58) (fp a 2)) b)) (fm (fm (fm (T 60) d) ξ) (fc 2))) (fm (fc 2) (T 90))) 2
  | 5=> fd (fs (fa (fs (fa (fa (fa (fa (fa (fa (fa (fa (fa (fs (fm (fm (T 103) e) θ) (T 103)) (fm (T 111) ξ)) (fm (fm (fm (fc 2) (T 115)) e) g)) (fm (fm (T 120) e) s)) (fm (fm (fc 2) (T 43)) a)) (fm (fm (fc 2) (T 46)) (fp a 2))) (T 50)) (fm (fm (fc 2) (T 52)) a)) (fm (T 55) (fp a 2))) (fm (fm (fm (T 58) (fp a 2)) e) θ)) (fm (T 58) (fp a 2))) (fm (T 60) ξ)) (T 93)) 2
  | 6=> fd (fa (fa (fa (fa (fa (fa (fn (T 100)) (fm (T 103) θ)) (fm (T 112) ξ)) (fm (fm (fc 2) (T 115)) g)) (fm (T 120) s)) (fm (T 57) (fp a 2))) (fm (fm (T 58) (fp a 2)) θ)) 2
  | 7=> fs (fs (fs (fa (fa (fa (fa (fa (fa (fa (fa (fm (fm (T 103) q) η) (fm (T 105) ξ)) (fm (fm (fm (fc 2) (T 114)) g) q)) (fm (fm (T 119) q) s)) (T 40)) (fm (fm (fc 6) (T 41)) a)) (fm (fm (fc 6) (T 44)) (fp a 2))) (fm (fm (fm (T 58) (fp a 2)) q) η)) (fm (T 58) ξ)) (fm (fc 2) (T 63))) (fm γ (fa (fm (fc 2) (T 104)) (fm (fm (fc 2) (T 58)) a)))) (fm δ (fa (T 103) (fm (T 58) (fp a 2))))
  | 8=> fd (fs (fs (fa (fa (fa (fa (fm (fm (fm (fn N) (Y 3)) j) q) (fm (fm (fm (T 104) q) η) (fc 2))) (fm (fc 2) (T 41))) (fm (fm (fc 4) (T 44)) a)) (fm (fm (fm (fm (T 58) a) q) η) (fc 2))) (fm γ (fa (T 105) (T 58)))) (fm δ (fa (fm (fc 2) (T 104)) (fm (fm (fc 2) (T 58)) a)))) 2
  | 9=> fd (fs (fs (fa (fa (fa (fa (fa (fa (fa (fa (fa (fa (fa (fm (fm (fn N) (Y 3)) j) (fm (fm (T 104) η) (fc 2))) (fm (fm (fc 2) (T 42)) d)) (fm (fm (fc 2) (T 43)) (fp d 2))) (fm (fm (fm (fc 4) (T 45)) a) d)) (fm (fm (fm (fc 4) (T 46)) a) (fp d 2))) (fm (fm (fc 2) (T 51)) d)) (fm (fm (fc 2) (T 52)) (fp d 2))) (fm (fm (fc 2) (T 53)) a)) (fm (fm (fm (fc 4) (T 54)) a) d)) (fm (fm (fm (fc 2) (T 55)) a) (fp d 2))) (fm (fm (fm (T 58) a) η) (fc 2))) (fm (fc 2) (T 91))) (fm γ (fa (T 109) (fm (T 60) (fp d 2))))) 2
  | 10=> fd (fs (fs (fs (fs (fa (fa (fa (fa (fa (fa (fa (fa (fm (fm (fn (fc 2)) (T 104)) b) (fm (fc 2) (T 42))) (fm (fm (fc 4) (T 43)) d)) (fm (fm (fc 4) (T 45)) a)) (fm (fm (fm (fc 8) (T 46)) a) d)) (fm (fc 2) (T 51))) (fm (fm (fc 4) (T 52)) d)) (fm (fm (fc 4) (T 54)) a)) (fm (fm (fm (fc 4) (T 55)) a) d)) (fm (fm (fm (fc 2) (T 58)) a) b)) (fm (fc 2) (T 92))) (fm (fc 2) (T 94))) (fm γ (fa (fm (fc 2) (T 110)) (fm (fm (fc 2) (T 60)) d)))) 2
  | 11=> fd (fs (fs (fs (fa (fa (fa (fa (fa (fs (fa (fm (fm (fm (fn N) (Y 11)) e) j) (fm (fm (fm (fc 2) (T 104)) e) θ)) (fm (fc 2) (T 104))) (fm (fc 2) (T 43))) (fm (fm (fc 4) (T 46)) a)) (fm (fc 2) (T 52))) (fm (fm (fc 2) (T 55)) a)) (fm (fm (fm (fm (fc 2) (T 58)) a) e) θ)) (fm (fm (fc 2) (T 58)) a)) (fm (fc 2) (T 95))) (fm γ (fa (T 111) (T 60)))) 2
  | 12=> fd (fs (fa (fa (fa (fs (fm (fm (fn N) (Y 11)) j) (fm (fc 2) (T 101))) (fm (fm (fc 2) (T 104)) θ)) (fm (fm (fc 2) (T 57)) a)) (fm (fm (fm (fc 2) (T 58)) a) θ)) (fm γ (T 112))) 2
  | 13=> fs (fs (fa (fa (fa (fm (fm (T 105) q) η) (fm (fm (T 116) g) (fp q 2))) (T 44)) (fm (fm (T 58) q) η)) (fm (fm (Y 4) j) q)) (fm δ (fa (T 105) (T 58)))
  | 14=> fd (fs (fs (fs (fa (fa (fa (fa (fa (fa (fa (fa (fa (fm (T 105) η) (fm (fm (T 109) q) η)) (fm (fm (fm (fc 2) (T 116)) g) q)) (fm (fm (fc 2) (T 45)) d)) (fm (fm (fc 2) (T 46)) (fp d 2))) (T 53)) (fm (fm (fc 2) (T 54)) d)) (fm (T 55) (fp d 2))) (fm (T 58) η)) (fm (fm (fm (T 60) (fp d 2)) q) η)) (T 96)) (fm (Y 4) j)) (fm δ (fa (T 109) (fm (T 60) (fp d 2))))) 2
  | 15=> fd (fs (fs (fa (fs (fa (fa (fa (fa (fa (fs (fm (fm (fm (fn N) (Y 5)) j) q) (fm (T 105) b)) (fm (fm (fm (T 110) q) η) (fc 2))) (fm (fc 2) (T 45))) (fm (fm (fc 4) (T 46)) d)) (fm (fc 2) (T 54))) (fm (fm (fc 2) (T 55)) d)) (fm (T 58) b)) (fm (fm (fm (fm (T 60) d) q) η) (fc 2))) (fm (fc 2) (T 97))) (fm δ (fa (fm (fc 2) (T 110)) (fm (fm (fc 2) (T 60)) d)))) 2
  | 16=> fd (fs (fs (fs (fs (fa (fs (fa (fa (fa (fa (fa (fa (fs (fm (fm (T 105) e) θ) (T 105)) (fm (fm (T 111) q) η)) (fm (fm (fm (fm (fc 2) (T 117)) e) g) q)) (fm (fm (fm (T 121) e) q) s)) (fm (fc 2) (T 46))) (T 55)) (fm (fm (T 58) e) θ)) (T 58)) (fm (fm (T 60) q) η)) (T 98)) (fm (fm (Y 6) j) q)) (fm (fm (Y 12) e) j)) (fm δ (fa (T 111) (T 60)))) 2
  | 17=> fd (fs (fs (fa (fa (fa (fa (fa (fa (fn (T 102)) (fm (T 105) θ)) (fm (fm (T 112) q) η)) (fm (fm (fm (fc 2) (T 117)) g) q)) (fm (fm (T 121) q) s)) (T 57)) (fm (T 58) θ)) (fm (Y 12) j)) (fm δ (T 112))) 2
  | 18=> fa (fa (fa (fa (fa (fm (T 109) η) (fm (T 116) g)) (fm (T 47) (fp d 2))) (fm (fm (fc 2) (T 48)) (fp d 3))) (fm (T 49) (fp d 4))) (fm (fm (T 60) (fp d 2)) η)
  | 19=> fd (fa (fs (fa (fa (fa (fa (fs (fm (fm (fn N) (Y 5)) j) (fm (T 109) b)) (fm (fm (T 110) η) (fc 2))) (fm (fm (fc 2) (T 47)) d)) (fm (fm (fc 6) (T 48)) (fp d 2))) (fm (fm (fc 4) (T 49)) (fp d 3))) (fm (fm (T 60) b) (fp d 2))) (fm (fm (fm (T 60) d) η) (fc 2))) 2
  | 20=> fd (fs (fs (fa (fs (fa (fa (fa (fa (fa (fa (fa (fs (fm (fm (T 109) e) θ) (T 109)) (fm (T 111) η)) (fm (fm (fm (fc 2) (T 117)) e) g)) (fm (fm (T 121) e) s)) (fm (fm (fc 2) (T 48)) d)) (fm (fm (fc 2) (T 49)) (fp d 2))) (T 56)) (fm (fm (fm (T 60) (fp d 2)) e) θ)) (fm (T 60) (fp d 2))) (fm (T 60) η)) (T 99)) (fm (Y 6) j)) 2
  | 21=> fd (fa (fa (fa (fa (fa (fa (fn (T 106)) (fm (T 109) θ)) (fm (T 112) η)) (fm (fm (fc 2) (T 117)) g)) (fm (T 121) s)) (fm (T 59) (fp d 2))) (fm (fm (T 60) (fp d 2)) θ)) 2
  | 22=> fa (fs (fs (fa (fa (fa (fm (fm (fn (fc 2)) (T 110)) b) (T 47)) (fm (fm (fc 4) (T 48)) d)) (fm (fm (fc 4) (T 49)) (fp d 2))) (T 56)) (fm (fm (fm (fc 2) (T 60)) b) d)) (T 99)
  | 23=> fd (fs (fa (fs (fa (fa (fs (fs (fa (fm (fm (fm (fn N) (Y 13)) e) j) (fm (fm (fm (fc 2) (T 110)) e) θ)) (fm (fc 2) (T 110))) (fm (T 111) b)) (fm (fc 2) (T 48))) (fm (fm (fc 4) (T 49)) d)) (fm (T 60) b)) (fm (fm (fm (fm (fc 2) (T 60)) d) e) θ)) (fm (fm (fc 2) (T 60)) d)) 2
  | 24=> fd (fa (fa (fs (fa (fs (fm (fm (fn N) (Y 13)) j) (fm (fc 2) (T 107))) (fm (fm (fc 2) (T 110)) θ)) (fm (T 112) b)) (fm (fm (fc 2) (T 59)) d)) (fm (fm (fm (fc 2) (T 60)) d) θ)) 2
  | 25=> fs (fs (fa (fa (fa (fs (fm (fm (T 111) e) θ) (T 111)) (fm (fm (T 118) (fp e 2)) g)) (T 49)) (fm (fm (T 60) e) θ)) (T 60)) (fm (fm (Y 14) e) j)
  | 26=> fd (fs (fa (fa (fa (fs (fa (fa (fn (T 108)) (fm (T 111) θ)) (fm (fm (T 112) e) θ)) (T 112)) (fm (fm (fm (fc 2) (T 118)) e) g)) (T 59)) (fm (T 60) θ)) (fm (Y 14) j)) 2
  | 27=> fa (fm (T 112) θ) (fm (T 118) g)
  | _=> fc 0
set_option maxHeartbeats 4400000 in
set_option maxRecDepth 3600 in
lemma fill_v (T:ℕ→ Point x y)(q e N s g j b θ η ξ γ δ a d:Point x y)(Y:ℕ→ Point x y):
    read (fillJ T q e N s g j b θ η ξ γ δ a d Y)=fill (read T) q.v e.v N.v s.v g.v j.v b.v θ.v η.v ξ.v γ.v δ.v a.v d.v (mirror (read Y)):=by
  funext i
  by_cases hi:i<28
  · interval_cases i<;> rfl
  · obtain⟨l,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
    rw[add_comm 28 l]
    rfl
set_option maxHeartbeats 4400000 in
set_option maxRecDepth 3600 in
lemma fill_j (T:ℕ→ Point x y)(q e N s g j b θ η ξ γ δ a d:Point x y)(Y:ℕ→ Point x y):
  showJ (fillJ T q e N s g j b θ η ξ γ δ a d Y)=fillJ (showJ T) q.j e.j N.j s.j g.j j.j b.j θ.j η.j ξ.j γ.j δ.j a.j d.j (showJ Y):=by
 funext i
 unfold showJ fillJ
 split<;> rfl
set_option maxHeartbeats 1100000 in
def sumsJ (T:ℕ → A) (q e h b θ η ξ γ δ a d:A):ℕ → A:=
 let fa:=@Add.add A inferInstance
 let fm:=@Mul.mul A inferInstance
 let fs:=@Sub.sub A inferInstance
 let fp:=@Pow.pow A ℕ inferInstance
 let fc:=fun i:ℕ=> (OfNat.ofNat i:A)
 fun
  | 0=> fa (fa (fa (fm (fm (T 40) (fp a 2)) h) (fm (fm (fm (fc 2) (T 41)) (fp a 3)) (fp h 2))) (fm (fm (T 44) (fp a 4)) (fp h 3))) (fm (fm (fm (T 58) (fp a 2)) h) ξ)
  | 1=> fa (fa (fa (fa (fa (fa (fa (fa (fa (fa (fa (fm (fm (fm (fm (fc 2) (T 42)) a) d) h) (fm (fm (fm (fm (fc 2) (T 43)) a) (fp d 2)) (fp h 2))) (fm (fm (fm (fm (fc 2) (T 45)) (fp a 2)) d) (fp h 2))) (fm (fm (fm (fm (fc 2) (T 46)) (fp a 2)) (fp d 2)) (fp h 3))) (fm (fm (T 50) (fp d 2)) h)) (fm (fm (fm (fm (fc 2) (T 51)) a) d) h)) (fm (fm (fm (fm (fc 2) (T 52)) a) (fp d 2)) (fp h 2))) (fm (fm (T 53) (fp a 2)) h)) (fm (fm (fm (fm (fc 2) (T 54)) (fp a 2)) d) (fp h 2))) (fm (fm (fm (T 55) (fp a 2)) (fp d 2)) (fp h 3))) (fm (fm (fm (T 58) (fp a 2)) h) η)) (fm (fm (fm (T 60) (fp d 2)) h) ξ)
  | 2=> fa (fm (fm (T 57) (fp a 2)) h) (fm (fm (fm (T 58) (fp a 2)) h) θ)
  | 3=> fs (fa (fa (fa (fm (fm (fm (fc 2) (T 40)) a) h) (fm (fm (fm (fc 6) (T 41)) (fp a 2)) (fp h 2))) (fm (fm (fm (fc 4) (T 44)) (fp a 3)) (fp h 3))) (fm (fm (fm (fm (T 58) a) h) ξ) (fc 2))) (fm γ (fm (fm (T 58) (fp a 2)) (fp h 2)))
  | 4=> fs (fs (fa (fs (fs (fs (fs (fs (fs (fs (fs (fa (fs (fs (fm (fm (fm (fc 2) (T 41)) a) h) (fm (fm (fm (fm (fm (fc 2) (T 42)) a) d) (fp h 2)) q)) (fm (fm (fm (fm (fm (fc 2) (T 43)) a) (fp d 2)) (fp h 3)) q)) (fm (fm (fm (fc 2) (T 44)) (fp a 2)) (fp h 2))) (fm (fm (fm (fm (fm (fc 2) (T 45)) (fp a 2)) d) (fp h 3)) q)) (fm (fm (fm (fm (fm (fc 2) (T 46)) (fp a 2)) (fp d 2)) (fp h 4)) q)) (fm (fm (fm (T 50) (fp d 2)) (fp h 2)) q)) (fm (fm (fm (fm (fm (fc 2) (T 51)) a) d) (fp h 2)) q)) (fm (fm (fm (fm (fm (fc 2) (T 52)) a) (fp d 2)) (fp h 3)) q)) (fm (fm (fm (T 53) (fp a 2)) (fp h 2)) q)) (fm (fm (fm (fm (fm (fc 2) (T 54)) (fp a 2)) d) (fp h 3)) q)) (fm (fm (fm (fm (T 55) (fp a 2)) (fp d 2)) (fp h 4)) q)) (fm (T 58) ξ)) (fm (fm (fm (fm (T 60) (fp d 2)) (fp h 2)) q) ξ)) (fm δ (fm (fm (T 58) (fp a 2)) (fp h 2)))
  | 5=> fa (fs (fa (fa (fa (fa (fa (fa (fa (fa (fm (fm (fm (fc 2) (T 42)) a) h) (fm (fm (fm (fm (fc 4) (T 43)) a) d) (fp h 2))) (fm (fm (fm (fc 2) (T 45)) (fp a 2)) (fp h 2))) (fm (fm (fm (fm (fc 4) (T 46)) (fp a 2)) d) (fp h 3))) (fm (fm (fm (fc 2) (T 50)) d) h)) (fm (fm (fm (fc 2) (T 51)) a) h)) (fm (fm (fm (fm (fc 4) (T 52)) a) d) (fp h 2))) (fm (fm (fm (fc 2) (T 54)) (fp a 2)) (fp h 2))) (fm (fm (fm (fm (fc 2) (T 55)) (fp a 2)) d) (fp h 3))) (fm (fm (fm (T 58) (fp a 2)) b) (fp h 2))) (fm (fm (fm (fm (T 60) d) h) ξ) (fc 2))
  | 6=> fa (fs (fs (fa (fa (fa (fa (fm (fm (fm (fc 2) (T 43)) a) h) (fm (fm (fm (fc 2) (T 46)) (fp a 2)) (fp h 2))) (T 50)) (fm (fm (fm (fc 2) (T 52)) a) h)) (fm (fm (T 55) (fp a 2)) (fp h 2))) (fm (fm (fm (T 57) (fp a 2)) e) (fp h 2))) (fm (fm (T 58) (fp a 2)) (fp h 2))) (fm (T 60) ξ)
  | 7=> fa (fa (fa (fm (fm (T 47) (fp d 2)) h) (fm (fm (fm (fc 2) (T 48)) (fp d 3)) (fp h 2))) (fm (fm (T 49) (fp d 4)) (fp h 3))) (fm (fm (fm (T 60) (fp d 2)) h) η)
  | 8=> fa (fm (fm (T 59) (fp d 2)) h) (fm (fm (fm (T 60) (fp d 2)) h) θ)
  | 9=> fs (fa (fa (fa (fa (fa (fa (fa (fa (fa (fm (fm (fm (fc 2) (T 42)) d) h) (fm (fm (fm (fc 2) (T 43)) (fp d 2)) (fp h 2))) (fm (fm (fm (fm (fc 4) (T 45)) a) d) (fp h 2))) (fm (fm (fm (fm (fc 4) (T 46)) a) (fp d 2)) (fp h 3))) (fm (fm (fm (fc 2) (T 51)) d) h)) (fm (fm (fm (fc 2) (T 52)) (fp d 2)) (fp h 2))) (fm (fm (fm (fc 2) (T 53)) a) h)) (fm (fm (fm (fm (fc 4) (T 54)) a) d) (fp h 2))) (fm (fm (fm (fm (fc 2) (T 55)) a) (fp d 2)) (fp h 3))) (fm (fm (fm (fm (T 58) a) h) η) (fc 2))) (fm γ (fm (fm (T 60) (fp d 2)) (fp h 2)))
  | 10=> fs (fs (fa (fa (fa (fa (fs (fs (fs (fa (fm (fm (fm (fc 2) (T 45)) d) h) (fm (fm (fm (fc 2) (T 46)) (fp d 2)) (fp h 2))) (fm (fm (fm (fm (fc 2) (T 47)) (fp d 2)) (fp h 2)) q)) (fm (fm (fm (fm (fc 4) (T 48)) (fp d 3)) (fp h 3)) q)) (fm (fm (fm (fm (fc 2) (T 49)) (fp d 4)) (fp h 4)) q)) (T 53)) (fm (fm (fm (fc 2) (T 54)) d) h)) (fm (fm (T 55) (fp d 2)) (fp h 2))) (fm (T 58) η)) (fm (fm (fm (fm (T 60) (fp d 2)) (fp h 2)) q) η)) (fm δ (fm (fm (T 60) (fp d 2)) (fp h 2)))
  | 11=> fa (fs (fa (fa (fm (fm (fm (fc 2) (T 47)) d) h) (fm (fm (fm (fc 6) (T 48)) (fp d 2)) (fp h 2))) (fm (fm (fm (fc 4) (T 49)) (fp d 3)) (fp h 3))) (fm (fm (fm (T 60) b) (fp d 2)) (fp h 2))) (fm (fm (fm (fm (T 60) d) h) η) (fc 2))
  | 12=> fa (fs (fs (fa (fa (fm (fm (fm (fc 2) (T 48)) d) h) (fm (fm (fm (fc 2) (T 49)) (fp d 2)) (fp h 2))) (T 56)) (fm (fm (fm (T 59) (fp d 2)) e) (fp h 2))) (fm (fm (T 60) (fp d 2)) (fp h 2))) (fm (T 60) η)
  | 13=> fc 0
  | 14=> fa (fm (fm (fm (fc 2) (T 57)) a) h) (fm (fm (fm (fm (fc 2) (T 58)) a) h) θ)
  | 15=> fs (fs (fa (T 57) (fm (T 58) θ)) (fm (fm (fm (T 59) (fp d 2)) (fp h 2)) q)) (fm (fm (fm (fm (T 60) (fp d 2)) (fp h 2)) q) θ)
  | 16=> fa (fm (fm (fm (fc 2) (T 59)) d) h) (fm (fm (fm (fm (fc 2) (T 60)) d) h) θ)
  | 17=> fa (T 59) (fm (T 60) θ)
  | 18=> fs (fa (fa (T 40) (fm (fm (fm (fc 4) (T 41)) a) h)) (fm (fm (fm (fc 4) (T 44)) (fp a 2)) (fp h 2))) (fm γ (fm (fm (fm (fc 2) (T 58)) a) h))
  | 19=> fs (fs (fs (fs (fs (fs (fs (fs (fs (fa (fs (fs (fm (fc 2) (T 41)) (fm (fm (fm (fm (fc 2) (T 42)) d) h) q)) (fm (fm (fm (fm (fc 2) (T 43)) (fp d 2)) (fp h 2)) q)) (fm (fm (fm (fc 4) (T 44)) a) h)) (fm (fm (fm (fm (fm (fc 4) (T 45)) a) d) (fp h 2)) q)) (fm (fm (fm (fm (fm (fc 4) (T 46)) a) (fp d 2)) (fp h 3)) q)) (fm (fm (fm (fm (fc 2) (T 51)) d) h) q)) (fm (fm (fm (fm (fc 2) (T 52)) (fp d 2)) (fp h 2)) q)) (fm (fm (fm (fm (fc 2) (T 53)) a) h) q)) (fm (fm (fm (fm (fm (fc 4) (T 54)) a) d) (fp h 2)) q)) (fm (fm (fm (fm (fm (fc 2) (T 55)) a) (fp d 2)) (fp h 3)) q)) (fm γ (fs (T 58) (fm (fm (fm (T 60) (fp d 2)) (fp h 2)) q)))) (fm δ (fm (fm (fm (fc 2) (T 58)) a) h))
  | 20=> fs (fs (fa (fa (fa (fa (fa (fa (fa (fm (fc 2) (T 42)) (fm (fm (fm (fc 4) (T 43)) d) h)) (fm (fm (fm (fc 4) (T 45)) a) h)) (fm (fm (fm (fm (fc 8) (T 46)) a) d) (fp h 2))) (fm (fc 2) (T 51))) (fm (fm (fm (fc 4) (T 52)) d) h)) (fm (fm (fm (fc 4) (T 54)) a) h)) (fm (fm (fm (fm (fc 4) (T 55)) a) d) (fp h 2))) (fm (fm (fm (fm (fc 2) (T 58)) a) b) h)) (fm γ (fm (fm (fm (fc 2) (T 60)) d) h))
  | 21=> fs (fs (fs (fa (fa (fa (fm (fc 2) (T 43)) (fm (fm (fm (fc 4) (T 46)) a) h)) (fm (fc 2) (T 52))) (fm (fm (fm (fc 2) (T 55)) a) h)) (fm (fm (fm (fm (fc 2) (T 57)) a) e) h)) (fm (fm (fm (fc 2) (T 58)) a) h)) (fm γ (T 60))
  | 22=> fs (fs (fs (fs (fa (fa (fa (fs (fs (T 44) (fm (fm (fm (fm (fc 2) (T 45)) d) h) q)) (fm (fm (fm (fm (fc 2) (T 46)) (fp d 2)) (fp h 2)) q)) (fm (fm (fm (T 47) (fp d 2)) (fp h 2)) (fp q 2))) (fm (fm (fm (fm (fc 2) (T 48)) (fp d 3)) (fp h 3)) (fp q 2))) (fm (fm (fm (T 49) (fp d 4)) (fp h 4)) (fp q 2))) (fm (T 53) q)) (fm (fm (fm (fm (fc 2) (T 54)) d) h) q)) (fm (fm (fm (T 55) (fp d 2)) (fp h 2)) q)) (fm δ (fs (T 58) (fm (fm (fm (T 60) (fp d 2)) (fp h 2)) q)))
  | 23=> fs (fa (fs (fa (fa (fs (fs (fs (fa (fm (fc 2) (T 45)) (fm (fm (fm (fc 4) (T 46)) d) h)) (fm (fm (fm (fm (fc 2) (T 47)) d) h) q)) (fm (fm (fm (fm (fc 6) (T 48)) (fp d 2)) (fp h 2)) q)) (fm (fm (fm (fm (fc 4) (T 49)) (fp d 3)) (fp h 3)) q)) (fm (fc 2) (T 54))) (fm (fm (fm (fc 2) (T 55)) d) h)) (fm (T 58) b)) (fm (fm (fm (fm (T 60) b) (fp d 2)) (fp h 2)) q)) (fm δ (fm (fm (fm (fc 2) (T 60)) d) h))
  | 24=> fs (fa (fa (fs (fs (fs (fa (fs (fs (fm (fc 2) (T 46)) (fm (fm (fm (fm (fc 2) (T 48)) d) h) q)) (fm (fm (fm (fm (fc 2) (T 49)) (fp d 2)) (fp h 2)) q)) (T 55)) (fm (T 56) q)) (fm (T 57) e)) (T 58)) (fm (fm (fm (fm (T 59) (fp d 2)) e) (fp h 2)) q)) (fm (fm (fm (T 60) (fp d 2)) (fp h 2)) q)) (fm δ (T 60))
  | 25=> fs (fs (fa (fa (T 47) (fm (fm (fm (fc 4) (T 48)) d) h)) (fm (fm (fm (fc 4) (T 49)) (fp d 2)) (fp h 2))) (T 56)) (fm (fm (fm (fm (fc 2) (T 60)) b) d) h)
  | 26=> fs (fs (fs (fa (fm (fc 2) (T 48)) (fm (fm (fm (fc 4) (T 49)) d) h)) (fm (fm (fm (fm (fc 2) (T 59)) d) e) h)) (fm (T 60) b)) (fm (fm (fm (fc 2) (T 60)) d) h)
  | 27=> fs (fs (T 49) (fm (T 59) e)) (T 60)
  | _=> fc 0
set_option maxHeartbeats 4400000 in
set_option maxRecDepth 3600 in
lemma sums_v (T:ℕ→ Point x y)(q e h b θ η ξ γ δ a d:Point x y):
    read (sumsJ T q e h b θ η ξ γ δ a d)=sums (read T) q.v e.v h.v b.v θ.v η.v ξ.v γ.v δ.v a.v d.v:=by
  funext i
  by_cases hi:i<28
  · interval_cases i<;> rfl
  · obtain⟨l,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
    rw[add_comm 28 l]
    rfl
set_option maxHeartbeats 4400000 in
set_option maxRecDepth 3600 in
lemma sums_j (T:ℕ→ Point x y)(q e h b θ η ξ γ δ a d:Point x y):
  showJ (sumsJ T q e h b θ η ξ γ δ a d)=sumsJ (showJ T) q.j e.j h.j b.j θ.j η.j ξ.j γ.j δ.j a.j d.j:=by
 funext i
 unfold showJ sumsJ
 split<;> rfl
def gatherJ (D:ℕ → A):ℕ → A:=
 let fa:=@Add.add A inferInstance
 let fc:=fun i:ℕ=> (OfNat.ofNat i:A)
 fun
  | 0=> D 0
  | 1=> fa (fa (D 1) (D 4)) (D 18)
  | 2=> fa (D 2) (D 6)
  | 3=> fa (fa (D 8) (D 12)) (D 15)
  | 4=> fa (D 13) (D 17)
  | 5=> D 21
  | 6=> D 26
  | 7=> D 24
  | 8=> D 27
  | 9=> D 20
  | 12=> D 25
  | 14=> D 23
  | 16=> fa (D 7) (D 10)
  | 17=> D 19
  | 21=> D 22
  | _=> fc 0
set_option maxHeartbeats 4400000 in
set_option maxRecDepth 3600 in
lemma gather_v (D:ℕ→ Point x y):
  read (gatherJ D)=gather (read D):=by
 funext i
 by_cases hi:i<22
 ·interval_cases i<;> rfl
 ·obtain⟨l,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
  rw[add_comm 22 l]
  rfl
set_option maxHeartbeats 4400000 in
set_option maxRecDepth 3600 in
lemma gather_j (D:ℕ→ Point x y):
  showJ (gatherJ D)=gatherJ (showJ D):=by
 funext i
 unfold showJ gatherJ
 split<;> rfl
def feesJ (T:ℕ → A) (r s g j:A) (Y:ℕ → A):ℕ → A:=
 let fa:=@Add.add A inferInstance
 let fm:=@Mul.mul A inferInstance
 let fs:=@Sub.sub A inferInstance
 let fc:=fun i:ℕ=> (OfNat.ofNat i:A)
 fun
  | 0=> fm (fm (fs r s) g) (T 113)
  | 1=> fa (fm (fs r s) (fa (fm (fm (fc 2) g) (T 114)) (fm s (T 119)))) (fm j (Y 0))
  | 2=> fa (fm (fs r s) (fa (fm (fm (fc 2) g) (T 115)) (fm s (T 120)))) (fm j (Y 8))
  | 3=> fa (fm (fs r s) (fa (fm (fm (fc 2) g) (T 117)) (fm s (T 121)))) (fm j (fa (Y 2) (Y 9)))
  | 4=> fa (fm (fm (fs r s) g) (T 118)) (fm j (Y 10))
  | 16=> fa (fm (fm (fs r s) g) (T 116)) (fm j (Y 1))
  | _=> fc 0
set_option maxHeartbeats 4400000 in
set_option maxRecDepth 3600 in
lemma fees_v (T:ℕ→ Point x y)(r s g j:Point x y)(Y:ℕ→ Point x y):
    read (feesJ T r s g j Y)=fees (read T) r.v s.v g.v j.v (mirror (read Y)):=by
  funext i
  by_cases hi:i<17
  · interval_cases i<;> rfl
  · obtain⟨l,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
    rw[add_comm 17 l]
    rfl
set_option maxHeartbeats 4400000 in
set_option maxRecDepth 3600 in
lemma fees_j (T:ℕ→ Point x y)(r s g j:Point x y)(Y:ℕ→ Point x y):
  showJ (feesJ T r s g j Y)=feesJ (showJ T) r.j s.j g.j j.j (showJ Y):=by
 funext i
 unfold showJ feesJ
 split<;> rfl
set_option maxHeartbeats 1100000 in
def fundJ (L:A) (P T:ℕ → A):ℕ → A:=
 let fa:=@Add.add A inferInstance
 let fm:=@Mul.mul A inferInstance
 let fs:=@Sub.sub A inferInstance
 let fn:=@Neg.neg A inferInstance
 let fp:=@Pow.pow A ℕ inferInstance
 let fc:=fun i:ℕ=> (OfNat.ofNat i:A)
 fun
  | 0=> fs (fm L (fp (P 0) 2)) (P 0)
  | 1=> fs (fm (fm (fm (fc 2) L) (P 0)) (P 1)) (fm (fc 6) (P 1))
  | 2=> fs (fm (fm (fm (fc 4) L) (P 0)) (P 2)) (fm (fc 12) (P 2))
  | 3=> fs (fm (fm (fm (fc 4) L) (P 1)) (P 2)) (fm (fc 12) (P 3))
  | 4=> fs (fm (fm (fc 4) L) (fp (P 2) 2)) (fm (fc 12) (P 4))
  | 5=> fm (fc 96) (T 2)
  | 6=> fm (fc 192) (T 3)
  | 7=> fm (fn (fc 24)) (fs (fm (fc 4) (P 2)) (fm (fc 6) (P 3)))
  | 8=> fm (fn (fc 48)) (fs (fm (fc 4) (P 3)) (fm (fc 6) (P 4)))
  | 9=> fm (fn (fc 24)) (P 2)
  | 10=> fm (fn (fc 32)) (P 3)
  | 11=> fm (fc 192) (T 3)
  | 12=> fm (fn (fc 48)) (P 3)
  | 13=> fm (fn (fc 48)) (P 4)
  | 14=> fm (fc 48) (T 2)
  | 15=> fm (fn (fc 384)) (fs (P 3) (P 4))
  | 16=> fs (fm L (fp (P 1) 2)) (fm (fc 3) (P 2))
  | 17=> fm (fc 8) (T 1)
  | 18=> fm (fn (fc 64)) (fs (P 2) (P 3))
  | 19=> fm (fn (fc 32)) (fs (fm (fc 12) (T 3)) (fm (fc 8) (T 2)))
  | 20=> fm (fn (fc 96)) (fs (P 2) (P 3))
  | 21=> fa (fm (fn (fc 4)) (P 1)) (fm (fc 6) (P 2))
  | 22=> fm (fn (fc 8)) (fa (fs (fm (fc 16) (P 2)) (fm (fc 48) (P 3))) (fm (fc 36) (P 4)))
  | _=> fc 0
set_option maxHeartbeats 4400000 in
set_option maxRecDepth 3600 in
lemma fund_v (L:Point x y) (P T:ℕ → Point x y):
    read (fundJ L P T)=fund L.v (read P) (read T):=by
  funext i
  by_cases hi:i<23
  · interval_cases i <;> rfl
  · obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
    rw [add_comm 23 l]
    rfl
set_option maxHeartbeats 4400000 in
set_option maxRecDepth 3600 in
lemma fund_j (L:Point x y) (P T:ℕ → Point x y):
  showJ (fundJ L P T)=fundJ L.j (showJ P) (showJ T):=by
 funext i
 unfold showJ fundJ
 split <;> rfl
set_option maxHeartbeats 1100000 in
def pivotJ (h V:A) (Z T:ℕ → A):ℕ → A:=
 let fa:=@Add.add A inferInstance
 let fm:=@Mul.mul A inferInstance
 let fs:=@Sub.sub A inferInstance
 let fn:=@Neg.neg A inferInstance
 let fp:=@Pow.pow A ℕ inferInstance
 let fd:=@HDiv.hDiv A ℕ A inferInstance
 let fc:=fun i:ℕ=> (OfNat.ofNat i:A)
 fun
  | 0=> Z 0
  | 1=> fd (fs (Z 1) (fm (fc 1) (T 6))) 2
  | 2=> fd (fs (Z 2) (fm (fm (fs h (fc 1)) (fs (fm (fc 2) h) (fc 1))) (T 16))) 2
  | 3=> fs (fs (Z 16) (fm (fn h) (T 10))) (fm (fa (fs (fm (fc 3) (fp h 2)) (fm (fc 3) h)) (fc 1)) (T 21))
  | 4=> fd (fs (fs (fs (fs (fs (Z 3) (fm (fm (fn (fc 2)) h) (T 12))) (fm (fm (fc 2) (fp h 2)) (T 23))) (fm (fm (fn (fc 2)) (fp h 2)) (T 24))) (fm (fm (fm (fn (fc 3)) (fs (fm (fc 3) h) (fc 1))) (fa (fs (fm (fc 6) (fp h 2)) (fm (fc 6) h)) (fc 1))) (T 32))) (fm (fm (fm (fn (fc 6)) (fp h 2)) (fs (fm (fc 3) h) (fc 1))) (T 33))) 2
  | 5=> fs (fs (fs (fs (fs (fs (fs (fs (Z 4) (fm (fn h) (T 15))) (fm (fp h 2) (T 29))) (fm (fm (fn (fc 2)) (fp h 2)) (T 30))) (fm (fp h 2) (T 31))) (fm (fm (fn (fc 3)) (fp h 3)) (T 36))) (fm (fm (fn (fc 6)) (fp h 3)) (T 37))) (fm (fm (fc 3) (fa (fs (fa (fs (fm (fc 292) (fp h 4)) (fm (fc 306) (fp h 3))) (fm (fc 115) (fp h 2))) (fm (fc 18) h)) (fc 1))) (T 38))) (fm (fm (fm (fm (fc 12) (fp h 2)) (fs (fm (fc 4) h) (fc 1))) (fs (fm (fc 5) h) (fc 1))) (T 39))
  | 7=> fd (Z 17) 2
  | 8=> fd (fs (Z 9) (fm (fm (fm (fc 2) (fs h (fc 1))) (fs (fm (fc 2) h) (fc 1))) (T 17))) 2
  | 9=> fd (fs (Z 5) (fm (fm (fm (fc 4) (fs h (fc 1))) (fs (fm (fc 2) h) (fc 1))) (T 18))) 2
  | 10=> fs (Z 21) (fm (fs h (fc 1)) (T 21))
  | 11=> fd (fs (Z 14) (fm (fm (fc 4) (fp (fs h (fc 1)) 2)) (T 22))) 2
  | 12=> fd (fs (fs (fs (fs (fs (fs (Z 7) (fm (fm (fc 2) (fs h (fc 1))) (T 23))) (fm (fm (fm (fn (fc 4)) h) (fs h (fc 1))) (T 24))) (fm (fm (fc 2) (fa (fs (fp h 2) (fm (fc 3) h)) (fc 1))) (T 25))) (fm (fm (fc 2) (fp h 2)) (T 26))) (fm (fm (fm (fm (fc 6) (fs h (fc 1))) (fs (fm (fc 2) h) (fc 1))) (fs (fm (fc 4) h) (fc 1))) (T 32))) (fm (fm (fm (fc 6) (fs (fm (fc 2) h) (fc 1))) (fa (fs (fm (fc 8) (fp h 2)) (fm (fc 5) h)) (fc 1))) (T 33))) 2
  | 13=> fs (fs (fs (fs (fs (Z 12) (fm (fm (fm (fc 2) (fs h (fc 1))) (fs (fm (fc 2) h) (fc 1))) (T 23))) (fm (fm (fm (fc 2) h) (fs (fm (fc 2) h) (fc 1))) (T 25))) (fm (fm (fn (fc 2)) (fp h 2)) (T 26))) (fm (fm (fm (fn (fc 12)) (fp h 2)) (fs (fm (fc 3) h) (fc 1))) (T 32))) (fm (fm (fn (fc 6)) (fs (fa (fs (fm (fc 22) (fp h 3)) (fm (fc 26) (fp h 2))) (fm (fc 9) h)) (fc 1))) (T 33))
  | 14=> fd (fs (fs (fs (fs (Z 6) (fm (fm (fm (fn (fc 4)) h) (fs h (fc 1))) (T 27))) (fm (fm (fm (fc 4) h) (fs h (fc 1))) (T 28))) (fm (fm (fm (fn (fc 12)) (fp h 2)) (fs (fm (fc 5) h) (fc 2))) (T 34))) (fm (fm (fn (fc 12)) (fs (fa (fs (fm (fc 25) (fp h 3)) (fm (fc 27) (fp h 2))) (fm (fc 9) h)) (fc 1))) (T 35))) 2
  | 15=> fs (fs (fs (fs (fs (fs (fs (Z 8) (fm (fs h (fc 1)) (T 29))) (fm (fm (fm (fn (fc 4)) h) (fs h (fc 1))) (T 30))) (fm (fm (fm (fc 2) h) (fs h (fc 1))) (T 31))) (fm (fm (fn (fc 3)) (fs (fa (fs (fm (fc 12) (fp h 3)) (fm (fc 20) (fp h 2))) (fm (fc 8) h)) (fc 1))) (T 36))) (fm (fm (fm (fn (fc 6)) (fp h 2)) (fs (fm (fc 12) h) (fc 5))) (T 37))) (fm (fm (fn (fc 12)) (fa (fs (fa (fs (fm (fc 198) (fp h 4)) (fm (fc 221) (fp h 3))) (fm (fc 92) (fp h 2))) (fm (fc 16) h)) (fc 1))) (T 38))) (fm (fm (fn (fc 12)) (fa (fs (fa (fs (fm (fc 270) (fp h 4)) (fm (fc 277) (fp h 3))) (fm (fc 100) (fp h 2))) (fm (fc 16) h)) (fc 1))) (T 39))
  | 19=> fd (fm (Z 10) V) 2
  | 20=> fd (fm (Z 18) V) 2
  | 24=> fd (fm (fs (fs (fs (fs (Z 20) (fm (fm (fc 2) (fp h 2)) (T 25))) (fm (fm (fc 2) (fa (fs (fp h 2) (fm (fc 3) h)) (fc 1))) (T 26))) (fm (fm (fm (fn (fc 6)) h) (fa (fs (fm (fc 8) (fp h 2)) (fm (fc 5) h)) (fc 1))) (T 32))) (fm (fm (fm (fn (fc 6)) h) (fa (fs (fm (fc 16) (fp h 2)) (fm (fc 15) h)) (fc 3))) (T 33))) V) 2
  | 27=> fd (fm (fs (fs (Z 11) (fm (fm (fm (fc 6) (fs (fm (fc 3) h) (fc 1))) (fs (fm (fc 4) h) (fc 1))) (T 34))) (fm (fm (fm (fn (fc 12)) h) (fs (fm (fc 3) h) (fc 1))) (T 35))) V) 4
  | 28=> fd (fm (fs (fs (Z 19) (fm (fm (fm (fc 12) h) (fs (fm (fc 3) h) (fc 1))) (T 34))) (fm (fm (fn (fc 12)) (fp (fs (fm (fc 3) h) (fc 1)) 2)) (T 35))) V) 4
  | 29=> fm (fs (fs (fs (fs (Z 13) (fm (fm (fm (fm (fn (fc 3)) h) (fs (fm (fc 3) h) (fc 1))) (fs (fm (fc 4) h) (fc 1))) (T 36))) (fm (fm (fm (fc 6) (fp h 2)) (fs (fm (fc 3) h) (fc 1))) (T 37))) (fm (fm (fm (fm (fc 24) (fp h 2)) (fs (fm (fc 4) h) (fc 1))) (fs (fm (fc 5) h) (fc 1))) (T 38))) (fm (fm (fm (fc 6) (fs (fm (fc 4) h) (fc 1))) (fs (fa (fs (fm (fc 82) (fp h 3)) (fm (fc 63) (fp h 2))) (fm (fc 14) h)) (fc 1))) (T 39))) V
  | 30=> fd (fm (fs (fs (fs (fs (Z 15) (fm (fm (fm (fn (fc 18)) (fp h 2)) (fs (fm (fc 3) h) (fc 1))) (T 36))) (fm (fm (fm (fn (fc 6)) (fs (fm (fc 3) h) (fc 1))) (fa (fs (fp h 2) (fm (fc 4) h)) (fc 1))) (T 37))) (fm (fm (fm (fm (fc 24) h) (fs (fm (fc 5) h) (fc 1))) (fa (fs (fm (fc 10) (fp h 2)) (fm (fc 5) h)) (fc 1))) (T 38))) (fm (fm (fm (fc 24) h) (fs (fa (fs (fm (fc 142) (fp h 3)) (fm (fc 125) (fp h 2))) (fm (fc 34) h)) (fc 3))) (T 39))) V) 2
  | 31=> fm (fs (fs (fs (fs (Z 22) (fm (fm (fm (fn (fc 3)) (fs (fm (fc 3) h) (fc 1))) (fs (fm (fc 4) h) (fc 1))) (T 36))) (fm (fm (fm (fc 6) h) (fs (fm (fc 3) h) (fc 1))) (T 37))) (fm (fm (fc 6) (fa (fs (fa (fs (fm (fc 144) (fp h 4)) (fm (fc 154) (fp h 3))) (fm (fc 71) (fp h 2))) (fm (fc 14) h)) (fc 1))) (T 38))) (fm (fm (fc 6) (fa (fs (fa (fs (fm (fc 288) (fp h 4)) (fm (fc 266) (fp h 3))) (fm (fc 87) (fp h 2))) (fm (fc 14) h)) (fc 1))) (T 39))) V
  | i=> T i
set_option maxHeartbeats 4400000 in
set_option maxRecDepth 3600 in
lemma pivot_v (h V:Point x y) (Z T:ℕ → Point x y):
    read (pivotJ h V Z T)=pivot h.v V.v (read Z) (read T):=by
  funext i
  by_cases hi:i<32
  · interval_cases i <;> rfl
  · obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
    rw [add_comm 32 l]
    rfl
set_option maxHeartbeats 4400000 in
set_option maxRecDepth 3600 in
lemma pivot_j (h V:Point x y) (Z T:ℕ → Point x y):
  showJ (pivotJ h V Z T)=pivotJ h.j V.j (showJ Z) (showJ T):=by
 funext i
 unfold showJ pivotJ
 split <;> rfl
end MarkTrace.Short.Wire
namespace MarkTrace.Short.Wire
variable {x y:ℝ} {A:Type} [∀ n:ℕ,OfNat A n] [Neg A] [Add A] [Sub A] [Mul A] [Pow A ℕ] [HDiv A ℕ A]
def needJ (T P R:ℕ→ A)(h q e r s g j b θ η ξ γ δ L a₀ a₁ a₂ α β:A)(Y:ℕ→ A)(i:ℕ):=
 let rate₀:=(OfNat.ofNat (degree i).1*a₀+OfNat.ofNat (degree i).2.1*a₁+
  OfNat.ofNat (degree i).2.2*a₂)/ (4:ℕ)
 ((4:A)/ (25:ℕ))^(degree i).1*rate₀*fundJ L P R i- ((5:A)/ (3:ℕ))^(degree i).2.1*
  (gatherJ (sumsJ T q e h b θ η ξ γ δ α β) i+feesJ T r s g j Y i)
def combineJ (W F G:ℕ → A) (i:ℕ):=
 if i<40 then G i else if 61 ≤ i ∧ i<89 then F (i-61) else W i
def solveJ (h V:A)(Z T:ℕ→ A):=
 pivotJ h V Z (pivotJ h V Z (pivotJ h V Z T))
def answerJ (T P R:ℕ → A) (h q e r s g j b θ η ξ γ δ L a₀ a₁ a₂ α β N V:A)
  (Y:ℕ → A):=
 combineJ T (fillJ T q e N s g j b θ η ξ γ δ (α*h) (β*h) Y)
  (solveJ h V (needJ T P R h q e r s g j b θ η ξ γ δ L a₀ a₁ a₂ α β Y) T)
variable (T P R:ℕ → Point x y) (h q e r s g j b θ η ξ γ δ L a₀ a₁ a₂ α β N V:Point x y)
    (Y:ℕ → Point x y)
lemma combine_v (W F G:ℕ → Point x y):
  read (combineJ W F G)=combine (read W) (read F) (read G):=by
 funext i
 unfold read combineJ combine
 split
 · rfl
 split <;> rfl
lemma need_v:
  read (needJ T P R h q e r s g j b θ η ξ γ δ L a₀ a₁ a₂ α β Y)=
   need (read T) (read P) (read R) h.v q.v e.v r.v s.v g.v j.v b.v θ.v η.v ξ.v γ.v δ.v L.v
    a₀.v a₁.v a₂.v α.v β.v (mirror (read Y)):=by
 funext i
 change (4/25:ℝ)^(degree i).1 * ((natural (degree i).1*a₀.v +
   natural (degree i).2.1*a₁.v + natural (degree i).2.2*a₂.v)/4) *
   read (fundJ L P R) i - (5/3:ℝ)^(degree i).2.1 *
   (read (gatherJ (sumsJ T q e h b θ η ξ γ δ α β)) i + read (feesJ T r s g j Y) i)=_
 rw [fund_v,gather_v,sums_v,fees_v,natural_eq,natural_eq,natural_eq]
 rfl
lemma answer_v:
  read (answerJ T P R h q e r s g j b θ η ξ γ δ L a₀ a₁ a₂ α β N V Y)=
   answer (read T) (read P) (read R) h.v q.v e.v r.v s.v g.v j.v b.v θ.v η.v ξ.v γ.v δ.v L.v
    a₀.v a₁.v a₂.v α.v β.v N.v V.v (mirror (read Y)):=by
 unfold answerJ solveJ
 rw [combine_v,fill_v,pivot_v,pivot_v,pivot_v,need_v];rfl
lemma combine_j (W F G:ℕ → Point x y):
  showJ (combineJ W F G)=combineJ (showJ W) (showJ F) (showJ G):=by
 funext i
 unfold showJ combineJ
 split
 · rfl
 split <;> rfl
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4600 in
lemma need_j:
  showJ (needJ T P R h q e r s g j b θ η ξ γ δ L a₀ a₁ a₂ α β Y)=
   needJ (showJ T) (showJ P) (showJ R) h.j q.j e.j r.j s.j g.j j.j b.j θ.j η.j ξ.j γ.j δ.j L.j
    a₀.j a₁.j a₂.j α.j β.j (showJ Y):=by
 have jnat (i:ℕ): (OfNat.ofNat i:Point x y).j= (OfNat.ofNat i:Jet):=rfl
 have jn4: (4:Point x y).j= (4:Jet):=rfl
 have jn5: (5:Point x y).j= (5:Jet):=rfl
 have ja (v u:Point x y): (v+u).j=v.j+u.j:=rfl
 have js (v u:Point x y): (v-u).j=v.j-u.j:=rfl
 have jm (v u:Point x y): (v*u).j=v.j*u.j:=rfl
 have jp (v:Point x y) (i:ℕ): (v^i).j=v.j^i:=rfl
 have j25 (v:Point x y): (v/(25:ℕ)).j=v.j/(25:ℕ):=rfl
 have j3 (v:Point x y): (v/(3:ℕ)).j=v.j/(3:ℕ):=rfl
 have j4 (v:Point x y): (v/(4:ℕ)).j=v.j/(4:ℕ):=rfl
 have f:=fund_j L P R
 have o:=fees_j T r s g j Y
 have m:=gather_j (sumsJ T q e h b θ η ξ γ δ α β)
 rw [sums_j] at m
 funext i
 replace f:=congrFun f i
 replace o:=congrFun o i
 replace m:=congrFun m i
 simp only [showJ] at f o m
 simp only [showJ,needJ,js,jm,jp,j25,j4,j3,ja,jn4,jn5,jnat,f,o,m]
lemma answer_j:
  showJ (answerJ T P R h q e r s g j b θ η ξ γ δ L a₀ a₁ a₂ α β N V Y)=
   answerJ (showJ T) (showJ P) (showJ R) h.j q.j e.j r.j s.j g.j j.j b.j θ.j η.j ξ.j γ.j δ.j L.j
    a₀.j a₁.j a₂.j α.j β.j N.j V.j (showJ Y):=by
 unfold answerJ solveJ
 rw [combine_j,fill_j,pivot_j,pivot_j,pivot_j,need_j] <;> rfl
end MarkTrace.Short.Wire
namespace MarkTrace.Short.Wire
abbrev Probe:=ℕ→ℕ→(ℕ→ℕ→ Jet)→ Bool
def accurate (x y:ℝ)(ps:Probe):Prop:=
 ∀(id m:ℕ)(A:ℕ→ℕ→ℝ)(B:ℕ→ℕ→ Jet),(∀i< m,∀j< m,A i j=A j i)→
  (∀i< m,∀j< m,(B i j:Jet).Valid x y (A i j))→
   ps id m B=true→ PS m A
abbrev SignTest:=ℕ→ Jet→ Bool
def strict(x y:ℝ)(pp:SignTest):Prop:=
 ∀i(A:Jet)(v:ℝ),A.Valid x y v→ pp i A=true→0< v
def boxJ {A:Type}(m n:ℕ)(T:ℕ→ A)(i j:ℕ):=
 T (n+((min i j)*m-(min i j)*((min i j)+1)/2+max i j))
def pairJ {A:Type}[∀n:ℕ,OfNat A n][Neg A][Add A][Sub A][Mul A][Pow A ℕ][HDiv A ℕ A](T:ℕ→ A):ℕ→ A
 | 9=> (T 25+T 26)/ (2:ℕ)
 | i=> if i<9 then T (16+i) else T (17+i)
def tripleJ {A:Type}[∀n:ℕ,OfNat A n][Neg A][Add A][Sub A][Mul A][Pow A ℕ][HDiv A ℕ A](T:ℕ→ A)(z:A)(i:ℕ):=
 (T (32+2*i)+z*T (33+2*i))/(3:ℕ)
def gramTest (ps:Probe)(pp:SignTest)(T:ℕ→ Jet):=
 (ps 0 3 (boxJ 3 0 T)&&ps 6 4 (boxJ 4 6 T)&&ps 16 5 (boxJ 5 0 (pairJ T)))&&
 pp 25 (T 25-T 26)&&
 (ps 32 2 (boxJ 2 0 (tripleJ T 2))&&ps 33 2 (boxJ 2 0 (tripleJ T (-1))))&&
 (pp 38 (T 38+2*T 39)&&pp 39 (T 38-T 39))
def lowTest (up:Bool)(ps:Probe)(pp:SignTest)(T:ℕ→ Jet):=
 (ps 40 4 (boxJ 4 40 T)&&ps 50 3 (boxJ 3 50 T))&&
 (pp 56 (T 56)&&pp 57 (T 57)&&(up||pp 58 (T 58))&&pp 59 (T 59)&&(up||pp 60 (T 60)))
def highTest (up:Bool)(ps:Probe)(pp:SignTest)(T:ℕ→ Jet):=
 (ps 61 7 (boxJ 7 61 T)&&ps 89 4 (boxJ 4 89 T))&&pp 99 (T 99)&&
 (ps 100 2 (boxJ 2 100 T)&&((!up)||ps 103 2 (boxJ 2 103 T))&&
  ps 106 2 (boxJ 2 106 T)&&((!up)||ps 109 2 (boxJ 2 109 T)))&&((!up)||pp 112 (T 112))
def test(ps:Probe)(pp:SignTest)(up:Bool)(T:ℕ→ Jet):=
 gramTest ps pp T&&lowTest up ps pp T&&highTest up ps pp T
variable {x y:ℝ} {ps:Probe} {pp:SignTest} {s:ℝ} {up:Bool}
lemma probe (ha:accurate x y ps)(id m l:ℕ)(T:ℕ→ Point x y)
  (hp:ps id m (boxJ m l (showJ T))=true):PS m (tri m l (read T)):=by
 refine ha id m _ _ ?_ ?_ hp
 ·intro i _ j _
  simp[tri,min_comm,max_comm]
 ·intro i _ j _
  exact(boxJ m l T i j).ok
set_option maxRecDepth 4800 in
lemma gramSpec (hp:strict x y pp)(ha:accurate x y ps)(T:ℕ→ Point x y)
    (h:gramTest ps pp (showJ T)=true):Gram (read T):=by
  simp only[gramTest,Bool.and_eq_true] at h
  obtain⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e,f⟩,g,h⟩:=h
  refine⟨probe ha 0 3 0 T a,probe ha 6 4 6 T b,?_,?_,?_,?_,?_,?_⟩
  · have p:read (pairJ T)=symM (read T):=by
      funext i
      by_cases hi:i<10
      · interval_cases i<;> rfl
      · obtain⟨n,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
        rw[add_comm 10 n]
        simp only[read,pairJ,symM]
        split<;> rfl
    have q:showJ (pairJ T)=pairJ (showJ T):=by
      funext i
      unfold showJ pairJ
      split
      · rfl
      split<;> rfl
    rw[←p]
    apply probe ha 16
    rw[q]
    exact c
  · exact div_nonneg (hp 25 _ _ ((T 25).ok.sub (T 26).ok) d).le (by norm_num)
  · exact probe ha 32 2 0 (tripleJ T 2) e
  · exact probe ha 33 2 0 (tripleJ T (-1)) f
  · have hz:(2:Jet).Valid x y (2:ℝ):=by
      change(Jet.num 2).Valid x y (2:ℝ)
      simpa using Jet.valid_num 2 x y
    have hv:(showJ T 38+2*showJ T 39).Valid x y (read T 38+2*read T 39):=by
      refine(T 38).ok.add ?_
      intro hx hy
      exact hz.mul (T 39).ok hx hy hx hy
    exact div_nonneg (hp 38 _ _ hv g).le (by norm_num)
  · exact div_nonneg (hp 39 _ _ ((T 38).ok.sub (T 39).ok) h).le (by norm_num)
lemma zeroTwo {T:ℕ→ℝ}{i:ℕ}(a:T i=0)(b:T (i+1)=0)
  (c:T (i+2)=0):PS 2 (tri 2 i T):=by
 intro z
 norm_num[Fin.sum_univ_two,tri,a,b,c]
lemma testSpec (hp:strict x y pp)(ha:accurate x y ps)
    (hc:s=0)(T:ℕ→ Point x y)(idle:Idle up (read T))
    (h:test ps pp up (showJ T)=true):Check s (read T):=by
  simp only[test,Bool.and_eq_true] at h
  obtain⟨⟨A,B⟩,C⟩:=h
  have pos (i:ℕ)(p:pp i (showJ T i)=true):0≤ read T i:=(hp i _ _ (T i).ok p).le
  refine⟨gramSpec hp ha T A,?_,?_,Or.inl hc⟩
  · simp only[lowTest,Bool.and_eq_true,Bool.or_eq_true] at B
    obtain⟨⟨a,b⟩,⟨⟨⟨c,d⟩,e⟩,f⟩,g⟩:=B
    refine⟨probe ha 40 4 40 T a,probe ha 50 3 50 T b,
      pos 56 c,pos 57 d,?_,pos 59 f,?_⟩
    · rcases e with t|u
      · exact(idle.1 t).1.ge
      · exact pos 58 u
    · rcases g with t|u
      · exact(idle.1 t).2.ge
      · exact pos 60 u
  · simp only[highTest,Bool.and_eq_true,Bool.or_eq_true] at C
    obtain⟨⟨⟨⟨a,b⟩,c⟩,⟨⟨d,e⟩,f⟩,g⟩,h⟩:=C
    refine⟨probe ha 61 7 61 T a,probe ha 89 4 89 T b,pos 99 c,
      probe ha 100 2 100 T d,?_,probe ha 106 2 106 T f,?_,?_⟩
    · rcases e with t|u
      · obtain⟨e₀,e₁,e₂,_⟩:=idle.2 (by simpa using t)
        exact zeroTwo (i:=103) e₀ e₁ e₂
      · exact probe ha 103 2 103 T u
    · rcases g with t|u
      · obtain⟨_,_,_,e₀,e₁,e₂,_⟩:=idle.2 (by simpa using t)
        exact zeroTwo (i:=109) e₀ e₁ e₂
      · exact probe ha 109 2 109 T u
    · rcases h with t|u
      · obtain⟨_,_,_,_,_,_,z⟩:=idle.2 (by simpa using t)
        exact z.ge
      · exact pos 112 u
end MarkTrace.Short.Wire
end Part06
end
section
namespace Part06
open Part09.MarkTrace.Short
namespace MarkTrace.Short.Wire
def window {A:Type} (l u:ℕ) (v:A) (P:ℕ → A) (i:ℕ):=
 if l ≤ i ∧ i < u then P i else v
def muted (up:Bool)(i:ℕ):Bool:=
 if i==58 || i==60 then up
 else if i==103 || i==104 || i==105 || i==109 || i==110 || i==111 || i==112 then !up else false
def trial (ps:Probe) (pp:SignTest) (up:Bool) (W P R:ℕ → Jet)
  (h q e r s g j b θ η ξ γ δ L α β N V:Jet) (Y:ℕ → Jet):=
 let Z:=fun i=> if muted up i then 0 else (W i).cut
 (pp 119 (Z 119) && pp 120 (Z 120) && pp 121 (Z 121)) &&
  test ps pp up (answerJ Z (window 0 5 0 P) (window 1 4 0 R) h q e r s g j b θ η ξ γ δ L
   (Z 119) (Z 120) (Z 121) α β N V (window 0 16 0 Y))
variable {x y:ℝ} {ps:Probe} {pp:SignTest} {s:ℝ} {up:Bool}
def pointF (l u:ℕ) (P:ℕ → ℝ) (Z:ℕ → Jet)
  (h:∀ i,l ≤ i → i < u → (Z i).Valid x y (P i)) (i:ℕ):Point x y:=
 ⟨window l u 0 P i,window l u 0 Z i,by
  unfold window
  split
  · next hi=> exact h i hi.1 hi.2
  · exact Jet.valid_zero _ _⟩
def readFree(x y:ℝ)(up:Bool)(W:ℕ→ Jet)(i:ℕ):Point x y:=
 if muted up i then⟨0,0,Jet.valid_zero _ _⟩
 else⟨(W i).value x y,(W i).cut,(W i).valid_cut x y⟩
lemma idle_free (x y:ℝ)(up:Bool)(W:ℕ→ Jet):Idle up (read (readFree x y up W)):=by
 constructor
 ·intro h;subst up;exact⟨rfl,rfl⟩
 ·intro h;subst up;exact⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
lemma show_free (x y:ℝ)(up:Bool)(W:ℕ→ Jet):
  showJ (readFree x y up W)=fun i=> if muted up i then 0 else(W i).cut:=by
 funext i
 simp only[showJ,readFree]
 split<;> rfl
lemma trim_fund (L:ℝ) (P R:ℕ → ℝ):
  fund L (window 0 5 0 P) (window 1 4 0 R)=fund L P R:=by
 funext i
 unfold fund
 split <;> rfl
lemma trim_answer (T P R:ℕ → ℝ) (h q e r s g j b θ η ξ γ δ L a₀ a₁ a₂ α β N V:ℝ)
  (Y:ℕ → ℝ):
  answer T (window 0 5 0 P) (window 1 4 0 R) h q e r s g j b θ η ξ γ δ L a₀ a₁ a₂ α β N V
   (mirror (window 0 16 0 Y))=
  answer T P R h q e r s g j b θ η ξ γ δ L a₀ a₁ a₂ α β N V (mirror Y):=by
 have hy:mirror (window 0 16 0 Y)=mirror Y:=rfl
 rw [hy]
 have e':need T (window 0 5 0 P) (window 1 4 0 R) h q e r s g j b θ η ξ γ δ L a₀ a₁ a₂ α β (mirror Y)
   =need T P R h q e r s g j b θ η ξ γ δ L a₀ a₁ a₂ α β (mirror Y):=by
  funext i
  simp only [need,debit,trim_fund]
 unfold answer
 rw [e']
lemma testTransfer (ha:accurate x y ps) (hp:strict x y pp)
  (T P R:ℕ → Point x y) (h q e r s g j b θ η ξ γ δ L a₀ a₁ a₂ α β N V:Point x y)
  (Y:ℕ → Point x y) (hi:s.v=0) (idle:Idle up (read T))
  (hc:test ps pp up
   (answerJ (showJ T) (showJ P) (showJ R) h.j q.j e.j r.j s.j g.j j.j b.j θ.j η.j ξ.j γ.j δ.j L.j
    a₀.j a₁.j a₂.j α.j β.j N.j V.j (showJ Y))=true):
  Check s.v
   (answer (read T) (read P) (read R) h.v q.v e.v r.v s.v g.v j.v b.v θ.v η.v ξ.v γ.v δ.v L.v
    a₀.v a₁.v a₂.v α.v β.v N.v V.v (mirror (read Y))):=by
 rw [← answer_j] at hc
 have idle':Idle up (answer (read T) (read P) (read R) h.v q.v e.v r.v s.v g.v j.v b.v θ.v η.v ξ.v γ.v δ.v L.v
    a₀.v a₁.v a₂.v α.v β.v N.v V.v (mirror (read Y))):=idle
 rw [← answer_v] at idle' ⊢
 exact testSpec hp ha hi _ idle' hc
variable {m k r:ℕ} {b θ η ξ γ δ L α β V:ℝ} {Y:ℕ → ℝ}
    {W PJ RJ YJ:ℕ → Jet} {hJ qJ eJ rJ sJ gJ jJ bJ θJ ηJ ξJ γJ δJ LJ αJ βJ NJ VJ:Jet}
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem trial_spec (ha:accurate x y ps) (hp:strict x y pp)
  (hn:8 ≤ m) (hs:s=0)
  (hv:(1-1/(m:ℝ))*(1-2*(1/(m:ℝ)))*V=1)
  (hP:∀ i<5,(PJ i).Valid x y (P m k i))
  (hR:∀ i,1 ≤ i → i<4 → (RJ i).Valid x y (MarkTrace.T m k i))
  (hY:∀ i<16,(YJ i).Valid x y (Y i))
  (hh:hJ.Valid x y (1/(m:ℝ))) (hq:qJ.Valid x y (qV (1/(m:ℝ))))
  (he:eJ.Valid x y (qD (1/(m:ℝ)))) (hr:rJ.Valid x y (r:ℝ))
  (hsJ:sJ.Valid x y s) (hg:gJ.Valid x y (alt s)) (hj:jJ.Valid x y (gate s))
  (hb:bJ.Valid x y b) (hθ:θJ.Valid x y θ) (hη:ηJ.Valid x y η) (hξ:ξJ.Valid x y ξ) (hγ:γJ.Valid x y γ) (hδ:δJ.Valid x y δ) (hL:LJ.Valid x y L)
  (hα:αJ.Valid x y α) (hβ:βJ.Valid x y β)
  (hN:NJ.Valid x y 1) (hV:VJ.Valid x y V)
  (ht:trial ps pp up W PJ RJ hJ qJ eJ rJ sJ gJ jJ bJ θJ ηJ ξJ γJ δJ LJ αJ βJ NJ VJ YJ=true):
  ∃ a₀ a₁ a₂,Bid m k r up b θ η ξ γ δ L a₀ a₁ a₂ (mirror Y):=by
 simp only [trial,Bool.and_eq_true] at ht
 obtain ⟨⟨⟨t₀,t₁⟩,t₂⟩,t⟩:=ht
 rw [← show_free x y up W] at t
 let Z:=readFree x y up W
 refine ⟨(Z 119).v,(Z 120).v,(Z 121).v,check_paid (T:=read Z)
  (α:=α) (β:=β) hn hs (idle_free x y up W) ⟨hp 119 _ _ (Z 119).ok t₀,hp 120 _ _ (Z 120).ok t₁,
  hp 121 _ _ (Z 121).ok t₂⟩ hv ?_⟩
 dsimp only
 rw [← trim_answer]
 exact testTransfer ha hp Z
  (pointF 0 5 (P m k) PJ (fun i _=> hP i)) (pointF 1 4 (MarkTrace.T m k) RJ hR)
  ⟨_,_,hh⟩ ⟨_,_,hq⟩ ⟨_,_,he⟩ ⟨_,_,hr⟩ ⟨_,_,hsJ⟩ ⟨_,_,hg⟩ ⟨_,_,hj⟩
  ⟨_,_,hb⟩ ⟨_,_,hθ⟩ ⟨_,_,hη⟩ ⟨_,_,hξ⟩ ⟨_,_,hγ⟩ ⟨_,_,hδ⟩ ⟨_,_,hL⟩ (Z 119) (Z 120) (Z 121)
  ⟨_,_,hα⟩ ⟨_,_,hβ⟩ ⟨_,_,hN⟩ ⟨_,_,hV⟩ (pointF 0 16 Y YJ (fun i _=> hY i)) hs (idle_free x y up W) t
end MarkTrace.Short.Wire
end Part06
end
section
namespace Part06.MarkTrace.Short
open Part09.MarkTrace.Short
namespace Wire
variable {m k r:ℕ} {up useU:Bool} {x y Λ:ℝ}
    {h p b θ η ξ γ δ L α β:Jet} {B Θ E J G D:ℝ} {W:ℕ → Jet} {ps:Probe} {pp:SignTest}
def expose {A:Type}[OfNat A 0](useU:Bool)(W:ℕ→ A)(i:ℕ):A:=
 if(if i<8 then useU else !useU) then W (122+i%8) else 0
def bill (ps:Probe) (pp:SignTest) (up useU:Bool) (r:ℕ) (h p b θ η ξ γ δ L α β:Jet)
  (W:ℕ → Jet):=
 trial ps pp up W (Grid.probs h p) (Grid.skew h p)
  h (Grid.qV h) (Grid.qD h) (Grid.coeff r) 0 1 1
  b θ η ξ γ δ L α.cut β.cut 1 (Grid.V h)
  (expose useU (fun i=> (W i).cut))
set_option maxHeartbeats 1700000 in
set_option maxRecDepth 3500 in
theorem bill_spec (ha:accurate x y ps) (hp:strict x y pp)
  (hA:Grid.At m k h p x y) (hL:L.Valid x y Λ)
  (mb:b.Valid x y B) (mθ:θ.Valid x y Θ) (mη:η.Valid x y E)
  (mξ:ξ.Valid x y J) (mγ:γ.Valid x y G) (mδ:δ.Valid x y D)
  (ht:bill ps pp up useU r h p b θ η ξ γ δ L α β W=true):
  ∃ a₀ a₁ a₂,Bid m k r up B Θ E J G D Λ a₀ a₁ a₂
   (mirror (expose useU (fun i=> (W i).value x y))):=by
 have hm:8 ≤ m:=by have:=hA.hk;have:=hA.hn;omega
 have ha0:(1:Jet).Valid x y (alt 0):=by simpa [alt] using (Jet.valid_one x y)
 have hg0:(1:Jet).Valid x y (gate 0):=by simpa [gate] using (Jet.valid_one x y)
 have he (i:ℕ) (_:i<16):
   (expose useU (fun j=> (W j).cut) i).Valid x y
    (expose useU (fun j=> (W j).value x y) i):=by
  unfold expose
  split <;> split <;> first | exact (W (122+i%8)).valid_cut x y | exact Jet.valid_zero _ _
 exact trial_spec ha hp hm rfl hA.V_relation
  (fun i hi=> hA.probsV (by omega:i≤4))
  (fun i _ hi=> hA.skewV (by omega:i≤3))
  he hA.hV hA.qVV hA.qDV (Grid.number r x y)
  (Jet.valid_zero x y) ha0 hg0 mb mθ mη mξ mγ mδ hL (α.valid_cut x y) (β.valid_cut x y)
  (Jet.valid_one x y) hA.VV ht
end Wire
open Finset SliceGap
variable {n k r s:ℕ} {b θ η ξ γ δ L C a₀ a₁ a₂:ℝ} {F:Field (Fin n)}
  {top:Bool} {Y:Projection}
lemma Bid.excludes (h:Bid n k r top b θ η ξ γ δ L a₀ a₁ a₂ Y)(hp:Peak k F C)
    (hk:4≤ k)(hn:8≤ n)(hc:L< C)
    (I:Finset (Fin n))(hr:I.card=r)
    (hin:∀i∈I,top=true→0≤ margin b θ η ξ γ δ F i)
    (hout:∀i∉I,top=false→¬0≤ margin b θ η ξ γ δ F i)
    (proj:0≤ Y.head F+∑i∈I,Y.tail r F i):False:=by
  obtain⟨ha₀,ha₁,ha₂,cost⟩:=h
  obtain⟨B,u,h₀,h₁,hlocal⟩:=cost F
  have lower (i):0≤ u i+ (if i∈I then B-Y.tail r F i else 0):=by
    by_cases hi:i∈I
    · rw[if_pos hi,←add_sub_assoc]
      exact h₁ i (hin i hi)
    · rw[if_neg hi,add_zero]
      exact h₀ i (hout i hi)
  have su:=sum_nonneg (s:=(univ:Finset (Fin n))) fun i _=> lower i
  rw[sum_add_distrib,←sum_filter] at su
  have eq:univ.filter (fun i=> i∈I)=I:=by ext;simp
  rw[eq,sum_sub_distrib,sum_const,nsmul_eq_mul,hr] at su
  have neg:=hp.strict_polar hk hn hc ha₀ ha₁ ha₂
  linarith only[proj,su,hlocal,neg]
lemma Peak.positive (h:Peak k F C) (hn:k ≤ n):0< C:=by
 let S:=samples (Fin n) k
 have g:0 < (S.card:ℝ):=sample_pos hn
 have u:(∑ W ∈ S,signal F W ^ 2)/(S.card:ℝ)=1:=h.unit
 have v:0 < ∑ W ∈ S,signal F W ^ 2:=by
  rw [div_eq_iff g.ne',one_mul] at u
  exact g.trans_eq u.symm
 have pick:∃ W ∈ S,0 < signal F W ^ 2:=by
  by_contra! fail
  exact (not_lt_of_ge (sum_nonpos fail)) v
 obtain ⟨W,hw,hw'⟩:=pick
 rw [←h.value]
 change 0 < (∑ W ∈ S,signal F W ^ 4)/(S.card:ℝ)
 apply div_pos _ g
 refine sum_pos' (fun i _=> by positivity) ⟨W,hw,?_⟩
 rw [show 4=2*2 by decide,pow_mul]
 exact pow_pos hw' _
def Close (n k r:ℕ)(top:Bool)(b θ η ξ γ δ L:ℝ):Prop:=
 ∀(F:Field (Fin n))(C:ℝ),Peak k F C→ L< C→∀I:Finset (Fin n),I.card=r→
  (∀i∈I,top=true→0≤ margin b θ η ξ γ δ F i)→
  (∀i∉I,top=false→¬0≤ margin b θ η ξ γ δ F i)→
  Conclusion n k∧ Conclusion n (n-k)
def Branch (n k r:ℕ)(top:Bool)(b θ η ξ γ δ:ℝ):Prop:=
 ∃L:ℝ,(∀C:ℝ,0< C→ Guarantee n k C→ C≤ L→ Conclusion n k∧ Conclusion n (n-k))∧
  Close n k r top b θ η ξ γ δ L
theorem close_adjacent (hk:4 ≤ k) (hn:2*k+2 ≤ n) (hs:s+1 ≤ k)
    (lower:Branch n k s false b θ η ξ γ δ)
    (upper:Branch n k (s+1) true b θ η ξ γ δ):Conclusion n k ∧ Conclusion n (n-k):=by
  classical
  obtain ⟨G,d,hp⟩:=peak (show 2 ≤ k by omega) (show k ≤ n by omega) (by omega)
  obtain ⟨L₀,lb,lo⟩:=lower
  obtain ⟨L₁,ub,hi⟩:=upper
  rcases le_or_gt d L₀ with h|h
  · exact lb d (hp.positive (by omega)) hp.best h
  rcases le_or_gt d L₁ with h'|h'
  · exact ub d (hp.positive (by omega)) hp.best h'
  let V:=univ.filter (fun i=> 0 ≤ margin b θ η ξ γ δ G i)
  by_cases hv:V.card ≤ s
  · have ht:s ≤ (univ:Finset (Fin n)).card:=by simp only [card_univ,Fintype.card_fin];omega
    obtain ⟨I,sub,_,hi⟩:=exists_subsuperset_card_eq (subset_univ V) hv ht
    exact lo G d hp h I hi
      (by simp) (fun i hi _ ha=> hi (sub (mem_filter.mpr ⟨mem_univ i,ha⟩)))
  · obtain ⟨I,sub,hi'⟩:=exists_subset_card_eq (show s+1 ≤ V.card by omega)
    exact hi G d hp h' I hi'
      (fun i hj _=> (mem_filter.mp (sub hj)).2) (by simp)
end Part06.MarkTrace.Short
end
section
namespace Part09
namespace MarkTrace.Short.Cert.Twin
open Finset MarkTrace.Short.Packed
def offset:ℕ:=2^108
def plug(w:ℕ→ℤ)(k:ℕ):=(offset+w k).toNat
def spots(d:ℕ):List ℕ:=
 (List.range 64).filter fun k=> live k=true∧ k/8-k%8≤ d∧ k%8≤ d
lemma spots_eq(d:ℕ):(spots d).toFinset=lanes d:=by
 ext
 simp[spots,lanes]
lemma fold_spots {A:Type}[AddCommMonoid A](d:ℕ)(f:ℕ→ A):
  (spots d).foldr (fun k v=> f k+v) 0=∑k∈lanes d,f k:=by
 rw[← spots_eq]
 have h:(spots d).Nodup:=List.nodup_range.filter _
 generalize spots d=l at*
 induction l with
 | nil=> simp
 | cons a l ih=>
  rw[List.nodup_cons] at h
  simp[ih h.2,h.1]
def backwards (d:ℕ)(w:ℕ→ℤ):=
 (spots d).foldr (fun k z=> (plug w k <<< (256*(63-k)))+z) 0
lemma backwards_eq(d:ℕ)(w:ℕ→ℤ):
  backwards d w=∑k∈lanes d,plug w k*base^(63-k):=by
 simp only[backwards,Nat.shiftLeft_eq,pow_mul,base,fold_spots]
def safe(d:ℕ)(w:ℕ→ℤ):Prop:=
 ∀k∈lanes d,(w k).natAbs≤ offset
instance(d:ℕ)(w:ℕ→ℤ):Decidable (safe d w):=
 if h:(spots d).all (fun k=> decide ((w k).natAbs≤ offset))=true then
  isTrue (by simpa[safe,←spots_eq]using h)
 else isFalse (by simpa[safe,←spots_eq]using h)
def lossCtl (d:ℕ)(B:Grid Jet)(i j:ℕ):ℤ:=
 let A:=B i j
 (A.norm:ℤ)- (spots d).foldr (fun k v=> |slot A k|+v) 0
lemma lossCtl_eq(d:ℕ)(B:Grid Jet):lossCtl d B=fees d B:=by
 funext i j
 simp only[lossCtl,fees,loss,fold_spots]
def evalControl (d:ℕ)(A:Jet)(w:ℕ→ℤ):ℤ:=
 let t:=backwards d w
 (digit (A.p*t) 63:ℤ)-digit (A.q*t) 63
def krPrice(d:ℕ)(A:Jet)(w:ℕ→ℤ):ℤ:=
 if safe d w then evalControl d A w-evalControl d A 0 else price d A w
variable {d:ℕ} {w:ℕ → ℤ}
def expand(d:ℕ)(f:Vec)(w:ℕ→ℤ)(i:ℕ):=
 ∑k∈lanes d,∑j∈range length,if j+(63-k)=i then f j*plug w k else 0
lemma expand_eq {f:Vec} (hf:clean f) (d:ℕ) (w:ℕ → ℤ):
    pack f * backwards d w=pack (expand d f w):=by
  simp only [pack_sum,backwards_eq,expand,sum_mul,mul_sum]
  conv_rhs=> rw [sum_comm]
  refine sum_congr rfl fun k hk=> ?_
  conv_rhs=> rw [sum_comm]
  refine sum_congr rfl fun j hj=> ?_
  by_cases hu:live j=true
  · have h1:j+(63-k) < length:=by
      simp only [live,decide_eq_true_eq] at hu
      change _<127
      omega
    simp only [ite_mul,zero_mul,sum_ite_eq,mem_range,h1,↓reduceIte,pow_add]
    ring
  · simp [hf j (mem_range.mp hj) (by simpa using hu)]
lemma expand_fit {f:Vec} (hf:MarkTrace.Short.Packed.mass f ≤ cap) (hw:safe d w):
  fits (expand d f w):=by
 intro i _
 calc
  _ ≤ ∑ k ∈ lanes d,∑ j ∈ range length,f j * (2*offset):=by
   refine sum_le_sum fun k hk=> sum_le_sum fun j _=> ?_
   split
   · exact Nat.mul_le_mul_left _ (by have:=hw k hk;unfold plug;omega)
   · exact Nat.zero_le _
  _= (lanes d).card * (MarkTrace.Short.Packed.mass f * (2*offset)):=by simp [MarkTrace.Short.Packed.mass,sum_mul]
  _≤64 * (cap*(2*offset)):=Nat.mul_le_mul (by
     simpa only [lanes,card_range] using (card_filter_le (s:=range 64) (p:=fun k=> live k=true ∧ k/8-k%8 ≤ d ∧ k%8 ≤ d)))
    (Nat.mul_le_mul_right _ hf)
  _ < base:=by decide
lemma eval_control_digit {p:ℕ} {f:Vec} (hp:p=pack f)
    (cf:clean f) (hf:MarkTrace.Short.Packed.mass f ≤ cap) (hw:safe d w):
    digit (p*backwards d w) 63=∑ k ∈ lanes d,digit p k * plug w k:=by
  rw [hp,expand_eq cf,digit_pack (expand_fit hf hw) (by decide)]
  refine sum_congr rfl fun k hk=> ?_
  have h:=mem_range.mp (lanes_subset d hk)
  have hk':=mem_range.mp (mem_filter.mp hk).1
  rw [digit_pack (f:=f) _ h]
  · simp only [show ∀ j:ℕ,j + (63-k)=63 ↔ k=j from fun j=> by omega,
      sum_ite_eq,mem_range,h,↓reduceIte]
  · intro i hi
    exact lt_trans (mass_small (lt_of_le_of_lt hf cap_lt) i hi) half_lt
lemma eval_control (A:Jet)(hw:safe d w):
  evalControl d A w=∑k∈lanes d,slot A k* ((offset:ℤ)+w k):=by
 dsimp only[evalControl]
 rw[eval_control_digit A.hp A.cf ((Nat.le_add_right _ _).trans A.bound) hw,
   eval_control_digit A.hq A.cg ((Nat.le_add_left _ _).trans A.bound) hw,
   Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
 refine sum_congr rfl fun k hk=> ?_
 simp only[Nat.cast_mul,slot,plug,Int.toNat_of_nonneg (show 0≤(offset:ℤ)+w k from by
  have:=hw k hk;omega),sub_mul]
lemma krPrice_eq (d:ℕ)(A:Jet)(w:ℕ→ℤ):krPrice d A w=price d A w:=by
 unfold krPrice
 split
 next h=>
  rw[eval_control _ h,eval_control _ (show safe d 0 by simp[safe]),← sum_sub_distrib]
  exact sum_congr rfl fun _ _=> by simp[mul_add]
 next=> rfl
abbrev Pair:=ℕ×ℕ
def grant (d:ℕ)(A:Jet)(w:ℕ→ℤ):Pair:=
 let t:=backwards d w
 let u:=backwards d 0
 (digit (A.p*t) 63+digit (A.q*u) 63,digit (A.q*t) 63+digit (A.p*u) 63)
def toll (m d:ℕ)(B:Grid Jet)(w:ℕ→ℤ)(i j:ℕ):Pair:=
 let g:=grant d (B i j) w
 if i=j then
  let t:=w 0*total m (lossCtl d B i)
  (g.1+ (-t).toNat,g.2+t.toNat)
 else g
def stepPair (P:Grid Pair) (i j:ℕ):Pair:=
 let p:=(P 0 0).1-(P 0 0).2
 let r:=P (i+1) (j+1)
 let b:=P 0 (i+1)
 let c:=P 0 (j+1)
 (p*r.1 + b.1*c.2 + b.2*c.1,p*r.2 + b.1*c.1 + b.2*c.2)
def certifyPair:ℕ→ Grid Pair→ Bool
 | 0,_=> true
 | n+1,P=> decide ((P 0 0).2<(P 0 0).1) && certifyPair n (stepPair P)
def coeffPair (m d:ℕ)(B:Grid Jet)(w:ℕ→ℤ):Bool:=
 if safe d w then certifyPair m (toll m d B w)else pd m (paid m d B w)
def asZ(p:Pair):=(p.1:ℤ)-p.2
lemma grant_eq (A:Jet)(hw:safe d w):asZ (grant d A w)=price d A w:=by
 rw[←krPrice_eq,krPrice,if_pos hw]
 simp only[asZ,grant,evalControl,Nat.cast_add]
 ring
lemma toll_eq (m:ℕ)(B:Grid Jet)(hw:safe d w):
    (fun i j=> asZ (toll m d B w i j))=paid m d B w:=by
  funext i j
  have h:=grant_eq (B i j) hw
  by_cases hij:i=j
  · simp only[toll,hij,↓reduceIte,paid,lossCtl_eq,asZ,Nat.cast_add] at*
    omega
  · simpa only[paid,toll,if_neg hij,mul_zero,sub_zero] using h
lemma pair_pd (n:ℕ)(P:Grid Pair):
  certifyPair n P=pd n (fun i j=> asZ (P i j)):=by
 induction n generalizing P with
 |zero=> rfl
 |succ n ih=>
  by_cases h:(P 0 0).2<(P 0 0).1
  ·have t:0< asZ (P 0 0):=by unfold asZ;omega
   rw[certifyPair,pd,ih]
   simp only[decide_eq_true h,decide_eq_true t,Bool.true_and]
   apply congrArg (pd n)
   funext i j
   simp only[asZ,smaller,stepPair,Nat.cast_add,Nat.cast_mul,Nat.cast_sub h.le]
   ring
  ·have t:¬0< asZ (P 0 0):=by unfold asZ;omega
   simp[certifyPair,pd,h,t]
lemma coeffPair_eq (m d:ℕ)(B:Grid Jet)(w:ℕ→ℤ):
  coeffPair m d B w=pd m (paid m d B w):=by
 unfold coeffPair
 split
 next h=> rw[pair_pd,toll_eq m B h]
 next=> rfl
end MarkTrace.Short.Cert.Twin
namespace MarkTrace.Short.Cert.Twin
def fast (c m:ℕ) (B:Grid Jet):Bool:=
 if c=0 then baseline m (chooseUpper B)
 else
  let d:=c%8
  let s:=c/8%8+1
  let t:=c/64+1
  forallBelow s fun a=> forallBelow t fun b=>
   forallBelow (d+1) fun i=> forallBelow (d+1) fun j=>
    coeffPair m d (chooseUpper B) (weight d s a t b i j)
theorem fast_eq(c m:ℕ)(B:Grid Jet):fast c m B=ps c m B:=by
 simp only[fast,ps,checkRect,coeffPair_eq]
end MarkTrace.Short.Cert.Twin
namespace MarkTrace.Short.Cert.Twin
def reuse(c:ℕ)(f:ℕ→ Bool):=
 if c=3 then f 3 else if c=2 then f 2 else if c=4 then f 4 else
 if c=1 then f 1 else if c=5 then f 5 else if c=6 then f 6 else f c
lemma reuse_eq(c:ℕ)(f:ℕ→ Bool):reuse c f=f c:=by
 unfold reuse
 split_ifs<;> subst_vars<;> rfl
def compact(c n:ℕ)(B:Grid Jet):=reuse c fun r=> fast r n B
def scalar(c:ℕ)(v:Jet):=if c=0 then v.pos else compact c 1 fun _ _=> v
lemma compact_eq(c n:ℕ)(B:Grid Jet):compact c n B=ps c n B:=by
 simp only[compact,reuse_eq,fast_eq]
lemma scalar_eq(c:ℕ)(v:Jet):scalar c v=pp c v:=by
 simp only[scalar,pp,compact_eq]
end MarkTrace.Short.Cert.Twin
end Part09
namespace PlaneBound
section
def slope(t:ℝ):=(1-t)*(1+3*t)/(t^2*(1+t)^2)
def intercept(t:ℝ):=(1-t)^2/(t*(1+t))+t*slope t
theorem tangent {x z t:ℝ}(ht:0< t)(ht1:t<1)
  (hx:0≤ x)(hz:0< z)(h:x*(1-z)^2≤ z*(1+z)):
  x*(intercept t-slope t*z)≤1:=by
 have hb:0≤ slope t:=by
  unfold slope
  have:=sub_pos.mpr ht1
  positivity
 have e: (1-z)^2-(intercept t-slope t*z)*z*(1+z)=
   (z-t)^2*(1/t^2+slope t*z):=by
  unfold intercept slope
  field_simp
  ring
 have k:0≤ (1-z)^2-(intercept t-slope t*z)*z*(1+z):=by
  rw[e]
  positivity
 apply le_of_mul_le_mul_left _ (show 0< z*(1+z) by positivity)
 nlinarith only[h,mul_nonneg hx k]
variable {Ω: Type*} (E: (Ω → ℝ) →ₗ[ℝ] ℝ)
  (pos: ∀ X: Ω → ℝ, 0 ≤ E (fun i => X i ^ 2))
  {F H: Ω → ℝ} {x: ℝ}
  (hF: E (fun i => F i ^ 4) = 1)
  (hf: E (fun i => F i ^ 3 * H i) = x)
  (hh: E (fun i => F i * H i ^ 3) = E (fun i => H i ^ 4))
  (hH: E (fun i => H i ^ 4) ≤ x^2)
include pos hF hf hh hH in
theorem angle {z:ℝ} (hx:0 < x) (hx1:x < 1)
  (hz:E (fun i=> (H i * (F i - H i))^2)=x*(1-x)*z):
  x*(1-z)^2 ≤ z*(1+z):=by
 let u:=E (fun i=> F i ^ 2 * H i ^ 2)
 let v:=E (fun i=> H i ^ 4)
 have hu:0 ≤ u:=by simpa only [u,mul_pow] using pos (fun i=> F i * H i)
 have hv:v ≤ x^2:=hH
 have w:u-v=x*(1-x)*z:=by
  rw [← hz]
  have e: (fun i=> (H i * (F i - H i))^2)=
    (fun i=> F i ^ 2 * H i ^ 2) - (2:ℝ) • (fun i=> F i * H i ^ 3)
    + (fun i=> H i ^ 4):=by
   ext i
   simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
   ring
  rw [e,map_add,map_sub,map_smul,hh,smul_eq_mul]
  unfold u v
  ring
 have h:=pos (fun i=> x^2*F i^2-(x+u)*F i*H i+x*H i^2)
 have id: (fun i=> (x^2*F i^2-(x+u)*F i*H i+x*H i^2)^2)=
   x^4 • (fun i=> F i ^ 4) - (2*x^2*(x+u)) • (fun i=> F i ^ 3 * H i)
   + ((x+u)^2+2*x^3) • (fun i=> F i ^ 2 * H i ^ 2)
   - (2*x*(x+u)) • (fun i=> F i * H i ^ 3) + x^2 • (fun i=> H i ^ 4):=by
  ext i
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
 rw [id] at h
 simp only [map_add,map_sub,map_smul,smul_eq_mul,hF,hf,hh] at h
 change 0 ≤ x^4*1-2*x^2*(x+u)*x+((x+u)^2+2*x^3)*u-2*x*(x+u)*v+x^2*v at h
 have h1:x^2*(x-u) ≤ (u-v)*(x+u):=by
  apply le_of_mul_le_mul_left _ (show 0 < x+u by positivity)
  nlinarith only [h,mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hv)]
 have hw:0 ≤ u-v:=by
  rw [w,← hz]
  exact pos _
 have h2:x^2*(x-(x^2+(u-v))) ≤ (u-v)*(x+x^2+(u-v)):=by
  nlinarith only [h1,mul_nonneg (add_nonneg (sq_nonneg x) hw) (sub_nonneg.mpr hv)]
 rw [w] at h2
 apply le_of_mul_le_mul_left _ (show 0 < x^2*(1-x) from
  mul_pos (by positivity) (sub_pos.mpr hx1))
 nlinarith only [h2]
include pos hF hf hh hH in
theorem planeEstimate {t:ℝ} (hx:0 ≤ x) (hx1:x < 1)
    (ht:0 < t) (ht1:t < 1):
    (intercept t*x-1)*(1-x) ≤ slope t*E (fun i=> (H i*(F i-H i))^2):=by
  have hw:=pos (fun i=> H i*(F i-H i))
  rcases hx.eq_or_lt with he|h
  · rw [← he]
    have hb:0 ≤ slope t:=by
      unfold slope
      have:=sub_pos.mpr ht1
      positivity
    exact le_trans (by norm_num: (intercept t*0-1)*(1-0) ≤ 0) (mul_nonneg hb hw)
  let z:=E (fun i=> (H i*(F i-H i))^2)/(x*(1-x))
  have hd:=mul_pos h (sub_pos.mpr hx1)
  have hz:E (fun i=> (H i*(F i-H i))^2)=x*(1-x)*z:=
    (mul_div_cancel₀ _ hd.ne').symm
  have ha:=angle E pos hF hf hh hH h hx1 hz
  have hz':0 < z:=by
    rcases (div_nonneg hw hd.le:0 ≤ z).eq_or_lt with e|e
    · change 0=z at e
      rw [← e] at ha
      nlinarith
    exact e
  have hb:=tangent ht ht1 hx hz' ha
  rw [hz]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hx1.le)]
include pos hF hf hh hH in
theorem compensate {t k A B:ℝ}(hx:0≤ x)(hx1:x<1)
  (ht:0< t)(ht1:t<1)(hk:0≤ k)(hp:k*(1-x)≤ B)
  (hm:k*(slope t*E (fun i=> (H i*(F i-H i))^2))≤
   (A+(intercept t-1)*k*x)*(1-x)):
  0≤ A+B:=by
 have e:=planeEstimate E pos hF hf hh hH hx hx1 ht ht1
 apply le_of_mul_le_mul_left _ (sub_pos.mpr hx1)
 nlinarith only[hm,mul_le_mul_of_nonneg_left e hk,
  mul_le_mul_of_nonneg_left hp (sub_pos.mpr hx1).le]
include pos in
theorem projection {L C t k A B:ℝ} (hl:0 < L) (hc:L ≤ C)
    (hF':E (fun i=> F i ^ 4)=C)
    (hf':E (fun i=> F i ^ 3 * H i)=C*x)
    (hh':E (fun i=> F i * H i ^ 3)=E (fun i=> H i ^ 4))
    (hH':E (fun i=> H i ^ 4) ≤ C*x^2)
    (hx:0 ≤ x) (hx1:x < 1)
    (ht:0 < t) (ht1:t < 1) (hk:0 ≤ k) (hp:k*(1-x) ≤ B)
    (hm:slope t*k/L * E (fun i=> (H i*(F i-H i))^2) ≤
      (A+(intercept t-1)*k*x)*(1-x)):
    0 ≤ A+B:=by
  have hC:=hl.trans_le hc
  have hb:0 ≤ slope t:=by
    unfold slope
    have:=sub_pos.mpr ht1
    positivity
  refine compensate (C⁻¹ • E) (F:=F) (H:=H) ?_ ?_ ?_ ?_ ?_ hx hx1 ht ht1 hk hp ?_
  · intro X
    exact mul_nonneg (inv_nonneg.mpr hC.le) (pos X)
  · simp only [LinearMap.smul_apply,smul_eq_mul,hF',inv_mul_cancel₀ hC.ne']
  · simp only [LinearMap.smul_apply,smul_eq_mul,hf',inv_mul_cancel_left₀ hC.ne']
  · simp only [LinearMap.smul_apply,smul_eq_mul,hh']
  · change C⁻¹ * _ ≤ _
    exact (inv_mul_le_iff₀ hC).mpr hH'
  · apply le_trans _ hm
    simp only [LinearMap.smul_apply,smul_eq_mul]
    rw [show k*(slope t*(C⁻¹*E (fun i=> (H i*(F i-H i))^2)))=
        slope t*k/C*E (fun i=> (H i*(F i-H i))^2) by rw [div_eq_mul_inv];ring]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
      (mul_nonneg hb hk) hl hc) (pos _)
end
end PlaneBound
namespace PlaneBound
open Finset
section
theorem fold_closed {ι T:Type*} [Fintype ι]
    (e:T → Equiv.Perm ι)
    (C:Set (ι → ℝ)) (hc:IsClosed C)
    (h:∀ w ∈ C,∀ t, (fun i=> (w i+w (e t i))/2) ∈ C)
    (v:ι → ℝ) (hv:v ∈ C):
    ∃ w ∈ C,∀ t i,w i=w (e t i):=by
  let K:=Set.Icc (fun _:ι=> -‖v‖) (fun _=> ‖v‖)
  have he:v ∈ K:=by
    have u (i:ι):=abs_le.mp (show |v i| ≤ ‖v‖ from by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i)
    exact ⟨fun i=> (u i).1,fun i=> (u i).2⟩
  have c:IsCompact (K ∩ C):=isCompact_Icc.inter_right hc
  let g (w:ι → ℝ):=∑ i, (w i)^2
  have cg:Continuous g:=by unfold g;fun_prop
  obtain ⟨w,⟨hw,hq⟩,hm⟩:=c.exists_isMinOn ⟨v,he,hv⟩ cg.continuousOn
  refine ⟨w,hq,fun t i=> ?_⟩
  let a (j:ι):= (w j + w (e t j))/2
  have ha:a ∈ K:=by
    constructor <;> intro j
    · exact le_div_iff₀ (by norm_num: (0:ℝ)<2) |>.mpr
        (by rw [mul_two];exact add_le_add (hw.1 j) (hw.1 (e t j)))
    · exact div_le_iff₀ (by norm_num: (0:ℝ)<2) |>.mpr
        (by rw [mul_two];exact add_le_add (hw.2 j) (hw.2 (e t j)))
  have hn:g w ≤ g a:=@hm a ⟨ha,h w hq t⟩
  by_contra hne
  have hlt:∑ j, (a j)^2 < ∑ j, ((w j)^2+(w (e t j))^2)/2:=by
    apply sum_lt_sum
    · intro j _
      unfold a
      nlinarith only [sq_nonneg (w j - w (e t j))]
    refine ⟨i,mem_univ _,?_⟩
    unfold a
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  rw [← sum_div,sum_add_distrib,
      Equiv.sum_comp (e t) (fun j=> (w j)^2)] at hlt
  unfold g at hn
  linarith only [hlt,hn]
end
end PlaneBound
namespace PlaneBound
section
open Finset
variable {α Ω: Type*} [DecidableEq α]
def dev(m k:ℝ):=k*(m-k)
def total(A:Finset α)(b:α→Ω→ℝ)(w:Ω):=∑i∈A,b i w
def split(b:α→Ω→ℝ)(i j:α)(w:Ω):=(b i w-b j w)^2
omit[DecidableEq α]in
lemma pair_sum (A:Finset α)(b:α→ℝ)(h:∀i,b i=0∨ b i=1):
  (∑i∈A,∑j∈A,(b i-b j)^2)=
   2*dev A.card (∑i∈A,b i):=by
 have e (i j:α):(b i-b j)^2=b i+b j-2*b i*b j:=by
  rcases h i with hi|hi<;> rcases h j with hj|hj<;> norm_num[hi,hj]
 simp_rw[e]
 simp only[sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
  ←mul_sum,←sum_mul,dev]
 ring
lemma pair_cost (E: (Ω → ℝ) →ₗ[ℝ] ℝ) (A:Finset α)
    (b:α → Ω → ℝ) (h:∀ i w,b i w=0 ∨ b i w=1)
    (g:Ω → ℝ) (c:ℝ)
    (hc:∀ i ∈ A,∀ j ∈ A,i ≠ j → E (fun w=> g w * split b i j w)=c):
    (A.card:ℝ)*(A.card-1)*c=
    2*E (fun w=> g w * dev A.card (total A b w)):=by
  let p (i j:α):=fun w=> g w * split b i j w
  have e: (∑ i ∈ A,∑ j ∈ A,p i j)=
      (2:ℝ) • (fun w=> g w * dev A.card (total A b w)):=by
    ext w
    simp only [Finset.sum_apply,p,split,total,← mul_sum,Pi.smul_apply,smul_eq_mul]
    rw [pair_sum A (fun i=> b i w) (fun i=> h i w)]
    ring
  have id:∀ i ∈ A,∑ j ∈ A,E (p i j)= (A.card-1)*c:=by
    intro i hi
    calc
      _=∑ j ∈ A, (c - if j=i then c else 0):=by
        apply sum_congr rfl
        intro j hj
        by_cases hij:j=i
        · subst j
          have h0:p i i=0:=by ext;simp [p,split]
          simp [h0]
        simp [hij,p,hc i hi j hj (Ne.symm hij)]
      _=_:=by simp [sum_sub_distrib,hi];ring
  have z:=congrArg E e
  simp only [map_sum,map_smul,smul_eq_mul] at z
  rw [sum_congr rfl id,sum_const,nsmul_eq_mul] at z
  rw [mul_assoc,z]
theorem swap_price (E: (Ω → ℝ) →ₗ[ℝ] ℝ) (A:Finset α)
  (b:α → Ω → ℝ) (h:∀ i w,b i w=0 ∨ b i w=1)
  (g:Ω → ℝ)
  (invar:∀ i ∈ A,∀ j ∈ A,∀ k ∈ A,i ≠ j → i ≠ k →
    E (fun w=> g w * split b i j w)=E (fun w=> g w * split b i k w))
  (hpos:0 ≤ E (fun w=> g w * dev A.card (total A b w)))
  {x y:α} (hx:x ∈ A) (hy:y ∈ A) (hd:x ≠ y):
  0 ≤ E (fun w=> g w * split b x y w):=by
 let p (i j:α):=E (fun w=> g w * split b i j w)
 have symm (i j:α):p i j=p j i:=by
  unfold p split
  congr 1
  ext w
  rw [sub_sq_comm]
 have eq (i) (hi:i ∈ A) (j) (hj:j ∈ A) (hij:i ≠ j):
   p i j=p x y:=by
  by_cases hi':i=x
  · subst i;exact invar x hx j hj y hy hij hd
  calc
   p i j=p i x:=invar i hi j hj x hx hij hi'
   _=p x i:=symm i x
   _=p x y:=invar x hx i hi y hy (Ne.symm hi') hd
 have r:=pair_cost E A b h g (p x y) eq
 have hs:1 < (A.card:ℝ):=by exact_mod_cast one_lt_card.mpr ⟨x,hx,y,hy,hd⟩
 apply nonneg_of_mul_nonneg_right _ (mul_pos (by linarith:0 < (A.card:ℝ)) (sub_pos.mpr hs))
 exact r.symm ▸ mul_nonneg (by norm_num) hpos
end
end PlaneBound
namespace PlaneBound
open Finset
section
variable {α Ω: Type*} [DecidableEq α]
structure Bits (α Ω:Type*)[DecidableEq α] where
 E: (Ω→ℝ) →ₗ[ℝ] ℝ
 b:α→Ω→ℝ
 τ:α→α→Ω→Ω
 bit:∀i w,b i w=0∨ b i w=1
 move:∀i j k w,b k (τ i j w)=b (Equiv.swap i j k) w
 fixed:∀i j f,E (fun w=> f (τ i j w))=E f
namespace Bits
variable (M: Bits α Ω) {x y z t: α} {A L: Finset α} {g: Ω → ℝ}
def Sym (A:Finset α)(g:Ω→ℝ):=∀i∈A,∀j∈A,∀w,g (M.τ i j w)=g w
lemma single (hs:M.Sym A g)
  (hp:0≤ M.E (fun w=> g w*dev A.card (total A M.b w)))
  (hx:x∈A)(hy:y∈A)(hd:x≠y):
  0≤ M.E (fun w=> g w*split M.b x y w):=by
 apply swap_price M.E A M.b M.bit g _ hp hx hy hd
 intro i _ j hj k hk hij hik
 rw[←M.fixed j k (fun w=> g w*split M.b i j w)]
 simp only[hs j hj k hk,split,M.move,Equiv.swap_apply_of_ne_of_ne hij hik,
  Equiv.swap_apply_left]
lemma adjusted (hx:x ∈ A) (hy:y ∈ A) (hd:x ≠ y) (w:Ω):
  let L:= (A.erase x).erase y
  split M.b x y w * dev L.card (total L M.b w)=
   split M.b x y w * dev (A.card-2) (total A M.b w-1):=by
 let L:= (A.erase x).erase y
 have h:y ∈ A.erase x:=mem_erase.mpr ⟨hd.symm,hy⟩
 have e:M.b x w + (M.b y w + total L M.b w)=total A M.b w:=by
  unfold total L
  rw [add_sum_erase _ (fun i=> M.b i w) h,add_sum_erase _ (fun i=> M.b i w) hx]
 have hl: ((A.erase x).erase y).card + 2=A.card:=by
  have e1:=card_erase_add_one hx
  have e2:=card_erase_add_one h
  omega
 have e': (A.card:ℝ) - 2=L.card:=by
  rw [← hl,Nat.cast_add,Nat.cast_ofNat,add_sub_cancel_right]
 dsimp only
 rw [e',← e]
 rcases M.bit x w with p|p <;> rcases M.bit y w with q|q <;>
  simp only [split,p,q,L,dev] <;> ring_nf
lemma twice (hs:M.Sym A g) (ht:M.Sym L g)
    (hx:x ∈ A) (hy:y ∈ A) (hd:x ≠ y)
    (hz:z ∈ L) (ht':t ∈ L) (hne:z ≠ t)
    (hxl:x ∉ L) (hyl:y ∉ L) (D:Ω → ℝ)
    (hsd:M.Sym A D)
    (he:∀ w,split M.b x y w * dev L.card (total L M.b w)=split M.b x y w * D w)
    (hp:0 ≤ M.E (fun w=> g w * D w * dev A.card (total A M.b w))):
    0 ≤ M.E (fun w=> g w * split M.b x y w * split M.b z t w):=by
  have h0:=M.single (g:=fun w=> g w * D w) (A:=A)
    (fun i hi j hj w=> by simp only [hs i hi j hj,hsd i hi j hj]) hp hx hy hd
  apply M.single (A:=L) (g:=fun w=> g w * split M.b x y w) _ _ hz ht' hne
  · intro i hi j hj w
    have e (x:α) (h:x ∉ L):M.b x (M.τ i j w)=M.b x w:=by
      rw [M.move,Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hi h).symm
        (ne_of_mem_of_not_mem hj h).symm]
    simp only [ht i hi j hj,split,e x hxl,e y hyl]
  · refine h0.trans_eq (congrArg M.E ?_)
    ext w
    rw [mul_assoc (g w) (split M.b x y w),he]
    ring
end Bits
end
end PlaneBound
namespace PlaneBound.Bits
section
open Finset
variable {α Ω T: Type*} [DecidableEq α] [Fintype α]
  (M: Bits α Ω)
def line(a:ℝ)(d:α→ℝ)(w:Ω):=a+∑i,d i*M.b i w
def price (g:Ω→ℝ)(a:ℝ)(d:α→ℝ):=
 M.E (fun w=> g w*M.line a d w^2)
theorem line_swap (a:ℝ) (d:α → ℝ) (x y:α) (w:Ω):
  M.line a d (M.τ x y w)=
   M.line a (fun i=> d (Equiv.swap x y i)) w:=by
 unfold line
 simp only [M.move]
 congr 1
 simpa only [Equiv.swap_apply_self] using
  Equiv.sum_comp (Equiv.swap x y) (fun i=> d (Equiv.swap x y i) * M.b i w)
lemma diff_swap (a:ℝ)(d:α→ℝ)(x y:α)(w:Ω):
  M.line a d w-M.line a d (M.τ x y w)=(d x-d y)*(M.b x w-M.b y w):=by
 rw[M.line_swap]
 by_cases h:x=y
 ·subst y;simp
 unfold line
 rw[add_sub_add_left_eq_sub,←sum_sub_distrib]
 let f (i:α):=d i*M.b i w-d (Equiv.swap x y i)*M.b i w
 change(∑i,f i)=_
 have hy:y∈(univ.erase x):=mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩
 rw[←add_sum_erase _ f (mem_univ x),←add_sum_erase _ f hy]
 have hz:∑i∈(univ.erase x).erase y,f i=0:=by
  apply sum_eq_zero
  intro i hi
  rw[mem_erase,mem_erase]at hi
  simp[f,Equiv.swap_apply_of_ne_of_ne hi.2.1 hi.1]
 rw[hz]
 simp only[f,Equiv.swap_apply_left,Equiv.swap_apply_right]
 ring
theorem line_mid {g:Ω → ℝ} (a:ℝ) (d:α → ℝ) (x y:α)
  (hg:∀ w,g (M.τ x y w)=g w)
  (hp:0 ≤ M.E (fun w=> g w * split M.b x y w)):
  M.price g a (fun i=> (d i+d (Equiv.swap x y i))/2) ≤ M.price g a d:=by
 let u w:=g w * M.line a d w ^ 2
 let v w:=g w * split M.b x y w
 have e: (fun w=> g w * M.line a (fun i=> (d i+d (Equiv.swap x y i))/2) w ^ 2)=
   ((2:ℝ)⁻¹ • (u + (fun w=> u (M.τ x y w)))) - ((d x-d y)^2/4) • v:=by
  ext w
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,u,v,hg,split]
  have em:M.line a (fun i=> (d i+d (Equiv.swap x y i))/2) w=
    (M.line a d w + M.line a d (M.τ x y w))/2:=by
   rw [M.line_swap]
   simp only [line,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib]
   ring
  rw [em]
  linear_combination -(g w / 4) * congrArg (fun z:ℝ=> z^2) (M.diff_swap a d x y w)
 unfold price
 rw [e,map_sub,map_smul,map_smul,map_add,M.fixed]
 change 0 ≤ M.E v at hp
 simp only [smul_eq_mul]
 change _ ≤ M.E u
 nlinarith only [mul_nonneg (sq_nonneg (d x-d y)) hp]
theorem line_positive [Fintype Ω] (x y:T → α) {g:Ω → ℝ} (a:ℝ)
  (hg:∀ j w,g (M.τ (x j) (y j) w)=g w)
  (h1:∀ j,0 ≤ M.E (fun w=> g w * split M.b (x j) (y j) w))
  (h0:∀ d, (∀ j,d (x j)=d (y j)) → 0 ≤ M.price g a d)
  (d:α → ℝ):0 ≤ M.price g a d:=by
 have c:Continuous (M.price g a):=by
  unfold price line
  apply M.E.continuous_of_finiteDimensional.comp
  fun_prop
 obtain ⟨v,hv,hs⟩:=fold_closed (fun j=> Equiv.swap (x j) (y j))
  _ (isClosed_le c (continuous_const (y:=M.price g a d)))
  (fun u h j=> (M.line_mid a u _ _ (hg j) (h1 j)).trans h) d (le_refl (M.price g a d))
 exact le_trans (h0 v (fun j=> by simpa using hs j (x j))) hv
end
end PlaneBound.Bits
namespace PlaneBound
open Finset
section
variable {α β ι: Type*} [Fintype α] [Fintype β]
def eval2(A:α→α→ℝ)(x:α→ℝ):=∑i,∑j,A i j*x i*x j
def eval1(a x:α→ℝ):=∑i,a i*x i
def tensor(A:α→α→ℝ)(v:β→ℝ)(i j:α×β):=
 A i.1 j.1*v i.2*v j.2
theorem tensor_eq (A:α → α → ℝ) (v:β → ℝ) (x:α → ℝ) (y:β → ℝ):
  eval2 (tensor A v) (fun i=> x i.1 * y i.2)=eval2 A x * (eval1 v y)^2:=by
 simp only [eval2,eval1,tensor,Fintype.sum_prod_type,sq]
 rw [sum_mul]
 apply sum_congr rfl
 intro i _
 rw [sum_mul,sum_comm]
 apply sum_congr rfl
 intro j _
 simp only [sum_mul,mul_sum]
 exact sum_congr rfl fun p _=> sum_congr rfl fun q _=> by ring
theorem eval2_sum (s:Finset ι)(w:ι→ℝ)(B:ι→α→α→ℝ)(x:α→ℝ):
  eval2 (fun p q=> ∑i∈s,w i*B i p q) x=
   ∑i∈s,w i*eval2 (B i) x:=by
 simp only[eval2,sum_mul,mul_sum]
 rw[sum_comm (s:=s)]
 apply sum_congr rfl
 intro p _
 rw[sum_comm]
 exact sum_congr rfl fun i _=> sum_congr rfl fun q _=> by ring
def mode (s:Finset ι) (w:ι → ℝ) (G:ι → α → ℝ)
  (L:ι → β → ℝ) (A:α → α → ℝ) (z:ℝ) (u v:α × β):=
 ∑ i ∈ s,w i * tensor (fun j k=> A j k - z * G i j * G i k) (L i) u v
theorem mode_bound (s:Finset ι) (w:ι → ℝ) (G:ι → α → ℝ)
  (L:ι → β → ℝ) (A:α → α → ℝ) (z:ℝ)
  (h:∀ v,0 ≤ eval2 (mode s w G L A z) v)
  (x:α → ℝ) (y:β → ℝ):
  0 ≤ ∑ i ∈ s,w i * (eval2 A x - z*(eval1 (G i) x)^2) * (eval1 (L i) y)^2:=by
 refine (h (fun u=> x u.1 * y u.2)).trans_eq ?_
 let B i:=tensor (fun j k=> A j k - z * G i j * G i k) (L i)
 apply (eval2_sum s w B _).trans
 apply sum_congr rfl
 intro i _
 have he:eval2 (fun j k=> A j k - z * G i j * G i k) x=
   eval2 A x - z*(eval1 (G i) x)^2:=by
  simp only [eval1,eval2,sq,mul_sum,sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun j _=> sum_congr rfl fun k _=> by ring
 unfold B
 rw [tensor_eq,he,mul_assoc]
end
end PlaneBound
namespace PlaneBound
open Finset
section
variable {ι: Type*}
lemma spread (A:Finset ι)(d:ι→ℝ){c:ℝ}
  (h:A.card=1∨0≤ c):
  c/A.card*(∑i∈A,d i)^2≤ c*(∑i∈A,d i^2):=by
 rcases h with h|h
 ·obtain⟨i,rfl⟩:=card_eq_one.mp h
  simp
 rcases A.eq_empty_or_nonempty with rfl|ha
 ·simp
 have he:(∑i∈A,d i)^2≤ A.card*∑i∈A,d i^2:=sq_sum_le_card_mul_sum_sq
 have hc:0<(A.card:ℝ):=by exact_mod_cast card_pos.mpr ha
 apply le_of_mul_le_mul_left _ hc
 rw[←mul_assoc,mul_div_cancel₀ _ hc.ne']
 exact(mul_le_mul_of_nonneg_left he h).trans_eq (by ring)
theorem cost_test (A L:Finset ι)(d:ι→ℝ){B f c e:ℝ}
  (ha:A.card=1∨0≤ c)(hl:0≤ e)
  (h:(∑i∈L,d i)=-(∑i∈A,d i))
  (test:∀t X:ℝ,0≤ B*t^2+f*t*X+(c/A.card+e/L.card)*X^2)
  (t:ℝ):
  0≤ B*t^2+f*t*(∑i∈A,d i)+
    c*(∑i∈A,d i^2)+e*(∑i∈L,d i^2):=by
 have a:=spread A d ha
 have b:=spread L d (Or.inr hl)
 rw[h,neg_sq]at b
 have s:=test t (∑i∈A,d i)
 rw[add_mul]at s
 linarith only[a,b,s]
end
end PlaneBound
namespace PlaneBound
section
open Finset
variable {α: Type*} [Fintype α] [DecidableEq α]
def cost(A:Finset α)(b c e f g:ℝ)(u:α→ℝ)(B:α→α→ℝ):=
 b*(∑i,u i^2)+c*(∑i,∑j,B i j^2)+
 e*(∑i∈A,u i^2)+f*(∑i∈A,∑j,B i j*u j)+
 g*(∑i∈A,∑j,B i j^2)
theorem axis (A:Finset α) (b c e f g t z:ℝ) (s d:α → ℝ)
  (hs:∑ i,s i^2=2) (hz:∑ i ∈ A,s i^2=2*z)
  (hd:∀ i,s i*d i=0):
  cost A b c e f g (fun i=> t*s i) (fun i j=> s i*d j+s j*d i)=
   2 * ((b+z*e)*t^2 + f*t*(∑ i ∈ A,d i)
   + (2*c+g*(z+1))*(∑ i ∈ A,d i^2)
   + (2*c+g*z)*(∑ i ∈ Aᶜ,d i^2)):=by
 have h (i j): (s i*d j+s j*d i)^2=s i^2*d j^2+d i^2*s j^2:=by
  linear_combination 2*s j*d j*(hd i)
 have v (i j): (s i*d j+s j*d i)*(t*s j)=t*d i*s j^2:=by
  linear_combination t*s i*(hd j)
 have row (i:α): (∑ j, (s i*d j+s j*d i)^2)=
   s i^2*(∑ j,d j^2)+d i^2*2:=by
  simp only [h,sum_add_distrib,← mul_sum,hs]
 unfold cost
 simp only [row,v,mul_pow,sum_add_distrib,← mul_sum,← sum_mul,hs,hz]
 rw [← sum_add_sum_compl A (fun i=> d i^2)]
 ring
def tag(x y i:α):ℝ:=(if i=x then 1 else 0)-(if i=y then 1 else 0)
def off(B:α→α→ℝ)(x y i:α):ℝ:=
 if i=x∨ i=y then 0 else B x i-B y i
omit [Fintype α] in
theorem swap_row {x y:α} (hxy:x ≠ y) (u:α → ℝ) (B:α → α → ℝ)
    (bh:∀ i,B i i=0) (bs:∀ i j,B i j=B j i):
    (fun i=> u i-u (Equiv.swap x y i))= (fun i=> (u x-u y)*tag x y i) ∧
    (fun i j=> B i j-B (Equiv.swap x y i) (Equiv.swap x y j))=
      (fun i j=> tag x y i*off B x y j + tag x y j*off B x y i):=by
  constructor
  · ext i
    by_cases h:i=x
    · subst i;simp [tag,hxy]
    by_cases k:i=y
    · subst i;simp [tag,hxy.symm]
    simp [tag,h,k,Equiv.swap_apply_of_ne_of_ne h k]
  ext i j
  have hyx:=hxy.symm
  have h (a:α):a=x ∨ a=y ∨ (a≠x ∧ a≠y):=by tauto
  rcases h i with rfl|rfl|⟨i1,i2⟩ <;> rcases h j with rfl|rfl|⟨j1,j2⟩ <;>
    simp_all [tag,off,Equiv.swap_apply_of_ne_of_ne]
end
end PlaneBound
namespace PlaneBound
open Finset
section
variable {α: Type*} [Fintype α] [DecidableEq α] {x y: α}
omit[Fintype α]in
lemma wt(hx:x≠y)(A:Finset α):(∑i∈A,tag x y i^2)=
  (if x∈A then 1 else 0)+(if y∈A then 1 else 0):=by
 have e(i:α):tag x y i^2=(if i=x then(1:ℝ)else 0)+(if i=y then 1 else 0):=by
  by_cases hi:i=x
  ·simp[tag,hi,hx]
  by_cases hj:i=y<;> simp[tag,hi,hj,hx.symm]
 simp[e,sum_add_distrib]
def tail(A:Finset α)(x y:α):=(A.erase x).erase y
omit[Fintype α]in
lemma tail_sum(A:Finset α){d:α→ℝ}(a:d x=0)(b:d y=0):
  ∑i∈tail A x y,d i=∑i∈A,d i:=by
 unfold tail
 rw[sum_erase _ b,sum_erase _ a]
theorem gap_test (A:Finset α)(b c e f g t z:ℝ)(d:α→ℝ)
  (hx:x≠y)(dx:d x=0)(dy:d y=0)(hs:∑i,d i=0)
  (hz: (if x∈A then(1:ℝ) else 0)+ (if y∈A then 1 else 0)=2*z)
  (ha: (tail A x y).card=1∨0≤2*c+g*(z+1))
  (hl:0≤2*c+g*z)
  (h:∀t X:ℝ,0≤ (b+z*e)*t^2+f*t*X+
   ((2*c+g*(z+1))/(tail A x y).card+ (2*c+g*z)/(tail Aᶜ x y).card)*X^2):
  0≤ cost A b c e f g (fun i=> t*tag x y i)
   (fun i j=> tag x y i*d j+tag x y j*d i):=by
 have h0: (∑i,tag x y i^2)=2:=by rw[wt hx];norm_num
 have hy (i:α):tag x y i*d i=0:=by
  by_cases a:i=x
  · simp[a,dx]
  by_cases u:i=y<;> simp[tag,a,u,dy]
 rw[axis A b c e f g t z (tag x y) d h0 ((wt hx A).trans hz) hy]
 have sum: (∑i∈tail Aᶜ x y,d i)=-(∑i∈tail A x y,d i):=by
  rw[tail_sum A dx dy,tail_sum Aᶜ dx dy]
  linarith only[sum_add_sum_compl A d,hs]
 have hh:=cost_test _ _ d ha hl sum h t
 have ex:d x^2=0:=by simp[dx]
 have ey:d y^2=0:=by simp[dy]
 rw[tail_sum A dx dy,tail_sum A (d:=fun i=> d i^2) ex ey,
   tail_sum Aᶜ (d:=fun i=> d i^2) ex ey] at hh
 exact mul_nonneg (by norm_num) hh
theorem off_sum(hxy:x≠y)(B:α→α→ℝ)
  (bh:∀i,B i i=0)(bs:∀i j,B i j=B j i)
  (hc:∀i,∑j,B i j=0):∑i,off B x y i=0:=by
 have e(i):off B x y i=B x i-B y i+B x y*tag x y i:=by
  by_cases hi:i=x
  ·subst i;simp[off,tag,hxy,bs x y,bh]
  by_cases hj:i=y<;> simp[off,tag,hi,hj,hxy.symm,bh]
 simp[e,sum_add_distrib,←mul_sum,tag,sum_sub_distrib,hc]
def score(b:α→ℝ)(a:ℝ)(u:α→ℝ)(B:α→α→ℝ):=
 a+6/5*(∑i,u i*b i)+4*(∑i,∑j,B i j*b i*b j)
theorem anti_score (v:α → ℝ) (x y:α) (t:ℝ) (d:α → ℝ):
  score v 0 (fun i=> t*tag x y i) (fun i j=> tag x y i*d j+tag x y j*d i)=
  (v x-v y) * (6/5*t + ∑ i, (8*d i)*v i):=by
 have e:∑ i,tag x y i * v i=v x - v y:=by simp [tag,sub_mul,ite_mul,sum_sub_distrib]
 have h (i j): (tag x y i*d j+tag x y j*d i)*v i*v j=
   tag x y i*v i * (d j*v j) + (d i*v i) * (tag x y j*v j):=by ring
 unfold score
 simp only [h,sum_add_distrib,← mul_sum,← sum_mul,e]
 simp only [mul_assoc t,mul_assoc (8:ℝ),← mul_sum,e]
 ring
end
end PlaneBound
namespace PlaneBound
section
open Finset
abbrev Row(α:Type*):=Option α×α→ℝ
namespace Row
variable {α: Type*} [Fintype α] [DecidableEq α]
def u (X:Row α)(i:α):=X (none,i)
def B (X:Row α)(i j:α):=X (some i,j)
def ok(X:Row α):=(∑i,u X i=0)∧(∀i,B X i i=0)∧
 (∀i j,B X i j=B X j i)∧(∀i,∑j,B X i j=0)
def perm (x y:α):Equiv.Perm (Option α × α):=
 Equiv.prodCongr (Equiv.optionCongr (Equiv.swap x y)) (Equiv.swap x y)
def mov (x y:α)(X:Row α):Row α:=fun i=> X (perm x y i)
def mid(x y:α)(X:Row α):Row α:=fun i=>(X i+mov x y X i)/2
def fixed(A:Finset α)(X:Row α):=
 ∀x y,(x∈A↔y∈A)→ mov x y X=X
def dec (A:Finset α)(f:Row α→ℝ):=
 ∀X,ok X→∀x y,(x∈A↔y∈A)→ f (mid x y X)≤ f X
def lower(A:Finset α)(X Y:Row α):=
 ∀f:Row α→ℝ,Continuous f→ dec A f→ f Y≤ f X
lemma ok_mid {X:Row α} (h:ok X) (x y:α):ok (mid x y X):=by
 have m (i):u (mid x y X) i= (u X i+u X (Equiv.swap x y i))/2:=rfl
 have l (i j):B (mid x y X) i j=
   (B X i j+B X (Equiv.swap x y i) (Equiv.swap x y j))/2:=rfl
 refine ⟨?_,fun i=> ?_,fun i j=> ?_,fun i=> ?_⟩
 · simp only [m,←sum_div,sum_add_distrib,Equiv.sum_comp,h.1,add_zero,zero_div]
 · simp [l,h.2.1]
 · rw [l,l,h.2.2.1 i j,h.2.2.1 (Equiv.swap x y i) (Equiv.swap x y j)]
 · simp only [l,←sum_div,sum_add_distrib,Equiv.sum_comp,h.2.2.2,add_zero,zero_div]
theorem dominate (A:Finset α) {X:Row α} (h:ok X):
  ∃ Y,ok Y ∧ fixed A Y ∧ lower A X Y:=by
 let T:= {p:α × α // p.1 ∈ A ↔ p.2 ∈ A}
 let C:= {Z:Row α | ok Z ∧ lower A X Z}
 have ko:IsClosed {Z:Row α | ok Z}:=by
  simp only [ok,Set.ofPred_and,Set.ofPred_forall]
  exact (isClosed_eq (by unfold u;fun_prop) continuous_const).inter
   ((isClosed_iInter fun _=> isClosed_eq (by unfold B;fun_prop) continuous_const).inter
    ((isClosed_iInter fun _=> isClosed_iInter fun _=>
     isClosed_eq (by unfold B;fun_prop) (by unfold B;fun_prop)).inter
     (isClosed_iInter fun _=> isClosed_eq (by unfold B;fun_prop) continuous_const)))
 have kc:IsClosed C:=by
  apply ko.inter
  change IsClosed {Z:Row α | lower A X Z}
  simp only [lower,Set.ofPred_forall]
  exact isClosed_iInter fun f=> isClosed_iInter fun hf=>
   isClosed_iInter fun _=> isClosed_le hf continuous_const
 obtain ⟨Y,⟨hy,hl⟩,eq⟩:=
  fold_closed (fun t:T=> perm t.val.1 t.val.2) C kc
   (fun Z hz t=> ⟨ok_mid hz.1 _ _,fun f hf fd=>
    (fd Z hz.1 _ _ t.property).trans (hz.2 f hf fd)⟩)
   X ⟨h,fun f _ _=> le_refl (f X)⟩
 exact ⟨Y,hy,fun x y hxy=> funext fun i=> (eq ⟨(x,y),hxy⟩ i).symm,hl⟩
end Row
end
end PlaneBound
namespace PlaneBound
section
open Finset
namespace Row
variable {α Ω: Type*} [Fintype α] [DecidableEq α]
  (M: Bits α Ω) (a: ℝ)
def val (X:Row α) (w:Ω):=score (fun i=> M.b i w) a (u X) (B X)
lemma val_change (X:Row α) (x y:α) (w:Ω):
  val M a (mov x y X) w=val M a X (M.τ x y w):=by
 let s:=Equiv.swap x y
 have e (f v:α → ℝ):
   ∑ i,f (s i)*v i=∑ i,f i*v (s i):=by
  simpa only [s,Equiv.swap_apply_self] using Equiv.sum_comp s (fun i=> f i*v (s i))
 have q (f:α → α → ℝ) (v:α → ℝ):
   ∑ i,∑ j,f (s i) (s j)*v i*v j=∑ i,∑ j,f i j*v (s i)*v (s j):=by
  rw [← Equiv.sum_comp s (fun i=> ∑ j,f i j*v (s i)*v (s j))]
  apply sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp s (fun j=> f (s i) j*v (s (s i))*v (s j))]
  simp only [s,Equiv.swap_apply_self]
 simp only [val,score,M.move]
 rw [show u (mov x y X)=fun i=> u X (s i) from rfl,
  show B (mov x y X)=fun i j=> B X (s i) (s j) from rfl]
 rw [e (u X) (fun i=> M.b i w),q (B X) (fun i=> M.b i w)]
lemma val_mid (X:Row α)(x y:α)(w:Ω):
  val M a (mid x y X) w= (val M a X w+val M a X (M.τ x y w))/2:=by
 rw[← val_change]
 have eu (i):u (mid x y X) i= (u X i+u (mov x y X) i)/2:=rfl
 have eb (i j):B (mid x y X) i j= (B X i j+B (mov x y X) i j)/2:=rfl
 simp only[val,score,eu,eb,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib]
 ring
lemma val_diff (X:Row α) (hx:ok X) {x y:α} (h:x ≠ y) (w:Ω):
  val M a X w - val M a X (M.τ x y w)= (M.b x w-M.b y w) *
   M.line (6/5*(u X x-u X y)) (fun i=> 8*off (B X) x y i) w:=by
 have b:=swap_row h (u X) (B X) hx.2.1 hx.2.2.1
 rw [← val_change]
 refine Eq.trans ?_ (anti_score (fun i=> M.b i w) x y (u X x-u X y) (off (B X) x y))
 rw [← b.1,← b.2]
 change val M a X w - val M a (mov x y X) w=
  score (fun i=> M.b i w) 0 (fun i=> u X i-u (mov x y X) i)
   (fun i j=> B X i j-B (mov x y X) i j)
 simp only [val,score,sub_mul,sum_sub_distrib]
 ring
def bill (g:Ω→ℝ)(X:Row α):=M.E (fun w=> g w*val M a X w^2)
theorem bill_dec (A:Finset α) (g:Ω → ℝ)
    (hs:∀ x y, (x ∈ A ↔ y ∈ A) → ∀ w,g (M.τ x y w)=g w)
    (ht:∀ x y,x ≠ y → (x ∈ A ↔ y ∈ A) → ∀ b d,
      0 ≤ M.price (fun w=> g w * split M.b x y w) b d):
    dec A (bill M a g):=by
  intro X hx x y hxy
  by_cases he:x=y
  · subst y
    have hh:mid x x X=X:=by
      ext i
      have e:perm x x=Equiv.refl _:=by
        ext ⟨k,j⟩ <;> cases k <;> simp [perm]
      simp [mid,mov,e]
    rw [hh]
  let Z (w:Ω):=g w * val M a X w ^ 2
  let p:=6/5*(u X x-u X y)
  let d:=fun i=> 8*off (B X) x y i
  let W (w:Ω):=g w * split M.b x y w * (M.line p d w)^2
  have id: (fun w=> g w * val M a (mid x y X) w ^ 2)=
      (2:ℝ)⁻¹ • (Z + (fun w=> Z (M.τ x y w))) - (4:ℝ)⁻¹ • W:=by
    ext w
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,Z,W,p,d,hs x y hxy,
      split,val_mid]
    linear_combination - (g w / 4) * congrArg (fun z:ℝ=> z^2) (val_diff M a X hx he w)
  have hp:0 ≤ M.E W:=ht x y he hxy p d
  unfold bill
  rw [id,map_sub,map_smul,map_smul,map_add,M.fixed]
  simp only [smul_eq_mul]
  change _ ≤ M.E Z
  linarith only [hp]
end Row
end
end PlaneBound
namespace PlaneBound.Row
section
open Finset
variable {α Ω: Type*} [Fintype α] [DecidableEq α] [Fintype Ω]
  {A: Finset α} {X Y: Row α} (M: Bits α Ω) (a: ℝ)
def stable (A:Finset α)(g:Ω→ℝ):=
 ∀x y,(x∈A↔y∈A)→∀w,g (M.τ x y w)=g w
theorem lower.eq (l:lower A X Y)(f:Row α→ℝ)(h:Continuous f)
  (he:∀Z,ok Z→∀x y, (x∈A↔y∈A)→ f (mid x y Z)=f Z):f X=f Y:=by
 exact le_antisymm (neg_le_neg_iff.mp (l (fun Z=>-f Z) h.neg
  (fun Z hz x y ht=> (congrArg Neg.neg (he Z hz x y ht)).le)))
  (l f h (fun Z hz x y ht=> (he Z hz x y ht).le))
omit[Fintype Ω]in
theorem value_stable (hy:fixed A Y):stable M A (val M a Y):=
 fun x y hxy w=> by rw[←val_change,hy x y hxy]
theorem mean (l:lower A X Y)(g:Ω→ℝ)(hs:stable M A g):
    M.E (fun w=> g w*val M a X w)=M.E (fun w=> g w*val M a Y w):=by
  apply l.eq (fun Z=> M.E (fun w=> g w*val M a Z w))
  · apply M.E.continuous_of_finiteDimensional.comp
    unfold val score u B
    fun_prop
  intro Z _ x y hxy
  let p (w:Ω):=g w*val M a Z w
  have h: (fun w=> g w*val M a (mid x y Z) w)=
      (2:ℝ)⁻¹• (p+(fun w=> p (M.τ x y w))):=by
    ext w
    simp only[val_mid,p,hs x y hxy,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
    ring
  rw[h,map_smul,map_add,M.fixed,smul_eq_mul]
  change _=M.E p
  ring
theorem weighted (l:lower A X Y)(hy:fixed A Y)(g:Ω→ℝ)(hs:stable M A g)
  (ht:∀x y,x≠y→ (x∈A↔y∈A)→∀b d,
   0≤ M.price (fun w=> g w*split M.b x y w) b d):
  0≤ M.E (fun w=> g w* (val M a X w-val M a Y w)^2):=by
 let p (w:Ω):=g w*val M a Y w
 have h:=mean M a l p (fun x y hxy w=> by
  simp only[p,hs x y hxy,value_stable M a hy x y hxy])
 have c:Continuous (bill M a g):=by
  unfold bill val score u B
  apply M.E.continuous_of_finiteDimensional.comp
  fun_prop
 have hk:=l _ c (bill_dec M a A g hs ht)
 have id: (fun w=> g w* (val M a X w-val M a Y w)^2)=
   (fun w=> g w*val M a X w^2)-
   (2:ℝ)• (fun w=> p w*val M a X w)+
   (fun w=> p w*val M a Y w):=by
  ext w
  simp only[p,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
  ring
 have ep: (fun w=> p w*val M a Y w)= (fun w=> g w*val M a Y w^2):=by
  ext w;simp only[p,sq,mul_assoc]
 rw[id,map_add,map_sub,map_smul,smul_eq_mul,h,ep]
 unfold bill at hk
 linarith only[hk]
end
end PlaneBound.Row
namespace PlaneBound.Row
section
open Finset
variable {α: Type*} [Fintype α] [DecidableEq α]
  {A: Finset α} {x y: α} {X Y: Row α} {b c e f g: ℝ}
omit [Fintype α] in
lemma shift_sum (hxy:x∈A↔y∈A)(p:α→ℝ):
  ∑i∈A,p (Equiv.swap x y i)=∑i∈A,p i:=by
 apply sum_equiv (Equiv.swap x y) _ (fun _ _=> rfl)
 intro i
 by_cases h:i=x
 · simpa only[h,Equiv.swap_apply_left] using hxy
 by_cases k:i=y
 · simpa only[k,Equiv.swap_apply_right] using hxy.symm
 rw[Equiv.swap_apply_of_ne_of_ne h k]
lemma lower.class_sum (l:lower A X Y):
  ∑i∈A,u X i=∑i∈A,u Y i:=by
 apply l.eq (fun Z=>∑i∈A,u Z i)
 ·unfold u;fun_prop
 intro Z _ i j h
 change(∑k∈A,(u Z k+u Z (Equiv.swap i j k))/2)=_
 rw[←sum_div,sum_add_distrib,shift_sum h]
 ring
def aux (A:Finset α) (b c e f g:ℝ) (Z:Row α):=
 cost A b c e f g (u Z) (B Z)
lemma aux_eq (hxy:x∈A↔y∈A):
  aux A b c e f g (mov x y X)=aux A b c e f g X:=by
 let s:=Equiv.swap x y
 have h0 (i):u (mov x y X) i=u X (s i):=rfl
 have h1 (i): (∑j,B (mov x y X) i j^2)=∑j,B X (s i) j^2:=
  Equiv.sum_comp s (fun j=> B X (s i) j^2)
 have h2 (i): (∑j,B (mov x y X) i j*u (mov x y X) j)=
   ∑j,B X (s i) j*u X j:=
  Equiv.sum_comp s (fun j=> B X (s i) j*u X j)
 unfold aux cost
 simp only[h1,h2]
 simp only[h0]
 rw[Equiv.sum_comp s (fun i=> u X i^2),
  Equiv.sum_comp s (fun i=> ∑j,B X i j^2),
  shift_sum hxy (fun i=> u X i^2),
  shift_sum hxy (fun i=> ∑j,B X i j*u X j),
  shift_sum hxy (fun i=> ∑j,B X i j^2)]
lemma aux_mid:
  4*aux A b c e f g (mid x y X)+aux A b c e f g (X-mov x y X)=
  2* (aux A b c e f g X+aux A b c e f g (mov x y X)):=by
 have h (p q r s:ℝ): ((p+q)/2)*((r+s)/2)=
   (p*r+q*s)/2- (p-q)*(r-s)/4:=by ring
 have m (i):u (mid x y X) i= (u X i+u (mov x y X) i)/2:=rfl
 have k (i j):B (mid x y X) i j= (B X i j+B (mov x y X) i j)/2:=rfl
 have d (i):u (X-mov x y X) i=u X i-u (mov x y X) i:=rfl
 have l (i j):B (X-mov x y X) i j=B X i j-B (mov x y X) i j:=rfl
 simp only[aux,cost,m,k,d,l,sq,h,sum_sub_distrib,sum_add_distrib,←sum_div]
 ring
def two(A:Finset α)(b c e f g:ℝ):=
 ∀x y:α,x≠y→(x∈A↔y∈A)→
  let z:=if x∈A then(1:ℝ)else 0
  ((tail A x y).card=1∨0≤2*c+g*(z+1))∧0≤2*c+g*z∧
  ∀t X:ℝ,0≤(b+z*e)*t^2+f*t*X+
   ((2*c+g*(z+1))/(tail A x y).card+(2*c+g*z)/(tail Aᶜ x y).card)*X^2
theorem lower.cost (l:lower A X Y) (h:two A b c e f g):
    aux A b c e f g Y ≤ aux A b c e f g X:=by
  apply l (aux A b c e f g) (by unfold aux PlaneBound.cost u B;fun_prop)
  intro Z hz x y hxy
  have e0:=aux_mid (X:=Z) (x:=x) (y:=y) (A:=A) (b:=b) (c:=c) (e:=e) (f:=f) (g:=g)
  rw [aux_eq hxy] at e0
  suffices 0 ≤ aux A b c e f g (Z-mov x y Z) by linarith
  by_cases r:x=y
  · subst y
    have e:perm x x=Equiv.refl _:=by ext ⟨k,j⟩ <;> cases k <;> simp [perm]
    have em:mov x x Z=Z:=by ext i;simp [mov,e]
    simp [em,aux,PlaneBound.cost,u,B]
  have p:=h x y r hxy
  have m:=swap_row r (u Z) (B Z) hz.2.1 hz.2.2.1
  change 0 ≤ PlaneBound.cost A b c e f g (fun i=> u Z i - u Z (Equiv.swap x y i))
    (fun i j=> B Z i j - B Z (Equiv.swap x y i) (Equiv.swap x y j))
  rw [m.1,m.2]
  exact gap_test A b c e f g _ _ _ r (by simp [off]) (by simp [off])
    (off_sum r _ hz.2.1 hz.2.2.1 hz.2.2.2)
    (by simp only [← hxy,two_mul]) p.1 p.2.1 p.2.2
end
end PlaneBound.Row
namespace PlaneBound.Bits
section
open Finset
variable {α Ω: Type*} [Fintype α] [DecidableEq α] (M: Bits α Ω)
  {A: Finset α} {x y: α} {g: Ω → ℝ}
def factor (A:Finset α)(w:Ω):=dev A.card (total A M.b w)
def second (A:Finset α) (w:Ω):=dev (A.card-2) (total A M.b w-1)
structure Tests (A:Finset α)(g:Ω→ℝ):Prop where
 first:∀a b:ℝ,0≤ M.E (fun w=> g w*(a+b*total A M.b w)^2*M.factor A w)
 both:4≤ A.card→0≤ M.E (fun w=> g w*M.second A w*M.factor A w)
 cross:0≤ M.E (fun w=> g w*M.factor Aᶜ w*M.factor A w)
omit[Fintype α]in
theorem total_same (hxy:x∈A↔y∈A)(w:Ω):
  total A M.b (M.τ x y w)=total A M.b w:=by
 simp only[total,M.move]
 exact Row.shift_sum hxy (fun i=> M.b i w)
omit[Fintype α]in
theorem label(A:Finset α)(d:α→ℝ)
  (h:∀i∈A,∀j∈A,i≠j→ d i=d j):
  ∃c,∀i∈A,d i=c:=by
 rcases A.eq_empty_or_nonempty with rfl|⟨i,hi⟩
 ·exact⟨0,by simp⟩
 refine⟨d i,fun j hj=> ?_⟩
 by_cases he:j=i
 ·exact congrArg d he
 exact h j hj i hi he
theorem affine_case (hk:∃ k,∀ w,total univ M.b w=k)
    (hx:x ∈ A) (hy:y ∈ A) (hd:x ≠ y)
    (hs:M.Sym A g) (ht:M.Tests A g) (a:ℝ) (d:α → ℝ)
    (hp:d x=d y) (ha:∀ i ∈ tail A x y,∀ j ∈ tail A x y,i ≠ j → d i=d j)
    (hl:∀ i ∈ Aᶜ,∀ j ∈ Aᶜ,i ≠ j → d i=d j):
    0 ≤ M.price (fun w=> g w * split M.b x y w) a d:=by
  obtain ⟨u,hu⟩:=label _ _ ha
  obtain ⟨v,hv⟩:=label _ _ hl
  obtain ⟨k,hk⟩:=hk
  let P (w:Ω):= (a + (d x-u) + v*k) + (u-v)*total A M.b w
  have sum (w:Ω):
      M.line a d w=a + (d x-u)*(M.b x w+M.b y w) + v*k + (u-v)*total A M.b w:=by
    have e (i):d i * M.b i w=v*M.b i w +
        (if i ∈ A then (u-v)*M.b i w else 0) +
        (if i=x then (d x-u)*M.b x w else 0) +
        (if i=y then (d x-u)*M.b y w else 0):=by
      by_cases h:i=x
      · subst i;simp [hx,hd];ring
      by_cases h':i=y
      · subst i;simp [hy,hd.symm,←hp];ring
      by_cases hi:i ∈ A
      · simp [h,h',hi,hu i (by simp [tail,h,h',hi])]
        ring
      simp [h,h',hi,hv i (mem_compl.mpr hi)]
    have t:univ.filter (fun i=> i ∈ A)=A:=by ext;simp
    unfold line
    simp_rw [e]
    simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,
      ← sum_filter,t,← mul_sum]
    unfold total at hk ⊢
    rw [hk]
    ring
  have pr:M.price (fun w=> g w * split M.b x y w) a d=
      M.E (fun w=> g w * P w^2 * split M.b x y w):=by
    apply congrArg M.E
    ext w
    simp only [sum,split,P]
    rcases M.bit x w with e|e <;> rcases M.bit y w with f|f <;>
      simp only [e,f] <;> ring
  rw [pr]
  exact M.single (A:=A) (g:=fun w=> g w * P w^2)
    (fun i hi j hj w=> by simp only [P,hs i hi j hj,M.total_same (iff_of_true hi hj)])
    (ht.first (a+(d x-u)+v*k) (u-v)) hx hy hd
theorem test_line [Fintype Ω] (hk:∃ k,∀ w,total univ M.b w=k)
    (hx:x ∈ A) (hy:y ∈ A) (hd:x ≠ y)
    (hs:M.Sym A g) (hl:M.Sym Aᶜ g) (ht:M.Tests A g)
    (a:ℝ) (d:α → ℝ):0 ≤ M.price (fun w=> g w * split M.b x y w) a d:=by
  let S:=tail A x y
  let T:= {p:α × α // (p.1=x ∧ p.2=y) ∨
    (p.1∈S ∧ p.2∈S ∧ p.1 ≠ p.2) ∨ (p.1∈Aᶜ ∧ p.2∈Aᶜ ∧ p.1 ≠ p.2)}
  have hx':x ∉ S:=by simp [S,tail]
  have hy':y ∉ S:=by simp [S,tail]
  have sub:S ⊆ A:=fun i h=> (mem_erase.mp (mem_erase.mp h).2).2
  have ss:M.Sym S g:=fun _ i _ j=> hs _ (sub i) _ (sub j)
  refine M.line_positive (x:=fun p:T=> p.val.1) (y:=fun p=> p.val.2)
      (g:=fun w=> g w * split M.b x y w) a ?_ ?_ ?_ d
  · rintro ⟨⟨i,j⟩,h⟩ w
    change g (M.τ i j w) * split M.b x y (M.τ i j w)=_
    change (i=x ∧ j=y) ∨ _ at h
    rcases h with ⟨rfl,rfl⟩|h
    · simp only [split,M.move,Equiv.swap_apply_left,Equiv.swap_apply_right,hs _ hx _ hy,
        sub_sq_comm (M.b j w) (M.b i w)]
    have stab:g (M.τ i j w)=g w ∧ x≠i ∧ x≠j ∧ y≠i ∧ y≠j:=by
      rcases h with ⟨hi,hj,_⟩|⟨hi,hj,_⟩
      · exact ⟨ss _ hi _ hj w,(ne_of_mem_of_not_mem hi hx').symm,
          (ne_of_mem_of_not_mem hj hx').symm,(ne_of_mem_of_not_mem hi hy').symm,
          (ne_of_mem_of_not_mem hj hy').symm⟩
      · exact ⟨hl _ hi _ hj w,(ne_of_mem_of_not_mem hi (notMem_compl.mpr hx)).symm,
          (ne_of_mem_of_not_mem hj (notMem_compl.mpr hx)).symm,
          (ne_of_mem_of_not_mem hi (notMem_compl.mpr hy)).symm,
          (ne_of_mem_of_not_mem hj (notMem_compl.mpr hy)).symm⟩
    obtain ⟨he,h₁,h₂,h₃,h₄⟩:=stab
    simp only [he,split,M.move,Equiv.swap_apply_of_ne_of_ne h₁ h₂,
      Equiv.swap_apply_of_ne_of_ne h₃ h₄]
  · rintro ⟨⟨i,j⟩,h⟩
    change 0 ≤ M.E (fun w=> g w * split M.b x y w * split M.b i j w)
    change (i=x ∧ j=y) ∨ _ at h
    rcases h with ⟨rfl,rfl⟩|⟨hi,hj,hne⟩|⟨hi,hj,hne⟩
    · have h0:=M.single hs (by simpa [factor] using ht.first 1 0) hx hy hd
      refine h0.trans_eq (congrArg M.E ?_)
      ext w
      rcases M.bit i w with r|r <;> rcases M.bit j w with s|s <;> norm_num [split,r,s]
    · have hc:4 ≤ A.card:=by
        have h₁:=card_erase_add_one hx
        have h₂:=card_erase_add_one (show y ∈ A.erase x from mem_erase.mpr ⟨hd.symm,hy⟩)
        have h₃:=one_lt_card.mpr (show ∃ i ∈ S,∃ j ∈ S,i ≠ j from ⟨i,hi,j,hj,hne⟩)
        unfold S tail at h₃
        omega
      exact M.twice hs ss hx hy hd hi hj hne hx' hy' (M.second A)
        (fun _ hk _ hh w=> by simp only [second,M.total_same (iff_of_true hk hh)])
        (M.adjusted hx hy hd) (ht.both hc)
    · exact M.twice hs hl hx hy hd hi hj hne (notMem_compl.mpr hx) (notMem_compl.mpr hy)
        (M.factor Aᶜ)
        (fun _ hk _ hh w=> by simp only [factor,
          M.total_same (iff_of_false (notMem_compl.mpr hk) (notMem_compl.mpr hh))])
        (fun _=> rfl) ht.cross
  · intro d h
    exact M.affine_case hk hx hy hd hs ht a d (h ⟨(x,y),Or.inl ⟨rfl,rfl⟩⟩)
      (fun i u j v w=> h ⟨(i,j),Or.inr (Or.inl ⟨u,v,w⟩)⟩)
      (fun i u j v w=> h ⟨(i,j),Or.inr (Or.inr ⟨u,v,w⟩)⟩)
end
end PlaneBound.Bits
namespace PlaneBound.Row
section
open Finset
variable {α Ω: Type*} [Fintype α] [DecidableEq α] [Fintype Ω]
  (M: Bits α Ω) (a: ℝ) {X Y: Row α} {A: Finset α}
theorem residual (l:lower A X Y) (hy:fixed A Y)
  (hk:∃ k,∀ w,total univ M.b w=k)
  (g:Ω → ℝ) (hs:stable M A g)
  (ht:M.Tests A g) (hr:M.Tests Aᶜ g):
  0 ≤ M.E (fun w=> g w * (val M a X w - val M a Y w)^2):=by
 have l0:M.Sym A g:=fun _ u _ v=> hs _ _ (iff_of_true u v)
 have r0:M.Sym Aᶜ g:=fun _ u _ v=>
  hs _ _ (iff_of_false (mem_compl.mp u) (mem_compl.mp v))
 apply weighted M a l hy g hs
 intro i j hij p b d
 by_cases h:i ∈ A
 · exact M.test_line hk h (p.mp h) hij l0 r0 ht b d
 exact M.test_line hk (mem_compl.mpr h) (mem_compl.mpr (mt p.mpr h)) hij r0
  (by simpa only [compl_compl] using l0) hr b d
def energy (X:Row α):=M.E (fun w=> val M a X w^2)
lemma residual_energy (l:lower A X Y)(hy:fixed A Y):
  M.E (fun w=>(val M a X w-val M a Y w)^2)=energy M a X-energy M a Y:=by
 let F:=val M a X
 let H:=val M a Y
 have u:M.E (fun w=> H w*F w)=M.E (fun w=> H w*H w):=
  mean M a l H (value_stable M a hy)
 have exp:(fun w=>(F w-H w)^2)=(fun w=> F w^2)-
   (2:ℝ)•(fun w=> H w*F w)+(fun w=> H w*H w):=by
  ext w
  simp only[Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul];ring
 change M.E (fun w=>(F w-H w)^2)=M.E (fun w=> F w^2)-M.E (fun w=> H w^2)
 rw[exp,map_add,map_sub,map_smul,smul_eq_mul,u]
 simp only[sq]
 ring
def charge(A:Finset α)(a₀ b c d e f g K:ℝ)(X:Row α):=
 a₀+d*(∑i∈A,u X i)+aux A b c e f g X+K*energy M a X
def weight(t K L j:ℝ)(Y:Row α)(w:Ω):=
 j+(intercept t-1)*K*energy M a Y-slope t*K/L*val M a Y w^2
theorem paid (l:lower A X Y) (hy:fixed A Y)
  (hk:∃ k,∀ w,total univ M.b w=k)
  (pos:∀ Z:Ω → ℝ,0 ≤ M.E (fun w=> Z w^2))
  {C L t K a₀ b c d e f g:ℝ}
  (hl:0 < L) (hc:L ≤ C) (ht:0 < t) (ht1:t < 1)
  (hE:energy M a X=1) (hH:energy M a Y < 1)
  (h4:M.E (fun w=> val M a X w ^ 4)=C)
  (h3:M.E (fun w=> val M a X w ^ 3 * val M a Y w)=C * energy M a Y)
  (hv:M.E (fun w=> val M a Y w ^ 4) ≤ C * energy M a Y ^ 2)
  (hK:0 ≤ K) (h2:two A b c e f g)
  (hL:M.Tests A (weight M a t K L (charge M a A a₀ b c d e f g K Y) Y))
  (hR:M.Tests Aᶜ (weight M a t K L (charge M a A a₀ b c d e f g K Y) Y)):
  0 ≤ charge M a A a₀ b c d e f g K X:=by
 let J:=charge M a A a₀ b c d e f g K
 let H:=val M a Y
 let F:=val M a X
 have s:=value_stable M a hy
 have hh:M.E (fun w=> F w * H w ^ 3)=M.E (fun w=> H w ^ 4):=by
  have hm:=mean M a l (fun w=> H w ^ 3)
   (fun i j h w=> congrArg (fun r:ℝ=> r^3) (s i j h w))
  simpa only [F,H,pow_succ _ 3,mul_comm] using hm
 have w:stable M A (weight M a t K L (J Y) Y):=
  fun i j h v=> by simp only [weight,s i j h v]
 have q:=residual M a l hy hk _ w hL hR
 have exp: (fun w=> weight M a t K L (J Y) Y w * (F w-H w)^2)=
   (J Y+(intercept t-1)*K*energy M a Y) • (fun w=> (F w-H w)^2)
   - (slope t*K/L) • (fun w=> (H w*(F w-H w))^2):=by
  ext w;simp only [weight,H,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring
 have hr:M.E (fun w=> (F w-H w)^2)=1 - energy M a Y:=by
  rw [← hE];exact residual_energy M a l hy
 change 0 ≤ M.E (fun w=> weight M a t K L (J Y) Y w * (F w-H w)^2) at q
 rw [exp,map_sub,map_smul,map_smul,hr,smul_eq_mul,smul_eq_mul] at q
 have h:K*(1-energy M a Y) ≤ J X-J Y:=by
  unfold J charge
  rw [l.class_sum,hE]
  linarith only [l.cost h2]
 exact (projection M.E pos (F:=F) (H:=H) hl hc h4 h3 hh hv
  (pos H) hH ht ht1 hK h (sub_nonneg.mp q)).trans_eq (show J Y + (J X-J Y)=J X by ring)
end
end PlaneBound.Row
/- The bits are the actual k-subsets in Brendan McKay's MO 506044.
   This uses the same conditioned moment normalization as the team's
   earlier SliceGap/MarkTrace proofs. For the transposition on the slice
   see also the swap argument by @koganei in #275321, which inspired
   this use of an exchange of one marked and one unmarked vertex.
   Source: https://github.com/lefttosolve2/open-math-agents/pull/275321 -/
namespace PlaneBound
section
open Finset Part06 Part06.MarkTrace Part06.SliceGap
variable {n k: ℕ}
abbrev Sample (n k:ℕ):=↥(samples (Fin n) k)
def flip (x y:Fin n)(k:ℕ):Equiv.Perm (Sample n k):=
 let f (W:Sample n k):Sample n k:=
  ⟨W.val.map (Equiv.swap x y).toEmbedding,mem_powersetCard.mpr
   ⟨subset_univ _,by rw[card_map,(mem_powersetCard.mp W.property).2]⟩⟩
 have hf:Function.Involutive f:=by
  intro W
  apply Subtype.ext
  change(W.val.map (Equiv.swap x y).toEmbedding).map (Equiv.swap x y).toEmbedding=W.val
  ext i
  rw[mem_map_equiv,mem_map_equiv,Equiv.symm_swap,Equiv.swap_apply_self]
 ⟨f,f,hf,hf⟩
def slice (n k:ℕ):Bits (Fin n) (Sample n k) where
 E:= {
  toFun:=fun g=> (∑ W,g W) / (n.choose k:ℝ)
  map_add':=by intros;simp only [Pi.add_apply,sum_add_distrib,add_div]
  map_smul':=by intros;simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_sum,mul_div_assoc]}
 b i W:=if i ∈ W.val then 1 else 0
 τ i j W:=flip i j k W
 bit i W:=by split <;> simp
 move:=by
  intro i j l W
  change (if l ∈ W.val.map (Equiv.swap i j).toEmbedding then (1:ℝ) else 0)=_
  simp only [mem_map_equiv,Equiv.symm_swap]
 fixed:=by
  intro i j f
  change (∑ W,f (flip i j k W)) / (n.choose k:ℝ)= (∑ W,f W) / _
  rw [Equiv.sum_comp]
theorem slice_avg (g:Finset (Fin n)→ℝ):
  (slice n k).E (fun W=> g W.val)=avg (Fin n) k g:=by
 change(∑W:Sample n k,g W.val)/ (n.choose k:ℝ)=
  (∑W∈samples (Fin n) k,g W)/ ((samples (Fin n) k).card:ℝ)
 have h: (samples (Fin n) k).card=n.choose k:=by
  simp[samples,card_powersetCard]
 rw[h]
 congr 1
 exact Finset.sum_attach _ _
theorem slice_fixed (A:Finset (Fin n))(W:Sample n k):
  total A (slice n k).b W=((W.val∩A).card:ℝ):=by
 simp only[total,slice,←sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,
  mul_one,inter_comm]
theorem slice_size:∃z,∀W,total univ (slice n k).b W=z:=by
 refine⟨k,fun W=> ?_⟩
 rw[slice_fixed,inter_univ,(mem_powersetCard.mp W.property).2]
theorem slice_pos (g:Sample n k → ℝ):0 ≤ (slice n k).E (fun W=> g W ^ 2):=
 div_nonneg (sum_nonneg fun _ _=> sq_nonneg _) (by positivity)
open SliceMoments
def coords (F:MarkTrace.Field (Fin n)):Row (Fin n)
|(none,i)=> F.u i
|(some i,j)=> F.B i j
theorem coords_ok (F:MarkTrace.Field (Fin n)):Row.ok (coords F):=
 ⟨F.zero,F.hollow.diag,F.hollow.symm,F.center⟩
theorem eval_slice (p:Row (Fin n))(a:ℝ)(W:Sample n k):
  Row.val (slice n k) a p W=SliceMoments.score 0 a ((3/5:ℝ)•p.u) p.B W.val:=by
 have h (i): (∑j,p.B i j* (if i∈W.val then(1:ℝ) else 0)*
    (if j∈W.val then 1 else 0))=if i∈W.val then ∑j∈W.val,p.B i j else 0:=by
  by_cases hi:i∈W.val<;> simp[hi,mul_ite]
 simp only[Row.val,PlaneBound.score,slice,h]
 simp only[SliceMoments.score,Pi.add_apply,Pi.smul_apply,
  Pi.one_apply,smul_eq_mul,L_zero,Q_zero,mul_ite,mul_one,mul_zero,
  ← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum]
 ring
theorem slice_energy (hk:4≤ k)(hn:8≤ n)(p:Row (Fin n))(h:Row.ok p)
  (a:ℝ):
  Row.energy (slice n k) a p=P n k 0*a^2+
    P n k 1*(3/5)^2*(∑i,p.u i^2)+2*P n k 2*(∑i,∑j,p.B i j^2):=by
 have h₁:∑i, ((3/5:ℝ)•p.u) i=0:=by
  simp only[Pi.smul_apply,smul_eq_mul,← mul_sum,h.1,mul_zero]
 have e:= (raw_moments (ι:=Fin n) 0 a hk (by simpa using hn)
  h₁ (show Hollow p.B from⟨h.2.1,h.2.2.1⟩) h.2.2.2).1
 unfold Row.energy
 simp_rw [eval_slice]
 rw[slice_avg (fun W=> SliceMoments.score 0 a ((3/5:ℝ)•p.u) p.B W^2)]
 simp only[avg,samples,LinearMap.coe_mk,AddHom.coe_mk,e,
  card_powersetCard,card_univ,Fintype.card_fin]
 simp only[moment2,P,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum,div_eq_mul_inv]
 ring
end
end PlaneBound
namespace PlaneBound
section
open Finset Part06 Part06.SliceGap Part06.MarkTrace
variable {n k: ℕ}
lemma real_score (hk:2≤ k){X:Row (Fin n)}(hx:X.ok)(a:ℝ):
  ∃w:Weight n,∀W:Sample n k,
   Row.val (slice n k) a X W=SliceGap.score w W.val:=by
 obtain⟨w,h⟩:=SliceMoments.lower_score a ((3/5:ℝ)•X.u)
  (show SliceMoments.Hollow X.B from⟨hx.2.1,hx.2.2.1⟩) hk
 exact⟨w,fun W=> (eval_slice X a W).trans
  (h W.val (mem_powersetCard.mp W.property).2).symm⟩
lemma tilt (hk:2≤ k){C:ℝ}(hc:Guarantee n k C)
  {X Y:Row (Fin n)}(hx:X.ok)(hy:Y.ok)(a t:ℝ):
  let M:=slice n k
  let Z:=fun W=> Row.val M a X W+t*Row.val M a Y W
  M.E (fun W=> Z W^4)≤ C*M.E (fun W=> Z W^2)^2:=by
 obtain⟨w,hw⟩:=real_score hk hx a
 obtain⟨v,hv⟩:=real_score hk hy a
 have h (W:Sample n k):
   Row.val (slice n k) a X W+t*Row.val (slice n k) a Y W=
    SliceGap.score (w+t•v) W.val:=by
  rw[hw,hv]
  simp only[SliceGap.score,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,mul_sum]
 dsimp only
 simp_rw [h]
 rw[slice_avg (fun W=> SliceGap.score (w+t•v) W^4),
   slice_avg (fun W=> SliceGap.score (w+t•v) W^2)]
 exact hc _
lemma slope_pow (F H:Sample n k → ℝ) (p:ℕ):
  HasDerivAt (fun t:ℝ=> (slice n k).E (fun W=> (F W+t*H W)^(p+1)))
   (((p:ℝ)+1)*(slice n k).E (fun W=> F W^p*H W)) 0:=by
 have r (W):HasDerivAt (fun t:ℝ=> (F W+t*H W)^(p+1))
   (((p:ℝ)+1)*(F W^p*H W)) 0:=by
  have r0:= (((hasDerivAt_id' (0:ℝ)).mul_const (H W)).const_add (F W)).pow (p+1)
  simp [mul_assoc] at r0
  exact r0
 have h:= (HasDerivAt.fun_sum (u:=univ) (fun W _=> r W)).div_const (n.choose k:ℝ)
 simp only [← mul_sum,mul_div_assoc] at h
 exact h
lemma diff_zero {F H:Sample n k→ℝ}{C:ℝ}
  (hE:(slice n k).E (fun W=> F W^2)=1)
  (h4:(slice n k).E (fun W=> F W^4)=C)
  (line:∀t:ℝ,(slice n k).E (fun W=>(F W+t*H W)^4)≤
   C*(slice n k).E (fun W=>(F W+t*H W)^2)^2):
  (slice n k).E (fun W=> F W^3*H W)=C*(slice n k).E (fun W=> F W*H W):=by
 let f (t:ℝ):=(slice n k).E (fun W=>(F W+t*H W)^4)-
  C*(slice n k).E (fun W=>(F W+t*H W)^2)^2
 have mx:IsLocalMax f 0:=by
  have h:f 0=0:=by simp[f,hE,h4]
  exact Filter.Eventually.of_forall fun t=> by rw[h];exact sub_nonpos.mpr (line t)
 have v:=mx.hasDerivAt_eq_zero
  ((slope_pow F H 3).sub (((slope_pow F H 1).pow 2).const_mul C))
 norm_num[hE]at v
 linear_combination v/4
def winner (A:Finset (Fin n))(k:ℕ)(a C:ℝ):=
 ∃Y:Row (Fin n),Y.ok∧ Row.fixed A Y∧ Row.energy (slice n k) a Y=1∧
  (slice n k).E (fun W=> Row.val (slice n k) a Y W^4)=C
theorem earn (hk:2 ≤ k) (hkn:k ≤ n) {C:ℝ} (best:Guarantee n k C)
    (A:Finset (Fin n)) {X:Row (Fin n)} (hx:X.ok) (a:ℝ)
    (hE:Row.energy (slice n k) a X=1)
    (h4: (slice n k).E (fun W=> Row.val (slice n k) a X W ^ 4)=C)
    {L t K a₀ b c d e f g:ℝ} (hl:0 < L) (hc:L ≤ C)
    (ht:0 < t) (ht1:t < 1) (hK:0 ≤ K) (h2:Row.two A b c e f g)
    (test:∀ Y:Row (Fin n),Y.ok → Row.fixed A Y →
      let M:=slice n k
      let z:=Row.weight M a t K L (Row.charge M a A a₀ b c d e f g K Y) Y
      M.Tests A z ∧ M.Tests Aᶜ z):
    winner A k a C ∨ 0 ≤ Row.charge (slice n k) a A a₀ b c d e f g K X:=by
  obtain ⟨Y,hy,hf,l⟩:=Row.dominate A hx
  let M:=slice n k
  let F:=Row.val M a X
  let H:=Row.val M a Y
  by_cases h:Row.energy M a Y < 1
  · right
    obtain ⟨ll,rr⟩:=test Y hy hf
    refine Row.paid M a l hf slice_size slice_pos hl hc ht ht1 hE h h4 ?_ ?_ hK h2 ll rr
    · have u:M.E (fun W=> F W * H W)=Row.energy M a Y:=by
        simpa only [F,H,Row.energy,mul_comm,sq] using
          Row.mean M a l H (Row.value_stable M a hf)
      rw [← u]
      exact diff_zero (F:=F) (H:=H) hE h4 (tilt hk best hx hy a)
    · simpa only [zero_mul,add_zero,Row.energy,M] using tilt hk best hy hy a 0
  left
  have u:=Row.residual_energy M a l hf
  rw [hE] at u
  have eq:M.E (fun W=> (F W-H W)^2)=0:=
    le_antisymm (u.le.trans (sub_nonpos.mpr (le_of_not_gt h))) (slice_pos (fun W=> F W-H W))
  have heq:F=H:=by
    have h0:= (Nat.choose_pos hkn).ne'
    change (∑ W, (F W-H W)^2) / (n.choose k:ℝ)=0 at eq
    have w: (∑ W, (F W-H W)^2)=0:=
      (div_eq_zero_iff.mp eq).resolve_right (by exact_mod_cast h0)
    exact funext fun W=> sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun _ _=> sq_nonneg _)).mp w W (mem_univ W)))
  refine ⟨Y,hy,hf,?_,?_⟩
  · change M.E (fun W=> H W^2)=1
    rw [← heq];exact hE
  change M.E (fun W=> H W^4)=C
  rw [← heq];exact h4
end
end PlaneBound
namespace PlaneBound.Row
section
open Finset
variable {α: Type*} [Fintype α] [DecidableEq α] {A: Finset α} {X: Row α}
def mass(A:Finset α)(X:Row α):=∑i∈A,∑j∈A,B X i j
lemma fixed.other (h:fixed A X):fixed Aᶜ X:=by
 intro i j e
 exact h i j (by simpa using not_congr e)
lemma complement_totals (h:ok X)(A:Finset α):
  (∑i∈Aᶜ,u X i)=-(∑i∈A,u X i)∧ mass Aᶜ X=mass A X:=by
 have z (i):(∑j∈Aᶜ,B X i j)=-(∑j∈A,B X i j):=
  eq_neg_of_add_eq_zero_left (by rw[add_comm,sum_add_sum_compl,h.2.2.2])
 refine⟨eq_neg_of_add_eq_zero_left (by rw[add_comm,sum_add_sum_compl,h.1]),?_⟩
 unfold mass
 simp_rw[z]
 rw[sum_neg_distrib,sum_comm]
 have q (j):(∑i∈Aᶜ,B X i j)=-(∑i∈A,B X j i):=by
  simp_rw[h.2.2.1 _ j]
  exact z j
 simp_rw[q]
 rw[sum_neg_distrib,neg_neg]
omit[Fintype α][DecidableEq α]in
lemma flat {S:Finset α}{i:α}(hi:i∈S)(f:α→ℝ)
  (h:∀j∈S,f j=f i):
  f i=(∑j∈S,f j)/S.card:=by
 have h0:(S.card:ℝ)≠0:=by exact_mod_cast(card_pos.mpr ⟨i,hi⟩).ne'
 rw[eq_div_iff h0,sum_congr rfl h,sum_const,nsmul_eq_mul,mul_comm]
structure Block(A:Finset α)(X:Row α)(p q:ℝ):Prop where
 U:∀i∈A,u X i=p/A.card
 D:∀i∈A,∀j∈A,i≠j→ B X i j=q/A.card/(A.card-1:ℝ)
 E:∀i∈A,∀j∈Aᶜ,B X i j=-(q/A.card)/(Aᶜ.card:ℝ)
theorem block (ho:ok X) (h:fixed A X):
    Block A X (∑ i ∈ A,u X i) (mass A X):=by
  have shift (i j) (e:i ∈ A ↔ j ∈ A) (l r):
      B X (Equiv.swap i j l) (Equiv.swap i j r)=B X l r:=
    congrFun (h i j e) (some l,r)
  have z (i) (hi:i ∈ A):
      (∑ j ∈ A,B X i j)=mass A X / A.card:=by
    apply flat hi (fun i=> ∑ j ∈ A,B X i j)
    intro j hj
    have e:=iff_of_true hi hj
    rw [←shift_sum e (B X j)]
    exact sum_congr rfl fun l _=> by simpa using shift i j e i l
  have equal (i j l) (hij:i ≠ j) (hil:i ≠ l) (e:j ∈ A ↔ l ∈ A):
      B X i l=B X i j:=by
    simpa only [Equiv.swap_apply_of_ne_of_ne hij hil,Equiv.swap_apply_left] using shift j l e i j
  constructor
  · intro i hi
    apply flat hi (u X)
    intro j hj
    simpa using (show u X (Equiv.swap i j i)=u X i from congrFun (h i j (iff_of_true hi hj)) (none,i))
  · intro i hi j hj hd
    have q:=flat (mem_erase.mpr ⟨hd.symm,hj⟩:j ∈ A.erase i) (B X i)
      (fun l hl=> equal i j l hd (mem_erase.mp hl).1.symm (iff_of_true hj (mem_erase.mp hl).2))
    rwa [sum_erase _ (ho.2.1 i),z _ hi,card_erase_of_mem hi,
      Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),Nat.cast_one] at q
  · intro i hi j hj
    have s: (∑ l ∈ Aᶜ,B X i l)=-(∑ l ∈ A,B X i l):=
      eq_neg_of_add_eq_zero_left (by rw [add_comm,sum_add_sum_compl,ho.2.2.2])
    rw [←z _ hi,←s]
    exact flat hj (B X i) (fun l hl=> equal i j l
      (ne_of_mem_of_not_mem hi (mem_compl.mp hj)) (ne_of_mem_of_not_mem hi (mem_compl.mp hl))
      (iff_of_false (mem_compl.mp hj) (mem_compl.mp hl)))
variable {p q: ℝ}
def dint(r q:ℝ):=q/r/(r-1)
def eout(r l q:ℝ):=-(q/r)/l
def rnorm(r l q:ℝ):=(dint r q-eout r l q)*q
def rcoef(r l p q:ℝ):=(p/r+p/l)*q
def rscore(r l q s t:ℝ):=dint r q*s*(s-1)+eout r l q*s*t
theorem Block.row (h:Block A X p q) (ho:ok X) (v:α → ℝ) {i:α} (hi:i ∈ A):
  ∑ j,B X i j * v j=dint A.card q * ((∑ j ∈ A,v j)-v i) +
   eout A.card Aᶜ.card q * ∑ j ∈ Aᶜ,v j:=by
 rw [← sum_add_sum_compl A,← sum_erase A (f:=fun j=> B X i j * v j) (a:=i) (show B X i i * v i=0 by rw [ho.2.1,zero_mul])]
 have hd (j) (hj:j ∈ A.erase i):B X i j * v j=dint A.card q * v j:=
  congrArg (· * v j) (h.D i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
 have he (j) (hj:j ∈ Aᶜ):B X i j * v j=eout A.card Aᶜ.card q * v j:=
  congrArg (· * v j) (h.E i hi j hj)
 rw [sum_congr rfl hd,sum_congr rfl he,←mul_sum,←mul_sum,sum_erase_eq_sub hi]
theorem Block.power (h:Block A X p q)(ho:ok X)(hv:q=mass A X):
  (∑i∈A,∑j,B X i j^2)=rnorm A.card Aᶜ.card q:=by
 have eq (i)(hi:i∈A): (∑j,B X i j^2)=
   (dint A.card q-eout A.card Aᶜ.card q)*∑j∈A,B X i j:=by
  have hc: (∑j∈Aᶜ,B X i j)=-(∑j∈A,B X i j):=
   eq_neg_of_add_eq_zero_left (by rw[add_comm,sum_add_sum_compl,ho.2.2.2])
  simp_rw [sq]
  rw[h.row ho (B X i) hi,hc,ho.2.1]
  ring
 rw[sum_congr rfl eq,← mul_sum]
 exact congrArg ((dint A.card q-eout A.card Aᶜ.card q)* ·) hv.symm
theorem Block.coupling (h:Block A X p q) (l:Block Aᶜ X (-p) q) (ho:ok X)
  (hv:q=mass A X):
  (∑ i ∈ A,∑ j,B X i j * u X j)=rcoef A.card Aᶜ.card p q:=by
 have eq (i) (_:i ∈ A): (∑ j,B X i j * u X j)=
   (p/A.card + p/Aᶜ.card)*∑ j ∈ A,B X i j:=by
  have hc: (∑ j ∈ Aᶜ,B X i j)=-(∑ j ∈ A,B X i j):=
   eq_neg_of_add_eq_zero_left (by rw [add_comm,sum_add_sum_compl,ho.2.2.2])
  rw [← sum_add_sum_compl A,
   sum_congr rfl (fun j hj=> congrArg (B X i j * ·) (h.U j hj)),
   sum_congr rfl (fun j hj=> congrArg (B X i j * ·) (l.U j hj)),←sum_mul,←sum_mul,hc]
  ring
 rw [sum_congr rfl eq,←mul_sum]
 exact congrArg ((p/A.card + p/Aᶜ.card)*·) hv.symm
theorem Block.score (h:Block A X p q) (ho:ok X)
  (v:α → ℝ) (hv:∀ i,v i=0 ∨ v i=1):
  (∑ i ∈ A,∑ j,B X i j * v i * v j)=
    rscore A.card Aᶜ.card q (∑ i ∈ A,v i) (∑ j ∈ Aᶜ,v j):=by
 have eq (i) (hi:i ∈ A): (∑ j,B X i j * v i * v j)=
   v i * (dint A.card q * ((∑ j ∈ A,v j)-1) +
    eout A.card Aᶜ.card q * ∑ j ∈ Aᶜ,v j):=by
  simp_rw [mul_comm (B X i _) (v i),mul_assoc (v i),←mul_sum]
  rw [h.row ho v hi]
  rcases hv i with f|f <;> simp [f]
 rw [sum_congr rfl eq,←sum_mul]
 unfold rscore
 ring
def raw(r l p q a s t:ℝ):=
 a+6/5*(p/r*s+(-p)/l*t)+4*(rscore r l q s t+rscore l r q t s)
theorem Block.realize (h:Block A X p q) (l:Block Aᶜ X (-p) q) (ho:ok X)
  (a:ℝ) (v:α → ℝ) (hv:∀ i,v i=0 ∨ v i=1):
  PlaneBound.score v a (u X) (B X)=
   raw A.card Aᶜ.card p q a (∑ i ∈ A,v i) (∑ j ∈ Aᶜ,v j):=by
 unfold PlaneBound.score raw
 rw [←sum_add_sum_compl A (fun i=> u X i * v i),
  ←sum_add_sum_compl A (fun i=> ∑ j,B X i j * v i * v j),
  h.score ho v hv,l.score ho v hv,compl_compl,
  sum_congr rfl (fun i hi=> congrArg (· * v i) (h.U i hi)),
  sum_congr rfl (fun i hi=> congrArg (· * v i) (l.U i hi)),←mul_sum,←mul_sum]
def unorm(r p:ℝ):=r*(p/r)^2
lemma Block.squares (h:Block A X p q):
  (∑ i ∈ A,u X i ^ 2)=unorm A.card p:=by
 rw [sum_congr rfl (fun i hi=> congrArg (· ^ 2) (h.U i hi)),sum_const,nsmul_eq_mul]
 rfl
def simple (r l p q b c e f g:ℝ):=
 b*(unorm r p+unorm l (-p))+c*(rnorm r l q+rnorm l r q)+
  e*unorm r p+f*rcoef r l p q+g*rnorm r l q
theorem Block.evaluate (h:Block A X p q)(l:Block Aᶜ X (-p) q)(ho:ok X)
  (hv:q=mass A X)(b c e f g:ℝ):
  aux A b c e f g X=simple A.card Aᶜ.card p q b c e f g:=by
 unfold aux cost simple
 rw[←sum_add_sum_compl A (fun i=> u X i^2),
  ←sum_add_sum_compl A (fun i=> ∑j,B X i j^2),h.squares,l.squares,
  h.coupling l ho hv,h.power ho hv,l.power ho (hv.trans (complement_totals ho A).2.symm),
  compl_compl]
lemma block_pair (ho:ok X) (hf:fixed A X):
  Block A X (∑ i ∈ A,u X i) (mass A X) ∧
   Block Aᶜ X (-(∑ i ∈ A,u X i)) (mass A X):=by
 refine ⟨block ho hf,?_⟩
 have v:=block ho hf.other
 rw [(complement_totals ho A).1,(complement_totals ho A).2] at v
 exact v
end
end PlaneBound.Row
namespace PlaneBound
section
open Finset Part06 Part06.SliceGap
variable {n k: ℕ} {A: Finset (Fin n)}
def probability (n k r i:ℕ):ℝ:=
 ((r.choose i:ℝ)*(n-r).choose (k-i))/n.choose k
def radial (n k r:ℕ)(f:ℕ→ℝ):=
 ∑i∈Finset.range (r+1),probability n k r i*f i
lemma marked_count (A:Finset (Fin n)) (k i:ℕ) (hi:i ≤ k):
    (((univ:Finset (Fin n)).powersetCard k).filter
      (fun W=> (W ∩ A).card=i)).card=
        A.card.choose i * (n - A.card).choose (k-i):=by
  have ht (W:Finset (Fin n)):W ∩ A ∪ (W ∩ Aᶜ)=W:=by
    ext x;simp;tauto
  have hu (s t:Finset (Fin n)) (hs:s ⊆ A) (ht:t ⊆ Aᶜ):
      (s ∪ t) ∩ A=s ∧ (s ∪ t) ∩ Aᶜ=t:=by
    have h (x:Fin n):x ∈ t → x ∉ A:=by simpa using (@ht x)
    constructor <;> ext x <;> simp <;> grind
  have hd (s t:Finset (Fin n)) (hs:s ⊆ A) (ht:t ⊆ Aᶜ):
      Disjoint s t:=by
    rw [disjoint_left]
    intro x hx hxt
    exact (mem_compl.mp (ht hxt)) (hs hx)
  have cc:(Aᶜ).card=n-A.card:=by rw [Finset.card_compl,Fintype.card_fin]
  rw [← cc,← card_powersetCard,← card_powersetCard,← card_product]
  apply card_bij (fun W _=> (W ∩ A,W ∩ Aᶜ))
  · intro W hW
    obtain ⟨hW,he⟩:=mem_filter.mp hW
    have hcard:=card_union_of_disjoint
      (hd (W ∩ A) (W ∩ Aᶜ) inter_subset_right inter_subset_right)
    rw [ht,he,(mem_powersetCard.mp hW).2] at hcard
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,he⟩,
      mem_powersetCard.mpr ⟨inter_subset_right,by change (W ∩ Aᶜ).card=k-i;omega⟩⟩
  · intro W _ Z _ h
    simpa only [ht] using congrArg (fun p:Finset (Fin n) × Finset (Fin n)=> p.1 ∪ p.2) h
  · rintro ⟨s,t⟩ hst
    obtain ⟨h1,h2⟩:=mem_product.mp hst
    obtain ⟨hs,es⟩:=mem_powersetCard.mp h1
    obtain ⟨ht,et⟩:=mem_powersetCard.mp h2
    obtain ⟨e,f⟩:=hu s t hs ht
    refine ⟨s ∪ t,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩,?_⟩
    · rw [card_union_of_disjoint (hd s t hs ht),es,et];omega
    · rw [e,es]
    · simp only [e,f]
theorem radial_eq (I:Finset (Fin n))(hk:I.card≤ k)(f:ℕ→ℝ):
  SliceGap.avg (Fin n) k (fun W=> f (W∩I).card)=radial n k I.card f:=by
 let T:=(univ:Finset (Fin n)).powersetCard k
 let m (W:Finset (Fin n)):=(W∩I).card
 have hf:∀W∈T,m W∈range (I.card+1):=by
  intro W _
  exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card inter_subset_right))
 change(∑W∈T,f (m W))/ (T.card:ℝ)=_
 have ht:T.card=n.choose k:=by simp[T]
 rw[ht,← sum_fiberwise_of_maps_to hf,sum_div]
 refine sum_congr rfl fun i hi=> ?_
 have hi':i≤ k:=le_trans (Nat.le_of_lt_succ (mem_range.mp hi)) hk
 have h:(∑W∈T.filter (fun W=> m W=i),f (m W))=
   ∑_W∈T.filter (fun W=> m W=i),f i:=by
  refine sum_congr rfl fun W hW=> ?_
  rw[(mem_filter.mp hW).2]
 rw[h,sum_const,nsmul_eq_mul]
 dsimp only[T,m,probability]
 rw[marked_count I k i hi',Nat.cast_mul]
 ring
def mean2 (n k r:ℕ)(f:ℝ→ℝ→ℝ):=
 radial n k r (fun i=> f i ((k:ℝ)-i))
theorem from_slice (hk:A.card ≤ k) (f:ℝ → ℝ → ℝ):
  (slice n k).E (fun W=> f (total A (slice n k).b W) (total Aᶜ (slice n k).b W))
   =mean2 n k A.card f:=by
 have e (W:Sample n k):total Aᶜ (slice n k).b W=
   (k:ℝ)-total A (slice n k).b W:=by
  apply eq_sub_of_add_eq
  rw [add_comm]
  unfold total
  rw [sum_add_sum_compl]
  change total univ (slice n k).b W=_
  rw [slice_fixed,inter_univ,(mem_powersetCard.mp W.property).2]
 simp_rw [e,slice_fixed]
 rw [slice_avg (fun W=> f (W ∩ A).card ((k:ℝ)-(W ∩ A).card))]
 exact radial_eq A hk (fun i=> f i ((k:ℝ)-i))
structure Plan (n k r:ℕ) (z:ℝ → ℝ → ℝ):Prop where
 left:∀ a b:ℝ,0 ≤ mean2 n k r (fun x y=> z x y * (a+b*x)^2 * dev r x)
 right:∀ a b:ℝ,0 ≤ mean2 n k r (fun x y=> z x y * (a+b*y)^2 * dev (n-r:ℕ) y)
 twice:4 ≤ r → 0 ≤ mean2 n k r (fun x y=>
  z x y * dev ((r:ℝ)-2) (x-1) * dev r x)
 outer:4 ≤ n-r → 0 ≤ mean2 n k r (fun x y=>
  z x y * dev (((n-r:ℕ):ℝ)-2) (y-1) * dev (n-r:ℕ) y)
 mixed:0 ≤ mean2 n k r (fun x y=> z x y * dev (n-r:ℕ) y * dev r x)
theorem Plan.tests (hk:A.card ≤ k) {z:ℝ → ℝ → ℝ}
    (h:Plan n k A.card z) {g:Sample n k → ℝ}
    (hg:∀ W,g W=z (total A (slice n k).b W) (total Aᶜ (slice n k).b W)):
    (slice n k).Tests A g ∧ (slice n k).Tests Aᶜ g:=by
  have l:Aᶜ.card=n-A.card:=by rw [card_compl,Fintype.card_fin]
  have e (f:ℝ → ℝ → ℝ):
      0 ≤ mean2 n k A.card f →
      0 ≤ (slice n k).E (fun W=> f (total A (slice n k).b W) (total Aᶜ (slice n k).b W)):=by
    rw [from_slice hk f]
    exact id
  have m:=e (fun x y=> z x y * dev (n-A.card:ℕ) y * dev A.card x) h.mixed
  refine ⟨⟨fun a b=> ?_,fun hr=> ?_,?_⟩,⟨fun a b=> ?_,fun hr=> ?_,?_⟩⟩
  · simp_rw [hg,Bits.factor]
    exact e _ (h.left a b)
  · simp_rw [hg,Bits.factor,Bits.second]
    exact e _ (h.twice hr)
  · simpa only [hg,Bits.factor,l] using m
  · simp_rw [hg,Bits.factor,l]
    exact e _ (h.right a b)
  · rw [l] at hr
    simp_rw [hg,Bits.factor,Bits.second,l]
    exact e _ (h.outer hr)
  · simp_rw [hg,Bits.factor,l,compl_compl]
    refine m.trans_eq (congrArg (slice n k).E ?_)
    ext W;ring
structure Two(n r:ℕ)(b c e f g:ℝ):Prop where
 left:r=3∨0≤ c+g
 base:0≤ c
 split:0≤2*c+g
 fst:∀t X:ℝ,0≤(b+e)*t^2+f*t*X+
  (2*(c+g)/(r-2:ℕ)+(2*c+g)/(n-r:ℕ))*X^2
 snd:∀t X:ℝ,0≤ b*t^2+f*t*X+
  ((2*c+g)/r+2*c/(n-r-2:ℕ))*X^2
lemma Two.actual {b c e f g:ℝ} (h:Two n A.card b c e f g):
    Row.two A b c e f g:=by
  intro x y hd same
  have l:Aᶜ.card=n-A.card:=by rw [card_compl,Fintype.card_fin]
  have out (V:Finset (Fin n)) (hx:x ∉ V) (hy:y ∉ V):
      (tail V x y).card=V.card:=by simp [tail,hx,hy]
  have ins (V:Finset (Fin n)) (hx:x ∈ V) (hy:y ∈ V):
      (tail V x y).card=V.card-2:=by
    unfold tail
    rw [card_erase_of_mem (mem_erase.mpr ⟨hd.symm,hy⟩),card_erase_of_mem hx];omega
  by_cases hx:x ∈ A
  · have hy:=same.mp hx
    simp only [if_pos hx,ins A hx hy,out Aᶜ (notMem_compl.mpr hx) (notMem_compl.mpr hy),l]
    refine ⟨?_,by simpa using h.split,fun t X=> ?_⟩
    · rcases h.left with q|q
      · left;omega
      right;linarith
    exact (h.fst t X).trans_eq (by ring)
  have hy:=mt same.mpr hx
  simp only [if_neg hx,out A hx hy,ins Aᶜ (mem_compl.mpr hx) (mem_compl.mpr hy),l,
    zero_add,zero_mul,mul_zero,add_zero,mul_one]
  exact ⟨Or.inr h.split,by linarith only [h.base],h.snd⟩
end
end PlaneBound
namespace PlaneBound
section
open Finset Part06 Part06.SliceGap Part06.MarkTrace
variable {n k: ℕ} {A: Finset (Fin n)}
structure Rule where
 a:ℝ
 b:ℝ
 c:ℝ
 d:ℝ
 e:ℝ
 f:ℝ
 g:ℝ
 K:ℝ
 L:ℝ
 t:ℝ
namespace Rule
open Row
variable (R: Rule)
def a₁(n k:ℕ):=R.a-R.K*P n k 0*(4/25)^2
def b₁(n k:ℕ):=R.b-R.K*P n k 1*(3/5)^2
def c₁(n k:ℕ):=R.c-2*R.K*P n k 2
def full (A:Finset (Fin n))(t:ℝ)(X:Row (Fin n)):=
 R.a*t^2+R.d*t*(∑i∈A,X.u i)+aux A R.b R.c R.e R.f R.g X
def scaled(r l:ℝ)(τ p q:ℝ):=
 R.a*τ^2+R.d*τ*p+simple r l p q R.b R.c R.e R.f R.g
def energy0 (n k:ℕ) (r l τ p q:ℝ):=
 P n k 0*(4/25*τ)^2 + simple r l p q (P n k 1*(3/5)^2) (2*P n k 2) 0 0 0
def loss (n k:ℕ)(r l τ p q x y:ℝ):=
 R.scaled r l τ p q+ (intercept R.t-1)*R.K*energy0 n k r l τ p q-
  slope R.t*R.K/R.L*raw r l p q (4/25*τ) x y^2
lemma restore (hk:4 ≤ k) (hn:8 ≤ n) (A:Finset (Fin n)) (τ:ℝ)
  {X:Row (Fin n)} (hx:ok X):
  charge (slice n k) (4/25*τ) A (R.a₁ n k*τ^2) (R.b₁ n k)
   (R.c₁ n k) (R.d*τ) R.e R.f R.g R.K X=R.full A τ X:=by
 rw [charge,slice_energy hk hn X hx]
 unfold full aux cost a₁ b₁ c₁
 ring
lemma at_fixed (hk:4 ≤ k) (hn:8 ≤ n) (τ:ℝ)
  {X:Row (Fin n)} (hx:ok X) (hf:fixed A X) (W:Sample n k):
  let M:=slice n k
  weight M (4/25*τ) R.t R.K R.L (R.full A τ X) X W=
   R.loss n k A.card (n-A.card:ℕ) τ (∑ i ∈ A,X.u i) (mass A X)
    (total A M.b W) (total Aᶜ M.b W):=by
 obtain ⟨h,g⟩:=block_pair hx hf
 have m:=h.realize g hx (4/25*τ) (fun i=> (slice n k).b i W)
  (fun i=> (slice n k).bit i W)
 have l:Aᶜ.card=n-A.card:=by rw [card_compl,Fintype.card_fin]
 have q:=h.evaluate g hx rfl (P n k 1*(3/5)^2) (2*P n k 2) 0 0 0
 simp only [aux,cost,zero_mul,add_zero] at q
 have he:Row.energy (slice n k) (4/25*τ) X=
   energy0 n k A.card Aᶜ.card τ (∑ i ∈ A,X.u i) (mass A X):=by
  rw [slice_energy hk hn X hx,energy0,← q,add_assoc]
 simp only [weight,full,he,h.evaluate g hx rfl,Row.val,m,loss,scaled,total,← l]
structure Ready (n k r:ℕ):Prop where
 positive:0 < R.L
 coeff:0 ≤ R.K
 tangent:0 < R.t
 interior:R.t < 1
 low:Two n r (R.b₁ n k) (R.c₁ n k) R.e R.f R.g
 mixed:∀ τ p q:ℝ,Plan n k r (R.loss n k r (n-r:ℕ) τ p q)
theorem pay (hk:4 ≤ k) (hn:8 ≤ n) (hkn:k ≤ n) (ha:A.card ≤ k)
  (hr:R.Ready n k A.card)
  {C:ℝ} (hb:Guarantee n k C) (hl:R.L ≤ C)
  {X:Row (Fin n)} (hx:ok X) (τ:ℝ)
  (hu:Row.energy (slice n k) (4/25*τ) X=1)
  (hh: (slice n k).E (fun W=> Row.val (slice n k) (4/25*τ) X W ^4)=C):
  winner A k (4/25*τ) C ∨ 0 ≤ R.full A τ X:=by
 rw [←R.restore hk hn A τ hx]
 apply earn (by omega) hkn hb A hx _ hu hh hr.positive hl hr.tangent hr.interior
  hr.coeff hr.low.actual
 intro Y hy hf
 dsimp only
 rw [R.restore hk hn A τ hy]
 exact Plan.tests ha (hr.mixed _ _ _) (R.at_fixed hk hn τ hy hf)
end Rule
end
end PlaneBound
namespace PlaneBound.Rule
section
open Finset Part06 Part06.SliceGap Part06.MarkTrace
variable {n k: ℕ} {A: Finset (Fin n)} (R: Rule)
  (F: Part06.MarkTrace.Field (Fin n))
theorem target (A:Finset (Fin n)):
  R.full A F.c (coords F)=
   R.a*F.c^2+R.b*F.U+R.c*F.S+
    ∑i∈A,(R.d*F.c*F.u i+R.e*(F.u i)^2+R.f*F.v i+R.g*F.R i):=by
 simp only[full,Row.aux,cost,Row.u,Row.B,coords,MarkTrace.Field.U,
  MarkTrace.Field.S,MarkTrace.Field.v,MarkTrace.Field.R,sum_add_distrib,←mul_sum]
 ring
theorem collect (hk:4 ≤ k) (hn:8 ≤ n) (hkn:k ≤ n) (ha:A.card ≤ k)
  (hr:R.Ready n k A.card)
  {C:ℝ} (hb:Guarantee n k C) (hl:R.L ≤ C)
  (hu:avg (Fin n) k ((SliceMoments.score 0 (4/25*F.c) ((3/5:ℝ) • F.u) F.B)^2)=1)
  (hh:avg (Fin n) k ((SliceMoments.score 0 (4/25*F.c) ((3/5:ℝ) • F.u) F.B)^4)=C):
  winner A k (4/25*F.c) C ∨ 0 ≤ R.a * F.c^2 + R.b*F.U + R.c*F.S +
    ∑ i ∈ A, (R.d*F.c*F.u i + R.e*(F.u i)^2 + R.f*F.v i + R.g*F.R i):=by
 have v (d:ℕ):
   (slice n k).E (fun W=> Row.val (slice n k) (4/25*F.c) (coords F) W ^d)=
    avg (Fin n) k ((SliceMoments.score 0 (4/25*F.c) ((3/5:ℝ) • F.u) F.B)^d):=by
  simp_rw [eval_slice]
  exact slice_avg ((SliceMoments.score 0 (4/25*F.c) ((3/5:ℝ) • F.u) F.B)^d)
 rw [←R.target F A]
 exact R.pay hk hn hkn ha hr hb hl (coords_ok F) F.c ((v 2).trans hu) ((v 4).trans hh)
end
end PlaneBound.Rule
/-! MO 506044. The constant variation used by @samuelmichelich in R4
is applied to the extremal polynomial. The factorization here needs
one average, including when a whole class weight vanishes. -/
namespace PlaneBound
section
open Finset Part06 Part06.SliceGap Part06.MarkTrace
variable {n k l: ℕ} {C: ℝ} {F: Weight n}
structure Sharp (k:ℕ)(C:ℝ)(F:Weight n):Prop where
 square:avg (Fin n) k (fun W=> F W^2)=1
 fourth:avg (Fin n) k (fun W=> F W^4)=C
 slope:avg (Fin n) k (fun W=> F W^3)=C*avg (Fin n) k F
lemma Sharp.neg (h:Sharp k C F):Sharp k C (-F):=by
 refine⟨by simpa using h.square,by simpa[show ∀x:ℝ,(-x)^4=x^4 from fun x=> by ring] using h.fourth,?_⟩
 have he: (fun W=> (-F) W^3)=-(fun W=> F W^3):=by ext W;simp;ring
 rw[he,map_neg,map_neg,h.slope,mul_neg]
lemma Sharp.flip (h:Sharp k C F)(e:n=l+k):Sharp l C (fun W=> F Wᶜ):=by
 refine⟨?_,?_,?_⟩
 ·rw[reflect_avg e (fun W=> F W^2),h.square]
 ·rw[reflect_avg e (fun W=> F W^4),h.fourth]
 rw[reflect_avg e (fun W=> F W^3),reflect_avg e F,h.slope]
lemma make_sharp (hk:2 ≤ k) (best:Guarantee n k C)
  {X:Row (Fin n)} (hx:X.ok) {a:ℝ}
  (hu:Row.energy (slice n k) a X=1)
  (hh: (slice n k).E (fun W=> Row.val (slice n k) a X W ^4)=C)
  (eq:∀ W:Sample n k,F W.val=Row.val (slice n k) a X W):Sharp k C F:=by
 obtain ⟨w,hw⟩:=real_score hk hx a
 obtain ⟨v,hv⟩:=real_score hk (X:=(0:Row (Fin n)))
  (by simp [Row.ok,Row.u,Row.B]) 1
 have line (t:ℝ):
   (slice n k).E (fun W=> (F W.val+t*1)^4) ≤
    C * (slice n k).E (fun W=> (F W.val+t*1)^2) ^ 2:=by
  have z (W:Sample n k):F W.val+t*1=SliceGap.score (w+t • v) W.val:=by
   have q:SliceGap.score v W.val=1:=by
    rw [←hv]
    simp [Row.val,score,Row.u,Row.B]
   simp only [eq,hw,SliceGap.score,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib] at q ⊢
   rw [←q,mul_sum]
  simp_rw [z]
  rw [slice_avg (fun W=> SliceGap.score (w+t • v) W ^ 4),
   slice_avg (fun W=> SliceGap.score (w+t • v) W ^ 2)]
  exact best _
 unfold Row.energy at hu
 simp_rw [←eq] at hu hh
 have s:=diff_zero (F:=fun W=> F W.val) (H:=fun _=> 1) hu hh line
 simp only [mul_one] at s
 exact ⟨by rw [←slice_avg];exact hu,by rw [←slice_avg];exact hh,
  by rw [←slice_avg,←slice_avg];exact s⟩
theorem Sharp.flat (h:Sharp k C F) (hp:0 < C) (hk:k ≤ n)
  (hF:∀ W ∈ samples (Fin n) k,0 ≤ F W)
  {W:Finset (Fin n)} (hw:W ∈ samples (Fin n) k) (ha:0 < F W):
  F W=Real.sqrt C:=by
 let b:=Real.sqrt C
 have bp:0 < b:=Real.sqrt_pos.2 hp
 let G (W):=F W*(F W-b)^2*(F W+b)
 have v:G= (fun W=> F W^4) - C • (fun W=> F W^2) -
   b • ((fun W=> F W^3) - C • F):=by
  ext W
  simp only [G,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination (-F W^2 + b*F W) * Real.sq_sqrt hp.le
 have s:avg (Fin n) k G=0:=by
  rw [v,map_sub,map_sub,map_smul,map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul,
   smul_eq_mul,h.square,h.fourth,h.slope]
  ring
 have g:∑ W ∈ samples (Fin n) k,G W=0:=
  (div_eq_zero_iff.mp s).resolve_right (sample_pos hk).ne'
 have t (U) (hu:U ∈ samples (Fin n) k):0 ≤ G U:=
  mul_nonneg (mul_nonneg (hF U hu) (sq_nonneg _)) (add_nonneg (hF U hu) bp.le)
 have z:F W*(F W-b)^2*(F W+b)=0:= (sum_eq_zero_iff_of_nonneg t).mp g W hw
 have p:= (mul_eq_zero.mp z).resolve_right (add_pos ha bp).ne'
 exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp p).resolve_left ha.ne'))
lemma Sharp.not_cross (h:Sharp k C F) (hp:0 < C) (hk:4 ≤ k)
    (A:Finset (Fin n)) (hr:2 ≤ A.card) (hl:k ≤ n-A.card)
    (d:ℝ) (hd:0 ≤ d)
    (cross:∀ W:Finset (Fin n),W.card=k →
      F W=d * (W ∩ A).card * ((k:ℝ)-(W ∩ A).card)):False:=by
  have hw (W) (e:W ∈ samples (Fin n) k):= (mem_powersetCard.mp e).2
  have ha (W) (e:W ∈ samples (Fin n) k):0 ≤ F W:=by
    rw [cross W (hw W e)]
    have a: (W ∩ A).card ≤ k:= (card_le_card inter_subset_left).trans_eq (hw W e)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast a))
  obtain h0|h0:=hd.eq_or_lt
  · subst d
    have v:=same_avg (k:=k) (fun W=> F W^2) 0
      (fun W hw=> by simp [cross W hw])
    rw [map_zero,h.square] at v
    exact one_ne_zero v
  have get (i:ℕ) (hi:i ≤ 2) (hl':0 < d*i*((k:ℝ)-i)):
      d*i*((k:ℝ)-i)=Real.sqrt C:=by
    have e:=marked_count A k i (by omega)
    have p:0 < A.card.choose i * (n-A.card).choose (k-i):=
      Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
    rw [←e] at p
    obtain ⟨W,hW⟩:=card_pos.mp p
    obtain ⟨m,r⟩:=mem_filter.mp hW
    have v:=cross W (hw W m)
    rw [r] at v
    rw [←v]
    exact h.flat hp (by omega) ha m (v.symm ▸ hl')
  have w:4 ≤ (k:ℝ):=by exact_mod_cast hk
  have a:=get 1 (by decide) (by norm_num;exact mul_pos h0 (by linarith))
  have b:=get 2 (by decide) (by norm_num;exact mul_pos (by positivity) (by linarith))
  norm_num at a b
  nlinarith only [a,b,h0,mul_le_mul_of_nonneg_left w hd]
end
end PlaneBound
namespace PlaneBound
section
open Finset Part06 Part06.SliceGap Part06.MarkTrace
variable {n k: ℕ} {C: ℝ} {F: Weight n} {A: Finset (Fin n)}
def Quad(P:ℝ→ℝ):=∃a b c,∀x,P x=SliceGap.raw a b c x
lemma Quad.reflect {P:ℝ→ℝ}(h:Quad P)(l:ℝ):Quad (fun x=> P (l-x)):=by
 obtain⟨a,b,c,h⟩:=h
 refine⟨P l,P (l-1)-P l,c,fun x=> ?_⟩
 simp only[h,SliceGap.raw]
 ring
lemma Sharp.use (h:Sharp k C F) (hk:2 ≤ k) (hn:k ≤ n)
  (hg:Guarantee n k C) {a b c:ℝ}
  (ep:∀ W:Finset (Fin n),W.card=k → F W=testShape A a b c W)
  (e:0 < SliceGap.raw a b c k):Conclusion n k:=by
 obtain ⟨U,u,v,hU,q⟩:=shape_direct A hk e
 have ht (d:ℕ):avg (Fin n) k (fun W=> F W ^ d)=
   U^d * OMA.S_mo_506044.moment k d (OMA.S_mo_506044.twoClass A u v) /
    (samples (Fin n) k).card:=by
  rw [← shape_eq q d]
  exact same_avg _ _ (fun W hv=> congrArg (· ^ d) (ep W hv))
 refine hg.achieve hn hU (A:=A) (α:=u) (β:=v) ?_ ?_
 · rw [←ht,h.square];exact zero_lt_one
 rw [←ht,←ht,h.square,h.fourth];simp
lemma Sharp.edge (h:Sharp k C F) (hk:2 ≤ k) (hn:k ≤ n)
    (hg:Guarantee n k C) {P:ℝ → ℝ} (hq:Quad P)
    (ep:∀ W:Finset (Fin n),W.card=k → F W=P (W ∩ A).card)
    (e:P k ≠ 0):Conclusion n k:=by
  obtain ⟨a,b,c,z⟩:=hq
  simp_rw [z] at ep e
  rcases e.lt_or_gt with l|l
  · apply h.neg.use hk hn hg (A:=A) (a:=-a) (b:=-b) (c:=-c)
    · intro W hw
      simp only [Pi.neg_apply,ep W hw,testShape,SliceGap.raw]
      ring
    unfold SliceGap.raw at l ⊢
    linarith
  exact h.use hk hn hg ep l
theorem Sharp.done (h:Sharp k C F)
    (hk:4 ≤ k) (hr:2 ≤ A.card) (hl:k ≤ n-A.card) (hp:0 < C)
    (hg:Guarantee n k C) {P:ℝ → ℝ} (hq:Quad P)
    (ep:∀ W:Finset (Fin n),W.card=k → F W=P (W ∩ A).card):
    Conclusion n k:=by
  have hh:k ≤ n:=by omega
  by_cases e:P k=0
  · by_cases z:P 0=0
    · obtain ⟨a,b,c,v⟩:=hq
      rw [v] at z e
      simp [SliceGap.raw] at z
      subst a
      have d:b+c*((k:ℝ)-1)=0:=by
        have t:0 < (k:ℝ):=by exact_mod_cast (show 0 < k by omega)
        refine (mul_eq_zero.mp (show (b+c*((k:ℝ)-1))*k=0 from ?_)).resolve_right t.ne'
        unfold SliceGap.raw at e
        linear_combination e
      have m (x:ℝ):P x=-c*x*(k-x):=by
        rw [v]
        unfold SliceGap.raw
        linear_combination x*d
      rcases le_total c 0 with hc|hc
      · exact False.elim (h.not_cross hp hk A hr hl (-c) (neg_nonneg.mpr hc)
          (fun W w=> (ep W w).trans (m _)))
      apply False.elim
      apply h.neg.not_cross hp hk A hr hl c hc
      intro W hw
      simp only [Pi.neg_apply,ep W hw,m];ring
    apply h.edge (by omega) hh hg (A:=Aᶜ) (hq.reflect k)
    · intro W hw
      rw [ep W hw]
      have t:=inter_split A W
      rw [hw] at t
      have u: ((W ∩ A).card:ℝ)+ (W ∩ Aᶜ).card=k:=by exact_mod_cast t
      rw [←u,add_sub_cancel_right]
    simpa using z
  exact h.edge (by omega) hh hg hq ep e
end
end PlaneBound
namespace PlaneBound
section
open Finset Part06 Part06.SliceGap Part06.MarkTrace
theorem winner.both {n k:ℕ} {A:Finset (Fin n)} {a C:ℝ} (w:winner A k a C)
  (hk:4 ≤ k) (hn:2*k+2 ≤ n) (hr:2 ≤ A.card) (ha:A.card ≤ k)
  (hp:0 < C) (hg:Guarantee n k C):Conclusion n k ∧ Conclusion n (n-k):=by
 obtain ⟨X,hx,hf,hu,hh⟩:=w
 obtain ⟨h,g⟩:=Row.block_pair hx hf
 let p:=∑ i ∈ A,X.u i
 let q:=Row.mass A X
 let f (x:ℝ):=Row.raw A.card Aᶜ.card p q a x (k-x)
 have hq:Quad f:=by
  refine ⟨f 0,f 1-f 0,(f 2+f 0)/2-f 1,fun x=> ?_⟩
  unfold SliceGap.raw f Row.raw Row.rscore
  ring
 let F (W:Finset (Fin n)):=f (W ∩ A).card
 have ep (W:Sample n k):F W.val=Row.val (slice n k) a X W:=by
  have m:=h.realize g hx a (fun i=> (slice n k).b i W)
   (fun i=> (slice n k).bit i W)
  have r:total Aᶜ (slice n k).b W= (k:ℝ)-total A (slice n k).b W:=by
   apply eq_sub_of_add_eq
   rw [add_comm]
   unfold total
   rw [sum_add_sum_compl]
   change total univ (slice n k).b W=_
   rw [slice_fixed,inter_univ,(mem_powersetCard.mp W.property).2]
  have m':Row.val (slice n k) a X W=Row.raw A.card Aᶜ.card p q a
    (total A (slice n k).b W) (total Aᶜ (slice n k).b W):=m
  rw [m',r,slice_fixed]
 have h0:=make_sharp (by omega) hg hx hu hh ep
 refine ⟨h0.done hk hr (by omega) hp hg hq (fun W _=> rfl),?_⟩
 have e:n=n-k+k:=by omega
 apply (h0.flip e).done (by omega) hr (by omega) hp (hg.reflect (by omega) (by omega))
  (hq.reflect A.card)
 intro W _
 change f (Wᶜ ∩ A).card=f (A.card-(W ∩ A).card:ℝ)
 have m:=inter_split W A
 rw [inter_comm A W,inter_comm A Wᶜ] at m
 have v: ((W ∩ A).card:ℝ) + (Wᶜ ∩ A).card=A.card:=by exact_mod_cast m
 rw [←v,add_sub_cancel_left]
end
end PlaneBound
namespace PlaneBound.Feed
open Part09.MarkTrace.Short
def count(di:ℕ):=if di=0 then 73 else 78
def pos(s di:ℕ):=2*(s-3)+di
def free (s di:ℕ) (u v:Jet):List Jet:=
 let a:=PlaneBound.Data.continuous.getD (pos s di) (0,[])
 let m:=if s=3 then 4 else 3
 let add (acc:List Jet) (row:ℕ × ℕ):=
  let w:= (2*u-1)^(row.2/m)*(2*v-1)^(row.2%m)
  List.zipWith (fun x n=> x + w.scale n) acc (Data.read (count di) row.1)
 let c:=Jet.rat 1 (2^a.1)
 (a.2.zipIdx.foldl add (List.replicate (count di) (0:Jet))).map (· * c)
def caseAt (n k:ℕ):=
 (Data.fixed.find? (fun q=> q.1.getD 0 0==(n:ℤ)&&q.1.getD 1 0==(k:ℤ))).getD
  ([],0,0,0,0)
def label(n k i:ℕ):=(caseAt n k).1.getD i 0
def fixed (n k di:ℕ):List Jet:=
 let p:= (caseAt n k).2
 let z:=if di=0 then(p.1,p.2.1) else p.2.2
 (Data.read (count di) z.2).map (fun v=> Jet.rat v (2^z.1))
def make(W:ℕ→ Jet)(x y L t:ℝ):Rule:=
 let v(i:ℕ):=(W i).value x y
 ⟨v 122,v 123,v 124,v 125,v 126,v 127,v 128,v 129,L,t⟩
def seed:List (List (ℤ×ℤ)):=[
 [(924,2500),(1150,2785),(1399,3069),(1274,2962),(1576,3314),(1911,3669),(1676,3489),(2063,3920),(2500,4358)],
 [(944,2243),(1159,2477),(1389,2705),(1321,2714),(1600,2995),(1898,3265),(1783,3288),(2121,3605),(2480,3904)],
 [(1389,2705),(1562,2862),(1742,3017),(1898,3265),(2102,3436),(2313,3602),(2480,3904),(2706,4077),(2938,4242)],
 [(1419,2467),(1584,2597),(1755,2723),(1950,3008),(2136,3140),(2325,3265),(2564,3624),(2750,3733),(2936,3832)],
 [(1755,2723),(1865,2801),(1977,2876),(2325,3265),(2450,3343),(2576,3418),(2936,3832),(3061,3893),(3185,3948)],
 [(1778,2502),(1883,2567),(1989,2630),(2358,3015),(2472,3074),(2585,3130),(2976,3530),(3075,3559),(3172,3582)],
 [(1989,2630),(2046,2662),(2103,2694),(2585,3130),(2641,3156),(2696,3181),(3172,3582),(3216,3591),(3259,3598)],
 [(2006,2435),(2060,2462),(2114,2489),(2604,2905),(2655,2924),(2705,2942),(3185,3292),(3219,3290),(3252,3286)]]
def blend(u:Jet)(i:ℕ):=
 if i=0 then(1-u)*(1-2*u)else if i=1 then 4*u*(1-u)else u*(2*u-1)
def candidates (s di:ℕ) (u v:Jet):Jet × Jet:=
 let p:= (seed.getD (pos s di) []).zipIdx
 let a (z:ℤ × ℤ → ℤ):=
  p.foldl (fun t i=> t + (blend u (i.2/3)*blend v (i.2%3)).scale (z i.1)) (0:Jet)
 ((a Prod.fst).tinyDiv 10000,(a Prod.snd).tinyDiv 10000)
def simple (n k di:ℕ):Jet×Jet:=
 (Jet.rat (label n k (12+2*di)) 100000,Jet.rat (label n k (13+2*di)) 100000)
abbrev Mask:=Jet×Jet×Jet×Jet×Jet×Jet
def mask (s:ℕ)(u:Jet):Mask:=
 if s=3 then
  let θ:=((37:Jet)-36*u).tinyDiv 1000
  let b:=(-(55:Jet)+120*u+60*u*u).tinyDiv 1000
  let δ:=((76:Jet)-44*u).tinyDiv 1000
  let γ:=((22:Jet)+78*u).tinyDiv 1000
  let ξ:=((156:Jet)+161*u).tinyDiv 10000
  (b,θ,ξ+θ*δ,ξ,γ,δ)
 else
  let t:=((68:Jet)-21*u).tinyDiv (100*s)*Jet.rat 42 100
  let θ:=if s=6 then t*(1-u.tinyDiv 8)else t
  (Jet.rat 1 4,θ,θ.tinyDiv 100,θ.tinyDiv 100,0,0)
def fixedMask (n k:ℕ):Mask:=
 let get i:=Jet.rat (label n k i) 1000000
 (get 7,get 6,get 11,get 10,get 9,get 8)
def tangent (s:ℕ):=Jet.rat (if s=3 then 26 else 30) 100
def fixedT (n k di:ℕ):=Jet.rat (label n k (4+di)) 1000000
end PlaneBound.Feed
end
section
namespace Part09.MarkTrace.Short.Jet
open Part09.MarkTrace.Short.Packed
def varX (v r:ℤ):Jet:=(raw v).add ((point 8 (by decide) (by decide)).scale r)
def varY (v r:ℤ):Jet:=(raw v).add ((point 9 (by decide) (by decide)).scale r)
theorem valid_varX (v r:ℤ) (x y:ℝ):
  (varX v r).Valid x y (((v:ℝ)+r*x)/unit):=by
 have h:=(valid_raw v x y).add ((valid_point 8 (by decide) (by decide) x y).scale r)
 rw [show mono x y 8=x by norm_num [mono],div_mul_eq_mul_div,
  mul_comm x,← add_div] at h
 exact h
theorem valid_varY (v r:ℤ) (x y:ℝ):
  (varY v r).Valid x y (((v:ℝ)+r*y)/unit):=by
 have h:=(valid_raw v x y).add ((valid_point 9 (by decide) (by decide) x y).scale r)
 rw [show mono x y 9=y by norm_num [mono],div_mul_eq_mul_div,
  mul_comm y,← add_div] at h
 exact h
end Part09.MarkTrace.Short.Jet
namespace PlaneBound.Region
open Part09.MarkTrace.Short
section
def edge(s:ℕ)(u:ℝ):ℝ:=
 if s=3 then(1+10*(u/22))/6
 else if s=4 then 42563/200000+399/200*(u/22)
 else if s=5 then 49091/200000+418/200*(u/22)
 else if s=6 then 53213/200000+437/200*(u/22)
 else 277/1000+11/5*(u/22)
def split (s:ℕ)(u v:ℝ):ℝ:=
 (1-v)*edge s u+v*edge (s+1) u
def unitAt(m i:ℕ)(x:ℝ):=((2*(i:ℝ)+1)+x)/(2*m)
lemma split_of_mem {s:ℕ}{u p:ℝ}(lo:edge s u≤ p)(hi:p≤ edge (s+1) u):
  ∃v:ℝ,0≤ v∧ v≤1∧ p=split s u v:=by
 rcases eq_or_lt_of_le (lo.trans hi) with hx|hx
 · exact⟨0,le_rfl,zero_le_one,by simp[split,(le_antisymm (hi.trans hx.ge) lo)]⟩
 have hd:=sub_pos.mpr hx
 refine⟨(p-edge s u)/(edge (s+1) u-edge s u),div_nonneg (sub_nonneg.mpr lo) hd.le,
  (div_le_one hd).mpr (by linarith only[hi]),?_⟩
 unfold split
 field_simp
 ring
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
variable {x y u v:ℝ} {m i j:ℕ}
def uJ (m i:ℕ):=(Jet.num (2*(i:ℤ)+1)+Jet.varX 0 Jet.unit).tinyDiv (2*m)
def vJ (m j:ℕ):=(Jet.num (2*(j:ℤ)+1)+Jet.varY 0 Jet.unit).tinyDiv (2*m)
def hJ(u:Jet):=u.tinyDiv 22
def edgeJ(s:ℕ)(h:Jet):Jet:=
 if s=3 then(Jet.num 1+h.timesNat 10).tinyDiv 6
 else if s=4 then Jet.rat 42563 200000+h*Jet.rat 399 200
 else if s=5 then Jet.rat 49091 200000+h*Jet.rat 418 200
 else if s=6 then Jet.rat 53213 200000+h*Jet.rat 437 200
 else Jet.rat 277 1000+h*Jet.rat 11 5
def pJ (s:ℕ)(h v:Jet):= (1-v)*edgeJ s h+v*edgeJ (s+1) h
lemma uJ_valid (hm:0 < m) (i:ℕ) (hx:|x| ≤ 1) (hy:|y| ≤ 1):
  (uJ m i).Valid x y (unitAt m i x):=by
 have hv:(Jet.varX 0 Jet.unit).Valid x y x:=by
  have a:=Jet.valid_varX 0 Jet.unit x y
  rw [Int.cast_zero,Int.cast_natCast,zero_add,mul_comm,
   mul_div_cancel_right₀ _ Jet.unit_pos.ne'] at a
  exact a
 have b:=((Jet.valid_num (2*(i:ℤ)+1) x y).add hv).tinyDiv hx hy (d:=2*m) (by omega)
 push_cast at b
 exact b
lemma vJ_valid (hm:0 < m) (j:ℕ) (hx:|x| ≤ 1) (hy:|y| ≤ 1):
  (vJ m j).Valid x y (unitAt m j y):=by
 have hv:(Jet.varY 0 Jet.unit).Valid x y y:=by
  have a:=Jet.valid_varY 0 Jet.unit x y
  rw [Int.cast_zero,Int.cast_natCast,zero_add,mul_comm,
   mul_div_cancel_right₀ _ Jet.unit_pos.ne'] at a
  exact a
 have b:=((Jet.valid_num (2*(j:ℤ)+1) x y).add hv).tinyDiv hx hy (d:=2*m) (by omega)
 push_cast at b
 exact b
lemma hJ_valid {U:Jet} (hu:U.Valid x y u) (hx:|x| ≤ 1) (hy:|y| ≤ 1):
  (hJ U).Valid x y (u/22):=by
 have b:=hu.tinyDiv hx hy (d:=22) (by decide)
 push_cast at b
 exact b
lemma edgeJ_valid (r:ℕ) {h:Jet} {u:ℝ} (e:h.Valid x y (u/22))
    (hx:|x| ≤ 1) (hy:|y| ≤ 1):(edgeJ r h).Valid x y (edge r u):=by
  have pair (a b c f:ℕ) (hb:0 < b) (hf:0 < f):
      (Jet.rat a b + h * Jet.rat c f).Valid x y ((a:ℝ)/b + (c:ℝ)/f*(u/22)):=by
    have t:=(Jet.valid_rat a hx hy hb).add (e.mul (Jet.valid_rat c hx hy hf) hx hy)
    simp only [Int.cast_natCast,mul_comm (u/22)] at t
    exact t
  unfold edgeJ edge
  split
  · have t:=((Jet.valid_num 1 x y).add (e.timesNat 10)).tinyDiv hx hy (d:=6) (by decide)
    push_cast at t
    rw [mul_comm (u/22)] at t
    exact t
  split
  · have t:=pair 42563 200000 399 200 (by decide) (by decide)
    push_cast at t
    exact t
  split
  · have t:=pair 49091 200000 418 200 (by decide) (by decide)
    push_cast at t
    exact t
  split
  · have t:=pair 53213 200000 437 200 (by decide) (by decide)
    push_cast at t
    exact t
  · have t:=pair 277 1000 11 5 (by decide) (by decide)
    push_cast at t
    exact t
lemma pJ_valid (s:ℕ){H V:Jet}(hh:H.Valid x y (u/22))(hv:V.Valid x y v)
  (hx:|x| ≤1)(hy:|y| ≤1):
  (pJ s H V).Valid x y (split s u v):=
 (((Jet.valid_one x y).sub hv).mul (edgeJ_valid s hh hx hy) hx hy).add
  (hv.mul (edgeJ_valid (s+1) hh hx hy) hx hy)
structure Tile where
 a:ℕ
 i:ℕ
 b:ℕ
 j:ℕ
 codes:ℕ
def inside (m i a r:ℕ):Bool:=
 decide (0 < a ∧ r*m ≤ i*a ∧ (i+1)*a ≤ (r+1)*m)
def cover (m l:ℕ)(Q:List Tile):Bool:=
 decide (0< m∧0< l)&&
 Cert.forallBelow m fun i=> Cert.forallBelow l fun j=>
  Q.any fun q=> inside m i q.a q.i&&inside l j q.b q.j
lemma changeScale {a r:ℕ} (hm:0 < m) (ok:inside m i a r=true)
  (hx:|x| ≤ 1) (e:u=unitAt m i x):
  0 < a ∧ ∃ z:ℝ,|z| ≤ 1 ∧ u=unitAt a r z:=by
 obtain ⟨ha,lo,hi⟩:=of_decide_eq_true ok
 have m0:0<(m:ℝ):=by exact_mod_cast hm
 have a0:0<(a:ℝ):=by exact_mod_cast ha
 have L:(r:ℝ)*m ≤ i*(a:ℝ):=by exact_mod_cast lo
 have H:((i:ℝ)+1)*a ≤ (r+1:ℝ)*m:=by exact_mod_cast hi
 have ev:2*u*m=2*i+1+x:=by rw [e,unitAt];field_simp
 have lo':(i:ℝ) ≤ u*m:=by linarith only [ev,(abs_le.mp hx).1]
 have hi':u*m ≤ (i:ℝ)+1:=by linarith only [ev,(abs_le.mp hx).2]
 have g:(r:ℝ) ≤ u*a:=by
  apply le_of_mul_le_mul_right _ m0
  rw [mul_right_comm u]
  exact L.trans (mul_le_mul_of_nonneg_right lo' a0.le)
 have w:u*a ≤ (r:ℝ)+1:=by
  apply le_of_mul_le_mul_right _ m0
  rw [mul_right_comm u]
  exact (mul_le_mul_of_nonneg_right hi' a0.le).trans H
 refine ⟨ha,2*u*a-(2*r+1),abs_le.mpr ⟨by linarith only [g],by linarith only [w]⟩,?_⟩
 unfold unitAt
 field_simp
 ring
theorem cover_spec {l:ℕ}{Q:List Tile}(hc:cover m l Q=true)
  (hu:u∈Set.Icc (0:ℝ) 1)(hv:v∈Set.Icc (0:ℝ) 1):
  ∃q∈Q,∃x y:ℝ,|x| ≤1∧ |y| ≤1∧
   (uJ q.a q.i).Valid x y u∧ (vJ q.b q.j).Valid x y v:=by
 obtain⟨mpos,hq⟩:=Bool.and_eq_true_iff.mp hc
 obtain⟨hm,hl⟩:=of_decide_eq_true mpos
 obtain⟨i,hi,x,hx,ex⟩:=unit_cover hm hu.1 hu.2
 obtain⟨j,hj,y,hy,ey⟩:=unit_cover hl hv.1 hv.2
 obtain⟨q,hmem,h⟩:=List.any_eq_true.mp (Cert.below_spec (Cert.below_spec hq hi) hj)
 obtain⟨l₀,l₁⟩:=Bool.and_eq_true_iff.mp h
 obtain⟨ha,xx,g,f⟩:=changeScale hm l₀ hx ex
 obtain⟨hb,yy,r,t⟩:=changeScale hl l₁ hy ey
 exact⟨q,hmem,xx,yy,g,r,f.symm ▸ uJ_valid ha q.i g r,t.symm ▸ vJ_valid hb q.j g r⟩
lemma to_band {n k:ℕ} (hn:22 ≤ n) (h₁:n+10<6*k) (h₂:1000*k≤277*n+2200):
  ∃ s ∈ [3,4,5,6],s+1 ≤ k ∧ ∃ v ∈ Set.Icc (0:ℝ) 1,
   (k:ℝ)/n=split s (22/n) v:=by
 have np:0<(n:ℝ):=by exact_mod_cast (show 0< n by omega)
 let u:ℝ:=22/n
 let p:ℝ:=k/n
 have lo:edge 3 u ≤ p:=by
  have a:(n:ℝ)+10<6*k:=by exact_mod_cast h₁
  norm_num [u,p,edge];field_simp;linarith
 have hi:p ≤ edge 7 u:=by
  have a:1000*(k:ℝ)≤277*n+2200:=by exact_mod_cast h₂
  norm_num [u,p,edge];field_simp;linarith
 have result (s:ℕ) (he:s ∈ [3,4,5,6]) (hs:s+1 ≤ k) (a:edge s u ≤ p) (b:p ≤ edge (s+1) u):
   ∃ s ∈ [3,4,5,6],s+1 ≤ k ∧ ∃ v ∈ Set.Icc (0:ℝ) 1,p=split s u v:=by
  obtain ⟨v,c,d,e⟩:=split_of_mem a b
  exact ⟨s,he,hs,v,⟨c,d⟩,e⟩
 rcases le_total p (edge 4 u) with h|h
 · exact result 3 (by simp) (by omega) lo h
 rcases le_total p (edge 5 u) with g|g
 · exact result 4 (by simp) (by omega) h g
 rcases le_total p (edge 6 u) with r|r
 · exact result 5 (by simp) (by omega) g r
 have right:53213*n+437000 ≤ 200000*k:=by
  have e:53213*(n:ℝ)+437000 ≤ 200000*k:=by
   norm_num [edge,u,p] at r
   field_simp at r
   linarith only [r]
  exact_mod_cast e
 exact result 6 (by simp) (by omega) r hi
end PlaneBound.Region
namespace PlaneBound
section
open Finset Part06.MarkTrace
variable {n k r i : ℕ}
def factors(u h:ℝ)(j:ℕ):=∏a∈range j,(u-a*h)
lemma shifted_factors {u j:ℕ}(hu:j≤ u)(h:ℝ):
  factors (u*h) h j= (u.descFactorial j:ℝ)*h^j:=by
 induction j with
 | zero=> simp[factors]
 | succ j ih=>
  rw[factors,prod_range_succ,← factors,ih (by omega),Nat.descFactorial_succ,
   Nat.cast_mul,Nat.cast_sub (by omega),pow_succ]
  ring
lemma desc_identity (hr:r ≤ k) (hn:2*k+2 ≤ n) (hi:i ≤ r):
  (n-r).choose (k-i) * n.descFactorial r=
  n.choose k * k.descFactorial i * (n-k).descFactorial (r-i):=by
 have x:=Nat.choose_mul_factorial_mul_factorial (n:=n) (k:=k) (by omega)
 have y:=Nat.choose_mul_factorial_mul_factorial (n:=n-r) (k:=k-i) (by omega)
 have q:=Nat.factorial_mul_descFactorial (n:=n) (k:=r) (by omega)
 have z:=Nat.factorial_mul_descFactorial (n:=k) (k:=i) (by omega)
 have a:=Nat.factorial_mul_descFactorial (n:=n-k) (k:=r-i) (by omega)
 rw [show n-k-(r-i)=n-r-(k-i) by omega] at a
 apply Nat.eq_of_mul_eq_mul_right
  (Nat.mul_pos (Nat.factorial_pos (k-i)) (Nat.factorial_pos (n-r-(k-i))))
 calc
  _= (n-r).choose (k-i)*(k-i).factorial*(n-r-(k-i)).factorial*n.descFactorial r:=by ring
  _=n.factorial:=by rw [y,q]
  _=n.choose k*((k-i).factorial*k.descFactorial i)*
    ((n-r-(k-i)).factorial*(n-k).descFactorial (r-i)):=by rw [z,a,x]
  _=_:=by ring
theorem probabilities (hk:4 ≤ k) (hr:r ≤ k) (hn:2*k+2 ≤ n) (hi:i ≤ r)
  {h p:ℝ} (hh:h=1/(n:ℝ)) (hp:p=(k:ℝ)/n):
  probability n k r i= (r.choose i:ℝ)*factors p h i*factors (1-p) h (r-i) / factors 1 h r:=by
 have hn0:0<(n:ℝ):=by exact_mod_cast (show 0< n by omega)
 have h0:0 < h:=by rw [hh];positivity
 have hk0:0<(n.choose k:ℝ):=by exact_mod_cast Nat.choose_pos (show k≤ n by omega)
 have hr0:0<(n.descFactorial r:ℝ):=by
  exact_mod_cast Nat.descFactorial_pos.mpr (show r≤ n by omega)
 have a:p=(k:ℝ)*h:=by rw [hh,hp];ring
 have b:1-p=((n-k:ℕ):ℝ)*h:=by rw [hh,hp,Nat.cast_sub (by omega)];field_simp
 have c:factors 1 h r= (n.descFactorial r:ℝ)*h^r:=by
  have eq:(n:ℝ)*h=1:=by rw [hh];field_simp
  simpa only [eq] using shifted_factors (show r≤ n by omega) h
 rw [probability,c,b,a,shifted_factors (by omega),shifted_factors (by omega)]
 rw [div_eq_div_iff hk0.ne' (mul_pos hr0 (pow_pos h0 _)).ne']
 have d:=congrArg (Nat.cast (R:=ℝ)) (desc_identity hr hn hi)
 push_cast only [Nat.cast_mul] at d
 have e:h^i*h^(r-i)=h^r:=by rw [←pow_add,Nat.add_sub_of_le hi]
 calc
  _= (r.choose i:ℝ)*(((n-r).choose (k-i):ℝ)*n.descFactorial r)*h^r:=by ring
  _=_:=by rw [d,←e];ring
def pp(h p:ℝ):=(1-(1-2*p)^2)/(1-h)
def qq(h p:ℝ):=pp h p*((1-2*h)^2-(1-2*p)^2)/((1-2*h)*(1-3*h))
theorem pq (hk:4 ≤ k) (hn:2*k+2 ≤ n):
  P n k 0=1 ∧ P n k 1=pp (1/n) (k/n) ∧ P n k 2=qq (1/n) (k/n):=by
 have t:P n k 0=1:=by
  have w: (n.choose k:ℝ) ≠ 0:=by exact_mod_cast (Nat.choose_pos (by omega:k ≤ n)).ne'
  simp [P,Part06.SliceMoments.pc,w]
 have u:8 ≤ (n:ℝ):=by exact_mod_cast (show 8≤ n by omega)
 have a:0 < (n:ℝ):=by linarith
 have b:0 < (n:ℝ)-1:=by linarith
 have c:0 < (n:ℝ)-2:=by linarith
 have d:0 < (n:ℝ)-3:=by linarith
 have v:P n k 1=pp (1/n) (k/n):=by
  have e:=core_step hk (show k+3 ≤ n by omega) (by omega) (show 0 ≤ 3 by decide)
  norm_num [t] at e
  unfold pp
  have q:1-(1:ℝ)/n= (n-1:ℝ)/n:=by field_simp
  rw [q]
  field_simp
  linear_combination e
 refine ⟨t,v,?_⟩
 have e:=core_step hk (show k+3 ≤ n by omega) (by omega) (show 1 ≤ 3 by decide)
 norm_num at e
 unfold qq
 rw [← v,show 1-2*((1:ℝ)/n)=(n-2:ℝ)/n by field_simp,
  show 1-3*((1:ℝ)/n)=(n-3:ℝ)/n by field_simp]
 field_simp
 linear_combination e
def nn(r l:ℝ):=(r+l)/(r*l)
def hh(r l:ℝ):=(l-1)/(r+l-2)
def ee(r l:ℝ):=(r-1)*(r+l)^2*(l-1)/(r*l*(r+l-2)*(r+l-1))
def arg(r l q:ℝ):=(r+l-2)*(r+l-1)*q/((r-1)*(l-1)*(r+l))
lemma simple_norm {r l:ℝ}(hr:2≤ r)(hl:2≤ l)
  (p q b c e f g:ℝ):
  let y:=arg r l q
  let u:=nn r l
  Row.simple r l p q b c e f g=
   u*(b+l/(r+l)*e)*p^2+ee r l*f*p*y+ee r l*(c+hh r l*g)*y^2:=by
 have a:0< r:=by linarith
 have b0:0< l:=by linarith
 have c0:0< r-1:=by linarith
 have d0:0< l-1:=by linarith
 have e0:0< r+l-1:=by linarith
 have f0:0< r+l-2:=by linarith
 have t:Row.rnorm r l q=ee r l*hh r l*(arg r l q)^2:=by
  unfold Row.rnorm Row.dint Row.eout ee hh arg
  field_simp;ring
 have v:Row.rnorm l r q=ee r l*(1-hh r l)*(arg r l q)^2:=by
  unfold Row.rnorm Row.dint Row.eout ee hh arg
  field_simp;ring
 have u:Row.rcoef r l p q=ee r l*p*arg r l q:=by
  unfold Row.rcoef ee arg
  field_simp;ring
 have j:Row.unorm r p=nn r l*(l/(r+l))*p^2:=by unfold Row.unorm nn;field_simp
 have w:Row.unorm r p+Row.unorm l (-p)=nn r l*p^2:=by
  unfold Row.unorm nn
  field_simp;ring
 rw[Row.simple,w,j,t,v,u]
 dsimp only
 ring
end
end PlaneBound
namespace PlaneBound
section
open Finset Part09.MarkTrace.Short
def flatten (d:ℕ) (U G L:ℕ → ℕ → ℝ) (w:ℕ → ℝ) (z:ℝ) (r i j:ℕ):=
 ∑ l ∈ range (r+1),w l * ((U (i/d) (j/d) - z*G l (i/d)*G l (j/d)) * L l (i%d) * L l (j%d))
lemma flattened (d:ℕ) (U G L:ℕ → ℕ → ℝ)
  (w:ℕ → ℝ) (z:ℝ) (r:ℕ)
  (h:PS (3*d) (flatten d U G L w z r))
  (x:Fin 3 → ℝ) (y:Fin d → ℝ):
  0 ≤ ∑ i ∈ range (r+1),w i *
   (eval2 (fun j l=> U j.val l.val) x - z*(eval1 (fun j=> G i j.val) x)^2) *
   (eval1 (fun j=> L i j.val) y)^2:=by
 refine mode_bound (range (r+1)) w (fun i (j:Fin 3)=> G i j.val)
  (fun i (j:Fin d)=> L i j.val) (fun (j l:Fin 3)=> U j.val l.val) z ?_ x y
 intro t
 let E:Fin 3 × Fin d ≃ Fin (3*d):=finProdFinEquiv
 have a:=h (fun i=> t (E.symm i))
 rw [←Equiv.sum_comp E] at a
 refine a.trans_eq (sum_congr rfl ?_)
 intro i _
 rw [←Equiv.sum_comp E]
 apply sum_congr rfl
 intro j _
 have q (i j:Fin 3 × Fin d):
   flatten d U G L w z r (E i).val (E j).val=
   mode (range (r+1)) w (fun i (j:Fin 3)=> G i j.val) (fun i (j:Fin d)=> L i j.val)
    (fun (j l:Fin 3)=> U j.val l.val) z (E.symm (E i)) (E.symm (E j)):=rfl
 rw [q,E.symm_apply_apply,E.symm_apply_apply]
def side(f:ℕ→ℝ)(i j:ℕ):=if j=0 then(1:ℝ)else f i
lemma mixed1 (U G:ℕ→ℕ→ℝ)(r:ℕ)(y w:ℕ→ℝ)(z:ℝ)
  (h:PS 6 (flatten 2 U G (side y) w z r))
  (v:Fin 3→ℝ)(a b:ℝ):
  0≤∑i∈range (r+1),w i*
   (eval2 (fun j l=> U j.val l.val) v-z*(eval1 (fun j=> G i j.val) v)^2)*
   (a+b*y i)^2:=by
 have q (i):eval1 (fun j:Fin 2=> side y i j.val) ![a,b]=a+b*y i:=by
  simp[eval1,side,Fin.sum_univ_two,mul_comm]
 simpa only[q] using flattened 2 U G (side y) w z r h v ![a,b]
lemma mixed2 (U G:ℕ→ℕ→ℝ)(r:ℕ)(y w:ℕ→ℝ)(z:ℝ)
  (h:PS 3 (flatten 1 U G (side y) w z r))
  (v:Fin 3→ℝ):
  0≤∑i∈range (r+1),w i*
   (eval2 (fun j l=> U j.val l.val) v-z*(eval1 (fun j=> G i j.val) v)^2):=by
 have q (i):eval1 (fun j:Fin 1=> side y i j.val) ![(1:ℝ)]=1:=by
  simp[eval1,side,Fin.sum_univ_one]
 simpa only[q,one_pow,mul_one] using flattened 1 U G (side y) w z r h v ![(1:ℝ)]
end
end PlaneBound
namespace PlaneBound
open Finset Transfer
structure Rows(A:Type)where
 h:A
 p:A
 P:A
 Q:A
 H:A
 E:A
 N:A
 y:ℕ→ A
 z:ℕ→ A
 w:ℕ→ A
variable {A : Type} [Calc A]
def mulD (u h:A):ℕ→ A
 | 0=> 1
 | i+1=> mulD u h i* (u-Calc.nat i*h)
def freq (r:ℕ)(h p:A)(i:ℕ):=
 Calc.nat (r.choose i)*mulD p h i*mulD (1-p) h (r-i)/mulD 1 h r
def rows(k:ℕ)(h p:A):Rows A:=
 let r:A:=Calc.nat k
 let m:=1-2*p
 let l:=1-r*h
 let N:=1/(r*l)
 let P:=(1-m^2)/(1-h)
 let Q:=P*((1-2*h)^2-m^2)/((1-2*h)*(1-3*h))
 let H:=(l-h)/(1-2*h)
 let E:=(r-1)*N*H/(1-h)
 let y:=fun i=>2*(Calc.nat i-r*p)
 let z:=fun i=> N*y i*(y i-2*m*(1-2*r*h)/(1-2*h))-P
 ⟨h,p,P,Q,H,E,N,y,z,freq k h p⟩
def accum (f:ℕ→ A):ℕ→ A
 | 0=> 0
 | i+1=> accum f i+f i
section
lemma real_nat(i:ℕ):(Calc.nat i:ℝ)=(i:ℝ):=rfl
lemma cz:@OfNat.ofNat ℝ 0 (instOfNatOfCalc 0)=0:=Nat.cast_zero
lemma co:@OfNat.ofNat ℝ 1 (instOfNatOfCalc 1)=1:=Nat.cast_one
lemma real_mulD(u h:ℝ)(j:ℕ):mulD u h j=factors u h j:=by
 induction j with
 |zero=> simp[mulD,factors,co]
 |succ j ih=>
  simp only[mulD,ih,factors,prod_range_succ,real_nat]
lemma real_acc(f:ℕ→ℝ)(j:ℕ):accum f j=∑i∈range j,f i:=by
 induction j with
 |zero=> simp[accum,cz]
 |succ j ih=> rw[accum,ih,sum_range_succ]
def scaled(r l k:ℝ):=
 let p:=k/(r+l)
 (1-2*p)*(l-r)/(r+l-2)
set_option maxHeartbeats 1300000 in
lemma eval_raw {r l:ℝ} (hr:2 ≤ r) (hl:2 ≤ l)
  (k p q a i:ℝ):
  let y:=2*(i-r*(k/(r+l)))
  let z:=nn r l*y*(y-2*scaled r l k) - pp (1/(r+l)) (k/(r+l))
  Row.raw r l p q a i (k-i)=a + 3/5*nn r l*y*p + z*arg r l q:=by
 have a0:0 < r:=by linarith
 have b0:0 < l:=by linarith
 have c0:0 < r-1:=by linarith
 have d0:0 < l-1:=by linarith
 have e0:0 < r+l-1:=by linarith
 have f0:0 < r+l-2:=by linarith
 dsimp only
 unfold Row.raw Row.rscore Row.dint Row.eout arg nn scaled pp
 rw [show 1-1/(r+l)=(r+l-1)/(r+l) by field_simp]
 field_simp
 ring
structure Physical (n k r:ℕ)(D:Rows ℝ):Prop where
 hk:4≤ k
 hn:2*k+2≤ n
 hr:3≤ r
 hu:r≤ k
 h:D.h=1/n
 p:D.p= (k:ℝ)/n
 P:D.P=Part06.MarkTrace.P n k 1
 Q:D.Q=Part06.MarkTrace.P n k 2
 H:D.H=hh r (n-r:ℕ)
 N:D.N=nn r (n-r:ℕ)
 E:D.E=ee r (n-r:ℕ)
 l:1-(r:ℝ)*D.h= ((n-r:ℕ):ℝ)/((r:ℝ)+(n-r:ℕ))
 y:∀i:ℕ,D.y i=2*((i:ℝ)-(r:ℝ)*D.p)
 w:∀i≤ r,D.w i=probability n k r i
 val:∀a p q (i:ℕ),Row.raw r (n-r:ℕ) p q a i ((k:ℝ)-i)=
  a+3/5*D.N*D.y i*p+D.z i*arg r (n-r:ℕ) q
variable {n k r : ℕ}
theorem physical (hk:4 ≤ k) (hn:2*k+2 ≤ n) (hr:3 ≤ r) (hu:r ≤ k):
    Physical n k r (rows r (1/n:ℝ) ((k:ℝ)/n)):=by
  obtain ⟨_,hp,hq⟩:=pq hk hn
  let l:ℝ:= (n-r:ℕ)
  have a:2 ≤ (r:ℝ):=by exact_mod_cast (show 2 ≤ r by omega)
  have b:2 ≤ l:=by unfold l;exact_mod_cast (show 2 ≤ n-r by omega)
  have e: (r:ℝ)+l=n:=by unfold l;exact_mod_cast (show r+(n-r)=n by omega)
  have n0:0 < (n:ℝ):=by linarith
  have n1:0 < (n:ℝ)-1:=by linarith
  have n2:0 < (n:ℝ)-2:=by linarith
  have l0:0 < l:=by linarith
  have r0:0 < (r:ℝ):=by linarith
  have k0:1-(r:ℝ)*(1/n)=l/n:=by field_simp;linarith
  have k1:1-(1:ℝ)/n=(n-1:ℝ)/n:=by field_simp
  have k2:1-2*((1:ℝ)/n)=(n-2:ℝ)/n:=by field_simp
  have z:1-2*(r:ℝ)*(1/n)=(l-r:ℝ)/n:=by field_simp;linarith
  have qn:1/((r:ℝ)*(1-r*(1/(n:ℝ))))=nn r l:=by
    rw [k0,nn,e];field_simp
  have qh: (1-(r:ℝ)*(1/n)-1/n)/(1-2*(1/n))=hh r l:=by
    rw [k0,k2,hh,e];field_simp
  have qo: (1-2*((k:ℝ)/n))*(1-2*r*(1/n))/(1-2*(1/n))=scaled r l k:=by
    rw [z,k2,scaled,e];field_simp
  refine ⟨hk,hn,hr,hu,rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [rows,co,real_nat]
  · exact hp.symm
  · exact hq.symm
  · exact qh
  · exact qn
  · change ((r:ℝ)-1)*(1/((r:ℝ)*(1-r*(1/(n:ℝ))))) *
      ((1-r*(1/n)-1/n)/(1-2*(1/n))) / (1-1/n)=ee r l
    rw [qn,qh,nn,hh,ee,e,k1]
    field_simp
  · change 1-(r:ℝ)*(1/n)=l/((r:ℝ)+l)
    rw [e];exact k0
  · intro i;trivial
  · intro i hi
    exact (show freq r (1/n:ℝ) ((k:ℝ)/n) i=_ by
      simp only [freq,real_mulD,real_nat,co]
      exact (probabilities hk hu hn hi rfl rfl).symm)
  · intro u p q i
    let y:=2*((i:ℝ)-r*((k:ℝ)/n))
    change Row.raw r l p q u i ((k:ℝ)-i)=
      u+3/5*(1/((r:ℝ)*(1-r*(1/(n:ℝ)))))*y*p+
      (1/((r:ℝ)*(1-r*(1/(n:ℝ))))*y*(y-2*(1-2*((k:ℝ)/n))*(1-2*r*(1/n))/(1-2*(1/n))) -
        pp (1/n) ((k:ℝ)/n))*arg r l q
    rw [qn,show 2*(1-2*((k:ℝ)/n))*(1-2*r*(1/n))/(1-2*(1/n))=
      2*scaled r l k by rw [←qo];ring]
    have v:=eval_raw a b k p q u i
    rw [e] at v
    exact v
end
end PlaneBound
namespace PlaneBound
open Finset Transfer Part06.MarkTrace Part09.MarkTrace.Short
variable {A : Type} [Calc A]
def fees(W:ℕ→ℝ)(L t:ℝ):Rule:=
 ⟨W 122,W 123,W 124,W 125,W 126,W 127,W 128,W 129,L,t⟩
def floorB(D:Rows A)(W:ℕ→ A):=W 123-W 129*D.P*(3/5)^2
def floorC(D:Rows A)(W:ℕ→ A):=W 124-2*W 129*D.Q
def leftTest(r:ℕ)(D:Rows A)(W:ℕ→ A)(i j:ℕ):=
 let c:=floorC D W
 if i≠j then W 127/2
 else if i=0 then floorB D W+W 126
 else 2*(c+W 128)/(Calc.nat r-2)+(2*c+W 128)*D.h/(1-Calc.nat r*D.h)
def rightTest(r:ℕ)(D:Rows A)(W:ℕ→ A)(i j:ℕ):=
 let c:=floorC D W
 if i≠j then W 127/2
 else if i=0 then floorB D W
 else 2*c*D.h/(1-Calc.nat r*D.h-2*D.h)+(2*c+W 128)/Calc.nat r
def chord(t:A):=1/t^2-4/(1+t)^2
def credit(t:A):=(1-t)^2/(t*(1+t))+t*chord t
def mat(r:ℕ)(D:Rows A)(W:ℕ→ A)(t:A)(i j:ℕ):=
 let k:=(credit t-1)*W 129
 if i=j then
  if i=0 then W 122+k*(4/25)^2
  else if i=1 then D.N*(W 123+(1-Calc.nat r*D.h)*W 126+k*D.P*(3/5)^2)
  else D.E*(W 124+D.H*W 128+k*2*D.Q)
 else if i+j=1 then W 125/2
  else if i+j=3 then D.E*W 127/2
  else 0
def signal(D:Rows A)(i j:ℕ):=
 if j=0 then 4/25 else if j=1 then 3/5*D.N*D.y i else D.z i
def pair(D:Rows A)(i j:ℕ):=
 if j=0 then(1:A)else D.y i
def mixedCoef(D:Rows A)(r:ℕ)(a b i:ℕ):=
 let u:A:=Calc.nat i
 let v:=Calc.nat r-u
 let z:=D.p-D.h*u
 let w:=1-D.p-D.h*v
 let x:=if a=0 then 1 else if a=1 then u*v else u*v*(u-1)*(v-1)
 let y:=if b=0 then 1 else if b=1 then z*w
  else z*w*((D.p-D.h*(u+1))*(1-D.p-D.h*(v+1)))
 D.w i*x*y
def core (r d a b:ℕ) (D:Rows A) (W:ℕ → A) (L t:A) (i j:ℕ):=
 let β:=chord t*W 129/L
 accum (fun l=> mixedCoef D r a b l *
  ((mat r D W t (i/d) (j/d) - β*signal D l (i/d)*signal D l (j/d)) *
   pair D l (i%d) * pair D l (j%d))) (r+1)
section
variable {n k r : ℕ} {D : Rows ℝ} {W : ℕ → ℝ} {L t : ℝ}
lemma chord_eq(ht:0< t):chord t=slope t:=by
 simp only[slope,chord,co]
 field_simp
 ring
lemma credit_eq(ht:0< t):credit t=intercept t:=by
 simp only[credit,chord_eq ht,co,intercept]
lemma flatten_eq (r d a b:ℕ) (D:Rows ℝ) (W:ℕ → ℝ) (L t:ℝ):
  core r d a b D W L t=
   flatten d (mat r D W t) (signal D) (side D.y) (mixedCoef D r a b) (chord t*W 129/L) r:=by
 ext i j
 simp only [core,real_acc,flatten,pair,side,co]
lemma two_eval {M:ℕ→ℕ→ℝ}(h:PS 2 M)(x y:ℝ):
  0≤ M 0 0*x*x+M 0 1*x*y+(M 1 0*y*x+M 1 1*y*y):=by
 simpa[Fin.sum_univ_two] using h ![x,y]
theorem Physical.small (p:Physical n k r D) (W:ℕ → ℝ) (L t:ℝ)
    (hc:0 ≤ floorC D W) (hg:0 ≤ 2*floorC D W + W 128)
    (hs:4 ≤ r → 0 ≤ floorC D W + W 128)
    (hl:PS 2 (leftTest r D W)) (hr:PS 2 (rightTest r D W)):
    Two n r ((fees W L t).b₁ n k) ((fees W L t).c₁ n k) (W 126) (W 127) (W 128):=by
  have hn:=p.hn
  have h₀:=p.hr
  have hu:=p.hu
  have v:8 ≤ (n:ℝ):=by exact_mod_cast (show 8 ≤ n by omega)
  have n0:0 < (n:ℝ):=by linarith
  have rho (m:ℕ) (hm:m ≤ 2):
      D.h/(1-r*D.h-m*D.h)=1/((n-r-m:ℕ):ℝ):=by
    have q:0 < (n:ℝ)-r-m:=by
      have e: (r:ℝ)+m < n:=by exact_mod_cast (show r+m< n by omega)
      linarith
    rw [p.h,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    rw [show 1-r*(1/(n:ℝ))-m*(1/n)= ((n:ℝ)-r-m)/n by field_simp]
    field_simp
  have z:=rho 0 (by decide)
  have y:=rho 2 (by decide)
  norm_num at z y
  have c: (fees W L t).c₁ n k=floorC D W:=by simp only [fees,Rule.c₁,floorC,p.Q]
  have d: (fees W L t).b₁ n k=floorB D W:=by simp only [fees,Rule.b₁,floorB,p.P]
  rw [c,d]
  refine ⟨or_iff_not_imp_left.mpr (fun he=> hs (by omega)),hc,hg,?_,?_⟩
  · intro X Y
    have j:=two_eval hl X Y
    simp only [leftTest,co,cz,real_nat] at j
    norm_num at j
    rw [Nat.cast_sub (show 2 ≤ r by omega),Nat.cast_ofNat]
    erw [mul_div_assoc _ D.h,z] at j
    exact j.trans_eq (by ring)
  · intro X Y
    have j:=two_eval hr X Y
    simp only [rightTest,co,cz,real_nat] at j
    norm_num at j
    erw [mul_div_assoc _ D.h,y] at j
    exact j.trans_eq (by ring)
end
end PlaneBound
namespace PlaneBound.Feed
open Finset Part06 Part06.MarkTrace Part06.SliceGap Transfer
variable {A : Type} [Calc A]
def square(D:Rows A)(c u:A):=c*c+D.P*u*u/D.N+2*D.Q*D.E
def price (r:ℕ) (D:Rows A) (c u:A):=
 accum (fun i=> D.w i * (c+u*D.y i + D.z i)^4) (r+1) / square D c u ^ 2
def alpha(r:ℕ)(c u:A):=Calc.nat r*u*(4/15)/c
def beta(r:ℕ)(D:Rows A)(u:A):=
 D.N*(Calc.nat r-(1-2*Calc.nat r*D.h)/(1-2*D.h))*(3/5)/u
def mixing(s:ℕ)(v:A):=if s=3 then v*v*(3-2*v)else v
def rated (s:ℕ)(D F:Rows A)(c u e v a:A):=
 (1-a)*price s D c u+a*price (s+1) F e v
open Part09.MarkTrace.Short
def offer (s:ℕ) (h p v:Jet) (X Y:Jet × Jet):Box:=
 rated s (rows s (wrap h) (wrap p)) (rows (s+1) (wrap h) (wrap p))
  (wrap X.1.cut) (wrap X.2.cut) (wrap Y.1.cut) (wrap Y.2.cut)
  (mixing s (wrap v))
def regular (s:ℕ) (h p v:Jet) (X Y:Jet × Jet):Bool:=
 Pair.positive 0 (offer s h p v X Y) &&
 Pair.positive 0 (square (rows s (wrap h) (wrap p)) (wrap X.1.cut) (wrap X.2.cut)) &&
 Pair.positive 0 (square (rows (s+1) (wrap h) (wrap p)) (wrap Y.1.cut) (wrap Y.2.cut))
def tight (m code:ℕ)(B:ℕ→ℕ→ Box):Bool:=
 Cert.forallBelow m (fun i=> Cert.forallBelow m (fun j=>(B i j).ok))&&
 Cert.ps code m (fun i j=>(B i j).j)
def passes (r:ℕ) (D:Rows Box) (W:ℕ → Box) (L t:Box) (code:ℕ → ℕ):=
 Pair.positive 0 t && Pair.positive 0 (1-t) &&
 Pair.positive (code 130) (W 129) &&
 Pair.positive (code 131) (floorC D W) &&
 Pair.positive (code 132) (2*floorC D W + W 128) &&
 (r < 4 || Pair.positive (code 133) (floorC D W + W 128)) &&
 tight 2 (code 134) (leftTest r D W) && tight 2 (code 135) (rightTest r D W) &&
 tight 6 (code 136) (core r 2 1 0 D W L t) &&
 tight 6 (code 137) (core r 2 0 1 D W L t) &&
 (r < 4 || tight 3 (code 138) (core r 1 2 0 D W L t)) &&
 tight 3 (code 139) (core r 1 1 1 D W L t) &&
 tight 3 (code 140) (core r 1 0 2 D W L t)
def live (r:ℕ) (h p L t:Jet) (W:ℕ → Jet) (code:ℕ → ℕ):Bool:=
 passes r (rows r (wrap h) (wrap p)) (fun i=> wrap (W i).cut) (wrap L) (wrap t.cut) code
end PlaneBound.Feed
namespace PlaneBound.Feed
open Part09.MarkTrace.Short
abbrev Six:=ℝ×ℝ×ℝ×ℝ×ℝ×ℝ
def Shares(x y:ℝ)(z:Mask)(m:Six):Prop:=
 z.1.Valid x y m.1∧ z.2.1.Valid x y m.2.1∧ z.2.2.1.Valid x y m.2.2.1∧
 z.2.2.2.1.Valid x y m.2.2.2.1∧ z.2.2.2.2.1.Valid x y m.2.2.2.2.1∧
 z.2.2.2.2.2.Valid x y m.2.2.2.2.2
def common(s:ℕ)(u:ℝ):Six:=
 if s=3 then
  let θ:=(37-36*u)/1000
  let b:=(-55+120*u+60*u*u)/1000
  let δ:=(76-44*u)/1000
  let γ:=(22+78*u)/1000
  let ξ:=(156+161*u)/10000
  (b,θ,ξ+θ*δ,ξ,γ,δ)
 else
  let t:=(68-21*u)/(100*s)*(42/100)
  let θ:=if s=6 then t*(1-u/8)else t
  (1/4,θ,θ/100,θ/100,0,0)
def snap(z:Mask):Mask:=
 (z.1.cut,z.2.1.cut,z.2.2.1.cut,z.2.2.2.1.cut,z.2.2.2.2.1.cut,z.2.2.2.2.2.cut)
def atCenter(z:Mask):Six:=
 (z.1.value 0 0,z.2.1.value 0 0,z.2.2.1.value 0 0,z.2.2.2.1.value 0 0,
  z.2.2.2.2.1.value 0 0,z.2.2.2.2.2.value 0 0)
lemma atCenter_ok (z:Mask):Shares 0 0 (snap z) (atCenter z):=
 ⟨Jet.valid_cut _ 0 0,Jet.valid_cut _ 0 0,Jet.valid_cut _ 0 0,
  Jet.valid_cut _ 0 0,Jet.valid_cut _ 0 0,Jet.valid_cut _ 0 0⟩
end PlaneBound.Feed
end
section
namespace PlaneBound.Feed
open Part09.MarkTrace.Short
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4800 in
lemma shared (s:ℕ) (hs:3 ≤ s) {x y u:ℝ} {U:Jet}
    (hx:|x| ≤ 1) (hy:|y| ≤ 1) (hv:U.Valid x y u):
    Shares x y (mask s U) (common s u):=by
  let w (k:ℕ):=(Jet.valid_nat k x y).mul hv hx hy
  unfold mask common
  split <;> dsimp only [Shares]
  · have a:=((Jet.valid_nat 37 x y).sub (w 36)).tinyDiv hx hy (d:=1000) (by decide)
    have b:=(((Jet.valid_nat 55 x y).neg.add (w 120)).add ((w 60).mul hv hx hy)).tinyDiv hx hy
      (d:=1000) (by decide)
    have c:=((Jet.valid_nat 76 x y).sub (w 44)).tinyDiv hx hy (d:=1000) (by decide)
    have d:=((Jet.valid_nat 22 x y).add (w 78)).tinyDiv hx hy (d:=1000) (by decide)
    have e:=((Jet.valid_nat 156 x y).add (w 161)).tinyDiv hx hy (d:=10000) (by decide)
    push_cast at a b c d e
    exact ⟨b,a,e.add (a.mul c hx hy),e,d,c⟩
  · have p:=((Jet.valid_nat 68 x y).sub (w 21)).tinyDiv hx hy (d:=100*s) (by omega)
    have q:=Jet.valid_rat 42 hx hy (d:=100) (by decide)
    have g:=Jet.valid_rat 1 hx hy (d:=4) (by decide)
    have z:=hv.tinyDiv hx hy (d:=8) (by decide)
    push_cast at p q g z
    have a: (if s=6 then ((68-21*U).tinyDiv (100*s)*Jet.rat 42 100)*(1-U.tinyDiv 8)
             else (68-21*U).tinyDiv (100*s)*Jet.rat 42 100).Valid x y
        (if s=6 then ((68-21*u)/(100*s)*(42/100))*(1-u/8)
         else ((68-21*u)/(100*s)*(42/100))):=by
      split
      · exact (p.mul q hx hy).mul ((Jet.valid_one x y).sub z) hx hy
      · exact p.mul q hx hy
    have e:=a.tinyDiv hx hy (d:=100) (by decide)
    push_cast at e
    exact ⟨g,a,e,e,Jet.valid_zero x y,Jet.valid_zero x y⟩
end PlaneBound.Feed
end
section
namespace Part09.MarkTrace.Short.Cert.Schur
open Finset
variable {m r:ℕ} {A:Grid ℝ} {B:Grid Jet} {x y:ℝ}
def flip(r i:ℕ):=if i=0 then r else if i=r then 0 else i
def front {T:Type} (r:ℕ) (A:Grid T):Grid T:=fun i j=> A (flip r i) (flip r j)
lemma index_lt(hr:r< m+1){i:ℕ}(hi:i< m+1):flip r i< m+1:=by
 unfold flip
 split_ifs<;> omega
lemma revert_ps (hr:r < m+1) (p:PS (m+1) (front r A)):PS (m+1) A:=by
  intro v
  let e:Equiv.Perm (Fin (m+1)):=Equiv.swap 0 ⟨r,hr⟩
  have he (i:Fin (m+1)):(e i).val=flip r i.val:=by
    by_cases a:i=0
    · subst i
      simp [e,flip]
    have ne:i.val ≠ 0:=fun h=> a (Fin.ext h)
    by_cases b:i= ⟨r,hr⟩
    · subst i
      simp [e,flip,ne]
    have nr:i.val ≠ r:=fun h=> b (Fin.ext h)
    simp [e,Equiv.swap_apply_def,flip,a,b,ne,nr]
  have h (i j:Fin (m+1)):front r A i j=A (e i).val (e j).val:=by
    rw [he,he];rfl
  have b:=p (fun i=> v (e i))
  simp only [h] at b
  rw [← Equiv.sum_comp e (fun i:Fin (m+1)=> ∑ j,A i.val j.val * v i * v j)]
  refine b.trans_eq (sum_congr rfl fun i _=> ?_)
  exact Equiv.sum_comp e (fun j=> A (e i).val j.val * v (e i) * v j)
def nextBlock {T:Type} [Mul T] [Sub T] [Inv T] (divided:Bool) (A:Grid T):Grid T:=
 if divided then fun i j=> A (i+1) (j+1)-A 0 (i+1)*(A 0 (j+1)*(A 0 0)⁻¹)
 else fun i j=> A 0 0*A (i+1) (j+1)-A 0 (i+1)*A 0 (j+1)
lemma next_sym (h:Sym (m+1) A) (b:Bool):Sym m (nextBlock b A):=by
 intro i hi j hj
 have e:=h (i+1) (by omega) (j+1) (by omega)
 cases b <;> simp only [nextBlock,Bool.false_eq_true,if_false,if_true,e] <;> ring
lemma next_encloses (hx:|x| ≤ 1) (hy:|y| ≤ 1) (h:Encloses (m+1) B x y A)
  (hp:(B 0 0).pos=true) (b:Bool):
  Encloses m (nextBlock b B) x y (nextBlock b A):=by
 cases b <;> simp only [nextBlock,Bool.false_eq_true,if_false,if_true] <;>
  intro i hi j hj <;>
  have a:=h 0 (Nat.succ_pos _) 0 (Nat.succ_pos _)
 all_goals
  have v:=h 0 (Nat.succ_pos _) (i+1) (by omega)
  have w:=h 0 (Nat.succ_pos _) (j+1) (by omega)
  have c:=h (i+1) (by omega) (j+1) (by omega)
 · exact (a.mul c hx hy).sub (v.mul w hx hy)
 · exact c.sub (v.mul (w.mul (a.reciprocal hx hy (Jet.pos_margin hp)) hx hy) hx hy)
lemma step_ps (h:Sym (m+1) A) (hp:0 < A 0 0)
  {d:Bool} (p:PS m (nextBlock d A)):PS (m+1) A:=by
 have cleared:PS m (nextBlock false A):=by
  cases d with
  | false=> exact p
  | true=>
   have same (i j:ℕ):nextBlock false A i j=A 0 0 * nextBlock true A i j:=by
    simp only [nextBlock,Bool.false_eq_true,if_false,if_true]
    field_simp
   intro v
   simp only [same,mul_assoc,←mul_sum]
   apply mul_nonneg hp.le
   simpa only [mul_assoc] using p v
 intro v
 let a:=A 0 0
 let b:=fun i:Fin m=> A 0 (i.val+1)*v i.succ
 let t:=fun i j:Fin m=> A (i.val+1) (j.val+1)*v i.succ*v j.succ
 have q:quad A v=
   a*v 0*v 0 + v 0*(∑ i,b i) + (∑ i,b i)*v 0 + ∑ i,∑ j,t i j:=by
  simp only [quad,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,sum_add_distrib,← add_assoc]
  have r (i:Fin m):A (i.val+1) 0=A 0 (i.val+1):=h _ (by omega) _ (by omega)
  simp only [r,a,b,t,mul_sum,sum_mul]
  have same (i:Fin m):A 0 (i.val+1)*v 0*v i.succ=
    v 0*(A 0 (i.val+1)*v i.succ):=by ring
  simp only [same]
  ring
 have u:quad (nextBlock false A) (fun i:Fin m=> v i.succ)=
   a*(∑ i,∑ j,t i j) - (∑ i,b i)*(∑ i,b i):=by
  unfold quad
  rw [sum_mul,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _=> ?_
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _=> ?_
  simp only [a,b,t,nextBlock,Bool.false_eq_true,if_false]
  ring
 have c:0 ≤ quad (nextBlock false A) (fun i:Fin m=> v i.succ):=cleared _
 rw [u] at c
 change 0 ≤ quad A v
 rw [q]
 apply nonneg_of_mul_nonneg_right _ (show 0 < a from hp)
 linarith only [sq_nonneg (a*v 0+∑ i,b i),c]
def test:ℕ → ℕ → Grid Jet → Bool
 | 0,_,_=> true
 | m+1,c,B=>
  if c<1024 then Twin.compact c (m+1) B
  else
   let r:=c%8
   let T:=front r B
   decide (r < m+1) && (T 0 0).pos && test m ((c-1024)/16) (nextBlock (c/8%2==1) T)
theorem sound (hx:|x| ≤ 1) (hy:|y| ≤ 1)
    {c:ℕ} (h:Encloses m B x y A) (sym:Sym m A) (ok:test m c B=true):PS m A:=by
  induction m generalizing A B c with
  | zero=> intro z;simp
  | succ m ih=>
    rw [test] at ok
    split at ok
    · rw [Twin.compact_eq] at ok
      exact ps_spec hx hy h sym ok
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨hr,hp⟩,ht⟩:=ok
      have e:Encloses (m+1) (front (c%8) B) x y (front (c%8) A):=
        fun _ hi _ hj=> h _ (index_lt hr hi) _ (index_lt hr hj)
      have sy:Sym (m+1) (front (c%8) A):=
        fun _ hi _ hj=> sym _ (index_lt hr hi) _ (index_lt hr hj)
      have a:=(e 0 (Nat.succ_pos _) 0 (Nat.succ_pos _)).positive hx hy hp
      exact revert_ps hr (step_ps sy a
        (ih (next_encloses hx hy e hp _) (next_sym sy _) ht))
end Part09.MarkTrace.Short.Cert.Schur
namespace PlaneBound.Feed
open Finset Part06 Part06.SliceGap Part06.MarkTrace Part06.MarkTrace.Short
  Part06.MarkTrace.Short.Wire Part09.MarkTrace.Short
variable {n k r:ℕ} {h p b θ η ξ γ δ L α β:Jet} {x y Λ t:ℝ} {up useU:Bool}
    {B Θ E J G D:ℝ} {W:ℕ → Jet} {ps:Probe} {pp:SignTest}
theorem project (useU:Bool)(r:ℕ)(A:Finset (Fin n))(F:Part06.MarkTrace.Field (Fin n))
  (w:ℕ→ℝ)
  (hj:0≤ w 122*F.c^2+w 123*F.U+w 124*F.S+
    ∑i∈A,(w 125*F.c*F.u i+w 126*(F.u i)^2+w 127*F.v i+w 128*F.R i)):
  0≤(mirror (expose useU w)).head F+∑i∈A,(mirror (expose useU w)).tail r F i:=by
 have hu:0≤ F.U:=sum_nonneg fun _ _=> sq_nonneg _
 have hs:0≤ F.S:=sum_nonneg fun _ _=> sum_nonneg fun _ _=> sq_nonneg _
 let X:FilterRay:=⟨w 122,w 123,w 124,w 125,w 126,w 127,w 128⟩
 let Z:FilterRay:=⟨0,0,0,0,0,0,0⟩
 have hx:0≤ X.head F+∑i∈A,X.tail r F i:=by
  simpa only[X,FilterRay.head,FilterRay.tail,Part06.MarkTrace.Field.site,
   one_mul,←mul_assoc]using hj
 have hz:Z.head F=0:=by simp[Z,FilterRay.head]
 have hz' (i:Fin n):Z.tail r F i=0:=by simp[Z,FilterRay.tail,Part06.MarkTrace.Field.site]
 cases useU with
 |false=>
  have e:mirror (expose false w)=⟨Z,X⟩:=rfl
  simp only[e,Projection.head,Projection.tail,hz,hz',mul_zero,zero_add,←mul_sum,←mul_add]
  exact mul_nonneg hs hx
 |true=>
  have e:mirror (expose true w)=⟨X,Z⟩:=rfl
  simp only[e,Projection.head,Projection.tail,hz,hz',mul_zero,add_zero,←mul_sum,←mul_add]
  exact mul_nonneg hu hx
set_option maxHeartbeats 1200000 in
theorem close (ha:accurate x y ps)(hp:strict x y pp)
    (g:Grid.At n k h p x y)(hr:2≤ r)(hk:r≤ k)(hL:L.Valid x y Λ)
    (mb:b.Valid x y B)(mθ:θ.Valid x y Θ)(mη:η.Valid x y E)
    (mξ:ξ.Valid x y J)(mγ:γ.Valid x y G)(mδ:δ.Valid x y D)
    (hrd:(make W x y Λ t).Ready n k r)
    (hb:bill ps pp up useU r h p b θ η ξ γ δ L α β W=true):
    Close n k r up B Θ E J G D Λ:=by
  intro F C best lt A card hin hout
  have k4:=g.hk
  have n2:=g.hn
  have n8:8≤ n:=by omega
  have kn:k≤ n:=by omega
  have ar:A.card≤ k:=by omega
  have ready:(make W x y Λ t).Ready n k A.card:=by rw[card];exact hrd
  rcases(make W x y Λ t).collect F k4 n8 kn ar ready best.best lt.le best.unit best.value with hw|hj
  · exact hw.both k4 n2 (by omega) ar (best.positive kn) best.best
  · obtain⟨a₀,a₁,a₂,price⟩:=bill_spec ha hp g hL mb mθ mη mξ mγ mδ hb
    exact False.elim (price.excludes best k4 n8 lt A card hin hout
      (project useU r A F (fun i=> (W i).value x y) hj))
def psFor (c:ℕ→ℕ):Probe:=fun j m B=> Cert.Schur.test m (c j) B
def ppFor (c:ℕ→ℕ):SignTest:=fun j=> Cert.Twin.scalar (c j)
theorem probes (c:ℕ→ℕ)(hx:|x|≤1)(hy:|y|≤1):
  accurate x y (psFor c)∧ strict x y (ppFor c):=by
 constructor
 ·intro j m A B sym ht h
  unfold psFor at h
  exact Cert.Schur.sound hx hy ht sym h
 ·intro j a v hv h
  rw[ppFor,Cert.Twin.scalar_eq]at h
  exact Cert.pp_spec hx hy hv h
end PlaneBound.Feed
namespace PlaneBound.Feed
open Transfer Part09.MarkTrace.Short
def posFast(d:ℕ)(a:Box):=a.ok&&Cert.Twin.scalar d a.j
def squareCheck (m code:ℕ)(B:ℕ→ℕ→ Box):Bool:=
 Cert.forallBelow m (fun i=> Cert.forallBelow m (fun j=>(B i j).ok))&&
 Cert.Twin.compact code m (fun i j=>(B i j).j)
def money (r:ℕ) (D:Rows Box) (W:ℕ → Box) (L t:Box) (code:ℕ → ℕ):=
 posFast 0 t && posFast 0 (1-t) &&
 posFast (code 130) (W 129) &&
 posFast (code 131) (floorC D W) &&
 posFast (code 132) (2*floorC D W + W 128) &&
 (r < 4 || posFast (code 133) (floorC D W + W 128)) &&
 squareCheck 2 (code 134) (leftTest r D W) && squareCheck 2 (code 135) (rightTest r D W) &&
 squareCheck 6 (code 136) (core r 2 1 0 D W L t) &&
 squareCheck 6 (code 137) (core r 2 0 1 D W L t) &&
 (r < 4 || squareCheck 3 (code 138) (core r 1 2 0 D W L t)) &&
 squareCheck 3 (code 139) (core r 1 1 1 D W L t) &&
 squareCheck 3 (code 140) (core r 1 0 2 D W L t)
def running (r:ℕ) (h p L t:Jet) (W:ℕ → Jet) (code:ℕ → ℕ):Bool:=
 money r (rows r (wrap h) (wrap p)) (fun i=> wrap (W i).cut) (wrap L) (wrap t.cut) code
lemma running_eq(r:ℕ)(h p L t:Jet)(W:ℕ→ Jet)(code:ℕ→ℕ):
  running r h p L t W code=live r h p L t W code:=by
 simp only[running,live,money,passes,squareCheck,tight,posFast,Pair.positive,
  Cert.Twin.compact_eq,Cert.Twin.scalar_eq]
end PlaneBound.Feed
namespace PlaneBound.Feed
open Part09.MarkTrace.Short Part06.MarkTrace.Short Part06.MarkTrace.Short.Wire
open Region Transfer
structure Frame where
 s:ℕ
 di:ℕ
 h:Jet
 p:Jet
 v:Jet
 X:Jet×Jet
 Y:Jet×Jet
 z:Mask
 t:Jet
 W:ℕ→ Jet
 codes:ℕ
def wave (s di:ℕ)(q:Tile):Frame:=
 let u:=uJ q.a q.i
 let v:=vJ q.b q.j
 let h:=hJ u
 ⟨s,di,h,pJ s h v,v,candidates s 0 u v,candidates s 1 u v,
  mask s u,tangent s,expand di (free s di u v),q.codes⟩
def point (n k di:ℕ):Frame:=
 ⟨(label n k 2).toNat,di,Jet.rat 1 n,Jet.rat k n,Jet.num (label n k 3),
  simple n k 0,simple n k 1,snap (fixedMask n k),fixedT n k di,expand di (fixed n k di),0⟩
namespace Frame
def code (f:Frame):ℕ→ℕ
 | 0=> (f.codes >>> 0) % 2048
 | 6=> (f.codes >>> 11) % 524288
 | 16=> (f.codes >>> 30) % 16777216
 | 32=> (f.codes >>> 54) % 8192
 | 38=> (f.codes >>> 67) % 256
 | 40=> (f.codes >>> 75) % 1048576
 | 50=> (f.codes >>> 95) % 131072
 | 57=> (f.codes >>> 112) % 256
 | 59=> (f.codes >>> 120) % 256
 | 61=> (f.codes >>> 128) % 131072
 | 89=> (f.codes >>> 145) % 32768
 | 100=> (f.codes >>> 160) % 2048
 | 103=> (f.codes >>> 171) % 4096
 | 106=> (f.codes >>> 183) % 256
 | 109=> (f.codes >>> 191) % 4096
 | 112=> (f.codes >>> 203) % 512
 | 134=> (f.codes >>> 212) % 256
 | 135=> (f.codes >>> 220) % 128
 | 136=> (f.codes >>> 227) % 256
 | 137=> (f.codes >>> 235) % 512
 | 138=> (f.codes >>> 244) % 2
 | 139=> (f.codes >>> 245) % 4
 | 140=> (f.codes >>> 247) % 4
 | _=> 0
def rank(f:Frame):=f.s+f.di
def up(f:Frame):Bool:=f.di==1
def left (f:Frame):Bool:=decide (f.di=0∨ f.s=3)
def seed(f:Frame):=if f.di=0 then f.X else f.Y
def value(f:Frame):=(offer f.s f.h f.p f.v f.X f.Y).j
def fixedA (f:Frame):Jet:=
 (alpha f.rank (wrap f.seed.1.cut) (wrap f.seed.2.cut)).j
def fixedB (f:Frame):Jet:=
 (beta f.rank (rows f.rank (wrap f.h) (wrap f.p)) (wrap f.seed.2.cut)).j
def base(f:Frame):Bool:=
 Grid.regular f.h&&regular f.s f.h f.p f.v f.X f.Y
def priced(f:Frame)(ps:Probe)(pp:SignTest):Bool:=
 bill ps pp f.up f.left f.rank f.h f.p
  f.z.1 f.z.2.1 f.z.2.2.1 f.z.2.2.2.1 f.z.2.2.2.2.1 f.z.2.2.2.2.2
  f.value f.fixedA f.fixedB f.W
def costs (f:Frame):Bool:=f.priced (psFor f.code) (ppFor f.code)
def computed(f:Frame):Bool:=f.base&&f.costs&&running f.rank f.h f.p f.value f.t f.W f.code
end Frame
end PlaneBound.Feed
namespace PlaneBound.Feed
open Region
def board:ℕ→ℕ→ List Tile
 | 3,0=> [
  ⟨4,0,3,0,0x1810a02000000100000200060445020200018000181000c0000100001804⟩,
  ⟨4,0,3,1,0x220143430000021800043009608cd4242002180021a1810c0023cc0022106⟩,
  ⟨4,0,3,2,0xa0181030200000010000020006044d020200018000181800c00110c0002005⟩,
  ⟨4,1,3,0,0x1810202000000100000200060445020200018000181000c0000100002004⟩,
  ⟨4,1,3,1,0x2201434300000218000430088084d4242002180021a1810c0025cc0022045⟩,
  ⟨4,1,3,2,0xa0181020200000010000020006043d020200018000181800c00110c0002005⟩,
  ⟨4,2,3,0,0x1810202000000100000200060445020200018000181000c0000100002004⟩,
  ⟨4,2,3,1,0x2201434300000218000430088084d4242002180021c1810c00238c0022045⟩,
  ⟨4,2,3,2,0xa0181020200000010000020006044d020200018000181800c00110c0002005⟩,
  ⟨4,3,3,0,0x80181020200000010000020006044d020200018000181000c0000100002004⟩,
  ⟨4,3,6,2,0x200830300000010000020006044d020200018000181000c0124ac0002804⟩,
  ⟨4,3,6,3,0x2201434300000218000430086045d82c2004180421e1820c0228cc0066004⟩,
  ⟨4,3,3,2,0x140181030200000010000020006044d020200018000181800c00114c0002005⟩]
 | 3,1=> [
  ⟨4,0,4,0,0xb00818202002008100100200060003000000010000101000c00000c0001803⟩,
  ⟨4,0,4,1,0xb01020303010498180180300060005020000018000181000c0001500002805⟩,
  ⟨4,0,4,2,0xb0123434321e1821841843008600cc0200830102409c1822c0324ac0046006⟩,
  ⟨4,0,4,3,0xb01818202002008100180200060003000023000000180000c0000100002004⟩,
  ⟨4,1,4,0,0xb01018202002008100180200060003000000010000101000c00000c0001803⟩,
  ⟨4,1,4,1,0xb01060303012180180180300060455020000018000181000c0124ac0002805⟩,
  ⟨4,1,8,4,0x12ec3834161021841843008608650200430163209c1812c0320ec0424004⟩,
  ⟨4,1,8,5,0x1020202002100121000200060445000023010000180000c011cac021c003⟩,
  ⟨4,1,4,3,0xb01818202002008100180200060003000023000000180000c0000100001804⟩,
  ⟨4,2,4,0,0xb01018202002008100180200060003020000010000101000c00000c0001803⟩,
  ⟨4,2,4,1,0xb0106030301218018018030006000c020000018000181000c0128cc0006005⟩,
  ⟨8,4,8,4,0xce438341e1041841843186710350000830163a0dc1b10003208c0624083⟩,
  ⟨8,4,8,5,0x8182020020801210002000600030000000100211801080011c8c0001803⟩,
  ⟨8,5,12,6,0xaa43432141021450042106699350000630104389a1c08002208c0420004⟩,
  ⟨8,5,12,7,0x8182020121001210002000600030000230100211811080011c8c0001803⟩,
  ⟨8,5,12,8,0x818101000010100100208400003000000010000100000800000c0001802⟩,
  ⟨4,2,4,3,0xb01818202002008100180200060003000200018000180000c00110c0002004⟩,
  ⟨4,3,4,0,0xb01018202012008100180200060003020200010021181000c00000c0001803⟩,
  ⟨4,3,4,1,0xb0106030301218018018030006000c020300018000181000c01288c0002805⟩,
  ⟨8,6,8,4,0xc64383a161041e1004318670a3d0001830143209c1b08002208c0628083⟩,
  ⟨8,6,8,5,0x81820200a0801210002000600030000000100211801080011c8c0001803⟩,
  ⟨8,7,8,4,0xc6434341610218218430086894d0002430143a09c1b08002208c0420044⟩,
  ⟨8,7,8,5,0x81820200a10012100020006000300020001002118010800010cc0001803⟩,
  ⟨4,3,4,3,0xb01818202002100100180200060004020200018000180000c0000100002004⟩]
 | 4,0=> [
  ⟨3,0,2,0,0x80181024200000210000420006044500000001000010110c01250a00231044⟩,
  ⟨3,0,2,1,0x8018102020000001000002000447d50000000100001011080011ca00002003⟩,
  ⟨3,1,2,0,0xa0181024200000210000420008044500000001000018120800220a00221843⟩,
  ⟨3,1,2,1,0xa018102020000001000002000604450002000100001011080011ca02411803⟩,
  ⟨3,2,2,0,0xb0281028200000210000420886044502420021000210130c0012880042184c⟩,
  ⟨3,2,2,1,0xb0181020200000010000020014044502020001000010110800120400221803⟩]
 | 4,1=> [
  ⟨4,0,3,0,0x30101020200200812008020004000300000001000010110800010c80001803⟩,
  ⟨4,0,3,1,0x10142024221210212100020006473502020001000210110801214c02500c41⟩,
  ⟨4,0,3,2,0x10101820201210014100020004043502020001002110120801214c00220441⟩,
  ⟨4,1,3,0,0x1008102020020081200802000400030000000100001001040011ca00001803⟩,
  ⟨4,1,3,1,0x10121820201410012100020004473500000001002110110812114e00220003⟩,
  ⟨4,1,3,2,0x10101820201210012100020004043500000001002110110801214c00220003⟩,
  ⟨4,2,3,0,0x9008102020020081200802000400030000000100001001040011ca00001803⟩,
  ⟨4,2,3,1,0x10102020201410012100020006044500000001000010110812150a00002003⟩,
  ⟨4,2,3,2,0x101020201210012100020004043500000001000010110801214480002003⟩,
  ⟨4,3,3,0,0x90081020200200812008020004043500020001000010000080010c80001803⟩,
  ⟨4,3,3,1,0x80102024201210012100020004000b00020001000010110801218400002003⟩,
  ⟨4,3,3,2,0x80101820201210012100020004000400000001000010110801214e00001803⟩]
 | 5,0=> [
  ⟨3,0,2,0,0x8018102020000001000002000604350000000100001001004011ca00221803⟩,
  ⟨3,0,2,1,0x80101020200000008000020004043500000001000010010811d18a23a10003⟩,
  ⟨3,1,2,0,0xa0181020200000010000020006043500000001000010010061918602411803⟩,
  ⟨3,1,2,1,0xa0181020200000010000020006043500000001000010010411d14e23a11803⟩,
  ⟨3,2,2,0,0xa0181020200000010000029044043500000001000010020801258a00221803⟩,
  ⟨3,2,2,1,0xb0181020200000010000020006000400000001000010010401218a023c1803⟩]
 | 5,1=> [
  ⟨3,0,2,0,0x30101820201210012080020004044500020001000018112c01214a00220441⟩,
  ⟨3,0,2,1,0x30182024221218014100020006044500020001000210113001254a00228451⟩,
  ⟨3,1,2,0,0x90101820201208012080020004000400000001000010110400120400002003⟩,
  ⟨3,1,2,1,0x90182020201410014100020006044500000001002110120801254400002004⟩,
  ⟨3,2,2,0,0x90101820201210012008020004000402020001000010110040120c00002004⟩,
  ⟨3,2,2,1,0x90102020201410014100020004044500020001000010020800120c00002004⟩]
 | 6,0=> [
  ⟨3,0,2,0,0x801810202000000100000200060435000000010000100100401208c2494003⟩,
  ⟨3,0,2,1,0xa0181020200000010000020004043500000001000010010800120923a44003⟩,
  ⟨3,1,2,0,0xa0181020200000010000020006044500000001000010010040120802411803⟩,
  ⟨3,1,2,1,0xa0181020200000010000020006044500000001000010010400120802391803⟩,
  ⟨3,2,2,0,0x13020182020000001000002088604450202000100001011080001188002f004⟩,
  ⟨3,2,2,1,0x13628142420000021000002088604454242002100001a120c0001348006b005⟩]
 | 6,1=> [
  ⟨3,0,2,0,0xb0101820201210012008020004044500000001000010112c00120480228451⟩,
  ⟨3,0,2,1,0xb0101820201210014100020006044500020001000018112c00124cc2844451⟩,
  ⟨3,1,2,0,0x90101820201200812008020004000400000001000010110411954402410004⟩,
  ⟨3,1,2,1,0x9010182020021001200c100006044500000001000010010821914402488004⟩,
  ⟨3,2,2,0,0xb0101820201210012080020004000400000001000010010041210c0022180c⟩,
  ⟨3,2,2,1,0xb0101820200410014100020004000402020001000010020801210c002298d5⟩]
 | _,_=> []
end PlaneBound.Feed
end
section
namespace PlaneBound
open Transfer Part09.MarkTrace.Short Feed
def Rows.map {A B:Type}(D:Rows A)(f:A→ B):Rows B:=
 ⟨f D.h,f D.p,f D.P,f D.Q,f D.H,f D.E,f D.N,
  fun i=> f (D.y i),fun i=> f (D.z i),fun i=> f (D.w i)⟩
structure MapCalc (A B:Type)[Calc A][Calc B]where
 app:A→ B
 nat:∀i,app (Calc.nat i)=Calc.nat i
 add:∀x y,app (x+y)=app x+app y
 sub:∀x y,app (x-y)=app x-app y
 mul:∀x y,app (x*y)=app x*app y
 div:∀x y,app (x/y)=app x/app y
 pow:∀x (i:ℕ),app (x^i)=app x^i
namespace MapCalc
variable {A B : Type} [Calc A] [Calc B] (p : MapCalc A B)
lemma lit (i:ℕ):
  p.app (@OfNat.ofNat A i (instOfNatOfCalc i))=
   @OfNat.ofNat B i (instOfNatOfCalc i):=p.nat i
lemma step (x h:A) (k:ℕ):p.app (mulD x h k)=mulD (p.app x) (p.app h) k:=by
 induction k with
 | zero=> exact p.lit 1
 | succ i ih=> rw [mulD,mulD,p.mul,ih,p.sub,p.mul,p.nat]
lemma acc (f:ℕ→ A)(k:ℕ):
  p.app (accum f k)=accum (fun i=> p.app (f i)) k:=by
 induction k with
 | zero=> exact p.lit 0
 | succ i ih=> rw[accum,accum,p.add,ih]
lemma rows_eq (r:ℕ) (h x:A):
  (rows r h x).map p.app=rows r (p.app h) (p.app x):=by
 simp only [rows,Rows.map,freq,p.step,p.sub,p.mul,p.div,p.pow,p.nat,p.lit]
 rfl
lemma square_eq (D:Rows A) (c u:A):
  p.app (square D c u)=square (D.map p.app) (p.app c) (p.app u):=by
 simp only [square,Rows.map,p.add,p.mul,p.div,p.lit]
lemma rated_eq (s:ℕ) (D F:Rows A) (c u e v a:A):
  p.app (rated s D F c u e v a)=rated s (D.map p.app) (F.map p.app)
   (p.app c) (p.app u) (p.app e) (p.app v) (p.app a):=by
 simp only [rated,price,p.square_eq,Rows.map,p.acc,p.add,p.sub,p.mul,p.div,p.pow,p.lit]
lemma mixing_eq (s:ℕ)(v:A):p.app (mixing s v)=mixing s (p.app v):=by
 simp only[mixing,apply_ite p.app,p.sub,p.mul,p.lit]
lemma left_eq (r:ℕ) (D:Rows A) (W:ℕ → A):
  (fun i j=> p.app (leftTest r D W i j))=
   leftTest r (D.map p.app) (fun i=> p.app (W i)):=by
 funext i j
 simp only [leftTest,floorB,floorC,Rows.map,apply_ite p.app,
  p.add,p.sub,p.mul,p.div,p.pow,p.lit,p.nat]
lemma right_eq (r:ℕ) (D:Rows A) (W:ℕ → A):
  (fun i j=> p.app (rightTest r D W i j))=
   rightTest r (D.map p.app) (fun i=> p.app (W i)):=by
 funext i j
 simp only [rightTest,floorB,floorC,Rows.map,apply_ite p.app,
  p.add,p.sub,p.mul,p.div,p.pow,p.lit,p.nat]
lemma core_eq (r d a b:ℕ) (D:Rows A) (W:ℕ → A) (L t:A):
  (fun i j=> p.app (core r d a b D W L t i j))=
   core r d a b (D.map p.app) (fun i=> p.app (W i)) (p.app L) (p.app t):=by
 funext i j
 simp only [core,mixedCoef,mat,credit,chord,signal,pair,Rows.map,apply_ite p.app,
  p.acc,p.add,p.sub,p.mul,p.div,p.pow,p.lit,p.nat]
section
variable {x y : ℝ} {hx : |x| ≤ 1} {hy : |y| ≤ 1}
def box:MapCalc (Pair x y hx hy) Box:=
 ⟨Pair.box,fun _=> rfl,fun _ _=> rfl,fun _ _=> rfl,fun _ _=> rfl,
  fun _ _=> rfl,fun _ _=> rfl⟩
def val:MapCalc (Pair x y hx hy) ℝ:=
 ⟨Pair.val,fun _=> rfl,fun _ _=> rfl,fun _ _=> rfl,fun _ _=> rfl,
  fun _ _=> rfl,fun _ _=> rfl⟩
end
end MapCalc
end PlaneBound
namespace PlaneBound
open Finset Part06 Part06.MarkTrace Part06.SliceGap
section
namespace Row
variable {α : Type} [DecidableEq α] [Fintype α] {A : Finset α}
lemma Block.closure {X:Row α}{p q:ℝ}(f:Block A X p q)
  (ha:2≤ A.card)(hb:2≤ Aᶜ.card)(hz:∀i,B X i i=0):
  (∑i∈A,u X i)=p∧ mass A X=q∧∀i∈A,∑j,B X i j=0:=by
 have a:2≤(A.card:ℝ):=by exact_mod_cast ha
 have b:2≤(Aᶜ.card:ℝ):=by exact_mod_cast hb
 have a0:0<(A.card:ℝ):=by linarith
 have a1:0<(A.card:ℝ)-1:=by linarith
 have b0:0<(Aᶜ.card:ℝ):=by linarith
 have row (i:α)(hi:i∈A):(∑j∈A,B X i j)=q/A.card:=by
  rw[←sum_erase_add _ _ hi,hz,add_zero]
  rw[sum_congr rfl (fun j hj=> f.D i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm),
   sum_const,nsmul_eq_mul,card_erase_of_mem hi,Nat.cast_sub (by omega),Nat.cast_one]
  field_simp
 refine⟨?_,?_,?_⟩
 ·rw[sum_congr rfl f.U,sum_const,nsmul_eq_mul];field_simp
 ·rw[mass,sum_congr rfl row,sum_const,nsmul_eq_mul];field_simp
 ·intro i hi
  rw[←sum_add_sum_compl A (B X i),row i hi,
   sum_congr rfl (f.E i hi),sum_const,nsmul_eq_mul]
  field_simp
  ring
lemma prescribe (ha:2 ≤ A.card) (hb:2 ≤ Aᶜ.card) (p q:ℝ):
    ∃ X:Row α,ok X ∧ fixed A X ∧ Block A X p q ∧ Block Aᶜ X (-p) q ∧ q=mass A X:=by
  let X:Row α:=fun x=>
    match x.1 with
    | none=> if x.2 ∈ A then p/A.card else -p/Aᶜ.card
    | some i=>
      if i=x.2 then 0
      else if i ∈ A then
        if x.2 ∈ A then q/A.card/(A.card-1:ℝ) else -(q/A.card)/Aᶜ.card
      else if x.2 ∈ A then -(q/A.card)/Aᶜ.card else q/Aᶜ.card/(Aᶜ.card-1:ℝ)
  have m:-(q/A.card)/Aᶜ.card=-(q/Aᶜ.card)/A.card:=by ring
  have h:Block A X p q:=by
    refine ⟨fun i hi=> ?_,fun i hi j hj hij=> ?_,fun i hi j hj=> ?_⟩
    · simp [u,X,hi]
    · simp [B,X,hi,hj,hij]
    · have g:=mem_compl.mp hj
      have e:i ≠ j:=fun e=> g (e ▸ hi)
      simp [B,X,hi,g,e]
  have g:Block Aᶜ X (-p) q:=by
    refine ⟨fun i hi=> ?_,fun i hi j hj hij=> ?_,fun i hi j hj=> ?_⟩
    · simp [u,X,mem_compl.mp hi]
    · simp [B,X,mem_compl.mp hi,mem_compl.mp hj,hij]
    · rw [compl_compl] at hj ⊢
      have e:i ≠ j:=fun e=> (mem_compl.mp hi) (e.symm ▸ hj)
      simpa [B,X,mem_compl.mp hi,hj,e] using m
  have hz (i:α):B X i i=0:=by simp [B,X]
  obtain ⟨m₁,m₂,m₃⟩:=h.closure ha hb hz
  obtain ⟨m₄,_,m₅⟩:=g.closure hb (by simpa) hz
  have fixedX:fixed A X:=by
    intro x y hxy
    have he (i:α):Equiv.swap x y i ∈ A ↔ i ∈ A:=by
      by_cases a:i=x
      · subst i;simpa using hxy.symm
      by_cases b:i=y
      · subst i;simpa using hxy
      rw [Equiv.swap_apply_of_ne_of_ne a b]
    funext t
    rcases t with ⟨_|i,j⟩
    · change (if Equiv.swap x y j ∈ A then p/A.card else -p/Aᶜ.card)=X (none,j)
      simp [he,X]
    · change B X (Equiv.swap x y i) (Equiv.swap x y j)=B X i j
      simp [B,X,he]
  refine ⟨X,⟨?_,hz,?_,?_⟩,fixedX,h,g,m₂.symm⟩
  · rw [←sum_add_sum_compl A X.u,m₁,m₄,add_neg_cancel]
  · intro i j
    by_cases e:i=j
    · rw [e]
    by_cases a:i ∈ A <;> by_cases b:j ∈ A <;> simp [B,X,a,b,e,Ne.symm e]
  · intro i
    by_cases a:i ∈ A
    · exact m₃ i a
    exact m₅ i (mem_compl.mpr a)
end Row
end
end PlaneBound
namespace PlaneBound.Feed
open Finset Part06 Part06.MarkTrace Part06.SliceGap
section
variable {n k r s : ℕ} {D F : Rows ℝ} {M C c u : ℝ}
lemma sharp_price {I:Finset (Fin n)} {X:Row (Fin n)}
    (hn:2*k+2 ≤ n) (hk:4 ≤ k) (hi:2 ≤ I.card) (hu:I.card ≤ k)
    (hp:0 < C) (hg:Guarantee n k C) (hx:X.ok) (hf:Row.fixed I X)
    (hM:Row.energy (slice n k) c X=M) (hm:0 < M)
    (h4:C * M^2 ≤ (slice n k).E (fun i=> Row.val (slice n k) c X i ^4)):
    Conclusion n k ∧ Conclusion n (n-k):=by
  let t:= (Real.sqrt M)⁻¹
  have ht:t^2=M⁻¹:=by unfold t;rw [inv_pow,Real.sq_sqrt hm.le]
  have bound: (slice n k).E (fun i=> Row.val (slice n k) c X i ^4)=C * M^2:=by
    apply le_antisymm _ h4
    rw [←hM]
    simpa [Row.energy] using tilt (by omega) hg hx hx c 0
  have hz:Row.ok (t • X):=by
    obtain ⟨e,f,g,a⟩:=hx
    change (∑ i,t * X.u i)=0 ∧ (∀ i,t*X.B i i=0) ∧
      (∀ i j,t*X.B i j=t*X.B j i) ∧ ∀ i,∑ j,t*X.B i j=0
    simp only [← mul_sum,e,f,a,mul_zero,true_and]
    exact ⟨fun _=> trivial,fun i j=> congrArg (t * ·) (g i j),fun _=> trivial⟩
  have hf':Row.fixed I (t • X):=by
    intro i j he
    exact congrArg (fun Y=> t • Y) (hf i j he)
  have v (i:Sample n k):Row.val (slice n k) (t*c) (t • X) i=
      t * Row.val (slice n k) c X i:=by
    unfold Row.val PlaneBound.score Row.u Row.B
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_sum]
    ring
  have z (d:ℕ):
      (slice n k).E (fun i=> Row.val (slice n k) (t*c) (t • X) i ^ d)=
        t^d * (slice n k).E (fun i=> Row.val (slice n k) c X i ^ d):=by
    simp_rw [v,mul_pow]
    exact map_smul ((slice n k).E) (t^d) _
  have w:winner I k (t*c) C:=by
    refine ⟨t • X,hz,hf',?_,?_⟩
    · unfold Row.energy at hM ⊢
      rw [z,ht,hM,inv_mul_cancel₀ hm.ne']
    · rw [z,bound,show t^4=(t^2)^2 by ring,ht]
      field_simp
  exact w.both hk hn hi hu hp hg
lemma trial_value (r:ℕ)(D:Rows ℝ)(c u:ℝ)(hm:0< square D c u)
  (h:C≤ price r D c u):
  C*square D c u^2≤∑i∈range (r+1),D.w i*(c+u*D.y i+D.z i)^4:=by
 rw[price,real_acc]at h
 exact(le_div_iff₀ (pow_pos hm 2)).mp h
lemma shape{r l:ℝ}(a:2≤ r)(b:2≤ l)(u:ℝ):
  ∃p q:ℝ,3/5*nn r l*p=u∧ arg r l q=1:=by
 have a0:0< r-1:=by linarith
 have b0:0< l-1:=by linarith
 have r0:0< r:=by linarith
 have l0:0< l:=by linarith
 have v:0< r+l-2:=by linarith
 have w:0< r+l-1:=by linarith
 refine⟨u/(3/5*nn r l),(r-1)*(l-1)*(r+l)/((r+l-2)*(r+l-1)),?_,?_⟩
 ·have h:0< nn r l:=by unfold nn;positivity
  field_simp
 ·unfold arg;field_simp
lemma below (d:Physical n k r D) (hm:0 < square D c u)
    (hp:0 < C) (hg:Guarantee n k C) (h:C ≤ price r D c u):
    Conclusion n k ∧ Conclusion n (n-k):=by
  have hk:=d.hk
  have hu:=d.hu
  have hn:=d.hn
  have hr:=d.hr
  obtain ⟨I,_,hi⟩:=exists_subset_card_eq
    (s:=(univ:Finset (Fin n))) (n:=r) (by rw [card_univ,Fintype.card_fin];omega)
  subst r
  have hc:Iᶜ.card=n-I.card:=by rw [card_compl,Fintype.card_fin]
  have er:2 ≤ (I.card:ℝ):=by exact_mod_cast (show 2 ≤ I.card by omega)
  have el:2 ≤ ((n-I.card:ℕ):ℝ):=by exact_mod_cast (show 2 ≤ n-I.card by omega)
  obtain ⟨p,q,hp₁,hq₁⟩:=shape er el u
  obtain ⟨X,hx,hf,l,o,hv⟩:=Row.prescribe (A:=I) (by omega) (by omega) p q
  refine sharp_price (c:=c) hn hk (by omega) hu hp hg hx hf ?_ hm ?_
  · have e:=l.evaluate o hx hv (P n k 1*(3/5)^2) (2*P n k 2) 0 0 0
    simp only [Row.aux,cost,zero_mul,add_zero,hc] at e
    rw [slice_energy hk (by omega) X hx,add_assoc,e,simple_norm er el,
      square,d.P,d.N,d.Q,d.E,(pq hk hn).1,hq₁,←hp₁]
    have:0 < nn I.card (n-I.card:ℕ):=by
      have n0:0 < (I.card:ℝ):=by linarith
      have m0:0 < ((n-I.card:ℕ):ℝ):=by linarith
      unfold nn;positivity
    field_simp
    <;> ring
  · refine (trial_value _ _ _ _ hm h).trans_eq ?_
    have e (V:Sample n k):Row.val (slice n k) c X V=
        Row.raw I.card (n-I.card:ℕ) p q c (total I (slice n k).b V)
          (total Iᶜ (slice n k).b V):=by
      rw [←hc]
      exact l.realize o hx c _ (fun i=> (slice n k).bit i V)
    simp_rw [e]
    rw [from_slice hu (fun x y=> Row.raw I.card (n-I.card:ℕ) p q c x y ^ 4)]
    unfold mean2 radial
    apply sum_congr rfl
    intro i hi
    simp only [d.w i (mem_range_succ_iff.mp hi),d.val,hq₁,mul_one]
    rw [d.N,←hp₁]
    ring
lemma mixing_ok (s:ℕ) {v:ℝ} (hv:v ∈ Set.Icc (0:ℝ) 1):mixing s v ∈ Set.Icc (0:ℝ) 1:=by
  unfold mixing
  split
  · obtain ⟨l,r⟩:=hv
    constructor
    · exact mul_nonneg (mul_nonneg l l) (by linarith)
    · nlinarith [mul_nonneg (sq_nonneg (1-v)) (show 0≤1+2*v by linarith)]
  exact hv
theorem convex (hD:Physical n k s D) (hF:Physical n k (s+1) F)
  {e v a:ℝ} (h₀:0 < square D c u) (h₁:0 < square F e v)
  (ha:a ∈ Set.Icc (0:ℝ) 1) (hp:0 < C) (hg:Guarantee n k C)
  (hz:C ≤ rated s D F c u e v a):Conclusion n k ∧ Conclusion n (n-k):=by
 simp only [rated,co] at hz
 rcases le_or_gt C (price s D c u) with h|h
 · exact below hD h₀ hp hg h
 refine below hF h₁ hp hg ?_
 by_contra! l
 apply (not_lt_of_ge hz)
 have p:=mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr h.le)
 by_cases g:a=0
 · simpa [g] using h
 nlinarith [mul_pos (lt_of_le_of_ne ha.1 (Ne.symm g)) (sub_pos.mpr l)]
end
end PlaneBound.Feed
namespace PlaneBound.Feed
open Transfer Part09.MarkTrace.Short Part06 Part06.MarkTrace Part06.SliceGap
section
variable {n k s : ℕ} {x y : ℝ} {hx : |x| ≤ 1} {hy : |y| ≤ 1}
variable {H P V : Jet} {X Y : Jet × Jet} {a : ℝ}
def exactOffer (s:ℕ) (h p v:Pair x y hx hy) (X Y:Jet × Jet):=
 let atom (z:Jet):=Pair.lift (z.valid_cut x y) hx hy
 rated s (rows s h p) (rows (s+1) h p)
  (atom X.1) (atom X.2) (atom Y.1) (atom Y.2) (mixing s v)
lemma calc_offer (s:ℕ) (h p v:Pair x y hx hy) (X Y:Jet × Jet):
    let z:=exactOffer s h p v X Y
    z.box=rated s (rows s h.box p.box) (rows (s+1) h.box p.box)
      (wrap X.1.cut) (wrap X.2.cut) (wrap Y.1.cut) (wrap Y.2.cut) (mixing s v.box) ∧
    z.val=rated s (rows s h.val p.val) (rows (s+1) h.val p.val)
      (X.1.value x y) (X.2.value x y) (Y.1.value x y) (Y.2.value x y) (mixing s v.val):=by
  let f:MapCalc (Pair x y hx hy) Box:=MapCalc.box
  let g:MapCalc (Pair x y hx hy) ℝ:=MapCalc.val
  constructor
  · change f.app (exactOffer s h p v X Y)=_
    simp only [exactOffer,f.rated_eq,f.mixing_eq,f.rows_eq]
    rfl
  · change g.app (exactOffer s h p v X Y)=_
    simp only [exactOffer,g.rated_eq,g.mixing_eq,g.rows_eq]
    rfl
lemma square_pos (hx:|x| ≤ 1) (hy:|y| ≤ 1)
  (hh:H.Valid x y (1/n)) (hp:P.Valid x y ((k:ℝ)/n))
  (hz:Pair.positive 0 (square (rows s (wrap H) (wrap P))
   (wrap X.1.cut) (wrap X.2.cut))=true):
  0 < square (rows s (1/n:ℝ) ((k:ℝ)/n)) (X.1.value x y) (X.2.value x y):=by
 let z:=square (rows s (Pair.lift hh hx hy) (Pair.lift hp hx hy))
  (Pair.lift (X.1.valid_cut x y) hx hy) (Pair.lift (X.2.valid_cut x y) hx hy)
 let f:MapCalc (Pair x y hx hy) Box:=MapCalc.box
 let g:MapCalc (Pair x y hx hy) ℝ:=MapCalc.val
 have e:Pair.positive 0 (f.app z)=true:=by
  simp only [z,f.square_eq,f.rows_eq]
  exact hz
 have u:0 < g.app z:=Pair.pos (a:=z) e
 simp only [z,g.square_eq,g.rows_eq] at u
 exact u
theorem limit (hk:4 ≤ k) (hn:2*k+2 ≤ n) (hs:3 ≤ s) (hu:s+1 ≤ k)
  (hx:|x| ≤ 1) (hy:|y| ≤ 1)
  (hh:H.Valid x y (1/n)) (hp:P.Valid x y ((k:ℝ)/n))
  (hv:V.Valid x y a) (ha:a ∈ Set.Icc (0:ℝ) 1)
  (hreg:regular s H P V X Y=true):
  ∃ L, (offer s H P V X Y).j.Valid x y L ∧ 0 < L ∧
   ∀ C,0< C → Guarantee n k C → C ≤ L → Conclusion n k ∧ Conclusion n (n-k):=by
 simp only [regular,Bool.and_eq_true] at hreg
 obtain ⟨⟨hL,hm⟩,hw⟩:=hreg
 let H':=Pair.lift hh hx hy
 let P':=Pair.lift hp hx hy
 let V':=Pair.lift hv hx hy
 let z:=exactOffer s H' P' V' X Y
 have he:z.box=offer s H P V X Y:= (calc_offer s H' P' V' X Y).1
 rw [←he] at hL ⊢
 refine ⟨z.val,z.spec (Bool.and_eq_true_iff.mp hL).1,Pair.pos hL,?_⟩
 intro C hC hg hh'
 apply convex (physical hk hn hs (by omega)) (physical hk hn (by omega) hu)
  (square_pos (X:=X) hx hy hh hp hm) (square_pos (X:=Y) hx hy hh hp hw)
  (mixing_ok s ha) hC hg
 exact hh'.trans_eq (calc_offer s H' P' V' X Y).2
end
end PlaneBound.Feed
namespace PlaneBound
open Finset Part09.MarkTrace.Short
section
variable {n k r : ℕ} {D : Rows ℝ} {W : ℕ → ℝ} {L t : ℝ}
lemma quadratic (r:ℕ)(D:Rows ℝ)(W:ℕ→ℝ)(t τ p q:ℝ):
  let z:= (credit t-1)*W 129
  eval2 (fun i j:Fin 3=> mat r D W t i.val j.val) ![τ,p,q]=
   (W 122+z*(4/25)^2)*τ^2+W 125*τ*p+
   D.N*(W 123+(1-r*D.h)*W 126+z*D.P*(3/5)^2)*p^2+
   D.E*W 127*p*q+D.E*(W 124+D.H*W 128+z*2*D.Q)*q^2:=by
 simp only[eval2,Fin.sum_univ_three]
 let A:=mat r D W t
 change A 0 0*τ*τ+A 0 1*τ*p+A 0 2*τ*q+
  (A 1 0*p*τ+A 1 1*p*p+A 1 2*p*q)+
  (A 2 0*q*τ+A 2 1*q*p+A 2 2*q*q)=_
 simp only[A,mat,co,cz,real_nat]
 norm_num
 ring
lemma Physical.gap (d:Physical n k r D)(W:ℕ→ℝ)(L:ℝ)
    (ht:0< t)(τ p q:ℝ)(i:ℕ):
    let x:=![τ,p,arg r (n-r:ℕ) q]
    eval2 (fun j l:Fin 3=> mat r D W t j.val l.val) x-
      chord t*W 129/L*(eval1 (fun j:Fin 3=> signal D i j.val) x)^2=
    (fees W L t).loss n k r (n-r:ℕ) τ p q i ((k:ℝ)-i):=by
  have hk:=d.hk
  have hu:=d.hu
  have hn:=d.hn
  have hr:=d.hr
  have er:2≤ (r:ℝ):=by exact_mod_cast(show 2≤ r by omega)
  have el:2≤ ((n-r:ℕ):ℝ):=by exact_mod_cast(show 2≤ n-r by omega)
  dsimp only
  rw[Rule.loss,d.val,chord_eq ht]
  congr 1
  · rw[quadratic,Rule.scaled,Rule.energy0,(pq hk hn).1,
      simple_norm er el,simple_norm er el,credit_eq ht,d.P,d.Q,d.E,d.H,d.N,d.l]
    dsimp only[fees]
    ring
  · dsimp only[fees]
    have h:eval1 (fun j:Fin 3=> signal D i j.val) ![τ,p,arg r (n-r:ℕ) q]=
        4/25*τ+3/5*D.N*D.y i*p+D.z i*arg r (n-r:ℕ) q:=by
      simp only[eval1,Fin.sum_univ_three]
      change signal D i 0*τ+signal D i 1*p+signal D i 2*arg r (n-r:ℕ) q=_
      norm_num[signal]
    rw[h]
lemma Physical.positive(d:Physical n k r D):0< D.h:=by
 have hn:=d.hn
 have h:0< n:=by omega
 rw[d.h]
 positivity
lemma Physical.outFactors (d:Physical n k r D) (i:ℕ):
  (D.p-D.h*i)*(1-D.p-D.h*((r:ℝ)-i))=D.h^2*dev (n-r:ℕ) ((k:ℝ)-i) ∧
  (D.p-D.h*(i+1))*(1-D.p-D.h*((r:ℝ)-i+1))=
    D.h^2*dev (((n-r:ℕ):ℝ)-2) ((k:ℝ)-i-1):=by
 have hn:=d.hn
 have hu:=d.hu
 have ne:0 < (n:ℝ):=by exact_mod_cast (show 0 < n by omega)
 simp only [d.h,d.p,Nat.cast_sub (show r ≤ n by omega),dev]
 constructor <;> field_simp <;> ring
end
end PlaneBound
namespace PlaneBound
open Finset Part09.MarkTrace.Short
section
variable {n k r : ℕ} {D : Rows ℝ} {W : ℕ → ℝ} {L t : ℝ}
structure Modes (r:ℕ)(D:Rows ℝ)(W:ℕ→ℝ)(L t:ℝ):Prop where
 hK:0≤ W 129
 hC:0≤ floorC D W
 hG:0≤2*floorC D W+W 128
 hCG:4≤ r→0≤ floorC D W+W 128
 le:PS 2 (leftTest r D W)
 ri:PS 2 (rightTest r D W)
 a:PS 6 (core r 2 1 0 D W L t)
 b:PS 6 (core r 2 0 1 D W L t)
 aa:4≤ r→ PS 3 (core r 1 2 0 D W L t)
 ab:PS 3 (core r 1 1 1 D W L t)
 bb:PS 3 (core r 1 0 2 D W L t)
set_option maxHeartbeats 1500000 in
theorem Physical.pays (d:Physical n k r D) (q:Modes r D W L t)
    (hl:0 < L) (ht:0 < t) (hu:t < 1): (fees W L t).Ready n k r:=by
  refine ⟨hl,q.hK,ht,hu,d.small W L t q.hC q.hG q.hCG q.le q.ri,?_⟩
  intro τ p z
  let f:= (fees W L t).loss n k r (n-r:ℕ) τ p z
  let x:=![τ,p,arg r (n-r:ℕ) z]
  have step (a b:ℕ) (h:PS 6 (core r 2 a b D W L t)) (u v:ℝ):
      0 ≤ ∑ i ∈ range (r+1),mixedCoef D r a b i * f i ((k:ℝ)-i) * (u+v*D.y i)^2:=by
    rw [flatten_eq] at h
    exact (mixed1 _ _ _ _ _ _ h x u v).trans_eq (sum_congr rfl (fun i _=> by
      rw [show eval2 (fun j l:Fin 3=> mat r D W t j.val l.val) x -
        chord t*W 129/L*(eval1 (fun j:Fin 3=> signal D i j.val) x)^2=
        f i ((k:ℝ)-i) from d.gap W L ht τ p z i]))
  have step2 (a b:ℕ) (h:PS 3 (core r 1 a b D W L t)):
      0 ≤ ∑ i ∈ range (r+1),mixedCoef D r a b i * f i ((k:ℝ)-i):=by
    rw [flatten_eq] at h
    exact (mixed2 _ _ _ _ _ _ h x).trans_eq (sum_congr rfl (fun i _=> by
      rw [show eval2 (fun j l:Fin 3=> mat r D W t j.val l.val) x -
        chord t*W 129/L*(eval1 (fun j:Fin 3=> signal D i j.val) x)^2=
        f i ((k:ℝ)-i) from d.gap W L ht τ p z i]))
  change Plan n k r f
  have h2:=pow_pos d.positive 2
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro A B
    refine (step _ _ q.a (A+B*(r*D.p)) (B/2)).trans_eq (sum_congr rfl ?_)
    intro i hi
    dsimp only [mixedCoef]
    simp only [co,real_nat,d.w i (mem_range_succ_iff.mp hi),d.y,dev,f]
    norm_num
    ring
  · intro A B
    refine nonneg_of_mul_nonneg_right ?_ h2
    unfold mean2 radial
    rw [mul_sum]
    refine (step _ _ q.b (A+B*(k-r*D.p)) (-B/2)).trans_eq (sum_congr rfl ?_)
    intro i hi
    dsimp only [mixedCoef]
    simp only [co,real_nat,d.w i (mem_range_succ_iff.mp hi),d.y,(d.outFactors i).1,f]
    norm_num
    ring
  · intro hr
    refine (step2 _ _ (q.aa hr)).trans_eq (sum_congr rfl ?_)
    intro i hi
    dsimp only [mixedCoef]
    simp only [co,real_nat,d.w i (mem_range_succ_iff.mp hi),dev,f]
    norm_num
    ring
  · intro _
    refine nonneg_of_mul_nonneg_right ?_ (mul_pos h2 h2)
    unfold mean2 radial
    rw [mul_sum]
    refine (step2 _ _ q.bb).trans_eq (sum_congr rfl ?_)
    intro i hi
    dsimp only [mixedCoef]
    simp only [co,real_nat,d.w i (mem_range_succ_iff.mp hi),(d.outFactors i).1,(d.outFactors i).2,f]
    norm_num
    ring
  · refine nonneg_of_mul_nonneg_right ?_ h2
    unfold mean2 radial
    rw [mul_sum]
    refine (step2 _ _ q.ab).trans_eq (sum_congr rfl ?_)
    intro i hi
    dsimp only [mixedCoef]
    simp only [co,real_nat,d.w i (mem_range_succ_iff.mp hi),(d.outFactors i).1,f]
    norm_num [dev]
    ring
end
end PlaneBound
namespace PlaneBound.Feed
open Transfer Part09.MarkTrace.Short Finset
section
variable {x y : ℝ} {hx : |x| ≤ 1} {hy : |y| ≤ 1} {n k r m c : ℕ}
lemma valid_ps (A:ℕ→ℕ→ Pair x y hx hy)
  (h:tight m c (fun i j=> (A i j).box)=true)
  (hs:∀i j, (A i j).val= (A j i).val):
  PS m (fun i j=> (A i j).val):=by
 obtain⟨a,b⟩:=Bool.and_eq_true_iff.mp h
 exact Cert.ps_spec hx hy
  (fun i hi j hj=> (A i j).spec (Cert.below_spec (Cert.below_spec a hi) hj))
  (fun i _ j _=> hs i j) b
lemma core_sym (d a b:ℕ) (D:Rows ℝ) (W:ℕ → ℝ) (L t:ℝ) (i j:ℕ):
  core r d a b D W L t i j=core r d a b D W L t j i:=by
 have h (u v:ℕ):mat r D W t u v=mat r D W t v u:=by
  by_cases hv:u=v
  · rw [hv]
  simp only [mat,if_neg hv,if_neg (Ne.symm hv),Nat.add_comm v u]
 simp only [core,real_acc]
 apply sum_congr rfl
 intro l _
 rw [h (i/d) (j/d)]
 ring
lemma assess{B:ℕ→ℕ→ Box}{G:ℕ→ℕ→ℝ}
  (A:ℕ→ℕ→ Pair x y hx hy)
  (e:(fun i j=>(A i j).box)=B)
  (f:(fun i j=>(A i j).val)=G)
  (h:tight m c B=true)(hs:∀i j,G i j=G j i):PS m G:=by
 subst G B
 exact valid_ps A h hs
lemma all_modes (D:Rows (Pair x y hx hy)) (W:ℕ → Pair x y hx hy)
    (L t:Pair x y hx hy) {code:ℕ → ℕ}
    (h:passes r (D.map Pair.box) (fun i=> (W i).box) L.box t.box code=true):
    0 < t.val ∧ t.val < 1 ∧ Modes r (D.map Pair.val) (fun i=> (W i).val) L.val t.val:=by
  let f:MapCalc (Pair x y hx hy) Box:=MapCalc.box
  let g:MapCalc (Pair x y hx hy) ℝ:=MapCalc.val
  have core_ok (m c d a b:ℕ)
      (ht:tight m c (core r d a b (D.map Pair.box) (fun i=> (W i).box) L.box t.box)=true):
      PS m (core r d a b (D.map Pair.val) (fun i=> (W i).val) L.val t.val):=
    assess (core r d a b D W L t) (f.core_eq _ _ _ _ _ _ _ _) (g.core_eq _ _ _ _ _ _ _ _)
      ht (core_sym _ _ _ _ _ _ _)
  simp only [passes,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨lt,ut⟩,K⟩,C⟩,G⟩,CG⟩,l⟩,r₁⟩,a⟩,b⟩,aa⟩,ab⟩,bb⟩:=h
  have ut':=Pair.pos (a:=1-t) (d:=0) ut
  change 0 < @OfNat.ofNat ℝ 1 (instOfNatOfCalc 1) - t.val at ut'
  rw [co] at ut'
  refine ⟨Pair.pos lt,sub_pos.mp ut',(Pair.pos (a:=W 129) K).le,
    (Pair.pos (a:=floorC D W) C).le,(Pair.pos (a:=2*floorC D W + W 128) G).le,?_,
    ?_,?_,core_ok _ _ _ _ _ a,core_ok _ _ _ _ _ b,?_,core_ok _ _ _ _ _ ab,
    core_ok _ _ _ _ _ bb⟩
  · intro hr
    exact (Pair.pos (a:=floorC D W + W 128) (CG.resolve_left (by omega))).le
  · apply assess (leftTest r D W) (f.left_eq _ _ _) (g.left_eq _ _ _) l
    intro i j
    by_cases e:i=j
    · rw [e]
    simp [leftTest,e,Ne.symm e]
  · apply assess (rightTest r D W) (f.right_eq _ _ _) (g.right_eq _ _ _) r₁
    intro i j
    by_cases e:i=j
    · rw [e]
    simp [rightTest,e,Ne.symm e]
  · intro hr
    exact core_ok _ _ _ _ _ (aa.resolve_left (by omega))
theorem ready (hk:4 ≤ k) (hn:2*k+2 ≤ n) (hr:3 ≤ r) (hu:r ≤ k)
  {H P L T:Jet} {W:ℕ → Jet} {code:ℕ → ℕ} {L₀:ℝ}
  (hx:|x| ≤ 1) (hy:|y| ≤ 1)
  (hh:H.Valid x y (1/n)) (hp:P.Valid x y ((k:ℝ)/n)) (hl:L.Valid x y L₀)
  (hL:0 < L₀) (h:live r H P L T W code=true):
  (make W x y L₀ (T.value x y)).Ready n k r:=by
 let z (a:Jet):=Pair.lift (a.valid_cut x y) hx hy
 let P':=Pair.lift hp hx hy
 let H':=Pair.lift hh hx hy
 let l:=Pair.lift hl hx hy
 let D:=rows r H' P'
 have e:D.map Pair.box=rows r (wrap H) (wrap P):=
  (MapCalc.box:MapCalc (Pair x y hx hy) Box).rows_eq r H' P'
 have g:D.map Pair.val=rows r (1/n:ℝ) ((k:ℝ)/n):=
  (MapCalc.val:MapCalc (Pair x y hx hy) ℝ).rows_eq r H' P'
 unfold live at h
 rw [←e] at h
 obtain ⟨u,v,a⟩:=all_modes (r:=r) D (fun i=> z (W i)) l (z T) (code:=code) h
 rw [g] at a
 exact (physical hk hn hr hu).pays a hL u v
end
end PlaneBound.Feed
end
section
namespace PlaneBound.Feed
open Part06 Part06.SliceGap Part06.MarkTrace Part06.MarkTrace.Short
  Part06.MarkTrace.Short.Wire Part09.MarkTrace.Short Region
def half (n k s di:ℕ) (m:Six):Prop:=
 Branch n k (s+di) (di==1) m.1 m.2.1 m.2.2.1 m.2.2.2.1 m.2.2.2.2.1 m.2.2.2.2.2
variable {n k s di:ℕ}
set_option maxHeartbeats 1400000 in
theorem Frame.sound (f:Frame)(hk:4≤ k)(hn:2*k+2≤ n)(hs:3≤ f.s)(hu:f.s+1≤ k)
  (hd:f.di≤1){x y a:ℝ}(hx:|x| ≤1)(hy:|y| ≤1)
  (hh:f.h.Valid x y (1/n))(hp:f.p.Valid x y ((k:ℝ)/n))(hv:f.v.Valid x y a)
  (ha:a∈Set.Icc (0:ℝ) 1){m:Six}(hm:Shares x y f.z m)
  (hz:f.computed=true):half n k f.s f.di m:=by
 simp only[Frame.computed,Frame.base,Bool.and_eq_true,running_eq] at hz
 obtain⟨⟨⟨g,w⟩,d⟩,c⟩:=hz
 obtain⟨L₀,hL,hl,finish⟩:=limit hk hn hs hu hx hy hh hp hv ha w
 have atPoint:Grid.At n k f.h f.p x y:= ⟨hk,hn,hx,hy,hh,hp,g⟩
 have low:3≤ f.rank:=by unfold rank;omega
 have high:f.rank≤ k:=by unfold rank;omega
 have valid:=ready hk hn low high hx hy hh hp hL hl c
 obtain⟨ma,mb,mc,md,me,mf⟩:=hm
 obtain⟨ok,op⟩:=probes f.code hx hy
 exact⟨L₀,finish,close ok op atPoint (by omega:2≤ f.rank) high hL
  ma mb mc md me mf valid d⟩
theorem from_data {H P V:Jet}{X Y:Jet×Jet}{Z:Mask}{t:Jet}{W:ℕ→ Jet}{c:ℕ}
  (hk:4≤ k)(hn:2*k+2≤ n)(hs:3≤ s)(hu:s+1≤ k)
  (hd:di≤1){x y a:ℝ}(hx:|x| ≤1)(hy:|y| ≤1)
  (hh:H.Valid x y (1/n))(hp:P.Valid x y ((k:ℝ)/n))(hv:V.Valid x y a)
  (ha:a∈Set.Icc (0:ℝ) 1){m:Six}(hm:Shares x y Z m)
  (hz:(Frame.mk s di H P V X Y Z t W c).computed=true):
  half n k s di m:=
 Frame.sound ⟨s,di,H,P,V,X,Y,Z,t,W,c⟩ hk hn hs hu hd hx hy hh hp hv ha hm hz
theorem join (hk:4 ≤ k) (hn:2*k+2 ≤ n) (hu:s+1 ≤ k) (m:Six)
  (h₀:half n k s 0 m) (h₁:half n k s 1 m):EqualSlice.Both n k:=
 close_adjacent (b:=m.1) (θ:=m.2.1) (η:=m.2.2.1) (ξ:=m.2.2.2.1)
  (γ:=m.2.2.2.2.1) (δ:=m.2.2.2.2.2) hk hn hu h₀ h₁
def Covers (s di:ℕ):Prop:=
 ∃a b:ℕ,cover a b (board s di)=true∧∀q∈board s di,(wave s di q).computed=true
set_option maxRecDepth 1900 in
set_option maxHeartbeats 2400000 in
theorem across (hc:Covers s di)(hd:di≤1)(hk:4≤ k)(hn:2*k+2≤ n)(hs:3≤ s)(hu:s+1≤ k)
  {u v:ℝ}(huv:u∈Set.Icc (0:ℝ) 1)(hvv:v∈Set.Icc (0:ℝ) 1)
  (he:u/22=1/(n:ℝ))(hp:((k:ℝ)/n)=Region.split s u v):
  half n k s di (common s u):=by
 obtain⟨a,b,hc,hf⟩:=hc
 obtain⟨q,mem,x,y,hx,hy,e,w⟩:=cover_spec hc huv hvv
 have h:=hJ_valid e hx hy
 have g:=pJ_valid s h w hx hy
 rw[he] at h
 rw[←hp] at g
 have req:=hf q mem
 dsimp only[wave] at req
 exact from_data hk hn hs hu hd hx hy h g w hvv (shared s hs hx hy e) req
def Family:Prop:=∀s∈[3,4,5,6],Covers s 0∧ Covers s 1
theorem wide (all:Family)(hk:4≤ k)(h:22≤ n)(hn:2*k+2≤ n)(ht:n+10<6*k)
  (hb:1000*k≤277*n+2200):EqualSlice.Both n k:=by
 obtain⟨s,mem,hu,v,hv,e⟩:=to_band h ht hb
 have ns:3≤ s:=by simp at mem;omega
 have hp:22≤(n:ℝ):=by exact_mod_cast h
 have np:0<(n:ℝ):=by linarith
 have range:22/(n:ℝ)∈Set.Icc (0:ℝ) 1:=⟨by positivity,(div_le_one np).mpr hp⟩
 exact join hk hn hu (common s (22/n))
  (across (all s mem).1 (by decide) hk hn ns hu range hv (by ring) e)
  (across (all s mem).2 (by decide) hk hn ns hu range hv (by ring) e)
end PlaneBound.Feed
namespace PlaneBound.Feed
open Part06 Part06.SliceGap Part06.MarkTrace Part06.MarkTrace.Short Part09.MarkTrace.Short
def sAt(n k:ℕ):=(label n k 2).toNat
def smallOK (n k:ℕ):=
 decide (3≤ sAt n k∧ sAt n k+1≤ k∧(label n k 3=0∨ label n k 3=1))
def tiny(n k:ℕ):=smallOK n k&&(point n k 0).computed&&(point n k 1).computed
variable {n k di:ℕ}
theorem atom_sound (hk:4≤ k)(hn:2*k+2≤ n)(hd:di≤1)(hs:3≤ sAt n k)
  (hu:sAt n k+1≤ k)(hz:label n k 3=0∨ label n k 3=1)
  (ht:(point n k di).computed=true):
  half n k (sAt n k) di (atCenter (fixedMask n k)):=by
 have np:0< n:=by omega
 have hx:|(0:ℝ)|≤1:=by simp
 have hh:=Jet.valid_rat 1 hx hx np
 have hp:=Jet.valid_rat (k:ℤ) hx hx np
 have hv:=Jet.valid_num (label n k 3) 0 0
 have hq:((label n k 3:ℤ):ℝ)∈Set.Icc (0:ℝ) 1:=by rcases hz with h|h<;> simp[h]
 push_cast at hh hp
 dsimp only[point] at ht
 exact from_data hk hn hs hu hd hx hx hh hp hv hq (atCenter_ok _) ht
theorem of_tiny (hk:4 ≤ k) (hn:2*k+2 ≤ n) (h:tiny n k=true):
  EqualSlice.Both n k:=by
 simp only [tiny,smallOK,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain ⟨⟨⟨hs,hu,hd⟩,l⟩,r⟩:=h
 exact join hk hn hu _ (atom_sound hk hn (by decide) hs hu hd l) (atom_sound hk hn (by decide) hs hu hd r)
def smallSet:List (ℕ×ℕ):=
 (List.range 22).flatMap fun n=>((List.range 10).filter fun k=>
  decide (4≤ k∧2*k+2≤ n∧ n+10<6*k)).map fun k=>(n,k)
theorem interior (hw:Family)(hs:∀z∈smallSet,tiny z.1 z.2=true):EqualSlice.Interior:=by
 intro n k hk hn ht hb
 by_cases h:22≤ n
 ·exact wide hw hk h hn ht (by omega)
 apply of_tiny hk hn
 apply hs (n,k)
 exact List.mem_flatMap.mpr ⟨n,List.mem_range.mpr (by omega),List.mem_map.mpr
  ⟨k,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨hk,hn,ht⟩⟩,rfl⟩⟩
end PlaneBound.Feed
end
end
section
namespace PlaneBound.Feed
open Region
theorem collectCons{T:Type}{p:T→ Prop}{q:T}{L:List T}(a:p q)
  (b:∀j∈L,p j):∀j∈q::L,p j:=by
 intro j h
 rcases List.mem_cons.mp h with rfl|h
 ·exact a
 ·exact b j h
theorem collectNil{T:Type}{p:T→ Prop}:∀j∈([]:List T),p j:=by simp
def q30t0:Tile:=⟨4,0,3,0,0x1810a02000000100000200060445020200018000181000c0000100001804⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q30t0ok:(wave 3 0 q30t0).computed=true:=by decide+kernel
def q30t1:Tile:=⟨4,0,3,1,0x220143430000021800043009608cd4242002180021a1810c0023cc0022106⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q30t1ok:(wave 3 0 q30t1).computed=true:=by decide+kernel
def q30t2:Tile:=⟨4,0,3,2,0xa0181030200000010000020006044d020200018000181800c00110c0002005⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q30t2ok:(wave 3 0 q30t2).computed=true:=by decide+kernel
def q30t3:Tile:=⟨4,1,3,0,0x1810202000000100000200060445020200018000181000c0000100002004⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q30t3ok:(wave 3 0 q30t3).computed=true:=by decide+kernel
def q30t4:Tile:=⟨4,1,3,1,0x2201434300000218000430088084d4242002180021a1810c0025cc0022045⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q30t4ok:(wave 3 0 q30t4).computed=true:=by decide+kernel
def q30t5:Tile:=⟨4,1,3,2,0xa0181020200000010000020006043d020200018000181800c00110c0002005⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q30t5ok:(wave 3 0 q30t5).computed=true:=by decide+kernel
def q30t6:Tile:=⟨4,2,3,0,0x1810202000000100000200060445020200018000181000c0000100002004⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q30t6ok:(wave 3 0 q30t6).computed=true:=by decide+kernel
def q30t7:Tile:=⟨4,2,3,1,0x2201434300000218000430088084d4242002180021c1810c00238c0022045⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q30t7ok:(wave 3 0 q30t7).computed=true:=by decide+kernel
def q30t8:Tile:=⟨4,2,3,2,0xa0181020200000010000020006044d020200018000181800c00110c0002005⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q30t8ok:(wave 3 0 q30t8).computed=true:=by decide+kernel
def q30t9:Tile:=⟨4,3,3,0,0x80181020200000010000020006044d020200018000181000c0000100002004⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q30t9ok:(wave 3 0 q30t9).computed=true:=by decide+kernel
def q30t10:Tile:=⟨4,3,6,2,0x200830300000010000020006044d020200018000181000c0124ac0002804⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q30t10ok:(wave 3 0 q30t10).computed=true:=by decide+kernel
def q30t11:Tile:=⟨4,3,6,3,0x2201434300000218000430086045d82c2004180421e1820c0228cc0066004⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q30t11ok:(wave 3 0 q30t11).computed=true:=by decide+kernel
def q30t12:Tile:=⟨4,3,3,2,0x140181030200000010000020006044d020200018000181800c00114c0002005⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q30t12ok:(wave 3 0 q30t12).computed=true:=by decide+kernel
theorem all30:Covers 3 0:=by
 refine⟨4,6,by decide+kernel,?_⟩
 exact collectCons q30t0ok (collectCons q30t1ok (collectCons q30t2ok (collectCons q30t3ok (collectCons q30t4ok (collectCons q30t5ok (collectCons q30t6ok (collectCons q30t7ok (collectCons q30t8ok (collectCons q30t9ok (collectCons q30t10ok (collectCons q30t11ok (collectCons q30t12ok (collectNil)))))))))))))
def q31t0:Tile:=⟨4,0,4,0,0xb00818202002008100100200060003000000010000101000c00000c0001803⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q31t0ok:(wave 3 1 q31t0).computed=true:=by decide+kernel
def q31t1:Tile:=⟨4,0,4,1,0xb01020303010498180180300060005020000018000181000c0001500002805⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q31t1ok:(wave 3 1 q31t1).computed=true:=by decide+kernel
def q31t2:Tile:=⟨4,0,4,2,0xb0123434321e1821841843008600cc0200830102409c1822c0324ac0046006⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q31t2ok:(wave 3 1 q31t2).computed=true:=by decide+kernel
def q31t3:Tile:=⟨4,0,4,3,0xb01818202002008100180200060003000023000000180000c0000100002004⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q31t3ok:(wave 3 1 q31t3).computed=true:=by decide+kernel
def q31t4:Tile:=⟨4,1,4,0,0xb01018202002008100180200060003000000010000101000c00000c0001803⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q31t4ok:(wave 3 1 q31t4).computed=true:=by decide+kernel
def q31t5:Tile:=⟨4,1,4,1,0xb01060303012180180180300060455020000018000181000c0124ac0002805⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q31t5ok:(wave 3 1 q31t5).computed=true:=by decide+kernel
def q31t6:Tile:=⟨4,1,8,4,0x12ec3834161021841843008608650200430163209c1812c0320ec0424004⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q31t6ok:(wave 3 1 q31t6).computed=true:=by decide+kernel
def q31t7:Tile:=⟨4,1,8,5,0x1020202002100121000200060445000023010000180000c011cac021c003⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q31t7ok:(wave 3 1 q31t7).computed=true:=by decide+kernel
def q31t8:Tile:=⟨4,1,4,3,0xb01818202002008100180200060003000023000000180000c0000100001804⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q31t8ok:(wave 3 1 q31t8).computed=true:=by decide+kernel
def q31t9:Tile:=⟨4,2,4,0,0xb01018202002008100180200060003020000010000101000c00000c0001803⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q31t9ok:(wave 3 1 q31t9).computed=true:=by decide+kernel
def q31t10:Tile:=⟨4,2,4,1,0xb0106030301218018018030006000c020000018000181000c0128cc0006005⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q31t10ok:(wave 3 1 q31t10).computed=true:=by decide+kernel
def q31t11:Tile:=⟨8,4,8,4,0xce438341e1041841843186710350000830163a0dc1b10003208c0624083⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q31t11ok:(wave 3 1 q31t11).computed=true:=by decide+kernel
def q31t12:Tile:=⟨8,4,8,5,0x8182020020801210002000600030000000100211801080011c8c0001803⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q31t12ok:(wave 3 1 q31t12).computed=true:=by decide+kernel
def q31t13:Tile:=⟨8,5,12,6,0xaa43432141021450042106699350000630104389a1c08002208c0420004⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q31t13ok:(wave 3 1 q31t13).computed=true:=by decide+kernel
def q31t14:Tile:=⟨8,5,12,7,0x8182020121001210002000600030000230100211811080011c8c0001803⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q31t14ok:(wave 3 1 q31t14).computed=true:=by decide+kernel
def q31t15:Tile:=⟨8,5,12,8,0x818101000010100100208400003000000010000100000800000c0001802⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q31t15ok:(wave 3 1 q31t15).computed=true:=by decide+kernel
def q31t16:Tile:=⟨4,2,4,3,0xb01818202002008100180200060003000200018000180000c00110c0002004⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q31t16ok:(wave 3 1 q31t16).computed=true:=by decide+kernel
def q31t17:Tile:=⟨4,3,4,0,0xb01018202012008100180200060003020200010021181000c00000c0001803⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q31t17ok:(wave 3 1 q31t17).computed=true:=by decide+kernel
def q31t18:Tile:=⟨4,3,4,1,0xb0106030301218018018030006000c020300018000181000c01288c0002805⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q31t18ok:(wave 3 1 q31t18).computed=true:=by decide+kernel
def q31t19:Tile:=⟨8,6,8,4,0xc64383a161041e1004318670a3d0001830143209c1b08002208c0628083⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q31t19ok:(wave 3 1 q31t19).computed=true:=by decide+kernel
def q31t20:Tile:=⟨8,6,8,5,0x81820200a0801210002000600030000000100211801080011c8c0001803⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q31t20ok:(wave 3 1 q31t20).computed=true:=by decide+kernel
def q31t21:Tile:=⟨8,7,8,4,0xc6434341610218218430086894d0002430143a09c1b08002208c0420044⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q31t21ok:(wave 3 1 q31t21).computed=true:=by decide+kernel
def q31t22:Tile:=⟨8,7,8,5,0x81820200a10012100020006000300020001002118010800010cc0001803⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q31t22ok:(wave 3 1 q31t22).computed=true:=by decide+kernel
def q31t23:Tile:=⟨4,3,4,3,0xb01818202002100100180200060004020200018000180000c0000100002004⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q31t23ok:(wave 3 1 q31t23).computed=true:=by decide+kernel
theorem all31:Covers 3 1:=by
 refine⟨8,24,by decide+kernel,?_⟩
 exact collectCons q31t0ok (collectCons q31t1ok (collectCons q31t2ok (collectCons q31t3ok (collectCons q31t4ok (collectCons q31t5ok (collectCons q31t6ok (collectCons q31t7ok (collectCons q31t8ok (collectCons q31t9ok (collectCons q31t10ok (collectCons q31t11ok (collectCons q31t12ok (collectCons q31t13ok (collectCons q31t14ok (collectCons q31t15ok (collectCons q31t16ok (collectCons q31t17ok (collectCons q31t18ok (collectCons q31t19ok (collectCons q31t20ok (collectCons q31t21ok (collectCons q31t22ok (collectCons q31t23ok (collectNil))))))))))))))))))))))))
def q40t0:Tile:=⟨3,0,2,0,0x80181024200000210000420006044500000001000010110c01250a00231044⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q40t0ok:(wave 4 0 q40t0).computed=true:=by decide+kernel
def q40t1:Tile:=⟨3,0,2,1,0x8018102020000001000002000447d50000000100001011080011ca00002003⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q40t1ok:(wave 4 0 q40t1).computed=true:=by decide+kernel
def q40t2:Tile:=⟨3,1,2,0,0xa0181024200000210000420008044500000001000018120800220a00221843⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q40t2ok:(wave 4 0 q40t2).computed=true:=by decide+kernel
def q40t3:Tile:=⟨3,1,2,1,0xa018102020000001000002000604450002000100001011080011ca02411803⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q40t3ok:(wave 4 0 q40t3).computed=true:=by decide+kernel
def q40t4:Tile:=⟨3,2,2,0,0xb0281028200000210000420886044502420021000210130c0012880042184c⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q40t4ok:(wave 4 0 q40t4).computed=true:=by decide+kernel
def q40t5:Tile:=⟨3,2,2,1,0xb0181020200000010000020014044502020001000010110800120400221803⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q40t5ok:(wave 4 0 q40t5).computed=true:=by decide+kernel
theorem all40:Covers 4 0:=by
 refine⟨3,2,by decide+kernel,?_⟩
 exact collectCons q40t0ok (collectCons q40t1ok (collectCons q40t2ok (collectCons q40t3ok (collectCons q40t4ok (collectCons q40t5ok (collectNil))))))
def q41t0:Tile:=⟨4,0,3,0,0x30101020200200812008020004000300000001000010110800010c80001803⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q41t0ok:(wave 4 1 q41t0).computed=true:=by decide+kernel
def q41t1:Tile:=⟨4,0,3,1,0x10142024221210212100020006473502020001000210110801214c02500c41⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q41t1ok:(wave 4 1 q41t1).computed=true:=by decide+kernel
def q41t2:Tile:=⟨4,0,3,2,0x10101820201210014100020004043502020001002110120801214c00220441⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q41t2ok:(wave 4 1 q41t2).computed=true:=by decide+kernel
def q41t3:Tile:=⟨4,1,3,0,0x1008102020020081200802000400030000000100001001040011ca00001803⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q41t3ok:(wave 4 1 q41t3).computed=true:=by decide+kernel
def q41t4:Tile:=⟨4,1,3,1,0x10121820201410012100020004473500000001002110110812114e00220003⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q41t4ok:(wave 4 1 q41t4).computed=true:=by decide+kernel
def q41t5:Tile:=⟨4,1,3,2,0x10101820201210012100020004043500000001002110110801214c00220003⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q41t5ok:(wave 4 1 q41t5).computed=true:=by decide+kernel
def q41t6:Tile:=⟨4,2,3,0,0x9008102020020081200802000400030000000100001001040011ca00001803⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q41t6ok:(wave 4 1 q41t6).computed=true:=by decide+kernel
def q41t7:Tile:=⟨4,2,3,1,0x10102020201410012100020006044500000001000010110812150a00002003⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q41t7ok:(wave 4 1 q41t7).computed=true:=by decide+kernel
def q41t8:Tile:=⟨4,2,3,2,0x101020201210012100020004043500000001000010110801214480002003⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q41t8ok:(wave 4 1 q41t8).computed=true:=by decide+kernel
def q41t9:Tile:=⟨4,3,3,0,0x90081020200200812008020004043500020001000010000080010c80001803⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q41t9ok:(wave 4 1 q41t9).computed=true:=by decide+kernel
def q41t10:Tile:=⟨4,3,3,1,0x80102024201210012100020004000b00020001000010110801218400002003⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q41t10ok:(wave 4 1 q41t10).computed=true:=by decide+kernel
def q41t11:Tile:=⟨4,3,3,2,0x80101820201210012100020004000400000001000010110801214e00001803⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q41t11ok:(wave 4 1 q41t11).computed=true:=by decide+kernel
theorem all41:Covers 4 1:=by
 refine⟨4,3,by decide+kernel,?_⟩
 exact collectCons q41t0ok (collectCons q41t1ok (collectCons q41t2ok (collectCons q41t3ok (collectCons q41t4ok (collectCons q41t5ok (collectCons q41t6ok (collectCons q41t7ok (collectCons q41t8ok (collectCons q41t9ok (collectCons q41t10ok (collectCons q41t11ok (collectNil))))))))))))
def q50t0:Tile:=⟨3,0,2,0,0x8018102020000001000002000604350000000100001001004011ca00221803⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q50t0ok:(wave 5 0 q50t0).computed=true:=by decide+kernel
def q50t1:Tile:=⟨3,0,2,1,0x80101020200000008000020004043500000001000010010811d18a23a10003⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q50t1ok:(wave 5 0 q50t1).computed=true:=by decide+kernel
def q50t2:Tile:=⟨3,1,2,0,0xa0181020200000010000020006043500000001000010010061918602411803⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q50t2ok:(wave 5 0 q50t2).computed=true:=by decide+kernel
def q50t3:Tile:=⟨3,1,2,1,0xa0181020200000010000020006043500000001000010010411d14e23a11803⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q50t3ok:(wave 5 0 q50t3).computed=true:=by decide+kernel
def q50t4:Tile:=⟨3,2,2,0,0xa0181020200000010000029044043500000001000010020801258a00221803⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q50t4ok:(wave 5 0 q50t4).computed=true:=by decide+kernel
def q50t5:Tile:=⟨3,2,2,1,0xb0181020200000010000020006000400000001000010010401218a023c1803⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q50t5ok:(wave 5 0 q50t5).computed=true:=by decide+kernel
theorem all50:Covers 5 0:=by
 refine⟨3,2,by decide+kernel,?_⟩
 exact collectCons q50t0ok (collectCons q50t1ok (collectCons q50t2ok (collectCons q50t3ok (collectCons q50t4ok (collectCons q50t5ok (collectNil))))))
def q51t0:Tile:=⟨3,0,2,0,0x30101820201210012080020004044500020001000018112c01214a00220441⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q51t0ok:(wave 5 1 q51t0).computed=true:=by decide+kernel
def q51t1:Tile:=⟨3,0,2,1,0x30182024221218014100020006044500020001000210113001254a00228451⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q51t1ok:(wave 5 1 q51t1).computed=true:=by decide+kernel
def q51t2:Tile:=⟨3,1,2,0,0x90101820201208012080020004000400000001000010110400120400002003⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q51t2ok:(wave 5 1 q51t2).computed=true:=by decide+kernel
def q51t3:Tile:=⟨3,1,2,1,0x90182020201410014100020006044500000001002110120801254400002004⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q51t3ok:(wave 5 1 q51t3).computed=true:=by decide+kernel
def q51t4:Tile:=⟨3,2,2,0,0x90101820201210012008020004000402020001000010110040120c00002004⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q51t4ok:(wave 5 1 q51t4).computed=true:=by decide+kernel
def q51t5:Tile:=⟨3,2,2,1,0x90102020201410014100020004044500020001000010020800120c00002004⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q51t5ok:(wave 5 1 q51t5).computed=true:=by decide+kernel
theorem all51:Covers 5 1:=by
 refine⟨3,2,by decide+kernel,?_⟩
 exact collectCons q51t0ok (collectCons q51t1ok (collectCons q51t2ok (collectCons q51t3ok (collectCons q51t4ok (collectCons q51t5ok (collectNil))))))
def q60t0:Tile:=⟨3,0,2,0,0x801810202000000100000200060435000000010000100100401208c2494003⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q60t0ok:(wave 6 0 q60t0).computed=true:=by decide+kernel
def q60t1:Tile:=⟨3,0,2,1,0xa0181020200000010000020004043500000001000010010800120923a44003⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q60t1ok:(wave 6 0 q60t1).computed=true:=by decide+kernel
def q60t2:Tile:=⟨3,1,2,0,0xa0181020200000010000020006044500000001000010010040120802411803⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q60t2ok:(wave 6 0 q60t2).computed=true:=by decide+kernel
def q60t3:Tile:=⟨3,1,2,1,0xa0181020200000010000020006044500000001000010010400120802391803⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q60t3ok:(wave 6 0 q60t3).computed=true:=by decide+kernel
def q60t4:Tile:=⟨3,2,2,0,0x13020182020000001000002088604450202000100001011080001188002f004⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q60t4ok:(wave 6 0 q60t4).computed=true:=by decide+kernel
def q60t5:Tile:=⟨3,2,2,1,0x13628142420000021000002088604454242002100001a120c0001348006b005⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q60t5ok:(wave 6 0 q60t5).computed=true:=by decide+kernel
theorem all60:Covers 6 0:=by
 refine⟨3,2,by decide+kernel,?_⟩
 exact collectCons q60t0ok (collectCons q60t1ok (collectCons q60t2ok (collectCons q60t3ok (collectCons q60t4ok (collectCons q60t5ok (collectNil))))))
def q61t0:Tile:=⟨3,0,2,0,0xb0101820201210012008020004044500000001000010112c00120480228451⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q61t0ok:(wave 6 1 q61t0).computed=true:=by decide+kernel
def q61t1:Tile:=⟨3,0,2,1,0xb0101820201210014100020006044500020001000018112c00124cc2844451⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q61t1ok:(wave 6 1 q61t1).computed=true:=by decide+kernel
def q61t2:Tile:=⟨3,1,2,0,0x90101820201200812008020004000400000001000010110411954402410004⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q61t2ok:(wave 6 1 q61t2).computed=true:=by decide+kernel
def q61t3:Tile:=⟨3,1,2,1,0x9010182020021001200c100006044500000001000010010821914402488004⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q61t3ok:(wave 6 1 q61t3).computed=true:=by decide+kernel
def q61t4:Tile:=⟨3,2,2,0,0xb0101820201210012080020004000400000001000010010041210c0022180c⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q61t4ok:(wave 6 1 q61t4).computed=true:=by decide+kernel
def q61t5:Tile:=⟨3,2,2,1,0xb0101820200410014100020004000402020001000010020801210c002298d5⟩
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem q61t5ok:(wave 6 1 q61t5).computed=true:=by decide+kernel
theorem all61:Covers 6 1:=by
 refine⟨3,2,by decide+kernel,?_⟩
 exact collectCons q61t0ok (collectCons q61t1ok (collectCons q61t2ok (collectCons q61t3ok (collectCons q61t4ok (collectCons q61t5ok (collectNil))))))
theorem wideFamily:Family:=collectCons ⟨all30,all31⟩ (collectCons ⟨all40,all41⟩ (collectCons ⟨all50,all51⟩ (collectCons ⟨all60,all61⟩ (collectNil))))
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair10x4:tiny 10 4=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair11x4:tiny 11 4=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair12x4:tiny 12 4=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair12x5:tiny 12 5=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair13x4:tiny 13 4=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair13x5:tiny 13 5=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair14x5:tiny 14 5=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair14x6:tiny 14 6=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair15x5:tiny 15 5=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair15x6:tiny 15 6=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair16x5:tiny 16 5=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair16x6:tiny 16 6=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair16x7:tiny 16 7=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair17x5:tiny 17 5=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair17x6:tiny 17 6=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair17x7:tiny 17 7=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair18x5:tiny 18 5=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair18x6:tiny 18 6=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair18x7:tiny 18 7=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair18x8:tiny 18 8=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair19x5:tiny 19 5=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair19x6:tiny 19 6=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair19x7:tiny 19 7=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair19x8:tiny 19 8=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair20x6:tiny 20 6=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair20x7:tiny 20 7=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair20x8:tiny 20 8=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair20x9:tiny 20 9=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair21x6:tiny 21 6=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair21x7:tiny 21 7=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair21x8:tiny 21 8=true:=by decide+kernel
set_option maxRecDepth 28000 in
set_option maxHeartbeats 120000000 in
theorem pair21x9:tiny 21 9=true:=by decide+kernel
theorem fixedFamily:∀z∈smallSet,tiny z.1 z.2=true:=by
 have eq:smallSet=[(10,4),(11,4),(12,4),(12,5),(13,4),(13,5),(14,5),(14,6),(15,5),(15,6),(16,5),(16,6),(16,7),(17,5),(17,6),(17,7),(18,5),(18,6),(18,7),(18,8),(19,5),(19,6),(19,7),(19,8),(20,6),(20,7),(20,8),(20,9),(21,6),(21,7),(21,8),(21,9)]:=by decide+kernel
 rw[eq]
 exact collectCons pair10x4 (collectCons pair11x4 (collectCons pair12x4 (collectCons pair12x5 (collectCons pair13x4 (collectCons pair13x5 (collectCons pair14x5 (collectCons pair14x6 (collectCons pair15x5 (collectCons pair15x6 (collectCons pair16x5 (collectCons pair16x6 (collectCons pair16x7 (collectCons pair17x5 (collectCons pair17x6 (collectCons pair17x7 (collectCons pair18x5 (collectCons pair18x6 (collectCons pair18x7 (collectCons pair18x8 (collectCons pair19x5 (collectCons pair19x6 (collectCons pair19x7 (collectCons pair19x8 (collectCons pair20x6 (collectCons pair20x7 (collectCons pair20x8 (collectCons pair20x9 (collectCons pair21x6 (collectCons pair21x7 (collectCons pair21x8 (collectCons pair21x9 (collectNil))))))))))))))))))))))))))))))))
theorem middleBand:EqualSlice.Interior:=interior wideFamily fixedFamily
end PlaneBound.Feed
end
end

theorem OMA.solution : OMA.R_mo_506044_R3_H1_R2_H2_R2.H2 := by
  intro n k hk hn hlarge hband j hj
  have both := PlaneBound.Feed.middleBand n k hk hn hlarge hband
  rcases hj with rfl | rfl
  · exact both.1
  · exact both.2
