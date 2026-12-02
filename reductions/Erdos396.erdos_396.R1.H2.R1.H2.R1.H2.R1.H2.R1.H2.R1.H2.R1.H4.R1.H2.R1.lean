import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! Remove complete digit witnesses in the thin exponent layers
k ≤ log_p T < h, with k = b - log₂ b + 21 and b = log₂ B.
One residue modulo p and j-1 lower digits give an exponential saving
2^(-j) in layer j. Chebyshev's bound in dyadic intervals gives prime
reciprocal mass at most 12/j in that layer. The geometric total at all
eighteen sites costs at most T/(100B). The clipped global cubic
prime band costs a further T/(18B). The digit-box count uses the
residue-box construction attributed to @Hankyone in reduction #69456.

Credit: @JinhyeokYun -/

namespace WindowDigits396
open Finset
open scoped Classical

private theorem digit_mod (p c R r : ℕ) (hr : r ≤ R) :
    (c % p ^ (R + 1) / p ^ r) % p = (c / p ^ r) % p := by
  have hsplit : p ^ (R + 1) = p ^ r * p ^ (R + 1 - r) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))

private theorem box_card (p i : ℕ) (hp : 0 < p) (R : ℕ) :
    ((range (p ^ (R + 1))).filter fun c =>
        c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p).card ≤ ((p + 1) / 2) ^ R := by
  induction R with
  | zero =>
    rw [pow_zero]
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha1, ha2, -⟩ := mem_filter.mp ha
    obtain ⟨hb1, hb2, -⟩ := mem_filter.mp hb
    rw [mem_range, zero_add, pow_one] at ha1 hb1
    rw [Nat.mod_eq_of_lt ha1] at ha2
    rw [Nat.mod_eq_of_lt hb1] at hb2
    omega
  | succ R ih =>
    have hq : 0 < p ^ (R + 1) := pow_pos hp _
    refine le_trans (card_le_card_of_injOn
      (t := ((range (p ^ (R + 1))).filter fun c =>
        c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p) ×ˢ
          range ((p + 1) / 2))
      (fun c => (c % p ^ (R + 1), c / p ^ (R + 1))) ?_ ?_) ?_
    · intro c hc
      obtain ⟨hc1, hc2, hc3⟩ := mem_filter.mp hc
      rw [mem_range] at hc1
      have hdlt : c / p ^ (R + 1) < p := by
        apply Nat.div_lt_of_lt_mul
        rw [← pow_succ]
        exact hc1
      have htop := hc3 R (mem_range.mpr (Nat.lt_succ_self R))
      rw [Nat.mod_eq_of_lt hdlt] at htop
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), ?_, ?_⟩,
        mem_range.mpr (show c / p ^ (R + 1) < (p + 1) / 2 by omega)⟩
      · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero R))]
        exact hc2
      · intro r hr
        rw [mem_range] at hr
        rw [digit_mod p c R (r + 1) (by omega)]
        exact hc3 r (mem_range.mpr (by omega))
    · intro a _ b _ hab
      have h1 : a % p ^ (R + 1) = b % p ^ (R + 1) := congrArg Prod.fst hab
      have h2 : a / p ^ (R + 1) = b / p ^ (R + 1) := congrArg Prod.snd hab
      rw [← Nat.mod_add_div a (p ^ (R + 1)), ← Nat.mod_add_div b (p ^ (R + 1)), h1, h2]
    · rw [card_product, card_range, pow_succ]
      exact Nat.mul_le_mul_right _ ih

theorem progressive_bound :
  ∀ (X A D i p s : ℕ) (_ : p.Prime) (_ : p.Coprime A),
  ((range X).filter fun u => (A*u+D)%p=i ∧ ∀ r<s, 2*(((A*u+D)/p^(r+1))%p)<p).card ≤
        ((p+1)/2)^s * (X/p^(s+1)+1) := by
  intro X A D i p s hp hc
  classical
  let q := p^(s+1)
  have hq : 0 < q := pow_pos hp.pos _
  let Box := (range q).filter fun c => c%p=i ∧ ∀ r ∈ range s, 2*((c/p^(r+1))%p)<p
  have hb : Box.card ≤ ((p+1)/2)^s := box_card p i hp.pos s
  trans (Box ×ˢ range (X/q+1)).card
  · apply card_le_card_of_injOn (fun u => ((A*u+D)%q,u/q))
    · intro u hu
      obtain ⟨hlt,hres,hn⟩ := mem_filter.mp hu
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),?_,?_⟩,
        mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hlt).le))⟩
      · exact (Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : s+1 ≠ 0))).trans hres
      · intro r hr
        rw [show q=p^(s+1) by rfl, digit_mod p _ s (r+1) (by simpa using mem_range.mp hr)]
        exact hn r (mem_range.mp hr)
    · intro u _ v _ he
      have hr : A*u+D ≡ A*v+D [MOD q] := congrArg Prod.fst he
      have ht : u/q = v/q := congrArg Prod.snd he
      have ha : A*u ≡ A*v [MOD q] := Nat.ModEq.add_right_cancel' D hr
      have hres := Nat.ModEq.cancel_left_of_coprime (hc.pow_left (s+1)) ha
      have hu := Nat.mod_add_div u q
      have hv := Nat.mod_add_div v q
      change u%q = v%q at hres
      rw [hres,ht] at hu
      exact hu.symm.trans hv
  · rw [card_product,card_range]
    exact Nat.mul_le_mul_right _ hb

theorem binomial_loss (p d : ℕ) (hp : 2*d≤p) (pos : 0<p) :
    2^d*((p+1)/2)^d≤2*p^d := by
  have barrier (k : ℕ) (hk : k≤p) : (p-k)*(p+1)^k≤p^(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have prev := ih (by omega)
      have diff : p-k=(p-(k+1))+1 := by omega
      have dec : (p-(k+1))*(p+1)≤(p-k)*p := by rw [diff]; nlinarith only [Nat.sub_le p (k+1)]
      calc
        _ = ((p-(k+1))*(p+1))*(p+1)^k := by ring
        _ ≤ ((p-k)*p)*(p+1)^k := Nat.mul_le_mul_right _ dec
        _ = ((p-k)*(p+1)^k)*p := by ring
        _ ≤ _ := by simpa only [pow_succ p (k+1)] using Nat.mul_le_mul_right p prev
  have high := barrier d (by omega)
  have bin : (p+1)^d ≤ 2*p^d := by
    apply Nat.le_of_mul_le_mul_right (c:=p) _ pos
    have times := Nat.mul_le_mul_right ((p+1)^d) (show p≤2*(p-d) by omega)
    rw [pow_succ] at high
    nlinarith only [high,times]
  have scale : 2*((p+1)/2)≤p+1 := by omega
  exact ((mul_pow 2 ((p+1)/2) d).symm.le.trans (Nat.pow_le_pow_left scale d)).trans bin

theorem one_base (T A D i p d : ℕ) (pr : p.Prime) (cop : p.Coprime A)
    (fit : p^(d+1)≤T) (cut : 2*d≤p) :
    let F := (range T).filter fun u => (A*u+D)%p=i ∧ ∀ r<d, 2*(((A*u+D)/p^(r+1))%p)<p
    2^d*F.card*p≤4*T := by
  intro F
  have cnt := progressive_bound T A D i p d pr cop
  change F.card≤((p+1)/2)^d*(T/p^(d+1)+1) at cnt
  have cent := binomial_loss p d cut pr.pos
  have rounds : (T/p^(d+1)+1)*p^(d+1)≤2*T := by
    nlinarith only [Nat.div_mul_le_self T (p^(d+1)),fit]
  calc
    _ ≤ (2^d*((p+1)/2)^d)*((T/p^(d+1)+1)*p) := by
      nlinarith only [Nat.mul_le_mul_right (2^d*p) cnt]
    _ ≤ (2*p^d)*((T/p^(d+1)+1)*p) := Nat.mul_le_mul_right _ cent
    _ ≤ _ := by rw [pow_succ] at rounds ⊢; nlinarith only [rounds]

end WindowDigits396

namespace LogDyadic396
open Finset
open scoped Classical

theorem one {X Y l : ℕ} (base : 2^l≤X) (top : Y≤2*X) :
    (l:ℝ)*(∑p∈(Ioc X Y).filter Nat.Prime,(p:ℝ)⁻¹)≤4 := by
  let P := (Ioc X Y).filter Nat.Prime
  have xp : 0<X := (pow_pos (by decide) _).trans_le base
  have xr : 0<(X:ℝ) := by exact_mod_cast xp
  have cnt : l*P.card≤4*X := (SquareSieveBounds396.chebyshev_band (u:=Y) base).trans
    (by omega)
  have step (p : ℕ) (hp : p∈P) : (p:ℝ)⁻¹≤(X:ℝ)⁻¹ := by
    exact inv_anti₀ xr (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1.le)
  have mass : (∑p∈P,(p:ℝ)⁻¹)≤(P.card:ℝ)/X := by
    simpa [div_eq_mul_inv] using Finset.sum_le_sum step
  apply (mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg l)).trans
  rw [←mul_div_assoc,div_le_iff₀ xr]
  exact_mod_cast cnt

theorem blocks {X l : ℕ} (base : 2^l≤X) (j : ℕ) :
    (l:ℝ)*(∑p∈(Ioc X (X*2^j)).filter Nat.Prime,(p:ℝ)⁻¹)≤4*(j:ℝ) := by
  have xp : 0<X := (pow_pos (by decide) _).trans_le base
  induction j with
  | zero => simp
  | succ j ih =>
    let U := X*2^j
    have xu : X≤U := Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
    have next : X*2^(j+1)=2*U := by dsimp [U]; ring
    have part : (Ioc X (2*U)).filter Nat.Prime =
        (Ioc X U).filter Nat.Prime ∪ (Ioc U (2*U)).filter Nat.Prime := by
      ext p
      simp only [mem_filter,mem_Ioc,mem_union]
      constructor
      · rintro ⟨⟨lo,hi⟩,pr⟩
        rcases le_or_gt p U with h | h
        · exact Or.inl ⟨⟨lo,h⟩,pr⟩
        · exact Or.inr ⟨⟨h,hi⟩,pr⟩
      · rintro (⟨⟨lo,hi⟩,pr⟩ | ⟨⟨lo,hi⟩,pr⟩)
        · exact ⟨⟨lo,by omega⟩,pr⟩
        · exact ⟨⟨by omega,hi⟩,pr⟩
    have dis : Disjoint ((Ioc X U).filter Nat.Prime) ((Ioc U (2*U)).filter Nat.Prime) := by
      apply disjoint_left.mpr
      intro p hp hq
      exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp hp).1).2) (mem_Ioc.mp (mem_filter.mp hq).1).1
    have bound := one (base.trans xu) (show 2*U≤2*U from le_rfl)
    rw [next,part,sum_union dis,mul_add]
    change (l:ℝ)*(∑p∈(Ioc X U).filter Nat.Prime,(p:ℝ)⁻¹)≤4*(j:ℝ) at ih
    push_cast
    linarith

end LogDyadic396

namespace CarryLayer396
open Finset
open scoped Classical

/-- The primes with floor(log_p T)=j have reciprocal mass at most 12/j.
The numerical size condition is satisfied throughout the event horizon. -/
theorem mass {T j : ℕ} (jp : 0<j) (tp : 0<T)
    (room : j*(j+1)≤Nat.log 2 T) (P : Finset ℕ)
    (prime : ∀p∈P,p.Prime) (layer : ∀p∈P,p^j≤T ∧ T<p^(j+1)) :
    (j:ℝ)*(∑p∈P,(p:ℝ)⁻¹)≤12 := by
  let a := Nat.log 2 T
  let e := a/(j+1)
  let f := a/j+1
  have je : j≤e := (Nat.le_div_iff_mul_le (by omega)).mpr room
  have ep : 0<e := jp.trans_le je
  have ef : e≤f := by
    have h : a/(j+1)≤a/j := Nat.div_le_div_left (show j≤j+1 by omega) jp
    dsimp [e,f]
    omega
  have len : (f-e)*j≤3*e := by
    have hj := Nat.div_mul_le_self a j
    have he := Nat.mod_add_div a (j+1)
    have rem := Nat.mod_lt a (by omega : 0<j+1)
    change a%(j+1)+(j+1)*e=a at he
    have fbound : f*j≤a+j := by dsimp [f]; nlinarith only [hj]
    have delta := Nat.sub_add_cancel ef
    nlinarith only [fbound,he,rem,je,Nat.mul_le_mul_left j delta.le,Nat.mul_le_mul_left j delta.symm.le]
  have lower : 2^a≤T := Nat.pow_log_le_self 2 tp.ne'
  have upper : T<2^(a+1) := Nat.lt_pow_succ_log_self (by decide : 1<2) _
  have edge : (2^e)*2^(f-e)=2^f := by rw [←pow_add,Nat.add_sub_of_le ef]
  let A := (Ioc (2^e) ((2^e)*2^(f-e))).filter Nat.Prime
  have sub : P⊆A := by
    intro p hp
    obtain ⟨lo,hi⟩ := layer p hp
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨?_,?_⟩,prime _ hp⟩
    · by_contra! bad
      have exp : e*(j+1)≤a := Nat.div_mul_le_self a (j+1)
      have pbound := Nat.pow_le_pow_left bad (j+1)
      rw [←pow_mul] at pbound
      exact hi.not_ge (pbound.trans ((Nat.pow_le_pow_right (by decide : 0<2) exp).trans lower))
    · rw [edge]
      by_contra! bad
      have r := Nat.mod_lt a jp
      have h := Nat.mod_add_div a j
      have exp : a+1≤f*j := by dsimp [f]; nlinarith only [r,h]
      have pbound := Nat.pow_le_pow_left bad.le j
      rw [←pow_mul] at pbound
      exact upper.not_ge ((Nat.pow_le_pow_right (by decide : 0<2) exp).trans (pbound.trans lo))
  have mono := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p:ℝ)⁻¹) sub (fun p _ _ => by positivity)
  have bound := LogDyadic396.blocks (X:=2^e) (l:=e) le_rfl (f-e)
  have inter : (e:ℝ)*(∑ p∈P,(p:ℝ)⁻¹)≤4*((f-e:ℕ):ℝ) :=
    (mul_le_mul_of_nonneg_left mono (Nat.cast_nonneg e)).trans bound
  have ll : ((f-e:ℕ):ℝ)*(j:ℝ)≤3*(e:ℝ) := by exact_mod_cast len
  apply le_of_mul_le_mul_left (a:=(e:ℝ)) _ (by exact_mod_cast ep)
  nlinarith only [mul_le_mul_of_nonneg_right inter (Nat.cast_nonneg j),ll]

/-- A single exponent layer of passing digit witnesses over all sites.
The area of the base-p digit box and the thin prime interval both enter. -/
theorem witnesses {T A C j : ℕ} (jp : 0<j) (tp : 0<T)
    (room : j*(j+1)≤Nat.log 2 T) (P : Finset ℕ) (prime : ∀p∈P,p.Prime)
    (cop : ∀p∈P,p.Coprime A) (digitsFit : ∀p∈P,2*(j-1)≤p)
    (layer : ∀p∈P,p^j≤T ∧ T<p^(j+1)) :
    let U := (range T).filter fun u => ∃i<18,∃p∈P,(A*u+C)%p=i ∧
      ∀r<j-1,2*(((A*u+C)/p^(r+1))%p)<p
    j*2^j*U.card≤1728*T := by
  classical
  intro U
  let F (i p : ℕ) := (range T).filter fun u => (A*u+C)%p=i ∧ ∀r<j-1,2*(((A*u+C)/p^(r+1))%p)<p
  have each (i p : ℕ) (hp : p∈P) : ((2:ℝ)^j)*((F i p).card:ℝ)≤8*(T:ℝ)*(p:ℝ)⁻¹ := by
    have h := WindowDigits396.one_base T A C i p (j-1) (prime _ hp) (cop _ hp)
      (by rw [Nat.sub_add_cancel jp]; exact (layer _ hp).1) (digitsFit _ hp)
    change 2^(j-1)*(F i p).card*p≤4*T at h
    have eq : (2:ℕ)^j=2^(j-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel jp]
    have raw : 2^j*(F i p).card*p≤8*T := by rw [eq]; nlinarith only [h]
    rw [←div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast (prime _ hp).pos)]
    exact_mod_cast raw
  have L := mass jp tp room P prime layer
  have site (i : ℕ) : (j:ℝ)*(2:ℝ)^j*((P.biUnion (F i)).card:ℝ)≤96*T := by
    have ct : ((P.biUnion (F i)).card:ℝ)≤∑p∈P,((F i p).card:ℝ) := by exact_mod_cast (card_biUnion_le (s:=P) (t:=F i))
    have a := sum_le_sum (fun p hp => each i p hp)
    rw [←mul_sum,←mul_sum] at a
    nlinarith only [mul_le_mul_of_nonneg_left ct (by positivity : (0:ℝ)≤j*(2:ℝ)^j),
      mul_le_mul_of_nonneg_left a (Nat.cast_nonneg j),mul_le_mul_of_nonneg_left L (by positivity : (0:ℝ)≤8*T)]
  have sub : U⊆(range 18).biUnion fun i => P.biUnion (F i) := by
    intro u hu
    simp only [U,mem_filter] at hu
    obtain ⟨ut,i,hi,p,hp,mod,digits⟩ := hu
    exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨ut,mod,digits⟩⟩⟩
  have sn (i : ℕ) : j*2^j*(P.biUnion (F i)).card≤96*T := by exact_mod_cast site i
  calc
    _ ≤ j*2^j*(∑i∈range 18,(P.biUnion (F i)).card) := Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑i∈range 18,j*2^j*(P.biUnion (F i)).card := mul_sum ..
    _ ≤ ∑_i∈range 18,96*T := sum_le_sum fun i _ => sn i
    _ = _ := by simp; ring

end CarryLayer396

namespace CarryTail396
open Finset
open scoped Classical

theorem geometric (k n C : ℕ) (f : ℕ→ℕ)
    (each : ∀i<n,(k+i)*2^(k+i)*f (k+i)≤C) :
    k*2^k*(∑i∈range n,f (k+i))≤2*C := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    have head := each 0 (by omega)
    simp only [Nat.add_zero] at head
    have later : ∀i<n,(k+1+i)*2^(k+1+i)*f (k+1+i)≤C := by
      intro i hi
      simpa only [show k+(i+1)=k+1+i by omega] using each (i+1) (by omega)
    have rest := ih (k+1) later
    rw [Finset.sum_range_succ',Nat.add_zero]
    have eq : (∑i∈range n,f (k+(i+1)))=∑i∈range n,f (k+1+i) :=
      sum_congr rfl fun i _ => congrArg f (by omega)
    rw [eq,pow_succ] at *
    nlinarith only [head,rest,Nat.zero_le (2^k*(∑i∈range n,f (k+1+i)))]

theorem progression (B T A C k h : ℕ) (kt : 0<k) (kh : k≤h)
    (tp : 0<T) (space : h*(h+1)≤Nat.log 2 T) (shift : 2*h≤B) :
    let U := (range T).filter fun u => ∃i<18,∃p : ℕ,p.Prime ∧ B<p ∧ p.Coprime A ∧
      p^k≤T ∧ T<p^h ∧ (A*u+C)%p=i ∧ ∀r : ℕ,2*(((A*u+C)/p^(r+1))%p)<p
    k*2^k*U.card≤3456*T := by
  classical
  intro U
  let P (j : ℕ) := (range (T+1)).filter fun p => p.Prime ∧ B<p ∧ p.Coprime A ∧ p^j≤T ∧ T<p^(j+1)
  let F (j : ℕ) := (range T).filter fun u => ∃i<18,∃p∈P j,(A*u+C)%p=i ∧
    ∀r<j-1,2*(((A*u+C)/p^(r+1))%p)<p
  have one (j : ℕ) (low : k≤j) (high : j<h) : j*2^j*(F j).card≤1728*T := by
    apply CarryLayer396.witnesses (by omega) tp
      ((Nat.mul_le_mul high.le (by omega : j+1≤h+1)).trans space) (P j)
    · exact fun p hp => (mem_filter.mp hp).2.1
    · exact fun p hp => (mem_filter.mp hp).2.2.2.1
    · intro p hp
      have b := (mem_filter.mp hp).2.2.1
      omega
    · exact fun p hp => (mem_filter.mp hp).2.2.2.2
  have inc : U⊆(range (h-k)).biUnion fun i => F (k+i) := by
    intro u hu
    simp only [U,mem_filter] at hu
    obtain ⟨ut,i,hi,p,pr,b,cp,fit,overH,mod,digits⟩ := hu
    let j := Nat.log p T
    have lo : k≤j := (Nat.le_log_iff_pow_le pr.one_lt tp.ne').mpr fit
    have up : j<h := (Nat.log_lt_iff_lt_pow pr.one_lt tp.ne').mpr overH
    have pT : p≤T := (show p≤p^k from (by simpa only [pow_one] using Nat.pow_le_pow_right pr.pos kt)).trans fit
    have pm : p∈P j := mem_filter.mpr ⟨mem_range.mpr (by omega),pr,b,cp,Nat.pow_log_le_self p tp.ne',
      Nat.lt_pow_succ_log_self pr.one_lt _⟩
    refine mem_biUnion.mpr ⟨j-k,mem_range.mpr (by omega),?_⟩
    rw [Nat.add_sub_of_le lo]
    simp only [F,mem_filter]
    exact ⟨ut,i,hi,p,pm,mod,fun r _ => digits r⟩
  have total := (card_le_card inc).trans card_biUnion_le
  have bound := geometric k (h-k) (1728*T) (fun j => (F j).card) (fun i hi =>
    one _ (by omega) (by omega))
  exact (Nat.mul_le_mul_left _ total).trans (by simpa only [←Nat.mul_assoc] using bound)

end CarryTail396

namespace CarryWindow396
open Finset
open scoped Classical

private theorem linearpow (k : ℕ) (kpos : 1≤k) : 2*k≤2^k := by
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le kpos
  subst k
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.add_succ,pow_succ]; omega

set_option maxHeartbeats 600000 in
theorem parameters {B T : ℕ} (large : 2^4096≤B) (fac : B.factorial≤T) :
    let b := Nat.log 2 B
    let r := Nat.log 2 b
    let k := b-r+21
    let h := 2*b+15
    0<k ∧ k≤h ∧ 2*h≤B ∧ h*(h+1)≤Nat.log 2 T ∧ 345600*B≤k*2^k := by
  intro b r k h
  have bp := (pow_pos (by decide) _).trans_le large
  have tp := (Nat.factorial_pos _).trans_le fac
  have lift (n x : ℕ) (pos : 0<n) (e : 2^x≤n) : x≤Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by decide : 1<2) pos.ne').mpr e
  have blo : 4096≤b := lift B 4096 bp large
  have bpos : 0<b := by omega
  have rpos : 1≤r := lift b 1 bpos (by omega)
  have below : 2^r≤b := Nat.pow_log_le_self 2 bpos.ne'
  have small := (linearpow r rpos).trans below
  have eq : k+r=b+21 := by dsimp [k]; omega
  have two : 2^r≤2*k := below.trans (by omega)
  have slow (j : ℕ) : 18*(8+j)≤2^(8+j) := by
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.add_succ,pow_succ]; omega
  have lg : 18*b≤B := by
    have t := slow (b-8)
    rw [Nat.add_sub_of_le (by omega : 8≤b)] at t
    exact t.trans (Nat.pow_log_le_self 2 bp.ne')
  have room : h*(h+1)≤(b-2)*B := by
    have s1 : h≤3*b := by dsimp [h]; omega
    have s2 : h+1≤3*b := by dsimp [h]; omega
    have s3 : b≤2*(b-2) := by omega
    nlinarith only [Nat.mul_le_mul s1 s2,Nat.mul_le_mul_left (9*b) s3,
      Nat.mul_le_mul_left (b-2) lg]
  have arith (a c z y X : ℕ) (room : 4096≤a) (order : 2*c≤a)
      (pick : z+c=a+21) (bound : y=2*a+15) (strong : 18*a≤X) :
      0<z ∧ z≤y ∧ 2*y≤X := by omega
  obtain ⟨kpos,kh,shift⟩ := arith b r k h B blo small eq rfl lg
  refine ⟨kpos,kh,shift,
    room.trans (lift T _ tp ((FactorialHorizon396.factorial_lower B).trans fac)),?_⟩
  apply Nat.le_of_mul_le_mul_right (c:=2^r) _ (pow_pos (by decide) _)
  calc
    _ ≤ (2:ℕ)^19*2^(b+1)*2^r := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (Nat.lt_pow_succ_log_self (by decide : 1<2) B).le)
    _ = 2^(b+20)*2^r := by rw [←pow_add,show 19+(b+1)=b+20 by omega]
    _ ≤ 2^(b+20)*(2*k) := Nat.mul_le_mul_left _ two
    _ = (k*2^k)*2^r := by rw [Nat.mul_assoc k,←pow_add,eq,show b+21=(b+20)+1 by omega,pow_succ]; ring

theorem all_digits {p n i v : ℕ} (pr : p.Prime) (lo : i<p) (repr : n=i+p*v)
    (jump : Nat.log p (2*n)=Nat.log p n)
    (low : ∀ j<Nat.log p n-1, 2*((v/p^j)%p)<p) :
    ∀ r : ℕ, 2*((n/p^(r+1))%p)<p := by
  intro r
  by_cases before : r<Nat.log p n-1
  · have first : n/p=v := by rw [repr,Nat.add_mul_div_left _ _ pr.pos,Nat.div_eq_of_lt lo,zero_add]
    rw [pow_succ',←Nat.div_div_eq_div_mul,first]
    exact low r before
  · have exp := Nat.lt_pow_succ_log_self pr.one_lt (2*n)
    rw [jump] at exp
    have roof : 2*n<p^(r+2) := exp.trans_le (Nat.pow_le_pow_right pr.pos (by omega))
    have rem := Nat.mod_le (n/p^(r+1)) p
    by_contra! bad
    have mul := Nat.mul_le_mul_left (p^(r+1)) (bad.trans (Nat.mul_le_mul_left 2 rem))
    rw [show r+2=(r+1)+1 by omega,pow_succ] at roof
    nlinarith only [mul,roof,Nat.div_mul_le_self n (p^(r+1))]

theorem full_digits (B T : ℕ) (big : 2^4096≤B) (fac : B.factorial≤T) :
  let M := 2431*Nat.factorial 18
  let _A := M*B.factorial
  let n (u : ℕ) := M*(B.factorial*(u+1))-1
  let q (u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  let b := Nat.log 2 B
  let h := 2*b+15
  let k := b-Nat.log 2 b+21
  let W := (range T).filter fun u => ∃i<18,∃p w : ℕ,p.Prime ∧ B<p ∧ p*w=q u i ∧
    T<p^h ∧ p^k≤T ∧ Nat.log p (2*n u)=Nat.log p (n u) ∧
    ∀j<Nat.log p (n u)-1,2*((((i+1)*w)/p^j)%p)<p
  100*B*W.card≤T := by
  classical
  intro M A n q b h k W
  obtain ⟨kp,kh,shift,space,price⟩ := parameters big fac
  let U := (range T).filter fun u => ∃i<18,∃p : ℕ,p.Prime ∧ B<p ∧ p.Coprime A ∧
    p^k≤T ∧ T<p^h ∧ (A*u+(A-1))%p=i ∧ ∀r : ℕ,2*(((A*u+(A-1))/p^(r+1))%p)<p
  have total := CarryTail396.progression B T A (A-1) k h kp kh ((Nat.factorial_pos _).trans_le fac) space shift
  change k*2^k*U.card≤3456*T at total
  have sub : W⊆U := by
    intro u hu
    simp only [W,mem_filter] at hu
    obtain ⟨ut,i,si,p,w,pr,pb,pw,high,mid,jump,low⟩ := hu
    have posA : 0<A := Nat.mul_pos (by decide : 0<2431*Nat.factorial 18) (Nat.factorial_pos _)
    have form : n u=A*u+(A-1) := by
      change M*(B.factorial*(u+1))-1=A*u+(A-1)
      rw [←Nat.mul_assoc,show M*B.factorial=A by rfl,Nat.mul_succ,Nat.add_sub_assoc (show 1≤A by omega)]
    have posq : 0<M/(i+1)*(B.factorial*(u+1)) := by
      have coeff := OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1.coefficients i (mem_range.mpr si)
      exact Nat.mul_pos (show 0<M/(i+1) by have : 2≤M/(i+1) := coeff.2.1; omega)
        (Nat.mul_pos (Nat.factorial_pos _) (by omega))
    have qe : q u i+1=M/(i+1)*(B.factorial*(u+1)) := Nat.sub_add_cancel posq
    have coeff := OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1.coefficients i (mem_range.mpr si)
    have eqA : A*(u+1)=(i+1)*(q u i+1) := by
      rw [qe,←Nat.mul_assoc,(show (i+1)*(M/(i+1))=M from coeff.1)]
      exact Nat.mul_assoc ..
    let v := (i+1)*w
    have linear : A*(u+1)=p*v+(i+1) := by rw [eqA,←pw]; dsimp [v]; ring
    have repr : n u=i+p*v := by
      change M*(B.factorial*(u+1))-1=i+p*v
      rw [←Nat.mul_assoc,show M*B.factorial=A from rfl,linear]; omega
    have cop : p.Coprime A := by
      apply pr.coprime_iff_not_dvd.mpr
      intro bad
      have div := bad.trans (dvd_mul_right A (u+1))
      rw [linear] at div
      have small := (Nat.dvd_add_right (dvd_mul_right p v)).mp div
      have le := Nat.le_of_dvd (show 0 < i+1 by omega) small
      omega
    simp only [U,mem_filter]
    rw [←form]
    refine ⟨ut,i,si,p,pr,pb,cop,mid,high,?_,fun r => all_digits pr (by omega) repr jump low r⟩
    rw [repr,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have p : 345600*B≤k*2^k := price
  nlinarith only [total,Nat.mul_le_mul_right W.card p,Nat.mul_le_mul_left (k*2^k) (card_le_card sub)]

end CarryWindow396

namespace LogCross396
open Finset
open scoped Classical

/-- An inadmissible top digit forces a genuine power crossing. When the
base has already passed the window cutoff its exponent is less than 2D. -/
theorem crossing {p n T D : ℕ} (pr : p.Prime) (sq : p^2≤n) (size : 2*n≤T^2)
    (large : T<p^D) (ne : Nat.log p (2*n)≠Nat.log p n) :
    ∃ k : ℕ, 3≤k ∧ k<2*D ∧ n<p^k ∧ p^k≤2*n := by
  have np := (pow_pos pr.pos 2).trans_le sq
  have l2 := (Nat.le_log_iff_pow_le pr.one_lt np.ne').mpr sq
  let k := Nat.log p n+1
  have lo : n<p^k := Nat.lt_pow_succ_log_self pr.one_lt _
  have mono : Nat.log p n≤Nat.log p (2*n) := Nat.log_mono_right (by omega)
  have hi : p^k≤2*n := (Nat.le_log_iff_pow_le pr.one_lt (by omega)).mp
    (show k≤Nat.log p (2*n) by dsimp [k]; omega)
  have edge : T^2<p^(2*D) := by
    rw [Nat.mul_comm 2 D, pow_mul]
    exact Nat.pow_lt_pow_left large (by decide)
  refine ⟨k,by dsimp [k]; omega,?_,lo,hi⟩
  by_contra! bad
  exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right pr.pos bad)) ((hi.trans size).trans_lt edge)

theorem pair_size {p q T : ℕ} (pr : p.Prime) (qr : q.Prime)
    {j k : ℕ} (hj : 4≤j) (hk : 4≤k) (pj : p^j≤T^2) (qk : q^k≤T^2) :
    p*q≤T := by
  have reduce (x n : ℕ) (pos : 0<x) (h : 4≤n) (cap : x^n≤T^2) : x^2≤T := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right pos h).trans cap
  have pcap := reduce p j pr.pos hj pj
  have qcap := reduce q k qr.pos hk qk
  rcases le_total p q with h | h
  · exact (Nat.mul_le_mul_right q h).trans (by simpa [pow_two] using qcap)
  · exact (Nat.mul_le_mul_left p h).trans (by simpa [pow_two] using pcap)

/-- The union over all eighteen sites of cubic crossings costs at most
T/(18B), using the earlier formal Chebyshev estimate at two thirds of its parameter. -/
theorem cubes {A B T : ℕ} (fac : B.factorial≤A) (hB : 2^4096≤B) (hT : 1024*A≤T)
    (c : ℕ→ℕ) (U : Finset ℕ)
    (cop : ∀ i∈range 18, ∀ p : ℕ, p.Prime → B<p → p.Coprime (c i))
    (cover : ∀ u∈U, ∃ i∈range 18, ∃ p : ℕ, p.Prime ∧ B<p ∧
      p^3≤2*A*T ∧ A*(u+1)≤p^3 ∧ c i*(u+1)≡1 [MOD p]) :
    18*B*U.card≤T := by
  classical
  let Y := Nat.nthRoot 3 (2*A*T)
  let P := (Ioc B Y).filter Nat.Prime
  let hit (i p : ℕ) := (range (p^3/A)).filter fun u => c i*(u+1) ≡ 1 [MOD p]
  have ap : 0<A := (Nat.factorial_pos _).trans_le fac
  have tp : 2≤T := by omega
  have bp : 0<B := (pow_pos (by decide) _).trans_le hB
  have explift (k : ℕ) (e : 2^k≤B) : k≤Nat.log 2 B :=
    (Nat.le_log_iff_pow_le (by decide : 1<2) bp.ne').mpr e
  have bigexp := explift 4096 hB
  have fexp : 2^(4000*B)≤A :=
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_right B
      (show 4000≤Nat.log 2 B-2 by omega))).trans ((FactorialHorizon396.factorial_lower B).trans fac)
  have exp : 2^(4000*(2*B/3))≤Y := by
    apply (Nat.le_nthRoot_iff (by decide)).mpr
    rw [←pow_mul]
    calc
      (2:ℕ)^((4000*(2*B/3))*3) ≤ 2^(4000*B+4000*B) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 2*A*T := by rw [pow_add]; nlinarith only [Nat.mul_le_mul fexp (fexp.trans (by omega : A≤T)),Nat.zero_le (A*T)]
  have yp : 0<Y := (pow_pos (by decide) _).trans_le exp
  have sq : Y^3≤2*A*T := Nat.pow_nthRoot_le (.inl (by decide))
  have yt : 32*Y≤T := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
    nlinarith only [Nat.mul_le_mul_right (64*T) hT,Nat.mul_le_mul_left (T*T) (show 64≤T by omega),Nat.mul_le_mul_left 32768 sq]
  have big10 : 100≤B := (show 100≤2^7 by decide).trans
    ((Nat.le_log_iff_pow_le (by decide : 1<2) bp.ne').mp (by omega : 7≤Nat.log 2 B))
  have dens0 := UniformPair396.prime_cut (B:=2*B/3) (by omega) exp
  have sub : P⊆(Ioc (2*B/3) Y).filter Nat.Prime := by
    intro p hp
    obtain ⟨h,pr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(show 2*B/3≤B by omega).trans_lt (mem_Ioc.mp h).1,(mem_Ioc.mp h).2⟩,pr⟩
  have dens : 660*B*P.card≤Y := (Nat.mul_le_mul (by omega : 660*B≤1000*(2*B/3)) (card_le_card sub)).trans dens0
  have inc : U⊆(range 18).biUnion fun i => P.biUnion (hit i) := by
    intro u hu
    obtain ⟨i,hi,p,pr,b,pc,cut,cong⟩ := cover u hu
    have pm : p∈P := mem_filter.mpr ⟨mem_Ioc.mpr ⟨b,(Nat.le_nthRoot_iff (by decide)).mpr pc⟩,pr⟩
    have us : u+1≤p^3/A := (Nat.le_div_iff_mul_le ap).mpr (by simpa only [Nat.mul_comm] using cut)
    exact mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨p,pm,mem_filter.mpr ⟨mem_range.mpr (by omega),cong⟩⟩⟩
  have each (i : ℕ) (hi : i∈range 18) (p : ℕ) (hp : p∈P) : (hit i p).card≤2*T/Y+1 := by
    obtain ⟨band,pr⟩ := mem_filter.mp hp
    apply (OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1.congruence_count (c i) (p^3/A) p (cop i hi p pr (mem_Ioc.mp band).1)).trans
    apply Nat.add_le_add_right
    rw [Nat.div_div_eq_div_mul,Nat.mul_comm A p,←Nat.div_div_eq_div_mul,show p^3=p^2*p by ring,Nat.mul_div_cancel _ pr.pos]
    apply (Nat.le_div_iff_mul_le yp).mpr
    apply Nat.le_of_mul_le_mul_right (c:=A) _ ap
    have one := Nat.div_mul_le_self (p^2) A
    have two := Nat.pow_le_pow_left (mem_Ioc.mp band).2 2
    nlinarith only [Nat.mul_le_mul_right Y (one.trans two),sq]
  have row (i : ℕ) (hi : i∈range 18) : (P.biUnion (hit i)).card≤P.card*(2*T/Y+1) := by
    apply card_biUnion_le.trans ((sum_le_sum (each i hi)).trans_eq ?_)
    simp
  have cb : U.card≤18*(P.card*(2*T/Y+1)) := calc
    _ ≤ _ := (card_le_card inc).trans card_biUnion_le
    _ ≤ ∑ _i∈range 18,P.card*(2*T/Y+1) := sum_le_sum row
    _ = _ := by simp
  have all := Nat.mul_le_mul_right (2*T/Y+1) dens
  have floor := Nat.div_mul_le_self (2*T) Y
  nlinarith only [Nat.mul_le_mul_left (18*B) cb,all,floor,yt,Nat.zero_le (B*P.card*(2*T/Y+1))]

/-- Apply the cubic estimate directly to the eighteen original residuals.
The band is deliberately allowed to extend to the global upper endpoint
2AT, so it includes every row with a true crossing at any site. -/
theorem official_cubes (B T : ℕ) (large : 2^4096≤B) :
    let M := 2431*Nat.factorial 18
    let A := M*B.factorial
    let q (u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
    let K := (range T).filter fun u => ∃i<18, ∃p : ℕ, p.Prime ∧ B<p ∧ p∣q u i ∧
      A*(u+1)≤p^3 ∧ p^3≤2*A*T
    1024*A≤T → 18*B*K.card≤T := by
  classical
  intro M A q K span
  let c := fun i => M/(i+1)*B.factorial
  have bp : 0<B := (pow_pos (by decide) _).trans_le large
  have lift (k : ℕ) (pow : 2^k≤B) : k≤Nat.log 2 B :=
    (Nat.le_log_iff_pow_le (by decide : 1<2) bp.ne').mpr pow
  have lg := lift 4096 large
  have h35 : 35≤B := (show 35≤2^6 by decide).trans
    ((Nat.le_log_iff_pow_le (by decide : 1<2) bp.ne').mp (by omega : 6≤Nat.log 2 B))
  have fac : B.factorial≤A := Nat.le_mul_of_pos_left _ (by decide : 0<2431*Nat.factorial 18)
  apply cubes fac large span c
  · intro i hi p pr b
    have cp := OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1.coprime_sq_coeff h35 hi pr b
    exact cp.of_dvd_left (dvd_pow_self _ (by decide : 2≠0))
  · intro u hu
    obtain ⟨i,hi,p,pr,b,pd,lo,up⟩ := (mem_filter.mp hu).2
    have ih : 2≤M/(i+1) := (OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1.coefficients i (mem_range.mpr hi)).2.1
    have coeff : 0<c i := Nat.mul_pos (show 0<M/(i+1) by omega) (Nat.factorial_pos _)
    have pos : 0<c i*(u+1) := Nat.mul_pos coeff (by omega)
    refine ⟨i,mem_range.mpr hi,p,pr,b,up,lo,?_⟩
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' pos).mpr
    simpa only [c,Nat.mul_assoc] using pd

end LogCross396

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ B T : ℕ, 2^4096≤B →
  let M := 2431 * Nat.factorial 18
  let A := M*B.factorial
  let n (u : ℕ) := M*(B.factorial*(u+1))-1
  let q (u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  let S := (range T).filter fun u => ∀ i∈range 18, ∀ p : ℕ,
    p.Prime → B < p → p∣q u i → p^2 ≤ n u+n u
  let h := 2*Nat.log 2 B+15
  let digits (u i p w : ℕ) : Prop := T < p^h ∧ p^2 ≤ n u ∧
    Nat.log p (2*n u)=Nat.log p (n u) ∧
    ∀ j < Nat.log p (n u)-1, 2*((((i+1)*w)/p^j)%p) < p
  let triples := S.filter fun u => ∃ i < 18, ∃ p r s : ℕ, p.Prime ∧ B < p ∧ r.Prime ∧ B < r ∧
    r ≤ s ∧ p*(r*s)=q u i ∧ digits u i p (r*s)
  let C : ℕ := 20*2736
  let cell := fun j : ℕ => (range T).filter fun u =>
    ∃ i < 18, ∃ p : ℕ, p.Prime ∧ B < p ∧ p∣q u i ∧ p^(j+2) ≤ 1024*n u ∧ n u ≤ 1024*p^(j+2)
  let deep := fun m => ((range (2*h)).filter (fun j=>m ≤ j)).biUnion cell
  let E := (range T).filter (fun u => ∃ i < 18, ¬Squarefree (q u i))
  let V := (range T).filter fun u => ∃ i<18, ∃ p r s : ℕ, p.Prime ∧ p≤r ∧ p ≤ s ∧
    r≤2*p ∧ s≤2*p ∧ p*r*s=q u i
  let W := (range T).filter fun u => ∃ i<18, ∃ p w : ℕ, p.Prime ∧ B<p ∧ p*w=q u i ∧
    T<p^h ∧ p^(Nat.log 2 B-Nat.log 2 (Nat.log 2 B)+21)≤T ∧ Nat.log p (2*n u)=Nat.log p (n u) ∧
    ∀ j<Nat.log p (n u)-1, 2*((((i+1)*w)/p^j)%p)<p
  let K := (range T).filter fun u => ∃i<18, ∃p : ℕ, p.Prime ∧ B<p ∧ p∣q u i ∧
    A*(u+1)≤p^3 ∧ p^3≤2*A*T
  T≤A^2 →
  Nat.log B.factorial T < 7*(72*C+20) →
  (69 ≤ B ∧ (216 < B ∨ (Real.log ((A*T:ℕ):ℝ))^2 < 40000*(A:ℝ))) →
  36*(T/B+Nat.sqrt (A*T)+1) < S.card →
  (∀ m ≤ 2*h, m=0 ∨ 2^(2*(16*m*C+2*(m+8))+1) ≤ B →
    T < (if m=0 then 2*B else 4*B)*(deep m).card) →
  ((((triples \ E) \ V) \ W) \ K).card + T/B + T/(100*B) + T/(18*B) ≤ S.card/2

def H2 : Prop := ∀ B T : ℕ, 2^4096≤B →
  let M := 2431 * Nat.factorial 18
  let A := M*B.factorial
  let n (u : ℕ) := M*(B.factorial*(u+1))-1
  let q (u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  let S := (range T).filter fun u => ∀ i∈range 18, ∀ p : ℕ,
    p.Prime → B < p → p∣q u i → p^2 ≤ n u+n u
  let h := 2*Nat.log 2 B+15
  let digits (u i p w : ℕ) : Prop := T < p^h ∧ p^2 ≤ n u ∧
    Nat.log p (2*n u)=Nat.log p (n u) ∧
    ∀ j < Nat.log p (n u)-1, 2*((((i+1)*w)/p^j)%p) < p
  let triples := S.filter fun u => ∃ i < 18, ∃ p r s : ℕ, p.Prime ∧ B < p ∧ r.Prime ∧ B < r ∧
    r ≤ s ∧ p*(r*s)=q u i ∧ digits u i p (r*s)
  let C : ℕ := 20*2736
  let cell := fun j : ℕ => (range T).filter fun u =>
    ∃ i < 18, ∃ p : ℕ, p.Prime ∧ B < p ∧ p∣q u i ∧ p^(j+2) ≤ 1024*n u ∧ n u ≤ 1024*p^(j+2)
  let deep := fun m => ((range (2*h)).filter (fun j=>m ≤ j)).biUnion cell
  let E := (range T).filter (fun u => ∃ i < 18, ¬Squarefree (q u i))
  let V := (range T).filter fun u => ∃ i<18, ∃ p r s : ℕ, p.Prime ∧ p≤r ∧ p ≤ s ∧
    r≤2*p ∧ s≤2*p ∧ p*r*s=q u i
  let W := (range T).filter fun u => ∃ i<18, ∃ p w : ℕ, p.Prime ∧ B<p ∧ p*w=q u i ∧
    T<p^h ∧ p^(Nat.log 2 B-Nat.log 2 (Nat.log 2 B)+21)≤T ∧ Nat.log p (2*n u)=Nat.log p (n u) ∧
    ∀ j<Nat.log p (n u)-1, 2*((((i+1)*w)/p^j)%p)<p
  let K := (range T).filter fun u => ∃i<18, ∃p : ℕ, p.Prime ∧ B<p ∧ p∣q u i ∧
    A*(u+1)≤p^3 ∧ p^3≤2*A*T
  A^2<T →
  Nat.log B.factorial T < 7*(72*C+20) →
  (69 ≤ B ∧ (216 < B ∨ (Real.log ((A*T:ℕ):ℝ))^2 < 40000*(A:ℝ))) →
  36*(T/B+Nat.sqrt (A*T)+1) < S.card →
  (∀ m ≤ 2*h, m=0 ∨ 2^(2*(16*m*C+2*(m+8))+1) ≤ B →
    T < (if m=0 then 2*B else 4*B)*(deep m).card) →
  ((((triples \ E) \ V) \ W) \ K).card + T/B + T/(100*B) + T/(18*B) ≤ S.card/2

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  classical
  intro short long B T big M A n q S h digits triples C cell deep E V horizon feasible dense deepHyp

  let W := (range T).filter fun u => ∃ i<18, ∃ p w : ℕ, p.Prime ∧ B<p ∧ p*w=q u i ∧
    T<p^h ∧ p^(Nat.log 2 B-Nat.log 2 (Nat.log 2 B)+21)≤T ∧ Nat.log p (2*n u)=Nat.log p (n u) ∧
    ∀ j<Nat.log p (n u)-1, 2*((((i+1)*w)/p^j)%p)<p
  let K := (range T).filter fun u => ∃i<18, ∃p : ℕ, p.Prime ∧ B<p ∧ p∣q u i ∧
    A*(u+1)≤p^3 ∧ p^3≤2*A*T
  have residual : ((((triples \ E) \ V) \ W) \ K).card+T/B+T/(100*B)+T/(18*B)≤S.card/2 := by
    rcases le_or_gt T (A^2) with low | high
    · exact short B T big low horizon feasible dense deepHyp
    · exact long B T big high horizon feasible dense deepHyp
  have sc : S.card≤T := (card_filter_le ..).trans (card_range T).le
  have positive : 0<T := (lt_of_le_of_lt (Nat.zero_le _) dense).trans_le sc
  have cutoff (k : ℕ) (base : 7≤k) (enough : 2^k≤B) : 128≤B :=
    (show 128≤2^7 by decide).trans ((Nat.pow_le_pow_right (by decide : 0<2) base).trans enough)
  have cut := cutoff 4096 (by decide) big
  have low : 36*(Nat.sqrt (A*T)+1)≤T :=
    (Nat.mul_le_mul_left 36 (Nat.add_le_add_right (Nat.le_add_left _ (T/B)) 1)).trans (dense.le.trans sc)
  have span : 1024*A≤T := by
    apply Nat.le_of_mul_le_mul_right (c:=T) _ positive
    nlinarith only [Nat.pow_le_pow_left low 2,Nat.lt_succ_sqrt' (A*T),Nat.zero_le (A*T)]
  have kb := LogCross396.official_cubes B T big span
  change 18*B*K.card≤T at kb
  have kcap : K.card≤T/(18*B) := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa only [Nat.mul_comm] using kb)
  have ki : ((((triples \ E) \ V) \ W) ∩ K).card≤K.card := card_le_card inter_subset_right
  have kid := card_sdiff_add_card_inter (((triples \ E) \ V) \ W) K
  have fac : B.factorial≤A := Nat.le_mul_of_pos_left _ (by decide : 0<2431*Nat.factorial 18)
  have wb := CarryWindow396.full_digits B T big (fac.trans (by omega : A≤T))
  clear big
  change 100*B*W.card≤T at wb
  have den : 0<100*B := by omega
  have cap : W.card≤T/(100*B) := (Nat.le_div_iff_mul_le den).mpr (by simpa [Nat.mul_comm] using wb)
  have inter : (((triples \ E) \ V) ∩ W).card≤W.card := card_le_card inter_subset_right
  have identity := card_sdiff_add_card_inter ((triples \ E) \ V) W
  omega

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1


