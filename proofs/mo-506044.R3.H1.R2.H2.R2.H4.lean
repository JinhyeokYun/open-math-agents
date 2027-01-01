import OMAReductions.R_mo_506044_R3_H1_R2_H2_R2
import Mathlib

/-!
# The unbounded dense regime of McKay's pair problem

Source https://mathoverflow.net/questions/506044 by Brendan McKay.
Formal statement by @SantaDemolisher. Complementation follows @Falcury
and @balacccpbule-ux (R3). We use the signed comparisons developed by
JinhyeokYun and collaborators in PR 383272, and the finite profile
algebra in mo-506044.R4.H1.R1.H1.R1.H3.R2.H3.R1.H1.

The parameter h is 1/n. The normalized bias and an edge chart cover
the entire parameter set up to h=0. There are 101 active rectangles.
The entries of each trial word are dyadic trial centers, radii,
approximate inverses and a subdivision pattern. Kernel arithmetic
checks the root and derivative estimates and all matrix inequalities.
The inequalities hold on entire rectangles. Nothing assumes rational
values for the stationary points. We bound the fall of the optimized
ratio along two arcs and use the geometry of a unit lattice interval
to select a winning integer support.

AP implements the interval certificates. MT is the moment comparison,
PE the profile evaluation and In the interval membership relation.
-/
noncomputable section
section
namespace AP
open Finset
abbrev Vec:=ℕ → ℕ
def base:ℕ:=2^128
def half:ℕ:=2^127
def cap:ℕ:=2^60
def Scl:ℕ:=2^39
def length:ℕ:=371
def token:ℕ:=52721060881297613165486950721115976960383825969573527553
def live (i:ℕ):Bool:=decide (i<186) && token.testBit i
def trim (f:Vec):Vec:=fun i=>if live i then f i else 0
def mass (f:Vec):ℕ:= ∑ i∈range length,f i
def small (f:Vec):Prop:= ∀ i<length,f i<half
def fits (f:Vec):Prop:= ∀ i<length,f i<base
def clean (f:Vec):Prop:= ∀ i<length,live i=false → f i=0
def packN:ℕ → Vec → ℕ
  | 0,_ => 0
  | n+1,f => f 0+base*packN n (fun i => f (i+1))
def pack (f:Vec):ℕ:=packN length f
def digit (p i:ℕ):ℕ:=(p/base^i) % base
lemma base_pos:0<base:=by decide
lemma base_eq:base=2*half:=by decide
lemma half_pos:0<half:=by decide
lemma half_lt:half<base:=by decide
lemma cap_lt:cap<half:=by decide
lemma max_mass:cap*cap<half:=by decide
lemma step_pos:0<Scl:=by decide
lemma packN_sum (n:ℕ) (f:Vec) :
    packN n f = ∑ i∈range n,f i*base^i:=by
  induction n generalizing f with
  | zero => simp [packN]
  | succ n ih =>
    rw [packN,sum_range_succ',ih,Finset.mul_sum,pow_zero,mul_one,add_comm]
    congr 1
    exact sum_congr rfl fun i _=>by rw [pow_succ]; ring
lemma pack_sum (f:Vec):pack f = ∑ i∈range length,f i*base^i:=
  packN_sum _ _
lemma pack_zero:pack (fun _=>0)=0:=by simp [pack_sum]
lemma pack_ext {f g:Vec} (h: ∀ i<length,f i=g i):pack f=pack g:=by
  rw [pack_sum,pack_sum]
  exact sum_congr rfl fun i hi=>by rw [h i (mem_range.mp hi)]
lemma pack_add (f g:Vec):pack f+pack g=pack (fun i=>f i+g i):=by
  simp only [pack_sum,add_mul,sum_add_distrib]
lemma pack_mul (n:ℕ) (f:Vec):pack f*n=pack (fun i=>f i*n):=by
  simp only [pack_sum,sum_mul]
  exact sum_congr rfl fun i _=>by ring
lemma pack_sub {f g:Vec} (h: ∀ i<length,g i≤ f i) :
    pack f-pack g=pack (fun i=>f i-g i):=by
  have he:pack f=pack (fun i=>f i-g i)+pack g:=by
    rw [pack_add]
    exact pack_ext fun i hi=>(Nat.sub_add_cancel (h i hi)).symm
  rw [he,Nat.add_sub_cancel]
lemma pack_div {f:Vec} {d:ℕ} (hd:0<d) (h: ∀ i<length,d ∣ f i) :
    pack f/d=pack (fun i=>f i/d):=by
  have he:pack f=pack (fun i=>f i/d)*d:=by
    rw [pack_mul]
    exact pack_ext fun i hi=>(Nat.div_mul_cancel (h i hi)).symm
  rw [he,Nat.mul_div_cancel _ hd]
lemma mass_add (f g:Vec):mass (fun i=>f i+g i)=mass f+mass g:=by
  simp only [mass,sum_add_distrib]
lemma mass_mul (n:ℕ) (f:Vec):mass (fun i=>f i*n)=mass f*n:=by
  simp only [mass,sum_mul]
lemma le_mass (f:Vec) {i:ℕ} (hi:i<length):f i≤ mass f:=
  single_le_sum (f:=f) (fun _ _=>Nat.zero_le _) (mem_range.mpr hi)
lemma mass_small {f:Vec} (h:mass f<half):small f:=
  fun _ hi=>lt_of_le_of_lt (le_mass f hi) h
lemma small.fits {f:Vec} (h:small f):fits f:=fun i hi=>(h i hi).trans half_lt
lemma pack_mod_rec (n:ℕ) (f:Vec) :
    packN n f % (base-1)=(∑ i∈range n,f i) % (base-1):=by
  have he:base % (base-1)=1:=by decide
  induction n generalizing f with
  | zero => simp [packN]
  | succ n ih =>
    rw [packN,sum_range_succ',Nat.add_comm _ (f 0),Nat.add_mod,Nat.mul_mod,he,one_mul,ih,
      Nat.mod_mod,← Nat.add_mod]
lemma pack_mod {f:Vec} (h:mass f<base-1):pack f % (base-1)=mass f:=
  (pack_mod_rec length f).trans (Nat.mod_eq_of_lt h)
lemma mass_pair {f g:Vec} (h:mass f+mass g<half) :
    (pack f+pack g) % (base-1)=mass f+mass g:=by
  rw [pack_add,pack_mod,mass_add]
  rw [mass_add]
  exact h.trans (by decide)
lemma low_mod (x y:ℕ) (hx:x<base):(x+base*y) % base=x:=by
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]
lemma high_div (x y:ℕ) (hx:x<base):(x+base*y)/base=y:=by
  rw [Nat.add_mul_div_left _ _ base_pos,Nat.div_eq_of_lt hx,zero_add]
lemma packN_digit {n:ℕ} (f:Vec) (h: ∀ i<n,f i<base)
    (i:ℕ) (hi:i<n):digit (packN n f) i=f i:=by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [digit,packN,pow_zero,Nat.div_one]
      exact low_mod _ _ (h 0 (by omega))
    | succ i =>
      rw [digit,packN,pow_succ',← Nat.div_div_eq_div_mul,high_div _ _ (h 0 (by omega))]
      exact ih (fun j=>f (j+1)) (fun j hj=>h _ (by omega)) i (by omega)
lemma digit_pack {f:Vec} (hf:fits f) {i:ℕ} (hi:i<length) :
    digit (pack f) i=f i:=
  packN_digit f hf i hi
lemma and_digits (x y z w:ℕ) (hx:x<base) (hz:z<base) :
    (x+base*y) &&& (z+base*w)=(x &&& z)+base*(y &&& w):=by
  have hm:((x+base*y) &&& (z+base*w)) % base=(x &&& z):=by
    rw [show ((x+base*y) &&& (z+base*w)) % base =
      ((x+base*y) % base) &&& ((z+base*w) % base) from Nat.and_mod_two_pow,
      low_mod _ _ hx,low_mod _ _ hz]
  have hd:((x+base*y) &&& (z+base*w))/base=(y &&& w):=by
    rw [show ((x+base*y) &&& (z+base*w))/base =
      ((x+base*y)/base) &&& ((z+base*w)/base) from Nat.and_div_two_pow,
      high_div _ _ hx,high_div _ _ hz]
  rw [← hm,← hd,Nat.mod_add_div]
lemma packN_and {n:ℕ} {f g:Vec} (hf: ∀ i<n,f i<base) (hg: ∀ i<n,g i<base) :
    packN n f &&& packN n g=packN n (fun i=>f i &&& g i):=by
  induction n generalizing f g with
  | zero => simp [packN]
  | succ n ih =>
    rw [packN,packN,packN,and_digits _ _ _ _ (hf 0 (by omega)) (hg 0 (by omega))]
    rw [ih (f:=fun i=>f (i+1)) (g:=fun i=>g (i+1))
      (fun i hi=>hf _ (by omega)) (fun i hi=>hg _ (by omega))]
lemma pack_and {f g:Vec} (hf:fits f) (hg:fits g) :
    pack f &&& pack g=pack (fun i=>f i &&& g i):=
  packN_and hf hg
lemma and_flag {x n:ℕ} (hx:x<2*2^n) :
    x &&& 2^n=if 2^n≤ x then 2^n else 0:=by
  have hp:0<2^n:=Nat.pow_pos (by decide)
  have hq:(x &&& 2^n)/2^n=x/2^n:=by
    have hd:x/2^n<2:=(Nat.div_lt_iff_lt_mul hp).mpr hx
    rw [Nat.and_div_two_pow,Nat.div_self hp,Nat.and_one_is_mod,Nat.mod_eq_of_lt hd]
  have hr:(x &&& 2^n) % 2^n=0:=by
    rw [Nat.and_mod_two_pow,Nat.mod_self,Nat.and_zero]
  have hm:=Nat.mod_add_div (x &&& 2^n) (2^n)
  rw [hr,zero_add,hq] at hm
  split
  next h =>
    have h1:x/2^n=1:=by
      have hl:1≤ x/2^n:=(Nat.le_div_iff_mul_le hp).mpr (by simpa)
      have hu:x/2^n<2:=(Nat.div_lt_iff_lt_mul hp).mpr hx
      omega
    rw [h1,Nat.mul_one] at hm
    exact hm.symm
  next h =>
    rw [Nat.div_eq_of_lt (Nat.lt_of_not_ge h),Nat.mul_zero] at hm
    exact hm.symm
lemma and_high {x:ℕ} (hx:x<base) :
    x &&& (base-Scl)=x/Scl*Scl:=by
  have hd:base-Scl=(2^89-1)*Scl:=by decide
  have hmod:(x &&& (base-Scl)) % Scl=0:=by
    rw [show (x &&& (base-Scl)) % Scl=(x % Scl) &&& ((base-Scl) % Scl)
      from Nat.and_mod_two_pow,hd,Nat.mul_mod_left,Nat.and_zero]
  have hdiv:(x &&& (base-Scl))/Scl=x/Scl:=by
    rw [show (x &&& (base-Scl))/Scl=(x/Scl) &&& ((base-Scl)/Scl)
      from Nat.and_div_two_pow,hd,Nat.mul_div_cancel _ step_pos]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow
      ((Nat.div_lt_iff_lt_mul step_pos).mpr (by exact hx))
  have hm:=Nat.mod_add_div (x &&& (base-Scl)) Scl
  rw [hmod,zero_add,hdiv,Nat.mul_comm] at hm
  exact hm.symm
def conv (f g:Vec):Vec:=fun i =>
  ∑ j∈range length,∑ k∈range length,if j+k=i then f j*g k else 0
lemma live_add {i j:ℕ} (hi:live i=true) (hj:live j=true) :
    i+j<length:=by
  simp only [live,Bool.and_eq_true,decide_eq_true_eq] at hi hj
  change i+j<371
  omega
def scan {α:Type} [CommSemiring α] (f:Vec) (w:ℕ → α):α:=
  ∑ i∈range length,(f i:α)*w i
lemma scan_conv {α:Type} [CommSemiring α] {f g:Vec} (hf:clean f) (hg:clean g)
    (w:ℕ → α) (hw: ∀ i j,live i=true → live j=true → w (i+j)=w i*w j) :
    scan (conv f g) w=scan f w*scan g w:=by
  unfold scan
  rw [Finset.sum_mul_sum]
  simp only [conv,Nat.cast_sum,Nat.cast_ite,Nat.cast_mul,Nat.cast_zero,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun i hi => ?_)
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun j hj => ?_)
  by_cases hu:live i=true
  · by_cases hv:live j=true
    · have hk:=live_add hu hv
      simp only [ite_mul,zero_mul,sum_ite_eq,mem_range,hk,↓reduceIte,hw i j hu hv]
      ring
    · simp [hg j (mem_range.mp hj) (by simpa using hv)]
  · simp [hf i (mem_range.mp hi) (by simpa using hu)]
lemma scan_pack (f:Vec):scan f (fun i=>base^i)=pack f:=by
  rw [pack_sum,scan]
  exact sum_congr rfl (fun i _=>congrArg (· * base^i) (Nat.cast_id _))
lemma scan_mass (f:Vec):scan f (fun _=>(1:ℕ))=mass f:=by
  rw [mass,scan]
  exact sum_congr rfl (fun i _=>(mul_one _).trans (Nat.cast_id _))
lemma conv_pack {f g:Vec} (hf:clean f) (hg:clean g) :
    pack f*pack g=pack (conv f g):=by
  rw [← scan_pack,← scan_pack,← scan_pack]
  exact (scan_conv hf hg (fun i=>base^i) (fun i j _ _=>pow_add _ _ _)).symm
lemma conv_mass {f g:Vec} (hf:clean f) (hg:clean g) :
    mass (conv f g)=mass f*mass g:=by
  rw [← scan_mass,← scan_mass,← scan_mass]
  exact scan_conv hf hg (fun _=>(1:ℕ)) (fun _ _ _ _=>(one_mul _).symm)
end AP
end
section
namespace AP
open Finset
abbrev Poly:=ℕ → ℤ
def mag (f:Poly):Vec:=fun i=>(f i).natAbs
def norm (f:Poly):=mass (mag f)
def pureV (f:Poly):=clean (mag f)
def raw (f:Poly):= ∑ i∈range length,f i*(base:ℤ)^i
def shiftV:Vec:=trim (fun _=>half)
def mid:=pack shiftV
def allMid:=pack (fun _=>half)
def bias (p:ℤ):=(p+(mid:ℤ)).toNat
def Rep (w:ℕ) (f:Poly):=(w:ℤ)=raw f+(mid:ℤ)
def unsigned (w:ℕ):=
  let h:=w &&& mid
  w &&& (h-(h >>> 127))
def absWord (w:ℕ):=unsigned w+unsigned (mid+mid-w)
def weight (w:ℕ):=absWord w % (base-1)
lemma mag_zero {f:Poly} (hc:pureV f) {i:ℕ} (hi:i<length) (h:live i=false) :
    f i=0:=by
  have z:=hc i hi h
  exact Int.natAbs_eq_zero.mp z
lemma pure_neg {f:Poly} (hc:pureV f):pureV (-f):=by
  intro i hi h
  simp [mag,mag_zero hc hi h]
lemma mag_le {f:Poly} (hf:norm f<half) {i:ℕ} (hi:i<length) :
    - (half:ℤ)<f i∧f i<(half:ℤ):=by
  have h:(f i).natAbs<half:=(le_mass (mag f) hi).trans_lt hf
  omega
lemma raw_zero:raw 0=0:=by simp [raw]
lemma raw_neg (f:Poly):raw (-f) = - raw f:=by simp [raw,sum_neg_distrib]
lemma raw_add (f g:Poly):raw (f+g)=raw f+raw g:=by simp [raw,add_mul,sum_add_distrib]
lemma raw_sub (f g:Poly):raw (f-g)=raw f-raw g:=by simp [raw,sub_mul,sum_sub_distrib]
lemma lift_pack (f:Vec):(pack f:ℤ)=raw (fun i=>(f i:ℤ)):=by
  simp only [pack_sum,raw,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]
lemma raw_eq {f g:Poly} (h: ∀ i<length,f i=g i):raw f=raw g:=by
  exact sum_congr rfl fun i hi=>by rw [h i (mem_range.mp hi)]
lemma norm_neg (f:Poly):norm (-f)=norm f:=by simp [norm,mass,mag]
lemma norm_add (f g:Poly):norm (f+g)≤ norm f+norm g:=by
  unfold norm
  rw [← mass_add]
  exact sum_le_sum (fun i _=>Int.natAbs_add_le (f i) (g i))
def biased (f:Poly) (offset:Vec):Vec:=fun i=>(f i+(offset i:ℤ)).toNat
lemma raw_biased {f:Poly} {offset:Vec}
    (h: ∀ i<length,0≤ f i+(offset i:ℤ)) :
    (pack (biased f offset):ℤ)=raw f+(pack offset:ℤ):=by
  rw [lift_pack,lift_pack,← raw_add]
  exact raw_eq fun i hi=>Int.toNat_of_nonneg (h i hi)
lemma raw_bias {f:Poly} (hf:norm f<half) (hc:pureV f) :
    Rep (pack (biased f shiftV)) f:=by
  apply raw_biased
  intro i hi
  by_cases h:live i=true
  · simp only [shiftV,trim,h,↓reduceIte]
    have:=mag_le hf hi
    omega
  · simp [mag_zero hc hi (by simpa using h)]
lemma normal {w:ℕ} {f:Poly} (hw:Rep w f) (hf:norm f<half) (hc:pureV f) :
    w=pack (biased f shiftV):=by
  have q:=raw_bias hf hc
  unfold Rep at hw q
  omega
lemma negate_word {w:ℕ} {f:Poly} (hw:Rep w f) (hf:norm f<half) (hc:pureV f) :
    Rep (mid+mid-w) (-f):=by
  have q:=raw_bias (f:=-f) (by rwa [norm_neg]) (pure_neg hc)
  unfold Rep at hw q ⊢
  rw [raw_neg] at q ⊢
  omega
lemma shift_fit:fits shiftV:=by
  intro i _
  unfold shiftV trim
  split <;> first | exact half_lt | exact base_pos
lemma biased_fit {f:Poly} (hf:norm f<half):fits (biased f shiftV):=by
  intro i hi
  have h:=mag_le hf hi
  unfold biased shiftV trim
  rw [base_eq]
  split
  · change (f i+(half:ℤ)).toNat<2*half
    omega
  · change (f i+(0:ℤ)).toNat<2*half
    omega
def plusFlag (f:Poly):Vec:=fun i=>if live i∧0≤ f i then half else 0
def plusMask (f:Poly):Vec:=fun i=>if live i∧0≤ f i then half-1 else 0
lemma plus_flag {f:Poly} (hf:norm f<half) :
    pack (biased f shiftV) &&& mid=pack (plusFlag f):=by
  rw [mid,pack_and (biased_fit hf) shift_fit]
  apply pack_ext
  intro i hi
  by_cases h:live i=true
  · have h0:=mag_le hf hi
    simp only [biased,shiftV,trim,h,↓reduceIte,plusFlag,true_and]
    have hq:(f i+(half:ℤ)).toNat<2*half:=by omega
    rw [show ((f i+(half:ℤ)).toNat &&& half) =
      (if half≤(f i+(half:ℤ)).toNat then half else 0) from and_flag (n:=127) hq]
    split <;> split <;> omega
  · simp [biased,shiftV,trim,h,plusFlag]
lemma flag_expand (f:Poly) :
    pack (plusFlag f)-(pack (plusFlag f) >>> 127)=pack (plusMask f):=by
  rw [Nat.shiftRight_eq_div_pow]
  change pack (plusFlag f)-pack (plusFlag f)/half=_
  have hd: ∀ i<length,half ∣ plusFlag f i:=by
    intro i _
    unfold plusFlag
    split <;> simp
  rw [pack_div half_pos hd,pack_sub]
  · apply pack_ext
    intro i _
    unfold plusFlag plusMask
    split <;> simp [Nat.div_self half_pos]
  · intro i _
    exact Nat.div_le_self _ _
lemma unsigned_spec {w:ℕ} {f:Poly} (hw:Rep w f) (hf:norm f<half) (hc:pureV f) :
    unsigned w=pack (fun i=>(f i).toNat):=by
  have hm:fits (plusMask f):=by
    intro i _
    have:=half_lt
    unfold plusMask
    split <;> omega
  unfold unsigned
  dsimp only
  rw [normal hw hf hc,plus_flag hf,flag_expand,pack_and (biased_fit hf) hm]
  apply pack_ext
  intro i hi
  have q:=mag_le hf hi
  by_cases h:live i=true
  · by_cases a:0≤ f i
    · simp only [biased,shiftV,trim,h,↓reduceIte,plusMask,a,and_self]
      rw [show (f i+(half:ℤ)).toNat=(f i).toNat+half by omega]
      rw [show ((f i).toNat+half) &&& (half-1)=((f i).toNat+half)%half
        from Nat.and_two_pow_sub_one_eq_mod _ 127,Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    · simp [plusMask,a,Int.toNat_eq_zero.mpr (by omega:f i≤0)]
  · simp [plusMask,h,mag_zero hc hi (by simpa using h)]
lemma abs_word {w:ℕ} {f:Poly} (hw:Rep w f) (hf:norm f<half) (hc:pureV f) :
    absWord w=pack (mag f):=by
  rw [absWord,unsigned_spec hw hf hc,
      unsigned_spec (negate_word hw hf hc) (by rwa [norm_neg]) (pure_neg hc),pack_add]
  apply pack_ext
  intro i _
  simp only [mag,Pi.neg_apply]
  omega
lemma weight_eq {w:ℕ} {f:Poly} (hw:Rep w f) (hf:norm f<half) (hc:pureV f) :
    weight w=norm f:=by
  rw [weight,abs_word hw hf hc,pack_mod]
  · rfl
  · exact hf.trans (by decide)
end AP
end
section
namespace AP
open Finset
def star (f g:Poly):Poly:=fun i =>
  ∑ j∈range length,∑ k∈range length,if j+k=i then f j*g k else 0
lemma raw_star {f g:Poly} (hf:pureV f) (hg:pureV g) :
    raw (star f g)=raw f*raw g:=by
  unfold raw
  rw [Finset.sum_mul_sum]
  simp only [star,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun i hi => ?_)
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun j hj => ?_)
  by_cases hu:live i=true
  · by_cases hv:live j=true
    · have hk:=live_add hu hv
      simp only [ite_mul,zero_mul,sum_ite_eq,mem_range,hk,↓reduceIte,pow_add]
      ring
    · simp [mag_zero hg (mem_range.mp hj) (by simpa using hv)]
  · simp [mag_zero hf (mem_range.mp hi) (by simpa using hu)]
lemma mag_star (f g:Poly) (i:ℕ) :
    mag (star f g) i≤ conv (mag f) (mag g) i:=by
  unfold mag star conv
  apply (Int.natAbs_sum_le ..).trans
  apply sum_le_sum
  intro j _
  apply (Int.natAbs_sum_le ..).trans
  apply sum_le_sum
  intro k _
  split <;> simp [Int.natAbs_mul]
lemma norm_star {f g:Poly} (hf:pureV f) (hg:pureV g) :
    norm (star f g)≤ norm f*norm g:=by
  unfold norm
  rw [← conv_mass hf hg]
  exact sum_le_sum (fun i _=>mag_star f g i)
def product (p q:ℕ):=(((p:ℤ)-mid)*((q:ℤ)-mid)+allMid).toNat
lemma product_eq {p q:ℕ} {f g:Poly} (hp:Rep p f) (hq:Rep q g)
    (hf:pureV f) (hg:pureV g) (hu:norm f*norm g<half) :
    product p q=pack (biased (star f g) (fun _=>half)):=by
  have ht:=(norm_star hf hg).trans_lt hu
  have he:=raw_biased (f:=star f g) (offset:=fun _=>half)
    (fun i hi=>by have g:=mag_le ht hi; omega)
  rw [raw_star hf hg] at he
  unfold Rep at hp hq
  rw [product,hp,hq,add_sub_cancel_right,add_sub_cancel_right,allMid,← he]
  exact Int.toNat_natCast _
def filterV:Vec:=trim (fun _=>base-1)
def save (p q:ℕ):=((absWord p*absWord q) &&& pack filterV) % (base-1)
def paid (f g:Poly):=mass (trim (conv (mag f) (mag g)))
lemma keep_le (f:Vec):mass (trim f)≤ mass f:=by
  apply sum_le_sum
  intro i _
  unfold trim
  split <;> omega
lemma paid_le {f g:Poly} (hf:pureV f) (hg:pureV g) :
    paid f g≤ norm f*norm g:=(keep_le _).trans_eq (conv_mass hf hg)
lemma save_eq {p q:ℕ} {f g:Poly} (hp:Rep p f) (hq:Rep q g)
    (hf:pureV f) (hg:pureV g) (hu:norm f*norm g<half)
    (hx:norm f<half) (hy:norm g<half) :
    save p q=paid f g:=by
  have hv:fits filterV:=by
    intro i _
    unfold filterV trim
    split
    · exact Nat.sub_lt base_pos (by decide)
    · exact base_pos
  have hm:mass (conv (mag f) (mag g))<half:=by
    rw [conv_mass hf hg]
    exact hu
  have hc:=(mass_small hm).fits
  rw [save,abs_word hp hx hf,abs_word hq hy hg,conv_pack hf hg,pack_and hc hv]
  have e:pack (fun i=>conv (mag f) (mag g) i &&& filterV i) =
      pack (trim (conv (mag f) (mag g))):=by
    apply pack_ext
    intro i hi
    unfold filterV trim
    split
    · exact Nat.and_two_pow_sub_one_of_lt_two_pow (n:=128) (hc i hi)
    · simp
  rw [e,pack_mod]
  · rfl
  · exact ((keep_le _).trans_lt hm).trans (by decide)
end AP
end
section
namespace AP
open Finset
def top:Vec:=trim (fun _=>base-Scl)
def bottom:Vec:=trim (fun _=>Scl-1)
def clear:Vec:=trim (fun _=>half-half/Scl)
def down (w:ℕ):=((w &&& pack top) >>> 39)+pack clear
def cost (w:ℕ):=(w &&& pack bottom) % (base-1)
def kept (f:Poly):Poly:=fun i=>if live i then f i else 0
def rounded (f:Poly):Poly:=fun i=>if live i then f i/(Scl:ℤ) else 0
def residue (f:Poly):Vec:=trim (fun i=>(f i % (Scl:ℤ)).toNat)
def fees (f:Poly):=mass (residue f)
lemma rounded_pure (f:Poly):pureV (rounded f):=by
  intro i _ h
  simp [mag,rounded,h]
lemma full_fit {f:Poly} (hf:norm f<half):fits (biased f (fun _=>half)):=by
  intro i hi
  have h:=mag_le hf hi
  change (f i+(half:ℤ)).toNat<base
  rw [base_eq]
  omega
lemma above {f:Poly} (hf:norm f<half) :
    pack (biased f (fun _=>half)) &&& pack top =
    pack (trim fun i=>((f i+(half:ℤ)).toNat/Scl)*Scl):=by
  have ht:fits top:=by
    intro i _
    unfold top trim
    split
    · exact Nat.sub_lt base_pos step_pos
    · exact base_pos
  rw [pack_and (full_fit hf) ht]
  apply pack_ext
  intro i hi
  unfold top trim
  split
  · exact and_high ((full_fit hf) i hi)
  · simp
lemma down_eq {f:Poly} (hf:norm f<half) :
    Rep (down (pack (biased f (fun _=>half)))) (rounded f):=by
  let X:Vec:=trim fun i=>(f i+(half:ℤ)).toNat/Scl
  have hq:pack (trim fun i=>((f i+(half:ℤ)).toNat/Scl)*Scl)=pack X*Scl:=by
    rw [pack_mul]
    apply pack_ext
    intro i _
    unfold X trim
    split <;> simp
  unfold Rep down
  rw [above hf,hq,Nat.shiftRight_eq_div_pow]
  change (↑(pack X*Scl/Scl+pack clear):ℤ)=_
  rw [Nat.mul_div_cancel _ step_pos,pack_add,lift_pack,mid,lift_pack,← raw_add]
  apply raw_eq
  intro i hi
  have hp:=mag_le hf hi
  have he:(half:ℤ)=((half/Scl:ℕ):ℤ)*(Scl:ℤ):=by decide
  have h0:(Scl:ℤ)≠0:=by decide
  have ht:(((f i+(half:ℤ)).toNat/Scl:ℕ):ℤ) =
      f i/(Scl:ℤ)+(↑(half/Scl):ℤ):=by
    rw [Int.natCast_ediv,Int.toNat_of_nonneg (by omega),he,Int.add_mul_ediv_right _ _ h0]
  simp only [Pi.add_apply,X,clear,shiftV,trim,rounded]
  split
  · rw [Int.natCast_add,ht,Int.natCast_sub (Nat.div_le_self _ _)]
    ring
  · simp
lemma residue_le (f:Poly) (i:ℕ):residue f i≤ Scl:=by
  have h:=Int.emod_lt_of_pos (f i) (by exact_mod_cast step_pos:0<(Scl:ℤ))
  unfold residue trim
  split
  · exact Int.toNat_le.mpr h.le
  · exact Nat.zero_le _
lemma fees_le (f:Poly):fees f≤ length*Scl:=by
  calc
    _ ≤ ∑ _∈range length,Scl:=sum_le_sum fun i _=>residue_le f i
    _=_:=by simp
lemma cost_eq {f:Poly} (hf:norm f<half) :
    cost (pack (biased f (fun _=>half)))=fees f:=by
  have hb:fits bottom:=by
    intro i _
    unfold bottom trim
    split
    · exact (show Scl-1<base by decide)
    · exact base_pos
  have ht:pack (biased f (fun _=>half)) &&& pack bottom=pack (residue f):=by
    rw [pack_and (full_fit hf) hb]
    apply pack_ext
    intro i hi
    have hp:=mag_le hf hi
    unfold bottom residue trim
    split
    · change (f i+(half:ℤ)).toNat &&& (Scl-1)=_
      rw [show (f i+(half:ℤ)).toNat &&& (Scl-1)=(f i+(half:ℤ)).toNat%Scl from
        Nat.and_two_pow_sub_one_eq_mod _ 39]
      have h:0≤ f i+(half:ℤ):=by omega
      apply Int.natCast_inj.mp
      rw [Int.natCast_emod,Int.toNat_of_nonneg h,Int.toNat_of_nonneg
        (Int.emod_nonneg _ (by decide:(Scl:ℤ)≠0))]
      rw [Int.add_emod,show (half:ℤ) % (Scl:ℤ)=0 by decide,add_zero,Int.emod_emod]
    · simp
  rw [cost,ht,pack_mod]
  · rfl
  · exact (fees_le f).trans_lt (by decide)
lemma residual_eq (f:Poly) (i:ℕ) :
    rounded f i*(Scl:ℤ)+(residue f i:ℤ)=kept f i:=by
  unfold rounded residue trim kept
  split
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide:(Scl:ℤ)≠0))]
    exact Int.ediv_mul_add_emod _ _
  · simp
lemma norm_rounded (f:Poly):norm (rounded f)≤ norm f/Scl+length:=by
  have q:norm (rounded f)*Scl≤ norm f+length*Scl:=by
    have ht:mass (mag (rounded f))*Scl≤ mass (mag f)+mass (residue f):=by
      rw [← mass_mul,← mass_add]
      apply sum_le_sum
      intro i _
      have hi:(kept f i).natAbs≤(f i).natAbs:=by
        unfold kept
        split <;> simp
      unfold mag
      rw [← Int.natAbs_natCast Scl,← Int.natAbs_mul,show rounded f i*(Scl:ℤ)=kept f i-(residue f i:ℤ) from
          eq_sub_of_add_eq (residual_eq f i)]
      exact Nat.le_trans (Int.natAbs_sub_le _ _) (by simpa using hi)
    exact ht.trans (Nat.add_le_add_left (fees_le f) _)
  apply le_trans (Nat.le_div_iff_mul_le step_pos |>.mpr q)
  rw [Nat.add_mul_div_right _ _ step_pos]
end AP
end
section
section
namespace AP
open Finset
structure Factors where
  w:ℕ → ℝ
  bound: ∀ i,|w i| ≤ 1
  mul: ∀ i j,live i → live j → live (i+j) → w (i+j)=w i*w j
namespace Factors
variable (X:Factors)
def eval (f:Poly):= ∑ i∈range length,(f i:ℝ)*X.w i
lemma eval_add (f g:Poly):X.eval (f+g)=X.eval f+X.eval g:=by
  simp [eval,add_mul,sum_add_distrib]
lemma eval_sub (f g:Poly):X.eval (f-g)=X.eval f-X.eval g:=by
  simp [eval,sub_mul,sum_sub_distrib]
lemma point_le (c:ℤ) (i:ℕ): |(c:ℝ)*X.w i| ≤ (c.natAbs:ℝ):=by
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left (X.bound i) (abs_nonneg _)).trans
  rw [mul_one,← Int.cast_abs,← Int.natCast_natAbs]
  simp
lemma eval_le (f:Poly): |X.eval f| ≤ (norm f:ℝ):=by
  rw [eval,norm,mass,Nat.cast_sum]
  apply (abs_sum_le_sum_abs ..).trans
  exact sum_le_sum fun i _=>X.point_le _ _
lemma eval_kept {f g:Poly} (hf:pureV f) (hg:pureV g) :
    X.eval (kept (star f g)) =
      ∑ i∈range length,∑ j∈range length,
      if live (i+j) then (f i:ℝ)*g j*X.w (i+j) else 0:=by
  have q:X.eval (kept (star f g)) =
      ∑ i∈range length,(star f g i:ℝ)*(if live i then X.w i else 0):=by
    apply sum_congr rfl
    intro i hi
    unfold kept
    split <;> simp
  rw [q]
  simp only [star,Int.cast_sum,Int.cast_ite,Int.cast_mul,Int.cast_zero,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun i hi => ?_)
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun j hj => ?_)
  by_cases hu:live i=true
  · by_cases hv:live j=true
    · have hk:=live_add hu hv
      simp only [ite_mul,zero_mul,sum_ite_eq,mem_range,hk,↓reduceIte]
      split <;> simp
    · simp [mag_zero hg (mem_range.mp hj) (by simpa using hv)]
  · simp [mag_zero hf (mem_range.mp hi) (by simpa using hu)]
lemma paid_sum {f g:Poly} (hf:pureV f) (hg:pureV g) :
    (paid f g:ℝ) = ∑ i∈range length,∑ j∈range length,
      if live (i+j) then (mag f i:ℝ)*mag g j else 0:=by
  have q:paid f g = ∑ i∈range length,conv (mag f) (mag g) i*(if live i then 1 else 0):=by
    unfold paid mass
    apply sum_congr rfl
    intro i hi
    unfold trim
    split <;> simp
  rw [q]
  simp only [conv,Nat.cast_sum,Nat.cast_ite,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun i hi => ?_)
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun j hj => ?_)
  by_cases hu:live i=true
  · by_cases hv:live j=true
    · have hk:=live_add hu hv
      simp only [ite_mul,zero_mul,sum_ite_eq,mem_range,hk,↓reduceIte]
      split <;> simp
    · simp [hg j (mem_range.mp hj) (by simpa using hv)]
  · simp [hf i (mem_range.mp hi) (by simpa using hu)]
lemma spill {f g:Poly} (hf:pureV f) (hg:pureV g) :
    |X.eval f*X.eval g-X.eval (kept (star f g))| ≤
      (norm f:ℝ)*norm g-paid f g:=by
  rw [X.eval_kept hf hg,paid_sum hf hg]
  unfold eval norm mass
  rw [Nat.cast_sum,Nat.cast_sum,Finset.sum_mul_sum,Finset.sum_mul_sum,
      ← sum_sub_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i hi
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro j hj
  by_cases hu:live i=true
  · by_cases hv:live j=true
    · split
      next h =>
        rw [X.mul i j hu hv h,sub_self]
        rw [show (f i:ℝ)*X.w i*(g j*X.w j)=(f i:ℝ)*g j*(X.w i*X.w j) by ring,
          sub_self,abs_zero]
      next =>
        rw [sub_zero,sub_zero,abs_mul]
        exact mul_le_mul (X.point_le _ _) (X.point_le _ _) (abs_nonneg _) (by positivity)
    · simp [mag,mag_zero hg (mem_range.mp hj) (by simpa using hv)]
  · simp [mag,mag_zero hf (mem_range.mp hi) (by simpa using hu)]
lemma eval_down (f:Poly) :
    |X.eval (kept f)-(Scl:ℝ)*X.eval (rounded f)| ≤ (fees f:ℝ):=by
  unfold eval fees mass
  rw [Nat.cast_sum,Finset.mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i _
  have e:=congrArg (fun k:ℤ=>(k:ℝ)) (residual_eq f i)
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast] at e
  rw [← e,show ((rounded f i:ℝ)*Scl+residue f i)*X.w i-
      Scl*(rounded f i*X.w i)=residue f i*X.w i by ring]
  exact_mod_cast X.point_le (residue f i:ℤ) i
lemma estimate {f g:Poly} (hf:pureV f) (hg:pureV g) :
    |X.eval f*X.eval g-(Scl:ℝ)*X.eval (rounded (star f g))| ≤
    (norm f:ℝ)*norm g-paid f g+fees (star f g):=by
  exact (abs_sub_le _ (X.eval (kept (star f g))) _).trans
    (add_le_add (X.spill hf hg) (X.eval_down _))
end Factors
end AP
end
end
section
namespace AP
open Finset
structure Jt where
  word:ℕ
  size:ℕ
  error:ℕ
namespace Fast
set_option maxHeartbeats 6000000 in
def planeMask:ℕ:=(1<<<0)+(1<<<3840)+(1<<<4224)+(1<<<4736)+(1<<<7680)+(1<<<8064)+(1<<<8448)+(1<<<8576)+(1<<<8960)+(1<<<9472)+(1<<<11520)+(1<<<11904)+(1<<<12288)+(1<<<12416)+(1<<<12672)+(1<<<12800)+(1<<<13184)+(1<<<13312)+(1<<<13696)+(1<<<14208)+(1<<<15360)+(1<<<15744)+(1<<<16128)+(1<<<16256)+(1<<<16512)+(1<<<16640)+(1<<<16896)+(1<<<17024)+(1<<<17152)+(1<<<17408)+(1<<<17536)+(1<<<17920)+(1<<<18048)+(1<<<18432)+(1<<<18944)+(1<<<19200)+(1<<<19584)+(1<<<19968)+(1<<<20096)+(1<<<20352)+(1<<<20480)+(1<<<20736)+(1<<<20864)+(1<<<20992)+(1<<<21120)+(1<<<21248)+(1<<<21376)+(1<<<21632)+(1<<<21760)+(1<<<21888)+(1<<<22144)+(1<<<22272)+(1<<<22656)+(1<<<22784)+(1<<<23168)+(1<<<23680)
def mid:=Nat.shiftLeft planeMask 127
def allMid:=Nat.shiftLeft (Nat.div (Nat.sub (1 <<< 47488) 1) (base-1)) 127
def double:=mid+mid
def mask:=base-1
def unsigned (w:ℕ):=
  let h:=Nat.land w mid
  Nat.land w (Nat.sub h (Nat.shiftRight h 127))
def absWord (w:ℕ):=Nat.add (unsigned w) (unsigned (Nat.sub double w))
def weight (w:ℕ):=Nat.mod (absWord w) mask
def prodCore (mid allMid x y:ℕ):ℕ:=
  bif Nat.ble mid x then
    bif Nat.ble mid y then Nat.add allMid (Nat.mul (Nat.sub x mid) (Nat.sub y mid))
    else Nat.sub allMid (Nat.mul (Nat.sub x mid) (Nat.sub mid y))
  else bif Nat.ble mid y then Nat.sub allMid (Nat.mul (Nat.sub mid x) (Nat.sub y mid))
  else Nat.add allMid (Nat.mul (Nat.sub mid x) (Nat.sub mid y))
def product:=prodCore mid allMid
def full:=Nat.sub double planeMask
def save (p q:ℕ):=Nat.mod (Nat.land (Nat.mul (absWord p) (absWord q)) full) mask
def upperMask:=Nat.mul planeMask (base-Scl)
def lowerMask:=Nat.mul planeMask (Scl-1)
def offset:=Nat.mul planeMask (half-half/Scl)
def down (w:ℕ):=Nat.add (Nat.shiftRight (Nat.land w upperMask) 39) offset
def cost (w:ℕ):=Nat.mod (Nat.land w lowerMask) mask
set_option maxRecDepth 35000 in
set_option maxHeartbeats 6000000 in
lemma compare:mid=AP.mid∧allMid=AP.allMid ∧
    full=pack filterV∧upperMask=pack top∧lowerMask=pack bottom ∧
    offset=pack clear:=by decide +kernel
lemma unsigned_eq (u:ℕ):unsigned u=AP.unsigned u:=by
  rw [unsigned,compare.1]
  rfl
lemma abs_eq (u:ℕ):absWord u=AP.absWord u:=by
  rw [absWord,unsigned_eq,unsigned_eq,double,compare.1]
  rfl
lemma weight_eq (u:ℕ):weight u=AP.weight u:=by
  rw [weight,abs_eq]
  rfl
lemma save_eq (p q:ℕ):save p q=AP.save p q:=by
  rw [save,abs_eq,abs_eq,compare.2.2.1]
  rfl
lemma down_eq (z:ℕ):down z=AP.down z:=by
  rw [down,compare.2.2.2.1,compare.2.2.2.2.2]
  rfl
lemma cost_eq (z:ℕ):cost z=AP.cost z:=by
  rw [cost,compare.2.2.2.2.1]
  rfl
set_option maxRecDepth 10000 in
lemma minusCast (a b:ℕ):a-b=((a:ℤ)-b).toNat:=by omega
lemma core_eq (m a p q:ℕ) :
    prodCore m a p q=(((p:ℤ)-m)*((q:ℤ)-m)+a).toNat:=by
  unfold prodCore
  by_cases hp:m≤ p
  · have hp' := Nat.ble_eq.mpr hp
    by_cases hq:m≤ q
    · have hq' := Nat.ble_eq.mpr hq
      rw [hp',hq']
      change a+(p-m)*(q-m)=_
      rw [← Int.toNat_natCast (a+(p-m)*(q-m)),Nat.cast_add,Nat.cast_mul,Nat.cast_sub hp,Nat.cast_sub hq,add_comm]
    · have hq' : Nat.ble m q=false:=Bool.eq_false_iff.mpr (fun h=>hq (Nat.ble_eq.mp h))
      rw [hp',hq']
      change a-(p-m)*(m-q)=_
      rw [minusCast,Nat.cast_mul,Nat.cast_sub hp,Nat.cast_sub (le_of_not_ge hq)]
      congr 1
      ring
  · have hp' : Nat.ble m p=false:=Bool.eq_false_iff.mpr (fun h=>hp (Nat.ble_eq.mp h))
    by_cases hq:m≤ q
    · have hq' := Nat.ble_eq.mpr hq
      rw [hp',hq']
      change a-(m-p)*(q-m)=_
      rw [minusCast,Nat.cast_mul,Nat.cast_sub (le_of_not_ge hp),Nat.cast_sub hq]
      congr 1
      ring
    · have hq' : Nat.ble m q=false:=Bool.eq_false_iff.mpr (fun h=>hq (Nat.ble_eq.mp h))
      rw [hp',hq']
      change a+(m-p)*(m-q)=_
      rw [← Int.toNat_natCast (a+(m-p)*(m-q)),Nat.cast_add,Nat.cast_mul,
        Nat.cast_sub (le_of_not_ge hp),Nat.cast_sub (le_of_not_ge hq)]
      congr 1
      ring
lemma product_eq (p q:ℕ):product p q=AP.product p q:=by
  rw [product,core_eq,compare.1,compare.2.1]
  rfl
end Fast
namespace Jt
def bad:Jt:=⟨mid,half,0⟩
def zero:Jt:=⟨mid,0,0⟩
def add (x y:Jt):Jt:=⟨Nat.sub (Nat.add x.word y.word) mid,Nat.add x.size y.size,Nat.add x.error y.error⟩
def sub (x y:Jt):Jt:=⟨Nat.sub (Nat.add x.word mid) y.word,Nat.add x.size y.size,Nat.add x.error y.error⟩
def neg (x:Jt):Jt:=⟨Nat.sub (mid+mid) x.word,x.size,x.error⟩
def cut (x:Jt):Jt:=⟨x.word,x.size,0⟩
def enlarge (x:Jt) (e:ℕ):Jt:=⟨x.word,x.size,x.error+e⟩
def magnitude (x:Jt):=Nat.add (Fast.weight x.word) x.error
lemma magnitude_eq (x:Jt):x.magnitude=weight x.word+x.error:=by
  rw [magnitude,Fast.weight_eq]
  rfl
def up (n:ℕ):=(n+(Scl-1))/Scl
def core (x y:Jt) (n:ℕ):Jt:=
  let z:=product x.word y.word
  ⟨down z,n/Scl+length,up (n-save x.word y.word+cost z)⟩
def fastCore (x y:Jt) (n:ℕ):Jt:=
  let z:=Fast.product x.word y.word
  ⟨Fast.down z,Nat.add (Nat.shiftRight n 39) length,
     Nat.shiftRight (Nat.add (Nat.add (Nat.sub n (Fast.save x.word y.word))
        (Fast.cost z)) (Scl-1)) 39⟩
lemma fastCore_eq (x y:Jt) (n:ℕ):fastCore x y n=core x y n:=by
  rw [fastCore,Fast.product_eq,Fast.save_eq]
  have step (h:ℕ):Nat.shiftRight h 39=h/Scl:=Nat.shiftRight_eq_div_pow h 39
  rw [Fast.down_eq,Fast.cost_eq,step,step]
  rfl
def mul (x y:Jt):Jt:=
  bif Nat.ble half (Nat.add x.size y.size) then bad else
  let n:=Nat.mul x.magnitude y.magnitude
  bif Nat.ble half n then bad else fastCore x y n
private lemma branchValue (p q:ℕ) (x y:Jt) :
    (bif Nat.ble p q then x else y)=if p≤ q then x else y:=by
  by_cases h:p≤ q
  · rw [Nat.ble_eq.mpr h,if_pos h]
    rfl
  · have e:Nat.ble p q=false:=Bool.eq_false_iff.mpr (fun e=>h (Nat.ble_eq.mp e))
    rw [e,if_neg h]
    rfl
lemma mul_eq (x y:Jt):x.mul y =
    if x.size+y.size≥ half then bad else
      let n:=x.magnitude*y.magnitude
      if n≥ half then bad else core x y n:=by
  simp only [mul,branchValue,fastCore_eq]; rfl
def Good (x:Jt):=x.size<half
def In (x:Jt) (X:Factors) (t:ℝ):Prop:=x.Good →
  ∃ f:Poly,pureV f∧norm f≤ x.size∧Rep x.word f ∧
    |(Scl:ℝ)*t-X.eval f| ≤ x.error
variable {x y:Jt} {X:Factors} {t u:ℝ}
lemma In.le (h:x.In X t) (a:x.Good): |(Scl:ℝ)*t| ≤ x.magnitude:=by
  obtain ⟨f,hf,s,e,r⟩:=h a
  rw [magnitude_eq,weight_eq e (s.trans_lt a) hf,Nat.cast_add,add_comm]
  have q:=(abs_sub_abs_le_abs_sub ((Scl:ℝ)*t) (X.eval f)).trans r
  linarith only [q,X.eval_le f]
lemma In.neg (h:x.In X t):x.neg.In X (-t):=by
  intro a
  obtain ⟨f,hf,s,e,r⟩:=h a
  refine ⟨-f,pure_neg hf,by rwa [norm_neg],negate_word e (s.trans_lt a) hf,?_⟩
  have q:X.eval (-f) = -X.eval f:=by simp [Factors.eval,sum_neg_distrib]
  rw [q,mul_neg,neg_sub_neg,abs_sub_comm]
  exact r
lemma pure_add {f g:Poly} (hf:pureV f) (hg:pureV g):pureV (f+g):=by
  intro i hi h
  simp [mag,mag_zero hf hi h,mag_zero hg hi h]
lemma In.add (h:x.In X t) (g:y.In X u):(x.add y).In X (t+u):=by
  intro a
  change x.size+y.size<half at a
  obtain ⟨f,hf,s,e,r⟩:=h (by unfold Good;omega)
  obtain ⟨l,hl,k,d,v⟩:=g (by unfold Good;omega)
  have m:=(norm_add f l).trans (Nat.add_le_add s k)
  have c:=pure_add hf hl
  refine ⟨f+l,c,m,?_,?_⟩
  · have zz:=raw_bias (m.trans_lt a) c
    unfold Rep at e d zz ⊢
    rw [raw_add] at zz ⊢
    change ((↑(x.word+y.word-mid):ℤ)=_)
    omega
  · rw [X.eval_add,mul_add,show (Scl:ℝ)*t+Scl*u-(X.eval f+X.eval l)=
        (Scl*t-X.eval f)+(Scl*u-X.eval l) by ring]
    change _≤(↑(x.error+y.error):ℝ)
    rw [Nat.cast_add]
    exact (abs_add_le ..).trans (add_le_add r v)
lemma In.sub (h:x.In X t) (g:y.In X u):(x.sub y).In X (t-u):=by
  intro a
  change x.size+y.size<half at a
  obtain ⟨f,hf,s,e,r⟩:=h (by unfold Good;omega)
  obtain ⟨l,hl,k,d,v⟩:=g (by unfold Good;omega)
  have m:norm (f-l)≤ x.size+y.size:=by
    rw [sub_eq_add_neg]
    apply (norm_add ..).trans
    rw [norm_neg]
    exact Nat.add_le_add s k
  have c:pureV (f-l):=by rw [sub_eq_add_neg]; exact pure_add hf (pure_neg hl)
  refine ⟨f-l,c,m,?_,?_⟩
  · have zz:=raw_bias (m.trans_lt a) c
    unfold Rep at e d zz ⊢
    rw [raw_sub] at zz ⊢
    change ((↑(x.word+mid-y.word):ℤ)=_)
    omega
  · rw [X.eval_sub,mul_sub,show (Scl:ℝ)*t-Scl*u-(X.eval f-X.eval l)=
        (Scl*t-X.eval f)-(Scl*u-X.eval l) by ring]
    change _≤(↑(x.error+y.error):ℝ)
    rw [Nat.cast_add]
    exact (abs_sub ..).trans (add_le_add r v)
lemma In.cut (h:x.In X t) :
    ∃ u:ℝ,x.cut.In X u∧(x.Good → |(Scl:ℝ)*(u-t)| ≤ x.error):=by
  by_cases a:x.Good
  · obtain ⟨f,hf,s,e,r⟩:=h a
    have p:(Scl:ℝ)≠0:=by exact_mod_cast step_pos.ne'
    refine ⟨X.eval f/Scl,fun _=>⟨f,hf,s,e,?_⟩,fun _ => ?_⟩
    · rw [mul_div_cancel₀ _ p,sub_self,abs_zero]
      exact Nat.cast_nonneg _
    · rw [mul_sub,mul_div_cancel₀ _ p,abs_sub_comm]
      exact r
  · exact ⟨0,fun p=>(a p).elim,fun p=>(a p).elim⟩
lemma In.enlarge (h:x.In X t) {a:ℕ} (g: |(Scl:ℝ)*(u-t)| ≤ a) :
    (x.enlarge a).In X u:=by
  intro p
  obtain ⟨f,hf,s,e,r⟩:=h p
  refine ⟨f,hf,s,e,?_⟩
  change _≤(↑(x.error+a):ℝ)
  rw [Nat.cast_add,add_comm]
  rw [mul_sub] at g
  exact (abs_sub_le _ ((Scl:ℝ)*t) _).trans (add_le_add g r)
lemma zero_holds:zero.In X 0:=by
  intro _
  refine ⟨0,?_,?_,?_,?_⟩
  · intro i _ _
    simp [mag]
  · simp [norm,mass,mag]
  · simp only [Rep,raw_zero,zero,zero_add]
  · simp [zero,Factors.eval]
lemma up_le (k:ℕ):k≤ Scl*up k:=by
  have a:=Nat.mod_add_div (k+(Scl-1)) Scl
  have h:=Nat.mod_lt (k+(Scl-1)) step_pos
  have:=step_pos
  unfold up
  omega
end Jt
end AP
end
section
namespace AP.Jt
variable {x y:Jt} {X:Factors} {t u:ℝ}
lemma noise {f g:Poly} (h: |(Scl:ℝ)*t-X.eval f| ≤ x.error)
    (j: |(Scl:ℝ)*u-X.eval g| ≤ y.error) :
    |((Scl:ℝ)*t)*(Scl*u)-X.eval f*X.eval g| ≤
      x.error*((norm g:ℝ)+y.error)+norm f*y.error:=by
  have e: |(Scl:ℝ)*u| ≤ norm g+(y.error:ℝ):=by
    have v:=(abs_sub_abs_le_abs_sub ((Scl:ℝ)*u) (X.eval g)).trans j
    linarith only [v,X.eval_le g]
  rw [show ((Scl:ℝ)*t)*(Scl*u)-X.eval f*X.eval g =
     (Scl*t-X.eval f)*(Scl*u)+X.eval f*(Scl*u-X.eval g) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul (X.eval f)]
  exact add_le_add (mul_le_mul h e (abs_nonneg _) (Nat.cast_nonneg _))
    (mul_le_mul (X.eval_le f) j (abs_nonneg _) (Nat.cast_nonneg _))
lemma estimate {f g:Poly} (hf:pureV f) (hg:pureV g)
    (h: |(Scl:ℝ)*t-X.eval f| ≤ x.error) (j: |(Scl:ℝ)*u-X.eval g| ≤ y.error) :
    |(Scl:ℝ)*(t*u)-X.eval (rounded (star f g))| ≤
      (↑(up ((norm f+x.error)*(norm g+y.error)-paid f g+fees (star f g))):ℝ):=by
  have hq:=(paid_le hf hg).trans
    (Nat.mul_le_mul (Nat.le_add_right _ x.error) (Nat.le_add_right _ y.error))
  have h0:(0:ℝ)<Scl:=by exact_mod_cast step_pos
  apply le_of_mul_le_mul_left _ h0
  have e: ∀ q:ℝ,Scl*|q| = |(Scl:ℝ)*q| := fun _=>by rw [abs_mul,abs_of_pos h0]
  rw [e,
    show ((Scl:ℝ)*(Scl*(t*u)-X.eval (rounded (star f g))))=
        (Scl*t)*(Scl*u)-Scl*X.eval (rounded (star f g)) by ring]
  apply ((abs_sub_le _ (X.eval f*X.eval g) _).trans
    (add_le_add (noise h j) (X.estimate hf hg))).trans
  rw [← Nat.cast_mul Scl]
  apply le_trans _ (Nat.cast_le.mpr (up_le _))
  rw [Nat.cast_add,Nat.cast_sub hq,Nat.cast_mul,Nat.cast_add,Nat.cast_add]
  apply le_of_eq
  ring
theorem In.mul (h:x.In X t) (g:y.In X u) :
    (x.mul y).In X (t*u):=by
  intro ok
  have a:x.size+y.size<half:=by
    by_contra! e
    simp [Good,Jt.mul_eq,e,bad] at ok
  have b:x.magnitude*y.magnitude<half:=by
    by_contra! e
    simp [Good,Jt.mul_eq,e,bad,not_le.mpr a] at ok
  obtain ⟨f,hf,s,d,r⟩:=h (by unfold Good;omega)
  obtain ⟨l,hl,k,e,v⟩:=g (by unfold Good;omega)
  have xf:norm f<half:=by omega
  have yl:norm l<half:=by omega
  rw [Jt.mul_eq,if_neg (not_le.mpr a)]
  dsimp only
  rw [if_neg (not_le.mpr b),magnitude_eq,magnitude_eq,
      weight_eq d xf hf,weight_eq e yl hl]
  rw [magnitude_eq,magnitude_eq,weight_eq d xf hf,weight_eq e yl hl] at b
  have hq:=Nat.mul_le_mul (Nat.le_add_right (norm f) x.error) (Nat.le_add_right (norm l) y.error)
  have q:=hq.trans_lt b
  have z:=(norm_star hf hl).trans_lt q
  refine ⟨rounded (star f l),rounded_pure _,?_,?_,?_⟩
  · exact (norm_rounded _).trans (Nat.add_le_add_right (Nat.div_le_div_right
      ((norm_star hf hl).trans hq)) _)
  · simp only [core,product_eq d e hf hl q]
    exact down_eq z
  · simp only [core,save_eq d e hf hl q xf yl,product_eq d e hf hl q,cost_eq z]
    exact estimate hf hl r v
end AP.Jt
end
section
namespace AP
open Finset
def lookup:ℕ:=524919563303351744545004957928029129073951984867421787129437488062124137729259359878524278610181360383301250149260874854258967279854074108915511600903575688724455265298716037180936122503315423824098364228087164722561744013577640346247158737862728755621047121305781315384462525390000199032297868952451053140557865279619190725822240313278714925540888994185174251833702908040449951592587415932944282408142641654760113251432003491606499528702074213081034035846368427243231187583462683874157247771283027918848
def ex (i:ℕ):=(lookup >>> (9*i)) % 8
def ey (i:ℕ):=(lookup >>> (9*i+3)) % 8
def ez (i:ℕ):=(lookup >>> (9*i+6)) % 8
def coherent (i j:ℕ):=
  ex (i+j) == ex i+ex j && ey (i+j) == ey i+ey j && ez (i+j) == ez i+ez j
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
theorem coherent_data: ∀ i j:Fin 186,
    live i → live j → live (i.val+j.val) → coherent i j=true:=by
  decide +kernel
lemma live_short {i:ℕ} (h:live i):i<186:=by
  simp only [live,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1
lemma live_length {i:ℕ} (h:live i):i<length:=
  (live_short h).trans (by decide)
structure Pt where
  x:ℝ
  y:ℝ
  z:ℝ
  hx: |x| ≤ 1
  hy: |y| ≤ 1
  hz: |z| ≤ 1
def Pt.bas (p:Pt):Factors where
  w i:=p.x^ex i*p.y^ey i*p.z^ez i
  bound i:=by
    rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_pow]
    exact mul_le_one₀ (mul_le_one₀ (pow_le_one₀ (abs_nonneg _) p.hx) (by positivity)
      (pow_le_one₀ (abs_nonneg _) p.hy)) (by positivity) (pow_le_one₀ (abs_nonneg _) p.hz)
  mul i j hi hj hr:=by
    have h:=coherent_data ⟨i,live_short hi⟩ ⟨j,live_short hj⟩ hi hj hr
    simp only [coherent,Bool.and_eq_true,beq_iff_eq] at h
    rw [h.1.1,h.1.2,h.2,pow_add,pow_add,pow_add]
    ring
def spike (i:ℕ) (a:ℤ):Poly:=fun j=>if i=j then a else 0
lemma spike_raw (i:ℕ) (a:ℤ) (h:live i):raw (spike i a)=a*(base:ℤ)^i:=by
  simp only [raw,spike,ite_mul,zero_mul,sum_ite_eq,mem_range,live_length h,↓reduceIte]
lemma spike_norm (i:ℕ) (a:ℤ) (h:live i):norm (spike i a)=a.natAbs:=by
  simp only [norm,mass,mag,spike,apply_ite Int.natAbs,Int.natAbs_zero,
    sum_ite_eq,mem_range,live_length h,↓reduceIte]
lemma spike_eval (X:Factors) (i:ℕ) (a:ℤ) (h:live i) :
    X.eval (spike i a)=(a:ℝ)*X.w i:=by
  simp only [Factors.eval,spike,Int.cast_ite,Int.cast_zero,ite_mul,zero_mul,
    sum_ite_eq,mem_range,live_length h,↓reduceIte]
lemma spike_pure (i:ℕ) (a:ℤ) (h:live i):pureV (spike i a):=by
  intro j _ e
  have hi:i≠j:=fun r=>by subst j; simp [e] at h
  simp [mag,spike,hi]
namespace Jt
def seed (i:ℕ) (a:ℤ):Jt:=⟨bias (a*(base:ℤ)^i),a.natAbs,0⟩
def fixed (a:ℤ):Jt:=seed 0 a
def num (a:ℤ):Jt:=fixed (a*Scl)
def line (m r:ℤ) (i:ℕ):Jt:=(fixed m).add (seed i r)
lemma seed_ok (X:Factors) (i:ℕ) (a:ℤ) (h:live i) {t:ℝ}
    (he:(Scl:ℝ)*t=(a:ℝ)*X.w i):(seed i a).In X t:=by
  intro ok
  have c:=spike_pure i a h
  have m:=spike_norm i a h
  refine ⟨spike i a,c,m.le,?_,?_⟩
  · have q:=raw_bias (f:=spike i a) (m.trans_lt ok) c
    unfold Rep at q ⊢
    rw [spike_raw _ _ h] at q ⊢
    exact Int.toNat_of_nonneg (q ▸ Int.natCast_nonneg _)
  · rw [spike_eval _ _ _ h,he,sub_self,abs_zero]
    exact Nat.cast_nonneg _
lemma fixed_ok (p:Pt) (a:ℤ) {t:ℝ} (he:(Scl:ℝ)*t=a) :
    (fixed a).In p.bas t:=by
  apply seed_ok _ _ _ (by decide)
  change _=(a:ℝ)*(p.x^ex 0*p.y^ey 0*p.z^ez 0)
  rw [show ex 0=0 by decide,show ey 0=0 by decide,show ez 0=0 by decide]
  simpa using he
lemma num_ok (p:Pt) (a:ℤ):(num a).In p.bas (a:ℝ):=by
  apply fixed_ok
  simp [mul_comm]
end Jt
end AP
end
section
namespace AP
open Finset
lemma zero_digit {w:ℕ} {f:Poly} (hw:Rep w f) (hf:norm f<half) (hc:pureV f) :
    ((w % base:ℕ):ℤ)-half=f 0:=by
  have hd:=digit_pack (biased_fit hf) (i:=0) (by decide)
  rw [normal hw hf hc]
  simp only [digit,pow_zero,Nat.div_one,biased,shiftV,trim,show live 0=true by decide,
    ↓reduceIte] at hd
  have h:=mag_le hf (i:=0) (by decide)
  rw [shiftV,hd,Int.toNat_of_nonneg (by omega)]
  ring
lemma at_zero (p:Pt):p.bas.w 0=1:=by
  change p.x^ex 0*p.y^ey 0*p.z^ez 0=1
  rw [show ex 0=0 by decide,show ey 0=0 by decide,show ez 0=0 by decide]
  simp
lemma remainder_le (p:Pt) (f:Poly) :
    |p.bas.eval f-(f 0:ℝ)| + |(f 0:ℝ)| ≤ (norm f:ℝ):=by
  have h:0∈range length:=mem_range.mpr (by decide)
  unfold Factors.eval norm mass
  rw [← add_sum_erase _ _ h,← add_sum_erase _ (mag f) h,at_zero,mul_one,
      add_sub_cancel_left,Nat.cast_add,Nat.cast_sum]
  rw [add_comm]
  have he:(mag f 0:ℝ) = |(f 0:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    simp [mag]
  rw [he]
  apply add_le_add le_rfl
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _=>p.bas.point_le _ _)
namespace Jt
variable {p:Pt} {q:Jt} {t:ℝ}
def constant (x:Jt):ℤ:=(x.word % base:ℕ)-(half:ℤ)
def radius (x:Jt):ℕ:=x.magnitude-x.constant.natAbs
def low (x:Jt):ℤ:=x.constant-x.radius
def high (x:Jt):ℤ:=x.constant+x.radius
def pos (x:Jt):Bool:=decide (x.size<half∧0<x.low)
lemma In.remainder (h:q.In p.bas t) (a:q.Good) :
    |(Scl:ℝ)*t-q.constant| ≤ q.radius:=by
  obtain ⟨f,hf,s,e,v⟩:=h a
  have g:=remainder_le p f
  have l:(f 0).natAbs≤ norm f:=le_mass (mag f) (by decide)
  rw [radius,magnitude_eq,weight_eq e (s.trans_lt a) hf,constant,zero_digit e (s.trans_lt a) hf,
      Nat.cast_sub (l.trans (Nat.le_add_right _ _)),Nat.cast_add]
  have he:((f 0).natAbs:ℝ) = |(f 0:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    simp
  rw [he]
  apply (abs_sub_le _ (p.bas.eval f) _).trans
  linarith only [g,v]
lemma In.bounds (h:q.In p.bas t) (a:q.Good) :
    (q.low:ℝ)≤(Scl:ℝ)*t∧(Scl:ℝ)*t≤(q.high:ℝ):=by
  have e:=abs_le.mp (h.remainder a)
  rw [low,high,Int.cast_sub,Int.cast_add,Int.cast_natCast]
  constructor <;> linarith only [e]
lemma In.positive (h:q.In p.bas t) (a:q.pos):0<t:=by
  rw [pos,decide_eq_true_eq] at a
  have g:=lt_of_lt_of_le (Int.cast_pos.mpr a.2) (h.bounds a.1).1
  exact pos_of_mul_pos_right g (Nat.cast_nonneg _)
end Jt
end AP
end
section
namespace AP.Jt
def distance (x:Jt):ℕ:=(max x.low (-x.high)).toNat
def roundUp (n d:ℕ):ℕ:=(n+(d-1))/d
def adjust (q e:Jt) (d:ℕ):Jt:=
  if e.size<half∧0<d then q.enlarge (roundUp (Scl*e.magnitude) d) else bad
def invBy (x a:Jt):Jt:=
  if x.size<half then adjust a.cut ((num 1).sub (x.mul a.cut)) x.distance else bad
def divBy (u x a:Jt):=u.mul (x.invBy a)
def GoodAt (a:Jt) (X:Factors):= ∃ v:ℝ,a.In X v
variable {x y a:Jt} {p:Pt} {t u:ℝ}
lemma never_bad {X:Factors} {q:ℝ}:bad.In X q:=by
  intro h
  exact (lt_irrefl half h).elim
lemma roundUp_le (n d:ℕ) (hd:0<d):n≤ d*roundUp n d:=by
  have h:=Nat.mod_add_div (n+(d-1)) d
  have q:=Nat.mod_lt (n+(d-1)) hd
  unfold roundUp
  omega
lemma In.distance_le (h:x.In p.bas t) (g:x.Good) :
    (x.distance:ℝ) ≤ |(Scl:ℝ)*t| := by
  obtain ⟨l,r⟩:=h.bounds g
  unfold distance
  by_cases he:0≤ max x.low (-x.high)
  · rw [← Int.cast_natCast,Int.toNat_of_nonneg he]
    rcases le_total x.low (-x.high) with a|a
    · rw [max_eq_right a,Int.cast_neg]
      exact (neg_le_neg r).trans (neg_le_abs _)
    · rw [max_eq_left a]
      exact l.trans (le_abs_self _)
  · rw [Int.toNat_eq_zero.mpr (le_of_not_ge he),Nat.cast_zero]
    exact abs_nonneg _
lemma scale_rpos:(0:ℝ)<Scl:=by exact_mod_cast step_pos
lemma adjust_ok {d:ℕ} {X:Factors} {q e:Jt} {v z u:ℝ}
    (hq:q.In X u) (he:e.In X z)
    (hd:(d:ℝ)*|(Scl:ℝ)*(v-u)| ≤ Scl*|(Scl:ℝ)*z|) :
    (adjust q e d).In X v:=by
  unfold adjust
  split
  next g =>
    apply hq.enlarge
    have hp:(0:ℝ)<d:=by exact_mod_cast g.2
    apply le_of_mul_le_mul_left _ hp
    apply (hd.trans (mul_le_mul_of_nonneg_left (he.le g.1) scale_rpos.le)).trans
    exact_mod_cast roundUp_le (Scl*e.magnitude) d g.2
  next=>exact never_bad
theorem In.invBy (h:x.In p.bas t) (g:a.GoodAt p.bas) :
    (x.invBy a).In p.bas t⁻¹:=by
  unfold Jt.invBy
  split
  next hx =>
    by_cases hd:x.distance=0
    · rw [hd,adjust,if_neg (by omega)]
      exact never_bad
    have d:=h.distance_le hx
    have ht:t≠0:=by
      intro q
      rw [q,mul_zero,abs_zero] at d
      have e:(0:ℝ)<x.distance:=by exact_mod_cast Nat.pos_of_ne_zero hd
      exact (not_lt_of_ge d e)
    obtain ⟨_,v⟩:=g
    obtain ⟨w,hw,_⟩:=v.cut
    apply adjust_ok hw ((num_ok p 1).sub (h.mul hw))
    apply (mul_le_mul_of_nonneg_right d (abs_nonneg _)).trans
    rw [← abs_mul,
      show (Scl:ℝ)*t*(Scl*(t⁻¹-w))=Scl*(Scl*((↑(1:ℤ):ℝ)-t*w)) by
        rw [Int.cast_one];field_simp,abs_mul (Scl:ℝ),abs_of_pos scale_rpos]
  next=>exact never_bad
lemma In.divBy (h:x.In p.bas t) (g:y.In p.bas u)
    (a:Jt) (v:a.GoodAt p.bas):(x.divBy y a).In p.bas (t/u):=by
  rw [div_eq_mul_inv]
  exact h.mul (g.invBy v)
namespace GoodAt
variable {X:Factors}
lemma add (h:x.GoodAt X) (g:y.GoodAt X):(x.add y).GoodAt X:=by
  obtain ⟨t,h⟩:=h
  obtain ⟨u,g⟩:=g
  exact ⟨t+u,h.add g⟩
lemma sub (h:x.GoodAt X) (g:y.GoodAt X):(x.sub y).GoodAt X:=by
  obtain ⟨t,h⟩:=h
  obtain ⟨u,g⟩:=g
  exact ⟨t-u,h.sub g⟩
lemma mul (h:x.GoodAt X) (g:y.GoodAt X):(x.mul y).GoodAt X:=by
  obtain ⟨t,h⟩:=h
  obtain ⟨u,g⟩:=g
  exact ⟨t*u,h.mul g⟩
lemma cut (h:x.GoodAt X):x.cut.GoodAt X:=by
  obtain ⟨_,z⟩:=h
  obtain ⟨u,g,_⟩:=z.cut
  exact ⟨u,g⟩
lemma fixed (p:Pt) (a:ℤ):(Jt.fixed a).GoodAt p.bas:=
  ⟨(a:ℝ)/Scl,fixed_ok p a (mul_div_cancel₀ _ scale_rpos.ne')⟩
lemma num (p:Pt) (a:ℤ):(Jt.num a).GoodAt p.bas:=
  ⟨_,num_ok p a⟩
end GoodAt
def iterateInv (x:Jt):ℕ → Jt → Jt
  | 0,a => a
  | n+1,a => x.iterateInv n (a.mul ((num 2).sub (x.cut.mul a))).cut
lemma iteration_valid {n:ℕ} (h:x.GoodAt p.bas) (g:a.GoodAt p.bas) :
    (x.iterateInv n a).GoodAt p.bas:=by
  induction n generalizing a with
  | zero => exact g
  | succ n ih => exact ih (g.mul ((GoodAt.num p 2).sub (h.cut.mul g))).cut
def reciprocal (x:Jt) (m:ℤ):Jt:=x.invBy (x.iterateInv 3 (fixed m))
lemma In.reciprocal (h:x.In p.bas t) (m:ℤ) :
    (x.reciprocal m).In p.bas t⁻¹:=
  h.invBy (iteration_valid ⟨_,h⟩ (GoodAt.fixed p m))
end AP.Jt
end
section
namespace AP.Jt
def rootLow (x:Jt):ℕ:=Nat.sqrt (Scl*x.low.toNat)
def rootHigh (x:Jt):ℕ:=Nat.sqrt (Scl*x.high.toNat)+1
def rootBox (x:Jt):Jt:=let n:=(x.rootHigh+1)/2; (fixed n).enlarge n
def rootBy (x a:Jt):Jt:=
  if x.size<half then
    let q:=a.cut
    if 0<q.low∧q.size<half then
      adjust q (x.sub (q.mul q)) (x.rootLow+q.low.toNat)
    else x.rootBox
  else bad
variable {x a:Jt} {p:Pt} {t:ℝ}
lemma cast_nat_pos {c:ℤ} {u:ℝ} (h:(c:ℝ)≤ u) (hu:0≤ u) :
    (c.toNat:ℝ)≤ u:=by
  by_cases e:0≤ c
  · rw [← Int.cast_natCast,Int.toNat_of_nonneg e]
    exact h
  · rw [Int.toNat_eq_zero.mpr (le_of_not_ge e),Nat.cast_zero]
    exact hu
lemma cast_nat_le (c:ℤ):(c:ℝ)≤(c.toNat:ℝ):=by
  rw [← Int.cast_natCast]
  exact Int.cast_le.mpr (by omega)
lemma In.root_bounds (h:x.In p.bas t) (ht:0≤ t) (g:x.Good) :
    (x.rootLow:ℝ)≤(Scl:ℝ)*Real.sqrt t∧(Scl:ℝ)*Real.sqrt t≤ x.rootHigh:=by
  obtain ⟨a,b⟩:=h.bounds g
  have av:=mul_le_mul_of_nonneg_left (cast_nat_pos a (mul_nonneg scale_rpos.le ht))
    scale_rpos.le
  have bv:=mul_le_mul_of_nonneg_left (b.trans (cast_nat_le _)) scale_rpos.le
  have e:((Scl:ℝ)*Real.sqrt t)^2=Scl*(Scl*t):=by
    rw [mul_pow,Real.sq_sqrt ht]
    ring
  have u:(x.rootLow:ℝ)^2≤ Scl*(x.low.toNat:ℝ):=by
    unfold rootLow
    exact_mod_cast Nat.sqrt_le' (Scl*x.low.toNat)
  have v:(Scl:ℝ)*(x.high.toNat:ℝ)<(x.rootHigh:ℝ)^2:=by
    unfold rootHigh
    exact_mod_cast Nat.lt_succ_sqrt' (Scl*x.high.toNat)
  constructor
  · exact le_of_sq_le_sq (by rw [e];exact u.trans av) (by positivity)
  · exact le_of_sq_le_sq (by rw [e];exact (bv.trans_lt v).le) (by positivity)
lemma In.rootBox (h:x.In p.bas t) (ht:0≤ t) (g:x.Good) :
    x.rootBox.In p.bas (Real.sqrt t):=by
  let n:=(x.rootHigh+1)/2
  have e:x.rootHigh≤2*n:=by unfold n;omega
  have u:(Scl:ℝ)*Real.sqrt t≤2*(n:ℝ):=
    (h.root_bounds ht g).2.trans (by exact_mod_cast e)
  have v:(0:ℝ)≤ Scl*Real.sqrt t:=by positivity
  apply (fixed_ok p n (mul_div_cancel₀ _ scale_rpos.ne')).enlarge
  rw [mul_sub,mul_div_cancel₀ _ scale_rpos.ne',Int.cast_natCast]
  exact abs_le.mpr (by constructor <;> linarith only [u,v])
lemma In.rootBy (h:x.In p.bas t) (ht:0≤ t) (g:a.GoodAt p.bas) :
    (x.rootBy a).In p.bas (Real.sqrt t):=by
  unfold Jt.rootBy
  split
  next hx =>
    dsimp only
    split
    next ha =>
      obtain ⟨_,q⟩:=g
      obtain ⟨w,hw,_⟩:=q.cut
      have e:(((x.rootLow+a.cut.low.toNat:ℕ):ℝ))≤(Scl:ℝ)*(Real.sqrt t+w):=by
        rw [Nat.cast_add,mul_add]
        apply add_le_add (h.root_bounds ht hx).1
        rw [← Int.cast_natCast,Int.toNat_of_nonneg ha.1.le]
        exact (hw.bounds ha.2).1
      apply adjust_ok hw (h.sub (hw.mul hw))
      apply (mul_le_mul_of_nonneg_right (e.trans (le_abs_self _)) (abs_nonneg _)).trans
      rw [← abs_mul,show (Scl:ℝ)*(Real.sqrt t+w)*(Scl*(Real.sqrt t-w)) =
        Scl*(Scl*(t-w*w)) by linear_combination (Scl:ℝ)^2*Real.sq_sqrt ht,
        abs_mul (Scl:ℝ),abs_of_pos scale_rpos]
    next=>exact h.rootBox ht hx
  next=>exact never_bad
def iterateRoot (x:Jt):ℕ → Jt → Jt
  | 0,a => a
  | n+1,a => x.iterateRoot n (((fixed 274877906944).mul a).mul
      ((num 3).sub ((x.cut.mul a).mul a))).cut
lemma root_valid {n:ℕ} (h:x.GoodAt p.bas) (g:a.GoodAt p.bas) :
    (x.iterateRoot n a).GoodAt p.bas:=by
  induction n generalizing a with
  | zero => exact g
  | succ n ih => exact ih (((GoodAt.fixed p _).mul g).mul
      ((GoodAt.num p _).sub ((h.cut.mul g).mul g))).cut
def root (x:Jt) (seed:ℤ):Jt:=
  x.rootBy (x.cut.mul (x.iterateRoot 3 (fixed seed)))
lemma In.root (h:x.In p.bas t) (ht:0≤ t) (seed:ℤ) :
    (x.root seed).In p.bas (Real.sqrt t):=by
  have g:x.GoodAt p.bas:=⟨_,h⟩
  exact h.rootBy ht (g.cut.mul (root_valid g (GoodAt.fixed p seed)))
end AP.Jt
end
section
namespace AP
namespace Jt
def inverse (x:Jt):Jt:=x.reciprocal (((Scl:ℤ)^2).tdiv x.constant)
def empty (x:Jt):=Nat.beq x.word mid && Nat.beq x.error 0 && Nat.blt x.size half
def times (x y:Jt):=bif x.empty || y.empty then zero else x.mul y
def minus (x y:Jt):=bif y.empty then x else x.sub y
def plus (x y:Jt):=bif y.empty then x else bif x.empty then y else x.add y
variable {x y:Jt} {p:Pt} {s t:ℝ}
private lemma branchShift (b:Bool) (x y:Jt) :
    (bif b then x else y)=if b then x else y:=by cases b <;> rfl
lemma In.empty (h:x.In p.bas s) (g:x.empty):s=0:=by
  simp only [Jt.empty,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at g
  have t:=h.le g.2
  have a:weight mid=0:=by
    have r:Rep mid 0:=by rw [Rep,raw_zero,zero_add]
    have m:norm 0=0:=by simp [norm,mass,mag]
    have c:pureV 0:=by intro i _ _;simp [mag]
    rw [weight_eq r (by rw [m];exact half_pos) c,m]
  rw [magnitude_eq,g.1.1,g.1.2,a,Nat.zero_add,Nat.cast_zero] at t
  exact (mul_eq_zero.mp (abs_nonpos_iff.mp t)).resolve_left scale_rpos.ne'
lemma In.times (h:x.In p.bas s) (g:y.In p.bas t) :
    (x.times y).In p.bas (s*t):=by
  simp only [Jt.times,branchShift]
  split
  next e =>
    rcases Bool.or_eq_true_iff.mp e with e|e
    · rw [h.empty e,zero_mul];exact zero_holds
    · rw [g.empty e,mul_zero];exact zero_holds
  next=>exact h.mul g
lemma In.plus (h:x.In p.bas s) (g:y.In p.bas t) :
    (x.plus y).In p.bas (s+t):=by
  simp only [Jt.plus,branchShift]
  split
  next e=>rw [g.empty e,add_zero];exact h
  next =>
    split
    next e=>rw [h.empty e,zero_add];exact g
    next=>exact h.add g
lemma In.minus (h:x.In p.bas s) (g:y.In p.bas t) :
    (x.minus y).In p.bas (s-t):=by
  simp only [Jt.minus,branchShift]
  split
  next e=>rw [g.empty e,sub_zero];exact h
  next=>exact h.sub g
lemma inverse_good (h:x.inverse.Good):x.Good∧0<x.distance:=by
  unfold inverse reciprocal invBy at h
  split at h
  next hx =>
    refine ⟨hx,?_⟩
    unfold adjust at h
    split at h
    next he=>exact he.2
    next=>exact (lt_irrefl half h).elim
  next=>exact (lt_irrefl half h).elim
lemma In.inverse (h:x.In p.bas s):x.inverse.In p.bas s⁻¹:=
  h.reciprocal _
lemma In.regular (h:x.In p.bas s) (g:x.inverse.Good):s≠0:=by
  obtain ⟨a,b⟩:=inverse_good g
  intro e
  have z:=h.distance_le a
  rw [e,mul_zero,abs_zero] at z
  exact (not_lt_of_ge z) (by exact_mod_cast b)
lemma add_good (h:(x.add y).Good):x.Good∧y.Good:=by
  change x.size+y.size<half at h
  unfold Good
  omega
lemma sub_good (h:(x.sub y).Good):x.Good∧y.Good:=by
  change x.size+y.size<half at h
  unfold Good
  omega
lemma mul_good (h:(x.mul y).Good):x.Good∧y.Good:=by
  rw [mul_eq] at h
  split at h
  next=>exact (lt_irrefl half h).elim
  next e=>unfold Good;omega
end Jt
inductive Rule where
  | arg (i:ℕ)
  | num (i:ℕ)
  | add (x y:Rule)
  | sub (x y:Rule)
  | mul (x y:Rule)
  | inv (x:Rule)
namespace Rule
instance:Add Rule:=⟨add⟩
instance:Sub Rule:=⟨sub⟩
instance:Mul Rule:=⟨mul⟩
instance:Inv Rule:=⟨inv⟩
instance:Div Rule:=⟨fun x y=>x*y⁻¹⟩
instance:Neg Rule:=⟨fun x=>sub (num 0) x⟩
instance (n:ℕ):OfNat Rule n:=⟨num n⟩
instance:Pow Rule ℕ:=⟨fun x n=>Nat.rec (motive:=fun _=>Rule) 1 (fun _ z=>z*x) n⟩
abbrev Env:=ℕ → ℝ
abbrev Jets:=ℕ → Jt
def real (a:Env):Rule → ℝ
  | arg i => a i
  | num i => i
  | add x y => real a x+real a y
  | sub x y => real a x-real a y
  | mul x y => real a x*real a y
  | inv x => (real a x)⁻¹
def run (a:Jets):Rule → Jt
  | arg i => a i
  | num i => Jt.num i
  | add x y => (run a x).add (run a y)
  | sub x y => (run a x).sub (run a y)
  | mul x y => (run a x).mul (run a y)
  | inv x => (run a x).inverse
def quick (a:Jets):Rule → Jt
  | arg i => a i
  | num i => Jt.num i
  | add x y => (quick a x).plus (quick a y)
  | sub x y => (quick a x).minus (quick a y)
  | mul x y => (quick a x).times (quick a y)
  | inv x => (quick a x).inverse
def diff (k:ℕ):Rule → Rule
  | arg i => if i=k then 1 else 0
  | num _ => 0
  | add x y => diff k x+diff k y
  | sub x y => diff k x-diff k y
  | mul x y => diff k x*y+x*diff k y
  | inv x => (-(x⁻¹*x⁻¹))*diff k x
def Regular (a:Env):Rule → Prop
  | arg _ | num _ => True
  | add x y | sub x y | mul x y => Regular a x∧Regular a y
  | inv x => Regular a x∧real a x≠0
variable {a:Env} {l:Jets} {p:Pt}
def Represents (l:Jets) (p:Pt) (a:Env):Prop:=
  ∀ i,(l i).In p.bas (a i)
theorem certified (g:Represents l p a) (r:Rule) :
    (run l r).In p.bas (real a r):=by
  induction r with
  | arg i => exact g i
  | num i => simpa [real,run] using Jt.num_ok p (i:ℤ)
  | add _ _ ih jh => exact ih.add jh
  | sub _ _ ih jh => exact ih.sub jh
  | mul _ _ ih jh => exact ih.mul jh
  | inv _ ih => exact ih.inverse
theorem fast (g:Represents l p a) (r:Rule) :
    (quick l r).In p.bas (real a r):=by
  induction r with
  | arg i => exact g i
  | num i => simpa [real,quick] using Jt.num_ok p (i:ℤ)
  | add _ _ ih jh => exact ih.plus jh
  | sub _ _ ih jh => exact ih.minus jh
  | mul _ _ ih jh => exact ih.times jh
  | inv _ ih => exact ih.inverse
theorem regular (g:Represents l p a) (r:Rule) (h:(run l r).Good):Regular a r:=by
  induction r with
  | arg _ | num _ => exact True.intro
  | add _ _ ih jh =>
    rw [run] at h
    obtain ⟨u,v⟩:=Jt.add_good h
    exact ⟨ih u,jh v⟩
  | sub _ _ ih jh =>
    rw [run] at h
    obtain ⟨u,v⟩:=Jt.sub_good h
    exact ⟨ih u,jh v⟩
  | mul _ _ ih jh =>
    rw [run] at h
    obtain ⟨u,v⟩:=Jt.mul_good h
    exact ⟨ih u,jh v⟩
  | inv x ih =>
    rw [run] at h
    exact ⟨ih (Jt.inverse_good h).1,(certified g x).regular h⟩
end Rule
end AP
end
section
namespace AP.M5
structure Ball where
  jet:Jt
namespace Ball
def nat (n:ℕ):Ball:=⟨Jt.num n⟩
instance (n:ℕ):OfNat Ball n:=⟨nat n⟩
instance:Add Ball:=⟨fun x y=>⟨x.jet.plus y.jet⟩⟩
instance:Sub Ball:=⟨fun x y=>⟨x.jet.minus y.jet⟩⟩
instance:Neg Ball:=⟨fun x=>⟨x.jet.neg⟩⟩
instance:Mul Ball:=⟨fun x y=>⟨x.jet.times y.jet⟩⟩
instance:Inv Ball:=⟨fun x=>⟨x.jet.inverse⟩⟩
instance:Div Ball:=⟨fun x y=>x*y⁻¹⟩
def power (x:Ball):ℕ → Ball
  | 0 => 1
  | 1 => x
  | n+2 => power x (n+1)*x
instance:Pow Ball ℕ:=⟨power⟩
def pos (x:Ball):Bool:=x.jet.pos
def In (x:Ball) (p:Pt) (t:ℝ):=x.jet.In p.bas t
variable {x y:Ball} {p:Pt} {t s:ℝ}
lemma In.of (h:x.jet.In p.bas t):x.In p t:=h
lemma In.h (h:x.In p t):x.jet.In p.bas t:=h
lemma In.pos (h:x.In p t) (a:x.pos):0<t:=h.h.positive a
lemma In.nn (h:x.In p t) (a:x.pos):0≤ t:=(h.pos a).le
lemma In.ofNat (p:Pt) (n:ℕ):(nat n).In p n:=by
  have h:=Jt.num_ok p (n:ℤ)
  rw [Int.cast_natCast] at h
  exact h
lemma In.ofN (p:Pt) (n:ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n:Ball).In p (OfNat.ofNat n:ℝ):=by
  rw [← Nat.cast_ofNat]
  exact In.ofNat p n
lemma In.one (p:Pt):(1:Ball).In p 1:=by
  have h:=ofNat p 1
  rw [Nat.cast_one] at h
  exact h
lemma In.zero (p:Pt):(0:Ball).In p 0:=by
  have h:=ofNat p 0
  rw [Nat.cast_zero] at h
  exact h
lemma In.add (h:x.In p t) (g:y.In p s):(x+y).In p (t+s):=
  h.h.plus g.h
lemma In.sub (h:x.In p t) (g:y.In p s):(x-y).In p (t-s):=
  h.h.minus g.h
lemma In.neg (h:x.In p t):(-x).In p (-t):=h.h.neg
lemma In.mul (h:x.In p t) (g:y.In p s):(x*y).In p (t*s):=
  h.h.times g.h
lemma In.inv (h:x.In p t):(x⁻¹).In p t⁻¹:=h.h.inverse
lemma In.div (h:x.In p t) (g:y.In p s):(x/y).In p (t/s):=by
  rw [div_eq_mul_inv]
  exact h.mul g.inv
lemma In.pow (h:x.In p t) (n:ℕ):(x^n).In p (t^n):=by
  induction n with
  | zero => rw [pow_zero]; exact one p
  | succ n ih =>
    cases n with
    | zero => rw [pow_one];exact h
    | succ m => rw [pow_succ];exact ih.mul h
end Ball
end AP.M5
end
section
namespace MT
structure Tariff where
  mixed:Bool
end MT
open MT
section
namespace AP.M5
open MT Ball
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
structure Marked where
  C:Ball
  E:Ball
  R:Ball
  rt:Ball
  m:Ball
  a:Ball
  g:Ball
  u:Ball
  V:Ball
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
structure Grid where
  z0:Ball
  z3:Ball
  z6:Ball
  z7:Ball
  z10:Ball
  z15:Ball
  z21:Ball
  z22:Ball
  z23:Ball
  z24:Ball
  z25:Ball
  z27:Ball
  z28:Ball
  z29:Ball
  z30:Ball
  z31:Ball
  D:Ball
  L:Ball
  Q:Ball
  B:Ball
  W:Ball
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
def rebuild (h:Ball) (Y:Marked) (T:ℕ → Ball) (fee tri pair cross:Ball):Grid:=
  let a:=(h-1)
  let b:=((2*h)-1)
  let c:=((3*h)-1)
  let d:=((4*h)-1)
  let e:=((5*h)-1)
  let f:=(((6*h)-1)*((7*h)-1))
  let z21:=((T 16)/2)
  let z7:=((T 17)/2)
  let z10:=((T 21)-(a*z21))
  let z3:=(((T 16)+(h*z10))-((((3*(h^2))-(3*h))+1)*z21))
  let z22:=((((T 14)+((2/Y.E)*z7))+(((2*Y.rt)/Y.E)*z10))/(4*(a^2)))
  let p3:=(((T 3)+(((2*Y.R)/Y.E)*z3))+(((((3*(Y.V^2))*b)*c)*d)*tri))
  let p7:=(((T 7)-((2*(((h^2)-(3*h))+1))*pair))-((((12*(Y.V^2))*(b^2))*c)*tri))
  let p20:=(((T 20)-((2*(h^2))*pair))+(((((24*h)*(Y.V^2))*b)*c)*tri))
  let q6:=(((T 6)+(((2*Y.m)/Y.E)*fee))-((((12*Y.V)*b)*(((15*(h^2))-(7*h))+1))*tri))
  let q11:=((T 11)+((((6*Y.V)*b)*c)*tri))
  let q19:=((T 19)-((((12*Y.V)*b)*c)*tri))
  let r8:=((((T 8)-fee)+(((3*b)*(((18*(h^2))-(6*h))+1))*tri))+(((12*f)*(((3*(h^2))-(3*h))+1))*cross))
  let r13:=(((T 13)+((((3*h)*b)*c)*tri))+((((6*a)*d)*f)*cross))
  let r15:=(((T 15)+(((6*(b^2))*c)*tri))+((((24*h)*a)*f)*cross))
  let r22:=(((T 22)+(((3*b)*c)*tri))+(((6*a)*f)*cross))
  let pdelta:=((p3-(a*(p7+p20)))/(2*b))
  let pL:=((((2*a)*pdelta)-(p7+p20))/((6*c)*e))
  let p24:=((p20+(((6*h)*e)*pL))/((2*a)*b))
  let p23:=(p24+pdelta)
  let qQ:=((q6-((h*(q19-q11))/b))/(((12*a)*c)*e))
  let q27:=((q11-(((12*c)*e)*qQ))/((4*a)*b))
  let q28:=((q19-(((12*c)*e)*qQ))/((4*a)*b))
  let rB:=((((r13-((2*h)*r15))+((2*h)*r22))-(b*r8))/((((6*a)*b)*c)*e))
  let r29:=((r13+((((6*h)*c)*e)*rB))/(a*b))
  let r30:=((r15+((((6*(h+1))*c)*e)*rB))/((2*a)*b))
  let r31:=((r22+(((6*c)*e)*rB))/(a*b))
  let z6:=(((-(((T 9)+(((2*Y.rt)/Y.E)*z7))+(((2*a)*b)*((((Y.R*z21)+((2*Y.a)*z22))+(Y.g*p23))+(Y.u*p24)))))*Y.E)/2)
  let z0:=(((((((T 4)-(((Y.R^2)/(Y.E^2))*z3))+(h*fee))-((h^2)*((r29-(2*r30))+r31)))+((9*(h^3))*tri))-((((6*b)*c)*f)*cross))*(Y.E^2))
  ⟨z0,z3,z6,z7,z10,fee,z21,z22,p23,p24,pair,q27,q28,r29,r30,r31,tri,pL,qQ,rB,cross⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
structure V3 where
  x:Ball
  y:Ball
  z:Ball
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
def gplus (X:Grid) (r:Ball) (Y:Grid):Grid:=
   ⟨(X.z0+(r*Y.z0)),
   (X.z3+(r*Y.z3)),
   (X.z6+(r*Y.z6)),
   (X.z7+(r*Y.z7)),
   (X.z10+(r*Y.z10)),
   (X.z15+(r*Y.z15)),
   (X.z21+(r*Y.z21)),
   (X.z22+(r*Y.z22)),
   (X.z23+(r*Y.z23)),
   (X.z24+(r*Y.z24)),
   (X.z25+(r*Y.z25)),
   (X.z27+(r*Y.z27)),
   (X.z28+(r*Y.z28)),
   (X.z29+(r*Y.z29)),
   (X.z30+(r*Y.z30)),
   (X.z31+(r*Y.z31)),
   (X.D+(r*Y.D)),
   (X.L+(r*Y.L)),
   (X.Q+(r*Y.Q)),
   (X.B+(r*Y.B)),
   (X.W+(r*Y.W))⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
def special10 (P:Marked) (h:Ball) (Z:Grid):Ball:=
   ((((((((-2)*P.R)*(h-1))*((2*h)-1))*Z.z23)+(((((-4)*P.a)*(h-1))*((2*h)-1))*Z.z27))+(((((-2)*P.g)*(h-1))*((2*h)-1))*Z.z29))+(((((-2)*P.u)*(h-1))*((2*h)-1))*Z.z30))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
def special12 (P:Marked) (h:Ball) (Z:Grid):Ball:=
   (((((((((1/(P.E^2))*Z.z6)+(((2*P.rt)/(P.E^2))*Z.z7))+(((P.rt^2)/(P.E^2))*Z.z10))+(((P.m^2)/(P.E^2))*Z.z15))+(((2*(h-1))*((2*h)-1))*Z.z23))+(((2*h)*((2*h)-1))*Z.z25))+(((((-6)*(P.V^2))*((2*h)-1))*(((14*(h^2))-(7*h))+1))*Z.D))+(((6*((5*h)-1))*(((2*(h^2))-(4*h))+1))*Z.L))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
def special18 (P:Marked) (h:Ball) (Z:Grid):Ball:=
   ((((((((-2)*P.R)*(h-1))*((2*h)-1))*Z.z24)+(((((-4)*P.a)*(h-1))*((2*h)-1))*Z.z28))+(((((-2)*P.g)*(h-1))*((2*h)-1))*Z.z30))+(((((-2)*P.u)*(h-1))*((2*h)-1))*Z.z31))
def vdet (A:V3) (B:V3) (C:V3):Ball:=
   (((A.x*((B.y*C.z)-(B.z*C.y)))-(A.y*((B.x*C.z)-(B.z*C.x))))+(A.z*((B.x*C.y)-(B.y*C.x))))
def vsolve (A:V3) (B:V3) (C:V3) (T:V3):V3:=
   ⟨((vdet T B C)/(vdet A B C)),
   ((vdet A T C)/(vdet A B C)),
   ((vdet A B T)/(vdet A B C))⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
def packed (h:Ball) (P:Marked) (Z:Grid):V3:=
  ⟨special10 P h Z,special12 P h Z,special18 P h Z⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
def missing (h:Ball) (P:Marked) (T:ℕ → Ball) (Z:Grid):V3:=
  ⟨T 10-special10 P h Z,T 12-special12 P h Z,T 18-special18 P h Z⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
def recover (h:Ball) (P:Marked) (T:ℕ → Ball) (fee:Ball):Ball × Grid:=
  let U:=rebuild h P T fee 0 0 0
  let X:=rebuild h P (fun _=>0) 0 1 0 0
  let Y:=rebuild h P (fun _=>0) 0 0 1 0
  let Z:=rebuild h P (fun _=>0) 0 0 0 1
  let A:=packed h P X
  let B:=packed h P Y
  let C:=packed h P Z
  let s:=vsolve A B C (missing h P T U)
  (vdet A B C,gplus (gplus (gplus U s.x X) s.y Y) s.z Z)
end AP.M5
end
section
namespace AP
structure Code where
  p:Rule
  o:Rule
  r:Rule
  z:Rule
namespace Code
def pure (x:Rule):Code:=⟨x,x,0,0⟩
instance (n:ℕ):OfNat Code n:=⟨pure (.num n)⟩
instance:Add Code:=⟨fun a b=>⟨a.p+b.p,a.o+b.o,a.r+b.r,a.z+b.z⟩⟩
instance:Sub Code:=⟨fun a b=>⟨a.p-b.p,a.o-b.o,a.r-b.r,a.z-b.z⟩⟩
instance:Mul Code:=⟨fun a b=>⟨a.p*b.p,a.o*b.o,a.r*b.p+a.o*b.r,a.z*b.p+a.p*b.z⟩⟩
def inv1 (a:Code):=Code.mk (1/a.p) 1 (-a.r/a.p) (-a.z/a.p^2)
end Code
namespace Chart
open Rule
def c:=arg 0
def v:=arg 1
def W:=arg 2
def e:=arg 3
def d:=arg 4
def h:=arg 5
def env {α:Type} (c v W e d h:α):ℕ → α
  | 0 => c
  | 1 => v
  | 2 => W
  | 3 => e
  | 4 => d
  | _ => h
def h0:Code:=⟨h,0,1-d^2,0⟩
def wd:Code:=⟨(e*d)^2,0,d^2,0⟩
def argC (j:ℕ):=Code.pure 1-Code.pure (2*num j)*h0
def pc:ℕ → Code
  | 0 => Code.pure 1
  | j+1 =>
    let a:=argC j
    pc j*(a*a-wd)*(a*(a-h0)).inv1
def q (j:ℕ):=(pc j).p/(1-2*num j*h)
def b:=h0*(Code.pure 1-h0).inv1
def beta:=(1-h)/(1-2*h)
variable (t:Bool)
def δ:=if t then d else (1:Rule)
def ξ:=if t then (1:Rule) else d
def w:=δ t*W
def z:=e^2*w t/(1-2*h)
def z2:Code:=⟨z t^2,0,e^2*(w t)^2/(1-2*h)^2,2*W/(1-2*h)^2⟩
def E:=Code.pure 1-b-(Code.pure 1-Code.pure 2*h0)*z2 t
def A0:=b-h0*z2 t
def G:=Code.pure 1-Code.pure 2*b-(Code.pure 2-Code.pure 3*h0)*z2 t
def U:=(Code.pure 1-Code.pure 2*(h0*h0))*z2 t+Code.pure 2*h0*b
def qq:=(Code.pure 1-h0)*(Code.pure 1-h0)*z2 t
def tq:=(Code.pure 1-Code.pure 2*h0)*(Code.pure 1-h0)*z2 t
def tt:=(Code.pure 1-Code.pure 2*h0)*(Code.pure 1-Code.pure 2*h0)*z2 t
def DD:=E t*h0*b+Code.pure 2*A0 t*qq t
def D:=Code.pure 2*pc 2*E t
def F:=Code.pure 32*E t*(pc 3*G t+Code.pure 2*(pc 2-pc 3)*U t)
def I:=E t*(Code.pure 12*pc 3+Code.pure 48*pc 3*E t+
    Code.pure 24*(Code.pure 4*pc 2-Code.pure 6*pc 3)*(h0+tq t)+
    Code.pure 96*(pc 2-pc 3)*(h0+tq t-h0*E t))
def L:=Code.pure 3*pc 2+(Code.pure 4*pc 1-Code.pure 6*pc 2)*(h0+tt t)
def K:=E t*(Code.pure 12*pc 4*E t+
    Code.pure 48*pc 4*(G t*G t+E t*(h0+qq t)+DD t)+
    Code.pure 48*(Code.pure 4*pc 3-Code.pure 6*pc 4)*E t*(h0+qq t)+
    Code.pure 8*(Code.pure 16*pc 2-Code.pure 48*pc 3+Code.pure 36*pc 4)*
      (U t*U t+DD t)+
    Code.pure 384*(pc 3-pc 4)*(G t*U t-DD t))
def C1:=Code.pure (8*q 1)
def C0:=Code.pure (48*q 2)*E t
def B1:=Code.pure (96*beta*q 2)*E t
def B0:=Code.pure beta*E t*(
    Code.pure (192*q 3)*(E t+G t-A0 t)-
    Code.pure (32*(12*q 3-8*q 2))*(U t+A0 t))
def residue:=3*c*((F t).r-16*(D t).r)+4*((K t).r-30*(D t).r)+
    v^2*(12*c*(D t).p+2*(I t).p)+
    e^2*w t*d*v*(2*c*(B1 t).p+3*(B0 t).p+e^2*v^2*(C0 t).p)
def V:=residue t/(4*(D t).p)
def Y:=3*c^2+12*c+30+e^2*V t
def m:=c^2+(D t).p+(pc 1).p*e^2*v^2
def ratio:=1+(Y t-m t)/m t
def first:=c^3+3*c*((D t).p+e^2*(pc 1).p*v^2)+3*(D t).p*e^2*v^2+(F t).p/4+
    e^4*w t*d*v*((B1 t).p+e^2*v^2*C1.p)/4-Y t*c
def second:=(v*(6*c*((D t).r-2*(pc 1).r)+((I t).r-60*(pc 1).r)/2+
    (L t).p*v^2-(pc 1).p*V t)+
    w t*d*(c*(B1 t).p+(B0 t).p+3*e^2*v^2*(c*C1.p+(C0 t).p))/4)/(pc 1).p
def gradient:=(6*c^2+12*c*e^2*v^2-2*Y t)*(D t).z+c*(F t).z+
  (I t).z*e^2*v^2+(L t).z*e^4*v^4+(K t).z+
  v*ξ t*(c*(B1 t).p+(B0 t).p+e^2*v^2*(c*C1.p+(C0 t).p))+
  e^4*d*w t*v*(c*(B1 t).z+(B0 t).z+e^2*v^2*(C0 t).z)
end Chart
end AP
end
section
namespace AP.M5
open MT Ball
def Ball.sqrt (x:Ball):Ball:=
  ⟨x.jet.root (Nat.sqrt (Scl^3/x.jet.constant.toNat))⟩
structure Port where
  e:Ball
  d:Ball
  v:Ball
  w:Ball
namespace Port
variable (x:Port)
def H:=1-x.d^2
def u:=x.e^2
def h:=x.u*x.H
def t:=x.u*x.w
def η:=1/(1-x.h)
def K:=1/(1-2*x.h)
def E:=1-x.h*x.η-x.t^2*x.K
def φ:=4*x.H+x.u*x.w^2
def V:=x.φ.sqrt
def marks (c:Ball):Marked:=
  let z:=x.t*x.K
  let w:=x.e*x.w*x.K/x.v
  let l:=x.e*x.v
  let q:=(1-x.h)*z
  let b:=x.h*x.η
  ⟨c,x.E,l^2,l*x.t,x.E*(1-x.h)*w,l*q,1-2*b-(2-3*x.h)*z^2,
    (1-2*x.h^2)*z^2+2*x.h*b,w⟩
end Port
end AP.M5
end
section
namespace AP.M5
open MT Ball
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
structure Site where
  a:Ball
  b:Ball
  c:Ball
  x:Ball
  y:Ball
  z:Ball
  t:Ball
namespace Site
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def add (X Y:Site):=(⟨X.a+Y.a,X.b+Y.b,X.c+Y.c,X.x+Y.x,X.y+Y.y,X.z+Y.z,X.t+Y.t⟩:Site)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def sub (X Y:Site):=X.add (⟨(-1)*Y.a,(-1)*Y.b,(-1)*Y.c,(-1)*Y.x,(-1)*Y.y,(-1)*Y.z,(-1)*Y.t⟩:Site)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def Scl (x:Ball) (X:Site):=(⟨x*X.a,x*X.b,x*X.c,x*X.x,x*X.y,x*X.z,x*X.t⟩:Site)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def spot (x:Ball) (i j:ℕ):=if i=j then x else 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def dot (X Y:Site) (i:ℕ):Ball:=
  (((((((X.a*(((((spot Y.a i 0)+(spot Y.b i 1))+(spot Y.c i 2))+(spot Y.y i 1))+(spot Y.t i 2)))+(X.b*(((((spot Y.a i 1)+(spot Y.b i 16))+(spot Y.c i 3))+(spot Y.y i 16))+(spot Y.t i 3))))+(X.c*(((((spot Y.a i 2)+(spot Y.b i 3))+(spot Y.c i 4))+(spot Y.y i 3))+(spot Y.t i 4))))+(X.x*((((spot Y.x i 1)+(spot Y.y i 17))+(spot Y.z i 9))+(spot Y.t i 5))))+(X.y*(((((((spot Y.a i 1)+(spot Y.b i 16))+(spot Y.c i 3))+(spot Y.x i 17))+(spot Y.y i 21))+(spot Y.z i 14))+(spot Y.t i 7))))+(X.z*((((spot Y.x i 9)+(spot Y.y i 14))+(spot Y.z i 12))+(spot Y.t i 6))))+(X.t*(((((((spot Y.a i 2)+(spot Y.b i 3))+(spot Y.c i 4))+(spot Y.x i 5))+(spot Y.y i 7))+(spot Y.z i 6))+(spot Y.t i 8))))
end Site
end AP.M5
end
section
namespace AP.M5
open MT Ball
namespace Port
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def X (x:Port):Site:=⟨1,0,0,0,0,0,0⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def Y (x:Port):Site:=⟨0,(1/(x.v^2)),0,0,0,0,0⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def Z₀ (x:Port):Site:=⟨(1/50),0,((49/50)/x.E),0,0,0,0⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def head (x:Port):Site:=⟨((x.η*x.u)*x.H),((((x.u*(1-x.h))*(x.K^2))*(x.w^2))/(x.v^2)),0,0,0,0,0⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def C (x:Port):Site:=(Site.sub x.head x.Z₀)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def L (x:Port):Site:=⟨0,0,0,((((((4*x.η)*x.e)*x.u)*x.H)*x.w)/x.v),((((((((-4)*x.η)*(x.u^2))*(x.w^2))*x.H)*x.K)*(1+(x.h*x.K)))/(x.v^2)),(((((-4)*x.e)*x.w)*x.K)/x.v),4⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def J₀ (x:Port):Site:=⟨0,0,0,((((2*x.η)*x.u)*x.H)/x.v),((((2*x.e)*x.w)*x.K)/(x.v^2)),(2/x.v),0⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def Z (x:Port):Site:=(Site.add (Site.Scl (x.w^2) x.Y) (Site.Scl (4*x.H) x.Z₀))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def A (x:Port):Site:=(Site.add x.Z (Site.Scl (4*x.H) x.C))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def J (x:Port):Site:=(Site.Scl ((-x.K)*x.w) x.Y)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def gap (x:Port):Site:=(Site.sub x.Y (Site.Scl x.u x.Z₀))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def aux (x:Port):Site:=(Site.sub x.A (Site.Scl 3 x.Z))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def rem (x:Port):Site:=(Site.add (Site.Scl (x.u*x.K) x.C) (Site.sub (Site.Scl ((-(x.u^2))*x.K) x.Z) x.gap))
end Port
end AP.M5
end
section
namespace AP.M5
open MT Ball
namespace Port
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def a1 (C:Tariff):Ball:=if C.mixed then (9/16) else 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def a2 (C:Tariff):Ball:=if C.mixed then (3/32) else (1/40)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def a3 (C:Tariff):Ball:=if C.mixed then ((-1)/4) else 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def a4 (C:Tariff):Ball:=if C.mixed then 2 else 3
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def balance (x:Port) (i:ℕ):=((x.u*(x.φ^2))*((((Site.dot x.Y x.L i)-(Site.dot x.J₀ x.J₀ i))-((2*x.e)*(Site.dot x.J x.J₀ i)))+((((4*x.u)*x.η)*x.H)*(Site.dot x.Y x.X i))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def line (x:Port) (i:ℕ):=((((x.u*x.φ)*x.V)/4)*((Site.dot (Site.add (Site.Scl x.e x.J) x.J₀) x.L i)+(x.u*(Site.dot x.J₀ x.aux i))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def drift (x:Port) (i:ℕ):=((((x.e*x.w)*x.φ)*x.V)*(Site.dot x.Y x.rem i))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def rise (x:Port) (i:ℕ):=(((((4*x.e)*x.w)*x.V)*x.H)*(Site.dot x.gap x.gap i))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def primary (x:Port) (C:Tariff) (i:ℕ):=(((((((a1 C)*x.u)*x.φ)*(((Site.dot x.L x.L i)+(((8*x.u)*x.H)*(Site.dot x.C x.L i)))+(((16*x.u)*x.H)*(Site.dot x.C x.C i))))+((((16*(a2 C))*x.H)*x.φ)*(Site.dot x.gap x.gap i)))+(((((4*(a3 C))*x.H)*x.u)*x.φ)*((Site.dot x.L x.gap i)+(4*(Site.dot x.C x.gap i)))))+((a4 C)*(x.balance i)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def charge (x:Port) (C:Tariff) (b:Bool) (i:ℕ):=
  if b then x.primary C i+x.line i-x.drift i
  else x.primary C i-x.line i+x.drift i+x.rise i
end Port
end AP.M5
end
section
namespace AP.M5
open MT Ball
namespace Port
variable (x:Port)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def arg (j:ℕ):=1-2*Ball.nat j*x.h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def pc:ℕ → Ball
  | 0 => 1
  | j+1 => pc j*((x.arg j)^2-(x.e*x.d)^2)/(x.arg j*(x.arg j-x.h))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def qc (j:ℕ):= -x.e*x.d*(x.pc j/x.arg j)
end Port
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def nominal (p q:ℕ → Ball) (c L:Ball):ℕ → Ball
  | 0 => ((L-1)*((c^2)^2))
  | 1 => ((((2*L)-6)*(c^2))*(p 1))
  | 2 => ((((4*L)-12)*(c^2))*(p 2))
  | 3 => ((((4*L)*(p 1))*(p 2))-(12*(p 3)))
  | 4 => (((4*L)*((p 2)^2))-(12*(p 4)))
  | 5 => ((96*c)*(q 2))
  | 6 => (192*(q 3))
  | 7 => ((-24)*((4*(p 2))-(6*(p 3))))
  | 8 => ((-48)*((4*(p 3))-(6*(p 4))))
  | 9 => (((-24)*c)*(p 2))
  | 10 => (((-32)*c)*(p 3))
  | 11 => (192*(q 3))
  | 12 => ((-48)*(p 3))
  | 13 => ((-48)*(p 4))
  | 14 => (48*(q 2))
  | 15 => ((-384)*((p 3)-(p 4)))
  | 16 => ((L*((p 1)^2))-(3*(p 2)))
  | 17 => ((8*c)*(q 1))
  | 18 => (((-64)*c)*((p 2)-(p 3)))
  | 19 => ((-32)*((12*(q 3))-(8*(q 2))))
  | 20 => ((-96)*((p 2)-(p 3)))
  | 21 => (((-4)*(p 1))+(6*(p 2)))
  | 22 => ((-8)*(((16*(p 2))-(48*(p 3)))+(36*(p 4))))
  | _ => 0
end AP.M5
end
section
namespace AP.M5
open MT Ball
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def pos2 (a b d:Ball):=a.pos && (a*d-b^2).pos
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def pos3 (a b d c e f:Ball):=a.pos &&
  pos2 (d-b^2/a) (e-b*c/a) (f-c^2/a)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def pos4 (a b d c e f g h i j:Ball):=a.pos &&
  pos3 (d-b^2/a) (e-b*c/a) (f-c^2/a) (h-b*g/a) (i-c*g/a) (j-g^2/a)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def Grid.valid (Z:Grid) (x y b t:Ball):=
  let m:=Z.z25/2
  x.pos && Z.z3.pos && pos2 y Z.z7 Z.z10 && Z.z15.pos &&
  pos4 (m+b/2) Z.z22 (Z.z21+t) Z.z27 Z.z23 Z.z29 Z.z28 Z.z24 Z.z30 Z.z31 &&
  (m-b/2).pos && Z.D.pos && pos2 Z.L Z.Q Z.B && Z.W.pos
end AP.M5
end
section
namespace AP.M5
open MT Ball
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def tune (h:Ball) (R:ℕ → Ball) (f:Ball):=
  (2*f-1)*R 16/(1+3*h-3*h^2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def adjust (h r b t:Ball) (R:ℕ → Ball) (i:ℕ):=
  if i=7 then R i-2*b*h^2 else
  if i=9 then R i+2*t*r*(1-h)*(1-2*h) else
  if i=12 then R i+2*b*h^2 else
  if i=16 then R i-t*(1-3*h+3*h^2) else
  if i=20 then R i-2*b*(1-3*h+h^2) else
  if i=21 then R i-t*(h-1) else R i
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
def judge (h:Ball) (P:Marked) (L:ℕ → Ball) (fee b f:Ball):=
  let t:=tune h L f
  let U:=adjust h P.R b t L
  (recover h P U fee).2.valid (L 0) (L 1) b t
end AP.M5
end
section
namespace AP.M5
open MT Ball
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
structure Choice where
  fee:Ball
  b:Ball
  f:Ball
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
structure Test where
  L:Choice
  R:Choice
  C:Tariff
namespace Test
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def accept (τ:Test) (x:Port) (c L r:Ball) (b:Bool):=
  let h:=x.h
  let m:=x.marks c
  let T:=M5.nominal x.pc x.qc c L
  judge h m T τ.L.fee τ.L.b τ.L.f &&
    judge h m (fun i=>T i-r*x.charge τ.C b i) τ.R.fee τ.R.b τ.R.f
end Test
end AP.M5
end
section
namespace AP
open Finset
def roll: {n:ℕ} → (Fin n → Jt) → Jt
  | 0,_ => Jt.zero
  | _+1,f => (f 0).add (roll fun j => f j.succ)
def rollN: {n:ℕ} → (Fin n → ℕ) → ℕ
  | 0,_ => 0
  | _+1,f => f 0+rollN (fun j => f j.succ)
variable {n:ℕ}
structure Square (n:ℕ) where
  mat:Fin n → Fin n → ℤ
  radius:Fin n → ℕ
namespace Square
variable (T:Square n)
def product (b:Fin n → Jt) (i:Fin n):=
  roll (fun j=>(Jt.fixed (T.mat i j)).mul (b j))
def err (d:Fin n → Fin n → Jt) (i j:Fin n):=
  (Jt.num (if i=j then 1 else 0)).sub (T.product (fun k=>d k j) i)
def yes (b:Fin n → Jt) (d:Fin n → Fin n → Jt):Bool:=
  decide (∀ i:Fin n,
    (T.product b i).size<half∧(∀ j:Fin n,(T.err d i j).size<half) ∧
    (T.product b i).magnitude*Scl +
      rollN (fun j=>(T.err d i j).magnitude*T.radius j)<Scl*T.radius i)
end Square
end AP
end
section
namespace AP
open Rule
variable {n:ℕ}
def fill {α:Type} (g:ℕ → α) (x:Fin n → α):ℕ → α:=
  fun i=>if hi:i<n then x ⟨i,hi⟩ else g i
namespace Square
variable (T:Square n) (F:Fin n → Rule) (b:Jets) (y:Fin n → Jt)
def wide:Jets:=fill b (fun i=>(y i).enlarge (T.radius i))
def verify:Bool:=
  (decide (∀ i:Fin n,(run (T.wide b y) (F i)).size<half)) &&
  T.yes (fun i=>run (fill b y) (F i)) (fun i j=>quick (T.wide b y) (diff j.val (F i)))
end Square
end AP
end
section
namespace AP.Chart
open Rule
variable {n:ℕ}
def laws (t:Bool) (i:Fin n):Rule:=
  if i.val=0 then first t else if i.val=1 then second t else gradient t
def data {α:Type} [Zero α] (e d h w:α):ℕ → α:=env 0 0 w e d h
instance:Zero Jt:=⟨Jt.zero⟩
end AP.Chart
end
section
namespace AP.Rule
def plus (x y:Rule):=
  match x,y with
  | num a,num b => num (a+b)
  | num 0,z | z,num 0 => z
  | z,w => z+w
def minus (x y:Rule):=
  match x,y with
  | num a,num b => if b≤ a then num (a-b) else sub (num a) (num b)
  | z,num 0 => z
  | z,w => z-w
def times (x y:Rule):=
  match x,y with
  | num a,num b => num (a*b)
  | num 0,_ | _,num 0 => num 0
  | num 1,z | z,num 1 => z
  | z,w => z*w
def compact:Rule → Rule
  | arg i => arg i
  | num i => num i
  | add x y => plus x.compact y.compact
  | sub x y => minus x.compact y.compact
  | mul x y => times x.compact y.compact
  | inv x => (compact x)⁻¹
end AP.Rule
end
section
section

end
section
namespace AP
open Rule
variable {n:ℕ}
namespace Square
variable (T:Square n) (F:Fin n → Rule) (g:Jets) (seed:Fin n → ℤ)
def prediction (T:Square n) (F:Fin n → Rule) (g:Jets) (seed:Fin n → ℤ):ℕ → Fin n → Jt
  | 0,i => Jt.fixed (seed i)
  | d+1,i =>
    let y:=prediction T F g seed d
    let f:=fun j=>run (fill g y) (F j)
    ((y i).sub (T.product f i)).cut
end Square
namespace Jt
def unpack (x:Jt):Poly:=fun i=>((digit x.word i:ℕ):ℤ)-shiftV i
end Jt
end AP
end
section
namespace AP
open Rule
namespace Jt
def sq (x:Jt):=x.mul x
def pow3 (x:Jt):=(x.mul x).mul x
def sqrt (x:Jt):=x.root (Nat.sqrt (Scl^3/x.constant.toNat))
end Jt
structure Plane where
  e:Jt
  d:Jt
namespace Plane
variable (P:Plane)
def u:=P.e.sq
def H:=(Jt.num 1).sub P.d.sq
def h:=P.u.mul P.H
def data (w:Jt):=Chart.data P.e P.d P.h w
def localV (W:Jt):=((Jt.num 4).mul P.H).add (P.u.mul (P.d.mul W).sq)
def alpha (W:Jt):=((P.u.mul (P.d.mul W)).mul P.e).mul (P.localV W).sqrt
def beta (W:Jt):=(P.h.mul P.u).mul (P.localV W)
def tests (y:Fin 3 → Jt):Bool:=
  let W:=y 2
  let E:=run (fill (P.data 0) y) (Chart.E true).p
  (((Jt.num 8).mul W).sub (Jt.num 9)).pos && (y 0).pos && (y 1).pos && E.pos &&
  ((Jt.num 1).sub ((Jt.num 4).mul (P.u.mul (P.localV W)))).pos &&
  ((Jt.num 1).sub ((Jt.num 3).mul ((P.alpha W).add ((Jt.num 2).mul (P.beta W))))).pos
end Plane
end AP
end
section
namespace AP
open Rule
structure Plan (n:ℕ) where
  T:Square n
  seed:Fin n → ℤ
  steps:ℕ
namespace Plan
variable (J:Plan 3)
def center (P:Plane):=J.T.prediction (Chart.laws true) (P.data 0) J.seed J.steps
end Plan
end AP
end
section
namespace AP
namespace Jt
def rat (n d:ℕ):Jt:=(fixed ((Scl*n/d:ℕ):ℤ)).enlarge (if Scl*n%d=0 then 0 else 1)
def byNat (x:Jt) (d:ℕ):Jt:=x.mul (num d).inverse
end Jt
structure Rect where
  tail:Bool
  m:ℤ
  r:ℤ
  n:ℤ
  s:ℤ
namespace Rect
variable (B:Rect)
def U:=Jt.line B.m B.r 30
def V:=Jt.line B.n B.s 33
def plane:Plane:=
  if B.tail then
    let h:=B.V.byNat 50
    let x:=((Jt.rat 223 500).sub (((Jt.num 22).mul h).byNat 5)).sub (B.U.byNat 10)
    let e:=(x.sq.add h).sqrt
    ⟨e,x.mul e.inverse⟩
  else ⟨B.U,B.V⟩
end Rect
end AP
end
section
namespace AP
open Rule
variable {n:ℕ}
namespace Square
variable (T:Square n) (F:Fin n → Rule) (b:Jets) (y:Fin n → Jt)
def short:Bool:=
  (decide (∀ i:Fin n,(run (T.wide b y) (F i)).size<half)) &&
  T.yes (fun i=>run (fill b y) (F i)) (fun i j=>run (T.wide b y) (diff j.val (F i)).compact)
end Square
namespace Chart
def reduced (t:Bool) (i:Fin n):Rule:=(laws t i).compact
end Chart
end AP
end
section
section
namespace AP
namespace CoreMap
open Rule
def k1:=add (arg 0) (arg 0)
def k3:=mul (arg 0) (arg 0)
def k4:=add (mul k1 (arg 0)) k3
def k10:=mul (arg 3) (arg 4)
def k11:=mul k10 k10
def k14:=sub (num 1) (arg 5)
def k15:=inv k14
def k16:=mul (sub (num 1) k11) k15
def k17:=mul (num 2) (arg 5)
def k18:=sub (num 1) k17
def k19:=mul k18 k18
def k20:=sub k19 k11
def k22:=sub k18 (arg 5)
def k24:=inv (mul k18 k22)
def k25:=mul (mul k16 k20) k24
def k26:=mul (num 2) k25
def k27:=mul (arg 5) k15
def k28:=sub (num 1) k27
def k29:=mul (arg 3) (arg 3)
def k31:=mul (arg 4) (arg 2)
def k32:=mul k29 k31
def k33:=inv k18
def k34:=mul k32 k33
def k35:=mul k34 k34
def k37:=sub k28 (mul k18 k35)
def k38:=mul k26 k37
def k39:=mul k29 k16
def k41:=mul (arg 1) (arg 1)
def k42:=mul k39 k41
def k43:=add k38 k42
def k48:=add (mul (num 3) k1) (num 12)
def k51:=mul (arg 4) (arg 4)
def k52:=sub (num 1) k51
def k53:=mul k52 k15
def k54:=sub (num 0) k53
def k55:=mul (num 2) k52
def k56:=sub (num 0) k55
def k60:=inv k19
def k61:=mul (mul k29 (mul k31 k31)) k60
def k63:=sub k54 (add (mul k56 k35) k61)
def k64:=mul (num 32) k63
def k67:=sub (num 1) (mul (num 4) (arg 5))
def k69:=sub (mul k67 k67) k11
def k71:=sub k67 (arg 5)
def k73:=inv (mul k67 k71)
def k74:=mul (mul k25 k69) k73
def k76:=sub (num 1) (mul (num 2) k27)
def k78:=sub (num 2) (mul (num 3) (arg 5))
def k80:=sub k76 (mul k78 k35)
def k82:=sub k25 k74
def k83:=mul (num 2) k82
def k86:=sub (num 1) (mul (num 2) (mul (arg 5) (arg 5)))
def k88:=mul k17 k27
def k89:=add (mul k86 k35) k88
def k91:=add (mul k74 k80) (mul k83 k89)
def k95:=sub (num 0) k52
def k98:=add (mul (sub (num 0) k51) k15) (mul (sub (num 0) k95) k15)
def k110:=add (mul (add (mul k98 k20) (sub (add (mul k56 k18) k56) k51)) k24) (mul (sub (num 0) (add (mul k56 k22) (sub k56 k52))) k24)
def k113:=sub (num 0) (mul (num 4) k52)
def k124:=add (mul (add (mul k110 k69) (sub (add (mul k113 k67) k113) k51)) k73) (mul (sub (num 0) (add (mul k113 k71) (sub k113 k52))) k73)
def k127:=sub (num 0) (mul (num 2) k53)
def k129:=sub (num 0) (mul (num 3) k52)
def k133:=sub k127 (add (mul k129 k35) (mul (num 2) k61))
def k135:=sub k110 k124
def k136:=mul (num 2) k135
def k142:=mul (num 2) k110
def k145:=add (mul k142 k37) (mul (num 2) k63)
def k147:=sub (add (mul k64 k91) (mul (num 32) (add (add (mul k124 k80) k133) (mul k136 k89)))) (mul (num 16) k145)
def k152:=mul k32 (arg 4)
def k153:=mul k152 (arg 1)
def k155:=mul k14 k33
def k158:=mul k25 (inv k67)
def k159:=mul (mul (num 96) k155) k158
def k160:=mul k159 k37
def k165:=inv (mul (num 4) k38)
def k166:=mul (add (add (mul (num 3) k147) (mul k41 (mul (num 12) k38))) (mul k153 (mul (num 2) k160))) k165
def k168:=add k48 (mul k29 k166)
def k171:=mul (num 12) (arg 0)
def k174:=add (add (mul (num 3) k3) k171) (num 30)
def k175:=mul (num 3) (arg 0)
def k179:=sub (num 1) (mul (num 6) (arg 5))
def k181:=sub (mul k179 k179) k11
def k183:=sub k179 (arg 5)
def k185:=inv (mul k179 k183)
def k186:=mul (mul k74 k181) k185
def k187:=mul (num 12) k186
def k190:=mul (num 48) k186
def k192:=mul k14 k14
def k193:=mul k192 k35
def k194:=add (arg 5) k193
def k200:=sub k27 (mul (arg 5) k35)
def k201:=mul (num 2) k200
def k203:=add (mul (mul k37 (arg 5)) k27) (mul k201 k193)
def k204:=add (add (mul k80 k80) (mul k37 k194)) k203
def k210:=mul (num 48) (sub (mul (num 4) k74) (mul (num 6) k186))
def k211:=mul k210 k37
def k216:=mul (num 48) k74
def k221:=mul (num 8) (add (sub (mul (num 16) k25) k216) (mul (num 36) k186))
def k223:=add (mul k89 k89) k203
def k228:=mul (num 384) (sub k74 k186)
def k230:=sub (mul k80 k89) k203
def k232:=add (add (add (add (mul k187 k37) (mul k190 k204)) (mul k211 k194)) (mul k221 k223)) (mul k228 k230)
def k236:=sub (num 0) (mul (num 6) k52)
def k247:=add (mul (add (mul k124 k181) (sub (add (mul k236 k179) k236) k51)) k185) (mul (sub (num 0) (add (mul k236 k183) (sub k236 k52))) k185)
def k248:=mul (num 12) k247
def k252:=mul (num 48) k247
def k258:=add (mul k95 k14) k95
def k261:=add k52 (add (mul k258 k35) k61)
def k269:=mul (num 2) (sub k53 (mul k52 k35))
def k271:=add (mul (add (mul k63 (arg 5)) k52) k27) (mul k269 k193)
def k279:=mul (num 48) (sub (mul (num 4) k124) (mul (num 6) k247))
def k281:=sub (num 4) (num 6)
def k282:=mul (num 48) k281
def k284:=add (mul k279 k37) (mul k282 k63)
def k290:=mul (num 48) k124
def k294:=mul (num 8) (add (sub (mul (num 16) k110) k290) (mul (num 36) k247))
def k298:=mul (num 8) (add (sub (num 16) (num 48)) (num 36))
def k301:=sub (num 0) (mul (num 2) (mul k52 (arg 5)))
def k304:=mul k55 k27
def k305:=add (add (mul k301 k35) k61) k304
def k312:=mul (num 384) (sub k124 k247)
def k321:=mul (num 12) k74
def k328:=mul (num 24) (sub (mul (num 4) k25) (mul (num 6) k74))
def k329:=mul k18 k14
def k331:=add (arg 5) (mul k329 k35)
def k334:=mul (num 96) k82
def k336:=sub k331 (mul (arg 5) k37)
def k338:=add (add (add k321 (mul k216 k37)) (mul k328 k331)) (mul k334 k336)
def k341:=add (mul k171 k38) (mul (num 2) (mul k37 k338))
def k344:=mul (num 2) (arg 0)
def k346:=mul k155 k37
def k349:=mul k74 (inv k179)
def k350:=mul (num 192) k349
def k357:=mul (num 32) (sub (mul (num 12) k349) (mul (num 8) k158))
def k360:=sub (mul k350 (sub (add k37 k80) k200)) (mul k357 (add k89 k200))
def k361:=mul k346 k360
def k364:=mul k29 k41
def k365:=mul (num 48) k158
def k366:=mul k365 k37
def k368:=add (add (mul k344 k160) (mul (num 3) k361)) (mul k364 k366)
def k370:=add (add (add (mul k175 k147) (mul (num 4) (sub (add (mul k63 k232) (add (add (add (add (add (mul k248 k37) (mul (num 12) k63)) (add (mul k252 k204) (mul (num 48) (add (add (add (mul k133 k80) k133) (add (mul k63 k194) k261)) k271)))) (add (mul k284 k194) (mul k282 k261))) (add (mul k294 k223) (mul k298 (add (mul k305 k89) k271)))) (mul k312 k230))) (mul (num 30) k145)))) (mul k41 k341)) (mul k153 k368)
def k371:=mul k370 k165
def k373:=add k174 (mul k29 k371)
def k375:=sub (add k4 (mul (num 3) k43)) (add (mul k168 (arg 0)) k373)
def k376:=add (arg 1) (arg 1)
def k378:=mul k175 (mul k39 k376)
def k380:=mul (mul (num 3) k38) k29
def k384:=mul (mul k29 (arg 3)) (arg 3)
def k386:=mul (mul k384 k31) (arg 4)
def k388:=mul (num 8) (mul k16 k33)
def k389:=mul k364 k388
def k390:=add k160 k389
def k392:=mul k386 (arg 1)
def k393:=mul k29 k376
def k394:=mul k393 k388
def k397:=inv (num 4)
def k406:=mul (add (mul k376 k341) (add (mul k152 k368) (mul k153 (mul k393 k366)))) k165
def k407:=mul k29 k406
def k409:=sub (add (add k378 (mul k380 k376)) (mul (add (mul k386 k390) (mul k392 k394)) k397)) (mul k407 (arg 0))
def k410:=mul k29 (arg 4)
def k411:=mul k410 k33
def k414:=add (mul k411 k34) (mul k34 k411)
def k416:=sub (num 0) (mul k18 k414)
def k417:=mul k26 k416
def k423:=mul (num 32) k416
def k425:=mul (num 32) k37
def k427:=sub (num 0) (mul k78 k414)
def k429:=mul k86 k414
def k431:=add (mul k74 k427) (mul k83 k429)
def k436:=mul k384 (arg 4)
def k438:=mul (mul k436 (arg 4)) (arg 1)
def k440:=mul k159 k416
def k447:=mul k31 (arg 4)
def k450:=mul (mul k29 (add (mul (arg 4) k31) k447)) k60
def k452:=sub (num 0) (add (mul k56 k414) k450)
def k461:=sub (num 0) (add (mul k129 k414) (mul (num 2) k450))
def k469:=add (mul k142 k416) (mul (num 2) k452)
def k479:=mul k192 k414
def k486:=sub (num 0) (mul (arg 5) k414)
def k487:=mul (num 2) k486
def k491:=add (mul (mul k416 (arg 5)) k27) (add (mul k487 k193) (mul k201 k479))
def k492:=add (add (add (mul k427 k80) (mul k80 k427)) (add (mul k416 k194) (mul k37 k479))) k491
def k495:=mul k210 k416
def k503:=add (add (mul k429 k89) (mul k89 k429)) k491
def k509:=sub (add (mul k427 k89) (mul k80 k429)) k491
def k511:=add (add (add (add (mul k187 k416) (mul k190 k492)) (add (mul k495 k194) (mul k211 k479))) (mul k221 k503)) (mul k228 k509)
def k526:=add (mul k258 k414) k450
def k537:=add (mul (mul k452 (arg 5)) k27) (add (mul (mul (num 2) (sub (num 0) (mul k52 k414))) k193) (mul k269 k479))
def k571:=mul k329 k414
def k575:=sub k571 (mul (arg 5) k416)
def k577:=add (add (mul k216 k416) (mul k328 k571)) (mul k334 k575)
def k588:=mul k155 k416
def k595:=sub (mul k350 (sub (add k416 k427) k486)) (mul k357 (add k429 k486))
def k597:=add (mul k588 k360) (mul k346 k595)
def k600:=mul k365 k416
def k601:=mul k364 k600
def k612:=add (mul (add (add (add (mul k175 (sub (add (add (mul (mul (num 32) k452) k91) (mul k64 k431)) (mul (num 32) (add (add (mul k124 k427) k461) (mul k136 k429)))) (mul (num 16) k469))) (mul (num 4) (sub (add (add (mul k452 k232) (mul k63 k511)) (add (add (add (add (add (mul k248 k416) (mul (num 12) k452)) (add (mul k252 k492) (mul (num 48) (add (add (add (add (mul k461 k80) (mul k133 k427)) k461) (add (add (mul k452 k194) (mul k63 k479)) k526)) k537)))) (add (add (mul (add (mul k279 k416) (mul k282 k452)) k194) (mul k284 k479)) (mul k282 k526))) (add (mul k294 k503) (mul k298 (add (add (mul (add (mul k301 k414) k450) k89) (mul k305 k429)) k537)))) (mul k312 k509))) (mul (num 30) k469)))) (mul k41 (add (mul k171 k417) (mul (num 2) (add (mul k416 k338) (mul k37 k577)))))) (add (mul (mul (mul k410 (arg 4)) (arg 1)) k368) (mul k153 (add (add (mul k344 k440) (mul (num 3) k597)) k601)))) k165) (mul k370 (mul (sub (num 0) (mul k165 k165)) (mul (num 4) k417)))
def k613:=mul k29 k612
def k615:=sub (add (add (add (mul k175 k417) (mul (mul (mul (num 3) k417) k29) k41)) (mul (add (mul k423 k91) (mul k425 k431)) k397)) (mul (add (mul k438 k390) (mul k392 k440)) k397)) (mul k613 (arg 0))
def k616:=mul k3 (arg 0)
def k628:=sub (add (add (add (add k616 (mul k175 k43)) (mul k380 k41)) (mul (mul k425 k91) k397)) (mul (mul k392 k390) k397)) (mul k373 (arg 0))
def k629:=mul (num 2) k98
def k630:=sub k145 k629
def k635:=mul (num 3) k29
def k636:=mul k635 k41
def k637:=mul k636 k388
def k642:=inv k16
def k643:=mul (add (mul (arg 1) (sub (mul (num 6) k630) (mul k16 k166))) (mul (mul k447 (add k160 k637)) k397)) k642
def k644:=mul (num 6) (arg 0)
def k647:=mul (num 12) k124
def k655:=mul (num 24) (sub (mul (num 4) k110) (mul (num 6) k124))
def k657:=mul (num 24) k281
def k659:=add (mul k56 k14) k95
def k666:=mul (num 96) k135
def k671:=mul (num 60) k98
def k673:=inv (num 2)
def k676:=mul (num 3) k25
def k679:=sub (mul (num 4) k16) (mul (num 6) k25)
def k683:=add k676 (mul k679 (add (arg 5) (mul k19 k35)))
def k687:=sub (add (add (mul k644 k630) (mul (sub (add (mul k63 k338) (add (add (add k647 (add (mul k290 k37) (mul (num 48) k63))) (add (mul k655 k331) (mul k657 (add k52 (add (mul k659 k35) k61))))) (mul k666 k336))) k671) k673)) (mul k683 k41)) (mul k16 k371)
def k693:=mul k635 k376
def k694:=mul (arg 0) k388
def k695:=add k694 k366
def k700:=mul (add (add k687 (mul (arg 1) (sub (mul k683 k376) (mul k16 k406)))) (mul (mul k447 (mul k693 k695)) k397)) k642
def k727:=add (mul (arg 0) k160) k361
def k729:=add k727 (mul k636 k695)
def k732:=add (mul (arg 0) k440) k597
def k739:=mul (add (mul (arg 1) (sub (add (add (mul k644 k469) (mul (add (add (mul k452 k338) (mul k63 k577)) (add (add (add (mul k290 k416) (mul (num 48) k452)) (add (mul k655 k571) (mul k657 (add (mul k659 k414) k450)))) (mul k666 k575))) k673)) (mul (mul k679 (mul k19 k414)) k41)) (mul k16 k612))) (mul (add (mul k51 k729) (mul k447 (add k732 (mul k636 k600)))) k397)) k642
def k744:=mul (add (mul (arg 1) k687) (mul (mul k447 k729) k397)) k642
def k748:=add (mul (num 6) k1) (mul (mul (num 12) k29) k41)
def k752:=mul (mul (num 2) (arg 2)) k60
def k754:=sub (num 0) (mul k18 k752)
def k755:=mul k26 k754
def k757:=mul (num 32) k754
def k760:=sub (num 0) (mul k78 k752)
def k762:=mul k86 k752
def k764:=add (mul k74 k760) (mul k83 k762)
def k766:=add (mul k757 k91) (mul k425 k764)
def k770:=mul k436 k31
def k771:=mul k770 (arg 1)
def k772:=mul k159 k754
def k774:=add (add (add (mul (sub k748 (mul (num 2) k168)) k755) k766) (mul (arg 1) k390)) (mul k771 k772)
def k775:=mul k171 k29
def k776:=mul k775 k376
def k782:=mul k329 k752
def k788:=add (add (mul k216 k754) (mul k328 k782)) (mul k334 (sub k782 (mul (arg 5) k754)))
def k791:=mul (add (mul k754 k338) (mul k37 k788)) k29
def k796:=mul (mul k679 (mul k19 k752)) k384
def k800:=mul k41 (arg 1)
def k802:=mul k796 (add (mul (add (mul k376 (arg 1)) k41) (arg 1)) k800)
def k805:=add k727 (mul k364 k695)
def k810:=mul (arg 0) k772
def k811:=mul k155 k754
def k815:=sub (num 0) (mul (arg 5) k752)
def k820:=sub (mul k350 (sub (add k754 k760) k815)) (mul k357 (add k762 k815))
def k824:=mul k365 k754
def k825:=mul k364 k824
def k826:=add (add k810 (add (mul k811 k360) (mul k346 k820))) k825
def k828:=mul k393 k824
def k831:=add (add (add (add (mul (sub k776 (mul (num 2) k407)) k755) (mul k791 k376)) k802) (add k805 (mul (arg 1) (mul k393 k695)))) (add (mul k770 k826) (mul k771 k828))
def k837:=add (mul (num 6) k3) (mul k775 k41)
def k839:=sub k837 (mul (num 2) k373)
def k840:=mul (num 2) k60
def k842:=sub (num 0) (mul k18 k840)
def k843:=mul k26 k842
def k846:=mul (num 32) k842
def k852:=sub (num 0) (mul k78 k840)
def k854:=mul k86 k840
def k856:=add (mul k74 k852) (mul k83 k854)
def k867:=mul k329 k840
def k873:=add (add (mul k216 k842) (mul k328 k867)) (mul k334 (sub k867 (mul (arg 5) k842)))
def k883:=mul k800 (arg 1)
def k884:=mul (mul (mul k679 (mul k19 k840)) k384) k883
def k889:=mul k187 k754
def k894:=mul k192 k752
def k899:=mul (mul k754 (arg 5)) k27
def k900:=mul (num 2) k815
def k904:=add k899 (add (mul k900 k193) (mul k201 k894))
def k908:=mul k210 k754
def k924:=add (add (add (add k889 (mul k190 (add (add (add (mul k760 k80) (mul k80 k760)) (add (mul k754 k194) (mul k37 k894))) k904))) (add (mul k908 k194) (mul k211 k894))) (mul k221 (add (add (mul k762 k89) (mul k89 k762)) k904))) (mul k228 (sub (add (mul k760 k89) (mul k80 k762)) k904))
def k926:=mul k187 k842
def k938:=mul k192 k840
def k944:=mul (mul k842 (arg 5)) k27
def k946:=sub (num 0) (mul (arg 5) k840)
def k947:=mul (num 2) k946
def k955:=add k944 (add (add (mul k947 k193) (mul k900 k479)) (add (mul k487 k894) (mul k201 k938)))
def k959:=mul k210 k842
def k997:=mul (arg 0) (mul k159 k842)
def k998:=mul k155 k842
def k1008:=sub (mul k350 (sub (add k842 k852) k946)) (mul k357 (add k854 k946))
def k1014:=mul k364 (mul k365 k842)
def k1018:=add (add (add (add (add (add (add (mul (sub (num 0) (mul (num 2) k613)) k755) (mul k839 k843)) (mul (arg 0) (add (add (mul k846 k91) (mul k757 k431)) (add (mul k423 k764) (mul k425 k856))))) (mul (mul (add (add (mul k842 k338) (mul k754 k577)) (add (mul k416 k788) (mul k37 k873))) k29) k41)) k884) (add (add (mul k842 k232) (mul k754 k511)) (add (mul k416 k924) (mul k37 (add (add (add (add k926 (mul k190 (add (add (add (add (mul k852 k80) (mul k760 k427)) (add (mul k427 k760) (mul k80 k852))) (add (add (mul k842 k194) (mul k754 k479)) (add (mul k416 k894) (mul k37 k938)))) k955))) (add (add (mul k959 k194) (mul k908 k479)) (add (mul k495 k894) (mul k211 k938)))) (mul k221 (add (add (add (mul k854 k89) (mul k762 k429)) (add (mul k429 k762) (mul k89 k854))) k955))) (mul k228 (sub (add (add (mul k852 k89) (mul k760 k429)) (add (mul k427 k762) (mul k80 k854))) k955))))))) (mul (arg 1) (add k732 k601))) (add (mul k438 k826) (mul k771 (add (add k997 (add (add (mul k998 k360) (mul k811 k595)) (add (mul k588 k820) (mul k346 k1008)))) k1014)))
def k1024:=mul k796 k883
def k1033:=add (add (add (add (add (add (mul k839 k755) (mul (arg 0) k766)) (mul k791 k41)) k1024) (add (mul k754 k232) (mul k37 k924))) (mul (arg 1) k805)) (mul k771 k826)
def k1034:=mul k29 (arg 2)
def k1035:=mul k1034 k33
def k1036:=mul k1035 k1035
def k1038:=sub k28 (mul k18 k1036)
def k1039:=mul k26 k1038
def k1040:=add k1039 k42
def k1046:=mul (mul k29 (mul (arg 2) (arg 2))) k60
def k1048:=sub k54 (add (mul k56 k1036) k1046)
def k1049:=mul (num 32) k1048
def k1051:=sub k76 (mul k78 k1036)
def k1054:=add (mul k86 k1036) k88
def k1056:=add (mul k74 k1051) (mul k83 k1054)
def k1062:=sub k127 (add (mul k129 k1036) (mul (num 2) k1046))
def k1070:=add (mul k142 k1038) (mul (num 2) k1048)
def k1072:=sub (add (mul k1049 k1056) (mul (num 32) (add (add (mul k124 k1051) k1062) (mul k136 k1054)))) (mul (num 16) k1070)
def k1077:=mul k1034 (arg 4)
def k1078:=mul k1077 (arg 1)
def k1079:=mul k159 k1038
def k1084:=inv (mul (num 4) k1039)
def k1085:=mul (add (add (mul (num 3) k1072) (mul k41 (mul (num 12) k1039))) (mul k1078 (mul (num 2) k1079))) k1084
def k1087:=add k48 (mul k29 k1085)
def k1092:=mul k192 k1036
def k1093:=add (arg 5) k1092
def k1099:=sub k27 (mul (arg 5) k1036)
def k1100:=mul (num 2) k1099
def k1102:=add (mul (mul k1038 (arg 5)) k27) (mul k1100 k1092)
def k1103:=add (add (mul k1051 k1051) (mul k1038 k1093)) k1102
def k1106:=mul k210 k1038
def k1110:=add (mul k1054 k1054) k1102
def k1114:=sub (mul k1051 k1054) k1102
def k1116:=add (add (add (add (mul k187 k1038) (mul k190 k1103)) (mul k1106 k1093)) (mul k221 k1110)) (mul k228 k1114)
def k1127:=add k52 (add (mul k258 k1036) k1046)
def k1135:=mul (num 2) (sub k53 (mul k52 k1036))
def k1137:=add (mul (add (mul k1048 (arg 5)) k52) k27) (mul k1135 k1092)
def k1144:=add (mul k279 k1038) (mul k282 k1048)
def k1152:=add (add (mul k301 k1036) k1046) k304
def k1169:=add (arg 5) (mul k329 k1036)
def k1173:=sub k1169 (mul (arg 5) k1038)
def k1175:=add (add (add k321 (mul k216 k1038)) (mul k328 k1169)) (mul k334 k1173)
def k1178:=add (mul k171 k1039) (mul (num 2) (mul k1038 k1175))
def k1182:=mul k155 k1038
def k1188:=sub (mul k350 (sub (add k1038 k1051) k1099)) (mul k357 (add k1054 k1099))
def k1189:=mul k1182 k1188
def k1192:=mul k365 k1038
def k1194:=add (add (mul k344 k1079) (mul (num 3) k1189)) (mul k364 k1192)
def k1196:=add (add (add (mul k175 k1072) (mul (num 4) (sub (add (mul k1048 k1116) (add (add (add (add (add (mul k248 k1038) (mul (num 12) k1048)) (add (mul k252 k1103) (mul (num 48) (add (add (add (mul k1062 k1051) k1062) (add (mul k1048 k1093) k1127)) k1137)))) (add (mul k1144 k1093) (mul k282 k1127))) (add (mul k294 k1110) (mul k298 (add (mul k1152 k1054) k1137)))) (mul k312 k1114))) (mul (num 30) k1070)))) (mul k41 k1178)) (mul k1078 k1194)
def k1197:=mul k1196 k1084
def k1199:=add k174 (mul k29 k1197)
def k1201:=sub (add k4 (mul (num 3) k1040)) (add (mul k1087 (arg 0)) k1199)
def k1203:=mul (mul (num 3) k1039) k29
def k1207:=mul (mul k384 (arg 2)) (arg 4)
def k1208:=add k1079 k389
def k1210:=mul k1207 (arg 1)
def k1221:=mul (add (mul k376 k1178) (add (mul k1077 k1194) (mul k1078 (mul k393 k1192)))) k1084
def k1222:=mul k29 k1221
def k1224:=sub (add (add k378 (mul k1203 k376)) (mul (add (mul k1207 k1208) (mul k1210 k394)) k397)) (mul k1222 (arg 0))
def k1225:=mul k29 k33
def k1228:=add (mul k1225 k1035) (mul k1035 k1225)
def k1230:=sub (num 0) (mul k18 k1228)
def k1231:=mul k26 k1230
def k1237:=mul (num 32) k1230
def k1239:=mul (num 32) k1038
def k1241:=sub (num 0) (mul k78 k1228)
def k1243:=mul k86 k1228
def k1245:=add (mul k74 k1241) (mul k83 k1243)
def k1250:=mul k436 (arg 1)
def k1252:=mul k159 k1230
def k1260:=mul (mul k29 (add (arg 2) (arg 2))) k60
def k1262:=sub (num 0) (add (mul k56 k1228) k1260)
def k1271:=sub (num 0) (add (mul k129 k1228) (mul (num 2) k1260))
def k1279:=add (mul k142 k1230) (mul (num 2) k1262)
def k1289:=mul k192 k1228
def k1296:=sub (num 0) (mul (arg 5) k1228)
def k1297:=mul (num 2) k1296
def k1301:=add (mul (mul k1230 (arg 5)) k27) (add (mul k1297 k1092) (mul k1100 k1289))
def k1302:=add (add (add (mul k1241 k1051) (mul k1051 k1241)) (add (mul k1230 k1093) (mul k1038 k1289))) k1301
def k1305:=mul k210 k1230
def k1313:=add (add (mul k1243 k1054) (mul k1054 k1243)) k1301
def k1319:=sub (add (mul k1241 k1054) (mul k1051 k1243)) k1301
def k1321:=add (add (add (add (mul k187 k1230) (mul k190 k1302)) (add (mul k1305 k1093) (mul k1106 k1289))) (mul k221 k1313)) (mul k228 k1319)
def k1336:=add (mul k258 k1228) k1260
def k1347:=add (mul (mul k1262 (arg 5)) k27) (add (mul (mul (num 2) (sub (num 0) (mul k52 k1228))) k1092) (mul k1135 k1289))
def k1381:=mul k329 k1228
def k1385:=sub k1381 (mul (arg 5) k1230)
def k1387:=add (add (mul k216 k1230) (mul k328 k1381)) (mul k334 k1385)
def k1397:=mul k155 k1230
def k1404:=sub (mul k350 (sub (add k1230 k1241) k1296)) (mul k357 (add k1243 k1296))
def k1406:=add (mul k1397 k1188) (mul k1182 k1404)
def k1409:=mul k365 k1230
def k1410:=mul k364 k1409
def k1421:=add (mul (add (add (add (mul k175 (sub (add (add (mul (mul (num 32) k1262) k1056) (mul k1049 k1245)) (mul (num 32) (add (add (mul k124 k1241) k1271) (mul k136 k1243)))) (mul (num 16) k1279))) (mul (num 4) (sub (add (add (mul k1262 k1116) (mul k1048 k1321)) (add (add (add (add (add (mul k248 k1230) (mul (num 12) k1262)) (add (mul k252 k1302) (mul (num 48) (add (add (add (add (mul k1271 k1051) (mul k1062 k1241)) k1271) (add (add (mul k1262 k1093) (mul k1048 k1289)) k1336)) k1347)))) (add (add (mul (add (mul k279 k1230) (mul k282 k1262)) k1093) (mul k1144 k1289)) (mul k282 k1336))) (add (mul k294 k1313) (mul k298 (add (add (mul (add (mul k301 k1228) k1260) k1054) (mul k1152 k1243)) k1347)))) (mul k312 k1319))) (mul (num 30) k1279)))) (mul k41 (add (mul k171 k1231) (mul (num 2) (add (mul k1230 k1175) (mul k1038 k1387)))))) (add (mul (mul k410 (arg 1)) k1194) (mul k1078 (add (add (mul k344 k1252) (mul (num 3) k1406)) k1410)))) k1084) (mul k1196 (mul (sub (num 0) (mul k1084 k1084)) (mul (num 4) k1231)))
def k1422:=mul k29 k1421
def k1424:=sub (add (add (add (mul k175 k1231) (mul (mul (mul (num 3) k1231) k29) k41)) (mul (add (mul k1237 k1056) (mul k1239 k1245)) k397)) (mul (add (mul k1250 k1208) (mul k1210 k1252)) k397)) (mul k1422 (arg 0))
def k1436:=sub (add (add (add (add k616 (mul k175 k1040)) (mul k1203 k41)) (mul (mul k1239 k1056) k397)) (mul (mul k1210 k1208) k397)) (mul k1199 (arg 0))
def k1437:=sub k1070 k629
def k1442:=mul (arg 2) (arg 4)
def k1447:=mul (add (mul (arg 1) (sub (mul (num 6) k1437) (mul k16 k1085))) (mul (mul k1442 (add k1079 k637)) k397)) k642
def k1470:=add k676 (mul k679 (add (arg 5) (mul k19 k1036)))
def k1474:=sub (add (add (mul k644 k1437) (mul (sub (add (mul k1048 k1175) (add (add (add k647 (add (mul k290 k1038) (mul (num 48) k1048))) (add (mul k655 k1169) (mul k657 (add k52 (add (mul k659 k1036) k1046))))) (mul k666 k1173))) k671) k673)) (mul k1470 k41)) (mul k16 k1197)
def k1480:=add k694 k1192
def k1485:=mul (add (add k1474 (mul (arg 1) (sub (mul k1470 k376) (mul k16 k1221)))) (mul (mul k1442 (mul k693 k1480)) k397)) k642
def k1512:=add (mul (arg 0) k1079) k1189
def k1514:=add k1512 (mul k636 k1480)
def k1517:=add (mul (arg 0) k1252) k1406
def k1524:=mul (add (mul (arg 1) (sub (add (add (mul k644 k1279) (mul (add (add (mul k1262 k1175) (mul k1048 k1387)) (add (add (add (mul k290 k1230) (mul (num 48) k1262)) (add (mul k655 k1381) (mul k657 (add (mul k659 k1228) k1260)))) (mul k666 k1385))) k673)) (mul (mul k679 (mul k19 k1228)) k41)) (mul k16 k1421))) (mul (add (mul (arg 4) k1514) (mul k1442 (add k1517 (mul k636 k1409)))) k397)) k642
def k1529:=mul (add (mul (arg 1) k1474) (mul (mul k1442 k1514) k397)) k642
def k1535:=add (mul k757 k1056) (mul k1239 k764)
def k1537:=mul (arg 1) (arg 4)
def k1540:=mul k436 (arg 2)
def k1541:=mul k1540 (arg 1)
def k1543:=add (add (add (mul (sub k748 (mul (num 2) k1087)) k755) k1535) (mul k1537 k1208)) (mul k1541 k772)
def k1550:=mul (add (mul k754 k1175) (mul k1038 k788)) k29
def k1555:=add k1512 (mul k364 k1480)
def k1565:=add (add k810 (add (mul k811 k1188) (mul k1182 k820))) k825
def k1569:=add (add (add (add (mul (sub k776 (mul (num 2) k1222)) k755) (mul k1550 k376)) k802) (add (mul (arg 4) k1555) (mul k1537 (mul k393 k1480)))) (add (mul k1540 k1565) (mul k1541 k828))
def k1574:=sub k837 (mul (num 2) k1199)
def k1610:=add k899 (add (mul k900 k1092) (mul k1100 k894))
def k1629:=add (add (add (add k889 (mul k190 (add (add (add (mul k760 k1051) (mul k1051 k760)) (add (mul k754 k1093) (mul k1038 k894))) k1610))) (add (mul k908 k1093) (mul k1106 k894))) (mul k221 (add (add (mul k762 k1054) (mul k1054 k762)) k1610))) (mul k228 (sub (add (mul k760 k1054) (mul k1051 k762)) k1610))
def k1653:=add k944 (add (add (mul k947 k1092) (mul k900 k1289)) (add (mul k1297 k894) (mul k1100 k938)))
def k1704:=add (add (add (add (add (add (add (mul (sub (num 0) (mul (num 2) k1422)) k755) (mul k1574 k843)) (mul (arg 0) (add (add (mul k846 k1056) (mul k757 k1245)) (add (mul k1237 k764) (mul k1239 k856))))) (mul (mul (add (add (mul k842 k1175) (mul k754 k1387)) (add (mul k1230 k788) (mul k1038 k873))) k29) k41)) k884) (add (add (mul k842 k1116) (mul k754 k1321)) (add (mul k1230 k1629) (mul k1038 (add (add (add (add k926 (mul k190 (add (add (add (add (mul k852 k1051) (mul k760 k1241)) (add (mul k1241 k760) (mul k1051 k852))) (add (add (mul k842 k1093) (mul k754 k1289)) (add (mul k1230 k894) (mul k1038 k938)))) k1653))) (add (add (mul k959 k1093) (mul k908 k1289)) (add (mul k1305 k894) (mul k1106 k938)))) (mul k221 (add (add (add (mul k854 k1054) (mul k762 k1243)) (add (mul k1243 k762) (mul k1054 k854))) k1653))) (mul k228 (sub (add (add (mul k852 k1054) (mul k760 k1243)) (add (mul k1241 k762) (mul k1051 k854))) k1653))))))) (mul k1537 (add k1517 k1410))) (add (mul k1250 k1565) (mul k1541 (add (add k997 (add (add (mul k998 k1188) (mul k811 k1404)) (add (mul k1397 k820) (mul k1182 k1008)))) k1014)))
def k1718:=add (add (add (add (add (add (mul k1574 k755) (mul (arg 0) k1535)) (mul k1550 k41)) k1024) (add (mul k754 k1116) (mul k1038 k1629))) (mul k1537 k1555)) (mul k1541 k1565)
def k1722:=add (add k3 k1039) (mul (mul k16 k29) k41)
def k1726:=add (num 1) (mul (sub k1199 k1722) (inv k1722))
def C:ℕ → Rule
  | 0 => k375
  | 1 => k409
  | 2 => k615
  | 3 => k628
  | 4 => k643
  | 5 => k700
  | 6 => k739
  | 7 => k744
  | 8 => k774
  | 9 => k831
  | 10 => k1018
  | 11 => k1033
  | _ => num 0
def M:ℕ → Rule
  | 0 => k1201
  | 1 => k1224
  | 2 => k1424
  | 3 => k1436
  | 4 => k1447
  | 5 => k1485
  | 6 => k1524
  | 7 => k1529
  | 8 => k1543
  | 9 => k1569
  | 10 => k1704
  | 11 => k1718
  | _ => num 0
def tree (t:Bool) (i j:ℕ):=(if t then C else M) (4*i+j)
def raw (t:Bool) (u:Jets) (i j:ℕ):=run u (tree t i j)
end CoreMap
open Rule
namespace CoreMap
variable {n:ℕ}
def mainValue (t:Bool) (u:Jets) (i:Fin n):Jt:=
  raw t u i.val 3
def partialValue (t:Bool) (u:Jets) (i:Fin n) (j:ℕ):Jt:=
  if j<3 then raw t u i.val j else run u (diff j (Chart.reduced t i)).compact
end CoreMap
namespace Square
variable {n:ℕ} (T:Square n) (t:Bool) (b:Jets) (y:Fin n → Jt)
def express:Bool:=
  (decide (∀ i:Fin n,(CoreMap.mainValue t (T.wide b y) i).size<half)) &&
  T.yes (fun i=>CoreMap.mainValue t (fill b y) i)
        (fun i j=>CoreMap.partialValue t (T.wide b y) i j.val)
end Square
end AP
end
namespace AP
open Rule
namespace Plan
variable (J:Plan 3)
def location (P:Plane):=J.T.prediction (Chart.reduced true) (P.data 0) J.seed J.steps
def broad (P:Plane):=fun i=>((J.location P) i).enlarge (J.T.radius i)
def accept (P:Plane):=
    J.T.express true (P.data 0) (J.location P) && P.tests (J.broad P)
end Plan
end AP
end
section
namespace AP
namespace Plane
variable (P:Plane)
def forbidden:Bool:=
  ((P.h.mul (Jt.num 50)).sub (Jt.num 1)).pos ||
  ((((P.e.mul P.d).mul (Jt.num 500)).add ((Jt.num 2200).mul P.h)).sub (Jt.num 223)).pos ||
  ((((Jt.num 2).mul P.H).mul P.e).sub P.d).pos
end Plane
structure Bundle where
  main:Plan 3
  near:Bool
  low:Plan 2
  high:Plan 2
end AP
end
section
namespace AP
namespace Rect
def horizontal (B:Rect):Bool:=decide (B.s≤ B.r)
def select (B:Rect) (t:Bool):Rect:=
  if B.horizontal then ⟨B.tail,B.m+if t then B.r/2 else -(B.r/2),B.r/2,B.n,B.s⟩
  else ⟨B.tail,B.m,B.r,B.n+if t then B.s/2 else -(B.s/2),B.s/2⟩
def splits (B:Rect):Bool:=if B.horizontal then B.r%2==0 else B.s%2==0
end Rect
inductive Tree where
  | leaf (j:Option Bundle)
  | fork (l r:Tree)
namespace Tree
variable (C:Rect → Option Bundle → Bool)
def ok:Tree → Rect → Bool
  | leaf j,B => C B j
  | fork l r,B => B.splits && ok l (B.select false) && ok r (B.select true)
def core:Rect:=⟨false,103079215104,103079215104,274877906944,274877906944⟩
def edge:Rect:=⟨true,274877906944,274877906944,274877906944,274877906944⟩
end Tree
end AP
end
section
namespace AP
namespace Jt
def flat (x:Jt):Bool:=
  decide (∀ i:Fin length,ez i.val≠0 → x.unpack i.val=0)
end Jt
namespace Lite
open Finset
def zMask:ℕ:=((1<<<4736)+(1<<<8960)+(1<<<13184)+(1<<<17408)+(1<<<21632)+(1<<<8576)+(1<<<12800)+(1<<<17024)+(1<<<21248)+(1<<<12416)+(1<<<16640)+(1<<<20864)+(1<<<16256)+(1<<<20480)+(1<<<20096)+(1<<<9472)+(1<<<13696)+(1<<<17920)+(1<<<22144)+(1<<<13312)+(1<<<17536)+(1<<<21760)+(1<<<17152)+(1<<<21376)+(1<<<20992)+(1<<<14208)+(1<<<18432)+(1<<<22656)+(1<<<18048)+(1<<<22272)+(1<<<21888)+(1<<<18944)+(1<<<23168)+(1<<<22784)+(1<<<23680))*(base-1)
def xyMask:ℕ:=(1<<<47488)-1-zMask
def biasTail:ℕ:=zMask/(base-1)*half
def coreWord (w:ℕ):=Nat.add (Nat.land w xyMask) biasTail
def localMag (w:ℕ):=weight (coreWord w)
def quiet (w:ℕ):Bool:=Nat.beq (Nat.land w zMask) biasTail
def remainder (x:Jt):=x.error+(weight x.word-localMag x.word)
def projection (x:Jt):Jt:=⟨coreWord x.word,x.size,0⟩
end Lite
namespace Plan
variable (J:Plan 3)
def locked (P:Plane):Bool:=decide (∀ i:Fin 3,Lite.quiet (J.location P i).word=true)
end Plan
end AP
end
section
namespace AP
open Finset
def floorXY (i:ℕ):ℕ:=30*ex i+33*ey i
namespace Jt
def tilt (x:Jt):ℕ → ℕ
  | 0 => 0
  | i+1 => if live i && ez i != 0 then (x.unpack i).natAbs+tilt x i else tilt x i
def rest (x:Jt):=x.error+x.tilt length
end Jt
end AP
end
section
namespace AP.Jt
def quickLimit (x:Jt) (b:Bool):Jt:=
  if half≤ x.size then bad else
  if b then (Lite.projection x).add (fixed (Lite.remainder x))
  else (Lite.projection x).sub (fixed (Lite.remainder x))
end AP.Jt
end
section
namespace AP
open Finset
inductive Coord where
  | x | y | z
namespace Coord
variable (c:Coord)
def rank:Coord → ℕ → ℕ
  | x => ex
  | y => ey
  | z => ez
def σ (b:Bool):ℤ:=if b then 1 else -1
end Coord
end AP
namespace AP.Shift
open Jt Finset
def tileMask:ℕ → ℕ
  | 0 => Lite.xyMask
  | 1 => ((1<<<4736)+(1<<<8960)+(1<<<13184)+(1<<<17408)+(1<<<21632)+(1<<<8576)+(1<<<12800)+(1<<<17024)+(1<<<21248)+(1<<<12416)+(1<<<16640)+(1<<<20864)+(1<<<16256)+(1<<<20480)+(1<<<20096))*(base-1)
  | 2 => ((1<<<9472)+(1<<<13696)+(1<<<17920)+(1<<<22144)+(1<<<13312)+(1<<<17536)+(1<<<21760)+(1<<<17152)+(1<<<21376)+(1<<<20992))*(base-1)
  | 3 => ((1<<<14208)+(1<<<18432)+(1<<<22656)+(1<<<18048)+(1<<<22272)+(1<<<21888))*(base-1)
  | 4 => ((1<<<18944)+(1<<<23168)+(1<<<22784))*(base-1)
  | 5 => ((1<<<23680))*(base-1)
  | _ => 0
def takeWord (x k:ℕ):=(x &&& tileMask k)+(Fast.mid-(Fast.mid &&& tileMask k))
def move (x k:ℕ):=(((takeWord x k:ℤ)-Fast.mid)/(1<<<(4736*k):ℕ)+Fast.mid).toNat
def part (x:Jt) (k:ℕ):Jt:=⟨move x.word k,x.size,0⟩
def folded (b:Bool) (x:Jt):=
  if half≤ x.size then bad else
    let a:=Jt.line ((Coord.σ b)*Scl) Scl 37
    let t:=part x 5
    let t:=((part x 4).mul (num 2)).add (a.mul t)
    let t:=((part x 3).mul (num 4)).add (a.mul t)
    let t:=((part x 2).mul (num 8)).add (a.mul t)
    let t:=((part x 1).mul (num 16)).add (a.mul t)
    let t:=((part x 0).mul (num 32)).add (a.mul t)
    (t.mul (fixed 17179869184)).enlarge x.error
def endpoint (x:Jt):=
  if half≤ x.size then bad else
    (((((part x 0).sub (part x 1)).add (part x 2)).sub (part x 3)).add (part x 4)).sub (part x 5)
end AP.Shift
end
section
section
namespace AP.Route
open Rule
def F (i:Fin 3):Rule:=Chart.reduced false i
end AP.Route
end
end
section
namespace AP
namespace Jt
def divJ (x y:Jt):=x.mul y.inverse
def spin (b:Bool) (x:Jt):=if b then x else x.neg
end Jt
namespace Arc
def unit:Jt:=Jt.line (Scl/2:ℕ) (Scl/2:ℕ) 37
def step (P:Plane) (x:Jt):=
  (((Jt.rat 1 2).mul P.e).mul (P.localV x).sqrt).mul (P.localV x)
def dist (b near:Bool) (L:Jt):=
  if near then Jt.rat (if b then 45 else 50) 100
  else (Jt.rat 514 1000).sub (((Jt.rat 210 1000).spin b).mul L)
def circle (L M s:Jt):=
  (((Jt.num 1).sub (L.mul s)).sub ((M.mul s).mul s)).sqrt
def shift (L M s:Jt):=
  let q:=circle L M s
  (s.mul ((Jt.num 1).add q)).divJ (q.mul (((Jt.num 1).sub ((L.mul s).byNat 2)).add q))
end Arc
end AP
end
section
namespace AP
namespace Arc
variable (b near:Bool)
def pulse (P:Plane) (v:Fin 3 → Jt):=
  (((dist b near (P.alpha (v 2))).spin b).mul unit)
def spread (P:Plane) (v:Fin 3 → Jt):=
  shift (P.alpha (v 2)) (P.beta (v 2)) (pulse b near P v)
def w (P:Plane) (v:Fin 3 → Jt):=
  (P.d.mul (v 2)).add ((step P (v 2)).mul (spread b near P v))
end Arc
end AP
end
section
namespace AP
open Rule Arc
structure Travel where
  side:Bool
  near:Bool
  plane:Plane
  v:Fin 3 → Jt
  J:Plan 2
namespace Travel
variable (L:Travel)
def w:=Arc.w L.side L.near L.plane L.v
def data:=L.plane.data L.w
def r:=L.J.T.radius
def approx:=L.J.T.prediction (Chart.reduced false) L.data L.J.seed L.J.steps
def offset (i:Fin 2):=(L.v i.castSucc).sub (Shift.endpoint (L.approx i))
def tag:Bool:=decide (∀ i:Fin 2,(L.offset i).size<half∧(L.offset i).magnitude<L.r i)
def value:Bool:=L.tag && L.J.T.express false L.data L.approx
def extra:=L.J.T.wide L.data L.approx
end Travel
end AP
end
section
namespace AP
open Arc
namespace Bundle
variable (J:Bundle) (P:Plane)
def left:Travel:=⟨true,J.near,P,J.main.broad P,J.low⟩
def right:Travel:=⟨false,J.near,P,J.main.broad P,J.high⟩
end Bundle
end AP
end
section
namespace AP
open Rule
namespace Survey
def rate (l:Jets) (i:Fin 3) (j:ℕ):Jt:=CoreMap.partialValue false l i j
def det (l:Jets):=((rate l 0 0).mul (rate l 1 1)).sub ((rate l 1 0).mul (rate l 0 1))
def cw (l:Jets):=(((rate l 0 1).mul (rate l 1 2)).sub
    ((rate l 0 2).mul (rate l 1 1))).divJ (det l)
def vw (l:Jets):=(((rate l 0 2).mul (rate l 1 0)).sub
    ((rate l 0 0).mul (rate l 1 2))).divJ (det l)
def slope (l:Jets):=(((rate l 2 2).add ((rate l 2 0).mul (cw l))).add
    ((rate l 2 1).mul (vw l))).neg
def slack (l:Jets):=((l 1).sub ((l 2).mul (vw l))).divJ (l 1).sq
def metric (l:Jets):=run l CoreMap.k1722
def internal (l:Jets):=run l CoreMap.k1038
def ratio (l:Jets):=run l CoreMap.k1726
def regularity (l:Jets):Bool:=
  decide ((det l).inverse.size<half ∧ ∀ i:Fin 3,(CoreMap.mainValue false l i).size<half)
def safe (l:Jets):Bool:=
  regularity l && (l 0).pos && (l 1).pos && (internal l).pos && (metric l).pos &&
    (slope l).pos && decide ((cw l).size<half∧(slack l).size<half)
end Survey
end AP
end
section
namespace AP
open Rule
namespace Survey
def checked (l:Jets):=safe l && ((metric l).quickLimit false).pos && ((slope l).quickLimit false).pos
end Survey
end AP
end
section
namespace AP
open Rule Arc
namespace Travel
def certify (L:Travel):=L.value && Survey.checked L.extra
end Travel
namespace Survey
variable (x y:Jets)
def minC:=min (x 0).low (y 0).low
def maxV:=max (x 1).high (y 1).high
def maxC:=max (cw x).magnitude (cw y).magnitude
def maxD:=max (slack x).magnitude (slack y).magnitude
end Survey
end AP
end
section
namespace AP
open Rule Arc
namespace Gate
def norm (b:Bool) (L M d:Jt):=(shift L M (d.spin b)).spin b
def top (b near:Bool) (L M:Jt):=norm b L M (dist b near L)
def other (b near:Bool) (L:Jt):=
  if near then Jt.rat 42 100 else (Jt.num 1).sub (dist b near L)
def away (b near:Bool) (L M:Jt):=norm (!b) L M (other b near L)
namespace Bill
def score (x:Jets) (b:Bool):=(Survey.slope x).quickLimit b
def cost (x:Jets) (b:Bool):=(Survey.metric x).quickLimit b
def check (b near:Bool) (L M:Jt) (x y:Jets):=
  (((score x false).mul ((top b near L M).mul (cost y false)).sq).sub
    ((score y true).mul ((away b near L M).mul (cost x true)).sq)).pos
end Bill
def allowed (V L:Jt):Bool:=
  ((Jt.num 200).sub ((Jt.num 658).mul (V.add L))).pos &&
  (((Jt.num 742).mul (V.add L)).sub (Jt.num 200)).pos
def clear (near:Bool) (V L M:Jt) (x y:Jets):Bool:=
  (!near || allowed V L) && Bill.check true near L M x y &&
    Bill.check false near L M y x
end Gate
end AP
end
section
namespace AP
open Rule Arc Survey
namespace Scene
def span (P:Plane) (v:Fin 3 → Jt):=P.u.mul (P.localV (v 2))
def sum (n:Bool) (L M:Jt):=
  (Gate.top true n L M).add (Gate.top false n L M)
def zsum (n:Bool) (P:Plane) (v:Fin 3 → Jt):=sum n (P.alpha (v 2)) (P.beta (v 2))
def q (P:Plane) (v:Fin 3 → Jt):=
  ((Jt.num 1).add ((P.alpha (v 2)).mul (Jt.rat 7 10))).sqrt
def testC (n:Bool) (P:Plane) (v:Fin 3 → Jt) (x y:Jets):=
  (((Jt.num 1).sub P.h).mul (Jt.fixed (minC x y))).sub
    (((((Jt.num 256).mul (Jt.rat 1 50).sqrt).mul (Jt.fixed (maxC x y))).mul
      (Arc.step P (v 2))).mul (zsum n P v))
def testV (n:Bool) (P:Plane) (v:Fin 3 → Jt) (x y:Jets):=
  ((Jt.num 1).sub ((Jt.num 2).mul P.h)).sub
    ((((((Jt.num 6).mul (span P v)).mul (zsum n P v)).mul (Jt.fixed (maxD x y))).mul
        (Jt.fixed (maxV x y))).mul (q P v))
def stable (n:Bool) (P:Plane) (v:Fin 3 → Jt) (x y:Jets):=
  Gate.clear n (span P v) (P.alpha (v 2)) (P.beta (v 2)) x y &&
  (testC n P v x y).pos && (testV n P v x y).pos
end Scene
end AP
end
section
namespace AP
open Arc
namespace Bundle
variable (J:Bundle) (P:Plane)
def money:=
  (J.left P).certify && (J.right P).certify &&
  Scene.stable J.near P (J.main.broad P) (J.left P).extra (J.right P).extra
def check:=
  J.main.accept P && J.main.locked P && J.money P
end Bundle
namespace Rect
variable (B:Rect)
def ready (J:Option Bundle):Bool:=match J with
  | none => B.plane.forbidden
  | some L => L.check B.plane
end Rect
end AP
end
end
section
namespace AP.M5
open MT Arc
namespace Choice
def fixed (a b c:ℤ):Choice:=
  ⟨⟨Jt.fixed a⟩,⟨Jt.fixed b⟩,⟨Jt.fixed c⟩⟩
def select (b m:Bool) (i:ℕ):=
  if i=2 then
    fixed (if m then 1099511627776 else 10995116277760) 0 274877906944
  else
    fixed 164926744166 (if i=3 then -1099511627776 else
      if b then -2199023255552 else -824633720832) 533263139471
end Choice
def ticket (b:Bool) (k:ℕ):Test:=
  let m:=decide (100≤ k)
  ⟨Choice.select b m (k/10%10),Choice.select b m (k%10),⟨m⟩⟩
structure Slice where
  c:Jt
  v:Jt
  w:Jt
  lam:Jt
namespace Slice
def fold (a:Slice) (b:Bool):Slice:=
  ⟨Shift.folded b a.c,Shift.folded b a.v,Shift.folded b a.w,
    Shift.folded b a.lam⟩
def start (L:Travel):Slice:=
  ⟨L.extra 0,L.extra 1,L.extra 2,Survey.ratio L.extra⟩
def port (a:Slice) (L:Travel):Port:=
  ⟨⟨L.plane.e⟩,⟨L.plane.d⟩,⟨a.v⟩,⟨a.w⟩⟩
def price (L:Travel) (n:ℕ):Jt:=
  let b:=L.side
  let a:=L.plane.alpha (L.v 2)
  let m:=L.plane.beta (L.v 2)
  let s:=((dist b L.near a).spin b).mul (Jt.fixed n)
  let q:=circle a m s
  let z:=(shift a m s).spin b
  (((Survey.slope L.extra).quickLimit true).mul (z.mul (q.sq.mul q))).byNat 4
def test (a:Slice) (L:Travel) (k n:ℕ):=
  (ticket L.side k).accept (a.port L) ⟨a.c⟩ ⟨a.lam⟩ ⟨price L n⟩ L.side
end Slice
inductive Panel where
  | see (id:ℕ)
  | fork (l r:Panel)
namespace Panel
def run (L:Travel):Panel → Slice → ℕ → ℕ → Bool
  | see k,a,_,hi => a.test L k hi
  | fork l r,a,lo,hi =>
    let mid:=(lo+hi)/2
    decide (2*mid=lo+hi) && run L l (a.fold false) lo mid &&
      run L r (a.fold true) mid hi
def ready (L:Travel) (a:Panel):=run L a (Slice.start L) 0 Scl
def filled (a b:Panel) (G:Tree) (B:Rect):Bool:=
  match G with
  | .leaf (some J) => ready (J.left B.plane) a && ready (J.right B.plane) b
  | _ => false
end Panel
end AP.M5
end
end
section
namespace AP.Replay
open M5
/- Each word contains the two dyadic coordinates and radii, the nominal
   amplitudes,point-inverse entries and radii for dimensions 3,2,2,
   the chart flag,two schedules and iteration count. All are trial values.
   The kernel verifies both the root and Gram inequalities. -/
def bits (v p b:ℕ):=(v >>> p) % (1 <<< b)
def signed (v p b:ℕ):ℤ:=
  ((bits v p b:ℤ)-((1 <<< (b-1):ℕ):ℤ))*262144
def box (v:ℕ):Rect:=
  ⟨decide (bits v 0 1=1),(bits v 1 12*134217728:ℕ),(bits v 13 9*134217728:ℕ),(bits v 22 10*536870912:ℕ),(bits v 32 8*536870912:ℕ)⟩
def model (v:ℕ):Bundle:=
  ⟨⟨⟨![![signed v 109 18,signed v 127 9,signed v 136 8],![signed v 144 14,signed v 158 16,signed v 174 13],![signed v 187 14,signed v 201 16,signed v 217 15]],![bits v 232 26,bits v 258 32,bits v 290 33]⟩,![signed v 40 21,signed v 61 24,signed v 85 24],bits v 659 3⟩,
   decide (bits v 323 1=1),
   ⟨⟨![![signed v 369 18,signed v 387 9],![signed v 396 14,signed v 410 16]],![bits v 426 28,bits v 454 34]⟩,![signed v 324 21,signed v 345 24],bits v 659 3⟩,
   ⟨⟨![![signed v 533 18,signed v 551 9],![signed v 560 14,signed v 574 16]],![bits v 590 28,bits v 618 34]⟩,![signed v 488 21,signed v 509 24],bits v 659 3⟩⟩
def arm:ℕ → Panel
  | 0 => (Panel.see 12)
  | 1 => (Panel.fork (Panel.see 12) (Panel.see 12))
  | 2 => (Panel.see 11)
  | 3 => (Panel.see 111)
  | 4 => (Panel.see 112)
  | 5 => (Panel.fork (Panel.see 111) (Panel.see 111))
  | 6 => (Panel.fork (Panel.see 111) (Panel.see 112))
  | 7 => (Panel.fork (Panel.see 111) (Panel.fork (Panel.see 111) (Panel.see 111)))
  | _ => (Panel.fork (Panel.see 111) (Panel.see 113))

def paid (v:ℕ):Bool:=
  let B:=box v
  let J:=some (model v)
  B.ready J && Panel.filled (arm (bits v 652 3)) (arm (bits v 655 4)) (.leaf J) B
lemma thirds {v:ℕ}
    (h:(box v).ready (some (model v)))
    (l:Panel.ready ((model v).left (box v).plane) (arm (bits v 652 3)))
    (r:Panel.ready ((model v).right (box v).plane) (arm (bits v 655 4))):paid v:=by
  simp only [paid,Bool.and_eq_true,Panel.filled]
  exact ⟨h,l,r⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c333:PLift (paid 0x2bd02b1afc6854521e13688b3f339ee476adb9f77ec602c84ec7057bdec937f0a4e341eb716b31c977b9b00219ea580152bb6809a2c64094e2567ecb6a132ec993ac3e1ed11858aa76b08c977d148020200a01):=⟨by apply thirds <;> decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c336:PLift (paid 0x2bb02dea9d7057b37d143d8c843a1f5b970ce8f7e60902f8191885b9a28945c0b883a9f32b714aad7e30a0028923f0019b90e80b094044fae1b2869355d3f68aa6a1429f49f89ea55710f6f7e46a8060200a01):=⟨by apply thirds <;> decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c376:PLift (paid 0x2bb031044f585b0f6414f40de73f1fc7976c2e584cbd032d7c3c85f83c9151b4cde401fa437770d984a1400313187001f804b00ca97048fae0d68f0345149f4be197461fb858e22c5771d9d84b4780a0200a01):=⟨by apply thirds <;> decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c220:PLift (paid 0x22d2011cbb91a20222971c5c844f20c0f9c33179e9592059e0d91b23e859772dc455120d959ebd279ed4e08cf181e04a5d3070bab1e850f2ba8ce1da85951a1b726e42a0cd1a062779d7c8b9eb5420c80c06c0):=⟨by apply thirds <;> decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c232:PLift (paid 0x23610faf817142a83a178019134c2122798145f9c65b116b16e29518bb897bed8b54e2134b99ed679c98002da2220816c501904c623e4f88c990c92290560357436c42212b5a0d2479904e59c7ed10dc0c0840):=⟨by apply thirds <;> decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c319:PLift (paid 0x23b00622bb180c9f0711bec89c239de5961cf5d6f92500668d9700d4b1611c94773231da0761f6fd6f4c58003ff530002e41200154e23d98e59e71e3b711a80769c1301dc7f7f2c5761e4956f6cc4010200201):=⟨by apply thirds <;> decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c320:PLift (paid 0x23b00627e9b00c8eb41247092f289e2dd64b20b72dcc0066ef4a00d3dc692558801281deb564e66d7296980044322000309ba00162bc4014e57275b3a9522b87daba349e11381630b64cdf172b6f4030200201):=⟨by apply thirds <;> decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c346:PLift (paid 0x243001e5784003b6eb13f24b78369f1e76f8e797f4c8001f9a7f003ea0f94114a29371ee437004af7f0678001afe600011c3a8007f6648b0e4b284cb8313c5c9b8a5401f051897e576fccef7f26140b0100101):=⟨by apply thirds <;> decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c326:PLift (paid 0x1bb00ed343201ccaf712c709c92d1e739679e41762ae00f7e1b381e63d192d9c8962c9e33d67e14775e4d800b17b6800b1e1c802a8264270e53a79a39c92a68855b4381e58183996567c1d1760504050200201):=⟨by apply thirds <;> decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c327:PLift (paid 0x1bb00dd8fb701a9430933f0a6c311eb6f6a922b797b800e78a0781c12d313560933311e79f6ae5f779362800afaa5000a81320028e0044ace4f47db390d31948d9ae3b9e9c985cd456abe877955e4070200201):=⟨by apply thirds <;> decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c304:PLift (paid 0x22b042405a486cd1801637115f47208e781c8ff8c1e70440ac6d870eeae165dd0c248a085b82a0b58c19a0053018e802a88a500cdd964942da669d3ae9958bcf198348a08ad94fbc78237e78c1b610f4060ae0):=⟨by apply thirds <;> decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c306:PLift (paid 0x22b012004d9820f321157c8f4242a01d77b7a8388f88012ce787822e42f15a84e4f44200397c4d3f88dae00105d8800088af68031b424a82df0a95bb2b9510cd218f48201279137d37be7f388e7f08f2060ba0):=⟨by apply thirds <;> decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c334:PLift (paid 0x22b031ef37985e98ed94058c60389f4456eb1b97b1ab033659788620617941e4b93399f21d6f16bd7af37002b5440001bc5cf80b6df2415ae0a683db4853b6ca8ca4421f35b8824156ee64f7b05c8020200e01):=⟨by apply thirds <;> decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c337:PLift (paid 0x22b034508dd8607c6794c68dac3e1fb0d74a8d381721035f578c864645e14e6ccd23f1f9277536f1814e900337bc98020d56380cd46a459cdfea8bab36d4690bad99459fa3d8c755174f2ad815ee8060200e01):=⟨by apply thirds <;> decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c343:PLift (paid 0x22b00235cde804611213878ac7331eded6c927f7bf750024d8e00049c7593a1c97e339ea156cf3517baf98001e0e200013dce000922646a4e51080738d93608922aa3d9ec418754d36cc5bb7bd034090100101):=⟨by apply thirds <;> decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c357:PLift (paid 0x13b0175b8e9028d633143d4c02391f4c371cc4d81cbf01815f0d82b381794600aaf399f1497254858187a80173794800c4e6b002d1d84a28e46488237bd40c8a30a1421f3418b173372143781a6420c8100101):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c358:PLift (paid 0x13b0167f904026d97f146ccc603a9f69f734a878375b0172aa960291ca394920b0b3b9f34173dfc78332c8016ebe2000baada802e79c4b1ae42a8a6b7714394a839f431f5298c24057399498350920d8100101):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c362:PLift (paid 0x13b015c766902527a1149a4cc13b9f86f74c801851ed0166889302752a694c24b693d1f52f756b2784dd88016beda800b0092002d80e4c08e3ee8cc3729463cad99c441f7058d2d51751e0f84fa620e8100101):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c8:PLift (paid 0x18135ca973807e520d8d3260007a1f73581c0079544635d7472387f42f18da0a0007a1f73f82c9379545c47f5820f265a2d8997e98ee579267930003d50cc8200080799f7398200f9824553954514030180180):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c259:PLift (paid 0x1ab04b764d5072af7116cf54494820f398b88999700804e2665f0791b66170f93884aa0f5f8d166b9714f007ea184803f2c4201146a64ff6d752b06ae99605521a7946a0f579acc1b8c55379709c10e4060a20):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c273:PLift (paid 0x1ab01a76c9c02c0872964511d146a09e98439a5914ce01ba2e8d02ec983167d90eb48a092b857111914680021f72700125ac88047eba4e4cdbdaa3cb0d55b24f9a8248a099f96b5cd84daa99148208ea060ae0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c293:PLift (paid 0x1ab001e15560034c7915510ebc41200197a8aa3898b6001ef3a6003784b95814d91429fde97b69618960d000165e3800110e3000353a4c62e0ce95234614fa8ca492479ff2990cf0f7afee98973604ef030bd0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c322:PLift (paid 0x1ab00f7a4d001dd51f127dc9ce2b9e5a965939372feb01009a5681f2945128ec8b92b1e1f365d12f72bf8000b2174000b3e6f8029a823e88e4127793931259085fb8371e41181cf7765b43b72dcc4010200601):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c323:PLift (paid 0x1ab00ec5ee181c2d0592faca662f9e9db6880917642900f512e901d79a1930fc94b2f9e64b68cd577603c000b458a000ad817002a05040eee3da7b5b86d2d048d7b23a9e8538406b968a9237620b4030200601):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c329:PLift (paid 0x1ab00deda9001a43f8936fcb05331ede76b74cb7988300e73d9701b81781388c9e4339ea7f6bd2f3794a4000b449e000a4db380290764334e3947f437b533f895aac3d9ec6f863b476ba66b7966b4050200601):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c330:PLift (paid 0x1ab00d15ded8185c4493dccbac369f1c96e6e057cce600d95b600198f9d13fa4a85371ee8d6ee0197c91d000b392e0009c7898027524455ee342834b7093a6c9e5a6401f063886aaf6eaa057cad74070200601):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c344:PLift (paid 0x1ab00403629007833113d58b65361f1056e84b97da1b0042a21c807e5df13f20a31369ed9b6ef1bf7d6128003a2ff80029768000cc8446f6e434834b7e13a5c9aca73f9ef8988a2eb6ebe437d7e74090100301):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c347:PLift (paid 0x1ab003ebee20073f26143b0c18391f4d171817d80f05004119448079f8c145c4ade3a1f19b7204f780b1d8003c56000028d00800cd7048fae3d087a37414058a46a1421f36b8ac7d771c6cd80ce040b0100301):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c349:PLift (paid 0x1ab00c909de0171ec214424c5a399f57f7169a78013d00d0ef730184a2114644b2d3a9f27371f2857fd95000b74cd00096c2f0027f50476ee2e2877b66d4060a7ba1429f42d8a922571b1857ff3d4090200601):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c351:PLift (paid 0x1ab003b1ed5006b46194800cb63b9f79b7372f7828b0003d2872007099094a34b913c1f4cb7403458253e8003bd3e80026f72000c9304942e2e88a736554410ad59e439f6618c0d5d73beeb826cb40b0100501):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c352:PLift (paid 0x1ab0038fae6006568c14c04d5d3d1fa59755be7841e2003af74e006a54f14e80c353e9f7b176056f83ea40003afd4000252f5000b8444988e1fc8d335694788b629a451f9338d4e9575b4a78401940b0100701):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c359:PLift (paid 0x1ab003a29518069b5e1498ccd23c1f873747d6b843d1003c50de006f57014becb943d1f573751a81840168003b1a4000266df000c45a4ae4e35c8c236b145d0aeb9c441f7258ce11b74d02d841c040d0100301):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c366:PLift (paid 0x1ab003636818060ef194ee8d953e1fbe777750b8786600383357806622d951a0c513f9f91f782f4f874e58003a359000245cf800c0dc4cbae2da90d362d4accb9b98459fab38eeb2577d7238766f40f0100301):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c369:PLift (paid 0x1ab0039264f806643d14d8cd723d9fb11766ca385cf5003b27fd006b4c015008c483f1f8737717c5859b58003d5fe00026876800c7f24b26e26e8ef35cd4930b7d99459f9ef8e1f3f76c6ad85b2640d0100501):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c370:PLift (paid 0x1ab00379ddf80616379513ce1b3f9fd9f785109875900039a31a006671b95408cec411fb2d7918f78728f0003d1d60002508a800c0584b64e17a91bb4f14c54c0f95469fc918f581378b991873e340d0100701):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c307:PLift (paid 0x21b00f3f90701b930815700f3042a01717a655d86b6f00fccd8f81ce9c595958e6543a00157b1a7d869ea000ddd8e0007333180286ae480cde20937b1b54f98d0e8f47a00dd9053637ac31f86a9908f6060ba0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c387:PLift (paid 0x21b032b7bcf85cfa5f14950d7c3d1f9bd7287f17e27503403ce285ffc0a94af0cce3e1f82972f9437e0a90030e566001eb71100bd5d04212deec88a327942f4b839b451f9138ab5fb72c29d7e1808020201201):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c390:PLift (paid 0x21b03596eeb05f527815430ecd419ffd9787b89845c303714f40862d3c295644e12429fe7d7919358443e003aa8ee8024c49a00d63724632de16908b1914cd0cb192471ff458ef29b78cd17844f08060201201):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c292:PLift (paid 0x12b00ae18af011c7b2953ece6d409ff397a3d1f8a1ff00b0f33d812bf44156dcd36421fcd97b11d189f08800d12998006936300105d44da4e1d0952354d4f18c6393471fe3390b7337aad078a05104ed018be8):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c365:PLift (paid 0x12b0091186e00ed2d514d58d4c3d9fad976c007872c40093120180fb4a715008bf73e9f7d377761786eef8009c38480033ef2800f33e4d00e36e8fdb6b14998b5799451f9898e8141771fff8709e20f8080181):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c28:PLift (paid 0x180419fd86488a6bdf8f24dfff7a9f755857f2995379418e53b888d0d4c0f9edffe7a9f76386e431953974ac1549ca79b0fb81880372555c7088fff38f8de89ffe807a1f75d85f61d8632eb953884050180180):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c156:PLift (paid 0x19b0f852d0d06d1ad9935e9f7a4e9ff0f90221b9f0470fb4e25007345f4145e5f5551a010b94d03b9f53a07df1236846582ce8794b3e56ac98c2fb730ad1805f4c784620013910add9284259f2c120880c0540):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c227:PLift (paid 0x19b1c9e1d2f97bc53297a99bb653a0dcd9e09059c14e1caabece984a17917df1b8754a0ecf9fbfbf9c3e70727553303ad1a1788f731e4ddcbe1ed9c259d599da5c6c4720e49a338319ee6c19c29b20d80c06c0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c247:PLift (paid 0x19b104fdb2f933f82917a7988b4e2128597c6079a1f8109cfc8d13edee617d718404fa13619935fb9a45302a153680147d1b003fc3ea4d58ca58c3e279562216956c44212eba13a4f9880c59a32610e40c0840):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c248:PLift (paid 0x19b0dc340759032d8997c9d80850212df974c8797c8e0df3a3f090a38e697ec17cf512137b985bff97e3b021ec0ce01026514832190c4b04caf4be9a60963b55eb6c4621323a1744997d60997d6510ec0c0840):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c252:PLift (paid 0x19b0bdc7abc8de7c8397e7178c51a133996a89d956380bf787b98e2cf7097fdd764522139f9761359575001be5a7700d358508295de4488acb62b95a45d64f15446b4821361a180839705eb956c510f40c0840):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c253:PLift (paid 0x19b0ab65b0c0c770af17ff9716532139595dab392f100ac1f0318c991d5180cd6fe53a13cf9647a192faf017e28ff80c0efbb0240df845e4cba6b42228965d94a26b49a13a3a15f5b9611a392f5f10fc0c0840):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c258:PLift (paid 0x19b02870eee036b7491736d6284a211cd90dd5b98c6502977cad039242e177115a34ca1271926be198e87005390428028b3578096d544ee6d218b84ab8962314077244a121f9d9d3791a90b98d7110e4060960):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c262:PLift (paid 0x19b03e6475805dbaf516d413c74920e9d89f8c1935720400fa4d061a4811704d3324b20eab8b29e19365000659b2d8033759a80cbdde4cb4d6d6aabad095fa11847947a0ea999f36b8a9531935d910ec060a20):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c274:PLift (paid 0x19b016bc50302570381640119f46a09738343d78f3930179bef58276fcf167150d748a08c98453e78f336001ccacf0010fdf1803e14e4c5adb50a112ffd5a3cf638348a092f960d1583d0358f35208ee060ae0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c288:PLift (paid 0x19b00473993807a85a95b9cff243a04537e43438c4f60049f1a7808135a15ec4eed45a02cf7f3e038c34900048c048002791f0009d524cbadec09a732b554acdc98b48a03af9318d37ec5878c3ff08ee030b70):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c298:PLift (paid 0x19b0342c47804d4aa696d493574a20e27884a938faa90351cb8484f7d1616f7d2eb4ba0e298926cd8fb3900528169802b1561009d3464928d626a55ab415e950fc794820e2798ebc788bb158faed10f4060a20):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c301:PLift (paid 0x19b02f18850844a0cf16d192fa4b20de1867f0d8bfd502f92c90045bdf516e852b34c20ddd870edb8c02b004890738024eb24807daa0454ed53ea0429355d39083794920ddd97b64786c83b8bfff10fc060a20):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c309:PLift (paid 0x19b04ed9f8507daec11628511d47a08717fbd0b8801205015fe50808bc4164290b64820811804ef787fe00064233b8033b93e00c94dc44cad8fa9872c715678ec68349208479369db8007b387ff510fc060ae0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c311:PLift (paid 0x19b01a2fcc982cff2295630f2442a012b794ca38479301aeae1f82ea63195828e7e43a000b79e4cb8465d001afa40801393f080454144576dd2691530994e0ccfe9047a00b18f64fb799b25846eb08fa060ba0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c312:PLift (paid 0x19b0190b93702a6ed49555cf1f42a0103783023823f90199749b02babc1156f0e9c432001f78ac198230a001a3b5d80128458803d37442bedc1c8f5af614c70cf49047a00a38e6c75786fe18237908fe060ba0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c388:PLift (paid 0x19b04f8385608a7f5c15184e93409feb1765ab7810ed0515be3808e7e4795328e00419fd9176d5bd80fb300550938003266b680f907e42badd268d430814990c7894471fe398d3eb1769a21810468020201601):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c5:PLift (paid 0x10028753b2b86ed0af0c26a000799f727800fa1954b12948dc2687410a68c542000799f72b807241954b9407b398c21c1b5ad159613c58c862a70003fb0c29a00080799f7297ff9158040f9954b54010180180):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c14:PLift (paid 0x112009baa5a802dede0cb3e000609f7e380e36999b7f00b0611280316f38daf1fff621f84b832d1599c720021eab6000a516d00125125aa06bdb0003dc8ca8e00080609f81780a723820a2b99bf8102c060360):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c20:PLift (paid 0x11200d91af3003a4788d19a000611f7fd81894999aac00ed00b1003bf888e2adffe629f87184204b99bc1002345e2000b39038012baa5a2a6dd6fffbcf4cea5fff7f609f839817c4b82d7db99b361034060360):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c22:PLift (paid 0x112046ff53e8180ca10d809fff5b1f8618238319ae5004cd2aa581a8c850ec3dffc5d1f913856b999aff80365f288818a644001bf53c5a7271acfffbc08d385ffe7f5a1f8bb8232c783d6ab9af23103c0c03c0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c31:PLift (paid 0x112095eeb9702c54800e4e9ffc5c9f8a983b0ff9ac450a8a31fc030d3720f96dff85e1f96d87355b9ae1b054b8f7602949067833d4fc598c758effe3a70db99ffa7f5a9f90d83e9ff8579919ad3020480c03c0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c39:PLift (paid 0x112011b0d2d00275d30dd6dffd4a1f95b82cdd99e33b00e48e86801ec830f789ff74e1fab9871c0f9e6920000ee6c0000364c0000ace5c00782cfff3b3cd93dffa7e489fa0f82915184fcad9e4e20443018498):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c45:PLift (paid 0x1120124b1de80275c28dfb9ffd4a9f96d8310cf9e2b100eb5e2200207500f9d1ff64e1fad1876e339e6160000f017000038c200008b25bd678e0ffebaf8dab9ff97e491fa2382e1ef8547ad9e4600445018498):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c54:PLift (paid 0x11200f7e89980170fc0e05dffd481f9978322ad9eae100b67dfe801122b8fb41ff54c1fb1987a7dd9ee92000022148000108d000029e5c1879d0ffebae4db81ff97e469fa5f82e9b3856de39ecb50145c064b6):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c100:PLift (paid 0x1120a8bd93b03073380f81dff55e9f9238622919a9030bfccdf983575f810b75fef601f9f789dfa59aafe0529caa982830f8d834b560582c7b5affa3804e7a5ff17e5b9f98f869b2f8808a79aa0120580c03c0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c117:PLift (paid 0x11201ed54c7805ddda8ff39feb4e1faad870fd19e11601b78b0a004de8e1170dfdc519fc4f8be58f9e5130007d0b90002226b8007b3a59da831aff53754ef71fe17c4a1fb8587622589864f9e314085e0304b0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c123:PLift (paid 0x10056098d250c7bea191779ffb7b1f7898b2145952495a0bf57e0dda94891d8dffa7b1f7978c8ecf952694a8c297f26afe5879c0627652787c1effd3354f5ddffa7f7a1f7918ba8db8bd93b952594070180180):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c126:PLift (paid 0x1120acc1573031be2710c59fea609f9b98911959a51f0c7c96978378cab11d5dfe0621fa938cd16d9a72304e48258026044fb8365bba56a281a0ff33558f4b1fe27d5d1fa2789b6718af91b9a62220680c03c0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c129:PLift (paid 0x112041c4d63811f85110739fe24b9fb5b8832c19eb9e04489749010b3e891ed9fce4f9fd2f8d3ddf9f021006272df00222f8180527a059be86d4ff03670f579fd57c469fc4b8891c98ac4e99eddf10640604e0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c135:PLift (paid 0x11b0a9913e90328e7c12075fd7629fa6b8c6a999a0900c0e098a837359192ea1fcc641fb3f8fff779a28604840ada8230c7b8837783654fa8826fe832850241fca7c5e1fad78d2d7d8e3bd79a18c20780c03c0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c138:PLift (paid 0x11b03d1c06601118d691c65fc54f9fc6f8b89539e3e203daba8f80fa54313021fac529fe379060539e8450059eb718020b444805b54e58088d98fe033cd03e1faf7a491fd598c28df8e00a39e61410740604e0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c140:PLift (paid 0x11a0dbe926d05fee0292735fa44b1fdfb8d5b0f9f8c90f457ea3067335e13a65f824ea001d9269c99fe180598fbc182be8125855e07a581c93bcfcf32b50d41f8379439ff158e0ea18fef259fb71107c0c0540):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c152:PLift (paid 0x12457328bc88cf4e9093bddff37b9f7cf925ff1950b55ac7c2570e1c05093fbdff27b9f7db9394bd950d2441bf095a2dc1b729bdd1d84f4088e0ff7ad110f8dfef7f7a9f7d592dd2f92fb1b950c34090180180):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c155:PLift (paid 0x11b0a1642a1831961e933adfbd649fb379018eb99b4e0b0d1e570348e6a93ee9fb1659fbfb935ecb99d2104302cf6020696f70376fe853388ebafd8af910fedfa87b5f9fb9b90f19591c16799c3820880c03c0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c158:PLift (paid 0x11b093ad51182f4acf9457df9b669fc199407d79954e09cd5f84831242214e05f8e679fcc796e4a5996ee03dffe9081dc86d883631d451649534fc32c951d61f7b7a609fc7194f3fd957a619961f20980c03c0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c159:PLift (paid 0x11b17ecbb628a82385147d9f3252a009793ec1b9e361183f06790aab7ec153f5f0c552025597fddb9e7b70927acb80472887e08adae454aa9f2cf8dadf125cdef076492017b951fe995fd5b9e58e20980c0540):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c161:PLift (paid 0x12455fb15548d4f2f315bf1fe67c1f8259aebb594ebb57b542bd8de2a8595df5fe57c1f82f9bc25394ed03ea1ca6f2027d2b01c597804bf495a8feea6b52949fdd7f7b1f8299b533d9b575994ec540b0180180):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c164:PLift (paid 0x11b0817256d02c1c9c955b5f70689fd0d98238398e870855bce202bef7015be5f63691fda39a868798fe8037c085081b153f603432924f849b72fa729952a61f417a621fd599926519957d598f3820a80c03c0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c165:PLift (paid 0x11b141ce6d3897cf9c957c5eda56a023397b5199d499141bc1830982c1016095eb658203a99b17419d83907b0f3b003bd2e060774c4e528aa52ef582b2932b1e7b754c202f1993ef1996c119d66a20a80c0540):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c167:PLift (paid 0x11b072ba0f30287c4496445f3c6a1fe159c5955986ed0727f0c6827af7996885f316a9fe8b9e3a519880803303d5a01954fd003520144d9aa164f84269936b9ef879639fe4f9d7abd9d4b8b9877b20b80c03c0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c168:PLift (paid 0x11b118fb40608d731f165b5e7259a03dd9b63c19c3d2113cf31688d1a1816bd1e515b205059e0e9f9c6b006bf10a68346807e86d12b05052aab6f16a85d3e91dee734f204719d53d19cbcf79c54220b80c0540):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c192:PLift (paid 0x11b120ed55d8e0373516429d7549209b9992d5da15da125423348ec737396d05d264c20bf79cd683a1bb8059f056782b411fa06b09d25474b52aead2b9145a9cae703ca0adf9c396f9b09eda18c810b40c06c0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c193:PLift (paid 0x11b110643958d7b0bf169f9d184ba0aad9a7a33a04cd111ea7fe0e19aa997151cce4e20ca19dae59a09e2052c245d027623b405b1dd45318b770e762a4d4ab5c346f3f20bab9df6c99c1ab5a075710bc0c06c0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c199:PLift (paid 0x11b596cd63d8e23636976b5fd27c9f88da477b794c56591cafcf8e3aad817779fd17c9f891a4e63594c623c14897c9fb143aa9f1bed648c2a1b4fe020a14189fbf7e7b1f88fa4cd7da4af0b94c5c40d0180180):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c202:PLift (paid 0x11b069e1f618264e9817139eff6b9ff29a0980f97e78066cef59025b002973edef66c1ff81a1f67b97f4903032d93818b071f83789f84ba8a6faf59a3a14259ea078649ff53a1e427a1483197ee120c80c03c0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c203:PLift (paid 0x11b107188f0888a98b171d1dfb5d2058d9ee20d9b0f80fcb286f0875fe8175cdde05da0667a0d7bb9b3130616975683011ae58676a184dfcafbeec925894961d497252205f9a14c319fdf0f9b20620c80c0540):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c205:PLift (paid 0x11b06a16450025fb6297cadeb86d20049a4cfbd9751e062efd70024d77397e39eb26d20083a5b253975a702ee327d81924b0003e2bec49acac2cf2720b54d29e38776620065a6564da5416f9756220d80c03c0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c206:PLift (paid 0x11b1024672f88a537597c45d765fa073da21cf199bf90f872c9d087a19897e9dd6360207cda3684d99d5c05a2b0f202e4d96a86625604b86b446e7022ad5321c8d7054a0781a5179fa2c3ad99cab20d80c0540):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c208:PLift (paid 0x124cd08069697f180018c6dfb77d1f903aebd5794985cc4b4ce017c498a98c8dfb77d1f905aed4e79498840a07fa1237218a4a5f45a445c4ac9efcb1b015781f957e7b9f903af143daec91f9498640f0180180):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c211:PLift (paid 0x11b06e6725a8293ad9986c5e696ea0171a8f14996ad406996c81027727d98779e666ea018fa9667796b1c02ea2cab81a93ed1848425047a8b0faeec9dcd5729dc076672017faac5c5a92bff96af820e80c03c0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c212:PLift (paid 0x11b108193e0091abd098541ce762208e7a503b9984cd100c80fc890063918669cdc6220937a5b8799858e0567f9ec02e5346b866912c48eeb84ee0b9fb95bd1bbc6f572090ba8a78da55e7d9852e20e80c0540):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c214:PLift (paid 0x11b0bd1d8dc0410c0b18fa1e126fa029faced6595f930ba25c05840041618fcde116fa02a7ad0dd395fa702f43d3381cf899c85510d24598b564ea99ae96055d387568202a1af2807acfd9f95f9d20f80c03c0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c215:PLift (paid 0x11b149a95ee8b65e0d18cf1c4f6420a89a786bb96b6f1443813b8b4f20898d49c4b6420aa5a7c3c796baf054e39a083139e5a87789c4462cbbdad9c1cb16381ad86d5920a91abef51a7a55396b8f20f80c0540):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c224:PLift (paid 0x11b03f905b3837aaea172b9ac74921061997af3a023a03bd1311838194117895a5d4c212239c2635a070300cd25b50061d9f2008b86c52a6c45ad6b2a81597d9586d3e211459ff2539ad6c9a049c10cc0607e0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c230:PLift (paid 0x11b0400b0f4839d5fe97649a434ba10f999c10b9e42103d1046083a913a97af99e74da12679bf6d19e7fb00d190dd806418f5007807650d2c5aed1ca9395c8d8af6c40a11afa0e4ab9ae09f9e60d10d40607e0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c245:PLift (paid 0x11b2c44ebe5a420665181e5ae25720f6b9f4eab9957e2b8f26142448030183a9ac557a0ffba04b0b996f00a0613c7053188eb8a470a24a7ec112d1122ad604d9386b4aa0faba58f919fcddd9963720e80c06c0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c250:PLift (paid 0x11b30d51e662816664187dda0e5a210ef9ffbc196621303545442817b1118885a015a21127a060c1966b009ba8e1d056f7e6909fab5246c8c370c7e1f7d65c5809694e210ffa75f25a02e839666920f80c06c0):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c261:PLift (paid 0x11b0d8b7760115b73c974815a04ba119b8fb32d95a570d9da6b191d2c77177355394d2120d90e01f95bd801d2212800e4b962020024c4c0cd212b2ba9fd62713607246211d19d3093904c9795b1510ec060960):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c297:PLift (paid 0x11b0d7295fd11188e79754d5244d2117d8e63c5927af0d775ad31167464977314db4e211c58f3815928ad01c0768c00edf96501ee91648f8d1daad4a84162592c47247a11999c93898ecfb19282d10f4060960):=⟨by decide +kernel⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 90000000 in
def c300:PLift (paid 0x11b0d384b7c10aba46175d54b64e211758cf0418f4910d3211ac10d1f9a977014874f2119f8d75f18f52801ab2b4a80f5d37481d99a645a6d170a80a64d61e92327248a11819bc72f8d33ff8f4dc10fc060960):=⟨by decide +kernel⟩
end AP.Replay
end

section
section
namespace MS
def pc (n k j:ℕ):ℝ:=4^j*((n-2*j).choose (k-j):ℝ)
def qc (n k j:ℕ):ℝ:=4^j*(((n-1-2*j).choose (k-1-j):ℝ)-(n-1-2*j).choose (k-j))
end MS
namespace SC
structure Calibration where
  p:ℝ
  k:ℝ
  h:ℝ
  m:ℝ
  v:ℝ
  hp:0<p
def Calibration.compatible (P Q:Calibration):Prop:=
  64 * |P.m-Q.m| ≤ P.h+Q.h∧12 * |P.v-Q.v| ≤ P.k+Q.k
structure Spec where
  h:ℝ
  η:ℝ
  H:ℝ
  t:ℝ
  w:ℝ
  ρ:ℝ
  c:ℝ
  L:ℝ
  hη:0≤η
  hH:η*(H+t/2)=2*H
  hw:0<w
  hρ:0<ρ
  hc:0<c
  hL:0≤ L
def Spec.data (D:Spec):Calibration:=
  ⟨D.w*D.ρ,D.w/D.ρ,D.L*D.w,D.η*D.h/D.c,2*D.H/D.ρ,mul_pos D.hw D.hρ⟩
end SC
namespace MT
open Finset SC
namespace Cone
variable (G:ℕ → ℝ)
def m0 (x y z:ℝ):=
  x^2*G 0+2*x*y*G 1+2*x*z*G 2+y^2*G 16+2*y*z*G 3+z^2*G 4
def m1 (x y z t:ℝ):=
  x^2*G 1+2*x*y*G 17+2*x*z*G 9+2*x*t*G 5 +
  y^2*G 21+2*y*z*G 14+2*y*t*G 7+z^2*G 12+2*z*t*G 6+t^2*G 8
def m2 (x y z t a b:ℝ):=
  x^2*G 2+2*x*y*G 9+2*x*a*G 10+2*x*b*G 18+
  y^2*(G 16-G 21)+2*y*a*(G 12-G 7)+
  (2*y*b+2*z*t)*G 20+a^2*(G 13-G 8)+2*a*b*G 15+b^2*G 22+
  (z^2+t^2)*G 7+2*(z+t)*(x*G 5+y*G 14+a*G 11+b*G 19)
def m3 (x y a b:ℝ):=
  (a^2+2*b^2)*(x^2*(G 3-2*G 7)+2*x*y*G 11+y^2*(G 8-G 22)) +
  (4*a*b+2*b^2)*(x^2*(G 12-G 7)+2*x*y*(G 6-G 19)+y^2*G 15)
def m4 (a b:ℝ):=
  (a^2+2*b^2)*(G 4-4*G 8+2*G 22)+(4*a*b+2*b^2)*(G 13-2*G 8+G 22)
variable (N:ℝ)
def s1 (x y z t:ℝ):=N*m1 G x y z t-m0 G 0 y t
def s2 (x y z a b:ℝ):=
  (N-1)*(N-2)*m2 G x y z z a b-2*(N-1)*m1 G 0 (-y) z (b-a) +
  m0 G 0 (-y) (b-a)
def t2:=(N-3)*(N*m2 G 0 0 1 (-1) 0 0-2*m1 G 0 0 (-1) 0)
def s3 (x y:ℝ):=
  (N-2)*(N-3)*(N-4)*m3 G x y 1 1 -
  3*(N-2)*(N-3)*m2 G 0 0 (-2*x) (-2*x) y (-2*y) +
  3*(N-2)*m1 G 0 0 (-2*x) (-3*y)-m0 G 0 0 (-3*y)
def t3 (x y:ℝ):=(N-5)*(
  (N-1)*(N-3)*m3 G x y 2 (-1)-2*(N-1)*m2 G 0 0 (-x) (2*x) (-y) (-y) -
  (N-4)*m2 G 0 0 x x (-2*y) (-2*y)+(3/2)*m1 G 0 0 (2*x) 0)
def s4:=
  (N-3)*(N-4)*(N-5)*(N-6)*m4 G 1 1 -
  4*(N-3)*(N-4)*(N-5)*m3 G 0 1 (-2) (-2) +
  6*(N-3)*(N-4)*m2 G 0 0 0 0 (-2) 4 -
  4*(N-3)*m1 G 0 0 0 6+m0 G 0 0 6
def t4:=(N-6)*(N-7)*(
  (N-2)*(N-3)*m4 G 2 (-1)-4*(N-2)*m3 G 0 1 2 (-1)+12*m2 G 0 0 0 0 (-1) (-1))
end Cone
def denominator (G:ℕ → ℝ) (P:ℕ → ℝ):=
  P 0^2*G 0+2*P 0*P 1*G 1+4*P 0*P 2*G 2+4*P 1*P 2*G 3+4*P 2^2*G 4+P 1^2*G 16
def numerator (G:ℕ → ℝ) (P T:ℕ → ℝ):=
  P 0*G 0+6*P 1*G 1+12*P 2*G 2 +
  4*(-2*T 1*G 17+6*P 2*G 9-24*T 2*G 5+8*P 3*G 10+16*(P 2-P 3)*G 18) +
  3*P 2*G 16+(4*P 1-6*P 2)*G 21-48*T 2*G 14 +
  12*P 3*G 3+48*P 3*G 12+24*(4*P 2-6*P 3)*G 7 +
  96*(P 2-P 3)*G 20-192*T 3*(G 6+G 11)+32*(12*T 3-8*T 2)*G 19 +
  12*P 4*G 4+48*P 4*G 13+48*(4*P 3-6*P 4)*G 8 +
  8*(16*P 2-48*P 3+36*P 4)*G 22+384*(P 3-P 4)*G 15
open Cone
structure Term where
  a:ℝ
  b:ℝ
  c:ℝ
  x:ℝ
  y:ℝ
  z:ℝ
  t:ℝ
namespace Term
variable (A B:Term)
def add (A B:Term):Term:=
  ⟨A.a+B.a,A.b+B.b,A.c+B.c,A.x+B.x,A.y+B.y,A.z+B.z,A.t+B.t⟩
def square (G:ℕ → ℝ) (N:ℝ):=
  N*m0 G A.a A.b A.c+m1 G A.x A.y A.z A.t +
    2*(A.a*(A.y*G 1+A.t*G 2)+A.b*(A.y*G 16+A.t*G 3)+A.c*(A.y*G 3+A.t*G 4))
def pair (G:ℕ → ℝ) (N:ℝ):=
  ((A.add B).square G N-A.square G N-B.square G N)/2
def times (w₁:ℝ) (A:Term):Term:=
  ⟨w₁*A.a,w₁*A.b,w₁*A.c,w₁*A.x,w₁*A.y,w₁*A.z,w₁*A.t⟩
def sub (A B:Term):=A.add (B.times (-1))
end Term
structure Piece where
  Scl:ℝ
  X:Term
  Y:Term
def expand (P:List Piece) (G:ℕ → ℝ) (N:ℝ):ℝ:=
  (P.map fun p=>p.Scl*p.X.pair p.Y G N).sum
def atom (i j:ℕ):ℝ:=if i=j then 1 else 0
inductive Ray where
  | scalar (x y z:ℝ)
  | line (x y z t:ℝ)
  | pair (x y z a b:ℝ)
  | minus
  | triangle (x y:ℝ)
  | hook (x y:ℝ)
  | quad
  | crossed
namespace Ray
def value (N:ℝ) (G:ℕ → ℝ):Ray → ℝ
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
  weight:ℝ
  ray:Ray
  hw:0≤ weight
def budget (C:List Square) (N:ℝ) (G:ℕ → ℝ):=
   (C.map fun q=>q.weight*q.ray.value N G).sum
def SignedBy (N:ℝ) (target:(ℕ → ℝ) → ℝ):Prop:=
  ∃ C:List Square,∀ i:ℕ,i<23 → target (atom i)=budget C N (atom i)
structure Device where
  D:Spec
  α:ℝ
  β:ℝ
  γ:ℝ
  hα:D.L^2≤α
  hβ:0≤β
  hγ:0≤γ
namespace Device
variable (K:Device)
def Z:Term:=⟨K.α,K.β,K.γ,0,0,0,0⟩
def U:Term:=⟨0,1/K.D.ρ^2,0,0,0,0,0⟩
def A:Term:=
  let D:=K.D
  Term.times (1/D.w^2) ⟨D.η*(D.h/D.c)^2,D.H^2/D.ρ^2,0,D.η*D.h*D.t/(D.c*D.ρ),
    D.η*((D.t/2)^2-D.H^2)/D.ρ^2,-2*D.H/D.ρ,1⟩
def J:Term:=
  let D:=K.D
  Term.times (1/D.w) ⟨0,-D.H/D.ρ^2,0,D.η*D.h/(D.c*D.ρ),
    D.η*(D.t/2+D.H)/D.ρ^2,1/D.ρ,0⟩
end Device
def Tariff.A (f:Tariff):ℝ:=if f.mixed then 9/16 else 1
def Tariff.B (f:Tariff):ℝ:=if f.mixed then 3/32 else 1/40
def Tariff.C (f:Tariff):ℝ:=if f.mixed then -1/4 else 0
def Tariff.D (f:Tariff):ℝ:=if f.mixed then 2 else 3
namespace Tariff
variable (C:Tariff) (K:Device)
def localTerms (e:ℝ):List Piece:=
  let A:=K.A.sub K.Z
  let B:=K.U.sub K.Z
  [⟨C.A,A,A⟩,⟨C.B,B,B⟩,⟨C.C,A,B⟩,⟨C.D,K.U,K.A⟩,⟨-C.D,K.J,K.J⟩,
    ⟨e/4,K.J,K.A.sub (K.Z.times 3)⟩]
def low (N s:ℝ) (G:ℕ → ℝ):=
  expand (C.localTerms K 1) G N +
    (2*s-N)/4*K.U.pair ((K.Z.times 3).sub K.U) G N/N
def high (N s:ℝ) (G:ℕ → ℝ):=
  expand (C.localTerms K (-1)) G N +
    (N-2*s)/4*K.Z.pair (K.Z.add K.U) G N/N
end Tariff
def P (N k j:ℕ):=MS.pc N k j/(N.choose k:ℝ)
def T (N k j:ℕ):=MS.qc N k j/(N.choose k:ℝ)
def axisGap (N k:ℕ) (L:ℝ) (G:ℕ → ℝ):=
  L*denominator G (P N k)-numerator G (P N k) (T N k)
structure Chart where
  K:Device
  C:Tariff
  a:ℝ
  t:ℝ
namespace Chart
def Valid (D:Chart) (N:ℕ):=
  ((N:ℝ)-1)*(D.K.D.η-1)=1∧2*D.a≤ N∧0≤ D.t
def left (A:Chart) (N k:ℕ) (L:ℝ) (G:ℕ → ℝ):=
  axisGap N k L G-A.t*A.C.low A.K N A.a G
def right (B:Chart) (N k:ℕ) (L:ℝ) (G:ℕ → ℝ):=
  axisGap N k L G-B.t*B.C.high B.K N B.a G
end Chart
end MT
end
section
namespace MT
open Finset
def Columnar (f:(ℕ → ℝ) → ℝ):Prop:=
  ∀ G:ℕ → ℝ,f G = ∑ i∈range 23,G i*f (atom i)
namespace Columnar
variable {f g:(ℕ → ℝ) → ℝ}
lemma cell {i:ℕ} (hi:i<23):Columnar (fun G=>G i):=by
  intro G
  simp [atom,hi]
lemma zero:Columnar (fun _=>0):=by intro G; simp
lemma plus (hf:Columnar f) (hg:Columnar g) :
    Columnar (fun G=>f G+g G):=by
  intro G
  dsimp only
  simp only [mul_add,sum_add_distrib,← hf G,← hg G]
lemma diff (hf:Columnar f) (hg:Columnar g) :
    Columnar (fun G=>f G-g G):=by
  intro G
  dsimp only
  simp only [mul_sub,sum_sub_distrib,← hf G,← hg G]
lemma times (a:ℝ) (hf:Columnar f):Columnar (fun G=>a*f G):=by
  intro G
  dsimp only
  rw [hf G,mul_sum]
  apply sum_congr rfl
  intro i _
  ring
lemma negative (hf:Columnar f):Columnar (fun G => -(f G)):=by
  simpa using times (-1) hf
lemma rat (a:ℝ) (hf:Columnar f):Columnar (fun G=>f G/a):=by
  convert times a⁻¹ hf using 1
  ext G
  ring
lemma agree (hf:Columnar f) (hg:Columnar g)
    (h: ∀ i:ℕ,i<23 → f (atom i)=g (atom i)) (G:ℕ → ℝ):f G=g G:=by
  rw [hf G,hg G]
  refine sum_congr rfl ?_
  intro i hi
  rw [h i (mem_range.mp hi)]
lemma den (P:ℕ → ℝ):Columnar (fun G=>denominator G P):=by
  unfold denominator
  (repeat' first | apply Columnar.plus | apply Columnar.diff | apply Columnar.negative | apply Columnar.times | apply Columnar.rat | exact Columnar.cell (by decide) )
lemma num (P T:ℕ → ℝ):Columnar (fun G=>numerator G P T):=by
  unfold numerator
  (repeat' first | apply Columnar.plus | apply Columnar.diff | apply Columnar.negative | apply Columnar.times | apply Columnar.rat | exact Columnar.cell (by decide) )
end Columnar
end MT
end
namespace MT.Chart
lemma axis (N k:ℕ) (L:ℝ):Columnar (axisGap N k L):=
  Columnar.diff (Columnar.times _ (Columnar.den _)) (Columnar.num _ _)
end MT.Chart
end

section
section
namespace MT.Round
open Set
theorem exact_drop (L K m D : ℝ → ℝ) (B x : ℝ) (hx : 0 < x)
    (hL : ContinuousOn L (Icc 0 x)) (hK : ContinuousOn K (Icc 0 x))
    (hL' : ∀ t ∈ Ioo 0 x, HasDerivAt L (-B*K t / m t ^ 2) t)
    (hK' : ∀ t ∈ Ioo 0 x, HasDerivAt K (D t) t)
    (hm : ∀ t ∈ Ioo 0 x, 0 < m t) (h0 : K 0 = 0) :
    ∃ t ∈ Ioo 0 x, ∃ u ∈ Ioo 0 t,
      2 * m t ^ 2 * (L 0 - L x) = B * D u * x ^ 2 := by
  have hsq : ∀ t ∈ Ioo (0:ℝ) x, HasDerivAt (fun z : ℝ => z^2) (2*t) t := by
    intro t _
    simpa using hasDerivAt_pow 2 t
  obtain ⟨t,ht,eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope L _ hx hL hL'
    (fun z : ℝ => z^2) (fun z => 2*z) (continuousOn_id.pow 2) hsq
  have hK₂ : ContinuousOn K (Icc 0 t) :=
    hK.mono (Icc_subset_Icc_right ht.2.le)
  obtain ⟨u,hu,eq'⟩ := exists_hasDerivAt_eq_slope K D ht.1 hK₂
    (fun i hi => hK' i ⟨hi.1,hi.2.trans ht.2⟩)
  refine ⟨t,ht,u,hu,?_⟩
  rw [h0, sub_zero, sub_zero] at eq'
  have hKt : K t = D u * t := ((eq_div_iff ht.1.ne').mp eq').symm
  rw [hKt,zero_pow (by decide : 2 ≠ 0),sub_zero] at eq
  have hmt := (hm t ht).ne'
  field_simp at eq
  apply mul_right_cancel₀ ht.1.ne'
  linear_combination eq
theorem drop_bounds (L K m D:ℝ → ℝ) (B x l u a b:ℝ)
    (hB:0≤ B) (hx:0≤ x) (ha:0<a) (hl:0≤ l)
    (hL:ContinuousOn L (Icc 0 x)) (hK:ContinuousOn K (Icc 0 x))
    (hL' : ∀ t∈Ioo 0 x,HasDerivAt L (-B*K t/m t ^ 2) t)
    (hK' : ∀ t∈Ioo 0 x,HasDerivAt K (D t) t)
    (hm: ∀ t∈Ioo 0 x,a≤ m t∧m t≤ b)
    (hD: ∀ t∈Ioo 0 x,l≤ D t∧D t≤ u) (h0:K 0=0) :
    B*l*x^2≤2*b^2*(L 0-L x)∧2*a^2*(L 0-L x)≤ B*u*x^2:=by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  obtain ⟨t,ht,v,hv,eq⟩:=exact_drop L K m D B x hx hL hK hL' hK'
    (fun z hz=>ha.trans_le (hm z hz).1) h0
  have ⟨hmt,hmt'⟩:=hm t ht
  have ⟨hd,hd'⟩:=hD v ⟨hv.1,hv.2.trans ht.2⟩
  have hm0:=ha.trans_le hmt
  have hpos:0≤ L 0-L x:=by
    have hD0:=hl.trans hd
    apply nonneg_of_mul_nonneg_right _ (show 0<2*m t^2 by positivity)
    rw [eq]
    positivity
  constructor
  · calc
      B*l*x^2≤ B*D v*x^2:=by gcongr
      _=2*m t^2*(L 0-L x):=eq.symm
      _≤_:=by gcongr
  · calc
      2*a^2*(L 0-L x)≤2*m t^2*(L 0-L x):=by gcongr
      _=B*D v*x^2:=eq
      _≤_:=by gcongr
theorem compare_drop {B l u x y b a v p q:ℝ}
    (hB:0≤ B) (hb:0<b) (ha:0<a)
    (hp:B*l*x^2≤2*b^2*(v-p))
    (hq:2*a^2*(v-q)≤ B*u*y^2)
    (hgate:u*(y*b)^2≤ l*(x*a)^2):p≤ q:=by
  apply le_of_mul_le_mul_left _ (show 0<2*a^2*b^2 by positivity)
  linear_combination a^2*hp+b^2*hq+B*hgate
end MT.Round
end
end

section
section
namespace MT.Round
open Set
structure Profile (N k:ℕ) (o ε:ℝ) where
  r:ℝ
  h:0≤ r
  H:r≤1
  L:ℝ → ℝ
end MT.Round
end
end

section
section
namespace MT.Round
open Set
variable {N k:ℕ} {o ε B v:ℝ}
structure Branch (P : Profile N k o ε) (B v : ℝ) where
  Z : ℝ → ℝ
  z0 : Z 0 = 0
  zmono : MonotoneOn Z (Icc 0 P.r)
  m : ℝ → ℝ
  u : ℝ → ℝ
  K : ℝ → ℝ
  D : ℝ → ℝ
  K0 : K 0 = 0
  u0 : u 0 = v
  val : ∀ d ∈ Icc 0 P.r, P.L d = u (Z d)
  hu : ContinuousOn u (Icc 0 (Z P.r))
  hK : ContinuousOn K (Icc 0 (Z P.r))
  du : ∀ t ∈ Ioo 0 (Z P.r), HasDerivAt u (-B*K t/m t^2) t
  dK : ∀ t ∈ Ioo 0 (Z P.r), HasDerivAt K (D t) t
  ml : ℝ
  mh : ℝ
  kl : ℝ
  kh : ℝ
  ml0 : 0 < ml
  mh0 : 0 < mh
  kl0 : 0 ≤ kl
  kh0 : 0 ≤ kh
  hm : ∀ t ∈ Ioo 0 (Z P.r), ml ≤ m t ∧ m t ≤ mh
  hD : ∀ t ∈ Ioo 0 (Z P.r), kl ≤ D t ∧ D t ≤ kh
namespace Branch
variable {P:Profile N k o ε} (X:Branch P B v)
lemma z_bound {d:ℝ} (hd:d∈Icc 0 P.r) :
    0≤ X.Z d∧X.Z d≤ X.Z P.r:=
  ⟨X.z0 ▸ X.zmono ⟨le_rfl,P.h⟩ hd hd.1,
    X.zmono hd ⟨P.h,le_rfl⟩ hd.2⟩
theorem bounds (hb:0≤ B) {d:ℝ} (hd:d∈Icc 0 P.r) :
    B*X.kl*X.Z d^2≤2*X.mh^2*(v-P.L d) ∧
    2*X.ml^2*(v-P.L d)≤ B*X.kh*X.Z d^2:=by
  rw [X.val _ hd]
  have ⟨h1,h2⟩:=X.z_bound hd
  have h3:Ioo (0:ℝ) (X.Z d)⊆Ioo 0 (X.Z P.r):=fun _ hi=>⟨hi.1,hi.2.trans_le h2⟩
  have h4:Icc (0:ℝ) (X.Z d)⊆Icc 0 (X.Z P.r):=Icc_subset_Icc_right h2
  have h:=drop_bounds X.u X.K X.m X.D B _ X.kl X.kh X.ml X.mh hb h1 X.ml0 X.kl0
    (X.hu.mono h4) (X.hK.mono h4)
    (fun i hi=>X.du _ (h3 hi)) (fun i hi=>X.dK _ (h3 hi))
    (fun i hi=>X.hm _ (h3 hi)) (fun i hi=>X.hD _ (h3 hi)) X.K0
  rw [X.u0] at h
  exact h
variable {δ:ℝ} {Q:Profile N k o δ} (Y:Branch Q B v)
def gate:Prop:=Y.kh*(Y.Z (1-P.r)*X.mh)^2≤ X.kl*(X.Z P.r*Y.ml)^2
theorem clip (hb:0≤ B) (hab:1≤ P.r+Q.r) (hg:X.gate Y) :
    ∀ y∈Icc 0 (1-P.r),P.L P.r≤ Q.L y:=by
  intro y hy
  have h:1-P.r∈Icc 0 Q.r:=⟨sub_nonneg.mpr P.H,by linarith⟩
  have hy' : y∈Icc 0 Q.r:=⟨hy.1,hy.2.trans h.2⟩
  refine compare_drop hb X.mh0 Y.ml0
    (X.bounds hb (show P.r∈Icc 0 P.r from ⟨P.h,le_rfl⟩)).1
    (Y.bounds hb hy').2 ?_
  apply le_trans _ hg
  have hmy:=Y.zmono hy' h hy.2
  have hny:=(Y.z_bound hy').1
  have hmx:=X.mh0
  have hky:=Y.kh0
  gcongr
end Branch
end MT.Round
end
end

section
namespace MT.Round
section
open Set
structure Shape where
  x:ℝ
  u:ℝ
  hu:0<u
  hx:x+2*u≤1/3
namespace Shape
variable (S:Shape)
def Q (r:ℝ):ℝ:=Real.sqrt (1-S.x*r-S.u*r^2)
def Z (r:ℝ):ℝ:=
  2*((S.x+2*S.u*r)/S.Q r-S.x)/(S.x^2+4*S.u)
def W (r:ℝ):ℝ:=S.Z r*S.Q r ^ 3
lemma rad {r:ℝ} (hr:r∈Icc (0:ℝ) (7/10)) :
    0<1-S.x*r-S.u*r^2:=by
  have hu:=S.hu
  have h:S.x+S.u*r≤1/3:=by nlinarith [hr.2,S.hx]
  nlinarith [hr.1,hr.2,mul_le_mul_of_nonneg_right h hr.1]
lemma qpos {r:ℝ} (hr:r∈Icc (0:ℝ) (7/10)):0<S.Q r:=
  Real.sqrt_pos.mpr (S.rad hr)
lemma qsq {r:ℝ} (hr:r∈Icc (0:ℝ) (7/10)) :
    S.Q r^2=1-S.x*r-S.u*r^2:=Real.sq_sqrt (S.rad hr).le
lemma slope {r:ℝ} (hr:r∈Icc (0:ℝ) (7/10)) :
    S.x+2*S.u*r≤1/3:=by nlinarith [S.hu,hr.2,S.hx]
lemma denom {r:ℝ} (hr:r∈Icc (0:ℝ) (7/10)) :
    (4/5:ℝ)*(1+S.Q r)≤1-S.x*r/2+S.Q r:=by
  have h:S.x≤1/3:=by linarith [S.hu,S.hx]
  linarith [S.qpos hr,hr.2,mul_le_mul_of_nonneg_right h hr.1]
lemma dpos {r:ℝ} (hr:r∈Icc (0:ℝ) (7/10)) :
    0<1-S.x*r/2+S.Q r:=by linarith [S.denom hr,S.qpos hr]
lemma Zeta {r:ℝ} (hr:r∈Icc (0:ℝ) (7/10)) :
    S.Z r=r*(1+S.Q r)/(S.Q r*(1-S.x*r/2+S.Q r)):=by
  have hq:=S.qpos hr
  have hD:0<S.x^2+4*S.u:=by have:=S.hu; positivity
  unfold Z
  rw [eq_div_iff (mul_pos hq (S.dpos hr)).ne',div_mul_eq_mul_div,div_eq_iff hD.ne']
  field_simp
  linear_combination -2*S.x*S.qsq hr
lemma at_zero:S.Z 0=0:=by simp [Z,Q]
lemma zrange {r:ℝ} (hr:r∈Icc (0:ℝ) (7/10)) :
    0≤ S.Z r*S.Q r∧S.Z r*S.Q r≤1:=by
  have hq:=S.qpos hr
  have hD:=S.dpos hr
  rw [S.Zeta hr,div_mul_eq_mul_div,mul_comm (S.Q r) _,mul_div_mul_right _ _ hq.ne']
  constructor
  · have:=hr.1
    positivity
  · rw [div_le_iff₀ hD]
    nlinarith [S.denom hr,hr.2]
lemma Q' {r:ℝ} (hr:r∈Icc (0:ℝ) (7/10)) :
    HasDerivAt S.Q (-(S.x+2*S.u*r)/(2*S.Q r)) r:=by
  have a:=(hasDerivAt_id' r).const_mul S.x
  have b:=(hasDerivAt_pow 2 r).const_mul S.u
  have h:=((a.const_sub 1).sub b).sqrt (S.rad hr).ne'
  apply h.congr_deriv
  unfold Q
  norm_num
  ring
lemma Z' {r:ℝ} (hr:r∈Icc (0:ℝ) (7/10)) :
    HasDerivAt S.Z (1/S.Q r^3) r:=by
  have hq:=S.qpos hr
  have hD:0<S.x^2+4*S.u:=by have:=S.hu; positivity
  have a:=((hasDerivAt_id' r).const_mul (2*S.u)).const_add S.x
  have b:=((a.div (S.Q' hr) hq.ne').sub_const S.x).const_mul (2:ℝ)
  apply (b.div_const (S.x^2+4*S.u)).congr_deriv
  rw [div_eq_iff hD.ne']
  field_simp
  linear_combination 4*S.u*S.qsq hr
lemma W' {r:ℝ} (hr:r∈Icc (0:ℝ) (7/10)) :
    HasDerivAt S.W (1-3/2*(S.x+2*S.u*r)*(S.Z r*S.Q r)) r:=by
  have hq:=S.qpos hr
  have a:=(S.Z' hr).mul ((S.Q' hr).pow 3)
  apply a.congr_deriv
  norm_num
  field_simp
  ring
lemma Zmono:MonotoneOn S.Z (Icc (0:ℝ) (7/10)):=by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun r hr=>(S.Z' hr).continuousAt.continuousWithinAt
  · exact fun r hr=>(S.Z' (interior_subset hr)).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [(S.Z' (interior_subset hr)).deriv]
    have:=S.qpos (interior_subset hr)
    positivity
lemma Wmono:MonotoneOn S.W (Icc (0:ℝ) (7/10)):=by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun r hr=>(S.W' hr).continuousAt.continuousWithinAt
  · exact fun r hr=>(S.W' (interior_subset hr)).differentiableAt.differentiableWithinAt
  · intro r hr'
    have hr:=interior_subset hr'
    rw [(S.W' hr).deriv]
    have ⟨ha,hb⟩:=S.zrange hr
    linarith [mul_le_mul_of_nonneg_right (S.slope hr) ha]
end Shape
end
end MT.Round
end

section
section
namespace MT.Pivot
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
def S2.red (X:S2):=X.d-X.b^2/X.a
def S3.red (X:S3):S2:=
  ⟨X.d-X.b^2/X.a,X.e-X.b*X.c/X.a,X.f-X.c^2/X.a⟩
def S4.red (X:S4):S3:=
  ⟨⟨X.d-X.b^2/X.a,X.e-X.b*X.c/X.a,X.f-X.c^2/X.a⟩,
   X.h-X.b*X.g/X.a,X.i-X.c*X.g/X.a,X.j-X.g^2/X.a⟩
def S2.good (X:S2):=0<X.a∧0<X.red
def S3.good (X:S3):=0<X.a∧X.red.good
def S4.good (X:S4):=0<X.a∧X.red.good
def S2.dot (X Y:S2):=X.a*Y.a+X.b*Y.b+X.d*Y.d
def S3.dot (X Y:S3):=X.toS2.dot Y.toS2+X.c*Y.c+X.e*Y.e+X.f*Y.f
def S4.dot (X Y:S4):=X.toS3.dot Y.toS3+X.g*Y.g+X.h*Y.h+X.i*Y.i+X.j*Y.j
def S3.last (Y:S3):S2:=⟨Y.d,Y.e,Y.f⟩
def S4.last (Y:S4):S3:=⟨⟨Y.d,Y.e,Y.f⟩,Y.h,Y.i,Y.j⟩
structure Mk where
  C:ℝ
  E:ℝ
  R:ℝ
  rt:ℝ
  m:ℝ
  a:ℝ
  g:ℝ
  u:ℝ
  V:ℝ
namespace Mk
variable (P:Mk)
def scalar (x y:ℝ):Ray:= .scalar (x/P.C^2) y (-(x+P.R*y)/P.E)
def line (x y z:ℝ):Ray:= .line (x/P.C) y (-(x+P.rt*y+P.m*z)/P.E) z
def pair (z y l b:ℝ):Ray:= .pair (-(P.R*y+2*P.a*z+P.g*l+P.u*b)/P.C) y z l b
def data2 (f:ℝ → ℝ → ℝ):S2:=
  ⟨f 1 0,f 1 1-f 1 0-f 0 1,f 0 1⟩
def data4 (f:ℝ → ℝ → ℝ → ℝ → ℝ):S4:=
  ⟨⟨data2 (fun x y=>f x y 0 0),f 1 0 1 0-f 1 0 0 0-f 0 0 1 0,
     f 0 1 1 0-f 0 1 0 0-f 0 0 1 0,f 0 0 1 0⟩,
   f 1 0 0 1-f 1 0 0 0-f 0 0 0 1,f 0 1 0 1-f 0 1 0 0-f 0 0 0 1,
   f 0 0 1 1-f 0 0 1 0-f 0 0 0 1,f 0 0 0 1⟩
variable (N:ℝ) (G:ℕ → ℝ)
def lineM:=data2 (fun x y=>(P.line x y 0).value N G)
def hookM:=data2 (fun x y=>(Ray.hook x y).value N G)
def pairM:=data4 (fun x y z w=>(P.pair x y z w).value N G)
end Mk
structure Matrix where
  sx:ℝ
  sy:ℝ
  line:S2
  last:ℝ
  pair:S4
  minus:ℝ
  tri:ℝ
  hook:S2
  cross:ℝ
namespace Matrix
variable (W:Matrix)
structure Good:Prop where
  sx:0≤ W.sx
  sy:0≤ W.sy
  line:W.line.good
  last:0≤ W.last
  pair:W.pair.good
  minus:0≤ W.minus
  tri:0≤ W.tri
  hook:W.hook.good
  cross:0≤ W.cross
variable (P:Mk) (h N:ℝ)
def form (G:ℕ → ℝ):ℝ:=
  W.sx*(P.scalar 1 0).value N G+W.sy*(P.scalar 0 1).value N G +
  h*(W.line.dot (P.lineM N G)+W.last*(P.line 0 0 1).value N G) +
  h^2*(W.pair.dot (P.pairM N G)+W.minus*Ray.minus.value N G) +
  h^3*(W.tri*(Ray.triangle (-P.V) 1).value N G+W.hook.dot (Mk.hookM N G)) +
  h^4*W.cross*Ray.crossed.value N G
end Matrix
end MT.Pivot
end
end

section
section
namespace MT.Pivot
abbrev Row:=ℕ → ℝ
abbrev Form:=Row → ℝ
def omitted (i:ℕ):=i=0∨i=1∨i=2∨i=5
def restore (P:Mk) (N a b:ℝ) (M:Form):Form:=
  fun G=>M G+a*(P.scalar 1 0).value N G+b*(P.line 1 0 0).value N G
end MT.Pivot
end
end

section
section
namespace MT.PE
open Cone Pivot
def E (h b z:ℝ):=1-b-(1-2*h)*z^2
def q (h z:ℝ):=(1-h)*z
def t (h z:ℝ):=(1-2*h)*z
def g (h b z:ℝ):=1-2*b-(2-3*h)*z^2
def u (h b z:ℝ):=(1-2*h^2)*z^2+2*h*b
def A (h b z:ℝ):=b-h*z^2
def D (h b z:ℝ):=E h b z*h*b+2*A h b z*(q h z)^2
def model (h b z c l y:ℝ):Row:=
  let e:=E h b z
  let f:=g h b z
  let a:=u h b z
  let d:=D h b z
  let r:=q h z
  let s:=t h z
  let i:=A h b z
  fun j=>match j with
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
end MT.PE
end
end

section
section
namespace MT.PE
open Pivot
structure Base where
  h:ℝ
  b:ℝ
  z:ℝ
  c:ℝ
  l:ℝ
  hh:0<h
  hb:h*b+h-b=0
  he:h<1
  hc:0<c
  hl:0<l
  hE:0<E h b z
namespace Base
variable (P:Base)
def marks:Mk:=
  ⟨P.c,E P.h P.b P.z,P.l^2,P.l*t P.h P.z,
   E P.h P.b P.z*q P.h P.z/P.l,P.l*q P.h P.z,g P.h P.b P.z,u P.h P.b P.z,P.z/P.l⟩
def curve (x y z r:ℝ):Row:=
  model P.h P.b (P.z+r*z) P.c (P.l+r*x) (1+r*y)
end Base
end MT.PE
end
end

section
section
namespace MT.PE
structure At (f:ℝ → ℝ) (v d:ℝ):Prop where
  val:f 0=v
  rate:HasDerivAt f d 0
namespace At
variable {f g:ℝ → ℝ} {a b c d:ℝ}
lemma add (hf:At f a b) (hg:At g c d) :
    At (fun t=>f t+g t) (a+c) (b+d):=
  ⟨congrArg₂ (· + ·) hf.val hg.val,hf.rate.add hg.rate⟩
lemma sub (hf:At f a b) (hg:At g c d) :
    At (fun t=>f t-g t) (a-c) (b-d):=
  ⟨congrArg₂ (· - ·) hf.val hg.val,hf.rate.sub hg.rate⟩
lemma mul (hf:At f a b) (hg:At g c d) :
    At (fun t=>f t*g t) (a*c) (b*c+a*d):=
  ⟨congrArg₂ (· * ·) hf.val hg.val,
    (hf.rate.mul hg.rate).congr_deriv (by rw [hf.val,hg.val])⟩
lemma Scl (q:ℝ) (hf:At f a b) :
    At (fun t=>q*f t) (q*a) (q*b):=
  ⟨congrArg (q * ·) hf.val,hf.rate.const_mul q⟩
lemma cast (hf:At f a b) (ha:a=c) (hb:b=d):At f c d:=ha ▸ hb ▸ hf
lemma sq (hf:At f a b):At (fun t=>f t ^ 2) (a^2) (2*a*b):=
  ⟨congrArg (· ^ 2) hf.val,(hf.rate.pow 2).congr_deriv (by rw [hf.val];norm_num)⟩
lemma fixed (a:ℝ):At (fun _=>a) a 0:=⟨rfl,hasDerivAt_const _ _⟩
lemma straight (a b:ℝ):At (fun t=>a+t*b) a b:=
  ⟨by simp,(((hasDerivAt_id' 0).mul_const b).const_add a).congr_deriv (one_mul _)⟩
lemma congr {g:ℝ → ℝ} (hf:At f a b) (he: ∀ r,f r=g r):At g a b:=
  (funext he:f=g) ▸ hf
end At
end MT.PE
end
end

section
section
namespace MT.PE.Base
variable (P:Base)
def rowU:=(⟨0,1/P.l^2,0,0,0,0,0⟩:Term)
def rowA (w:ℝ):=Term.times (1/w^2)
  ⟨P.b*P.h/P.c^2,P.z^2/(4*P.l^2),0,P.b*t P.h P.z/(P.c*P.l),
   -P.h*P.z^2/P.l^2,-P.z/P.l,1⟩
def rowJ (w:ℝ):=Term.times (1/w)
  ⟨0,-P.z/(2*P.l^2),0,P.b/(P.c*P.l),P.z/P.l^2,1/P.l,0⟩
def j0 (w:ℝ):= -t P.h P.z/(2*w)
end MT.PE.Base
end
end

section
section
namespace MT.PE.Base
structure Compatible (P:Base) (K:Device) (w:ℝ):Prop where
  hw:0<w
  hs:w^2=P.h+(t P.h P.z)^2/4
  U:K.U=P.rowU
  A:K.A=P.rowA w
  J:K.J=P.rowJ w
  Z:K.α*P.c^2+K.β*P.l^2+K.γ*E P.h P.b P.z=1
end MT.PE.Base
end
end

section
section
namespace MT.PE.Base
lemma eta (P:Base):(1+P.b)*(1-P.h)=1:=by linear_combination -P.hb
lemma eta_pos (P:Base):0<1+P.b:=by
  apply pos_of_mul_pos_left _ (sub_nonneg.mpr P.he.le)
  rw [P.eta]
  norm_num
structure Data (P:Base) where
  w:ℝ
  hw:0<w
  hs:w^2=P.h+(t P.h P.z)^2/4
namespace Data
variable {P:Base} (D:P.Data)
def spec:SC.Spec:=
  { h:=P.h
    η:=1+P.b
    H:=P.z/2
    t:=t P.h P.z
    w:=D.w
    ρ:=P.l
    c:=P.c
    L:=Real.sqrt P.h/(8*P.c*D.w)
    hη:=P.eta_pos.le
    hH:=by unfold t; linear_combination P.z*P.eta
    hw:=D.hw
    hρ:=P.hl
    hc:=P.hc
    hL:=by have:=P.hc;have:=D.hw;positivity }
def device:Device:=
  { D:=D.spec
    α:=P.h/(50*P.c^2*D.w^2)
    β:=(t P.h P.z)^2/(4*D.w^2*P.l^2)
    γ:=49*P.h/(50*D.w^2*E P.h P.b P.z)
    hα:=by
      dsimp [spec]
      have hc:=P.hc
      have hw:=D.hw
      rw [div_pow,Real.sq_sqrt P.hh.le]
      field_simp
      nlinarith [P.hh]
    hβ:=by have:=P.hl;have:=D.hw;positivity
    hγ:=by have:=P.hE;have:=D.hw;have:=P.hh;positivity }
theorem compatible:Compatible P D.device D.w:=by
  have hc:=P.hc
  have hl:=P.hl
  have hw:=D.hw
  have he:=P.hE
  refine ⟨hw,D.hs,rfl,?_,?_,?_⟩
  · unfold Device.A
    simp only [device,spec,rowA]
    apply congrArg (Term.times (1/D.w^2))
    rw [Term.mk.injEq]
    refine ⟨?_,?_,rfl,?_,?_,?_,rfl⟩
    · field_simp
      linear_combination P.h*P.hb
    · ring
    · field_simp
      linear_combination t P.h P.z*P.hb
    · unfold t
      field_simp
      linear_combination 4*P.h*P.z^2*P.hb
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
      linear_combination -2*P.z*P.hb
  · dsimp [device]
    field_simp
    linarith [D.hs]
lemma valid {N:ℕ} (hn:(N:ℝ)=1/P.h) (C:Tariff) {a b:ℝ}
    (ha:2*a≤ N) (hb:0≤ b) :
    Chart.Valid ⟨D.device,C,a,b⟩ N:=by
  refine ⟨?_,ha,hb⟩
  dsimp [device,spec]
  rw [hn]
  have hh:=P.hh
  field_simp
  linear_combination -P.hb
end Data
end MT.PE.Base
end
end

section
section
namespace MT.PE.Base
open Pivot
def AtShape (P:Base) (N k:ℕ) (L Q:ℝ):=
  ∀ x y z,At (fun r=>axisGap N k L (P.curve x y z r)) 0 (Q*((1-2*P.h)*z))
namespace Data
variable {P:Base} {N k:ℕ} {L Q m:ℝ} (D:P.Data) (C:Tariff)
def left (m Q:ℝ):Chart:=⟨D.device,C,m,4*D.w^3*Q⟩
def right (m Q:ℝ):Chart:=⟨D.device,C,m,-4*D.w^3*Q⟩
end Data
end MT.PE.Base
end
end

section
section
namespace MT.PE
open Round Set
variable {P:Base} {N k s:ℕ} {o ε B v:ℝ}
structure Arc (N k:ℕ) (o ε:ℝ) where
  r:ℝ
  hr:0≤ r
  hR:r≤1
  P:ℝ → Base
  D: ∀ d,(P d).Data
  C:ℝ → Tariff
  L:ℝ → ℝ
  Q:ℝ → ℝ
  hn: ∀ d∈Icc 0 r,(N:ℝ)=1/(P d).h
  hs: ∀ d∈Icc 0 r,3<o-ε*d∧2*(o-ε*d)≤ N
  ht: ∀ d∈Icc 0 r,2*(o-ε*d)-1/(P d).h=(P d).j0 (D d).w/(P d).h
  side: ∀ d∈Icc 0 r,0≤ε*Q d
  station: ∀ d∈Icc 0 r,(P d).AtShape N k (L d) (Q d)
namespace Arc
variable (A:Arc N k o ε)
def profile (_hk:4≤ k) (_hkn:2*k≤ N):Profile N k o ε:=
  ⟨A.r,A.hr,A.hR,A.L⟩
def Match (X:Arc N k o 1) (Y:Arc N k o (-1)):=
  ∀ x∈Icc 0 X.r,∀ y∈Icc 0 Y.r,
    (X.D x).spec.data.compatible (Y.D y).spec.data
def Gate {P:Profile N k o 1} {Q:Profile N k o (-1)}
    (U:Branch P B v) (V:Branch Q B v):=
    (1≤ P.r+Q.r∧U.gate V∧V.gate U) ∨
    (∃ j:ℕ,∃ d:ℝ,1≤ j ∧ |o-j| ≤ d∧d≤ P.r∧d≤ Q.r ∧
      P.r+d≤1∧Q.r+d≤1 ∧
      V.kh*(V.Z d*U.mh)^2≤ U.kl*(U.Z P.r*V.ml)^2 ∧
      U.kh*(U.Z d*V.mh)^2≤ V.kl*(V.Z Q.r*U.ml)^2)
end Arc
end MT.PE
end
end

section
section
namespace MT.PE
open Pivot Finset
abbrev Quad:=ℝ × ℝ × ℝ × ℝ
def point (h b:ℝ) (p:Quad):Row:=model h b p.2.2.2 p.1 p.2.1 p.2.2.1
def radial (p:Quad) (r:ℝ):Quad:=
  ((1+r)*p.1,(1+r)*p.2.1,(1+r)*p.2.2.1,p.2.2.2)
variable {F:Form} {h b:ℝ}
lemma radial_slot (h b:ℝ) (p:Quad) (r:ℝ) (i:ℕ) (hi:i<23) :
    point h b (radial p r) i=(1+r)^4*point h b p i:=by
  interval_cases i <;> simp only [point,radial,model] <;> ring
lemma radial_eval (hf:Columnar F) (h b:ℝ) (p:Quad) (r:ℝ) :
    F (point h b (radial p r))=(1+r)^4*F (point h b p):=by
  rw [hf (point h b (radial p r)),hf (point h b p),mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [radial_slot h b p r i (mem_range.mp hi),mul_assoc]
lemma point_smooth (h b:ℝ) (p:Quad) (i:ℕ) (hi:i<23) :
    DifferentiableAt ℝ (fun x=>point h b x i) p:=by
  interval_cases i <;> simp only [point,model,E,t,q,g,u,A,D] <;> fun_prop
lemma smooth (hf:Columnar F) (h b:ℝ) (p:Quad) :
    DifferentiableAt ℝ (fun x=>F (point h b x)) p:=by
  rw [show (fun x=>F (point h b x)) =
        fun x => ∑ i∈range 23,point h b x i*F (atom i) from funext fun _=>hf _]
  exact DifferentiableAt.fun_sum (fun i hi =>
    (point_smooth h b p i (mem_range.mp hi)).mul_const _)
def grad (F:Form) (h b:ℝ) (p:Quad):=
  fderiv ℝ (fun x=>F (point h b x)) p
lemma path {u:ℝ → Quad} {x:ℝ} {p v:Quad} (hf:Columnar F) (h b:ℝ)
    (hu:HasDerivAt u v x) (h₀:p=u x) :
    HasDerivAt (fun r=>F (point h b (u r))) (grad F h b p v) x:=
  (smooth hf h b p).hasFDerivAt.comp_hasDerivAt_of_eq x hu h₀
lemma radial_path (p:Quad) :
    HasDerivAt (radial p) (p.1,p.2.1,p.2.2.1,0) 0:=by
  have hh (a:ℝ):HasDerivAt (fun r=>(1+r)*a) a 0:=by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_add 1).mul_const a)
  exact (hh p.1).prodMk ((hh p.2.1).prodMk ((hh p.2.2.1).prodMk
    (hasDerivAt_const 0 p.2.2.2)))
lemma radial_zero {p:Quad} (hf:Columnar F) (hv:F (point h b p)=0) :
    grad F h b p (p.1,p.2.1,p.2.2.1,0)=0:=by
  have h₀:p=radial p 0:=by simp [radial]
  have H:=path hf h b (radial_path p) h₀
  have ee:(fun t=>F (point h b (radial p t)))=fun _=>(0:ℝ):=by
    ext t
    rw [radial_eval hf,hv,mul_zero]
  rw [ee] at H
  exact H.unique (hasDerivAt_const 0 0)
lemma slots (L:Quad →L[ℝ] ℝ) (c l y z:ℝ) :
    L (c,l,y,z)=c*L (1,0,0,0)+l*L (0,1,0,0) +
      y*L (0,0,1,0)+z*L (0,0,0,1):=by
  have he:(c,l,y,z)=c • ((1,0,0,0):Quad)+l • ((0,1,0,0):Quad) +
      y • ((0,0,1,0):Quad)+z • ((0,0,0,1):Quad):=by
    ext <;> simp
  rw [he,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul]
  rfl
namespace Base
variable (P:Base) {N k:ℕ} {L Q:ℝ}
def center:Quad:=(P.c,P.l,1,P.z)
def slope (N k:ℕ) (L:ℝ):=grad (axisGap N k L) P.h P.b P.center
structure Critical (P:Base) (N k:ℕ) (L Q:ℝ):Prop where
  zero:axisGap N k L (point P.h P.b P.center)=0
  c:P.slope N k L (1,0,0,0)=0
  l:P.slope N k L (0,1,0,0)=0
  z:P.slope N k L (0,0,0,1)=Q*(1-2*P.h)
variable {P}
lemma Critical.vanish (T:P.Critical N k L Q) :
    P.slope N k L (0,0,1,0)=0:=by
  have he:P.slope N k L (P.c,P.l,1,0)=0:=radial_zero (Chart.axis N k L) T.zero
  rw [slots,T.c,T.l] at he
  simpa only [mul_zero,add_zero,zero_mul,one_mul,zero_add] using he
lemma Critical.vector (T:P.Critical N k L Q) (c l y z:ℝ) :
    P.slope N k L (c,l,y,z)=Q*((1-2*P.h)*z):=by
  rw [slots,T.c,T.l,T.vanish,T.z]
  ring
theorem Critical.shape (T:P.Critical N k L Q):P.AtShape N k L Q:=by
  intro x y z
  let f:=fun r:ℝ=>(P.c,P.l+r*x,1+r*y,P.z+r*z)
  have he:P.center=f 0:=by simp [center,f]
  have h (a b:ℝ):HasDerivAt (fun r=>a+r*b) b 0:=by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a)
  have hf:HasDerivAt f (0,x,y,z) 0:=
    (hasDerivAt_const 0 P.c).prodMk ((h P.l x).prodMk ((h 1 y).prodMk (h P.z z)))
  constructor
  · simpa only [point,center,curve,mul_zero,zero_mul,add_zero] using T.zero
  · exact (path (Chart.axis N k L) P.h P.b hf he).congr_deriv (T.vector 0 x y z)
end Base
end MT.PE
end
end

section
section
namespace MT.PE
def energy (N k:ℕ) (h b:ℝ) (u:Quad):=
  P N k 0*u.1^2+P N k 1*u.2.1^2+2*P N k 2*u.2.2.1^2*E h b u.2.2.2
def ratio (N k:ℕ) (h b:ℝ) (u:Quad):=
  numerator (point h b u) (P N k) (T N k)/(energy N k h b u)^2
theorem denominator_eq (N k:ℕ) (h b:ℝ) (u:Quad) :
    denominator (point h b u) (P N k)=energy N k h b u ^ 2:=by
  simp only [energy,point,model,denominator]
  ring
lemma energy_smooth (N k:ℕ) (h b:ℝ) (u:Quad) :
    DifferentiableAt ℝ (energy N k h b) u:=by
  unfold energy E
  fun_prop
theorem residual (N k:ℕ) (h b L:ℝ) (u:Quad)
    (hm:energy N k h b u≠0) :
    ratio N k h b u=L-axisGap N k L (point h b u)/(energy N k h b u)^2:=by
  unfold ratio axisGap
  rw [denominator_eq]
  field_simp
  ring
namespace Base
variable {P:Base} {N k:ℕ} {L Q:ℝ}
lemma energy_pos (P:Base) (hk:k≤ N):0<energy N k P.h P.b P.center:=by
  have h0:0<MT.P N k 0:=by
    have h:=Nat.cast_pos (α:=ℝ) |>.mpr (Nat.choose_pos hk)
    unfold MT.P MS.pc
    simp only [Nat.sub_zero]
    positivity
  have h1:0≤ MT.P N k 1:=by unfold MT.P MS.pc;positivity
  have h2:0≤ MT.P N k 2:=by unfold MT.P MS.pc;positivity
  have hc:=P.hc
  have he:=P.hE
  dsimp [center,energy]
  positivity
theorem Critical.ratio_at (T:P.Critical N k L Q) (hk:k≤ N) :
    ratio N k P.h P.b P.center=L:=by
  rw [residual N k P.h P.b L P.center (P.energy_pos hk).ne',T.zero,zero_div,sub_zero]
theorem Critical.deriv_ratio (T:P.Critical N k L Q) (hk:k≤ N)
    {f:ℝ → Quad} {x c l y z:ℝ} (hf:HasDerivAt f (c,l,y,z) x)
    (hp:P.center=f x) :
    HasDerivAt (fun a=>ratio N k P.h P.b (f a))
      (-(Q*((1-2*P.h)*z))/(energy N k P.h P.b (f x))^2) x:=by
  have hm:0<energy N k P.h P.b (f x):=hp ▸ P.energy_pos hk
  have g:HasDerivAt (fun a=>axisGap N k L (point P.h P.b (f a)))
      (Q*((1-2*P.h)*z)) x:=
    (path (Chart.axis N k L) P.h P.b hf hp).congr_deriv (T.vector c l y z)
  have h:=((energy_smooth N k P.h P.b (f x)).hasFDerivAt.comp_hasDerivAt x hf)
  have h₀:=T.zero
  rw [hp] at h₀
  have hv:=(g.div (h.pow 2) (pow_ne_zero 2 hm.ne')).const_sub L
  refine (hv.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Pi.pow_apply,Function.comp_apply,h₀,zero_mul,sub_zero]
    field_simp
  · have e:=h.continuousAt.eventually_ne hm.ne'
    filter_upwards [e] with a ha using residual N k P.h P.b L (f a) ha
end Base
end MT.PE
end
end

section
section
namespace MT.PE
structure PolyF where
  P:ℝ
  D:ℝ
  F:ℝ
  I:ℝ
  L:ℝ
  K:ℝ
  C1:ℝ
  C0:ℝ
  B1:ℝ
  B0:ℝ
namespace PolyF
variable (A:PolyF)
def fourth (c l y:ℝ):=
  c^4+6*c^2*(A.P*l^2+A.D*y^2)+12*c*A.D*l^2*y+A.F*c*y^3 +
  A.I*l^2*y^2+A.L*l^4+A.K*y^4 +
  l^3*(c*A.C1+y*A.C0)+l*y^2*(c*A.B1+y*A.B0)
def second (c l y:ℝ):=c^2+A.P*l^2+A.D*y^2
def dc (c l:ℝ):=
  4*c^3+12*c*(A.P*l^2+A.D)+12*A.D*l^2+A.F+l^3*A.C1+l*A.B1
def dl (c l:ℝ):=
  12*c^2*A.P*l+24*c*A.D*l+2*A.I*l+4*A.L*l^3 +
  3*l^2*(c*A.C1+A.C0)+(c*A.B1+A.B0)
def dy (c l:ℝ):=
  12*c^2*A.D+12*c*A.D*l^2+3*A.F*c+2*A.I*l^2+4*A.K +
  l^3*A.C0+l*(2*c*A.B1+3*A.B0)
theorem euler (c l:ℝ) :
    4*A.fourth c l 1=A.dc c l*c+A.dl c l*l+A.dy c l:=by
  unfold fourth dc dl dy
  ring
def ofTerms (p r:ℕ → ℝ) (h e f j a t q d:ℝ):PolyF:=
  ⟨p 1,2*p 2*e,32*e*(p 3*f+2*(p 2-p 3)*j),
    e*(12*p 3+48*p 3*e+24*(4*p 2-6*p 3)*(h+t*q)+96*(p 2-p 3)*(h+t*q-h*e)),
    3*p 2+(4*p 1-6*p 2)*(h+t^2),
    e*(12*p 4*e+48*p 4*(f^2+e*(h+q^2)+d)+48*(4*p 3-6*p 4)*e*(h+q^2)+
      8*(16*p 2-48*p 3+36*p 4)*(j^2+d)+384*(p 3-p 4)*(f*j-d)),
    -8*r 1*t,-48*r 2*e*t,-96*r 2*e*q,
    -192*r 3*e*q*(e+f-a)+32*(12*r 3-8*r 2)*e*q*(j+a)⟩
def ofRow (p r:ℕ → ℝ) (h b z:ℝ):PolyF:=
  ofTerms p r h (E h b z) (g h b z) (u h b z) (PE.A h b z) (t h z) (q h z) (PE.D h b z)
set_option maxHeartbeats 3200000 in
theorem model_fourth (p r:ℕ → ℝ) (hp:p 0=1) (h b z c l y:ℝ) :
    numerator (model h b z c l y) p r=(ofRow p r h b z).fourth c l y:=by
  simp only [fourth,ofRow,ofTerms,numerator,model,hp]
  ring
theorem model_second (p r:ℕ → ℝ) (hp:p 0=1) (h b z c l y:ℝ) :
    p 0*c^2+p 1*l^2+2*p 2*y^2*E h b z=(ofRow p r h b z).second c l y:=by
  simp only [second,ofRow,ofTerms,hp]
  ring
lemma p0 {N k:ℕ} (hk:k≤ N):MT.P N k 0=1:=by
  unfold MT.P MS.pc
  simp only [Nat.sub_zero,Nat.mul_zero,pow_zero,one_mul]
  exact div_self (Nat.cast_pos (α:=ℝ) |>.mpr (Nat.choose_pos hk)).ne'
def axis (N k:ℕ) (h b z:ℝ):=ofRow (MT.P N k) (T N k) h b z
theorem gap {N k:ℕ} (hk:k≤ N) (h b z c l y L:ℝ) :
    axisGap N k L (model h b z c l y) =
      L*((axis N k h b z).second c l y)^2-(axis N k h b z).fourth c l y:=by
  unfold axisGap axis
  rw [model_fourth _ _ (p0 hk)]
  have:=denominator_eq N k h b (c,l,y,z)
  dsimp [point,energy] at this
  rw [this,model_second _ (T N k) (p0 hk)]
end PolyF
end MT.PE
end
end

section
section
namespace MT.PE
variable {N k j:ℕ}
lemma splits {a b:ℕ} (h:b≤ a) :
    (a+2:ℝ)*(a+1)*(a.choose b:ℝ) =
      ((a+2).choose (b+1):ℝ)*(b+1)*(a+1-b) ∧
    (a+2:ℝ)*(((a+1).choose b:ℝ)-(a+1).choose (b+1)) =
      ((a+2).choose (b+1):ℝ)*(2*(b+1)-(a+2)):=by
  have p:=congrArg (Nat.cast (R:=ℝ)) (Nat.add_one_mul_choose_eq (a+1) b)
  have q:=congrArg (Nat.cast (R:=ℝ)) (Nat.choose_mul_succ_eq a b)
  have r:=congrArg (Nat.cast (R:=ℝ)) (Nat.choose_mul_succ_eq (a+1) (b+1))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (show b≤ a+1 by omega)] at q
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (show b+1≤ a+1+1 by omega)] at r
  push_cast at p q r
  constructor
  · linear_combination (a+2:ℝ)*q+(a+1-b:ℝ)*p
  · linear_combination p-r
lemma nextMoment {a b:ℕ} (h:b≤ a) (hl:N-2*j=a+2) (hh:k-j=b+1)
    (he:2*j≤ N) (hg:j≤ k) :
    ((N:ℝ)-2*j)*((N:ℝ)-2*j-1)*P N k (j+1) =
      P N k j*(((N:ℝ)-2*j)^2-(N-2*(k:ℝ))^2) ∧
    ((N:ℝ)-2*j)*T N k j=(2*(k:ℝ)-N)*P N k j:=by
  have x:(N:ℝ)-2*j=(a:ℝ)+2:=by
    have t:=congrArg (Nat.cast (R:=ℝ)) hl
    rw [Nat.cast_sub he] at t
    push_cast at t
    exact t
  have y:(k:ℝ)-j=(b:ℝ)+1:=by
    have t:=congrArg (Nat.cast (R:=ℝ)) hh
    rw [Nat.cast_sub hg] at t
    push_cast at t
    exact t
  have v:(N:ℝ)-2*k=(a+2:ℝ)-2*(b+1):=by linarith only [x,y]
  have v' : 2*(k:ℝ)-N=2*(b+1)-(a+2):=by linarith only [x,y]
  unfold P T MS.pc MS.qc
  rw [show N-2*(j+1)=a by omega,show k-(j+1)=b by omega,
      show N-1-2*j=a+1 by omega,show k-1-j=b by omega,hl,hh,pow_succ,x,v,v']
  constructor
  · linear_combination (4*4^j/(N.choose k:ℝ))*(splits h).1
  · linear_combination (4^j/(N.choose k:ℝ))*(splits h).2
structure Par (N k:ℕ) where
  h:ℝ
  e:ℝ
  d:ℝ
  hk:4≤ k
  hn:2*k+2≤ N
  hh:0<h
  he:0<e
  nh:(N:ℝ)*h=1
  Scl:h=e^2*(1-d^2)
  bias:e*d=1-2*k*h
namespace Par
variable (A:Par N k)
def arg (j:ℕ):ℝ:=1-2*j*A.h
lemma positive (hj:j≤3):0<A.arg j-A.h:=by
  have h:2*(j:ℝ)+1<N:=by exact_mod_cast (show 2*j+1<N by have:=A.hk;have:=A.hn;omega)
  unfold arg
  linarith only [mul_lt_mul_of_pos_right h A.hh,A.nh]
lemma ratio (hj:j≤3) :
    P N k (j+1)=P N k j*(A.arg j ^ 2-(A.e*A.d)^2) /
      (A.arg j*(A.arg j-A.h)) ∧
    T N k j = -A.e*A.d*(P N k j/A.arg j):=by
  have h0:=A.hk
  have h1:=A.hn
  obtain ⟨a,b⟩:=nextMoment (N:=N) (k:=k) (j:=j)
      (a:=N-2*j-2) (b:=k-j-1) (by omega) (by omega) (by omega) (by omega) (by omega)
  have u:A.arg j=((N:ℝ)-2*j)*A.h:=by unfold arg;linear_combination -A.nh
  have v:A.e*A.d=((N:ℝ)-2*k)*A.h:=by linear_combination A.bias-A.nh
  have v' : -A.e*A.d=(2*(k:ℝ)-N)*A.h:=by linear_combination -v
  have h:=A.positive hj
  have z:0<A.arg j:=by linarith only [h,A.hh]
  constructor
  · rw [eq_div_iff (mul_pos z h).ne',u,v]
    linear_combination A.h^2*a
  · rw [← mul_div_assoc,eq_div_iff z.ne',u,v']
    linear_combination A.h*b
end Par
end MT.PE
end
end

section
section
namespace MT.PE.Par
open Set
variable {N k:ℕ}
def actual (hk:4≤ k) (hn:2*k+2≤ N):Par N k:=
  let h:=1/(N:ℝ)
  let z:=1-2*k*h
  let e:=Real.sqrt (h+z^2)
  have hN:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have hh:0<h:=by unfold h;positivity
  have he:0<e:=Real.sqrt_pos.mpr (by positivity)
  { h:=h,e:=e,d:=z/e,hk:=hk,hn:=hn,hh:=hh,he:=he
    nh:=by unfold h;field_simp
    bias:=mul_div_cancel₀ _ he.ne'
    Scl:=by
      rw [mul_sub,mul_one,div_pow,mul_div_cancel₀ _ (pow_ne_zero 2 he.ne')]
      unfold e
      rw [Real.sq_sqrt (by positivity)]
      ring }
variable (A:Par N k)
lemma square:A.e^2=A.h+(A.e*A.d)^2:=by
  linear_combination -A.Scl
lemma height (hN:50≤ N):A.h≤1/50:=by
  have:(50:ℝ)≤ N:=by exact_mod_cast hN
  linarith only [mul_le_mul_of_nonneg_right this A.hh.le,A.nh]
lemma extent (hk:277*N+2200≤1000*k):A.e*A.d+22*A.h/5≤223/500:=by
  have g:(277:ℝ)*N+2200≤1000*k:=by exact_mod_cast hk
  linarith only [mul_le_mul_of_nonneg_right g A.hh.le,A.nh,A.bias]
lemma positive_bias:2*A.h≤ A.e*A.d:=by
  have g:2*(k:ℝ)+2≤ N:=by exact_mod_cast A.hn
  linarith only [mul_le_mul_of_nonneg_right g A.hh.le,A.nh,A.bias]
lemma vertical:A.d∈Icc (0:ℝ) 1:=by
  have e:=A.he
  have d:0<A.d:=pos_of_mul_pos_right (by linarith only [A.positive_bias,A.hh]) e.le
  have p:0<1-A.d^2:=pos_of_mul_pos_right (by rw [← A.Scl];exact A.hh) (sq_nonneg _)
  exact ⟨d.le,by nlinarith⟩
lemma guard:2*(1-A.d^2)*A.e≤ A.d:=by
  apply le_of_mul_le_mul_right _ A.he
  rw [mul_comm A.d]
  linear_combination A.positive_bias-2*A.Scl
def boundary (A:Par N k) (s r:ℝ):=
  let h:=r/50
  let x:=223/500-22*h/5-s/10
  A.h=h∧A.e=Real.sqrt (x^2+h)∧A.d=x/A.e
lemma covers (hN:50≤ N) (hk:277*N+2200≤1000*k) :
    (A.e∈Icc (0:ℝ) (3/8)∧A.d∈Icc (0:ℝ) 1) ∨
    ∃ s∈Icc (0:ℝ) 1,∃ r∈Icc (0:ℝ) 1,A.boundary s r:=by
  rcases le_or_gt A.e (3/8) with lo|hi
  · exact Or.inl ⟨⟨A.he.le,lo⟩,A.vertical⟩
  have hx:173/500≤ A.e*A.d:=by
    nlinarith only [A.height hN,hi,A.square,A.positive_bias,A.hh]
  right
  refine ⟨10*(223/500-22*A.h/5-A.e*A.d),
    ⟨by linarith only [A.extent hk],by linarith only [hx,A.hh]⟩,
    50*A.h,⟨by linarith only [A.hh],by linarith only [A.height hN]⟩,?_⟩
  unfold boundary
  dsimp only
  rw [show 50*A.h/50=A.h by ring,
      show 223/500-22*A.h/5-10*(223/500-22*A.h/5-A.e*A.d)/10=A.e*A.d by ring,
      add_comm,← A.square,Real.sqrt_sq A.he.le,mul_div_cancel_left₀ _ A.he.ne']
  exact ⟨rfl,rfl,rfl⟩
lemma away {W:ℝ} (hw:9/8≤ W) :
    81*A.h^3≤16*(A.e^2*(A.d*W))^2:=by
  have he:=A.he
  have hh:=A.hh
  have hd:=A.vertical.1
  have mid:(9/4)*A.e*A.h≤ A.e^2*(A.d*W):=by
    have hi:=mul_le_mul hw A.positive_bias (by positivity) (by linarith)
    linarith only [mul_le_mul_of_nonneg_left hi he.le]
  have he2:A.h≤ A.e^2:=by nlinarith only [A.square,sq_nonneg (A.e*A.d)]
  have h2:=pow_le_pow_left₀ (by positivity) mid 2
  linarith only [h2,mul_le_mul_of_nonneg_right he2 (sq_nonneg A.h)]
end MT.PE.Par
end
end

section
section
namespace MT.PE
namespace PolyF
variable (A:PolyF)
private lemma slope (a b d v L m:ℝ) (f:ℝ → ℝ) (hf:DifferentiableAt ℝ f 0) :
    HasDerivAt (fun r=>L*(m+a*r+b*r^2)^2-(v+d*r+r^2*f r))
      (2*L*m*a-d) 0:=by
  have z:=hasDerivAt_id' (0:ℝ)
  have y:=hasDerivAt_pow 2 (0:ℝ)
  have g:=(((((z.const_mul a).const_add m).add (y.const_mul b)).pow 2).const_mul L).sub
    (((z.const_mul d).const_add v).add (y.mul hf.hasDerivAt))
  apply g.congr_deriv
  norm_num
  ring
theorem c_slope (c l L:ℝ) :
    HasDerivAt (fun r=>L*(A.second (c+r) l 1)^2-A.fourth (c+r) l 1)
      (4*L*A.second c l 1*c-A.dc c l) 0:=by
  let f:=fun r=>6*(c^2+A.P*l^2+A.D)+r*(4*c+r)
  have h:=slope (2*c) 1 (A.dc c l) (A.fourth c l 1) L (A.second c l 1) f
    (by unfold f; fun_prop)
  rw [show (fun r=>L*(A.second (c+r) l 1)^2-A.fourth (c+r) l 1) =
      fun r=>L*(A.second c l 1+2*c*r+1*r^2)^2-(A.fourth c l 1+A.dc c l*r+r^2*f r) by
    ext r
    unfold second fourth dc f
    ring]
  exact h.congr_deriv (by ring)
theorem l_slope (c l L:ℝ) :
    HasDerivAt (fun r=>L*(A.second c (l+r) 1)^2-A.fourth c (l+r) 1)
      (4*L*A.second c l 1*A.P*l-A.dl c l) 0:=by
  let f:=fun r=>6*c^2*A.P+12*c*A.D+A.I+A.L*(6*l^2+r*(4*l+r))+
    (3*l+r)*(c*A.C1+A.C0)
  have h:=slope (2*A.P*l) A.P (A.dl c l) (A.fourth c l 1) L (A.second c l 1) f
    (by unfold f; fun_prop)
  rw [show (fun r=>L*(A.second c (l+r) 1)^2-A.fourth c (l+r) 1) =
      fun r=>L*(A.second c l 1+2*A.P*l*r+A.P*r^2)^2-
        (A.fourth c l 1+A.dl c l*r+r^2*f r) by
    ext r
    unfold second fourth dl f
    ring]
  exact h.congr_deriv (by ring)
structure Fixed (A:PolyF) (c l Y:ℝ):Prop where
  c0:A.dc c l=4*Y*c
  l0:A.dl c l=4*Y*A.P*l
  y0:A.dy c l=4*Y*A.D
theorem Fixed.value {A:PolyF} {c l Y:ℝ} (T:A.Fixed c l Y) :
    A.fourth c l 1=Y*A.second c l 1:=by
  have h:=A.euler c l
  rw [T.c0,T.l0,T.y0] at h
  unfold second
  linear_combination h/4
end PolyF
namespace Base
open _root_.MT.PE.PolyF
variable (P:Base) {N k:ℕ} (hk:k≤ N)
def coeff (N k:ℕ):=PolyF.axis N k P.h P.b P.z
include hk in
lemma en :
    energy N k P.h P.b P.center=(P.coeff N k).second P.c P.l 1:=
  model_second (MT.P N k) (T N k) (p0 hk) _ _ _ _ _ _
include hk in
lemma c_slope (L:ℝ) :
    P.slope N k L (1,0,0,0) =
      4*L*(P.coeff N k).second P.c P.l 1*P.c-(P.coeff N k).dc P.c P.l:=by
  let f:ℝ → Quad:=fun r=>(P.c+r,P.l,1,P.z)
  have h:HasDerivAt f (1,0,0,0) 0:=((hasDerivAt_id' (0:ℝ)).const_add P.c).prodMk
    (hasDerivAt_const 0 (P.l,(1:ℝ),P.z))
  have e:=path (Chart.axis N k L) P.h P.b h (show P.center=f 0 by simp [center,f])
  apply e.unique
  simp only [f,point,PolyF.gap hk]
  exact (P.coeff N k).c_slope P.c P.l L
include hk in
lemma l_slope (L:ℝ) :
    P.slope N k L (0,1,0,0) =
      4*L*(P.coeff N k).second P.c P.l 1*(P.coeff N k).P*P.l-(P.coeff N k).dl P.c P.l:=by
  let f:ℝ → Quad:=fun r=>(P.c,P.l+r,1,P.z)
  have h:HasDerivAt f (0,1,0,0) 0:=(hasDerivAt_const 0 P.c).prodMk
    (((hasDerivAt_id' (0:ℝ)).const_add P.l).prodMk (hasDerivAt_const 0 ((1:ℝ),P.z)))
  have e:=path (Chart.axis N k L) P.h P.b h (show P.center=f 0 by simp [center,f])
  apply e.unique
  simp only [f,point,PolyF.gap hk]
  exact (P.coeff N k).l_slope P.c P.l L
include hk in
theorem fixed {Q Y L:ℝ} (h:(P.coeff N k).Fixed P.c P.l Y)
    (hl:L*(P.coeff N k).second P.c P.l 1=Y)
    (hz:P.slope N k L (0,0,0,1)=Q*(1-2*P.h)) :
    P.Critical N k L Q:=by
  refine ⟨?_,?_,?_,hz⟩
  · unfold point center
    simp only [PolyF.gap hk]
    change L*(P.coeff N k).second P.c P.l 1^2-(P.coeff N k).fourth P.c P.l 1=0
    rw [h.value,← hl]
    ring
  · rw [P.c_slope hk,h.c0,← hl]
    ring
  · rw [P.l_slope hk,h.l0,← hl]
    ring
end Base
end MT.PE
end
end

section
section
namespace MT.PE
structure Regular where
  P:ℝ
  D:ℝ
  F:ℝ
  I:ℝ
  L:ℝ
  K:ℝ
  C1:ℝ
  C0:ℝ
  B1:ℝ
  B0:ℝ
  p:ℝ
  d:ℝ
  f:ℝ
  i:ℝ
  k:ℝ
namespace Regular
variable (J:Regular) (e d w c v:ℝ)
structure Law (J:Regular) (e:ℝ):Prop where
  hp:J.P=1+e^2*J.p
  hd:J.D=2+e^2*J.d
  hf:J.F=32+e^2*J.f
  hi:J.I=60+e^2*J.i
  hk:J.K=60+e^2*J.k
  hn:J.D≠0
def poly:PolyF:=
  ⟨J.P,J.D,J.F,J.I,J.L,J.K,e^3*d*w*J.C1,e^3*d*w*J.C0,e^3*d*w*J.B1,e^3*d*w*J.B0⟩
def residue:=
  3*c*(J.f-16*J.d)+4*(J.k-30*J.d)+v^2*(12*c*J.D+2*J.I)+
    e^2*w*d*v*(2*c*J.B1+3*J.B0+e^2*v^2*J.C0)
def V:=J.residue e d w c v/(4*J.D)
def Y:=3*c^2+12*c+30+e^2*J.V e d w c v
def m:=c^2+J.D+J.P*e^2*v^2
def first:=
  c^3+3*c*(J.D+e^2*J.P*v^2)+3*J.D*e^2*v^2+J.F/4+
    e^4*w*d*v*(J.B1+e^2*v^2*J.C1)/4-J.Y e d w c v*c
def second:=
  v*(6*c*(J.d-2*J.p)+(J.i-60*J.p)/2+J.L*v^2-J.P*J.V e d w c v)+
    w*d*(c*J.B1+J.B0+3*e^2*v^2*(c*J.C1+J.C0))/4
lemma energy_eq :
    (J.poly e d w).second c (e*v) 1=J.m e c v:=by
  dsimp [m,PolyF.second,poly]
  ring
lemma first_eq :
    (J.poly e d w).dc c (e*v)=4*J.Y e d w c v*c+4*J.first e d w c v:=by
  dsimp [PolyF.dc,poly,first]
  ring
lemma second_eq (h:J.Law e) :
    (J.poly e d w).dl c (e*v) =
      4*J.Y e d w c v*J.P*(e*v)+4*e^3*J.second e d w c v:=by
  dsimp [PolyF.dl,poly,second,Y]
  linear_combination 24*e*c*v*h.hd+2*e*v*h.hi-(48*e*c*v+120*e*v)*h.hp
lemma third_eq (h:J.Law e) :
    (J.poly e d w).dy c (e*v)=4*J.Y e d w c v*J.D:=by
  have hv:4*J.D*J.V e d w c v=J.residue e d w c v:=by
    rw [V,mul_div_cancel₀ _ (mul_ne_zero (by norm_num) h.hn)]
  unfold residue at hv
  dsimp [PolyF.dy,poly,Y]
  linear_combination 3*c*h.hf+4*h.hk-(48*c+120)*h.hd-e^2*hv
theorem fixed (h:J.Law e)
    (ha:J.first e d w c v=0) (hb:J.second e d w c v=0) :
    (J.poly e d w).Fixed c (e*v) (J.Y e d w c v):=by
  refine ⟨?_,?_,J.third_eq _ _ _ _ _ h⟩
  · rw [first_eq,ha,mul_zero,add_zero]
  · rw [second_eq _ _ _ _ _ _ h,hb,mul_zero,add_zero]
    rfl
end Regular
end MT.PE
end
end

section
section
namespace MT.PE
namespace PolyF
structure Rate (f:ℝ → PolyF) (z:ℝ) (A:PolyF):Prop where
  P:HasDerivAt (fun r=>(f r).P) A.P z
  D:HasDerivAt (fun r=>(f r).D) A.D z
  F:HasDerivAt (fun r=>(f r).F) A.F z
  I:HasDerivAt (fun r=>(f r).I) A.I z
  L:HasDerivAt (fun r=>(f r).L) A.L z
  K:HasDerivAt (fun r=>(f r).K) A.K z
  C1:HasDerivAt (fun r=>(f r).C1) A.C1 z
  C0:HasDerivAt (fun r=>(f r).C0) A.C0 z
  B1:HasDerivAt (fun r=>(f r).B1) A.B1 z
  B0:HasDerivAt (fun r=>(f r).B0) A.B0 z
variable {f:ℝ → PolyF} {z:ℝ} {A:PolyF} (c l:ℝ)
theorem Rate.de (h:Rate f z A) :
    HasDerivAt (fun r=>(f r).second c l 1) (A.P*l^2+A.D) z:=by
  have d:=((h.P.mul_const (l^2)).const_add (c^2)).add (h.D.mul_const ((1:ℝ)^2))
  exact d.congr_deriv (by ring)
theorem Rate.df (h:Rate f z A) :
    HasDerivAt (fun r=>(f r).fourth c l 1) (A.fourth c l 1-c^4) z:=by
  have a:=((((h.P.mul_const (l^2)).add (h.D.mul_const ((1:ℝ)^2))).const_mul
    (6*c^2)).const_add (c^4)).add (((h.D.const_mul (12*c)).mul_const (l^2)).mul_const 1)
  have b:=((a.add ((h.F.mul_const c).mul_const ((1:ℝ)^3))).add
    ((h.I.mul_const (l^2)).mul_const ((1:ℝ)^2))).add (h.L.mul_const (l^4))
  have g:=((b.add (h.K.mul_const ((1:ℝ)^4))).add
    (((h.C1.const_mul c).add (h.C0.const_mul 1)).const_mul (l^3))).add
      (((h.B1.const_mul c).add (h.B0.const_mul 1)).const_mul (l*(1:ℝ)^2))
  exact g.congr_deriv (by unfold fourth;ring)
theorem Rate.gap (h:Rate f z A) (L:ℝ) :
    HasDerivAt (fun r=>L*((f r).second c l 1)^2-(f r).fourth c l 1)
      (2*L*(f z).second c l 1*(A.P*l^2+A.D)-(A.fourth c l 1-c^4)) z:=by
  have e:=(((h.de c l).pow 2).const_mul L).sub (h.df c l)
  apply e.congr_deriv
  norm_num
  ring
end PolyF
namespace Base
variable (P:Base) {N k:ℕ}
theorem z_slope (hk:k≤ N) (L:ℝ) {T:PolyF}
    (h:PolyF.Rate (PolyF.axis N k P.h P.b) P.z T) :
    P.slope N k L (0,0,0,1) =
      2*L*(P.coeff N k).second P.c P.l 1*(T.P*P.l^2+T.D)-(T.fourth P.c P.l 1-P.c^4):=by
  let f:ℝ → Quad:=fun r=>(P.c,P.l,1,r)
  have hf:HasDerivAt f (0,0,0,1) P.z:=(hasDerivAt_const P.z P.c).prodMk
    ((hasDerivAt_const P.z P.l).prodMk ((hasDerivAt_const P.z 1).prodMk (hasDerivAt_id' P.z)))
  have e:=path (Chart.axis N k L) P.h P.b hf (show P.center=f P.z from rfl)
  apply e.unique
  simp only [f,point,PolyF.gap hk]
  exact h.gap P.c P.l L
end Base
end MT.PE
end
end

section
section
namespace MT.PE
structure Turn where
  D:ℝ
  F:ℝ
  I:ℝ
  L:ℝ
  K:ℝ
  C0:ℝ
  B1:ℝ
  B0:ℝ
namespace Turn
variable (R:Turn) (J:Regular) (e d w h δ ξ c v:ℝ)
def dot:PolyF:=
  let a:=(1-2*h)*e^2*δ
  let b:=(1-2*h)*e*δ
  ⟨0,a*R.D,a*R.F,a*R.I,a*R.L,a*R.K,
    b*ξ*J.C1,b*(ξ*J.C0+e^4*d*w*R.C0),
    b*(ξ*J.B1+e^4*d*w*R.B1),b*(ξ*J.B0+e^4*d*w*R.B0)⟩
def gradient:=
  (6*c^2+12*c*e^2*v^2-2*J.Y e d w c v)*R.D+c*R.F+
  R.I*e^2*v^2+R.L*e^4*v^4+R.K+
  v*ξ*(c*J.B1+J.B0+e^2*v^2*(c*J.C1+J.C0))+
  e^4*d*w*v*(c*R.B1+R.B0+e^2*v^2*R.C0)
theorem formula :
    let T:=R.dot J e d w h δ ξ
    2*J.Y e d w c v*(T.P*(e*v)^2+T.D)-(T.fourth c (e*v) 1-c^4) =
      (-e^2*δ*R.gradient J e d w ξ c v)*(1-2*h):=by
  dsimp [gradient,dot,PolyF.fourth]
  ring
end Turn
namespace Base
structure Input (P:Base) (N k:ℕ) where
  e:ℝ
  d:ℝ
  w:ℝ
  v:ℝ
  δ:ℝ
  ξ:ℝ
  J:Regular
  R:Turn
  amplitude:P.l=e*v
  law:J.Law e
  table:P.coeff N k=J.poly e d w
  rates:PolyF.Rate (PolyF.axis N k P.h P.b) P.z (R.dot J e d w P.h δ ξ)
namespace Input
variable {P:Base} {N k:ℕ} (A:P.Input N k)
def L:=A.J.Y A.e A.d A.w P.c A.v/A.J.m A.e P.c A.v
def Q:= -A.e^2*A.δ*A.R.gradient A.J A.e A.d A.w A.ξ P.c A.v
def Root:=A.J.first A.e A.d A.w P.c A.v=0∧A.J.second A.e A.d A.w P.c A.v=0
lemma l_eq (hk:k≤ N) :
    A.L*(P.coeff N k).second P.c P.l 1=A.J.Y A.e A.d A.w P.c A.v:=by
  have e:=P.energy_pos hk
  rw [P.en hk,A.table,A.amplitude,Regular.energy_eq] at e
  rw [L,A.table,A.amplitude,Regular.energy_eq,div_mul_cancel₀ _ e.ne']
theorem critical (hk:k≤ N) (h:A.Root):P.Critical N k A.L A.Q:=by
  refine P.fixed hk ?_ (A.l_eq hk) ?_
  · rw [A.table,A.amplitude]
    exact A.J.fixed _ _ _ _ _ A.law h.1 h.2
  · rw [P.z_slope hk A.L A.rates,mul_assoc 2 A.L _,A.l_eq hk,A.amplitude]
    exact A.R.formula A.J A.e A.d A.w P.h A.δ A.ξ P.c A.v
theorem ratio_critical (hk:k≤ N) (h:A.Root) :
    P.Critical N k (ratio N k P.h P.b P.center) A.Q:=by
  rw [(A.critical hk h).ratio_at hk]
  exact A.critical hk h
end Input
end Base
end MT.PE
end
end

section
section
namespace MT.PE
structure Cell where
  p:ℝ
  o:ℝ
  r:ℝ
  z:ℝ
namespace Cell
def constant (a:ℝ):Cell:=⟨a,a,0,0⟩
instance:Add Cell:=⟨fun a b=>⟨a.p+b.p,a.o+b.o,a.r+b.r,a.z+b.z⟩⟩
instance:Sub Cell:=⟨fun a b=>⟨a.p-b.p,a.o-b.o,a.r-b.r,a.z-b.z⟩⟩
instance:Mul Cell:=⟨fun a b=>⟨a.p*b.p,a.o*b.o,a.r*b.p+a.o*b.r,a.z*b.p+a.p*b.z⟩⟩
instance (n:ℕ):OfNat Cell n:=⟨constant n⟩
def inv1 (a:Cell):=Cell.mk (1/a.p) 1 (-a.r/a.p) (-a.z/a.p^2)
structure OK (a:Cell) (e m x:ℝ) (f:ℝ → ℝ):Prop where
  value:a.p=f x
  split:a.p=a.o+e^2*a.r
  rate:HasDerivAt f (m*a.z) x
namespace OK
variable {e m x:ℝ} {a b:Cell} {f g:ℝ → ℝ}
lemma const (e m x u:ℝ):OK (constant u) e m x (fun _=>u):=by
  exact ⟨rfl,by dsimp [constant];ring,(hasDerivAt_const _ _).congr_deriv (by dsimp [constant];ring)⟩
lemma add (A:OK a e m x f) (B:OK b e m x g) :
    OK (a+b) e m x (fun t=>f t+g t):=by
  refine ⟨congrArg₂ (·+·) A.value B.value,?_,(A.rate.add B.rate).congr_deriv ?_⟩
  · change a.p+b.p=a.o+b.o+e^2*(a.r+b.r)
    linear_combination A.split+B.split
  · change m*a.z+m*b.z=m*(a.z+b.z)
    ring
lemma sub (A:OK a e m x f) (B:OK b e m x g) :
    OK (a-b) e m x (fun t=>f t-g t):=by
  refine ⟨congrArg₂ (·-·) A.value B.value,?_,(A.rate.sub B.rate).congr_deriv ?_⟩
  · change a.p-b.p=a.o-b.o+e^2*(a.r-b.r)
    linear_combination A.split-B.split
  · change m*a.z-m*b.z=m*(a.z-b.z)
    ring
lemma mul (A:OK a e m x f) (B:OK b e m x g) :
    OK (a*b) e m x (fun t=>f t*g t):=by
  refine ⟨congrArg₂ (·*·) A.value B.value,?_,(A.rate.mul B.rate).congr_deriv ?_⟩
  · change a.p*b.p=a.o*b.o+e^2*(a.r*b.p+a.o*b.r)
    linear_combination b.p*A.split+a.o*B.split
  · change m*a.z*g x+f x*(m*b.z)=m*(a.z*b.p+a.p*b.z)
    rw [A.value,B.value]
    ring
lemma inv (A:OK a e m x f) (hn:a.p≠0) (ho:a.o=1) :
    OK a.inv1 e m x (fun t=>1/f t):=by
  have hp:f x≠0:=A.value ▸ hn
  refine ⟨congrArg (1/·) A.value,?_,((hasDerivAt_const x (1:ℝ)).div A.rate hp).congr_deriv ?_⟩
  · dsimp [inv1]
    field_simp
    linear_combination -A.split-ho
  · dsimp [inv1]
    rw [A.value]
    ring
lemma Scl (t:ℝ) (A:OK a e m x f) :
    OK (constant t*a) e m x (fun x=>t*f x):=
  (const e m x t).mul A
lemma sq (A:OK a e m x f) :
    OK (a*a) e m x (fun t=>f t^2):=by
  simp only [pow_two]
  exact A.mul A
end OK
end Cell
end MT.PE
end
end

section
section
namespace MT.PE
variable {N k:ℕ}
namespace Par
variable (A:Par N k)
def hCell:Cell:=⟨A.h,0,1-A.d^2,0⟩
def biasCell:Cell:=⟨(A.e*A.d)^2,0,A.d^2,0⟩
def argCell (j:ℕ):=Cell.constant 1-Cell.constant (2*j)*A.hCell
def pCell (A:Par N k):ℕ → Cell
  | 0 => Cell.constant 1
  | j+1 =>
    let a:=A.argCell j
    pCell A j*(a*a-A.biasCell)*(a*(a-A.hCell)).inv1
def qNum (j:ℕ):=(A.pCell j).p/A.arg j
lemma h_ok (m x:ℝ):A.hCell.OK A.e m x (fun _=>A.h):=by
  refine ⟨rfl,?_,?_⟩
  · dsimp [hCell]
    rw [zero_add,A.Scl]
  · simpa [hCell] using hasDerivAt_const x A.h
lemma bias_ok (m x:ℝ):A.biasCell.OK A.e m x (fun _=>(A.e*A.d)^2):=by
  refine ⟨rfl,?_,?_⟩
  · dsimp [biasCell]
    ring
  · simpa [biasCell] using hasDerivAt_const x ((A.e*A.d)^2)
lemma arg_ok (j:ℕ) (m x:ℝ) :
    (A.argCell j).OK A.e m x (fun _=>A.arg j):=
  (Cell.OK.const A.e m x 1).sub ((A.h_ok m x).Scl (2*j))
lemma p_ok {j:ℕ} (hj:j≤4) (m x:ℝ) :
    (A.pCell j).OK A.e m x (fun _=>P N k j):=by
  induction j with
  | zero =>
      rw [PolyF.p0 (by have:=A.hn;omega:k≤ N)]
      exact Cell.OK.const A.e m x 1
  | succ j ih =>
      have hi:j≤3:=by omega
      have h0:=A.positive hi
      have h1:0<A.arg j:=by linarith only [h0,A.hh]
      have ha:=A.arg_ok j m x
      have D:=ha.mul (ha.sub (A.h_ok m x))
      have hi0:(A.argCell j*(A.argCell j-A.hCell)).p≠0:=by
        rw [D.value]
        exact (mul_pos h1 h0).ne'
      have hi1:(A.argCell j*(A.argCell j-A.hCell)).o=1:=by
        change (1-2*(j:ℝ)*0)*((1-2*(j:ℝ)*0)-0)=1
        ring
      rw [(A.ratio hi).1,pow_two (A.arg j),div_eq_mul_one_div]
      exact ((ih (by omega)).mul ((ha.mul ha).sub (A.bias_ok m x))).mul (D.inv hi0 hi1)
lemma p_at {j:ℕ} (hj:j≤4):(A.pCell j).p=P N k j:=
  (A.p_ok hj 0 0).value
lemma q_at {j:ℕ} (hj:j≤3):T N k j = -A.e*A.d*A.qNum j:=by
  rw [qNum,A.p_at (by omega),(A.ratio hj).2]
lemma p_base (j:ℕ):(A.pCell j).o=1:=by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (A.pCell j).o*((1-2*(j:ℝ)*0)*(1-2*(j:ℝ)*0)-0)*1=1
    rw [ih]
    ring
end Par
end MT.PE
end
end

section
section
namespace MT.PE
variable {N k:ℕ}
structure Spot (A:Par N k) where
  central:Bool
  W:ℝ
namespace Spot
variable {A:Par N k} (X:Spot A)
def δ:=if X.central then A.d else 1
def ξ:=if X.central then (1:ℝ) else A.d
def w:=X.δ*X.W
def z:=A.e^2*X.w/(1-2*A.h)
def Scl:=(1-2*A.h)*A.e^2*X.δ
def z2:Cell:=
  ⟨X.z^2,0,A.e^2*X.w^2/(1-2*A.h)^2,2*X.W/(1-2*A.h)^2⟩
lemma orient:X.δ*X.ξ=A.d:=by cases c:X.central <;> simp [δ,ξ,c]
lemma safe (A:Par N k):0<1-2*A.h:=by
  have g:=A.positive (j:=1) (by decide)
  simp only [Par.arg,Nat.cast_one,mul_one] at g
  linarith only [g,A.hh]
def b (A:Par N k):=A.h/(1-A.h)
def beta (A:Par N k):=(1-A.h)/(1-2*A.h)
def B (A:Par N k):=A.hCell*(Cell.constant 1-A.hCell).inv1
lemma b_ok:(B A).OK A.e X.Scl X.z (fun _=>b A):=by
  have c:=Cell.OK.const A.e X.Scl X.z 1
  have u:=A.h_ok X.Scl X.z
  have g:=c.sub u
  have e:(Cell.constant 1-A.hCell).p≠0:=by
    rw [g.value]
    linarith only [safe A]
  have s:(Cell.constant 1-A.hCell).o=1:=by change (1:ℝ)-0=1;ring
  rw [b,div_eq_mul_one_div]
  exact u.mul (g.inv e s)
lemma z_ok:X.z2.OK A.e X.Scl X.z (fun r=>r^2):=by
  have hh:=safe A
  refine ⟨rfl,?_,(hasDerivAt_pow 2 X.z).congr_deriv ?_⟩
  · dsimp [z2,z]
    rw [div_pow]
    ring
  · dsimp [z2,z,Scl,w]
    norm_num
    field_simp
def e:=Cell.constant 1-B A-(Cell.constant 1-Cell.constant 2*A.hCell)*X.z2
def a:=B A-A.hCell*X.z2
def g0:=Cell.constant 1-Cell.constant 2*B A-(Cell.constant 2-Cell.constant 3*A.hCell)*X.z2
def u0:=(Cell.constant 1-Cell.constant 2*(A.hCell*A.hCell))*X.z2+Cell.constant 2*A.hCell*B A
def qq:=(Cell.constant 1-A.hCell)*(Cell.constant 1-A.hCell)*X.z2
def tq:=(Cell.constant 1-Cell.constant 2*A.hCell)*(Cell.constant 1-A.hCell)*X.z2
def tt:=(Cell.constant 1-Cell.constant 2*A.hCell)*(Cell.constant 1-Cell.constant 2*A.hCell)*X.z2
def d0:=X.e*A.hCell*B A+Cell.constant 2*X.a*X.qq
lemma h0:A.hCell.OK A.e X.Scl X.z (fun _=>A.h):=A.h_ok _ _
lemma p0 {j:ℕ} (h:j≤4) :
    (A.pCell j).OK A.e X.Scl X.z (fun _=>P N k j):=A.p_ok h _ _
lemma con (n:ℝ):(Cell.constant n).OK A.e X.Scl X.z (fun _=>n):=
  Cell.OK.const _ _ _ n
lemma e_ok:X.e.OK A.e X.Scl X.z (E A.h (b A)):=
  ((X.con 1).sub X.b_ok).sub (((X.con 1).sub (X.h0.Scl 2)).mul X.z_ok)
lemma a_ok:X.a.OK A.e X.Scl X.z (PE.A A.h (b A)):=
  X.b_ok.sub (X.h0.mul X.z_ok)
lemma g_ok:X.g0.OK A.e X.Scl X.z (g A.h (b A)):=
  ((X.con 1).sub (X.b_ok.Scl 2)).sub (((X.con 2).sub (X.h0.Scl 3)).mul X.z_ok)
lemma u_ok:X.u0.OK A.e X.Scl X.z (u A.h (b A)):=
  (((X.con 1).sub (X.h0.sq.Scl 2)).mul X.z_ok).add
    ((X.h0.Scl 2).mul X.b_ok)
lemma qq_ok:X.qq.OK A.e X.Scl X.z (fun r=>(q A.h r)^2):=by
  have v:=((X.con 1).sub X.h0).mul ((X.con 1).sub X.h0)
  have T:=v.mul X.z_ok
  rw [show (fun r=>(q A.h r)^2)=fun r=>(1-A.h)*(1-A.h)*r^2 by
    ext r;unfold q;ring]
  exact T
lemma tq_ok:X.tq.OK A.e X.Scl X.z (fun r=>t A.h r*q A.h r):=by
  have v:=((X.con 1).sub (X.h0.Scl 2)).mul ((X.con 1).sub X.h0)
  rw [show (fun r=>t A.h r*q A.h r)=fun r=>(1-2*A.h)*(1-A.h)*r^2 by
    ext r;unfold q t;ring]
  exact v.mul X.z_ok
lemma tt_ok:X.tt.OK A.e X.Scl X.z (fun r=>(t A.h r)^2):=by
  have v:=((X.con 1).sub (X.h0.Scl 2)).mul ((X.con 1).sub (X.h0.Scl 2))
  rw [show (fun r=>(t A.h r)^2)=fun r=>(1-2*A.h)*(1-2*A.h)*r^2 by
    ext r;unfold t;ring]
  exact v.mul X.z_ok
lemma d_ok:X.d0.OK A.e X.Scl X.z (D A.h (b A)):=
  ((X.e_ok.mul X.h0).mul X.b_ok).add ((X.a_ok.Scl 2).mul X.qq_ok)
end Spot
end MT.PE
end
end

section
section
namespace MT.PE
namespace Cell
lemma oadd (a b:Cell):(a+b).o=a.o+b.o:=rfl
lemma osub (a b:Cell):(a-b).o=a.o-b.o:=rfl
lemma omul (a b:Cell):(a*b).o=a.o*b.o:=rfl
lemma oinv (a:Cell):a.inv1.o=1:=rfl
lemma oconst (t:ℝ):(constant t).o=t:=rfl
end Cell
namespace Spot
open Cell
variable {N k:ℕ} {A:Par N k} (X:Spot A)
def value (A:Par N k):=PolyF.axis N k A.h (b A)
def D2:=(((constant 2)*(A.pCell 2))*X.e)
lemma d2:X.D2.OK A.e X.Scl X.z (fun r=>(value A r).D):=
  (((X.con 2).mul (X.p0 (j:=2) (by decide))).mul X.e_ok)
def F3:=(((constant 32)*X.e)*(((A.pCell 3)*X.g0)+(((constant 2)*((A.pCell 2)-(A.pCell 3)))*X.u0)))
lemma f3:X.F3.OK A.e X.Scl X.z (fun r=>(value A r).F):=
  (((X.con 32).mul X.e_ok).mul (((X.p0 (j:=3) (by decide)).mul X.g_ok).add (((X.con 2).mul ((X.p0 (j:=2) (by decide)).sub (X.p0 (j:=3) (by decide)))).mul X.u_ok)))
def I2:=(X.e*(((((constant 12)*(A.pCell 3))+(((constant 48)*(A.pCell 3))*X.e))+(((constant 24)*(((constant 4)*(A.pCell 2))-((constant 6)*(A.pCell 3))))*(A.hCell+X.tq)))+(((constant 96)*((A.pCell 2)-(A.pCell 3)))*((A.hCell+X.tq)-(A.hCell*X.e)))))
lemma i2:X.I2.OK A.e X.Scl X.z (fun r=>(value A r).I):=
  (X.e_ok.mul (((((X.con 12).mul (X.p0 (j:=3) (by decide))).add (((X.con 48).mul (X.p0 (j:=3) (by decide))).mul X.e_ok)).add (((X.con 24).mul (((X.con 4).mul (X.p0 (j:=2) (by decide))).sub ((X.con 6).mul (X.p0 (j:=3) (by decide))))).mul (X.h0.add X.tq_ok))).add (((X.con 96).mul ((X.p0 (j:=2) (by decide)).sub (X.p0 (j:=3) (by decide)))).mul ((X.h0.add X.tq_ok).sub (X.h0.mul X.e_ok)))))
def L4:=(((constant 3)*(A.pCell 2))+((((constant 4)*(A.pCell 1))-((constant 6)*(A.pCell 2)))*(A.hCell+X.tt)))
lemma l4:X.L4.OK A.e X.Scl X.z (fun r=>(value A r).L):=
  (((X.con 3).mul (X.p0 (j:=2) (by decide))).add ((((X.con 4).mul (X.p0 (j:=1) (by decide))).sub ((X.con 6).mul (X.p0 (j:=2) (by decide)))).mul (X.h0.add X.tt_ok)))
def K0:=(X.e*(((((((constant 12)*(A.pCell 4))*X.e)+(((constant 48)*(A.pCell 4))*(((X.g0*X.g0)+(X.e*(A.hCell+X.qq)))+X.d0)))+((((constant 48)*(((constant 4)*(A.pCell 3))-((constant 6)*(A.pCell 4))))*X.e)*(A.hCell+X.qq)))+(((constant 8)*((((constant 16)*(A.pCell 2))-((constant 48)*(A.pCell 3)))+((constant 36)*(A.pCell 4))))*((X.u0*X.u0)+X.d0)))+(((constant 384)*((A.pCell 3)-(A.pCell 4)))*((X.g0*X.u0)-X.d0))))
lemma k0:X.K0.OK A.e X.Scl X.z (fun r=>(value A r).K):=
  (X.e_ok.mul (((((((X.con 12).mul (X.p0 (j:=4) (by decide))).mul X.e_ok).add (((X.con 48).mul (X.p0 (j:=4) (by decide))).mul (((X.g_ok.sq).add (X.e_ok.mul (X.h0.add X.qq_ok))).add X.d_ok))).add ((((X.con 48).mul (((X.con 4).mul (X.p0 (j:=3) (by decide))).sub ((X.con 6).mul (X.p0 (j:=4) (by decide))))).mul X.e_ok).mul (X.h0.add X.qq_ok))).add (((X.con 8).mul ((((X.con 16).mul (X.p0 (j:=2) (by decide))).sub ((X.con 48).mul (X.p0 (j:=3) (by decide)))).add ((X.con 36).mul (X.p0 (j:=4) (by decide))))).mul ((X.u_ok.sq).add X.d_ok))).add (((X.con 384).mul ((X.p0 (j:=3) (by decide)).sub (X.p0 (j:=4) (by decide)))).mul ((X.g_ok.mul X.u_ok).sub X.d_ok))))
lemma origins :
    X.D2.o=2∧X.F3.o=32∧X.I2.o=60∧X.L4.o=3∧X.K0.o=60:=by
  norm_num [D2,F3,I2,L4,K0,e,a,g0,u0,tq,qq,tt,d0,B,Cell.oadd,Cell.osub,Cell.omul,
    Cell.oinv,Cell.oconst,Par.p_base,Par.hCell,z2]
end Spot
end MT.PE
end
end

section
section
namespace MT.PE.Spot
open Cell
variable {N k:ℕ} {A:Par N k} (X:Spot A)
lemma at_z:t A.h X.z=A.e^2*X.w:=by
  unfold t z
  rw [mul_div_cancel₀ _ (safe A).ne']
lemma shape_beta (z:ℝ):q A.h z=t A.h z*beta A:=by
  unfold q t beta
  rw [mul_comm (1-2*A.h) z,mul_assoc,mul_div_cancel₀ _ (safe A).ne',mul_comm]
def Composed (a:Cell) (f:ℝ → ℝ):=
  f X.z=A.e^3*A.d*X.w*a.p ∧
  HasDerivAt f ((1-2*A.h)*A.e*X.δ*(X.ξ*a.p+A.e^4*A.d*X.w*a.z)) X.z
lemma from_cell {a:Cell} {f g:ℝ → ℝ} (h:a.OK A.e X.Scl X.z f)
    (he: ∀ x,g x=A.e*A.d*t A.h x*f x):X.Composed a g:=by
  constructor
  · rw [he,X.at_z,← h.value]
    ring
  · have ht:=((hasDerivAt_id' X.z).const_mul (1-2*A.h)).const_mul (A.e*A.d)
    rw [show g=(fun x=>A.e*A.d*t A.h x*f x) by ext x; exact he x]
    apply (ht.mul h.rate).congr_deriv
    change A.e*A.d*((1-2*A.h)*1)*f X.z+A.e*A.d*t A.h X.z*(X.Scl*a.z)=_
    rw [← h.value,X.at_z]
    unfold Scl
    linear_combination -(1-2*A.h)*A.e*a.p*X.orient
def C1 (A:Par N k):=constant (8*A.qNum 1)
def C0:=constant (48*A.qNum 2)*X.e
def B1:=constant (96*beta A*A.qNum 2)*X.e
def B0:=constant (beta A)*X.e*(
  constant (192*A.qNum 3)*(X.e+X.g0-X.a)-
  constant (32*(12*A.qNum 3-8*A.qNum 2))*(X.u0+X.a))
def param (A:Par N k):=PolyF.axis N k A.h (b A)
lemma c1:X.Composed (C1 A) (fun z=>(param A z).C1):=by
  apply X.from_cell (X.con (8*A.qNum 1))
  intro z
  dsimp [param,PolyF.axis,PolyF.ofRow,PolyF.ofTerms]
  rw [A.q_at (j:=1) (by decide)]
  ring
lemma c0:X.Composed X.C0 (fun z=>(param A z).C0):=by
  apply X.from_cell (X.e_ok.Scl (48*A.qNum 2))
  intro z
  dsimp [param,PolyF.axis,PolyF.ofRow,PolyF.ofTerms]
  rw [A.q_at (j:=2) (by decide)]
  ring
lemma b1:X.Composed X.B1 (fun z=>(param A z).B1):=by
  apply X.from_cell (X.e_ok.Scl (96*beta A*A.qNum 2))
  intro z
  dsimp [param,PolyF.axis,PolyF.ofRow,PolyF.ofTerms]
  rw [A.q_at (j:=2) (by decide),shape_beta (A:=A)]
  ring
lemma b0:X.Composed X.B0 (fun z=>(param A z).B0):=by
  have a:=((X.e_ok.add X.g_ok).sub X.a_ok).Scl (192*A.qNum 3)
  have b:=(X.u_ok.add X.a_ok).Scl (32*(12*A.qNum 3-8*A.qNum 2))
  apply X.from_cell ((X.e_ok.Scl (beta A)).mul (a.sub b))
  intro z
  dsimp [param,PolyF.axis,PolyF.ofRow,PolyF.ofTerms]
  rw [A.q_at (j:=2) (by decide),A.q_at (j:=3) (by decide),shape_beta (A:=A)]
  ring
end MT.PE.Spot
end
end

section
section
namespace MT.PE.Spot
variable {N k:ℕ} {A:Par N k} (X:Spot A)
def coeff:Regular:=
  ⟨(A.pCell 1).p,X.D2.p,X.F3.p,X.I2.p,X.L4.p,X.K0.p,
    (C1 A).p,X.C0.p,X.B1.p,X.B0.p,
    (A.pCell 1).r,X.D2.r,X.F3.r,X.I2.r,X.K0.r⟩
def shift:Turn:=
  ⟨X.D2.z,X.F3.z,X.I2.z,X.L4.z,X.K0.z,X.C0.z,X.B1.z,X.B0.z⟩
lemma law (he:0<X.e.p):X.coeff.Law A.e:=by
  obtain ⟨a,b,c,_,d⟩:=X.origins
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have h:=(X.p0 (j:=1) (by decide)).split
    rw [A.p_base] at h
    exact h
  · have h:=X.d2.split
    rw [a] at h
    exact h
  · have h:=X.f3.split
    rw [b] at h
    exact h
  · have h:=X.i2.split
    rw [c] at h
    exact h
  · have h:=X.k0.split
    rw [d] at h
    exact h
  · have h1:=A.hn
    have h0:0<P N k 2:=by
      have ht:=Nat.cast_pos (α:=ℝ) |>.mpr (Nat.choose_pos (show k≤ N by omega))
      have hu:=Nat.cast_pos (α:=ℝ) |>.mpr
        (Nat.choose_pos (show k-2≤ N-2*2 by omega))
      unfold P MS.pc
      positivity
    change 2*(A.pCell 2).p*X.e.p≠0
    rw [A.p_at (by decide)]
    positivity
theorem table :
    value A X.z=X.coeff.poly A.e A.d X.w:=by
  have e0:(value A X.z).P=(A.pCell 1).p:=(A.p_at (by decide)).symm
  have e1:(value A X.z).D=X.D2.p:=X.d2.value.symm
  have e2:(value A X.z).F=X.F3.p:=X.f3.value.symm
  have e3:(value A X.z).I=X.I2.p:=X.i2.value.symm
  have e4:(value A X.z).L=X.L4.p:=X.l4.value.symm
  have e5:(value A X.z).K=X.K0.p:=X.k0.value.symm
  have eta (p:PolyF):p=⟨p.P,p.D,p.F,p.I,p.L,p.K,p.C1,p.C0,p.B1,p.B0⟩:=rfl
  rw [eta (value A X.z),e0,e1,e2,e3,e4,e5]
  unfold Regular.poly
  congr 1
  · exact X.c1.1
  · exact X.c0.1
  · exact X.b1.1
  · exact X.b0.1
theorem slopes :
    PolyF.Rate (value A) X.z (X.shift.dot X.coeff A.e A.d X.w A.h X.δ X.ξ):=by
  refine ⟨hasDerivAt_const X.z (P N k 1),X.d2.rate,X.f3.rate,X.i2.rate,
    X.l4.rate,X.k0.rate,?_,X.c0.2,X.b1.2,X.b0.2⟩
  apply X.c1.2.congr_deriv
  change (1-2*A.h)*A.e*X.δ*(X.ξ*(C1 A).p+A.e^4*A.d*X.w*0) =
    (1-2*A.h)*A.e*X.δ*X.ξ*(C1 A).p
  ring
def base (c v:ℝ) (hc:0<c) (hv:0<v) (he:0<X.e.p):Base where
  h:=A.h
  b:=b A
  z:=X.z
  c:=c
  l:=A.e*v
  hh:=A.hh
  hb:=by
    have h:0<1-A.h:=by linarith only [safe A]
    unfold b
    field_simp
    ring
  he:=by linarith only [safe A]
  hc:=hc
  hl:=mul_pos A.he hv
  hE:=by rw [← X.e_ok.value];exact he
def input (c v:ℝ) (hc:0<c) (hv:0<v) (he:0<X.e.p) :
    (X.base c v hc hv he).Input N k:=
  ⟨A.e,A.d,X.w,v,X.δ,X.ξ,X.coeff,X.shift,rfl,X.law he,X.table,X.slopes⟩
def root (c v:ℝ):=
  X.coeff.first A.e A.d X.w c v=0∧X.coeff.second A.e A.d X.w c v=0
def K (c v:ℝ):=X.shift.gradient X.coeff A.e A.d X.w X.ξ c v
theorem critical (c v:ℝ) (hc:0<c) (hv:0<v) (he:0<X.e.p)
    (h:X.root c v) :
    (X.base c v hc hv he).Critical N k (ratio N k A.h (b A) (c,A.e*v,1,X.z))
      (-A.e^2*X.δ*X.K c v):=
  (X.input c v hc hv he).ratio_critical (by have:=A.hn;omega) h
end MT.PE.Spot
end
end

section
section
namespace MT.PE.Base
open Pivot
structure Sample (P:Base) (F:Form) where
  W:Pivot.Matrix
  a:ℝ
  b:ℝ
  good:W.Good
  fits: ∀ i<23,¬ omitted i →
    F (atom i)=restore P.marks (1/P.h) a b
      (W.form P.marks P.h (1/P.h)) (atom i)
  zero:F (atom 0)=W.form P.marks P.h (1/P.h) (atom 0)
  one:F (atom 1)=W.form P.marks P.h (1/P.h) (atom 1)
end MT.PE.Base
end
end

section
section
namespace MT.PE.Base
open Pivot
set_option maxHeartbeats 1800000 in
private lemma topSlots (P:Base) (W:Pivot.Matrix) (x y:ℝ) (F:Row)
    (hf: ∀ i,F i=if i=0 then x else if i=1 then y else 0) :
    W.form P.marks P.h (1/P.h) F=W.sx*x/P.c^4+W.line.a*y/P.c^2:=by
  have hp:=P.hh
  have hc:=P.hc
  norm_num [Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,Mk.scalar,Mk.lineM,
    Mk.pairM,Mk.hookM,Mk.data2,Mk.data4,Mk.line,Mk.pair,
    Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,Cone.s1,Cone.s2,Cone.s3,
    Cone.t2,Cone.t3,Cone.t4,hf,marks]
  field_simp
def Sample.ofTable {P:Base} {F:Form} (W:Pivot.Matrix) (a b:ℝ)
    (good:W.Good)
    (fits: ∀ i<23,¬ omitted i →
      F (atom i)=restore P.marks (1/P.h) a b
        (W.form P.marks P.h (1/P.h)) (atom i))
    (zero:W.sx=P.c^4*F (atom 0)) (one:W.line.a=P.c^2*F (atom 1)) :
    P.Sample F where
  W:=W
  a:=a
  b:=b
  good:=good
  fits:=fits
  zero:=by
    have h:=topSlots P W 1 0 (atom 0) (by intro i; simp [atom,eq_comm])
    rw [h,zero]
    have:=P.hc
    field_simp
    ring
  one:=by
    have h:=topSlots P W 0 1 (atom 1) (by
      intro i
      by_cases e:i=0
      · simp [atom,e]
      · simp [atom,e,eq_comm])
    rw [h,one]
    have:=P.hc
    field_simp
    ring
end MT.PE.Base
end
end

section
section
namespace MT.PE
open Round Set
variable {N k:ℕ} {o ε S v:ℝ}
lemma ratio_smooth (N k:ℕ) (h b:ℝ) (w:Quad) (he:0<energy N k h b w) :
    ContinuousAt (ratio N k h b) w:=
  ((smooth (Columnar.num (P N k) (T N k)) h b w).continuousAt).div
    ((energy_smooth N k h b w).continuousAt.pow 2) (pow_ne_zero 2 he.ne')
structure Flow (N k : ℕ) (o ε S v : ℝ) where
  orient : ε^2 = 1
  hS : 0 ≤ S
  h : ℝ
  b : ℝ
  hn : (N:ℝ) = 1/h
  r : ℝ
  hr : 0 ≤ r
  hR : r ≤ 1
  Z : ℝ → ℝ
  z0 : Z 0 = 0
  zmono : MonotoneOn Z (Icc 0 r)
  U : ℝ → Base
  Ub : ∀ t, (U t).h = h ∧ (U t).b = b
  D : ∀ t, (U t).Data
  C : ℝ → Tariff
  hs : ∀ d ∈ Icc 0 r, 3 < o-ε*d ∧ 2*(o-ε*d) ≤ N
  ht : ∀ d ∈ Icc 0 r, 2*(o-ε*d)-1/h=(U (Z d)).j0 (D (Z d)).w/h
  K : ℝ → ℝ
  κ : ℝ → ℝ
  K0 : K 0 = 0
  v0 : ratio N k h b (U 0).center = v
  hU : ContinuousOn (fun t => (U t).center) (Icc 0 (Z r))
  hK : ContinuousOn K (Icc 0 (Z r))
  dU : ∀ t ∈ Ioo 0 (Z r), ∃ c l z : ℝ,
    HasDerivAt (fun a => (U a).center) (c,l,0,z) t ∧ (1-2*h)*z = ε*S
  dK : ∀ t ∈ Ioo 0 (Z r), HasDerivAt K (κ t) t
  critical : ∀ t ∈ Icc 0 (Z r),
    (U t).Critical N k (ratio N k h b (U t).center) (ε*S*K t)
  ml : ℝ
  mh : ℝ
  kl : ℝ
  kh : ℝ
  ml0 : 0 < ml
  mh0 : 0 < mh
  kl0 : 0 ≤ kl
  kh0 : 0 ≤ kh
  hm : ∀ t ∈ Ioo 0 (Z r),
    ml ≤ energy N k h b (U t).center ∧ energy N k h b (U t).center ≤ mh
  hκ : ∀ t ∈ Ioo 0 (Z r), kl ≤ κ t ∧ κ t ≤ kh
namespace Flow
variable (X:Flow N k o ε S v)
lemma z_bound {d:ℝ} (hd:d∈Icc 0 X.r) :
    X.Z d∈Icc 0 (X.Z X.r):=
  ⟨X.z0 ▸ X.zmono ⟨le_rfl,X.hr⟩ hd hd.1,
    X.zmono hd ⟨X.hr,le_rfl⟩ hd.2⟩
lemma positive {t:ℝ} (ht:t∈Icc 0 (X.Z X.r)):0≤ X.K t:=by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h,X.K0]
  obtain ⟨x,hx,he⟩:=exists_hasDerivAt_eq_slope X.K X.κ h
    (X.hK.mono (Icc_subset_Icc_right ht.2))
    (fun a ha=>X.dK _ ⟨ha.1,ha.2.trans_le ht.2⟩)
  have hx' := X.kl0.trans (X.hκ x ⟨hx.1,hx.2.trans_le ht.2⟩).1
  rw [X.K0,sub_zero,sub_zero] at he
  rw [← (eq_div_iff h.ne').mp he]
  exact mul_nonneg hx' h.le
def arc:Arc N k o ε where
  r:=X.r
  hr:=X.hr
  hR:=X.hR
  P:=fun d=>X.U (X.Z d)
  D:=fun d=>X.D (X.Z d)
  C:=X.C
  L:=fun d=>ratio N k X.h X.b (X.U (X.Z d)).center
  Q:=fun d=>ε*S*X.K (X.Z d)
  hn:=fun d _=>by rw [(X.Ub (X.Z d)).1,X.hn]
  hs:=X.hs
  ht:=fun d hd=>by rw [(X.Ub (X.Z d)).1];exact X.ht d hd
  side:=by
    intro d hd
    rw [show ε*(ε*S*X.K (X.Z d))=ε^2*S*X.K (X.Z d) by ring,X.orient,one_mul]
    exact mul_nonneg X.hS (X.positive (X.z_bound hd))
  station:=fun d hd=>(X.critical (X.Z d) (X.z_bound hd)).shape
lemma slope (hkn:k≤ N) {t:ℝ} (ht:t∈Ioo 0 (X.Z X.r)) :
    HasDerivAt (fun a=>ratio N k X.h X.b (X.U a).center)
      (-(S^2)*X.K t/energy N k X.h X.b (X.U t).center ^ 2) t:=by
  obtain ⟨c,l,z,hd,hz⟩:=X.dU t ht
  have e:=(X.critical t (Ioo_subset_Icc_self ht)).deriv_ratio hkn hd rfl
  rw [(X.Ub t).1,(X.Ub t).2,hz] at e
  apply e.congr_deriv
  congr 1
  linear_combination -S^2*X.K t*X.orient
def branch (hk:4≤ k) (hkn:2*k≤ N) :
    Branch (X.arc.profile hk hkn) (S^2) v where
  Z:=X.Z
  z0:=X.z0
  zmono:=X.zmono
  m:=fun t=>energy N k X.h X.b (X.U t).center
  u:=fun t=>ratio N k X.h X.b (X.U t).center
  K:=X.K
  D:=X.κ
  K0:=X.K0
  u0:=X.v0
  val:=fun _ _=>rfl
  hu:=by
    intro a ha
    have g:=(X.U a).energy_pos (k:=k) (N:=N) (by omega)
    rw [(X.Ub a).1,(X.Ub a).2] at g
    exact (ratio_smooth N k X.h X.b (X.U a).center g).comp_continuousWithinAt_of_eq (X.hU a ha) rfl
  hK:=X.hK
  du:=fun _ ht=>X.slope (by omega) ht
  dK:=X.dK
  ml:=X.ml
  mh:=X.mh
  kl:=X.kl
  kh:=X.kh
  ml0:=X.ml0
  mh0:=X.mh0
  kl0:=X.kl0
  kh0:=X.kh0
  hm:=X.hm
  hD:=X.hκ
end Flow
end MT.PE
end
end

section
section
namespace MT.PE
open Set
namespace Base.Data
lemma pair {X Y:Base} (A:X.Data) (B:Y.Data)
    (hh:Y.h=X.h) (hb:Y.b=X.b)
    (hc:512*Real.sqrt X.h*|X.c-Y.c| ≤ (1-X.h)*(X.c+Y.c))
    (hz:12*|X.z/X.l-Y.z/Y.l| ≤ A.w/X.l+B.w/Y.l) :
    A.spec.data.compatible B.spec.data:=by
  constructor
  · have wx:=A.hw
    have wy:=B.hw
    have cx:=X.hc
    have cy:=Y.hc
    have hh' := X.hh
    have h1:=X.eta_pos
    have e:(1+X.b)*X.h/X.c-(1+X.b)*X.h/Y.c =
        ((1+X.b)*X.h)/(X.c*Y.c)*(Y.c-X.c):=by field_simp
    dsimp [spec,SC.Spec.data]
    rw [hh,hb,e,abs_mul,abs_sub_comm,abs_of_pos
       (div_pos (mul_pos h1 hh') (mul_pos cx cy))]
    field_simp
    have h:=mul_le_mul_of_nonneg_left hc
      (show 0≤(1+X.b)*Real.sqrt X.h by positivity)
    have hs:=Real.sq_sqrt hh'.le
    linear_combination h-512*(1+X.b)*|X.c-Y.c| * hs +
      (Real.sqrt X.h)*(X.c+Y.c)*X.eta
  · dsimp [spec,SC.Spec.data]
    rw [show 2*(X.z/2)=X.z by ring,show 2*(Y.z/2)=Y.z by ring]
    exact hz
end Base.Data
namespace Flow
structure Control (f:ℝ → ℝ) (R C:ℝ):Prop where
  cnt:ContinuousOn f (Icc 0 R)
  deriv: ∀ t∈Ioo 0 R,∃ d:ℝ,HasDerivAt f d t ∧ |d| ≤ C
  pos:0≤ C
lemma Control.bound {f:ℝ → ℝ} {R C t:ℝ} (A:Control f R C) (ht:t∈Icc 0 R) :
    |f t-f 0| ≤ C*R:=by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h,sub_self,abs_zero]
    exact mul_nonneg A.pos (ht.1.trans ht.2)
  choose d hd hb using A.deriv
  obtain ⟨x,hx,he⟩:=exists_hasDerivAt_eq_slope f (_root_.deriv f) h
    (A.cnt.mono (Icc_subset_Icc_right ht.2))
    (fun a ha=>(hd a ⟨ha.1,ha.2.trans_le ht.2⟩).differentiableAt.hasDerivAt)
  have hh:x∈Ioo (0:ℝ) R:=⟨hx.1,hx.2.trans_le ht.2⟩
  rw [sub_zero,(hd x hh).deriv] at he
  rw [← (eq_div_iff h.ne').mp he,abs_mul,abs_of_pos h]
  exact mul_le_mul (hb x hh) ht.2 h.le A.pos
lemma Control.step {f g:ℝ → ℝ} {R T C x y:ℝ} (A:Control f R C) (B:Control g T C)
    (h:f 0=g 0) (hx:x∈Icc 0 R) (hy:y∈Icc 0 T) :
    |f x-g y| ≤ C*(R+T):=by
  have h1:=A.bound hx
  have h2:=B.bound hy
  rw [h] at h1
  rw [abs_sub_comm] at h2
  exact (abs_sub_le (f x) (g 0) (g y)).trans (by linarith only [h1,h2])
variable {N k:ℕ} {o S v:ℝ}
structure Guard (X:Flow N k o 1 S v) (Y:Flow N k o (-1) S v) where
  C:ℝ
  D:ℝ
  c:ℝ
  d:ℝ
  same:Y.h=X.h∧Y.b=X.b
  meet:(X.U 0).center=(Y.U 0).center
  xc:Control (fun t=>(X.U t).c) (X.Z X.r) C
  yc:Control (fun t=>(Y.U t).c) (Y.Z Y.r) C
  xd:Control (fun t=>(X.U t).z/(X.U t).l) (X.Z X.r) D
  yd:Control (fun t=>(Y.U t).z/(Y.U t).l) (Y.Z Y.r) D
  xp: ∀ t∈Icc 0 (X.Z X.r),c≤(X.U t).c∧d≤(X.D t).w/(X.U t).l
  yp: ∀ t∈Icc 0 (Y.Z Y.r),c≤(Y.U t).c∧d≤(Y.D t).w/(Y.U t).l
  hx:512*Real.sqrt X.h*(C*(X.Z X.r+Y.Z Y.r))≤(1-X.h)*(2*c)
  hy:12*(D*(X.Z X.r+Y.Z Y.r))≤2*d
theorem Guard.agree {X:Flow N k o 1 S v} {Y:Flow N k o (-1) S v} (g:Guard X Y) :
    X.arc.Match Y.arc:=by
  intro x hx y hy
  have xx:=X.z_bound hx
  have yy:=Y.z_bound hy
  have ax:=g.xp _ xx
  have ay:=g.yp _ yy
  have he:(X.U (X.Z x)).h=X.h:=(X.Ub _).1
  apply (X.D (X.Z x)).pair (Y.D (Y.Z y))
  · rw [(Y.Ub _).1,g.same.1,he]
  · rw [(Y.Ub _).2,g.same.2,(X.Ub _).2]
  · rw [he]
    have e:(X.U 0).c=(Y.U 0).c:=congrArg Prod.fst g.meet
    have a:=g.xc.step g.yc e xx yy
    have b:0≤1-X.h:=sub_nonneg.mpr (he ▸ (X.U (X.Z x)).he.le)
    refine le_trans (mul_le_mul_of_nonneg_left a (by positivity)) (g.hx.trans ?_)
    exact mul_le_mul_of_nonneg_left (by linarith only [ax.1,ay.1]) b
  · have e:(X.U 0).z/(X.U 0).l=(Y.U 0).z/(Y.U 0).l:=
      congrArg (fun p:Quad=>p.2.2.2/p.2.1) g.meet
    have a:=g.xd.step g.yd e xx yy
    refine le_trans (mul_le_mul_of_nonneg_left a (by norm_num)) (g.hy.trans ?_)
    linarith only [ax.2,ay.2]
end Flow
end MT.PE
end
end

section
section
namespace MT.PE.Flow
open Set Round Pivot
variable {N k:ℕ} {o ε S v:ℝ} {X:Flow N k o ε S v}
structure Envelope (X:Flow N k o ε S v) where
  T:Round.Shape
  inside:X.r≤7/10
  matchZ: ∀ d∈Icc 0 X.r,T.Z d=X.Z d
  shape: ∀ d∈Icc 0 X.r,4*(X.D (X.Z d)).w^3*(T.Q d)^3=S
namespace Envelope
variable (A:Envelope X)
def fee (d d' : ℝ):=
  (2*(X.D (X.Z d)).w)^6*(X.kh*A.T.W d'/4)
lemma actual (X:Flow N k o ε S v) (d:ℝ) :
    ε*X.arc.Q d=S*X.K (X.Z d):=by
  change ε*(ε*S*X.K (X.Z d))=_
  linear_combination S*X.K (X.Z d)*X.orient
lemma admissible (X:Flow N k o ε S v) {d:ℝ} (hd:d∈Icc 0 X.r) :
    0≤4*(X.D (X.Z d)).w^3*(ε*X.arc.Q d):=by
  have w:=(X.D (X.Z d)).hw
  have h:=X.arc.side d hd
  positivity
lemma cap {d d' : ℝ} (hd:d∈Icc 0 X.r) (hh:d≤ d') (ht:d' ≤ X.r) :
    4*(X.D (X.Z d)).w^3*(ε*X.arc.Q d)≤ A.fee d d' := by
  have ha:=X.z_bound hd
  have hK:X.K (X.Z d)≤ X.kh*X.Z d:=by
    rcases ha.1.eq_or_lt with h|h
    · rw [← h,X.K0,mul_zero]
    obtain ⟨z,hz,he⟩:=exists_hasDerivAt_eq_slope X.K X.κ h
      (X.hK.mono (Icc_subset_Icc_right ha.2))
      (fun a h=>X.dK _ ⟨h.1,h.2.trans_le ha.2⟩)
    rw [X.K0,sub_zero,sub_zero] at he
    rw [← (eq_div_iff h.ne').mp he]
    exact mul_le_mul_of_nonneg_right (X.hκ z ⟨hz.1,hz.2.trans_le ha.2⟩).2 h.le
  have w:=(X.D (X.Z d)).hw
  have b:=X.hS
  have c:=X.kh0
  have z:=A.T.Wmono ⟨hd.1,hd.2.trans A.inside⟩ ⟨hd.1.trans hh,ht.trans A.inside⟩ hh
  rw [actual]
  calc
    _≤4*(X.D (X.Z d)).w^3*(S*(X.kh*X.Z d)):=by gcongr
    _=A.fee d d:=by
      unfold fee Shape.W
      rw [A.matchZ d hd]
      linear_combination -4*(X.D (X.Z d)).w^3*X.kh*X.Z d*A.shape d hd
    _≤ A.fee d d' := by unfold fee;gcongr
def Entry (d:ℝ) (J:Form):=
  ∃ d' : ℝ,d≤ d' ∧ d' ≤ X.r ∧
    Nonempty ((X.U (X.Z d)).Sample (axisGap N k (X.arc.L d))) ∧
    Nonempty ((X.U (X.Z d)).Sample (fun z=>axisGap N k (X.arc.L d) z-A.fee d d'*J z))
def Lower {X:Flow N k o 1 S v} (L:Envelope X):=
  ∀ d∈Icc 0 X.r,L.Entry d
    ((X.C d).low (X.D (X.Z d)).device N (o-1*d))
def Upper {Y:Flow N k o (-1) S v} (H:Envelope Y):=
  ∀ d∈Icc 0 Y.r,H.Entry d
    ((Y.C d).high (Y.D (Y.Z d)).device N (o-(-1)*d))
structure Check (N k:ℕ) (hk:4≤ k) (hkn:2*k≤ N) where
  o:ℝ
  S:ℝ
  v:ℝ
  X:Flow N k o 1 S v
  Y:Flow N k o (-1) S v
  gate:Arc.Gate (X.branch hk hkn) (Y.branch hk hkn)
  guard:Guard X Y
  x:Envelope X
  y:Envelope Y
  low:x.Lower
  high:y.Upper
end Envelope
end MT.PE.Flow
end
end

section
section
namespace MT.PE.Mid
open Pivot Set
theorem fixed_iff {J:Regular} {e d w c v:ℝ} (law:J.Law e) (he:e≠0) :
    (∃ y,(J.poly e d w).Fixed c (e*v) y) ↔
        J.first e d w c v=0∧J.second e d w c v=0:=by
  constructor
  · rintro ⟨y,t⟩
    have eq:y=J.Y e d w c v:=by
      have h:=(t.y0.symm.trans (J.third_eq e d w c v law))
      exact mul_left_cancel₀ (by norm_num:(4:ℝ)≠0) (mul_right_cancel₀ law.hn h)
    have a:=t.c0
    have b:=t.l0
    rw [eq,J.first_eq] at a
    rw [eq,J.second_eq _ _ _ _ _ law] at b
    change 4*J.Y e d w c v*J.P*(e*v)+4*e^3*J.second e d w c v =
      4*J.Y e d w c v*J.P*(e*v) at b
    have t0:4*e^3*J.second e d w c v=0:=by linarith only [b]
    exact ⟨by linarith only [a],(mul_eq_zero.mp t0).resolve_left
      (mul_ne_zero (by norm_num) (pow_ne_zero _ he))⟩
  · exact fun h=>⟨_,J.fixed e d w c v law h.1 h.2⟩
end MT.PE.Mid
end
end

section
section
namespace MT.PE.Spot
variable {N k:ℕ} {A:Par N k} {X Y:Spot A}
variable {c v:ℝ}
lemma sameDisplacement (he:0<X.e.p) (h:X.z=Y.z):0<Y.e.p:=by
  rw [X.e_ok.value,h,← Y.e_ok.value] at he
  exact he
lemma sameRoot (he:0<X.e.p) (h:X.z=Y.z) (hr:X.root c v):Y.root c v:=by
  apply (Mid.fixed_iff (Y.law (sameDisplacement he h)) A.he.ne').mp
  rw [← Y.table,← h,X.table]
  exact (Mid.fixed_iff (X.law he) A.he.ne').mpr hr
lemma sameBase (hc:0<c) (hv:0<v)
    (he:0<X.e.p) (h:X.z=Y.z) :
    X.base c v hc hv he=Y.base c v hc hv (sameDisplacement he h):=by
  unfold base
  congr
lemma sameTurn (hc:0<c) (hv:0<v) (he:0<X.e.p)
    (h:X.z=Y.z) (hr:X.root c v) :
    X.δ*X.K c v=Y.δ*Y.K c v:=by
  have u:=(X.critical c v hc hv he hr).z
  have w:=(Y.critical c v hc hv (sameDisplacement he h) (sameRoot he h hr)).z
  rw [sameBase hc hv he h,h,w] at u
  have t:0<1-2*(Y.base c v hc hv (sameDisplacement he h)).h:=safe A
  apply mul_left_cancel₀ (show -A.e^2≠0 by have:=A.he;exact neg_ne_zero.mpr (by positivity))
  rw [← mul_assoc,← mul_assoc]
  exact (mul_right_cancel₀ t.ne' u).symm
lemma zeroTurn (hc:0<c) (hv:0<v) (he:0<X.e.p)
    (h:X.z=Y.z) (hr:X.root c v) (hz:X.K c v=0) (hy:Y.central=false) :
    Y.K c v=0:=by
  have e:=sameTurn hc hv he h hr
  rw [hz,mul_zero,show Y.δ=1 by simp [δ,hy],one_mul] at e
  exact e.symm
end MT.PE.Spot
end
end

section
section
namespace MT.Round
open Set
structure Wheel where
  h:ℝ
  t:ℝ
  M:ℝ
  hh:0<h
  ht:0≤ t
  hM:0<M
  norm:M^2=4*h+t^2
  slope:t*M+2*(h*M^2)≤1/3
namespace Wheel
variable (P:Wheel) {ε r:ℝ}
def center:=(1-P.t/P.M)/(2*P.h)
def S:=P.M^3/2
def shift (ε z:ℝ):=P.t+ε*P.S*z
def side (P:Wheel) {ε:ℝ} (he:ε^2=1):Shape where
  x:=ε*P.t*P.M
  u:=P.h*P.M^2
  hu:=by have:=P.hh;have:=P.hM;positivity
  hx:=by
    have hie:ε≤1:=by nlinarith
    exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left P.ht hie) P.hM.le) _) P.slope
lemma pos:0<P.S:=by have:=P.hM;unfold S;positivity
lemma den (he:ε^2=1) :
    (P.side he).x^2+4*(P.side he).u=P.M^4:=by
  dsimp [side]
  rw [mul_pow,mul_pow,he]
  linear_combination -P.M^2*P.norm
lemma affine (he:ε^2=1) (hr:r∈Icc (0:ℝ) (7/10)) :
    P.shift ε ((P.side he).Z r)*(P.side he).Q r =
      P.t+2*ε*P.h*P.M*r:=by
  have hm:=P.hM
  have hq:=(P.side he).qpos hr
  unfold shift Shape.Z S
  rw [P.den he]
  change (P.t+ε*(P.M^3/2)*(2*((ε*P.t*P.M+2*(P.h*P.M^2)*r)/(P.side he).Q r
     -ε*P.t*P.M)/P.M^4))*_=_
  field_simp
  ring_nf
  all_goals rw [he]
  all_goals ring
lemma radius (he:ε^2=1) (hr:r∈Icc (0:ℝ) (7/10)) :
    (P.M/(2*(P.side he).Q r))^2 =
      P.h+(P.shift ε ((P.side he).Z r))^2/4:=by
  have hq:=(P.side he).qpos hr
  have hs:=(P.side he).qsq hr
  change (P.side he).Q r^2=1-ε*P.t*P.M*r-P.h*P.M^2*r^2 at hs
  rw [div_pow,div_eq_iff (by positivity:(2*(P.side he).Q r)^2≠0)]
  rw [add_mul,show ∀ a b:ℝ,a^2/4*(2*b)^2=(a*b)^2 by intros;ring,
    P.affine he hr,mul_pow,hs]
  linear_combination P.norm-4*P.h^2*P.M^2*r^2*he
lemma count (he:ε^2=1) (hr:r∈Icc (0:ℝ) (7/10)) :
    2*(P.center-ε*r)-1/P.h =
      -P.shift ε ((P.side he).Z r)/(2*(P.M/(2*(P.side he).Q r)))/P.h:=by
  have hm:=P.hM
  have hh:=P.hh
  have hq:=(P.side he).qpos hr
  unfold center
  field_simp
  linear_combination P.affine he hr
lemma spread (he:ε^2=1) (hr:r∈Icc (0:ℝ) (7/10)) :
    4*(P.M/(2*(P.side he).Q r))^3*(P.side he).Q r^3=P.S:=by
  have hq:=(P.side he).qpos hr
  unfold S
  field_simp
  ring
structure Domain (P:Wheel):Prop where
  low:P.h≤1/50
  tiny:P.M^2<1/4
  away:81*P.h^3≤16*P.t^2
namespace Domain
variable {P:Wheel} (D:Domain P)
include D
lemma first:4<P.center:=by
  have ht:=P.ht
  have hm:=P.hM
  have hh:=P.hh
  have ht' : P.t<P.M:=by nlinarith only [P.norm,hh,ht,hm]
  have hp:0<P.M^2+P.t*P.M:=by positivity
  have id:P.center*(P.M^2+P.t*P.M)=2:=by
    unfold center
    field_simp
    linear_combination P.norm
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [id]
  nlinarith only [D.tiny,mul_lt_mul_of_pos_right ht' hm]
lemma upper:11*P.h*P.M≤10*P.t:=by
  have h:=P.hh
  have g:121*P.h^2≤1:=by nlinarith only [h,D.low]
  have k:(11*P.h*P.M)^2≤(10*P.t)^2:=by
    rw [mul_pow,mul_pow,mul_pow,P.norm]
    nlinarith only [mul_le_mul_of_nonneg_right g (sq_nonneg P.t),D.away,show 0≤ P.h^3 by positivity]
  nlinarith only [k,P.ht]
lemma cap (hr:r≤514/1000+21/100*P.t*P.M) :
    2*(P.center+r)≤1/P.h:=by
  have hh:=P.hh
  have ht:=P.ht
  have hm:=P.hM
  have h1:P.h*P.M^2≤1/200:=
    mul_le_mul D.low D.tiny.le (sq_nonneg P.M) (by norm_num) |>.trans (by norm_num)
  unfold center
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hr (mul_pos hh hm).le,
    mul_le_mul_of_nonneg_right h1 ht,D.upper,ht]
lemma valid (he:ε^2=1) (hr:r∈Icc (0:ℝ) (7/10))
    (ha:r≤514/1000+21/100*P.t*P.M) :
    3<P.center-ε*r∧2*(P.center-ε*r)≤1/P.h:=by
  constructor
  · have h:ε*r≤1*r:=mul_le_mul_of_nonneg_right (by nlinarith) hr.1
    linarith only [D.first,h,hr.2]
  · have h: -1*r≤ε*r:=mul_le_mul_of_nonneg_right (by nlinarith) hr.1
    linarith only [h,D.cap ha]
end Domain
end Wheel
end MT.Round
end
end

section
section
namespace MT.Round.Wheel
open Set
variable (P:Wheel) {ε r z:ℝ}
def width (ε z:ℝ):=Real.sqrt (P.h+(P.shift ε z)^2/4)
def back (ε z:ℝ):=ε*(P.center-(1-P.shift ε z/(2*P.width ε z))/(2*P.h))
lemma width_pos (ε z:ℝ):0<P.width ε z:=
  Real.sqrt_pos.mpr (by have:=P.hh;positivity)
lemma width_sq (ε z:ℝ):P.width ε z^2=P.h+(P.shift ε z)^2/4:=
  Real.sq_sqrt (by have:=P.hh;positivity)
lemma width_eq (he:ε^2=1) (hr:r∈Icc (0:ℝ) (7/10)) :
    P.width ε ((P.side he).Z r)=P.M/(2*(P.side he).Q r):=by
  unfold width
  rw [← P.radius he hr,Real.sqrt_sq (by have:=P.hM;have:=(P.side he).qpos hr;positivity)]
lemma back_eq (he:ε^2=1) (hr:r∈Icc (0:ℝ) (7/10)) :
    P.back ε ((P.side he).Z r)=r:=by
  have eq:=P.count he hr
  unfold back
  rw [P.width_eq he hr]
  have h:=P.hh
  rw [show (1-P.shift ε ((P.side he).Z r)/(2*(P.M/(2*(P.side he).Q r))))/(2*P.h) =
     P.center-ε*r by
      rw [show ∀ a:ℝ,(1-a)/(2*P.h)=(1/P.h+-a/P.h)/2 by intro;field_simp;ring]
      rw [← neg_div,← eq]
      ring]
  linear_combination r*he
lemma back_cont (ε:ℝ):Continuous (P.back ε):=by
  have a:Continuous (P.shift ε):=by unfold shift;fun_prop
  have b:Continuous (P.width ε):=by unfold width;fun_prop
  have d: ∀ z,2*P.width ε z≠0:=fun z=>by have:=P.width_pos ε z;positivity
  unfold back
  fun_prop
lemma inverse (he:ε^2=1) (hr:r∈Icc (0:ℝ) (7/10))
    (hz:z∈Icc (0:ℝ) ((P.side he).Z r)) :
    P.back ε z∈Icc 0 r∧(P.side he).Z (P.back ε z)=z:=by
  let T:=P.side he
  have c:ContinuousOn T.Z (Icc 0 r):=
    fun a ha=>(T.Z' ⟨ha.1,ha.2.trans hr.2⟩).continuousAt.continuousWithinAt
  have a:z∈Icc (T.Z 0) (T.Z r):=by rw [T.at_zero];exact hz
  obtain ⟨x,hx,hz'⟩:=intermediate_value_Icc hr.1 c a
  rw [← hz',P.back_eq he ⟨hx.1,hx.2.trans hr.2⟩]
  exact ⟨hx,rfl⟩
end MT.Round.Wheel
end
end

section
section
namespace MT.FlowRoot
open Set Finset
abbrev Vec (n:ℕ):=Fin n → ℝ
variable {n:ℕ}
def Inside (c r x:Vec n):Prop:= ∀ i,|x i-c i| < r i
def Closed (c r x:Vec n):Prop:= ∀ i,|x i-c i| ≤ r i
def gauge (r x:Vec n):= ‖fun i=>x i/r i‖
lemma inside_closed {c r x:Vec n} (h:Inside c r x):Closed c r x:=
  fun i=>(h i).le
lemma compact (c r:Vec n):IsCompact {x | Closed c r x}:=by
  convert isCompact_Icc (a:=c-r) (b:=c+r) using 1
  ext x
  change (∀ i,|x i-c i| ≤ r i)↔(∀ i,c i-r i≤ x i)∧(∀ i,x i≤ c i+r i)
  constructor
  · intro h
    exact ⟨fun i=>by linarith [(abs_le.mp (h i)).1],fun i=>by linarith [(abs_le.mp (h i)).2]⟩
  · rintro ⟨a,b⟩ i
    rw [abs_le]
    constructor <;> linarith [a i,b i]
lemma gauge_cont (r:Vec n):Continuous (gauge r):=by
  unfold gauge
  apply Continuous.norm
  exact continuous_pi fun i=>(continuous_apply i).div_const _
lemma gauge_bound {r:Vec n} (hr: ∀ i,0<r i) (x:Vec n) (i:Fin n) :
    |x i| ≤ gauge r x*r i:=by
  have h:=norm_le_pi_norm (fun j=>x j/r j) i
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (hr i)] at h
  exact (div_le_iff₀ (hr i)).mp h
lemma gauge_pos {r:Vec n} (hr: ∀ i,0<r i) {x:Vec n} (hx:x≠0) :
    0<gauge r x:=by
  apply norm_pos_iff.mpr
  intro h
  apply hx
  ext i
  exact (div_eq_zero_iff.mp (congrFun h i)).resolve_right (hr i).ne'
lemma squeeze {r x y b:Vec n} (hr: ∀ i,0<r i) (hb: ∀ i,b i<r i)
    (hx:x≠0) (h: ∀ i,|y i| ≤ gauge r x*b i):gauge r y<gauge r x:=by
  have hp:=gauge_pos hr hx
  apply (pi_norm_lt_iff hp).mpr
  intro i
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (hr i),div_lt_iff₀ (hr i)]
  exact (h i).trans_lt (mul_lt_mul_of_pos_left (hb i) hp)
lemma chord {c r x y:Vec n} (hx:Closed c r x) (hy:Closed c r y) {t:ℝ}
    (ht:t∈Icc (0:ℝ) 1):Closed c r (x+t • (y-x)):=by
  intro i
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  rw [show x i+t*(y i-x i)-c i=(1-t)*(x i-c i)+t*(y i-c i) by ring]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
  linarith only [mul_le_mul_of_nonneg_left (hx i) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (hy i) ht.1]
theorem cube {f:Vec n → Vec n} {c r b:Vec n} (hr: ∀ i,0<r i)
    (h: ∀ i,|f c i-c i|+b i<r i)
    (hf:ContinuousOn f {x | Closed c r x})
    (hs: ∀ x,Closed c r x → ∀ y,Closed c r y → ∀ a:ℝ,0≤ a →
      (∀ i,|(y-x) i| ≤ a*r i) → ∀ i,|(f y-f x) i| ≤ a*b i) :
    ∃! x,Inside c r x∧f x=x:=by
  have center:Closed c r c:=by intro i;simpa using (hr i).le
  have hb: ∀ i,b i<r i:=fun i=>by linarith only [abs_nonneg (f c i-c i),h i]
  have image: ∀ x,Closed c r x → Inside c r (f x):=by
    intro x hx i
    have b0:=hs c center x hx 1 zero_le_one (fun j=>by rw [one_mul]; exact hx j) i
    rw [one_mul,Pi.sub_apply] at b0
    exact (abs_sub_le _ (f c i) _).trans_lt (by linarith only [b0,h i])
  have step {x y:Vec n} (hx:Closed c r x) (hy:Closed c r y) (hne:y≠x) :
      gauge r (f y-f x)<gauge r (y-x):=
    squeeze hr hb (sub_ne_zero.mpr hne)
      (hs x hx y hy _ (norm_nonneg _) (gauge_bound hr _))
  have cont:ContinuousOn (fun x=>gauge r (f x-x)) {x | Closed c r x}:=
    (gauge_cont r).comp_continuousOn (hf.sub continuousOn_id)
  obtain ⟨x,hx,hmin⟩:=(compact c r).exists_isMinOn ⟨c,center⟩ cont
  have hx' := image x hx
  have fx:f x=x:=by
    by_contra ne
    have lt:=step hx (inside_closed hx') ne
    exact lt.not_ge (hmin (inside_closed hx'))
  refine ⟨x,⟨fx ▸ hx',fx⟩,?_⟩
  rintro y ⟨hy,fy⟩
  by_contra ne
  have lt:=step hx (inside_closed hy) ne
  rw [fy,fx] at lt
  exact (lt_irrefl _) lt
end MT.FlowRoot
end
end

section
section
namespace MT.FlowRoot
open Set
variable {n:ℕ}
structure Proof (f:Vec n → Vec n) (c r:Vec n) where
  A:Vec n →L[ℝ] Vec n
  J:Vec n → Vec n →L[ℝ] Vec n
  b:Vec n
  pos: ∀ i,0<r i
  slack: ∀ i,|A (f c) i|+b i<r i
  rate: ∀ x,Closed c r x → HasFDerivAt f (J x) x
  bound: ∀ x,Closed c r x → ∀ v:Vec n,∀ a:ℝ,0≤ a →
    (∀ i,|v i| ≤ a*r i) → ∀ i,|v i-A (J x v) i| ≤ a*b i
namespace Proof
variable {f:Vec n → Vec n} {c r:Vec n} (P:Proof f c r)
def step (x:Vec n):=x-P.A (f x)
lemma line (x v:Vec n) (t:ℝ) (h:Closed c r (x+t • v)) (i:Fin n) :
    HasDerivAt (fun q:ℝ=>P.step (x+q • v) i)
      (v i-P.A (P.J (x+t • v) v) i) t:=by
  have e:HasDerivAt (fun q:ℝ=>x+q • v) v t:=by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add x
  let l:Vec n →L[ℝ] ℝ:=ContinuousLinearMap.proj i
  have h' := (P.rate _ h).comp_hasDerivAt_of_eq t e rfl
  have g:=P.A.hasFDerivAt.comp_hasDerivAt t h'
  exact l.hasFDerivAt.comp_hasDerivAt t (e.sub g)
lemma delta (x:Vec n) (hx:Closed c r x) (y:Vec n) (hy:Closed c r y)
    (a:ℝ) (ha:0≤ a) (h: ∀ i,|(y-x) i| ≤ a*r i) (i:Fin n) :
    |(P.step y-P.step x) i| ≤ a*P.b i:=by
  have e:=norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f:=fun q:ℝ=>P.step (x+q • (y-x)) i)
    (f':=fun q:ℝ=>(y-x) i-P.A (P.J (x+q • (y-x)) (y-x)) i)
    (C:=a*P.b i)
    (fun t ht=>(P.line x (y-x) t (chord hx hy ht) i).hasDerivWithinAt)
    (fun t ht=>by
      rw [Real.norm_eq_abs]
      exact P.bound _ (chord hx hy ⟨ht.1,ht.2.le⟩) (y-x) a ha h i)
  simpa [add_sub_cancel,add_comm x (y-x),Real.norm_eq_abs] using e
lemma nonsingular {x:Vec n} (hx:Closed c r x) :
    Function.Injective P.A∧(P.J x).IsInvertible:=by
  have hb: ∀ i,P.b i<r i:=
    fun i=>by linarith only [abs_nonneg (P.A (f c) i),P.slack i]
  have inj:Function.Injective (P.A.comp (P.J x)):=by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    change P.A (P.J x v)=0 at hv
    by_contra hn
    have g:=P.bound _ hx v _ (norm_nonneg _) (gauge_bound P.pos v)
    rw [hv] at g
    have e:=squeeze (y:=v) P.pos hb hn (by
      intro i
      simpa only [Pi.zero_apply,sub_zero,gauge] using g i)
    exact (lt_irrefl _) e
  have ji:Function.Injective (P.J x):=
    fun _ _ eq=>inj (congrArg P.A eq)
  have js:Function.Surjective (P.J x):=
    (LinearMap.injective_iff_surjective (f:=(P.J x).toLinearMap)).mp ji
  constructor
  · intro a b hab
    obtain ⟨x,hx'⟩:=js a
    obtain ⟨y,hy'⟩:=js b
    subst a b
    rw [inj hab]
  · exact ⟨(LinearEquiv.ofBijective (P.J x).toLinearMap ⟨ji,js⟩).toContinuousLinearEquiv,rfl⟩
include P in
theorem root: ∃! x,Inside c r x∧f x=0:=by
  have center:Closed c r c:=by intro i;simpa using (P.pos i).le
  have hi:=(P.nonsingular center).1
  have h1: ∀ i,|P.step c i-c i|+P.b i<r i:=by
    intro i
    simp only [step,Pi.sub_apply,sub_right_comm (c i) _ (c i),sub_self,zero_sub,abs_neg]
    exact P.slack i
  have hc:ContinuousOn P.step {x | Closed c r x}:=by
    have a:ContinuousOn f {x | Closed c r x}:=
      fun x hx=>(P.rate x hx).continuousAt.continuousWithinAt
    exact continuousOn_id.sub (P.A.continuous.comp_continuousOn a)
  obtain ⟨x,⟨hx,hf⟩,he⟩:=cube P.pos h1 hc P.delta
  have g:P.A (f x)=0:=sub_eq_self.mp hf
  refine ⟨x,⟨hx,hi (g.trans P.A.map_zero.symm)⟩,?_⟩
  rintro y ⟨hy,gy⟩
  exact he y ⟨hy,by rw [step,gy,map_zero,sub_zero]⟩
end Proof
end MT.FlowRoot
end
end

section
section
namespace MT.FlowRoot
open Set Filter
open scoped Topology ContDiff
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
abbrev partialD (f:ℝ × E → E) (x:ℝ × E):=
  fderiv ℝ f x ∘L ContinuousLinearMap.inr ℝ ℝ E
lemma implicit_regular {f:ℝ × E → E} {T:Set (ℝ × E)} {I:Set ℝ} (hT:IsOpen T)
    (h: ∀ t∈I,∃! p,(t,p)∈T∧f (t,p)=0)
    (reg: ∀ t∈I,∀ p,(t,p)∈T → f (t,p)=0 →
      ContDiffAt ℝ 1 f (t,p)∧(partialD f (t,p)).IsInvertible) :
    ∃ u:ℝ → E,(∀ t∈I,(t,u t)∈T∧f (t,u t)=0)∧ContinuousOn u I ∧
      ∀ t∈interior I,∃ v,HasDerivAt u v t∧fderiv ℝ f (t,u t) (1,v)=0:=by
  have a: ∀ t:ℝ,∃ p:E,t∈I → (t,p)∈T∧f (t,p)=0:=by
    intro t
    by_cases b:t∈I
    · obtain ⟨p,hp,_⟩:=h t b
      exact ⟨p,fun _=>hp⟩
    · exact ⟨0,fun d=>False.elim (b d)⟩
  choose u hu using a
  have local_branch (t:ℝ) (ht:t∈I) :
      ∃ g:ℝ → E,DifferentiableAt ℝ g t∧g t=u t∧u =ᶠ[𝓝[I] t] g:=by
    obtain ⟨hp,hf⟩:=hu t ht
    obtain ⟨hc,hi⟩:=reg t ht _ hp hf
    have hn:(1:ℕ∞ω)≠0:=one_ne_zero
    let g:=hc.implicitFunction hn hi
    have hg:g t=u t:=hc.implicitFunction_apply_self hn hi
    have hd:DifferentiableAt ℝ g t:=
      (hc.contDiffAt_implicitFunction hn hi).differentiableAt one_ne_zero
    refine ⟨g,hd,hg,?_⟩
    have e: ∀ᶠ x in 𝓝 t,f (x,g x)=f (t,u t):=hc.eventually_apply_implicitFunction hn hi
    have c:ContinuousAt (fun x=>(x,g x)) t:=
      continuousAt_id.prodMk_nhds hd.continuousAt
    have d: ∀ᶠ x in 𝓝 t,(x,g x)∈T:=
      c.eventually (hT.eventually_mem (show (t,g t)∈T by rw [hg];exact hp))
    filter_upwards [(self_mem_nhdsWithin:I∈𝓝[I] t),e.filter_mono nhdsWithin_le_nhds,
      d.filter_mono nhdsWithin_le_nhds] with x hx ex dx
    exact (h x hx).unique (hu x hx) ⟨dx,ex.trans hf⟩
  refine ⟨u,hu,?_,?_⟩
  · intro t ht
    obtain ⟨g,hd,hg,he⟩:=local_branch t ht
    exact hd.continuousAt.continuousWithinAt.congr_of_eventuallyEq he hg.symm
  · intro t ht
    have ht' := interior_subset ht
    obtain ⟨g,hd,hg,he⟩:=local_branch t ht'
    rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp ht)] at he
    have hd' := hd.hasDerivAt.congr_of_eventuallyEq he
    have hcomp:=(hasDerivAt_id' t).prodMk hd'
    obtain ⟨hp,hf⟩:=hu t ht'
    have hF:=((reg t ht' _ hp hf).1.differentiableAt one_ne_zero).hasFDerivAt
    have hfx: ∀ᶠ s in 𝓝 t,f (s,u s)=0:=
      (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp ht)).mono
        (fun s hs=>(hu s hs).2)
    refine ⟨_,hd',?_⟩
    have hder:=hF.comp_hasDerivAt_of_eq t hcomp rfl
    exact hder.unique ((hasDerivAt_const t 0).congr_of_eventuallyEq hfx)
end MT.FlowRoot
end
end

section
section
namespace MT.FlowRoot
open Set Finset
variable {n:ℕ}
def unit (j:Fin n):Vec n:=fun i=>if i=j then 1 else 0
lemma recordRow (M:Vec n →L[ℝ] Vec n) (v:Vec n) (i:Fin n) :
    M v i = ∑ j:Fin n,M (unit j) i*v j:=by
  have he:(∑ j:Fin n,v j • unit j)=v:=by
    ext k
    simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,unit,mul_ite]
  calc
    M v i=M (∑ j:Fin n,v j • unit j) i:=congrArg (fun t=>M t i) he.symm
    _=_:=by simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
def Proof.rows {f:Vec n → Vec n} {c r:Vec n}
    (A:Vec n →L[ℝ] Vec n) (J:Vec n → Vec n →L[ℝ] Vec n)
    (B:Fin n → Fin n → ℝ) (hr: ∀ i,0<r i)
    (slack: ∀ i,|A (f c) i| + (∑ j,B i j*r j)<r i)
    (rate: ∀ x,Closed c r x → HasFDerivAt f (J x) x)
    (bound: ∀ x,Closed c r x → ∀ i j,|unit j i-A (J x (unit j)) i| ≤ B i j) :
    Proof f c r where
  A:=A
  J:=J
  b:=fun i => ∑ j,B i j*r j
  pos:=hr
  slack:=slack
  rate:=rate
  bound:=by
    intro x hx v a ha hv i
    let M:=ContinuousLinearMap.id ℝ (Vec n)-A.comp (J x)
    change |M v i| ≤ a*(∑ j,B i j*r j)
    rw [recordRow,mul_sum]
    apply le_trans (abs_sum_le_sum_abs _ _)
    refine sum_le_sum ?_
    intro j hj
    rw [abs_mul,mul_left_comm a]
    exact mul_le_mul (bound x hx i j) (hv j) (abs_nonneg _) ((abs_nonneg _).trans (bound x hx i j))
def tube (c:ℝ → Vec n) (r:Vec n):= {p:ℝ × Vec n | Inside (c p.1) r p.2}
lemma tube_open {c:ℝ → Vec n} (r:Vec n) (hc:Continuous c):IsOpen (tube c r):=by
  unfold tube Inside
  rw [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_lt _ continuous_const
  exact (((continuous_apply i).comp continuous_snd).sub
    ((continuous_apply i).comp (hc.comp continuous_fst))).abs
lemma on_slice {f:ℝ × Vec n → Vec n} {t:ℝ} {p:Vec n}
    (h:ContDiffAt ℝ 1 f (t,p)) :
    HasFDerivAt (fun x=>f (t,x)) (partialD f (t,p)) p:=by
  have a:HasFDerivAt (fun x:Vec n=>(t,x)) (ContinuousLinearMap.inr ℝ ℝ (Vec n)) p:=
    (hasFDerivAt_const t p).prodMk (hasFDerivAt_id (𝕜:=ℝ) p)
  exact (h.differentiableAt one_ne_zero).hasFDerivAt.comp p a
theorem follow {I:Set ℝ} {f:ℝ × Vec n → Vec n} {c:ℝ → Vec n} {r:Vec n}
    (hc:Continuous c)
    (cert: ∀ t∈I,Proof (fun x=>f (t,x)) (c t) r)
    (diff: ∀ t∈I,∀ p,Inside (c t) r p → ContDiffAt ℝ 1 f (t,p)) :
    ∃ u:ℝ → Vec n,(∀ t∈I,Inside (c t) r (u t)∧f (t,u t)=0) ∧
      ContinuousOn u I ∧
      ∀ t∈interior I,∃ v,HasDerivAt u v t∧fderiv ℝ f (t,u t) (1,v)=0:=by
  apply implicit_regular (tube_open r hc)
  · exact fun t ht=>(cert t ht).root
  · intro t ht p hp _
    have g:=diff t ht p hp
    have hq:=inside_closed (show Inside (c t) r p from hp)
    have he:=(on_slice g).unique ((cert t ht).rate p hq)
    exact ⟨g,he.symm ▸ ((cert t ht).nonsingular hq).2⟩
end MT.FlowRoot
end
end

section
section
namespace MT.PE
open Round Set
variable {N k:ℕ} {A:Par N k} {ε:ℝ}
structure Spin (A:Par N k) where
  W:ℝ
  M:ℝ
  c:ℝ
  v:ℝ
  wide:9/8≤ W
  m:0<M
  norm:M^2=4*A.h+(A.e^2*(A.d*W))^2
  slope:A.e^2*(A.d*W)*M+2*(A.h*M^2)≤1/3
  small:M^2<1/4
  large:50≤ N
  hc:0<c
  hv:0<v
  he:0<(Spot.mk (A:=A) true W).e.p
  root:(Spot.mk (A:=A) true W).root c v
  rate:(Spot.mk (A:=A) true W).K c v=0
namespace Spin
variable (O:Spin A)
def P:Wheel:=
  ⟨A.h,A.e^2*(A.d*O.W),O.M,A.hh,by
    have hw:0≤ O.W:=le_trans (by norm_num) O.wide
    have hd:=A.vertical.1
    positivity,O.m,O.norm,O.slope⟩
lemma domain:O.P.Domain:=⟨A.height O.large,O.small,A.away O.wide⟩
def orig:Spot A:=⟨true,O.W⟩
def step:=O.P.S/A.e^2
def w (ε z:ℝ):=A.d*O.W+ε*O.step*z
def site (ε z:ℝ):Spot A:=⟨false,O.w ε z⟩
def value:=ratio N k A.h (Spot.b A) (O.c,A.e*O.v,1,O.orig.z)
lemma diagonal (ε:ℝ):O.orig.z=(O.site ε 0).z:=by
  simp [orig,site,w,Spot.z,Spot.w,Spot.δ]
lemma ready (ε:ℝ) :
    (O.site ε 0).root O.c O.v∧(O.site ε 0).K O.c O.v=0:=
  ⟨Spot.sameRoot O.he (O.diagonal ε) O.root,
   Spot.zeroTurn O.hc O.hv O.he (O.diagonal ε) O.root O.rate rfl⟩
lemma shape (ε z:ℝ):t A.h (O.site ε z).z=O.P.shift ε z:=by
  have h:=Spot.safe A
  have e:=A.he
  unfold t Spot.z
  rw [mul_div_cancel₀ _ h.ne']
  change A.e^2*(1*(A.d*O.W+ε*(O.P.S/A.e^2)*z)) =
    A.e^2*(A.d*O.W)+ε*O.P.S*z
  field_simp
lemma address (ε z:ℝ) :
    (O.site ε z).z=O.P.shift ε z/(1-2*A.h):=by
  rw [← O.shape]
  exact (mul_div_cancel_left₀ _ (Spot.safe A).ne').symm
lemma velocity (ε z:ℝ) :
    HasDerivAt (fun u=>(O.site ε u).z) (ε*O.P.S/(1-2*A.h)) z:=by
  simp_rw [O.address]
  exact (((hasDerivAt_id' z).const_mul (ε*O.P.S)).const_add O.P.t).div_const _ |>.congr_deriv
    (by ring)
structure Range (O:Spin A) (ε:ℝ) where
  orient:ε^2=1
  r:ℝ
  bounds:r∈Icc (0:ℝ) (7/10)
  cap:r≤514/1000+21/100*O.P.t*O.P.M
namespace Range
variable {O} (B:Range O ε)
def T:=O.P.side B.orient
def top:=B.T.Z B.r
def I:=Icc 0 B.top
lemma R {d:ℝ} (h:d∈Icc 0 B.r):d∈Icc (0:ℝ) (7/10):=
  ⟨h.1,h.2.trans B.bounds.2⟩
lemma top_nonneg:0≤ B.top:=by
  have h:=B.T.Zmono (show (0:ℝ)∈Icc 0 (7/10) by constructor <;> norm_num)
    B.bounds B.bounds.1
  rwa [B.T.at_zero] at h
lemma valid {d:ℝ} (h:d∈Icc 0 B.r) :
    3<O.P.center-ε*d∧2*(O.P.center-ε*d)≤ N:=by
  rw [show (N:ℝ)=1/O.P.h from (eq_div_iff A.hh.ne').mpr A.nh]
  exact O.domain.valid B.orient (B.R h) (h.2.trans B.cap)
lemma covers {d:ℝ} (h:d∈Icc 0 B.r):B.T.Z d∈B.I:=by
  have low:=B.T.Zmono (show (0:ℝ)∈Icc 0 (7/10) by constructor <;> norm_num)
    (B.R h) h.1
  rw [B.T.at_zero] at low
  exact ⟨low,B.T.Zmono (B.R h) B.bounds h.2⟩
lemma each {z:ℝ} (h:z∈B.I): ∃ d∈Icc 0 B.r,B.T.Z d=z:=
  ⟨_,O.P.inverse B.orient B.bounds h⟩
end Range
end Spin
end MT.PE
end
section
namespace MT.PE.Spin
open Round Set FlowRoot
variable {N k:ℕ} {A:Par N k} {O:Spin A} {ε:ℝ}
structure Speed where
  lo:ℝ
  hi:ℝ
  k0:ℝ
  k1:ℝ
  lo_pos:0<lo
  hi_pos:0<hi
  k0_nn:0≤ k0
  k1_nn:0≤ k1
structure Limits where
  C:ℝ
  D:ℝ
  c:ℝ
  d:ℝ
  hC:0≤ C
  hD:0≤ D
def point (O:Spin A) (ε z:ℝ) (p:Vec 2):Quad:=
  (p 0,A.e*p 1,1,(O.site ε z).z)
def price (O:Spin A) (ε:ℝ) (p:ℝ × Vec 2):=
  -ε*A.e^2/O.P.S*(O.site ε p.1).K (p.2 0) (p.2 1)
def skew (O:Spin A) (ε:ℝ) (p:ℝ × Vec 2):=
  (O.site ε p.1).z/(A.e*p.2 1)
def Law (O:Spin A) (ε z:ℝ) (p:Vec 2):=
  0<p 0∧0<p 1∧0<(O.site ε z).e.p∧(O.site ε z).root (p 0) (p 1)
structure Line (B:Range O ε) (L:Limits) (J:Speed) where
  u:ℝ → Vec 2
  cnt:ContinuousOn u B.I
  zero:u 0 0=O.c∧u 0 1=O.v
  valid: ∀ z∈B.I,O.Law ε z (u z)
  cap: ∀ z∈B.I,L.c≤ u z 0∧L.d≤ O.P.width ε z/(A.e*u z 1)
  energy_range: ∀ z∈B.I,
    energy N k A.h (Spot.b A) (O.point ε z (u z))∈Icc J.lo J.hi
  price_cnt:ContinuousOn (fun z=>O.price ε (z,u z)) B.I
  slope: ∀ z∈Ioo 0 B.top,∃ v:Vec 2,
    HasDerivAt u v z ∧ |v 0| ≤ L.C ∧
    (∃ d,HasDerivAt (fun t=>O.skew ε (t,u t)) d z ∧ |d| ≤ L.D) ∧
    ∃ p,HasDerivAt (fun t=>O.price ε (t,u t)) p z∧p∈Icc J.k0 J.k1
namespace Line
variable {B:Range O ε} {L:Limits} {J:Speed} (G:Line B L J)
open scoped Classical in
def clip (B:Range O ε) (x:ℝ):=if x∈B.I then x else 0
lemma clip_ok (B:Range O ε) (x:ℝ):clip B x∈B.I:=by
  unfold clip
  split
  · assumption
  · exact ⟨le_rfl,B.top_nonneg⟩
def U (z:ℝ):Base:=
  (O.site ε (clip B z)).base (G.u (clip B z) 0) (G.u (clip B z) 1)
    (G.valid _ (clip_ok B z)).1 (G.valid _ (clip_ok B z)).2.1
    (G.valid _ (clip_ok B z)).2.2.1
def D (z:ℝ):(G.U z).Data where
  w:=O.P.width ε (clip B z)
  hw:=O.P.width_pos ε _
  hs:=by
    change O.P.width ε (clip B z)^2=A.h+(t A.h (O.site ε (clip B z)).z)^2/4
    rw [O.shape]
    exact O.P.width_sq ε _
lemma atPoint {z:ℝ} (hz:z∈B.I):(G.U z).center=O.point ε z (G.u z):=by
  change O.point ε (clip B z) (G.u (clip B z))=_
  simp only [clip,if_pos hz]
lemma atWidth {z:ℝ} (hz:z∈B.I):(G.D z).w=O.P.width ε z:=by
  change O.P.width ε (clip B z)=_
  simp only [clip,if_pos hz]
lemma atShape {z:ℝ} (hz:z∈B.I) :
    t (G.U z).h (G.U z).z=O.P.shift ε z:=by
  change t A.h (O.site ε (clip B z)).z=_
  rw [O.shape]
  simp only [clip,if_pos hz]
lemma origin:(G.U 0).center=(O.c,A.e*O.v,1,O.orig.z):=by
  rw [G.atPoint (show (0:ℝ)∈B.I from ⟨le_rfl,B.top_nonneg⟩)]
  unfold point
  rw [G.zero.1,G.zero.2,O.diagonal ε]
lemma vel {z:ℝ} (hz:z∈Ioo 0 B.top): ∃ c l u:ℝ,
    HasDerivAt (fun t=>(G.U t).center) (c,l,0,u) z∧(1-2*A.h)*u=ε*O.P.S:=by
  obtain ⟨v,hv,_⟩:=G.slope z hz
  have p:=hasDerivAt_pi.mp hv
  refine ⟨v 0,A.e*v 1,ε*O.P.S/(1-2*A.h),?_,mul_div_cancel₀ _ (Spot.safe A).ne'⟩
  have d:=(p 0).prodMk (((p 1).const_mul A.e).prodMk
    ((hasDerivAt_const z (1:ℝ)).prodMk (O.velocity ε z)))
  apply d.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hz.1 hz.2] with t ht
  exact G.atPoint ht
lemma smooth:ContinuousOn (fun z=>(G.U z).center) B.I:=by
  have a:ContinuousOn (fun z=>(O.site ε z).z) B.I:=
    fun z _=>(O.velocity _ z).continuousAt.continuousWithinAt
  have p (i:Fin 2):=((continuous_apply i).comp_continuousOn G.cnt)
  exact ((p 0).prodMk ((continuousOn_const.mul (p 1)).prodMk
    (continuousOn_const.prodMk a))).congr (fun _ hz=>G.atPoint hz)
lemma physical {z:ℝ} (hz:z∈B.I) :
    (G.U z).Critical N k (ratio N k A.h (Spot.b A) (G.U z).center)
      (ε*O.P.S*O.price ε (z,G.u z)):=by
  have h:=G.valid (clip B z) (clip_ok B z)
  have t:=(O.site ε (clip B z)).critical _ _ h.1 h.2.1 h.2.2.1 h.2.2.2
  have eq:ε*O.P.S*O.price ε (z,G.u z) =
      -A.e^2*(O.site ε (clip B z)).δ*
        (O.site ε (clip B z)).K (G.u (clip B z) 0) (G.u (clip B z) 1):=by
    have hm:=O.P.pos
    rw [show clip B z=z by simp [clip,hz],show (O.site ε z).δ=1 by simp [site,Spot.δ]]
    change ε*O.P.S*(-ε*A.e^2/O.P.S*(O.site ε z).K (G.u z 0) (G.u z 1))=_
    field_simp
    ring_nf
    rw [B.orient]
    ring
  rw [eq]
  exact t
def path (C : ℝ → Tariff) : Flow N k O.P.center ε O.P.S O.value where
  orient := B.orient
  hS := O.P.pos.le
  h := A.h
  b := Spot.b A
  hn := (eq_div_iff A.hh.ne').mpr A.nh
  r := B.r
  hr := B.bounds.1
  hR := le_trans B.bounds.2 (by norm_num)
  Z := B.T.Z
  z0 := B.T.at_zero
  zmono := fun _ hx _ hy => B.T.Zmono (B.R hx) (B.R hy)
  U := G.U
  Ub := fun _ => ⟨rfl,rfl⟩
  D := G.D
  C := C
  hs := fun _ h => B.valid h
  ht := by
    intro d hd
    unfold Base.j0
    rw [G.atShape (B.covers hd),G.atWidth (B.covers hd)]
    exact (O.P.count B.orient (B.R hd)).trans (by unfold Range.T;rw [O.P.width_eq B.orient (B.R hd)];rfl)
  K := fun z => O.price ε (z,G.u z)
  κ := deriv (fun z => O.price ε (z,G.u z))
  K0 := by change -ε*A.e^2/O.P.S*(O.site ε 0).K (G.u 0 0) (G.u 0 1)=0
           rw [G.zero.1,G.zero.2,(O.ready ε).2,mul_zero]
  v0 := by rw [G.origin];rfl
  hU := G.smooth
  hK := G.price_cnt
  dU := fun _ hz => G.vel hz
  dK := by
    intro z hz
    obtain ⟨v,_,_,_,p,h,_⟩ := G.slope z hz
    exact h.differentiableAt.hasDerivAt
  critical := fun _ hz => G.physical hz
  ml := J.lo
  mh := J.hi
  kl := J.k0
  kh := J.k1
  ml0 := J.lo_pos
  mh0 := J.hi_pos
  kl0 := J.k0_nn
  kh0 := J.k1_nn
  hm := by
    intro z hz
    rw [G.atPoint (Ioo_subset_Icc_self hz)]
    exact G.energy_range z (Ioo_subset_Icc_self hz)
  hκ := by
    intro z hz
    obtain ⟨v,_,_,_,p,h,b⟩ := G.slope z hz
    rw [h.deriv]
    exact b
def envelope (C:ℝ → Tariff):Flow.Envelope (G.path C) where
  T:=B.T
  inside:=B.bounds.2
  matchZ:=fun _ _=>rfl
  shape:=by
    intro d hd
    change 4*(G.D (B.T.Z d)).w^3*(B.T.Q d)^3=O.P.S
    rw [G.atWidth (B.covers hd)]
    change 4*(O.P.width ε ((O.P.side B.orient).Z d))^3*_=_
    rw [O.P.width_eq B.orient (B.R hd)]
    exact O.P.spread B.orient (B.R hd)
end Line
end MT.PE.Spin
end
section
namespace MT.PE.Spin
open Round Set FlowRoot
variable {N k:ℕ} {A:Par N k} {O:Spin A} {ε:ℝ}
variable {L:Limits} {J:Speed} {B:Range O ε}
namespace Line
variable (G:Line B L J)
lemma in_c {z:ℝ} (hz:z∈B.I):(G.U z).c=G.u z 0:=
  congrArg Prod.fst (G.atPoint hz)
lemma in_d {z:ℝ} (hz:z∈B.I):(G.U z).z/(G.U z).l=O.skew ε (z,G.u z):=
  congrArg (fun p:Quad=>p.2.2.2/p.2.1) (G.atPoint hz)
def first:Flow.Control (fun z=>(G.U z).c) B.top L.C where
  cnt:=((continuous_apply 0).comp_continuousOn G.cnt).congr (fun _ h=>G.in_c h)
  pos:=L.hC
  deriv:=by
    intro z hz
    obtain ⟨v,hv,vc,_⟩:=G.slope z hz
    refine ⟨v 0,((hasDerivAt_pi.mp hv) 0).congr_of_eventuallyEq ?_,vc⟩
    filter_upwards [Icc_mem_nhds hz.1 hz.2] with t ht
    exact G.in_c ht
def second:Flow.Control (fun z=>(G.U z).z/(G.U z).l) B.top L.D where
  cnt:=by
    have h:ContinuousOn (fun z=>(O.site ε z).z) B.I:=
      fun z _=>(O.velocity ε z).continuousAt.continuousWithinAt
    have g:ContinuousOn (fun z=>A.e*G.u z 1) B.I:=
      continuousOn_const.mul ((continuous_apply 1).comp_continuousOn G.cnt)
    exact (h.div g (fun z hz=>(mul_pos A.he (G.valid z hz).2.1).ne')).congr
      (fun _ hz=>G.in_d hz)
  pos:=L.hD
  deriv:=by
    intro z hz
    obtain ⟨_,_,_,⟨d,hd,dv⟩,_⟩:=G.slope z hz
    refine ⟨d,hd.congr_of_eventuallyEq ?_,dv⟩
    filter_upwards [Icc_mem_nhds hz.1 hz.2] with t ht
    exact G.in_d ht
lemma both {z:ℝ} (hz:z∈B.I) :
    L.c≤(G.U z).c∧L.d≤(G.D z).w/(G.U z).l:=by
  have h:(G.U z).l=A.e*G.u z 1:=congrArg (fun q:Quad=>q.2.1) (G.atPoint hz)
  rw [G.in_c hz,G.atWidth hz,h]
  exact G.cap z hz
end Line
variable {BX:Range O 1} {BY:Range O (-1)} {I:Speed}
def guard (X:Line BX L J) (Y:Line BY L I)
    (C D:ℝ → Tariff)
    (hx:512*Real.sqrt A.h*(L.C*(BX.top+BY.top))≤(1-A.h)*(2*L.c))
    (hy:12*(L.D*(BX.top+BY.top))≤2*L.d) :
    Flow.Guard (X.path C) (Y.path D) where
  C:=L.C
  D:=L.D
  c:=L.c
  d:=L.d
  same:=⟨rfl,rfl⟩
  meet:=X.origin.trans Y.origin.symm
  xc:=X.first
  yc:=Y.first
  xd:=X.second
  yd:=Y.second
  xp:=fun _ h=>X.both h
  yp:=fun _ h=>Y.both h
  hx:=hx
  hy:=hy
end MT.PE.Spin
end
end

section
section
namespace MT.PE.Spin
open Round Set
variable {N k:ℕ} {A:Par N k} {O:Spin A} {ε:ℝ}
lemma step_pos (O:Spin A):0<O.step:=div_pos O.P.pos (pow_pos A.he _)
structure Motion (O:Spin A) where
  C:ℝ
  D:ℝ
  c:ℝ
  v:ℝ
  q:ℝ
  hC:0≤ C
  hD:0≤ D
  vv:0<v
  qq:0<q
  rad:1+O.P.t*O.P.M*(7/10)≤ q^2
namespace Motion
variable (L:Motion O)
def bounds:Limits where
  C:=O.step*L.C
  D:=A.e*O.step/(1-2*A.h)*L.D
  c:=L.c
  d:=O.M/(2*L.q)/(A.e*L.v)
  hC:=mul_nonneg O.step_pos.le L.hC
  hD:=mul_nonneg (div_pos (mul_pos A.he O.step_pos) (Spot.safe A)).le L.hD
lemma width {B:Range O ε} {z:ℝ} (hz:z∈B.I):O.M/(2*L.q)≤ O.P.width ε z:=by
  obtain ⟨d,hd,rfl⟩:=B.each hz
  change _≤ O.P.width ε ((O.P.side B.orient).Z d)
  rw [O.P.width_eq B.orient (B.R hd)]
  have hp:=O.P.ht
  have hm:=O.P.hM
  have hh:=O.P.hh
  have he: -1≤ε:=by nlinarith only [B.orient]
  have hs:B.T.Q d^2=1-ε*O.P.t*O.P.M*d-O.P.h*O.P.M^2*d^2:=B.T.qsq (B.R hd)
  have h1:B.T.Q d≤ L.q:=by
    have hg:=mul_le_mul_of_nonneg_left (B.R hd).2 (mul_nonneg hp hm.le)
    have hu:=mul_le_mul_of_nonneg_right he (mul_nonneg (mul_nonneg hp hm.le) hd.1)
    nlinarith only [hs,hg,hu,L.rad,L.qq,show 0≤ O.P.h*O.P.M^2*d^2 by positivity]
  exact div_le_div_of_nonneg_left O.m.le (mul_pos (by norm_num) (B.T.qpos (B.R hd)))
    (mul_le_mul_of_nonneg_left h1 (by norm_num))
lemma local_cap {B:Range O ε} {z:ℝ} (hz:z∈B.I) {v:ℝ} (hv:0<v) (h:v≤ L.v) :
    L.bounds.d≤ O.P.width ε z/(A.e*v):=
  div_le_div₀ (O.P.width_pos ε z).le (L.width hz) (mul_pos A.he hv)
    (mul_le_mul_of_nonneg_left h A.he.le)
lemma cap_c {z:ℝ} (hz:0≤ z)
    (hk:256*Real.sqrt (1/50)*L.C*O.step*z≤(1-A.h)*L.c) :
    512*Real.sqrt A.h*(L.bounds.C*z)≤(1-A.h)*(2*L.bounds.c):=by
  have sq:=Real.sqrt_le_sqrt (A.height O.large)
  have hc:=L.hC
  have he:=O.step_pos
  change 512*_*(O.step*L.C*z)≤_*(2*L.c)
  linear_combination 2*hk+512*(O.step*L.C*z)*sq
lemma cap_d {z:ℝ}
    (hk:6*O.M^2*z*L.D*L.v*L.q≤1-2*A.h) :
    12*(L.bounds.D*z)≤2*L.bounds.d:=by
  have hv:=L.vv
  have hq:=L.qq
  have hs:=Spot.safe A
  have he:=A.he
  have hm:=O.m
  change 12*(A.e*(O.M^3/2/A.e^2)/(1-2*A.h)*L.D*z)≤2*(O.M/(2*L.q)/(A.e*L.v))
  field_simp
  nlinarith only [hk,mul_le_mul_of_nonneg_left hk hm.le]
end Motion
end MT.PE.Spin
end
section
namespace MT.PE
open FlowRoot Set Round
variable {N k:ℕ} {A:Par N k} {O:Spin A} {ε:ℝ}
namespace Spot
variable (X:Spot A)
def equations (c v:ℝ):Vec 2:=
  ![X.coeff.first A.e A.d X.w c v,X.coeff.second A.e A.d X.w c v/X.coeff.P]
lemma norm_pos:0<X.coeff.P:=by
  have h:=A.hk
  have hn:=A.hn
  have h₁:0<(N.choose k:ℝ):=Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h₂:0<((N-2*1).choose (k-1):ℝ):=Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  change 0<(A.pCell 1).p
  rw [A.p_at (by decide)]
  unfold P MS.pc
  positivity
lemma ok (c v:ℝ):X.equations c v=0↔X.root c v:=by
  constructor
  · intro h
    have e:X.coeff.second A.e A.d X.w c v/X.coeff.P=0:=congrFun h 1
    exact ⟨congrFun h 0,(div_eq_zero_iff.mp e).resolve_right X.norm_pos.ne'⟩
  · rintro ⟨a,b⟩
    ext i
    fin_cases i <;> simp [equations,a,b]
def centralEq (A:Par N k) (p:Vec 3):Vec 3:=
  let X:=Spot.mk (A:=A) true (p 2)
  ![X.equations (p 0) (p 1) 0,X.equations (p 0) (p 1) 1,X.K (p 0) (p 1)]
lemma central_zero {p:Vec 3} (hp:centralEq A p=0) :
    (Spot.mk (A:=A) true (p 2)).root (p 0) (p 1) ∧
    (Spot.mk (A:=A) true (p 2)).K (p 0) (p 1)=0:=by
  refine ⟨?_,congrFun hp 2⟩
  apply (ok _ _ _).mp
  ext i
  fin_cases i
  · exact congrFun hp 0
  · exact congrFun hp 1
end Spot
namespace Spin
structure Hub (A:Par N k) where
  center:Vec 3
  radius:Vec 3
  test:Proof (Spot.centralEq A) center radius
  minN:50≤ N
  M:ℝ → ℝ
  law: ∀ p,Inside center radius p →
    9/8≤ p 2∧0<M (p 2) ∧
    M (p 2)^2=4*A.h+(A.e^2*(A.d*p 2))^2 ∧
    A.e^2*(A.d*p 2)*M (p 2)+2*(A.h*M (p 2)^2)≤1/3 ∧
    M (p 2)^2<1/4∧0<p 0∧0<p 1∧0<(Spot.mk (A:=A) true (p 2)).e.p
lemma Hub.spin (H:Hub A) :
    ∃ O:Spin A,Inside H.center H.radius ![O.c,O.v,O.W]∧O.M=H.M O.W:=by
  obtain ⟨p,⟨hp,he⟩,_⟩:=H.test.root
  obtain ⟨a,b,c,d,e,f,g,h⟩:=H.law p hp
  obtain ⟨s,t⟩:=Spot.central_zero he
  have hh: ![p 0,p 1,p 2]=p:=by ext i;fin_cases i <;> rfl
  exact ⟨⟨p 2,H.M (p 2),p 0,p 1,a,b,c,d,e,H.minN,f,g,h,s,t⟩,by rw [hh];exact hp,rfl⟩
def sys (O:Spin A) (ε:ℝ) (p:ℝ × Vec 2):Vec 2:=
  (O.site ε p.1).equations (p.2 0) (p.2 1)
lemma sys_zero (O:Spin A) (ε:ℝ):O.sys ε (0,![O.c,O.v])=0:=
  (Spot.ok _ _ _).mpr (O.ready ε).1
end Spin
end MT.PE
end
section
namespace MT.PE.Spin
open Set Round FlowRoot
variable {N k:ℕ} {A:Par N k} {O:Spin A} {ε:ℝ}
variable {B:Range O ε} {J:Speed} {L:Limits}
structure Tube (B:Range O ε) where
  c:ℝ → Vec 2
  r:Vec 2
  cnt:Continuous c
  test: ∀ z∈B.I,Proof (fun p=>O.sys ε (z,p)) (c z) r
  tag:Inside (c 0) r ![O.c,O.v]
  smooth: ∀ z∈B.I,∀ p,Inside (c z) r p → ContDiffAt ℝ 1 (O.sys ε) (z,p)
structure Track (T:Tube B) (L:Limits) (J:Speed):Prop where
  valid: ∀ z∈B.I,∀ p,Inside (T.c z) T.r p → O.sys ε (z,p)=0 →
    0<p 0∧0<p 1∧0<(O.site ε z).e.p
  cap: ∀ z∈B.I,∀ p,Inside (T.c z) T.r p → O.sys ε (z,p)=0 →
    L.c≤ p 0∧L.d≤ O.P.width ε z/(A.e*p 1)
  enclosure: ∀ z∈B.I,∀ p,Inside (T.c z) T.r p → O.sys ε (z,p)=0 →
    energy N k A.h (Spot.b A) (O.point ε z p)∈Icc J.lo J.hi
  differentiable: ∀ z∈B.I,∀ p,Inside (T.c z) T.r p → O.sys ε (z,p)=0 →
    DifferentiableAt ℝ (O.price ε) (z,p)∧DifferentiableAt ℝ (O.skew ε) (z,p)
  rates: ∀ z∈B.I,∀ p,Inside (T.c z) T.r p → O.sys ε (z,p)=0 →
    ∀ v,fderiv ℝ (O.sys ε) (z,p) (1,v)=0 →
      |v 0| ≤ L.C ∧ |fderiv ℝ (O.skew ε) (z,p) (1,v)| ≤ L.D ∧
      fderiv ℝ (O.price ε) (z,p) (1,v)∈Icc J.k0 J.k1
theorem Track.path {T:Tube B} (H:Track T L J) :
    ∃ G:Line B L J,∀ z∈B.I,Inside (T.c z) T.r (G.u z):=by
  obtain ⟨u,hu,c,d⟩:=follow T.cnt T.test T.smooth
  have h0:(0:ℝ)∈B.I:=⟨le_rfl,B.top_nonneg⟩
  have hx:u 0 = ![O.c,O.v]:=(T.test 0 h0).root.unique (hu 0 h0) ⟨T.tag,O.sys_zero ε⟩
  have hi (z:ℝ) (hz:z∈B.I):=(hu z hz).1
  have he (z:ℝ) (hz:z∈B.I):=(hu z hz).2
  refine ⟨⟨u,c,⟨congrFun hx 0,congrFun hx 1⟩,?_,?_,?_,?_,?_⟩,hi⟩
  · intro z hz
    obtain ⟨a,b,g⟩:=H.valid z hz _ (hi z hz) (he z hz)
    exact ⟨a,b,g,(Spot.ok _ _ _).mp (he z hz)⟩
  · exact fun z hz=>H.cap z hz _ (hi z hz) (he z hz)
  · exact fun z hz=>H.enclosure z hz _ (hi z hz) (he z hz)
  · intro z hz
    have ht:=H.differentiable z hz _ (hi z hz) (he z hz)
    exact ht.1.continuousAt.comp_continuousWithinAt_of_eq
      ((continuousOn_id.prodMk c) z hz) rfl
  · intro z hz
    have hf:z∈B.I:=Ioo_subset_Icc_self hz
    obtain ⟨v,hv,sv⟩:=d z (show z∈interior (Icc 0 B.top) by rw [interior_Icc];exact hz)
    have ht:=H.differentiable z hf _ (hi z hf) (he z hf)
    have hr:=H.rates z hf _ (hi z hf) (he z hf) v sv
    have ht' := (hasDerivAt_id' z).prodMk hv
    have ds:=ht.2.hasFDerivAt.comp_hasDerivAt z ht'
    have dp:=ht.1.hasFDerivAt.comp_hasDerivAt z ht'
    exact ⟨v,hv,hr.1,⟨_,ds,hr.2.1⟩,_,dp,hr.2.2⟩
end MT.PE.Spin
end
section
namespace MT.PE.Spin
open Set Round FlowRoot Pivot
variable {N k:ℕ} {A:Par N k} {O:Spin A} {ε:ℝ}
variable {B:Range O ε} {J:Speed} {L:Limits}
def Toll (T:Tube B) (J:Speed) (C:ℝ → Tariff)
    (f:Tariff → Device → ℝ → ℝ → Form):=
  ∀ d∈Icc 0 B.r,
  let z:=B.T.Z d
  ∀ x,Inside (T.c z) T.r x → O.Law ε z x →
  ∀ P:Base,∀ D:P.Data,P.h=A.h → P.b=Spot.b A →
    P.center=O.point ε z x → D.w=O.P.width ε z →
  let M:=ratio N k A.h (Spot.b A) P.center
  let G:=f (C d) D.device N (O.P.center-ε*d)
  ∃ d',d≤ d' ∧ d' ≤ B.r ∧
    Nonempty (P.Sample (axisGap N k M)) ∧
    Nonempty (P.Sample (fun y=>axisGap N k M y -
      (2*D.w)^6*(J.k1*B.T.W d'/4)*G y))
lemma collect {T:Tube B} {C:ℝ → Tariff}
    {f:Tariff → Device → ℝ → ℝ → Form} (h:Toll T J C f)
    (G:Line B L J) (hi: ∀ z∈B.I,Inside (T.c z) T.r (G.u z)) :
    ∀ d∈Icc 0 B.r,(G.envelope C).Entry d
      (f (C d) (G.D (B.T.Z d)).device N (O.P.center-ε*d)):=by
  intro d hd
  have hz:=B.covers hd
  exact h d hd _ (hi _ hz) (G.valid _ hz) _ (G.D _) rfl rfl (G.atPoint hz) (G.atWidth hz)
variable {X:Range O 1} {Y:Range O (-1)} {I:Speed}
def Door (X:Range O 1) (Y:Range O (-1)) (I J:Speed):=
  (1≤ X.r+Y.r ∧
   J.k1*(Y.T.Z (1-X.r)*I.hi)^2≤ I.k0*(X.top*J.lo)^2 ∧
   I.k1*(X.T.Z (1-Y.r)*J.hi)^2≤ J.k0*(Y.top*I.lo)^2) ∨
  (658*(O.M^2+O.P.t*O.M)≤200∧200≤742*(O.M^2+O.P.t*O.M) ∧
   X.r=45/100∧Y.r=50/100 ∧
   J.k1*(Y.T.Z (42/100)*I.hi)^2≤ I.k0*(X.top*J.lo)^2 ∧
   I.k1*(X.T.Z (42/100)*J.hi)^2≤ J.k0*(Y.top*I.lo)^2)
lemma near (O:Spin A)
    (l:658*(O.M^2+O.P.t*O.M)≤200)
    (u:200≤742*(O.M^2+O.P.t*O.M)) :
    |O.P.center-(7:ℕ)| ≤ 42/100:=by
  have m:=O.m
  have hh:=A.hh
  have h:O.P.center*(O.M^2+O.P.t*O.M)=2:=by
    change ((1-O.P.t/O.M)/(2*A.h))*_=_
    have n:O.M^2=4*A.h+O.P.t^2:=O.norm
    field_simp
    linear_combination n
  have z:0<O.M^2+O.P.t*O.M:=by have:=O.P.ht;positivity
  norm_num
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_right _ z
    linarith only [l,h]
  · apply le_of_mul_le_mul_right _ z
    linarith only [u,h]
lemma Door.allow (g:Door X Y I J)
    (U:Line X L I) (V:Line Y L J) (C D:ℝ → Tariff)
    (hk:4≤ k) (hn:2*k≤ N) :
    Arc.Gate ((U.path C).branch hk hn) ((V.path D).branch hk hn):=by
  rcases g with a|⟨l,u,hx,hy,s,t⟩
  · exact Or.inl a
  right
  refine ⟨7,42/100,by decide,near O l u,?_,?_,?_,?_,s,t⟩
  · change (42:ℝ)/100≤ X.r
    rw [hx];norm_num
  · change (42:ℝ)/100≤ Y.r
    rw [hy];norm_num
  · change X.r+42/100≤1
    rw [hx];norm_num
  · change Y.r+42/100≤1
    rw [hy];norm_num
structure Program (O:Spin A) where
  X:Range O 1
  Y:Range O (-1)
  I:Speed
  J:Speed
  M:Motion O
  left:Tube X
  right:Tube Y
  c:ℝ → Tariff
  d:ℝ → Tariff
  lower:Track left M.bounds I
  upper:Track right M.bounds J
  choice:Door X Y I J
  checkC:256*Real.sqrt (1/50)*M.C*O.step*(X.top+Y.top)≤(1-A.h)*M.c
  checkD:6*O.M^2*(X.top+Y.top)*M.D*M.v*M.q≤1-2*A.h
  low:Toll left I c Tariff.low
  high:Toll right J d Tariff.high
theorem Program.checked (P:Program O) :
    Nonempty (Flow.Envelope.Check N k A.hk (by have:=A.hn;omega)):=by
  obtain ⟨U,hu⟩:=P.lower.path
  obtain ⟨V,hv⟩:=P.upper.path
  have h:=add_nonneg P.X.top_nonneg P.Y.top_nonneg
  exact ⟨⟨O.P.center,O.P.S,O.value,U.path P.c,V.path P.d,
    P.choice.allow U V P.c P.d _ _,
    guard U V P.c P.d (P.M.cap_c h P.checkC) (P.M.cap_d P.checkD),
    U.envelope P.c,V.envelope P.d,collect P.low U hu,collect P.high V hv⟩⟩
end MT.PE.Spin
end
end

section
section
namespace MT.PE.Spin
open Round Set FlowRoot
variable {N k:ℕ} {A:Par N k} {O:Spin A} {ε z:ℝ}
structure Part where
  c:ℝ
  v:ℝ
  w:ℝ
def Part.apply (g:Part) (s x y:ℝ):=g.c*x+g.v*y+g.w*s
structure Jacobian where
  f:Part
  g:Part
  k:Part
namespace Jacobian
variable (D:Jacobian)
def det:=D.f.c*D.g.v-D.g.c*D.f.v
def cw:=(D.f.v*D.g.w-D.f.w*D.g.v)/D.det
def vw:=(D.f.w*D.g.c-D.f.c*D.g.w)/D.det
def kw:=D.k.apply 1 D.cw D.vw
def slack (w v:ℝ):=(v-w*D.vw)/v^2
lemma forced (hd:D.det≠0) {s a b:ℝ}
    (f:D.f.apply s a b=0) (g:D.g.apply s a b=0) :
    a=s*D.cw∧b=s*D.vw:=by
  unfold Part.apply at f g
  constructor
  · unfold cw
    field_simp
    unfold det
    linear_combination D.g.v*f-D.f.v*g
  · unfold vw
    field_simp
    unfold det
    linear_combination D.f.c*g-D.g.c*f
structure Correct (D:Jacobian) (O:Spin A) (ε z:ℝ) (p:Vec 2):Prop where
  df: ∀ x,fderiv ℝ (O.sys ε) (z,p) (1,x) =
    ![D.f.apply (ε*O.step) (x 0) (x 1),D.g.apply (ε*O.step) (x 0) (x 1)]
  dk: ∀ x,fderiv ℝ (O.price ε) (z,p) (1,x) =
    -ε*A.e^2/O.P.S*D.k.apply (ε*O.step) (x 0) (x 1)
  nz:D.det≠0
structure Safe (D:Jacobian) (L:Motion O) (J:Speed) (z ε:ℝ) (p:Vec 2):Prop where
  c: |D.cw| ≤ L.C
  d: |D.slack (O.w ε z) (p 1)| ≤ L.D
  k: -D.kw∈Icc J.k0 J.k1
variable {D:Jacobian} {p:Vec 2}
lemma Correct.speed (d:D.Correct O ε z p) (v:Vec 2)
    (hv:fderiv ℝ (O.sys ε) (z,p) (1,v)=0) :
    v 0=ε*O.step*D.cw∧v 1=ε*O.step*D.vw:=by
  rw [d.df] at hv
  exact D.forced d.nz (congrFun hv 0) (congrFun hv 1)
lemma Correct.price (d:D.Correct O ε z p) (he:ε^2=1) (v:Vec 2)
    (hv:fderiv ℝ (O.sys ε) (z,p) (1,v)=0) :
    fderiv ℝ (O.price ε) (z,p) (1,v) = -D.kw:=by
  obtain ⟨a,b⟩:=d.speed v hv
  have h:=O.P.pos
  have h' := A.he
  rw [d.dk,a,b,kw,Part.apply,Part.apply,step]
  field_simp
  ring_nf
  rw [he]
  ring
lemma Correct.skew (d:D.Correct O ε z p) (hp:0<p 1) (v:Vec 2)
    (hv:fderiv ℝ (O.sys ε) (z,p) (1,v)=0)
    (hf:DifferentiableAt ℝ (O.skew ε) (z,p)) :
    fderiv ℝ (O.skew ε) (z,p) (1,v) =
      ε*(A.e*O.step/(1-2*A.h))*D.slack (O.w ε z) (p 1):=by
  have dz:=(hasDerivAt_id' (0:ℝ)).const_add z
  have dp:HasDerivAt (fun t:ℝ=>p+t • v) v 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  have hf' : HasFDerivAt (O.skew ε) (fderiv ℝ (O.skew ε) (z,p))
      (z+0,p+(0:ℝ) • v):=by simpa using hf.hasFDerivAt
  have hs:=hf'.comp_hasDerivAt 0 (dz.prodMk dp)
  have dz' := (O.velocity ε (z+0)).comp 0 dz
  have dp' := ((hasDerivAt_pi.mp dp) 1).const_mul A.e
  have vn:A.e*(p+(0:ℝ) • v) 1≠0:=by simpa using (mul_pos A.he hp).ne'
  have hk:=dz'.div dp' vn
  have eq:=hs.unique hk
  simp only [Function.comp_apply,add_zero,zero_smul,mul_one] at eq
  rw [eq,(d.speed v hv).2]
  have hz:(O.site ε z).z=A.e^2*O.w ε z/(1-2*A.h):=by
    simp [Spot.z,Spot.w,Spot.δ,site]
  rw [hz]
  have sp:=Spot.safe A
  have hp' := O.P.pos
  have he:=A.he
  unfold slack step
  field_simp
lemma Certified {L:Motion O} {J:Speed}
    (d:D.Correct O ε z p) (s:D.Safe L J z ε p) (he:ε^2=1) (hp:0<p 1)
    (hf:DifferentiableAt ℝ (O.skew ε) (z,p))
    (v:Vec 2) (hv:fderiv ℝ (O.sys ε) (z,p) (1,v)=0) :
    |v 0| ≤ L.bounds.C ∧ |fderiv ℝ (O.skew ε) (z,p) (1,v)| ≤ L.bounds.D ∧
      fderiv ℝ (O.price ε) (z,p) (1,v)∈Icc J.k0 J.k1:=by
  have ha: |ε| = 1:=by nlinarith only [he,sq_abs ε,abs_nonneg ε]
  refine ⟨?_,?_,(d.price he v hv).symm ▸ s.k⟩
  · rw [(d.speed v hv).1,abs_mul,abs_mul,ha,one_mul,abs_of_pos O.step_pos]
    exact mul_le_mul_of_nonneg_left s.c O.step_pos.le
  · have gh:=div_pos (mul_pos A.he O.step_pos) (Spot.safe A)
    rw [d.skew hp v hv hf,abs_mul,abs_mul,ha,one_mul,abs_of_pos gh]
    exact mul_le_mul_of_nonneg_left s.d gh.le
end Jacobian
end MT.PE.Spin
end
end

section
section
namespace MT.PE.Spin
open Set Round FlowRoot
variable {N k:ℕ} {A:Par N k} {O:Spin A} {ε z:ℝ} {x:Vec 2}
def measure (O:Spin A) (ε z:ℝ) (x:Vec 2):=
  (O.site ε z).coeff.m A.e (x 0) (x 1)
def actual (O:Spin A) (ε z:ℝ) (x:Vec 2):=
  let Y:=(O.site ε z).coeff.Y A.e A.d (O.w ε z) (x 0) (x 1)
  1+(Y-O.measure ε z x)/O.measure ε z x
lemma measure_at (g:O.Law ε z x) :
    energy N k A.h (Spot.b A) (O.point ε z x)=O.measure ε z x:=by
  let X:=O.site ε z
  let P:=X.base (x 0) (x 1) g.1 g.2.1 g.2.2.1
  change energy N k P.h P.b P.center=_
  rw [P.en (by have:=A.hn;omega)]
  change (Spot.value A X.z).second (x 0) (A.e*x 1) 1=_
  rw [X.table]
  exact Regular.energy_eq _ _ _ _ _ _
lemma ratio_at (g:O.Law ε z x) :
    ratio N k A.h (Spot.b A) (O.point ε z x)=O.actual ε z x:=by
  have hk:k≤ N:=by have:=A.hn;omega
  let X:=O.site ε z
  let P:=X.base (x 0) (x 1) g.1 g.2.1 g.2.2.1
  let R:=X.input (x 0) (x 1) g.1 g.2.1 g.2.2.1
  have hm:0<O.measure ε z x:=by
    rw [← measure_at g]
    exact P.energy_pos hk
  change ratio N k P.h P.b P.center=_
  rw [(R.critical hk g.2.2.2).ratio_at hk]
  have w:X.w=O.w ε z:=by simp [X,Spot.w,Spot.δ,site]
  change X.coeff.Y A.e A.d X.w (x 0) (x 1)/O.measure ε z x=_
  rw [w]
  change _=1+(X.coeff.Y A.e A.d (O.w ε z) (x 0) (x 1)-O.measure ε z x)/_
  field_simp
  ring
structure Reading (O:Spin A) (L:Motion O) (J:Speed)
    (ε z:ℝ) (x:Vec 2):Prop where
  c:0<x 0
  v:0<x 1
  e:0<(O.site ε z).e.p
  mc:L.c≤ x 0
  mv:x 1≤ L.v
  m:O.measure ε z x∈Icc J.lo J.hi
  diff:DifferentiableAt ℝ (O.price ε) (z,x)∧DifferentiableAt ℝ (O.skew ε) (z,x)
  jac: ∃ D:Jacobian,D.Correct O ε z x∧D.Safe L J z ε x
theorem metered {B:Range O ε} {L:Motion O} {J:Speed} {T:Tube B}
    (e: ∀ d∈Icc 0 B.r,∀ x,Inside (T.c (B.T.Z d)) T.r x →
      Reading O L J ε (B.T.Z d) x) :
    Track T L.bounds J:=by
  have m (z:ℝ) (hz:z∈B.I) (x:Vec 2) (hx:Inside (T.c z) T.r x) :
      Reading O L J ε z x:=by
    obtain ⟨d,hd,rfl⟩:=B.each hz
    exact e d hd x hx
  constructor
  · intro z hz x hx _
    have g:=m z hz x hx
    exact ⟨g.c,g.v,g.e⟩
  · intro z hz x hx _
    have g:=m z hz x hx
    exact ⟨g.mc,L.local_cap hz g.v g.mv⟩
  · intro z hz x hx hf
    have g:=m z hz x hx
    have gl:O.Law ε z x:=⟨g.c,g.v,g.e,(Spot.ok _ _ _).mp hf⟩
    rw [measure_at gl]
    exact g.m
  · exact fun z hz x hx _=>(m z hz x hx).diff
  · intro z hz x hx _
    have g:=m z hz x hx
    obtain ⟨D,h,s⟩:=g.jac
    exact Jacobian.Certified h s B.orient g.v g.diff.2
end MT.PE.Spin
end
end

section
section
namespace MT.PE.Mid
open Pivot
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
structure Wts where
  z0:ℝ
  z3:ℝ
  z6:ℝ
  z7:ℝ
  z10:ℝ
  z15:ℝ
  z21:ℝ
  z22:ℝ
  z23:ℝ
  z24:ℝ
  z25:ℝ
  z27:ℝ
  z28:ℝ
  z29:ℝ
  z30:ℝ
  z31:ℝ
  D:ℝ
  L:ℝ
  Q:ℝ
  B:ℝ
  W:ℝ
namespace Wts
variable (Z:Wts)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
def mat (x y:ℝ):Pivot.Matrix:=
  ⟨x,Z.z3,⟨y,Z.z7,Z.z10⟩,Z.z15,
    ⟨⟨⟨Z.z25/2,Z.z22,Z.z21⟩,Z.z27,Z.z23,Z.z29⟩,Z.z28,Z.z24,Z.z30,Z.z31⟩,
    Z.z25/2,Z.D,⟨Z.L,Z.Q,Z.B⟩,Z.W⟩
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
def full:Pivot.Matrix:=Z.mat Z.z0 Z.z6
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem restored (P:Mk) (h N x y:ℝ) (G:Row) :
    restore P N (Z.z0-x) (h*(Z.z6-y)) ((Z.mat x y).form P h N) G =
      Z.full.form P h N G:=by
  simp only [restore,Pivot.Matrix.form,mat,full,S2.dot,Mk.lineM,Mk.data2]
  ring
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
def factor (C:ℝ):ℕ → ℝ
  | 0 => C^4
  | 1 | 2 => C^2
  | 5 | 9 | 10 | 17 | 18 => C
  | _ => 1
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
lemma nonzero {c:ℝ} (hc:0<c) (i:ℕ):factor c i≠0:=by
  unfold factor
  split <;> positivity
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
def scaled (C:ℝ) (F:Form) (i:ℕ):=factor C i*F (atom i)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
def entry (P:Mk) (h:ℝ):ℕ → ℝ
  | 3 => (-2*P.R/P.E)*Z.z3 +
      (2*h^2)*Z.z23 +
      (-2*h^2)*Z.z24 +
      (-3*P.V^2*(2*h-1)*(3*h-1)*(4*h-1))*Z.D +
      (-6*(h-1)*(3*h-1)*(5*h-1))*Z.L
  | 4 => ((1/P.E^2))*Z.z0 +
      (P.R^2/P.E^2)*Z.z3 +
      (-h)*Z.z15 +
      (h^2)*Z.z29 +
      (-2*h^2)*Z.z30 +
      (h^2)*Z.z31 +
      (-9*h^3)*Z.D +
      (6*(2*h-1)*(3*h-1)*(6*h-1)*(7*h-1))*Z.W
  | 6 => (-2*P.m/P.E)*Z.z15 +
      (-4*h*(h-1))*Z.z27 +
      (4*h*(h-1))*Z.z28 +
      (12*P.V*(2*h-1)*(15*h^2-7*h+1))*Z.D +
      (12*(h-1)*(3*h-1)*(5*h-1))*Z.Q
  | 7 => (2*(h-1))*Z.z23 +
      (-4*h*(h-1))*Z.z24 +
      (2*(h^2-3*h+1))*Z.z25 +
      (12*P.V^2*(2*h-1)^2*(3*h-1))*Z.D +
      (-6*(2*h-1)*(5*h-1))*Z.L
  | 8 => (1)*Z.z15 +
      (h-1)*Z.z29 +
      (-4*h*(h-1))*Z.z30 +
      (2*h*(h-1))*Z.z31 +
      (-3*(2*h-1)*(18*h^2-6*h+1))*Z.D +
      (6*(3*h-1)*(5*h-1))*Z.B +
      (-12*(6*h-1)*(7*h-1)*(3*h^2-3*h+1))*Z.W
  | 9 => (-2/P.E)*Z.z6 +
      (-2*P.rt/P.E)*Z.z7 +
      (-2*P.R*(h-1)*(2*h-1))*Z.z21 +
      (-4*P.a*(h-1)*(2*h-1))*Z.z22 +
      (-2*P.g*(h-1)*(2*h-1))*Z.z23 +
      (-2*P.u*(h-1)*(2*h-1))*Z.z24
  | 10 => (-2*P.R*(h-1)*(2*h-1))*Z.z23 +
      (-4*P.a*(h-1)*(2*h-1))*Z.z27 +
      (-2*P.g*(h-1)*(2*h-1))*Z.z29 +
      (-2*P.u*(h-1)*(2*h-1))*Z.z30
  | 11 => (4*(h-1)*(2*h-1))*Z.z27 +
      (-6*P.V*(2*h-1)*(3*h-1))*Z.D +
      (12*(3*h-1)*(5*h-1))*Z.Q
  | 12 => ((1/P.E^2))*Z.z6 +
      (2*P.rt/P.E^2)*Z.z7 +
      (P.rt^2/P.E^2)*Z.z10 +
      (P.m^2/P.E^2)*Z.z15 +
      (2*(h-1)*(2*h-1))*Z.z23 +
      (2*h*(2*h-1))*Z.z25 +
      (-6*P.V^2*(2*h-1)*(14*h^2-7*h+1))*Z.D +
      (6*(5*h-1)*(2*h^2-4*h+1))*Z.L
  | 13 => ((h-1)*(2*h-1))*Z.z29 +
      (-3*h*(2*h-1)*(3*h-1))*Z.D +
      (-6*h*(3*h-1)*(5*h-1))*Z.B +
      (-6*(h-1)*(4*h-1)*(6*h-1)*(7*h-1))*Z.W
  | 14 => (-2/P.E)*Z.z7 +
      (-2*P.rt/P.E)*Z.z10 +
      (4*(h-1)^2)*Z.z22
  | 15 => (2*(h-1)*(2*h-1))*Z.z30 +
      (-6*(2*h-1)^2*(3*h-1))*Z.D +
      (-6*(h+1)*(3*h-1)*(5*h-1))*Z.B +
      (-24*h*(h-1)*(6*h-1)*(7*h-1))*Z.W
  | 16 => (1)*Z.z3 +
      (-h)*Z.z10 +
      (3*h^2-3*h+1)*Z.z21
  | 17 => (2)*Z.z7
  | 18 => (-2*P.R*(h-1)*(2*h-1))*Z.z24 +
      (-4*P.a*(h-1)*(2*h-1))*Z.z28 +
      (-2*P.g*(h-1)*(2*h-1))*Z.z30 +
      (-2*P.u*(h-1)*(2*h-1))*Z.z31
  | 19 => (4*(h-1)*(2*h-1))*Z.z28 +
      (12*P.V*(2*h-1)*(3*h-1))*Z.D +
      (12*(3*h-1)*(5*h-1))*Z.Q
  | 20 => (2*(h-1)*(2*h-1))*Z.z24 +
      (2*h^2)*Z.z25 +
      (-24*h*P.V^2*(2*h-1)*(3*h-1))*Z.D +
      (-6*h*(5*h-1))*Z.L
  | 21 => (1)*Z.z10 +
      (h-1)*Z.z21
  | 22 => ((h-1)*(2*h-1))*Z.z31 +
      (-3*(2*h-1)*(3*h-1))*Z.D +
      (-6*(3*h-1)*(5*h-1))*Z.B +
      (-6*(h-1)*(6*h-1)*(7*h-1))*Z.W
  | _ => 0
variable (P:Mk) {h:ℝ}
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r17 (hh:0<h) (_hc:0<P.C) (_he:0<P.E) :
    scaled P.C (Z.full.form P h (1/h)) 17=Z.entry P h 17:=by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Mk.scalar,Mk.lineM,Mk.pairM,Mk.hookM,Mk.data2,Mk.data4,Mk.line,
    Mk.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r21 (hh:0<h) (_hc:0<P.C) (_he:0<P.E) :
    scaled P.C (Z.full.form P h (1/h)) 21=Z.entry P h 21:=by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Mk.scalar,Mk.lineM,Mk.pairM,Mk.hookM,Mk.data2,Mk.data4,Mk.line,
    Mk.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r16 (hh:0<h) (_hc:0<P.C) (_he:0<P.E) :
    scaled P.C (Z.full.form P h (1/h)) 16=Z.entry P h 16:=by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Mk.scalar,Mk.lineM,Mk.pairM,Mk.hookM,Mk.data2,Mk.data4,Mk.line,
    Mk.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r14 (hh:0<h) (_hc:0<P.C) (_he:0<P.E) :
    scaled P.C (Z.full.form P h (1/h)) 14=Z.entry P h 14:=by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Mk.scalar,Mk.lineM,Mk.pairM,Mk.hookM,Mk.data2,Mk.data4,Mk.line,
    Mk.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r3 (hh:0<h) (_hc:0<P.C) (_he:0<P.E) :
    scaled P.C (Z.full.form P h (1/h)) 3=Z.entry P h 3:=by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Mk.scalar,Mk.lineM,Mk.pairM,Mk.hookM,Mk.data2,Mk.data4,Mk.line,
    Mk.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r7 (hh:0<h) (_hc:0<P.C) (_he:0<P.E) :
    scaled P.C (Z.full.form P h (1/h)) 7=Z.entry P h 7:=by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Mk.scalar,Mk.lineM,Mk.pairM,Mk.hookM,Mk.data2,Mk.data4,Mk.line,
    Mk.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r20 (hh:0<h) (_hc:0<P.C) (_he:0<P.E) :
    scaled P.C (Z.full.form P h (1/h)) 20=Z.entry P h 20:=by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Mk.scalar,Mk.lineM,Mk.pairM,Mk.hookM,Mk.data2,Mk.data4,Mk.line,
    Mk.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r6 (hh:0<h) (_hc:0<P.C) (_he:0<P.E) :
    scaled P.C (Z.full.form P h (1/h)) 6=Z.entry P h 6:=by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Mk.scalar,Mk.lineM,Mk.pairM,Mk.hookM,Mk.data2,Mk.data4,Mk.line,
    Mk.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r11 (hh:0<h) (_hc:0<P.C) (_he:0<P.E) :
    scaled P.C (Z.full.form P h (1/h)) 11=Z.entry P h 11:=by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Mk.scalar,Mk.lineM,Mk.pairM,Mk.hookM,Mk.data2,Mk.data4,Mk.line,
    Mk.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r19 (hh:0<h) (_hc:0<P.C) (_he:0<P.E) :
    scaled P.C (Z.full.form P h (1/h)) 19=Z.entry P h 19:=by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Mk.scalar,Mk.lineM,Mk.pairM,Mk.hookM,Mk.data2,Mk.data4,Mk.line,
    Mk.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r8 (hh:0<h) (_hc:0<P.C) (_he:0<P.E) :
    scaled P.C (Z.full.form P h (1/h)) 8=Z.entry P h 8:=by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Mk.scalar,Mk.lineM,Mk.pairM,Mk.hookM,Mk.data2,Mk.data4,Mk.line,
    Mk.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r13 (hh:0<h) (_hc:0<P.C) (_he:0<P.E) :
    scaled P.C (Z.full.form P h (1/h)) 13=Z.entry P h 13:=by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Mk.scalar,Mk.lineM,Mk.pairM,Mk.hookM,Mk.data2,Mk.data4,Mk.line,
    Mk.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r15 (hh:0<h) (_hc:0<P.C) (_he:0<P.E) :
    scaled P.C (Z.full.form P h (1/h)) 15=Z.entry P h 15:=by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Mk.scalar,Mk.lineM,Mk.pairM,Mk.hookM,Mk.data2,Mk.data4,Mk.line,
    Mk.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r22 (hh:0<h) (_hc:0<P.C) (_he:0<P.E) :
    scaled P.C (Z.full.form P h (1/h)) 22=Z.entry P h 22:=by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Mk.scalar,Mk.lineM,Mk.pairM,Mk.hookM,Mk.data2,Mk.data4,Mk.line,
    Mk.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r10 (hh:0<h) (_hc:0<P.C) (_he:0<P.E) :
    scaled P.C (Z.full.form P h (1/h)) 10=Z.entry P h 10:=by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Mk.scalar,Mk.lineM,Mk.pairM,Mk.hookM,Mk.data2,Mk.data4,Mk.line,
    Mk.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r18 (hh:0<h) (_hc:0<P.C) (_he:0<P.E) :
    scaled P.C (Z.full.form P h (1/h)) 18=Z.entry P h 18:=by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Mk.scalar,Mk.lineM,Mk.pairM,Mk.hookM,Mk.data2,Mk.data4,Mk.line,
    Mk.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r9 (hh:0<h) (_hc:0<P.C) (_he:0<P.E) :
    scaled P.C (Z.full.form P h (1/h)) 9=Z.entry P h 9:=by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Mk.scalar,Mk.lineM,Mk.pairM,Mk.hookM,Mk.data2,Mk.data4,Mk.line,
    Mk.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r12 (hh:0<h) (_hc:0<P.C) (_he:0<P.E) :
    scaled P.C (Z.full.form P h (1/h)) 12=Z.entry P h 12:=by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Mk.scalar,Mk.lineM,Mk.pairM,Mk.hookM,Mk.data2,Mk.data4,Mk.line,
    Mk.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem r4 (hh:0<h) (_hc:0<P.C) (_he:0<P.E) :
    scaled P.C (Z.full.form P h (1/h)) 4=Z.entry P h 4:=by
  norm_num [scaled,factor,entry,full,mat,atom,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot,
    Mk.scalar,Mk.lineM,Mk.pairM,Mk.hookM,Mk.data2,Mk.data4,Mk.line,
    Mk.pair,Ray.value,Cone.m0,Cone.m1,Cone.m2,Cone.m3,Cone.m4,
    Cone.s1,Cone.s2,Cone.s3,Cone.t2,Cone.t3,Cone.t4]
  field_simp
  ring
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem entries (hh:0<h) (hc:0<P.C) (he:0<P.E)
    (i:ℕ) (hi:i<23) (other: ¬ omitted i) :
    scaled P.C (Z.full.form P h (1/h)) i=Z.entry P h i:=by
  have cover:i=3∨i=4∨i=6∨i=7∨i=8∨i=9∨i=10∨i=11∨i=12∨i=13∨i=14∨i=15∨i=16∨i=17∨i=18∨i=19∨i=20∨i=21∨i=22:=by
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
def sample {P:Base} {F:Form}
    (good:(Z.mat (scaled P.c F 0) (scaled P.c F 1)).Good)
    (fits: ∀ i<23,¬ omitted i → scaled P.c F i=Z.entry P.marks P.h i) :
    P.Sample F:=by
  apply Base.Sample.ofTable (Z.mat (scaled P.c F 0) (scaled P.c F 1))
    (Z.z0-scaled P.c F 0) (P.h*(Z.z6-scaled P.c F 1)) good _ rfl rfl
  intro i hi other
  rw [restored]
  apply mul_left_cancel₀ (nonzero P.hc i)
  exact (fits i hi other).trans (Z.entries P.marks P.hh P.hc P.hE i hi other).symm
end Wts
end MT.PE.Mid
end
end

section
section
namespace MT.PE.Mid
open Pivot
namespace Wts
def plus (X:Wts) (r:ℝ) (Y:Wts):Wts:=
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
theorem plus_entry (X:Wts) (r:ℝ) (Y:Wts) (P:Mk) (h:ℝ)
    (i:ℕ) (hi:i<23) :
    (X.plus r Y).entry P h i=X.entry P h i+r*Y.entry P h i:=by
  interval_cases i <;> simp only [entry,plus] <;> ring
end Wts
structure Three where
  x:ℝ
  y:ℝ
  z:ℝ
namespace Three
variable (A B C T:Three)
def det:=A.x*(B.y*C.z-B.z*C.y)-A.y*(B.x*C.z-B.z*C.x)+A.z*(B.x*C.y-B.y*C.x)
def solve:Three:=⟨det T B C/det A B C,det A T C/det A B C,det A B T/det A B C⟩
theorem equations (hn:det A B C≠0) :
    (A.solve B C T).x*A.x+(A.solve B C T).y*B.x+(A.solve B C T).z*C.x=T.x ∧
    (A.solve B C T).x*A.y+(A.solve B C T).y*B.y+(A.solve B C T).z*C.y=T.y ∧
    (A.solve B C T).x*A.z+(A.solve B C T).y*B.z+(A.solve B C T).z*C.z=T.z:=by
  refine ⟨?_,?_,?_⟩ <;> simp only [solve] <;> field_simp <;> unfold det <;> ring
end Three
end MT.PE.Mid
end
end

section
section
namespace MT.PE.Mid
open Pivot
structure Knots where
  h:ℝ
  P:Mk
  pos:0<h
  small:7*h<1
  energy:0<P.E
namespace Knots
variable (K:Knots)
def a:=K.h-1
def b:=2*K.h-1
def c:=3*K.h-1
def d:=4*K.h-1
def e:=5*K.h-1
def f:=(6*K.h-1)*(7*K.h-1)
lemma an:K.a≠0:=by unfold a; linarith only [K.pos,K.small]
lemma bn:K.b≠0:=by unfold b; linarith only [K.pos,K.small]
lemma cn:K.c≠0:=by unfold c; linarith only [K.pos,K.small]
lemma en:K.e≠0:=by unfold e; linarith only [K.pos,K.small]
def pdelta (A B C:ℝ):=(A-K.a*(B+C))/(2*K.b)
def pL (A B C:ℝ):=(2*K.a*K.pdelta A B C-(B+C))/(6*K.c*K.e)
def p24 (A B C:ℝ):=(C+6*K.h*K.e*K.pL A B C)/(2*K.a*K.b)
def p23 (A B C:ℝ):=K.p24 A B C+K.pdelta A B C
theorem p_eq (A B C:ℝ) :
    2*K.h^2*K.p23 A B C-2*K.h^2*K.p24 A B C-6*K.a*K.c*K.e*K.pL A B C=A ∧
    2*K.a*K.p23 A B C-4*K.h*K.a*K.p24 A B C-6*K.b*K.e*K.pL A B C=B ∧
    2*K.a*K.b*K.p24 A B C-6*K.h*K.e*K.pL A B C=C:=by
  have u:2*K.b*K.pdelta A B C=A-K.a*(B+C):=
    mul_div_cancel₀ _ (mul_ne_zero (by norm_num) K.bn)
  have v:6*K.c*K.e*K.pL A B C=2*K.a*K.pdelta A B C-(B+C):=
    mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) K.cn) K.en)
  have w:2*K.a*K.b*K.p24 A B C=C+6*K.h*K.e*K.pL A B C:=
    mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) K.an) K.bn)
  refine ⟨?_,?_,by linear_combination w⟩
  · unfold p23
    unfold a b at *
    linear_combination u-(K.h-1)*v
  · unfold p23
    unfold b c at *
    linear_combination-v-w
def qQ (A B C:ℝ):=(A-K.h*(C-B)/K.b)/(12*K.a*K.c*K.e)
def q27 (A B C:ℝ):=(B-12*K.c*K.e*K.qQ A B C)/(4*K.a*K.b)
def q28 (A B C:ℝ):=(C-12*K.c*K.e*K.qQ A B C)/(4*K.a*K.b)
theorem q_eq (A B C:ℝ) :
    -4*K.h*K.a*K.q27 A B C+4*K.h*K.a*K.q28 A B C+12*K.a*K.c*K.e*K.qQ A B C=A ∧
    4*K.a*K.b*K.q27 A B C+12*K.c*K.e*K.qQ A B C=B ∧
    4*K.a*K.b*K.q28 A B C+12*K.c*K.e*K.qQ A B C=C:=by
  have u:12*K.a*K.c*K.e*K.qQ A B C=A-K.h*(C-B)/K.b:=
    mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) K.an) K.cn) K.en)
  have v:4*K.a*K.b*K.q27 A B C=B-12*K.c*K.e*K.qQ A B C:=
    mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) K.an) K.bn)
  have w:4*K.a*K.b*K.q28 A B C=C-12*K.c*K.e*K.qQ A B C:=
    mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) K.an) K.bn)
  refine ⟨?_,by linear_combination v,by linear_combination w⟩
  apply mul_left_cancel₀ K.bn
  have u' : K.b*(12*K.a*K.c*K.e*K.qQ A B C)=K.b*A-K.h*(C-B):=by
    rw [u,mul_sub,mul_div_cancel₀ _ K.bn]
  linear_combination u' - K.h*v+K.h*w
def rB (A B C D:ℝ):=
  (B-2*K.h*C+2*K.h*D-K.b*A)/(6*K.a*K.b*K.c*K.e)
def r29 (A B C D:ℝ):=(B+6*K.h*K.c*K.e*K.rB A B C D)/(K.a*K.b)
def r30 (A B C D:ℝ):=(C+6*(K.h+1)*K.c*K.e*K.rB A B C D)/(2*K.a*K.b)
def r31 (A B C D:ℝ):=(D+6*K.c*K.e*K.rB A B C D)/(K.a*K.b)
theorem r_eq (A B C D:ℝ) :
    K.a*K.r29 A B C D-4*K.h*K.a*K.r30 A B C D+2*K.h*K.a*K.r31 A B C D+
      6*K.c*K.e*K.rB A B C D=A ∧
    K.a*K.b*K.r29 A B C D-6*K.h*K.c*K.e*K.rB A B C D=B ∧
    2*K.a*K.b*K.r30 A B C D-6*(K.h+1)*K.c*K.e*K.rB A B C D=C ∧
    K.a*K.b*K.r31 A B C D-6*K.c*K.e*K.rB A B C D=D:=by
  have u:6*K.a*K.b*K.c*K.e*K.rB A B C D=B-2*K.h*C+2*K.h*D-K.b*A:=
    mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) K.an) K.bn) K.cn) K.en)
  have v:K.a*K.b*K.r29 A B C D=B+6*K.h*K.c*K.e*K.rB A B C D:=
    mul_div_cancel₀ _ (mul_ne_zero K.an K.bn)
  have w:2*K.a*K.b*K.r30 A B C D=C+6*(K.h+1)*K.c*K.e*K.rB A B C D:=
    mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) K.an) K.bn)
  have z:K.a*K.b*K.r31 A B C D=D+6*K.c*K.e*K.rB A B C D:=
    mul_div_cancel₀ _ (mul_ne_zero K.an K.bn)
  refine ⟨?_,by linear_combination v,by linear_combination w,by linear_combination z⟩
  apply mul_left_cancel₀ K.bn
  unfold a b at *
  linear_combination -u+v-2*K.h*w+2*K.h*z
end Knots
end MT.PE.Mid
end
end

section
section
namespace MT.PE.Mid
open Pivot
structure Load where
  K:Knots
  T:ℕ → ℝ
  fee:ℝ
  tri:ℝ
  pair:ℝ
  cross:ℝ
namespace Load
variable (R:Load)
def z21:=R.T 16/2
def z7:=R.T 17/2
def z10:=R.T 21-R.K.a*R.z21
def z3:=R.T 16+R.K.h*R.z10-(3*R.K.h^2-3*R.K.h+1)*R.z21
def z22:=(R.T 14+2/R.K.P.E*R.z7+2*R.K.P.rt/R.K.P.E*R.z10)/(4*R.K.a^2)
def p3:=R.T 3+2*R.K.P.R/R.K.P.E*R.z3+
    3*R.K.P.V^2*R.K.b*R.K.c*R.K.d*R.tri
def p7:=R.T 7-2*(R.K.h^2-3*R.K.h+1)*R.pair-
    12*R.K.P.V^2*R.K.b^2*R.K.c*R.tri
def p20:=R.T 20-2*R.K.h^2*R.pair+24*R.K.h*R.K.P.V^2*R.K.b*R.K.c*R.tri
def q6:=R.T 6+2*R.K.P.m/R.K.P.E*R.fee-
    12*R.K.P.V*R.K.b*(15*R.K.h^2-7*R.K.h+1)*R.tri
def q11:=R.T 11+6*R.K.P.V*R.K.b*R.K.c*R.tri
def q19:=R.T 19-12*R.K.P.V*R.K.b*R.K.c*R.tri
def r8:=R.T 8-R.fee+3*R.K.b*(18*R.K.h^2-6*R.K.h+1)*R.tri+
    12*R.K.f*(3*R.K.h^2-3*R.K.h+1)*R.cross
def r13:=R.T 13+3*R.K.h*R.K.b*R.K.c*R.tri+6*R.K.a*R.K.d*R.K.f*R.cross
def r15:=R.T 15+6*R.K.b^2*R.K.c*R.tri+24*R.K.h*R.K.a*R.K.f*R.cross
def r22:=R.T 22+3*R.K.b*R.K.c*R.tri+6*R.K.a*R.K.f*R.cross
def z6:=
  -(R.T 9+2*R.K.P.rt/R.K.P.E*R.z7+
    2*R.K.a*R.K.b*(R.K.P.R*R.z21+2*R.K.P.a*R.z22+
      R.K.P.g*R.K.p23 R.p3 R.p7 R.p20+R.K.P.u*R.K.p24 R.p3 R.p7 R.p20))*R.K.P.E/2
def z0:=
  (R.T 4-R.K.P.R^2/R.K.P.E^2*R.z3+R.K.h*R.fee-
    R.K.h^2*(R.K.r29 R.r8 R.r13 R.r15 R.r22-2*R.K.r30 R.r8 R.r13 R.r15 R.r22 +
       R.K.r31 R.r8 R.r13 R.r15 R.r22)+9*R.K.h^3*R.tri-6*R.K.b*R.K.c*R.K.f*R.cross)*R.K.P.E^2
def design:Wts:=
  ⟨R.z0,R.z3,R.z6,R.z7,R.z10,R.fee,R.z21,R.z22,
   R.K.p23 R.p3 R.p7 R.p20,R.K.p24 R.p3 R.p7 R.p20,
   R.pair,R.K.q27 R.q6 R.q11 R.q19,R.K.q28 R.q6 R.q11 R.q19,
   R.K.r29 R.r8 R.r13 R.r15 R.r22,R.K.r30 R.r8 R.r13 R.r15 R.r22,
   R.K.r31 R.r8 R.r13 R.r15 R.r22,R.tri,R.K.pL R.p3 R.p7 R.p20,
   R.K.qQ R.q6 R.q11 R.q19,R.K.rB R.r8 R.r13 R.r15 R.r22,R.cross⟩
def ordinary (i:ℕ):=i<23 ∧ ¬ omitted i∧i≠10∧i≠12∧i≠18
lemma row14 :
    4*R.K.a^2*R.z22=R.T 14+2/R.K.P.E*R.z7+2*R.K.P.rt/R.K.P.E*R.z10:=
  mul_div_cancel₀ _ (mul_ne_zero (by norm_num) (pow_ne_zero _ R.K.an))
set_option maxHeartbeats 2300000 in
theorem rows (i:ℕ) (hi:ordinary i) :
    R.design.entry R.K.P R.K.h i=R.T i:=by
  obtain ⟨x3,x7,x20⟩:=R.K.p_eq R.p3 R.p7 R.p20
  obtain ⟨x6,x11,x19⟩:=R.K.q_eq R.q6 R.q11 R.q19
  obtain ⟨x8,x13,x15,x22⟩:=R.K.r_eq R.r8 R.r13 R.r15 R.r22
  have x14:=R.row14
  have he:=R.K.energy
  have e:i=3∨i=4∨i=6∨i=7∨i=8∨i=9∨i=11∨i=13 ∨
      i=14∨i=15∨i=16∨i=17∨i=19∨i=20∨i=21∨i=22:=by
    unfold ordinary omitted at hi
    omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Wts.entry,design]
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
end MT.PE.Mid
end
end

section
section
namespace MT.PE.Mid
open Pivot
namespace Knots
variable (K:Knots)
def rhs (T:ℕ → ℝ) (fee:ℝ):Wts:=
  (Load.mk K T fee 0 0 0).design
def X:Wts:=(Load.mk K (fun _=>0) 0 1 0 0).design
def Y:Wts:=(Load.mk K (fun _=>0) 0 0 1 0).design
def Z:Wts:=(Load.mk K (fun _=>0) 0 0 0 1).design
def image (U:Wts):Three:=
  ⟨U.entry K.P K.h 10,U.entry K.P K.h 12,U.entry K.P K.h 18⟩
def residual (T:ℕ → ℝ) (U:Wts):Three:=
  ⟨T 10-U.entry K.P K.h 10,T 12-U.entry K.P K.h 12,T 18-U.entry K.P K.h 18⟩
def determinant:=(K.image K.X).det (K.image K.Y) (K.image K.Z)
def solution (T:ℕ → ℝ) (fee:ℝ):=
  (K.image K.X).solve (K.image K.Y) (K.image K.Z) (K.residual T (K.rhs T fee))
def add (U:Wts) (s:Three):=
  ((U.plus s.x K.X).plus s.y K.Y).plus s.z K.Z
def answer (T:ℕ → ℝ) (fee:ℝ):=K.add (K.rhs T fee) (K.solution T fee)
lemma add_entry (U:Wts) (s:Three) (i:ℕ) (hi:i<23) :
    (K.add U s).entry K.P K.h i=U.entry K.P K.h i +
      (s.x*K.X.entry K.P K.h i+s.y*K.Y.entry K.P K.h i+s.z*K.Z.entry K.P K.h i):=by
  rw [add,Wts.plus_entry _ _ _ _ _ i hi,Wts.plus_entry _ _ _ _ _ i hi,
    Wts.plus_entry _ _ _ _ _ i hi]
  simp only [add_assoc]
lemma on_ordinary (T:ℕ → ℝ) (fee:ℝ) (s:Three) (i:ℕ) (ho:Load.ordinary i) :
    (K.add (K.rhs T fee) s).entry K.P K.h i=T i:=by
  rw [K.add_entry _ _ _ ho.1]
  have e:(K.rhs T fee).entry K.P K.h i=T i:=
    (Load.mk K T fee 0 0 0).rows _ ho
  have ex:K.X.entry K.P K.h i=0:=(Load.mk K (fun _=>0) 0 1 0 0).rows _ ho
  have ey:K.Y.entry K.P K.h i=0:=(Load.mk K (fun _=>0) 0 0 1 0).rows _ ho
  have ez:K.Z.entry K.P K.h i=0:=(Load.mk K (fun _=>0) 0 0 0 1).rows _ ho
  rw [e,ex,ey,ez]
  simp
private lemma achieve {u v x:ℝ} (e:v=x-u):u+v=x:=by rw [e]; ring
lemma on_special (T:ℕ → ℝ) (fee:ℝ) (hn:K.determinant≠0) :
    (K.answer T fee).entry K.P K.h 10=T 10 ∧
    (K.answer T fee).entry K.P K.h 12=T 12 ∧
    (K.answer T fee).entry K.P K.h 18=T 18:=by
  have a:=Three.equations (K.image K.X) (K.image K.Y) (K.image K.Z)
    (K.residual T (K.rhs T fee)) hn
  refine ⟨?_,?_,?_⟩
  · rw [answer,K.add_entry _ _ _ (by decide)]
    exact achieve a.1
  · rw [answer,K.add_entry _ _ _ (by decide)]
    exact achieve a.2.1
  · rw [answer,K.add_entry _ _ _ (by decide)]
    exact achieve a.2.2
theorem exact_table (T:ℕ → ℝ) (fee:ℝ) (hn:K.determinant≠0)
    (i:ℕ) (hi:i<23) (hu: ¬ omitted i) :
    (K.answer T fee).entry K.P K.h i=T i:=by
  obtain ⟨a,b,c⟩:=K.on_special T fee hn
  by_cases t:i=10
  · exact t.symm ▸ a
  by_cases u:i=12
  · exact u.symm ▸ b
  by_cases v:i=18
  · exact v.symm ▸ c
  exact K.on_ordinary T fee _ i ⟨hi,hu,t,u,v⟩
end Knots
def knots (P:Base) (h:7*P.h<1):Knots:=⟨P.h,P.marks,P.hh,h,P.hE⟩
def table (P:Base) (F:Form) (h:7*P.h<1) (fee:ℝ):=
   (knots P h).answer (Wts.scaled P.c F) fee
def signedTable (P:Base) (F:Form) (h:7*P.h<1) (fee:ℝ)
    (hn:(knots P h).determinant≠0)
    (hg:((table P F h fee).mat (P.c^4*F (atom 0)) (P.c^2*F (atom 1))).Good) :
    P.Sample F:=
  Wts.sample (table P F h fee) hg
    (fun i hi hu=>((knots P h).exact_table (Wts.scaled P.c F) fee hn i hi hu).symm)
end MT.PE.Mid
end
end

section
section
namespace MT.PE.Mid
open Pivot
def change (W:Pivot.Matrix) (b t:ℝ):Pivot.Matrix:=
  ⟨W.sx,W.sy,W.line,W.last,
   ⟨⟨⟨W.pair.a+b/2,W.pair.b,W.pair.d+t⟩,W.pair.c,W.pair.e,W.pair.f⟩,
    W.pair.g,W.pair.h,W.pair.i,W.pair.j⟩,W.minus-b/2,W.tri,W.hook,W.cross⟩
def diff (P:Mk) (h b t:ℝ) (G:Row):=
  h^2*(b/2*((P.pairM (1/h) G).a-Ray.minus.value (1/h) G)+
       t*(P.pairM (1/h) G).d)
lemma change_eq (W:Pivot.Matrix) (P:Mk) (h b t u v:ℝ) (G:Row) :
    restore P (1/h) u v ((change W b t).form P h (1/h)) G =
      restore P (1/h) u v (W.form P h (1/h)) G+diff P h b t G:=by
  simp only [restore,diff,change,Pivot.Matrix.form,S4.dot,S3.dot,S2.dot]
  ring
def tilt (P:Base) (F:Form) (b t:ℝ):Form:=
  fun G=>F G-diff P.marks P.h b t G
def chart (P:Base) (F:Form) (h:7*P.h<1) (fee b t:ℝ):=
  change ((table P (tilt P F b t) h fee).mat
    (P.c^4*F (atom 0)) (P.c^2*F (atom 1))) b t
def sampleTilt (P:Base) (F:Form) (h:7*P.h<1) (fee b t:ℝ)
    (hn:(knots P h).determinant≠0) (hg:(chart P F h fee b t).Good) :
    P.Sample F:=by
  let L:=tilt P F b t
  let Z:=table P L h fee
  apply Base.Sample.ofTable (chart P F h fee b t)
    (Z.z0-P.c^4*F (atom 0)) (P.h*(Z.z6-P.c^2*F (atom 1))) hg _ rfl rfl
  intro i hi hu
  have e:L (atom i)=Z.full.form P.marks P.h (1/P.h) (atom i):=by
    apply mul_left_cancel₀ (Wts.nonzero P.hc i)
    exact ((knots P h).exact_table (Wts.scaled P.c L) fee hn i hi hu).symm.trans
      (Z.entries P.marks P.hh P.hc P.hE i hi hu).symm
  unfold chart
  rw [change_eq]
  change _=restore P.marks (1/P.h) (Z.z0-P.c^4*F (atom 0)) (P.h*(Z.z6-P.c^2*F (atom 1)))
    ((Z.mat _ _).form P.marks P.h (1/P.h)) (atom i)+_
  rw [Wts.restored,←e]
  exact (sub_add_cancel _ _).symm
end MT.PE.Mid
end
end

section
section
namespace MT.PE.Mid
open Pivot
def expand (P:Mk) (h b t:ℝ) (G:Row):=
  let r:=(1-h)*(1-2*h)
  2*b*(r*((P.a/P.C)^2*G 2-2*(P.a/P.C)*G 5)+
     h^2*(G 7-G 12)+(1-3*h+h^2)*G 20)+
  t*(r*((P.R/P.C)^2*G 2-2*(P.R/P.C)*G 9)+
     (1-3*h+3*h^2)*G 16+(h-1)*G 21)
set_option maxHeartbeats 2000000 in
lemma diff_eq (P:Mk) {h:ℝ} (hh:0<h) (hc:0<P.C) (b t:ℝ) (G:Row) :
    diff P h b t G=expand P h b t G:=by
  norm_num [expand,diff,Mk.pairM,Mk.data4,Mk.data2,Mk.pair,Ray.value,
    Cone.s2,Cone.t2,Cone.m0,Cone.m1,Cone.m2]
  field_simp
  ring
lemma answer_21 (K:Knots) (T:ℕ → ℝ) (fee:ℝ) :
    (K.answer T fee).z21=T 16/2:=by
  simp only [Knots.answer,Knots.add,Wts.plus,Knots.rhs,Knots.X,Knots.Y,Knots.Z,
    Load.design,Load.z21,zero_div,mul_zero,add_zero]
def tweak (P:Base) (F:Form) (frac:ℝ):=
  (2*frac-1)*F (atom 16)/(1+3*P.h-3*P.h^2)
lemma chart_21 (P:Base) (F:Form) (h:7*P.h<1) (fee b frac:ℝ) :
    (chart P F h fee b (tweak P F frac)).pair.d=frac*F (atom 16):=by
  let t:=tweak P F frac
  have eq:diff P.marks P.h b t (atom 16)=t*(1-3*P.h+3*P.h^2):=by
    rw [diff_eq P.marks P.hh P.hc]
    norm_num [expand,atom]
  change ((knots P h).answer (Wts.scaled P.c (tilt P F b t)) fee).z21+t=_
  rw [answer_21]
  change (1*(F (atom 16)-diff P.marks P.h b t (atom 16)))/2+t=_
  rw [eq]
  have hh:=P.hh
  have hd:0<1+3*P.h-3*P.h^2:=by nlinarith
  unfold t tweak
  field_simp
  ring
end MT.PE.Mid
end
end

section
section
namespace MT.PE.Spin
open Round Pivot Set FlowRoot Mid
variable {N k:ℕ} {A:Par N k} {O:Spin A} {ε:ℝ}
def purchase (P:Base) (F:Form):=
  ∃ h:7*P.h<1,(knots P h).determinant≠0 ∧
    ∃ fee b frac:ℝ,(chart P F h fee b (tweak P F frac)).Good
lemma bought {P:Base} {F:Form} (h:purchase P F):Nonempty (P.Sample F):=by
  obtain ⟨e,f,a,b,t,g⟩:=h
  exact ⟨sampleTilt P F e a b (tweak P F t) f g⟩
def costs {B:Range O ε} (T:Tube B) (J:Speed) (C:ℝ → Tariff)
    (f:Tariff → Device → ℝ → ℝ → Form):=
  ∀ d∈Icc 0 B.r,
  let z:=B.T.Z d
  ∀ x,Inside (T.c z) T.r x → O.Law ε z x →
  ∀ P:Base,∀ D:P.Data,P.h=A.h → P.b=Spot.b A →
    P.center=O.point ε z x → D.w=O.P.width ε z →
  let F:=axisGap N k (O.actual ε z x)
  let G:=f (C d) D.device N (O.P.center-ε*d)
  ∃ d',d≤ d' ∧ d' ≤ B.r∧purchase P F ∧
    purchase P (fun y=>F y-(2*D.w)^6*(J.k1*B.T.W d'/4)*G y)
lemma costs.toll {B:Range O ε} {T:Tube B} {J:Speed} {C:ℝ → Tariff}
    {f:Tariff → Device → ℝ → ℝ → Form} (h:costs T J C f):Toll T J C f:=by
  intro d hd z x hx g P D hp hb hc hw M G
  obtain ⟨r,a,b,u,v⟩:=h d hd x hx g P D hp hb hc hw
  have e:M=O.actual ε z x:=by unfold M;rw [hc,ratio_at g]
  rw [e]
  exact ⟨r,a,b,bought u,bought v⟩
structure ProofSide (B:Range O ε) (M:Motion O) (J:Speed)
    (f:Tariff → Device → ℝ → ℝ → Form) where
  tube:Tube B
  pay:ℝ → Tariff
  data: ∀ d∈Icc 0 B.r,∀ x,Inside (tube.c (B.T.Z d)) tube.r x →
    Reading O M J ε (B.T.Z d) x
  charge:costs tube J pay f
structure Block (O:Spin A) where
  X:Range O 1
  Y:Range O (-1)
  I:Speed
  J:Speed
  M:Motion O
  low:ProofSide X M I Tariff.low
  high:ProofSide Y M J Tariff.high
  door:Door X Y I J
  c:256*Real.sqrt (1/50)*M.C*O.step*(X.top+Y.top)≤(1-A.h)*M.c
  d:6*O.M^2*(X.top+Y.top)*M.D*M.v*M.q≤1-2*A.h
def Block.apply (K:Block O):Program O:=
  ⟨K.X,K.Y,K.I,K.J,K.M,K.low.tube,K.high.tube,K.low.pay,K.high.pay,
   metered K.low.data,metered K.high.data,K.door,K.c,K.d,K.low.charge.toll,K.high.charge.toll⟩
def Pass (A:Par N k):=
  ∃ H:Hub A,∀ O:Spin A,Inside H.center H.radius ![O.c,O.v,O.W] →
      O.M=H.M O.W → Nonempty (Block O)
def inside (A:Par N k):=
  A.h≤1/50∧A.e*A.d+22*A.h/5≤223/500∧2*(1-A.d^2)*A.e≤ A.d
def Standard:=
  ∀ {N k:ℕ} (A:Par N k),50≤ N → inside A →
    A.e∈Icc (0:ℝ) (3/8) → A.d∈Icc (0:ℝ) 1 → Pass A
def Strip:=
  ∀ {N k:ℕ} (A:Par N k),50≤ N → inside A →
    ∀ s∈Icc (0:ℝ) 1,∀ r∈Icc (0:ℝ) 1,A.boundary s r → Pass A
end MT.PE.Spin
end
end

section
section
namespace PriceInput
open MT MT.Pivot MT.PE
open OMA.R_mo_506044_R3_H1_R2_H2_R2
abbrev I:=Classical.choose prices.exists
variable {n k:ℕ} {left mix:Bool} {h b m z c l w L Q d:ℝ}
def tariff (D:Device) (left mix:Bool) (n:ℕ) (m:ℝ):Form:=
  if left then Tariff.low ⟨mix⟩ D n m else Tariff.high ⟨mix⟩ D n m
def adjusted (D:Device) (left mix:Bool) (n k:ℕ) (m L d:ℝ):Form:=
  fun G=>axisGap n k L G-d*tariff D left mix n m G
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
theorem insert {P:Base} (D:P.Data) (hn:(n:ℝ)=1/P.h)
    (hm:2*m-1/P.h=P.j0 D.w/P.h) (hs:P.AtShape n k L Q)
    (R:P.Sample (adjusted D.device left mix n k m L d)) :
    d∈I n k left mix P.h P.b m P.z P.c P.l D.w L Q:=by
  apply (Classical.choose_spec prices.exists n k left mix P.h P.b m P.z P.c P.l D.w L Q).1.1.2
  let X:=R.W
  have G:=R.good
  refine ⟨P.hh,P.hb,P.he,P.hc,P.hl,P.hE,D.hw,D.hs,hn,hm,?_,
    X.sx,X.sy,X.line.a,X.line.b,X.line.d,X.last,X.pair.a,X.pair.b,X.pair.d,
    X.pair.c,X.pair.e,X.pair.f,X.pair.g,X.pair.h,X.pair.i,X.pair.j,
    X.minus,X.tri,X.hook.a,X.hook.b,X.hook.d,X.cross,R.a,R.b,
    ⟨G.sx,G.sy,G.line,G.last,G.pair,G.minus,G.tri,G.hook,G.cross⟩,?_,?_,?_⟩
  · exact fun a b c=>⟨(hs a b c).val,(hs a b c).rate⟩
  · cases left <;> exact R.fits
  · cases left <;> exact R.zero
  · cases left <;> exact R.one
def Range (n k:ℕ) (left mix:Bool) {P:Base} (D:P.Data) (m L Q rate:ℝ):=
  ∃ x y,x≤ rate∧rate≤ y∧x∈I n k left mix P.h P.b m P.z P.c P.l D.w L Q ∧
    y∈I n k left mix P.h P.b m P.z P.c P.l D.w L Q
lemma singleton {P:Base} (D:P.Data) (hn:(n:ℝ)=1/P.h)
    (hm:2*m-1/P.h=P.j0 D.w/P.h) (hs:P.AtShape n k L Q)
    (R:P.Sample (adjusted D.device left mix n k m L d)) :
    Range n k left mix D m L Q d:=
  ⟨d,d,le_rfl,le_rfl,insert D hn hm hs R,insert D hn hm hs R⟩
lemma interval {P:Base} (D:P.Data) (hn:(n:ℝ)=1/P.h)
    (hm:2*m-1/P.h=P.j0 D.w/P.h) (hs:P.AtShape n k L Q)
    (X:P.Sample (axisGap n k L)) (Y:P.Sample (adjusted D.device left mix n k m L d))
    {f:ℝ} (hf:0≤ f) (hg:f≤ d) :
    Range n k left mix D m L Q f:=by
  refine ⟨0,d,hf,hg,?_,insert D hn hm hs Y⟩
  apply insert D hn hm hs
  have e:adjusted D.device left mix n k m L 0=axisGap n k L:=by
    funext G
    simp only [adjusted,zero_mul,sub_zero]
  rw [e]
  exact X
end PriceInput
end
end

section
section
namespace PriceInput
open Set MT MT.Round MT.PE
open OMA.R_mo_506044_R3_H1_R2_H2_R2
variable {N k:ℕ} {o B v:ℝ}
def Family (n k:ℕ):Prop:=
  let I (e t:Bool) (h b a z c l w L Q:ℝ):=
    Classical.choose prices.exists n k e t h b a z c l w L Q
  ∃ o u v:ℝ,∃ F G:ℝ→ℝ,
    0≤ o∧0≤ u∧0≤ v∧u≤1∧v≤1 ∧
    ((1≤ u+v∧(∀x∈Set.Icc 0 (1-v),G v≤ F x)∧(∀y∈Set.Icc 0 (1-u),F u≤ G y)) ∨
     (∃ j:ℕ,∃ d:ℝ,1≤ j ∧ |o-j|≤ d∧d≤ u∧d≤ v∧u+d≤1∧v+d≤1 ∧
      (∀x∈Set.Icc 0 d,G v≤ F x)∧(∀y∈Set.Icc 0 d,F u≤ G y))) ∧
    ∀ x∈Set.Icc 0 u,∀ y∈Set.Icc 0 v,
    let a:=o-x
    let A:=o+y
    let L:=F x
    let K:=G y
    ∃ t t':Bool,∃ h b z c l w Q H B Z C U W R:ℝ,
      3<a∧3<A∧2*a≤ n∧2*A≤ n∧0≤ Q∧R≤0 ∧
      64*|(1+b)*h/c-(1+B)*H/C| ≤ Real.sqrt h/(8*c*w)*w+Real.sqrt H/(8*C*W)*W ∧
      12*|2*(z/2)/l-2*(Z/2)/U| ≤ w/l+W/U ∧
      (∃r s,r≤4*w^3*Q∧4*w^3*Q≤ s∧r∈I true t h b a z c l w L Q∧s∈I true t h b a z c l w L Q) ∧
      (∃r s,r≤ -4*W^3*R ∧ -4*W^3*R≤ s∧r∈I false t' H B A Z C U W K R∧s∈I false t' H B A Z C U W K R)
def Crossing (o u v:ℝ) (F G:ℝ → ℝ):Prop:=
   (1≤ u+v∧(∀x∈Set.Icc 0 (1-v),G v≤ F x)∧(∀y∈Set.Icc 0 (1-u),F u≤ G y)) ∨
   (∃ j:ℕ,∃ d:ℝ,1≤ j ∧ |o-j|≤ d∧d≤ u∧d≤ v∧u+d≤1∧v+d≤1 ∧
      (∀x∈Set.Icc 0 d,G v≤ F x)∧(∀y∈Set.Icc 0 d,F u≤ G y))
theorem cross {P:Profile N k o 1} {Q:Profile N k o (-1)}
    (X:Branch P B v) (Y:Branch Q B v) (hb:0≤ B)
    (gate:Arc.Gate X Y):Crossing o P.r Q.r P.L Q.L:=by
  rcases gate with ⟨w,hxy,hyx⟩|⟨j,d,hj,hd,a,b,a',b',hxy,hyx⟩
  · exact Or.inl ⟨w,Y.clip X hb (by linarith) hyx,X.clip Y hb w hxy⟩
  have hd0:=(abs_nonneg _).trans hd
  refine Or.inr ⟨j,d,hj,hd,a,b,a',b',?_,?_⟩
  · intro r hr
    have hx:r∈Icc 0 P.r:=⟨hr.1,hr.2.trans a⟩
    have hy:Q.r∈Icc 0 Q.r:=⟨Q.h,le_rfl⟩
    have hz:=X.zmono hx ⟨hd0,a⟩ hr.2
    refine compare_drop hb Y.mh0 X.ml0 (Y.bounds hb hy).1 (X.bounds hb hx).2 ?_
    apply le_trans _ hyx
    have hx0:=(X.z_bound hx).1
    have hm:=Y.mh0
    have hk:=X.kh0
    gcongr
  · intro r hr
    have hx:P.r∈Icc 0 P.r:=⟨P.h,le_rfl⟩
    have hy:r∈Icc 0 Q.r:=⟨hr.1,hr.2.trans b⟩
    have hz:=Y.zmono hy ⟨hd0,b⟩ hr.2
    refine compare_drop hb X.mh0 Y.ml0 (X.bounds hb hx).1 (Y.bounds hb hy).2 ?_
    apply le_trans _ hxy
    have hy0:=(Y.z_bound hy).1
    have hm:=X.mh0
    have hk:=Y.kh0
    gcongr
variable {S:ℝ}
lemma lower {X:Flow N k o 1 S v} (U:Flow.Envelope X) (h:U.Lower)
    {x:ℝ} (hx:x∈Icc 0 X.r) :
    Range N k true (X.C x).mixed (X.arc.D x) (o-x) (X.arc.L x) (X.arc.Q x)
      (4*(X.arc.D x).w^3*X.arc.Q x):=by
  obtain ⟨d,a,b,⟨A⟩,⟨D⟩⟩:=h x hx
  have t:=interval (left:=true) (mix:=(X.C x).mixed) (d:=U.fee x d)
      (m:=o-1*x) (X.arc.D x) (X.arc.hn x hx) (X.arc.ht x hx)
      (X.arc.station x hx) A D (Flow.Envelope.admissible X hx) (U.cap hx a b)
  simp only [one_mul] at t
  exact t
lemma upper {Y:Flow N k o (-1) S v} (V:Flow.Envelope Y) (h:V.Upper)
    {y:ℝ} (hy:y∈Icc 0 Y.r) :
    Range N k false (Y.C y).mixed (Y.arc.D y) (o+y) (Y.arc.L y) (Y.arc.Q y)
      (-4*(Y.arc.D y).w^3*Y.arc.Q y):=by
  obtain ⟨d,a,b,⟨A⟩,⟨D⟩⟩:=h y hy
  have t:=interval (left:=false) (mix:=(Y.C y).mixed) (d:=V.fee y d)
      (m:=o-(-1)*y) (Y.arc.D y) (Y.arc.hn y hy) (Y.arc.ht y hy)
      (Y.arc.station y hy) A D (Flow.Envelope.admissible Y hy) (V.cap hy a b)
  simp only [one_mul,sub_neg_eq_add,mul_neg,neg_mul] at t ⊢
  exact t
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem phase {hk:4≤ k} {hc:2*k≤ N} (D:Flow.Envelope.Check N k hk hc) :
    Family N k:=by
  have ho:0≤ D.o:=by linarith only [(D.X.hs 0 ⟨le_rfl,D.X.hr⟩).1]
  refine ⟨D.o,D.X.r,D.Y.r,D.X.arc.L,D.Y.arc.L,ho,D.X.hr,D.Y.hr,D.X.hR,D.Y.hR,
     cross (D.X.branch hk hc) (D.Y.branch hk hc) (sq_nonneg _) D.gate,?_⟩
  intro x hx y hy
  have a:=D.X.hs x hx
  have b:=D.Y.hs y hy
  have sx:=D.X.arc.side x hx
  have sy:=D.Y.arc.side y hy
  simp only [one_mul,neg_one_mul,sub_neg_eq_add,neg_nonneg] at a b sx sy
  let X:=D.X.arc.P x
  let Y:=D.Y.arc.P y
  have ok:=D.guard.agree x hx y hy
  exact ⟨(D.X.C x).mixed,(D.Y.C y).mixed,X.h,X.b,X.z,X.c,X.l,(D.X.arc.D x).w,
    D.X.arc.Q x,Y.h,Y.b,Y.z,Y.c,Y.l,(D.Y.arc.D y).w,D.Y.arc.Q y,
    a.1,b.1,a.2,b.2,sx,sy,ok.1,ok.2,lower D.x D.low hx,upper D.y D.high hy⟩
theorem result {A:Par N k} (h:Spin.Pass A):Family N k:=by
  obtain ⟨H,p⟩:=h
  obtain ⟨O,hO,mO⟩:=H.spin
  obtain ⟨B⟩:=p O hO mO
  obtain ⟨c⟩:=B.apply.checked
  exact phase c
end PriceInput
end
end
section
namespace AP.M5
open MT MT.PE MT.PE.Mid MT.Pivot Ball
variable {ξ:Pt}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
structure Marked.OK (xa:Marked) (ξ:Pt) (xb:Pivot.Mk):Prop where
  C:In xa.C ξ xb.C
  E:In xa.E ξ xb.E
  R:In xa.R ξ xb.R
  rt:In xa.rt ξ xb.rt
  m:In xa.m ξ xb.m
  a:In xa.a ξ xb.a
  g:In xa.g ξ xb.g
  u:In xa.u ξ xb.u
  V:In xa.V ξ xb.V
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
structure Grid.OK (xa:Grid) (ξ:Pt) (xb:Mid.Wts):Prop where
  z0:In xa.z0 ξ xb.z0
  z3:In xa.z3 ξ xb.z3
  z6:In xa.z6 ξ xb.z6
  z7:In xa.z7 ξ xb.z7
  z10:In xa.z10 ξ xb.z10
  z15:In xa.z15 ξ xb.z15
  z21:In xa.z21 ξ xb.z21
  z22:In xa.z22 ξ xb.z22
  z23:In xa.z23 ξ xb.z23
  z24:In xa.z24 ξ xb.z24
  z25:In xa.z25 ξ xb.z25
  z27:In xa.z27 ξ xb.z27
  z28:In xa.z28 ξ xb.z28
  z29:In xa.z29 ξ xb.z29
  z30:In xa.z30 ξ xb.z30
  z31:In xa.z31 ξ xb.z31
  D:In xa.D ξ xb.D
  L:In xa.L ξ xb.L
  Q:In xa.Q ξ xb.Q
  B:In xa.B ξ xb.B
  W:In xa.W ξ xb.W
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
def All23 (ξ:Pt) (T:ℕ → Ball) (t:ℕ → ℝ):= ∀ i,i<23 → (T i).In ξ (t i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem rebuild_ok {K:Mid.Knots} {h:Ball} {Y:Marked} {T:ℕ → Ball} {t:ℕ → ℝ}
    {fee tri pair cross:Ball} {q x y z:ℝ}
    (hh:h.In ξ K.h) (hY:Y.OK ξ K.P) (hT:All23 ξ T t)
    (hfee:fee.In ξ q) (htri:tri.In ξ x) (hpair:pair.In ξ y) (hcross:cross.In ξ z) :
    (rebuild h Y T fee tri pair cross).OK ξ (Mid.Load.mk K t q x y z).design:=by
  have ha:=(In.sub hh (In.one ξ))
  have hb:=(In.sub (In.mul ((In.ofN ξ) 2) hh) (In.one ξ))
  have hc:=(In.sub (In.mul ((In.ofN ξ) 3) hh) (In.one ξ))
  have hd:=(In.sub (In.mul ((In.ofN ξ) 4) hh) (In.one ξ))
  have he:=(In.sub (In.mul ((In.ofN ξ) 5) hh) (In.one ξ))
  have hf:=(In.mul (In.sub (In.mul ((In.ofN ξ) 6) hh) (In.one ξ)) (In.sub (In.mul ((In.ofN ξ) 7) hh) (In.one ξ)))
  have hz21:=(In.div (hT 16 (by decide)) ((In.ofN ξ) 2))
  have hz7:=(In.div (hT 17 (by decide)) ((In.ofN ξ) 2))
  have hz10:=(In.sub (hT 21 (by decide)) (In.mul ha hz21))
  have hz3:=(In.sub (In.add (hT 16 (by decide)) (In.mul hh hz10)) (In.mul (In.add (In.sub (In.mul ((In.ofN ξ) 3) (In.pow hh 2)) (In.mul ((In.ofN ξ) 3) hh)) (In.one ξ)) hz21))
  have hz22:=(In.div (In.add (In.add (hT 14 (by decide)) (In.mul (In.div ((In.ofN ξ) 2) hY.E) hz7)) (In.mul (In.div (In.mul ((In.ofN ξ) 2) hY.rt) hY.E) hz10)) (In.mul ((In.ofN ξ) 4) (In.pow ha 2)))
  have hp3:=(In.add (In.add (hT 3 (by decide)) (In.mul (In.div (In.mul ((In.ofN ξ) 2) hY.R) hY.E) hz3)) (In.mul (In.mul (In.mul (In.mul (In.mul ((In.ofN ξ) 3) (In.pow hY.V 2)) hb) hc) hd) htri))
  have hp7:=(In.sub (In.sub (hT 7 (by decide)) (In.mul (In.mul ((In.ofN ξ) 2) (In.add (In.sub (In.pow hh 2) (In.mul ((In.ofN ξ) 3) hh)) (In.one ξ))) hpair)) (In.mul (In.mul (In.mul (In.mul ((In.ofN ξ) 12) (In.pow hY.V 2)) (In.pow hb 2)) hc) htri))
  have hp20:=(In.add (In.sub (hT 20 (by decide)) (In.mul (In.mul ((In.ofN ξ) 2) (In.pow hh 2)) hpair)) (In.mul (In.mul (In.mul (In.mul (In.mul ((In.ofN ξ) 24) hh) (In.pow hY.V 2)) hb) hc) htri))
  have hq6:=(In.sub (In.add (hT 6 (by decide)) (In.mul (In.div (In.mul ((In.ofN ξ) 2) hY.m) hY.E) hfee)) (In.mul (In.mul (In.mul (In.mul ((In.ofN ξ) 12) hY.V) hb) (In.add (In.sub (In.mul ((In.ofN ξ) 15) (In.pow hh 2)) (In.mul ((In.ofN ξ) 7) hh)) (In.one ξ))) htri))
  have hq11:=(In.add (hT 11 (by decide)) (In.mul (In.mul (In.mul (In.mul ((In.ofN ξ) 6) hY.V) hb) hc) htri))
  have hq19:=(In.sub (hT 19 (by decide)) (In.mul (In.mul (In.mul (In.mul ((In.ofN ξ) 12) hY.V) hb) hc) htri))
  have hr8:=(In.add (In.add (In.sub (hT 8 (by decide)) hfee) (In.mul (In.mul (In.mul ((In.ofN ξ) 3) hb) (In.add (In.sub (In.mul ((In.ofN ξ) 18) (In.pow hh 2)) (In.mul ((In.ofN ξ) 6) hh)) (In.one ξ))) htri)) (In.mul (In.mul (In.mul ((In.ofN ξ) 12) hf) (In.add (In.sub (In.mul ((In.ofN ξ) 3) (In.pow hh 2)) (In.mul ((In.ofN ξ) 3) hh)) (In.one ξ))) hcross))
  have hr13:=(In.add (In.add (hT 13 (by decide)) (In.mul (In.mul (In.mul (In.mul ((In.ofN ξ) 3) hh) hb) hc) htri)) (In.mul (In.mul (In.mul (In.mul ((In.ofN ξ) 6) ha) hd) hf) hcross))
  have hr15:=(In.add (In.add (hT 15 (by decide)) (In.mul (In.mul (In.mul ((In.ofN ξ) 6) (In.pow hb 2)) hc) htri)) (In.mul (In.mul (In.mul (In.mul ((In.ofN ξ) 24) hh) ha) hf) hcross))
  have hr22:=(In.add (In.add (hT 22 (by decide)) (In.mul (In.mul (In.mul ((In.ofN ξ) 3) hb) hc) htri)) (In.mul (In.mul (In.mul ((In.ofN ξ) 6) ha) hf) hcross))
  have hpdelta:=(In.div (In.sub hp3 (In.mul ha (In.add hp7 hp20))) (In.mul ((In.ofN ξ) 2) hb))
  have hpL:=(In.div (In.sub (In.mul (In.mul ((In.ofN ξ) 2) ha) hpdelta) (In.add hp7 hp20)) (In.mul (In.mul ((In.ofN ξ) 6) hc) he))
  have hp24:=(In.div (In.add hp20 (In.mul (In.mul (In.mul ((In.ofN ξ) 6) hh) he) hpL)) (In.mul (In.mul ((In.ofN ξ) 2) ha) hb))
  have hp23:=(In.add hp24 hpdelta)
  have hqQ:=(In.div (In.sub hq6 (In.div (In.mul hh (In.sub hq19 hq11)) hb)) (In.mul (In.mul (In.mul ((In.ofN ξ) 12) ha) hc) he))
  have hq27:=(In.div (In.sub hq11 (In.mul (In.mul (In.mul ((In.ofN ξ) 12) hc) he) hqQ)) (In.mul (In.mul ((In.ofN ξ) 4) ha) hb))
  have hq28:=(In.div (In.sub hq19 (In.mul (In.mul (In.mul ((In.ofN ξ) 12) hc) he) hqQ)) (In.mul (In.mul ((In.ofN ξ) 4) ha) hb))
  have hrB:=(In.div (In.sub (In.add (In.sub hr13 (In.mul (In.mul ((In.ofN ξ) 2) hh) hr15)) (In.mul (In.mul ((In.ofN ξ) 2) hh) hr22)) (In.mul hb hr8)) (In.mul (In.mul (In.mul (In.mul ((In.ofN ξ) 6) ha) hb) hc) he))
  have hr29:=(In.div (In.add hr13 (In.mul (In.mul (In.mul (In.mul ((In.ofN ξ) 6) hh) hc) he) hrB)) (In.mul ha hb))
  have hr30:=(In.div (In.add hr15 (In.mul (In.mul (In.mul (In.mul ((In.ofN ξ) 6) (In.add hh (In.one ξ))) hc) he) hrB)) (In.mul (In.mul ((In.ofN ξ) 2) ha) hb))
  have hr31:=(In.div (In.add hr22 (In.mul (In.mul (In.mul ((In.ofN ξ) 6) hc) he) hrB)) (In.mul ha hb))
  have hz6:=(In.div (In.mul (In.neg (In.add (In.add (hT 9 (by decide)) (In.mul (In.div (In.mul ((In.ofN ξ) 2) hY.rt) hY.E) hz7)) (In.mul (In.mul (In.mul ((In.ofN ξ) 2) ha) hb) (In.add (In.add (In.add (In.mul hY.R hz21) (In.mul (In.mul ((In.ofN ξ) 2) hY.a) hz22)) (In.mul hY.g hp23)) (In.mul hY.u hp24))))) hY.E) ((In.ofN ξ) 2))
  have hz0:=(In.mul (In.sub (In.add (In.sub (In.add (In.sub (hT 4 (by decide)) (In.mul (In.div (In.pow hY.R 2) (In.pow hY.E 2)) hz3)) (In.mul hh hfee)) (In.mul (In.pow hh 2) (In.add (In.sub hr29 (In.mul ((In.ofN ξ) 2) hr30)) hr31))) (In.mul (In.mul ((In.ofN ξ) 9) (In.pow hh 3)) htri)) (In.mul (In.mul (In.mul (In.mul ((In.ofN ξ) 6) hb) hc) hf) hcross)) (In.pow hY.E 2))
  exact ⟨hz0,hz3,hz6,hz7,hz10,hfee,hz21,hz22,hp23,hp24,hpair,hq27,hq28,hr29,hr30,hr31,htri,hpL,hqQ,hrB,hcross⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
structure V3.OK (xa:V3) (ξ:Pt) (xb:Mid.Three):Prop where
  x:In xa.x ξ xb.x
  y:In xa.y ξ xb.y
  z:In xa.z ξ xb.z
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem ok_gplus {X:Grid} {X0:Mid.Wts} {r:Ball} {r0:ℝ} {Y:Grid} {Y0:Mid.Wts}
    (hX:Grid.OK X ξ X0) (hr:In r ξ r0) (hY:Grid.OK Y ξ Y0) :
    Grid.OK (gplus X r Y) ξ (Mid.Wts.plus X0 r0 Y0):=
   ⟨(In.add hX.z0 (In.mul hr hY.z0)),
   (In.add hX.z3 (In.mul hr hY.z3)),
   (In.add hX.z6 (In.mul hr hY.z6)),
   (In.add hX.z7 (In.mul hr hY.z7)),
   (In.add hX.z10 (In.mul hr hY.z10)),
   (In.add hX.z15 (In.mul hr hY.z15)),
   (In.add hX.z21 (In.mul hr hY.z21)),
   (In.add hX.z22 (In.mul hr hY.z22)),
   (In.add hX.z23 (In.mul hr hY.z23)),
   (In.add hX.z24 (In.mul hr hY.z24)),
   (In.add hX.z25 (In.mul hr hY.z25)),
   (In.add hX.z27 (In.mul hr hY.z27)),
   (In.add hX.z28 (In.mul hr hY.z28)),
   (In.add hX.z29 (In.mul hr hY.z29)),
   (In.add hX.z30 (In.mul hr hY.z30)),
   (In.add hX.z31 (In.mul hr hY.z31)),
   (In.add hX.D (In.mul hr hY.D)),
   (In.add hX.L (In.mul hr hY.L)),
   (In.add hX.Q (In.mul hr hY.Q)),
   (In.add hX.B (In.mul hr hY.B)),
   (In.add hX.W (In.mul hr hY.W))⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem ok_special10 {P:Marked} {P0:Pivot.Mk} {h:Ball} {h0:ℝ} {Z:Grid} {Z0:Mid.Wts}
    (hP:Marked.OK P ξ P0) (hh:In h ξ h0) (hZ:Grid.OK Z ξ Z0) :
    In (special10 P h Z) ξ (Z0.entry P0 h0 10):=
   (In.add (In.add (In.add (In.mul (In.mul (In.mul (In.mul (In.neg ((In.ofN ξ) 2)) hP.R) (In.sub hh (In.one ξ))) (In.sub (In.mul ((In.ofN ξ) 2) hh) (In.one ξ))) hZ.z23) (In.mul (In.mul (In.mul (In.mul (In.neg ((In.ofN ξ) 4)) hP.a) (In.sub hh (In.one ξ))) (In.sub (In.mul ((In.ofN ξ) 2) hh) (In.one ξ))) hZ.z27)) (In.mul (In.mul (In.mul (In.mul (In.neg ((In.ofN ξ) 2)) hP.g) (In.sub hh (In.one ξ))) (In.sub (In.mul ((In.ofN ξ) 2) hh) (In.one ξ))) hZ.z29)) (In.mul (In.mul (In.mul (In.mul (In.neg ((In.ofN ξ) 2)) hP.u) (In.sub hh (In.one ξ))) (In.sub (In.mul ((In.ofN ξ) 2) hh) (In.one ξ))) hZ.z30))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem ok_special12 {P:Marked} {P0:Pivot.Mk} {h:Ball} {h0:ℝ} {Z:Grid} {Z0:Mid.Wts}
    (hP:Marked.OK P ξ P0) (hh:In h ξ h0) (hZ:Grid.OK Z ξ Z0) :
    In (special12 P h Z) ξ (Z0.entry P0 h0 12):=
   (In.add (In.add (In.add (In.add (In.add (In.add (In.add (In.mul (In.div (In.one ξ) (In.pow hP.E 2)) hZ.z6) (In.mul (In.div (In.mul ((In.ofN ξ) 2) hP.rt) (In.pow hP.E 2)) hZ.z7)) (In.mul (In.div (In.pow hP.rt 2) (In.pow hP.E 2)) hZ.z10)) (In.mul (In.div (In.pow hP.m 2) (In.pow hP.E 2)) hZ.z15)) (In.mul (In.mul (In.mul ((In.ofN ξ) 2) (In.sub hh (In.one ξ))) (In.sub (In.mul ((In.ofN ξ) 2) hh) (In.one ξ))) hZ.z23)) (In.mul (In.mul (In.mul ((In.ofN ξ) 2) hh) (In.sub (In.mul ((In.ofN ξ) 2) hh) (In.one ξ))) hZ.z25)) (In.mul (In.mul (In.mul (In.mul (In.neg ((In.ofN ξ) 6)) (In.pow hP.V 2)) (In.sub (In.mul ((In.ofN ξ) 2) hh) (In.one ξ))) (In.add (In.sub (In.mul ((In.ofN ξ) 14) (In.pow hh 2)) (In.mul ((In.ofN ξ) 7) hh)) (In.one ξ))) hZ.D)) (In.mul (In.mul (In.mul ((In.ofN ξ) 6) (In.sub (In.mul ((In.ofN ξ) 5) hh) (In.one ξ))) (In.add (In.sub (In.mul ((In.ofN ξ) 2) (In.pow hh 2)) (In.mul ((In.ofN ξ) 4) hh)) (In.one ξ))) hZ.L))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem ok_special18 {P:Marked} {P0:Pivot.Mk} {h:Ball} {h0:ℝ} {Z:Grid} {Z0:Mid.Wts}
    (hP:Marked.OK P ξ P0) (hh:In h ξ h0) (hZ:Grid.OK Z ξ Z0) :
    In (special18 P h Z) ξ (Z0.entry P0 h0 18):=
   (In.add (In.add (In.add (In.mul (In.mul (In.mul (In.mul (In.neg ((In.ofN ξ) 2)) hP.R) (In.sub hh (In.one ξ))) (In.sub (In.mul ((In.ofN ξ) 2) hh) (In.one ξ))) hZ.z24) (In.mul (In.mul (In.mul (In.mul (In.neg ((In.ofN ξ) 4)) hP.a) (In.sub hh (In.one ξ))) (In.sub (In.mul ((In.ofN ξ) 2) hh) (In.one ξ))) hZ.z28)) (In.mul (In.mul (In.mul (In.mul (In.neg ((In.ofN ξ) 2)) hP.g) (In.sub hh (In.one ξ))) (In.sub (In.mul ((In.ofN ξ) 2) hh) (In.one ξ))) hZ.z30)) (In.mul (In.mul (In.mul (In.mul (In.neg ((In.ofN ξ) 2)) hP.u) (In.sub hh (In.one ξ))) (In.sub (In.mul ((In.ofN ξ) 2) hh) (In.one ξ))) hZ.z31))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem ok_vdet {A:V3} {A0:Mid.Three} {B:V3} {B0:Mid.Three} {C:V3} {C0:Mid.Three}
    (hA:V3.OK A ξ A0) (hB:V3.OK B ξ B0) (hC:V3.OK C ξ C0) :
    In (vdet A B C) ξ (Mid.Three.det A0 B0 C0):=
   (In.add (In.sub (In.mul hA.x (In.sub (In.mul hB.y hC.z) (In.mul hB.z hC.y))) (In.mul hA.y (In.sub (In.mul hB.x hC.z) (In.mul hB.z hC.x)))) (In.mul hA.z (In.sub (In.mul hB.x hC.y) (In.mul hB.y hC.x))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem ok_vsolve {A:V3} {A0:Mid.Three} {B:V3} {B0:Mid.Three} {C:V3} {C0:Mid.Three} {T:V3} {T0:Mid.Three}
    (hA:V3.OK A ξ A0) (hB:V3.OK B ξ B0) (hC:V3.OK C ξ C0) (hT:V3.OK T ξ T0) :
    V3.OK (vsolve A B C T) ξ (Mid.Three.solve A0 B0 C0 T0):=
   ⟨(In.div (ok_vdet hT hB hC) (ok_vdet hA hB hC)),
   (In.div (ok_vdet hA hT hC) (ok_vdet hA hB hC)),
   (In.div (ok_vdet hA hB hT) (ok_vdet hA hB hC))⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem packed_ok {K:Mid.Knots} {h:Ball} {P:Marked} {Z:Grid} {u:Mid.Wts}
    (hh:h.In ξ K.h) (hp:P.OK ξ K.P) (hz:Z.OK ξ u) :
    (packed h P Z).OK ξ (K.image u):=
  ⟨ok_special10 hp hh hz,ok_special12 hp hh hz,ok_special18 hp hh hz⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem missing_ok {K:Mid.Knots} {h:Ball} {P:Marked} {Z:Grid} {u:Mid.Wts}
    {T:ℕ → Ball} {t:ℕ → ℝ}
    (hh:h.In ξ K.h) (hp:P.OK ξ K.P) (ht:All23 ξ T t) (hz:Z.OK ξ u) :
    (missing h P T Z).OK ξ (K.residual t u):=
  ⟨(ht 10 (by decide)).sub (ok_special10 hp hh hz),
   (ht 12 (by decide)).sub (ok_special12 hp hh hz),
   (ht 18 (by decide)).sub (ok_special18 hp hh hz)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem recover_ok {K:Mid.Knots} {h fee:Ball} {P:Marked} {f:ℝ}
    {T:ℕ → Ball} {t:ℕ → ℝ}
    (hh:h.In ξ K.h) (hp:P.OK ξ K.P) (ht:All23 ξ T t) (hf:fee.In ξ f) :
    (recover h P T fee).1.In ξ K.determinant ∧
    (recover h P T fee).2.OK ξ (K.answer t f):=by
  have h0:All23 ξ (fun _=>0) (fun _=>0):=fun _ _=>(In.zero ξ)
  have u:=rebuild_ok (K:=K) hh hp ht hf (In.zero ξ) (In.zero ξ) (In.zero ξ)
  have x:=rebuild_ok (K:=K) hh hp h0 (In.zero ξ) (In.one ξ) (In.zero ξ) (In.zero ξ)
  have y:=rebuild_ok (K:=K) hh hp h0 (In.zero ξ) (In.zero ξ) (In.one ξ) (In.zero ξ)
  have z:=rebuild_ok (K:=K) hh hp h0 (In.zero ξ) (In.zero ξ) (In.zero ξ) (In.one ξ)
  have a:=packed_ok (K:=K) hh hp x
  have b:=packed_ok (K:=K) hh hp y
  have c:=packed_ok (K:=K) hh hp z
  have s:=ok_vsolve a b c (missing_ok (K:=K) hh hp ht u)
  exact ⟨ok_vdet a b c,ok_gplus (ok_gplus (ok_gplus u s.x x) s.y y) s.z z⟩
end AP.M5
end
section
section
namespace AP.Rule
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
section
variable (a:Env) (x y:Rule)
@[simp] lemma radd:real a (x+y)=real a x+real a y:=rfl
@[simp] lemma rsub:real a (x-y)=real a x-real a y:=rfl
@[simp] lemma rmul:real a (x*y)=real a x*real a y:=rfl
@[simp] lemma rinv:real a x⁻¹=(real a x)⁻¹:=rfl
@[simp] lemma rzero:real a 0=0:=by change ((0:ℕ):ℝ)=_;norm_num
@[simp] lemma rone:real a 1=1:=by change ((1:ℕ):ℝ)=_;norm_num
@[simp] lemma rneg:real a (-x) = -real a x:=by
  change ((0:ℕ):ℝ)-_=_
  simp
@[simp] lemma rdiv:real a (x/y)=real a x/real a y:=(div_eq_mul_inv ..).symm
@[simp] lemma rn (n:ℕ):real a (OfNat.ofNat n:Rule)=(n:ℝ):=rfl
@[simp] lemma rarg (n:ℕ):real a (.arg n)=a n:=rfl
@[simp] lemma rpow (n:ℕ):real a (x^n)=(real a x)^n:=by
  induction n with
  | zero => change real a 1=_;simp
  | succ n ih => change real a (x^n*x)=_;rw [rmul,ih,pow_succ]
end
variable {x:E} {V:E → Env}
lemma smooth (r:Rule) (h:Regular (V x) r)
    (g: ∀ i,ContDiffAt ℝ 1 (fun u=>V u i) x) :
    ContDiffAt ℝ 1 (fun u=>real (V u) r) x:=by
  induction r with
  | arg i => exact g i
  | num _ => exact contDiffAt_const
  | add _ _ a b => exact (a h.1).add (b h.2)
  | sub _ _ a b => exact (a h.1).sub (b h.2)
  | mul _ _ a b => exact (a h.1).mul (b h.2)
  | inv _ a => exact (a h.1).inv h.2
def vector (r:Rule) (v:Env) (a b c:ℝ):=
  real v (diff 0 r)*a+real v (diff 1 r)*b+real v (diff 2 r)*c
def seed (i:ℕ) (a b c:ℝ):=if i=0 then a else if i=1 then b else if i=2 then c else 0
lemma direction (r:Rule) {v:ℝ → Env} {a b c:ℝ} (h:Regular (v 0) r)
    (g: ∀ i,HasDerivAt (fun u=>v u i) (seed i a b c) 0) :
    HasDerivAt (fun u=>real (v u) r) (vector r (v 0) a b c) 0:=by
  induction r with
  | arg i =>
    apply (g i).congr_deriv
    unfold vector seed
    by_cases e:i=0
    · subst i; norm_num [diff]
    by_cases f:i=1
    · subst i; norm_num [diff]
    by_cases l:i=2
    · subst i; norm_num [diff]
    simp [diff,e,f,l]
  | num i =>
    apply (hasDerivAt_const (0:ℝ) (i:ℝ)).congr_deriv
    simp [vector,diff]
  | add _ _ l m =>
    apply ((l h.1).add (m h.2)).congr_deriv
    simp only [vector,diff,radd]
    ring
  | sub _ _ l m =>
    apply ((l h.1).sub (m h.2)).congr_deriv
    simp only [vector,diff,rsub]
    ring
  | mul _ _ l m =>
    apply ((l h.1).mul (m h.2)).congr_deriv
    simp only [vector,diff,radd,rmul]
    ring
  | inv _ l =>
    apply ((l h.1).inv h.2).congr_deriv
    simp only [vector,diff,rinv,rmul,rneg,div_eq_mul_inv]
    ring
theorem slope (r:Rule) (h:Regular (V x) r)
    (g: ∀ i,ContDiffAt ℝ 1 (fun u=>V u i) x)
    {a b c:ℝ} {y:E} (d: ∀ i,fderiv ℝ (fun u=>V u i) x y=seed i a b c) :
    fderiv ℝ (fun u=>real (V u) r) x y=vector r (V x) a b c:=by
  have he:HasDerivAt (fun t:ℝ=>x+t • y) y 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x
  let v:ℝ → Env:=fun t=>V (x+t • y)
  have ev:v 0=V x:=by simp [v]
  have eq: ∀ i,HasDerivAt (fun t=>v t i) (seed i a b c) 0:=by
    intro i
    rw [← d]
    exact ((g i).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 he (by simp)
  have dz:=direction r (v:=v) (by rw [ev];exact h) eq
  rw [ev] at dz
  exact (((smooth r h g).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 he (by simp)).unique dz
end AP.Rule
end
end
section
namespace AP
open MT.PE
namespace Code
def read (a:Rule.Env) (x:Code):Cell:=
  ⟨x.p.real a,x.o.real a,x.r.real a,x.z.real a⟩
section
variable (a:Rule.Env) (x y:Code)
@[simp] lemma read_add:read a (x+y)=read a x+read a y:=rfl
@[simp] lemma read_sub:read a (x-y)=read a x-read a y:=rfl
@[simp] lemma read_mul:read a (x*y)=read a x*read a y:=rfl
@[simp] lemma read_inv:read a x.inv1=(read a x).inv1:=by
  simp [read,inv1,Cell.inv1]
@[simp] lemma read_pure (u:Rule):read a (pure u)=Cell.constant (u.real a):=by
  simp [read,pure,Cell.constant]
@[simp] lemma read_p:x.p.real a=(x.read a).p:=rfl
@[simp] lemma read_r:x.r.real a=(x.read a).r:=rfl
@[simp] lemma read_z:x.z.real a=(x.read a).z:=rfl
end
end Code
namespace Chart
open Rule
variable (t:Bool)
end Chart
end AP
end
section
section
namespace AP.Signed
open MT MT.PE MT.PE.Mid MT.Pivot
abbrev Glob (a:Term):=a.x=0∧a.y=0∧a.z=0∧a.t=0
abbrev Loc (a:Term):=a.a=0∧a.b=0∧a.c=0
def shade (c:ℝ) (a:Term):Term:=
  ⟨c^2*a.a,a.b,a.c,c*a.x,a.y,a.z,a.t⟩
lemma shade_add (c:ℝ) (a b:Term) :
    shade c (a.add b)=(shade c a).add (shade c b):=by
  simp [shade,Term.add,mul_add]
lemma shade_times (c x:ℝ) (a:Term) :
    shade c (Term.times x a)=Term.times x (shade c a):=by
  simp [shade,Term.times]
  constructor <;> ring
lemma shade_sub (c:ℝ) (a b:Term) :
    shade c (a.sub b)=(shade c a).sub (shade c b):=by
  rw [Term.sub,shade_add,shade_times]
  rfl
def site (n:ℝ) (G:Row) (a b:Term):=
  a.a*(n*(b.a*G 0+b.b*G 1+b.c*G 2)+b.y*G 1+b.t*G 2)+
  a.b*(n*(b.a*G 1+b.b*G 16+b.c*G 3)+b.y*G 16+b.t*G 3)+
  a.c*(n*(b.a*G 2+b.b*G 3+b.c*G 4)+b.y*G 3+b.t*G 4)+
  a.x*(b.x*G 1+b.y*G 17+b.z*G 9+b.t*G 5)+
  a.y*(b.a*G 1+b.b*G 16+b.c*G 3+b.x*G 17+b.y*G 21+b.z*G 14+b.t*G 7)+
  a.z*(b.x*G 9+b.y*G 14+b.z*G 12+b.t*G 6)+
  a.t*(b.a*G 2+b.b*G 3+b.c*G 4+b.x*G 5+b.y*G 7+b.z*G 6+b.t*G 8)
variable (n:ℝ) (G:Row) (a b d:Term) (x:ℝ)
set_option maxHeartbeats 900000 in
lemma pair:a.pair b G n=site n G a b:=by
  simp only [Term.pair,Term.square,Cone.m0,Cone.m1,Term.add,site]
  ring
lemma swap:site n G a b=site n G b a:=by unfold site; ring
lemma add_l:site n G (a.add b) d=site n G a d+site n G b d:=by
  simp [site,Term.add,add_mul]
  ring
lemma add_r:site n G a (b.add d)=site n G a b+site n G a d:=by
  rw [swap,add_l,swap n G b,swap n G d]
lemma times_l:site n G (Term.times x a) b=x*site n G a b:=by
  simp [site,Term.times,mul_assoc,mul_add]
lemma times_r:site n G a (Term.times x b)=x*site n G a b:=by
  rw [swap,times_l,swap n G b]
lemma sub_l:site n G (a.sub b) d=site n G a d-site n G b d:=by
  rw [Term.sub,add_l,times_l,neg_one_mul,sub_eq_add_neg]
lemma sub_r:site n G a (b.sub d)=site n G a b-site n G a d:=by
  rw [swap,sub_l,swap n G b,swap n G d]
lemma loc_l {a:Term} (l:Loc a):site n G a b=site 1 G a b:=by
  simp only [site,l.1,l.2.1,l.2.2,zero_mul]
lemma loc_r {b:Term} (l:Loc b):site n G a b=site 1 G a b:=by
  rw [swap,loc_l n _ _ l,swap]
lemma glob {a b:Term} (l:Glob a) (r:Glob b) :
    site n G a b=n*site 1 G a b:=by
  simp only [site,l.1,l.2.1,l.2.2.1,l.2.2.2,r.2.1,r.2.2.2,zero_mul,add_zero]
  ring
set_option maxHeartbeats 1000000 in
lemma shaded (c:ℝ) (i:ℕ):Wts.factor c i*a.pair b (atom i) n =
    site n (atom i) (shade c a) (shade c b):=by
  let R (j:ℕ):=Wts.factor c j*atom i j
  have e:R=fun j=>Wts.factor c i*atom i j:=by
    ext j
    by_cases h:i=j <;> simp [R,atom,h]
  rw [pair]
  calc
    _=site n R a b:=by rw [e];unfold site;ring
    _=_:=by simp only [R,site,shade,Wts.factor];ring
end AP.Signed
end
end
section
section
namespace AP.Signed
open MT MT.PE MT.PE.Mid MT.Pivot
lemma Glob.add {a b:Term} (l:Glob a) (r:Glob b):Glob (a.add b):=by
  simp [Glob,Term.add,l.1,l.2.1,l.2.2.1,l.2.2.2,r.1,r.2.1,r.2.2.1,r.2.2.2]
lemma Glob.mul {a:Term} (l:Glob a) (w:ℝ):Glob (Term.times w a):=by
  simp [Glob,Term.times,l.1,l.2.1,l.2.2.1,l.2.2.2]
lemma Glob.sub {a b:Term} (l:Glob a) (r:Glob b):Glob (a.sub b):=
  l.add (r.mul _)
structure Board where
  e:ℝ
  H:ℝ
  w:ℝ
  V:ℝ
  K:ℝ
  η:ℝ
  X:Term
  Y:Term
  Z₀:Term
  C:Term
  L:Term
  J₀:Term
namespace Board
variable (B:Board)
def u:=B.e^2
def h:=B.u*B.H
def n:=1/B.h
def ρ:=B.e*B.V
def φ:=B.V^2
def Z:=(Term.times (B.w^2) B.Y).add (Term.times (4*B.H) B.Z₀)
def A:=B.Z.add (Term.times (4*B.H) B.C)
def J:=Term.times (-B.K*B.w) B.Y
def gap:=B.Y.sub (Term.times B.u B.Z₀)
def aux:=B.A.sub (Term.times 3 B.Z)
def rawU:=Term.times (1/B.u) B.Y
def rawZ:=Term.times (1/B.φ) B.Z
def rawA:=Term.times (1/(B.u*B.φ)) (B.L.add (Term.times B.u B.A))
def rawJ:=Term.times (1/(B.u*B.V)) ((Term.times B.e B.J).add B.J₀)
def Δ:=B.rawA.sub B.rawZ
def δ:=B.rawU.sub B.rawZ
structure OK:Prop where
  he:0<B.e
  hH:0<B.H
  hV:0<B.V
  hφ:B.φ=4*B.H+B.u*B.w^2
  hK:B.K*(1-2*B.h)=1
  X:Glob B.X
  Y:Glob B.Y
  Z₀:Glob B.Z₀
  C:Glob B.C
  L:Loc B.L
  J₀:Loc B.J₀
  A:B.A=(Term.times (4*B.η*B.u*B.H^2) B.X).add (Term.times (B.K^2*B.w^2) B.Y)
namespace OK
variable {B} (h:B.OK) (G:Row)
include h
lemma hu:0<B.u:=pow_pos h.he 2
lemma hh:0<B.h:=mul_pos h.hu h.hH
lemma hp:0<B.φ:=pow_pos h.hV 2
lemma gz:Glob B.Z:=(h.Y.mul _).add (h.Z₀.mul _)
lemma ga:Glob B.A:=h.gz.add (h.C.mul _)
lemma gx:Glob B.aux:=h.ga.sub (h.gz.mul _)
lemma gj:Glob B.J:=h.Y.mul _
lemma gg:Glob B.gap:=h.Y.sub (h.Z₀.mul _)
set_option maxHeartbeats 1200000 in
lemma first:B.Δ =
    Term.times (1/(B.u*B.φ)) (B.L.add (Term.times (4*B.u*B.H) B.C)):=by
  have hu:=h.hu
  have hp:=h.hp
  simp only [Δ,rawA,rawZ,Board.A,Term.sub,Term.add,Term.times,Term.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> field_simp <;> ring
set_option maxHeartbeats 1200000 in
lemma second:B.δ=Term.times (4*B.H/(B.u*B.φ)) B.gap:=by
  have hu:=h.hu
  have hp:=h.hp
  simp only [δ,rawU,rawZ,Z,gap,Term.sub,Term.add,Term.times,Term.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> field_simp <;> rw [h.hφ] <;> ring
set_option maxHeartbeats 1200000 in
lemma third:B.rawA.sub (Term.times 3 B.rawZ) =
    Term.times (1/(B.u*B.φ)) (B.L.add (Term.times B.u B.aux)):=by
  have hu:=h.hu
  have hp:=h.hp
  simp only [rawA,rawZ,aux,Term.sub,Term.add,Term.times,Term.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> field_simp <;> ring
lemma square:B.ρ^6*site B.n G B.Δ B.Δ =
    B.u*B.φ*(site 1 G B.L B.L+8*B.u*B.H*site 1 G B.C B.L +
      16*B.u*B.H*site 1 G B.C B.C):=by
  rw [h.first]
  simp only [times_l,times_r,add_l,add_r,loc_l B.n G _ h.L,loc_r B.n G _ h.L,
    glob B.n G h.C h.C,swap 1 G B.L B.C]
  have he:=h.he
  have hv:=h.hV
  have hH:=h.hH
  unfold ρ n Board.h u φ
  field_simp <;> ring
lemma skew:B.ρ^6*site B.n G B.δ B.δ =
    16*B.H*B.φ*site 1 G B.gap B.gap:=by
  rw [h.second,times_l,times_r,glob B.n G h.gg h.gg]
  have he:=h.he
  have hv:=h.hV
  have hH:=h.hH
  unfold ρ n Board.h u φ
  field_simp <;> ring
lemma mixed:B.ρ^6*site B.n G B.Δ B.δ =
    4*B.H*B.u*B.φ*(site 1 G B.L B.gap+4*site 1 G B.C B.gap):=by
  rw [h.first,h.second,times_l,times_r,add_l,times_l,loc_l B.n G _ h.L,
    glob B.n G h.C h.gg]
  have he:=h.he
  have hv:=h.hV
  have hH:=h.hH
  unfold ρ n Board.h u φ
  field_simp <;> ring
end OK
end Board
end AP.Signed
end
end
section
section
namespace AP.Signed.Board
open MT MT.PE MT.PE.Mid MT.Pivot
variable (B:Board)
def balance (G:Row):=B.u*B.φ^2*(site 1 G B.Y B.L-site 1 G B.J₀ B.J₀-
    2*B.e*site 1 G B.J B.J₀+4*B.u*B.η*B.H*site 1 G B.Y B.X)
def line (G:Row):=B.u*B.φ*B.V/4*
   (site 1 G ((Term.times B.e B.J).add B.J₀) B.L+B.u*site 1 G B.J₀ B.aux)
def rem:=(Term.times (B.u*B.K) B.C).add
   ((Term.times (-B.u^2*B.K) B.Z).sub B.gap)
def drift (G:Row):=B.e*B.w*B.φ*B.V*site 1 G B.Y B.rem
def rise (G:Row):=4*B.e*B.w*B.V*B.H*site 1 G B.gap B.gap
namespace OK
variable {B} (p:B.OK) (G:Row)
include p
lemma match_c:site 1 G B.Y B.A-site 1 G B.J B.J =
    4*B.u*B.η*B.H^2*site 1 G B.Y B.X:=by
  rw [p.A,J,add_r,times_l,times_r,times_r,times_r]
  ring
lemma double:B.ρ^6 *
    (site B.n G B.rawU B.rawA-site B.n G B.rawJ B.rawJ)=B.balance G:=by
  unfold rawU rawA rawJ
  simp only [add_r,add_l,times_l,times_r,loc_r B.n G _ p.L,loc_l B.n G _ p.J₀,
    loc_r B.n G _ p.J₀,glob B.n G p.Y p.ga,glob B.n G p.gj p.gj,swap 1 G B.J₀ B.J]
  rw [sub_eq_iff_eq_add.mp (p.match_c G)]
  have he:=p.he
  have hv:=p.hV
  have hH:=p.hH
  unfold balance ρ n h u φ
  field_simp <;> ring
lemma line_part:B.ρ^6/4*site B.n G B.rawJ (B.rawA.sub (Term.times 3 B.rawZ)) =
    B.line G-B.e*B.w*B.φ*B.V/(4*B.H)*(B.u*B.K)*site 1 G B.Y B.aux:=by
  rw [p.third,rawJ,times_l,times_r,add_r,loc_r B.n G _ p.L,times_r,
    add_l B.n,times_l B.n,glob B.n G p.gj p.gx,loc_l B.n G _ p.J₀]
  rw [show site 1 G B.J B.aux=(-B.K*B.w)*site 1 G B.Y B.aux from times_l _ _ _ _ _]
  have he:=p.he
  have hv:=p.hV
  have hH:=p.hH
  unfold line ρ n h u φ
  field_simp <;> ring
lemma shift_part :
    B.ρ^6*(-B.e*B.w/B.V)/4*site B.n G B.rawU
      ((Term.times 3 B.rawZ).sub B.rawU) =
    -B.e*B.w*B.φ*B.V/(4*B.H)*(3*B.u*site 1 G B.Y B.Z-B.φ*site 1 G B.Y B.Y):=by
  rw [rawU,rawZ,sub_r,times_r,times_l,times_r,times_l,times_r,
    glob B.n G p.Y p.gz,glob B.n G p.Y p.Y]
  have he:=p.he
  have hv:=p.hV
  have hH:=p.hH
  unfold ρ n h u φ
  field_simp <;> ring
lemma right:B.ρ^6*(B.e*B.w/B.V)/4*site B.n G B.δ B.δ=B.rise G:=by
  have e:=p.skew G
  unfold rise
  have hv:=p.hV
  calc
    _=(B.ρ^6*site B.n G B.δ B.δ)*(B.e*B.w/B.V)/4:=by ring
    _=_:=by rw [e]; unfold φ; field_simp; ring
lemma recover :
    B.u*B.K*site 1 G B.Y B.aux+3*B.u*site 1 G B.Y B.Z-B.φ*site 1 G B.Y B.Y =
    4*B.H*site 1 G B.Y B.rem:=by
  have hk:=p.hK
  unfold h at hk
  rw [p.hφ,aux,Board.A,rem,gap,Z]
  simp only [sub_r,add_r,times_r]
  linear_combination -2*B.u*(B.w^2*site 1 G B.Y B.Y+
    4*B.H*site 1 G B.Y B.Z₀)*hk
end OK
end AP.Signed.Board
end
end
section
section
namespace AP.Signed.Board
open MT MT.PE MT.PE.Mid MT.Pivot
variable (B:Board)
def primary (C:Tariff) (G:Row):=
    C.A*B.u*B.φ*(site 1 G B.L B.L+8*B.u*B.H*site 1 G B.C B.L+
      16*B.u*B.H*site 1 G B.C B.C) +
    16*C.B*B.H*B.φ*site 1 G B.gap B.gap +
    4*C.C*B.H*B.u*B.φ*(site 1 G B.L B.gap+4*site 1 G B.C B.gap) +
    C.D*B.balance G
def charge (C:Tariff) (b:Bool) (G:Row):=
  if b then B.primary C G+B.line G-B.drift G else B.primary C G-B.line G+B.drift G+B.rise G
def mean (C:Tariff) (G:Row):=
  C.A*site B.n G B.Δ B.Δ+C.B*site B.n G B.δ B.δ+C.C*site B.n G B.Δ B.δ+
  C.D*(site B.n G B.rawU B.rawA-site B.n G B.rawJ B.rawJ)
def angle (G:Row):=
  site B.n G B.rawJ (B.rawA.sub (Term.times 3 B.rawZ))/4
def adj (G:Row):=
  (-B.e*B.w/B.V)/4*site B.n G B.rawU ((Term.times 3 B.rawZ).sub B.rawU)
def reverse (G:Row):=
  (B.e*B.w/B.V)/4*site B.n G B.rawZ (B.rawZ.add B.rawU)
namespace OK
variable {B} (p:B.OK) (C:Tariff) (G:Row)
include p
lemma even:B.ρ^6*B.mean C G=B.primary C G:=by
  unfold mean primary
  linear_combination C.A*p.square G+C.B*p.skew G+C.C*p.mixed G+C.D*p.double G
lemma odd:B.ρ^6*(B.angle G+B.adj G)=B.line G-B.drift G:=by
  unfold angle adj drift
  have h:B.ρ^6*(site B.n G B.rawJ (B.rawA.sub (Term.times 3 B.rawZ))/4+
        (-B.e*B.w/B.V)/4*site B.n G B.rawU ((Term.times 3 B.rawZ).sub B.rawU)) =
      B.line G-B.e*B.w*B.φ*B.V/(4*B.H)*
       (B.u*B.K*site 1 G B.Y B.aux+3*B.u*site 1 G B.Y B.Z-B.φ*site 1 G B.Y B.Y):=by
    linear_combination p.line_part G+p.shift_part G
  rw [h,p.recover]
  have hh:=p.hH
  field_simp
lemma parallel:B.ρ^6*(B.reverse G+B.adj G)=B.rise G:=by
  rw [← p.right G,δ,reverse,adj]
  simp only [add_r,sub_l,sub_r,times_r,swap _ G B.rawZ B.rawU]
  ring
lemma reduce_low:B.ρ^6*(B.mean C G+B.angle G+B.adj G)=B.charge C true G:=by
  simp only [charge,↓reduceIte]
  linear_combination p.even C G+p.odd G
lemma reduce_high:B.ρ^6*(B.mean C G-B.angle G+B.reverse G)=B.charge C false G:=by
  simp only [charge,Bool.false_eq_true,↓reduceIte]
  linear_combination p.even C G-p.odd G+p.parallel G
end OK
end AP.Signed.Board
end
end
section
section
namespace AP.Signed
open MT MT.PE MT.PE.Mid MT.Pivot
structure Ground where
  e:ℝ
  d:ℝ
  v:ℝ
  w:ℝ
namespace Ground
variable (a:Ground)
def H:=1-a.d^2
def u:=a.e^2
def h:=a.u*a.H
def t:=a.u*a.w
def η:=1/(1-a.h)
def K:=1/(1-2*a.h)
def E:=1-a.h*a.η-a.t^2*a.K
def φ:=4*a.H+a.u*a.w^2
def V:=Real.sqrt a.φ
def X:Term:=⟨1,0,0,0,0,0,0⟩
def Y:Term:=⟨0,1/a.v^2,0,0,0,0,0⟩
def Z₀:Term:=⟨1/50,0,(49/50)/a.E,0,0,0,0⟩
def C:Term:=Term.sub
    ⟨a.η*a.u*a.H,a.u*(1-a.h)*a.K^2*a.w^2/a.v^2,0,0,0,0,0⟩ a.Z₀
def L:Term:=⟨0,0,0,4*a.η*a.e*a.u*a.H*a.w/a.v,
   -4*a.η*a.u^2*a.w^2*a.H*a.K*(1+a.h*a.K)/a.v^2,-4*a.e*a.w*a.K/a.v,4⟩
def J₀:Term:=⟨0,0,0,2*a.η*a.u*a.H/a.v,2*a.e*a.w*a.K/a.v^2,2/a.v,0⟩
def board:Board:=⟨a.e,a.H,a.w,a.V,a.K,a.η,X,a.Y,a.Z₀,a.C,a.L,a.J₀⟩
structure Fit (P:Base):Prop where
  he:0<a.e
  hv:0<a.v
  hh:P.h=a.h
  hc:2*a.h<1
  hw:PE.t P.h P.z=a.t
  hl:P.l=a.e*a.v
namespace Fit
variable {a} {P:Base} (f:a.Fit P)
include f
lemma hu:0<a.u:=pow_pos f.he 2
lemma hH:0<a.H:=by
  have h:0<a.h:=f.hh ▸ P.hh
  exact pos_of_mul_pos_right h f.hu.le
lemma hφ:0<a.φ:=add_pos_of_pos_of_nonneg (mul_pos (by norm_num) f.hH)
    (mul_nonneg f.hu.le (sq_nonneg _))
lemma hV:0<a.V:=Real.sqrt_pos.mpr f.hφ
lemma sq:a.V^2=a.φ:=Real.sq_sqrt f.hφ.le
lemma key:a.K*(1-2*a.h)=1:=one_div_mul_cancel (sub_pos.mpr f.hc).ne'
lemma alt:a.K^2=1+4*a.h*(1-a.h)*a.K^2:=by
  linear_combination (a.K*(1-2*a.h)+1)*f.key
lemma bias:P.b=a.h*a.η:=by
  have ht:=sub_pos.mpr P.he
  have h:=P.hb
  unfold η
  rw [← f.hh]
  field_simp
  linarith
lemma shape:P.z=a.t*a.K:=by
  rw [← f.hw,PE.t,f.hh]
  linear_combination -P.z*f.key
lemma energy:PE.E P.h P.b P.z=a.E:=by
  rw [PE.E,f.bias,f.hh,f.shape]
  unfold E
  linear_combination -a.t^2*a.K*f.key
lemma pos:0<a.E:=f.energy ▸ P.hE
lemma width (D:P.Data):2*D.w=a.e*a.V:=by
  have h:(2*D.w)^2=(a.e*a.V)^2:=by
    rw [mul_pow,mul_pow,D.hs,f.hw,f.hh,f.sq]
    unfold Ground.t Ground.h φ u
    ring
  nlinarith [D.hw,mul_pos f.he f.hV]
set_option maxHeartbeats 750000 in
lemma ok:a.board.OK:=by
  refine ⟨f.he,f.hH,f.hV,f.sq,f.key,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · simp [Glob,board,C,Z₀,Term.sub,Term.add,Term.times]
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩
  · simp only [Board.A,Board.Z,Board.u,board,C,Z₀,X,Y,Term.sub,Term.add,Term.times,
      Term.mk.injEq,u]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · ring
    · have h:=f.alt
      rw [show a.h=a.e^2*a.H from rfl] at h
      rw [show a.h=a.e^2*a.H from rfl]
      linear_combination -(a.w^2/a.v^2)*h
    all_goals ring
end Fit
end Ground
end AP.Signed
end
end
section
section
namespace AP.Signed
open MT MT.PE MT.PE.Mid MT.Pivot
structure Align (B:Board) (D:Device) (c:ℝ):Prop where
  U:shade c D.U=B.rawU
  A:shade c D.A=B.rawA
  Z:shade c D.Z=B.rawZ
  J:shade c D.J=B.rawJ
namespace Ground.Fit
variable {a:Ground} {P:Base} (f:a.Fit P)
include f
lemma rawU (D:P.Data):shade P.c D.device.U=a.board.rawU:=by
  rw [D.compatible.U]
  simp only [Base.rowU,shade,Board.rawU,Board.u,board,Y,Term.times,Term.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [f.hl,mul_pow,mul_comm]
lemma rawZ (D:P.Data):shade P.c D.device.Z=a.board.rawZ:=by
  have hc:=P.hc
  have hv:=f.hv
  have he:=f.he
  have hV:=f.hV
  have hE:=f.pos
  have hD:D.w=a.e*a.V/2:=by linarith [f.width D]
  simp only [Device.Z,Base.Data.device,shade,Board.rawZ,Board.Z,Board.φ,board,Y,Z₀,
    Term.add,Term.times,Term.mk.injEq,f.energy,f.hw,f.hl,hD,mul_zero,add_zero]
  rw [f.hh]
  unfold Ground.t Ground.h u
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> first | trivial | (field_simp <;> ring) | ring
lemma rawJ (D:P.Data):shade P.c D.device.J=a.board.rawJ:=by
  have hc:=P.hc
  have hv:=f.hv
  have he:=f.he
  have hV:=f.hV
  have hD:D.w=a.e*a.V/2:=by linarith [f.width D]
  rw [D.compatible.J]
  simp only [Base.rowJ,shade,Board.rawJ,Board.J,Board.u,board,Y,J₀,
    Term.add,Term.times,Term.mk.injEq,f.bias,f.hl,f.shape,hD,mul_zero,add_zero]
  unfold Ground.t Ground.h u
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> first | trivial | (field_simp <;> ring) | ring
set_option maxHeartbeats 1300000 in
lemma rawA (D:P.Data):shade P.c D.device.A=a.board.rawA:=by
  have hc:=P.hc
  have hv:=f.hv
  have he:=f.he
  have hV:=f.hV
  have hD:D.w=a.e*a.V/2:=by linarith [f.width D]
  have hh:a.η*(1+a.h*a.K)=a.K:=by
    have h1:0<1-a.h:=by linarith [f.hc]
    unfold η
    rw [div_mul_eq_mul_div,one_mul,div_eq_iff h1.ne']
    linear_combination -f.key
  have l: -4*a.η*a.u^2*a.w^2*a.H*a.K*(1+a.h*a.K)=
      -4*a.u^2*a.w^2*a.H*a.K^2:=by
    linear_combination -4*a.u^2*a.w^2*a.H*a.K*hh
  rw [D.compatible.A,Board.rawA,f.ok.A]
  simp only [Base.rowA,shade,Board.φ,Board.u,board,Y,X,L,l,
    Term.add,Term.times,Term.mk.injEq,hD,mul_zero,add_zero]
  rw [f.hw,f.shape,f.bias,f.hl,f.hh]
  unfold Ground.t Ground.h u
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> first | trivial | (field_simp <;> ring) | ring
theorem aligned (D:P.Data):Align a.board D.device P.c:=
  ⟨f.rawU D,f.rawA D,f.rawZ D,f.rawJ D⟩
end Ground.Fit
end AP.Signed
end
section
namespace AP.Signed
open MT MT.PE MT.PE.Mid MT.Pivot
namespace Align
variable {B:Board} {K:Device} {c:ℝ} (a:Align B K c)
variable (C:Tariff) (i:ℕ) (s:ℝ)
include a
set_option maxHeartbeats 900000 in
lemma core (e:ℝ):Wts.factor c i*MT.expand (C.localTerms K e) (atom i) B.n =
    B.mean C (atom i)+e*B.angle (atom i):=by
  simp only [MT.expand,Tariff.localTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,mul_add]
  simp only [show ∀ q r:ℝ,Wts.factor c i*(q*r)=q*(Wts.factor c i*r) by intros; ring,
    shaded,shade_sub,shade_times,a.U,a.A,a.Z,a.J,Board.mean,Board.angle,Board.Δ,Board.δ]
  ring
lemma lower (hn:B.n≠0) (hs:2*s-B.n=(-B.e*B.w/B.V)*B.n) :
    Wts.scaled c (C.low K B.n s) i =
      B.mean C (atom i)+B.angle (atom i)+B.adj (atom i):=by
  rw [Wts.scaled,Tariff.low,mul_add,a.core,one_mul]
  congr 1
  have h: ∀ e x:ℝ,Wts.factor c i*(e/4*x/B.n)=e/B.n/4*(Wts.factor c i*x):=
    by intros;ring
  rw [h,shaded,shade_sub,shade_times,a.U,a.Z,hs,mul_div_cancel_right₀ _ hn]
  rfl
lemma upper (hn:B.n≠0) (hs:2*s-B.n=(-B.e*B.w/B.V)*B.n) :
    Wts.scaled c (C.high K B.n s) i =
      B.mean C (atom i)-B.angle (atom i)+B.reverse (atom i):=by
  rw [Wts.scaled,Tariff.high,mul_add,a.core,neg_one_mul,←sub_eq_add_neg]
  congr 1
  have h: ∀ e x:ℝ,Wts.factor c i*(e/4*x/B.n)=e/B.n/4*(Wts.factor c i*x):=
    by intros;ring
  have hs' : B.n-2*s=(B.e*B.w/B.V)*B.n:=by linear_combination -hs
  rw [h,shaded,shade_add,a.U,a.Z,hs',mul_div_cancel_right₀ _ hn]
  rfl
end Align
def tariff (b:Bool):=if b then Tariff.low else Tariff.high
theorem Ground.Fit.paid {a:Ground} {P:Base} (f:a.Fit P) (D:P.Data)
    (C:Tariff) (i:ℕ) {s n:ℝ} (hn:n=1/P.h)
    (hs:2*s-n = -(PE.t P.h P.z)/(2*D.w)/P.h) (b:Bool) :
    (2*D.w)^6*Wts.scaled P.c (tariff b C D.device n s) i =
    a.board.charge C b (atom i):=by
  have he:=f.he
  have hn' : a.board.n= n:=by rw [hn,f.hh];rfl
  have hv:a.board.n≠0:=(one_div_pos.mpr f.ok.hh).ne'
  have hq:2*s-a.board.n=(-a.board.e*a.board.w/a.board.V)*a.board.n:=by
    rw [hn',hs,f.hw,f.width,hn]
    change -a.t/(a.e*a.V)/P.h=(-a.e*a.w/a.V)*(1/P.h)
    have hh:=P.hh
    have ht:=f.hV
    unfold Ground.t Ground.u
    field_simp <;> ring
  rw [← hn',show 2*D.w=a.board.ρ from f.width D]
  cases b
  · rw [tariff,if_neg (by decide: ¬false=true),(f.aligned D).upper C i s hv hq]
    exact f.ok.reduce_high C _
  · rw [tariff,if_pos rfl,(f.aligned D).lower C i s hv hq]
    exact f.ok.reduce_low C _
end AP.Signed
end
end
section
section
namespace AP.Signed
open MT MT.PE MT.PE.Mid MT.Pivot
def nominal (p q:ℕ → ℝ) (c L:ℝ):Row
  | 0 => (L-1)*(c^2)^2
  | 1 => (2*L-6)*c^2*p 1
  | 2 => (4*L-12)*c^2*p 2
  | 3 => 4*L*p 1*p 2-12*p 3
  | 4 => 4*L*(p 2)^2-12*p 4
  | 5 => 96*c*q 2
  | 6 => 192*q 3
  | 7 => -24*(4*p 2-6*p 3)
  | 8 => -48*(4*p 3-6*p 4)
  | 9 => -24*c*p 2
  | 10 => -32*c*p 3
  | 11 => 192*q 3
  | 12 => -48*p 3
  | 13 => -48*p 4
  | 14 => 48*q 2
  | 15 => -384*(p 3-p 4)
  | 16 => L*(p 1)^2-3*p 2
  | 17 => 8*c*q 1
  | 18 => -64*c*(p 2-p 3)
  | 19 => -32*(12*q 3-8*q 2)
  | 20 => -96*(p 2-p 3)
  | 21 => -4*p 1+6*p 2
  | 22 => -8*(16*p 2-48*p 3+36*p 4)
  | _ => 0
set_option maxHeartbeats 2800000 in
lemma nominal_ok {N k:ℕ} (h:k≤ N) (c L:ℝ) (i:ℕ) (hi:i<23) :
    Wts.scaled c (axisGap N k L) i=nominal (P N k) (T N k) c L i:=by
  have h0:P N k 0=1:=PolyF.p0 h
  interval_cases i <;>
    norm_num [Wts.scaled,axisGap,denominator,numerator,Wts.factor,h0,nominal,atom] <;> ring
end AP.Signed
end
end
section
section
namespace AP.Signed
open MT MT.PE MT.PE.Mid MT.PE.Spin
open MT.Pivot MT.FlowRoot Set
variable {N k:ℕ} {A:Par N k} {O:Spin A} {ε:ℝ}
variable {P:Base} {D:P.Data} {x:MT.FlowRoot.Vec 2} {d:ℝ}
def bas (O:Spin A) (ε z:ℝ) (x:MT.FlowRoot.Vec 2):Ground:=
  ⟨A.e,A.d,x 1,O.w ε z⟩
structure Anchor (B:Spin.Range O ε) (d:ℝ) (x:MT.FlowRoot.Vec 2)
    (P:Base) (D:P.Data):Prop where
  bound:d∈Icc 0 B.r
  law:O.Law ε (B.T.Z d) x
  hp:P.h=A.h
  hb:P.b=Spot.b A
  hc:P.center=O.point ε (B.T.Z d) x
  hw:D.w=O.P.width ε (B.T.Z d)
namespace Anchor
variable {B:Spin.Range O ε} (a:Anchor B d x P D)
include a
lemma center:P.c=x 0∧P.l=A.e*x 1∧P.z=(O.site ε (B.T.Z d)).z:=by
  exact ⟨congrArg Prod.fst a.hc,congrArg (fun t=>t.2.1) a.hc,
    congrArg (fun t=>t.2.2.2) a.hc⟩
lemma seven:7*P.h<1:=by rw [a.hp];linarith [A.height O.large]
lemma n:(N:ℝ)=1/P.h:=by rw [a.hp];exact (eq_div_iff A.hh.ne').mpr A.nh
lemma size:2*(O.P.center-ε*d)-N = -PE.t P.h P.z/(2*D.w)/P.h:=by
  rw [a.n,a.hp,a.center.2.2,O.shape,a.hw,Spin.Range.T,O.P.width_eq B.orient (B.R a.bound)]
  exact O.P.count B.orient (B.R a.bound)
lemma fit:(bas O ε (B.T.Z d) x).Fit P:=by
  have e:P.h=(bas O ε (B.T.Z d) x).h:=a.hp.trans A.Scl
  refine ⟨A.he,a.law.2.1,e,?_,?_,a.center.2.1⟩
  · rw [← e,a.hp]
    linarith [A.height O.large]
  · rw [a.hp,a.center.2.2,Spot.at_z]
    change A.e^2*(1*O.w ε (B.T.Z d))=A.e^2*O.w ε (B.T.Z d)
    rw [one_mul]
omit a in
def row (A:Par N k) (C:Tariff) (b:Bool) (c l r:ℝ) (g:Ground)
    (i:ℕ):=nominal (MT.P N k) (T N k) c l i-r*g.board.charge C b (atom i)
lemma corrected (C:Tariff) (b:Bool) (l r:ℝ) (i:ℕ) (hi:i<23) :
    Wts.scaled P.c
      (fun y=>axisGap N k l y-(2*D.w)^6*r*tariff b C D.device N (O.P.center-ε*d) y) i =
    row A C b (x 0) l r (bas O ε (B.T.Z d) x) i:=by
  let F:=tariff b C D.device N (O.P.center-ε*d)
  have h:k≤ N:=by have:=A.hn;omega
  calc
    _=Wts.scaled P.c (axisGap N k l) i -
         r*((2*D.w)^6*Wts.scaled P.c F i):=by unfold F Wts.scaled;ring
    _=_:=by
      unfold F
      rw [nominal_ok h _ _ i hi,a.fit.paid D C i a.n a.size b,a.center.1]
      rfl
end Anchor
end AP.Signed
end
end
section
namespace AP.M5
open MT MT.PE MT.PE.Mid MT.Pivot Ball Signed
variable {ξ:Pt}
lemma Ball.In.sqrt {x:Ball} {t:ℝ} (h:x.In ξ t) (u:0≤ t) :
    x.sqrt.In ξ (Real.sqrt t):=h.h.root u _
namespace Port
variable (x:Port)
structure OK (ξ:Pt) (a:Ground):Prop where
  e:x.e.In ξ a.e
  d:x.d.In ξ a.d
  v:x.v.In ξ a.v
  w:x.w.In ξ a.w
namespace OK
variable {x} {a:Ground} (m:x.OK ξ a)
include m
lemma H:x.H.In ξ a.H:=(In.one ξ).sub (m.d.pow 2)
lemma u:x.u.In ξ a.u:=m.e.pow 2
lemma h:x.h.In ξ a.h:=m.u.mul m.H
lemma t:x.t.In ξ a.t:=m.u.mul m.w
lemma η:x.η.In ξ a.η:=
  (In.one ξ).div ((In.one ξ).sub m.h)
lemma K:x.K.In ξ a.K:=
  (In.one ξ).div ((In.one ξ).sub ((In.ofN ξ 2).mul m.h))
lemma E:x.E.In ξ a.E:=
  ((In.one ξ).sub (m.h.mul m.η)).sub ((m.t.pow 2).mul m.K)
lemma φ:x.φ.In ξ a.φ:=
  ((In.ofN ξ 4).mul m.H).add (m.u.mul (m.w.pow 2))
lemma V {P:Base} (f:a.Fit P):x.V.In ξ a.V:=m.φ.sqrt f.hφ.le
lemma marks {P:Base} {c:Ball} (f:a.Fit P) (hc:c.In ξ P.c) :
    (x.marks c).OK ξ P.marks:=by
  have hl:=m.e.mul m.v
  have ht:=m.t
  have hh:=m.h
  have hz:=m.t.mul m.K
  have hb:=m.h.mul m.η
  have he:=m.E
  rw [← f.hl] at hl
  rw [← f.hw] at ht
  rw [← f.hh] at hh
  rw [← f.shape] at hz
  rw [← f.bias] at hb
  rw [← f.energy] at he
  have hw:=((m.e.mul m.w).mul m.K).div m.v
  have wa:a.e*a.w*a.K/a.v=P.z/P.l:=by
    rw [f.shape,f.hl]
    have e:=f.he
    have v:=f.hv
    unfold Ground.t Ground.u
    field_simp <;> ring
  rw [wa] at hw
  have wm:=(he.mul ((In.one ξ).sub hh)).mul hw
  rw [show PE.E P.h P.b P.z*(1-P.h)*(P.z/P.l) =
      PE.E P.h P.b P.z*q P.h P.z/P.l from by unfold q;ring] at wm
  have one:=In.one ξ
  have two:=In.ofN ξ 2
  exact ⟨hc,he,hl.pow 2,hl.mul ht,wm,hl.mul ((one.sub hh).mul hz),
    (one.sub (two.mul hb)).sub ((two.sub ((In.ofN ξ 3).mul hh)).mul (hz.pow 2)),
    ((one.sub (two.mul (hh.pow 2))).mul (hz.pow 2)).add ((two.mul hh).mul hb),hw⟩
end OK
end Port
end AP.M5
end
section
namespace AP.M5
open MT MT.PE MT.PE.Mid MT.Pivot Ball
variable {ξ:Pt}
namespace Site
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
structure Fits (X:Site) (ξ:Pt) (A:Term):Prop where
  a:X.a.In ξ A.a
  b:X.b.In ξ A.b
  c:X.c.In ξ A.c
  x:X.x.In ξ A.x
  y:X.y.In ξ A.y
  z:X.z.In ξ A.z
  t:X.t.In ξ A.t
variable {X Y:Site} {a b:Term} (l:X.Fits ξ a) (r:Y.Fits ξ b)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma Fits.add (l:X.Fits ξ a) (r:Y.Fits ξ b) :
    (X.add Y).Fits ξ (a.add b):=
  ⟨(l.a.add r.a),(l.b.add r.b),(l.c.add r.c),(l.x.add r.x),(l.y.add r.y),(l.z.add r.z),(l.t.add r.t)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma Fits.sub (l:X.Fits ξ a) (r:Y.Fits ξ b) :
    (X.sub Y).Fits ξ (a.sub b):=
  ⟨(l.a.add ((In.one ξ).neg.mul r.a)),(l.b.add ((In.one ξ).neg.mul r.b)),(l.c.add ((In.one ξ).neg.mul r.c)),(l.x.add ((In.one ξ).neg.mul r.x)),(l.y.add ((In.one ξ).neg.mul r.y)),(l.z.add ((In.one ξ).neg.mul r.z)),(l.t.add ((In.one ξ).neg.mul r.t))⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma Fits.Scl {x:Ball} {t:ℝ} (l:X.Fits ξ a) (s:x.In ξ t) :
    (Site.Scl x X).Fits ξ (Term.times t a):=
  ⟨(s.mul l.a),(s.mul l.b),(s.mul l.c),(s.mul l.x),(s.mul l.y),(s.mul l.z),(s.mul l.t)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma spot_ok {x:Ball} {t:ℝ} (h:x.In ξ t) (i j:ℕ) :
    (spot x i j).In ξ (t*atom i j):=by
  unfold spot atom
  split
  · rw [mul_one]
    exact h
  · rw [mul_zero]
    exact In.zero ξ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma Fits.dot (l:X.Fits ξ a) (r:Y.Fits ξ b) (i:ℕ) :
    (X.dot Y i).In ξ (Signed.site 1 (atom i) a b):=by
  simp only [Signed.site,one_mul]
  exact (In.add (In.add (In.add (In.add (In.add (In.add (In.mul l.a (In.add (In.add (In.add (In.add (spot_ok r.a i 0) (spot_ok r.b i 1)) (spot_ok r.c i 2)) (spot_ok r.y i 1)) (spot_ok r.t i 2))) (In.mul l.b (In.add (In.add (In.add (In.add (spot_ok r.a i 1) (spot_ok r.b i 16)) (spot_ok r.c i 3)) (spot_ok r.y i 16)) (spot_ok r.t i 3)))) (In.mul l.c (In.add (In.add (In.add (In.add (spot_ok r.a i 2) (spot_ok r.b i 3)) (spot_ok r.c i 4)) (spot_ok r.y i 3)) (spot_ok r.t i 4)))) (In.mul l.x (In.add (In.add (In.add (spot_ok r.x i 1) (spot_ok r.y i 17)) (spot_ok r.z i 9)) (spot_ok r.t i 5)))) (In.mul l.y (In.add (In.add (In.add (In.add (In.add (In.add (spot_ok r.a i 1) (spot_ok r.b i 16)) (spot_ok r.c i 3)) (spot_ok r.x i 17)) (spot_ok r.y i 21)) (spot_ok r.z i 14)) (spot_ok r.t i 7)))) (In.mul l.z (In.add (In.add (In.add (spot_ok r.x i 9) (spot_ok r.y i 14)) (spot_ok r.z i 12)) (spot_ok r.t i 6)))) (In.mul l.t (In.add (In.add (In.add (In.add (In.add (In.add (spot_ok r.a i 2) (spot_ok r.b i 3)) (spot_ok r.c i 4)) (spot_ok r.x i 5)) (spot_ok r.y i 7)) (spot_ok r.z i 6)) (spot_ok r.t i 8))))
end Site
end AP.M5
end
section
namespace AP.M5
open MT MT.PE MT.PE.Mid MT.Pivot Ball
variable {ξ:Pt}
namespace Port
namespace OK
variable {x:Port} {a:Signed.Ground} (m:x.OK ξ a)
include m
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma X:(x.X).Fits ξ a.board.X:=
   ⟨(In.one ξ),(In.zero ξ),(In.zero ξ),(In.zero ξ),(In.zero ξ),(In.zero ξ),(In.zero ξ)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma Y:(x.Y).Fits ξ a.board.Y:=
   ⟨(In.zero ξ),(In.div (In.one ξ) (In.pow m.v 2)),(In.zero ξ),(In.zero ξ),(In.zero ξ),(In.zero ξ),(In.zero ξ)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma Z₀:(x.Z₀).Fits ξ a.board.Z₀:=
   ⟨(In.div (In.one ξ) (In.ofN ξ 50)),(In.zero ξ),(In.div (In.div (In.ofN ξ 49) (In.ofN ξ 50)) m.E),(In.zero ξ),(In.zero ξ),(In.zero ξ),(In.zero ξ)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma head:(x.head).Fits ξ (Term.mk (a.η*a.u*a.H) (a.u*(1-a.h)*a.K^2*a.w^2/a.v^2) 0 0 0 0 0):=
   ⟨(In.mul (In.mul m.η m.u) m.H),(In.div (In.mul (In.mul (In.mul m.u (In.sub (In.one ξ) m.h)) (In.pow m.K 2)) (In.pow m.w 2)) (In.pow m.v 2)),(In.zero ξ),(In.zero ξ),(In.zero ξ),(In.zero ξ),(In.zero ξ)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma C:(x.C).Fits ξ a.board.C:=
   (Site.Fits.sub m.head m.Z₀)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma L:(x.L).Fits ξ a.board.L:=
   ⟨(In.zero ξ),(In.zero ξ),(In.zero ξ),(In.div (In.mul (In.mul (In.mul (In.mul (In.mul (In.ofN ξ 4) m.η) m.e) m.u) m.H) m.w) m.v),(In.div (In.mul (In.mul (In.mul (In.mul (In.mul (In.mul (In.neg (In.ofN ξ 4)) m.η) (In.pow m.u 2)) (In.pow m.w 2)) m.H) m.K) (In.add (In.one ξ) (In.mul m.h m.K))) (In.pow m.v 2)),(In.div (In.mul (In.mul (In.mul (In.neg (In.ofN ξ 4)) m.e) m.w) m.K) m.v),(In.ofN ξ 4)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma J₀:(x.J₀).Fits ξ a.board.J₀:=
   ⟨(In.zero ξ),(In.zero ξ),(In.zero ξ),(In.div (In.mul (In.mul (In.mul (In.ofN ξ 2) m.η) m.u) m.H) m.v),(In.div (In.mul (In.mul (In.mul (In.ofN ξ 2) m.e) m.w) m.K) (In.pow m.v 2)),(In.div (In.ofN ξ 2) m.v),(In.zero ξ)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma Z:(x.Z).Fits ξ a.board.Z:=
   (Site.Fits.add (Site.Fits.Scl m.Y (In.pow m.w 2)) (Site.Fits.Scl m.Z₀ (In.mul (In.ofN ξ 4) m.H)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma A:(x.A).Fits ξ a.board.A:=
   (Site.Fits.add m.Z (Site.Fits.Scl m.C (In.mul (In.ofN ξ 4) m.H)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma J:(x.J).Fits ξ a.board.J:=
   (Site.Fits.Scl m.Y (In.mul (In.neg m.K) m.w))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma gap:(x.gap).Fits ξ a.board.gap:=
   (Site.Fits.sub m.Y (Site.Fits.Scl m.Z₀ m.u))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma aux:(x.aux).Fits ξ a.board.aux:=
   (Site.Fits.sub m.A (Site.Fits.Scl m.Z (In.ofN ξ 3)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma rem:(x.rem).Fits ξ a.board.rem:=
   (Site.Fits.add (Site.Fits.Scl m.C (In.mul m.u m.K)) (Site.Fits.sub (Site.Fits.Scl m.Z (In.mul (In.neg (In.pow m.u 2)) m.K)) m.gap))
end OK
end Port
end AP.M5
end
section
namespace AP.M5
open MT MT.PE MT.PE.Mid MT.Pivot Ball
variable {ξ:Pt}
namespace Port
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma a1_ok (ξ:Pt) (C:Tariff):(a1 C).In ξ C.A:=by
  cases C with
  | mk b =>
    cases b
    · exact (In.one ξ)
    · exact (In.div (In.ofN ξ 9) (In.ofN ξ 16))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma a2_ok (ξ:Pt) (C:Tariff):(a2 C).In ξ C.B:=by
  cases C with
  | mk b =>
    cases b
    · exact (In.div (In.one ξ) (In.ofN ξ 40))
    · exact (In.div (In.ofN ξ 3) (In.ofN ξ 32))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma a3_ok (ξ:Pt) (C:Tariff):(a3 C).In ξ C.C:=by
  cases C with
  | mk b =>
    cases b
    · exact (In.zero ξ)
    · exact (In.div (In.neg (In.one ξ)) (In.ofN ξ 4))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma a4_ok (ξ:Pt) (C:Tariff):(a4 C).In ξ C.D:=by
  cases C with
  | mk b =>
    cases b
    · exact (In.ofN ξ 3)
    · exact (In.ofN ξ 2)
namespace OK
variable {x:Port} {a:Signed.Ground} {P:Base} (m:x.OK ξ a) (f:a.Fit P)
include m f
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma balance (i:ℕ) :
    (x.balance i).In ξ (a.board.balance (atom i)):=by
  have hφ:x.φ.In ξ a.board.φ:=by rw [f.ok.hφ];exact m.φ
  exact (In.mul (In.mul m.u (In.pow hφ 2)) (In.add (In.sub (In.sub (Site.Fits.dot m.Y m.L i) (Site.Fits.dot m.J₀ m.J₀ i)) (In.mul (In.mul (In.ofN ξ 2) m.e) (Site.Fits.dot m.J m.J₀ i))) (In.mul (In.mul (In.mul (In.mul (In.ofN ξ 4) m.u) m.η) m.H) (Site.Fits.dot m.Y m.X i))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma line (i:ℕ) :
    (x.line i).In ξ (a.board.line (atom i)):=by
  have hφ:x.φ.In ξ a.board.φ:=by rw [f.ok.hφ];exact m.φ
  have hv:=m.V f
  exact (In.mul (In.div (In.mul (In.mul m.u hφ) hv) (In.ofN ξ 4)) (In.add (Site.Fits.dot (Site.Fits.add (Site.Fits.Scl m.J m.e) m.J₀) m.L i) (In.mul m.u (Site.Fits.dot m.J₀ m.aux i))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma drift (i:ℕ) :
    (x.drift i).In ξ (a.board.drift (atom i)):=by
  have hφ:x.φ.In ξ a.board.φ:=by rw [f.ok.hφ];exact m.φ
  have hv:=m.V f
  exact (In.mul (In.mul (In.mul (In.mul m.e m.w) hφ) hv) (Site.Fits.dot m.Y m.rem i))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma rise (i:ℕ) :
    (x.rise i).In ξ (a.board.rise (atom i)):=by
  have hv:=m.V f
  exact (In.mul (In.mul (In.mul (In.mul (In.mul (In.ofN ξ 4) m.e) m.w) hv) m.H) (Site.Fits.dot m.gap m.gap i))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma primary (C:Tariff) (i:ℕ) :
    (x.primary C i).In ξ (a.board.primary C (atom i)):=by
  have hφ:x.φ.In ξ a.board.φ:=by rw [f.ok.hφ];exact m.φ
  exact (In.add (In.add (In.add (In.mul (In.mul (In.mul (a1_ok ξ C) m.u) hφ) (In.add (In.add (Site.Fits.dot m.L m.L i) (In.mul (In.mul (In.mul (In.ofN ξ 8) m.u) m.H) (Site.Fits.dot m.C m.L i))) (In.mul (In.mul (In.mul (In.ofN ξ 16) m.u) m.H) (Site.Fits.dot m.C m.C i)))) (In.mul (In.mul (In.mul (In.mul (In.ofN ξ 16) (a2_ok ξ C)) m.H) hφ) (Site.Fits.dot m.gap m.gap i))) (In.mul (In.mul (In.mul (In.mul (In.mul (In.ofN ξ 4) (a3_ok ξ C)) m.H) m.u) hφ) (In.add (Site.Fits.dot m.L m.gap i) (In.mul (In.ofN ξ 4) (Site.Fits.dot m.C m.gap i))))) (In.mul (a4_ok ξ C) (m.balance f i)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem charge (C:Tariff) (b:Bool) (i:ℕ) :
    (x.charge C b i).In ξ (a.board.charge C b (atom i)):=by
  cases b
  · exact (((m.primary f C i).sub (m.line f i)).add (m.drift f i)).add (m.rise f i)
  · exact ((m.primary f C i).add (m.line f i)).sub (m.drift f i)
end OK
end Port
end AP.M5
end
section
namespace AP.M5
open MT MT.PE MT.PE.Mid MT.Pivot Ball
variable {ξ:Pt}
variable {N k:ℕ} {A:Par N k}
namespace Port
variable (x:Port)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
structure Frame (ξ:Pt) (A:Par N k):Prop where
  h:x.h.In ξ A.h
  e:x.e.In ξ A.e
  d:x.d.In ξ A.d
namespace Frame
variable {x} (g:x.Frame ξ A)
include g
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma arg (j:ℕ):(x.arg j).In ξ (A.arg j):=
  (In.one ξ).sub (((In.ofN ξ 2).mul (In.ofNat ξ j)).mul g.h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma pc (j:ℕ) (hj:j≤4):(x.pc j).In ξ (P N k j):=by
  induction j with
  | zero =>
    have hk:k≤ N:=by have:=A.hn;omega
    rw [Port.pc,PolyF.p0 hk]
    exact In.one ξ
  | succ j ih =>
    rw [Port.pc,(A.ratio (show j≤3 by omega)).1]
    exact ((ih (by omega)).mul (((g.arg j).pow 2).sub ((g.e.mul g.d).pow 2))).div
        ((g.arg j).mul ((g.arg j).sub g.h))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma qc (j:ℕ) (hj:j≤3):(x.qc j).In ξ (T N k j):=by
  rw [(A.ratio hj).2]
  exact (g.e.neg.mul g.d).mul ((g.pc j (by omega)).div (g.arg j))
end Frame
end Port
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem nominal_ok {x:Port} (g:x.Frame ξ A) {c L:Ball} {u v:ℝ}
    (hc:c.In ξ u) (hl:L.In ξ v) :
    All23 ξ (nominal x.pc x.qc c L) (Signed.nominal (P N k) (T N k) u v):=by
  have hp:=g.pc
  have hq:=g.qc
  intro i hi
  interval_cases i
  · exact (In.mul (In.sub hl (In.one ξ)) (In.pow (In.pow hc 2) 2))
  · exact (In.mul (In.mul (In.sub (In.mul (In.ofN ξ 2) hl) (In.ofN ξ 6)) (In.pow hc 2)) (hp 1 (by decide)))
  · exact (In.mul (In.mul (In.sub (In.mul (In.ofN ξ 4) hl) (In.ofN ξ 12)) (In.pow hc 2)) (hp 2 (by decide)))
  · exact (In.sub (In.mul (In.mul (In.mul (In.ofN ξ 4) hl) (hp 1 (by decide))) (hp 2 (by decide))) (In.mul (In.ofN ξ 12) (hp 3 (by decide))))
  · exact (In.sub (In.mul (In.mul (In.ofN ξ 4) hl) (In.pow (hp 2 (by decide)) 2)) (In.mul (In.ofN ξ 12) (hp 4 (by decide))))
  · exact (In.mul (In.mul (In.ofN ξ 96) hc) (hq 2 (by decide)))
  · exact (In.mul (In.ofN ξ 192) (hq 3 (by decide)))
  · exact (In.mul (In.neg (In.ofN ξ 24)) (In.sub (In.mul (In.ofN ξ 4) (hp 2 (by decide))) (In.mul (In.ofN ξ 6) (hp 3 (by decide)))))
  · exact (In.mul (In.neg (In.ofN ξ 48)) (In.sub (In.mul (In.ofN ξ 4) (hp 3 (by decide))) (In.mul (In.ofN ξ 6) (hp 4 (by decide)))))
  · exact (In.mul (In.mul (In.neg (In.ofN ξ 24)) hc) (hp 2 (by decide)))
  · exact (In.mul (In.mul (In.neg (In.ofN ξ 32)) hc) (hp 3 (by decide)))
  · exact (In.mul (In.ofN ξ 192) (hq 3 (by decide)))
  · exact (In.mul (In.neg (In.ofN ξ 48)) (hp 3 (by decide)))
  · exact (In.mul (In.neg (In.ofN ξ 48)) (hp 4 (by decide)))
  · exact (In.mul (In.ofN ξ 48) (hq 2 (by decide)))
  · exact (In.mul (In.neg (In.ofN ξ 384)) (In.sub (hp 3 (by decide)) (hp 4 (by decide))))
  · exact (In.sub (In.mul hl (In.pow (hp 1 (by decide)) 2)) (In.mul (In.ofN ξ 3) (hp 2 (by decide))))
  · exact (In.mul (In.mul (In.ofN ξ 8) hc) (hq 1 (by decide)))
  · exact (In.mul (In.mul (In.neg (In.ofN ξ 64)) hc) (In.sub (hp 2 (by decide)) (hp 3 (by decide))))
  · exact (In.mul (In.neg (In.ofN ξ 32)) (In.sub (In.mul (In.ofN ξ 12) (hq 3 (by decide))) (In.mul (In.ofN ξ 8) (hq 2 (by decide)))))
  · exact (In.mul (In.neg (In.ofN ξ 96)) (In.sub (hp 2 (by decide)) (hp 3 (by decide))))
  · exact (In.add (In.mul (In.neg (In.ofN ξ 4)) (hp 1 (by decide))) (In.mul (In.ofN ξ 6) (hp 2 (by decide))))
  · exact (In.mul (In.neg (In.ofN ξ 8)) (In.add (In.sub (In.mul (In.ofN ξ 16) (hp 2 (by decide))) (In.mul (In.ofN ξ 48) (hp 3 (by decide)))) (In.mul (In.ofN ξ 36) (hp 4 (by decide)))))
end AP.M5
end
section
section
namespace AP.Signed
open MT MT.PE MT.PE.Mid MT.Pivot
def tune (h:ℝ) (R:Row) (f:ℝ):=(2*f-1)*R 16/(1+3*h-3*h^2)
def adjust (h r b t:ℝ) (R:Row) (i:ℕ):=
  if i=7 then R i-2*b*h^2 else
  if i=9 then R i+2*t*r*(1-h)*(1-2*h) else
  if i=12 then R i+2*b*h^2 else
  if i=16 then R i-t*(1-3*h+3*h^2) else
  if i=20 then R i-2*b*(1-3*h+h^2) else
  if i=21 then R i-t*(h-1) else R i
abbrev For (P:Base) (F:Form) (R:Row):=
  ∀ i:ℕ,i<23 → Wts.scaled P.c F i=R i
variable {P:Base} {F:Form} {R:Row}
set_option maxHeartbeats 2100000 in
lemma tuned (e:For P F R) (b t:ℝ) (i:ℕ) (hi:i<23)
    (ho: ¬ omitted i) :
    Wts.scaled P.c (tilt P F b t) i=adjust P.h P.marks.R b t R i:=by
  have eq:P.marks.C=P.c:=rfl
  have hc:=P.hc
  rw [Wts.scaled,tilt,mul_sub,diff_eq P.marks P.hh P.hc]
  change Wts.scaled P.c F i-_=_
  rw [e i hi]
  interval_cases i <;>
    norm_num [omitted] at ho <;>
    norm_num [atom,adjust,Mid.expand,Wts.factor,eq]
  all_goals field_simp <;> ring
lemma table_agree {S T:Row} (K:Knots) (fee:ℝ)
    (h: ∀ i:ℕ,i<23 → ¬ omitted i → S i=T i) :
    K.answer S fee=K.answer T fee:=by
  have e3:=h 3 (by decide) (by norm_num [omitted])
  have e4:=h 4 (by decide) (by norm_num [omitted])
  have e6:=h 6 (by decide) (by norm_num [omitted])
  have e7:=h 7 (by decide) (by norm_num [omitted])
  have e8:=h 8 (by decide) (by norm_num [omitted])
  have e9:=h 9 (by decide) (by norm_num [omitted])
  have e10:=h 10 (by decide) (by norm_num [omitted])
  have e11:=h 11 (by decide) (by norm_num [omitted])
  have e12:=h 12 (by decide) (by norm_num [omitted])
  have e13:=h 13 (by decide) (by norm_num [omitted])
  have e14:=h 14 (by decide) (by norm_num [omitted])
  have e15:=h 15 (by decide) (by norm_num [omitted])
  have e16:=h 16 (by decide) (by norm_num [omitted])
  have e17:=h 17 (by decide) (by norm_num [omitted])
  have e18:=h 18 (by decide) (by norm_num [omitted])
  have e19:=h 19 (by decide) (by norm_num [omitted])
  have e20:=h 20 (by decide) (by norm_num [omitted])
  have e21:=h 21 (by decide) (by norm_num [omitted])
  have e22:=h 22 (by decide) (by norm_num [omitted])
  have e:K.rhs S fee=K.rhs T fee:=by
    simp only [Knots.rhs,Load.design,Load.z0,Load.z6,Load.p3,Load.p7,Load.p20,
      Load.q6,Load.q11,Load.q19,Load.r8,Load.r13,Load.r15,Load.r22,Load.z22,Load.z3,
      Load.z10,Load.z21,Load.z7,e3,e4,e6,e7,e8,e9,e11,e13,e14,e15,e16,e17,e19,e20,e21,e22]
  simp only [Knots.answer,Knots.solution,Knots.residual,e,e10,e12,e18]
def matrix (K:Knots) (R:Row) (fee b f:ℝ):=
  let t:=tune K.h R f
  let U:=adjust K.h K.P.R b t R
  Mid.change ((K.answer U fee).mat (R 0) (R 1)) b t
/-- A successful pin test forces the Cramer denominator to be nonzero.
The diagonal correction cancels when the two signed pivots are added. -/
private theorem table_nonsingular (K:Knots) (R:Row) (fee b f:ℝ)
    (ok:(matrix K R fee b f).Good) : K.determinant ≠ 0 := by
  let U:=adjust K.h K.P.R b (tune K.h R f) R
  have p:0<(K.answer U fee).z25/2+b/2:=ok.pair.1
  have q:0≤(K.answer U fee).z25/2-b/2:=ok.minus
  intro hz
  have hy:(K.solution U fee).y=0:=by
    change Three.det (K.image K.X) (K.residual U (K.rhs U fee)) (K.image K.Z) / K.determinant = 0
    rw [hz,div_zero]
  have zero:(K.answer U fee).z25=0:=by
    change 0+(K.solution U fee).x*0+(K.solution U fee).y*1+(K.solution U fee).z*0=0
    simp only [hy,mul_zero,mul_one,zero_add]
  rw [zero,zero_div,zero_add] at p
  rw [zero,zero_div,zero_sub] at q
  exact (not_lt_of_ge (neg_nonneg.mp q)) p
theorem purchase (h:7*P.h<1)
    (e:For P F R) {fee b f:ℝ}
    (s:(matrix (knots P h) R fee b f).Good) :
    Spin.purchase P F:=by
  refine ⟨h,table_nonsingular (knots P h) R fee b f s,fee,b,f,?_⟩
  have eq:tweak P F f=tune P.h R f:=by
    have j:=e 16 (by decide)
    norm_num [Wts.scaled,Wts.factor] at j
    rw [tweak,tune,j]
  have a:P.c^4*F (atom 0)=R 0:=e 0 (by decide)
  have d:P.c^2*F (atom 1)=R 1:=e 1 (by decide)
  rw [eq,chart,table,a,d,table_agree _ _ (tuned e b (tune P.h R f))]
  exact s
end AP.Signed
end
end
section
namespace AP.M5
open MT MT.PE MT.PE.Mid MT.Pivot Ball
variable {ξ:Pt}
variable {a b d c e f g h i j:Ball} {A B D C E F G H I J:ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem pos2_ok (ha:a.In ξ A) (hb:b.In ξ B) (hd:d.In ξ D)
    (r:pos2 a b d=true):(S2.mk A B D).good:=by
  obtain ⟨p,u⟩:=Bool.and_eq_true_iff.mp r
  have g:=((ha.mul hd).sub (hb.pow 2)).pos u
  refine ⟨ha.pos p,sub_pos.mpr ?_⟩
  exact (div_lt_iff₀ (ha.pos p)).mpr (by linarith)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem pos3_ok (ha:a.In ξ A) (hb:b.In ξ B) (hd:d.In ξ D)
    (hc:c.In ξ C) (he:e.In ξ E) (hf:f.In ξ F)
    (r:pos3 a b d c e f=true):(S3.mk ⟨A,B,D⟩ C E F).good:=
  let q:=Bool.and_eq_true_iff.mp r
  ⟨ha.pos q.1,pos2_ok (hd.sub ((hb.pow 2).div ha))
    (he.sub ((hb.mul hc).div ha)) (hf.sub ((hc.pow 2).div ha)) q.2⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem pos4_ok (ha:a.In ξ A) (hb:b.In ξ B) (hd:d.In ξ D)
    (hc:c.In ξ C) (he:e.In ξ E) (hf:f.In ξ F)
    (hg:g.In ξ G) (hh:h.In ξ H) (hi:i.In ξ I) (hj:j.In ξ J)
    (r:pos4 a b d c e f g h i j=true):(S4.mk ⟨⟨A,B,D⟩,C,E,F⟩ G H I J).good:=
  let q:=Bool.and_eq_true_iff.mp r
  ⟨ha.pos q.1,pos3_ok (hd.sub ((hb.pow 2).div ha))
    (he.sub ((hb.mul hc).div ha)) (hf.sub ((hc.pow 2).div ha))
    (hh.sub ((hb.mul hg).div ha)) (hi.sub ((hc.mul hg).div ha))
    (hj.sub ((hg.pow 2).div ha)) q.2⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem Grid.OK.valid {Z:Grid} {U:Mid.Wts} {x y t:Ball} {u v T:ℝ}
    (hz:Z.OK ξ U) (hx:x.In ξ u) (hy:y.In ξ v)
    (hb:b.In ξ B) (ht:t.In ξ T)
    (r:Z.valid x y b t=true):(Mid.change (U.mat u v) B T).Good:=by
  simp only [Grid.valid,Bool.and_eq_true] at r
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨qx,qz⟩,ql⟩,qb⟩,qp⟩,qm⟩,qt⟩,qh⟩,qw⟩:=r
  have half:=hz.z25.div (In.ofN ξ 2)
  have tip:=hb.div (In.ofN ξ 2)
  exact ⟨hx.nn qx,hz.z3.nn qz,pos2_ok hy hz.z7 hz.z10 ql,hz.z15.nn qb,
    pos4_ok (half.add tip) hz.z22 (hz.z21.add ht) hz.z27 hz.z23 hz.z29 hz.z28 hz.z24
      hz.z30 hz.z31 qp,
    (half.sub tip).nn qm,hz.D.nn qt,pos2_ok hz.L hz.Q hz.B qh,hz.W.nn qw⟩
end AP.M5
end
section
namespace AP.M5
open MT MT.PE MT.PE.Mid MT.Pivot Ball
variable {ξ:Pt}
variable {h r b t f:Ball} {H R B T F:ℝ} {L:ℕ → Ball} {S:Row}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma tune_ok (hh:h.In ξ H) (hl:All23 ξ L S) (hf:f.In ξ F) :
    (tune h L f).In ξ (Signed.tune H S F):=
  ((((In.ofN ξ 2).mul hf).sub (In.one ξ)).mul (hl 16 (by decide))).div
    (((In.one ξ).add ((In.ofN ξ 3).mul hh)).sub ((In.ofN ξ 3).mul (hh.pow 2)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
lemma adjust_ok (hh:h.In ξ H) (hr:r.In ξ R) (hb:b.In ξ B)
    (ht:t.In ξ T) (hl:All23 ξ L S) :
    All23 ξ (adjust h r b t L) (Signed.adjust H R B T S):=by
  intro i hi
  have h2:=In.ofN ξ 2
  have h3:=In.ofN ξ 3
  have h1:=In.one ξ
  have e:=hl i hi
  simp only [adjust,Signed.adjust]
  split
  · exact e.sub ((h2.mul hb).mul (hh.pow 2))
  split
  · exact e.add ((((h2.mul ht).mul hr).mul (h1.sub hh)).mul (h1.sub (h2.mul hh)))
  split
  · exact e.add ((h2.mul hb).mul (hh.pow 2))
  split
  · exact e.sub (ht.mul ((h1.sub (h3.mul hh)).add (h3.mul (hh.pow 2))))
  split
  · exact e.sub ((h2.mul hb).mul ((h1.sub (h3.mul hh)).add (hh.pow 2)))
  split
  · exact e.sub (ht.mul (hh.sub h1))
  exact e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem judge_ok {K:Knots} {P:Marked} {fee:Ball} {a:ℝ}
    (hh:h.In ξ K.h) (hp:P.OK ξ K.P) (hl:All23 ξ L S)
    (he:fee.In ξ a) (hb:b.In ξ B) (hf:f.In ξ F)
    (s:judge h P L fee b f):(Signed.matrix K S a B F).Good:=by
  have ht:=tune_ok hh hl hf
  have r:=(recover_ok (K:=K) hh hp (adjust_ok hh hp.R hb ht hl) he).2
  exact r.valid (hl 0 (by decide)) (hl 1 (by decide)) hb ht s
end AP.M5
end
section
namespace AP.M5
open MT MT.PE MT.PE.Mid MT.Pivot Ball
variable {ξ:Pt}
open MT.PE.Spin Signed
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
structure OptionOK (d:Choice) (ξ:Pt):Prop where
  truth: ∃ a b f:ℝ,d.fee.In ξ a∧d.b.In ξ b∧d.f.In ξ f
namespace Test
variable {N k:ℕ} {A:Par N k} {O:Spin A} {ε:ℝ}
variable {P:Base} {D:P.Data} {x:MT.FlowRoot.Vec 2} {d:ℝ}
variable {B:Spin.Range O ε} {τ:Test} {W:Port} {c L r:Ball} {l v:ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem result (a:Anchor B d x P D)
    (s:W.OK ξ (Signed.bas O ε (B.T.Z d) x))
    (hc:c.In ξ (x 0)) (hl:L.In ξ l) (hr:r.In ξ v)
    (q:Bool) (u:OptionOK τ.L ξ) (w:OptionOK τ.R ξ)
    (passed:τ.accept W c L r q) :
    Spin.purchase P (axisGap N k l) ∧
      Spin.purchase P (fun y=>axisGap N k l y -
        (2*D.w)^6*v*tariff q τ.C D.device N (O.P.center-ε*d) y):=by
  have f:=a.fit
  have hc' : c.In ξ P.c:=by rw [a.center.1];exact hc
  have hh:W.h.In ξ P.h:=by rw [f.hh];exact s.h
  have hp:=s.marks f hc'
  have hm:W.Frame ξ A:=⟨by rw [← a.hp];exact hh,s.e,s.d⟩
  have ht:=M5.nominal_ok hm hc hl
  have hN:k≤ N:=by have:=A.hn; omega
  simp only [Test.accept,Bool.and_eq_true] at passed
  have e:=passed.1
  have g:=passed.2
  constructor
  · obtain ⟨fee,b,f',a1,b1,c1⟩:=u.truth
    apply Signed.purchase a.seven (R:=Signed.nominal (MT.P N k) (T N k) (x 0) l)
      (fee:=fee) (b:=b) (f:=f')
    · intro i hi
      rw [← a.center.1]
      exact Signed.nominal_ok hN _ _ _ hi
    exact judge_ok (K:=knots P a.seven) hh hp ht a1 b1 c1 e
  · obtain ⟨fee,b,f',a1,b1,c1⟩:=w.truth
    exact Signed.purchase a.seven (a.corrected τ.C q l v)
      (judge_ok (K:=knots P a.seven) hh hp
        (L:=fun i=>M5.nominal W.pc W.qc c L i-r*W.charge τ.C q i)
        (fun i hi=>(ht i hi).sub (hr.mul (s.charge f τ.C q i))) a1 b1 c1 g)
end Test
end AP.M5
end
section
section
namespace AP.Chart
open MT.PE Rule
section
variable (a:Env)
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma lit2:real a 2=2:=by change (((2:ℕ):ℝ))=_;norm_num
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma lit3:real a 3=3:=by change (((3:ℕ):ℝ))=_;norm_num
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma lit4:real a 4=4:=by change (((4:ℕ):ℝ))=_;norm_num
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma lit6:real a 6=6:=by change (((6:ℕ):ℝ))=_;norm_num
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma lit8:real a 8=8:=by change (((8:ℕ):ℝ))=_;norm_num
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma lit12:real a 12=12:=by change (((12:ℕ):ℝ))=_;norm_num
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma lit16:real a 16=16:=by change (((16:ℕ):ℝ))=_;norm_num
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma lit24:real a 24=24:=by change (((24:ℕ):ℝ))=_;norm_num
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma lit30:real a 30=30:=by change (((30:ℕ):ℝ))=_;norm_num
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma lit32:real a 32=32:=by change (((32:ℕ):ℝ))=_;norm_num
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma lit36:real a 36=36:=by change (((36:ℕ):ℝ))=_;norm_num
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma lit48:real a 48=48:=by change (((48:ℕ):ℝ))=_;norm_num
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma lit60:real a 60=60:=by change (((60:ℕ):ℝ))=_;norm_num
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma lit96:real a 96=96:=by change (((96:ℕ):ℝ))=_;norm_num
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma lit192:real a 192=192:=by change (((192:ℕ):ℝ))=_;norm_num
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma lit384:real a 384=384:=by change (((384:ℕ):ℝ))=_;norm_num
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma integer (j:ℕ):real a (num j)=(j:ℝ):=rfl
end
variable {N k:ℕ} {A:Par N k} (X:Spot A) (x y:ℝ)
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
def args:=env x y X.W A.e A.d A.h
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma var_c:real (args X x y) c=x:=rfl
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma var_v:real (args X x y) v=y:=rfl
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma var_W:real (args X x y) W=X.W:=rfl
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma var_e:real (args X x y) e=A.e:=rfl
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma var_d:real (args X x y) d=A.d:=rfl
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma var_h:real (args X x y) h=A.h:=rfl
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_h:Code.read (args X x y) h0=A.hCell:=by
  unfold h0 Par.hCell Code.read
  simp only [var_h,var_d,rsub,rone,rzero,rpow]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_wd:Code.read (args X x y) wd=A.biasCell:=by
  unfold wd Par.biasCell Code.read
  simp only [var_e,var_d,rmul,rzero,rpow]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_argC (i:ℕ):Code.read (args X x y) (argC i)=A.argCell i:=by
  simp [argC,Par.argCell]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_pc (i:ℕ):Code.read (args X x y) (pc i)=A.pCell i:=by
  induction i with
  | zero => simp [pc,Par.pCell]
  | succ i ih => simp [pc,Par.pCell,ih]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_q (i:ℕ):real (args X x y) (q i)=A.qNum i:=by
  simp [q,Par.qNum,Par.arg]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_b:Code.read (args X x y) b=Spot.B A:=by
  simp [b,Spot.B]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_beta:real (args X x y) beta=Spot.beta A:=by
  simp [beta,Spot.beta]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_delta:real (args X x y) (δ X.central)=X.δ:=by
  cases j:X.central <;> simp [δ,Spot.δ,j]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_xi:real (args X x y) (ξ X.central)=X.ξ:=by
  cases j:X.central <;> simp [ξ,Spot.ξ,j]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_w:real (args X x y) (w X.central)=X.w:=by
  simp [w,Spot.w]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_z:real (args X x y) (z X.central)=X.z:=by
  simp [z,Spot.z]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_z2:Code.read (args X x y) (z2 X.central)=X.z2:=by
  unfold z2 Spot.z2 Code.read
  simp only [read_z,read_w,var_W,var_e,var_h,rmul,rsub,rone,lit2,rzero,rpow,rdiv]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_E:Code.read (args X x y) (E X.central)=X.e:=by
  simp [E,Spot.e]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_A0:Code.read (args X x y) (A0 X.central)=X.a:=by
  simp [A0,Spot.a]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_G:Code.read (args X x y) (G X.central)=X.g0:=by
  simp [G,Spot.g0]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_U:Code.read (args X x y) (U X.central)=X.u0:=by
  simp [U,Spot.u0]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_qq:Code.read (args X x y) (qq X.central)=X.qq:=by
  simp [qq,Spot.qq]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_tq:Code.read (args X x y) (tq X.central)=X.tq:=by
  simp [tq,Spot.tq]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_tt:Code.read (args X x y) (tt X.central)=X.tt:=by
  simp [tt,Spot.tt]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_DD:Code.read (args X x y) (DD X.central)=X.d0:=by
  simp [DD,Spot.d0]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_D:Code.read (args X x y) (D X.central)=X.D2:=by
  simp [D,Spot.D2]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_F:Code.read (args X x y) (F X.central)=X.F3:=by
  simp [F,Spot.F3]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_I:Code.read (args X x y) (I X.central)=X.I2:=by
  simp [I,Spot.I2]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_L:Code.read (args X x y) (L X.central)=X.L4:=by
  simp [L,Spot.L4]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_K:Code.read (args X x y) (K X.central)=X.K0:=by
  simp [K,Spot.K0]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_C1:Code.read (args X x y) C1=Spot.C1 A:=by
  simp [C1,Spot.C1]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_C0:Code.read (args X x y) (C0 X.central)=X.C0:=by
  simp [C0,Spot.C0]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_B1:Code.read (args X x y) (B1 X.central)=X.B1:=by
  simp [B1,Spot.B1]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_B0:Code.read (args X x y) (B0 X.central)=X.B0:=by
  simp [B0,Spot.B0]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_residue:real (args X x y) (residue X.central) =
    X.coeff.residue A.e A.d X.w x y:=by
  simp [residue,MT.PE.Regular.residue,Spot.coeff]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_V:real (args X x y) (V X.central)=X.coeff.V A.e A.d X.w x y:=by
  simp [V,MT.PE.Regular.V,Spot.coeff]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_Y:real (args X x y) (Y X.central)=X.coeff.Y A.e A.d X.w x y:=by
  simp [Y,MT.PE.Regular.Y]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_m:real (args X x y) (m X.central)=X.coeff.m A.e x y:=by
  simp [m,MT.PE.Regular.m,Spot.coeff]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_first:real (args X x y) (first X.central) =
    X.coeff.first A.e A.d X.w x y:=by
  simp [first,MT.PE.Regular.first,Spot.coeff]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_second:real (args X x y) (second X.central) =
    X.coeff.second A.e A.d X.w x y/X.coeff.P:=by
  simp [second,MT.PE.Regular.second,Spot.coeff]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
@[simp] lemma read_gradient:real (args X x y) (gradient X.central)=X.K x y:=by
  simp [gradient,Spot.K,Turn.gradient,Spot.coeff,Spot.shift]
end AP.Chart
end
end
section
namespace AP
open Finset MT.FlowRoot
abbrev Coords (n:ℕ):=MT.FlowRoot.Vec n
variable {n:ℕ}
lemma rollN_eq (f:Fin n → ℕ):rollN f = ∑ j,f j:=by
  induction n with
  | zero => simp [rollN]
  | succ n ih => rw [rollN,Fin.sum_univ_succ,ih]
lemma roll_ok {p:Pt} (f:Fin n → Jt) (v:Coords n)
    (h: ∀ i,(f i).In p.bas (v i)):(roll f).In p.bas (∑ j,v j):=by
  induction n with
  | zero => simp only [roll,Fintype.sum_empty];exact Jt.zero_holds
  | succ n ih =>
    rw [roll,Fin.sum_univ_succ]
    exact (h 0).add (ih (fun i=>f i.succ) (fun i=>v i.succ) (fun i=>h i.succ))
namespace Square
variable (T:Square n)
def r:Coords n:=fun i=>(T.radius i:ℝ)/Scl
def A:Coords n →L[ℝ] Coords n:=
  ContinuousLinearMap.pi (fun i => ∑ j:Fin n,
    ((T.mat i j:ℝ)/Scl) • (ContinuousLinearMap.proj j:Coords n →L[ℝ] ℝ))
lemma entry (v:Coords n) (i:Fin n) :
    T.A v i = ∑ j,((T.mat i j:ℝ)/Scl)*v j:=by
  simp [A,_root_.sum_apply]
variable {p:Pt} {b:Fin n → Jt} {d:Fin n → Fin n → Jt}
lemma product_ok {x:Coords n} (h: ∀ i,(b i).In p.bas (x i)) (i:Fin n) :
    (T.product b i).In p.bas (T.A x i):=by
  rw [entry]
  apply roll_ok
  exact fun j=>(Jt.fixed_ok p (T.mat i j) (mul_div_cancel₀ _ Jt.scale_rpos.ne')).mul (h j)
lemma err_ok {x:Coords n} (j:Fin n) (h: ∀ i,(d i j).In p.bas (x i)) (i:Fin n) :
    (T.err d i j).In p.bas (unit j i-T.A x i):=by
  apply Jt.In.sub _ (T.product_ok h i)
  by_cases e:i=j
  · simpa [unit,e] using Jt.num_ok p 1
  · simpa [unit,e,Ne.symm e] using Jt.num_ok p 0
lemma jet_le {x:Jt} {v:ℝ} (h:x.In p.bas v) (g:x.Good) :
    |v| ≤ (x.magnitude:ℝ)/Scl:=by
  have u:=h.le g
  rw [abs_mul,abs_of_pos Jt.scale_rpos,mul_comm] at u
  exact (le_div_iff₀ Jt.scale_rpos).mpr u
lemma strict (i:Fin n) (h:T.yes b d) :
    ((T.product b i).magnitude:ℝ)/Scl +
      (∑ j,((T.err d i j).magnitude:ℝ)/Scl*T.r j)<T.r i:=by
  simp only [yes,decide_eq_true_eq] at h
  have hi:=(h i).2.2
  rw [rollN_eq] at hi
  have hv:((T.product b i).magnitude:ℝ)*Scl +
      (∑ j,((T.err d i j).magnitude:ℝ)*(T.radius j:ℝ))<(Scl:ℝ)*T.radius i:=by
    exact_mod_cast hi
  unfold r
  have p:=Jt.scale_rpos
  apply lt_of_mul_lt_mul_left _ (show 0≤(Scl:ℝ)^2 by positivity)
  rw [mul_add,Finset.mul_sum]
  simp_rw [show ∀ s t:ℝ,(Scl:ℝ)^2*(s/Scl*(t/Scl))=s*t by
     intro s t;field_simp]
  field_simp
  linarith only [hv]
def certify {f:Coords n → Coords n} {c:Coords n}
    (h:T.yes b d) (hb: ∀ i,(b i).In p.bas (f c i))
    (hd: ∀ x,Closed c T.r x → DifferentiableAt ℝ f x ∧
      ∀ i j,(d i j).In p.bas (fderiv ℝ f x (unit j) i)) :
    Proof f c T.r:=by
  have test:=h
  simp only [yes,decide_eq_true_eq] at test
  apply Proof.rows T.A (fderiv ℝ f) (fun i j=>(T.err d i j).magnitude/(Scl:ℝ))
  · intro i
    have a:=T.strict i h
    exact lt_of_le_of_lt (by unfold r; positivity) a
  · intro i
    exact lt_of_le_of_lt (add_le_add (jet_le (T.product_ok hb i) (test i).1) le_rfl)
      (T.strict i h)
  · exact fun x hx=>(hd x hx).1.hasFDerivAt
  · exact fun x hx i j=>jet_le (T.err_ok j (fun k=>(hd x hx).2 k j) i) ((test i).2.1 j)
end Square
end AP
end
section
namespace AP
open MT.FlowRoot Rule
variable {n:ℕ}
namespace Square
variable (T:Square n) (F:Fin n → Rule) (b:Jets) (y:Fin n → Jt)
def fn (a:Env) (x:Coords n):Coords n:=
  fun i=>real (fill a x) (F i)
variable {a:Env} {p:Pt} {b y} {c:Coords n}
lemma fill_ok (g:Represents b p a) (h: ∀ i,(y i).In p.bas (c i)) :
    Represents (fill b y) p (fill a c):=by
  intro i
  unfold fill
  split
  · apply h
  · exact g i
lemma wide_ok (g:Represents b p a) (h: ∀ i,(y i).In p.bas (c i)) {x:Coords n}
    (hx:Closed c T.r x):Represents (T.wide b y) p (fill a x):=by
  apply fill_ok g
  intro i
  apply (h i).enlarge
  rw [abs_mul,abs_of_pos Jt.scale_rpos,mul_comm]
  exact (le_div_iff₀ Jt.scale_rpos).mp (hx i)
lemma differentiates (x:Coords n) (i:ℕ) :
    ContDiffAt ℝ 1 (fun t=>fill a t i) x:=by
  by_cases h:i<n
  · simp only [fill,dif_pos h]
    exact (ContinuousLinearMap.proj ⟨i,h⟩:Coords n →L[ℝ] ℝ).contDiff.contDiffAt
  · simp only [fill,dif_neg h]
    exact contDiffAt_const
def delta (i j:ℕ):ℝ:=if i=j then 1 else 0
lemma observes (x:Coords n) (j:Fin n) (hn:n≤3) (i:ℕ) :
    fderiv ℝ (fun t=>fill a t i) x (unit j) =
      seed i (delta 0 j.val) (delta 1 j.val) (delta 2 j.val):=by
  have r:seed i (delta 0 j.val) (delta 1 j.val) (delta 2 j.val)=delta i j.val:=by
    unfold seed delta
    split_ifs <;> first | rfl | omega
  rw [r]
  by_cases h:i<n
  · let L:Coords n →L[ℝ] ℝ:=ContinuousLinearMap.proj ⟨i,h⟩
    simp only [fill,dif_pos h]
    change fderiv ℝ L x (unit j)=_
    rw [L.hasFDerivAt.fderiv]
    change unit j ⟨i,h⟩=_
    simp [unit,delta,Fin.ext_iff]
  · have z:i≠j.val:=by omega
    simp [fill,h,delta,z]
lemma pick (r:Rule) (a:Env) {j:ℕ} (hj:j<3) :
    vector r a (delta 0 j) (delta 1 j) (delta 2 j)=real a (diff j r):=by
  interval_cases j <;> norm_num [vector,delta]
lemma entries {x:Coords n} {l:Jets} (hn:n≤3)
    (g:Represents l p (fill a x)) (h: ∀ i,(run l (F i)).size<half) :
    DifferentiableAt ℝ (fn F a) x ∧
    ∀ i j:Fin n,(quick l (diff j.val (F i))).In p.bas (fderiv ℝ (fn F a) x (unit j) i):=by
  have hd:DifferentiableAt ℝ (fn F a) x:=by
    apply differentiableAt_pi.mpr
    intro i
    exact (smooth (F i) (regular g (F i) (h i)) (differentiates x)).differentiableAt
      (by norm_num)
  refine ⟨hd,?_⟩
  intro i j
  have u:=hasFDerivAt_pi'.mp hd.hasFDerivAt i
  have e:fderiv ℝ (fn F a) x (unit j) i =
      fderiv ℝ (fun t=>real (fill a t) (F i)) x (unit j):=by
    exact (congrArg (fun L:Coords n →L[ℝ] ℝ=>L (unit j)) u.fderiv).symm
  rw [e,slope (F i) (regular g (F i) (h i)) (differentiates x)
      (observes x j hn),pick _ _ (j.isLt.trans_le hn)]
  exact fast g _
def checked (hn:n≤3) (g:Represents b p a)
    (h: ∀ i,(y i).In p.bas (c i)) (v:T.verify F b y) :
    Proof (fn F a) c T.r:=by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at v
  apply T.certify (p:=p) v.2
  · exact fun i=>certified (fill_ok g h) (F i)
  · exact fun _ hx=>entries F hn (T.wide_ok g h hx) v.1
end Square
end AP
end
section
namespace AP.Chart
open MT.PE MT.FlowRoot Rule
variable {N k n:ℕ} {A:Par N k}
def known (A:Par N k) (w:ℝ):=data A.e A.d A.h w
variable {ej dj hj wj:Jt} {p:Pt}
structure Given (A:Par N k) (p:Pt) (ej dj hj:Jt):Prop where
  e:ej.In p.bas A.e
  d:dj.In p.bas A.d
  h:hj.In p.bas A.h
lemma Given.rep {w:ℝ} (g:Given A p ej dj hj) (h:wj.In p.bas w) :
    Represents (data ej dj hj wj) p (known A w):=by
  intro i
  match i with
  | 0 | 1 => exact Jt.zero_holds
  | 2 => exact h
  | 3 => exact g.e
  | 4 => exact g.d
  | _+5 => exact g.h
lemma central_fill (A:Par N k) (x:Coords 3) :
    fill (known A 0) x=args (Spot.mk (A:=A) true (x 2)) (x 0) (x 1):=by
  ext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | _+5 => rfl
lemma branch_fill (A:Par N k) (w:ℝ) (x:Coords 2) :
    fill (known A w) x=args (Spot.mk (A:=A) false w) (x 0) (x 1):=by
  ext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | _+5 => rfl
lemma central_eq (A:Par N k) :
    Square.fn (n:=3) (laws true) (known A 0)=Spot.centralEq A:=by
  ext x i
  unfold Square.fn
  rw [central_fill]
  let X:=Spot.mk (A:=A) true (x 2)
  fin_cases i
  · exact read_first X _ _
  · exact read_second X _ _
  · exact read_gradient X _ _
lemma branch_eq (O:Spin A) (ε z:ℝ) :
    Square.fn (n:=2) (laws false) (known A (O.w ε z))=fun x=>O.sys ε (z,x):=by
  ext x i
  unfold Square.fn
  rw [branch_fill]
  fin_cases i
  · exact read_first (O.site ε z) _ _
  · exact read_second (O.site ε z) _ _
def primary (T:Square 3) {y:Fin 3 → Jt} {c:Coords 3}
    (g:Given A p ej dj hj) (hc: ∀ i,(y i).In p.bas (c i))
    (test:T.verify (laws true) (data ej dj hj 0) y) :
    Proof (Spot.centralEq A) c T.r:=by
  rw [← central_eq]
  exact T.checked _ (by decide) (g.rep Jt.zero_holds) hc test
def secondary (T:Square 2) {y:Fin 2 → Jt} {c:Coords 2}
    (O:Spin A) (ε z:ℝ) (g:Given A p ej dj hj) (hw:wj.In p.bas (O.w ε z))
    (hc: ∀ i,(y i).In p.bas (c i))
    (test:T.verify (laws false) (data ej dj hj wj) y) :
    Proof (fun x=>O.sys ε (z,x)) c T.r:=by
  rw [← branch_eq]
  exact T.checked _ (by decide) (g.rep hw) hc test
end AP.Chart
end
section
namespace AP.Rule
section
variable (a:Env) (x y:Rule)
lemma real_plus:real a (plus x y)=real a x+real a y:=by
  unfold plus
  split <;> first | rfl | simp [real]
lemma real_minus:real a (minus x y)=real a x-real a y:=by
  unfold minus
  split
  · split
    next h=>simp [real,Nat.cast_sub h]
    next=>rfl
  · simp [real]
  · rfl
lemma real_times:real a (times x y)=real a x*real a y:=by
  unfold times
  split <;> first | rfl | simp [real]
theorem real_compact:real a (compact x)=real a x:=by
  induction x with
  | arg _ | num _ => rfl
  | add _ _ h g => rw [compact,real_plus,h,g];rfl
  | sub _ _ h g => rw [compact,real_minus,h,g];rfl
  | mul _ _ h g => rw [compact,real_times,h,g];rfl
  | inv x h => change (real a x.compact)⁻¹=(real a x)⁻¹; rw [h]
end
end AP.Rule
end
section
-- PackedSeed
section

end
-- PackedTrial
section
namespace AP
open MT.FlowRoot Rule
variable {n:ℕ} {p:Pt}
lemma Rule.admissible {b:Jets} (g: ∀ i,(b i).GoodAt p.bas) (f:Rule) :
    (run b f).GoodAt p.bas:=by
  choose a h using g
  exact ⟨_,certified (a:=a) (l:=b) h f⟩
lemma roll_good {x:Fin n → Jt} (h: ∀ i,(x i).GoodAt p.bas) :
    (roll x).GoodAt p.bas:=by
  choose v hv using h
  exact ⟨_,roll_ok x v hv⟩
namespace Square
variable (T:Square n) (F:Fin n → Rule) (g:Jets) (seed:Fin n → ℤ)
theorem admissible (h: ∀ i,(g i).GoodAt p.bas) (d:ℕ) :
    ∀ i,(T.prediction F g seed d i).GoodAt p.bas:=by
  induction d with
  | zero => exact fun i => Jt.GoodAt.fixed p _
  | succ d ih =>
    intro i
    have b: ∀ i,(fill g (T.prediction F g seed d) i).GoodAt p.bas:=by
      intro k
      unfold fill
      split
      · apply ih
      · exact h k
    rw [prediction]
    exact ((ih i).sub (roll_good fun j=>(Jt.GoodAt.fixed p _).mul
      (Rule.admissible b (F j)))).cut
end Square
namespace Jt
lemma unpacked {x:Jt} {f:Poly} (hw:Rep x.word f) (hf:norm f<half) (hc:pureV f) :
    ∀ i<length,x.unpack i=f i:=by
  intro i hi
  rw [unpack,normal hw hf hc,digit_pack (biased_fit hf) hi,biased]
  have h:0≤ f i+(shiftV i:ℤ):=by
    by_cases h:live i=true
    · simp only [shiftV,trim,h,↓reduceIte]
      have:=mag_le hf hi
      omega
    · simp [mag_zero hc hi (by simpa using h)]
  rw [Int.toNat_of_nonneg h]
  ring
def center (x:Jt) (p:Pt):=p.bas.eval x.unpack/Scl
def along (x:Jt) (p:Pt) (z:ℝ):=
  (∑ i∈Finset.range length,
    (x.unpack i:ℝ)*(p.x^ex i*p.y^ey i*z^ez i))/(Scl:ℝ)
lemma along_cont (x:Jt) (p:Pt):Continuous (x.along p):=by
  unfold along
  fun_prop
lemma center_at (x:Jt) (p:Pt):x.center p=x.along p p.z:=rfl
lemma GoodAt.center {x:Jt} (h:x.GoodAt p.bas) (u:Pt) :
    x.In u.bas (x.center u):=by
  intro g
  obtain ⟨_,v⟩:=h
  obtain ⟨f,hf,s,d,_⟩:=v g
  refine ⟨f,hf,s,d,?_⟩
  have he:u.bas.eval x.unpack=u.bas.eval f:=
    Finset.sum_congr rfl fun i hi=>by rw [unpacked d (s.trans_lt g) hf i (Finset.mem_range.mp hi)]
  rw [Jt.center,he,mul_div_cancel₀ _ scale_rpos.ne',sub_self,abs_zero]
  exact Nat.cast_nonneg _
end Jt
end AP
end
-- PackedHub
section
namespace AP
open MT.FlowRoot MT.PE Rule
variable {N k:ℕ} {A:Par N k} {p:Pt}
namespace Jt
lemma lit (p:Pt) (i:ℕ):(Jt.num i).In p.bas (i:ℝ):=by
  simpa using num_ok p (i:ℤ)
lemma In.sq {x:Jt} {t:ℝ} (h:x.In p.bas t):x.sq.In p.bas (t^2):=by
  rw [pow_two]
  exact h.mul h
lemma In.sqrt {x:Jt} {t:ℝ} (h:x.In p.bas t) (ht:0≤ t) :
    x.sqrt.In p.bas (Real.sqrt t):=h.root ht _
lemma small_one (p:Pt):(num 1).In p.bas 1:=by simpa using lit p 1
lemma small_two (p:Pt):(num 2).In p.bas 2:=by simpa using lit p 2
lemma small_three (p:Pt):(num 3).In p.bas 3:=by simpa using lit p 3
lemma small_four (p:Pt):(num 4).In p.bas 4:=by simpa using lit p 4
lemma small_eight (p:Pt):(num 8).In p.bas 8:=by simpa using lit p 8
lemma small_nine (p:Pt):(num 9).In p.bas 9:=by simpa using lit p 9
end Jt
namespace Plane
variable (P:Plane)
def given (A:Par N k) (p:Pt):=
  P.e.In p.bas A.e∧P.d.In p.bas A.d
variable {P}
lemma given.all (g:P.given A p):Chart.Given A p P.e P.d P.h:=by
  refine ⟨g.1,g.2,?_⟩
  rw [A.Scl]
  exact g.1.sq.mul ((Jt.small_one p).sub g.2.sq)
def shape (A:Par N k) (W:ℝ):=
  4*(1-A.d^2)+A.e^2*(A.d*W)^2
def width (A:Par N k) (W:ℝ):=
  A.e*Real.sqrt (shape A W)
lemma shape_pos (A:Par N k) (W:ℝ):0<shape A W:=by
  have p:0<1-A.d^2:=pos_of_mul_pos_right (by rw [← A.Scl];exact A.hh) (sq_nonneg _)
  unfold shape
  positivity
lemma width_pos (A:Par N k) (W:ℝ):0<width A W:=
  mul_pos A.he (Real.sqrt_pos.mpr (shape_pos A W))
lemma width_sq (A:Par N k) (W:ℝ):width A W ^ 2=A.e^2*shape A W:=by
  rw [width,mul_pow,Real.sq_sqrt (shape_pos A W).le]
lemma width_law (A:Par N k) (W:ℝ) :
    width A W ^ 2=4*A.h+(A.e^2*(A.d*W))^2:=by
  rw [width_sq,shape,A.Scl]
  ring
variable {W:Jt} {w:ℝ}
lemma given.localV (g:P.given A p) (hw:W.In p.bas w) :
    (P.localV W).In p.bas (shape A w):=
  ((Jt.small_four p).mul ((Jt.small_one p).sub g.2.sq)).add (g.1.sq.mul (g.2.mul hw).sq)
lemma given.alpha (g:P.given A p) (hw:W.In p.bas w) :
    (P.alpha W).In p.bas (A.e^2*(A.d*w)*width A w):=by
  rw [width,← mul_assoc]
  exact (((g.1.sq.mul (g.2.mul hw)).mul g.1)).mul ((g.localV hw).sqrt (shape_pos _ _).le)
lemma given.beta (g:P.given A p) (hw:W.In p.bas w) :
    (P.beta W).In p.bas (A.h*(width A w)^2):=by
  rw [width_sq,← mul_assoc]
  exact (g.all.h.mul g.1.sq).mul (g.localV hw)
def hub (T:Square 3) {y:Fin 3 → Jt} {c:Coords 3}
    (hN:50≤ N) (g:P.given A p) (hc: ∀ i,(y i).In p.bas (c i))
    (test:T.verify (Chart.laws true) (P.data 0) y)
    (ok:P.tests (fun i=>(y i).enlarge (T.radius i))):Spin.Hub A:=by
  refine ⟨c,T.r,Chart.primary T g.all hc test,hN,width A,?_⟩
  intro x hx
  let u:=fun i=>(y i).enlarge (T.radius i)
  have h: ∀ i,(u i).In p.bas (x i):=by
    intro i
    apply (hc i).enlarge
    rw [abs_mul,abs_of_pos Jt.scale_rpos,mul_comm]
    exact (le_div_iff₀ Jt.scale_rpos).mp (hx i).le
  simp only [tests,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨hv,hc'⟩,hl⟩,he⟩,hm⟩,hs⟩:=ok
  have b:=(((Jt.small_eight p).mul (h 2)).sub (Jt.small_nine p)).positive hv
  have m:=((Jt.small_one p).sub ((Jt.small_four p).mul
    (g.1.sq.mul (g.localV (h 2))))).positive hm
  have s:=((Jt.small_one p).sub ((Jt.small_three p).mul
    ((g.alpha (h 2)).add ((Jt.small_two p).mul (g.beta (h 2)))))).positive hs
  have a0:=g.all.rep (wj:=0) (w:=0) Jt.zero_holds
  have en:=(certified (Square.fill_ok a0 h) (Chart.E true).p).positive he
  rw [Chart.central_fill] at en
  let X:=Spot.mk (A:=A) true (x 2)
  have eq:real (Chart.args X (x 0) (x 1)) (Chart.E true).p=X.e.p:=
    congrArg Cell.p (Chart.read_E X (x 0) (x 1))
  refine ⟨by linarith only [b],width_pos _ _,width_law _ _,by linarith only [s],?_,
    (h 0).positive hc',(h 1).positive hl,eq ▸ en⟩
  rw [width_sq]
  linarith only [m]
end Plane
end AP
end
-- PackedRoutine
section
namespace AP
open MT.PE MT.FlowRoot Rule
namespace Plan
variable {N k:ℕ} {A:Par N k} {P:Plane} {p:Pt}
variable (J:Plan 3)
def full (P:Plane):=fun i=>((J.center P) i).enlarge (J.T.radius i)
def pass (P:Plane):=
    J.T.verify (Chart.laws true) (P.data 0) (J.center P) && P.tests (J.full P)
def seat (P:Plane) (p:Pt):Coords 3:=
  fun i=>(J.center P i).center p
lemma seats (g:P.given A p) :
    ∀ i,(J.center P i).In p.bas (J.seat P p i):=by
  have h:=g.all.rep (wj:=0) (w:=0) Jt.zero_holds
  have e: ∀ i,((P.data 0) i).GoodAt p.bas:=fun i=>⟨_,h i⟩
  intro i
  exact (J.T.admissible (Chart.laws true) (P.data 0) J.seed e J.steps i).center p
def fixed (g:P.given A p) (hn:50≤ N) (ok:J.pass P):Spin.Hub A:=by
  rw [pass,Bool.and_eq_true] at ok
  exact Plane.hub J.T hn g (J.seats g) ok.1 ok.2
theorem existence (g:P.given A p) (hn:50≤ N) (ok:J.pass P) :
    ∃ O:Spin A,Inside (J.seat P p) J.T.r ![O.c,O.v,O.W] ∧
      O.M=Plane.width A O.W:=
  (J.fixed g hn ok).spin
end Plan
end AP
end
-- PackedSource
section
namespace AP
open MT.FlowRoot MT.PE
variable {N k:ℕ} {A:Par N k} {p:Pt}
namespace Jt
lemma line_ok (i:ℕ) (m r:ℤ) (hi:live i) {a:ℝ}
    (h:(Scl:ℝ)*a=(m:ℝ)+r*p.bas.w i) :
    (line m r i).In p.bas a:=by
  have h₀:=scale_rpos.ne'
  have e:a=m/(Scl:ℝ)+(r*p.bas.w i)/Scl:=by
    rw [← add_div,← h,mul_div_cancel_left₀ _ h₀]
  rw [e]
  exact (fixed_ok p m (mul_div_cancel₀ _ h₀)).add (seed_ok p.bas i r hi (mul_div_cancel₀ _ h₀))
lemma axis_x (p:Pt):p.bas.w 30=p.x:=by
  change p.x^ex 30*p.y^ey 30*p.z^ez 30=_
  rw [show ex 30=1 by decide,show ey 30=0 by decide,show ez 30=0 by decide]
  simp
lemma axis_y (p:Pt):p.bas.w 33=p.y:=by
  change p.x^ex 33*p.y^ey 33*p.z^ez 33=_
  rw [show ex 33=0 by decide,show ey 33=1 by decide,show ez 33=0 by decide]
  simp
lemma axis_z (p:Pt):p.bas.w 37=p.z:=by
  change p.x^ex 37*p.y^ey 37*p.z^ez 37=_
  rw [show ex 37=0 by decide,show ey 37=0 by decide,show ez 37=1 by decide]
  simp
lemma rat_ok (p:Pt) (n d:ℕ) (hd:0<d):(rat n d).In p.bas (n/(d:ℝ)):=by
  have h:(0:ℝ)<d:=by exact_mod_cast hd
  let b:ℕ:=Scl*n/d
  let r:ℕ:=Scl*n%d
  have u:=(fixed_ok p (b:ℤ) (mul_div_cancel₀ _ scale_rpos.ne'))
  apply u.enlarge
  have e:(Scl:ℝ)*(n/(d:ℝ)-(↑(b:ℤ):ℝ)/Scl)=(r:ℝ)/d:=by
    rw [mul_sub,mul_div_cancel₀ _ scale_rpos.ne',Int.cast_natCast,← mul_div_assoc]
    apply (eq_div_iff h.ne').mpr
    rw [sub_mul,div_mul_cancel₀ _ h.ne']
    have w:(r:ℝ)+d*b=Scl*(n:ℝ):=by exact_mod_cast Nat.mod_add_div (Scl*n) d
    linarith only [w]
  rw [e,abs_of_nonneg (by positivity)]
  change _≤(↑(if r=0 then 0 else 1:ℕ):ℝ)
  split
  next hr=>simp [hr]
  next=>simpa using (div_le_one h).mpr (show (r:ℝ)≤ d by exact_mod_cast (Nat.mod_lt (Scl*n) hd).le)
lemma In.byNat {x:Jt} {t:ℝ} (h:x.In p.bas t) (d:ℕ) :
    (x.byNat d).In p.bas (t/d):=by
  rw [div_eq_mul_inv]
  exact h.mul (lit p d).inverse
end Jt
namespace Rect
variable (B:Rect)
def Inside (q r:ℤ) (x:ℝ):=0<r ∧ |(Scl:ℝ)*x-q| ≤ r
def At (x y:ℝ):=Inside B.m B.r x∧Inside B.n B.s y
def maps (A:Par N k) (x y:ℝ):=
  if B.tail then A.boundary x y else A.e=x∧A.d=y
lemma normalized {m r:ℤ} {x:ℝ} (h:Inside m r x) :
    ∃ t:ℝ,|t| ≤ 1∧(Scl:ℝ)*x=m+r*t:=by
  have z:(0:ℝ)<r:=by exact_mod_cast h.1
  refine ⟨(Scl*x-m)/r,?_,?_⟩
  · rw [abs_div,abs_of_pos z]
    exact (div_le_one z).mpr h.2
  · rw [mul_div_cancel₀ _ z.ne']
    ring
lemma fit {x y:ℝ} (b:B.At x y) (m:B.maps A x y) {z:ℝ} (hz: |z| ≤ 1) :
    ∃ p:Pt,p.z=z∧B.plane.given A p:=by
  obtain ⟨u,hu,eu⟩:=normalized b.1
  obtain ⟨v,hv,ev⟩:=normalized b.2
  let p:Pt:=⟨u,v,z,hu,hv,hz⟩
  have ux:B.U.In p.bas x:=
    Jt.line_ok 30 _ _ (by decide) (by rw [Jt.axis_x];exact eu)
  have vy:B.V.In p.bas y:=
    Jt.line_ok 33 _ _ (by decide) (by rw [Jt.axis_y];exact ev)
  refine ⟨p,rfl,?_⟩
  unfold maps at m
  unfold plane
  split
  next h =>
    rw [if_pos h] at m
    obtain ⟨hm,he,hd⟩:=m
    dsimp only
    have ht:(B.V.byNat 50).In p.bas (y/50):=by simpa using vy.byNat 50
    have a:(Jt.rat 223 500).In p.bas (223/500):=by
      simpa using Jt.rat_ok p 223 500 (by decide)
    have e:=((a.sub (((Jt.lit p 22).mul ht).byNat 5)).sub (ux.byNat 10))
    norm_num only [Nat.cast_ofNat] at e
    have w:=(e.sq.add ht).sqrt (by have:=A.hh;rw [hm] at this; positivity)
    rw [← he] at w
    unfold Plane.given
    dsimp only
    refine ⟨?_,?_⟩
    · exact w
    · rw [hd,div_eq_mul_inv]
      exact e.mul w.inverse
  next h =>
    rw [if_neg h] at m
    exact ⟨m.1.symm ▸ ux,m.2.symm ▸ vy⟩
theorem center (J:Plan 3) (hn:50≤ N) (s:J.pass B.plane)
    {x y:ℝ} (b:B.At x y) (m:B.maps A x y) :
    Nonempty (Spin A):=by
  obtain ⟨p,_,g⟩:=B.fit b m (z:=0) (by simp)
  obtain ⟨O,_⟩:=J.existence g hn s
  exact ⟨O⟩
end Rect
end AP
end
-- PackedQuick
section
namespace AP
open MT.PE MT.FlowRoot Rule
variable {n:ℕ}
namespace Square
variable (T:Square n) (F:Fin n → Rule) (b:Jets) (y:Fin n → Jt)
variable {a:Env} {p:Pt} {b y} {c:Coords n}
lemma entries_small {x:Coords n} {l:Jets} (hn:n≤3)
    (g:Represents l p (fill a x)) (h: ∀ i,(run l (F i)).size<half) :
    DifferentiableAt ℝ (fn F a) x ∧
    ∀ i j:Fin n,(run l (diff j.val (F i)).compact).In p.bas (fderiv ℝ (fn F a) x (unit j) i):=by
  have hd:DifferentiableAt ℝ (fn F a) x:=by
    apply differentiableAt_pi.mpr
    intro i
    exact (smooth (F i) (regular g (F i) (h i)) (differentiates x)).differentiableAt
      (by norm_num)
  refine ⟨hd,?_⟩
  intro i j
  have u:=hasFDerivAt_pi'.mp hd.hasFDerivAt i
  have e:fderiv ℝ (fn F a) x (unit j) i =
      fderiv ℝ (fun t=>real (fill a t) (F i)) x (unit j):=by
    exact (congrArg (fun L:Coords n →L[ℝ] ℝ=>L (unit j)) u.fderiv).symm
  rw [e,slope (F i) (regular g (F i) (h i)) (differentiates x)
      (observes x j hn),pick _ _ (j.isLt.trans_le hn)]
  rw [← real_compact _ (diff j.val (F i))]
  exact certified g _
def strong (hn:n≤3) (g:Represents b p a)
    (h: ∀ i,(y i).In p.bas (c i)) (v:T.short F b y) :
    Proof (fn F a) c T.r:=by
  simp only [short,Bool.and_eq_true,decide_eq_true_eq] at v
  apply T.certify (p:=p) v.2
  · exact fun i=>certified (fill_ok g h) (F i)
  · exact fun _ hx=>entries_small F hn (T.wide_ok g h hx) v.1
end Square
namespace Chart
variable {N k:ℕ} {A:Par N k} {ej dj hj wj:Jt} {p:Pt}
lemma compressed (t:Bool) (a:Env) :
    Square.fn (n:=n) (reduced t) a=Square.fn (laws t) a:=by
  funext x i
  exact real_compact _ _
def primary_fast (T:Square 3) {y:Fin 3 → Jt} {c:Coords 3}
    (g:Given A p ej dj hj) (hc: ∀ i,(y i).In p.bas (c i))
    (test:T.short (reduced true) (data ej dj hj 0) y) :
    Proof (Spot.centralEq A) c T.r:=by
  rw [← central_eq,← compressed]
  exact T.strong _ (by decide) (g.rep Jt.zero_holds) hc test
def secondary_fast (T:Square 2) {y:Fin 2 → Jt} {c:Coords 2}
    (O:Spin A) (ε z:ℝ) (g:Given A p ej dj hj) (hw:wj.In p.bas (O.w ε z))
    (hc: ∀ i,(y i).In p.bas (c i))
    (test:T.short (reduced false) (data ej dj hj wj) y) :
    Proof (fun x=>O.sys ε (z,x)) c T.r:=by
  rw [← branch_eq,← compressed]
  exact T.strong _ (by decide) (g.rep hw) hc test
end Chart
end AP
end
-- PackedFast
section
section
namespace AP
namespace CoreMap
open Rule
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma rt03 (l:Jets):raw true l 0 3=Rule.run l (Chart.reduced true (0:Fin 3)):=
  congrArg (Rule.run l) (show tree true 0 3=(Chart.reduced true (0:Fin 3)) from rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma rf03 (l:Jets):raw false l 0 3=Rule.run l (Chart.reduced false (0:Fin 3)):=
  congrArg (Rule.run l) (show tree false 0 3=(Chart.reduced false (0:Fin 3)) from rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma rt13 (l:Jets):raw true l 1 3=Rule.run l (Chart.reduced true (1:Fin 3)):=
  congrArg (Rule.run l) (show tree true 1 3=(Chart.reduced true (1:Fin 3)) from rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma rf13 (l:Jets):raw false l 1 3=Rule.run l (Chart.reduced false (1:Fin 3)):=
  congrArg (Rule.run l) (show tree false 1 3=(Chart.reduced false (1:Fin 3)) from rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma rt23 (l:Jets):raw true l 2 3=Rule.run l (Chart.reduced true (2:Fin 3)):=
  congrArg (Rule.run l) (show tree true 2 3=(Chart.reduced true (2:Fin 3)) from rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma rf23 (l:Jets):raw false l 2 3=Rule.run l (Chart.reduced false (2:Fin 3)):=
  congrArg (Rule.run l) (show tree false 2 3=(Chart.reduced false (2:Fin 3)) from rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma rt00 (l:Jets):raw true l 0 0=Rule.run l (Rule.diff 0 (Chart.reduced true (0:Fin 3))).compact:=
  congrArg (Rule.run l) (show tree true 0 0=(Rule.diff 0 (Chart.reduced true (0:Fin 3))).compact from rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma rf00 (l:Jets):raw false l 0 0=Rule.run l (Rule.diff 0 (Chart.reduced false (0:Fin 3))).compact:=
  congrArg (Rule.run l) (show tree false 0 0=(Rule.diff 0 (Chart.reduced false (0:Fin 3))).compact from rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma rt10 (l:Jets):raw true l 1 0=Rule.run l (Rule.diff 0 (Chart.reduced true (1:Fin 3))).compact:=
  congrArg (Rule.run l) (show tree true 1 0=(Rule.diff 0 (Chart.reduced true (1:Fin 3))).compact from rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma rf10 (l:Jets):raw false l 1 0=Rule.run l (Rule.diff 0 (Chart.reduced false (1:Fin 3))).compact:=
  congrArg (Rule.run l) (show tree false 1 0=(Rule.diff 0 (Chart.reduced false (1:Fin 3))).compact from rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma rt20 (l:Jets):raw true l 2 0=Rule.run l (Rule.diff 0 (Chart.reduced true (2:Fin 3))).compact:=
  congrArg (Rule.run l) (show tree true 2 0=(Rule.diff 0 (Chart.reduced true (2:Fin 3))).compact from rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma rf20 (l:Jets):raw false l 2 0=Rule.run l (Rule.diff 0 (Chart.reduced false (2:Fin 3))).compact:=
  congrArg (Rule.run l) (show tree false 2 0=(Rule.diff 0 (Chart.reduced false (2:Fin 3))).compact from rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma rt01 (l:Jets):raw true l 0 1=Rule.run l (Rule.diff 1 (Chart.reduced true (0:Fin 3))).compact:=
  congrArg (Rule.run l) (show tree true 0 1=(Rule.diff 1 (Chart.reduced true (0:Fin 3))).compact from rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma rf01 (l:Jets):raw false l 0 1=Rule.run l (Rule.diff 1 (Chart.reduced false (0:Fin 3))).compact:=
  congrArg (Rule.run l) (show tree false 0 1=(Rule.diff 1 (Chart.reduced false (0:Fin 3))).compact from rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma rt11 (l:Jets):raw true l 1 1=Rule.run l (Rule.diff 1 (Chart.reduced true (1:Fin 3))).compact:=
  congrArg (Rule.run l) (show tree true 1 1=(Rule.diff 1 (Chart.reduced true (1:Fin 3))).compact from rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma rf11 (l:Jets):raw false l 1 1=Rule.run l (Rule.diff 1 (Chart.reduced false (1:Fin 3))).compact:=
  congrArg (Rule.run l) (show tree false 1 1=(Rule.diff 1 (Chart.reduced false (1:Fin 3))).compact from rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma rt21 (l:Jets):raw true l 2 1=Rule.run l (Rule.diff 1 (Chart.reduced true (2:Fin 3))).compact:=
  congrArg (Rule.run l) (show tree true 2 1=(Rule.diff 1 (Chart.reduced true (2:Fin 3))).compact from rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma rf21 (l:Jets):raw false l 2 1=Rule.run l (Rule.diff 1 (Chart.reduced false (2:Fin 3))).compact:=
  congrArg (Rule.run l) (show tree false 2 1=(Rule.diff 1 (Chart.reduced false (2:Fin 3))).compact from rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma rt02 (l:Jets):raw true l 0 2=Rule.run l (Rule.diff 2 (Chart.reduced true (0:Fin 3))).compact:=
  congrArg (Rule.run l) (show tree true 0 2=(Rule.diff 2 (Chart.reduced true (0:Fin 3))).compact from rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma rf02 (l:Jets):raw false l 0 2=Rule.run l (Rule.diff 2 (Chart.reduced false (0:Fin 3))).compact:=
  congrArg (Rule.run l) (show tree false 0 2=(Rule.diff 2 (Chart.reduced false (0:Fin 3))).compact from rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma rt12 (l:Jets):raw true l 1 2=Rule.run l (Rule.diff 2 (Chart.reduced true (1:Fin 3))).compact:=
  congrArg (Rule.run l) (show tree true 1 2=(Rule.diff 2 (Chart.reduced true (1:Fin 3))).compact from rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma rf12 (l:Jets):raw false l 1 2=Rule.run l (Rule.diff 2 (Chart.reduced false (1:Fin 3))).compact:=
  congrArg (Rule.run l) (show tree false 1 2=(Rule.diff 2 (Chart.reduced false (1:Fin 3))).compact from rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma rt22 (l:Jets):raw true l 2 2=Rule.run l (Rule.diff 2 (Chart.reduced true (2:Fin 3))).compact:=
  congrArg (Rule.run l) (show tree true 2 2=(Rule.diff 2 (Chart.reduced true (2:Fin 3))).compact from rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma rf22 (l:Jets):raw false l 2 2=Rule.run l (Rule.diff 2 (Chart.reduced false (2:Fin 3))).compact:=
  congrArg (Rule.run l) (show tree false 2 2=(Rule.diff 2 (Chart.reduced false (2:Fin 3))).compact from rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma r1722:k1722=(Chart.m false).compact:=by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma r1038:k1038=(Chart.E false).p.compact:=by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma r1726:k1726=(Chart.ratio false).compact:=by rfl
end CoreMap
open Rule
namespace CoreMap
variable {n:ℕ}
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma eval_aux (t:Bool) (u:Jets) (i:Fin n) (h:i.val<3) :
    mainValue t u i=run u (Chart.reduced t i):=by
  have h3:i.val=0∨i.val=1∨i.val=2:=by omega
  unfold mainValue Chart.reduced Chart.laws
  rcases h3 with a|a|a <;> rw [a] <;> cases t
  · exact rf03 u
  · exact rt03 u
  · exact rf13 u
  · exact rt13 u
  · exact rf23 u
  · exact rt23 u
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma diff_aux (t:Bool) (u:Jets) (i:Fin n) (h:i.val<3) (j:ℕ) :
    partialValue t u i j=run u (diff j (Chart.reduced t i)).compact:=by
  unfold partialValue
  split
  next hj =>
    have h3:i.val=0∨i.val=1∨i.val=2:=by omega
    have hh:j=0∨j=1∨j=2:=by omega
    unfold Chart.reduced Chart.laws
    rcases h3 with a|a|a <;> rw [a] <;> rcases hh with rfl|rfl|rfl <;> cases t
    · exact rf00 u
    · exact rt00 u
    · exact rf01 u
    · exact rt01 u
    · exact rf02 u
    · exact rt02 u
    · exact rf10 u
    · exact rt10 u
    · exact rf11 u
    · exact rt11 u
    · exact rf12 u
    · exact rt12 u
    · exact rf20 u
    · exact rt20 u
    · exact rf21 u
    · exact rt21 u
    · exact rf22 u
    · exact rt22 u
  next=>rfl
end CoreMap
namespace Square
variable {n:ℕ} (T:Square n) (t:Bool) (b:Jets) (y:Fin n → Jt)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma express_eq (hn:n≤3):T.express t b y=T.short (Chart.reduced t) b y:=by
  have he: ∀ s:Jets,(CoreMap.mainValue t s:Fin n → Jt) =
      (fun i:Fin n=>run s (Chart.reduced t i)):=
    fun s=>funext fun i=>CoreMap.eval_aux t s i (i.isLt.trans_le hn)
  have hd:(fun i j:Fin n=>CoreMap.partialValue t (T.wide b y) i j.val) =
      (fun i j:Fin n=>run (T.wide b y) (diff j.val (Chart.reduced t i)).compact):=
    funext fun i=>funext fun j=>CoreMap.diff_aux t _ i (i.isLt.trans_le hn) j.val
  simp only [express,short,he,hd]
end Square
end AP
end
namespace AP
open MT.FlowRoot MT.PE Rule
namespace Plane
variable {N k:ℕ} {A:Par N k} {p:Pt} {P:Plane}
def fast_hub (T:Square 3) {y:Fin 3 → Jt} {c:Coords 3}
    (hN:50≤ N) (g:P.given A p) (hc: ∀ i,(y i).In p.bas (c i))
    (test:T.short (Chart.reduced true) (P.data 0) y)
    (ok:P.tests (fun i=>(y i).enlarge (T.radius i))):Spin.Hub A:=by
  refine ⟨c,T.r,Chart.primary_fast T g.all hc test,hN,width A,?_⟩
  intro x hx
  let u:=fun i=>(y i).enlarge (T.radius i)
  have h: ∀ i,(u i).In p.bas (x i):=by
    intro i
    apply (hc i).enlarge
    rw [abs_mul,abs_of_pos Jt.scale_rpos,mul_comm]
    exact (le_div_iff₀ Jt.scale_rpos).mp (hx i).le
  simp only [tests,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨hv,hc'⟩,hl⟩,he⟩,hm⟩,hs⟩:=ok
  have b:=(((Jt.small_eight p).mul (h 2)).sub (Jt.small_nine p)).positive hv
  have m:=((Jt.small_one p).sub ((Jt.small_four p).mul
    (g.1.sq.mul (g.localV (h 2))))).positive hm
  have s:=((Jt.small_one p).sub ((Jt.small_three p).mul
    ((g.alpha (h 2)).add ((Jt.small_two p).mul (g.beta (h 2)))))).positive hs
  have a0:=g.all.rep (wj:=0) (w:=0) Jt.zero_holds
  have en:=(certified (Square.fill_ok a0 h) (Chart.E true).p).positive he
  rw [Chart.central_fill] at en
  let X:=Spot.mk (A:=A) true (x 2)
  have eq:real (Chart.args X (x 0) (x 1)) (Chart.E true).p=X.e.p:=
    congrArg Cell.p (Chart.read_E X (x 0) (x 1))
  refine ⟨by linarith only [b],width_pos _ _,width_law _ _,by linarith only [s],?_,
    (h 0).positive hc',(h 1).positive hl,eq ▸ en⟩
  rw [width_sq]
  linarith only [m]
end Plane
namespace Plan
variable {N k:ℕ} {A:Par N k} {P:Plane} {p:Pt}
variable (J:Plan 3)
def chair (P:Plane) (p:Pt):Coords 3:=
  fun i=>(J.location P i).center p
lemma chairs (g:P.given A p) :
    ∀ i,(J.location P i).In p.bas (J.chair P p i):=by
  have h:=g.all.rep (wj:=0) (w:=0) Jt.zero_holds
  have e: ∀ i,((P.data 0) i).GoodAt p.bas:=fun i=>⟨_,h i⟩
  intro i
  exact (J.T.admissible (Chart.reduced true) (P.data 0) J.seed e J.steps i).center p
def stamped (g:P.given A p) (hn:50≤ N) (ok:J.accept P):Spin.Hub A:=by
  rw [accept,Square.express_eq _ _ _ _ (by decide:3≤3),Bool.and_eq_true] at ok
  exact Plane.fast_hub J.T hn g (J.chairs g) ok.1 ok.2
theorem foundation (g:P.given A p) (hn:50≤ N) (ok:J.accept P) :
    ∃ O:Spin A,Inside (J.chair P p) J.T.r ![O.c,O.v,O.W] ∧
      O.M=Plane.width A O.W:=
  (J.stamped g hn ok).spin
end Plan
end AP
end
-- PackedLeaf
section
namespace AP
open MT.PE
variable {N k:ℕ} {A:Par N k} {p:Pt}
namespace Plane
variable (P:Plane)
lemma impossible (g:P.given A p) (hi:Spin.inside A) (h:P.forbidden):False:=by
  obtain ⟨f,l,e⟩:=hi
  simp only [forbidden,Bool.or_eq_true] at h
  rcases h with (b|b)|b
  · have t:=((g.all.h.mul (Jt.lit p 50)).sub (Jt.small_one p)).positive b
    norm_num at t
    linarith only [f,t]
  · have t:=((((g.1.mul g.2).mul (Jt.lit p 500)).add ((Jt.lit p 2200).mul g.all.h)).sub
      (Jt.lit p 223)).positive b
    norm_num at t
    linarith only [l,t]
  · have t:=((((Jt.small_two p).mul ((Jt.small_one p).sub g.2.sq)).mul g.1).sub g.2).positive b
    linarith only [e,t]
end Plane
namespace Rect
variable (B:Rect)
def central (J:Option Bundle):Bool:=match J with
  | none => B.plane.forbidden
  | some L => L.main.accept B.plane
lemma bound {J:Option Bundle} (hn:50≤ N) (hi:Spin.inside A)
    (s:B.central J) {x y:ℝ} (b:B.At x y) (m:B.maps A x y) :
    ∃ O:Spin A,O.M=Plane.width A O.W:=by
  obtain ⟨p,_,g⟩:=B.fit b m (z:=0) (by simp)
  cases J with
  | none => exact (B.plane.impossible g hi s).elim
  | some L =>
    obtain ⟨O,_,e⟩:=L.main.foundation g hn s
    exact ⟨O,e⟩
end Rect
end AP
end
-- PackedTree
section
namespace AP
open MT.PE
namespace Rect
lemma halves {m r:ℤ} {x:ℝ} (h:Inside m r x) (g:r%2=0) :
    Inside (m+ -(r/2)) (r/2) x∨Inside (m+r/2) (r/2) x:=by
  obtain ⟨p,q⟩:=h
  have e:(r:ℝ)=2*((r/2:ℤ):ℝ):=by exact_mod_cast (show r=2*(r/2) by omega)
  have u:0<r/2:=by omega
  rw [abs_le] at q
  rcases le_total ((Scl:ℝ)*x) m with l|l
  · left
    refine ⟨u,?_⟩
    rw [abs_le,Int.cast_add,Int.cast_neg]
    constructor <;> linarith
  · right
    refine ⟨u,?_⟩
    rw [abs_le,Int.cast_add]
    constructor <;> linarith
lemma select_at (B:Rect) {x y:ℝ} (h:B.At x y) (g:B.splits) :
    (B.select false).At x y∨(B.select true).At x y:=by
  unfold splits at g
  unfold select
  split
  next z =>
    rw [if_pos z,beq_iff_eq] at g
    rcases halves h.1 g with a|a
    · exact .inl ⟨a,h.2⟩
    · exact .inr ⟨a,h.2⟩
  next z =>
    rw [if_neg z,beq_iff_eq] at g
    rcases halves h.2 g with a|a
    · exact .inl ⟨h.1,a⟩
    · exact .inr ⟨h.1,a⟩
lemma select_map {N k:ℕ} {A:Par N k} (B:Rect) (t:Bool) {x y:ℝ}
    (u:B.maps A x y):(B.select t).maps A x y:=by
  unfold select
  split <;> exact u
end Rect
namespace Tree
variable (C:Rect → Option Bundle → Bool)
variable {N k:ℕ} {A:Par N k}
lemma cover {T:Tree} {x y:ℝ} {B:Rect} (g:ok C T B) (h:B.At x y) (a:B.maps A x y) :
    ∃ D:Rect,∃ J:Option Bundle,D.At x y∧D.maps A x y∧C D J:=by
  induction T generalizing B with
  | leaf j => exact ⟨B,j,h,a,g⟩
  | fork l r lci rci =>
    simp only [ok,Bool.and_eq_true] at g
    rcases B.select_at h g.1.1 with e|e
    · exact lci g.1.2 e (B.select_map _ a)
    · exact rci g.2 e (B.select_map _ a)
lemma core_at {x y:ℝ} (hx:x∈Set.Icc (0:ℝ) (3/8)) (hy:y∈Set.Icc (0:ℝ) 1) :
    core.At x y:=by
  obtain ⟨a,b⟩:=hx
  obtain ⟨c,d⟩:=hy
  unfold Rect.At Rect.Inside
  norm_num [core,Scl,abs_le]
  constructor <;> constructor <;> linarith
lemma edge_at {x y:ℝ} (hx:x∈Set.Icc (0:ℝ) 1) (hy:y∈Set.Icc (0:ℝ) 1) :
    edge.At x y:=by
  obtain ⟨a,b⟩:=hx
  obtain ⟨c,d⟩:=hy
  unfold Rect.At Rect.Inside
  norm_num [edge,Scl,abs_le]
  constructor <;> constructor <;> linarith
theorem witness {S T:Tree} (a:ok Rect.central S core) (b:ok Rect.central T edge)
    (A:Par N k) (hn:50≤ N) (hk:277*N+2200≤1000*k) :
    ∃ O:Spin A,O.M=Plane.width A O.W:=by
  have h:Spin.inside A:=⟨A.height hn,A.extent hk,A.guard⟩
  rcases A.covers hn hk with ⟨p,q⟩|⟨s,hs,r,hr,hd⟩
  · obtain ⟨B,J,e,g,t⟩:=cover Rect.central (A:=A) a (core_at p q) ⟨rfl,rfl⟩
    exact B.bound hn h t e g
  · obtain ⟨B,J,e,g,t⟩:=cover Rect.central (A:=A) b (edge_at hs hr) hd
    exact B.bound hn h t e g
end Tree
end AP
end
-- PackedScene
section
namespace AP
open MT.PE MT.FlowRoot
variable {N k:ℕ} {A:Par N k} {p:Pt} {P:Plane} {O:Spin A}
def Pt.slide (p:Pt) (z:ℝ) (hz: |z| ≤ 1):Pt:=⟨p.x,p.y,z,p.hx,p.hy,hz⟩
namespace Rect
variable (B:Rect)
lemma field {x y:ℝ} (b:B.At x y) (m:B.maps A x y)  :
    ∃ p:Pt,∀ z:ℝ,∀ hz: |z| ≤ 1,B.plane.given A (p.slide z hz):=by
  obtain ⟨u,hu,eu⟩:=normalized b.1
  obtain ⟨v,hv,ev⟩:=normalized b.2
  refine ⟨⟨u,v,0,hu,hv,by simp⟩,?_⟩
  intro z hz
  let p:Pt:=⟨u,v,z,hu,hv,hz⟩
  change B.plane.given A p
  have ux:B.U.In p.bas x:=
    Jt.line_ok 30 _ _ (by decide) (by rw [Jt.axis_x];exact eu)
  have vy:B.V.In p.bas y:=
    Jt.line_ok 33 _ _ (by decide) (by rw [Jt.axis_y];exact ev)
  unfold maps at m
  unfold plane
  split
  next h =>
    rw [if_pos h] at m
    obtain ⟨hm,he,hd⟩:=m
    dsimp only
    have ht:(B.V.byNat 50).In p.bas (y/50):=by simpa using vy.byNat 50
    have a:(Jt.rat 223 500).In p.bas (223/500):=by
      simpa using Jt.rat_ok p 223 500 (by decide)
    have e:=((a.sub (((Jt.lit p 22).mul ht).byNat 5)).sub (ux.byNat 10))
    norm_num only [Nat.cast_ofNat] at e
    have w:=(e.sq.add ht).sqrt (by have:=A.hh;rw [hm] at this; positivity)
    rw [← he] at w
    unfold Plane.given
    dsimp only
    refine ⟨?_,?_⟩
    · exact w
    · rw [hd,div_eq_mul_inv]
      exact e.mul w.inverse
  next h =>
    rw [if_neg h] at m
    exact ⟨m.1.symm ▸ ux,m.2.symm ▸ vy⟩
end Rect
namespace Jt
lemma stable (x:Jt) (h:x.flat) (p:Pt) (z:ℝ) (hz: |z| ≤ 1) :
    x.center (p.slide z hz)=x.center p:=by
  simp only [flat,decide_eq_true_eq] at h
  unfold center Factors.eval
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases q:ez i=0
  · change _*(p.x^ex i*p.y^ey i*z^ez i)=_*(p.x^ex i*p.y^ey i*p.z^ez i)
    rw [q,pow_zero,pow_zero]
  · simp [show x.unpack i=0 from h ⟨i,Finset.mem_range.mp hi⟩ q]
end Jt
namespace Lite
open Finset
def planeCode (i:ℕ):=if ez i=0 then base-1 else 0
def offCode (i:ℕ):=if ez i=0 then 0 else base-1
def capCode (i:ℕ):=if ez i=0 then 0 else shiftV i
lemma planeFit:fits planeCode:=by
  intro i _
  have:=base_pos
  unfold planeCode
  split <;> omega
lemma offFit:fits offCode:=by
  intro i _
  have:=base_pos
  unfold offCode
  split <;> omega
set_option maxRecDepth 35000 in
set_option maxHeartbeats 6500000 in
lemma mask_ids:zMask=pack offCode∧xyMask=pack planeCode ∧
    biasTail=pack capCode:=by decide +kernel
lemma digit_band (a b i:ℕ) :
    digit (a &&& b) i=digit a i &&& digit b i:=by
  unfold digit base
  rw [← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]
lemma band_full (a:ℕ) (ha:a<base):a &&& (base-1)=a:=
  Nat.and_two_pow_sub_one_of_lt_two_pow ha
lemma quiet_imp (x:Jt) (hu:quiet x.word):x.flat:=by
  have e:x.word &&& zMask=biasTail:=Nat.eq_of_beq_eq_true hu
  rw [mask_ids.1,mask_ids.2.2] at e
  have hs:fits capCode:=by
    intro i hi
    have:=base_pos
    unfold capCode
    split
    · assumption
    · exact shift_fit i hi
  rw [Jt.flat,decide_eq_true_eq]
  intro i hi
  have d:=congrArg (fun w=>digit w i.val) e
  rw [digit_band,digit_pack offFit i.isLt,digit_pack hs i.isLt,capCode,offCode,if_neg hi,if_neg hi] at d
  have hd:digit x.word i.val<base:=Nat.mod_lt _ base_pos
  rw [band_full _ hd] at d
  rw [Jt.unpack,d,sub_self]
end Lite
structure Scene (O:Spin A) (P:Plane) (p:Pt) (v:Fin 3 → Jt):Prop where
  given: ∀ z hz,P.given A (p.slide z hz)
  row: ∀ z hz i,(v i).In (p.slide z hz).bas (![O.c,O.v,O.W] i)
  width:O.M=Plane.width A O.W
namespace Plan
variable (J:Plan 3)
lemma scene (g: ∀ z hz,P.given A (p.slide z hz)) (h:J.locked P)
    (tag:Inside (J.chair P p) J.T.r ![O.c,O.v,O.W]) (m:O.M=Plane.width A O.W) :
    Scene O P p (J.broad P):=by
  simp only [locked,decide_eq_true_eq] at h
  refine ⟨g,?_,m⟩
  intro z hz i
  apply (J.chairs (g z hz) i).enlarge
  unfold chair
  rw [Jt.stable _ (Lite.quiet_imp _ (h i)),abs_mul,abs_of_pos Jt.scale_rpos,mul_comm]
  exact (le_div_iff₀ Jt.scale_rpos).mp (tag i).le
end Plan
end AP
end
-- PackedSlide
section
namespace AP
open Finset
set_option maxRecDepth 5000 in
lemma flat_data: ∀ i:Fin 186,live i → live (floorXY i)=true ∧
    ex (floorXY i)=ex i∧ey (floorXY i)=ey i∧ez (floorXY i)=0:=by decide +kernel
namespace Jt
lemma no_spill {x:Jt} {X:Factors} (h:x.GoodAt X) (g:x.Good)
    {i:ℕ} (hi:i<length) (l:live i≠true):x.unpack i=0:=by
  obtain ⟨_,v⟩:=h
  obtain ⟨f,c,s,d,_⟩:=v g
  rw [unpacked d (s.trans_lt g) c i hi]
  exact mag_zero c hi (by simpa using l)
end Jt
end AP
end
-- PackedLimb
section
namespace AP.Jt
open Finset
variable {x:Jt} {p:Pt} {z t:ℝ} {hz: |z| ≤ 1}
lemma tilt_sum {X:Factors} (h:x.GoodAt X) (g:x.Good) (p:Pt)
    (z:ℝ) (hz: |z| ≤ 1) (n:ℕ) (hn:n≤ length) :
    |∑ i∈range n,((x.unpack i:ℝ)*(p.slide z hz).bas.w i-
      (x.unpack i:ℝ)*(p.x^ex i*p.y^ey i*0^ez i))| ≤ (x.tilt n:ℝ):=by
  induction n with
  | zero => simp [tilt]
  | succ i ih =>
    rw [sum_range_succ,tilt]
    have a:=ih (Nat.le_of_succ_le hn)
    by_cases t:live i
    · by_cases e:ez i=0
      · have eq:(p.slide z hz).bas.w i=p.x^ex i*p.y^ey i*0^ez i:=by
          change p.x^ex i*p.y^ey i*z^ez i=_
          rw [e,pow_zero,pow_zero]
        rw [eq,sub_self,add_zero]
        simpa [e] using a
      · rw [if_pos (by simp [t,e]),Nat.cast_add,add_comm (↑(x.unpack i).natAbs:ℝ),
          zero_pow e,mul_zero,mul_zero,sub_zero]
        exact (abs_add_le ..).trans (add_le_add a ((p.slide z hz).bas.point_le _ _))
    · simpa [t,no_spill h g hn t] using a
lemma In.along_bound (h:x.In (p.slide z hz).bas t) (g:x.Good) :
    |(Scl:ℝ)*(t-x.along p 0)| ≤ x.rest:=by
  have a:x.GoodAt (p.slide z hz).bas:=⟨_,h⟩
  obtain ⟨f,c,s,d,e⟩:=h g
  have u:=tilt_sum a g p z hz length le_rfl
  have k:(p.slide z hz).bas.eval f=(p.slide z hz).bas.eval x.unpack:=by
    apply sum_congr rfl
    intro i hi
    rw [unpacked d (s.trans_lt g) c i (mem_range.mp hi)]
  rw [k] at e
  rw [sum_sub_distrib] at u
  rw [rest,Nat.cast_add,along,mul_sub,mul_div_cancel₀ _ scale_rpos.ne']
  exact (abs_sub_le _ ((p.slide z hz).bas.eval x.unpack) _).trans (add_le_add e u)
def edge (x:Jt) (p:Pt) (above:Bool):=
  if above then x.along p 0+x.rest/(Scl:ℝ)
  else x.along p 0-x.rest/(Scl:ℝ)
end AP.Jt
namespace AP.Lite
open Finset
def here (f:Poly):Poly:=fun i=>if ez i=0 then f i else 0
lemma clean_here {f:Poly} (hc:pureV f):pureV (here f):=by
  intro i hi l
  simp only [mag,here]
  split <;> simp [mag_zero hc hi l]
lemma keep_norm (f:Poly):norm (here f)≤ norm f:=by
  unfold norm mass
  refine sum_le_sum (s:=range length) (f:=mag (here f)) (g:=mag f) ?_
  intro i hi
  simp only [mag,here]
  split <;> [exact le_rfl; exact Nat.zero_le _]
lemma kept {w:ℕ} {f:Poly} (h:Rep w f) (hf:norm f<half) (hc:pureV f) :
    Rep (coreWord w) (here f):=by
  have hh:=raw_bias ((keep_norm f).trans_lt hf) (clean_here hc)
  have e:coreWord w=pack (biased (here f) shiftV):=by
    change (w &&& xyMask)+biasTail=_
    rw [normal h hf hc,mask_ids.2.1,mask_ids.2.2,pack_and (biased_fit hf) planeFit,pack_add]
    apply pack_ext
    intro i hi
    by_cases he:ez i=0
    · rw [planeCode,if_pos he,band_full _ (biased_fit hf i hi),capCode,if_pos he,Nat.add_zero]
      simp only [biased,here,if_pos he]
    · simp only [planeCode,he,↓reduceIte,Nat.and_zero,Nat.zero_add,capCode,biased,here,
        Int.zero_add,Int.toNat_natCast]
  rwa [e]
lemma rest_norm {x:Jt} {f:Poly} (h:Rep x.word f) (hf:norm f<half)
    (hc:pureV f) (n:ℕ) (hn:n≤ length) :
    x.tilt n + ∑ i∈range n,mag (here f) i = ∑ i∈range n,mag f i:=by
  induction n with
  | zero => simp [Jt.tilt]
  | succ i ih =>
    have hi:=Nat.lt_of_succ_le hn
    have old:=ih hi.le
    simp only [mag,here] at old
    rw [sum_range_succ,sum_range_succ,Jt.tilt,Jt.unpacked h hf hc i hi]
    by_cases he:ez i=0
    · simp only [he,bne_self_eq_false,Bool.and_false,
        Bool.false_eq_true,↓reduceIte,← add_assoc,old,mag,here]
    cases hl:live i
    · simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte,
        he,← add_assoc,old,mag,here,mag_zero hc hi hl]
    · have e:(ez i != 0)=true:=by simp [he]
      simp only [e,Bool.true_and,↓reduceIte,he,mag,here,Int.natAbs_zero,
        add_zero]
      rw [add_assoc,old,add_comm]
lemma pieces {x:Jt} {X:Factors} (h:x.GoodAt X) (g:x.Good) (p:Pt) :
    remainder x=x.rest∧(projection x).In p.bas (x.along p 0):=by
  obtain ⟨t,hx⟩:=h
  obtain ⟨f,hc,s,d,_⟩:=hx g
  have hf:=s.trans_lt g
  have e:=kept d hf hc
  have o:=keep_norm f
  constructor
  · have u:x.tilt length+norm (here f)=norm f:=rest_norm d hf hc _ le_rfl
    rw [remainder,localMag,weight_eq d hf hc,weight_eq e (o.trans_lt hf) (clean_here hc),Jt.rest]
    omega
  · intro _
    refine ⟨here f,clean_here hc,o.trans s,e,?_⟩
    have q:(Scl:ℝ)*x.along p 0=p.bas.eval (here f):=by
      rw [Jt.along,mul_div_cancel₀ _ Jt.scale_rpos.ne',Factors.eval]
      apply sum_congr rfl
      intro i hi
      rw [Jt.unpacked d hf hc i (mem_range.mp hi)]
      change _=_*(p.x^ex i*p.y^ey i*p.z^ez i)
      by_cases hz:ez i=0
      · simp [here,hz]
      · simp [here,hz,zero_pow hz]
    rw [q,sub_self,abs_zero]
    simp [projection]
end AP.Lite
namespace AP.Jt
variable {x:Jt} {p:Pt} {z t:ℝ} {hz: |z| ≤ 1}
lemma GoodAt.edge {X:Factors} (h:x.GoodAt X) (p:Pt) (b:Bool) :
    (x.quickLimit b).In p.bas (x.edge p b):=by
  unfold quickLimit
  split
  next=>exact fun a=>(Nat.lt_irrefl _ a).elim
  next g =>
    obtain ⟨d,ok⟩:=Lite.pieces h (lt_of_not_ge g) p
    rw [d]
    have m:(Jt.fixed (x.rest:ℤ)).In p.bas (x.rest/(Scl:ℝ)):=by
      apply fixed_ok
      rw [mul_div_cancel₀ _ scale_rpos.ne',Int.cast_natCast]
    cases b
    · exact ok.sub m
    · exact ok.add m
lemma In.edge (h:x.In (p.slide z hz).bas t) (g:x.Good) :
    t∈Set.Icc (x.edge p false) (x.edge p true):=by
  have u:=h.along_bound g
  rw [abs_mul,abs_of_pos scale_rpos,mul_comm,← le_div_iff₀ scale_rpos,abs_le] at u
  simp only [Jt.edge,Bool.false_eq_true,↓reduceIte,Set.mem_Icc]
  constructor <;> linarith only [u.1,u.2]
end AP.Jt
end
-- PackedSlope
section
namespace AP
open Finset
namespace Coord
variable (c:Coord)
def get (p:Pt):=match c with
  | x => p.x
  | y => p.y
  | z => p.z
def outer (p:Pt) (i:ℕ):=match c with
  | x => p.y^ey i*p.z^ez i
  | y => p.x^ex i*p.z^ez i
  | z => p.x^ex i*p.y^ey i
lemma factor (p:Pt) (i:ℕ) :
    p.bas.w i=c.outer p i*c.get p^c.rank i:=by
  cases c <;> simp only [Pt.bas,outer,get,rank] <;> ring
def relate (b:Bool) (p q:Pt):=
  (∀ i,live i → c.outer p i=c.outer q i) ∧
  c.get p=(c.get q+(σ b:ℝ))/2
end Coord
namespace Jt
lemma In.at_center {x:Jt} {p:Pt} {s:ℝ} (h:x.In p.bas s)
    (g:x.Good): |(Scl:ℝ)*(s-x.center p)| ≤ x.error:=by
  obtain ⟨f,hf,z,e,r⟩:=h g
  have d:p.bas.eval x.unpack=p.bas.eval f:=
    sum_congr rfl fun i hi=>by rw [unpacked e (z.trans_lt g) hf i (mem_range.mp hi)]
  rw [center,mul_sub,d,mul_div_cancel₀ _ scale_rpos.ne']
  exact r
end Jt
end AP
namespace AP.Shift
open Jt Finset
end AP.Shift
namespace AP.Shift
open Jt Finset
def maskV (k i:ℕ):=if ez i=k then base-1 else 0
def baseV (k i:ℕ):=if ez i=k then 0 else shiftV i
set_option maxRecDepth 10000 in
set_option maxHeartbeats 450000 in
lemma mask_fit (k:ℕ):fits (maskV k):=by
  intro i hi
  have:=base_pos
  unfold maskV
  split <;> omega
set_option maxRecDepth 25000 in
set_option maxHeartbeats 6000000 in
lemma masks: ∀ k:Fin 6,tileMask k=pack (maskV k) ∧
    Fast.mid-(Fast.mid &&& tileMask k)=pack (baseV k):=by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 450000 in
lemma geometry: ∀ i:Fin 186,live i → ez i<6 ∧
    i.val=floorXY i+37*ez i:=by decide +kernel
def filterP (k:ℕ) (f:Poly) (i:ℕ):=if ez i=k then f i else 0
def low (k:ℕ) (f:Poly) (i:ℕ):=if i+37*k<length then filterP k f (i+37*k) else 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 450000 in
lemma support {f:Poly} (c:pureV f) {k i:ℕ} (hi:i<length)
    (nz:filterP k f i≠0) :
    37*k≤ i∧live (i-37*k)∧ex (i-37*k)=ex i∧ey (i-37*k)=ey i∧ez (i-37*k)=0:=by
  have l:live i:=Bool.eq_true_of_not_eq_false fun h=>nz (by simp [filterP,mag_zero c hi h])
  have t:ez i=k:=by exact Classical.byContradiction fun h=>nz (by simp [filterP,h])
  have d:=(geometry ⟨i,live_short l⟩ l).2
  change i=floorXY i+37*ez i at d
  rw [t] at d
  have e:i-37*k=floorXY i:=by omega
  rw [e]
  exact ⟨by omega,flat_data ⟨i,live_short l⟩ l⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 450000 in
lemma low_clean {f:Poly} (c:pureV f) (k:ℕ):pureV (low k f):=by
  intro i hi d
  simp only [mag,low]
  split
  next t =>
    by_cases a:filterP k f (i+37*k)=0
    · rw [a];rfl
    · have p:=(support c t a).2.1
      rw [Nat.add_sub_cancel,d] at p
      contradiction
  next=>rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 450000 in
lemma slide_sum {α:Type} [AddCommMonoid α] (d:ℕ) (u:ℕ → α)
    (ahead: ∀ i<d,u i=0) (tail: ∀ i≥ length,u i=0) :
    ∑ i∈range length,u (i+d) = ∑ i∈range length,u i:=by
  have p: ∑ i∈range d,u i=0:=sum_eq_zero fun i hi=>ahead i (mem_range.mp hi)
  have q: ∑ i∈range d,u (length+i)=0:=
    sum_eq_zero fun i _=>tail _ (Nat.le_add_right _ _)
  have e:=sum_range_add u d length
  rw [p,zero_add,add_comm d length,sum_range_add,q,add_zero] at e
  exact (sum_congr rfl fun i _=>congrArg u (add_comm i d)).trans e.symm
set_option maxRecDepth 10000 in
set_option maxHeartbeats 450000 in
lemma transfer {α:Type} [AddCommMonoid α] (f:Poly) (cf:pureV f)
    (k:ℕ) (t:ℕ → ℤ → α) (tz: ∀ i,t i 0=0) :
    (∑ j∈range length,t j (low k f j)) =
    ∑ i∈range length,t (i-37*k) (filterP k f i):=by
  let u:=fun i:ℕ=>if i<length then t (i-37*k) (filterP k f i) else 0
  have p: ∀ i<37*k,u i=0:=by
    intro i hi
    unfold u
    split
    next h =>
      have z:filterP k f i=0:=by exact Classical.byContradiction fun nz=>hi.not_ge (support cf h nz).1
      rw [z,tz]
    next=>rfl
  have q: ∀ i≥ length,u i=0:=fun i h=>if_neg (not_lt.mpr h)
  refine Eq.trans ?_ ((slide_sum _ u p q).trans ?_)
  · apply sum_congr rfl
    intro j _
    simp only [u,low,Nat.add_sub_cancel]
    split <;> simp [tz]
  · exact sum_congr rfl fun i hi=>if_pos (mem_range.mp hi)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 450000 in
lemma small_low {f:Poly} (cf:pureV f) (k:ℕ):norm (low k f)≤ norm f:=by
  unfold norm mass mag
  rw [transfer f cf k (fun _ a=>a.natAbs) (fun _=>rfl)]
  refine sum_le_sum ?_
  intro i _
  simp only [filterP]
  split <;> [exact le_rfl;exact Nat.zero_le _]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 450000 in
lemma raw_low {f:Poly} (cf:pureV f) (k:ℕ) :
    raw (filterP k f)=raw (low k f)*(base:ℤ)^(37*k):=by
  unfold raw
  rw [transfer f cf k (fun i a=>a*(base:ℤ)^i) (fun _=>zero_mul _),sum_mul]
  apply sum_congr rfl
  intro i hi
  by_cases h:filterP k f i=0
  · rw [h,zero_mul,zero_mul,zero_mul]
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel (support cf (mem_range.mp hi) h).1]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 450000 in
lemma high_clean {f:Poly} (cf:pureV f) (k:ℕ):pureV (filterP k f):=by
  intro i hi h
  simp only [mag,filterP,mag_zero cf hi h,ite_self,Int.natAbs_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 450000 in
lemma high_small (f:Poly) (k:ℕ):norm (filterP k f)≤ norm f:=by
  unfold norm mass
  refine sum_le_sum ?_
  intro i _
  simp only [mag,filterP]
  split <;> [exact le_rfl;exact Nat.zero_le _]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 450000 in
lemma selected {f:Poly} {x:ℕ} (cf:pureV f) (r:Rep x f) (hf:norm f<half)
    (k:Fin 6):Rep (takeWord x k) (filterP k f):=by
  have g:=raw_bias ((high_small f k).trans_lt hf) (high_clean cf k)
  have eq:takeWord x k=pack (biased (filterP k f) shiftV):=by
    rw [takeWord,(masks k).2,(masks k).1,normal r hf cf,pack_and (biased_fit hf) (mask_fit _),pack_add]
    apply pack_ext
    intro i hi
    by_cases e:ez i=k
    · rw [maskV,if_pos e,Lite.band_full _ (biased_fit hf i hi),baseV,if_pos e,Nat.add_zero]
      simp only [biased,filterP,if_pos e]
    · simp only [maskV,e,↓reduceIte,Nat.and_zero,Nat.zero_add,baseV,biased,filterP,
        Int.zero_add,Int.toNat_natCast]
  rwa [eq]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 450000 in
lemma moved {f:Poly} {x:ℕ} (cf:pureV f) (r:Rep x f) (hf:norm f<half)
    (k:Fin 6):Rep (move x k) (low k f):=by
  have h:=selected cf r hf k
  have g:=raw_bias ((small_low cf k).trans_lt hf) (low_clean cf k)
  have z:(0:ℤ)≤ raw (low k f)+(mid:ℤ):=by unfold Rep at g;rw [← g];exact Int.ofNat_nonneg _
  have t:(1<<<(4736*k.val):ℕ)=base^(37*k.val):=by
    rw [Nat.shiftLeft_eq,one_mul,base,← pow_mul]
    congr 1
    omega
  unfold Rep at h ⊢
  have hh:=base_pos
  rw [move,t,Fast.compare.1,h,add_sub_cancel_right,raw_low cf,Nat.cast_pow,
    Int.mul_ediv_cancel _ (by positivity:((base:ℤ)^(37*k.val))≠0),
    Int.toNat_of_nonneg z]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 450000 in
def value (x:Jt) (p:Pt) (k:ℕ):=
  (∑ i∈range length,(if ez i=k then (x.unpack i:ℝ)*(p.x^ex i*p.y^ey i) else 0)) /
    (Scl:ℝ)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 450000 in
lemma part_ok {x:Jt} {X:Factors} (h:x.GoodAt X) (hx:x.Good)
    (p:Pt) (k:Fin 6):(part x k).In p.bas (value x p k):=by
  obtain ⟨_,h⟩:=h
  obtain ⟨f,c,s,d,_⟩:=h hx
  have hf:=s.trans_lt hx
  intro _
  refine ⟨low k f,low_clean c k,(small_low c k).trans s,moved c d hf k,?_⟩
  have u:(Scl:ℝ)*value x p k=p.bas.eval (low k f):=by
    rw [value,mul_div_cancel₀ _ scale_rpos.ne',Factors.eval,
      transfer f c k (fun i a=>(a:ℝ)*p.bas.w i) (by intro;simp)]
    apply sum_congr rfl
    intro i hi
    rw [unpacked d hf c i (mem_range.mp hi)]
    by_cases v:filterP k f i=0
    · rw [v]
      by_cases e:ez i=k
      · simp only [filterP,e,↓reduceIte] at v
        simp [v]
      · simp [e]
    obtain ⟨_,_,a,b,t⟩:=support c (mem_range.mp hi) v
    have e:ez i=k:=Classical.byContradiction fun h=>v (by simp [filterP,h])
    simp [filterP,Pt.bas,e,t,a,b]
  rw [u,sub_self,abs_zero]
  exact Nat.cast_nonneg _
set_option maxRecDepth 10000 in
set_option maxHeartbeats 450000 in
lemma series {x:Jt} {X:Factors} (h:x.GoodAt X) (hx:x.Good)
    (p:Pt) (z:ℝ):x.along p z = ∑ i∈range 6,value x p i*z^i:=by
  simp only [along,value,div_mul_eq_mul_div,← sum_div]
  congr 1
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  by_cases h' : live i
  · have g:ez i<6:=(geometry ⟨i,live_short h'⟩ h').1
    rw [sum_eq_single_of_mem (ez i) (mem_range.mpr g)]
    · simp [mul_assoc]
    · intro j _ e
      rw [if_neg (Ne.symm e),zero_mul]
  · simp [no_spill h hx (mem_range.mp hi) h']
end AP.Shift
namespace AP.Shift
open Jt Finset
variable {x:Jt} {X:Factors} {p q:Pt} {b:Bool}
set_option maxRecDepth 10000 in
set_option maxHeartbeats 450000 in
lemma val_ok (h:x.GoodAt X) (hx:x.Good) (p:Pt) (k:ℕ) (hk:k<6) :
    (part x k).In p.bas (value x p k):=
  part_ok h hx p ⟨k,hk⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 450000 in
lemma end_ok (h:x.GoodAt X) (p:Pt) :
    (endpoint x).In p.bas (x.along p (-1)):=by
  rw [endpoint]
  split
  next=>exact fun a=>(lt_irrefl _ a).elim
  next g =>
    have hx:x.Good:=lt_of_not_ge g
    have u:=val_ok h hx p
    have z:=(((((u 0 (by decide)).sub (u 1 (by decide))).add (u 2 (by decide))).sub
        (u 3 (by decide))).add (u 4 (by decide))).sub (u 5 (by decide))
    rw [series h hx]
    convert z using 1
    simp only [sum_range_succ,range_zero,sum_empty]
    ring
set_option maxRecDepth 10000 in
set_option maxHeartbeats 450000 in
lemma transition (h:x.GoodAt X) (hx:x.Good) (r:Coord.z.relate b p q) :
    x.center p=x.along q ((q.z+(Coord.σ b:ℝ))/2):=by
  rw [center,along,Factors.eval]
  congr 1
  apply sum_congr rfl
  intro i hi
  by_cases e:live i
  · rw [Coord.factor Coord.z p,r.1 i e,r.2]
    rfl
  · simp [no_spill h hx (mem_range.mp hi) e]
set_option maxHeartbeats 900000 in
set_option maxRecDepth 10000 in
lemma split_ok {s:ℝ} (r:Coord.z.relate b p q) (h:x.In p.bas s) :
    (folded b x).In q.bas s:=by
  unfold folded
  split
  next=>exact fun a=>(lt_irrefl _ a).elim
  next g =>
    have hx:x.Good:=lt_of_not_ge g
    have hh:x.GoodAt p.bas:=⟨_,h⟩
    have a:(Jt.line ((Coord.σ b)*Scl) Scl 37).In q.bas
        (q.z+(Coord.σ b:ℝ)):=by
      apply line_ok _ _ _ (by decide)
      rw [axis_z,Int.cast_mul,Int.cast_natCast]
      ring
    have v:=val_ok hh hx q
    have p5:=v 5 (by decide)
    have p4:=((v 4 (by decide)).mul (lit q 2)).add (a.mul p5)
    have p3:=((v 3 (by decide)).mul (lit q 4)).add (a.mul p4)
    have p2:=((v 2 (by decide)).mul (lit q 8)).add (a.mul p3)
    have p1:=((v 1 (by decide)).mul (lit q 16)).add (a.mul p2)
    have p0:=((v 0 (by decide)).mul (lit q 32)).add (a.mul p1)
    have f:(fixed 17179869184).In q.bas (1/32):=
      fixed_ok _ _ (by norm_num [Scl])
    refine In.enlarge (t:=x.center p) (u:=s) ?_ (h.at_center hx)
    rw [transition hh hx r,series hh hx]
    convert p0.mul f using 1
    all_goals
      try simp only [sum_range_succ,range_zero,sum_empty]
      try push_cast
      try ring
end AP.Shift
end
section
section
namespace AP.Route
open MT.PE MT.PE.Spin Rule
variable {N k:ℕ} {A:Par N k}
abbrev Space:=ℝ × Coords 2
variable (O:Spin A) (ε:ℝ)
def path (u:Space):=fill (Chart.known A (O.w ε u.1)) u.2
lemma smooth (u:Space) (i:ℕ) :
    ContDiffAt ℝ 1 (fun x=>path O ε x i) u:=by
  match i with
  | 0 =>
    change ContDiffAt ℝ 1 (fun x:Space=>x.2 0) _
    fun_prop
  | 1 =>
    change ContDiffAt ℝ 1 (fun x:Space=>x.2 1) _
    fun_prop
  | 2 =>
    change ContDiffAt ℝ 1 (fun x:Space=>A.d*O.W+ε*O.step*x.1) _
    fun_prop
  | 3 | 4 | _+5 => exact contDiffAt_const
lemma along (u:Space) (x:Coords 2) (i:ℕ) :
    HasDerivAt (fun t:ℝ=>path O ε (u+t • ((1:ℝ),x)) i)
      (seed i (x 0) (x 1) (ε*O.step)) 0:=by
  match i with
  | 0 =>
    change HasDerivAt (fun t:ℝ=>u.2 0+t*x 0) (x 0) 0
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (x 0)).const_add (u.2 0)
  | 1 =>
    change HasDerivAt (fun t:ℝ=>u.2 1+t*x 1) (x 1) 0
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (x 1)).const_add (u.2 1)
  | 2 =>
    change HasDerivAt (fun t:ℝ=>A.d*O.W+ε*O.step*(u.1+t*1)) (ε*O.step) 0
    simpa using (((hasDerivAt_id' (0:ℝ)).const_add u.1).const_mul (ε*O.step)).const_add (A.d*O.W)
  | 3 | 4 | _+5 => exact hasDerivAt_const _ _
def part (r:Rule) (v:Env):Part:=
  ⟨real v (diff 0 r),real v (diff 1 r),real v (diff 2 r)⟩
lemma move (u:Space) (x:Coords 2) (r:Rule) (h:Regular (path O ε u) r) :
    fderiv ℝ (fun a=>real (path O ε a) r) u (1,x) =
    (part r (path O ε u)).apply (ε*O.step) (x 0) (x 1):=by
  have he:HasDerivAt (fun t:ℝ=>u+t • ((1:ℝ),x)) ((1:ℝ),x) 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const ((1:ℝ),x)).const_add u
  have d:=((Rule.smooth r h (smooth O ε u)).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 he (by simp)
  have g:=direction r (v:=fun t=>path O ε (u+t • ((1:ℝ),x))) (by simpa using h)
    (along O ε u x)
  simp only [zero_smul,add_zero] at g
  exact d.unique g
lemma on_sys (i:Fin 2) :
    (fun u=>O.sys ε u i)=fun u=>real (path O ε u) (F i.castSucc):=by
  funext u
  have e:=congrFun (congrFun (Chart.branch_eq O ε u.1) u.2) i
  rw [← e,F,Chart.reduced,real_compact]
  rfl
lemma on_K :
    (fun u:Space=>(O.site ε u.1).K (u.2 0) (u.2 1)) =
    fun u=>real (path O ε u) (F 2):=by
  funext u
  rw [F,Chart.reduced,real_compact,path,Chart.branch_fill]
  exact (Chart.read_gradient (O.site ε u.1) _ _).symm
variable {O ε} {z:ℝ} {x:Coords 2}
def jac (v:Env):Jacobian:=⟨part (F 0) v,part (F 1) v,part (F 2) v⟩
lemma local_diff (h: ∀ i:Fin 2,Regular (path O ε (z,x)) (F i.castSucc)) :
    ContDiffAt ℝ 1 (O.sys ε) (z,x):=by
  apply contDiffAt_pi.mpr
  intro i
  rw [on_sys]
  exact Rule.smooth _ (h i) (smooth O ε _)
lemma skew_diff (hv:0<x 1):DifferentiableAt ℝ (O.skew ε) (z,x):=by
  unfold Spin.skew Spot.z Spot.w Spot.δ Spin.site
  simp only [Bool.false_eq_true,↓reduceIte,one_mul]
  unfold Spin.w
  have h:A.e*x 1≠0:=(mul_pos A.he hv).ne'
  have a:=(Spot.safe A).ne'
  fun_prop
lemma price_diff (g:Regular (path O ε (z,x)) (F 2)) :
    DifferentiableAt ℝ (O.price ε) (z,x):=by
  apply DifferentiableAt.const_mul
  rw [on_K]
  exact (Rule.smooth _ g (smooth O ε _)).differentiableAt one_ne_zero
lemma correct (h: ∀ i:Fin 3,Regular (path O ε (z,x)) (F i))
    (d:(jac (path O ε (z,x))).det≠0) :
    (jac (path O ε (z,x))).Correct O ε z x:=by
  refine ⟨?_,?_,d⟩
  · intro v
    have hh:=(local_diff (O:=O) (ε:=ε) (z:=z) (x:=x) (fun i=>h i.castSucc)).differentiableAt one_ne_zero
    ext i
    have w:=hasFDerivAt_pi'.mp hh.hasFDerivAt i
    have e:=congrArg (fun L:Space →L[ℝ] ℝ=>L (1,v)) w.fderiv
    change fderiv ℝ (fun u=>O.sys ε u i) (z,x) (1,v)=fderiv ℝ (O.sys ε) (z,x) (1,v) i at e
    rw [← e,on_sys,move _ _ _ _ _ (h i.castSucc)]
    fin_cases i <;> rfl
  · intro v
    have g:=(Rule.smooth _ (h 2) (smooth O ε _)).differentiableAt one_ne_zero
    have e:=g.hasFDerivAt.const_mul (-ε*A.e^2/O.P.S)
    have t:O.price ε=fun u => -ε*A.e^2/O.P.S*real (path O ε u) (F 2):=by
      funext u
      exact congrArg (fun w => -ε*A.e^2/O.P.S*w) (congrFun (on_K O ε) u)
    rw [t,e.fderiv]
    change (-ε*A.e^2/O.P.S)*fderiv ℝ (fun u=>real (path O ε u) (F 2)) (z,x) (1,v)=_
    rw [move _ _ _ _ _ (h 2)]
    rfl
end AP.Route
end
end
-- PackedArc
section
namespace AP
open MT.PE MT.PE.Spin Set
variable {N k:ℕ} {A:Par N k} {O:Spin A} {p:Pt}
variable {P:Plane} {v:Fin 3 → Jt}
namespace Jt
lemma In.divJ {x y:Jt} {a b:ℝ} (h:x.In p.bas a) (g:y.In p.bas b) :
    (x.divJ y).In p.bas (a/b):=by
  rw [div_eq_mul_inv]
  exact h.mul g.inverse
end Jt
namespace Arc
def sign (b:Bool):ℝ:=if b then 1 else -1
lemma orient (b:Bool):sign b ^ 2=1:=by cases b <;> norm_num [sign]
lemma rotate (b:Bool) {x:Jt} {s:ℝ} (h:x.In p.bas s) :
    (x.spin b).In p.bas (sign b*s):=by
  cases b
  · simpa only [Jt.spin,sign,Bool.false_eq_true,↓reduceIte,neg_one_mul] using h.neg
  · simpa only [Jt.spin,sign,↓reduceIte,one_mul] using h
lemma unit_ok (p:Pt):unit.In p.bas ((1+p.z)/2):=by
  apply Jt.line_ok 37 _ _ (by decide)
  rw [Jt.axis_z]
  norm_num [Scl]
  ring
def distance (O:Spin A) (b near:Bool):ℝ:=
  if near then if b then 45/100 else 50/100
  else 514/1000-(sign b*(210/1000))*(O.P.t*O.P.M)
lemma cap (O:Spin A) (b near:Bool) :
    distance O b near≤514/1000+21/100*O.P.t*O.P.M:=by
  have nn:=mul_nonneg O.P.ht O.P.hM.le
  cases near <;> cases b <;> norm_num [distance,sign] <;> linarith
lemma bounds (O:Spin A) (b near:Bool) :
    0<distance O b near∧distance O b near≤7/10:=by
  have nn:=mul_nonneg O.P.ht O.P.hM.le
  have h:=O.P.slope
  have p:=mul_nonneg O.P.hh.le (sq_nonneg O.P.M)
  cases near <;> cases b <;> norm_num [distance,sign] <;> constructor <;> linarith
def orbit (O:Spin A) (b near:Bool):Spin.Range O (sign b):=
  ⟨orient b,distance O b near,⟨(bounds O b near).1.le,(bounds O b near).2⟩,cap O b near⟩
theorem dist_ok (b near:Bool) {j:Jt} (h:j.In p.bas (O.P.t*O.P.M)) :
    (dist b near j).In p.bas (distance O b near):=by
  cases near
  · have a:(Jt.rat 514 1000).In p.bas (514/1000):=by
      simpa using Jt.rat_ok p 514 1000 (by decide)
    have l:(Jt.rat 210 1000).In p.bas (210/1000):=by
      simpa using Jt.rat_ok p 210 1000 (by decide)
    exact a.sub ((rotate b l).mul h)
  · cases b
    · simpa [dist,distance] using Jt.rat_ok p 50 100 (by decide)
    · simpa [dist,distance] using Jt.rat_ok p 45 100 (by decide)
variable {L M s:Jt}
lemma circle_ok (b:Bool) {d:ℝ} (hd:d∈Icc (0:ℝ) (7/10))
    (l:L.In p.bas (O.P.t*O.P.M)) (m:M.In p.bas (O.P.h*O.P.M^2))
    (r:s.In p.bas (sign b*d)) :
    (circle L M s).In p.bas ((O.P.side (orient b)).Q d):=by
  let T:=O.P.side (orient b)
  have e:O.P.t*O.P.M*(sign b*d)=T.x*d:=by
    change _=sign b*O.P.t*O.P.M*d
    ring
  have f:O.P.h*O.P.M^2*(sign b*d)*(sign b*d)=T.u*d^2:=by
    change _=O.P.h*O.P.M^2*d^2
    rw [mul_assoc _ (sign b*d),← pow_two,mul_pow,orient,one_mul]
  have w:=((Jt.small_one p).sub (l.mul r)).sub ((m.mul r).mul r)
  rw [e,f] at w
  exact w.sqrt (T.rad hd).le
lemma shift_ok (b:Bool) {d:ℝ} (hd:d∈Icc (0:ℝ) (7/10))
    (l:L.In p.bas (O.P.t*O.P.M)) (m:M.In p.bas (O.P.h*O.P.M^2))
    (r:s.In p.bas (sign b*d)) :
    (shift L M s).In p.bas (sign b*(O.P.side (orient b)).Z d):=by
  let T:=O.P.side (orient b)
  have q:=circle_ok b hd l m r
  have e:((L.mul s).byNat 2).In p.bas (T.x*d/2):=by
    have a:O.P.t*O.P.M*(sign b*d)=T.x*d:=by
      change _=sign b*O.P.t*O.P.M*d
      ring
    have w:=(l.mul r).byNat 2
    rw [a] at w
    simpa using w
  rw [T.Zeta hd,← mul_div_assoc,← mul_assoc]
  exact (r.mul ((Jt.small_one p).add q)).divJ (q.mul (((Jt.small_one p).sub e).add q))
lemma step_ok {j:Jt} (g:P.given A p) (w:j.In p.bas O.W)
    (tag:O.M=Plane.width A O.W):(step P j).In p.bas O.step:=by
  have h:(Jt.rat 1 2).In p.bas (1/2):=by simpa using Jt.rat_ok p 1 2 (by decide)
  have v:=g.localV w
  have u:=(((h.mul g.1).mul (v.sqrt (Plane.shape_pos _ _).le))).mul v
  have e:O.step=(1/2)*A.e*Real.sqrt (Plane.shape A O.W)*Plane.shape A O.W:=by
    change (O.M^3/2)/A.e^2=_
    rw [tag,Plane.width,mul_pow,pow_succ (Real.sqrt _),Real.sq_sqrt (Plane.shape_pos _ _).le]
    have:=A.he
    field_simp
  rw [e]
  exact u
end Arc
end AP
end
-- PackedShift
section
namespace AP
open MT.PE MT.PE.Spin Set
variable {N k:ℕ} {A:Par N k} {O:Spin A} {p:Pt}
variable {P:Plane} {v:Fin 3 → Jt}
namespace Arc
variable (O:Spin A) (b near:Bool)
def phase (z:ℝ):=2*O.P.back (sign b) z/distance O b near-1
lemma phase_cont:Continuous (phase O b near):=by
  have u:=O.P.back_cont (sign b)
  unfold phase
  fun_prop
lemma phase_eq {d:ℝ} (hd:d∈Icc 0 (orbit O b near).r) :
    phase O b near ((orbit O b near).T.Z d)=2*d/distance O b near-1:=by
  unfold phase
  rw [show O.P.back (sign b) ((orbit O b near).T.Z d)=d from
    O.P.back_eq (orient b) ((orbit O b near).R hd)]
lemma phase_zero:phase O b near 0 = -1:=by
  have a:=phase_eq O b near (d:=0) ⟨le_rfl,(orbit O b near).bounds.1⟩
  simpa using (by rw [(orbit O b near).T.at_zero] at a;exact a :
    phase O b near 0=2*0/distance O b near-1)
lemma phase_bound {z:ℝ} (h:z∈(orbit O b near).I): |phase O b near z| ≤ 1:=by
  obtain ⟨d,hd,rfl⟩:=(orbit O b near).each h
  have u:d≤ distance O b near:=hd.2
  have v:=hd.1
  rw [phase_eq O b near hd,abs_le]
  have pos:=(bounds O b near).1
  constructor
  · linarith only [div_nonneg (show 0≤2*d by linarith) pos.le]
  · linarith only [(div_le_iff₀ pos).mpr (show 2*d≤2*distance O b near by linarith)]
def chart (p:Pt) (u:Icc 0 (orbit O b near).top):=
    p.slide (phase O b near u.val) (phase_bound O b near u.property)
end Arc
namespace Scene
open Arc
variable (g:Scene O P p v)
include g
lemma alpha (z:ℝ) (hz: |z| ≤ 1) :
    (P.alpha (v 2)).In (p.slide z hz).bas (O.P.t*O.P.M):=by
  change (P.alpha (v 2)).In (p.slide z hz).bas (A.e^2*(A.d*O.W)*O.M)
  rw [g.width]
  exact (g.given z hz).alpha (g.row z hz 2)
lemma beta (z:ℝ) (hz: |z| ≤ 1) :
    (P.beta (v 2)).In (p.slide z hz).bas (O.P.h*O.P.M^2):=by
  change (P.beta (v 2)).In (p.slide z hz).bas (A.h*O.M^2)
  rw [g.width]
  exact (g.given z hz).beta (g.row z hz 2)
variable (b near:Bool)
lemma moved {z:ℝ} (h:z∈(orbit O b near).I) :
    (w b near P v).In (p.slide (phase O b near z)
      (phase_bound O b near h)).bas (O.w (sign b) z):=by
  obtain ⟨d,hd,rfl⟩:=(orbit O b near).each h
  let z:=(orbit O b near).T.Z d
  have hz:z∈(orbit O b near).I:=(orbit O b near).covers hd
  let u:=phase O b near z
  have hu: |u| ≤ 1:=phase_bound O b near hz
  have a:=g.alpha u hu
  have m:=g.beta u hu
  have t:=g.given u hu
  have r:(pulse b near P v).In (p.slide u hu).bas (sign b*d):=by
    have e:=(rotate b (dist_ok b near a)).mul (unit_ok (p.slide u hu))
    have f:sign b*distance O b near*((1+(p.slide u hu).z)/2)=sign b*d:=by
      change sign b*distance O b near*((1+phase O b near ((orbit O b near).T.Z d))/2)=_
      rw [phase_eq O b near hd]
      have:=(bounds O b near).1
      field_simp
      <;> ring
    rw [f] at e
    exact e
  have a' : (v 2).In (p.slide u hu).bas O.W:=g.row _ _ 2
  have y:=(t.2.mul a').add ((step_ok t a' g.width).mul
    (shift_ok b ((orbit O b near).R hd) a m r))
  rw [Spin.w,mul_comm (sign b) O.step,mul_assoc]
  exact y
end Scene
end AP
end
-- PackedTravel
section
namespace AP
open MT.PE MT.PE.Spin MT.FlowRoot Rule Arc
variable {N k:ℕ} {A:Par N k} {O:Spin A} {p:Pt}
variable {P:Plane} {v:Fin 3 → Jt} {b near:Bool}
namespace Travel
variable (L:Travel)
def track (O:Spin A) (p:Pt) (z:ℝ):Coords 2:=
  fun i=>(L.approx i).along p (phase O L.side L.near z)
lemma cont (O:Spin A) (p:Pt):Continuous (L.track O p):=
  continuous_pi fun i=>((L.approx i).along_cont p).comp (phase_cont O _ _)
variable {L} (g:Scene O L.plane p L.v) {z:ℝ} (hz:z∈(orbit O L.side L.near).I)
include g hz
lemma response:Represents L.data (p.slide (phase O L.side L.near z)
    (phase_bound O L.side L.near hz)) (Chart.known A (O.w (sign L.side) z)):=
  (g.given _ _).all.rep (g.moved L.side L.near hz)
lemma entitled (i:Fin 2) :
    (L.approx i).GoodAt (p.slide (phase O L.side L.near z) (phase_bound O L.side L.near hz)).bas:=
  L.J.T.admissible (Chart.reduced false) L.data L.J.seed
    (fun i=>⟨_,response g hz i⟩) L.J.steps i
lemma relevant (i:Fin 2):(L.approx i).In
    (p.slide (phase O L.side L.near z) (phase_bound O L.side L.near hz)).bas
    (L.track O p z i):=
  (entitled g hz i).center _
lemma evaluate {x:Coords 2} (h:Inside (L.track O p z) L.J.T.r x) :
    Represents L.extra (p.slide (phase O L.side L.near z) (phase_bound O L.side L.near hz))
      (Route.path O (sign L.side) (z,x)):=
  L.J.T.wide_ok (response g hz) (relevant g hz) (inside_closed h)
omit hz in
lemma tagged (a:L.tag):Inside (L.track O p 0) L.J.T.r ![O.c,O.v]:=by
  have s:(0:ℝ)∈(orbit O L.side L.near).I:=⟨le_rfl,(orbit O _ _).top_nonneg⟩
  simp only [tag,decide_eq_true_eq] at a
  intro i
  have e:=Shift.end_ok (entitled g s i) (p.slide (-1) (by norm_num))
  have a₀:=(g.row (-1) (by norm_num) i.castSucc).sub e
  have u:=(Square.jet_le a₀ (a i).1).trans_lt (div_lt_div_of_pos_right
      (Nat.cast_lt.mpr (a i).2) Jt.scale_rpos)
  rw [track,phase_zero]
  have h:(![O.c,O.v,O.W] i.castSucc)=(![O.c,O.v] i):=by fin_cases i <;> rfl
  rw [h] at u
  exact u
omit g hz in
def tube (g:Scene O L.plane p L.v) (a:L.value):Tube (orbit O L.side L.near):=by
  simp only [value,Square.express_eq _ _ _ _ (by decide:2≤3),Bool.and_eq_true] at a
  refine ⟨L.track O p,L.J.T.r,L.cont O p,?_,tagged g a.1,?_⟩
  · intro z hz
    exact Chart.secondary_fast L.J.T O (sign L.side) z
      (g.given _ _).all (g.moved L.side L.near hz) (relevant g hz) a.2
  · intro z hz x h
    apply Route.local_diff
    intro i
    have q:=a.2
    simp only [Square.short,Bool.and_eq_true,decide_eq_true_eq] at q
    exact Rule.regular (evaluate g hz h) _ (q.1 i)
end Travel
end AP
end
-- PackedUnion
section
namespace AP
open MT.PE MT.PE.Spin MT.FlowRoot Arc
variable {N k:ℕ} {A:Par N k} {O:Spin A} {p:Pt}
namespace Bundle
variable (J:Bundle) (P:Plane)
def dual:=J.main.locked P && (J.left P).value && (J.right P).value
def Tubes (A:Par N k):=
  ∃ O:Spin A,∃ n:Bool,O.M=Plane.width A O.W ∧
    Nonempty (Tube (orbit O true n))∧Nonempty (Tube (orbit O false n))
theorem supply (s:J.main.accept P) (d:J.dual P)
    (g: ∀ z hz,P.given A (p.slide z hz)) (hn:50≤ N):Tubes A:=by
  have u:P.given A p:=g p.z p.hz
  obtain ⟨O,h,t⟩:=J.main.foundation u hn s
  simp only [dual,Bool.and_eq_true] at d
  have b:=J.main.scene g d.1.1 h t
  exact ⟨O,J.near,t,⟨Travel.tube (L:=J.left P) b d.1.2⟩,⟨Travel.tube (L:=J.right P) b d.2⟩⟩
end Bundle
namespace Rect
variable (B:Rect)
def twin (J:Option Bundle):Bool:=match J with
  | none => true
  | some L => L.dual B.plane
theorem joined {J:Option Bundle} (s:B.central J) (d:B.twin J)
    {x y:ℝ} (b:B.At x y) (m:B.maps A x y) (hn:50≤ N) (hi:Spin.inside A) :
    Bundle.Tubes A:=by
  obtain ⟨p,g⟩:=B.field b m
  cases J with
  | none => exact (B.plane.impossible (g 0 (by simp)) hi s).elim
  | some L => exact L.supply B.plane s d g hn
end Rect
namespace Tree
variable (C D:Rect → Option Bundle → Bool)
theorem pair {T:Tree} {B:Rect} (s:ok C T B) (d:ok D T B) :
    ok (fun A J=>C A J && D A J) T B:=by
  induction T generalizing B with
  | leaf j => exact Bool.and_eq_true_iff.mpr ⟨s,d⟩
  | fork l r lci rci =>
    simp only [ok,Bool.and_eq_true] at s d ⊢
    exact ⟨⟨s.1.1,lci s.1.2 d.1.2⟩,rci s.2 d.2⟩
theorem both {S T:Tree} (a:ok Rect.central S core) (b:ok Rect.central T edge)
    (c:ok Rect.twin S core) (d:ok Rect.twin T edge)
    (A:Par N k) (hn:50≤ N) (hk:277*N+2200≤1000*k) :
    Bundle.Tubes A:=by
  have h:Spin.inside A:=⟨A.height hn,A.extent hk,A.guard⟩
  rcases A.covers hn hk with ⟨p,q⟩|⟨s,hs,r,hr,hd⟩
  · obtain ⟨B,J,e,g,t⟩:=cover _ (A:=A) (pair _ _ a c) (core_at p q) ⟨rfl,rfl⟩
    obtain ⟨x,y⟩:=Bool.and_eq_true_iff.mp t
    exact B.joined x y e g hn h
  · obtain ⟨B,J,e,g,t⟩:=cover _ (A:=A) (pair _ _ b d) (edge_at hs hr) hd
    obtain ⟨x,y⟩:=Bool.and_eq_true_iff.mp t
    exact B.joined x y e g hn h
end Tree
end AP
end
-- PackedSurvey
section
namespace AP
open MT.PE MT.PE.Spin Rule
namespace Survey
variable {l:Jets} {a:Env} {p:Pt}
lemma rate_ok (h:Represents l p a) (i:Fin 3) (j:ℕ) :
    (rate l i j).In p.bas (real a (diff j (Route.F i))):=by
  rw [rate,CoreMap.diff_aux false l i i.isLt,← real_compact a (diff j (Route.F i))]
  exact certified h _
lemma det_ok (h:Represents l p a):(det l).In p.bas (Route.jac a).det:=
  ((rate_ok h 0 0).mul (rate_ok h 1 1)).sub ((rate_ok h 1 0).mul (rate_ok h 0 1))
lemma cw_ok (h:Represents l p a):(cw l).In p.bas (Route.jac a).cw:=
  (((rate_ok h 0 1).mul (rate_ok h 1 2)).sub
    ((rate_ok h 0 2).mul (rate_ok h 1 1))).divJ (det_ok h)
lemma vw_ok (h:Represents l p a):(vw l).In p.bas (Route.jac a).vw:=
  (((rate_ok h 0 2).mul (rate_ok h 1 0)).sub
    ((rate_ok h 0 0).mul (rate_ok h 1 2))).divJ (det_ok h)
lemma slope_ok (h:Represents l p a):(slope l).In p.bas (-(Route.jac a).kw):=by
  rw [Jacobian.kw,Part.apply,mul_one,add_comm,← add_assoc]
  exact (((rate_ok h 2 2).add ((rate_ok h 2 0).mul (cw_ok h))).add
    ((rate_ok h 2 1).mul (vw_ok h))).neg
lemma slack_ok (h:Represents l p a) :
    (slack l).In p.bas ((Route.jac a).slack (a 2) (a 1)):=
  ((h 1).sub ((h 2).mul (vw_ok h))).divJ (h 1).sq
variable {N k:ℕ} {A:Par N k} {O:Spin A} {ε z:ℝ} {x:Coords 2}
lemma path_eq (O:Spin A) (ε z:ℝ) (x:Coords 2) :
    Route.path O ε (z,x)=Chart.args (O.site ε z) (x 0) (x 1):=
  Chart.branch_fill _ _ _
lemma point_ok (h:Represents l p (Route.path O ε (z,x))) :
    (l 0).In p.bas (x 0)∧(l 1).In p.bas (x 1) ∧
    (l 2).In p.bas (O.w ε z):=⟨h 0,h 1,h 2⟩
lemma internal_ok (h:Represents l p (Route.path O ε (z,x))) :
    (internal l).In p.bas (O.site ε z).e.p:=by
  rw [internal,CoreMap.r1038]
  rw [path_eq] at h
  have u:=certified h (Chart.E false).p.compact
  rw [real_compact] at u
  rw [← congrArg Cell.p (Chart.read_E (O.site ε z) (x 0) (x 1))]
  exact u
lemma metric_ok (h:Represents l p (Route.path O ε (z,x))) :
    (metric l).In p.bas (O.measure ε z x):=by
  rw [metric,CoreMap.r1722]
  rw [path_eq] at h
  have u:=certified h (Chart.m false).compact
  rw [real_compact] at u
  rw [Spin.measure,← Chart.read_m]
  exact u
lemma ratio_ok (h:Represents l p (Route.path O ε (z,x))) :
    (ratio l).In p.bas (O.actual ε z x):=by
  rw [ratio,CoreMap.r1726]
  rw [path_eq] at h
  have u:=certified h (Chart.ratio false).compact
  rw [real_compact] at u
  have qw:(O.site ε z).w=O.w ε z:=by simp [Spin.site,Spot.w,Spot.δ]
  rw [actual,Spin.measure,← qw,← Chart.read_Y,← Chart.read_m]
  unfold Chart.ratio at u
  rw [radd,rone,rdiv,rsub] at u
  exact u
lemma stage (h:Represents l p (Route.path O ε (z,x))) (a:regularity l) :
    (Route.jac (Route.path O ε (z,x))).Correct O ε z x∧DifferentiableAt ℝ (O.price ε) (z,x):=by
  rw [regularity,decide_eq_true_eq] at a
  have g:=fun i=>Rule.regular h (Route.F i)
    (by have q:=a.2 i; rw [CoreMap.eval_aux false l i i.isLt] at q; exact q)
  exact ⟨Route.correct g ((det_ok h).regular a.1),Route.price_diff (g 2)⟩
end Survey
end AP
end
-- PackedReading
section
namespace AP
open MT.PE MT.PE.Spin MT.FlowRoot Rule
namespace Survey
variable {l:Jets} {p:Pt} {N k:ℕ} {A:Par N k} {O:Spin A} {ε z:ℝ}
variable {x:Coords 2} {u:ℝ} {h: |u| ≤ 1}
structure Lives (l:Jets) (p:Pt):Prop where
  metric: ∃ X,(Survey.metric l).GoodAt X
  rate: ∃ X,(slope l).GoodAt X
  a:0<(Survey.metric l).edge p false
  b:0<(Survey.metric l).edge p true
  c:0<(slope l).edge p false
  d:0<(slope l).edge p true
lemma region (g:Represents l (p.slide u h) (Route.path O ε (z,x))) (a:checked l) :
    Lives l p:=by
  simp only [checked,safe,Bool.and_eq_true] at a
  have m:=metric_ok g
  have r:=slope_ok g
  have r₀:=a.1.1.1.2
  have m₀:=a.1.1.1.1.2
  have m' : (metric l).GoodAt (p.slide u h).bas:=⟨_,m⟩
  have r' : (slope l).GoodAt (p.slide u h).bas:=⟨_,r⟩
  have h₁:=m.positive m₀
  have h₂:=r.positive r₀
  simp only [Jt.pos,decide_eq_true_eq] at r₀ m₀
  exact ⟨⟨_,m'⟩,⟨_,r'⟩,(m'.edge p false).positive a.1.2,
    h₁.trans_le (m.edge m₀.1).2,(r'.edge p false).positive a.2,
    h₂.trans_le (r.edge r₀.1).2⟩
def speed (a:Lives l p):Speed:=
  ⟨(metric l).edge p false,(metric l).edge p true,(slope l).edge p false,
    (slope l).edge p true,a.a,a.b,a.c.le,a.d.le⟩
def floor (l:Jets):=((l 0).low:ℝ)/Scl
def roof (l:Jets):=((l 1).high:ℝ)/Scl
def reach (l:Jets):=((cw l).magnitude:ℝ)/Scl
def rolloff (l:Jets):=((slack l).magnitude:ℝ)/Scl
structure Upper (l:Jets) (M:Motion O):Prop where
  c:M.c≤ floor l
  v:roof l≤ M.v
  C:reach l≤ M.C
  D:rolloff l≤ M.D
theorem reading (g:Represents l (p.slide u h) (Route.path O ε (z,x))) (a:safe l)
    (j:Lives l p) {M:Motion O} (b:Upper l M) :
    Reading O M (speed j) ε z x:=by
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at a
  obtain ⟨⟨⟨⟨⟨⟨a,b₀⟩,b₁⟩,d⟩,m⟩,w⟩,e,f⟩:=a
  obtain ⟨r,s⟩:=stage g a
  obtain ⟨c,v,_⟩:=point_ok g
  have h₀:=c.positive b₀
  have h₁:=v.positive b₁
  simp only [Jt.pos,decide_eq_true_eq] at b₀ b₁ m w
  refine ⟨h₀,h₁,(internal_ok g).positive d,b.c.trans ?_,le_trans ?_ b.v,
    (metric_ok g).edge m.1,⟨s,Route.skew_diff h₁⟩,_,r,
    (Square.jet_le (cw_ok g) e).trans b.C,?_,(slope_ok g).edge w.1⟩
  · exact (div_le_iff₀ Jt.scale_rpos).mpr (by rw [mul_comm];exact (c.bounds b₀.1).1)
  · exact (le_div_iff₀ Jt.scale_rpos).mpr (by rw [mul_comm];exact (v.bounds b₁.1).2)
  · exact (Square.jet_le (slack_ok g) f).trans b.D
end Survey
end AP
end
-- PackedPassage
section
namespace AP
open MT.PE MT.PE.Spin MT.FlowRoot Rule Arc
variable {N k:ℕ} {A:Par N k} {O:Spin A} {p:Pt}
namespace Travel
variable {L:Travel}
lemma law (a:L.certify):L.value:=(Bool.and_eq_true_iff.mp a).1
lemma rights (a:L.certify):Survey.checked L.extra:=(Bool.and_eq_true_iff.mp a).2
lemma valid (a:L.certify):Survey.safe L.extra:=by
  have q:=rights a
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp q).1).1
lemma pos (a:L.certify):0<(L.extra 1).high:=by
  have h:=valid a
  simp only [Survey.safe,Bool.and_eq_true,Jt.pos,decide_eq_true_eq] at h
  have v:=h.1.1.1.1.2.2
  exact v.trans_le ((sub_le_self _ (Int.natCast_nonneg _)).trans
    (le_add_of_nonneg_right (Int.natCast_nonneg _)))
lemma lives (g:Scene O L.plane p L.v) (a:L.certify):Survey.Lives L.extra p:=
  Survey.region (evaluate g (z:=0) ⟨le_rfl,(orbit O _ _).top_nonneg⟩
    (tagged g (Bool.and_eq_true_iff.mp (law a)).1)) (rights a)
theorem fee (g:Scene O L.plane p L.v) (a:L.certify)
    {M:Motion O} (m:Survey.Upper L.extra M) :
    ∀ d∈Set.Icc 0 (orbit O L.side L.near).r,∀ x,Inside
      ((tube g (law a)).c ((orbit O L.side L.near).T.Z d)) (tube g (law a)).r x →
      Reading O M (Survey.speed (lives g a)) (sign L.side)
        ((orbit O L.side L.near).T.Z d) x:=by
  intro d hd x h
  exact Survey.reading (evaluate g ((orbit O L.side L.near).covers hd) h)
    (valid a) (lives g a) m
end Travel
namespace Survey
variable (x y:Jets)
def motion (O:Spin A) (hp:0<(x 1).high):Motion O where
  C:=(maxC x y:ℝ)/Scl
  D:=(maxD x y:ℝ)/Scl
  c:=(minC x y:ℝ)/Scl
  v:=(maxV x y:ℝ)/Scl
  q:=Real.sqrt (1+O.P.t*O.P.M*(7/10))
  hC:=div_nonneg (by positivity) Jt.scale_rpos.le
  hD:=div_nonneg (by positivity) Jt.scale_rpos.le
  vv:=div_pos (Int.cast_pos.mpr (hp.trans_le (le_max_left _ _))) Jt.scale_rpos
  qq:=by have:=O.P.ht;have:=O.P.hM;positivity
  rad:=le_of_eq (Real.sq_sqrt (by have:=O.P.ht;have:=O.P.hM;positivity)).symm
lemma left (O:Spin A) (hp:0<(x 1).high) :
    Upper x (motion x y O hp):=
  ⟨div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_left _ _)) Jt.scale_rpos.le,
   div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_left _ _)) Jt.scale_rpos.le,
   div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) Jt.scale_rpos.le,
   div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) Jt.scale_rpos.le⟩
lemma right (O:Spin A) (hp:0<(x 1).high) :
    Upper y (motion x y O hp):=
  ⟨div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_right _ _)) Jt.scale_rpos.le,
   div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right _ _)) Jt.scale_rpos.le,
   div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) Jt.scale_rpos.le,
   div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) Jt.scale_rpos.le⟩
end Survey
end AP
end
-- PackedGate
section
namespace AP
open MT.PE MT.PE.Spin Set Rule Arc
variable {N k:ℕ} {A:Par N k} {O:Spin A}
variable {p:Pt} {L M:Jt} {x y:Jets}
namespace Gate
def border (O:Spin A) (b near:Bool):=
  if near then (42:ℝ)/100 else 1-distance O b near
lemma norm_ok (b:Bool) {d:ℝ} {j:Jt} (hd:d∈Icc (0:ℝ) (7/10))
    (l:L.In p.bas (O.P.t*O.P.M)) (m:M.In p.bas (O.P.h*O.P.M^2))
    (a:j.In p.bas d) :
    (norm b L M j).In p.bas ((O.P.side (orient b)).Z d):=by
  have e:=rotate b (shift_ok b hd l m (rotate b a))
  rw [← mul_assoc,← pow_two,orient,one_mul] at e
  exact e
lemma top_ok (b near:Bool) (l:L.In p.bas (O.P.t*O.P.M))
    (m:M.In p.bas (O.P.h*O.P.M^2)) :
    (top b near L M).In p.bas (orbit O b near).top:=
  norm_ok b (orbit O b near).bounds l m (dist_ok b near l)
lemma away_ok (b near:Bool) (l:L.In p.bas (O.P.t*O.P.M))
    (m:M.In p.bas (O.P.h*O.P.M^2)) :
    (away b near L M).In p.bas ((O.P.side (orient (!b))).Z (border O b near)):=by
  have hd:border O b near∈Icc (0:ℝ) (7/10):=by
    have h:=O.P.slope
    have p:=mul_nonneg O.P.hh.le (sq_nonneg O.P.M)
    have g:=mul_nonneg O.P.ht O.P.hM.le
    cases near <;> cases b <;> norm_num [border,distance,sign,Set.mem_Icc] <;>
      constructor <;> linarith
  apply norm_ok (!b) hd l m
  cases near
  · exact (Jt.small_one p).sub (dist_ok b false l)
  · simpa [other,border] using Jt.rat_ok p 42 100 (by decide)
namespace Bill
lemma compare (b near:Bool) (l:L.In p.bas (O.P.t*O.P.M))
    (m:M.In p.bas (O.P.h*O.P.M^2)) (i:Survey.Lives x p) (j:Survey.Lives y p)
    (a:check b near L M x y) :
    (Survey.speed j).k1*((O.P.side (orient (!b))).Z (border O b near)*(Survey.speed i).hi)^2 ≤
    (Survey.speed i).k0*((orbit O b near).top*(Survey.speed j).lo)^2:=by
  obtain ⟨_,s⟩:=i.rate
  obtain ⟨_,t⟩:=j.rate
  obtain ⟨_,u⟩:=i.metric
  obtain ⟨_,v⟩:=j.metric
  have low:=(s.edge p false).mul ((top_ok b near l m).mul (v.edge p false)).sq
  have high:=(t.edge p true).mul ((away_ok b near l m).mul (u.edge p true)).sq
  exact le_of_lt (sub_pos.mp ((low.sub high).positive a))
end Bill
lemma joins (near:Bool) {V:Jt} (v:V.In p.bas (O.M^2))
    (l:L.In p.bas (O.P.t*O.P.M)) (m:M.In p.bas (O.P.h*O.P.M^2))
    (i:Survey.Lives x p) (j:Survey.Lives y p) (a:clear near V L M x y) :
    Door (orbit O true near) (orbit O false near) (Survey.speed i) (Survey.speed j):=by
  simp only [clear,Bool.and_eq_true] at a
  have f:=Bill.compare true near l m i j a.1.2
  have g:=Bill.compare false near l m j i a.2
  cases near
  · left
    refine ⟨?_,f,g⟩
    change 1≤ distance O true false+distance O false false
    norm_num [distance,sign]
  · right
    have d:allowed V L:=by simpa using a.1.1
    simp only [allowed,Bool.and_eq_true] at d
    have l' := ((Jt.lit p 200).sub ((Jt.lit p 658).mul (v.add l))).positive d.1
    have r' := (((Jt.lit p 742).mul (v.add l)).sub (Jt.lit p 200)).positive d.2
    norm_num only [Nat.cast_ofNat] at l' r'
    exact ⟨(sub_pos.mp l').le,(sub_pos.mp r').le,rfl,rfl,f,g⟩
end Gate
end AP
end
-- PackedMotion
section
namespace AP
open MT.PE MT.PE.Spin Set Rule Arc Survey
variable {N k:ℕ} {A:Par N k} {O:Spin A}
variable {p:Pt} {P:Plane} {v:Fin 3 → Jt}
variable {x y:Jets}
namespace Scene
variable (g:Scene O P p v)
lemma int_ok (p:Pt) (a:ℤ) :
    (Jt.fixed a).In p.bas ((a:ℝ)/Scl):=
  Jt.fixed_ok p a (mul_div_cancel₀ _ Jt.scale_rpos.ne')
lemma nat_ok (p:Pt) (a:ℕ) :
    (Jt.fixed a).In p.bas ((a:ℝ)/Scl):=by simpa using int_ok p a
include g
lemma map:P.given A p:=g.given p.z p.hz
lemma root2:(v 2).In p.bas O.W:=g.row p.z p.hz 2
lemma range1:(P.alpha (v 2)).In p.bas (O.P.t*O.P.M):=g.alpha p.z p.hz
lemma range2:(P.beta (v 2)).In p.bas (O.P.h*O.P.M^2):=g.beta p.z p.hz
lemma span_ok:(span P v).In p.bas (O.M^2):=by
  rw [g.width,Plane.width_sq]
  exact g.map.1.sq.mul (g.map.localV g.root2)
lemma zsum_ok (n:Bool):(zsum n P v).In p.bas
    ((orbit O true n).top+(orbit O false n).top):=
  (Gate.top_ok true n g.range1 g.range2).add (Gate.top_ok false n g.range1 g.range2)
lemma q_ok:(q P v).In p.bas (Real.sqrt (1+O.P.t*O.P.M*(7/10))):=by
  have j:(Jt.rat 7 10).In p.bas (7/10):=by simpa using Jt.rat_ok p 7 10 (by decide)
  exact ((Jt.small_one p).add (g.range1.mul j)).sqrt (by have:=O.P.ht;have:=O.P.hM; positivity)
variable {n:Bool}
lemma c_ok (hp:0<(x 1).high) (a:(testC n P v x y).pos) :
    256*Real.sqrt (1/50)*(motion x y O hp).C*O.step*
      ((orbit O true n).top+(orbit O false n).top)≤(1-A.h)*(motion x y O hp).c:=by
  have i:(Jt.rat 1 50).In p.bas (1/50):=by simpa using Jt.rat_ok p 1 50 (by decide)
  have j:(Jt.num 256).In p.bas 256:=by simpa using Jt.lit p 256
  have u:=((Jt.small_one p).sub g.map.all.h).mul (int_ok p (minC x y))
  have w:=((((j.mul (i.sqrt (by norm_num))).mul (nat_ok p (maxC x y))).mul
    (step_ok g.map g.root2 g.width))).mul (g.zsum_ok n)
  exact (sub_pos.mp ((u.sub w).positive a)).le
lemma v_ok (hp:0<(x 1).high) (a:(testV n P v x y).pos) :
    6*O.M^2*((orbit O true n).top+(orbit O false n).top)*(motion x y O hp).D*
      (motion x y O hp).v*(motion x y O hp).q≤1-2*A.h:=by
  have i:(Jt.num 6).In p.bas 6:=by simpa using Jt.lit p 6
  have u:=(Jt.small_one p).sub ((Jt.small_two p).mul g.map.all.h)
  have w:=((((i.mul g.span_ok).mul (g.zsum_ok n)).mul (nat_ok p (maxD x y))).mul
      (int_ok p (maxV x y))).mul g.q_ok
  exact (sub_pos.mp ((u.sub w).positive a)).le
end Scene
end AP
end
-- PackedTransit
section
namespace AP
open MT.PE MT.PE.Spin Set MT.FlowRoot Arc
variable {N k:ℕ} {A:Par N k} {O:Spin A} {p:Pt}
variable {P:Plane} {v:Fin 3 → Jt}
def Readable {ε:ℝ} {B:Spin.Range O ε} (T:Tube B) (M:Motion O) (J:Speed):=
  ∀ d∈Icc 0 B.r,∀ x,Inside (T.c (B.T.Z d)) T.r x → Reading O M J ε (B.T.Z d) x
structure Transit (O:Spin A) (n:Bool) where
  X:Tube (orbit O true n)
  Y:Tube (orbit O false n)
  M:Motion O
  I:Speed
  J:Speed
  first:Readable X M I
  second:Readable Y M J
  door:Door (orbit O true n) (orbit O false n) I J
  c:256*Real.sqrt (1/50)*M.C*O.step*
    ((orbit O true n).top+(orbit O false n).top)≤(1-A.h)*M.c
  d:6*O.M^2*((orbit O true n).top+(orbit O false n).top)*M.D*M.v*M.q≤1-2*A.h
namespace Bundle
variable (J:Bundle) (P:Plane)
def transit (g:Scene O P p (J.main.broad P)) (d:J.money P) :
    Transit O J.near:=by
  simp only [money,Bool.and_eq_true] at d
  obtain ⟨⟨a,b⟩,u⟩:=d
  have hp:=Travel.pos a
  have i:=Travel.lives (L:=J.left P) g a
  have j:=Travel.lives (L:=J.right P) g b
  simp only [Scene.stable,Bool.and_eq_true] at u
  refine ⟨Travel.tube (L:=J.left P) g (Travel.law a),
    Travel.tube (L:=J.right P) g (Travel.law b),
    Survey.motion (J.left P).extra (J.right P).extra O hp,Survey.speed i,Survey.speed j,?_,?_,?_,?_,?_⟩
  · exact Travel.fee (L:=J.left P) g a (Survey.left _ _ _ _)
  · exact Travel.fee (L:=J.right P) g b (Survey.right _ _ _ _)
  · exact Gate.joins J.near g.span_ok g.range1 g.range2 i j u.1.1
  · exact g.c_ok hp u.1.2
  · exact g.v_ok hp u.2
def Charted (A:Par N k):=
  ∃ O:Spin A,∃ n:Bool,O.M=Plane.width A O.W∧Nonempty (Transit O n)
theorem ends (s:J.check P) (g: ∀ z hz,P.given A (p.slide z hz)) (hn:50≤ N) :
    Charted A:=by
  have u:P.given A p:=g p.z p.hz
  simp only [check,Bool.and_eq_true] at s
  obtain ⟨O,h,t⟩:=J.main.foundation u hn s.1.1
  exact ⟨O,J.near,t,⟨J.transit P (J.main.scene g s.1.2 h t) s.2⟩⟩
end Bundle
namespace Rect
variable (B:Rect)
theorem prepared {J:Option Bundle} (s:B.ready J)
    {x y:ℝ} (b:B.At x y) (m:B.maps A x y) (hn:50≤ N) (hi:Spin.inside A) :
    Bundle.Charted A:=by
  obtain ⟨p,g⟩:=B.field b m
  cases J with
  | none => exact (B.plane.impossible (g 0 (by simp)) hi s).elim
  | some L => exact L.ends B.plane s g hn
end Rect
namespace Tree
theorem transport {S T:Tree} (a:ok Rect.ready S core) (b:ok Rect.ready T edge)
    (A:Par N k) (hn:50≤ N) (hk:277*N+2200≤1000*k) :
    Bundle.Charted A:=by
  have h:Spin.inside A:=⟨A.height hn,A.extent hk,A.guard⟩
  rcases A.covers hn hk with ⟨p,q⟩|⟨s,hs,r,hr,hd⟩
  · obtain ⟨B,J,e,g,t⟩:=cover _ (A:=A) a (core_at p q) ⟨rfl,rfl⟩
    exact B.prepared t e g hn h
  · obtain ⟨B,J,e,g,t⟩:=cover _ (A:=A) b (edge_at hs hr) hd
    exact B.prepared t e g hn h
end Tree
end AP
end
end
section
namespace AP.M5
open MT MT.PE MT.PE.Spin MT.Pivot Arc
namespace Choice
lemma available (ξ:Pt) (b m:Bool) (i:ℕ) :
    OptionOK (select b m i) ξ:=by
  have h: ∀ a b c:ℤ,OptionOK (fixed a b c) ξ:=by
    intro a b c
    have j (d:ℤ):(Jt.fixed d).In ξ.bas ((d:ℝ)/Scl):=
      Jt.fixed_ok _ _ (mul_div_cancel₀ _ Jt.scale_rpos.ne')
    exact ⟨⟨_,_,_,j a,j b,j c⟩⟩
  unfold select
  split <;> apply h
end Choice
namespace Slice
end Slice
namespace Panel
end Panel
end AP.M5
end
section
namespace AP.M5
open MT MT.PE MT.PE.Spin MT.FlowRoot Arc Set Signed
variable {N k:ℕ} {A:Par N k} {O:Spin A} {p:Pt}
variable {L:Travel} {ε z:ℝ} {x:Coords 2}
namespace Slice
structure Valid (a:Slice) (p:Pt) (O:Spin A) (ε z:ℝ) (x:Coords 2):Prop where
  c:a.c.In p.bas (x 0)
  v:a.v.In p.bas (x 1)
  w:a.w.In p.bas (O.w ε z)
  lam:a.lam.In p.bas (O.actual ε z x)
lemma Valid.start {l:Travel} (h:Rule.Represents l.extra p (Route.path O ε (z,x))) :
    (Slice.start l).Valid p O ε z x:=by
  obtain ⟨m,n,o⟩:=Survey.point_ok h
  exact ⟨m,n,o,Survey.ratio_ok h⟩
lemma Valid.fold {a:Slice} {b:Bool} {q:Pt} (h:a.Valid p O ε z x)
    (r:Coord.z.relate b p q):(a.fold b).Valid q O ε z x:=
  ⟨Shift.split_ok r h.c,Shift.split_ok r h.v,Shift.split_ok r h.w,Shift.split_ok r h.lam⟩
lemma Valid.port {a:Slice} (h:a.Valid p O ε z x) (t:L.plane.given A p) :
    (a.port L).OK p (Signed.bas O ε z x):=
  ⟨t.1,t.2,h.v,h.w⟩
lemma price_ok (g:Scene O L.plane p L.v) (j:L.certify)
    (u:ℝ) (hu: |u| ≤ 1) (n:ℕ) (hn:n≤ Scl) :
    (price L n).In (p.slide u hu).bas ((Survey.speed (Travel.lives g j)).k1*
      (orbit O L.side L.near).T.W (distance O L.side L.near*(n/Scl:ℝ))/4):=by
  let B:=orbit O L.side L.near
  have ha:(Jt.fixed n).In (p.slide u hu).bas (n/Scl:ℝ):=
    Jt.fixed_ok _ _ (by rw [mul_div_cancel₀ _ Jt.scale_rpos.ne',Int.cast_natCast])
  have hd:distance O L.side L.near*(n/Scl:ℝ)∈Icc 0 B.r:=by
    have na:=div_nonneg (Nat.cast_nonneg (α:=ℝ) n) Jt.scale_rpos.le
    have nb:=(div_le_one Jt.scale_rpos).mpr (Nat.cast_le.mpr hn)
    exact ⟨mul_nonneg B.bounds.1 na,mul_le_of_le_one_right B.bounds.1 nb⟩
  have a:=g.alpha u hu
  have m:=g.beta u hu
  have s:=(rotate L.side (dist_ok L.side L.near a)).mul ha
  rw [mul_assoc (sign _)] at s
  have q:=circle_ok L.side (B.R hd) a m s
  have z:=rotate L.side (shift_ok L.side (B.R hd) a m s)
  rw [← mul_assoc,← sq,orient,one_mul] at z
  obtain ⟨_,r⟩:=(Travel.lives g j).rate
  have e:((Survey.slope L.extra).quickLimit true).In (p.slide u hu).bas
      (Survey.speed (Travel.lives g j)).k1:=r.edge (p.slide u hu) true
  have t:=(e.mul (z.mul (q.sq.mul q))).byNat 4
  rw [← pow_succ,Nat.cast_ofNat] at t
  exact t
end Slice
end AP.M5
end
section
namespace AP.M5.Panel
open MT MT.PE MT.PE.Spin MT.FlowRoot Arc Set Signed
variable {N k:ℕ} {A:Par N k} {O:Spin A} {p:Pt}
variable {L:Travel} {ε z:ℝ} {x:Coords 2}
def fare:Panel → ℝ → Tariff
  | see k,_ => ⟨decide (100≤ k)⟩
  | fork l r,u => if 0≤ u then fare r (2*u-1) else fare l (2*u+1)
def track (lo hi:ℕ) (u:ℝ):=
  (lo:ℝ)+(hi-lo:ℝ)*((1+u)/2)
lemma top {lo hi:ℕ} {u:ℝ} (e:lo≤ hi) (hu: |u| ≤ 1) :
    track lo hi u≤ hi:=by
  have a:(lo:ℝ)≤ hi:=Nat.cast_le.mpr e
  have b:=mul_le_of_le_one_right (sub_nonneg.mpr a)
    (show (1+u)/2≤1 by linarith [(abs_le.mp hu).2])
  unfold track
  linarith
lemma extend {lo hi mid:ℕ} (hm:2*mid=lo+hi) (u:ℝ) :
    track lo hi u=track mid hi (2*u-1) ∧
    track lo hi u=track lo mid (2*u+1):=by
  have h:2*(mid:ℝ)=(lo:ℝ)+hi:=by exact_mod_cast hm
  unfold track
  rw [show (mid:ℝ)=((lo:ℝ)+hi)/2 by linarith]
  constructor <;> ring
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem extract (R:Panel) {lo hi:ℕ} (e:lo≤ hi) {a:Slice} (h:run L R a lo hi)
    {u:ℝ} (hu: |u| ≤ 1)
    (v:a.Valid (p.slide u hu) O ε z x) :
    ∃ (V:Slice) (t:ℝ) (ht: |t| ≤ 1) (id n:ℕ),
      V.Valid (p.slide t ht) O ε z x ∧
      track lo hi u≤ n∧n≤ hi ∧
      (ticket L.side id).C=R.fare u∧V.test L id n:=by
  induction R generalizing lo hi u a with
  | see id =>
    exact ⟨a,u,hu,id,hi,v,top e hu,le_rfl,rfl,h⟩
  | fork l r il ir =>
    let mid:=(lo+hi)/2
    have hc:2*mid=lo+hi∧run L l (a.fold false) lo mid ∧
        run L r (a.fold true) mid hi:=by
      simpa only [run,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h
    have b:=hc.1
    rw [fare]
    split
    next w =>
      have hv: |2*u-1| ≤ 1:=by rw [abs_le];constructor <;> linarith [(abs_le.mp hu).2]
      have q:Coord.z.relate true (p.slide u hu) (p.slide _ hv):=by
        refine ⟨fun _ _=>rfl,?_⟩
        change u=(2*u-1+((1:ℤ):ℝ))/2
        norm_num
        <;> ring
      rw [(extend b u).1]
      exact ir (by omega) hc.2.2 hv (v.fold q)
    next w =>
      have hv: |2*u+1| ≤ 1:=by rw [abs_le];constructor <;> linarith [(abs_le.mp hu).1]
      have q:Coord.z.relate false (p.slide u hu) (p.slide _ hv):=by
        refine ⟨fun _ _=>rfl,?_⟩
        change u=(2*u+1+((-1:ℤ):ℝ))/2
        norm_num
        <;> ring
      rw [(extend b u).2]
      obtain ⟨V,t,ht,i,j,f,g,k',m,n⟩:=il (by omega) hc.2.1 hv (v.fold q)
      exact ⟨V,t,ht,i,j,f,g,le_trans k' (by omega),m,n⟩
end AP.M5.Panel
end
section
namespace AP.M5.Panel
open MT MT.PE MT.PE.Spin MT.FlowRoot Arc Set Signed
variable {N k:ℕ} {A:Par N k} {O:Spin A} {p:Pt}
variable {L:Travel}
def pay (R:Panel) (O:Spin A) (L:Travel) (d:ℝ):=
  R.fare (phase O L.side L.near ((orbit O L.side L.near).T.Z d))
lemma money {b r:Bool} {n:ℕ} {d:ℝ}
    (h:d∈Icc 0 (orbit O b r).r)
    (u:track 0 Scl (phase O b r ((orbit O b r).T.Z d))≤ n)
    (v:n≤ Scl) :
    d≤ distance O b r*(n/Scl:ℝ)∧distance O b r*(n/Scl:ℝ)≤(orbit O b r).r:=by
  have p:=(bounds O b r).1
  have q:=Jt.scale_rpos
  constructor
  · have eq:track 0 Scl (phase O b r ((orbit O b r).T.Z d)) =
        (Scl:ℝ)*(d/distance O b r):=by
      rw [track,phase_eq O b r h]
      push_cast
      ring
    rw [eq] at u
    rw [mul_comm (distance _ _ _),← div_le_iff₀ p,le_div_iff₀ q,mul_comm]
    exact u
  · exact mul_le_of_le_one_right p.le ((div_le_one q).mpr (Nat.cast_le.mpr v))
lemma enclose {q:Pt} {y:ℝ} {a:Jt} (h:a.In q.bas y) :
    (⟨a⟩:Ball).In q y:=h
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem funded (R:Panel) (g:Scene O L.plane p L.v) (j:L.certify)
    (a:R.ready L) :
    Spin.costs (Travel.tube g (Travel.law j)) (Survey.speed (Travel.lives g j))
      (R.pay O L) (tariff L.side):=by
  intro d hd z x hx law P D hp hb hc hw F G
  let E:=orbit O L.side L.near
  have h0:=Travel.evaluate (L:=L) g (E.covers hd) hx
  have t0:=Slice.Valid.start (l:=L) h0
  obtain ⟨V,t,ht,id,n,ok,u,v,h,test⟩:=R.extract (L:=L) (a:=Slice.start L) (Nat.zero_le Scl) a _ t0
  obtain ⟨a0,a1⟩:=money hd u v
  refine ⟨_,a0,a1,?_⟩
  have att:Anchor E d x P D:=⟨hd,law,hp,hb,hc,hw⟩
  have s:(ticket L.side id).accept (V.port L) ⟨V.c⟩ ⟨V.lam⟩ ⟨Slice.price L n⟩ L.side:=test
  let ξ:=p.slide t ht
  have f:(⟨V.c⟩:Ball).In ξ (x 0):=ok.c
  have u1:(⟨V.lam⟩:Ball).In ξ (O.actual (sign L.side) z x):=ok.lam
  have p1:=Slice.price_ok (L:=L) g j t ht n v
  have px:=enclose p1
  have m:=Test.result (ξ:=ξ) (l:=O.actual (sign L.side) z x) (τ:=ticket L.side id) (c:=⟨V.c⟩) (L:=⟨V.lam⟩)
    (r:=⟨Slice.price L n⟩) att (ok.port (L:=L) (g.given t ht)) f u1 px L.side
    (Choice.available ξ L.side (decide (100≤ id)) (id/10%10))
    (Choice.available ξ L.side (decide (100≤ id)) (id%10)) s
  rw [h] at m
  exact m
end AP.M5.Panel
end
section
namespace AP
open MT MT.PE MT.PE.Spin Set MT.FlowRoot Arc M5
variable {N k:ℕ} {A:Par N k} {O:Spin A} {p:Pt}
namespace Bundle
variable (J:Bundle) (P:Plane)
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem signed {l r:Panel}
    (g:Scene O P p (J.main.broad P)) (d:J.money P)
    (lt:l.ready (J.left P)) (rt:r.ready (J.right P)) :
    Nonempty (Block O):=by
  simp only [money,Bool.and_eq_true] at d
  obtain ⟨⟨a,b⟩,u⟩:=d
  have hp:=Travel.pos a
  have i:=Travel.lives (L:=J.left P) g a
  have j:=Travel.lives (L:=J.right P) g b
  simp only [Scene.stable,Bool.and_eq_true] at u
  refine ⟨⟨orbit O true J.near,orbit O false J.near,Survey.speed i,Survey.speed j,
    Survey.motion (J.left P).extra (J.right P).extra O hp,
    ⟨Travel.tube (L:=J.left P) g (Travel.law a),l.pay O (J.left P),?_,?_⟩,
    ⟨Travel.tube (L:=J.right P) g (Travel.law b),r.pay O (J.right P),?_,?_⟩,
    ?_,?_,?_⟩⟩
  · exact Travel.fee (L:=J.left P) g a (Survey.left _ _ _ _)
  · exact l.funded (L:=J.left P) g a lt
  · exact Travel.fee (L:=J.right P) g b (Survey.right _ _ _ _)
  · exact r.funded (L:=J.right P) g b rt
  · exact Gate.joins J.near g.span_ok g.range1 g.range2 i j u.1.1
  · exact g.c_ok hp u.1.2
  · exact g.v_ok hp u.2
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem completed {l r:Panel} (s:J.check P)
    (g: ∀ z hz,P.given A (p.slide z hz)) (hn:50≤ N)
    (lt:l.ready (J.left P)) (rt:r.ready (J.right P)) :
    Spin.Pass A:=by
  have u:P.given A p:=g p.z p.hz
  simp only [check,Bool.and_eq_true] at s
  refine ⟨J.main.stamped u hn s.1.1,?_⟩
  intro O h t
  exact J.signed P (J.main.scene g s.1.2 h t) s.2 lt rt
end Bundle
namespace Rect
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
def Proven (B:Rect):=
  ∀ {N k:ℕ} (A:Par N k),50≤ N → Spin.inside A →
    ∀ {x y:ℝ},B.At x y → B.maps A x y → Spin.Pass A
variable {B:Rect}
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
lemma avoid (h:Tree.ok Rect.ready (Tree.leaf none) B):B.Proven:=by
  intro N k A hn hi x y b m
  obtain ⟨p,e⟩:=B.field b m
  exact (B.plane.impossible (e 0 (by norm_num)) hi h).elim
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem buy {Q:Tree} (h:Tree.ok Rect.ready Q B) {l r:Panel}
    (u:Panel.filled l r Q B):B.Proven:=by
  cases Q with
  | fork => simp [Panel.filled] at u
  | leaf q =>
    cases q with
    | none => exact avoid h
    | some J =>
      intro N k A hn _ x y b m
      obtain ⟨p,e⟩:=B.field b m
      simp only [Panel.filled,Bool.and_eq_true] at u
      exact J.completed B.plane h e hn u.1 u.2
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
lemma merge (B:Rect) (h:B.splits)
    (l:(B.select false).Proven) (r:(B.select true).Proven):B.Proven:=by
  intro N k A hn hi x y b m
  rcases B.select_at b h with q|q
  · exact l A hn hi q (B.select_map _ m)
  · exact r A hn hi q (B.select_map _ m)
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
lemma standard (h:Tree.core.Proven):Spin.Standard:=by
  intro N k A hn hi a b
  exact h A hn hi (Tree.core_at a b) ⟨rfl,rfl⟩
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
lemma strip (h:Tree.edge.Proven):Spin.Strip:=by
  intro N k A hn hi s hs r hr m
  exact h A hn hi (Tree.edge_at hs hr) m
end Rect
end AP
end
section
namespace AP.Rect
open MT.PE
variable {N k:ℕ} (B:Rect)
def Relevant (L:ℕ):=
  ∀ {N k:ℕ} (A:Par N k),L≤ N → Spin.inside A →
    ∀ {x y:ℝ},B.At x y → B.maps A x y →
      (B.tail=true → 3/8<A.e) → Spin.Pass A
theorem older {B:Rect} {L:ℕ} (h:B.Proven) (hl:50≤ L):B.Relevant L:=
  fun A hn hi _ _ b m _=>h A (hl.trans hn) hi b m
theorem split {L:ℕ} (h:B.splits) (l:(B.select false).Relevant L)
    (r:(B.select true).Relevant L):B.Relevant L:=by
  intro N k A hn hi x y b m e
  have et (j:Bool):(B.select j).tail=B.tail:=by
    unfold select
    split <;> rfl
  rcases B.select_at b h with q|q
  · exact l A hn hi q (B.select_map _ m) (by rw [et];exact e)
  · exact r A hn hi q (B.select_map _ m) (by rw [et];exact e)
lemma obstruction {L:ℕ} {A:Par N k} (hL:L≤ N) (hN:50≤ N)
    (hK:277*N+2200≤1000*k) (x:Tree.core.Relevant L) (y:Tree.edge.Relevant L) :
    Spin.Pass A:=by
  have h:Spin.inside A:=⟨A.height hN,A.extent hK,A.guard⟩
  rcases le_or_gt A.e (3/8) with g|g
  · exact x A hL h (Tree.core_at ⟨A.he.le,g⟩ A.vertical) ⟨rfl,rfl⟩ (by simp [Tree.core])
  rcases A.covers hN hK with ⟨z,_⟩|⟨a,ha,b,hb,hd⟩
  · exact (not_lt.mpr z.2 g).elim
  · exact y A hL h (Tree.edge_at ha hb) hd (fun _=>g)
def capOK (m:ℕ):Bool:=
  let D:=(Scl:ℤ)
  if B.tail then decide (71*D≤100*(B.m-B.r)∨50*D<(B.n-B.s)*(m+1))
  else decide (0≤ B.m-B.r∧0≤ B.n+B.s∧B.n+B.s≤ D ∧
    D^4<(m+1)*(B.m-B.r)^2*(D^2-(B.n+B.s)^2))
private lemma geo {x y:ℝ} (A:Par N k) (u:A.boundary x y) :
    A.e*A.d=223/500-22*A.h/5-x/10∧y=50*A.h:=by
  obtain ⟨h,_,d⟩:=u
  constructor
  · rw [d,mul_div_cancel₀ _ A.he.ne',h]
  · linarith only [h]
private lemma low {z:ℝ} {p q:ℤ} (h:Inside p q z) :
    (p:ℝ)-q≤ Scl*z:=by linarith only [(abs_le.mp h.2).1]
private lemma hi {z:ℝ} {p q:ℤ} (h:Inside p q z) :
    (Scl:ℝ)*z≤(p:ℝ)+q:=by linarith only [(abs_le.mp h.2).2]
set_option maxHeartbeats 900000 in
lemma capped (A:Par N k) {m:ℕ} (c:B.capOK m=true)
    {x y:ℝ} (b:B.At x y) (p:B.maps A x y)
    (e:B.tail=true → 3/8<A.e):N≤ m:=by
  by_contra! h
  have i:((m:ℝ)+1)*A.h≤1:=by
    refine le_trans ?_ A.nh.le
    apply mul_le_mul_of_nonneg_right _ A.hh.le
    exact_mod_cast Nat.succ_le_of_lt h
  have sc:(0:ℝ)<Scl:=by norm_num [Scl]
  by_cases tail:B.tail=true
  · simp only [capOK,maps,tail,if_true,decide_eq_true_eq] at c p
    obtain ⟨d,Y⟩:=geo A p
    rcases c with c|c
    · have cm:71*(Scl:ℝ)≤100*((B.m:ℝ)-B.r):=by exact_mod_cast c
      have xl:71/100≤ x:=by
        apply le_of_mul_le_mul_left _ sc
        linarith only [cm,low b.1]
      have d0:=A.positive_bias
      have dx:0≤ A.e*A.d:=le_trans (by linarith only [A.hh]) d0
      have dx' : A.e*A.d+22*A.h/5≤3/8:=by linarith only [d,xl]
      have dg:=mul_le_mul_of_nonneg_right dx' (by linarith only [dx]:0≤ A.e*A.d+3/8)
      have dh:=mul_nonneg A.hh.le dx
      nlinarith only [A.square,A.hh,dh,dg,e tail]
    · have cm:50*(Scl:ℝ)<((B.n:ℝ)-B.s)*(m+1):=by exact_mod_cast c
      have v:=mul_le_mul_of_nonneg_right (low b.2) (by positivity:(0:ℝ)≤ m+1)
      rw [Y] at v
      linarith only [cm,v,mul_le_mul_of_nonneg_left i sc.le]
  · simp only [capOK,maps,if_neg tail,decide_eq_true_eq] at c p
    rcases p with ⟨rfl,rfl⟩
    have l:0≤(B.m:ℝ)-B.r:=by exact_mod_cast c.1
    have z:(B.n:ℝ)+B.s≤ Scl:=by exact_mod_cast c.2.2.1
    have zp:0≤(B.n:ℝ)+B.s:=by exact_mod_cast c.2.1
    have q:(Scl:ℝ)^4<((m:ℝ)+1)*((B.m:ℝ)-B.r)^2*
        ((Scl:ℝ)^2-((B.n:ℝ)+B.s)^2):=by exact_mod_cast c.2.2.2
    have g:(0:ℝ)≤(Scl:ℝ)^2-((B.n:ℝ)+B.s)^2:=
      sub_nonneg.mpr (pow_le_pow_left₀ zp z 2)
    have sd:=mul_nonneg sc.le A.vertical.1
    have yy:=sub_le_sub_left (pow_le_pow_left₀ sd (hi b.2) 2) ((Scl:ℝ)^2)
    exact (not_lt.mpr (calc
        ((m:ℝ)+1)*((B.m:ℝ)-B.r)^2*((Scl:ℝ)^2-((B.n:ℝ)+B.s)^2)
            ≤ ((m:ℝ)+1)*(Scl*A.e)^2*((Scl:ℝ)^2-(Scl*A.d)^2):=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l (low b.1) 2)
            (by positivity)) yy g (by positivity)
        _=((m:ℝ)+1)*A.h*(Scl:ℝ)^4:=by rw [A.Scl];ring
        _≤(Scl:ℝ)^4:=mul_le_of_le_one_left (by positivity) i)) q
end AP.Rect
namespace AP.Rect
open MT.PE
variable {N k:ℕ} (B:Rect)
def fitsNK (N k:ℕ):Bool:=
  let n:ℤ:=N
  let t:ℤ:=n-2*k
  let s:ℤ:=Scl
  if B.tail then
    decide (9*n^2<64*(n+t^2) ∧
      (B.m-B.r)*(50*n)≤ s*(223*n-500*t-2200) ∧
      s*(223*n-500*t-2200)≤(B.m+B.r)*(50*n) ∧
      (B.n-B.s)*n≤50*s∧50*s≤(B.n+B.s)*n)
  else
    decide ((B.m-B.r)^2*n^2≤ s^2*(n+t^2) ∧
      s^2*(n+t^2)≤(B.m+B.r)^2*n^2 ∧
      (B.n-B.s)^2*(n+t^2)≤ s^2*t^2 ∧
      s^2*t^2≤(B.n+B.s)^2*(n+t^2))
lemma normed (A:Par N k) :
    A.e*A.d*N=(N:ℝ)-2*k ∧
    A.e^2*N^2=(N:ℝ)+((N:ℝ)-2*k)^2 ∧
    A.d^2*((N:ℝ)+((N:ℝ)-2*k)^2)=((N:ℝ)-2*k)^2:=by
  have x:A.e*A.d*N=(N:ℝ)-2*k:=by rw [A.bias];linear_combination -2*(k:ℝ)*A.nh
  have y:A.e^2*N^2=(N:ℝ)+((N:ℝ)-2*k)^2:=by
    rw [← x]
    linear_combination (N:ℝ)^2*A.square+(N:ℝ)*A.nh
  refine ⟨x,y,?_⟩
  rw [← y,← x]
  ring
private lemma span {m r:ℤ} {z t a:ℝ} (h:Inside m r z)
    (h0:0≤ m-r) (ht:0≤ t) (e:z^2*t=a) :
    ((m:ℝ)-r)^2*t≤(Scl:ℝ)^2*a∧(Scl:ℝ)^2*a≤((m:ℝ)+r)^2*t:=by
  obtain ⟨l,u⟩:=abs_le.mp h.2
  have zl:0≤(m:ℝ)-r:=by exact_mod_cast h0
  have lo:(m:ℝ)-r≤ Scl*z:=by linarith
  have hi:(Scl:ℝ)*z≤(m:ℝ)+r:=by linarith
  rw [← e,← mul_assoc,← mul_pow]
  exact ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zl lo 2) ht,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zl.trans lo) hi 2) ht⟩
set_option maxHeartbeats 1100000 in
lemma tested (A:Par N k) (h₀:0≤ B.m-B.r) (h₁:0≤ B.n-B.s)
    {x y:ℝ} (b:B.At x y) (p:B.maps A x y)
    (e:B.tail=true → 3/8<A.e):B.fitsNK N k=true:=by
  obtain ⟨xx,yy,zz⟩:=normed A
  by_cases tail:B.tail=true
  · simp only [fitsNK,maps,tail,if_true,decide_eq_true_eq] at p ⊢
    obtain ⟨hh,_,d⟩:=p
    have de:A.e*A.d=223/500-22*A.h/5-x/10:=by rw [d,mul_div_cancel₀ _ A.he.ne',hh]
    have ex:x*(50*N:ℝ)=223*N-500*((N:ℝ)-2*k)-2200:=by
      linear_combination -500*xx+500*(N:ℝ)*de-2200*A.nh
    have ey:y*(N:ℝ)=50:=by
      have yn:=A.nh
      rw [hh] at yn
      linear_combination 50*yn
    have hn:(0:ℝ)<N:=by exact_mod_cast (show 0<N by have:=A.hn;omega)
    have lt:9*(N:ℝ)^2<64*((N:ℝ)+((N:ℝ)-2*k)^2):=by
      rw [← yy]
      have hu:=pow_lt_pow_left₀ (e tail) (by norm_num:0≤(3:ℝ)/8) (by decide:2≠0)
      linarith only [mul_lt_mul_of_pos_right hu (pow_pos hn 2)]
    have xl:=mul_le_mul_of_nonneg_right (abs_le.mp b.1.2).1 (by positivity:(0:ℝ)≤50*N)
    have xh:=mul_le_mul_of_nonneg_right (abs_le.mp b.1.2).2 (by positivity:(0:ℝ)≤50*N)
    have yl:=mul_le_mul_of_nonneg_right (abs_le.mp b.2.2).1 hn.le
    have yh:=mul_le_mul_of_nonneg_right (abs_le.mp b.2.2).2 hn.le
    have X:=congrArg (fun a:ℝ=>(Scl:ℝ)*a) ex
    have Y:=congrArg (fun a:ℝ=>(Scl:ℝ)*a) ey
    have l:((B.m:ℝ)-B.r)*(50*N)≤ Scl*(223*N-500*((N:ℝ)-2*k)-2200):=by
      linarith only [xl,X]
    have u:(Scl:ℝ)*(223*N-500*((N:ℝ)-2*k)-2200)≤((B.m:ℝ)+B.r)*(50*N):=by
      linarith only [xh,X]
    have v:((B.n:ℝ)-B.s)*N≤50*Scl:=by linarith only [yl,Y]
    have w:50*(Scl:ℝ)≤((B.n:ℝ)+B.s)*N:=by linarith only [yh,Y]
    exact_mod_cast And.intro lt (And.intro l (And.intro u (And.intro v w)))
  · simp only [fitsNK,maps,if_neg tail,decide_eq_true_eq] at p ⊢
    rcases p with ⟨rfl,rfl⟩
    have t:=span b.1 h₀ (by positivity) yy
    have u:=span b.2 h₁ (by positivity) zz
    exact_mod_cast And.intro t.1 (And.intro t.2 u)
end AP.Rect
namespace AP.Rect
open MT.PE
variable (B:Rect)
def misses (L m:ℕ):Bool:=
  B.capOK m && decide (0≤ B.m-B.r∧0≤ B.n-B.s) &&
    (List.range (m+1-L)).all (fun i =>
      let n:=L+i
      (List.range (n/2+1)).all fun k =>
        if 4≤ k∧2*k+2≤ n∧277*n+2200≤1000*k then !B.fitsNK n k else true)
lemma dead {L m:ℕ} (ok:B.misses L m=true):B.Relevant L:=by
  intro N k A hn hi x y a b e
  simp only [misses,Bool.and_eq_true,decide_eq_true_eq] at ok
  have c:=B.capped A ok.1.1 a b e
  have f:=B.tested A ok.1.2.1 ok.1.2.2 a b e
  have nle:2*k+2≤ N:=A.hn
  have hk:277*N+2200≤1000*k:=by
    have t:=mul_le_mul_of_nonneg_left hi.2.1 (Nat.cast_nonneg (α:=ℝ) N)
    have:(277:ℝ)*N+2200≤1000*k:=by
      rw [A.bias] at t
      linear_combination 500*t+(1000*(k:ℝ)-2200)*A.nh
    exact_mod_cast this
  have z:=List.all_eq_true.mp ok.2 (N-L) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hn] at z
  have v:=List.all_eq_true.mp z k (List.mem_range.mpr (by omega))
  rw [if_pos ⟨A.hk,nle,hk⟩,f] at v
  contradiction
end AP.Rect
end
section
namespace AP.Live
open MT.PE Replay
variable {L:ℕ} {B:Rect}
private lemma fork (x:(B.select false).Relevant L) (y:(B.select true).Relevant L)
    (p:B.splits:=by decide):B.Relevant L:=B.split p x y
private lemma skip (m:ℕ) (p:B.misses L m=true:=by decide +kernel) :
    B.Relevant L:=B.dead p
private lemma atC {v:ℕ} (p:AP.Replay.paid v):(AP.Replay.box v).Relevant 50:=by
  simp only [AP.Replay.paid,Bool.and_eq_true] at p
  exact Rect.older (Rect.buy (B:=AP.Replay.box v) (Q:=.leaf (some (AP.Replay.model v))) p.1 p.2) (by decide)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 30000 in
theorem cover50
    {N k:ℕ} (A:Par N k) (hn:50≤ N)
    (hk:277*N+2200≤1000*k):Spin.Pass A:=by
  have g:Tree.core.Relevant 50:=(fork (fork (fork (fork (fork (atC c5.down) (skip 115)) (fork (atC c8.down) (fork (fork (fork (skip 116) (fork (atC c14.down) (skip 75))) (skip 52)) (fork (fork (fork (atC c20.down) (skip 76)) (atC c22.down)) (skip 53))))) (skip 30)) (fork (fork (fork (atC c28.down) (fork (fork (atC c31.down) (fork (fork (fork (fork (fork (skip 54) (fork (atC c39.down) (skip 50))) (skip 46)) (fork (fork (fork (atC c45.down) (fork (skip 50) (fork (fork (skip 50) (fork (atC c54.down) (skip 49))) (skip 48)))) (skip 54)) (skip 46))) (skip 40)) (skip 56))) (fork (atC c100.down) (fork (skip 57) (fork (fork (skip 58) (fork (atC c117.down) (skip 50))) (skip 43)))))) (fork (atC c123.down) (fork (fork (atC c126.down) (fork (fork (atC c129.down) (skip 44)) (skip 62))) (fork (atC c135.down) (fork (fork (atC c138.down) (skip 47)) (atC c140.down)))))) (skip 37))) (fork (fork (fork (fork (atC c152.down) (fork (fork (atC c155.down) (atC c156.down)) (fork (atC c158.down) (atC c159.down)))) (fork (atC c161.down) (fork (fork (atC c164.down) (atC c165.down)) (fork (atC c167.down) (atC c168.down))))) (fork (skip 46) (fork (fork (skip 53) (fork (fork (atC c192.down) (atC c193.down)) (skip 41))) (skip 28)))) (fork (fork (fork (atC c199.down) (fork (fork (atC c202.down) (atC c203.down)) (fork (atC c205.down) (atC c206.down)))) (fork (atC c208.down) (fork (fork (atC c211.down) (atC c212.down)) (fork (atC c214.down) (atC c215.down))))) (fork (fork (fork (fork (atC c220.down) (fork (skip 46) (fork (atC c224.down) (skip 44)))) (fork (atC c227.down) (fork (fork (atC c230.down) (skip 52)) (atC c232.down)))) (skip 53)) (fork (fork (fork (atC c245.down) (fork (atC c247.down) (atC c248.down))) (fork (atC c250.down) (fork (atC c252.down) (atC c253.down)))) (fork (fork (fork (fork (atC c258.down) (atC c259.down)) (fork (atC c261.down) (atC c262.down))) (fork (skip 51) (fork (fork (atC c273.down) (atC c274.down)) (fork (skip 53) (fork (atC c288.down) (fork (fork (skip 55) (atC c292.down)) (atC c293.down))))))) (fork (fork (fork (atC c297.down) (atC c298.down)) (fork (atC c300.down) (atC c301.down))) (fork (fork (atC c304.down) (fork (atC c306.down) (atC c307.down))) (fork (atC c309.down) (fork (atC c311.down) (atC c312.down)))))))))))
  have t:Tree.edge.Relevant 50:=(fork (fork (fork (fork (fork (fork (atC c319.down) (atC c320.down)) (fork (atC c322.down) (atC c323.down))) (fork (fork (atC c326.down) (atC c327.down)) (fork (atC c329.down) (atC c330.down)))) (fork (fork (atC c333.down) (atC c334.down)) (fork (atC c336.down) (atC c337.down)))) (fork (fork (fork (fork (fork (atC c343.down) (atC c344.down)) (fork (atC c346.down) (atC c347.down))) (fork (atC c349.down) (fork (atC c351.down) (atC c352.down)))) (fork (fork (fork (fork (atC c357.down) (atC c358.down)) (atC c359.down)) (fork (fork (atC c362.down) (fork (skip 53) (atC c365.down))) (atC c366.down))) (fork (fork (atC c369.down) (atC c370.down)) (skip 57)))) (fork (fork (atC c376.down) (skip 100)) (skip 66)))) (fork (fork (fork (fork (atC c387.down) (atC c388.down)) (fork (atC c390.down) (skip 200))) (skip 0)) (skip 100)))
  exact Rect.obstruction hn (by omega) hk g t
end AP.Live
end

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5600000 in
theorem OMA.solution:OMA.R_mo_506044_R3_H1_R2_H2_R2.H4:=by
  intro n k hk hn hN hb
  have fam:=PriceInput.result (AP.Live.cover50 (MT.PE.Par.actual hk hn) hN hb)
  obtain ⟨o,u,v,F,G,ho,hu,hv,hu',hv',gate,deal⟩:=fam
  have sel: ∃ s:ℕ,∃ x∈Set.Icc 0 u,∃ y∈Set.Icc 0 v,
      (s:ℝ)≤ o-x∧o+y≤(s:ℝ)+1 ∧
       ((o-x=s∧G y≤ F x)∨(o+y=(s:ℝ)+1∧F x≤ G y)):=by
    rcases gate with ⟨w,lo,hi⟩|⟨j,t,hj,hj',l,r,lt,rt,lo,hi⟩
    · let s:=⌊o⌋₊
      let a:=o-(s:ℝ)
      let b:=(s:ℝ)+1-o
      have ha:0≤ a:=sub_nonneg.mpr (Nat.floor_le ho)
      have hb:0≤ b:=sub_nonneg.mpr (Nat.lt_floor_add_one o).le
      have eq:a+b=1:=by dsimp [a,b];ring
      by_cases x:a≤ u
      · by_cases y:b≤ v
        · refine ⟨s,a,⟨ha,x⟩,b,⟨hb,y⟩,?_,?_,?_⟩
          · dsimp [a]; linarith
          · dsimp [b]; linarith
          · rcases le_total (G b) (F a) with p|p
            · exact Or.inl ⟨by dsimp [a];ring,p⟩
            · exact Or.inr ⟨by dsimp [b];ring,p⟩
        · exact ⟨s,a,⟨ha,x⟩,v,⟨hv,le_rfl⟩,by dsimp [a];linarith,by dsimp [b] at y; linarith,
            Or.inl ⟨by dsimp [a];ring,lo a ⟨ha,by linarith⟩⟩⟩
      · exact ⟨s,u,⟨hu,le_rfl⟩,b,⟨hb,by linarith⟩,by dsimp [a] at x;linarith,
          by dsimp [b];linarith,Or.inr ⟨by dsimp [b];ring,hi b ⟨hb,by linarith⟩⟩⟩
    · obtain ⟨p,q⟩:=abs_le.mp hj'
      rcases le_total (j:ℝ) o with g|g
      · exact ⟨j,o-j,⟨sub_nonneg.mpr g,q.trans l⟩,v,⟨hv,le_rfl⟩,by linarith,by linarith,
          Or.inl ⟨by ring,lo _ ⟨sub_nonneg.mpr g,q⟩⟩⟩
      · have js:((j-1:ℕ):ℝ)=j-1:=by rw [Nat.cast_sub hj,Nat.cast_one]
        exact ⟨j-1,u,⟨hu,le_rfl⟩,j-o,⟨sub_nonneg.mpr g,by linarith⟩,
          by rw [js];linarith,by rw [js];linarith,Or.inr ⟨by rw [js];ring,
          hi _ ⟨sub_nonneg.mpr g,by linarith⟩⟩⟩
  obtain ⟨s,x,hx,y,hy,low,high,selected⟩:=sel
  obtain ⟨a,b,h₀,b₀,p,c,l,w,Q,H,B,Z,C,U,W,R,sa,sA,ca,cA,hQ,hR,gh,gw,pa,pb⟩:=deal x hx y hy
  refine ⟨s,a,b,h₀,b₀,o-x,p,c,l,w,F x,Q,H,B,o+y,Z,C,U,W,G y,R,
    ca,cA,low,high,?_,hQ,hR,gh,gw,pa,pb⟩
  rcases selected with ⟨x,hx⟩|⟨y,hy⟩
  · rw [x] at sa
    have hs:3<s:=by exact_mod_cast sa
    exact Or.inl ⟨x,hs,hx⟩
  · rw [y] at sA
    have hs:(3:ℝ)<((s+1:ℕ):ℝ):=by simpa using sA
    exact Or.inr ⟨y,by exact_mod_cast hs,hy⟩
end
