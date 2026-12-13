import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
The mixed terms in a product of two or more positive dyadic
expansions force a quantitative bound even when the constant
term cancels exactly. After one root has been restored its
full multiplicative order prevents any further cancellation.
The sorted-cut estimate and the ordinary-root factorization
use the corresponding arguments from our earlier 257 proofs.
-/
namespace Clip257
open Finset

theorem packed {α : Type*} (s : Finset α) (f : α → ℕ) (B : ℕ)
    (step : ∀ x ∈ s, f x ≤ B + ∑ y ∈ s with f y < f x, f y) :
    B + ∑ y ∈ s, f y ≤ B * 2^s.card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨a,ha,top⟩ := s.exists_max_image f h
    have sub (x : α) (hx : x ∈ s) :
        (s.filter fun y => f y < f x) ⊆ s.erase a := by
      intro y hy
      obtain ⟨mem,lt⟩ := mem_filter.mp hy
      exact mem_erase.mpr ⟨fun eq => (lt.trans_le (top x hx)).ne (congrArg f eq),mem⟩
    have old : B + ∑ y ∈ s.erase a, f y ≤ B * 2^(s.erase a).card := by
      apply ih _ (erase_ssubset ha)
      intro x hx
      have m := (mem_erase.mp hx).2
      have e : (s.erase a).filter (fun y => f y < f x) = s.filter (fun y => f y < f x) := by
        ext y
        exact ⟨fun q => mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp q).1).2,(mem_filter.mp q).2⟩,
          fun q => mem_filter.mpr ⟨sub x m q,(mem_filter.mp q).2⟩⟩
      rw [e]
      exact step x m
    have extra := (step a ha).trans (Nat.add_le_add_left
      (sum_le_sum_of_subset_of_nonneg (sub a ha) (fun _ _ _ => Nat.zero_le _)) B)
    have ce : s.card = (s.erase a).card + 1 := by
      rw [card_erase_of_mem ha]
      have e := card_pos.mpr h
      omega
    rw [ce,pow_succ,←mul_assoc,←sum_erase_add _ _ ha]
    omega

end Clip257

namespace RigidPeriod
lemma mod_order {a k : ℕ} : a ∣ 2^k - 1 ↔ orderOf (2 : ZMod a) ∣ k := by
  have pos : 1 ≤ (2:ℕ)^k := Nat.one_le_pow _ _ (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub pos, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one, sub_eq_zero, orderOf_dvd_iff_pow_eq_one]

end RigidPeriod

/- Positive mixed terms prevent an exact low-product identity from hiding every scale. -/
namespace RootMix
open Finset

variable {R : Finset ℕ} {a k u : ℕ → ℕ} {N : ℕ}

theorem remainder (pa : ∀ z∈R, 0< a z) (pk : ∀ z∈R, 0< k z)
    (lo : ∀ z∈R, N≤ u z) :
    ∃ e : ℕ,
      (∏ z∈R,(a z+2^(u z)*k z)) = 2^(∑ z∈R,u z)*(∏ z∈R,k z)+e ∧
      2^N*e+2^(∑ z∈R,u z)*(∏ z∈R,k z) ≤ 2^(∑ z∈R,u z)*(∏ z∈R,(a z+k z)) ∧
      (R.Nonempty → (∏ z∈R,a z) ≤ e) ∧
      (2≤ R.card → (∏ z∈R,a z) < e) := by
  induction R using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp,by simp,by simp⟩
  | insert x s hx ih =>
    have pa' (z) (hz:z∈s) := pa z (mem_insert_of_mem hz)
    have pk' (z) (hz:z∈s) := pk z (mem_insert_of_mem hz)
    obtain ⟨e,id,up,lower,_⟩ := ih pa' pk' (fun z hz => lo z (mem_insert_of_mem hz))
    let P := ∏ z∈s,(a z+2^(u z)*k z)
    let B := ∏ z∈s,(a z+k z)
    let K := ∏ z∈s,k z
    let T := (2:ℕ)^(∑ z∈s,u z)
    have eq : P=T*K+e := id
    have bound : 2^N*e+T*K ≤ T*B := up
    have cap : P ≤ T*B := by
      have h : e ≤ 2^N*e := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    have pkx := pk x (mem_insert_self ..)
    have loX := Nat.pow_le_pow_right (by decide : 0<2) (lo x (mem_insert_self ..))
    have plain : (∏ z∈s,a z) ≤ P :=
      prod_le_prod (by intros;omega) (fun _ _ => Nat.le_add_right ..)
    refine ⟨a x*P+2^(u x)*k x*e,?_,?_,?_,?_⟩
    · rw [prod_insert hx,sum_insert hx,prod_insert hx,pow_add]
      change (a x+2^(u x)*k x)*P = 2^(u x)*T*(k x*K)+(a x*P+2^(u x)*k x*e)
      rw [eq]
      ring
    · rw [sum_insert hx,prod_insert hx,prod_insert hx,pow_add]
      change 2^N*(a x*P+2^(u x)*k x*e) + 2^(u x)*T*(k x*K) ≤
        2^(u x)*T*((a x+k x)*B)
      calc
        _ = 2^N*a x*P + 2^(u x)*k x*(2^N*e+T*K) := by ring
        _ ≤ 2^(u x)*a x*(T*B) + 2^(u x)*k x*(T*B) :=
          Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_right _ loX) cap)
            (Nat.mul_le_mul_left _ bound)
        _ = _ := by ring
    · intro _
      rw [prod_insert hx]
      exact (Nat.mul_le_mul_left _ plain).trans (Nat.le_add_right ..)
    · intro length
      rw [prod_insert hx]
      rw [card_insert_of_notMem hx] at length
      have pos : 0< e := (prod_pos pa').trans_le (lower (card_pos.mp (by omega)))
      exact (Nat.mul_le_mul_left _ plain).trans_lt (Nat.lt_add_of_pos_right (by positivity))

theorem matched {D : ℕ} {b : ℕ → ℕ} (length : 2≤ R.card)
    (pa : ∀ z∈R, 0< a z) (pk : ∀ z∈R, 0< k z) (lo : ∀ z∈R, N≤ u z)
    (cap : (∑ z∈R,u z)≤ D)
    (main : 257*(∏ z∈R,(a z+2^(u z)*k z)) = (2^D+1)*(∏ z∈R,b z))
    (same : 257*(∏ z∈R,a z) = ∏ z∈R,b z) :
    2^N ≤ 257*(∏ z∈R,(a z+k z)) := by
  obtain ⟨e,id,up,_,big⟩ := remainder pa pk lo
  let T := (2:ℕ)^(∑ z∈R,u z)
  let K := ∏ z∈R,k z
  let B := ∏ z∈R,b z
  have be : 257*e > B := by rw [show B=257*(∏ z∈R,a z) from same.symm]; exact Nat.mul_lt_mul_of_pos_left (big length) (by decide)
  rw [id,add_mul,one_mul,Nat.mul_add] at main
  have eq : 257*(T*K)+257*e=2^D*B+B := main
  have part : T ∣ 257*e-B := by
    rw [show 257*e-B=2^D*B-257*(T*K) by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow _ cap) _)
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have le : T≤257*e := (Nat.le_of_dvd (by omega) part).trans (Nat.sub_le _ _)
  have pos : 0< T := by dsimp [T];positivity
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    2^N*T ≤ 2^N*(257*e) := Nat.mul_le_mul_left _ le
    _ = 257*(2^N*e) := by ring
    _ ≤ 257*(T*∏ z∈R,(a z+k z)) := Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans up)
    _ = 257*(∏ z∈R,(a z+k z))*T := by ring

end RootMix

namespace RootMix
open RigidPeriod

/-- The order statement also works for prime index two. -/
theorem full_order {l z : ℕ} (hl : l.Prime) (pz : z.Prime) (ne : z≠2)
    (nz : z≠257) (div : z ∣ 2^(8*l)+1) :
    orderOf (2:ZMod z)=16*l := by
  let r := orderOf (2:ZMod z)
  have lp := hl.pos
  have powle : 1 ≤ (2:ℕ)^(8*l) := Nat.one_le_pow _ _ (by decide)
  have no : ¬r ∣ 8*l := by
    intro h
    have h' := mod_order.mpr h
    have pair : z ∣ (2^(8*l)+1)-(2^(8*l)-1) := Nat.dvd_sub div h'
    rw [show (2^(8*l)+1)-(2^(8*l)-1)=2 by omega] at pair
    exact ne ((Nat.prime_dvd_prime_iff_eq pz Nat.prime_two).mp pair)
  have divides : r ∣ 16*l := by
    apply mod_order.mp
    have diff : (2^(8*l))^2-1=((2:ℕ)^(8*l)-1)*(2^(8*l)+1) := by
      obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le powle
      rw [hn,Nat.add_sub_cancel_left]
      exact Nat.sub_eq_of_eq_add (by ring)
    rw [show 16*l=8*l*2 by omega,pow_mul,diff]
    exact dvd_mul_of_dvd_right div _
  obtain ⟨k,eq⟩ := divides
  change r = 16*l
  by_cases one : k=1
  · simpa [one] using eq.symm
  have odd : ¬2 ∣ k := by
    rintro ⟨t,et⟩
    apply no
    refine ⟨t,?_⟩
    rw [et,show r*(2*t)=2*(r*t) by ring] at eq
    omega
  have prime : k.Coprime 16 := by
    have c := (Nat.prime_two.coprime_iff_not_dvd.mpr odd).symm.pow_right 4
    exact c
  have kd : k ∣ l := prime.dvd_of_dvd_mul_left ⟨r,by rw [eq,mul_comm]⟩
  have kl : k=l := ((Nat.dvd_prime hl).mp kd).resolve_left one
  rw [kl] at eq
  have order : r=16 := Nat.eq_of_mul_eq_mul_right lp eq.symm
  have z16 : z ∣ 2^16-1 := mod_order.mpr ⟨1,by change 16=r*1;omega⟩
  rw [show (2:ℕ)^16-1=255*257 by decide] at z16
  rcases pz.dvd_mul.mp z16 with left | right
  · have r8 : r ∣ 8 := (mod_order (a:=z) (k:=8)).mp left
    rw [order] at r8
    exact (by decide : ¬16 ∣ 8) r8 |>.elim
  · exact (nz ((Nat.prime_dvd_prime_iff_eq pz (by decide +kernel : Nat.Prime 257)).mp right)).elim

end RootMix

namespace RootMix
open Finset

variable {R : Finset ℕ} {a b k u h : ℕ → ℕ} {N D : ℕ}

theorem base_bound {x y : ℕ} (h : x+1=257*y) : y ≤ x := by omega

theorem cap (base : 2^D+1=257*(∏ z∈R,z)) (pb : ∀ z∈R, 0 < b z)
    (step : ∀ z∈R, b z ≤ k z)
    (eq : ∀ z∈R, b z*z=a z+2^(u z)*k z) :
    (∑ z∈R,u z) ≤ D := by
  have each (z) (hz:z∈R) : 2^(u z) ≤ z := by
    apply Nat.le_of_mul_le_mul_right _ (pb z hz)
    rw [mul_comm z, eq z hz]
    exact (Nat.mul_le_mul_left _ (step z hz)).trans (Nat.le_add_left ..)
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  rw [←prod_pow_eq_pow_sum]
  have prod : (∏ z∈R,(2:ℕ)^(u z)) ≤ ∏ z∈R,z :=
    prod_le_prod (fun _ _ => Nat.zero_le _) each
  exact prod.trans (base_bound base)

def clip (b a u : ℕ → ℕ) (N z : ℕ) := if u z<N then b z*z else a z

theorem clip_eq (eq : ∀ z∈R, b z*z=a z+2^(u z)*k z) :
    (∏ z∈R, clip b a u N z) ≡ (∏ z∈R,b z*z) [MOD 2^N] := by
  induction R using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert x s hx ih =>
    rw [prod_insert hx,prod_insert hx]
    refine Nat.ModEq.mul ?_ (ih (fun z hz => eq z (mem_insert_of_mem hz)))
    unfold clip
    split
    · exact Nat.ModEq.refl _
    next lo =>
      rw [eq x (mem_insert_self ..)]
      have m : 2^N ∣ 2^(u x)*k x := dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
      rw [Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd m,add_zero,Nat.mod_mod]

theorem height (length : 2≤R.card)
    (base : 2^D+1=257*(∏ z∈R,z))
    (pa : ∀ z∈R, 0 < a z) (ab : ∀ z∈R, a z ≤ b z)
    (step : ∀ z∈R, b z ≤ k z)
    (eq : ∀ z∈R, b z*z=a z+2^(u z)*k z)
    (bound : ∀ z∈R, b z+k z ≤ 2^(h z))
    (apart : ∀ z∈R, ¬z ∣ (∏ y∈R,b y)) :
    D ≤ (9+∑ z∈R,h z)*2^R.card := by
  have pb (z) (hz:z∈R) := (pa z hz).trans_le (ab z hz)
  have pk (z) (hz:z∈R) := (pb z hz).trans_le (step z hz)
  have le := cap base pb step eq
  have whole : 257*(∏ z∈R,b z*z)=(2^D+1)*(∏ z∈R,b z) := by
    rw [prod_mul_distrib,base]
    ring
  have cap2 (u' : ℕ → ℕ) (x : ℕ → ℕ)
      (hx : ∀ z∈R, x z ≤ 2^(u' z)*(b z+k z)) :
      257*(∏ z∈R,x z) ≤ 2^(9+(∑ z∈R,h z)+∑ z∈R,u' z) := by
    rw [pow_add,pow_add,←prod_pow_eq_pow_sum,←prod_pow_eq_pow_sum,mul_assoc,←prod_mul_distrib]
    refine Nat.mul_le_mul (by decide) (prod_le_prod (by intros;omega) ?_)
    intro z hz
    rw [mul_comm]
    exact (hx z hz).trans (Nat.mul_le_mul_left _ (bound z hz))
  have hi (z) (hz:z∈R) : b z*z ≤ 2^(u z)*(b z+k z) := by
    rw [eq z hz,mul_add]
    exact Nat.add_le_add_right ((ab z hz).trans (Nat.le_mul_of_pos_left _ (by positivity))) _
  have main : 2^D+1 ≤ 257*(∏ z∈R,b z*z) := by
    rw [whole]
    exact Nat.le_mul_of_pos_right _ (prod_pos pb)
  let B := 9+∑ z∈R,h z
  have total : D ≤ B+∑ z∈R,u z := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    exact (Nat.le_succ _).trans (main.trans (cap2 u _ hi))
  apply total.trans
  apply Clip257.packed
  intro x hx
  let N := u x
  let L := fun z => if u z<N then u z else 0
  have nl : N ≤ D := (single_le_sum (f:=u) (by intros;omega) hx).trans le
  have c := (clip_eq (N:=N) eq).mul_left 257
  rw [whole,add_mul,one_mul,add_comm] at c
  have cn : 257*(∏ z∈R,clip b a u N z) ≡ (∏ z∈R,b z) [MOD 2^N] := by
    apply c.trans
    have m : 2^N ∣ 2^D*(∏ z∈R,b z) := dvd_mul_of_dvd_left (pow_dvd_pow _ nl) _
    rw [Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd m,add_zero,Nat.mod_mod]
  rw [sum_filter]
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  change 2^N ≤ 2^(9+(∑ z∈R,h z)+∑ z∈R,L z)
  by_cases same : 257*(∏ z∈R,clip b a u N z)=(∏ z∈R,b z)
  · have floor (z) (hz:z∈R) : N≤u z := by
      by_contra! bad
      apply apart z hz
      rw [←same]
      apply dvd_mul_of_dvd_right
      apply dvd_trans _ (dvd_prod_of_mem _ hz)
      rw [clip,if_pos bad]
      exact dvd_mul_left _ _
    have e : (∏ z∈R,clip b a u N z)=(∏ z∈R,a z) :=
      prod_congr rfl (fun z hz => if_neg (not_lt.mpr (floor z hz)))
    rw [e] at same
    have full : 257*(∏ z∈R,(a z+2^(u z)*k z))=(2^D+1)*(∏ z∈R,b z) := by
      have ep : (∏ z∈R,(a z+2^(u z)*k z)) = ∏ z∈R,b z*z :=
        prod_congr rfl (fun z hz => (eq z hz).symm)
      rw [ep,whole]
    apply (matched length pa pk floor le full same).trans
    apply cap2
    intro z hz
    exact (Nat.add_le_add_right (ab z hz) _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  · have top := cap2 L (clip b a u N) (fun z hz => by
      unfold L clip
      split
      · exact hi z hz
      · simp only [pow_zero,one_mul]
        exact (ab z hz).trans (Nat.le_add_right ..))
    have bot := cap2 L b (fun z _ =>
      (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ (by positivity)))
    by_contra! bad
    have loA := top.trans_lt bad
    have loB' := (Nat.le_mul_of_pos_left _ (by decide : 0<257)).trans_lt (bot.trans_lt bad)
    apply same
    rw [Nat.ModEq,Nat.mod_eq_of_lt loA,Nat.mod_eq_of_lt loB'] at cn
    exact cn

end RootMix

namespace ClipPhysical
open Finset Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3
  (exclude_seed_multiple seed_valuation)

def ordinary (n : ℕ) := (n.primeFactors.erase 2).erase 257

def Repeated (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257

structure System (P : Finset ℕ) (a e : ℕ) : Prop where
  pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257
  bal : (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*257^e*(∏ p ∈ P,p)

def Side (P U : Finset ℕ) : Prop :=
  U ⊆ P ∧ ∀ x ∈ P, ∀ y ∈ P, x ∣ y+1 → (x ∈ U ↔ y ∈ U)

noncomputable def fibre (P : Finset ℕ) (d : ℕ) := P.filter fun p =>
  ∃ r ∈ P, r ∣ 2^(8*d)+1 ∧
    Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x+1) r p

theorem physical {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : Repeated n) :
    System (ordinary n) (padicValNat 2 n) (n.factorization 257) := by
  have hz : Nat.Prime 257 := by norm_num
  have eq : ordinary n = (n.primeFactors.erase 2).filter (fun r => r ∉ ({257}:Finset ℕ)) := by
    ext r
    simp only [ordinary,mem_erase,mem_filter,mem_singleton]
    exact and_comm
  obtain ⟨hzn,simple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨_,bal⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩) (by norm_num) simple
  rw [Nat.factorization_def n Nat.prime_two, ← eq] at bal
  refine ⟨?_,bal⟩
  intro p hp
  obtain ⟨h1,h⟩ := mem_erase.mp hp
  obtain ⟨h2,h⟩ := mem_erase.mp h
  exact ⟨(Nat.mem_primeFactors.mp h).1,h2,h1⟩

variable {P R U : Finset ℕ} {a e d : ℕ}

theorem source {x : ℕ} (h : x ∈ fibre P d) :
    x ∣ 2^(8*d)+1 ∨ ∃ y ∈ fibre P d, x ∣ y+1 := by
  obtain ⟨_,r,rp,rd,path⟩ := mem_filter.mp h
  cases path with
  | refl => exact Or.inl rd
  | @tail p _ prev edge =>
    exact Or.inr ⟨p,mem_filter.mpr ⟨edge.1,r,rp,rd,prev⟩,edge.2.2⟩

theorem into_fibre {x : ℕ} (hx : x ∈ P)
    (h : x ∣ 2^(8*d)+1 ∨ ∃ y ∈ fibre P d, x ∣ y+1) : x ∈ fibre P d := by
  rcases h with h|⟨p,hp,he⟩
  · exact mem_filter.mpr ⟨hx,x,hx,h,Relation.ReflTransGen.refl⟩
  obtain ⟨pp,r,rp,rd,path⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hx,r,rp,rd,path.tail ⟨pp,hx,he⟩⟩

theorem seed (ha : a%16 = 8) (hd : d ∣ a/8) :
    8*d%16 = 8 ∧ 8*d ∣ a ∧ 2^(8*d)+1 ∣ 2^a+1 := by
  obtain ⟨k,hk⟩ := hd
  have odd : Odd (d*k) := ⟨a/16,by omega⟩
  obtain ⟨⟨w,hw⟩,ok⟩ := Nat.odd_mul.mp odd
  have eq : a = 8*d*k := by rw [mul_assoc]; omega
  refine ⟨by omega, ⟨k,eq⟩, ?_⟩
  rw [eq, pow_mul (2:ℕ) (8*d) k]
  simpa only [one_pow] using ok.nat_add_dvd_pow_add_pow (2^(8*d)) 1

theorem System.sides (s : System P a e) (ha : a%16 = 8) (hd : d ∣ a/8) :
    Side P (fibre P d) ∧ Side P (P \ fibre P d) ∧ (2^(8*d)+1).factorization 257 = 1 := by
  have hz : Nat.Prime 257 := by norm_num
  have pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(s.pr p hp).1,(s.pr p hp).2.1⟩
  obtain ⟨_,root,own,noshift,_⟩ := facts pr (prime_dvd_prime_pow (e:=e) hz) s.bal
  obtain ⟨rd,da,dv⟩ := seed ha hd
  have not257 := exclude_seed_multiple (P:=P) ha
    (fun p hp h2 h257 => root p hp h2 (by simpa only [mem_singleton] using h257))
    (own 3 Nat.prime_three (by decide) (by decide))
  have h : Side P (fibre P d) := by
    refine ⟨filter_subset ..,?_⟩
    intro x hx y hy xy
    have prx := s.pr x hx
    have ne : x ∉ ({257}:Finset ℕ) := by simpa using prx.2.2
    constructor
    · intro m
      rcases source m with f|⟨p,mp,dp⟩
      · exact (noshift x prx.1 prx.2.1 ne (f.trans dv) y hy xy).elim
      have eq := own x prx.1 prx.2.1 ne p (mem_filter.mp mp).1 y hy dp xy
      rwa [← eq]
    · exact fun m => into_fibre hx (.inr ⟨y,m,xy⟩)
  refine ⟨h, ⟨sdiff_subset, ?_⟩,seed_valuation rd (fun e => not257 (e.trans da))⟩
  intro x hx y hy dxy
  simp only [mem_sdiff,hx,hy,true_and,h.2 x hx y hy dxy]

end ClipPhysical

/- Exact shape of every residual row and of every canonical subforest. -/
namespace ClipPhysical
open Finset Classical

variable {P U R : Finset ℕ} {a e d y : ℕ}

def rowWeight (p : ℕ) (T : Finset ℕ) := ∑ q ∈ T, (q+1).factorization p
noncomputable def charge (P : Finset ℕ) (d : ℕ) := 1 + rowWeight 257 (fibre P d)
def inputs (P : Finset ℕ) (y : ℕ) := P.filter fun q => q ∣ y+1
def heads (U : Finset ℕ) := U.filter fun q => ¬∃ p ∈ U, q ∣ p+1

lemma dyadic257 {Q : ℕ} (qpos : 0<Q) (hd : Q ∣ 2^(a+1)*257^e) :
    Q = 2^(Q.factorization 2)*257^(Q.factorization 257) ∧ Q.factorization 257 ≤ e := by
  have hz : Nat.Prime 257 := by norm_num
  have bound (p : ℕ) := (Nat.factorization_le_iff_dvd qpos.ne' (by positivity)).mpr hd p
  have f (u v p : ℕ) : (2^u*257^v).factorization p =
      (if 2=p then u else 0) + (if 257=p then v else 0) := by
    rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.prime_two.factorization_pow,hz.factorization_pow,Finsupp.single_apply,Finsupp.single_apply]
  constructor
  · refine Nat.eq_of_factorization_eq qpos.ne' (by positivity) ?_
    intro p
    specialize bound p
    rw [f] at bound ⊢
    by_cases a₂ : 2=p
    · subst p; simp
    by_cases a₇ : 257=p
    · subst p; simp
    simp [a₂,a₇] at bound ⊢
    exact bound
  · have h := bound 257
    rw [f, if_neg (show ¬(2:ℕ)=257 by decide), if_pos rfl, zero_add] at h
    exact h

/-- Any part of the exact balance has only the two permitted factors
    after dividing out its ordinary simple prime factors. -/
theorem System.piece (s : System P a e)
    (hp : 0<y) (part : y ∣ (2^a+1)*(1+257^e)*∏ q ∈ P, (q+1))
    (sub : U ⊆ P) (cut : ∀ q ∈ P, q ∣ y ↔ q ∈ U) :
    y = 2^(y.factorization 2)*257^(y.factorization 257)*(∏ q ∈ U,q) ∧
      y.factorization 257 ≤ e := by
  have subset : U ⊆ y.primeFactors := fun q h =>
    Nat.mem_primeFactors.mpr ⟨(s.pr q (sub h)).1,(cut q (sub h)).mpr h,hp.ne'⟩
  have div : (∏ q ∈ U,q) ∣ y :=
    (prod_dvd_prod_of_subset _ _ (fun q => q) subset).trans y.prod_primeFactors_dvd
  obtain ⟨Q,eq⟩ := div
  have dp : 0 < ∏ q ∈ U,q := prod_pos fun q h => (s.pr q (sub h)).1.pos
  have qp : 0 < Q := by
    by_contra! z
    rw [show Q=0 by omega,mul_zero] at eq
    omega
  have pay : Q ∣ 2^(a+1)*257^e*(∏ q ∈ P \ U,q) := by
    apply Nat.dvd_of_mul_dvd_mul_left dp
    rw [← eq,mul_left_comm, mul_comm (∏ q ∈ U,q),prod_sdiff sub, ← s.bal]
    exact part
  have cop : Nat.Coprime Q (∏ q ∈ P \ U,q) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨h,out⟩ := mem_sdiff.mp hq
    apply ((s.pr q h).1.coprime_iff_not_dvd.mpr _).symm
    intro hd
    apply out ((cut q h).mp _)
    rw [eq]
    exact dvd_mul_of_dvd_right hd _
  obtain ⟨rep,bound⟩ := dyadic257 qp (cop.dvd_of_dvd_mul_right pay)
  have same (p : ℕ) (pr : Nat.Prime p) (pp : p=2 ∨ p=257) :
      y.factorization p = Q.factorization p := by
    have nd : ¬ p ∣ (∏ q ∈ U,q) := by
      intro h
      obtain ⟨q,m,div⟩ := (pr.prime.dvd_finsetProd_iff (fun q => q)).mp h
      obtain ⟨pq,b,c⟩ := s.pr q (sub m)
      have hqp := ((Nat.prime_dvd_prime_iff_eq pr pq).mp div).symm
      rcases pp with rfl | rfl
      · exact b hqp
      · exact c hqp
    rw [eq,Nat.factorization_mul dp.ne' qp.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd nd,zero_add]
  rw [same 2 Nat.prime_two (.inl rfl),same 257 (by norm_num) (.inr rfl)]
  exact ⟨by rw [←rep,eq,mul_comm],bound⟩

end ClipPhysical

namespace ClipPhysical
open Finset Classical

variable {P : Finset ℕ} {a e d : ℕ}

def roots (P : Finset ℕ) (d : ℕ) := P.filter fun x => x ∣ 2^(8*d)+1

theorem rooted (s : System P a e) (ha : a%16=8) (hd : d ∣ a/8) :
    2^(8*d)+1 = 257 * ∏ x ∈ roots P d,x := by
  have part := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (seed ha hd).2.2 (1+257^e)) (∏ x ∈ P,(x+1))
  have cut : ∀ x ∈ P, x ∣ 2^(8*d)+1 ↔ x ∈ roots P d := by
    intro x hx; simp [roots,hx]
  have rep := (s.piece (Nat.succ_pos _) part (show roots P d ⊆ P from filter_subset ..) cut).1
  have nd : ¬ 2 ∣ 2^(8*d)+1 := by
    have h : 2 ∣ 2^(8*d) := dvd_pow_self _ (by have := (seed ha hd).1; omega)
    omega
  rw [(s.sides ha hd).2.2,Nat.factorization_eq_zero_of_not_dvd nd,pow_zero,pow_one,one_mul] at rep
  exact rep

end ClipPhysical

open ClipPhysical Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n l hn hs ha pl hd P R length a b k u h W test
  have system := physical hn hs
  have main : 2^(8*l)+1=257*(∏ z∈R,z) := rooted system ha hd
  refine RootMix.height (a:=a) (b:=b) (u:=u) (k:=k) (h:=h) length main
    (fun z hz => (test z hz).1) (fun z hz => (test z hz).2.1)
    (fun z hz => (test z hz).2.2.1) (fun z hz => (test z hz).2.2.2.2.1)
    (fun z hz => (test z hz).2.2.2.1) ?_
  intro z hz div
  obtain ⟨zP,zroot⟩ := mem_filter.mp hz
  obtain ⟨pz,ne,nz⟩ := system.pr z zP
  obtain ⟨y,hy,zby⟩ := (pz.prime.dvd_finsetProd_iff b).mp div
  obtain ⟨_,_,_,_,_,pos,small,dv⟩ := test y hy
  have le := Nat.le_of_dvd pos (RigidPeriod.mod_order.mp (zby.trans dv))
  rw [RootMix.full_order pl pz ne nz zroot] at le
  exact (not_le_of_gt small) le
