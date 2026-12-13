import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3

-- Credit: @JinhyeokYun
/-! Dyadic charge gaps for closed components of the unitary product. -/
/- A matching proof of the exact path envelope for every finite residual forest.
The prime 257 may divide arbitrarily many shifted rows. -/
namespace DyadicWindow257
open Finset

def factor (x : ℕ) : ℚ := (x+1:ℚ)/x
def value (R : Finset ℕ) : ℚ := ∏ x ∈ R, factor x
def envelope (x : ℕ) : ℚ := (x+1:ℚ)/(x-1)
def reserve (x : ℕ) : ℚ := (x:ℚ)/(x-1)
def loss (x : ℕ) : ℚ := 2/(x+1:ℚ)

def minimal (R : Finset ℕ) : Finset ℕ :=
  R.filter fun y => ¬ ∃ x ∈ R, x ∣ y+1

variable {x y : ℕ} {R : Finset ℕ}

lemma factor_ge (h : 2 ≤ x) : 1 ≤ factor x := by
  have hx : 2 ≤ (x:ℚ) := by exact_mod_cast h
  exact (one_le_div (by linarith)).mpr (by linarith)

lemma value_ge (h : ∀ x ∈ R, 2 ≤ x) : 1 ≤ value R :=
  one_le_prod (fun x hx => factor_ge (h x hx))

lemma envelope_ge (h : 2 ≤ x) : 1 ≤ envelope x := by
  have hx : 2 ≤ (x:ℚ) := by exact_mod_cast h
  exact (one_le_div (by linarith)).mpr (by linarith)

lemma reserve_ge (h : 2 ≤ x) : 1 ≤ reserve x := by
  have hx : 2 ≤ (x:ℚ) := by exact_mod_cast h
  exact (one_le_div (by linarith)).mpr (by linarith)

lemma reserve_mul (h : 2 ≤ x) : reserve x * factor x = envelope x := by
  have hx : 2 ≤ (x:ℚ) := by exact_mod_cast h
  have h₁ : (0:ℚ)<x := by linarith
  have h₂ : (0:ℚ)<x-1 := by linarith
  unfold reserve factor envelope
  field_simp

lemma edge_price (hx : 2 ≤ x) (hy : 2 ≤ y) (h : 2*x ≤ y+1) :
    envelope y ≤ reserve x := by
  have hx' : 2 ≤ (x:ℚ) := by exact_mod_cast hx
  have hy' : 2 ≤ (y:ℚ) := by exact_mod_cast hy
  have h' : 2*(x:ℚ) ≤ y+1 := by exact_mod_cast h
  unfold envelope reserve
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  linarith

theorem matched {D : Finset ℕ} (sub : D ⊆ R) (big : ∀ x ∈ R, 2 ≤ x)
    {f : ℕ → ℕ} (into : ∀ y ∈ D, f y ∈ R)
    (inj : Set.InjOn f D) (edge : ∀ y ∈ D, 2*f y ≤ y+1) :
    value R ≤ ∏ x ∈ R \ D, envelope x := by
  have cap : ∏ y ∈ D, envelope y ≤ ∏ x ∈ R, reserve x := by
    calc
      _ ≤ ∏ y ∈ D, reserve (f y) := prod_le_prod
        (fun y hy => zero_le_one.trans (envelope_ge (big y (sub hy))))
        (fun y hy => edge_price (big _ (into y hy)) (big y (sub hy)) (edge y hy))
      _ = ∏ x ∈ D.image f, reserve x := (prod_image inj).symm
      _ ≤ _ := prod_le_prod_of_subset_of_one_le
        (by
          intro x hx
          obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
          exact into y hy)
        (by
          intro x hx
          obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
          exact zero_le_one.trans (reserve_ge (big _ (into y hy))))
        (fun x hx _ => reserve_ge (big x hx))
  have ht : (0:ℚ) < ∏ x ∈ R, reserve x :=
    zero_lt_one.trans_le (one_le_prod fun x hx => reserve_ge (big x hx))
  apply le_of_mul_le_mul_left _ ht
  calc
    _ = ∏ x ∈ R, envelope x := by
      rw [value,←prod_mul_distrib]
      exact prod_congr rfl (fun x hx => reserve_mul (big x hx))
    _ = (∏ x ∈ D, envelope x) * ∏ x ∈ R \ D, envelope x :=
      by rw [mul_comm,prod_sdiff sub]
    _ ≤ _ := mul_le_mul_of_nonneg_right cap (prod_nonneg fun x hx =>
      zero_le_one.trans (envelope_ge (big x (mem_sdiff.mp hx).1)))

lemma envelope_loss (big : ∀ x ∈ R, 2 ≤ x) :
    1-(∏ x ∈ R, envelope x)⁻¹ ≤ ∑ x ∈ R, loss x := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert x R hx ih =>
    have h := big x (mem_insert_self ..)
    have b : ∀ y ∈ R, 2 ≤ y := fun y hy => big y (mem_insert_of_mem hy)
    have ge : 1 ≤ ∏ y ∈ R, envelope y := one_le_prod fun y hy => envelope_ge (b y hy)
    have inv : (∏ y ∈ R, envelope y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ge
    have e : (envelope x)⁻¹ = 1 - loss x := by
      unfold envelope loss
      rw [inv_div]
      field_simp
      ring
    have lp : 0 ≤ loss x := by unfold loss; positivity
    rw [prod_insert hx,sum_insert hx,mul_inv,e]
    nlinarith only [ih b, mul_le_mul_of_nonneg_left inv lp]

/-- Equation (8) for an arbitrary selection of residual rows. -/
theorem tail (big : ∀ x ∈ R, 2 ≤ x)
    (owner : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, x ∣ y+1 → x ∣ z+1 → y=z)
    (size : ∀ x ∈ R, ∀ y ∈ R, x ∣ y+1 → 2*x ≤ y+1) :
    1-(value R)⁻¹ ≤ ∑ x ∈ minimal R, loss x := by
  classical
  let D := R.filter fun y => ∃ x ∈ R, x ∣ y+1
  have sub : D ⊆ R := filter_subset _ _
  have h : ∀ y ∈ D, ∃ x ∈ R, x ∣ y+1 := fun _ hy => (mem_filter.mp hy).2
  choose! f hf hd using h
  have inj : Set.InjOn f D := by
    intro y hy z hz e
    exact owner _ (hf y hy) y (sub hy) z (sub hz) (hd y hy) (by rw [e]; exact hd z hz)
  have cap := matched sub big hf inj (fun y hy => size _ (hf y hy) y (sub hy) (hd y hy))
  have eq : R \ D = minimal R := by
    ext y
    simp only [D,minimal,mem_sdiff,mem_filter]
    exact ⟨fun h => ⟨h.1, fun e => h.2 ⟨h.1,e⟩⟩,
      fun h => ⟨h.1, fun e => h.2 e.2⟩⟩
  rw [eq] at cap
  have inv := one_div_le_one_div_of_le (zero_lt_one.trans_le (value_ge big)) cap
  rw [one_div,one_div] at inv
  exact (sub_le_sub_left inv 1).trans
    (envelope_loss fun _ hx => big _ (mem_filter.mp hx).1)

end DyadicWindow257

/- Infinite smooth tail estimates for every finite set of distinct residual
    leaves, including arbitrarily large valuations of 257. -/
namespace DyadicWindow257
open Finset

lemma dyadic_group (R : Finset ℕ) {z b : ℕ} (p : 0 < z) (bpos : 0 < b)
    (low : ∀ x ∈ R, z ≤ x+1)
    (form : ∀ x ∈ R, ∃ v : ℕ, x+1 = 2^v*b) :
    (∑ x ∈ R, loss x) ≤ 4/(z:ℚ) := by
  induction R using Finset.strongInductionOn generalizing z with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with h|h
    · rw [h,Finset.sum_empty]; positivity
    let x := R.min' h
    have mx : x ∈ R := R.min'_mem h
    have more (y : ℕ) (hy : y ∈ R.erase x) : 2*z ≤ y+1 := by
      obtain ⟨ne,mem⟩ := mem_erase.mp hy
      have xy : x < y := lt_of_le_of_ne (R.min'_le y mem) ne.symm
      obtain ⟨i,hi⟩ := form _ mx
      obtain ⟨j,hj⟩ := form _ mem
      have ij := (Nat.pow_lt_pow_iff_right (show 1<2 by decide)).mp
        (lt_of_mul_lt_mul_right (show 2^i*b<2^j*b by omega) bpos.le)
      have e := Nat.mul_le_mul_right b (Nat.pow_le_pow_right (show 0<2 by decide)
        (show i+1≤j by omega))
      rw [pow_succ',mul_assoc] at e
      have := low x mx
      omega
    have recu := ih (R.erase x) (erase_ssubset mx) (show 0<2*z by omega) more
      (fun _ m => form _ (mem_erase.mp m).2)
    push_cast at recu
    have zp : 0<(z:ℚ) := by exact_mod_cast p
    have xz : (z:ℚ) ≤ x+1 := by exact_mod_cast low _ mx
    rw [←add_sum_erase _ _ mx]
    unfold loss at *
    refine (add_le_add (div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤2) zp xz) recu).trans ?_
    field_simp
    norm_num

def terminal (k : ℕ) : ℚ := 2*257 / (256*(257:ℚ)^k)

lemma large_group (R : Finset ℕ) (u : ℕ → ℕ) {k : ℕ} (low : ∀ x ∈ R, k ≤ u x)
    (form : ∀ x ∈ R, ∃ v : ℕ, 1 ≤ v ∧ x+1=2^v*257^(u x)) :
    (∑ x ∈ R, loss x) ≤ terminal k := by
  induction R using Finset.strongInductionOn generalizing k with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with h|h
    · rw [h,Finset.sum_empty]; unfold terminal; positivity
    obtain ⟨x,mx,best⟩ := Finset.exists_min_image R u h
    let Q := R.filter fun y => u y=u x
    have sub : Q ⊆ R := filter_subset _ _
    have sy : x ∈ Q := mem_filter.mpr ⟨mx,rfl⟩
    have ss : R \ Q ⊂ R := ⟨sdiff_subset,fun le => (mem_sdiff.mp (le mx)).2 sy⟩
    have later (y : ℕ) (hy : y ∈ R \ Q) : u x+1 ≤ u y := by
      obtain ⟨m,out⟩ := mem_sdiff.mp hy
      have ne : u y ≠ u x := fun eq => out (mem_filter.mpr ⟨m,eq⟩)
      have := best y m
      omega
    have more := ih (R \ Q) ss later (fun _ m => form _ (mem_sdiff.mp m).1)
    have group := dyadic_group Q (show 0<2*257^(u x) by positivity)
      (show 0<257^(u x) by positivity)
      (by
        intro y hy
        obtain ⟨v,hv,eq⟩ := form y (sub hy)
        rw [eq,(mem_filter.mp hy).2]
        have tv : 2 ≤ 2^v := by simpa using Nat.pow_le_pow_right (show 0<2 by decide) hv
        exact Nat.mul_le_mul_right _ tv)
      (by
        intro y hy
        obtain ⟨v,_,eq⟩ := form y (sub hy)
        exact ⟨v,by rw [eq,(mem_filter.mp hy).2]⟩)
    rw [←sum_sdiff sub]
    refine (add_le_add more group).trans ?_
    have h1 : terminal (u x) ≤ terminal k :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (low x mx)) (by norm_num))
    apply le_trans _ h1
    unfold terminal
    push_cast
    rw [pow_succ]
    field_simp
    norm_num

/-- The lower bounds z can depend on the valuation. We use different cutoffs at valuations zero and one. -/
theorem smooth_tail (R : Finset ℕ) (u z : ℕ → ℕ) (k : ℕ)
    (pos : ∀ i < k, 0 < z i)
    (low : ∀ x ∈ R, u x < k → z (u x) ≤ x+1)
    (form : ∀ x ∈ R, ∃ v : ℕ, 1 ≤ v ∧ x+1=2^v*257^(u x)) :
    (∑ x ∈ R, loss x) ≤ (∑ i ∈ range k, 4/(z i:ℚ)) + terminal k := by
  let A := R.filter fun x => u x<k
  have sub : A ⊆ R := filter_subset _ _
  have far := large_group (R \ A) u (k:=k)
    (by
      intro x hx
      obtain ⟨m,out⟩ := mem_sdiff.mp hx
      exact le_of_not_gt fun h => out (mem_filter.mpr ⟨m,h⟩))
    (fun _ m => form _ (mem_sdiff.mp m).1)
  rw [←sum_sdiff sub,add_comm]
  refine add_le_add ?_ far
  rw [←sum_fiberwise_of_maps_to (g:=u) (t:=range k) (s:=A)
    (fun _ h => mem_range.mpr (mem_filter.mp h).2)]
  apply sum_le_sum
  intro i hi
  have le := mem_range.mp hi
  apply dyadic_group _ (pos i le) (show 0<257^i by positivity)
  · intro x hx
    obtain ⟨m,h⟩ := mem_filter.mp hx
    rw [←h]
    exact low x (sub m) (mem_filter.mp m).2
  · intro x hx
    obtain ⟨m,h⟩ := mem_filter.mp hx
    obtain ⟨v,_,eq⟩ := form x (sub m)
    exact ⟨v,by rw [eq,h]⟩

end DyadicWindow257

/- Connect the Euler-loss bound and the two closed sides to the physical input. -/
namespace DyadicWindow257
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

theorem System.tail (s : System P a e) (sub : R ⊆ P) :
    1-(value R)⁻¹ ≤ ∑ x ∈ minimal R, loss x := by
  have pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p m => ⟨(s.pr p m).1,(s.pr p m).2.1⟩
  obtain ⟨_,_,own,_⟩ := facts pr (prime_dvd_prime_pow (e:=e) (show Nat.Prime 257 by norm_num)) s.bal
  apply DyadicWindow257.tail (fun x hx => (s.pr x (sub hx)).1.two_le)
    (fun x hx y hy z hz => own x (s.pr x (sub hx)).1 (s.pr x (sub hx)).2.1 (by simpa using (s.pr x (sub hx)).2.2) y (sub hy) z (sub hz))
  intro x hx y hy div
  have odd := (s.pr y (sub hy)).1.odd_of_ne_two (s.pr y (sub hy)).2.1
  have cp : Nat.Coprime 2 x := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h =>
    (s.pr x (sub hx)).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (s.pr x (sub hx)).1).mp h).symm)
  obtain ⟨z,hz⟩ := odd
  exact Nat.le_of_dvd (Nat.succ_pos _) (cp.mul_dvd_of_dvd_of_dvd (by omega) div)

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

end DyadicWindow257

/- Exact shape of every residual row and of every canonical subforest. -/
namespace DyadicWindow257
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

theorem System.row (s : System P a e) (hy : y ∈ P) :
    y+1 = 2^((y+1).factorization 2)*257^((y+1).factorization 257)*
       (∏ q ∈ inputs P y,q) ∧ 1 ≤ (y+1).factorization 2 := by
  have part := dvd_mul_of_dvd_right (dvd_prod_of_mem (fun q => q+1) hy) ((2^a+1)*(1+257^e))
  have cut (q : ℕ) (h : q ∈ P) : q ∣ y+1 ↔ q ∈ inputs P y := by simp [inputs,h]
  refine ⟨(s.piece (Nat.succ_pos y) part (filter_subset ..) cut).1,
    (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero y)).mp ?_⟩
  obtain ⟨w,hw⟩ := (s.pr y hy).1.odd_of_ne_two (s.pr y hy).2.1
  omega

theorem System.closed (s : System P a e) (ha : a%16=8) (hd : d ∣ a/8) :
    (2^(8*d)+1)*(∏ q ∈ fibre P d,(q+1)) =
      2^(rowWeight 2 (fibre P d))*257^(charge P d)*(∏ q ∈ fibre P d,q) ∧ charge P d ≤ e := by
  have sub : fibre P d ⊆ P := filter_subset _ _
  have part := mul_dvd_mul (dvd_mul_of_dvd_left (seed ha hd).2.2 (1+257^e))
    (prod_dvd_prod_of_subset _ _ (fun q => q+1) sub)
  have cut : ∀ q ∈ P, q ∣ (2^(8*d)+1)*(∏ p ∈ fibre P d,(p+1)) ↔ q ∈ fibre P d := by
    intro q h
    rw [(s.pr q h).1.dvd_mul,(s.pr q h).1.prime.dvd_finsetProd_iff]
    exact ⟨into_fibre h,source⟩
  have np : (∏ p ∈ fibre P d,(p+1)) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have nd : ¬2 ∣ 2^(8*d)+1 := by
    have h : 2 ∣ 2^(8*d) := dvd_pow_self _ (by have := (seed ha hd).1; omega)
    omega
  have pay := s.piece (Nat.mul_pos (Nat.succ_pos _) (Nat.pos_of_ne_zero np)) part sub cut
  rw [Nat.factorization_mul (by positivity) np,Finsupp.add_apply,Finsupp.add_apply,
    (s.sides ha hd).2.2,Nat.factorization_eq_zero_of_not_dvd nd,zero_add,
    Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),
    Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p)] at pay
  exact pay

end DyadicWindow257

/- Exact normalization of the charge on a closed side, including the endpoint.
The strict global upper bound and parity eliminate wraparound at once. -/
namespace DyadicWindow257
open Finset

variable {a e d w k : ℕ} {P U : Finset ℕ}

lemma value_num (R : Finset ℕ) :
    value R = (↑(∏ x ∈ R,(x+1)) : ℚ) / (↑(∏ x ∈ R,x) : ℚ) := by
  simp only [value,factor,prod_div_distrib,Nat.cast_prod,Nat.cast_add,Nat.cast_one]

lemma System.all_value (s : System P a e) :
    value P * ((1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)) = 2 := by
  have h : (0:ℚ) < ↑(∏ q ∈ P,q) := by
    exact_mod_cast (show 0< ∏ q ∈ P,q from prod_pos fun q m => (s.pr q m).1.pos)
  have eq := congrArg (Nat.cast : ℕ → ℚ) s.bal
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,pow_succ] at eq
  rw [value_num]
  field_simp
  linarith only [eq]

lemma System.below (s : System P a e) (sub : U ⊆ P) : value U < 2 := by
  have le : value U ≤ value P := prod_le_prod_of_subset_of_one_le sub
    (fun q m => zero_le_one.trans (factor_ge (s.pr q (sub m)).1.two_le))
    (fun q m _ => factor_ge (s.pr q m).1.two_le)
  have pos : 1 ≤ value P := value_ge (fun q h => (s.pr q h).1.two_le)
  have hp : (1:ℚ) < (1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e) := by
    rw [add_mul,one_mul]
    exact lt_add_of_lt_of_nonneg (by simp) (by positivity)
  exact le.trans_lt (calc
    _ < value P * ((1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)) :=
      lt_mul_of_one_lt_right (zero_lt_one.trans_le (show 1 ≤ value P from pos)) hp
    _ = _ := s.all_value)

lemma norm_nat (hw : 1 ≤ w) (hk : 1 ≤ k)
    (low : 2^(8*d)+1 ≤ 2^w * 257^k) (up : 2^w*257^k < 2*(2^(8*d)+1)) :
    w ≤ 8*d ∧ 2^(8*d-w) ≤ 257^k ∧ 257^k < 2^(8*d-w+1) := by
  have two : 2 ≤ 2^w := by simpa using Nat.pow_le_pow_right (show 0<2 by decide) hw
  have big : 257 ≤ 257^k := by simpa using Nat.pow_le_pow_right (show 0<257 by decide) hk
  have wb : w ≤ 8*d := by
    by_contra! h
    have pw := Nat.pow_le_pow_right (show 0<2 by decide) (show 8*d+1≤w by omega)
    rw [pow_succ] at pw
    have lt := Nat.mul_le_mul pw big
    have one : 1 ≤ 2^(8*d) := Nat.one_le_pow _ _ (by decide)
    omega
  have split : 2^(8*d) = 2^w * 2^(8*d-w) := by
    rw [←pow_add,show w+(8*d-w)=8*d by omega]
  rw [split] at low up
  refine ⟨wb, Nat.le_of_mul_le_mul_left ((Nat.le_succ _).trans low) (by positivity),?_⟩
  by_contra! bad
  obtain ⟨z,hz⟩ := Odd.pow (show Odd (257:ℕ) by decide) (n:=k)
  rw [pow_succ] at bad
  have h := Nat.mul_le_mul_left (2^w) (show 2^(8*d-w)*2+1 ≤ 257^k by omega)
  rw [mul_add,mul_one,←mul_assoc] at h
  omega

lemma normalize (s : System P a e) (sub : U ⊆ P) (hw : 1 ≤ w) (hk : 1 ≤ k)
    (eq : (2^(8*d)+1)*(∏ q ∈ U,(q+1)) = 2^w*257^k*(∏ q ∈ U,q)) :
    2^w*257^k < 2*(2^(8*d)+1) ∧
    2^(8*d-w) ≤ 257^k ∧ 257^k < 2^(8*d-w+1) ∧
    value U*(1+1/(2:ℚ)^(8*d)) = (257:ℚ)^k/2^(8*d-w) := by
  have h : (0:ℚ) < ↑(∏ q ∈ U,q) := by
    exact_mod_cast (show 0< ∏ q ∈ U,q from prod_pos fun q m => (s.pr q (sub m)).1.pos)
  have realEq : ((2:ℚ)^(8*d)+1)*value U = 2^w * 257^k := by
    rw [value_num,←mul_div_assoc,div_eq_iff h.ne']
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
      congrArg (Nat.cast : ℕ → ℚ) eq
  have low : 2^(8*d)+1 ≤ 2^w*257^k := by
    have hle := le_mul_of_one_le_right (show (0:ℚ) ≤ 2^(8*d)+1 by positivity)
      (value_ge fun q m => (s.pr q (sub m)).1.two_le)
    rw [realEq] at hle
    exact_mod_cast hle
  have up : 2^w*257^k < 2*(2^(8*d)+1) := by
    have lt := mul_lt_mul_of_pos_left (s.below sub) (show (0:ℚ) < 2^(8*d)+1 by positivity)
    rw [realEq,mul_comm _ 2] at lt
    exact_mod_cast lt
  obtain ⟨wb,lb,ub⟩ := norm_nat hw hk low up
  refine ⟨up,lb,ub,?_⟩
  have split : (2:ℚ)^(8*d) = 2^w * 2^(8*d-w) := by
    rw [←pow_add,show w+(8*d-w)=8*d by omega]
  rw [split] at realEq
  conv_lhs => rw [split]
  field_simp
  linarith only [realEq]

end DyadicWindow257

namespace DyadicWindow257
open Finset Classical
variable {P : Finset ℕ} {a e d : ℕ}
theorem System.cost_pos (s : System P a e) (ha : a%16=8) (hd : d ∣ a/8) (big : 1<d) :
    1 ≤ rowWeight 2 (fibre P d) := by
  have ne : (fibre P d).Nonempty := by
    by_contra! h
    have eq := (s.closed ha hd).1
    rw [charge, h] at eq
    have small : 2^8 < 2^(8*d) := Nat.pow_lt_pow_right (by decide) (by omega)
    simp [rowWeight] at eq
    omega
  obtain ⟨p,hp⟩ := ne
  exact (s.row (mem_filter.mp hp).1).2.trans <| single_le_sum
    (f:=fun q : ℕ => (q+1).factorization 2) (fun _ _ => Nat.zero_le _) hp

end DyadicWindow257


/- Exact bounds with the ordinary vertex 127 exposed. -/
namespace DyadicWindow257
open Finset Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prime_dvd_prime_pow)
variable {P U : Finset ℕ} {a e x : ℕ}

private lemma dyadic_min {v : ℕ} (small : 31 < x) (ne : x ≠ 127) (pr : x.Prime)
    (eq : x+1=2^v) : 8192 ≤ x+1 := by
  by_contra! bad
  have lo : 5 < v := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp (by norm_num; omega)
  have hi : v < 13 := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp (by norm_num; omega)
  rw [show x = 2^v-1 by omega] at pr
  interval_cases v <;> norm_num at eq pr <;> omega

private lemma single_min {v : ℕ} (hv : 1 ≤ v) (pr : x.Prime) (eq : x+1=2^v*257) :
    4112 ≤ x+1 := by
  by_contra! bad
  have hi : v < 4 := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp (by norm_num; omega)
  rw [show x = 2^v*257-1 by omega] at pr
  interval_cases v <;> norm_num at pr

private lemma from_127 {v u : ℕ} (hv : 1 ≤ v) (pr : x.Prime) (eq : x+1=2^v*257^u*127) :
    1016 ≤ x+1 := by
  by_contra! bad
  have l : 1 ≤ 2^v := Nat.one_le_pow _ _ (by decide)
  have le : 257^u ≤ 2^v * 257^u := Nat.le_mul_of_pos_left _ l
  have hu : u = 0 := by
    by_contra! h
    have lo : 257 ≤ 257^u := by
      simpa using Nat.pow_le_pow_right (show 0 < 257 by decide) (show 1 ≤ u by omega)
    omega
  rw [hu,pow_zero,mul_one] at eq
  have hi : v < 3 := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp (by norm_num; omega)
  rw [show x = 2^v*127-1 by omega] at pr
  interval_cases v <;> norm_num at pr

private lemma smooth_min (R : Finset ℕ) (sm : ∀ x ∈ R, 31<x ∧ x≠127 ∧ x.Prime)
    (eqn : ∀ x ∈ R, ∃ v : ℕ, 1 ≤ v ∧ x+1=2^v*257^((x+1).factorization 257)) :
    ∑ x ∈ R, loss x ≤ 785/526336 := by
  let z := fun i : ℕ => if i=0 then 8192 else 4112
  have h := smooth_tail R (fun x => (x+1).factorization 257) z 2
    (by intro i _; unfold z; split <;> decide) (by
      intro x hx hu
      obtain ⟨v,hv,eq⟩ := eqn _ hx
      obtain ⟨small,ne,pr⟩ := sm x hx
      rcases show (x+1).factorization 257 = 0 ∨ (x+1).factorization 257 = 1 by omega with zz|zz
      · rw [zz,pow_zero,mul_one] at eq
        rw [zz]
        exact dyadic_min small ne pr eq
      · rw [zz,pow_one] at eq
        rw [zz]
        exact single_min hv pr eq) eqn
  refine h.trans ?_
  norm_num [sum_range_succ,z,terminal]

theorem System.removed (s : System P a e) (side : Side P U)
    (small : ∀ x ∈ U, 31 < x) :
    1-(value (U.erase 127))⁻¹ ≤ 785/526336 + (if 127 ∈ U then 2/1016 else 0) := by
  let R := U.erase 127
  let L := minimal R
  let A := L.filter fun y => 127 ∈ inputs P y
  let B := L.filter fun y => 127 ∉ inputs P y
  have sub : R ⊆ U := erase_subset ..
  have lm : ∀ y ∈ L, y ∈ U := fun _ h => sub (mem_filter.mp h).1
  have only : ∀ y ∈ L, ∀ q ∈ inputs P y, q = 127 ∧ 127 ∈ U := by
    intro y hy q hq
    obtain ⟨qp,dv⟩ := mem_filter.mp hq
    have qu := (side.2 _ qp _ (side.1 (lm y hy)) dv).mpr (lm y hy)
    have eq : q = 127 := by
      by_contra ne
      exact (mem_filter.mp hy).2 ⟨q,mem_erase.mpr ⟨ne,qu⟩,dv⟩
    exact ⟨eq,eq ▸ qu⟩
  have bs : ∑ y ∈ B, loss y ≤ 785/526336 := by
    apply smooth_min
    · intro y hy
      have h := (mem_filter.mp hy).1
      exact ⟨small _ (lm y h), (mem_erase.mp (mem_filter.mp h).1).1,
        (s.pr _ (side.1 (lm y h))).1⟩
    · intro y hy
      obtain ⟨h,no⟩ := mem_filter.mp hy
      have empty : inputs P y = ∅ := by
        apply eq_empty_of_forall_notMem
        intro q hq
        exact no ((only _ h _ hq).1 ▸ hq)
      obtain ⟨eq,hv⟩ := s.row (side.1 (lm y h))
      rw [empty,prod_empty,mul_one] at eq
      exact ⟨_,hv,eq⟩
  have as : ∑ y ∈ A, loss y ≤ (if 127 ∈ U then 2/1016 else 0) := by
    rcases A.eq_empty_or_nonempty with h|⟨y,hy⟩
    · rw [h,sum_empty]
      split <;> norm_num
    obtain ⟨h,h127⟩ := mem_filter.mp hy
    obtain ⟨qp,dv⟩ := mem_filter.mp h127
    have pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p m => ⟨(s.pr p m).1,(s.pr p m).2.1⟩
    obtain ⟨_,_,own,_⟩ := facts pr (prime_dvd_prime_pow (e:=e) (show Nat.Prime 257 by norm_num)) s.bal
    have un : A = {y} := by
      refine eq_singleton_iff_unique_mem.mpr ⟨hy,?_⟩
      intro z hz
      obtain ⟨zl,zi⟩ := mem_filter.mp hz
      exact own 127 (s.pr _ qp).1 (by decide) (by simp) _ (side.1 (lm z zl)) _
        (side.1 (lm y h)) (mem_filter.mp zi).2 dv
    have eq127 : inputs P y = {127} := eq_singleton_iff_unique_mem.mpr
      ⟨h127,fun q hq => (only _ h _ hq).1⟩
    have yp := side.1 (lm y h)
    obtain ⟨eq,hv⟩ := s.row yp
    rw [eq127,prod_singleton] at eq
    have cost : (1016:ℚ) ≤ y+1 := by exact_mod_cast from_127 hv (s.pr _ yp).1 eq
    rw [un, sum_singleton, if_pos (only _ h _ h127).2]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) cost
  have split : ∑ y ∈ A, loss y + ∑ y ∈ B, loss y = ∑ y ∈ L, loss y :=
    sum_filter_add_sum_filter_not _ _ _
  refine (s.tail (R:=R) (sub.trans side.1)).trans ?_
  change ∑ y ∈ L, loss y ≤ _
  rw [← split, add_comm]
  exact add_le_add bs as

end DyadicWindow257



/- Use the exact normalized equation at small significands. -/
namespace DyadicWindow257
open Finset
variable {P U : Finset ℕ} {a e d k w : ℕ}

def forbidden (r : ℚ) : Prop :=
  (257/256 ≤ r ∧ r ≤ (257/256)^2) ∨ ((257/256)^3 ≤ r ∧ r ≤ (257/256)^8)

lemma System.no_small (s : System P a e) (sub : U ⊆ P) {c : ℕ}
    (h : value U < (c+1:ℚ)/c) : ∀ x ∈ U, c < x := by
  intro x hx
  have pr := (s.pr x (sub hx)).1
  have le : factor x ≤ value U := by
    simpa [value] using prod_le_prod_of_subset_of_one_le (singleton_subset_iff.mpr hx)
      (f:=factor) (fun y m => zero_le_one.trans (factor_ge (by
        have := mem_singleton.mp m
        rw [this]
        exact pr.two_le)))
      (fun y m _ => factor_ge (s.pr y (sub m)).1.two_le)
  have lt := le.trans_lt h
  by_cases hc : c = 0
  · rw [hc]; exact pr.pos
  have cx : (0:ℚ) < x := by exact_mod_cast pr.pos
  have cc : (0:ℚ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc
  have h' := (div_lt_div_iff₀ cx cc).mp lt
  exact_mod_cast (show (c:ℚ)<x by linarith)

lemma System.gap (s : System P a e) (side : Side P U)
    (loss_bound : (∀ x ∈ U, 31 < x) →
      1-(value (U.erase 127))⁻¹ ≤ 785/526336 + (if 127 ∈ U then 2/1016 else 0))
    {r : ℚ} (hd : 1 < d)
    (eq : value U*(1+1/(2:ℚ)^(8*d)) = r) : ¬ forbidden r := by
  intro test
  have u : 1 ≤ value U := value_ge fun y hy => (s.pr _ (side.1 hy)).1.two_le
  have vr : value U ≤ r := eq ▸ le_mul_of_one_le_right
    (zero_le_one.trans u) (show (1:ℚ) ≤ 1+1/(2:ℚ)^(8*d) by simp)
  have hz : 1+1/(2:ℚ)^(8*d) ≤ 1+1/65536 := by
    gcongr
    exact (show (65536:ℚ) = 2^16 by norm_num).le.trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have up : r ≤ value U*(1+1/65536) := by
    rw [←eq]
    exact mul_le_mul_of_nonneg_left hz (zero_le_one.trans u)
  have bound : value U < (31+1:ℚ)/31 := by
    rcases test with le|le
    · exact vr.trans_lt (le.2.trans_lt (by norm_num))
    · exact vr.trans_lt (le.2.trans_lt (by norm_num))
  have b := loss_bound (s.no_small side.1 (c:=31) (by simpa using bound))
  by_cases yes : 127 ∈ U
  · rw [if_pos yes] at b
    have lo : (1- (785/526336+2/1016) : ℚ) ≤ (value (U.erase 127))⁻¹ := by linarith only [b]
    have inv := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 1-(785/526336+2/1016)) lo
    rw [one_div,one_div,inv_inv] at inv
    have eqU : value U = (128/127) * value (U.erase 127) := by
      unfold value
      rw [←mul_prod_erase U factor yes]
      norm_num [factor]
    rcases test with le|le
    · have h' : value U < (127+1:ℚ)/127 := vr.trans_lt (le.2.trans_lt (by norm_num))
      exact lt_irrefl _ (s.no_small side.1 (c:=127) (by simpa using h') _ yes)
    · linarith only [up,le.1,inv,eqU]
  · rw [if_neg yes,erase_eq_of_notMem yes] at b
    have lo : (1-785/526336:ℚ) ≤ (value U)⁻¹ := by linarith only [b]
    have inv := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 1-785/526336) lo
    rw [one_div,one_div,inv_inv] at inv
    rcases test with le|le <;> linarith only [up,le.1,inv]

lemma short_gap (hk : 1 ≤ k) (low : k ≤ 8) :
    2^(8*k) ≤ 257^k ∧ 257^k < 2^(8*k+1) ∧ forbidden ((257:ℚ)^k/2^(8*k)) := by
  interval_cases k <;> norm_num [forbidden]

lemma unique_scale {i j t : ℕ} (a : 2^i ≤ t) (b : t < 2^(i+1))
    (c : 2^j ≤ t) (d : t < 2^(j+1)) : i=j := by
  have := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp (a.trans_lt d)
  have := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp (c.trans_lt b)
  omega

lemma small_d (hw : 1 ≤ w) (hd : 1 < d) (up : 2^w * 257^k < 2*(2^(8*d)+1)) :
    k < d := by
  by_contra! h
  have two : 2 ≤ 2^w := by simpa using Nat.pow_le_pow_right (show 0<2 by decide) hw
  have lt : 2^(8*d) < 257^d := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  have pay := Nat.mul_le_mul two (Nat.pow_le_pow_right (show 0 < 257 by decide) h)
  omega

end DyadicWindow257



open DyadicWindow257

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3.H1 := by
  intro n hn hs ha d hd big
  let P := ordinary n
  let U := fibre P d
  let K := charge P d
  let w := rowWeight 2 U
  let j := 8*d-w
  let e := n.factorization 257
  change 9 ≤ K ∧ K ≤ e ∧ K < d ∧
    ∀ i : ℕ, 2^i ≤ 257^K → 257^K < 2^(i+1) → ¬ forbidden ((257:ℚ)^K/2^i)
  have s := physical hn hs
  have side : Side P U := (s.sides ha hd).1
  have hk : 1 ≤ K := by dsimp [K,charge]; omega
  have hw : 1 ≤ w := s.cost_pos ha hd big
  obtain ⟨closed,budget⟩ := s.closed ha hd
  obtain ⟨up,lb,ub,eq⟩ := normalize s side.1 hw hk closed
  have gap : ¬ forbidden ((257:ℚ)^K/2^j) := s.gap side (s.removed side) big eq
  have every : ∀ i : ℕ, 2^i ≤ 257^K → 257^K < 2^(i+1) → ¬ forbidden ((257:ℚ)^K/2^i) := by
    intro i lo hi
    rw [unique_scale lo hi lb ub]
    exact gap
  refine ⟨?_, budget, small_d hw big up, every⟩
  by_contra! h
  obtain ⟨lo,hi,bad⟩ := short_gap hk (by omega)
  exact every _ lo hi bad
