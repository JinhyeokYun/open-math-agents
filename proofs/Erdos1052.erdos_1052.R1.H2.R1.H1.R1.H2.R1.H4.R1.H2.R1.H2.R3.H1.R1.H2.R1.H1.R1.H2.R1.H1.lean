import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H1_R1_H2_R1

-- Credit: @JinhyeokYun

/-!
# The terminal eleven exponent on the 27 supplier triples

For the multiplicative weight that fixes 2 and 11 and sends every other
prime p to the weight of p+1, the binary seed's weight is divisible by
11^1338 whenever the binary exponent is at least 20. The original bound
on the binary exponent is therefore equivalent to its restriction to
this upper phase. The finite supplier classification is due to @CodeWhale44,
building on @Dolcruz and @AlfredMelson.
-/

namespace SeedOwnership1052
open Finset
private theorem small_factor {p q : ℕ} (hp : p.Prime) (p2 : p ≠ 2)
    (hq : q ∈ (p+1).primeFactorsList) : q < p := by
  have qp := Nat.prime_of_mem_primeFactorsList hq
  have qd := Nat.dvd_of_mem_primeFactorsList hq
  have qle := Nat.le_of_dvd (Nat.succ_pos p) qd
  have non : q ≠ p+1 := by
    intro h
    have e := hp.eq_two_or_odd.resolve_left p2
    have := qp.eq_two_or_odd
    have := hp.two_le
    omega
  have qp' : q ≠ p := by
    intro h
    subst q
    have one : p ∣ 1 := by simpa using (Nat.dvd_add_right (dvd_refl p)).mp qd
    exact hp.not_dvd_one one
  omega

private def visitsBase (t p : ℕ) : ℕ :=
  if h : p.Prime ∧ p ≠ 2 ∧ p ≠ 11 then
    (if p=t then 1 else 0) + ((p+1).primeFactorsList.attach.map (fun q => visitsBase t q.val)).sum
  else 0
termination_by p
decreasing_by exact small_factor h.1 h.2.1 q.property

def V (t n : ℕ) : ℕ := (n.primeFactorsList.map (visitsBase t)).sum

private theorem Vone (t : ℕ) : V t 1=0 := by simp [V]

private theorem Vmul (t : ℕ) {x y : ℕ} (hx : x≠0) (hy : y≠0) : V t (x*y)=V t x+V t y := by
  simpa [V] using ((Nat.perm_primeFactorsList_mul hx hy).map (visitsBase t)).sum_eq

private theorem Vprime (t : ℕ) {p : ℕ} (pr : p.Prime) : V t p=visitsBase t p := by simp [V,Nat.primeFactorsList_prime pr]

private theorem Vtwo (t : ℕ) : V t 2=0 := by
  rw [Vprime t Nat.prime_two]; conv_lhs => rw [visitsBase]
  simp

private theorem Veleven (t : ℕ) : V t 11=0 := by
  rw [Vprime t (by decide)]; conv_lhs => rw [visitsBase]
  simp

private theorem Vordinary (t : ℕ) {p : ℕ} (pr : p.Prime) (p2 : p≠2) (p11 : p≠11) :
    V t p=(if p=t then 1 else 0)+V t (p+1) := by
  rw [Vprime t pr]; conv_lhs => rw [visitsBase]
  simp [pr,p2,p11,V]

private theorem Vpow (t : ℕ) {x : ℕ} (hx : x≠0) (a : ℕ) : V t (x^a)=a*V t x := by
  induction a with
  | zero => simp [Vone]
  | succ e ih => rw [pow_succ,Vmul t (pow_ne_zero _ hx) hx,ih,Nat.succ_mul]

private theorem Vprod (t : ℕ) (P : Finset ℕ) (f : ℕ→ℕ) (h : ∀p∈P,0<f p) : V t (∏p∈P,f p)=∑p∈P,V t (f p) := by
  induction P using Finset.induction_on with
  | empty => simp [Vone]
  | insert i P im ih =>
    have good : ∀ p∈P,0<f p := fun p pm => h p (Finset.mem_insert_of_mem pm)
    rw [Finset.prod_insert im,Finset.sum_insert im,Vmul t (h i (Finset.mem_insert_self _ _)).ne' (Finset.prod_pos good).ne',ih good]

private theorem visits_partition {P : Finset ℕ} {a b : ℕ} (t : ℕ)
    (hp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠11)
    (balance : (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p)) :
    V t (2^a+1)+V t (1+11^b) = if t∈P then 1 else 0 := by
  have pp : ∀p∈P,0<p := fun p pm => (hp p pm).1.pos
  have pn : ∀p∈P,0<p+1 := fun p _ => Nat.succ_pos p
  have eq := congrArg (V t) balance
  rw [Vmul t (mul_ne_zero (by positivity) (by positivity)) (Finset.prod_pos pn).ne',
    Vmul t (mul_ne_zero (by positivity) (by positivity)) (Finset.prod_pos pp).ne',
    Vmul t (by positivity) (by positivity), Vmul t (by positivity) (by positivity),
    Vprod t P _ pn,Vprod t P _ pp,Vpow t (by decide) (a+1),Vpow t (by decide) b,Vtwo,Veleven] at eq
  have terms : (∑p∈P,V t p)=(if t∈P then 1 else 0)+∑p∈P,V t (p+1) := by
    calc (∑p∈P,V t p) = ∑p∈P, ((if p=t then 1 else 0)+V t (p+1)) :=
          Finset.sum_congr rfl (fun p pm => Vordinary t (hp p pm).1 (hp p pm).2.1 (hp p pm).2.2)
         _ = _ := by rw [Finset.sum_add_distrib]; simp
  rw [terms] at eq
  omega


private def adjust (K : Finset ℕ) (p : ℕ) : ℚ :=
  if p∈K then (p:ℚ)/(p+1) else 1

private def baseResidual (K : Finset ℕ) (p : ℕ) : ℚ :=
  if _h : p.Prime ∧ p≠2 ∧ p≠11 then
    adjust K p * ((p+1).primeFactorsList.attach.map (fun q => baseResidual K q.val)).prod
  else p
termination_by p
decreasing_by exact small_factor _h.1 _h.2.1 q.property

private def residual (K : Finset ℕ) (n : ℕ) : ℚ :=
  if n = 0 then 0 else (n.primeFactorsList.map (baseResidual K)).prod

private theorem residual_prime (K : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    residual K p = baseResidual K p := by
  simp [residual,hp.ne_zero,Nat.primeFactorsList_prime hp]

private theorem residual_mul (K : Finset ℕ) (a b : ℕ) :
    residual K (a*b) = residual K a * residual K b := by
  rcases eq_or_ne a 0 with rfl|ha
  · simp [residual]
  rcases eq_or_ne b 0 with rfl|hb
  · simp [residual]
  simp only [residual, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
  simpa using ((Nat.perm_primeFactorsList_mul ha hb).map (baseResidual K)).prod_eq

private def R (K : Finset ℕ) : ℕ →* ℚ where
  toFun := residual K
  map_one' := by simp [residual]
  map_mul' := residual_mul K

private theorem residualOrdinary (K : Finset ℕ) {p : ℕ} (h : p.Prime) (h2 : p≠2) (h11 : p≠11) :
    R K p = adjust K p * R K (p+1) := by
  change residual K p = adjust K p * residual K (p+1)
  rw [residual_prime K h]
  conv_lhs => rw [baseResidual]
  simp [h,h2,h11,residual]

private theorem residual2 (K : Finset ℕ) : R K 2 = 2 := by
  change residual K 2 = 2
  rw [residual_prime K Nat.prime_two]
  conv_lhs => rw [baseResidual]
  simp

private theorem residual11 (K : Finset ℕ) : R K 11 = 11 := by
  change residual K 11 = 11
  rw [residual_prime K (by decide)]
  conv_lhs => rw [baseResidual]
  simp

private theorem list_residual_bound {K : Finset ℕ} {l : List ℕ} (good : ∀ q∈l, (q:ℚ)≤baseResidual K q) :
    (l.prod:ℚ) ≤ (l.map (baseResidual K)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.prod_cons,List.map_cons,Nat.cast_mul]
    exact mul_le_mul (good a (by simp)) (ih (fun q hq => good q (by simp [hq])))
      (by positivity) ((Nat.cast_nonneg a).trans (good a (by simp)))

private theorem residualCoreBound (K : Finset ℕ) (p : ℕ) : (p:ℚ) ≤ baseResidual K p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h : p.Prime ∧ p ≠ 2 ∧ p ≠ 11
    · have hb := list_residual_bound (K:=K) (l:=(p+1).primeFactorsList)
        (fun q hq => ih q (small_factor h.1 h.2.1 hq))
      rw [Nat.prod_primeFactorsList (Nat.succ_ne_zero p)] at hb
      push_cast at hb
      conv_rhs => rw [baseResidual]
      simp only [dif_pos h, List.attach_map_val]
      by_cases hit : p∈K
      · rw [adjust,if_pos hit]
        calc (p:ℚ) = (p:ℚ)/(p+1)*(p+1) := by field_simp
             _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
      · rw [adjust,if_neg hit,one_mul]
        linarith
    · conv_rhs => rw [baseResidual]
      simp [h]

private theorem residual_bound (K : Finset ℕ) (n : ℕ) : (n:ℚ)≤R K n := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp [R,residual]
  have hb := list_residual_bound (K:=K) (l:=n.primeFactorsList) (fun q _ => residualCoreBound K q)
  rw [Nat.prod_primeFactorsList hn] at hb
  simpa [R,residual,hn] using hb

private def cost (p : ℕ) : ℚ := ((p:ℚ)+1)/p

private theorem residual_product {K P : Finset ℕ} (hp : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠11) (sub : K⊆P) :
    (∏p∈P,R K (p+1)) = (∏p∈K,cost p)*(∏p∈P,R K p) := by
  let mask := fun p : ℕ => if p∈K then cost p else 1
  have each (p : ℕ) (mem : p∈P) : R K (p+1) = mask p * R K p := by
    obtain ⟨prime,p2,p11⟩ := hp p mem
    rw [residualOrdinary K prime p2 p11]
    have pos : (0:ℚ)<p := by exact_mod_cast prime.pos
    by_cases hit : p∈K
    · simp only [mask,adjust,if_pos hit,cost]
      field_simp
    · simp [mask,adjust,hit]
  have masks : (∏p∈P,mask p) = ∏p∈K,cost p := by
    calc (∏p∈P,mask p) = ∏p∈K,mask p :=
           (Finset.prod_subset sub (fun p _ pk => by simp [mask,pk])).symm
         _ = _ := Finset.prod_congr rfl (fun p pk => by simp [mask,pk])
  rw [Finset.prod_congr rfl each, Finset.prod_mul_distrib, masks]

private theorem residual_window {K P : Finset ℕ} {a b : ℕ}
    (hp : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠11) (sub : K⊆P)
    (balance : (2^a+1)*(1+11^b)*(∏p∈P,(p+1)) = 2^(a+1)*11^b*(∏p∈P,p)) :
    (∏p∈K,cost p)*R K (2^a+1)*R K (1+11^b) = (2:ℚ)^(a+1)*11^b ∧
    (2:ℚ)^a < R K (2^a+1) ∧ (∏p∈K,cost p)*R K (2^a+1) < (2:ℚ)^(a+1) := by
  have lhs := congrArg (R K) balance
  simp only [map_mul,map_prod (R K) (fun p => p+1) P,map_prod (R K) (fun p=>p) P,map_pow,residual2,residual11] at lhs
  rw [residual_product hp sub] at lhs
  have pc : 0 < ∏p∈P,R K p := Finset.prod_pos fun p pm =>
    (show 0<(p:ℚ) by exact_mod_cast (hp p pm).1.pos).trans_le (residual_bound K p)
  have eq : (∏p∈K,cost p)*R K (2^a+1)*R K (1+11^b) = (2:ℚ)^(a+1)*11^b := by
    apply mul_right_cancel₀ pc.ne'
    convert lhs using 1; ring
  have x := residual_bound K (2^a+1)
  have y := residual_bound K (1+11^b)
  push_cast at x y
  have bl : (2:ℚ)^a < R K (2^a+1) := by linarith
  refine ⟨eq,bl,?_⟩
  have pos : 0<(∏p∈K,cost p)*R K (2^a+1) := by
    apply mul_pos (Finset.prod_pos (fun p pm => ?_)) ((by positivity : (0:ℚ) < 2^a).trans bl)
    have hg : 0<(p:ℚ) := by exact_mod_cast (hp p (sub pm)).1.pos
    exact div_pos (by positivity) hg
  apply lt_of_mul_lt_mul_right (a:=(11:ℚ)^b)
  · rw [←eq]
    exact mul_lt_mul_of_pos_left (by linarith) pos
  · positivity


private theorem residual_divisor (K : Finset ℕ) {m d : ℕ} (dm : d∣m) :
    (m:ℚ)*R K d ≤ (d:ℚ)*R K m := by
  obtain ⟨k,rfl⟩ := dm
  rw [map_mul,Nat.cast_mul]
  have hd : 0 ≤ (d:ℚ)*R K d := mul_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (residual_bound K d))
  nlinarith only [mul_le_mul_of_nonneg_left (residual_bound K k) hd]

private theorem recombine_list (c : ℚ) (t : ℕ) (F G : ℕ→*ℚ) (l : List ℕ)
    (hs : ∀p∈l,F p=G p*c^(V t p)) : (l.map F).prod=(l.map G).prod*c^(l.map (V t)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,pow_add]
    rw [hs p (by simp),ih (fun q qm => hs q (by simp [qm]))]
    ring

private theorem recombine (c : ℚ) (t : ℕ) (F G : ℕ→*ℚ) (n : ℕ) (nz : n≠0)
    (hs : ∀p∈n.primeFactorsList,F p=G p*c^(V t p)) : F n=G n*c^(V t n) := by
  have equality := recombine_list c t F G n.primeFactorsList hs
  have visit : n.primeFactorsList.map (V t)=n.primeFactorsList.map (visitsBase t) :=
    List.map_congr_left (fun _ qm => Vprime t (Nat.prime_of_mem_primeFactorsList qm))
  rw [←map_list_prod,←map_list_prod,Nat.prod_primeFactorsList nz,visit] at equality
  exact equality

private theorem mark_one (K : Finset ℕ) (t : ℕ) (fresh : t∉K) {n : ℕ} (nz : n≠0) :
    R K n=R (insert t K) n*(cost t)^(V t n) := by
  have primes (p : ℕ) (pr : p.Prime) : R K p=R (insert t K) p*(cost t)^(V t p) := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      rcases eq_or_ne p 2 with rfl|p2
      · simp [residual2,Vtwo]
      rcases eq_or_ne p 11 with rfl|p11
      · simp [residual11,Veleven]
      have children := recombine (cost t) t (R K) (R (insert t K)) (p+1) (Nat.succ_ne_zero _)
        (fun q qm => ih q (small_factor pr p2 qm) (Nat.prime_of_mem_primeFactorsList qm))
      rw [residualOrdinary K pr p2 p11,residualOrdinary (insert t K) pr p2 p11,Vordinary t pr p2 p11,children]
      by_cases same : p=t
      · subst t
        have pp : (p:ℚ)≠0 := by exact_mod_cast pr.ne_zero
        have up : (p:ℚ)+1≠0 := by positivity
        simp only [adjust,if_neg fresh,Finset.mem_insert_self,if_true,one_mul,pow_add,pow_one,cost]
        field_simp
      · simp only [if_neg same,zero_add]
        simp [adjust,same,mul_assoc]
  exact recombine (cost t) t (R K) (R (insert t K)) n nz (fun p pm => primes p (Nat.prime_of_mem_primeFactorsList pm))

private theorem marks (K : Finset ℕ) {n : ℕ} (nz : n≠0) :
    R ∅ n=R K n*(∏t∈K,(cost t)^(V t n)) := by
  induction K using Finset.induction_on with
  | empty => simp
  | insert t K fresh ih =>
    rw [Finset.prod_insert fresh,ih,mark_one K t fresh nz]
    ring

private theorem seed_partition {K P : Finset ℕ} {a b : ℕ} (hp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠11) (sub : K⊆P)
    (bal : (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p)) :
    ∃U⊆K,R ∅ (2^a+1)=R K (2^a+1)*(∏p∈U,cost p) ∧
         R ∅ (1+11^b)=R K (1+11^b)*(∏p∈K\U,cost p) := by
  let U := K.filter (fun p => V p (2^a+1)=1)
  have rule (t : ℕ) (tm : t∈K) : V t (2^a+1)+V t (1+11^b)=1 := by simpa [sub tm] using visits_partition t hp bal
  have eqA : (∏p∈K,(cost p)^(V p (2^a+1)))=(∏p∈U,cost p) := by
    rw [show (∏p∈U,cost p)=∏p∈K,if V p (2^a+1)=1 then cost p else 1 from Finset.prod_filter _ _]
    apply Finset.prod_congr rfl
    intro p pm
    by_cases h : V p (2^a+1)=1
    · simp [h]
    · have := rule p pm; simp [show V p (2^a+1)=0 by omega]
  have complement : K\U=K.filter (fun p => V p (1+11^b)=1) := by
    ext p
    simp only [Finset.mem_sdiff,Finset.mem_filter,U]
    constructor
    · rintro ⟨pm,h⟩; exact ⟨pm,by have := rule p pm; by_contra! z; exact h ⟨pm,by omega⟩⟩
    · rintro ⟨pm,h⟩; exact ⟨pm,fun ⟨_,x⟩ => by have := rule p pm; omega⟩
  have eqB : (∏p∈K,(cost p)^(V p (1+11^b)))=(∏p∈K\U,cost p) := by
    rw [complement,Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p pm
    by_cases h : V p (1+11^b)=1
    · simp [h]
    · have := rule p pm; simp [show V p (1+11^b)=0 by omega]
  refine ⟨U,Finset.filter_subset _ _,?_,?_⟩
  · rw [marks K (by positivity : 2^a+1≠0),eqA]
  · rw [marks K (by positivity : 1+11^b≠0),eqB]


private theorem visits_expand (t n : ℕ) : V t n=(n.primeFactorsList.map (V t)).sum :=
  congrArg List.sum (List.map_congr_left (fun _ qm => (Vprime t (Nat.prime_of_mem_primeFactorsList qm)).symm))

private theorem zero_list (f : ℕ→ℕ) (l : List ℕ) (h : ∀q∈l,f q=0) : (l.map f).sum=0 := by
  induction l with
  | nil => simp
  | cons q l ih => simp [h q (by simp),ih (fun p pm => h p (by simp [pm]))]

private theorem visits_below (t p : ℕ) (hp : p.Prime) (small : p<t) : V t p=0 := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rcases eq_or_ne p 2 with rfl|p2
    · exact Vtwo t
    rcases eq_or_ne p 11 with rfl|p11
    · exact Veleven t
    rw [Vordinary t hp p2 p11,if_neg (Nat.ne_of_lt small),zero_add,visits_expand]
    apply zero_list
    intro q qm
    exact ih q (small_factor hp p2 qm) (Nat.prime_of_mem_primeFactorsList qm) ((small_factor hp p2 qm).trans small)

private theorem visits_self (t : ℕ) (tp : t.Prime) (t2 : t≠2) (t11 : t≠11) : V t t=1 := by
  rw [Vordinary t tp t2 t11,if_pos rfl,visits_expand]
  suffices hh : (((t+1).primeFactorsList.map (V t)).sum)=0 by rw [hh,Nat.add_zero]
  apply zero_list
  intro q qm
  exact visits_below t q (Nat.prime_of_mem_primeFactorsList qm) (small_factor tp t2 qm)

private theorem visit_dvd (t : ℕ) {d n : ℕ} (hd : d∣n) (nz : n≠0) : V t d ≤ V t n := by
  obtain ⟨k,rfl⟩ := hd
  rw [Vmul t (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)]
  omega

private theorem visits_on_edge {s t : ℕ} (sp : s.Prime) (s2 : s≠2) (s11 : s≠11)
    (tp : t.Prime) (t2 : t≠2) (t11 : t≠11) (edge : t∣s+1) (n : ℕ) : V s n≤V t n := by
  have combine (m : ℕ) (all : ∀p∈m.primeFactorsList,V s p≤V t p) : V s m≤V t m := by
    rw [visits_expand s,visits_expand t]
    have go (l : List ℕ) (h : ∀p∈l,V s p≤V t p) : (l.map (V s)).sum≤(l.map (V t)).sum := by
      induction l with
      | nil => simp
      | cons a l ih => exact Nat.add_le_add (h a (by simp)) (ih (fun q qm => h q (by simp [qm])))
    exact go _ all
  have primes (p : ℕ) (pr : p.Prime) : V s p≤V t p := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      rcases eq_or_ne p 2 with rfl|p2
      · simp [Vtwo]
      rcases eq_or_ne p 11 with rfl|p11
      · simp [Veleven]
      by_cases same : s=p
      · subst p
        rw [visits_self s sp s2 s11,Vordinary t sp s2 s11]
        have hv := visit_dvd t edge (Nat.succ_ne_zero _)
        rw [visits_self t tp t2 t11] at hv
        omega
      · rw [Vordinary s pr p2 p11,if_neg (Ne.symm same),zero_add,Vordinary t pr p2 p11]
        have child := combine (p+1) (fun q qm => ih q (small_factor pr p2 qm) (Nat.prime_of_mem_primeFactorsList qm))
        omega
  exact combine n (fun p pm => primes p (Nat.prime_of_mem_primeFactorsList pm))

theorem same_seed_on_edge {P : Finset ℕ} {a b s t : ℕ} (hp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠11)
    (bal : (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p)) (sm : s∈P) (tm : t∈P) (edge : t∣s+1) :
    V s (2^a+1)=V t (2^a+1) ∧ V s (1+11^b)=V t (1+11^b) := by
  have r := visits_on_edge (hp s sm).1 (hp s sm).2.1 (hp s sm).2.2 (hp t tm).1 (hp t tm).2.1 (hp t tm).2.2 edge
  obtain ⟨la,lb⟩ := And.intro (r (2^a+1)) (r (1+11^b))
  have sa := visits_partition s hp bal
  have ta := visits_partition t hp bal
  rw [if_pos sm] at sa
  rw [if_pos tm] at ta
  constructor <;> omega


private theorem complete_marks {P : Finset ℕ} {a b : ℕ} (hp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠11)
    (bal : (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p)) :
    R P (2^a+1)=(2:ℚ)^a+1 ∧ R P (1+11^b)=1+(11:ℚ)^b := by
  have hv := (residual_window hp (show P⊆P from Finset.Subset.rfl) bal).1
  have product : (∏p∈P,((p:ℚ)+1))=(∏p∈P,cost p)*(∏p∈P,(p:ℚ)) := by
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p pm
    have pp : (p:ℚ)≠0 := by exact_mod_cast (hp p pm).1.ne_zero
    simp [cost,pp]
  have natural := congrArg (fun k : ℕ => (k:ℚ)) bal
  push_cast at natural
  rw [product] at natural
  have pos : 0 < ∏p∈P,(p:ℚ) := Finset.prod_pos fun p pm => by exact_mod_cast (hp p pm).1.pos
  have cpos : 0 < ∏p∈P,cost p := Finset.prod_pos fun p pm => by
    have pp : 0<(p:ℚ) := by exact_mod_cast (hp p pm).1.pos
    dsimp [cost]; positivity
  have plain : (∏p∈P,cost p)*(((2:ℚ)^a+1)*(1+(11:ℚ)^b))=(2:ℚ)^(a+1)*11^b := by
    apply mul_right_cancel₀ pos.ne'
    simpa only [mul_assoc,mul_comm,mul_left_comm] using natural
  have xy : R P (2^a+1)*R P (1+11^b)=((2:ℚ)^a+1)*(1+(11:ℚ)^b) := by
    apply mul_left_cancel₀ cpos.ne'
    rw [plain,←mul_assoc,hv]
  have x := residual_bound P (2^a+1)
  have y := residual_bound P (1+11^b)
  push_cast at x y
  constructor
  · apply le_antisymm _ x
    by_contra! h
    have strict := mul_lt_mul_of_pos_right h (show 0<1+(11:ℚ)^b by positivity)
    have weak := mul_le_mul_of_nonneg_left y (x.trans' (by positivity : 0≤(2:ℚ)^a+1))
    linarith only [strict,weak,xy]
  · apply le_antisymm _ y
    by_contra! h
    have strict := mul_lt_mul_of_pos_left h (show 0<(2:ℚ)^a+1 by positivity)
    have weak := mul_le_mul_of_nonneg_right x (y.trans' (by positivity : 0≤1+(11:ℚ)^b))
    linarith only [strict,weak,xy]

private theorem two_seed_products {P : Finset ℕ} {a b : ℕ} (hp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠11)
    (bal : (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p)) :
    ∃U⊆P,R ∅ (2^a+1)=((2:ℚ)^a+1)*(∏p∈U,cost p) ∧
         R ∅ (1+11^b)=(1+(11:ℚ)^b)*(∏p∈P\U,cost p) := by
  obtain ⟨U,sub,x,y⟩ := seed_partition hp (show P⊆P from Finset.Subset.rfl) bal
  obtain ⟨f,g⟩ := complete_marks hp bal
  exact ⟨U,sub,f ▸ x,g ▸ y⟩


private def baseWeight (p : ℕ) : ℕ :=
  if _h : p.Prime ∧ p ≠ 2 ∧ p ≠ 11 then
    ((p+1).primeFactorsList.attach.map (fun q => baseWeight q.val)).prod
  else p
termination_by p
decreasing_by exact small_factor _h.1 _h.2.1 q.property

private def weight (n : ℕ) : ℕ :=
  if n = 0 then 0 else (n.primeFactorsList.map baseWeight).prod

private theorem weight_prime {p : ℕ} (hp : p.Prime) : weight p = baseWeight p := by
  simp [weight,hp.ne_zero,Nat.primeFactorsList_prime hp]

private theorem weight_mul (a b : ℕ) : weight (a*b) = weight a * weight b := by
  rcases eq_or_ne a 0 with rfl|ha
  · simp [weight]
  rcases eq_or_ne b 0 with rfl|hb
  · simp [weight]
  simp only [weight, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
  simpa using ((Nat.perm_primeFactorsList_mul ha hb).map baseWeight).prod_eq

def W : ℕ →* ℕ where
  toFun := weight
  map_one' := by simp [weight]
  map_mul' := weight_mul

private theorem ordinary {p : ℕ} (h : p.Prime) (h2 : p≠2) (h11 : p≠11) : W p = W (p+1) := by
  change weight p = weight (p+1)
  rw [weight_prime h]
  conv_lhs => rw [baseWeight]
  simp [h,h2,h11,weight]

private theorem weight2 : W 2 = 2 := by
  change weight 2 = 2
  rw [weight_prime Nat.prime_two]
  conv_lhs => rw [baseWeight]
  simp

private theorem weight11 : W 11 = 11 := by
  change weight 11 = 11
  rw [weight_prime (by decide)]
  conv_lhs => rw [baseWeight]
  simp


private theorem primes_determine_weight {F G : ℕ →* ℚ} {n : ℕ} (nz : n≠0)
    (agree : ∀ p ∈ n.primeFactorsList, F p=G p) : F n=G n := by
  have step : (n.primeFactorsList.map F).prod=(n.primeFactorsList.map G).prod :=
    congrArg List.prod (List.map_congr_left agree)
  simpa only [←map_list_prod,Nat.prod_primeFactorsList nz] using step

theorem unique_terminal_weight {K : Finset ℕ} {F : ℕ →* ℚ}
    (f2 : F 2=2) (f11 : F 11=11)
    (fn : ∀ p : ℕ, p.Prime → p≠2 → p≠11 → F p=(if p∈K then (p:ℚ)/(p+1) else 1)*F (p+1))
    {n : ℕ} (nz : n≠0) : F n=R K n := by
  have primes (p : ℕ) (pr : p.Prime) : F p=R K p := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      rcases eq_or_ne p 2 with rfl|p2
      · rw [f2,residual2]
      rcases eq_or_ne p 11 with rfl|p11
      · rw [f11,residual11]
      rw [fn p pr p2 p11,residualOrdinary K pr p2 p11]
      exact congrArg (fun z => adjust K p*z) (primes_determine_weight (Nat.succ_ne_zero p)
        (fun q hq => ih q (small_factor pr p2 hq) (Nat.prime_of_mem_primeFactorsList hq)))
  exact primes_determine_weight nz (fun q hq => primes q (Nat.prime_of_mem_primeFactorsList hq))


private theorem unmarked_is_weight {n : ℕ} (nz : n≠0) : R ∅ n=(W n:ℚ) := by
  let F : ℕ→*ℚ := (Nat.castRingHom ℚ).toMonoidHom.comp W
  have f2 : F 2=2 := by change (W 2:ℚ)=2; rw [weight2]; norm_num
  have f11 : F 11=11 := by change (W 11:ℚ)=11; rw [weight11]; norm_num
  have rule (p : ℕ) (pr : p.Prime) (p2 : p≠2) (p11 : p≠11) :
      F p=(if p∈(∅:Finset ℕ) then (p:ℚ)/(p+1) else 1)*F (p+1) := by
    simp only [Finset.notMem_empty,if_false,one_mul]
    change (W p:ℚ)=(W (p+1):ℚ)
    rw [ordinary pr p2 p11]
  exact (unique_terminal_weight f2 f11 rule nz).symm

private theorem extract_powers {u v x y : ℕ} (eqn : x*y=2^u*11^v) :
    ∃i≤u,∃j≤v,x=2^i*11^j := by
  induction v generalizing x y with
  | zero =>
    have dx : x∣2^u := ⟨y,by simpa using eqn.symm⟩
    obtain ⟨i,lim,xi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dx
    exact ⟨i,lim,0,le_rfl,by simpa using xi⟩
  | succ v ih =>
    have hd : 11∣x*y := ⟨2^u*11^v,by rw [eqn,pow_succ]; ring⟩
    rcases (show Nat.Prime 11 by decide).dvd_mul.mp hd with h|h
    · obtain ⟨k,hk⟩ := h
      have small : k*y=2^u*11^v := Nat.eq_of_mul_eq_mul_left (by decide : 0<11) (by
        calc 11*(k*y) = x*y := by rw [hk]; ring
             _ = _ := by rw [eqn,pow_succ]; ring)
      obtain ⟨i,hi,j,hj,he⟩ := ih small
      exact ⟨i,hi,j+1,by omega,by rw [hk,he,pow_succ]; ring⟩
    · obtain ⟨k,hk⟩ := h
      have small : x*k=2^u*11^v := Nat.eq_of_mul_eq_mul_left (by decide : 0<11) (by
        calc 11*(x*k) = x*y := by rw [hk]; ring
             _ = _ := by rw [eqn,pow_succ]; ring)
      obtain ⟨i,hi,j,hj,he⟩ := ih small
      exact ⟨i,hi,j,by omega,he⟩

private theorem terminal_powers {P : Finset ℕ} {a b : ℕ} (hp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠11)
    (bal : (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p)) :
    ∃i≤a+1,∃j≤b,W (2^a+1)=2^i*11^j ∧ W (1+11^b)=2^(a+1-i)*11^(b-j) := by
  have rat := (residual_window (K:=∅) hp (Finset.empty_subset P) bal).1
  rw [Finset.prod_empty,one_mul,unmarked_is_weight (by positivity),unmarked_is_weight (by positivity)] at rat
  have w : W (2^a+1)*W (1+11^b)=2^(a+1)*11^b := by exact_mod_cast rat
  obtain ⟨i,hi,j,hj,x⟩ := extract_powers w
  refine ⟨i,hi,j,hj,x,?_⟩
  have fi : 2^i * 2^(a+1-i)=2^(a+1) := by rw [←pow_add]; congr 1; omega
  have fj : 11^j * 11^(b-j)=11^b := by rw [←pow_add]; congr 1; omega
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^i*11^j)
  calc (2^i*11^j)*W (1+11^b) = 2^(a+1)*11^b := by rwa [←x]
       _ = _ := by rw [←fi,←fj]; ring

private theorem lattice_window {P : Finset ℕ} {a b : ℕ} (hp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠11)
    (bal : (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p)) :
    ∃i≤a+1,∃j≤b,W (2^a+1)=2^i*11^j ∧ W (1+11^b)=2^(a+1-i)*11^(b-j) ∧
    ∀K⊆P,let U := K.filter (fun p => V p (2^a+1)=1);
          (2:ℚ)^a * (∏p∈U,cost p)<2^i*11^j ∧
          (∏p∈K\U,cost p)*((2:ℚ)^i*11^j)<2^(a+1) := by
  obtain ⟨i,hi,j,hj,x,y⟩ := terminal_powers hp bal
  refine ⟨i,hi,j,hj,x,y,?_⟩
  intro K sub U
  have chosen : (∏p∈K,(cost p)^(V p (2^a+1)))=∏p∈U,cost p := by
    rw [show (∏p∈U,cost p)=∏p∈K,if V p (2^a+1)=1 then cost p else 1 from Finset.prod_filter _ _]
    apply Finset.prod_congr rfl
    intro p pm
    have count := visits_partition p hp bal
    rw [if_pos (sub pm)] at count
    by_cases yes : V p (2^a+1)=1
    · simp [yes]
    · simp [show V p (2^a+1)=0 by omega]
  have mark := marks K (by positivity : 2^a+1≠0)
  rw [unmarked_is_weight (by positivity),x,chosen] at mark
  push_cast at mark
  obtain ⟨_,lower,upper⟩ := residual_window hp sub bal
  have us : U⊆K := Finset.filter_subset _ _
  have up : 0<∏p∈U,cost p := Finset.prod_pos fun p pm => by
    have pp : 0<(p:ℚ) := by exact_mod_cast (hp p (sub (us pm))).1.pos
    dsimp [cost]; positivity
  constructor
  · rw [mark]; exact mul_lt_mul_of_pos_right lower up
  · rw [mark]
    have sp := Finset.prod_sdiff (f:=cost) us
    calc (∏p∈K\U,cost p)*(R K (2^a+1)*(∏p∈U,cost p)) = ((∏p∈K\U,cost p)*(∏p∈U,cost p))*R K (2^a+1) := by ring
         _ < _ := by rwa [sp]


private theorem log_two_block (i n : ℕ) (hn : n≠0) : (2^i*n).log2=i+n.log2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have eq : 2^(i+1)*n=2*(2^i*n) := by rw [pow_succ]; ring
    rw [eq,Nat.log2_two_mul (mul_ne_zero (by positivity) hn),ih]; omega

private theorem normalized_window {P : Finset ℕ} {a b : ℕ} (hp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠11)
    (bal : (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p)) :
    ∃i≤a+1,∃j≤b,W (2^a+1)=2^i*11^j ∧ W (1+11^b)=2^(a+1-i)*11^(b-j) ∧ i+(11^j).log2=a ∧
    ∀K⊆P,let U := K.filter (fun p => V p (2^a+1)=1);
      (2:ℚ)^(11^j).log2 * (∏p∈U,cost p)<11^j ∧
      (∏p∈K\U,cost p)*(11:ℚ)^j<2*2^(11^j).log2 := by
  obtain ⟨i,hi,j,hj,x,y,test⟩ := lattice_window hp bal
  have bare := test ∅ (Finset.empty_subset _)
  simp only [Finset.filter_empty,Finset.sdiff_empty,Finset.prod_empty,mul_one,one_mul] at bare
  have left : (2:ℕ)^a<2^i*11^j := by exact_mod_cast bare.1
  have right : (2:ℕ)^i*11^j<2^(a+1) := by exact_mod_cast bare.2
  have eq := (Nat.log2_eq_iff (by positivity : 2^i*11^j≠0)).mpr ⟨left.le,right⟩
  rw [log_two_block i (11^j) (by positivity)] at eq
  refine ⟨i,hi,j,hj,x,y,eq,?_⟩
  intro K sub U
  obtain ⟨lower,upper⟩ := test K sub
  have pos : 0<(2:ℚ)^i := by positivity
  have lower' : (2:ℚ)^a*(∏p∈U,cost p)<2^i*11^j := lower
  rw [show (2:ℚ)^a=2^i*2^(11^j).log2 by rw [←pow_add,eq]] at lower'
  have l : (2:ℚ)^i*((2:ℚ)^(11^j).log2*(∏p∈U,cost p))<2^i*11^j := by simpa only [mul_assoc] using lower'
  have power : (2:ℚ)^(a+1)=2^i*(2*2^(11^j).log2) := by rw [pow_succ,←eq,pow_add]; ring
  rw [power] at upper
  have u : (2:ℚ)^i*((∏p∈K\U,cost p)*11^j)<2^i*(2*2^(11^j).log2) := by simpa only [mul_assoc,mul_left_comm,mul_comm] using upper
  exact ⟨(mul_lt_mul_iff_right₀ pos).mp l,(mul_lt_mul_iff_right₀ pos).mp u⟩


private theorem weight_valuations (x y : ℕ) :
    (2^x*11^y).factorization 2=x ∧ (2^x*11^y).factorization 11=y := by
  rw [Nat.factorization_mul (by positivity) (by positivity),Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization_pow (by decide : Nat.Prime 11)]
  simp



/-- Exact lattice equation for the Euler product of the primes supplied by the binary seed. -/
theorem binary_mass {P:Finset ℕ} {a b:ℕ} (hp:∀p∈P,p.Prime ∧ p≠2 ∧ p≠11)
    (bal:(2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p))
    (five:5∈P) (seed:5∣2^a+1) :
    let U:=P.filter (fun p=>V p (2^a+1)=1)
    let j:=(W (2^a+1)).factorization 11
    let d:=(11^j).log2
    5∈U ∧ (∏p∈U,(((p:ℝ)+1)/p))≤2 ∧
      (2:ℝ)^d*(1+1/(2:ℝ)^a)*(∏p∈U,(((p:ℝ)+1)/p))=11^j := by
  classical
  intro U J d
  obtain ⟨i,_,j,_,bw,_,sum,test⟩:=normalized_window hp bal
  have jj:j=J:=by dsimp [J];rw [bw,(weight_valuations i j).2]
  subst j
  have mark:=visit_dvd 5 seed (Nat.succ_ne_zero _)
  rw [visits_self 5 (by decide) (by decide) (by decide)] at mark
  have part:=visits_partition 5 hp bal
  rw [if_pos five] at part
  refine ⟨mem_filter.mpr ⟨five,by omega⟩,?_⟩
  let C:=∏p∈U,cost p
  have low:(2:ℚ)^d*C<(11:ℚ)^J:=(test P (Finset.Subset.refl P)).1
  have hi:(11:ℚ)^J<(2:ℚ)^(d+1):=by exact_mod_cast (Nat.lt_log2_self (n:=11^J))
  have two:C≤2:=by
    rw [pow_succ] at hi
    exact ((mul_lt_mul_iff_right₀ (by positivity : 0<(2:ℚ)^d)).mp (low.trans hi)).le
  have prod:(∏p∈P,(cost p)^(V p (2^a+1)))=C:=by
    dsimp only [C,U];rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p pm
    have val:=visits_partition p hp bal
    rw [if_pos pm] at val
    split_ifs with s
    · rw [s,pow_one]
    · rw [show V p (2^a+1)=0 by omega,pow_zero]
  have all:=marks P (n:=2^a+1) (by positivity)
  rw [unmarked_is_weight (by positivity),(complete_marks hp bal).1,prod,bw] at all
  push_cast at all
  have aa:(2:ℚ)^a=2^i*2^d:=by rw [←pow_add,sum]
  have qeq:(2:ℚ)^d*(1+1/(2:ℚ)^a)*C=(11:ℚ)^J:=by
    calc (2:ℚ)^d*(1+1/(2:ℚ)^a)*C=(((2:ℚ)^a+1)*C)/2^i:=by rw [aa];field_simp
         _ = _ := by rw [←all];field_simp
  have ar : ((C:ℚ):ℝ)=∏p∈U,(((p:ℝ)+1)/p):=by dsimp [C,cost];push_cast;rfl
  constructor
  · rw [←ar];exact_mod_cast two
  · rw [←ar]
    have lifted:=congrArg (fun y:ℚ=>(y:ℝ)) qeq
    push_cast at lifted
    exact lifted


theorem weight_ge {n:ℕ} (nz:n≠0): n≤W n:=by
  have b:=residual_bound ∅ n
  rw [unmarked_is_weight nz] at b
  exact_mod_cast b

theorem prime_weight {p:ℕ} (pr:p.Prime) (p2:p≠2) (p11:p≠11):W p=W (p+1):=ordinary pr p2 p11
theorem two_weight:W 2=2:=weight2
theorem eleven_weight:W 11=11:=weight11


theorem terminal_decompose {u v x y:ℕ} (eq:x*y=2^u*11^v):∃i≤u,∃j≤v,x=2^i*11^j:=extract_powers eq
theorem terminal_valuations (i j:ℕ):(2^i*11^j).factorization 2=i ∧ (2^i*11^j).factorization 11=j:=weight_valuations i j
theorem terminal_index {a b:ℕ} {P:Finset ℕ} (hp:∀p∈P,p.Prime ∧ p≠2 ∧ p≠11)
    (bal:(2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p)) :
    ∃i:ℕ,let j:=(W (2^a+1)).factorization 11
      W (2^a+1)=2^i*11^j ∧ i+(11^j).log2=a:=by
  obtain ⟨i,_,j,_,weight,_,total,_⟩:=normalized_window hp bal
  refine ⟨i,?_⟩
  have v:(W (2^a+1)).factorization 11=j:=by rw [weight,(weight_valuations i j).2]
  exact ⟨by simpa only [v] using weight,by simpa only [v] using total⟩

theorem owners_add (p:ℕ) {u v:ℕ} (up:u≠0) (vp:v≠0):V p (u*v)=V p u+V p v:=Vmul p up vp

theorem weighted_subset (K:Finset ℕ) {s:ℕ} (ns:s≠0) (pr:∀p∈K,0<p) (mark:∀p∈K,V p s≤1) :
    s*(∏p∈K,if V p s=1 then p+1 else p)≤W s*(∏p∈K,p):=by
  classical
  let C:=∏p∈K,(cost p)^(V p s)
  have non:0≤C:=Finset.prod_nonneg (fun p _=>pow_nonneg (by dsimp [cost];positivity) _)
  have hit:=marks K ns
  rw [unmarked_is_weight ns] at hit
  have lower:(s:ℚ)*C≤(W s:ℚ):=(mul_le_mul_of_nonneg_right (residual_bound K s) non).trans_eq hit.symm
  have same:C*(∏p∈K,(p:ℚ))=∏p∈K,(((if V p s=1 then p+1 else p):ℕ):ℚ):=by
    dsimp only [C]
    rw [←Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro p pm
    by_cases on:V p s=1
    · rw [if_pos on,on,pow_one]
      dsimp [cost]
      push_cast
      field_simp [show (p:ℚ)≠0 by exact_mod_cast (pr p pm).ne']
    · rw [if_neg on,show V p s=0 by have:=mark p pm;omega,pow_zero,one_mul]
  have res:=mul_le_mul_of_nonneg_right lower (Finset.prod_nonneg (fun p (_:p∈K)=>Nat.cast_nonneg (α:=ℚ) p))
  rw [mul_assoc,same] at res
  apply (Nat.cast_le (α:=ℚ)).mp
  simp only [Nat.cast_mul,Nat.cast_prod]
  exact res

end SeedOwnership1052


/- A Cunningham chain with a Mersenne first term cannot span the full lower Aurifeuillean deficit. -/

namespace AurifBarrier
def term (t i:ℕ):ℕ:=2^(i+1)*(2^t-1)+1

private theorem modular_ten {t:ℕ} (large:10≤t) (all:∀i≤t,(term t i).Prime):10∣t:=by
  have table:∀r:Fin 10,r.val≠0→∃i:Fin 10,(2:ZMod 11)^(i.val+1)*(2^r.val-1)+1=0:=by decide
  apply Nat.dvd_of_mod_eq_zero
  by_contra absent
  obtain ⟨i,hit⟩:=table ⟨t%10,Nat.mod_lt _ (by decide)⟩ absent
  have periodic:(2:ZMod 11)^t=2^(t%10):=by
    conv_lhs=>rw [←Nat.mod_add_div t 10,pow_add,pow_mul,show (2:ZMod 11)^10=1 by decide,one_pow,mul_one]
  have pos:1≤2^t:=Nat.pow_pos (by decide : 0<2)
  have div:11∣term t i.val:=by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    dsimp [term]
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub pos]
    push_cast
    rw [periodic]
    exact hit
  have eq:11=term t i.val:=(Nat.prime_dvd_prime_iff_eq (by decide) (all i.val (by have:=i.isLt;omega))).mp div
  have h:2^10≤2^t:=Nat.pow_le_pow_right (by decide) large
  have u:1≤2^(i.val+1):=Nat.pow_pos (by decide : 0<2)
  have lower:=Nat.le_mul_of_pos_left (2^t-1) u
  dsimp [term] at eq
  norm_num at h
  omega

theorem missing_prime {t:ℕ} (large:10≤t):¬∀i≤t,(term t i).Prime:=by
  intro all
  have ten:=modular_ten large all
  let u:=2^(t.factorization 2)
  let s:=ordCompl[2] t
  have us:u*s=t:=Nat.ordProj_mul_ordCompl_eq_self t 2
  have up:0<u:=by dsimp [u];positivity
  have sp:0<s:=Nat.ordCompl_pos _ (by omega : t≠0)
  have odd:Odd s:=Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two (by omega : t≠0))
  have fiveT:5∣t:=dvd_trans (by decide : 5∣10) ten
  rw [←us] at fiveT
  have sf:5∣s:=((show Nat.Prime 5 by decide).dvd_mul.mp fiveT).resolve_left (fun d=>(by decide : ¬5∣2) ((show Nat.Prime 5 by decide).dvd_of_dvd_pow d))
  have s5:=Nat.le_of_dvd sp sf
  have diff:2*u≤t:=by nlinarith only [us,Nat.mul_le_mul_left u s5]
  let F:=2^u+1
  let i:=2*u-2
  have idx:i+2=2*u:=by dsimp [i];omega
  have it:i≤t:=by dsimp [i];omega
  have pos:1≤2^t:=Nat.pow_pos (by decide : 0<2)
  have minus:(2:ZMod F)^u= -1:=by
    have eq:((F:ℕ):ZMod F)=0:=ZMod.natCast_self _
    dsimp [F] at eq ⊢
    push_cast at eq
    linear_combination eq
  have modt:(2:ZMod F)^t= -1:=by rw [←us,pow_mul,minus,odd.neg_one_pow]
  have conseq:(2:ZMod F)^(i+2)=1:=by
    rw [idx,Nat.mul_comm 2 u,pow_mul,minus]
    norm_num
  have div:F∣term t i:=by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    dsimp [term]
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub pos]
    push_cast
    rw [modt,pow_succ] 
    rw [pow_succ,pow_succ] at conseq
    linear_combination -conseq
  have small:1<F:=Nat.lt_succ_of_le (Nat.pow_pos (by decide : 0<2))
  have u2:u+1≤t:=by omega
  have power:2^(u+1)≤2^t:=Nat.pow_le_pow_right (by decide) u2
  rw [pow_succ] at power
  have one:1≤2^(i+1):=Nat.pow_pos (by decide : 0<2)
  have lower:=Nat.le_mul_of_pos_left (2^t-1) one
  have uBig:2≤2^u:=by simpa using Nat.pow_le_pow_right (n:=2) (by decide) up
  have bigger:F<term t i:=by dsimp [F,term];omega
  exact ((Nat.dvd_prime (all i it)).mp div).elim (by omega) (by omega)


end AurifBarrier


/- The smaller Aurifeuillean binary factor cannot have neutral pure-two terminal weight. -/

namespace AurifBarrier
open SeedOwnership1052

private theorem term_large {t:ℕ} (ht:10 ≤ t) (i:ℕ):11<term t i:=by
  have lo:2^10 ≤ 2^t:=Nat.pow_le_pow_right (by decide) ht
  have pos:0<2^(i+1):=by positivity
  have low:=Nat.le_mul_of_pos_left (2^t-1) pos
  norm_num at lo
  dsimp [term];omega

private theorem step_prime {t i:ℕ} (ht:10 ≤ t) (it:i ≤ t)
    (val:W (term t i)=2^(t+1+i)):(term t i).Prime:=by
  let n:=term t i
  change W n=2^(t+1+i) at val
  have nlarge:11<n:=term_large ht i
  have odd:¬2∣n:=by
    have e:2∣2^(i+1):=dvd_pow_self _ (Nat.succ_ne_zero _)
    have even:=dvd_mul_of_dvd_left e (2^t-1)
    change ¬2∣2^(i+1)*(2^t-1)+1
    omega
  have no11:¬11∣n:=by
    intro dv
    have wd:=map_dvd W dv
    rw [eleven_weight,val] at wd
    exact (by decide : ¬11∣2) ((show Nat.Prime 11 by decide).dvd_of_dvd_pow wd)
  have wp (p:ℕ) (pr:p.Prime) (dv:p∣n):2^(t+1) ≤ W p:=by
    have p2:p≠2:=fun e=>odd (e ▸ dv)
    have p11:p≠11:=fun e=>no11 (e ▸ dv)
    have gain:p+1 ≤ W p:=by rw [prime_weight pr p2 p11];exact weight_ge (Nat.succ_ne_zero _)
    obtain ⟨v,pv⟩:=dv
    have vp:0<v:=by by_contra! h;rw [Nat.eq_zero_of_le_zero h,mul_zero] at pv;omega
    have part:(p+1)*v ≤ W n:=by rw [pv,map_mul];exact Nat.mul_le_mul gain (weight_ge vp.ne')
    have delta:W n=n+(2^(i+1)-1):=by
      rw [val]
      change 2^(t+1+i)=2^(i+1)*(2^t-1)+1+(2^(i+1)-1)
      rw [show t+1+i=(i+1)+t by omega,pow_add]
      have ep:0<2^(i+1):=by positivity
      have tp:0<2^t:=by positivity
      obtain ⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero tp.ne'
      rw [hm,Nat.succ_sub_one,Nat.mul_succ]
      omega
    rw [Nat.add_mul,Nat.one_mul,←pv,delta] at part
    have vc:v ≤ 2^(i+1)-1:=by omega
    have big:2^t ≤ p:=by
      by_contra! low
      have pcap:p ≤ 2^t-1:=by omega
      have lim:=Nat.mul_le_mul pcap (vc.trans (Nat.sub_le ..))
      rw [←pv,Nat.mul_comm (2^t-1)] at lim
      dsimp [n,term] at lim
      omega
    have wd:=map_dvd W (show p∣n from ⟨v,pv⟩)
    rw [val] at wd
    obtain ⟨e,_,shape⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp wd
    rw [shape] at gain ⊢
    apply Nat.pow_le_pow_right (by decide)
    by_contra! small
    have cap:=Nat.pow_le_pow_right (n:=2) (by decide) (by omega : e ≤ t)
    omega
  obtain ⟨p,pr,pn⟩:=Nat.exists_prime_and_dvd (show n≠1 by omega)
  obtain ⟨v,fac⟩:=pn
  by_cases one:v=1
  · change n.Prime
    simpa only [fac,one,mul_one] using pr
  have vp:0<v:=by by_contra! h;rw [Nat.eq_zero_of_le_zero h,mul_zero] at fac;omega
  obtain ⟨r,rpr,rv⟩:=Nat.exists_prime_and_dvd one
  have holds:r∣n:=fac ▸ dvd_mul_of_dvd_right rv p
  have lb:=wp r rpr holds
  have wd:W r∣W v:=map_dvd W rv
  have bigv:=lb.trans (Nat.le_of_dvd (vp.trans_le (weight_ge vp.ne')) wd)
  have double:=Nat.mul_le_mul (wp p pr ⟨v,fac⟩) bigv
  rw [←map_mul,←fac,val,←pow_add] at double
  have clash:=Nat.pow_lt_pow_right (by decide : 1<2) (by omega : t+1+i < t+1+(t+1))
  omega

private theorem below (t:ℕ) (ht:10 ≤ t):∀i ≤ t,W (term t i)=2^(t+1+i) → ∀j ≤ i,(term t j).Prime:=by
  intro i
  induction i with
  | zero =>
    intro it wt j j0
    exact (show j=0 by omega) ▸ step_prime ht it wt
  | succ i ih =>
    intro it wt j ji
    have prime:=step_prime ht it wt
    by_cases last:j=i+1
    · exact last ▸ prime
    have eq:term t (i+1)+1=2*term t i:=by dsimp [term];rw [pow_succ (2:ℕ) (i+1)];ring
    have big:=term_large ht (i+1)
    have next:=prime_weight prime (by omega) (by omega)
    rw [eq,map_mul,two_weight,wt,show t+1+(i+1)=(t+1+i)+1 by omega,pow_succ] at next
    have prev:W (term t i)=2^(t+1+i):=by omega
    exact ih (by omega) prev j (by omega)

theorem negative_weight {t:ℕ} (large:10 ≤ t) : W (term t t)≠2^(2*t+1):=by
  intro same
  have all:=below t large t le_rfl (by simpa only [show t+1+t=2*t+1 by omega] using same)
  exact missing_prime large all


end AurifBarrier


namespace SignCertificate254

def price (b0 b1 b2 b3 b4 b5 : Bool) : ℕ :=
  (if b0 then 4 else 3) * (if b1 then 6 else 5) *
  (if b2 then 128 else 127) * (if b3 then 242 else 241) *
  (if b4 then 8192 else 8191) * (if b5 then 16382 else 16381)

private def admissible (x : ℕ) : Bool :=
  let y := 254 - x
  let a := 11^x
  let b := 11^y
  let l := a.log2
  let r := b.log2
  if x=0 ∨ y=0 then true else
  if l+r=(11^254).log2 then
    let aCap := 32768*61601226449955*a
    let bCap := 32768*61601226449955*b
    let aScale := 32767*2^l
    let bScale := 32767*2^r
    decide (∀ b0 b1 b2 b3 b4 b5 : Bool,
      aCap < aScale*price b0 b1 b2 b3 b4 b5 ∨
      bCap < bScale*price (!b0) (!b1) (!b2) (!b3) (!b4) (!b5))
  else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_rows : (List.range 255).all admissible = true := by decide +kernel

theorem split (x y : ℕ) (sum : x+y=254)
    (logsum : (11^x).log2+(11^y).log2=(11^254).log2)
    (b0 b1 b2 b3 b4 b5 : Bool)
    (left : 32767*price b0 b1 b2 b3 b4 b5*2^(11^x).log2 ≤ 32768*61601226449955*11^x)
    (right : 32767*price (!b0) (!b1) (!b2) (!b3) (!b4) (!b5)*2^(11^y).log2 ≤
      32768*61601226449955*11^y) : x=0 ∨ y=0 := by
  by_contra both
  have row := List.all_eq_true.mp all_rows x (List.mem_range.mpr (by omega))
  have equal : 254-x=y := by omega
  simp only [admissible, equal, if_neg both, if_pos logsum, decide_eq_true_eq] at row
  rcases row b0 b1 b2 b3 b4 b5 with bad|bad
  · exact (Nat.not_lt_of_ge left) (by simpa only [Nat.mul_right_comm] using bad)
  · exact (Nat.not_lt_of_ge right) (by simpa only [Nat.mul_right_comm] using bad)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_mantissas : (List.range 255).all (fun x =>
    decide (32768*11^x < 2*32767*2^(11^x).log2)) = true := by decide +kernel

theorem mantissa (x : ℕ) (hx : x≤254) :
    32768*11^x < 2*32767*2^(11^x).log2 := by
  exact of_decide_eq_true (List.all_eq_true.mp all_mantissas x (List.mem_range.mpr (by omega)))

end SignCertificate254


/- Integer bounds for the two signed Aurifeuillean factors near the same power of two. -/

namespace AurifSplit254
open AurifBarrier SeedOwnership1052

def plus (t:ℕ):ℕ:=2^(2*t+1)+2^(t+1)+1

theorem geometry {t:ℕ} (big:16 ≤ t) :
   let L:=term t t
   let R:=plus t
   let h:=2^(2*t+1)
   0<L ∧ 0<R ∧ L*R=2^(4*t+2)+1 ∧ 32767*h ≤ 32768*L ∧ 32767*h ≤ 32768*R ∧ h<R := by
  intro L R h
  let v:=2^t
  have vpos:0<v:=by dsimp [v];positivity
  obtain ⟨u,vu⟩:=Nat.exists_eq_succ_of_ne_zero vpos.ne'
  have h2:h=2*v*v:=by dsimp [h,v];rw [show 2*t+1=(t+t)+1 by omega,pow_succ,pow_add];ring
  have y:2^(t+1)=2*v:=by dsimp [v];rw [pow_succ];ring
  have lplus:L+2*v=h+1:=by
    change 2^(t+1)*(2^t-1)+1+2*v=h+1
    rw [y,show 2^t=v by rfl,h2,vu,Nat.succ_sub_one,Nat.succ_eq_add_one]
    ring
  have rshape:R=h+2*v+1:=by dsimp [R,plus,h];rw [y]
  have vp:32768 ≤ v:=by
    exact (show 32768=2^15 by decide) ▸ Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 15 ≤ t)
  have ko:32768*(2*v) ≤ h:=by rw [h2];nlinarith only [Nat.mul_le_mul_right (2*v) vp]
  have hv:0<h:=by dsimp [h];positivity
  have lv:0<L:=by dsimp [L,term];omega
  have prod:L*R=h*h+1:=by
    rw [rshape]
    have eq:=congrArg (fun z:ℕ=>z*(h+2*v+1)) lplus
    nlinarith only [eq,h2]
  have powers:h*h=2^(4*t+2):=by dsimp [h];rw [←pow_add,show 2*t+1+(2*t+1)=4*t+2 by omega]
  refine ⟨lv,by omega,prod.trans (by rw [powers]),?_,by omega,by omega⟩
  omega

theorem normalize {i j m:ℕ}
    (mantissa:32768*11^j<2*32767*2^(11^j).log2)
    (low:32767*2^m ≤ 32768*(2^i*11^j)) (high:2^i*11^j<2*2^m) :
    i+(11^j).log2=m:=by
  let l:=(11^j).log2
  have lower:2^l ≤ 11^j:=Nat.log2_self_le (by positivity)
  have ilo:i+l ≤ m:=by
    by_contra! msmall
    have most:=Nat.pow_le_pow_right (n:=2) (by decide) (by omega : m+1 ≤ i+l)
    rw [pow_succ,pow_add] at most
    have more:=Nat.mul_le_mul_left (2^i) lower
    omega
  by_contra ne
  have smaller:i+l< m:=by change i+l≠m at ne;omega
  have ceiling:=Nat.pow_le_pow_right (n:=2) (by decide) (Nat.succ_le_of_lt smaller)
  rw [pow_succ,pow_add] at ceiling
  have pos:0<2^i:=by positivity
  have strict:=Nat.mul_lt_mul_of_pos_left mantissa pos
  have lim:=Nat.mul_le_mul_left 32767 ceiling
  change 32768*11^j<2*32767*2^l at mantissa
  change 2^i*(32768*11^j)<2^i*(2*32767*2^l) at strict
  nlinarith only [strict,lim,low]

theorem scale_high {L R h Y Z:ℕ} (_hp:0<h) (lp:32767*h ≤ 32768*L) (rp:32767*h ≤ 32768*R)
    (wL:L ≤ Y) (wR:R ≤ Z) (product:32768*(Y*Z)<2*32767*(h*h)) : Y<2*h ∧ Z<2*h := by
  have ll:=lp.trans (Nat.mul_le_mul_left 32768 wL)
  have rr:=rp.trans (Nat.mul_le_mul_left 32768 wR)
  constructor
  · by_contra! high
    have compare:=Nat.mul_le_mul high rr
    nlinarith only [product,compare]
  · by_contra! high
    have compare:=Nat.mul_le_mul high ll
    nlinarith only [product,compare]

theorem scaled_price {m i j z D N:ℕ}
    (normal:i+(11^j).log2=m) (cl:32767*2^m ≤ 32768*z)
    (weighted:z*N ≤ 2^i*11^j*D) : 32767*N*2^(11^j).log2  ≤ 32768*D*11^j :=by
  have h:=Nat.mul_le_mul_right N cl
  have g:=Nat.mul_le_mul_left 32768 weighted
  rw [←normal,pow_add] at h
  exact Nat.le_of_mul_le_mul_left (show 2^i*(32767*N*2^(11^j).log2) ≤ 2^i*(32768*D*11^j) by nlinarith only [h,g]) (by positivity)


end AurifSplit254


namespace AurifSplit254
open Finset SeedOwnership1052

def six:Finset ℕ:={3,5,127,241,8191,16381}

private theorem price_product (b:ℕ→Bool) :
    (∏p∈six,if b p then p+1 else p) =
      SignCertificate254.price (b 3) (b 5) (b 127) (b 241) (b 8191) (b 16381):=by
  simp [six,SignCertificate254.price,Finset.prod_insert]

theorem six_price {s:ℕ} (sp:0<s) (mark:∀p∈six,V p s≤1) (bit:ℕ→Bool)
    (matchBit:∀p∈six,decide (V p s=1)=bit p) :
    s*SignCertificate254.price (bit 3) (bit 5) (bit 127) (bit 241) (bit 8191) (bit 16381) ≤ W s*61601226449955:=by
  have pos (p:ℕ) (m:p∈six):0<p:=by
    simp only [six,mem_insert,mem_singleton] at m
    omega
  have h:=weighted_subset six sp.ne' pos mark
  have den:(∏p∈six,p)=61601226449955:=by decide +kernel
  have eq:(∏p∈six,if V p s=1 then p+1 else p)=(∏p∈six,if bit p then p+1 else p):=by
    apply prod_congr rfl
    intro p pm; rw [←matchBit p pm];simp
  rw [den,eq,price_product] at h
  exact h

end AurifSplit254


/- The terminal phase 254 is incompatible with the mandatory six binary-owned primes. -/

namespace AurifSplit254
open Finset SeedOwnership1052 SignCertificate254

theorem six_exclude {a I:ℕ} (ha:a%4=2)
    (wTotal:W (2^a+1)=2^I*11^254)
    (totalIndex:I+(11^254).log2=a)
    (owned:∀p∈six,V p (2^a+1)=1) : False:=by
  let t:=a/4
  let m:=2*t+1
  let h:=2^m
  let L:=AurifBarrier.term t t
  let R:=plus t
  let Y:=W L
  let Z:=W R
  have logNum:(11^254).log2=878:=by decide +kernel
  have aa:a=4*t+2:=by dsimp [t];omega
  have big:16 ≤ t:=by omega
  obtain ⟨lp,rp,gprod,lLow,rLow,rHigh⟩:=geometry big
  change L*R=2^(4*t+2)+1 at gprod
  rw [←aa] at gprod
  change 32767*h ≤ 32768*L at lLow
  change 32767*h ≤ 32768*R at rLow
  change h<R at rHigh
  have total:Y*Z=2^I*11^254:=by dsimp only [Y,Z];rw [←map_mul,gprod,wTotal]
  have wh:h*h=2^a:=by dsimp [h,m];rw [←pow_add,aa,show 2*t+1+(2*t+1)=4*t+2 by omega]
  have high:32768*(Y*Z)<2*32767*(h*h):=by
    rw [total,wh,←totalIndex,pow_add]
    have mult:=Nat.mul_lt_mul_of_pos_left (SignCertificate254.mantissa 254 le_rfl) (show 0<2^I by positivity)
    nlinarith only [mult]
  have wl:L ≤ Y:=weight_ge lp.ne'
  have wr:R ≤ Z:=weight_ge rp.ne'
  have hp:0<h:=by dsimp [h];positivity
  obtain ⟨yhi,zhi⟩:=scale_high hp lLow rLow wl wr high
  obtain ⟨i,_,x,hx,left⟩:=terminal_decompose total
  obtain ⟨k,_,y,hy,right⟩:=terminal_decompose (x:=Z) (y:=Y) ((Nat.mul_comm Z Y).trans total)
  have regroup:2^(i+k)*11^(x+y)=2^I*11^254:=by
    calc 2^(i+k)*11^(x+y) = (2^i*11^x)*(2^k*11^y):=by rw [pow_add,pow_add];ring
         _ = _ := by rw [←left,←right,total]
  have ix:=congrArg (fun s:ℕ=>s.factorization 2) regroup
  have xy:=congrArg (fun s:ℕ=>s.factorization 11) regroup
  change (2^(i+k)*11^(x+y)).factorization 2=(2^I*11^254).factorization 2 at ix
  change (2^(i+k)*11^(x+y)).factorization 11=(2^I*11^254).factorization 11 at xy
  rw [(terminal_valuations ..).1,(terminal_valuations ..).1] at ix
  rw [(terminal_valuations ..).2,(terminal_valuations ..).2] at xy
  have yl:32767*2^m ≤ 32768*(2^i*11^x):=by rw [←left];exact lLow.trans (Nat.mul_le_mul_left _ wl)
  have zl:32767*2^m ≤ 32768*(2^k*11^y):=by rw [←right];exact rLow.trans (Nat.mul_le_mul_left _ wr)
  have li:=normalize (SignCertificate254.mantissa x hx) yl (left ▸ yhi)
  have ri:=normalize (SignCertificate254.mantissa y hy) zl (right ▸ zhi)
  have logsum:(11^x).log2+(11^y).log2=(11^254).log2:=by dsimp [m] at li ri;omega
  let bit (p:ℕ):Bool:=decide (V p L=1)
  have partition (p:ℕ) (pm:p∈six):V p L+V p R=1:=by rw [←owners_add p lp.ne' rp.ne',gprod,owned p pm]
  have lrate:=six_price (s:=L) lp (fun p pm=>by have:=partition p pm;omega) bit (fun _ _=>rfl)
  have rrate:=six_price (s:=R) rp (fun p pm=>by have:=partition p pm;omega) (fun p=>!(bit p)) (by
    intro p pm
    have sum:=partition p pm
    by_cases l:V p L=1
    · have r:V p R≠1:=by omega
      simp [bit,l,r]
    · have r:V p R=1:=by omega
      simp [bit,l,r])
  have lw:L*SignCertificate254.price (bit 3) (bit 5) (bit 127) (bit 241) (bit 8191) (bit 16381) ≤ 2^i*11^x*61601226449955:=by simpa only [←left] using lrate
  have rwgt:R*SignCertificate254.price (!(bit 3)) (!(bit 5)) (!(bit 127)) (!(bit 241)) (!(bit 8191)) (!(bit 16381)) ≤ 2^k*11^y*61601226449955:=by simpa only [←right] using rrate
  obtain lzero|rzero:=SignCertificate254.split x y xy logsum (bit 3) (bit 5) (bit 127) (bit 241) (bit 8191) (bit 16381)
    (scaled_price li lLow lw) (scaled_price ri rLow rwgt)
  · subst x
    have idx:i=m:=by simpa only [pow_zero,show Nat.log2 1=0 by decide,Nat.add_zero] using li
    have neutral:W (AurifBarrier.term t t)=2^(2*t+1):=by
      change Y=2^m
      simpa only [pow_zero,mul_one,idx] using left
    exact AurifBarrier.negative_weight (by omega) neutral
  · subst y
    have idx:k=m:=by simpa only [pow_zero,show Nat.log2 1=0 by decide,Nat.add_zero] using ri
    have equal:Z=h:=by simpa only [pow_zero,mul_one,idx,h] using right
    omega


end AurifSplit254


/- The terminal multiplication law uniquely determines all positive weights. -/

namespace PhaseLaws
open SeedOwnership1052

theorem canonical {F:ℕ →* ℕ} (two:F 2=2) (eleven:F 11=11)
    (next:∀p:ℕ,p.Prime → p≠2 → p≠11 → F p=F (p+1)) {s:ℕ} (nz:s≠0):F s=W s:=by
  have combine {n:ℕ} (np:n≠0) (agree:∀q∈n.primeFactorsList,F q=W q):F n=W n:=by
    have same: (n.primeFactorsList.map F).prod=(n.primeFactorsList.map W).prod:=congrArg List.prod (List.map_congr_left agree)
    simpa only [←map_list_prod,Nat.prod_primeFactorsList np] using same
  have all (p:ℕ) (pp:p.Prime):F p=W p:=by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      rcases eq_or_ne p 2 with rfl|p2
      · rw [two,two_weight]
      rcases eq_or_ne p 11 with rfl|p11
      · rw [eleven,eleven_weight]
      rw [next p pp p2 p11,prime_weight pp p2 p11]
      apply combine (Nat.succ_ne_zero p)
      intro q qm
      have qp:=Nat.prime_of_mem_primeFactorsList qm
      have qdvd:=Nat.dvd_of_mem_primeFactorsList qm
      have size:=Nat.le_of_dvd (Nat.succ_pos p) qdvd
      have small:q < p:=by
        have nq:q≠p:=by
          rintro rfl
          have one:q ∣ 1:=(Nat.dvd_add_right (dvd_refl q)).mp (show q ∣ q+1 from qdvd)
          exact pp.not_dvd_one one
        have ns:q≠p+1:=by have:=qp.eq_two_or_odd;have:=pp.eq_two_or_odd.resolve_left p2;have:=pp.two_le;omega
        omega
      exact ih q small qp
  exact combine nz (fun q qm=>all q (Nat.prime_of_mem_primeFactorsList qm))

end PhaseLaws


/- A Mersenne prime forced by the tail of the eleven-owned successor forest. -/
namespace OriginalThree
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1 (cover prime_list)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3 (source_rules upper_tail balance_q)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
private theorem child_lt {p t : ℕ} (pr : p.Prime) (p2 : p≠2) (tp : t.Prime) (td : t∣p+1) : t<p := by
  have lim := Nat.le_of_dvd (Nat.succ_pos p) td
  have ne : t≠p+1 := by have := pr.eq_two_or_odd.resolve_left p2; have := tp.eq_two_or_odd; have := pr.two_le; omega
  have neq : t≠p := by
    intro h
    exact pr.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp (h ▸ td))
  omega

private theorem finite_prefix {P : Finset ℕ} {S U C Ban L A Sq : List ℕ} {N : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2)
    (child : ∀ p∈P, ∀t : ℕ,t.Prime → t≠2 → t≠11 → t∣p+1 → t∈P ∧ ¬t*t∣p+1)
    (cut : ∀p∈P,p∉U → ∀q∈C,¬q∣p+1) (ban : ∀x∈Ban,x∉P)
    (sources : (∀x∈U,x∉C → x∈S) ∧ 2∈S ∧ 11∈S)
    (sqs : ∀q∈Sq,q.Prime ∧ q≠2 ∧ q≠11)
    (one : 1∈L) (closed : (S.all fun q => L.all fun j => decide (N+1≤j*q) || L.contains (j*q))=true)
    (listPrime : ∀ k∈L,(k-1).Prime → k-1∈A)
    (cert : A.all (fun p => U.contains p || Ban.contains p || Sq.any (fun q => decide (q*q∣p+1)))=true) :
    ∀ p∈P,p<N → p∈U := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro pm low
    by_contra absent
    have allowed (q : ℕ) (qp : q.Prime) (qd : q∣p+1) : q∈S := by
      rcases eq_or_ne q 2 with rfl|q2
      · exact sources.2.1
      rcases eq_or_ne q 11 with rfl|q11
      · exact sources.2.2
      have sub := (child p pm q qp q2 q11 qd).1
      have lt := child_lt (pr p pm).1 (pr p pm).2 qp qd
      exact sources.1 q (ih q lt sub (lt.trans low)) (fun qc => cut p pm absent q qc qd)
    have km := cover S L (N+1) one closed (p+1) (Nat.succ_pos _) (by omega) allowed
    have am : p∈A := by simpa only [Nat.add_one_sub_one] using listPrime (p+1) km (by simpa using (pr p pm).1)
    have row := List.all_eq_true.mp cert p am
    simp only [Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true,decide_eq_true_eq] at row
    rcases row with (u|b)|⟨q,qm,d⟩
    · exact absent u
    · exact ban p b pm
    · obtain ⟨qp,q2,q11⟩ := sqs q qm
      exact (child p pm q qp q2 q11 ((dvd_mul_right q q).trans d)).2 d

private theorem envelope {P : Finset ℕ} {m e : ℕ} (V : List ℕ) (N J : ℕ) (hN : 5≤N) (hJ : 5<11^J)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 20 ≤ m) (he : 6 ≤ e)
    (hm4 : m%4=2) (he4 : e%4=2)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1) = 2^(m+1)*11^e*∏ p ∈ P,p)
    (cl : ∀ p ∈ P, p<N → p ∈ V)
    (mem : ∀ q ∈ ([3,5,31,61]:List ℕ), q ∈ V)
    (num : (1+1/(2:ℚ)^20)*(1+1/(11:ℚ)^6) *
      ((∏ p ∈ V.toFinset,(1+1/(p:ℚ))) *
       ((((N:ℚ)+1)/(N-1))^(V.filter (fun q => q ∉ ([3,5,31,61]:List ℕ))).length *
         ((((N:ℚ)+1)/(N-3))^J*(11^J/(11^J-5))))) < 2) : False := by
  classical
  let D : List ℕ := [3,5,31,61]
  let Q := P.filter (fun p => p ∉ D)
  let X := V.filter (fun p => p ∉ D)
  let W := fun p : ℕ => 1+1/(p:ℚ)
  have rul := source_rules hP E hm4 he4
  obtain ⟨_,_,uniq,_⟩ := facts hP (prime_dvd_prime_pow (z:=11) (e:=e) (by decide)) E
  have sub {p : ℕ} (hp : p ∈ Q) : p ∈ P := (Finset.mem_filter.mp hp).1
  have noD {p : ℕ} (hp : p ∈ Q) : p ∉ D := (Finset.mem_filter.mp hp).2
  have clQ : ∀ p ∈ Q, p<N → p ∈ X := fun p hp h =>
    List.mem_filter.mpr ⟨cl p (sub hp) h, by simpa using noD hp⟩
  have tail := upper_tail (P:=Q) (X:=X) (N:=N) (J:=J) hN hJ
    (fun _ hp => hP _ (sub hp)) (by
      intro q hq h2 h11 p hp hd
      obtain ⟨hmem,⟨a,b,c,d⟩,_⟩ := rul p (sub hp) q hq h2 h11 hd
      refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
      intro h
      simp only [D,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h|h|h|h
      · exact noD hp (by rw [a h]; decide)
      · exact c h
      · exact noD hp (by rw [b h]; decide)
      · exact d h)
    (fun q hq h2 h11 p hp t ht => uniq q hq h2 (by simpa using h11) p (sub hp) t (sub ht)) clQ
  have ident : P.filter (fun p => p ∉ V) = Q.filter (fun p => p ∉ X) := by
    ext p
    by_cases hd : p ∈ D
    · have hv := mem p hd
      simp [Q,hd,hv]
    · simp [Q,X,hd]
  have small : ∏ p ∈ P.filter (fun p => p ∈ V), W p ≤ ∏ p ∈ V.toFinset, W p :=
    Finset.prod_le_prod_of_subset_of_one_le
      (fun _ hp => List.mem_toFinset.mpr (Finset.mem_filter.mp hp).2)
      (fun p _ => by dsimp [W]; positivity)
      (fun p _ _ => by dsimp [W]; exact le_add_of_nonneg_right (by positivity))
  have outside : ∏ p ∈ P.filter (fun p => p ∉ V), W p ≤
      (((N:ℚ)+1)/(N-1))^X.length * ((((N:ℚ)+1)/(N-3))^J*(11^J/(11^J-5))) := by
    rw [ident]
    exact tail
  have a : 1/(2:ℚ)^m ≤ 1/2^20 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) hm)
  have b : 1/(11:ℚ)^e ≤ 1/11^6 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) he)
  have seed := mul_le_mul (add_le_add_right a 1) (add_le_add_right b 1)
    (by positivity : (0:ℚ) ≤ 1+1/11^e) (by norm_num : (0:ℚ) ≤ 1+1/2^20)
  have pos : ∀ p : ℕ, 0 ≤ W p := fun p => by dsimp [W]; positivity
  have bal := balance_q hP E
  change (1+1/(2:ℚ)^m)*(1+1/(11:ℚ)^e)*(∏ p ∈ P,W p)=2 at bal
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ V) W] at bal
  have tot := mul_le_mul seed
    (mul_le_mul small outside (Finset.prod_nonneg fun p _ => pos p) (Finset.prod_nonneg fun p _ => pos p))
    (mul_nonneg (Finset.prod_nonneg fun p _ => pos p) (Finset.prod_nonneg fun p _ => pos p))
    (by norm_num)
  rw [bal] at tot
  exact (not_lt_of_ge tot) num


private theorem pick {P : Finset ℕ} {G : List ℕ} {c : ℕ} (non : G≠[])
    (divs : ∀ p∈G,c∣p+1) (unique : ∀p∈P,∀q∈P,c∣p+1 → c∣q+1 → p=q) :
    ∃ w∈G,∀p∈P,p∈G → p=w := by
  by_cases h : ∃ p∈P,p∈G
  · obtain ⟨w,wp,wg⟩ := h
    exact ⟨w,wg,fun p pp pg => unique p pp w wp (divs p pg) (divs w wg)⟩
  · refine ⟨G.head non,List.head_mem non,?_⟩
    intro p pp pg
    exact (h ⟨p,pp,pg⟩).elim

namespace C5323
private def U : List ℕ := [3,5,7,31,43,61,127,223,241,967,1783,5503,8191,16381,30271,58321,82903,117127,131071,153337,228223,240283,262111,466567,473257,493567]
private def S : List ℕ := [2,11,43,127,241,967,1783,5503,8191,16381,30271,58321,82903,117127,131071,153337,228223,240283,262111,466567,473257,493567]
private def C : List ℕ := [3,5,7,31,61,223]
private def Ban : List ℕ := [13,1933,5323]
private def L : List ℕ := [1,2,4,8,11,16,22,32,43,44,64,86,88,121,127,128,172,176,241,242,254,256,344,352,473,482,484,508,512,688,704,946,964,967,968,1016,1024,1331,1376,1397,1408,1783,1849,1892,1928,1934,1936,2032,2048,2651,2662,2752,2794,2816,3566,3698,3784,3856,3868,3872,4064,4096,5203,5302,5324,5461,5503,5504,5588,5632,7132,7396,7568,7712,7736,7744,8128,8191,8192,10363,10406,10604,10637,10648,10922,11006,11008,11176,11264,14264,14641,14792,15136,15367,15424,15472,15488,16129,16256,16381,16382,16384,19613,20339,20726,20812,21208,21274,21296,21844,22012,22016,22352,22528,28528,29161,29282,29584,30271,30272,30607,30734,30848,30944,30976,32258,32512,32762,32764,32768,39226,40678,41452,41581,41624,42416,42548,42592,43688,44024,44032,44704,45056,57056,57233,58081,58321,58322,58564,59168,60071,60533,60542,60544,61214,61468,61696,61888,61952,64516,65024,65524,65528,65536,76669,78452,79507,81356,82903,82904,83162,83248,84832,85096,85184,87376,88048,88064,89408,90101,90112,113993,114112,114466,116162,116642,116644,117007,117127,117128,118336,120142,121066,121084,121088,122428,122809,122936,123392,123776,123904,129032,130048,131048,131056,131071,131072,153337,153338,156904,159014,161051,162712,165806,165808,166324,166496,169037,169664,170192,170368,174752,176096,176128,177419,178816,180191,180202,180224,215743,223729,226441,227986,228223,228224,228932,232324,233047,233284,233288,234014,234254,234256,234823,236629,236672,240283,240284,242132,242168,242176,244856,245618,245872,246784,247552,247808,258064,260096,262096,262111,262112,262142,262144,306674,306676,313808,318028,320771,322102,325424,331612,331616,332648,332981,332992,336677,338074,339328,340384,340736,349504,352192,352213,352256,354838,357632,360382,360404,360448,429703,431486,445609,447458,452882,455972,456446,456448,457391,457864,464648,466094,466567,466568,466576,468028,468508,468512,469646,473257,473258,473344,480566,480568,484264,484336,484352,489712,491236,491744,493567,493568,495104,495616]
private def L2 : List ℕ := [4,8,11,16,22,32,43,44,64,86,88,121,127,128,172,176,241,242,254,256,344,352,473,482,484,508,512,688,704,946,964,967,968,1016,1024,1331,1376,1397,1408,1783,1849,1892,1928,1934,1936,2032,2048,2651,2662,2752,2794,2816,3566,3698,3784,3856,3868,3872,4064,4096,5203,5302,5324,5461,5503,5504,5588,5632,7132,7396,7568,7712,7736,7744,8128,8191,8192,10363,10406,10604,10637,10648,10922,11006,11008,11176,11264,14264,14641,14792,15136,15367,15424,15472,15488,16129,16256,16381,16382,16384,19613,20339,20726,20812,21208,21274,21296,21844,22012,22016,22352,22528,28528,29161,29282,29584,30271,30272,30607,30734,30848,30944,30976,32258,32512,32762,32764,32768,39226,40678,41452,41581,41624,42416,42548,42592,43688,44024,44032,44704,45056,57056,57233,58081,58321,58322,58564,59168,60071,60533,60542,60544,61214,61468,61696,61888,61952,64516,65024,65524,65528,65536,76669,78452,79507,81356,82903,82904,83162,83248,84832,85096,85184,87376,88048,88064,89408,90101,90112,113993,114112,114466,116162,116642,116644,117007,117127,117128,118336,120142,121066,121084,121088,122428,122809,122936,123392,123776,123904,129032,130048,131048,131056,131071,131072,153337,153338,156904,159014,161051,162712,165806,165808,166324,166496,169037,169664,170192,170368,174752,176096,176128,177419,178816,180191,180202,180224,215743,223729,226441,227986,228223,228224,228932,232324,233047,233284,233288,234014,234254,234256,234823,236629,236672,240283,240284,242132,242168,242176,244856,245618,245872,246784,247552,247808,258064,260096,262096,262111,262112,262142,262144,306674,306676,313808,318028,320771,322102,325424,331612,331616,332648,332981,332992,336677,338074,339328,340384,340736,349504,352192,352213,352256,354838,357632,360382,360404,360448,429703,431486,445609,447458,452882,455972,456446,456448,457391,457864,464648,466094,466567,466568,466576,468028,468508,468512,469646,473257,473258,473344,480566,480568,484264,484336,484352,489712,491236,491744,493567,493568,495104,495616]
private def A : List ℕ := [3,7,31,43,127,241,967,1933,3697,5323,5503,8191,16381,30271,32257,58321,59167,82903,117127,131071,153337,159013,228223,240283,262111,464647,466567,473257,493567]
private def Sq : List ℕ := [43,127,241]
private def G : List ℕ := [5503,30271,82903,153337,240283,473257]
private def H : List ℕ := [16381,262111]
private def cert : List (ℕ × ℕ) := [(4,0),(8,0),(11,2),(16,3),(22,3),(32,0),(43,2),(44,0),(64,3),(86,5),(88,3),(121,2),(127,2),(128,0),(172,3),(176,5),(241,2),(242,0),(254,11),(256,3),(344,7),(352,3),(473,2),(482,13),(484,3),(508,3),(512,7),(688,3),(704,19),(946,3),(964,3),(967,2),(968,0),(1016,5),(1024,3),(1331,2),(1376,5),(1397,2),(1408,3),(1783,2),(1849,2),(1892,31),(1928,41),(1934,0),(1936,3),(2032,3),(2048,23),(2651,2),(2662,3),(2752,3),(2794,3),(2816,5),(3566,5),(3698,0),(3784,3),(3856,3),(3868,3),(3872,7),(4064,17),(4096,3),(5203,2),(5302,3),(5324,0),(5461,2),(5503,2),(5504,0),(5588,37),(5632,3),(7132,3),(7396,3),(7568,7),(7712,11),(7736,5),(7744,3),(8128,3),(8191,2),(8192,0),(10363,2),(10406,5),(10604,23),(10637,2),(10648,3),(10922,67),(11006,5),(11008,3),(11176,3),(11264,7),(14264,17),(14641,2),(14792,7),(15136,3),(15367,2),(15424,3),(15472,3),(15488,17),(16129,2),(16256,5),(16381,2),(16382,0),(16384,3),(19613,2),(20339,2),(20726,5),(20812,3),(21208,3),(21274,3),(21296,5),(21844,3),(22012,3),(22016,5),(22352,7),(22528,3),(28528,3),(29161,2),(29282,7),(29584,3),(30271,2),(30272,0),(30607,2),(30734,73),(30848,109),(30944,11),(30976,3),(32258,0),(32512,3),(32762,181),(32764,3),(32768,7),(39226,3),(40678,3),(41452,3),(41581,2),(41624,107),(42416,5),(42548,157),(42592,3),(43688,7),(44024,7),(44032,3),(44704,3),(45056,5),(57056,5),(57233,2),(58081,2),(58321,2),(58322,0),(58564,3),(59168,0),(60071,2),(60533,2),(60542,13),(60544,3),(61214,41),(61468,3),(61696,3),(61888,3),(61952,41),(64516,3),(65024,7),(65524,3),(65528,7),(65536,3),(76669,2),(78452,19),(79507,2),(81356,5),(82903,2),(82904,0),(83162,13),(83248,3),(84832,3),(85096,3),(85184,7),(87376,3),(88048,3),(88064,83),(89408,29),(90101,2),(90112,3),(113993,2),(114112,3),(114466,3),(116162,17),(116642,7),(116644,3),(117007,2),(117127,2),(117128,0),(118336,3),(120142,3),(121066,3),(121084,3),(121088,19),(122428,3),(122809,2),(122936,5),(123392,163),(123776,5),(123904,3),(129032,7),(130048,3),(131048,7),(131056,3),(131071,2),(131072,0),(153337,2),(153338,0),(156904,3),(159014,0),(161051,2),(162712,3),(165806,5),(165808,3),(166324,3),(166496,5),(169037,2),(169664,13),(170192,7),(170368,3),(174752,37),(176096,5),(176128,3),(177419,2),(178816,3),(180191,2),(180202,3),(180224,229),(215743,2),(223729,2),(226441,2),(227986,3),(228223,2),(228224,0),(228932,19),(232324,3),(233047,2),(233284,3),(233288,79),(234014,13),(234254,433),(234256,3),(234823,2),(236629,2),(236672,311),(240283,2),(240284,0),(242132,17),(242168,23),(242176,3),(244856,5),(245618,23),(245872,3),(246784,3),(247552,3),(247808,7),(258064,3),(260096,5),(262096,3),(262111,2),(262112,0),(262142,11),(262144,3),(306674,73),(306676,3),(313808,13),(318028,3),(320771,2),(322102,3),(325424,7),(331612,3),(331616,5),(332648,7),(332981,2),(332992,3),(336677,2),(338074,3),(339328,3),(340384,3),(340736,5),(349504,3),(352192,3),(352213,2),(352256,5),(354838,3),(357632,43),(360382,3),(360404,383),(360448,3),(429703,2),(431486,5),(445609,2),(447458,17),(452882,11),(455972,211),(456446,5),(456448,3),(457391,2),(457864,3),(464648,0),(466094,89),(466567,2),(466568,0),(466576,3),(468028,3),(468508,3),(468512,257),(469646,5),(473257,2),(473258,0),(473344,3),(480566,5),(480568,3),(484264,3),(484336,3),(484352,7),(489712,3),(491236,3),(491744,7),(493567,2),(493568,0),(495104,7),(495616,3)]
private def V (g h : ℕ) : List ℕ := U.filter (fun p => (p∉G ∨ p=g) ∧ (p∉H ∨ p=h))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_2 : (L.all fun j => decide (500001≤j*2) || L.contains (j*2))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_11 : (L.all fun j => decide (500001≤j*11) || L.contains (j*11))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_43 : (L.all fun j => decide (500001≤j*43) || L.contains (j*43))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_127 : (L.all fun j => decide (500001≤j*127) || L.contains (j*127))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_241 : (L.all fun j => decide (500001≤j*241) || L.contains (j*241))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_967 : (L.all fun j => decide (500001≤j*967) || L.contains (j*967))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_1783 : (L.all fun j => decide (500001≤j*1783) || L.contains (j*1783))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_5503 : (L.all fun j => decide (500001≤j*5503) || L.contains (j*5503))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_8191 : (L.all fun j => decide (500001≤j*8191) || L.contains (j*8191))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_16381 : (L.all fun j => decide (500001≤j*16381) || L.contains (j*16381))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_30271 : (L.all fun j => decide (500001≤j*30271) || L.contains (j*30271))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_58321 : (L.all fun j => decide (500001≤j*58321) || L.contains (j*58321))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_82903 : (L.all fun j => decide (500001≤j*82903) || L.contains (j*82903))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_117127 : (L.all fun j => decide (500001≤j*117127) || L.contains (j*117127))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_131071 : (L.all fun j => decide (500001≤j*131071) || L.contains (j*131071))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_153337 : (L.all fun j => decide (500001≤j*153337) || L.contains (j*153337))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_228223 : (L.all fun j => decide (500001≤j*228223) || L.contains (j*228223))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_240283 : (L.all fun j => decide (500001≤j*240283) || L.contains (j*240283))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_262111 : (L.all fun j => decide (500001≤j*262111) || L.contains (j*262111))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_466567 : (L.all fun j => decide (500001≤j*466567) || L.contains (j*466567))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_473257 : (L.all fun j => decide (500001≤j*473257) || L.contains (j*473257))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_493567 : (L.all fun j => decide (500001≤j*493567) || L.contains (j*493567))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem closure : (S.all fun q => L.all fun j => decide (500001≤j*q) || L.contains (j*q))=true := by
  simp only [S,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  exact ⟨close_2,close_11,close_43,close_127,close_241,close_967,close_1783,close_5503,close_8191,close_16381,close_30271,close_58321,close_82903,close_117127,close_131071,close_153337,close_228223,close_240283,close_262111,close_466567,close_473257,close_493567⟩
private def inequality (g h : ℕ) : Prop := ([3,5,31,61]:List ℕ).all (fun p => (V g h).contains p)=true ∧
       (1+1/(2:ℚ)^20)*(1+1/(11:ℚ)^6)*((∏p∈(V g h).toFinset,(1+1/(p:ℚ)))*
       ((((500000:ℚ)+1)/(500000-1))^((V g h).filter (fun q => q∉([3,5,31,61]:List ℕ))).length*
       ((((500000:ℚ)+1)/(500000-3))^6*(11^6/(11^6-5))))) <2
private instance (g h : ℕ) : Decidable (inequality g h) := by unfold inequality; infer_instance
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_5503_16381 : decide (inequality 5503 16381)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_5503_262111 : decide (inequality 5503 262111)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bounds_5503 : (H.all fun h => decide (inequality 5503 h))=true := by
  simp only [H,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  exact ⟨bound_5503_16381,bound_5503_262111⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_30271_16381 : decide (inequality 30271 16381)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_30271_262111 : decide (inequality 30271 262111)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bounds_30271 : (H.all fun h => decide (inequality 30271 h))=true := by
  simp only [H,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  exact ⟨bound_30271_16381,bound_30271_262111⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_82903_16381 : decide (inequality 82903 16381)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_82903_262111 : decide (inequality 82903 262111)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bounds_82903 : (H.all fun h => decide (inequality 82903 h))=true := by
  simp only [H,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  exact ⟨bound_82903_16381,bound_82903_262111⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_153337_16381 : decide (inequality 153337 16381)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_153337_262111 : decide (inequality 153337 262111)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bounds_153337 : (H.all fun h => decide (inequality 153337 h))=true := by
  simp only [H,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  exact ⟨bound_153337_16381,bound_153337_262111⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_240283_16381 : decide (inequality 240283 16381)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_240283_262111 : decide (inequality 240283 262111)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bounds_240283 : (H.all fun h => decide (inequality 240283 h))=true := by
  simp only [H,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  exact ⟨bound_240283_16381,bound_240283_262111⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_473257_16381 : decide (inequality 473257 16381)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_473257_262111 : decide (inequality 473257 262111)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bounds_473257 : (H.all fun h => decide (inequality 473257 h))=true := by
  simp only [H,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  exact ⟨bound_473257_16381,bound_473257_262111⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem allBounds : (G.all fun g => H.all fun h => decide (inequality g h))=true := by
  simp only [G,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  exact ⟨bounds_5503,bounds_30271,bounds_82903,bounds_153337,bounds_240283,bounds_473257⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
theorem restricted {P : Finset ℕ} {a b : ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (no13 : 13∉P) (no1933 : 1933∉P) (c223 : 223∈P) (c1783 : 1783∈P)
    (a20 : 20≤a) (b6 : 6≤b) (ha : a%4=2) (hb : b%4=2)
    (E : (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p)) : 5323∈P := by
  by_contra absent
  have rules := source_rules pr E ha hb
  obtain ⟨_,_,unique,_⟩ := facts pr (prime_dvd_prime_pow (z:=11) (e:=b) (by decide)) E
  have cut : ∀p∈P,p∉U → ∀q∈C,¬q∣p+1 := by
    intro p pm nu q qc dvd
    have primes : ∀x∈C,x.Prime ∧ x≠2 ∧ x≠11 := by decide +kernel
    obtain ⟨qp,q2,q11⟩ := primes q qc
    obtain ⟨_,⟨h3,h31,h5,h61⟩,_⟩ := rules p pm q qp q2 q11 dvd
    simp only [C,List.mem_cons,List.not_mem_nil,or_false] at qc
    rcases qc with rfl|rfl|rfl|rfl|rfl|rfl
    · exact nu ((h3 rfl) ▸ (by decide : 5∈U))
    · exact h5 rfl
    · have e := unique 7 (by decide) (by decide) (by decide) p pm 223 c223 dvd (by decide)
      exact nu (e ▸ (by decide : 223∈U))
    · exact nu ((h31 rfl) ▸ (by decide : 61∈U))
    · exact h61 rfl
    · have e := unique 223 (by norm_num) (by decide) (by decide) p pm 1783 c1783 dvd (by decide)
      exact nu (e ▸ (by decide : 1783∈U))
  have ban (x : ℕ) (xm : x∈Ban) : x∉P := by
    simp only [Ban,List.mem_cons,List.not_mem_nil,or_false] at xm
    rcases xm with rfl|rfl|rfl <;> assumption
  have sourceRow : U.all (fun x => decide (x∉C → x∈S))=true := by decide +kernel
  have squareRow : Sq.all (fun q => decide (q.Prime ∧ q≠2 ∧ q≠11))=true := by decide +kernel
  have ar : ∀k∈L,(k-1).Prime → k-1∈A := by
    intro k km kp
    have filter : L.filter (fun k => 2<k) = L2 := by decide +kernel
    have ln : k∈L2 := by rw [←filter]; exact List.mem_filter.mpr ⟨km,by simp; have := kp.two_le; omega⟩
    simpa only [one_mul] using prime_list 1 A L2 cert (by decide +kernel) (by decide +kernel) ln (by simpa using kp)
  have cl := finite_prefix (N:=500000) (S:=S) (U:=U) (C:=C) (Ban:=Ban) (L:=L) (A:=A) (Sq:=Sq) pr (fun p pm q qp q2 q11 d => ⟨(rules p pm q qp q2 q11 d).1,(rules p pm q qp q2 q11 d).2.2⟩)
    cut ban ⟨fun x xm => of_decide_eq_true (List.all_eq_true.mp sourceRow x xm),by decide,by decide⟩
    (fun q qm => of_decide_eq_true (List.all_eq_true.mp squareRow q qm))
    (by decide : 1∈L) closure ar (by decide +kernel)
  have gd : G.all (fun p => decide (43∣p+1))=true := by decide +kernel
  have hd : H.all (fun p => decide (8191∣p+1))=true := by decide +kernel
  obtain ⟨g,gm,guni⟩ := pick (P:=P) (by decide : G≠[]) (fun p pm => of_decide_eq_true (List.all_eq_true.mp gd p pm))
    (unique 43 (by norm_num) (by decide) (by decide))
  obtain ⟨h,hm,huni⟩ := pick (P:=P) (by decide : H≠[]) (fun p pm => of_decide_eq_true (List.all_eq_true.mp hd p pm))
    (unique 8191 (by norm_num) (by decide) (by decide))
  have bounded : ∀p∈P,p<500000 → p∈V g h := by
    intro p pm lim
    apply List.mem_filter.mpr
    refine ⟨cl p pm lim,?_⟩
    simpa only [decide_eq_true_eq] using (show (p∉G ∨ p=g) ∧ (p∉H ∨ p=h) from
      ⟨(em (p∈G)).imp (guni p pm) id |>.symm,(em (p∈H)).imp (huni p pm) id |>.symm⟩)
  have config := allBounds
  have row := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp config g gm) h hm)
  exact envelope (V g h) 500000 6 (by decide) (by decide) pr a20 b6 ha hb E bounded
    (fun p pm => List.contains_iff_mem.mp (List.all_eq_true.mp row.1 p pm)) row.2

end C5323

namespace C5503
private def U : List ℕ := [3,5,7,31,43,61,127,223,241,967,1783,5323,8191,16381,30271,58321,82903,117127,131071,153337,228223,234211,240283,262111,466567,468421,493567,524221,524287,665983,676147,680767,699007,720763,915727]
private def S : List ℕ := [2,11,43,127,241,967,1783,5323,8191,16381,30271,58321,82903,117127,131071,153337,228223,234211,240283,262111,466567,468421,493567,524221,524287,665983,676147,680767,699007,720763,915727]
private def C : List ℕ := [3,5,7,31,61,223]
private def Ban : List ℕ := [13,1933,5503]
private def L : List ℕ := [1,2,4,8,11,16,22,32,43,44,64,86,88,121,127,128,172,176,241,242,254,256,344,352,473,482,484,508,512,688,704,946,964,967,968,1016,1024,1331,1376,1397,1408,1783,1849,1892,1928,1934,1936,2032,2048,2651,2662,2752,2794,2816,3566,3698,3784,3856,3868,3872,4064,4096,5203,5302,5323,5324,5461,5504,5588,5632,7132,7396,7568,7712,7736,7744,8128,8191,8192,10363,10406,10604,10637,10646,10648,10922,11008,11176,11264,14264,14641,14792,15136,15367,15424,15472,15488,16129,16256,16381,16382,16384,19613,20339,20726,20812,21208,21274,21292,21296,21844,22016,22352,22528,28528,29161,29282,29584,30271,30272,30607,30734,30848,30944,30976,32258,32512,32762,32764,32768,39226,40678,41452,41581,41624,42416,42548,42584,42592,43688,44032,44704,45056,57056,57233,58081,58321,58322,58553,58564,59168,60071,60542,60544,61214,61468,61696,61888,61952,64516,65024,65524,65528,65536,76669,78452,79507,81356,82903,82904,83162,83248,84832,85096,85168,85184,87376,88064,89408,90101,90112,113993,114112,114466,116162,116642,116644,117007,117106,117127,117128,118336,120142,121084,121088,122428,122809,122936,123392,123776,123904,129032,130048,131048,131056,131071,131072,153337,153338,156904,159014,161051,162712,165806,165808,166324,166496,169037,169664,170192,170336,170368,174752,176128,177419,178816,180191,180202,180224,215743,223729,226441,227986,228223,228224,228889,228932,232324,233047,233284,233288,234014,234211,234212,234254,234256,234823,236672,240283,240284,242168,242176,244856,245618,245872,246784,247552,247808,258064,260096,262096,262111,262112,262142,262144,306674,306676,313808,318028,320771,322102,325424,331612,331616,332648,332981,332992,336677,338074,339328,340384,340672,340736,349504,352213,352256,354838,357632,360382,360404,360448,429703,431486,445609,447458,452882,455972,456446,456448,457391,457778,457864,464648,466094,466567,466568,466576,468028,468421,468422,468424,468508,468512,469646,473344,480566,480568,484336,484352,489712,491236,491744,493567,493568,495104,495616,516128,520192,524192,524221,524222,524224,524284,524287,524288,613348,613352,627616,629563,636056,638891,641531,641542,644083,644204,650848,660781,663224,663232,665296,665962,665983,665984,673354,676021,676147,676148,678656,680767,680768,681344,681472,693547,699007,699008,704383,704426,704512,709676,715264,720763,720764,720808,720896,843359,859406,862972,874577,891218,894916,905764,911933,911944,912892,912896,914782,915556,915727,915728]
private def L2 : List ℕ := [4,8,11,16,22,32,43,44,64,86,88,121,127,128,172,176,241,242,254,256,344,352,473,482,484,508,512,688,704,946,964,967,968,1016,1024,1331,1376,1397,1408,1783,1849,1892,1928,1934,1936,2032,2048,2651,2662,2752,2794,2816,3566,3698,3784,3856,3868,3872,4064,4096,5203,5302,5323,5324,5461,5504,5588,5632,7132,7396,7568,7712,7736,7744,8128,8191,8192,10363,10406,10604,10637,10646,10648,10922,11008,11176,11264,14264,14641,14792,15136,15367,15424,15472,15488,16129,16256,16381,16382,16384,19613,20339,20726,20812,21208,21274,21292,21296,21844,22016,22352,22528,28528,29161,29282,29584,30271,30272,30607,30734,30848,30944,30976,32258,32512,32762,32764,32768,39226,40678,41452,41581,41624,42416,42548,42584,42592,43688,44032,44704,45056,57056,57233,58081,58321,58322,58553,58564,59168,60071,60542,60544,61214,61468,61696,61888,61952,64516,65024,65524,65528,65536,76669,78452,79507,81356,82903,82904,83162,83248,84832,85096,85168,85184,87376,88064,89408,90101,90112,113993,114112,114466,116162,116642,116644,117007,117106,117127,117128,118336,120142,121084,121088,122428,122809,122936,123392,123776,123904,129032,130048,131048,131056,131071,131072,153337,153338,156904,159014,161051,162712,165806,165808,166324,166496,169037,169664,170192,170336,170368,174752,176128,177419,178816,180191,180202,180224,215743,223729,226441,227986,228223,228224,228889,228932,232324,233047,233284,233288,234014,234211,234212,234254,234256,234823,236672,240283,240284,242168,242176,244856,245618,245872,246784,247552,247808,258064,260096,262096,262111,262112,262142,262144,306674,306676,313808,318028,320771,322102,325424,331612,331616,332648,332981,332992,336677,338074,339328,340384,340672,340736,349504,352213,352256,354838,357632,360382,360404,360448,429703,431486,445609,447458,452882,455972,456446,456448,457391,457778,457864,464648,466094,466567,466568,466576,468028,468421,468422,468424,468508,468512,469646,473344,480566,480568,484336,484352,489712,491236,491744,493567,493568,495104,495616,516128,520192,524192,524221,524222,524224,524284,524287,524288,613348,613352,627616,629563,636056,638891,641531,641542,644083,644204,650848,660781,663224,663232,665296,665962,665983,665984,673354,676021,676147,676148,678656,680767,680768,681344,681472,693547,699007,699008,704383,704426,704512,709676,715264,720763,720764,720808,720896,843359,859406,862972,874577,891218,894916,905764,911933,911944,912892,912896,914782,915556,915727,915728]
private def A : List ℕ := [3,7,31,43,127,241,967,1933,3697,5323,5503,8191,16381,30271,32257,58321,59167,82903,117127,131071,153337,159013,228223,234211,240283,262111,464647,466567,468421,493567,516127,524221,524287,665983,676147,680767,699007,720763,915727]
private def Sq : List ℕ := [43,127,241]
private def G : List ℕ := [30271,82903,153337,240283,665983,699007,915727]
private def H : List ℕ := [16381,262111]
private def cert : List (ℕ × ℕ) := [(4,0),(8,0),(11,2),(16,3),(22,3),(32,0),(43,2),(44,0),(64,3),(86,5),(88,3),(121,2),(127,2),(128,0),(172,3),(176,5),(241,2),(242,0),(254,11),(256,3),(344,7),(352,3),(473,2),(482,13),(484,3),(508,3),(512,7),(688,3),(704,19),(946,3),(964,3),(967,2),(968,0),(1016,5),(1024,3),(1331,2),(1376,5),(1397,2),(1408,3),(1783,2),(1849,2),(1892,31),(1928,41),(1934,0),(1936,3),(2032,3),(2048,23),(2651,2),(2662,3),(2752,3),(2794,3),(2816,5),(3566,5),(3698,0),(3784,3),(3856,3),(3868,3),(3872,7),(4064,17),(4096,3),(5203,2),(5302,3),(5323,2),(5324,0),(5461,2),(5504,0),(5588,37),(5632,3),(7132,3),(7396,3),(7568,7),(7712,11),(7736,5),(7744,3),(8128,3),(8191,2),(8192,0),(10363,2),(10406,5),(10604,23),(10637,2),(10646,5),(10648,3),(10922,67),(11008,3),(11176,3),(11264,7),(14264,17),(14641,2),(14792,7),(15136,3),(15367,2),(15424,3),(15472,3),(15488,17),(16129,2),(16256,5),(16381,2),(16382,0),(16384,3),(19613,2),(20339,2),(20726,5),(20812,3),(21208,3),(21274,3),(21292,3),(21296,5),(21844,3),(22016,5),(22352,7),(22528,3),(28528,3),(29161,2),(29282,7),(29584,3),(30271,2),(30272,0),(30607,2),(30734,73),(30848,109),(30944,11),(30976,3),(32258,0),(32512,3),(32762,181),(32764,3),(32768,7),(39226,3),(40678,3),(41452,3),(41581,2),(41624,107),(42416,5),(42548,157),(42584,97),(42592,3),(43688,7),(44032,3),(44704,3),(45056,5),(57056,5),(57233,2),(58081,2),(58321,2),(58322,0),(58553,2),(58564,3),(59168,0),(60071,2),(60542,13),(60544,3),(61214,41),(61468,3),(61696,3),(61888,3),(61952,41),(64516,3),(65024,7),(65524,3),(65528,7),(65536,3),(76669,2),(78452,19),(79507,2),(81356,5),(82903,2),(82904,0),(83162,13),(83248,3),(84832,3),(85096,3),(85168,3),(85184,7),(87376,3),(88064,83),(89408,29),(90101,2),(90112,3),(113993,2),(114112,3),(114466,3),(116162,17),(116642,7),(116644,3),(117007,2),(117106,3),(117127,2),(117128,0),(118336,3),(120142,3),(121084,3),(121088,19),(122428,3),(122809,2),(122936,5),(123392,163),(123776,5),(123904,3),(129032,7),(130048,3),(131048,7),(131056,3),(131071,2),(131072,0),(153337,2),(153338,0),(156904,3),(159014,0),(161051,2),(162712,3),(165806,5),(165808,3),(166324,3),(166496,5),(169037,2),(169664,13),(170192,7),(170336,5),(170368,3),(174752,37),(176128,3),(177419,2),(178816,3),(180191,2),(180202,3),(180224,229),(215743,2),(223729,2),(226441,2),(227986,3),(228223,2),(228224,0),(228889,2),(228932,19),(232324,3),(233047,2),(233284,3),(233288,79),(234014,13),(234211,2),(234212,0),(234254,433),(234256,3),(234823,2),(236672,311),(240283,2),(240284,0),(242168,23),(242176,3),(244856,5),(245618,23),(245872,3),(246784,3),(247552,3),(247808,7),(258064,3),(260096,5),(262096,3),(262111,2),(262112,0),(262142,11),(262144,3),(306674,73),(306676,3),(313808,13),(318028,3),(320771,2),(322102,3),(325424,7),(331612,3),(331616,5),(332648,7),(332981,2),(332992,3),(336677,2),(338074,3),(339328,3),(340384,3),(340672,3),(340736,5),(349504,3),(352213,2),(352256,5),(354838,3),(357632,43),(360382,3),(360404,383),(360448,3),(429703,2),(431486,5),(445609,2),(447458,17),(452882,11),(455972,211),(456446,5),(456448,3),(457391,2),(457778,31),(457864,3),(464648,0),(466094,89),(466567,2),(466568,0),(466576,3),(468028,3),(468421,2),(468422,0),(468424,3),(468508,3),(468512,257),(469646,5),(473344,3),(480566,5),(480568,3),(484336,3),(484352,7),(489712,3),(491236,3),(491744,7),(493567,2),(493568,0),(495104,7),(495616,3),(516128,0),(520192,3),(524192,19),(524221,2),(524222,0),(524224,3),(524284,3),(524287,2),(524288,0),(613348,3),(613352,577),(627616,3),(629563,2),(636056,5),(638891,2),(641531,2),(641542,3),(644083,2),(644204,7),(650848,3),(660781,2),(663224,11),(663232,3),(665296,3),(665962,3),(665983,2),(665984,0),(673354,3),(676021,2),(676147,2),(676148,0),(678656,5),(680767,2),(680768,0),(681344,13),(681472,3),(693547,2),(699007,2),(699008,0),(704383,2),(704426,5),(704512,3),(709676,5),(715264,3),(720763,2),(720764,0),(720808,3),(720896,5),(843359,2),(859406,5),(862972,3),(874577,2),(891218,41),(894916,3),(905764,3),(911933,2),(911944,3),(912892,3),(912896,5),(914782,3),(915556,3),(915727,2),(915728,0)]
private def V (g h : ℕ) : List ℕ := U.filter (fun p => (p∉G ∨ p=g) ∧ (p∉H ∨ p=h))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_2 : (L.all fun j => decide (920001≤j*2) || L.contains (j*2))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_11 : (L.all fun j => decide (920001≤j*11) || L.contains (j*11))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_43 : (L.all fun j => decide (920001≤j*43) || L.contains (j*43))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_127 : (L.all fun j => decide (920001≤j*127) || L.contains (j*127))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_241 : (L.all fun j => decide (920001≤j*241) || L.contains (j*241))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_967 : (L.all fun j => decide (920001≤j*967) || L.contains (j*967))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_1783 : (L.all fun j => decide (920001≤j*1783) || L.contains (j*1783))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_5323 : (L.all fun j => decide (920001≤j*5323) || L.contains (j*5323))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_8191 : (L.all fun j => decide (920001≤j*8191) || L.contains (j*8191))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_16381 : (L.all fun j => decide (920001≤j*16381) || L.contains (j*16381))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_30271 : (L.all fun j => decide (920001≤j*30271) || L.contains (j*30271))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_58321 : (L.all fun j => decide (920001≤j*58321) || L.contains (j*58321))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_82903 : (L.all fun j => decide (920001≤j*82903) || L.contains (j*82903))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_117127 : (L.all fun j => decide (920001≤j*117127) || L.contains (j*117127))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_131071 : (L.all fun j => decide (920001≤j*131071) || L.contains (j*131071))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_153337 : (L.all fun j => decide (920001≤j*153337) || L.contains (j*153337))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_228223 : (L.all fun j => decide (920001≤j*228223) || L.contains (j*228223))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_234211 : (L.all fun j => decide (920001≤j*234211) || L.contains (j*234211))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_240283 : (L.all fun j => decide (920001≤j*240283) || L.contains (j*240283))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_262111 : (L.all fun j => decide (920001≤j*262111) || L.contains (j*262111))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_466567 : (L.all fun j => decide (920001≤j*466567) || L.contains (j*466567))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_468421 : (L.all fun j => decide (920001≤j*468421) || L.contains (j*468421))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_493567 : (L.all fun j => decide (920001≤j*493567) || L.contains (j*493567))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_524221 : (L.all fun j => decide (920001≤j*524221) || L.contains (j*524221))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_524287 : (L.all fun j => decide (920001≤j*524287) || L.contains (j*524287))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_665983 : (L.all fun j => decide (920001≤j*665983) || L.contains (j*665983))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_676147 : (L.all fun j => decide (920001≤j*676147) || L.contains (j*676147))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_680767 : (L.all fun j => decide (920001≤j*680767) || L.contains (j*680767))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_699007 : (L.all fun j => decide (920001≤j*699007) || L.contains (j*699007))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_720763 : (L.all fun j => decide (920001≤j*720763) || L.contains (j*720763))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_915727 : (L.all fun j => decide (920001≤j*915727) || L.contains (j*915727))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem closure : (S.all fun q => L.all fun j => decide (920001≤j*q) || L.contains (j*q))=true := by
  simp only [S,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  exact ⟨close_2,close_11,close_43,close_127,close_241,close_967,close_1783,close_5323,close_8191,close_16381,close_30271,close_58321,close_82903,close_117127,close_131071,close_153337,close_228223,close_234211,close_240283,close_262111,close_466567,close_468421,close_493567,close_524221,close_524287,close_665983,close_676147,close_680767,close_699007,close_720763,close_915727⟩
private def inequality (g h : ℕ) : Prop := ([3,5,31,61]:List ℕ).all (fun p => (V g h).contains p)=true ∧
       (1+1/(2:ℚ)^20)*(1+1/(11:ℚ)^6)*((∏p∈(V g h).toFinset,(1+1/(p:ℚ)))*
       ((((920000:ℚ)+1)/(920000-1))^((V g h).filter (fun q => q∉([3,5,31,61]:List ℕ))).length*
       ((((920000:ℚ)+1)/(920000-3))^6*(11^6/(11^6-5))))) <2
private instance (g h : ℕ) : Decidable (inequality g h) := by unfold inequality; infer_instance
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_30271_16381 : decide (inequality 30271 16381)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_30271_262111 : decide (inequality 30271 262111)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bounds_30271 : (H.all fun h => decide (inequality 30271 h))=true := by
  simp only [H,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  exact ⟨bound_30271_16381,bound_30271_262111⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_82903_16381 : decide (inequality 82903 16381)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_82903_262111 : decide (inequality 82903 262111)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bounds_82903 : (H.all fun h => decide (inequality 82903 h))=true := by
  simp only [H,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  exact ⟨bound_82903_16381,bound_82903_262111⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_153337_16381 : decide (inequality 153337 16381)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_153337_262111 : decide (inequality 153337 262111)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bounds_153337 : (H.all fun h => decide (inequality 153337 h))=true := by
  simp only [H,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  exact ⟨bound_153337_16381,bound_153337_262111⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_240283_16381 : decide (inequality 240283 16381)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_240283_262111 : decide (inequality 240283 262111)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bounds_240283 : (H.all fun h => decide (inequality 240283 h))=true := by
  simp only [H,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  exact ⟨bound_240283_16381,bound_240283_262111⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_665983_16381 : decide (inequality 665983 16381)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_665983_262111 : decide (inequality 665983 262111)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bounds_665983 : (H.all fun h => decide (inequality 665983 h))=true := by
  simp only [H,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  exact ⟨bound_665983_16381,bound_665983_262111⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_699007_16381 : decide (inequality 699007 16381)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_699007_262111 : decide (inequality 699007 262111)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bounds_699007 : (H.all fun h => decide (inequality 699007 h))=true := by
  simp only [H,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  exact ⟨bound_699007_16381,bound_699007_262111⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_915727_16381 : decide (inequality 915727 16381)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_915727_262111 : decide (inequality 915727 262111)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bounds_915727 : (H.all fun h => decide (inequality 915727 h))=true := by
  simp only [H,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  exact ⟨bound_915727_16381,bound_915727_262111⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem allBounds : (G.all fun g => H.all fun h => decide (inequality g h))=true := by
  simp only [G,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  exact ⟨bounds_30271,bounds_82903,bounds_153337,bounds_240283,bounds_665983,bounds_699007,bounds_915727⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
theorem restricted {P : Finset ℕ} {a b : ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (no13 : 13∉P) (no1933 : 1933∉P) (c223 : 223∈P) (c1783 : 1783∈P)
    (a20 : 20≤a) (b6 : 6≤b) (ha : a%4=2) (hb : b%4=2)
    (E : (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p)) : 5503∈P := by
  by_contra absent
  have rules := source_rules pr E ha hb
  obtain ⟨_,_,unique,_⟩ := facts pr (prime_dvd_prime_pow (z:=11) (e:=b) (by decide)) E
  have cut : ∀p∈P,p∉U → ∀q∈C,¬q∣p+1 := by
    intro p pm nu q qc dvd
    have primes : ∀x∈C,x.Prime ∧ x≠2 ∧ x≠11 := by decide +kernel
    obtain ⟨qp,q2,q11⟩ := primes q qc
    obtain ⟨_,⟨h3,h31,h5,h61⟩,_⟩ := rules p pm q qp q2 q11 dvd
    simp only [C,List.mem_cons,List.not_mem_nil,or_false] at qc
    rcases qc with rfl|rfl|rfl|rfl|rfl|rfl
    · exact nu ((h3 rfl) ▸ (by decide : 5∈U))
    · exact h5 rfl
    · have e := unique 7 (by decide) (by decide) (by decide) p pm 223 c223 dvd (by decide)
      exact nu (e ▸ (by decide : 223∈U))
    · exact nu ((h31 rfl) ▸ (by decide : 61∈U))
    · exact h61 rfl
    · have e := unique 223 (by norm_num) (by decide) (by decide) p pm 1783 c1783 dvd (by decide)
      exact nu (e ▸ (by decide : 1783∈U))
  have ban (x : ℕ) (xm : x∈Ban) : x∉P := by
    simp only [Ban,List.mem_cons,List.not_mem_nil,or_false] at xm
    rcases xm with rfl|rfl|rfl <;> assumption
  have sourceRow : U.all (fun x => decide (x∉C → x∈S))=true := by decide +kernel
  have squareRow : Sq.all (fun q => decide (q.Prime ∧ q≠2 ∧ q≠11))=true := by decide +kernel
  have ar : ∀k∈L,(k-1).Prime → k-1∈A := by
    intro k km kp
    have filter : L.filter (fun k => 2<k) = L2 := by decide +kernel
    have ln : k∈L2 := by rw [←filter]; exact List.mem_filter.mpr ⟨km,by simp; have := kp.two_le; omega⟩
    simpa only [one_mul] using prime_list 1 A L2 cert (by decide +kernel) (by decide +kernel) ln (by simpa using kp)
  have cl := finite_prefix (N:=920000) (S:=S) (U:=U) (C:=C) (Ban:=Ban) (L:=L) (A:=A) (Sq:=Sq) pr (fun p pm q qp q2 q11 d => ⟨(rules p pm q qp q2 q11 d).1,(rules p pm q qp q2 q11 d).2.2⟩)
    cut ban ⟨fun x xm => of_decide_eq_true (List.all_eq_true.mp sourceRow x xm),by decide,by decide⟩
    (fun q qm => of_decide_eq_true (List.all_eq_true.mp squareRow q qm))
    (by decide : 1∈L) closure ar (by decide +kernel)
  have gd : G.all (fun p => decide (43∣p+1))=true := by decide +kernel
  have hd : H.all (fun p => decide (8191∣p+1))=true := by decide +kernel
  obtain ⟨g,gm,guni⟩ := pick (P:=P) (by decide : G≠[]) (fun p pm => of_decide_eq_true (List.all_eq_true.mp gd p pm))
    (unique 43 (by norm_num) (by decide) (by decide))
  obtain ⟨h,hm,huni⟩ := pick (P:=P) (by decide : H≠[]) (fun p pm => of_decide_eq_true (List.all_eq_true.mp hd p pm))
    (unique 8191 (by norm_num) (by decide) (by decide))
  have bounded : ∀p∈P,p<920000 → p∈V g h := by
    intro p pm lim
    apply List.mem_filter.mpr
    refine ⟨cl p pm lim,?_⟩
    simpa only [decide_eq_true_eq] using (show (p∉G ∨ p=g) ∧ (p∉H ∨ p=h) from
      ⟨(em (p∈G)).imp (guni p pm) id |>.symm,(em (p∈H)).imp (huni p pm) id |>.symm⟩)
  have config := allBounds
  have row := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp config g gm) h hm)
  exact envelope (V g h) 920000 6 (by decide) (by decide) pr a20 b6 ha hb E bounded
    (fun p pm => List.contains_iff_mem.mp (List.all_eq_true.mp row.1 p pm)) row.2

end C5503

namespace C8191
private def U : List ℕ := [3,5,7,31,43,61,127,223,241,967,1783,5323,5503,30271,58321,82903,117127,131071,153337,228223,234211,240283,466567,468421,473257,493567]
private def S : List ℕ := [2,11,43,127,241,967,1783,5323,5503,30271,58321,82903,117127,131071,153337,228223,234211,240283,466567,468421,473257,493567]
private def C : List ℕ := [3,5,7,31,61,223]
private def Ban : List ℕ := [13,1933,8191]
private def L : List ℕ := [1,2,4,8,11,16,22,32,43,44,64,86,88,121,127,128,172,176,241,242,254,256,344,352,473,482,484,508,512,688,704,946,964,967,968,1016,1024,1331,1376,1397,1408,1783,1849,1892,1928,1934,1936,2032,2048,2651,2662,2752,2794,2816,3566,3698,3784,3856,3868,3872,4064,4096,5203,5302,5323,5324,5461,5503,5504,5588,5632,7132,7396,7568,7712,7736,7744,8128,8192,10363,10406,10604,10637,10646,10648,10922,11006,11008,11176,11264,14264,14641,14792,15136,15367,15424,15472,15488,16129,16256,16384,19613,20339,20726,20812,21208,21274,21292,21296,21844,22012,22016,22352,22528,28528,29161,29282,29584,30271,30272,30607,30734,30848,30944,30976,32258,32512,32768,39226,40678,41452,41581,41624,42416,42548,42584,42592,43688,44024,44032,44704,45056,57056,57233,58081,58321,58322,58553,58564,59168,60071,60533,60542,60544,61214,61468,61696,61888,61952,64516,65024,65536,76669,78452,79507,81356,82903,82904,83162,83248,84832,85096,85168,85184,87376,88048,88064,89408,90112,113993,114112,114466,116162,116642,116644,117007,117106,117127,117128,118336,120142,121066,121084,121088,122428,122809,122936,123392,123776,123904,129032,130048,131071,131072,153337,153338,156904,159014,161051,162712,165806,165808,166324,166496,169037,169664,170192,170336,170368,174752,176096,176128,177419,178816,180224,215743,223729,226441,227986,228223,228224,228889,228932,232324,233047,233284,233288,234014,234211,234212,234254,234256,234823,236629,236672,240283,240284,242132,242168,242176,244856,245618,245872,246784,247552,247808,258064,260096,262142,262144,306674,306676,313808,318028,320771,322102,325424,331612,331616,332648,332981,332992,336677,338074,339328,340384,340672,340736,349504,352192,352256,354838,357632,360448,429703,431486,445609,447458,452882,455972,456446,456448,457391,457778,457864,464648,466094,466567,466568,466576,468028,468421,468422,468424,468508,468512,469646,473257,473258,473344,480566,480568,484264,484336,484352,489712,491236,491744,493567,493568,495104,495616]
private def L2 : List ℕ := [4,8,11,16,22,32,43,44,64,86,88,121,127,128,172,176,241,242,254,256,344,352,473,482,484,508,512,688,704,946,964,967,968,1016,1024,1331,1376,1397,1408,1783,1849,1892,1928,1934,1936,2032,2048,2651,2662,2752,2794,2816,3566,3698,3784,3856,3868,3872,4064,4096,5203,5302,5323,5324,5461,5503,5504,5588,5632,7132,7396,7568,7712,7736,7744,8128,8192,10363,10406,10604,10637,10646,10648,10922,11006,11008,11176,11264,14264,14641,14792,15136,15367,15424,15472,15488,16129,16256,16384,19613,20339,20726,20812,21208,21274,21292,21296,21844,22012,22016,22352,22528,28528,29161,29282,29584,30271,30272,30607,30734,30848,30944,30976,32258,32512,32768,39226,40678,41452,41581,41624,42416,42548,42584,42592,43688,44024,44032,44704,45056,57056,57233,58081,58321,58322,58553,58564,59168,60071,60533,60542,60544,61214,61468,61696,61888,61952,64516,65024,65536,76669,78452,79507,81356,82903,82904,83162,83248,84832,85096,85168,85184,87376,88048,88064,89408,90112,113993,114112,114466,116162,116642,116644,117007,117106,117127,117128,118336,120142,121066,121084,121088,122428,122809,122936,123392,123776,123904,129032,130048,131071,131072,153337,153338,156904,159014,161051,162712,165806,165808,166324,166496,169037,169664,170192,170336,170368,174752,176096,176128,177419,178816,180224,215743,223729,226441,227986,228223,228224,228889,228932,232324,233047,233284,233288,234014,234211,234212,234254,234256,234823,236629,236672,240283,240284,242132,242168,242176,244856,245618,245872,246784,247552,247808,258064,260096,262142,262144,306674,306676,313808,318028,320771,322102,325424,331612,331616,332648,332981,332992,336677,338074,339328,340384,340672,340736,349504,352192,352256,354838,357632,360448,429703,431486,445609,447458,452882,455972,456446,456448,457391,457778,457864,464648,466094,466567,466568,466576,468028,468421,468422,468424,468508,468512,469646,473257,473258,473344,480566,480568,484264,484336,484352,489712,491236,491744,493567,493568,495104,495616]
private def A : List ℕ := [3,7,31,43,127,241,967,1933,3697,5323,5503,8191,30271,32257,58321,59167,82903,117127,131071,153337,159013,228223,234211,240283,464647,466567,468421,473257,493567]
private def Sq : List ℕ := [43,127,241]
private def G : List ℕ := [5503,30271,82903,153337,240283,473257]
private def H : List ℕ := [223]
private def cert : List (ℕ × ℕ) := [(4,0),(8,0),(11,2),(16,3),(22,3),(32,0),(43,2),(44,0),(64,3),(86,5),(88,3),(121,2),(127,2),(128,0),(172,3),(176,5),(241,2),(242,0),(254,11),(256,3),(344,7),(352,3),(473,2),(482,13),(484,3),(508,3),(512,7),(688,3),(704,19),(946,3),(964,3),(967,2),(968,0),(1016,5),(1024,3),(1331,2),(1376,5),(1397,2),(1408,3),(1783,2),(1849,2),(1892,31),(1928,41),(1934,0),(1936,3),(2032,3),(2048,23),(2651,2),(2662,3),(2752,3),(2794,3),(2816,5),(3566,5),(3698,0),(3784,3),(3856,3),(3868,3),(3872,7),(4064,17),(4096,3),(5203,2),(5302,3),(5323,2),(5324,0),(5461,2),(5503,2),(5504,0),(5588,37),(5632,3),(7132,3),(7396,3),(7568,7),(7712,11),(7736,5),(7744,3),(8128,3),(8192,0),(10363,2),(10406,5),(10604,23),(10637,2),(10646,5),(10648,3),(10922,67),(11006,5),(11008,3),(11176,3),(11264,7),(14264,17),(14641,2),(14792,7),(15136,3),(15367,2),(15424,3),(15472,3),(15488,17),(16129,2),(16256,5),(16384,3),(19613,2),(20339,2),(20726,5),(20812,3),(21208,3),(21274,3),(21292,3),(21296,5),(21844,3),(22012,3),(22016,5),(22352,7),(22528,3),(28528,3),(29161,2),(29282,7),(29584,3),(30271,2),(30272,0),(30607,2),(30734,73),(30848,109),(30944,11),(30976,3),(32258,0),(32512,3),(32768,7),(39226,3),(40678,3),(41452,3),(41581,2),(41624,107),(42416,5),(42548,157),(42584,97),(42592,3),(43688,7),(44024,7),(44032,3),(44704,3),(45056,5),(57056,5),(57233,2),(58081,2),(58321,2),(58322,0),(58553,2),(58564,3),(59168,0),(60071,2),(60533,2),(60542,13),(60544,3),(61214,41),(61468,3),(61696,3),(61888,3),(61952,41),(64516,3),(65024,7),(65536,3),(76669,2),(78452,19),(79507,2),(81356,5),(82903,2),(82904,0),(83162,13),(83248,3),(84832,3),(85096,3),(85168,3),(85184,7),(87376,3),(88048,3),(88064,83),(89408,29),(90112,3),(113993,2),(114112,3),(114466,3),(116162,17),(116642,7),(116644,3),(117007,2),(117106,3),(117127,2),(117128,0),(118336,3),(120142,3),(121066,3),(121084,3),(121088,19),(122428,3),(122809,2),(122936,5),(123392,163),(123776,5),(123904,3),(129032,7),(130048,3),(131071,2),(131072,0),(153337,2),(153338,0),(156904,3),(159014,0),(161051,2),(162712,3),(165806,5),(165808,3),(166324,3),(166496,5),(169037,2),(169664,13),(170192,7),(170336,5),(170368,3),(174752,37),(176096,5),(176128,3),(177419,2),(178816,3),(180224,229),(215743,2),(223729,2),(226441,2),(227986,3),(228223,2),(228224,0),(228889,2),(228932,19),(232324,3),(233047,2),(233284,3),(233288,79),(234014,13),(234211,2),(234212,0),(234254,433),(234256,3),(234823,2),(236629,2),(236672,311),(240283,2),(240284,0),(242132,17),(242168,23),(242176,3),(244856,5),(245618,23),(245872,3),(246784,3),(247552,3),(247808,7),(258064,3),(260096,5),(262142,11),(262144,3),(306674,73),(306676,3),(313808,13),(318028,3),(320771,2),(322102,3),(325424,7),(331612,3),(331616,5),(332648,7),(332981,2),(332992,3),(336677,2),(338074,3),(339328,3),(340384,3),(340672,3),(340736,5),(349504,3),(352192,3),(352256,5),(354838,3),(357632,43),(360448,3),(429703,2),(431486,5),(445609,2),(447458,17),(452882,11),(455972,211),(456446,5),(456448,3),(457391,2),(457778,31),(457864,3),(464648,0),(466094,89),(466567,2),(466568,0),(466576,3),(468028,3),(468421,2),(468422,0),(468424,3),(468508,3),(468512,257),(469646,5),(473257,2),(473258,0),(473344,3),(480566,5),(480568,3),(484264,3),(484336,3),(484352,7),(489712,3),(491236,3),(491744,7),(493567,2),(493568,0),(495104,7),(495616,3)]
private def V (g h : ℕ) : List ℕ := U.filter (fun p => (p∉G ∨ p=g) ∧ (p∉H ∨ p=h))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_2 : (L.all fun j => decide (505001≤j*2) || L.contains (j*2))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_11 : (L.all fun j => decide (505001≤j*11) || L.contains (j*11))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_43 : (L.all fun j => decide (505001≤j*43) || L.contains (j*43))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_127 : (L.all fun j => decide (505001≤j*127) || L.contains (j*127))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_241 : (L.all fun j => decide (505001≤j*241) || L.contains (j*241))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_967 : (L.all fun j => decide (505001≤j*967) || L.contains (j*967))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_1783 : (L.all fun j => decide (505001≤j*1783) || L.contains (j*1783))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_5323 : (L.all fun j => decide (505001≤j*5323) || L.contains (j*5323))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_5503 : (L.all fun j => decide (505001≤j*5503) || L.contains (j*5503))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_30271 : (L.all fun j => decide (505001≤j*30271) || L.contains (j*30271))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_58321 : (L.all fun j => decide (505001≤j*58321) || L.contains (j*58321))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_82903 : (L.all fun j => decide (505001≤j*82903) || L.contains (j*82903))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_117127 : (L.all fun j => decide (505001≤j*117127) || L.contains (j*117127))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_131071 : (L.all fun j => decide (505001≤j*131071) || L.contains (j*131071))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_153337 : (L.all fun j => decide (505001≤j*153337) || L.contains (j*153337))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_228223 : (L.all fun j => decide (505001≤j*228223) || L.contains (j*228223))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_234211 : (L.all fun j => decide (505001≤j*234211) || L.contains (j*234211))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_240283 : (L.all fun j => decide (505001≤j*240283) || L.contains (j*240283))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_466567 : (L.all fun j => decide (505001≤j*466567) || L.contains (j*466567))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_468421 : (L.all fun j => decide (505001≤j*468421) || L.contains (j*468421))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_473257 : (L.all fun j => decide (505001≤j*473257) || L.contains (j*473257))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem close_493567 : (L.all fun j => decide (505001≤j*493567) || L.contains (j*493567))=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem closure : (S.all fun q => L.all fun j => decide (505001≤j*q) || L.contains (j*q))=true := by
  simp only [S,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  exact ⟨close_2,close_11,close_43,close_127,close_241,close_967,close_1783,close_5323,close_5503,close_30271,close_58321,close_82903,close_117127,close_131071,close_153337,close_228223,close_234211,close_240283,close_466567,close_468421,close_473257,close_493567⟩
private def inequality (g h : ℕ) : Prop := ([3,5,31,61]:List ℕ).all (fun p => (V g h).contains p)=true ∧
       (1+1/(2:ℚ)^20)*(1+1/(11:ℚ)^6)*((∏p∈(V g h).toFinset,(1+1/(p:ℚ)))*
       ((((505000:ℚ)+1)/(505000-1))^((V g h).filter (fun q => q∉([3,5,31,61]:List ℕ))).length*
       ((((505000:ℚ)+1)/(505000-3))^6*(11^6/(11^6-5))))) <2
private instance (g h : ℕ) : Decidable (inequality g h) := by unfold inequality; infer_instance
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_5503_223 : decide (inequality 5503 223)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bounds_5503 : (H.all fun h => decide (inequality 5503 h))=true := by
  simp only [H,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  exact bound_5503_223
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_30271_223 : decide (inequality 30271 223)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bounds_30271 : (H.all fun h => decide (inequality 30271 h))=true := by
  simp only [H,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  exact bound_30271_223
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_82903_223 : decide (inequality 82903 223)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bounds_82903 : (H.all fun h => decide (inequality 82903 h))=true := by
  simp only [H,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  exact bound_82903_223
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_153337_223 : decide (inequality 153337 223)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bounds_153337 : (H.all fun h => decide (inequality 153337 h))=true := by
  simp only [H,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  exact bound_153337_223
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_240283_223 : decide (inequality 240283 223)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bounds_240283 : (H.all fun h => decide (inequality 240283 h))=true := by
  simp only [H,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  exact bound_240283_223
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bound_473257_223 : decide (inequality 473257 223)=true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem bounds_473257 : (H.all fun h => decide (inequality 473257 h))=true := by
  simp only [H,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  exact bound_473257_223
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem allBounds : (G.all fun g => H.all fun h => decide (inequality g h))=true := by
  simp only [G,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  exact ⟨bounds_5503,bounds_30271,bounds_82903,bounds_153337,bounds_240283,bounds_473257⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
theorem restricted {P : Finset ℕ} {a b : ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (no13 : 13∉P) (no1933 : 1933∉P) (c223 : 223∈P) (c1783 : 1783∈P)
    (a20 : 20≤a) (b6 : 6≤b) (ha : a%4=2) (hb : b%4=2)
    (E : (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p)) : 8191∈P := by
  by_contra absent
  have rules := source_rules pr E ha hb
  obtain ⟨_,_,unique,_⟩ := facts pr (prime_dvd_prime_pow (z:=11) (e:=b) (by decide)) E
  have cut : ∀p∈P,p∉U → ∀q∈C,¬q∣p+1 := by
    intro p pm nu q qc dvd
    have primes : ∀x∈C,x.Prime ∧ x≠2 ∧ x≠11 := by decide +kernel
    obtain ⟨qp,q2,q11⟩ := primes q qc
    obtain ⟨_,⟨h3,h31,h5,h61⟩,_⟩ := rules p pm q qp q2 q11 dvd
    simp only [C,List.mem_cons,List.not_mem_nil,or_false] at qc
    rcases qc with rfl|rfl|rfl|rfl|rfl|rfl
    · exact nu ((h3 rfl) ▸ (by decide : 5∈U))
    · exact h5 rfl
    · have e := unique 7 (by decide) (by decide) (by decide) p pm 223 c223 dvd (by decide)
      exact nu (e ▸ (by decide : 223∈U))
    · exact nu ((h31 rfl) ▸ (by decide : 61∈U))
    · exact h61 rfl
    · have e := unique 223 (by norm_num) (by decide) (by decide) p pm 1783 c1783 dvd (by decide)
      exact nu (e ▸ (by decide : 1783∈U))
  have ban (x : ℕ) (xm : x∈Ban) : x∉P := by
    simp only [Ban,List.mem_cons,List.not_mem_nil,or_false] at xm
    rcases xm with rfl|rfl|rfl <;> assumption
  have sourceRow : U.all (fun x => decide (x∉C → x∈S))=true := by decide +kernel
  have squareRow : Sq.all (fun q => decide (q.Prime ∧ q≠2 ∧ q≠11))=true := by decide +kernel
  have ar : ∀k∈L,(k-1).Prime → k-1∈A := by
    intro k km kp
    have filter : L.filter (fun k => 2<k) = L2 := by decide +kernel
    have ln : k∈L2 := by rw [←filter]; exact List.mem_filter.mpr ⟨km,by simp; have := kp.two_le; omega⟩
    simpa only [one_mul] using prime_list 1 A L2 cert (by decide +kernel) (by decide +kernel) ln (by simpa using kp)
  have cl := finite_prefix (N:=505000) (S:=S) (U:=U) (C:=C) (Ban:=Ban) (L:=L) (A:=A) (Sq:=Sq) pr (fun p pm q qp q2 q11 d => ⟨(rules p pm q qp q2 q11 d).1,(rules p pm q qp q2 q11 d).2.2⟩)
    cut ban ⟨fun x xm => of_decide_eq_true (List.all_eq_true.mp sourceRow x xm),by decide,by decide⟩
    (fun q qm => of_decide_eq_true (List.all_eq_true.mp squareRow q qm))
    (by decide : 1∈L) closure ar (by decide +kernel)
  have gd : G.all (fun p => decide (43∣p+1))=true := by decide +kernel
  have hd : H.all (fun p => decide (7∣p+1))=true := by decide +kernel
  obtain ⟨g,gm,guni⟩ := pick (P:=P) (by decide : G≠[]) (fun p pm => of_decide_eq_true (List.all_eq_true.mp gd p pm))
    (unique 43 (by norm_num) (by decide) (by decide))
  obtain ⟨h,hm,huni⟩ := pick (P:=P) (by decide : H≠[]) (fun p pm => of_decide_eq_true (List.all_eq_true.mp hd p pm))
    (unique 7 (by norm_num) (by decide) (by decide))
  have bounded : ∀p∈P,p<505000 → p∈V g h := by
    intro p pm lim
    apply List.mem_filter.mpr
    refine ⟨cl p pm lim,?_⟩
    simpa only [decide_eq_true_eq] using (show (p∉G ∨ p=g) ∧ (p∉H ∨ p=h) from
      ⟨(em (p∈G)).imp (guni p pm) id |>.symm,(em (p∈H)).imp (huni p pm) id |>.symm⟩)
  have config := allBounds
  have row := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp config g gm) h hm)
  exact envelope (V g h) 505000 6 (by decide) (by decide) pr a20 b6 ha hb E bounded
    (fun p pm => List.contains_iff_mem.mp (List.all_eq_true.mp row.1 p pm)) row.2

end C8191

end OriginalThree

namespace OriginalFourth
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1 (cover prime_list)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3 (source_rules upper_tail balance_q)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
private theorem child_lt {p t : ℕ} (pr : p.Prime) (p2 : p≠2) (tp : t.Prime) (td : t∣p+1) : t<p := by
  have lim := Nat.le_of_dvd (Nat.succ_pos p) td
  have ne : t≠p+1 := by have := pr.eq_two_or_odd.resolve_left p2; have := tp.eq_two_or_odd; have := pr.two_le; omega
  have neq : t≠p := by
    intro h
    exact pr.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp (h ▸ td))
  omega

private theorem finite_prefix {P : Finset ℕ} {S U C Ban L A Sq : List ℕ} {N : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2)
    (child : ∀ p∈P, ∀t : ℕ,t.Prime → t≠2 → t≠11 → t∣p+1 → t∈P ∧ ¬t*t∣p+1)
    (cut : ∀p∈P,p<N → p∉U → ∀q∈C,¬q∣p+1) (ban : ∀x∈Ban,x∉P)
    (sources : (∀x∈U,x∉C → x∈S) ∧ 2∈S ∧ 11∈S)
    (sqs : ∀q∈Sq,q.Prime ∧ q≠2 ∧ q≠11)
    (one : 1∈L) (closed : (S.all fun q => L.all fun j => decide (N+1≤j*q) || L.contains (j*q))=true)
    (listPrime : ∀ k∈L,(k-1).Prime → k-1∈A)
    (cert : A.all (fun p => U.contains p || Ban.contains p || Sq.any (fun q => decide (q*q∣p+1)))=true) :
    ∀ p∈P,p<N → p∈U := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro pm low
    by_contra absent
    have allowed (q : ℕ) (qp : q.Prime) (qd : q∣p+1) : q∈S := by
      rcases eq_or_ne q 2 with rfl|q2
      · exact sources.2.1
      rcases eq_or_ne q 11 with rfl|q11
      · exact sources.2.2
      have sub := (child p pm q qp q2 q11 qd).1
      have lt := child_lt (pr p pm).1 (pr p pm).2 qp qd
      exact sources.1 q (ih q lt sub (lt.trans low)) (fun qc => cut p pm low absent q qc qd)
    have km := cover S L (N+1) one closed (p+1) (Nat.succ_pos _) (by omega) allowed
    have am : p∈A := by simpa only [Nat.add_one_sub_one] using listPrime (p+1) km (by simpa using (pr p pm).1)
    have row := List.all_eq_true.mp cert p am
    simp only [Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true,decide_eq_true_eq] at row
    rcases row with (u|b)|⟨q,qm,d⟩
    · exact absent u
    · exact ban p b pm
    · obtain ⟨qp,q2,q11⟩ := sqs q qm
      exact (child p pm q qp q2 q11 ((dvd_mul_right q q).trans d)).2 d

private theorem envelope {P : Finset ℕ} {m e : ℕ} (V R : List ℕ) (N J : ℕ) (hN : 5≤N) (hJ : 5<11^J)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 20 ≤ m) (he : 6 ≤ e)
    (hm4 : m%4=2) (he4 : e%4=2)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1) = 2^(m+1)*11^e*∏ p ∈ P,p)
    (cl : ∀ p ∈ P, p<N → p ∈ V)
    (mem : ∀ q ∈ ([3,5,31,61]:List ℕ), q ∈ V)
    (small : (∏p∈P.filter (fun p => p∈V),(1+1/(p:ℚ))) ≤ ∏p∈R.toFinset,(1+1/(p:ℚ)))
    (num : (1+1/(2:ℚ)^20)*(1+1/(11:ℚ)^6) *
      ((∏ p ∈ R.toFinset,(1+1/(p:ℚ))) *
       ((((N:ℚ)+1)/(N-1))^(V.filter (fun q => q ∉ ([3,5,31,61]:List ℕ))).length *
         ((((N:ℚ)+1)/(N-3))^J*(11^J/(11^J-5))))) < 2) : False := by
  classical
  let D : List ℕ := [3,5,31,61]
  let Q := P.filter (fun p => p ∉ D)
  let X := V.filter (fun p => p ∉ D)
  let W := fun p : ℕ => 1+1/(p:ℚ)
  have rul := source_rules hP E hm4 he4
  obtain ⟨_,_,uniq,_⟩ := facts hP (prime_dvd_prime_pow (z:=11) (e:=e) (by decide)) E
  have sub {p : ℕ} (hp : p ∈ Q) : p ∈ P := (Finset.mem_filter.mp hp).1
  have noD {p : ℕ} (hp : p ∈ Q) : p ∉ D := (Finset.mem_filter.mp hp).2
  have clQ : ∀ p ∈ Q, p<N → p ∈ X := fun p hp h =>
    List.mem_filter.mpr ⟨cl p (sub hp) h, by simpa using noD hp⟩
  have tail := upper_tail (P:=Q) (X:=X) (N:=N) (J:=J) hN hJ
    (fun _ hp => hP _ (sub hp)) (by
      intro q hq h2 h11 p hp hd
      obtain ⟨hmem,⟨a,b,c,d⟩,_⟩ := rul p (sub hp) q hq h2 h11 hd
      refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
      intro h
      simp only [D,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h|h|h|h
      · exact noD hp (by rw [a h]; decide)
      · exact c h
      · exact noD hp (by rw [b h]; decide)
      · exact d h)
    (fun q hq h2 h11 p hp t ht => uniq q hq h2 (by simpa using h11) p (sub hp) t (sub ht)) clQ
  have ident : P.filter (fun p => p ∉ V) = Q.filter (fun p => p ∉ X) := by
    ext p
    by_cases hd : p ∈ D
    · have hv := mem p hd
      simp [Q,hd,hv]
    · simp [Q,X,hd]
  have outside : ∏ p ∈ P.filter (fun p => p ∉ V), W p ≤
      (((N:ℚ)+1)/(N-1))^X.length * ((((N:ℚ)+1)/(N-3))^J*(11^J/(11^J-5))) := by
    rw [ident]
    exact tail
  have a : 1/(2:ℚ)^m ≤ 1/2^20 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) hm)
  have b : 1/(11:ℚ)^e ≤ 1/11^6 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) he)
  have seed := mul_le_mul (add_le_add_right a 1) (add_le_add_right b 1)
    (by positivity : (0:ℚ) ≤ 1+1/11^e) (by norm_num : (0:ℚ) ≤ 1+1/2^20)
  have pos : ∀ p : ℕ, 0 ≤ W p := fun p => by dsimp [W]; positivity
  have bal := balance_q hP E
  change (1+1/(2:ℚ)^m)*(1+1/(11:ℚ)^e)*(∏ p ∈ P,W p)=2 at bal
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ V) W] at bal
  have tot := mul_le_mul seed
    (mul_le_mul small outside (Finset.prod_nonneg fun p _ => pos p) (Finset.prod_nonneg fun p _ => pos p))
    (mul_nonneg (Finset.prod_nonneg fun p _ => pos p) (Finset.prod_nonneg fun p _ => pos p))
    (by norm_num)
  rw [bal] at tot
  exact (not_lt_of_ge tot) num



private theorem grouped_fees {P : Finset ℕ} (V R : List ℕ) (tag gate : ℕ→ℕ)
    (row : ∀p∈V,tag p∈R ∧ 0<tag p ∧ tag p≤p ∧
       ((gate (tag p)=0 ∧ p=tag p) ∨ 1<gate (tag p) ∧ ¬2∣gate (tag p) ∧ ¬11∣gate (tag p) ∧ gate (tag p)∣p+1))
    (unique : ∀t : ℕ,t.Prime → t≠2 → t≠11 → ∀p∈P,∀q∈P,t∣p+1 → t∣q+1 → p=q) :
    (∏p∈P.filter (fun p => p∈V),(1+1/(p:ℚ))) ≤ ∏p∈R.toFinset,(1+1/(p:ℚ)) := by
  let X := P.filter (fun p => p∈V)
  have parse {p : ℕ} (pm : p∈X) := row p (Finset.mem_filter.mp pm).2
  have inj : Set.InjOn tag (X:Set ℕ) := by
    intro p pm q qm eq
    obtain ⟨_,_,_,first⟩ := parse pm
    obtain ⟨_,_,_,second⟩ := parse qm
    rw [←eq] at second
    rcases first with ⟨zero,p_is⟩|⟨pr,t2,t11,div⟩
    · rcases second with ⟨_,q_is⟩|⟨pr,_,_,_⟩
      · exact p_is.trans q_is.symm
      · omega
    · rcases second with ⟨zero,_⟩|⟨_,_,_,div'⟩
      · omega
      · let c := (gate (tag p)).minFac
        have td : c∣gate (tag p) := Nat.minFac_dvd _
        exact unique c (Nat.minFac_prime (by omega)) (fun e => t2 (e ▸ td)) (fun e => t11 (e ▸ td))
          _ (Finset.mem_filter.mp pm).1 _ (Finset.mem_filter.mp qm).1 (td.trans div) (td.trans div')
  have inclus : X.image tag⊆R.toFinset := by
    intro n nm
    obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp nm
    exact List.mem_toFinset.mpr (parse pm).1
  change (∏p∈X,(1+1/(p:ℚ)))≤_
  calc (∏p∈X,(1+1/(p:ℚ))) ≤ ∏p∈X,(1+1/(tag p:ℚ)) := by
         apply Finset.prod_le_prod (fun _ _ => by positivity)
         intro p pm
         obtain ⟨_,pos,le,_⟩ := parse pm
         exact add_le_add_right (one_div_le_one_div_of_le (by exact_mod_cast pos) (by exact_mod_cast le)) _
       _ = ∏p∈X.image tag,(1+1/(p:ℚ)) := (Finset.prod_image (f:=fun n : ℕ => (1+1/(n:ℚ))) inj).symm
       _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le inclus (fun _ _ => by positivity)
           (fun _ _ _ => le_add_of_nonneg_right (by positivity))

private def U : List ℕ := [3,5,7,31,43,61,127,223,241,967,1783,5323,5503,8191,58321,117127,131071,228223,234211,262111,466567,468421,493567,524221,524287,676147,680767,933151,979423,1048447,1048573,1283083,1352293,1361533,1397761,1811527,1866301,1873687,2096893,2704591,2795521,3747391,3874111,4194271,5326903,5409181,5591041,5722111,5766463,7457503,7496191,7835383,10264663,10305283,10307263,10818343,10818361,14930431,14989567,15841393,16777183,20528947,20610523,21632671,23065723,27615103,28227847,28984447,29212543,29297971,29719777,29750467,29860351,29860861,29979133,31588351,33292033,33554167,37970767,41057893,41178727,44728351,46131667,46137211]
private def S : List ℕ := [2,11,127,241,967,1783,5323,5503,8191,58321,117127,131071,228223,234211,262111,466567,468421,493567,524221,524287,676147,680767,933151,979423,1048447,1048573,1283083,1352293,1361533,1397761,1811527,1866301,1873687,2096893,2704591,2795521,3747391,3874111,4194271,5326903,5409181,5591041,5722111,5766463,7457503,7496191,7835383,10264663,10305283,10307263,10818343,10818361,14930431,14989567,15841393,16777183,20528947,20610523,21632671,23065723,27615103,28227847,28984447,29212543,29297971,29719777,29750467,29860351,29860861,29979133,31588351,33292033,33554167,37970767,41057893,41178727,44728351,46131667,46137211]
private def C : List ℕ := [3,5,7,31,43,61,223]
private def Ban : List ℕ := [1933,16381]
private def L2_part0 : List ℕ := [4,8,11,16,22,32,44,64,88,121,127,128,176,241,242,254,256,352,482,484,508,512,704,964,967,968,1016,1024,1331,1397,1408,1783,1928,1934,1936,2032,2048,2651,2662,2794,2816,3566,3856,3868,3872,4064,4096,5302,5323,5324,5503,5588,5632,7132,7712,7736,7744,8128,8191,8192]
private def L2_part1 : List ℕ := [10604,10637,10646,10648,11006,11176,11264,14264,14641,15367,15424,15472,15488,16129,16256,16382,16384,19613,21208,21274,21292,21296,22012,22352,22528,28528,29161,29282,30607,30734,30848,30944,30976,32258,32512,32764,32768,39226,42416,42548,42584,42592,44024,44704,45056,57056,58081,58321,58322,58553,58564,60533,61214,61468,61696,61888,61952,64516,65024,65528]
private def L2_part2 : List ℕ := [65536,78452,84832,85096,85168,85184,88048,89408,90101,90112,114112,116162,116642,116644,117007,117106,117127,117128,121066,122428,122809,122936,123392,123776,123904,129032,130048,131056,131071,131072,156904,161051,169037,169664,170192,170336,170368,176096,177419,178816,180202,180224,215743,226441,228223,228224,232324,233047,233284,233288,234014,234211,234212,234254,234256,242132,244856,245618,245872,246784]
private def L2_part3 : List ℕ := [247552,247808,258064,260096,262111,262112,262142,262144,313808,320771,322102,336677,338074,339328,340384,340672,340736,352192,354838,357632,360404,360448,429703,431486,452882,456446,456448,464648,466094,466567,466568,466576,468028,468421,468422,468424,468508,468512,484264,489712,491236,491744,493567,493568,495104,495616,516128,520192,524221,524222,524224,524284,524287,524288,627616,638891,641531,641542,644083,644204]
private def L2_part4 : List ℕ := [665863,673354,676021,676147,676148,678656,680767,680768,681344,681472,698881,704384,709676,715264,720808,720896,859406,862972,905764,912892,912896,929296,932188,933134,933136,933151,933152,935089,936056,936842,936844,936848,937016,937024,968528,979423,979424,982472,983488,987134,987136,990208,991111,991232,1032256,1040257,1040384,1048442,1048444,1048447,1048448,1048568,1048573,1048574,1048576,1255232,1277782,1282843,1283062,1283083]
private def L2_part5 : List ℕ := [1283084,1287077,1288166,1288397,1288408,1326223,1331726,1346708,1350899,1352042,1352293,1352294,1352296,1357312,1361533,1361534,1361536,1362688,1362944,1397761,1397762,1408768,1419352,1430528,1441616,1441781,1441792,1718812,1724161,1725944,1771561,1811527,1811528,1825784,1825792,1858592,1859407,1864376,1866268,1866272,1866301,1866302,1866304,1870178,1872112,1873684,1873687,1873688,1873696,1874032,1874048,1937056,1951609,1958846,1958848,1964944,1966976,1974031,1974268,1974272]
private def L2_part6 : List ℕ := [1980416,1982222,1982464,2048383,2064512,2080514,2080768,2096884,2096888,2096893,2096894,2096896,2097136,2097146,2097148,2097152,2373173,2490851,2510453,2510464,2555564,2563517,2565686,2566124,2566166,2566168,2574154,2576321,2576332,2576794,2576816,2652446,2663452,2693416,2701798,2704084,2704586,2704588,2704591,2704592,2714624,2723066,2723068,2723072,2725376,2725888,2795521,2795522,2795524,2817536,2838704,2861056,2883221,2883232,2883562,2883584,3179089,3437624,3448322,3451888]
private def L2_part7 : List ℕ := [3528481,3543122,3623054,3623056,3651568,3651584,3703447,3717184,3718814,3728752,3732536,3732544,3732602,3732604,3732608,3740356,3744224,3747368,3747374,3747376,3747391,3747392,3748064,3748096,3874111,3874112,3887089,3903218,3917692,3917696,3929888,3933952,3948062,3948536,3948544,3960832,3964444,3964928,4096766,4129024,4161028,4161536,4193768,4193776,4193786,4193788,4193792,4194271,4194272,4194292,4194296,4194304,4726733,4746346,4981702,5020906,5020928,5111128,5127034,5131372]
private def L2_part8 : List ℕ := [5132237,5132248,5132332,5132336,5147341,5148308,5152631,5152642,5152664,5153588,5153632,5304892,5321401,5326903,5326904,5386832,5403596,5408168,5409172,5409176,5409181,5409182,5409184,5429237,5429248,5446132,5446136,5446144,5450752,5451776,5591041,5591042,5591044,5591048,5635072,5677408,5722111,5722112,5766431,5766442,5766463,5766464,5767124,5767157,5767168,6358178,6875248,6896644,6903776,7027801,7056841,7056962,7084913,7086244,7246108,7246112,7303136,7303168,7324493,7376287]
private def L2_part9 : List ℕ := [7406767,7406894,7434368,7436231,7437617,7437628,7457503,7457504,7465072,7465088,7465204,7465208,7465216,7480712,7488437,7488448,7494736,7494748,7494752,7494782,7494784,7496128,7496191,7496192,7687691,7748222,7748224,7774178,7806436,7835383,7835384,7835392,7859776,7867904,7896124,7897072,7897088,7920697,7921664,7928888,7929856,8193532,8258048,8322056,8323072,8387536,8387552,8387572,8387576,8387584,8388542,8388544,8388584,8388592,8388608,9453466,9490909,9492692,9811849,9963404]
private def L2_part10 : List ℕ := [10041812,10041856,10222256,10254068,10262744,10264474,10264496,10264661,10264663,10264664,10264672,10285979,10294682,10296616,10305262,10305283,10305284,10305328,10307176,10307263,10307264,10609784,10642802,10653806,10653808,10773653,10773664,10807192,10816336,10818343,10818344,10818352,10818361,10818362,10818364,10818368,10858474,10858496,10892264,10892272,10892288,10901504,10902221,10903552,11182082,11182084,11182088,11182096,11270144,11354816,11442827,11444222,11444224,11532862,11532884,11532917,11532926,11532928,11534248,11534303]
private def L2_part11 : List ℕ := [11534314,11534336,12716356,13750496,13793288,13807552,13997521,14055361,14055602,14111273,14113682,14113913,14113924,14157847,14169826,14172367,14172488,14492216,14492224,14588453,14604553,14606272,14606336,14648986,14752574,14813534,14813788,14859889,14868736,14872462,14875129,14875223,14875234,14875256,14915006,14915008,14930144,14930176,14930408,14930416,14930431,14930432,14961424,14976863,14976874,14976896,14989472,14989496,14989504,14989564,14989567,14989568,14992256,14992382,14992384,15375371,15375382,15496444,15496448,15548356]
private def L2_part12 : List ℕ := [15596743,15612872,15670766,15670768,15670784,15719552,15735808,15792248,15794144,15794176,15841393,15841394,15843328,15857776,15859591,15859712,16387064,16516096,16644112,16646017,16646144,16775072,16775104,16775144,16775152,16775168,16777084,16777088,16777168,16777183,16777184,16777216,18906932,18965771,18981818,18985384,19487171,19623698,19926797,19926808,20083624,20083712,20444512,20453477,20508136,20525488,20528947,20528948,20528992,20529311,20529322,20529326,20529328,20529344,20571958,20589364,20593232,20610523,20610524,20610557]
private def L2_part13 : List ℕ := [20610566,20610568,20610656,20614352,20614526,20614528,21219568,21285604,21307612,21307616,21467699,21547306,21547328,21614384,21632671,21632672,21636686,21636688,21636704,21636722,21636724,21636728,21636736,21714341,21716948,21716992,21784528,21784544,21784576,21803008,21804442,21807104,22364164,22364168,22364176,22364192,22532213,22540288,22709632,22885654,22888444,22888448,23065723,23065724,23065768,23065823,23065834,23065852,23065856,23068496,23068606,23068628,23068672,25432712,26104903,27399361,27500992,27586576,27614983,27615103]
private def L2_part14 : List ℕ := [27615104,27995042,28110722,28111204,28198687,28222546,28227364,28227607,28227826,28227847,28227848,28315694,28334329,28339531,28339652,28344734,28344976,28758007,28984321,28984432,28984447,28984448,29176906,29209106,29212543,29212544,29212672,29292469,29297971,29297972,29505148,29596969,29627068,29627576,29719777,29719778,29737472,29744797,29744924,29750258,29750446,29750467,29750468,29750501,29750512,29830012,29830016,29860288,29860351,29860352,29860816,29860832,29860861,29860862,29860864,29922848,29953726,29953748,29953792,29978944]
private def L2_part15 : List ℕ := [29978992,29979008,29979128,29979133,29979134,29979136,29984512,29984764,29984768,30283009,30750731,30750742,30750764,30992888,30992896,31096712,31193486,31225744,31341532,31341536,31341568,31439104,31471616,31584496,31588111,31588288,31588351,31588352,31682786,31682788,31686656,31715431,31715552,31719182,31719424,32774128,33032192,33288097,33288224,33292033,33292034,33292288,33550144,33550208,33550288,33550304,33550336,33554167,33554168,33554176,33554336,33554366,33554368,33554432,34969979,37813864,37931542,37963636,37970767,37970768]
private def L2_part16 : List ℕ := [38813291,38974342,39247396,39853594,39853616,40167248,40167424,40737917,40889024,40906954,41016272,41050976,41057893,41057894,41057896,41057984,41058622,41058644,41058652,41058656,41058688,41143916,41178727,41178728,41186464,41221046,41221048,41221114,41221132,41221136,41221301,41221312,41228704,41229052,41229056,42439136,42571208,42615221,42615224,42615232,42757979,42935398,43094612,43094656,43228768,43265342,43265344,43273372,43273376,43273408,43273444,43273448,43273456,43273472,43428682,43433896,43433984,43569056,43569088,43569152]
private def L2_part17 : List ℕ := [43600693,43606016,43608884,43614208,44728328,44728336,44728351,44728352,44728384,45064426,45075073,45080576,45419264,45771308,45776888,45776896,46131446,46131448,46131536,46131646,46131667,46131668,46131704,46131712,46136981,46136992,46137211,46137212,46137256,46137344]
private def L2 : List ℕ := L2_part0 ++ L2_part1 ++ L2_part2 ++ L2_part3 ++ L2_part4 ++ L2_part5 ++ L2_part6 ++ L2_part7 ++ L2_part8 ++ L2_part9 ++ L2_part10 ++ L2_part11 ++ L2_part12 ++ L2_part13 ++ L2_part14 ++ L2_part15 ++ L2_part16 ++ L2_part17
private def A : List ℕ := [3,7,31,43,127,241,967,1933,5323,8191,16381,32257,58321,117127,131071,228223,234211,262111,464647,466567,468421,493567,516127,524221,524287,676147,680767,933151,979423,1048447,1048573,1283083,1352293,1361533,1397761,1811527,1866301,1873687,2064511,2096893,2704591,2795521,3747391,3874111,4194271,5326903,5409181,5591041,5722111,5766463,7434367,7457503,7496191,7835383,10264663,10305283,10307263,10818343,10818361,14930431,14989567,15841393,16777183,20528947,20610523,21632671,23065723,27615103,27995041,28227847,28984447,29212543,29297971,29719777,29750467,29860351,29860861,29979133,31588351,33292033,33554167,37970767,41057893,41178727,44728351,45419263,46131667,46137211]
private def Sq : List ℕ := [127,241]
private def Reps : List ℕ := [3,5,7,31,43,61,127,223,241,967,1783,5323,5503,8191,58321,117127,131071,228223,234211,262111,466567,468421,524221,524287,676147,680767,1048573,1352293,1361533,1866301,2096893,2795521,3874111,4194271,5409181,5591041,7496191,7835383,10264663,10307263,10818343,10818361,20528947,20610523,23065723,29212543,29860861,29979133,33554167,41057893,46137211]
private def L : List ℕ := 1::2::L2
private def cert_part0 : List (ℕ × ℕ) := [(4,0),(8,0),(11,2),(16,3),(22,3),(32,0),(44,0),(64,3),(88,3),(121,2),(127,2),(128,0),(176,5),(241,2),(242,0),(254,11),(256,3),(352,3),(482,13),(484,3),(508,3),(512,7),(704,19),(964,3),(967,2),(968,0),(1016,5),(1024,3),(1331,2),(1397,2),(1408,3),(1783,2),(1928,41),(1934,0),(1936,3),(2032,3),(2048,23),(2651,2),(2662,3),(2794,3),(2816,5),(3566,5),(3856,3),(3868,3),(3872,7),(4064,17),(4096,3),(5302,3),(5323,2),(5324,0),(5503,2),(5588,37),(5632,3),(7132,3),(7712,11),(7736,5),(7744,3),(8128,3),(8191,2),(8192,0)]
private def cert_part1 : List (ℕ × ℕ) := [(10604,23),(10637,2),(10646,5),(10648,3),(11006,5),(11176,3),(11264,7),(14264,17),(14641,2),(15367,2),(15424,3),(15472,3),(15488,17),(16129,2),(16256,5),(16382,0),(16384,3),(19613,2),(21208,3),(21274,3),(21292,3),(21296,5),(22012,3),(22352,7),(22528,3),(28528,3),(29161,2),(29282,7),(30607,2),(30734,73),(30848,109),(30944,11),(30976,3),(32258,0),(32512,3),(32764,3),(32768,7),(39226,3),(42416,5),(42548,157),(42584,97),(42592,3),(44024,7),(44704,3),(45056,5),(57056,5),(58081,2),(58321,2),(58322,0),(58553,2),(58564,3),(60533,2),(61214,41),(61468,3),(61696,3),(61888,3),(61952,41),(64516,3),(65024,7),(65528,7)]
private def cert_part2 : List (ℕ × ℕ) := [(65536,3),(78452,19),(84832,3),(85096,3),(85168,3),(85184,7),(88048,3),(89408,29),(90101,2),(90112,3),(114112,3),(116162,17),(116642,7),(116644,3),(117007,2),(117106,3),(117127,2),(117128,0),(121066,3),(122428,3),(122809,2),(122936,5),(123392,163),(123776,5),(123904,3),(129032,7),(130048,3),(131056,3),(131071,2),(131072,0),(156904,3),(161051,2),(169037,2),(169664,13),(170192,7),(170336,5),(170368,3),(176096,5),(177419,2),(178816,3),(180202,3),(180224,229),(215743,2),(226441,2),(228223,2),(228224,0),(232324,3),(233047,2),(233284,3),(233288,79),(234014,13),(234211,2),(234212,0),(234254,433),(234256,3),(242132,17),(244856,5),(245618,23),(245872,3),(246784,3)]
private def cert_part3 : List (ℕ × ℕ) := [(247552,3),(247808,7),(258064,3),(260096,5),(262111,2),(262112,0),(262142,11),(262144,3),(313808,13),(320771,2),(322102,3),(336677,2),(338074,3),(339328,3),(340384,3),(340672,3),(340736,5),(352192,3),(354838,3),(357632,43),(360404,383),(360448,3),(429703,2),(431486,5),(452882,11),(456446,5),(456448,3),(464648,0),(466094,89),(466567,2),(466568,0),(466576,3),(468028,3),(468421,2),(468422,0),(468424,3),(468508,3),(468512,257),(484264,3),(489712,3),(491236,3),(491744,7),(493567,2),(493568,0),(495104,7),(495616,3),(516128,0),(520192,3),(524221,2),(524222,0),(524224,3),(524284,3),(524287,2),(524288,0),(627616,3),(638891,2),(641531,2),(641542,3),(644083,2),(644204,7)]
private def cert_part4 : List (ℕ × ℕ) := [(665863,2),(673354,3),(676021,2),(676147,2),(676148,0),(678656,5),(680767,2),(680768,0),(681344,13),(681472,3),(698881,2),(704384,43),(709676,5),(715264,3),(720808,3),(720896,5),(859406,5),(862972,3),(905764,3),(912892,3),(912896,5),(929296,3),(932188,3),(933134,23),(933136,3),(933151,2),(933152,0),(935089,2),(936056,5),(936842,43),(936844,3),(936848,271),(937016,5),(937024,3),(968528,7),(979423,2),(979424,0),(982472,7),(983488,3),(987134,7),(987136,3),(990208,3),(991111,2),(991232,23),(1032256,3),(1040257,2),(1040384,17),(1048442,17),(1048444,3),(1048447,2),(1048448,0),(1048568,13),(1048573,2),(1048574,0),(1048576,3),(1255232,79),(1277782,3),(1282843,2),(1283062,3),(1283083,2)]
private def cert_part5 : List (ℕ × ℕ) := [(1283084,0),(1287077,2),(1288166,5),(1288397,2),(1288408,3),(1326223,2),(1331726,5),(1346708,347),(1350899,2),(1352042,1093),(1352293,2),(1352294,0),(1352296,3),(1357312,3),(1361533,2),(1361534,0),(1361536,3),(1362688,3),(1362944,83),(1397761,2),(1397762,0),(1408768,3),(1419352,3),(1430528,7),(1441616,5),(1441781,2),(1441792,3),(1718812,3),(1724161,2),(1725944,23),(1771561,2),(1811527,2),(1811528,0),(1825784,17),(1825792,3),(1858592,7),(1859407,2),(1864376,5),(1866268,3),(1866272,11),(1866301,2),(1866302,0),(1866304,3),(1870178,47),(1872112,3),(1873684,3),(1873687,2),(1873688,0),(1873696,3),(1874032,3),(1874048,7),(1937056,3),(1951609,2),(1958846,5),(1958848,3),(1964944,3),(1966976,5),(1974031,2),(1974268,3),(1974272,13)]
private def cert_part6 : List (ℕ × ℕ) := [(1980416,5),(1982222,397),(1982464,3),(2048383,2),(2064512,0),(2080514,71),(2080768,3),(2096884,3),(2096888,13),(2096893,2),(2096894,0),(2096896,3),(2097136,3),(2097146,5),(2097148,3),(2097152,7),(2373173,2),(2490851,2),(2510453,2),(2510464,3),(2555564,1021),(2563517,2),(2565686,5),(2566124,7),(2566166,5),(2566168,3),(2574154,3),(2576321,2),(2576332,3),(2576794,3),(2576816,5),(2652446,5),(2663452,3),(2693416,3),(2701798,3),(2704084,3),(2704586,5),(2704588,3),(2704591,2),(2704592,0),(2714624,1031),(2723066,5),(2723068,3),(2723072,13),(2725376,5),(2725888,3),(2795521,2),(2795522,0),(2795524,3),(2817536,5),(2838704,7),(2861056,3),(2883221,2),(2883232,3),(2883562,3),(2883584,743),(3179089,2),(3437624,7),(3448322,23),(3451888,3)]
private def cert_part7 : List (ℕ × ℕ) := [(3528481,2),(3543122,457),(3623054,7),(3623056,3),(3651568,3),(3651584,13),(3703447,2),(3717184,3),(3718814,7),(3728752,3),(3732536,5),(3732544,3),(3732602,23),(3732604,3),(3732608,19),(3740356,3),(3744224,7),(3747368,13),(3747374,7),(3747376,3),(3747391,2),(3747392,0),(3748064,11),(3748096,3),(3874111,2),(3874112,0),(3887089,2),(3903218,17),(3917692,3),(3917696,5),(3929888,13),(3933952,3),(3948062,13),(3948536,5),(3948544,3),(3960832,3),(3964444,3),(3964928,17),(4096766,5),(4129024,3),(4161028,3),(4161536,5),(4193768,41),(4193776,3),(4193786,5),(4193788,3),(4193792,7),(4194271,2),(4194272,0),(4194292,3),(4194296,5),(4194304,3),(4726733,2),(4746346,3),(4981702,3),(5020906,3),(5020928,367),(5111128,3),(5127034,3),(5131372,3)]
private def cert_part8 : List (ℕ × ℕ) := [(5132237,2),(5132248,3),(5132332,3),(5132336,5),(5147341,2),(5148308,173),(5152631,2),(5152642,3),(5152664,397),(5153588,23),(5153632,3),(5304892,3),(5321401,2),(5326903,2),(5326904,0),(5386832,311),(5403596,5),(5408168,31),(5409172,3),(5409176,5),(5409181,2),(5409182,0),(5409184,3),(5429237,2),(5429248,3),(5446132,3),(5446136,5),(5446144,3),(5450752,3),(5451776,5),(5591041,2),(5591042,0),(5591044,3),(5591048,7),(5635072,3),(5677408,3),(5722111,2),(5722112,0),(5766431,2),(5766442,3),(5766463,2),(5766464,0),(5767124,61),(5767157,2),(5767168,3),(6358178,7),(6875248,3),(6896644,3),(6903776,5),(7027801,2),(7056841,2),(7056962,19),(7084913,2),(7086244,3),(7246108,3),(7246112,1453),(7303136,5),(7303168,3),(7324493,2),(7376287,2)]
private def cert_part9 : List (ℕ × ℕ) := [(7406767,2),(7406894,13),(7434368,0),(7436231,2),(7437617,2),(7437628,3),(7457503,2),(7457504,0),(7465072,3),(7465088,7),(7465204,3),(7465208,67),(7465216,3),(7480712,7),(7488437,2),(7488448,3),(7494736,3),(7494748,3),(7494752,11),(7494782,7),(7494784,3),(7496128,3),(7496191,2),(7496192,0),(7687691,2),(7748222,13),(7748224,3),(7774178,271),(7806436,3),(7835383,2),(7835384,0),(7835392,3),(7859776,3),(7867904,29),(7896124,3),(7897072,3),(7897088,11),(7920697,2),(7921664,37),(7928888,479),(7929856,3),(8193532,3),(8258048,7),(8322056,5),(8323072,3),(8387536,3),(8387552,137),(8387572,3),(8387576,5),(8387584,3),(8388542,7),(8388544,3),(8388584,7),(8388592,3),(8388608,47),(9453466,3),(9490909,2),(9492692,13),(9811849,2),(9963404,83)]
private def cert_part10 : List (ℕ × ℕ) := [(10041812,13),(10041856,3),(10222256,5),(10254068,23),(10262744,127),(10264474,3),(10264496,5),(10264661,2),(10264663,2),(10264664,0),(10264672,3),(10285979,2),(10294682,29),(10296616,3),(10305262,3),(10305283,2),(10305284,0),(10305328,3),(10307176,3),(10307263,2),(10307264,0),(10609784,821),(10642802,13),(10653806,5),(10653808,3),(10773653,2),(10773664,3),(10807192,3),(10816336,3),(10818343,2),(10818344,0),(10818352,3),(10818361,2),(10818362,0),(10818364,3),(10818368,7),(10858474,3),(10858496,5),(10892264,19),(10892272,3),(10892288,7),(10901504,67),(10902221,2),(10903552,3),(11182082,29),(11182084,3),(11182088,7),(11182096,3),(11270144,31),(11354816,5),(11442827,2),(11444222,2753),(11444224,3),(11532862,3),(11532884,479),(11532917,2),(11532926,5),(11532928,3),(11534248,3),(11534303,2)]
private def cert_part11 : List (ℕ × ℕ) := [(11534314,3),(11534336,5),(12716356,3),(13750496,5),(13793288,199),(13807552,3),(13997521,2),(14055361,2),(14055602,7),(14111273,2),(14113682,163),(14113913,2),(14113924,3),(14157847,2),(14169826,3),(14172367,2),(14172488,7),(14492216,5),(14492224,3),(14588453,2),(14604553,2),(14606272,3),(14606336,5),(14648986,3),(14752574,11),(14813534,7),(14813788,3),(14859889,2),(14868736,3),(14872462,3),(14875129,2),(14875223,2),(14875234,3),(14875256,5),(14915006,5),(14915008,3),(14930144,19),(14930176,3),(14930408,139),(14930416,3),(14930431,2),(14930432,0),(14961424,3),(14976863,2),(14976874,3),(14976896,5),(14989472,7),(14989496,5),(14989504,3),(14989564,3),(14989567,2),(14989568,0),(14992256,5),(14992382,2953),(14992384,3),(15375371,2),(15375382,3),(15496444,3),(15496448,149),(15548356,3)]
private def cert_part12 : List (ℕ × ℕ) := [(15596743,2),(15612872,31),(15670766,5),(15670768,3),(15670784,2909),(15719552,103),(15735808,3),(15792248,109),(15794144,41),(15794176,3),(15841393,2),(15841394,0),(15843328,3),(15857776,3),(15859591,2),(15859712,7),(16387064,7),(16516096,3),(16644112,3),(16646017,2),(16646144,113),(16775072,1447),(16775104,3),(16775144,7),(16775152,3),(16775168,1531),(16777084,3),(16777088,71),(16777168,3),(16777183,2),(16777184,0),(16777216,3),(18906932,31),(18965771,2),(18981818,19),(18985384,3),(19487171,2),(19623698,67),(19926797,2),(19926808,3),(20083624,3),(20083712,37),(20444512,3),(20453477,2),(20508136,3),(20525488,3),(20528947,2),(20528948,0),(20528992,3),(20529311,2),(20529322,3),(20529326,5),(20529328,3),(20529344,1117),(20571958,3),(20589364,3),(20593232,499),(20610523,2),(20610524,0),(20610557,2)]
private def cert_part13 : List (ℕ × ℕ) := [(20610566,5),(20610568,3),(20610656,5),(20614352,229),(20614526,5),(20614528,3),(21219568,3),(21285604,3),(21307612,3),(21307616,5),(21467699,2),(21547306,3),(21547328,263),(21614384,7),(21632671,2),(21632672,0),(21636686,5),(21636688,3),(21636704,11),(21636722,23),(21636724,3),(21636728,7),(21636736,3),(21714341,2),(21716948,7),(21716992,3),(21784528,3),(21784544,11),(21784576,3),(21803008,3),(21804442,3),(21807104,773),(22364164,3),(22364168,7),(22364176,3),(22364192,29),(22532213,2),(22540288,3),(22709632,3),(22885654,3),(22888444,3),(22888448,31),(23065723,2),(23065724,0),(23065768,3),(23065823,2),(23065834,3),(23065852,3),(23065856,5),(23068496,5),(23068606,3),(23068628,149),(23068672,3),(25432712,953),(26104903,2),(27399361,2),(27500992,3),(27586576,3),(27614983,2),(27615103,2)]
private def cert_part14 : List (ℕ × ℕ) := [(27615104,0),(27995042,0),(28110722,67),(28111204,3),(28198687,2),(28222546,3),(28227364,3),(28227607,2),(28227826,3),(28227847,2),(28227848,0),(28315694,7),(28334329,2),(28339531,2),(28339652,41),(28344734,241),(28344976,3),(28758007,2),(28984321,2),(28984432,3),(28984447,2),(28984448,0),(29176906,3),(29209106,5),(29212543,2),(29212544,0),(29212672,3),(29292469,2),(29297971,2),(29297972,0),(29505148,3),(29596969,2),(29627068,3),(29627576,5),(29719777,2),(29719778,0),(29737472,17),(29744797,2),(29744924,13),(29750258,19),(29750446,3),(29750467,2),(29750468,0),(29750501,2),(29750512,3),(29830012,3),(29830016,5),(29860288,3),(29860351,2),(29860352,0),(29860816,3),(29860832,7),(29860861,2),(29860862,0),(29860864,3),(29922848,281),(29953726,3),(29953748,19),(29953792,3),(29978944,3)]
private def cert_part15 : List (ℕ × ℕ) := [(29978992,3),(29979008,17),(29979128,29),(29979133,2),(29979134,0),(29979136,3),(29984512,3),(29984764,3),(29984768,1399),(30283009,2),(30750731,2),(30750742,3),(30750764,101),(30992888,17),(30992896,3),(31096712,19),(31193486,5),(31225744,3),(31341532,3),(31341536,5),(31341568,3),(31439104,3),(31471616,5),(31584496,3),(31588111,2),(31588288,3),(31588351,2),(31588352,0),(31682786,5),(31682788,3),(31686656,5),(31715431,2),(31715552,7),(31719182,13),(31719424,3),(32774128,3),(33032192,79),(33288097,2),(33288224,887),(33292033,2),(33292034,0),(33292288,3),(33550144,3),(33550208,761),(33550288,3),(33550304,29),(33550336,3),(33554167,2),(33554168,0),(33554176,3),(33554336,5),(33554366,5),(33554368,3),(33554432,31),(34969979,2),(37813864,3),(37931542,3),(37963636,3),(37970767,2),(37970768,0)]
private def cert_part16 : List (ℕ × ℕ) := [(38813291,2),(38974342,3),(39247396,3),(39853594,3),(39853616,5),(40167248,139),(40167424,3),(40737917,2),(40889024,7),(40906954,3),(41016272,5231),(41050976,5),(41057893,2),(41057894,0),(41057896,3),(41057984,383),(41058622,3),(41058644,4951),(41058652,3),(41058656,5),(41058688,3),(41143916,5),(41178727,2),(41178728,0),(41186464,3),(41221046,5),(41221048,3),(41221114,3),(41221132,3),(41221136,5),(41221301,2),(41221312,3),(41228704,3),(41229052,3),(41229056,5),(42439136,5),(42571208,7),(42615221,2),(42615224,7),(42615232,3),(42757979,2),(42935398,3),(43094612,7),(43094656,3),(43228768,3),(43265342,7),(43265344,3),(43273372,3),(43273376,5),(43273408,3),(43273444,3),(43273448,7),(43273456,3),(43273472,937),(43428682,3),(43433896,3),(43433984,83),(43569056,5),(43569088,3),(43569152,137)]
private def cert_part17 : List (ℕ × ℕ) := [(43600693,2),(43606016,5),(43608884,3701),(43614208,3),(44728328,7),(44728336,3),(44728351,2),(44728352,0),(44728384,3),(45064426,3),(45075073,2),(45080576,5),(45419264,0),(45771308,43),(45776888,13),(45776896,3),(46131446,5),(46131448,3),(46131536,5),(46131646,3),(46131667,2),(46131668,0),(46131704,1867),(46131712,3),(46136981,2),(46136992,3),(46137211,2),(46137212,0),(46137256,3),(46137344,7)]
private def cert : List (ℕ × ℕ) := cert_part0 ++ cert_part1 ++ cert_part2 ++ cert_part3 ++ cert_part4 ++ cert_part5 ++ cert_part6 ++ cert_part7 ++ cert_part8 ++ cert_part9 ++ cert_part10 ++ cert_part11 ++ cert_part12 ++ cert_part13 ++ cert_part14 ++ cert_part15 ++ cert_part16 ++ cert_part17
private def tag (p : ℕ) : ℕ :=
  if p∈([58321,493567,933151,979423,1283083,7457503,14930431,28227847,31588351]:List ℕ) then 58321 else
  if p∈([676147,1397761,1811527,2704591,5722111,21632671,28984447,29719777,33292033]:List ℕ) then 676147 else
  if p∈([262111,1048447,5766463,15841393]:List ℕ) then 262111 else
  if p∈([468421,1873687,10305283]:List ℕ) then 468421 else
  if p∈([234211,3747391,14989567,41178727]:List ℕ) then 234211 else
  if p∈([3874111,5326903,29297971]:List ℕ) then 3874111 else
  if p∈([228223,27615103,37970767]:List ℕ) then 228223 else
  if p∈([1048573,16777183]:List ℕ) then 1048573 else
  if p∈([1352293,29750467]:List ℕ) then 1352293 else
  if p∈([466567,29860351]:List ℕ) then 466567 else
  if p∈([2795521,44728351]:List ℕ) then 2795521 else
  if p∈([2096893,46131667]:List ℕ) then 2096893 else
  p
private def gate (p : ℕ) : ℕ :=
  if p=58321 then 241 else
  if p=676147 then 127 else
  if p=262111 then 8191 else
  if p=468421 then 234211 else
  if p=234211 then 5323 else
  if p=3874111 then 5503 else
  if p=228223 then 1783 else
  if p=1048573 then 524287 else
  if p=1352293 then 676147 else
  if p=466567 then 58321 else
  if p=2795521 then 1397761 else
  if p=2096893 then 1048447 else
  0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem price_table : U.all (fun p => decide (tag p∈Reps ∧ 0<tag p ∧ tag p≤p ∧
       ((gate (tag p)=0 ∧ p=tag p) ∨ 1<gate (tag p) ∧ ¬2∣gate (tag p) ∧ ¬11∣gate (tag p) ∧ gate (tag p)∣p+1)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowkeys_0 : cert_part0.map Prod.fst=L2_part0 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowcheck_0 : cert_part0.all (fun x : ℕ×ℕ => A.contains (1*x.1-1) || decide (1<x.2 ∧ x.2<1*x.1-1 ∧ x.2∣1*x.1-1))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowkeys_1 : cert_part1.map Prod.fst=L2_part1 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowcheck_1 : cert_part1.all (fun x : ℕ×ℕ => A.contains (1*x.1-1) || decide (1<x.2 ∧ x.2<1*x.1-1 ∧ x.2∣1*x.1-1))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowkeys_2 : cert_part2.map Prod.fst=L2_part2 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowcheck_2 : cert_part2.all (fun x : ℕ×ℕ => A.contains (1*x.1-1) || decide (1<x.2 ∧ x.2<1*x.1-1 ∧ x.2∣1*x.1-1))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowkeys_3 : cert_part3.map Prod.fst=L2_part3 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowcheck_3 : cert_part3.all (fun x : ℕ×ℕ => A.contains (1*x.1-1) || decide (1<x.2 ∧ x.2<1*x.1-1 ∧ x.2∣1*x.1-1))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowkeys_4 : cert_part4.map Prod.fst=L2_part4 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowcheck_4 : cert_part4.all (fun x : ℕ×ℕ => A.contains (1*x.1-1) || decide (1<x.2 ∧ x.2<1*x.1-1 ∧ x.2∣1*x.1-1))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowkeys_5 : cert_part5.map Prod.fst=L2_part5 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowcheck_5 : cert_part5.all (fun x : ℕ×ℕ => A.contains (1*x.1-1) || decide (1<x.2 ∧ x.2<1*x.1-1 ∧ x.2∣1*x.1-1))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowkeys_6 : cert_part6.map Prod.fst=L2_part6 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowcheck_6 : cert_part6.all (fun x : ℕ×ℕ => A.contains (1*x.1-1) || decide (1<x.2 ∧ x.2<1*x.1-1 ∧ x.2∣1*x.1-1))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowkeys_7 : cert_part7.map Prod.fst=L2_part7 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowcheck_7 : cert_part7.all (fun x : ℕ×ℕ => A.contains (1*x.1-1) || decide (1<x.2 ∧ x.2<1*x.1-1 ∧ x.2∣1*x.1-1))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowkeys_8 : cert_part8.map Prod.fst=L2_part8 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowcheck_8 : cert_part8.all (fun x : ℕ×ℕ => A.contains (1*x.1-1) || decide (1<x.2 ∧ x.2<1*x.1-1 ∧ x.2∣1*x.1-1))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowkeys_9 : cert_part9.map Prod.fst=L2_part9 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowcheck_9 : cert_part9.all (fun x : ℕ×ℕ => A.contains (1*x.1-1) || decide (1<x.2 ∧ x.2<1*x.1-1 ∧ x.2∣1*x.1-1))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowkeys_10 : cert_part10.map Prod.fst=L2_part10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowcheck_10 : cert_part10.all (fun x : ℕ×ℕ => A.contains (1*x.1-1) || decide (1<x.2 ∧ x.2<1*x.1-1 ∧ x.2∣1*x.1-1))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowkeys_11 : cert_part11.map Prod.fst=L2_part11 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowcheck_11 : cert_part11.all (fun x : ℕ×ℕ => A.contains (1*x.1-1) || decide (1<x.2 ∧ x.2<1*x.1-1 ∧ x.2∣1*x.1-1))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowkeys_12 : cert_part12.map Prod.fst=L2_part12 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowcheck_12 : cert_part12.all (fun x : ℕ×ℕ => A.contains (1*x.1-1) || decide (1<x.2 ∧ x.2<1*x.1-1 ∧ x.2∣1*x.1-1))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowkeys_13 : cert_part13.map Prod.fst=L2_part13 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowcheck_13 : cert_part13.all (fun x : ℕ×ℕ => A.contains (1*x.1-1) || decide (1<x.2 ∧ x.2<1*x.1-1 ∧ x.2∣1*x.1-1))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowkeys_14 : cert_part14.map Prod.fst=L2_part14 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowcheck_14 : cert_part14.all (fun x : ℕ×ℕ => A.contains (1*x.1-1) || decide (1<x.2 ∧ x.2<1*x.1-1 ∧ x.2∣1*x.1-1))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowkeys_15 : cert_part15.map Prod.fst=L2_part15 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowcheck_15 : cert_part15.all (fun x : ℕ×ℕ => A.contains (1*x.1-1) || decide (1<x.2 ∧ x.2<1*x.1-1 ∧ x.2∣1*x.1-1))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowkeys_16 : cert_part16.map Prod.fst=L2_part16 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowcheck_16 : cert_part16.all (fun x : ℕ×ℕ => A.contains (1*x.1-1) || decide (1<x.2 ∧ x.2<1*x.1-1 ∧ x.2∣1*x.1-1))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowkeys_17 : cert_part17.map Prod.fst=L2_part17 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowcheck_17 : cert_part17.all (fun x : ℕ×ℕ => A.contains (1*x.1-1) || decide (1<x.2 ∧ x.2<1*x.1-1 ∧ x.2∣1*x.1-1))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowkeys : cert.map Prod.fst=L2 := by simp only [cert,L2,List.map_append,rowkeys_0,rowkeys_1,rowkeys_2,rowkeys_3,rowkeys_4,rowkeys_5,rowkeys_6,rowkeys_7,rowkeys_8,rowkeys_9,rowkeys_10,rowkeys_11,rowkeys_12,rowkeys_13,rowkeys_14,rowkeys_15,rowkeys_16,rowkeys_17]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem rowcheck : cert.all (fun x : ℕ×ℕ => A.contains (1*x.1-1) || decide (1<x.2 ∧ x.2<1*x.1-1 ∧ x.2∣1*x.1-1))=true := by simp only [cert,List.all_append,Bool.true_and,rowcheck_0,rowcheck_1,rowcheck_2,rowcheck_3,rowcheck_4,rowcheck_5,rowcheck_6,rowcheck_7,rowcheck_8,rowcheck_9,rowcheck_10,rowcheck_11,rowcheck_12,rowcheck_13,rowcheck_14,rowcheck_15,rowcheck_16,rowcheck_17]
private def next_2 : ℕ→Bool := fun j => decide (50000001≤j*2) || L.contains (j*2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_2_0 : L2_part0.all next_2=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_2_1 : L2_part1.all next_2=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_2_2 : L2_part2.all next_2=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_2_3 : L2_part3.all next_2=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_2_4 : L2_part4.all next_2=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_2_5 : L2_part5.all next_2=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_2_6 : L2_part6.all next_2=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_2_7 : L2_part7.all next_2=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_2_8 : L2_part8.all next_2=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_2_9 : L2_part9.all next_2=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_2_10 : L2_part10.all next_2=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_2_11 : L2_part11.all next_2=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_2_12 : L2_part12.all next_2=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_2_13 : L2_part13.all next_2=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_2_14 : L2_part14.all next_2=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_2_15 : L2_part15.all next_2=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_2_16 : L2_part16.all next_2=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_2_17 : L2_part17.all next_2=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_2 : (L.all (fun j => decide (50000001≤j*2) || L.contains (j*2)))=true := by
  change L.all next_2=true
  have first : next_2 1=true := by decide +kernel
  have second : next_2 2=true := by decide +kernel
  simp only [L,L2,List.all_cons,List.all_append,Bool.true_and,first,second,close_2_0,close_2_1,close_2_2,close_2_3,close_2_4,close_2_5,close_2_6,close_2_7,close_2_8,close_2_9,close_2_10,close_2_11,close_2_12,close_2_13,close_2_14,close_2_15,close_2_16,close_2_17]
private def next_11 : ℕ→Bool := fun j => decide (50000001≤j*11) || L.contains (j*11)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_11_0 : L2_part0.all next_11=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_11_1 : L2_part1.all next_11=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_11_2 : L2_part2.all next_11=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_11_3 : L2_part3.all next_11=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_11_4 : L2_part4.all next_11=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_11_5 : L2_part5.all next_11=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_11_6 : L2_part6.all next_11=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_11_7 : L2_part7.all next_11=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_11_8 : L2_part8.all next_11=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_11_9 : L2_part9.all next_11=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_11_10 : L2_part10.all next_11=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_11_11 : L2_part11.all next_11=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_11_12 : L2_part12.all next_11=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_11_13 : L2_part13.all next_11=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_11_14 : L2_part14.all next_11=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_11_15 : L2_part15.all next_11=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_11_16 : L2_part16.all next_11=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_11_17 : L2_part17.all next_11=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_11 : (L.all (fun j => decide (50000001≤j*11) || L.contains (j*11)))=true := by
  change L.all next_11=true
  have first : next_11 1=true := by decide +kernel
  have second : next_11 2=true := by decide +kernel
  simp only [L,L2,List.all_cons,List.all_append,Bool.true_and,first,second,close_11_0,close_11_1,close_11_2,close_11_3,close_11_4,close_11_5,close_11_6,close_11_7,close_11_8,close_11_9,close_11_10,close_11_11,close_11_12,close_11_13,close_11_14,close_11_15,close_11_16,close_11_17]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_127 : (L.all (fun j => decide (50000001≤j*127) || L.contains (j*127)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_241 : (L.all (fun j => decide (50000001≤j*241) || L.contains (j*241)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_967 : (L.all (fun j => decide (50000001≤j*967) || L.contains (j*967)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_1783 : (L.all (fun j => decide (50000001≤j*1783) || L.contains (j*1783)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_5323 : (L.all (fun j => decide (50000001≤j*5323) || L.contains (j*5323)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_5503 : (L.all (fun j => decide (50000001≤j*5503) || L.contains (j*5503)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_8191 : (L.all (fun j => decide (50000001≤j*8191) || L.contains (j*8191)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_58321 : (L.all (fun j => decide (50000001≤j*58321) || L.contains (j*58321)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_117127 : (L.all (fun j => decide (50000001≤j*117127) || L.contains (j*117127)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_131071 : (L.all (fun j => decide (50000001≤j*131071) || L.contains (j*131071)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_228223 : (L.all (fun j => decide (50000001≤j*228223) || L.contains (j*228223)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_234211 : (L.all (fun j => decide (50000001≤j*234211) || L.contains (j*234211)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_262111 : (L.all (fun j => decide (50000001≤j*262111) || L.contains (j*262111)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_466567 : (L.all (fun j => decide (50000001≤j*466567) || L.contains (j*466567)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_468421 : (L.all (fun j => decide (50000001≤j*468421) || L.contains (j*468421)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_493567 : (L.all (fun j => decide (50000001≤j*493567) || L.contains (j*493567)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_524221 : (L.all (fun j => decide (50000001≤j*524221) || L.contains (j*524221)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_524287 : (L.all (fun j => decide (50000001≤j*524287) || L.contains (j*524287)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_676147 : (L.all (fun j => decide (50000001≤j*676147) || L.contains (j*676147)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_680767 : (L.all (fun j => decide (50000001≤j*680767) || L.contains (j*680767)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_933151 : (L.all (fun j => decide (50000001≤j*933151) || L.contains (j*933151)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_979423 : (L.all (fun j => decide (50000001≤j*979423) || L.contains (j*979423)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_1048447 : (L.all (fun j => decide (50000001≤j*1048447) || L.contains (j*1048447)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_1048573 : (L.all (fun j => decide (50000001≤j*1048573) || L.contains (j*1048573)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_1283083 : (L.all (fun j => decide (50000001≤j*1283083) || L.contains (j*1283083)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_1352293 : (L.all (fun j => decide (50000001≤j*1352293) || L.contains (j*1352293)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_1361533 : (L.all (fun j => decide (50000001≤j*1361533) || L.contains (j*1361533)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_1397761 : (L.all (fun j => decide (50000001≤j*1397761) || L.contains (j*1397761)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_1811527 : (L.all (fun j => decide (50000001≤j*1811527) || L.contains (j*1811527)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_1866301 : (L.all (fun j => decide (50000001≤j*1866301) || L.contains (j*1866301)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_1873687 : (L.all (fun j => decide (50000001≤j*1873687) || L.contains (j*1873687)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_2096893 : (L.all (fun j => decide (50000001≤j*2096893) || L.contains (j*2096893)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_2704591 : (L.all (fun j => decide (50000001≤j*2704591) || L.contains (j*2704591)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_2795521 : (L.all (fun j => decide (50000001≤j*2795521) || L.contains (j*2795521)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_3747391 : (L.all (fun j => decide (50000001≤j*3747391) || L.contains (j*3747391)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_3874111 : (L.all (fun j => decide (50000001≤j*3874111) || L.contains (j*3874111)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_4194271 : (L.all (fun j => decide (50000001≤j*4194271) || L.contains (j*4194271)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_5326903 : (L.all (fun j => decide (50000001≤j*5326903) || L.contains (j*5326903)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_5409181 : (L.all (fun j => decide (50000001≤j*5409181) || L.contains (j*5409181)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_5591041 : (L.all (fun j => decide (50000001≤j*5591041) || L.contains (j*5591041)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_5722111 : (L.all (fun j => decide (50000001≤j*5722111) || L.contains (j*5722111)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_5766463 : (L.all (fun j => decide (50000001≤j*5766463) || L.contains (j*5766463)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_7457503 : (L.all (fun j => decide (50000001≤j*7457503) || L.contains (j*7457503)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_7496191 : (L.all (fun j => decide (50000001≤j*7496191) || L.contains (j*7496191)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_7835383 : (L.all (fun j => decide (50000001≤j*7835383) || L.contains (j*7835383)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_10264663 : (L.all (fun j => decide (50000001≤j*10264663) || L.contains (j*10264663)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_10305283 : (L.all (fun j => decide (50000001≤j*10305283) || L.contains (j*10305283)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_10307263 : (L.all (fun j => decide (50000001≤j*10307263) || L.contains (j*10307263)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_10818343 : (L.all (fun j => decide (50000001≤j*10818343) || L.contains (j*10818343)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_10818361 : (L.all (fun j => decide (50000001≤j*10818361) || L.contains (j*10818361)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_14930431 : (L.all (fun j => decide (50000001≤j*14930431) || L.contains (j*14930431)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_14989567 : (L.all (fun j => decide (50000001≤j*14989567) || L.contains (j*14989567)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_15841393 : (L.all (fun j => decide (50000001≤j*15841393) || L.contains (j*15841393)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_16777183 : (L.all (fun j => decide (50000001≤j*16777183) || L.contains (j*16777183)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_20528947 : (L.all (fun j => decide (50000001≤j*20528947) || L.contains (j*20528947)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_20610523 : (L.all (fun j => decide (50000001≤j*20610523) || L.contains (j*20610523)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_21632671 : (L.all (fun j => decide (50000001≤j*21632671) || L.contains (j*21632671)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_23065723 : (L.all (fun j => decide (50000001≤j*23065723) || L.contains (j*23065723)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_27615103 : (L.all (fun j => decide (50000001≤j*27615103) || L.contains (j*27615103)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_28227847 : (L.all (fun j => decide (50000001≤j*28227847) || L.contains (j*28227847)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_28984447 : (L.all (fun j => decide (50000001≤j*28984447) || L.contains (j*28984447)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_29212543 : (L.all (fun j => decide (50000001≤j*29212543) || L.contains (j*29212543)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_29297971 : (L.all (fun j => decide (50000001≤j*29297971) || L.contains (j*29297971)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_29719777 : (L.all (fun j => decide (50000001≤j*29719777) || L.contains (j*29719777)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_29750467 : (L.all (fun j => decide (50000001≤j*29750467) || L.contains (j*29750467)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_29860351 : (L.all (fun j => decide (50000001≤j*29860351) || L.contains (j*29860351)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_29860861 : (L.all (fun j => decide (50000001≤j*29860861) || L.contains (j*29860861)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_29979133 : (L.all (fun j => decide (50000001≤j*29979133) || L.contains (j*29979133)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_31588351 : (L.all (fun j => decide (50000001≤j*31588351) || L.contains (j*31588351)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_33292033 : (L.all (fun j => decide (50000001≤j*33292033) || L.contains (j*33292033)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_33554167 : (L.all (fun j => decide (50000001≤j*33554167) || L.contains (j*33554167)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_37970767 : (L.all (fun j => decide (50000001≤j*37970767) || L.contains (j*37970767)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_41057893 : (L.all (fun j => decide (50000001≤j*41057893) || L.contains (j*41057893)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_41178727 : (L.all (fun j => decide (50000001≤j*41178727) || L.contains (j*41178727)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_44728351 : (L.all (fun j => decide (50000001≤j*44728351) || L.contains (j*44728351)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_46131667 : (L.all (fun j => decide (50000001≤j*46131667) || L.contains (j*46131667)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem close_46137211 : (L.all (fun j => decide (50000001≤j*46137211) || L.contains (j*46137211)))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem closure : (S.all fun q => L.all fun j => decide (50000001≤j*q) || L.contains (j*q))=true := by
  simp only [S,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  exact ⟨close_2,close_11,close_127,close_241,close_967,close_1783,close_5323,close_5503,close_8191,close_58321,close_117127,close_131071,close_228223,close_234211,close_262111,close_466567,close_468421,close_493567,close_524221,close_524287,close_676147,close_680767,close_933151,close_979423,close_1048447,close_1048573,close_1283083,close_1352293,close_1361533,close_1397761,close_1811527,close_1866301,close_1873687,close_2096893,close_2704591,close_2795521,close_3747391,close_3874111,close_4194271,close_5326903,close_5409181,close_5591041,close_5722111,close_5766463,close_7457503,close_7496191,close_7835383,close_10264663,close_10305283,close_10307263,close_10818343,close_10818361,close_14930431,close_14989567,close_15841393,close_16777183,close_20528947,close_20610523,close_21632671,close_23065723,close_27615103,close_28227847,close_28984447,close_29212543,close_29297971,close_29719777,close_29750467,close_29860351,close_29860861,close_29979133,close_31588351,close_33292033,close_33554167,close_37970767,close_41057893,close_41178727,close_44728351,close_46131667,close_46137211⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem forced_16381 {P : Finset ℕ} {a b : ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (no1933 : 1933∉P) (c223 : 223∈P) (c1783 : 1783∈P) (c5503 : 5503∈P)
    (a20 : 20≤a) (b6 : 6≤b) (ha : a%4=2) (hb : b%4=2)
    (E : (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p)) :
    16381∈P := by
  by_contra absent
  have rules := source_rules pr E ha hb
  obtain ⟨_,_,unique,_⟩ := facts pr (prime_dvd_prime_pow (z:=11) (e:=b) (by decide)) E
  have cut : ∀p∈P,p<50000000 → p∉U → ∀q∈C,¬q∣p+1 := by
    intro p pm low nu q qc dvd
    have primes : ∀x∈C,x.Prime ∧ x≠2 ∧ x≠11 := by decide +kernel
    obtain ⟨qp,q2,q11⟩ := primes q qc
    obtain ⟨_,⟨h3,h31,h5,h61⟩,_⟩ := rules p pm q qp q2 q11 dvd
    simp only [C,List.mem_cons,List.not_mem_nil,or_false] at qc
    rcases qc with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact nu ((h3 rfl) ▸ (by decide : 5∈U))
    · exact h5 rfl
    · have e := unique 7 (by decide) (by decide) (by decide) p pm 223 c223 dvd (by decide)
      exact nu (e ▸ (by decide : 223∈U))
    · exact nu ((h31 rfl) ▸ (by decide : 61∈U))
    · have e := unique 43 (by norm_num) (by decide) (by decide) p pm 5503 c5503 dvd (by decide)
      exact nu (e ▸ (by decide : 5503∈U))
    · exact h61 rfl
    · have e := unique 223 (by norm_num) (by decide) (by decide) p pm 1783 c1783 dvd (by decide)
      exact nu (e ▸ (by decide : 1783∈U))
  have ban (x : ℕ) (xm : x∈Ban) : x∉P := by
    simp only [Ban,List.mem_cons,List.not_mem_nil,or_false] at xm
    rcases xm with rfl|rfl
    · exact no1933
    · exact absent
  have sourceRow : U.all (fun x => decide (x∉C → x∈S))=true := by decide +kernel
  have squareRow : Sq.all (fun q => decide (q.Prime ∧ q≠2 ∧ q≠11))=true := by decide +kernel
  have ar : ∀k∈L,(k-1).Prime → k-1∈A := by
    intro k km kp
    have ln : k∈L2 := by
      have lim := kp.two_le
      simp only [L,List.mem_cons] at km
      rcases km with h|h|h <;> first | exact h | omega
    simpa only [one_mul] using prime_list 1 A L2 cert rowkeys rowcheck ln (by simpa using kp)
  have cl := finite_prefix (N:=50000000) (S:=S) (U:=U) (C:=C) (Ban:=Ban) (L:=L) (A:=A) (Sq:=Sq) pr (fun p pm q qp q2 q11 d => ⟨(rules p pm q qp q2 q11 d).1,(rules p pm q qp q2 q11 d).2.2⟩)
    cut ban ⟨fun x xm => of_decide_eq_true (List.all_eq_true.mp sourceRow x xm),by decide,by decide⟩
    (fun q qm => of_decide_eq_true (List.all_eq_true.mp squareRow q qm))
    (by decide : 1∈L) closure ar (by decide +kernel)
  apply envelope U Reps 50000000 10 (by decide) (by decide) pr a20 b6 ha hb E cl
  · have row : ([3,5,31,61]:List ℕ).all (fun p => U.contains p)=true := by decide +kernel
    exact fun p pm => List.contains_iff_mem.mp (List.all_eq_true.mp row p pm)
  · apply grouped_fees U Reps tag gate (fun p pm => of_decide_eq_true (List.all_eq_true.mp price_table p pm))
    exact fun t tp t2 t11 => unique t tp t2 (by simpa using t11)
  · decide +kernel

end OriginalFourth

namespace TerminalVisits
open Finset
private theorem small_factor {p q : ℕ} (hp : p.Prime) (p2 : p ≠ 2)
    (hq : q ∈ (p+1).primeFactorsList) : q < p := by
  have qp := Nat.prime_of_mem_primeFactorsList hq
  have qd := Nat.dvd_of_mem_primeFactorsList hq
  have qle := Nat.le_of_dvd (Nat.succ_pos p) qd
  have non : q ≠ p+1 := by
    intro h
    have e := hp.eq_two_or_odd.resolve_left p2
    have := qp.eq_two_or_odd
    have := hp.two_le
    omega
  have qp' : q ≠ p := by
    intro h
    subst q
    have one : p ∣ 1 := by simpa using (Nat.dvd_add_right (dvd_refl p)).mp qd
    exact hp.not_dvd_one one
  omega

private def visitsBase (t p : ℕ) : ℕ :=
  if h : p.Prime ∧ p ≠ 2 ∧ p ≠ 11 then
    (if p=t then 1 else 0) + ((p+1).primeFactorsList.attach.map (fun q => visitsBase t q.val)).sum
  else 0
termination_by p
decreasing_by exact small_factor h.1 h.2.1 q.property

private def V (t n : ℕ) : ℕ := (n.primeFactorsList.map (visitsBase t)).sum

private theorem Vone (t : ℕ) : V t 1=0 := by simp [V]

private theorem Vmul (t : ℕ) {x y : ℕ} (hx : x≠0) (hy : y≠0) : V t (x*y)=V t x+V t y := by
  simpa [V] using ((Nat.perm_primeFactorsList_mul hx hy).map (visitsBase t)).sum_eq

private theorem Vprime (t : ℕ) {p : ℕ} (pr : p.Prime) : V t p=visitsBase t p := by simp [V,Nat.primeFactorsList_prime pr]

private theorem Vtwo (t : ℕ) : V t 2=0 := by
  rw [Vprime t Nat.prime_two]; conv_lhs => rw [visitsBase]
  simp

private theorem Veleven (t : ℕ) : V t 11=0 := by
  rw [Vprime t (by decide)]; conv_lhs => rw [visitsBase]
  simp

private theorem Vordinary (t : ℕ) {p : ℕ} (pr : p.Prime) (p2 : p≠2) (p11 : p≠11) :
    V t p=(if p=t then 1 else 0)+V t (p+1) := by
  rw [Vprime t pr]; conv_lhs => rw [visitsBase]
  simp [pr,p2,p11,V]

private theorem Vpow (t : ℕ) {x : ℕ} (hx : x≠0) (a : ℕ) : V t (x^a)=a*V t x := by
  induction a with
  | zero => simp [Vone]
  | succ e ih => rw [pow_succ,Vmul t (pow_ne_zero _ hx) hx,ih,Nat.succ_mul]

private theorem Vprod (t : ℕ) (P : Finset ℕ) (f : ℕ→ℕ) (h : ∀p∈P,0<f p) : V t (∏p∈P,f p)=∑p∈P,V t (f p) := by
  induction P using Finset.induction_on with
  | empty => simp [Vone]
  | insert i P im ih =>
    have good : ∀ p∈P,0<f p := fun p pm => h p (Finset.mem_insert_of_mem pm)
    rw [Finset.prod_insert im,Finset.sum_insert im,Vmul t (h i (Finset.mem_insert_self _ _)).ne' (Finset.prod_pos good).ne',ih good]

private theorem visits_partition {P : Finset ℕ} {a b : ℕ} (t : ℕ)
    (hp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠11)
    (balance : (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p)) :
    V t (2^a+1)+V t (1+11^b) = if t∈P then 1 else 0 := by
  have pp : ∀p∈P,0<p := fun p pm => (hp p pm).1.pos
  have pn : ∀p∈P,0<p+1 := fun p _ => Nat.succ_pos p
  have eq := congrArg (V t) balance
  rw [Vmul t (mul_ne_zero (by positivity) (by positivity)) (Finset.prod_pos pn).ne',
    Vmul t (mul_ne_zero (by positivity) (by positivity)) (Finset.prod_pos pp).ne',
    Vmul t (by positivity) (by positivity), Vmul t (by positivity) (by positivity),
    Vprod t P _ pn,Vprod t P _ pp,Vpow t (by decide) (a+1),Vpow t (by decide) b,Vtwo,Veleven] at eq
  have terms : (∑p∈P,V t p)=(if t∈P then 1 else 0)+∑p∈P,V t (p+1) := by
    calc (∑p∈P,V t p) = ∑p∈P, ((if p=t then 1 else 0)+V t (p+1)) :=
          Finset.sum_congr rfl (fun p pm => Vordinary t (hp p pm).1 (hp p pm).2.1 (hp p pm).2.2)
         _ = _ := by rw [Finset.sum_add_distrib]; simp
  rw [terms] at eq
  omega


private def adjust (K : Finset ℕ) (p : ℕ) : ℚ :=
  if p∈K then (p:ℚ)/(p+1) else 1

private def baseResidual (K : Finset ℕ) (p : ℕ) : ℚ :=
  if _h : p.Prime ∧ p≠2 ∧ p≠11 then
    adjust K p * ((p+1).primeFactorsList.attach.map (fun q => baseResidual K q.val)).prod
  else p
termination_by p
decreasing_by exact small_factor _h.1 _h.2.1 q.property

private def residual (K : Finset ℕ) (n : ℕ) : ℚ :=
  if n = 0 then 0 else (n.primeFactorsList.map (baseResidual K)).prod

private theorem residual_prime (K : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    residual K p = baseResidual K p := by
  simp [residual,hp.ne_zero,Nat.primeFactorsList_prime hp]

private theorem residual_mul (K : Finset ℕ) (a b : ℕ) :
    residual K (a*b) = residual K a * residual K b := by
  rcases eq_or_ne a 0 with rfl|ha
  · simp [residual]
  rcases eq_or_ne b 0 with rfl|hb
  · simp [residual]
  simp only [residual, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
  simpa using ((Nat.perm_primeFactorsList_mul ha hb).map (baseResidual K)).prod_eq

private def R (K : Finset ℕ) : ℕ →* ℚ where
  toFun := residual K
  map_one' := by simp [residual]
  map_mul' := residual_mul K

private theorem residualOrdinary (K : Finset ℕ) {p : ℕ} (h : p.Prime) (h2 : p≠2) (h11 : p≠11) :
    R K p = adjust K p * R K (p+1) := by
  change residual K p = adjust K p * residual K (p+1)
  rw [residual_prime K h]
  conv_lhs => rw [baseResidual]
  simp [h,h2,h11,residual]

private theorem residual2 (K : Finset ℕ) : R K 2 = 2 := by
  change residual K 2 = 2
  rw [residual_prime K Nat.prime_two]
  conv_lhs => rw [baseResidual]
  simp

private theorem residual11 (K : Finset ℕ) : R K 11 = 11 := by
  change residual K 11 = 11
  rw [residual_prime K (by decide)]
  conv_lhs => rw [baseResidual]
  simp

private theorem list_residual_bound {K : Finset ℕ} {l : List ℕ} (good : ∀ q∈l, (q:ℚ)≤baseResidual K q) :
    (l.prod:ℚ) ≤ (l.map (baseResidual K)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.prod_cons,List.map_cons,Nat.cast_mul]
    exact mul_le_mul (good a (by simp)) (ih (fun q hq => good q (by simp [hq])))
      (by positivity) ((Nat.cast_nonneg a).trans (good a (by simp)))

private theorem residualCoreBound (K : Finset ℕ) (p : ℕ) : (p:ℚ) ≤ baseResidual K p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h : p.Prime ∧ p ≠ 2 ∧ p ≠ 11
    · have hb := list_residual_bound (K:=K) (l:=(p+1).primeFactorsList)
        (fun q hq => ih q (small_factor h.1 h.2.1 hq))
      rw [Nat.prod_primeFactorsList (Nat.succ_ne_zero p)] at hb
      push_cast at hb
      conv_rhs => rw [baseResidual]
      simp only [dif_pos h, List.attach_map_val]
      by_cases hit : p∈K
      · rw [adjust,if_pos hit]
        calc (p:ℚ) = (p:ℚ)/(p+1)*(p+1) := by field_simp
             _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
      · rw [adjust,if_neg hit,one_mul]
        linarith
    · conv_rhs => rw [baseResidual]
      simp [h]

private theorem residual_bound (K : Finset ℕ) (n : ℕ) : (n:ℚ)≤R K n := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp [R,residual]
  have hb := list_residual_bound (K:=K) (l:=n.primeFactorsList) (fun q _ => residualCoreBound K q)
  rw [Nat.prod_primeFactorsList hn] at hb
  simpa [R,residual,hn] using hb

private def cost (p : ℕ) : ℚ := ((p:ℚ)+1)/p

private theorem residual_product {K P : Finset ℕ} (hp : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠11) (sub : K⊆P) :
    (∏p∈P,R K (p+1)) = (∏p∈K,cost p)*(∏p∈P,R K p) := by
  let mask := fun p : ℕ => if p∈K then cost p else 1
  have each (p : ℕ) (mem : p∈P) : R K (p+1) = mask p * R K p := by
    obtain ⟨prime,p2,p11⟩ := hp p mem
    rw [residualOrdinary K prime p2 p11]
    have pos : (0:ℚ)<p := by exact_mod_cast prime.pos
    by_cases hit : p∈K
    · simp only [mask,adjust,if_pos hit,cost]
      field_simp
    · simp [mask,adjust,hit]
  have masks : (∏p∈P,mask p) = ∏p∈K,cost p := by
    calc (∏p∈P,mask p) = ∏p∈K,mask p :=
           (Finset.prod_subset sub (fun p _ pk => by simp [mask,pk])).symm
         _ = _ := Finset.prod_congr rfl (fun p pk => by simp [mask,pk])
  rw [Finset.prod_congr rfl each, Finset.prod_mul_distrib, masks]

private theorem residual_window {K P : Finset ℕ} {a b : ℕ}
    (hp : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠11) (sub : K⊆P)
    (balance : (2^a+1)*(1+11^b)*(∏p∈P,(p+1)) = 2^(a+1)*11^b*(∏p∈P,p)) :
    (∏p∈K,cost p)*R K (2^a+1)*R K (1+11^b) = (2:ℚ)^(a+1)*11^b ∧
    (2:ℚ)^a < R K (2^a+1) ∧ (∏p∈K,cost p)*R K (2^a+1) < (2:ℚ)^(a+1) := by
  have lhs := congrArg (R K) balance
  simp only [map_mul,map_prod (R K) (fun p => p+1) P,map_prod (R K) (fun p=>p) P,map_pow,residual2,residual11] at lhs
  rw [residual_product hp sub] at lhs
  have pc : 0 < ∏p∈P,R K p := Finset.prod_pos fun p pm =>
    (show 0<(p:ℚ) by exact_mod_cast (hp p pm).1.pos).trans_le (residual_bound K p)
  have eq : (∏p∈K,cost p)*R K (2^a+1)*R K (1+11^b) = (2:ℚ)^(a+1)*11^b := by
    apply mul_right_cancel₀ pc.ne'
    convert lhs using 1; ring
  have x := residual_bound K (2^a+1)
  have y := residual_bound K (1+11^b)
  push_cast at x y
  have bl : (2:ℚ)^a < R K (2^a+1) := by linarith
  refine ⟨eq,bl,?_⟩
  have pos : 0<(∏p∈K,cost p)*R K (2^a+1) := by
    apply mul_pos (Finset.prod_pos (fun p pm => ?_)) ((by positivity : (0:ℚ) < 2^a).trans bl)
    have hg : 0<(p:ℚ) := by exact_mod_cast (hp p (sub pm)).1.pos
    exact div_pos (by positivity) hg
  apply lt_of_mul_lt_mul_right (a:=(11:ℚ)^b)
  · rw [←eq]
    exact mul_lt_mul_of_pos_left (by linarith) pos
  · positivity


private theorem residual_divisor (K : Finset ℕ) {m d : ℕ} (dm : d∣m) :
    (m:ℚ)*R K d ≤ (d:ℚ)*R K m := by
  obtain ⟨k,rfl⟩ := dm
  rw [map_mul,Nat.cast_mul]
  have hd : 0 ≤ (d:ℚ)*R K d := mul_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (residual_bound K d))
  nlinarith only [mul_le_mul_of_nonneg_left (residual_bound K k) hd]

private theorem recombine_list (c : ℚ) (t : ℕ) (F G : ℕ→*ℚ) (l : List ℕ)
    (hs : ∀p∈l,F p=G p*c^(V t p)) : (l.map F).prod=(l.map G).prod*c^(l.map (V t)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,pow_add]
    rw [hs p (by simp),ih (fun q qm => hs q (by simp [qm]))]
    ring

private theorem recombine (c : ℚ) (t : ℕ) (F G : ℕ→*ℚ) (n : ℕ) (nz : n≠0)
    (hs : ∀p∈n.primeFactorsList,F p=G p*c^(V t p)) : F n=G n*c^(V t n) := by
  have equality := recombine_list c t F G n.primeFactorsList hs
  have visit : n.primeFactorsList.map (V t)=n.primeFactorsList.map (visitsBase t) :=
    List.map_congr_left (fun _ qm => Vprime t (Nat.prime_of_mem_primeFactorsList qm))
  rw [←map_list_prod,←map_list_prod,Nat.prod_primeFactorsList nz,visit] at equality
  exact equality

private theorem mark_one (K : Finset ℕ) (t : ℕ) (fresh : t∉K) {n : ℕ} (nz : n≠0) :
    R K n=R (insert t K) n*(cost t)^(V t n) := by
  have primes (p : ℕ) (pr : p.Prime) : R K p=R (insert t K) p*(cost t)^(V t p) := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      rcases eq_or_ne p 2 with rfl|p2
      · simp [residual2,Vtwo]
      rcases eq_or_ne p 11 with rfl|p11
      · simp [residual11,Veleven]
      have children := recombine (cost t) t (R K) (R (insert t K)) (p+1) (Nat.succ_ne_zero _)
        (fun q qm => ih q (small_factor pr p2 qm) (Nat.prime_of_mem_primeFactorsList qm))
      rw [residualOrdinary K pr p2 p11,residualOrdinary (insert t K) pr p2 p11,Vordinary t pr p2 p11,children]
      by_cases same : p=t
      · subst t
        have pp : (p:ℚ)≠0 := by exact_mod_cast pr.ne_zero
        have up : (p:ℚ)+1≠0 := by positivity
        simp only [adjust,if_neg fresh,Finset.mem_insert_self,if_true,one_mul,pow_add,pow_one,cost]
        field_simp
      · simp only [if_neg same,zero_add]
        simp [adjust,same,mul_assoc]
  exact recombine (cost t) t (R K) (R (insert t K)) n nz (fun p pm => primes p (Nat.prime_of_mem_primeFactorsList pm))

private theorem marks (K : Finset ℕ) {n : ℕ} (nz : n≠0) :
    R ∅ n=R K n*(∏t∈K,(cost t)^(V t n)) := by
  induction K using Finset.induction_on with
  | empty => simp
  | insert t K fresh ih =>
    rw [Finset.prod_insert fresh,ih,mark_one K t fresh nz]
    ring

private theorem seed_partition {K P : Finset ℕ} {a b : ℕ} (hp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠11) (sub : K⊆P)
    (bal : (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p)) :
    ∃U⊆K,R ∅ (2^a+1)=R K (2^a+1)*(∏p∈U,cost p) ∧
         R ∅ (1+11^b)=R K (1+11^b)*(∏p∈K\U,cost p) := by
  let U := K.filter (fun p => V p (2^a+1)=1)
  have rule (t : ℕ) (tm : t∈K) : V t (2^a+1)+V t (1+11^b)=1 := by simpa [sub tm] using visits_partition t hp bal
  have eqA : (∏p∈K,(cost p)^(V p (2^a+1)))=(∏p∈U,cost p) := by
    rw [show (∏p∈U,cost p)=∏p∈K,if V p (2^a+1)=1 then cost p else 1 from Finset.prod_filter _ _]
    apply Finset.prod_congr rfl
    intro p pm
    by_cases h : V p (2^a+1)=1
    · simp [h]
    · have := rule p pm; simp [show V p (2^a+1)=0 by omega]
  have complement : K\U=K.filter (fun p => V p (1+11^b)=1) := by
    ext p
    simp only [Finset.mem_sdiff,Finset.mem_filter,U]
    constructor
    · rintro ⟨pm,h⟩; exact ⟨pm,by have := rule p pm; by_contra! z; exact h ⟨pm,by omega⟩⟩
    · rintro ⟨pm,h⟩; exact ⟨pm,fun ⟨_,x⟩ => by have := rule p pm; omega⟩
  have eqB : (∏p∈K,(cost p)^(V p (1+11^b)))=(∏p∈K\U,cost p) := by
    rw [complement,Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p pm
    by_cases h : V p (1+11^b)=1
    · simp [h]
    · have := rule p pm; simp [show V p (1+11^b)=0 by omega]
  refine ⟨U,Finset.filter_subset _ _,?_,?_⟩
  · rw [marks K (by positivity : 2^a+1≠0),eqA]
  · rw [marks K (by positivity : 1+11^b≠0),eqB]


private theorem visits_expand (t n : ℕ) : V t n=(n.primeFactorsList.map (V t)).sum :=
  congrArg List.sum (List.map_congr_left (fun _ qm => (Vprime t (Nat.prime_of_mem_primeFactorsList qm)).symm))

private theorem zero_list (f : ℕ→ℕ) (l : List ℕ) (h : ∀q∈l,f q=0) : (l.map f).sum=0 := by
  induction l with
  | nil => simp
  | cons q l ih => simp [h q (by simp),ih (fun p pm => h p (by simp [pm]))]

private theorem visits_below (t p : ℕ) (hp : p.Prime) (small : p<t) : V t p=0 := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rcases eq_or_ne p 2 with rfl|p2
    · exact Vtwo t
    rcases eq_or_ne p 11 with rfl|p11
    · exact Veleven t
    rw [Vordinary t hp p2 p11,if_neg (Nat.ne_of_lt small),zero_add,visits_expand]
    apply zero_list
    intro q qm
    exact ih q (small_factor hp p2 qm) (Nat.prime_of_mem_primeFactorsList qm) ((small_factor hp p2 qm).trans small)

private theorem visits_self (t : ℕ) (tp : t.Prime) (t2 : t≠2) (t11 : t≠11) : V t t=1 := by
  rw [Vordinary t tp t2 t11,if_pos rfl,visits_expand]
  suffices hh : (((t+1).primeFactorsList.map (V t)).sum)=0 by rw [hh,Nat.add_zero]
  apply zero_list
  intro q qm
  exact visits_below t q (Nat.prime_of_mem_primeFactorsList qm) (small_factor tp t2 qm)

private theorem visit_dvd (t : ℕ) {d n : ℕ} (hd : d∣n) (nz : n≠0) : V t d ≤ V t n := by
  obtain ⟨k,rfl⟩ := hd
  rw [Vmul t (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)]
  omega

private theorem visits_on_edge {s t : ℕ} (sp : s.Prime) (s2 : s≠2) (s11 : s≠11)
    (tp : t.Prime) (t2 : t≠2) (t11 : t≠11) (edge : t∣s+1) (n : ℕ) : V s n≤V t n := by
  have combine (m : ℕ) (all : ∀p∈m.primeFactorsList,V s p≤V t p) : V s m≤V t m := by
    rw [visits_expand s,visits_expand t]
    have go (l : List ℕ) (h : ∀p∈l,V s p≤V t p) : (l.map (V s)).sum≤(l.map (V t)).sum := by
      induction l with
      | nil => simp
      | cons a l ih => exact Nat.add_le_add (h a (by simp)) (ih (fun q qm => h q (by simp [qm])))
    exact go _ all
  have primes (p : ℕ) (pr : p.Prime) : V s p≤V t p := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      rcases eq_or_ne p 2 with rfl|p2
      · simp [Vtwo]
      rcases eq_or_ne p 11 with rfl|p11
      · simp [Veleven]
      by_cases same : s=p
      · subst p
        rw [visits_self s sp s2 s11,Vordinary t sp s2 s11]
        have hv := visit_dvd t edge (Nat.succ_ne_zero _)
        rw [visits_self t tp t2 t11] at hv
        omega
      · rw [Vordinary s pr p2 p11,if_neg (Ne.symm same),zero_add,Vordinary t pr p2 p11]
        have child := combine (p+1) (fun q qm => ih q (small_factor pr p2 qm) (Nat.prime_of_mem_primeFactorsList qm))
        omega
  exact combine n (fun p pm => primes p (Nat.prime_of_mem_primeFactorsList pm))

private theorem same_seed_on_edge {P : Finset ℕ} {a b s t : ℕ} (hp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠11)
    (bal : (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p)) (sm : s∈P) (tm : t∈P) (edge : t∣s+1) :
    V s (2^a+1)=V t (2^a+1) ∧ V s (1+11^b)=V t (1+11^b) := by
  have r := visits_on_edge (hp s sm).1 (hp s sm).2.1 (hp s sm).2.2 (hp t tm).1 (hp t tm).2.1 (hp t tm).2.2 edge
  obtain ⟨la,lb⟩ := And.intro (r (2^a+1)) (r (1+11^b))
  have sa := visits_partition s hp bal
  have ta := visits_partition t hp bal
  rw [if_pos sm] at sa
  rw [if_pos tm] at ta
  constructor <;> omega


private theorem complete_marks {P : Finset ℕ} {a b : ℕ} (hp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠11)
    (bal : (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p)) :
    R P (2^a+1)=(2:ℚ)^a+1 ∧ R P (1+11^b)=1+(11:ℚ)^b := by
  have hv := (residual_window hp (show P⊆P from Finset.Subset.rfl) bal).1
  have product : (∏p∈P,((p:ℚ)+1))=(∏p∈P,cost p)*(∏p∈P,(p:ℚ)) := by
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p pm
    have pp : (p:ℚ)≠0 := by exact_mod_cast (hp p pm).1.ne_zero
    simp [cost,pp]
  have natural := congrArg (fun k : ℕ => (k:ℚ)) bal
  push_cast at natural
  rw [product] at natural
  have pos : 0 < ∏p∈P,(p:ℚ) := Finset.prod_pos fun p pm => by exact_mod_cast (hp p pm).1.pos
  have cpos : 0 < ∏p∈P,cost p := Finset.prod_pos fun p pm => by
    have pp : 0<(p:ℚ) := by exact_mod_cast (hp p pm).1.pos
    dsimp [cost]; positivity
  have plain : (∏p∈P,cost p)*(((2:ℚ)^a+1)*(1+(11:ℚ)^b))=(2:ℚ)^(a+1)*11^b := by
    apply mul_right_cancel₀ pos.ne'
    simpa only [mul_assoc,mul_comm,mul_left_comm] using natural
  have xy : R P (2^a+1)*R P (1+11^b)=((2:ℚ)^a+1)*(1+(11:ℚ)^b) := by
    apply mul_left_cancel₀ cpos.ne'
    rw [plain,←mul_assoc,hv]
  have x := residual_bound P (2^a+1)
  have y := residual_bound P (1+11^b)
  push_cast at x y
  constructor
  · apply le_antisymm _ x
    by_contra! h
    have strict := mul_lt_mul_of_pos_right h (show 0<1+(11:ℚ)^b by positivity)
    have weak := mul_le_mul_of_nonneg_left y (x.trans' (by positivity : 0≤(2:ℚ)^a+1))
    linarith only [strict,weak,xy]
  · apply le_antisymm _ y
    by_contra! h
    have strict := mul_lt_mul_of_pos_left h (show 0<(2:ℚ)^a+1 by positivity)
    have weak := mul_le_mul_of_nonneg_right x (y.trans' (by positivity : 0≤1+(11:ℚ)^b))
    linarith only [strict,weak,xy]

private theorem two_seed_products {P : Finset ℕ} {a b : ℕ} (hp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠11)
    (bal : (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p)) :
    ∃U⊆P,R ∅ (2^a+1)=((2:ℚ)^a+1)*(∏p∈U,cost p) ∧
         R ∅ (1+11^b)=(1+(11:ℚ)^b)*(∏p∈P\U,cost p) := by
  obtain ⟨U,sub,x,y⟩ := seed_partition hp (show P⊆P from Finset.Subset.rfl) bal
  obtain ⟨f,g⟩ := complete_marks hp bal
  exact ⟨U,sub,f ▸ x,g ▸ y⟩


private def baseWeight (p : ℕ) : ℕ :=
  if _h : p.Prime ∧ p ≠ 2 ∧ p ≠ 11 then
    ((p+1).primeFactorsList.attach.map (fun q => baseWeight q.val)).prod
  else p
termination_by p
decreasing_by exact small_factor _h.1 _h.2.1 q.property

private def weight (n : ℕ) : ℕ :=
  if n = 0 then 0 else (n.primeFactorsList.map baseWeight).prod

private theorem weight_prime {p : ℕ} (hp : p.Prime) : weight p = baseWeight p := by
  simp [weight,hp.ne_zero,Nat.primeFactorsList_prime hp]

private theorem weight_mul (a b : ℕ) : weight (a*b) = weight a * weight b := by
  rcases eq_or_ne a 0 with rfl|ha
  · simp [weight]
  rcases eq_or_ne b 0 with rfl|hb
  · simp [weight]
  simp only [weight, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
  simpa using ((Nat.perm_primeFactorsList_mul ha hb).map baseWeight).prod_eq

private def W : ℕ →* ℕ where
  toFun := weight
  map_one' := by simp [weight]
  map_mul' := weight_mul

private theorem ordinary {p : ℕ} (h : p.Prime) (h2 : p≠2) (h11 : p≠11) : W p = W (p+1) := by
  change weight p = weight (p+1)
  rw [weight_prime h]
  conv_lhs => rw [baseWeight]
  simp [h,h2,h11,weight]

private theorem weight2 : W 2 = 2 := by
  change weight 2 = 2
  rw [weight_prime Nat.prime_two]
  conv_lhs => rw [baseWeight]
  simp

private theorem weight11 : W 11 = 11 := by
  change weight 11 = 11
  rw [weight_prime (by decide)]
  conv_lhs => rw [baseWeight]
  simp


private theorem primes_determine_weight {F G : ℕ →* ℚ} {n : ℕ} (nz : n≠0)
    (agree : ∀ p ∈ n.primeFactorsList, F p=G p) : F n=G n := by
  have step : (n.primeFactorsList.map F).prod=(n.primeFactorsList.map G).prod :=
    congrArg List.prod (List.map_congr_left agree)
  simpa only [←map_list_prod,Nat.prod_primeFactorsList nz] using step

theorem unique_terminal_weight {K : Finset ℕ} {F : ℕ →* ℚ}
    (f2 : F 2=2) (f11 : F 11=11)
    (fn : ∀ p : ℕ, p.Prime → p≠2 → p≠11 → F p=(if p∈K then (p:ℚ)/(p+1) else 1)*F (p+1))
    {n : ℕ} (nz : n≠0) : F n=R K n := by
  have primes (p : ℕ) (pr : p.Prime) : F p=R K p := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      rcases eq_or_ne p 2 with rfl|p2
      · rw [f2,residual2]
      rcases eq_or_ne p 11 with rfl|p11
      · rw [f11,residual11]
      rw [fn p pr p2 p11,residualOrdinary K pr p2 p11]
      exact congrArg (fun z => adjust K p*z) (primes_determine_weight (Nat.succ_ne_zero p)
        (fun q hq => ih q (small_factor pr p2 hq) (Nat.prime_of_mem_primeFactorsList hq)))
  exact primes_determine_weight nz (fun q hq => primes q (Nat.prime_of_mem_primeFactorsList hq))


private theorem unmarked_is_weight {n : ℕ} (nz : n≠0) : R ∅ n=(W n:ℚ) := by
  let F : ℕ→*ℚ := (Nat.castRingHom ℚ).toMonoidHom.comp W
  have f2 : F 2=2 := by change (W 2:ℚ)=2; rw [weight2]; norm_num
  have f11 : F 11=11 := by change (W 11:ℚ)=11; rw [weight11]; norm_num
  have rule (p : ℕ) (pr : p.Prime) (p2 : p≠2) (p11 : p≠11) :
      F p=(if p∈(∅:Finset ℕ) then (p:ℚ)/(p+1) else 1)*F (p+1) := by
    simp only [Finset.notMem_empty,if_false,one_mul]
    change (W p:ℚ)=(W (p+1):ℚ)
    rw [ordinary pr p2 p11]
  exact (unique_terminal_weight f2 f11 rule nz).symm

private theorem extract_powers {u v x y : ℕ} (eqn : x*y=2^u*11^v) :
    ∃i≤u,∃j≤v,x=2^i*11^j := by
  induction v generalizing x y with
  | zero =>
    have dx : x∣2^u := ⟨y,by simpa using eqn.symm⟩
    obtain ⟨i,lim,xi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dx
    exact ⟨i,lim,0,le_rfl,by simpa using xi⟩
  | succ v ih =>
    have hd : 11∣x*y := ⟨2^u*11^v,by rw [eqn,pow_succ]; ring⟩
    rcases (show Nat.Prime 11 by decide).dvd_mul.mp hd with h|h
    · obtain ⟨k,hk⟩ := h
      have small : k*y=2^u*11^v := Nat.eq_of_mul_eq_mul_left (by decide : 0<11) (by
        calc 11*(k*y) = x*y := by rw [hk]; ring
             _ = _ := by rw [eqn,pow_succ]; ring)
      obtain ⟨i,hi,j,hj,he⟩ := ih small
      exact ⟨i,hi,j+1,by omega,by rw [hk,he,pow_succ]; ring⟩
    · obtain ⟨k,hk⟩ := h
      have small : x*k=2^u*11^v := Nat.eq_of_mul_eq_mul_left (by decide : 0<11) (by
        calc 11*(x*k) = x*y := by rw [hk]; ring
             _ = _ := by rw [eqn,pow_succ]; ring)
      obtain ⟨i,hi,j,hj,he⟩ := ih small
      exact ⟨i,hi,j,by omega,he⟩

private theorem terminal_powers {P : Finset ℕ} {a b : ℕ} (hp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠11)
    (bal : (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p)) :
    ∃i≤a+1,∃j≤b,W (2^a+1)=2^i*11^j ∧ W (1+11^b)=2^(a+1-i)*11^(b-j) := by
  have rat := (residual_window (K:=∅) hp (Finset.empty_subset P) bal).1
  rw [Finset.prod_empty,one_mul,unmarked_is_weight (by positivity),unmarked_is_weight (by positivity)] at rat
  have w : W (2^a+1)*W (1+11^b)=2^(a+1)*11^b := by exact_mod_cast rat
  obtain ⟨i,hi,j,hj,x⟩ := extract_powers w
  refine ⟨i,hi,j,hj,x,?_⟩
  have fi : 2^i * 2^(a+1-i)=2^(a+1) := by rw [←pow_add]; congr 1; omega
  have fj : 11^j * 11^(b-j)=11^b := by rw [←pow_add]; congr 1; omega
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^i*11^j)
  calc (2^i*11^j)*W (1+11^b) = 2^(a+1)*11^b := by rwa [←x]
       _ = _ := by rw [←fi,←fj]; ring

private theorem lattice_window {P : Finset ℕ} {a b : ℕ} (hp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠11)
    (bal : (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p)) :
    ∃i≤a+1,∃j≤b,W (2^a+1)=2^i*11^j ∧ W (1+11^b)=2^(a+1-i)*11^(b-j) ∧
    ∀K⊆P,let U := K.filter (fun p => V p (2^a+1)=1);
          (2:ℚ)^a * (∏p∈U,cost p)<2^i*11^j ∧
          (∏p∈K\U,cost p)*((2:ℚ)^i*11^j)<2^(a+1) := by
  obtain ⟨i,hi,j,hj,x,y⟩ := terminal_powers hp bal
  refine ⟨i,hi,j,hj,x,y,?_⟩
  intro K sub U
  have chosen : (∏p∈K,(cost p)^(V p (2^a+1)))=∏p∈U,cost p := by
    rw [show (∏p∈U,cost p)=∏p∈K,if V p (2^a+1)=1 then cost p else 1 from Finset.prod_filter _ _]
    apply Finset.prod_congr rfl
    intro p pm
    have count := visits_partition p hp bal
    rw [if_pos (sub pm)] at count
    by_cases yes : V p (2^a+1)=1
    · simp [yes]
    · simp [show V p (2^a+1)=0 by omega]
  have mark := marks K (by positivity : 2^a+1≠0)
  rw [unmarked_is_weight (by positivity),x,chosen] at mark
  push_cast at mark
  obtain ⟨_,lower,upper⟩ := residual_window hp sub bal
  have us : U⊆K := Finset.filter_subset _ _
  have up : 0<∏p∈U,cost p := Finset.prod_pos fun p pm => by
    have pp : 0<(p:ℚ) := by exact_mod_cast (hp p (sub (us pm))).1.pos
    dsimp [cost]; positivity
  constructor
  · rw [mark]; exact mul_lt_mul_of_pos_right lower up
  · rw [mark]
    have sp := Finset.prod_sdiff (f:=cost) us
    calc (∏p∈K\U,cost p)*(R K (2^a+1)*(∏p∈U,cost p)) = ((∏p∈K\U,cost p)*(∏p∈U,cost p))*R K (2^a+1) := by ring
         _ < _ := by rwa [sp]


private theorem log_two_block (i n : ℕ) (hn : n≠0) : (2^i*n).log2=i+n.log2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have eq : 2^(i+1)*n=2*(2^i*n) := by rw [pow_succ]; ring
    rw [eq,Nat.log2_two_mul (mul_ne_zero (by positivity) hn),ih]; omega

private theorem normalized_window {P : Finset ℕ} {a b : ℕ} (hp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠11)
    (bal : (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p)) :
    ∃i≤a+1,∃j≤b,W (2^a+1)=2^i*11^j ∧ W (1+11^b)=2^(a+1-i)*11^(b-j) ∧ i+(11^j).log2=a ∧
    ∀K⊆P,let U := K.filter (fun p => V p (2^a+1)=1);
      (2:ℚ)^(11^j).log2 * (∏p∈U,cost p)<11^j ∧
      (∏p∈K\U,cost p)*(11:ℚ)^j<2*2^(11^j).log2 := by
  obtain ⟨i,hi,j,hj,x,y,test⟩ := lattice_window hp bal
  have bare := test ∅ (Finset.empty_subset _)
  simp only [Finset.filter_empty,Finset.sdiff_empty,Finset.prod_empty,mul_one,one_mul] at bare
  have left : (2:ℕ)^a<2^i*11^j := by exact_mod_cast bare.1
  have right : (2:ℕ)^i*11^j<2^(a+1) := by exact_mod_cast bare.2
  have eq := (Nat.log2_eq_iff (by positivity : 2^i*11^j≠0)).mpr ⟨left.le,right⟩
  rw [log_two_block i (11^j) (by positivity)] at eq
  refine ⟨i,hi,j,hj,x,y,eq,?_⟩
  intro K sub U
  obtain ⟨lower,upper⟩ := test K sub
  have pos : 0<(2:ℚ)^i := by positivity
  have lower' : (2:ℚ)^a*(∏p∈U,cost p)<2^i*11^j := lower
  rw [show (2:ℚ)^a=2^i*2^(11^j).log2 by rw [←pow_add,eq]] at lower'
  have l : (2:ℚ)^i*((2:ℚ)^(11^j).log2*(∏p∈U,cost p))<2^i*11^j := by simpa only [mul_assoc] using lower'
  have power : (2:ℚ)^(a+1)=2^i*(2*2^(11^j).log2) := by rw [pow_succ,←eq,pow_add]; ring
  rw [power] at upper
  have u : (2:ℚ)^i*((∏p∈K\U,cost p)*11^j)<2^i*(2*2^(11^j).log2) := by simpa only [mul_assoc,mul_left_comm,mul_comm] using upper
  exact ⟨(mul_lt_mul_iff_right₀ pos).mp l,(mul_lt_mul_iff_right₀ pos).mp u⟩


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private def core15 : Finset ℕ := {3,5,7,31,43,61,127,223,241,967,1783,5323,5503,8191,16381}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private def denominator15 : ℕ := ∏p∈core15,p
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private def numerator15 : ℕ := ∏p∈core15,(p+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private def price (g0 g1 g2 g3 g4 g5 g6 : Bool) : ℕ :=
    4*6*(if g0 then 8 else 7)*31*(if g1 then 44 else 43)*61*(if g2 then 128 else 127)*
    (if g0 then 224 else 223)*(if g3 then 242 else 241)*(if g4 then 968 else 967)*
    (if g0 then 1784 else 1783)*(if g5 then 5324 else 5323)*(if g1 then 5504 else 5503)*
    (if g6 then 8192 else 8191)*(if g6 then 16382 else 16381)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem realized_ownership {a b : ℕ} {P : Finset ℕ} (hp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠11)
    (bal : (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p))
    (sub : core15⊆P) (five : 5∣2^a+1) (sixtyone : 61∣1+11^b) :
    let A := 2^a+1
    let U := core15.filter (fun p => V p A=1)
    ∃g0 g1 g2 g3 g4 g5 g6 : Bool,let N := price g0 g1 g2 g3 g4 g5 g6;
       ([3,5,7,31,43,61,127,223,241,967,1783,5323,5503,8191,16381]: List ℕ).map (fun p => decide (V p A=1))=[true,true,g0,false,g1,false,g2,g0,g3,g4,g0,g5,g1,g6,g6] ∧ (∏p∈U,cost p)*(denominator15:ℚ)=N ∧ (∏p∈core15\U,cost p)*(N:ℚ)=numerator15 := by
  intro A U
  let B := 1+11^b
  let selected := fun p => decide (V p A=1)
  have change_mark (s t : ℕ) (sm : s∈core15) (tm : t∈core15) (edge : t∣s+1) : selected s=selected t := by
    simp only [selected,A,(same_seed_on_edge hp bal (sub sm) (sub tm) edge).1]
  have direct (p n : ℕ) (pm : p∈core15) (div : p∣n) (nz : n≠0) : 1≤V p n := by
    have v := visit_dvd p div nz
    rw [visits_self p (hp p (sub pm)).1 (hp p (sub pm)).2.1 (hp p (sub pm)).2.2] at v
    exact v
  have x5 : selected 5=true := by
    have v := direct 5 A (by decide) five (by dsimp [A]; positivity)
    have both := visits_partition 5 hp bal
    rw [if_pos (sub (by decide : 5∈core15))] at both
    exact decide_eq_true (show V 5 A=1 by dsimp [A] at *; omega)
  have x61 : selected 61=false := by
    have v := direct 61 B (by decide) sixtyone (by dsimp [B]; positivity)
    have both := visits_partition 61 hp bal
    rw [if_pos (sub (by decide : 61∈core15))] at both
    exact decide_eq_false (show ¬V 61 A=1 by dsimp [A,B] at *; omega)
  have x3 := (change_mark 5 3 (by decide) (by decide) (by decide)).symm.trans x5
  have x31 := (change_mark 61 31 (by decide) (by decide) (by decide)).symm.trans x61
  have x223 := change_mark 223 7 (by decide) (by decide) (by decide)
  have x1783 := (change_mark 1783 223 (by decide) (by decide) (by decide)).trans x223
  have x5503 := change_mark 5503 43 (by decide) (by decide) (by decide)
  have x16381 := change_mark 16381 8191 (by decide) (by decide) (by decide)
  let N := ∏p∈core15, (if selected p then p+1 else p)
  have num : N=price (selected 7) (selected 43) (selected 127) (selected 241) (selected 967) (selected 5323) (selected 8191) := by
    norm_num [N,core15,Finset.prod_insert,x3,x5,x31,x61,x223,x1783,x5503,x16381,price]
  refine ⟨selected 7,selected 43,selected 127,selected 241,selected 967,selected 5323,selected 8191,?_⟩
  dsimp only
  constructor
  · change ([3,5,7,31,43,61,127,223,241,967,1783,5323,5503,8191,16381]:List ℕ).map selected=_
    simp only [List.map_cons,List.map_nil,x3,x5,x31,x61,x223,x1783,x5503,x16381]
  rw [←num]
  have d : (denominator15:ℚ)=∏p∈core15,(p:ℚ) := by simp [denominator15]
  have allC : (∏p∈core15,cost p)*(denominator15:ℚ)=numerator15 := by
    rw [d,←Finset.prod_mul_distrib]
    simp only [numerator15,Nat.cast_prod,Nat.cast_add,Nat.cast_one]
    apply Finset.prod_congr rfl
    intro p pm
    simp [cost,show (p:ℚ)≠0 by exact_mod_cast (hp p (sub pm)).1.ne_zero]
  have c : (∏p∈U,cost p)*(denominator15:ℚ)=N := by
    rw [d,show (∏p∈U,cost p)=∏p∈core15,if V p A=1 then cost p else 1 from Finset.prod_filter _ _,←Finset.prod_mul_distrib]
    simp only [N,Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p pm
    by_cases mask : V p A=1
    · simp [mask,selected,cost,show (p:ℚ)≠0 by exact_mod_cast (hp p (sub pm)).1.ne_zero]
    · simp [mask,selected]
  refine ⟨c,?_⟩
  rw [←c,←mul_assoc,Finset.prod_sdiff (show U⊆core15 from Finset.filter_subset _ _),allC]



set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private def ds : ℕ := 394899007811829863466544584472867335
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private def ns : ℕ := 789791529413331656267356106322345984

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem weight_valuations (x y : ℕ) :
    (2^x*11^y).factorization 2=x ∧ (2^x*11^y).factorization 11=y := by
  rw [Nat.factorization_mul (by positivity) (by positivity),Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization_pow (by decide : Nat.Prime 11)]
  simp


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem insert_difference {q : ℕ} {S U : Finset ℕ} (absent : q∉U) :
    insert q S\U=insert q (S\U) := by
  ext p
  simp only [Finset.mem_sdiff,Finset.mem_insert]
  by_cases same : p=q
  · subst p; simp [absent]
  · simp [same]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem multiply_first {q : ℕ} {G D N T X : ℚ} (pos : 0<(q:ℚ)) (e : G*D=N)
    (h : T*(cost q*G)<X) (dpos : 0<D) : (T*N)*((q:ℚ)+1)<(X*D)*q := by
  unfold cost at h; field_simp [pos.ne'] at h
  have h' := mul_lt_mul_of_pos_right h dpos
  rw [←e]; linarith only [h']

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem multiply_second {q : ℕ} {G D N T X : ℚ} (pos : 0<(q:ℚ)) (e : G*D=N)
    (h : cost q*G*T<X) (dpos : 0<D) : (N*T)*((q:ℚ)+1)<(X*D)*q := by
  unfold cost at h; field_simp [pos.ne'] at h
  have h' := mul_lt_mul_of_pos_right h dpos
  rw [←e]; linarith only [h']

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem sharp_gapQ {C D : ℚ} {L q : ℕ} (dc : C<D) (cert : (D-C)*((L:ℚ)-1)≤C)
    (cross : C*((q:ℚ)+1)<D*q) : L≤q := by
  by_contra! h
  have low : (q:ℚ)+1≤(L:ℚ) := by exact_mod_cast (show q+1≤L by omega)
  have le := (mul_le_mul_of_nonneg_left (show (q:ℚ)≤(L:ℚ)-1 by linarith only [low]) (sub_nonneg.mpr dc.le)).trans cert
  linarith only [le,cross]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem sharp_gap {C D L q : ℕ} (dc : C<D) (cert : (D-C)*(L-1)≤C)
    (pos : 0<L) (cross : C*(q+1)<D*q) : L≤q := by
  by_contra! h
  have low : q≤L-1 := by omega
  have same : D=C+(D-C) := by omega
  have more := (Nat.mul_le_mul_left (D-C) low).trans cert
  rw [same,Nat.add_mul,Nat.mul_add,Nat.mul_one] at cross
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem mask_254 : ∀ g0 g1 g2 g3 g4 g5 g6 : Bool, let N:=price g0 g1 g2 g3 g4 g5 g6;
    (N*2^(11^254).log2<ds*11^254 ∧ ns*11^254<2*2^(11^254).log2*N) →
      [true,true,g0,false,g1,false,g2,g0,g3,g4,g0,g5,g1,g6,g6]=[true,true,false,false,false,false,true,false,true,false,false,false,false,true,true] ∧ N=639573007167624351164359945299689472 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
theorem owners_254 {a b : ℕ} {P : Finset ℕ} (hp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠11)
    (bal : (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p))
    (sub : core15⊆P) (five : 5∣2^a+1) (sixtyone : 61∣1+11^b)
    (physical : (W (2^a+1)).factorization 11=254) :
    ([3,5,7,31,43,61,127,223,241,967,1783,5323,5503,8191,16381]:List ℕ).map (fun p => decide (V p (2^a+1)=1))=[true,true,false,false,false,false,true,false,true,false,false,false,false,true,true] ∧
    (∀q∈P,q∉core15 → if V q (2^a+1)=1 then 247675≤q else 239522≤q) := by
  obtain ⟨i,hi,j,hj,x,y,shift,test⟩ := normalized_window hp bal
  have exactj : j=254 := by simpa only [x,(weight_valuations i j).2] using physical
  subst j
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,marks,d,c⟩ := realized_ownership hp bal sub five sixtyone
  let N := price g0 g1 g2 g3 g4 g5 g6
  let U := core15.filter (fun p => V p (2^a+1)=1)
  have ed : denominator15=ds := by decide +kernel
  have en : numerator15=ns := by decide +kernel
  have d' : (∏p∈U,cost p)*(ds:ℚ)=N := by simpa only [←ed] using d
  have c' : (∏p∈core15\U,cost p)*(N:ℚ)=ns := by simpa only [←en] using c
  have posD : 0<(ds:ℚ) := by norm_num [ds]
  have posN : 0<(N:ℚ) := by
    rw [←d']; apply mul_pos _ posD
    apply Finset.prod_pos; intro p pm
    have mem : p∈core15 := (Finset.mem_filter.mp pm).1
    have pp : 0<(p:ℚ) := by exact_mod_cast (hp p (sub mem)).1.pos
    dsimp [cost]; positivity
  obtain ⟨l,h⟩ := test core15 sub
  have lc : (2:ℚ)^(11^254).log2*N<(ds:ℚ)*11^254 := by
    calc (2:ℚ)^(11^254).log2*N = (2^(11^254).log2*(∏p∈U,cost p))*ds := by rw [←d']; ring
         _ < _ := by simpa only [mul_comm (ds:ℚ)] using mul_lt_mul_of_pos_right l posD
  have hc : (ns:ℚ)*11^254<2*2^(11^254).log2*N := by
    calc (ns:ℚ)*11^254 = ((∏p∈core15\U,cost p)*(11:ℚ)^254)*N := by rw [←c']; ring
         _ < _ := mul_lt_mul_of_pos_right h posN
  have ln : N*2^(11^254).log2<ds*11^254 := by rw [mul_comm N]; exact_mod_cast lc
  have hn : ns*11^254<2*2^(11^254).log2*N := by exact_mod_cast hc
  obtain ⟨owners,num⟩ := mask_254 g0 g1 g2 g3 g4 g5 g6 ⟨ln,hn⟩
  refine ⟨marks.trans owners,?_⟩
  intro q qm fresh
  have qpos : 0<(q:ℚ) := by exact_mod_cast (hp q qm).1.pos
  have qdz : (q:ℚ)≠0 := qpos.ne'
  have m := test (insert q core15) (Finset.insert_subset qm sub)
  let U' := (insert q core15).filter (fun p => V p (2^a+1)=1)
  change (2:ℚ)^(11^254).log2*(∏p∈U',cost p)<11^254 ∧
      (∏p∈insert q core15\U',cost p)*(11:ℚ)^254<2*2^(11^254).log2 at m
  have qu : q∉U := fun bad => fresh (Finset.mem_filter.mp bad).1
  have qv : q∉core15\U := fun bad => fresh (Finset.mem_sdiff.mp bad).1
  have nn : N=639573007167624351164359945299689472 := num
  by_cases choice : V q (2^a+1)=1
  · rw [if_pos choice]
    have ux : U'=insert q U := by simp [U',U,Finset.filter_insert,choice]
    have m1 := m.1
    rw [ux,Finset.prod_insert qu] at m1
    have cross := multiply_first qpos d' m1 posD
    rw [nn] at cross
    exact sharp_gapQ (L:=247675) (q:=q) (C:=(2:ℚ)^(11^254).log2*639573007167624351164359945299689472) (D:=(11:ℚ)^254*ds) (by decide +kernel) (by decide +kernel) cross
  · rw [if_neg choice]
    have ux : U'=U := by simp [U',U,Finset.filter_insert,choice]
    have vx : insert q core15\U'=insert q (core15\U) := by
      rw [ux]; exact insert_difference qu
    have m2 := m.2
    rw [vx,Finset.prod_insert qv] at m2
    have cross := multiply_second qpos c' m2 posN
    rw [nn] at cross
    exact sharp_gapQ (L:=239522) (q:=q) (C:=(ns:ℚ)*11^254) (D:=2*2^(11^254).log2*(639573007167624351164359945299689472:ℚ)) (by decide +kernel) (by decide +kernel) cross



namespace SmallIndices
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem realized_price {a b : ℕ} {P : Finset ℕ} (hp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠11)
    (bal : (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p))
    (sub : core15⊆P) (five : 5∣2^a+1) (sixtyone : 61∣1+11^b) :
    let A := 2^a+1
    let U := core15.filter (fun p => V p A=1)
    ∃g0 g1 g2 g3 g4 g5 g6 : Bool,let N := price g0 g1 g2 g3 g4 g5 g6;
       (∏p∈U,cost p)*(denominator15:ℚ)=N ∧ (∏p∈core15\U,cost p)*(N:ℚ)=numerator15 := by
  intro A U
  let B := 1+11^b
  let selected := fun p => decide (V p A=1)
  have change_mark (s t : ℕ) (sm : s∈core15) (tm : t∈core15) (edge : t∣s+1) : selected s=selected t := by
    simp only [selected,A,(same_seed_on_edge hp bal (sub sm) (sub tm) edge).1]
  have direct (p n : ℕ) (pm : p∈core15) (div : p∣n) (nz : n≠0) : 1≤V p n := by
    have v := visit_dvd p div nz
    rw [visits_self p (hp p (sub pm)).1 (hp p (sub pm)).2.1 (hp p (sub pm)).2.2] at v
    exact v
  have x5 : selected 5=true := by
    have v := direct 5 A (by decide) five (by dsimp [A]; positivity)
    have both := visits_partition 5 hp bal
    rw [if_pos (sub (by decide : 5∈core15))] at both
    exact decide_eq_true (show V 5 A=1 by dsimp [A] at *; omega)
  have x61 : selected 61=false := by
    have v := direct 61 B (by decide) sixtyone (by dsimp [B]; positivity)
    have both := visits_partition 61 hp bal
    rw [if_pos (sub (by decide : 61∈core15))] at both
    exact decide_eq_false (show ¬V 61 A=1 by dsimp [A,B] at *; omega)
  have x3 := (change_mark 5 3 (by decide) (by decide) (by decide)).symm.trans x5
  have x31 := (change_mark 61 31 (by decide) (by decide) (by decide)).symm.trans x61
  have x223 := change_mark 223 7 (by decide) (by decide) (by decide)
  have x1783 := (change_mark 1783 223 (by decide) (by decide) (by decide)).trans x223
  have x5503 := change_mark 5503 43 (by decide) (by decide) (by decide)
  have x16381 := change_mark 16381 8191 (by decide) (by decide) (by decide)
  let N := ∏p∈core15, (if selected p then p+1 else p)
  have num : N=price (selected 7) (selected 43) (selected 127) (selected 241) (selected 967) (selected 5323) (selected 8191) := by
    norm_num [N,core15,Finset.prod_insert,x3,x5,x31,x61,x223,x1783,x5503,x16381,price]
  refine ⟨selected 7,selected 43,selected 127,selected 241,selected 967,selected 5323,selected 8191,?_⟩
  dsimp only
  rw [←num]
  have d : (denominator15:ℚ)=∏p∈core15,(p:ℚ) := by simp [denominator15]
  have allC : (∏p∈core15,cost p)*(denominator15:ℚ)=numerator15 := by
    rw [d,←Finset.prod_mul_distrib]
    simp only [numerator15,Nat.cast_prod,Nat.cast_add,Nat.cast_one]
    apply Finset.prod_congr rfl
    intro p pm
    simp [cost,show (p:ℚ)≠0 by exact_mod_cast (hp p (sub pm)).1.ne_zero]
  have c : (∏p∈U,cost p)*(denominator15:ℚ)=N := by
    rw [d,show (∏p∈U,cost p)=∏p∈core15,if V p A=1 then cost p else 1 from Finset.prod_filter _ _,←Finset.prod_mul_distrib]
    simp only [N,Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p pm
    by_cases mask : V p A=1
    · simp [mask,selected,cost,show (p:ℚ)≠0 by exact_mod_cast (hp p (sub pm)).1.ne_zero]
    · simp [mask,selected]
  refine ⟨c,?_⟩
  rw [←c,←mul_assoc,Finset.prod_sdiff (show U⊆core15 from Finset.filter_subset _ _),allC]



set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private def ds : ℕ := 394899007811829863466544584472867335
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private def ns : ℕ := 789791529413331656267356106322345984
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private def prices : List ℕ := [631838412498927781546471335156587736,631954126755535850855099588255023104,631957112181907102940712641062121568,632072848177056710492682736778084352,632491813132328947814875131780327744,632607647052077252975942504065007616,632610635565756024453577907495484672,632726491246526262416666896795435008,634460148650375614664921423684208432,634576343049127285920888383227035648,634579340863159829508931365713831616,634695557090654456179374366391271424,635116260489724503614936854318835328,635232575048143963569203676281044992,635235575962294431194049185119947264,635351912372030520766943522923216896,636813518109155559353923865354671104,636930143501642432357895648005062656,636933152435307946270954472881508352,637049799737505975929632994547990528,637472063629433900159874148565999616,637588809627290459692288508034023424,637591821672573001024078520940331008,637708589602798122750656399919808512,639455897852347076197716080563611648,639573007167624351164359945299689472,639576028586491796670419014262759424,639693159902391892842204085811675136,640117175926651468210330057896148992,640234406347735648321717091054911488,640237430891131395219199178703568896,640354683335589816206053314442297344,646649816317274444061371353734672384,646768243119603473017612371624984576,646771298529620353218625039880404992,646889747580080573050116150015295488,647318533810880725802903278609268736,647437083081464490052790874594607104,647440141651160808599409553882349568,647558713192883138275607480056676352,649333010575852346318887417443115008,649451928775701412739677153249984512,649454996863768155514138006850863104,649573937404064309867751486737350656,650004502830842886490882130387730432,650123544007113720301972579468443648,650126615267970604485714157840367616,650245678807791367065132822297575424,651741547154418337321697112425496576,651860906451253894064995146204708864,651863985919617363873889803973951488,651983367639766246853660371668959232,652415530140100259076941887102255104,652535012869507517533521511402438656,652538095522429791344286794464100352,652657600698338911017935098009878528,654445868926843309675729050651328512,654565723490470715202194296188960768,654568815736711211856769014778822656,654688692816694737504505435451817984,655122648522424326541991438501019648,655242627030791781091751891117801472,655245722474805018694263088217063424,655365723522813346333362214599131136,725745972404825629056182442176495616,725878884798282345794303957793767424,725882313936368898947044020692779008,726015251299277702237248595020480512,726496485302865779654999590513803264,726629535144506009026769628898000896,726632967828753975367878606029586432,726766042665667854979996525315227648,728757366481194200131104361023700992,728890830378358206150296920274239488,728894273745233500187488186753744896,729027762715457277765203983381561344,729510993540637006956472617860333568,729644595456308938524806017399652352,729648042384060008460691380328464384,729781669398720418693606469403672576,731460507620611657631427973217255424,731594466568347561115518949587419136,731597922707521409962375075973824512,731731906821319258947778111516704768,732216930069030077132598012486352896,732351027547218654767137893692473344,732354487260476447614869776155803648,732488609930751853838106734175977472,734495613461361083596703607960895488,734630128255353152655417368465375232,734633598735353449007862109484089344,734768138799830957117685904510550016,735255174592138085751405473119076352,735389828491397985284843860056342528,735393302560312449472192887260184576,735527981756190658210878961288740864,742758734614569860593207253196079104,742894762708327488917594019679174656,742898272231442783730647269587812352,743034325879980377793964035463446528,743526840855122673272207467522031616,743663009619091012691035171716071424,743666522771495982059220844840747008,743802717116671153779273201994432512,745840721065252723085295250097307648,745977313590934656921401463744233472,745980837676386529721230868216807424,746117455862884860689374674614747136,746612014468629406356324510955732992,746748748248215871664856894420287488,746752275978016712275234209342160896,746889035444956096326075165488185344,748607228587912930361657704008646656,748744327769022980956315232432553984,748747864926178553681282287458582528,748884989863287309902577925506465792,749381382909100017156240597187559424,749518623868060233263405527398875136,749522164683082564595120221571776512,749659431424676438454700550041632768,751713482648443689408801511909097472,751851150705823906188499113065054208,751854702539980124443445284501979136,751992396460230410773542979139272704,752490849228224913492988483482943488,752628659651745130496863641620447232,752632215158945977726220305478713344,752770051472081734879823788838486016]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private def reject (j : ℕ) : Bool :=
  let r := 11^j
  let t := 2^r.log2
  let left := ds*r
  let right := ns*r
  prices.all (fun n => decide (left≤n*t ∨ 2*t*n≤right))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem cover_price : ∀g0 g1 g2 g3 g4 g5 g6 : Bool, price g0 g1 g2 g3 g4 g5 g6∈prices := by
  set_option maxRecDepth 10000 in decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_0 : ∀x : Fin 12, x.val+0≠254 → reject (x.val+0)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_12 : ∀x : Fin 12, x.val+12≠254 → reject (x.val+12)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_24 : ∀x : Fin 12, x.val+24≠254 → reject (x.val+24)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_36 : ∀x : Fin 12, x.val+36≠254 → reject (x.val+36)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_48 : ∀x : Fin 12, x.val+48≠254 → reject (x.val+48)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_60 : ∀x : Fin 12, x.val+60≠254 → reject (x.val+60)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_72 : ∀x : Fin 12, x.val+72≠254 → reject (x.val+72)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_84 : ∀x : Fin 12, x.val+84≠254 → reject (x.val+84)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_96 : ∀x : Fin 12, x.val+96≠254 → reject (x.val+96)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_108 : ∀x : Fin 12, x.val+108≠254 → reject (x.val+108)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_120 : ∀x : Fin 12, x.val+120≠254 → reject (x.val+120)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_132 : ∀x : Fin 12, x.val+132≠254 → reject (x.val+132)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_144 : ∀x : Fin 12, x.val+144≠254 → reject (x.val+144)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_156 : ∀x : Fin 12, x.val+156≠254 → reject (x.val+156)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_168 : ∀x : Fin 12, x.val+168≠254 → reject (x.val+168)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_180 : ∀x : Fin 12, x.val+180≠254 → reject (x.val+180)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_192 : ∀x : Fin 12, x.val+192≠254 → reject (x.val+192)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_204 : ∀x : Fin 12, x.val+204≠254 → reject (x.val+204)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_216 : ∀x : Fin 12, x.val+216≠254 → reject (x.val+216)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_228 : ∀x : Fin 12, x.val+228≠254 → reject (x.val+228)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_240 : ∀x : Fin 12, x.val+240≠254 → reject (x.val+240)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_252 : ∀x : Fin 12, x.val+252≠254 → reject (x.val+252)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_264 : ∀x : Fin 12, x.val+264≠254 → reject (x.val+264)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_276 : ∀x : Fin 12, x.val+276≠254 → reject (x.val+276)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_288 : ∀x : Fin 12, x.val+288≠254 → reject (x.val+288)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_300 : ∀x : Fin 12, x.val+300≠254 → reject (x.val+300)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_312 : ∀x : Fin 12, x.val+312≠254 → reject (x.val+312)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_324 : ∀x : Fin 12, x.val+324≠254 → reject (x.val+324)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_336 : ∀x : Fin 12, x.val+336≠254 → reject (x.val+336)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_348 : ∀x : Fin 12, x.val+348≠254 → reject (x.val+348)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_360 : ∀x : Fin 12, x.val+360≠254 → reject (x.val+360)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_372 : ∀x : Fin 12, x.val+372≠254 → reject (x.val+372)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_384 : ∀x : Fin 12, x.val+384≠254 → reject (x.val+384)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_396 : ∀x : Fin 12, x.val+396≠254 → reject (x.val+396)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_408 : ∀x : Fin 12, x.val+408≠254 → reject (x.val+408)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_420 : ∀x : Fin 12, x.val+420≠254 → reject (x.val+420)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_432 : ∀x : Fin 12, x.val+432≠254 → reject (x.val+432)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_444 : ∀x : Fin 12, x.val+444≠254 → reject (x.val+444)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_456 : ∀x : Fin 12, x.val+456≠254 → reject (x.val+456)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_468 : ∀x : Fin 12, x.val+468≠254 → reject (x.val+468)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_480 : ∀x : Fin 12, x.val+480≠254 → reject (x.val+480)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_492 : ∀x : Fin 12, x.val+492≠254 → reject (x.val+492)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_504 : ∀x : Fin 12, x.val+504≠254 → reject (x.val+504)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_516 : ∀x : Fin 12, x.val+516≠254 → reject (x.val+516)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_528 : ∀x : Fin 12, x.val+528≠254 → reject (x.val+528)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_540 : ∀x : Fin 12, x.val+540≠254 → reject (x.val+540)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_552 : ∀x : Fin 12, x.val+552≠254 → reject (x.val+552)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_564 : ∀x : Fin 12, x.val+564≠254 → reject (x.val+564)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_576 : ∀x : Fin 12, x.val+576≠254 → reject (x.val+576)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_588 : ∀x : Fin 12, x.val+588≠254 → reject (x.val+588)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_600 : ∀x : Fin 12, x.val+600≠254 → reject (x.val+600)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_612 : ∀x : Fin 12, x.val+612≠254 → reject (x.val+612)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_624 : ∀x : Fin 12, x.val+624≠254 → reject (x.val+624)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_636 : ∀x : Fin 12, x.val+636≠254 → reject (x.val+636)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_648 : ∀x : Fin 12, x.val+648≠254 → reject (x.val+648)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_660 : ∀x : Fin 12, x.val+660≠254 → reject (x.val+660)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_672 : ∀x : Fin 12, x.val+672≠254 → reject (x.val+672)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_684 : ∀x : Fin 12, x.val+684≠254 → reject (x.val+684)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_696 : ∀x : Fin 12, x.val+696≠254 → reject (x.val+696)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_708 : ∀x : Fin 12, x.val+708≠254 → reject (x.val+708)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_720 : ∀x : Fin 12, x.val+720≠254 → reject (x.val+720)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_732 : ∀x : Fin 12, x.val+732≠254 → reject (x.val+732)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_744 : ∀x : Fin 12, x.val+744≠254 → reject (x.val+744)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_756 : ∀x : Fin 12, x.val+756≠254 → reject (x.val+756)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_768 : ∀x : Fin 12, x.val+768≠254 → reject (x.val+768)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_780 : ∀x : Fin 12, x.val+780≠254 → reject (x.val+780)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_792 : ∀x : Fin 12, x.val+792≠254 → reject (x.val+792)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_804 : ∀x : Fin 12, x.val+804≠254 → reject (x.val+804)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_816 : ∀x : Fin 12, x.val+816≠254 → reject (x.val+816)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_828 : ∀x : Fin 12, x.val+828≠254 → reject (x.val+828)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_840 : ∀x : Fin 12, x.val+840≠254 → reject (x.val+840)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_852 : ∀x : Fin 12, x.val+852≠254 → reject (x.val+852)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_864 : ∀x : Fin 12, x.val+864≠254 → reject (x.val+864)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_876 : ∀x : Fin 12, x.val+876≠254 → reject (x.val+876)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_888 : ∀x : Fin 12, x.val+888≠254 → reject (x.val+888)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_900 : ∀x : Fin 12, x.val+900≠254 → reject (x.val+900)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_912 : ∀x : Fin 12, x.val+912≠254 → reject (x.val+912)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_924 : ∀x : Fin 12, x.val+924≠254 → reject (x.val+924)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_936 : ∀x : Fin 12, x.val+936≠254 → reject (x.val+936)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_948 : ∀x : Fin 12, x.val+948≠254 → reject (x.val+948)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_960 : ∀x : Fin 12, x.val+960≠254 → reject (x.val+960)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_972 : ∀x : Fin 12, x.val+972≠254 → reject (x.val+972)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_984 : ∀x : Fin 12, x.val+984≠254 → reject (x.val+984)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_996 : ∀x : Fin 12, x.val+996≠254 → reject (x.val+996)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_1008 : ∀x : Fin 12, x.val+1008≠254 → reject (x.val+1008)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_1020 : ∀x : Fin 12, x.val+1020≠254 → reject (x.val+1020)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_1032 : ∀x : Fin 12, x.val+1032≠254 → reject (x.val+1032)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_1044 : ∀x : Fin 12, x.val+1044≠254 → reject (x.val+1044)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_1056 : ∀x : Fin 12, x.val+1056≠254 → reject (x.val+1056)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_1068 : ∀x : Fin 12, x.val+1068≠254 → reject (x.val+1068)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_1080 : ∀x : Fin 12, x.val+1080≠254 → reject (x.val+1080)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_1092 : ∀x : Fin 12, x.val+1092≠254 → reject (x.val+1092)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_1104 : ∀x : Fin 12, x.val+1104≠254 → reject (x.val+1104)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_1116 : ∀x : Fin 12, x.val+1116≠254 → reject (x.val+1116)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_1128 : ∀x : Fin 12, x.val+1128≠254 → reject (x.val+1128)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_1140 : ∀x : Fin 12, x.val+1140≠254 → reject (x.val+1140)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_1152 : ∀x : Fin 12, x.val+1152≠254 → reject (x.val+1152)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_1164 : ∀x : Fin 12, x.val+1164≠254 → reject (x.val+1164)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_1176 : ∀x : Fin 12, x.val+1176≠254 → reject (x.val+1176)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_1188 : ∀x : Fin 12, x.val+1188≠254 → reject (x.val+1188)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_1200 : ∀x : Fin 12, x.val+1200≠254 → reject (x.val+1200)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_1212 : ∀x : Fin 12, x.val+1212≠254 → reject (x.val+1212)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_1224 : ∀x : Fin 12, x.val+1224≠254 → reject (x.val+1224)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_1236 : ∀x : Fin 12, x.val+1236≠254 → reject (x.val+1236)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_1248 : ∀x : Fin 12, x.val+1248≠254 → reject (x.val+1248)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_1260 : ∀x : Fin 12, x.val+1260≠254 → reject (x.val+1260)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_1272 : ∀x : Fin 12, x.val+1272≠254 → reject (x.val+1272)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_1284 : ∀x : Fin 12, x.val+1284≠254 → reject (x.val+1284)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_1296 : ∀x : Fin 12, x.val+1296≠254 → reject (x.val+1296)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_1308 : ∀x : Fin 12, x.val+1308≠254 → reject (x.val+1308)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_1320 : ∀x : Fin 12, x.val+1320≠254 → reject (x.val+1320)=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem chunk_1332 : ∀x : Fin 6, x.val+1332≠254 → reject (x.val+1332)=true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem rejected_small (j : ℕ) (small : j<1338) (other : j≠254) : reject j=true := by
  by_cases h672 : j<672
  · by_cases h336 : j<336
    · by_cases h168 : j<168
      · by_cases h84 : j<84
        · by_cases h36 : j<36
          · by_cases h12 : j<12
            · have eq : j-0+0=j := by omega
              simpa only [eq] using chunk_0 ⟨j-0,by omega⟩ (by simpa only [eq] using other)
            · by_cases h24 : j<24
              · have eq : j-12+12=j := by omega
                simpa only [eq] using chunk_12 ⟨j-12,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-24+24=j := by omega
                simpa only [eq] using chunk_24 ⟨j-24,by omega⟩ (by simpa only [eq] using other)
          · by_cases h60 : j<60
            · by_cases h48 : j<48
              · have eq : j-36+36=j := by omega
                simpa only [eq] using chunk_36 ⟨j-36,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-48+48=j := by omega
                simpa only [eq] using chunk_48 ⟨j-48,by omega⟩ (by simpa only [eq] using other)
            · by_cases h72 : j<72
              · have eq : j-60+60=j := by omega
                simpa only [eq] using chunk_60 ⟨j-60,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-72+72=j := by omega
                simpa only [eq] using chunk_72 ⟨j-72,by omega⟩ (by simpa only [eq] using other)
        · by_cases h120 : j<120
          · by_cases h96 : j<96
            · have eq : j-84+84=j := by omega
              simpa only [eq] using chunk_84 ⟨j-84,by omega⟩ (by simpa only [eq] using other)
            · by_cases h108 : j<108
              · have eq : j-96+96=j := by omega
                simpa only [eq] using chunk_96 ⟨j-96,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-108+108=j := by omega
                simpa only [eq] using chunk_108 ⟨j-108,by omega⟩ (by simpa only [eq] using other)
          · by_cases h144 : j<144
            · by_cases h132 : j<132
              · have eq : j-120+120=j := by omega
                simpa only [eq] using chunk_120 ⟨j-120,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-132+132=j := by omega
                simpa only [eq] using chunk_132 ⟨j-132,by omega⟩ (by simpa only [eq] using other)
            · by_cases h156 : j<156
              · have eq : j-144+144=j := by omega
                simpa only [eq] using chunk_144 ⟨j-144,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-156+156=j := by omega
                simpa only [eq] using chunk_156 ⟨j-156,by omega⟩ (by simpa only [eq] using other)
      · by_cases h252 : j<252
        · by_cases h204 : j<204
          · by_cases h180 : j<180
            · have eq : j-168+168=j := by omega
              simpa only [eq] using chunk_168 ⟨j-168,by omega⟩ (by simpa only [eq] using other)
            · by_cases h192 : j<192
              · have eq : j-180+180=j := by omega
                simpa only [eq] using chunk_180 ⟨j-180,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-192+192=j := by omega
                simpa only [eq] using chunk_192 ⟨j-192,by omega⟩ (by simpa only [eq] using other)
          · by_cases h228 : j<228
            · by_cases h216 : j<216
              · have eq : j-204+204=j := by omega
                simpa only [eq] using chunk_204 ⟨j-204,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-216+216=j := by omega
                simpa only [eq] using chunk_216 ⟨j-216,by omega⟩ (by simpa only [eq] using other)
            · by_cases h240 : j<240
              · have eq : j-228+228=j := by omega
                simpa only [eq] using chunk_228 ⟨j-228,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-240+240=j := by omega
                simpa only [eq] using chunk_240 ⟨j-240,by omega⟩ (by simpa only [eq] using other)
        · by_cases h288 : j<288
          · by_cases h264 : j<264
            · have eq : j-252+252=j := by omega
              simpa only [eq] using chunk_252 ⟨j-252,by omega⟩ (by simpa only [eq] using other)
            · by_cases h276 : j<276
              · have eq : j-264+264=j := by omega
                simpa only [eq] using chunk_264 ⟨j-264,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-276+276=j := by omega
                simpa only [eq] using chunk_276 ⟨j-276,by omega⟩ (by simpa only [eq] using other)
          · by_cases h312 : j<312
            · by_cases h300 : j<300
              · have eq : j-288+288=j := by omega
                simpa only [eq] using chunk_288 ⟨j-288,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-300+300=j := by omega
                simpa only [eq] using chunk_300 ⟨j-300,by omega⟩ (by simpa only [eq] using other)
            · by_cases h324 : j<324
              · have eq : j-312+312=j := by omega
                simpa only [eq] using chunk_312 ⟨j-312,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-324+324=j := by omega
                simpa only [eq] using chunk_324 ⟨j-324,by omega⟩ (by simpa only [eq] using other)
    · by_cases h504 : j<504
      · by_cases h420 : j<420
        · by_cases h372 : j<372
          · by_cases h348 : j<348
            · have eq : j-336+336=j := by omega
              simpa only [eq] using chunk_336 ⟨j-336,by omega⟩ (by simpa only [eq] using other)
            · by_cases h360 : j<360
              · have eq : j-348+348=j := by omega
                simpa only [eq] using chunk_348 ⟨j-348,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-360+360=j := by omega
                simpa only [eq] using chunk_360 ⟨j-360,by omega⟩ (by simpa only [eq] using other)
          · by_cases h396 : j<396
            · by_cases h384 : j<384
              · have eq : j-372+372=j := by omega
                simpa only [eq] using chunk_372 ⟨j-372,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-384+384=j := by omega
                simpa only [eq] using chunk_384 ⟨j-384,by omega⟩ (by simpa only [eq] using other)
            · by_cases h408 : j<408
              · have eq : j-396+396=j := by omega
                simpa only [eq] using chunk_396 ⟨j-396,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-408+408=j := by omega
                simpa only [eq] using chunk_408 ⟨j-408,by omega⟩ (by simpa only [eq] using other)
        · by_cases h456 : j<456
          · by_cases h432 : j<432
            · have eq : j-420+420=j := by omega
              simpa only [eq] using chunk_420 ⟨j-420,by omega⟩ (by simpa only [eq] using other)
            · by_cases h444 : j<444
              · have eq : j-432+432=j := by omega
                simpa only [eq] using chunk_432 ⟨j-432,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-444+444=j := by omega
                simpa only [eq] using chunk_444 ⟨j-444,by omega⟩ (by simpa only [eq] using other)
          · by_cases h480 : j<480
            · by_cases h468 : j<468
              · have eq : j-456+456=j := by omega
                simpa only [eq] using chunk_456 ⟨j-456,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-468+468=j := by omega
                simpa only [eq] using chunk_468 ⟨j-468,by omega⟩ (by simpa only [eq] using other)
            · by_cases h492 : j<492
              · have eq : j-480+480=j := by omega
                simpa only [eq] using chunk_480 ⟨j-480,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-492+492=j := by omega
                simpa only [eq] using chunk_492 ⟨j-492,by omega⟩ (by simpa only [eq] using other)
      · by_cases h588 : j<588
        · by_cases h540 : j<540
          · by_cases h516 : j<516
            · have eq : j-504+504=j := by omega
              simpa only [eq] using chunk_504 ⟨j-504,by omega⟩ (by simpa only [eq] using other)
            · by_cases h528 : j<528
              · have eq : j-516+516=j := by omega
                simpa only [eq] using chunk_516 ⟨j-516,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-528+528=j := by omega
                simpa only [eq] using chunk_528 ⟨j-528,by omega⟩ (by simpa only [eq] using other)
          · by_cases h564 : j<564
            · by_cases h552 : j<552
              · have eq : j-540+540=j := by omega
                simpa only [eq] using chunk_540 ⟨j-540,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-552+552=j := by omega
                simpa only [eq] using chunk_552 ⟨j-552,by omega⟩ (by simpa only [eq] using other)
            · by_cases h576 : j<576
              · have eq : j-564+564=j := by omega
                simpa only [eq] using chunk_564 ⟨j-564,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-576+576=j := by omega
                simpa only [eq] using chunk_576 ⟨j-576,by omega⟩ (by simpa only [eq] using other)
        · by_cases h624 : j<624
          · by_cases h600 : j<600
            · have eq : j-588+588=j := by omega
              simpa only [eq] using chunk_588 ⟨j-588,by omega⟩ (by simpa only [eq] using other)
            · by_cases h612 : j<612
              · have eq : j-600+600=j := by omega
                simpa only [eq] using chunk_600 ⟨j-600,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-612+612=j := by omega
                simpa only [eq] using chunk_612 ⟨j-612,by omega⟩ (by simpa only [eq] using other)
          · by_cases h648 : j<648
            · by_cases h636 : j<636
              · have eq : j-624+624=j := by omega
                simpa only [eq] using chunk_624 ⟨j-624,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-636+636=j := by omega
                simpa only [eq] using chunk_636 ⟨j-636,by omega⟩ (by simpa only [eq] using other)
            · by_cases h660 : j<660
              · have eq : j-648+648=j := by omega
                simpa only [eq] using chunk_648 ⟨j-648,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-660+660=j := by omega
                simpa only [eq] using chunk_660 ⟨j-660,by omega⟩ (by simpa only [eq] using other)
  · by_cases h1008 : j<1008
    · by_cases h840 : j<840
      · by_cases h756 : j<756
        · by_cases h708 : j<708
          · by_cases h684 : j<684
            · have eq : j-672+672=j := by omega
              simpa only [eq] using chunk_672 ⟨j-672,by omega⟩ (by simpa only [eq] using other)
            · by_cases h696 : j<696
              · have eq : j-684+684=j := by omega
                simpa only [eq] using chunk_684 ⟨j-684,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-696+696=j := by omega
                simpa only [eq] using chunk_696 ⟨j-696,by omega⟩ (by simpa only [eq] using other)
          · by_cases h732 : j<732
            · by_cases h720 : j<720
              · have eq : j-708+708=j := by omega
                simpa only [eq] using chunk_708 ⟨j-708,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-720+720=j := by omega
                simpa only [eq] using chunk_720 ⟨j-720,by omega⟩ (by simpa only [eq] using other)
            · by_cases h744 : j<744
              · have eq : j-732+732=j := by omega
                simpa only [eq] using chunk_732 ⟨j-732,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-744+744=j := by omega
                simpa only [eq] using chunk_744 ⟨j-744,by omega⟩ (by simpa only [eq] using other)
        · by_cases h792 : j<792
          · by_cases h768 : j<768
            · have eq : j-756+756=j := by omega
              simpa only [eq] using chunk_756 ⟨j-756,by omega⟩ (by simpa only [eq] using other)
            · by_cases h780 : j<780
              · have eq : j-768+768=j := by omega
                simpa only [eq] using chunk_768 ⟨j-768,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-780+780=j := by omega
                simpa only [eq] using chunk_780 ⟨j-780,by omega⟩ (by simpa only [eq] using other)
          · by_cases h816 : j<816
            · by_cases h804 : j<804
              · have eq : j-792+792=j := by omega
                simpa only [eq] using chunk_792 ⟨j-792,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-804+804=j := by omega
                simpa only [eq] using chunk_804 ⟨j-804,by omega⟩ (by simpa only [eq] using other)
            · by_cases h828 : j<828
              · have eq : j-816+816=j := by omega
                simpa only [eq] using chunk_816 ⟨j-816,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-828+828=j := by omega
                simpa only [eq] using chunk_828 ⟨j-828,by omega⟩ (by simpa only [eq] using other)
      · by_cases h924 : j<924
        · by_cases h876 : j<876
          · by_cases h852 : j<852
            · have eq : j-840+840=j := by omega
              simpa only [eq] using chunk_840 ⟨j-840,by omega⟩ (by simpa only [eq] using other)
            · by_cases h864 : j<864
              · have eq : j-852+852=j := by omega
                simpa only [eq] using chunk_852 ⟨j-852,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-864+864=j := by omega
                simpa only [eq] using chunk_864 ⟨j-864,by omega⟩ (by simpa only [eq] using other)
          · by_cases h900 : j<900
            · by_cases h888 : j<888
              · have eq : j-876+876=j := by omega
                simpa only [eq] using chunk_876 ⟨j-876,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-888+888=j := by omega
                simpa only [eq] using chunk_888 ⟨j-888,by omega⟩ (by simpa only [eq] using other)
            · by_cases h912 : j<912
              · have eq : j-900+900=j := by omega
                simpa only [eq] using chunk_900 ⟨j-900,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-912+912=j := by omega
                simpa only [eq] using chunk_912 ⟨j-912,by omega⟩ (by simpa only [eq] using other)
        · by_cases h960 : j<960
          · by_cases h936 : j<936
            · have eq : j-924+924=j := by omega
              simpa only [eq] using chunk_924 ⟨j-924,by omega⟩ (by simpa only [eq] using other)
            · by_cases h948 : j<948
              · have eq : j-936+936=j := by omega
                simpa only [eq] using chunk_936 ⟨j-936,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-948+948=j := by omega
                simpa only [eq] using chunk_948 ⟨j-948,by omega⟩ (by simpa only [eq] using other)
          · by_cases h984 : j<984
            · by_cases h972 : j<972
              · have eq : j-960+960=j := by omega
                simpa only [eq] using chunk_960 ⟨j-960,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-972+972=j := by omega
                simpa only [eq] using chunk_972 ⟨j-972,by omega⟩ (by simpa only [eq] using other)
            · by_cases h996 : j<996
              · have eq : j-984+984=j := by omega
                simpa only [eq] using chunk_984 ⟨j-984,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-996+996=j := by omega
                simpa only [eq] using chunk_996 ⟨j-996,by omega⟩ (by simpa only [eq] using other)
    · by_cases h1176 : j<1176
      · by_cases h1092 : j<1092
        · by_cases h1044 : j<1044
          · by_cases h1020 : j<1020
            · have eq : j-1008+1008=j := by omega
              simpa only [eq] using chunk_1008 ⟨j-1008,by omega⟩ (by simpa only [eq] using other)
            · by_cases h1032 : j<1032
              · have eq : j-1020+1020=j := by omega
                simpa only [eq] using chunk_1020 ⟨j-1020,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-1032+1032=j := by omega
                simpa only [eq] using chunk_1032 ⟨j-1032,by omega⟩ (by simpa only [eq] using other)
          · by_cases h1068 : j<1068
            · by_cases h1056 : j<1056
              · have eq : j-1044+1044=j := by omega
                simpa only [eq] using chunk_1044 ⟨j-1044,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-1056+1056=j := by omega
                simpa only [eq] using chunk_1056 ⟨j-1056,by omega⟩ (by simpa only [eq] using other)
            · by_cases h1080 : j<1080
              · have eq : j-1068+1068=j := by omega
                simpa only [eq] using chunk_1068 ⟨j-1068,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-1080+1080=j := by omega
                simpa only [eq] using chunk_1080 ⟨j-1080,by omega⟩ (by simpa only [eq] using other)
        · by_cases h1128 : j<1128
          · by_cases h1104 : j<1104
            · have eq : j-1092+1092=j := by omega
              simpa only [eq] using chunk_1092 ⟨j-1092,by omega⟩ (by simpa only [eq] using other)
            · by_cases h1116 : j<1116
              · have eq : j-1104+1104=j := by omega
                simpa only [eq] using chunk_1104 ⟨j-1104,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-1116+1116=j := by omega
                simpa only [eq] using chunk_1116 ⟨j-1116,by omega⟩ (by simpa only [eq] using other)
          · by_cases h1152 : j<1152
            · by_cases h1140 : j<1140
              · have eq : j-1128+1128=j := by omega
                simpa only [eq] using chunk_1128 ⟨j-1128,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-1140+1140=j := by omega
                simpa only [eq] using chunk_1140 ⟨j-1140,by omega⟩ (by simpa only [eq] using other)
            · by_cases h1164 : j<1164
              · have eq : j-1152+1152=j := by omega
                simpa only [eq] using chunk_1152 ⟨j-1152,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-1164+1164=j := by omega
                simpa only [eq] using chunk_1164 ⟨j-1164,by omega⟩ (by simpa only [eq] using other)
      · by_cases h1260 : j<1260
        · by_cases h1212 : j<1212
          · by_cases h1188 : j<1188
            · have eq : j-1176+1176=j := by omega
              simpa only [eq] using chunk_1176 ⟨j-1176,by omega⟩ (by simpa only [eq] using other)
            · by_cases h1200 : j<1200
              · have eq : j-1188+1188=j := by omega
                simpa only [eq] using chunk_1188 ⟨j-1188,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-1200+1200=j := by omega
                simpa only [eq] using chunk_1200 ⟨j-1200,by omega⟩ (by simpa only [eq] using other)
          · by_cases h1236 : j<1236
            · by_cases h1224 : j<1224
              · have eq : j-1212+1212=j := by omega
                simpa only [eq] using chunk_1212 ⟨j-1212,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-1224+1224=j := by omega
                simpa only [eq] using chunk_1224 ⟨j-1224,by omega⟩ (by simpa only [eq] using other)
            · by_cases h1248 : j<1248
              · have eq : j-1236+1236=j := by omega
                simpa only [eq] using chunk_1236 ⟨j-1236,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-1248+1248=j := by omega
                simpa only [eq] using chunk_1248 ⟨j-1248,by omega⟩ (by simpa only [eq] using other)
        · by_cases h1296 : j<1296
          · by_cases h1272 : j<1272
            · have eq : j-1260+1260=j := by omega
              simpa only [eq] using chunk_1260 ⟨j-1260,by omega⟩ (by simpa only [eq] using other)
            · by_cases h1284 : j<1284
              · have eq : j-1272+1272=j := by omega
                simpa only [eq] using chunk_1272 ⟨j-1272,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-1284+1284=j := by omega
                simpa only [eq] using chunk_1284 ⟨j-1284,by omega⟩ (by simpa only [eq] using other)
          · by_cases h1320 : j<1320
            · by_cases h1308 : j<1308
              · have eq : j-1296+1296=j := by omega
                simpa only [eq] using chunk_1296 ⟨j-1296,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-1308+1308=j := by omega
                simpa only [eq] using chunk_1308 ⟨j-1308,by omega⟩ (by simpa only [eq] using other)
            · by_cases h1332 : j<1332
              · have eq : j-1320+1320=j := by omega
                simpa only [eq] using chunk_1320 ⟨j-1320,by omega⟩ (by simpa only [eq] using other)
              · have eq : j-1332+1332=j := by omega
                simpa only [eq] using chunk_1332 ⟨j-1332,by omega⟩ (by simpa only [eq] using other)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
private theorem classified_exponent {a b : ℕ} {P : Finset ℕ} (hp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠11)
    (bal : (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p))
    (sub : core15⊆P) (five : 5∣2^a+1) (sixtyone : 61∣1+11^b) :
    ∃i≤a+1,∃j≤b, W (2^a+1)=2^i*11^j ∧ W (1+11^b)=2^(a+1-i)*11^(b-j) ∧
      i+(11^j).log2=a ∧ (j=254 ∨ 1338≤j) := by
  obtain ⟨i,hi,j,hj,x,y,shift,test⟩ := normalized_window hp bal
  refine ⟨i,hi,j,hj,x,y,shift,?_⟩
  by_contra! bad
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,d,c⟩ := realized_price hp bal sub five sixtyone
  let N := price g0 g1 g2 g3 g4 g5 g6
  let U := core15.filter (fun p => V p (2^a+1)=1)
  have ed : denominator15=ds := by decide +kernel
  have en : numerator15=ns := by decide +kernel
  have d' : (∏p∈U,cost p)*(ds:ℚ)=N := by simpa only [←ed] using d
  have c' : (∏p∈core15\U,cost p)*(N:ℚ)=ns := by simpa only [←en] using c
  have posD : 0<(ds:ℚ) := by norm_num [ds]
  have posN : 0<(N:ℚ) := by
    rw [←d']; apply mul_pos _ posD
    apply Finset.prod_pos; intro p pm
    have mem : p∈core15 := (Finset.mem_filter.mp pm).1
    have pp : 0<(p:ℚ) := by exact_mod_cast (hp p (sub mem)).1.pos
    dsimp [cost]; positivity
  obtain ⟨l,h⟩ := test core15 sub
  have lc : (2:ℚ)^(11^j).log2*N<(ds:ℚ)*11^j := by
    calc (2:ℚ)^(11^j).log2*N = (2^(11^j).log2*(∏p∈U,cost p))*ds := by rw [←d']; ring
         _ < _ := by simpa only [mul_comm (ds:ℚ)] using mul_lt_mul_of_pos_right l posD
  have hc : (ns:ℚ)*11^j<2*2^(11^j).log2*N := by
    calc (ns:ℚ)*11^j = ((∏p∈core15\U,cost p)*(11:ℚ)^j)*N := by rw [←c']; ring
         _ < _ := mul_lt_mul_of_pos_right h posN
  have ln : N*2^(11^j).log2<ds*11^j := by rw [mul_comm N]; exact_mod_cast lc
  have hn : ns*11^j<2*2^(11^j).log2*N := by exact_mod_cast hc
  have rejectAll := rejected_small j bad.2 bad.1
  have contradictionRow := (List.all_eq_true.mp rejectAll) N (cover_price g0 g1 g2 g3 g4 g5 g6)
  have noRow : ds*11^j≤N*2^(11^j).log2 ∨ 2*2^(11^j).log2*N≤ns*11^j := of_decide_eq_true contradictionRow
  exact noRow.elim (not_le_of_gt ln) (not_le_of_gt hn)



end SmallIndices

namespace Phase254
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one five_dvd_two_pow_add_one facts prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)


open Finset
private theorem weight_agrees (s:ℕ) : SeedOwnership1052.W s = W s := by rfl'
private theorem owner_agrees (p s:ℕ) : SeedOwnership1052.V p s = V p s := by rfl'

theorem no_254 {P:Finset ℕ} {a b:ℕ} (pr:∀p∈P,p.Prime ∧ p≠2 ∧ p≠11)
    (bal:(2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p))
    (ha:a%4=2) (sub:core15⊆P) (five:5∣2^a+1) (sixtyone:61∣1+11^b):
    (W (2^a+1)).factorization 11≠254:=by
  intro fixed
  have physical:(SeedOwnership1052.W (2^a+1)).factorization 11=254:=by rwa [weight_agrees]
  obtain ⟨I,index⟩:=SeedOwnership1052.terminal_index pr bal
  dsimp only at index
  rw [physical] at index
  apply AurifSplit254.six_exclude ha index.1 index.2
  have mask:=(owners_254 pr bal sub five sixtyone fixed).1
  intro p pm
  rw [owner_agrees]
  simp only [AurifSplit254.six,mem_insert,mem_singleton] at pm
  rcases pm with rfl|rfl|rfl|rfl|rfl|rfl
  · have pick:=congrArg (fun xs:List Bool=>xs[0]?) mask
    simpa [List.map] using pick
  · have pick:=congrArg (fun xs:List Bool=>xs[1]?) mask
    simpa [List.map] using pick
  · have pick:=congrArg (fun xs:List Bool=>xs[6]?) mask
    simpa [List.map] using pick
  · have pick:=congrArg (fun xs:List Bool=>xs[8]?) mask
    simpa [List.map] using pick
  · have pick:=congrArg (fun xs:List Bool=>xs[13]?) mask
    simpa [List.map] using pick
  · have pick:=congrArg (fun xs:List Bool=>xs[14]?) mask
    simpa [List.map] using pick

set_option maxHeartbeats 12000000 in
theorem original_high_phase {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (b6 : 6≤n.factorization 11) (hb : n.factorization 11%4=2) (ha : padicValNat 2 n%4=2)
    (a20 : 20≤padicValNat 2 n) (d7 : 7∣n) (no13 : ¬13∣n)
    (d127 : 127∣n) (d223 : 223∣n) (d241 : 241∣n) (d967 : 967∣n) (d1783 : 1783∣n) (n1933 : ¬1933∣n)
    : 1338 ≤ (SeedOwnership1052.W (2^(padicValNat 2 n)+1)).factorization 11 := by
  classical
  let a := padicValNat 2 n
  let b := n.factorization 11
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({11}:Finset ℕ))
  obtain ⟨h11,simples⟩ := simple_of_unique_repeated hn.2.ne' hu
  have mem11 := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,h11,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn mem11 (by decide) simples
  rw [Nat.factorization_def n Nat.prime_two] at E
  change (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p) at E
  change ∀p∈P,p.Prime ∧ p≠2 at hP
  have primes (p : ℕ) (pm : p∈P) : p.Prime ∧ p≠2 ∧ p≠11 :=
    ⟨(hP p pm).1,(hP p pm).2,by simpa only [Finset.mem_singleton] using (Finset.mem_filter.mp pm).2⟩
  have put (p : ℕ) (pr : p.Prime) (d : p∣n) (ne2 : p≠2) (ne11 : p≠11) : p∈P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne2,Nat.mem_primeFactors.mpr ⟨pr,d,hn.2.ne'⟩⟩,by simpa using ne11⟩
  have unput {p : ℕ} (pm : p∈P) : p∣n := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp pm).1)
  have c7 := put 7 (by decide) d7 (by decide) (by decide)
  have c127 := put 127 (by decide) d127 (by decide) (by decide)
  have c223 := put 223 (by norm_num) d223 (by decide) (by decide)
  have c241 := put 241 (by norm_num) d241 (by decide) (by decide)
  have c967 := put 967 (by norm_num) d967 (by decide) (by decide)
  have c1783 := put 1783 (by norm_num) d1783 (by decide) (by decide)
  have x13 : 13∉P := fun m => no13 (unput m)
  have x1933 : 1933∉P := fun m => n1933 (unput m)
  have c5323 := OriginalThree.C5323.restricted hP x13 x1933 c223 c1783 a20 b6 ha hb E
  have c5503 := OriginalThree.C5503.restricted hP x13 x1933 c223 c1783 a20 b6 ha hb E
  have c8191 := OriginalThree.C8191.restricted hP x13 x1933 c223 c1783 a20 b6 ha hb E
  have c16381 := OriginalFourth.forced_16381 hP x1933 c223 c1783 c5503 a20 b6 ha hb E
  obtain ⟨up,seedA,unique,_,_,_,seedB,_⟩ := facts hP (prime_dvd_prime_pow (z:=11) (e:=b) (by decide)) E
  have five := five_dvd_two_pow_add_one ha
  have sixtyone : 61∣1+11^b := (show 61∣1+11^2 by decide).trans (one_add_pow_dvd_of_odd_mul (e0:=2) hb)
  have c5 := seedA 5 (by decide) (by decide) (by decide) five
  have c61 := seedB 61 (by decide) (by decide) (by decide) sixtyone
  have c3 := up 3 (by decide) (by decide) (by decide) 5 c5 (by decide)
  have c31 := up 31 (by decide) (by decide) (by decide) 61 c61 (by decide)
  have c43 := up 43 (by decide) (by decide) (by decide) 5503 c5503 (by decide)
  have sub : core15⊆P := by
    intro q qm
    simp only [core15,Finset.mem_insert,Finset.mem_singleton] at qm
    rcases qm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨i,_,t,_,wt,_,_,ranges⟩ := SmallIndices.classified_exponent primes E sub five sixtyone
  rw [weight_agrees]
  change 1338 ≤ (W (2^a+1)).factorization 11
  rcases ranges with fixed|large
  · exact (no_254 primes E ha sub five sixtyone (by rw [wt,(weight_valuations i t).2,fixed])).elim
  · simpa only [wt,(weight_valuations i t).2] using large


end Phase254
end TerminalVisits

namespace PhaseSmallSuppliers
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem no1933 {n r:ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (hu:∀p:ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (rp:r.Prime) (rd:r∣n) (edge:967∣r+1) (distinct:r≠1933):¬1933∣n:=by
  classical
  let a := padicValNat 2 n
  let b := n.factorization 11
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({11}:Finset ℕ))
  obtain ⟨h11,simples⟩ := simple_of_unique_repeated hn.2.ne' hu
  have mem11 := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,h11,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn mem11 (by decide) simples
  rw [Nat.factorization_def n Nat.prime_two] at E
  change (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p) at E
  change ∀p∈P,p.Prime ∧ p≠2 at hP
  have primes (p : ℕ) (pm : p∈P) : p.Prime ∧ p≠2 ∧ p≠11 :=
    ⟨(hP p pm).1,(hP p pm).2,by simpa only [Finset.mem_singleton] using (Finset.mem_filter.mp pm).2⟩
  have put (p : ℕ) (pr : p.Prime) (d : p∣n) (ne2 : p≠2) (ne11 : p≠11) : p∈P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne2,Nat.mem_primeFactors.mpr ⟨pr,d,hn.2.ne'⟩⟩,by simpa using ne11⟩
  intro d
  have size:=Nat.le_of_dvd (Nat.succ_pos r) edge
  have rm:=put r rp rd (by omega) (by omega)
  have m:=put 1933 (by norm_num) d (by decide) (by decide)
  obtain ⟨_,_,unique,_⟩:=facts hP (prime_dvd_prime_pow (z:=11) (e:=b) (by decide)) E
  exact distinct (unique 967 (by norm_num) (by decide) (by decide) r rm 1933 m edge (by decide))
end PhaseSmallSuppliers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hn hu b6 hb ha aMod20 aMod28 d7 no13 a14 d127 d223 d241 d967 p q r sp sq sr force table a20 F two eleven next
  have nr : r≠1933 := by
    rintro rfl
    have ends : ∀v∈([(1,3,0),(1,3,7),(1,4,0),(1,4,7),(1,6,0),(1,6,7),(1,10,3),(3,5,0),(3,5,7),(4,3,0),(4,3,7),(4,4,0),(4,4,7),(4,6,0),(4,6,7),(4,10,3),(5,3,0),(5,4,0),(5,6,0),(5,10,3),(6,3,0),(6,3,7),(6,4,0),(6,4,7),(6,6,0),(6,6,7),(6,10,3)] : List (ℕ × ℕ × ℕ)), v.2.2 ≠ 8 := by decide
    exact ends _ table (show ([680767,1725127,1829563,7457503,15841393,20042041,29719777,41178727]:List ℕ).idxOf 1933=8 by decide)
  have absent := PhaseSmallSuppliers.no1933 hn hu sr.1 sr.2.1 sr.2.2.2 nr
  rw [PhaseLaws.canonical two eleven next (Nat.succ_ne_zero _)]
  exact TerminalVisits.Phase254.original_high_phase hn hu b6 hb ha a20 d7 no13 d127 d223 d241 d967 force.1 absent
