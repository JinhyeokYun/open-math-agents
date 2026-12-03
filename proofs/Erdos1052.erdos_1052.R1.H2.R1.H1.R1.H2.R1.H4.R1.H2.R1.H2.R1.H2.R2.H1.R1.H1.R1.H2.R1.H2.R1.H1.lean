import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1

/-! The forests spend each ordinary prime once. Their terminal exponents give a quadratic lower bound for the dyadic charge. -/

-- Proof of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @JinhyeokYun
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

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
theorem weight_ge {n:ℕ} (nz:n≠0): n≤W n:=by
  have b:=residual_bound ∅ n
  rw [unmarked_is_weight nz] at b
  exact_mod_cast b

theorem prime_weight {p:ℕ} (pr:p.Prime) (p2:p≠2) (p11:p≠11):W p=W (p+1):=ordinary pr p2 p11
theorem two_weight:W 2=2:=weight2
theorem eleven_weight:W 11=11:=weight11


theorem terminal_decompose {u v x y:ℕ} (eq:x*y=2^u*11^v):∃i≤u,∃j≤v,x=2^i*11^j:=extract_powers eq
theorem terminal_valuations (i j:ℕ):(2^i*11^j).factorization 2=i ∧ (2^i*11^j).factorization 11=j:=weight_valuations i j

end SeedOwnership1052

namespace PhysicalMassCollision
open Finset SeedOwnership1052

def ordinary (n:ℕ):Finset ℕ:=(n.primeFactors.erase 2).filter (fun w=>w∉({11}:Finset ℕ))
private theorem balance {n:ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (hu:∀p:ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11):
    let a:=padicValNat 2 n
    let b:=n.factorization 11
    let P:=ordinary n
    0<b ∧ (∀p∈P,p.Prime ∧ p≠2 ∧ p≠11) ∧
      (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p):=by
  intro a b P
  obtain ⟨hit,simples⟩:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn.2.ne' hu
  have m11:=Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,hit,hn.2.ne'⟩
  obtain ⟨hp,bal⟩:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn m11 (by decide) simples
  rw [Nat.factorization_def n Nat.prime_two] at bal
  exact ⟨(show Nat.Prime 11 by decide).factorization_pos_of_dvd hn.2.ne' hit,
    fun p pm=>⟨(hp p pm).1,(hp p pm).2,by simpa only [mem_singleton] using (mem_filter.mp pm).2⟩,bal⟩


end PhysicalMassCollision

namespace UnpaidElevenForest
open Finset SeedOwnership1052

private theorem leaf (q:ℕ) (qp:q.Prime) (q2:q≠2) (q11:q≠11) (free:¬11∣W q):
    ∃w e:ℕ,w.Prime ∧ w+1=2^e ∧ 1≤V w q ∧ 2^e∣W q:=by
  induction q using Nat.strong_induction_on with
  | h q ih=>
    by_cases endpt:∀r:ℕ,r.Prime → r∣q+1 → r=2
    · let e:=(q+1).primeFactorsList.length
      have shape:q+1=2^e:=Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero _) (fun {r}=>endpt r)
      refine ⟨q,e,qp,shape,(SeedOwnership1052.visits_self q qp q2 q11).ge,?_⟩
      rw [prime_weight qp q2 q11,shape,map_pow,two_weight]
    · push Not at endpt
      obtain ⟨r,rp,div,r2⟩:=endpt
      have wt:W r∣W q:=by rw [prime_weight qp q2 q11];exact map_dvd W div
      have unpaid:¬11∣W r:=fun h=>free (h.trans wt)
      have r11:r≠11:=by rintro rfl;apply unpaid;rw [eleven_weight]
      have lt:=SeedOwnership1052.small_factor qp q2 ((Nat.mem_primeFactorsList (Nat.succ_ne_zero q)).mpr ⟨rp,div⟩)
      obtain ⟨w,e,wp,shape,mark,dv⟩:=ih r lt rp r2 r11 unpaid
      refine ⟨w,e,wp,shape,?_,dv.trans wt⟩
      have le:=SeedOwnership1052.visit_dvd w div (Nat.succ_ne_zero q)
      rw [SeedOwnership1052.Vordinary w qp q2 q11];omega

private theorem odd_cost (E:Finset ℕ) (el:∀e∈E,Odd e ∧ 3≤e):
    E.card*(E.card+2)≤∑e∈E,e:=by
  induction E using Finset.induction_on_max with
  | empty=>simp
  | insert e S lt ih=>
    have ne:e∉S:=fun h=>(lt e h).false
    have sub:∀x∈S,Odd x ∧ 3≤x:=fun x xm=>el x (mem_insert_of_mem xm)
    obtain ⟨oe,ge⟩:=el e (mem_insert_self ..)
    let f (x:ℕ):=x/2-1
    have inj:Set.InjOn f S:=by
      intro x xm y ym eq
      dsimp [f] at eq
      have hx:=Nat.odd_iff.mp (sub x xm).1
      have hy:=Nat.odd_iff.mp (sub y ym).1
      have:= (sub x xm).2;have:=(sub y ym).2;omega
    have small:S.image f⊆range (e/2-1):=by
      intro y ym;obtain ⟨x,xm,rfl⟩:=mem_image.mp ym
      have:=lt x xm;have:=(sub x xm).2;have:=Nat.odd_iff.mp (sub x xm).1
      have:=Nat.odd_iff.mp oe;apply mem_range.mpr;dsimp [f];omega
    have size:=card_le_card small
    rw [card_image_of_injOn inj,card_range] at size
    have last:2*S.card+3≤e:=by have:=Nat.odd_iff.mp oe;omega
    rw [card_insert_of_notMem ne,sum_insert ne]
    nlinarith only [ih sub,last]

def roots (b:ℕ):Finset ℕ:=((11^b+1).primeFactors.erase 2).filter (fun q=>¬11∣W q)
def charged (b:ℕ):Finset ℕ:=((11^b+1).primeFactors.erase 2).filter (fun q=>11∣W q)

theorem physical {n:ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (hu:∀p:ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) (ha:padicValNat 2 n%4=2):
    let a:=padicValNat 2 n
    let b:=n.factorization 11
    let j:=(W (2^a+1)).factorization 11
    let R:=roots b
    ∃E:Finset ℕ,E.card=R.card ∧ (∀e∈E,e.Prime ∧ Odd e ∧ (2^e-1).Prime ∧ (2^e-1)∣n ∧
      V (2^e-1) (2^a+1)=0) ∧ (∑e∈E,e)+(∑q∈charged b,(W q).factorization 2)≤(11^j).log2 ∧
      R.card*(R.card+2)+(∑q∈charged b,(W q).factorization 2)≤(11^j).log2:=by
  classical
  intro a b j R
  let A:=2^a+1
  let B:=11^b+1
  let P:=PhysicalMassCollision.ordinary n
  obtain ⟨bp,pr,bal⟩:=PhysicalMassCollision.balance hn hu
  have bn:B≠0:=Nat.succ_ne_zero _
  have part (w:ℕ):V w A+V w B=(if w∈P then 1 else 0):=by
    simpa only [A,B,a,b,Nat.add_comm 1] using SeedOwnership1052.visits_partition w pr bal
  have each {q:ℕ} (qm:q∈R):q∈B.primeFactors ∧ q≠2 ∧ ¬11∣W q:=
    ⟨(mem_erase.mp (mem_filter.mp qm).1).2,(mem_erase.mp (mem_filter.mp qm).1).1,(mem_filter.mp qm).2⟩
  have get (q:ℕ) (qm:q∈R):∃w e:ℕ,w.Prime ∧ w+1=2^e ∧ 1≤V w q ∧ 2^e∣W q:=by
    have no:q≠11:=by rintro rfl;apply (each qm).2.2;rw [eleven_weight]
    exact leaf q (Nat.prime_of_mem_primeFactors (each qm).1) (each qm).2.1 no (each qm).2.2
  choose! w e wp shape vis powdiv using get
  have cap (t:ℕ):(∑q∈R,V t q)≤1:=by
    have dv:(∏q∈R,q)∣B:=(prod_dvd_prod_of_subset _ _ _ (fun q qm=>(each qm).1)).trans (Nat.prod_primeFactors_dvd _)
    have le:=SeedOwnership1052.visit_dvd t dv bn
    rw [SeedOwnership1052.Vprod t R (fun q=>q) (fun q qm=>(Nat.prime_of_mem_primeFactors (each qm).1).pos)] at le
    have c:=part t;split_ifs at c <;> omega
  have node {q:ℕ} (qm:q∈R):w q∈P ∧ V (w q) A=0:=by
    have inc:=SeedOwnership1052.visit_dvd (w q) (Nat.dvd_of_mem_primeFactors (each qm).1) bn
    have h:=vis q qm;have c:=part (w q)
    split_ifs at c with yes
    · exact ⟨yes,by omega⟩
    · omega
  have inject:Set.InjOn e R:=by
    intro p pm q qm eq
    by_contra different
    have same:w p=w q:=by have:=shape p pm;have:=shape q qm;rw [eq] at *;omega
    have dv:({p,q}:Finset ℕ)⊆R:=insert_subset pm (singleton_subset_iff.mpr qm)
    have le:=sum_le_sum_of_subset_of_nonneg (f:=fun r=>V (w p) r) dv (fun _ _ _=>Nat.zero_le _)
    rw [sum_insert (show p∉({q}:Finset ℕ) by simpa using different),sum_singleton] at le
    have v:=vis p pm;have z:=vis q qm;rw [←same] at z;have:=cap (w p);omega
  have binary3:1≤V 3 A:=by
    have f:5∣A:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.five_dvd_two_pow_add_one ha
    have m:=SeedOwnership1052.visit_dvd 3 f (by positivity : A≠0)
    have c:=SeedOwnership1052.visit_dvd 3 (by decide : 3∣5+1) (by decide : 5+1≠0)
    rw [SeedOwnership1052.visits_self 3 (by decide) (by decide) (by decide)] at c
    rw [SeedOwnership1052.Vordinary 3 (by decide : Nat.Prime 5) (by decide) (by decide)] at m;omega
  let E:=R.image e
  have ec:E.card=R.card:=card_image_of_injOn inject
  have data (h:ℕ) (hm:h∈E):h.Prime ∧ Odd h ∧ (2^h-1).Prime ∧ (2^h-1)∣n ∧ V (2^h-1) A=0:=by
    obtain ⟨q,qm,rfl⟩:=mem_image.mp hm
    have form:=shape q qm
    have same:2^(e q)-1=w q:=by omega
    have root:=wp q qm
    have ep:(e q).Prime:=(Nat.prime_of_pow_sub_one_prime (by intro one;rw [one,pow_one] at form;have:=root.two_le;omega) (same ▸ root)).2
    have odd:Odd (e q):=ep.odd_of_ne_two (by
      intro two
      rw [two] at form
      have three:w q=3:=by omega
      have h:=(node qm).2
      rw [three] at h
      omega)
    have dv:=Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp (node qm).1).1)
    exact ⟨ep,odd,same ▸ root,same ▸ dv,same ▸ (node qm).2⟩
  have two:2∈B.primeFactors:=Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    (show 2∣11^b+1 by have o:=Nat.odd_iff.mp ((by decide : Odd (11:ℕ)).pow (n:=b));omega),bn⟩
  let H:=charged b
  have hsub {q:ℕ} (qm:q∈H):q∈B.primeFactors ∧ q≠2 ∧ 11∣W q:=
    ⟨(mem_erase.mp (mem_filter.mp qm).1).2,(mem_erase.mp (mem_filter.mp qm).1).1,(mem_filter.mp qm).2⟩
  have apart:Disjoint R H:=disjoint_left.mpr (fun q qm qh=>(each qm).2.2 (hsub qh).2.2)
  have sub:insert 2 (R∪H)⊆B.primeFactors:=insert_subset two (union_subset (fun _ qm=>(each qm).1) (fun _ qm=>(hsub qm).1))
  have dv:(∏q∈insert 2 (R∪H),q)∣B:=(prod_dvd_prod_of_subset _ _ _ sub).trans (Nat.prod_primeFactors_dvd _)
  have NR:2∉R∪H:=fun h=>(mem_union.mp h).elim (fun m=>(each m).2.1 rfl) (fun m=>(hsub m).2.1 rfl)
  have dvw:=map_dvd W dv
  rw [prod_insert NR,prod_union apart,map_mul,map_mul,two_weight,map_prod,map_prod] at dvw
  have eachWeight:(∏q∈R,2^(e q))∣∏q∈R,W q:=prod_dvd_prod_of_dvd _ _ powdiv
  have chargeWeights:(∏q∈H,2^((W q).factorization 2))∣∏q∈H,W q:=
    prod_dvd_prod_of_dvd _ _ (fun q _=>Nat.ordProj_dvd ..)
  let T:=∑q∈H,(W q).factorization 2
  have acc:2^(1+((∑h∈E,h)+T))∣W B:=by
    dsimp only [T]
    rw [sum_image inject,pow_add,pow_one,pow_add,←prod_pow_eq_pow_sum,←prod_pow_eq_pow_sum]
    exact (Nat.mul_dvd_mul_left 2 (Nat.mul_dvd_mul eachWeight chargeWeights)).trans dvw
  obtain ⟨i,_,J,_,bw,ew,idx,_⟩:=SeedOwnership1052.normalized_window pr bal
  have jj:j=J:=by dsimp [j,a];rw [bw,(terminal_valuations ..).2]
  have val:(W B).factorization 2=(11^j).log2+1:=by
    change (W (11^b+1)).factorization 2=_
    rw [Nat.add_comm (11^b) 1,ew,(terminal_valuations ..).1,jj]
    change i+(11^J).log2=padicValNat 2 n at idx;omega
  have ub:1+((∑h∈E,h)+T)≤(W B).factorization 2:=(Nat.prime_two.pow_dvd_iff_le_factorization
    ((Nat.pos_of_ne_zero bn).trans_le (weight_ge bn)).ne').mp acc
  have sum: (∑h∈E,h)+T≤(11^j).log2:=by omega
  have sq:=odd_cost E (fun h hm=>⟨(data h hm).2.1,by have:=Nat.odd_iff.mp (data h hm).2.1;have:=(data h hm).1.two_le;omega⟩)
  rw [ec] at sq
  exact ⟨E,ec,data,sum,(Nat.add_le_add_right sq T).trans sum⟩


end UnpaidElevenForest


private theorem cumulative : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    (let a := padicValNat 2 n
     let b := n.factorization 11
     let source := fun r : ℕ => r.Prime ∧ r ≠ 2 ∧ r ≠ 11 ∧ (r ∣ 2^a+1 ∨ r ∣ 11^b+1)
     let edge := fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ 11 ∧ v ∣ u+1
     ∀ T : Finset ℕ, (∀ t ∈ T, ∃ r : ℕ, source r ∧ Relation.ReflTransGen edge r t) →
     ∀ p : ℕ, p.Prime →
       ((2^a+1)*(11^b+1)*∏ t ∈ T,(t+1)).factorization p ≤
         (if p=2 then a+1 else if p=11 then b else 1)) := by
  classical
  intro n hn hu a b source edge T reachable p prime
  let P := (n.primeFactors.erase 2).filter (fun t => t ∉ ({11} : Finset ℕ))
  obtain ⟨div11,simple⟩ := simple_of_unique_repeated hn.2.ne' hu
  have mem11 := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide, div11, hn.2.ne'⟩
  obtain ⟨pr,bal⟩ := kernel_balance_one hn mem11 (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at bal
  change (2^a+1)*(1+11^b)*(∏r∈P,(r+1))=2^(a+1)*11^b*(∏r∈P,r) at bal
  obtain ⟨child,binary,_,_,_,_,eleven,_⟩ :=
    facts pr (prime_dvd_prime_pow (z:=11) (e:=b) (by decide)) bal
  have sub : T ⊆ P := by
    intro t tm
    obtain ⟨r,flags,path⟩ := reachable t tm
    clear tm
    obtain ⟨rp,r2,r11,seed⟩ := flags
    have exc : r ∉ ({11} : Finset ℕ) := by simpa using r11
    have start : r ∈ P := seed.elim (binary r rp r2 exc)
      (fun h => eleven r rp r2 exc (by simpa only [Nat.add_comm 1] using h))
    induction path with
    | refl => exact start
    | @tail u v _ step ih =>
      obtain ⟨vp,v2,v11,dv⟩ := step
      exact child v vp v2 (by simpa using v11) u ih dv
  let total := 2^(a+1)*11^b*(∏r∈P,r)
  have inc : (2^a+1)*(11^b+1)*(∏r∈T,(r+1)) ∣ total := by
    dsimp [total]
    rw [←bal, Nat.add_comm 1 (11^b)]
    exact Nat.mul_dvd_mul_left _ (prod_dvd_prod_of_subset _ _ _ sub)
  have pp (r:ℕ) (rm:r∈P) : r.Prime := (pr r rm).1
  have nz : (∏r∈P,r) ≠ 0 := prod_ne_zero_iff.mpr (fun r rm => (pp r rm).ne_zero)
  have nt : total ≠ 0 := by dsimp [total]; positivity
  have nf : (2^a+1)*(11^b+1)*(∏r∈T,(r+1)) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))
      (prod_ne_zero_iff.mpr (fun r _ => Nat.succ_ne_zero r))
  have le := (Nat.factorization_le_iff_dvd nf nt).mpr inc p
  have val : (∏r∈P,r).factorization p = if p∈P then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun r rm => (pp r rm).ne_zero)]
    have one (r:ℕ) (rm:r∈P) : r.factorization p = if r=p then 1 else 0 := by
      by_cases eq : r=p
      · subst r; simp [prime.factorization_self]
      · rw [if_neg eq,(pp r rm).factorization,Finsupp.single_eq_of_ne (Ne.symm eq)]
    simpa only [sum_ite_eq',id_eq] using sum_congr rfl one
  have excluded2 : 2∉P := fun m => (pr 2 m).2 rfl
  have excluded11 : 11∉P := fun m => (mem_filter.mp m).2 (mem_singleton_self _)
  have powerValue (r e : ℕ) (rp : r.Prime) :
      (r^e).factorization p = if p=r then e else 0 := by
    by_cases same : p=r
    · subst p
      rw [if_pos rfl,Nat.factorization_pow_self rp]
    · have nod : ¬p∣r^e := fun h => same ((Nat.prime_dvd_prime_iff_eq prime rp).mp (prime.dvd_of_dvd_pow h))
      rw [if_neg same,Nat.factorization_eq_zero_of_not_dvd nod]
  have coord : total.factorization p =
      (if p=2 then a+1 else 0)+(if p=11 then b else 0)+(if p∈P then 1 else 0) := by
    dsimp [total]
    rw [Nat.factorization_mul (by positivity) nz, Nat.factorization_mul (by positivity) (by positivity),
      Finsupp.add_apply, Finsupp.add_apply,val,powerValue 2 (a+1) Nat.prime_two,powerValue 11 b (by decide)]
  rw [coord] at le
  by_cases two : p=2
  · subst p;simpa [excluded2] using le
  by_cases el : p=11
  · subst p;simpa [excluded11] using le
  split_ifs at le ⊢ <;> omega


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu ha
  refine ⟨cumulative n hn hu,SeedOwnership1052.W,SeedOwnership1052.two_weight,
    SeedOwnership1052.eleven_weight,fun p pp p2 p11 => SeedOwnership1052.prime_weight pp p2 p11,?_⟩
  obtain ⟨_,_,_,_,reserve⟩ := UnpaidElevenForest.physical hn hu ha
  exact reserve
