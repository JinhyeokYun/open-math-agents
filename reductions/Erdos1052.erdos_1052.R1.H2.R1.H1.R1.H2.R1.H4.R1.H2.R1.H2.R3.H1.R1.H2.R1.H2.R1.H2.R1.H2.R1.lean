import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1

/-!
# The mandatory ordinary prime 16381 at eleven

If 16381 is absent, the successor closure below fifty million contains at most
84 candidate primes. Twelve groups share an ordinary prime divisor of their
successors. Crediting at most one prime in each group bounds the prefix and
its entire tail strictly below two. This argument uses the existing successor
tail bound and finite smooth multiplier cover.

The fifteen mandatory primes leave every other ordinary prime above 121764.
If 16381 divides either initial factor, a modular calculation forces 13 into
the support. Hence 16381 has an ordinary supplier. Its multiplier is either
at least 121765 or gives one of the six listed primes.

The upper tail is due to @Dolcruz and @AlfredMelson. The smooth cover and
prime-list certificate build on @CodeWhale44.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1 (cover prime_list)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3 (source_rules upper_tail balance_q)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1 (supplier)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one five_dvd_two_pow_add_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem period_mod {R : Type} [Monoid R] (w : R) (e d : ℕ) (period : w^d=1) :
    w^e=w^(e%d) := by
  calc w^e = w^(e%d+d*(e/d)) := congrArg (w^·) (Nat.mod_add_div e d).symm
       _ = _ := by rw [pow_add,pow_mul,period]; simp

set_option maxRecDepth 25000 in
private theorem seed_cross (z e : ℕ) (base : z=2 ∨ z=11) (he : e%4=2)
    (large : 16381∣z^e+1) : 13∣z^e+1 := by
  let u := (z:ZMod 16381)^5460
  have cyclic : u^3=1 ∧ u≠1 ∧ u^2≠1 := by
    rcases base with rfl|rfl <;> decide +kernel
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr large
  push_cast at zero
  have neg : (z:ZMod 16381)^e = -1 := eq_neg_of_add_eq_zero_left zero
  have ue : u^e=1 := by
    calc u^e = ((z:ZMod 16381)^e)^5460 := by rw [←pow_mul,←pow_mul,mul_comm]
         _ = 1 := by rw [neg]; norm_num
  rw [period_mod u e 3 cyclic.1] at ue
  have eq0 : e%3=0 := by
    rcases (show e%3=0 ∨ e%3=1 ∨ e%3=2 by omega) with h|h|h
    · exact h
    · exact False.elim (cyclic.2.1 (by simpa [h] using ue))
    · exact False.elim (cyclic.2.2 (by simpa [h] using ue))
  have h6 : e%12=6 := by omega
  have p13 : (z:ZMod 13)^12=1 ∧ (z:ZMod 13)^6+1=0 := by rcases base with rfl|rfl <;> decide +kernel
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [period_mod (z:ZMod 13) e 12 p13.1,h6]
  exact p13.2

private def required : Finset ℕ := {3,5,7,31,43,61,127,223,241,967,1783,5323,5503,8191,16381}
private def fee (p : ℕ) : ℚ := 1+1/(p:ℚ)

private theorem outside_gap {P : Finset ℕ} {a b : ℕ} (hp : ∀p∈P,p.Prime ∧ p≠2) (sub : required⊆P)
    (bal : (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p))
    {q : ℕ} (qm : q∈P) (fresh : q∉required) : 121765≤q := by
  have bq := balance_q hp bal
  change (1+1/(2:ℚ)^a)*(1+1/(11:ℚ)^b)*(∏p∈P,fee p)=2 at bq
  have after : (∏p∈P,fee p)≤2 := by
    have pos : 0≤∏p∈P,fee p := Finset.prod_nonneg fun p _ => by dsimp [fee]; positivity
    have one : (1:ℚ)≤(1+1/(2:ℚ)^a)*(1+1/(11:ℚ)^b) :=
      one_le_mul_of_one_le_of_one_le (by exact le_add_of_nonneg_right (by positivity)) (by exact le_add_of_nonneg_right (by positivity))
    simpa only [bq,one_mul] using mul_le_mul_of_nonneg_right one pos
  have sub' : insert q required⊆P := Finset.insert_subset qm sub
  have agg : (∏p∈insert q required,fee p)≤∏p∈P,fee p :=
    Finset.prod_le_prod_of_subset_of_one_le sub' (fun _ _ => by dsimp [fee]; positivity)
      (fun p _ _ => le_add_of_nonneg_right (by positivity))
  by_contra! short
  have rate : fee 121764≤fee q := by
    apply add_le_add_right
    exact one_div_le_one_div_of_le (by exact_mod_cast (hp q qm).1.pos) (by exact_mod_cast (show q≤121764 by omega))
  have bound : (2:ℚ)<fee 121764*(∏p∈required,fee p) := by decide +kernel
  rw [Finset.prod_insert fresh] at agg
  have weak := mul_le_mul_of_nonneg_right rate (show (0:ℚ)≤∏p∈required,fee p from Finset.prod_nonneg (fun _ _ => by dsimp [fee]; positivity))
  exact (not_lt_of_ge (weak.trans (agg.trans after))) bound

set_option maxRecDepth 12000 in
private theorem short_supp (p k : ℕ) (pr : p.Prime) (eq : p+1=16381*k)
    (low : k<121765) (ad : ∀t : ℕ,t.Prime → t∣k → t∈([2,11,127,241,967,1783,5323,5503]:List ℕ)) :
    p∈([720763,3964201,33548287,66572383,253708927,505321087]:List ℕ) := by
  have kp : 0<k := by by_contra! z; simp [show k=0 by omega] at eq
  have km := cover [2,11,127,241,967,1783,5323,5503] [1,2,4,8,11,16,22,32,44,64,88,121,127,128,176,241,242,254,256,352,482,484,508,512,704,964,967,968,1016,1024,1331,1397,1408,1783,1928,1934,1936,2032,2048,2651,2662,2794,2816,3566,3856,3868,3872,4064,4096,5302,5323,5324,5503,5588,5632,7132,7712,7736,7744,8128,8192,10604,10637,10646,10648,11006,11176,11264,14264,14641,15367,15424,15472,15488,16129,16256,16384,19613,21208,21274,21292,21296,22012,22352,22528,28528,29161,29282,30607,30734,30848,30944,30976,32258,32512,32768,39226,42416,42548,42584,42592,44024,44704,45056,57056,58081,58322,58553,58564,60533,61214,61468,61696,61888,61952,64516,65024,65536,78452,84832,85096,85168,85184,88048,89408,90112,114112,116162,116644,117007,117106,117128,121066] 121765 (by decide) (by decide +kernel) k kp low ad
  have p_eq : 16381*k-1=p := by omega
  have row := prime_list 16381 [720763,3964201,33548287,66572383,253708927,505321087] [1,2,4,8,11,16,22,32,44,64,88,121,127,128,176,241,242,254,256,352,482,484,508,512,704,964,967,968,1016,1024,1331,1397,1408,1783,1928,1934,1936,2032,2048,2651,2662,2794,2816,3566,3856,3868,3872,4064,4096,5302,5323,5324,5503,5588,5632,7132,7712,7736,7744,8128,8192,10604,10637,10646,10648,11006,11176,11264,14264,14641,15367,15424,15472,15488,16129,16256,16384,19613,21208,21274,21292,21296,22012,22352,22528,28528,29161,29282,30607,30734,30848,30944,30976,32258,32512,32768,39226,42416,42548,42584,42592,44024,44704,45056,57056,58081,58322,58553,58564,60533,61214,61468,61696,61888,61952,64516,65024,65536,78452,84832,85096,85168,85184,88048,89408,90112,114112,116162,116644,117007,117106,117128,121066] [(1,2),(2,181),(4,3),(8,7),(11,2),(16,3),(22,3),(32,19),(44,0),(64,3),(88,3),(121,2),(127,2),(128,233),(176,5),(241,2),(242,0),(254,113),(256,3),(352,3),(482,13),(484,3),(508,3),(512,7),(704,23),(964,3),(967,2),(968,389),(1016,5),(1024,3),(1331,2),(1397,2),(1408,3),(1783,2),(1928,61),(1934,31),(1936,3),(2032,3),(2048,0),(2651,2),(2662,3),(2794,3),(2816,5),(3566,5),(3856,3),(3868,3),(3872,7),(4064,0),(4096,3),(5302,3),(5323,2),(5324,59),(5503,2),(5588,17),(5632,3),(7132,3),(7712,113),(7736,5),(7744,3),(8128,3),(8192,1381),(10604,127),(10637,2),(10646,5),(10648,3),(11006,5),(11176,3),(11264,7),(14264,139),(14641,2),(15367,2),(15424,3),(15472,3),(15488,0),(16129,2),(16256,5),(16384,3),(19613,2),(21208,3),(21274,3),(21292,3),(21296,5),(22012,3),(22352,7),(22528,3),(28528,3),(29161,2),(29282,7),(30607,2),(30734,191),(30848,0),(30944,139),(30976,3),(32258,11),(32512,3),(32768,7),(39226,3),(42416,5),(42548,43),(42584,227),(42592,3),(44024,7),(44704,3),(45056,5),(57056,5),(58081,2),(58322,17),(58553,2),(58564,3),(60533,2),(61214,281),(61468,3),(61696,3),(61888,3),(61952,61),(64516,3),(65024,7),(65536,3),(78452,29),(84832,3),(85096,3),(85168,3),(85184,7),(88048,3),(89408,19),(90112,3),(114112,3),(116162,233),(116644,3),(117007,2),(117106,3),(117128,271),(121066,3)] (by decide +kernel) (by decide +kernel) km (p_eq ▸ pr)
  simpa only [p_eq] using row

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem donor16381 {P : Finset ℕ} {a b : ℕ} (hp : ∀p∈P,p.Prime ∧ p≠2) (sub : required⊆P)
    (absent : 13∉P) (ha : a%4=2) (hb : b%4=2)
    (bal : (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p)) :
    ∃p∈P,16381∣p+1 ∧ (p∈([720763,3964201,33548287,66572383,253708927,505321087]:List ℕ) ∨ 16381*121765≤p+1) := by
  obtain ⟨_,sourceA,unique,_,_,_,sourceB,_⟩ := facts hp (prime_dvd_prime_pow (z:=11) (e:=b) (by decide)) bal
  have missA : ¬16381∣2^a+1 := fun d => absent (sourceA 13 (by decide) (by decide) (by decide) (seed_cross 2 a (Or.inl rfl) ha d))
  have missB : ¬16381∣11^b+1 := fun d => absent (sourceB 13 (by decide) (by decide) (by decide) (by simpa [add_comm] using seed_cross 11 b (Or.inr rfl) hb d))
  have large := sub (by decide : 16381∈required)
  obtain ⟨p,pm,pd⟩ := supplier (by norm_num : Nat.Prime 16381) large missA missB bal
  have noSmall : ∀t∈required,¬16381∣t+1 := by decide +kernel
  have big := outside_gap hp sub bal pm (fun h => noSmall p h pd)
  have rules := source_rules hp bal ha hb
  refine ⟨p,pm,pd,?_⟩
  obtain ⟨k,hk⟩ := pd
  by_cases low : k<121765
  · apply Or.inl
    apply short_supp p k (hp p pm).1 hk low
    intro t tp tk
    rcases eq_or_ne t 2 with rfl|t2
    · decide
    rcases eq_or_ne t 11 with rfl|t11
    · decide
    have kpos : 0<k := by by_contra! z; simp [show k=0 by omega] at hk
    have dp : t∣p+1 := hk ▸ tk.trans (dvd_mul_left k 16381)
    obtain ⟨tm,⟨h3,h31,h5,h61⟩,sq⟩ := rules p pm t tp t2 t11 dp
    have tl := (Nat.le_of_dvd kpos tk).trans_lt low
    have tc : t∈required := by by_contra absent; exact (Nat.not_lt_of_ge (outside_gap hp sub bal tm absent)) tl
    have owned {t s : ℕ} (tp' : t.Prime) (t2' : t≠2) (t11' : t≠11) (sm : s∈required) (edge : t∣s+1) (smaller : s<121765) : ¬t∣p+1 := by
      intro dv
      have := unique t tp' t2' (by simpa using t11') p pm s (sub sm) dv edge
      omega
    have n7 : t≠7 := by rintro rfl; exact owned (by decide) (by decide) (by decide) (by decide : 223∈required) (by decide) (by decide) dp
    have n43 : t≠43 := by rintro rfl; exact owned (by decide) (by decide) (by decide) (by decide : 5503∈required) (by decide) (by decide) dp
    have n223 : t≠223 := by rintro rfl; exact owned (by decide) (by decide) (by decide) (by decide : 1783∈required) (by decide) (by decide) dp
    have n8191 : t≠8191 := by rintro rfl; exact owned (by norm_num) (by decide) (by decide) (by decide : 16381∈required) (by decide) (by decide) dp
    have n16381 : t≠16381 := by rintro rfl; exact sq (hk ▸ Nat.mul_dvd_mul_left 16381 tk)
    have n3 : t≠3 := fun h => (by omega : p≠5) (h3 h)
    have n31 : t≠31 := fun h => (by omega : p≠61) (h31 h)
    have dec : ∀v∈required,v≠3 → v≠5 → v≠7 → v≠31 → v≠43 → v≠61 → v≠223 → v≠8191 → v≠16381 → v∈([2,11,127,241,967,1783,5323,5503]:List ℕ) := by decide +kernel
    exact dec t tc n3 h5 n7 n31 n43 h61 n223 n8191 n16381
  · exact Or.inr (by omega)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private theorem physical {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (b6 : 6≤n.factorization 11) (hb : n.factorization 11%4=2) (ha : padicValNat 2 n%4=2)
    (a20 : 20≤padicValNat 2 n) (n13 : ¬13∣n)
    (d7 : 7∣n) (d127 : 127∣n) (d223 : 223∣n) (d241 : 241∣n) (d967 : 967∣n)
    (d1783 : 1783∣n) (n1933 : ¬1933∣n) (d5323 : 5323∣n) (d5503 : 5503∣n) (d8191 : 8191∣n)
    (forced : ∀ (P : Finset ℕ) (a b : ℕ), (∀p∈P,p.Prime ∧ p≠2) →
    1933∉P → 223∈P → 1783∈P → 5503∈P → 20≤a → 6≤b → a%4=2 → b%4=2 →
    (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p) → 16381∈P) : (16381∣n ∧ (∀ q : ℕ,q.Prime → q∣n → q≠2 → q≠11 → q∉({3,5,7,31,43,61,127,223,241,967,1783,5323,5503,8191,16381}:Finset ℕ) → 121765≤q) ∧
      ∃ p : ℕ,p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 16381∣p+1 ∧
        (p∈([720763,3964201,33548287,66572383,253708927,505321087]:List ℕ) ∨ 16381*121765≤p+1)) := by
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
  have put (p : ℕ) (pr : p.Prime) (d : p∣n) (ne2 : p≠2) (ne11 : p≠11) : p∈P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne2,Nat.mem_primeFactors.mpr ⟨pr,d,hn.2.ne'⟩⟩,by simpa using ne11⟩
  have unput {p : ℕ} (pm : p∈P) : p∈n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_filter.mp pm).1
  have c7 := put 7 (by decide) d7 (by decide) (by decide)
  have c127 := put 127 (by decide) d127 (by decide) (by decide)
  have c223 := put 223 (by norm_num) d223 (by decide) (by decide)
  have c241 := put 241 (by norm_num) d241 (by decide) (by decide)
  have c967 := put 967 (by norm_num) d967 (by decide) (by decide)
  have c1783 := put 1783 (by norm_num) d1783 (by decide) (by decide)
  have c5323 := put 5323 (by norm_num) d5323 (by decide) (by decide)
  have c5503 := put 5503 (by norm_num) d5503 (by decide) (by decide)
  have c8191 := put 8191 (by norm_num) d8191 (by decide) (by decide)
  have c16381 := forced P a b hP (fun m => n1933 (Nat.dvd_of_mem_primeFactors (unput m))) c223 c1783 c5503 a20 b6 ha hb E
  obtain ⟨up,seedA,_,_,_,_,seedB,_⟩ := facts hP (prime_dvd_prime_pow (z:=11) (e:=b) (by decide)) E
  have c5 := seedA 5 (by decide) (by decide) (by decide) (five_dvd_two_pow_add_one ha)
  have c61 := seedB 61 (by decide) (by decide) (by decide) ((show 61∣1+11^2 by decide).trans (one_add_pow_dvd_of_odd_mul (e0:=2) hb))
  have c3 := up 3 (by decide) (by decide) (by decide) 5 c5 (by decide)
  have c31 := up 31 (by decide) (by decide) (by decide) 61 c61 (by decide)
  have c43 := up 43 (by decide) (by decide) (by decide) 5503 c5503 (by decide)
  have sub : required⊆P := by
    intro q qm
    simp only [required,Finset.mem_insert,Finset.mem_singleton] at qm
    rcases qm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  refine ⟨Nat.dvd_of_mem_primeFactors (unput c16381),?_,?_⟩
  · intro q qp qn q2 q11 fresh
    exact outside_gap hP sub E (put q qp qn q2 q11) fresh
  · obtain ⟨p,pm,pd,remaining⟩ := donor16381 hP sub (fun m => n13 (Nat.dvd_of_mem_primeFactors (unput m))) ha hb E
    have ne2 := (hP p pm).2
    have ne11 : p≠11 := by simpa only [Finset.mem_singleton] using (Finset.mem_filter.mp pm).2
    exact ⟨p,(hP p pm).1,Nat.dvd_of_mem_primeFactors (unput pm),simples p (unput pm) ne2 ne11,pd,remaining⟩

def H1 : Prop := ∀ (P : Finset ℕ) (a b : ℕ), (∀p∈P,p.Prime ∧ p≠2) →
    1933∉P → 223∈P → 1783∈P → 5503∈P → 20≤a → 6≤b → a%4=2 → b%4=2 →
    (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p) → 16381∈P

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    14 ≤ padicValNat 2 n → 127 ∣ n → 223 ∣ n → 241 ∣ n → 967 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 127 ∣ p+1 ∧ 240283 ≤ p) → (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 241 ∣ p+1 ∧ 58321 ≤ p) → (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 967 ∣ p+1 ∧ 680767 ≤ p) →
    ((∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 127∣p+1 ∧ 5587872 ≤ p) ∨ (∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 241∣p+1 ∧ 10603758 ≤ p) ∨ (∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 967∣p+1 ∧ 42547032 ≤ p)) →
    (1783∣n ∧ ¬1933∣n ∧ ¬9811∣n ∧ ∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 1783∣p+1 ∧
      (p∈([153337, 228223, 1811527, 18553897, 27615103, 28984447, 37970767, 54798721]:List ℕ) ∨ 78450216≤p)) →
    (5323∣n ∧ 5503∣n ∧ 8191∣n ∧ ¬30271∣n ∧
      (∀q : ℕ,q.Prime → q∣n → q≠2 → q≠11 → q∉({3,5,7,31,43,61,127,223,241,967,1783,5323,5503,8191}:Finset ℕ) → q=16381 ∨ 43999≤q) ∧
      (∃p : ℕ,p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 1783∣p+1 ∧ (p∈([228223,1811527,27615103,28984447,37970767,54798721]:List ℕ) ∨ 78450216≤p)) ∧
      ∀q∈([5323,5503,8191]:List ℕ),∃p : ℕ,p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ q∣p+1 ∧ 14439≤p ∧
        (p∈(if q=5323 then ([234211,3747391,14989567,21632671,41178727,58584937,59958271]:List ℕ) else if q=5503 then [1397761,3874111,5326903,29297971,58584937] else [16381,262111,1048447,5766463,15841393]) ∨ q*14439≤p+1)) →
    (16381∣n ∧ (∀ q : ℕ,q.Prime → q∣n → q≠2 → q≠11 → q∉({3,5,7,31,43,61,127,223,241,967,1783,5323,5503,8191,16381}:Finset ℕ) → 121765≤q) ∧
      ∃ p : ℕ,p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 16381∣p+1 ∧
        (p∈([720763,3964201,33548287,66572383,253708927,505321087]:List ℕ) ∨ 16381*121765≤p+1)) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro forced ⟨A,rest⟩
  refine ⟨max A 20,?_⟩
  intro n hn hu b6 hb ha ar20 ar28 h7 no13 a14 d127 d223 d241 d967 s127 s241 s967 hi prior added
  by_cases a20 : 20≤padicValNat 2 n
  · have more := physical hn hu b6 hb ha a20 no13 h7 d127 d223 d241 d967 prior.1 prior.2.1
      added.1 added.2.1 added.2.2.1 forced
    exact (rest n hn hu b6 hb ha ar20 ar28 h7 no13 a14 d127 d223 d241 d967 s127 s241 s967 hi prior added more).trans (le_max_left _ _)
  · exact (Nat.le_of_lt (Nat.lt_of_not_ge a20)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
