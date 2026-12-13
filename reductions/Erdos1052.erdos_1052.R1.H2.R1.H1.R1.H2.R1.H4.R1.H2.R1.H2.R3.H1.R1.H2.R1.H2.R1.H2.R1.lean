import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H2_R1

/-!
# Three required simple primes on the large-supplier branch at eleven

Absence of 5323, 5503 or 8191 bounds the respective ordinary-prime prefixes
below 500000, 920000 or 505000. Picking at most one supplier for each ordinary
prime makes each prefix abundance times its full upper tail less than two.
Thus the fourteen specified primes occur. The only further ordinary prime
below 43999 allowed by the shortlist is 16381. The forced 5503 supplies 43 and rules out two of the eight small
1783 suppliers. The three newly forced primes are 3 modulo 4. Each therefore
has an ordinary supplier, for which smooth multipliers give respectively
seven, five, and five finite candidates below the stated thresholds.

The successor-tail estimate and finite-prefix argument build on @Dolcruz and
@AlfredMelson. The smooth multiplier cover is due to @CodeWhale44.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1 (supplier)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1 (cover prime_list donors)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3 (source_rules)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1 (shortlist)

set_option maxRecDepth 10000 in
private theorem classified (q : ℕ) (qm : q∈([5323,5503,8191]:List ℕ)) (p k : ℕ) (hp : p.Prime)
    (hk : p+1=q*k) (small : k<14439) (ad : ∀t : ℕ,t.Prime → t∣k → t∈([2,11,127,241,967,1783,5323,5503,8191]:List ℕ))
    (sq : ¬q*q∣p+1) : p∈(if q=5323 then ([234211,3747391,14989567,21632671,41178727,58584937,59958271]:List ℕ) else if q=5503 then [1397761,3874111,5326903,29297971,58584937] else [16381,262111,1048447,5766463,15841393]) := by
  have kp : 0<k := by by_contra! z; simp [show k=0 by omega] at hk
  have km := cover [2,11,127,241,967,1783,5323,5503,8191] [1,2,4,8,11,16,22,32,44,64,88,121,127,128,176,241,242,254,256,352,482,484,508,512,704,964,967,968,1016,1024,1331,1397,1408,1783,1928,1934,1936,2032,2048,2651,2662,2794,2816,3566,3856,3868,3872,4064,4096,5302,5323,5324,5503,5588,5632,7132,7712,7736,7744,8128,8191,8192,10604,10637,10646,10648,11006,11176,11264,14264] 14439 (by decide) (by decide +kernel) k kp small ad
  simp only [List.mem_cons,List.not_mem_nil,or_false] at qm
  rcases qm with rfl|rfl|rfl
  · have eq : 5323*k-1=p := by omega
    have row := prime_list 5323 [234211,3747391,14989567,21632671,41178727,56668657,58584937,59958271] [1,2,4,8,11,16,22,32,44,64,88,121,127,128,176,241,242,254,256,352,482,484,508,512,704,964,967,968,1016,1024,1331,1397,1408,1783,1928,1934,1936,2032,2048,2651,2662,2794,2816,3566,3856,3868,3872,4064,4096,5302,5323,5324,5503,5588,5632,7132,7712,7736,7744,8128,8191,8192,10604,10637,10646,10648,11006,11176,11264,14264] [(1,2),(2,5),(4,3),(8,97),(11,2),(16,3),(22,3),(32,5),(44,0),(64,3),(88,3),(121,2),(127,2),(128,13),(176,271),(241,2),(242,5),(254,1093),(256,3),(352,3),(482,5),(484,3),(508,3),(512,5),(704,0),(964,3),(967,2),(968,397),(1016,31),(1024,3),(1331,2),(1397,2),(1408,3),(1783,2),(1928,127),(1934,29),(1936,3),(2032,3),(2048,67),(2651,2),(2662,3),(2794,3),(2816,0),(3566,19),(3856,3),(3868,3),(3872,5),(4064,0),(4096,3),(5302,3),(5323,2),(5324,41),(5503,2),(5588,13),(5632,3),(7132,3),(7712,5),(7736,0),(7744,3),(8128,3),(8191,2),(8192,5),(10604,37),(10637,2),(10646,0),(10648,3),(11006,0),(11176,3),(11264,0),(14264,7)] (by decide +kernel) (by decide +kernel) km (eq ▸ hp)
    rw [eq] at row
    simp only [List.mem_cons,List.not_mem_nil,or_false] at row
    rcases row with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | exact (sq (by decide)).elim
  · have eq : 5503*k-1=p := by omega
    have row := prime_list 5503 [1397761,3874111,5326903,29297971,58584937,60566017] [1,2,4,8,11,16,22,32,44,64,88,121,127,128,176,241,242,254,256,352,482,484,508,512,704,964,967,968,1016,1024,1331,1397,1408,1783,1928,1934,1936,2032,2048,2651,2662,2794,2816,3566,3856,3868,3872,4064,4096,5302,5323,5324,5503,5588,5632,7132,7712,7736,7744,8128,8191,8192,10604,10637,10646,10648,11006,11176,11264,14264] [(1,2),(2,5),(4,3),(8,7),(11,2),(16,3),(22,3),(32,5),(44,17),(64,3),(88,3),(121,2),(127,2),(128,43),(176,7),(241,2),(242,5),(254,0),(256,3),(352,3),(482,5),(484,3),(508,3),(512,5),(704,0),(964,3),(967,2),(968,0),(1016,7),(1024,3),(1331,2),(1397,2),(1408,3),(1783,2),(1928,821),(1934,13),(1936,3),(2032,3),(2048,31),(2651,2),(2662,3),(2794,3),(2816,149),(3566,67),(3856,3),(3868,3),(3872,5),(4064,29),(4096,3),(5302,3),(5323,2),(5324,0),(5503,2),(5588,101),(5632,3),(7132,3),(7712,5),(7736,7),(7744,3),(8128,3),(8191,2),(8192,5),(10604,31),(10637,2),(10646,0),(10648,3),(11006,0),(11176,3),(11264,7),(14264,23)] (by decide +kernel) (by decide +kernel) km (eq ▸ hp)
    rw [eq] at row
    simp only [List.mem_cons,List.not_mem_nil,or_false] at row
    rcases row with rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | exact (sq (by decide)).elim
  · have eq : 8191*k-1=p := by omega
    have row := prime_list 8191 [16381,262111,1048447,5766463,15841393] [1,2,4,8,11,16,22,32,44,64,88,121,127,128,176,241,242,254,256,352,482,484,508,512,704,964,967,968,1016,1024,1331,1397,1408,1783,1928,1934,1936,2032,2048,2651,2662,2794,2816,3566,3856,3868,3872,4064,4096,5302,5323,5324,5503,5588,5632,7132,7712,7736,7744,8128,8191,8192,10604,10637,10646,10648,11006,11176,11264,14264] [(1,2),(2,0),(4,3),(8,7),(11,2),(16,3),(22,3),(32,0),(44,383),(64,3),(88,3),(121,2),(127,2),(128,0),(176,5),(241,2),(242,397),(254,71),(256,3),(352,3),(482,13),(484,3),(508,3),(512,7),(704,0),(964,3),(967,2),(968,479),(1016,5),(1024,3),(1331,2),(1397,2),(1408,3),(1783,2),(1928,109),(1934,0),(1936,3),(2032,3),(2048,1531),(2651,2),(2662,3),(2794,3),(2816,5),(3566,5),(3856,3),(3868,3),(3872,7),(4064,887),(4096,3),(5302,3),(5323,2),(5324,3701),(5503,2),(5588,43),(5632,3),(7132,3),(7712,17),(7736,5),(7744,3),(8128,3),(8191,2),(8192,11),(10604,47),(10637,2),(10646,5),(10648,3),(11006,5),(11176,3),(11264,7),(14264,11)] (by decide +kernel) (by decide +kernel) km (eq ▸ hp)
    rw [eq] at row
    simp only [List.mem_cons,List.not_mem_nil,or_false] at row
    rcases row with rfl|rfl|rfl|rfl|rfl <;> decide

private theorem avoid_square_seed {q : ℕ} (hq : q.Prime) (mod4 : q%4=3) (z e : ℕ) (he : e%4=2) : ¬q∣z^e+1 := by
  let _ : Fact (Nat.Prime q) := ⟨hq⟩
  intro hd
  have eq : e=e/2*2 := by omega
  rw [eq,pow_mul] at hd
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at zero
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left zero) mod4

private def core : Finset ℕ := {3,5,7,31,43,61,127,223,241,967,1783,5323,5503,8191}

private theorem new_prime_info {q : ℕ} (qm : q∈([5323,5503,8191]:List ℕ)) :
    q.Prime ∧ q%4=3 ∧ ∀t∈core,¬q∣t+1 := by
  have pr : q.Prime := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at qm
    rcases qm with rfl|rfl|rfl <;> norm_num
  have info : ∀x∈([5323,5503,8191]:List ℕ),x%4=3 ∧ ∀t∈core,¬x∣t+1 := by decide +kernel
  exact ⟨pr,info q qm⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
private theorem physical (forced : ∀ (P : Finset ℕ) (a b : ℕ), (∀p∈P,p.Prime ∧ p≠2) →
    13∉P → 1933∉P → 223∈P → 1783∈P → 20≤a → 6≤b → a%4=2 → b%4=2 →
    (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p) → 5323∈P ∧ 5503∈P ∧ 8191∈P) {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) (h6 : 6≤n.factorization 11)
    (hb : n.factorization 11%4=2) (ha : padicValNat 2 n%4=2) (a20 : 20≤padicValNat 2 n)
    (no13 : ¬13∣n) (d223 : 223∣n)
    (prior : (1783∣n ∧ ¬1933∣n ∧ ¬9811∣n ∧ ∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 1783∣p+1 ∧
      (p∈([153337, 228223, 1811527, 18553897, 27615103, 28984447, 37970767, 54798721]:List ℕ) ∨ 78450216≤p))) : (5323∣n ∧ 5503∣n ∧ 8191∣n ∧ ¬30271∣n ∧
      (∀q : ℕ,q.Prime → q∣n → q≠2 → q≠11 → q∉({3,5,7,31,43,61,127,223,241,967,1783,5323,5503,8191}:Finset ℕ) → q=16381 ∨ 43999≤q) ∧
      (∃p : ℕ,p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 1783∣p+1 ∧ (p∈([228223,1811527,27615103,28984447,37970767,54798721]:List ℕ) ∨ 78450216≤p)) ∧
      ∀q∈([5323,5503,8191]:List ℕ),∃p : ℕ,p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ q∣p+1 ∧ 14439≤p ∧
        (p∈(if q=5323 then ([234211,3747391,14989567,21632671,41178727,58584937,59958271]:List ℕ) else if q=5503 then [1397761,3874111,5326903,29297971,58584937] else [16381,262111,1048447,5766463,15841393]) ∨ q*14439≤p+1)) := by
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
  have unput {p : ℕ} (m : p∈P) : p∈n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_filter.mp m).1
  have n13 : 13∉P := fun m => no13 (Nat.dvd_of_mem_primeFactors (unput m))
  obtain ⟨d1783,n1933,n9811,oldp,opp,opd,ope,osupp,ochoice⟩ := prior
  have c223 := put 223 (by norm_num) d223 (by decide) (by decide)
  have c1783 := put 1783 (by norm_num) d1783 (by decide) (by decide)
  obtain ⟨f5323,f5503,f8191⟩ := forced P a b hP n13 (fun m => n1933 (Nat.dvd_of_mem_primeFactors (unput m))) c223 c1783 a20 h6 ha hb E
  obtain ⟨_,_,unique,_⟩ := facts hP (prime_dvd_prime_pow (z:=11) (e:=b) (by decide)) E
  have owner43 (p : ℕ) (pm : p∈P) (h : 43∣p+1) : p=5503 := unique 43 (by norm_num) (by decide) (by decide) p pm 5503 f5503 h (by decide)
  have noOwner (p : ℕ) (pp : p.Prime) (big : 5503<p) (own : 43∣p+1) : ¬p∣n := fun d => by
    have := owner43 p (put p pp d (by omega) (by omega)) own
    omega
  have n30271 := noOwner 30271 (by norm_num) (by decide) (by decide)
  have n11 : 11∉P := fun m => (Finset.mem_filter.mp m).2 (Finset.mem_singleton_self _)
  have short := shortlist hP n11 n13 (show 14≤a by dsimp [a]; omega) h6 ha hb c223 E
  have sparse (q : ℕ) (qm : q∈P) (out : q∉core) : q=16381 ∨ 43999≤q := by
    by_cases smaller : q<43999
    · left
      have row : ∀x∈([3,5,7,31,43,61,127,223,241,967,1783,1933,5323,5503,8191,9811,16381,30271]:List ℕ),
          x∉core → x≠1933 → x≠9811 → x≠30271 → x=16381 := by decide +kernel
      have dn := Nat.dvd_of_mem_primeFactors (unput qm)
      exact row q (short q qm smaller) out (fun e => n1933 (e ▸ dn)) (fun e => n9811 (e ▸ dn)) (fun e => n30271 (e ▸ dn))
    · exact Or.inr (by omega)
  have gap (q : ℕ) (qm : q∈P) (out : q∉core) : 14439≤q := by rcases sparse q qm out with h|h <;> omega
  refine ⟨Nat.dvd_of_mem_primeFactors (unput f5323),Nat.dvd_of_mem_primeFactors (unput f5503),Nat.dvd_of_mem_primeFactors (unput f8191),
    n30271,?_,?_,?_⟩
  · intro q qp qn q2 q11 qc
    exact sparse q (put q qp qn q2 q11) qc
  · refine ⟨oldp,opp,opd,ope,osupp,?_⟩
    rcases ochoice with m|large
    · left
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | exact (noOwner _ opp (by decide) (by decide) opd).elim
    · exact Or.inr large
  · intro q qmem
    obtain ⟨qp,mod4,unused⟩ := new_prime_info qmem
    have qm : q∈P := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at qmem
      rcases qmem with rfl|rfl|rfl <;> assumption
    obtain ⟨p,pm,pd⟩ := supplier qp qm (avoid_square_seed qp mod4 2 a ha) (avoid_square_seed qp mod4 11 b hb) E
    have big := gap p pm (fun h => unused p h pd)
    have rules := source_rules hP E ha hb
    have adm {k : ℕ} (hk : p+1=q*k) (low : k<14439) : ∀t : ℕ,t.Prime → t∣k → t∈([2,11,127,241,967,1783,5323,5503,8191]:List ℕ) := by
      intro t tp tk
      rcases eq_or_ne t 2 with rfl|t2
      · decide
      rcases eq_or_ne t 11 with rfl|t11
      · decide
      have kpos : 0<k := by by_contra! z; simp [show k=0 by omega] at hk
      have dp : t∣p+1 := hk ▸ tk.trans (dvd_mul_left k q)
      obtain ⟨tm,⟨h3,h31,h5,h61⟩,_⟩ := rules p pm t tp t2 t11 dp
      have tl := (Nat.le_of_dvd kpos tk).trans_lt low
      have tc : t∈core := by by_contra absent; exact (Nat.not_lt_of_ge (gap t tm absent)) tl
      have n7 : t≠7 := by rintro rfl; have := unique 7 (by decide) (by decide) (by decide) p pm 223 c223 dp (by decide); omega
      have n223 : t≠223 := by rintro rfl; have := unique 223 (by norm_num) (by decide) (by decide) p pm 1783 c1783 dp (by decide); omega
      have n43 : t≠43 := by rintro rfl; have := owner43 p pm dp; omega
      have n3 : t≠3 := fun h => (by omega : p≠5) (h3 h)
      have n31 : t≠31 := fun h => (by omega : p≠61) (h31 h)
      have dec : ∀x∈core,x≠3 → x≠5 → x≠7 → x≠31 → x≠43 → x≠61 → x≠223 → x∈([2,11,127,241,967,1783,5323,5503,8191]:List ℕ) := by decide +kernel
      exact dec t tc n3 h5 n7 n31 n43 h61 n223
    have pp := (hP p pm).1
    have greater : 11<q := (show ∀x∈([5323,5503,8191]:List ℕ),11<x by decide) q qmem
    have square := (rules p pm q qp (by omega) (by omega) pd).2.2
    refine ⟨p,pp,Nat.dvd_of_mem_primeFactors (unput pm),simples p (unput pm) (by omega) (by omega),pd,big,?_⟩
    obtain ⟨k,hk⟩ := pd
    by_cases small : k<14439
    · left
      exact classified q qmem p k pp hk small (adm hk small) square
    · right; have := Nat.mul_le_mul_left q (show 14439≤k by omega); omega

def H1 : Prop := ∀ (P : Finset ℕ) (a b : ℕ), (∀p∈P,p.Prime ∧ p≠2) →
    13∉P → 1933∉P → 223∈P → 1783∈P → 20≤a → 6≤b → a%4=2 → b%4=2 →
    (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p) → 5323∈P ∧ 5503∈P ∧ 8191∈P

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
        (p∈(if q=5323 then ([234211,3747391,14989567,21632671,41178727,58584937,59958271]:List ℕ) else if q=5503 then [1397761,3874111,5326903,29297971,58584937] else [16381,262111,1048447,5766463,15841393]) ∨ q*14439≤p+1)) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H2_R1.H2 := by
  rintro forced ⟨A,rest⟩
  refine ⟨max A 20,?_⟩
  intro n hn hu h6 hb ha ar20 ar28 h7 no13 a14 d127 d223 d241 d967 s127 s241 s967 high prior
  by_cases h : 20≤padicValNat 2 n
  · exact (rest n hn hu h6 hb ha ar20 ar28 h7 no13 a14 d127 d223 d241 d967 s127 s241 s967 high prior
      (physical forced hn hu h6 hb ha h no13 d223 prior)).trans (le_max_left _ _)
  · exact (Nat.le_of_lt (Nat.lt_of_not_ge h)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1
