import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1

/-! Successor prefix obstructions with distinct finite donor groups. -/
namespace CompactSuccessor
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

end CompactSuccessor

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro P a b pr h13 h1933 x y a20 b6 ha hb E
  exact ⟨CompactSuccessor.C5323.restricted pr h13 h1933 x y a20 b6 ha hb E,
    CompactSuccessor.C5503.restricted pr h13 h1933 x y a20 b6 ha hb E,
    CompactSuccessor.C8191.restricted pr h13 h1933 x y a20 b6 ha hb E⟩
