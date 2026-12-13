import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
Each point of the grid for a,b represents a divisor e p^j with e | b
and p^j a nontrivial prime power dividing a. Coprimality makes this
assignment injective. The first application uses the least prime.
The second application reverses the two factors, selects a different
admissible weight, and absorbs all the denominators by pairing e with
b/e among the divisors of b. The grids need not be disjoint because
each is tested against the whole budget separately.
-/

namespace DivisorSplit
open Finset

abbrev Idx := (Σ _ : ℕ, ℕ) × ℕ
noncomputable def rows (a : ℕ) := a.primeFactors.sigma fun p => range (a.factorization p)
noncomputable def grid (a b : ℕ) := rows a ×ˢ b.divisors
def tag (x : Idx) := x.2*x.1.1^(x.1.2+1)

theorem data {a b : ℕ} {x : Idx} (hx : x∈grid a b) :
    x.1.1∈a.primeFactors ∧ x.2∈b.divisors := by
  obtain ⟨h,k⟩ := mem_product.mp hx
  exact ⟨(mem_sigma.mp h).1,k⟩

theorem valid {a b : ℕ} (ha : 0<a) (hb : 0<b) (ab : a.Coprime b) :
    Set.InjOn tag ↑(grid a b) ∧ ∀ x ∈ grid a b, tag x ∈ (a*b).divisors.erase 1 := by
  have free (p x : ℕ) (pm : p∈a.primeFactors) (xm : x∈b.divisors) : ¬p∣x := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pm
    intro px
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,pr,dv,px.trans (Nat.dvd_of_mem_divisors xm)⟩) ab
  constructor
  · rintro ⟨⟨p,i⟩,x⟩ hp ⟨⟨q,j⟩,y⟩ hq eq
    have pm : p∈a.primeFactors ∧ x∈b.divisors := data hp
    have qm : q∈a.primeFactors ∧ y∈b.divisors := data hq
    have pp := Nat.prime_of_mem_primeFactors pm.1
    have qp := Nat.prime_of_mem_primeFactors qm.1
    change x*p^(i+1) = y*q^(j+1) at eq
    have hit : p ∣ y*q^(j+1) := by
      rw [←eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    have pq := pp.dvd_of_dvd_pow ((pp.dvd_mul.mp hit).resolve_left (free p y pm.1 qm.2))
    have same := (Nat.prime_dvd_prime_iff_eq pp qp).mp pq
    subst q
    have xp := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors pm.2) hb
    have yp := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors qm.2) hb
    have val := congrArg (fun z : ℕ => z.factorization p) eq
    simp only [Nat.factorization_mul xp.ne' (pow_ne_zero _ pp.ne_zero),
      Nat.factorization_mul yp.ne' (pow_ne_zero _ pp.ne_zero), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (free p x pm.1 pm.2),
      Nat.factorization_eq_zero_of_not_dvd (free p y pm.1 qm.2),
      Nat.factorization_pow_self pp, zero_add] at val
    have ij : i=j := by omega
    subst j
    have xy := Nat.eq_of_mul_eq_mul_right (pow_pos pp.pos (i+1)) eq
    subst y
    rfl
  · rintro ⟨⟨p,i⟩,x⟩ hx
    have pm : p∈a.primeFactors ∧ x∈b.divisors := data hx
    have pp := Nat.prime_of_mem_primeFactors pm.1
    have hi : i<a.factorization p := mem_range.mp (mem_sigma.mp (mem_product.mp hx).1).2
    have dv : p^(i+1)∣a := (pp.pow_dvd_iff_le_factorization ha.ne').mpr hi
    change x*p^(i+1) ∈ (a*b).divisors.erase 1
    rw [mul_comm x]
    refine mem_erase.mpr ⟨?_, Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul dv (Nat.dvd_of_mem_divisors pm.2), (Nat.mul_pos ha hb).ne'⟩⟩
    intro eq
    have hit : p ∣ p^(i+1)*x := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    rw [eq] at hit
    exact pp.not_dvd_one hit

end DivisorSplit

namespace DivisorSplit
open Finset

def acceptable (h n : ℕ) : Prop :=
  n=1 ∨ (∃ p:ℕ, p.Prime ∧ (∀ q:ℕ, q.Prime→q∣h→p≤q) ∧ n=p.log2+1) ∨
  (∃ p e k:ℕ,p.Prime∧¬p∣e∧h=e*p^(k+1)∧n=(p/e.totient).log2+1)

def budget (m T : ℕ) : Prop :=
  ∀ w : ℕ → ℕ, (∀ h ∈ m.divisors.erase 1, acceptable h (w h)) →
    (∑ h ∈ m.divisors.erase 1, w h) ≤ T

theorem collect {a b T : ℕ} (ha : 0 < a) (hb : 0 < b) (ab : a.Coprime b)
    (bd : budget (a*b) T) (c : Idx → ℕ)
    (ok : ∀ x ∈ grid a b, acceptable (tag x) (c x)) :
    (∏ x ∈ grid a b, 2 ^ c x) ≤ 2 ^ T := by
  classical
  obtain ⟨inj, inside⟩ := valid ha hb ab
  let w : ℕ → ℕ := fun n =>
    if h : ∃ x ∈ grid a b, tag x = n then c h.choose else 1
  have eq (x) (hx : x ∈ grid a b) : w (tag x) = c x := by
    have e : ∃ y ∈ grid a b, tag y = tag x := ⟨x,hx,rfl⟩
    dsimp [w]
    rw [dif_pos e]
    exact congrArg c (inj e.choose_spec.1 hx e.choose_spec.2)
  have wb : ∀ h ∈ (a*b).divisors.erase 1, acceptable h (w h) := by
    intro n _
    dsimp [w]
    split
    next h => exact (congrArg (fun z => acceptable z (c h.choose)) h.choose_spec.2).mp (ok _ h.choose_spec.1)
    next => exact Or.inl rfl
  rw [prod_pow_eq_pow_sum]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ = ∑ x ∈ grid a b, w (tag x) := sum_congr rfl fun x h => (eq x h).symm
    _ = ∑ n ∈ (grid a b).image tag, w n := (sum_image inj).symm
    _ ≤ ∑ n ∈ (a*b).divisors.erase 1, w n := by
      apply sum_le_sum_of_subset
      intro n hn
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
      exact inside x hx
    _ ≤ T := bd w wb

theorem firstProd {a : ℕ} (ha : 0 < a) (b : ℕ) :
    (∏ x ∈ grid a b, x.1.1) = a ^ b.divisors.card := by
  rw [grid, prod_product]
  simp only [prod_const]
  rw [prod_pow, rows, prod_sigma]
  simp only [prod_const, card_range]
  rw [← Nat.prod_primeFactors_pow_factorization ha.ne']

theorem secondProd (a b : ℕ) :
    (∏ x ∈ grid a b, x.2)^2 =
      b^((∑ p ∈ a.primeFactors, a.factorization p)*b.divisors.card) := by
  have pair : (∏ e ∈ b.divisors, e)^2 = b ^ b.divisors.card := by
    rw [sq]
    nth_rw 1 [← Nat.prod_div_divisors b (fun i => i)]
    rw [← prod_mul_distrib]
    exact (prod_congr rfl (fun e he => Nat.div_mul_cancel (Nat.dvd_of_mem_divisors he))).trans
      (prod_const b)
  rw [grid, prod_product]
  change (∏ _x ∈ rows a, ∏ e ∈ b.divisors, e)^2 = _
  rw [prod_const, ← pow_mul, Nat.mul_comm _ 2, pow_mul, pair,
      ← pow_mul, Nat.mul_comm, rows, card_sigma]
  simp only [card_range]

end DivisorSplit

namespace DivisorSplit
open Finset

theorem lowerPart {a b T : ℕ} (ha : 0 < a) (hb : 0 < b)
    (ab : a.Coprime b) (bd : budget (a*b) T)
    (sep : ∀ p ∈ a.primeFactors, ∀ q ∈ b.primeFactors, p < q) :
    a^b.divisors.card ≤ 2^T := by
  rw [← firstProd ha]
  let c : Idx → ℕ := fun x => x.1.1.log2 + 1
  refine le_trans (b := ∏ x ∈ grid a b, 2 ^ c x)
    (prod_le_prod' (fun _ _ => Nat.lt_log2_self.le)) (collect ha hb ab bd c ?_)
  intro x hx
  obtain ⟨hp,he⟩ := data hx
  have pp := (Nat.mem_primeFactors.mp hp).1
  refine Or.inr (Or.inl ⟨_,pp,?_,rfl⟩)
  intro q hq hd
  rcases hq.dvd_mul.mp hd with e|p
  · exact (sep _ hp _ (Nat.mem_primeFactors.mpr
      ⟨hq, dvd_trans e (Nat.dvd_of_mem_divisors he), hb.ne'⟩)).le
  · exact ((Nat.prime_dvd_prime_iff_eq hq pp).mp (hq.dvd_of_dvd_pow p)).symm.le

theorem upperPart {a b T : ℕ} (ha : 0 < a) (hb : 0 < b)
    (ab : a.Coprime b) (bd : budget (a*b) T) :
    a^(2*b.divisors.card) ≤ 2^(2*T) *
      b^((∑ p ∈ a.primeFactors, a.factorization p)*b.divisors.card) := by
  let c : Idx → ℕ := fun x => (x.1.1 / x.2.totient).log2 + 1
  have ok (x) (hx : x ∈ grid a b) : acceptable (tag x) (c x) := by
    obtain ⟨hp,he⟩ := data hx
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hp
    refine Or.inr (Or.inr ⟨_,x.2,x.1.2,pp,?_,rfl,rfl⟩)
    exact fun h => Nat.not_coprime_of_dvd_of_dvd pp.one_lt pd
      (dvd_trans h (Nat.dvd_of_mem_divisors he)) ab
  have cp := collect ha hb ab bd c ok
  have ub : a ^ b.divisors.card ≤ 2^T * ∏ x ∈ grid a b, x.2 := by
    rw [← firstProd ha]
    refine le_trans ?_ (Nat.mul_le_mul_right _ cp)
    rw [← prod_mul_distrib]
    apply prod_le_prod'
    intro x hx
    have pos := Nat.totient_pos.mpr (Nat.pos_of_mem_divisors (data hx).2)
    exact le_trans ((Nat.div_lt_iff_lt_mul pos).mp Nat.lt_log2_self).le
      (Nat.mul_le_mul_left _ (Nat.totient_le _))
  have sqBound := Nat.pow_le_pow_left ub 2
  rw [mul_pow, secondProd, ← pow_mul, ← pow_mul, Nat.mul_comm _ 2, Nat.mul_comm T 2] at sqBound
  exact sqBound

theorem combine (U V D H K T : ℕ) (l : U^H ≤ 2^T)
    (u : V^(2*D) ≤ 2^(2*T)*U^(K*D)) :
    (U*V)^(2*D*H) ≤ 2^((2*H+D*(2+K))*T) := by
  calc
    _ = U^(2*D*H) * (V^(2*D))^H := by rw [mul_pow, pow_mul V]
    _ ≤ U^(2*D*H) * (2^(2*T)*U^(K*D))^H :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u H)
    _ = 2^(2*T*H)*(U^H)^(D*(2+K)) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_left_comm, ← pow_add]
      congr 2
      ring
    _ ≤ 2^(2*T*H)*(2^T)^(D*(2+K)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring

theorem bound : ∀ m T : ℕ, 0 < m → budget m T →
    ∀ U V:ℕ,m=U*V→(∀ p∈U.primeFactors,∀ q∈V.primeFactors,p<q)→
    let D:=U.divisors.card
    let H:=V.divisors.card
    let K:=∑ p∈V.primeFactors,V.factorization p
    U^H≤2^T∧V^(2*D)≤2^(2*T)*U^(K*D)∧m^(2*D*H)≤2^((2*H+D*(2+K))*T) := by
  intro m T hm bd U V eq sep
  subst m
  have hu : 0 < U := Nat.pos_of_ne_zero (fun h => by simp [h] at hm)
  have hv : 0 < V := Nat.pos_of_ne_zero (fun h => by simp [h] at hm)
  have cop : U.Coprime V := by
    apply Nat.coprime_of_dvd
    intro p pp pu pv
    exact (lt_irrefl p) (sep p (Nat.mem_primeFactors.mpr ⟨pp,pu,hu.ne'⟩)
      p (Nat.mem_primeFactors.mpr ⟨pp,pv,hv.ne'⟩))
  have l := lowerPart hu hv cop bd sep
  rw [Nat.mul_comm] at bd
  have u := upperPart hv hu cop.symm bd
  exact ⟨l,u,combine U V _ _ _ T l u⟩
end DivisorSplit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := DivisorSplit.bound
