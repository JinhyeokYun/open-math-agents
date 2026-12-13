import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-!
A gap bound on the possible exponents in the ordinary prime trees.

The finite support S multiplies by sumsets. At an ordinary prime it
adds exponent zero to the support of the successor. The new exponent
is already present unless 11 divides that successor. This remembers
which returns can occur together, even if their sizes are all distinct.

For every e with 11^e+1 dividing the physical seed, every positive
cut up to e lies at most d/2 above a smaller support exponent. Thus
2e ≤ d times the number of distinct exponents. For example, if the
returns to 11 lie on w chains of lengths s₁,...,s_w, an expansion can
retain only a prefix on each chain in the direction away from the
seed. This gives at most the product of the (1+sᵢ) possibilities,
and hence polynomial growth in a for fixed w.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    ∀ F : ℕ →* ℕ, F 2 = 2 → F 11 = 11 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → F p = F (p+1)) →
    (∃ S : ℕ → Finset ℕ,
      S 1 = {0} ∧ S 2 = {0} ∧ S 11 = {1} ∧
      (∀ x y : ℕ, 0 < x → 0 < y → S (x*y) = Finset.image₂ (· + ·) (S x) (S y)) ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → S p = insert 0 (S (p+1))) ∧
      (∀ x : ℕ, 0 < x → (0 ∈ S x ↔ ¬11 ∣ x)) ∧
      ∀ e : ℕ, 11^e+1 ∣ 11^n.factorization 11 + 1 →
        let X := (11^e+1)/2
        let d := (F X).factorization 2
        (F (2^padicValNat 2 n + 1)).factorization 2 + d ≤ padicValNat 2 n ∧
        (∀ t : ℕ, 0 < t → t ≤ e → ∃ u ∈ S X, u < t ∧
          11^t ≤ 1+2*3^d*11^u ∧ 2*(t-u) ≤ d) ∧
        2*e ≤ d*(S X).card)

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime∧p≠2∧p^2∣n ↔ p=11) →
    6≤n.factorization 11→n.factorization 11 % 4=2 →
    padicValNat 2 n % 4=2→padicValNat 2 n % 20≠10 →
    padicValNat 2 n % 28≠14→7∣n→¬ 13∣n →
    ∀ F : ℕ →* ℕ, F 2=2→F 11=11 →
    (∀ p : ℕ, p.Prime→p≠2→p≠11→F p=F (p+1)) →
    (∀ w : ℕ→ℕ, (∀ h∈(n.factorization 11 / 2).divisors.erase 1,
      (∃ p k : ℕ, p.Prime∧p^(k+1)∣h∧3^(w h)+1≤20*p^k) ∨
      w h=1∨∃ q : ℕ, w h=q.log2+1 ∧
        ((q.Prime ∧
          ((∃ i : ℕ, h=q^(i+1)∨∃ p j : ℕ, p.Prime∧p<q∧h=q^(i+1)*p^(j+1)) ∨
           (∃ e : ℕ, 1<e∧h=e*q∧2*e∣q-1) ∨
           (∀ p : ℕ, p.Prime→p∣h→q≤p))) ∨
         ∃ p e k : ℕ, p.Prime∧¬p∣e∧h=e*p^(k+1)∧q=p / e.totient)) →
      (F (2^padicValNat 2 n+1)).factorization 2+6 +
        ∑ h∈(n.factorization 11 / 2).divisors.erase 1, w h≤padicValNat 2 n) →
    (let digits : ℕ→ℤ→ℕ := Nat.rec (motive := fun _ => ℤ→ℕ)
        (fun _ => 0) (fun _ prev x => ((x+5)%11-5).natAbs+prev ((x+5)/11))
     let test (k x c : ℕ) : Prop :=
       c=0∨3^(c-1)<digits k x ∨
       (Odd x∧¬ 11∣x∧3^(c-1)<1+2 *
         min (digits k (((x:ℤ)-1)/2)) (digits k (((x:ℤ)+1)/2))) ∨
       (x.Prime∧x≠2∧x≠11∧3^(c-1)<3*digits k (((x:ℤ)+1)/2))
     ∀ (s : Finset ℕ) (x k c : ℕ→ℕ) (r : ℕ),
      r*∏ u∈s, x u=(2^padicValNat 2 n+1)*(1+11^n.factorization 11) →
      (∀ u∈s, test (k u) (x u) (c u)) →
      (F r).factorization 2+∑ u∈s, c u≤padicValNat 2 n+1) →
    (∃ S : ℕ→Finset ℕ,
      S 1={0}∧S 2={0}∧S 11={1} ∧
      (∀ x y : ℕ, 0<x→0<y→S (x*y)=Finset.image₂ (·+·) (S x) (S y)) ∧
      (∀ p : ℕ, p.Prime→p≠2→p≠11→S p=insert 0 (S (p+1))) ∧
      (∀ x : ℕ, 0<x→(0∈S x ↔ ¬11∣x)) ∧
      ∀ e : ℕ, 11^e+1∣11^n.factorization 11+1 →
        let X := (11^e+1)/2
        let d := (F X).factorization 2
        (F (2^padicValNat 2 n+1)).factorization 2+d≤padicValNat 2 n ∧
        (∀ t : ℕ, 0<t→t≤e→∃ u∈S X, u<t ∧
          11^t≤1+2*3^d*11^u∧2*(t-u)≤d) ∧
        2*e≤d*(S X).card) →
    padicValNat 2 n≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro estimate bound
  obtain ⟨A,hA⟩ := bound
  refine ⟨A,?_⟩
  intro n hn hu h6 hb ha ht hs h7 h13 F f2 f11 rule prices cuts
  exact hA n hn hu h6 hb ha ht hs h7 h13 F f2 f11 rule prices cuts
    (estimate n hn hu F f2 f11 rule)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
