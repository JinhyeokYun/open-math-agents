import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
For every nontrivial divisor d of the binary half-exponent, use two
disjoint Gaussian factors of 4^m+1 and recover their primitive parts
from the physical squarefree product. A forbidden residue modulo five
forces a third prime at certain prime powers and a fourth at products
of two powers of distinct primes each 3 modulo 4. Each prime charged
here also consumes a separate ordinary prime outside both initial shifts.
The valuation bound in H2 may assume these restrictions simultaneously.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset
open scoped Pointwise Classical

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    let a := padicValNat 2 n
    a%4=2 → a%20≠10 → ¬13∣n →
    let m:=a/2
    let W (d:ℕ):ℕ:=
      if (∃ x p q:ℕ,d=x*p*q∧p.Prime∧q.Prime∧p≠q∧p%4=3∧q%4=3∧
        (∀ r:ℕ,r.Prime → r ∣ x → r=p∨r=q)) then 4 else
      if (∃ x p:ℕ,d=x*p∧p.Prime∧(∀ r:ℕ,r.Prime → r ∣ x → r=p)∧
        (p%20=9∨(p%20=7∧x%4=1)∨(p%20=3∧x%4=3))) then 3 else 2
    let D:=m.divisors.erase 1
    let P:=(4^m+1:ℕ).primeFactors.erase 5
    (∀ d∈D,W d≤(P.filter fun p=>orderOf (-4:ZMod p)=d).card)∧
    (∑ d∈D,W d)≤P.card∧
    P.card≤(n.primeFactors.filter fun p=>p≠2∧p≠11∧¬p∣(2^a+1)*(11^n.factorization 11+1)).card

def H2 : Prop :=
∃ A:ℕ, ∀ n:ℕ, Erdos1052.IsUnitaryPerfect n→
 (∀ p, p.Prime∧p≠2∧p^2∣n↔p=11)→
  let a:=padicValNat 2 n
  let b:=n.factorization 11
  6≤b→b%4=2→
  a%4=2→a%20≠10→
  a%28≠14→7∣n→¬ 13∣n→
  ∀ F:ℕ→* ℕ, F 2=2→F 11=11→
 (∀ p:ℕ, p.Prime→p≠2→p≠11→F p=F (p+1))→
 (∀ w:ℕ→ℕ, (∀ h∈(b/2).divisors.erase 1,
   (∃ p k:ℕ, p.Prime∧p^(k+1)∣h∧3^(w h)+1≤20*p^k)∨
    w h=1∨∃ q:ℕ, w h=q.log2+1∧
      ((q.Prime∧
        ((∃ i:ℕ, h=q^(i+1)∨∃ p j:ℕ, p.Prime∧p<q∧h=q^(i+1)*p^(j+1))∨
        (∃ e:ℕ, 1<e∧h=e*q∧2*e∣q-1)∨
        (∀ p:ℕ, p.Prime→p∣h→q≤p)))∨
       ∃ p e k:ℕ, p.Prime∧¬p∣e∧h=e*p^(k+1)∧q=p/e.totient))→
    (F (2^a+1)).factorization 2+6 +
      ∑ h∈(b/2).divisors.erase 1, w h≤a)→
  (let T:ℕ→ℤ→ℕ:= Nat.rec (motive:= fun _=> ℤ→ℕ)
      (fun _=> 0) (fun _ prev x=> ((x+5)%11-5).natAbs+prev ((x+5)/11))
   let C (k x c:ℕ):Prop:=
     c=0∨3^(c-1)<T k x∨
     (Odd x∧¬ 11∣x∧3^(c-1)<1+2 *
       min (T k (((x:ℤ)-1)/2)) (T k (((x:ℤ)+1)/2)))∨
     (x.Prime∧x≠2∧x≠11∧3^(c-1)<3*T k (((x:ℤ)+1)/2))
   ∀ (s:Finset ℕ) (x k c:ℕ→ℕ) (r:ℕ),
    r*∏ u∈s, x u=(2^a+1)*(1+11^b)→
   (∀ u∈s, C (k u) (x u) (c u))→
    (F r).factorization 2+∑ u∈s, c u≤a+1)→
  (let d:=a-(F (2^a+1)).factorization 2
   let v (p:ℕ):=((p+1)/2).factorization 11
   let P:=n.primeFactors.filter fun p=>p+1=2*121^(v p/2)
   ∀ E⊆P,(2*b)^3≤(d*(∑ p∈E,({0,v p}:Finset ℕ)).card)^3*3^(d+(P\E).card))→
  (let N:=(n.primeFactors.erase 2).card
   b*Real.log 11*(8/5-1)≤352*Real.log (32*N^2*(2^a+1)^2:ℕ)*((8/5)^N-1))→
  (let m:=a/2
   let W (d:ℕ):ℕ:=
     if (∃ x p q:ℕ,d=x*p*q∧p.Prime∧q.Prime∧p≠q∧p%4=3∧q%4=3∧
       (∀ r:ℕ,r.Prime → r ∣ x → r=p∨r=q)) then 4 else
     if (∃ x p:ℕ,d=x*p∧p.Prime∧(∀ r:ℕ,r.Prime → r ∣ x → r=p)∧
       (p%20=9∨(p%20=7∧x%4=1)∨(p%20=3∧x%4=3))) then 3 else 2
   let D:=m.divisors.erase 1
   let P:=(4^m+1:ℕ).primeFactors.erase 5
   (∀ d∈D,W d≤(P.filter fun p=>orderOf (-4:ZMod p)=d).card)∧
   (∑ d∈D,W d)≤P.card∧
   P.card≤(n.primeFactors.filter fun p=>p≠2∧p≠11∧¬p∣(2^a+1)*(11^b+1)).card)→
    a≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro estimate bound
  obtain ⟨A,hA⟩ := bound
  refine ⟨A,?_⟩
  intro n hn hu a b h6 hb ha ht hs h7 h13 F f2 f11 rule prices cuts _gap sums height
  exact hA n hn hu h6 hb ha ht hs h7 h13 F f2 f11 rule prices cuts sums height
    (estimate n hn hu ha ht h13)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
