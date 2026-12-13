import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
Group the binary shift into its two oriented primitive factors at each
order. For each nonempty factor a table on residues modulo 8 and 5
bounds the binary valuation of its image under F. Another table in the
proof tracks the smaller primes in the shifts. This gives explicit
costs in the half-exponent alone. In particular, a layer with exactly
two distinct primes both 3 mod 4 costs at least 16, and at least 18
when squarefree. The conclusion also holds for all prime powers.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset Zsqrtd
open scoped Pointwise Classical

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    let a := padicValNat 2 n
    a%4=2 → a%20≠10 → ¬13∣n →
    ∀ F : ℕ →* ℕ, F 2 = 2 → F 11 = 11 →
    (∀ p : ℕ, p.Prime → p≠2 → p≠11 → F p=F (p+1)) →
   let m:=a/2
   let D:=m.divisors.erase 1
   let J (d:ℕ):Prop:=∃ x p q:ℕ,d=x*p*q∧p.Prime∧q.Prime∧p≠q∧p%4=3∧q%4=3∧
     (∀ r:ℕ,r.Prime → r ∣ x → r=p∨r=q)
   let M (s:Bool) (r:ℕ):ℕ:=
     if s then if r=1 then 2 else if r=2 then 5 else if r=3 then 6 else 8
     else if r=1 then 5 else if r=2 then 7 else if r=3 then 4 else 10
   let C (d:ℕ):ℕ:=
     if d.primeFactors.card=1 then
       let p:=d.minFac
       let x:=d/p%4
       M true (d%4*x^3%5)+M (if Squarefree d then false else true) (p*x*(d%4)^3%5)
     else if J d then (if Squarefree d then 18 else 16)
     else if Squarefree d then 7 else 4
   let Y (s:Bool):ℕ:=
     let z : GaussianInt := if s then ⟨1,1⟩ else ⟨-1,-1⟩
     (z^m-1).norm.natAbs
   let U (s:Bool) (d:ℕ) := ∏ p∈(Y s).primeFactors with orderOf (-4:ZMod p)=d,p
   let L (x:ℕ):=M (decide (x%8=1)) (x%5)
   let B (d:ℕ):=L (U true d)+L (U false d)
   (∀ d∈D, C d ≤ B d) ∧
   3 + ∑ d∈D, B d ≤ (F (2^a+1)).factorization 2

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
 (let d:=a-(F (2^a+1)).factorization 2
  let v (p:ℕ):=((p+1)/2).factorization 11
  let P:=n.primeFactors.filter fun p=>p+1=2*121^(v p/2)
  ∀ E⊆P,(2*b)^3≤(d*(∑ p∈E,({0,v p}:Finset ℕ)).card)^3*3^(d+(P\E).card))→
 (let N:=(n.primeFactors.erase 2).card
  b*Real.log 11*(8/5-1)≤352*Real.log (32*N^2*(2^a+1)^2:ℕ)*((8/5)^N-1))→
 (let m:=a/2
  let J (d:ℕ):Prop:=∃ x p q:ℕ,d=x*p*q∧p.Prime∧q.Prime∧p≠q∧p%4=3∧q%4=3∧
    (∀ r:ℕ,r.Prime → r ∣ x → r=p∨r=q)
  let M (s:Bool) (r:ℕ):ℕ:=
    if s then if r=1 then 2 else if r=2 then 5 else if r=3 then 6 else 8
    else if r=1 then 5 else if r=2 then 7 else if r=3 then 4 else 10
  let C (d:ℕ):ℕ:=
    if d.primeFactors.card=1 then
      let p:=d.minFac
      let x:=d/p%4
      M true (d%4*x^3%5)+M (if Squarefree d then false else true) (p*x*(d%4)^3%5)
    else if J d then (if Squarefree d then 18 else 16)
    else if Squarefree d then 7 else 4
  let W (d:ℕ):ℕ:=
    if J d then 4 else
    if (∃ x p:ℕ,d=x*p∧p.Prime∧(∀ r:ℕ,r.Prime → r ∣ x → r=p)∧
      (p%20=9∨(p%20=7∧x%4=1)∨(p%20=3∧x%4=3))) then 3 else 2
  let D:=m.divisors.erase 1
  let P:=(4^m+1:ℕ).primeFactors.erase 5
  (∀ d∈D,W d≤(P.filter fun p=>orderOf (-4:ZMod p)=d).card)∧
  (∑ d∈D,W d)≤P.card∧
  P.card≤(n.primeFactors.filter fun p=>p≠2∧p≠11∧¬p∣(2^a+1)*(11^b+1)).card∧
  3+∑ d∈D,C d≤(F (2^a+1)).factorization 2)→
    a≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro estimate bound
  obtain ⟨A,hA⟩ := bound
  refine ⟨A,?_⟩
  intro n hn hu a b h6 hb ha ht hs h7 h13 F f2 f11 rule prices _cuts sums height counts
  refine hA n hn hu h6 hb ha ht hs h7 h13 F f2 f11 rule prices sums height ?_
  obtain ⟨each,total⟩ := estimate n hn hu ha ht h13 F f2 f11 rule
  exact ⟨counts.1,counts.2.1,counts.2.2,(Nat.add_le_add (le_refl 3) (sum_le_sum each)).trans total⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
