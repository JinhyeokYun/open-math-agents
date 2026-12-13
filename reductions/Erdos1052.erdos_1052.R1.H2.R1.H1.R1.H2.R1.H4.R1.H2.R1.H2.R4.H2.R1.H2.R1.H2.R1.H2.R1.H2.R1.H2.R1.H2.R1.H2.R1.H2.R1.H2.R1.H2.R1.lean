import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
Write b/2 = U V, with all prime factors of U less than all those
of V. Assign a minimum-prime price to p^r e for p in U and e dividing
V. Then assign a totient price to p^r e for p in V and e dividing U.
These are two separate applications of the same budget. Multiplication
over e keeps the cost of a given prime power in every such layer.
The conclusion holds for all ordered splits at once, with no
squarefreeness or regularity condition on b/2.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset
open scoped Pointwise Classical

def H1 : Prop :=
  ∀ m T : ℕ, 0 < m →
  (∀ w : ℕ→ℕ, (∀ h ∈ m.divisors.erase 1,
      w h=1 ∨
      (∃ p:ℕ, p.Prime ∧ (∀ q:ℕ, q.Prime→q∣h→p≤q) ∧ w h=p.log2+1) ∨
      (∃ p e k:ℕ,p.Prime∧¬p∣e∧h=e*p^(k+1)∧w h=(p/e.totient).log2+1)) →
    (∑ h∈m.divisors.erase 1,w h)≤T) →
  ∀ U V:ℕ,m=U*V→(∀ p∈U.primeFactors,∀ q∈V.primeFactors,p<q)→
  let D:=U.divisors.card
  let H:=V.divisors.card
  let K:=∑ p∈V.primeFactors,V.factorization p
  U^H≤2^T∧V^(2*D)≤2^(2*T)*U^(K*D)∧m^(2*D*H)≤2^((2*H+D*(2+K))*T)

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
  let P:=(4^m+1:ℕ).primeFactors.erase 5
  P.card≤(n.primeFactors.filter fun p=>p≠2∧p≠11∧¬p∣(2^a+1)*(11^b+1)).card∧
  3+∑ d∈m.divisors.erase 1,C d≤(F (2^a+1)).factorization 2)→
 (let m:=b/2
  let T:=a-(F (2^a+1)).factorization 2-6
  ∀ U V:ℕ,m=U*V→(∀ p∈U.primeFactors,∀ q∈V.primeFactors,p<q)→
  let D:=U.divisors.card
  let H:=V.divisors.card
  let K:=∑ p∈V.primeFactors,V.factorization p
  U^H≤2^T∧V^(2*D)≤2^(2*T)*U^(K*D)∧m^(2*D*H)≤2^((2*H+D*(2+K))*T))→
 a≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro splitBound bound
  obtain ⟨A,hA⟩ := bound
  refine ⟨A,?_⟩
  intro n hn hu a b h6 hb ha ht hs h7 h13 F f2 f11 rule prices sums height counts
  refine hA n hn hu h6 hb ha ht hs h7 h13 F f2 f11 rule prices sums height
    ⟨counts.2.2.1,counts.2.2.2⟩ ?_
  apply splitBound (b/2) (a-(F (2^a+1)).factorization 2-6) (by omega)
  intro w hw
  have hprice := prices w (by
    intro h hm
    rcases hw h hm with one | ⟨p,hp,minp,eq⟩ | ⟨p,e,k,hp,ne,fac,eq⟩
    · exact Or.inr (Or.inl one)
    · exact Or.inr (Or.inr ⟨p,eq,Or.inl ⟨hp,Or.inr (Or.inr minp)⟩⟩)
    · exact Or.inr (Or.inr ⟨p/e.totient,eq,Or.inr ⟨p,e,k,hp,ne,fac,rfl⟩⟩))
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
