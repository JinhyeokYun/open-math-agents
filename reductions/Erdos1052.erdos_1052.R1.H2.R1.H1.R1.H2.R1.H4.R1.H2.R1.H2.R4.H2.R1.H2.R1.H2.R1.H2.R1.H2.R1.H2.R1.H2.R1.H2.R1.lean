import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
An unconditional upper bound on the actual exponent b at eleven using
all sorted odd prime powers. If N counts those components, the new growth
rate is (8/5)^N. This holds for arbitrary arrangements of pure leaves,
without requiring their subset sums to collide.

The key inputs are two distinct integer combinations of neighboring
defects. Applying both at once controls the growth over two consecutive
high rows. Low rows can be grouped with at most two initial high rows
to obtain the same uniform rate. The extra multiplier of the reduced
denominators is exactly one when 11 is the only repeated odd prime.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset
open scoped Pointwise

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    let a := n.factorization 2
    let b := n.factorization 11
    let N := (n.primeFactors.erase 2).card
    (b * Real.log 11) * (8/5-1) ≤
      352 * Real.log (32*N^2*(2^a+1)^2 : ℕ) * ((8/5)^N-1)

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
    (let digits:ℕ→ℤ→ℕ:= Nat.rec (motive:= fun _=> ℤ→ℕ)
        (fun _=> 0) (fun _ prev x=> ((x+5)%11-5).natAbs+prev ((x+5)/11))
     let test (k x c:ℕ):Prop:=
       c=0∨3^(c-1)<digits k x∨
       (Odd x∧¬ 11∣x∧3^(c-1)<1+2 *
         min (digits k (((x:ℤ)-1)/2)) (digits k (((x:ℤ)+1)/2)))∨
       (x.Prime∧x≠2∧x≠11∧3^(c-1)<3*digits k (((x:ℤ)+1)/2))
     ∀ (s:Finset ℕ) (x k c:ℕ→ℕ) (r:ℕ),
      r*∏ u∈s, x u=(2^a+1)*(1+11^b)→
     (∀ u∈s, test (k u) (x u) (c u))→
      (F r).factorization 2+∑ u∈s, c u≤a+1)→
   (∃ S:ℕ→Finset ℕ,
      S 1={0}∧S 2={0}∧S 11={1}∧
     (∀ x y:ℕ, 0<x→0<y→S (x*y)=S x+S y)∧
     (∀ p:ℕ, p.Prime→p≠2→p≠11→S p=insert 0 (S (p+1)))∧
     (∀ x:ℕ, 0<x→(0∈S x↔¬11∣x))∧
      ∀ e:ℕ, 11^e+1∣11^b+1→
        let X:= (11^e+1)/2
        let d:= (F X).factorization 2
        (F (2^a+1)).factorization 2+d≤a∧
       (∀ t:ℕ, 0<t→t≤e→∃ u∈S X, u<t∧
          11^t≤1+2*3^d*11^u∧2*(t-u)≤d)∧
        2*e≤d*(S X).card)→
    (let d:=a-(F (2^a+1)).factorization 2
     let v (p:ℕ):=((p+1)/2).factorization 11
     let P:=n.primeFactors.filter fun p=>p+1=2*121^(v p/2)
     ∀ E⊆P,(2*b)^3≤(d*(∑ p∈E,({0,v p}:Finset ℕ)).card)^3*3^(d+(P\E).card))→
    (let N:=(n.primeFactors.erase 2).card
     b*Real.log 11*(8/5-1)≤352*Real.log (32*N^2*(2^a+1)^2:ℕ)*((8/5)^N-1))→
    a≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro estimate bound
  obtain ⟨A,hA⟩ := bound
  refine ⟨A,?_⟩
  intro n hn hu a b h6 hb ha ht hs h7 h13 F f2 f11 rule prices cuts gap sums
  refine hA n hn hu h6 hb ha ht hs h7 h13 F f2 f11 rule prices cuts gap sums ?_
  have h := estimate n hn hu
  rw [Nat.factorization_def n Nat.prime_two] at h
  exact h

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
