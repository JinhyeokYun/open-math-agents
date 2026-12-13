import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
A single cleared branch must carry the seed charge and every
other root in its denominator. Each subproduct may have 2^m
signed terms, using subsets of the same m binary scales.
H2 retains the earlier restrictions on the path problem.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset Classical

def H1 : Prop :=
  ∀ l m k B g : ℕ, l.Prime → 0 < g →
  2 * ((8 * (m+1))^m * g) ≤ l → (k*k+2)*((k*k+1)*(B*B)) < 2^g →
  ∀ (w : Fin m → ℕ) (R : Finset ℕ) (b : ℕ → ℕ),
  let S := fun x : ℕ => ∃ (c : Fin k → ℤ) (U : Fin k → Finset (Fin m)),
    (∀ j, |c j| ≤ (B:ℤ)) ∧ (x:ℤ) = ∑ j, c j * 2^(∑ i ∈ U j, w i)
  2^(8*l)+1 = 257*(∏ z ∈ R, z) → S 257 →
  (∀ T ⊆ R, S (∏ z ∈ T, b z*z)) →
  ∃ z ∈ R, 257*(∏ y ∈ R.erase z, y) ∣ b z

def H2 : Prop :=
  (∀ l i k B g:ℕ,0< l→1≤ i→ i≤7→
  let t:=8*l-i
  let a:ℕ:=257-2^(8-i)
  0< g→2*(8^(k+k)*g)≤ t→(k*k+2)*((k*k+1)*((257*B)^2*a)*a)<2^g→
  let S:= fun x:ℤ=>∃ (c:Fin k→ℤ) (u:Fin k→ℕ),
    (∀ j,|c j|≤(B:ℤ))∧(∀ j,u j< t)∧x=∑ j,c j*2^(u j)
  ∀ r x y:ℤ,257*r=2^t+(a:ℕ)→ S x→ S y→ r∣ x*y→ r∣ x∨ r∣ y)→
  ∀ E:ℕ,∃ K W:ℕ,∀ X:ℕ,∃ L:ℕ,∀ n l:ℕ,Erdos1052.IsUnitaryPerfect n→
  (∀ p,p.Prime∧p≠2∧p^2∣ n↔p=257)→
  padicValNat 2 n%16=8→ Even (n.factorization 257)→
  n.factorization 257≤ E→ l.Prime→ l∣ padicValNat 2 n/8→ L< l→
  (∀ k B:ℕ,2*(8^(k+k)*((k*k+2)*((k*k+1)*(B*B))+1))≤ l→
  let m:=(2:ℤ)^(8*l)+1
  let short:= fun x:ℤ=>∃ (c:Fin k→ℤ) (u:Fin k→ℕ),
    (∀ i,|c i|≤(B:ℤ))∧x=∑ i,c i*2^(u i)
  ∀ x y:ℤ,short x→ short y→ m∣ x*y→ m∣ x∨ m∣ y)→
  let P:=(n.primeFactors.erase 2).erase 257
  let R:= P.filter fun z=>z∣2^(8*l)+1
  (∀ m k B g:ℕ,0< g→
  2*((8*(m+1))^m*g)≤ l→(k*k+2)*((k*k+1)*(B*B))<2^g→
  ∀ (w:Fin m→ℕ) (b:ℕ→ℕ),
  let S:= fun x:ℕ=>∃ (c:Fin k→ℤ) (U:Fin k→ Finset (Fin m)),
    (∀ j,|c j|≤(B:ℤ))∧(x:ℤ)=∑ j,c j*2^(∑ i∈U j,w i)
  2^(8*l)+1=257*(∏ z∈R,z)→ S 257→
  (∀ T⊆R,S (∏ z∈T,b z*z))→
  ∃ z∈R,257*(∏ y∈R.erase z,y)∣ b z)→
  (2≤ R.card→∀ a b k u h W:ℕ→ℕ,
    (∀ z∈R,0< a z∧a z≤ b z∧b z≤ k z∧b z+k z≤2^h z∧
      b z*z= a z+2^u z*k z∧0< W z∧W z<16*l∧b z∣2^W z-1)→
    8*l≤(9+∑ z∈R,h z)*2^R.card)→
  let F:=(2^(8*l)+1)/257
  let T:= P.filter fun p=>∃ r∈P,r∣ F∧
    Relation.ReflTransGen (fun x y=>x∈P∧y∈P∧y∣ x+1) r p
  let U:= T.filter fun q=>q≤ X∧∃ v:ℕ,5≤ v∧
    (q+1=2^v∨∃ p∈T,q+1=2^v*p∧(p+1).factorization 2< v)
  let O:= fun q:ℕ=>q%24=7∧¬ 257∣ q+1∧Odd ((q+1).factorization 2)
  let G:= T.filter fun q=>O q∧∃ p∈T,q∣ p+1∧
    (¬ p∣ F∨∃ z∈T,z≠q∧O z∧z∣ p+1)
  ∃ J⊆T,(∀ M Y:ℕ,let Q:= J.filter fun q=>M< q∧q≤ Y
    Q=∅∨∃ (N:ℕ) (p v:ℕ→ℕ),Q=(range (N+1)).image p∧StrictMono p∧
      ∀ i< N,p (i+1)+1=2^(v i)*p i∧1≤ v i)∧
  ∃ (c:ℕ→ Fin K) (f:Fin K→ Fin K) (A B:Fin K→ℕ),
  let R:= U \ J
  ((R.filter fun q=>¬ ∃ p∈R,p< q∧c q= f (c p)∧
    q+B (c p)=2^(A (c p))*p∧2^(A (c p))≤ q) ∩ G).card≤ W

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro owner sufficient shift E
  obtain ⟨K,W,g⟩ := sufficient shift E
  refine ⟨K,W,?_⟩
  intro X
  obtain ⟨L,f⟩ := g X
  refine ⟨L,?_⟩
  intro n l hn hs ha he hE pl div big prior
  refine f n l hn hs ha he hE pl div big prior ?_
  intro m k B g pg bd sz w b
  exact owner l m k B g pl pg bd sz w _ b

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
