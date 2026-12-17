import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H2_R2_H2_R1

/-!
# A common center for sums of signed changes of path lengths

A single block need not supply two paths with the desired length gap.
It suffices that the gap be a sum of four differences of pairs of lengths.
H1 selects k blocks and a common center j before any of the signed changes
are specified. Every sum of independent changes on those blocks can then
be realized relative to j by one choice from each of the original menus.
The three successive counting tests are explicit in H1.

If the other blocks already give r+d*[0,L], and the chosen blocks offer
signed changes d*v with T ≤ v ≤ L+1, this extends to
j+r+d*[-k*T,L+k*T]. In particular, L=0, T=1 and d=2 require no odd
pivot and no pre-existing nontrivial progression. H2 is the open case
where every such progression misses all powers of two of exponent ≥ 2
after adding the fixed connecting length.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R2_H2_R1_H2_R1
open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (ι τ : Type) [DecidableEq ι] [Fintype τ] [Nonempty τ]
      (s : Finset ι) (g : ι → τ → ℤ) (k B e : ℕ),
    Fintype.card τ = 2 ^ e →
    (∀ i ∈ s, ∀ z, -(B:ℤ) ≤ g i z ∧ g i z ≤ B) →
    let q := Fintype.card τ
    let M := fun n a h r : ℕ => (2*(n*h)+1)*(2^r*(2*a-1)^n) < (2*a)^n
    let fourDiff := fun (f : τ → ℤ) (z : ℤ) =>
      ∃ a b c d e f' h j, f a - f b + (f c - f d) + (f e - f f') + (f h - f j) = z
    ∀ a b : ℕ, M s.card q B a → M a (q*q) (B+B) b → M b (q*q*(q*q)) (B+B+(B+B)) k →
    ∃ t ⊆ s, t.card = k ∧ ∃ j : ℤ,
      (∃ x : ι → τ, (∑ i ∈ s, g i (x i)) = j) ∧
      (∀ z : ι → ℤ, (∀ i ∈ t, fourDiff (g i) (z i)) →
        ∃ x : ι → τ, (∑ i ∈ s, g i (x i)) = j + ∑ i ∈ t, z i) ∧
      ∀ (d L T : ℤ) (v : ι → ℤ), 0 ≤ L → 0 ≤ T →
        (∀ i ∈ t, T ≤ v i ∧ v i ≤ L + 1 ∧ fourDiff (g i) (d * v i)) →
        ∀ u : ℤ, -(k:ℤ)*T ≤ u → u ≤ L + (k:ℤ)*T →
        ∃ q : ℤ, 0 ≤ q ∧ q ≤ L ∧ ∃ x : ι → τ, (∑ i ∈ s, g i (x i)) = j + d * (u - q)

def H2 : Prop :=
  ∀ t : ℕ, 0 < t → ∀ (m : Fin t → ℕ) (F : ∀ i, SimpleGraph (Fin (m i)))
  [∀ i, DecidableRel (F i).Adj] (a b : ∀ i, Fin (m i)),
  (∀ i, (F i).Connected ∧ (∀ ⦃u v⦄, (F i).Adj u v → ¬(F i).IsBridge s(u,v)) ∧
    a i ≠ b i ∧ (F i).degree (a i) = 2 ∧ (F i).degree (b i) = 2 ∧
    ∀ v, v ≠ a i → v ≠ b i → (F i).degree v = 3) →
  ¬(∃ (i : Fin t) (k : ℕ) (v : Fin (m i)) (c : (F i).Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k) →
  let P := fun i n => ∃ p : (F i).Walk (a i) (b i), p.IsPath ∧ p.length = n
  (∀ q j, Odd q → q ≤ t+1 → j < q → ∃ l : Fin t → ℕ, (∀ i, P i (l i)) ∧ (1+t+∑ i, l i)%q = j) →
  (∀ (l u : Fin t → ℕ) (S T : Finset (Fin t)) i (k h p w : ℕ) (A B C D : Fin t → ℕ),
    (∀ j, P j (l j)) → (∀ j, P j (u j)) → (∀ j, l j ≤ u j) →
    i ∉ S → Disjoint (insert i S) T → insert i S ∪ T = univ →
    (∀ j ∈ S, P j (A j) ∧ P j (B j) ∧ P j (C j) ∧ P j (D j) ∧ A j+B j+2=C j+D j) →
    (∀ j ∈ S, A j ≤ h ∧ C j ≤ h) → (∀ j ∈ S, ∀ v, P j v → l j ≤ v ∧ v ≤ u j) →
    ((S.card*h+1)*(2^k*3^S.card)<4^S.card ∨ (0<k ∧ S.card=12*k ∧ h=k)) →
    P i p → P i (p+w) → w%2=1 → w≤2*k →
    (∀ j ∈ T, w+(u j-l j)≤2*k+1+∑ r ∈ T with u r-l r<u j-l j, (u r-l r)) →
    ∀ e : ℕ, 2≤e → 1+t≤2^e → 1+t+(∑ j ∈ S, u j)+p+w+(∑ j ∈ T, l j)≤2^e+2*k →
    1+t+(∑ j ∈ S, l j)+p+2*k+(∑ j ∈ T, u j)<2^e) →
  (∀ (k B e a b : ℕ) (s : Finset (Fin t)) (g : Fin t → Fin (2^e) → ℕ),
    let M := fun n q h r : ℕ => (2*(n*h)+1)*(2^r*(2*q-1)^n)<(2*q)^n
    let q : ℕ := 2^e
    (∀ i ∈ s, ∀ x, P i (g i x) ∧ g i x ≤ B) →
    M s.card q B a → M a (q*q) (B+B) b → M b (q*q*(q*q)) (B+B+(B+B)) k →
    ∃ y ⊆ s, y.card=k ∧ ∃ x : Fin t → Fin q, ∀ z : Fin t → ℤ,
      (∀ i ∈ y, let f := fun p => (g i p:ℤ); ∃ a b c d e f' h j, f a-f b+(f c-f d)+(f e-f f')+(f h-f j)=z i) →
      ∀ l : Fin t → ℕ, (∀ i, P i (l i)) → ∀ r : ℕ, 2≤r →
      (1:ℤ)+t+(∑ i ∈ s, (g i (x i):ℤ))+(∑ i ∈ y,z i)+(∑ i ∈ sᶜ,(l i:ℤ))≠2^r) →
  ∃ k : ℕ, ∃ l : Fin t → ℕ, (∀ i, P i (l i)) ∧ 2≤k ∧ 1+t+∑ i, l i = 2^k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R2_H2_R1.H2 := by
  intro fill rest t ht m F dF a b shape avoid residues prior
  classical
  by_contra impossible
  let P := fun i n => ∃ p : (F i).Walk (a i) (b i), p.IsPath ∧ p.length = n
  have realize (l : Fin t → ℕ) (hl : ∀ i, P i (l i)) (k : ℕ) (hk : 2 ≤ k)
      (eq : 1 + t + ∑ i, l i = 2 ^ k) : False := by
    choose p hp hh using hl
    apply impossible
    refine ⟨k,p,hp,hk,?_⟩
    simpa only [hh] using eq
  have residues' : ∀ q j : ℕ, Odd q → q ≤ t+1 → j < q →
      ∃ l : Fin t → ℕ, (∀ i, P i (l i)) ∧ (1+t+∑ i, l i)%q = j := by
    intro q j hq hq' hj
    obtain ⟨p,hp,hm⟩ := residues q j hq hq' hj
    exact ⟨fun i => (p i).length, fun i => ⟨p i,hp i,rfl⟩,hm⟩
  apply Exists.elim (@rest t ht m F dF a b shape avoid residues' prior ?_)
  · rintro k ⟨l,hl,hk,he⟩
    exact realize l hl k hk he
  intro k B e c d s g M q options hc hd he
  let f := fun i x => (g i x:ℤ)
  have bound : ∀ i ∈ s, ∀ z, -(B:ℤ) ≤ f i z ∧ f i z ≤ B := by
    intro i hi z
    have := (options i hi z).2
    unfold f
    omega
  have cap := fill (Fin t) (Fin (2^e)) s f k B e (Fintype.card_fin _) bound
  rw [Fintype.card_fin] at cap
  obtain ⟨y,hy,hk,j,⟨x,hx⟩,free,_⟩ := cap c d hc hd he
  refine ⟨y,hy,hk,x,?_⟩
  intro z hz l hl r hr heq
  obtain ⟨w,hw⟩ := free z hz
  let u := fun i => if i ∈ s then g i (w i) else l i
  have hu : ∀ i, P i (u i) := by
    intro i
    unfold u
    split
    · next hi => exact (options i hi _).1
    · exact hl i
  refine realize u hu r hr ?_
  apply Int.ofNat_inj.mp
  push_cast
  have ins : (∑ i ∈ s, (u i:ℤ)) = j + ∑ i ∈ y, z i := by
    rw [← hw]
    exact sum_congr rfl fun i hi => congrArg Nat.cast (if_pos hi)
  have ext : (∑ i ∈ sᶜ, (u i:ℤ)) = ∑ i ∈ sᶜ, (l i:ℤ) :=
    sum_congr rfl fun i hi => congrArg Nat.cast (if_neg (mem_compl.mp hi))
  change (1:ℤ)+t+(∑ i ∈ s, f i (x i))+(∑ i ∈ y, z i)+(∑ i ∈ sᶜ,(l i:ℤ))=2^r at heq
  rw [← sum_add_sum_compl s, ins, ext, ← heq, hx]
  ring

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R2_H2_R1_H2_R1
