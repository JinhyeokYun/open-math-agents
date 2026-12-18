import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1

/-!
# An obstruction to short moves for a family of cycle lengths

Let S be any subfamily of bases where b certifies lengths b+h*j+∑g_i,
for 0≤j≤N. Membership can impose extra geometric conditions.
Each independent position has a zero choice and a signed four-term
contrast of two. These need not be literal choices of length two.
When h>0 and there are at least h-1 positions, all even lengths in
[b+B,b+h*N-B] are certified, B being the sum of the absolute bounds.

In a counterexample, above any power p reached by the upper endpoint
there must then be a lower or equal state within S entirely stalled against
all positive even translations of size at most h*N-2B+2-(B mod 2) downwards.
The obstruction concerns the whole family, including its possibly
odd alternatives. It requires no knowledge of a maximizing cycle
and h need not be a power of two. The graph problem H2 is left open.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R4
open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (n h : ℕ) (g : Fin n → Fin 5 → ℤ) (w : Fin n → ℤ),
  0 < h → h ≤ n + 1 →
  (∀ i, g i 0 = 0 ∧ (∀ t, -(w i) ≤ g i t ∧ g i t ≤ w i) ∧
    ∃ a b c d, g i a - g i b + (g i c - g i d) = 2) →
  let B := ∑ i, w i
  ∀ (N : ℤ) (z : ℤ), 2 ∣ z → B ≤ z → z ≤ (h:ℤ)*N - B →
  ∃ (j : ℤ) (x : Fin n → Fin 5), 0 ≤ j ∧ j ≤ N ∧ z = (h:ℤ)*j + ∑ i, g i (x i)

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
  G.Connected → (∀ v, G.degree v = 3) →
  (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a,b)) →
  let L := fun u : ℤ => ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (c.length:ℤ) = u
  (∀ (n h : ℕ) (g : Fin n → Fin 5 → ℤ) (w : Fin n → ℤ),
    0 < h → h ≤ n + 1 →
    (∀ i, g i 0 = 0 ∧ (∀ t, -(w i) ≤ g i t ∧ g i t ≤ w i) ∧
      ∃ a b c d, g i a - g i b + (g i c - g i d) = 2) →
    let B := ∑ i, w i
    ∀ (N b : ℤ) (k : ℕ) (S : ℤ → Prop),
    (∀ a, S a → ∀ (j : ℤ) (x : Fin n → Fin 5),
      0 ≤ j → j ≤ N → L (a + (h:ℤ)*j + ∑ i, g i (x i))) →
    2 ≤ k → 2 ∣ b → 2 * B ≤ (h:ℤ)*N → (2:ℤ)^k ≤ b + (h:ℤ)*N - B → S b →
    ∃ a : ℤ, 2 ∣ a ∧ a ≤ b ∧ (2:ℤ)^k < a+B ∧ S a ∧
      ∀ t : ℤ, 0 < t → 2 ∣ t → t ≤ (h:ℤ)*N - 2*B + 2 - B%2 → ¬ S (a-t)) →
  ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1.H1 := by
  intro fill rest V G f d conn cubic bridgeless
  classical
  by_contra no
  apply no
  apply rest V G conn cubic bridgeless
  let L := fun u : ℤ => ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (c.length:ℤ) = u
  intro n h g w hh hn hg B N b k S cert hk hb hwidth hupper hinit
  let p : ℤ := 2 ^ k
  have hp : 2 ∣ p := dvd_pow_self 2 (by omega : k ≠ 0)
  have absent : ¬ L p := by
    rintro ⟨v,c,hc,he⟩
    apply no
    refine ⟨k,v,c,hk,hc,?_⟩
    change (c.length:ℤ) = 2 ^ k at he
    exact_mod_cast he
  have high (x : ℤ) (hx : 2 ∣ x) (hs : S x) (hle : p ≤ x + (h:ℤ)*N - B) :
      p < x + B := by
    by_contra! ge
    obtain ⟨j,y,hj,hj',hy⟩ := fill n h g w hh hn hg N (p-x) (dvd_sub hp hx)
      (by change B ≤ _; omega) (by change _ ≤ (h:ℤ)*N - B; omega)
    apply absent
    have he : x + (h:ℤ)*j + ∑ i, g i (y i) = p := by omega
    rw [← he]
    exact cert x hs j y hj hj'
  let P := fun x : ℤ => 2 ∣ x ∧ x ≤ b ∧ p < x+B ∧ S x
  have start : P b := ⟨hb,le_rfl,high b hb hinit hupper,hinit⟩
  let Q := fun n : ℕ => ∃ x : ℤ, P x ∧ (x + B - p).toNat = n
  have ex : ∃ n, Q n := ⟨_, b, start, rfl⟩
  obtain ⟨a,ha,heq⟩ := Nat.find_spec ex
  have least (x : ℤ) (hx : P x) : a ≤ x := by
    have hle : Nat.find ex ≤ (x + B - p).toNat := Nat.find_min' ex ⟨x,hx,rfl⟩
    have ax := ha.2.2.1
    have xx := hx.2.2.1
    omega
  refine ⟨a,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,?_⟩
  intro t ht he hstep next
  have lo := ha.2.2.1
  have heven := dvd_sub ha.1 he
  have gap : p < a-t+B := by
    by_cases lt : p < a-t+B
    · exact lt
    apply high _ heven next
    have par := ha.1
    omega
  exact (not_le_of_gt (show a-t < a by omega))
    (least (a-t) ⟨heven,le_trans (by omega) ha.2.1,gap,next⟩)

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R4
