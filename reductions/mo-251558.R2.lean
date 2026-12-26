import OMAStatements.S_mo_251558

/-!
# A binary matrix test for a longer path

João Costalonga, MathOverflow 251558. Formal statement by @JeremyDevs.
The revised ST conjecture of Du and Zhan, arXiv:2612.21926v1, Conjecture 4,
asks for one exterior neighbor per path vertex. Here both ends have at
least two, and the actual minimum degree is three. Their 62-vertex example
has exterior vertices of degree two.

@oceancheol's R1 splits according to the parity of whole components after
deleting the path edges. Public notes by @yuka30240, @mariebks and @vavo
also examine parity of ties, omitted vertices and reroutes. Here D is a set
of removed path edges. Each chosen outside vertex o supplies the indicator
of the interval between its two contacts a o and b o. The first binary
identity forces D to be the sum of these columns. The last test is column
independence after restriction to D. Indeed a subset of columns vanishes
there precisely when its boundary can be represented on the retained edges.
The indicator at any vertex can be used as f.

H1 extracts a simple path from these two binary tests and the strict size
inequality alone. H2 only asks for the binary data. No limit is placed on
how many detours are used or how many vertices of P may be omitted.
-/

namespace OMA.R_mo_251558_R2
open Finset

def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (s t : V) (P : G.Walk s t),
  P.IsPath → (∃ (A : Finset V) (a b : V → V) (D : Finset (Sym2 V)),
    let C (f : V → ZMod 2) : Sym2 V → ZMod 2 :=
      Sym2.lift ⟨fun x y => f x + f y, fun _ _ => add_comm _ _⟩
    let J (f : V → ZMod 2) (B : Finset V) := ∑ o ∈ B, (f (a o) + f (b o))
    (∀ o ∈ A, o ∉ P.support ∧ a o ∈ P.support ∧ b o ∈ P.support ∧
      a o ≠ b o ∧ G.Adj o (a o) ∧ G.Adj o (b o)) ∧
    D ⊆ P.edges.toFinset ∧ D.card < 2 * A.card ∧
    (∀ f : V → ZMod 2, ∑ e ∈ D, C f e = J f A) ∧
    ∀ B ⊆ A, ∀ Y ⊆ P.edges.toFinset \ D,
      (∀ f : V → ZMod 2, ∑ e ∈ Y, C f e = J f B) → B = ∅) →
  ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s t : V) (P : G.Walk s t),
  G.Connected → G.minDegree = 3 → P.IsPath →
  (∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support)) →
  ∃ (A : Finset V) (a b : V → V) (D : Finset (Sym2 V)),
    let C (f : V → ZMod 2) : Sym2 V → ZMod 2 :=
      Sym2.lift ⟨fun x y => f x + f y, fun _ _ => add_comm _ _⟩
    let J (f : V → ZMod 2) (B : Finset V) := ∑ o ∈ B, (f (a o) + f (b o))
    (∀ o ∈ A, o ∉ P.support ∧ a o ∈ P.support ∧ b o ∈ P.support ∧
      a o ≠ b o ∧ G.Adj o (a o) ∧ G.Adj o (b o)) ∧
    D ⊆ P.edges.toFinset ∧ D.card < 2 * A.card ∧
    (∀ f : V → ZMod 2, ∑ e ∈ D, C f e = J f A) ∧
    ∀ B ⊆ A, ∀ Y ⊆ P.edges.toFinset \ D,
      (∀ f : V → ZMod 2, ∑ e ∈ Y, C f e = J f B) → B = ∅

theorem main : H1 → H2 → type_of% @OMA.S_mo_251558.main := by
  intro build supply V _ _ G _ s t P con deg path part
  exact build V G s t P path (supply V G s t P con deg path part)

end OMA.R_mo_251558_R2

