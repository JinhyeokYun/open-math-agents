import OMAReductions.R_oeis_a108069_R3_H1_R2
import Mathlib

/-!
# From three nested representations to four bounded integer lengths

Source: https://oeis.org/A108069, Daniel M. Kane's Conjecture 3.
The target is the Diophantine part of the tail reduction on R3.
We sort the pairs as in @ordinarybob's R2. We thank @NONO6202
for the earlier cubic bound and @Dope-Trope and @wzwzwz9394
for the log and dyadic comparisons. Compare the different
reconstruction on R2.H3.R1 in PR #324566.

The two lower blocks have lengths d,e in order, and the two upper
blocks have lengths q,p in order. H1 provides absolute bounds, with
no free growth parameter. H2 reconstructs the two starts from the
four lengths, by taking the last true indices of monotone tests.
H3 is a finite exclusion on those lengths. The cap is large.
This reduction does not assert that enumeration up to it is feasible.
-/

namespace OMA.R_oeis_a108069_R3_H1_R2_H2_R2

def H1 : Prop :=
  ∀ a b c u v w : ℕ, 0 < a → a < b → b < c → c ≤ u → u < v → v < w →
    a.factorial * w.factorial = b.factorial * v.factorial →
    b.factorial * v.factorial = c.factorial * u.factorial →
    c-a < 2^231 ∧ c < (c-a)^3 ∧ w-v < b-a ∧ v-u < c-b ∧
    (c-b)*(w-v) < (b-a)*(v-u)

def H2 : Prop :=
  ∀ d e p q a u : ℕ, 0 < d → 0 < e → 0 < p → 0 < q → e*p < d*q →
    a < (d+e)^3 →
    (a+1).ascFactorial d = (u+q+1).ascFactorial p →
    (a+d+1).ascFactorial e = (u+1).ascFactorial q →
    let V := fun i : ℕ =>
      ((Finset.range ((i+d+1).ascFactorial e+1)).filter
        (fun j => (j+1).ascFactorial q ≤ (i+d+1).ascFactorial e)).sup id
    let T := ((Finset.range ((d+e)^3)).filter (fun i =>
      ((i+1).ascFactorial d)^q * ((V i+1).ascFactorial q)^p ≤
        ((i+d+1).ascFactorial e)^p * ((V i+q+1).ascFactorial p)^q)).sup id
    T = a ∧ V T = u

def H3 : Prop :=
  ∀ d e p q : ℕ, 0 < p → p < d → 0 < q → q < e → e*p < d*q → d+e < 2^231 →
    let V := fun i : ℕ =>
      ((Finset.range ((i+d+1).ascFactorial e+1)).filter
        (fun j => (j+1).ascFactorial q ≤ (i+d+1).ascFactorial e)).sup id
    let T := ((Finset.range ((d+e)^3)).filter (fun i =>
      ((i+1).ascFactorial d)^q * ((V i+1).ascFactorial q)^p ≤
        ((i+d+1).ascFactorial e)^p * ((V i+q+1).ascFactorial p)^q)).sup id
    0 < T → T+d+e ≤ V T → Nat.factorial 21 ≤ T.factorial * (V T+q+p).factorial →
    (T+1).ascFactorial d = (V T+q+1).ascFactorial p →
    (T+d+1).ascFactorial e ≠ (V T+1).ascFactorial q

theorem main : H1 → H2 → H3 → OMA.R_oeis_a108069_R3_H1_R2.H2 := by
  intro bounds search finish n a w b v c u hn ha ab bc cu uv vw ew ev eu
  have eq₁ := ew.trans ev.symm
  have eq₂ := ev.trans eu.symm
  obtain ⟨cap,height,left,right,det⟩ := bounds a b c u v w ha ab bc cu uv vw eq₁ eq₂
  have blocks (i j k l : ℕ) (ij : i ≤ j) (kl : k ≤ l)
      (eq : i.factorial * l.factorial = j.factorial * k.factorial) :
      (i+1).ascFactorial (j-i) = (k+1).ascFactorial (l-k) := by
    apply Nat.mul_left_cancel (Nat.mul_pos i.factorial_pos k.factorial_pos)
    rw [mul_right_comm, Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le ij,
      mul_assoc, Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le kl, eq]
  let d := b-a
  let e := c-b
  let p := w-v
  let q := v-u
  have hd : 0 < d := Nat.sub_pos_of_lt ab
  have he : 0 < e := Nat.sub_pos_of_lt bc
  have hp : 0 < p := Nat.sub_pos_of_lt vw
  have hq : 0 < q := Nat.sub_pos_of_lt uv
  have db : a+d = b := Nat.add_sub_of_le ab.le
  have ec : b+e = c := Nat.add_sub_of_le bc.le
  have qv : u+q = v := Nat.add_sub_of_le uv.le
  have pw : v+p = w := Nat.add_sub_of_le vw.le
  have span : d+e = c-a := by omega
  have one : (a+1).ascFactorial d = (u+q+1).ascFactorial p := by
    rw [qv]
    exact blocks a b v w ab.le vw.le eq₁
  have two : (a+d+1).ascFactorial e = (u+1).ascFactorial q := by
    rw [db]
    exact blocks b c u v bc.le uv.le eq₂
  have small : a < (d+e)^3 := by rw [span]; exact ab.trans (bc.trans height)
  have hit := search d e p q a u hd he hp hq det small one two
  have rem := finish d e p q hp left hq right det (span.trans_lt cap)
  dsimp only at hit rem
  obtain ⟨ht,hu⟩ := hit
  rw [hu,ht] at rem
  exact rem ha (by rw [db,ec]; exact cu) (by rw [qv,pw,ew]; exact hn) one two

end OMA.R_oeis_a108069_R3_H1_R2_H2_R2
