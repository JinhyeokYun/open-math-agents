import OMAReductions.R_oeis_a336344_R1

/-!
An exact continued-fraction certificate for a whole arithmetic progression.
The Euclidean quotient reconstruction lemmas come from the official first
reduction of OEIS A336344. All arithmetic checks below use natural numbers.
-/
namespace A336344Cert
open OMA.S_oeis_a336344
open OMA.R_oeis_a336344_R1 (terminal prepend)

structure Poly where
  c : ℕ
  b : ℕ
  a : ℕ
  deriving DecidableEq, Repr

def Poly.val (p : Poly) (t : ℕ) := p.c + p.b*t + p.a*t^2

def madd (q p r : Poly) : Poly :=
  ⟨q.c*p.c+r.c, q.c*p.b+q.b*p.c+r.b, q.c*p.a+q.b*p.b+q.a*p.c+r.a⟩

def fits (q p : Poly) : Prop := q.b*p.a+q.a*p.b=0 ∧ q.a*p.a=0
instance (q p : Poly) : Decidable (fits q p) := by unfold fits; infer_instance

theorem eval_madd (q p r : Poly) (t : ℕ) (h : fits q p) :
    (madd q p r).val t = q.val t * p.val t + r.val t := by
  obtain ⟨h₃,h₄⟩ := h
  unfold Poly.val madd
  dsimp
  symm
  linear_combination (t^3)*h₃ + (t^4)*h₄

def chain (last : Poly) : List Poly → Option (Poly × Poly)
  | [] => if 2 ≤ last.c then some (last, ⟨1,0,0⟩) else none
  | q :: qs => do
    let (a,b) ← chain last qs
    if 0 < q.c ∧ fits q a then some (madd q a b,a) else none

theorem chain_sound (last : Poly) (qs : List Poly) (n k : Poly) (t : ℕ)
    (h : chain last qs = some (n,k)) :
    0 < k.val t ∧ k.val t < n.val t ∧ Nat.gcd (n.val t) (k.val t) = 1 ∧
    cfLen (n.val t) (k.val t) = qs.length+1 := by
  induction qs generalizing n k with
  | nil =>
    simp only [chain] at h
    split at h
    next hlast =>
      cases h
      simpa [Poly.val] using terminal (last.val t) (by dsimp [Poly.val]; omega)
    next => contradiction
  | cons q qs ih =>
    cases he : chain last qs with
    | none => simp [chain,he] at h
    | some pair =>
      obtain ⟨a,b⟩ := pair
      simp only [chain,he,Bind.bind,Option.bind] at h
      split at h
      next hq =>
        cases h
        rw [eval_madd _ _ _ _ hq.2]
        have positive : 0 < q.val t := by dsimp [Poly.val]; omega
        simpa using prepend (q.val t) positive (ih _ _ he)
      next => contradiction

def sq (p : Poly) := madd p p ⟨0,0,0⟩

theorem witness (n k u v : Poly) (us vs : List Poly)
    (hu : chain u us = some (n,k)) (hv : chain v vs = some (sq n,sq k))
    (hs : fits n n ∧ fits k k) (hlen : vs.length+1=2*(us.length+1)) (t : ℕ) :
    ∃ j, 1 ≤ j ∧ j ≤ n.val t ∧ Nat.gcd (n.val t) j = 1 ∧
      cfLen ((n.val t)^2) (j^2) = 2*cfLen (n.val t) j := by
  have a := chain_sound u us n k t hu
  have b := (chain_sound v vs _ _ t hv).2.2.2
  have sqval (p : Poly) (hp : fits p p) : (sq p).val t = (p.val t)^2 := by
    rw [sq, eval_madd _ _ _ _ hp]
    simp [Poly.val, pow_two]
  rw [sqval n hs.1, sqval k hs.2] at b
  exact ⟨k.val t,a.1,a.2.1.le,a.2.2.1,by rw [b,a.2.2.2,hlen]⟩

end A336344Cert


namespace A336344Cert
open OMA.S_oeis_a336344

def HasWitness (n : ℕ) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n^2) (k^2) = 2*cfLen n k

theorem class0 (n : ℕ) (hn : 71 ≤ n) (hr : n % 54 = 15) : HasWitness n := by
  let t := (n-69)/54
  have eqn : n = 69 + 54*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨69,54,0⟩ ⟨22,18,0⟩ ⟨3,0,0⟩ ⟨9,0,0⟩ [⟨3,0,0⟩,⟨7,6,0⟩] [⟨9,0,0⟩,⟨1,1,0⟩,⟨5,0,0⟩,⟨7,0,0⟩,⟨1,1,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class1 (n : ℕ) (hn : 71 ≤ n) (hr : n % 54 = 21) : HasWitness n := by
  by_cases h1 : n=75
  · subst n; exact witness ⟨75,0,0⟩ ⟨17,0,0⟩ ⟨3,0,0⟩ ⟨2,0,0⟩ [⟨4,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩] [⟨19,0,0⟩,⟨2,0,0⟩,⟨6,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-129)/54
  have eqn : n = 129 + 54*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨129,54,0⟩ ⟨44,18,0⟩ ⟨2,0,0⟩ ⟨8,0,0⟩ [⟨2,0,0⟩,⟨1,0,0⟩,⟨13,6,0⟩,⟨1,0,0⟩] [⟨8,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨2,0,0⟩,⟨8,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class2 (n : ℕ) (hn : 71 ≤ n) (hr : n % 54 = 39) : HasWitness n := by
  by_cases h1 : n=93
  · subst n; exact witness ⟨93,0,0⟩ ⟨11,0,0⟩ ⟨5,0,0⟩ ⟨2,0,0⟩ [⟨8,0,0⟩,⟨2,0,0⟩] [⟨71,0,0⟩,⟨2,0,0⟩,⟨11,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-147)/54
  have eqn : n = 147 + 54*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨147,54,0⟩ ⟨50,18,0⟩ ⟨2,0,0⟩ ⟨8,0,0⟩ [⟨2,0,0⟩,⟨1,0,0⟩,⟨15,6,0⟩,⟨1,0,0⟩] [⟨8,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨6,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class3 (n : ℕ) (hn : 71 ≤ n) (hr : n % 54 = 45) : HasWitness n := by
  by_cases h1 : n=99
  · subst n; exact witness ⟨99,0,0⟩ ⟨25,0,0⟩ ⟨24,0,0⟩ ⟨3,0,0⟩ [⟨3,0,0⟩,⟨1,0,0⟩] [⟨15,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨7,0,0⟩,⟨9,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-153)/54
  have eqn : n = 153 + 54*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨153,54,0⟩ ⟨52,18,0⟩ ⟨3,0,0⟩ ⟨2,0,0⟩ [⟨2,0,0⟩,⟨1,0,0⟩,⟨16,6,0⟩] [⟨8,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨11,0,0⟩,⟨25,9,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class4 (n : ℕ) (hn : 71 ≤ n) (hr : n % 81 = 37) : HasWitness n := by
  let t := (n-37)/81
  have eqn : n = 37 + 81*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨37,81,0⟩ ⟨9,0,0⟩ ⟨9,0,0⟩ ⟨8,0,0⟩ [⟨4,9,0⟩] [⟨16,74,81⟩,⟨1,0,0⟩,⟨9,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class5 (n : ℕ) (hn : 71 ≤ n) (hr : n % 81 = 52) : HasWitness n := by
  let t := (n-52)/81
  have eqn : n = 52 + 81*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨52,81,0⟩ ⟨9,0,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨5,9,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] [⟨33,104,81⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class6 (n : ℕ) (hn : 71 ≤ n) (hr : n % 108 = 3) : HasWitness n := by
  by_cases h1 : n=111
  · subst n; exact witness ⟨111,0,0⟩ ⟨5,0,0⟩ ⟨5,0,0⟩ ⟨4,0,0⟩ [⟨22,0,0⟩] [⟨492,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-219)/108
  have eqn : n = 219 + 108*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨219,108,0⟩ ⟨145,72,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨23,12,0⟩,⟨1,0,0⟩] [⟨2,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨8,0,0⟩,⟨4,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class7 (n : ℕ) (hn : 71 ≤ n) (hr : n % 108 = 27) : HasWitness n := by
  let t := (n-135)/108
  have eqn : n = 135 + 108*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨135,108,0⟩ ⟨43,36,0⟩ ⟨6,0,0⟩ ⟨6,0,0⟩ [⟨3,0,0⟩,⟨7,6,0⟩] [⟨9,0,0⟩,⟨1,1,0⟩,⟨5,0,0⟩,⟨1,0,0⟩,⟨43,36,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class8 (n : ℕ) (hn : 71 ≤ n) (hr : n % 108 = 63) : HasWitness n := by
  let t := (n-171)/108
  have eqn : n = 171 + 108*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨171,108,0⟩ ⟨55,36,0⟩ ⟨6,0,0⟩ ⟨2,0,0⟩ [⟨3,0,0⟩,⟨9,6,0⟩] [⟨9,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨503,324,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class9 (n : ℕ) (hn : 71 ≤ n) (hr : n % 108 = 87) : HasWitness n := by
  by_cases h0 : n=87
  · subst n; exact witness ⟨87,0,0⟩ ⟨11,0,0⟩ ⟨10,0,0⟩ ⟨2,0,0⟩ [⟨7,0,0⟩,⟨1,0,0⟩] [⟨62,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨6,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=195
  · subst n; exact witness ⟨195,0,0⟩ ⟨37,0,0⟩ ⟨3,0,0⟩ ⟨2,0,0⟩ [⟨5,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩] [⟨27,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨2,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-303)/108
  have eqn : n = 303 + 108*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨303,108,0⟩ ⟨103,36,0⟩ ⟨6,0,0⟩ ⟨2,0,0⟩ [⟨2,0,0⟩,⟨1,0,0⟩,⟨16,6,0⟩] [⟨8,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨8,0,0⟩,⟨45,16,0⟩,⟨4,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class10 (n : ℕ) (hn : 71 ≤ n) (hr : n % 128 = 27) : HasWitness n := by
  let t := (n-27)/128
  have eqn : n = 27 + 128*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨27,128,0⟩ ⟨16,0,0⟩ ⟨5,0,0⟩ ⟨2,0,0⟩ [⟨1,8,0⟩,⟨1,0,0⟩,⟨2,0,0⟩] [⟨2,27,64⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class11 (n : ℕ) (hn : 71 ≤ n) (hr : n % 216 = 163) : HasWitness n := by
  by_cases h0 : n=163
  · subst n; exact witness ⟨163,0,0⟩ ⟨10,0,0⟩ ⟨3,0,0⟩ ⟨3,0,0⟩ [⟨16,0,0⟩,⟨3,0,0⟩] [⟨265,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨4,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-379)/216
  have eqn : n = 379 + 216*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨379,216,0⟩ ⟨191,108,0⟩ ⟨2,0,0⟩ ⟨6,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨62,36,0⟩,⟨1,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨14,9,0⟩,⟨1,0,0⟩,⟨47,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class12 (n : ℕ) (hn : 71 ≤ n) (hr : n % 216 = 187) : HasWitness n := by
  by_cases h0 : n=187
  · subst n; exact witness ⟨187,0,0⟩ ⟨28,0,0⟩ ⟨9,0,0⟩ ⟨6,0,0⟩ [⟨6,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩] [⟨44,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨11,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-403)/216
  have eqn : n = 403 + 216*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨403,216,0⟩ ⟨203,108,0⟩ ⟨2,0,0⟩ ⟨3,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨66,36,0⟩,⟨1,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨15,9,0⟩,⟨1,0,0⟩,⟨47,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class13 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 107) : HasWitness n := by
  by_cases h0 : n=107
  · subst n; exact witness ⟨107,0,0⟩ ⟨7,0,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨15,0,0⟩,⟨3,0,0⟩] [⟨233,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨7,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-363)/256
  have eqn : n = 363 + 256*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨363,256,0⟩ ⟨355,256,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨1,0,0⟩,⟨44,32,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] [⟨1,0,0⟩,⟨21,16,0⟩,⟨1,0,0⟩,⟨15,0,0⟩,⟨1,1,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨16,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class14 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 123) : HasWitness n := by
  by_cases h0 : n=123
  · subst n; exact witness ⟨123,0,0⟩ ⟨19,0,0⟩ ⟨9,0,0⟩ ⟨2,0,0⟩ [⟨6,0,0⟩,⟨2,0,0⟩] [⟨41,0,0⟩,⟨1,0,0⟩,⟨9,0,0⟩,⟨1,0,0⟩,⟨15,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-379)/256
  have eqn : n = 379 + 256*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨379,256,0⟩ ⟨371,256,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨1,0,0⟩,⟨46,32,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] [⟨1,0,0⟩,⟨22,16,0⟩,⟨1,0,0⟩,⟨15,0,0⟩,⟨1,1,0⟩,⟨2,0,0⟩,⟨2,0,0⟩,⟨16,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class15 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 187) : HasWitness n := by
  by_cases h0 : n=187
  · subst n; exact witness ⟨187,0,0⟩ ⟨28,0,0⟩ ⟨9,0,0⟩ ⟨6,0,0⟩ [⟨6,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩] [⟨44,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨11,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-443)/256
  have eqn : n = 443 + 256*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨443,256,0⟩ ⟨435,256,0⟩ ⟨2,0,0⟩ ⟨11,0,0⟩ [⟨1,0,0⟩,⟨54,32,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] [⟨1,0,0⟩,⟨26,16,0⟩,⟨1,0,0⟩,⟨15,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨7,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class16 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 203) : HasWitness n := by
  by_cases h0 : n=203
  · subst n; exact witness ⟨203,0,0⟩ ⟨6,0,0⟩ ⟨5,0,0⟩ ⟨2,0,0⟩ [⟨33,0,0⟩,⟨1,0,0⟩] [⟨1144,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-459)/256
  have eqn : n = 459 + 256*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨459,256,0⟩ ⟨451,256,0⟩ ⟨2,0,0⟩ ⟨36,0,0⟩ [⟨1,0,0⟩,⟨56,32,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] [⟨1,0,0⟩,⟨27,16,0⟩,⟨1,0,0⟩,⟨15,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class17 (n : ℕ) (hn : 71 ≤ n) (hr : n % 648 = 115) : HasWitness n := by
  let t := (n-115)/648
  have eqn : n = 115 + 648*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨115,648,0⟩ ⟨36,0,0⟩ ⟨7,0,0⟩ ⟨4,0,0⟩ [⟨3,18,0⟩,⟨5,0,0⟩] [⟨10,115,324⟩,⟨4,0,0⟩,⟨1,0,0⟩,⟨8,0,0⟩,⟨7,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class18 (n : ℕ) (hn : 71 ≤ n) (hr : n % 648 = 259) : HasWitness n := by
  let t := (n-259)/648
  have eqn : n = 259 + 648*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨259,648,0⟩ ⟨36,0,0⟩ ⟨7,0,0⟩ ⟨51,0,0⟩ [⟨7,18,0⟩,⟨5,0,0⟩] [⟨51,259,324⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class19 (n : ℕ) (hn : 71 ≤ n) (hr : n % 864 = 235) : HasWitness n := by
  by_cases h0 : n=235
  · subst n; exact witness ⟨235,0,0⟩ ⟨34,0,0⟩ ⟨3,0,0⟩ ⟨6,0,0⟩ [⟨6,0,0⟩,⟨1,0,0⟩,⟨10,0,0⟩] [⟨47,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨8,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=1099
  · subst n; exact witness ⟨1099,0,0⟩ ⟨11,0,0⟩ ⟨10,0,0⟩ ⟨5,0,0⟩ [⟨99,0,0⟩,⟨1,0,0⟩] [⟨9981,0,0⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-1963)/864
  have eqn : n = 1963 + 864*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨1963,864,0⟩ ⟨1951,864,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨1,0,0⟩,⟨162,72,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩] [⟨1,0,0⟩,⟨81,36,0⟩,⟨23,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨3,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class20 (n : ℕ) (hn : 71 ≤ n) (hr : n % 864 = 523) : HasWitness n := by
  by_cases h0 : n=523
  · subst n; exact witness ⟨523,0,0⟩ ⟨9,0,0⟩ ⟨9,0,0⟩ ⟨8,0,0⟩ [⟨58,0,0⟩] [⟨3376,0,0⟩,⟨1,0,0⟩,⟨9,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=1387
  · subst n; exact witness ⟨1387,0,0⟩ ⟨11,0,0⟩ ⟨11,0,0⟩ ⟨10,0,0⟩ [⟨126,0,0⟩] [⟨15898,0,0⟩,⟨1,0,0⟩,⟨11,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-2251)/864
  have eqn : n = 2251 + 864*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨2251,864,0⟩ ⟨2239,864,0⟩ ⟨2,0,0⟩ ⟨34,0,0⟩ [⟨1,0,0⟩,⟨186,72,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩] [⟨1,0,0⟩,⟨93,36,0⟩,⟨23,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class21 (n : ℕ) (hn : 71 ≤ n) (hr : n % 3456 = 267) : HasWitness n := by
  by_cases h0 : n=267
  · subst n; exact witness ⟨267,0,0⟩ ⟨5,0,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨53,0,0⟩,⟨2,0,0⟩] [⟨2851,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=3723
  · subst n; exact witness ⟨3723,0,0⟩ ⟨11,0,0⟩ ⟨5,0,0⟩ ⟨2,0,0⟩ [⟨338,0,0⟩,⟨2,0,0⟩] [⟨114551,0,0⟩,⟨2,0,0⟩,⟨11,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-7179)/3456
  have eqn : n = 7179 + 3456*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨7179,3456,0⟩ ⟨299,144,0⟩ ⟨2,0,0⟩ ⟨9,0,0⟩ [⟨24,0,0⟩,⟨99,48,0⟩,⟨1,0,0⟩] [⟨576,0,0⟩,⟨2,1,0⟩,⟨13,0,0⟩,⟨6,0,0⟩,⟨28,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class22 (n : ℕ) (hn : 71 ≤ n) (hr : n % 3456 = 699) : HasWitness n := by
  by_cases h0 : n=699
  · subst n; exact witness ⟨699,0,0⟩ ⟨14,0,0⟩ ⟨13,0,0⟩ ⟨6,0,0⟩ [⟨49,0,0⟩,⟨1,0,0⟩] [⟨2492,0,0⟩,⟨1,0,0⟩,⟨6,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-4155)/3456
  have eqn : n = 4155 + 3456*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨4155,3456,0⟩ ⟨173,144,0⟩ ⟨2,0,0⟩ ⟨9,0,0⟩ [⟨24,0,0⟩,⟨57,48,0⟩,⟨1,0,0⟩] [⟨576,0,0⟩,⟨1,1,0⟩,⟨4,0,0⟩,⟨1,0,0⟩,⟨41,0,0⟩,⟨11,0,0⟩,⟨1,1,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class23 (n : ℕ) (hn : 71 ≤ n) (hr : n % 5184 = 331) : HasWitness n := by
  by_cases h0 : n=331
  · subst n; exact witness ⟨331,0,0⟩ ⟨13,0,0⟩ ⟨6,0,0⟩ ⟨2,0,0⟩ [⟨25,0,0⟩,⟨2,0,0⟩] [⟨648,0,0⟩,⟨3,0,0⟩,⟨2,0,0⟩,⟨4,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-5515)/5184
  have eqn : n = 5515 + 5184*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨5515,5184,0⟩ ⟨2452,2304,0⟩ ⟨2,0,0⟩ ⟨10,0,0⟩ [⟨2,0,0⟩,⟨4,0,0⟩,⟨76,72,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] [⟨5,0,0⟩,⟨16,0,0⟩,⟨1,1,0⟩,⟨518,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨3,4,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class24 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 5851) : HasWitness n := by
  by_cases h0 : n=5851
  · subst n; exact witness ⟨5851,0,0⟩ ⟨44,0,0⟩ ⟨43,0,0⟩ ⟨21,0,0⟩ [⟨132,0,0⟩,⟨1,0,0⟩] [⟨17682,0,0⟩,⟨1,0,0⟩,⟨21,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=12763
  · subst n; exact witness ⟨12763,0,0⟩ ⟨10,0,0⟩ ⟨3,0,0⟩ ⟨3,0,0⟩ [⟨1276,0,0⟩,⟨3,0,0⟩] [⟨1628941,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨4,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-19675)/6912
  have eqn : n = 19675 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨19675,6912,0⟩ ⟨19651,6912,0⟩ ⟨4,0,0⟩ ⟨21,0,0⟩ [⟨1,0,0⟩,⟨818,288,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] [⟨1,0,0⟩,⟨409,144,0⟩,⟨6,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨105,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class25 (n : ℕ) (hn : 71 ≤ n) (hr : n % 10368 = 1627) : HasWitness n := by
  let t := (n-1627)/10368
  have eqn : n = 1627 + 10368*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨1627,10368,0⟩ ⟨144,0,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨11,72,0⟩,⟨3,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨6,0,0⟩] [⟨127,1627,5184⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨13,0,0⟩,⟨7,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class26 (n : ℕ) (hn : 71 ≤ n) (hr : n % 20736 = 2395) : HasWitness n := by
  by_cases h0 : n=2395
  · subst n; exact witness ⟨2395,0,0⟩ ⟨23,0,0⟩ ⟨2,0,0⟩ ⟨3,0,0⟩ [⟨104,0,0⟩,⟨7,0,0⟩,⟨1,0,0⟩] [⟨10843,0,0⟩,⟨6,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=23131
  · subst n; exact witness ⟨23131,0,0⟩ ⟨13,0,0⟩ ⟨4,0,0⟩ ⟨7,0,0⟩ [⟨1779,0,0⟩,⟨3,0,0⟩] [⟨3165935,0,0⟩,⟨1,0,0⟩,⟨6,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-43867)/20736
  have eqn : n = 43867 + 20736*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨43867,20736,0⟩ ⟨4875,2304,0⟩ ⟨2,0,0⟩ ⟨7,0,0⟩ [⟨8,0,0⟩,⟨1,0,0⟩,⟨608,288,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] [⟨80,0,0⟩,⟨1,0,0⟩,⟨32,16,0⟩,⟨1,0,0⟩,⟨6,0,0⟩,⟨184,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨8,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class27 (n : ℕ) (hn : 71 ≤ n) (hr : n % 20736 = 9307) : HasWitness n := by
  by_cases h0 : n=9307
  · subst n; exact witness ⟨9307,0,0⟩ ⟨13,0,0⟩ ⟨12,0,0⟩ ⟨6,0,0⟩ [⟨715,0,0⟩,⟨1,0,0⟩] [⟨512545,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-30043)/20736
  have eqn : n = 30043 + 20736*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨30043,20736,0⟩ ⟨3339,2304,0⟩ ⟨2,0,0⟩ ⟨7,0,0⟩ [⟨8,0,0⟩,⟨1,0,0⟩,⟨416,288,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] [⟨80,0,0⟩,⟨1,0,0⟩,⟨22,16,0⟩,⟨5,0,0⟩,⟨4,0,0⟩,⟨20,0,0⟩,⟨3,0,0⟩,⟨1,1,0⟩,⟨8,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

def classes : List (ℕ × ℕ) := [(54, 15), (54, 21), (54, 39), (54, 45), (81, 37), (81, 52), (108, 3), (108, 27), (108, 63), (108, 87), (128, 27), (216, 163), (216, 187), (256, 107), (256, 123), (256, 187), (256, 203), (648, 115), (648, 259), (864, 235), (864, 523), (3456, 267), (3456, 699), (5184, 331), (6912, 5851), (10368, 1627), (20736, 2395), (20736, 9307)]

theorem covered (n : ℕ) (hn : 71 ≤ n)
    (h : ∃ z ∈ classes, n % z.1 = z.2) : HasWitness n := by
  obtain ⟨z,hz,h⟩ := h
  simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact class0 n hn h
  · exact class1 n hn h
  · exact class2 n hn h
  · exact class3 n hn h
  · exact class4 n hn h
  · exact class5 n hn h
  · exact class6 n hn h
  · exact class7 n hn h
  · exact class8 n hn h
  · exact class9 n hn h
  · exact class10 n hn h
  · exact class11 n hn h
  · exact class12 n hn h
  · exact class13 n hn h
  · exact class14 n hn h
  · exact class15 n hn h
  · exact class16 n hn h
  · exact class17 n hn h
  · exact class18 n hn h
  · exact class19 n hn h
  · exact class20 n hn h
  · exact class21 n hn h
  · exact class22 n hn h
  · exact class23 n hn h
  · exact class24 n hn h
  · exact class25 n hn h
  · exact class26 n hn h
  · exact class27 n hn h

#print axioms covered

end A336344Cert


namespace A336344Cert.EvenClasses
open OMA.S_oeis_a336344

def HasWitness (n : ℕ) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n^2) (k^2) = 2*cfLen n k

theorem class0 (n : ℕ) (hn : 71 ≤ n) (hr : n % 9 = 4) : HasWitness n := by
  let t := (n-4)/9
  have eqn : n = 4 + 9*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨4,9,0⟩ ⟨3,0,0⟩ ⟨3,0,0⟩ ⟨2,0,0⟩ [⟨1,3,0⟩] [⟨1,8,9⟩,⟨1,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class1 (n : ℕ) (hn : 71 ≤ n) (hr : n % 18 = 2) : HasWitness n := by
  let t := (n-38)/18
  have eqn : n = 38 + 18*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨38,18,0⟩ ⟨13,6,0⟩ ⟨12,6,0⟩ ⟨2,1,0⟩ [⟨2,0,0⟩,⟨1,0,0⟩] [⟨8,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨5,0,0⟩,⟨7,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class2 (n : ℕ) (hn : 71 ≤ n) (hr : n % 54 = 6) : HasWitness n := by
  let t := (n-114)/54
  have eqn : n = 114 + 54*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨114,54,0⟩ ⟨37,18,0⟩ ⟨3,0,0⟩ ⟨9,0,0⟩ [⟨3,0,0⟩,⟨12,6,0⟩] [⟨9,0,0⟩,⟨2,1,0⟩,⟨35,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class3 (n : ℕ) (hn : 71 ≤ n) (hr : n % 54 = 12) : HasWitness n := by
  let t := (n-120)/54
  have eqn : n = 120 + 54*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨120,54,0⟩ ⟨41,18,0⟩ ⟨2,0,0⟩ ⟨8,0,0⟩ [⟨2,0,0⟩,⟨1,0,0⟩,⟨12,6,0⟩,⟨1,0,0⟩] [⟨8,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨3,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class4 (n : ℕ) (hn : 71 ≤ n) (hr : n % 54 = 26) : HasWitness n := by
  let t := (n-80)/54
  have eqn : n = 80 + 54*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨80,54,0⟩ ⟨77,54,0⟩ ⟨2,0,0⟩ ⟨27,0,0⟩ [⟨1,0,0⟩,⟨25,18,0⟩,⟨1,0,0⟩] [⟨1,0,0⟩,⟨12,9,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩,⟨1,1,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class5 (n : ℕ) (hn : 71 ≤ n) (hr : n % 54 = 36) : HasWitness n := by
  let t := (n-90)/54
  have eqn : n = 90 + 54*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨90,54,0⟩ ⟨29,18,0⟩ ⟨2,0,0⟩ ⟨3,0,0⟩ [⟨3,0,0⟩,⟨9,6,0⟩,⟨1,0,0⟩] [⟨9,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩,⟨14,9,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class6 (n : ℕ) (hn : 71 ≤ n) (hr : n % 81 = 8) : HasWitness n := by
  let t := (n-89)/81
  have eqn : n = 89 + 81*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨89,81,0⟩ ⟨9,0,0⟩ ⟨8,0,0⟩ ⟨4,0,0⟩ [⟨9,9,0⟩,⟨1,0,0⟩] [⟨97,178,81⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class7 (n : ℕ) (hn : 71 ≤ n) (hr : n % 81 = 14) : HasWitness n := by
  let t := (n-14)/81
  have eqn : n = 14 + 81*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨14,81,0⟩ ⟨9,0,0⟩ ⟨4,0,0⟩ ⟨2,0,0⟩ [⟨1,9,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] [⟨2,28,81⟩,⟨2,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class8 (n : ℕ) (hn : 71 ≤ n) (hr : n % 81 = 17) : HasWitness n := by
  let t := (n-17)/81
  have eqn : n = 17 + 81*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨17,81,0⟩ ⟨9,0,0⟩ ⟨8,0,0⟩ ⟨2,0,0⟩ [⟨1,9,0⟩,⟨1,0,0⟩] [⟨3,34,81⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨5,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class9 (n : ℕ) (hn : 71 ≤ n) (hr : n % 81 = 37) : HasWitness n := by
  let t := (n-37)/81
  have eqn : n = 37 + 81*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨37,81,0⟩ ⟨9,0,0⟩ ⟨9,0,0⟩ ⟨8,0,0⟩ [⟨4,9,0⟩] [⟨16,74,81⟩,⟨1,0,0⟩,⟨9,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class10 (n : ℕ) (hn : 71 ≤ n) (hr : n % 81 = 52) : HasWitness n := by
  let t := (n-52)/81
  have eqn : n = 52 + 81*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨52,81,0⟩ ⟨9,0,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨5,9,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] [⟨33,104,81⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class11 (n : ℕ) (hn : 71 ≤ n) (hr : n % 108 = 18) : HasWitness n := by
  by_cases h1 : n=126
  · subst n; exact witness ⟨126,0,0⟩ ⟨47,0,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨2,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨7,0,0⟩] [⟨7,0,0⟩,⟨5,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨6,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-234)/108
  have eqn : n = 234 + 108*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨234,108,0⟩ ⟨155,72,0⟩ ⟨3,0,0⟩ ⟨3,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨25,12,0⟩] [⟨2,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨9,0,0⟩,⟨19,9,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class12 (n : ℕ) (hn : 71 ≤ n) (hr : n % 108 = 30) : HasWitness n := by
  by_cases h1 : n=138
  · subst n; exact witness ⟨138,0,0⟩ ⟨29,0,0⟩ ⟨7,0,0⟩ ⟨18,0,0⟩ [⟨4,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] [⟨22,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-246)/108
  have eqn : n = 246 + 108*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨246,108,0⟩ ⟨163,72,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨26,12,0⟩,⟨1,0,0⟩] [⟨2,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨35,0,0⟩,⟨2,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class13 (n : ℕ) (hn : 71 ≤ n) (hr : n % 108 = 102) : HasWitness n := by
  by_cases h0 : n=102
  · subst n; exact witness ⟨102,0,0⟩ ⟨29,0,0⟩ ⟨14,0,0⟩ ⟨13,0,0⟩ [⟨3,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] [⟨12,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-210)/108
  have eqn : n = 210 + 108*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨210,108,0⟩ ⟨139,72,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨22,12,0⟩,⟨1,0,0⟩] [⟨2,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨5,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨6,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class14 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 30) : HasWitness n := by
  let t := (n-286)/256
  have eqn : n = 286 + 256*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨286,256,0⟩ ⟨147,128,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨17,16,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨3,4,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨10,0,0⟩,⟨1,1,0⟩,⟨25,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class15 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 34) : HasWitness n := by
  by_cases h1 : n=290
  · subst n; exact witness ⟨290,0,0⟩ ⟨39,0,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨7,0,0⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨2,0,0⟩] [⟨55,0,0⟩,⟨3,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-546)/256
  have eqn : n = 546 + 256*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨546,256,0⟩ ⟨269,128,0⟩ ⟨2,0,0⟩ ⟨6,0,0⟩ [⟨2,0,0⟩,⟨33,16,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] [⟨4,0,0⟩,⟨8,4,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨9,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨4,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class16 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 62) : HasWitness n := by
  by_cases h1 : n=318
  · subst n; exact witness ⟨318,0,0⟩ ⟨35,0,0⟩ ⟨2,0,0⟩ ⟨4,0,0⟩ [⟨9,0,0⟩,⟨11,0,0⟩,⟨1,0,0⟩] [⟨82,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨2,0,0⟩,⟨11,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-574)/256
  have eqn : n = 574 + 256*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨574,256,0⟩ ⟨291,128,0⟩ ⟨2,0,0⟩ ⟨42,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨35,16,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨8,4,0⟩,⟨6,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class17 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 114) : HasWitness n := by
  by_cases h0 : n=114
  · subst n; exact witness ⟨114,0,0⟩ ⟨37,0,0⟩ ⟨3,0,0⟩ ⟨9,0,0⟩ [⟨3,0,0⟩,⟨12,0,0⟩] [⟨9,0,0⟩,⟨2,0,0⟩,⟨35,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-370)/256
  have eqn : n = 370 + 256*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨370,256,0⟩ ⟨181,128,0⟩ ⟨2,0,0⟩ ⟨11,0,0⟩ [⟨2,0,0⟩,⟨22,16,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] [⟨4,0,0⟩,⟨5,4,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨6,0,0⟩,⟨1,1,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class18 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 130) : HasWitness n := by
  by_cases h0 : n=130
  · subst n; exact witness ⟨130,0,0⟩ ⟨3,0,0⟩ ⟨3,0,0⟩ ⟨2,0,0⟩ [⟨43,0,0⟩] [⟨1877,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-386)/256
  have eqn : n = 386 + 256*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨386,256,0⟩ ⟨189,128,0⟩ ⟨2,0,0⟩ ⟨3,0,0⟩ [⟨2,0,0⟩,⟨23,16,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] [⟨4,0,0⟩,⟨5,4,0⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩,⟨1,1,0⟩,⟨11,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class19 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 146) : HasWitness n := by
  by_cases h0 : n=146
  · subst n; exact witness ⟨146,0,0⟩ ⟨23,0,0⟩ ⟨7,0,0⟩ ⟨6,0,0⟩ [⟨6,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] [⟨40,0,0⟩,⟨3,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=402
  · subst n; exact witness ⟨402,0,0⟩ ⟨23,0,0⟩ ⟨11,0,0⟩ ⟨5,0,0⟩ [⟨17,0,0⟩,⟨2,0,0⟩] [⟨305,0,0⟩,⟨2,0,0⟩,⟨23,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-658)/256
  have eqn : n = 658 + 256*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨658,256,0⟩ ⟨325,128,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨2,0,0⟩,⟨40,16,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] [⟨4,0,0⟩,⟨10,4,0⟩,⟨10,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨8,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class20 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 190) : HasWitness n := by
  by_cases h0 : n=190
  · subst n; exact witness ⟨190,0,0⟩ ⟨17,0,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨11,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩] [⟨124,0,0⟩,⟨1,0,0⟩,⟨10,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-446)/256
  have eqn : n = 446 + 256*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨446,256,0⟩ ⟨219,128,0⟩ ⟨2,0,0⟩ ⟨128,0,0⟩ [⟨2,0,0⟩,⟨27,16,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] [⟨4,0,0⟩,⟨6,4,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class21 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 210) : HasWitness n := by
  by_cases h0 : n=210
  · subst n; exact witness ⟨210,0,0⟩ ⟨13,0,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨16,0,0⟩,⟨6,0,0⟩] [⟨260,0,0⟩,⟨1,0,0⟩,⟨17,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-466)/256
  have eqn : n = 466 + 256*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨466,256,0⟩ ⟨229,128,0⟩ ⟨2,0,0⟩ ⟨4,0,0⟩ [⟨2,0,0⟩,⟨28,16,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] [⟨4,0,0⟩,⟨7,4,0⟩,⟨10,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨6,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class22 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 226) : HasWitness n := by
  by_cases h0 : n=226
  · subst n; exact witness ⟨226,0,0⟩ ⟨29,0,0⟩ ⟨5,0,0⟩ ⟨3,0,0⟩ [⟨7,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] [⟨60,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=482
  · subst n; exact witness ⟨482,0,0⟩ ⟨21,0,0⟩ ⟨20,0,0⟩ ⟨5,0,0⟩ [⟨22,0,0⟩,⟨1,0,0⟩] [⟨526,0,0⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨3,0,0⟩,⟨5,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-738)/256
  have eqn : n = 738 + 256*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨738,256,0⟩ ⟨365,128,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨2,0,0⟩,⟨45,16,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] [⟨4,0,0⟩,⟨11,4,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨9,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨24,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class23 (n : ℕ) (hn : 71 ≤ n) (hr : n % 288 = 10) : HasWitness n := by
  let t := (n-298)/288
  have eqn : n = 298 + 288*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨298,288,0⟩ ⟨49,48,0⟩ ⟨4,0,0⟩ ⟨8,0,0⟩ [⟨6,0,0⟩,⟨12,12,0⟩] [⟨36,0,0⟩,⟨1,1,0⟩,⟨71,0,0⟩,⟨1,0,0⟩,⟨3,4,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class24 (n : ℕ) (hn : 71 ≤ n) (hr : n % 288 = 50) : HasWitness n := by
  by_cases h1 : n=338
  · subst n; exact witness ⟨338,0,0⟩ ⟨9,0,0⟩ ⟨4,0,0⟩ ⟨2,0,0⟩ [⟨37,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] [⟨1410,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-626)/288
  have eqn : n = 626 + 288*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨626,288,0⟩ ⟨105,48,0⟩ ⟨4,0,0⟩ ⟨3,0,0⟩ [⟨5,0,0⟩,⟨1,0,0⟩,⟨25,12,0⟩] [⟨35,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨5,0,0⟩,⟨7,0,0⟩,⟨34,16,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class25 (n : ℕ) (hn : 71 ≤ n) (hr : n % 864 = 34) : HasWitness n := by
  let t := (n-898)/864
  have eqn : n = 898 + 864*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨898,864,0⟩ ⟨443,432,0⟩ ⟨11,0,0⟩ ⟨2,0,0⟩ [⟨2,0,0⟩,⟨36,36,0⟩,⟨1,0,0⟩] [⟨4,0,0⟩,⟨9,9,0⟩,⟨5,0,0⟩,⟨1,0,0⟩,⟨65,64,0⟩,⟨4,0,0⟩,⟨6,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class26 (n : ℕ) (hn : 71 ≤ n) (hr : n % 864 = 42) : HasWitness n := by
  let t := (n-906)/864
  have eqn : n = 906 + 864*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨906,864,0⟩ ⟨149,144,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨6,0,0⟩,⟨12,12,0⟩,⟨2,0,0⟩,⟨2,0,0⟩] [⟨36,0,0⟩,⟨1,1,0⟩,⟨35,0,0⟩,⟨1,0,0⟩,⟨15,16,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class27 (n : ℕ) (hn : 71 ≤ n) (hr : n % 864 = 82) : HasWitness n := by
  by_cases h0 : n=82
  · subst n; exact witness ⟨82,0,0⟩ ⟨53,0,0⟩ ⟨4,0,0⟩ ⟨2,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨1,0,0⟩] [⟨2,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-946)/864
  have eqn : n = 946 + 864*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨946,864,0⟩ ⟨467,432,0⟩ ⟨11,0,0⟩ ⟨2,0,0⟩ [⟨2,0,0⟩,⟨38,36,0⟩,⟨1,0,0⟩] [⟨4,0,0⟩,⟨9,9,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨278,256,0⟩,⟨5,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class28 (n : ℕ) (hn : 71 ≤ n) (hr : n % 864 = 158) : HasWitness n := by
  by_cases h0 : n=158
  · subst n; exact witness ⟨158,0,0⟩ ⟨17,0,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨9,0,0⟩,⟨3,0,0⟩,⟨2,0,0⟩] [⟨86,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨6,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-1022)/864
  have eqn : n = 1022 + 864*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨1022,864,0⟩ ⟨517,432,0⟩ ⟨12,0,0⟩ ⟨53,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨42,36,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨9,9,0⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨75,64,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class29 (n : ℕ) (hn : 71 ≤ n) (hr : n % 864 = 162) : HasWitness n := by
  by_cases h0 : n=162
  · subst n; exact witness ⟨162,0,0⟩ ⟨13,0,0⟩ ⟨6,0,0⟩ ⟨2,0,0⟩ [⟨12,0,0⟩,⟨2,0,0⟩] [⟨155,0,0⟩,⟨3,0,0⟩,⟨2,0,0⟩,⟨4,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-1026)/864
  have eqn : n = 1026 + 864*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨1026,864,0⟩ ⟨169,144,0⟩ ⟨12,0,0⟩ ⟨6,0,0⟩ [⟨6,0,0⟩,⟨14,12,0⟩] [⟨36,0,0⟩,⟨1,1,0⟩,⟨5,0,0⟩,⟨1,0,0⟩,⟨679,576,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class30 (n : ℕ) (hn : 71 ≤ n) (hr : n % 864 = 226) : HasWitness n := by
  let t := (n-226)/864
  have eqn : n = 226 + 864*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨226,864,0⟩ ⟨107,432,0⟩ ⟨11,0,0⟩ ⟨4,0,0⟩ [⟨2,0,0⟩,⟨8,36,0⟩,⟨1,0,0⟩] [⟨4,0,0⟩,⟨2,9,0⟩,⟨5,0,0⟩,⟨1,0,0⟩,⟨15,64,0⟩,⟨2,0,0⟩,⟨6,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class31 (n : ℕ) (hn : 71 ≤ n) (hr : n % 864 = 370) : HasWitness n := by
  let t := (n-370)/864
  have eqn : n = 370 + 864*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨370,864,0⟩ ⟨179,432,0⟩ ⟨11,0,0⟩ ⟨13,0,0⟩ [⟨2,0,0⟩,⟨14,36,0⟩,⟨1,0,0⟩] [⟨4,0,0⟩,⟨3,9,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨107,256,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class32 (n : ℕ) (hn : 71 ≤ n) (hr : n % 864 = 410) : HasWitness n := by
  let t := (n-410)/864
  have eqn : n = 410 + 864*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨410,864,0⟩ ⟨211,432,0⟩ ⟨2,0,0⟩ ⟨16,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨16,36,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨3,9,0⟩,⟨2,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,4,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class33 (n : ℕ) (hn : 71 ≤ n) (hr : n % 864 = 478) : HasWitness n := by
  let t := (n-478)/864
  have eqn : n = 478 + 864*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨478,864,0⟩ ⟨233,432,0⟩ ⟨2,0,0⟩ ⟨5,0,0⟩ [⟨2,0,0⟩,⟨19,36,0⟩,⟨2,0,0⟩,⟨2,0,0⟩] [⟨4,0,0⟩,⟨4,9,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨1,4,0⟩,⟨1,0,0⟩,⟨42,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class34 (n : ℕ) (hn : 71 ≤ n) (hr : n % 864 = 530) : HasWitness n := by
  let t := (n-530)/864
  have eqn : n = 530 + 864*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨530,864,0⟩ ⟨271,432,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨21,36,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨4,9,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨2,4,0⟩,⟨5,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class35 (n : ℕ) (hn : 71 ≤ n) (hr : n % 864 = 594) : HasWitness n := by
  by_cases h0 : n=594
  · subst n; exact witness ⟨594,0,0⟩ ⟨7,0,0⟩ ⟨6,0,0⟩ ⟨3,0,0⟩ [⟨84,0,0⟩,⟨1,0,0⟩] [⟨7200,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=1458
  · subst n; exact witness ⟨1458,0,0⟩ ⟨17,0,0⟩ ⟨4,0,0⟩ ⟨2,0,0⟩ [⟨85,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] [⟨7355,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩,⟨4,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-2322)/864
  have eqn : n = 2322 + 864*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨2322,864,0⟩ ⟨389,144,0⟩ ⟨2,0,0⟩ ⟨3,0,0⟩ [⟨5,0,0⟩,⟨1,0,0⟩,⟨31,12,0⟩,⟨2,0,0⟩,⟨2,0,0⟩] [⟨35,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨96,36,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class36 (n : ℕ) (hn : 71 ≤ n) (hr : n % 864 = 730) : HasWitness n := by
  let t := (n-730)/864
  have eqn : n = 730 + 864*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨730,864,0⟩ ⟨371,432,0⟩ ⟨11,0,0⟩ ⟨43,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨29,36,0⟩,⟨1,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨6,9,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨3,4,0⟩,⟨5,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class37 (n : ℕ) (hn : 71 ≤ n) (hr : n % 1728 = 422) : HasWitness n := by
  by_cases h0 : n=422
  · subst n; exact witness ⟨422,0,0⟩ ⟨9,0,0⟩ ⟨8,0,0⟩ ⟨2,0,0⟩ [⟨46,0,0⟩,⟨1,0,0⟩] [⟨2198,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨5,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=2150
  · subst n; exact witness ⟨2150,0,0⟩ ⟨11,0,0⟩ ⟨5,0,0⟩ ⟨2,0,0⟩ [⟨195,0,0⟩,⟨2,0,0⟩] [⟨38202,0,0⟩,⟨2,0,0⟩,⟨11,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-3878)/1728
  have eqn : n = 3878 + 1728*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨3878,1728,0⟩ ⟨971,432,0⟩ ⟨5,0,0⟩ ⟨107,0,0⟩ [⟨3,0,0⟩,⟨1,0,0⟩,⟨160,72,0⟩,⟨1,0,0⟩] [⟨15,0,0⟩,⟨1,0,0⟩,⟨19,9,0⟩,⟨4,0,0⟩,⟨11,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class38 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2304 = 26) : HasWitness n := by
  by_cases h1 : n=2330
  · subst n; exact witness ⟨2330,0,0⟩ ⟨29,0,0⟩ ⟨9,0,0⟩ ⟨2,0,0⟩ [⟨80,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] [⟨6455,0,0⟩,⟨3,0,0⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨4,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-4634)/2304
  have eqn : n = 4634 + 2304*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨4634,2304,0⟩ ⟨771,384,0⟩ ⟨2,0,0⟩ ⟨8,0,0⟩ [⟨6,0,0⟩,⟨96,48,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] [⟨36,0,0⟩,⟨8,4,0⟩,⟨41,0,0⟩,⟨7,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨6,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class39 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2304 = 70) : HasWitness n := by
  by_cases h1 : n=2374
  · subst n; exact witness ⟨2374,0,0⟩ ⟨7,0,0⟩ ⟨7,0,0⟩ ⟨6,0,0⟩ [⟨339,0,0⟩] [⟨115017,0,0⟩,⟨1,0,0⟩,⟨7,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-4678)/2304
  have eqn : n = 4678 + 2304*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨4678,2304,0⟩ ⟨1755,864,0⟩ ⟨5,0,0⟩ ⟨11,0,0⟩ [⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨96,48,0⟩,⟨1,0,0⟩] [⟨7,0,0⟩,⟨9,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨11,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨17,9,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class40 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2304 = 646) : HasWitness n := by
  by_cases h0 : n=646
  · subst n; exact witness ⟨646,0,0⟩ ⟨7,0,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨92,0,0⟩,⟨3,0,0⟩] [⟨8516,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨7,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-2950)/2304
  have eqn : n = 2950 + 2304*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨2950,2304,0⟩ ⟨1107,864,0⟩ ⟨5,0,0⟩ ⟨11,0,0⟩ [⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨60,48,0⟩,⟨1,0,0⟩] [⟨7,0,0⟩,⟨9,0,0⟩,⟨1,1,0⟩,⟨5,0,0⟩,⟨1,0,0⟩,⟨6,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨10,9,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class41 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2304 = 710) : HasWitness n := by
  by_cases h0 : n=710
  · subst n; exact witness ⟨710,0,0⟩ ⟨39,0,0⟩ ⟨7,0,0⟩ ⟨2,0,0⟩ [⟨18,0,0⟩,⟨4,0,0⟩,⟨1,0,0⟩] [⟨331,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨10,0,0⟩,⟨6,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=3014
  · subst n; exact witness ⟨3014,0,0⟩ ⟨9,0,0⟩ ⟨8,0,0⟩ ⟨2,0,0⟩ [⟨334,0,0⟩,⟨1,0,0⟩] [⟨112150,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨5,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-5318)/2304
  have eqn : n = 5318 + 2304*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨5318,2304,0⟩ ⟨1995,864,0⟩ ⟨6,0,0⟩ ⟨3,0,0⟩ [⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨110,48,0⟩] [⟨7,0,0⟩,⟨9,0,0⟩,⟨2,1,0⟩,⟨5,0,0⟩,⟨24,0,0⟩,⟨18,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class42 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2304 = 754) : HasWitness n := by
  by_cases h0 : n=754
  · subst n; exact witness ⟨754,0,0⟩ ⟨5,0,0⟩ ⟨4,0,0⟩ ⟨2,0,0⟩ [⟨150,0,0⟩,⟨1,0,0⟩] [⟨22740,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=3058
  · subst n; exact witness ⟨3058,0,0⟩ ⟨13,0,0⟩ ⟨3,0,0⟩ ⟨2,0,0⟩ [⟨235,0,0⟩,⟨4,0,0⟩] [⟨55333,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨16,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-5362)/2304
  have eqn : n = 5362 + 2304*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨5362,2304,0⟩ ⟨895,384,0⟩ ⟨7,0,0⟩ ⟨127,0,0⟩ [⟨5,0,0⟩,⟨1,0,0⟩,⟨110,48,0⟩,⟨1,0,0⟩] [⟨35,0,0⟩,⟨1,0,0⟩,⟨8,4,0⟩,⟨3,0,0⟩,⟨31,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class43 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2304 = 806) : HasWitness n := by
  by_cases h0 : n=806
  · subst n; exact witness ⟨806,0,0⟩ ⟨7,0,0⟩ ⟨7,0,0⟩ ⟨6,0,0⟩ [⟨115,0,0⟩] [⟨13257,0,0⟩,⟨1,0,0⟩,⟨7,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=3110
  · subst n; exact witness ⟨3110,0,0⟩ ⟨27,0,0⟩ ⟨2,0,0⟩ ⟨10,0,0⟩ [⟨115,0,0⟩,⟨5,0,0⟩,⟨2,0,0⟩] [⟨13267,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨7,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-5414)/2304
  have eqn : n = 5414 + 2304*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨5414,2304,0⟩ ⟨2031,864,0⟩ ⟨6,0,0⟩ ⟨3,0,0⟩ [⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨112,48,0⟩] [⟨7,0,0⟩,⟨9,0,0⟩,⟨2,1,0⟩,⟨4,0,0⟩,⟨6,0,0⟩,⟨91,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class44 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2304 = 826) : HasWitness n := by
  by_cases h0 : n=826
  · subst n; exact witness ⟨826,0,0⟩ ⟨27,0,0⟩ ⟨5,0,0⟩ ⟨2,0,0⟩ [⟨30,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩] [⟨935,0,0⟩,⟨1,0,0⟩,⟨9,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=3130
  · subst n; exact witness ⟨3130,0,0⟩ ⟨9,0,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨347,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] [⟨120949,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-5434)/2304
  have eqn : n = 5434 + 2304*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨5434,2304,0⟩ ⟨907,384,0⟩ ⟨2,0,0⟩ ⟨25,0,0⟩ [⟨5,0,0⟩,⟨1,0,0⟩,⟨112,48,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] [⟨35,0,0⟩,⟨1,0,0⟩,⟨8,4,0⟩,⟨2,0,0⟩,⟨5,0,0⟩,⟨25,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class45 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2304 = 1130) : HasWitness n := by
  by_cases h0 : n=1130
  · subst n; exact witness ⟨1130,0,0⟩ ⟨19,0,0⟩ ⟨9,0,0⟩ ⟨8,0,0⟩ [⟨59,0,0⟩,⟨2,0,0⟩] [⟨3537,0,0⟩,⟨8,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-3434)/2304
  have eqn : n = 3434 + 2304*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨3434,2304,0⟩ ⟨571,384,0⟩ ⟨2,0,0⟩ ⟨18,0,0⟩ [⟨6,0,0⟩,⟨71,48,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] [⟨36,0,0⟩,⟨5,4,0⟩,⟨1,0,0⟩,⟨15,0,0⟩,⟨1,0,0⟩,⟨16,0,0⟩,⟨1,1,0⟩,⟨2,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class46 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2304 = 1222) : HasWitness n := by
  by_cases h0 : n=1222
  · subst n; exact witness ⟨1222,0,0⟩ ⟨43,0,0⟩ ⟨3,0,0⟩ ⟨5,0,0⟩ [⟨28,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] [⟨807,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-3526)/2304
  have eqn : n = 3526 + 2304*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨3526,2304,0⟩ ⟨1323,864,0⟩ ⟨5,0,0⟩ ⟨11,0,0⟩ [⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨72,48,0⟩,⟨1,0,0⟩] [⟨7,0,0⟩,⟨9,0,0⟩,⟨1,1,0⟩,⟨2,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨6,0,0⟩,⟨1,0,0⟩,⟨12,9,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class47 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2304 = 1414) : HasWitness n := by
  by_cases h0 : n=1414
  · subst n; exact witness ⟨1414,0,0⟩ ⟨9,0,0⟩ ⟨9,0,0⟩ ⟨8,0,0⟩ [⟨157,0,0⟩] [⟨24683,0,0⟩,⟨1,0,0⟩,⟨9,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-3718)/2304
  have eqn : n = 3718 + 2304*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨3718,2304,0⟩ ⟨621,384,0⟩ ⟨2,0,0⟩ ⟨4,0,0⟩ [⟨5,0,0⟩,⟨1,0,0⟩,⟨76,48,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] [⟨35,0,0⟩,⟨1,0,0⟩,⟨5,4,0⟩,⟨2,0,0⟩,⟨9,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,1,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨7,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class48 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2304 = 1574) : HasWitness n := by
  by_cases h0 : n=1574
  · subst n; exact witness ⟨1574,0,0⟩ ⟨7,0,0⟩ ⟨6,0,0⟩ ⟨3,0,0⟩ [⟨224,0,0⟩,⟨1,0,0⟩] [⟨50560,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-3878)/2304
  have eqn : n = 3878 + 2304*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨3878,2304,0⟩ ⟨645,384,0⟩ ⟨2,0,0⟩ ⟨6,0,0⟩ [⟨6,0,0⟩,⟨80,48,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] [⟨36,0,0⟩,⟨6,4,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩,⟨7,0,0⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨1,1,0⟩,⟨2,0,0⟩,⟨10,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class49 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2304 = 1850) : HasWitness n := by
  by_cases h0 : n=1850
  · subst n; exact witness ⟨1850,0,0⟩ ⟨13,0,0⟩ ⟨4,0,0⟩ ⟨3,0,0⟩ [⟨142,0,0⟩,⟨3,0,0⟩] [⟨20251,0,0⟩,⟨2,0,0⟩,⟨11,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-4154)/2304
  have eqn : n = 4154 + 2304*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨4154,2304,0⟩ ⟨691,384,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨6,0,0⟩,⟨86,48,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] [⟨36,0,0⟩,⟨7,4,0⟩,⟨5,0,0⟩,⟨4,0,0⟩,⟨4,0,0⟩,⟨3,0,0⟩,⟨1,1,0⟩,⟨2,0,0⟩,⟨31,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class50 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2304 = 1990) : HasWitness n := by
  by_cases h0 : n=1990
  · subst n; exact witness ⟨1990,0,0⟩ ⟨107,0,0⟩ ⟨21,0,0⟩ ⟨2,0,0⟩ [⟨18,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩] [⟨345,0,0⟩,⟨1,0,0⟩,⟨8,0,0⟩,⟨7,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-4294)/2304
  have eqn : n = 4294 + 2304*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨4294,2304,0⟩ ⟨717,384,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨5,0,0⟩,⟨1,0,0⟩,⟨88,48,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] [⟨35,0,0⟩,⟨1,0,0⟩,⟨6,4,0⟩,⟨2,0,0⟩,⟨9,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨31,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class51 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2304 = 2266) : HasWitness n := by
  by_cases h0 : n=2266
  · subst n; exact witness ⟨2266,0,0⟩ ⟨13,0,0⟩ ⟨4,0,0⟩ ⟨4,0,0⟩ [⟨174,0,0⟩,⟨3,0,0⟩] [⟨30383,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-4570)/2304
  have eqn : n = 4570 + 2304*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨4570,2304,0⟩ ⟨763,384,0⟩ ⟨2,0,0⟩ ⟨6,0,0⟩ [⟨5,0,0⟩,⟨1,0,0⟩,⟨94,48,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] [⟨35,0,0⟩,⟨1,0,0⟩,⟨6,4,0⟩,⟨1,0,0⟩,⟨21,0,0⟩,⟨6,0,0⟩,⟨2,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨10,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class52 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2592 = 1562) : HasWitness n := by
  by_cases h0 : n=1562
  · subst n; exact witness ⟨1562,0,0⟩ ⟨13,0,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨120,0,0⟩,⟨6,0,0⟩] [⟨14436,0,0⟩,⟨1,0,0⟩,⟨17,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=4154
  · subst n; exact witness ⟨4154,0,0⟩ ⟨5,0,0⟩ ⟨4,0,0⟩ ⟨2,0,0⟩ [⟨830,0,0⟩,⟨1,0,0⟩] [⟨690228,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-6746)/2592
  have eqn : n = 6746 + 2592*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨6746,2592,0⟩ ⟨375,144,0⟩ ⟨3,0,0⟩ ⟨666,256,0⟩ [⟨17,0,0⟩,⟨1,0,0⟩,⟨92,36,0⟩,⟨1,0,0⟩] [⟨323,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨7,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class53 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2592 = 1850) : HasWitness n := by
  by_cases h0 : n=1850
  · subst n; exact witness ⟨1850,0,0⟩ ⟨13,0,0⟩ ⟨4,0,0⟩ ⟨3,0,0⟩ [⟨142,0,0⟩,⟨3,0,0⟩] [⟨20251,0,0⟩,⟨2,0,0⟩,⟨11,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=4442
  · subst n; exact witness ⟨4442,0,0⟩ ⟨5,0,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨888,0,0⟩,⟨2,0,0⟩] [⟨789254,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-7034)/2592
  have eqn : n = 7034 + 2592*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨7034,2592,0⟩ ⟨391,144,0⟩ ⟨3,0,0⟩ ⟨694,256,0⟩ [⟨17,0,0⟩,⟨1,0,0⟩,⟨96,36,0⟩,⟨1,0,0⟩] [⟨323,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨10,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class54 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 98) : HasWitness n := by
  by_cases h0 : n=98
  · subst n; exact witness ⟨98,0,0⟩ ⟨9,0,0⟩ ⟨8,0,0⟩ ⟨2,0,0⟩ [⟨10,0,0⟩,⟨1,0,0⟩] [⟨118,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨5,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=7010
  · subst n; exact witness ⟨7010,0,0⟩ ⟨61,0,0⟩ ⟨5,0,0⟩ ⟨2,0,0⟩ [⟨114,0,0⟩,⟨1,0,0⟩,⟨11,0,0⟩] [⟨13206,0,0⟩,⟨6,0,0⟩,⟨2,0,0⟩,⟨13,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-13922)/6912
  have eqn : n = 13922 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨13922,6912,0⟩ ⟨6949,3456,0⟩ ⟨2,0,0⟩ ⟨4,0,0⟩ [⟨2,0,0⟩,⟨289,144,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩] [⟨4,0,0⟩,⟨72,36,0⟩,⟨3,0,0⟩,⟨10,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨54,0,0⟩,⟨5,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class55 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 442) : HasWitness n := by
  by_cases h0 : n=442
  · subst n; exact witness ⟨442,0,0⟩ ⟨5,0,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨88,0,0⟩,⟨2,0,0⟩] [⟨7814,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=7354
  · subst n; exact witness ⟨7354,0,0⟩ ⟨5,0,0⟩ ⟨4,0,0⟩ ⟨2,0,0⟩ [⟨1470,0,0⟩,⟨1,0,0⟩] [⟨2163252,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-14266)/6912
  have eqn : n = 14266 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨14266,6912,0⟩ ⟨7145,3456,0⟩ ⟨3,0,0⟩ ⟨4,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨296,144,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨73,36,0⟩,⟨2,0,0⟩,⟨23,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨42,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class56 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 810) : HasWitness n := by
  by_cases h0 : n=810
  · subst n; exact witness ⟨810,0,0⟩ ⟨31,0,0⟩ ⟨3,0,0⟩ ⟨10,0,0⟩ [⟨26,0,0⟩,⟨7,0,0⟩,⟨1,0,0⟩] [⟨682,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨8,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-7722)/6912
  have eqn : n = 7722 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨7722,6912,0⟩ ⟨1291,1152,0⟩ ⟨4,0,0⟩ ⟨15,0,0⟩ [⟨5,0,0⟩,⟨1,0,0⟩,⟨52,48,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] [⟨35,0,0⟩,⟨1,0,0⟩,⟨3,4,0⟩,⟨2,0,0⟩,⟨23,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨9,9,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class57 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 818) : HasWitness n := by
  by_cases h0 : n=818
  · subst n; exact witness ⟨818,0,0⟩ ⟨7,0,0⟩ ⟨6,0,0⟩ ⟨2,0,0⟩ [⟨116,0,0⟩,⟨1,0,0⟩] [⟨13655,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨4,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=7730
  · subst n; exact witness ⟨7730,0,0⟩ ⟨23,0,0⟩ ⟨2,0,0⟩ ⟨10,0,0⟩ [⟨336,0,0⟩,⟨11,0,0⟩] [⟨112954,0,0⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-14642)/6912
  have eqn : n = 14642 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨14642,6912,0⟩ ⟨7333,3456,0⟩ ⟨2,0,0⟩ ⟨3,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨304,144,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨75,36,0⟩,⟨2,0,0⟩,⟨4,0,0⟩,⟨3,0,0⟩,⟨3,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨2,0,0⟩,⟨44,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class58 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 834) : HasWitness n := by
  by_cases h0 : n=834
  · subst n; exact witness ⟨834,0,0⟩ ⟨23,0,0⟩ ⟨5,0,0⟩ ⟨3,0,0⟩ [⟨36,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] [⟨1314,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=7746
  · subst n; exact witness ⟨7746,0,0⟩ ⟨13,0,0⟩ ⟨2,0,0⟩ ⟨4,0,0⟩ [⟨595,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩] [⟨355032,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-14658)/6912
  have eqn : n = 14658 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨14658,6912,0⟩ ⟨611,288,0⟩ ⟨5,0,0⟩ ⟨5,0,0⟩ [⟨23,0,0⟩,⟨1,0,0⟩,⟨100,48,0⟩,⟨1,0,0⟩] [⟨575,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨8,0,0⟩,⟨5,0,0⟩,⟨55,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨7,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class59 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 970) : HasWitness n := by
  by_cases h0 : n=970
  · subst n; exact witness ⟨970,0,0⟩ ⟨23,0,0⟩ ⟨3,0,0⟩ ⟨14,0,0⟩ [⟨42,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩] [⟨1778,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=7882
  · subst n; exact witness ⟨7882,0,0⟩ ⟨27,0,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨291,0,0⟩,⟨1,0,0⟩,⟨12,0,0⟩] [⟨85220,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨15,0,0⟩,⟨1,0,0⟩,⟨4,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-14794)/6912
  have eqn : n = 14794 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨14794,6912,0⟩ ⟨7409,3456,0⟩ ⟨3,0,0⟩ ⟨20,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨307,144,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨76,36,0⟩,⟨4,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨7,0,0⟩,⟨2,0,0⟩,⟨4,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class60 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 1122) : HasWitness n := by
  by_cases h0 : n=1122
  · subst n; exact witness ⟨1122,0,0⟩ ⟨53,0,0⟩ ⟨8,0,0⟩ ⟨2,0,0⟩ [⟨21,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩] [⟨448,0,0⟩,⟨6,0,0⟩,⟨4,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨15,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=8034
  · subst n; exact witness ⟨8034,0,0⟩ ⟨115,0,0⟩ ⟨3,0,0⟩ ⟨90,0,0⟩ [⟨69,0,0⟩,⟨1,0,0⟩,⟨6,0,0⟩,⟨5,0,0⟩] [⟨4880,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-14946)/6912
  have eqn : n = 14946 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨14946,6912,0⟩ ⟨623,288,0⟩ ⟨5,0,0⟩ ⟨5,0,0⟩ [⟨23,0,0⟩,⟨1,0,0⟩,⟨102,48,0⟩,⟨1,0,0⟩] [⟨575,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨6,0,0⟩,⟨8,0,0⟩,⟨1,0,0⟩,⟨41,0,0⟩,⟨2,1,0⟩,⟨7,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class61 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 1126) : HasWitness n := by
  by_cases h0 : n=1126
  · subst n; exact witness ⟨1126,0,0⟩ ⟨31,0,0⟩ ⟨10,0,0⟩ ⟨3,0,0⟩ [⟨36,0,0⟩,⟨3,0,0⟩] [⟨1319,0,0⟩,⟨3,0,0⟩,⟨31,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=8038
  · subst n; exact witness ⟨8038,0,0⟩ ⟨55,0,0⟩ ⟨7,0,0⟩ ⟨4,0,0⟩ [⟨146,0,0⟩,⟨6,0,0⟩,⟨1,0,0⟩] [⟨21358,0,0⟩,⟨2,0,0⟩,⟨40,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-14950)/6912
  have eqn : n = 14950 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨14950,6912,0⟩ ⟨7487,3456,0⟩ ⟨23,0,0⟩ ⟨6,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨310,144,0⟩,⟨1,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨77,36,0⟩,⟨19,0,0⟩,⟨5,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨29,0,0⟩,⟨19,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class62 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 1350) : HasWitness n := by
  by_cases h0 : n=1350
  · subst n; exact witness ⟨1350,0,0⟩ ⟨17,0,0⟩ ⟨3,0,0⟩ ⟨2,0,0⟩ [⟨79,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩] [⟨6306,0,0⟩,⟨4,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-8262)/6912
  have eqn : n = 8262 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨8262,6912,0⟩ ⟨1373,1152,0⟩ ⟨4,0,0⟩ ⟨384,0,0⟩ [⟨6,0,0⟩,⟨57,48,0⟩,⟨4,0,0⟩,⟨1,0,0⟩] [⟨36,0,0⟩,⟨4,4,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨10,9,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class63 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 1446) : HasWitness n := by
  by_cases h0 : n=1446
  · subst n; exact witness ⟨1446,0,0⟩ ⟨11,0,0⟩ ⟨5,0,0⟩ ⟨3,0,0⟩ [⟨131,0,0⟩,⟨2,0,0⟩] [⟨17280,0,0⟩,⟨3,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=8358
  · subst n; exact witness ⟨8358,0,0⟩ ⟨89,0,0⟩ ⟨8,0,0⟩ ⟨5,0,0⟩ [⟨93,0,0⟩,⟨1,0,0⟩,⟨10,0,0⟩] [⟨8819,0,0⟩,⟨9,0,0⟩,⟨6,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-15270)/6912
  have eqn : n = 15270 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨15270,6912,0⟩ ⟨2549,1152,0⟩ ⟨4,0,0⟩ ⟨67,0,0⟩ [⟨5,0,0⟩,⟨1,0,0⟩,⟨105,48,0⟩,⟨4,0,0⟩,⟨1,0,0⟩] [⟨35,0,0⟩,⟨1,0,0⟩,⟨7,4,0⟩,⟨1,0,0⟩,⟨6,0,0⟩,⟨40,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨4,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class64 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 1698) : HasWitness n := by
  by_cases h0 : n=1698
  · subst n; exact witness ⟨1698,0,0⟩ ⟨149,0,0⟩ ⟨3,0,0⟩ ⟨2,0,0⟩ [⟨11,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨9,0,0⟩] [⟨129,0,0⟩,⟨1,0,0⟩,⟨6,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨17,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=8610
  · subst n; exact witness ⟨8610,0,0⟩ ⟨13,0,0⟩ ⟨4,0,0⟩ ⟨3,0,0⟩ [⟨662,0,0⟩,⟨3,0,0⟩] [⟨438651,0,0⟩,⟨2,0,0⟩,⟨11,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-15522)/6912
  have eqn : n = 15522 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨15522,6912,0⟩ ⟨2591,1152,0⟩ ⟨23,0,0⟩ ⟨4,0,0⟩ [⟨5,0,0⟩,⟨1,0,0⟩,⟨106,48,0⟩,⟨1,0,0⟩] [⟨35,0,0⟩,⟨1,0,0⟩,⟨8,4,0⟩,⟨287,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨71,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class65 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 1702) : HasWitness n := by
  by_cases h0 : n=1702
  · subst n; exact witness ⟨1702,0,0⟩ ⟨13,0,0⟩ ⟨12,0,0⟩ ⟨6,0,0⟩ [⟨130,0,0⟩,⟨1,0,0⟩] [⟨17140,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-8614)/6912
  have eqn : n = 8614 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨8614,6912,0⟩ ⟨4319,3456,0⟩ ⟨23,0,0⟩ ⟨4,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨178,144,0⟩,⟨1,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨44,36,0⟩,⟨19,0,0⟩,⟨5,0,0⟩,⟨1,1,0⟩,⟨19,0,0⟩,⟨1,0,0⟩,⟨42,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class66 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 1978) : HasWitness n := by
  by_cases h0 : n=1978
  · subst n; exact witness ⟨1978,0,0⟩ ⟨7,0,0⟩ ⟨3,0,0⟩ ⟨2,0,0⟩ [⟨282,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] [⟨79846,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=8890
  · subst n; exact witness ⟨8890,0,0⟩ ⟨27,0,0⟩ ⟨6,0,0⟩ ⟨7,0,0⟩ [⟨329,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] [⟨108411,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨15,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-15802)/6912
  have eqn : n = 15802 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨15802,6912,0⟩ ⟨7913,3456,0⟩ ⟨3,0,0⟩ ⟨2,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨328,144,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨81,36,0⟩,⟨2,0,0⟩,⟨23,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨2,0,0⟩,⟨42,0,0⟩,⟨4,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class67 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 2106) : HasWitness n := by
  let t := (n-2106)/6912
  have eqn : n = 2106 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨2106,6912,0⟩ ⟨347,1152,0⟩ ⟨2,0,0⟩ ⟨8,0,0⟩ [⟨6,0,0⟩,⟨14,48,0⟩,⟨2,0,0⟩,⟨5,0,0⟩] [⟨36,0,0⟩,⟨1,4,0⟩,⟨5,0,0⟩,⟨19,0,0⟩,⟨2,9,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨13,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class68 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 2214) : HasWitness n := by
  by_cases h0 : n=2214
  · subst n; exact witness ⟨2214,0,0⟩ ⟨7,0,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨316,0,0⟩,⟨3,0,0⟩] [⟨100036,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨7,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-9126)/6912
  have eqn : n = 9126 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨9126,6912,0⟩ ⟨1525,1152,0⟩ ⟨2,0,0⟩ ⟨4,0,0⟩ [⟨5,0,0⟩,⟨1,0,0⟩,⟨62,48,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩] [⟨35,0,0⟩,⟨1,0,0⟩,⟨4,4,0⟩,⟨3,0,0⟩,⟨3,0,0⟩,⟨4,0,0⟩,⟨2,0,0⟩,⟨11,9,0⟩,⟨2,0,0⟩,⟨4,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨4,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class69 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 2278) : HasWitness n := by
  by_cases h0 : n=2278
  · subst n; exact witness ⟨2278,0,0⟩ ⟨47,0,0⟩ ⟨3,0,0⟩ ⟨2,0,0⟩ [⟨48,0,0⟩,⟨2,0,0⟩,⟨7,0,0⟩] [⟨2349,0,0⟩,⟨6,0,0⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨6,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-9190)/6912
  have eqn : n = 9190 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨9190,6912,0⟩ ⟨4607,3456,0⟩ ⟨23,0,0⟩ ⟨3,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨190,144,0⟩,⟨1,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨47,36,0⟩,⟨19,0,0⟩,⟨5,0,0⟩,⟨1,1,0⟩,⟨7,0,0⟩,⟨2,0,0⟩,⟨76,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class70 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 2462) : HasWitness n := by
  by_cases h0 : n=2462
  · subst n; exact witness ⟨2462,0,0⟩ ⟨25,0,0⟩ ⟨12,0,0⟩ ⟨21,0,0⟩ [⟨98,0,0⟩,⟨2,0,0⟩] [⟨9698,0,0⟩,⟨3,0,0⟩,⟨4,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=9374
  · subst n; exact witness ⟨9374,0,0⟩ ⟨13,0,0⟩ ⟨13,0,0⟩ ⟨12,0,0⟩ [⟨721,0,0⟩] [⟨519951,0,0⟩,⟨1,0,0⟩,⟨13,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-16286)/6912
  have eqn : n = 16286 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨16286,6912,0⟩ ⟨8155,3456,0⟩ ⟨4,0,0⟩ ⟨4,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨338,144,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨84,36,0⟩,⟨95,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨35,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class71 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 2498) : HasWitness n := by
  by_cases h0 : n=2498
  · subst n; exact witness ⟨2498,0,0⟩ ⟨15,0,0⟩ ⟨7,0,0⟩ ⟨2,0,0⟩ [⟨166,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] [⟨27733,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-9410)/6912
  have eqn : n = 9410 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨9410,6912,0⟩ ⟨4717,3456,0⟩ ⟨2,0,0⟩ ⟨8,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨195,144,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨48,36,0⟩,⟨5,0,0⟩,⟨19,0,0⟩,⟨1,1,0⟩,⟨3,0,0⟩,⟨4,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨7,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class72 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 2538) : HasWitness n := by
  by_cases h0 : n=2538
  · subst n; exact witness ⟨2538,0,0⟩ ⟨49,0,0⟩ ⟨9,0,0⟩ ⟨3,0,0⟩ [⟨51,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] [⟨2682,0,0⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨2,0,0⟩,⟨7,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-9450)/6912
  have eqn : n = 9450 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨9450,6912,0⟩ ⟨1579,1152,0⟩ ⟨4,0,0⟩ ⟨3,0,0⟩ [⟨5,0,0⟩,⟨1,0,0⟩,⟨64,48,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] [⟨35,0,0⟩,⟨1,0,0⟩,⟨4,4,0⟩,⟨2,0,0⟩,⟨23,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨11,9,0⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class73 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 2698) : HasWitness n := by
  by_cases h0 : n=2698
  · subst n; exact witness ⟨2698,0,0⟩ ⟨37,0,0⟩ ⟨3,0,0⟩ ⟨3,0,0⟩ [⟨72,0,0⟩,⟨1,0,0⟩,⟨11,0,0⟩] [⟨5317,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩,⟨12,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-9610)/6912
  have eqn : n = 9610 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨9610,6912,0⟩ ⟨4793,3456,0⟩ ⟨3,0,0⟩ ⟨2,0,0⟩ [⟨2,0,0⟩,⟨199,144,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩] [⟨4,0,0⟩,⟨49,36,0⟩,⟨1,0,0⟩,⟨6,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,1,0⟩,⟨314,0,0⟩,⟨5,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class74 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 2970) : HasWitness n := by
  by_cases h0 : n=2970
  · subst n; exact witness ⟨2970,0,0⟩ ⟨13,0,0⟩ ⟨6,0,0⟩ ⟨3,0,0⟩ [⟨228,0,0⟩,⟨2,0,0⟩] [⟨52194,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨13,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-9882)/6912
  have eqn : n = 9882 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨9882,6912,0⟩ ⟨1651,1152,0⟩ ⟨4,0,0⟩ ⟨7,0,0⟩ [⟨5,0,0⟩,⟨1,0,0⟩,⟨67,48,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] [⟨35,0,0⟩,⟨1,0,0⟩,⟨4,4,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨12,9,0⟩,⟨8,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class75 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 3038) : HasWitness n := by
  by_cases h0 : n=3038
  · subst n; exact witness ⟨3038,0,0⟩ ⟨11,0,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨276,0,0⟩,⟨5,0,0⟩] [⟨76276,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨11,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=9950
  · subst n; exact witness ⟨9950,0,0⟩ ⟨13,0,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨765,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] [⟨585813,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-16862)/6912
  have eqn : n = 16862 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨16862,6912,0⟩ ⟨8443,3456,0⟩ ⟨4,0,0⟩ ⟨3,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨350,144,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨87,36,0⟩,⟨95,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨2,0,0⟩,⟨4,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨15,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class76 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 3074) : HasWitness n := by
  by_cases h0 : n=3074
  · subst n; exact witness ⟨3074,0,0⟩ ⟨15,0,0⟩ ⟨14,0,0⟩ ⟨2,0,0⟩ [⟨204,0,0⟩,⟨1,0,0⟩] [⟨41997,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨24,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-9986)/6912
  have eqn : n = 9986 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨9986,6912,0⟩ ⟨5005,3456,0⟩ ⟨2,0,0⟩ ⟨5,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨207,144,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨51,36,0⟩,⟨5,0,0⟩,⟨19,0,0⟩,⟨1,1,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨6,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨9,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class77 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 3426) : HasWitness n := by
  by_cases h0 : n=3426
  · subst n; exact witness ⟨3426,0,0⟩ ⟨17,0,0⟩ ⟨8,0,0⟩ ⟨2,0,0⟩ [⟨201,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] [⟨40614,0,0⟩,⟨9,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=10338
  · subst n; exact witness ⟨10338,0,0⟩ ⟨31,0,0⟩ ⟨15,0,0⟩ ⟨7,0,0⟩ [⟨333,0,0⟩,⟨2,0,0⟩] [⟨111211,0,0⟩,⟨2,0,0⟩,⟨31,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-17250)/6912
  have eqn : n = 17250 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨17250,6912,0⟩ ⟨2879,1152,0⟩ ⟨23,0,0⟩ ⟨2,0,0⟩ [⟨5,0,0⟩,⟨1,0,0⟩,⟨118,48,0⟩,⟨1,0,0⟩] [⟨35,0,0⟩,⟨1,0,0⟩,⟨9,4,0⟩,⟨287,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨287,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class78 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 3430) : HasWitness n := by
  by_cases h0 : n=3430
  · subst n; exact witness ⟨3430,0,0⟩ ⟨43,0,0⟩ ⟨3,0,0⟩ ⟨2,0,0⟩ [⟨79,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨3,0,0⟩] [⟨6362,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-10342)/6912
  have eqn : n = 10342 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨10342,6912,0⟩ ⟨5183,3456,0⟩ ⟨23,0,0⟩ ⟨2,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨214,144,0⟩,⟨1,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨53,36,0⟩,⟨19,0,0⟩,⟨5,0,0⟩,⟨1,1,0⟩,⟨3,0,0⟩,⟨3,0,0⟩,⟨172,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class79 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 3610) : HasWitness n := by
  by_cases h0 : n=3610
  · subst n; exact witness ⟨3610,0,0⟩ ⟨11,0,0⟩ ⟨2,0,0⟩ ⟨3,0,0⟩ [⟨328,0,0⟩,⟨5,0,0⟩] [⟨107703,0,0⟩,⟨3,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-10522)/6912
  have eqn : n = 10522 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨10522,6912,0⟩ ⟨5273,3456,0⟩ ⟨3,0,0⟩ ⟨5,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨218,144,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨53,36,0⟩,⟨1,0,0⟩,⟨95,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨17,0,0⟩,⟨1,0,0⟩,⟨7,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class80 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 3750) : HasWitness n := by
  by_cases h0 : n=3750
  · subst n; exact witness ⟨3750,0,0⟩ ⟨41,0,0⟩ ⟨3,0,0⟩ ⟨9,0,0⟩ [⟨91,0,0⟩,⟨2,0,0⟩,⟨6,0,0⟩] [⟨8365,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨17,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-10662)/6912
  have eqn : n = 10662 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨10662,6912,0⟩ ⟨1781,1152,0⟩ ⟨4,0,0⟩ ⟨67,0,0⟩ [⟨5,0,0⟩,⟨1,0,0⟩,⟨73,48,0⟩,⟨4,0,0⟩,⟨1,0,0⟩] [⟨35,0,0⟩,⟨1,0,0⟩,⟨5,4,0⟩,⟨5,0,0⟩,⟨4,0,0⟩,⟨4,0,0⟩,⟨3,0,0⟩,⟨1,1,0⟩,⟨4,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class81 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 3938) : HasWitness n := by
  by_cases h0 : n=3938
  · subst n; exact witness ⟨3938,0,0⟩ ⟨7,0,0⟩ ⟨3,0,0⟩ ⟨2,0,0⟩ [⟨562,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] [⟨316486,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=10850
  · subst n; exact witness ⟨10850,0,0⟩ ⟨29,0,0⟩ ⟨4,0,0⟩ ⟨2,0,0⟩ [⟨374,0,0⟩,⟨7,0,0⟩] [⟨139979,0,0⟩,⟨5,0,0⟩,⟨4,0,0⟩,⟨2,0,0⟩,⟨8,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-17762)/6912
  have eqn : n = 17762 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨17762,6912,0⟩ ⟨8869,3456,0⟩ ⟨2,0,0⟩ ⟨62,0,0⟩ [⟨2,0,0⟩,⟨369,144,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩] [⟨4,0,0⟩,⟨92,36,0⟩,⟨3,0,0⟩,⟨10,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨8,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class82 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 3942) : HasWitness n := by
  let t := (n-3942)/6912
  have eqn : n = 3942 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨3942,6912,0⟩ ⟨661,1152,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨5,0,0⟩,⟨1,0,0⟩,⟨26,48,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩] [⟨35,0,0⟩,⟨1,0,0⟩,⟨1,4,0⟩,⟨3,0,0⟩,⟨3,0,0⟩,⟨4,0,0⟩,⟨2,0,0⟩,⟨4,9,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨18,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class83 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 3994) : HasWitness n := by
  by_cases h0 : n=3994
  · subst n; exact witness ⟨3994,0,0⟩ ⟨13,0,0⟩ ⟨3,0,0⟩ ⟨3,0,0⟩ [⟨307,0,0⟩,⟨4,0,0⟩] [⟨94390,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨13,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-10906)/6912
  have eqn : n = 10906 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨10906,6912,0⟩ ⟨5465,3456,0⟩ ⟨3,0,0⟩ ⟨4,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨226,144,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨55,36,0⟩,⟨1,0,0⟩,⟨95,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨8,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨4,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class84 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 4138) : HasWitness n := by
  by_cases h0 : n=4138
  · subst n; exact witness ⟨4138,0,0⟩ ⟨7,0,0⟩ ⟨7,0,0⟩ ⟨6,0,0⟩ [⟨591,0,0⟩] [⟨349449,0,0⟩,⟨1,0,0⟩,⟨7,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=11050
  · subst n; exact witness ⟨11050,0,0⟩ ⟨77,0,0⟩ ⟨38,0,0⟩ ⟨5,0,0⟩ [⟨143,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] [⟨20594,0,0⟩,⟨8,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨11,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-17962)/6912
  have eqn : n = 17962 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨17962,6912,0⟩ ⟨8993,3456,0⟩ ⟨3,0,0⟩ ⟨138,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨373,144,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨92,36,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨4,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class85 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 4418) : HasWitness n := by
  by_cases h0 : n=4418
  · subst n; exact witness ⟨4418,0,0⟩ ⟨29,0,0⟩ ⟨9,0,0⟩ ⟨2,0,0⟩ [⟨152,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] [⟨23208,0,0⟩,⟨1,0,0⟩,⟨17,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨4,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-11330)/6912
  have eqn : n = 11330 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨11330,6912,0⟩ ⟨5677,3456,0⟩ ⟨2,0,0⟩ ⟨17,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨235,144,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨58,36,0⟩,⟨5,0,0⟩,⟨19,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class86 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 4714) : HasWitness n := by
  by_cases h0 : n=4714
  · subst n; exact witness ⟨4714,0,0⟩ ⟨19,0,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨248,0,0⟩,⟨9,0,0⟩] [⟨61556,0,0⟩,⟨4,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨19,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=11626
  · subst n; exact witness ⟨11626,0,0⟩ ⟨11,0,0⟩ ⟨10,0,0⟩ ⟨5,0,0⟩ [⟨1056,0,0⟩,⟨1,0,0⟩] [⟨1117056,0,0⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-18538)/6912
  have eqn : n = 18538 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨18538,6912,0⟩ ⟨9281,3456,0⟩ ⟨3,0,0⟩ ⟨11,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨385,144,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨95,36,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨12,0,0⟩,⟨24,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class87 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 4762) : HasWitness n := by
  by_cases h0 : n=4762
  · subst n; exact witness ⟨4762,0,0⟩ ⟨7,0,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨680,0,0⟩,⟨3,0,0⟩] [⟨462788,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨7,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-11674)/6912
  have eqn : n = 11674 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨11674,6912,0⟩ ⟨5849,3456,0⟩ ⟨3,0,0⟩ ⟨2,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨242,144,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨59,36,0⟩,⟨1,0,0⟩,⟨95,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨7,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨7,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class88 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 4802) : HasWitness n := by
  by_cases h0 : n=4802
  · subst n; exact witness ⟨4802,0,0⟩ ⟨33,0,0⟩ ⟨16,0,0⟩ ⟨2,0,0⟩ [⟨145,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] [⟨21174,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨14,0,0⟩,⟨2,0,0⟩,⟨5,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-11714)/6912
  have eqn : n = 11714 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨11714,6912,0⟩ ⟨5869,3456,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨243,144,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨60,36,0⟩,⟨5,0,0⟩,⟨19,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨3,0,0⟩,⟨8,0,0⟩,⟨4,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class89 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 5290) : HasWitness n := by
  by_cases h0 : n=5290
  · subst n; exact witness ⟨5290,0,0⟩ ⟨11,0,0⟩ ⟨10,0,0⟩ ⟨2,0,0⟩ [⟨480,0,0⟩,⟨1,0,0⟩] [⟨231273,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨6,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-12202)/6912
  have eqn : n = 12202 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨12202,6912,0⟩ ⟨6113,3456,0⟩ ⟨3,0,0⟩ ⟨5,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨253,144,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨62,36,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨150,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class90 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 5338) : HasWitness n := by
  by_cases h0 : n=5338
  · subst n; exact witness ⟨5338,0,0⟩ ⟨21,0,0⟩ ⟨4,0,0⟩ ⟨4,0,0⟩ [⟨254,0,0⟩,⟨5,0,0⟩] [⟨64612,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨21,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-12250)/6912
  have eqn : n = 12250 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨12250,6912,0⟩ ⟨6137,3456,0⟩ ⟨3,0,0⟩ ⟨2,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨254,144,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨62,36,0⟩,⟨1,0,0⟩,⟨95,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨4,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨8,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class91 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 5630) : HasWitness n := by
  by_cases h0 : n=5630
  · subst n; exact witness ⟨5630,0,0⟩ ⟨11,0,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨511,0,0⟩,⟨1,0,0⟩,⟨4,0,0⟩] [⟨261957,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-12542)/6912
  have eqn : n = 12542 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨12542,6912,0⟩ ⟨6283,3456,0⟩ ⟨4,0,0⟩ ⟨6,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨260,144,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨64,36,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨23,0,0⟩,⟨2,0,0⟩,⟨1,1,0⟩,⟨3,0,0⟩,⟨16,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class92 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 5722) : HasWitness n := by
  by_cases h0 : n=5722
  · subst n; exact witness ⟨5722,0,0⟩ ⟨9,0,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨635,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] [⟨404213,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-12634)/6912
  have eqn : n = 12634 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨12634,6912,0⟩ ⟨6329,3456,0⟩ ⟨3,0,0⟩ ⟨2,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨262,144,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨64,36,0⟩,⟨1,0,0⟩,⟨95,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨7,0,0⟩,⟨1,0,0⟩,⟨17,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class93 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 5794) : HasWitness n := by
  by_cases h0 : n=5794
  · subst n; exact witness ⟨5794,0,0⟩ ⟨19,0,0⟩ ⟨18,0,0⟩ ⟨9,0,0⟩ [⟨304,0,0⟩,⟨1,0,0⟩] [⟨92992,0,0⟩,⟨1,0,0⟩,⟨8,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-12706)/6912
  have eqn : n = 12706 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨12706,6912,0⟩ ⟨6341,3456,0⟩ ⟨4,0,0⟩ ⟨150,0,0⟩ [⟨2,0,0⟩,⟨264,144,0⟩,⟨4,0,0⟩,⟨1,0,0⟩] [⟨4,0,0⟩,⟨65,36,0⟩,⟨1,0,0⟩,⟨95,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class94 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 5990) : HasWitness n := by
  by_cases h0 : n=5990
  · subst n; exact witness ⟨5990,0,0⟩ ⟨31,0,0⟩ ⟨3,0,0⟩ ⟨2,0,0⟩ [⟨193,0,0⟩,⟨4,0,0⟩,⟨2,0,0⟩] [⟨37336,0,0⟩,⟨4,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩,⟨5,0,0⟩,⟨2,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=12902
  · subst n; exact witness ⟨12902,0,0⟩ ⟨27,0,0⟩ ⟨3,0,0⟩ ⟨5,0,0⟩ [⟨477,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩] [⟨228342,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-19814)/6912
  have eqn : n = 19814 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨19814,6912,0⟩ ⟨9895,3456,0⟩ ⟨3,0,0⟩ ⟨7,0,0⟩ [⟨2,0,0⟩,⟨412,144,0⟩,⟨3,0,0⟩,⟨2,0,0⟩] [⟨4,0,0⟩,⟨103,36,0⟩,⟨95,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨7,0,0⟩,⟨53,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class95 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 6146) : HasWitness n := by
  by_cases h0 : n=6146
  · subst n; exact witness ⟨6146,0,0⟩ ⟨19,0,0⟩ ⟨9,0,0⟩ ⟨2,0,0⟩ [⟨323,0,0⟩,⟨2,0,0⟩] [⟨104635,0,0⟩,⟨4,0,0⟩,⟨2,0,0⟩,⟨5,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-13058)/6912
  have eqn : n = 13058 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨13058,6912,0⟩ ⟨6541,3456,0⟩ ⟨2,0,0⟩ ⟨3,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨271,144,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨67,36,0⟩,⟨5,0,0⟩,⟨19,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨5,0,0⟩,⟨4,0,0⟩,⟨1,0,0⟩,⟨7,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class96 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 6566) : HasWitness n := by
  by_cases h0 : n=6566
  · subst n; exact witness ⟨6566,0,0⟩ ⟨33,0,0⟩ ⟨32,0,0⟩ ⟨16,0,0⟩ [⟨198,0,0⟩,⟨1,0,0⟩] [⟨39588,0,0⟩,⟨1,0,0⟩,⟨15,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=13478
  · subst n; exact witness ⟨13478,0,0⟩ ⟨49,0,0⟩ ⟨3,0,0⟩ ⟨15,0,0⟩ [⟨275,0,0⟩,⟨16,0,0⟩] [⟨75658,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨10,0,0⟩,⟨5,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-20390)/6912
  have eqn : n = 20390 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨20390,6912,0⟩ ⟨10183,3456,0⟩ ⟨3,0,0⟩ ⟨23,0,0⟩ [⟨2,0,0⟩,⟨424,144,0⟩,⟨3,0,0⟩,⟨2,0,0⟩] [⟨4,0,0⟩,⟨106,36,0⟩,⟨95,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨23,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class97 (n : ℕ) (hn : 71 ≤ n) (hr : n % 6912 = 6586) : HasWitness n := by
  by_cases h0 : n=6586
  · subst n; exact witness ⟨6586,0,0⟩ ⟨5,0,0⟩ ⟨5,0,0⟩ ⟨4,0,0⟩ [⟨1317,0,0⟩] [⟨1735015,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-13498)/6912
  have eqn : n = 13498 + 6912*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨13498,6912,0⟩ ⟨6761,3456,0⟩ ⟨3,0,0⟩ ⟨8,0,0⟩ [⟨1,0,0⟩,⟨1,0,0⟩,⟨280,144,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩] [⟨3,0,0⟩,⟨1,0,0⟩,⟨69,36,0⟩,⟨2,0,0⟩,⟨23,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨41,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class98 (n : ℕ) (hn : 71 ≤ n) (hr : n % 20736 = 1502) : HasWitness n := by
  by_cases h0 : n=1502
  · subst n; exact witness ⟨1502,0,0⟩ ⟨15,0,0⟩ ⟨2,0,0⟩ ⟨11,0,0⟩ [⟨100,0,0⟩,⟨7,0,0⟩] [⟨10026,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-22238)/20736
  have eqn : n = 22238 + 20736*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨22238,20736,0⟩ ⟨1235,1152,0⟩ ⟨2,0,0⟩ ⟨128,0,0⟩ [⟨18,0,0⟩,⟨154,144,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] [⟨324,0,0⟩,⟨4,4,0⟩,⟨3,0,0⟩,⟨2,0,0⟩,⟨11,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨15,0,0⟩,⟨1,1,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class99 (n : ℕ) (hn : 71 ≤ n) (hr : n % 20736 = 2242) : HasWitness n := by
  by_cases h0 : n=2242
  · subst n; exact witness ⟨2242,0,0⟩ ⟨5,0,0⟩ ⟨2,0,0⟩ ⟨2,0,0⟩ [⟨448,0,0⟩,⟨2,0,0⟩] [⟨201062,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  by_cases h1 : n=22978
  · subst n; exact witness ⟨22978,0,0⟩ ⟨21,0,0⟩ ⟨4,0,0⟩ ⟨4,0,0⟩ [⟨1094,0,0⟩,⟨5,0,0⟩] [⟨1197252,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩,⟨21,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-43714)/20736
  have eqn : n = 43714 + 20736*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨43714,20736,0⟩ ⟨2429,1152,0⟩ ⟨2,0,0⟩ ⟨7,0,0⟩ [⟨17,0,0⟩,⟨1,0,0⟩,⟨302,144,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] [⟨323,0,0⟩,⟨1,0,0⟩,⟨7,4,0⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨111,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨8,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class100 (n : ℕ) (hn : 71 ≤ n) (hr : n % 20736 = 5986) : HasWitness n := by
  by_cases h0 : n=5986
  · subst n; exact witness ⟨5986,0,0⟩ ⟨5,0,0⟩ ⟨5,0,0⟩ ⟨4,0,0⟩ [⟨1197,0,0⟩] [⟨1433287,0,0⟩,⟨1,0,0⟩,⟨5,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-26722)/20736
  have eqn : n = 26722 + 20736*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨26722,20736,0⟩ ⟨1485,1152,0⟩ ⟨2,0,0⟩ ⟨3,0,0⟩ [⟨17,0,0⟩,⟨1,0,0⟩,⟨184,144,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] [⟨323,0,0⟩,⟨1,0,0⟩,⟨4,4,0⟩,⟨6,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨2,0,0⟩,⟨21,0,0⟩,⟨1,1,0⟩,⟨4,0,0⟩,⟨7,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class101 (n : ℕ) (hn : 71 ≤ n) (hr : n % 20736 = 6110) : HasWitness n := by
  by_cases h0 : n=6110
  · subst n; exact witness ⟨6110,0,0⟩ ⟨7,0,0⟩ ⟨6,0,0⟩ ⟨2,0,0⟩ [⟨872,0,0⟩,⟨1,0,0⟩] [⟨761879,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨4,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-26846)/20736
  have eqn : n = 26846 + 20736*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨26846,20736,0⟩ ⟨1491,1152,0⟩ ⟨2,0,0⟩ ⟨128,0,0⟩ [⟨18,0,0⟩,⟨186,144,0⟩,⟨2,0,0⟩,⟨1,0,0⟩] [⟨324,0,0⟩,⟨5,4,0⟩,⟨5,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨21,0,0⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨1,1,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class102 (n : ℕ) (hn : 71 ≤ n) (hr : n % 20736 = 6850) : HasWitness n := by
  by_cases h0 : n=6850
  · subst n; exact witness ⟨6850,0,0⟩ ⟨49,0,0⟩ ⟨9,0,0⟩ ⟨3,0,0⟩ [⟨139,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] [⟨19542,0,0⟩,⟨1,0,0⟩,⟨8,0,0⟩,⟨1,0,0⟩,⟨7,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-27586)/20736
  have eqn : n = 27586 + 20736*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨27586,20736,0⟩ ⟨1533,1152,0⟩ ⟨2,0,0⟩ ⟨7,0,0⟩ [⟨17,0,0⟩,⟨1,0,0⟩,⟨190,144,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] [⟨323,0,0⟩,⟨1,0,0⟩,⟨4,4,0⟩,⟨3,0,0⟩,⟨11,0,0⟩,⟨5,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨1,1,0⟩,⟨8,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class103 (n : ℕ) (hn : 71 ≤ n) (hr : n % 20736 = 9154) : HasWitness n := by
  by_cases h0 : n=9154
  · subst n; exact witness ⟨9154,0,0⟩ ⟨5,0,0⟩ ⟨4,0,0⟩ ⟨2,0,0⟩ [⟨1830,0,0⟩,⟨1,0,0⟩] [⟨3351828,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-29890)/20736
  have eqn : n = 29890 + 20736*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨29890,20736,0⟩ ⟨1661,1152,0⟩ ⟨2,0,0⟩ ⟨7,0,0⟩ [⟨17,0,0⟩,⟨1,0,0⟩,⟨206,144,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] [⟨323,0,0⟩,⟨1,0,0⟩,⟨4,4,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨3,0,0⟩,⟨5,0,0⟩,⟨12,0,0⟩,⟨3,0,0⟩,⟨1,1,0⟩,⟨8,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class104 (n : ℕ) (hn : 71 ≤ n) (hr : n % 20736 = 15202) : HasWitness n := by
  by_cases h0 : n=15202
  · subst n; exact witness ⟨15202,0,0⟩ ⟨15,0,0⟩ ⟨7,0,0⟩ ⟨11,0,0⟩ [⟨1013,0,0⟩,⟨2,0,0⟩] [⟨1027114,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨5,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-35938)/20736
  have eqn : n = 35938 + 20736*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨35938,20736,0⟩ ⟨1997,1152,0⟩ ⟨2,0,0⟩ ⟨3,0,0⟩ [⟨17,0,0⟩,⟨1,0,0⟩,⟨248,144,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] [⟨323,0,0⟩,⟨1,0,0⟩,⟨5,4,0⟩,⟨1,0,0⟩,⟨14,0,0⟩,⟨2,0,0⟩,⟨1,0,0⟩,⟨27,0,0⟩,⟨2,0,0⟩,⟨1,1,0⟩,⟨4,0,0⟩,⟨7,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

theorem class105 (n : ℕ) (hn : 71 ≤ n) (hr : n % 20736 = 20674) : HasWitness n := by
  by_cases h0 : n=20674
  · subst n; exact witness ⟨20674,0,0⟩ ⟨13,0,0⟩ ⟨4,0,0⟩ ⟨18,0,0⟩ [⟨1590,0,0⟩,⟨3,0,0⟩] [⟨2529078,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨3,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) 0
  let t := (n-41410)/20736
  have eqn : n = 41410 + 20736*t := by dsimp [t]; omega
  rw [eqn]
  simpa [HasWitness,Poly.val] using witness ⟨41410,20736,0⟩ ⟨2301,1152,0⟩ ⟨2,0,0⟩ ⟨7,0,0⟩ [⟨17,0,0⟩,⟨1,0,0⟩,⟨286,144,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] [⟨323,0,0⟩,⟨1,0,0⟩,⟨6,4,0⟩,⟨1,0,0⟩,⟨102,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨7,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨8,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩] (by rfl) (by rfl) (by decide) (by decide) t

def classes : List (ℕ × ℕ) := [(9, 4), (18, 2), (54, 6), (54, 12), (54, 26), (54, 36), (81, 8), (81, 14), (81, 17), (81, 37), (81, 52), (108, 18), (108, 30), (108, 102), (256, 30), (256, 34), (256, 62), (256, 114), (256, 130), (256, 146), (256, 190), (256, 210), (256, 226), (288, 10), (288, 50), (864, 34), (864, 42), (864, 82), (864, 158), (864, 162), (864, 226), (864, 370), (864, 410), (864, 478), (864, 530), (864, 594), (864, 730), (1728, 422), (2304, 26), (2304, 70), (2304, 646), (2304, 710), (2304, 754), (2304, 806), (2304, 826), (2304, 1130), (2304, 1222), (2304, 1414), (2304, 1574), (2304, 1850), (2304, 1990), (2304, 2266), (2592, 1562), (2592, 1850), (6912, 98), (6912, 442), (6912, 810), (6912, 818), (6912, 834), (6912, 970), (6912, 1122), (6912, 1126), (6912, 1350), (6912, 1446), (6912, 1698), (6912, 1702), (6912, 1978), (6912, 2106), (6912, 2214), (6912, 2278), (6912, 2462), (6912, 2498), (6912, 2538), (6912, 2698), (6912, 2970), (6912, 3038), (6912, 3074), (6912, 3426), (6912, 3430), (6912, 3610), (6912, 3750), (6912, 3938), (6912, 3942), (6912, 3994), (6912, 4138), (6912, 4418), (6912, 4714), (6912, 4762), (6912, 4802), (6912, 5290), (6912, 5338), (6912, 5630), (6912, 5722), (6912, 5794), (6912, 5990), (6912, 6146), (6912, 6566), (6912, 6586), (20736, 1502), (20736, 2242), (20736, 5986), (20736, 6110), (20736, 6850), (20736, 9154), (20736, 15202), (20736, 20674)]

theorem covered (n : ℕ) (hn : 71 ≤ n)
    (h : ∃ z ∈ classes, n % z.1 = z.2) : HasWitness n := by
  obtain ⟨z,hz,h⟩ := h
  simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact class0 n hn h
  · exact class1 n hn h
  · exact class2 n hn h
  · exact class3 n hn h
  · exact class4 n hn h
  · exact class5 n hn h
  · exact class6 n hn h
  · exact class7 n hn h
  · exact class8 n hn h
  · exact class9 n hn h
  · exact class10 n hn h
  · exact class11 n hn h
  · exact class12 n hn h
  · exact class13 n hn h
  · exact class14 n hn h
  · exact class15 n hn h
  · exact class16 n hn h
  · exact class17 n hn h
  · exact class18 n hn h
  · exact class19 n hn h
  · exact class20 n hn h
  · exact class21 n hn h
  · exact class22 n hn h
  · exact class23 n hn h
  · exact class24 n hn h
  · exact class25 n hn h
  · exact class26 n hn h
  · exact class27 n hn h
  · exact class28 n hn h
  · exact class29 n hn h
  · exact class30 n hn h
  · exact class31 n hn h
  · exact class32 n hn h
  · exact class33 n hn h
  · exact class34 n hn h
  · exact class35 n hn h
  · exact class36 n hn h
  · exact class37 n hn h
  · exact class38 n hn h
  · exact class39 n hn h
  · exact class40 n hn h
  · exact class41 n hn h
  · exact class42 n hn h
  · exact class43 n hn h
  · exact class44 n hn h
  · exact class45 n hn h
  · exact class46 n hn h
  · exact class47 n hn h
  · exact class48 n hn h
  · exact class49 n hn h
  · exact class50 n hn h
  · exact class51 n hn h
  · exact class52 n hn h
  · exact class53 n hn h
  · exact class54 n hn h
  · exact class55 n hn h
  · exact class56 n hn h
  · exact class57 n hn h
  · exact class58 n hn h
  · exact class59 n hn h
  · exact class60 n hn h
  · exact class61 n hn h
  · exact class62 n hn h
  · exact class63 n hn h
  · exact class64 n hn h
  · exact class65 n hn h
  · exact class66 n hn h
  · exact class67 n hn h
  · exact class68 n hn h
  · exact class69 n hn h
  · exact class70 n hn h
  · exact class71 n hn h
  · exact class72 n hn h
  · exact class73 n hn h
  · exact class74 n hn h
  · exact class75 n hn h
  · exact class76 n hn h
  · exact class77 n hn h
  · exact class78 n hn h
  · exact class79 n hn h
  · exact class80 n hn h
  · exact class81 n hn h
  · exact class82 n hn h
  · exact class83 n hn h
  · exact class84 n hn h
  · exact class85 n hn h
  · exact class86 n hn h
  · exact class87 n hn h
  · exact class88 n hn h
  · exact class89 n hn h
  · exact class90 n hn h
  · exact class91 n hn h
  · exact class92 n hn h
  · exact class93 n hn h
  · exact class94 n hn h
  · exact class95 n hn h
  · exact class96 n hn h
  · exact class97 n hn h
  · exact class98 n hn h
  · exact class99 n hn h
  · exact class100 n hn h
  · exact class101 n hn h
  · exact class102 n hn h
  · exact class103 n hn h
  · exact class104 n hn h
  · exact class105 n hn h

#print axioms covered

end A336344Cert.EvenClasses
