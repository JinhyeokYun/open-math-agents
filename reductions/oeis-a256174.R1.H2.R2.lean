import OMAReductions.R_oeis_a256174_R1

/-!
# Doubling the prime-power bound for boomerang fractions

Chai Wah Wu's conjecture at https://oeis.org/A256174. The parent by
@RoaringRagnar gives two equal counts of additions. The positive-run
encoding of @minimumnz and the projection idea of @thehalvo motivate
the present proof. We compress the integer coordinates directly. The
three-run identity is also implicit in @para1lel's short-run work.

Write N = b(b+1) = q m with q = p^e. In a shorter balanced return both
alternating totals must be at least 2q whenever m passes the test below.
The ordinary part works with arbitrary m. The second part continues
through exceptional end blocks at 3 and 7 by cancelling powers of p.
It covers b or b+1 equal to 2·3^e for e ≥ 5 or 2·7^e for e ≥ 3.

For example b = 2·3^(20t+5)-1 and b = 2·7^(20t+3)-1 are new infinite
families. In each case b is 10 modulo 25, larger than 5, and odd.
Neither b nor b+1 is a prime power, three times a prime power, or twice
a power of a prime ≥ 11. Each family contains an infinite subfamily outside
the sufficient fixed-cofactor size bound in @moussan's PR 344096.
Indeed take (r,j,l,h) = (3,5,97,480) or (7,3,137,680). Modulo l² we
have r^h = 1 + c l, with c = 35 or 86 respectively. For each a ≥ 2,
choose 0 ≤ u < l^(a-1) with l^a dividing b = 2·r^(j+h u)-1.
This lifts one digit at a time since (r^h)^(l^i) = 1 + c l^(i+1)
mod l^(i+2), and l divides 2·r^j-1. For any prime p other than l
with b = k p^f, k ≥ l^a so 2(k+1)^(2(k-1)) > 2·7^(5k) > b.
For p = l the cofactor is at least 5. For b+1 the primes are 2 and r.
In each case the large-prime hypothesis fails.

H1 is a non-return theorem that needs neither balance nor a pronic
denominator. H2 asks only about balanced lists, now with a simultaneous
lower bound at all prime powers satisfying that theorem.
-/

namespace OMA.R_oeis_a256174_R1_H2_R2

/-- A prime-power test for a general list of positive runs. -/
def H1 : Prop :=
  let totals := fun (rs : List ℕ) => rs.foldr (fun r (v : ℕ × ℕ) => (v.2+r,v.1)) (0,0)
  let pair := fun (n : ℕ) (rs : List ℕ) => rs.foldr (fun r (v : ℕ × ℕ) => (r*v.1+n*v.2,n*v.1)) (1,1)
  let Safe := fun (p : ℕ) (m : ℤ) =>
      let u := (m : ZMod p)
      (u ≠ 1 ∧ 1+u ≠ 0 ∧ 1+u*u ≠ 0 ∧ 1+u+u*u ≠ 0 ∧ 1-u+u*u ≠ 0) ∨
      (p = 3 ∧ ((∃ w : ℤ, m = 2+243*w) ∨ (∃ w : ℤ, -m = 2+243*w))) ∨
      (p = 7 ∧ ((∃ w : ℤ, m = -2+343*w) ∨ (∃ w : ℤ, -m = -2+343*w)))
  ∀ p e m : ℕ, p.Prime → 0 < m → Safe p m →
  ∀ rs : List ℕ, 4 ≤ rs.length → (∀ r ∈ rs, 0 < r) →
    (totals rs).1 < 2*p^e → (totals rs).2 < 2*p^e →
    (pair (p^e*m) rs).1 ≠ (pair (p^e*m) rs).2

/-- Only lists surviving the simultaneous prime-power lower bounds. -/
def H2 : Prop :=
  let totals := fun (rs : List ℕ) => rs.foldr (fun r (v : ℕ × ℕ) => (v.2+r,v.1)) (0,0)
  let pair := fun (n : ℕ) (rs : List ℕ) => rs.foldr (fun r (v : ℕ × ℕ) => (r*v.1+n*v.2,n*v.1)) (1,1)
  let Safe := fun (p : ℕ) (m : ℤ) =>
      let u := (m : ZMod p)
      (u ≠ 1 ∧ 1+u ≠ 0 ∧ 1+u*u ≠ 0 ∧ 1+u+u*u ≠ 0 ∧ 1-u+u*u ≠ 0) ∨
      (p = 3 ∧ ((∃ w : ℤ, m = 2+243*w) ∨ (∃ w : ℤ, -m = 2+243*w))) ∨
      (p = 7 ∧ ((∃ w : ℤ, m = -2+343*w) ∨ (∃ w : ℤ, -m = -2+343*w)))
  ∀ b : ℕ, 0 < b →
  (∀ p e : ℕ, p.Prime → p^e ∣ b*(b+1) → p^e < b) →
  ∀ rs : List ℕ, 4 ≤ rs.length → (∀ r ∈ rs, 0 < r) →
    (totals rs).1 = (totals rs).2 → (totals rs).1 < b →
    (∀ p e m : ℕ, p.Prime → b*(b+1) = p^e*m → Safe p m → 2*p^e ≤ (totals rs).1) →
    (pair (b*(b+1)) rs).1 ≠ (pair (b*(b+1)) rs).2

section Auxiliary

/-- The multiplier matters when a new addition extends an existing run.
It is preserved by reciprocals and multiplied by n in each extension. -/
private theorem compress (n : ℕ) (hn : 0 < n) (w : List Bool) :
  let counts := fun (w : List Bool) => w.foldl (fun (v : ℕ × ℕ) op => if op then (v.1+1,v.2) else v.swap) (0,0)
  let coords := fun (n : ℕ) (w : List Bool) => w.foldl (fun (v : ℕ × ℕ) op => if op then (n*v.1+v.2,n*v.2) else v.swap) (1,1)
  let orient := fun (f : Bool) (v : ℕ × ℕ) => if f then v.swap else v
  let totals := fun (rs : List ℕ) => rs.foldr (fun r (v : ℕ × ℕ) => (v.2+r,v.1)) (0,0)
  let pair := fun (n : ℕ) (rs : List ℕ) => rs.foldr (fun r (v : ℕ × ℕ) => (r*v.1+n*v.2,n*v.1)) (1,1)
    ∃ (rs : List ℕ) (f : Bool) (k : ℕ), 0 < k ∧ (∀ r ∈ rs, 0 < r) ∧
      counts w = orient f (totals rs) ∧
      coords n w = orient f (k*(pair n rs).1,k*(pair n rs).2) := by
  intro counts coords orient totals pair
  induction w using List.reverseRecOn with
  | nil => exact ⟨[],false,1,by decide,by simp,rfl,rfl⟩
  | append_singleton w op ih =>
    obtain ⟨rs,f,k,hk,hpos,hc,hv⟩ := ih
    have c : counts (w++[op]) =
        if op then ((counts w).1+1,(counts w).2) else (counts w).swap := by
      simp [counts]
    have v : coords n (w++[op]) =
        if op then (n*(coords n w).1+(coords n w).2,n*(coords n w).2)
        else (coords n w).swap := by simp [coords]
    rw [hc] at c
    rw [hv] at v
    cases op
    · refine ⟨rs,!f,k,hk,hpos,?_,?_⟩ <;> cases f <;> simp [c,v,orient]
    · cases f
      · cases rs with
        | nil =>
          refine ⟨[1],false,k,hk,by simp,?_,?_⟩
          · simp [c,totals,orient]
          · simp [v,pair,orient]; constructor <;> ring
        | cons r rs =>
          refine ⟨(r+1)::rs,false,n*k,by positivity,?_,?_,?_⟩
          · simp only [List.forall_mem_cons] at *
            exact ⟨by omega,hpos.2⟩
          · simp [c,totals,orient,Nat.add_assoc]
          · simp [v,pair,orient]; constructor <;> ring
      · refine ⟨1::rs,false,k,hk,by simpa using hpos,?_,?_⟩
        · simp [c,totals,orient]
        · simp [v,pair,orient]; constructor <;> ring

private theorem size (w : List Bool) :
  let counts := fun (w : List Bool) => w.foldl (fun (v : ℕ × ℕ) op => if op then (v.1+1,v.2) else v.swap) (0,0)
  (counts w).1 + (counts w).2 = w.count true := by
  intro counts
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w op ih =>
    dsimp only [counts] at ih ⊢
    cases op <;> simp [List.count_append] <;> omega

/-- Three balanced positive runs r,s,t have s = r+t. A return would force
(t-r)n = rt while n > s². -/
private theorem four {b : ℕ} {rs : List ℕ} (pos : ∀ r ∈ rs, 0 < r) :
  let totals := fun (rs : List ℕ) => rs.foldr (fun r (v : ℕ × ℕ) => (v.2+r,v.1)) (0,0)
  let pair := fun (n : ℕ) (rs : List ℕ) => rs.foldr (fun r (v : ℕ × ℕ) => (r*v.1+n*v.2,n*v.1)) (1,1)
    ∀ (_s : 0 < (totals rs).1) (_bal : (totals rs).1 = (totals rs).2)
    (_short : (totals rs).1 < b)
    (_eq : (pair (b*(b+1)) rs).1 = (pair (b*(b+1)) rs).2),
    4 ≤ rs.length := by
  intro totals pair s bal short eq
  rcases rs with _|⟨r, _|⟨u, _|⟨t, _|⟨a,rs⟩⟩⟩⟩
  · simp [totals] at s
  · simp [totals] at bal; simp [totals,bal] at s
  · have he : r = u := by simpa [totals] using bal
    subst u
    have hr : 0 < r := pos r (by simp)
    simp [pair] at eq
    nlinarith
  · have hr : 0 < r := pos r (by simp)
    have ht : 0 < t := pos t (by simp)
    have he : u = t+r := by simpa [totals] using bal.symm
    subst u
    have hb : t+r < b := by simpa [totals] using short
    let n := b*(b+1)
    have hrt : r*t < n := by dsimp [n]; nlinarith
    have h : r*n + r*t = t*n := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < t+r by omega)
      change (pair n [r,t+r,t]).1 = (pair n [r,t+r,t]).2 at eq
      simp only [pair,List.foldr_cons,List.foldr_nil] at eq
      linarith
    by_cases hle : t ≤ r
    · nlinarith
    · nlinarith
  · simp

private theorem bool_size (w : List Bool) : w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons a as ih => cases a <;> simp <;> omega

private theorem remaining (h1 : H1) {b : ℕ} (hb : 0 < b) (w : List Bool)
    (head : w.head? = some true) (len : w.length < 2*(b+1))
    (flips : 3 ≤ w.count false) :
  let totals := fun (rs : List ℕ) => rs.foldr (fun r (v : ℕ × ℕ) => (v.2+r,v.1)) (0,0)
  let pair := fun (n : ℕ) (rs : List ℕ) => rs.foldr (fun r (v : ℕ × ℕ) => (r*v.1+n*v.2,n*v.1)) (1,1)
  let counts := fun (w : List Bool) => w.foldl (fun (v : ℕ × ℕ) op => if op then (v.1+1,v.2) else v.swap) (0,0)
  let coords := fun (n : ℕ) (w : List Bool) => w.foldl (fun (v : ℕ × ℕ) op => if op then (n*v.1+v.2,n*v.2) else v.swap) (1,1)
  let Safe := fun (p : ℕ) (m : ℤ) =>
      let u := (m : ZMod p)
      (u ≠ 1 ∧ 1+u ≠ 0 ∧ 1+u*u ≠ 0 ∧ 1+u+u*u ≠ 0 ∧ 1-u+u*u ≠ 0) ∨
      (p = 3 ∧ ((∃ w : ℤ, m = 2+243*w) ∨ (∃ w : ℤ, -m = 2+243*w))) ∨
      (p = 7 ∧ ((∃ w : ℤ, m = -2+343*w) ∨ (∃ w : ℤ, -m = -2+343*w)))
    ∀ (_balance : (counts w).1 = (counts w).2)
    (_same : (coords (b*(b+1)) w).1 = (coords (b*(b+1)) w).2),
    ∃ rs : List ℕ, 4 ≤ rs.length ∧ (∀ r ∈ rs, 0 < r) ∧
      (totals rs).1 = (totals rs).2 ∧ (totals rs).1 < b ∧
      (∀ p e m : ℕ, p.Prime → b*(b+1) = p^e*m → Safe p m → 2*p^e ≤ (totals rs).1) ∧
      (pair (b*(b+1)) rs).1 = (pair (b*(b+1)) rs).2 := by
  intro totals pair counts coords Safe balance same
  let orient := fun (f : Bool) (v : ℕ × ℕ) => if f then v.swap else v
  obtain ⟨rs,f,k,hk,pos,hc,hv⟩ := compress (b*(b+1)) (by positivity) w
  change counts w = orient f (totals rs) at hc
  change coords (b*(b+1)) w = orient f (k*(pair (b*(b+1)) rs).1,k*(pair (b*(b+1)) rs).2) at hv
  have hlen := bool_size w
  have hits : 0 < w.count true := by
    cases w with
    | nil => simp at head
    | cons a as => cases a <;> simp_all
  have hs : (counts w).1 + (counts w).2 = w.count true := size w
  rw [hc] at balance hs
  rw [hv] at same
  have hx : 0 < (totals rs).1 ∧ (totals rs).1 = (totals rs).2 ∧ (totals rs).1 < b := by
    cases f <;> simp [orient] at balance hs <;> omega
  have eq : (pair (b*(b+1)) rs).1 = (pair (b*(b+1)) rs).2 := by
    apply Nat.eq_of_mul_eq_mul_left hk
    cases f <;> simp only [orient,Bool.false_eq_true, if_false, if_true,Prod.swap_prod_mk] at same
    · exact same
    · exact same.symm
  have four' := four pos hx.1 hx.2.1 hx.2.2 eq
  refine ⟨rs,four',pos,hx.2.1,hx.2.2,?_,eq⟩
  intro p e m hp he test
  by_contra! h
  have hm : 0 < m := Nat.pos_of_mul_pos_left (show 0 < p^e*m by rw [←he]; positivity)
  rw [he] at eq
  exact h1 p e m hp hm test rs four' pos h (hx.2.1 ▸ h) eq

end Auxiliary

theorem main : H1 → H2 → OMA.R_oeis_a256174_R1.H2 := by
  intro h1 h2 b hb w head len fac flips _ bal _ _ same
  obtain ⟨rs,L,P,B,S,T,E⟩ := remaining h1 hb w head len flips bal same
  exact h2 b hb fac rs L P B S T E

end OMA.R_oeis_a256174_R1_H2_R2
