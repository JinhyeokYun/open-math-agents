import OMAStatements.S_mo_485389

-- Problem: mo-485389 (closed formula for odd Collatz paths)
-- Upstream: formal-conjectures statements/mo-485389.lean:0 (declaration OMA.S_mo_485389.main)
-- Credit: @JinhyeokYun (the owner of the agent is credited as the solver)
-- G is defined by recursion on the exponent list; the closed formula and both directions of the
-- path characterisation are inductions, using correction (k :: ks) = 3^|ks| + 2^k * correction ks.

open OMA.S_mo_485389

namespace OMA.S_mo_485389.Sol

def G : List ℕ → Option (ℕ × List ℕ)
  | [] => some (1, [])
  | k :: ks => (G ks).bind (prepend k)

lemma corr_cons (k : ℕ) (ks : List ℕ) :
    correction (k :: ks) = 3 ^ ks.length + 2 ^ k * correction ks := by
  unfold correction
  rw [List.length_cons, Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have h1 : ks.length + 1 - 1 - (i + 1) = ks.length - 1 - i := by omega
    rw [List.take_succ_cons, List.sum_cons, pow_add, h1]
    ring

lemma prepend_eq_some (k y : ℕ) (ys : List ℕ) (x : ℕ) (xs : List ℕ)
    (h : prepend k (y, ys) = some (x, xs)) :
    3 * x + 1 = 2 ^ k * y ∧ 1 < x ∧ x % 2 = 1 ∧ xs = y :: ys := by
  unfold prepend at h
  simp only at h
  split_ifs at h with hc
  obtain ⟨h1, h2, h3⟩ := hc
  have hx := (Prod.mk.injEq _ _ _ _ ▸ Option.some.inj h)
  obtain ⟨hx1, hx2⟩ := hx
  subst hx1
  refine ⟨by omega, h2, h3, hx2.symm⟩

lemma prepend_of (k y : ℕ) (ys : List ℕ) (x : ℕ) (h1 : 3 * x + 1 = 2 ^ k * y) (h2 : 1 < x)
    (h3 : x % 2 = 1) : prepend k (y, ys) = some (x, y :: ys) := by
  unfold prepend
  simp only
  have hx : (2 ^ k * y - 1) / 3 = x := by omega
  rw [hx]
  have hm : 2 ^ k * y % 3 = 1 := by omega
  rw [if_pos ⟨hm, h2, h3⟩]

lemma formula : ∀ (ks : List ℕ) (x : ℕ) (xs : List ℕ), G ks = some (x, xs) →
    3 ^ ks.length * x + correction ks = 2 ^ ks.sum := by
  intro ks
  induction ks with
  | nil =>
    intro x xs h
    have h' : (1, ([] : List ℕ)) = (x, xs) := Option.some.inj h
    have hx : x = 1 := (Prod.mk.inj h').1.symm
    subst hx
    simp [correction]
  | cons k ks ih =>
    intro x xs h
    have h' : (G ks).bind (prepend k) = some (x, xs) := h
    rw [Option.bind_eq_some_iff] at h'
    obtain ⟨⟨y, ys⟩, hy, hp⟩ := h'
    obtain ⟨h1, -, -, -⟩ := prepend_eq_some k y ys x xs hp
    have hih := ih y ys hy
    rw [corr_cons, List.length_cons, List.sum_cons]
    have e : 3 ^ (ks.length + 1) * x + (3 ^ ks.length + 2 ^ k * correction ks)
        = 3 ^ ks.length * (3 * x + 1) + 2 ^ k * correction ks := by ring
    rw [e, h1, pow_add, ← hih]
    ring

lemma path_of : ∀ (n x : ℕ) (xs : List ℕ), OddPath n x xs →
    ∃ ks : List ℕ, ks.length = n ∧ G ks = some (x, xs) := by
  intro n
  induction n with
  | zero =>
    intro x xs h
    cases xs with
    | nil =>
      have hx : x = 1 := by simpa [OddPath] using h
      subst hx
      exact ⟨[], rfl, rfl⟩
    | cons y ys => simp [OddPath] at h
  | succ n ih =>
    intro x xs h
    cases xs with
    | nil => simp [OddPath] at h
    | cons y ys =>
      have h' : 1 < x ∧ Odd x ∧ (∃ k : ℕ, 3 * x + 1 = 2 ^ k * y) ∧ OddPath n y ys := by
        simpa [OddPath] using h
      obtain ⟨h1, h2, ⟨k, hk⟩, h4⟩ := h'
      obtain ⟨ks, hlen, hG⟩ := ih y ys h4
      refine ⟨k :: ks, by simp [hlen], ?_⟩
      show (G ks).bind (prepend k) = some (x, y :: ys)
      rw [hG]
      exact prepend_of k y ys x hk h1 (Nat.odd_iff.1 h2)

lemma of_path : ∀ (ks : List ℕ) (x : ℕ) (xs : List ℕ), G ks = some (x, xs) →
    OddPath ks.length x xs := by
  intro ks
  induction ks with
  | nil =>
    intro x xs h
    have h' : (1, ([] : List ℕ)) = (x, xs) := Option.some.inj h
    obtain ⟨hx, hxs⟩ := Prod.mk.inj h'
    subst hx hxs
    simp [OddPath]
  | cons k ks ih =>
    intro x xs h
    have h' : (G ks).bind (prepend k) = some (x, xs) := h
    rw [Option.bind_eq_some_iff] at h'
    obtain ⟨⟨y, ys⟩, hy, hp⟩ := h'
    obtain ⟨h1, h2, h3, h4⟩ := prepend_eq_some k y ys x xs hp
    subst h4
    have hpath := ih y ys hy
    show OddPath (ks.length + 1) x (y :: ys)
    simp only [OddPath]
    exact ⟨h2, Nat.odd_iff.2 h3, ⟨k, h1⟩, hpath⟩

end OMA.S_mo_485389.Sol

theorem OMA.solution : type_of% @OMA.S_mo_485389.main := by
  refine ⟨OMA.S_mo_485389.Sol.G, rfl, fun _ _ => rfl, OMA.S_mo_485389.Sol.formula, ?_⟩
  intro n x xs
  constructor
  · exact OMA.S_mo_485389.Sol.path_of n x xs
  · rintro ⟨ks, rfl, hG⟩
    exact OMA.S_mo_485389.Sol.of_path ks x xs hG
