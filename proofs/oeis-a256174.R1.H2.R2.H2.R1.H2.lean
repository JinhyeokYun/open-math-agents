import OMAReductions.R_oeis_a256174_R1_H2_R2_H2_R1

/-!
# Resolving the short exceptional ends at 3 and 7

Chai Wah Wu, https://oeis.org/A256174. We continue PR 370652, reusing
its matrix and projection lemmas. See @minimumnz, @thehalvo and
@RoaringRagnar for the earlier run and parity methods.

Only runs divisible by q can spoil projection to the first axis,
and each parity can afford at most one. At those runs we check the
scaled first coordinate after a short end segment. In one orientation
we reverse the list and change the sign of m. The finite certificate
tests end segments, not all words. It is evaluated in the kernel.
-/

namespace BoomResidue

abbrev Vec := ℤ × ℤ

def step (q : ℕ) (m : ℤ) (r : ℕ) (v : Vec) : Vec :=
  (r * v.1 + q * m * v.2, q * m * v.1)

def iter (q : ℕ) (m : ℤ) (rs : List ℕ) (v : Vec) : Vec :=
  rs.foldr (step q m) v

def inner (v w : Vec) : ℤ := v.1 * w.1 + v.2 * w.2

theorem dual (q : ℕ) (m : ℤ) (rs : List ℕ) (v w : Vec) :
    inner v (iter q m rs w) = inner (iter q m rs.reverse v) w := by
  induction rs generalizing v with
  | nil => simp [iter]
  | cons r rs ih =>
    have h : inner v (step q m r (iter q m rs w)) =
        inner (step q m r v) (iter q m rs w) := by simp [step, inner]; ring
    change inner v (step q m r (iter q m rs w)) = _
    rw [h, ih]
    simp [iter]

theorem sign_flip (q : ℕ) (m : ℤ) (rs : List ℕ) (v : Vec) :
    iter q (-m) rs (v.1,-v.2) = ((iter q m rs v).1, -(iter q m rs v).2) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change step q (-m) r (iter q (-m) rs _) = ((step q m r _).1, -(step q m r _).2)
    rw [ih]
    simp [step, iter]

theorem rev_zero {q : ℕ} {m : ℤ} {rs : List ℕ}
    (h : inner (1,-1) (iter q m rs (1,1)) = 0) :
    inner (1,-1) (iter q (-m) rs.reverse (1,1)) = 0 := by
  rw [dual] at h
  have e := sign_flip q m rs.reverse (1,-1)
  simp only [neg_neg] at e
  rw [e]
  simpa [inner] using h

def sums (rs : List ℕ) : ℕ × ℕ :=
  rs.foldr (fun r (v : ℕ × ℕ) => (v.2 + r, v.1)) (0,0)

@[simp] theorem sums_nil : sums [] = (0,0) := rfl

@[simp] theorem sums_cons (r : ℕ) (rs : List ℕ) :
    sums (r::rs) = ((sums rs).2+r, (sums rs).1) := rfl

def Fit (q : ℕ) (rs : List ℕ) : Prop :=
  (sums rs).1 < 2*q ∧ (sums rs).2 < 2*q ∧ ∀ r ∈ rs, 0 < r

theorem flip_sums (rs : List ℕ) :
    let f := fun (v : ℕ × ℕ) (r : ℕ) => (v.2+r, v.1)
    (∀ v : ℕ × ℕ, rs.foldl f v = ((sums rs).2+v.1,(sums rs).1+v.2)) ∨
    (∀ v : ℕ × ℕ, rs.foldl f v = ((sums rs).1+v.2,(sums rs).2+v.1)) := by
  induction rs with
  | nil => left; simp
  | cons r rs ih =>
    dsimp only at ih ⊢
    rcases ih with h|h
    · right; intro v; rw [List.foldl_cons,h,sums_cons]; congr 1; omega
    · left; intro v; rw [List.foldl_cons,h,sums_cons]; congr 1; omega

theorem Fit.rev {q : ℕ} {rs : List ℕ} (h : Fit q rs) : Fit q rs.reverse := by
  have hh : sums rs.reverse = sums rs ∨ sums rs.reverse = (sums rs).swap := by
    unfold sums
    rw [List.foldr_reverse]
    rcases flip_sums rs with e|e
    · right; simpa [sums, Prod.swap] using e (0,0)
    · left; simpa [sums] using e (0,0)
  unfold Fit at *
  rcases hh with hh|hh <;> rw [hh] <;> simpa [and_left_comm] using h

theorem sums_bound {r : ℕ} {rs : List ℕ} (h : r ∈ rs) :
    r ≤ max (sums rs).1 (sums rs).2 := by
  induction rs with
  | nil => simp at h
  | cons a rs ih =>
    simp only [List.mem_cons] at h
    simp only [sums_cons]
    rcases h with e | e
    · omega
    · have k := ih e; omega

theorem Fit.tail {q r : ℕ} {rs : List ℕ} (h : Fit q (r::rs)) : Fit q rs := by
  simp only [Fit, sums_cons, List.forall_mem_cons] at *
  exact ⟨by omega, by omega, h.2.2.2⟩

theorem Fit.entry {q r : ℕ} {rs : List ℕ} (h : Fit q rs) (hr : r ∈ rs) :
    0 < r ∧ r < 2*q := by
  have e := sums_bound hr
  exact ⟨h.2.2 r hr, lt_of_le_of_lt e (max_lt h.1 h.2.1)⟩

theorem Fit.head {q r : ℕ} {rs : List ℕ} (h : Fit q (r::rs)) :
    0 < r ∧ r < 2*q := h.entry (by simp)

/-- Strip the largest common p-power, retaining whether one or more powers
remain in the denominator. Adapted from @minimumnz's strip lemma. -/
theorem split_low (p : ℕ) (hp : 0 < p) (e r : ℕ) (h : ¬ p ^ e ∣ r) :
    ∃ t a d : ℕ, 0 < t ∧ r = t*a ∧ p^e = t*d ∧ ¬ p ∣ a ∧
      (d = p ∨ p*p ∣ d) := by
  induction e generalizing r with
  | zero => simp at h
  | succ e ih =>
    by_cases hr : p ∣ r
    · obtain ⟨k, rfl⟩ := hr
      have hk : ¬ p ^ e ∣ k := by
        rintro ⟨l, rfl⟩; apply h; exact ⟨l, by rw [pow_succ', Nat.mul_assoc]⟩
      obtain ⟨t, a, d, ht, ha, hd, hpa, hpd⟩ := ih k hk
      exact ⟨p*t, a, d, by positivity, by rw [ha]; ring, by rw [pow_succ', hd]; ring, hpa, hpd⟩
    · refine ⟨1, r, p^(e+1), by decide, by simp, by simp, hr, ?_⟩
      cases e with
      | zero => simp
      | succ i => right; exact ⟨p^i, by rw [pow_succ',pow_succ',mul_assoc]⟩

theorem split_frac {p q r : ℕ} [Fact p.Prime] (hq : ∃ e : ℕ, q = p^e)
    (hr : 0 < r ∧ r < 2*q) (hne : r ≠ q) :
    ∃ t a d : ℕ, 0 < t ∧ r = t*a ∧ q = t*d ∧ (a : ZMod p) ≠ 0 ∧
      (d = p ∨ p*p ∣ d) := by
  obtain ⟨e, rfl⟩ := hq
  have nd : ¬ p^e ∣ r := by
    rintro ⟨k, rfl⟩
    have he : 0 < p^e := pow_pos (Fact.out : p.Prime).pos _
    rcases k with _ | _ | k
    · simp at hr
    · simp at hne
    · have hh : p^e*2 ≤ p^e*(k+2) := Nat.mul_le_mul_left _ (by omega)
      change p^e*2 ≤ p^e*(k+1+1) at hh
      omega
  obtain ⟨t, a, d, ht, ha, hd, hpa, hpd⟩ := split_low p (Fact.out : p.Prime).pos e r nd
  exact ⟨t,a,d,ht,ha,hd,by simpa [ZMod.natCast_eq_zero_iff] using hpa,hpd⟩

def At (p : ℕ) (v : Vec) (b : ZMod p) : Prop :=
  ∃ s x y : ℤ, s ≠ 0 ∧ v = (s*x,s*y) ∧ (x:ZMod p) ≠ 0 ∧ (y:ZMod p) = b*x

def First (p : ℕ) (v : Vec) : Prop :=
  ∃ s x y : ℤ, s ≠ 0 ∧ v = (s*x,s*y) ∧ (x:ZMod p) ≠ 0

theorem At.first {p : ℕ} {v : Vec} {b : ZMod p} (h : At p v b) : First p v := by
  obtain ⟨s,x,y,hs,e,hx,_⟩ := h
  exact ⟨s,x,y,hs,e,hx⟩

theorem At.diff {p : ℕ} [Fact p.Prime] {v : Vec} {b : ZMod p}
    (h : At p v b) (hb : b ≠ 1) : inner (1,-1) v ≠ 0 := by
  obtain ⟨s,x,y,hs,rfl,hx,hy⟩ := h
  intro hn
  have he : s*x = s*y := by simp only [inner, one_mul, neg_one_mul] at hn; omega
  have e : x = y := mul_left_cancel₀ hs he
  subst y
  exact hb (mul_right_cancel₀ hx (hy.symm.trans (one_mul _).symm))

theorem factor_step (t a d : ℕ) (m s x y : ℤ) :
    step (t*d) m (t*a) (s*x,s*y) =
      ((t*s)*(a*x + d*m*y), (t*s)*(d*m*x)) := by
  simp only [step,Nat.cast_mul]; congr 1 <;> ring

theorem project {p q r : ℕ} [Fact p.Prime] (hq : ∃ e : ℕ, q = p^e)
    (hr : 0 < r ∧ r < 2*q) (hne : r ≠ q) (m : ℤ) {v : Vec} (hv : First p v) :
    At p (step q m r v) 0 := by
  obtain ⟨s,x,y,hs,rfl,hx⟩ := hv
  obtain ⟨t,a,d,ht,hr,hq,ha,hd⟩ := split_frac hq hr hne
  have h : (d:ZMod p) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    rcases hd with rfl|h
    · exact dvd_refl _
    · exact dvd_trans (dvd_mul_right _ p) h
  rw [hr,hq,factor_step]
  refine ⟨t*s,_,_,mul_ne_zero (by positivity) hs,rfl,?_,?_⟩
  · push_cast; rw [h]; simpa using mul_ne_zero ha hx
  · push_cast; simp [h]

theorem unit_step {p q : ℕ} [Fact p.Prime] (hq : 0 < q) (m : ℤ) {v : Vec}
    {b c : ZMod p} (hv : At p v b) (hn : 1 + (m:ZMod p)*b ≠ 0)
    (hc : c*(1 + (m:ZMod p)*b) = m) : At p (step q m q v) c := by
  obtain ⟨s,x,y,hs,rfl,hx,hy⟩ := hv
  rw [show q = q*1 from (mul_one q).symm]
  rw [factor_step]
  refine ⟨q*s,_,_,mul_ne_zero (by positivity) hs,rfl,?_,?_⟩
  · push_cast; rw [hy]; convert mul_ne_zero hn hx using 1; ring
  · push_cast; rw [hy]; calc
      _ = (c*(1+(m:ZMod p)*b)) * (x:ZMod p) := by rw [hc]; ring
      _ = _ := by ring

theorem Fit.take {q : ℕ} {xs ys : List ℕ} (h : Fit q (xs++ys)) : Fit q xs := by
  have g (zs : List ℕ) : (sums zs).1 ≤ (sums (zs++ys)).1 ∧
      (sums zs).2 ≤ (sums (zs++ys)).2 := by
    induction zs with
    | nil => simp
    | cons a zs ih => simp only [List.cons_append,sums_cons]; omega
  exact ⟨lt_of_le_of_lt (g xs).1 h.1,lt_of_le_of_lt (g xs).2 h.2.1,
    fun r hr => h.2.2 r (List.mem_append.mpr (Or.inl hr))⟩

theorem iter_append (q : ℕ) (m : ℤ) (xs ys : List ℕ) (v : Vec) :
    iter q m (xs++ys) v = iter q m xs (iter q m ys v) := by simp [iter]

theorem straight {p q : ℕ} [Fact p.Prime] (hq : ∃ e : ℕ, q = p^e)
    (m : ℤ) {v : Vec} (hv : At p v 0) {rs : List ℕ}
    (small : ∀ r ∈ rs, 0 < r ∧ r < q) : At p (iter q m rs v) 0 := by
  induction rs with
  | nil => exact hv
  | cons a rs ih =>
    simp only [List.forall_mem_cons] at small
    apply project hq ⟨small.1.1,by omega⟩ (by omega) m (ih small.2).first

def Double (q : ℕ) (rs : List ℕ) : Prop := ∃ t, rs = q::q::t

theorem class_project {p q : ℕ} [Fact p.Prime] (hq : ∃ e : ℕ, q = p^e)
    {m : ℤ} (hm : 1+(m:ZMod p)*(m:ZMod p) ≠ 0) {v : Vec} (hv : At p v 0)
    {rs : List ℕ} (fit : Fit q rs) :
    let z := iter q m rs v
    (At p z 0) ∨ (At p z (m:ZMod p) ∧ ∃ t, rs = q::t) ∨
      (First p z ∧ Double q rs) := by
  have hpos : 0 < q := by obtain ⟨e,rfl⟩ := hq; exact pow_pos (Fact.out : p.Prime).pos e
  induction rs with
  | nil => exact .inl hv
  | cons r rs ih =>
    have h := ih fit.tail
    change At p (step q m r (iter q m rs v)) 0 ∨ _ ∨ _
    by_cases hr : r = q
    · subst r
      right
      rcases h with h|⟨h,u,rfl⟩|⟨_,t,rfl⟩
      · left
        exact ⟨unit_step hpos m h (by simp) (by simp), rs, rfl⟩
      · right
        have t := unit_step (c:=(m:ZMod p)/(1+(m:ZMod p)*(m:ZMod p))) hpos m h hm
          (div_mul_cancel₀ _ hm)
        exact ⟨t.first,u,rfl⟩
      · simp only [Fit,sums_cons] at fit; omega
    · left
      apply project hq fit.head hr m
      rcases h with h|⟨h,_⟩|⟨h,_⟩
      · exact h.first
      · exact h.first
      · exact h

def EndProj (p q : ℕ) (m : ℤ) (rs : List ℕ) : Prop :=
  ∃ t u : List ℕ, rs = t++u ∧ At p (iter q m t.reverse (1,1)) 0

theorem from_end {p q : ℕ} [Fact p.Prime] (hq : ∃ e : ℕ, q = p^e)
    {m : ℤ} (hm : 1+(m:ZMod p)*(m:ZMod p) ≠ 0) (hm' : (m:ZMod p) ≠ 1)
    {rs : List ℕ} (fit : Fit q rs) (nd : ¬Double q rs) (tail : EndProj p q m rs.reverse) :
    inner (1,-1) (iter q m rs (1,1)) ≠ 0 := by
  obtain ⟨t,u,he,hp⟩ := tail
  have hr : rs = u.reverse++t.reverse := by
    simpa using congrArg List.reverse he
  rw [hr,iter_append]
  rw [hr] at fit
  rcases class_project hq hm hp fit.take with h|⟨h,_⟩|⟨_,a,ea⟩
  · exact h.diff zero_ne_one
  · exact h.diff hm'
  · exact (nd ⟨a++t.reverse,by simp [hr,ea]⟩).elim

theorem first_one (p : ℕ) [Fact p.Prime] : First p (1,1) :=
  ⟨1,1,1,one_ne_zero,by simp,by simp⟩

def raw (n : ℕ) (rs : List ℕ) : ℕ × ℕ :=
  rs.foldr (fun r (v : ℕ × ℕ) => (r*v.1+n*v.2,n*v.1)) (1,1)

theorem cast_iter (q m : ℕ) (rs : List ℕ) :
    iter q m rs (1,1) = (((raw (q*m) rs).1 : ℤ), ((raw (q*m) rs).2 : ℤ)) := by
  induction rs with
  | nil => simp [raw,iter]
  | cons a rs ih =>
    change step q m a (iter q m rs (1,1)) = _
    rw [ih]
    simp [step,raw]


end BoomResidue

namespace BoomResidue

/-- A positive verdict supplies an integral scaling with a nonzero first
coordinate mod p. Running out of divisions can only make the test fail. -/
def checkUnit (p : ℕ) : ℕ → Vec → Bool
| 0, _ => false
| n+1, (x,y) =>
  if x % (p:ℤ) = 0 then
    if y % (p:ℤ) = 0 then checkUnit p n (x / p, y / p) else false
  else true

theorem checkUnit_ok (p : ℕ) [Fact p.Prime] (fuel : ℕ) (v : Vec)
    (h : checkUnit p fuel v = true) : First p v := by
  induction fuel generalizing v with
  | zero => simp [checkUnit] at h
  | succ n ih =>
    obtain ⟨x,y⟩ := v
    rw [checkUnit] at h
    split at h
    · next hx =>
      split at h
      · next hy =>
        obtain ⟨s,a,b,hs,hab,ha⟩ := ih _ h
        have hp : (p:ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
        have dx : (p:ℤ) ∣ x := Int.dvd_of_emod_eq_zero hx
        have dy : (p:ℤ) ∣ y := Int.dvd_of_emod_eq_zero hy
        have E : (x/p,y/p) = (s*a,s*b) := hab
        simp only [Prod.mk.injEq] at E
        exact ⟨p*s,a,b,mul_ne_zero hp hs,by
          simp only [mul_assoc,← E.1,← E.2, Int.mul_ediv_cancel' dx, Int.mul_ediv_cancel' dy],ha⟩
      · contradiction
    · next hx =>
      refine ⟨1,x,y,one_ne_zero,by simp,?_⟩
      intro eq
      exact hx (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp eq))

/-- From the right, the only exceptional case must be expensive enough
that the next run of the same parity cannot have length q. -/
def backCheck (p q : ℕ) (m : ℤ) : Bool :=
  (List.range (2*q-1)).all fun i =>
    let v := step q m (i+1) (step q m q (1,1))
    checkUnit p 24 v ||
      (decide (q ≤ i+1) &&
        (List.range (q-1)).all fun j => checkUnit p 24 (step q m (j+1) v))

/-- The two leading whole runs force every subsequent run below q.
For an exceptional third run retain one extra coordinate test, with
an exact end check in the length-four case. -/
def frontCheck (p q : ℕ) (m : ℤ) : Bool :=
  (List.range (q-1)).all fun i =>
    let v := step q m (i+1) (step q m q (step q m q (1,-1)))
    checkUnit p 24 v ||
      (List.range (q-1)).all fun j =>
        let z := step q m (j+1) v
        checkUnit p 24 z && decide (inner (1,1) z ≠ 0)

def checkedPair (p q : ℕ) (m : ℤ) : Bool := frontCheck p q m && backCheck p q m

set_option maxRecDepth 4096 in
theorem all_checks : checkedPair 3 27 110 = true ∧ checkedPair 3 81 (-322) = true ∧
    checkedPair 7 7 (-30) = true ∧ checkedPair 7 49 (-198) = true := by
  decide +kernel

end BoomResidue

namespace BoomResidue

theorem back_ok {p q : ℕ} [Fact p.Prime] (hq : ∃ e : ℕ, q = p^e) {m : ℤ}
    (check : backCheck p q m = true) {rs : List ℕ} (fit : Fit q rs)
    (len : 4 ≤ rs.length) : EndProj p q m rs := by
  rcases rs with _|⟨r, _|⟨s, _|⟨t, _|⟨a,u⟩⟩⟩⟩
  · simp at len
  · simp at len
  · simp at len
  · simp at len
  by_cases hr : r = q
  · subst r
    have ht : t < q := by simp only [Fit,sums_cons] at fit; omega
    have hs := fit.tail.head
    rw [backCheck,List.all_eq_true] at check
    have k := check (s-1) (List.mem_range.mpr (by omega))
    dsimp only at k
    rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at k
    rcases Bool.or_eq_true_iff.mp k with h|h
    · exact ⟨[q,s,t],a::u,rfl,project hq fit.tail.tail.head ht.ne m (checkUnit_ok p _ _ h)⟩
    · rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      have ht0 := fit.tail.tail.head
      have hx := h.2 (t-1) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at hx
      have ha : a < q := by simp only [Fit,sums_cons] at fit; omega
      exact ⟨[q,s,t,a],u,rfl,project hq fit.tail.tail.tail.head ha.ne m (checkUnit_ok p _ _ hx)⟩
  · exact ⟨[r],s::t::a::u,rfl,project hq fit.head hr m (first_one p)⟩

theorem At.sum_ne {p : ℕ} {v : Vec} (h : At p v 0) :
    inner v (1,1) ≠ 0 := by
  obtain ⟨u,x,y,hu,he,hx,hy⟩ := h
  rw [he]
  intro hn
  have hy' : x = -y := by
    apply mul_left_cancel₀ hu
    simp only [inner,mul_one] at hn
    rw [mul_neg]; omega
  apply hx
  rw [hy']
  push_cast
  simp [hy]

theorem front_ok {p q : ℕ} [Fact p.Prime] (hq : ∃ e : ℕ, q = p^e)
    {m : ℤ} {rs : List ℕ} (fit : Fit q rs) (len : 4 ≤ rs.length)
    (dbl : Double q rs) (check : frontCheck p q m = true) :
    inner (1,-1) (iter q m rs (1,1)) ≠ 0 := by
  obtain ⟨t,rfl⟩ := dbl
  have sm : ∀ r ∈ t, 0 < r ∧ r < q := by
    intro r hr
    have b := sums_bound hr
    have a := fit.tail.tail.entry hr
    simp only [Fit, sums_cons] at fit
    exact ⟨a.1,by omega⟩
  rcases t with _|⟨r, _|⟨s,t⟩⟩
  · simp at len
  · simp at len
  simp only [List.forall_mem_cons] at sm
  rw [frontCheck,List.all_eq_true] at check
  have k := check (r-1) (List.mem_range.mpr (by omega))
  dsimp only at k
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at k
  rw [dual]
  rcases Bool.or_eq_true_iff.mp k with h|h
  · have sp := project hq ⟨sm.2.1.1,by omega⟩ (by omega) m (checkUnit_ok p _ _ h)
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append,iter_append]
    exact (straight hq m sp (rs:=t.reverse) (by simpa using sm.2.2)).sum_ne
  · rw [List.all_eq_true] at h
    have hx := h (s-1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ s), Bool.and_eq_true, decide_eq_true_eq] at hx
    cases t with
    | nil =>
      intro hz
      apply hx.2
      rw [show ∀ x : Vec, inner (1,1) x = inner x (1,1) by intro x; simp [inner]]
      exact hz
    | cons a ts =>
      simp only [List.forall_mem_cons] at sm
      have sp := project hq ⟨sm.2.2.1.1,by omega⟩ (by omega) m (checkUnit_ok p _ _ hx.1)
      simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append,iter_append]
      exact (straight hq m sp (rs:=ts.reverse) (by simpa using sm.2.2.2)).sum_ne

theorem pair_ok {p q : ℕ} [Fact p.Prime] (hq : ∃ e : ℕ, q = p^e)
    {m : ℤ} (h : checkedPair p q m = true)
    (hm : 1+(m:ZMod p)*(m:ZMod p) ≠ 0) (hm' : (m:ZMod p) ≠ 1)
    {rs : List ℕ} (fit : Fit q rs) (len : 4 ≤ rs.length) :
    inner (1,-1) (iter q m rs (1,1)) ≠ 0 := by
  rw [checkedPair, Bool.and_eq_true] at h
  by_cases hd : Double q rs
  · exact front_ok hq fit len hd h.1
  exact from_end hq hm hm' fit hd (back_ok hq h.2 fit.rev (by simpa using len))

theorem small_obstructions (q m : ℕ)
    (cases : (q,m) ∈ [(27,110),(81,322),(7,30),(49,198)])
    (rs : List ℕ) (len : 4 ≤ rs.length) (pos : ∀ r ∈ rs, 0 < r)
    (h1 : (sums rs).1 < 2*q) (h2 : (sums rs).2 < 2*q) :
    (raw (q*m) rs).1 ≠ (raw (q*m) rs).2 := by
  have fit : Fit q rs := ⟨h1,h2,pos⟩
  intro he
  have hz : inner (1,-1) (iter q m rs (1,1)) = 0 := by rw [cast_iter]; simp [inner,he]
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at cases
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact pair_ok ⟨3,rfl⟩ all_checks.1 (by decide) (by decide) fit len hz
  · exact pair_ok ⟨4,rfl⟩ all_checks.2.1 (by decide) (by decide) fit.rev (by simpa using len) (rev_zero hz)
  · exact pair_ok ⟨1,rfl⟩ all_checks.2.2.1 (by decide) (by decide) fit.rev (by simpa using len) (rev_zero hz)
  · exact pair_ok ⟨2,rfl⟩ all_checks.2.2.2 (by decide) (by decide) fit.rev (by simpa using len) (rev_zero hz)

end BoomResidue

theorem OMA.solution : OMA.R_oeis_a256174_R1_H2_R2_H2_R1.H2 :=
  BoomResidue.small_obstructions
