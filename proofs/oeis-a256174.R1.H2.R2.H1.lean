import OMAReductions.R_oeis_a256174_R1_H2_R2

/-!
# A simultaneous prime-power bound for positive addition runs

Source: https://oeis.org/A256174, Chai Wah Wu's conjecture.
See @RoaringRagnar for the alternating counts, @thehalvo and
@minimumnz for the projection method, and @moussan's PR 344096 for
a complementary argument at sufficiently large primes.

Write N = q m with q = p^e. A positive run r acts by the symmetric
matrix with first row [r,N] and second row [N,0]. With both side
sums below 2q, a run divisible by q must equal q. Such a run occurs
at most once on each parity. Every other matrix, after removing
a common power of p, projects onto the first coordinate modulo p.

The only complications can occur at blocks of one or two whole
runs or at the two ends. At p = 3,7 we retain more than one digit
at the ends. When the incoming first coordinate has valuation one,
the next fractional step projects unless its reduced denominator
is exactly p. In the latter case the bound on the side sums gives a
short list of possible numerators. One more cancellation of p gives
a unit or, at 3, a second exceptional step. The same side budgets
then force a unit. The argument places no bound on the number of runs.

Transposing and conjugating by diag(1,-1) exchanges m and -m and
reverses the list. Thus each end calculation also proves its reflected
version. We make no assumption that m is a unit modulo p.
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

def Near (v : Vec) (n a b : ℤ) : Prop :=
  ∃ s x y : ℤ, s ≠ 0 ∧ v = (s*(a+n*x),s*(b+n*y))

theorem concrete {n : ℤ} (a b : ℤ) : Near (a,b) n a b := by
  exact ⟨1,0,0,one_ne_zero,by simp⟩

theorem Near.cut {v : Vec} {k n x y : ℤ} (h : Near v (k*n) (k*x) (k*y))
    (hk : k ≠ 0) : Near v n x y := by
  obtain ⟨s,u,t,hs,rfl⟩ := h
  exact ⟨s*k,u,t,mul_ne_zero hs hk,by congr 1 <;> ring⟩

theorem Near.scale {v : Vec} {n a b j m : ℤ} (h : Near v n a b)
    (hm : ∃ u : ℤ, m = j+n*u) {t : ℕ} (ht : 0 < t) (A D : ℕ) :
    Near (step (t*D) m (t*A) v) n (A*a+D*j*b) (D*j*a) := by
  obtain ⟨s,x,y,hs,rfl⟩ := h
  obtain ⟨u,rfl⟩ := hm
  rw [factor_step]
  exact ⟨t*s,A*x+D*(j*y+u*(b+n*y)),D*(j*x+u*(a+n*x)),mul_ne_zero (by positivity) hs,
    by congr 1 <;> ring⟩

theorem Near.full {v : Vec} {n a b j m : ℤ} (h : Near v n a b)
    (hm : ∃ u : ℤ, m = j+n*u) {q : ℕ} (hq : 0 < q) :
    Near (step q m q v) n (a+j*b) (j*a) := by
  simpa using h.scale hm hq 1 1

theorem Near.first {v : Vec} {n a b : ℤ} {p : ℕ} (h : Near v n a b)
    (hn : (n:ZMod p) = 0) (ha : (a:ZMod p) ≠ 0) : First p v := by
  obtain ⟨s,x,y,hs,rfl⟩ := h
  exact ⟨s,_,_,hs,rfl,by push_cast; simpa [hn] using ha⟩

theorem Near.zero {v : Vec} {n a b : ℤ} {p : ℕ} (h : Near v n a b)
    (hn : (n:ZMod p) = 0) (ha : (a:ZMod p) ≠ 0) (hb : (b:ZMod p) = 0) :
    At p v 0 := by
  obtain ⟨s,x,y,hs,rfl⟩ := h
  exact ⟨s,_,_,hs,rfl,by push_cast; simpa [hn] using ha,by push_cast; simp [hn,hb]⟩

/-- If the first coordinate is divisible exactly once by p, the next
fractional step either projects or has denominator exactly p. -/
theorem special {p q r : ℕ} [Fact p.Prime] (hq : ∃ e : ℕ, q = p^e)
    (hr : 0 < r ∧ r < 2*q) (hne : r ≠ q) {m j n a b : ℤ}
    (hm : ∃ u : ℤ, m = j+(p*n)*u)
    (hn : (n:ZMod p) = 0) (ha : (a:ZMod p) ≠ 0) {v : Vec}
    (hv : Near v (p*n) (p*a) b) :
    At p (step q m r v) 0 ∨
      ∃ u : ℕ, 0 < u ∧ u < 2*p ∧ u ≠ p ∧ (q ≤ r → p ≤ u) ∧
      (r < q → u < p) ∧ (p < u → q < r) ∧
      Near (step q m r v) n (u*a+j*b) (p*j*a) := by
  obtain ⟨t,u,d,ht,hr',hq',hu,hd⟩ := split_frac hq hr hne
  rcases hd with he|⟨l,rfl⟩
  · subst d
    right
    have hu0 : 0 < u := Nat.pos_of_mul_pos_left (show 0 < t*u by rw [←hr']; exact hr.1)
    have hub : t*u < t*(2*p) := by rw [← hr',mul_left_comm, ←hq']; exact hr.2
    have hun : u ≠ p := by rintro rfl; exact hne (hr'.trans hq'.symm)
    refine ⟨u,hu0,(Nat.mul_lt_mul_left ht).mp hub,hun,?_,?_,?_,?_⟩
    · rw [hr',hq']; intro h; exact Nat.le_of_mul_le_mul_left h ht
    · rw [hr',hq']; exact (Nat.mul_lt_mul_left ht).mp
    · rw [hr',hq']; exact (Nat.mul_lt_mul_left ht).mpr
    · rw [hr',hq']
      apply Near.cut (k:=(p:ℤ)) _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
      convert hv.scale hm ht u p using 1 <;> ring
  · left
    have hc : Near (step q m r v) n
        (u*a+p*l*j*b) (p*p*l*j*a) := by
      rw [hr',hq']
      apply Near.cut (k:=(p:ℤ)) _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
      convert hv.scale hm ht u (p*p*l) using 1 <;> push_cast <;> ring
    apply hc.zero hn
    · push_cast; simpa using mul_ne_zero hu ha
    · push_cast; simp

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

def Front (p q : ℕ) (m : ℤ) : Prop := ∀ r : ℕ, 0 < r ∧ r < q →
  First p (step q m r (step q m q (step q m q (1,-1))))

theorem from_front {p q : ℕ} [Fact p.Prime] (hq : ∃ e : ℕ, q = p^e)
    {m : ℤ} {rs : List ℕ} (fit : Fit q rs) (len : 4 ≤ rs.length)
    (dbl : Double q rs) (front : Front p q m) :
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
  have sp := project hq ⟨sm.2.1.1,by omega⟩ (by omega) m (front r sm.1)
  have h : At p (iter q m (q::q::r::s::t).reverse (1,-1)) 0 := by
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append,
      iter_append]
    exact straight hq m sp (rs:=t.reverse) (by simpa using sm.2.2)
  rw [dual]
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

theorem front7 {q : ℕ} (hq : ∃ e : ℕ, q = 7^e) {m : ℤ}
    (hm : ∃ w : ℤ, m = -2 + 343*w) : Front 7 q m := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hpos : 0 < q := by obtain ⟨e,rfl⟩ := hq; positivity
  intro r hr
  have start : Near (step q m q (step q m q (1,-1))) 343 7 (-6) :=
    ((concrete 1 (-1)).full hm hpos).full hm hpos
  rcases special (n:=49) (a:=1) (b:=-6) hq ⟨hr.1,by omega⟩ (by omega) hm
    (by decide) (by decide) start with h | ⟨u,hu,_,_,_,hl,_,h⟩
  · exact h.first
  have ub := hl hr.2
  by_cases eq : u = 2
  · subst u
    have hx : Near _ 7 2 (-2) := Near.cut (k:=7) h (by decide)
    exact hx.first (by decide) (by decide)
  · apply h.first (by decide)
    interval_cases u <;> first | decide | omega

theorem front3 {q : ℕ} (hq : ∃ e : ℕ, q = 3^e) {m : ℤ}
    (hm : ∃ w : ℤ, m = 2 + 243*w) : Front 3 q m := by
  have hpos : 0 < q := by obtain ⟨e,rfl⟩ := hq; positivity
  intro r hr
  have start : Near (step q m q (step q m q (1,-1))) 243 3 (-2) :=
    ((concrete 1 (-1)).full hm hpos).full hm hpos
  rcases special (n:=81) (a:=1) (b:=-2) hq ⟨hr.1,by omega⟩ (by omega) hm
    (by decide) (by decide) start with h | ⟨u,hu,_,_,_,hl,_,h⟩
  · exact h.first
  have ub := hl hr.2
  rcases (show u = 1 ∨ u = 2 by omega) with rfl|rfl
  · have hx : Near _ 27 (-1) 2 := Near.cut (k:=3) h (by decide)
    exact hx.first (by decide) (by decide)
  · exact h.first (by decide) (by decide)

theorem end7 {q : ℕ} (hq : ∃ e : ℕ, q = 7^e) {m : ℤ}
    (hm : ∃ w : ℤ, m = -2 + 343*w) {rs : List ℕ} (fit : Fit q rs)
    (len : 4 ≤ rs.length) : EndProj 7 q m rs := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hpos : 0 < q := by obtain ⟨e,rfl⟩ := hq; positivity
  rcases rs with _|⟨r, _|⟨s, _|⟨t,u⟩⟩⟩
  · simp at len
  · simp at len
  · simp at len
  by_cases hr : r = q
  · subst r
    have start : Near (step q m q (1,1)) 343 (-1) (-2) := (concrete 1 1).full hm hpos
    by_cases hs : s = q
    · subst s
      have start' : Near (step q m q (step q m q (1,1))) 343 3 2 := start.full hm hpos
      have ht : t ≠ q := by simp only [Fit, sums_cons] at fit; omega
      exact ⟨[q,q,t],u,rfl,project hq fit.tail.tail.head ht m (start'.first (by decide) (by decide))⟩
    · exact ⟨[q,s],t::u,rfl,project hq fit.tail.head hs m (start.first (by decide) (by decide))⟩
  · exact ⟨[r],s::t::u,rfl,project hq fit.head hr m (first_one 7)⟩

theorem third3 {q : ℕ} (hq : ∃ e : ℕ, q = 3^e) {m : ℤ}
    (hm : ∃ w : ℤ, m = 2 + 243*w) {v : Vec}
    (hv : Near v 27 3 2) {r : ℕ} (hr : 0 < r ∧ r < q) :
    First 3 (step q m r v) := by
  have hm' : ∃ w : ℤ, m = 2 + 27*w := by
    obtain ⟨w,rfl⟩ := hm; exact ⟨9*w,by ring⟩
  rcases special (n:=9) (a:=1) (b:=2) hq ⟨hr.1,by omega⟩ (by omega) hm'
    (by decide) (by decide) hv with h | ⟨u,hu,_,_,_,hl,_,h⟩
  · exact h.first
  have ub := hl hr.2
  rcases (show u = 1 ∨ u = 2 by omega) with rfl|rfl
  · exact h.first (by decide) (by decide)
  · have hx : Near _ 3 2 2 := Near.cut (k:=3) h (by decide)
    exact hx.first (by decide) (by decide)

theorem second3 {q : ℕ} (hq : ∃ e : ℕ, q = 3^e) {m : ℤ}
    (hm : ∃ w : ℤ, m = 2 + 243*w) {r : ℕ}
    (hr : 0 < r ∧ r < 2*q) (hne : r ≠ q) :
    let v := step q m r (step q m q (1,1))
    First 3 v ∨ (q < r ∧ Near v 27 3 2) := by
  have hpos : 0 < q := by obtain ⟨e,rfl⟩ := hq; positivity
  have start : Near (step q m q (1,1)) 243 3 2 := (concrete 1 1).full hm hpos
  rcases special (n:=81) (a:=1) (b:=2) hq hr hne hm
    (by decide) (by decide) start with h|⟨u,hu,hb,hn,_,_,hg,h⟩
  · exact .inl h.first
  rcases (show u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5 by omega) with rfl|rfl|rfl|rfl
  · exact .inl (h.first (by decide) (by decide))
  · have hx : Near _ 27 2 2 := Near.cut (k:=3) h (by decide)
    exact .inl (hx.first (by decide) (by decide))
  · exact .inl (h.first (by decide) (by decide))
  · exact .inr ⟨hg (by decide),Near.cut (k:=3) h (by decide)⟩

theorem end3 {q : ℕ} (hq : ∃ e : ℕ, q = 3^e) {m : ℤ}
    (hm : ∃ w : ℤ, m = 2 + 243*w) {rs : List ℕ} (fit : Fit q rs)
    (len : 4 ≤ rs.length) : EndProj 3 q m rs := by
  have hpos : 0 < q := by obtain ⟨e,rfl⟩ := hq; positivity
  rcases rs with _|⟨r, _|⟨s, _|⟨t, _|⟨a,u⟩⟩⟩⟩
  · simp at len
  · simp at len
  · simp at len
  · simp at len
  by_cases hr : r = q
  · subst r
    have ht : t < q := by simp only [Fit,sums_cons] at fit; omega
    by_cases hs : s = q
    · subst s
      have start : Near (step q m q (step q m q (1,1))) 243 7 6 :=
        ((concrete 1 1).full hm hpos).full hm hpos
      exact ⟨[q,q,t],a::u,rfl,project hq fit.tail.tail.head ht.ne m
        (start.first (by decide) (by decide))⟩
    · rcases second3 hq hm fit.tail.head hs with hv|⟨hg,hv⟩
      · exact ⟨[q,s,t],a::u,rfl,project hq fit.tail.tail.head ht.ne m hv⟩
      · have ha : a < q := by simp only [Fit,sums_cons] at fit; omega
        exact ⟨[q,s,t,a],u,rfl,project hq fit.tail.tail.tail.head ha.ne m
          (third3 hq hm hv ⟨fit.tail.tail.head.1,ht⟩)⟩
  · exact ⟨[r],s::t::a::u,rfl,project hq fit.head hr m (first_one 3)⟩

/-- Ordinary projection at both ends and through up to two consecutive full runs. -/
def Regular (p : ℕ) (m : ℤ) : Prop :=
  let u := (m : ZMod p)
  u ≠ 1 ∧ 1+u ≠ 0 ∧ 1+u*u ≠ 0 ∧ 1+u+u*u ≠ 0 ∧ 1-u+u*u ≠ 0

/-- The additional congruences are true obstructions even though ordinary
projection suggests a possible exceptional block at an end of the list. -/
def Safe (p : ℕ) (m : ℤ) : Prop :=
  Regular p m ∨
  (p = 3 ∧ ((∃ w : ℤ, m = 2+243*w) ∨ (∃ w : ℤ, -m = 2+243*w))) ∨
  (p = 7 ∧ ((∃ w : ℤ, m = -2+343*w) ∨ (∃ w : ℤ, -m = -2+343*w)))

theorem regular_front {p q : ℕ} [Fact p.Prime] (hq : ∃ e : ℕ, q = p^e) {m : ℤ}
    (reg : Regular p m) : Front p q m := by
  have hpos : 0 < q := by obtain ⟨e,rfl⟩ := hq; exact pow_pos (Fact.out : p.Prime).pos e
  have hm : ∃ w : ℤ, m = m+(p:ℤ)*w := ⟨0,by simp⟩
  intro r hr
  have start := ((concrete 1 (-1)).full hm hpos).full hm hpos
  have nz : First p (step q m q (step q m q (1,-1))) := by
    apply start.first (by simp)
    push_cast
    simpa [sub_eq_add_neg] using reg.2.2.2.2
  exact (project hq ⟨hr.1,by omega⟩ (by omega) m nz).first

theorem regular_end {p q : ℕ} [Fact p.Prime] (hq : ∃ e : ℕ, q = p^e) {m : ℤ}
    (reg : Regular p m) {rs : List ℕ} (fit : Fit q rs)
    (len : 4 ≤ rs.length) : EndProj p q m rs := by
  have hpos : 0 < q := by obtain ⟨e,rfl⟩ := hq; exact pow_pos (Fact.out : p.Prime).pos e
  have hm : ∃ w : ℤ, m = m+(p:ℤ)*w := ⟨0,by simp⟩
  rcases rs with _|⟨r, _|⟨s, _|⟨t,u⟩⟩⟩
  · simp at len
  · simp at len
  · simp at len
  by_cases hr : r = q
  · subst r
    have start := (concrete 1 1).full hm hpos
    by_cases hs : s = q
    · subst s
      have ht : t ≠ q := by simp only [Fit,sums_cons] at fit; omega
      refine ⟨[q,q,t],u,rfl,project hq fit.tail.tail.head ht m ?_⟩
      apply (start.full hm hpos).first (by simp)
      push_cast; simpa using reg.2.2.2.1
    · refine ⟨[q,s],t::u,rfl,project hq fit.tail.head hs m ?_⟩
      apply start.first (by simp)
      push_cast; simpa using reg.2.1
  · exact ⟨[r],s::t::u,rfl,project hq fit.head hr m (first_one p)⟩

theorem exclude3 {q : ℕ} (hq : ∃ e : ℕ, q = 3^e) {m : ℤ}
    (hm : ∃ w : ℤ, m = 2 + 243*w) {rs : List ℕ} (fit : Fit q rs)
    (len : 4 ≤ rs.length) : inner (1,-1) (iter q m rs (1,1)) ≠ 0 := by
  by_cases hd : Double q rs
  · exact from_front hq fit len hd (front3 hq hm)
  have he : (m:ZMod 3) = 2 := by
    obtain ⟨w,rfl⟩ := hm; push_cast; rw [show (243:ZMod 3) = 0 by decide]; simp
  exact from_end hq (by rw [he]; decide) (by rw [he]; decide) fit hd
    (end3 hq hm fit.rev (by simpa using len))

theorem exclude7 {q : ℕ} (hq : ∃ e : ℕ, q = 7^e) {m : ℤ}
    (hm : ∃ w : ℤ, m = -2 + 343*w) {rs : List ℕ} (fit : Fit q rs)
    (len : 4 ≤ rs.length) : inner (1,-1) (iter q m rs (1,1)) ≠ 0 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  by_cases hd : Double q rs
  · exact from_front hq fit len hd (front7 hq hm)
  have he : (m:ZMod 7) = -2 := by
    obtain ⟨w,rfl⟩ := hm; push_cast; rw [show (343:ZMod 7) = 0 by decide]; simp
  exact from_end hq (by rw [he]; decide) (by rw [he]; decide) fit hd
    (end7 hq hm fit.rev (by simpa using len))

theorem exclude {p q : ℕ} [Fact p.Prime] (hq : ∃ e : ℕ, q = p^e) {m : ℤ}
    (safe : Safe p m) {rs : List ℕ} (fit : Fit q rs)
    (len : 4 ≤ rs.length) : inner (1,-1) (iter q m rs (1,1)) ≠ 0 := by
  rcases safe with reg|⟨rfl,h|h⟩|⟨rfl,h|h⟩
  · by_cases hd : Double q rs
    · exact from_front hq fit len hd (regular_front hq reg)
    · exact from_end hq reg.2.2.1 reg.1 fit hd (regular_end hq reg fit.rev (by simpa using len))
  · exact exclude3 hq h fit len
  · exact fun hz => exclude3 hq h fit.rev (by simpa using len) (rev_zero hz)
  · exact exclude7 hq h fit len
  · exact fun hz => exclude7 hq h fit.rev (by simpa using len) (rev_zero hz)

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

theorem obstruction : OMA.R_oeis_a256174_R1_H2_R2.H1 := by
  intro p e m hp _hm htest rs len pos h1 h2 he
  let : Fact p.Prime := ⟨hp⟩
  have good : Safe p m := htest
  have fit : Fit (p^e) rs := ⟨h1,h2,pos⟩
  apply exclude ⟨e,rfl⟩ good fit len
  rw [cast_iter]
  change (raw (p^e*m) rs).1 = (raw (p^e*m) rs).2 at he
  simp [inner,he]

end BoomResidue

theorem OMA.solution : OMA.R_oeis_a256174_R1_H2_R2.H1 :=
  BoomResidue.obstruction
