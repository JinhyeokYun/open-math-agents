import OMAReductions.R_oeis_a256174_R1_H2_R2_H2_R1

/-!
# A two-sided 5-adic obstruction for A256174

Source https://oeis.org/A256174, conjecture of Chai Wah Wu.
The positive run representation comes from @RoaringRagnar. The
projection lemmas adapt @thehalvo and @minimumnz as in the preceding
proof by @JinhyeokYun (PR #370652). Compare @moussan's PR #344096
for large prime divisors.

Put q = 5^e and m = 4q ± 2. If both alternating sums are strictly
below 2q, every whole run must be q. Away from consecutive whole runs
the reduced action of each fractional run projects onto the first
coordinate, precluding a return. The pair of whole runs is special
since 1 + m² vanishes modulo 5.

Transpose the part on the left of this pair. The return equation
becomes xᵀ C y = 0 with C = [[1 + m², m], [m, m²]], and each of the
two remaining budgets is strictly below q. Reduce each remaining
fraction r/q = u/5^h and record u and h. The first coordinate of an
arm is a 5-adic unit and the second has exact valuation h at the
exposed run. This remains useful when only min(h,5) is known.

The finite check works inward from the exposed ends of the two
arms next to C. It discards equations with a unique least valuation,
charges each revealed run to the corresponding budget and recomputes
the form. A terminal branch also has to satisfy m dividing the product
of the exposed numerators. The cutoff on search depth is conservative.
An unresolved branch at the cutoff fails the check. No bound on the
number of runs in the input is assumed.

For e ≥ 8 the same two checks suffice for all e. They use m ≡ ±2
modulo 5^8 and the lower bound m ≥ 193. The smaller exponents use
the actual m and retain 25 digits. All finite checks use kernel
reduction.
-/

namespace BoomFiveProjection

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

theorem iter_append (q : ℕ) (m : ℤ) (xs ys : List ℕ) (v : Vec) :
    iter q m (xs++ys) v = iter q m xs (iter q m ys v) := by simp [iter]

def HasPair (q : ℕ) (rs : List ℕ) : Prop := ∃ L R, rs = L ++ q::q::R

theorem clean {q : ℕ} (hq : ∃ e : ℕ, q = 5^e) {m : ℤ}
    (gm : (m:ZMod 5) ≠ 1 ∧ 1 + (m:ZMod 5) ≠ 0) {rs : List ℕ}
    (fit : Fit q rs) (hd : ¬HasPair q rs) :
    let z := iter q m rs (1,1)
    First 5 z ∧ ∀ r t, rs = r::t → ((r ≠ q → At 5 z 0) ∧ inner (1,-1) z ≠ 0) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hpos : 0 < q := by obtain ⟨e,rfl⟩ := hq; positivity
  have id : At 5 (1,1) 1 := ⟨1,1,1,by decide,rfl,by norm_num,by norm_num⟩
  induction rs with
  | nil => exact ⟨id.first, by simp⟩
  | cons a rs ih =>
    have t := ih fit.tail (by
      rintro ⟨xs,ys,rfl⟩
      exact hd ⟨a::xs,ys,rfl⟩)
    by_cases h : a = q
    · subst a
      have aux : ∃ b : ZMod 5, At 5 (iter q m (q::rs) (1,1)) b ∧ b ≠ 1 := by
        cases rs with
        | nil =>
          refine ⟨(m:ZMod 5)/(1+(m:ZMod 5)),unit_step hpos m id ?_ ?_,?_⟩
          · simpa using gm.2
          · simpa using div_mul_cancel₀ (m:ZMod 5) gm.2
          · rw [ne_eq,div_eq_iff gm.2,one_mul]
            intro bad
            have e := add_right_cancel (show (0:ZMod 5) + m = 1 + m by rw [zero_add];exact bad)
            exact zero_ne_one e
        | cons b bs =>
          have hb : b ≠ q := by rintro rfl; exact hd ⟨[],bs,rfl⟩
          have w := (t.2 b bs rfl).1 hb
          exact ⟨m,unit_step hpos m w (by simp) (by simp),gm.1⟩
      obtain ⟨b,hb,hb'⟩ := aux
      refine ⟨hb.first, ?_⟩
      intro r u hr
      cases hr
      exact ⟨by simp, hb.diff hb'⟩
    · have hb := project hq fit.head h m t.1
      exact ⟨hb.first, fun _ _ _ => ⟨fun _ => hb,hb.diff zero_ne_one⟩⟩

theorem both_sides {q : ℕ} {L R : List ℕ} (fit : Fit q (L.reverse ++ q::q::R)) :
    (sums L).1 + (sums R).2 < q ∧ (sums L).2 + (sums R).1 < q := by
  have a := fit.1; have b := fit.2.1
  unfold sums at a b
  rw [List.foldr_append,List.foldr_reverse] at a b
  rcases flip_sums L with h|h <;>
    rw [h] at a b <;>
    simp only [sums,List.foldr_cons] at a b ⊢ <;> omega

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

theorem mod5 {e m : ℕ} (he : 0 < e) (form : m = 4*5^e+2 ∨ m+2 = 4*5^e) :
    ((m:ℤ):ZMod 5) ≠ 1 ∧ 1 + ((m:ℤ):ZMod 5) ≠ 0 := by
  have h : ((5^e:ℕ):ZMod 5) = 0 := ZMod.natCast_eq_zero_iff _ _ |>.mpr (dvd_pow_self 5 he.ne')
  rcases form with rfl|hh
  · rw [Int.cast_natCast,Nat.cast_add,Nat.cast_mul,h]
    decide
  · have E := congrArg (fun n : ℕ => (n:ZMod 5)) hh
    rw [Nat.cast_add,Nat.cast_mul,h,mul_zero] at E
    rw [Int.cast_natCast,eq_neg_of_add_eq_zero_left E]
    decide

end BoomFiveProjection

namespace BoomFive

structure Cell where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

structure Config where
  m : ℤ
  k : ℕ
  cap : ℕ
  min : ℕ

structure Box where
  form : Cell
  x : ℕ
  y : ℕ
  prod : ℕ
  left : Bool
  right : Bool

def ord : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,a => if a % 5 = 0 then (ord k (a/5))+1 else 0

def trans (C : Cell) : Cell := ⟨C.a,C.c,C.b,C.d⟩

def attach (m : ℤ) (C : Cell) (a d : ℕ) : Cell :=
  ⟨a*C.a + d*m*C.c, a*C.b + d*m*C.d, d*m*C.a, d*m*C.b⟩

def leftEnd (C : Cell) : Cell := ⟨C.a-C.c,C.b-C.d,0,0⟩
def rightEnd (C : Cell) : Cell := ⟨C.a+C.b,0,C.c+C.d,0⟩

def orient (C : Cell) (l r : ℕ) : Cell :=
  let G := if l = 0 then leftEnd C else C
  if r = 0 then rightEnd G else G

structure Levels where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def levels (k : ℕ) (T : Cell) (l r : ℕ) : Levels :=
  let U := orient T l r
  ⟨ord k U.a.natAbs,ord k U.b.natAbs+r,ord k U.c.natAbs+l,ord k U.d.natAbs+l+r⟩

def ltAll (k a b c d : ℕ) : Bool := decide (a < k ∧ a < b ∧ a < c ∧ a < d)

def prune (k l r : ℕ) (V : Levels) : Bool :=
  ltAll k V.a V.b V.c V.d ||
  (r < 5 && ltAll k V.b V.a V.c V.d) ||
  (l < 5 && ltAll k V.c V.a V.b V.d) ||
  (l < 5 && r < 5 && ltAll k V.d V.a V.b V.c)

def cost (a h : ℕ) : ℕ := a*(625/5^h)

def go (W : Config) (S : Box) (h a : ℕ) (rev : Bool) : Box :=
  let f := if rev then S.right else S.left
  let U := if rev then trans (attach W.m (trans S.form) a (5^h)) else attach W.m S.form a (5^h)
  ⟨U, S.x + (if f then 0 else cost a h), S.y + (if f then cost a h else 0),
    S.prod*a, if rev then S.left else !S.left, if rev then !S.right else S.right⟩

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && every f n

def initial (m : ℤ) : Box := ⟨⟨1+m*m,m,m,m*m⟩,0,0,1,false,true⟩

def Power (i : ℕ) (x : ℤ) : Prop := (5:ℤ)^i ∣ x

def Exact (i : ℕ) (x : ℤ) : Prop :=
  ∃ y : ℤ, x = 5^i*y ∧ ¬(5:ℤ) ∣ y

theorem Exact.power {i : ℕ} {x : ℤ} (h : Exact i x) : Power i x := by
  obtain ⟨y,hy,_⟩ := h; exact ⟨y,hy⟩

theorem Power.weaken {i j : ℕ} {x : ℤ} (h : Power j x) (le : i ≤ j) : Power i x :=
  dvd_trans (pow_dvd_pow (5:ℤ) le) h

theorem Power.mul {i j : ℕ} {x y : ℤ} (h : Power i x) (g : Power j y) :
    Power (i+j) (x*y) := by
  unfold Power; rw [pow_add]; exact mul_dvd_mul h g

theorem units {x y : ℤ} (hx : ¬(5:ℤ) ∣ x) (hy : ¬(5:ℤ) ∣ y) : ¬(5:ℤ) ∣ x*y := by
  intro h
  have hd : 5 ∣ x.natAbs * y.natAbs := by
    rw [←Int.natAbs_mul]
    exact Int.natAbs_dvd_natAbs.mpr h
  rcases (show Nat.Prime 5 by decide).dvd_mul.mp hd with h'|h'
  · exact hx (Int.natAbs_dvd_natAbs.mp h')
  · exact hy (Int.natAbs_dvd_natAbs.mp h')

theorem Exact.mul {i j : ℕ} {x y : ℤ} (h : Exact i x) (g : Exact j y) :
    Exact (i+j) (x*y) := by
  obtain ⟨a,rfl,ha⟩ := h
  obtain ⟨b,rfl,hb⟩ := g
  exact ⟨a*b,by rw [pow_add];ring,units ha hb⟩

theorem Exact.stop {i : ℕ} {x : ℤ} (h : Exact i x) : ¬Power (i+1) x := by
  obtain ⟨a,rfl,ha⟩ := h
  rintro ⟨b,hb⟩
  rw [pow_succ,mul_assoc] at hb
  exact ha ⟨b,mul_left_cancel₀ (by positivity) hb⟩

theorem unit0 {x : ℤ} (h : ¬(5:ℤ) ∣ x) : Exact 0 x := ⟨x,by simp,h⟩

theorem Exact.unit {x : ℤ} (h : Exact 0 x) : ¬(5:ℤ) ∣ x := by
  simpa [Power] using h.stop

theorem unit_add {x y : ℤ} (h : Exact 0 x) (g : (5:ℤ) ∣ y) : Exact 0 (x+y) := by
  apply unit0
  intro f
  exact h.unit (by simpa using dvd_sub f g)

theorem ord_sound (k x : ℕ) :
    5^(ord k x) ∣ x ∧ (ord k x < k → ¬5^(ord k x+1) ∣ x) := by
  induction k generalizing x with
  | zero => simp [ord]
  | succ k ih =>
    rw [ord]
    split
    next h =>
      have hi := ih (x/5)
      have hd := Nat.mul_div_cancel' (Nat.dvd_iff_mod_eq_zero.mpr h)
      constructor
      · rw [pow_succ']
        exact dvd_trans (mul_dvd_mul (dvd_refl 5) hi.1) (dvd_of_eq hd)
      · intro hle hbad
        rw [pow_succ'] at hbad
        exact hi.2 (by omega) (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5) (by simpa [hd] using hbad))
    next h => simp [Nat.dvd_iff_mod_eq_zero,h]

theorem ord_int (k : ℕ) (x : ℤ) :
    Power (ord k x.natAbs) x ∧ (ord k x.natAbs < k → Exact (ord k x.natAbs) x) := by
  obtain ⟨d,e⟩ := ord_sound k x.natAbs
  have hp : Power (ord k x.natAbs) x := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_pow]; exact d
  refine ⟨hp,fun lt => ?_⟩
  obtain ⟨u,hu⟩ := hp
  refine ⟨u,hu,?_⟩
  rintro ⟨v,rfl⟩
  apply e lt
  have hz : Power (ord k x.natAbs + 1) x := ⟨v,by rw [pow_succ,mul_assoc];exact hu⟩
  have hd := Int.natAbs_dvd_natAbs.mpr hz
  rw [Int.natAbs_pow] at hd
  exact hd

def Grade (k d : ℕ) (P : Prop) (x : ℤ) : Prop :=
  Power d x ∧ (d < k → P → Exact d x)

theorem grade (k : ℕ) (a x y : ℤ) {i j : ℕ} (hx : Power i x) (hy : Power j y)
    (ex : i < 5 → Exact i x) (ey : j < 5 → Exact j y) :
    Grade k (ord k a.natAbs + i + j) (i < 5 ∧ j < 5) (a*x*y) := by
  obtain ⟨d,e⟩ := ord_int k a
  exact ⟨(d.mul hx).mul hy,fun le h => ((e (by omega)).mul (ex h.1)).mul (ey h.2)⟩

theorem unique_min {k a b c d : ℕ} {X Y Z T : ℤ} {P : Prop}
    (h : Power k (X+Y+Z+T)) (ha : Grade k a P X) (p : P)
    (hb : Power b Y) (hc : Power c Z) (hd : Power d T) (le : ltAll k a b c d = true) :
    False := by
  simp only [ltAll,decide_eq_true_eq] at le
  apply (ha.2 le.1 p).stop
  have hh := dvd_sub (dvd_sub (dvd_sub (h.weaken le.1) (hd.weaken le.2.2.2))
    (hc.weaken le.2.2.1)) (hb.weaken le.2.1)
  simpa [Power] using hh

abbrev Vec := ℤ × ℤ

def ev (C : Cell) (x y : Vec) : ℤ :=
  C.a*x.1*y.1 + C.b*x.1*y.2 + C.c*x.2*y.1 + C.d*x.2*y.2

def Shape (h : ℕ) (x : Vec) : Prop :=
  Exact 0 x.1 ∧ Power h x.2 ∧ (h < 5 → Exact h x.2)

theorem prune_sound {k l r : ℕ} {C : Cell} {x y : Vec}
    (hx : Shape l x) (hy : Shape r y) (he : Power k (ev C x y))
    (stop : prune k l r ⟨ord k C.a.natAbs,ord k C.b.natAbs+r,ord k C.c.natAbs+l,
      ord k C.d.natAbs+l+r⟩ = true) : False := by
  have A := grade k C.a _ _ hx.1.power hy.1.power (fun _ => hx.1) (fun _ => hy.1)
  have B := grade k C.b _ _ hx.1.power hy.2.1 (fun _ => hx.1) hy.2.2
  have G := grade k C.c _ _ hx.2.1 hy.1.power hx.2.2 (fun _ => hy.1)
  have D := grade k C.d _ _ hx.2.1 hy.2.1 hx.2.2 hy.2.2
  simp only [prune,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at stop
  unfold ev at he
  rcases stop with ((h|⟨hr,h⟩)|⟨hl,h⟩)|⟨⟨hl,hr⟩,h⟩
  · exact unique_min he A (by decide) B.1 G.1 D.1 h
  · exact unique_min (by convert he using 1;ring) B ⟨by decide,hr⟩ A.1 G.1 D.1 h
  · exact unique_min (by convert he using 1;ring) G ⟨hl,by decide⟩ A.1 B.1 D.1 h
  · exact unique_min (by convert he using 1;ring) D ⟨hl,hr⟩ A.1 B.1 G.1 h

abbrev Run := ℕ × ℕ

def Valid (W : Config) (xs : List Run) : Prop :=
  ∀ z ∈ xs, 0 < z.1 ∧ z.1 < 5^z.2 ∧ z.1 % 5 ≠ 0 ∧
    0 < z.2 ∧ min 5 z.2 ≤ W.cap

def height : List Run → ℕ
  | [] => 0
  | a::_ => min 5 a.2

def act (m : ℤ) (z : Run) (v : Vec) : Vec :=
  (z.1*v.1 + (5:ℤ)^z.2*m*v.2, (5:ℤ)^z.2*m*v.1)

def arm (m : ℤ) (xs : List Run) (sign : ℤ) : Vec :=
  xs.foldr (act m) (1,sign)

def prod (xs : List Run) : ℕ := (xs.map Prod.fst).prod

def fee (b i : Bool) : List Run → ℕ
  | [] => 0
  | z::zs => (if b = i then cost z.1 z.2 else 0) + fee (!b) i zs

theorem Valid.tail {W : Config} {z : Run} {xs : List Run}
    (h : Valid W (z::xs)) : Valid W xs := fun r hr => h r (by simp [hr])

theorem Valid.cap {W : Config} {xs : List Run} (h : Valid W xs) : height xs ≤ W.cap := by
  cases xs with
  | nil => simp [height]
  | cons z zs => exact (h z (by simp)).2.2.2.2

theorem Valid.pos {W : Config} {xs : List Run} (h : Valid W xs) : 0 < prod xs := by
  induction xs with
  | nil => simp [prod]
  | cons z zs ih =>
    have a := (h z (by simp)).1
    have b := ih h.tail
    simp only [prod,List.map_cons,List.prod_cons]
    exact Nat.mul_pos a b

theorem height_zero {W : Config} {xs : List Run} (h : Valid W xs) :
    height xs = 0 ↔ xs = [] := by
  cases xs with
  | nil => simp [height]
  | cons z zs =>
    have a := (h z (by simp)).2.2.2.1
    simp only [height,List.cons_ne_nil,iff_false]; omega

theorem exact_arm {W : Config} {xs : List Run} (h : Valid W xs) {m s : ℤ}
    (hm : ¬(5:ℤ) ∣ m) (hs : ¬(5:ℤ) ∣ s) : Shape (height xs) (arm m xs s) := by
  induction xs with
  | nil => exact ⟨unit0 (by change ¬(5:ℤ)∣1; decide), (unit0 hs).power, fun _ => unit0 hs⟩
  | cons z zs ih =>
    obtain ⟨_,_,ha,hd,_⟩ := h z (by simp)
    have hu : ¬(5:ℤ) ∣ (z.1:ℤ) := by exact_mod_cast (show ¬5 ∣ z.1 by simpa [Nat.dvd_iff_mod_eq_zero] using ha)
    have tx := (ih h.tail).1
    set v := arm m zs s
    have he : Exact z.2 ((5:ℤ)^z.2*m*v.1) :=
      ⟨m*v.1,by ring,units hm tx.unit⟩
    change Shape (min 5 z.2) (z.1*v.1+(5:ℤ)^z.2*m*v.2,(5:ℤ)^z.2*m*v.1)
    refine ⟨unit_add (unit0 (units hu tx.unit)) ?_,he.power.weaken (min_le_right _ _),?_⟩
    · have p : (5:ℤ) ∣ 5^z.2 := dvd_pow_self 5 hd.ne'
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left p _) _
    · intro lt; rw [min_eq_right (by omega : z.2 ≤ 5)]; exact he

structure Parameters (W : Config) (m : ℕ) : Prop where
  unit : ¬ (5:ℤ) ∣ (m:ℤ)
  mod : Power W.k ((m:ℤ)-W.m)
  min : W.min ≤ m

structure Meets (W : Config) (m : ℕ) (S : Box) (xs ys : List Run) : Prop where
  L : Valid W xs
  R : Valid W ys
  x : S.x + fee S.left false xs + fee S.right false ys < 625
  y : S.y + fee S.left true xs + fee S.right true ys < 625
  div : m ∣ S.prod * prod xs * prod ys
  score : Power W.k (ev S.form (arm m xs (-1)) (arm m ys 1))

theorem no_prune {W : Config} {m : ℕ} (hm : Parameters W m)
    {S : Box} {xs ys : List Run} (h : Meets W m S xs ys) :
    prune W.k (height xs) (height ys)
      (levels W.k S.form (height xs) (height ys)) ≠ true := by
  intro stop
  have x := exact_arm h.L hm.unit (show ¬(5:ℤ) ∣ -1 by decide)
  have y := exact_arm h.R hm.unit (show ¬(5:ℤ) ∣ 1 by decide)
  let C := orient S.form (height xs) (height ys)
  apply prune_sound (C:=C) x y _ stop
  have eq : ev C (arm m xs (-1)) (arm m ys 1) =
      ev S.form (arm m xs (-1)) (arm m ys 1) := by
    dsimp only [C,orient]
    by_cases hl : height xs = 0 <;> by_cases hr : height ys = 0
    · rw [if_pos hl,if_pos hr]
      rw [(height_zero h.L).mp hl,(height_zero h.R).mp hr]
      simp [ev,leftEnd,rightEnd,arm];ring
    · rw [if_pos hl,if_neg hr,(height_zero h.L).mp hl]
      simp [ev,leftEnd,arm];ring
    · rw [if_neg hl,if_pos hr,(height_zero h.R).mp hr]
      simp [ev,rightEnd,arm];ring
    · rw [if_neg hl,if_neg hr]
  rw [eq];exact h.score

theorem step_congr {W : Config} {m : ℕ} (hm : Parameters W m)
    {C : Cell} {x y : Vec} {z : Run} (h : Power W.k (ev C (act m z x) y)) :
    Power W.k (ev (attach W.m C z.1 (5^z.2)) x y) := by
  have corr := dvd_mul_of_dvd_left hm.mod
    ((5:ℤ)^z.2*(C.a*x.2*y.1+C.b*x.2*y.2+C.c*x.1*y.1+C.d*x.1*y.2))
  have eq : ev (attach W.m C z.1 (5^z.2)) x y =
      ev C (act m z x) y - ((m:ℤ)-W.m) *
      ((5:ℤ)^z.2*(C.a*x.2*y.1+C.b*x.2*y.2+C.c*x.1*y.1+C.d*x.1*y.2)) := by
    simp only [ev,attach,act,Nat.cast_pow,Nat.cast_ofNat];ring
  rw [eq]; exact dvd_sub h corr

theorem swap_ev (C : Cell) (x y : Vec) : ev (trans C) y x = ev C x y := by
  simp only [ev,trans];ring

theorem go_left {W : Config} {m : ℕ} (hm : Parameters W m)
    {S : Box} {z : Run} {xs ys : List Run} (h : Meets W m S (z::xs) ys) :
    Meets W m (go W S z.2 z.1 false) xs ys := by
  refine ⟨h.L.tail,h.R,?_,?_,?_,?_⟩
  · have f := h.x; cases e : S.left <;> simp [go,fee,e] at f ⊢ <;> omega
  · have f := h.y; cases e : S.left <;> simp [go,fee,e] at f ⊢ <;> omega
  · simpa [go,prod,mul_assoc] using h.div
  · apply step_congr (z:=z) hm
    exact h.score

theorem go_right {W : Config} {m : ℕ} (hm : Parameters W m)
    {S : Box} {z : Run} {xs ys : List Run} (h : Meets W m S xs (z::ys)) :
    Meets W m (go W S z.2 z.1 true) xs ys := by
  refine ⟨h.L,h.R.tail,?_,?_,?_,?_⟩
  · have f := h.x; cases e : S.right <;> simp [go,fee,e] at f ⊢ <;> omega
  · have f := h.y; cases e : S.right <;> simp [go,fee,e] at f ⊢ <;> omega
  · simpa [go,prod,mul_assoc,mul_left_comm,mul_comm] using h.div
  · change Power W.k (ev (trans (attach W.m (trans S.form) z.1 (5^z.2))) _ _)
    rw [swap_ev]
    apply step_congr (z:=z) hm
    rw [swap_ev]
    exact h.score

def chooseSide (l r : ℕ) (V : Levels) : Bool :=
  (l = 0 || 5 ≤ l) || (0 < r && r < 5 && (V.b < V.c || (V.b = V.c && r < l)))

/-- Test the new constant coefficient before branching on the next height.
The as yet unexposed arm has unknown second-coordinate valuation. A lower
bound of zero suffices; the other arm retains its old valuation. -/
def initialFilter (d : ℕ) (C : Cell) (l r : ℕ) : Bool :=
  C.a.natAbs % 5^d ≠ 0 && C.b.natAbs % 5^(d-r) = 0 &&
    C.c.natAbs % 5^(d-l) = 0 && C.d.natAbs % 5^(d-l-r) = 0

def cut (k h : ℕ) (V : Levels) (rev : Bool) : ℕ :=
  min k (min (if rev then V.c else V.b) (min V.d (V.a+h)))

def cheap (rev : Bool) (l r d : ℕ) (C : Cell) : Bool :=
  if rev then initialFilter d (if l = 0 then leftEnd C else C) l 0
  else initialFilter d (if r = 0 then rightEnd C else C) 0 r

def walk (W : Config) : ℕ → Box → ℕ → ℕ → Bool
  | 0,S,l,r =>
    prune W.k l r (levels W.k S.form l r) || (l = 0 && r = 0 && S.prod < W.min)
  | z+1,S,l,r =>
    let V := levels W.k S.form l r
    if prune W.k l r V then true else
    if l = 0 ∧ r = 0 then S.prod < W.min else
    let rev := chooseSide l r V
    let h := if rev then r else l
    if ¬(0 < h ∧ h < 5) then false else
    every (fun a =>
      if a%5 = 0 then true else
      let T := go W S h a rev
      if 625 ≤ T.x ∨ 625 ≤ T.y then true else
      if cheap rev l r (cut W.k h V rev) T.form then true else
      every (fun j => if rev then walk W z T l j else walk W z T j r) (W.cap+1))
      (5^h)

def test (W : Config) : Bool :=
  every (fun i => every (fun j => walk W 10 (initial W.m) i j) (W.cap+1)) (W.cap+1)

theorem modulus {x : ℤ} {d : ℕ} :
    x.natAbs % 5^d = 0 ↔ Power d x := by
  rw [←Nat.dvd_iff_mod_eq_zero,Power,←Int.natAbs_dvd_natAbs,Int.natAbs_pow]
  rfl

theorem unmul {a b : ℤ} {i : ℕ} (h : Power i (a*b)) (hb : Exact 0 b) : Power i a := by
  obtain ⟨p,e⟩ := ord_int i a
  by_cases lt : ord i a.natAbs < i
  · exact ((Exact.mul (e lt) hb).stop (h.weaken (by omega))).elim
  · exact p.weaken (by omega)

theorem initial_sound {k l r d : ℕ} {C : Cell} {x y : Vec}
    (hx : Exact 0 x.1) (hy : Exact 0 y.1) (px : Power l x.2) (py : Power r y.2)
    (he : Power k (ev C x y)) (bound : d ≤ k) (stop : initialFilter d C l r = true) :
    False := by
  simp only [initialFilter,Bool.and_eq_true,decide_eq_true_eq,ne_eq,modulus] at stop
  obtain ⟨⟨⟨fa,fb⟩,fc⟩,fd⟩ := stop
  have B : Power d (C.b*x.1*y.2) := ((fb.mul hx.power).mul py).weaken (by omega)
  have G : Power d (C.c*x.2*y.1) := ((fc.mul px).mul hy.power).weaken (by omega)
  have D : Power d (C.d*x.2*y.2) := ((fd.mul px).mul py).weaken (by omega)
  apply fa
  apply unmul (b:=x.1) _ hx
  apply unmul (b:=y.1) _ hy
  have f := dvd_sub (dvd_sub (dvd_sub (he.weaken bound) D) G) B
  simpa [ev,Power] using f

theorem accept_left {W : Config} {m : ℕ} (hm : Parameters W m)
    {S : Box} {xs ys : List Run} (h : Meets W m S xs ys)
    (l d : ℕ) (hd : d ≤ W.k) : cheap false l (height ys) d S.form ≠ true := by
  intro stop
  have x := exact_arm h.L hm.unit (show ¬(5:ℤ) ∣ -1 by decide)
  have y := exact_arm h.R hm.unit (show ¬(5:ℤ) ∣ 1 by decide)
  let C := if height ys = 0 then rightEnd S.form else S.form
  have p : Power 0 (arm m xs (-1)).2 := by simp [Power]
  apply initial_sound (C:=C) x.1 y.1 p y.2.1 _ hd stop
  have eq : ev C (arm m xs (-1)) (arm m ys 1) =
      ev S.form (arm m xs (-1)) (arm m ys 1) := by
    dsimp [C]
    split
    next h0 =>
      rw [(height_zero h.R).mp h0]
      simp [ev,rightEnd,arm];ring
    next => rfl
  rw [eq];exact h.score

theorem accept_right {W : Config} {m : ℕ} (hm : Parameters W m)
    {S : Box} {xs ys : List Run} (h : Meets W m S xs ys)
    (r d : ℕ) (hd : d ≤ W.k) : cheap true (height xs) r d S.form ≠ true := by
  intro stop
  have x := exact_arm h.L hm.unit (show ¬(5:ℤ) ∣ -1 by decide)
  have y := exact_arm h.R hm.unit (show ¬(5:ℤ) ∣ 1 by decide)
  let C := if height xs = 0 then leftEnd S.form else S.form
  have p : Power 0 (arm m ys 1).2 := by simp [Power]
  apply initial_sound (C:=C) x.1 y.1 x.2.1 p _ hd stop
  have eq : ev C (arm m xs (-1)) (arm m ys 1) =
      ev S.form (arm m xs (-1)) (arm m ys 1) := by
    dsimp [C]
    split
    next h0 =>
      rw [(height_zero h.L).mp h0]
      simp [ev,leftEnd,arm];ring
    next => rfl
  rw [eq];exact h.score

theorem every_ok {f : ℕ → Bool} {n i : ℕ} (h : every f n = true) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (show i ≤ n by omega) with rfl|le
    · exact h.1
    · exact ih h.2 le

theorem no_end {W : Config} {m : ℕ} (hm : Parameters W m)
    {S : Box} {xs ys : List Run} (h : Meets W m S xs ys)
    (hx : height xs = 0) (hy : height ys = 0) (hprod : S.prod < W.min)
    (hs : 0 < S.prod) : False := by
  have d := h.div
  rw [(height_zero h.L).mp hx,(height_zero h.R).mp hy] at d
  have dvd : m ∣ S.prod := by simpa [prod] using d
  exact (Nat.not_le.mpr (lt_of_lt_of_le hprod hm.min)) (Nat.le_of_dvd hs dvd)

theorem walk_sound {W : Config} {m : ℕ} (hm : Parameters W m)
    {S : Box} {xs ys : List Run} (hs : 0 < S.prod) (h : Meets W m S xs ys)
    (fuel : ℕ) (chk : walk W fuel S (height xs) (height ys) = true) : False := by
  induction fuel generalizing S xs ys with
  | zero =>
    simp only [walk,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at chk
    rcases chk with stop|⟨⟨l,r⟩,small⟩
    · exact no_prune hm h stop
    · exact no_end hm h l r small hs
  | succ z ih =>
    rw [walk] at chk
    dsimp only at chk
    rw [if_neg (no_prune hm h)] at chk
    split at chk
    next done => exact no_end hm h done.1 done.2 (of_decide_eq_true chk) hs
    next active =>
      cases rev : chooseSide (height xs) (height ys) (levels W.k S.form (height xs) (height ys))
        <;> simp only [rev,if_true,Bool.false_eq_true,if_false] at chk
      · split at chk
        next => contradiction
        next ext =>
          have lim : 0 < height xs ∧ height xs < 5 := by simpa using ext
          cases xs with
          | nil => simp [height] at lim
          | cons a xs =>
            have ha := h.L a (by simp)
            have he : height (a::xs) = a.2 := by simp only [height] at *; omega
            rw [he] at chk
            have c := every_ok chk ha.2.1
            rw [if_neg ha.2.2.1] at c
            have t := go_left hm h
            split at c
            next capacityExceeded =>
              have tx := t.x; have ty := t.y
              omega
            next notover =>
              split at c
              next chopped =>
                exact accept_left hm t a.2 _ (min_le_left _ _) chopped
              next keep =>
                have ok := every_ok c (Nat.lt_succ_of_le t.L.cap)
                exact ih (by simpa [go] using Nat.mul_pos hs ha.1) t ok
      · split at chk
        next => contradiction
        next ext =>
          have lim : 0 < height ys ∧ height ys < 5 := by simpa using ext
          cases ys with
          | nil => simp [height] at lim
          | cons a ys =>
            have ha := h.R a (by simp)
            have he : height (a::ys) = a.2 := by simp only [height] at *; omega
            rw [he] at chk
            have c := every_ok chk ha.2.1
            rw [if_neg ha.2.2.1] at c
            have t := go_right hm h
            split at c
            next capacityExceeded =>
              have tx := t.x; have ty := t.y
              omega
            next notover =>
              split at c
              next chopped =>
                exact accept_right hm t a.2 _ (min_le_left _ _) chopped
              next keep =>
                have ok := every_ok c (Nat.lt_succ_of_le t.R.cap)
                exact ih (by simpa [go] using Nat.mul_pos hs ha.1) t ok

theorem test_sound {W : Config} {m : ℕ} (hm : Parameters W m) (ht : test W = true)
    {xs ys : List Run} (h : Meets W m (initial W.m) xs ys) : False := by
  apply walk_sound hm (by decide : 0 < 1) h 10
  unfold test at ht
  have u := every_ok ht (Nat.lt_succ_of_le h.L.cap)
  exact every_ok u (Nat.lt_succ_of_le h.R.cap)

theorem every_succ {f : ℕ → Bool} {n : ℕ} (a : f n = true) (b : every f n = true) : every f (n+1) = true := by
  simp only [every,a,b,Bool.and_self]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem test22 : test ⟨22,25,1,0⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem test18 : test ⟨18,25,1,0⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem test102 : test ⟨102,25,2,0⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem test98 : test ⟨98,25,2,0⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem test502_0 : every (walk ⟨502,25,3,0⟩ 10 (initial 502) 0) 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem test502_1 : every (walk ⟨502,25,3,0⟩ 10 (initial 502) 1) 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem test502_2 : every (walk ⟨502,25,3,0⟩ 10 (initial 502) 2) 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem test502_3 : every (walk ⟨502,25,3,0⟩ 10 (initial 502) 3) 4 = true := by decide +kernel

theorem test502 : test ⟨502,25,3,0⟩ = true := by
  unfold test
  exact (every_succ test502_3 (every_succ test502_2 (every_succ test502_1 (every_succ test502_0 rfl))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem test498 : test ⟨498,25,3,0⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem test2502_0 : every (walk ⟨2502,25,4,0⟩ 10 (initial 2502) 0) 5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem test2502_1 : every (walk ⟨2502,25,4,0⟩ 10 (initial 2502) 1) 5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem test2502_2 : every (walk ⟨2502,25,4,0⟩ 10 (initial 2502) 2) 5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem test2502_3 : every (walk ⟨2502,25,4,0⟩ 10 (initial 2502) 3) 5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem test2502_4 : every (walk ⟨2502,25,4,0⟩ 10 (initial 2502) 4) 5 = true := by decide +kernel

theorem test2502 : test ⟨2502,25,4,0⟩ = true := by
  unfold test
  exact (every_succ test2502_4 (every_succ test2502_3 (every_succ test2502_2 (every_succ test2502_1 (every_succ test2502_0 rfl)))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem test2498 : test ⟨2498,25,4,0⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem test12502 : test ⟨12502,25,5,0⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem test12498 : test ⟨12498,25,5,0⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem test62502 : test ⟨62502,25,5,0⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem test62498 : test ⟨62498,25,5,0⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem test312502 : test ⟨312502,25,5,0⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem test312498 : test ⟨312498,25,5,0⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem test_pos : test ⟨2,8,5,193⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem test_neg : test ⟨-2,8,5,193⟩ = true := by decide +kernel

theorem calibration {e m : ℕ} (he : 0 < e) (form : m = 4*5^e+2 ∨ m+2 = 4*5^e) :
    ∃ W : Config, W.cap = min 5 e ∧ Parameters W m ∧ test W = true := by
  by_cases small : e < 8
  · rcases (show e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=7 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rcases form with rfl|ha
      · exact ⟨⟨22,25,1,0⟩,rfl,⟨by decide,⟨0,by decide⟩,by decide⟩,test22⟩
      · have eq : m = 18 := by norm_num at ha; omega
        subst m
        exact ⟨⟨18,25,1,0⟩,rfl,⟨by decide,⟨0,by decide⟩,by decide⟩,test18⟩
    · rcases form with rfl|ha
      · exact ⟨⟨102,25,2,0⟩,rfl,⟨by decide,⟨0,by decide⟩,by decide⟩,test102⟩
      · have eq : m = 98 := by norm_num at ha; omega
        subst m
        exact ⟨⟨98,25,2,0⟩,rfl,⟨by decide,⟨0,by decide⟩,by decide⟩,test98⟩
    · rcases form with rfl|ha
      · exact ⟨⟨502,25,3,0⟩,rfl,⟨by decide,⟨0,by decide⟩,by decide⟩,test502⟩
      · have eq : m = 498 := by norm_num at ha; omega
        subst m
        exact ⟨⟨498,25,3,0⟩,rfl,⟨by decide,⟨0,by decide⟩,by decide⟩,test498⟩
    · rcases form with rfl|ha
      · exact ⟨⟨2502,25,4,0⟩,rfl,⟨by decide,⟨0,by decide⟩,by decide⟩,test2502⟩
      · have eq : m = 2498 := by norm_num at ha; omega
        subst m
        exact ⟨⟨2498,25,4,0⟩,rfl,⟨by decide,⟨0,by decide⟩,by decide⟩,test2498⟩
    · rcases form with rfl|ha
      · exact ⟨⟨12502,25,5,0⟩,rfl,⟨by decide,⟨0,by decide⟩,by decide⟩,test12502⟩
      · have eq : m = 12498 := by norm_num at ha; omega
        subst m
        exact ⟨⟨12498,25,5,0⟩,rfl,⟨by decide,⟨0,by decide⟩,by decide⟩,test12498⟩
    · rcases form with rfl|ha
      · exact ⟨⟨62502,25,5,0⟩,rfl,⟨by decide,⟨0,by decide⟩,by decide⟩,test62502⟩
      · have eq : m = 62498 := by norm_num at ha; omega
        subst m
        exact ⟨⟨62498,25,5,0⟩,rfl,⟨by decide,⟨0,by decide⟩,by decide⟩,test62498⟩
    · rcases form with rfl|ha
      · exact ⟨⟨312502,25,5,0⟩,rfl,⟨by decide,⟨0,by decide⟩,by decide⟩,test312502⟩
      · have eq : m = 312498 := by norm_num at ha; omega
        subst m
        exact ⟨⟨312498,25,5,0⟩,rfl,⟨by decide,⟨0,by decide⟩,by decide⟩,test312498⟩
  · have div : (5:ℕ)^8 ∣ 5^e := pow_dvd_pow 5 (by omega)
    obtain ⟨z,hz⟩ := div
    have pos : 0 < (5:ℕ)^e := by positivity
    norm_num at hz
    have cap : 5 = min 5 e := by omega
    rcases form with hf|hf
    · refine ⟨⟨2,8,5,193⟩,cap,⟨?_,?_,?_⟩,test_pos⟩
      · rintro ⟨a,ha⟩
        omega
      · exact ⟨4*(z:ℤ),by norm_num;omega⟩
      · change 193 ≤ m;omega
    · refine ⟨⟨-2,8,5,193⟩,cap,⟨?_,?_,?_⟩,test_neg⟩
      · rintro ⟨a,ha⟩
        omega
      · exact ⟨4*(z:ℤ),by norm_num;omega⟩
      · change 193 ≤ m;omega

open BoomFiveProjection

theorem segment {r e : ℕ} (hr : 0 < r ∧ r < 5^e) :
    ∃ t a h : ℕ, 0 < t ∧ r = t*a ∧ 5^e = t*5^h ∧ a%5 ≠ 0 ∧ 0 < h ∧ h ≤ e := by
  induction e generalizing r with
  | zero => simp at hr; omega
  | succ e ih =>
    by_cases d : 5 ∣ r
    · obtain ⟨k,rfl⟩ := d
      rw [pow_succ'] at hr
      obtain ⟨t,a,h,pt,eq,eq',unit,hpos,le⟩ := ih (r:=k) (by omega)
      exact ⟨5*t,a,h,by positivity,by rw [eq]; ring,by rw [pow_succ',eq']; ring,
        unit,hpos,by omega⟩
    · exact ⟨1,r,e+1,by decide,by simp,by simp,fun eq => d (Nat.dvd_iff_mod_eq_zero.mpr eq),
        Nat.succ_pos _,le_rfl⟩

theorem fee_bound {r q t a h : ℕ} (hr : r = t*a) (hq : q = t*5^h) :
    q * cost a h ≤ 625*r := by
  rw [hq,hr,cost]
  calc
    _ = (t*a)*(5^h*(625/5^h)) := by ring
    _ ≤ (t*a)*625 := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ = _ := Nat.mul_comm _ _

theorem fee_flip (xs : List Run) :
    fee true false xs = fee false true xs ∧ fee true true xs = fee false false xs := by
  induction xs with
  | nil => simp [fee]
  | cons z zs ih => simp [fee,ih.1,ih.2]

theorem normalize {W : Config} {e : ℕ} (hcap : W.cap = min 5 e) (m sign : ℤ)
    (L : List ℕ) (small : ∀ r ∈ L, 0 < r ∧ r < 5^e) :
    ∃ xs : List Run, ∃ k : ℕ, 0 < k ∧ Valid W xs ∧
      iter (5^e) m L (1,sign) =
        ((k:ℤ)*(arm m xs sign).1,(k:ℤ)*(arm m xs sign).2) ∧
      5^e*fee false false xs ≤ 625*(sums L).1 ∧
      5^e*fee false true xs ≤ 625*(sums L).2 := by
  induction L with
  | nil => exact ⟨[],1,by decide,by simp [Valid],by simp [arm,iter],by simp [fee],by simp [fee]⟩
  | cons r rs ih =>
    obtain ⟨hr,hrest⟩ := List.forall_mem_cons.mp small
    obtain ⟨xs,k,hk,v,eq,cx,cy⟩ := ih hrest
    obtain ⟨t,a,h,ht,re,qe,hu,hp,hl⟩ := segment hr
    have fr := fee_bound re qe
    refine ⟨(a,h)::xs,t*k,Nat.mul_pos ht hk,?_,?_,?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · have lt : a < 5^h := Nat.lt_of_mul_lt_mul_left (by rw [← re,← qe];exact hr.2)
        exact ⟨by change 0 < a; omega,lt,hu,hp,by rw [hcap];exact min_le_min_left _ hl⟩
      · exact v z hz
    · change step _ m r (iter (5^e) m rs (1,sign)) = _
      rw [eq,re,qe]
      simp only [arm,List.foldr_cons,step,act,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      congr 1 <;> ring
    · simp [sums_cons,fee,(fee_flip xs).1,mul_add]
      omega
    · simp [sums_cons,fee,(fee_flip xs).2,cx]

theorem arm_mod (m : ℕ) (xs : List Run) (s : ℤ) :
    ∃ a : ℤ, (arm m xs s).1 = (prod xs:ℤ) + m*a := by
  induction xs with
  | nil => exact ⟨0,by simp [arm,prod]⟩
  | cons z zs ih =>
    obtain ⟨a,eq⟩ := ih
    refine ⟨z.1*a+(5:ℤ)^z.2*(arm m zs s).2,?_⟩
    change (z.1:ℤ)*(arm m zs s).1 + (5:ℤ)^z.2*m*(arm m zs s).2 = _
    rw [eq]
    simp only [prod,List.map_cons,List.prod_cons,Nat.cast_mul]
    ring

theorem prod_dvd {m : ℕ} {xs ys : List Run}
    (h : ev (initial m).form (arm m xs (-1)) (arm m ys 1) = 0) :
    m ∣ prod xs * prod ys := by
  obtain ⟨a,ha⟩ := arm_mod m xs (-1)
  obtain ⟨b,hb⟩ := arm_mod m ys 1
  let x := arm m xs (-1)
  let y := arm m ys 1
  change ev (initial m).form x y = 0 at h
  have hi : (m:ℤ) ∣ x.1*y.1 := by
    refine ⟨-(m*x.1*y.1+x.1*y.2+x.2*y.1+m*x.2*y.2),?_⟩
    simp only [ev,initial] at h
    linear_combination h
  have hd : (m:ℤ) ∣ (prod xs:ℤ)*(prod ys:ℤ) := by
    change (m:ℤ) ∣ (arm m xs (-1)).1*(arm m ys 1).1 at hi
    rw [ha,hb] at hi
    obtain ⟨z,hz⟩ := hi
    refine ⟨z-((prod xs:ℤ)*b+a*(prod ys:ℤ)+m*a*b),?_⟩
    linear_combination hz
  exact_mod_cast hd

theorem from_exact {W : Config} {m : ℕ} (hm : Parameters W m) {x y : Vec}
    (h : ev (initial m).form x y = 0) : Power W.k (ev (initial W.m).form x y) := by
  have eq : ev (initial W.m).form x y =
      ev (initial m).form x y - ((m:ℤ)-W.m) *
        (((m:ℤ)+W.m)*(x.1*y.1+x.2*y.2)+x.1*y.2+x.2*y.1) := by
    simp only [ev,initial];ring
  rw [eq,h]
  exact dvd_sub (dvd_zero _) (dvd_mul_of_dvd_left hm.mod _)

theorem center {q : ℕ} {m : ℤ} {L R : List ℕ} (hq : 0 < q)
    (h : BoomFiveProjection.inner (1,-1) (iter q m (L.reverse ++ q::q::R) (1,1)) = 0) :
    ev (initial m).form (iter q m L (1,-1)) (iter q m R (1,1)) = 0 := by
  rw [iter_append,dual,List.reverse_reverse] at h
  let x := iter q m L (1,-1)
  let y := iter q m R (1,1)
  change BoomFiveProjection.inner x (step q m q (step q m q y)) = 0 at h
  have eq : BoomFiveProjection.inner x (step q m q (step q m q y)) = (q:ℤ)^2 * ev (initial m).form x y := by
    simp only [step,BoomFiveProjection.inner,ev,initial];ring
  rw [eq] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

theorem budget {q x y r s : ℕ} (hx : q*x ≤ 625*r) (hy : q*y ≤ 625*s)
    (hr : r+s < q) : x+y < 625 := by
  apply Nat.lt_of_mul_lt_mul_left (a:=q)
  rw [Nat.mul_add,Nat.mul_comm q 625]
  omega

theorem shrink {W : Config} {e m : ℕ} (cap : W.cap = min 5 e) (hm : Parameters W m)
    (ht : test W = true) {L R : List ℕ} (fit : Fit (5^e) (L.reverse ++ 5^e::5^e::R))
    (h : BoomFiveProjection.inner (1,-1) (iter (5^e) m (L.reverse ++ 5^e::5^e::R) (1,1)) = 0) : False := by
  obtain ⟨u,v⟩ := both_sides fit
  have hl : ∀ r ∈ L, 0 < r ∧ r < 5^e := by
    intro r hr
    have le := sums_bound hr
    exact ⟨fit.2.2 r (by simp [hr]),by omega⟩
  have hr : ∀ r ∈ R, 0 < r ∧ r < 5^e := by
    intro r hr
    have le := sums_bound hr
    exact ⟨fit.2.2 r (by simp [hr]),by omega⟩
  obtain ⟨xs,a,ha,lvalid,leq,lx,ly⟩ := normalize cap m (-1) L hl
  obtain ⟨ys,b,hb,rvalid,req,rx,ry⟩ := normalize cap m 1 R hr
  have z := center (by positivity) h
  rw [leq,req] at z
  have exactZero : ev (initial m).form (arm m xs (-1)) (arm m ys 1) = 0 := by
    apply (mul_eq_zero.mp (show (a:ℤ)*b * ev (initial m).form (arm m xs (-1)) (arm m ys 1) = 0 by
      convert z using 1
      simp only [ev]
      ring)).resolve_left (by positivity)
  apply test_sound hm ht (xs:=xs) (ys:=ys)
  refine ⟨lvalid,rvalid,?_,?_,?_,from_exact hm exactZero⟩
  · simpa only [initial,zero_add,(fee_flip ys).1] using budget lx ry u
  · simpa only [initial,zero_add,(fee_flip ys).2] using budget ly rx v
  · simpa only [initial,one_mul] using prod_dvd exactZero

theorem obstruction : OMA.R_oeis_a256174_R1_H2_R2_H2_R1.H1 := by
  intro e m he form rs len pos t1 t2 ret
  have fit : Fit (5^e) rs := ⟨t1,t2,pos⟩
  have eq : BoomFiveProjection.inner (1,-1) (iter (5^e) m rs (1,1)) = 0 := by
    rw [cast_iter]
    change (raw (5^e*m) rs).1 = (raw (5^e*m) rs).2 at ret
    simp [BoomFiveProjection.inner,ret]
  have pair : HasPair (5^e) rs := by
    by_contra bad
    have hd := BoomFiveProjection.clean ⟨e,rfl⟩ (mod5 he form) fit bad
    cases rs with
    | nil => simp at len
    | cons r t => exact (hd.2 r t rfl).2 eq
  obtain ⟨A,R,rfl⟩ := pair
  obtain ⟨W,cap,hm,ht⟩ := calibration he form
  rw [← List.reverse_reverse A] at fit eq
  exact shrink cap hm ht fit eq

end BoomFive

theorem OMA.solution : OMA.R_oeis_a256174_R1_H2_R2_H2_R1.H1 :=
  BoomFive.obstruction
