import OMAReductions.R_oeis_a000926_R1

/-! Adapted from the A181564 reduced-form proof and both accepted Idoneal finite certificates. -/
namespace EulerCriterion
private def IsIdoneal (n : ℕ) : Prop := 0<n ∧
  ¬∃ a b c : ℕ, 0<a ∧ a<b ∧ b<c ∧ n=a*b+b*c+a*c
end EulerCriterion
namespace SemiprimeIdoneal

open EulerCriterion

/-- The middle coefficient of this integral binary quadratic form is `2 * B`. -/
private def form (A B C x y : ℤ) : ℤ := A * x ^ 2 + 2 * B * x * y + C * y ^ 2

/-- Reduce the leading coefficient by shifts and swaps, keeping a vector of the same value. -/
private theorem reduce_form (n : ℕ) (A B C x y : ℤ) (hA : 0 < A) (hn : 0 < n)
    (hdet : A * C - B ^ 2 = n) :
    ∃ a b c u v : ℤ, 0 < a ∧ 0 ≤ b ∧ 2 * b ≤ a ∧ a ≤ c ∧
      a * c - b ^ 2 = n ∧ form a b c u v = form A B C x y := by
  let k := (B + A / 2) / A
  let b := B - A * k
  let c := C - 2 * B * k + A * k ^ 2
  have hk : (B + A / 2) % A = b + A / 2 := by
    have := Int.emod_add_mul_ediv (B + A / 2) A
    dsimp [b, k]
    omega
  have hb : -A ≤ 2 * b ∧ 2 * b ≤ A := by
    have h₁ := Int.emod_nonneg (B + A / 2) hA.ne'
    have h₂ := Int.emod_lt_of_pos (B + A / 2) hA
    omega
  have he : A * c - b ^ 2 = n := by
    dsimp [c, b]
    linear_combination hdet
  have hc : 0 < c := by
    have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hA.le h, sq_nonneg b]
  have hv : form A b c (x + k * y) y = form A B C x y := by simp only [form, b, c]; ring
  by_cases hs : c < A
  · obtain ⟨a', b', c', u, v, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
      reduce_form n c b A y (x + k * y) hc hn (by rwa [mul_comm c A])
    refine ⟨a', b', c', u, v, h₁, h₂, h₃, h₄, h₅, h₆.trans ?_⟩
    rw [← hv]
    simp only [form]
    ring
  · by_cases h : 0 ≤ b
    · exact ⟨A, b, c, x + k * y, y, hA, h, hb.2, by omega, he, hv⟩
    · refine ⟨A, -b, c, -(x + k * y), y, hA, by omega, by omega, by omega, ?_, ?_⟩
      · simpa only [neg_sq] using he
      · rw [← hv]
        simp only [form]
        ring
termination_by A.toNat
decreasing_by exact (Int.toNat_lt_toNat hA).mpr hs

private theorem abs_sq_cast (x : ℤ) : (x.natAbs : ℤ) ^ 2 = x ^ 2 := by
  rw [Int.natCast_natAbs, sq_abs]

private theorem first_coord_pos {r d k l x y : ℕ}
    (hr : r.Prime) (hd : 0 < d) (hdr : d < r) (hrn : ¬r ∣ k * l)
    (h : d * r = k * x ^ 2 + l * y ^ 2) : 0 < x := by
  by_contra! hx
  have hx0 : x = 0 := by omega
  simp [hx0] at h
  have hy : r ∣ y := by
    have hv : r ∣ l * y ^ 2 := h ▸ dvd_mul_left r d
    rcases hr.dvd_mul.mp hv with hrl | hry
    · exact (hrn (dvd_mul_of_dvd_right hrl k)).elim
    · exact hr.dvd_of_dvd_pow hry
  have hsq : r ^ 2 ∣ d * r := h ▸ dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hy 2) l
  rw [pow_two] at hsq
  exact (not_le_of_gt hdr) (Nat.le_of_dvd hd (Nat.dvd_of_mul_dvd_mul_right hr.pos hsq))

private theorem positive_diagonal {n r d : ℕ} (hr : r.Prime) (hd : 0 < d) (hdr : d < r)
    (hrn : ¬r ∣ n) (k l x y : ℤ) (hk : 0 < k) (hl : 0 < l)
    (hkl : k ≤ l) (hprod : k * l = n) (h : (d : ℤ) * r = k * x ^ 2 + l * y ^ 2) :
    ∃ k l x y : ℕ, 0 < k ∧ k ≤ l ∧ k * l = n ∧ 0 < x ∧ 0 < y ∧
      d * r = k * x ^ 2 + l * y ^ 2 := by
  have hk' : (k.natAbs : ℤ) = k := by rw [Int.natCast_natAbs, abs_of_nonneg hk.le]
  have hl' : (l.natAbs : ℤ) = l := by rw [Int.natCast_natAbs, abs_of_nonneg hl.le]
  have hprod' : k.natAbs * l.natAbs = n := by exact_mod_cast (by rwa [hk', hl'] :
    (k.natAbs : ℤ) * (l.natAbs : ℤ) = n)
  have h' : d * r = k.natAbs * x.natAbs ^ 2 + l.natAbs * y.natAbs ^ 2 := by
    exact_mod_cast (by rwa [hk', hl', abs_sq_cast, abs_sq_cast] :
      (d : ℤ) * r = (k.natAbs : ℤ) * (x.natAbs : ℤ) ^ 2 + (l.natAbs : ℤ) * (y.natAbs : ℤ) ^ 2)
  have hpr : ¬r ∣ k.natAbs * l.natAbs := hprod' ▸ hrn
  refine ⟨k.natAbs, l.natAbs, x.natAbs, y.natAbs, ?_, ?_, hprod',
    first_coord_pos hr hd hdr hpr h',
    first_coord_pos (k := l.natAbs) (l := k.natAbs) (y := x.natAbs) hr hd hdr ?_ ?_, h'⟩
  · exact_mod_cast (by rwa [hk'] : 0 < (k.natAbs : ℤ))
  · exact_mod_cast (by rwa [hk', hl'] : (k.natAbs : ℤ) ≤ l.natAbs)
  · simpa only [mul_comm] using hpr
  · simpa only [add_comm] using h'

/-- Every odd prime with a nonzero square root of `−n` modulo it is represented
by a diagonal form of determinant `n`, after multiplying the prime by at most two. -/
theorem diagonal_of_root {n r : ℕ} (hi : IsIdoneal n) (hr : r.Prime) (hr2 : 2 < r)
    (hrn : ¬r ∣ n) (hroot : ∃ t : ZMod r, t ^ 2 = -(n : ZMod r)) :
    ∃ d k l x y : ℕ, (d = 1 ∨ d = 2) ∧ 0 < k ∧ k ≤ l ∧ k * l = n ∧ 0 < x ∧ 0 < y ∧
      d * r = k * x ^ 2 + l * y ^ 2 := by
  let : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨z, hz⟩ := hroot
  let t : ℤ := z.val
  have htz : (t : ZMod r) = z := by dsimp [t]; norm_cast; exact ZMod.natCast_zmod_val z
  have hdvd : (r : ℤ) ∣ (n : ℤ) + t ^ 2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [htz, hz, add_neg_cancel]
  obtain ⟨C, hC⟩ := hdvd
  have hdet : (r : ℤ) * C - t ^ 2 = n := by linarith
  obtain ⟨a, b, c, u, v, ha, hb, hab, hac, he, hv⟩ :=
    reduce_form n r t C 1 0 (by exact_mod_cast hr.pos) hi.1 hdet
  simp [form] at hv
  have out {d : ℕ} (hd : d = 1 ∨ d = 2) (k l x y : ℤ) (hk : 0 < k) (hl : 0 < l)
      (hkl : k ≤ l) (hp : k * l = n) (h : (d : ℤ) * r = k * x ^ 2 + l * y ^ 2) :
      ∃ d k l x y : ℕ, (d = 1 ∨ d = 2) ∧ 0 < k ∧ k ≤ l ∧ k * l = n ∧ 0 < x ∧ 0 < y ∧
        d * r = k * x ^ 2 + l * y ^ 2 := by
    obtain ⟨k', l', x', y', hk', hkl', hp', hx', hy', he'⟩ :=
      positive_diagonal hr (by omega) (by omega) hrn k l x y hk hl hkl hp h
    exact ⟨d, k', l', x', y', hd, hk', hkl', hp', hx', hy', he'⟩
  by_cases hb0 : b = 0
  · subst b
    apply out (Or.inl rfl) a c u v ha (by omega) hac (by simpa using he)
    simpa using hv.symm
  by_cases hab' : 2 * b = a
  · subst a
    exact out (d := 2) (Or.inr rfl) b (2 * c - b) (2 * u + v) v
      (by omega) (by omega) (by omega) (by linear_combination he) (by linear_combination -2 * hv)
  by_cases hac' : a = c
  · subst c
    exact out (d := 2) (Or.inr rfl) (a - b) (a + b) (u - v) (u + v)
      (by omega) (by omega) (by omega) (by linear_combination he) (by linear_combination -2 * hv)
  · exfalso
    apply hi.2
    have htriple : (n : ℤ) = b * (a - b) + (a - b) * (c - b) + b * (c - b) := by
      linear_combination -he
    have hb' : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb
    have ha' : ((a - b).toNat : ℤ) = a - b := Int.toNat_of_nonneg (by omega)
    have hc' : ((c - b).toNat : ℤ) = c - b := Int.toNat_of_nonneg (by omega)
    refine ⟨b.toNat, (a - b).toNat, (c - b).toNat, by omega, by omega, by omega, ?_⟩
    exact_mod_cast (by rwa [hb', ha', hc'] : (n : ℤ) =
      (b.toNat : ℤ) * ((a - b).toNat : ℤ) + ((a - b).toNat : ℤ) * ((c - b).toNat : ℤ) +
        (b.toNat : ℤ) * ((c - b).toNat : ℤ))


end SemiprimeIdoneal
/-! # A modular sieve for the finite idoneal-number range -/
-- Credit: @steveDOTdigital
namespace OMA.IdonealSieve
open Finset

-- Each residue mask marks residues without a usable square root of minus n.
private structure Row where
  q : ℕ
  mask : ℕ
  depth : ℕ
  deriving DecidableEq

private def rows : List Row := [
  ⟨3,3,15⟩,
  ⟨5,13,14⟩,
  ⟨7,23,14⟩,
  ⟨11,571,13⟩,
  ⟨13,2533,13⟩,
  ⟨17,23785,12⟩,
  ⟨19,199411,12⟩,
  ⟨23,340831,12⟩,
  ⟨29,204397837,12⟩,
  ⟨31,303908791,12⟩,
  ⟨37,41370444133,11⟩,
  ⟨41,328519579849,11⟩,
  ⟨43,3678700564051,11⟩,
  ⟨47,4626135339999,11⟩,
  ⟨53,3697175711994157,11⟩,
  ⟨59,156326468341437115,11⟩,
  ⟨61,642916798280633797,11⟩,
  ⟨67,61808106872519771731,10⟩,
  ⟨71,20052041432995567487,10⟩,
  ⟨73,384875580742593342625,10⟩,
  ⟨79,89932533647391829339959,10⟩,
  ⟨83,2911111237809585785085595,10⟩,
  ⟨89,92163013807473543562719433,10⟩,
  ⟨97,6380052750319376475725948065,10⟩,
  ⟨101,984868415575749434490170416525,10⟩,
  ⟨103,1760368345969468176824550810519,10⟩,
  ⟨107,50079290986288516948354744811035,10⟩,
  ⟨109,176014145500707040523653282164037,10⟩,
  ⟨113,1797644397492755318821822240789609,10⟩,
  ⟨127,30790515292689894969866990722818747159,10⟩,
  ⟨131,736595995152387833549853625256200223419,9⟩,
  ⟨137,30179077125861480759279369339831925617769,9⟩,
  ⟨139,264983527547230301571683161851591864167155,9⟩,
  ⟨149,271771707175801987860979625893642796133580045,9⟩,
  ⟨151,425021430996567349671854096638566139059703607,9⟩,
  ⟨157,56382897303629494179631795089211348116942651877,9⟩]

private def tile (q m : ℕ) : ℕ → ℕ
  | 0 => m
  | d+1 => let v := tile q m d; v ||| (v <<< (q*2^d))

private def width := 65536

private def rowBits (r : Row) (b : ℕ) : ℕ :=
  ((tile r.q r.mask r.depth) >>> ((b*width)%r.q)) |||
    (if b = 0 then 2^(r.q*r.q+1)-1 else 0)

private def survivors (b : ℕ) : ℕ :=
  rows.foldl (fun w r => w &&& rowBits r b) (2^width-1)

private def Rep (n : ℕ) := ∃ a b c : ℕ, 0<a ∧ a<b ∧ b<c ∧ n=a*b+b*c+a*c

-- n+a²=qv and 2a<q<v give (a,b,c)=(a,q-a,v-a).
private lemma factor {n a q : ℕ} (ha : 0 < a) (h : 2*a < q)
    (divide : q ∣ n+a*a) (large : q*q < n) : Rep n := by
  obtain ⟨v,hv⟩ := divide
  have gt : q < v := by
    by_contra! no
    have := Nat.mul_le_mul_left q no
    omega
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ q by omega)
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ v by omega)
  exact ⟨a,b,c,ha,by omega,by omega,by nlinarith only [hv]⟩

private def Valid (r : Row) : Prop :=
  0<r.q ∧ r.q*r.q < width ∧ width+r.q ≤ r.q*2^r.depth ∧
  ∀ i : Fin r.q, r.mask.testBit i.val = false →
    ∃ a : Fin r.q, 0<a.val ∧ 2*a.val<r.q ∧ (i.val + a.val*a.val)%r.q=0

private instance (r : Row) : Decidable (Valid r) := by unfold Valid; infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
private lemma rowsChecked : rows.all (fun r => decide (Valid r)) = true := by decide +kernel

private lemma tile_true (q m d i : ℕ) (bound : i < q*2^d) (h : m.testBit (i%q) = true) :
    (tile q m d).testBit i = true := by
  induction d generalizing i with
  | zero =>
    simp only [pow_zero,Nat.mul_one] at bound
    simpa [tile,Nat.mod_eq_of_lt bound] using h
  | succ d ih =>
    rw [tile,Nat.testBit_or,Bool.or_eq_true]
    by_cases low : i < q*2^d
    · exact Or.inl (ih _ low h)
    · right
      have ge := Nat.le_of_not_gt low
      rw [Nat.testBit_shiftLeft,decide_eq_true ge,Bool.true_and]
      have large : i < q*2^d + q*2^d := by simpa [pow_succ,Nat.mul_assoc,Nat.mul_two,Nat.mul_add] using bound
      apply ih _ (by omega)
      have e : (i - q*2^d)%q = i%q := by
        calc
          _ = (i - q*2^d + q*2^d)%q := (Nat.add_mul_mod_self_left _ _ _).symm
          _ = _ := by rw [Nat.sub_add_cancel ge]
      rwa [e]

private lemma row_true (r : Row) (vr : Valid r) (b j : ℕ) (small : j < width)
    (no : ¬Rep (b*width+j)) : (rowBits r b).testBit j = true := by
  obtain ⟨qp,qw,deep,mask⟩ := vr
  rw [rowBits,Nat.testBit_or,Bool.or_eq_true]
  by_cases large : r.q*r.q < b*width+j
  · left
    rw [Nat.testBit_shiftRight]
    have rem := Nat.mod_lt (b*width) qp
    apply tile_true _ _ _ _ (by omega)
    have e : ((b*width)%r.q+j)%r.q = (b*width+j)%r.q := Nat.mod_add_mod _ _ _
    rw [e]
    by_contra! bad
    have bit : r.mask.testBit ((b*width+j)%r.q) = false := by cases h : r.mask.testBit ((b*width+j)%r.q) <;> simp_all
    obtain ⟨a,ha,lt,eq⟩ := mask ⟨(b*width+j)%r.q,Nat.mod_lt _ qp⟩ bit
    apply no (factor ha lt ?_ large)
    apply Nat.dvd_of_mod_eq_zero
    exact (Nat.mod_add_mod _ _ _).symm.trans eq
  · right
    have z : b=0 := by
      by_contra! pos
      have := Nat.mul_le_mul_right width (show 1 ≤ b by omega)
      simp only [Nat.one_mul] at this
      omega
    subst b
    simp only [if_true,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    simp only [Nat.zero_mul,Nat.zero_add] at large
    omega

private lemma survive (b j : ℕ) (hj : j<width) (no : ¬Rep (b*width+j)) :
    (survivors b).testBit j = true := by
  have all (r : Row) (hr : r ∈ rows) := row_true r (of_decide_eq_true (List.all_eq_true.mp rowsChecked r hr)) b j hj no
  have fold (rs : List Row) (sub : ∀ r ∈ rs, r ∈ rows) (w : ℕ) (hw : w.testBit j = true) :
      (rs.foldl (fun v r => v &&& rowBits r b) w).testBit j = true := by
    induction rs generalizing w with
    | nil => exact hw
    | cons r rs ih =>
      change (rs.foldl _ (w &&& rowBits r b)).testBit j = true
      apply ih (fun t ht => sub t (List.mem_cons_of_mem _ ht))
      simp [hw,all r (sub r List.mem_cons_self)]
  exact fold rows (fun _ h => h) _ (by simp [hj])
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem positiveCheck : (List.range 1525).all (fun j => survivors (j+1) == 0) = true := by
  decide +kernel

private def known : List ℕ := [1,2,3,4,5,6,7,8,9,10,12,13,15,16,18,21,22,24,25,28,30,33,37,40,42,45,48,57,58,60,70,72,78,85,88,93,102,105,112,120,130,133,165,168,177,190,210,232,240,253,273,280,312,330,345,357,385,408,462,520,760,840,1320,1365,1848]
private def triples : List (ℕ × ℕ × ℕ) := [
  (1,3,4),
  (1,3,6),
  (1,3,10),
  (1,3,15),
  (1,3,16),
  (2,6,11),
  (1,3,33),
  (1,3,36),
  (2,6,17),
  (1,3,40),
  (1,3,61),
  (1,3,66),
  (2,6,32),
  (3,6,35),
  (3,6,56),
  (2,6,80),
  (2,6,87),
  (4,12,55),
  (1,3,366)]
private def value (w : ℕ × ℕ × ℕ) := w.1*w.2.1 + w.2.1*w.2.2 + w.1*w.2.2
private def mark : List ℕ → ℕ
  | [] => 0
  | x::xs => 2^x ||| mark xs

private lemma marked (xs : List ℕ) (n : ℕ) (h : (mark xs).testBit n = true) : n ∈ xs := by
  induction xs with
  | nil => simp [mark] at h
  | cons x xs ih =>
    simp only [mark,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
    exact h.elim (fun e => e ▸ List.mem_cons_self) (fun hx => List.mem_cons_of_mem _ (ih hx))

set_option maxRecDepth 8000 in
private lemma firstCheck : survivors 0 = mark (0 :: known ++ triples.map value) := by decide +kernel

private lemma small_case (n : ℕ) (hn : 0<n) (nk : n ∉ OMA.S_oeis_a000926.knownIdoneal)
    (h : (survivors 0).testBit n = true) : Rep n := by
  have ka : known.all (fun v => decide (v ∈ OMA.S_oeis_a000926.knownIdoneal)) = true := by decide +kernel
  have ta : triples.all (fun w => decide (0<w.1 ∧ w.1<w.2.1 ∧ w.2.1<w.2.2)) = true := by decide +kernel
  rw [firstCheck] at h
  have mem := marked _ _ h
  simp only [List.mem_cons,List.mem_append,List.mem_map] at mem
  rcases mem with (e|hk)|⟨t,ht,eq⟩
  · omega
  · exact (nk (of_decide_eq_true (List.all_eq_true.mp ka _ hk))).elim
  · have ord := of_decide_eq_true (List.all_eq_true.mp ta t ht)
    exact ⟨t.1,t.2.1,t.2.2,ord.1,ord.2.1,ord.2.2,eq.symm⟩

theorem finite_check (n : ℕ) (hn : 0 < n) (bound : n < 10^8) (nk : n ∉ OMA.S_oeis_a000926.knownIdoneal) : Rep n := by
  by_contra no
  let b := n / width
  let j := n % width
  have eq : b*width+j=n := by simpa [b,j,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div n width
  have hj : j < width := Nat.mod_lt _ (by decide)
  have h := survive b j hj (fun rep => no (eq ▸ rep))
  by_cases zero : b=0
  · rw [zero,Nat.zero_mul,Nat.zero_add] at eq
    rw [zero,eq] at h
    exact no (small_case n hn nk h)
  · obtain ⟨i,hi⟩ : ∃ i, b=i+1 := Nat.exists_eq_add_one_of_ne_zero zero
    have lim : b < 1526 := (Nat.div_lt_iff_lt_mul (show 0 < width by decide)).mpr
      (lt_of_lt_of_le bound (by decide))
    have cap : i < 1525 := by omega
    have z := of_decide_eq_true (show decide (survivors (i+1)=0) = true by
      simpa using List.all_eq_true.mp positiveCheck i (List.mem_range.mpr cap))
    rw [hi,z] at h
    simp at h

end OMA.IdonealSieve


-- Prime-square extension proof from the accepted Idoneal R2.H2.
namespace IdonealBound
private def SmallWitness (n : ℕ) : Prop :=
  ∃ d : Fin 64, ∃ a : Fin 32,
    let b := d.val - a.val
    let c := (n - a.val * b) / d.val
    0 < a.val ∧ a.val < b ∧ b < c ∧ n = a.val * b + b * c + a.val * c

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- For the small multiplier primes, search only the sum and the smaller
member of the first pair. The last member is determined by the equation. -/
private theorem verifySmall : ∀ (m : OMA.S_oeis_a000926.knownIdoneal) (p : Fin 44),
    p.val.Prime → p.val ^ 2 * m.val ∉ OMA.S_oeis_a000926.knownIdoneal →
    SmallWitness (p.val ^ 2 * m.val) := by
  unfold SmallWitness
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- A small odd prime at which the negative base is a nonzero square. -/
private theorem verifySeeds : ∀ m : OMA.S_oeis_a000926.knownIdoneal, 0 < m.val ∧
    ∃ q : Fin 44, q.val.Prime ∧ Odd q.val ∧ ∃ s : Fin 44,
      0 < s.val ∧ s.val < q.val ∧ q.val ∣ m.val + s.val ^ 2 := by
  decide +kernel

/-- Use the two complementary representatives of a nonzero square root
as the first pair, and solve for the third member. -/
private theorem extendFromSeed {m p q s : ℕ} (hm : 0 < m)
    (hp : p.Prime) (hq : q.Prime) (hodd : Odd q)
    (hqp : q < p) (hs : 0 < s) (hsq : s < q)
    (hseed : q ∣ m + s ^ 2) :
    ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ p ^ 2 * m = a * b + b * c + a * c := by
  let r := (p * s) % q
  have hrq : r < q := Nat.mod_lt _ hq.pos
  have hr : 0 < r := by
    apply Nat.pos_of_ne_zero
    intro hzero
    have hd : q ∣ p * s := Nat.dvd_iff_mod_eq_zero.mpr hzero
    rcases hq.dvd_mul.mp hd with h | h
    · rcases (Nat.dvd_prime hp).mp h with h | h
      · exact hq.ne_one h
      · omega
    · exact (not_le_of_gt hsq) (Nat.le_of_dvd hs h)
  have hd : q ∣ p ^ 2 * m + r ^ 2 := by
    have hscaled : q ∣ p ^ 2 * m + (p * s) ^ 2 := by
      rw [mul_pow, ← mul_add]
      exact dvd_mul_of_dvd_right hseed (p ^ 2)
    have hsame : r ≡ p * s [MOD q] := Nat.mod_modEq _ _
    exact Nat.modEq_zero_iff_dvd.mp
      (((Nat.ModEq.refl (p ^ 2 * m)).add (hsame.pow 2)).trans
        (Nat.modEq_zero_iff_dvd.mpr hscaled))
  let a := min r (q - r)
  let b := max r (q - r)
  have hpair : a + b = q := by dsimp [a, b]; omega
  have ha : 0 < a := by dsimp [a]; omega
  have hab : a < b := by
    obtain ⟨k, hk⟩ := hodd
    dsimp [a, b]
    omega
  have hprod : a * b = r * (q - r) := by
    rcases le_total r (q - r) with h | h
    · simp only [a, b, min_eq_left h, max_eq_right h]
    · simp only [a, b, min_eq_right h, max_eq_left h, Nat.mul_comm (q - r) r]
  have hsumSquares : a * b + r ^ 2 = q * r := by
    calc
      _ = (q - r + r) * r := by rw [hprod]; ring
      _ = q * r := by rw [Nat.sub_add_cancel hrq.le]
  have hlimit : a * b + q * b ≤ q * q := by
    rw [← hpair]
    nlinarith only [Nat.zero_le (a * a)]
  have hlarge : q * q < p ^ 2 * m := by
    calc
      q * q < p * q := Nat.mul_lt_mul_of_pos_right hqp hq.pos
      _ < p * p := Nat.mul_lt_mul_of_pos_left hqp hp.pos
      _ ≤ p ^ 2 * m := by
        rw [pow_two]
        simpa using Nat.mul_le_mul_left (p * p) hm
  have hrest : q ∣ p ^ 2 * m - a * b := by
    have hsub : (p ^ 2 * m + r ^ 2) - q * r = p ^ 2 * m - a * b := by omega
    rw [← hsub]
    exact Nat.dvd_sub hd (dvd_mul_right q r)
  obtain ⟨c, hc⟩ := hrest
  have hbq : q * b < q * c := by omega
  have hbc : b < c := by
    by_contra! h
    exact (not_le_of_gt hbq) (Nat.mul_le_mul_left q h)
  have hqc : q * c = b * c + a * c := by rw [← hpair]; ring
  exact ⟨a, b, c, ha, hab, hbc, by omega⟩

theorem extensions : ∀ m ∈ OMA.S_oeis_a000926.knownIdoneal, ∀ p : ℕ, p.Prime →
  p^2*m ∉ OMA.S_oeis_a000926.knownIdoneal → OMA.IdonealSieve.Rep (p^2*m) := by
  intro m hm p hp hmiss
  by_cases hpSmall : p < 44
  · obtain ⟨d, a, h⟩ := verifySmall ⟨m, hm⟩ ⟨p, hpSmall⟩ hp hmiss
    exact ⟨a.val, d.val - a.val, (p ^ 2 * m - a.val * (d.val - a.val)) / d.val, h⟩
  · obtain ⟨hm0, q, hq, hqOdd, s, hs, hsq, hseed⟩ := verifySeeds ⟨m, hm⟩
    exact extendFromSeed hm0 hp hq hqOdd (lt_of_lt_of_le q.isLt (le_of_not_gt hpSmall))
      hs hsq hseed

end IdonealBound

namespace IdonealBound

open Finset Real

private def exceptionalPrimes : Finset ℕ := {2, 3, 5, 7, 11, 13}

private def weight (p : ℕ) : ℚ :=
  if p = 2 then 81/2 else if p = 3 then 256/27 else
  if p = 5 then 81/25 else if p = 7 then 16/7 else
  if p = 11 then 16/11 else if p = 13 then 16/13 else 1

private theorem one_le_weight (p : ℕ) : 1 ≤ weight p := by
  unfold weight
  split_ifs <;> norm_num

private theorem fourth_step {k : ℕ} (hk : 5 ≤ k) :
    ((k:ℚ)+2)^4 ≤ 2*((k:ℚ)+1)^4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  push_cast
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem local_fourth (p k : ℕ) (hp : p.Prime) :
    ((k:ℚ)+1)^4 ≤ weight p * (p:ℚ)^k := by
  by_cases small : p ∈ exceptionalPrimes
  · have base (j : ℕ) (hj : j ≤ 5) :
        ((j:ℚ)+1)^4 ≤ weight p * (p:ℚ)^j := by
      simp [exceptionalPrimes] at small
      rcases small with rfl | rfl | rfl | rfl | rfl | rfl <;>
        interval_cases j <;> norm_num [weight]
    rcases le_total k 5 with hk | hk
    · exact base k hk
    · induction k, hk using Nat.le_induction with
      | base => exact base 5 (by decide)
      | succ m hm ih =>
        have htwo : (2:ℚ) ≤ p := by exact_mod_cast hp.two_le
        have hnon : 0 ≤ weight p * (p:ℚ)^m :=
          mul_nonneg ((by norm_num : (0:ℚ) ≤ 1).trans (one_le_weight p)) (by positivity)
        push_cast
        calc
          _ = ((m:ℚ)+2)^4 := by ring
          _ ≤ 2*((m:ℚ)+1)^4 := fourth_step hm
          _ ≤ 2*(weight p*(p:ℚ)^m) := by linarith only [ih]
          _ ≤ (weight p*(p:ℚ)^m)*p := by
            rw [mul_comm (2:ℚ)]
            exact mul_le_mul_of_nonneg_left htwo hnon
          _ = _ := by rw [pow_succ]; ring
  · have h16 : 16 ≤ p := by
      by_contra! h
      interval_cases p <;> norm_num [exceptionalPrimes] at *
    have h2 : (k:ℚ)+1 ≤ (2:ℚ)^k := by
      exact_mod_cast (Nat.lt_two_pow_self : k < 2^k)
    have h16q : (16:ℚ) ≤ p := by exact_mod_cast h16
    calc
      _ ≤ ((2:ℚ)^k)^4 := by gcongr
      _ = 16^k := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
      _ ≤ (p:ℚ)^k := by gcongr
      _ ≤ weight p*(p:ℚ)^k := by
        simpa using mul_le_mul_of_nonneg_right (one_le_weight p) (by positivity : 0 ≤ (p:ℚ)^k)

private theorem prod_weight_bound (s : Finset ℕ) : ∏ p ∈ s, weight p ≤ (5091:ℚ) := by
  let t := exceptionalPrimes
  have hrest : ∏ p ∈ s \ t, weight p = 1 := by
    apply prod_eq_one
    intro p hp
    have h := (mem_sdiff.mp hp).2
    change p ∉ exceptionalPrimes at h
    simp [exceptionalPrimes] at h
    simp_all [weight]
  calc
    _ = ∏ p ∈ s ∩ t, weight p := by
      rw [← prod_inter_mul_prod_sdiff s t weight, hrest, mul_one]
    _ ≤ ∏ p ∈ t, weight p := by
      apply prod_le_prod_of_subset_of_one_le inter_subset_right
      · exact fun p _ => (by norm_num : (0:ℚ) ≤ 1).trans (one_le_weight p)
      · exact fun p _ _ => one_le_weight p
    _ ≤ _ := by norm_num [t, exceptionalPrimes, weight]

/-- This divisor-count estimate allows all multiplicities in the factorization. -/
theorem divisor_card_fourth_5091 {n : ℕ} (hn : 0 < n) :
    n.divisors.card^4 ≤ 5091*n := by
  have bound : (n.divisors.card:ℚ)^4 ≤ 5091*(n:ℚ) := by
    rw [Nat.card_divisors hn.ne']
    push_cast
    rw [← Finset.prod_pow]
    calc
      _ ≤ ∏ p ∈ n.primeFactors, (weight p * (p:ℚ)^n.factorization p) := by
        apply Finset.prod_le_prod
        · intro i _
          positivity
        · exact fun p hp => local_fourth p _ (Nat.prime_of_mem_primeFactors hp)
      _ = (∏ p ∈ n.primeFactors, weight p)*(n:ℚ) := by
        rw [Finset.prod_mul_distrib]
        have prod := Nat.prod_primeFactors_pow_factorization hn.ne'
        exact congrArg (fun a : ℚ => (∏ p ∈ n.primeFactors, weight p)*a) (by exact_mod_cast prod.symm)
      _ ≤ _ := mul_le_mul_of_nonneg_right (prod_weight_bound _) (by positivity)
  exact_mod_cast bound

theorem divisor_card_fourth_all {n : ℕ} (hn : 0 < n) :
    n.divisors.card^4 ≤ 9^4*n :=
  (divisor_card_fourth_5091 hn).trans (Nat.mul_le_mul_right n (by decide))

theorem divisor_log_estimate_all {n : ℕ} (hn : 2^64 ≤ n) :
    30 * n.divisors.card * (5 * log (n : ℝ) + 1) ≤ sqrt n := by
  let u := sqrt (sqrt (n : ℝ))
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hu : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hnR)
  have hu2 : u^2 = sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u^4 = n := by rw [show (4:ℕ)=2*2 by decide, pow_mul, hu2, Real.sq_sqrt hnR.le]
  have hcu : (n.divisors.card : ℝ) ≤ 9*u := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
    rw [mul_pow, hu4]
    exact_mod_cast (divisor_card_fourth_all hn0)
  have hu0 : (65536:ℝ) ≤ u := by
    apply (pow_le_pow_iff_left₀ (by norm_num) hu.le (by decide : (4:ℕ) ≠ 0)).mp
    rw [hu4]
    exact_mod_cast hn
  have hratio : log (u / 65536) ≤ u / 65536 - 1 := log_le_sub_one_of_pos (by positivity)
  have hlog2 : log u ≤ 16*log 2 + u/65536-1 := by
    rw [Real.log_div hu.ne' (by norm_num : (65536:ℝ)≠0),
      show (65536:ℝ)=2^16 by norm_num, Real.log_pow] at hratio
    norm_num at hratio
    linarith
  have hlogn : log (n:ℝ)=4*log u := by rw [←hu4, Real.log_pow]; norm_num
  have hscale : 270*(5*log (n:ℝ)+1) ≤ u := by
    rw [hlogn]
    linarith [Real.log_two_lt_d9]
  have hpos : 0 ≤ 5*log (n:ℝ)+1 := by linarith [Real.log_natCast_nonneg n]
  calc
    _ ≤ 30*(9*u)*(5*log (n:ℝ)+1) := by gcongr
    _ = u*(270*(5*log (n:ℝ)+1)) := by ring
    _ ≤ u*u := mul_le_mul_of_nonneg_left hscale hu.le
    _ = _ := by rwa [←sq]

end IdonealBound


namespace IdonealBound
open Real SemiprimeIdoneal

private def Obstruction : Prop := ∀ {n : ℕ}, 10^8 ≤ n →
  EulerCriterion.IsIdoneal n → Real.sqrt n < 30*n.divisors.card*(5*Real.log (n:ℝ)+1)

theorem from_original {n : ℕ} (hi : OMA.S_oeis_a000926.IsIdoneal n) :
    EulerCriterion.IsIdoneal n := by
  refine ⟨hi.1, ?_⟩
  rintro ⟨a,b,c,ha,hab,hbc,he⟩
  exact hi.2 ⟨a,b,c,ha,hab,hbc,by simpa only [Nat.mul_comm c a] using he⟩

/-- Trial splitting is needed only for primes up to the square root.
This follows from the two positive coordinates of the reduced diagonal form. -/
theorem no_small_split {n : ℕ} (hi : EulerCriterion.IsIdoneal n)
    {p : ℕ} (hp : p.Prime) (hp2 : 2<p) (hpn : ¬p∣n) (hs : p^2<n) :
    ¬∃ t : ZMod p, t^2= -(n:ZMod p) := by
  intro root
  obtain ⟨d,k,l,x,y,hd,hk,hkl,he,hx,hy,hv⟩ := diagonal_of_root hi hp hp2 hpn root
  have h1 : k ≤ k*x^2 := by simpa using Nat.mul_le_mul_left k (pow_pos hx 2)
  have h2 : l ≤ l*y^2 := by simpa using Nat.mul_le_mul_left l (pow_pos hy 2)
  have hh : k+l ≤ 2*p := by rcases hd with rfl|rfl <;> omega
  have h3 : (k:ℝ)+l ≤ 2*p := by exact_mod_cast hh
  have h4 := mul_self_le_mul_self (by positivity : 0 ≤ (k:ℝ)+l) h3
  have h5 : (p:ℝ)^2 < (k:ℝ)*l := by
    exact_mod_cast (show p^2 < k*l from he.symm ▸ hs)
  nlinarith [sq_nonneg ((k:ℝ)-l)]

/-- An entirely integer test on the finite survivors. -/
theorem divisor_square_test (obstruction : Obstruction) {n : ℕ} (hn : 10^8 ≤ n) (hu : n < 2^64)
    (hi : EulerCriterion.IsIdoneal n) : n < (6780*n.divisors.card)^2 := by
  have h := obstruction hn hi
  have hg := Real.log_le_log (by exact_mod_cast hi.1 : (0:ℝ)<n)
    (by exact_mod_cast hu.le : (n:ℝ) ≤ (2:ℝ)^64)
  rw [Real.log_pow] at hg
  have h45 : log (n:ℝ) ≤ 45 := by norm_num at hg; linarith [Real.log_two_lt_d9]
  have hm := mul_le_mul_of_nonneg_left h45 (show 0 ≤ 150*(n.divisors.card:ℝ) by positivity)
  have hlt : sqrt n < 6780*(n.divisors.card:ℝ) := by linarith
  have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg _) hlt
  rw [Real.mul_self_sqrt (Nat.cast_nonneg n),←sq] at hsq
  exact_mod_cast hsq

end IdonealBound

namespace IdonealBound
open OMA.S_oeis_a000926

theorem all_idoneal_lt (obstruction : Obstruction) {n : ℕ} (hi : IsIdoneal n) : n < 2^64 := by
  by_contra! hn
  exact (not_lt_of_ge (divisor_log_estimate_all hn))
    (obstruction (by omega) (from_original hi))

/-- All tests defining the remaining inputs have finite integer implementations. -/
private def Remaining : Prop := ∀ n : ℕ, 10^8 ≤ n → n < 2^64 → Squarefree n →
    n < (6780*n.divisors.card)^2 →
    (∀ p : ℕ, p.Prime → 2<p → ¬ p∣n → p^2<n → ¬∃ t : ZMod p, t^2 = -(n:ZMod p)) →
    OMA.IdonealSieve.Rep n

private theorem square_predecessor {m p : ℕ} (hp : p.Prime) (h : IsIdoneal (p^2*m)) :
    IsIdoneal m := by
  refine ⟨Nat.pos_of_mul_pos_left h.1, ?_⟩
  rintro ⟨a,b,c,ha,hab,hbc,he⟩
  apply h.2
  refine ⟨p*a,p*b,p*c,Nat.mul_pos hp.pos ha,Nat.mul_lt_mul_of_pos_left hab hp.pos,
    Nat.mul_lt_mul_of_pos_left hbc hp.pos, ?_⟩
  rw [he]
  ring

theorem list_of_remaining (obstruction : Obstruction) (rem : Remaining) (n : ℕ) : IsIdoneal n → n ∈ knownIdoneal := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hi
    by_contra outside
    have noRep : ¬ OMA.IdonealSieve.Rep n := by
      rintro ⟨a,b,c,ha,hab,hbc,he⟩
      exact hi.2 ⟨a,b,c,ha,hab,hbc,by simpa only [Nat.mul_comm c a] using he⟩
    by_cases small : n<10^8
    · exact noRep (OMA.IdonealSieve.finite_check n hi.1 small outside)
    by_cases hsf : Squarefree n
    · have hu := all_idoneal_lt obstruction hi
      have hi' := from_original hi
      exact noRep (rem _ (by omega) hu hsf (divisor_square_test obstruction (by omega) hu hi')
        (fun _ hp h2 hnd hs => no_small_split hi' hp h2 hnd hs))
    · rw [Nat.squarefree_iff_prime_squarefree] at hsf
      push Not at hsf
      obtain ⟨p,hp,hd⟩ := hsf
      obtain ⟨m,rfl⟩ := (show p^2 ∣ n by simpa only [pow_two] using hd)
      have hm := square_predecessor hp hi
      have hp2 : 1<p^2 := by nlinarith only [hp.two_le]
      have hlt : m<p^2*m := by simpa using Nat.mul_lt_mul_of_pos_right hp2 hm.1
      exact noRep (extensions m (ih m hlt hm) p hp outside)

end IdonealBound

namespace OMA.R_oeis_a000926_R1_H2_R1
open OMA.S_oeis_a000926

/-- Give a ternary witness for each squarefree survivor of the bounded divisibility and splitting tests. -/
def H1 : Prop := ∀ n : ℕ, 10^8 ≤ n → n < 2^64 → Squarefree n →
    n < (6780*n.divisors.card)^2 →
    (∀ p : ℕ, p.Prime → 2<p → ¬p∣n → p^2<n → ¬∃ t : ZMod p, t^2 = -(n:ZMod p)) →
    ∃ a b c : ℕ, 0<a ∧ a<b ∧ b<c ∧ n=a*b+b*c+a*c

/-- The derivative determinant forces many divisors of every large idoneal number. -/
def H2 : Prop := ∀ n : ℕ, 10^8 ≤ n → IsIdoneal n →
    Real.sqrt n < 30*n.divisors.card*(5*Real.log (n:ℝ)+1)

theorem main : H1 → H2 → OMA.R_oeis_a000926_R1.H2 := by
  intro h1 h2 n _ outside _ _ _ _ hi
  apply outside
  apply IdonealBound.list_of_remaining (rem := h1) (n := n) ?_ hi
  intro k hk h
  apply h2 k hk
  refine ⟨h.1, ?_⟩
  rintro ⟨a,b,c,ha,hab,hbc,he⟩
  exact h.2 ⟨a,b,c,ha,hab,hbc,by simpa only [Nat.mul_comm c a] using he⟩

end OMA.R_oeis_a000926_R1_H2_R1
