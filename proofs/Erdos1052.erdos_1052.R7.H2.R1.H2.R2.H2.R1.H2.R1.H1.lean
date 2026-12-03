import OMAReductions.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2_H2_R1_H2_R1

/-! Exclude the terminal prime set 2, 5, 17 directly from unitary perfection.
The Euler identity and the original unitary-divisor correspondence come from
TheBarLab's R7.H2.R1. The small binary exponents are excluded arithmetically.
At larger exponents, bound the power of five, force its entire path, and
certify the possible Euler products for the two increasing paths left over. -/

/- A uniform next-denominator bound for an Euler path with one possible omission. -/

namespace ChainCover

def factor (n : ℕ) : ℚ := ((n:ℚ)+1)/n
def mass (xs : List ℕ) : ℚ := (xs.map factor).prod
abbrev Edge (a b : ℕ) : Prop := a ∣ b+1

inductive Fits : ℕ → Bool → List ℕ → Prop
  | nil (p : ℕ) (free : Bool) : Fits p free []
  | keep {p x free xs} : (p=0 ∨ Edge p x) → Fits x free xs → Fits p free (x::xs)
  | skip {p x xs} : Fits p false xs → Fits p true (x::xs)

theorem chain_of_fits {p : ℕ} {xs : List ℕ} (h : Fits p false xs) :
    (p::xs).IsChain (fun a b => a=0 ∨ Edge a b) := by
  generalize e : false = f at h
  induction h with
  | nil => simp
  | keep edge _ ih => exact List.isChain_cons_cons.mpr ⟨edge,ih e⟩
  | skip => contradiction

private theorem chain_bound {p : ℕ} (zs : List ℕ) (p2 : 2≤p)
    (ord : (p::zs).Pairwise (· < ·))
    (path : (p::zs).IsChain (fun a b => a=0 ∨ Edge a b)) :
    mass (p::zs) ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
  induction zs generalizing p with
  | nil =>
    have pp : (1:ℚ)<p := by exact_mod_cast (by omega : 1<p)
    simp only [mass,factor,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    apply div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr pp) (by linarith)
  | cons y ys ih =>
    obtain ⟨hy,ho⟩ := List.pairwise_cons.mp ord
    have py := hy y (by simp)
    obtain ⟨rel,ht⟩ := List.isChain_cons_cons.mp path
    have dv := rel.resolve_left (by omega)
    obtain ⟨k,hk⟩ := dv
    have k2 : 2≤k := by
      by_contra! bad
      interval_cases k
      · simp_all
      · simp only [Nat.mul_one] at hk
        omega
    have size : 2*p ≤ y+1 := by nlinarith only [hk,Nat.mul_le_mul_left p k2]
    have smaller := ih (by omega : 2≤y) ho ht
    have ppos : (0:ℚ)<p := by exact_mod_cast (by omega : 0<p)
    have y1 : (1:ℚ)<y := by exact_mod_cast (by omega : 1<y)
    have p1 : (1:ℚ)<p := by exact_mod_cast (by omega : 1<p)
    have scaled : 2*(p:ℚ)≤y+1 := by exact_mod_cast size
    change factor p * mass (y::ys) ≤ _
    apply (mul_le_mul_of_nonneg_left smaller (by dsimp [factor]; positivity)).trans
    have t : ((y:ℚ)+1)/(y-1)≤p/((p:ℚ)-1) :=
      (div_le_div_iff₀ (sub_pos.mpr y1) (sub_pos.mpr p1)).mpr (by nlinarith only [scaled])
    apply (mul_le_mul_of_nonneg_left t (by dsimp [factor]; positivity : 0≤factor p)).trans
    dsimp [factor]
    exact le_of_eq (by field_simp)

private theorem common_bound (y : ℕ) (ys : List ℕ) (low : 2≤y)
    (ge : ∀ v∈ys, y≤v) (ord : ys.Pairwise (· < ·))
    (path : ys.IsChain (fun a b => a=0 ∨ Edge a b)) :
    mass ys ≤ 1+2/((y:ℚ)-1) := by
  have y1 : (1:ℚ)<y := by exact_mod_cast (by omega : 1<y)
  cases ys with
  | nil => simp [mass]; positivity
  | cons x xs =>
    have yx := ge x (by simp)
    apply (chain_bound xs (by omega) ord path).trans
    have xx : (1:ℚ)<x := by exact_mod_cast (by omega : 1<x)
    have yy : (y:ℚ)≤x := by exact_mod_cast yx
    rw [show ((x:ℚ)+1)/(x-1)=1+2/(x-1) by
      field_simp [ne_of_gt (sub_pos.mpr xx)]
      ring]
    exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr y1)
      (sub_le_sub_right yy 1)) 1

/-- Extract the omitted element while preserving the order of the other
denominators. All keep edges still meet the previously visited chain vertex. -/
private theorem remove_one {p : ℕ} {f : Bool} {xs : List ℕ} (h : Fits p f xs) :
    Fits p false xs ∨ ∃ z ys, ys.Sublist xs ∧ z∈xs ∧ xs.Perm (z::ys) ∧ Fits p false ys := by
  induction h with
  | nil => exact Or.inl (.nil _ _)
  | @keep p x f xs e _ ih =>
    rcases ih with all|⟨z,ys,sub,mem,perm,fit⟩
    · exact Or.inl (.keep e all)
    · exact Or.inr ⟨z,x::ys,sub.cons_cons _,by simp [mem],
        (perm.cons x).trans (List.Perm.swap _ _ _),.keep e fit⟩
  | @skip p x xs h _ =>
    exact Or.inr ⟨x,xs,List.sublist_cons_self _ _,by simp,List.Perm.refl _,h⟩

theorem tail_bound {p y : ℕ} {f : Bool} {zs : List ℕ} (fit : Fits p f (y::zs))
    (ord : (y::zs).Pairwise (· < ·)) (low : 2≤y) :
    mass (y::zs) ≤ 1+(if f then 5 else 2)/((y:ℚ)-1) := by
  have ge (v : ℕ) (vm : v∈y::zs) : y≤v := by
    rcases List.mem_cons.mp vm with rfl|t
    · rfl
    · exact ((List.pairwise_cons.mp ord).1 v t).le
  have y1 : (1:ℚ)<y := by exact_mod_cast (by omega : 1<y)
  cases f with
  | false =>
    exact common_bound y _ low ge ord (chain_of_fits fit).tail
  | true =>
    rcases remove_one fit with all|⟨z,ys,sub,mem,perm,ok⟩
    · have l := common_bound y _ low ge ord (chain_of_fits all).tail
      change _ ≤ 1+(5:ℚ)/_
      exact l.trans (by gcongr; norm_num)
    · have l := common_bound y ys low (fun v vm => ge v (sub.subset vm)) (ord.sublist sub)
        (chain_of_fits ok).tail
      have zy : y≤z := ge z mem
      have zpos : (0:ℚ)<z := by exact_mod_cast (by omega : 0<z)
      have zyQ : (y:ℚ)≤z := by exact_mod_cast zy
      have fpos : 0≤factor z := by unfold factor; positivity
      have fcap : factor z≤1+1/((y:ℚ)-1) := by
        dsimp [factor]
        rw [show ((z:ℚ)+1)/z=1+1/z by field_simp]
        exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr y1)
          (by linarith : (y:ℚ)-1≤z)) 1
      have eq : mass (y::zs)=factor z*mass ys := (perm.map factor).prod_eq
      rw [eq]
      refine (mul_le_mul_of_nonneg_left l fpos).trans ?_
      apply (mul_le_mul_of_nonneg_right fcap (by positivity : 0≤1+2/((y:ℚ)-1))).trans
      change _ ≤ 1+(5:ℚ)/_
      have y2 : (2:ℚ)≤y := by exact_mod_cast low
      have posD : (0:ℚ)<y-1 := sub_pos.mpr y1
      have oneD : (1:ℚ)/(y-1)≤1 := (div_le_iff₀ posD).mpr (by linarith)
      have non : (0:ℚ)≤1/(y-1) := by positivity
      simp only [div_eq_mul_inv,one_mul] at oneD non ⊢
      nlinarith only [non, mul_nonneg non (sub_nonneg.mpr oneD)]

end ChainCover

/- Finite certificate for the sorted Euler path search. -/

namespace ChainCover

def answers (n : ℕ) : Bool := n=6 || n=60 || n=90

def validNext (lo den y : ℕ) : Bool :=
  lo<y && Nat.gcd den y=1 && y.minFac^(Nat.log y.minFac y)=y

def choices (p hi : ℕ) : List ℕ :=
  if p=0 then List.range (hi+1)
  else (List.range ((hi+1)/p+1)).map fun k => k*p-1

def ceiling (free : Bool) (A B : ℕ) : ℕ :=
  1+(if free then 5 else 2)*A/(2*B-A)

def check : ℕ → ℕ → ℕ → Bool → ℕ → ℕ → Bool
  | 0,_,_,_,A,B => 2*B<A || (A=2*B && answers B)
  | fuel+1,p,lo,free,A,B =>
    if A≥2*B then A>2*B || answers B else
      let hi := ceiling free A B
      (choices p hi).all (fun y => !(validNext lo B y) ||
        check fuel y y free (A*(y+1)) (B*y)) &&
      (!free || (choices 0 hi).all (fun y => !(validNext lo B y) ||
        check fuel p y false (A*(y+1)) (B*y)))

theorem in_choices {p y hi : ℕ} (low : 1≤y) (bound : y≤hi)
    (edge : p=0 ∨ p∣y+1) : y∈choices p hi := by
  by_cases zero : p=0
  · simp [choices,zero,bound]
  · simp only [choices,if_neg zero,List.mem_map,List.mem_range]
    rcases edge.resolve_left zero with ⟨k,eq⟩
    refine ⟨k,?_,?_⟩
    · have le : k≤(hi+1)/p := (Nat.le_div_iff_mul_le (by omega)).mpr
        (by rw [Nat.mul_comm,←eq]; omega)
      omega
    · rw [Nat.mul_comm, ←eq]; omega

theorem valid_next {lo B y : ℕ} (low : lo<y) (cop : B.Coprime y) (pp : IsPrimePow y) :
    validNext lo B y=true := by
  obtain ⟨p,e,hp,ep,rfl⟩ := pp
  have pr := Nat.prime_iff.mpr hp
  simp [validNext,low,cop.gcd_eq_one,pr.pow_minFac ep.ne',Nat.log_pow pr.one_lt]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked : check 11 0 1 true 1 1=true := by decide +kernel

end ChainCover

/- Classification with one omitted denominator and otherwise one supplier path. -/

namespace ChainCover

private theorem branch_bound {A B p y : ℕ} {free : Bool} {ys : List ℕ}
    (fit : Fits p free (y::ys)) (ord : (y::ys).Pairwise (·<·)) (low : 2≤y)
    (good : A<2*B) (balance : (A:ℚ)*mass (y::ys)=2*B) : y≤ceiling free A B := by
  let c : ℕ := if free then 5 else 2
  have cQ : (c:ℚ)=(if free then 5 else 2) := by cases free <;> norm_num [c]
  have y1 : (1:ℚ)<y := by exact_mod_cast (by omega : 1<y)
  have cap : (2*(B:ℚ))≤A*(1+(c:ℚ)/(y-1)) := by
    rw [←balance,cQ]
    apply mul_le_mul_of_nonneg_left (tail_bound fit ord low) (by positivity)
  have h : (2*(B:ℚ)-A)*(y-1)≤c*A := by
    have t : (2*(B:ℚ))*(y-1) ≤ (A*(1+(c:ℚ)/(y-1)))*(y-1) :=
      mul_le_mul_of_nonneg_right cap (sub_pos.mpr y1).le
    have eq : (A*(1+(c:ℚ)/(y-1)))*(y-1)=(A:ℚ)*(y-1+c) := by
      field_simp [ne_of_gt (sub_pos.mpr y1)]
    rw [eq] at t
    linarith
  have hn : (2*B-A)*(y-1)≤c*A := by
    exact_mod_cast (show (((2*B-A:ℕ):ℚ))*((y-1:ℕ):ℚ)≤c*A by
      rw [Nat.cast_sub good.le,Nat.cast_sub (by omega : 1≤y)]
      exact_mod_cast h)
  have div := (Nat.le_div_iff_mul_le (by omega : 0<2*B-A)).mpr
    (by simpa [Nat.mul_comm] using hn : (y-1)*(2*B-A)≤c*A)
  change y≤1+c*A/(2*B-A)
  omega

private theorem mass_one (xs : List ℕ) (big : ∀ y∈xs, 2≤y) : 1 ≤ mass xs := by
  induction xs with
  | nil => simp [mass]
  | cons y ys ih =>
    have y2 := big y (by simp)
    have fy : 1≤factor y := (le_div_iff₀ (by exact_mod_cast (by omega : 0<y))).mpr (by linarith)
    have hy := ih (fun z hz => big z (by simp [hz]))
    change 1≤factor y*mass ys
    simpa using mul_le_mul fy hy (by norm_num) (by linarith : 0≤factor y)

private theorem mass_strict {y : ℕ} {ys : List ℕ} (big : ∀ v∈y::ys, 2≤v) : 1 < mass (y::ys) := by
  have y2 := big y (by simp)
  have fy : 1<factor y := (lt_div_iff₀ (by exact_mod_cast (by omega : 0<y))).mpr (by linarith)
  have hy := mass_one ys (fun z hz => big z (by simp [hz]))
  change 1<factor y*mass ys
  exact fy.trans_le (by simpa using mul_le_mul_of_nonneg_left hy (by linarith : 0≤factor y))

private theorem sound (fuel p lo A B : ℕ) (free : Bool) (xs : List ℕ)
    (ok : check fuel p lo free A B=true) (positive : 0<A)
    (balance : (A:ℚ)*mass xs = 2*B) (fit : Fits p free xs)
    (ord : xs.Pairwise (·<·)) (large : ∀y∈xs, 2≤y) (lower : ∀y∈xs, lo<y)
    (pps : ∀y∈xs, IsPrimePow y) (pair : xs.Pairwise Nat.Coprime)
    (cop : ∀y∈xs, B.Coprime y) : answers (B*xs.prod)=true := by
  induction fuel generalizing p lo free A B xs with
  | zero =>
    cases xs with
    | nil =>
      have eq : A=2*B := by
        have h : (A:ℚ)=2*B := by simpa [mass] using balance
        exact_mod_cast h
      simpa [check,eq] using ok
    | cons y ys =>
      have h := mass_strict large
      have l : (A:ℚ)<2*B := by
        rw [←balance]
        simpa using mul_lt_mul_of_pos_left h (show 0<(A:ℚ) by exact_mod_cast positive)
      have lt : A<2*B := by exact_mod_cast l
      simp [check,lt.ne,lt.not_gt] at ok
  | succ fuel ih =>
    cases xs with
    | nil =>
      have eq : A=2*B := by
        have h : (A:ℚ)=2*B := by simpa [mass] using balance
        exact_mod_cast h
      simpa [check,eq] using ok
    | cons y ys =>
      have h := mass_strict large
      have l : (A:ℚ)<2*B := by
        rw [←balance]
        simpa using mul_lt_mul_of_pos_left h (show 0<(A:ℚ) by exact_mod_cast positive)
      have lt : A<2*B := by exact_mod_cast l
      simp only [check, if_neg lt.not_ge] at ok
      have good := Bool.and_eq_true_iff.mp ok
      have y2 := large y (by simp)
      have cap := branch_bound fit ord y2 lt balance
      have valid := valid_next (lower y (by simp)) (cop y (by simp)) (pps y (by simp))
      have proceed (p' : ℕ) (f : Bool) (fits : Fits p' f ys)
          (next : check fuel p' y f (A*(y+1)) (B*y)=true) :
          answers (B*(y::ys).prod)=true := by
        have bp : 0<(y:ℚ) := by exact_mod_cast (by omega : 0<y)
        have updated : ((A*(y+1):ℕ):ℚ)*mass ys=2*((B*y:ℕ):ℚ) := by
          change (A:ℚ)*(factor y*mass ys)=2*B at balance
          dsimp [factor] at balance
          push_cast
          field_simp at balance
          linarith
        have r := ih p' y (A*(y+1)) (B*y) f ys next (by positivity) updated fits
          (List.pairwise_cons.mp ord).2 (fun z hz => large z (by simp [hz]))
          (List.pairwise_cons.mp ord).1 (fun z hz => pps z (by simp [hz]))
          (List.pairwise_cons.mp pair).2
          (fun z hz => (cop z (by simp [hz])).mul_left ((List.pairwise_cons.mp pair).1 z hz))
        simpa [Nat.mul_assoc] using r
      cases fit with
      | keep edge fitted =>
        apply proceed _ _ fitted
        have v := List.all_eq_true.mp good.1 y (in_choices (by omega) cap edge)
        simpa [valid] using v
      | skip fitted =>
        apply proceed _ _ fitted
        have opts : (choices 0 (ceiling true A B)).all (fun z =>
            !(validNext lo B z) || check fuel p z false (A*(z+1)) (B*z))=true :=
          by simpa only [Bool.not_true,Bool.false_or] using good.2
        have leaf := List.all_eq_true.mp opts y (in_choices (p:=0) (by omega) cap (Or.inl rfl))
        simpa [valid] using leaf

private theorem fits_path {p : ℕ} {xs : List ℕ}
    (path : (p::xs).IsChain (fun a b => a=0 ∨ Edge a b)) (f : Bool) : Fits p f xs := by
  induction xs generalizing p with
  | nil => exact .nil _ _
  | cons x xs ih =>
    obtain ⟨edge,h⟩ := List.isChain_cons_cons.mp path
    exact .keep edge (ih h)

private theorem fits_start {xs : List ℕ} (path : xs.IsChain Edge) (f : Bool) : Fits 0 f xs := by
  apply fits_path
  cases xs with
  | nil => simp
  | cons x xs =>
    exact List.isChain_cons_cons.mpr ⟨Or.inl rfl,path.imp (fun _ _ h => Or.inr h)⟩

private theorem add_omission {p z : ℕ} {xs : List ℕ} (mem : z∈xs)
    (fit : Fits p false (xs.erase z)) : Fits p true xs := by
  induction xs generalizing p with
  | nil => simp at mem
  | cons y ys ih =>
    by_cases eq : y=z
    · subst y; exact .skip (by simpa using fit)
    · rw [List.erase_cons_tail (not_beq_of_ne eq)] at fit
      cases fit with
      | keep edge ok => exact .keep edge (ih ((List.mem_cons.mp mem).resolve_left (Ne.symm eq)) ok)

private theorem mass_scaled (xs : List ℕ) (big : ∀ x∈xs, 2≤x) :
    mass xs*(xs.prod:ℚ)=(((xs.map (·+1)).prod:ℕ):ℚ) := by
  induction xs with
  | nil => simp [mass]
  | cons y ys ih =>
    have y2 := big y (by simp)
    have y0 : (y:ℚ)≠0 := by exact_mod_cast (by omega : y≠0)
    have tail := ih (fun z hz => big z (by simp [hz]))
    change factor y*mass ys*((y*ys.prod:ℕ):ℚ)=(((y+1)*(ys.map (·+1)).prod:ℕ):ℚ)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    dsimp [factor]
    rw [←tail]
    field_simp

theorem ordinary_one_outside (xs : List ℕ) (ord : xs.Pairwise (·<·))
    (primepow : ∀x∈xs, IsPrimePow x) (large : ∀x∈xs, 2≤x) (cop : xs.Pairwise Nat.Coprime)
    (perfect : (xs.map (·+1)).prod=2*xs.prod)
    (path : ∃ tail, (tail=xs ∨ ∃z, z∈xs ∧ tail=xs.erase z) ∧ tail.IsChain Edge) :
    xs.prod=6 ∨ xs.prod=60 ∨ xs.prod=90 := by
  have fits : Fits 0 true xs := by
    obtain ⟨tail,eq,form⟩ := path
    rcases eq with rfl|⟨z,mem,rfl⟩
    · exact fits_start form true
    · exact add_omission mem (fits_start form false)
  have nz : xs.prod≠0 := List.prod_ne_zero (by
    intro h
    have := large 0 h
    omega)
  have bal : mass xs=2 := by
    have c := mass_scaled xs large
    rw [perfect] at c
    simp only [Nat.cast_mul,Nat.cast_ofNat] at c
    exact mul_right_cancel₀ (by exact_mod_cast nz : (xs.prod:ℚ)≠0) c
  have r := sound 11 0 1 1 1 true xs checked (by decide) (by simpa using bal) fits ord large
    (fun z hz => by have := large z hz; omega) primepow cop (by simp)
  simpa [answers,or_assoc] using r

end ChainCover

/- Exact Euler tuples and the small cases used by unordered path descent. -/

namespace UnorderedChain
open ChainCover

abbrev Known (n : ℕ) := n=6 ∨ n=60 ∨ n=90

structure Data (xs : List ℕ) : Prop where
  power : ∀ x∈xs, IsPrimePow x
  large : ∀ x∈xs, 2≤x
  cop : xs.Pairwise Nat.Coprime
  perfect : (xs.map (·+1)).prod=2*xs.prod

theorem Data.perm {xs ys : List ℕ} (h : Data xs) (p : xs.Perm ys) : Data ys where
  power x m := h.power x (p.mem_iff.mpr m)
  large x m := h.large x (p.mem_iff.mpr m)
  cop := (p.pairwise_iff (fun h => Nat.Coprime.symm h)).mp h.cop
  perfect := (p.map (·+1)).prod_eq.symm.trans (h.perfect.trans (congrArg (2*·) p.prod_eq))

theorem Data.nodup {xs : List ℕ} (h : Data xs) : xs.Nodup :=
  h.cop.imp_of_mem (fun {a b} ha _ cp eq => by
    subst b
    rw [Nat.coprime_self] at cp
    have := h.large a ha
    omega)

def sorting (xs : List ℕ) : List ℕ := xs.mergeSort (·≤·)

theorem sorted_perm (xs : List ℕ) : (sorting xs).Perm xs := List.mergeSort_perm _ _

theorem sorted_inc {xs : List ℕ} (h : Data xs) : (sorting xs).Pairwise (·<·) := by
  have le : (sorting xs).Pairwise (·≤·) := List.pairwise_mergeSort' _ _
  have nd := (h.perm (sorted_perm xs).symm).nodup
  exact (le.and nd).imp (fun ⟨v,n⟩ => lt_of_le_of_ne v n)

private theorem triple_table : ∀ x : Fin 4, ∀ y : Fin 7, ∀ z : Fin 31,
    2≤x.val → x.val<y.val → y.val<z.val → x.val.Coprime y.val →
    x.val.Coprime z.val → y.val.Coprime z.val →
    (x.val+1)*(y.val+1)*(z.val+1)=2*(x.val*y.val*z.val) →
    Known (x.val*y.val*z.val) := by decide +kernel

private theorem triple (x y z : ℕ) (x2 : 2≤x) (xy : x<y) (yz : y<z)
    (c1 : x.Coprime y) (c2 : x.Coprime z) (c3 : y.Coprime z)
    (eq : (x+1)*(y+1)*(z+1)=2*(x*y*z)) : Known (x*y*z) := by
  have pos : 0<x*y*z := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hx : x<4 := by
    by_contra! high
    have a : 4*(x+1)≤5*x := by omega
    have b : 4*(y+1)≤5*y := by omega
    have c : 4*(z+1)≤5*z := by omega
    nlinarith only [Nat.mul_le_mul (Nat.mul_le_mul a b) c,eq,pos]
  have hy : y<7 := by
    by_contra! high
    have a : 2*(x+1)≤3*x := by omega
    have b : 7*(y+1)≤8*y := by omega
    have c : 7*(z+1)≤8*z := by omega
    nlinarith only [Nat.mul_le_mul (Nat.mul_le_mul a b) c,eq,pos]
  have hxy : (x+1)*(y+1)<2*x*y := by
    by_contra! le
    nlinarith only [Nat.mul_le_mul_right z le,eq,show 0<(x+1)*(y+1) by positivity]
  have bnd := Nat.mul_le_mul_right z (show (x+1)*(y+1)+1≤2*x*y by omega)
  have hz : z<31 := by
    have product := Nat.mul_le_mul (show x+1≤4 by omega) (show y+1≤7 by omega)
    nlinarith only [eq,bnd,product]
  exact triple_table ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ x2 xy yz c1 c2 c3 eq

theorem tiny {xs : List ℕ} (h : Data xs) (size : xs.length≤3) : Known xs.prod := by
  let ys := sorting xs
  have p : ys.Perm xs := sorted_perm _
  have o : ys.Pairwise (·<·) := sorted_inc h
  have d := h.perm p.symm
  have b : ys.length≤3 := p.length_eq.trans_le size
  rw [←p.prod_eq]
  obtain _|⟨x,ys⟩ := ys
  · have := d.perfect; simp at this
  have x2 := d.large x (by simp)
  obtain _|⟨y,ys⟩ := ys
  · have := d.perfect; simp at this; omega
  have xy := (List.pairwise_cons.mp o).1 y (by simp)
  obtain _|⟨z,ys⟩ := ys
  · have eq := d.perfect
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Nat.mul_one] at eq ⊢
    have hx : x≤2 := by
      by_contra! hi
      have a : 3*(x+1)≤4*x := by omega
      have b' : 3*(y+1)≤4*y := by omega
      nlinarith [Nat.mul_le_mul a b',eq,show 0<x*y by exact Nat.mul_pos (by omega) (by omega)]
    have xv : x=2 := by omega
    subst x
    have yv : y=3 := by nlinarith [eq]
    subst y
    decide
  have nil : ys=[] := by apply List.length_eq_zero_iff.mp; simp at b; omega
  subst ys
  have yz := (List.pairwise_cons.mp (List.pairwise_cons.mp o).2).1 z (by simp)
  have c := d.cop
  have eq := d.perfect
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Nat.mul_one] at eq ⊢
  obtain ⟨cx,cy⟩ := List.pairwise_cons.mp c
  simpa [Nat.mul_assoc] using triple x y z x2 xy yz (cx y (by simp)) (cx z (by simp))
    ((List.pairwise_cons.mp cy).1 z (by simp)) (by simpa [Nat.mul_assoc] using eq)

end UnorderedChain

/- Dyadic expenditure, and descent on adjacent falling Euler denominators. -/

namespace UnorderedChain

private theorem mul_odd (xs : List ℕ) (odd : ∀ x∈xs, Odd x) : Odd xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact (odd x (by simp)).mul (ih (fun z hz => odd z (by simp [hz])))

/-- An even denominator paying for a successor leaves at most one further odd factor. -/
theorem paid_even {x y : ℕ} {zs : List ℕ} (d : Data (x::y::zs))
    (even : 2∣x) (edge : x∣y+1) : (x::y::zs).length≤3 := by
  cases zs with
  | nil => simp
  | cons a zs =>
    cases zs with
    | nil => simp
    | cons b rs =>
      have odds (v : ℕ) (mem : v∈y::a::b::rs) : Odd v :=
        Nat.coprime_two_left.mp (Nat.Coprime.coprime_dvd_left even
          ((List.pairwise_cons.mp d.cop).1 v mem))
      have yo := odds y (by simp)
      have ao := odds a (by simp)
      have bo := odds b (by simp)
      have divA : 2∣a+1 := by obtain ⟨k,hk⟩ := ao; exact ⟨k+1,by omega⟩
      have divB : 2∣b+1 := by obtain ⟨k,hk⟩ := bo; exact ⟨k+1,by omega⟩
      obtain ⟨k,hk⟩ := edge
      obtain ⟨u,hu⟩ := divA
      obtain ⟨v,hv⟩ := divB
      have eq := d.perfect
      simp only [List.map_cons,List.prod_cons] at eq
      rw [hk,hu,hv] at eq
      have xp := d.large x (by simp)
      have ev : 2∣y*(a*(b*rs.prod)) := by
        refine ⟨(x+1)*k*u*v*(rs.map (·+1)).prod,?_⟩
        apply Nat.eq_of_mul_eq_mul_left (show 0<2*x by positivity)
        linear_combination -eq
      have od := yo.mul (ao.mul (bo.mul (mul_odd rs (fun z hz => odds z (by simp [hz])))))
      exact False.elim ((Nat.not_even_iff_odd.mpr od) (even_iff_two_dvd.mpr ev))

theorem fold_power {e : ℕ} (ep : IsPrimePow e) (even : 2∣e) (gt : 2<e) :
    ∃ h, 2≤h ∧ IsPrimePow h ∧ 2∣h ∧ e=2*h := by
  obtain ⟨p,k,pr,kp,rfl⟩ := (isPrimePow_nat_iff _).mp ep
  have pp : p=2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp
    (Nat.prime_two.dvd_of_dvd_pow even) |>.symm
  subst p
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => norm_num at gt
    | succ t =>
      refine ⟨2^(t+1),?_,(isPrimePow_nat_iff _).mpr ⟨2,t+1,Nat.prime_two,by omega,rfl⟩,?_,?_⟩
      · have := Nat.pow_pos (n:=t) (by decide : 0<2)
        rw [pow_succ]
        omega
      · rw [pow_succ, Nat.mul_comm]
        exact dvd_mul_right _ _
      · rw [pow_succ _ (t+1),Nat.mul_comm]

theorem fold_data {h : ℕ} {rs : List ℕ} (d : Data ((2*h+1)::(2*h)::rs))
    (large : 2≤h) (pow : IsPrimePow h) : Data (h::rs) where
  large z mem := by
    rcases List.mem_cons.mp mem with rfl|m
    · exact large
    · exact d.large z (by simp [m])
  power z mem := by
    rcases List.mem_cons.mp mem with rfl|m
    · exact pow
    · exact d.power z (by simp [m])
  cop := by
    obtain ⟨_,c⟩ := List.pairwise_cons.mp d.cop
    obtain ⟨hx,t⟩ := List.pairwise_cons.mp c
    exact List.pairwise_cons.mpr ⟨fun z hz =>
      Nat.Coprime.coprime_dvd_left (dvd_mul_left h 2) (hx z hz),t⟩
  perfect := by
    have eq := d.perfect
    simp only [List.map_cons,List.prod_cons] at eq ⊢
    apply Nat.eq_of_mul_eq_mul_left (show 0<2*(2*h+1) by positivity)
    linear_combination eq

private theorem lift_table : ∀ h u : Fin 91,
    IsPrimePow h.val → 2∣h.val → Odd u.val → (2*h.val+1).Coprime u.val →
    Known (h.val*u.val) → Known ((2*h.val+1)*(2*h.val)*u.val) := by
  intro h u prime even odd cop known
  have test : ∀ x y : Fin 91,
      x.val.minFac^(Nat.log x.val.minFac x.val)=x.val → x.val%2=0 → y.val%2=1 →
      (2*x.val+1).gcd y.val=1 → Known (x.val*y.val) →
      Known ((2*x.val+1)*(2*x.val)*y.val) := by decide +kernel
  obtain ⟨p,k,pr,kp,hv⟩ := (isPrimePow_nat_iff _).mp prime
  have fits : h.val.minFac^(Nat.log h.val.minFac h.val)=h.val := by
    rw [←hv,pr.pow_minFac kp.ne',Nat.log_pow pr.one_lt]
  exact test h u fits (Nat.mod_eq_zero_of_dvd even) (Nat.odd_iff.mp odd) cop.gcd_eq_one known

theorem lift_known {h : ℕ} {rs : List ℕ} (d : Data ((2*h+1)::(2*h)::rs))
    (large : 2≤h) (pow : IsPrimePow h) (even : 2∣h) (known : Known (h*rs.prod)) :
    Known (((2*h+1)::(2*h)::rs).prod) := by
  have avail : h*rs.prod≤90 := by rcases known with k|k|k <;> omega
  have positive : 0<rs.prod := List.prod_pos (fun x hx => by have := d.large x (by simp [hx]); omega)
  have bh : h<91 := by have := Nat.le_mul_of_pos_right h positive; omega
  have br : rs.prod<91 := by have := Nat.le_mul_of_pos_left rs.prod (by omega : 0<h); omega
  obtain ⟨first,s⟩ := List.pairwise_cons.mp d.cop
  obtain ⟨second,_⟩ := List.pairwise_cons.mp s
  have od := mul_odd rs (fun x hx => Nat.coprime_two_left.mp
    (Nat.Coprime.coprime_dvd_left (dvd_mul_right 2 h) (second x hx)))
  have cp : (2*h+1).Coprime rs.prod := Nat.coprime_list_prod_right_iff.mpr
    (fun x hx => first x (by simp [hx]))
  simpa [Nat.mul_assoc] using lift_table ⟨h,bh⟩ ⟨rs.prod,br⟩ pow even od cp known

theorem terminal_two {rs : List ℕ} (d : Data (3::2::rs)) : Known ((3::2::rs).prod) := by
  cases rs with
  | nil => decide
  | cons x xs =>
    have eq := d.perfect
    simp only [List.map_cons,List.prod_cons] at eq
    have gain (l : List ℕ) : l.prod ≤ (l.map (·+1)).prod := by
      induction l with
      | nil => simp
      | cons y ys ih => exact Nat.mul_le_mul (by omega : y≤y+1) ih
    have g := gain xs
    have pos : 0<xs.prod := List.prod_pos (fun y hy => by have := d.large y (by simp [hy]); omega)
    have mono := Nat.mul_le_mul_left (x+1) g
    nlinarith only [eq,mono,pos]

end UnorderedChain

namespace TwoPath
open ChainCover

inductive Fits : ℕ → ℕ → List ℕ → Prop
  | nil (p q : ℕ) : Fits p q []
  | left {p q y : ℕ} {ys : List ℕ} :
      (p=0 ∨ ChainCover.Edge p y) → Fits y q ys → Fits p q (y::ys)
  | right {p q y : ℕ} {ys : List ℕ} :
      (q=0 ∨ ChainCover.Edge q y) → Fits p y ys → Fits p q (y::ys)

private theorem split {p q : ℕ} {xs : List ℕ} (fit : Fits p q xs) :
    ∃ u v : List ℕ, u.Sublist xs ∧ v.Sublist xs ∧
      ChainCover.Fits p false u ∧ ChainCover.Fits q false v ∧ mass xs=mass u*mass v := by
  induction fit with
  | nil => exact ⟨[], [], .slnil, .slnil, .nil _ _, .nil _ _, by simp [mass]⟩
  | @left p q y ys edge _ ih =>
    obtain ⟨u,v,us,vs,up,vp,eq⟩ := ih
    refine ⟨y::u,v,us.cons_cons y,vs.cons y,.keep edge up,vp,?_⟩
    change factor y*mass ys=(factor y*mass u)*mass v
    rw [eq,mul_assoc]
  | @right p q y ys edge _ ih =>
    obtain ⟨u,v,us,vs,up,vp,eq⟩ := ih
    refine ⟨u,y::v,us.cons y,vs.cons_cons y,up,.keep edge vp,?_⟩
    change factor y*mass ys=mass u*(factor y*mass v)
    rw [eq,mul_left_comm]

theorem branch_bound {A B p q y : ℕ} {ys : List ℕ} (fit : Fits p q (y::ys))
    (ord : (y::ys).Pairwise (·<·)) (low : 2≤y) (good : A<2*B)
    (balance : (A:ℚ)*ChainCover.mass (y::ys)=2*B) : y≤1+8*A/(2*B-A) := by
  obtain ⟨u,v,us,vs,up,vp,eq⟩ := split fit
  have ge (x : ℕ) (hm : x∈y::ys) : y≤x := by
    rcases List.mem_cons.mp hm with rfl|h
    · rfl
    · exact ((List.pairwise_cons.mp ord).1 x h).le
  have ub {xs : List ℕ} {s : ℕ} (sub : xs.Sublist (y::ys)) (path : ChainCover.Fits s false xs) :
      mass xs≤1+2/((y:ℚ)-1) :=
    ChainCover.common_bound y xs low (fun x h => ge x (sub.subset h)) (ord.sublist sub)
      (chain_of_fits path).tail
  have un (xs : List ℕ) : 0 ≤ mass xs := by
    unfold mass
    apply List.prod_nonneg
    intro x hx
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    unfold factor
    positivity
  let d : ℚ := y-1
  have y2 : (2:ℚ)≤y := by exact_mod_cast low
  have d1 : 1≤d := by dsimp [d]; linarith
  have pos : 0<d := by linarith
  have mulcap : mass (y::ys) ≤ (1+2/d)*(1+2/d) := by
    rw [eq]
    exact mul_le_mul (ub us up) (ub vs vp) (un v) (by positivity)
  have inv : 1/d≤1 := (div_le_iff₀ pos).mpr (by linarith)
  have square : (1+2/d)*(1+2/d)≤1+8/d := by
    have h := mul_nonneg (show 0≤1/d by positivity) (sub_nonneg.mpr inv)
    simp only [div_eq_mul_inv,one_mul] at h ⊢
    nlinarith
  have cap : (2*(B:ℚ))≤A*(1+8/d) := by
    rw [←balance]
    exact mul_le_mul_of_nonneg_left (mulcap.trans square) (by positivity)
  have rat : (2*(B:ℚ)-A)*d≤8*A := by
    have h := mul_le_mul_of_nonneg_right cap pos.le
    have cancel : ((A:ℚ)*(1+8/d))*d=A*(d+8) := by field_simp
    rw [cancel] at h
    linarith
  have nat : (y-1)*(2*B-A)≤8*A := by
    have z : (((2*B-A:ℕ):ℚ))*((y-1:ℕ):ℚ)≤8*A := by
      rw [Nat.cast_sub good.le,Nat.cast_sub (by omega : 1≤y)]
      simpa only [d,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using rat
    rw [Nat.mul_comm]
    exact_mod_cast z
  have bound := (Nat.le_div_iff_mul_le (by omega : 0<2*B-A)).mpr nat
  omega

end TwoPath

/- Exhaustive certification for two increasing paths. -/

namespace TwoPathClassification

def answers (n : ℕ) : Bool := n=6 || n=60 || n=90 || n=87360

def budget (A B : ℕ) : Bool := (A/A.gcd (2*B)).gcd B=1

def check : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, A, B => !budget A B || 2*B<A || (A=2*B && answers B)
  | fuel+1, p, q, lo, A, B =>
    if !budget A B then true else if A≥2*B then A>2*B || answers B else
      let hi := 1+8*A/(2*B-A)
      (ChainCover.choices p hi).all (fun y => !ChainCover.validNext lo B y ||
        check fuel y q y (A*(y+1)) (B*y)) &&
      (ChainCover.choices q hi).all (fun y => !ChainCover.validNext lo B y ||
        check fuel p y y (A*(y+1)) (B*y))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked : check 14 0 0 1 1 1=true := by decide +kernel

end TwoPathClassification

namespace TwoPathClassification
open ChainCover

theorem prefix_budget {A B : ℕ} {xs : List ℕ} (pos : 0<A)
    (large : ∀ x∈xs, 2≤x) (cp : ∀ x∈xs, B.Coprime x)
    (balance : (A:ℚ)*mass xs=2*B) : (A/A.gcd (2*B)).gcd B=1 := by
  have eq : A*(xs.map (·+1)).prod=2*B*xs.prod := by
    have eqQ := congrArg (fun z : ℚ => z*(xs.prod:ℚ)) balance
    change (A:ℚ)*mass xs*(xs.prod:ℚ)=(2*B)*(xs.prod:ℚ) at eqQ
    rw [mul_assoc,ChainCover.mass_scaled xs large] at eqQ
    exact_mod_cast eqQ
  let g := A.gcd (2*B)
  have gp : 0<g := Nat.gcd_pos_of_pos_left (2*B) pos
  have reduced := @Nat.coprime_div_gcd_div_gcd A (2*B) gp
  have left : A/g*g=A := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have right : (2*B)/g*g=2*B := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have red : A/g*(xs.map (·+1)).prod=(2*B)/g*xs.prod := by
    apply Nat.eq_of_mul_eq_mul_right gp
    calc
      A/g*(xs.map (·+1)).prod*g = (A/g*g)*(xs.map (·+1)).prod := by ac_rfl
      _ = ((2*B)/g*g)*xs.prod := by rw [left,right,eq]
      _ = ((2*B)/g*xs.prod)*g := by ac_rfl
  have dvd : A/g ∣ xs.prod := reduced.dvd_of_dvd_mul_left ⟨_,red.symm⟩
  exact ((Nat.coprime_list_prod_right_iff.mpr cp).symm.coprime_dvd_left dvd).gcd_eq_one

end TwoPathClassification

/- Classification for two increasing paths of arbitrary lengths. -/

namespace TwoPathClassification
open ChainCover

private theorem sound (fuel p q lo A B : ℕ) (xs : List ℕ)
    (ok : check fuel p q lo A B=true) (positive : 0<A)
    (balance : (A:ℚ)*mass xs=2*B) (fit : TwoPath.Fits p q xs)
    (ord : xs.Pairwise (·<·)) (large : ∀ y∈xs, 2≤y) (lower : ∀ y∈xs, lo<y)
    (pps : ∀ y∈xs, IsPrimePow y) (pair : xs.Pairwise Nat.Coprime)
    (cop : ∀ y∈xs, B.Coprime y) : answers (B*xs.prod)=true := by
  induction fuel generalizing p q lo A B xs with
  | zero =>
    have valid : budget A B=true := by simpa [budget] using prefix_budget positive large cop balance
    cases xs with
    | nil =>
      have eq : A=2*B := by
        have h : (A:ℚ)=2*B := by simpa [mass] using balance
        exact_mod_cast h
      subst A
      simpa [check,valid] using ok
    | cons y ys =>
      have less : (A:ℚ)<2*B := by
        rw [←balance]
        simpa using mul_lt_mul_of_pos_left (ChainCover.mass_strict large)
          (show 0<(A:ℚ) by exact_mod_cast positive)
      have lt : A<2*B := by exact_mod_cast less
      simp [check,valid,lt.ne,lt.not_gt] at ok
  | succ fuel ih =>
    have valid : budget A B=true := by simpa [budget] using prefix_budget positive large cop balance
    cases xs with
    | nil =>
      have eq : A=2*B := by
        have h : (A:ℚ)=2*B := by simpa [mass] using balance
        exact_mod_cast h
      subst A
      simpa [check,valid] using ok
    | cons y ys =>
      have less : (A:ℚ)<2*B := by
        rw [←balance]
        simpa using mul_lt_mul_of_pos_left (ChainCover.mass_strict large)
          (show 0<(A:ℚ) by exact_mod_cast positive)
      have lt : A<2*B := by exact_mod_cast less
      simp only [check,valid,Bool.not_true,Bool.false_eq_true,if_false,if_neg lt.not_ge] at ok
      have branches := Bool.and_eq_true_iff.mp ok
      have y2 := large y (by simp)
      have cap := TwoPath.branch_bound fit ord y2 lt balance
      have test := valid_next (lower y (by simp)) (cop y (by simp)) (pps y (by simp))
      have next (p' q' : ℕ) (fits : TwoPath.Fits p' q' ys)
          (child : check fuel p' q' y (A*(y+1)) (B*y)=true) : answers (B*(y::ys).prod)=true := by
        have updated : ((A*(y+1):ℕ):ℚ)*mass ys=2*((B*y:ℕ):ℚ) := by
          have yp : (0:ℚ)<y := by exact_mod_cast (by omega : 0<y)
          change (A:ℚ)*(factor y*mass ys)=2*B at balance
          dsimp [factor] at balance
          push_cast
          field_simp at balance
          linarith
        have result := ih p' q' y (A*(y+1)) (B*y) ys child (by positivity) updated fits
          (List.pairwise_cons.mp ord).2 (fun z hz => large z (by simp [hz]))
          (List.pairwise_cons.mp ord).1 (fun z hz => pps z (by simp [hz]))
          (List.pairwise_cons.mp pair).2
          (fun z hz => (cop z (by simp [hz])).mul_left ((List.pairwise_cons.mp pair).1 z hz))
        simpa [Nat.mul_assoc] using result
      cases fit with
      | left edge fitted =>
        apply next _ _ fitted
        have v := List.all_eq_true.mp branches.1 y (in_choices (by omega) cap edge)
        simpa [test] using v
      | right edge fitted =>
        apply next _ _ fitted
        have v := List.all_eq_true.mp branches.2 y (in_choices (by omega) cap edge)
        simpa [test] using v

theorem two_paths (xs : List ℕ) (ord : xs.Pairwise (·<·)) (data : UnorderedChain.Data xs)
    (fit : TwoPath.Fits 0 0 xs) : xs.prod=6 ∨ xs.prod=60 ∨ xs.prod=90 ∨ xs.prod=87360 := by
  have nz : xs.prod≠0 := List.prod_ne_zero (by
    intro h
    have := data.large 0 h
    omega)
  have bal : mass xs=2 := by
    have c := ChainCover.mass_scaled xs data.large
    rw [data.perfect] at c
    simp only [Nat.cast_mul,Nat.cast_ofNat] at c
    exact mul_right_cancel₀ (by exact_mod_cast nz : (xs.prod:ℚ)≠0) c
  have r := sound 14 0 0 1 1 1 xs checked (by decide) (by simpa using bal) fit ord data.large
    (fun z hz => by have := data.large z hz; omega) data.power data.cop (by simp)
  simpa [answers,or_assoc] using r

end TwoPathClassification

/- The sorted prime-power factors of an actual unitary-perfect integer. -/

namespace PhysicalPrimePowerInventory
open Finset

/-- The increasing list has one entry for every prime dividing the original n. -/
def denominators (n : ℕ) : List ℕ :=
  (n.primeFactors.image (fun p => p^n.factorization p)).sort

private theorem facts {n p : ℕ} (hm : p∈n.primeFactors) :
    p.Prime ∧ 0<n.factorization p := by
  obtain ⟨prime,div,non⟩ := Nat.mem_primeFactors.mp hm
  exact ⟨prime,prime.factorization_pos_of_dvd non div⟩

private theorem distinct {n p q : ℕ} (hp : p∈n.primeFactors) (hq : q∈n.primeFactors)
    (ne : p≠q) : (p^n.factorization p).Coprime (q^n.factorization q) :=
  (((Nat.coprime_primes (facts hp).1 (facts hq).1).mpr ne).pow_left _).pow_right _

private theorem injective_on (n : ℕ) :
    Set.InjOn (fun p => p^n.factorization p) (↑n.primeFactors : Set ℕ) := by
  intro p hp q hq eq
  change p^n.factorization p=q^n.factorization q at eq
  by_contra ne
  have cp := distinct hp hq ne
  rw [←eq,Nat.coprime_self] at cp
  exact (ne_of_gt (one_lt_pow₀ (facts hp).1.one_lt (facts hp).2.ne')) cp

private theorem mem_iff {x n : ℕ} :
    x∈denominators n ↔ ∃ p∈n.primeFactors, p^n.factorization p=x := by
  simp [denominators]

private theorem list_product (n : ℕ) (f : ℕ → ℕ) :
    ((denominators n).map f).prod=∏ p∈n.primeFactors, f (p^n.factorization p) := by
  have nd := (n.primeFactors.image (fun p => p^n.factorization p)).sort_nodup (· ≤ ·)
  rw [denominators,←List.prod_toFinset f nd,Finset.sort_toFinset]
  exact Finset.prod_image (fun p hp q hq eq => injective_on n hp hq eq)

theorem inventory {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let xs := denominators n
    xs.Pairwise (· < ·) ∧ (∀ x∈xs,IsPrimePow x) ∧ (∀ x∈xs,2≤x) ∧
    xs.Pairwise Nat.Coprime ∧ (xs.map (·+1)).prod=2*xs.prod ∧ xs.prod=n := by
  have values : (denominators n).prod=n := by
    simpa using (list_product n id).trans (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have pp (x) (hx : x∈denominators n) : IsPrimePow x := by
    obtain ⟨p,hp,rfl⟩ := mem_iff.mp hx
    exact (isPrimePow_nat_iff _).mpr ⟨p,_,(facts hp).1,(facts hp).2,rfl⟩
  refine ⟨(Finset.sortedLT_sort _).pairwise,pp,?_,?_,?_,values⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_iff.mp hx
    exact one_lt_pow₀ (facts hp).1.one_lt (facts hp).2.ne'
  · apply (Finset.sort_nodup _ _).pairwise_of_forall_ne
    intro x hx y hy ne
    obtain ⟨p,hp,rfl⟩ := mem_iff.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_iff.mp hy
    exact distinct hp hq (fun e => ne (e ▸ rfl))
  · rw [list_product,values]
    simpa only [Nat.add_comm 1] using OMA.R_Erdos1052_erdos_1052_R7_H2_R1.prod_eq_two_mul hn

private theorem eval_form (n : ℕ) : denominators n =
    (n.primeFactorsList.toFinset.image (fun p => p^n.primeFactorsList.count p)).sort := by
  simp [denominators]

private theorem eval_sorted (n : ℕ) (xs : List ℕ) (nd : xs.Nodup) (inc : xs.Pairwise (· ≤ ·))
    (calcSet : n.primeFactorsList.toFinset.image (fun p => p^n.primeFactorsList.count p) =
      xs.toFinset) : denominators n=xs := by
  rw [eval_form,calcSet]
  exact (List.toFinset_sort (· ≤ ·) nd).mpr inc

end PhysicalPrimePowerInventory

namespace PhysicalPrimePowerInventory
open scoped BigOperators
open Finset OMA.R_Erdos1052_erdos_1052_R7_H2_R1

theorem perfect_of_product {n : ℕ} (hpos : n ≠ 0)
    (balance : ∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n) :
    Erdos1052.IsUnitaryPerfect n := by
  have relation : ∏ p ∈ n.primeFactors, (1+p^n.factorization p) =
      ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n/d)), d := by
    rw [Finset.prod_one_add]
    exact (Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
      (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hpos))
      (fun S hS => ppart_mem_udiv hpos (Finset.mem_powerset.mp hS))
      (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
      (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
      (fun d hd => eq_ppart_of_mem_udiv hd)).symm
  rw [relation,←Finset.sum_erase_add _ _ (self_mem_udiv hpos),←proper_eq_erase] at balance
  exact ⟨by omega,Nat.pos_of_ne_zero hpos⟩

end PhysicalPrimePowerInventory

/- Relate an unordered choice of two increasing paths to the sorted prime powers. -/

namespace TwoPathPhysical
open ChainCover PhysicalPrimePowerInventory

/-- Both colour classes inherit the increasing order of the exact prime powers of n. -/
def two_paths (n : ℕ) : Prop :=
  ∃ color : ℕ → Bool,
    ((denominators n).filter color).IsChain Edge ∧
    ((denominators n).filter (fun x => !(color x))).IsChain Edge

private abbrev From (p : ℕ) (xs : List ℕ) :=
  (p::xs).IsChain (fun a b => a=0 ∨ Edge a b)

private theorem start {xs : List ℕ} (path : xs.IsChain Edge) : From 0 xs := by
  cases xs with
  | nil => simp [From]
  | cons x xs =>
    exact List.isChain_cons_cons.mpr ⟨Or.inl rfl,path.imp (fun _ _ e => Or.inr e)⟩

private theorem fit_coloring (xs : List ℕ) (color : ℕ → Bool) (p q : ℕ)
    (left : From p (xs.filter color)) (right : From q (xs.filter (fun x => !(color x)))) :
    TwoPath.Fits p q xs := by
  induction xs generalizing p q with
  | nil => exact .nil _ _
  | cons y ys ih =>
    cases hy : color y with
    | true =>
      simp [hy] at left right
      exact .left left.1 (ih y q left.2 right)
    | false =>
      simp [hy] at left right
      exact .right right.1 (ih p y left right.2)

theorem fits {n : ℕ} (h : two_paths n) : TwoPath.Fits 0 0 (denominators n) := by
  obtain ⟨color,left,right⟩ := h
  exact fit_coloring _ color 0 0 (start left) (start right)

theorem of_paths (xs us vs : List ℕ) (perm : xs.Perm (us++vs))
    (sorted : xs.Pairwise (·<·)) (uord : us.Pairwise (·<·)) (vord : vs.Pairwise (·<·))
    (upath : us.IsChain Edge) (vpath : vs.IsChain Edge) : TwoPath.Fits 0 0 xs := by
  let color (x : ℕ) := decide (x∈us)
  have split (x : ℕ) : x∈xs ↔ x∈us ∨ x∈vs := perm.mem_iff.trans List.mem_append
  have disj := (perm.nodup_iff.mp sorted.nodup).disjoint
  have u : xs.filter color = us := by
    apply (sorted.sublist (List.filter_sublist ..)).eq_of_mem_iff uord
    intro x
    simp only [List.mem_filter, color, decide_eq_true_eq, split]
    tauto
  have v : xs.filter (fun x => !(color x)) = vs := by
    apply (sorted.sublist (List.filter_sublist ..)).eq_of_mem_iff vord
    intro x
    simp only [List.mem_filter, color, Bool.not_eq_true', decide_eq_false_iff_not, split]
    have ex : x∈us → x∈vs → False := fun hu hv => disj hu hv
    tauto
  apply fit_coloring xs color 0 0
  · rw [u]; exact start upath
  · rw [v]; exact start vpath


theorem members (n : ℕ) (h : n∈({6,60,90,87360}:Finset ℕ)) :
    Erdos1052.IsUnitaryPerfect n ∧ two_paths n := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · have xs : denominators 6 = [2,3] := by apply PhysicalPrimePowerInventory.eval_sorted <;> decide +kernel
    refine ⟨Erdos1052.isUnitaryPerfect_6,fun _ => true,?_⟩
    rw [xs]; decide +kernel
  · have xs : denominators 60 = [3,4,5] := by apply PhysicalPrimePowerInventory.eval_sorted <;> decide +kernel
    refine ⟨Erdos1052.isUnitaryPerfect_60,fun x => x != 4,?_⟩
    rw [xs]; decide +kernel
  · have xs : denominators 90 = [2,5,9] := by apply PhysicalPrimePowerInventory.eval_sorted <;> decide +kernel
    refine ⟨Erdos1052.isUnitaryPerfect_90,fun _ => true,?_⟩
    rw [xs]; decide +kernel
  · have xs : denominators 87360 = [3,5,7,13,64] := by
      apply PhysicalPrimePowerInventory.eval_sorted <;> decide +kernel
    have exactSum : ((denominators 87360).map (fun x => 1+x)).prod = 174720 := by
      rw [xs]; decide +kernel
    rw [PhysicalPrimePowerInventory.list_product] at exactSum
    refine ⟨PhysicalPrimePowerInventory.perfect_of_product (by decide) exactSum,fun x => x ≤ 5,?_⟩
    rw [xs]; decide +kernel

end TwoPathPhysical



/- Quotients and terminal factors for a path cover of the actual prime powers. -/
namespace PathQuotientBudget
open ChainCover PhysicalPrimePowerInventory

/-- The initial predecessor is 1; all later divisors are the preceding vertices. -/
def quotients (prev : ℕ) : List ℕ → List ℕ
  | [] => []
  | x::xs => (x+1)/prev :: quotients x xs

/-- An empty path has terminal factor 1 when started at 1. -/
def terminal (prev : ℕ) : List ℕ → ℕ
  | [] => prev
  | x::xs => terminal x xs

theorem chain_product (prev : ℕ) (xs : List ℕ) (chain : (prev::xs).IsChain Edge) :
    (quotients prev xs).prod * (prev*xs.prod) =
    (xs.map (·+1)).prod * terminal prev xs := by
  induction xs generalizing prev with
  | nil => simp [quotients,terminal]
  | cons x xs ih =>
    obtain ⟨dvd,tail⟩ := List.isChain_cons_cons.mp chain
    have step := ih x tail
    change ((x+1)/prev*(quotients x xs).prod)*(prev*(x*xs.prod)) =
      ((x+1)*(xs.map (·+1)).prod)*terminal x xs
    calc
      _ = ((x+1)/prev*prev) * ((quotients x xs).prod*(x*xs.prod)) := by ac_rfl
      _ = _ := by rw [Nat.div_mul_cancel dvd,step]; ac_rfl

private theorem start {xs : List ℕ} (chain : xs.IsChain Edge) : (1::xs).IsChain Edge := by
  cases xs with
  | nil => simp
  | cons x xs => exact List.isChain_cons_cons.mpr ⟨one_dvd _,chain⟩

theorem paths_product (paths : List (List ℕ)) (chains : ∀ xs∈paths, xs.IsChain Edge) :
    (paths.map (fun xs => (quotients 1 xs).prod)).prod * paths.flatten.prod =
    (paths.flatten.map (·+1)).prod * (paths.map (terminal 1)).prod := by
  induction paths with
  | nil => simp
  | cons xs rest ih =>
    have h₁ := chain_product 1 xs (start (chains xs (by simp)))
    rw [one_mul] at h₁
    have h₂ := ih (fun p hp => chains p (by simp [hp]))
    simp only [List.map_cons,List.prod_cons,List.flatten_cons,List.map_append,List.prod_append]
    calc
      _ = ((quotients 1 xs).prod*xs.prod) *
        ((rest.map (fun ys => (quotients 1 ys).prod)).prod*rest.flatten.prod) := by ac_rfl
      _ = _ := by rw [h₁,h₂]; ac_rfl

/-- Every path length and the number of paths are unrestricted. -/
theorem physical_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (paths : List (List ℕ)) (perm : (denominators n).Perm paths.flatten)
    (chains : ∀ xs∈paths, xs.IsChain Edge) :
    (paths.map (fun xs => (quotients 1 xs).prod)).prod =
      2*(paths.map (terminal 1)).prod := by
  obtain ⟨_,_,_,_,euler,prod⟩ := inventory hn
  have all := paths_product paths chains
  rw [←perm.prod_eq, ←(perm.map (·+1)).prod_eq,euler,prod] at all
  exact mul_right_cancel₀ hn.2.ne' (all.trans (by ac_rfl))

private theorem terminal_mem (start : ℕ) (xs : List ℕ) :
    terminal start xs=start ∨ terminal start xs∈xs := by
  induction xs generalizing start with
  | nil => exact Or.inl rfl
  | cons x xs ih => exact Or.inr (List.mem_cons.mpr (ih x))

/-- For a marked vertex, its actual predecessor accounts for the one full
prime power removed from the numerator before it enters the total budget. -/
private theorem marked {y : ℕ} (prev : ℕ) (xs : List ℕ)
    (chain : (prev::xs).IsChain Edge) (member : y∈xs) :
    ∃ h, (h=prev ∨ h∈xs) ∧ h ∣ y+1 ∧ (y+1)/h∈quotients prev xs := by
  induction xs generalizing prev with
  | nil => simp at member
  | cons x xs ih =>
    obtain ⟨div,tail⟩ := List.isChain_cons_cons.mp chain
    rcases List.mem_cons.mp member with rfl|mem
    · exact ⟨prev,Or.inl rfl,div,by simp [quotients]⟩
    · obtain ⟨h,source,dvd,hm⟩ := ih x tail mem
      exact ⟨h,Or.inr (List.mem_cons.mpr source),dvd,by simp [quotients,hm]⟩

theorem vertex_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (paths : List (List ℕ)) (perm : (denominators n).Perm paths.flatten)
    (chains : ∀ xs∈paths, xs.IsChain Edge) {y : ℕ} (vertex : y∈denominators n) :
    ∃ h, (h=1 ∨ h∈denominators n) ∧ h ∣ y+1 ∧
      (y+1)/h ∣ 2*(paths.map (terminal 1)).prod := by
  obtain ⟨xs,xm,ym⟩ := List.mem_flatten.mp (perm.mem_iff.mp vertex)
  obtain ⟨h,source,dvd,mem⟩ := marked 1 xs (start (chains xs xm)) ym
  refine ⟨h,source.imp_right (fun m => perm.mem_iff.mpr (List.mem_flatten.mpr ⟨xs,xm,m⟩)),dvd,?_⟩
  rw [← physical_budget hn paths perm chains]
  apply (List.dvd_prod mem).trans
  apply List.dvd_prod
  exact List.mem_map.mpr ⟨xs,xm,rfl⟩

private theorem support_bound (xs : List ℕ) (powers : ∀ x∈xs, x=1 ∨ IsPrimePow x) :
    xs.prod.primeFactors.card ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have rest := ih (fun y hy => powers y (by simp [hy]))
    rcases powers x (by simp) with rfl|pp
    · simpa using rest.trans (Nat.le_succ _)
    obtain ⟨p,k,prime,pk,rfl⟩ := (isPrimePow_nat_iff _).mp pp
    by_cases zero : xs.prod=0
    · simp [zero]
    rw [List.prod_cons,Nat.primeFactors_mul (pow_ne_zero k prime.ne_zero) zero,
      Nat.primeFactors_prime_pow pk.ne' prime]
    exact (Finset.card_union_le _ _).trans (by simp; omega)

/-- Every odd marked numerator is supported on the endpoints and at most
one other actual prime power. In particular this applies to 2^a+1. -/
theorem odd_vertex {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (paths : List (List ℕ)) (perm : (denominators n).Perm paths.flatten)
    (chains : ∀ xs∈paths, xs.IsChain Edge) {y : ℕ} (vertex : y∈denominators n)
    (odd : Odd (y+1)) :
    ∃ h, (h=1 ∨ h∈denominators n) ∧ h ∣ y+1 ∧
      (y+1) ∣ h*(paths.map (terminal 1)).prod ∧
      (y+1).primeFactors.card ≤ paths.length+1 := by
  obtain ⟨h,source,dvd,quota⟩ := vertex_budget hn paths perm chains vertex
  have gross := Nat.mul_dvd_mul_left h quota
  rw [Nat.mul_div_cancel' dvd] at gross
  have cp := Nat.coprime_two_right.mpr odd
  have budget := cp.dvd_of_dvd_mul_left (show y+1 ∣ 2*(h*(paths.map (terminal 1)).prod) from
    gross.trans (dvd_of_eq (by ac_rfl)))
  refine ⟨h,source,dvd,budget,?_⟩
  obtain ⟨_,powers,large,_,_,_⟩ := inventory hn
  have factors (x : ℕ) (xm : x∈h::paths.map (terminal 1)) : x=1 ∨ IsPrimePow x := by
    rcases List.mem_cons.mp xm with rfl|rest
    · exact source.imp_right (powers _)
    · obtain ⟨xs,pathmem,rfl⟩ := List.mem_map.mp rest
      exact (terminal_mem 1 xs).imp_right (fun m =>
        powers _ (perm.mem_iff.mpr (List.mem_flatten.mpr ⟨xs,pathmem,m⟩)))
  have nz (x : ℕ) (xm : x∈h::paths.map (terminal 1)) : x≠0 := by
    rcases factors x xm with rfl|pr
    · decide
    · exact pr.ne_zero
  have allpos := List.prod_ne_zero (l:=h::paths.map (terminal 1)) (fun m => nz 0 m rfl)
  have sub := Nat.primeFactors_mono budget (by simpa using allpos)
  exact (Finset.card_le_card sub).trans (by simpa using support_bound _ factors)

theorem binary_vertex {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣n) (paths : List (List ℕ)) (perm : (denominators n).Perm paths.flatten)
    (chains : ∀ xs∈paths, xs.IsChain Edge) :
    let a := n.factorization 2
    ∃ h, (h=1 ∨ h∈denominators n) ∧ h ∣ 2^a+1 ∧
      (2^a+1) ∣ h*(paths.map (terminal 1)).prod ∧
      (2^a+1).primeFactors.card ≤ paths.length+1 := by
  have mem : 2^n.factorization 2∈denominators n := by
    simp [denominators]
    exact ⟨2,⟨Nat.prime_two,two,hn.2.ne'⟩,rfl⟩
  have pos := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' two
  exact odd_vertex hn paths perm chains mem (by
    rw [Nat.odd_iff]; simp [Nat.add_mod,Nat.pow_mod, pos.ne'])

theorem binary_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (u v w : List ℕ) (perm : (denominators n).Perm (u++v++w))
    (up : u.IsChain Edge) (vp : v.IsChain Edge) (wp : w.IsChain Edge) :
    let a := n.factorization 2
    ∃ h, (h=1 ∨ h∈denominators n) ∧ h ∣ 2^a+1 ∧
      (2^a+1) ∣ h*(terminal 1 u*(terminal 1 v*terminal 1 w)) ∧
      (2^a+1).primeFactors.card ≤ 4 := by
  have perms : (denominators n).Perm [u,v,w].flatten := by
    simpa [List.append_assoc] using perm
  have chains : ∀ xs∈[u,v,w], xs.IsChain Edge := by
    simpa using And.intro up (And.intro vp wp)
  simpa using binary_vertex hn two [u,v,w] perms chains

end PathQuotientBudget

/- An odd Euler denominator cannot supply two separate successor denominators. -/

namespace TwoPathPhysicalGraph
open UnorderedChain

theorem odd_unique {x y z : ℕ} {rs : List ℕ} (data : Data (x::y::z::rs))
    (odd : Odd x) (xy : x∣y+1) (xz : x∣z+1) : False := by
  obtain ⟨u,hu⟩ := xy
  obtain ⟨v,hv⟩ := xz
  have pos := data.large x (by simp)
  have cp : x.Coprime (2*(y::z::rs).prod) := odd.coprime_two_right.mul_right
    (Nat.coprime_list_prod_right_iff.mpr (List.pairwise_cons.mp data.cop).1)
  have eq := data.perfect
  simp only [List.map_cons,List.prod_cons] at eq
  rw [hu,hv] at eq
  have div : x∣2*(y::z::rs).prod := by
    refine ⟨(x+1)*u*v*(rs.map (·+1)).prod,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x)
    simp only [List.prod_cons]
    linear_combination -eq
  exact (Nat.not_coprime_of_dvd_of_dvd (by omega : 1<x) (dvd_refl x) div) cp

theorem odd_edge_increases {x y : ℕ} (large : 2≤y) (xo : Odd x) (yo : Odd y)
    (edge : x∣y+1) : x<y := by
  obtain ⟨k,hk⟩ := edge
  have xodd := Nat.odd_iff.mp xo
  have yodd := Nat.odd_iff.mp yo
  have kge : 2≤k := by
    by_contra! small
    interval_cases k
    · simp only [Nat.mul_zero] at hk
      omega
    · simp only [Nat.mul_one] at hk
      omega
  have bound := Nat.mul_le_mul_left x kge
  omega

end TwoPathPhysicalGraph

namespace PhysicalThreeSources
open UnorderedChain
private def Link (xs : List ℕ) (x y : ℕ) : Prop := x∈xs ∧ y∈xs ∧ x∣y+1

private theorem no_loop {xs : List ℕ} (d : Data xs) {x : ℕ} (m : x∈xs) : ¬x∣x+1 := by
  intro e
  have := Nat.le_of_dvd (by decide : 0<1) ((Nat.dvd_add_right (dvd_refl x)).mp e)
  have := d.large x m
  omega

private theorem even_dead {xs : List ℕ} (d : Data xs) (big : 3<xs.length)
    {x y : ℕ} (link : Link xs x y) (even : 2∣x) : False := by
  obtain ⟨xm,ym,e⟩ := link
  have ne : y≠x := fun h => no_loop d xm (h ▸ e)
  have ym' := (List.mem_erase_of_ne ne).mpr ym
  have perm := (List.perm_cons_erase xm).trans ((List.perm_cons_erase ym').cons x)
  have small := paid_even (d.perm perm) even e
  rw [←perm.length_eq] at small
  omega

end PhysicalThreeSources

namespace SourceFlowCount
open Finset
def outgoing (X : Finset ℕ) (x : ℕ) := (X.filter (fun y => x∣y+1)).card
theorem even_sink {xs : List ℕ} (d : UnorderedChain.Data xs) (big : 3<xs.length)
    {x : ℕ} (mem : x∈xs) (even : 2∣x) : outgoing xs.toFinset x=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y m
  have ym := Finset.mem_filter.mp m
  exact PhysicalThreeSources.even_dead d big ⟨mem,List.mem_toFinset.mp ym.1,ym.2⟩ even

end SourceFlowCount


namespace PhysicalSourceFlow
open PhysicalPrimePowerInventory
private theorem dyadic {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (big : 3<(denominators n).length) :
    2∣n := by
  by_contra no
  obtain ⟨_,_,_,_,bal,prod⟩ := inventory hn
  have od (y : ℕ) (ym : y∈denominators n) : Odd y := Nat.odd_iff.mpr (by
    have yn : y∣n := prod ▸ List.dvd_prod ym
    have ev : ¬2∣y := fun h => no (h.trans yn)
    omega)
  cases e : denominators n with
  | nil => simp [e] at big
  | cons x xs =>
    cases xs with
    | nil => simp [e] at big
    | cons y ys =>
      obtain ⟨u,hu⟩ := od x (by simp [e])
      obtain ⟨v,hv⟩ := od y (by simp [e])
      rw [prod,e] at bal
      simp only [List.map_cons,List.prod_cons] at bal
      apply no
      refine ⟨(u+1)*(v+1)*(ys.map (·+1)).prod,?_⟩
      rw [hu,hv] at bal
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
      linear_combination -bal

end PhysicalSourceFlow

/- The binary vertex must be a terminal when there are at least four prime powers. -/
namespace PathQuotientBudget
open ChainCover PhysicalPrimePowerInventory

private theorem sink_last (prev y : ℕ) (xs : List ℕ) (chain : xs.IsChain Edge)
    (mem : y∈xs) (sink : ∀ x∈xs, ¬Edge y x) : terminal prev xs=y := by
  induction xs generalizing prev with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl|in_tail
    · cases xs with
      | nil => rfl
      | cons w ws =>
        exact False.elim (sink w (by simp) (List.isChain_cons_cons.mp chain).1)
    · exact ih x chain.tail in_tail (fun t m => sink t (by simp [m]))

/-- Remove the binary vertex from the possible endpoint factors in the
odd numerator 2^a+1, leaving one predecessor and at most k−1 endpoints. -/
theorem sharp_binary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (big : 3<(denominators n).length) (paths : List (List ℕ))
    (perm : (denominators n).Perm paths.flatten) (chains : ∀ xs∈paths, xs.IsChain Edge) :
    let b := 2^n.factorization 2
    let ends := paths.map (terminal 1)
    b∈ends ∧ (∃ h, (h=1 ∨ h∈denominators n) ∧ h∣b+1 ∧ (b+1)∣h*(ends.erase b).prod) ∧
      (b+1).primeFactors.card ≤ paths.length := by
  let b := 2^n.factorization 2
  let ends := paths.map (terminal 1)
  change b∈ends ∧ (∃ h, _ ∧ h∣b+1 ∧ (b+1)∣h*(ends.erase b).prod) ∧
    (b+1).primeFactors.card ≤ paths.length
  have two := PhysicalSourceFlow.dyadic hn big
  have bm : b∈denominators n := by
    simp [b,denominators]
    exact ⟨2,⟨Nat.prime_two,two,hn.2.ne'⟩,rfl⟩
  have even : 2∣b := dvd_pow_self _ (Nat.prime_two.factorization_pos_of_dvd hn.2.ne' two).ne'
  obtain ⟨_,powers,large,cop,mass,_⟩ := inventory hn
  have dead := SourceFlowCount.even_sink ⟨powers,large,cop,mass⟩ big bm even
  have noedge (x : ℕ) (xm : x∈denominators n) : ¬Edge b x := by
    intro e
    exact Finset.notMem_empty _ ((Finset.card_eq_zero.mp dead) ▸
      (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr xm,e⟩))
  obtain ⟨onpath,onpaths,onvertex⟩ := List.mem_flatten.mp (perm.mem_iff.mp bm)
  have endmem : b∈ends := List.mem_map.mpr ⟨onpath,onpaths,
    sink_last 1 b onpath (chains _ onpaths) onvertex (fun x xm => noedge x
      (perm.mem_iff.mpr (List.mem_flatten.mpr ⟨onpath,onpaths,xm⟩)))⟩
  obtain ⟨h,source,hdiv,hbudget,_⟩ := odd_vertex hn paths perm chains bm
    ((even_iff_two_dvd.mpr even).add_one)
  change b+1 ∣ h*ends.prod at hbudget
  have erase_prod := (List.perm_cons_erase endmem).prod_eq
  rw [List.prod_cons] at erase_prod
  have cp : (b+1).Coprime b := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left b)
  have refined := cp.dvd_of_dvd_mul_left (show b+1∣b*(h*(ends.erase b).prod) from
    hbudget.trans (dvd_of_eq (by rw [erase_prod]; ac_rfl)))
  refine ⟨endmem,⟨h,source,hdiv,refined⟩,?_⟩
  let budget := h::ends.erase b
  have spec (x : ℕ) (xm : x∈budget) : x=1 ∨ IsPrimePow x := by
    rcases List.mem_cons.mp xm with rfl|r
    · exact source.imp_right (powers _)
    · obtain ⟨xs,member,rfl⟩ := List.mem_map.mp (List.mem_of_mem_erase r : x∈ends)
      exact (PathQuotientBudget.terminal_mem 1 xs).imp_right (fun m =>
        powers _ (perm.mem_iff.mpr (List.mem_flatten.mpr ⟨xs,member,m⟩)))
  have nonzero : budget.prod≠0 := by
    apply List.prod_ne_zero
    intro zero
    rcases spec 0 zero with eq|pr
    · omega
    · exact pr.ne_zero rfl
  have cap := Finset.card_le_card (Nat.primeFactors_mono (show b+1∣budget.prod from refined) nonzero)
  have len := (List.perm_cons_erase endmem).length_eq
  have length_eq : paths.length = (ends.erase b).length+1 := by
    simpa [ends] using len
  exact (cap.trans (PathQuotientBudget.support_bound budget spec)).trans_eq length_eq.symm

theorem sharp_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (big : 3<(denominators n).length) (u v w : List ℕ)
    (perm : (denominators n).Perm (u++v++w))
    (up : u.IsChain Edge) (vp : v.IsChain Edge) (wp : w.IsChain Edge) :
    (2^n.factorization 2+1).primeFactors.card ≤ 3 := by
  have perms : (denominators n).Perm [u,v,w].flatten := by
    simpa [List.append_assoc] using perm
  have chains : ∀ xs∈[u,v,w], xs.IsChain Edge := by
    simpa using And.intro up (And.intro vp wp)
  exact (sharp_binary hn big [u,v,w] perms chains).2.2

end PathQuotientBudget

/- Reconstruct the original unitary-perfect integer from its path terminals. -/
namespace PathReconstruction
open ChainCover PathQuotientBudget PhysicalPrimePowerInventory

def links (prev : ℕ) : List ℕ → List (ℕ×ℕ)
  | [] => []
  | y::ys => (prev,y)::links y ys

private def inputs (prev : ℕ) (xs : List ℕ) := ((links prev xs).map Prod.fst).prod

private theorem input_mass (prev : ℕ) (xs : List ℕ) :
    inputs prev xs * terminal prev xs=prev*xs.prod := by
  induction xs generalizing prev with
  | nil => simp [inputs,links,terminal]
  | cons y ys ih =>
    change (prev * inputs y ys) * terminal y ys = prev*(y*ys.prod)
    rw [mul_assoc,ih]

private theorem cover_input_mass (paths : List (List ℕ)) :
    (paths.map (inputs 1)).prod*(paths.map (terminal 1)).prod=paths.flatten.prod := by
  induction paths with
  | nil => simp
  | cons xs rest ih =>
    simp only [List.map_cons,List.prod_cons,List.flatten_cons,List.prod_append]
    calc
      _ = (inputs 1 xs*terminal 1 xs) * ((rest.map (inputs 1)).prod*(rest.map (terminal 1)).prod) := by ac_rfl
      _ = _ := by rw [input_mass,ih,one_mul]

private theorem link_data (prev : ℕ) (xs : List ℕ) (chain : (prev::xs).IsChain Edge)
    {h y : ℕ} (link : (h,y)∈links prev xs) :
    (h=prev ∨ h∈xs) ∧ h∣y+1 ∧ (y+1)/h∈quotients prev xs := by
  induction xs generalizing prev with
  | nil => simp [links] at link
  | cons x xs ih =>
    rcases List.mem_cons.mp link with eq|m
    · cases eq
      exact ⟨Or.inl rfl,(List.isChain_cons_cons.mp chain).1,by simp [quotients]⟩
    · obtain ⟨src,dv,qm⟩ := ih x (List.isChain_cons_cons.mp chain).2 m
      exact ⟨Or.inr (List.mem_cons.mpr src),dv,by simp [quotients,qm]⟩

/-- E denotes the product of all terminal values, with empty paths contributing one. -/
def previous (E y : ℕ) := (y+1)/((y+1).gcd (2*E))

/-- On every occurrence, the predecessor is 1 or the actual previous vertex.
The gcd also recovers the exact quotient, with its full multiplicity. -/
theorem inverse_edge {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (big : 3<(denominators n).length) (paths : List (List ℕ))
    (perm : (denominators n).Perm paths.flatten) (chains : ∀ xs∈paths, xs.IsChain Edge)
    {xs : List ℕ} (path : xs∈paths) {h y : ℕ} (edge : (h,y)∈links 1 xs) :
    let E := (paths.map (terminal 1)).prod
    h.Coprime (2*E) ∧ (y+1).gcd (2*E)=(y+1)/h ∧ previous E y=h := by
  let E := (paths.map (terminal 1)).prod
  let d := denominators n
  change h.Coprime (2*E) ∧ (y+1).gcd (2*E)=(y+1)/h ∧ previous E y=h
  obtain ⟨src,hdiv,qm⟩ := link_data 1 xs (PathQuotientBudget.start (chains _ path)) edge
  have origin : h=1 ∨ h∈d := src.imp_right (fun m =>
    perm.mem_iff.mpr (List.mem_flatten.mpr ⟨xs,path,m⟩))
  have quota : (y+1)/h ∣ 2*E := by
    rw [show 2*E=(paths.map (fun p => (quotients 1 p).prod)).prod from
      (physical_budget hn paths perm chains).symm]
    exact (List.dvd_prod qm).trans (List.dvd_prod (List.mem_map.mpr ⟨xs,path,rfl⟩))
  have inpath : h∣inputs 1 xs :=
    List.dvd_prod (List.mem_map.mpr ⟨(h,y),edge,rfl⟩)
  have gross := Nat.mul_dvd_mul (inpath.trans
    (List.dvd_prod (List.mem_map.mpr ⟨xs,path,rfl⟩) : inputs 1 xs ∣ (paths.map (inputs 1)).prod)) (dvd_refl E)
  change h*E∣(paths.map (inputs 1)).prod*(paths.map (terminal 1)).prod at gross
  rw [cover_input_mass,←perm.prod_eq] at gross
  obtain ⟨_,_,large,cop,_,_⟩ := inventory hn
  have cp : h.Coprime E := by
    rcases origin with rfl|hmem
    · exact Nat.coprime_one_left _
    have hperm := List.perm_cons_erase hmem
    have disjoint := (List.pairwise_cons.mp ((hperm.pairwise_iff (fun hh => Nat.Coprime.symm hh)).mp cop)).1
    have coprest := Nat.coprime_list_prod_right_iff.mpr disjoint
    rw [hperm.prod_eq,List.prod_cons] at gross
    exact coprest.coprime_dvd_right (Nat.dvd_of_mul_dvd_mul_left (by have := large h hmem; omega) gross)
  have b_end := (sharp_binary hn big paths perm chains).1
  have two := PhysicalSourceFlow.dyadic hn big
  have twoE : 2∣E := (dvd_pow_self 2 (Nat.prime_two.factorization_pos_of_dvd hn.2.ne' two).ne').trans
    (List.dvd_prod b_end)
  have cp' := (cp.coprime_dvd_right twoE).mul_right cp
  have mprod := Nat.mul_div_cancel' hdiv
  have gcd := Nat.gcd_mul_of_coprime_of_dvd cp' quota
  rw [mprod] at gcd
  have mpos : 0<(y+1)/h := Nat.pos_of_ne_zero (fun z => by rw [z,mul_zero] at mprod; omega)
  refine ⟨cp',gcd,?_⟩
  rw [previous,gcd]
  exact Nat.div_eq_of_eq_mul_left mpos mprod.symm

private theorem terminal_append (prev : ℕ) (xs : List ℕ) (x : ℕ) :
    terminal prev (xs++[x]) = x := by
  induction xs generalizing prev with
  | nil => rfl
  | cons y ys ih => exact ih y

private theorem links_append (prev : ℕ) (xs : List ℕ) (x : ℕ) :
    links prev (xs++[x])=links prev xs++[(terminal prev xs,x)] := by
  induction xs generalizing prev with
  | nil => rfl
  | cons y ys ih => simpa [links,terminal] using congrArg ((prev,y)::·) (ih y)

def Follows (f : ℕ → ℕ) (xs : List ℕ) : Prop :=
  ∀ h y, (h,y)∈links 1 xs → f y=h

private theorem follows_append (f : ℕ → ℕ) (xs : List ℕ) (x : ℕ) :
    Follows f (xs++[x]) ↔ Follows f xs ∧ f x=terminal 1 xs := by
  simp only [Follows,links_append,List.mem_append,List.mem_singleton]
  constructor
  · intro all
    exact ⟨fun h y m => all _ _ (Or.inl m),all _ _ (Or.inr rfl)⟩
  · rintro ⟨before,last⟩ h y (m|eq)
    · exact before _ _ m
    · cases eq; exact last

/-- An endpoint determines a path of unrestricted length, since the initial
sentinel 1 never occurs as a vertex. -/
theorem path_unique {f : ℕ → ℕ} (xs ys : List ℕ) (sx : Follows f xs) (sy : Follows f ys)
    (nx : 1∉xs) (ny : 1∉ys) (same : terminal 1 xs=terminal 1 ys) : xs=ys := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil =>
    cases ys using List.reverseRecOn with
    | nil => rfl
    | append_singleton ys y =>
      rw [terminal_append] at same
      change 1=y at same
      simp [←same] at ny
  | append_singleton xs x ih =>
    rw [terminal_append] at same
    obtain ⟨px,lastx⟩ := (follows_append f xs x).mp sx
    cases ys using List.reverseRecOn with
    | nil =>
      change x=1 at same
      simp [same] at nx
    | append_singleton ys y =>
      rw [terminal_append] at same
      subst y
      obtain ⟨py,lasty⟩ := (follows_append f ys x).mp sy
      have eq := ih ys px py (fun h => nx (by simp [h])) (fun h => ny (by simp [h]))
        (lastx.symm.trans lasty)
      rw [eq]

theorem physical_follows {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (big : 3<(denominators n).length) (paths : List (List ℕ))
    (perm : (denominators n).Perm paths.flatten) (chains : ∀ xs∈paths, xs.IsChain Edge)
    {xs : List ℕ} (mem : xs∈paths) :
    Follows (previous (paths.map (terminal 1)).prod) xs ∧ 1∉xs := by
  refine ⟨fun h y link => (inverse_edge hn big paths perm chains mem link).2.2,?_⟩
  intro one
  have good := (inventory hn).2.2.1 1
    (perm.mem_iff.mpr (List.mem_flatten.mpr ⟨xs,mem,one⟩))
  omega

end PathReconstruction

/- Finite reconstruction of every path and of n from the unordered terminal values. -/
namespace PathReconstruction
open ChainCover PathQuotientBudget PhysicalPrimePowerInventory

def backwards (f : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel+1, t => if t=1 then [] else backwards f fuel (f t) ++ [t]

private theorem read_path (f : ℕ → ℕ) (xs : List ℕ) (chain : Follows f xs)
    (no_one : 1∉xs) (fuel : ℕ) (enough : xs.length≤fuel) :
    backwards f fuel (terminal 1 xs)=xs := by
  induction xs using List.reverseRecOn generalizing fuel with
  | nil => cases fuel <;> simp [terminal,backwards]
  | append_singleton xs x ih =>
    have nx : x≠1 := fun eq => no_one (by simp [eq])
    obtain ⟨earlier,last⟩ := (PathReconstruction.follows_append f xs x).mp chain
    cases fuel with
    | zero => simp at enough
    | succ d =>
      rw [PathReconstruction.terminal_append,backwards,if_neg nx,last]
      have len : xs.length ≤ d := by simpa using enough
      rw [ih earlier (fun h => no_one (by simp [h])) d len]

private def rank (t : ℕ) := if Even t then t+2 else t

private theorem path_rank (xs : List ℕ)
    (inc : ∀ h y, (h,y)∈links 1 xs → rank h < rank y) :
    xs.length + rank 1 ≤ rank (terminal 1 xs) := by
  induction xs using List.reverseRecOn with
  | nil => simp [terminal]
  | append_singleton xs x ih =>
    have lc := inc (terminal 1 xs) x (by simp [PathReconstruction.links_append])
    have earlier := ih (fun h y mem => inc h y (by simp [PathReconstruction.links_append,mem]))
    rw [PathReconstruction.terminal_append]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

/-- The fuel is fixed by the terminal itself and is independent of n. -/
def decode (E t : ℕ) : List ℕ := backwards (previous E) (t+2) t

theorem decode_path {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (big : 3<(denominators n).length) (paths : List (List ℕ))
    (perm : (denominators n).Perm paths.flatten) (chains : ∀ xs∈paths, xs.IsChain Edge)
    {xs : List ℕ} (path : xs∈paths) :
    decode (paths.map (terminal 1)).prod (terminal 1 xs)=xs := by
  obtain ⟨follow,positive⟩ := physical_follows hn big paths perm chains path
  apply read_path _ _ follow positive
  have inc (h y : ℕ) (edge : (h,y)∈links 1 xs) : rank h < rank y := by
    have cp := (inverse_edge hn big paths perm chains path edge).1
    have odd := Nat.coprime_two_right.mp (cp.coprime_dvd_right (dvd_mul_right 2 _))
    have dvd := (PathReconstruction.link_data 1 xs (PathQuotientBudget.start (chains xs path)) edge).2.1
    have member (prev : ℕ) (p : List ℕ) (e : (h,y)∈links prev p) : y∈p := by
      induction p generalizing prev with
      | nil => simp [links] at e
      | cons z zs ih =>
        rcases List.mem_cons.mp e with eq|m
        · cases eq; simp
        · exact List.mem_cons_of_mem _ (ih z m)
    have large := (inventory hn).2.2.1 y
      (perm.mem_iff.mpr (List.mem_flatten.mpr ⟨xs,path,member 1 xs edge⟩))
    have hnodd : ¬Even h := Nat.not_even_iff_odd.mpr odd
    rw [rank,if_neg hnodd,rank]
    split_ifs with ey
    · have := Nat.le_of_dvd (by omega : 0<y+1) dvd
      omega
    · exact TwoPathPhysicalGraph.odd_edge_increases large odd (Nat.not_even_iff_odd.mp ey) dvd
  have bound := path_rank xs inc
  have last : rank (terminal 1 xs) ≤ terminal 1 xs+2 := by
    simp only [rank]; split <;> omega
  omega

theorem decode_cover {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (big : 3<(denominators n).length) (paths : List (List ℕ))
    (perm : (denominators n).Perm paths.flatten) (chains : ∀ xs∈paths, xs.IsChain Edge) :
    let ends := paths.map (terminal 1)
    ends.map (decode ends.prod) = paths ∧ (ends.map (decode ends.prod)).flatten.prod=n := by
  let ends := paths.map (terminal 1)
  have eq : ends.map (decode ends.prod) = paths := by
    change (paths.map (terminal 1)).map (decode ends.prod)=paths
    rw [List.map_map]
    simpa using (List.map_congr_left (g:=id)
      (fun xs m => decode_path hn big paths perm chains m) :
        paths.map (decode ends.prod ∘ terminal 1)=paths.map id)
  exact ⟨eq, by rw [eq,←perm.prod_eq]; exact (inventory hn).2.2.2.2.2⟩

theorem same_terminals {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : Erdos1052.IsUnitaryPerfect m) (bn : 3<(denominators n).length)
    (bm : 3<(denominators m).length) (ps qs : List (List ℕ))
    (pn : (denominators n).Perm ps.flatten) (pm : (denominators m).Perm qs.flatten)
    (pc : ∀ p∈ps, p.IsChain Edge) (qc : ∀ q∈qs, q.IsChain Edge)
    (equalEnds : (ps.map (terminal 1)).Perm (qs.map (terminal 1))) :
    ps.Perm qs ∧ n=m := by
  obtain ⟨left, _⟩ := decode_cover hn bn ps pn pc
  obtain ⟨right, _⟩ := decode_cover hm bm qs pm qc
  have lift := equalEnds.map (decode (ps.map (terminal 1)).prod)
  rw [left,equalEnds.prod_eq,right] at lift
  refine ⟨lift,?_⟩
  calc
    n = (denominators n).prod := (inventory hn).2.2.2.2.2.symm
    _ = ps.flatten.prod := pn.prod_eq
    _ = qs.flatten.prod := lift.flatten.prod_eq
    _ = (denominators m).prod := pm.prod_eq.symm
    _ = m := (inventory hm).2.2.2.2.2

end PathReconstruction

/- The binary length of an endpoint bounds the length of its entire path. -/

namespace PathReconstruction
open ChainCover PathQuotientBudget PhysicalPrimePowerInventory

private def size (t : ℕ) := if Even t then 2*t else max 1 (t-1)

private theorem edge_double {h y : ℕ} (odd : Odd h) (large : 2≤y) (dv : h∣y+1) :
    2*size h ≤ size y := by
  rw [size,if_neg (Nat.not_even_iff_odd.mpr odd),size]
  split_ifs with ey
  · have := Nat.le_of_dvd (by omega : 0<y+1) dv
    omega
  · have yo := Nat.not_even_iff_odd.mp ey
    have lt := TwoPathPhysicalGraph.odd_edge_increases large odd yo dv
    obtain ⟨k,hk⟩ := dv
    have kk : 2≤k := by
      by_contra! small
      rcases (by omega : k=0 ∨ k=1) with rfl|rfl
      · rw [Nat.mul_zero] at hk; omega
      · rw [Nat.mul_one] at hk; omega
    have := Nat.mul_le_mul_left h kk
    have := Nat.odd_iff.mp yo
    omega

private theorem double_length (xs : List ℕ)
    (growth : ∀ h y, (h,y)∈links 1 xs → 2*size h ≤ size y) :
    2^xs.length ≤ size (terminal 1 xs) := by
  induction xs using List.reverseRecOn with
  | nil => decide
  | append_singleton xs x ih =>
    have now := growth (terminal 1 xs) x (by simp [PathReconstruction.links_append])
    have prev := ih (fun h y e => growth h y (by simp [PathReconstruction.links_append,e]))
    simpa [PathReconstruction.terminal_append,pow_succ,Nat.mul_comm] using
      (Nat.mul_le_mul_left 2 prev).trans now

theorem binary_length {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (big : 3<(denominators n).length) (paths : List (List ℕ))
    (perm : (denominators n).Perm paths.flatten) (chains : ∀ xs∈paths, xs.IsChain Edge)
    {xs : List ℕ} (path : xs∈paths) :
    xs.length≤(2*terminal 1 xs).log2 := by
  have top := double_length xs (fun h y edge => by
    have cp := (inverse_edge hn big paths perm chains path edge).1
    have odd := Nat.coprime_two_right.mp (cp.coprime_dvd_right (dvd_mul_right 2 _))
    have dv := (PathReconstruction.link_data 1 xs (PathQuotientBudget.start (chains xs path)) edge).2.1
    have target (a : ℕ) (us : List ℕ) (e : (h,y)∈links a us) : y∈us := by
      induction us generalizing a with
      | nil => simp [links] at e
      | cons z zs ih =>
        rcases List.mem_cons.mp e with eq|m
        · cases eq; simp
        · exact List.mem_cons_of_mem _ (ih z m)
    have large := (inventory hn).2.2.1 y
      (perm.mem_iff.mpr (List.mem_flatten.mpr ⟨xs,path,target 1 xs edge⟩))
    exact edge_double odd large dv)
  have bound (t : ℕ) : size t≤2*t := by
    rw [size]; split_ifs with even
    · exact le_rfl
    · have := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp even)
      omega
  have cap := top.trans (bound _)
  exact (Nat.le_log2 (by have := Nat.two_pow_pos xs.length; omega)).mpr cap

theorem decode_in_binary_length {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (big : 3<(denominators n).length) (paths : List (List ℕ))
    (perm : (denominators n).Perm paths.flatten) (chains : ∀ xs∈paths, xs.IsChain Edge)
    {xs : List ℕ} (path : xs∈paths) :
    let t := terminal 1 xs
    backwards (previous (paths.map (terminal 1)).prod) (2*t).log2 t=xs := by
  obtain ⟨follows,one⟩ := physical_follows hn big paths perm chains path
  exact PathReconstruction.read_path _ _ follows one _ (binary_length hn big paths perm chains path)

end PathReconstruction

/- Recover predecessors from the set of terminal prime bases. -/

namespace PathReconstruction
open ChainCover PathQuotientBudget PhysicalPrimePowerInventory

/-- Remove every power of each prime in S. Only membership in S matters. -/
def strip (S : Finset ℕ) (t : ℕ) : ℕ :=
  ∏ p ∈ t.primeFactors.filter (· ∉ S), p ^ t.factorization p

theorem strip_product {h m D : ℕ} (hp : h ≠ 0) (mp : m ≠ 0) (dp : D ≠ 0)
    (cp : h.Coprime D) (dv : m ∣ D) :
    strip D.primeFactors (h*m) = h := by
  have disjoint (p : ℕ) (pm : p∈h.primeFactors) : ¬p∣D :=
    (Nat.prime_of_mem_primeFactors pm).coprime_iff_not_dvd.mp
      (cp.coprime_dvd_left (Nat.dvd_of_mem_primeFactors pm))
  have support : (h*m).primeFactors.filter (·∉D.primeFactors)=h.primeFactors := by
    ext p
    rw [Nat.primeFactors_mul hp mp,Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨mbr,avoid⟩
      rcases mbr with yes|other
      · exact yes
      · exact False.elim (avoid (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors other,
          (Nat.dvd_of_mem_primeFactors other).trans dv,dp⟩))
    · intro yes
      exact ⟨Or.inl yes,fun bad => disjoint p yes (Nat.dvd_of_mem_primeFactors bad)⟩
  rw [strip,support]
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hp).symm
  apply Finset.prod_congr rfl
  intro p pm
  have avoid : ¬p∣m := fun pd => disjoint p pm (pd.trans dv)
  rw [Nat.factorization_mul hp mp,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd avoid,add_zero]

theorem strip_edge {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (big : 3<(denominators n).length) (paths : List (List ℕ))
    (perm : (denominators n).Perm paths.flatten) (chains : ∀ xs∈paths, xs.IsChain Edge)
    {xs : List ℕ} (path : xs∈paths) {h y : ℕ} (edge : (h,y)∈links 1 xs) :
    strip (2*(paths.map (terminal 1)).prod).primeFactors (y+1) = h := by
  let D := 2*(paths.map (terminal 1)).prod
  obtain ⟨cop,gcd,_⟩ := inverse_edge hn big paths perm chains path edge
  have dv := (PathReconstruction.link_data 1 xs (PathQuotientBudget.start (chains _ path)) edge).2.1
  have mass := Nat.mul_div_cancel' dv
  have positive : h*((y+1)/h)≠0 := by omega
  have total := PathReconstruction.cover_input_mass paths
  rw [←perm.prod_eq,(inventory hn).2.2.2.2.2] at total
  have dp : D≠0 := Nat.mul_ne_zero (by decide) (fun z => by
    rw [z,mul_zero] at total; exact hn.2.ne' total.symm)
  have quota : (y+1)/h ∣ D := by rw [←gcd]; exact Nat.gcd_dvd_right _ _
  change strip D.primeFactors (y+1)=h
  have result := strip_product (left_ne_zero_of_mul positive) (right_ne_zero_of_mul positive) dp cop quota
  rwa [mass] at result

end PathReconstruction

/- Kernel certificates for the unrestricted two-path remainder after decoding the dyadic path. -/
namespace TerminalTriple
open PathReconstruction

def binaryPath (S : Finset ℕ) (a : ℕ) : List ℕ :=
  backwards (fun y => strip S (y+1)) (a+1) (2^a)

def accepts (p : List ℕ) : Bool :=
  if p.Pairwise Nat.Coprime then
    TwoPathClassification.check 6 0 0 1 (p.map (·+1)).prod p.prod
  else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table35 : ∀ a : Fin 15, 0<a.val → accepts (binaryPath {2,3,5} a)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table1113 : ∀ a : Fin 8, 0<a.val → accepts (binaryPath {2,11,13} a)=true := by
  decide +kernel

end TerminalTriple

/- Apply a binary-prefix certificate to the two remaining paths of an actual cover. -/
namespace TerminalTriple
open PathReconstruction ChainCover PathQuotientBudget PhysicalPrimePowerInventory UnorderedChain

def Covers (S : Finset ℕ) (a n : ℕ) : Prop :=
  ∃ b u v : List ℕ, (denominators n).Perm (b++(u++v)) ∧
    b.IsChain Edge ∧ u.IsChain Edge ∧ v.IsChain Edge ∧ terminal 1 b=2^a ∧
    (2*([b,u,v].map (terminal 1)).prod).primeFactors=S

private theorem odd_path {xs : List ℕ} (chain : xs.IsChain Edge)
    (large : ∀ z∈xs,2≤z) (odd : ∀ z∈xs, Odd z) : xs.Pairwise (·<·) := by
  apply List.isChain_iff_pairwise.mp
  induction xs with
  | nil => simp
  | cons y ys ih =>
    cases ys with
    | nil => simp
    | cons z zs =>
      apply List.isChain_cons_cons.mpr
      exact ⟨TwoPathPhysicalGraph.odd_edge_increases (large _ (by simp))
        (odd _ (by simp)) (odd _ (by simp)) (List.isChain_cons_cons.mp chain).1,
        ih chain.tail (fun k m=>large k (List.mem_cons_of_mem _ m))
          (fun k m=>odd k (List.mem_cons_of_mem _ m))⟩

theorem of_prefix {S : Finset ℕ} {a n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ap : 0<a) (cover : Covers S a n) (table : accepts (binaryPath S a)=true) :
    n=6 ∨ n=60 ∨ n=90 ∨ n=87360 := by
  obtain ⟨b,u,v,perm,bp,up,vp,be,fs⟩ := cover
  obtain ⟨_,pp,large,cop,euler,product⟩ := inventory hn
  let data : Data (denominators n) := ⟨pp,large,cop,euler⟩
  by_cases big : 3<(denominators n).length
  · have eqp : (denominators n).Perm [b,u,v].flatten := by simpa using perm
    have edges : ∀ p∈[b,u,v],p.IsChain Edge := by simpa using And.intro bp (And.intro up vp)
    have mem : b∈[b,u,v] := by simp
    have follow : Follows (fun y => strip S (y+1)) b := by
      intro h y e
      rw [←fs]
      exact strip_edge hn big [b,u,v] eqp edges mem e
    have len := binary_length hn big _ eqp edges mem
    rw [be,←pow_succ',Nat.log2_two_pow] at len
    have recov := PathReconstruction.read_path _ _ follow
      (physical_follows hn big _ eqp edges mem).2 _ len
    rw [be] at recov
    change binaryPath S a=b at recov
    rw [recov] at table
    have raw := data.perm perm
    rw [accepts,if_pos (List.pairwise_append.mp raw.cop).1] at table
    have memB := PathQuotientBudget.terminal_mem 1 b
    rw [be] at memB
    have even : 2∣2^a := dvd_pow_self 2 ap.ne'
    have bm : 2^a∈b := memB.resolve_left (by have := Nat.one_lt_two_pow ap.ne'; omega)
    have split := List.pairwise_append.mp raw.cop
    have occ (z : ℕ) (m : z∈u++v) : Odd z :=
      Nat.coprime_two_left.mp ((split.2.2 (2^a) bm z m).coprime_dvd_left even)
    have lr (z : ℕ) (m : z∈u++v) : 2≤z := raw.large _ (List.mem_append_right _ m)
    have uo := odd_path up (fun z m=>lr z (List.mem_append_left _ m))
      (fun z m=>occ z (List.mem_append_left _ m))
    have vo := odd_path vp (fun z m=>lr z (List.mem_append_right _ m))
      (fun z m=>occ z (List.mem_append_right _ m))
    let ys := sorting (u++v)
    have sortp : ys.Perm (u++v) := sorted_perm _
    have ord : ys.Pairwise (·<·) := by
      have le : ys.Pairwise (·≤·) := List.pairwise_mergeSort' _ _
      have nd := sortp.nodup_iff.mpr (List.nodup_append.mp raw.nodup).2.1
      exact (le.and nd).imp (fun ⟨l,c⟩ => lt_of_le_of_ne l c)
    have fit := TwoPathPhysical.of_paths ys u v sortp ord uo vo up vp
    have db := raw.perm (List.Perm.append_left b sortp.symm)
    have ly (y : ℕ) (m : y∈ys) := db.large y (List.mem_append_right _ m)
    have nz : ys.prod≠0 := List.prod_ne_zero (by intro z; have := ly 0 z; omega)
    have num : 0<(b.map (·+1)).prod := List.prod_pos (fun y m => by
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp m; omega)
    have bal : (((b.map (·+1)).prod:ℕ):ℚ)*mass ys=2*(b.prod:ℚ) := by
      apply mul_right_cancel₀ (show (ys.prod:ℚ)≠0 by exact_mod_cast nz)
      rw [mul_assoc,ChainCover.mass_scaled ys ly]
      have e := db.perfect
      simp only [List.map_append,List.prod_append] at e
      exact_mod_cast (e.trans (Nat.mul_assoc 2 _ _).symm)
    have pr := List.pairwise_append.mp db.cop
    have ch := TwoPathClassification.sound 6 0 0 1 _ _ ys table num bal fit ord ly
      (fun y m => by have := ly y m; omega) (fun y m=>db.power y (List.mem_append_right _ m))
      pr.2.1 (fun y m => Nat.coprime_list_prod_left_iff.mpr (fun x hx=>pr.2.2 x hx y m))
    have eq : b.prod*ys.prod=n := by
      rw [←List.prod_append]
      exact (perm.trans (List.Perm.append_left b sortp.symm)).prod_eq.symm.trans product
    simpa [TwoPathClassification.answers,eq,or_assoc] using ch
  · have known := tiny data (by omega)
    rw [product] at known
    tauto

end TerminalTriple

/- Two exact small-terminal classifications, with every remaining path length unrestricted. -/
namespace TerminalTriple
open PathReconstruction PathQuotientBudget PhysicalPrimePowerInventory

private theorem pool_dvd {S : Finset ℕ} {a n p : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h : Covers S a n) (mem : p∈S) : p∣2*n := by
  obtain ⟨b,u,v,perm,_,_,_,_,sym⟩ := h
  rw [←sym] at mem
  have ed := Nat.dvd_of_mem_primeFactors mem
  have all := PathReconstruction.cover_input_mass [b,u,v]
  have perm' : (denominators n).Perm [b,u,v].flatten := by simpa using perm
  rw [←perm'.prod_eq,(inventory hn).2.2.2.2.2] at all
  exact ed.trans (Nat.mul_dvd_mul_left 2 (dvd_of_mul_left_dvd (dvd_of_eq all)))

theorem eleven_thirteen {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (lo : 0<a) (hi : a≤7) : ¬Covers {2,11,13} a n := by
  intro cover
  have bad := pool_dvd hn cover (by decide : 11∈({2,11,13}:Finset ℕ))
  have exactN := of_prefix hn lo cover (table1113 ⟨a,by omega⟩ lo)
  rcases exactN with rfl|rfl|rfl|rfl <;> norm_num at bad

theorem three_five (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ ∃ a, 0<a ∧ a≤14 ∧ Covers {2,3,5} a n) ↔
      n∈({60,90,87360}:Finset ℕ) := by
  constructor
  · rintro ⟨hn,a,lo,hi,cover⟩
    have dv := pool_dvd hn cover (by decide : 5∈({2,3,5}:Finset ℕ))
    rcases of_prefix hn lo cover (table35 ⟨a,by omega⟩ lo) with rfl|rfl|rfl|rfl
    · norm_num at dv
    all_goals decide
  · simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl|rfl)
    · have den : denominators 60=[3,4,5] := by apply PhysicalPrimePowerInventory.eval_sorted <;> decide +kernel
      refine ⟨Erdos1052.isUnitaryPerfect_60,2,by decide,by decide,[4],[3],[5],?_⟩
      rw [den]; decide +kernel
    · have den : denominators 90=[2,5,9] := by apply PhysicalPrimePowerInventory.eval_sorted <;> decide +kernel
      refine ⟨Erdos1052.isUnitaryPerfect_90,1,by decide,by decide,[2],[9],[5],?_⟩
      rw [den]; decide +kernel
    · have den : denominators 87360=[3,5,7,13,64] := by apply PhysicalPrimePowerInventory.eval_sorted <;> decide +kernel
      have hn := (TwoPathPhysical.members 87360 (by decide)).1
      refine ⟨hn,6,by decide,by decide,[7,13,64],[3],[5],?_⟩
      rw [den]; decide +kernel

end TerminalTriple

/- A three-path cover specified only by the unordered prime bases of its terminals. -/
namespace TerminalTriple
open PathReconstruction PathQuotientBudget PhysicalPrimePowerInventory ChainCover UnorderedChain

def HasPool (S : Finset ℕ) (n : ℕ) : Prop :=
  ∃ ps : List (List ℕ), ps.length=3 ∧ (denominators n).Perm ps.flatten ∧
    (∀ p∈ps,p.IsChain Edge) ∧ (ps.map (terminal 1)).prod.primeFactors=S

private theorem small_results {S : Finset ℕ} {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (small : (denominators n).length≤3) (pool : HasPool S n) :
    (n=6 ∨ n=60 ∨ n=90) ∧ ∀ p∈S, p∣n := by
  obtain ⟨_,pp,large,cop,euler,product⟩ := inventory hn
  have known := tiny (show Data _ from ⟨pp,large,cop,euler⟩) small
  rw [product] at known
  obtain ⟨ps,_,perm,_,eq⟩ := pool
  have mass := PathReconstruction.cover_input_mass ps
  rw [←perm.prod_eq,product] at mass
  refine ⟨known,?_⟩
  intro p pm
  rw [←eq] at pm
  exact (Nat.dvd_of_mem_primeFactors pm).trans (dvd_of_mul_left_dvd (dvd_of_eq mass))

private theorem orient {S : Finset ℕ} {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (big : 3<(denominators n).length) (positive : 0<n.factorization 2)
    (pool : HasPool S n) : Covers S (n.factorization 2) n := by
  obtain ⟨ps,len,perm,chains,eq⟩ := pool
  have endmem := (sharp_binary hn big ps perm chains).1
  obtain ⟨b,bmem,last⟩ := List.mem_map.mp endmem
  have move := List.perm_cons_erase bmem
  have restlen := move.length_eq
  rw [len] at restlen
  generalize re : ps.erase b = rest at move restlen
  obtain _|⟨u,rest⟩ := rest
  · simp at restlen
  obtain _|⟨v,rest⟩ := rest
  · simp at restlen
  have nil : rest=[] := by
    apply List.length_eq_zero_iff.mp
    simp only [List.length_cons] at restlen
    omega
  subst rest
  have ends := (move.map (terminal 1)).prod_eq
  have eqD : (2*([b,u,v].map (terminal 1)).prod).primeFactors=S := by
    rw [←ends,←eq]
    let e := (ps.map (terminal 1)).prod
    have ep : e≠0 := by
      have mass := PathReconstruction.cover_input_mass ps
      rw [←perm.prod_eq,(inventory hn).2.2.2.2.2] at mass
      exact fun z=>hn.2.ne' (by dsimp [e] at z; rw [z,mul_zero] at mass; exact mass.symm)
    have two : 2∣e := (dvd_pow_self 2 positive.ne').trans (List.dvd_prod endmem)
    change (2*e).primeFactors=e.primeFactors
    rw [Nat.primeFactors_mul (by decide) ep,show (2:ℕ).primeFactors={2} by decide +kernel]
    apply Finset.union_eq_right.mpr
    exact Finset.singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,ep⟩)
  refine ⟨b,u,v,?_,chains b bmem,chains u (move.mem_iff.mpr (by simp)),
    chains v (move.mem_iff.mpr (by simp)),last,eqD⟩
  simpa using perm.trans move.flatten

theorem no_1113 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (lo : 0<n.factorization 2) (hi : n.factorization 2≤7) : ¬HasPool {2,11,13} n := by
  intro h
  by_cases big : 3<(denominators n).length
  · exact eleven_thirteen hn lo hi (orient hn big lo h)
  obtain ⟨known,support⟩ := small_results hn (by omega) h
  have dv := support 11 (by decide)
  rcases known with rfl|rfl|rfl <;> norm_num at dv

theorem pool35_iff (n : ℕ) : (Erdos1052.IsUnitaryPerfect n ∧ 0<n.factorization 2 ∧
    n.factorization 2≤14 ∧ HasPool {2,3,5} n) ↔ n∈({60,90,87360}:Finset ℕ) := by
  constructor
  · rintro ⟨hn,lo,hi,cover⟩
    by_cases big : 3<(denominators n).length
    · exact (three_five n).mp ⟨hn,_,lo,hi,orient hn big lo cover⟩
    obtain ⟨known,support⟩ := small_results hn (by omega) cover
    have dv := support 5 (by decide)
    rcases known with rfl|rfl|rfl
    · norm_num at dv
    all_goals decide
  · intro h
    obtain ⟨hn,a,apos,_,b,u,v,perm,bp,up,vp,last,ss⟩ := (three_five n).mpr h
    have bounds : 0<n.factorization 2 ∧ n.factorization 2≤14 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl <;> decide +kernel
    refine ⟨hn,bounds.1,bounds.2,[b,u,v],rfl,by simpa using perm,?_,?_⟩
    · simpa using And.intro bp (And.intro up vp)
    · rw [←ss]
      let e := ([b,u,v].map (terminal 1)).prod
      change e.primeFactors=(2*e).primeFactors
      have ed : 2∣e := (dvd_pow_self 2 apos.ne').trans (List.dvd_prod
        (List.mem_map.mpr ⟨b,(by simp : b∈[b,u,v]),last⟩))
      have nz : e≠0 := by
        rintro zero
        have twice : 2*e=0 := by rw [zero,mul_zero]
        change (2*e).primeFactors=_ at ss
        rw [twice] at ss
        have bad : (0:ℕ).primeFactors≠{2,3,5} := by decide +kernel
        exact bad ss
      rw [Nat.primeFactors_mul (by decide) nz,show (2:ℕ).primeFactors={2} by decide +kernel]
      apply (Finset.union_eq_right.mpr _).symm
      exact Finset.singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,ed,nz⟩)

end TerminalTriple

/- Closure under taking the part of a successor numerator outside its terminal primes. -/
namespace TerminalTriple
open PathReconstruction PathQuotientBudget PhysicalPrimePowerInventory ChainCover

private theorem incoming (t : ℕ) (xs : List ℕ) {y : ℕ} (mem : y∈xs) :
    ∃ h, (h,y)∈links t xs := by
  induction xs generalizing t with
  | nil => simp at mem
  | cons z zs ih =>
    rcases List.mem_cons.mp mem with rfl|left
    · exact ⟨t,by simp [links]⟩
    obtain ⟨h,edge⟩ := ih z left
    exact ⟨h,List.mem_cons_of_mem _ edge⟩

theorem strip_closed {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (big : 3<(denominators n).length) (pool : HasPool S n) {y : ℕ}
    (member : y∈denominators n) :
    strip S (y+1)=1 ∨ (strip S (y+1)∈denominators n ∧ IsPrimePow (strip S (y+1))) := by
  have two := PhysicalSourceFlow.dyadic hn big
  have pos := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' two
  obtain ⟨b,u,v,perm,bp,up,vp,_,support⟩ := TerminalTriple.orient hn big pos pool
  have perm' : (denominators n).Perm [b,u,v].flatten := by simpa using perm
  have paths : ∀ xs∈[b,u,v],xs.IsChain Edge := by simpa using And.intro bp (And.intro up vp)
  obtain ⟨xs,xm,ym⟩ := List.mem_flatten.mp (perm'.mem_iff.mp member)
  obtain ⟨h,edge⟩ := incoming 1 xs ym
  have eq := strip_edge hn big _ perm' paths xm edge
  rw [support] at eq
  rw [eq]
  rcases (PathReconstruction.link_data 1 xs (PathQuotientBudget.start (paths xs xm)) edge).1 with one|old
  · exact Or.inl one
  have mem := perm'.mem_iff.mpr (List.mem_flatten.mpr ⟨xs,xm,old⟩)
  exact Or.inr ⟨mem,(inventory hn).2.1 h mem⟩

theorem binary_member {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (big : 3<(denominators n).length) : 0<n.factorization 2 ∧ 2^n.factorization 2∈denominators n := by
  have two := PhysicalSourceFlow.dyadic hn big
  refine ⟨Nat.prime_two.factorization_pos_of_dvd hn.2.ne' two,?_⟩
  simp [denominators]
  exact ⟨2,⟨Nat.prime_two,two,hn.2.ne'⟩,rfl⟩

end TerminalTriple

/- Consecutive odd prime powers and powers of two at the source of a supplier path. -/

namespace SingleSourcePowers

private theorem odd_divisor {d a : ℕ} (odd : Odd d) (hd : d∣2^a) : d=1 :=
  (odd.coprime_two_right.pow_right a).eq_one_of_dvd hd

private theorem odd_power_factor (v k : ℕ) :
    (∃ s : ℕ, (2*v+1)^(2*k+1)+1=(2*v+2)*(2*s+1)) ∧
    (∃ s : ℕ, (2*v+1)^(2*k+1)=2*v*(2*s+1)+1) := by
  induction k with
  | zero => exact ⟨⟨0,by ring⟩,⟨0,by ring⟩⟩
  | succ k ih =>
    obtain ⟨⟨s,pos⟩,⟨t,neg⟩⟩ := ih
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add]
    constructor
    · refine ⟨s+v*(2*v+1)^(2*k+1),?_⟩
      linear_combination pos
    · refine ⟨t+(v+1)*(2*v+1)^(2*k+1),?_⟩
      linear_combination neg

theorem plus {p b a : ℕ} (pr : p.Prime) (odd : Odd p) (bpos : 0<b)
    (eq : p^b+1=2^a) : b=1 := by
  obtain ⟨v,hv⟩ := odd
  rcases Nat.even_or_odd b with ⟨k,hk⟩|⟨k,hk⟩
  · have ap : 2≤a := by
      by_contra! sm
      have base := one_lt_pow₀ pr.one_lt bpos.ne'
      interval_cases a <;> norm_num at eq <;> omega
    have four : 4∣2^a := pow_dvd_pow 2 ap
    have pk : Odd (p^k) := (show Odd p from ⟨v,hv⟩).pow
    obtain ⟨z,hz⟩ := pk
    rw [hk,pow_add,hz] at eq
    have no : ¬4∣(2*z+1)*(2*z+1)+1 := by
      intro bad
      have h : (2*z+1)*(2*z+1)+1=4*(z*z+z)+2 := by ring
      omega
    exact False.elim (no (eq ▸ four))
  · have fac := (odd_power_factor v k).1
    obtain ⟨s,hs⟩ := fac
    have ev : p^b+1=(p+1)*(2*s+1) := by simpa [hv,hk,show 2*v+1+1=2*v+2 by omega] using hs
    have dvd : 2*s+1∣2^a := eq ▸ ev ▸ dvd_mul_left _ _
    have one := odd_divisor (show Odd (2*s+1) from ⟨s,rfl⟩) dvd
    rw [one,Nat.mul_one] at ev
    exact (Nat.pow_right_injective pr.one_lt) (show p^b=p^1 by simp; omega)

theorem minus {p j a : ℕ} (pr : p.Prime) (odd : Odd p) (jp : 0<j) (ep : 0<a)
    (eq : 2^a+1=p^j) :
    (j=1 ∧ ∃ t : ℕ, a=2^t ∧ p=2^a+1) ∨ (p=3 ∧ j=2 ∧ a=3) := by
  obtain ⟨v,hv⟩ := odd
  rcases Nat.even_or_odd j with ⟨k,hk⟩|⟨k,hk⟩
  · have pk : Odd (p^k) := (show Odd p from ⟨v,hv⟩).pow
    obtain ⟨z,hz⟩ := pk
    rw [hk,pow_add,hz] at eq
    have val : 2^a=4*z*(z+1) := by nlinarith only [eq]
    have zd : z∣2^a := by rw [val]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have sd : z+1∣2^a := by rw [val]; exact dvd_mul_left _ _
    have zpos : 0<z := by by_contra! no; have := Nat.two_pow_pos a; rw [show z=0 by omega] at val; omega
    have z1 : z=1 := by
      by_cases zo : Odd z
      · exact odd_divisor zo zd
      · have so : Odd (z+1) := Nat.odd_iff.mpr (by have := Nat.odd_iff.not.mp zo; omega)
        have := odd_divisor so sd
        omega
    rw [z1] at hz val
    have kpos : 0<k := by omega
    have dp : p∣3 := by simpa [hz] using (dvd_pow_self p kpos.ne')
    have p3 := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 3)).mp dp
    have k1 := Nat.pow_right_injective pr.one_lt (show p^k=p^1 by rw [pow_one,hz,p3]; decide)
    have a3 := Nat.pow_right_injective (by decide : 1<(2:ℕ)) (show 2^a=2^3 by simpa using val)
    exact Or.inr ⟨p3,by omega,a3⟩
  · obtain ⟨s,hs⟩ := (odd_power_factor v k).2
    have e : 2^a=2*v*(2*s+1) := by rw [hv,hk,hs] at eq; omega
    have dv : 2*s+1∣2^a := by rw [e]; exact dvd_mul_left _ _
    have one := odd_divisor (show Odd (2*s+1) from ⟨s,rfl⟩) dv
    rw [one,Nat.mul_one] at e
    have pe : p=2^a+1 := by omega
    have j1 := Nat.pow_right_injective pr.one_lt (show p^j=p^1 by simpa [←pe] using eq.symm)
    obtain ⟨t,atwo⟩ := Nat.pow_of_pow_add_prime (by decide : 1<(2:ℕ)) ep.ne' (pe ▸ pr)
    exact Or.inl ⟨j1,t,atwo,pe⟩

end SingleSourcePowers



/- Obstruct two complete congruence classes of exponents on actual terminal paths. -/
namespace MovingFermatTerminals
open TerminalTriple PhysicalPrimePowerInventory PathReconstruction

private theorem base_member {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pr : p.Prime)
    (pos : 0<n.factorization p) : p^n.factorization p ∈ denominators n := by
  have d : p∣n := by
    by_contra no
    have := Nat.factorization_eq_zero_of_not_dvd no
    omega
  simp only [denominators,Finset.mem_sort,Finset.mem_image]
  exact ⟨p,Nat.mem_primeFactors.mpr ⟨pr,d,hn.2.ne'⟩,rfl⟩

private theorem stable {p L M r : ℕ} (initial : p^L%M=r) (fixed : r*r%M=r)
    (k : ℕ) : (p^(L*(k+1)))%M = r := by
  induction k with
  | zero => simpa using initial
  | succ k ih =>
    rw [show L*(k+1+1)=L*(k+1)+L by ring,pow_add,Nat.mul_mod,ih,initial,fixed]

private theorem linear_step {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (big : 3<(denominators n).length) (pool : HasPool S n)
    {k u v A B D m : ℕ} (old : u*k+v ∈ denominators n)
    (factorA : u=A*m) (factorB : v+1=B*m) (support : D.primeFactors=S)
    (Dpos : D≠0) (mpos : m≠0) (quota : m∣D) (multiple : D∣A)
    (cop : B.Coprime D) (lo : 1<B) : A*k+B ∈ denominators n := by
  obtain ⟨s,as⟩ := multiple
  have cp : (A*k+B).Coprime D := by
    rw [as,Nat.mul_assoc,Nat.add_comm]
    exact (Nat.coprime_add_mul_left_left _ _ _).mpr cop
  have id : u*k+v+1=(A*k+B)*m := by rw [Nat.add_assoc,factorB,factorA]; ring
  have value := strip_product (by omega : A*k+B≠0) mpos Dpos cp quota
  rw [support] at value
  have cl := strip_closed hn big pool old
  rw [id,value] at cl
  exact (cl.resolve_left (by omega)).1

private theorem mod_obstruction {n q A B M : ℕ} (pr : q.Prime) (qA : q∣A) (qB : q∣B)
    (MA : M∣A) (cycle : q^16≡1 [MOD M])
    (table : ∀ j : Fin 16, q^j.val%M ≠ B%M) : ¬IsPrimePow (A*n+B) := by
  intro pp
  obtain ⟨p,h,rp,_,eq⟩ := (isPrimePow_nat_iff _).mp pp
  have dv : q∣A*n+B := Nat.dvd_add (qA.trans (dvd_mul_right _ _)) qB
  rw [←eq] at dv
  obtain rfl : q=p := (Nat.prime_dvd_prime_iff_eq pr rp).mp (pr.dvd_of_dvd_pow dv)
  have equiv : q^h≡q^(h%16) [MOD M] := by
    calc
      _ = q^(h%16)*(q^16)^(h/16) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
      _ ≡ q^(h%16)*1^(h/16) [MOD M] := (cycle.pow _).mul_left _
      _ = _ := by simp
  have rem : (A*n+B)%M=B%M := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (MA.trans (dvd_mul_right _ _)),zero_add,Nat.mod_mod]
  exact table ⟨h%16,Nat.mod_lt _ (by decide)⟩ (equiv.symm.trans ((congrArg (·%M) eq).trans rem))

theorem three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pool : HasPool {2,3,17} n)
    (pos : 0<n.factorization 3) : ¬64∣n.factorization 3 := by
  intro dv
  by_cases big : 3<(denominators n).length
  · obtain ⟨t,ht⟩ := dv
    obtain _|t := t
    · omega
    have rem := stable (p:=3) (L:=64) (M:=587520) (r:=304641)
      (by decide +kernel) (by decide +kernel) t
    rw [←ht] at rem
    let k := 3^n.factorization 3/587520
    have base := base_member hn (by decide : Nat.Prime 3) pos
    have initial : 587520*k+304641 ∈ denominators n := by
      rwa [←rem,show 587520*k+3^n.factorization 3%587520=3^n.factorization 3 by
        dsimp [k]; omega]
    have a := linear_step hn big pool (A:=293760) (B:=152321) (D:=102) (m:=2) initial
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b := linear_step hn big pool (A:=48960) (B:=25387) (D:=102) (m:=6) a
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have c := linear_step hn big pool (A:=12240) (B:=6347) (D:=204) (m:=4) b
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have d := linear_step hn big pool (A:=1020) (B:=529) (D:=204) (m:=12) c
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have e := linear_step hn big pool (A:=510) (B:=265) (D:=102) (m:=2) d
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact mod_obstruction (n:=k) (A:=510) (B:=265) (M:=51) (q:=5)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      ((inventory hn).2.1 _ e)
  · obtain ⟨known,_⟩ := TerminalTriple.small_results hn (by omega) pool
    rcases known with rfl|rfl|rfl <;> revert pos dv <;> decide +kernel

theorem five {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pool : HasPool {2,5,17} n)
    (pos : 0<n.factorization 5) : ¬16∣n.factorization 5 := by
  intro dv
  by_cases big : 3<(denominators n).length
  · obtain ⟨t,ht⟩ := dv
    obtain _|t := t
    · omega
    have rem := stable (p:=5) (L:=16) (M:=81600) (r:=52225)
      (by decide +kernel) (by decide +kernel) t
    rw [←ht] at rem
    let k := 5^n.factorization 5/81600
    have base := base_member hn (by decide : Nat.Prime 5) pos
    have initial : 81600*k+52225 ∈ denominators n := by
      rwa [←rem,show 81600*k+5^n.factorization 5%81600=5^n.factorization 5 by
        dsimp [k]; omega]
    have a := linear_step hn big pool (A:=40800) (B:=26113) (D:=170) (m:=2) initial
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b := linear_step hn big pool (A:=20400) (B:=13057) (D:=170) (m:=2) a
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have c := linear_step hn big pool (A:=10200) (B:=6529) (D:=170) (m:=2) b
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have d := linear_step hn big pool (A:=1020) (B:=653) (D:=170) (m:=10) c
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have e := linear_step hn big pool (A:=510) (B:=327) (D:=170) (m:=2) d
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact mod_obstruction (n:=k) (A:=510) (B:=327) (M:=85) (q:=3)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      ((inventory hn).2.1 _ e)
  · obtain ⟨known,_⟩ := TerminalTriple.small_results hn (by omega) pool
    rcases known with rfl|rfl|rfl <;> revert pos dv <;> decide +kernel

end MovingFermatTerminals

/- The only possible exponents on 5 for the exact terminal prime set 2,5,17. -/
namespace MovingFermatTerminals
open TerminalTriple PhysicalPrimePowerInventory PathReconstruction

private theorem root_lift {q x d : ℕ} (pr : q.Prime) (odd : Odd d)
    (cycle : ∀ z : ZMod q, z≠0 → z^16=1)
    (test : ∀ z : ZMod q, ∀ i : Fin 16, i.val%2=1 → z^i.val+1=0 → z+1=0)
    (dvd : q∣x^d+1) : q∣x+1 := by
  let _ : Fact q.Prime := ⟨pr⟩
  have eq := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  push_cast at eq
  have nz : (x : ZMod q)≠0 := by
    intro zero
    rw [zero,zero_pow odd.pos.ne',zero_add] at eq
    exact one_ne_zero eq
  have rem : (x : ZMod q)^d = (x : ZMod q)^(d%16) := by
    conv => lhs; rw [←Nat.mod_add_div d 16,pow_add,pow_mul,cycle _ nz,one_pow,mul_one]
  rw [rem] at eq
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  apply test _ ⟨d%16,Nat.mod_lt _ (by decide)⟩ _ eq
  exact (Nat.mod_mod_of_dvd _ (by decide : 2∣16)).trans (Nat.odd_iff.mp odd)

private theorem terminal_lift {q x d : ℕ} (mem : q∈({2,5,17}:Finset ℕ)) (odd : Odd d)
    (dvd : q∣x^d+1) : q∣x+1 := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl <;>
    exact root_lift (by decide) odd (by decide +kernel) (by decide +kernel) dvd

private theorem growth (x : ℕ) (large : 3≤x) (k : ℕ) : (x+1)*(k+2) < x^(k+2)+1 := by
  induction k with
  | zero => simp only [zero_add,pow_two]; nlinarith [Nat.mul_le_mul_left x large]
  | succ k ih =>
    rw [show k+1+2=(k+2)+1 by omega,pow_succ]
    have lo : (x+1)*(k+2)≤x^(k+2) := by omega
    have low : k+2+1 ≤ (k+2)*x := by
      have := Nat.mul_le_mul_left (k+2) large
      omega
    apply Nat.lt_succ_of_le
    calc
      _ ≤ (x+1)*((k+2)*x) := Nat.mul_le_mul_left (x+1) low
      _ = ((x+1)*(k+2))*x := by ring
      _ ≤ x^(k+2)*x := Nat.mul_le_mul_right x lo

private theorem odd_index {x d : ℕ} (large : 3≤x) (one : x≡1 [MOD 4]) (odd : Odd d)
    (support : ∀ q : ℕ, q.Prime → q∣x^d+1 → q∣x+1) : d=1 := by
  have mono : x^d+1 ∣ (x+1)*d := by
    apply (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero _) (Nat.mul_ne_zero
      (Nat.succ_ne_zero _) odd.pos.ne')).mp
    intro q
    rw [Nat.factorization_mul (Nat.succ_ne_zero _) odd.pos.ne',Finsupp.add_apply]
    by_cases dv : q∣x^d+1
    · by_cases qp : q.Prime
      · have base := support q qp dv
        by_cases qt : q=2
        · subst q
          have high : (x^d+1).factorization 2≤1 := by
            by_contra! gt
            have ff : 4∣x^d+1 := (pow_dvd_pow 2 (show 2≤(x^d+1).factorization 2 by omega)).trans
              (Nat.ordProj_dvd _ _)
            have inv := one.pow d
            simp only [one_pow] at inv
            change x^d%4=1 at inv
            omega
          have low := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero _) base
          exact high.trans ((show 1≤(x+1).factorization 2 from low).trans (Nat.le_add_right _ _))
        · let _ : Fact q.Prime := ⟨qp⟩
          have nx : ¬q∣x := fun h => qp.not_dvd_one ((Nat.dvd_add_right h).mp base)
          have lift := padicValNat.pow_add_pow (p:=q) (qp.odd_of_ne_two qt) base nx odd
          simp only [one_pow] at lift
          rw [Nat.factorization_def _ qp,Nat.factorization_def _ qp,Nat.factorization_def _ qp]
          exact lift.le
      · simp [Nat.factorization_eq_zero_of_not_prime _ qp]
    · rw [Nat.factorization_eq_zero_of_not_dvd dv]
      omega
  have le := Nat.le_of_dvd (Nat.mul_pos (Nat.succ_pos _) odd.pos) mono
  by_contra ne
  have hi : 2≤d := by have := odd.pos; omega
  have opp := growth x large (d-2)
  rw [Nat.sub_add_cancel hi] at opp
  exact (not_lt_of_ge le) opp

private theorem outside {S : Finset ℕ} {r y : ℕ} (nz : y≠0) (rp : r.Prime) (rm : r∉S)
    (rd : r∣y) : r∣strip S y := by
  exact (dvd_pow_self r (rp.factorization_pos_of_dvd nz rd).ne').trans
    (Finset.dvd_prod_of_mem (fun p=>p^y.factorization p)
      (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨rp,rd,nz⟩,rm⟩))

private theorem small_split {b : ℕ} (no : ¬16∣b) :
    ∃ m∈({1,2,4,8}:Finset ℕ), ∃ d, Odd d ∧ b=m*d := by
  by_cases o : b%2=1
  · exact ⟨1,by decide,b,Nat.odd_iff.mpr o,by simp⟩
  by_cases o2 : b/2%2=1
  · exact ⟨2,by decide,b/2,Nat.odd_iff.mpr o2,by omega⟩
  by_cases o4 : b/4%2=1
  · exact ⟨4,by decide,b/4,Nat.odd_iff.mpr o4,by omega⟩
  exact ⟨8,by decide,b/8,Nat.odd_iff.mpr (by omega),by omega⟩

set_option maxRecDepth 100000 in
theorem five_cap {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pool : HasPool {2,5,17} n) :
    n.factorization 5 ∈ ({1,2,4,8}:Finset ℕ) := by
  by_cases big : 3<(denominators n).length
  · have d5 : 5∣n := by
      obtain ⟨ps,_,perm,_,endset⟩ := pool
      have hit : 5∈(ps.map (PathQuotientBudget.terminal 1)).prod.primeFactors := by
        rw [endset]; decide
      have mass := PathReconstruction.cover_input_mass ps
      rw [←perm.prod_eq,(inventory hn).2.2.2.2.2] at mass
      exact (Nat.dvd_of_mem_primeFactors hit).trans (dvd_of_mul_left_dvd (dvd_of_eq mass))
    have pos := (show Nat.Prime 5 by decide).factorization_pos_of_dvd hn.2.ne' d5
    obtain ⟨m,mm,d,odd,off⟩ := small_split (five hn pool pos)
    have witness : ∃ r : ℕ, r.Prime ∧ r∉({2,5,17}:Finset ℕ) ∧ r∣5^m+1 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at mm
      rcases mm with rfl|rfl|rfl|rfl
      · exact ⟨3,by decide,by decide,by decide⟩
      · exact ⟨13,by decide,by decide,by decide⟩
      · exact ⟨313,by decide +kernel,by decide,by decide +kernel⟩
      · exact ⟨11489,by norm_num,by decide,by norm_num⟩
    obtain ⟨r,rp,rm,rd⟩ := witness
    let x := 5^m
    change r∣x+1 at rd
    have size : 3≤x := by
      have mp : 1 ≤ m := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at mm
        omega
      exact le_trans (by decide : 3≤5^1) (Nat.pow_le_pow_right (by decide) mp)
    have one : x ≡ 1 [MOD 4] := by simpa [x] using (show 5≡1 [MOD 4] by decide).pow m
    have cl := strip_closed hn big pool (MovingFermatTerminals.base_member hn (by decide : Nat.Prime 5) pos)
    rw [off,pow_mul] at cl
    change strip {2,5,17} (x^d+1)=1 ∨ _ at cl
    have grow : x+1 ∣ x^d+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow x 1
    have ro := outside (Nat.succ_ne_zero _) rp rm (rd.trans grow)
    have unique : ∀ q : ℕ, q.Prime → q∣x^d+1 → q∣x+1 := by
      intro q qp dv
      by_cases inside : q∈({2,5,17}:Finset ℕ)
      · exact terminal_lift inside odd dv
      have qo := outside (Nat.succ_ne_zero _) qp inside dv
      rcases cl with first|⟨_,power⟩
      · exact (rp.not_dvd_one (first ▸ ro)).elim
      obtain ⟨w,e,wp,_,eq⟩ := (isPrimePow_nat_iff _).mp power
      rw [←eq] at ro qo
      have r1 := (Nat.prime_dvd_prime_iff_eq rp wp).mp (rp.dvd_of_dvd_pow ro)
      have q1 := (Nat.prime_dvd_prime_iff_eq qp wp).mp (qp.dvd_of_dvd_pow qo)
      rwa [q1,←r1]
    have dd := odd_index size one odd unique
    simpa [off,dd] using mm
  · obtain ⟨known,sup⟩ := TerminalTriple.small_results hn (by omega) pool
    have hit := sup 17 (by decide)
    rcases known with rfl|rfl|rfl <;> norm_num at hit

end MovingFermatTerminals

/- Exclude all actual three-path candidates with terminals 2,5,17 and binary exponent at most four. -/
namespace MovingFermatTerminals
open TerminalTriple PhysicalPrimePowerInventory

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem small_table : ∀ a : Fin 5, 0<a.val →
    accepts (binaryPath {2,5,17} a)=true := by decide +kernel

theorem no_small_binary_517 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pool : HasPool {2,5,17} n) (cap : n.factorization 2 ≤ 4) : False := by
  by_cases big : 3<(denominators n).length
  · obtain ⟨pos,_⟩ := binary_member hn big
    have h := TerminalTriple.orient hn big pos pool
    have div := TerminalTriple.pool_dvd hn h (by decide : 17∈({2,5,17}:Finset ℕ))
    have known := of_prefix hn pos h (small_table ⟨n.factorization 2,by omega⟩ pos)
    rcases known with rfl|rfl|rfl|rfl <;> norm_num at div
  · obtain ⟨known,sup⟩ := TerminalTriple.small_results hn (by omega) pool
    have div := sup 17 (by decide)
    rcases known with rfl|rfl|rfl <;> norm_num at div

end MovingFermatTerminals

/- For the terminals 2,5,17 a large dyadic exponent forces increasing paths.
The path ending in the exact power of five is determined by its exponent. -/
namespace PhysicalOddTerminalPrefix517
open PhysicalPrimePowerInventory PathReconstruction PathQuotientBudget ChainCover TerminalTriple

private abbrev S : Finset ℕ := {2,5,17}
private abbrev H := fun y : ℕ => strip S (y+1)

private theorem impossible_odd {t : ℕ} (high : 5≤t) (odd : Odd t) : ¬IsPrimePow (2^t+1) := by
  intro pp
  obtain ⟨p,k,pr,kp,eq⟩ := (isPrimePow_nat_iff _).mp pp
  have no : p≠2 := by
    rintro rfl
    have d := dvd_pow_self 2 kp.ne'
    rw [eq] at d
    have := dvd_pow_self 2 (by omega : t≠0)
    omega
  rcases SingleSourcePowers.minus pr (pr.odd_of_ne_two no) kp (by omega) eq.symm with ⟨_,z,e,_⟩|⟨_,_,e⟩
  · cases z with
    | zero => simp at e; omega
    | succ z => rw [e,pow_succ] at odd; obtain ⟨j,h⟩ := odd; omega
  · omega

private theorem odd_strip {k : ℕ} (od : Odd k) (kp : 0<k) :
    strip S (2*(2^k+1))=2^k+1 := by
  -- Reduce the odd part modulo 85; the remaining prime is 2.
  have per : (2:ℕ)^8 ≡ 1 [MOD 85] := by decide
  have rem : 2^k ≡ 2^(k%8) [MOD 85] := by
    calc
      2^k = 2^(k%8)*(2^8)^(k/8) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
      _ ≡ 2^(k%8)*1^(k/8) [MOD 85] := (per.pow _).mul_left _
      _ = _ := by simp
  have small : k%8=1 ∨ k%8=3 ∨ k%8=5 ∨ k%8=7 := by obtain ⟨z,h⟩ := od; omega
  have cp85 : (2^k+1).Coprime 85 := by
    change Nat.gcd (2^k+1) 85=1
    rw [Nat.gcd_comm,Nat.gcd_rec,(rem.add_right 1)]
    rcases small with h|h|h|h <;> rw [h] <;> decide
  have odd : Odd (2^k+1) := Nat.odd_iff.mpr (by have := dvd_pow_self 2 kp.ne'; omega)
  have cp : (2^k+1).Coprime 170 := odd.coprime_two_right.mul_right cp85
  have strip_eq := strip_product (h:=2^k+1) (m:=2) (D:=170) (Nat.succ_ne_zero _) (by decide)
    (by decide) cp (by decide)
  rwa [show (170:ℕ).primeFactors=S by decide +kernel,Nat.mul_comm] at strip_eq

private theorem increasing {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (big : 3<(denominators n).length) (cover : HasPool S n) (high : 4<n.factorization 2)
    (u : List ℕ) (chain : u.IsChain Edge) (mem : ∀ x∈u,x∈denominators n) :
    u.Pairwise (·<·) := by
  by_contra fail
  have bad : ¬u.IsChain (·<·) := fun h=>fail (List.isChain_iff_pairwise.mp h)
  rw [List.isChain_iff_forall_rel_of_append_cons_cons] at bad
  push Not at bad
  obtain ⟨x,y,left,right,rfl,xy⟩ := bad
  have xm := mem x (by simp)
  have ym := mem y (by simp)
  have edge := (List.isChain_append_cons_cons.mp chain).2.1
  obtain ⟨_,powers,large,cop,euler,_⟩ := inventory hn
  have data : UnorderedChain.Data (denominators n) := ⟨powers,large,cop,euler⟩
  have odd : Odd x := Nat.odd_iff.mpr (by
    have no : ¬2∣x := PhysicalThreeSources.even_dead data big ⟨xm,ym,edge⟩
    omega)
  have ne : x≠y := by
    rintro rfl
    have one := (Nat.dvd_add_right (dvd_refl x)).mp edge
    have := Nat.le_of_dvd (by decide : 0<1) one
    have := large x xm
    omega
  have ex : x=y+1 := by have := Nat.le_of_dvd (Nat.succ_pos y) edge; omega
  have ev : 2∣y := by obtain ⟨j,e⟩ := odd; omega
  obtain ⟨p,pm,ep⟩ := PhysicalPrimePowerInventory.mem_iff.mp ym
  have pr := Nat.prime_of_mem_primeFactors pm
  rw [←ep] at ev
  obtain rfl : 2=p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp (Nat.prime_two.dvd_of_dvd_pow ev)
  let a := n.factorization 2
  have marked : 2^a+1∈denominators n := by rwa [ep,←ex]
  rcases Nat.even_or_odd a with even|od
  · let k := a-1
    have ek : a=k+1 := by dsimp [a,k] at *; omega
    have ok : Odd k := Nat.odd_iff.mpr (by obtain ⟨j,h⟩ := even; omega)
    have kh : 5≤k := by change 4<a at high; obtain ⟨j,h⟩ := even; omega
    have cl := strip_closed hn big cover marked
    rw [show 2^a+1+1=2*(2^k+1) by rw [ek,pow_succ]; omega,odd_strip ok (by omega)] at cl
    exact impossible_odd kh ok ((cl.resolve_left (by have := Nat.two_pow_pos k; omega)).2)
  · exact impossible_odd high od (powers _ marked)

private theorem follows_small :
    Follows H [3,5] ∧ Follows H [7,13,25] ∧ Follows H [79,157,313,625] := by
  refine ⟨?_,?_,?_⟩ <;> intro h y e <;> simp only [links,List.mem_cons,List.not_mem_nil,or_false] at e
  · rcases e with e|e <;> cases e <;> decide +kernel
  · rcases e with e|e|e <;> cases e <;> decide +kernel
  · rcases e with e|e|e|e <;> cases e <;> decide +kernel

private theorem fixed_path {n : ℕ} {b : List ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (big : 3<(denominators n).length) (pool : HasPool S n)
    (mem : ∀ z∈b,z∈denominators n) (follow : Follows H b) (div : 5∣terminal 1 b)
    (cap : n.factorization 5∈({1,2,4,8}:Finset ℕ)) :
    b=[3,5] ∨ b=[7,13,25] ∨ b=[79,157,313,625] := by
  have dm := (PathQuotientBudget.terminal_mem 1 b).resolve_left (fun e =>
    (by decide : ¬5∣1) (e ▸ div))
  have physical := mem _ dm
  obtain ⟨p,pm,e⟩ := PhysicalPrimePowerInventory.mem_iff.mp physical
  have eq : 5=p := (Nat.prime_dvd_prime_iff_eq (by decide) (Nat.prime_of_mem_primeFactors pm)).mp
    ((by decide : Nat.Prime 5).dvd_of_dvd_pow (e ▸ div))
  subst p
  have none : 1∉b := fun hit => (by decide : ¬2≤1) ((inventory hn).2.2.1 1 (mem 1 hit))
  have cand := path_unique (f:=H) b
  simp only [Finset.mem_insert, Finset.mem_singleton] at cap
  rcases cap with ec|ec|ec|ec <;> rw [ec] at e
  · exact Or.inl (cand _ follow follows_small.1 none (by decide) e.symm)
  · exact Or.inr (Or.inl (cand _ follow follows_small.2.1 none (by decide) e.symm))
  · exact Or.inr (Or.inr (cand _ follow follows_small.2.2 none (by decide) e.symm))
  · rw [←e] at physical
    have cl := strip_closed hn big pool physical
    have first := strip_product (h:=11489) (m:=34) (D:=170)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [show (170:ℕ).primeFactors=S by decide +kernel] at first
    change strip S (5^8+1)=11489 at first
    rw [first] at cl
    have next := strip_closed hn big pool ((cl.resolve_left (by decide)).1)
    have second := strip_product (h:=1149) (m:=10) (D:=170)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [show (170:ℕ).primeFactors=S by decide +kernel] at second
    change strip S (11489+1)=1149 at second
    rw [second] at next
    exact False.elim ((by decide +kernel : ¬IsPrimePow 1149) ((next.resolve_left (by decide)).2))

theorem separate {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (big : 3<(denominators n).length) (pool : HasPool S n) (high : 4<n.factorization 2)
    (cap : n.factorization 5∈({1,2,4,8}:Finset ℕ)) :
    ∃ b u v : List ℕ, (b=[3,5] ∨ b=[7,13,25] ∨ b=[79,157,313,625]) ∧
      (denominators n).Perm (b++(u++v)) ∧ u.Pairwise (·<·) ∧ v.Pairwise (·<·) ∧ Follows H u ∧ Follows H v := by
  obtain ⟨w,i,j,perm,wc,ic,jc,wend,sup⟩ := TerminalTriple.orient hn big (by omega) pool
  have rows : (denominators n).Perm [w,i,j].flatten := by simpa using perm
  have chains : ∀ z∈[w,i,j],z.IsChain Edge := by simpa using And.intro wc (And.intro ic jc)
  have mem (z : List ℕ) (zm : z∈[w,i,j]) (k : ℕ) (km : k∈z) :
      k∈denominators n := rows.mem_iff.mpr (List.mem_flatten.mpr ⟨z,zm,km⟩)
  have fol (z : List ℕ) (zm : z∈[w,i,j]) : Follows H z := by
    intro h y edge
    change strip S (y+1)=h
    rw [←sup]
    exact strip_edge hn big _ rows chains zm edge
  have inc (z : List ℕ) (zm : z∈[w,i,j]) := increasing hn big pool high _ (chains _ zm) (mem _ zm)
  have div := Nat.dvd_of_mem_primeFactors (sup ▸ (by decide : 5∈S))
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Nat.mul_one,wend] at div
  have pr : Nat.Prime 5 := by decide
  have branch := pr.dvd_mul.mp ((pr.dvd_mul.mp div).resolve_left (by decide))
  have two : ¬5∣2^n.factorization 2 := fun h => (by decide : ¬5∣2) (pr.dvd_of_dvd_pow h)
  rcases pr.dvd_mul.mp (branch.resolve_left two) with di|dj
  · have swap : [w,i,j].Perm [i,w,j] := List.Perm.swap _ _ _
    exact ⟨i,w,j,fixed_path hn big pool (mem i (by simp)) (fol i (by simp)) di cap,
      by simpa using rows.trans swap.flatten,inc w (by simp),inc j (by simp),fol w (by simp),fol j (by simp)⟩
  · have swap : [w,i,j].Perm [j,w,i] :=
      ((List.Perm.swap _ _ []).cons w).trans (List.Perm.swap _ _ _)
    exact ⟨j,w,i,fixed_path hn big pool (mem j (by simp)) (fol j (by simp)) dj cap,
      by simpa using rows.trans swap.flatten,inc w (by simp),inc i (by simp),fol w (by simp),fol i (by simp)⟩

end PhysicalOddTerminalPrefix517

/- Exact successor choices for two paths with terminal primes 2, 5 and 17. -/

namespace FivePrefix517
open PathReconstruction ChainCover

abbrev S : Finset ℕ := {2,5,17}
def prev (y : ℕ) := strip S (y+1)
def start (p : ℕ) := max 1 p

private theorem decomp (y : ℕ) :
    y+1=prev y*2^(y+1).factorization 2*5^(y+1).factorization 5*17^(y+1).factorization 17 := by
  let t := y+1
  let f := fun p : ℕ => p^t.factorization p
  have eqs : ∏ p ∈ t.primeFactors.filter (·∈S), f p = ∏ p∈S, f p := by
    apply Finset.prod_subset (fun p m => (Finset.mem_filter.mp m).2)
    intro p pm out
    have o : p∉t.primeFactors := fun m => out (Finset.mem_filter.mpr ⟨m,pm⟩)
    have zero : t.factorization p=0 := Finsupp.notMem_support_iff.mp o
    simp [f,zero]
  have both := Finset.prod_filter_mul_prod_filter_not t.primeFactors (·∈S) f
  rw [eqs,←Nat.prod_primeFactors_pow_factorization (by dsimp [t]; omega : t≠0)] at both
  have cs : (∏ p∈S, f p)=f 2*f 5*f 17 := by simp [S, mul_assoc]
  rw [cs] at both
  change t=(∏ p∈t.primeFactors.filter (·∉S), f p)*f 2*f 5*f 17
  exact both.symm.trans (by ac_rfl)

private theorem edge_of {p y : ℕ} (e : prev y=start p) : p=0 ∨ Edge p y := by
  by_cases h : p=0
  · exact Or.inl h
  right
  have d := decomp y
  rw [e,show start p=p by dsimp [start]; omega] at d
  exact ⟨2^(y+1).factorization 2 * 5^(y+1).factorization 5 * 17^(y+1).factorization 17,
    d.trans (by ac_rfl)⟩

inductive Fits : ℕ → ℕ → List ℕ → Prop
  | nil (p q : ℕ) : Fits p q []
  | left {p q y : ℕ} {ys : List ℕ} :
      prev y=start p → Fits y q ys → Fits p q (y::ys)
  | right {p q y : ℕ} {ys : List ℕ} :
      prev y=start q → Fits p y ys → Fits p q (y::ys)

theorem Fits.weak {p q : ℕ} {xs : List ℕ} (fit : Fits p q xs) : TwoPath.Fits p q xs := by
  induction fit with
  | nil => exact .nil _ _
  | left e _ ih => exact .left (edge_of e) ih
  | right e _ ih => exact .right (edge_of e) ih

theorem prev_coprime (y : ℕ) : (prev y).Coprime 170 := by
  unfold prev strip
  apply Nat.coprime_prod_left_iff.mpr
  intro p pm
  obtain ⟨pf,out⟩ := Finset.mem_filter.mp pm
  apply Nat.Coprime.pow_left
  apply (Nat.prime_of_mem_primeFactors pf).coprime_iff_not_dvd.mpr
  intro dv
  apply out
  rw [show S=(170:ℕ).primeFactors by decide +kernel]
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors pf,dv,by decide⟩

private def powList (q m : ℕ) := (List.range (Nat.log q m+1)).map (q^·)

private theorem mem_powList {p e m : ℕ} (hp : 1 < p) (h : p ^ e ≤ m) :
    p ^ e ∈ powList p m := by
  have hm : m≠0 := by have := Nat.pow_pos (by omega : 0<p) (n:=e); omega
  have le := (Nat.le_log_iff_pow_le hp hm).mpr h
  exact List.mem_map.mpr ⟨e,List.mem_range.mpr (by omega),rfl⟩

def choices (p hi : ℕ) : List ℕ :=
  if (start p).gcd 170=1 then
    (powList 2 ((hi+1)/start p)).flatMap fun a =>
      (powList 5 ((hi+1)/(start p*a))).flatMap fun b =>
        (powList 17 ((hi+1)/(start p*a*b))).map fun c => start p*a*b*c-1
  else []

theorem choices_complete {p y hi : ℕ} (cap : y≤hi) (e : prev y=start p) : y∈choices p hi := by
  let a := 2^(y+1).factorization 2
  let b := 5^(y+1).factorization 5
  let c := 17^(y+1).factorization 17
  have d : y+1=start p*a*b*c := e ▸ decomp y
  have ap : 0<a := by dsimp [a]; positivity
  have bp : 0<b := by dsimp [b]; positivity
  have cp : 0<c := by dsimp [c]; positivity
  have sp : 0<start p := by dsimp [start]; omega
  have qr := (prev_coprime y).gcd_eq_one
  rw [e] at qr
  have da : a≤(hi+1)/start p := (Nat.le_div_iff_mul_le sp).mpr
    ((Nat.le_of_dvd (by omega : 0<y+1) ⟨b*c,d.trans (by ac_rfl)⟩).trans
      (by omega) : a*start p≤hi+1)
  have db : b≤(hi+1)/(start p*a) := (Nat.le_div_iff_mul_le (Nat.mul_pos sp ap)).mpr
    ((Nat.le_of_dvd (by omega : 0<y+1) ⟨c,d.trans (by ac_rfl)⟩).trans
      (by omega) : b*(start p*a)≤hi+1)
  have dc : c≤(hi+1)/(start p*a*b) := (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos sp ap) bp)).mpr (by
    rw [Nat.mul_comm c,←d]; omega)
  rw [choices,if_pos qr]
  apply List.mem_flatMap.mpr
  refine ⟨a,mem_powList (by decide) da,List.mem_flatMap.mpr ?_⟩
  refine ⟨b,mem_powList (by decide) db,List.mem_map.mpr ?_⟩
  exact ⟨c,mem_powList (by decide) dc,by omega⟩

def result (n : ℕ) : Bool := n=60 || n=87360

private def divisors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37]

def validNext (lo B y : ℕ) : Bool :=
  decide (lo<y) && decide (B.gcd y=1) &&
    divisors.all (fun p => decide (y%p ≠ 0) || decide (p^(Nat.log p y)=y))

theorem valid_next {lo B y : ℕ} (low : lo<y) (cop : B.Coprime y) (pp : IsPrimePow y) :
    validNext lo B y=true := by
  simp only [validNext,low,cop.gcd_eq_one,decide_true,Bool.true_and]
  apply List.all_eq_true.mpr
  intro p pm
  by_cases dv : y%p=0
  · have prime : p.Prime := by
      simp [divisors] at pm
      rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    obtain ⟨q,e,hq,_,eq⟩ := pp
    have pr := Nat.prime_iff.mpr hq
    have d := Nat.dvd_of_mod_eq_zero dv
    rw [←eq] at d
    have same := (Nat.prime_dvd_prime_iff_eq prime pr).mp (prime.dvd_of_dvd_pow d)
    subst p
    rw [←eq]
    simp [Nat.log_pow pr.one_lt]
  · simp [dv]

def check : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, A, B =>
    !TwoPathClassification.budget A B || 2*B<A || (A=2*B && result B)
  | fuel+1,p,q,lo,A,B =>
    if !TwoPathClassification.budget A B then true else if A≥2*B then A>2*B || result B else
      let hi := 1+8*A/(2*B-A)
      let valid := fun p y => decide ((start p).gcd 170=1) && decide (y≤hi) && validNext lo B y
      (choices p hi).all (fun y => !valid p y || check fuel y q y (A*(y+1)) (B*y)) &&
      (choices q hi).all (fun y => !valid q y || check fuel p y y (A*(y+1)) (B*y))

end FivePrefix517

/- Euler product classification after a fixed 5-power terminal path is removed. -/

namespace FivePrefix517
open ChainCover PathReconstruction UnorderedChain

private theorem sound (fuel p q lo A B : ℕ) (xs : List ℕ)
    (ok : check fuel p q lo A B=true) (positive : 0<A)
    (balance : (A:ℚ)*mass xs=2*B) (fit : Fits p q xs)
    (ord : xs.Pairwise (·<·)) (large : ∀ y∈xs, 2≤y) (lower : ∀ y∈xs, lo<y)
    (pps : ∀ y∈xs, IsPrimePow y) (pair : xs.Pairwise Nat.Coprime)
    (cop : ∀ y∈xs, B.Coprime y) : result (B*xs.prod)=true := by
  induction fuel generalizing p q lo A B xs with
  | zero =>
    have valid : TwoPathClassification.budget A B=true := by simpa [TwoPathClassification.budget] using TwoPathClassification.prefix_budget positive large cop balance
    cases xs with
    | nil =>
      have eq : A=2*B := by
        have h : (A:ℚ)=2*B := by simpa [mass] using balance
        exact_mod_cast h
      subst A
      simpa [check,valid] using ok
    | cons y ys =>
      have less : (A:ℚ)<2*B := by
        rw [←balance]
        simpa using mul_lt_mul_of_pos_left (ChainCover.mass_strict large)
          (show 0<(A:ℚ) by exact_mod_cast positive)
      have lt : A<2*B := by exact_mod_cast less
      simp [check,valid,lt.ne,lt.not_gt] at ok
  | succ fuel ih =>
    have valid : TwoPathClassification.budget A B=true := by simpa [TwoPathClassification.budget] using TwoPathClassification.prefix_budget positive large cop balance
    cases xs with
    | nil =>
      have eq : A=2*B := by
        have h : (A:ℚ)=2*B := by simpa [mass] using balance
        exact_mod_cast h
      subst A
      simpa [check,valid] using ok
    | cons y ys =>
      have less : (A:ℚ)<2*B := by
        rw [←balance]
        simpa using mul_lt_mul_of_pos_left (ChainCover.mass_strict large)
          (show 0<(A:ℚ) by exact_mod_cast positive)
      have lt : A<2*B := by exact_mod_cast less
      simp only [check,valid,Bool.not_true,Bool.false_eq_true,if_false,if_neg lt.not_ge] at ok
      have branches := Bool.and_eq_true_iff.mp ok
      have y2 := large y (by simp)
      have cap := TwoPath.branch_bound fit.weak ord y2 lt balance
      have test := FivePrefix517.valid_next (lower y (by simp)) (cop y (by simp)) (pps y (by simp))
      have next (p' q' : ℕ) (fits : Fits p' q' ys)
          (child : check fuel p' q' y (A*(y+1)) (B*y)=true) : result (B*(y::ys).prod)=true := by
        have updated : ((A*(y+1):ℕ):ℚ)*mass ys=2*((B*y:ℕ):ℚ) := by
          have yp : (0:ℚ)<y := by exact_mod_cast (by omega : 0<y)
          change (A:ℚ)*(factor y*mass ys)=2*B at balance
          dsimp [factor] at balance
          push_cast
          field_simp at balance
          linarith
        have result := ih p' q' y (A*(y+1)) (B*y) ys child (by positivity) updated fits
          (List.pairwise_cons.mp ord).2 (fun z hz => large z (by simp [hz]))
          (List.pairwise_cons.mp ord).1 (fun z hz => pps z (by simp [hz]))
          (List.pairwise_cons.mp pair).2
          (fun z hz => (cop z (by simp [hz])).mul_left ((List.pairwise_cons.mp pair).1 z hz))
        simpa [Nat.mul_assoc] using result
      cases fit with
      | left edge fitted =>
        apply next _ _ fitted
        have v := List.all_eq_true.mp branches.1 y (choices_complete cap edge)
        have cp := (prev_coprime y).gcd_eq_one
        rw [edge] at cp
        simpa [test,cap,cp] using v
      | right edge fitted =>
        apply next _ _ fitted
        have v := List.all_eq_true.mp branches.2 y (choices_complete cap edge)
        have cp := (prev_coprime y).gcd_eq_one
        rw [edge] at cp
        simpa [test,cap,cp] using v


private abbrev From (p : ℕ) (xs : List ℕ) :=
  (p::xs).IsChain (fun h y => prev y=start h)

private theorem from_links (p : ℕ) (xs : List ℕ)
    (follow : ∀ h y, (h,y)∈links (start p) xs → prev y=h)
    (big : ∀ y∈xs, 2≤y) : From p xs := by
  induction xs generalizing p with
  | nil => simp [From]
  | cons y ys ih =>
    apply List.isChain_cons_cons.mpr
    refine ⟨follow _ _ (by simp [links]),ih y ?_ (fun z m=>big z (by simp [m]))⟩
    intro h z edge
    have sy : start y=y := by have := big y (by simp); dsimp [start]; omega
    rw [sy] at edge
    exact follow h z (List.mem_cons_of_mem _ edge)

private theorem fit_coloring (xs : List ℕ) (color : ℕ → Bool) (p q : ℕ)
    (left : From p (xs.filter color)) (right : From q (xs.filter (fun x => !(color x)))) :
    Fits p q xs := by
  induction xs generalizing p q with
  | nil => exact .nil _ _
  | cons y ys ih =>
    cases hy : color y with
    | true =>
      simp [hy] at left right
      exact .left left.1 (ih y q left.2 right)
    | false =>
      simp [hy] at left right
      exact .right right.1 (ih p y left right.2)

private theorem of_paths (xs us vs : List ℕ) (perm : xs.Perm (us++vs))
    (sorted : xs.Pairwise (·<·)) (uord : us.Pairwise (·<·)) (vord : vs.Pairwise (·<·))
    (upath : Follows prev us) (vpath : Follows prev vs)
    (large : ∀y∈xs, 2≤y) : Fits 0 0 xs := by
  let color (x : ℕ) := decide (x∈us)
  have split (x : ℕ) : x∈xs ↔ x∈us ∨ x∈vs := perm.mem_iff.trans List.mem_append
  have disj := (perm.nodup_iff.mp sorted.nodup).disjoint
  have u : xs.filter color = us := by
    apply (sorted.sublist (List.filter_sublist ..)).eq_of_mem_iff uord
    intro x
    simp only [List.mem_filter, color, decide_eq_true_eq, split]
    tauto
  have v : xs.filter (fun x => !(color x)) = vs := by
    apply (sorted.sublist (List.filter_sublist ..)).eq_of_mem_iff vord
    intro x
    simp only [List.mem_filter, color, Bool.not_eq_true', decide_eq_false_iff_not, split]
    have ex : x∈us → x∈vs → False := fun hu hv => disj hu hv
    tauto
  apply fit_coloring xs color 0 0
  · rw [u]; exact from_links 0 us upath (fun y m => large y ((split y).mpr (Or.inl m)))
  · rw [v]; exact from_links 0 vs vpath (fun y m => large y ((split y).mpr (Or.inr m)))

def accepts (b : List ℕ) : Bool := check 13 0 0 1 (b.map (·+1)).prod b.prod

private def active (p lo A B : ℕ) : List ℕ :=
  let hi := 1+8*A/(2*B-A)
  (choices p hi).filter (fun y => decide ((start p).gcd 170=1) && decide (y≤hi) && FivePrefix517.validNext lo B y)

private theorem join {t p q lo A B : ℕ} {ls rs : List ℕ}
    (budget : TwoPathClassification.budget A B=true) (low : A<2*B)
    (l : active p lo A B=ls) (r : active q lo A B=rs)
    (cl : ∀ y∈ls, check t y q y (A*(y+1)) (B*y)=true)
    (cr : ∀ y∈rs, check t p y y (A*(y+1)) (B*y)=true) :
    check (t+1) p q lo A B=true := by
  simp only [check,budget,Bool.not_true,Bool.false_eq_true,if_false,if_neg low.not_ge]
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro y ym
    by_cases ok : (decide ((start p).gcd 170=1) && decide (y≤1+8*A/(2*B-A)) && FivePrefix517.validNext lo B y)=true
    · have m : y∈active p lo A B := List.mem_filter.mpr ⟨ym,ok⟩
      simpa [ok] using cl y (l ▸ m)
    · simp [Bool.eq_false_iff.mpr ok]
  · apply List.all_eq_true.mpr
    intro y ym
    by_cases ok : (decide ((start q).gcd 170=1) && decide (y≤1+8*A/(2*B-A)) && FivePrefix517.validNext lo B y)=true
    · have m : y∈active q lo A B := List.mem_filter.mpr ⟨ym,ok⟩
      simpa [ok] using cr y (r ▸ m)
    · simp [Bool.eq_false_iff.mpr ok]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch0 : check 12 16 0 16 408 240=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch1 : check 12 4 0 4 120 60=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch2 : check 12 19 0 19 480 285=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch3 : check 10 64 0 64 174720 87360=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch4 : check 9 823 0 823 230350848 115709685=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch5 : check 9 103 577 577 161581056 81123315=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch6 : check 9 103 1249 1249 349440000 175603155=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch7 : check 9 103 499 499 139776000 70156905=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch8 : check 9 103 199 199 55910400 27978405=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch9 : check 8 823 271 823 62655430656 31357324635=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch10 : check 7 17509 541 17509 721633922580480 360909051999405=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch11 : check 7 7003 541 7003 288653569032192 144351253135635=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch12 : check 7 823 541 823 33959243415552 16964312627535=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch13 : check 7 20599 541 20599 848981085388800 424602522253455=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch14 : check 7 13183 541 13183 543347894648832 271738193643735=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch15 : check 6 17509 4327 17509 3123231616928317440 1561653468001425435=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch16 : check 6 7003 4327 7003 1249292646771326976 624607872317892645=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch17 : check 6 70039 4327 70039 12492926467713269760 6246881446419089385=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch18 : check 6 20599 4327 20599 3674390137562726400 1837255113790699785=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch19 : check 6 13183 4327 13183 2351609688040144896 1175811163896441345=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch20 : check 6 103 86539 86539 15436005946829045760 7718540720051136885=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch21 : check 7 103 4327 4327 178368453279744 89191471129215=true := by
  apply join (ls:=[17509,7003,70039,20599,13183]) (rs:=[86539]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact branch15
    · exact branch16
    · exact branch17
    · exact branch18
    · exact branch19
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    subst y
    exact branch20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch22 : check 8 103 541 541 41212674048 20612773545=true := by
  apply join (ls:=[17509,7003,823,20599,13183]) (rs:=[4327]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact branch10
    · exact branch11
    · exact branch12
    · exact branch13
    · exact branch14
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    subst y
    exact branch21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch23 : check 9 103 271 271 76038144 38101245=true := by
  apply join (ls:=[823]) (rs:=[541]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    subst y
    exact branch9
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    subst y
    exact branch22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch24 : check 9 103 1087 1087 304152576 152826765=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch25 : check 9 103 127 127 35782656 17855565=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch26 : check 9 103 1279 1279 357826560 179821005=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch27 : check 10 103 0 103 279552 140595=true := by
  apply join (ls:=[823]) (rs:=[577,1249,499,199,271,1087,127,1279]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    subst y
    exact branch4
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact branch5
    · exact branch6
    · exact branch7
    · exact branch8
    · exact branch23
    · exact branch24
    · exact branch25
    · exact branch26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch28 : check 10 13 16 16 45696 21840=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch29 : check 9 2209 67 2209 403952640 202024095=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch30 : check 9 883 67 883 161581056 80754765=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch31 : check 9 103 67 103 19009536 9419865=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch32 : check 9 8839 67 8839 1615810560 808370745=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch33 : check 9 1039 67 1039 190095360 95021745=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch34 : check 9 10399 67 10399 1900953600 951040545=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch35 : check 9 4159 67 4159 760381440 380361345=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch36 : check 8 33259 67 33259 10116114677760 5058350168235=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch37 : check 7 266059 67 266059 1076597388465930240 538303556069666205=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch38 : check 7 13303 284749 284749 1152225461796864000 576118076393887755=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch39 : check 7 13303 83749 83749 338889841704960000 169445064881392755=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch40 : check 7 13303 387259 387259 1567026628043735040 783521312265260205=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch41 : check 7 13303 113899 113899 460890184718745600 230446016608267005=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch42 : check 7 13303 33499 33499 135555936681984000 67776812003269005=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch43 : check 7 13303 13399 13399 54222374672793600 27109510852019505=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch44 : check 7 13303 18223 18223 73742429554999296 36869663128319385=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch45 : check 7 13303 455599 455599 1843560738874982400 921790136179508505=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch46 : check 7 13303 133999 133999 542223746727936000 271113317759516505=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch47 : check 7 13303 182239 182239 737424295549992960 368714840522515305=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch48 : check 7 13303 535999 535999 2168894986911744000 1084459340784506505=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch49 : check 7 13303 214399 214399 867557994764697600 433782522364514505=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch50 : check 7 13303 291583 291583 1179878872879988736 589944958785312585=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch51 : check 7 13303 85759 85759 347023197905879040 173511794996517705=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch52 : check 7 13303 34303 34303 138809279162351616 69403504049318985=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch53 : check 7 13303 343039 343039 1388092791623516160 694053249732511305=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch54 : check 8 13303 67 13303 4046445871104 2023248813495=true := by
  apply join (ls:=[266059]) (rs:=[284749,83749,387259,113899,33499,13399,18223,455599,133999,182239,535999,214399,291583,85759,34303,343039]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    subst y
    exact branch37
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact branch38
    · exact branch39
    · exact branch40
    · exact branch41
    · exact branch42
    · exact branch43
    · exact branch44
    · exact branch45
    · exact branch46
    · exact branch47
    · exact branch48
    · exact branch49
    · exact branch50
    · exact branch51
    · exact branch52
    · exact branch53

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch55 : check 8 1663 83749 83749 25472778240000 12737357354085=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch56 : check 8 1663 33499 33499 10189111296000 5094851687835=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch57 : check 8 1663 13399 13399 4075644518400 2037849421335=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch58 : check 8 1663 18223 18223 5542876545024 2771529965295=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch59 : check 8 1663 2143 2143 652103122944 325928152095=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch60 : check 8 1663 85759 85759 26084124917760 13043057580735=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch61 : check 8 1663 34303 34303 10433649967104 5217131778495=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch62 : check 9 1663 67 1663 304152576 152089665=true := by
  apply join (ls:=[33259,13303]) (rs:=[83749,33499,13399,18223,2143,85759,34303]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact branch36
    · exact branch54
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact branch55
    · exact branch56
    · exact branch57
    · exact branch58
    · exact branch59
    · exact branch60
    · exact branch61

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch63 : check 9 13 2143 2143 391888896 195988065=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch64 : check 10 13 67 67 182784 91455=true := by
  apply join (ls:=[2209,883,103,8839,1039,10399,4159,1663]) (rs:=[2143]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact branch29
    · exact branch30
    · exact branch31
    · exact branch32
    · exact branch33
    · exact branch34
    · exact branch35
    · exact branch62
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    subst y
    exact branch63

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch65 : check 10 13 19 19 53760 25935=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch66 : check 10 13 499 499 1344000 681135=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch67 : check 10 13 199 199 537600 271635=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch68 : check 10 13 271 271 731136 369915=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch69 : check 10 13 79 79 215040 107835=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch70 : check 10 13 31 31 86016 42315=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch71 : check 10 13 127 127 344064 173355=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch72 : check 11 13 0 13 2688 1365=true := by
  apply join (ls:=[64,103]) (rs:=[16,67,19,499,199,271,79,31,127]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact branch3
    · exact branch27
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact branch28
    · exact branch64
    · exact branch65
    · exact branch66
    · exact branch67
    · exact branch68
    · exact branch69
    · exact branch70
    · exact branch71

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch73 : check 11 7 16 16 3264 1680=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch74 : check 11 7 67 67 13056 7035=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch75 : check 11 7 19 19 3840 1995=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch76 : check 11 7 79 79 15360 8295=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch77 : check 11 7 31 31 6144 3255=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch78 : check 12 7 0 7 192 105=true := by
  apply join (ls:=[13]) (rs:=[16,67,19,79,31]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    subst y
    exact branch72
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact branch73
    · exact branch74
    · exact branch75
    · exact branch76
    · exact branch77

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch79 : check 12 31 0 31 768 465=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch80 : check 12 0 16 16 408 240=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch81 : check 12 0 4 4 120 60=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch82 : check 12 0 19 19 480 285=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch83 : check 11 16 7 16 3264 1680=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch84 : check 11 67 7 67 13056 7035=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch85 : check 11 19 7 19 3840 1995=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch86 : check 11 79 7 79 15360 8295=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch87 : check 11 31 7 31 6144 3255=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch88 : check 10 16 13 16 45696 21840=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch89 : check 9 2143 13 2143 391888896 195988065=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch90 : check 9 67 2209 2209 403952640 202024095=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch91 : check 9 67 883 883 161581056 80754765=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch92 : check 9 67 103 103 19009536 9419865=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch93 : check 9 67 8839 8839 1615810560 808370745=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch94 : check 9 67 1039 1039 190095360 95021745=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch95 : check 9 67 10399 10399 1900953600 951040545=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch96 : check 9 67 4159 4159 760381440 380361345=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch97 : check 8 83749 1663 83749 25472778240000 12737357354085=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch98 : check 8 33499 1663 33499 10189111296000 5094851687835=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch99 : check 8 13399 1663 13399 4075644518400 2037849421335=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch100 : check 8 18223 1663 18223 5542876545024 2771529965295=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch101 : check 8 2143 1663 2143 652103122944 325928152095=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch102 : check 8 85759 1663 85759 26084124917760 13043057580735=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch103 : check 8 34303 1663 34303 10433649967104 5217131778495=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch104 : check 8 67 33259 33259 10116114677760 5058350168235=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch105 : check 7 284749 13303 284749 1152225461796864000 576118076393887755=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch106 : check 7 83749 13303 83749 338889841704960000 169445064881392755=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch107 : check 7 387259 13303 387259 1567026628043735040 783521312265260205=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch108 : check 7 113899 13303 113899 460890184718745600 230446016608267005=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch109 : check 7 33499 13303 33499 135555936681984000 67776812003269005=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch110 : check 7 13399 13303 13399 54222374672793600 27109510852019505=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch111 : check 7 18223 13303 18223 73742429554999296 36869663128319385=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch112 : check 7 455599 13303 455599 1843560738874982400 921790136179508505=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch113 : check 7 133999 13303 133999 542223746727936000 271113317759516505=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch114 : check 7 182239 13303 182239 737424295549992960 368714840522515305=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch115 : check 7 535999 13303 535999 2168894986911744000 1084459340784506505=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch116 : check 7 214399 13303 214399 867557994764697600 433782522364514505=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch117 : check 7 291583 13303 291583 1179878872879988736 589944958785312585=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch118 : check 7 85759 13303 85759 347023197905879040 173511794996517705=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch119 : check 7 34303 13303 34303 138809279162351616 69403504049318985=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch120 : check 7 343039 13303 343039 1388092791623516160 694053249732511305=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch121 : check 7 67 266059 266059 1076597388465930240 538303556069666205=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch122 : check 8 67 13303 13303 4046445871104 2023248813495=true := by
  apply join (ls:=[284749,83749,387259,113899,33499,13399,18223,455599,133999,182239,535999,214399,291583,85759,34303,343039]) (rs:=[266059]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact branch105
    · exact branch106
    · exact branch107
    · exact branch108
    · exact branch109
    · exact branch110
    · exact branch111
    · exact branch112
    · exact branch113
    · exact branch114
    · exact branch115
    · exact branch116
    · exact branch117
    · exact branch118
    · exact branch119
    · exact branch120
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    subst y
    exact branch121

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch123 : check 9 67 1663 1663 304152576 152089665=true := by
  apply join (ls:=[83749,33499,13399,18223,2143,85759,34303]) (rs:=[33259,13303]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact branch97
    · exact branch98
    · exact branch99
    · exact branch100
    · exact branch101
    · exact branch102
    · exact branch103
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact branch104
    · exact branch122

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch124 : check 10 67 13 67 182784 91455=true := by
  apply join (ls:=[2143]) (rs:=[2209,883,103,8839,1039,10399,4159,1663]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    subst y
    exact branch89
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact branch90
    · exact branch91
    · exact branch92
    · exact branch93
    · exact branch94
    · exact branch95
    · exact branch96
    · exact branch123

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch125 : check 10 19 13 19 53760 25935=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch126 : check 10 499 13 499 1344000 681135=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch127 : check 10 199 13 199 537600 271635=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch128 : check 10 271 13 271 731136 369915=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch129 : check 10 79 13 79 215040 107835=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch130 : check 10 31 13 31 86016 42315=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch131 : check 10 127 13 127 344064 173355=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch132 : check 10 0 64 64 174720 87360=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch133 : check 9 577 103 577 161581056 81123315=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch134 : check 9 1249 103 1249 349440000 175603155=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch135 : check 9 499 103 499 139776000 70156905=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch136 : check 9 199 103 199 55910400 27978405=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch137 : check 6 86539 103 86539 15436005946829045760 7718540720051136885=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch138 : check 6 4327 17509 17509 3123231616928317440 1561653468001425435=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch139 : check 6 4327 7003 7003 1249292646771326976 624607872317892645=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch140 : check 6 4327 70039 70039 12492926467713269760 6246881446419089385=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch141 : check 6 4327 20599 20599 3674390137562726400 1837255113790699785=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch142 : check 6 4327 13183 13183 2351609688040144896 1175811163896441345=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch143 : check 7 4327 103 4327 178368453279744 89191471129215=true := by
  apply join (ls:=[86539]) (rs:=[17509,7003,70039,20599,13183]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    subst y
    exact branch137
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact branch138
    · exact branch139
    · exact branch140
    · exact branch141
    · exact branch142

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch144 : check 7 541 17509 17509 721633922580480 360909051999405=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch145 : check 7 541 7003 7003 288653569032192 144351253135635=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch146 : check 7 541 823 823 33959243415552 16964312627535=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch147 : check 7 541 20599 20599 848981085388800 424602522253455=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch148 : check 7 541 13183 13183 543347894648832 271738193643735=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch149 : check 8 541 103 541 41212674048 20612773545=true := by
  apply join (ls:=[4327]) (rs:=[17509,7003,823,20599,13183]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    subst y
    exact branch143
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact branch144
    · exact branch145
    · exact branch146
    · exact branch147
    · exact branch148

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch150 : check 8 271 823 823 62655430656 31357324635=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch151 : check 9 271 103 271 76038144 38101245=true := by
  apply join (ls:=[541]) (rs:=[823]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    subst y
    exact branch149
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    subst y
    exact branch150

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch152 : check 9 1087 103 1087 304152576 152826765=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch153 : check 9 127 103 127 35782656 17855565=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch154 : check 9 1279 103 1279 357826560 179821005=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch155 : check 9 0 823 823 230350848 115709685=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch156 : check 10 0 103 103 279552 140595=true := by
  apply join (ls:=[577,1249,499,199,271,1087,127,1279]) (rs:=[823]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact branch133
    · exact branch134
    · exact branch135
    · exact branch136
    · exact branch151
    · exact branch152
    · exact branch153
    · exact branch154
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    subst y
    exact branch155

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch157 : check 11 0 13 13 2688 1365=true := by
  apply join (ls:=[16,67,19,499,199,271,79,31,127]) (rs:=[64,103]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact branch88
    · exact branch124
    · exact branch125
    · exact branch126
    · exact branch127
    · exact branch128
    · exact branch129
    · exact branch130
    · exact branch131
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact branch132
    · exact branch156

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch158 : check 12 0 7 7 192 105=true := by
  apply join (ls:=[16,67,19,79,31]) (rs:=[13]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact branch83
    · exact branch84
    · exact branch85
    · exact branch86
    · exact branch87
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    subst y
    exact branch157

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch159 : check 12 0 31 31 768 465=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch160 : check 13 0 0 1 24 15=true := by
  apply join (ls:=[16,4,19,7,31]) (rs:=[16,4,19,7,31]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact branch0
    · exact branch1
    · exact branch2
    · exact branch78
    · exact branch79
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact branch80
    · exact branch81
    · exact branch82
    · exact branch158
    · exact branch159

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch161 : check 12 4 0 4 14560 9100=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch162 : check 12 9 0 9 29120 20475=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch163 : check 11 29 0 29 349440 197925=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch164 : check 10 43 0 43 6150144 3228225=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch165 : check 10 11 16 16 2376192 1201200=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch166 : check 10 11 67 67 9504768 5030025=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch167 : check 10 11 19 19 2795520 1426425=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch168 : check 10 11 79 79 11182080 5930925=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch169 : check 9 109 31 109 492011520 253678425=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch170 : check 7 7309 61 7309 89195784437760 44618327528775=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch171 : check 7 859 61 859 10493621698560 5243828615025=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch172 : check 7 8599 61 8599 104936216985600 52493227311525=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch173 : check 7 5503 61 5503 67159178870784 33593467832925=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch174 : check 7 43 10369 10369 126533554667520 63298322362275=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch175 : check 7 43 3049 3049 37215751372800 18612844525275=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch176 : check 7 43 487 487 5954520219648 2972927282325=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch177 : check 6 7309 1951 7309 174110171222507520 87050357008640025=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch178 : check 6 53749 1951 53749 1280221847224320000 640151818149869025=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch179 : check 6 21499 1951 21499 512088738889728000 256053581246237775=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch180 : check 6 8599 1951 8599 204835495555891200 102414286484785275=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch181 : check 6 85999 1951 85999 2048354955558912000 1024250055053500275=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch182 : check 6 34399 1951 34399 819341982223564800 409692876007690275=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch183 : check 6 13759 1951 13759 327736792889425920 163870004389366275=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch184 : check 6 5503 1951 5503 131094717155770368 65540855742036675=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch185 : check 6 88063 1951 88063 2097515474492325888 1048832342215332675=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch186 : check 6 43 3901 3901 92938151588265984 46460999136777225=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch187 : check 6 43 39019 39019 929381515882659840 464717181573419775=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch188 : check 6 43 15607 15607 371752606353063936 185879726615658075=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch189 : check 6 43 62431 62431 1487010425412255744 743554636531181475=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch190 : check 7 43 1951 1951 23818080878592 11910022849725=true := by
  apply join (ls:=[7309,53749,21499,8599,85999,34399,13759,5503,88063]) (rs:=[3901,39019,15607,62431]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact branch177
    · exact branch178
    · exact branch179
    · exact branch180
    · exact branch181
    · exact branch182
    · exact branch183
    · exact branch184
    · exact branch185
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact branch186
    · exact branch187
    · exact branch188
    · exact branch189

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch191 : check 8 43 61 61 12201885696 6104573475=true := by
  apply join (ls:=[7309,859,8599,5503]) (rs:=[10369,3049,487,1951]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact branch170
    · exact branch171
    · exact branch172
    · exact branch173
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact branch174
    · exact branch175
    · exact branch176
    · exact branch190

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch192 : check 9 43 31 43 196804608 100074975=true := by
  apply join (ls:=[]) (rs:=[61]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    subst y
    exact branch191

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch193 : check 9 11 61 61 277315584 141966825=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch194 : check 10 11 31 31 4472832 2327325=true := by
  apply join (ls:=[109,43]) (rs:=[61]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact branch169
    · exact branch192
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    subst y
    exact branch193

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch195 : check 11 11 0 11 139776 75075=true := by
  apply join (ls:=[43]) (rs:=[16,67,19,79,31]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    subst y
    exact branch164
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact branch165
    · exact branch166
    · exact branch167
    · exact branch168
    · exact branch194

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch196 : check 11 23 0 23 279552 156975=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch197 : check 11 47 0 47 559104 320775=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch198 : check 11 3 16 16 198016 109200=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch199 : check 11 3 4 4 58240 27300=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch200 : check 11 3 19 19 232960 129675=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch201 : check 11 3 31 31 372736 211575=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch202 : check 12 3 0 3 11648 6825=true := by
  apply join (ls:=[29,11,23,47]) (rs:=[16,4,19,31]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact branch163
    · exact branch195
    · exact branch196
    · exact branch197
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact branch198
    · exact branch199
    · exact branch200
    · exact branch201

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch203 : check 12 0 4 4 14560 9100=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch204 : check 12 0 9 9 29120 20475=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch205 : check 11 16 3 16 198016 109200=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch206 : check 11 4 3 4 58240 27300=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch207 : check 11 19 3 19 232960 129675=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch208 : check 11 31 3 31 372736 211575=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch209 : check 11 0 29 29 349440 197925=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch210 : check 10 16 11 16 2376192 1201200=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch211 : check 10 67 11 67 9504768 5030025=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch212 : check 10 19 11 19 2795520 1426425=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch213 : check 10 79 11 79 11182080 5930925=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch214 : check 9 61 11 61 277315584 141966825=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch215 : check 9 31 109 109 492011520 253678425=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch216 : check 7 10369 43 10369 126533554667520 63298322362275=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch217 : check 7 3049 43 3049 37215751372800 18612844525275=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch218 : check 7 487 43 487 5954520219648 2972927282325=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch219 : check 6 3901 43 3901 92938151588265984 46460999136777225=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch220 : check 6 39019 43 39019 929381515882659840 464717181573419775=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch221 : check 6 15607 43 15607 371752606353063936 185879726615658075=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch222 : check 6 62431 43 62431 1487010425412255744 743554636531181475=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch223 : check 6 1951 7309 7309 174110171222507520 87050357008640025=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch224 : check 6 1951 53749 53749 1280221847224320000 640151818149869025=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch225 : check 6 1951 21499 21499 512088738889728000 256053581246237775=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch226 : check 6 1951 8599 8599 204835495555891200 102414286484785275=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch227 : check 6 1951 85999 85999 2048354955558912000 1024250055053500275=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch228 : check 6 1951 34399 34399 819341982223564800 409692876007690275=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch229 : check 6 1951 13759 13759 327736792889425920 163870004389366275=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch230 : check 6 1951 5503 5503 131094717155770368 65540855742036675=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch231 : check 6 1951 88063 88063 2097515474492325888 1048832342215332675=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch232 : check 7 1951 43 1951 23818080878592 11910022849725=true := by
  apply join (ls:=[3901,39019,15607,62431]) (rs:=[7309,53749,21499,8599,85999,34399,13759,5503,88063]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact branch219
    · exact branch220
    · exact branch221
    · exact branch222
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact branch223
    · exact branch224
    · exact branch225
    · exact branch226
    · exact branch227
    · exact branch228
    · exact branch229
    · exact branch230
    · exact branch231

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch233 : check 7 61 7309 7309 89195784437760 44618327528775=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch234 : check 7 61 859 859 10493621698560 5243828615025=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch235 : check 7 61 8599 8599 104936216985600 52493227311525=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch236 : check 7 61 5503 5503 67159178870784 33593467832925=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch237 : check 8 61 43 61 12201885696 6104573475=true := by
  apply join (ls:=[10369,3049,487,1951]) (rs:=[7309,859,8599,5503]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact branch216
    · exact branch217
    · exact branch218
    · exact branch232
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact branch233
    · exact branch234
    · exact branch235
    · exact branch236

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch238 : check 9 31 43 43 196804608 100074975=true := by
  apply join (ls:=[61]) (rs:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    subst y
    exact branch237
  · simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch239 : check 10 31 11 31 4472832 2327325=true := by
  apply join (ls:=[61]) (rs:=[109,43]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    subst y
    exact branch214
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact branch215
    · exact branch238

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch240 : check 10 0 43 43 6150144 3228225=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch241 : check 11 0 11 11 139776 75075=true := by
  apply join (ls:=[16,67,19,79,31]) (rs:=[43]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact branch210
    · exact branch211
    · exact branch212
    · exact branch213
    · exact branch239
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    subst y
    exact branch240

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch242 : check 11 0 23 23 279552 156975=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch243 : check 11 0 47 47 559104 320775=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch244 : check 12 0 3 3 11648 6825=true := by
  apply join (ls:=[16,4,19,31]) (rs:=[29,11,23,47]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact branch205
    · exact branch206
    · exact branch207
    · exact branch208
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact branch209
    · exact branch241
    · exact branch242
    · exact branch243

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch245 : check 13 0 0 1 2912 2275=true := by
  apply join (ls:=[4,9,3]) (rs:=[4,9,3]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact branch161
    · exact branch162
    · exact branch202
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact branch203
    · exact branch204
    · exact branch244

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch246 : check 12 4 0 4 12422844800 9705347500=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch247 : check 12 9 0 9 24845689600 21837031875=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch248 : check 12 3 0 3 9938275840 7279010625=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch249 : check 12 7 0 7 19876551680 16984358125=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch250 : check 12 0 4 4 12422844800 9705347500=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch251 : check 12 0 9 9 24845689600 21837031875=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch252 : check 12 0 3 3 9938275840 7279010625=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch253 : check 12 0 7 7 19876551680 16984358125=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem branch254 : check 13 0 0 1 2484568960 2426336875=true := by
  apply join (ls:=[4,9,3,7]) (rs:=[4,9,3,7]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact branch246
    · exact branch247
    · exact branch248
    · exact branch249
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact branch250
    · exact branch251
    · exact branch252
    · exact branch253

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : accepts [3,5] && accepts [7,13,25] && accepts [79,157,313,625] := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨branch160,branch245⟩,branch254⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certified {b u v : List ℕ}
    (fixed : b=[3,5] ∨ b=[7,13,25] ∨ b=[79,157,313,625])
    (data : Data (b++(u++v))) (uo : u.Pairwise (·<·)) (vo : v.Pairwise (·<·))
    (fu : Follows (fun y => strip {2,5,17} (y+1)) u)
    (fv : Follows (fun y => strip {2,5,17} (y+1)) v) :
    (b++(u++v)).prod=60 ∨ (b++(u++v)).prod=87360 := by
  have table : accepts b=true := by
    have all := checked
    simp only [Bool.and_eq_true_iff] at all
    rcases fixed with rfl|rfl|rfl
    · exact all.1.1
    · exact all.1.2
    · exact all.2
  let ys := sorting (u++v)
  have sortp : ys.Perm (u++v) := sorted_perm _
  have ord : ys.Pairwise (·<·) := by
    have le : ys.Pairwise (·≤·) := List.pairwise_mergeSort' _ _
    have nd := sortp.nodup_iff.mpr (List.nodup_append.mp data.nodup).2.1
    exact (le.and nd).imp (fun ⟨l,c⟩ => lt_of_le_of_ne l c)
  have db := data.perm (List.Perm.append_left b sortp.symm)
  have ly (y : ℕ) (m : y∈ys) : 2≤y := db.large y (List.mem_append_right _ m)
  have fit := of_paths ys u v sortp ord uo vo fu fv ly
  have nz : ys.prod≠0 := List.prod_ne_zero (by intro z; have := ly 0 z; omega)
  have num : 0<(b.map (·+1)).prod := List.prod_pos (fun y m => by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m; omega)
  have bal : (((b.map (·+1)).prod:ℕ):ℚ)*mass ys=2*(b.prod:ℚ) := by
    apply mul_right_cancel₀ (show (ys.prod:ℚ)≠0 by exact_mod_cast nz)
    rw [mul_assoc,ChainCover.mass_scaled ys ly]
    have e := db.perfect
    simp only [List.map_append,List.prod_append] at e
    exact_mod_cast (e.trans (Nat.mul_assoc 2 _ _).symm)
  have pr := List.pairwise_append.mp db.cop
  have ch := sound 13 0 0 1 _ _ ys table num bal fit ord ly
    (fun y m => by have := ly y m; omega) (fun y m=>db.power y (List.mem_append_right _ m))
    pr.2.1 (fun y m => Nat.coprime_list_prod_left_iff.mpr (fun x hx=>pr.2.2 x hx y m))
  simpa [result,List.prod_append,sortp.prod_eq] using ch

end FivePrefix517

/- Complete exclusion of the Fermat-supported three-terminal family 2,5,17. -/
namespace TerminalTriple
open PhysicalPrimePowerInventory

theorem no_terminal_pool_517 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ¬HasPool {2,5,17} n := by
  intro pool
  by_cases big : 3<(denominators n).length
  · by_cases low : n.factorization 2≤4
    · exact MovingFermatTerminals.no_small_binary_517 hn pool low
    have high : 4<n.factorization 2 := by omega
    have dv := TerminalTriple.pool_dvd hn (TerminalTriple.orient hn big (by omega) pool)
      (by decide : 17∈({2,5,17}:Finset ℕ))
    obtain ⟨b,u,v,fixed,perm,uo,vo,fu,fv⟩ := PhysicalOddTerminalPrefix517.separate hn big pool high
      (MovingFermatTerminals.five_cap hn pool)
    obtain ⟨_,pp,large,cop,bal,prod⟩ := inventory hn
    have d : UnorderedChain.Data (denominators n) := ⟨pp,large,cop,bal⟩
    have known := FivePrefix517.certified fixed (d.perm perm) uo vo fu fv
    rw [←perm.prod_eq,prod] at known
    rcases known with rfl|rfl <;> norm_num at dv
  · obtain ⟨known,support⟩ := TerminalTriple.small_results hn (by omega) pool
    have dv := support 17 (by decide)
    rcases known with rfl|rfl|rfl <;> norm_num at dv

end TerminalTriple

private theorem pool_terminal_fold (z : ℕ) (xs : List ℕ) :
    PathQuotientBudget.terminal z xs = xs.foldl (fun _ x => x) z := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih => exact ih x

private theorem pool_terminal_function (z : ℕ) :
    PathQuotientBudget.terminal z = (fun xs : List ℕ => xs.foldl (fun _ x => x) z) :=
  funext (pool_terminal_fold z)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro n hn
  have h := TerminalTriple.no_terminal_pool_517 hn
  unfold TerminalTriple.HasPool at h
  simpa only [pool_terminal_function,PhysicalPrimePowerInventory.denominators,ChainCover.Edge] using h
