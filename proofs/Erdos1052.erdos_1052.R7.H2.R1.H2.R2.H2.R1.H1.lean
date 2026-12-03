import OMAReductions.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2_H2_R1

/-! Classify the two three-path terminal sets by recovering each preceding full prime power, bounding the binary exponent, and certifying the remaining two paths by the exact Euler product. The parent Euler identity and its unitary-divisor bijection are due to TheBarLab. The finite path proof uses the same increasing two-path Euler check as the sibling classification. -/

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

/- Two distinct primes outside 2,3,5 in the dyadic shift at an odd multiple of 3. -/
namespace OddTerminalShift

def Outside (p : ℕ) : Prop := p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5

private theorem odd_residues (k : ℕ) :
    2^(2*k+1)%5 = 2 ∨ 2^(2*k+1)%5 = 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add,Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

private theorem no_five {u : ℕ} (ou : Odd u) : ¬5∣2^u+1 := by
  obtain ⟨k,hk⟩ := ou
  have res := odd_residues k
  rw [show u=2*k+1 by omega]
  omega

private theorem not_just_three {u : ℕ} (hu : 5≤u) (odd : Odd u) :
    ∃ p : ℕ, Outside p ∧ p∣2^u+1 := by
  let A : ℕ := 2^u+1
  have pos : 0<A := Nat.succ_pos _
  have two : ¬2∣A := fun h =>
    Nat.prime_two.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self 2 (by omega : u≠0))).mp h)
  by_contra! none
  have sub : A.primeFactors ⊆ ({3}:Finset ℕ) := by
    intro p pm
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pm
    by_contra out
    have np : p≠3 := by simpa using out
    exact none p ⟨pr,fun h=>two (h ▸ dv),np,fun h=>no_five odd (h ▸ dv)⟩ dv
  have subprod := Finset.prod_subset (f:=fun p => p^A.factorization p) sub (by
    intro p _ out
    have z : A.factorization p=0 := Finsupp.notMem_support_iff.mp out
    simp [z])
  have eqn : A=3^A.factorization 3 :=
    (Nat.prod_primeFactors_pow_factorization pos.ne').trans (by simpa using subprod)
  have ex : 0<A.factorization 3 := by
    by_contra! h
    rw [show A.factorization 3=0 by omega,pow_zero] at eqn
    have := Nat.two_pow_pos u
    dsimp [A] at eqn
    omega
  rcases SingleSourcePowers.minus (by decide : Nat.Prime 3) (by decide : Odd 3)
      ex (by omega : 0<u) eqn with ⟨_,_,_,pval⟩|⟨_,_,small⟩
  · have bound : 2^5≤(2:ℕ)^u := Nat.pow_le_pow_right (by decide) hu
    omega
  · omega

theorem triple {u : ℕ} (hu : 5≤u) (odd : Odd u) :
    ∃ p q : ℕ, Outside p ∧ Outside q ∧ p≠q ∧ p∣2^(3*u)+1 ∧ q∣2^(3*u)+1 := by
  obtain ⟨p,op,pa⟩ := not_just_three hu odd
  have div3 : 3∣(2:ℕ)^u+1 := by
    simpa using odd.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨k,hk⟩ := div3
  have kpos : 0<k := by
    have positive := Nat.two_pow_pos u
    omega
  let v := k-1
  have xv : 2^u=3*v+2 := by dsimp [v]; omega
  let J := 3*v*(v+1)+1
  have vg : 0<v := by
    have bound : 2^5≤(2:ℕ)^u := Nat.pow_le_pow_right (by decide) hu
    omega
  have jg : 1<J := Nat.succ_lt_succ (by positivity : 0<3*v*(v+1))
  obtain ⟨q,qp,dq⟩ := Nat.exists_prime_and_dvd jg.ne'
  have fac : 2^(3*u)+1=(2^u+1)*(3*J) := by
    rw [Nat.mul_comm 3 u,pow_mul,xv]
    dsimp [J]
    ring
  have into : q∣2^(3*u)+1 := by
    rw [fac]
    exact dq.trans ((dvd_mul_left _ _).trans (dvd_mul_left _ _))
  have cop : J.Coprime (2^u+1) := by
    rw [xv,show 3*v+2+1=3*(v+1) by ring]
    dsimp [J]
    rw [show 3*v*(v+1)=v*(3*(v+1)) by ring]
    simp
  have sep : p≠q := by
    rintro rfl
    exact (Nat.not_coprime_of_dvd_of_dvd qp.one_lt dq pa) cop
  have no3 : q≠3 := by
    rintro rfl
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) dq ⟨k,hk⟩) cop
  have exp_odd : Odd (3*u) := (by decide : Odd 3).mul odd
  have no2 : q≠2 := by
    rintro rfl
    have d : 2∣2^(3*u) := dvd_pow_self 2 (by omega)
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right d).mp into)
  exact ⟨p,q,op,⟨qp,no2,no3,fun h=>no_five exp_odd (h ▸ into)⟩,sep,
    pa.trans (by rw [fac]; exact dvd_mul_right _ _),into⟩

end OddTerminalShift

/- A three-step obstruction for the odd binary exponents of the terminal pool {2,3,5}. -/
namespace OddTerminalShift

private abbrev S : Finset ℕ := {2,3,5}
private def x (t : ℕ) := (2^t+1)/3

private theorem step_mod (n : ℕ) : (2:ℕ)^(n+2+12)%180=2^(n+2)%180 := by
  rw [show n+2+12=n+14 by omega,pow_add,pow_add]
  rw [Nat.mul_mod, Nat.mul_mod (2^n) (2^2)]
  norm_num

private theorem repeat_mod (n k : ℕ) : (2:ℕ)^(n+2+12*k)%180=2^(n+2)%180 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n+2+12*(k+1)=(n+12*k)+2+12 by omega,step_mod,
      show n+12*k+2=n+2+12*k by omega,ih]

private theorem clean {t : ℕ} (large : 2≤t) (odd : Odd t) (no : ¬3∣t) :
    x t*3=2^t+1 ∧ (x t).Coprime 60 := by
  obtain ⟨j,oj⟩ := odd
  have dv : 3∣(2:ℕ)^t+1 := by
    simpa using (show Odd t from ⟨j,oj⟩).nat_add_dvd_pow_add_pow 2 1
  refine ⟨Nat.div_mul_cancel dv,?_⟩
  let r := (t-2)%12
  let k := (t-2)/12
  have eq : t=r+2+12*k := by dsimp [r,k]; omega
  have modv : (2:ℕ)^t%180=2^(r+2)%180 := by
    conv_lhs => rw [eq]
    exact repeat_mod r k
  have small : r<12 := Nat.mod_lt _ (by decide)
  have table : r=3 ∨ r=5 ∨ r=9 ∨ r=11 := by omega
  have reduce : (x t)%60=(((2:ℕ)^(r+2)%180+1)/3)%60 := by
    dsimp [x]
    omega
  change Nat.gcd (x t) 60=1
  rw [Nat.gcd_comm,Nat.gcd_rec,reduce]
  rcases table with h|h|h|h <;> rw [h] <;> decide

private theorem xlarge {t : ℕ} (ht : 5≤t) : 1<x t := by
  have b : 2^5≤(2:ℕ)^t := Nat.pow_le_pow_right (by decide) ht
  dsimp [x]
  omega

private theorem from_binary {t : ℕ} (large : 5≤t) (od : Odd t) (no : ¬3∣t) :
    PathReconstruction.strip S (2^t+1)=x t := by
  obtain ⟨eq,cop⟩ := clean (by omega) od no
  have cert := PathReconstruction.strip_product (h:=x t) (m:=3) (D:=60)
    (by have := xlarge large; omega) (by decide) (by decide) cop (by decide)
  rw [eq, show (60:ℕ).primeFactors=S by decide +kernel] at cert
  exact cert

private theorem identity {t : ℕ} (od : Odd t) : x (t+2)+1=4*x t := by
  have dv : 3∣(2:ℕ)^t+1 := by simpa using od.nat_add_dvd_pow_add_pow 2 1
  have mul := Nat.div_mul_cancel dv
  dsimp [x]
  rw [pow_add]
  norm_num
  omega

private theorem from_odd {t : ℕ} (large : 5≤t) (od : Odd t) (no : ¬3∣t) :
    PathReconstruction.strip S (x (t+2)+1)=x t := by
  obtain ⟨_,cop⟩ := clean (by omega) od no
  have cert := PathReconstruction.strip_product (h:=x t) (m:=4) (D:=60)
    (by have := xlarge large; omega) (by decide) (by decide) cop (by decide)
  rw [show (60:ℕ).primeFactors=S by decide +kernel] at cert
  simpa only [identity od,Nat.mul_comm (x t) 4] using cert

def Admissible (m : ℕ) : Prop := ∀ p q, Outside p → Outside q → p∣m → q∣m → p=q

private theorem impossible {t : ℕ} (hi : 9<t) (od : Odd t) (dv : 3∣t) :
    ¬Admissible (2^t+1) := by
  obtain ⟨u,eu⟩ := dv
  have ou : Odd u := by rcases od with ⟨z,oz⟩; exact Nat.odd_iff.mpr (by omega)
  have parity := Nat.odd_iff.mp ou
  obtain ⟨p,q,hp,hq,ne,dp,dq⟩ := triple (by omega : 5≤u) ou
  intro ok
  exact ne (ok p q hp hq (eu ▸ dp) (eu ▸ dq))

private theorem descend_admissible {t : ℕ} (od : Odd t) (ok : Admissible (x (t+2)+1)) :
    Admissible (2^t+1) := by
  intro p q hp hq dp dq
  have dv : 3∣(2:ℕ)^t+1 := by simpa using od.nat_add_dvd_pow_add_pow 2 1
  have eq : x t*3=2^t+1 := Nat.div_mul_cancel dv
  have carry (s : ℕ) (os : Outside s) (d : s∣2^t+1) : s∣x (t+2)+1 := by
    rw [←eq] at d
    rcases os.1.dvd_mul.mp d with good|bad
    · rw [identity od]
      exact good.trans (dvd_mul_left _ _)
    · exact False.elim (os.2.2.1 ((Nat.prime_dvd_prime_iff_eq os.1 (by decide : Nat.Prime 3)).mp bad))
  exact ok p q hp hq (carry p hp dp) (carry q hq dq)

theorem odd_cap {Y : ℕ → Prop} (valid : ∀ y, Y y → Admissible (y+1))
    (closed : ∀ y, Y y → ∀ h, PathReconstruction.strip {2,3,5} (y+1)=h → 1<h → Y h)
    {a : ℕ} (od : Odd a) (actual : Y (2^a)) : a≤13 := by
  by_contra! high
  by_cases first : 3∣a
  · exact impossible (by omega) od first (valid _ actual)
  let t := a-2
  let u := a-4
  have et : a=t+2 := by dsimp [t]; omega
  have eu : t=u+2 := by dsimp [t,u]; omega
  have ot : Odd t := Nat.odd_iff.mpr (by rcases od with ⟨z,oz⟩; omega)
  have uu : Odd u := Nat.odd_iff.mpr (by rcases od with ⟨z,oz⟩; omega)
  have ax : Y (x a) := closed _ actual _ (from_binary (by omega) od first) (xlarge (by omega))
  have kt := valid _ ax
  rw [et] at kt
  by_cases second : 3∣t
  · exact impossible (by omega) ot second (descend_admissible ot kt)
  have xt : Y (x t) := closed _ ax _ (et ▸ from_odd (by omega) ot second) (xlarge (by omega))
  have ku := valid _ xt
  rw [eu] at ku
  exact impossible (by omega) uu (by omega) (descend_admissible uu ku)

end OddTerminalShift

namespace TwoBinaryRoots
theorem pair (t:ℕ) : ∃L R:ℕ,L*R=2^(4*t+2)+1 ∧ L.Coprime R ∧ 2^(2*t)≤L ∧ L≤R := by
  let x:=2^t
  let v:=x-1
  have xp:0<x:=by dsimp [x]; positivity
  have id:x=v+1:=by dsimp [v]; omega
  let L:=2*v*v+2*v+1
  let R:=2*v*v+6*v+5
  refine ⟨L,R,?_,?_,?_,?_⟩
  · rw [show 2^(4*t+2)=4*x^4 by dsimp [x]; rw [Nat.mul_comm 4 t,pow_add,pow_mul]; ring]
    dsimp [L,R]; rw [id]; ring
  · by_contra notcop
    obtain ⟨p,pp,l,r⟩:=Nat.Prime.not_coprime_iff_dvd.mp notcop
    rw [show R=L+4*x by dsimp [L,R]; rw [id]; ring] at r
    have d : p∣2^(2+t) := by simpa only [pow_add,show 2^2=4 by decide,x] using (Nat.dvd_add_iff_right l).mpr r
    have two := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow d)
    subst p
    rw [show L=2*(v*v+v)+1 by dsimp [L];ring] at l
    omega
  · rw [Nat.mul_comm 2 t,pow_mul,show 2^t=x by rfl,id]
    dsimp [L]; nlinarith
  · dsimp [L,R]; omega

end TwoBinaryRoots

/- One full prime power on the incoming edge leaves an exponential cofactor in the dyadic numerator. -/

namespace AurifTerminalCost

private theorem divisor_cost {L R c p e : ℕ} (pos : 0<c) (pr : p.Prime)
    (cop : L.Coprime R) (le : L≤R) (eq : L*R=c*p^e) : L≤c := by
  by_cases into : p∣L
  · have no : ¬p∣R := fun h => (Nat.not_coprime_of_dvd_of_dvd pr.one_lt into h) cop
    have d : R∣c*p^e := eq ▸ dvd_mul_left _ _
    have cd := ((pr.coprime_iff_not_dvd.mpr no).symm.pow_right e).dvd_of_dvd_mul_right d
    exact le.trans (Nat.le_of_dvd pos cd)
  · have d : L∣c*p^e := eq ▸ dvd_mul_right _ _
    have cd := ((pr.coprime_iff_not_dvd.mpr into).symm.pow_right e).dvd_of_dvd_mul_right d
    exact Nat.le_of_dvd pos cd

theorem cost {m c h : ℕ} (odd : Odd m) (factor : 2^(2*m)+1=c*h)
    (pred : h=1 ∨ IsPrimePow h) : 2^(m-1)≤c := by
  obtain ⟨t,ht⟩ := odd
  have ex : 2*m=4*t+2 := by omega
  obtain ⟨L,R,prod,cop,lo,order⟩ := TwoBinaryRoots.pair t
  rw [←ex,factor] at prod
  have notzero : c≠0 := by
    rintro rfl
    simp at factor
  have cp := Nat.pos_of_ne_zero notzero
  have hL : L≤c := by
    rcases pred with rfl|power
    · rw [mul_one] at prod
      exact Nat.le_of_dvd cp (prod ▸ dvd_mul_right _ _)
    · obtain ⟨p,e,pr,_,eq⟩ := (isPrimePow_nat_iff _).mp power
      exact divisor_cost cp pr cop order (by rw [eq]; exact prod)
  rw [show m-1=2*t by omega]
  exact lo.trans hL

theorem quotient_not_prime_power {m : ℕ} (odd : Odd m) (large : 5 ≤ m) :
    ¬IsPrimePow ((4^m+1)/5) := by
  intro pp
  have divides : 5∣4^m+1 := by
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 4 1
  have eq : 2^(2*m)+1=5*((4^m+1)/5) := by
    rw [pow_mul]
    exact (Nat.mul_div_cancel' divides).symm
  have high := cost odd eq (Or.inr pp)
  have low : 2^4≤2^(m-1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end AurifTerminalCost

/- The exact two-adic exponent bound on the twice-odd branch of the terminal pool 2,3,5. -/
namespace SmallPoolFiveCost
open PathReconstruction

private theorem growth (k : ℕ) : 5*(7+k)<2^(6+k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 6+(k+1)=(6+k)+1 by omega,pow_succ]
    omega

theorem exponent {m : ℕ} (odd : Odd m)
    (pred : strip {2,3,5} (4^m+1)=1 ∨ IsPrimePow (strip {2,3,5} (4^m+1))) : m≤5 := by
  let s : Finset ℕ := {2,3,5}
  let w : ℕ := 4^m+1
  have nz : w≠0 := Nat.succ_ne_zero _
  have pos : 0 < m := odd.pos
  have d5 : 5∣w := by simpa [w] using odd.nat_add_dvd_pow_add_pow 4 1
  have d2 : ¬2∣w := Nat.prime_two.not_dvd_one ∘
    (Nat.dvd_add_right ((by decide : 2∣4).trans (dvd_pow_self 4 pos.ne'))).mp
  have base : 4 ≡ 1 [MOD 3] := by decide
  have mod3 := base.pow m
  simp only [one_pow] at mod3
  change 4^m%3=1 at mod3
  have d3 : ¬3∣w := by dsimp [w]; omega
  have kept : w.primeFactors.filter (·∈s)={5} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨mem,inside⟩
      have dvd := Nat.dvd_of_mem_primeFactors mem
      simp only [s,Finset.mem_insert,Finset.mem_singleton] at inside
      rcases inside with rfl|rfl|e
      · exact (d2 dvd).elim
      · exact (d3 dvd).elim
      · exact e
    · rintro rfl
      exact ⟨Nat.mem_primeFactors.mpr ⟨by decide,d5,nz⟩,by decide⟩
  have fact := Finset.prod_filter_mul_prod_filter_not w.primeFactors (·∈s)
       (fun p=>p^w.factorization p)
  rw [kept,Finset.prod_singleton,←Nat.prod_primeFactors_pow_factorization nz] at fact
  change 5^w.factorization 5*strip s w=w at fact
  have low := AurifTerminalCost.cost odd (c:=5^w.factorization 5)
    (by simpa [w,pow_mul] using fact.symm) pred
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have lifting := padicValNat.pow_add_pow (p:=5) (by decide : Odd 5)
      (by decide : 5∣4+1) (by decide : ¬5∣4) odd
  have fac5 : w.factorization 5=1+m.factorization 5 := by
    rw [Nat.factorization_def _ (by decide : Nat.Prime 5),Nat.factorization_def _ (by decide : Nat.Prime 5)]
    simpa [w,show padicValNat 5 5=1 by decide +kernel] using lifting
  rw [fac5,pow_add,pow_one] at low
  have bound : 5^m.factorization 5 ≤ m := Nat.le_of_dvd pos (Nat.ordProj_dvd m 5)
  by_contra! large
  obtain ⟨z,oz⟩ := odd
  have eq : m=7+(m-7) := by omega
  have g := growth (m-7)
  rw [←eq,show 6+(m-7)=m-1 by omega] at g
  omega

end SmallPoolFiveCost

/- Exact actual classification for the three terminal bases 2,3,5, without an exponent hypothesis. -/
namespace SmallPoolOriginal35
open TerminalTriple PathReconstruction PhysicalPrimePowerInventory OddTerminalShift

private abbrev S : Finset ℕ := {2,3,5}

private theorem outside_dvd {w p : ℕ} (pos : w≠0) (pp : Outside p) (dv : p∣w) : p∣strip S w := by
  have mem := Nat.mem_primeFactors.mpr ⟨pp.1,dv,pos⟩
  have out : p∉S := by simpa [S] using And.intro pp.2.1 (And.intro pp.2.2.1 pp.2.2.2)
  have idx : p∈w.primeFactors.filter (·∉S) := Finset.mem_filter.mpr ⟨mem,out⟩
  exact (dvd_pow_self p (pp.1.factorization_pos_of_dvd pos dv).ne').trans
    (Finset.dvd_prod_of_mem _ idx)

private theorem valid {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (big : 3<(denominators n).length)
    (pool : HasPool S n) (y : ℕ) (member : y∈denominators n) : Admissible (y+1) := by
  intro p q hp hq dp dq
  have pd := outside_dvd (Nat.succ_ne_zero _) hp dp
  have qd := outside_dvd (Nat.succ_ne_zero _) hq dq
  rcases strip_closed hn big pool member with eq|⟨_,pp⟩
  · rw [eq] at pd
    exact (hp.1.not_dvd_one pd).elim
  obtain ⟨r,e,rp,_,eq⟩ := (isPrimePow_nat_iff _).mp pp
  rw [←eq] at pd qd
  exact ((Nat.prime_dvd_prime_iff_eq hp.1 rp).mp (hp.1.dvd_of_dvd_pow pd)).trans
    ((Nat.prime_dvd_prime_iff_eq hq.1 rp).mp (hq.1.dvd_of_dvd_pow qd)).symm

private theorem closed {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (big : 3<(denominators n).length)
    (pool : HasPool S n) (y : ℕ) (mem : y∈denominators n) (h : ℕ)
    (eq : strip S (y+1)=h) (high : 1<h) : h∈denominators n := by
  rcases strip_closed hn big pool mem with one|⟨actual,_⟩
  · omega
  · rwa [←eq]

private theorem strip_double {w : ℕ} (nz : w≠0) : strip S (2*w)=strip S w := by
  have support : (2*w).primeFactors.filter (·∉S)=w.primeFactors.filter (·∉S) := by
    rw [Nat.primeFactors_mul (by decide) nz,show (2:ℕ).primeFactors={2} by decide +kernel]
    ext p
    simp only [Finset.mem_filter,Finset.mem_union,Finset.mem_singleton,S,Finset.mem_insert]
    tauto
  unfold strip
  rw [support]
  apply Finset.prod_congr rfl
  intro p pm
  have ne : 2≠p := by
    rintro rfl
    exact (Finset.mem_filter.mp pm).2 (by decide)
  rw [Nat.factorization_mul (by decide : (2:ℕ)≠0) nz,Finsupp.add_apply,
    Nat.Prime.factorization Nat.prime_two,Finsupp.single_eq_of_ne ne.symm,zero_add]

private theorem four_mod (j : ℕ) : (2:ℕ)^(4*(j+1))%30=16 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 4*(j+1+1)=4*(j+1)+4 by omega,pow_add,Nat.mul_mod,ih]
    decide

private theorem four_strip {a : ℕ} (pos : 0<a) (div : 4∣a) :
    strip S (2^a+1)=2^a+1 := by
  obtain ⟨j,ej⟩ := div
  obtain _|j := j
  · omega
  have rem := four_mod j
  rw [←ej] at rem
  have cop : (2^a+1).Coprime 30 := by
    change Nat.gcd (2^a+1) 30=1
    rw [Nat.gcd_comm,Nat.gcd_rec, show (2^a+1)%30=17 by omega]
    decide
  have claim := strip_product (h:=2^a+1) (m:=1) (D:=30)
    (Nat.succ_ne_zero _) (by decide) (by decide) cop (by decide)
  simpa only [mul_one,show (30:ℕ).primeFactors=S by decide +kernel] using claim

theorem cap {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pool : HasPool S n) :
    0<n.factorization 2 ∧ n.factorization 2≤14 := by
  by_cases big : 3<(denominators n).length
  · obtain ⟨pos,actual⟩ := binary_member hn big
    refine ⟨pos,?_⟩
    let a := n.factorization 2
    change a≤14
    rcases Nat.even_or_odd a with ⟨m,em⟩|odd
    · rcases Nat.even_or_odd m with ⟨v,ev⟩|om
      · have div : 4∣a := ⟨v,by omega⟩
        let k := a-1
        have ek : a=k+1 := by dsimp [k]; omega
        have ok : Odd k := Nat.odd_iff.mpr (by omega)
        have zhi : 1<(2:ℕ)^a+1 := by have := Nat.two_pow_pos a; omega
        have zmem := closed hn big pool _ actual _ (four_strip pos div) zhi
        let Y := fun y : ℕ => y∈denominators n ∨ y=2^k
        have double : (2:ℕ)^a+1+1=2*(2^k+1) := by rw [ek,pow_succ]; omega
        have bound := odd_cap (Y:=Y) (fun y hy => by
          rcases hy with old|rfl
          · exact valid hn big pool _ old
          · intro p q pp qp dp dq
            apply valid hn big pool _ zmem p q pp qp
            · rw [double]; exact dp.trans (dvd_mul_left _ _)
            · rw [double]; exact dq.trans (dvd_mul_left _ _))
          (fun y hy h eq high => by
            left
            rcases hy with old|rfl
            · exact closed hn big pool _ old _ eq high
            · apply closed hn big pool _ zmem _ _ high
              rwa [double,strip_double (Nat.succ_ne_zero _)])
          ok (Or.inr rfl)
        omega
      · have half : 2^a=(4:ℕ)^m := by rw [show a=2*m by omega,pow_mul]; rfl
        have cl := strip_closed hn big pool actual
        change strip S (2^a+1)=1 ∨ _ at cl
        rw [half] at cl
        have bound := SmallPoolFiveCost.exponent om (cl.imp_right And.right)
        omega
    · have bound := odd_cap (valid hn big pool) (closed hn big pool) odd actual
      omega
  · obtain ⟨known,_⟩ := TerminalTriple.small_results hn (by omega) pool
    rcases known with rfl|rfl|rfl <;> decide +kernel

theorem original (n : ℕ) : (Erdos1052.IsUnitaryPerfect n ∧ HasPool {2,3,5} n) ↔
    n∈({60,90,87360}:Finset ℕ) := by
  constructor
  · rintro ⟨hn,pool⟩
    obtain ⟨lo,hi⟩ := cap hn pool
    exact (pool35_iff n).mp ⟨hn,lo,hi,pool⟩
  · intro h
    obtain ⟨hn,_,_,pool⟩ := (pool35_iff n).mpr h
    exact ⟨hn,pool⟩

end SmallPoolOriginal35

/- Sparse prime support forces an effective elementary bound for the dyadic numerator. -/
namespace Terminal1113
open PathReconstruction

abbrev pool : Finset ℕ := {2,11,13}
def Restricted (x : ℕ) := strip pool x=1 ∨ IsPrimePow (strip pool x)

private theorem outside {x p : ℕ} (nz : x≠0) (pp : p.Prime) (dv : p∣x)
    (out : p∉pool) : p∣strip pool x := by
  have pwr := dvd_pow_self p (pp.factorization_pos_of_dvd nz dv).ne'
  exact pwr.trans (Finset.dvd_prod_of_mem (fun q=>q^x.factorization q)
    (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,dv,nz⟩,out⟩))

theorem same_outside {x p q : ℕ} (nz : x≠0) (ok : Restricted x)
    (pp : p.Prime) (qp : q.Prime) (pd : p∣x) (qd : q∣x)
    (po : p∉pool) (qo : q∉pool) : p=q := by
  have hp := outside nz pp pd po
  have hq := outside nz qp qd qo
  rcases ok with one|power
  · rw [one] at hp; exact False.elim (pp.not_dvd_one hp)
  obtain ⟨r,e,rp,_,eq⟩ := (isPrimePow_nat_iff _).mp power
  rw [←eq] at hp hq
  exact ((Nat.prime_dvd_prime_iff_eq pp rp).mp (pp.dvd_of_dvd_pow hp)).trans
    ((Nat.prime_dvd_prime_iff_eq qp rp).mp (qp.dvd_of_dvd_pow hq)).symm

private theorem periodic {p d : ℕ} (period : (2:ℕ)^d≡1 [MOD p]) (a : ℕ) :
    2^a+1≡2^(a%d)+1 [MOD p] := by
  apply Nat.ModEq.add_right
  calc
    2^a = 2^(a%d)*(2^d)^(a/d) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
    _ ≡ 2^(a%d)*1^(a/d) [MOD p] := (period.pow _).mul_left _
    _ = _ := by simp

private theorem cycle (p : ℕ) (hp : (2:ℕ)^60≡1 [MOD p]) (a : ℕ) :
    p∣2^a+1 ↔ p∣2^(a%60)+1 := by
  rw [←Nat.modEq_zero_iff_dvd,←Nat.modEq_zero_iff_dvd]
  exact ⟨fun h=>(periodic hp a).symm.trans h,fun h=>(periodic hp a).trans h⟩

theorem masks (a : ℕ) :
    (a%2=1 → 3∣2^a+1 ∧ ¬13∣2^a+1) ∧
    (a%4=2 → 5∣2^a+1 ∧ ¬11∣2^a+1) ∧
    (a%4=0 → ¬11∣2^a+1 ∧ ¬13∣2^a+1) := by
  rw [cycle 3 (by decide +kernel) a,cycle 5 (by decide +kernel) a,
      cycle 11 (by decide +kernel) a,cycle 13 (by decide +kernel) a]
  have finite : ∀ a : Fin 60,
      (a.val%2=1 → 3∣2^a.val+1 ∧ ¬13∣2^a.val+1) ∧
      (a.val%4=2 → 5∣2^a.val+1 ∧ ¬11∣2^a.val+1) ∧
      (a.val%4=0 → ¬11∣2^a.val+1 ∧ ¬13∣2^a.val+1) := by decide +kernel
  simpa only [Nat.mod_mod_of_dvd _ (by decide : 2∣60),
    Nat.mod_mod_of_dvd _ (by decide : 4∣60)] using finite ⟨a%60,Nat.mod_lt _ (by decide)⟩

private theorem factor_cap (p d a : ℕ) (hp : p.Prime) (po : Odd p) (dp : 0<d)
    (ap : 0<a) (good : p∣2^(2*d)-1) (unit : ¬p∣2^(2*d))
    (valuation : (2^(2*d)-1).factorization p=1) :
    (2^a+1).factorization p≤1+a.factorization p := by
  let _ : Fact p.Prime := ⟨hp⟩
  let x := 2^a
  have xpos : 1≤x := Nat.one_le_two_pow
  have square : x+1∣x^2-1 := by
    refine ⟨x-1,?_⟩
    obtain ⟨w,hw⟩ : ∃ w, x=w+1 := ⟨x-1,by omega⟩
    rw [hw,show (w+1)^2=w^2+2*w+1 by ring]; simp; ring
  have lift := square.trans (show x^2-1∣(x^2)^d-1 by simpa using Nat.sub_dvd_pow_sub_pow (x^2) 1 d)
  have ident : (x^2)^d=(2^(2*d))^a := by
    dsimp [x]; simp only [←pow_mul]; congr 1; ring
  rw [ident] at lift
  have small : 1<(2:ℕ)^(2*d) := Nat.one_lt_two_pow (by omega)
  have high := one_lt_pow₀ small ap.ne'
  have mono := (Nat.factorization_le_iff_dvd (by omega : x+1≠0) (by omega)).mpr lift p
  have val := padicValNat.pow_sub_pow (p:=p) po small good unit ap.ne'
  simp only [one_pow] at val
  rw [Nat.factorization_def _ hp] at valuation ⊢
  rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp] at mono
  rw [val,valuation] at mono
  rw [Nat.factorization_def _ hp]
  exact mono

private theorem valuation (a p : ℕ) (ap : 0<a) (set : p∈({3,5,11,13}:Finset ℕ)) :
    (2^a+1).factorization p≤1+a.factorization p := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at set
  rcases set with rfl|rfl|rfl|rfl
  · exact factor_cap 3 1 a (by decide) (by decide) (by decide) ap (by decide) (by decide) (by decide +kernel)
  · exact factor_cap 5 2 a (by decide) (by decide) (by decide) ap (by decide) (by decide) (by decide +kernel)
  · exact factor_cap 11 5 a (by decide) (by decide) (by decide) ap (by decide) (by decide) (by decide +kernel)
  · exact factor_cap 13 6 a (by decide) (by decide) (by decide) ap (by decide) (by decide) (by decide +kernel)

private theorem not_two {a : ℕ} (ap : 0<a) : ¬2∣2^a+1 := by
  have := dvd_pow_self 2 ap.ne'
  omega

/-- An outside prime at 3 or 5 accounts for the only outside prime. Thus the
whole numerator divides 2145*a, even if its tested value was doubled. -/
theorem cap {k a : ℕ} (kp : 0<k) (ap : 0<a) (tested : Restricted (k*(2^a+1)))
    (mod4 : a%4≠0) : a≤6 := by
  let x := 2^a+1
  have xp : 0<x := by dsimp [x]; positivity
  have key : ∃ r : ℕ, r.Prime ∧ r∣x ∧ r∉pool ∧ r∈({3,5,11,13}:Finset ℕ) := by
    rcases (by omega : a%2=1 ∨ a%4=2) with odd|even
    · exact ⟨3,by decide,((masks a).1 odd).1,by decide,by decide⟩
    · exact ⟨5,by decide,((masks a).2.1 even).1,by decide,by decide⟩
  obtain ⟨r,rp,rd,ro,rm⟩ := key
  have small (p : ℕ) (pr : p.Prime) (pd : p∣x) : p∈({3,5,11,13}:Finset ℕ) := by
    by_cases po : p∈pool
    · simp only [pool,Finset.mem_insert,Finset.mem_singleton] at po
      rcases po with rfl|rfl|rfl
      · exact False.elim (not_two ap pd)
      all_goals decide
    have id := same_outside (Nat.mul_pos kp xp).ne' tested pr rp
      (dvd_mul_of_dvd_right pd k) (dvd_mul_of_dvd_right rd k) po ro
    simpa [id] using rm
  have divides : x∣2145*a := by
    apply (Nat.factorization_le_iff_dvd xp.ne' (by positivity)).mp
    intro p
    by_cases pm : p∈x.primeFactors
    · have set := small p (Nat.prime_of_mem_primeFactors pm) (Nat.dvd_of_mem_primeFactors pm)
      have estimate := valuation a p ap set
      have valuation1 : (2145:ℕ).factorization p=1 := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at set
        rcases set with rfl|rfl|rfl|rfl <;> decide +kernel
      rw [Nat.factorization_mul (by decide) ap.ne',Finsupp.add_apply,valuation1]
      exact estimate
    · have no : x.factorization p=0 := by
        by_contra! nonzero
        exact pm (Finsupp.mem_support_iff.mpr nonzero)
      rw [no]; omega
  have enough := Nat.le_of_dvd (by positivity : 0<2145*a) divides
  have grow (j : ℕ) : 2145*(16+j)<2^(16+j) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 16+(j+1)=16+j+1 by omega,pow_succ]
      omega
  have high : a<16 := by
    by_contra! high
    have g := grow (a-16)
    rw [Nat.add_sub_of_le high] at g
    dsimp [x] at enough
    omega
  have audit : ∀ t : Fin 16, t.val%4≠0 → (2^t.val+1)∣2145*t.val → t.val≤6 := by decide +kernel
  exact audit ⟨a,high⟩ mod4 divides

theorem fourth_strip {a : ℕ} (ap : 0<a) (four : a%4=0) : strip pool (2^a+1)=2^a+1 := by
  have avoid (p : ℕ) (pm : p∈(2^a+1).primeFactors) : p∉pool := by
    intro member
    have pd := Nat.dvd_of_mem_primeFactors pm
    simp only [pool,Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl|rfl|rfl
    · exact not_two ap pd
    · exact ((masks a).2.2 four).1 pd
    · exact ((masks a).2.2 four).2 pd
  rw [strip,Finset.filter_eq_self.mpr avoid]
  exact (Nat.prod_primeFactors_pow_factorization (by positivity)).symm

end Terminal1113

/- No unitary-perfect integer has a three-path cover with terminal bases exactly 2, 11, 13. -/
namespace TerminalTriple
open PathReconstruction PhysicalPrimePowerInventory Terminal1113

theorem no_terminal_pool_1113 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ¬HasPool {2,11,13} n := by
  intro cover
  by_cases big : 3<(denominators n).length
  · let a := n.factorization 2
    obtain ⟨ap,mem⟩ := binary_member hn big
    change 0<a at ap
    change 2^a∈denominators n at mem
    have closure (y : ℕ) (ym : y∈denominators n) : Restricted (y+1) := by
      exact (strip_closed hn big cover ym).imp_right And.right
    have bound : a≤7 := by
      by_cases zero : a%4=0
      · have incoming := strip_closed hn big cover mem
        rw [fourth_strip ap zero] at incoming
        have newmem := (incoming.resolve_left (by have := Nat.two_pow_pos a; omega)).1
        have test := closure _ newmem
        have id : 2^a+1+1 = 2*(2^(a-1)+1) := by
          calc
            _ = 2^((a-1)+1)+1+1 := by rw [Nat.sub_add_cancel ap]
            _ = _ := by rw [pow_succ]; ring
        rw [id] at test
        have step := cap (by decide : 0<2) (by omega : 0<a-1) test (by omega)
        omega
      · have test : Restricted (1*(2^a+1)) := by simpa using closure _ mem
        exact (cap (by decide) ap test zero).trans (by decide)
    exact no_1113 hn ap bound cover
  · obtain ⟨known,support⟩ := TerminalTriple.small_results hn (by omega) cover
    have dv := support 11 (by decide)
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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2_H2_R1.H1 := by
  constructor
  · intro n
    have h := SmallPoolOriginal35.original n
    unfold TerminalTriple.HasPool at h
    simpa only [pool_terminal_function,PhysicalPrimePowerInventory.denominators,ChainCover.Edge] using h
  · intro n hn
    have h := TerminalTriple.no_terminal_pool_1113 hn
    unfold TerminalTriple.HasPool at h
    simpa only [pool_terminal_function,PhysicalPrimePowerInventory.denominators,ChainCover.Edge] using h
