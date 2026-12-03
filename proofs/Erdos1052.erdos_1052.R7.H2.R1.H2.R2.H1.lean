import OMAReductions.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2

/-!
Both paths can have arbitrary order. A descending edge either forces a
short exceptional tuple or contracts an adjacent pair (2b+1,2b) to b.
The remaining vertices can form a second unrestricted path throughout
the induction. Once both paths increase, each incoming multiple is at
least twice its predecessor minus one. Two geometric bounds for the Euler
product and exact numerator divisibility certify the finite recursion.
The four reverse inclusions use their actual prime-power paths. The
argument for 87360 derives its unitary divisor sum from its factorization.
-/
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

/- Move one exception into sorted order, or contract a falling edge. -/

namespace UnorderedChain
open ChainCover

theorem sorted_path (out xs : List ℕ) (small : out.length≤1)
    (d : Data (out++xs)) (asc : xs.Pairwise (·<·)) (path : xs.IsChain Edge) :
    Known (out++xs).prod := by
  cases out with
  | nil =>
    simp only [List.nil_append] at d ⊢
    exact ordinary_one_outside xs asc d.power d.large d.cop d.perfect ⟨xs,Or.inl rfl,path⟩
  | cons z zs =>
    have eq : zs=[] := by apply List.length_eq_zero_iff.mp; simp only [List.length_cons] at small; omega
    subst zs
    simp only [List.singleton_append] at d ⊢
    let ys := sorting (z::xs)
    have perm : ys.Perm (z::xs) := sorted_perm _
    have inc : ys.Pairwise (·<·) := sorted_inc d
    have sorted := d.perm perm.symm
    have m : z∈ys := perm.mem_iff.mpr (by simp)
    have p : (ys.erase z).Perm xs := by simpa using perm.erase z
    have erase : ys.erase z=xs := p.eq_of_pairwise (fun _ _ _ _ u v => by omega)
      (inc.sublist List.erase_sublist) asc
    exact perm.prod_eq ▸ ordinary_one_outside ys inc sorted.power sorted.large sorted.cop
      sorted.perfect ⟨xs,Or.inr ⟨z,m,erase.symm⟩,path⟩

theorem pair_perm (p t : List ℕ) (a b : ℕ) :
    (p++a::b::t).Perm (a::b::(p++t)) :=
  List.perm_middle.trans (List.perm_middle.cons a)

theorem folded_path (p t : List ℕ) (h : ℕ) (od : ∀ v∈p, Odd v)
    (path : (p++(2*h+1)::(2*h)::t).IsChain Edge) : (p++h::t).IsChain Edge := by
  obtain ⟨left,_,right⟩ := List.isChain_append_cons_cons.mp path
  apply List.isChain_split.mpr
  constructor
  · induction p using List.reverseRecOn with
    | nil => simp
    | append_singleton p r _ =>
      rw [List.append_assoc] at left ⊢
      obtain ⟨before,edge,_⟩ := List.isChain_append_cons_cons.mp left
      apply List.isChain_append_cons_cons.mpr
      refine ⟨before,?_,List.IsChain.singleton _⟩
      have cp := (od r (by simp)).coprime_two_right
      exact cp.dvd_of_dvd_mul_left (by
        rw [show 2*(h+1)=2*h+1+1 by omega]
        exact edge)
  · cases t with
    | nil => simp
    | cons x xs =>
      obtain ⟨edge,tail⟩ := List.isChain_cons_cons.mp right
      exact List.isChain_cons_cons.mpr ⟨(dvd_mul_left h 2).trans edge,tail⟩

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

/- Contract a falling edge in one path with any number of other Euler denominators. -/

namespace TwoPathUnordered
open UnorderedChain ChainCover

abbrev Four (n : ℕ) := Known n ∨ n=87360

private theorem impossible_lift {h r : ℕ} (pp : IsPrimePow h) (even : 2∣h)
    (odd : Odd r) (cop : (2*h+1).Coprime r) : h*r≠87360 := by
  intro eq
  obtain ⟨p,k,pr,_,rfl⟩ := (isPrimePow_nat_iff _).mp pp
  have peq : p=2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp
    (Nat.prime_two.dvd_of_dvd_pow even)).symm
  subst p
  have upper : k<7 := by
    by_contra! high
    have dv : 2^7 ∣ 2^k*r := (pow_dvd_pow 2 high).trans (dvd_mul_right _ _)
    rw [eq] at dv
    exact (by decide : ¬(2^7:ℕ)∣87360) dv
  have rvalue : 87360/2^k=r := by rw [←eq,Nat.mul_div_cancel_left _ (by positivity)]
  rw [←rvalue] at odd cop
  have cert : ∀ j : Fin 7, Odd (87360/2^j.val) → ¬(2*2^j.val+1).Coprime (87360/2^j.val) := by
    decide +kernel
  exact cert ⟨k,upper⟩ odd cop

private theorem lift_four {h : ℕ} {rs : List ℕ} (d : Data ((2*h+1)::(2*h)::rs))
    (large : 2≤h) (pp : IsPrimePow h) (even : 2∣h) (known : Four (h*rs.prod)) :
    Four (((2*h+1)::(2*h)::rs).prod) := by
  rcases known with three|fourth
  · exact Or.inl (lift_known d large pp even three)
  obtain ⟨first,rest⟩ := List.pairwise_cons.mp d.cop
  have second := (List.pairwise_cons.mp rest).1
  have od := UnorderedChain.mul_odd rs (fun x hx => Nat.coprime_two_left.mp
    (Nat.Coprime.coprime_dvd_left (dvd_mul_right 2 h) (second x hx)))
  have cp : (2*h+1).Coprime rs.prod := Nat.coprime_list_prod_right_iff.mpr
    (fun x hx => first x (by simp [hx]))
  exact False.elim (impossible_lift pp even od cp fourth)

theorem step (out xs : List ℕ) (d : Data (out++xs)) (path : xs.IsChain Edge)
    (nonasc : ¬xs.Pairwise (·<·)) :
    Four (out++xs).prod ∨ ∃ ys : List ℕ, ys.length<xs.length ∧ Data (out++ys) ∧
      ys.IsChain Edge ∧ (Four (out++ys).prod → Four (out++xs).prod) := by
  have fail : ¬xs.IsChain (·<·) := fun u => nonasc (List.isChain_iff_pairwise.mp u)
  rw [List.isChain_iff_forall_rel_of_append_cons_cons] at fail
  push Not at fail
  obtain ⟨x,y,p,t,shape,bad⟩ := fail
  subst xs
  let rs := (out++p)++t
  have perm : (out++(p++x::y::t)).Perm (x::y::rs) := by
    simpa [rs,List.append_assoc] using pair_perm (out++p) t x y
  have fd := d.perm perm
  have xy : Edge x y := (List.isChain_append_cons_cons.mp path).2.1
  by_cases even : 2∣x
  · left; rw [perm.prod_eq]; exact Or.inl (tiny fd (paid_even fd even xy))
  have odd : Odd x := Nat.odd_iff.mpr (by omega)
  have xbig := fd.large x (by simp)
  have ybig := fd.large y (by simp)
  have cxy := (List.pairwise_cons.mp fd.cop).1 y (by simp)
  have ne : x≠y := by
    rintro rfl
    rw [Nat.coprime_self] at cxy
    omega
  have eqxy : x=y+1 := by
    have le := Nat.le_of_dvd (by omega : 0<y+1) xy
    omega
  subst x
  have yeven : 2∣y := by have := Nat.odd_iff.mp odd; omega
  by_cases small : y=2
  · subst y; left; rw [perm.prod_eq]; exact Or.inl (terminal_two fd)
  obtain ⟨b,bl,bp,be,equal⟩ := fold_power (fd.power y (by simp)) yeven (by omega)
  subst y
  have reduced := fold_data fd bl bp
  have redo : (out++(p++b::t)).Perm (b::rs) := by
    simpa [rs,List.append_assoc] using (List.perm_middle :
      ((out++p)++b::t).Perm (b::((out++p)++t)))
  have rd := reduced.perm redo.symm
  have allOdd (r : ℕ) (rm : r∈p) : Odd r := by
    have mem : r∈rs := by simp [rs,rm]
    have cr := (List.pairwise_cons.mp (List.pairwise_cons.mp fd.cop).2).1 r mem
    exact Nat.coprime_two_left.mp (Nat.Coprime.coprime_dvd_left (dvd_mul_right 2 b) cr)
  refine Or.inr ⟨p++b::t,by simp,rd,folded_path p t b allOdd path,?_⟩
  intro found
  rw [redo.prod_eq] at found
  rw [perm.prod_eq]
  exact lift_four fd bl bp be found

end TwoPathUnordered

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

/- Classify actual unitary-perfect integers covered by two paths in arbitrary order. -/

namespace TwoPathUnordered
open UnorderedChain ChainCover

theorem paths (u v : List ℕ) (d : Data (u++v)) (up : u.IsChain Edge)
    (vp : v.IsChain Edge) : Four (u++v).prod := by
  generalize eq : u.length+v.length=k
  induction k using Nat.strong_induction_on generalizing u v with
  | h k ih =>
    by_cases vo : v.Pairwise (·<·)
    · by_cases uo : u.Pairwise (·<·)
      · have perm := sorted_perm (u++v)
        have ord := sorted_inc d
        have fit := TwoPathPhysical.of_paths _ u v perm ord uo vo up vp
        have result := TwoPathClassification.two_paths _ ord (d.perm perm.symm) fit
        rw [perm.prod_eq] at result
        rcases result with e|e|e|e
        · exact Or.inl (Or.inl e)
        · exact Or.inl (Or.inr (Or.inl e))
        · exact Or.inl (Or.inr (Or.inr e))
        · exact Or.inr e
      · have swap : (u++v).Perm (v++u) := List.perm_append_comm
        rw [swap.prod_eq]
        rcases step v u (d.perm swap) up uo with done|⟨w,lt,dw,wp,lift⟩
        · exact done
        · exact lift (ih (v.length+w.length) (by omega) v w dw vp wp rfl)
    · rcases step u v d vp vo with done|⟨w,lt,dw,wp,lift⟩
      · exact done
      · exact lift (ih (u.length+w.length) (by omega) u w dw up wp rfl)

def covers (xs : List ℕ) : Prop :=
  ∃ u v : List ℕ, xs.Perm (u++v) ∧ u.IsChain Edge ∧ v.IsChain Edge

theorem physical {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (cover : covers (PhysicalPrimePowerInventory.denominators n)) :
    n=6 ∨ n=60 ∨ n=90 ∨ n=87360 := by
  obtain ⟨_,pp,large,cp,eq,prod⟩ := PhysicalPrimePowerInventory.inventory hn
  have d : Data (PhysicalPrimePowerInventory.denominators n) := ⟨pp,large,cp,eq⟩
  obtain ⟨u,v,perm,up,vp⟩ := cover
  have result := paths u v (d.perm perm) up vp
  rw [←perm.prod_eq,prod] at result
  rcases result with (h|h|h)|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem actual_iff (n : ℕ) : Erdos1052.IsUnitaryPerfect n ∧
    covers (PhysicalPrimePowerInventory.denominators n) ↔ n∈({6,60,90,87360}:Finset ℕ) := by
  constructor
  · rintro ⟨hn,cover⟩
    simpa only [Finset.mem_insert,Finset.mem_singleton] using physical hn cover
  · intro mem
    obtain ⟨hn,c,l,r⟩ := TwoPathPhysical.members n mem
    exact ⟨hn,_,_,(List.filter_append_perm c _).symm,l,r⟩

end TwoPathUnordered

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2.H1 := TwoPathUnordered.actual_iff
