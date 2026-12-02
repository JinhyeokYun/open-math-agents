import OMAStatements.S_oeis_a281789
-- Credit: @JinhyeokYun
-- The three polynomial representations were recorded in desk note 465435.
namespace OMA.R_oeis_a281789_R1
open OMA.S_oeis_a281789

theorem discriminant (a b : ℤ) :
    (a+b)*((a+b)^2+3*(a-b)^2)=4*(a^3+b^3) := by ring

theorem sum_unique {a b u v : ℤ} (h : a+b=u+v) (ne : a+b≠0)
    (cub : a^3+b^3=u^3+v^3) : (a=u ∧ b=v) ∨ (a=v ∧ b=u) := by
  have hb : b=u+v-a := by omega
  have triple : 3*((a+b)*(a-u)*(a-v))=0 := by
    rw [hb] at cub ⊢
    linear_combination cub
  have zero : (a+b)*(a-u)*(a-v)=0 := (mul_eq_zero.mp triple).resolve_left (by decide)
  rcases mul_eq_zero.mp zero with z | z
  · rcases mul_eq_zero.mp z with z | z
    · exact (ne z).elim
    · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩

theorem canonical (t : ℤ) :
    let n:=9*t^4
    (n-3*t)^3+(9*t^3-1)^3=n^3-1 ∧
    (n+3*t)^3+(-(9*t^3+1))^3=n^3-1 := by
  dsimp
  constructor <;> ring

private theorem cube_mod (z : ℤ) : z^3%3=z%3 := by
  calc
    _ = (z%3)^3%3 := ((Int.mod_modEq z 3).symm.pow 3)
    _ = _ := ?_
  have lo := Int.emod_nonneg z (by decide : (3:ℤ)≠0)
  have hi := Int.emod_lt_of_pos z (by decide : (0:ℤ)<3)
  interval_cases z%3 <;> decide

private theorem sum_mod {t a b : ℤ} (hc : a^3+b^3=(9*t^4)^3-1) :
    (a+b)%3=2 := by
  calc
    _ = (a%3+b%3)%3 := Int.add_emod _ _ _
    _ = (a^3+b^3)%3 := by rw [Int.add_emod (a^3),cube_mod,cube_mod]
    _ = 2 := by rw [hc]; ring_nf; omega

private theorem bound {n a b : ℤ} (hn : 0 < n) (hc : a^3+b^3=n^3-1) :
    a+b ≤ 2*n := by
  by_contra! large
  have strong : (2*n)^3 < (a+b)^3 := by gcongr
  have aux := discriminant a b
  rw [hc] at aux
  have pos : 0 ≤ (a+b)*(a-b)^2 := mul_nonneg (by omega) (sq_nonneg _)
  nlinarith [pow_nonneg hn.le 3]

private theorem first_mem {t a b : ℤ} (hc : a^3+b^3=(9*t^4)^3-1) (S : Finset (Fin 5))
    (hs : a+b = ∏ i ∈ S, ((![3*t^2-1, 3*t^2+1, 3*t^2+3*t+1, 3*t^2-3*t+1, 9*t^4+3*t^2+1] : Fin 5 → ℤ) i)) : (0:Fin 5) ∈ S := by
  by_contra h
  have all_one : ∀ T : Finset (Fin 5), (0:Fin 5) ∉ T → (∏ i ∈ T, ((![3*t^2-1, 3*t^2+1, 3*t^2+3*t+1, 3*t^2-3*t+1, 9*t^4+3*t^2+1] : Fin 5 → ℤ) i))%3=1 := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      have ne : i ≠ 0 := fun eq => hT (eq ▸ Finset.mem_insert_self _ _)
      have rest : (0:Fin 5) ∉ T := fun hz => hT (Finset.mem_insert_of_mem hz)
      have hmod : ((![3*t^2-1, 3*t^2+1, 3*t^2+3*t+1, 3*t^2-3*t+1, 9*t^4+3*t^2+1] : Fin 5 → ℤ) i)%3=1 := by
        fin_cases i <;> simp at * <;> omega
      rw [Finset.prod_insert hi, Int.mul_emod, hmod, ih rest]
      decide
  have differ := sum_mod hc
  rw [hs, all_one S h] at differ
  contradiction

set_option maxRecDepth 4000 in
private theorem bounded_sums {t a b : ℤ} (ht : 2 ≤ t)
    (S : Finset (Fin 5)) (hz : (0 : Fin 5) ∈ S) (hs : a+b = ∏ i ∈ S, ((![3*t^2-1, 3*t^2+1, 3*t^2+3*t+1, 3*t^2-3*t+1, 9*t^4+3*t^2+1] : Fin 5 → ℤ) i))
    (hb : a+b ≤ 2*(9*t^4)) :
    a+b = 9*t^4-1 ∨ a+b = (9*t^4-3*t)+(9*t^3-1) ∨
    a+b = (9*t^4+3*t)+(-(9*t^3+1)) ∨ a+b = 3*t^2-1 := by
  have expanded :
      a+b = (3*t^2-1) *
      ((if (1:Fin 5) ∈ S then 3*t^2+1 else 1) *
       ((if (2:Fin 5) ∈ S then 3*t^2+3*t+1 else 1) *
        ((if (3:Fin 5) ∈ S then 3*t^2-3*t+1 else 1) *
         (if (4:Fin 5) ∈ S then 9*t^4+3*t^2+1 else 1)))) := by
    rw [hs, ← Finset.prod_ite_mem_eq]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, if_pos hz]
    rfl
  let k := t-2
  have hk : 0 ≤ k := by dsimp [k]; omega
  have ht' : t=k+2 := by dsimp [k]; omega
  by_cases h1 : (1:Fin 5) ∈ S <;> by_cases h2 : (2:Fin 5) ∈ S <;>
    by_cases h3 : (3:Fin 5) ∈ S <;> by_cases h4 : (4:Fin 5) ∈ S <;>
    simp only [h1,h2,h3,h4,if_true,if_false,mul_one,one_mul] at expanded
  all_goals first
    | left; rw [expanded]; ring_nf <;> done
    | right; left; rw [expanded]; ring_nf <;> done
    | right; right; left; rw [expanded]; ring_nf <;> done
    | right; right; right; exact expanded
    | exfalso
      have pos : 0 < (a+b)-2*(9*t^4) := by rw [expanded,ht']; ring_nf; positivity
      omega

private theorem no_lone {t a b : ℤ} (ht : 2 ≤ t)
    (hc : a^3+b^3=(9*t^4)^3-1) (hd : a+b=3*t^2-1) : False := by
  let E := 324*t^10+108*t^8+36*t^6+9*t^4+6*t^2+1
  let P := 72*t^5+12*t^3+3*t
  have raw := discriminant a b
  rw [hd,hc] at raw
  have z : (3*(3*t^2-1))*((a-b)^2-E) = 0 := by dsimp [E]; linear_combination raw
  have hn : 3*(3*t^2-1) ≠ 0 := by nlinarith [sq_nonneg (t-2)]
  have diff := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left hn)
  have ha : |4*(a-b)|^2 = 16*E := by rw [sq_abs,mul_pow,diff]; norm_num
  have Pnon : 0 ≤ P := by dsimp [P]; positivity
  have l : P^2 < 16*E := by
    apply sub_pos.mp
    dsimp [P,E]
    ring_nf
    positivity
  have h : 16*E < (P+1)^2 := by
    apply sub_pos.mp
    let k := t-2
    have hk : 0 ≤ k := by dsimp [k]; omega
    have shift : t=k+2 := by dsimp [k]; omega
    dsimp [P,E]
    rw [shift]
    ring_nf
    positivity
  rw [← ha] at l h
  have lo := (sq_lt_sq₀ Pnon (abs_nonneg _)).mp l
  have hi := (sq_lt_sq₀ (abs_nonneg _) (by omega)).mp h
  omega

theorem whole_factor_classification {t a b : ℤ} (ht : 2 ≤ t)
    (hc : a^3+b^3=(9*t^4)^3-1)
    (whole : ∃ S : Finset (Fin 5), a+b = ∏ i ∈ S, ((![3*t^2-1, 3*t^2+1, 3*t^2+3*t+1, 3*t^2-3*t+1, 9*t^4+3*t^2+1] : Fin 5 → ℤ) i)) :
    (fun (a b u v : ℤ) => (a=u ∧ b=v) ∨ (a=v ∧ b=u)) a b (9*t^4) (-1) ∨
    (fun (a b u v : ℤ) => (a=u ∧ b=v) ∨ (a=v ∧ b=u)) a b (9*t^4-3*t) (9*t^3-1) ∨
    (fun (a b u v : ℤ) => (a=u ∧ b=v) ∨ (a=v ∧ b=u)) a b (9*t^4+3*t) (-(9*t^3+1)) := by
  obtain ⟨S,hs⟩ := whole
  have ne : a+b ≠ 0 := by have h := sum_mod hc; intro e; rw [e] at h; contradiction
  have hb : a+b ≤ 2*(9*t^4) := bound (by positivity) hc
  obtain h | h | h | h := bounded_sums ht S (first_mem hc S hs) hs hb
  · exact Or.inl (sum_unique (by linear_combination h) ne (by linear_combination hc))
  · exact Or.inr (Or.inl (sum_unique h ne (hc.trans (canonical t).1.symm)))
  · exact Or.inr (Or.inr (sum_unique h ne (hc.trans (canonical t).2.symm)))
  · exact (no_lone ht hc h).elim

private theorem counts {n x y u v : ℕ} (hn : 2≤n) (hx : 0<x) (hxy : x≤y)
    (hu : 0<u) (huv : u<v) (hnv : n<v)
    (s : x^3+y^3+1=n^3) (d : v^3+1=u^3+n^3)
    (allRep : ∀ a b : ℤ, a^3+b^3=(n:ℤ)^3-1 →
      (fun (a b u v : ℤ) => (a=u ∧ b=v) ∨ (a=v ∧ b=u)) a b (n:ℤ) (-1) ∨ (fun (a b u v : ℤ) => (a=u ∧ b=v) ∨ (a=v ∧ b=u)) a b (y:ℤ) (x:ℤ) ∨ (fun (a b u v : ℤ) => (a=u ∧ b=v) ∨ (a=v ∧ b=u)) a b (v:ℤ) (-(u:ℤ))) : IsTerm n := by
  have n3 : 1≤n^3 := Nat.one_le_pow _ _ (by omega)
  have sums : {p : ℕ × ℕ | 1≤p.1 ∧ p.1≤p.2 ∧ p.1^3+p.2^3=n^3-1} = {(x,y)} := by
    ext ⟨i,j⟩
    simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff,Prod.mk.injEq]
    constructor
    · rintro ⟨hi,hij,c⟩
      have eqn : i^3+j^3+1=n^3 := by omega
      have eqz : (i:ℤ)^3+(j:ℤ)^3+1=(n:ℤ)^3 := by exact_mod_cast eqn
      have opts := allRep i j (by omega)
      dsimp only at opts
      omega
    · rintro ⟨rfl,rfl⟩
      exact ⟨hx,hxy,by omega⟩
  have diffs : {p : ℕ × ℕ | 1≤p.2 ∧ p.2<p.1 ∧ p.1^3=p.2^3+(n^3-1)} = {(n,1),(v,u)} := by
    ext ⟨i,j⟩
    simp only [Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq]
    constructor
    · rintro ⟨hj,hji,c⟩
      have eqn : i^3+1=j^3+n^3 := by omega
      have eqz : (i:ℤ)^3+1=(j:ℤ)^3+(n:ℤ)^3 := by exact_mod_cast eqn
      have opts := allRep i (-(j:ℤ)) (by linear_combination eqz)
      dsimp only at opts
      omega
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact ⟨by decide,by omega,by simp;omega⟩
      · exact ⟨hu,huv,by omega⟩
  refine ⟨by omega,?_,?_⟩
  · rw [sums,Set.ncard_singleton]
  · rw [diffs,Set.ncard_pair (by intro h; have h' := congrArg Prod.fst h; change n=v at h'; omega)]

theorem whole_isTerm (t : ℕ) (ht : 2≤t)
    (whole : ∀ a b : ℤ, a^3+b^3=(9*(t:ℤ)^4)^3-1 →
      ∃ S : Finset (Fin 5), a+b=∏ i∈S, ((![3*t^2-1, 3*t^2+1, 3*t^2+3*t+1, 3*t^2-3*t+1, 9*t^4+3*t^2+1] : Fin 5 → ℤ) i)) : IsTerm (9*t^4) := by
  let n:=9*t^4
  let x:=9*t^3-1
  let y:=n-3*t
  let v:=n+3*t
  let u:=9*t^3+1
  have t3 : 1≤t^3 := Nat.one_le_pow _ _ (by omega)
  have t4 : t^3*t=t^4 := by ring
  have nt : 2*(9*t^3) ≤ n := by dsimp [n]; nlinarith only [Nat.mul_le_mul_left (9*t^3) ht]
  have pt : t≤t^3 := Nat.le_self_pow (by decide) _
  have ye : y+3*t=n := Nat.sub_add_cancel (by omega)
  have xe : x+1=9*t^3 := Nat.sub_add_cancel (by omega)
  have vn : v=n+3*t := rfl
  have un : u=9*t^3+1 := rfl
  have xn : (x:ℤ)=9*(t:ℤ)^3-1 := by
    have h : (x:ℤ)+1=9*(t:ℤ)^3 := by exact_mod_cast xe
    omega
  have yn : (y:ℤ)=(n:ℤ)-3*t := by
    have h : (y:ℤ)+3*t=(n:ℤ) := by exact_mod_cast ye
    omega
  have nn : (n:ℤ)=9*(t:ℤ)^4 := by simp [n]
  have vv : (v:ℤ)=(n:ℤ)+3*t := by simp [v]
  have uu : (u:ℤ)=9*(t:ℤ)^3+1 := by simp [u]
  obtain ⟨a,b⟩ := canonical (t:ℤ)
  apply counts (n:=n) (x:=x) (y:=y) (u:=u) (v:=v) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · have eql : (x:ℤ)^3+(y:ℤ)^3+1=(n:ℤ)^3 := by rw [xn,yn,nn]; linarith only [a]
    exact_mod_cast eql
  · have eql : (v:ℤ)^3+1=(u:ℤ)^3+(n:ℤ)^3 := by rw [vv,uu,nn]; linear_combination b
    exact_mod_cast eql
  · intro i j eq
    rw [nn] at eq
    rw [xn,yn,vv,uu,nn]
    exact whole_factor_classification (by exact_mod_cast ht) eq (whole _ _ eq)


/-- Square inputs outside the polynomial family. -/
def H1 : Prop := ∀ s : ℕ, (∀ t : ℕ, s ≠ 3*t^2) →
  IsTerm (s^2) → IsTerm (10000*s^2)

/-- Only split divisors at the scaled parameter can give an extra representation. -/
def H2 : Prop := ∀ t : ℕ, 0<t → IsTerm (9*t^4) →
  let z : ℤ := ((10*t : ℕ) : ℤ)
  let f := (9*z^4)^3-1
  let values : Fin 5 → ℤ :=
    ![3*z^2-1, 3*z^2+1, 3*z^2+3*z+1, 3*z^2-3*z+1, 9*z^4+3*z^2+1]
  ∀ d : ℤ, 0<d → d∣f → d^3≤4*f → d%3=2 →
    (∀ S : Finset (Fin 5), d ≠ ∏ i∈S, values i) →
    ¬ ∃ e : ℤ, d*(d^2+3*e^2)=4*f

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a281789.main := by
  intro off split n src sq
  obtain ⟨s,rfl⟩ := sq
  by_cases family : ∃ t : ℕ, s=3*t^2
  · obtain ⟨t,rfl⟩ := family
    have src' : IsTerm (9*t^4) := by convert! src using 1; ring
    have ht : 0<t := by
      by_contra! zero
      have eq : t=0 := by omega
      have lower := src'.1
      simp [eq] at lower
    have big : 2≤10*t := by omega
    have target := whole_isTerm (10*t) big
    have good : IsTerm (9*(10*t)^4) := by
      apply target
      intro a b hc
      let z : ℤ := ((10*t : ℕ) : ℤ)
      let f : ℤ := (9*z^4)^3-1
      change a^3+b^3=f at hc
      have hz : 2≤z := by dsimp only [z]; exact_mod_cast big
      have powlo : 1≤z^4 := by calc
        1 = (1:ℤ)^4 := by decide
        _ ≤ z^4 := by gcongr; omega
      have flo : 0<f := by
        have h : (2:ℤ)^3 ≤ (9*z^4)^3 := by gcongr; omega
        dsimp [f]
        omega
      have fac : (a+b)*(a^2-a*b+b^2)=f := by rw [←hc]; ring
      have quad : 0≤a^2-a*b+b^2 := by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg (a-b)]
      have pos : 0<a+b := by
        by_contra! bad
        have h := mul_nonpos_of_nonpos_of_nonneg bad quad
        rw [fac] at h
        omega
      have hd : a+b∣f := ⟨_,fac.symm⟩
      have disc := discriminant a b
      rw [hc] at disc
      have bound' : (a+b)^3≤4*f := by
        nlinarith only [disc,mul_nonneg pos.le (sq_nonneg (a-b))]
      by_contra! missing
      exact split t ht src' (a+b) pos hd bound' (sum_mod (t:=z) hc) missing ⟨a-b,disc⟩
    convert! good using 1; ring
  · exact off s (fun t h => family ⟨t,h⟩) src

end OMA.R_oeis_a281789_R1
