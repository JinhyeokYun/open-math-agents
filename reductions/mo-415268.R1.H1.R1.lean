import OMAReductions.R_mo_415268_R1

/-!
For Sun's 4-3-2 conjecture, this pairs denominator valuations 0 and 3 at 5.
H1 is an unconditional consequence of Várilly-Alvarado's squarefree sieve,
Density of rational points on isotrivial rational elliptic surfaces, ANT 5
(2011), Theorem 5.3, applied to n*(N*n^4-m^4). H2 follows from ordinary
Mordell-Weil parity via Lemma 4.1 and Proposition 4.4 of the same paper.
Selmer parity alone does not establish H2. The parent fibre criterion
is OriRune's. The present proof rescales its actual points injectively.
-/
namespace OMA.R_mo_415268_R1_H1_R1

def H1 : Prop := ∀ N : ℕ, 0<N → ∃ j : ℕ, ∀ k : ℕ, k=1 ∨ k=125 →
  ∃ m u g : ℕ, (k*u)%36=1 ∧ (u^2*g)%36=j ∧ N*(k*u)^4=g+m^4 ∧
    Squarefree u ∧ Squarefree g ∧ u.Coprime g ∧ (u*g).Coprime 30

def H2 : Prop := ∀ u g : ℕ, Squarefree u → Squarefree g → u.Coprime g →
  (u*g).Coprime 30 → (fun j : ℕ => ((if j%4=1 then 1 else -1) * (if j%9=5 ∨ j%9=7 then -1 else 1) : ℤ)) ((u^2*g)%36)*jacobiSym (-3) u = -1 →
    ((fun D : ℚ => {P : ℚ × ℚ | P.2^2=P.1^3+D}) ((u^2*g : ℕ) : ℚ)).Infinite

theorem symbol_reciprocal {u : ℕ} (h4 : u%4=1) :
    jacobiSym (-3) u = jacobiSym ((u%3 : ℕ) : ℤ) 3 := by
  rw [jacobiSym.neg 3 (Nat.odd_iff.mpr (by omega)), ZMod.χ₄_nat_one_mod_four h4,
    one_mul]
  change jacobiSym ((3 : ℕ) : ℤ) u = _
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) h4]
  simpa only [Int.natCast_mod, Nat.cast_ofNat] using jacobiSym.mod_left (u : ℤ) 3

/-- The square-index factors in the two progressions have opposite Jacobi signs. -/
theorem denominator_signs {u v : ℕ} (hu : u%36=1) (hv : (125*v)%36=1) :
    jacobiSym (-3) u = 1 ∧ jacobiSym (-3) v = -1 := by
  have hu3 : u%3=1 := by omega
  have hv3 : v%3=2 := by omega
  rw [symbol_reciprocal (show u%4=1 by omega), symbol_reciprocal (show v%4=1 by omega),
    hu3, hv3]
  norm_num

theorem scale_points {A c : ℚ} (hc : c≠0) (hi : ((fun D : ℚ => {P : ℚ × ℚ | P.2^2=P.1^3+D}) A).Infinite) :
    ((fun D : ℚ => {P : ℚ × ℚ | P.2^2=P.1^3+D}) (c^6*A)).Infinite := by
  apply Set.infinite_of_injOn_mapsTo (f:=fun P : ℚ × ℚ => (c^2*P.1,c^3*P.2)) _ _ hi
  · rintro ⟨x,y⟩ _ ⟨x',y'⟩ _ he
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    dsimp at hx hy
    exact Prod.ext (mul_left_cancel₀ (pow_ne_zero _ hc) hx)
      (mul_left_cancel₀ (pow_ne_zero _ hc) hy)
  · rintro ⟨x,y⟩ hp
    change y^2=x^3+A at hp
    change (c^3*y)^2=(c^2*x)^3+c^6*A
    linear_combination c^6*hp

theorem fibre {N k e m u g : ℕ} (denom : (k*u)%36=1) (identity : N*(k*u)^4=g+m^4)
    (freeU : Squarefree u) (freeG : Squarefree g) (he : e^3=k)
    (hi : ((fun D : ℚ => {P : ℚ × ℚ | P.2^2=P.1^3+D}) ((u^2*g : ℕ) : ℚ)).Infinite) :
    ∃ x : ℚ, 0≤x ∧ 0<(N : ℚ)-x^4 ∧ ((fun D : ℚ => {P : ℚ × ℚ | P.2^2=P.1^3+D}) ((N : ℚ)-x^4)).Infinite := by
  have hd : 0<k*u := by have := denom; omega
  have hk : 0<k := Nat.pos_of_ne_zero (fun z => by simp [z] at hd)
  have hepos : 0<e := by
    by_contra h
    have hz : e=0 := by omega
    exact hk.ne' (he.symm.trans (by simp [hz]))
  have hdq : (0 : ℚ)<k*u := by exact_mod_cast hd
  have heq : (0 : ℚ)<e := by exact_mod_cast hepos
  have hgq : (0 : ℚ)<g := by exact_mod_cast Nat.pos_of_ne_zero freeG.ne_zero
  have hid : (N : ℚ)*((k : ℚ)*u)^4=g+(m : ℚ)^4 := by exact_mod_cast identity
  have eqk : (e : ℚ)^3=k := by exact_mod_cast he
  let x : ℚ := m/(k*u)
  have hdiff : (N : ℚ)-x^4=g/((k : ℚ)*u)^4 := by
    dsimp [x]
    rw [div_pow, sub_eq_iff_eq_add, ← add_div, eq_div_iff (pow_ne_zero _ hdq.ne')]
    exact hid
  refine ⟨x, by dsimp [x]; positivity, hdiff.symm ▸ div_pos hgq (pow_pos hdq _), ?_⟩
  have huq : (u : ℚ)≠0 := by exact_mod_cast freeU.ne_zero
  have hkq : (k : ℚ)≠0 := by exact_mod_cast hk.ne'
  have hscale : (N : ℚ)-x^4=((e : ℚ)/(k*u))^6*((u^2*g : ℕ) : ℚ) := by
    rw [hdiff]
    push_cast
    field_simp
    rw [← eqk]
    ring
  rw [hscale]
  exact scale_points (div_ne_zero heq.ne' hdq.ne') hi

theorem main : H1 → H2 → OMA.R_mo_415268_R1.H1 := by
  intro sieve parity n hn _
  obtain ⟨j, rows⟩ := sieve n (by omega)
  obtain ⟨m,u,g,hu,hj,hi,hfu,hfg,hc,hg⟩ := rows 1 (Or.inl rfl)
  obtain ⟨m',v,g',hv,hj',hi',hfv,hfg',hc',hg'⟩ := rows 125 (Or.inr rfl)
  have hs := denominator_signs (by simpa using hu) hv
  suffices H : ∃ x : ℚ, 0≤x ∧ 0<(n : ℚ)-x^4 ∧ ((fun D : ℚ => {P : ℚ × ℚ | P.2^2=P.1^3+D}) ((n : ℚ)-x^4)).Infinite by
    obtain ⟨x,hx,ha,hInf⟩ := H
    exact ⟨x,hx,ha.le,Or.inr (Or.inr hInf)⟩
  let R := (fun j : ℕ => ((if j%4=1 then 1 else -1) * (if j%9=5 ∨ j%9=7 then -1 else 1) : ℤ))
  by_cases h : R j = -1
  · apply fibre hu hi hfu hfg (e:=1) (by decide)
    apply parity _ _ hfu hfg hc hg
    change R _ * _ = _
    rw [hj,hs.1,h,mul_one]
  · have h1 : R j=1 := by dsimp [R] at *; split_ifs at * <;> norm_num at *
    apply fibre hv hi' hfv hfg' (e:=5) (by decide)
    apply parity _ _ hfv hfg' hc' hg'
    change R _ * _ = _
    rw [hj',hs.2,h1,one_mul]

end OMA.R_mo_415268_R1_H1_R1
