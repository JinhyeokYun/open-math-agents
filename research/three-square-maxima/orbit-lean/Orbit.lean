import OMAStatements.S_oeis_a095811

/-! Signed permutation bound for the zero-allowed three-square partition count. -/

namespace ZeroAllowed

abbrev Triple (α : Type) := α × α × α

def sorted (n : ℕ) : Finset (Triple ℕ) :=
  ((Finset.range (n+1) ×ˢ Finset.range (n+1) ×ˢ Finset.range (n+1)).filter
    (fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1^2 + t.2.1^2 + t.2.2^2 = n))

noncomputable def signed (n : ℕ) : Finset (Triple ℤ) :=
  let box := Finset.Icc (-(n:ℤ)) (n:ℤ)
  (box ×ˢ box ×ˢ box).filter fun t => t.1^2+t.2.1^2+t.2.2^2=(n:ℤ)

private def perms (t : Triple ℕ) : Finset (Triple ℕ) :=
  let (x,y,z) := t
  [(x,y,z),(x,z,y),(y,x,z),(y,z,x),(z,x,y),(z,y,x)].toFinset

private def signs (x : ℕ) : Finset ℤ := [(x:ℤ), -(x:ℤ)].toFinset

private def signedVersions (t : Triple ℕ) : Finset (Triple ℤ) :=
  signs t.1 ×ˢ signs t.2.1 ×ˢ signs t.2.2

private def orbit (t : Triple ℕ) := (perms t).biUnion signedVersions

private theorem card_bound {α β : Type} [DecidableEq β] (s : Finset α)
    (f : α → Finset β) (k : ℕ) (h : ∀ x ∈ s, (f x).card ≤ k) :
    (s.biUnion f).card ≤ s.card*k := by
  calc
    _ ≤ ∑ x ∈ s, (f x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ s, k := Finset.sum_le_sum h
    _ = _ := by simp

private theorem orbit_size (t : Triple ℕ) : (orbit t).card ≤ 48 := by
  have hs (x : ℕ) : (signs x).card ≤ 2 := List.toFinset_card_le _
  have hp : (perms t).card ≤ 6 := by
    rcases t with ⟨x,y,z⟩
    exact List.toFinset_card_le _
  calc
    _ ≤ (perms t).card * 8 := by
      apply card_bound
      intro v _
      simp only [signedVersions, Finset.card_product]
      exact Nat.mul_le_mul (hs _) (Nat.mul_le_mul (hs _) (hs _))
    _ ≤ 6*8 := Nat.mul_le_mul_right _ hp
    _ = _ := by decide

private theorem order (x y z : ℕ) :
    ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ a^2+b^2+c^2=x^2+y^2+z^2 ∧
      (x,y,z) ∈ perms (a,b,c) := by
  rcases le_total x y with xy|yx
  · rcases le_total y z with yz|zy
    · exact ⟨x,y,z,xy,yz,rfl,by simp [perms]⟩
    · rcases le_total x z with xz|zx
      · exact ⟨x,z,y,xz,zy,by omega,by simp [perms]⟩
      · exact ⟨z,x,y,zx,xy,by omega,by simp [perms]⟩
  · rcases le_total x z with xz|zx
    · exact ⟨y,x,z,yx,xz,by omega,by simp [perms]⟩
    · rcases le_total y z with yz|zy
      · exact ⟨y,z,x,yz,zx,by omega,by simp [perms]⟩
      · exact ⟨z,y,x,zy,yx,by omega,by simp [perms]⟩

private theorem sign_mem (x : ℤ) : x ∈ signs x.natAbs := by
  simpa [signs] using Int.natAbs_eq x

/-- The actual signed, ordered count is bounded by 48 times the official count. -/
theorem signed_le (n : ℕ) : (signed n).card ≤ 48 * OMA.S_oeis_a095811.r n := by
  have cover : signed n ⊆ (sorted n).biUnion orbit := by
    rintro ⟨x,y,z⟩ h
    have hz : x^2+y^2+z^2=(n:ℤ) := (Finset.mem_filter.mp h).2
    have hp (v : ℤ) : (v.natAbs:ℤ)^2=v^2 := by rw [Int.natCast_natAbs, sq_abs]
    have hn : x.natAbs^2+y.natAbs^2+z.natAbs^2=n := by
      exact_mod_cast (show (x.natAbs:ℤ)^2+(y.natAbs:ℤ)^2+(z.natAbs:ℤ)^2=(n:ℤ) by
        simpa only [hp] using hz)
    obtain ⟨a,b,c,hab,hbc,he,hperm⟩ := order x.natAbs y.natAbs z.natAbs
    have eqn := he.trans hn
    have hc : c ≤ n := by nlinarith [Nat.le_mul_self c]
    apply Finset.mem_biUnion.mpr
    refine ⟨(a,b,c), ?_, Finset.mem_biUnion.mpr ⟨_,hperm,?_⟩⟩
    · simp only [sorted, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega,by omega,by omega⟩,hab,hbc,eqn⟩
    · exact Finset.mk_mem_product (sign_mem x) (Finset.mk_mem_product (sign_mem y) (sign_mem z))
  calc
    _ ≤ ((sorted n).biUnion orbit).card := Finset.card_le_card cover
    _ ≤ (sorted n).card*48 := card_bound _ _ _ fun t _ => orbit_size t
    _ = _ := Nat.mul_comm _ _

/-- Isolates the only Gauss/Hecke input required for the cutoff on each field. -/
theorem conductor_class_bound {n f w h k : ℕ} (count : OMA.S_oeis_a095811.r n = k)
    (gauss_growth : f*(w*h) ≤ (signed n).card) :
    f*(w*h) ≤ 48*k := by
  simpa only [count] using gauss_growth.trans (signed_le n)

#print axioms signed_le
#print axioms conductor_class_bound
end ZeroAllowed
