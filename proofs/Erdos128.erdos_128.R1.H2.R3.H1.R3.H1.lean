import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3_H1_R3

/-!
# Integral selection under a fractional cost bound

Choose a cheapest object, subtract its cost from every remaining cost, and
apply induction. The common denominator can be retained at every step.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R3.H1 := by
  intro V s k H c w hH hw hm
  classical
  induction k generalizing s c with
  | zero => exact ⟨∅, empty_subset _, by simp⟩
  | succ k ih =>
    have hs : s.Nonempty := by
      by_contra! h
      simp [h, Nat.succ_mul] at hm
      omega
    obtain ⟨u, hu, hc⟩ := s.exists_min_image c hs
    have hm' : k * H ≤ ∑ x ∈ s.erase u, w x := by
      have hu' := hw u hu
      rw [Nat.succ_mul, ← add_sum_erase _ w hu] at hm
      omega
    obtain ⟨t, ht, hcard, hcost⟩ :=
      ih (s.erase u) (fun x => c x - c u)
        (fun x hx => hw x (mem_of_mem_erase hx)) hm'
    have hu' : u ∉ t := fun he => (mem_erase.mp (ht he)).1 rfl
    have ht' : t ⊆ s := ht.trans (erase_subset _ _)
    have hct : (∑ x ∈ t, c x) = (∑ x ∈ t, (c x - c u)) + k * c u := by
      calc
        _ = ∑ x ∈ t, (c x - c u + c u) := sum_congr rfl fun x hx =>
              (Nat.sub_add_cancel (hc x (ht' hx))).symm
        _ = _ := by simp [sum_add_distrib, hcard]
    have hcs : (∑ x ∈ s, w x * c x) =
        (∑ x ∈ s.erase u, w x * (c x - c u)) + (∑ x ∈ s, w x) * c u := by
      calc
        _ = ∑ x ∈ s, (w x * (c x - c u) + w x * c u) :=
            sum_congr rfl fun x hx => by rw [← mul_add, Nat.sub_add_cancel (hc x hx)]
        _ = _ := by
          rw [sum_add_distrib, sum_mul, ← add_sum_erase _ (fun x => w x * (c x - c u)) hu]
          simp
    refine ⟨insert u t, insert_subset hu ht', card_insert_of_notMem hu' |>.trans ?_, ?_⟩
    · rw [hcard]
    · rw [sum_insert hu', hct, hcs]
      calc
        _ = H * (∑ x ∈ t, (c x - c u)) + (k + 1) * H * c u := by ring
        _ ≤ _ := Nat.add_le_add hcost (Nat.mul_le_mul_right _ hm)
