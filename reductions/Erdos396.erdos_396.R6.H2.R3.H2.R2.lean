import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3
import Mathlib

-- Credit: @JinhyeokYun
/-
Pass from the original arithmetic progression to all positive centers
n ≤ MT and count their representations n = r x with a finite set of
prime multipliers. A centered divisor-count inequality controls the loss.
For a given x the remaining test is on the multipliers r. It uses the
same neighboring smoothness flags and only the intermediate digit levels.
-/

namespace OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2
open Finset Nat
open scoped Classical

/-- Divisor sampling for arbitrary subsets of an interval. -/
def H1 : Prop := ∀ (X : ℕ) (R B : Finset ℕ),
    (∀ r ∈ R, r.Prime) → B ⊆ range X →
    let W := ∑ r ∈ R, (r:ℝ)⁻¹
    W^2 * B.card ≤ 2*W*(∑ r ∈ R, ((B.filter fun n => r ∣ n+1).card : ℝ)) +
      W*((X:ℝ)+2*R.card)

/-- The averaged test allows every positive center up to MT. The prime
witness divides the common cofactor before the multiplier is chosen.
For a given witness the digit tests concern the fractional parts of
r times the reduced cofactor divided by powers of that prime. -/
def H2 : Prop := ∀ k : ℕ,
    let M := (k+1).factorial * primorial (k+2)
    ∃ (u C L : ℕ) (R : Finset ℕ), 0 < u ∧ k < C ∧
      (∀ r ∈ R, r.Prime ∧ r ≤ C) ∧
      let W := ∑ r ∈ R, (r:ℝ)⁻¹
      0 < W ∧ ∀ T ≥ L,
        let S := (range T).filter fun t =>
          ∀ j ≤ k, ∀ p : ℕ, p.Prime → p ∣ M*(t+1)-1-j → p^u ≤ T
        ∀ i ≤ k,
          let U := fun r : ℕ => (range (M*T/r)).filter fun x =>
            (∀ j ≤ k, ∀ p : ℕ, p.Prime → p ∣ r*(x+1)+i-j → p^u ≤ T) ∧
            ∃ p : ℕ, p.Prime ∧ C < p ∧ p^u ≤ T ∧ p ∣ x+1 ∧
              ∀ j : ℕ, p^(j+3) ≤ T → 2*(r*((x+1)/p) % p^(j+1)) < p^(j+1)
          2*((k:ℝ)+1)*(2*(∑ r ∈ R, ((U r).card:ℝ)) + (↑(M*T):ℝ) + 2*R.card) ≤
            W * S.card

lemma no_carry_digit {p i r x : ℕ} (hi : i < p) (dv : p ∣ x)
    (no : ∀ j : ℕ, 2*((r*x+i) % p^j) < p^j) (j : ℕ) :
    2 * (r*(x/p) % p^(j+1)) < p^(j+1) := by
  have hp : 0 < p := by omega
  let b := p^(j+1)
  let y := r*(x/p)
  have bp : 0 < b := by unfold b; positivity
  have ib : i < p*b := hi.trans_le (Nat.le_mul_of_pos_right _ bp)
  have hi' : p*(y%b)+i < p*b := by
    have l := Nat.mul_le_mul_left p (Nat.succ_le_of_lt (Nat.mod_lt y bp))
    rw [Nat.mul_succ] at l
    omega
  have eq : r*x = p*y := by
    unfold y
    rw [mul_left_comm, Nat.mul_div_cancel' dv]
  have h := no (j+2)
  rw [pow_succ' p (j+1),eq] at h
  change 2*((p*y+i)%(p*b)) < p*b at h
  rw [Nat.add_mod,Nat.mul_mod_mul_left,Nat.mod_eq_of_lt ib,Nat.mod_eq_of_lt hi'] at h
  exact Nat.lt_of_mul_lt_mul_left (show p*(2*(y%b)) < p*b by linarith only [h,Nat.zero_le i])


theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R3.H2 := by
  intro sample test k
  let M := (k+1).factorial * primorial (k+2)
  have hM : k+1 < M := by
    have l : 2 ≤ primorial (k+2) :=
      Nat.le_of_dvd (primorial_pos _) (Nat.prime_two.dvd_primorial_iff.mpr (by omega))
    have h := Nat.mul_le_mul (Nat.self_le_factorial (k+1)) l
    unfold M
    omega
  have mp : 0 < M := by omega
  obtain ⟨u,C,L,R,hu,hC,hR,hW,weight⟩ := test k
  let W := ∑ r ∈ R, (r:ℝ)⁻¹
  refine ⟨u,C,L,hu,?_⟩
  intro T hT
  intro S i hi
  let B := (range (M*T)).filter fun n =>
    (∀ j ≤ k, ∀ p : ℕ, p.Prime → p ∣ n+1+i-j → p^u ≤ T) ∧
    ∃ p : ℕ, p.Prime ∧ C < p ∧ p^u ≤ T ∧ p ∣ n+1 ∧
      ∀ j : ℕ, 2*((n+1+i) % p^j) < p^j
  let A := S.filter fun t => ∃ p : ℕ, p.Prime ∧ C < p ∧ p^u ≤ T ∧
      p ∣ M*(t+1)-1-i ∧ ∀ j : ℕ, 2*((M*(t+1)-1) % p^j) < p^j
  let U := fun r : ℕ => (range (M*T/r)).filter fun x =>
    (∀ j ≤ k, ∀ p : ℕ, p.Prime → p ∣ r*(x+1)+i-j → p^u ≤ T) ∧
    ∃ p : ℕ, p.Prime ∧ C < p ∧ p^u ≤ T ∧ p ∣ x+1 ∧
      ∀ j : ℕ, p^(j+3) ≤ T → 2*(r*((x+1)/p) % p^(j+1)) < p^(j+1)
  have big (t : ℕ) : M ≤ M*(t+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have incl : A.card ≤ B.card := by
    refine card_le_card_of_injOn (fun t => M*(t+1)-1-i-1) ?_ ?_
    · intro t ht
      obtain ⟨ht,p,hp,hpc,ps,d,no⟩ := mem_filter.mp ht
      obtain ⟨lt,h⟩ := mem_filter.mp ht
      have upper : M*(t+1) ≤ M*T := Nat.mul_le_mul_left M (Nat.succ_le_of_lt (mem_range.mp lt))
      have low := big t
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (show M*(t+1)-1-i-1 < M*T by omega),?_⟩
      rw [show M*(t+1)-1-i-1+1=M*(t+1)-1-i by omega,
        show M*(t+1)-1-i+i=M*(t+1)-1 by omega]
      exact ⟨h,p,hp,hpc,ps,d,no⟩
    · intro t _ s _ e
      apply Nat.succ.inj
      apply Nat.eq_of_mul_eq_mul_left mp
      change M*(t+1) = M*(s+1)
      change M*(t+1)-1-i-1 = M*(s+1)-1-i-1 at e
      have a := big t
      have b := big s
      omega
  have each (r : ℕ) (hr : r ∈ R) : (B.filter (fun n => r ∣ n+1)).card ≤ (U r).card := by
    obtain ⟨pr,rc⟩ := hR r hr
    have loc (n : ℕ) (dv : r ∣ n+1) : r*((n+1)/r-1+1) = n+1 := by
      have pos : 0 < (n+1)/r := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) dv) pr.pos
      rw [Nat.sub_add_cancel pos,Nat.mul_div_cancel' dv]
    refine card_le_card_of_injOn (fun n => (n+1)/r-1) ?_ ?_
    · intro n hn
      obtain ⟨hn,dv⟩ := mem_filter.mp hn
      obtain ⟨nn,h,p,hp,hpc,ps,div,no⟩ := mem_filter.mp hn
      have lt : (n+1)/r ≤ M*T/r := Nat.div_le_div_right (Nat.succ_le_of_lt (mem_range.mp nn))
      have pos : 0 < (n+1)/r := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) dv) pr.pos
      have eq := loc n dv
      rw [←eq] at div no
      have pd := (hp.dvd_mul.mp div).resolve_left
        (fun e => hpc.not_ge ((Nat.le_of_dvd pr.pos e).trans rc))
      refine mem_filter.mpr ⟨mem_range.mpr (show (n+1)/r-1 < M*T/r by omega), ?_,
        p,hp,hpc,ps,pd,fun j _ => no_carry_digit (by omega) pd no j⟩
      change ∀ j ≤ k, ∀ p : ℕ, p.Prime → p ∣ r*((n+1)/r-1+1)+i-j → p^u ≤ T
      rwa [eq]
    · intro n hn m hm eq
      have a := loc n (mem_filter.mp hn).2
      have b := loc m (mem_filter.mp hm).2
      change (n+1)/r-1=(m+1)/r-1 at eq
      rw [eq,b] at a
      omega
  have wt := weight T hT i hi
  change 2*((k:ℝ)+1)*(2*(∑ r ∈ R, ((U r).card:ℝ)) + (↑(M*T):ℝ) + 2*R.card) ≤
      W * S.card at wt
  have tk := sample (M*T) R B (fun r hr => (hR r hr).1) (filter_subset ..)
  have inc : (∑ r ∈ R, ((B.filter fun n => r ∣ n+1).card:ℝ)) ≤
      ∑ r ∈ R, ((U r).card:ℝ) := sum_le_sum fun r hr => by exact_mod_cast each r hr
  change 0 < W at hW
  have est : W * B.card ≤ 2*(∑ r ∈ R, ((U r).card:ℝ)) + (↑(M*T):ℝ) + 2*R.card := by
    apply le_of_mul_le_mul_left _ hW
    change W^2 * B.card ≤ 2*W*(∑ r ∈ R, ((B.filter fun n => r ∣ n+1).card:ℝ)) +
      W*((↑(M*T):ℝ)+2*R.card) at tk
    linarith only [tk,mul_le_mul_of_nonneg_left inc hW.le]
  change 2*(k+1)*A.card ≤ S.card
  refine le_trans (Nat.mul_le_mul_left _ incl) ?_
  have done : 2*((k:ℝ)+1)*B.card ≤ (S.card:ℝ) := by
    apply le_of_mul_le_mul_left _ hW
    linarith only [wt,mul_le_mul_of_nonneg_left est (by positivity : 0 ≤ 2*((k:ℝ)+1))]
  exact_mod_cast done

end OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2
