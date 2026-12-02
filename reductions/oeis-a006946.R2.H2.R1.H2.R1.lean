import OMAReductions.R_oeis_a006946_R2_H2_R1

/- Half the words in an even order have odd Hamming weight. After an even mask
   is fixed, every odd rotation cycle can be filled optimally. A nonfree word
   incurs a charge when the next word also lies outside that filling. -/
namespace OMA.R_oeis_a006946_R2_H2_R1_H2_R1
open OMA.S_oeis_a006946
open scoped Classical

def H1 : Prop := ∀ k : ℕ, 18 < k → Odd k →
  2 * indepNum k + binaryNecklaces k ≤ 2^k + 2

def H2 : Prop := ∀ m : ℕ, 16 < m+1 → (m+1)%2=0 →
  let W := Fin (m+1) → Bool
  let R (w : W) : W := Fin.snoc (fun i : Fin m => w i.succ) (w 0)
  let wt (w : W) := ∑ i, (w i).toNat
  let phase (w : W) := (∑ i : Fin (m+1), (i:ℕ)*(w i).toNat)%2=0
  ∃ E : Finset W, (∀ w∈E, wt w%2=0) ∧ (∀ w∈E, R w∈E → R w=w) ∧
    let free (w : W) := wt w%2=1 ∧ ∀ v∈E, ¬deBruijnAdj w v
    let picked (w : W) := wt w%2=1 ∧
      ((∃ t : ℕ, ¬free (R^[t] w) ∧ (∀ k<t, free (R^[k] w)) ∧ t%2=1) ∨
        ((∀ k : ℕ, free (R^[k] w)) ∧ phase w))
    let charge := Finset.univ.filter (fun w : W => wt w%2=1 ∧ ¬free w ∧ ¬picked (R w))
    2^(m+1)+4+2*charge.card ≤ 4*E.card+binaryNecklaces (m+2)

lemma odd_successor {m : ℕ} (e : Even (m+1)) : Odd (m+2) := by
  obtain ⟨a,ha⟩ := e
  exact ⟨a,by omega⟩

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_oeis_a006946_R2_H2_R1.H2 := by
  classical
  let Word (n : ℕ) := Fin n → Bool
  let weight {n : ℕ} (w : Word n) := ∑ i, (w i).toNat
  let front {n : ℕ} (w : Word (n+1)) : Word n := fun i => w i.castSucc
  let back {n : ℕ} (w : Word (n+1)) : Word n := fun i => w i.succ
  let rot {n : ℕ} (w : Word (n+1)) : Word (n+1) := Fin.snoc (back w) (w 0)
  have shift_same_weight {n : ℕ} {u v : Word (n+1)} (hs : shiftsTo u v) (e : weight u=weight v) :
      v=rot u := by
    have overlap : front v=back u := funext fun i => (hs i.val (by have := i.isLt; omega)).symm
    have splitU : weight u=(u 0).toNat+weight (back u) := by simp [weight,back,Fin.sum_univ_succ]
    have splitV : weight v=weight (front v)+(v (Fin.last n)).toNat := by simp [weight,front,Fin.sum_univ_castSucc]
    rw [splitU,splitV,overlap] at e
    have ends : v (Fin.last n)=u 0 := by cases h : v (Fin.last n) <;> cases g : u 0 <;> simp_all
    calc v = Fin.snoc (front v) (v (Fin.last n)) := (@Fin.snoc_init_self n (fun _ => Bool) v).symm
         _ = rot u := by rw [overlap,ends]
  let moment {n : ℕ} (w : Word n) : ℕ := ∑ i : Fin n, (i:ℕ)*(w i).toNat
  have rotation_moment {n : ℕ} (w : Word (n+1)) :
      moment (rot w) + weight w = moment w + (n+1)*(w 0).toNat := by
    have m : moment (rot w) = (∑ i : Fin n, (i:ℕ)*(w i.succ).toNat) + n*(w 0).toNat := by
      simp [moment,rot,back,Fin.sum_univ_castSucc]
    have wt : weight w = (w 0).toNat + ∑ i : Fin n, (w i.succ).toNat := by
      simp [weight,Fin.sum_univ_succ]
    have p : moment w = (∑ i : Fin n, (i:ℕ)*(w i.succ).toNat) + ∑ i : Fin n, (w i.succ).toNat := by
      simp [moment,Fin.sum_univ_succ,Nat.add_mul,Finset.sum_add_distrib]
    rw [m,wt,p]
    ring
  have rotation_weight {n : ℕ} (w : Word (n+1)) : weight (rot w)=weight w := by
    have frontSum : weight (rot w)=(∑ i : Fin n, (w i.succ).toNat)+(w 0).toNat := by
      simp [weight,rot,back,Fin.sum_univ_castSucc]
    rw [frontSum]
    simp [weight,Fin.sum_univ_succ,Nat.add_comm]
  have rotation_parity {n : ℕ} (w : Word (n+1)) (ne : (n+1)%2=0) (wo : weight w%2=1) :
      moment (rot w)%2=0 ↔ ¬moment w%2=0 := by
    have eqn := rotation_moment w
    have even : (n+1)*(w 0).toNat%2=0 := by rw [Nat.mul_mod,ne]; simp
    omega
  let hits {X : Type} (step : X → X) (free : X → Prop) (x : X) : Prop := ∃ k : ℕ, ¬ free (step^[k] x)
  let selected {X : Type} (step : X → X) (free phase : X → Prop) (x : X) : Prop := by
    classical
    exact if h : hits step free x then Nat.find h % 2 = 1 else phase x
  have select_rule {X : Type} (step : X → X) (free phase : X → Prop) (x : X)
      (alt : phase (step x) ↔ ¬phase x) :
      selected step free phase x ↔ free x ∧ ¬selected step free phase (step x) := by
    classical
    by_cases fx : free x
    · have hit : hits step free x ↔ hits step free (step x) := by
        constructor
        · rintro ⟨k,hk⟩
          cases k with
          | zero => exact False.elim (hk fx)
          | succ k => exact ⟨k, by simpa [Function.iterate_succ_apply] using hk⟩
        · rintro ⟨k,hk⟩
          exact ⟨k+1,by simpa [Function.iterate_succ_apply] using hk⟩
      by_cases h : hits step free x
      · have hs := hit.mp h
        have dist : Nat.find h = Nat.find hs + 1 := by
          apply le_antisymm
          · apply Nat.find_min'
            simpa [Function.iterate_succ_apply] using Nat.find_spec hs
          · have spec := Nat.find_spec h
            generalize eqn : Nat.find h = k at spec ⊢
            cases k with
            | zero => exact False.elim (spec fx)
            | succ k =>
              have bound : Nat.find hs ≤ k := Nat.find_min' hs (by simpa [Function.iterate_succ_apply] using spec)
              omega
        simp [selected,fx,h,hs,dist]
        omega
      · have hs := mt hit.mpr h
        simp [selected,fx,h,hs,alt]
    · have hit : hits step free x := ⟨0,fx⟩
      have zero : Nat.find hit=0 := Nat.eq_zero_of_le_zero (Nat.find_min' hit (m:=0) fx)
      simp [selected,fx,hit,zero]
  have select_iff {X : Type} (step : X → X) (free phase : X → Prop) (x : X) :
      selected step free phase x ↔
        (∃ t : ℕ, ¬free (step^[t] x) ∧ (∀ k<t, free (step^[k] x)) ∧ t%2=1) ∨
        ((∀ k : ℕ, free (step^[k] x)) ∧ phase x) := by
    classical
    by_cases h : hits step free x
    · simp only [selected,dif_pos h]
      constructor
      · intro parity
        exact Or.inl ⟨Nat.find h,Nat.find_spec h,fun k hk => not_not.mp (Nat.find_min h hk),parity⟩
      · rintro (⟨t,blocked,prior,odd⟩ | ⟨allFree,_⟩)
        · have le : Nat.find h ≤ t := Nat.find_min' h blocked
          by_cases eqn : t = Nat.find h
          · simpa [eqn] using odd
          · exact False.elim (Nat.find_spec h (prior _ (by omega)))
        · exact False.elim (Nat.find_spec h (allFree _))
    · simp only [selected,dif_neg h]
      have allFree (k : ℕ) : free (step^[k] x) := by
        by_contra bad; exact h ⟨k,bad⟩
      simp [allFree]
  have rotate_injective {n : ℕ} : Function.Injective (@rot n) := by
    intro u v eqn
    ext i
    induction i using Fin.cases with
    | zero => simpa [rot] using congrFun eqn (Fin.last n)
    | succ j => simpa [rot,back] using congrFun eqn j.castSucc
  have odd_shift {n : ℕ} {u v : Word (n+1)} (hu : weight u%2=1) (hv : weight v%2=1)
      (hs : shiftsTo u v) : v=rot u := by
    apply shift_same_weight hs
    have overlap : front v=back u := funext fun i => (hs i.val (by have := i.isLt; omega)).symm
    have a : weight u=(u 0).toNat+weight (back u) := by simp [weight,back,Fin.sum_univ_succ]
    have b : weight v=weight (front v)+(v (Fin.last n)).toNat := by simp [weight,front,Fin.sum_univ_castSucc]
    rw [overlap] at b
    cases x : u 0 <;> cases y : v (Fin.last n) <;> simp [x,y] at a b <;> omega
  have adj_sym {n : ℕ} {u v : Word n} (h : deBruijnAdj u v) : deBruijnAdj v u :=
    ⟨Ne.symm h.1,h.2.symm⟩
  let freeOdd {n : ℕ} (E : Finset (Word n)) (w : Word n) : Prop :=
    weight w%2=1 ∧ ∀ v ∈ E, ¬deBruijnAdj w v
  let oddPart {n : ℕ} (E : Finset (Word (n+1))) : Finset (Word (n+1)) := by
    classical
    exact Finset.univ.filter fun w => weight w%2=1 ∧ selected rot (freeOdd E) (fun v => moment v%2=0) w
  have odd_mem {n : ℕ} {E : Finset (Word (n+1))} {w : Word (n+1)} (hw : w∈oddPart E) :
      weight w%2=1 := by
    classical
    exact (Finset.mem_filter.mp hw).2.1
  have extension_rule {n : ℕ} (hn : (n+1)%2=0) (E : Finset (Word (n+1))) (w : Word (n+1)) :
      w ∈ oddPart E ↔ freeOdd E w ∧ rot w ∉ oddPart E := by
    by_cases ow : weight w%2=1
    · simpa [oddPart,ow,rotation_weight] using
        select_rule rot (freeOdd E) (fun v => moment v%2=0) w (rotation_parity w hn ow)
    · simp [oddPart,freeOdd,ow]
  have extension_independent {n : ℕ} (hn : (n+1)%2=0) {E : Finset (Word (n+1))}
      (he : isIndependent E) : isIndependent (E ∪ oddPart E) := by
    have mixed {u v} (hu : u∈oddPart E) (hv : v∈E) : ¬deBruijnAdj u v :=
      ((extension_rule hn E u).mp hu).1.2 v hv
    have directed {u v} (hu : u∈oddPart E) (hv : v∈oddPart E) (s : shiftsTo u v) : False := by
      have e := odd_shift (odd_mem hu) (odd_mem hv) s
      exact ((extension_rule hn E u).mp hu).2 (e ▸ hv)
    intro u hu v hv adj
    rcases Finset.mem_union.mp hu with hu|hu <;> rcases Finset.mem_union.mp hv with hv|hv
    · exact he u hu v hv adj
    · exact mixed hv hu (adj_sym adj)
    · exact mixed hu hv adj
    · exact adj.2.elim (directed hu hv) (directed hv hu)
  let oddWords (n : ℕ) := Finset.univ.filter (fun w : Word n => weight w%2=1)
  let charges {n : ℕ} (E : Finset (Word (n+1))) : Finset (Word (n+1)) := by
    classical
    exact (oddWords (n+1)).filter fun w => ¬freeOdd E w ∧ rot w∉oddPart E
  have charge_balance {n : ℕ} (hn : (n+1)%2=0) (E : Finset (Word (n+1))) :
      2*(oddPart E).card + (charges E).card = (oddWords (n+1)).card := by
    classical
    let U := oddWords (n+1)
    let K := oddPart E
    let P := U.filter (fun w => rot w ∈ K)
    have member {w : Word (n+1)} : w∈U ↔ weight w%2=1 := by simp [U,oddWords]
    have inside : K ⊆ U := fun w hw => member.mpr (odd_mem hw)
    have unique : Function.Surjective (@rot n) := Finite.surjective_of_injective rotate_injective
    have mapped : P.image rot = K := by
      ext w
      constructor
      · intro hw
        obtain ⟨u,h,rfl⟩ := Finset.mem_image.mp hw
        exact (Finset.mem_filter.mp h).2
      · intro hw
        obtain ⟨u,rfl⟩ := unique w
        exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr
          ⟨member.mpr (by simpa [rotation_weight] using odd_mem hw),hw⟩,rfl⟩
    have size : P.card=K.card := by rw [←mapped,Finset.card_image_of_injective _ rotate_injective]
    have disjoint : Disjoint K P := Finset.disjoint_left.mpr fun w hk hp =>
      ((extension_rule hn E w).mp hk).2 (Finset.mem_filter.mp hp).2
    have rest : charges E=U \ (K ∪ P) := by
      ext w
      simp only [charges,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_union]
      change (w∈U ∧ ¬freeOdd E w ∧ rot w∉K) ↔ w∈U ∧ ¬(w∈K ∨ w∈P)
      have p : w∈P ↔ w∈U ∧ rot w∈K := Finset.mem_filter
      have k : w∈K ↔ freeOdd E w ∧ rot w∉K := extension_rule hn E w
      tauto
    have both : K ∪ P ⊆ U := Finset.union_subset inside (Finset.filter_subset _ _)
    have sum := Finset.card_sdiff_add_card_eq_card both
    rw [←rest,Finset.card_union_of_disjoint disjoint,size] at sum
    change 2*K.card + _ = U.card
    omega
  have odd_card (m : ℕ) : (oddWords (m+1)).card=2^m := by
    classical
    let finish (v : Word m) : Word (m+1) := Fin.snoc v (decide (weight v%2=0))
    have front_ok (v : Word m) : front (finish v)=v := by ext i; simp [front,finish]
    have inj : Function.Injective finish := fun u v eqn => by simpa only [front_ok] using congrArg front eqn
    have split (v : Word (m+1)) : weight v=weight (front v)+(v (Fin.last m)).toNat := by
      simp [weight,front,Fin.sum_univ_castSucc]
    have image : Finset.univ.image finish=oddWords (m+1) := by
      ext w
      simp only [oddWords,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
      constructor
      · rintro ⟨v,rfl⟩
        rw [split,front_ok]
        by_cases h : weight v%2=0 <;> simp [finish,h] <;> omega
      · intro odd
        refine ⟨front w,?_⟩
        have wt := split w
        have last : decide (weight (front w)%2=0)=w (Fin.last m) := by
          cases b : w (Fin.last m) <;> simp [b] at wt ⊢ <;> omega
        unfold finish
        rw [last]
        exact @Fin.snoc_init_self m (fun _ => Bool) w
    rw [←image,Finset.card_image_of_injective _ inj]
    simp [Word]
  have even_rot_ind {m : ℕ} (E : Finset (Word (m+1))) (even : ∀ w∈E,weight w%2=0)
      (mask : ∀ w∈E,rot w∈E → rot w=w) : isIndependent E := by
    have direct {u v} (hu : u∈E) (hv : v∈E) (hs : shiftsTo u v) : v=u := by
      have overlap : front v=back u := funext fun i => (hs i.val (by have := i.isLt; omega)).symm
      have a : weight u=(u 0).toNat+weight (back u) := by simp [weight,back,Fin.sum_univ_succ]
      have b : weight v=weight (front v)+(v (Fin.last m)).toNat := by simp [weight,front,Fin.sum_univ_castSucc]
      rw [overlap] at b
      have eu := even u hu
      have ev := even v hv
      have same : weight u=weight v := by
        cases x : u 0 <;> cases y : v (Fin.last m) <;> simp [x,y] at a b <;> omega
      have r := shift_same_weight hs same
      exact r.trans (mask u hu (r ▸ hv))
    intro u hu v hv ad
    exact ad.2.elim (fun s => ad.1 (direct hu hv s).symm) (fun s => ad.1 (direct hv hu s))
  have score_implies_parent {m : ℕ} (hn : (m+1)%2=0)
      (upper : 2*indepNum (m+2) + binaryNecklaces (m+2) ≤ 2^(m+2)+2)
      (E : Finset (Word (m+1))) (even : ∀ w∈E,weight w%2=0)
      (mask : ∀ w∈E,rot w∈E → rot w=w)
      (score : 2^(m+1)+4+2*(charges E).card ≤ 4*E.card+binaryNecklaces (m+2)) :
      indepNum (m+2)+1 ≤ 2*indepNum (m+1) := by
    classical
    have ind := extension_independent hn (even_rot_ind E even mask)
    have disj : Disjoint E (oddPart E) := Finset.disjoint_left.mpr (by
      intro w he ho; have := even w he; have := odd_mem ho; omega)
    have balance := charge_balance hn E
    rw [odd_card] at balance
    have size : (E ∪ oddPart E).card ≤ indepNum (m+1) := by
      apply le_csSup (s:= {k | ∃ S : Finset (Word (m+1)), isIndependent S ∧ S.card=k})
      · exact ⟨Fintype.card (Word (m+1)),by rintro k ⟨S,_,rfl⟩; exact Finset.card_le_univ S⟩
      · exact ⟨_,ind,rfl⟩
    rw [Finset.card_union_of_disjoint disj] at size
    have powers : (2:ℕ)^(m+2) = 2^m*2*2 := by rw [pow_add]; ring
    rw [powers] at upper
    rw [pow_succ] at score
    omega
  intro upper cert n lower evenN
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have hn : (m+1)%2=0 := by obtain ⟨a,ha⟩ := evenN; omega
  obtain ⟨E,ev,mask,budget⟩ := cert m lower hn
  have larger : 18 < m+2 := by omega
  have oddN := odd_successor evenN
  apply score_implies_parent hn (upper _ larger oddN) E ev mask
  have charges_eq : charges E =
      Finset.univ.filter (fun w : Word (m+1) => weight w%2=1 ∧ ¬freeOdd E w ∧
        ¬(weight (rot w)%2=1 ∧ selected rot (freeOdd E) (fun v => moment v%2=0) (rot w))) := by
    ext w
    simp [charges,oddWords,oddPart]
  rw [charges_eq]
  dsimp only at budget
  convert! budget using 1
  congr 3
  ext w
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,select_iff,rot,back,weight,freeOdd,moment]
  exact Iff.rfl

end OMA.R_oeis_a006946_R2_H2_R1_H2_R1
