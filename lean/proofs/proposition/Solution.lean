import Mathlib
import Target

open scoped BigOperators

private def occursAt {n : ℕ} (a : Fin 4) (σ : Equiv.Perm (Fin n))
    (i j : Fin n) : Prop :=
  Class69AllPermutationsTarget.IsOccurrence (Class69AllPermutationsTarget.R a) σ i j

-- The common shading for the increasing and decreasing patterns in Zhang and Zhao.
private def coreShade : Finset (ℕ × ℕ) := {(1,2), (0,1), (1,1), (2,0)}

private theorem coreShade_eq : Class69AllPermutationsTarget.R (3 : Fin 4) = coreShade := rfl

private def regionConditions {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) : Prop :=
  let lo := min (σ i) (σ j)
  let hi := max (σ i) (σ j)
  (∀ r, r < i → σ r < lo ∨ hi < σ r) ∧
  (∀ r, i < r → r < j → σ r < lo) ∧
  (∀ r, j < r → lo < σ r)

private theorem coreCell_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) (hij : i < j) :
    (∀ r, r ≠ i → r ≠ j → Class69AllPermutationsTarget.box σ i j r ∉ coreShade) ↔ regionConditions σ i j := by
  let lo := min (σ i) (σ j)
  let hi := max (σ i) (σ j)
  have yCell (r : Fin n) (hr₁ : r ≠ i) (hr₂ : r ≠ j) :
      (if σ i < σ r then (1 : ℕ) else 0) + (if σ j < σ r then 1 else 0) =
        if σ r < lo then 0 else if hi < σ r then 2 else 1 := by
    have hn₁ : σ r ≠ σ i := fun h => hr₁ (σ.injective h)
    have hn₂ : σ r ≠ σ j := fun h => hr₂ (σ.injective h)
    rcases le_total (σ i) (σ j) with h | h
    · simp only [lo, hi, min_eq_left h, max_eq_right h]
      rcases lt_or_gt_of_ne hn₁ with h1 | h1
      · simp [h1, not_lt_of_gt h1, not_lt_of_ge (le_trans (le_of_lt h1) h)]
      rcases lt_or_gt_of_ne hn₂ with h2 | h2
      · simp [h1, not_lt_of_gt h1, not_lt_of_gt h2]
      · simp [h1, h2, not_lt_of_gt h1]
    · simp only [lo, hi, min_eq_right h, max_eq_left h]
      rcases lt_or_gt_of_ne hn₂ with h1 | h1
      · simp [h1, not_lt_of_gt h1, not_lt_of_ge (le_trans (le_of_lt h1) h)]
      rcases lt_or_gt_of_ne hn₁ with h2 | h2
      · simp [h1, not_lt_of_gt h1, not_lt_of_gt h2]
      · simp [h1, h2, not_lt_of_gt h1]
  have leftZone (r : Fin n) (hr : r < i) :
      Class69AllPermutationsTarget.box σ i j r ∉ coreShade ↔ σ r < lo ∨ hi < σ r := by
    have hrj : r < j := hr.trans hij
    unfold Class69AllPermutationsTarget.box
    rw [yCell r hr.ne hrj.ne]
    by_cases h₁ : σ r < lo <;> by_cases h₂ : hi < σ r <;>
      simp [coreShade,h₁,h₂,not_lt_of_gt hr,not_lt_of_gt hrj]
  have middleZone (r : Fin n) (hi' : i < r) (hj' : r < j) :
      Class69AllPermutationsTarget.box σ i j r ∉ coreShade ↔ σ r < lo := by
    unfold Class69AllPermutationsTarget.box
    rw [yCell r hi'.ne.symm hj'.ne]
    by_cases h₁ : σ r < lo <;> by_cases h₂ : hi < σ r <;>
      simp [coreShade,h₁,h₂,hi',not_lt_of_gt hj']
  have rightZone (r : Fin n) (hr : j < r) :
      Class69AllPermutationsTarget.box σ i j r ∉ coreShade ↔ lo < σ r := by
    have hri := hij.trans hr
    unfold Class69AllPermutationsTarget.box
    rw [yCell r hri.ne.symm hr.ne.symm]
    have hn : σ r ≠ lo := by
      unfold lo
      rcases le_total (σ i) (σ j) with h|h
      · rw [min_eq_left h]; exact fun e => hri.ne (σ.injective e).symm
      · rw [min_eq_right h]; exact fun e => hr.ne (σ.injective e).symm
    rcases lt_or_gt_of_ne hn with h₁ | h₁ <;> by_cases h₂ : hi < σ r <;>
      simp [coreShade,h₁,h₂,hri,hr,not_lt_of_gt h₁]
  constructor
  · intro h
    exact ⟨fun r hr => (leftZone r hr).mp (h r hr.ne (hr.trans hij).ne),
      fun r h₁ h₂ => (middleZone r h₁ h₂).mp (h r h₁.ne.symm h₂.ne),
      fun r hr => (rightZone r hr).mp (h r (hij.trans hr).ne.symm hr.ne.symm)⟩
  · intro h r h₁ h₂
    rcases lt_or_gt_of_ne h₁ with hr | hr
    · exact (leftZone r hr).mpr (h.1 r hr)
    rcases lt_or_gt_of_ne h₂ with hr' | hr'
    · exact (middleZone r hr hr').mpr (h.2.1 r hr hr')
    · exact (rightZone r hr').mpr (h.2.2 r hr')

private theorem r3_occurs_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    occursAt (3 : Fin 4) σ i j ↔
      i < j ∧ σ i < σ j ∧ regionConditions σ i j := by
  unfold occursAt Class69AllPermutationsTarget.IsOccurrence
  rw [coreShade_eq]
  constructor
  · rintro ⟨hi,hσ,h⟩
    exact ⟨hi,hσ,(coreCell_iff _ _ _ hi).mp h⟩
  · rintro ⟨hi,hσ,h⟩
    exact ⟨hi,hσ,(coreCell_iff _ _ _ hi).mpr h⟩

private def AscMark {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) : Prop :=
  i < j ∧ σ i < σ j ∧ regionConditions σ i j

private def DescMark {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) : Prop :=
  i < j ∧ σ j < σ i ∧ regionConditions σ i j

private theorem asc_regions {n : ℕ} {σ : Equiv.Perm (Fin n)} {i j : Fin n}
    (h : AscMark σ i j) :
    (∀ r, r < i → σ r < σ i ∨ σ j < σ r) ∧
    (∀ r, i < r → r < j → σ r < σ i) ∧
    (∀ r, j < r → σ i < σ r) := by
  simpa only [regionConditions, min_eq_left h.2.1.le, max_eq_right h.2.1.le] using h.2.2

private theorem desc_regions {n : ℕ} {σ : Equiv.Perm (Fin n)} {i j : Fin n}
    (h : DescMark σ i j) :
    (∀ r, r < i → σ r < σ j ∨ σ i < σ r) ∧
    (∀ r, i < r → r < j → σ r < σ j) ∧
    (∀ r, j < r → σ j < σ r) := by
  simpa only [regionConditions, min_eq_right h.2.1.le, max_eq_left h.2.1.le] using h.2.2

private theorem ascMark_same_start {n : ℕ} {σ : Equiv.Perm (Fin n)} {i j k : Fin n}
    (h : AscMark σ i j) (h' : AscMark σ i k) : j = k := by
  rcases lt_trichotomy j k with hm | hm | hm
  · exact (not_lt_of_gt h.2.1 ((asc_regions h').2.1 j h.1 hm)).elim
  · exact hm
  · exact (not_lt_of_gt h'.2.1 ((asc_regions h).2.1 k h'.1 hm)).elim

private theorem ascMark_same_finish {n : ℕ} {σ : Equiv.Perm (Fin n)} {i j k : Fin n}
    (h : AscMark σ i j) (h' : AscMark σ k j) : i = k := by
  have bad (x y : Fin n) (hxy : x < y) (hx : AscMark σ x j) (hy : AscMark σ y j) : False := by
    have hu := (asc_regions hx).2.1 y hxy hy.1
    rcases (asc_regions hy).1 x hxy with h | h
    · exact (not_lt_of_gt hu) h
    · exact (not_lt_of_gt hx.2.1) h
  rcases lt_trichotomy i k with hm | hm | hm
  · exact (bad i k hm h h').elim
  · exact hm
  · exact (bad k i hm h' h).elim

private theorem ascMark_not_crossing {n : ℕ} {σ : Equiv.Perm (Fin n)} {i j k l : Fin n}
    (h : AscMark σ i j) (h' : AscMark σ k l) :
    ¬ (i < k ∧ k < j ∧ j < l) := by
  rintro ⟨hi,hj,hl⟩
  have h₁ := (asc_regions h).2.1 k hi hj
  have h₂ := (asc_regions h').2.1 j hj hl
  exact (not_lt_of_gt h.2.1) (h₂.trans h₁)

private theorem descMark_same_finish {n : ℕ} {σ : Equiv.Perm (Fin n)} {i j k : Fin n}
    (h : DescMark σ i j) (h' : DescMark σ k j) : i = k := by
  rcases lt_trichotomy i k with hm | hm | hm
  · exact (not_lt_of_gt h'.2.1 ((desc_regions h).2.1 k hm h'.1)).elim
  · exact hm
  · exact (not_lt_of_gt h.2.1 ((desc_regions h').2.1 i hm h.1)).elim

private theorem descMark_cannot_chain {n : ℕ} {σ : Equiv.Perm (Fin n)} {i j k : Fin n}
    (h : DescMark σ i j) (h' : DescMark σ j k) : False :=
  not_lt_of_gt h'.2.1 ((desc_regions h).2.2 k h'.1)

private theorem descMark_not_crossing {n : ℕ} {σ : Equiv.Perm (Fin n)} {i j k l : Fin n}
    (h : DescMark σ i j) (h' : DescMark σ k l) :
    ¬ (i < k ∧ k < j ∧ j < l) := by
  rintro ⟨hi,hj,hl⟩
  have h₁ := (desc_regions h).2.1 k hi hj
  have h₂ := (desc_regions h').2.1 j hj hl
  exact (not_lt_of_gt h'.2.1) (h₁.trans h₂)

private theorem find_gap_index {α : Type*} [LinearOrder α] {k : ℕ}
    (v : Fin (k+1) → α) (x : α) (j : Fin (k+1))
    (h₀ : v 0 < x) (hj : x < v j) (hn : ∀ i, v i ≠ x) :
    ∃ p : ℕ, ∃ hp : p+1 < k+1, p+1 ≤ j.val ∧
      v ⟨p, by omega⟩ < x ∧ x < v ⟨p+1, hp⟩ := by
  classical
  let P (i : ℕ) := ∃ hi : i < k+1, x < v ⟨i, hi⟩
  have he : ∃ i, P i := ⟨j.val, j.isLt, hj⟩
  let m := Nat.find he
  have hm : m ≤ j.val := Nat.find_min' he (show P j.val from ⟨j.isLt,hj⟩)
  obtain ⟨hmlt, hmx⟩ := Nat.find_spec he
  have hm0 : m ≠ 0 := by
    intro h
    have heq : (⟨m,hmlt⟩ : Fin (k+1)) = 0 := Fin.ext h
    rw [heq] at hmx
    exact (not_lt_of_gt h₀) hmx
  have hpm : ¬ P (m-1) := Nat.find_min he (by omega)
  have hp' : m-1 < k+1 := by omega
  have hpx : v ⟨m-1,hp'⟩ < x := by
    apply lt_of_le_of_ne _ (hn _)
    exact le_of_not_gt (fun h => hpm ⟨hp',h⟩)
  let p := m-1
  have hp : p+1 = m := by dsimp [p]; omega
  refine ⟨p, by omega, by omega, hpx, ?_⟩
  have heq : (⟨p+1, by omega⟩ : Fin (k+1)) = ⟨m,hmlt⟩ := Fin.ext hp
  simpa only [heq] using hmx

private theorem cycle_step_ofFn {α : Type*} [DecidableEq α] {k : ℕ}
    (v : Fin (k+1) → α) (hv : Function.Injective v)
    (i : ℕ) (hi : i+1 < k+1) :
    (List.ofFn v).formPerm (v ⟨i, by omega⟩) = v ⟨i+1,hi⟩ := by
  have hnodup : (List.ofFn v).Nodup := List.nodup_ofFn.mpr hv
  have hs : i+1 < (List.ofFn v).length := by simpa using hi
  have h := List.formPerm_apply_lt_getElem (List.ofFn v) hnodup i hs
  simpa only [List.getElem_ofFn] using h

private theorem cycle_wrap_ofFn {α : Type*} [DecidableEq α] {k : ℕ}
    (v : Fin (k+1) → α) :
    (List.ofFn v).formPerm (v (Fin.last k)) = v 0 := by
  have hlast (l : List α) (h : l ≠ []) : l.formPerm (l.getLast h) = l.head h := by
    cases l with
    | nil => exact (h rfl).elim
    | cons a tail => exact List.formPerm_apply_getLast a tail
  have hh := hlast (List.ofFn v) (by simp)
  rw [List.getLast_eq_getElem, List.getElem_ofFn, List.head_eq_getElem_zero, List.getElem_ofFn] at hh
  have he : (⟨(List.ofFn v).length-1, by simp⟩ : Fin (k+1)) = Fin.last k := by
    apply Fin.ext
    simp
  rw [he] at hh
  exact hh

private theorem cycle_symm_step_ofFn {α : Type*} [DecidableEq α] {k : ℕ}
    (v : Fin (k+1) → α) (hv : Function.Injective v)
    (i : ℕ) (hi : i+1 < k+1) :
    (List.ofFn v).formPerm.symm (v ⟨i+1,hi⟩) = v ⟨i, by omega⟩ := by
  apply (List.ofFn v).formPerm.injective
  rw [Equiv.apply_symm_apply, cycle_step_ofFn v hv i hi]

private theorem cycle_symm_wrap_ofFn {α : Type*} [DecidableEq α] {k : ℕ}
    (v : Fin (k+1) → α) :
    (List.ofFn v).formPerm.symm (v 0) = v (Fin.last k) := by
  apply (List.ofFn v).formPerm.injective
  rw [Equiv.apply_symm_apply, cycle_wrap_ofFn]

-- Cycle the values on one marked path to produce a marked fan.
private theorem asc_chain_to_desc_fan {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (xs : Fin (k+1) → Fin n)
    (P : ∀ i : Fin k, AscMark σ (xs i.castSucc) (xs i.succ))
    (j : Fin k) :
    DescMark ((List.ofFn xs).formPerm.symm.trans σ) (xs 0) (xs j.succ) := by
  let cycle := (List.ofFn xs).formPerm
  let τ := cycle.symm.trans σ
  have hxs : StrictMono xs := Fin.strictMono_iff_lt_succ.mpr (fun i => (P i).1)
  have hσx : StrictMono (fun i => σ (xs i)) := Fin.strictMono_iff_lt_succ.mpr (fun i => (P i).2.1)
  have hzero : τ (xs 0) = σ (xs (Fin.last k)) := by
    change σ (cycle.symm (xs 0)) = _
    rw [cycle_symm_wrap_ofFn]
  have hnext (i : Fin k) : τ (xs i.succ) = σ (xs i.castSucc) := by
    change σ (cycle.symm (xs i.succ)) = _
    exact congrArg σ (cycle_symm_step_ofFn xs hxs.injective i.val (by have := i.isLt; omega))
  have hstay (r : Fin n) (hr : ¬ ∃ i, xs i = r) : τ r = σ r := by
    change σ (cycle.symm r) = σ r
    congr 1
    apply cycle.injective
    rw [Equiv.apply_symm_apply, List.formPerm_apply_of_notMem]
    exact fun hm => hr ((List.mem_ofFn' _ _).mp hm)
  have hfirst (r : Fin n) (hr : r < xs 0) : ∀ i : ℕ, ∀ hi : i < k+1,
      σ r < σ (xs 0) ∨ σ (xs ⟨i,hi⟩) < σ r := by
    intro i
    induction i with
    | zero =>
      intro hi
      have hh : σ r ≠ σ (xs 0) := fun he => hr.ne (σ.injective he)
      exact lt_or_gt_of_ne hh
    | succ i ih =>
      intro hi
      let q : Fin k := ⟨i,by omega⟩
      rcases ih (by omega) with h | h
      · exact Or.inl h
      have hpos : r < xs q.castSucc := hr.trans_le (hxs.monotone (Fin.zero_le _))
      rcases (asc_regions (P q)).1 r hpos with hn | hn
      · exact ((not_lt_of_gt h) hn).elim
      · exact Or.inr hn
  have hj0 : (0 : Fin (k+1)) < j.succ := Fin.succ_pos j
  have hjlast : j.castSucc < Fin.last k := by
    change j.val < k
    exact j.isLt
  have hdesc : τ (xs j.succ) < τ (xs 0) := by rw [hnext,hzero]; exact hσx hjlast
  refine ⟨hxs hj0,hdesc,?_⟩
  unfold regionConditions
  rw [min_eq_right hdesc.le,max_eq_left hdesc.le,hzero,hnext]
  refine ⟨?_,?_,?_⟩
  · intro r hr
    have hr' : ¬ ∃ i, xs i = r := by
      rintro ⟨i,rfl⟩
      exact (not_lt_of_ge (hxs.monotone (Fin.zero_le _))) hr
    rw [hstay r hr']
    rcases hfirst r hr k (Nat.lt_succ_self k) with hl | hh
    · exact Or.inl (hl.trans_le (hσx.monotone (Fin.zero_le _)))
    · exact Or.inr hh
  · intro r hr hrj
    by_cases hmem : ∃ i, xs i = r
    · obtain ⟨u,rfl⟩ := hmem
      have hu : 0 < u.val := by
        by_contra! hz
        have hu' : u = 0 := Fin.ext (Nat.eq_zero_of_le_zero hz)
        exact hr.ne (congrArg xs hu'.symm)
      let p : Fin k := ⟨u.val-1,by have := u.isLt; omega⟩
      have hpu : p.succ = u := Fin.ext (by dsimp [p]; omega)
      rw [← hpu,hnext]
      have huj : p.succ < j.succ := hxs.lt_iff_lt.mp (by simpa only [hpu] using hrj)
      exact hσx (show p.castSucc < j.castSucc by
        change p.val < j.val
        change p.val+1 < j.val+1 at huj
        omega)
    · rw [hstay r hmem]
      obtain ⟨a,ha,haj,hal,har⟩ := find_gap_index xs r j.succ hr hrj
        (fun u he => hmem ⟨u,he⟩)
      let p : Fin k := ⟨a,by omega⟩
      have hm := (asc_regions (P p)).2.1 r hal har
      apply hm.trans_le
      apply hσx.monotone
      change a ≤ j.val
      change a+1 ≤ j.val+1 at haj
      omega
  · intro r hr
    by_cases hmem : ∃ i, xs i = r
    · obtain ⟨u,rfl⟩ := hmem
      have huj : j.succ < u := hxs.lt_iff_lt.mp hr
      have hu : 0 < u.val := by
        change j.val+1 < u.val at huj
        omega
      let p : Fin k := ⟨u.val-1,by have := u.isLt; omega⟩
      have hpu : p.succ = u := Fin.ext (by dsimp [p]; omega)
      rw [← hpu,hnext]
      exact hσx (show j.castSucc < p.castSucc by
        change j.val < u.val-1
        change j.val+1 < u.val at huj
        omega)
    · rw [hstay r hmem]
      exact (asc_regions (P j)).2.2 r hr

-- The opposite cycle recovers the marked path.
private theorem desc_fan_to_asc_chain {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (xs : Fin (k+1) → Fin n) (hxs : StrictMono xs)
    (Q : ∀ i : Fin k, DescMark σ (xs 0) (xs i.succ))
    (j : Fin k) :
    AscMark ((List.ofFn xs).formPerm.trans σ) (xs j.castSucc) (xs j.succ) := by
  let cycle := (List.ofFn xs).formPerm
  let τ := cycle.trans σ
  have hstep (i : Fin k) : τ (xs i.castSucc) = σ (xs i.succ) := by
    change σ (cycle (xs i.castSucc)) = _
    exact congrArg σ (cycle_step_ofFn xs hxs.injective i.val (by have := i.isLt; omega))
  have hlast : τ (xs (Fin.last k)) = σ (xs 0) := by
    change σ (cycle (xs (Fin.last k))) = _
    rw [cycle_wrap_ofFn]
  have hstay (r : Fin n) (hr : ¬ ∃ i, xs i = r) : τ r = σ r := by
    change σ (cycle r) = σ r
    rw [List.formPerm_apply_of_notMem]
    exact fun h => hr ((List.mem_ofFn' _ _).mp h)
  have hkids : StrictMono (fun i : Fin k => σ (xs i.succ)) := by
    intro a b hab
    exact (desc_regions (Q a)).2.2 _ (hxs (by
      change a.val+1 < b.val+1
      exact Nat.succ_lt_succ hab))
  have hApex (p : Fin (k+1)) :
      τ (xs p) ≤ σ (xs 0) := by
    by_cases hp : p.val < k
    · let q : Fin k := ⟨p.val,hp⟩
      have hq : q.castSucc = p := Fin.ext rfl
      rw [← hq,hstep]
      exact (Q q).2.1.le
    · have hp' : p = Fin.last k := Fin.ext (by have := p.isLt; change p.val = k; omega)
      rw [hp', hlast]
  have hRightLower (p : Fin (k+1)) (hp : j.castSucc < p) :
      σ (xs j.succ) < τ (xs p) := by
    by_cases hp' : p.val < k
    · let q : Fin k := ⟨p.val,hp'⟩
      have hq : q.castSucc = p := Fin.ext rfl
      rw [← hq,hstep]
      exact hkids (show j < q from hp)
    · have he : p = Fin.last k := Fin.ext (by have := p.isLt; change p.val = k; omega)
      rw [he,hlast]
      exact (Q j).2.1
  have hlt : τ (xs j.castSucc) < τ (xs j.succ) := by
    rw [hstep]
    exact hRightLower j.succ (by change j.val < j.val+1; omega)
  refine ⟨hxs (by change j.val < j.val+1; omega),hlt,?_⟩
  unfold regionConditions
  rw [min_eq_left hlt.le,max_eq_right hlt.le,hstep]
  refine ⟨?_,?_,?_⟩
  · intro r hr
    by_cases hmem : ∃ p, xs p = r
    · obtain ⟨p,rfl⟩ := hmem
      have hp : p < j.castSucc := hxs.lt_iff_lt.mp hr
      have hp' : p.val < k := by
        change p.val < j.val at hp
        have := j.isLt
        omega
      let q : Fin k := ⟨p.val,hp'⟩
      have hq : q.castSucc = p := Fin.ext rfl
      rw [← hq,hstep]
      exact Or.inl (hkids (show q < j from hp))
    · rw [hstay r hmem]
      by_cases hbefore : r < xs 0
      · rcases (desc_regions (Q j)).1 r hbefore with h | h
        · exact Or.inl h
        · exact Or.inr ((hApex j.succ).trans_lt h)
      · have h₀ : xs 0 < r := lt_of_le_of_ne (le_of_not_gt hbefore) (fun h => hmem ⟨0,h⟩)
        have hj : 0 < j.val := by
          have hh := hxs.lt_iff_lt.mp (h₀.trans hr)
          change 0 < j.val at hh
          exact hh
        let q : Fin k := ⟨j.val-1,by have := j.isLt; omega⟩
        have hq : q.succ = j.castSucc := Fin.ext (by dsimp [q]; omega)
        have hmid := (desc_regions (Q q)).2.1 r h₀ (by simpa only [hq] using hr)
        exact Or.inl (hmid.trans (hkids (show q < j by change j.val-1 < j.val; omega)))
  · intro r hr₁ hr₂
    have hmem : ¬ ∃ p, xs p = r := by
      rintro ⟨p,rfl⟩
      have h₁ := hxs.lt_iff_lt.mp hr₁
      have h₂ := hxs.lt_iff_lt.mp hr₂
      change j.val < p.val at h₁
      change p.val < j.val+1 at h₂
      omega
    rw [hstay r hmem]
    exact (desc_regions (Q j)).2.1 r
      ((hxs.monotone (Fin.zero_le j.castSucc)).trans_lt hr₁) hr₂
  · intro r hr
    by_cases hmem : ∃ p, xs p = r
    · obtain ⟨p,rfl⟩ := hmem
      exact hRightLower p (hxs.lt_iff_lt.mp ((hxs (show j.castSucc < j.succ by
        change j.val < j.val+1
        omega)).trans hr))
    · rw [hstay r hmem]
      exact (desc_regions (Q j)).2.2 r hr

private structure MarkedBlock (n : ℕ) where
  edges : ℕ
  points : Fin (edges+1) → Fin n
  increasing : StrictMono points

private def leftEndpoint {n : ℕ} (b : MarkedBlock n) := b.points 0
private def rightEndpoint {n : ℕ} (b : MarkedBlock n) := b.points (Fin.last b.edges)

private def BlockMark {n : ℕ} (σ : Equiv.Perm (Fin n)) (fan : Bool)
    (b : MarkedBlock n) (i : Fin b.edges) : Prop :=
  if fan then DescMark σ (leftEndpoint b) (b.points i.succ)
  else AscMark σ (b.points i.castSucc) (b.points i.succ)

-- Disjoint components are ordered or nested inside a gap.
private theorem block_nested_in_gap {n : ℕ} (σ : Equiv.Perm (Fin n)) (fan : Bool)
    (outer inner : MarkedBlock n)
    (ho : ∀ i, BlockMark σ fan outer i)
    (hi : ∀ i, BlockMark σ fan inner i)
    (hd : ∀ p q, outer.points p ≠ inner.points q)
    (hl : leftEndpoint outer < leftEndpoint inner)
    (hr : leftEndpoint inner < rightEndpoint outer) :
    ∃ i : Fin outer.edges, ∀ q,
      outer.points i.castSucc < inner.points q ∧ inner.points q < outer.points i.succ := by
  obtain ⟨i,hi',_,hleft,hright⟩ := find_gap_index outer.points (leftEndpoint inner)
    (Fin.last _) hl hr (fun p => hd p 0)
  let j : Fin outer.edges := ⟨i, by omega⟩
  refine ⟨j, ?_⟩
  have hdis : ¬ outer.points j.succ < rightEndpoint inner := by
    intro hh
    cases fan with
    | false =>
      obtain ⟨p,hp,_,hpl,hpr⟩ := find_gap_index inner.points (outer.points j.succ)
        (Fin.last _) hright hh (fun q h => hd j.succ q h.symm)
      let q : Fin inner.edges := ⟨p, by omega⟩
      have h₁ : AscMark σ (outer.points j.castSucc) (outer.points j.succ) := ho j
      have h₂ : AscMark σ (inner.points q.castSucc) (inner.points q.succ) := hi q
      exact ascMark_not_crossing h₁ h₂
        ⟨hleft.trans_le (inner.increasing.monotone (Fin.zero_le _)),hpl,hpr⟩
    | true =>
      obtain ⟨p,hp,_,_,hpr⟩ := find_gap_index inner.points (outer.points j.succ)
        (Fin.last _) hright hh (fun q h => hd j.succ q h.symm)
      let q : Fin inner.edges := ⟨p, by omega⟩
      have h₁ : DescMark σ (leftEndpoint outer) (outer.points j.succ) := ho j
      have h₂ : DescMark σ (leftEndpoint inner) (inner.points q.succ) := hi q
      exact descMark_not_crossing h₁ h₂ ⟨hl,hright,hpr⟩
  have hf : rightEndpoint inner < outer.points j.succ :=
    lt_of_le_of_ne (le_of_not_gt hdis) (Ne.symm (hd j.succ (Fin.last _)))
  intro q
  exact ⟨hleft.trans_le (inner.increasing.monotone (Fin.zero_le _)),
    (inner.increasing.monotone (Fin.le_last _)).trans_lt hf⟩

-- Follow unique predecessors to recover the first position of a path.
private noncomputable def pathRoot {n : ℕ} (R : Fin n → Fin n → Prop)
    (hr : ∀ a b, R a b → a < b) (x : Fin n) : Fin n := by
  classical
  exact if h : ∃ p, R p x then
    pathRoot R hr (Classical.choose h)
  else x
termination_by x.val
decreasing_by
  exact hr _ _ (Classical.choose_spec h)

private theorem pathRoot_at_root {n : ℕ} {R : Fin n → Fin n → Prop}
    (hr : ∀ a b, R a b → a < b) (x : Fin n) (hx : ¬ ∃ p, R p x) :
    pathRoot R hr x = x := by
  unfold pathRoot
  rw [dite_eq_right hx]

private theorem pathRoot_step {n : ℕ} {R : Fin n → Fin n → Prop}
    (hr : ∀ a b, R a b → a < b)
    (ht : ∀ a b x, R a x → R b x → a = b)
    {x y : Fin n} (h : R x y) :
    pathRoot R hr y = pathRoot R hr x := by
  classical
  have he : ∃ p, R p y := ⟨x,h⟩
  have hp := Classical.choose_spec he
  have hex : Classical.choose he = x := ht _ _ _ hp h
  conv_lhs => rw [pathRoot]
  rw [dite_eq_left he, hex]

private theorem pathRoot_le {n : ℕ} {R : Fin n → Fin n → Prop}
    (hr : ∀ a b, R a b → a < b)
    (ht : ∀ a b x, R a x → R b x → a = b)
    (x : Fin n) :
    pathRoot R hr x ≤ x := by
  classical
  suffices h : ∀ i, ∀ x : Fin n, x.val = i → pathRoot R hr x ≤ x from h x.val x rfl
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro x hx
    by_cases he : ∃ p, R p x
    · obtain ⟨p,hp⟩ := he
      rw [pathRoot_step hr ht hp]
      have hlt := hr _ _ hp
      exact (ih p.val (by simpa [← hx] using hlt) p rfl).trans hlt.le
    · rw [pathRoot_at_root hr x he]

private theorem pathRoot_no_pred {n : ℕ} {R : Fin n → Fin n → Prop}
    (hr : ∀ a b, R a b → a < b)
    (ht : ∀ a b x, R a x → R b x → a = b)
    (x : Fin n) :
    ¬ ∃ p, R p (pathRoot R hr x) := by
  classical
  suffices h : ∀ i, ∀ x : Fin n, x.val = i → ¬ ∃ p, R p (pathRoot R hr x) from h x.val x rfl
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro x hx
    by_cases he : ∃ p, R p x
    · obtain ⟨p,hp⟩ := he
      rw [pathRoot_step hr ht hp]
      have hlt := hr _ _ hp
      exact ih p.val (by simpa [← hx] using hlt) p rfl
    · rw [pathRoot_at_root hr x he]
      exact he

private theorem sorted_fiber_has_edges {n k : ℕ} {R : Fin n → Fin n → Prop}
    (hr : ∀ a b, R a b → a < b)
    (hin : ∀ a b x, R a x → R b x → a = b)
    (hout : ∀ x a b, R x a → R x b → a = b)
    (r : Fin n) (hr₀ : pathRoot R hr r = r)
    (xs : Fin (k+1) → Fin n) (hxs : StrictMono xs)
    (hmem : ∀ i, pathRoot R hr (xs i) = r)
    (hcover : ∀ y, pathRoot R hr y = r → ∃ i, xs i = y) :
    ∀ i : Fin k, R (xs i.castSucc) (xs i.succ) := by
  have hhead : xs 0 = r := by
    obtain ⟨i,hi⟩ := hcover r hr₀
    have hle := hxs.monotone (Fin.zero_le i)
    rw [hi] at hle
    have hroot := pathRoot_le hr hin (xs 0)
    rw [hmem] at hroot
    exact le_antisymm hle hroot
  have hchain : ∀ j : ℕ, ∀ hj : j+1 < k+1,
      R (xs ⟨j,by omega⟩) (xs ⟨j+1,hj⟩) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      let v : Fin (k+1) := ⟨j+1,hj⟩
      have hne : xs v ≠ r := by
        rw [← hhead]
        exact (hxs (show 0 < v by change 0 < j+1; omega)).ne'
      have hp : ∃ y, R y (xs v) := by
        by_contra h
        have hroot := pathRoot_at_root hr (xs v) h
        exact hne (hroot.symm.trans (hmem v))
      obtain ⟨y,hy⟩ := hp
      have hry : pathRoot R hr y = r := (pathRoot_step hr hin hy).symm.trans (hmem v)
      obtain ⟨i,rfl⟩ := hcover y hry
      have hiv := hxs.lt_iff_lt.mp (hr _ _ hy)
      have hil : i.val ≤ j := by change i.val < j+1 at hiv; omega
      have hie : i.val = j := by
        by_contra! h
        have hi : i.val < j := by omega
        have he := ih i.val hi (by omega)
        have heq : xs ⟨i.val+1, by omega⟩ = xs v := hout _ _ _ he hy
        have hvEq := hxs.injective heq
        have hh := congrArg Fin.val hvEq
        change i.val+1 = j+1 at hh
        omega
      have hindex : i = (⟨j,by omega⟩ : Fin (k+1)) := Fin.ext hie
      rwa [← hindex]
  intro i
  exact hchain i.val (by have := i.isLt; omega)

private noncomputable def blockOfSet {n : ℕ} (s : Finset (Fin n)) (hs : 0 < s.card) :
    MarkedBlock n :=
  let h : s.card = s.card-1+1 := by omega
  ⟨s.card-1, s.orderEmbOfFin h, (s.orderEmbOfFin h).strictMono⟩

private theorem blockOfSet_range {n : ℕ} (s : Finset (Fin n)) (hs : 0 < s.card) :
    Set.range (blockOfSet s hs).points = s :=
  Finset.range_orderEmbOfFin _ _

private theorem blockOfSet_leftEndpoint {n : ℕ} (s : Finset (Fin n)) (hs : 0 < s.card)
    (a : Fin n) (ha : a ∈ s) (h : ∀ x ∈ s, a ≤ x) :
    leftEndpoint (blockOfSet s hs) = a := by
  let b := blockOfSet s hs
  have hR : Set.range b.points = s := blockOfSet_range s hs
  have hap : a ∈ Set.range b.points := by rwa [hR]
  obtain ⟨j,hj⟩ := hap
  have hle := b.increasing.monotone (Fin.zero_le j)
  change b.points 0 ≤ b.points j at hle
  rw [hj] at hle
  have hm : b.points 0 ∈ s := by rw [← Finset.mem_coe, ← hR]; exact ⟨0,rfl⟩
  exact le_antisymm hle (h _ hm)

private def PairwiseDisjointSets {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ s ∈ F, ∀ u ∈ F, s ≠ u → Disjoint s u

private noncomputable def AscBlockFamily {n : ℕ} (R : Fin n → Fin n → Prop)
    (hR : ∀ a b, R a b → a < b) : Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ.image (fun r : Fin n =>
    Finset.univ.filter (fun x => pathRoot R hR x = r))).filter (fun s => 2 ≤ s.card)

private theorem ascBlock_family_disjoint {n : ℕ} (R : Fin n → Fin n → Prop)
    (hR : ∀ a b, R a b → a < b) :
    PairwiseDisjointSets (AscBlockFamily R hR) := by
  classical
  intro s hs u hu hne
  obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hs).1
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu).1
  rw [Finset.disjoint_left]
  intro x hx hy
  have h : r = q := ((Finset.mem_filter.mp hx).2).symm.trans ((Finset.mem_filter.mp hy).2)
  subst q
  exact hne rfl

private theorem ascBlock_family_edges {n : ℕ} {R : Fin n → Fin n → Prop}
    (hR : ∀ a b, R a b → a < b)
    (hin : ∀ a b x, R a x → R b x → a = b)
    (hout : ∀ x a b, R x a → R x b → a = b)
    {s : Finset (Fin n)} (hs : s ∈ AscBlockFamily R hR) (hsp : 0 < s.card) :
    let b := blockOfSet s hsp
    ∀ i : Fin b.edges, R (b.points i.castSucc) (b.points i.succ) := by
  classical
  dsimp only
  obtain ⟨r,_,hr⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hs).1
  have hx (x : Fin n) : x ∈ s ↔ pathRoot R hR x = r := by rw [← hr]; simp
  let b := blockOfSet s hsp
  have hRange : Set.range b.points = s := blockOfSet_range s hsp
  have hmem (i : Fin (b.edges+1)) : pathRoot R hR (b.points i) = r := by
    apply (hx _).mp
    rw [← Finset.mem_coe, ← hRange]
    exact ⟨i,rfl⟩
  have hr₀ : pathRoot R hR r = r := by
    have h := pathRoot_no_pred hR hin (b.points 0)
    rw [hmem] at h
    exact pathRoot_at_root hR _ h
  apply sorted_fiber_has_edges hR hin hout r hr₀ b.points b.increasing hmem
  intro y hy
  have hy' := (hx y).mpr hy
  rw [← Finset.mem_coe, ← hRange] at hy'
  exact hy'

private theorem ascBlock_family_cover {n : ℕ} {R : Fin n → Fin n → Prop}
    (hR : ∀ a b, R a b → a < b)
    (hin : ∀ a b x, R a x → R b x → a = b)
    (hout : ∀ x a b, R x a → R x b → a = b)
    (x y : Fin n) (hxy : R x y) :
    ∃ s ∈ AscBlockFamily R hR, ∃ h : 0 < s.card,
      let b := blockOfSet s h
      ∃ i : Fin b.edges, b.points i.castSucc = x ∧ b.points i.succ = y := by
  classical
  let r := pathRoot R hR x
  let s := Finset.univ.filter (fun v : Fin n => pathRoot R hR v = r)
  have hxs : x ∈ s := by simp [s,r]
  have hys : y ∈ s := by simp [s,r,pathRoot_step hR hin hxy]
  have hlt := hR _ _ hxy
  have hs2 : 2 ≤ s.card := by
    have hh : {x,y} ⊆ s := Finset.insert_subset_iff.mpr ⟨hxs, Finset.singleton_subset_iff.mpr hys⟩
    have hc := Finset.card_le_card hh
    simpa [Finset.card_insert_of_notMem, hlt.ne] using hc
  have hs : s ∈ AscBlockFamily R hR := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩, hs2⟩
  let h : 0 < s.card := by omega
  let b := blockOfSet s h
  have hr : Set.range b.points = s := blockOfSet_range s h
  have hxx : x ∈ Set.range b.points := by rwa [hr]
  have hyy : y ∈ Set.range b.points := by rwa [hr]
  obtain ⟨i,hi⟩ := hxx
  obtain ⟨j,hj⟩ := hyy
  have hh : i < j := b.increasing.lt_iff_lt.mp (by rwa [hi,hj])
  have hi' : i.val < b.edges := by have := j.isLt; change i.val < j.val at hh; omega
  let q : Fin b.edges := ⟨i.val,hi'⟩
  have he : q.castSucc = i := Fin.ext rfl
  have hq : R x (b.points q.succ) := by
    have hp := ascBlock_family_edges hR hin hout hs h q
    rwa [he,hi] at hp
  refine ⟨s,hs,h,q,?_⟩
  exact ⟨he ▸ hi, hout _ _ _ hq hxy⟩

private noncomputable def descChildren {n : ℕ} (R : Fin n → Fin n → Prop)
    (r : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun y => R r y)

private noncomputable def DescBlockFamily {n : ℕ} (R : Fin n → Fin n → Prop) :
    Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ.filter (fun r => (descChildren R r).Nonempty)).image
    (fun r => insert r (descChildren R r))

private theorem mem_descChildren {n : ℕ} {R : Fin n → Fin n → Prop} {r y : Fin n} :
    y ∈ descChildren R r ↔ R r y := by
  classical
  simp [descChildren]

private theorem descBlock_disjoint {n : ℕ} {R : Fin n → Fin n → Prop}
    (hin : ∀ a b x, R a x → R b x → a = b)
    (hchain : ∀ a b c, R a b → R b c → False) :
    PairwiseDisjointSets (DescBlockFamily R) := by
  classical
  intro A hA B hB hneq
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hB
  have han : (descChildren R a).Nonempty := (Finset.mem_filter.mp ha).2
  have hbn : (descChildren R b).Nonempty := (Finset.mem_filter.mp hb).2
  obtain ⟨a',haa'⟩ := han
  obtain ⟨b',hbb'⟩ := hbn
  rw [Finset.disjoint_left]
  intro x hx hy
  have hEq : a = b := by
    rcases Finset.mem_insert.mp hx with hxa | hxa <;>
      rcases Finset.mem_insert.mp hy with hxb | hxb
    · exact hxa.symm.trans hxb
    · subst x
      exact (hchain _ _ _ (mem_descChildren.mp hxb) (mem_descChildren.mp haa')).elim
    · subst x
      exact (hchain _ _ _ (mem_descChildren.mp hxa) (mem_descChildren.mp hbb')).elim
    · exact hin _ _ _ (mem_descChildren.mp hxa) (mem_descChildren.mp hxb)
  subst b
  exact hneq rfl

private theorem descBlock_family_edges {n : ℕ} {R : Fin n → Fin n → Prop}
    (hR : ∀ a b, R a b → a < b)
    {s : Finset (Fin n)} (hs : s ∈ DescBlockFamily R) (hsp : 0 < s.card) :
    let b := blockOfSet s hsp
    ∀ i : Fin b.edges, R (leftEndpoint b) (b.points i.succ) := by
  classical
  dsimp only
  obtain ⟨r,hr,he₁⟩ := Finset.mem_image.mp hs
  have hhead : leftEndpoint (blockOfSet s hsp) = r := by
    apply blockOfSet_leftEndpoint
    · rw [← he₁]; exact Finset.mem_insert_self _ _
    · intro v hv
      rw [← he₁,Finset.mem_insert] at hv
      rcases hv with rfl | hv
      · exact le_rfl
      · exact (hR _ _ (mem_descChildren.mp hv)).le
  intro i
  rw [hhead]
  let b := blockOfSet s hsp
  have hRange : Set.range b.points = s := blockOfSet_range s hsp
  have hi : b.points i.succ ∈ s := by rw [← Finset.mem_coe, ← hRange]; exact ⟨i.succ,rfl⟩
  have hj : b.points i.succ ∈ insert r (descChildren R r) :=
    (congrArg (fun s' => b.points i.succ ∈ s') he₁).mpr hi
  rcases Finset.mem_insert.mp hj with he | he
  · exact ((b.increasing (Fin.succ_pos i)).ne (hhead.trans he.symm)).elim
  · exact mem_descChildren.mp he

private theorem descBlock_family_cover {n : ℕ} {R : Fin n → Fin n → Prop}
    (hR : ∀ a b, R a b → a < b) (x y : Fin n) (hxy : R x y) :
    ∃ s ∈ DescBlockFamily R, ∃ h : 0 < s.card,
      let b := blockOfSet s h
      ∃ i : Fin b.edges, leftEndpoint b = x ∧ b.points i.succ = y := by
  classical
  let s := insert x (descChildren R x)
  have hys : y ∈ s := Finset.mem_insert_of_mem (mem_descChildren.mpr hxy)
  have hs : s ∈ DescBlockFamily R := by
    refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, mem_descChildren.mpr hxy⟩
  let hp : 0 < s.card := Finset.card_pos.mpr ⟨y,hys⟩
  let b := blockOfSet s hp
  have hh : leftEndpoint b = x := by
    apply blockOfSet_leftEndpoint
    · exact Finset.mem_insert_self _ _
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact le_rfl
      · exact (hR _ _ (mem_descChildren.mp hv)).le
  have he : Set.range b.points = s := blockOfSet_range _ _
  have hy : y ∈ Set.range b.points := by rwa [he]
  obtain ⟨i,hi⟩ := hy
  have hin : i.val ≠ 0 := fun hi₀ => by
    have hei : i = 0 := Fin.ext hi₀
    rw [hei] at hi
    exact (hR _ _ hxy).ne (hh.symm.trans hi)
  let j : Fin b.edges := ⟨i.val-1, by have := i.isLt; omega⟩
  have hj : j.succ = i := Fin.ext (by dsimp [j]; omega)
  exact ⟨s,hs,hp,j,hh,hj.symm ▸ hi⟩

private def BlocksDisjoint {α : Type*} [DecidableEq α] (blocks : Finset (List α)) : Prop :=
  ∀ l ∈ blocks, ∀ r ∈ blocks, l ≠ r → Disjoint l.toFinset r.toFinset

private theorem block_unique {α : Type*} [DecidableEq α] {blocks : Finset (List α)}
    (h : BlocksDisjoint blocks) {a : α} {l r : List α}
    (hl : l ∈ blocks) (hr : r ∈ blocks) (hla : a ∈ l) (hra : a ∈ r) : l = r := by
  by_contra! hne
  exact Finset.disjoint_left.mp (h l hl r hr hne) (List.mem_toFinset.mpr hla)
    (List.mem_toFinset.mpr hra)

private noncomputable def blockMove {α : Type*} [DecidableEq α]
    (blocks : Finset (List α)) (inverse : Bool) (a : α) : α := by
  classical
  exact if h : ∃ l ∈ blocks, a ∈ l then
    if inverse then (Classical.choose h).formPerm.symm a else (Classical.choose h).formPerm a
    else a

private theorem blockMove_of_mem {α : Type*} [DecidableEq α]
    {blocks : Finset (List α)} (h : BlocksDisjoint blocks)
    (inverse : Bool) (a : α) (l : List α) (hl : l ∈ blocks) (ha : a ∈ l) :
    blockMove blocks inverse a = if inverse then l.formPerm.symm a else l.formPerm a := by
  classical
  have he : ∃ r ∈ blocks, a ∈ r := ⟨l,hl,ha⟩
  have hu := Classical.choose_spec he
  unfold blockMove
  rw [dite_eq_left he, block_unique h hu.1 hl hu.2 ha]

private theorem blockMove_of_outside {α : Type*} [DecidableEq α]
    (blocks : Finset (List α)) (inv : Bool) (a : α)
    (ha : ∀ l ∈ blocks, a ∉ l) : blockMove blocks inv a = a := by
  classical
  have hn : ¬ ∃ l ∈ blocks, a ∈ l := by
    rintro ⟨l,hl,hm⟩
    exact ha _ hl hm
  unfold blockMove
  rw [dite_eq_right hn]

private theorem blockMove_leftInv {α : Type*} [DecidableEq α]
    {blocks : Finset (List α)} (h : BlocksDisjoint blocks)
    (a : α) : blockMove blocks true (blockMove blocks false a) = a := by
  classical
  by_cases ha : ∃ l ∈ blocks, a ∈ l
  · obtain ⟨l,hl,ha⟩ := ha
    rw [blockMove_of_mem h false a l hl ha]
    simp only [Bool.false_eq_true, ite_false]
    have hm := List.formPerm_apply_mem_of_mem ha
    rw [blockMove_of_mem h true _ l hl hm]
    simp
  · have hh : ∀ l ∈ blocks, a ∉ l := fun l hl hm => ha ⟨l,hl,hm⟩
    rw [blockMove_of_outside _ _ _ hh, blockMove_of_outside _ _ _ hh]

private theorem blockMove_rightInv {α : Type*} [DecidableEq α]
    {blocks : Finset (List α)} (h : BlocksDisjoint blocks)
    (a : α) : blockMove blocks false (blockMove blocks true a) = a := by
  classical
  by_cases ha : ∃ l ∈ blocks, a ∈ l
  · obtain ⟨l,hl,ha⟩ := ha
    rw [blockMove_of_mem h true a l hl ha]
    simp only [ite_true]
    have hm : l.formPerm.symm a ∈ l := by
      apply List.mem_of_formPerm_apply_mem
      simpa using ha
    rw [blockMove_of_mem h false _ l hl hm]
    simp
  · have hh : ∀ l ∈ blocks, a ∉ l := fun l hl hm => ha ⟨l,hl,hm⟩
    rw [blockMove_of_outside _ _ _ hh, blockMove_of_outside _ _ _ hh]

private noncomputable def blockPerm {α : Type*} [DecidableEq α]
    {blocks : Finset (List α)} (h : BlocksDisjoint blocks) : Equiv.Perm α :=
  ⟨blockMove blocks false, blockMove blocks true, blockMove_leftInv h, blockMove_rightInv h⟩

private def familyLists {n : ℕ} (F : Finset (Finset (Fin n))) : Finset (List (Fin n)) :=
  F.image Finset.sort

private theorem familyLists_disjoint {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : PairwiseDisjointSets F) : BlocksDisjoint (familyLists F) := by
  intro a ha b hb hab
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
  have hne : s ≠ t := fun h => hab (congrArg Finset.sort h)
  simpa only [Finset.sort_toFinset] using hF s hs t ht hne

private theorem blockOfSet_sort {n : ℕ} (s : Finset (Fin n)) (h : 0 < s.card) :
    List.ofFn (blockOfSet s h).points = s.sort := by
  rw [List.ofFn_eq_map]
  apply Finset.listMap_orderEmbOfFin_finRange

private theorem blockOfSet_point_mem {n : ℕ} (s : Finset (Fin n)) (h : 0 < s.card)
    (p : Fin ((blockOfSet s h).edges+1)) : (blockOfSet s h).points p ∈ s :=
  Finset.orderEmbOfFin_mem _ _ _

private theorem move_in_block {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : PairwiseDisjointSets F) (fan : Bool)
    (s : Finset (Fin n)) (hs : s ∈ F) (hsp : 0 < s.card) (a : Fin n) (ha : a ∈ s) :
    blockMove (familyLists F) (!fan) a =
      if fan then (List.ofFn (blockOfSet s hsp).points).formPerm a
      else (List.ofFn (blockOfSet s hsp).points).formPerm.symm a := by
  have hlist : s.sort ∈ familyLists F := Finset.mem_image.mpr ⟨s,hs,rfl⟩
  rw [blockMove_of_mem (familyLists_disjoint hF) _ _ _ hlist ((Finset.mem_sort (· ≤ ·)).mpr ha),
    blockOfSet_sort]
  cases fan <;> rfl

private theorem move_stays_in_block {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : PairwiseDisjointSets F) (fan : Bool) (s : Finset (Fin n)) (hs : s ∈ F)
    (a : Fin n) (ha : a ∈ s) :
    blockMove (familyLists F) (!fan) a ∈ s := by
  let hsp : 0 < s.card := Finset.card_pos.mpr ⟨a,ha⟩
  rw [move_in_block hF fan s hs hsp a ha,blockOfSet_sort]
  have hl : a ∈ s.sort := (Finset.mem_sort (· ≤ ·)).mpr ha
  cases fan with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    apply (Finset.mem_sort (· ≤ ·)).mp
    apply List.mem_of_formPerm_apply_mem
    simpa only [Equiv.apply_symm_apply] using hl
  | true =>
    simp only [ite_true]
    exact (Finset.mem_sort (· ≤ ·)).mp (List.formPerm_apply_mem_of_mem hl)

private def BlockGap {n : ℕ} (b : MarkedBlock n) (p : Fin b.edges) (x : Fin n) : Prop :=
  b.points p.castSucc < x ∧ x < b.points p.succ

private noncomputable def singleMove {n : ℕ} (b : MarkedBlock n) (fan : Bool) : Equiv.Perm (Fin n) :=
  if fan then (List.ofFn b.points).formPerm else (List.ofFn b.points).formPerm.symm

-- When a value crosses a gap it lies above every original value inside that gap.
private theorem cut_move_control {n : ℕ} (b : MarkedBlock n) (p : Fin b.edges)
    (σ : Equiv.Perm (Fin n)) (fan : Bool) (h : ∀ i, BlockMark σ fan b i)
    (q : Fin (b.edges+1)) :
    (∀ z, BlockGap b p z →
        (b.points q < z ↔ singleMove b fan (b.points q) < z)) ∨
      ∀ z, BlockGap b p z → σ z < σ (singleMove b fan (b.points q)) := by
  have hside (q : Fin (b.edges+1)) (z : Fin n) (hz : BlockGap b p z) :
      b.points q < z ↔ q.val ≤ p.val := by
    constructor
    · intro hq
      by_contra! hf
      have he : p.succ ≤ q := by change p.val+1 ≤ q.val; omega
      exact (not_lt_of_ge (hz.2.le.trans (b.increasing.monotone he))) hq
    · intro hp
      exact (b.increasing.monotone (show q ≤ p.castSucc from hp)).trans_lt hz.1
  cases fan with
  | false =>
    have hchain (i : Fin b.edges) : AscMark σ (b.points i.castSucc) (b.points i.succ) := h i
    have hmono : StrictMono (fun q => σ (b.points q)) :=
      Fin.strictMono_iff_lt_succ.mpr (fun i => (hchain i).2.1)
    by_cases hq : q.val = 0
    · right
      have he : q = 0 := Fin.ext hq
      subst q
      simp only [singleMove,Bool.false_eq_true,ite_false,cycle_symm_wrap_ofFn]
      intro z hz
      exact ((asc_regions (hchain p)).2.1 z hz.1 hz.2).trans_le
        (hmono.monotone (Fin.le_last _))
    · let i : Fin b.edges := ⟨q.val-1,by have := q.isLt; omega⟩
      have hi : i.succ = q := Fin.ext (by dsimp [i]; omega)
      rw [← hi]
      have he : singleMove b false (b.points i.succ) = b.points i.castSucc := by
        exact cycle_symm_step_ofFn b.points b.increasing.injective i.val (by have := i.isLt; omega)
      rw [he]
      by_cases hip : i = p
      · right
        intro z hz
        rw [hip]
        exact (asc_regions (hchain p)).2.1 z hz.1 hz.2
      · left
        intro z hz
        rw [hside _ _ hz, hside _ _ hz]
        have hh : i.val ≠ p.val := fun e => hip (Fin.ext e)
        change i.val+1 ≤ p.val ↔ i.val ≤ p.val
        omega
  | true =>
    have hfan (i : Fin b.edges) : DescMark σ (leftEndpoint b) (b.points i.succ) := h i
    by_cases hq : q.val < b.edges
    · let i : Fin b.edges := ⟨q.val,hq⟩
      have hi : i.castSucc = q := Fin.ext rfl
      rw [← hi]
      have he : singleMove b true (b.points i.castSucc) = b.points i.succ := by
        exact cycle_step_ofFn b.points b.increasing.injective i.val (by have := i.isLt; omega)
      rw [he]
      by_cases hip : i = p
      · right
        intro z hz
        rw [hip]
        exact (desc_regions (hfan p)).2.1 z
          ((b.increasing.monotone (Fin.zero_le p.castSucc)).trans_lt hz.1) hz.2
      · left
        intro z hz
        rw [hside _ _ hz,hside _ _ hz]
        have hh : i.val ≠ p.val := fun e => hip (Fin.ext e)
        change i.val ≤ p.val ↔ i.val+1 ≤ p.val
        omega
    · have hq' : q = Fin.last b.edges := Fin.ext (by have := q.isLt; change q.val = b.edges; omega)
      subst q
      simp only [singleMove,ite_true,cycle_wrap_ofFn]
      right
      intro z hz
      exact ((desc_regions (hfan p)).2.1 z
        ((b.increasing.monotone (Fin.zero_le p.castSucc)).trans_lt hz.1) hz.2).trans
          (hfan p).2.1

private theorem block_move_controls_other {n : ℕ} (s t : MarkedBlock n)
    (σ : Equiv.Perm (Fin n)) (fan : Bool)
    (hs : ∀ i, BlockMark σ fan s i) (ht : ∀ i, BlockMark σ fan t i)
    (hd : ∀ i j, s.points i ≠ t.points j) (p : Fin (t.edges+1)) :
    let r := t.points p
    let u := singleMove t fan r
    (∀ q, r < s.points q ↔ u < s.points q) ∨
      ((∀ q, σ (s.points q) < σ u) ∧
        (∀ q w, ¬ (s.points q < r ∧ r < s.points w))) := by
  dsimp only
  have hu : ∃ j, t.points j = singleMove t fan (t.points p) := by
    have hr : t.points p ∈ List.ofFn t.points := (List.mem_ofFn' _ _).mpr ⟨p,rfl⟩
    apply (List.mem_ofFn' _ _).mp
    cases fan with
    | false =>
      simp only [singleMove,Bool.false_eq_true,ite_false]
      apply List.mem_of_formPerm_apply_mem
      simpa using hr
    | true =>
      simp only [singleMove,ite_true]
      exact List.formPerm_apply_mem_of_mem hr
  obtain ⟨j,hj⟩ := hu
  have hd0 : leftEndpoint s ≠ leftEndpoint t := hd 0 0
  rcases lt_or_gt_of_ne hd0 with hh | hh
  · by_cases h : rightEndpoint s < leftEndpoint t
    · left
      intro q
      have hf (i : Fin (t.edges+1)) : s.points q < t.points i :=
        ((s.increasing.monotone (Fin.le_last _)).trans_lt h).trans_le
          (t.increasing.monotone (Fin.zero_le _))
      rw [← hj]
      exact iff_of_false (not_lt_of_gt (hf p)) (not_lt_of_gt (hf j))
    · have h' : leftEndpoint t < rightEndpoint s :=
        lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (hd (Fin.last _) 0))
      obtain ⟨i,hi⟩ := block_nested_in_gap σ fan s t hs ht hd hh h'
      left
      intro q
      rw [← hj]
      by_cases hqi : q ≤ i.castSucc
      · have hf (k : Fin (t.edges+1)) : s.points q < t.points k :=
          (s.increasing.monotone hqi).trans_lt (hi k).1
        exact iff_of_false (not_lt_of_gt (hf p)) (not_lt_of_gt (hf j))
      · have he : i.succ ≤ q := by change ¬ q.val ≤ i.val at hqi; change i.val+1 ≤ q.val; omega
        have hf (k : Fin (t.edges+1)) : t.points k < s.points q :=
          (hi k).2.trans_le (s.increasing.monotone he)
        exact iff_of_true (hf p) (hf j)
  · by_cases h : rightEndpoint t < leftEndpoint s
    · left
      intro q
      have hf (i : Fin (t.edges+1)) : t.points i < s.points q :=
        ((t.increasing.monotone (Fin.le_last _)).trans_lt h).trans_le
          (s.increasing.monotone (Fin.zero_le _))
      rw [← hj]
      exact iff_of_true (hf p) (hf j)
    · have h' : leftEndpoint s < rightEndpoint t :=
        lt_of_le_of_ne (le_of_not_gt h) (hd 0 (Fin.last _))
      obtain ⟨i,hi⟩ := block_nested_in_gap σ fan t s ht hs
        (fun a b h => hd b a h.symm) hh h'
      rcases cut_move_control t i σ fan ht p with ho | hv
      · exact Or.inl (fun q => ho _ (hi q))
      · refine Or.inr ⟨fun q => hv _ (hi q), ?_⟩
        intro q w hr
        by_cases hp : p ≤ i.castSucc
        · exact (not_lt_of_gt ((t.increasing.monotone hp).trans_lt (hi q).1)) hr.1
        · have he : i.succ ≤ p := by change ¬ p.val ≤ i.val at hp; change i.val+1 ≤ p.val; omega
          exact (not_lt_of_gt ((hi w).2.trans_le (t.increasing.monotone he))) hr.2

private def ValidBlocks {n : ℕ} (σ : Equiv.Perm (Fin n)) (fan : Bool)
    (F : Finset (Finset (Fin n))) : Prop :=
  ∀ s ∈ F, 2 ≤ s.card ∧ ∀ h : 0 < s.card, ∀ i, BlockMark σ fan (blockOfSet s h) i

private noncomputable def familyMove {n : ℕ} {F : Finset (Finset (Fin n))}
    (hd : PairwiseDisjointSets F) (fan : Bool) : Equiv.Perm (Fin n) :=
  if fan then blockPerm (familyLists_disjoint hd) else (blockPerm (familyLists_disjoint hd)).symm

private theorem familyMove_apply {n : ℕ} {F : Finset (Finset (Fin n))}
    (hd : PairwiseDisjointSets F) (fan : Bool) (x : Fin n) :
    familyMove hd fan x = blockMove (familyLists F) (!fan) x := by
  cases fan <;> rfl

private theorem singleMove_inside {n : ℕ} (s : Finset (Fin n)) (hs : 0 < s.card)
    (fan : Bool) (x : Fin n) (hx : x ∈ s) :
    singleMove (blockOfSet s hs) fan x ∈ s := by
  rw [show singleMove (blockOfSet s hs) fan x =
      if fan then s.sort.formPerm x else s.sort.formPerm.symm x by
    unfold singleMove
    rw [blockOfSet_sort]
    cases fan <;> rfl]
  have hm := (Finset.mem_sort (· ≤ ·)).mpr hx
  apply (Finset.mem_sort (· ≤ ·)).mp
  cases fan with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    apply List.mem_of_formPerm_apply_mem
    simpa only [Equiv.apply_symm_apply] using hm
  | true =>
    simp only [ite_true]
    exact List.formPerm_apply_mem_of_mem hm

private theorem singleMove_outside {n : ℕ} (s : Finset (Fin n)) (hs : 0 < s.card)
    (fan : Bool) (x : Fin n) (hx : x ∉ s) :
    singleMove (blockOfSet s hs) fan x = x := by
  unfold singleMove
  rw [blockOfSet_sort]
  have h : s.sort.formPerm x = x := List.formPerm_apply_of_notMem
    (fun hm => hx ((Finset.mem_sort (· ≤ ·)).mp hm))
  cases fan
  · simp only [Bool.false_eq_true,ite_false]
    apply s.sort.formPerm.injective
    rw [Equiv.apply_symm_apply,h]
  · simpa only [ite_true] using h

private theorem familyMove_agrees {n : ℕ} {F : Finset (Finset (Fin n))}
    (hd : PairwiseDisjointSets F) (fan : Bool) {s : Finset (Fin n)} (hs : s ∈ F)
    (hp : 0 < s.card) {x : Fin n} (hx : x ∈ s) :
    familyMove hd fan x = singleMove (blockOfSet s hp) fan x := by
  rw [familyMove_apply, move_in_block hd fan s hs hp x hx]
  cases fan <;> rfl

private theorem familyMove_sameSide_or_large {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {fan : Bool} {F : Finset (Finset (Fin n))}
    (hd : PairwiseDisjointSets F) (hF : ValidBlocks σ fan F)
    {s : Finset (Fin n)} (hs : s ∈ F) (r : Fin n) (hr : r ∉ s) :
    let u := familyMove hd fan r
    (u ∉ s ∧ (∀ x ∈ s, r < x ↔ u < x)) ∨
      ((∀ x ∈ s, σ x < σ u) ∧ (∀ x ∈ s, ∀ y ∈ s, ¬ (x < r ∧ r < y))) := by
  classical
  dsimp only
  by_cases hother : ∃ t ∈ F, r ∈ t
  · obtain ⟨t,ht,hrt⟩ := hother
    have hne : s ≠ t := fun h => hr (h ▸ hrt)
    let hsp : 0 < s.card := by have := (hF s hs).1; omega
    let htp : 0 < t.card := by have := (hF t ht).1; omega
    let b := blockOfSet s hsp
    let c := blockOfSet t htp
    have hrangeS : Set.range b.points = s := blockOfSet_range s hsp
    have hrangeT : Set.range c.points = t := blockOfSet_range t htp
    have hpRange : r ∈ Set.range c.points := by rwa [hrangeT]
    obtain ⟨p,hp⟩ := hpRange
    have he : familyMove hd fan r = singleMove c fan r := familyMove_agrees hd fan ht htp hrt
    have hdis : ∀ i j, b.points i ≠ c.points j := by
      intro i j h
      have h₁ := blockOfSet_point_mem s hsp i
      have h₂ := blockOfSet_point_mem t htp j
      rw [h] at h₁
      exact Finset.disjoint_left.mp (hd s hs t ht hne) h₁ h₂
    have ho := block_move_controls_other b c σ fan ((hF s hs).2 hsp)
      ((hF t ht).2 htp) hdis p
    dsimp only at ho
    rw [hp,← he] at ho
    rcases ho with h | ⟨h,hm⟩
    · refine Or.inl ⟨?_,?_⟩
      · have hmem : familyMove hd fan r ∈ t := by
          rw [familyMove_apply]
          exact move_stays_in_block hd fan t ht r hrt
        exact fun hn => Finset.disjoint_left.mp (hd s hs t ht hne) hn hmem
      · intro x hx
        have hx' : x ∈ Set.range b.points := by rwa [hrangeS]
        obtain ⟨q,rfl⟩ := hx'
        exact h q
    · refine Or.inr ⟨?_,?_⟩
      · intro x hx
        have hx' : x ∈ Set.range b.points := by rwa [hrangeS]
        obtain ⟨q,rfl⟩ := hx'
        exact h q
      · intro x hx y hy
        have hx' : x ∈ Set.range b.points := by rwa [hrangeS]
        have hy' : y ∈ Set.range b.points := by rwa [hrangeS]
        obtain ⟨q,rfl⟩ := hx'
        obtain ⟨w,rfl⟩ := hy'
        exact hm q w
  · have hfix : familyMove hd fan r = r := by
      rw [familyMove_apply]
      apply blockMove_of_outside
      intro l hl hrl
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hl
      exact hother ⟨t,ht,(Finset.mem_sort (· ≤ ·)).mp hrl⟩
    rw [hfix]
    exact Or.inl ⟨hr,fun _ _ => Iff.rfl⟩

-- All components can rotate together and preserve the required region inequalities.
private theorem validBlocks_flip {n : ℕ} {F : Finset (Finset (Fin n))}
    {σ : Equiv.Perm (Fin n)} {fan : Bool}
    (hd : PairwiseDisjointSets F) (hF : ValidBlocks σ fan F) :
    ValidBlocks ((familyMove hd fan).trans σ) (!fan) F := by
  intro s hs
  refine ⟨(hF s hs).1,?_⟩
  intro hp i
  let b := blockOfSet s hp
  let τ := (singleMove b fan).trans σ
  let ρ := (familyMove hd fan).trans σ
  have hτ : BlockMark τ (!fan) b i := by
    cases fan
    · exact asc_chain_to_desc_fan σ b.points ((hF s hs).2 hp) i
    · exact desc_fan_to_asc_chain σ b.points b.increasing ((hF s hs).2 hp) i
  have hsame (x : Fin n) (hx : x ∈ s) : ρ x = τ x :=
    congrArg σ (familyMove_agrees hd fan hs hp hx)
  have hside (r : Fin n) (hr : r ∉ s) :
      (∃ u ∉ s, (∀ x ∈ s, r < x ↔ u < x) ∧ ρ r = τ u) ∨
        ((∀ x ∈ s, τ x < ρ r) ∧ (∀ x ∈ s, ∀ y ∈ s, ¬ (x < r ∧ r < y))) := by
    rcases familyMove_sameSide_or_large hd hF hs r hr with ⟨hn,h⟩ | ⟨h,hpos⟩
    · left
      refine ⟨familyMove hd fan r,hn,h,?_⟩
      change σ (familyMove hd fan r) = σ (singleMove b fan (familyMove hd fan r))
      rw [singleMove_outside s hp fan _ hn]
    · right
      refine ⟨?_,hpos⟩
      intro x hx
      change σ (singleMove b fan x) < σ (familyMove hd fan r)
      exact h _ (singleMove_inside s hp fan x hx)
  have hregion (a z : Fin n) (ha : a ∈ s) (hz : z ∈ s) (hreg : regionConditions τ a z) :
      regionConditions ρ a z := by
    unfold regionConditions
    rw [hsame a ha, hsame z hz]
    refine ⟨?_,?_,?_⟩
    · intro r hr
      by_cases hmem : r ∈ s
      · rw [hsame r hmem]
        exact hreg.1 r hr
      · rcases hside r hmem with ⟨u,_,heq,hh⟩ | ⟨hlarge,_⟩
        · rw [hh]
          exact hreg.1 u ((heq a ha).mp hr)
        · exact Or.inr (max_lt_iff.mpr ⟨hlarge a ha,hlarge z hz⟩)
    · intro r har hrz
      by_cases hmem : r ∈ s
      · rw [hsame r hmem]
        exact hreg.2.1 r har hrz
      · rcases hside r hmem with ⟨u,hu,heq,hh⟩ | ⟨_,hbad⟩
        · rw [hh]
          have hua : a < u := lt_of_le_of_ne
            (le_of_not_gt (fun h => har.asymm ((heq a ha).mpr h)))
            (fun he => hu (he ▸ ha))
          exact hreg.2.1 u hua ((heq z hz).mp hrz)
        · exact (hbad a ha z hz ⟨har,hrz⟩).elim
    · intro r hz'
      by_cases hmem : r ∈ s
      · rw [hsame r hmem]
        exact hreg.2.2 r hz'
      · rcases hside r hmem with ⟨u,hu,heq,hh⟩ | ⟨hlarge,_⟩
        · rw [hh]
          have hzu : z < u := lt_of_le_of_ne
            (le_of_not_gt (fun h => hz'.asymm ((heq z hz).mpr h)))
            (fun he => hu (he ▸ hz))
          exact hreg.2.2 u hzu
        · exact (min_le_left _ _).trans_lt (hlarge a ha)
  cases fan
  · change DescMark ρ (leftEndpoint b) (b.points i.succ)
    have h : DescMark τ (leftEndpoint b) (b.points i.succ) := hτ
    have ha : leftEndpoint b ∈ s := blockOfSet_point_mem s hp 0
    have hz := blockOfSet_point_mem s hp i.succ
    exact ⟨h.1,by rw [hsame _ ha,hsame _ hz]; exact h.2.1,hregion _ _ ha hz h.2.2⟩
  · change AscMark ρ (b.points i.castSucc) (b.points i.succ)
    have h : AscMark τ (b.points i.castSucc) (b.points i.succ) := hτ
    have ha := blockOfSet_point_mem s hp i.castSucc
    have hz := blockOfSet_point_mem s hp i.succ
    exact ⟨h.1,by rw [hsame _ ha,hsame _ hz]; exact h.2.1,hregion _ _ ha hz h.2.2⟩

private def blockPair {n : ℕ} (fan : Bool) (b : MarkedBlock n) (i : Fin b.edges) :
    Fin n × Fin n :=
  (b.points (if fan then 0 else i.castSucc), b.points i.succ)

private def BlockEdge {n : ℕ} (fan : Bool) (F : Finset (Finset (Fin n)))
    (p : Fin n × Fin n) : Prop :=
  ∃ s ∈ F, ∃ hp : 0 < s.card, ∃ i : Fin (blockOfSet s hp).edges,
    blockPair fan (blockOfSet s hp) i = p

private theorem blockPair_mem {n : ℕ} (fan : Bool) (s : Finset (Fin n)) (hp : 0 < s.card)
    (i : Fin (blockOfSet s hp).edges) :
    (blockPair fan (blockOfSet s hp) i).1 ∈ s ∧ (blockPair fan (blockOfSet s hp) i).2 ∈ s :=
  ⟨blockOfSet_point_mem s hp _,blockOfSet_point_mem s hp _⟩

private theorem BlockEdge_contained {n : ℕ} {fan : Bool} {F : Finset (Finset (Fin n))}
    {x y : Fin n} (h : BlockEdge fan F (x,y)) :
    ∃ t ∈ F, x ∈ t ∧ y ∈ t := by
  obtain ⟨s,hs,hp,i,he⟩ := h
  have h := blockPair_mem fan s hp i
  rw [he] at h
  exact ⟨s,hs,h⟩

private theorem cover_block_of_edge_inclusion {n : ℕ}
    {F G : Finset (Finset (Fin n))} (fan : Bool)
    (hG : PairwiseDisjointSets G) (hsize : ∀ s ∈ F, 2 ≤ s.card)
    (hin : ∀ p, BlockEdge fan F p → BlockEdge fan G p)
    (s : Finset (Fin n)) (hs : s ∈ F) :
    ∃ t ∈ G, s ⊆ t := by
  let hp : 0 < s.card := by have := hsize s hs; omega
  let b := blockOfSet s hp
  have he : 0 < b.edges := by dsimp [b,blockOfSet]; have := hsize s hs; omega
  let i : Fin b.edges := ⟨0,he⟩
  have h₀ : ∃ t ∈ G, b.points 0 ∈ t ∧ b.points i.succ ∈ t := by
    have hh : blockPair fan b i = (b.points 0,b.points i.succ) := by cases fan <;> rfl
    exact BlockEdge_contained (hin _ ⟨s,hs,hp,i,hh⟩)
  obtain ⟨t,ht,hm,_⟩ := h₀
  have uniq (u : Finset (Fin n)) (hu : u ∈ G) (x : Fin n) (hxt : x ∈ t) (hxu : x ∈ u) :
      u = t := by
    by_contra! hn
    exact Finset.disjoint_left.mp (hG u hu t ht hn) hxu hxt
  have htall (q : Fin (b.edges+1)) : b.points q ∈ t := by
    cases fan with
    | true =>
      by_cases hn : q.val = 0
      · have hq : q = 0 := Fin.ext hn
        simpa only [hq] using hm
      · let j : Fin b.edges := ⟨q.val-1,by have := q.isLt; omega⟩
        have eq : j.succ = q := Fin.ext (by dsimp [j]; omega)
        have hEdge : BlockEdge true F (b.points 0,b.points j.succ) := ⟨s,hs,hp,j,rfl⟩
        obtain ⟨u,hu,h₁,h₂⟩ := BlockEdge_contained (hin _ hEdge)
        have h' := uniq u hu _ hm h₁
        rwa [eq,h'] at h₂
    | false =>
      suffices H : ∀ a : ℕ, ∀ h : a < b.edges+1, b.points ⟨a,h⟩ ∈ t by
        exact H q.val q.isLt
      intro a
      induction a with
      | zero => intro h; exact hm
      | succ a ih =>
        intro h
        let j : Fin b.edges := ⟨a, by omega⟩
        have hEdge : BlockEdge false F (b.points j.castSucc,b.points j.succ) := ⟨s,hs,hp,j,rfl⟩
        obtain ⟨u,hu,h₁,h₂⟩ := BlockEdge_contained (hin _ hEdge)
        have h' := uniq u hu _ (ih (by omega)) h₁
        rwa [h'] at h₂
  refine ⟨t,ht,?_⟩
  intro x hx
  have hx' : x ∈ Set.range b.points := by rw [blockOfSet_range]; exact hx
  obtain ⟨q,rfl⟩ := hx'
  exact htall q

-- The selected marks determine the family of disjoint components.
private theorem blockFamilies_eq_of_edges {n : ℕ} {F G : Finset (Finset (Fin n))}
    (fan : Bool) (hF : PairwiseDisjointSets F) (hG : PairwiseDisjointSets G)
    (hsF : ∀ s ∈ F, 2 ≤ s.card) (hsG : ∀ s ∈ G, 2 ≤ s.card)
    (he : ∀ p, BlockEdge fan F p ↔ BlockEdge fan G p) :
    F = G := by
  have subsetOne {F G : Finset (Finset (Fin n))}
      (hF : PairwiseDisjointSets F) (hG : PairwiseDisjointSets G)
      (hsF : ∀ s ∈ F, 2 ≤ s.card) (hsG : ∀ s ∈ G, 2 ≤ s.card)
      (he : ∀ p, BlockEdge fan F p ↔ BlockEdge fan G p) : F ⊆ G := by
    intro s hs
    obtain ⟨t,ht,hst⟩ := cover_block_of_edge_inclusion fan hG hsF (fun p => (he p).mp) s hs
    obtain ⟨u,hu,htu⟩ := cover_block_of_edge_inclusion fan hF hsG (fun p => (he p).mpr) t ht
    have hsu : s = u := by
      by_contra! hn
      have hne : s.Nonempty := Finset.card_pos.mp (by have := hsF s hs; omega)
      obtain ⟨x,hx⟩ := hne
      exact Finset.disjoint_left.mp (hF s hs u hu hn) hx (htu (hst hx))
    have heq : s = t := Finset.Subset.antisymm hst (by rwa [hsu])
    rwa [heq]
  exact Finset.Subset.antisymm (subsetOne hF hG hsF hsG he)
    (subsetOne hG hF hsG hsF (fun p => (he p).symm))

private def StyleMark {n : ℕ} (σ : Equiv.Perm (Fin n)) (fan : Bool)
    (p : Fin n × Fin n) : Prop :=
  if fan then DescMark σ p.1 p.2 else AscMark σ p.1 p.2

private theorem style_blockPair {n : ℕ} (σ : Equiv.Perm (Fin n)) (fan : Bool)
    (b : MarkedBlock n) (i : Fin b.edges) :
    StyleMark σ fan (blockPair fan b i) ↔ BlockMark σ fan b i := by
  cases fan <;> rfl

private noncomputable def styleMarks {n : ℕ} (σ : Equiv.Perm (Fin n)) (fan : Bool) :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter (StyleMark σ fan)

private noncomputable def encodeMarks {n : ℕ} (fan : Bool) (F : Finset (Finset (Fin n))) :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter (BlockEdge fan F)

private theorem mem_encodeMarks {n : ℕ} (fan : Bool) (F : Finset (Finset (Fin n)))
    (p : Fin n × Fin n) : p ∈ encodeMarks fan F ↔ BlockEdge fan F p := by
  classical
  simp [encodeMarks]

private theorem encodeMarks_subset {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {fan : Bool} {F : Finset (Finset (Fin n))} (hF : ValidBlocks σ fan F) :
    encodeMarks fan F ⊆ styleMarks σ fan := by
  classical
  intro p hp
  obtain ⟨s,hs,hq,i,rfl⟩ := (mem_encodeMarks _ _ _).mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (style_blockPair _ _ _ _).mpr ((hF s hs).2 hq i)⟩

private theorem descBlock_card₂ {n : ℕ} {R : Fin n → Fin n → Prop}
    (hR : ∀ a b, R a b → a < b) {s : Finset (Fin n)} (hs : s ∈ DescBlockFamily R) :
    2 ≤ s.card := by
  classical
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hr).2
  have hne := (hR _ _ (mem_descChildren.mp hx)).ne
  have h : {r,x} ⊆ insert r (descChildren R r) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.mem_insert_self _ _
    · have e : z = x := Finset.mem_singleton.mp hz
      rw [e]
      exact Finset.mem_insert_of_mem hx
  have hv := Finset.card_le_card h
  simpa [hne] using hv

private theorem blocks_for_marks {n : ℕ} (σ : Equiv.Perm (Fin n)) (fan : Bool)
    (M : Finset (Fin n × Fin n)) (hM : M ⊆ styleMarks σ fan) :
    ∃ F, PairwiseDisjointSets F ∧ ValidBlocks σ fan F ∧ encodeMarks fan F = M := by
  classical
  let R (x y : Fin n) : Prop := (x,y) ∈ M
  have hl (x y : Fin n) (he : R x y) : StyleMark σ fan (x,y) :=
    (Finset.mem_filter.mp (hM he)).2
  have hR : ∀ a b, R a b → a < b := by
    intro a b hab
    have h := hl a b hab
    cases fan <;> exact h.1
  cases fan with
  | false =>
    have hin (a b x : Fin n) (ha : R a x) (hb : R b x) : a = b :=
      ascMark_same_finish (hl a x ha) (hl b x hb)
    have hout (x a b : Fin n) (ha : R x a) (hb : R x b) : a = b :=
      ascMark_same_start (hl x a ha) (hl x b hb)
    let F := AscBlockFamily R hR
    refine ⟨F,ascBlock_family_disjoint _ _,?_,?_⟩
    · intro s hs
      refine ⟨(Finset.mem_filter.mp hs).2,?_⟩
      intro hp i
      exact hl _ _ (ascBlock_family_edges hR hin hout hs hp i)
    · ext ⟨x,y⟩
      rw [mem_encodeMarks]
      constructor
      · rintro ⟨s,hs,hp,i,h⟩
        have he : R ((blockPair false (blockOfSet s hp) i).1) ((blockPair false (blockOfSet s hp) i).2) :=
          ascBlock_family_edges hR hin hout hs hp i
        rwa [h] at he
      · intro h
        obtain ⟨s,hs,hp,i,ha,hb⟩ := ascBlock_family_cover hR hin hout x y h
        exact ⟨s,hs,hp,i,Prod.ext ha hb⟩
  | true =>
    have hin (a b x : Fin n) (ha : R a x) (hb : R b x) : a = b :=
      descMark_same_finish (hl a x ha) (hl b x hb)
    have hchain (a b c : Fin n) (ha : R a b) (hb : R b c) : False :=
      descMark_cannot_chain (hl a b ha) (hl b c hb)
    let F := DescBlockFamily R
    refine ⟨F,descBlock_disjoint hin hchain,?_,?_⟩
    · intro s hs
      refine ⟨descBlock_card₂ hR hs,?_⟩
      intro hp i
      exact hl _ _ (descBlock_family_edges hR hs hp i)
    · ext ⟨x,y⟩
      rw [mem_encodeMarks]
      constructor
      · rintro ⟨s,hs,hp,i,h⟩
        have he : R ((blockPair true (blockOfSet s hp) i).1) ((blockPair true (blockOfSet s hp) i).2) :=
          descBlock_family_edges hR hs hp i
        rwa [h] at he
      · intro h
        obtain ⟨s,hs,hp,i,ha,hb⟩ := descBlock_family_cover hR x y h
        exact ⟨s,hs,hp,i,Prod.ext ha hb⟩

private theorem encodeMarks_card {n : ℕ}
    {F : Finset (Finset (Fin n))} (hF : PairwiseDisjointSets F) (fan other : Bool) :
    (encodeMarks fan F).card = (encodeMarks other F).card := by
  classical
  let b (s : Finset (Fin n)) := Fin (s.card - 1)
  let edge (style : Bool) (si : (s : F) × b s.val) :
      {p // p ∈ encodeMarks style F} := by
    have hp : 0 < si.1.val.card := by have := si.2.isLt; dsimp [b] at *; omega
    let q := blockOfSet si.1.val hp
    exact ⟨blockPair style q si.2, (mem_encodeMarks _ _ _).mpr
      ⟨si.1.val,si.1.property,hp,si.2,rfl⟩⟩
  have hb (style : Bool) : Function.Bijective (edge style) := by
    constructor
    · rintro ⟨s,i⟩ ⟨t,j⟩ hh
      have hh' := congrArg Subtype.val hh
      have h₁ : 0 < s.val.card := by have := i.isLt; dsimp [b] at *; omega
      have h₂ : 0 < t.val.card := by have := j.isLt; dsimp [b] at *; omega
      change blockPair style (blockOfSet s.val h₁) i = blockPair style (blockOfSet t.val h₂) j at hh'
      have hst : s = t := by
        apply Subtype.ext
        by_contra! hne
        have hs := (blockPair_mem style s.val h₁ i).2
        have ht := (blockPair_mem style t.val h₂ j).2
        rw [hh'] at hs
        exact Finset.disjoint_left.mp (hF s.val s.property t.val t.property hne) hs ht
      subst t
      have he := (blockOfSet s.val h₁).increasing.injective (congrArg Prod.snd hh')
      have hi : i = j := Fin.succ_injective _ he
      subst j
      rfl
    · intro p
      obtain ⟨s,hs,hp,i,hi⟩ := (mem_encodeMarks _ _ _).mp p.property
      exact ⟨⟨⟨s,hs⟩,i⟩, Subtype.ext hi⟩
  have h := Fintype.card_congr ((Equiv.ofBijective _ (hb fan)).symm.trans (Equiv.ofBijective _ (hb other)))
  simpa only [Fintype.card_coe] using h

private abbrev MarkedObject (n : ℕ) (fan : Bool) :=
  {p : Equiv.Perm (Fin n) × Finset (Fin n × Fin n) // p.2 ⊆ styleMarks p.1 fan}

private abbrev BlockObject (n : ℕ) (fan : Bool) :=
  {p : Equiv.Perm (Fin n) × Finset (Finset (Fin n)) //
    PairwiseDisjointSets p.2 ∧ ValidBlocks p.1 fan p.2}

private noncomputable def blocksToMarked (n : ℕ) (fan : Bool) :
    BlockObject n fan ≃ MarkedObject n fan :=
  Equiv.ofBijective
    (fun p => ⟨(p.val.1, encodeMarks fan p.val.2), encodeMarks_subset p.property.2⟩)
    (by
      constructor
      · intro x y h
        have hperm : x.val.1 = y.val.1 :=
          congrArg (fun p : MarkedObject n fan => p.val.1) h
        have hmarks : encodeMarks fan x.val.2 = encodeMarks fan y.val.2 :=
          congrArg (fun p : MarkedObject n fan => p.val.2) h
        have hb : x.val.2 = y.val.2 := blockFamilies_eq_of_edges fan x.property.1 y.property.1
          (fun s hs => (x.property.2 s hs).1) (fun s hs => (y.property.2 s hs).1)
          (fun p => by rw [← mem_encodeMarks, ← mem_encodeMarks, hmarks])
        exact Subtype.ext (Prod.ext hperm hb)
      · intro p
        obtain ⟨F,hd,hv,h⟩ := blocks_for_marks p.val.1 fan p.val.2 p.property
        exact ⟨⟨(p.val.1,F),hd,hv⟩,Subtype.ext (Prod.ext rfl h)⟩)

private noncomputable def flipObjects (n : ℕ) : BlockObject n false ≃ BlockObject n true where
  toFun p := ⟨((familyMove p.property.1 false).trans p.val.1,p.val.2),
    p.property.1, validBlocks_flip p.property.1 p.property.2⟩
  invFun p := ⟨((familyMove p.property.1 true).trans p.val.1,p.val.2),
    p.property.1, validBlocks_flip p.property.1 p.property.2⟩
  left_inv := by
    intro p
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    swap
    · rfl
    change (familyMove p.property.1 true).trans
      ((familyMove p.property.1 false).trans p.val.1) = p.val.1
    rw [← Equiv.trans_assoc]
    simp [familyMove]
  right_inv := by
    intro p
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    swap
    · rfl
    change (familyMove p.property.1 false).trans
      ((familyMove p.property.1 true).trans p.val.1) = p.val.1
    rw [← Equiv.trans_assoc]
    simp [familyMove]

private noncomputable def markedFlip (n : ℕ) : MarkedObject n false ≃ MarkedObject n true :=
  (blocksToMarked n false).symm.trans ((flipObjects n).trans (blocksToMarked n true))

private theorem markedFlip_card {n : ℕ} (m : MarkedObject n false) :
    ((markedFlip n m).val.2).card = m.val.2.card := by
  let p := (blocksToMarked n false).symm m
  have hleft : (encodeMarks false p.val.2).card = m.val.2.card := by
    change (((blocksToMarked n false) p).val.2).card = _
    simp [p]
  exact (encodeMarks_card p.property.1 true false).trans hleft

-- Reflections transfer the result to the four increasing patterns in the target.
private def transformPlot {n : ℕ} (both : Bool) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  Fin.revPerm.trans (if both then σ.trans Fin.revPerm else σ)

private theorem transformPlot_at {n : ℕ} (both : Bool) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    transformPlot both σ i.rev = if both then (σ i).rev else σ i := by
  cases both <;> simp [transformPlot]

private theorem transformPlot_involutive {n : ℕ} (f : Bool) :
    Function.Involutive (transformPlot (n:=n) f) := by
  intro σ
  apply Equiv.ext
  intro i
  have h := transformPlot_at f (transformPlot f σ) i.rev
  rw [Fin.rev_rev, transformPlot_at] at h
  cases f <;> simpa using h

private theorem core_cell_bounded {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j r : Fin n) :
    (Class69AllPermutationsTarget.box σ i j r).1 ≤ 2 ∧ (Class69AllPermutationsTarget.box σ i j r).2 ≤ 2 := by
  unfold Class69AllPermutationsTarget.box
  constructor <;> dsimp only <;> split <;> split <;> decide

private theorem inequalities_complement {α : Type*} [LinearOrder α] {x y : α} (h : x ≠ y) :
    (if x < y then (1 : ℕ) else 0) + (if y < x then 1 else 0) = 1 := by
  rcases lt_or_gt_of_ne h with h | h <;> simp [h, not_lt_of_gt h]

private theorem transformPlot_cell {n : ℕ} (f : Bool) (σ : Equiv.Perm (Fin n))
    (i j r : Fin n) (hi : r ≠ i) (hj : r ≠ j) :
    Class69AllPermutationsTarget.box (transformPlot f σ) j.rev i.rev r.rev =
      (2-(Class69AllPermutationsTarget.box σ i j r).1,
        if f then 2-(Class69AllPermutationsTarget.box σ i j r).2 else (Class69AllPermutationsTarget.box σ i j r).2) := by
  unfold Class69AllPermutationsTarget.box
  dsimp only
  simp only [Fin.rev_lt_rev, transformPlot_at]
  have ha := inequalities_complement hi
  have hb := inequalities_complement hj
  have hc := inequalities_complement (fun h => hi (σ.injective h) : σ r ≠ σ i)
  have hd := inequalities_complement (fun h => hj (σ.injective h) : σ r ≠ σ j)
  cases f
  · simp only [Bool.false_eq_true,ite_false]
    exact Prod.ext (by omega) (by omega)
  · simp only [ite_true,Fin.rev_lt_rev]
    exact Prod.ext (by omega) (by omega)

private theorem shade_flip_horizontal (x y : ℕ) (hx : x ≤ 2) (hy : y ≤ 2) :
    (2-x,y) ∈ coreShade ↔ (x,y) ∈ Class69AllPermutationsTarget.R (0 : Fin 4) := by
  interval_cases x <;> interval_cases y <;> decide

private theorem shade_flip_rotated (a : Fin 2) (x y : ℕ) (hx : x ≤ 2) (hy : y ≤ 2) :
    (2-x,2-y) ∈ Class69AllPermutationsTarget.R (if a = 0 then (3 : Fin 4) else 0) ↔
      (x,y) ∈ Class69AllPermutationsTarget.R (if a = 0 then (2 : Fin 4) else 1) := by
  fin_cases a <;> interval_cases x <;> interval_cases y <;> decide

private theorem reverse_desc_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    DescMark (transformPlot false σ) j.rev i.rev ↔
      occursAt (0 : Fin 4) σ i j := by
  have h₁ : j.rev < i.rev ↔ i < j := Fin.rev_lt_rev
  have h₂ : transformPlot false σ i.rev < transformPlot false σ j.rev ↔ σ i < σ j := by
    simp only [transformPlot_at, Bool.false_eq_true, ite_false]
  have hcell : (∀ r, r ≠ i → r ≠ j → Class69AllPermutationsTarget.box σ i j r ∉ Class69AllPermutationsTarget.R 0) ↔
      (∀ r, r ≠ j.rev → r ≠ i.rev →
        Class69AllPermutationsTarget.box (transformPlot false σ) j.rev i.rev r ∉ coreShade) := by
    have use (r : Fin n) (hi : r ≠ i) (hj : r ≠ j) :
        Class69AllPermutationsTarget.box (transformPlot false σ) j.rev i.rev r.rev ∉ coreShade ↔
          Class69AllPermutationsTarget.box σ i j r ∉ Class69AllPermutationsTarget.R 0 := by
      rcases core_cell_bounded σ i j r with ⟨hx,hy⟩
      rw [transformPlot_cell false σ i j r hi hj, show (if false then 2-(Class69AllPermutationsTarget.box σ i j r).2
        else (Class69AllPermutationsTarget.box σ i j r).2) = _ from rfl]
      exact not_congr (shade_flip_horizontal _ _ hx hy)
    constructor
    · intro h r hr₁ hr₂
      have hi : r.rev ≠ i := fun h => hr₂ (by simpa using congrArg Fin.rev h)
      have hj : r.rev ≠ j := fun h => hr₁ (by simpa using congrArg Fin.rev h)
      simpa using (use r.rev hi hj).mpr (h _ hi hj)
    · intro h r hi hj
      have hri : r.rev ≠ i.rev := fun h => hi (by simpa using congrArg Fin.rev h)
      have hrj : r.rev ≠ j.rev := fun h => hj (by simpa using congrArg Fin.rev h)
      exact (use r hi hj).mp (h _ hrj hri)
  unfold DescMark occursAt Class69AllPermutationsTarget.IsOccurrence
  constructor
  · rintro ⟨h,hv,hr⟩
    exact ⟨h₁.mp h,h₂.mp hv,hcell.mpr ((coreCell_iff _ _ _ h).mpr hr)⟩
  · rintro ⟨h,hv,hr⟩
    exact ⟨h₁.mpr h,h₂.mpr hv,(coreCell_iff _ _ _ (h₁.mpr h)).mp (hcell.mp hr)⟩

private theorem rotate_occurs_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin 2) (i j : Fin n) :
    occursAt (if a=0 then (3 : Fin 4) else 0) (transformPlot true σ) j.rev i.rev ↔
      occursAt (if a=0 then (2 : Fin 4) else 1) σ i j := by
  unfold occursAt Class69AllPermutationsTarget.IsOccurrence
  simp only [Fin.rev_lt_rev]
  have ha : transformPlot true σ j.rev < transformPlot true σ i.rev ↔ σ i < σ j := by
    simp only [transformPlot_at,ite_true,Fin.rev_lt_rev]
  rw [ha]
  have use (r : Fin n) (hi : r ≠ i) (hj : r ≠ j) :
      Class69AllPermutationsTarget.box (transformPlot true σ) j.rev i.rev r.rev ∉
        Class69AllPermutationsTarget.R (if a=0 then (3 : Fin 4) else 0) ↔
      Class69AllPermutationsTarget.box σ i j r ∉ Class69AllPermutationsTarget.R (if a=0 then (2 : Fin 4) else 1) := by
    rcases core_cell_bounded σ i j r with ⟨hx,hy⟩
    rw [transformPlot_cell true σ i j r hi hj]
    simp only [ite_true]
    exact not_congr (shade_flip_rotated a _ _ hx hy)
  constructor
  · rintro ⟨h,hv,hr⟩
    refine ⟨h,hv,?_⟩
    intro r hi hj
    have hri : r.rev ≠ i.rev := fun h => hi (by simpa using congrArg Fin.rev h)
    have hrj : r.rev ≠ j.rev := fun h => hj (by simpa using congrArg Fin.rev h)
    exact (use r hi hj).mp (hr _ hrj hri)
  · rintro ⟨h,hv,hr⟩
    refine ⟨h,hv,?_⟩
    intro r hrj hri
    have hi : r.rev ≠ i := fun h => hri (by simpa using congrArg Fin.rev h)
    have hj : r.rev ≠ j := fun h => hrj (by simpa using congrArg Fin.rev h)
    simpa using (use r.rev hi hj).mpr (hr r.rev hi hj)

private theorem filtered_card_transform {α : Type*} [Fintype α] [DecidableEq α]
    (g : α → α) (hg : Function.Involutive g) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ x, p (g x) ↔ q x) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
  have he : (Finset.univ.filter q).image g = Finset.univ.filter p := by
    ext y
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (h x).mpr hx
    · intro hy
      exact ⟨g y,(h (g y)).mp (by rwa [hg y]),hg y⟩
  rw [← he, Finset.card_image_of_injective _ hg.injective]


-- Weight each marked subset by (X - 1) to its size. Summing over all
-- subsets of the occurrences of a permutation gives X to the full count.
private theorem powerset_shifted_powers {α : Type*} (s : Finset α) :
    (∑ t ∈ s.powerset, (Polynomial.X - 1 : Polynomial ℤ)^t.card) =
      Polynomial.X^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a u han ih =>
    have ha_t : ∀ t ∈ u.powerset, a ∉ t := by
      intro t ht h
      exact han ((Finset.mem_powerset.mp ht) h)
    have hdis : Disjoint u.powerset (u.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro t ht hi
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
      exact ha_t _ ht (Finset.mem_insert_self _ _)
    have hinj : Set.InjOn (insert a) (u.powerset : Set (Finset α)) := by
      intro v hv w hw h
      have hv' := ha_t v hv
      have hw' := ha_t w hw
      simpa [Finset.erase_insert hv', Finset.erase_insert hw'] using
        congrArg (fun x : Finset α => x.erase a) h
    rw [Finset.powerset_insert, Finset.sum_union hdis, Finset.sum_image hinj]
    have he : (∑ t ∈ u.powerset, (Polynomial.X - 1 : Polynomial ℤ)^(insert a t).card) =
        (∑ t ∈ u.powerset, (Polynomial.X - 1 : Polynomial ℤ)^t.card) *
          (Polynomial.X - 1) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.card_insert_of_notMem (ha_t t ht), pow_succ]
    rw [he,ih,Finset.card_insert_of_notMem han,pow_succ]
    ring

private theorem distribution_as_marked (n : ℕ) (fan : Bool) :
    letI : Fintype (MarkedObject n fan) := Fintype.ofFinite _
    (∑ σ : Equiv.Perm (Fin n), (Polynomial.X : Polynomial ℤ)^(styleMarks σ fan).card) =
      ∑ p : MarkedObject n fan, (Polynomial.X - 1 : Polynomial ℤ)^p.val.2.card := by
  classical
  letI : Fintype (MarkedObject n fan) := Fintype.ofFinite _
  have h₂ : (∑ p : MarkedObject n fan, (Polynomial.X - 1 : Polynomial ℤ)^p.val.2.card) =
      ∑ q : Equiv.Perm (Fin n) × Finset (Fin n × Fin n),
        if q.2 ⊆ styleMarks q.1 fan then (Polynomial.X - 1 : Polynomial ℤ)^q.2.card else 0 := by
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_subtype
    intro q
    simp
  rw [h₂,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.sum_filter]
  have hEq : (Finset.univ.filter (fun s : Finset (Fin n × Fin n) => s ⊆ styleMarks σ fan)) =
      (styleMarks σ fan).powerset := by
    ext s
    simp
  rw [hEq,powerset_shifted_powers]

private theorem style_distribution_eq (n k : ℕ) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (styleMarks σ false).card = k)).card =
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (styleMarks σ true).card = k)).card := by
  classical
  letI : Fintype (MarkedObject n false) := Fintype.ofFinite _
  letI : Fintype (MarkedObject n true) := Fintype.ofFinite _
  have hp :
      (∑ σ : Equiv.Perm (Fin n), (Polynomial.X : Polynomial ℤ)^(styleMarks σ false).card) =
      (∑ σ : Equiv.Perm (Fin n), (Polynomial.X : Polynomial ℤ)^(styleMarks σ true).card) := by
    rw [distribution_as_marked n false, distribution_as_marked n true]
    calc
      _ = ∑ p : MarkedObject n false,
          (Polynomial.X - 1 : Polynomial ℤ)^((markedFlip n p).val.2.card) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [markedFlip_card]
      _ = _ := Equiv.sum_comp (markedFlip n)
        (fun p : MarkedObject n true => (Polynomial.X - 1 : Polynomial ℤ)^p.val.2.card)
  have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff k) hp
  have hc (fan : Bool) :
      (∑ σ : Equiv.Perm (Fin n), (Polynomial.X : Polynomial ℤ)^(styleMarks σ fan).card).coeff k =
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (styleMarks σ fan).card = k)).card : ℤ) := by
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Finset.card_eq_sum_ones,
      Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,Finset.sum_filter, eq_comm]
  exact_mod_cast (hc false).symm.trans (hcoeff.trans (hc true))

private noncomputable def patternMarks {n : ℕ} (a : Fin 4) (σ : Equiv.Perm (Fin n)) :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter (fun p => occursAt a σ p.1 p.2)

private theorem patternMarks_card {n : ℕ} (a : Fin 4) (σ : Equiv.Perm (Fin n)) :
    (patternMarks a σ).card = Class69AllPermutationsTarget.occ (Class69AllPermutationsTarget.R a) σ := by
  classical
  unfold patternMarks Class69AllPermutationsTarget.occ
  rw [Finset.univ_product_univ]
  congr 1
  unfold occursAt
  congr

private theorem reverse_pair_card {n : ℕ}
    (p q : Fin n × Fin n → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ i j, p (j.rev,i.rev) ↔ q (i,j)) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card :=
  filtered_card_transform (fun x => (x.2.rev,x.1.rev)) (by intro x; simp) p q
    (fun x => h x.1 x.2)

private noncomputable def patternDistribution (n k : ℕ) (a : Fin 4) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
    Class69AllPermutationsTarget.occ (Class69AllPermutationsTarget.R a) σ = k)).card

private theorem count_three {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (styleMarks σ false).card =
      Class69AllPermutationsTarget.occ (Class69AllPermutationsTarget.R 3) σ := by
  classical
  rw [← patternMarks_card]
  apply congrArg Finset.card
  ext p
  simp only [styleMarks,patternMarks,Finset.mem_filter,Finset.mem_univ,true_and,StyleMark,
    Bool.false_eq_true,ite_false,AscMark, r3_occurs_iff]

private theorem count_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (styleMarks (transformPlot false σ) true).card =
      Class69AllPermutationsTarget.occ (Class69AllPermutationsTarget.R 0) σ := by
  classical
  rw [← patternMarks_card]
  unfold styleMarks patternMarks
  apply reverse_pair_card
  intro i j
  simpa only [StyleMark,ite_true] using reverse_desc_iff σ i j

private theorem count_rotate {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin 2) :
    Class69AllPermutationsTarget.occ (Class69AllPermutationsTarget.R (if a=0 then 3 else 0))
      (transformPlot true σ) =
    Class69AllPermutationsTarget.occ (Class69AllPermutationsTarget.R (if a=0 then 2 else 1)) σ := by
  classical
  rw [← patternMarks_card,← patternMarks_card]
  unfold patternMarks
  exact reverse_pair_card _ _ (rotate_occurs_iff σ a)

private theorem distribution_rotate (n k : ℕ) (a : Fin 2) :
    patternDistribution n k (if a=0 then 3 else 0) =
      patternDistribution n k (if a=0 then 2 else 1) := by
  classical
  unfold patternDistribution
  apply filtered_card_transform (transformPlot true) (transformPlot_involutive true)
  intro σ
  rw [count_rotate σ a]

theorem wishpool_solution : wishpool_target_prop := by
  intro n k a b
  change patternDistribution n k a = patternDistribution n k b
  have h30 : patternDistribution n k 3 = patternDistribution n k 0 := by
    unfold patternDistribution
    simp_rw [← count_three]
    rw [style_distribution_eq]
    apply filtered_card_transform (transformPlot false) (transformPlot_involutive false)
    intro σ
    rw [count_zero]
  have h01 : patternDistribution n k 0 = patternDistribution n k 1 := by
    simpa using distribution_rotate n k 1
  have h32 : patternDistribution n k 3 = patternDistribution n k 2 := by
    simpa using distribution_rotate n k 0
  have ha (i : Fin 4) : patternDistribution n k i = patternDistribution n k 0 := by
    fin_cases i
    · rfl
    · exact h01.symm
    · exact h32.symm.trans h30
    · exact h30
  exact (ha a).trans (ha b).symm
