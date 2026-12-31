module

public import YMFlow.M2.Proofs.Curls.GOp

/-!
# l.curls: tools for the claim (Step 2 of the proof)

`bd ∘ bd = 0`; the homotopy inverts the boundary on closed chains of positive degree; the sum over the
position of the slot `0` annihilates boundaries in that slot; the term `P_4` of the homotopy in the slot
`0` vanishes when that sum vanishes; chains of degree above four vanish.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Curls

open YMFlow

theorem bdβ_bdβ_add (w : Cell → ℝ) (β γ : Dir) (c : Cell) :
    bdβ β (bdβ γ w) c + bdβ γ (bdβ β w) c = 0 := by
  obtain ⟨x, T⟩ := c
  simp only [bdβ_apply, Finset.mem_insert]
  by_cases hβ : β ∈ T
  · simp [hβ]
  by_cases hγ : γ ∈ T
  · simp [hγ]
  by_cases hβγ : β = γ
  · subst hβγ; simp
  have hγβ : γ ≠ β := Ne.symm hβγ
  simp only [hβ, hγ, hβγ, hγβ, or_self, if_false]
  rw [sgn_insert (β := γ) hβ, sgn_insert (β := β) hγ, Finset.insert_comm γ β T,
    sub_right_comm x (unit β) (unit γ)]
  rcases lt_or_gt_of_ne hβγ with h | h
  · rw [if_pos h, if_neg (not_lt.2 h.le)]; ring
  · rw [if_neg (not_lt.2 h.le), if_pos h]; ring

theorem bd_bd (w : Cell → ℝ) : bd (bd w) = 0 := by
  funext c
  have h1 : bd (bd w) c = ∑ β : Dir, ∑ γ : Dir, bdβ β (bdβ γ w) c := by
    rw [bd_apply]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [bd_eq_sum, map_sum, Finset.sum_apply]
  have h2 : ∑ β : Dir, ∑ γ : Dir, bdβ β (bdβ γ w) c = -∑ β : Dir, ∑ γ : Dir, bdβ β (bdβ γ w) c := by
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    linarith [bdβ_bdβ_add w β γ c]
  rw [h1, Pi.zero_apply]
  linarith

theorem bdS_bdS {n : ℕ} (s : Fin n) (u : Ch n) : bdS s (bdS s u) = 0 := by
  funext cs
  rw [bdS_apply]
  have : (fun c => bdS s u (Function.update cs s c)) = bd (fun c => u (Function.update cs s c)) := by
    funext c
    rw [bdS_apply]
    simp only [Function.update_idem, Function.update_self]
  rw [this, bd_bd]; rfl

/-- The homotopy inverts the boundary on closed chains of positive degree. -/
theorem bdS_Qs_closed {n : ℕ} {s t : Fin n} (hst : s ≠ t) {u : Ch n} (hs : SlSum u s)
    (hc : bdS s u = 0) {d : ℕ} (hd : DegSupp u s d) (hd1 : 1 ≤ d) : bdS s (Qs s t u) = u := by
  have h := homotopyS hst hs
  rw [hc, map_zero, add_zero, lift_Pk4_eq_zero hd1 hd, sub_zero] at h
  exact h

/-- The sum over the base points of the boundary at the cubes of degree `0` vanishes. -/
theorem lsum_bd_zero {g : Cell → ℝ} (hg : Summable g) : lsum (Pt ℤ) (fun x => bd g (x, ∅)) = 0 := by
  have hs : Summable fun x : Pt ℤ => bd g (x, ∅) :=
    (summable_bd hg).comp_injective (i := fun x : Pt ℤ => ((x, ∅) : Cell)) fun x y h => by
      simpa using h
  rw [lsum_eq hs, ← Pk4_zero (summable_bd hg), ← bd_Pk hg 4, bd_apply]
  refine Finset.sum_eq_zero fun β _ => ?_
  rw [bdβ_apply]
  simp only [Finset.notMem_empty, if_false]
  rw [Pk4_eq_zero_of_ne (by simp), Pk4_eq_zero_of_ne (by simp), sub_self, mul_zero]

theorem update_zero_eq_cons {n : ℕ} (cs : Fin (n + 1) → Cell) (c : Cell) :
    Function.update cs 0 c = Fin.cons c (Fin.tail cs) := by
  conv_lhs => rw [← Fin.cons_self_tail cs]
  exact Fin.update_cons_zero _ _ _

theorem S1_bdS_zero {n : ℕ} {u : Ch (n + 1)} (hu : SlSum u 0) : S1 (bdS 0 u) = 0 := by
  funext cs
  rw [S1_apply]
  have h : (fun x : Pt ℤ => bdS 0 u (Fin.cons (x, ∅) cs)) =
      fun x => bd (fun c => u (Fin.cons c cs)) (x, ∅) := by
    funext x
    rw [bdS_apply]
    simp only [Fin.update_cons_zero, Fin.cons_zero]
  rw [h]
  have hs : Summable fun c => u (Fin.cons c cs) := by
    have := hu (Fin.cons ((0 : Pt ℤ), ∅) cs)
    simpa only [Fin.update_cons_zero] using this
  exact lsum_bd_zero hs

/-- The term `P_4` of the homotopy in the slot `0` vanishes when the sum over the slot `0` does. -/
theorem lift_Pk4_of_S1 {n : ℕ} {u : Ch (n + 1)} (hu : SlSum u 0) (h : S1 u = 0) (t : Fin (n + 1)) :
    lift (Pk 4) 0 t u = 0 := by
  funext cs
  rw [lift_apply]
  by_cases hc : shiftC (-(cs t).1) (cs 0) = (0, ∅)
  · have hs : Summable fun c => u (Function.update cs 0 (shiftC (cs t).1 c)) :=
      (hu cs).comp_injective (shiftC_injective _)
    rw [hc, Pk4_zero hs]
    have h1 : (fun x : Pt ℤ => u (Function.update cs 0 (shiftC (cs t).1 (x, ∅)))) =
        fun x => (fun y : Pt ℤ => u (Fin.cons (y, ∅) (Fin.tail cs))) (x + (cs t).1) := by
      funext x
      rw [update_zero_eq_cons]; rfl
    have hs2 : Summable fun y : Pt ℤ => u (Fin.cons (y, ∅) (Fin.tail cs)) := by
      have := (hu cs).comp_injective (i := fun y : Pt ℤ => ((y, ∅) : Cell)) fun x y h => by simpa using h
      simpa only [update_zero_eq_cons, Function.comp_def] using this
    rw [h1]
    calc ∑' x : Pt ℤ, (fun y : Pt ℤ => u (Fin.cons (y, ∅) (Fin.tail cs))) (x + (cs t).1)
        = ∑' y : Pt ℤ, u (Fin.cons (y, ∅) (Fin.tail cs)) :=
          (Equiv.addRight (cs t).1).tsum_eq (fun y : Pt ℤ => u (Fin.cons (y, ∅) (Fin.tail cs)))
      _ = 0 := by rw [← lsum_eq hs2, ← S1_apply, h]; rfl
  · exact Pk4_eq_zero_of_ne hc

theorem card_le_four (S : Finset Dir) : S.card ≤ 4 := by
  simpa using Finset.card_le_univ S

theorem eq_zero_of_deg_big {n : ℕ} {u : Ch n} {s : Fin n} {d : ℕ} (hd : DegSupp u s d) (h4 : 4 < d) :
    u = 0 := by
  funext cs
  by_contra h
  have := hd cs h
  have := card_le_four (cs s).2
  omega

end YMFlow.M2.Proofs.Curls
