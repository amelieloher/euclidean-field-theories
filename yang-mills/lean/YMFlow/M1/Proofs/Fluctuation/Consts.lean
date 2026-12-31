module

public import YMFlow.M1.Proofs.Fluctuation.Assemble
public import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.SUChart.SUChart03

/-!
# The constants `c`, `C` of Statement 4.9 (helper of Fluctuation)

They depend only on the block parameters, on `η`, `ν`, on the Combes–Thomas constants `c₀`, `a₀` and on
the constants `c_G`, `C_G` of the Green symbol, not on the kernel.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

/-- The constant of `J`. -/
def cJ0 (p : BlockParams) (c0 a0 : ℝ) : ℝ :=
  readCard p * (2 * c0⁻¹ * Lib.Resolvent.Ct p * Real.exp (a0 * Lib.Resolvent.RT p))

/-- The constant of `K'`. -/
def cK0 (p : BlockParams) (c0 a0 : ℝ) : ℝ :=
  1 + readCard p * Lib.Resolvent.Ct p * cJ0 p c0 a0 * Real.exp (a0 * Lib.Resolvent.RT p) * (4 * Lib.SUChart.expSum (a0 / 2))

/-- The rate `c`. -/
def cSel (p : BlockParams) (η ν c0 a0 cG CG : ℝ) : ℝ :=
  min (c0 / (η⁻¹ + SttB p) ^ 2) (min (a0 / 2) (min (1 + cK0 p c0 a0)⁻¹
    (min (1 + (16 + η⁻¹ * CG))⁻¹ (min (cG / (η⁻¹ + 1)) (min a0 ν / 4)))))

/-- The constant `C`. -/
def CSel (p : BlockParams) (η ν c0 a0 cG CG : ℝ) : ℝ :=
  max c0⁻¹ (max (2 * c0⁻¹) (max (cJ0 p c0 a0) (max (cK0 p c0 a0) (max (Setup.Ccub η cG CG p.b p.r)
    (max ((cK0 p c0 a0 + 20) / Real.pi ^ 3) (max (CΓd c0 (min a0 ν)) (max (CJd p c0 (min a0 ν))
    (max (CPd p c0 (min a0 ν) * (4 * Lib.SUChart.expSum (min a0 ν / 2 / 2)))
    (max (2 * c0⁻¹ * Lib.SUChart.expSum (a0 / 2)) (cJ0 p c0 a0 * Lib.SUChart.expSum (a0 / 2)))))))))))

theorem mul_le_one_of {c X : ℝ} (hX : 0 ≤ X) (hc : c ≤ (1 + X)⁻¹) : c * X ≤ 1 :=
  calc c * X ≤ (1 + X)⁻¹ * X := mul_le_mul_of_nonneg_right hc hX
    _ ≤ 1 := by rw [inv_mul_le_iff₀ (by linarith)]; linarith

theorem cK0_nonneg (p : BlockParams) {c0 : ℝ} (hc0 : 0 < c0) (a0 : ℝ) : 0 ≤ cK0 p c0 a0 := by
  have h1 := Lib.Resolvent.Ct_nonneg p
  have h2 := Lib.SUChart.expSum_nonneg (a0 / 2)
  unfold cK0 cJ0
  positivity

theorem cSel_pos (p : BlockParams) {η ν c0 a0 cG CG : ℝ} (hη : 0 < η) (hν : 0 < ν) (hc0 : 0 < c0)
    (ha0 : 0 < a0) (hcG : 0 < cG) (hCG : 0 < CG) : 0 < cSel p η ν c0 a0 cG CG := by
  have hK0 := cK0_nonneg p hc0 a0
  have hS := SttB_nonneg p
  have hη' : 0 < η⁻¹ := inv_pos.2 hη
  unfold cSel
  exact lt_min (div_pos hc0 (by positivity)) (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by have := lt_min ha0 hν; positivity)))))

namespace Setup

variable {p : BlockParams} {K : Kern} (D : Setup p K) (G : Lib.Misc.KData K)

theorem CJ_eq : D.CJ = cJ0 p D.c D.a := rfl

theorem CK'_eq : D.CK' = cK0 p D.c D.a := rfl

include D G in
/-- The six parts for one kernel with the constants `cSel`, `CSel`. -/
theorem body' (H : SymbHyp p K) (hA : Symbols.Alias p.b p.r 1) {η ν : ℝ} (hη : 0 < η)
    (hν : 0 < ν) (hK : InClass η ν K) (hL : _root_.YMFlow.Legendre.Stmt) {cG CG : ℝ}
    (hcG : 0 < cG) (hCG : 0 < CG) (hG : Symbols.Green p.b p.r 1 cG CG)
    (hD2 : ∀ K₂ : Kern, InClass η ν K₂ → ∃ D₂ : Setup p K₂, D₂.c = D.c ∧ D₂.a = D.a)
    (hSK : D.SK = η⁻¹) :
    Fluctuation.Body p η ν (cSel p η ν D.c D.a cG CG) (CSel p η ν D.c D.a cG CG) K := by
  have hSM : D.SM = η⁻¹ + SttB p := by rw [← hSK]; rfl
  have hK0 : 0 ≤ cK0 p D.c D.a := D.CK'_nonneg
  have hη' : 0 < η⁻¹ := inv_pos.2 hη
  have hS := SttB_nonneg p
  have hc0 := D.hc
  have ha0 := D.ha
  have hc : 0 < cSel p η ν D.c D.a cG CG := cSel_pos p hη hν hc0 ha0 hcG hCG
  have m1 : cSel p η ν D.c D.a cG CG ≤ (1 + cK0 p D.c D.a)⁻¹ := by
    simp only [cSel, min_le_iff, le_refl, true_or, or_true]
  have m2 : cSel p η ν D.c D.a cG CG ≤ (1 + (16 + η⁻¹ * CG))⁻¹ := by
    simp only [cSel, min_le_iff, le_refl, true_or, or_true]
  have m3 : cSel p η ν D.c D.a cG CG ≤ cG / (η⁻¹ + 1) := by
    simp only [cSel, min_le_iff, le_refl, true_or, or_true]
  refine D.body G H hA hη hν hK hL hcG hCG hG hD2 hc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_
  · rw [hSM]; simp only [cSel, min_le_iff, le_refl, true_or]
  · simp only [cSel, min_le_iff, le_refl, true_or, or_true]
  · rw [CK'_eq]; exact mul_le_one_of hK0 m1
  · exact mul_le_one_of (by positivity) m2
  · exact (le_div_iff₀ (by positivity)).1 m3
  · simp only [cSel, min_le_iff, le_refl, or_true]
  all_goals simp only [CJ_eq, CK'_eq, CSel, le_max_iff, le_refl, true_or, or_true]

end Setup

end YMFlow.M1.Fluctuation
