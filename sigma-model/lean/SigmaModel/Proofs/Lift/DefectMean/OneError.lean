module

public import SigmaModel.Proofs.Lift.DefectMean.Centering
public import SigmaModel.Proofs.Lift.DefectMean.History
public import SigmaModel.Proofs.Lift.DefectMean.Ratio

/-! p.lift.one/error, L3993–L3995 and L4069. Center the approximate defect using
the reverse conditional law, and enlarge the stiffness threshold for lift smoothness. -/

public section

open MeasureTheory
open scoped NNReal ENNReal Matrix
namespace SigmaModel
open LiftDefectMean

theorem LiftOneError.proof_of (hApprox : LiftOneErrorApprox.Stmt)
    (hSmooth : LiftOneSmooth.Stmt) : LiftOneError.Stmt := by
  intro n hn φ A F hφ
  obtain ⟨L₀, hA⟩ := hApprox n hn φ A F hφ
  refine ⟨max L₀ 3, ?_⟩
  intro L _ hL hL₀ hdy K C_L σpoly d c C hK hσ hc hC P Dlog H M₀ hP hH hM₀ M hM
  have hL3 : 3 ≤ L := (le_max_right ..).trans hL₀
  obtain ⟨J₀, hA⟩ := hA L hL ((le_max_left ..).trans hL₀) hdy K C_L σpoly d c C
    hK hσ hc hC P Dlog H M₀ hP hH hM₀ M hM
  obtain ⟨Q, hQ, hratio⟩ := history_ratio hn hL hH hM₀.le
  obtain ⟨E, hS⟩ := hSmooth n hn L hL φ A F σpoly C_L d c C Q hc hC hQ 0
  refine ⟨J₀, ?_⟩
  intro Jorder hJorder Cjet
  obtain ⟨P₀, hP₀, hA⟩ := hA Jorder hJorder Cjet
  obtain ⟨Ksmooth, bsmooth, hKs, hbs, hS⟩ := hS Jorder Cjet
  refine ⟨max P₀ 2, by linarith [le_max_right P₀ (2 : ℝ)], ?_⟩
  intro Pper hPper
  obtain ⟨Ba, hBa, hA⟩ := hA Pper ((le_max_left ..).trans hPper)
  obtain ⟨Bmin, hBmin, hhist⟩ := history_threshold hn hL3 hK.2.1 hK.1 hH hM₀
    ((le_max_right ..).trans hPper) bsmooth
  refine ⟨max Ba Bmin, hBa.trans_le (le_max_left ..), ?_⟩
  intro p hp Cscore hCscore
  obtain ⟨Ca, hCa, hA⟩ := hA p hp Cscore hCscore
  refine ⟨2 * Ca, by positivity, ?_⟩
  intro s β b B Y κ Cfree J m₀ t w _ _ hform hκ hfree hist hB X μ
  obtain ⟨hreg, hlarge⟩ := hhist hist ((le_max_right ..).trans hB)
  have hBm : 1 ≤ B m₀ := hBmin.le.trans ((le_max_right ..).trans hB)
  have hcompat := hist.2.1.compatible
  intro i hi D hmatch hlocal horder hupper hspec hscore α z
  obtain ⟨hb, hperiod⟩ := hlarge i hi
  have hgrid : D.grid = K.grid i := by rw [LiftStepData.grid, hmatch.1, hmatch.2.1]
  have hpatch : LiftPatchPeriod D X i := by
    refine ⟨?_, ?_⟩
    · rw [hgrid]
      exact hcompat i i.isLt
    · rw [hmatch.2.2.1]
      exact hperiod
  have hU : LiftSmoothKernel (D.kernel X i) :=
    (hS D (hmatch.2.2.1.symm ▸ hb) horder hlocal hupper hspec
      (by rw [hmatch.2.2.1, hmatch.2.2.2.1]; exact (hratio hist hBm i hi).1)
      (by rw [hmatch.2.2.1, hmatch.2.2.2.1]; exact (hratio hist hBm i hi).2) X i hpatch).1
  obtain ⟨out, hout, hr, hnorm⟩ := hA s β b B Y κ Cfree J m₀ t w hform hκ hfree
    hist ((le_max_left ..).trans hB) i hi D hmatch hlocal horder hupper hspec hscore α
  obtain ⟨hz, hzn⟩ := history_centered_bound hn X K.grid A b β hcompat hreg i
    (D.kernel X i) hU (Pi.single α 1) p hp out hout hr
  refine ⟨hz, hzn.trans ?_⟩
  calc
    _ ≤ 2 * ENNReal.ofReal (Ca * (b i) ^ (-M)) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = ENNReal.ofReal (2 * Ca * (b i) ^ (-M)) := by
      rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num

end SigmaModel
