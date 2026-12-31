module

public import SigmaModel.Statements.FieldLimit.Lift
public import SigmaModel.Proofs.FieldLimit.LiftSums.FibreProjection
import SigmaModel.Proofs.Screen.Interior.Labels
import SigmaModel.Proofs.Bg.Laws.Kernel.Markov
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! FieldLiftCopy, the two copy differences in L8004–L8012. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open FormCalc FieldLiftSums

namespace FieldLiftSums

variable {n t w : ℕ} {β : ℝ} {Q : Finset (Site t w)}
local notation "Ω" => Config (Site t w) n
local notation "Field" => Ω → Idx (Site t w) n 1 → ℝ

private theorem pointProjection_sub (U V : Field) (η : Ω)
    (hU : MemLp (fun q => arr (boxArr Q U η q)) 2 (condLaw β Q η))
    (hV : MemLp (fun q => arr (boxArr Q V η q)) 2 (condLaw β Q η)) :
    pointProjection β Q (U - V) η =
      pointProjection β Q U η - pointProjection β Q V η := by
  unfold pointProjection boxCls
  rw [show boxArr Q (U - V) η = boxArr Q U η - boxArr Q V η from rfl,
    cls_sub hU hV, map_sub]

private theorem measurable_box_residual (hn : 0 < n) (D U : Field)
    (hD : Measurable D) (hU : Measurable U)
    (hD₂ : ∀ η, MemLp (fun q => arr (boxArr Q D η q)) 2 (condLaw β Q η))
    (hU₂ : ∀ η, MemLp (fun q => arr (boxArr Q U η q)) 2 (condLaw β Q η))
    (a c : ℝ) :
    Measurable fun η => ‖a • boxCls β Q D η - c • pointProjection β Q U η‖ := by
  let κ := ScreenInterior.conditionalKernel hn β Q
  have hκ (η : Ω) : IsFiniteMeasure (κ η) := by
    change IsFiniteMeasure (condLaw β Q η)
    let := isProbabilityMeasure_condLaw hn β Q η
    infer_instance
  have hM (H : Field) (hH : Measurable H) :
      Measurable fun z : Ω × Config Q n => boxArr Q H z.1 z.2 :=
    Measurable.of_eval fun I =>
      (measurable_pi_apply _).comp (hH.comp (Bg.LawKernel.continuous_glue_joint Q).measurable)
  exact measurable_gradient_residual_norm κ hκ
    (fun z => boxArr Q D z.1 z.2) (fun z => boxArr Q U z.1 z.2)
    (hM D hD) (hM U hU) hD₂ hU₂ a c

private theorem copy_triangle (D U V W : Field) (η : Ω) (a c : ℝ) (hc : 0 ≤ c)
    (hU : MemLp (fun q => arr (boxArr Q U η q)) 2 (condLaw β Q η))
    (hV : MemLp (fun q => arr (boxArr Q V η q)) 2 (condLaw β Q η))
    (hW : MemLp (fun q => arr (boxArr Q W η q)) 2 (condLaw β Q η)) :
    ‖a • boxCls β Q D η - c • pointProjection β Q U η‖ ≤
      ‖a • boxCls β Q D η - c • pointProjection β Q W η‖ +
        c * (pointProjectionNorm β Q (U - V) η + pointProjectionNorm β Q (V - W) η) := by
  let X := a • boxCls β Q D η - c • pointProjection β Q W η
  let Y := c • pointProjection β Q (U - V) η
  let Z := c • pointProjection β Q (V - W) η
  have he : a • boxCls β Q D η - c • pointProjection β Q U η = X - Y - Z := by
    dsimp only [X, Y, Z]
    rw [pointProjection_sub U V η hU hV, pointProjection_sub V W η hV hW,
      smul_sub, smul_sub]
    abel
  rw [he]
  calc
    ‖X - Y - Z‖ ≤ ‖X - Y‖ + ‖Z‖ := norm_sub_le _ _
    _ ≤ ‖X‖ + ‖Y‖ + ‖Z‖ := by gcongr; exact norm_sub_le _ _
    _ = _ := by
      dsimp only [X, Y, Z, pointProjectionNorm]
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hc, mul_add]
      ring

end FieldLiftSums

theorem FieldLiftCopy.proof : FieldLiftCopy.Stmt := by
  classical
  intro n R _ β T c p Q _ hc hp μ D U V W hfields d e f hd he hf hUV hVW hW
  by_cases hn : 0 < n
  · have hD' := hfields D (by simp)
    have hU' := hfields U (by simp)
    have hV' := hfields V (by simp)
    have hW' := hfields W (by simp)
    have hM := measurable_box_residual (β := β) (Q := Q) hn D U
      hD'.1 hU'.1 hD'.2 hU'.2 (Real.sqrt T) c
    let G := fun η => ‖Real.sqrt T • boxCls β Q D η - c • pointProjection β Q W η‖
    let H := pointProjectionNorm β Q (U - V)
    let I := pointProjectionNorm β Q (V - W)
    let s := ENNReal.ofReal p
    have hs : 1 ≤ s := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    change eLpNorm H s μ ≤ ENNReal.ofReal d at hUV
    change eLpNorm I s μ ≤ ENNReal.ofReal e at hVW
    change eLpNorm G s μ ≤ ENNReal.ofReal f at hW
    calc
      _ ≤ eLpNorm (G + c • (H + I)) s μ := by
        apply eLpNorm_mono_real hM.aestronglyMeasurable
        intro η
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact copy_triangle D U V W η (Real.sqrt T) c hc (hU'.2 η) (hV'.2 η) (hW'.2 η)
      _ ≤ eLpNorm G s μ + eLpNorm (c • (H + I)) s μ := eLpNorm_add_le hs
      _ = eLpNorm G s μ + ENNReal.ofReal c * eLpNorm (H + I) s μ := by
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hc]
      _ ≤ ENNReal.ofReal f + ENNReal.ofReal c * (ENNReal.ofReal d + ENNReal.ofReal e) := by
        gcongr
        exact (eLpNorm_add_le hs).trans (add_le_add hUV hVW)
      _ = _ := by
        rw [← ENNReal.ofReal_add hd he, ← ENNReal.ofReal_mul hc,
          ← ENNReal.ofReal_add hf (mul_nonneg hc (add_nonneg hd he))]
  · have hn₀ : n = 0 := by omega
    subst n
    have : IsEmpty (Config (Site R R) 0) := ⟨fun q => by
      have hq := (q 0).property
      have hz : ((q 0 : Sph 0) : Amb 0) = 0 := Subsingleton.elim _ _
      rw [hz] at hq
      simp at hq⟩
    have hμ : μ = 0 := Measure.eq_zero_of_isEmpty _
    rw [hμ, eLpNorm_measure_zero]
    exact zero_le

end SigmaModel
