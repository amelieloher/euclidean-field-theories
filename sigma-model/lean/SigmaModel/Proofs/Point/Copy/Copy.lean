module

public import SigmaModel.Proofs.Point.Copy.Measurable
public import SigmaModel.Proofs.Cost.LabelOne.Closed.CostLabelOneCopy

/-! `PointProjectCopy.Stmt`, L7582–L7587.
Adapt the assembly in the repository's repair-point/CopyAssembly.lean
to the current Cost and Point history signatures. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- The one-label Cost estimate bounds the two projected norms by exterior duality. -/
theorem PointProjectCopy.proof_of (hW : PointProjectWeighted.Stmt)
    (hC : PointProjectContract.Stmt) : PointProjectCopy.Stmt := by
  intro n hn φ Agrid Fclass hφ
  obtain ⟨L₀, _, h⟩ := CostLabelOneCopy.proof n hn φ Agrid Fclass hφ
  refine ⟨max 4 L₀, le_max_left _ _, ?_⟩
  intro L _ hL hdy K A σpoly hrules Pcut Dlog H M₀ p hA hP hH hM₀ hp
  have hL₁ : 1 ≤ L := by have := le_max_left 4 L₀; omega
  have hL₂ : 2 ≤ L := by omega
  obtain ⟨q₀, hq₀, h⟩ := h L ((le_max_right _ _).trans hL) hdy K A σpoly hrules
    Pcut Dlog H M₀ p 1 hA hP hH hM₀ hp.le le_rfl
    (p / 2) (by linarith) (by linarith)
  obtain ⟨C, Pmin, hC₀, hPmin, h⟩ := h (max q₀ p) (le_max_left _ _)
  refine ⟨max q₀ p, C + 1, Pmin, le_max_right _ _, by linarith, hPmin, ?_⟩
  intro Pper hPper
  obtain ⟨Bmin, hBmin, h⟩ := h Pper hPper
  refine ⟨Bmin, hBmin, ?_⟩
  intro s β b B Y κ Cfree Jhist T _ hκ hκ₀ hfree hβ X i j J hij hB hreg hmar hpast
    o Q w inner μ ν F hF hFq hsupp U
  have hT : 3 ≤ T 0 := hreg.2.2.1
  obtain ⟨hUm, hU₂⟩ := PointCopyMeasurable.proof n hn φ Agrid hφ L hL₂ hdy K A σpoly
    hrules Pcut Dlog H M₀ Pper β s b B Y Jhist j i T hij hreg _
    (hq₀.trans (le_max_left _ _)) F hF hFq
  have hr : (0 : ℝ) < (L : ℝ) ^ j := by
    have : (0 : ℝ) < L := by exact_mod_cast hL₁
    positivity
  have hrle : (L : ℝ) ^ i ≤ (L : ℝ) ^ j :=
    pow_le_pow_right₀ (by exact_mod_cast hL₁) hij
  have hsq : 0 ≤ Bg.MixedNorm.squareNorm ν (max q₀ p) (fun a h => F h a) :=
    Real.sqrt_nonneg _
  obtain ⟨hPm, hPle⟩ := hC n (T 0) hn hT β _ hβ hr Q U hUm
  refine ⟨eLpNorm_mono_real hPm.aestronglyMeasurable fun η => ?_, ?_⟩
  · refine (Real.norm_of_nonneg ?_).le.trans (hPle η)
    exact norm_nonneg _
  · refine hW n (T 0) hn hT β _ p _ hβ hr hp (by positivity) Q U hUm hU₂ ?_
    intro v hv V D hV hD hclass hen
    refine (h s β b B Y κ Cfree Jhist T hκ hκ₀ hfree J j i hij hB hreg hmar hpast
      o _ hrle v hv (fun a h => F h a) (fun a =>
        ⟨⟨(measurable_pi_apply a).comp hF.1, fun x y hxy => congrFun (hF.2 hxy) a⟩,
          hFq a⟩) hsupp V D hV hD hclass hen).trans ?_
    gcongr
    linarith

end SigmaModel
