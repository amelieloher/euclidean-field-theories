module

public import SigmaModel.Defs.Loc.Action
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform
public import SigmaModel.Proofs.Bg.Sphere.Zonal.Commutes
public import SigmaModel.Proofs.Bg.Sphere.Zonal.Smoothing
public import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.DilationProduct

/-!
# Signed zonal averages for SpinActionSmoothing

The smoothing preserves rotation invariance and passes the controlled jets
through the average (l.spin.action, L3275–L3280).
-/

public section

open MeasureTheory

namespace SigmaModel.SpinSmoothing

open Bg

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem zonalAverage_invariant (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    {F : Config ι n → ℝ} (hF : StronglyMeasurable F)
    (hInv : ∀ q g, F (rotConfig g q) = F q) (q : Config ι n) (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    zonalAverage ε F (rotConfig g q) = zonalAverage ε F q := by
  let μ := productUnif ι n
  let rot : Config ι n → Config ι n := rotConfig g
  have hm : MeasurePreserving rot μ μ := ProductRotation.proof n (fun _ : ι => g)
  let f : Config ι n → ℝ := fun v => (∏ x, zonalDensity ε (rot q x) (v x)) • F v
  have hc : Continuous (fun v : Config ι n => ∏ x, zonalDensity ε (rot q x) (v x)) :=
    continuous_finsetProd _ fun x _ => (Zonal.continuous_density ε _).comp (continuous_apply x)
  have hf : StronglyMeasurable f := hc.stronglyMeasurable.smul hF
  calc
    _ = ∫ v, f v ∂μ := rfl
    _ = ∫ v, f (rot v) ∂μ := by
      rw [← integral_map hm.measurable.aemeasurable, hm.map_eq]
      rw [hm.map_eq]
      exact hf.aestronglyMeasurable
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with v
      simp only [f, rot, hInv]
      congr 1
      apply Finset.prod_congr rfl
      intro x _
      exact (ZonalDensity.proof n hn ε hε hε' (q x)).2.2.2 (v x) |>.2.2.2 g

private theorem rotWord_smooth (w : List (ι × (Amb n →L[ℝ] Amb n)))
    {F : (ι → Amb n) → ℝ} (hF : ContDiff ℝ (⊤ : ENat) F) : ContDiff ℝ (⊤ : ENat) (rotWord w F) := by
  induction w with
  | nil => exact hF
  | cons a w ih =>
    exact (ih.fderiv_right (by simp)).clm_apply (siteGenerator a.1 a.2).contDiff

theorem rotWord_signedSum {J : Type*} (s : Finset J) (c : J → ℝ)
    (G : J → (ι → Amb n) → ℝ) (hG : ∀ j, ContDiff ℝ (⊤ : ENat) (G j))
    (w : List (ι × (Amb n →L[ℝ] Amb n))) (v : ι → Amb n) :
    rotWord w (fun u => ∑ j ∈ s, c j • G j u) v = ∑ j ∈ s, c j • rotWord w (G j) v := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih =>
    change fderiv ℝ (rotWord w (fun u => ∑ j ∈ s, c j • G j u)) v
      (siteGenerator a.1 a.2 v) = _
    rw [funext ih, fderiv_fun_sum fun j _ =>
      (((rotWord_smooth w (hG j)).const_smul (c j)).differentiable (by simp)).differentiableAt]
    rw [sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    change fderiv ℝ (c j • rotWord w (G j)) v _ = _
    rw [fderiv_const_smul (((rotWord_smooth w (hG j)).differentiable (by simp)).differentiableAt)]
    rfl

end SigmaModel.SpinSmoothing
