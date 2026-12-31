module

public import SigmaModel.Proofs.Grad.PrefixPath.Path
import Mathlib.MeasureTheory.Measure.Prod

/-! Gradient cost along a path with dominated intermediate laws, P2:L3997–4000. -/

public section

namespace SigmaModel.DelMicroscopicInsertion

open Compact Grad GradPrefixPathCost MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The quadratic endpoint cost of smooth paths with uniformly dominated marginals. -/
theorem lintegral_path_cost {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    {f : Config X n → ℂ} {D : Set (Config X n)} (hD : IsOpen D)
    (hfs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart D))
    (μ : Measure (Config X n)) [SFinite μ] (P : Finset X) (M : ℝ) (hM : 0 ≤ M)
    (γ : ℝ → Config X n → Config X n) (hm : Measurable (Function.uncurry γ))
    (hγD : ∀ q u, u ∈ Icc (0 : ℝ) 1 → γ u q ∈ D)
    (hs : ∀ q x, ContDiff ℝ (⊤ : ℕ∞) (fun u => (γ u q x : Amb n)))
    (hfix : ∀ q x, x ∉ P → ∀ u ∈ Icc (0 : ℝ) 1, γ u q x = γ 0 q x)
    (hspeed : ∀ q u, u ∈ Icc (0 : ℝ) 1 → ∀ v ∈ Icc (0 : ℝ) 1, ∀ x,
      ‖(γ u q x : Amb n) - (γ v q x : Amb n)‖ ≤ M * |u - v|)
    (ν : Measure (Config X n)) (K : ℝ≥0∞)
    (hdom : ∀ u ∈ Ioc (0 : ℝ) 1, μ.map (γ u) ≤ K • ν) :
    ∫⁻ q, ENNReal.ofReal (‖f (γ 1 q) - f (γ 0 q)‖^2) ∂μ ≤
      ENNReal.ofReal (P.card * M^2) * (K *
        ∫⁻ q, ENNReal.ofReal (∑ x ∈ P, complexSiteSq f q x) ∂ν) := by
  let G (q : Config X n) := ENNReal.ofReal (∑ x ∈ P, complexSiteSq f q x)
  let L := ENNReal.ofReal (P.card * M^2)
  let I := Ioc (0 : ℝ) 1
  let timeLaw := (volume : Measure ℝ).restrict I
  have hG : Measurable G := by
    exact (Finset.measurable_sum _ fun x _ => measurable_complexSiteSq f x).ennreal_ofReal
  have hGM : Measurable (fun z : ℝ × Config X n => G (γ z.1 z.2)) := hG.comp hm
  have hGsec (u : ℝ) : Measurable (γ u) := by
    exact hm.comp (measurable_const.prodMk measurable_id)
  have hpoint (q : Config X n) : ENNReal.ofReal (‖f (γ 1 q) - f (γ 0 q)‖^2) ≤
      ∫⁻ u, L * G (γ u q) ∂timeLaw := by
    have h := sq_norm_sub_path_le f D hD hfs (fun u => γ u q) (hs q)
      (hγD q) P (hfix q) M hM (fun u hu v hv => hspeed q u hu v hv) 0
    rw [norm_sub_rev] at h
    simpa [L, G, timeLaw, I, ENNReal.ofReal_mul (show 0 ≤ (P.card : ℝ) * M^2 by positivity)] using h
  have hdom' {u : ℝ} (hu : u ∈ I) : ∫⁻ q, G (γ u q) ∂μ ≤ K * ∫⁻ q, G q ∂ν := by
    rw [← lintegral_map hG (hGsec u)]
    exact (lintegral_mono' (hdom u hu) le_rfl).trans_eq
      (by rw [lintegral_smul_measure, smul_eq_mul])
  calc
    _ ≤ ∫⁻ q, ∫⁻ u, L * G (γ u q) ∂timeLaw ∂μ := lintegral_mono hpoint
    _ = ∫⁻ u, ∫⁻ q, L * G (γ u q) ∂μ ∂timeLaw :=
      (lintegral_prod_symm' _ (measurable_const.mul hGM)).symm.trans
        (lintegral_prod _ (measurable_const.mul hGM).aemeasurable)
    _ ≤ ∫⁻ _ : ℝ, L * (K * ∫⁻ q, G q ∂ν) ∂timeLaw := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro u hu
      rw [lintegral_const_mul L (show Measurable (fun q => G (γ u q)) from hG.comp (hGsec u))]
      exact mul_le_mul_right (hdom' hu) _
    _ = _ := by simp [timeLaw, I, G, L]

end

end SigmaModel.DelMicroscopicInsertion

