module

public import KPZ.Proofs.Foundations.Flow.KernelBound.KernelJet
public import KPZ.Proofs.Foundations.Flow.KernelBound.Version
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Smooth periodised kernels in endpoint coordinates

The averaged jets satisfy the hypotheses for a smooth version. The
opposite-sign noise is again regular white noise, with the same uniform bounds.
-/

public section

open MeasureTheory
open scoped ENNReal Interval InnerProductSpace

namespace KPZ.Foundations.KernelProof

variable {l : ℝ≥0∞}

/-- Changing the sign preserves the regular white-noise hypotheses. -/
theorem regularWhiteNoise_neg {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P) :
    IsRegularWhiteNoise l (fun h ω => -ξ h ω) P := by
  refine ⟨⟨hξ.measurable_uncurry.neg, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [neg_one_smul] using hξ.isGaussianProcess.smul (fun _ => (-1 : ℝ))
  · intro h
    rw [integral_neg, hξ.integral_eq_zero, neg_zero]
  · intro h k
    simp only [neg_mul_neg, hξ.integral_mul]
  · intro n g hg
    exact (hξ.continuous_smooth n g hg).mono fun _ h => h.neg

/-- Smooth kernel version with bounds over a shifted coordinate box. -/
theorem exists_smooth_kernel (h1 : RegularDeriv.Stmt) (h2 : SmoothVersion.Stmt)
    (h3 : ProfileDerivBound.Stmt) (η : Mollifier) {d : ℝ} (hd : 0 < d) (hl : 0 < l.toReal)
    (j : ℕ) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (V : ℝ) {L : ℝ} (hL : 0 < L)
    (offset : Fin 4 → ℝ) :
    ∃ C : ℕ → ℝ, (∀ p, 0 ≤ C p) ∧ ∀ {v : ℝ}, 0 ≤ v → v ≤ V →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      ∀ s t : ℝ, τ₀ ≤ t - s → t - s ≤ 1 →
      ∃ F : Ω → (Fin 4 → ℝ) → ℝ, Measurable (Function.uncurry F) ∧
        (∀ z, ∀ᵐ ω ∂P, 0 ≤ F ω z ∧ ENNReal.ofReal (F ω z) =
          torusKernel η d v ξ s t (endpoints (z - offset)) ω) ∧
        (∀ᵐ ω ∂P, ContDiff ℝ (⊤ : ℕ∞) (F ω)) ∧
        ∀ p : ℕ, 1 ≤ p → ∫⁻ ω, boxDerivSup j L (F ω) ^ p ∂P ≤ ENNReal.ofReal (C p) := by
  choose D _ hD using fun m =>
    exists_averagedJet_bound (l := l) h1 h3 η hd hl (m + 4) hτ₀ V
  obtain ⟨C, hC, h⟩ := exists_smoothVersion_moments h2 4 j hL D
  refine ⟨C, hC, ?_⟩
  intro v hv hV Ω _ P _ ξ hξ s t hτ hτ₁
  let J (α : List (Fin 4)) (z : Fin 4 → ℝ) (ω : Ω) :=
    averagedJet η d v ξ s t α (z - offset) ω
  have hl' : 0 < l := (ENNReal.toReal_pos_iff.mp hl).1
  have hD' (m : ℕ) := hD m hv hV P ξ hξ s t hτ hτ₁
  have hm (α : List (Fin 4)) : Measurable (Function.uncurry (J α)) :=
    (measurable_averagedJet η hd hv hl' hξ.measurable_uncurry s t α).comp
      ((measurable_fst.sub_const offset).prodMk measurable_snd)
  have hM (m : ℕ) (α : List (Fin 4)) (ha : α.length ≤ m + 4) (z : Fin 4 → ℝ) (p : ℕ)
      (hp : 1 ≤ p) : ∫⁻ ω, ENNReal.ofReal |J α z ω| ^ p ∂P ≤ ENNReal.ofReal (D m p) :=
    (hD' m).1 α ha (z - offset) p hp
  have hi (α : List (Fin 4)) (i : Fin 4) (z : Fin 4 → ℝ) (r : ℝ) :
      ∀ᵐ ω ∂P, J α (z + r • Pi.single i 1) ω - J α z ω =
        ∫ θ in 0..r, J (i :: α) (z + θ • Pi.single i 1) ω := by
    have H := (hD' α.length).2.1 α (by omega) i (z - offset) r
    simpa only [J, add_sub_right_comm] using H
  obtain ⟨F, hF, hEq, hSmooth, hMom⟩ := h Ω P J hm hM hi
  refine ⟨F, hF, fun z => ?_, hSmooth, hMom⟩
  have hst := sub_pos.mp (hτ₀.trans_le hτ)
  have hK := ae_ofReal_averagedJet_nil η hd hv hl' hξ hst (z - offset) ((hD' 0).2.2 (z - offset))
  filter_upwards [hEq z, hK] with ω he hω
  rw [he]
  exact ⟨averagedJet_nil_nonneg η d v ξ hst (z - offset) ω, hω⟩

end KPZ.Foundations.KernelProof
