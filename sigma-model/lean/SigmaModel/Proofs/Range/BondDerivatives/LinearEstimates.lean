module

public import SigmaModel.Statements.Range.Bonds
public import SigmaModel.Proofs.Spin.SameAncestor.TiltMoments
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.MeanValue

/-! Norm and scalar integration estimates for P2:L6438–6443. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace

namespace SigmaModel.BondDerivatives

variable {R n : ℕ} [NeZero R]

theorem continuous_bondV (β : ℝ) (f : Site R R → ℝ) :
    Continuous (relaxBondV (n := n) β f) := by
  unfold relaxBondV
  fun_prop

theorem bondW_norm_le (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ]
    (β : ℝ) (f : Site R R → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : eLpNorm (relaxBondV (n := n) β f) 4 μ ≤ ENNReal.ofReal δ) :
    ‖relaxBondW μ β f‖ ≤ 2 * δ ^ 2 := by
  have hv4 : MemLp (relaxBondV (n := n) β f) 4 μ :=
    (continuous_bondV (n := n) β f).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨him, hi⟩ := SpinSameAncestor.inner_memLp_four μ hv4 hv4
  let E := relaxBondEnergy (n := n) β f
  have he : MemLp E 2 μ :=
    E.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he2 : eLpNorm E 2 μ ≤ ENNReal.ofReal δ * ENNReal.ofReal δ := by
    have eq : eLpNorm E 2 μ =
        eLpNorm (fun q => ⟪relaxBondV β f q, relaxBondV β f q⟫_ℝ) 2 μ := by
      refine eLpNorm_congr_norm_ae (g := fun q => ⟪relaxBondV β f q, relaxBondV β f q⟫_ℝ)
        he.aestronglyMeasurable him.aestronglyMeasurable ?_
      exact ae_of_all _ fun q => by
        simp [E, relaxBondEnergy]
    rw [eq]
    exact hi.trans (mul_le_mul' hf hf)
  obtain ⟨_, hc⟩ := SpinSameAncestor.center_bound μ (by norm_num : (1 : ℝ≥0∞) ≤ 2) he
  have hw : (relaxBondW μ β f : Config (Site R R) n → ℂ) =ᵐ[μ]
      fun q => E q - ∫ y, E y ∂μ := by
    change (ContinuousMap.toLp 2 μ ℂ E - Lp.const 2 μ (∫ q, E q ∂μ) :
      FunL2 μ) =ᵐ[μ] _
    filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 2 μ ℂ E)
      (Lp.const 2 μ (∫ q, E q ∂μ)), ContinuousMap.coeFn_toLp μ E (p := 2) (𝕜 := ℂ),
      Lp.coeFn_const 2 μ (∫ q, E q ∂μ)] with q h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, h₃]
    rfl
  rw [Lp.norm_def, eLpNorm_congr_ae hw]
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
    (hc.trans (mul_le_mul' (le_refl 2) he2))
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ, pow_two] using h

theorem bondV_translate (β : ℝ) (b : Site R R) (q : Config (Site R R) n) :
    relaxBondV β (fun x => relaxBondF R (x - b)) q =
      √β • ((q b : Amb n) - (q (b + step R R 1) : Amb n)) := by
  classical
  unfold relaxBondV relaxBondF
  simp only [sub_smul, Finset.sum_sub_distrib,
    sub_eq_iff_eq_add, add_comm (step R R 1) b]
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, zero_add]

theorem bondA_abs_le (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ]
    (β t M δ : ℝ) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hg : eLpNorm (relaxBondV (n := n) β (relaxBondG R)) 4 μ ≤ ENNReal.ofReal M)
    (hf : eLpNorm (relaxBondV (n := n) β (relaxBondHeat t (relaxBondF R))) 4 μ ≤
      ENNReal.ofReal δ) :
    |relaxBondA μ β t| ≤ M * δ := by
  let g := relaxBondV (n := n) β (relaxBondG R)
  let f := relaxBondV (n := n) β (relaxBondHeat t (relaxBondF R))
  have hgm : MemLp g 4 μ := (continuous_bondV _ _).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hfm : MemLp f 4 μ := (continuous_bondV _ _).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  obtain ⟨hm, hb⟩ := SpinSameAncestor.inner_memLp_four μ hgm hfm
  let h := fun q => ⟪g q, f q⟫_ℝ
  have h1 : eLpNorm h 1 μ ≤ ENNReal.ofReal (M * δ) := by
    rw [ENNReal.ofReal_mul hM]
    exact (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
      (hb.trans (mul_le_mul' hg hf))
  calc
    |relaxBondA μ β t| = ‖∫ q, h q ∂μ‖ := rfl
    _ ≤ ∫ q, ‖h q‖ ∂μ := norm_integral_le_integral_norm _
    _ = (eLpNorm h 1 μ).toReal := by
      rw [integral_norm_eq_lintegral_enorm hm.aestronglyMeasurable,
        eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable]
    _ ≤ M * δ := by
      simpa [ENNReal.toReal_ofReal (mul_nonneg hM hδ)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
