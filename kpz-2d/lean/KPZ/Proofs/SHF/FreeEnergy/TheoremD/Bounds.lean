module

public import KPZ.Statements.SHF.FreeEnergy
import KPZ.Proofs.SHF.FreeEnergy.TheoremD.Units
import KPZ.Proofs.SHF.Transfer.Unconditional
import KPZ.Proofs.SHF.Transfer.Basic
import KPZ.Proofs.SHF.KernelLimit.MomentsBound

/-!
# Theorem D of the SHF paper: "negative", the parameter, and parts (b), (c)

Source: `paper-shf/sections/01-introduction.tex:232-249` (Theorem D `t.D`), proof
`06-fluctuations.tex:185-189`: "(b) and (c) By (e.dict.theta) these are Proposition 2.4(ii),
(iv) and (v) at the time `T/R_*²`", and `γ₀ < 0` by the bounds of Proposition 2.4(ii).

For a reference limit point `Z₀` and `R = R_*(θ)`, `Z = dilate R Z₀`:
`G_θ(T) = G^*_{T/R²}`, `A_θ(T) = A_*(T/R²)` and `γ₀ e^θ T = γ_* T/R²` (`TheoremD/Units.lean`).
The `L^p` bound of (b) is Proposition 2.4(vi) at `x = y = 0` and `α = 1`.

* `theoremD_bounds`: the constants `C, T₀, C(p)` of Theorem D (those of Proposition 2.4), with
  `γ₀ < 0` and, for every `θ`, `γ₀(dilate R_*(θ) Z₀, θ) = γ₀`, (b) and (c).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF.TheoremDProof

/-- **Theorem D: `γ₀ < 0`, the parameter, (b) and (c)**, with the constants of
Proposition 2.4. -/
theorem theoremD_bounds (η : Mollifier) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∃ Cp : ℝ → ℝ, (∀ p, 0 < Cp p) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z₀ : Flow Ω),
      IsRefLimitPoint η P Z₀ →
      gammaZero η (thetaStar η) P Z₀ < 0 ∧
      ∀ θ : ℝ,
        gammaZero η θ P (dilate (unitLength η θ) Z₀) = gammaZero η (thetaStar η) P Z₀ ∧
        (∀ T : ℝ, 2 * unitLength η θ ^ 2 < T →
          -C ≤ gammaZero η (thetaStar η) P Z₀ * Real.exp θ * T -
              ∫ ω, flowGain (dilate (unitLength η θ) Z₀) (unitLength η θ ^ 2) 0 T 0 0 ω ∂P ∧
          gammaZero η (thetaStar η) P Z₀ * Real.exp θ * T -
              ∫ ω, flowGain (dilate (unitLength η θ) Z₀) (unitLength η θ ^ 2) 0 T 0 0 ω ∂P ≤
            C * min (flowSize P (dilate (unitLength η θ) Z₀) (unitLength η θ ^ 2) T)
              ((T / unitLength η θ ^ 2) ^ (3 / 5 : ℝ)) ∧
          ∀ p : ℝ, 1 ≤ p → eLpNorm (fun ω =>
              flowGain (dilate (unitLength η θ) Z₀) (unitLength η θ ^ 2) 0 T 0 0 ω -
                gammaZero η (thetaStar η) P Z₀ * Real.exp θ * T) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal
              (Cp p * flowSize P (dilate (unitLength η θ) Z₀) (unitLength η θ ^ 2) T)) ∧
        (∀ T z : ℝ, T₀ * unitLength η θ ^ 2 ≤ T → 0 ≤ z →
          ENNReal.ofReal (Real.exp (-C * (1 + z) ^ 2)) ≤
            P {ω | gammaZero η (thetaStar η) P Z₀ * Real.exp θ * T +
                z * flowSize P (dilate (unitLength η θ) Z₀) (unitLength η θ ^ 2) T ≤
              flowGain (dilate (unitLength η θ) Z₀) (unitLength η θ ^ 2) 0 T 0 0 ω}) := by
  obtain ⟨δ, T₀, C, c, -, -, -, hC, hc, Cpα, hCpα, hB⟩ := transfer_partBounds.2 η
  refine ⟨C, T₀, hC, fun p => Cpα p 1, fun p => hCpα p 1, fun Ω _ P _ Z₀ hZ₀ => ?_⟩
  obtain ⟨hlim, -, hγu, hmean, -, hv, hvi⟩ := hB Ω P Z₀ hZ₀
  set γ := flowFreeEnergy P Z₀ 1 with hγdef
  refine ⟨?_, fun θ => ?_⟩
  · rw [gammaZero_thetaStar]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)
  set R := unitLength η θ with hRdef
  have hR : 0 < R := unitLength_pos η θ
  have hR2 : 0 < R ^ 2 := by positivity
  have hγT (T : ℝ) : gammaZero η (thetaStar η) P Z₀ * Real.exp θ * T = γ * (T / R ^ 2) := by
    rw [gammaZero_mul_exp, mul_div_assoc', div_mul_eq_mul_div]
  have hG := flowGain_dilate_one Z₀ hR
  have hA := flowSize_dilate_one P Z₀ hR
  refine ⟨gammaZero_dilate_eq η θ P Z₀ hlim, fun T hT => ?_, fun T z hT hz => ?_⟩
  · have hS : 2 < T / R ^ 2 := by rw [lt_div_iff₀ hR2]; linarith
    obtain ⟨h1, h2⟩ := hmean (T / R ^ 2) hS.le
    simp only [hγT, hG, hA]
    refine ⟨h1, h2, fun p hp => ?_⟩
    obtain ⟨M, hM, hMp⟩ := hvi (T / R ^ 2) 1 p hS.le one_pos hp
    have hmeas : Measurable (flowGain Z₀ 1 0 (T / R ^ 2) 0 0) :=
      measurable_flowGain_of (q := ⟨(1, 0, T / R ^ 2), one_pos, by linarith⟩)
        (measurable_flowKernel_of_isRandomFlow hZ₀.1 _ 0 0)
    refine le_trans (eLpNorm_mono_ae_real (hmeas.sub_const _).aestronglyMeasurable ?_) hMp
    filter_upwards [hM] with ω hω
    have h00 := hω 0 0
    rw [smul_zero, norm_zero, add_zero, add_zero, Real.rpow_one, mul_one] at h00
    rw [Real.norm_eq_abs]
    exact h00
  · have hS : T₀ ≤ T / R ^ 2 := by rw [le_div_iff₀ hR2]; exact hT
    simp only [hγT, hG, hA]
    exact hv (T / R ^ 2) z hS hz

end KPZ.SHF.TheoremDProof
