module

public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.Annulus
public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.DyadicSums
public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.MultiplierProfile
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The dyadic Fourier series of Green differences

The integrable annular norms justify the sum of Fourier coefficients in
L2578–L2584. An initial exterior term is smooth on the full momentum torus.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Bg.GreenBounds

private theorem integrable_tsum_of_integral_norm {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (F : ℕ → α → ℂ) (hm : ∀ j, Measurable (F j))
    (hFi : ∀ j, Integrable (F j) μ)
    (hs : Summable (fun j => ∫ u, ‖F j u‖ ∂μ)) :
    Integrable (fun u => ∑' j, F j u) μ := by
  have hh (j : ℕ) : (∫⁻ u, ‖F j u‖ₑ ∂μ) = ‖∫ u, ‖F j u‖ ∂μ‖ₑ := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hFi j),
      Real.enorm_eq_ofReal (integral_nonneg (fun u => norm_nonneg (F j u)))]
  have hme : ∀ j, AEMeasurable (fun u => ‖F j u‖ₑ) μ := fun j =>
    (hm j).enorm.aemeasurable
  have ht : (∑' j, (∫⁻ u, ‖F j u‖ₑ ∂μ)) ≠ ∞ := by
    simp_rw [hh]
    exact tsum_enorm_ne_top_iff_summable_norm.mpr hs.abs
  have hbd : (∫⁻ u, ∑' j, ‖F j u‖ₑ ∂μ) < ∞ := by
    rw [lintegral_tsum hme]
    exact lt_top_iff_ne_top.mpr ht
  have hle (u : α) : ‖∑' j, F j u‖ₑ ≤ ∑' j, ‖F j u‖ₑ := enorm_tsum_le_tsum_enorm
  have hm' : Measurable (fun u => ∑' j, F j u) := Measurable.tsum hm
  exact ⟨hm'.aestronglyMeasurable, (lintegral_mono hle).trans_lt hbd⟩

private theorem wave_norm_real (p : Fin 2 → ℝ) (x : Lattice) :
    ‖latticeWave (fun i => (p i : ℂ)) x‖ = 1 := by
  rw [latticeWave, mul_comm Complex.I]
  have h : ((↑(∑ i, p i * (x i : ℝ)) : ℂ)) = ∑ i, (p i : ℂ) * (x i : ℂ) := by
    push_cast
    rfl
  rw [← h, Complex.norm_exp_ofReal_mul_I]

private theorem greenAnnulus_integral (us : List (Fin 2 × Bool)) (j : ℕ) (B : ℝ)
    (hB : 0 < B) (h : ∀ p, (∀ i, |p i| ≤ Real.pi) →
      ‖greenAnnulus us (greenScale j) p‖ ≤ B * greenScale j ^ ((us.length : ℤ) - 2)) :
    (∫ u in unitMomentumCube, ‖greenAnnulus us (greenScale j) (fun i => 2 * Real.pi * u i)‖) ≤
      B * greenScale j ^ us.length :=
  annulus_integral_norm_le _ _ _ (greenScale_pos j) (greenScale_le_one j) hB.le _
    (greenAnnulus_support us (greenScale_pos j)) h

/-- The complex integral of the differentiated multiplier converges and is the
sum of the exterior and annular coefficients. -/
theorem planeCoeff_green_decomposition (us : List (Fin 2 × Bool)) (hk : 1 ≤ us.length)
    (z : Lattice) :
    let P : (Fin 2 → ℝ) → Fin 2 → ℝ := fun u i => 2 * Real.pi * u i
    IntegrableOn (fun u => differenceMultiplier us (P u) *
      latticeWave (fun i => -(P u i : ℂ)) z) unitMomentumCube ∧
    HasSum (fun j => planeCoeff (greenAnnulus us (greenScale j)) z)
      (planeCoeff (differenceMultiplier us) z - planeCoeff (greenExterior us) z) := by
  intro P
  let W (u : Fin 2 → ℝ) := latticeWave (fun i => -(P u i : ℂ)) z
  let F (j : ℕ) (u : Fin 2 → ℝ) := greenAnnulus us (greenScale j) (P u) * W u
  let G (u : Fin 2 → ℝ) := greenExterior us (P u) * W u
  have hP : Continuous P := continuous_pi fun _ => continuous_const.mul (continuous_apply _)
  have hW : Continuous W := by unfold W latticeWave P; fun_prop
  have hc (j : ℕ) : Continuous (F j) :=
    (((contDiff_greenAnnulus 0 us (greenScale_pos j)).continuous.comp hP)).mul hW
  have hG : IntegrableOn G unitMomentumCube :=
    (((contDiff_greenExterior 0 us).continuous.comp hP).mul hW)
      |>.continuousOn.integrableOn_compact isCompact_Icc
  obtain ⟨B, hB, hb⟩ := greenAnnulus_derivative_bounds us 0
  have hg (j : ℕ) : (∫ u in unitMomentumCube, ‖F j u‖) ≤ B * greenScale j ^ us.length := by
    have hw (u : Fin 2 → ℝ) : ‖W u‖ = 1 := by
      simpa only [W, Complex.ofReal_neg] using wave_norm_real (fun i => -P u i) z
    simp only [F, norm_mul, hw, mul_one]
    refine greenAnnulus_integral us j B hB (fun p hp => ?_)
    simpa only [norm_iteratedFDeriv_zero, Int.natCast_zero, sub_zero] using
      hb (greenScale j) (greenScale_pos j) (greenScale_le_one j) 0 le_rfl p hp
  have hs : Summable (fun j => ∫ u in unitMomentumCube, ‖F j u‖) :=
    ((summable_dyadic_pow us.length hk).mul_left B).of_nonneg_of_le
      (fun _ => integral_nonneg (fun u => norm_nonneg _)) hg
  have hFi (j : ℕ) : IntegrableOn (F j) unitMomentumCube :=
    (hc j).continuousOn.integrableOn_compact isCompact_Icc
  have hT := integrable_tsum_of_integral_norm (volume.restrict unitMomentumCube)
    F (fun j => (hc j).measurable) hFi hs
  have hpoint (u : Fin 2 → ℝ) : differenceMultiplier us (P u) * W u =
      G u + ∑' j, F j u := by
    change _ = _ + ∑' j, greenAnnulus us (greenScale j) (P u) * W u
    rw [((hasSum_greenAnnulus us (P u)).mul_right (W u)).tsum_eq]
    unfold G
    ring
  constructor
  · change IntegrableOn (fun u => differenceMultiplier us (P u) * W u) unitMomentumCube
    simp_rw [hpoint]
    exact hG.add hT
  · have hh := hasSum_integral_of_summable_integral_norm hFi hs
    have hsum : (∫ u in unitMomentumCube, ∑' j, F j u) =
        planeCoeff (differenceMultiplier us) z - planeCoeff (greenExterior us) z := by
      change _ = (∫ u in unitMomentumCube, differenceMultiplier us (P u) * W u) -
        (∫ u in unitMomentumCube, G u)
      simp_rw [hpoint]
      rw [integral_add hG hT]
      change _ = (∫ u in unitMomentumCube, G u) + _ - (∫ u in unitMomentumCube, G u)
      ring
    rw [← hsum]
    exact hh

end SigmaModel.Bg.GreenBounds
