module

public import SigmaModel.Statements.Range.Bonds
public import SigmaModel.Proofs.Model.Heat.Semigroup
public import SigmaModel.Proofs.Model.Closable.ModelClosable
public import SigmaModel.Proofs.Point.FreeHeat.HeatComparison

/-! Time derivatives of the two bond pairings, P2:L6427–6433. -/

public section

open MeasureTheory Filter
open scoped InnerProductSpace ENNReal

namespace SigmaModel.BondDerivatives

open Bg Spectrum

variable {R n : ℕ} [NeZero R]

theorem bondA_eq_sum (μ : Measure (Config (Site R R) n)) [IsFiniteMeasure μ]
    (β : ℝ) (f : Site R R → ℝ) :
    (∫ q, ⟪relaxBondV β (relaxBondG R) q, relaxBondV β f q⟫_ℝ ∂μ) =
      ∑ x, f x * (∫ q, ⟪relaxBondV β (relaxBondG R) q, √β • (q x : Amb n)⟫_ℝ ∂μ) := by
  have he (q : Config (Site R R) n) : relaxBondV β f q =
      ∑ x, f x • (√β • (q x : Amb n)) := by
    simp only [relaxBondV, Finset.smul_sum, smul_comm (√β)]
  simp_rw [he, inner_sum, real_inner_smul_right]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro x _
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold relaxBondV
    fun_prop

theorem bondA_derivative (hl : RelaxBondLatticeKernel.Stmt)
    (μ : Measure (Config (Site R R) n)) [IsFiniteMeasure μ]
    (hR : 3 ≤ R) (β t : ℝ) (ht : 0 < t) :
    HasDerivAt (relaxBondA μ β)
      (-(∫ q, ⟪relaxBondV β (relaxBondG R) q, relaxBondV β
        (fun x => 4 * (relaxBondHeat t (relaxBondF R) x -
          relaxBondAverage (relaxBondHeat t (relaxBondF R)) x)) q⟫_ℝ ∂μ)) t := by
  let f := relaxBondHeat t (relaxBondF R)
  obtain ⟨_, _, _, _, h⟩ := hl R hR t ht.le (relaxBondF R)
  have hd (x : Site R R) := (h x).hasDerivAt
    (Ici_mem_nhds ht)
  unfold relaxBondA
  simp_rw [bondA_eq_sum]
  have he := HasDerivAt.fun_sum (u := Finset.univ) (fun x _ =>
    (hd x).mul_const (∫ q, ⟪relaxBondV β (relaxBondG R) q, √β • (q x : Amb n)⟫_ℝ ∂μ))
  convert he using 1
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem bondA_continuousOn (hl : RelaxBondLatticeKernel.Stmt)
    (μ : Measure (Config (Site R R) n)) [IsFiniteMeasure μ] (hR : 3 ≤ R) (β : ℝ) :
    ContinuousOn (relaxBondA μ β) (Set.Ici 0) := by
  unfold relaxBondA
  simp_rw [bondA_eq_sum]
  refine continuousOn_finsetSum _ fun x _ => ContinuousOn.mul ?_ continuousOn_const
  intro t ht
  exact ((hl R hR t ht (relaxBondF R)).2.2.2.2 x).continuousWithinAt

theorem bondC_derivative (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ]
    (hG : IsClosedGraph (gradGraph μ)) (β t : ℝ) (hβ : 0 < β) (ht : 0 < t)
    (h : FunL2 μ) (hg : IsGenerator (gradGraph μ) (relaxBondW μ β (relaxBondG R)) h) :
    HasDerivAt (relaxBondC μ β)
      (-(⟪h, heat μ (t / β) (relaxBondW μ β (relaxBondF R))⟫_ℂ).re / β) t := by
  obtain ⟨P, hP, _, he⟩ := ModelHeatCalculus.proof μ hG
  let f := relaxBondW μ β (relaxBondF R)
  let g := relaxBondW μ β (relaxBondG R)
  obtain ⟨d, _, _, _, hgen, hder⟩ :=
    SpectrumSmoothing.proof _ _ _ P hP (t / β) f (div_pos ht hβ)
  let b := P (fun r => (r : ℂ) * Spectrum.heatSymbol (t / β) r) f
  have hscaled : HasDerivAt (fun s => Spectrum.heat P (s / β) f) (β⁻¹ • (-b)) t := by
    have hh := hder.scomp t ((hasDerivAt_id t).div_const β)
    simpa [b, Function.comp_def, div_eq_mul_inv] using hh
  have hp := (hasDerivAt_const t g).inner ℂ hscaled
  have hp' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hp
  have eq := FreeHeat.generator_inner hg hgen
  convert hp' using 1
  · funext s
    simp [relaxBondC, he, g, f]
  · rw [he, eq]
    change -(⟪g, b⟫_ℂ).re / β =
      (⟪g, β⁻¹ • -b⟫_ℂ + ⟪0, Spectrum.heat P (t / β) f⟫_ℂ).re
    rw [inner_zero_left, add_zero]
    have hs : β⁻¹ • (-b) = (↑β⁻¹ : ℂ) • (-b) := by exact_mod_cast rfl
    rw [hs, inner_smul_right, inner_neg_right]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      zero_mul, sub_zero, div_eq_mul_inv]
    ring

end SigmaModel.BondDerivatives
