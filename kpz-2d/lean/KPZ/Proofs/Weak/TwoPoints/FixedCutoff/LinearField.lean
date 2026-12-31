module

public import KPZ.Proofs.Weak.TwoPoints.FixedCutoff.Quadratic
public import KPZ.Proofs.Weak.TwoPoints.FixedCutoff.KernelIdentity
public import KPZ.Proofs.Weak.TwoPoints.FixedCutoff.CellLaw

/-!
# Paper 1, Remark 6.7, step 1: the quadratic term of the linear field has mean `a_{d,l}`

For the stationary linear field `L` at time `0` (any jointly measurable version bounded by a
square-integrable `S`, equal almost surely at each point to the white-noise test of its profile),
`E[(g(y) + g(z))²/2 - ∫ g² dm] = a_{d,l}(y, z)` with `m = p^l_1 dx`: the covariance is
`c(x - x')`, its `m`-averages are `c₁` and `c₂`, and `twoPointsTorusKernel_eq`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Weak.TwoPoints.FixedCutoff

variable {η : Mollifier} {d : ℝ} {l : ℝ≥0∞}

theorem integral_quadTerm_eq_kernel (hd : 0 < d) (hd1 : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P) {L : Ω → Plane → ℝ} {S : Ω → ℝ}
    (hL : IsBoundedField P L S)
    (hcov : ∀ x, ∃ hf : MemLp (stationaryHeatProfile η d l 1 0 x) 2 (spaceTimeMeasure l),
      (fun ω => L ω x) =ᵐ[P] ξ (hf.toLp _)) (y z : Plane) :
    ∫ ω, quadTerm (cellLaw l) (L ω) (y, z) ∂P = twoPointsTorusKernel η d l y z := by
  have := isProbabilityMeasure_cellLaw hl hlt
  have hK (x x' : Plane) : fieldCov P L x x' = covL η d l (x - x') := by
    obtain ⟨hf, hx⟩ := hcov x
    obtain ⟨hf', hx'⟩ := hcov x'
    exact integral_noise_mul hξ hd hd1 hl hlt x x' hf hf' hx hx'
  have hK1 (y : Plane) : fieldCov1 P (cellLaw l) L y = cov1 η d l y := by
    rw [fieldCov1]
    simp_rw [hK]
    rw [integral_cellLaw hl hlt]
    exact integral_cell_P1_covL hd hd1 hl hlt y
  have hK2 : fieldCov2 P (cellLaw l) L = cov2 η d l := by
    change ∫ w, fieldCov1 P (cellLaw l) L w ∂cellLaw l = _
    simp_rw [hK1]
    rw [integral_cellLaw hl hlt]
    exact integral_cell_P1_cov1 hd hd1 hl hlt
  rw [hL.integral_quadTerm (κ := covL η d l 0) (fun w => by rw [hK, sub_self]) y z, hK, hK1, hK1,
    hK2, twoPointsTorusKernel_eq hd hd1 hl hlt]

/-- The quadratic term of the linear field against a test `|f| ≤ 1`. -/
theorem integral_test_quadTerm_eq_kernel (hd : 0 < d) (hd1 : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P) {L : Ω → Plane → ℝ} {S : Ω → ℝ}
    (hL : IsBoundedField P L S)
    (hcov : ∀ x, ∃ hf : MemLp (stationaryHeatProfile η d l 1 0 x) 2 (spaceTimeMeasure l),
      (fun ω => L ω x) =ᵐ[P] ξ (hf.toLp _))
    {f : Plane × Plane → ℝ} (hf : Measurable f) (hf1 : ∀ p, |f p| ≤ 1) :
    ∫ ω, ∫ p, f p * quadTerm (cellLaw l) (L ω) p ∂(cellLaw l).prod (cellLaw l) ∂P =
      ∫ p, f p * twoPointsTorusKernel η d l p.1 p.2 ∂(cellLaw l).prod (cellLaw l) := by
  have := isProbabilityMeasure_cellLaw hl hlt
  rw [hL.integral_test_quadTerm hf hf1]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change f p * ∫ ω, quadTerm (cellLaw l) (L ω) (p.1, p.2) ∂P = _
  rw [integral_quadTerm_eq_kernel hd hd1 hl hlt hξ hL hcov p.1 p.2]

end KPZ.Weak.TwoPoints.FixedCutoff
