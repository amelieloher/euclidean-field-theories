module

public import Phi44Eps.Defs.S1112.ContinuumKernels
public import Phi44Eps.Defs.P1a.Scaling

/-!
# The fixed point with a cutoff

Paper `paper/phi44eps.tex`, lines 3869, 4261–4330, 4372–4377, 4411–4415, 4463, 4524: the definitions of Section 12.

The data of the fixed point are those of `P1a/Scaling.lean` (`fixedMass` is `y_*`, `fixedCoupling` is `g_*`, `fixedProfile` is `P_*`, `fixedShape ε n` is `μ_{n,*}`).
* Here `r > 0` is the cutoff. `fixedCutCov ε r` is `𝒫_r` and `fixedCutShape ε n r` is `𝒱_{n,r}` (e.ampl.data), positive measures on `ℝ³` and on configurations of `2n` points
  with the first point at the origin.
* `massShift` is `u_r`, `shiftedCov` is `𝒫_r°` (e.ampl.shifted), `covDefect` is `𝒟_r` and `vertexDefect` is `ℛ_r` (e.ampl.differences), `vertexTrace` is `tr_r ℛ_r` on `ℝ³`,
  `massFactor` is `w_r` and `covForcing` is `θ_r` (e.ampl.D). All are finite signed measures.
* `vertexForcing` is `𝒮_r` (e.ampl.S), `spreadLaw ε s r` is `𝒩_{s,r}` (line 4411), `threeLines ε r q` is `T_r(q)` (line 4524).
The two series are series of positive measures, so their sums are literal and no convergence is hidden: `u_r ≤ 0`, and the even and the odd terms of `𝒫_r°` are two measures.
A measure on configurations of two points is a measure on `ℝ³` in the variable `z₁ - z₂` (line 4288).
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace Phi44Eps

/-- `χ̄_* = y_*/d₁` (lines 3384, 3869). -/
def fixedScaledChi (ε : ℝ) : ℝ := fixedMass ε / cutMass ε 1

/-- The covariance `𝒫_r` of the fixed point with the cutoff `r > 0` (e.ampl.data, line 4265): `∫ f d𝒫_r = χ̄_* r^α ∫ f(rx) dP_*(x)`. -/
def fixedCutCov (ε r : ℝ) : Measure Space := ENNReal.ofReal (fixedScaledChi ε * r ^ alphaExp ε) • (fixedProfile ε).map fun x => r • x

/-- The signed cumulant `𝒱_{n,r}` of the fixed point with the cutoff `r > 0` (e.ampl.data, line 4265): `∫ f d𝒱_{n,r} = χ̄_*^{2n} r^{nα+3(n-1)} ∫ f(rz) dμ_{n,*}(z)`. -/
def fixedCutShape (ε : ℝ) (n : ℕ) (r : ℝ) : Measure (Fin (2 * n) → Space) :=
  ENNReal.ofReal (fixedScaledChi ε ^ (2 * n) * r ^ (n * alphaExp ε + 3 * (n - 1))) • (fixedShape ε n).map fun z i => r • z i

/-- `Q_r` as a measure on `ℝ³` (line 4284). -/
def cutDensityMeasure (ε r : ℝ) : Measure Space := volume.withDensity fun x => ENNReal.ofReal (cutDensity ε r x)

/-- `tr_r μ` for a measure on configurations of four points, as a measure on `ℝ³` in the variable `z₁ - z₂` (lines 4288–4294). -/
def pairTrace (ε r : ℝ) (μ : Measure (Fin 4 → Space)) : Measure Space := (configTrace (cutDensity ε r) (m := 2) μ).map fun z => z 0 - z 1

/-- `tr_r μ` for a signed measure on configurations of four points, as a signed measure on `ℝ³` in the variable `z₁ - z₂`. -/
def signedPairTrace (ε r : ℝ) (μ : SignedMeasure (Fin 4 → Space)) : SignedMeasure Space :=
  (signedConfigTrace (cutDensity ε r) (m := 2) μ).map fun z => z 0 - z 1

/-! ### The shift of the mass (lines 4318–4346) -/

/-- `u_r = d_r/y_* - d_r` (line 4320). -/
def massShift (ε r : ℝ) : ℝ := cutMass ε r / fixedMass ε - cutMass ε r

/-- `𝒫_r° = ∑_{j ≥ 0} u_r^j 𝒫_r^{*(j+1)}` (e.ampl.shifted, line 4322). -/
def shiftedCov (ε r : ℝ) : SignedMeasure Space :=
  signedDiff (Measure.sum fun j : ℕ => ENNReal.ofReal (massShift ε r ^ j) • convPow (fixedCutCov ε r) (j + 1))
    (Measure.sum fun j : ℕ => ENNReal.ofReal (-(massShift ε r ^ j)) • convPow (fixedCutCov ε r) (j + 1))

/-- `𝒟_r = 𝒫_r° - 𝒢_r` (e.ampl.differences, line 4327). -/
def covDefect (ε r : ℝ) : SignedMeasure Space := shiftedCov ε r - signedDiff (freeCutCov ε r) 0

/-- `𝒫_r^{⊗4}`: four points displaced from one centre by independent vectors with the law `𝒫_r`, modulo translations (line 4330). -/
def fixedCutStar (ε r : ℝ) : Measure (Fin 4 → Space) := starConfig fun _ => fixedCutCov ε r

/-- `ℛ_r = 𝒱_{2,r} - 6g_* r^{-ε} 𝒫_r^{⊗4}` (e.ampl.differences, line 4327). -/
def vertexDefect (ε r : ℝ) : SignedMeasure (Fin 4 → Space) :=
  signedDiff (fixedCutShape ε 2 r) (ENNReal.ofReal (6 * fixedCoupling ε * r ^ (-ε)) • fixedCutStar ε r)

/-- `(δ₀ + u_r 𝒫_r°)^{*2} * tr_r ℛ_r`, the first term of `θ_r` (e.ampl.D, line 4336). -/
def vertexTrace (ε r : ℝ) : SignedMeasure Space :=
  signedConv (signedConv (VectorMeasure.dirac 0 1 + massShift ε r • shiftedCov ε r) (VectorMeasure.dirac 0 1 + massShift ε r • shiftedCov ε r))
    (signedPairTrace ε r (vertexDefect ε r))

/-- The number `w_r` for which `θ_r` has total mass zero (line 4340). The total mass of `𝒫_r° * 𝒫_r°` is `d_r⁻² ≠ 0`. -/
def massFactor (ε r : ℝ) : ℝ := vertexTrace ε r Set.univ / signedConv (shiftedCov ε r) (shiftedCov ε r) Set.univ

/-- `θ_r = (δ₀ + u_r 𝒫_r°)^{*2} * tr_r ℛ_r - w_r 𝒫_r° * 𝒫_r°` (e.ampl.D, line 4336). -/
def covForcing (ε r : ℝ) : SignedMeasure Space := vertexTrace ε r - massFactor ε r • signedConv (shiftedCov ε r) (shiftedCov ε r)

/-! ### The equation of the fourth cumulant (lines 4391–4470) -/

/-- The forcing term `𝒮_r` (e.ampl.S, line 4463), as a signed measure on configurations of four points:
`6g_* r^{-ε} (ε 𝒫_r^{⊗4} + ½ ∑ᵢ (𝒫_r^{⊗4} with the law tr_r 𝒱_{2,r} in place of the i-th 𝒫_r)) - ½ tr_r 𝒱_{3,r}`. -/
def vertexForcing (ε r : ℝ) : SignedMeasure (Fin 4 → Space) :=
  signedDiff
    (ENNReal.ofReal (6 * fixedCoupling ε * r ^ (-ε)) •
      (ENNReal.ofReal ε • fixedCutStar ε r +
        ENNReal.ofReal (1 / 2) • ∑ i : Fin 4, starConfig (Function.update (fun _ => fixedCutCov ε r) i (pairTrace ε r (fixedCutShape ε 2 r)))))
    (ENNReal.ofReal (1 / 2) • configTrace (cutDensity ε r) (m := 4) (fixedCutShape ε 3 r))

/-- The density at `x` of `∫_s^r 𝒫_t * Q_t dt/t` (line 4411). -/
def spreadDensity (ε s r : ℝ) (x : Space) : ℝ := ∫ t in s..r, (∫ y, cutDensity ε t (x - y) ∂fixedCutCov ε t) / t

/-- The positive measure `𝒩_{s,r}` on `ℝ³` with the Fourier transform `exp ∫_s^r Q̂_t(q) 𝒫̂_t(q) dt/t` (line 4411), for `0 < s < r`: the exponential series
`∑_j ν^{*j}/j!` of the measure `ν = ∫_s^r 𝒫_t * Q_t dt/t`. -/
def spreadLaw (ε s r : ℝ) : Measure Space :=
  Measure.sum fun j : ℕ => ENNReal.ofReal ((j.factorial : ℝ)⁻¹) • convPow (volume.withDensity fun x => ENNReal.ofReal (spreadDensity ε s r x)) j

/-! ### Three lines -/

/-- `T_r(q) = ∫ 𝒢_r(x)³ (cos(q·x) - 1) dx` (line 4524). The paper takes it at `α = 3/2`, that is `ε = 0`. -/
def threeLines (ε r : ℝ) (q : Space) : ℝ := ∫ x : Space, freeCutDensity ε r x ^ 3 * (Real.cos ⟪q, x⟫ - 1)

/-! ### Checks -/

/-- `χ̄_* r^α = y_*/d_r`, the total mass of `𝒫_r` (line 4271). -/
theorem fixedScaledChi_mul_rpow (ε : ℝ) {r : ℝ} (hr : 0 < r) : fixedScaledChi ε * r ^ alphaExp ε = fixedMass ε / cutMass ε r := by
  simp only [fixedScaledChi, cutMass, Real.one_rpow, Real.rpow_neg hr.le]
  field_simp

theorem lintegral_fixedCutCov (ε r : ℝ) {f : Space → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂fixedCutCov ε r = ENNReal.ofReal (fixedScaledChi ε * r ^ alphaExp ε) * ∫⁻ x, f (r • x) ∂fixedProfile ε := by
  rw [fixedCutCov, lintegral_smul_measure, lintegral_map hf (by fun_prop), smul_eq_mul]

/-- `θ_r` has total mass zero if `𝒫_r° * 𝒫_r°` has not. -/
theorem covForcing_univ {ε r : ℝ} (h : signedConv (shiftedCov ε r) (shiftedCov ε r) Set.univ ≠ 0) : covForcing ε r Set.univ = 0 := by
  simp [covForcing, massFactor, div_mul_cancel₀ _ h]

end Phi44Eps
