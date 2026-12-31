module

public import Phi44Eps.Defs.S1112.CutoffFixedPoint
public import Phi44Eps.Defs.S7.Shapes
public import Phi44Eps.Statements.S9.Amplitude

/-!
# Section 12.1: facts about the fixed point and the free field with a cutoff

Paper `paper/phi44eps.tex`, lines 4261–4330, 4372–4377, 4411–4415, 4540. These assertions stand in the running text of Section 12, before and between its numbered statements, and the
proofs of the numbered statements use them. They have no number in the paper.

`ε₀` is the paper's "`ε` is smaller than a suitable absolute constant" (line 4258), and `C` is an absolute constant. An integral of a nonnegative function that may be infinite is a
lower integral in `ℝ≥0∞`, so its bound contains the integrability. In `(‖x‖ₑ ^ 2)⁻¹` the value at `x = 0` is `∞`; so a bound excludes an atom at `0`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps

/-! ### The data of the fixed point (lines 4261–4303) -/

/-- Masses (line 4271): "The total mass of `𝒫_r` is `y_*/d_r`. Since `2α = 3 + ε`, the total mass of `𝒱_{2,r}` is `6g_* r^{-ε} (y_*/d_r)⁴`. By Theorem `t.critical`, `1 ≤ y_* ≤ 1 + Cε` and
`g_* = 2π²ε/9 + O(ε²)`." That `P_*` is a probability measure and `μ_{n,*}` is finite is Proposition `p.fix.unique`; it is repeated here because all of Section 12 reads it
(the finiteness holds by the definition of `fixedShape`, and the bounds are also in `FixedPointData` of Section 10: prove them once). -/
def CutoffFixedPointData.partMass.Stmt : Prop :=
  ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    1 ≤ fixedMass ε ∧ fixedMass ε ≤ 1 + C * ε ∧ |fixedCoupling ε - 2 * Real.pi ^ 2 / 9 * ε| ≤ C * ε ^ 2 ∧
    IsProbabilityMeasure (fixedProfile ε) ∧ (∀ n : ℕ, 1 ≤ n → IsFiniteMeasure (fixedShape ε n)) ∧
    ∀ r : ℝ, 0 < r →
      fixedCutCov ε r Set.univ = ENNReal.ofReal (fixedMass ε / cutMass ε r) ∧
      fixedCutShape ε 2 r Set.univ = ENNReal.ofReal (6 * fixedCoupling ε * r ^ (-ε) * (fixedMass ε / cutMass ε r) ^ 4)

/-- Moments (e.ampl.moments, line 4275): "`∫(1 + |x|²) d𝒫₁(x) ≤ C`, `∫(1 + diam(z)²) d𝒱_{n,1}(z) ≤ C ε^{n-1}` (`n = 2,3`)." -/
def CutoffFixedPointData.partMoments.Stmt : Prop :=
  ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∫⁻ x, ENNReal.ofReal (1 + ‖x‖ ^ 2) ∂fixedCutCov ε 1 ≤ ENNReal.ofReal C ∧
    ∀ n : ℕ, n = 2 ∨ n = 3 → ∫⁻ z, ENNReal.ofReal (1 + configDiam z ^ 2) ∂fixedCutShape ε n 1 ≤ ENNReal.ofReal (C * ε ^ (n - 1))

/-- The pointwise bound (e.ampl.density, line 4280), with the monotonicity in the cutoff (line 4278): "By Theorem `t.sign` it increases with `r`. … Hence
`𝒫_r(dx) ≤ 𝒢(x)dx ≤ C|x|^{α-3}dx`." The last sentence of the paragraph "The flow" (line 4303), "Its density is at most `Cr⁻³`", about `𝒫_r * Q_r`, is the last clause. -/
def CutoffFixedPointData.partDensity.Stmt : Prop :=
  ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    (∀ r r' : ℝ, 0 < r → r ≤ r' → fixedCutCov ε r ≤ fixedCutCov ε r') ∧
    (∀ r : ℝ, 0 < r → fixedCutCov ε r ≤ volume.withDensity fun x => ENNReal.ofReal (rieszKernel ε x)) ∧
    (∀ x : Space, 0 ≤ rieszKernel ε x ∧ rieszKernel ε x ≤ C * ‖x‖ ^ (alphaExp ε - 3)) ∧
    ∀ r : ℝ, 0 < r → ∀ x : Space, ∫ y, cutDensity ε r (x - y) ∂fixedCutCov ε r ≤ C * r ^ (-3 : ℝ)

/-- Symmetries. The paper uses without comment that the measures are even and that the cumulants do not depend on the order of the points (for example "the measure `θ_r` is even", line 4499, and
the second line of e.ampl.tr). Both follow from Lemma `l.fix.limits` and from the symmetry of cumulants. The permuted configuration has to be moved back to the
representative with its first point at the origin. -/
def CutoffFixedPointData.partSymmetry.Stmt : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ r : ℝ, 0 < r →
    IsEvenMeasure (fixedCutCov ε r) ∧
    ∀ (n : ℕ) [NeZero (2 * n)], 1 ≤ n → IsEvenMeasure (fixedCutShape ε n r) ∧ (∀ᵐ z ∂fixedCutShape ε n r, z 0 = 0) ∧
      ∀ σ : Equiv.Perm (Fin (2 * n)), (fixedCutShape ε n r).map (fun z => pinConfig fun i => z (σ i)) = fixedCutShape ε n r

/-- The frequencies `((q_i)_{i ∈ B}, -∑_{i ∈ B} q_i)` of the fourth cumulant that belongs to the triple `B ⊂ {1,…,6}`, in increasing order of `i`. -/
def tripleFrequencies (q : Fin 6 → Space) (B : Finset (Fin 6)) : Fin 4 → Space :=
  Fin.snoc (fun j : Fin 3 => q ((B.sort (· ≤ ·)).getD j 0)) (-∑ i ∈ B, q i)

/-- The flow in the cutoff (e.ampl.flow1, e.ampl.flow2, lines 4298–4301):
"`r ∂_r 𝒫̂_r(q) = Q̂_r(q) 𝒫̂_r(q)² - ½ (tr_r 𝒱_{2,r})^(q)`,
`r ∂_r 𝒱̂_{2,r}(q₁,…,q₄) = ∑ᵢ Q̂_r(qᵢ) 𝒫̂_r(qᵢ) 𝒱̂_{2,r}(q₁,…,q₄) - ½ (tr_r 𝒱_{3,r})^(q₁,…,q₄)`",
and "the equation for `𝒱_{3,r}` follows from (e.flow.mu3) in the same way" (line 4391): there the ten joins occur in addition. In the term of the triple `B` the two fourth cumulants are
joined by `Q_r`, and the frequency of this line is `∑_{i ∈ B} qᵢ` (the measures `𝒥_r^I` of e.ampl.upper).
* The frequencies have the sum zero, as in line 4286.
* `r ∂_r` is a derivative that exists (`HasDerivAt`). The transforms are integrals of cosines, by `partSymmetry`. -/
def CutoffFixedPointData.partFlow.Stmt : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ r : ℝ, 0 < r →
    (∀ q : Space, HasDerivAt (fun r => measureFourier (fixedCutCov ε r) q)
      (r⁻¹ * (cutDensityFourier ε r q * measureFourier (fixedCutCov ε r) q ^ 2 - 1 / 2 * measureFourier (pairTrace ε r (fixedCutShape ε 2 r)) q)) r) ∧
    (∀ q : Fin 4 → Space, ∑ i, q i = 0 → HasDerivAt (fun r => configFourier (fixedCutShape ε 2 r) q)
      (r⁻¹ * ((∑ i, cutDensityFourier ε r (q i) * measureFourier (fixedCutCov ε r) (q i)) * configFourier (fixedCutShape ε 2 r) q -
        1 / 2 * configFourier (configTrace (cutDensity ε r) (m := 4) (fixedCutShape ε 3 r)) q)) r) ∧
    ∀ q : Fin 6 → Space, ∑ i, q i = 0 → HasDerivAt (fun r => configFourier (fixedCutShape ε 3 r) q)
      (r⁻¹ * ((∑ i, cutDensityFourier ε r (q i) * measureFourier (fixedCutCov ε r) (q i)) * configFourier (fixedCutShape ε 3 r) q +
        ∑ B ∈ tripleSplits, cutDensityFourier ε r (∑ i ∈ B, q i) *
          configFourier (fixedCutShape ε 2 r) (tripleFrequencies q B) * configFourier (fixedCutShape ε 2 r) (tripleFrequencies q Bᶜ) -
        1 / 2 * configFourier (configTrace (cutDensity ε r) (m := 6) (fixedCutShape ε 4 r)) q)) r

/-- The leading terms of `μ_{2,*}` and `μ_{3,*}`: "The bounds (e.flow.weakshape) hold in the limit too. They say that the fourth and the sixth cumulant are to leading order those of one and
of two local vertices" (line 4540; also line 4235, "with an error of order `ε²`"). The bounds are those of Definition `d.weak` at the critical point, written with test functions of Lipschitz
constant one, and `g_* ≤ Cε`. -/
def FixedShapeLeading.Stmt : Prop :=
  ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    (∀ f : (Fin 4 → Space) → ℝ, IsLipschitzTest f →
      Integrable f (fixedShape ε 2) ∧ Integrable f (starConfig fun _ => fixedProfile ε) ∧
      |∫ z, f z ∂fixedShape ε 2 - 6 * fixedCoupling ε * ∫ z, f z ∂starConfig fun _ => fixedProfile ε| ≤ C * ε ^ 2) ∧
    ∀ f : (Fin 6 → Space) → ℝ, IsLipschitzTest f → (∀ z, |f z| ≤ 1) →
      |∫ z, f z ∂fixedShape ε 3 - 36 * fixedScaledChi ε * fixedCoupling ε ^ 2 * ∑ B ∈ tripleSplits, ∫ z, f z ∂pairConfig (fixedProfile ε) B| ≤ C * ε ^ 3

/-! ### The free field with a cutoff (lines 4305–4315) -/

/-- The covariance `𝒢_r` (lines 4305–4310): the two formulas for its Fourier transform are equal, and "`𝒢_r` is the resolvent, at `d_r`, of a symmetric Lévy process. So it is a positive measure, and
its total mass is `1/d_r`."
* `freeCutCov` is defined by its density, a limit; the density exists at every `x ≠ 0`, is nonnegative and continuous there, and the measure has the transform `𝒢̂_r`.
* All `0 ≤ ε < 1`, that is `3/2 ≤ α < 2`. The value `ε = 0` is needed in Lemma `l.ampl.second`. -/
def FreeCutoffField.partFourier.Stmt : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ r : ℝ, 0 < r →
    (∀ q : Space, IntegrableOn (fun t => (1 - Real.exp (-t * ‖q‖ ^ 2)) * t ^ (-1 - alphaExp ε / 2)) (Set.Ioc 0 (r ^ 2)) ∧
      freeCutFourier ε r q = (cutMass ε r + subordConst ε * ∫ t in Set.Ioc 0 (r ^ 2), (1 - Real.exp (-t * ‖q‖ ^ 2)) * t ^ (-1 - alphaExp ε / 2))⁻¹) ∧
    (∀ x : Space, x ≠ 0 →
      (∀ s : ℝ, 0 < s → Integrable fun q : Space => Real.exp (-(s * ‖q‖ ^ 2)) * freeCutFourier ε r q * Real.cos ⟪q, x⟫) ∧
      Tendsto (fun s => (2 * Real.pi)⁻¹ ^ 3 * ∫ q : Space, Real.exp (-(s * ‖q‖ ^ 2)) * freeCutFourier ε r q * Real.cos ⟪q, x⟫) (𝓝[>] 0)
        (𝓝 (freeCutDensity ε r x)) ∧
      0 ≤ freeCutDensity ε r x) ∧
    ContinuousOn (freeCutDensity ε r) {0}ᶜ ∧
    freeCutCov ε r Set.univ = ENNReal.ofReal (cutMass ε r)⁻¹ ∧ ∀ q : Space, measureFourier (freeCutCov ε r) q = freeCutFourier ε r q

/-- The flow of `𝒢_r` (e.ampl.freeflow, line 4312): "`r ∂_r 𝒢̂_r = Q̂_r 𝒢̂_r²`, that is, `r ∂_r 𝒢_r = J_r = 𝒢_r * Q_r * 𝒢_r`. The function `J_r` is positive and continuous. So `𝒢_r` has a density `𝒢_r(x)` that increases
with `r`. It tends to `𝒢(x)` as `r → ∞`, and to zero as `r → 0`, for almost every `x`."
Difference of form: the paper has "for almost every `x`", because it does not fix the density. The density `freeCutDensity` is continuous away from the origin, and for it all this holds at
every `x ≠ 0`; the equation is stated for the density as well. -/
def FreeCutoffField.partFlow.Stmt : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε < 1 →
    (∀ r : ℝ, 0 < r →
      (∀ q : Space, HasDerivAt (fun r => freeCutFourier ε r q) (r⁻¹ * (cutDensityFourier ε r q * freeCutFourier ε r q ^ 2)) r) ∧
      (∀ x : Space, 0 < freeCutIncrement ε r x) ∧ Continuous (freeCutIncrement ε r) ∧
      ∀ x : Space, x ≠ 0 → HasDerivAt (fun r => freeCutDensity ε r x) (r⁻¹ * freeCutIncrement ε r x) r) ∧
    ∀ x : Space, x ≠ 0 →
      MonotoneOn (fun r => freeCutDensity ε r x) (Set.Ioi 0) ∧
      Tendsto (fun r => freeCutDensity ε r x) atTop (𝓝 (rieszKernel ε x)) ∧
      Tendsto (fun r => freeCutDensity ε r x) (𝓝[>] 0) (𝓝 0)

/-! ### The shift of the mass (lines 4318–4330, 4372–4377) -/

/-- The measure `𝒫_r°` (e.ampl.shifted, lines 4318–4330): "`-Cε d_r ≤ u_r ≤ 0`. … The result is the reciprocal of `𝒫̂_r/(1 - u_r 𝒫̂_r)`, and this function is the Fourier transform of the signed
measure `𝒫_r°`, `‖𝒫_r°‖ ≤ (1 + Cε)/d_r`. The total mass of `𝒫_r°` is `1/d_r`, like that of `𝒢_r`. … Both differences have total mass zero."
"The series converges" is the finiteness of the two sums of positive measures in `shiftedCov`. -/
def ShiftedCovariance.partMass.Stmt : Prop :=
  ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ r : ℝ, 0 < r →
    -(C * ε * cutMass ε r) ≤ massShift ε r ∧ massShift ε r ≤ 0 ∧
    IsFiniteMeasure (Measure.sum fun j : ℕ => ENNReal.ofReal (|massShift ε r| ^ j) • convPow (fixedCutCov ε r) (j + 1)) ∧
    (shiftedCov ε r).variation Set.univ ≤ ENNReal.ofReal ((1 + C * ε) / cutMass ε r) ∧
    shiftedCov ε r Set.univ = (cutMass ε r)⁻¹ ∧
    (∀ q : Space, 0 < 1 - massShift ε r * measureFourier (fixedCutCov ε r) q ∧
      signedFourier (shiftedCov ε r) q = measureFourier (fixedCutCov ε r) q / (1 - massShift ε r * measureFourier (fixedCutCov ε r) q)) ∧
    covDefect ε r Set.univ = 0 ∧ vertexDefect ε r Set.univ = 0

/-- Close points (e.ampl.conv, lines 4372–4377): "for all `y ≠ 0`, `∫|x-y|⁻² d𝒫₁(x) ≤ C(1 + |y|^{α-2})` and `∫|x-y|^{α-2} d𝒫₁(x) ≤ C`. Both bounds hold for `|𝒫₁°|` too, and so does the first
bound in (e.ampl.moments)." -/
def ShiftedCovariance.partClose.Stmt : Prop :=
  ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    (∀ μ : Measure Space, μ = fixedCutCov ε 1 ∨ μ = (shiftedCov ε 1).variation → ∀ y : Space, y ≠ 0 →
      ∫⁻ x, (‖x - y‖ₑ ^ 2)⁻¹ ∂μ ≤ ENNReal.ofReal (C * (1 + ‖y‖ ^ (alphaExp ε - 2))) ∧
      ∫⁻ x, (‖x - y‖ₑ ^ (2 - alphaExp ε))⁻¹ ∂μ ≤ ENNReal.ofReal C) ∧
    ∫⁻ x, ENNReal.ofReal (1 + ‖x‖ ^ 2) ∂(shiftedCov ε 1).variation ≤ ENNReal.ofReal C

/-! ### The measure `𝒩_{s,r}` -/

/-- The measure `𝒩_{s,r}` (lines 4411–4415): "Let `𝒩_{s,r}` be the measure on `ℝ³` with `𝒩̂_{s,r}(q) = exp(∫_s^r Q̂_t(q) 𝒫̂_t(q) dt/t)`. By the exponential series it is positive. Its total mass is
`(r/s)^{αy_*}`." In Lean `spreadLaw` is the exponential series, and its transform is the assertion. -/
def SpreadLawTransform.Stmt : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ s r : ℝ, 0 < s → s < r →
    spreadLaw ε s r Set.univ = ENNReal.ofReal ((r / s) ^ (alphaExp ε * fixedMass ε)) ∧
    ∀ q : Space, IntervalIntegrable (fun t => cutDensityFourier ε t q * measureFourier (fixedCutCov ε t) q / t) volume s r ∧
      measureFourier (spreadLaw ε s r) q = Real.exp (∫ t in s..r, cutDensityFourier ε t q * measureFourier (fixedCutCov ε t) q / t)

end Phi44Eps
