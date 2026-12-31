module

public import Phi44Eps.Defs.P1a.Critical
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Distribution.Distribution

/-!
# Test functions, the fixed point and the scaling limit

Paper `paper/phi44eps.tex`, lines 283–323 (Theorems C and D), 3322–3396, 3474–3494, 3765, 3823–3877.

* The objects of the fixed point (`W_*`, `y_*`, `g_*`, `P_*`, `μ_{n,*}`) and the law of the scaling limit `Φ` are literal limits, as `R → ∞`, of the quantities of the critical
  field with the reference coupling `g = 1`; they are functions of `ε`. That the limits exist and are the same for every coupling is Theorem C, Theorem D and
  Proposition `p.fix.unique`.
* `rateExp c₁ ε = ε - c₁ε²` is `ϖ` (line 3494), with one constant `c₁` for the whole paper, a parameter of the statements. `lateError c₁ Rstar ε g R` is
  `𝓔_R = ε²(R/R_g)^{-ϖ}` (line 291).
* `scalingLaw ε f`, for a finite family `f` of functions in `C_c(ℝ³)`, is the joint law of the variables `Φ(f_i)`, a measure on `ι → ℝ`. All statements about `Φ` read it
  through these laws, so that `Φ` is one object. That they are the laws of a random distribution is asserted in Theorem D: `IsScalingField` says that a law on
  `𝓓'(ℝ³)` has them.
* `amplitude ε` is `𝒜(ε)`: the limit, as `R → ∞`, of the quotient of the sums over the ball `|x| ≤ R` of `E[φ(0)φ(x)]` and of `A⁻¹(x)`. The paper defines `𝒜(ε)` by the
  covariance `𝒜(ε)(-Δ)^{-α/2}` of `Φ` (Lemma `l.scal.cov`). A property determines the number, so it is asserted (Theorem D, `l.scal.cov`), and the definition
  is a literal limit which that lemma computes: the measures `𝓜_R` of its proof converge to `𝒜(ε)𝒢(x)dx`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology Distributions

namespace Phi44Eps

/-! ### Test functions -/

/-- `f ∈ C_c(ℝ³)`. -/
def IsCc (f : Space → ℝ) : Prop := Continuous f ∧ HasCompactSupport f

/-- `f ∈ C²_c(ℝ³)` (line 283). -/
def IsC2c (f : Space → ℝ) : Prop := ContDiff ℝ 2 f ∧ HasCompactSupport f

/-- `f ∈ C²(ℝ³)` vanishes outside the ball of radius `a` around the origin and has `C²` norm at most `a`. A constant that depends only on the support and the `C²` norm of `f`
(lines 296, 320) is a function of `a` (as in the proof, line 3399): every `f ∈ C²_c(ℝ³)` satisfies this for some `a`. -/
def IsC2Test (a : ℝ) (f : Space → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ (∀ x, a < ‖x‖ → f x = 0) ∧ ∀ i : ℕ, i ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ a

/-! ### Late lengths and the rate -/

/-- The exponent `ϖ = ε - c₁ε²` (line 3494). -/
def rateExp (c₁ ε : ℝ) : ℝ := ε - c₁ * ε ^ 2

/-- `𝓔_R = ε² (R/R_g)^{-ϖ}` (Theorem C, line 291). -/
def lateError (c₁ Rstar ε : ℝ) (g : ℝ≥0∞) (R : ℝ) : ℝ := ε ^ 2 * (R / lateLength Rstar ε g) ^ (-rateExp c₁ ε)

/-! ### The fixed point -/

/-- `W_*(f) = lim_{R→∞} W_R(f)` for the critical field with `g = 1` (Theorem C, line 289). -/
def fixedW (ε : ℝ) (f : Space → ℝ) : ℝ := limUnder atTop fun R : ℝ => runningW ε 1 (criticalMass ε 1) R f

/-- For a nonempty family `q`, `d^ℓW_*(h)[q₁,…,q_ℓ] = lim_{R→∞} d^ℓW_R(h)[q₁,…,q_ℓ]` for the critical field with `g = 1` (lines 3358, 3390). -/
def fixedWDeriv (ε : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι] (h : Space → ℝ) (q : ι → Space → ℝ) : ℝ :=
  limUnder atTop fun R : ℝ => runningWDeriv ε 1 (criticalMass ε 1) R h q

/-- `y_* = lim y_R` for the critical field with `g = 1` (line 3343). -/
def fixedMass (ε : ℝ) : ℝ := limUnder atTop fun R : ℝ => runningMass ε 1 (criticalMass ε 1) R

/-- `g_* = lim g_R` for the critical field with `g = 1` (line 3343). -/
def fixedCoupling (ε : ℝ) : ℝ := limUnder atTop fun R : ℝ => runningCoupling ε 1 (criticalMass ε 1) R

/-- A finite measure as an element of `FiniteMeasure`, with the value `0` for a measure that is not finite. -/
def toFinite {X : Type*} [MeasurableSpace X] (μ : Measure X) : FiniteMeasure X :=
  open Classical in if h : IsFiniteMeasure μ then ⟨μ, h⟩ else 0

/-- `P_* = lim P_R`, weakly, for the critical field with `g = 1` (line 3343). -/
def fixedProfile (ε : ℝ) : Measure Space :=
  ((limUnder atTop fun R : ℝ => toFinite (runningProfile ε 1 (criticalMass ε 1) R) : FiniteMeasure Space) : Measure Space)

/-- `μ_{n,*} = lim μ_{n,R}`, weakly, for the critical field with `g = 1` (line 3343), on configurations with the first point at the origin. -/
def fixedShape (ε : ℝ) (n : ℕ) : Measure (Fin (2 * n) → Space) :=
  ((limUnder atTop fun R : ℝ => toFinite (runningShape ε 1 (criticalMass ε 1) R n) : FiniteMeasure (Fin (2 * n) → Space)) :
    Measure (Fin (2 * n) → Space))

/-! ### The scaling limit -/

/-- `Φ_R(f) = R^{-(3+α)/2} ∑ₓ f(x/R)φ(x)` (Theorem D, line 304). -/
def rescaledField (ε R : ℝ) (f : Space → ℝ) (φ : Field) : ℝ := fieldPairing (unitSource ε R f) φ

/-- The joint law of the variables `Φ_R(f_i)` for the critical field. -/
def rescaledLaw (ε : ℝ) (g : ℝ≥0∞) (R : ℝ) {ι : Type*} (f : ι → Space → ℝ) : Measure (ι → ℝ) :=
  (criticalLaw ε g).map fun φ i => rescaledField ε R (f i) φ

/-- The joint law of the variables `Φ(f_i)`: the limit in law of `(Φ_R(f_i))_i` as `R → ∞`, for the critical field with `g = 1` (Theorem D, line 301). -/
def scalingLaw (ε : ℝ) {ι : Type*} [Fintype ι] (f : ι → Space → ℝ) : Measure (ι → ℝ) :=
  ((limUnder atTop fun R : ℝ => toFinite (rescaledLaw ε 1 R f) : FiniteMeasure (ι → ℝ)) : Measure (ι → ℝ))

/-- The law of the single variable `Φ(f)`. -/
def scalingLaw₁ (ε : ℝ) (f : Space → ℝ) : Measure ℝ := (scalingLaw ε fun _ : Fin 1 => f).map fun y => y 0

/-- Laws on `ι → ℝ` converge in law, with all moments and exponential moments. -/
def ConvergesWithMoments {ι κ : Type*} [Fintype ι] (μ : κ → Measure (ι → ℝ)) (l : Filter κ) (ν : Measure (ι → ℝ)) : Prop :=
  ∀ F : (ι → ℝ) → ℝ, Continuous F → ExpBounded F →
    Integrable F ν ∧ (∀ᶠ i in l, Integrable F (μ i)) ∧ Tendsto (fun i => ∫ y, F y ∂μ i) l (𝓝 (∫ y, F y ∂ν))

/-- The space of distributions on `ℝ³`, with the σ-algebra generated by the values on test functions. -/
def DistributionSample : Type := 𝓓'((⊤ : Opens Space), ℝ)

/-- The value of a distribution on a test function. -/
def DistributionSample.eval (T : DistributionSample) (u : 𝓓((⊤ : Opens Space), ℝ)) : ℝ :=
  (show 𝓓'((⊤ : Opens Space), ℝ) from T) u

instance : MeasurableSpace DistributionSample := MeasurableSpace.comap (fun T u => T.eval u) inferInstance

/-- `P` is the law of a random distribution `Φ` on `ℝ³` whose values on `C_c(ℝ³)` have the joint laws `scalingLaw ε`: `P` is a probability measure on the space of
distributions, and there are random variables `Φ(f)`, `f ∈ C_c(ℝ³)`, which almost surely are the values of the distribution for smooth `f` and are linear in `f`, with these joint
laws. (A distribution has values on smooth functions only; the paper's `Φ(f)` for `f ∈ C_c(ℝ³)` is this extension.) -/
def IsScalingField (ε : ℝ) (P : Measure DistributionSample) : Prop :=
  IsProbabilityMeasure P ∧ ∃ Φ : (Space → ℝ) → DistributionSample → ℝ,
    (∀ f, IsCc f → Measurable (Φ f)) ∧
    (∀ u : 𝓓((⊤ : Opens Space), ℝ), Φ u =ᵐ[P] fun T => T.eval u) ∧
    (∀ f q, IsCc f → IsCc q → ∀ a b : ℝ, Φ (fun x => a * f x + b * q x) =ᵐ[P] fun T => a * Φ f T + b * Φ q T) ∧
    ∀ (k : ℕ) (f : Fin k → Space → ℝ), (∀ i, IsCc (f i)) → P.map (fun T i => Φ (f i) T) = scalingLaw ε f

/-- `f^s(x) = s^{-(3+α)/2} f(x/s)` (line 3765). For a distribution `Φ`, `(s^{(3-α)/2}Φ(s·))(f) = Φ(f^s)`. -/
def dilateTest (ε s : ℝ) (f : Space → ℝ) (x : Space) : ℝ := s ^ (-((3 + alphaExp ε) / 2)) * f (s⁻¹ • x)

/-- The kernel `𝒢(x) = Γ((3-α)/2)/(2^α π^{3/2} Γ(α/2)) |x|^{α-3}` of `(-Δ)^{-α/2}` on `ℝ³` (e.scal.riesz, line 3867). -/
def rieszKernel (ε : ℝ) (x : Space) : ℝ :=
  Real.Gamma ((3 - alphaExp ε) / 2) / (2 ^ alphaExp ε * Real.pi ^ (3 / 2 : ℝ) * Real.Gamma (alphaExp ε / 2)) * ‖x‖ ^ (alphaExp ε - 3)

/-- `⟨f, (-Δ)^{-α/2} q⟩ = ∬ f(x) 𝒢(x-y) q(y) dx dy` on `ℝ³`. The integrand is integrable for `f, q ∈ C_c(ℝ³)` and `0 < α < 3`. -/
def rieszForm (ε : ℝ) (f q : Space → ℝ) : ℝ := ∫ z : Space × Space, f z.1 * rieszKernel ε (z.1 - z.2) * q z.2

/-- The amplitude `𝒜(ε)` of the covariance of `Φ` (Theorem D, line 306; Lemma `l.scal.cov`): the limit of the quotient of `∑_{|x| ≤ R} E[φ(0)φ(x)]` and
`∑_{|x| ≤ R} A⁻¹(x)` as `R → ∞`, for the critical field with `g = 1`. -/
def amplitude (ε : ℝ) : ℝ :=
  limUnder atTop fun R : ℝ => (∑ x ∈ siteBall R, twoPoint (criticalLaw ε 1) x) / ∑ x ∈ siteBall R, greenKernel ε x

/-! ### Checks -/

/-- `𝓔_R = ε²` at `R = R_g`. -/
theorem lateError_lateLength {c₁ Rstar ε : ℝ} {g : ℝ≥0∞} (h : 0 < Rstar) : lateError c₁ Rstar ε g (lateLength Rstar ε g) = ε ^ 2 := by
  have h0 : lateLength Rstar ε g ≠ 0 := (mul_pos h (Real.exp_pos _)).ne'
  simp [lateError, div_self h0]

theorem IsC2Test.isC2c {a : ℝ} {f : Space → ℝ} (h : IsC2Test a f) : IsC2c f :=
  ⟨h.1, HasCompactSupport.intro (isCompact_closedBall (0 : Space) a) fun x hx =>
    h.2.1 x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)⟩

end Phi44Eps
