module

public import Phi44Eps.Proofs.S9.Size.Family
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import Phi44Eps.Proofs.Foundations.SmoothNoise.Targets
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The noise and its smoothing factor on one probability space

In the proof of Lemma 9.9 (`paper/phi44eps.tex`, line 3050) the noise `ζ_r` has the law of `K_{r/2} ζ'`, where `ζ'` has the covariance `∫ p_{t-a/2} dκ(t)`, `a = r²`. Here `ζ_r` and `ζ'` are values of one isonormal process over
`L²(κ ⊗ counting measure)`, at the functions `(t,w) ↦ p_{(t-s)/2}(x - w)` with `s = 0` and `s = a/2` (`exists_noisePair`). Then `ζ_r(x) = ∑_z p_{a/4}(x - z) ζ'(z)` almost surely, since the mean square of the difference of the two sides
is zero (`Joint.lean`), and no limit of Gaussian variables is needed.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace Phi44Eps.Proofs.ObsSize

section

variable {X : Type} [AddCommGroup X] {p : ℝ → X → ℝ}

/-- The function `(t,w) ↦ p_{(t-s)/2}(x - w)`. -/
private noncomputable def heatVec (p : ℝ → X → ℝ) (s : ℝ) (x : X) (q : ℝ × X) : ℝ := p ((q.1 - s) / 2) (x - q.2)

variable [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]

private theorem measurable_heatVec (hp : HeatFamily p) (s : ℝ) (x : X) : Measurable (heatVec p s x) := by
  refine measurable_from_prod_countable_left fun z => ?_
  exact ((hp.cont (x - z)).comp ((continuous_id.sub continuous_const).div_const 2)).measurable

variable {κ : Measure ℝ} [IsFiniteMeasure κ] {a : ℝ}

private theorem lintegral_heatVec (hp : HeatFamily p) (hκ : ∀ᵐ t ∂κ, a ≤ t) {s s' : ℝ} (hs : s ≤ a) (hs' : s' ≤ a) (x y : X) :
    ∫⁻ q, ENNReal.ofReal (heatVec p s x q * heatVec p s' y q) ∂(κ.prod Measure.count) = ENNReal.ofReal (mix κ p ((s + s') / 2) (x - y)) := by
  have hm : Measurable fun q => heatVec p s x q * heatVec p s' y q := (measurable_heatVec hp s x).mul (measurable_heatVec hp s' y)
  rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable, ofReal_mix hp hκ (by linarith)]
  refine lintegral_congr_ae (hκ.mono fun t ht => ?_)
  have h1 : 0 ≤ (t - s) / 2 := by linarith
  have h2 : 0 ≤ (t - s') / 2 := by linarith
  simp only
  rw [lintegral_count, show t - (s + s') / 2 = (t - s) / 2 + (t - s') / 2 by ring, ← hp.tsum_conv h1 h2, ← (Equiv.subLeft x).tsum_eq]
  refine tsum_congr fun z => ?_
  simp only [heatVec, Equiv.subLeft_apply]
  rw [sub_sub_cancel, ENNReal.ofReal_mul (hp.nonneg _ h1 _), hp.sub_comm _ y, show x - z - y = x - y - z by abel]

private theorem integral_heatVec (hp : HeatFamily p) (hκ : ∀ᵐ t ∂κ, a ≤ t) {s s' : ℝ} (hs : s ≤ a) (hs' : s' ≤ a) (x y : X) :
    Integrable (fun q => heatVec p s x q * heatVec p s' y q) (κ.prod Measure.count) ∧
    ∫ q, heatVec p s x q * heatVec p s' y q ∂(κ.prod Measure.count) = mix κ p ((s + s') / 2) (x - y) := by
  have hm := ((measurable_heatVec hp s x).mul (measurable_heatVec hp s' y)).aestronglyMeasurable (μ := κ.prod Measure.count)
  have hκ' : ∀ᵐ q ∂(κ.prod (Measure.count : Measure X)), a ≤ q.1 := Measure.quasiMeasurePreserving_fst.ae hκ
  have hn : 0 ≤ᵐ[κ.prod Measure.count] fun q => heatVec p s x q * heatVec p s' y q := hκ'.mono fun q hq =>
    mul_nonneg (hp.nonneg _ (by linarith) _) (hp.nonneg _ (by linarith) _)
  have hl := lintegral_heatVec hp hκ hs hs' x y
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hm hn).1 (hl ▸ ENNReal.ofReal_ne_top), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm]
  have := congrArg ENNReal.toReal hl
  rwa [ENNReal.toReal_ofReal (mix_nonneg hp hκ (by linarith) _)] at this

end

variable {X : Type} [AddCommGroup X] [Countable X] {p : ℝ → X → ℝ} {κ : Measure ℝ} [IsFiniteMeasure κ] {a : ℝ}

/-- Two noises `ζ 0`, `ζ (a/2)` (and those between) with the joint covariances `∫ p_{t-(s+s')/2}(x-y) dκ(t)`. -/
theorem exists_noisePair (hp : HeatFamily p) (hκ : ∀ᵐ t ∂κ, a ≤ t) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω) (ζ : ℝ → Ω → X → ℝ), IsProbabilityMeasure Q ∧ (∀ s, Measurable (ζ s)) ∧
      IsGaussianProcess (fun (i : Set.Iic a × X) ω => ζ i.1 ω i.2) Q ∧ (∀ s ≤ a, ∀ x, ∫ ω, ζ s ω x ∂Q = 0) ∧
      ∀ s ≤ a, ∀ s' ≤ a, ∀ x y, ∫ ω, ζ s ω x * ζ s' ω y ∂Q = mix κ p ((s + s') / 2) (x - y) := by
  let instObsSizeSites : MeasurableSpace X := ⊤
  have instObsSizeSingletons : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  let μ : Measure (ℝ × X) := κ.prod Measure.count
  have hL (s : ℝ) (hs : s ≤ a) (x : X) : MemLp (heatVec p s x) 2 μ := by
    rw [memLp_two_iff_integrable_sq (measurable_heatVec hp s x).aestronglyMeasurable]
    simpa only [pow_two] using (integral_heatVec hp hκ hs hs x x).1
  let v : ℝ → X → Lp ℝ 2 μ := fun s x => if hs : s ≤ a then (hL s hs x).toLp _ else 0
  have hv (s s' : ℝ) (hs : s ≤ a) (hs' : s' ≤ a) (x y : X) : ⟪v s x, v s' y⟫_ℝ = mix κ p ((s + s') / 2) (x - y) := by
    rw [← (integral_heatVec hp hκ hs hs' x y).2, L2.inner_def]
    simp only [v, dite_eq_left hs, dite_eq_left hs']
    refine integral_congr_ae ?_
    filter_upwards [(hL s hs x).coeFn_toLp, (hL s' hs' y).coeFn_toLp] with q h h'
    rw [h, h', RCLike.inner_apply, conj_trivial, mul_comm]
  have instObsSizeExponent : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have instObsSizeSeparable : TopologicalSpace.SeparableSpace (Lp ℝ 2 μ) := inferInstance
  obtain ⟨Ω, mΩ, Q, ξ, hQ, hm, hG, h0, hcov, -⟩ := isonormalProcess (Lp ℝ 2 μ)
  exact ⟨Ω, mΩ, Q, fun s ω x => ξ (v s x) ω, hQ, fun s => Measurable.of_eval fun x => hm _, hG.comp_right fun i : Set.Iic a × X => v i.1 i.2, fun s _ x => h0 _,
    fun s hs s' hs' x y => (hcov _ _).trans (hv s s' hs hs' x y)⟩

end Phi44Eps.Proofs.ObsSize
