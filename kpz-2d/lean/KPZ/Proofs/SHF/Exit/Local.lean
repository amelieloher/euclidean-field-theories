module

public import KPZ.Proofs.Sec11.Disjoint.Mass
import KPZ.Proofs.Sec08.SampledPath.Tilt
import KPZ.Proofs.Common.ClippedLog
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.TwoEnded

/-!
# Proposition 7.2 of the SHF paper, Step 2: the gain read from the noise over a disk

`paper-shf/sections/07-polymer.tex:98–108`. Let `M = e^{G_{0,T}(x,x)}` be the two-ended mass
and `M'` the mass of the paths that stay in the closed disk `B̄(x, q)` during the active times
`[1, T-1]` (`DisjointPaths.diskMass`). Then `1 - M'/M` is the conditional probability, given the
noise, that the sampled path leaves the disk, and `M'` is a function of the noise in the slab
`[1, T-1] × B̄(x, q + d/8)` (`DisjointPaths.diskMass_version`, from `Foundations.Locality`).

The paper uses Lemma 4.9 of ALstrong (resampling); its Lean form `Resampling.Stmt` needs the law of
a spliced noise, which is not formalized. We use instead the truncated logarithm of `M'`
(`clippedLog`, `Common/ClippedLog.lean`, the device of the proof of Lemma 8.12): with
`U = G - m`, the variable `f = clippedLog L (e^{-m} M')` is a function of the noise over the disk,
and `E(U - f)² ≤ (2/L²) E U⁴ + 8(1 + L²) φ`, `φ` the probability that the path leaves the disk
(`exists_local_approx`).

The disk constraint is on the active times `[1, T-1]` only, as in Lean's restricted masses; so the
paper's Step 4 (the bridges on `[0,1]` and `[T-1,T]`) is not needed.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace KPZ.SHF.ExitProof

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : NoiseSpace ⊤ → Ω → ℝ} {η : Mollifier} {d v T : ℝ}

/-- The probability that the path of `K_{0,T}(x,x)` leaves the closed disk `B̄(x, q)` during the
active times `[1, T-1]`. -/
@[expose] public noncomputable def exitProb (η : Mollifier) (d v : ℝ) (P : Measure Ω)
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (T : ℝ) (x : Plane) (q : ℝ) : ℝ≥0∞ :=
  sampledLaw η d v P ξ (Icc 1 (T - 1)) 0 T (Kernel.const Ω (Measure.dirac (x, x)))
    (Prod.snd ⁻¹' (DisjointPaths.diskPaths 0 T x q)ᶜ)

/-- The paths that stay in a closed disk during the active times form a measurable set (a copy of
the private `measurable_diskPaths` of `Sec11/Disjoint/Mass.lean`). -/
public theorem measurableSet_diskPaths (s t : ℝ) (x : Plane) (a : ℝ) :
    MeasurableSet (DisjointPaths.diskPaths s t x a) := by
  have he : DisjointPaths.diskPaths s t x a =
      ⋂ r : DisjointPaths.active s t, (fun X : Path => X r) ⁻¹' Metric.closedBall x a := by
    ext X
    simp [DisjointPaths.diskPaths]
  rw [he]
  exact (isClosed_iInter fun r : DisjointPaths.active s t => Metric.isClosed_closedBall.preimage
    (continuous_eval_const (F := Path) (r : ℝ))).measurableSet

/-- **Step 2 of the proof of Proposition 7.2.** For `T ≥ 2`, a point `x`, a radius `q`, a
centring `m` and a truncation level `L > 0`, there is a function `f` of the noise in the slab
`[1, T-1] × B̄(x, q + d/8)` with `|f| ≤ L` and
`E(G_{0,T}(x,x) - m - f)² ≤ (2/L²) E(G_{0,T}(x,x) - m)⁴ + 8(1 + L²) φ`, where `φ` is the
probability that the path leaves `B̄(x, q)` during `[1, T-1]`. -/
public theorem exists_local_approx (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hT : 2 ≤ T) (x : Plane) (q m : ℝ) {L : ℝ} (hL : 0 < L) :
    ∃ f : Ω → ℝ, Measurable[noiseSigma ξ (DisjointPaths.region ⊤ d 0 T x q)] f ∧
      MemLp f 2 P ∧ (∀ ω, |f ω| ≤ L) ∧
      ∫ ω, (twoEndedHeight η d v ξ 0 T x x ω - m - f ω) ^ 2 ∂P ≤
        (2 / L ^ 2) * (∫ ω, (twoEndedHeight η d v ξ 0 T x x ω - m) ^ 4 ∂P) +
          8 * (1 + L ^ 2) * (exitProb η d v P ξ T x q).toReal := by
  have hdl : ENNReal.ofReal d ≤ (⊤ : ℝ≥0∞) := le_top
  have hst : (0 : ℝ) + 2 ≤ T := by linarith
  obtain ⟨g, hg, hgeq⟩ := DisjointPaths.diskMass_version (η := η) hξ hd hv hdl
    (s := 0) (t := T) (by linarith) x x q
  obtain ⟨K, hK, hμ, hKae⟩ := SampledPath.sampledPath_fiber (η := η) (x := x) (y := x) hd hv hdl
    hξ.toIsWhiteNoise hst
  let : IsMarkovKernel K := hK
  set U := DisjointPaths.diskPaths 0 T x q with hUdef
  have hU : MeasurableSet U := measurableSet_diskPaths 0 T x q
  let u : Ω → ℝ := fun ω => (K ω Uᶜ).toReal
  have hu : Measurable u := ENNReal.measurable_toReal.comp (K.measurable_coe hU.compl)
  have hu01 (ω : Ω) : 0 ≤ u ω ∧ u ω ≤ 1 :=
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal (by norm_num)
      (by simpa only [ENNReal.ofReal_one] using prob_le_one (μ := K ω) (s := Uᶜ))⟩
  have hui : Integrable u P := (memLp_of_bounded (a := 0) (b := 1) (ae_of_all _ hu01)
    hu.aestronglyMeasurable 1).integrable (by simp)
  let R := DisjointPaths.region ⊤ d 0 T x q
  let f : Ω → ℝ := fun ω => clippedLog L (Real.exp (-m) * (g ω).toReal)
  have hgR : Measurable[noiseSigma ξ R] fun ω => Real.exp (-m) * (g ω).toReal := by
    have h1 : Measurable[noiseSigma ξ R] fun ω => (g ω).toReal :=
      ENNReal.measurable_toReal.comp hg
    exact h1.const_mul _
  have hf : Measurable[noiseSigma ξ R] f := @measurable_clippedLog Ω (noiseSigma ξ R) _ hgR L
  have hfm : Measurable f := hf.mono (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise) le_rfl
  have hfL (ω : Ω) : |f ω| ≤ L := by
    simpa only [Real.norm_eq_abs] using norm_clippedLog_le hL.le (Real.exp (-m) * (g ω).toReal)
  have hf2 : MemLp f 2 P := memLp_of_bounded (a := -L) (b := L)
    (ae_of_all _ fun ω => abs_le.1 (hfL ω)) hfm.aestronglyMeasurable 2
  have ha : MemLp (fun ω => twoEndedHeight η d v ξ 0 T x x ω - m) 4 P :=
    (Foundations.twoEndedIntegrable η d v ⊤ hd hv hdl Ω P ξ hξ.toIsWhiteNoise 0 T hst x x 4
      (by norm_num)).sub (memLp_const m)
  have he : ∀ᵐ ω ∂P, 0 ≤ u ω ∧ u ω ≤ 1 ∧
      f ω = clippedLog L (Real.exp (twoEndedHeight η d v ξ 0 T x x ω - m) * (1 - u ω)) := by
    filter_upwards [hKae, hgeq] with ω hω hgω
    refine ⟨(hu01 ω).1, (hu01 ω).2, ?_⟩
    set G := twoEndedHeight η d v ξ 0 T x x ω
    have hKU : K ω U = ENNReal.ofReal (Real.exp (-G)) *
        DisjointPaths.diskMass η d v ξ 0 T x x q ω := by
      rw [hω, withDensity_apply _ hU]
      change (∫⁻ X in U, ENNReal.ofReal (Real.exp (-G)) *
        ENNReal.ofReal (weight η d v ξ (DisjointPaths.active 0 T) X ω) ∂bridge 0 T x x) = _
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, DisjointPaths.diskMass,
        lintegral_indicator hU]
    have hcompl : u ω = 1 - (K ω U).toReal := by
      change (K ω Uᶜ).toReal = _
      rw [measure_compl hU (measure_ne_top (K ω) U), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    have h1u : 1 - u ω = Real.exp (-G) * (g ω).toReal := by
      rw [hcompl, sub_sub_cancel, hKU, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.exp_pos _).le, hgω]
    change clippedLog L (Real.exp (-m) * (g ω).toReal) = _
    rw [h1u, ← mul_assoc, ← Real.exp_add, show G - m + -G = -m by ring]
  have hmain := integral_sq_clippedLog_error (Q := P) (a := fun ω =>
    twoEndedHeight η d v ξ 0 T x x ω - m) (u := u) (f := f) hL ha hui hf2 he
  have hint : (∫ ω, u ω ∂P) = (exitProb η d v P ξ T x q).toReal := by
    have hfin : ∀ᵐ ω ∂P, K ω Uᶜ < ⊤ := ae_of_all _ fun ω => measure_lt_top _ _
    rw [integral_toReal (K.measurable_coe hU.compl).aemeasurable hfin, exitProb,
      show Icc (1 : ℝ) (T - 1) = Icc (0 + 1) (T - 1) by rw [zero_add], hμ,
      Measure.compProd_apply (measurable_snd hU.compl)]
    rfl
  refine ⟨f, hf, hf2, hfL, ?_⟩
  rw [← hint]
  exact hmain

end KPZ.SHF.ExitProof
