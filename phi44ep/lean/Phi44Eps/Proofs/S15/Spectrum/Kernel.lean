module

public import Phi44Eps.Statements.S15.ResponseStatements
public import Phi44Eps.Statements.Foundations.FndB.SpectralMeasure
public import Phi44Eps.Proofs.S15.Spectrum.Schur
import Phi44Eps.Proofs.Foundations.LaplaceTransforms.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The spectral measure of `X_v` from the kernel `-∂ₜ 𝔼[φ(0,x) φ(t,y)]`

`IsCorrKernel K c` collects what the proof of Lemma 15.7 (`paper/phi44eps.tex`, lines 5742–5777) gives for the covariances `c(x,y)(t) = 𝔼[φ(0,x) φ(t,y)]`, on a torus and on `ℤ³`: `-∂ₜ c(x,y)` is nonnegative and symmetric, its
rows have sums of at most one, and its diagonal entries are at least `e^{-Kt}`.

Let `L(t) = ∑ v(x) c(x,y)(t) v(y)` be the Laplace transform of `σ`, with `v ∈ ℓ¹`. Then `(2e^{-Kt} - 1)|v|² ≤ -L'(t) ≤ |v|²` by Schur's test, so the first moment of `σ` is `|v|²`
(`IsCorrKernel.first_moment`). The paper has the first moment on `ℤ³` from the stochastic equation (Step 1 of the proof of Lemma 15.10, line 5897); the bounds of the kernel are enough. The formulas e.vol.quadratic follow by
integration of `-L'` against `e^{-κt}` (`IsCorrKernel.isResponseSpectrum`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps.Proofs.SpectrumKernel

variable {X : Type*}

/-- The bounds for the time derivatives of the covariances. -/
structure IsCorrKernel (K : ℝ) (c : X → X → ℝ → ℝ) : Prop where
  bounded : ∃ M, ∀ x y t, 0 ≤ t → |c x y t| ≤ M
  differentiableAt : ∀ x y t, 0 < t → DifferentiableAt ℝ (c x y) t
  nonneg : ∀ x y t, 0 < t → 0 ≤ -deriv (c x y) t
  sum_le : ∀ x t, 0 < t → ∀ S : Finset X, ∑ y ∈ S, -deriv (c x y) t ≤ 1
  symm : ∀ x y, c x y = c y x
  lower : ∀ x t, 0 < t → Real.exp (-t * K) ≤ -deriv (c x x) t

variable {K : ℝ} {c : X → X → ℝ → ℝ} {v : X → ℝ} {L : ℝ → ℝ} {σ : Measure ℝ}

theorem summable_sq (hv : Summable fun x => |v x|) : Summable fun x => v x ^ 2 := by
  refine Summable.of_nonneg_of_le (fun x => sq_nonneg (v x)) (fun x => ?_) (hv.mul_left (∑' x, |v x|))
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (hv.le_tsum x fun y _ => abs_nonneg (v y)) (abs_nonneg (v x))

theorem summable_abs_mul (hv : Summable fun x => |v x|) : Summable fun p : X × X => |v p.1| * |v p.2| :=
  hv.mul_of_nonneg hv (fun _ => abs_nonneg _) fun _ => abs_nonneg _

namespace IsCorrKernel

theorem rowsLe (h : IsCorrKernel K c) {t : ℝ} (ht : 0 < t) : RowsLe (fun x y => -deriv (c x y) t) 1 := by
  have hs (x : X) : Summable fun y => -deriv (c x y) t := summable_of_sum_le (fun y => h.nonneg x y t ht) (h.sum_le x t ht)
  exact ⟨fun x y => h.nonneg x y t ht, fun x y => by rw [h.symm], hs, fun x => (hs x).tsum_le_of_sum_le (h.sum_le x t ht)⟩

theorem abs_deriv_le (h : IsCorrKernel K c) (x y : X) {t : ℝ} (ht : 0 < t) : |deriv (c x y) t| ≤ 1 := by
  rw [abs_of_nonpos (neg_nonneg.1 (h.nonneg x y t ht))]
  simpa using h.sum_le x t ht {y}

/-- The derivative of `L`. -/
theorem hasDerivAt (h : IsCorrKernel K c) (hv : Summable fun x => |v x|) (hL : ∀ t, 0 ≤ t → L t = ∑' p : X × X, v p.1 * c p.1 p.2 t * v p.2) {t : ℝ} (ht : 0 < t) :
    HasDerivAt L (-∑' p : X × X, v p.1 * -deriv (c p.1 p.2) t * v p.2) t := by
  obtain ⟨M, hM⟩ := h.bounded
  have hvv := summable_abs_mul hv
  have hs : Summable fun p : X × X => v p.1 * c p.1 p.2 t * v p.2 := by
    refine .of_norm_bounded (hvv.mul_right M) fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_left (hM _ _ t ht.le) (by positivity)
  have h1 := hasDerivAt_tsum_of_isPreconnected (g := fun (p : X × X) t => v p.1 * c p.1 p.2 t * v p.2) (g' := fun p t => v p.1 * deriv (c p.1 p.2) t * v p.2) hvv isOpen_Ioi isPreconnected_Ioi
    (fun p s hs => ((h.differentiableAt p.1 p.2 s hs).hasDerivAt.const_mul _).mul_const _) (fun p s hs => ?_) ht hs ht
  · refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds ht] with s hs using hL s hs.le
    · rw [← tsum_neg]
      exact tsum_congr fun p => by ring
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_right_comm]
    exact mul_le_of_le_one_right (by positivity) (h.abs_deriv_le _ _ hs)

/-- `(2e^{-Kt} - 1)|v|² ≤ -L'(t) ≤ |v|²`. -/
private theorem deriv_bounds (h : IsCorrKernel K c) (hv : Summable fun x => |v x|) {t : ℝ} (ht : 0 < t) :
    (2 * Real.exp (-t * K) - 1) * ∑' x, v x ^ 2 ≤ ∑' p : X × X, v p.1 * -deriv (c p.1 p.2) t * v p.2 ∧ ∑' p : X × X, v p.1 * -deriv (c p.1 p.2) t * v p.2 ≤ ∑' x, v x ^ 2 := by
  refine ⟨(h.rowsLe ht).le_form (fun x => h.lower x t ht) (summable_sq hv), ?_⟩
  have h1 := ((h.rowsLe ht).abs_form_le (summable_sq hv)).2
  rw [one_mul] at h1
  exact (abs_le.1 h1).2

/-- **The first moment of the spectral measure is `|v|²`** (paper, lines 5740 and 5903). -/
theorem first_moment (h : IsCorrKernel K c) (hv : Summable fun x => |v x|) (hL : ∀ t, 0 ≤ t → L t = ∑' p : X × X, v p.1 * c p.1 p.2 t * v p.2) (hσ : IsLaplaceTransform σ L) :
    Integrable (fun u : ℝ => u) σ ∧ ∫ u, u ∂σ = ∑' x, v x ^ 2 := by
  obtain ⟨hc, -, -, -, -, -, hlim⟩ := laplaceTransformCalculus σ L hσ
  have hv0 : 0 ≤ ∑' x, v x ^ 2 := tsum_nonneg fun x => sq_nonneg _
  have hq : Tendsto (fun t => (L 0 - L t) / t) (𝓝[>] 0) (𝓝 (∑' x, v x ^ 2)) := by
    have hbd {t : ℝ} (ht : 0 < t) : ∃ s ∈ Set.Ioo 0 t, (L 0 - L t) / t = ∑' p : X × X, v p.1 * -deriv (c p.1 p.2) s * v p.2 := by
      obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope L _ ht (hc.mono fun s hs => hs.1) fun s hs => h.hasDerivAt hv hL hs.1
      refine ⟨s, hs, ?_⟩
      rw [neg_eq_iff_eq_neg.1 he, sub_zero, ← neg_div, neg_sub]
    have h1 : Tendsto (fun t : ℝ => (2 * Real.exp (-t * |K|) - 1) * ∑' x, v x ^ 2) (𝓝[>] 0) (𝓝 (∑' x, v x ^ 2)) := by
      have h2 : Continuous fun t : ℝ => (2 * Real.exp (-t * |K|) - 1) * ∑' x, v x ^ 2 := by fun_prop
      refine ((h2.tendsto 0).mono_left nhdsWithin_le_nhds).trans_eq ?_
      congr 1
      rw [neg_zero, zero_mul, Real.exp_zero]
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      obtain ⟨s, hs, he⟩ := hbd ht
      rw [he]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hv0) (h.deriv_bounds hv hs.1).1
      have h3 : s * K ≤ t * |K| := (mul_le_mul_of_nonneg_left (le_abs_self K) hs.1.le).trans (mul_le_mul_of_nonneg_right hs.2.le (abs_nonneg K))
      have h4 : Real.exp (-t * |K|) ≤ Real.exp (-s * K) := Real.exp_le_exp.2 (by linarith only [h3])
      linarith only [h4]
    · filter_upwards [self_mem_nhdsWithin] with t ht
      obtain ⟨s, hs, he⟩ := hbd ht
      rw [he]
      exact (h.deriv_bounds hv hs.1).2
  have h1 := tendsto_nhds_unique hlim (ENNReal.tendsto_ofReal hq)
  have h0 : ∀ᵐ u ∂σ, 0 ≤ u := by
    rw [ae_iff]
    simp only [not_le]
    exact hσ.nonneg
  have hm : AEStronglyMeasurable (fun u : ℝ => u) σ := measurable_id.aestronglyMeasurable
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal h0, h1]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae h0 hm, h1, ENNReal.toReal_ofReal hv0]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {φ : ℝ≥0 → Ω → X → ℝ}

/-- `Γ_κ[v] = ∫₀^∞ e^{-κt} (-L'(t)) dt`. -/
private theorem responseForm_eq [Countable X] (h : IsCorrKernel K (timeCorr φ P)) (hv : Summable fun x => |v x|)
    (hL : ∀ t, 0 ≤ t → L t = ∑' p : X × X, v p.1 * timeCorr φ P p.1 p.2 t * v p.2) {κ : ℝ} (hI : ∀ x y, IntegrableOn (fun t => Real.exp (-κ * t) * -deriv (timeCorr φ P x y) t) (Set.Ioi 0))
    {R : ℝ} (hR : ∀ x y, responseKernel φ P κ x y ≤ R) :
    (Summable fun p : X × X => v p.1 * responseKernel φ P κ p.1 p.2 * v p.2) ∧ responseForm φ P κ v = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-κ * t) * -deriv L t := by
  have hvv := summable_abs_mul hv
  have h0 (x y : X) : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun t => Real.exp (-κ * t) * -deriv (timeCorr φ P x y) t :=
    (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => mul_nonneg (Real.exp_pos _).le (h.nonneg x y t ht))
  have hK0 (x y : X) : 0 ≤ responseKernel φ P κ x y := integral_nonneg_of_ae (h0 x y)
  have hs : Summable fun p : X × X => v p.1 * responseKernel φ P κ p.1 p.2 * v p.2 := by
    refine .of_norm_bounded (hvv.mul_right R) fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_right_comm, abs_of_nonneg (hK0 _ _)]
    exact mul_le_mul_of_nonneg_left (hR _ _) (by positivity)
  refine ⟨hs, ?_⟩
  have h1 (p : X × X) : Integrable (fun t => v p.1 * (Real.exp (-κ * t) * -deriv (timeCorr φ P p.1 p.2) t) * v p.2) (volume.restrict (Set.Ioi 0)) := ((hI p.1 p.2).const_mul _).mul_const _
  have h2 : Summable fun p : X × X => ∫ t in Set.Ioi (0 : ℝ), ‖v p.1 * (Real.exp (-κ * t) * -deriv (timeCorr φ P p.1 p.2) t) * v p.2‖ := by
    refine (hvv.mul_right R).of_nonneg_of_le (fun p => integral_nonneg fun _ => norm_nonneg _) fun p => ?_
    have e : ∫ t in Set.Ioi (0 : ℝ), ‖v p.1 * (Real.exp (-κ * t) * -deriv (timeCorr φ P p.1 p.2) t) * v p.2‖ = |v p.1| * |v p.2| * responseKernel φ P κ p.1 p.2 := by
      rw [responseKernel, ← integral_const_mul]
      refine integral_congr_ae ((h0 p.1 p.2).mono fun t ht => ?_)
      simp only [Pi.zero_apply] at ht
      simp only [norm_mul (_ * _) (v p.2), norm_mul (v p.1) (_ * _), Real.norm_of_nonneg ht, Real.norm_eq_abs (v _)]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (hR _ _) (by positivity)
  have h3 := integral_tsum_of_summable_integral_norm h1 h2
  simp only [integral_mul_const, integral_const_mul] at h3
  rw [responseForm]
  refine h3.trans (integral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_)))
  dsimp only
  rw [(h.hasDerivAt hv hL ht).deriv, neg_neg, ← tsum_mul_left]
  exact tsum_congr fun p => by ring

/-- **The formulas e.vol.spectral, e.vol.quadratic and e.vol.schur** from the bounds of the kernel. -/
theorem isResponseSpectrum [AddCommGroup X] [Countable X] (h : IsCorrKernel K (timeCorr φ P)) (hv : Summable fun x => |v x|)
    (hint : ∀ t : ℝ≥0, Integrable (fun ω => fieldPairing v (φ 0 ω) * fieldPairing v (φ t ω)) P)
    (hL : ∀ t, 0 ≤ t → observableCorr φ P (fieldPairing v) (fieldPairing v) t = ∑' p : X × X, v p.1 * timeCorr φ P p.1 p.2 t * v p.2)
    (hσ : IsLaplaceTransform σ (observableCorr φ P (fieldPairing v) (fieldPairing v))) (hR : ∀ κ : ℝ, 0 < κ → HasResponse φ P κ ∧ IsNonnegativeResponse κ (responseKernel φ P κ)) :
    IsResponseSpectrum φ P v σ := by
  obtain ⟨-, -, hκ, -⟩ := laplaceTransformCalculus σ _ hσ
  have hrows {κ : ℝ} (hpos : 0 < κ) : RowsLe (responseKernel φ P κ) (∑' x, responseKernel φ P κ 0 x) := by
    have H := (hR κ hpos).2
    have e (x : X) : responseKernel φ P κ x = fun y => responseKernel φ P κ 0 (Equiv.subRight x y) := funext fun y => H.eq_row x y
    refine ⟨H.nonneg, H.symm, fun x => ?_, fun x => ?_⟩
    · rw [e]
      exact (Equiv.subRight x).summable_iff.2 H.summable
    · rw [e]
      exact ((Equiv.subRight x).tsum_eq (responseKernel φ P κ 0)).le
  have hform {κ : ℝ} (hpos : 0 < κ) := h.responseForm_eq hv hL (hR κ hpos).1.integrableOn fun x y => ((hrows hpos).summable x).le_tsum y (fun z _ => (hR κ hpos).2.nonneg x z) |>.trans ((hrows hpos).tsum_le x)
  have hquad {κ : ℝ} (hpos : 0 < κ) : responseForm φ P κ v = ∫ u, u / (u + κ) ∂σ := (hform hpos).2.trans (hκ κ hpos).2.1
  have hm := h.first_moment hv hL hσ
  refine ⟨hσ.isFiniteMeasure, hσ.nonneg, hint, fun t => hσ.eq t t.2, ⟨hm.1, summable_sq hv, hm.2⟩, fun κ hpos => (hform hpos).1, fun κ hpos => hquad hpos,
    fun κ hpos => (hquad hpos).trans (hκ κ hpos).2.2.2.1.symm, fun κ hpos => ⟨?_, ?_⟩⟩
  · rw [hquad hpos]
    have h0 : ∀ᵐ u ∂σ, 0 ≤ u := by
      rw [ae_iff]
      simp only [not_le]
      exact hσ.nonneg
    exact integral_nonneg_of_ae (h0.mono fun u hu => div_nonneg hu (add_nonneg hu hpos.le))
  · rw [mul_comm]
    exact (le_abs_self _).trans ((hrows hpos).abs_form_le (summable_sq hv)).2

end IsCorrKernel

end Phi44Eps.Proofs.SpectrumKernel
