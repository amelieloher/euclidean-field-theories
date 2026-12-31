module

public import Phi44Eps.Statements.S15.ResponseStatements
import Phi44Eps.Proofs.Foundations.LaplaceTransforms.Limits
import Phi44Eps.Proofs.S15.CorrelationLimit.Kernel
import Phi44Eps.Proofs.S15.CorrelationLimit.Limit
import Phi44Eps.Proofs.S15.CorrelationLimit.Main
import Phi44Eps.Proofs.S15.CorrelationLimit.PathLaw
import Phi44Eps.Proofs.S15.Dynamics.Main
import Phi44Eps.Proofs.S15.Langevin.TorusLaw
import Phi44Eps.Proofs.S15.LocalLimits.Pairing
import Phi44Eps.Proofs.S15.Spectrum.Expansion
import Phi44Eps.Proofs.S15.Spectrum.Kernel
import Phi44Eps.Proofs.S15.Spectrum.Torus
import Phi44Eps.Proofs.S5.FiniteSet.Periodic

/-!
# The spectral measure of `X_v` for the critical dynamics

`exists_criticalSpectrum`: for `v ∈ ℓ¹(ℤ³)` the correlation `𝔼[X_v(0) X_v(t)]` of the critical dynamics is the Laplace transform of a finite measure `σ_v`, the limit of the spectral measures on the tori
(`paper/phi44eps.tex`, line 5774), and `σ_v` satisfies e.vol.spectral, e.vol.quadratic and e.vol.schur. The first moment comes from the bounds of the kernel `-∂ₜ 𝔼[φ(0,x) φ(t,y)]`, which pass to the limit
(`isCorrKernel_of_limit`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps.Proofs.SpectrumKernel

open CorrelationLimit

variable {ε : ℝ} {g : ℝ≥0∞}

/-- `𝔼[X_v(0) X_v(t)]` as a function of the law of the paths. -/
private theorem pathCorr_eq_observableCorr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {φ : ℝ≥0 → Ω → Field} {Q : Measure C(ℝ≥0, Field)} (h : HasPathLaw φ P Q) {v : Field} {t : ℝ≥0}
    (hc : HasPathCorr Q v v t) :
    Integrable (fun ω => fieldPairing v (φ 0 ω) * fieldPairing v (φ t ω)) P ∧ ∫ ω, fieldPairing v (φ 0 ω) * fieldPairing v (φ t ω) ∂P = pathCorr Q v v t ∧
      ∀ᵐ ω ∂P, Summable fun x => |v x * φ t ω x| := by
  obtain ⟨Z, hZ, hφ⟩ := h
  have e : (fun ω => fieldPairing v (Z ω 0) * fieldPairing v (Z ω t)) =ᵐ[P] fun ω => fieldPairing v (φ 0 ω) * fieldPairing v (φ t ω) := by
    filter_upwards [hφ] with ω hω
    rw [hω, hω]
  have hi := hc.integrable
  have hs := hc.summable
  rw [← hZ.map_eq] at hi hs
  refine ⟨((integrable_map_measure hi.1 hZ.aemeasurable).1 hi).congr e, ?_, ?_⟩
  · rw [← integral_congr_ae e, pathCorr, ← hZ.map_eq, integral_map hZ.aemeasurable hi.1]
  · filter_upwards [ae_of_ae_map hZ.aemeasurable hs, hφ] with ω h1 h2
    have h3 := h1.2
    rwa [h2 t] at h3

/-- The bounds of the kernel pass to the limit. -/
private theorem isCorrKernel_of_limit {m : ℝ} {C : ∀ q : ℝ × ℕ+, TorusSite q.2 → TorusSite q.2 → ℝ → ℝ} {c : Site → Site → ℝ → ℝ} {l : Filter (ℝ × ℕ+)} [l.NeBot]
    (h : IsCorrLimit ε g m C c l) (hε : 0 ≤ ε) (hb : ∃ M, ∀ x y t, 0 ≤ t → |c x y t| ≤ M) (hext : ∀ x y x' y', (∀ t, 0 ≤ t → c x y t = c x' y' t) → c x y = c x' y') :
    IsCorrKernel (kineticKernel ε 0 + m + 3 * g.toReal * c 0 0 0) c where
  bounded := hb
  differentiableAt x y t ht := (h.deriv x y ht).1
  nonneg x y t ht := h.nonneg x y ht
  sum_le x t ht S := h.sum_le x ht S
  symm x y := hext x y y x fun t ht => h.symm x y ht
  lower x t ht := by
    have e : c x x = c 0 0 := hext x x 0 0 fun t ht => by
      have h1 := h.translation 0 0 x ht
      rwa [zero_add] at h1
    have hF : ContinuousOn (fun s : ℝ => s ^ (alphaExp ε / 2)) (Set.Ici 0) := (Real.continuous_rpow_const (by unfold alphaExp; positivity)).continuousOn
    have h1 : Tendsto (fun q : ℝ × ℕ+ => torusKineticKernel q.2 ε (torusProj q.2 0)) l (𝓝 (kineticKernel ε 0)) := (tendsto_torusLaplaceKernel hF 0).comp h.side
    have h2 := (((h1.add h.mass).add ((h.corr 0 0 0 le_rfl).const_mul (3 * g.toReal))).const_mul (-t)).rexp
    rw [e]
    refine le_of_tendsto_of_tendsto' h2 (h.deriv 0 0 ht).2.neg fun q => ?_
    rw [FiniteSet.torusProj_zero]
    exact (h.torus q).lower t ht

/-- `|v|² ≤ ‖v‖_{ℓ¹}²` for the periodisation. -/
private theorem sum_sq_periodize_le (n : ℕ) [NeZero n] {v : Field} (hv : Summable fun x => |v x|) : ∑ z, periodize n v z ^ 2 ≤ (∑' x, |v x|) * ∑' x, |v x| := by
  have h1 (z : TorusSite n) : |periodize n v z| ≤ ∑' x, |v x| := by
    have h2 : Summable fun x : {x : Site // torusProj n x = z} => |v x| := hv.subtype _
    exact (tsum_of_norm_bounded h2.hasSum fun x => le_of_eq (Real.norm_eq_abs _)).trans (hv.tsum_subtype_le _ {x | torusProj n x = z} fun x => abs_nonneg _)
  have h3 := LocalLimits.fieldPairing_periodize n hv (periodize n v)
  rw [fieldPairing, tsum_fintype] at h3
  have h4 : ∑ z, periodize n v z ^ 2 = fieldPairing v fun x => periodize n v (torusProj n x) := by
    rw [← h3]
    exact Finset.sum_congr rfl fun z _ => sq _
  rw [h4, ← tsum_mul_right, fieldPairing]
  refine (Real.le_norm_self _).trans (tsum_of_norm_bounded (hv.mul_right _).hasSum fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (h1 _) (abs_nonneg _)

/-- On every torus there is a stationary dynamics. -/
theorem exists_torusDynamics (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hg' : g < ⊤) (lam : ℝ) (n : ℕ+) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : TorusSite n → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → TorusField n), IsProbabilityMeasure P ∧ IsTorusDynamics ε g lam n W φ P := by
  obtain ⟨Q, hQ⟩ := (torusDynamicsLawUnique ε hε g hg hg' lam n).1
  obtain ⟨Ω, mΩ, P, W, φ, hP, h, -⟩ := (hQ Q).2 rfl
  exact ⟨Ω, mΩ, P, W, φ, hP, h⟩

/-- **The spectral measure for the critical dynamics.** -/
theorem exists_criticalSpectrum (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hg' : g < ⊤) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Site → ℝ≥0 → Ω → ℝ} {φ : ℝ≥0 → Ω → Field} (hφ : IsCriticalDynamics ε g W φ P) {v : Field} (hv : Summable fun x => |v x|) : ∃ σ, IsResponseSpectrum φ P v σ := by
  obtain ⟨-, Q, hQ⟩ := criticalDynamicsConstructionSolution ε hε g hg hg'
  obtain ⟨hst, -, hlaw⟩ := hQ.law Ω P W (φ 0) hφ.data φ ae_eq_rfl hφ.solution
  choose Qtor hQtor using fun (lam : ℝ) (n : ℕ+) => (torusDynamicsLawUnique ε hε g hg hg' lam n).1
  have hT (lam : ℝ) (n : ℕ+) : IsTorusDynamicsLaw ε g lam n (Qtor lam n) := (hQtor lam n _).2 rfl
  have hlim := (criticalDynamicsConstructionLimit ε hε g hg hg' Q Qtor hQ hT).2
  have hint : ∀ (t : ℝ≥0) (x y : Site), Integrable (fun ω => φ 0 ω x * φ t ω y) P := fun t x y => integrable_of_hasPathCorr hlaw (hlim _ _ (summable_single x) (summable_single y) t).1
  choose Ωt mΩt Pt Wt φt hPt hφt hlawt using fun q : ℝ × ℕ+ => hT q.1 q.2
  have h : IsCorrLimit ε g (criticalMass ε g) (fun q => timeCorr (φt q) (Pt q)) (timeCorr φ P) (criticalLimit ε g) := by
    refine ⟨fun q => isTorusCorr_timeCorr hε hg hg' (hφt q), (tendsto_fst.mono_left curry_le_prod).mono_right nhdsWithin_le_nhds, tendsto_snd.mono_left curry_le_prod, fun x y t _ => ?_⟩
    have h := (hlim _ _ (summable_single x) (summable_single y) t.toNNReal).2.2
    rw [pathCorr_single hlaw] at h
    exact h.congr fun q => pathCorr_single (hlawt q) x y t
  have hext (x y x' y' : Site) (H : ∀ t, 0 ≤ t → timeCorr φ P x y t = timeCorr φ P x' y' t) : timeCorr φ P x y = timeCorr φ P x' y' := funext fun t => by
    have h1 := H t.toNNReal t.toNNReal.2
    simpa only [timeCorr, Real.toNNReal_coe] using h1
  have hdiag (x : Site) : timeCorr φ P x x 0 = timeCorr φ P 0 0 0 := by
    have h1 := h.translation 0 0 x le_rfl
    rwa [zero_add] at h1
  have hK := isCorrKernel_of_limit h hε.1.le ⟨_, fun x y t _ => abs_timeCorr_le hst hint hdiag x y t⟩ hext
  have hc (t : ℝ≥0) := pathCorr_eq_observableCorr hlaw (hlim v v hv hv t).1
  -- the spectral measures on the tori
  choose σ hσ hσL _ using fun q : ℝ × ℕ+ => exists_torusSpectrum hε hg hg' (hφt q) (periodize q.2 v)
  have hLlim (t : ℝ) : Tendsto (fun q => observableCorr (φt q) (Pt q) (fieldPairing (periodize q.2 v)) (fieldPairing (periodize q.2 v)) t) (criticalLimit ε g)
      (𝓝 (observableCorr φ P (fieldPairing v) (fieldPairing v) t)) := by
    have h1 := (hlim v v hv hv t.toNNReal).2.2
    rw [← (hc t.toNNReal).2.1] at h1
    refine h1.congr fun q => ?_
    rw [← (pathCorr_eq_observableCorr (hlawt q) ((hlim v v hv hv t.toNNReal).2.1 q.1 q.2)).2.1]
    simp only [observableCorr, LocalLimits.fieldPairing_periodize _ hv]
  let M := max (observableCorr φ P (fieldPairing v) (fieldPairing v) 0 + 1) ((∑' x, |v x|) * ∑' x, |v x|)
  have hev : ∀ᶠ q in criticalLimit ε g, IsLaplaceTransform (σ q) (observableCorr (φt q) (Pt q) (fieldPairing (periodize q.2 v)) (fieldPairing (periodize q.2 v))) ∧ (σ q).real Set.univ ≤ M ∧
      Integrable (fun u : ℝ => u) (σ q) ∧ ∫ u, u ∂σ q ≤ M := by
    filter_upwards [(hLlim 0).eventually_le_const (lt_add_one _)] with q hq
    refine ⟨hσL q, ?_, (hσ q).first_moment.1, ?_⟩
    · have h2 := (hσL q).eq 0 le_rfl
      simp only [mul_zero, Real.exp_zero, integral_const, smul_eq_mul, mul_one] at h2
      rw [← h2]
      exact hq.trans (le_max_left _ _)
    · rw [(hσ q).first_moment.2.2, tsum_fintype]
      exact (sum_sq_periodize_le q.2 hv).trans (le_max_right _ _)
  obtain ⟨σ', h1, -, -⟩ := laplaceTransformLimit (ℝ × ℕ+) (criticalLimit ε g) σ _ (observableCorr φ P (fieldPairing v) (fieldPairing v)) M hev fun t _ => hLlim t
  exact ⟨σ', hK.isResponseSpectrum hv (fun t => (hc t).1) (fun t _ => observableCorr_eq_tsum hst hint hdiag hv (fun t => (hc t).2.2) t) h1
    fun κ hκ => responseKernelCritical ε hε g hg hg' Ω P W φ hφ κ hκ⟩

end Phi44Eps.Proofs.SpectrumKernel
