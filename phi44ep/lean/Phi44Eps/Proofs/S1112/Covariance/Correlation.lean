module

public import Phi44Eps.Defs.P1a.Scaling
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# The correlation of two test functions, and measures that are determined by it

Paper `paper/phi44eps.tex`, lines 3885–3890. For `f, q ∈ C_c(ℝ³)` let `corr f q z = ∫ f(a) q(a+z) da`. A measure `ρ` on `ℝ³`, finite on compact sets, is determined by the numbers `∫ corr f q dρ`
("These numbers determine `ρ`, since `f` may approximate a point mass"), and here `f` and `q` in `C²_c(ℝ³)` suffice (`ext_of_corr`). If these numbers converge along a family of measures, the measures converge
against `C_c(ℝ³)` (`exists_limit`). The limit is given by the theorem of Riesz, Markov and Kakutani.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology CompactlySupported

namespace Phi44Eps.Proofs.LimitCov

/-- `∫ f(a) q(a+z) da`. -/
@[expose] noncomputable def corr (f q : Space → ℝ) (z : Space) : ℝ := ∫ a, f a * q (a + z)

variable {f q ψ : Space → ℝ}

theorem exists_radius (hf : IsCc f) : ∃ A : ℝ, 0 ≤ A ∧ ∀ x : Space, A < ‖x‖ → f x = 0 := by
  obtain ⟨a, ha⟩ := hf.2.isCompact.isBounded.exists_norm_le
  exact ⟨max a 0, le_max_right _ _, fun x hx => image_eq_zero_of_notMem_tsupport fun h => ((ha x h).trans (le_max_left _ _)).not_gt hx⟩

theorem isCc_of_radius (hf : Continuous f) {A : ℝ} (h : ∀ x : Space, A < ‖x‖ → f x = 0) : IsCc f :=
  ⟨hf, HasCompactSupport.intro (isCompact_closedBall (0 : Space) A) fun x hx => h x (by simpa using hx)⟩

theorem _root_.Phi44Eps.IsC2c.isCc (hf : IsC2c f) : IsCc f := ⟨hf.1.continuous, hf.2⟩

theorem _root_.Phi44Eps.IsCc.integrable' (hf : IsCc f) (μ : Measure Space) [IsFiniteMeasureOnCompacts μ] : Integrable f μ :=
  hf.1.integrable_of_hasCompactSupport hf.2

theorem corr_integrable (hf : IsCc f) (hq : IsCc q) (z : Space) : Integrable fun a => f a * q (a + z) :=
  (hf.1.mul (hq.1.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport hf.2.mul_right

theorem corr_eq_zero {A B : ℝ} (hf : ∀ x : Space, A < ‖x‖ → f x = 0) (hq : ∀ x : Space, B < ‖x‖ → q x = 0) {z : Space} (hz : A + B < ‖z‖) : corr f q z = 0 := by
  refine integral_eq_zero_of_ae (ae_of_all _ fun a => ?_)
  by_cases h : A < ‖a‖
  · simp [hf a h]
  · have h1 : ‖z‖ ≤ ‖a + z‖ + ‖a‖ := by simpa using norm_sub_le (a + z) a
    simp [hq (a + z) (by linarith [not_lt.1 h])]

theorem isCc_corr (hf : IsCc f) (hq : IsCc q) : IsCc (corr f q) := by
  obtain ⟨A, -, hA⟩ := exists_radius hf
  obtain ⟨B, -, hB⟩ := exists_radius hq
  refine isCc_of_radius (A := A + B) ?_ fun z hz => corr_eq_zero hA hB hz
  rw [← continuousOn_univ]
  refine continuousOn_integral_of_compact_support (k := tsupport f) hf.2 ?_ fun z a _ ha => ?_
  · exact ((hf.1.comp continuous_snd).mul (hq.1.comp (continuous_snd.add continuous_fst))).continuousOn
  · rw [image_eq_zero_of_notMem_tsupport ha, zero_mul]

theorem corr_nonneg (hf : ∀ x, 0 ≤ f x) (hq : ∀ x, 0 ≤ q x) (z : Space) : 0 ≤ corr f q z := integral_nonneg fun a => mul_nonneg (hf a) (hq _)

/-- A smooth function `f ≥ 0` with integral one that vanishes outside the ball of radius `r`. -/
theorem exists_mollifier {r : ℝ} (hr : 0 < r) : ∃ f : Space → ℝ, IsC2c f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x : Space, r < ‖x‖ → f x = 0) ∧ ∫ x, f x = 1 := by
  let b : ContDiffBump (0 : Space) := ⟨r / 2, r, by linarith, by linarith⟩
  refine ⟨b.normed volume, ⟨b.contDiff_normed, b.hasCompactSupport_normed⟩, b.nonneg_normed, fun x hx => ?_, b.integral_normed⟩
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  rw [b.tsupport_normed_eq, Metric.mem_closedBall, dist_zero_right] at h
  exact h.not_gt hx

/-- For every ball there are smooth functions `h, p ≥ 0` with `corr h p ≥ 1` on it. -/
theorem exists_cover (r : ℝ) : ∃ h p : Space → ℝ, IsC2c h ∧ IsC2c p ∧ (∀ z, 0 ≤ corr h p z) ∧ (∀ x, 0 ≤ h x) ∧ (∀ x, 0 ≤ p x) ∧ ∫ x, h x = 1 ∧ (∀ x : Space, 1 < ‖x‖ → h x = 0) ∧
    (∀ x : Space, ‖x‖ ≤ r + 1 → p x = 1) ∧ ∀ z : Space, ‖z‖ ≤ r → corr h p z = 1 := by
  obtain ⟨h, h1, h2, h3, h4⟩ := exists_mollifier one_pos
  let b : ContDiffBump (0 : Space) := ⟨max (r + 1) 1, max (r + 1) 1 + 1, by positivity, by linarith⟩
  have hb (x : Space) (hx : ‖x‖ ≤ r + 1) : b x = 1 := b.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx.trans (le_max_left _ _))
  refine ⟨h, b, h1, ⟨b.contDiff, b.hasCompactSupport⟩, corr_nonneg h2 fun x => b.nonneg, h2, fun x => b.nonneg, h4, h3, hb, fun z hz => ?_⟩
  rw [← h4]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  by_cases ha : 1 < ‖a‖
  · simp [h3 a ha]
  · simp only
    rw [hb (a + z) ((norm_add_le _ _).trans (by linarith [not_lt.1 ha])), mul_one]

/-- A function in `C_c(ℝ³)` is the uniform limit of correlations of functions in `C²_c(ℝ³)`, with supports in one ball. -/
theorem exists_corr_approx (hψ : IsCc ψ) : ∃ A : ℝ, ∀ δ : ℝ, 0 < δ → ∃ f p : Space → ℝ, IsC2c f ∧ IsC2c p ∧ (∀ z, |corr f p z - ψ z| ≤ δ) ∧
    ∀ z : Space, A < ‖z‖ → corr f p z = 0 ∧ ψ z = 0 := by
  obtain ⟨A, hA0, hA⟩ := exists_radius hψ
  refine ⟨1 + A, fun δ hδ => ?_⟩
  obtain ⟨p, hp, hpψ, hps⟩ := hψ.1.exists_contDiff_approx 2 (ε := fun _ => δ / 2) continuous_const fun _ => by positivity
  have hpA (x : Space) (hx : A < ‖x‖) : p x = 0 := by
    by_contra h
    exact hps h (hA x hx)
  have hpc : IsC2c p := ⟨hp, hψ.2.mono hps⟩
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuous_iff.1 (hψ.2.uniformContinuous_of_continuous hψ.1) (δ / 2) (by positivity)
  obtain ⟨f, h1, h2, h3, h4⟩ := exists_mollifier (r := min (η / 2) 1) (by positivity)
  refine ⟨f, p, h1, hpc, fun z => ?_, fun z hz => ⟨corr_eq_zero (fun x hx => h3 x ((min_le_right _ _).trans_lt hx)) hpA hz, hA z (by linarith)⟩⟩
  have e : corr f p z - ψ z = ∫ a, f a * (p (a + z) - ψ z) := by
    simp only [mul_sub]
    rw [integral_sub (corr_integrable h1.isCc hpc.isCc z) ((h1.isCc.integrable' volume).mul_const _), integral_mul_const, h4, one_mul, corr]
  rw [e, ← Real.norm_eq_abs]
  calc ‖∫ a, f a * (p (a + z) - ψ z)‖ ≤ ∫ a, f a * δ := by
        refine norm_integral_le_of_norm_le ((h1.isCc.integrable' volume).mul_const _) (ae_of_all _ fun a => ?_)
        rw [norm_mul, Real.norm_of_nonneg (h2 a)]
        by_cases ha : min (η / 2) 1 < ‖a‖
        · simp [h3 a ha]
        refine mul_le_mul_of_nonneg_left ?_ (h2 a)
        have e1 := hpψ (a + z)
        have e2 := hu (a := a + z) (b := z) (by
          rw [dist_eq_norm, add_sub_cancel_right]
          linarith [not_lt.1 ha, min_le_left (η / 2) 1])
        rw [← dist_eq_norm]
        linarith [dist_triangle (p (a + z)) (ψ (a + z)) (ψ z)]
    _ = δ := by rw [integral_mul_const, h4, one_mul]

theorem abs_integral_sub_le (μ : Measure Space) [IsFiniteMeasureOnCompacts μ] {F G : Space → ℝ} (hF : Integrable F μ) (hG : Integrable G μ) {A δ : ℝ}
    (h : ∀ z, |F z - G z| ≤ δ) (h0 : ∀ z : Space, A < ‖z‖ → F z = 0 ∧ G z = 0) : |∫ z, F z ∂μ - ∫ z, G z ∂μ| ≤ δ * μ.real (Metric.closedBall 0 A) := by
  rw [← integral_sub hF hG, ← Real.norm_eq_abs, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall (0 : Space) A)]
  · exact norm_setIntegral_le_of_norm_le_const (isCompact_closedBall (0 : Space) A).measure_lt_top fun z _ => h z
  · intro z hz
    obtain ⟨h1, h2⟩ := h0 z (by simpa using hz)
    rw [h1, h2, sub_zero]

private theorem eq_of_close {a b M : ℝ} (hM : 0 ≤ M) (h : ∀ δ : ℝ, 0 < δ → |a - b| ≤ δ * M) : a = b := by
  by_contra hne
  have h0 : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hne)
  have h1 := h (|a - b| / (2 * (M + 1))) (by positivity)
  have h2 : |a - b| / (2 * (M + 1)) * M ≤ |a - b| / (2 * (M + 1)) * (M + 1) := by gcongr; linarith
  have h3 : |a - b| / (2 * (M + 1)) * (M + 1) = |a - b| / 2 := by field_simp
  linarith

/-- **A measure is determined by its values on correlations** (line 3890). -/
theorem ext_of_corr {ρ ρ' : Measure Space} [IsFiniteMeasureOnCompacts ρ] [IsFiniteMeasureOnCompacts ρ']
    (h : ∀ f q : Space → ℝ, IsC2c f → IsC2c q → ∫ z, corr f q z ∂ρ = ∫ z, corr f q z ∂ρ') : ρ = ρ' := by
  have h1 : IsLocallyFiniteMeasure ρ := isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts
  have h2 : IsLocallyFiniteMeasure ρ' := isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts
  refine Measure.ext_of_integral_eq_on_compactlySupported fun ψ => ?_
  have hψ : IsCc ψ := ⟨ψ.continuous, ψ.hasCompactSupport⟩
  obtain ⟨A, hA⟩ := exists_corr_approx hψ
  refine eq_of_close (M := ρ.real (Metric.closedBall 0 A) + ρ'.real (Metric.closedBall 0 A)) (by positivity) fun δ hδ => ?_
  obtain ⟨f, p, hf, hp, e1, e2⟩ := hA δ hδ
  have hc := isCc_corr hf.isCc hp.isCc
  have a1 := abs_integral_sub_le ρ (hc.integrable' ρ) (hψ.integrable' ρ) e1 e2
  have a2 := abs_integral_sub_le ρ' (hc.integrable' ρ') (hψ.integrable' ρ') e1 e2
  rw [h f p hf hp, abs_sub_comm] at a1
  rw [mul_add]
  exact (abs_sub_le _ _ _).trans (add_le_add a1 a2)

/-- If the integrals of all correlations converge along a family of measures, then the masses of balls are bounded, eventually. -/
theorem exists_ball_le {μ : ℝ → Measure Space} (hμ : ∀ᶠ R in atTop, IsFiniteMeasureOnCompacts (μ R)) {B : (Space → ℝ) → (Space → ℝ) → ℝ}
    (hB : ∀ f q : Space → ℝ, IsC2c f → IsC2c q → Tendsto (fun R => ∫ z, corr f q z ∂μ R) atTop (𝓝 (B f q))) (A : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ R in atTop, (μ R).real (Metric.closedBall 0 A) ≤ K := by
  obtain ⟨h, p, hh, hp, h0, -, -, -, -, -, h1⟩ := exists_cover A
  refine ⟨|B h p| + 1, by positivity, ?_⟩
  filter_upwards [hμ, (hB h p hh hp).eventually_le_const (lt_add_one _)] with R hR hle
  have hc := (isCc_corr hh.isCc hp.isCc).integrable' (μ R)
  calc (μ R).real (Metric.closedBall 0 A) = ∫ z in Metric.closedBall (0 : Space) A, (1 : ℝ) ∂μ R := by simp
    _ = ∫ z in Metric.closedBall (0 : Space) A, corr h p z ∂μ R :=
        setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun z hz => (h1 z (by simpa using hz)).symm
    _ ≤ ∫ z, corr h p z ∂μ R := setIntegral_le_integral hc (ae_of_all _ h0)
    _ ≤ _ := hle.trans (by linarith [le_abs_self (B h p)])

/-- **Convergence of measures from the convergence on correlations** (lines 3885–3890). -/
theorem exists_limit {μ : ℝ → Measure Space} (hμ : ∀ᶠ R in atTop, IsFiniteMeasureOnCompacts (μ R)) {B : (Space → ℝ) → (Space → ℝ) → ℝ}
    (hB : ∀ f q : Space → ℝ, IsC2c f → IsC2c q → Tendsto (fun R => ∫ z, corr f q z ∂μ R) atTop (𝓝 (B f q))) :
    ∃ ρ : Measure Space, IsFiniteMeasureOnCompacts ρ ∧ ∀ ψ : Space → ℝ, IsCc ψ → Tendsto (fun R => ∫ z, ψ z ∂μ R) atTop (𝓝 (∫ z, ψ z ∂ρ)) := by
  have key (ψ : C_c(Space, ℝ)) : ∃ L : ℝ, Tendsto (fun R => ∫ z, ψ z ∂μ R) atTop (𝓝 L) := by
    have hψ : IsCc ψ := ⟨ψ.continuous, ψ.hasCompactSupport⟩
    obtain ⟨A, hA⟩ := exists_corr_approx hψ
    obtain ⟨K, hK, hKR⟩ := exists_ball_le hμ hB A
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun η hη => ?_)
    obtain ⟨f, p, hf, hp, e1, e2⟩ := hA (η / (4 * (K + 1))) (by positivity)
    have hc := isCc_corr hf.isCc hp.isCc
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hμ.and (hKR.and (Metric.tendsto_nhds.1 (hB f p hf hp) (η / 4) (by positivity))))
    have hd (R : ℝ) (hR : N ≤ R) : |∫ z, ψ z ∂μ R - B f p| < η / 2 := by
      obtain ⟨i1, i2, i3⟩ := hN R hR
      have a1 := abs_integral_sub_le (μ R) (hc.integrable' (μ R)) (hψ.integrable' (μ R)) e1 e2
      have a2 : η / (4 * (K + 1)) * (μ R).real (Metric.closedBall 0 A) ≤ η / (4 * (K + 1)) * (K + 1) := by gcongr; linarith
      have a3 : η / (4 * (K + 1)) * (K + 1) = η / 4 := by field_simp
      rw [Real.dist_eq] at i3
      rw [abs_sub_comm] at a1
      linarith [abs_sub_le (∫ z, ψ z ∂μ R) (∫ z, corr f p z ∂μ R) (B f p)]
    refine ⟨N, fun R hR => ?_⟩
    have b1 := hd R hR
    have b2 := hd N le_rfl
    rw [abs_sub_comm] at b2
    rw [Real.dist_eq]
    linarith [abs_sub_le (∫ z, ψ z ∂μ R) (B f p) (∫ z, ψ z ∂μ N)]
  choose L hL using key
  have hi (ψ : C_c(Space, ℝ)) : ∀ᶠ R in atTop, Integrable ψ (μ R) := hμ.mono fun R hR => ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
  let Λ₀ : C_c(Space, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun u v => tendsto_nhds_unique (hL (u + v)) (((hL u).add (hL v)).congr' (by
        filter_upwards [hi u, hi v] with R h1 h2
        exact (integral_add h1 h2).symm))
      map_smul' := fun c u => tendsto_nhds_unique (hL (c • u)) (((hL u).const_mul c).congr fun R => (integral_const_mul c _).symm) }
  let Λ : C_c(Space, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ Λ₀ fun u hu => ge_of_tendsto' (hL u) fun R => integral_nonneg fun z => hu z
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun ψ hψ => ?_⟩
  have h1 := RealRMK.integral_rieszMeasure Λ ⟨⟨ψ, hψ.1⟩, hψ.2⟩
  have h2 := hL ⟨⟨ψ, hψ.1⟩, hψ.2⟩
  change Tendsto _ _ (𝓝 (Λ ⟨⟨ψ, hψ.1⟩, hψ.2⟩)) at h2
  rw [← h1] at h2
  exact h2

end Phi44Eps.Proofs.LimitCov
