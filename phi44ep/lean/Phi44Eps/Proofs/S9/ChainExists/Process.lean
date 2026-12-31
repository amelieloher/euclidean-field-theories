module

public import Phi44Eps.Defs.S9.Chain
import Phi44Eps.Proofs.Foundations.SmoothNoise.Modification
import Phi44Eps.Proofs.Foundations.SmoothNoise.Targets
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# A Gaussian noise with continuous paths from vectors of a Hilbert space

Let `v r x`, `r > 0`, be vectors of a separable Hilbert space, for sites `x` of a countable set. The isonormal process at these vectors is a centred Gaussian process with the
covariance `⟨v r x, v r' y⟩`. If `‖v s x - v t x‖² ≤ L |s - t|` locally in `(0,∞)`, the fourth moments of the increments are at most `C |s - t|²`, so by the criterion of
Kolmogorov and Chentsov there is a version with continuous paths `r ↦ ζ_r(x)`. The fourth moment of a Gaussian variable is taken from `Foundations/InteractionWeight/Noise`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace Phi44Eps.Proofs.ChainExists

/-! ### The fourth moment -/

private noncomputable def gaussFour : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (z ^ 4) ∂gaussianReal 0 1

private theorem gaussFour_ne_top : gaussFour ≠ ⊤ := by
  have h := ((memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by norm_num)).lintegral_lt_top
  refine (lt_of_le_of_lt (lintegral_mono fun z => ?_) h).ne
  simp only [id, Real.norm_eq_abs, pow_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

private theorem lintegral_pow_four_gaussian (v : ℝ≥0) :
    ∫⁻ z, ENNReal.ofReal (z ^ 4) ∂gaussianReal 0 v = ENNReal.ofReal ((v : ℝ) ^ 2) * gaussFour := by
  have h1 : gaussianReal 0 v = (gaussianReal 0 1).map (√(v : ℝ) * ·) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp
  rw [h1, lintegral_map (by fun_prop) (by fun_prop), gaussFour, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  rw [← ENNReal.ofReal_mul (by positivity), mul_pow, show (√(v : ℝ)) ^ 4 = (√(v : ℝ) ^ 2) ^ 2 by ring, Real.sq_sqrt v.coe_nonneg]

private theorem lintegral_edist_pow_four {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hG : HasGaussianLaw (fun ω => X ω - Y ω) P) (h0 : ∫ ω, (X ω - Y ω) ∂P = 0) {V : ℝ} (hV : ∫ ω, (X ω - Y ω) ^ 2 ∂P ≤ V) :
    ∫⁻ ω, edist (X ω) (Y ω) ^ (4 : ℝ) ∂P ≤ ENNReal.ofReal (gaussFour.toReal * V ^ 2) := by
  have h (ω : Ω) : edist (X ω) (Y ω) ^ (4 : ℝ) = ENNReal.ofReal ((X ω - Y ω) ^ 4) := by
    rw [edist_dist, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow dist_nonneg, Real.dist_eq, ← abs_pow,
      abs_of_nonneg (by positivity)]
  have hvar : Var[fun ω => X ω - Y ω; P] = ∫ ω, (X ω - Y ω) ^ 2 ∂P := variance_of_integral_eq_zero hG.aemeasurable h0
  have hnn : 0 ≤ ∫ ω, (X ω - Y ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have hlaw := hG.map_eq_gaussianReal
  rw [h0, hvar] at hlaw
  simp_rw [h]
  rw [← lintegral_map (f := fun z => ENNReal.ofReal (z ^ 4)) (g := fun ω => X ω - Y ω) (by fun_prop) (hX.sub hY), hlaw, lintegral_pow_four_gaussian, mul_comm,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal gaussFour_ne_top, Real.coe_toNNReal _ hnn]
  gcongr

/-! ### The noise -/

private theorem cov_congr {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X X' Y Y' : Ω → ℝ} (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') : cov[X, Y; P] = cov[X', Y'; P] := by
  rw [covariance, covariance, integral_congr_ae hX, integral_congr_ae hY]
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω h h'
  rw [h, h']

/-- The noise with the covariance `⟨v r x, v r' y⟩` and with continuous paths. -/
theorem exists_noise {X : Type} [Countable X] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (v : ℝ → X → E) (C : ℝ → ℝ → X → X → ℝ) (S : Set ℝ) (hS : S ⊆ Ioi 0) (hC : ∀ r ∈ S, ∀ r' ∈ S, ∀ x y, ⟪v r x, v r' y⟫_ℝ = C r r' x y)
    (hloc : ∀ x, ∀ a : ℝ, 0 < a → ∃ ρ > 0, ∃ L ≥ 0, ∀ s t : ℝ, 0 < s → 0 < t → |s - a| < ρ → |t - a| < ρ → ‖v s x - v t x‖ ^ 2 ≤ L * |s - t|) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ζ : ℝ → Ω → X → ℝ), IsProbabilityMeasure P ∧ (∀ r, Measurable (ζ r)) ∧ IsGaussianNoise S C ζ P := by
  classical
  obtain ⟨Ω, mΩ, P, ξ, hP, hm, hG, h0, hcov, -⟩ := isonormalProcess E
  let D : Set (Fin 1 → ℝ) := {t | 0 < t 0}
  have hD : IsOpen D := isOpen_lt continuous_const (continuous_apply 0)
  have hL2 (h : E) : MemLp (ξ h) 2 P := (hG.hasGaussianLaw_eval h).memLp_two
  have hsq (h h' : E) : ∫ ω, (ξ h ω - ξ h' ω) ^ 2 ∂P = ‖h - h'‖ ^ 2 := by
    have e (ω : Ω) : (ξ h ω - ξ h' ω) ^ 2 = ξ h ω * ξ h ω - 2 * (ξ h ω * ξ h' ω) + ξ h' ω * ξ h' ω := by ring
    have i1 (a b : E) : Integrable (fun ω => ξ a ω * ξ b ω) P := (hL2 a).integrable_mul (hL2 b)
    simp_rw [e]
    rw [integral_add (f := fun ω => ξ h ω * ξ h ω - 2 * (ξ h ω * ξ h' ω)) ((i1 h h).sub ((i1 h h').const_mul 2)) (i1 h' h'), integral_sub (i1 h h) ((i1 h h').const_mul 2), integral_const_mul, hcov, hcov, hcov,
      norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hY (x : X) : ∃ Y : Ω → C(D, ℝ), Measurable Y ∧ ∀ t, (fun ω => Y ω t) =ᵐ[P] ξ (v (t.1 0) x) := by
    refine SmoothNoise.exists_continuous_version_of_isOpen 1 D hD ℝ Ω P (fun t => ξ (v (t.1 0) x)) (fun t => hm _) fun a => ?_
    obtain ⟨ρ, hρ, L, hL, h⟩ := hloc x (a.1 0) a.2
    refine ⟨ρ, 4, 1, gaussFour.toReal * L ^ 2, hρ, by norm_num, one_pos, by positivity, fun s t hs ht => ?_⟩
    have hs' : |s.1 0 - a.1 0| < ρ := (dist_le_pi_dist s.1 a.1 0).trans_lt hs
    have ht' : |t.1 0 - a.1 0| < ρ := (dist_le_pi_dist t.1 a.1 0).trans_lt ht
    have hst : |s.1 0 - t.1 0| ≤ dist s.1 t.1 := dist_le_pi_dist s.1 t.1 0
    refine (lintegral_edist_pow_four (hm _) (hm _) hG.hasGaussianLaw_fun_sub ?_ ((hsq _ _).le.trans (h _ _ s.2 t.2 hs' ht'))).trans (ENNReal.ofReal_le_ofReal ?_)
    · rw [integral_sub ((hL2 _).integrable one_le_two) ((hL2 _).integrable one_le_two), h0, h0, sub_zero]
    · rw [Nat.cast_one, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, mul_pow, ← mul_assoc]
      gcongr
  choose Y hYm hYe using hY
  let ζ : ℝ → Ω → X → ℝ := fun r ω x => if hr : 0 < r then Y x ω ⟨fun _ => r, hr⟩ else 0
  have hζ (r : ℝ) (hr : 0 < r) (x : X) : (fun ω => ζ r ω x) =ᵐ[P] ξ (v r x) := by
    simpa only [ζ, dite_eq_left hr] using hYe x ⟨fun _ => r, hr⟩
  refine ⟨Ω, mΩ, P, ζ, hP, fun r => Measurable.of_eval fun x => ?_, ⟨?_, fun r hr x => ?_, fun r hr r' hr' x y => ?_, ae_of_all _ fun ω x => ?_⟩⟩
  · by_cases hr : 0 < r
    · simp only [ζ, dite_eq_left hr]
      exact (continuous_eval_const (F := C(D, ℝ)) (⟨fun _ => r, hr⟩ : D)).measurable.comp (hYm x)
    · simpa only [ζ, dite_eq_right hr] using measurable_const
  · exact (hG.comp_right fun p : S × X => v p.1 p.2).congr fun p => (hζ p.1 (hS p.1.2) p.2).symm
  · rw [integral_congr_ae (hζ r (hS hr) x), h0]
  · rw [cov_congr (hζ r (hS hr) x) (hζ r' (hS hr') y), covariance_eq_sub (hL2 _) (hL2 _), h0, h0, zero_mul, sub_zero, ← hC r hr r' hr' x y, ← hcov]
    rfl
  · refine ContinuousOn.mono ?_ hS
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun r : Ioi (0 : ℝ) => (⟨fun _ => r.1, r.2⟩ : D) := by fun_prop
    refine ((Y x ω).continuous.comp hc).congr fun r => ?_
    simp only [ζ, Set.domRestrict_apply, Function.comp_apply]
    rw [dite_eq_left (show (0 : ℝ) < r from r.2)]

end Phi44Eps.Proofs.ChainExists
