module

public import Phi44Eps.Proofs.S10.Evolution.Regular
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S10.Calculus.Transport
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Weakly continuous families of measures on configurations

A family of signed measures with bounded norms `‖·‖₁` that is continuous against the test functions of the evolution (`IsWeakFamily`). The dilations in the evolution (paper, line 3614) make the test functions
depend on the length, and the derivative `z·∇F` is not bounded. Both are controlled by the moments: `z·∇F` is a limit of difference quotients, which are test functions, uniformly with respect to the
weight `(1 + diam z)^400`.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology Uniformity

namespace Phi44Eps.Proofs.KernelEvolution

open KernelNorm

variable {m : ℕ}

/-! ### The weight -/

/-- The weight `(1 + diam z)^400`, as a real number. -/
@[irreducible] public def momentWeight (z : Fin m → Space) : ℝ := (1 + configDiam z) ^ 400

private theorem one_le_base (z : Fin m → Space) : 1 ≤ 1 + configDiam z := le_add_of_nonneg_right (configDiam_nonneg z)

public theorem one_le_momentWeight (z : Fin m → Space) : 1 ≤ momentWeight z := by
  unfold momentWeight
  exact one_le_pow₀ (one_le_base z)

public theorem diam_le_momentWeight (z : Fin m → Space) : configDiam z ≤ momentWeight z := by
  unfold momentWeight
  exact (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (one_le_base z) (by decide))

private theorem diam_sq_le_momentWeight (z : Fin m → Space) : configDiam z ^ 2 ≤ momentWeight z := by
  unfold momentWeight
  exact (pow_le_pow_left₀ (configDiam_nonneg z) (le_add_of_nonneg_left zero_le_one) 2).trans (pow_le_pow_right₀ (one_le_base z) (by decide))

private theorem continuous_momentWeight : Continuous (momentWeight : (Fin m → Space) → ℝ) := by
  unfold momentWeight
  exact (continuous_const.add continuous_configDiam).pow 400

private theorem lintegral_momentWeight (μ : Measure (Fin m → Space)) : ∫⁻ z, ENNReal.ofReal (momentWeight z) ∂μ = configNormOne μ := by
  unfold momentWeight
  rfl

public theorem integrable_of_momentWeight {μ : SignedMeasure (Fin m → Space)} {A K : ℝ} (hμ : configNormOne μ.variation ≤ ENNReal.ofReal A) {φ : (Fin m → Space) → ℝ}
    (hφ : Continuous φ) (h : ∀ z, |φ z| ≤ K * momentWeight z) : Integrable φ μ.variation := by
  have h1 : Integrable (momentWeight : (Fin m → Space) → ℝ) μ.variation := by
    refine ⟨continuous_momentWeight.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => zero_le_one.trans (one_le_momentWeight z)), lintegral_momentWeight]
    exact hμ.trans_lt ENNReal.ofReal_lt_top
  exact (h1.const_mul K).mono' hφ.aestronglyMeasurable (Eventually.of_forall h)

public theorem abs_integral_le_momentWeight {μ : SignedMeasure (Fin m → Space)} {A K : ℝ} (hA : 0 ≤ A) (hμ : configNormOne μ.variation ≤ ENNReal.ofReal A) (hK : 0 ≤ K)
    {φ : (Fin m → Space) → ℝ} (h : ∀ z, |φ z| ≤ K * momentWeight z) : |∫ᵛ z, φ z ∂•μ| ≤ K * A := by
  have h1 : ‖∫ᵛ z, φ z ∂•μ‖ₑ ≤ ENNReal.ofReal (K * A) := by
    refine (enorm_integral_le μ φ).trans ?_
    calc ∫⁻ z, ‖φ z‖ₑ ∂μ.variation ≤ ∫⁻ z, ENNReal.ofReal K * ENNReal.ofReal (momentWeight z) ∂μ.variation := by
          refine lintegral_mono fun z => ?_
          rw [← ENNReal.ofReal_mul hK, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (h z)
      _ = ENNReal.ofReal K * configNormOne μ.variation := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_momentWeight]
      _ ≤ _ := by rw [ENNReal.ofReal_mul hK]; exact mul_le_mul_right hμ _
  rw [← ofReal_norm] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK hA)).1 h1

/-! ### Dilated and translated test functions -/

section Tests

variable {F : (Fin m → Space) → ℝ} {B L : ℝ}

private theorem IsRegularTest.hasFDerivAt (hF : IsRegularTest F B L) (z : Fin m → Space) : HasFDerivAt F (fderiv ℝ F z) z :=
  ((hF.contDiff.differentiable one_ne_zero).differentiableAt).hasFDerivAt

private theorem IsRegularTest.fderiv_add (hF : IsRegularTest F B L) (z : Fin m → Space) (c : Space) : fderiv ℝ F (z + fun _ => c) = fderiv ℝ F z := by
  rw [← fderiv_comp_add_right]
  congr 1
  funext y
  exact hF.translate y c

private theorem IsRegularTest.fderiv_const (hF : IsRegularTest F B L) (z : Fin m → Space) (c : Space) : fderiv ℝ F z (fun _ => c) = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => z + t • fun _ : Fin m => c) (fun _ : Fin m => c) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const fun _ : Fin m => c).const_add z
  have h2 : HasFDerivAt F (fderiv ℝ F z) (z + (0 : ℝ) • fun _ : Fin m => c) := by simpa using hF.hasFDerivAt z
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  have h4 : (F ∘ fun t : ℝ => z + t • fun _ : Fin m => c) = fun _ => F z := funext fun t => hF.translate z (t • c)
  rw [h4] at h3
  exact h3.unique (hasDerivAt_const _ _)

/-- The configuration with the point `j` at the origin. -/
private def pinAt (j : Fin m) (z : Fin m → Space) : Fin m → Space := fun i => z i - z j

private theorem norm_pinAt_le (j : Fin m) (z : Fin m → Space) : ‖pinAt j z‖ ≤ configDiam z :=
  (pi_norm_le_iff_of_nonneg (configDiam_nonneg z)).2 fun i => dist_le_configDiam z i j

private theorem eq_pinAt (j : Fin m) (z : Fin m → Space) : z = pinAt j z + fun _ => z j := by
  funext i
  simp [pinAt]

private theorem smul_eq_pinAt (j : Fin m) (s : ℝ) (z : Fin m → Space) : s • z = s • pinAt j z + fun _ => s • z j := by
  conv_lhs => rw [eq_pinAt j z, smul_add]
  rfl

/-- Taylor's formula for a dilation, with an error that is bounded by the weight. -/
public theorem IsRegularTest.dilate_taylor (hm : 1 ≤ m) (hF : IsRegularTest F B L) (s s' : ℝ) (z : Fin m → Space) :
    |F (s' • z) - F (s • z) - (s' - s) * fderiv ℝ F (s • z) z| ≤ L * (s' - s) ^ 2 * momentWeight z := by
  let j : Fin m := ⟨0, hm⟩
  let y := pinAt j z
  have e (t : ℝ) : F (t • z) = F (t • y) := by rw [smul_eq_pinAt j]; exact hF.translate _ _
  have e1 : fderiv ℝ F (s • z) z = fderiv ℝ F (s • y) y := by
    have h1 : fderiv ℝ F (s • z) = fderiv ℝ F (s • y) := by rw [smul_eq_pinAt j s z, hF.fderiv_add]
    have h2 : fderiv ℝ F (s • y) z = fderiv ℝ F (s • y) (y + fun _ => z j) := congrArg _ (eq_pinAt j z)
    rw [h1, h2, map_add, hF.fderiv_const, add_zero]
  have h1 : s' • y - s • y = (s' - s) • y := (sub_smul _ _ _).symm
  have h2 := (convex_closedBall (s • y) ‖s' • y - s • y‖).norm_image_sub_le_of_norm_hasFDerivWithin_le' (𝕜 := ℝ) (f := F) (φ := fderiv ℝ F (s • y))
    (C := L * ‖s' • y - s • y‖) (fun x _ => (hF.hasFDerivAt x).hasFDerivWithinAt)
    (fun x hx => (hF.lipschitz x _).trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hx) hF.lip_nonneg))
    (Metric.mem_closedBall_self (norm_nonneg _)) (mem_closedBall_iff_norm.2 le_rfl)
  rw [e, e, e1]
  rw [h1, map_smul, smul_eq_mul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs] at h2
  refine h2.trans ?_
  have h3 : ‖y‖ ^ 2 ≤ momentWeight z := (pow_le_pow_left₀ (norm_nonneg _) (norm_pinAt_le j z) 2).trans (diam_sq_le_momentWeight z)
  calc L * (|s' - s| * ‖y‖) * (|s' - s| * ‖y‖) = L * |s' - s| ^ 2 * ‖y‖ ^ 2 := by ring
    _ = L * (s' - s) ^ 2 * ‖y‖ ^ 2 := by rw [sq_abs]
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (mul_nonneg hF.lip_nonneg (sq_nonneg _))

/-- Dilations and displacements change a test function by a small multiple of the weight. -/
private theorem IsRegularTest.dilate_sub (hm : 1 ≤ m) (hF : IsRegularTest F B L) (s s' : ℝ) (v v' z : Fin m → Space) :
    |F (s' • z - v') - F (s • z - v)| ≤ B * (|s' - s| + ‖v' - v‖) * momentWeight z := by
  let j : Fin m := ⟨0, hm⟩
  let y := pinAt j z
  have e (t : ℝ) (w : Fin m → Space) : F (t • z - w) = F (t • y - w) := by
    rw [smul_eq_pinAt j, add_sub_right_comm]
    exact hF.translate _ _
  have h2 := (convex_univ (𝕜 := ℝ) (E := Fin m → Space)).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := F) (C := B)
    (fun x _ => (hF.hasFDerivAt x).hasFDerivWithinAt) (fun x _ => hF.bound_deriv x) (Set.mem_univ (s • y - v)) (Set.mem_univ (s' • y - v'))
  rw [e, e, ← Real.norm_eq_abs]
  refine h2.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hF.nonneg
  have h3 : s' • y - v' - (s • y - v) = (s' - s) • y - (v' - v) := by rw [sub_smul]; abel
  rw [h3, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (le_mul_of_one_le_right (norm_nonneg _) (one_le_momentWeight z)))
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((norm_pinAt_le j z).trans (diam_le_momentWeight z)) (abs_nonneg _)

public theorem IsRegularTest.isEvolutionTest_dilate (hF : IsRegularTest F B L) (s : ℝ) (v : Fin m → Space) : IsEvolutionTest fun z => F (s • z - v) where
  contDiff := hF.contDiff.comp ((contDiff_const_smul s).sub contDiff_const)
  bounded := by
    refine ⟨max B (|s| * B), fun z => ⟨(hF.bound _).trans (le_max_left _ _), ?_⟩⟩
    have h1 : HasFDerivAt (fun z : Fin m → Space => s • z - v) (s • ContinuousLinearMap.id ℝ (Fin m → Space)) z := ((hasFDerivAt_id z).const_smul s).sub_const v
    have h2 := (hF.hasFDerivAt (s • z - v)).comp z h1
    rw [show (fun z => F (s • z - v)) = F ∘ fun z => s • z - v from rfl, h2.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hF.bound_deriv _) (abs_nonneg s)).trans (le_max_right _ _)
  translate z c := by
    have h : (s • fun i => z i + c) - v = fun i => (s • z - v) i + s • c := by
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_add]
      abel
    rw [h]
    exact hF.translate _ _

public theorem IsRegularTest.fderiv_dilate (hF : IsRegularTest F B L) (s : ℝ) (z : Fin m → Space) : fderiv ℝ (fun z => F (s • z)) z z = s * fderiv ℝ F (s • z) z := by
  have h1 : HasFDerivAt (fun z : Fin m → Space => s • z) (s • ContinuousLinearMap.id ℝ (Fin m → Space)) z := (hasFDerivAt_id z).const_smul s
  have h2 := (hF.hasFDerivAt (s • z)).comp z h1
  rw [show (fun z => F (s • z)) = F ∘ fun z => s • z from rfl, h2.fderiv]
  simp

end Tests

/-! ### Weakly continuous families -/

/-- A family of measures with the bound `A` for `‖·‖₁` that is continuous against the test functions of the evolution. -/
public structure IsWeakFamily (μ : ℝ → SignedMeasure (Fin m → Space)) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  bound : ∀ r, configNormOne (μ r).variation ≤ ENNReal.ofReal A
  continuous : ∀ F : (Fin m → Space) → ℝ, IsEvolutionTest F → Continuous fun r => ∫ᵛ z, F z ∂•(μ r)

section Family

variable {μ : ℝ → SignedMeasure (Fin m → Space)} {A : ℝ} {F : (Fin m → Space) → ℝ} {B L : ℝ}

private theorem IsRegularTest.integrable_dilate (hF : IsRegularTest F B L) (ν : SignedMeasure (Fin m → Space)) (s : ℝ) (v : Fin m → Space) :
    ν.Integrable fun z => F (s • z - v) := by
  have := isFiniteMeasure_variation ν
  have h : Integrable (fun z => F (s • z - v)) ν.variation :=
    Integrable.of_bound (hF.isEvolutionTest_dilate s v).contDiff.continuous.aestronglyMeasurable B (Eventually.of_forall fun z => hF.bound _)
  simpa [VectorMeasure.Integrable] using h

/-- The integrals of dilated and displaced test functions are continuous in the length and the displacement. -/
public theorem IsWeakFamily.continuous_dilate (hm : 1 ≤ m) (hμ : IsWeakFamily μ A) (hF : IsRegularTest F B L) {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous fun p : ℝ × (Fin m → Space) => ∫ᵛ z, F (σ p.1 • z - p.2) ∂•(μ p.1) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  have h1 : Tendsto (fun p : ℝ × (Fin m → Space) => ∫ᵛ z, F (σ p₀.1 • z - p₀.2) ∂•(μ p.1)) (𝓝 p₀) (𝓝 (∫ᵛ z, F (σ p₀.1 • z - p₀.2) ∂•(μ p₀.1))) :=
    ((hμ.continuous _ (hF.isEvolutionTest_dilate _ _)).comp continuous_fst).continuousAt
  have h2 : Tendsto (fun p : ℝ × (Fin m → Space) => (∫ᵛ z, F (σ p.1 • z - p.2) ∂•(μ p.1)) - ∫ᵛ z, F (σ p₀.1 • z - p₀.2) ∂•(μ p.1)) (𝓝 p₀) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun p => B * (|σ p.1 - σ p₀.1| + ‖p.2 - p₀.2‖) * A) (fun p => ?_) ?_
    · rw [← VectorMeasure.integral_fun_sub (hF.integrable_dilate _ _ _) (hF.integrable_dilate _ _ _)]
      exact abs_integral_le_momentWeight hμ.nonneg (hμ.bound _) (mul_nonneg hF.nonneg (by positivity)) fun z => hF.dilate_sub hm _ _ _ _ z
    · have hc : Continuous fun p : ℝ × (Fin m → Space) => B * (|σ p.1 - σ p₀.1| + ‖p.2 - p₀.2‖) * A := by fun_prop
      simpa using hc.tendsto p₀
  have h3 := h2.add h1
  simp only [sub_add_cancel, zero_add] at h3
  exact h3

private theorem IsRegularTest.integrable_deriv (hm : 1 ≤ m) (hF : IsRegularTest F B L) {ν : SignedMeasure (Fin m → Space)} (hν : configNormOne ν.variation ≤ ENNReal.ofReal A) (s : ℝ) :
    ν.Integrable fun z => fderiv ℝ F (s • z) z := by
  have hc : Continuous fun z : Fin m → Space => fderiv ℝ F (s • z) z := by
    have h1 : Continuous fun z : Fin m → Space => fderiv ℝ F (s • z) := (hF.contDiff.continuous_fderiv one_ne_zero).comp (continuous_const_smul s)
    exact h1.clm_apply continuous_id
  have h : Integrable (fun z => fderiv ℝ F (s • z) z) ν.variation := by
    refine integrable_of_momentWeight hν (K := 2 * B + L) hc fun z => ?_
    have h1 := hF.dilate_taylor hm s (s + 1) z
    rw [add_sub_cancel_left, one_mul, one_pow, mul_one] at h1
    have h2 := abs_sub_abs_le_abs_sub (fderiv ℝ F (s • z) z) (F ((s + 1) • z) - F (s • z))
    rw [abs_sub_comm (fderiv ℝ F (s • z) z)] at h2
    have h3 := abs_sub (F ((s + 1) • z)) (F (s • z))
    have h4 := mul_le_mul_of_nonneg_left (one_le_momentWeight z) (mul_nonneg zero_le_two hF.nonneg)
    linarith only [h1, h2, h3, h4, hF.bound ((s + 1) • z), hF.bound (s • z)]
  simpa [VectorMeasure.Integrable] using h

private theorem IsRegularTest.integrable_quotient (hF : IsRegularTest F B L) (ν : SignedMeasure (Fin m → Space)) (s s' : ℝ) :
    ν.Integrable fun z => F (s' • z) - F (s • z) := by
  have h (t : ℝ) : ν.Integrable fun z => F (t • z) := by simpa using hF.integrable_dilate ν t 0
  exact (h s').fun_sub (h s)

/-- The derivative in the direction of the dilation, integrated, is approximated by the difference quotient. -/
private theorem IsWeakFamily.quotient_bound (hm : 1 ≤ m) (hμ : IsWeakFamily μ A) (hF : IsRegularTest F B L) (s s' r : ℝ) :
    |(∫ᵛ z, (F (s' • z) - F (s • z)) ∂•(μ r)) - (s' - s) * ∫ᵛ z, fderiv ℝ F (s • z) z ∂•(μ r)| ≤ L * (s' - s) ^ 2 * A := by
  have h1 : (μ r).Integrable fun z => (s' - s) • fderiv ℝ F (s • z) z := (hF.integrable_deriv hm (hμ.bound r) s).fun_smul _
  rw [← smul_eq_mul (s' - s), ← VectorMeasure.integral_fun_smul, ← VectorMeasure.integral_fun_sub (hF.integrable_quotient _ s s') h1]
  exact abs_integral_le_momentWeight hμ.nonneg (hμ.bound r) (mul_nonneg hF.lip_nonneg (sq_nonneg _)) fun z => hF.dilate_taylor hm s s' z

/-- The integrals of `z·∇F` are continuous in the length, although this function is not bounded. -/
private theorem IsWeakFamily.continuous_deriv (hm : 1 ≤ m) (hμ : IsWeakFamily μ A) (hF : IsRegularTest F B L) (s : ℝ) :
    Continuous fun r => ∫ᵛ z, fderiv ℝ F (s • z) z ∂•(μ r) := by
  refine continuous_of_uniform_approx_of_continuous fun U hU => ?_
  obtain ⟨ε, hε, hU⟩ := Metric.mem_uniformity_dist.1 hU
  have hLA : 0 ≤ L * A := mul_nonneg hF.lip_nonneg hμ.nonneg
  let η : ℝ := ε / (L * A + 1)
  have hη : 0 < η := div_pos hε (by linarith only [hLA])
  refine ⟨fun r => η⁻¹ * ∫ᵛ z, (F ((s + η) • z) - F (s • z)) ∂•(μ r), ?_, fun r => hU ?_⟩
  · have h (t : ℝ) : Continuous fun r => ∫ᵛ z, F (t • z) ∂•(μ r) := by simpa using hμ.continuous _ (hF.isEvolutionTest_dilate t 0)
    have h' (t r : ℝ) : (μ r).Integrable fun z => F (t • z) := by simpa using hF.integrable_dilate (μ r) t 0
    simp only [VectorMeasure.integral_fun_sub (h' _ _) (h' _ _)]
    exact continuous_const.mul ((h _).sub (h _))
  · have h1 := hμ.quotient_bound hm hF s (s + η) r
    rw [add_sub_cancel_left] at h1
    set X := ∫ᵛ z, (F ((s + η) • z) - F (s • z)) ∂•(μ r)
    set Y := ∫ᵛ z, fderiv ℝ F (s • z) z ∂•(μ r)
    rw [dist_comm, Real.dist_eq, show η⁻¹ * X - Y = η⁻¹ * (X - η * Y) by rw [mul_sub, inv_mul_cancel_left₀ hη.ne'], abs_mul, abs_of_pos (inv_pos.2 hη)]
    calc η⁻¹ * |X - η * Y| ≤ η⁻¹ * (L * η ^ 2 * A) := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hη).le
      _ = η * (L * A) := by field_simp
      _ < η * (L * A + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hη
      _ = ε := div_mul_cancel₀ _ (by linarith only [hLA])

/-- **The derivative in the length of the integral of a dilated test function**: the derivative of the family against the fixed function, plus the integral of the derivative of the dilation. -/
public theorem IsWeakFamily.hasDeriv_dilate (hm : 1 ≤ m) (hμ : IsWeakFamily μ A) (hF : IsRegularTest F B L) {R r₀ d : ℝ} {S : Set ℝ}
    (hd : HasDerivWithinAt (fun r => ∫ᵛ z, F ((r₀ / R) • z) ∂•(μ r)) d S r₀) :
    HasDerivWithinAt (fun r => ∫ᵛ z, F ((r / R) • z) ∂•(μ r)) (d + R⁻¹ * ∫ᵛ z, fderiv ℝ F ((r₀ / R) • z) z ∂•(μ r₀)) S r₀ := by
  let D : ℝ → ℝ := fun r => ∫ᵛ z, fderiv ℝ F ((r₀ / R) • z) z ∂•(μ r)
  let G : ℝ → ℝ := fun r => ∫ᵛ z, (F ((r / R) • z) - F ((r₀ / R) • z)) ∂•(μ r)
  have h' (t r : ℝ) : (μ r).Integrable fun z => F (t • z) := by simpa using hF.integrable_dilate (μ r) t 0
  have hG0 : G r₀ = 0 := by simp [G]
  have hG : HasDerivWithinAt G (R⁻¹ * D r₀) S r₀ := by
    rw [hasDerivWithinAt_iff_isLittleO]
    have e (r : ℝ) : G r - G r₀ - (r - r₀) • (R⁻¹ * D r₀) = (G r - (r / R - r₀ / R) * D r) + (r - r₀) * (R⁻¹ * (D r - D r₀)) := by
      rw [hG0, smul_eq_mul]
      ring
    simp only [e]
    refine Asymptotics.IsLittleO.add ?_ ?_
    · have h1 : (fun r => G r - (r / R - r₀ / R) * D r) =O[𝓝[S] r₀] fun r => (r - r₀) ^ 2 := by
        refine Asymptotics.IsBigO.of_bound (L * (R⁻¹) ^ 2 * A) (Eventually.of_forall fun r => ?_)
        have h2 := hμ.quotient_bound hm hF (r₀ / R) (r / R) r
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (r - r₀))]
        refine h2.trans_eq ?_
        ring
      refine h1.trans_isLittleO ?_
      have h3 : (fun r : ℝ => (r - r₀) ^ 2) = fun r => (r - r₀) * (r - r₀) := funext fun r => sq _
      rw [h3]
      have h4 : (fun r : ℝ => r - r₀) =o[𝓝[S] r₀] fun _ => (1 : ℝ) := by
        rw [Asymptotics.isLittleO_one_iff]
        have : Continuous fun r : ℝ => r - r₀ := by fun_prop
        simpa using (this.tendsto r₀).mono_left nhdsWithin_le_nhds
      simpa using h4.mul_isBigO (Asymptotics.isBigO_refl (fun r : ℝ => r - r₀) (𝓝[S] r₀))
    · have h4 : (fun r => R⁻¹ * (D r - D r₀)) =o[𝓝[S] r₀] fun _ => (1 : ℝ) := by
        rw [Asymptotics.isLittleO_one_iff]
        have hDc : Continuous D := hμ.continuous_deriv hm hF (r₀ / R)
        have : Continuous fun r : ℝ => R⁻¹ * (D r - D r₀) := by fun_prop
        simpa using (this.tendsto r₀).mono_left nhdsWithin_le_nhds
      simpa using (Asymptotics.isBigO_refl (fun r : ℝ => r - r₀) (𝓝[S] r₀)).mul_isLittleO h4
  have h1 := hd.fun_add hG
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_) ?_
  · simp only [G]
    rw [VectorMeasure.integral_fun_sub (h' _ _) (h' _ _)]
    ring
  · simp only [G]
    rw [VectorMeasure.integral_fun_sub (h' _ _) (h' _ _)]
    ring

end Family

end Phi44Eps.Proofs.KernelEvolution
