module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Equality of laws: limits and linear combinations

Paper `paper/phi44eps.tex`, line 3936. Two facts are used to pass from the increments between two lengths to the process: the equality of two laws is preserved under limits in the mean
(`map_eq_of_limit`), and a process whose finite linear combinations have the laws of those of a Gaussian process is Gaussian, with the same means and covariances (`gaussian_of_combinations`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ObsInnovation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private theorem enorm_exp_sub_le (θ y u : ℝ) :
    ‖Complex.exp ((θ : ℂ) * ((y - u : ℝ) : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * (y : ℂ) * Complex.I)‖ₑ ≤ ‖θ‖ₑ * ‖u‖ₑ := by
  have h1 : Complex.exp ((θ : ℂ) * ((y - u : ℝ) : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * (y : ℂ) * Complex.I) =
      Complex.exp (((θ * y : ℝ) : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((-(θ * u) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2 <;> push_cast <;> ring
  rw [h1, ← enorm_mul, ← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (norm_neg _)

/-- The characteristic functions converge under convergence in the mean. -/
private theorem tendsto_charFun {Y : Ω → ℝ} (hY : AEMeasurable Y P) {U : ℕ → Ω → ℝ} (hU : ∀ n, AEMeasurable (U n) P) (h : Tendsto (fun n => ∫⁻ ω, ‖U n ω‖ₑ ∂P) atTop (𝓝 0)) (θ : ℝ) :
    Tendsto (fun n => charFun (P.map fun ω => Y ω - U n ω) θ) atTop (𝓝 (charFun (P.map Y) θ)) := by
  have e {W : Ω → ℝ} (hW : AEMeasurable W P) : charFun (P.map W) θ = ∫ ω, Complex.exp ((θ : ℂ) * (W ω : ℂ) * Complex.I) ∂P := by
    rw [charFun_apply_real, integral_map hW (by fun_prop)]
  have hm {W : Ω → ℝ} (hW : AEMeasurable W P) : AEStronglyMeasurable (fun ω => Complex.exp ((θ : ℂ) * (W ω : ℂ) * Complex.I)) P := by
    have h1 : Measurable fun w : ℝ => Complex.exp ((θ : ℂ) * (w : ℂ) * Complex.I) := by fun_prop
    exact (h1.comp_aemeasurable hW).aestronglyMeasurable
  have e' (n : ℕ) : charFun (P.map fun ω => Y ω - U n ω) θ = ∫ ω, Complex.exp ((θ : ℂ) * ((Y ω - U n ω : ℝ) : ℂ) * Complex.I) ∂P := e (hY.sub (hU n))
  simp only [e hY, e']
  refine tendsto_integral_of_L1 _ (hm hY) (.of_forall fun n => ?_) ?_
  · refine Integrable.of_bound (hm (W := fun ω => Y ω - U n ω) (hY.sub (hU n))) 1 (.of_forall fun ω => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  · have h1 : Tendsto (fun n => ‖θ‖ₑ * ∫⁻ ω, ‖U n ω‖ₑ ∂P) atTop (𝓝 0) := by
      have h2 := ENNReal.Tendsto.const_mul (a := ‖θ‖ₑ) h (Or.inr enorm_ne_top)
      rwa [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun n => ?_
    dsimp only
    rw [← lintegral_const_mul' _ _ enorm_ne_top]
    exact lintegral_mono fun ω => enorm_exp_sub_le θ (Y ω) (U n ω)

/-- **Equality of laws in the limit.** -/
theorem map_eq_of_limit {Y Z : Ω → ℝ} (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) {U V : ℕ → Ω → ℝ} (hU : ∀ n, AEMeasurable (U n) P) (hV : ∀ n, AEMeasurable (V n) P)
    (hU0 : Tendsto (fun n => ∫⁻ ω, ‖U n ω‖ₑ ∂P) atTop (𝓝 0)) (hV0 : Tendsto (fun n => ∫⁻ ω, ‖V n ω‖ₑ ∂P) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, P.map (fun ω => Y ω - U n ω) = P.map (fun ω => Z ω - V n ω)) : P.map Y = P.map Z := by
  have h1 := (Measure.isProbabilityMeasure_map_iff hY).2 ‹IsProbabilityMeasure P›
  have h2 := (Measure.isProbabilityMeasure_map_iff hZ).2 ‹IsProbabilityMeasure P›
  refine Measure.ext_of_charFun (funext fun θ => ?_)
  exact tendsto_nhds_unique ((tendsto_charFun hY hU hU0 θ).congr' (h.mono fun n hn => by rw [hn])) (tendsto_charFun hZ hV hV0 θ)

/-- The laws of finitely many values, from those of the linear combinations. -/
private theorem map_vector_eq {ι : Type} [Fintype ι] {X Y : ι → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (h : ∀ c : ι → ℝ, P.map (fun ω => ∑ i, c i * Y i ω) = P.map (fun ω => ∑ i, c i * X i ω)) : P.map (fun ω i => Y i ω) = P.map (fun ω i => X i ω) := by
  classical
  have mX : AEMeasurable (fun ω i => X i ω) P := AEMeasurable.of_eval hX
  have mY : AEMeasurable (fun ω i => Y i ω) P := AEMeasurable.of_eval hY
  have h1 := (Measure.isProbabilityMeasure_map_iff mX).2 ‹IsProbabilityMeasure P›
  have h2 := (Measure.isProbabilityMeasure_map_iff mY).2 ‹IsProbabilityMeasure P›
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have hL (v : ι → ℝ) : L v = ∑ i, L (Pi.single i 1) * v i := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  have e {W : ι → Ω → ℝ} (hW : ∀ i, AEMeasurable (W i) P) :
      charFunDual (P.map fun ω i => W i ω) L = ∫ y, Complex.exp ((y : ℂ) * Complex.I) ∂P.map fun ω => ∑ i, L (Pi.single i 1) * W i ω := by
    have h3 : AEMeasurable (fun ω => ∑ i, L (Pi.single i 1) * W i ω) P := Finset.aemeasurable_fun_sum _ fun i _ => (hW i).const_mul _
    rw [charFunDual_apply, integral_map (AEMeasurable.of_eval hW) (by fun_prop), integral_map h3 (by fun_prop)]
    exact integral_congr_ae (.of_forall fun ω => congrArg (fun z : ℝ => Complex.exp ((z : ℂ) * Complex.I)) (hL _))
  rw [e hX, e hY, h]

/-- **A process with the linear combinations of a Gaussian process.** -/
theorem gaussian_of_combinations {T : Type} {X Y : T → Ω → ℝ} (hX : IsGaussianProcess X P) (hmX : ∀ t, AEMeasurable (X t) P) (hmY : ∀ t, AEMeasurable (Y t) P)
    (h : ∀ (ι : Type) [Fintype ι] (p : ι → T) (c : ι → ℝ), P.map (fun ω => ∑ i, c i * Y (p i) ω) = P.map (fun ω => ∑ i, c i * X (p i) ω)) :
    IsGaussianProcess Y P ∧ (∀ t, ∫ ω, Y t ω ∂P = ∫ ω, X t ω ∂P) ∧ ∀ s t, cov[Y s, Y t; P] = cov[X s, X t; P] := by
  have key {ι : Type} [Fintype ι] (p : ι → T) : P.map (fun ω i => Y (p i) ω) = P.map (fun ω i => X (p i) ω) :=
    map_vector_eq (fun i => hmX (p i)) (fun i => hmY (p i)) fun c => h ι p c
  refine ⟨⟨fun I => ⟨AEMeasurable.of_eval fun i => hmY i, ?_⟩⟩, fun t => ?_, fun s t => ?_⟩
  · have h1 := (hX.hasGaussianLaw I).isGaussian_map
    have h2 := key fun i : I => (i : T)
    exact h2 ▸ h1
  · have h1 := key fun _ : Unit => t
    have e {W : T → Ω → ℝ} (hW : ∀ t, AEMeasurable (W t) P) : ∫ ω, W t ω ∂P = ∫ v : Unit → ℝ, v () ∂P.map fun ω _ => W t ω :=
      (integral_map (AEMeasurable.of_eval fun _ => hW t) (measurable_pi_apply _).aestronglyMeasurable).symm
    rw [e hmX, e hmY, h1]
  · have h1 := key fun b : Bool => bif b then s else t
    have e {W : T → Ω → ℝ} (hW : ∀ t, AEMeasurable (W t) P) :
        cov[W s, W t; P] = cov[fun v : Bool → ℝ => v true, fun v => v false; P.map fun ω b => W (bif b then s else t) ω] :=
      (covariance_map_fun (X := fun v : Bool → ℝ => v true) (Y := fun v => v false) (Z := fun ω b => W (bif b then s else t) ω) (measurable_pi_apply _).aestronglyMeasurable (measurable_pi_apply _).aestronglyMeasurable
        (AEMeasurable.of_eval fun _ => hW _)).symm
    rw [e hmX, e hmY, h1]

end Phi44Eps.Proofs.ObsInnovation
