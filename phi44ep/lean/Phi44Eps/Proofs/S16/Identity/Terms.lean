module

public import Phi44Eps.Statements.S16.DiffusionFacts
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Phi44Eps.Proofs.Foundations.Forced.Calculus
import Phi44Eps.Proofs.Foundations.FormDomain.Basic
import Phi44Eps.Proofs.Foundations.FormDomain.WeakGradient
import Phi44Eps.Proofs.S16.Form.Bilinear
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Identity.Joint
import Phi44Eps.Proofs.S16.Identity.Minimizer
import Phi44Eps.Proofs.S16.Laws.Covariance
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.Response.Signs
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# The fast and the slow part of the test vector as functions of `(h_ρ, η)`

Paper `paper/phi44eps.tex`, line 6303. For a measurable vector `v = v(h_ρ)` with `E[|v|²] < ∞` the functions `Y'_v` and `∇U'_v` of the base `(ρ,h_ρ)` have versions that are measurable functions of the pair `(h_ρ,η)`
(`exists_joint`). They are square integrable for the law of the pair, since `E_{ρ,k}[(Y'_v)²]` and `κ'⁻¹ 𝒟_{ρ,k}(U'_v)` are at most `Γ_{κ'}^{ρ,k}[v] ≤ C|v|²` with a constant that does not depend on `k`
(`exists_response_le`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.TwoScale

open ObsForm ObsResponse

variable {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld}

theorem measurable_slow (R : ℝ≥0∞) (h : M.Fld) (κ : ℝ) (b : M.Fld) : Measurable (M.slow R h κ b) := (Lp.stronglyMeasurable (M.slowPair R h κ b).fst).measurable

private theorem measurable_rootInv (M : ObsModel) (R : ℝ≥0∞) (κ : ℝ) : Measurable fun w : EuclideanSpace ℝ (TorusSite M.N) => √κ • ((M.mobilityRoot R)⁻¹ *ᵥ w.ofLp) :=
  ((Continuous.matrix_mulVec (A := fun _ => (M.mobilityRoot R)⁻¹) continuous_const (PiLp.continuous_ofLp 2 _)).const_smul (√κ)).measurable

theorem measurable_slowGrad (R : ℝ≥0∞) (h : M.Fld) (κ : ℝ) (b : M.Fld) : Measurable (M.slowGrad R h κ b) :=
  (measurable_rootInv M R κ).comp (Lp.stronglyMeasurable (M.slowPair R h κ b).snd).measurable

theorem measurable_centred (R : ℝ≥0∞) (h b : M.Fld) : Measurable (M.centred R h b) := by
  unfold ObsModel.centred ObsModel.obs dotProduct
  fun_prop

/-- The components of a gradient are square integrable. -/
theorem memLp_gradient (hM : M.IsAdmissible) {F : M.Fld → ℝ} {V : M.Fld → M.Fld} (hF : M.HasGradient R h F V) (x : TorusSite M.N) : MemLp (fun η => V η x) 2 (M.etaLaw R h) := by
  obtain ⟨-, h1, -⟩ := hasGradient_iff.1 hF
  refine ((FormDomain.memLp_component h1 x).const_mul M.θ).ae_eq (.of_forall fun η => ?_)
  change M.θ * (M.θ⁻¹ * V η x) = V η x
  rw [mul_inv_cancel_left₀ (θ_pos hM).ne']

/-- `Γ_κ^{ρ,k}[v] ≤ C|v|²` with the same constant for all `k`. -/
theorem exists_response_le (hM : M.IsAdmissible) {ρ : ℝ} (hρ : 4 * M.s₀ ≤ ρ) {κ : ℝ} (hκ : 0 < κ) : ∃ K : ℝ, ∀ k v : M.Fld, M.response (.ofReal ρ) k κ v v ≤ K * sqNorm v := by
  have h0 := hM.s₀_pos
  refine ⟨∑ x, ∑ y, M.xi (.ofReal ρ) x y, fun k v => ?_⟩
  have hb : M.IsBase (.ofReal ρ) k := MeanDeriv.isBase_ofReal hM (by linarith) k
  have h1 (x y : TorusSite M.N) := (obsOrderSigns M hM _ k ⟨hb, ENNReal.ofReal_le_ofReal hρ⟩ κ hκ).2 x y
  have h2 (x y : TorusSite M.N) := ((obsCovariance M hM _ k hb).2 x y).2.2
  rw [(responseBilinear M hM _ k hb κ hκ).1 v v, Finset.sum_mul]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have h3 (z : TorusSite M.N) : v z ^ 2 ≤ sqNorm v := Finset.single_le_sum (f := fun z => v z ^ 2) (fun z _ => sq_nonneg _) (Finset.mem_univ z)
  have h4 : v x * v y ≤ sqNorm v := by nlinarith only [h3 x, h3 y, sq_nonneg (v x - v y)]
  have h5 : 0 ≤ sqNorm v := (sq_nonneg _).trans (h3 x)
  calc v x * (M.responseMat (.ofReal ρ) k κ x y * v y) = M.responseMat (.ofReal ρ) k κ x y * (v x * v y) := by ring
    _ ≤ M.responseMat (.ofReal ρ) k κ x y * sqNorm v := mul_le_mul_of_nonneg_left h4 (h1 x y).1
    _ ≤ _ := mul_le_mul_of_nonneg_right ((h1 x y).2.trans (h2 x y)) h5

/-- **`Y'_v` and `∇U'_v` as functions of the pair `(h_ρ,η)`** (line 6303). -/
theorem exists_joint (hM : M.IsAdmissible) {ρ : ℝ} (hρ : 4 * M.s₀ ≤ ρ) {κ : ℝ} (hκ : 0 < κ) {v : M.Fld → M.Fld} (hv : Measurable v) {ν : Kernel M.Fld M.Fld} [IsMarkovKernel ν]
    (hν : ∀ k, ν k = M.etaLaw (.ofReal ρ) k) {m : Measure M.Fld} [IsProbabilityMeasure m] (hv₂ : Integrable (fun k => sqNorm (v k)) m) :
    ∃ (Y : M.Fld × M.Fld → ℝ) (W : M.Fld × M.Fld → M.Fld), MemLp Y 2 (m ⊗ₘ ν) ∧ (∀ x, MemLp (fun p => W p x) 2 (m ⊗ₘ ν)) ∧
      (∀ k, M.fast (.ofReal ρ) k κ (v k) =ᵐ[M.etaLaw (.ofReal ρ) k] fun η => Y (k, η)) ∧ ∀ k, M.slowGrad (.ofReal ρ) k κ (v k) =ᵐ[M.etaLaw (.ofReal ρ) k] fun η => W (k, η) := by
  have h0 := hM.s₀_pos
  have hb (k : M.Fld) : M.IsBase (.ofReal ρ) k := MeanDeriv.isBase_ofReal hM (by linarith) k
  -- the centred observable
  have hX : Measurable fun p : M.Fld × M.Fld => M.obs (v p.1) p.2 := by
    unfold ObsModel.obs dotProduct
    exact (Finset.measurable_sum _ fun x _ => ((measurable_pi_apply x).comp (hv.comp measurable_fst)).mul ((measurable_pi_apply x).comp measurable_snd)).const_mul _
  have hf : Measurable (Function.uncurry fun k η => M.centred (.ofReal ρ) k (v k) η) := by
    have h1 : Measurable fun k => ∫ η, M.obs (v k) η ∂ν k := (StronglyMeasurable.integral_kernel_prod_right' (f := fun p : M.Fld × M.Fld => M.obs (v p.1) p.2) hX.stronglyMeasurable).measurable
    simp only [hν] at h1
    exact hX.sub (h1.comp measurable_fst)
  have hf₂ (k : M.Fld) : MemLp (M.centred (.ofReal ρ) k (v k)) 2 (ν k) := by
    rw [hν]
    exact memLp_centred hM (memLp_obs hM (hb k)) _
  obtain ⟨G, w, hG, hw, hGw⟩ := exists_measurable_resolvent (M.energyRoot (.ofReal ρ)) hκ hf hf₂
  have key (k : M.Fld) : (fun η => G (k, η)) =ᵐ[M.etaLaw (.ofReal ρ) k] M.slow (.ofReal ρ) k κ (v k) ∧
      (fun η => √κ • ((M.mobilityRoot (.ofReal ρ))⁻¹ *ᵥ (w (k, η)).ofLp)) =ᵐ[M.etaLaw (.ofReal ρ) k] M.slowGrad (.ofReal ρ) k κ (v k) := by
    have h1 := hGw k
    have h2 := hf₂ k
    have e : toL2 (ν k) (M.centred (.ofReal ρ) k (v k)) = h2.toLp _ := by rw [toL2, dite_eq_left h2]
    rw [← e] at h1
    rw [hν k] at h1
    refine ⟨h1.1, ?_⟩
    filter_upwards [h1.2] with η h3
    rw [h3]
    rfl
  let Y (p : M.Fld × M.Fld) : ℝ := M.centred (.ofReal ρ) p.1 (v p.1) p.2 - G p
  let W (p : M.Fld × M.Fld) : M.Fld := √κ • ((M.mobilityRoot (.ofReal ρ))⁻¹ *ᵥ (w p).ofLp)
  have hY : Measurable Y := hf.sub hG
  have hW : Measurable W := (measurable_rootInv M (.ofReal ρ) κ).comp hw
  have eY (k : M.Fld) : M.fast (.ofReal ρ) k κ (v k) =ᵐ[M.etaLaw (.ofReal ρ) k] fun η => Y (k, η) := by
    filter_upwards [(key k).1] with η h1
    rw [ObsModel.fast, ← h1]
  have eW (k : M.Fld) : M.slowGrad (.ofReal ρ) k κ (v k) =ᵐ[M.etaLaw (.ofReal ρ) k] fun η => W (k, η) := (key k).2.symm
  -- the bounds
  obtain ⟨K, hK⟩ := exists_response_le hM hρ hκ
  obtain ⟨c, hc, hcq⟩ := Forced.quad_coercive (mobility_posDef hM (hb 0))
  have hS (k : M.Fld) := slowPartForm M hM _ k (hb k) κ hκ (v k)
  have hE0 (k : M.Fld) : 0 ≤ M.energy (.ofReal ρ) k (M.slowGrad (.ofReal ρ) k κ (v k)) (M.slowGrad (.ofReal ρ) k κ (v k)) :=
    integral_nonneg fun η => Forced.quad_nonneg (mobility_posDef hM (hb k)) _
  refine ⟨Y, W, memLp_joint hY (hv₂.const_mul K) (fun k => ?_) (fun k => ?_), fun x => memLp_joint ((measurable_pi_apply x).comp hW) (hv₂.const_mul (c⁻¹ * (κ * K))) (fun k => ?_) (fun k => ?_), eY, eW⟩
  · rw [hν]
    exact (memLp_fast hM (hb k) κ (v k)).ae_eq (eY k)
  · rw [hν]
    have h1 : ∫ η, Y (k, η) ^ 2 ∂M.etaLaw (.ofReal ρ) k = ∫ η, M.fast (.ofReal ρ) k κ (v k) η ^ 2 ∂M.etaLaw (.ofReal ρ) k := integral_congr_ae (by filter_upwards [eY k] with η h1; rw [h1])
    have h2 := (hS k).2.2.2.2.1
    have h3 := mul_nonneg (inv_pos.2 hκ).le (hE0 k)
    rw [h1]
    linarith only [h2, h3, hK k (v k)]
  · rw [hν]
    refine (memLp_gradient hM (hS k).1 x).ae_eq ?_
    filter_upwards [eW k] with η h1
    rw [h1]
  · rw [hν]
    have h1 : ∫ η, W (k, η) x ^ 2 ∂M.etaLaw (.ofReal ρ) k = ∫ η, M.slowGrad (.ofReal ρ) k κ (v k) η x ^ 2 ∂M.etaLaw (.ofReal ρ) k := integral_congr_ae (by filter_upwards [eW k] with η h1; rw [h1])
    have h2 : c * ∫ η, M.slowGrad (.ofReal ρ) k κ (v k) η x ^ 2 ∂M.etaLaw (.ofReal ρ) k ≤ M.energy (.ofReal ρ) k (M.slowGrad (.ofReal ρ) k κ (v k)) (M.slowGrad (.ofReal ρ) k κ (v k)) := by
      rw [← integral_const_mul]
      refine integral_mono ((memLp_gradient hM (hS k).1 x).integrable_sq.const_mul c) (gradientUnique M hM _ k (hb k) _ _ _ _ (hS k).1 (hS k).1).2.2.1 fun η => ?_
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) (hcq _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm (M.slowGrad (.ofReal ρ) k κ (v k) η) x) 2
    have h3 := (hS k).2.2.2.2.2.2.2.2
    have h4 := mul_le_mul_of_nonneg_left (hK k (v k)) hκ.le
    change ∫ η, W (k, η) x ^ 2 ∂M.etaLaw (.ofReal ρ) k ≤ _
    rw [h1, mul_assoc, le_inv_mul_iff₀ hc]
    linarith only [h2, h3, h4]

end Phi44Eps.Proofs.TwoScale
