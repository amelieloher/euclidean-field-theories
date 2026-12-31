module

public import Phi44Eps.Proofs.Foundations.PositiveHS.Potential
import Phi44Eps.Proofs.Foundations.DiffusionGradient.Average
import Phi44Eps.Proofs.Foundations.DiffusionGradient.Main
import Phi44Eps.Proofs.Foundations.PositiveHS.Drift
import Phi44Eps.Proofs.Foundations.Semigroup.Main
import Phi44Eps.Proofs.Foundations.SemigroupOfDynamics.Main
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# The covariance with a linear function

Paper `paper/phi44eps.tex`, lines 8130–8151. For `ψ(k) = ⟨v, D⁻¹ k⟩` the function `t ↦ ∫ f P_t ψ dμ` has the derivative `-∫ ⟨∂f, E[𝒦(t)] v⟩ dμ`. Its value at `t = 0` is `∫ f ψ dμ`, and it tends to `∫ f dμ ∫ ψ dμ`:
the gradient of `P_t ψ` is `D⁻¹ E[𝒦(t)] v`, which decays exponentially and uniformly, and `∫ P_t ψ dμ = ∫ ψ dμ`. So `cov(f, ψ) = ∫ ⟨∂f, 𝒥 v⟩ dμ`.
-/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal Matrix Topology InnerProductSpace

namespace Phi44Eps.Proofs.PositiveHS

variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- `|⟨a, M v⟩| ≤ C e ‖a‖` if the entries of `M` are at most `e`. -/
private theorem abs_dotProduct_mulVec_le {M : Matrix X X ℝ} {e : ℝ} (hM : ∀ x y, |M x y| ≤ e) (a v : X → ℝ) :
    |a ⬝ᵥ (M *ᵥ v)| ≤ (Fintype.card X * ∑ y, |v y|) * (‖a‖ * e) := by
  have h1 (x : X) : |(M *ᵥ v) x| ≤ e * ∑ y, |v y| := by
    rw [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hM x y) (abs_nonneg _)
  calc |a ⬝ᵥ (M *ᵥ v)| ≤ ∑ x, |a x * (M *ᵥ v) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : X, ‖a‖ * (e * ∑ y, |v y|) := Finset.sum_le_sum fun x _ => by
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm a x) (h1 x) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

omit [DecidableEq X] in
/-- `‖A (M v)‖ ≤ C e` if the entries of `M` are at most `e`, with a constant that depends on `A` and `v`. -/
private theorem exists_norm_mulVec_le (A : Matrix X X ℝ) (v : X → ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : Matrix X X ℝ) (e : ℝ), 0 ≤ e → (∀ x y, |M x y| ≤ e) → ‖A *ᵥ (M *ᵥ v)‖ ≤ C * e := by
  refine ⟨∑ x, (Fintype.card X * ∑ y, |v y|) * ‖A x‖, by positivity, fun M e he hM => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => ?_
  rw [Finset.sum_mul]
  refine (abs_dotProduct_mulVec_le hM (A x) v).trans ?_
  rw [← mul_assoc]
  exact Finset.single_le_sum (f := fun x => (Fintype.card X * ∑ y, |v y|) * ‖A x‖ * e) (fun _ _ => by positivity) (Finset.mem_univ x)

open _root_.Phi44Eps.Proofs.DiffusionGradient

namespace IsModel

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B D Pbar : Matrix X X ℝ} {G : (X → ℝ) → Matrix X X ℝ} {V : (X → ℝ) → ℝ}
  {W : X → ℝ≥0 → Ω → ℝ} {Φ : Ω → (X → ℝ) → ℝ≥0 → X → ℝ} {K : Ω → (X → ℝ) → ℝ≥0 → Matrix X X ℝ}

omit [IsProbabilityMeasure P] in
private theorem integrable_gibbs (h : IsModel B D Pbar G V W P Φ K) {F : (X → ℝ) → ℝ} (hF : HasPolyGrowth F) (hFc : Continuous F) : Integrable F (gibbsMeasure V) := by
  have hprob := h.energy.energy.isProbabilityMeasure
  exact integrable_of_growth (integrable_rho_pow h.energy.energy.moments) hF hFc.aestronglyMeasurable

/-- `P_t f` as a class in `L²`. -/
private theorem average_ae (h : IsModel B D Pbar G V W P Φ K) {f : (X → ℝ) → ℝ} (hf : MemLp f 2 (gibbsMeasure V)) (t : ℝ≥0) :
    diffusionSemigroup B (gibbsMeasure V) t (hf.toLp f) =ᵐ[gibbsMeasure V] flowAverage Φ P t f :=
  ((diffusionSemigroupOfDynamics X B V h.isUnit_det h.energy.energy Ω P W).2 Φ h.flow f hf t).mono fun _ hu => hu.2

/-- The law is invariant. -/
private theorem integral_average (h : IsModel B D Pbar G V W P Φ K) {f : (X → ℝ) → ℝ} (hf : IsPolyC1 f) (t : ℝ≥0) :
    ∫ u, flowAverage Φ P t f u ∂gibbsMeasure V = ∫ u, f u ∂gibbsMeasure V := by
  have hprob := h.energy.energy.isProbabilityMeasure
  have hf2 := memLp_gibbs h.energy.energy hf.growth hf.contDiff.continuous
  have h1 : MemLp (fun _ : X → ℝ => (1 : ℝ)) 2 (gibbsMeasure V) := memLp_const 1
  have hs := ((diffusionSemigroupProperties X B V h.isUnit_det h.energy.energy.contDiff (gibbsMeasure V) rfl hprob).2 (hf2.toLp f)).2.2.2.1 t (h1.toLp _) t.2
  rw [L2.inner_def, L2.inner_def] at hs
  refine Eq.trans (integral_congr_ae ?_) (hs.trans (integral_congr_ae ?_))
  · filter_upwards [h.average_ae hf2 t, h1.coeFn_toLp] with u h2 h3
    rw [h2, h3]
    simp
  · filter_upwards [h.average_ae h1 t, hf2.coeFn_toLp] with u h2 h3
    rw [h2, h3]
    simp [flowAverage]

/-- `P_t ψ` is almost constant for large `t`. -/
private theorem exists_flat (h : IsModel B D Pbar G V W P Φ K) (v : X → ℝ) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (t : ℝ≥0) (u : X → ℝ),
    |flowAverage Φ P t (linearForm D v) u - flowAverage Φ P t (linearForm D v) 0| ≤ C * Real.exp (-c * t) * ‖u‖ := by
  obtain ⟨c, hc, hdec⟩ := h.mean.1.exists_rate
  obtain ⟨C, hC, hb⟩ := exists_norm_mulVec_le D⁻¹ v
  refine ⟨Fintype.card X * C, c, by positivity, hc, fun t u => ?_⟩
  have hP := h.isPolyC1_average (isPolyC1_linearForm h v) t
  have hg (z : X → ℝ) : ‖fderiv ℝ (flowAverage Φ P t (linearForm D v)) z‖ ≤ Fintype.card X * C * Real.exp (-c * t) := by
    refine (norm_fderiv_le _ z).trans ?_
    have h1 : spinGradient (flowAverage Φ P t (linearForm D v)) z = D⁻¹ *ᵥ (meanTangent P K t z *ᵥ v) := by
      rw [← h.gradient_linearForm v t z, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul D (Perturbation.isUnit_det h.energy), Matrix.one_mulVec]
    rw [h1, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb _ _ (Real.exp_pos _).le (hdec z t)) (Nat.cast_nonneg _)
  have h2 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => hP.contDiff.differentiable one_ne_zero z) (fun z _ => hg z) (mem_univ 0) (mem_univ u)
  rwa [sub_zero] at h2

/-- `∫ f P_t ψ dμ → ∫ f dμ ∫ ψ dμ`. -/
private theorem tendsto_paired (h : IsModel B D Pbar G V W P Φ K) (v : X → ℝ) {f : (X → ℝ) → ℝ} (hf : IsPolyC1 f) :
    Tendsto (fun t : ℝ => ∫ u, f u * flowAverage Φ P t.toNNReal (linearForm D v) u ∂gibbsMeasure V) atTop
      (𝓝 ((∫ u, f u ∂gibbsMeasure V) * ∫ u, linearForm D v u ∂gibbsMeasure V)) := by
  have hprob := h.energy.energy.isProbabilityMeasure
  obtain ⟨C, c, hC, hc, hflat⟩ := h.exists_flat v
  have hψ := isPolyC1_linearForm h v
  have hfi := h.integrable_gibbs hf.growth hf.contDiff.continuous
  have hnorm : HasPolyGrowth fun u : X → ℝ => ‖u‖ := ⟨1, 1, fun u => by
    rw [norm_norm, one_mul, pow_one]
    exact le_add_of_nonneg_left zero_le_one⟩
  have hni := h.integrable_gibbs hnorm continuous_norm
  have hfn := h.integrable_gibbs (growth_mul (growth_norm hf.growth) hnorm) (hf.contDiff.continuous.norm.mul continuous_norm)
  let A := (∫ u, ‖f u‖ * ‖u‖ ∂gibbsMeasure V) + |∫ u, f u ∂gibbsMeasure V| * ∫ u, ‖u‖ ∂gibbsMeasure V
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ => C * Real.exp (-c * t) * A) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -c * t) atTop atBot := tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc)
    simpa using ((Real.tendsto_exp_atBot.comp h1).const_mul C).mul_const A
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ((eventually_ge_atTop 0).mono fun t ht => ?_) hlim
  let Q := flowAverage Φ P t.toNNReal (linearForm D v)
  let a := Q 0
  have hQ : IsPolyC1 Q := h.isPolyC1_average hψ t.toNNReal
  have hQi := h.integrable_gibbs hQ.growth hQ.contDiff.continuous
  have hfQ := h.integrable_gibbs (growth_mul hf.growth hQ.growth) (hf.contDiff.continuous.mul hQ.contDiff.continuous)
  have hle (u : X → ℝ) : |Q u - a| ≤ C * Real.exp (-c * t) * ‖u‖ := by
    have h1 := hflat t.toNNReal u
    rwa [Real.coe_toNNReal t ht] at h1
  have e : (∫ u, f u * Q u ∂gibbsMeasure V) - (∫ u, f u ∂gibbsMeasure V) * ∫ u, linearForm D v u ∂gibbsMeasure V =
      (∫ u, f u * (Q u - a) ∂gibbsMeasure V) - (∫ u, f u ∂gibbsMeasure V) * ∫ u, (Q u - a) ∂gibbsMeasure V := by
    rw [← h.integral_average hψ t.toNNReal, integral_sub hQi (integrable_const a)]
    simp only [mul_sub]
    rw [integral_sub hfQ (hfi.mul_const a), integral_mul_const, integral_const, probReal_univ, one_smul]
    ring
  change ‖(∫ u, f u * Q u ∂gibbsMeasure V) - _‖ ≤ _
  rw [e]
  have b1 : ‖∫ u, f u * (Q u - a) ∂gibbsMeasure V‖ ≤ C * Real.exp (-c * t) * ∫ u, ‖f u‖ * ‖u‖ ∂gibbsMeasure V := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hfn.const_mul _) (ae_of_all _ fun u => ?_)
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hle u) (norm_nonneg _)
  have b2 : ‖∫ u, (Q u - a) ∂gibbsMeasure V‖ ≤ C * Real.exp (-c * t) * ∫ u, ‖u‖ ∂gibbsMeasure V := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hni.const_mul _) (ae_of_all _ hle)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have b3 := mul_le_mul_of_nonneg_left b2 (norm_nonneg (∫ u, f u ∂gibbsMeasure V))
  rw [Real.norm_eq_abs (∫ u, f u ∂gibbsMeasure V)] at b3 ⊢
  calc _ ≤ _ := add_le_add b1 b3
    _ = _ := by simp only [A]; ring

/-- **The covariance with a linear function.** -/
public theorem covariance_eq (h : IsModel B D Pbar G V W P Φ K) (v : X → ℝ) {f : (X → ℝ) → ℝ} (hf : IsPolyC1 f) :
    cov[f, linearForm D v; gibbsMeasure V] = ∫ k, spinGradient f k ⬝ᵥ (potential P K k *ᵥ v) ∂gibbsMeasure V := by
  have hprob := h.energy.energy.isProbabilityMeasure
  have hψ := isPolyC1_linearForm h v
  have hf2 := memLp_gibbs h.energy.energy hf.growth hf.contDiff.continuous
  have hψ2 := memLp_gibbs h.energy.energy hψ.growth hψ.contDiff.continuous
  obtain ⟨hdecay, hmean⟩ := h.mean
  obtain ⟨c, hc, hdec⟩ := hdecay.exists_rate
  let F : ℝ → ℝ := fun t => ∫ u, f u * flowAverage Φ P t.toNNReal (linearForm D v) u ∂gibbsMeasure V
  let N : (X → ℝ) → ℝ → ℝ := fun u t => spinGradient f u ⬝ᵥ (meanTangent P K t.toNNReal u *ᵥ v)
  have hgc : Continuous (spinGradient f) := continuous_pi fun x => (hf.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hNc : Continuous (uncurry N) := by
    have h1 : Continuous fun p : (X → ℝ) × ℝ => meanTangent P K p.2.toNNReal p.1 := hmean.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
    exact (hgc.comp continuous_fst).dotProduct (h1.matrix_mulVec continuous_const)
  -- the integrand is integrable in both variables
  let Cv : ℝ := Fintype.card X * ∑ y, |v y|
  have hNi : Integrable (uncurry N) ((gibbsMeasure V).prod (volume.restrict (Ioi 0))) := by
    have h1 : Integrable (fun u => ‖spinGradient f u‖) (gibbsMeasure V) := h.integrable_gibbs (growth_norm hf.growth_gradient) hgc.norm
    have h2 : Integrable (fun t : ℝ => Real.exp (-c * t)) (volume.restrict (Ioi 0)) := exp_neg_integrableOn_Ioi 0 hc
    refine ((h1.mul_prod h2).const_mul Cv).mono' hNc.aestronglyMeasurable ?_
    have h3 : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 < t := ae_restrict_mem measurableSet_Ioi
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae h3] with p hp
    refine abs_dotProduct_mulVec_le (fun a b => ?_) _ _
    have h4 := hdec p.1 p.2.toNNReal a b
    rwa [Real.coe_toNNReal p.2 (le_of_lt hp)] at h4
  -- the derivative
  have hderiv (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : HasDerivAt F (-∫ u, N u t ∂gibbsMeasure V) t := by
    have h1 := ((diffusionGradient X B V h.isUnit_det h.energy.energy Ω P W Φ h.flow).2 _ hψ).2.2 f hf t ht
    have e (u : X → ℝ) : (B *ᵥ spinGradient f u) ⬝ᵥ (B *ᵥ spinGradient (flowAverage Φ P t.toNNReal (linearForm D v)) u) = N u t := by
      simp only [N]
      rw [← h.gradient_linearForm v, ← h.mobility, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec _ Bᵀ, Matrix.vecMul_transpose]
    simp only [e] at h1
    exact h1
  have hcont : ContinuousWithinAt F (Ici 0) 0 := by
    have h1 := ((diffusionSemigroupProperties X B V h.isUnit_det h.energy.energy.contDiff (gibbsMeasure V) rfl hprob).2 (hψ2.toLp _)).2.2.2.2.2.1
    have h2 : ContinuousOn (fun t => ⟪hf2.toLp f, diffusionSemigroup B (gibbsMeasure V) t (hψ2.toLp _)⟫_ℝ) (Ici 0) := continuousOn_const.inner (𝕜 := ℝ) h1
    refine (h2.congr fun t ht => ?_) 0 self_mem_Ici
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    have h3 := h.average_ae hψ2 t.toNNReal
    rw [Real.coe_toNNReal t ht] at h3
    filter_upwards [h3, hf2.coeFn_toLp] with u h4 h5
    rw [h4, h5]
    exact mul_comm _ _
  have hint : IntegrableOn (fun t => -∫ u, N u t ∂gibbsMeasure V) (Ioi 0) := hNi.integral_prod_right.neg
  have hmain := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint (h.tendsto_paired v hf)
  have hF0 : F 0 = ∫ u, f u * linearForm D v u ∂gibbsMeasure V := by
    simp only [F, Real.toNNReal_zero, flowAverage, h.start, integral_const, probReal_univ, one_smul]
  have hswap : ∫ t in Ioi (0 : ℝ), ∫ u, N u t ∂gibbsMeasure V = ∫ k, spinGradient f k ⬝ᵥ (potential P K k *ᵥ v) ∂gibbsMeasure V := by
    rw [← integral_integral_swap hNi]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have h1 (a : X) := timeIntegral_mulVec (M := fun k t => meanTangent P K t k) (hdecay.integrable hmean u) v a
    change ∫ t in Ioi (0 : ℝ), ∑ a, spinGradient f u a * (meanTangent P K t.toNNReal u *ᵥ v) a = ∑ a, spinGradient f u a * (potential P K u *ᵥ v) a
    rw [integral_finsetSum _ fun a _ => (h1 a).1.const_mul _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul]
    exact congrArg _ (h1 a).2.symm
  rw [integral_neg, hswap, hF0] at hmain
  rw [covariance_eq_sub hf2 hψ2]
  simp only [Pi.mul_apply]
  linarith only [hmain]

end IsModel

end Phi44Eps.Proofs.PositiveHS
