module

public import Phi44Eps.Proofs.Foundations.DiffusionGradient.Average
import Phi44Eps.Proofs.Foundations.DiffusionGradient.TimeDerivative
import Phi44Eps.Proofs.Foundations.FormDomain.Lipschitz
import Phi44Eps.Proofs.Foundations.Semigroup.Main
import Phi44Eps.Proofs.Foundations.SemigroupOfDynamics.FormEvolution
import Phi44Eps.Proofs.Foundations.SemigroupOfDynamics.FormSemigroup
import Phi44Eps.Proofs.Foundations.SemigroupOfDynamics.Uniqueness

/-!
# The averages over the flow and the semigroup of the form agree on functions with compact support

Let `f` be of class `C¹` with compact support. The averages `P_t f(u) = ∫ f(S t u w) dm(w)` over a flow with the invariant law `e^{-U}` are bounded, continuous in `t` and of class `C¹`; so they form a
continuous curve in `L²`, in the form domain. With the evolution identity `d/dt ∫ g P_t f = -∫ ⟨B ∂g, B ∂P_t f⟩` they satisfy the same equation as `e^{t𝓛} f`, and the two curves are equal.

Background for paper `paper/phi44eps.tex`, lines 5673, 6137, 8106.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology InnerProductSpace Matrix

namespace Phi44Eps.Proofs.SemigroupOfDynamics

open _root_.Phi44Eps.Proofs.DiffusionGradient

section Curve

variable {X : Type*} [Fintype X] {W : Type*} [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W] {μ : Measure (X → ℝ)} [IsProbabilityMeasure μ]
  {m : Measure W} [IsProbabilityMeasure m] {S : ℝ≥0 → (X → ℝ) → W → X → ℝ}

omit [Fintype X] [TopologicalSpace W] [BorelSpace W] [SecondCountableTopology W] in
private theorem abs_average_le {f : (X → ℝ) → ℝ} {M : ℝ} (hM : ∀ u, |f u| ≤ M) (t : ℝ≥0) (u : X → ℝ) : |average m S t f u| ≤ M := by
  have h := norm_integral_le_of_norm_le_const (μ := m) (f := fun w => f (S t u w)) (ae_of_all _ fun w => hM _)
  simpa [DiffusionGradient.average] using h

omit [IsProbabilityMeasure μ] in
private theorem aestronglyMeasurable_average (hS : RandomFlow μ m S) {f : (X → ℝ) → ℝ} (hf : Continuous f) (t : ℝ≥0) : AEStronglyMeasurable (average m S t f) μ :=
  ((hf.comp (hS.continuous t)).stronglyMeasurable.integral_prod_right').aestronglyMeasurable

private theorem memLp_average (hS : RandomFlow μ m S) {f : (X → ℝ) → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ u, |f u| ≤ M) (t : ℝ≥0) : MemLp (average m S t f) 2 μ :=
  .of_bound (aestronglyMeasurable_average hS hf t) M (ae_of_all _ fun u => abs_average_le hM t u)

/-- The averages of a bounded continuous function are a continuous curve in `L²`. -/
private theorem continuous_curve (hS : RandomFlow μ m S) (hSc : ∀ u w, Continuous fun t => S t u w) {f : (X → ℝ) → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ u, |f u| ≤ M) :
    Continuous fun t : ℝ≥0 => (memLp_average hS hf hM t).toLp := by
  refine continuous_iff_seqContinuous.2 fun a t ha => ?_
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => memLp_average hS hf hM (a n)) _ (memLp_average hS hf hM t)).2 ?_
  refine FormDomain.tendsto_eLpNorm_of_dominated (b := fun _ => M + M) (fun n => (aestronglyMeasurable_average hS hf _).sub (aestronglyMeasurable_average hS hf _)) (memLp_const _)
    (fun n => ae_of_all _ fun u => (norm_sub_le _ _).trans (add_le_add (abs_average_le hM _ u) (abs_average_le hM _ u))) (ae_of_all _ fun u => ?_)
  have h : Tendsto (fun n => average m S (a n) f u) atTop (𝓝 (average m S t f u)) :=
    tendsto_integral_of_dominated_convergence (fun _ => M) (fun n => (hf.comp ((hS.continuous (a n)).comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun w => hM _) (ae_of_all _ fun w => ((hf.comp (hSc u w)).tendsto t).comp ha)
  simpa using h.sub_const (average m S t f u)

end Curve

variable {X : Type} [Fintype X] [DecidableEq X] {W : Type*} [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
  {m : Measure W} [IsProbabilityMeasure m] {S : ℝ≥0 → (X → ℝ) → W → X → ℝ}

private theorem memLp_gradE {μ : Measure (X → ℝ)} [IsProbabilityMeasure μ] (hμ : ∀ p : ℕ, Integrable (fun φ : X → ℝ => (1 + ‖φ‖) ^ p) μ) {f : (X → ℝ) → ℝ} (hf : IsPolyC1 f) :
    MemLp (FormDomain.gradE f) 2 μ ∧ eLpNorm (FormDomain.gradE f) 2 μ ≤ ENNReal.ofReal (Fintype.card X * √(∫ u, ‖fderiv ℝ f u‖ ^ 2 ∂μ)) := by
  have hc := hf.contDiff.continuous_fderiv one_ne_zero
  have hi : Integrable (fun u => ‖fderiv ℝ f u‖ ^ 2) μ := by
    refine integrable_of_growth hμ ?_ (hc.norm.pow 2).aestronglyMeasurable
    simpa only [sq] using growth_mul (growth_norm (growth_fderiv hf)) (growth_norm (growth_fderiv hf))
  have h2 : MemLp (fderiv ℝ f) 2 μ := (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 hi
  have hle : ∀ᵐ u ∂μ, ‖FormDomain.gradE f u‖ ≤ (Fintype.card X : ℝ) * ‖fderiv ℝ f u‖ := ae_of_all _ (FormDomain.norm_gradE_le f)
  have hm := (FormDomain.gradE_continuous hf.contDiff).aestronglyMeasurable (μ := μ)
  refine ⟨h2.of_le_mul hm hle, (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm hle 2).trans_eq ?_⟩
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), h2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp [Real.sqrt_eq_rpow]

/-- For `f` of class `C¹` with compact support the average over the flow is `e^{t𝓛} f`. -/
theorem average_ae_eq {B : Matrix X X ℝ} (hB : IsUnit B.det) {U : (X → ℝ) → ℝ} (hU : IsGibbsEnergy U) (hS : RandomFlow (gibbsMeasure U) m S) (hSc : ∀ u w, Continuous fun t => S t u w)
    (hS0 : ∀ u w, S 0 u w = u)
    (hcomp : ∀ f g : (X → ℝ) → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → ContDiff ℝ 1 g → HasCompactSupport g → ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s : ℝ => ∫ u, g u * average m S s.toNNReal f u ∂gibbsMeasure U)
        (-∫ u, (B *ᵥ spinGradient g u) ⬝ᵥ (B *ᵥ spinGradient (average m S t.toNNReal f) u) ∂gibbsMeasure U) t)
    {f : (X → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (hf2 : MemLp f 2 (gibbsMeasure U)) (t : ℝ≥0) :
    average m S t f =ᵐ[gibbsMeasure U] diffusionSemigroup B (gibbsMeasure U) t hf2.toLp := by
  have hP := hU.isProbabilityMeasure
  have hμ := integrable_rho_pow hU.moments
  have hprop := (diffusionSemigroupProperties X B U hB hU.contDiff (gibbsMeasure U) rfl hP).2 hf2.toLp
  set μ := gibbsMeasure U
  obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf.continuous
  have hfp := isPolyC1_of_compact hf hfc
  have hav (s : ℝ≥0) := hS.isPolyC1 hμ hfp s
  -- the curve in `L²` and its gradient
  let u : ℝ → Lp ℝ 2 μ := fun s => (memLp_average hS hf.continuous hM s.toNNReal).toLp
  let G : ℝ → Lp (EuclideanSpace ℝ X) 2 μ := fun s => (memLp_gradE hμ (hav s.toNNReal)).1.toLp
  have huc : Continuous u := (continuous_curve hS hSc hf.continuous hM).comp continuous_real_toNNReal
  have hdom (s : ℝ) : InFormDomain μ (u s) (G s) := by
    obtain ⟨_, _, h⟩ := FormDomain.hasFormGradient_of_locallyLipschitz (FormDomain.gibbsMeasure_ac U) (hav s.toNNReal).locallyLipschitz (memLp_average hS hf.continuous hM s.toNNReal)
      (memLp_gradE hμ (hav s.toNNReal)).1
    exact h
  have hGb (T : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, 0 < s → s < T → ‖G s‖ ≤ C := by
    obtain ⟨L, hL, hLip⟩ := hS.lipschitz T.toNNReal
    refine ⟨Fintype.card X * √(L ^ 2 * ∫ u, ‖fderiv ℝ f u‖ ^ 2 ∂μ), by positivity, fun s _ hs => ?_⟩
    rw [Lp.norm_toLp]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((memLp_gradE hμ (hav s.toNNReal)).2.trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hS.integral_sq_fderiv_le hμ hL (hLip _ (Real.toNNReal_le_toNNReal hs.le)) hfp)) (Nat.cast_nonneg _)
  -- the difference of the two curves is annihilated by every resolvent
  let v : ℝ → Lp ℝ 2 μ := fun s => diffusionSemigroup B μ s hf2.toLp
  have hv0 : v 0 = hf2.toLp := by simp only [v, diffusionSemigroup, ↓reduceIte]
  have hu0 : u 0 = hf2.toLp := by
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
    simp [DiffusionGradient.average, hS0]
  have hzero {κ : ℝ} (hκ : 0 < κ) : Semigroup.resolventCLM B μ κ (u t - v t) = 0 := by
    have hsq : 0 < √κ := Real.sqrt_pos.2 hκ
    have hue (h : Lp ℝ 2 μ) (s : ℝ) (hs : 0 < s) :
        HasDerivAt (fun r => ⟪Semigroup.resolventCLM B μ κ h, u r⟫_ℝ) (-κ * ⟪h - Semigroup.resolventCLM B μ κ h, u s⟫_ℝ) s := by
      refine hasDerivAt_inner_resolvent (V := fun s => mobility B μ (√κ)⁻¹ (G s)) (fun T => ?_) (fun s => mem_formGraph_of_inFormDomain (hdom s)) (fun q hq s hs => ?_) h hs
      · obtain ⟨C, _, hC⟩ := hGb T
        exact ⟨‖mobility B μ (√κ)⁻¹‖ * C, fun s h0 hs => ((mobility B μ (√κ)⁻¹).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC s h0 hs) (norm_nonneg _))⟩
      · obtain ⟨F, h1, h2⟩ := hq
        have hd := hcomp f F.1 hf hfc (F.2.1.of_le (by simp)) F.2.2 s hs
        have e1 (r : ℝ) : ⟪q.fst, u r⟫_ℝ = ∫ x, F.1 x * average m S r.toNNReal f x ∂μ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [h1, (memLp_average hS hf.continuous hM r.toNNReal).coeFn_toLp] with x hx hy
          rw [hx, hy]
          exact mul_comm _ _
        have e2 : ⟪q.snd, mobility B μ (√κ)⁻¹ (G s)⟫_ℝ = κ⁻¹ * ∫ x, (B *ᵥ spinGradient F.1 x) ⬝ᵥ (B *ᵥ spinGradient (average m S s.toNNReal f) x) ∂μ := by
          rw [L2.inner_def, ← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [h2, coeFn_mobility (B := B) (√κ)⁻¹ (G s), (memLp_gradE hμ (hav s.toNNReal)).1.coeFn_toLp] with x hx hy hz
          rw [hx, hy, hz]
          simp only [FormDomain.gradE, EuclideanSpace.inner_toLp_toLp, star_trivial, smul_dotProduct, dotProduct_smul, smul_eq_mul]
          rw [dotProduct_comm, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hκ.le]
        rw [e2, ← mul_assoc, neg_mul, mul_inv_cancel₀ hκ.ne', neg_one_mul, funext e1]
        exact hd
    refine resolvent_apply_eq_zero (R := Semigroup.resolventCLM B μ κ) (w := fun s => u s - v s) hκ (fun x y => Semigroup.inner_resolventCLM B hκ y x) inner_resolvent_nonneg
      (huc.continuousOn.sub hprop.2.2.2.2.2.1) (by simp only [hu0, hv0, sub_self]) (fun h s hs => ?_) t.2
    have h3 := (hue h s hs).sub (hasDerivAt_diffusionSemigroup hB hU.contDiff hP hκ hf2.toLp h hs)
    simp only [inner_sub_right, mul_sub]
    exact h3
  have hlim := (Semigroup.isResolventFamily_resolventCLM (μ := μ) B).tendsto_resolvent (u t - v t)
  have h0 : u t - v t = 0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun κ hκ => (hzero hκ).symm))
  have h1 : (u t : (X → ℝ) → ℝ) =ᵐ[μ] average m S t f := by
    have h := (memLp_average hS hf.continuous hM (t : ℝ).toNNReal).coeFn_toLp
    simp only [Real.toNNReal_coe] at h
    simpa only [u, Real.toNNReal_coe] using h
  have h2 : u t = v t := sub_eq_zero.1 h0
  rw [h2] at h1
  exact h1.symm

end Phi44Eps.Proofs.SemigroupOfDynamics
