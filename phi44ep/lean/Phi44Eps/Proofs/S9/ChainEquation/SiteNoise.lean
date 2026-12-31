module

public import Phi44Eps.Defs.P1b.Noise
public import Phi44Eps.Statements.Foundations.FndA.Stochastic
import Phi44Eps.Proofs.Foundations.ItoMean.Gaussian
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess

/-!
# An additive noise with the covariance `1` is a white noise

Paper `paper/phi44eps.tex`, line 2995, where Lévy's theorem is cited: "By Lévy's theorem it is one". With `GaussianInnovation` the process `B` of the proof is an additive noise with the
covariance `1 dt` for the σ-algebras of the coarse observations. Here it follows that its components are independent standard Brownian motions.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Phi44Eps.Proofs.ChainEquation

variable {X Ω : Type} [Fintype X] [DecidableEq X] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓖 : Filtration ℝ m} {B : ℝ → Ω → X → ℝ}

omit [IsProbabilityMeasure P] in
private theorem noise_measurable (hB : ∀ T, 0 ≤ T → IsAdditiveNoise 𝓖 (fun _ => 1) T B P) {t : ℝ} (ht : 0 ≤ t) : Measurable[𝓖 t] (B t) :=
  (hB t ht).measurable t ⟨ht, le_rfl⟩

/-- The increments are independent. -/
private theorem hasIndepIncrements (hB : ∀ T, 0 ≤ T → IsAdditiveNoise 𝓖 (fun _ => 1) T B P) : HasIndepIncrements (fun (t : ℝ≥0) ω => B t ω) P := by
  intro n t ht
  rw [iIndepFun_iff]
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    intro f hf
    have hmem : a ∉ s := fun h => lt_irrefl _ (ha a h)
    rw [Finset.set_biInter_insert, Finset.prod_insert hmem, ← ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
    have h1 := (hB (t a.succ) (NNReal.coe_nonneg _)).indep (t a.castSucc) (t a.succ) (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 (ht (Fin.castSucc_lt_succ).le)) le_rfl
    refine (Indep_iff _ _ _).1 h1 _ _ (hf a (Finset.mem_insert_self _ _)) ?_
    refine Finset.measurableSet_biInter s fun i hi => ?_
    have h2 : t i.succ ≤ t a.castSucc := ht (Fin.succ_le_castSucc_iff.2 (ha i hi))
    have h3 : Measurable[𝓖 (t a.castSucc)] fun ω => B (t i.succ) ω - B (t i.castSucc) ω :=
      ((noise_measurable hB (NNReal.coe_nonneg _)).mono (𝓖.mono (NNReal.coe_le_coe.2 h2)) le_rfl).sub
        ((noise_measurable hB (NNReal.coe_nonneg _)).mono (𝓖.mono (NNReal.coe_le_coe.2 ((ht (Fin.castSucc_lt_succ).le).trans h2))) le_rfl)
    exact h3.comap_le _ (hf i (Finset.mem_insert_of_mem hi))

/-- The variables `B_t` are Gaussian. -/
private theorem hasGaussianLaw (hB : ∀ T, 0 ≤ T → IsAdditiveNoise 𝓖 (fun _ => 1) T B P) (t : ℝ≥0) : HasGaussianLaw (B t) P := by
  have mB : Measurable (B t) := (noise_measurable hB t.coe_nonneg).mono (𝓖.le _) le_rfl
  refine ⟨mB.aemeasurable, isGaussian_of_isGaussian_map fun L => ?_⟩
  have hL (v : X → ℝ) : L v = ∑ x, L (Pi.single x 1) * v x := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  set l : X → ℝ := fun x => L (Pi.single x 1) with hl
  have hv : 0 ≤ (∑ x, l x ^ 2) * t := mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) t.coe_nonneg
  have h : (P.map (B t)).map L = gaussianReal 0 ((∑ x, l x ^ 2) * t).toNNReal := by
    rw [Measure.map_map L.continuous.measurable mB]
    have mL : Measurable (L ∘ B t) := L.continuous.measurable.comp mB
    have : IsProbabilityMeasure (P.map (L ∘ B t)) := (Measure.isProbabilityMeasure_map_iff mL.aemeasurable).2 inferInstance
    refine Measure.ext_of_charFun (funext fun θ => ?_)
    rw [charFun_apply_real, charFun_gaussianReal, integral_map mL.aemeasurable (by fun_prop)]
    have h2 := (hB t t.coe_nonneg).charFun 0 t le_rfl t.coe_nonneg le_rfl (θ • l)
    have e1 (ω : Ω) : (∑ x, (θ • l) x * (B t ω x - B 0 ω x) : ℝ) = θ * L (B t ω) := by
      rw [(hB t t.coe_nonneg).zero ω, hL, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by simp [hl, mul_assoc]
    have e2 : (∑ x, ∑ y, (θ • l) x * (1 : Matrix X X ℝ) x y * (θ • l) y : ℝ) = θ ^ 2 * ∑ x, l x ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x (fun y _ hy => by rw [Matrix.one_apply_ne hy.symm, mul_zero, zero_mul]) fun h => absurd (Finset.mem_univ x) h, Matrix.one_apply_eq]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    simp only [e1, e2, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2
    simp only [Complex.ofReal_mul] at h2 ⊢
    refine Eq.trans h2 ?_
    congr 1
    rw [Real.coe_toNNReal _ hv]
    push_cast
    ring
  rw [h]
  infer_instance

/-- The means and the covariances. -/
private theorem moments (hB : ∀ T, 0 ≤ T → IsAdditiveNoise 𝓖 (fun _ => 1) T B P) :
    (∀ (t : ℝ≥0) x, ∫ ω, B t ω x ∂P = 0) ∧
      ∀ s t : ℝ≥0, s ≤ t → ∀ x y, cov[fun ω => B s ω x, fun ω => B t ω y; P] = s * (1 : Matrix X X ℝ) x y := by
  have hS (T : ℝ) : ∀ x y : X, ContinuousOn (fun _ : ℝ => (1 : Matrix X X ℝ) x y) (Icc 0 T) := fun _ _ => continuousOn_const
  have hm (t : ℝ≥0) (x : X) : ∫ ω, B t ω x ∂P = 0 := by
    have h := MeanIto.noise_mean (hS t) (hB t t.coe_nonneg) le_rfl t.coe_nonneg le_rfl x
    exact (integral_congr_ae (ae_of_all _ fun ω => by simp only [(hB t t.coe_nonneg).zero ω, sub_zero])).trans h
  have hL (t : ℝ≥0) (x : X) : MemLp (fun ω => B t ω x) 2 P := ((hasGaussianLaw hB t).eval x).memLp_two
  have mB (t : ℝ≥0) : Measurable (B t) := (noise_measurable hB t.coe_nonneg).mono (𝓖.le _) le_rfl
  refine ⟨hm, fun s t hst x y => ?_⟩
  have h1 : cov[fun ω => B s ω x, fun ω => B s ω y; P] = s * (1 : Matrix X X ℝ) x y := by
    have h := MeanIto.noise_cov (hS s) (hB s s.coe_nonneg) le_rfl s.coe_nonneg le_rfl x y
    simp only [(hB s s.coe_nonneg).zero, sub_zero, intervalIntegral.integral_const, smul_eq_mul] at h
    rw [covariance_eq_sub (hL s x) (hL s y), hm, zero_mul, sub_zero]
    refine Eq.trans h ?_
    have h0 : (1 : Matrix X X ℝ) y x = (1 : Matrix X X ℝ) x y := by
      rcases eq_or_ne x y with rfl | hxy
      · rfl
      · rw [Matrix.one_apply_ne hxy, Matrix.one_apply_ne hxy.symm]
    rw [h0]
    ring
  have h2 : IndepFun (fun ω => B s ω x) (fun ω => B t ω y - B s ω y) P := by
    have h := (hB t t.coe_nonneg).indep s t s.coe_nonneg (NNReal.coe_le_coe.2 hst) le_rfl
    have h3 : IndepFun (fun ω => B t ω - B s ω) (B s) P := (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right h (noise_measurable hB s.coe_nonneg).comap_le)
    exact (h3.comp (measurable_pi_apply y) (measurable_pi_apply x)).symm
  have h3 := h2.covariance_eq_zero (hL s x) ((hL t y).sub (hL s y))
  have h4 : (fun ω => B t ω y) = fun ω => B s ω y + (B t ω y - B s ω y) := funext fun ω => by ring
  rw [h4]
  exact (covariance_add_right (hL s x) (hL s y) ((hL t y).sub (hL s y))).trans (by rw [h1]; exact (add_eq_left).2 h3)

/-- **An additive noise with the covariance `1` is a white noise.** -/
theorem isSiteNoise_of_additive (hB : ∀ T, 0 ≤ T → IsAdditiveNoise 𝓖 (fun _ => 1) T B P) : IsSiteNoise (fun (x : X) (t : ℝ≥0) ω => B t ω x) P := by
  obtain ⟨hm, hc⟩ := moments hB
  have h1 : IsGaussianProcess (fun (t : ℝ≥0) ω => B t ω) P :=
    (hasIndepIncrements hB).isGaussianProcess (hasGaussianLaw hB) (ae_of_all _ fun ω => (hB 0 le_rfl).zero ω)
  have h2 : IsGaussianProcess (fun (p : (_ : X) × ℝ≥0) ω => B p.2 ω p.1) P :=
    h1.of_isGaussianProcess fun p => ⟨{p.2}, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) p.1).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({p.2} : Finset ℝ≥0) => X → ℝ) ⟨p.2, Finset.mem_singleton_self _⟩), fun ω => rfl⟩
  have mB (x : X) (t : ℝ≥0) : AEMeasurable (fun ω => B t ω x) P := h2.aemeasurable ⟨x, t⟩
  refine ⟨fun x => ?_, ?_⟩
  · have h3 : IsGaussianProcess (fun (t : ℝ≥0) ω => B t ω x) P := h2.comp_right fun t => (⟨x, t⟩ : (_ : X) × ℝ≥0)
    refine { toIsPreBrownianReal := h3.isPreBrownianReal_of_covariance (fun t => hm t x) fun s t hst => ?_, cont := ae_of_all _ fun ω => ?_ }
    · exact (hc s t hst x x).trans (by rw [Matrix.one_apply_eq, mul_one])
    · refine continuous_iff_continuousAt.2 fun t => ?_
      have h4 := ((hB (t + 1) (by positivity)).continuous ω)
      have h5 : ContinuousOn (fun s : ℝ≥0 => B s ω) (Iio (t + 1)) :=
        h4.comp NNReal.continuous_coe.continuousOn fun s hs => ⟨s.coe_nonneg, by exact_mod_cast (le_of_lt hs)⟩
      exact (continuous_apply x).continuousAt.comp (h5.continuousAt (Iio_mem_nhds (lt_add_one t)))
  · refine IsGaussianProcess.iIndepFun_of_covariance_eq_zero (X := fun (x : X) (t : ℝ≥0) ω => B t ω x) h2 mB fun x y hxy s t => ?_
    rcases le_total s t with h | h
    · exact (hc s t h x y).trans (by rw [Matrix.one_apply_ne hxy, mul_zero])
    · rw [covariance_comm]
      exact (hc t s h y x).trans (by rw [Matrix.one_apply_ne hxy.symm, mul_zero])

end Phi44Eps.Proofs.ChainEquation
