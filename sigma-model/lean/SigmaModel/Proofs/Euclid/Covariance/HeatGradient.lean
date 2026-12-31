module

public import SigmaModel.Statements.Euclid.Flow
public import SigmaModel.Statements.Euclid.Covariance
public import SigmaModel.Proofs.Euclid.Covariance.HeatTools
public import SigmaModel.Proofs.Euclid.Flow.Contraction

/-!
# Gradient commutation for Euclidean heat flow
EuclidHeatGradient, P2:L2616–2619. Differentiate in the initial condition,
using synchronous contraction for a local integrable majorant.
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace SigmaModel

noncomputable section

namespace EuclidCovariance

private theorem flow_lipschitz {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {N : EuclidNoise ι d} {X : EuclidFlow N} {γ t : ℝ}
    (hγ : 0 < γ) (ht : 0 ≤ t)
    (hc : ∀ ξ z u,
      ‖(WithLp.toLp 2 (X ξ z t - X ξ u t) : EuclideanSpace ℝ (EuclidCoord ι d))‖ ≤
        Real.exp (-γ * t) *
          ‖(WithLp.toLp 2 (z-u) : EuclideanSpace ℝ (EuclidCoord ι d))‖) :
    ∃ D : ℝ≥0, ∀ ξ, LipschitzWith D (fun z => X ξ z t) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : EuclidCoord ι d => ℝ)).symm
  refine ⟨‖(L : EuclidCoords ι d →L[ℝ] EuclideanSpace ℝ (EuclidCoord ι d))‖₊, ?_⟩
  intro ξ
  rw [lipschitzWith_iff_norm_sub_le]
  intro z u
  have hExp : Real.exp (-γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  calc
    ‖X ξ z t - X ξ u t‖ ≤
        ‖(WithLp.toLp 2 (X ξ z t - X ξ u t) :
          EuclideanSpace ℝ (EuclidCoord ι d))‖ := sup_norm_le_euclidean _
    _ ≤ Real.exp (-γ * t) * ‖(WithLp.toLp 2 (z-u) :
        EuclideanSpace ℝ (EuclidCoord ι d))‖ := hc ξ z u
    _ ≤ ‖(WithLp.toLp 2 (z-u) : EuclideanSpace ℝ (EuclidCoord ι d))‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hExp (norm_nonneg _)
    _ ≤ _ := (L : EuclidCoords ι d →L[ℝ] EuclideanSpace ℝ
      (EuclidCoord ι d)).le_opNorm _

private theorem chain_coordinate {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → ℝ) → ℝ) (A : (I → ℝ) → I → ℝ) (z : I → ℝ) (c : I)
    (hf : DifferentiableAt ℝ f (A z)) (hA : DifferentiableAt ℝ A z) :
    Bg.coordDeriv c (fun u => f (A u)) z =
      ∑ e, Bg.coordDeriv c (fun u => A u e) z * Bg.coordDeriv e f (A z) := by
  have he (e : I) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) e).hasFDerivAt.comp z
      hA.hasFDerivAt
  change fderiv ℝ (f ∘ A) z (Pi.single c 1) = _
  rw [fderiv_comp z hf hA, ContinuousLinearMap.comp_apply, linear_apply_sum]
  apply sum_congr rfl
  intro e _
  change _ = fderiv ℝ ((ContinuousLinearMap.proj (R := ℝ) e) ∘ A) z
    (Pi.single c 1) * _
  rw [(he e).fderiv]
  rfl

end EuclidCovariance

open EuclidCovariance

theorem EuclidHeatGradient.proof_of
    (hr : EuclidFlowRegularity.Stmt) (hj : EuclidFlowJacobian.Stmt) :
    EuclidHeatGradient.Stmt := by
  intro ι _ _ d γ b W f N X hb hN hW hX hf
  let _ := N.space
  have : IsProbabilityMeasure N.law := hN.1
  intro G hG t z c ht
  have hreg := hr d γ b W N X hb hN hW hX
  obtain ⟨D, hD⟩ := flow_lipschitz hW.1 ht
    (fun ξ v u => EuclidFlowContraction.proof d γ b W N X hb hN hW hX ξ v u t ht)
  let F := fun (u : EuclidCoords ι d) ξ => f (X ξ u t)
  let F' := fun (u : EuclidCoords ι d) ξ => fderiv ℝ (fun v => F v ξ) u
  let m := fun ξ => ‖X ξ z t‖
  have hm (k : ℕ) : MemLp m (k : ℝ≥0∞) N.law := by
    obtain ⟨C, l, hC, h⟩ := hreg.2 0 (max 1 (k : ℝ≥0)) t (le_max_left ..) ht
    have h' := (h z t ⟨ht, le_rfl⟩).1
    have h'' : MemLp m ((max 1 (k : ℝ≥0) : ℝ≥0) : ℝ≥0∞) N.law := by
      simpa only [m, norm_iteratedFDeriv_zero] using h'
    exact h''.mono_exponent (by exact_mod_cast le_max_right (1 : ℝ≥0) (k : ℝ≥0))
  have hXm (u : EuclidCoords ι d) : Measurable (fun ξ => X ξ u t) :=
    hX.1.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))
  have hFm (u : EuclidCoords ι d) : Measurable (F u) :=
    hf.1.continuous.measurable.comp (hXm u)
  have hFd (u : EuclidCoords ι d) (ξ : N.Ω) :
      DifferentiableAt ℝ (fun v => F v ξ) u :=
    (hf.1.differentiable (by simp)).differentiableAt.comp u
      ((hreg.1 ξ t ht).differentiable (by simp)).differentiableAt
  have hcoord (u : EuclidCoords ι d) (ξ : N.Ω) (a : EuclidCoord ι d) :
      F' u ξ (Pi.single a 1) =
        ∑ e, G (ξ,u) t 0 e a * euclidGrad f (X ξ u t) e := by
    change Bg.coordDeriv a (fun v => F v ξ) u = _
    rw [chain_coordinate f (fun v => X ξ v t) u a
      (hf.1.differentiable (by simp)).differentiableAt
      ((hreg.1 ξ t ht).differentiable (by simp)).differentiableAt]
    simp only [euclidGrad, hj d γ b W N X hb hN hW hX G hG _ _ _ _ _ ht]
  have hF'm (u : EuclidCoords ι d) : Measurable (F' u) := by
    have hGm : Measurable (fun ξ => G (ξ,u) t 0) :=
      hG.1.comp ((measurable_id.prodMk measurable_const).prodMk
        (measurable_const.prodMk measurable_const))
    have hsum (a : EuclidCoord ι d) :
        Measurable (fun ξ => F' u ξ (Pi.single a 1)) := by
      simp_rw [hcoord]
      apply Finset.measurable_sum
      intro e _
      apply Measurable.mul
      · exact (measurable_pi_apply a).comp ((measurable_pi_apply e).comp hGm)
      · exact ((hf.1.continuous_fderiv (by simp)).clm_apply continuous_const).measurable.comp
          (hXm u)
    have heq : F' u = fun ξ => ∑ a : EuclidCoord ι d,
        (F' u ξ (Pi.single a 1)) • (ContinuousLinearMap.proj (R := ℝ) a) := by
      funext ξ
      ext v
      rw [linear_apply_sum]
      simp only [_root_.sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      exact sum_congr rfl fun a _ => mul_comm _ _
    rw [heq]
    exact Finset.measurable_sum _ fun a _ => (hsum a).smul measurable_const
  obtain ⟨C0, k0, hC0, hb0⟩ := hf.2 0
  have hFi : Integrable (F z) N.law := by
    apply ((integrable_shifted_power hm (fun _ => norm_nonneg _) 1
      (by norm_num) k0).const_mul C0).mono' (hFm z).aestronglyMeasurable
    filter_upwards [] with ξ
    simpa only [F, m, norm_iteratedFDeriv_zero] using hb0 (X ξ z t)
  obtain ⟨C, k, hC, hbound⟩ := hf.2 1
  let M := fun ξ => C * (1 + (D : ℝ) + m ξ) ^ k * (D : ℝ)
  have hMi : Integrable M N.law :=
    ((integrable_shifted_power hm (fun _ => norm_nonneg _) (1 + (D : ℝ))
      (by positivity) k).const_mul C).mul_const _
  have hMb (ξ : N.Ω) (u : EuclidCoords ι d) (hu : u ∈ Metric.ball z 1) :
      ‖F' u ξ‖ ≤ M ξ := by
    have hL := (lipschitzWith_iff_norm_sub_le.mp (hD ξ)) u z
    have huz : ‖u-z‖ ≤ 1 := by
      rw [← dist_eq_norm]
      exact (show dist u z < 1 from hu).le
    have hDu : (D : ℝ) * ‖u-z‖ ≤ (D : ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left huz D.coe_nonneg
    have hxu : ‖X ξ u t‖ ≤ (D : ℝ) + m ξ := by
      calc
        ‖X ξ u t‖ ≤ ‖X ξ u t - X ξ z t‖ + ‖X ξ z t‖ := norm_le_norm_sub_add _ _
        _ ≤ _ := add_le_add_left (hL.trans hDu) _
    change ‖fderiv ℝ (f ∘ (fun v => X ξ v t)) u‖ ≤ _
    rw [fderiv_comp u (hf.1.differentiable (by simp)).differentiableAt
      ((hreg.1 ξ t ht).differentiable (by simp)).differentiableAt]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    apply mul_le_mul
    · rw [← norm_iteratedFDeriv_one]
      exact (hbound _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) _) hC)
    · exact norm_fderiv_le_of_lipschitz ℝ (hD ξ)
    · exact norm_nonneg _
    · positivity
  have hI' : Integrable (F' z) N.law :=
    hMi.mono' (hF'm z).aestronglyMeasurable
      (ae_of_all _ fun ξ => hMb ξ z (Metric.mem_ball_self zero_lt_one))
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds z zero_lt_one) (Eventually.of_forall
      fun u => (hFm u).aestronglyMeasurable) hFi (hF'm z).aestronglyMeasurable
    (ae_of_all _ hMb) hMi (ae_of_all _ fun ξ u _ => (hFd u ξ).hasFDerivAt)
  change fderiv ℝ (fun u => ∫ ξ, F u ξ ∂N.law) z (Pi.single c 1) = _
  rw [hd.fderiv, ContinuousLinearMap.integral_apply hI']
  simp only [hcoord, euclidVectorHeat]

end

end SigmaModel
