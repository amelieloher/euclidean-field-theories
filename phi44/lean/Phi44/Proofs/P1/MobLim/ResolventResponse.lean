module

public import Phi44.Statements.S1314.Generator
public import Phi44.Proofs.P1.MobLim.Slow
public import Phi44.Proofs.P1.MobLim.SpinSpan
import Phi44.Proofs.P1.MobLim.Form
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Spin projection of the gradient resolvent

Testing the generator form equation on the spin span and its orthogonal
complement gives the shifted response equation of Theorem E, lines 5027–5034.
-/

open Filter MeasureTheory
open scoped InnerProductSpace

namespace Phi44.Proofs.MobLim

variable {μ : Measure Field} [IsProbabilityMeasure μ]

private theorem mean_add (V W : VecL2 μ) :
    meanGrad μ (V + W) = meanGrad μ V + meanGrad μ W := by
  simp only [meanGrad]
  rw [integral_congr_ae (Lp.coeFn_add V W)]
  exact integral_add ((Lp.memLp V).integrable (by norm_num))
    ((Lp.memLp W).integrable (by norm_num))

private theorem mean_sub (V W : VecL2 μ) :
    meanGrad μ (V - W) = meanGrad μ V - meanGrad μ W := by
  simp only [meanGrad]
  rw [integral_congr_ae (Lp.coeFn_sub V W)]
  exact integral_sub ((Lp.memLp V).integrable (by norm_num))
    ((Lp.memLp W).integrable (by norm_num))

private theorem const_inner_mean (f : Ell2) (V : VecL2 μ) :
    ⟪Lp.const 2 μ f, V⟫_ℝ = ⟪f, meanGrad μ V⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, meanGrad, ← integral_inner ((Lp.memLp V).integrable (by norm_num))]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 μ f] with x hx
  rw [hx, Function.const_apply]

private theorem mean_center (V : VecL2 μ) : meanGrad μ (centredField μ V) = 0 := by
  rw [centredField, mean_sub, meanGrad_const, sub_self]

private theorem center_sub (V W : VecL2 μ) :
    centredField μ (V - W) = centredField μ V - centredField μ W := by
  simp only [centredField, mean_sub, map_sub]
  abel

private theorem gradient_inner_split (V W : VecL2 μ) :
    ⟪V, W⟫_ℝ = ⟪meanGrad μ V, meanGrad μ W⟫_ℝ +
      ⟪centredField μ V, centredField μ W⟫_ℝ := by
  have hrep (X : VecL2 μ) : X = Lp.const 2 μ (meanGrad μ X) + centredField μ X := by
    rw [centredField]
    abel
  conv_lhs => rw [hrep V, inner_add_left, const_inner_mean]
  congr 1
  conv_lhs => rw [hrep W, inner_add_right]
  rw [real_inner_comm (Lp.const 2 μ (meanGrad μ W)) (centredField μ V),
    const_inner_mean, mean_center, inner_zero_right, zero_add]

/-- The mean gradient of the generator resolvent solves the compressed
equation. Its pairings with spin gradients give the coefficients of the
static covariance minus the shifted resolvent. -/
public theorem gradResolvent_spinResponse
    {C s : ℝ} (hs : 0 < s) (hc : GradientClosable μ)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖)
    (hspin : ∀ x : Site, MemLp (fun ψ : Field => ψ x) 2 μ)
    (F : spinSpan μ) {U : L2 μ} (hU : IsGradResolvent μ s (F : L2 μ) U) :
    ∃ k : Ell2,
      spinEnergyResponse hs hC k =
        spinGradient hc hC hspin ((spinSpan μ).toSubmodule.orthogonalProjectionOnto U) ∧
      ∀ G : spinSpan μ,
        ⟪spinGradient hc hC hspin G, k⟫_ℝ = ⟪(G : L2 μ), (F : L2 μ)⟫_ℝ - s * ⟪(G : L2 μ), U⟫_ℝ := by
  obtain ⟨V, hV, hform⟩ := hU
  let f := spinGradient hc hC hspin ((spinSpan μ).toSubmodule.orthogonalProjectionOnto U)
  let Ψ := U - linearPart μ U
  let W := V - Lp.const 2 μ f
  let k := meanGrad μ V
  have hk : k = f + meanGrad μ W := by
    change meanGrad μ V = _
    calc
      _ = meanGrad μ (Lp.const 2 μ f + W) := congrArg (meanGrad μ) (by dsimp [W]; abel)
      _ = _ := by rw [mean_add, meanGrad_const]
  have hcenter : centredField μ V = centredField μ W := by
    have hz : centredField μ (Lp.const 2 μ f) = 0 := by
      rw [centredField, meanGrad_const, sub_self]
    rw [show W = V - Lp.const 2 μ f from rfl, center_sub, hz, sub_zero]
  have ⟨hW, hΨ⟩ := gradient_split hc hC hspin hV
  change (Ψ, W) ∈ gradGraph μ at hW
  have hslow (G : L2 μ) (Z : VecL2 μ) (hG : (G, Z) ∈ gradGraph μ)
      (hp : G ∈ (spinSpan μ).toSubmoduleᗮ) :
      ⟪centredField μ W, centredField μ Z⟫_ℝ + s * ⟪Ψ, G⟫_ℝ = ⟪-k, meanGrad μ Z⟫_ℝ := by
    have hh := hform G Z hG
    have hzero : ⟪G, (F : L2 μ)⟫_ℝ = 0 :=
      (real_inner_comm (F : L2 μ) G).trans (hp F F.property)
    have hproj : ⟪G, linearPart μ U⟫_ℝ = 0 :=
      (real_inner_comm (linearPart μ U) G).trans (hp _
        (((spinSpan μ).toSubmodule.orthogonalProjectionOnto U).property))
    rw [hzero, gradient_inner_split, hcenter, real_inner_comm (meanGrad μ V) (meanGrad μ Z),
      real_inner_comm (centredField μ W) (centredField μ Z), real_inner_comm U G] at hh
    rw [show Ψ = U - linearPart μ U from rfl, inner_sub_left,
      real_inner_comm G (linearPart μ U), hproj, sub_zero, inner_neg_left]
    change _ = -⟪meanGrad μ V, meanGrad μ Z⟫_ℝ
    linarith only [hh]
  let r := slowResponseGraph hs hC (-k)
  obtain ⟨hr, hrp, hrform⟩ := slowResponseGraph_spec hs hC (-k)
  have heq : r.1 = Ψ ∧ r.2 = W := by
    have hd : (r.1 - Ψ, r.2 - W) ∈ gradGraph μ := (gradGraph μ).sub_mem hr hW
    have hdp := (spinSpan μ).toSubmoduleᗮ.sub_mem hrp hΨ
    have h₁ := hrform (r.1 - Ψ) (r.2 - W) hd hdp
    have h₂ := hslow (r.1 - Ψ) (r.2 - W) hd hdp
    have hz : ‖centredField μ (r.2 - W)‖ ^ 2 + s * ‖r.1 - Ψ‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq (centredField μ (r.2 - W)),
        ← real_inner_self_eq_norm_sq (r.1 - Ψ)]
      calc
        _ = (⟪centredField μ r.2, centredField μ (r.2 - W)⟫_ℝ +
              s * ⟪r.1, r.1 - Ψ⟫_ℝ) -
            (⟪centredField μ W, centredField μ (r.2 - W)⟫_ℝ +
              s * ⟪Ψ, r.1 - Ψ⟫_ℝ) := by
          conv_lhs =>
            congr
            · lhs
              rw [center_sub]
            · rw [inner_sub_left]
          rw [inner_sub_left]
          ring
        _ = 0 := by rw [h₁, h₂, sub_self]
    have hnorm : ‖r.1 - Ψ‖ = 0 := by
      by_contra hn
      have hpos : 0 < s * ‖r.1 - Ψ‖ ^ 2 := mul_pos hs (sq_pos_of_ne_zero hn)
      linarith only [hz, hpos, sq_nonneg ‖centredField μ (r.2 - W)‖]
    have hfirst := sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    refine ⟨hfirst, sub_eq_zero.mp (hc _ ?_)⟩
    rwa [hfirst, sub_self] at hd
  refine ⟨k, ?_, fun G => ?_⟩
  · have hm : -(slowCompression hs hC) k = meanGrad μ W := by
      rw [← map_neg, slowCompression_apply, ← heq.2]
    rw [spinEnergyResponse_apply]
    change k + (slowCompression hs hC) k = f
    nth_rw 1 [hk]
    rw [← hm]
    abel
  · have hh := hform (G : L2 μ) (Lp.const 2 μ (spinGradient hc hC hspin G))
      (spinGradient_graph hc hC hspin G)
    rw [const_inner_mean] at hh
    exact eq_sub_of_add_eq hh

end Phi44.Proofs.MobLim
