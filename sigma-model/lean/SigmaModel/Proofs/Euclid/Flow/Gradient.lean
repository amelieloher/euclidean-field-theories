module

public import SigmaModel.Statements.Euclid.Flow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Gradient calculus for the flow, P2:L2570, L2581. -/

public section

namespace SigmaModel
namespace EuclidFlowTools

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {W : EuclidCoords ι d → ℝ}

theorem contDiff_grad (hW : Bg.HasPolynomialJets W) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (euclidGrad W) := by
  apply contDiff_pi.mpr
  intro c
  exact (hW.1.fderiv_right (by simp)).clm_apply contDiff_const

theorem fderiv_grad_coord (z v : EuclidCoords ι d)
    (c : EuclidCoord ι d) :
    fderiv ℝ (fun x => euclidGrad W x c) z v =
      ∑ e, euclidHess W z c e * v e := by
  have hv : v = ∑ e : EuclidCoord ι d, v e • Pi.single e (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  apply sum_congr rfl
  intro e _
  rw [map_smul]
  change v e * euclidHess W z c e = euclidHess W z c e * v e
  exact mul_comm _ _

theorem grad_mono {γ : ℝ} (hW : EuclidPotential W γ) (x y : EuclidCoords ι d) :
    γ * (∑ c, (x c - y c)^2) ≤
      ∑ c, (x c - y c) * (euclidGrad W x c - euclidGrad W y c) := by
  let v := x - y
  let line : ℝ → EuclidCoords ι d := fun s => y + s • v
  let f : ℝ → ℝ := fun s =>
    (∑ c, v c * euclidGrad W (line s) c) - s * (γ * ∑ c, v c ^ 2)
  have hd (s : ℝ) : HasDerivAt f
      ((∑ c, v c * ∑ e, euclidHess W (line s) c e * v e) -
        γ * ∑ c, v c ^ 2) s := by
    have hl : HasDerivAt line v s := by
      simpa [line] using (hasDerivAt_id s).smul_const v |>.const_add y
    have hc (c : EuclidCoord ι d) : HasDerivAt (fun s => euclidGrad W (line s) c)
        (∑ e, euclidHess W (line s) c e * v e) s := by
      rw [← fderiv_grad_coord]
      exact ((contDiff_pi.mp (contDiff_grad hW.2.1) c).differentiable
        (by simp) _).hasFDerivAt.comp_hasDerivAt s hl
    have hsum := HasDerivAt.sum (u := Finset.univ)
      (fun c _ => (hc c).const_mul (v c))
    convert hsum.sub ((hasDerivAt_id s).mul_const (γ * ∑ c, v c ^ 2)) using 1
    · ext r
      simp [f]
    · simp
  have hm : MonotoneOn f (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · exact Continuous.continuousOn (continuous_iff_continuousAt.mpr
        (fun s => (hd s).continuousAt))
    · exact fun s _ => (hd s).differentiableAt.differentiableWithinAt
    · intro s _
      rw [(hd s).deriv]
      have h := hW.2.2.1 (line s) v
      simpa only [mul_sum, mul_assoc, sub_nonneg] using h
  have h := hm (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) (by norm_num : (0 : ℝ) ≤ 1)
  have hl : line 1 = x := by simp [line, v]
  simp only [f, line, zero_smul, add_zero, zero_mul, sub_zero, one_mul] at h
  change (∑ c, v c * euclidGrad W y c) ≤
    (∑ c, v c * euclidGrad W (line 1) c) - γ * ∑ c, v c ^ 2 at h
  rw [hl] at h
  simp only [mul_sub, sum_sub_distrib]
  change γ * (∑ c, v c ^ 2) ≤
    (∑ c, v c * euclidGrad W x c) - ∑ c, v c * euclidGrad W y c
  linarith

theorem grad_lipschitz {γ : ℝ} (hW : EuclidPotential W γ) :
    ∃ L : NNReal, LipschitzWith L (euclidGrad W) := by
  obtain ⟨K, hK⟩ := hW.2.2.2
  let L : NNReal := ⟨Fintype.card (EuclidCoord ι d) * max K 0, by positivity⟩
  refine ⟨L, lipschitzWith_of_nnnorm_fderiv_le
    ((contDiff_grad hW.2.1).differentiable (by simp)) ?_⟩
  intro x
  change ‖fderiv ℝ (euclidGrad W) x‖ ≤ (L : ℝ)
  apply ContinuousLinearMap.opNorm_le_bound _ L.coe_nonneg
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro c
  have hd := (contDiff_grad hW.2.1).differentiable (by simp) x
  have he := congrArg (fun A : EuclidCoords ι d →L[ℝ] ℝ => A v) (fderiv_apply hd c)
  change fderiv ℝ (fun x => euclidGrad W x c) x v =
    (fderiv ℝ (euclidGrad W) x) v c at he
  rw [← he, fderiv_grad_coord]
  calc
    ‖∑ e, euclidHess W x c e * v e‖ ≤ ∑ e, ‖euclidHess W x c e * v e‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _e : EuclidCoord ι d, max K 0 * ‖v‖ := by
      apply sum_le_sum
      intro e _
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul ((hK x c e).trans (le_max_left ..))
        (norm_le_pi_norm v e) (norm_nonneg _) (le_max_right ..)
    _ = (L : ℝ) * ‖v‖ := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      change (Fintype.card (EuclidCoord ι d) : ℝ) * (max K 0 * ‖v‖) =
        (Fintype.card (EuclidCoord ι d) * max K 0) * ‖v‖
      ring

theorem grad_polynomial_jets (hW : Bg.HasPolynomialJets W) (r : ℕ) :
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
      ∀ z, ‖iteratedFDeriv ℝ r (euclidGrad W) z‖ ≤ C * (1+‖z‖)^k := by
  let L : (EuclidCoords ι d →L[ℝ] ℝ) →L[ℝ] EuclidCoords ι d :=
    ContinuousLinearMap.pi (fun c => ContinuousLinearMap.apply ℝ ℝ (Pi.single c 1))
  have he : euclidGrad W = L ∘ fderiv ℝ W := by rfl
  obtain ⟨C,k,hC,h⟩ := hW.2 (r+1)
  refine ⟨‖L‖*C,k,by positivity, fun z => ?_⟩
  rw [he]
  refine (L.norm_iteratedFDeriv_comp_left
    (hW.1.fderiv_right (by simp : (↑(⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤
      (↑(⊤ : ℕ∞) : WithTop ℕ∞))).contDiffAt (by simp)).trans ?_
  rw [norm_iteratedFDeriv_fderiv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h z) (norm_nonneg _)

end EuclidFlowTools
end SigmaModel
