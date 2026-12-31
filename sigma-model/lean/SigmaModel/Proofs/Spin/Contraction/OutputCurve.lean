module

public import SigmaModel.Proofs.Spin.Contraction.FixedPoleCoordinates
public import SigmaModel.Proofs.Spin.Contraction.OutputWeights

/-!
# Realizing output tangent directions

L3439. The affine coordinate variation represents the velocity in the
actual output seminorm. The pinned coordinate stays at the pole.
-/

public section

namespace SigmaModel.SpinContraction

open Bg Filter
open scoped Topology

/-- A tangent velocity fixing the central auxiliary block is obtained from
an affine variation of the fixed-pole coordinates. -/
theorem outputAt_tangent_curve {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (V : Config ((spinAux L r).Grp 1) n) (u : (spinAux L r).Grp 1 → Amb n)
    (hu₀ : u 0 = 0) (ht : ∀ y, inner ℝ (V y : Amb n) (u y) = 0)
    (hσ : 0 < D.σ) (hg₀ : spinNoise D.b ≠ 0)
    (hg : |spinNoise D.b| * (2 * D.σ ^ 20) ≤ 1 / 2)
    (hV : ∀ y, 0 < inner ℝ (V 0 : Amb n) (V y : Amb n))
    (hw : ∀ y, ‖D.coords V y‖ < D.σ ^ 20) :
    let e := V 0
    let g := spinNoise D.b
    let w := fun j : (spinAux L r).Grp 1 × Fin n => D.coords V j.1 j.2
    let h := fun j : (spinAux L r).Grp 1 × Fin n => (g⁻¹ • spinProj (e : Amb n) (u j.1)) j.2
    HasDerivAt (fun t : ℝ => ambientConfig (D.outputAt e (w + t • h))) u 0 := by
  intro e g w h
  apply hasDerivAt_pi.mpr
  intro y
  by_cases hy : y = 0
  · subst y
    simp only [ambientConfig, SpinAuxiliary.outputAt, ite_true, hu₀]
    exact hasDerivAt_const _ _
  let a := spinProj (e : Amb n) (V y : Amb n)
  let k := spinProj (e : Amb n) (u y)
  let w' := D.coords V y
  let h' := g⁻¹ • k
  have he : g • w' = a := by
    change g • (g⁻¹ • spinProj (e : Amb n) (V y : Amb n)) = a
    rw [smul_smul, mul_inv_cancel₀ hg₀, one_smul]
  have hk : g • h' = k := by
    rw [show h' = g⁻¹ • k from rfl, smul_smul, mul_inv_cancel₀ hg₀, one_smul]
  have hsmall : ‖a‖ ≤ 1 / 2 := by
    rw [← he, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ((hw y).le.trans
      (by nlinarith only [pow_nonneg hσ.le 20])) (abs_nonneg _)).trans hg
  have Hd := graph_tangent_curve e (V y) (u y) (hV y) (ht y) hsmall
  have hloc : ∀ᶠ t : ℝ in 𝓝 0, ‖w' + t • h'‖ < D.σ ^ 20 := by
    have hc : Continuous (fun t : ℝ => ‖w' + t • h'‖) := by fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hw y)
  refine Hd.congr_of_eventuallyEq ?_
  filter_upwards [hloc] with t ht₁
  simp only [ambientConfig, SpinAuxiliary.outputAt, hy, ite_false]
  change (spinChartPoint e g D.σ (spinChartProject e (w + t • h) y) : Amb n) = _
  rw [chartPoint_eq_clipped_graph e hσ (hg.trans_lt (by norm_num))]
  let z := spinChartProject e (w + t • h) y
  have htan (v : Amb n) : inner ℝ (e : Amb n) (spinProj (e : Amb n) v) = 0 := by
    have he : ‖(e : Amb n)‖ = 1 := by simp
    simp [spinProj, inner_sub_right, real_inner_smul_right, he]
  have hz : (z : Amb n) = w' + t • h' := by
    change spinProj (e : Amb n) (w' + t • h') = _
    have hw' : inner ℝ (e : Amb n) w' = 0 := by
      change inner ℝ (e : Amb n) (g⁻¹ • a) = 0
      rw [real_inner_smul_right, htan, mul_zero]
    have hh' : inner ℝ (e : Amb n) h' = 0 := by
      dsimp only [h']
      rw [real_inner_smul_right, htan, mul_zero]
    simp [spinProj, inner_add_right, real_inner_smul_right, hw', hh']
  have hclip : spinChartClip D.σ z = z := by
    apply radialClip_eq_self (pow_pos hσ 20)
    change ‖(z : Amb n)‖ ≤ _
    rw [hz]
    exact ht₁.le
  change spinGraphChart e (g • spinChartClip D.σ z) = _
  rw [hclip, spinGraphChart]
  have H : (g • z : SpinTangent e).val = a + t • k := by
    change g • (z : Amb n) = _
    rw [hz, smul_add, smul_comm g t, he, hk]
  change √(1 - ‖(g • z : SpinTangent e).val‖ ^ 2) • (e : Amb n) +
    (g • z : SpinTangent e).val = _
  rw [H]
  abel

end SigmaModel.SpinContraction
