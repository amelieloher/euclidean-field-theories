module

public import SigmaModel.Proofs.Spin.Contraction.ChartReadout
public import SigmaModel.Proofs.Spin.Contraction.TangentCurve

/-!
# Fixed-pole coordinates of output variations

L3439. On the clipping plateau the chart coordinates of a tangent field
are the field itself, and affine coordinate variations realize the
prescribed output velocity.
-/

public section

namespace SigmaModel.SpinContraction

open Bg Filter
open scoped Topology RealInnerProductSpace

private theorem spinProj_graph {n : ℕ} (e : Sph n) (v : SpinTangent e) :
    spinProj (e : Amb n) (spinGraphChart e v) = (v : Amb n) := by
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have hv := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  simp only [spinGraphChart, spinProj, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he, one_pow, mul_one, hv, add_zero]
  abel

/-- The scaled coordinates of a chart output agree with its tangent parameters. -/
theorem outputAt_coords {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n) (e : Sph n)
    (w : (spinAux L r).Grp 1 → Amb n) (hσ : 0 < D.σ) (hg₀ : spinNoise D.b ≠ 0)
    (hg : |spinNoise D.b| * (2 * D.σ ^ 20) < 1)
    (hw₀ : w 0 = 0) (hw : ∀ y, ‖w y‖ ≤ D.σ ^ 20)
    (ht : ∀ y, inner ℝ (e : Amb n) (w y) = 0) :
    D.coords (D.outputAt e (fun j => w j.1 j.2)) = w := by
  let V := D.outputAt e (fun j => w j.1 j.2)
  have he : SpinAuxiliary.pole (L := L) (r := r) V = e := by
    simp [SpinAuxiliary.pole, V, SpinAuxiliary.outputAt]
  funext y
  unfold SpinAuxiliary.coords
  rw [he]
  change (spinNoise D.b)⁻¹ • spinProj (e : Amb n) (V y : Amb n) = w y
  by_cases hy : y = 0
  · subst y
    have h : V 0 = e := he
    rw [h, hw₀]
    simp [spinProj]
  · have hV : V y = spinChartPoint e (spinNoise D.b) D.σ
        (spinChartProject e (fun j => w j.1 j.2) y) := by
      simp [V, SpinAuxiliary.outputAt, hy, spinChartReadAmbient]
    let u := spinChartProject e (fun j => w j.1 j.2) y
    have hu : (u : Amb n) = w y := by
      change spinProj (e : Amb n) (w y) = w y
      simp [spinProj, ht y]
    have hclip : spinChartClip D.σ u = u := by
      apply radialClip_eq_self (pow_pos hσ 20)
      change ‖(u : Amb n)‖ ≤ _
      rw [hu]
      exact hw y
    rw [hV, chartPoint_eq_clipped_graph e hσ hg]
    change (spinNoise D.b)⁻¹ • spinProj (e : Amb n)
      (spinGraphChart e (spinNoise D.b • spinChartClip D.σ u)) = w y
    rw [hclip, spinProj_graph]
    change (spinNoise D.b)⁻¹ • (spinNoise D.b • (u : Amb n)) = w y
    rw [smul_smul, inv_mul_cancel₀ hg₀, one_smul, hu]

/-- On the plateau the coordinate description remains exact under a local affine variation. -/
theorem outputAt_affine_coords {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (e : Sph n) (w h : (spinAux L r).Grp 1 → Amb n)
    (hσ : 0 < D.σ) (hg₀ : spinNoise D.b ≠ 0)
    (hg : |spinNoise D.b| * (2 * D.σ ^ 20) < 1)
    (hw₀ : w 0 = 0) (hh₀ : h 0 = 0) (hw : ∀ y, ‖w y‖ < D.σ ^ 20)
    (ht : ∀ y, inner ℝ (e : Amb n) (w y) = 0)
    (ht' : ∀ y, inner ℝ (e : Amb n) (h y) = 0) :
    (fun t : ℝ => D.coords (D.outputAt e (fun j => (w j.1 + t • h j.1) j.2))) =ᶠ[𝓝 0]
      fun t => w + t • h := by
  have H (y : (spinAux L r).Grp 1) : ∀ᶠ t : ℝ in 𝓝 0, ‖w y + t • h y‖ < D.σ ^ 20 := by
    have hc : Continuous (fun t : ℝ => ‖w y + t • h y‖) := by fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hw y)
  filter_upwards [eventually_all.mpr H] with t ht₁
  exact outputAt_coords D e (w + t • h) hσ hg₀ hg (by simp [hw₀, hh₀])
    (fun y => (ht₁ y).le) (fun y => by
      simp only [Pi.add_apply, Pi.smul_apply, inner_add_right, real_inner_smul_right,
        ht, ht', mul_zero, add_zero])

end SigmaModel.SpinContraction
