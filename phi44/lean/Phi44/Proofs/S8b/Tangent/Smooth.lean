module

public import Phi44.Statements.S8a.Coordinates
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceSmooth
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Regularity of the coordinate equations in all three parameters. -/

namespace Phi44.Proofs

open Filter Set
open scoped Topology ContDiff Matrix

variable {b Q M m : ℕ} [NeZero b] [NeZero Q]

/-- Joint smoothness of the derivative of the reference precision. -/
public theorem tangent_mass_kernel_smooth (b N : ℕ) [NeZero b] [NeZero N] (m : ℕ)
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x y : TorusSite N) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => refInvDerivT b m N p.1 p.2 x y) (ν, t) := by
  let P (p : ℝ × ℝ) := (refCov b m N p.1 p.2)⁻¹ x y
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  have hp := ((referenceMatricesContDiff b N m).1 x y).2
  have hL : ContDiffAt ℝ 1 (fderiv ℝ P) (ν, t) :=
    (hp.contDiffAt (hopen.mem_nhds (show (ν, t) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨hν, ht⟩))).fderiv_right (by simp)
  have he : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => fderiv ℝ P p (0, 1)) (ν, t) :=
    hL.clm_apply contDiffAt_const
  apply he.congr_of_eventuallyEq
  filter_upwards [hopen.mem_nhds (show (ν, t) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨hν, ht⟩)]
    with p hpos
  have hf := (hp.contDiffAt (hopen.mem_nhds hpos)).differentiableAt (by simp)
  have hpar : HasDerivAt (fun u : ℝ => (p.1, u)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt p.2 hpar).deriv

/-- The order-two and order-four averages and the fitted equation are
jointly continuously differentiable in the bare mass, stiffness, and
scheduled mass. -/
public theorem tangent_equations_smooth (h : FlowGaussianAverages.Stmt)
    (hb : 3 ≤ b) (ho : Odd b) (he : Even Q) {g : ℝ} (hg : 0 < g) (hm : m ≤ M) {l v t : ℝ}
    (hv : v ∈ Icc (1 / 2 : ℝ) 2) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hden : matrixTotal (refInvDerivT b m (levelSide Q b M m) v t) ≠ 0) :
    let N := levelSide Q b M m
    let H := fun s => flowEnergy b Q M s g m
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ => matrixTotal
      (refAvgHessian b m N p.2.1 p.2.2 (H p.1))) (l, v, t) ∧
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ =>
      tensorTotal (refAvgDeriv b m N p.2.1 p.2.2 4 (H p.1))) (l, v, t) ∧
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ => coordPsi b m N p.2.2 (H p.1) p.2.1) (l, v, t) := by
  intro N H
  have hv₀ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hv.1
  have hA (x y : TorusSite N) :
      ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ => refAvgHessian b m N p.2.1 p.2.2 (H p.1) x y)
        (l, v, t) :=
    (h b Q M hb ho he l g hg m hm v hv t ht 2 (by simp) ![x, y]).2.2.2.2.1
  have hB (x y : TorusSite N) :
      ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ => coordB b m N p.2.2 (H p.1) p.2.1 x y)
        (l, v, t) := by
    have hc : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (refCov b m N p.1 p.2)⁻¹ x y) (v, t) :=
      ((referenceMatricesContDiff b N m).1 x y).2.contDiffAt
        ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hv₀, ht.1⟩)
    exact (hA x y).sub ((hc.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp (l, v, t) contDiffAt_snd)
  have hP (x y : TorusSite N) :
      ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ => refInvDerivT b m N p.2.1 p.2.2 x y) (l, v, t) :=
    (tangent_mass_kernel_smooth b N m hv₀ ht.1 x y).comp (l, v, t) contDiffAt_snd
  refine ⟨ContDiffAt.sum fun y _ => hA 0 y, ContDiffAt.sum fun ys _ => ?_, ?_⟩
  · exact (h b Q M hb ho he l g hg m hm v hv t ht 4 (by simp) (Fin.cons 0 ys)).2.2.2.2.1
  · have hSB : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ =>
        secondMoment (coordB b m N p.2.2 (H p.1) p.2.1)) (l, v, t) :=
      ContDiffAt.sum fun y _ => contDiffAt_const.mul (hB 0 y)
    have hTB : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ =>
        matrixTotal (coordB b m N p.2.2 (H p.1) p.2.1)) (l, v, t) :=
      ContDiffAt.sum fun y _ => hB 0 y
    have hSP : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ =>
        secondMoment (refInvDerivT b m N p.2.1 p.2.2)) (l, v, t) :=
      ContDiffAt.sum fun y _ => contDiffAt_const.mul (hP 0 y)
    have hTP : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ =>
        matrixTotal (refInvDerivT b m N p.2.1 p.2.2)) (l, v, t) :=
      ContDiffAt.sum fun y _ => hP 0 y
    exact hSB.sub ((hTB.mul hSP).div hTP hden)

end Phi44.Proofs
