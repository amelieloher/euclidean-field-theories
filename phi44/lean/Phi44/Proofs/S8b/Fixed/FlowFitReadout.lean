module

public import Phi44.Proofs.S8b.Fixed.FitEvaluation
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.Closed.ProofsReferenceTotalsPartRef
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Reading the scalar fit and the differentiated coordinates of the
physical flow at a point of the shooting interval. -/

open Finset Filter Set Matrix MeasureTheory
open scoped Matrix ContDiff Topology

namespace Phi44.Proofs.Fixed

variable {b Q M m : ℕ} [NeZero b] [NeZero Q]

private theorem flow_avg_bare_deriv (hAvg : FlowGaussianAverages.Stmt)
    (hb : 3 ≤ b) (ho : Odd b) (hQ : Even Q) {g : ℝ} (hg : 0 < g) (hm : m ≤ M)
    {l v t : ℝ} (hv : v ∈ Icc (1 / 2 : ℝ) 2) (ht : t ∈ Ioc (0 : ℝ) 1)
    (x y : TorusSite (levelSide Q b M m)) :
    let N := levelSide Q b M m
    let F (u : ℝ) := flowEnergy b Q M u g m
    HasDerivAt (fun u => refAvgHessian b m N v t (F u) x y)
      (refAvgHessian b m N v t (fun φ => deriv (fun a => F a φ) l) x y) l := by
  dsimp only
  let N := levelSide Q b M m
  let F (u : ℝ) := flowEnergy b Q M u g m
  let s := ((b : ℝ) ^ m) ^ 2
  have hs : s ≠ 0 := by
    have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
    dsimp [s]
    positivity
  have hh := hAvg b Q M hb ho hQ l g hg m hm v hv t ht 2 (by simp) ![x, y]
  have hDiff := hh.2.2.2.2.2
  have hraw : (fun φ => deriv (fun a => F a φ) l) = fun φ => s * bareDeriv b m F l φ := by
    funext φ
    change deriv (fun a => F a φ) l = s * (((b : ℝ) ^ m)⁻¹ ^ 2 * deriv (fun a => F a φ) l)
    rw [inv_pow ((b : ℝ) ^ m) 2]
    change _ = s * (s⁻¹ * _)
    rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  change HasDerivAt _ (∫ φ, derivEntry 2 (fun ψ => deriv (fun a => F a ψ) l) φ ![x, y]
    ∂refLaw b m N v t) l
  rw [hraw]
  have he (φ : TorusField N) : derivEntry 2 (fun ψ => s * bareDeriv b m F l ψ) φ ![x, y] =
      s * derivEntry 2 (bareDeriv b m F l) φ ![x, y] := by
    unfold derivEntry
    change iteratedFDeriv ℝ 2 (fun ψ => s • bareDeriv b m F l ψ) φ _ = _
    have hc : ContDiff ℝ 2 (bareDeriv b m F l) := hh.2.2.1
    rw [iteratedFDeriv_const_smul_apply' hc.contDiffAt, _root_.smul_apply, smul_eq_mul]
  simp_rw [he, integral_const_mul]
  exact hDiff

/-- At each interior fitted point, the scalar evaluation has positive
stiffness slope and gives the fitted coupling and normalized response. -/
public theorem flow_fit_readout (hAvg : FlowGaussianAverages.Stmt)
    (hb : 3 ≤ b) (ho : Odd b) (hQ : Even Q) {g : ℝ} (hg : 0 < g) (hm : m ≤ M)
    {t θ : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) {U : Set ℝ} (hU : IsOpen U)
    {ν r gm : ℝ → ℝ} {l : ℝ} (hl : l ∈ U)
    (hν : DifferentiableAt ℝ ν l) (hr : DifferentiableAt ℝ r l)
    (hco : ∀ a ∈ U, IsCoords b m (levelSide Q b M m) θ t (flowEnergy b Q M a g m)
      (ν a) (r a) (gm a))
    (hv : ν l ∈ Ioo (1 / 2 : ℝ) 2)
    {ρ E : ℝ} (hρ : 0 ≤ ρ) (hE : 0 ≤ E)
    (h4 : DerivBound ρ 4 (flowEnergy b Q M l g m) E)
    (hFit : ∃ D : ℝ → ℝ, ∀ v ∈ Icc (1 / 2 : ℝ) 2,
      HasDerivWithinAt (coordPsi b m (levelSide Q b M m) t (flowEnergy b Q M l g m))
        (D v) (Icc (1 / 2) 2) v ∧ 1 / 2 ≤ D v) :
    let S := evaluateFit b m (levelSide Q b M m) (fun u => flowEnergy b Q M u g m) l (ν l) t
    1 / 2 ≤ S.psiStiff ∧ gm l = S.coupling ∧ zCoord b m ν r l = ((b : ℝ) ^ m)⁻¹ ^ 2 * S.scaledZ := by
  dsimp only
  let N := levelSide Q b M m
  let F (u : ℝ) := flowEnergy b Q M u g m
  let S := evaluateFit b m N F l (ν l) t
  have hc := hco l hl
  have hvI := Ioo_subset_Icc_self hv
  obtain ⟨_, _, _, _, hRef⟩ := referenceTotalsPartRef
  have hN : Even N := hQ.mul_right _
  have hsize := hc.1.2.1
  have hR (v : ℝ) (hv : v ∈ Icc (1 / 2 : ℝ) 2) :=
    hRef b hb ho N hN m v hv t ht hsize
  have hT (v : ℝ) (hv : v ∈ Icc (1 / 2 : ℝ) 2) :
      matrixTotal (refInvDerivT b m N v t) = ((1 + t * tau b m)⁻¹) ^ 2 ∧
      matrixTotal (refCov b m N v t)⁻¹ = t * (1 + t * tau b m)⁻¹ :=
    ⟨(hR v hv).2.2.2.2.1, (hR v hv).2.2.2.1⟩
  have hP : tensorTotal (quarticProfile b m N (ν l) t) = ((1 + t * tau b m)⁻¹) ^ 4 :=
    (hR (ν l) hvI).2.2.2.2.2.2.1
  obtain ⟨D, hD⟩ := hFit
  have hSlope : HasDerivAt (coordPsi b m N t (F l)) S.psiStiff (ν l) :=
    evaluateFit_stiff_deriv (F := F) (l := l) hv ht.1 hρ hE hc.1.2.2.1 h4 (fun v hv => (hT v hv).1)
  have he := hSlope.unique ((hD (ν l) hvI).1.hasDerivAt (Icc_mem_nhds hv.1 hv.2))
  have hd : 1 / 2 ≤ S.psiStiff := he.symm ▸ (hD (ν l) hvI).2
  refine ⟨hd, (evaluateFit_coupling hc hP).symm, ?_⟩
  have hA (x y : TorusSite N) : ContDiffAt ℝ 1
      (fun p : ℝ × ℝ => refAvgHessian b m N p.2 t (F p.1) x y) (l, ν l) := by
    have hh := (hAvg b Q M hb ho hQ l g hg m hm (ν l) hvI t ht 2 (by simp) ![x, y]).2.2.2.2.1
    exact hh.comp (l, ν l) (show ContDiffAt ℝ 1 (fun p : ℝ × ℝ => (p.1, p.2, t)) (l, ν l) by fun_prop)
  exact evaluateFit_z (F := F) hU hl ht.1 hν hr hco hv hρ hE h4 hA
    (flow_avg_bare_deriv hAvg hb ho hQ hg hm (l := l) hvI ht) hT hd

end Phi44.Proofs.Fixed
