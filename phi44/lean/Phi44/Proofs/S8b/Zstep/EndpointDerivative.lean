module

public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceSmooth
import Phi44.Proofs.S8b.Zstep.AverageBounds
import Phi44.Proofs.S8b.Zstep.FitDerivative
import Phi44.Proofs.S8b.Zstep.Remainder

/-! # Bounds for the differentiated fit at a flow level (paper lines 2215–2219) -/

open Filter
open scoped Topology ContDiff

namespace Phi44.Proofs

variable {b Q M : ℕ} [NeZero b] [NeZero Q]

/-- At fixed mass the total of the precision and that of its mass derivative
are constant along the stiffness curve. The differentiated fit then
controls the scaled stiffness derivative and the two mass derivatives. -/
public theorem zstep_flow_endpoint_bounds (hAvg : FlowGaussianAverages.Stmt)
    (hb : 3 ≤ b) (ho : Odd b) (hQ : Even Q) {g : ℝ} (hg : 0 < g) {m : ℕ} (hm : m ≤ M)
    {t θ : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) {S : Set ℝ} (hS : IsOpen S)
    {ν r gm : ℝ → ℝ} (hν : ContDiffOn ℝ 1 ν S) (hr : ContDiffOn ℝ 1 r S)
    (hCoords : ∀ l ∈ S, IsCoords b m (levelSide Q b M m) θ t
      (flowEnergy b Q M l g m) (ν l) (r l) (gm l))
    {l d T P : ℝ} (hl : l ∈ S) (hd : 1 / 2 ≤ d) (hT : 1 / 9 ≤ T)
    (hSlope : HasDerivAt (coordPsi b m (levelSide Q b M m) t (flowEnergy b Q M l g m)) d (ν l))
    (hTotal : ∀ v ∈ Set.Icc (1 / 2 : ℝ) 2,
      matrixTotal (refInvDerivT b m (levelSide Q b M m) v t) = T ∧
      matrixTotal (refCov b m (levelSide Q b M m) v t)⁻¹ = P)
    {ϱ C E ε : ℝ} (hϱ : 0 < ϱ) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hBound : ∀ x y, ∃ D : ℝ, HasDerivAt (fun v =>
      refAvgHessian b m (levelSide Q b M m) v t (flowEnergy b Q M l g m) x y) D (ν l) ∧
      |D| ≤ C * E * env ϱ 1 ![x, y])
    (hR : DerivRemainderLE b m (levelSide Q b M m) ϱ (ν l) t
      (bareDeriv b m (fun u => flowEnergy b Q M u g m) l) ε) :
    let W := (2 * (1 - Real.exp (-(ϱ / 4)))⁻¹) ^ 4
    ((b : ℝ) ^ m)⁻¹ ^ 2 * |deriv ν l| ≤ 2 * (2 / ϱ) ^ 2 * ε ∧
    |zCoord b m ν r l - zCirc b m (levelSide Q b M m) (ν l) t
      (bareDeriv b m (fun u => flowEnergy b Q M u g m) l)| ≤
        (9 * (C * W ^ 2) * (2 * (2 / ϱ) ^ 2)) * E * ε := by
  dsimp only
  let N := levelSide Q b M m
  let H (u : ℝ) := flowEnergy b Q M u g m
  let K (v : ℝ) := refInvDerivT b m N v t
  let A (p : ℝ × ℝ) := refAvgHessian b m N p.2 t (H p.1)
  let B (p : ℝ × ℝ) := coordB b m N t (H p.1) p.2
  let p : ℝ × ℝ := (l, ν l)
  have hνI := (hCoords l hl).2.1
  have hνpos : 0 < ν l := lt_of_lt_of_le (by norm_num) hνI.1
  have hνd := ((hν l hl).contDiffAt (hS.mem_nhds hl)).differentiableAt (by simp)
  have hrd := ((hr l hl).contDiffAt (hS.mem_nhds hl)).differentiableAt (by simp)
  have hAvgJoint (x y : TorusSite N) : ContDiffAt ℝ 1 (fun q => A q x y) p := by
    have hh := (hAvg b Q M hb ho hQ l g hg m hm (ν l) hνI t ht 2 (by simp) ![x, y]).2.2.2.2.1
    exact hh.comp p (show ContDiffAt ℝ 1 (fun q : ℝ × ℝ => (q.1, q.2, t)) p by fun_prop)
  have hAvgMass (x y : TorusSite N) :
      HasDerivAt (fun u => A (u, ν l) x y) (((b : ℝ) ^ m) ^ 2 *
        refAvgHessian b m N (ν l) t (bareDeriv b m H l) x y) l :=
    (hAvg b Q M hb ho hQ l g hg m hm (ν l) hνI t ht 2 (by simp) ![x, y]).2.2.2.2.2
  have hPrec (x y : TorusSite N) : ContDiffAt ℝ ∞
      (fun q : ℝ × ℝ => (refCov b m N q.1 q.2)⁻¹ x y) (ν l, t) :=
    ((referenceMatricesContDiff b N m).1 x y).2.contDiffAt
      ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hνpos, ht.1⟩)
  have hKernel (x y : TorusSite N) : ContDiffAt ℝ 1 (fun v => K v x y) (ν l) := by
    let Pxy (q : ℝ × ℝ) := (refCov b m N q.1 q.2)⁻¹ x y
    have hPxy : ContDiffAt ℝ 1 (fun v => fderiv ℝ Pxy (v, t)) (ν l) :=
      ((hPrec x y).fderiv_right (by simp)).comp (ν l) (by fun_prop)
    apply (hPxy.clm_apply (contDiffAt_const (c := (0, 1)))).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds hνpos] with v hv
    have hvt : (v, t) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := ⟨hv, ht.1⟩
    have hc : ContDiffAt ℝ ∞ Pxy (v, t) :=
      ((referenceMatricesContDiff b N m).1 x y).2.contDiffAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds hvt)
    have hf := hc.differentiableAt (by simp)
    exact (hf.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t v).prodMk (hasDerivAt_id t))).deriv
  have hB (x y : TorusSite N) : ContDiffAt ℝ 1 (fun q => B q x y) p := by
    have hf : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => (q.2, t)) p := by fun_prop
    have hp : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => (refCov b m N q.1 q.2)⁻¹ x y) (ν l, t) :=
      (hPrec x y).of_le (by simp)
    have hc := hp.comp p hf
    exact (hAvgJoint x y).sub hc
  have hK (x y : TorusSite N) : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => K q.2 x y) p :=
    (hKernel x y).comp p contDiffAt_snd
  have hPsi : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => coordPsi b m N t (H q.1) q.2) p := by
    have hSB : ContDiffAt ℝ 1 (fun q => secondMoment (B q)) p :=
      ContDiffAt.sum fun y _ => contDiffAt_const.mul (hB 0 y)
    have hSK : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => secondMoment (K q.2)) p :=
      ContDiffAt.sum fun y _ => contDiffAt_const.mul (hK 0 y)
    have hTB : ContDiffAt ℝ 1 (fun q => matrixTotal (B q)) p :=
      ContDiffAt.sum fun y _ => hB 0 y
    have hTK : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => matrixTotal (K q.2)) p :=
      ContDiffAt.sum fun y _ => hK 0 y
    have hne : matrixTotal (K p.2) ≠ 0 := by
      change matrixTotal (K (ν l)) ≠ 0
      rw [(hTotal (ν l) hνI).1]
      linarith
    exact hSB.sub ((hTB.mul hSK).div hTK hne)
  have hlocal : ∀ᶠ u in 𝓝 l, u ∈ S := hS.mem_nhds hl
  have hfit : ∀ᶠ u in 𝓝 l, coordPsi b m N t (H u) (ν u) = 0 :=
    hlocal.mono fun u hu => (hCoords u hu).2.2.2.2.1
  have hshape := zstep_fitted_stiffness_identity hνd hfit (hPsi.differentiableAt (by simp)) hSlope hAvgMass
  have hs := zstep_scaled_stiffness_le hϱ hd hR hshape
  refine ⟨hs, ?_⟩
  let D (x y : TorusSite N) := (hBound x y).choose
  have hD (x y : TorusSite N) := (hBound x y).choose_spec
  have hDsum : HasDerivAt (fun v => matrixTotal (refAvgHessian b m N v t (H l)))
      (matrixTotal D) (ν l) := by
    exact (HasDerivAt.sum (u := Finset.univ) (fun y _ => (hD 0 y).1)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => by simp only [matrixTotal, Finset.sum_apply, N, H])
  have hAsum : HasDerivAt (fun u => matrixTotal (A (u, ν l)))
      (((b : ℝ) ^ m) ^ 2 * matrixTotal (refAvgHessian b m N (ν l) t (bareDeriv b m H l))) l := by
    rw [matrixTotal, Finset.mul_sum]
    exact (HasDerivAt.sum (u := Finset.univ) (fun y _ => hAvgMass 0 y)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => by simp only [matrixTotal, Finset.sum_apply])
  have hAJ : ContDiffAt ℝ 1 (fun q => matrixTotal (A q)) p :=
    ContDiffAt.sum fun y _ => hAvgJoint 0 y
  have heq := zstep_fitted_mass_identity hνd hrd
    (hlocal.mono fun u hu => (hTotal (ν u) (hCoords u hu).2.1).1)
    (hlocal.mono fun u hu => (hTotal (ν u) (hCoords u hu).2.1).2)
    (hlocal.mono fun u hu => (hCoords u hu).2.2.2.2.2.1)
    (show T ≠ 0 by linarith) (hAJ.differentiableAt (by simp)) hAsum hDsum
  let W := (2 * (1 - Real.exp (-(ϱ / 4)))⁻¹) ^ 4
  have hDt : |matrixTotal D| ≤ (C * W ^ 2) * E := by
    convert zstep_matrixTotal_le_of_env (show 0 < ϱ / 2 by positivity) (mul_nonneg hC hE)
      (F := D) (fun x y => by
        rw [show 2 * (ϱ / 2) = ϱ by ring]
        exact (hD x y).2) using 1
    unfold W
    rw [show -(ϱ / 2 / 2) = -(ϱ / 4) by ring]
    ring
  have hSabs : |((b : ℝ) ^ m)⁻¹ ^ 2 * deriv ν l| ≤ 2 * (2 / ϱ) ^ 2 * ε := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact hs
  have hres := zstep_mass_difference_le hT (show 0 ≤ C * W ^ 2 by positivity) hE hDt hSabs heq
  convert hres using 1
  unfold W
  ring

end Phi44.Proofs
