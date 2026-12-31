module
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Statements.Facts
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Dual
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.SUChart.SUChart02
import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Taylor.Taylor01
public import YMFlow.Lib.Taylor.Taylor12

/-!
# BypartsP, helper: the chain rule along one link

`exp(X + w) = exp(ψ(X, w)) exp(X)` (LR `psi`) and `exp(Y) exp(X) = exp(φ(X, Y))` (`phi`, the local logarithm
`lg`) for small `X`, `w`, `Y`. Hence for `U_X = U[e := exp X]`:
`G(U_{X+w}) = G(exp(ψ(X,w) at e) U_X)` and `G(exp(Y at e) U_X) = G(U_{φ(X,Y)})`, so the slice
`X ↦ G(U_X)` is differentiable (`C¹`) at `X` iff the multiplicative slice at `U_X` is at `0`, with
derivative `D_{e}G(U_X) ∘ D_wψ(X, ·)(0)`, `‖D_wψ‖ ≤ K`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace YMFlow.M2.Proofs.BypartsP

open YMFlow

variable {N : ℕ}

/-- The product `exp(Y) exp(X)` of matrices. -/
def phiArg (N : ℕ) (X Y : Lie N) : Lib.SUChart.Mat N :=
  NormedSpace.exp (Lib.SUChart.iota N Y) * NormedSpace.exp (Lib.SUChart.iota N X)

/-- `φ(X, Y) = log(exp(Y) exp(X))`. -/
def phiL (N : ℕ) (X Y : Lie N) : Lie N := Lib.SUChart.lg N (phiArg N X Y)

theorem continuous_phiArg : Continuous fun p : Lie N × Lie N => phiArg N p.1 p.2 := by
  unfold phiArg
  have h := (Lib.SUChart.contDiff_exp_mat (N := N) (n := 0)).continuous
  exact (h.comp ((Lib.SUChart.iota N).continuous.comp continuous_snd)).mul
    (h.comp ((Lib.SUChart.iota N).continuous.comp continuous_fst))

theorem phiArg_zero : phiArg N 0 0 = 1 := by
  simp [phiArg]

theorem phiArg_eq (X Y : Lie N) : phiArg N X Y = ((expSU Y * expSU X : SU N) : Lib.SUChart.Mat N) := rfl

theorem phiArg_mem (X Y : Lie N) : phiArg N X Y ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
  rw [phiArg_eq]; exact (expSU Y * expSU X).2

theorem expSU_phiL_of {X Y : Lie N}
    (h : ∀ h : phiArg N X Y ∈ Matrix.specialUnitaryGroup (Fin N) ℂ,
      expSU (Lib.SUChart.lg N (phiArg N X Y)) = ⟨phiArg N X Y, h⟩) :
    expSU (phiL N X Y) = expSU Y * expSU X := by
  rw [phiL, h (phiArg_mem X Y)]
  exact Subtype.ext (phiArg_eq X Y)

/-- The facts on `ψ` and `φ` near `0`. -/
theorem exists_slice_radius : ∃ r : ℝ, 0 < r ∧ ∃ Kψ : ℝ, 0 ≤ Kψ ∧ ∀ X : Lie N, ‖X‖ < r →
    ContDiffAt ℝ 1 (fun w => Lib.Taylor.psi N (X, w)) 0 ∧
    ‖fderiv ℝ (fun w => Lib.Taylor.psi N (X, w)) 0‖ ≤ Kψ ∧ Lib.Taylor.psi N (X, 0) = 0 ∧
    (∀ w : Lie N, ‖w‖ < r → expSU (Lib.Taylor.psi N (X, w)) * expSU X = expSU (X + w)) ∧
    ContDiffAt ℝ 1 (phiL N X) 0 ∧ phiL N X 0 = X ∧
    (∀ Y : Lie N, ‖Y‖ < r → expSU (phiL N X Y) = expSU Y * expSU X) := by
  obtain ⟨r₁, hr₁, hψ⟩ := Lib.Taylor.exists_radius_psi (N := N)
  obtain ⟨K, hK, hjet⟩ := Lib.Taylor.exists_jet_bound (N := N) 1
  obtain ⟨r₂, hr₂, hj⟩ := Metric.eventually_nhds_iff.1 hjet
  -- `lg` is `C¹` near `1` and inverts `exp` there
  have hlg1 : ∀ᶠ M in nhds (1 : Lib.SUChart.Mat N), ContDiffAt ℝ 1 (Lib.SUChart.lg N) M ∧
      ∀ h : M ∈ Matrix.specialUnitaryGroup (Fin N) ℂ, expSU (Lib.SUChart.lg N M) = ⟨M, h⟩ :=
    ((Lib.SUChart.contDiffAt_lg (N := N)).of_le (by exact_mod_cast le_top) |>.eventually
      (by simp)).and Lib.SUChart.eventually_expSU_lg
  have ht : Filter.Tendsto (fun p : Lie N × Lie N => phiArg N p.1 p.2) (nhds ((0 : Lie N), (0 : Lie N)))
      (nhds 1) := by
    have := (continuous_phiArg (N := N)).tendsto ((0 : Lie N), (0 : Lie N))
    convert this using 2
    exact phiArg_zero.symm
  have hev := ht.eventually hlg1
  obtain ⟨r₃, hr₃, hP⟩ := Metric.eventually_nhds_iff.1 hev
  -- `lmat (exp X) = X` for small `X`
  have hlm : ∀ᶠ X in nhds (0 : Lie N), Lib.SUChart.lmat N (NormedSpace.exp (Lib.SUChart.iota N X)) = Lib.SUChart.iota N X := by
    have : Filter.Tendsto (fun X : Lie N => Lib.SUChart.iota N X) (nhds 0) (nhds 0) := by
      have := (Lib.SUChart.iota N).continuous.tendsto 0
      rwa [map_zero] at this
    exact this.eventually Lib.SUChart.eventually_lmat_exp
  obtain ⟨r₄, hr₄, hL⟩ := Metric.eventually_nhds_iff.1 hlm
  set r := min (min r₁ r₂) (min r₃ r₄) with hr
  have hr0 : 0 < r := lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄)
  have hr1 : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hr2 : r ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hr3 : r ≤ r₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hr4 : r ≤ r₄ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r / 2, half_pos hr0, K, hK, fun X hX => ?_⟩
  have hXr : ‖X‖ < r := by linarith
  have hd2 : dist X 0 < r₂ := by rw [dist_zero_right]; linarith
  obtain ⟨hc1, hn1⟩ := hj hd2
  have hn1' : ‖fderiv ℝ (fun w => Lib.Taylor.psi N (X, w)) 0‖ ≤ K := by
    rw [← norm_iteratedFDeriv_one]; exact hn1
  have hpair : ∀ Y : Lie N, ‖Y‖ < r / 2 → dist (X, Y) ((0 : Lie N), (0 : Lie N)) < r₃ := by
    intro Y hY
    rw [show ((0 : Lie N), (0 : Lie N)) = (0 : Lie N × Lie N) from rfl, dist_zero_right, Prod.norm_def]
    exact max_lt (by linarith) (by linarith)
  have hphi0 : phiL N X 0 = X := by
    unfold phiL phiArg Lib.SUChart.lg
    rw [map_zero, NormedSpace.exp_zero, one_mul]
    have := hL (show dist X 0 < r₄ by rw [dist_zero_right]; linarith)
    rw [this, Lib.SUChart.skewL_matL]
  have hexp : ∀ Y : Lie N, ‖Y‖ < r / 2 → expSU (phiL N X Y) = expSU Y * expSU X := by
    intro Y hY
    exact expSU_phiL_of (hP (hpair Y hY)).2
  have hcd : ContDiffAt ℝ 1 (phiL N X) 0 := by
    have h1 := (hP (hpair 0 (by simp [hr0]))).1
    have h2 : ContDiff ℝ 1 fun Y : Lie N => phiArg N X Y := by
      unfold phiArg
      exact (Lib.SUChart.contDiff_exp_mat.comp (Lib.SUChart.iota N).contDiff).mul contDiff_const
    exact h1.comp (0 : Lie N) h2.contDiffAt
  refine ⟨hc1, hn1', Lib.Taylor.psi_zero_right X, fun w hw => hψ X w (by linarith) (by linarith), hcd, hphi0,
    hexp⟩

/-- The additive slice `X ↦ G(U[e := exp X])`. -/
def sliceF {R : Type} [DecidableEq R] (G : Field R (SU N) → ℝ) (U : Field R (SU N)) (e : Link R)
    (X : Lie N) : ℝ :=
  G (Function.update U e (expSU X))

section Chain

variable {R : Type} [CommRing R] [DecidableEq R]

omit [CommRing R] in
theorem sliceF_add_eq {G : Field R (SU N) → ℝ} (U : Field R (SU N)) (e : Link R) {X w : Lie N}
    (h : expSU (Lib.Taylor.psi N (X, w)) * expSU X = expSU (X + w)) :
    sliceF G U e (X + w) =
      Lib.Taylor.mslice G (Function.update U e (expSU X)) e (Lib.Taylor.psi N (X, w)) := by
  unfold sliceF Lib.Taylor.mslice
  rw [Lib.Taylor.expMul_update, h]

omit [CommRing R] in
/-- **The chain rule** for the slice. -/
theorem hasFDerivAt_sliceF {r Kψ : ℝ}
    (hr : ∀ X : Lie N, ‖X‖ < r →
      ContDiffAt ℝ 1 (fun w => Lib.Taylor.psi N (X, w)) 0 ∧
      ‖fderiv ℝ (fun w => Lib.Taylor.psi N (X, w)) 0‖ ≤ Kψ ∧ Lib.Taylor.psi N (X, 0) = 0 ∧
      (∀ w : Lie N, ‖w‖ < r → expSU (Lib.Taylor.psi N (X, w)) * expSU X = expSU (X + w)) ∧
      ContDiffAt ℝ 1 (phiL N X) 0 ∧ phiL N X 0 = X ∧
      (∀ Y : Lie N, ‖Y‖ < r → expSU (phiL N X Y) = expSU Y * expSU X))
    {G : Field R (SU N) → ℝ} (U : Field R (SU N)) (e : Link R) {X : Lie N} (hX : ‖X‖ < r)
    (hm : DifferentiableAt ℝ (Lib.Taylor.mslice G (Function.update U e (expSU X)) e) 0) :
    HasFDerivAt (sliceF G U e)
      ((fderiv ℝ (Lib.Taylor.mslice G (Function.update U e (expSU X)) e) 0).comp
        (fderiv ℝ (fun w => Lib.Taylor.psi N (X, w)) 0)) X := by
  obtain ⟨hψc, -, hψ0, hψe, -⟩ := hr X hX
  have hm' : HasFDerivAt (Lib.Taylor.mslice G (Function.update U e (expSU X)) e)
      (fderiv ℝ (Lib.Taylor.mslice G (Function.update U e (expSU X)) e) 0) (Lib.Taylor.psi N (X, 0)) := by
    rw [hψ0]; exact hm.hasFDerivAt
  have hc := hm'.comp (0 : Lie N) (hψc.differentiableAt one_ne_zero).hasFDerivAt
  have hloc : (fun w => sliceF G U e (X + w)) =ᶠ[nhds 0]
      (Lib.Taylor.mslice G (Function.update U e (expSU X)) e ∘ fun w => Lib.Taylor.psi N (X, w)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : Lie N) (show 0 < r from
      lt_of_le_of_lt (norm_nonneg _) hX)] with w hw
    exact sliceF_add_eq U e (hψe w (mem_ball_zero_iff.1 hw))
  have h2 : HasFDerivAt (fun w => sliceF G U e (X + w))
      ((fderiv ℝ (Lib.Taylor.mslice G (Function.update U e (expSU X)) e) 0).comp
        (fderiv ℝ (fun w => Lib.Taylor.psi N (X, w)) 0)) 0 := hc.congr_of_eventuallyEq hloc
  have h2' : HasFDerivAt (fun w => sliceF G U e (X + w))
      ((fderiv ℝ (Lib.Taylor.mslice G (Function.update U e (expSU X)) e) 0).comp
        (fderiv ℝ (fun w => Lib.Taylor.psi N (X, w)) 0)) (X - X) := by rw [sub_self]; exact h2
  have h3 := HasFDerivAt.comp (f := fun X' : Lie N => X' - X) X h2'
    ((hasFDerivAt_id X).sub_const X : HasFDerivAt (fun X' : Lie N => X' - X) (ContinuousLinearMap.id ℝ (Lie N)) X)
  simp only [Function.comp_def, add_sub_cancel, ContinuousLinearMap.comp_id] at h3
  exact h3

omit [CommRing R] in
/-- The slice is `C¹` at `X` if the multiplicative slice at `U_X` is `C¹` at `0`. -/
theorem contDiffAt_sliceF {r : ℝ}
    (hr : ∀ X : Lie N, ‖X‖ < r →
      ContDiffAt ℝ 1 (fun w => Lib.Taylor.psi N (X, w)) 0 ∧ Lib.Taylor.psi N (X, 0) = 0 ∧
      (∀ w : Lie N, ‖w‖ < r → expSU (Lib.Taylor.psi N (X, w)) * expSU X = expSU (X + w)))
    {G : Field R (SU N) → ℝ} (U : Field R (SU N)) (e : Link R) {X : Lie N} (hX : ‖X‖ < r)
    (hm : ContDiffAt ℝ 1 (Lib.Taylor.mslice G (Function.update U e (expSU X)) e) 0) :
    ContDiffAt ℝ 1 (sliceF G U e) X := by
  obtain ⟨hψc, hψ0, hψe⟩ := hr X hX
  have hm' : ContDiffAt ℝ 1 (Lib.Taylor.mslice G (Function.update U e (expSU X)) e) (Lib.Taylor.psi N (X, 0)) := by
    rw [hψ0]; exact hm
  have hc := hm'.comp (0 : Lie N) hψc
  have hloc : (fun w => sliceF G U e (X + w)) =ᶠ[nhds 0]
      (Lib.Taylor.mslice G (Function.update U e (expSU X)) e ∘ fun w => Lib.Taylor.psi N (X, w)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : Lie N) (show 0 < r from
      lt_of_le_of_lt (norm_nonneg _) hX)] with w hw
    exact sliceF_add_eq U e (hψe w (mem_ball_zero_iff.1 hw))
  have h2 : ContDiffAt ℝ 1 (fun w => sliceF G U e (X + w)) 0 := hc.congr_of_eventuallyEq hloc
  have h3 : ContDiffAt ℝ 1 ((fun w => sliceF G U e (X + w)) ∘ fun X' => X' - X) X := by
    refine ContDiffAt.comp X (by simpa using h2) (contDiffAt_id.sub contDiffAt_const)
  convert h3 using 1
  funext X'
  simp

end Chain

end YMFlow.M2.Proofs.BypartsP
