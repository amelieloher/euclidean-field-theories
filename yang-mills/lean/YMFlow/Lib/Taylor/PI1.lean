module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Tactic.NoncommRing
public import YMFlow.Paper.Defs.AppBLat
public import YMFlow.Paper.Defs.S11
public import YMFlow.Lib.Laplace.Laplace05
public import YMFlow.Lib.Misc.Misc15
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor21
public import YMFlow.Lib.Taylor.Taylor22
public import YMFlow.Lib.Taylor.Taylor25

/-!
# `w_Z` and `𝒟(A)φ` at `A = 0`, `t = 0` (from l.vertex)

From the proof of l.vertex (M3, `YMFlow.M3.Proofs.Vertex`, files `WW.lean` and `DA0.lean`), for
l.annulus, moved unchanged except for the namespace and the library names of what they use:
`w_Z(0) = Z₂ - Z₁` (`ww_at_zero`), `Dw_Z(0)V = ½[V, Z₁+Z₂]` (`dww_at_zero`), with the
derivatives of `exp` at `0` (`dEL_zero`, `d2EL_zero`); at `t = 0`, `(𝒟(A)φ)_k = w_{(φ(k₋),φ(k₊))}(A_k)`
(`transDA_zero_t`) and the value of `Gd` at the order `t⁰` with one direction (`Gd_one`).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius Topology ContDiff
open Filter

namespace YMFlow.Lib.Taylor

open YMFlow
open YMFlow.Lib.SUChart (Mat br_mat lie_ext lie_mat_add lie_mat_sub matAct_one mat_smul mat_zero)
open YMFlow.Lib.Misc (Upsilon_zero)
open YMFlow.Lib.Laplace (magField_zero)

variable {N : ℕ}

/-! ## The values at `A = 0` -/

theorem dEL_line (V : Lie N) (s : ℝ) : fderiv ℝ EL (s • V) V = NormedSpace.exp (s • V.mat) * V.mat := by
  have h1 : HasDerivAt (fun r : ℝ => r • V) V s := by simpa using (hasDerivAt_id s).smul_const V
  have h2 := (((contDiff_EL (n := 1)).differentiable one_ne_zero (s • V)).hasFDerivAt).comp_hasDerivAt s h1
  have h3 := hasDerivAt_exp_smul_const (𝕂 := ℝ) V.mat s
  exact h2.unique h3

theorem dEL_zero (V : Lie N) : fderiv ℝ EL (0 : Lie N) V = V.mat := by
  have h := dEL_line V 0
  rwa [zero_smul, zero_smul, NormedSpace.exp_zero, one_mul] at h

/-- The second derivative along a line. -/
theorem d2_line {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 2 f) (V : E) :
    HasDerivAt (fun s : ℝ => fderiv ℝ f (s • V) V) (fderiv ℝ (fderiv ℝ f) 0 V V) 0 := by
  have h1 : HasDerivAt (fun r : ℝ => r • V) ((1 : ℝ) • V) 0 := (hasDerivAt_id (0 : ℝ)).smul_const V
  rw [one_smul] at h1
  have d1 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) 0) 0 :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero 0).hasFDerivAt
  have d2 : HasFDerivAt (fun A => fderiv ℝ f A V) ((ContinuousLinearMap.apply ℝ F V).comp (fderiv ℝ (fderiv ℝ f) 0)) 0 :=
    (ContinuousLinearMap.apply ℝ F V).hasFDerivAt.comp (0 : E) d1
  exact d2.comp_hasDerivAt_of_eq (0 : ℝ) h1 (zero_smul ℝ V).symm

theorem d2EL_diag (V : Lie N) : fderiv ℝ (fderiv ℝ EL) (0 : Lie N) V V = V.mat * V.mat := by
  have h2 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • V.mat) * V.mat)
      (fderiv ℝ (fderiv ℝ EL) (0 : Lie N) V V) 0 :=
    (d2_line (contDiff_EL (N := N) (n := 2)) V).congr_of_eventuallyEq
      (Eventually.of_forall fun s => (dEL_line V s).symm)
  have h3 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) V.mat (0 : ℝ)).mul_const V.mat
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h3
  exact h2.unique h3

theorem d2EL_zero (V W : Lie N) :
    (2 : ℝ) • fderiv ℝ (fderiv ℝ EL) (0 : Lie N) V W = V.mat * W.mat + W.mat * V.mat := by
  have hs : fderiv ℝ (fderiv ℝ EL) (0 : Lie N) W V = fderiv ℝ (fderiv ℝ EL) (0 : Lie N) V W := by
    have : IsSymmSndFDerivAt ℝ (EL : Lie N → Mat N) 0 :=
      (contDiff_EL (n := 2)).contDiffAt.isSymmSndFDerivAt (by simp)
    exact this _ _
  have h := d2EL_diag (V + W)
  simp only [map_add, add_apply, d2EL_diag, hs, lie_mat_add, Matrix.add_mul, Matrix.mul_add] at h
  rw [two_smul]
  have h' : V.mat * V.mat + (fderiv ℝ (fderiv ℝ EL) 0 V W + fderiv ℝ (fderiv ℝ EL) 0 V W) + W.mat * W.mat =
      V.mat * V.mat + (V.mat * W.mat + W.mat * V.mat) + W.mat * W.mat := by
    refine Eq.trans ?_ (h.trans ?_) <;> abel
  exact add_left_cancel (add_right_cancel h')

/-- `w_Z(0) = Z₂ - Z₁`. -/
theorem ww_at_zero (Z : Lie N × Lie N) : ww Z 0 = Z.2 - Z.1 := by
  have h := (eventually_good (N := N)).self_of_nhds.dE_ww Z
  rw [dEL_zero, rhoZ_apply, EL_zero] at h
  refine lie_ext ?_
  rw [h, lie_mat_sub]
  simp only [mul_one, one_mul]
  abel

/-- **`Dw_Z(0)V = ½[V, Z₁+Z₂]`.** -/
theorem dww_at_zero (Z : Lie N × Lie N) (V : Lie N) :
    fderiv ℝ (ww Z) 0 V = (1 / 2 : ℝ) • YMFlow.Lib.SUChart.br V (Z.1 + Z.2) := by
  have h := dE_ww_deriv (eventually_good (N := N)).eventually_nhds.self_of_nhds Z
    ((contDiffAt_ww Z 1).differentiableAt one_ne_zero) V
  have h2 := d2EL_zero V (ww Z 0)
  rw [dEL_zero, dEL_zero, rhoZ_apply] at h
  have h3 : (2 : ℝ) • (fderiv ℝ (ww Z) 0 V).mat = (YMFlow.Lib.SUChart.br V (Z.1 + Z.2)).mat := by
    rw [eq_sub_of_add_eq h, smul_sub, h2, ww_at_zero, br_mat, lie_mat_add, lie_mat_sub, two_smul]
    noncomm_ring
  refine lie_ext ?_
  rw [mat_smul, ← h3, smul_smul]
  norm_num

theorem trA_zero_t (X : Lie N) (A : Field ℤ (Lie N)) : trA X 0 A = A := by
  funext e; rw [trA, Upsilon_zero, matAct_one]

/-- The values of `φ = Z 1_x` at the ends of `k`. -/
def endsZ (x : Pt ℤ) (Z : Lie N) (k : Link ℤ) : Lie N × Lie N :=
  ((Pi.single x Z : Pt ℤ → Lie N) k.1, (Pi.single x Z : Pt ℤ → Lie N) k.tgt)

theorem transDA_zero_t (X : Lie N) (x : Pt ℤ) (Z : Lie N) (A : Field ℤ (Lie N)) (k : Link ℤ)
    (hA : GoodA (A k)) : transDA X 0 A (Pi.single x Z) k = ww (endsZ x Z k) (A k) := by
  rw [transDA_eq_FY, Upsilon_zero, matAct_one, trA_zero_t, ← (hA.hasDerivAt_log (endsZ x Z k)).deriv]
  congr 1
  funext s
  unfold FY MY
  rw [cZ_val, magField_zero]
  have h1 : (((1 : Field ℤ (SU N)) k : SU N) : Mat N) = 1 := rfl
  rw [h1, star_one, mul_one, mul_one]
  rfl

theorem Gd_one (X : Lie N) (x : Pt ℤ) (Z : Lie N) (k : Link ℤ) (γ : LieIdx N) (e : Link ℤ) (Y : Lie N) :
    Gd X 0 x Z k γ [(e, Y)] = if k = e then
      (1 / 2 : ℝ) * inner ℝ (lieBasis N γ) (YMFlow.Lib.SUChart.br Y ((endsZ x Z k).1 + (endsZ x Z k).2)) else 0 := by
  set V : Lie N := (Pi.single e Y : Field ℤ (Lie N)) k with hV
  have h1 := hasDerivAt_dD_cons (fun A => inner ℝ (lieBasis N γ) (transDA X 0 A (Pi.single x Z) k)) 0 (e, Y) []
    (D_SmL X 0 x Z k γ _ _)
  simp only [dD_nil, zero_add] at h1
  have hl : HasDerivAt (fun s : ℝ => s • V) V 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const V
  have hw : HasFDerivAt (ww (endsZ x Z k)) (fderiv ℝ (ww (endsZ x Z k)) 0) ((0 : ℝ) • V) := by
    rw [zero_smul]; exact ((contDiffAt_ww _ 1).differentiableAt one_ne_zero).hasFDerivAt
  have h2 := (innerSL ℝ (lieBasis N γ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hw.comp_hasDerivAt (0 : ℝ) hl)
  have hg : ∀ᶠ s in 𝓝 (0 : ℝ), GoodA (s • V) := by
    have ht : Tendsto (fun s : ℝ => s • V) (𝓝 0) (𝓝 0) := by
      have := hl.continuousAt.tendsto; rwa [zero_smul] at this
    exact ht.eventually eventually_good
  have h3 := h1.unique (h2.congr_of_eventuallyEq (hg.mono fun s hs => ?_))
  · unfold Gd
    rw [h3, dww_at_zero, innerSL_apply_apply, inner_smul_right]
    split_ifs with hk
    · rw [hV, hk, Pi.single_eq_same]
    · rw [hV, Pi.single_eq_of_ne hk]
      have : YMFlow.Lib.SUChart.br (0 : Lie N) ((endsZ x Z k).1 + (endsZ x Z k).2) = 0 :=
        lie_ext (by rw [br_mat, mat_zero]; simp)
      rw [this, inner_zero_right, mul_zero]
  · have e1 : (s • atI e Y : Field ℤ (Lie N)) k = s • V := rfl
    simp only [Function.comp_apply, innerSL_apply_apply]
    rw [transDA_zero_t X x Z _ k (by rw [e1]; exact hs), e1]

end YMFlow.Lib.Taylor
