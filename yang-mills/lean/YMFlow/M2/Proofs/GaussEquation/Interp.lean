module

public import YMFlow.M2.Proofs.GaussEquation.Conc
public import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Graphs.Graphs06
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor09
import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Taylor.Taylor12

/-!
# x.gaussequation, helper: the clauses of PartInterp at a fine field `A` which vanishes on the tree

09:110-133 for `h = f(zeroTree ·, B)` (`C²` with polynomial bounds): the integrability of the integrands,
`d/dϑ f^ϑ` (09:119-121, `deriv_phi_eq`), the derivative of `f_{[e]}` in `A_{e'}` under the two integrals
(09:122-123), the closedness `∂_{e'}⟨X, f_{[e]}⟩ = ∂_e⟨Y, f_{[e']}⟩` (09:133, symmetry of `D²h`), the
convergence of `φ_f` and `∂_eφ_f = f_{[e]}` (09:129-133), and (e.interpolation) (as in M1
`Interpolation/Assemble.lean`, copied).
-/

public section

noncomputable section

open YMFlow MeasureTheory ProbabilityTheory Set
open scoped Interval

namespace YMFlow.M2.Proofs.GaussEquation

variable {N : ℕ} {L Lc : ℕ+} {b : ℕ}

/-- `Σ_{ij} S_ij D(i,j) = Σ_{e,e' ∉ 𝒯} Γ(e,e') Σ_a D(e,e',a,a)` for `S = covMatT Γ`. -/
theorem sum_cov_free (Γ : Link (Torus L) → Link (Torus L) → ℝ)
    (hΓt : ∀ e, inTreeT b e → ∀ e', Γ e e' = 0) (hsym : ∀ e e', Γ e e' = Γ e' e)
    (Dd : Link (Torus L) → Link (Torus L) → LieIdx N → LieIdx N → ℝ) :
    ∑ i : Link (Torus L) × LieIdx N, ∑ j : Link (Torus L) × LieIdx N,
      covMatT (N := N) Γ i j * Dd i.1 j.1 i.2 j.2 =
    ∑ e : FreeT b L, ∑ e' : FreeT b L, Γ e.1 e'.1 * ∑ a, Dd e.1 e'.1 a a := by
  rw [Lib.Series.sum_cov_aux Γ (fun i j => covMatT (N := N) Γ i j) (fun i j => by simp [covMatT]) Dd]
  rw [Lib.Series.sum_free b (fun e => ∑ e', Γ e e' * ∑ a, Dd e e' a a)
    (fun e he => Finset.sum_eq_zero fun e' _ => by simp [hΓt e he e'])]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact Lib.Series.sum_free b (fun e' => Γ e.1 e' * ∑ a, Dd e.1 e' a a)
    fun e' he' => by simp [hsym e.1 e', hΓt e' he' e.1]

section Setting

variable {Γ : Link (Torus L) → Link (Torus L) → ℝ}
  (hS : (covMatT (N := N) Γ).PosSemidef) (hΓt : ∀ e, inTreeT b e → ∀ e', Γ e e' = 0)
  (hsym : ∀ e e', Γ e e' = Γ e' e)
  (J : Link (Torus L) → Link (Torus Lc) → ℝ)
  (f : Field (Torus L) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (B : Field (Torus Lc) (Lie N))
  (hJ : ∀ e, inTreeT b e → applyJT J B e = 0)
  {C : ℝ} {q : ℕ} (hh : ContDiff ℝ 2 (fun A => f (zeroTree b A) B))
  (h0 : Lib.Taylor.PB (fun A => f (zeroTree b A) B) C q) (h1 : Lib.Taylor.PB (fderiv ℝ (fun A => f (zeroTree b A) B)) C q)
  (hC : 0 ≤ C) (h2 : Lib.Taylor.PB2 (fun A => f (zeroTree b A) B) C q)
  {A : Field (Torus L) (Lie N)} (hA : ∀ e, inTreeT b e → A e = 0)

include hS hΓt hJ hh h0 hA in
theorem integ_f {ϑ : ℝ} (hϑ : ϑ ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x => f (thetaArg J ϑ A B (fieldOfCoord x)) B)
      (multivariateGaussian 0 (covMatT (N := N) Γ)) := by
  refine (Lib.Taylor.integrable_PB _ hh.continuous h0 A (applyJT J B) (Lib.Graphs.Tcl N L) hϑ.1 hϑ.2).congr ?_
  filter_upwards [ae_T Γ hS hΓt] with x hx
  simp only [thetaArg_eq, Lib.Graphs.zeroTree_eq_self (XX_tree hA hJ hx ϑ)]

include hS hΓt hJ hh h1 hA in
theorem integ_grad {ϑ : ℝ} (hϑ : ϑ ∈ Icc (0 : ℝ) 1) (e : FreeT b L) :
    Integrable (fun x => coordGrad (fun A' => f A' B) (thetaArg J ϑ A B (fieldOfCoord x)) e.1)
      (multivariateGaussian 0 (covMatT (N := N) Γ)) := by
  obtain ⟨hc, hb⟩ := coordGrad_cont_PB hh h1 e.1
  refine (Lib.Taylor.integrable_PB _ hc hb A (applyJT J B) (Lib.Graphs.Tcl N L) hϑ.1 hϑ.2).congr ?_
  filter_upwards [ae_T Γ hS hΓt] with x hx
  rw [thetaArg_eq]
  exact (Lib.Graphs.coordGrad_zeroTree b (fun A' => f A' B) (XX_tree hA hJ hx ϑ) e.2).symm

include hS hΓt hJ hh h1 hA in
theorem intervalIntegrable_gradTheta (e : FreeT b L) :
    IntervalIntegrable (fun ϑ => gradTheta Γ J f e.1 ϑ A B) volume 0 1 := by
  obtain ⟨hc, hb⟩ := coordGrad_cont_PB hh h1 e.1
  have hf : (fun ϑ => gradTheta Γ J f e.1 ϑ A B) = fun ϑ =>
      ∫ x, coordGrad (fun A'' => f (zeroTree b A'') B) (Lib.Taylor.XX A (applyJT J B) (Lib.Graphs.Tcl N L) ϑ x) e.1
        ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) :=
    funext fun ϑ => gradTheta_eq hS hΓt J f B hJ hA e.2 ϑ
  rw [hf]
  exact (Lib.Taylor.continuousOn_gint _ hc hb A _ _).intervalIntegrable_of_Icc zero_le_one

include hh hC h2 in
theorem cont_PB_second (u v : Field (Torus L) (Lie N)) :
    Continuous (fun y => fderiv ℝ (fderiv ℝ (fun A => f (zeroTree b A) B)) y u v) ∧
      Lib.Taylor.PB (fun y => fderiv ℝ (fderiv ℝ (fun A => f (zeroTree b A) B)) y u v) (C * ‖u‖ * ‖v‖) q := by
  have hc2 : Continuous (fderiv ℝ (fderiv ℝ (fun A => f (zeroTree b A) B))) :=
    (hh.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  exact ⟨(hc2.clm_apply continuous_const).clm_apply continuous_const,
    ((Lib.Taylor.PB_of_PB2 hC h2).apply u).apply v⟩

include hS hΓt hJ hh hC h2 hA in
theorem integ_second {ϑ : ℝ} (hϑ : ϑ ∈ Icc (0 : ℝ) 1) (e e' : FreeT b L) :
    Integrable (fun x => M2.gradDiv f e.1 e'.1 (thetaArg J ϑ A B (fieldOfCoord x)) B)
      (multivariateGaussian 0 (covMatT (N := N) Γ)) ∧
    ∀ a a' : LieIdx N, Integrable (fun x => inner ℝ (lieBasis N a') (fderiv ℝ (fun X : Lie N =>
      coordGrad (fun A' => f A' B) (thetaArg J ϑ A B (fieldOfCoord x) + atLink e'.1 X) e.1) 0
        (lieBasis N a))) (multivariateGaussian 0 (covMatT (N := N) Γ)) := by
  have hI : ∀ u v, Integrable (fun x => fderiv ℝ (fderiv ℝ (fun A => f (zeroTree b A) B))
      (Lib.Taylor.XX A (applyJT J B) (Lib.Graphs.Tcl N L) ϑ x) u v) (multivariateGaussian 0 (covMatT (N := N) Γ)) :=
    fun u v => Lib.Taylor.integrable_PB _ (cont_PB_second f B hh hC h2 u v).1 (cont_PB_second f B hh hC h2 u v).2
      A _ _ hϑ.1 hϑ.2
  refine ⟨(integrable_finsetSum Finset.univ fun a _ =>
    hI (atLink e'.1 (lieBasis N a)) (atLink e.1 (lieBasis N a))).congr ?_, fun a a' =>
    (hI (atLink e'.1 (lieBasis N a)) (atLink e.1 (lieBasis N a'))).congr ?_⟩
  · filter_upwards [ae_T Γ hS hΓt] with x hx
    rw [thetaArg_eq, gradDiv_eq f B hh (XX_tree hA hJ hx ϑ) e.2 e'.2]
  · filter_upwards [ae_T Γ hS hΓt] with x hx
    rw [thetaArg_eq, inner_fderiv_coordGrad (fun A' => f A' B) hh (XX_tree hA hJ hx ϑ) e.2 e'.2]

/-- `D(∂_e h)(·) ∘ 1_{e'}` is continuous with polynomial bounds. -/
theorem cont_PB_comp (hh : ContDiff ℝ 2 (fun A => f (zeroTree b A) B))
    (h2 : Lib.Taylor.PB2 (fun A => f (zeroTree b A) B) C q) (hC : 0 ≤ C) (e e' : Link (Torus L)) :
    Continuous (fun y => (fderiv ℝ (G1 (fun A => f (zeroTree b A) B) (Lib.Taylor.Lam N L e)) y).comp
      (Lib.Taylor.alink N L e')) ∧
    Lib.Taylor.PB (fun y => (fderiv ℝ (G1 (fun A => f (zeroTree b A) B) (Lib.Taylor.Lam N L e)) y).comp (Lib.Taylor.alink N L e'))
      (Lib.Taylor.kLam N L e * C * ‖Lib.Taylor.alink N L e'‖) q := by
  have hb := PB_fderiv_G1 (kLam_nonneg e) (Lib.Taylor.norm_Lam_le e) hh h2 hC
  refine ⟨(continuous_fderiv_G1 hh).clm_comp continuous_const, fun y => ?_⟩
  calc ‖(fderiv ℝ (G1 (fun A => f (zeroTree b A) B) (Lib.Taylor.Lam N L e)) y).comp (Lib.Taylor.alink N L e')‖
      ≤ ‖fderiv ℝ (G1 (fun A => f (zeroTree b A) B) (Lib.Taylor.Lam N L e)) y‖ * ‖Lib.Taylor.alink N L e'‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (Lib.Taylor.kLam N L e * C * (1 + ‖y‖) ^ q) * ‖Lib.Taylor.alink N L e'‖ := by gcongr; exact hb y
    _ = Lib.Taylor.kLam N L e * C * ‖Lib.Taylor.alink N L e'‖ * (1 + ‖y‖) ^ q := by ring

include hS hΓt hJ hA in
theorem gaussExpV_fderiv_eq (hh : ContDiff ℝ 2 (fun A => f (zeroTree b A) B)) (ϑ : ℝ)
    (e e' : FreeT b L) :
    gaussExpV Γ (fun Z => fderiv ℝ (fun X : Lie N =>
      coordGrad (fun A' => f A' B) (thetaArg J ϑ A B Z + atLink e'.1 X) e.1) 0) =
    ∫ x, (fderiv ℝ (G1 (fun A => f (zeroTree b A) B) (Lib.Taylor.Lam N L e.1))
      (Lib.Taylor.XX A (applyJT J B) (Lib.Graphs.Tcl N L) ϑ x)).comp (Lib.Taylor.alink N L e'.1)
      ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) := by
  unfold gaussExpV
  refine integral_congr_ae ?_
  filter_upwards [ae_T Γ hS hΓt] with x hx
  rw [thetaArg_eq]
  exact fderiv_coordGrad_eq (fun A' => f A' B) hh (XX_tree hA hJ hx ϑ) e.2 e'.2

include hS hΓt hJ hh hC h2 hA in
theorem intervalIntegrable_second (e e' : FreeT b L) (a a' : LieIdx N) :
    IntervalIntegrable (fun ϑ => ϑ * inner ℝ (lieBasis N a') (gaussExpV Γ (fun Z => fderiv ℝ
      (fun X : Lie N => coordGrad (fun A' => f A' B) (thetaArg J ϑ A B Z + atLink e'.1 X) e.1) 0)
        (lieBasis N a))) volume 0 1 := by
  simp_rw [gaussExpV_fderiv_eq hS hΓt J f B hJ hA hh _ e e']
  obtain ⟨hc, hb⟩ := cont_PB_comp f B hh h2 hC e.1 e'.1
  have hg := Lib.Taylor.continuousOn_gint (multivariateGaussian 0 (covMatT (N := N) Γ)) hc hb A
    (applyJT J B) (Lib.Graphs.Tcl N L)
  exact (continuousOn_id.mul (continuousOn_const.inner
    (hg.clm_apply continuousOn_const))).intervalIntegrable_of_Icc zero_le_one

end Setting

end YMFlow.M2.Proofs.GaussEquation
