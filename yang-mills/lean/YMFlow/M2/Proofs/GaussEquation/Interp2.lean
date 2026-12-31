module

public import YMFlow.M2.Proofs.GaussEquation.Interp
import YMFlow.Lib.Gaussian.Gaussian05
public import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Graphs.Graphs06
import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor09
import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Taylor.Taylor12
import YMFlow.Lib.Taylor.Taylor20

/-!
# x.gaussequation, helper: the derivatives in PartInterp and (e.interpolation)

At a fine field `A` which vanishes on the tree: `d/dϑ f^ϑ` (09:119-121), the derivative of `f_{[e]}` in `A_{e'}`
(09:122-123), the closedness (09:133), `φ_f` (09:129-133), (e.interpolation) (09:126, as in M1
`Interpolation/Assemble.lean`), and `f_{[e]} ∘ zeroTree` is `C¹` with polynomial bounds (09:133).
-/

public section

noncomputable section

open YMFlow MeasureTheory ProbabilityTheory Set
open scoped Interval

namespace YMFlow.M2.Proofs.GaussEquation

variable {N : ℕ} {L Lc : ℕ+} {b : ℕ}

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

/-- The first term of `d/dϑ f^ϑ`: `Σ_e ⟨(A-JB)_e, (∂_e f)^ϑ⟩ = E Dh(X_ϑ)(A - JB)`. -/
theorem sum_gradTheta (ϑ : ℝ) (hϑ : ϑ ∈ Icc (0 : ℝ) 1)
    (hS : (covMatT (N := N) Γ).PosSemidef) (hΓt : ∀ e, inTreeT b e → ∀ e', Γ e e' = 0)
    (hJ : ∀ e, inTreeT b e → applyJT J B e = 0) (hh : ContDiff ℝ 2 (fun A => f (zeroTree b A) B))
    (h1 : Lib.Taylor.PB (fderiv ℝ (fun A => f (zeroTree b A) B)) C q) (hA : ∀ e, inTreeT b e → A e = 0) :
    ∑ e : FreeT b L, inner ℝ ((A - applyJT J B) e.1) (gradTheta Γ J f e.1 ϑ A B) =
      ∫ x, fderiv ℝ (fun A => f (zeroTree b A) B) (Lib.Taylor.XX A (applyJT J B) (Lib.Graphs.Tcl N L) ϑ x)
        (A - applyJT J B) ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) := by
  set μ := multivariateGaussian 0 (covMatT (N := N) Γ)
  set h := fun A => f (zeroTree b A) B with hh_def
  have hd : ∀ y, DifferentiableAt ℝ h y := fun y => (hh.differentiable (by norm_num)) y
  have hcd : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by norm_num)
  have hAJ : ∀ e, inTreeT b e → (A - applyJT J B) e = 0 := fun e he => by simp [hA e he, hJ e he]
  have hI : ∀ w, Integrable (fun x => fderiv ℝ h (Lib.Taylor.XX A (applyJT J B) (Lib.Graphs.Tcl N L) ϑ x) w) μ :=
    fun w => Lib.Taylor.integrable_PB μ (Ψ := fun y => fderiv ℝ h y w) (hcd.clm_apply continuous_const)
      (h1.apply w) A _ _ hϑ.1 hϑ.2
  have e1 : ∀ e : FreeT b L, inner ℝ ((A - applyJT J B) e.1) (gradTheta Γ J f e.1 ϑ A B) =
      ∫ x, fderiv ℝ h (Lib.Taylor.XX A (applyJT J B) (Lib.Graphs.Tcl N L) ϑ x) (atLink e.1 ((A - applyJT J B) e.1)) ∂μ := by
    intro e
    obtain ⟨hc, hb⟩ := coordGrad_cont_PB hh h1 e.1
    rw [gradTheta_eq hS hΓt J f B hJ hA e.2 ϑ,
      ← integral_inner (Lib.Taylor.integrable_PB μ hc hb A _ _ hϑ.1 hϑ.2)]
    exact integral_congr_ae (ae_of_all _ fun x => Lib.Taylor.inner_coordGrad' (hd _) e.1 _)
  simp_rw [e1]
  rw [← integral_finsetSum _ fun e _ => hI _]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show ∑ i : FreeT b L, _ = _
  rw [← map_sum]
  congr 1
  have h0e : ∀ e, inTreeT b e → atLink e ((A - applyJT J B) e) = 0 := fun e he => by
    rw [hAJ e he]; simp [atLink]
  rw [← Lib.Series.sum_free b (fun e => atLink e ((A - applyJT J B) e)) h0e]
  exact Finset.univ_sum_single (A - applyJT J B)

include hS hΓt hsym hJ hh h0 h1 hC h2 hA in
/-- **`d/dϑ f^ϑ`** (09:119-121). -/
theorem hasDerivAt_fTheta {ϑ : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => fTheta Γ J f t A B)
      ((∑ e : FreeT b L, inner ℝ ((A - applyJT J B) e.1) (gradTheta Γ J f e.1 ϑ A B)) -
        ϑ * ∑ e : FreeT b L, ∑ e' : FreeT b L,
          Γ e.1 e'.1 * gaussExpT Γ (fun Z => M2.gradDiv f e.1 e'.1 (thetaArg J ϑ A B Z) B)) ϑ := by
  set μ := multivariateGaussian 0 (covMatT (N := N) Γ)
  set h := fun A => f (zeroTree b A) B with hh_def
  have hfun : (fun t => fTheta Γ J f t A B) = fun t => ∫ x, h (Lib.Taylor.XX A (applyJT J B) (Lib.Graphs.Tcl N L) t x) ∂μ :=
    funext fun t => fTheta_eq hS hΓt J f B hJ hA t
  rw [hfun]
  refine (Lib.Taylor.deriv_phi_eq Lib.Gaussian.ibpStmt hS hh h0 h1 (Lib.Taylor.PB_of_PB2 hC h2) A (applyJT J B) (Lib.Graphs.Tcl N L)
    hϑ).congr_deriv ?_
  rw [sum_gradTheta J f B ϑ (Ioo_subset_Icc_self hϑ) hS hΓt hJ hh h1 hA]
  congr 2
  have hT : ∀ i : Link (Torus L) × LieIdx N, Lib.Graphs.Tcl N L (EuclideanSpace.single i 1) =
      atLink i.1 (lieBasis N i.2) := fun i => Lib.Graphs.Tcl_single i.1 i.2
  simp_rw [hT]
  rw [sum_cov_free Γ hΓt hsym (fun e e' a a' => ∫ x, fderiv ℝ (fderiv ℝ h)
    (Lib.Taylor.XX A (applyJT J B) (Lib.Graphs.Tcl N L) ϑ x) (atLink e' (lieBasis N a')) (atLink e (lieBasis N a)) ∂μ)]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
  congr 1
  unfold gaussExpT
  rw [← integral_finsetSum _ fun a _ => Lib.Taylor.integrable_PB μ
    (cont_PB_second f B hh hC h2 _ _).1 (cont_PB_second f B hh hC h2 _ _).2 A _ _
      (Ioo_subset_Icc_self hϑ).1 (Ioo_subset_Icc_self hϑ).2]
  refine integral_congr_ae ?_
  filter_upwards [ae_T Γ hS hΓt] with x hx
  rw [thetaArg_eq, gradDiv_eq f B hh (XX_tree hA hJ hx ϑ) e.2 e'.2]

include hS hΓt hJ hA in
/-- `X ↦ f_{[e]}(A + X 1_{e'})` is `X ↦ Gh e (A + X 1_{e'})`; its derivative at `0`. -/
theorem hasFDerivAt_fBracket_shift (hh : ContDiff ℝ 2 (fun A => f (zeroTree b A) B))
    (h1 : Lib.Taylor.PB (fderiv ℝ (fun A => f (zeroTree b A) B)) C q) (hC : 0 ≤ C)
    (h2 : Lib.Taylor.PB2 (fun A => f (zeroTree b A) B) C q) (e e' : FreeT b L) :
    HasFDerivAt (fun X : Lie N => fBracket Γ J f e.1 (A + atLink e'.1 X) B)
      ((fderiv ℝ (Lib.Taylor.Gh (multivariateGaussian 0 (covMatT (N := N) Γ)) (fun A => f (zeroTree b A) B)
        (applyJT J B) (Lib.Graphs.Tcl N L) e.1) A).comp (Lib.Taylor.alink N L e'.1)) 0 := by
  set G := Lib.Taylor.Gh (multivariateGaussian 0 (covMatT (N := N) Γ)) (fun A => f (zeroTree b A) B)
    (applyJT J B) (Lib.Graphs.Tcl N L) e.1
  have hfun : (fun X : Lie N => fBracket Γ J f e.1 (A + atLink e'.1 X) B) =
      fun X => G (A + Lib.Taylor.alink N L e'.1 X) := funext fun X => by
    rw [Lib.Taylor.alink_apply]
    exact fBracket_eq hS hΓt J f B hJ (Lib.Taylor.tree_add_atLink hA e'.2 X) e.2
  rw [hfun]
  have hAff : HasFDerivAt (fun X : Lie N => A + Lib.Taylor.alink N L e'.1 X) (Lib.Taylor.alink N L e'.1) 0 :=
    ((Lib.Taylor.alink N L e'.1).hasFDerivAt (x := (0 : Lie N))).const_add A
  have hP0 : A + Lib.Taylor.alink N L e'.1 0 = A := by simp
  have hG : HasFDerivAt G (fderiv ℝ G A) (A + Lib.Taylor.alink N L e'.1 0) := by
    rw [hP0]
    exact (hasFDerivAt_Gh' _ hh h1 h2 hC (applyJT J B) (Lib.Graphs.Tcl N L) e.1 A).differentiableAt.hasFDerivAt
  exact hG.comp (0 : Lie N) hAff

include hS hΓt hJ hh h1 hC h2 hA in
/-- **The derivative of `f_{[e]}` in `A_{e'}` under the two integrals** (09:122-123). -/
theorem hasFDerivAt_fBracket (e e' : FreeT b L) :
    HasFDerivAt (fun X : Lie N => fBracket Γ J f e.1 (A + atLink e'.1 X) B)
      (∫ ϑ in (0 : ℝ)..1, ϑ • gaussExpV Γ (fun Z => fderiv ℝ (fun X : Lie N =>
        coordGrad (fun A' => f A' B) (thetaArg J ϑ A B Z + atLink e'.1 X) e.1) 0)) 0 := by
  have hd := hasFDerivAt_fBracket_shift hS hΓt J f B hJ hA hh h1 hC h2 e e'
  refine hd.congr_fderiv ?_
  rw [(hasFDerivAt_Gh' _ hh h1 h2 hC (applyJT J B) (Lib.Graphs.Tcl N L) e.1 A).fderiv]
  obtain ⟨hc, hb⟩ := cont_PB_comp f B hh h2 hC e.1 e'.1
  rw [dint_comp _ (continuous_fderiv_G1 hh) (PB_fderiv_G1 (kLam_nonneg e.1) (Lib.Taylor.norm_Lam_le e.1) hh h2 hC)
    A (applyJT J B) (Lib.Graphs.Tcl N L) (Lib.Taylor.alink N L e'.1)]
  refine intervalIntegral.integral_congr fun ϑ _ => ?_
  rw [gaussExpV_fderiv_eq hS hΓt J f B hJ hA hh ϑ e e']

include hS hΓt hJ hh h1 hC h2 hA in
/-- `⟨t, D_{e'}f_{[e]}(u)⟩ = D2int A (1_{e'}u) (1_e t)`. -/
theorem inner_fderiv_fBracket (e e' : FreeT b L) (u w : Lie N) :
    inner ℝ w (fderiv ℝ (fun X : Lie N => fBracket Γ J f e.1 (A + atLink e'.1 X) B) 0 u) =
      Lib.Taylor.D2int (multivariateGaussian 0 (covMatT (N := N) Γ)) (fun A => f (zeroTree b A) B)
        (applyJT J B) (Lib.Graphs.Tcl N L) A (atLink e'.1 u) (atLink e.1 w) := by
  rw [(hasFDerivAt_fBracket_shift hS hΓt J f B hJ hA hh h1 hC h2 e e').fderiv,
    ContinuousLinearMap.comp_apply, Lib.Taylor.alink_apply, inner_fderiv_Gh _ hh h1 h2 hC]

include hS hΓt hJ hh h1 hC h2 hA in
/-- **The closedness** (09:133): `∂_{e',Y}⟨X, f_{[e]}⟩ = ∂_{e,X}⟨Y, f_{[e']}⟩`. -/
theorem fBracket_closed (e e' : FreeT b L) (X Y : Lie N) :
    inner ℝ (fderiv ℝ (fun Z : Lie N => fBracket Γ J f e.1 (A + atLink e'.1 Z) B) 0 Y) X =
      inner ℝ (fderiv ℝ (fun Z : Lie N => fBracket Γ J f e'.1 (A + atLink e.1 Z) B) 0 X) Y := by
  rw [real_inner_comm, inner_fderiv_fBracket hS hΓt J f B hJ hh h1 hC h2 hA e e',
    real_inner_comm, inner_fderiv_fBracket hS hΓt J f B hJ hh h1 hC h2 hA e' e]
  exact D2int_symm _ hh _ _ A _ _

include hS hΓt hJ hh h0 h1 h2 hA in
/-- **`φ_f` converges** (09:133). -/
theorem intervalIntegrable_phi :
    IntervalIntegrable (fun ϑ => (fTheta Γ J f ϑ A B - fTheta Γ J f 0 A B) / ϑ) volume 0 1 := by
  have hfun : (fun ϑ => (fTheta Γ J f ϑ A B - fTheta Γ J f 0 A B) / ϑ) = fun ϑ =>
      ((∫ x, (fun A => f (zeroTree b A) B) (Lib.Taylor.XX A (applyJT J B) (Lib.Graphs.Tcl N L) ϑ x)
        ∂(multivariateGaussian 0 (covMatT (N := N) Γ))) -
        ∫ x, (fun A => f (zeroTree b A) B) (Lib.Taylor.XX A (applyJT J B) (Lib.Graphs.Tcl N L) 0 x)
        ∂(multivariateGaussian 0 (covMatT (N := N) Γ))) / ϑ :=
    funext fun ϑ => by rw [fTheta_eq hS hΓt J f B hJ hA, fTheta_eq hS hΓt J f B hJ hA]
  rw [hfun]
  exact intervalIntegrable_quot hS hh h0 h1 h2 A _ _

include hS hΓt hJ hh h0 h1 h2 hA in
/-- **`∂_eφ_f = f_{[e]}`** (09:129-131). -/
theorem phiF_grad (e : FreeT b L) :
    DifferentiableAt ℝ (fun X : Lie N => phiF Γ J f (A + atLink e.1 X) B) 0 ∧
      coordGrad (fun A' => phiF Γ J f A' B) A e.1 = fBracket Γ J f e.1 A B := by
  set μ := multivariateGaussian 0 (covMatT (N := N) Γ)
  set P := phiH μ (fun A => f (zeroTree b A) B) (applyJT J B) (Lib.Graphs.Tcl N L)
  have hP : ∀ A', HasFDerivAt P _ A' := fun A' => hasFDerivAt_phiH hS hh h0 h1 h2 _ _ A'
  have hfun : (fun X : Lie N => phiF Γ J f (A + atLink e.1 X) B) =
      fun X => P (A + Lib.Taylor.alink N L e.1 X) := funext fun X => by
    rw [Lib.Taylor.alink_apply]
    exact phiF_eq hS hΓt J f B hJ (Lib.Taylor.tree_add_atLink hA e.2 X)
  have hAff : HasFDerivAt (fun X : Lie N => A + Lib.Taylor.alink N L e.1 X) (Lib.Taylor.alink N L e.1) 0 :=
    ((Lib.Taylor.alink N L e.1).hasFDerivAt (x := (0 : Lie N))).const_add A
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact (hP _).differentiableAt.comp (0 : Lie N) hAff.differentiableAt
  · have hcg : coordGrad (fun A' => phiF Γ J f A' B) A e.1 = coordGrad P A e.1 := by
      unfold coordGrad
      rw [hfun]
      rfl
    rw [hcg, fBracket_eq hS hΓt J f B hJ hA e.2]
    refine ext_inner_left ℝ fun w => ?_
    rw [Lib.Taylor.inner_coordGrad' (hP A).differentiableAt, (hP A).fderiv, iint_fderiv_apply _ hh h1,
      Lib.Taylor.inner_Gh _ hh h1]

include hS hΓt hsym hJ hh h0 h1 hC h2 hA in
/-- **(e.interpolation)** (09:126). -/
theorem interpolation :
    f A B - gaussExpT Γ (fun Z => f (applyJT J B + Z) B) =
      (∑ e : FreeT b L, inner ℝ ((A - applyJT J B) e.1) (fBracket Γ J f e.1 A B)) -
        ∑ e : FreeT b L, ∑ e' : FreeT b L, Γ e.1 e'.1 *
          ∑ a, inner ℝ (lieBasis N a)
            (fderiv ℝ (fun X : Lie N => fBracket Γ J f e.1 (A + atLink e'.1 X) B) 0 (lieBasis N a)) := by
  set μ := multivariateGaussian 0 (covMatT (N := N) Γ)
  set h := fun A => f (zeroTree b A) B with hh_def
  set J0 := applyJT J B
  have hcore := Lib.Taylor.interp_phi Lib.Gaussian.ibpStmt hS hh h0 h1 h2 A J0 (Lib.Graphs.Tcl N L)
  have hA' : f A B = h A := by simp [hh_def, Lib.Graphs.zeroTree_eq_self hA]
  rw [hA', gaussExp_eq hS hΓt J f B hJ, hcore]
  have hAJ : ∀ e, inTreeT b e → (A - J0) e = 0 := fun e he => by simp [hA e he, J0, hJ e he]
  have t1 : ∑ e : FreeT b L, inner ℝ ((A - J0) e.1) (fBracket Γ J f e.1 A B) =
      Lib.Taylor.Phi_Interpolation μ h J0 (Lib.Graphs.Tcl N L) A (A - J0) := by
    calc ∑ e : FreeT b L, inner ℝ ((A - J0) e.1) (fBracket Γ J f e.1 A B)
        = ∑ e : FreeT b L, Lib.Taylor.Phi_Interpolation μ h J0 (Lib.Graphs.Tcl N L) A (atLink e.1 ((A - J0) e.1)) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [fBracket_eq hS hΓt J f B hJ hA e.2, Lib.Taylor.inner_Gh μ hh h1]
      _ = ∑ e : Link (Torus L), Lib.Taylor.Phi_Interpolation μ h J0 (Lib.Graphs.Tcl N L) A (atLink e ((A - J0) e)) := by
          refine (Lib.Series.sum_free b (fun e => Lib.Taylor.Phi_Interpolation μ h J0 (Lib.Graphs.Tcl N L) A (atLink e ((A - J0) e)))
            fun e he => ?_).symm
          rw [hAJ e he]
          have : atLink e (0 : Lie N) = 0 := by simp [atLink]
          rw [this, Lib.Taylor.Phi_zero]
      _ = Lib.Taylor.Phi_Interpolation μ h J0 (Lib.Graphs.Tcl N L) A (∑ e : Link (Torus L), atLink e ((A - J0) e)) :=
          (Lib.Taylor.Phi_finsetSum μ hh h1 J0 (Lib.Graphs.Tcl N L) A Finset.univ _).symm
      _ = Lib.Taylor.Phi_Interpolation μ h J0 (Lib.Graphs.Tcl N L) A (A - J0) := by
          congr 1
          exact Finset.univ_sum_single (A - J0)
  have t2 : ∑ e : FreeT b L, ∑ e' : FreeT b L, Γ e.1 e'.1 *
      ∑ a, inner ℝ (lieBasis N a)
        (fderiv ℝ (fun X : Lie N => fBracket Γ J f e.1 (A + atLink e'.1 X) B) 0 (lieBasis N a)) =
      ∑ i : Link (Torus L) × LieIdx N, ∑ j : Link (Torus L) × LieIdx N,
        covMatT (N := N) Γ i j * Lib.Taylor.D2int μ h J0 (Lib.Graphs.Tcl N L) A (Lib.Graphs.Tcl N L (EuclideanSpace.single j 1))
          (Lib.Graphs.Tcl N L (EuclideanSpace.single i 1)) := by
    have hT : ∀ i : Link (Torus L) × LieIdx N, Lib.Graphs.Tcl N L (EuclideanSpace.single i 1) =
        atLink i.1 (lieBasis N i.2) := fun i => Lib.Graphs.Tcl_single i.1 i.2
    simp_rw [hT]
    rw [sum_cov_free Γ hΓt hsym (fun e e' a a' => Lib.Taylor.D2int μ h J0 (Lib.Graphs.Tcl N L) A
      (atLink e' (lieBasis N a')) (atLink e (lieBasis N a)))]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun a _ => inner_fderiv_fBracket hS hΓt J f B hJ hh h1 hC h2 hA e e' _ _
  rw [t1, t2]

end Setting

end YMFlow.M2.Proofs.GaussEquation
