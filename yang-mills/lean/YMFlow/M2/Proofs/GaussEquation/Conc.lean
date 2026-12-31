module

public import YMFlow.M2.Statements.OneStep
public import YMFlow.M2.Proofs.GaussEquation.Model
public import YMFlow.M2.Proofs.GaussEquation.Abs
public import YMFlow.M1.Statements.Compare
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import YMFlow.M1.Statements.Gauss
public import Mathlib.Analysis.Matrix.Order
public import YMFlow.Paper.Defs.S9
public import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.Graphs.Graphs06
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor09
public import YMFlow.Lib.Taylor.Taylor12

/-!
# x.gaussequation, helper: the objects of Section 9 in terms of `h = f(zeroTree ·, B)`

For a fine field `A` which vanishes on the tree, a free link `e`, and the Gaussian field `Z = T x` (which
vanishes on the tree almost surely): `gradTheta`, `fBracket`, `fTheta`, `gradDiv` and the derivatives of
`(∂_e f)` at the argument of `f^ϑ` are those of `h` (as in M1 `Interpolation/Link.lean`, copied and extended).
-/

public section

noncomputable section

open YMFlow MeasureTheory ProbabilityTheory Set
open scoped Interval

namespace YMFlow.M2.Proofs.GaussEquation

/-! ## Generic: precomposition of the double integral -/

section Generic

variable {ι : Type} [Fintype ι] {W V U : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup U] [NormedSpace ℝ U]

theorem dint_comp (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] {Ψ : W → (W →L[ℝ] V)}
    (hΨ : Continuous Ψ) {C : ℝ} {q : ℕ} (hb : Lib.Taylor.PB Ψ C q) (A J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W)
    (α : U →L[ℝ] W) :
    (∫ θ in (0 : ℝ)..1, ∫ x, θ • Ψ (Lib.Taylor.XX A J T θ x) ∂μ).comp α =
      ∫ θ in (0 : ℝ)..1, θ • ∫ x, (Ψ (Lib.Taylor.XX A J T θ x)).comp α ∂μ := by
  set P : (W →L[ℝ] V) →L[ℝ] (U →L[ℝ] V) := (ContinuousLinearMap.compL ℝ U W V).flip α with hP
  have hPa : ∀ D : W →L[ℝ] V, P D = D.comp α := fun D => rfl
  have hint : ∀ θ : ℝ, ∫ x, θ • Ψ (Lib.Taylor.XX A J T θ x) ∂μ = θ • ∫ x, Ψ (Lib.Taylor.XX A J T θ x) ∂μ :=
    fun θ => integral_smul _ _
  simp_rw [hint]
  have hc : ContinuousOn (fun θ : ℝ => θ • ∫ x, Ψ (Lib.Taylor.XX A J T θ x) ∂μ) (Icc 0 1) :=
    continuousOn_id.smul (Lib.Taylor.continuousOn_gint μ hΨ hb A J T)
  rw [← hPa, ← P.intervalIntegral_comp_comm (hc.intervalIntegrable_of_Icc zero_le_one)]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [uIcc_of_le zero_le_one] at hθ
  simp only [map_smul]
  rw [← P.integral_comp_comm (Lib.Taylor.integrable_PB μ hΨ hb A J T hθ.1 hθ.2)]
  rfl

end Generic

variable {N : ℕ} {L Lc : ℕ+} {b : ℕ}

/-! ## The tree -/

theorem XX_tree {ι : Type} [Fintype ι] {A J : Field (Torus L) (Lie N)}
    {T : EuclideanSpace ℝ ι →L[ℝ] Field (Torus L) (Lie N)}
    (hA : ∀ e, inTreeT b e → A e = 0) (hJ : ∀ e, inTreeT b e → J e = 0) {x : EuclideanSpace ℝ ι}
    (hx : ∀ e, inTreeT b e → T x e = 0) (θ : ℝ) : ∀ e, inTreeT b e → Lib.Taylor.XX A J T θ x e = 0 :=
  fun e he => by simp [Lib.Taylor.XX, hA e he, hJ e he, hx e he]

theorem thetaArg_eq (J : Link (Torus L) → Link (Torus Lc) → ℝ) (ϑ : ℝ) (A : Field (Torus L) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (x : EuclideanSpace ℝ (Link (Torus L) × LieIdx N)) :
    thetaArg J ϑ A B (fieldOfCoord x) = Lib.Taylor.XX A (applyJT J B) (Lib.Graphs.Tcl N L) ϑ x := rfl

theorem inner_Lam (e : Link (Torus L)) (φ : Field (Torus L) (Lie N) →L[ℝ] ℝ) (w : Lie N) :
    inner ℝ w (Lib.Taylor.Lam N L e φ) = φ (atLink e w) := by
  have hw : w = ∑ a, inner ℝ (lieBasis N a) w • lieBasis N a := ((lieBasis N).sum_repr' w).symm
  conv_rhs => rw [hw, ← Lib.Taylor.alink_apply, map_sum, map_sum]
  rw [Lib.Taylor.Lam_apply, inner_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_smul_right, map_smul, map_smul, Lib.Taylor.alink_apply, smul_eq_mul, real_inner_comm, mul_comm]

/-! ## The concrete setting -/

section Setting

variable (Γ : Link (Torus L) → Link (Torus L) → ℝ)
  (hS : (covMatT (N := N) Γ).PosSemidef) (hΓt : ∀ e, inTreeT b e → ∀ e', Γ e e' = 0)

include hS hΓt in
theorem ae_T : ∀ᵐ x ∂(multivariateGaussian 0 (covMatT (N := N) Γ)),
    ∀ e, inTreeT b e → Lib.Graphs.Tcl N L x e = 0 :=
  Lib.Graphs.ae_tree_zero b Γ hS fun e he => hΓt e he e

variable {Γ} (J : Link (Torus L) → Link (Torus Lc) → ℝ)
  (f : Field (Torus L) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (B : Field (Torus Lc) (Lie N))
  (hJ : ∀ e, inTreeT b e → applyJT J B e = 0)

include hS hΓt hJ in
theorem gradTheta_eq {A : Field (Torus L) (Lie N)} (hA : ∀ e, inTreeT b e → A e = 0)
    {e : Link (Torus L)} (he : ¬ inTreeT b e) (ϑ : ℝ) :
    gradTheta Γ J f e ϑ A B = ∫ x, coordGrad (fun A'' => f (zeroTree b A'') B)
      (Lib.Taylor.XX A (applyJT J B) (Lib.Graphs.Tcl N L) ϑ x) e ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) := by
  unfold gradTheta gaussExpV
  refine integral_congr_ae ?_
  filter_upwards [ae_T Γ hS hΓt] with x hx
  rw [thetaArg_eq]
  exact Lib.Graphs.coordGrad_zeroTree b (fun A'' => f A'' B) (XX_tree hA hJ hx ϑ) he

include hS hΓt hJ in
theorem fBracket_eq {A : Field (Torus L) (Lie N)} (hA : ∀ e, inTreeT b e → A e = 0)
    {e : Link (Torus L)} (he : ¬ inTreeT b e) :
    fBracket Γ J f e A B = Lib.Taylor.Gh (multivariateGaussian 0 (covMatT (N := N) Γ))
      (fun A'' => f (zeroTree b A'') B) (applyJT J B) (Lib.Graphs.Tcl N L) e A := by
  unfold fBracket Lib.Taylor.Gh
  exact intervalIntegral.integral_congr fun θ _ => gradTheta_eq hS hΓt J f B hJ hA he θ

include hS hΓt hJ in
theorem fTheta_eq {A : Field (Torus L) (Lie N)} (hA : ∀ e, inTreeT b e → A e = 0) (t : ℝ) :
    fTheta Γ J f t A B = ∫ x, f (zeroTree b (Lib.Taylor.XX A (applyJT J B) (Lib.Graphs.Tcl N L) t x)) B
      ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) := by
  unfold fTheta gaussExpT
  refine integral_congr_ae ?_
  filter_upwards [ae_T Γ hS hΓt] with x hx
  rw [thetaArg_eq, Lib.Graphs.zeroTree_eq_self (XX_tree hA hJ hx t)]

include hS hΓt hJ in
theorem gaussExp_eq :
    gaussExpT Γ (fun Z => f (applyJT J B + Z) B) = ∫ x, f (zeroTree b (applyJT J B + Lib.Graphs.Tcl N L x)) B
      ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) := by
  unfold gaussExpT
  refine integral_congr_ae ?_
  filter_upwards [ae_T Γ hS hΓt] with x hx
  have : zeroTree b (applyJT J B + Lib.Graphs.Tcl N L x) = applyJT J B + Lib.Graphs.Tcl N L x :=
    Lib.Graphs.zeroTree_eq_self fun e he => by simp [hJ e he, hx e he]
  rw [this]
  rfl

include hS hΓt hJ in
theorem phiF_eq {A : Field (Torus L) (Lie N)} (hA : ∀ e, inTreeT b e → A e = 0) :
    phiF Γ J f A B = phiH (multivariateGaussian 0 (covMatT (N := N) Γ))
      (fun A'' => f (zeroTree b A'') B) (applyJT J B) (Lib.Graphs.Tcl N L) A := by
  unfold phiF phiH
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [fTheta_eq hS hΓt J f B hJ hA]

end Setting

/-! ## Derivatives of `h` at the fields which vanish on the tree -/

section Deriv

variable {h : Field (Torus L) (Lie N) → ℝ} {C : ℝ} {q : ℕ}

/-- K2: the derivative of `Y ↦ ∂_e f(P + Y 1_{e'})` at `0` is `D(∂_e h)(P) ∘ 1_{e'}`. -/
theorem fderiv_coordGrad_eq (fB : Field (Torus L) (Lie N) → ℝ)
    (hh : ContDiff ℝ 2 (fun A => fB (zeroTree b A))) {P : Field (Torus L) (Lie N)}
    (hP : ∀ e, inTreeT b e → P e = 0) {e e' : Link (Torus L)} (he : ¬ inTreeT b e)
    (he' : ¬ inTreeT b e') :
    fderiv ℝ (fun Y : Lie N => coordGrad fB (P + atLink e' Y) e) 0 =
      (fderiv ℝ (G1 (fun A => fB (zeroTree b A)) (Lib.Taylor.Lam N L e)) P).comp (Lib.Taylor.alink N L e') := by
  have hfun : (fun Y : Lie N => coordGrad fB (P + atLink e' Y) e) =
      fun Y => G1 (fun A => fB (zeroTree b A)) (Lib.Taylor.Lam N L e) (P + Lib.Taylor.alink N L e' Y) := by
    funext Y
    rw [Lib.Graphs.coordGrad_zeroTree b fB (Lib.Taylor.tree_add_atLink hP he' Y) he, coordGrad_eq_G1 hh, Lib.Taylor.alink_apply]
  rw [hfun]
  have hAff : HasFDerivAt (fun Y : Lie N => P + Lib.Taylor.alink N L e' Y) (Lib.Taylor.alink N L e') 0 :=
    ((Lib.Taylor.alink N L e').hasFDerivAt (x := (0 : Lie N))).const_add P
  have hP0 : P + Lib.Taylor.alink N L e' 0 = P := by simp
  have hG : HasFDerivAt (G1 (fun A => fB (zeroTree b A)) (Lib.Taylor.Lam N L e))
      (fderiv ℝ (G1 (fun A => fB (zeroTree b A)) (Lib.Taylor.Lam N L e)) P) (P + Lib.Taylor.alink N L e' 0) := by
    rw [hP0]
    exact ((contDiff_G1 hh).differentiable one_ne_zero P).hasFDerivAt
  exact (hG.comp (0 : Lie N) hAff).fderiv

theorem inner_fderiv_G1 (hh : ContDiff ℝ 2 h) (e : Link (Torus L)) (P v : Field (Torus L) (Lie N))
    (w : Lie N) :
    inner ℝ w (fderiv ℝ (G1 h (Lib.Taylor.Lam N L e)) P v) = fderiv ℝ (fderiv ℝ h) P v (atLink e w) := by
  rw [fderiv_G1 hh P, ContinuousLinearMap.comp_apply, inner_Lam]

/-- K1: `⟨w, D_{e'}(∂_e f)(P) u⟩ = D²h(P)(1_{e'}u)(1_e w)`. -/
theorem inner_fderiv_coordGrad (fB : Field (Torus L) (Lie N) → ℝ)
    (hh : ContDiff ℝ 2 (fun A => fB (zeroTree b A))) {P : Field (Torus L) (Lie N)}
    (hP : ∀ e, inTreeT b e → P e = 0) {e e' : Link (Torus L)} (he : ¬ inTreeT b e)
    (he' : ¬ inTreeT b e') (u w : Lie N) :
    inner ℝ w (fderiv ℝ (fun Y : Lie N => coordGrad fB (P + atLink e' Y) e) 0 u) =
      fderiv ℝ (fderiv ℝ (fun A => fB (zeroTree b A))) P (atLink e' u) (atLink e w) := by
  rw [fderiv_coordGrad_eq fB hh hP he he', ContinuousLinearMap.comp_apply, Lib.Taylor.alink_apply,
    inner_fderiv_G1 hh]

theorem gradDiv_eq (f : Field (Torus L) (Lie N) → Field (Torus Lc) (Lie N) → ℝ)
    (B : Field (Torus Lc) (Lie N)) (hh : ContDiff ℝ 2 (fun A => f (zeroTree b A) B))
    {P : Field (Torus L) (Lie N)} (hP : ∀ e, inTreeT b e → P e = 0) {e e' : Link (Torus L)}
    (he : ¬ inTreeT b e) (he' : ¬ inTreeT b e') :
    M2.gradDiv f e e' P B = ∑ a, fderiv ℝ (fderiv ℝ (fun A => f (zeroTree b A) B)) P
      (atLink e' (lieBasis N a)) (atLink e (lieBasis N a)) := by
  unfold M2.gradDiv
  exact Finset.sum_congr rfl fun a _ =>
    inner_fderiv_coordGrad (fun A' => f A' B) hh hP he he' _ _

theorem coordGrad_cont_PB (hh : ContDiff ℝ 2 h) (h1 : Lib.Taylor.PB (fderiv ℝ h) C q) (e : Link (Torus L)) :
    Continuous (fun y => coordGrad h y e) ∧ Lib.Taylor.PB (fun y => coordGrad h y e) (Lib.Taylor.kLam N L e * C) q := by
  have hfun : (fun y => coordGrad h y e) = G1 h (Lib.Taylor.Lam N L e) := funext fun y => coordGrad_eq_G1 hh y e
  rw [hfun]
  exact ⟨(contDiff_G1 hh).continuous, PB_G1 (kLam_nonneg e) (Lib.Taylor.norm_Lam_le e) h1⟩

variable {ι : Type} [Fintype ι]

/-- `⟨X, D(Gh e)(A) u⟩ = D2int A u (1_e X)`. -/
theorem inner_fderiv_Gh (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] (hh : ContDiff ℝ 2 h)
    (h1 : Lib.Taylor.PB (fderiv ℝ h) C q) (h2 : Lib.Taylor.PB2 h C q) (hC : 0 ≤ C) (J0 : Field (Torus L) (Lie N))
    (T : EuclideanSpace ℝ ι →L[ℝ] Field (Torus L) (Lie N)) (e : Link (Torus L))
    (A u : Field (Torus L) (Lie N)) (X : Lie N) :
    inner ℝ X (fderiv ℝ (Lib.Taylor.Gh μ h J0 T e) A u) = Lib.Taylor.D2int μ h J0 T A u (atLink e X) := by
  obtain ⟨D, hD, hDu⟩ := Lib.Taylor.hasFDerivAt_Phi μ hh h1 h2 J0 T A (atLink e X)
  have hG := (hasFDerivAt_Gh' μ hh h1 h2 hC J0 T e A).differentiableAt.hasFDerivAt
  have hfun : (fun A' => Lib.Taylor.Phi_Interpolation μ h J0 T A' (atLink e X)) = fun A' => inner ℝ X (Lib.Taylor.Gh μ h J0 T e A') :=
    funext fun A' => (Lib.Taylor.inner_Gh μ hh h1 J0 T e A' X).symm
  have h3 : HasFDerivAt (fun A' => inner ℝ X (Lib.Taylor.Gh μ h J0 T e A'))
      ((innerSL ℝ X).comp (fderiv ℝ (Lib.Taylor.Gh μ h J0 T e) A)) A :=
    (innerSL ℝ X).hasFDerivAt.comp A hG
  rw [hfun] at hD
  rw [← hDu u, hD.unique h3]
  rfl

end Deriv

end YMFlow.M2.Proofs.GaussEquation
