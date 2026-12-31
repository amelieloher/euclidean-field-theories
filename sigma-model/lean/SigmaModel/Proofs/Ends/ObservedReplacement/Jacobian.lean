module

public import SigmaModel.Proofs.Ends.ObservedReplacement.Rotation
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.LinearAlgebra.Determinant

/-!
# Area Jacobians in `CompactObservedReplacement`: triangular isometric maps (P2:L1710, L1722)

A map of spins `(v, u) ↦ (A v, S(v) u)`, with isometric blocks `A` and `S(v)`, has a derivative
of determinant of absolute value one.
-/

public section

namespace SigmaModel.CompactObservedReplacement

/-- The determinant of a block triangular map. -/
theorem det_triangular {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (A : V →ₗ[ℝ] V) (N : V →ₗ[ℝ] W) (M : W →ₗ[ℝ] W) :
    LinearMap.det ((A ∘ₗ LinearMap.fst ℝ V W).prod
      (N ∘ₗ LinearMap.fst ℝ V W + M ∘ₗ LinearMap.snd ℝ V W)) =
      LinearMap.det A * LinearMap.det M := by
  classical
  let bV := Module.finBasis ℝ V
  let bW := Module.finBasis ℝ W
  have h : LinearMap.toMatrix (bV.prod bW) (bV.prod bW)
      ((A ∘ₗ LinearMap.fst ℝ V W).prod
        (N ∘ₗ LinearMap.fst ℝ V W + M ∘ₗ LinearMap.snd ℝ V W)) =
      Matrix.fromBlocks (LinearMap.toMatrix bV bV A) 0 (LinearMap.toMatrix bV bW N)
        (LinearMap.toMatrix bW bW M) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [LinearMap.toMatrix_apply]
  rw [← LinearMap.det_toMatrix (bV.prod bW), h, Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix]

/-- The derivative determinant of a skew product which is linear in the second variable,
read in any linear coordinates. -/
theorem det_fderiv_skew {V W X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (e : X ≃L[ℝ] V × W) (A : V →L[ℝ] V) (C : V → W →L[ℝ] W) (F : X → X) (x : X)
    (hC : DifferentiableAt ℝ C (e x).1)
    (hF : F =ᶠ[nhds x] fun y => e.symm (A (e y).1, C (e y).1 (e y).2)) :
    LinearMap.det (fderiv ℝ F x).toLinearMap =
      LinearMap.det A.toLinearMap * LinearMap.det (C (e x).1).toLinearMap := by
  have h1 : HasFDerivAt (fun y => (e y).1)
      ((ContinuousLinearMap.fst ℝ V W).comp (e : X →L[ℝ] V × W)) x :=
    hasFDerivAt_fst.comp x e.hasFDerivAt
  have h2 : HasFDerivAt (fun y => (e y).2)
      ((ContinuousLinearMap.snd ℝ V W).comp (e : X →L[ℝ] V × W)) x :=
    hasFDerivAt_snd.comp x e.hasFDerivAt
  have h3 := A.hasFDerivAt.comp x h1
  have h4 := (hC.hasFDerivAt.comp x h1).clm_apply h2
  have h5 := e.symm.hasFDerivAt.comp x (h3.prodMk h4)
  have h6 : HasFDerivAt F _ x := h5.congr_of_eventuallyEq hF
  rw [h6.fderiv]
  let N : V →ₗ[ℝ] W := (ContinuousLinearMap.apply ℝ W (e x).2).toLinearMap ∘ₗ
    (fderiv ℝ C (e x).1).toLinearMap
  rw [← det_triangular A.toLinearMap N (C (e x).1).toLinearMap,
    ← LinearMap.det_conj _ e.symm.toLinearEquiv]
  congr 1
  refine LinearMap.ext fun w => ?_
  refine congrArg e.symm (Prod.ext rfl ?_)
  exact add_comm _ _

/-- The absolute determinant of a sitewise isometry is one. -/
theorem abs_det_sitewise {ι : Type*} [Fintype ι] (A : ι → E →L[ℝ] E)
    (hA : ∀ i v, ‖A i v‖ = ‖v‖) (L : (ι → E) →ₗ[ℝ] (ι → E))
    (hL : ∀ u i, L u i = A i (u i)) : |LinearMap.det L| = 1 := by
  have h : L = LinearMap.pi fun i => (A i).toLinearMap ∘ₗ LinearMap.proj i :=
    LinearMap.ext fun u => funext fun i => hL u i
  rw [h, LinearMap.det_pi, Finset.abs_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  let f : E →ₗᵢ[ℝ] E := ⟨(A i).toLinearMap, hA i⟩
  exact abs_det_isometry (f.toLinearIsometryEquiv rfl)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The sitewise operator with given blocks. -/
@[expose] noncomputable def blocks (T : κ → E →L[ℝ] E) : (κ → E) →L[ℝ] (κ → E) :=
  ContinuousLinearMap.pi fun k => (T k).comp (ContinuousLinearMap.proj (R := ℝ) k)

omit [Fintype κ] in
theorem blocks_apply (T : κ → E →L[ℝ] E) (u : κ → E) (k : κ) : blocks T u k = T k (u k) := rfl

theorem blocks_eq_sum [DecidableEq κ] (T : κ → E →L[ℝ] E) :
    blocks T = ∑ k, (ContinuousLinearMap.single ℝ (fun _ : κ => E) k).comp
      ((T k).comp (ContinuousLinearMap.proj (R := ℝ) k)) := by
  refine ContinuousLinearMap.ext fun u => funext fun j => ?_
  simp [blocks_apply, sum_apply, Pi.single_apply]

theorem differentiableAt_blocks {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : V → κ → E →L[ℝ] E) (v : V) (hS : ∀ k, DifferentiableAt ℝ (fun w => S w k) v) :
    DifferentiableAt ℝ (fun w => blocks (S w)) v := by
  classical
  simp only [blocks_eq_sum]
  exact DifferentiableAt.fun_sum fun k _ =>
    (differentiableAt_const _).clm_comp ((hS k).clm_comp (differentiableAt_const _))

/-- A triangular map with isometric blocks has area Jacobian one. -/
theorem abs_det_fderiv_triangular (A : ι → E →L[ℝ] E) (hA : ∀ i v, ‖A i v‖ = ‖v‖)
    (S : (ι → E) → κ → E →L[ℝ] E) {U : Set (ι → E)} (hU : IsOpen U)
    (hS : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (fun v => S v k) U) (hiso : ∀ v k u, ‖S v k u‖ = ‖u‖)
    (F : (ι ⊕ κ → E) → (ι ⊕ κ → E))
    (v : ι ⊕ κ → E) (hv : (fun i => v (.inl i)) ∈ U)
    (hF : ∀ᶠ w in nhds v, F w = Sum.elim
      (fun i => A i (w (.inl i))) (fun k => S (fun i => w (.inl i)) k (w (.inr k)))) :
    |LinearMap.det (fderiv ℝ F v).toLinearMap| = 1 := by
  let e : (ι ⊕ κ → E) ≃L[ℝ] (ι → E) × (κ → E) :=
    ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι κ fun _ => E
  have hC : DifferentiableAt ℝ (fun w => blocks (S w)) (e v).1 :=
    differentiableAt_blocks S _ fun k =>
      ((hS k).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hv)
  have hev : F =ᶠ[nhds v] fun y => e.symm (blocks A (e y).1, blocks (S (e y).1) (e y).2) := by
    filter_upwards [hF] with w hw
    rw [hw]
    funext z
    rcases z with i | k <;> rfl
  rw [det_fderiv_skew e (blocks A) (fun w => blocks (S w)) F v hC hev, abs_mul,
    abs_det_sitewise A hA _ fun _ _ => rfl,
    abs_det_sitewise (S (e v).1) (hiso (e v).1) _ fun _ _ => rfl, one_mul]

end SigmaModel.CompactObservedReplacement
