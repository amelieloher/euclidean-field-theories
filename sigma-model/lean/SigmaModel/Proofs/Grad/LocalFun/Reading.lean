module

public import SigmaModel.Statements.Grad.Initial
import SigmaModel.Proofs.Compact.Quartic.Normalized
import SigmaModel.Proofs.Compact.Quartic.Quadratic

/-!
# Reading the smooth core
`GradLocalFunReading` identifies the site energy of a smooth local test
(P2:L3497, P2:L6328–6330) with its spherical gradient (L213–215).
-/

public section

open Filter
open scoped Topology
open SigmaModel.Compact SigmaModel.CompactQuartic SigmaModel.Grad

namespace SigmaModel.GradLocalFunReading

noncomputable section

variable {X : Type*} {n : ℕ}

variable [Fintype X]

private def read (F : LocalFun X n) (v : X → Amb n) : F.sites → Amb n :=
  fun y => hat (v y)

private theorem normalized_eq_near {E : Type*} [Zero E] (F : LocalFun X n) (L : ℂ → E)
    {v : X → Amb n} (hv : ∀ x, v x ≠ 0) :
    normalizedExtension (fun q => L (F.val q)) =ᶠ[𝓝 v] fun w => L (F.toFun (read F w)) := by
  have hn : ∀ᶠ w : X → Amb n in 𝓝 v, ∀ x, w x ≠ 0 := by
    rw [Filter.eventually_all]
    exact fun x => (continuous_apply x).continuousAt.eventually_ne (hv x)
  filter_upwards [hn] with w hw
  rw [normalizedExtension, dite_eq_left hw]
  rfl

private theorem smooth_normalized (F : LocalFun X n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F.val) (ambientChart Set.univ) := by
  intro v hv
  have hr : ContDiffAt ℝ (⊤ : ℕ∞) (read F) v :=
    contDiffAt_pi.mpr fun y => (hat_smooth (hv.1 y)).comp v
      (contDiff_apply ℝ (Amb n) (y : X)).contDiffAt
  exact ((F.smooth.contDiffAt.comp v hr).congr_of_eventuallyEq
    (normalized_eq_near F id hv.1)).contDiffWithinAt

private def readDerivative (F : LocalFun X n) (q : Config X n) :
    (X → Amb n) →L[ℝ] (F.sites → Amb n) :=
  ContinuousLinearMap.pi fun y =>
    (tangentProjection (q y)).comp (ContinuousLinearMap.proj (y : X))

private theorem fderiv_normalized (F : LocalFun X n) (q : Config X n) (L : ℂ →L[ℝ] ℝ) :
    fderiv ℝ (normalizedExtension (fun p => L (F.val p))) (Bg.ambientConfig q) =
      L.comp ((fderiv ℝ F.toFun (fun y => (q y : Amb n))).comp (readDerivative F q)) := by
  have hr : HasFDerivAt (read F) (readDerivative F q) (Bg.ambientConfig q) := by
    refine hasFDerivAt_pi.mpr fun y => ?_
    have hh := ((hat_smooth (spin_ne_zero (q y))).differentiableAt (by simp)).hasFDerivAt
    rw [hat_fderiv_unit] at hh
    exact hh.comp (Bg.ambientConfig q)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => Amb n) (y : X)).hasFDerivAt
  have hRead : read F (Bg.ambientConfig q) = fun y : F.sites => (q y : Amb n) := by
    funext y
    simp [read, Bg.ambientConfig, hat]
  have hd := (F.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt.comp _ hr
  rw [hRead] at hd
  have hL := L.hasFDerivAt.comp (Bg.ambientConfig q) hd
  exact ((normalized_eq_near F L (fun x => spin_ne_zero (q x))).hasFDerivAt_iff.mpr hL).fderiv

variable [DecidableEq X]

private def siteDirection (F : LocalFun X n) (x : X) : Amb n →L[ℝ] (F.sites → Amb n) :=
  ContinuousLinearMap.pi fun y => if (y : X) = x then ContinuousLinearMap.id ℝ _ else 0

omit [Fintype X] in
private theorem projected_read_single (F : LocalFun X n) (q : Config X n) (x : X) (v : Amb n) :
    readDerivative F q (Pi.single x (Bg.spinProj (q x : Amb n) v)) =
      siteDirection F x (tangentProjection (q x) v) := by
  funext y
  by_cases hy : (y : X) = x
  · have hid := tangentProjection_tangent (q x)
      ⟨tangentProjection (q x) v, tangentProjection_mem (q x) v⟩
    simpa [readDerivative, siteDirection, hy, Bg.spinProj, tangentProjection_apply] using hid
  · simp [readDerivative, siteDirection, hy]

private def siteDifferential (F : LocalFun X n) (q : Config X n) (x : X) : Amb n →L[ℝ] ℂ :=
  (fderiv ℝ F.toFun (fun y => (q y : Amb n))).comp (siteDirection F x)

omit [Fintype X] in
private theorem siteDifferential_basis (F : LocalFun X n) (q : Config X n) (x : X) (i : Fin n) :
    siteDifferential F q x (EuclideanSpace.single i 1) = F.ambGrad q x i := by
  by_cases hx : x ∈ F.sites
  · simp only [siteDifferential, ContinuousLinearMap.comp_apply, LocalFun.ambGrad, hx, dite_true]
    congr 1
    funext y
    by_cases hy : (y : X) = x
    · have he : y = (⟨x, hx⟩ : F.sites) := Subtype.ext hy
      subst y
      simp [siteDirection]
    · have he : y ≠ (⟨x, hx⟩ : F.sites) := fun h => hy (congrArg Subtype.val h)
      simp [siteDirection, hy, he]
  · have hz : siteDirection F x (EuclideanSpace.single i 1) = 0 := by
      funext y
      have hy : (y : X) ≠ x := fun h => hx (h ▸ y.2)
      simp [siteDirection, hy]
    simp [siteDifferential, hz, LocalFun.ambGrad, hx]

omit [Fintype X] in
private theorem siteDifferential_projected_basis (F : LocalFun X n) (q : Config X n)
    (x : X) (i : Fin n) :
    siteDifferential F q x (tangentProjection (q x) (EuclideanSpace.single i 1)) =
      F.grad q x i := by
  have hq : (∑ j, (q x : Amb n) j • EuclideanSpace.single j (1 : ℝ)) = (q x : Amb n) := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (q x : Amb n)
  have hSum : siteDifferential F q x (q x : Amb n) =
      ∑ j, ((q x : Amb n) j : ℂ) * F.ambGrad q x j := by
    conv_lhs => rw [← hq]
    simp only [map_sum, map_smul, siteDifferential_basis, Complex.real_smul]
  simp [tangentProjection_apply, EuclideanSpace.inner_single_right, Complex.real_smul,
    siteDifferential_basis, hSum, LocalFun.grad]

private theorem derivative_projected_basis (F : LocalFun X n) (q : Config X n)
    (x : X) (i : Fin n) (L : ℂ →L[ℝ] ℝ) :
    derivative (fun p => L (F.val p)) q
      (Pi.single x (Bg.spinProj (q x : Amb n) (EuclideanSpace.single i 1))) =
      L (F.grad q x i) := by
  rw [derivative, fderiv_normalized, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, projected_read_single]
  exact congrArg L (siteDifferential_projected_basis F q x i)

end

end SigmaModel.GradLocalFunReading

namespace SigmaModel

theorem GradLocalFunReading.proof : GradLocalFunReading.Stmt := by
  intro R n _ F
  refine ⟨GradLocalFunReading.smooth_normalized F, fun q x => ?_⟩
  unfold complexSiteSq siteDerivativeSq
  simp_rw [← Complex.reCLM_apply, ← Complex.imCLM_apply,
    GradLocalFunReading.derivative_projected_basis]
  rw [← Finset.sum_add_distrib, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, pow_two]

end SigmaModel
