module

public import SigmaModel.Proofs.Step.Orbit.AxialHessian
public import SigmaModel.Proofs.Step.Orbit.ArraySymmetry
public import SigmaModel.Proofs.Obs.Jets.JetCalculus

/-! Covariance of the Hessian in the fixed-pole chart (L1859–L1864). -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore ObsJets DensityTransferBound Filter
open scoped Topology

theorem linear_hessian_invariance {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (L : E →L[ℝ] E)
    (hf : ContDiffAt ℝ 2 f 0) (he : f ∘ L = f) (a b : E) :
    fderiv ℝ (fderiv ℝ f) 0 (L a) (L b) = fderiv ℝ (fderiv ℝ f) 0 a b := by
  have hh := iterated_linear_precomp L (f := f) (x := 0) (j := 2)
    (by simpa using hf)
  rw [he, map_zero] at hh
  have h := congrArg (fun g => g ![a, b]) hh
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_two_apply, iteratedFDeriv_two_apply] at h
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply] using h.symm

/-- Applying the same map to every tangent coordinate commutes with the affine arrays. -/
theorem affine_hessian_invariance {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
    (I : Finset Lattice) (o : Lattice) (w : Lattice → ℝ) (F : (I → Amb n) → 𝕜)
    (L : Amb n →L[ℝ] Amb n) (hF : ContDiffAt ℝ 2 F 0)
    (hEq : ∀ z, F (fun i => L (z i)) = F z) (μ ν : Fin 2) (a b : Amb n) :
    let H := fderiv ℝ (fderiv ℝ F) 0
    H (affineArray I o (fun i => w i) μ (L a)) (affineArray I o (fun i => w i) ν (L b)) =
      H (affineArray I o (fun i => w i) μ a) (affineArray I o (fun i => w i) ν b) := by
  let L' : (I → Amb n) →L[ℝ] (I → Amb n) :=
    ContinuousLinearMap.pi fun i => L.comp (ContinuousLinearMap.proj i)
  have heq : F ∘ L' = F := funext hEq
  have ha (μ : Fin 2) (a : Amb n) :
      L' (affineArray I o (fun i => w i) μ a) = affineArray I o (fun i => w i) μ (L a) := by
    funext i
    simp [L', affineArray, map_smul]
  intro H
  have h := linear_hessian_invariance F L' hF heq
    (affineArray I o (fun i => w i) μ a) (affineArray I o (fun i => w i) ν b)
  rw [ha, ha] at h
  exact h

/-- Projecting the chart's input field to the tangent plane does not change the readout. -/
theorem anchored_chart_project {G : Type} {n : ℕ} (I : Finset G)
    (e : Sph n) (w : G → ℝ) (z : I → Amb n) :
    anchoredChart I e w (fun i => tangL (e : Amb n) (z i)) = anchoredChart I e w z := by
  classical
  funext y
  unfold anchoredChart
  split_ifs with hy
  · congr 1
    change w y • tangL (e : Amb n) (tangL (e : Amb n) (z ⟨y, hy⟩)) =
      w y • tangL (e : Amb n) (z ⟨y, hy⟩)
    rw [tangL_idem]
  · rfl

/-- A pole-fixing orthogonal transformation of the input field rotates every chart spin. -/
theorem anchored_chart_rotate {G : Type} {n : ℕ} (I : Finset G)
    (e : Sph n) (w : G → ℝ) (z : I → Amb n)
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (hR : R (e : Amb n) = e) :
    anchoredChart I e w (fun i => R (z i)) = rotConfig R (anchoredChart I e w z) := by
  classical
  funext y
  unfold anchoredChart rotConfig
  dsimp only
  by_cases hy : y ∈ I
  · rw [dite_eq_left hy, dite_eq_left hy]
    apply Subtype.ext
    have htan : tang (e : Amb n) (R (z ⟨y, hy⟩)) =
        R (tang (e : Amb n) (z ⟨y, hy⟩)) := by
      have h := R.inner_map_map (e : Amb n) (z ⟨y, hy⟩)
      rw [hR] at h
      simp only [tang, map_sub, map_smul, hR, h]
    change (chartSpin e (w y • tang (e : Amb n) (R (z ⟨y, hy⟩))) : Amb n) =
      R (chartSpin e (w y • tang (e : Amb n) (z ⟨y, hy⟩)) : Amb n)
    rw [htan, ← map_smul]
    exact chartSpin_isometry R e e hR.symm _
  · rw [dite_eq_right hy, dite_eq_right hy]
    apply Subtype.ext
    exact hR.symm

/-- Reflection in a tangent hyperplane swaps two normalized tangent directions while
fixing the pole. -/
theorem pole_invariant_bilinear_symmetric {n : ℕ} {F : Type*}
    [AddCommGroup F] [Module ℝ F] (e : Sph n)
    (B : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] F)
    (hB : ∀ (R : Amb n ≃ₗᵢ[ℝ] Amb n), R (e : Amb n) = e →
      ∀ v w, B (R v) (R w) = B v w)
    (v w : Amb n) (hv' : inner ℝ (e : Amb n) v = 0)
    (hw' : inner ℝ (e : Amb n) w = 0) :
    B v w = B w v := by
  by_cases hv : v = 0
  · simp [hv]
  by_cases hw : w = 0
  · simp [hw]
  let a := ‖v‖⁻¹ • v
  let b := ‖w‖⁻¹ • w
  have ha : ‖a‖ = 1 := by
    simp [a, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), hv]
  have hb : ‖b‖ = 1 := by
    simp [b, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)), hw]
  let R : Amb n ≃ₗᵢ[ℝ] Amb n := (ℝ ∙ (a - b))ᗮ.reflection
  have heR : R (e : Amb n) = e := by
    apply Submodule.reflection_mem_subspace_eq_self
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [real_inner_comm]
    simp [a, b, inner_sub_right, inner_smul_right, hv', hw']
  have hab : R a = b := Submodule.reflection_sub (ha.trans hb.symm)
  have hba : R b = a := by
    rw [← hab]
    exact Submodule.reflection_reflection _ _
  have he : B a b = B b a := by
    simpa only [hab, hba] using (hB R heR a b).symm
  have hva : ‖v‖ • a = v := by simp [a, smul_smul, hv]
  have hwb : ‖w‖ • b = w := by simp [b, smul_smul, hw]
  calc
    B v w = B (‖v‖ • a) (‖w‖ • b) := by rw [hva, hwb]
    _ = (‖v‖ * ‖w‖) • B a b := by rw [LinearMap.map_smul₂, map_smul, smul_smul]
    _ = (‖w‖ * ‖v‖) • B b a := by rw [he, mul_comm]
    _ = B (‖w‖ • b) (‖v‖ • a) := by
      symm
      rw [LinearMap.map_smul₂, map_smul, smul_smul]
    _ = B w v := by rw [hva, hwb]


/-- The two axial tests and pole-fixing orthogonal invariance give all affine Hessian
identities required by the square average. -/
theorem chart_affine_hessian {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
    (x : Lattice) (Q : Finset Lattice) (E : Finset (EdgeOf Lattice))
    (f : Config Lattice n → 𝕜) (e : Sph n) (w : Lattice → ℝ) (u N : ℝ) (r : ℕ)
    (hf : Periods.plane.IsTermAt r u x Q E f N)
    (hw : ∀ y ∈ Periods.plane.sites E, w y ≠ 0)
    (htest : ∀ (v : Amb n) (h : IsFrame (e : Amb n) v) (μ : Fin 2),
      iteratedDeriv 2 (fun t : ℝ => f fun y => tilt h (t * (y μ - x μ : ℤ))) 0 = 0) :
    let I := Periods.plane.sites E
    let F := fun z => f (anchoredChart I e w z)
    let H := fderiv ℝ (fderiv ℝ F) 0
    let L := affineArray I x (fun i => w i)
    ContDiffAt ℝ 2 F 0 → (fun z => F (-z)) =ᶠ[nhds 0] F →
      (∀ μ v, H (L μ v) (L μ v) = 0) ∧
      (∀ a b, H (L 0 a) (L 1 b) = H (L 0 b) (L 1 a)) := by
  classical
  intro I F H L hF hEven
  have hproj (μ ν : Fin 2) (a b : Amb n) :
      H (L μ (tangL (e : Amb n) a)) (L ν (tangL (e : Amb n) b)) =
        H (L μ a) (L ν b) :=
    affine_hessian_invariance I x w F (tangL (e : Amb n)) hF
      (fun z => congrArg f (anchored_chart_project I e w z)) μ ν a b
  have htan (v : Amb n) : inner ℝ (e : Amb n) (tangL (e : Amb n) v) = 0 := by
    change inner ℝ (e : Amb n) (tang (e : Amb n) v) = 0
    simp [tang, inner_sub_right, inner_smul_right]
  have hax (μ : Fin 2) (v : Amb n) (hv : inner ℝ (e : Amb n) v = 0) :
      H (L μ v) (L μ v) = 0 := by
    by_cases hv' : v = 0
    · simp [hv']
    let a := ‖v‖⁻¹ • v
    have ha : ‖a‖ = 1 := by
      simp [a, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), hv']
    have ha' : inner ℝ (e : Amb n) a = 0 := by simp [a, inner_smul_right, hv]
    let frame : IsFrame (e : Amb n) a := ⟨by simp, ha, ha'⟩
    have haz : H (L μ a) (L μ a) = 0 :=
      affine_hessian_unit I x w f e a frame μ hf.isLocal hw (htest a frame μ) hF hEven
    have hva : ‖v‖ • a = v := by simp [a, smul_smul, hv']
    calc
      H (L μ v) (L μ v) = H (L μ (‖v‖ • a)) (L μ (‖v‖ • a)) := by rw [hva]
      _ = ‖v‖ • ‖v‖ • H (L μ a) (L μ a) := by
        rw [map_smul, map_smul, map_smul, smul_apply, map_smul]
      _ = 0 := by rw [haz]; simp
  refine ⟨fun μ v => (hproj μ μ v v).symm.trans (hax μ _ (htan v)), ?_⟩
  intro a b
  let B : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] 𝕜 :=
    { toFun := fun v => (H (L 0 v)).toLinearMap.comp (L 1)
      map_add' := by intro v v'; ext w'; simp [map_add]
      map_smul' := by intro c v; ext w'; simp [map_smul] }
  have hB (R : Amb n ≃ₗᵢ[ℝ] Amb n) (hR : R (e : Amb n) = e) (v w' : Amb n) :
      B (R v) (R w') = B v w' :=
    affine_hessian_invariance I x w F R.toContinuousLinearMap hF (fun z => by
      change f (anchoredChart I e w (fun i => R (z i))) = f (anchoredChart I e w z)
      rw [anchored_chart_rotate I e w z R hR]
      exact hf.invariant _ _) 0 1 v w'
  exact (hproj 0 1 a b).symm.trans
    ((pole_invariant_bilinear_symmetric e B hB _ _ (htan a) (htan b)).trans (hproj 0 1 b a))

end SigmaModel.Orbit
