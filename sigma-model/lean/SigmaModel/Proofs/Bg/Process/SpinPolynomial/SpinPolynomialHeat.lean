module

public import SigmaModel.Proofs.Bg.Process.Polynomial.LinearPolynomialHeat
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# SpinPolynomialHeat

Free heat with polynomial orbits for the independent spherical Laplacians at L102,
with time normalization from L219–L226. Apply the compact-set polynomial heat
theorem in flattened coordinates and pull it back to spin configurations.
-/

public section

open ContinuousLinearMap Finset NormedSpace
open scoped NNReal

namespace SigmaModel.Bg

noncomputable section

namespace SpinPolynomialHeat

variable {ι : Type*} {n : ℕ}

private def coords : (ι → Amb n) ≃L[ℝ] (ι × Fin n → ℝ) where
  toLinearEquiv :=
    { toFun := fun v i => v i.1 i.2
      invFun := fun z x => WithLp.toLp 2 (fun j => z (x, j))
      left_inv := fun _ => rfl
      right_inv := fun z => by funext ⟨x, j⟩; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  continuous_toFun := continuous_pi fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i.2).comp (continuous_apply i.1)
  continuous_invFun := continuous_pi fun x =>
    (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
      (continuous_pi fun j => continuous_apply (x, j))

private def configCoords (q : Config ι n) : ι × Fin n → ℝ :=
  coords (ambientConfig q)

private theorem continuous_configCoords : Continuous (configCoords (ι := ι) (n := n)) :=
  coords.continuous.comp (continuous_pi fun x =>
    continuous_subtype_val.comp (continuous_apply x))

private theorem configCoords_injective : Function.Injective (configCoords (ι := ι) (n := n)) :=
  fun _ _ h => funext fun x => Subtype.ext (congrFun (coords.injective h) x)

private def configHomeo :
    Config ι n ≃ₜ Set.range (configCoords (ι := ι) (n := n)) :=
  (continuous_configCoords.subtype_mk fun q => ⟨q, rfl⟩).homeoOfEquivCompactToT2
    (f := Equiv.ofInjective _ configCoords_injective)

section RotationFields

variable [Fintype ι] [DecidableEq ι]

private def field (a : ι × RotPlane n) : (ι × Fin n → ℝ) →L[ℝ] (ι × Fin n → ℝ) :=
  coords.conjContinuousAlgEquiv (siteGenerator a.1 (planeGenerator a.2))

private theorem coords_symm_field (a : ι × RotPlane n) (z : ι × Fin n → ℝ) :
    coords.symm (field a z) = siteGenerator a.1 (planeGenerator a.2) (coords.symm z) := by
  rw [field, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply]

private theorem site_inner_add (a : ι × RotPlane n) (v : ι → Amb n) (x : ι) :
    inner ℝ (v x) (siteGenerator a.1 (planeGenerator a.2) v x) +
      inner ℝ (siteGenerator a.1 (planeGenerator a.2) v x) (v x) = 0 := by
  let w : ι → Amb n := Pi.single a.1 (planeGenerator a.2 (v a.1))
  change inner ℝ (v x) (w x) + inner ℝ (w x) (v x) = 0
  by_cases h : x = a.1
  · subst x
    simp [w, planeGenerator, spinGenerator, inner_sub_left, inner_sub_right,
      real_inner_smul_right, real_inner_comm]
    ring
  · simp [w, h]

private theorem field_exp_norm (a : ι × RotPlane n) (t : ℝ) (z : ι × Fin n → ℝ) (x : ι) :
    ‖coords.symm (exp (t • field a) z) x‖ = ‖coords.symm z x‖ := by
  let u (s : ℝ) := exp (s • field a) z
  let w (s : ℝ) := coords.symm (u s)
  have hu (s : ℝ) : HasDerivAt u (field a (u s)) s := by
    have h := (hasDerivAt_exp_smul_const' (field a) s).clm_apply (hasDerivAt_const s z)
    change HasDerivAt u (field a (u s) + exp (s • field a) (0 : ι × Fin n → ℝ)) s at h
    simpa only [map_zero, add_zero] using h
  let projSpin : (ι × Fin n → ℝ) →L[ℝ] Amb n :=
    (proj x).comp coords.symm.toContinuousLinearMap
  have hw (s : ℝ) : HasDerivAt (fun r => w r x)
      (siteGenerator a.1 (planeGenerator a.2) (w s) x) s := by
    have h := projSpin.hasFDerivAt.comp_hasDerivAt s (hu s)
    change HasDerivAt (fun r => w r x) (coords.symm (field a (u s)) x) s at h
    rwa [coords_symm_field] at h
  have hi (s : ℝ) : HasDerivAt (fun r => inner ℝ (w r x) (w r x)) 0 s := by
    simpa only [site_inner_add] using (hw s).inner ℝ (hw s)
  have h := is_const_of_deriv_eq_zero (fun s => (hi s).differentiableAt)
    (fun s => (hi s).deriv) t 0
  have hw0 : w 0 = coords.symm z := by simp [w, u, exp_zero]
  rw [hw0, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

private theorem field_preserves (a : ι × RotPlane n) (t : ℝ) (z : ι × Fin n → ℝ)
    (hz : z ∈ Set.range (configCoords (ι := ι) (n := n))) :
    exp (t • field a) z ∈ Set.range (configCoords (ι := ι) (n := n)) := by
  obtain ⟨q, rfl⟩ := hz
  let v := coords.symm (exp (t • field a) (configCoords q))
  have hv (x : ι) : v x ∈ Metric.sphere (0 : Amb n) 1 := by
    have h := field_exp_norm a t (configCoords q) x
    have hc : coords.symm (configCoords q) = ambientConfig q :=
      coords.symm_apply_apply _
    have hq : ‖ambientConfig q x‖ = 1 := by simp [ambientConfig]
    simpa only [Metric.mem_sphere, dist_zero_right] using (h.trans (by rw [hc, hq]))
  exact ⟨fun x => ⟨v x, hv x⟩, coords.apply_symm_apply _⟩

private theorem coordPoly_linearHeatDeriv (a : ι × RotPlane n)
    (p : MvPolynomial (ι × Fin n) ℝ) :
    coordPoly (linearHeatDeriv (field a) p) = rotDeriv a.1 (planeGenerator a.2) (coordPoly p) := by
  funext v
  have he := PolynomialHeat.hasFDerivAt_eval p (coords v)
  have hv := he.comp v coords.toContinuousLinearMap.hasFDerivAt
  change HasFDerivAt (coordPoly p) (_ ∘L coords.toContinuousLinearMap) v at hv
  change (linearHeatDeriv (field a) p).eval (coords v) =
    fderiv ℝ (coordPoly p) v (siteGenerator a.1 (planeGenerator a.2) v)
  rw [PolynomialHeat.eval_linearHeatDeriv, he.fderiv, hv.fderiv, comp_apply]
  rw [field, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

private theorem coordPoly_generator (p : MvPolynomial (ι × Fin n) ℝ) (v : ι → Amb n) :
    coordPoly (∑ a : ι × RotPlane n, linearHeatDeriv (field a) (linearHeatDeriv (field a) p)) v =
      freeSpinGen (coordPoly p) v := by
  change MvPolynomial.eval (coords v) _ = _
  rw [map_sum]
  change (∑ a : ι × RotPlane n,
    coordPoly (linearHeatDeriv (field a) (linearHeatDeriv (field a) p)) v) = _
  simp only [coordPoly_linearHeatDeriv, freeSpinGen, Fintype.sum_prod_type]

end RotationFields

private theorem norm_compCLM_apply_le {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (e : C(X, Y)) (f : C(Y, ℝ)) :
    ‖ContinuousMap.compCLM ℝ ℝ e f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x =>
    ContinuousMap.norm_coe_le_norm f (e x)

private theorem feller_pullback {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (e : X ≃ₜ Y)
    (P : ℝ≥0 → C(Y, ℝ) →L[ℝ] C(Y, ℝ)) (hP : IsProcessFeller P) :
    IsProcessFeller (fun t => (ContinuousMap.compCLM ℝ ℝ ⟨e, e.continuous⟩).comp
      ((P t).comp (ContinuousMap.compCLM ℝ ℝ ⟨e.symm, e.symm.continuous⟩))) := by
  let pull := ContinuousMap.compCLM ℝ ℝ ⟨e, e.continuous⟩
  let push := ContinuousMap.compCLM ℝ ℝ ⟨e.symm, e.symm.continuous⟩
  have push_pull (f : C(Y, ℝ)) : push (pull f) = f := by
    ext y
    change f (e (e.symm y)) = f y
    rw [e.apply_symm_apply]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · ext f x
    change pull (P 0 (push f)) x = f x
    rw [hP.c0.zero, one_apply_eq_self]
    change f (e.symm (e x)) = f x
    rw [e.symm_apply_apply]
  · intro s t
    apply ContinuousLinearMap.ext
    intro f
    change pull (P (s + t) (push f)) = pull (P s (push (pull (P t (push f)))))
    rw [hP.c0.add, mul_apply_eq_comp, push_pull]
  · intro f
    exact pull.continuous.comp (hP.c0.continuous (push f))
  · intro t
    apply opNorm_le_bound _ zero_le_one
    intro f
    change ‖pull (P t (push f))‖ ≤ 1 * ‖f‖
    have h := (P t).le_of_opNorm_le (hP.contractive t) (push f)
    rw [one_mul] at h ⊢
    exact (norm_compCLM_apply_le _ _).trans (h.trans (norm_compCLM_apply_le _ _))
  · intro t f hf x
    exact hP.positive t (push f) (fun y => hf (e.symm y)) (e x)
  · intro t
    change pull (P t 1) = 1
    rw [hP.constant t]
    rfl

private theorem pull_linearHeatEval (p : MvPolynomial (ι × Fin n) ℝ) :
    ContinuousMap.compCLM ℝ ℝ ⟨configHomeo, configHomeo.continuous⟩
      (linearHeatEval p) = spinPoly p := rfl

private theorem push_spinPoly (p : MvPolynomial (ι × Fin n) ℝ) :
    ContinuousMap.compCLM ℝ ℝ ⟨configHomeo.symm, configHomeo.symm.continuous⟩
      (spinPoly p) = linearHeatEval p := by
  ext y
  rw [← pull_linearHeatEval p]
  change linearHeatEval p (configHomeo (configHomeo.symm y)) = linearHeatEval p y
  rw [Homeomorph.apply_symm_apply]

end SpinPolynomialHeat

open SpinPolynomialHeat in
theorem SpinPolynomialHeat.proof : SpinPolynomialHeat.Stmt := by
  intro ι _ _ n
  let K := Set.range (configCoords (ι := ι) (n := n))
  have hK : IsCompact K := isCompact_range continuous_configCoords
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hHeat : LinearPolynomialHeat.Stmt := LinearPolynomialHeat.proof
  obtain ⟨P, hP, horbit⟩ := hHeat K (field (ι := ι) (n := n)) hK field_preserves
  let e : Config ι n ≃ₜ K := configHomeo
  let pull := ContinuousMap.compCLM ℝ ℝ ⟨e, e.continuous⟩
  let push := ContinuousMap.compCLM ℝ ℝ ⟨e.symm, e.symm.continuous⟩
  refine ⟨fun t => pull.comp ((P t).comp push), feller_pullback e P hP, ?_⟩
  intro p
  obtain ⟨q, hq, hPq, hderiv⟩ := horbit p
  refine ⟨q, hq, ?_, fun t => ⟨(hderiv t).1, _, coordPoly_generator (q t), ?_⟩⟩
  · intro t
    change pull (P t (push (spinPoly p))) = spinPoly (q t)
    rw [show push (spinPoly p) = linearHeatEval p from push_spinPoly p, hPq t]
    exact pull_linearHeatEval (q t)
  · exact pull.hasFDerivAt.comp_hasDerivAt t (hderiv t).2

end

end SigmaModel.Bg
