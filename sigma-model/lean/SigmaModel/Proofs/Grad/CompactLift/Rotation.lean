module

public import Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import SigmaModel.Proofs.Grad.CompactLift.Expectation

/-!
The finite-wall expectation does not change under a rotation of the frame at each site, since
the rotation can be absorbed in the coordinates. Its derivative therefore vanishes on the
infinitesimal rotations (target `GradCompactLift.Stmt`, Paper 2, P2:L2465–2497).
-/

public section

namespace SigmaModel.GradCompactLift

open MeasureTheory Set Filter Metric Function SigmaModel.Stiff SigmaModel.Compact
open scoped Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {g : Grid} {d : ℕ}

noncomputable local instance : NormedAddCommGroup (Param g d →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance : NormedSpace ℝ (Param g d →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-! ## Rotating the coordinates -/

/-- The coordinates after rotating the site `x` by `R x`. -/
@[expose] noncomputable def rot (R : g.X → Amb d ≃ₗᵢ[ℝ] Amb d) (z : EuclidCoords g.X d) :
    EuclidCoords g.X d :=
  fun q => R q.1 (euclidSite z q.1) q.2

/-- The frame composed with the rotations. -/
@[expose] noncomputable def turn (R : g.X → Amb d ≃ₗᵢ[ℝ] Amb d)
    (F : g.X → Amb d →L[ℝ] Amb (d + 1)) : g.X → Amb d →L[ℝ] Amb (d + 1) :=
  fun x => (F x).comp (R x).toLinearIsometry.toContinuousLinearMap

theorem site_rot (R : g.X → Amb d ≃ₗᵢ[ℝ] Amb d) (z : EuclidCoords g.X d) (x : g.X) :
    euclidSite (rot R z) x = R x (euclidSite z x) := rfl

theorem sites_rot (R : g.X → Amb d ≃ₗᵢ[ℝ] Amb d) (z : EuclidCoords g.X d) :
    sites (rot R z) = fun x => R x (sites z x) := rfl

theorem cuts_rot (D : ConditionalData g d) (R : g.X → Amb d ≃ₗᵢ[ℝ] Amb d)
    (z : EuclidCoords g.X d) : cuts D (rot R z) = fun x => R x (cuts D z x) := by
  funext x
  simp only [cuts, cutCoord, site_rot, LinearIsometryEquiv.norm_map, map_smul]

/-! ## The parts of the potential -/

theorem qc_turn (D : ConditionalData g d) (R : g.X → Amb d ≃ₗᵢ[ℝ] Amb d)
    (v : g.Y → Amb (d + 1)) (F : g.X → Amb d →L[ℝ] Amb (d + 1)) (c : g.X → Amb d) :
    qc D (v, turn R F) c = qc D (v, F) (fun x => R x (c x)) := by
  funext x
  simp only [qc, turn, LinearIsometryEquiv.norm_map]
  rfl

theorem quad_turn (D : ConditionalData g d) (R : g.X → Amb d ≃ₗᵢ[ℝ] Amb d)
    (F : g.X → Amb d →L[ℝ] Amb (d + 1)) (c : g.X → Amb d) :
    D.quad (fun x => turn R F x) c = D.quad (fun x => F x) (fun x => R x (c x)) := rfl

theorem noiseP_turn (D : ConditionalData g d) (R : g.X → Amb d ≃ₗᵢ[ℝ] Amb d)
    (v : g.Y → Amb (d + 1)) (F : g.X → Amb d →L[ℝ] Amb (d + 1)) (c : g.X → Amb d) :
    noiseP D (v, turn R F) c = noiseP D (v, F) (fun x => R x (c x)) := by
  simp only [noiseP, qc_turn]

theorem zed_turn (D : ConditionalData g d) (R : g.X → Amb d ≃ₗᵢ[ℝ] Amb d)
    (v : g.Y → Amb (d + 1)) (F : g.X → Amb d →L[ℝ] Amb (d + 1)) (c : g.X → Amb d) :
    zed D (v, turn R F) c = zed D (v, F) (fun x => R x (c x)) := by
  simp only [zed, qc_turn]

theorem coreS_turn (D : ConditionalData g d) (R : g.X → Amb d ≃ₗᵢ[ℝ] Amb d)
    (v : g.Y → Amb (d + 1)) (F : g.X → Amb d →L[ℝ] Amb (d + 1)) (c : g.X → Amb d) :
    coreS D (v, turn R F) c = coreS D (v, F) (fun x => R x (c x)) := by
  unfold coreS coreA
  simp only [qc_turn, quad_turn, noiseP_turn, zed_turn, LinearIsometryEquiv.norm_map]

theorem kappaP_turn (D : ConditionalData g d) (R : g.X → Amb d ≃ₗᵢ[ℝ] Amb d)
    (v : g.Y → Amb (d + 1)) (F : g.X → Amb d →L[ℝ] Amb (d + 1)) (x : g.X) :
    kappaP D (v, turn R F) x = (R x).symm (kappaP D (v, F) x) := by
  have key (F : g.X → Amb d →L[ℝ] Amb (d + 1)) :
      kappaP D (v, F) x = ContinuousLinearMap.adjoint (F x)
        (normalizedExtension (fun V => (D.centres V x : Amb (d + 1))) v) := by
    refine PiLp.ext fun k => ?_
    change inner ℝ (F x (EuclideanSpace.single k 1)) _ = _
    rw [← ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_single_left]
    simp
  refine ext_inner_left ℝ fun u => ?_
  rw [key, key, ContinuousLinearMap.adjoint_inner_right,
    ← (R x).inner_map_map u, LinearIsometryEquiv.apply_symm_apply,
    ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem phiM_turn (D : ConditionalData g d) (m : ℕ) (R : g.X → Amb d ≃ₗᵢ[ℝ] Amb d)
    (v : g.Y → Amb (d + 1)) (F : g.X → Amb d →L[ℝ] Amb (d + 1)) (z : EuclidCoords g.X d) :
    phiM D m (v, turn R F) z = phiM D m (v, F) (rot R z) := by
  unfold phiM
  rw [coreS_turn, quad_turn, cuts_rot, sites_rot]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun x _ => congrArg (penH D m) ?_)
  rw [kappaP_turn, site_rot]
  unfold radialChord
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
    ← (R x).inner_map_map ((R x).symm _), LinearIsometryEquiv.apply_symm_apply]

theorem testF_turn (D : ConditionalData g d) (T : Config g.X (d + 1) → ℝ)
    (R : g.X → Amb d ≃ₗᵢ[ℝ] Amb d) (v : g.Y → Amb (d + 1))
    (F : g.X → Amb d →L[ℝ] Amb (d + 1)) (z : EuclidCoords g.X d) :
    testF D T (v, turn R F) (cuts D z) = testF D T (v, F) (cuts D (rot R z)) := by
  simp only [testF, qc_turn, cuts_rot]

/-! ## The change of variables -/

/-- The rotation of the coordinates as a linear isometry of the Euclidean coordinate space. -/
noncomputable def rotE (R : g.X → Amb d ≃ₗᵢ[ℝ] Amb d) :
    EuclideanSpace ℝ (g.X × Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (g.X × Fin d) where
  toFun w := WithLp.toLp 2 (rot R (WithLp.ofLp w))
  map_add' w w' := by
    have h (x : g.X) : euclidSite (WithLp.ofLp (w + w')) x =
        euclidSite (WithLp.ofLp w) x + euclidSite (WithLp.ofLp w') x := rfl
    refine PiLp.ext fun q => ?_
    change R q.1 _ q.2 = R q.1 _ q.2 + R q.1 _ q.2
    rw [h, map_add]
    rfl
  map_smul' c w := by
    have h (x : g.X) : euclidSite (WithLp.ofLp (c • w)) x =
        c • euclidSite (WithLp.ofLp w) x := rfl
    refine PiLp.ext fun q => ?_
    change R q.1 _ q.2 = c * R q.1 _ q.2
    rw [h, map_smul]
    rfl
  norm_map' w := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have key (u : EuclideanSpace ℝ (g.X × Fin d)) :
        ‖u‖ ^ 2 = ∑ x, ‖euclidSite (WithLp.ofLp u) x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [EuclideanSpace.norm_sq_eq]
      rfl
    rw [key, key]
    refine Finset.sum_congr rfl fun x _ => ?_
    change ‖euclidSite (rot R (WithLp.ofLp w)) x‖ ^ 2 = _
    rw [site_rot, LinearIsometryEquiv.norm_map]

theorem measurePreserving_rot (R : g.X → Amb d ≃ₗᵢ[ℝ] Amb d) :
    MeasurePreserving (rot R : EuclidCoords g.X d → EuclidCoords g.X d) volume volume := by
  have h := ((rotE R).toLinearIsometryEquiv rfl).measurePreserving
  exact (PiLp.volume_preserving_ofLp (g.X × Fin d)).comp
    (h.comp (PiLp.volume_preserving_toLp (g.X × Fin d)))

theorem integral_rot (R : g.X → Amb d ≃ₗᵢ[ℝ] Amb d) (f : EuclidCoords g.X d → ℝ) :
    ∫ z, f (rot R z) = ∫ z, f z := by
  have hc : Continuous (rot R : EuclidCoords g.X d → EuclidCoords g.X d) := by
    refine continuous_pi fun q => ?_
    exact (PiLp.continuous_apply 2 _ q.2).comp
      ((R q.1).continuous.comp (siteL q.1).continuous)
  have hinj : Injective (rot R : EuclidCoords g.X d → EuclidCoords g.X d) := by
    intro z z' h
    funext q
    have h1 : R q.1 (euclidSite z q.1) = R q.1 (euclidSite z' q.1) := by
      rw [← site_rot, ← site_rot, h]
    exact congrArg (fun u : Amb d => u q.2) ((R q.1).injective h1)
  exact (measurePreserving_rot R).integral_comp (hc.measurableEmbedding hinj) f

namespace Setup

variable (S : Setup g d)

theorem expect_turn (m : ℕ) (T : Config g.X (d + 1) → ℝ) (R : g.X → Amb d ≃ₗᵢ[ℝ] Amb d)
    (v : g.Y → Amb (d + 1)) (F : g.X → Amb d →L[ℝ] Amb (d + 1)) :
    S.expect m T (v, turn R F) = S.expect m T (v, F) := by
  have h1 : (∫ z, testF S.D T (v, turn R F) (cuts S.D z) *
        Real.exp (-S.D.b * phiM S.D m (v, turn R F) z)) =
      ∫ z, testF S.D T (v, F) (cuts S.D z) * Real.exp (-S.D.b * phiM S.D m (v, F) z) := by
    refine Eq.trans ?_ (integral_rot R _)
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [testF_turn, phiM_turn]
  have h2 : (∫ z, Real.exp (-S.D.b * phiM S.D m (v, turn R F) z)) =
      ∫ z, Real.exp (-S.D.b * phiM S.D m (v, F) z) := by
    refine Eq.trans ?_ (integral_rot R _)
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [phiM_turn]
  unfold expect
  rw [h1, h2]

/-- The derivative of the expectation vanishes on the infinitesimal rotations of the frame. -/
theorem expect_fderiv_skew (m : ℕ) (T : Config g.X (d + 1) → ℝ) (L : Param g d →L[ℝ] ℝ)
    (hL : HasFDerivAt (S.expect m T) L S.p0) (Ω : g.X → Amb d →L[ℝ] Amb d)
    (hΩ : ∀ x u v, inner ℝ (Ω x u) v = -inner ℝ u (Ω x v)) :
    L (0, fun x => (S.F0 x).comp (Ω x)) = 0 := by
  have hexp0 (x : g.X) : NormedSpace.exp ((0 : ℝ) • Ω x) = 1 := by
    have h : (0 : ℝ) • Ω x = 0 := zero_smul ℝ (Ω x)
    rw [h, NormedSpace.exp_zero]
  have hnorm (s : ℝ) (x : g.X) (u : Amb d) : ‖NormedSpace.exp (s • Ω x) u‖ = ‖u‖ := by
    have hd (t : ℝ) : HasDerivAt (fun t : ℝ => ‖NormedSpace.exp (t • Ω x) u‖ ^ 2) 0 t := by
      have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Ω x) t).clm_apply (hasDerivAt_const t u)
      have h2 := h1.norm_sq
      refine h2.congr_deriv ?_
      set w := NormedSpace.exp (t • Ω x) u with hw
      have h3 : inner ℝ w (Ω x w) = 0 := by
        have h4 := hΩ x w w
        rw [real_inner_comm] at h4
        linarith
      rw [map_zero, add_zero]
      change 2 * inner ℝ w (Ω x w) = 0
      rw [h3, mul_zero]
    have h5 := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) s 0
    rw [hexp0] at h5
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h5
  set R : ℝ → g.X → Amb d ≃ₗᵢ[ℝ] Amb d := fun s x =>
    LinearIsometry.toLinearIsometryEquiv
      ⟨(NormedSpace.exp (s • Ω x)).toLinearMap, hnorm s x⟩ rfl with hR
  set p : ℝ → Param g d := fun s => (S.v0, turn (R s) S.F0) with hp
  have hp0 : p 0 = S.p0 := by
    refine Prod.ext rfl (funext fun x => ContinuousLinearMap.ext fun u => ?_)
    change S.F0 x (NormedSpace.exp ((0 : ℝ) • Ω x) u) = S.F0 x u
    rw [hexp0]
    rfl
  have hd : HasDerivAt p (0, fun x => (S.F0 x).comp (Ω x)) 0 := by
    refine (hasDerivAt_const (0 : ℝ) S.v0).prodMk (hasDerivAt_pi.mpr fun x => ?_)
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (Ω x) (0 : ℝ)
    rw [hexp0, one_mul] at h1
    have h2 := (ContinuousLinearMap.compL ℝ (Amb d) (Amb d) (Amb (d + 1))
      (S.F0 x)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    exact h2
  have h1 : HasDerivAt (fun s => S.expect m T (p s)) (L (0, fun x => (S.F0 x).comp (Ω x)))
      0 := by
    rw [← hp0] at hL
    exact hL.comp_hasDerivAt (0 : ℝ) hd
  have h2 : (fun s => S.expect m T (p s)) = fun _ => S.expect m T S.p0 :=
    funext fun s => S.expect_turn m T (R s) S.v0 S.F0
  rw [h2] at h1
  exact h1.unique (hasDerivAt_const _ _)

end Setup

end SigmaModel.GradCompactLift
