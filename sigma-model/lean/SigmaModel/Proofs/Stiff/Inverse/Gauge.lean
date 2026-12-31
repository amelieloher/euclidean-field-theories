module

public import SigmaModel.Proofs.Stiff.Inverse.Centre
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Flow
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# ConditionalInverse: the tangential part of a moving-frame derivative
P2:L2465, P2:L2510 and P2:L2579.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff

noncomputable section

/-- A frame derivative splits into the shortest-transport derivative and a skew
endomorphism of the tangent coordinates. -/
theorem moving_frame_split {g : Grid} {d : ℕ}
    (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X) (v : Variation g d)
    (hE : Stiff.IsFrame (D.pred V) E) {CE r : ℝ} (hv : v.Valid D V E CE r) (x : g.X) :
    ∃ A : Amb d →L[ℝ] Amb d, Bg.SpinSkew A ∧ ‖A‖ ≤ ‖v.frameDot x‖ ∧
      ∀ u, v.frameDot x u =
        -(inner ℝ (deriv (fun t => normalizedExtension (fun V' => D.pred V' x)
          (v.field V t)) 0) (E x u)) • D.pred V x + E x (A u) := by
  obtain ⟨hT, ⟨e, he⟩, horth⟩ := hE x
  let eL : Amb d →L[ℝ] Amb (d+1) := e.toContinuousLinearMap
  let A := eL.adjoint.comp (v.frameDot x)
  have hA (u w : Amb d) : inner ℝ (A u) w = inner ℝ (v.frameDot x u) (eL w) := by
    change inner ℝ (eL.adjoint (v.frameDot x u)) w = _
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  refine ⟨A, ?_, ?_, fun u => ?_⟩
  · intro u w
    rw [hA, real_inner_comm (A w) u, hA, real_inner_comm (eL u) (v.frameDot x w)]
    have h := hv.2.2.1 x u w
    rw [he] at h
    exact eq_neg_of_add_eq_zero_left h
  · have heL : ‖eL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
      simp [eL]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) heL
  · let T : Amb (d+1) := D.pred V x
    let T' : Amb (d+1) := deriv (fun t => normalizedExtension (fun V' => D.pred V' x)
      (v.field V t)) 0
    let K : g.X → Amb (d+1) := D.pred V
    let S : Config g.X (d+1) := fun y => ⟨K y, Metric.mem_sphere.mpr
      (by rw [dist_zero_right]; exact (hE y).1)⟩
    let F := v.frameDot x u - inner ℝ T (v.frameDot x u) • T
    have hF : inner ℝ T F = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      change _ - _ * ‖D.pred V x‖^2 = 0
      rw [hT]
      ring
    let F' : Bg.SpinTangent (S x) :=
      ⟨F, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hF⟩
    have hS : Stiff.IsFrame (fun y => (S y : Amb (d+1))) E := hE
    obtain ⟨a, ha⟩ := frame_surjective_tangent (T := S) (E := E) hS x F'
    change E x a = F at ha
    have heq : A u = a := by
      apply ext_inner_right ℝ
      intro w
      rw [hA, ← e.inner_map_map a w]
      change inner ℝ (v.frameDot x u) (e w) = inner ℝ (e a) (e w)
      rw [← he, ha, inner_sub_left, real_inner_smul_left, horth, mul_zero, sub_zero]
    rw [heq, ha]
    have hc : inner ℝ T (v.frameDot x u) = -inner ℝ T' (E x u) :=
      eq_neg_of_add_eq_zero_left (hv.2.2.2 x u)
    change v.frameDot x u = -inner ℝ T' (E x u) • T + F
    rw [← hc]
    dsimp only [F]
    abel

/-- The centre coordinates compute the inner product with the ambient centre. -/
theorem inner_centreCoord {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (e : g.X → Amb d →L[ℝ] Amb (d+1)) (x : g.X) (u : Amb d) :
    inner ℝ u (D.centreCoord V (fun x => e x) x) =
      inner ℝ (e x u) (D.centres V x : Amb (d+1)) := by
  let B := EuclideanSpace.basisFun (Fin d) ℝ
  have hB (k : Fin d) : B k = WithLp.toLp 2 (Pi.single k 1) := by
    simp [B, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hc (k : Fin d) : (B.repr u) k = u k := by
    rw [OrthonormalBasis.repr_apply_apply, hB]
    simp [PiLp.inner_apply, RCLike.inner_apply]
  conv_rhs => rw [← B.sum_repr u, map_sum, sum_inner]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, real_inner_smul_left, hc, hB]
  change (D.centreCoord V (fun x => e x) x) k * u k = _
  rw [mul_comm]
  rfl

/-- Apply an orthogonal coordinate change at each site. -/
@[expose] def frameCoords {g : Grid} {d : ℕ}
    (R : g.X → Amb d ≃ₗᵢ[ℝ] Amb d) (z : EuclidCoords g.X d) : EuclidCoords g.X d :=
  fun c => R c.1 (euclidSite z c.1) c.2

theorem euclidSite_frameCoords {g : Grid} {d : ℕ}
    (R : g.X → Amb d ≃ₗᵢ[ℝ] Amb d) (z : EuclidCoords g.X d) (x : g.X) :
    euclidSite (frameCoords R z) x = R x (euclidSite z x) :=
  WithLp.toLp_ofLp 2 (R x (euclidSite z x))

/-- Changing the frame on the right is exactly a rotation of the integration variables. -/
theorem potentials_frameCoords {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (e : g.X → Amb d →L[ℝ] Amb (d+1))
    (R : g.X → Amb d ≃ₗᵢ[ℝ] Amb d) (z : EuclidCoords g.X d) (m : ℕ) :
    let eR : Frame d g.X := fun x a => e x (R x a)
    D.W V eR z = D.W V (fun x => e x) (frameCoords R z) ∧
    D.J V eR m z = D.J V (fun x => e x) m (frameCoords R z) := by
  let eR : g.X → Amb d →L[ℝ] Amb (d+1) :=
    fun x => (e x).comp (R x).toContinuousLinearEquiv.toContinuousLinearMap
  have hcut (x : g.X) :
      cutCoord D.trunc D.tests.τ (euclidSite (frameCoords R z) x) =
      R x (cutCoord D.trunc D.tests.τ (euclidSite z x)) := by
    rw [euclidSite_frameCoords, cutCoord, cutCoord, (R x).norm_map, map_smul]
  have hq : D.q V (fun x => eR x) z = D.q V (fun x => e x) (frameCoords R z) := by
    funext x
    unfold ConditionalData.q spinAt
    rw [hcut, (R x).norm_map]
    rfl
  have hv (x : g.X) : D.centreCoord V (fun x => eR x) x =
      (R x).symm (D.centreCoord V (fun x => e x) x) := by
    apply ext_inner_left ℝ
    intro u
    rw [inner_centreCoord, ← (R x).inner_map_map u, LinearIsometryEquiv.apply_symm_apply,
      inner_centreCoord]
    rfl
  have hj (x : g.X) :
      radialChord D.radial (euclidSite z x) (D.centreCoord V (fun x => eR x) x) =
      radialChord D.radial (euclidSite (frameCoords R z) x) (D.centreCoord V (fun x => e x) x) := by
    rw [hv, euclidSite_frameCoords]
    unfold radialChord
    rw [(R x).norm_map, (R x).symm.norm_map, ← (R x).inner_map_map,
      (R x).apply_symm_apply]
  change D.W V (fun x => eR x) z = _ ∧ D.J V (fun x => eR x) m z = _
  constructor
  · unfold ConditionalData.W ConditionalData.quad
    rw [hq]
    have hcut' (x : g.X) :
        cutCoord D.trunc D.tests.τ (R x (euclidSite z x)) =
          R x (cutCoord D.trunc D.tests.τ (euclidSite z x)) := by
      rw [← euclidSite_frameCoords]
      exact hcut x
    simp only [euclidSite_frameCoords, hcut', LinearIsometryEquiv.norm_map]
    rfl
  · unfold ConditionalData.J
    rw [hq]
    simp only [hj]

end

end SigmaModel.ConditionalInverse
