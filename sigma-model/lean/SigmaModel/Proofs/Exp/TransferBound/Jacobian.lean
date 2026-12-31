module

public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import SigmaModel.Defs.Obs.Tangent
public import SigmaModel.Proofs.Bg.Gauss.Charts.LogDerivative
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The log Jacobian of a held-spin coordinate (L1507–L1514)

The derivative in the integration variable is a fixed-dimensional endomorphism.
Its determinant is one at the identity rotation and its positive-order jets are
uniform on the closed tangent cap.
-/

public section

namespace SigmaModel.DensityTransferBound

open ContinuousLinearMap
open scoped Matrix.Norms.Operator
local notation "PointJet" => LiftFlatScore.JetAt

noncomputable section

variable {n : ℕ}

abbrev End (n : ℕ) := Amb n →L[ℝ] Amb n

/-- Radial part of a field with respect to a pole. -/
@[expose] def radialMap (t : Amb n) : End n := (innerSL ℝ t).smulRight t

/-- Differential of the graph chart in the interior of the tangent ball. -/
@[expose] def graphDifferential (t w : Amb n) : End n :=
  tangL t - (innerSL ℝ w).smulRight ((√(1 - ‖w‖ ^ 2))⁻¹ • t)

/-- Differential of the held-spin chart transport, with the radial coordinate unchanged. -/
@[expose] def holdDifferential (R : End n) (t w : Amb n) : End n :=
  (tangL t).comp (R.comp (graphDifferential t w)) + radialMap t

theorem holdDifferential_one (t w : Amb n) (ht : ‖t‖ = 1) :
    holdDifferential 1 t w = 1 := by
  ext1 v
  have hrad : tangL t t = 0 := by
    change t - inner ℝ t t • t = 0
    simp [ht]
  change tangL t (graphDifferential t w v) + radialMap t v = v
  change tangL t (tangL t v -
    inner ℝ w v • ((√(1 - ‖w‖ ^ 2))⁻¹ • t)) + inner ℝ t v • t = v
  rw [map_sub, map_smul, map_smul, hrad, smul_zero, smul_zero, sub_zero]
  have hP : tangL t (tangL t v) = tangL t v := by
    change v - inner ℝ t v • t - inner ℝ t (v - inner ℝ t v • t) • t = _
    simp only [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, ht, one_pow,
      mul_one, sub_self, zero_smul, sub_zero]
    rfl
  rw [hP]
  change v - inner ℝ t v • t + inner ℝ t v • t = v
  exact sub_add_cancel _ _

/-- The log Jacobian as a function of the inverse rotation and the base chart variables. -/
@[expose] def holdLogJacobian (a : End n × Amb n × Amb n) : ℝ :=
  Real.log |(holdDifferential a.1 a.2.1 a.2.2).det|

theorem holdDifferential_smooth {r : WithTop ℕ∞}
    (a : End n × Amb n × Amb n) (h : ‖a.2.2‖ < 1) :
    ContDiffAt ℝ r (fun a : End n × Amb n × Amb n =>
      holdDifferential a.1 a.2.1 a.2.2) a := by
  have ht : ContDiff ℝ r (radialMap (n := n)) := by
    unfold radialMap
    have h : ContDiff ℝ r (innerSL ℝ : Amb n →L[ℝ] Amb n →L[ℝ] ℝ) :=
      (innerSL ℝ : Amb n →L[ℝ] Amb n →L[ℝ] ℝ).contDiff
    exact h.smulRight contDiff_id
  have hp : ContDiff ℝ r (tangL (n := n)) := by
    change ContDiff ℝ r (fun t : Amb n => ContinuousLinearMap.id ℝ (Amb n) - radialMap t)
    exact contDiff_const.sub ht
  have hnorm : ContDiff ℝ r (fun w : Amb n => ‖w‖ ^ 2) := contDiff_norm_sq ℝ
  have hs : ContDiffAt ℝ r (fun a : End n × Amb n × Amb n =>
      (√(1 - ‖a.2.2‖ ^ 2))⁻¹) a := by
    have hpos : 0 < 1 - ‖a.2.2‖ ^ 2 := by nlinarith [norm_nonneg a.2.2]
    exact ((contDiffAt_const.sub (hnorm.contDiffAt.comp a
      (contDiff_snd.snd.contDiffAt))).sqrt hpos.ne').inv (Real.sqrt_pos.mpr hpos).ne'
  have hrad : ContDiffAt ℝ r (fun a : End n × Amb n × Amb n => radialMap a.2.1) a :=
    ht.contDiffAt.comp a contDiff_snd.fst.contDiffAt
  have hproj : ContDiffAt ℝ r (fun a : End n × Amb n × Amb n => tangL a.2.1) a :=
    hp.contDiffAt.comp a contDiff_snd.fst.contDiffAt
  have hd : ContDiffAt ℝ r (fun a : End n × Amb n × Amb n =>
      graphDifferential a.2.1 a.2.2) a := by
    unfold graphDifferential
    refine hproj.sub ?_
    have hi : ContDiffAt ℝ r (fun a : End n × Amb n × Amb n => innerSL ℝ a.2.2) a :=
      (innerSL ℝ : Amb n →L[ℝ] Amb n →L[ℝ] ℝ).contDiff.contDiffAt.comp a
        contDiff_snd.snd.contDiffAt
    exact hi.smulRight (hs.smul contDiff_snd.fst.contDiffAt)
  unfold holdDifferential
  exact (hproj.clm_comp ((contDiff_fst.contDiffAt (x := a)).clm_comp hd)).add hrad

/-- On the closed half-ball, all derivatives of the log Jacobian at the identity
have one bound depending only on the ambient dimension and derivative order. -/
theorem holdLogJacobian_budget (n r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (t w : Amb n), ‖t‖ = 1 → ‖w‖ ≤ 1 / 2 →
      PointJet r (holdLogJacobian (n := n)) (1, t, w) C := by
  let K : Set (End n × Amb n × Amb n) :=
    {1} ×ˢ (Metric.sphere 0 1 ×ˢ Metric.closedBall 0 (1 / 2))
  have hK : IsCompact K :=
    isCompact_singleton.prod ((isCompact_sphere _ _).prod (isCompact_closedBall _ _))
  have hs (a : End n × Amb n × Amb n) (ha : a ∈ K) :
      ContDiffAt ℝ r (holdLogJacobian (n := n)) a := by
    have ha₁ : a.1 = 1 := ha.1
    have ht : ‖a.2.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using ha.2.1
    have hw : ‖a.2.2‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using ha.2.2
    have hd := holdDifferential_smooth (r := r) a (hw.trans_lt (by norm_num))
    have heq : holdDifferential a.1 a.2.1 a.2.2 = 1 := by
      rw [ha₁, holdDifferential_one _ _ ht]
    have hdet : ContDiffAt ℝ r (fun a : End n × Amb n × Amb n =>
        (holdDifferential a.1 a.2.1 a.2.2).det) a := by
      let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      let T : End n →ₗ[ℝ] (Amb n →ₗ[ℝ] Amb n) :=
        { toFun := ContinuousLinearMap.toLinearMap
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let L : End n →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
        (LinearMap.toMatrix e e).toLinearMap.comp T
      have he : (fun M : End n => M.det) = Matrix.det ∘ L := by
        funext M
        exact (LinearMap.det_toMatrix e M.toLinearMap).symm
      change ContDiffAt ℝ r ((fun M : End n => M.det) ∘ _) a
      rw [he]
      exact ((Bg.ChartEstimates.matrixDetSmooth (ι := Fin n) r).comp
        L.toContinuousLinearMap.contDiff).contDiffAt.comp a hd
    have hpos : 0 < (holdDifferential a.1 a.2.1 a.2.2).det := by
      rw [heq]
      change 0 < (LinearMap.id : Amb n →ₗ[ℝ] Amb n).det
      simp
    have hlog := hdet.log hpos.ne'
    apply hlog.congr_of_eventuallyEq
    have hpos' : ∀ᶠ b in nhds a, 0 < (holdDifferential b.1 b.2.1 b.2.2).det :=
      hdet.continuousAt (Ioi_mem_nhds hpos)
    filter_upwards [hpos'] with b hb
    simp [holdLogJacobian, abs_of_pos hb]
  obtain ⟨C, hC, h⟩ := LiftFlatScore.JetAt.compact hK hs
  exact ⟨C, hC, fun t w ht hw => h (1,t,w) ⟨rfl, by simpa, by simpa using hw⟩⟩

end

end SigmaModel.DensityTransferBound
