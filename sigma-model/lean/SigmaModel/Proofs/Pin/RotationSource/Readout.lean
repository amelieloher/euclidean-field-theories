module

public import SigmaModel.Proofs.Lift.SourceExpansion.InverseChartJets
public import SigmaModel.Proofs.Lift.Uncut.PhysicalCoordinates
public import SigmaModel.Defs.Pin.History

/-! Smooth local multipliers for the moving common frame in
`PinRotationSourceAffine` (L4413–L4423). -/

@[expose] public section

namespace SigmaModel.PinRotationSource

open Bg LiftFlatProof ContinuousLinearMap
open scoped RealInnerProductSpace Matrix

noncomputable section

variable {n : ℕ}

/-- The graph point is smooth jointly in its pole and tangent argument as long as
the projected argument is inside the unit ball. -/
theorem graphPoint_smooth {p : Amb n × Amb n} (hp : ‖spinProj p.1 p.2‖ < 1) :
    ContDiffAt ℝ (⊤ : ENat) (fun x : Amb n × Amb n => graphPoint x.1 x.2) p := by
  have hproj : ContDiff ℝ (⊤ : ENat) (fun x : Amb n × Amb n => spinProj x.1 x.2) :=
    contDiff_snd.sub ((((innerSL ℝ).contDiff.comp contDiff_fst).clm_apply contDiff_snd).smul
      contDiff_fst)
  have hrad : ContDiff ℝ (⊤ : ENat)
      (fun x : Amb n × Amb n => 1 - ‖spinProj x.1 x.2‖ ^ 2) := by
    simp only [← real_inner_self_eq_norm_sq]
    exact contDiff_const.sub (((innerSL ℝ).contDiff.comp hproj).clm_apply hproj)
  have hp' : 1 - ‖spinProj p.1 p.2‖ ^ 2 ≠ 0 := by
    have := norm_nonneg (spinProj p.1 p.2)
    nlinarith
  exact ((hrad.contDiffAt.sqrt hp').smul contDiffAt_fst).add hproj.contDiffAt

/-- The unscaled graph point is a unit spin in the positive hemisphere. -/
theorem graphPoint_unit_pos (e : Sph n) {u : Amb n} (hu : ‖u‖ < 1) :
    ‖graphPoint e u‖ = 1 ∧ 0 < inner ℝ (e : Amb n) (graphPoint e u) := by
  have hv := (projection_norm e u).trans_lt hu
  refine ⟨Bg.ZonalWeighted.graph_norm e (Bg.ZonalWeighted.height_proj e u) hv.le, ?_⟩
  change Bg.ZonalWeighted.height e (graphPoint e u) > 0
  rw [graphPoint, Bg.ZonalWeighted.height_add, Bg.ZonalWeighted.height_smul,
    Bg.ZonalWeighted.height_self, Bg.ZonalWeighted.height_proj, mul_one, add_zero]
  exact Real.sqrt_pos.mpr (by nlinarith [norm_nonneg (spinProj (e : Amb n) u)])

/-- The unscaled common input coordinate, in ambient coordinates. -/
def inverseRead (p : Amb n × (Amb n × Amb n)) : Amb n :=
  spinProj p.1 (shortestRotation p.2.1 p.1 p.2.2)

theorem inverseRead_smooth (p : Amb n × (Amb n × Amb n))
    (hp : -1 < inner ℝ p.2.1 p.1) :
    ContDiffAt ℝ (⊤ : ENat) inverseRead p := by
  have hR := LiftUncutSmoothProof.rotation_smooth_at contDiffAt_snd.fst contDiffAt_fst hp
  exact LiftUncutSmoothProof.spinProj_smooth contDiffAt_fst (hR.clm_apply contDiffAt_snd.snd)

/-- Identification with the input part of the inverse differential at noise one. -/
theorem inverseRead_deriv (e : Sph n) (q v : Amb n × Amb n)
    (hq : -1 < inner ℝ q.1 (e : Amb n)) :
    fderiv ℝ inverseRead (e, q) (0, v) =
      (↑(Tools.jointGraphInverseDifferential e 1 q v).2 : Amb n) := by
  let J : (Amb n × Amb n) →L[ℝ] Amb n × (Amb n × Amb n) := inr ℝ _ _
  let K : (SpinTangent e × SpinTangent e) →L[ℝ] Amb n :=
    (SpinTangent e).subtypeL.comp (snd ℝ _ _)
  have h₁ := (inverseRead_smooth (e, q) hq).differentiableAt (by simp)
  have ha : HasFDerivAt (fun z : Amb n × Amb n => ((e : Amb n), z)) J q :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have h₂ := h₁.hasFDerivAt.comp q ha
  have h₃ := K.hasFDerivAt.comp q (Tools.hasFDerivAt_jointGraphInverse e 1 q hq)
  have he : inverseRead ∘ Prod.mk (e : Amb n) = K ∘ Tools.jointGraphInverse e 1 := by
    funext z
    simp [inverseRead, K, Tools.jointGraphInverse, SpinOutput.project_coe]
  rw [he] at h₂
  exact DFunLike.congr_fun (h₂.unique h₃) v

/-- The two local contributions to the scaled input velocity. -/
def inputMultiplier (τ : RotPlane n) (j : Fin n) (parent : Bool)
    (p : Amb n × (Amb n × Amb n)) : ℝ :=
  let V := graphPoint p.1 p.2.1
  let q := commonPoint p
  (fderiv ℝ inverseRead (p.1, V, q)
    (0, if parent then (planeGenerator τ V, 0) else (0, planeGenerator τ q))) j

/-- The local contribution to the scaled output velocity. -/
def outputMultiplier (τ : RotPlane n) (j : Fin n)
    (p : Amb n × (Amb n × Amb n)) : ℝ :=
  spinProj p.1 (planeGenerator τ (graphPoint p.1 p.2.1)) j

/-- Smoothness of the moving-parent velocity multipliers on the small open graph chart. -/
theorem inputMultiplier_smooth (e : Sph n) {u v : Amb n} (hu : ‖u‖ < 1)
    (hv : ‖v‖ < 1) (τ : RotPlane n) (j : Fin n) (parent : Bool) :
    ContDiffAt ℝ (⊤ : ENat) (inputMultiplier τ j parent) (e,u,v) := by
  let p : Amb n × (Amb n × Amb n) := (e,u,v)
  have hV : ContDiffAt ℝ (⊤ : ENat)
      (fun t : Amb n × (Amb n × Amb n) => graphPoint t.1 t.2.1) p :=
    ContDiffAt.comp (f := fun t : Amb n × (Amb n × Amb n) => (t.1, t.2.1))
      (g := fun z : Amb n × Amb n => graphPoint z.1 z.2) p
      (graphPoint_smooth (p := ((e : Amb n), u)) ((projection_norm e u).trans_lt hu))
      (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  have hq := commonPoint_contDiffAt e hu hv
  have hI : ContDiffAt ℝ (⊤ : ENat)
      (fun t : Amb n × (Amb n × Amb n) => (t.1, graphPoint t.1 t.2.1, commonPoint t)) p :=
    contDiffAt_fst.prodMk (hV.prodMk hq)
  have hD := (inverseRead_smooth (e, graphPoint e u, commonPoint p)
    (by rw [real_inner_comm]; linarith [(graphPoint_unit_pos e hu).2])).fderiv_right
      (by simp : ((⊤ : ENat) : WithTop ENat) + 1 ≤ ((⊤ : ENat) : WithTop ENat))
  have hD' := hD.comp p hI
  have hvel : ContDiffAt ℝ (⊤ : ENat)
      (fun t : Amb n × (Amb n × Amb n) =>
        ((0 : Amb n), if parent then (planeGenerator τ (graphPoint t.1 t.2.1), (0 : Amb n))
          else ((0 : Amb n), planeGenerator τ (commonPoint t)))) p := by
    cases parent
    · exact contDiffAt_const.prodMk
        (contDiffAt_const.prodMk ((planeGenerator τ).contDiff.contDiffAt.comp p hq))
    · exact contDiffAt_const.prodMk
        (((planeGenerator τ).contDiff.contDiffAt.comp p hV).prodMk contDiffAt_const)
  exact (EuclideanSpace.proj j).contDiff.contDiffAt.comp p (hD'.clm_apply hvel)

theorem outputMultiplier_smooth (e : Sph n) {u v : Amb n} (hu : ‖u‖ < 1)
    (τ : RotPlane n) (j : Fin n) :
    ContDiffAt ℝ (⊤ : ENat) (outputMultiplier τ j) (e,u,v) := by
  let p : Amb n × (Amb n × Amb n) := (e,u,v)
  have hV : ContDiffAt ℝ (⊤ : ENat)
      (fun t : Amb n × (Amb n × Amb n) => graphPoint t.1 t.2.1) p :=
    ContDiffAt.comp (f := fun t : Amb n × (Amb n × Amb n) => (t.1, t.2.1))
      (g := fun z : Amb n × Amb n => graphPoint z.1 z.2) p
      (graphPoint_smooth (p := ((e : Amb n), u)) ((projection_norm e u).trans_lt hu))
      (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  exact (EuclideanSpace.proj j).contDiff.contDiffAt.comp p
    (LiftUncutSmoothProof.spinProj_smooth contDiffAt_fst
      ((planeGenerator τ).contDiff.contDiffAt.comp p hV))

/-- The vertical projection of one plane at the outgoing spin. -/
def verticalMultiplier (τ ρ : RotPlane n) (p : Amb n × (Amb n × Amb n)) : ℝ :=
  FormCalc.verticalPart (graphPoint p.1 p.2.1) (spinMatrix (planeGenerator τ)) ρ.1.2 ρ.1.1

theorem verticalMultiplier_smooth (e : Sph n) {u v : Amb n} (hu : ‖u‖ < 1)
    (τ ρ : RotPlane n) :
    ContDiffAt ℝ (⊤ : ENat) (verticalMultiplier τ ρ) (e,u,v) := by
  let p : Amb n × (Amb n × Amb n) := (e,u,v)
  let V := fun t : Amb n × (Amb n × Amb n) => graphPoint t.1 t.2.1
  have hV : ContDiffAt ℝ (⊤ : ENat) V p :=
    ContDiffAt.comp (f := fun t : Amb n × (Amb n × Amb n) => (t.1, t.2.1))
      (g := fun z : Amb n × Amb n => graphPoint z.1 z.2) p
      (graphPoint_smooth (p := ((e : Amb n), u)) ((projection_norm e u).trans_lt hu))
      (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  have hcoord (k : Fin n) : ContDiffAt ℝ (⊤ : ENat) (fun t => V t k) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp p hV
  have hmul (k : Fin n) : ContDiffAt ℝ (⊤ : ENat)
      (fun t => (spinMatrix (planeGenerator τ) *ᵥ V t) k) p := by
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiffAt.sum fun i _ => contDiffAt_const.mul (hcoord i)
  change ContDiffAt ℝ (⊤ : ENat) (fun t => FormCalc.verticalPart (V t)
    (spinMatrix (planeGenerator τ)) ρ.1.2 ρ.1.1) p
  simp only [FormCalc.verticalPart, FormCalc.horizontalPart, Matrix.sub_apply,
    Matrix.vecMulVec_apply]
  exact contDiffAt_const.sub (((hmul _).mul (hcoord _)).sub ((hcoord _).mul (hmul _)))

/-- Uniform two-jet bounds for a finite family of local multipliers. -/
theorem multiplier_jets {T : Type*} [Fintype T]
    (f : T → (Amb n × (Amb n × Amb n)) → ℝ)
    (hf : ∀ (e : Sph n) (u v : Amb n), ‖u‖ < 1 → ‖v‖ < 1 →
      ∀ t, ContDiffAt ℝ (⊤ : ENat) (f t) (e,u,v)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (e : Sph n) (u v : Amb n),
      ‖u‖ ≤ 1/2 → ‖v‖ ≤ 1/2 → ∀ t, LiftFlatScore.JetAt 2 (f t) (e,u,v) M := by
  classical
  let S := Metric.sphere (0 : Amb n) 1 ×ˢ
    (Metric.closedBall (0 : Amb n) (1/2) ×ˢ Metric.closedBall (0 : Amb n) (1/2))
  have hS : IsCompact S := (isCompact_sphere _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hs (t : T) : ∀ p ∈ S, ContDiffAt ℝ 2 (f t) p := by
    intro p hp
    have hu : ‖p.2.1‖ ≤ 1/2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2.1
    have hv : ‖p.2.2‖ ≤ 1/2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2.2
    exact (hf ⟨p.1, hp.1⟩ p.2.1 p.2.2 (hu.trans_lt (by norm_num))
      (hv.trans_lt (by norm_num)) t).of_le (by simp)
  choose M hM hj using fun t => LiftFlatScore.JetAt.compact hS (hs t)
  refine ⟨1 + ∑ t, M t, le_add_of_nonneg_right
    (Finset.sum_nonneg fun t _ => by linarith [hM t]), ?_⟩
  intro e u v hu hv t
  have hp : ((e : Amb n),u,v) ∈ S :=
    ⟨e.property, by simpa [Metric.mem_closedBall, dist_zero_right] using hu,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hv⟩
  exact (hj t _ hp).mono ((Finset.single_le_sum
    (fun t _ => zero_le_one.trans (hM t)) (Finset.mem_univ t)).trans
      (le_add_of_nonneg_left zero_le_one))

end

end SigmaModel.PinRotationSource
