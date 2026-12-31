module

public import SigmaModel.Proofs.Lift.SourceExpansion.StepModel
public import SigmaModel.Proofs.Lift.SourceExpansion.SourceReduction
import SigmaModel.Proofs.Tools.Jet.Conversions

/-!
# The differentiated anchored action remainder (L3892–L3900, L4028–L4035)
-/

public section

open Filter Classical MvPolynomial
open scoped Topology Matrix

namespace SigmaModel.LiftSource

open Bg LiftFlatScore

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

abbrev AmbientStep := (Fine D → Amb n) × (Coarse D → Amb n)

@[expose] def flatDelta (e : Sph n) (U : Fine D → MvPolynomial (stepLabel D) ℝ)
    (p : D.CommonCoords) : ℝ :=
  let v := D.commonRead e p
  let ξ := D.chart.flatCoords e p.1 p.2
  let diff := fun j : D.OutputCoord => p.1 j - ∑ x, D.chart.avg j.1 x * ξ (x, j.2)
  let Kfine := Matrix.of (spinCovCoords n D.fullKinetic)
  D.chart.action v.1 + D.chart.cost v.1 v.2 -
    ((∑ i, ξ i * (Kfine *ᵥ ξ) i) / 2 + (∑ j, diff j ^ 2) / 2) -
    D.strength⁻¹ * ∑ x, D.evalCommon (U x) (p.1, ξ)

theorem stepCoords_eq_actual (e : Sph n) (p : D.CommonCoords)
    (hs : 1 ≤ Real.log D.strength) (hR : sourceRadius D ≤ Real.log D.strength ^ 60)
    (hgR : |spinNoise D.strength| * sourceRadius D ≤ 1 / 64)
    (hp : p ∈ LiftFlat.commonOpen D) :
    stepCoords D e p = Sum.elim (D.chart.flatCoords e p.1 p.2) p.1 := by
  funext i
  cases i with
  | inr i => rfl
  | inl i =>
    change (spinNoise D.strength)⁻¹ • projection e ((stepRead D e p).1 i.1) i.2 = _
    have he := graphRead_eq_commonRead D e p hs hR hgR hp
    change ((spinNoise D.strength)⁻¹ • projection e ((stepRead D e p).1 i.1) : Amb n) i.2 = _
    change stepRead D e p = _ at he
    rw [he, projection_apply]
    rfl

theorem stepActionDelta_eq (e : Sph n) (U : Fine D → MvPolynomial (stepLabel D) ℝ)
    (f : AmbientStep D → ℝ)
    (htrace : ∀ q V, f (ambientConfig q, ambientConfig V) = D.chart.action q + D.chart.cost q V)
    (p : D.CommonCoords)
    (hb : 0 ≤ D.strength)
    (hs : 1 ≤ Real.log D.strength) (hR : sourceRadius D ≤ Real.log D.strength ^ 60)
    (hgR : |spinNoise D.strength| * sourceRadius D ≤ 1 / 64)
    (hp : p ∈ LiftFlat.commonOpen D) :
    f (stepRead D e p) - stepModel D e U p = flatDelta D e U p := by
  unfold stepModel flatDelta
  have he := graphRead_eq_commonRead D e p hs hR hgR hp
  change stepRead D e p = _ at he
  rw [he, htrace,
    stepCoords_eq_actual D e p hs hR hgR hp, stepQuadratic, tensorQuadratic_eval,
    LiftFlat.spinNoise_sq hb]
  rw [sub_add_eq_sub_sub]
  congr 1
  simp [LiftStepData.evalCommon]

theorem stepAction_smooth (e : Sph n) (f : AmbientStep D → ℝ)
    (hf : ContDiff ℝ (⊤ : ENat) f) (p : D.CommonCoords)
    (hq : ∀ x, ContDiffAt ℝ 3 (fun t => (stepRead D e t).1 x) p)
    (hV : ∀ y, ContDiffAt ℝ 3 (fun t => (stepRead D e t).2 y) p) :
    ContDiffAt ℝ 3 (fun t => f (stepRead D e t)) p := by
  have hread : ContDiffAt ℝ 3 (stepRead D e) p :=
    (contDiffAt_pi.mpr hq).prodMk (contDiffAt_pi.mpr hV)
  exact (hf.contDiffAt.of_le (by simp)).comp p hread

theorem stepAction_remainder (e : Sph n) (U : Fine D → MvPolynomial (stepLabel D) ℝ)
    (f : AmbientStep D → ℝ)
    (htrace : ∀ q V, f (ambientConfig q, ambientConfig V) = D.chart.action q + D.chart.cost q V)
    (p : D.CommonCoords) (hp : p ∈ D.commonBox 58)
    (hb : 0 ≤ D.strength)
    (hs : 1 ≤ Real.log D.strength) (hR : sourceRadius D ≤ Real.log D.strength ^ 60)
    (hgR : |spinNoise D.strength| * sourceRadius D ≤ 1 / 64)
    (B : ℝ)
    (hjet : LiftJetLe 5 (D.commonBox 58) B (fun t =>
      flatDelta D e U t - flatDelta D e U (t.1, 0)))
    (hF : ContDiffAt ℝ 3 (fun t => f (stepRead D e t)) p)
    (hFa : ContDiffAt ℝ 3 (fun t => f (stepRead D e t)) (sourceAnchor D p))
    (hM : ContDiffAt ℝ 3 (stepModel D e U) p)
    (hMa : ContDiffAt ℝ 3 (stepModel D e U) (sourceAnchor D p)) :
    LiftFlatScore.JetAt 3 (fun t =>
      (f (stepRead D e t) - stepModel D e U t) -
      (f (stepRead D e (sourceAnchor D t)) - stepModel D e U (sourceAnchor D t))) p B := by
  have hnear := (LiftFlat.commonOpen_isOpen D).mem_nhds
    (LiftFlat.commonBox_subset_open D hs hp)
  have he : (fun t =>
      (f (stepRead D e t) - stepModel D e U t) -
      (f (stepRead D e (sourceAnchor D t)) - stepModel D e U (sourceAnchor D t))) =ᶠ[𝓝 p]
      (fun t => flatDelta D e U t - flatDelta D e U (t.1, 0)) := by
    filter_upwards [hnear] with t ht
    rw [stepActionDelta_eq D e U f htrace t hb hs hR hgR ht,
      stepActionDelta_eq D e U f htrace (sourceAnchor D t) hb hs hR hgR
        (sourceAnchor_open D hs ht), sourceAnchor_apply]
  refine ⟨(hF.sub hM).sub ((hFa.sub hMa).comp p (sourceAnchor D).contDiff.contDiffAt),
    fun j hj => ?_⟩
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hjet.2 j (hj.trans (by decide)) p hp

theorem stepSource_germ (e : Sph n) (α : LiftLabel (Coarse D) n)
    (f : AmbientStep D → ℝ)
    (hf : ContDiff ℝ (⊤ : ENat) f)
    (htrace : ∀ q V, f (ambientConfig q, ambientConfig V) = D.chart.action q + D.chart.cost q V)
    (p : D.CommonCoords) (hp : p ∈ D.commonBox 58)
    (hs : 1 ≤ Real.log D.strength) (hg : spinNoise D.strength ≠ 0)
    (hR : sourceRadius D ≤ Real.log D.strength ^ 60)
    (hgR : |spinNoise D.strength| * sourceRadius D ≤ 1 / 64) :
    (fun t =>
      let V := D.chart.outputAt e t.1
      let z := D.chart.commonFrame e V *ᵥ t.2
      D.uncutSource V α z - D.uncutSource V α 0) =ᶠ[𝓝 p]
      (fun t => fderiv ℝ (fun u => f (stepRead D e u)) t (stepVelocity D e α t) -
        fderiv ℝ (fun u => f (stepRead D e u)) (sourceAnchor D t)
          (stepVelocity D e α (sourceAnchor D t))) := by
  filter_upwards [(LiftFlat.commonOpen_isOpen D).mem_nhds
    (LiftFlat.commonBox_subset_open D hs hp)] with t ht
  have ht' := sourceAnchor_open D hs ht
  obtain ⟨hu, hv⟩ := small_tangent D e t hs hgR ht
  obtain ⟨hu', hv'⟩ := small_tangent D e (sourceAnchor D t) hs hgR ht'
  have h₁ := source_as_derivative D e α t hs hg hR hgR ht hu hv f hf htrace
  have h₂ := source_as_derivative D e α (sourceAnchor D t) hs hg hR hgR ht' hu' hv' f hf htrace
  change D.uncutSource _ α _ = fderiv ℝ _ t (stepVelocity D e α t) at h₁
  change D.uncutSource (D.chart.outputAt e t.1) α
    (D.chart.commonFrame e (D.chart.outputAt e t.1) *ᵥ 0) =
      fderiv ℝ _ (sourceAnchor D t) (stepVelocity D e α (sourceAnchor D t)) at h₂
  rw [Matrix.mulVec_zero] at h₂
  exact congrArg₂ (· - ·) h₁ h₂

end
end SigmaModel.LiftSource
