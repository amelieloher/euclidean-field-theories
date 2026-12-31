module

public import SigmaModel.Proofs.Lift.Uncut.Extension
public import SigmaModel.Proofs.Pin.SourceDivergence.Germs

/-! PinSourceDivergence, L4436–L4453. Extend each uncut rotation coefficient
smoothly from the open common chart. -/

public section

namespace SigmaModel.PinSourceDivergenceProof

open Bg Filter LiftUncutSmoothProof LiftFlatScore
open scoped RealInnerProductSpace Topology

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L) (e : Sph n)

private theorem spinTriple_smooth (x : Fine D) :
    ContDiff ℝ (⊤ : ENat) (spinTriple D e x) :=
  contDiff_const.prodMk ((ContinuousLinearMap.proj (Sum.inr (D.chart.parent x)) :
    AmbientPair D →L[ℝ] Amb n).contDiff.prodMk
    (ContinuousLinearMap.proj (Sum.inl x) : AmbientPair D →L[ℝ] Amb n).contDiff)

private theorem physical_smooth (u : AmbientPair D) (x : Fine D)
    (h : -1 < inner ℝ (u (Sum.inr (D.chart.parent x))) (e : Amb n)) :
    ContDiffAt ℝ (⊤ : ENat) (fun v => physicalInput (spinTriple D e x v)) u :=
  (physicalInput_smooth _ h).comp u (spinTriple_smooth D e x).contDiffAt

private theorem output_smooth :
    ContDiff ℝ (⊤ : ENat) (ambientOutput D e) := by
  apply contDiff_iff_contDiffAt.mpr
  intro u
  refine contDiffAt_pi.mpr fun i => ?_
  let P : AmbientPair D →L[ℝ] Amb n := ContinuousLinearMap.proj (Sum.inr i.1)
  have h : ContDiffAt ℝ (⊤ : ENat) (fun v => spinProj (e : Amb n) (P v)) u :=
    spinProj_smooth contDiffAt_const P.contDiff.contDiffAt
  exact (EuclideanSpace.proj i.2).contDiff.contDiffAt.comp _
    (h.const_smul (spinNoise D.strength)⁻¹)

private theorem coordinates_smooth (u : AmbientPair D)
    (h : ∀ x : Fine D, -1 < inner ℝ (u (Sum.inr (D.chart.parent x))) (e : Amb n)) :
    ContDiffAt ℝ (⊤ : ENat) (ambientCoords D e) u := by
  refine (output_smooth D e).contDiffAt.prodMk (contDiffAt_pi.mpr fun i => ?_)
  exact (EuclideanSpace.proj i.2).contDiff.contDiffAt.comp _
    ((physical_smooth D e u i.1 (h i.1)).const_smul (spinNoise D.strength)⁻¹)

private theorem column_smooth_at (u : AmbientPair D) (x : LiftLabel (Fine D) n) (j : Fin n)
    (h : -1 < inner ℝ (u (Sum.inr (D.chart.parent x.1))) (e : Amb n))
    (hu : ‖spinProj (e : Amb n) (u (Sum.inr (D.chart.parent x.1)))‖ < 1)
    (hv : ‖physicalInput (spinTriple D e x.1 u)‖ < 1) :
    ContDiffAt ℝ (⊤ : ENat) (ambientColumn D e x j) u := by
  have hpt := (physicalTriple_smooth (spinTriple D e x.1 u) h).comp _
    (spinTriple_smooth D e x.1).contDiffAt
  exact (column_smooth _ (LiftFlatProof.commonPoint_contDiffAt e hu hv) x.2 j).comp u hpt

theorem uncut_smooth_germ (hn : 3 ≤ n) (hr : ChartReady D)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ}
    {Bpoly : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (hl : D.IsLocal φ A F σpoly Bpoly d Cjet)
    (hupper : D.upper = C) (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (x : LiftLabel (Fine D) n) (α : LiftLabel (Coarse D) n) (p : Config (JointSite D) n)
    (hp : LiftCoherentPair D e (p ∘ Sum.inl) (p ∘ Sum.inr)) :
    ∃ G : AmbientPair D → ℝ, ContDiff ℝ (⊤ : ENat) G ∧
      ∀ᶠ v in 𝓝 p, G (ambientConfig v) = D.uncut (v ∘ Sum.inl) (v ∘ Sum.inr) x α := by
  let u := ambientConfig p
  obtain ⟨hu, hv⟩ := coherent_physical_small D e p hr hp
  have hanti (x : Fine D) : -1 < inner ℝ (u (Sum.inr (D.chart.parent x))) (e : Amb n) := by
    rw [real_inner_comm]
    exact lt_trans (by norm_num) (hp.1 _).1
  have h₁ : ∀ᶠ v in 𝓝 u, ∀ x : Fine D,
      -1 < inner ℝ (v (Sum.inr (D.chart.parent x))) (e : Amb n) := by
    apply Filter.eventually_all.mpr
    intro x
    exact continuousAt_const.eventually_lt
      ((continuous_apply _).inner continuous_const).continuousAt (hanti x)
  have h₂ : ∀ᶠ v in 𝓝 u,
      ‖spinProj (e : Amb n) (v (Sum.inr (D.chart.parent x.1)))‖ < 1 := by
    have hs := spinProj_smooth (contDiffAt_const : ContDiffAt ℝ (⊤ : ENat)
      (fun _ : AmbientPair D => (e : Amb n)) u)
      (ContinuousLinearMap.proj (Sum.inr (D.chart.parent x.1))).contDiff.contDiffAt
    exact hs.continuousAt.norm.eventually_lt continuousAt_const
      ((hu (D.chart.parent x.1)).trans_lt (by norm_num))
  have h₃ : ∀ᶠ v in 𝓝 u, ‖physicalInput (spinTriple D e x.1 v)‖ < 1 :=
    (physical_smooth D e u x.1 (hanti x.1)).continuousAt.norm.eventually_lt
      continuousAt_const ((hv x.1).trans_lt (by norm_num))
  have h₄ : ∀ᶠ v in 𝓝 u, ‖ambientOutput D e v‖ < radius D :=
    (output_smooth D e).continuous.continuousAt.norm.eventually_lt continuousAt_const
      (small_norm_lt_radius D hr (output_norm D e p hr hp.1))
  have hnear : ∀ᶠ v in 𝓝 u, ContDiffAt ℝ (⊤ : ENat) (ambientUncut D e x α) v := by
    filter_upwards [h₁,h₂,h₃,h₄] with v ha hb hd hw
    have hvel := velocity_smooth hn φ A F σpoly Bpoly d c C hc hcC Cjet D hr hl hupper
      hspec e α (ambientCoords D e v) hw
    have hcomp := hvel.comp v (coordinates_smooth D e v ha)
    unfold ambientUncut
    exact contDiffAt_const.add (contDiffAt_const.mul
      (ContDiffAt.sum fun j _ => (column_smooth_at D e v x j (ha x.1) hb hd).mul
        (contDiffAt_pi.mp hcomp (x.1,j))))
  obtain ⟨G,hG,hEq⟩ := extend_smooth_germ (f := ambientUncut D e x α) hnear
    (fun v hv => (show ContDiffAt ℝ (⊤ : ENat) (ambientUncut D e x α) v
      from hv).contDiffWithinAt)
  have hready : RawReady D :=
    ⟨hr, raw_cov_posDef D c C hc hcC hupper hspec, raw_polynomial_jets D hn hr hl⟩
  refine ⟨G,hG,?_⟩
  have ht : Tendsto (ambientConfig (n := n) (ι := JointSite D)) (𝓝 p) (𝓝 u) :=
    LocDerivative.ambientConfig_continuous.continuousAt
  exact (hEq.comp_tendsto ht).trans (ambientUncut_eventually D hready e x α p hp)

end

end SigmaModel.PinSourceDivergenceProof
