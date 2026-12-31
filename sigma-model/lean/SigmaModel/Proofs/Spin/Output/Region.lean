module

public import SigmaModel.Proofs.Spin.Output.Pinned
public import SigmaModel.Proofs.Spin.Output.MovingPole
public import SigmaModel.Proofs.Spin.Output.ChartRotation
public import SigmaModel.Proofs.Spin.Output.Pole
public import SigmaModel.Proofs.Spin.Output.OutputScales

/-! Regularity on the open good-output region of SpinOutputRegular, L5212–L5218. -/

public section

open MeasureTheory Matrix
open scoped Matrix

namespace SigmaModel.SpinOutput

noncomputable section

theorem pinned_on_region {L r n l : ℕ} [NeZero L] {S : Finset Lattice}
    (D : SpinAuxiliary L r n) (g : StepGrid) (p : S) (locate : (spinAux L r).Grp 1 → S)
    (hsite : locate 0 = p) (F : Config ((spinAux L r).Grp 0) n → Tensor n l)
    (hex : D.ops.IsExact ((spinAux L r).per 0).step ((spinAux L r).per 1).step D.c₀)
    (hg : 0 < spinNoise D.b) (hσ : 0 < D.σ)
    {R : ℝ} (hR : 0 < R) (hRs : R ≤ D.σ ^ 20)
    (hsmall : spinNoise D.b * (2 * D.σ ^ 20) < 1)
    (q : Config S n) (hq : q ∈ poleRegion p (spinNoise D.b * R / 2)) :
    let w := fixedPoleCoords (q p) (spinNoise D.b) locate (Bg.ambientConfig q)
    ‖w‖ < R ∧
    pinnedPredictor D g (q p) locate F (Bg.ambientConfig q) = D.predict g F (q ∘ locate) := by
  intro w
  have hδ : 0 ≤ spinNoise D.b * R / 2 := by positivity
  have hcl (y : S) : (spinNoise D.b)⁻¹ * ‖project (q p) (q y)‖ ≤ D.σ ^ 20 := by
    have h := (project_le_chord (q p) (q y)).trans (hq y).le
    refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hg.le)).trans ?_
    rw [show (spinNoise D.b)⁻¹ * (spinNoise D.b * R / 2) = R / 2 by
      field_simp]
    linarith
  have hpos (y : S) : 0 < inner ℝ (q p : Amb n) (q y : Amb n) := by
    apply inner_of_short_chord
    have h := mul_le_mul_of_nonneg_left hRs hg.le
    exact (hq y).trans (by linarith)
  refine ⟨?_, pinnedPredictor_eq D g p locate hsite F hex q hg hσ hpos hcl⟩
  have h := fixedPoleCoords_chord_le (q p) hg locate q hδ (fun y => (hq y).le)
  change ‖w‖ ≤ _ at h
  rw [show (spinNoise D.b)⁻¹ * (spinNoise D.b * R / 2) = R / 2 by
    field_simp] at h
  exact h.trans_lt (by linarith)

private theorem derivative_of_pinned {L r n l : ℕ} [NeZero L] {S : Finset Lattice}
    (D : SpinAuxiliary L r n) (g : StepGrid) (p : S) (locate : (spinAux L r).Grp 1 → S)
    (F : Config ((spinAux L r).Grp 0) n → Tensor n l)
    (q : Config S n) (v : S → Amb n) (hg : 0 < spinNoise D.b)
    (Q : ((spinAux L r).Grp 1 × Fin n → ℝ) → Tensor n l)
    (hQ : Q = fun w => spinChartPredict (spinCovCoords n D.ops.cov)
      (spinCovCoords n D.ops.cov *ᵥ linearSource n D.ops.avg w)
      (fun z => D.reducedPotential g (q p) (z,w))
      (F ∘ spinChartReadAmbient (q p) (spinNoise D.b) D.σ))
    (hD : DifferentiableAt ℝ Q
      (fixedPoleCoords (q p) (spinNoise D.b) locate (Bg.ambientConfig q)))
    {B : ℝ} (hB : 0 ≤ B) (hnorm : ‖fderiv ℝ Q
      (fixedPoleCoords (q p) (spinNoise D.b) locate (Bg.ambientConfig q))‖ ≤ B)
    (hv : ‖v‖ ≤ 1) :
    ‖fderiv ℝ (pinnedPredictor D g (q p) locate F) (Bg.ambientConfig q) v‖ ≤
      B * (spinNoise D.b)⁻¹ := by
  let J := fixedPoleCoords (q p) (spinNoise D.b) locate
  have he : pinnedPredictor D g (q p) locate F = Q ∘ J := by rw [hQ]; rfl
  rw [he, (hD.hasFDerivAt.comp _ J.hasFDerivAt).fderiv]
  change ‖fderiv ℝ Q (J (Bg.ambientConfig q)) (J v)‖ ≤ _
  refine ((fderiv ℝ Q (J (Bg.ambientConfig q))).le_opNorm (J v)).trans ?_
  exact mul_le_mul hnorm ((fixedPoleCoords_le (q p) hg locate v).trans
    (by simpa using mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hg.le)))
    (norm_nonneg _) hB

/-- Smooth equivariant continuation on the good region, with a uniform derivative bound
in terms of the fixed-pole score bound. -/
theorem region_prediction_regular {L r n l : ℕ} [NeZero L] {S : Finset Lattice}
    (D : SpinAuxiliary L r n) (g : StepGrid) (p : S) (locate : (spinAux L r).Grp 1 → S)
    (hsite : locate 0 = p) (F : Config ((spinAux L r).Grp 0) n → Tensor n l)
    (hex : D.ops.IsExact ((spinAux L r).per 0).step ((spinAux L r).per 1).step D.c₀)
    (hC : (spinCovCoords n D.ops.cov).PosDef)
    (hg : 0 < spinNoise D.b) (hσ : 0 < D.σ)
    {R : ℝ} (hR : 0 < R) (hRs : R ≤ D.σ ^ 20)
    (hsmall : spinNoise D.b * (2 * D.σ ^ 20) < 1)
    (heq : ∀ (R' : Amb n ≃ₗᵢ[ℝ] Amb n) q,
      D.predict g F (rotConfig R' q) = Bg.tensorRot R' (D.predict g F q))
    (hW : ∀ e : Sph n, ContDiff ℝ (⊤ : ℕ∞) (D.reducedPotential g e))
    (hj : ∀ e : Sph n, ∀ w : (spinAux L r).Grp 1 × Fin n → ℝ, ‖w‖ ≤ R →
      ∀ z : (spinAux L r).Grp 0 × Fin n → ℝ,
        |D.reducedPotential g e (z,w)| ≤ 1 ∧ ‖fderiv ℝ (D.reducedPotential g e) (z,w)‖ ≤ 1)
    (hF : StronglyMeasurable F) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hFbound : ∀ q, ‖F q‖ ≤ M)
    (hscore : ∀ q : Config S n, q ∈ poleRegion p (spinNoise D.b * R / 2) →
      let X := spinAux L r
      let w := fixedPoleCoords (q p) (spinNoise D.b) locate (Bg.ambientConfig q)
      let J := linearSource n D.ops.avg
      let C := spinCovCoords n D.ops.cov
      2 * M * spinChartPredict C (C *ᵥ J w)
        (fun z => D.reducedPotential g (q p) (z,w))
        (fun z => 1 + ((1 + R) * (Fintype.card (X.Grp 0 × Fin n) : ℝ) * ‖J‖) * ‖z‖) ≤ B)
    (e₀ : Sph n) :
    ∃ P : (S → Amb n) → Tensor n l, SpinTensorEquivariant P ∧
      (∀ q : Config S n, P (Bg.ambientConfig q) = D.predict g F (q ∘ locate)) ∧
      (∃ U : Set (S → Amb n), IsOpen U ∧ ContDiffOn ℝ 1 P U ∧
        ∀ q : Config S n, q ∈ poleRegion p (spinNoise D.b * R / 2) → Bg.ambientConfig q ∈ U) ∧
      ∀ q : Config S n, q ∈ poleRegion p (spinNoise D.b * R / 2) →
        ‖P (Bg.ambientConfig q)‖ ≤ M ∧ ∀ y, ∀ v : Amb n,
          ‖v‖ ≤ 1 → inner ℝ (q y : Amb n) v = 0 →
          ‖fderiv ℝ P (Bg.ambientConfig q) (Pi.single y v)‖ ≤
            2 * (B * (spinNoise D.b)⁻¹) + ((Fintype.card (Fin l → Fin n) : ℝ) ^ 2 * l) * M := by
  let V := poleRegion (n := n) p (spinNoise D.b * R / 2)
  have hV := poleRegion_open (n := n) p (spinNoise D.b * R / 2)
  let Q : Config S n → Tensor n l := fun q => D.predict g F (q ∘ locate)
  have hrot (R' : Amb n ≃ₗᵢ[ℝ] Amb n) q : Q (rotConfig R' q) = Bg.tensorRot R' (Q q) :=
    heq R' (q ∘ locate)
  have hfamily (e : Sph n) := pinned_family_estimates D g e hC (hW e) hR (hj e) F
    (hF.comp_measurable (chart_readout_measurable e hg.le hσ hsmall)) hM hFbound
  have hpinned (e : Sph n) :
      ∃ G : (S → Amb n) → Tensor n l,
        (∀ q : Config S n, q ∈ V → q p = e → G (Bg.ambientConfig q) = Q q) ∧
        ∀ q : Config S n, q ∈ V → q p = e → ContDiffAt ℝ 1 G (Bg.ambientConfig q) := by
    refine ⟨pinnedPredictor D g e locate F, ?_, ?_⟩
    · intro q hq he
      rw [← he]
      exact (pinned_on_region D g p locate hsite F hex hg hσ hR hRs hsmall q hq).2
    · intro q hq he
      rw [← he]
      have h := (pinned_on_region D g p locate hsite F hex hg hσ hR hRs hsmall q hq).1
      have hw : fixedPoleCoords (q p) (spinNoise D.b) locate (Bg.ambientConfig q) ∈
          Metric.ball 0 R := by simpa using h
      exact ((hfamily (q p)).1.contDiffAt (Metric.isOpen_ball.mem_nhds hw)).comp _
        (fixedPoleCoords (q p) (spinNoise D.b) locate).contDiff.contDiffAt
  obtain ⟨P, hP, hval, U, hU, hdiff, hmem⟩ :=
    unpin_prediction p e₀ Q hrot V hV (fun R' q hq => poleRegion_rotate R' q hq) hpinned
  refine ⟨P, hP, hval, ⟨U,hU,hdiff,hmem⟩, ?_⟩
  intro q hq
  have hh := pinned_on_region D g p locate hsite F hex hg hσ hR hRs hsmall q hq
  have hw : fixedPoleCoords (q p) (spinNoise D.b) locate (Bg.ambientConfig q) ∈
      Metric.ball 0 R := by simpa using hh.1
  have H := hfamily (q p)
  have hvalq : ‖P (Bg.ambientConfig q)‖ ≤ M := by
    rw [hval]
    change ‖D.predict g F (q ∘ locate)‖ ≤ M
    rw [← hh.2]
    exact (H.2 _ hw).1
  refine ⟨hvalq, fun y v hv ht => ?_⟩
  have hPdiff := (hdiff.contDiffAt (hU.mem_nhds (hmem q hq))).differentiableAt (by norm_num)
  apply site_derivative_le hP q p y hPdiff hvalq _ v hv ht
  intro u hup hu hut
  let G := pinnedPredictor D g (q p) locate F
  have hG := ((H.1.contDiffAt (Metric.isOpen_ball.mem_nhds hw)).comp _
    (fixedPoleCoords (q p) (spinNoise D.b) locate).contDiff.contDiffAt).differentiableAt
      (by norm_num)
  have hcongr := pinned_derivative_congr p q V hV hq P G hPdiff hG
    (fun q' hq' he => by
      rw [hval]
      dsimp only [Q, G]
      rw [← he]
      exact (pinned_on_region D g p locate hsite F hex hg hσ hR hRs hsmall q' hq').2.symm)
    u hup hut
  rw [hcongr]
  exact derivative_of_pinned D g p locate F q u hg _ rfl
    ((H.1.contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt (by norm_num))
    hB ((H.2 _ hw).2.trans (hscore q hq)) hu

end

end SigmaModel.SpinOutput
