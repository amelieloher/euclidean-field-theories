module

public import SigmaModel.Proofs.Spin.Output.ScoreBounds
public import SigmaModel.Proofs.Spin.Output.FixedPoleFamily
public import SigmaModel.Proofs.Spin.Output.ChartSmooth
public import SigmaModel.Proofs.Spin.Output.Lifted
public import SigmaModel.Defs.Spin.Harmonic

/-! Fixed-pole predictors for SpinOutputRegular, L5212–L5216. -/

public section

open MeasureTheory Matrix
open scoped Matrix

namespace SigmaModel.SpinOutput

noncomputable section

/-- A fixed-pole predictor represented on the original ambient output coordinates. -/
@[expose] def pinnedPredictor {L r n l : ℕ} [NeZero L] {S : Finset Lattice}
    (D : SpinAuxiliary L r n) (g : StepGrid) (e : Sph n)
    (locate : (spinAux L r).Grp 1 → S)
    (F : Config ((spinAux L r).Grp 0) n → Tensor n l) :
    (S → Amb n) → Tensor n l :=
  fun p =>
    let w := fixedPoleCoords e (spinNoise D.b) locate p
    spinChartPredict (spinCovCoords n D.ops.cov)
      (spinCovCoords n D.ops.cov *ᵥ linearSource n D.ops.avg w)
      (fun z => D.reducedPotential g e (z,w))
      (F ∘ spinChartReadAmbient e (spinNoise D.b) D.σ)

theorem lifted_coords_eq {L r n : ℕ} [NeZero L] {S : Finset Lattice}
    (D : SpinAuxiliary L r n) (q : Config S n) (p : S)
    (locate : (spinAux L r).Grp 1 → S) (h : locate 0 = p) :
    fixedPoleCoords (q p) (spinNoise D.b) locate (Bg.ambientConfig q) =
      fun i => D.coords (q ∘ locate) i.1 i.2 := by
  funext i
  rw [fixedPoleCoords_apply]
  simp [SpinAuxiliary.coords, SpinAuxiliary.pole, h, Bg.ambientConfig]

/-- Subtracting an output-only term does not change a chart prediction. -/
theorem chart_sub_constant {I E : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Matrix I I ℝ) (m : I → ℝ) (W : (I → ℝ) → ℝ) (F : (I → ℝ) → E) (a : ℝ) :
    spinChartPredict P m (fun z => W z - a) F = spinChartPredict P m W F := by
  unfold spinChartPredict spinChartLaw
  rw [integral_tilted, integral_tilted]
  have he (z : I → ℝ) : Real.exp (-(W z - a)) = Real.exp a * Real.exp (-W z) := by
    rw [show -(W z - a) = a + -W z by ring, Real.exp_add]
  simp only [he, integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos a).ne']

theorem pinnedPredictor_eq {L r n l : ℕ} [NeZero L] {S : Finset Lattice}
    (D : SpinAuxiliary L r n) (g : StepGrid) (p : S)
    (locate : (spinAux L r).Grp 1 → S) (h : locate 0 = p)
    (F : Config ((spinAux L r).Grp 0) n → Tensor n l)
    (hex : D.ops.IsExact ((spinAux L r).per 0).step ((spinAux L r).per 1).step D.c₀)
    (q : Config S n) (hg : 0 < spinNoise D.b) (hσ : 0 < D.σ)
    (hpos : ∀ y, 0 < inner ℝ (q p : Amb n) (q y : Amb n))
    (hclip : ∀ y, (spinNoise D.b)⁻¹ * ‖project (q p) (q y)‖ ≤ D.σ ^ 20) :
    pinnedPredictor D g (q p) locate F (Bg.ambientConfig q) = D.predict g F (q ∘ locate) := by
  let V := q ∘ locate
  have he : q p = V 0 := by simp [V, h]
  have hout := outputAt_eq D V he hg hσ (fun y => hpos _) (fun y => hclip _)
  have hw := lifted_coords_eq D q p locate h
  have hm := auxiliary_mean_eq D hex V
  let w := fun i : (spinAux L r).Grp 1 × Fin n => D.coords V i.1 i.2
  have hw' : fixedPoleCoords (q p) (spinNoise D.b) locate (Bg.ambientConfig q) = w := hw
  have hout' : D.outputAt (q p) w = V := hout
  have hW : (fun z => D.reducedPotential g (q p) (z,w)) =
      fun z => D.potential g V z - D.potential g V 0 := by
    funext z
    change D.potential g (D.outputAt (q p) w) z -
      D.potential g (D.outputAt (q p) w) 0 = _
    rw [hout']
  unfold pinnedPredictor
  dsimp only
  rw [hw', linearSource_apply, ← hm, hW, chart_sub_constant]
  change _ = spinChartPredict (spinCovCoords n D.ops.cov) (D.mean V) (D.potential g V)
    (F ∘ spinChartReadAmbient (V 0) (spinNoise D.b) D.σ)
  rw [← he]

theorem pinned_family_estimates {L r n l : ℕ} [NeZero L]
    (D : SpinAuxiliary L r n) (g : StepGrid) (e : Sph n)
    (hC : (spinCovCoords n D.ops.cov).PosDef)
    (hW : ContDiff ℝ (⊤ : ℕ∞) (D.reducedPotential g e))
    {R : ℝ} (hR : 0 < R)
    (hjet : ∀ w : (spinAux L r).Grp 1 × Fin n → ℝ, ‖w‖ ≤ R →
      ∀ z : (spinAux L r).Grp 0 × Fin n → ℝ,
        |D.reducedPotential g e (z,w)| ≤ 1 ∧ ‖fderiv ℝ (D.reducedPotential g e) (z,w)‖ ≤ 1)
    (F : Config ((spinAux L r).Grp 0) n → Tensor n l)
    (hF : StronglyMeasurable (F ∘ spinChartReadAmbient e (spinNoise D.b) D.σ))
    {M : ℝ} (hM : 0 ≤ M) (hFbound : ∀ q, ‖F q‖ ≤ M) :
    let X := spinAux L r
    let J := linearSource n D.ops.avg
    let C := spinCovCoords n D.ops.cov
    let Q := fun w => spinChartPredict C (C *ᵥ J w) (fun z => D.reducedPotential g e (z,w))
      (F ∘ spinChartReadAmbient e (spinNoise D.b) D.σ)
    ContDiffOn ℝ 1 Q (Metric.ball 0 R) ∧ ∀ w ∈ Metric.ball 0 R,
      ‖Q w‖ ≤ M ∧
      ‖fderiv ℝ Q w‖ ≤ 2 * M * spinChartPredict C (C *ᵥ J w)
        (fun z => D.reducedPotential g e (z,w))
        (fun z => 1 + ((1 + R) * (Fintype.card (X.Grp 0 × Fin n) : ℝ) * ‖J‖) * ‖z‖) := by
  intro X J C Q
  let W := fun w : X.Grp 1 × Fin n → ℝ => fun z : X.Grp 0 × Fin n → ℝ =>
    D.reducedPotential g e (z,w)
  refine fixedPole_family_cOne C hC J _ Metric.isOpen_ball W
    (fun w _ => (hW.continuous.comp (continuous_id.prodMk continuous_const)).measurable)
    (fun z => (hW.comp (contDiff_const.prodMk contDiff_id)).contDiffOn.of_le (by simp))
    (A := 1) (B := R) zero_le_one hR.le ?_ _ hF hM ?_
  · intro w hw z
    have hw' : ‖w‖ ≤ R := le_of_lt (by simpa using hw)
    have h := hjet w hw' z
    refine ⟨hw', h.1, ?_⟩
    let L := ContinuousLinearMap.inr ℝ (X.Grp 0 × Fin n → ℝ) (X.Grp 1 × Fin n → ℝ)
    have hA : HasFDerivAt (fun t : X.Grp 1 × Fin n → ℝ => (z,t)) L w := by
      exact (hasFDerivAt_const z w).prodMk (hasFDerivAt_id w)
    have hD := (hW.differentiable (by simp) (z,w)).hasFDerivAt.comp w hA
    change ‖fderiv ℝ (D.reducedPotential g e ∘ Prod.mk z) w‖ ≤ 1
    rw [hD.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_inr_le_one ℝ _ _)).trans h.2
  · intro z
    exact hFbound _

end

end SigmaModel.SpinOutput
