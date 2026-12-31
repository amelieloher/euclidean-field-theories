module

public import SigmaModel.Proofs.Mob.Residual.Estimate
public import SigmaModel.Proofs.Mob.Matrix.Proof
public import SigmaModel.Proofs.Model.Literal.MeanSpinNonzero

/-!
# MobResidual
Proposition p.mob.residual (L5355–L5361; proof L5363–L5379).
The square identity, conditional Gram and pairing bounds give a common exterior majorant
for all rotations and finite or infinite radii.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace SigmaModel

open MobResidualProof

private theorem residual_envelope_norm {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {p C δ : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (M X Z : Ω → ℝ)
    (hM : eLpNorm M (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * δ))
    (hX : eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal δ)
    (hZ : eLpNorm Z (ENNReal.ofReal p) μ ≤ ENNReal.ofReal δ) :
    eLpNorm (fun q => M q + 8 * X q + 4 * Z q) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((C + 12) * δ) := by
  change eLpNorm (M + (8 : ℝ) • X + (4 : ℝ) • Z) (ENNReal.ofReal p) μ ≤ _
  have hp' : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  refine (eLpNorm_add_le hp').trans ?_
  refine (add_le_add (eLpNorm_add_le (μ := μ) (f := M) (g := (8 : ℝ) • X) hp')
    (le_refl (eLpNorm ((4 : ℝ) • Z) (ENNReal.ofReal p) μ))).trans ?_
  rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.enorm_of_nonneg (by norm_num : 0 ≤ (8 : ℝ)),
    Real.enorm_of_nonneg (by norm_num : 0 ≤ (4 : ℝ))]
  calc
    _ ≤ ENNReal.ofReal (C * δ) + ENNReal.ofReal 8 * ENNReal.ofReal δ +
        ENNReal.ofReal 4 * ENNReal.ofReal δ := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (8 : ℝ)),
        ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

private theorem residual_from_matrix (hmatrix : MobMatrix.Stmt) : MobResidual.Stmt := by
  intro n hn
  obtain ⟨C, hC, hmat⟩ := hmatrix n hn
  refine ⟨C + 12, by positivity, ?_⟩
  intro R L _ _ hR j hfit ρ c β B a h₀ p δ hβ hB hh₀ hp hδ hdir htrace
  obtain ⟨M, hMm, hMext, hMnorm, hM⟩ :=
    hmat R L hR j hfit ρ c β B a h₀ p δ hβ hB hh₀ hp hδ hdir htrace
  let s := L ^ j
  let Q := square a s
  let t := B j / β
  let y := mobDirection (n := n) (L := L) ρ c B j
  let μ := torusLaw β R R n
  obtain ⟨hy, heq, h1, h2⟩ := hdir
  have hs : 0 < s := pow_pos (NeZero.pos L) _
  have hQ : Q.Nonempty := by
    apply Finset.card_pos.mp
    rw [(SquareGeometry.proof R s a (by omega)).1]
    positivity
  let f : Config (Site R R) n → ℝ := fun η =>
    ‖y (ambient (mobCellSpins a η)) - mobRightDir a s η‖
  let g : Config (Site R R) n → ℝ := fun η =>
    ‖mobGram t y (mobCellSpins a η) - mobProjection (mobRightDir a s η)‖
  obtain ⟨hf, hg⟩ := measurable_errors a t y hy
  have hfLp : eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal δ := by
    dsimp only [f]
    rw [eLpNorm_norm _ hf.aestronglyMeasurable]
    exact h1
  have hgLp : eLpNorm g (ENNReal.ofReal p) μ ≤ ENNReal.ofReal δ := by
    dsimp only [g]
    rw [eLpNorm_norm _ hg.aestronglyMeasurable]
    exact h2
  let X := fun η => ∫ q, f (glue Q q η) ∂condLaw β Q η
  let Z := fun η => ∫ q, g (glue Q q η) ∂condLaw β Q η
  obtain ⟨hXm, hXext, hXnorm, hX₀, _⟩ := conditional_average (R := R)
    (show 0 < n by omega) β Q (show 1 ≤ p by linarith) hδ f hf.norm
    (fun _ => norm_nonneg _) hfLp
  obtain ⟨hZm, hZext, hZnorm, hZ₀, _⟩ := conditional_average (R := R)
    (show 0 < n by omega) β Q (show 1 ≤ p by linarith) hδ g hg.norm
    (fun _ => norm_nonneg _) hgLp
  let E : Config (Site R R) n → ℝ := fun η => M η + 8 * X η + 4 * Z η
  refine ⟨E, (hMm.add (measurable_const.mul hXm)).add (measurable_const.mul hZm),
    ?_, residual_envelope_norm μ (by linarith) hC hδ M X Z hMnorm hXnorm hZnorm, ?_⟩
  · intro η η' hη
    simp only [E, X, Z, hMext η η' hη, hXext η η' hη, hZext η η' hη]
  have hright : (square (a + ((s : ZMod R), 0)) s).Nonempty := by
    apply Finset.card_pos.mp
    rw [(SquareGeometry.proof R s _ (by omega)).1]
    positivity
  have hunit := MeanSpinNonzero.proof n (by omega) β R _ hright
  filter_upwards [hM, hunit] with η hMη hunitη
  have hM₀ := hMη.1
  have hXη : 0 ≤ X η := hX₀ η
  have hZη : 0 ≤ Z η := hZ₀ η
  refine ⟨by dsimp [E]; positivity, ?_⟩
  intro A hA hnorm h hh
  let w := h.elim 0 (fun r => β / r ^ 2)
  have hw : 0 ≤ w := by
    cases h with
    | none => exact le_rfl
    | some r => exact div_nonneg hβ.le (sq_nonneg _)
  have hww : w ≤ β / h₀ ^ 2 := by
    cases h with
    | none => exact div_nonneg hβ.le (sq_nonneg _)
    | some r =>
      have hr := hh r rfl
      change β / r ^ 2 ≤ β / h₀ ^ 2
      exact div_le_div_of_nonneg_left hβ.le (sq_pos_of_pos hh₀) (by nlinarith)
  have hmat' := hMη.2 w hw hww A hA
  have hc : squareCost β η a s w A / t -
      ‖Matrix.toEuclideanLin A (mobRightDir a s η)‖ ^ 2 ≤ M η :=
    (le_abs_self _).trans (hmat'.trans (mul_le_of_le_one_right hM₀ hnorm))
  have hid := trial_identity (L := L) (show 0 < n by omega) ρ c β hβ B j hB a
    (by omega) hQ hy heq η A hA h (fun r hr => hh₀.trans_le (hh r hr))
  have ⟨hl, hu⟩ := conditional_trial_bounds (L := L) (show 0 < n by omega)
    ρ c β B j a hfit hy η hunitη.2 A hA hnorm
  change _ / (t * Q.card) ≤ E η
  rw [hid]
  dsimp only [E]
  change rotCost (condLaw β Q η) w A / t - _ + _ ≤ _
  change rotCost (condLaw β Q η) w A / t -
    ‖Matrix.toEuclideanLin A (mobRightDir a s η)‖ ^ 2 ≤ M η at hc
  change ‖Matrix.toEuclideanLin A (mobRightDir a s η)‖ ^ 2 - 4 * X η ≤ _ at hl
  change _ ≤ ‖Matrix.toEuclideanLin A (mobRightDir a s η)‖ ^ 2 + 4 * Z η at hu
  linarith only [hc, hl, hu]

theorem MobResidual.proof : MobResidual.Stmt :=
  residual_from_matrix MobMatrix.proof

end SigmaModel
