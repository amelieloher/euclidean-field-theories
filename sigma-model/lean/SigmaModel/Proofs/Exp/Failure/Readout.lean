module

public import SigmaModel.Statements.Exp.Prediction
public import SigmaModel.Statements.Exp.Weights

/-!
# Local readout for FailureBound (L1583–L1585)

The Gaussian mean is fixed when the noise varies. Each sampled spin reads only the
noise at that site, and its dependence on the noise is measurable.
-/

public section

open MeasureTheory

namespace SigmaModel.ExpFailure

noncomputable section

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable (X : StepOn 𝕜 n G G') (B : Finset G') (μ : Finset (Mark G G'))
variable (V : Config G' n) (η : Config (X.fixed B μ) n)

/-- The tangent noise at one free site. -/
@[expose] def fluctuation (Z : X.free B μ × Fin n → ℝ) (x : X.free B μ) : Amb n :=
  tang (X.parent V x : Amb n) (WithLp.toLp 2 fun i => Z (x, i))

/-- Altering noise away from a site leaves its sampled spin fixed. -/
theorem sample_eq_at {Z Z' : X.free B μ × Fin n → ℝ} (x : G)
    (h : ∀ hx : x ∈ X.free B μ, fluctuation X B μ V Z ⟨x, hx⟩ =
      fluctuation X B μ V Z' ⟨x, hx⟩) :
    X.sample B μ V η Z x = X.sample B μ V η Z' x := by
  classical
  by_cases hx : x ∈ X.free B μ
  · simp only [StepOn.sample, hx, dite_true, tangentSample]
    rw [show tang (X.parent V (⟨x, hx⟩ : X.free B μ) : Amb n)
        (WithLp.toLp 2 fun i => Z (⟨x, hx⟩, i)) =
        tang (X.parent V (⟨x, hx⟩ : X.free B μ) : Amb n)
          (WithLp.toLp 2 fun i => Z' (⟨x, hx⟩, i)) from h hx]
  · simp [StepOn.sample, hx]

private theorem chart_measurable (T : Sph n) : Measurable fun z => (chartSpin T z : Amb n) := by
  classical
  have ht : Continuous (tang (T : Amb n)) := by
    change Continuous (tangL (T : Amb n))
    exact (tangL _).continuous
  have hs : MeasurableSet {z | ‖tang (T : Amb n) z‖ ≤ 1} :=
    measurableSet_le ht.norm.measurable measurable_const
  have hf : Measurable fun z =>
      √(1 - ‖tang (T : Amb n) z‖ ^ 2) • (T : Amb n) + tang (T : Amb n) z :=
    ((measurable_const.sub (ht.norm.measurable.pow_const 2)).sqrt.smul measurable_const).add
      ht.measurable
  have he : (fun z => (chartSpin T z : Amb n)) =
      {z | ‖tang (T : Amb n) z‖ ≤ 1}.piecewise
        (fun z => √(1 - ‖tang (T : Amb n) z‖ ^ 2) • (T : Amb n) + tang (T : Amb n) z)
        (fun _ => -(T : Amb n)) := by
    funext z
    by_cases h : ‖tang (T : Amb n) z‖ ≤ 1 <;> simp [chartSpin, Set.piecewise, h]
  rw [he]
  exact hf.piecewise hs measurable_const

omit [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G'] in
private theorem site_coords_measurable {E : Type} (x : E) :
    Measurable fun Z : E × Fin n → ℝ => (WithLp.toLp 2 fun i => Z (x, i) : Amb n) :=
  (WithLp.measurable_toLp _ _).comp (Measurable.of_eval fun _ => measurable_pi_apply _)

private theorem sample_measurable_at (x : G) :
    Measurable fun Z => (X.sample B μ V η Z x : Amb n) := by
  classical
  by_cases hx : x ∈ X.free B μ
  · simp only [StepOn.sample, hx, dite_true, tangentSample]
    have ht : Measurable fun Z : X.free B μ × Fin n → ℝ => tang (X.parent V x : Amb n)
        (WithLp.toLp 2 fun i => Z (⟨x, hx⟩, i)) :=
      (tangL (X.parent V x : Amb n)).continuous.measurable.comp
        (site_coords_measurable (⟨x, hx⟩ : X.free B μ))
    exact (chart_measurable _).comp (measurable_const.add (ht.const_smul X.eps))
  · simpa only [StepOn.sample, hx, dite_false] using
      (measurable_const (a := (X.withFixed B μ V η x : Amb n)))

private theorem chosen_measurable (o : G') :
    Measurable fun Z => X.chosen (fun _ => none) (X.sample B μ V η Z) o := by
  let v := fun Z => X.g.mean fun k => (X.sample B μ V η Z (X.T.siteOf X.g X.T' o k) : Amb n)
  have hv : Measurable v := by
    unfold v StepGrid.mean
    exact Finset.measurable_sum _ fun k _ =>
      (sample_measurable_at X B μ V η (X.T.siteOf X.g X.T' o k)).const_smul (X.g.weight k)
  exact hv.norm.inv.smul hv

/-- All the failures in a finite selection define a measurable event. -/
theorem measurable_failure_event (J : Finset (StepLabel G G')) :
    MeasurableSet {Z | ∀ l ∈ J, X.Fails ⟨B, μ, V, X.sample B μ V η Z⟩ l} := by
  classical
  suffices ∀ l, MeasurableSet {Z | X.Fails ⟨B, μ, V, X.sample B μ V η Z⟩ l} by
    simpa only [Set.ofPred_forall] using J.measurableSet_biInter fun l _ => this l
  intro l
  cases l with
  | prof a =>
    cases a with
    | inl f =>
      by_cases h : X.Near μ 14 (X.T.bondPlace f)
      · simp [StepOn.Fails, h]
      · simpa [StepOn.Fails, h, Periods.diff] using measurableSet_le
          (measurable_const (a := X.u / 4))
          (((sample_measurable_at X B μ V η (X.T.tip f)).sub
            (sample_measurable_at X B μ V η f.1)).norm)
    | inr o =>
      by_cases h : X.Near μ 14 (X.g.blockPlace (X.T'.lift o))
      · simp [StepOn.Fails, h]
      · simpa [StepOn.Fails, h] using measurableSet_le (measurable_const (a := X.W * X.u))
          ((measurable_const.sub (chosen_measurable X B μ V η o)).norm)
  | chart o =>
    have he : {Z | X.Fails ⟨B, μ, V, X.sample B μ V η Z⟩ (.chart o)} =
        ⋃ x ∈ X.free B μ, {Z | X.T.blockOf X.g X.T' x = o ∧ ¬ X.Near μ 14 (X.T.sitePlace x) ∧
          (X.Kc * X.u) ^ 2 ≤ X.turnSq V (X.sample B μ V η Z) x} := by
      ext Z; simp [StepOn.Fails, and_left_comm]
    rw [he]
    refine (X.free B μ).measurableSet_biUnion fun x _ => ?_
    by_cases h : X.T.blockOf X.g X.T' x = o ∧ ¬ X.Near μ 14 (X.T.sitePlace x)
    · simpa [h.1, h.2, StepOn.turnSq] using
        measurableSet_le (measurable_const (a := (X.Kc * X.u) ^ 2))
          (((sample_measurable_at X B μ V η x).sub measurable_const).norm.pow_const 2)
    · have hzempty : {Z | X.T.blockOf X.g X.T' x = o ∧ ¬ X.Near μ 14 (X.T.sitePlace x) ∧
          (X.Kc * X.u) ^ 2 ≤ X.turnSq V (X.sample B μ V η Z) x} = ∅ := by
        ext Z
        exact ⟨fun hz => h ⟨hz.1, hz.2.1⟩, False.elim⟩
      rw [hzempty]
      exact MeasurableSet.empty
  | _ => simp [StepOn.Fails]

end

end SigmaModel.ExpFailure

