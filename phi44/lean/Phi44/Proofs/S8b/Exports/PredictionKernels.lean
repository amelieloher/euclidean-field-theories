module

public import Phi44.Statements.Foundations.S12.Existence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurability of the observation-chain joint kernels

The forward and backward kernels used for the prediction pairing,
paper lines 2666 and 2682.
-/

open MeasureTheory ProbabilityTheory Matrix Set
open scoped Matrix ENNReal

namespace Phi44.Proofs

private theorem exports_measurable_castField {N N' : ℕ} (h : N = N') :
    Measurable (Phi44.castField h : Phi44.TorusField N → Phi44.TorusField N') := by
  subst h
  exact measurable_id

private theorem exports_measurable_transportEnergy' {n k : ℕ} (h : n = k)
    (H : Phi44.TorusField n → ℝ) (hH : Measurable H) :
    Measurable (Phi44.transportEnergy h H) := by
  cases h
  have he : Phi44.transportEnergy rfl H = H := by rfl
  rwa [he]

private theorem exports_measurable_rgStep' (b N : ℕ) [NeZero b] [NeZero N]
    (H : Phi44.TorusField (b * N) → ℝ) (hH : Measurable H) :
    Measurable (Phi44.rgStep b N H) := by
  have hm : Measurable (fun p : Phi44.TorusField (b * N) × Phi44.TorusField N =>
      Real.exp (-H p.1 - 1 / 2 * ∑ i, ((Phi44.blockAvg b N *ᵥ p.1) i - p.2 i) ^ 2)) := by
    unfold mulVec dotProduct
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_left'.measurable.log.neg

private theorem exports_measurable_flowEnergy' (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ)
    (j : ℕ) : Measurable (Phi44.flowEnergy b Q M mass g j) := by
  induction j with
  | zero =>
    change Measurable (Phi44.firstEnergy (Phi44.levelSide Q b M 0) mass g)
    have hsite : Measurable (Phi44.singleSitePotential mass g) := by
      have hm : Measurable (fun p : ℝ × ℝ =>
          Real.exp (-32 * (p.1 - p.2) ^ 2 - mass / 2 * p.1 ^ 2 - g / 4 * p.1 ^ 4)) := by
        fun_prop
      exact hm.stronglyMeasurable.integral_prod_left'.measurable.log.neg
    unfold Phi44.firstEnergy dotProduct mulVec
    fun_prop
  | succ j ih =>
    by_cases h : j + 1 ≤ M
    · rw [Phi44.flowEnergy_succ _ _ _ _ _ _ h, Phi44.stepEnergy_eq _ _ _ _ _ _ h]
      exact exports_measurable_rgStep' _ _ _ (exports_measurable_transportEnergy' _ _ ih)
    · simpa only [Phi44.flowEnergy, dite_eq_right h] using
        (measurable_const : Measurable (fun _ : Phi44.TorusField (Phi44.levelSide Q b M (j + 1)) => (0 : ℝ)))

/-! ### Measurable kernels -/

/-- Ported from `measurable_tilted_pair` of `Proofs/S12/Chain.lean`. -/
private theorem exports_measurable_tilted_pair' {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SigmaFinite μ] (V : X × Y → ℝ) (hV : Measurable V) :
    Measurable (fun y => (μ.tilted fun x => V (x, y)).map fun x => (x, y)) := by
  let Z (y : Y) := ∫ x, Real.exp (V (x, y)) ∂μ
  have hZ : Measurable Z := hV.exp.stronglyMeasurable.integral_prod_left'.measurable
  let w (p : X × Y) := ENNReal.ofReal (Real.exp (V p) / Z p.2)
  have hw : Measurable w := (hV.exp.div (hZ.comp measurable_snd)).ennreal_ofReal
  rw [Measure.measurable_measure]
  intro s hs
  convert (hw.indicator hs).lintegral_prod_left' (μ := μ) using 1
  funext y
  rw [Measure.map_apply measurable_prodMk_right hs, Measure.tilted, withDensity_apply _
    (measurable_prodMk_right hs), ← lintegral_indicator (measurable_prodMk_right hs)]
  rfl

private theorem exports_measurable_tilted_pair_map {X X' Y : Type*}
    [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y]
    (μ : Measure X) [SigmaFinite μ] (V : X × Y → ℝ) (hV : Measurable V) (f : X → X') (hf : Measurable f) :
    Measurable (fun y => ((μ.tilted fun x => V (x, y)).map f).map fun x => (x, y)) := by
  have h := (Measure.measurable_map (Prod.map f id) (hf.prodMap measurable_id)).comp
    (exports_measurable_tilted_pair' μ V hV)
  convert h using 1
  funext y
  simp only [Function.comp_apply]
  rw [Measure.map_map measurable_prodMk_right hf, Measure.map_map (hf.prodMap measurable_id)
    measurable_prodMk_right]
  rfl

variable (C : Phi44.ObservationChain)

/-- The posterior kernel `φ' ↦ (law of the level `e` given `φ'`) ⊗ δ_{φ'}` is measurable. -/
private theorem exports_measurable_stepLaw_pair (hH : ∀ j, Measurable (C.H j)) (e : ℕ) (h : e ≤ C.M) :
    Measurable (fun φ' => (C.stepLaw e h φ').map fun φ => (φ, φ')) := by
  cases e with
  | zero =>
    change Measurable (fun φ' => ((volume : Measure (Phi44.TorusField (C.side 0))).tilted
      (fun φ => -Phi44.spinPotential (C.side 0) C.mass C.g φ' φ)).map fun φ => (φ, φ'))
    refine exports_measurable_tilted_pair' (volume : Measure (Phi44.TorusField (C.side 0)))
      (fun p => -Phi44.spinPotential (C.side 0) C.mass C.g p.2 p.1) ?_
    unfold Phi44.spinPotential
    fun_prop
  | succ j =>
    have hj : j < C.M := Nat.lt_of_succ_le h
    have hV : Measurable (C.stepEnergy j hj) :=
      (hH j).comp (exports_measurable_castField _)
    change Measurable (fun φ' => (((volume : Measure (Phi44.TorusField (C.b * C.side (j + 1)))).tilted
      (fun φ => -Phi44.conditionalPotential C.b (C.stepEnergy j hj) φ' φ)).map
        (Phi44.castField (C.side_step j hj).symm)).map fun φ => (φ, φ'))
    refine exports_measurable_tilted_pair_map (volume : Measure (Phi44.TorusField (C.b * C.side (j + 1))))
      (fun p => -Phi44.conditionalPotential C.b (C.stepEnergy j hj) p.2 p.1) ?_ _ (exports_measurable_castField _)
    unfold Phi44.conditionalPotential
    have : Measurable (fun p : Phi44.TorusField (C.b * C.side (j + 1)) × Phi44.TorusField (C.side (j + 1)) =>
        1 / 2 * ∑ y, ((Phi44.blockAvg C.b (C.side (j + 1)) *ᵥ p.1) y - p.2 y) ^ 2) := by
      unfold mulVec dotProduct
      fun_prop
    exact ((hV.comp measurable_fst).add this).neg

private theorem exports_measurable_stepForward_pair (e : ℕ) (h : e ≤ C.M) :
    Measurable (fun φ => (C.stepForward e h φ).map fun φ' => (φ, φ')) := by
  let ν := ProbabilityTheory.multivariateGaussian 0 (C.noiseCov e)
  let f : Phi44.TorusField (C.extSide e) × EuclideanSpace ℝ (Phi44.TorusSite (C.extSide (e + 1))) →
      Phi44.TorusField (C.extSide e) × Phi44.TorusField (C.extSide (e + 1)) :=
    fun p => (p.1, C.stepMean e h *ᵥ p.1 + WithLp.ofLp p.2)
  have hf : Measurable f := by
    refine measurable_fst.prodMk ?_
    refine Measurable.add ?_ ((WithLp.measurable_ofLp _ _).comp measurable_snd)
    unfold mulVec dotProduct
    fun_prop
  have hm : Measurable (fun x => ν.map fun y => f (x, y)) := by
    rw [Measure.measurable_measure]
    intro s hs
    convert measurable_measure_prodMk_left (ν := ν) (hf hs) using 1
    funext x
    exact Measure.map_apply (hf.comp measurable_prodMk_left) hs
  convert hm using 1
  funext φ
  change (ν.map fun ξ => C.stepMean e h *ᵥ φ + WithLp.ofLp ξ).map (fun φ' => (φ, φ')) = _
  rw [Measure.map_map measurable_prodMk_left]
  · rfl
  · exact measurable_const.add (WithLp.measurable_ofLp _ _)

/-- Measurability of each orientation of the one-step joint kernel. -/
public theorem exports_measurable_step_joint_kernels (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (e : ℕ) (h : e ≤ M) :
    let C := depthChain b Q M mass g
    Measurable (fun φ => (C.stepForward e h φ).map fun φ' => (φ, φ')) ∧
      Measurable (fun φ' => (C.stepLaw e h φ').map fun φ => (φ, φ')) :=
  ⟨exports_measurable_stepForward_pair _ e h,
    exports_measurable_stepLaw_pair _ (exports_measurable_flowEnergy' b Q M mass g) e h⟩

end Phi44.Proofs
