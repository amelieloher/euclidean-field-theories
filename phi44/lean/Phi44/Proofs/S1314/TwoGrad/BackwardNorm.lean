module

public import Phi44.Statements.Foundations.S12.Existence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Marginals of the backward chain

Integrating the conditional second moment in (T2) over the later
field recovers the squared norm at the earlier level. This is used
for the unweighted gradient bound at paper line 5256.
-/

open MeasureTheory ProbabilityTheory Matrix Set
open scoped Matrix ENNReal

namespace Phi44.Proofs.TwoGrad

private theorem measurable_castField {N N' : ℕ} (h : N = N') :
    Measurable (Phi44.castField h : Phi44.TorusField N → Phi44.TorusField N') := by
  subst h
  exact measurable_id

private theorem measurable_transportEnergy' {n k : ℕ} (h : n = k)
    (H : Phi44.TorusField n → ℝ) (hH : Measurable H) :
    Measurable (Phi44.transportEnergy h H) := by
  cases h
  have he : Phi44.transportEnergy rfl H = H := by rfl
  rwa [he]

private theorem measurable_rgStep' (b N : ℕ) [NeZero b] [NeZero N]
    (H : Phi44.TorusField (b * N) → ℝ) (hH : Measurable H) :
    Measurable (Phi44.rgStep b N H) := by
  have hm : Measurable (fun p : Phi44.TorusField (b * N) × Phi44.TorusField N =>
      Real.exp (-H p.1 - 1 / 2 * ∑ i, ((Phi44.blockAvg b N *ᵥ p.1) i - p.2 i) ^ 2)) := by
    unfold mulVec dotProduct
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_left'.measurable.log.neg

private theorem measurable_flowEnergy' (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ)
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
      exact measurable_rgStep' _ _ _ (measurable_transportEnergy' _ _ ih)
    · simpa only [Phi44.flowEnergy, dite_eq_right h] using
        (measurable_const : Measurable (fun _ : Phi44.TorusField (Phi44.levelSide Q b M (j + 1)) => (0 : ℝ)))

/-! ### Measurable kernels -/

/-- Ported from `measurable_tilted_pair` of `Proofs/S12/Chain.lean`. -/
private theorem measurable_tilted_pair' {X Y : Type*}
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

private theorem measurable_tilted_pair_map {X X' Y : Type*}
    [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y]
    (μ : Measure X) [SigmaFinite μ] (V : X × Y → ℝ) (hV : Measurable V) (f : X → X') (hf : Measurable f) :
    Measurable (fun y => ((μ.tilted fun x => V (x, y)).map f).map fun x => (x, y)) := by
  have h := (Measure.measurable_map (Prod.map f id) (hf.prodMap measurable_id)).comp
    (measurable_tilted_pair' μ V hV)
  convert h using 1
  funext y
  simp only [Function.comp_apply]
  rw [Measure.map_map measurable_prodMk_right hf, Measure.map_map (hf.prodMap measurable_id)
    measurable_prodMk_right]
  rfl

variable (C : Phi44.ObservationChain)

/-- The posterior kernel `φ' ↦ (law of the level `e` given `φ'`) ⊗ δ_{φ'}` is measurable. -/
private theorem measurable_stepLaw_pair (hH : ∀ j, Measurable (C.H j)) (e : ℕ) (h : e ≤ C.M) :
    Measurable (fun φ' => (C.stepLaw e h φ').map fun φ => (φ, φ')) := by
  cases e with
  | zero =>
    change Measurable (fun φ' => ((volume : Measure (Phi44.TorusField (C.side 0))).tilted
      (fun φ => -Phi44.spinPotential (C.side 0) C.mass C.g φ' φ)).map fun φ => (φ, φ'))
    refine measurable_tilted_pair' (volume : Measure (Phi44.TorusField (C.side 0)))
      (fun p => -Phi44.spinPotential (C.side 0) C.mass C.g p.2 p.1) ?_
    unfold Phi44.spinPotential
    fun_prop
  | succ j =>
    have hj : j < C.M := Nat.lt_of_succ_le h
    have hV : Measurable (C.stepEnergy j hj) :=
      (hH j).comp (measurable_castField _)
    change Measurable (fun φ' => (((volume : Measure (Phi44.TorusField (C.b * C.side (j + 1)))).tilted
      (fun φ => -Phi44.conditionalPotential C.b (C.stepEnergy j hj) φ' φ)).map
        (Phi44.castField (C.side_step j hj).symm)).map fun φ => (φ, φ'))
    refine measurable_tilted_pair_map (volume : Measure (Phi44.TorusField (C.b * C.side (j + 1))))
      (fun p => -Phi44.conditionalPotential C.b (C.stepEnergy j hj) p.2 p.1) ?_ _ (measurable_castField _)
    unfold Phi44.conditionalPotential
    have : Measurable (fun p : Phi44.TorusField (C.b * C.side (j + 1)) × Phi44.TorusField (C.side (j + 1)) =>
        1 / 2 * ∑ y, ((Phi44.blockAvg C.b (C.side (j + 1)) *ᵥ p.1) y - p.2 y) ^ 2) := by
      unfold mulVec dotProduct
      fun_prop
    exact ((hV.comp measurable_fst).add this).neg

private theorem measurable_stepLaw (hH : ∀ j, Measurable (C.H j)) (e : ℕ) (h : e ≤ C.M) :
    Measurable (C.stepLaw e h) := by
  have := (Measure.measurable_map _ measurable_fst).comp (measurable_stepLaw_pair C hH e h)
  convert this using 1
  funext φ'
  simp only [Function.comp_apply]
  rw [Measure.map_map measurable_fst measurable_prodMk_right]
  exact (Measure.map_id).symm

private theorem measurable_stepForward_pair (e : ℕ) (h : e ≤ C.M) :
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

private theorem isProbability_stepForward (e : ℕ) (h : e ≤ C.M) (φ : Phi44.TorusField (C.extSide e)) :
    IsProbabilityMeasure (C.stepForward e h φ) := by
  unfold Phi44.ObservationChain.stepForward
  infer_instance

/-- One step: the mixture of the law of the level `e` given `φ'` over the law of the level `e + 1` is the law of the
level `e`, from the consistency of the joint law. -/
private theorem bind_stepLaw (hH : ∀ j, Measurable (C.H j)) (e : ℕ) (h : e ≤ C.M)
    (hcons : (C.extLaw e).bind (fun φ => (C.stepForward e h φ).map fun φ' => (φ, φ')) =
      (C.extLaw (e + 1)).bind (fun φ' => (C.stepLaw e h φ').map fun φ => (φ, φ'))) :
    (C.extLaw (e + 1)).bind (C.stepLaw e h) = C.extLaw e := by
  ext s hs
  have hs' : MeasurableSet (Prod.fst ⁻¹' s :
      Set (Phi44.TorusField (C.extSide e) × Phi44.TorusField (C.extSide (e + 1)))) := measurable_fst hs
  rw [Measure.bind_apply hs (measurable_stepLaw C hH e h).aemeasurable]
  have h1 : ∀ φ', C.stepLaw e h φ' s = ((C.stepLaw e h φ').map fun φ => (φ, φ')) (Prod.fst ⁻¹' s) := by
    intro φ'
    rw [Measure.map_apply measurable_prodMk_right hs']
    rfl
  simp_rw [h1]
  rw [← Measure.bind_apply hs' (measurable_stepLaw_pair C hH e h).aemeasurable, ← hcons,
    Measure.bind_apply hs' (measurable_stepForward_pair C e h).aemeasurable]
  have h2 : ∀ φ, ((C.stepForward e h φ).map fun φ' => (φ, φ')) (Prod.fst ⁻¹' s) = s.indicator 1 φ := by
    intro φ
    have := isProbability_stepForward C e h φ
    rw [Measure.map_apply measurable_prodMk_left hs']
    by_cases hφ : φ ∈ s
    · have : ((fun φ' => (φ, φ')) ⁻¹' (Prod.fst ⁻¹' s) : Set (Phi44.TorusField (C.extSide (e + 1)))) = univ := by
        ext x; simp [hφ]
      rw [this, measure_univ, indicator_of_mem hφ]
      rfl
    · have : ((fun φ' => (φ, φ')) ⁻¹' (Prod.fst ⁻¹' s) : Set (Phi44.TorusField (C.extSide (e + 1)))) = ∅ := by
        ext x; simp [hφ]
      rw [this, measure_empty, indicator_of_notMem hφ]
  simp_rw [h2]
  rw [lintegral_indicator hs, Pi.one_def, setLIntegral_const, one_mul]



/-- Measurability of each orientation of the one-step joint kernel. -/
public theorem measurable_step_joint_kernels (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (e : ℕ) (h : e ≤ M) :
    let C := depthChain b Q M mass g
    Measurable (fun φ => (C.stepForward e h φ).map fun φ' => (φ, φ')) ∧
      Measurable (fun φ' => (C.stepLaw e h φ').map fun φ => (φ, φ')) :=
  ⟨measurable_stepForward_pair _ e h,
    measurable_stepLaw_pair _ (measurable_flowEnergy' b Q M mass g) e h⟩

/-- Under the backward disintegration, the first marginal of the
one-step joint law is the earlier level. -/
public theorem backward_step_marginal (hcons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (e : ℕ) (he : e ≤ M) :
    let C := depthChain b Q M mass g
    Measurable (C.stepLaw e he) ∧ (C.extLaw (e + 1)).bind (C.stepLaw e he) = C.extLaw e :=
  ⟨measurable_stepLaw _ (measurable_flowEnergy' b Q M mass g) e he,
    bind_stepLaw _ (measurable_flowEnergy' b Q M mass g) e he (hcons b Q M mass g hg e he)⟩

/-- One integration against a marginal of the tuned observation chain
removes all subsequent backward expectations of a nonnegative function. -/
public theorem lintegral_condSqUp (hcons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (h : e + d ≤ M + 1)
    (F : TorusField ((depthChain b Q M mass g).extSide e) → ℝ≥0∞)
    (hF : AEMeasurable F ((depthChain b Q M mass g).extLaw e)) :
    let C := depthChain b Q M mass g
    AEMeasurable (C.condSqUp e d h F) (C.extLaw (e + d)) ∧
      (∫⁻ ψ, C.condSqUp e d h F ψ ∂C.extLaw (e + d)) = ∫⁻ ψ, F ψ ∂C.extLaw e := by
  let C := depthChain b Q M mass g
  change AEMeasurable (C.condSqUp e d h F) (C.extLaw (e + d)) ∧ _
  have hH : ∀ j, Measurable (C.H j) := measurable_flowEnergy' b Q M mass g
  induction d with
  | zero => exact ⟨hF, rfl⟩
  | succ d ih =>
    have hd : e + d ≤ M + 1 := by omega
    have hed : e + d ≤ M := by omega
    obtain ⟨ihm, ihb⟩ := ih hd
    have hsl := measurable_stepLaw C hH (e + d) hed
    have hbind := bind_stepLaw C hH (e + d) hed (hcons b Q M mass g hg (e + d) hed)
    have hm : AEMeasurable (C.condSqUp e d hd F)
        ((C.extLaw (e + d + 1)).bind (C.stepLaw (e + d) hed)) := hbind.symm ▸ ihm
    have hf := (Measure.aemeasurable_lintegral hm).comp_aemeasurable hsl.aemeasurable
    refine ⟨hf, ?_⟩
    change (∫⁻ ψ, ∫⁻ x, C.condSqUp e d hd F x ∂C.stepLaw (e + d) hed ψ
      ∂C.extLaw (e + d + 1)) = _
    rw [← Measure.lintegral_bind hsl.aemeasurable hm, hbind, ihb]

end Phi44.Proofs.TwoGrad
