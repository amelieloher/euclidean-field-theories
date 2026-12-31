module

public import Phi44.Statements.Foundations.S12.Existence
import Mathlib.MeasureTheory.Integral.Prod

/-! # The spin marginal of the joint law used at paper line 4656 -/

open MeasureTheory ProbabilityTheory Matrix Set
open scoped Matrix ENNReal

namespace Phi44.Proofs.Short

private theorem measurable_castField {N N' : ℕ} (h : N = N') :
    Measurable (Phi44.castField h : Phi44.TorusField N → Phi44.TorusField N') := by
  subst h
  exact measurable_id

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

/-- The composed laws: measurable, and their mixture over the later level is the earlier level. -/
private theorem bind_stepLawUp (hH : ∀ j, Measurable (C.H j))
    (hcons : ∀ (e : ℕ) (h : e ≤ C.M),
      (C.extLaw e).bind (fun φ => (C.stepForward e h φ).map fun φ' => (φ, φ')) =
        (C.extLaw (e + 1)).bind (fun φ' => (C.stepLaw e h φ').map fun φ => (φ, φ')))
    (e d : ℕ) (h : e + d ≤ C.M + 1) :
    Measurable (C.stepLawUp e d h) ∧ (C.extLaw (e + d)).bind (C.stepLawUp e d h) = C.extLaw e := by
  induction d with
  | zero =>
    refine ⟨Measure.measurable_dirac, ?_⟩
    exact Measure.bind_dirac
  | succ d ih =>
    have hd : e + d ≤ C.M + 1 := by omega
    have hed : e + d ≤ C.M := by omega
    obtain ⟨ihm, ihb⟩ := ih hd
    have hsl := measurable_stepLaw C hH (e + d) hed
    refine ⟨(Measure.measurable_bind' ihm).comp hsl, ?_⟩
    change (C.extLaw (e + d + 1)).bind (fun φ' => (C.stepLaw (e + d) hed φ').bind (C.stepLawUp e d hd)) = _
    rw [← Measure.bind_bind hsl.aemeasurable, bind_stepLaw C hH (e + d) hed (hcons _ hed), ihb]
    rw [bind_stepLaw C hH (e + d) hed (hcons _ hed)]
    exact ihm.aemeasurable

private theorem map_extLaw_cast (a b : ℕ) (hab : a = b) (hc : C.extSide a = C.extSide b) :
    (C.extLaw a).map (Phi44.castField hc) = C.extLaw b := by
  subst hab
  exact Measure.map_id

private theorem bind_comp {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (m : Measure X) (f : X → Y) (hf : Measurable f) (κ : Y → Measure Z) (hκ : Measurable κ) :
    m.bind (fun x => κ (f x)) = (m.map f).bind κ := by
  ext s hs
  rw [Measure.bind_apply (f := fun x => κ (f x)) hs (hκ.comp hf).aemeasurable,
    Measure.bind_apply hs hκ.aemeasurable]
  exact (lintegral_map (f := fun a => (κ a) s) ((Measure.measurable_coe hs).comp hκ) hf).symm

/-- The two marginals of the spin and level observation used in the response step. -/
public theorem spinMarginal (hCons : ChainConsistency.Stmt) (hDom : ChainDomination.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (j : ℕ) (hj : j ≤ M)
    (hH : ∀ j, Measurable ((depthChain b Q M mass g).H j)) :
    Measurable ((depthChain b Q M mass g).spinsLawGiven j hj) ∧
      (∀ ψ, IsProbabilityMeasure ((depthChain b Q M mass g).spinsLawGiven j hj ψ)) ∧
      (levelLaw b Q M mass g j).bind ((depthChain b Q M mass g).spinsLawGiven j hj) =
        spinLaw b Q M mass g := by
  let C := depthChain b Q M mass g
  have hcons : ∀ (e : ℕ) (h : e ≤ C.M),
      (C.extLaw e).bind (fun φ => (C.stepForward e h φ).map fun φ' => (φ, φ')) =
        (C.extLaw (e + 1)).bind (fun φ' => (C.stepLaw e h φ').map fun φ => (φ, φ')) :=
    fun e h => hCons b Q M mass g hg e h
  have hle : 0 + (j + 1) ≤ C.M + 1 := by change 0 + (j + 1) ≤ M + 1; omega
  obtain ⟨hm, hb⟩ := bind_stepLawUp C hH hcons 0 (j + 1) hle
  have hcast := measurable_castField (C.extSide_spins j).symm
  refine ⟨hm.comp hcast, fun ψ => (hDom b Q M mass g hg 0 j hle _).1, ?_⟩
  have e1 : (C.extLaw (j + 1) : Measure (Phi44.TorusField (C.side j))).map
      (Phi44.castField (C.extSide_spins j).symm) = C.extLaw (0 + (j + 1)) :=
    map_extLaw_cast C (j + 1) (0 + (j + 1)) (by omega) _
  have e2 := bind_comp (C.extLaw (j + 1) : Measure (Phi44.TorusField (C.side j))) _ hcast _ hm
  exact e2.trans ((congrArg (fun ν => ν.bind (C.stepLawUp 0 (j + 1) hle)) e1).trans hb)

end Phi44.Proofs.Short
