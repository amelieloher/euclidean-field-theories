module

public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.Foundations.S7.Bg.Site
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Marginalization of the forward chain and continuity of its Gibbs energies. -/

open MeasureTheory ProbabilityTheory Matrix Set
open scoped Matrix ENNReal

namespace Phi44.Proofs.Lift

private theorem measurable_castField {N N' : ℕ} (h : N = N') :
    Measurable (Phi44.castField h : Phi44.TorusField N → Phi44.TorusField N') := by
  subst h
  exact measurable_id

private theorem measurable_tilted_pair {X Y : Type*}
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
    (measurable_tilted_pair μ V hV)
  convert h using 1
  funext y
  simp only [Function.comp_apply]
  rw [Measure.map_map measurable_prodMk_right hf, Measure.map_map (hf.prodMap measurable_id)
    measurable_prodMk_right]
  rfl

/-- The posterior kernel `φ' ↦ (law of the level `e` given `φ'`) ⊗ δ_{φ'}` is measurable. -/
private theorem measurable_stepLaw_pair (C : ObservationChain) (hH : ∀ j, Measurable (C.H j)) (e : ℕ) (h : e ≤ C.M) :
    Measurable (fun φ' => (C.stepLaw e h φ').map fun φ => (φ, φ')) := by
  cases e with
  | zero =>
    change Measurable (fun φ' => ((volume : Measure (Phi44.TorusField (C.side 0))).tilted
      (fun φ => -Phi44.spinPotential (C.side 0) C.mass C.g φ' φ)).map fun φ => (φ, φ'))
    refine measurable_tilted_pair (volume : Measure (Phi44.TorusField (C.side 0)))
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

private theorem measurable_stepForward_pair (C : ObservationChain) (e : ℕ) (h : e ≤ C.M) :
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

private theorem transport_eq {n k : ℕ} [NeZero n] [NeZero k] (h : n = k) (H : TorusField n → ℝ) :
    transportEnergy h H = fun x => H (castField h.symm x) := by
  subst k
  rfl

private theorem smooth_quartic_bound {g : ℝ} (hg : 0 < g) (mass z : ℝ) :
    -mass / 2 * z ^ 2 - g / 4 * z ^ 4 ≤ (1 - mass / 2) ^ 2 / g - z ^ 2 := by
  have hh := mul_nonneg (show 0 ≤ g / 4 by positivity)
    (sq_nonneg (z ^ 2 - 2 * (1 - mass / 2) / g))
  field_simp [hg.ne'] at hh ⊢
  nlinarith only [hh]

private theorem continuous_singleSite (mass g : ℝ) (hg : 0 < g) :
    Continuous (singleSitePotential mass g) := by
  let F (u z : ℝ) := Real.exp (-32 * (z - u) ^ 2 - mass / 2 * z ^ 2 - g / 4 * z ^ 4)
  have hc : Continuous (fun u => ∫ z, F u z) := by
    refine continuous_of_dominated (bound := fun z => Real.exp ((1 - mass / 2) ^ 2 / g - z ^ 2))
      (fun u => ?_) (fun u => Filter.Eventually.of_forall fun z => ?_) ?_
      (Filter.Eventually.of_forall fun z => ?_)
    · exact (firstPosteriorSite_integrable mass g u hg).aestronglyMeasurable
    · rw [show ‖F u z‖ = F u z from abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      nlinarith only [smooth_quartic_bound hg mass z, sq_nonneg (z - u)]
    · have he (z : ℝ) : Real.exp ((1 - mass / 2) ^ 2 / g - z ^ 2) =
          Real.exp ((1 - mass / 2) ^ 2 / g) * Real.exp (-1 * z ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      simp_rw [he]
      exact (integrable_exp_neg_mul_sq (b := 1) zero_lt_one).const_mul _
    · dsimp [F]
      fun_prop
  have hp (u : ℝ) : 0 < ∫ z, F u z :=
    integral_exp_pos (firstPosteriorSite_integrable mass g u hg)
  exact (hc.log fun u => (hp u).ne').neg

private theorem transported_domain {n k : ℕ} [NeZero n] [NeZero k] (h : n = k)
    {H : TorusField n → ℝ} (hH : HasGibbsDensity H) :
    HasGibbsDensity (transportEnergy h H) := by
  subst k
  exact hH

private theorem continuous_rg {b N : ℕ} [NeZero b] [NeZero N]
    {H : TorusField (b * N) → ℝ} (hD : HasGibbsDensity H)
    (hstep : StepDomain b N H) : Continuous (rgStep b N H) := by
  let F (y : TorusField N) (x : TorusField (b * N)) :=
    Real.exp (-conditionalPotential b H y x)
  have hD' y := (stepDomain_iff_hasGibbsDensity b H).mp hstep y
  have hc : Continuous (fun y => ∫ x, F y x) := by
    refine continuous_of_dominated (bound := fun x => Real.exp (-H x))
      (fun y => (hD' y).1.aestronglyMeasurable)
      (fun y => Filter.Eventually.of_forall fun x => ?_) hD.1
      (Filter.Eventually.of_forall fun x => ?_)
    · rw [show ‖F y x‖ = F y x from abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      have hn : 0 ≤ (1 / 2 : ℝ) * ∑ i, ((blockAvg b N *ᵥ x) i - y i) ^ 2 :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)
      unfold conditionalPotential
      linarith only [hn]
    · unfold F conditionalPotential
      fun_prop
  change Continuous (fun y => rgStep b N H y)
  simp_rw [rgStep_eq b H hstep]
  exact (hc.log fun y => (hD' y).2.ne').neg

public theorem continuousFlowEnergy (hD : FlowDomain.Stmt) (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (hg : 0 < g) (j : ℕ) :
    Continuous (flowEnergy b Q M mass g j) := by
  obtain ⟨_, _, hlev, hstep⟩ := hD b Q M mass g hg
  cases j with
  | zero =>
    change Continuous (firstEnergy (levelSide Q b M 0) mass g)
    have hc := continuous_singleSite mass g hg
    unfold firstEnergy dotProduct mulVec
    fun_prop
  | succ j =>
    by_cases hj : j + 1 ≤ M
    · rw [flowEnergy_succ _ _ _ _ _ _ hj]
      refine continuous_rg ?_ (hstep j hj)
      rw [stepEnergy_eq _ _ _ _ _ _ hj]
      exact transported_domain _ (hlev j (Nat.le_of_succ_le hj))
    · simpa only [flowEnergy, dite_eq_right hj] using
        (continuous_const : Continuous (fun _ : TorusField (levelSide Q b M (j + 1)) => (0 : ℝ)))

private theorem measurable_shifted_law {X Y E : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace E]
    (ν : Measure E) [SFinite ν] (f : X × E → Y) (hf : Measurable f) :
    Measurable (fun x => ν.map fun z => f (x, z)) := by
  rw [Measure.measurable_measure]
  intro s hs
  convert measurable_measure_prodMk_left (ν := ν) (hf hs) using 1
  funext x
  exact Measure.map_apply (hf.comp measurable_prodMk_left) hs

private theorem measurable_stepForward (C : ObservationChain) (e : ℕ) (he : e ≤ C.M) :
    Measurable (C.stepForward e he) := by
  unfold ObservationChain.stepForward
  refine measurable_shifted_law _ (fun p : TorusField (C.extSide e) ×
    EuclideanSpace ℝ (TorusSite (C.extSide (e + 1))) =>
      C.stepMean e he *ᵥ p.1 + WithLp.ofLp p.2) ?_
  unfold mulVec dotProduct
  fun_prop

private theorem bind_stepForward (C : ObservationChain) (hH : ∀ j, Measurable (C.H j))
    (e : ℕ) (he : e ≤ C.M)
    (hcons : (C.extLaw e).bind (fun x => (C.stepForward e he x).map fun y => (x, y)) =
      (C.extLaw (e + 1)).bind (fun y => (C.stepLaw e he y).map fun x => (x, y)))
    (hp : ∀ y, IsProbabilityMeasure (C.stepLaw e he y)) :
    (C.extLaw e).bind (C.stepForward e he) = C.extLaw (e + 1) := by
  ext s hs
  have hs' : MeasurableSet (Prod.snd ⁻¹' s :
      Set (TorusField (C.extSide e) × TorusField (C.extSide (e + 1)))) := measurable_snd hs
  rw [Measure.bind_apply hs (measurable_stepForward C e he).aemeasurable]
  have hleft x : C.stepForward e he x s =
      ((C.stepForward e he x).map fun y => (x, y)) (Prod.snd ⁻¹' s) := by
    rw [Measure.map_apply measurable_prodMk_left hs']
    rfl
  simp_rw [hleft]
  rw [← Measure.bind_apply hs' (measurable_stepForward_pair C e he).aemeasurable, hcons,
    Measure.bind_apply hs' (measurable_stepLaw_pair C hH e he).aemeasurable]
  have hright y : ((C.stepLaw e he y).map fun x => (x, y)) (Prod.snd ⁻¹' s) = s.indicator 1 y := by
    have := hp y
    rw [Measure.map_apply measurable_prodMk_right hs']
    by_cases hy : y ∈ s
    · have : ((fun x => (x, y)) ⁻¹' (Prod.snd ⁻¹' s) : Set (TorusField (C.extSide e))) = univ := by
        ext x
        simp [hy]
      rw [this, measure_univ, indicator_of_mem hy]
      rfl
    · have : ((fun x => (x, y)) ⁻¹' (Prod.snd ⁻¹' s) : Set (TorusField (C.extSide e))) = ∅ := by
        ext x
        simp [hy]
      rw [this, measure_empty, indicator_of_notMem hy]
  simp_rw [hright]
  rw [lintegral_indicator hs, Pi.one_def, setLIntegral_const, one_mul]

private theorem bind_forwardLaw (C : ObservationChain)
    (hstep : ∀ (e : ℕ) (h : e ≤ C.M),
      (C.extLaw e).bind (C.stepForward e h) = C.extLaw (e + 1))
    (e d : ℕ) (h : e + d ≤ C.M + 1) :
    Measurable (C.forwardLaw e d h) ∧ (C.extLaw e).bind (C.forwardLaw e d h) = C.extLaw (e + d) := by
  induction d with
  | zero => exact ⟨Measure.measurable_dirac, Measure.bind_dirac⟩
  | succ d ih =>
    have he : e + d ≤ C.M := by omega
    obtain ⟨hm, hb⟩ := ih (by omega)
    have hs := measurable_stepForward C (e + d) he
    refine ⟨(Measure.measurable_bind' hs).comp hm, ?_⟩
    change (C.extLaw e).bind (fun x => (C.forwardLaw e d (by omega) x).bind (C.stepForward (e + d) he)) =
      C.extLaw (e + d + 1)
    rw [← Measure.bind_bind hm.aemeasurable hs.aemeasurable, hb, hstep]


private theorem stepLawProbability (hD : FlowDomain.Stmt) (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (hg : 0 < g) (e : ℕ) (he : e ≤ M) :
    let C := depthChain b Q M mass g
    ∀ y, IsProbabilityMeasure (C.stepLaw e he y) := by
  let C := depthChain b Q M mass g
  obtain ⟨_, hspin, _, hstep⟩ := hD b Q M mass g hg
  dsimp only
  intro y
  cases e with
  | zero => exact (hspin y).isProbabilityMeasure
  | succ j =>
    have hj : j < C.M := Nat.lt_of_succ_le he
    let eq := C.side_step j hj
    have hEn : C.stepEnergy j hj = stepEnergy b Q M mass g j := by
      rw [stepEnergy_eq _ _ _ _ _ _ he, transport_eq]
      rfl
    have hW : HasGibbsDensity (conditionalPotential b (C.stepEnergy j hj) y) := by
      rw [hEn]
      exact (stepDomain_iff_hasGibbsDensity _ _).mp (hstep j he) y
    change IsProbabilityMeasure ((conditionalLaw b (C.stepEnergy j hj) y).map (castField eq.symm))
    exact (Measure.isProbabilityMeasure_map_iff (measurable_castField eq.symm).aemeasurable).mpr
      hW.isProbabilityMeasure

/-- The forward conditional kernel has the prescribed later marginal. -/
public theorem forwardMarginal (hD : FlowDomain.Stmt) (hC : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    Measurable (C.forwardLaw e d he) ∧ (C.extLaw e).bind (C.forwardLaw e d he) = C.extLaw (e + d) := by
  let C := depthChain b Q M mass g
  have hH (j : ℕ) : Measurable (C.H j) := (continuousFlowEnergy hD b Q M mass g hg j).measurable
  exact bind_forwardLaw C (fun k hk =>
    bind_stepForward C hH k hk (hC b Q M mass g hg k hk) (stepLawProbability hD b Q M mass g hg k hk)) e d he

end Phi44.Proofs.Lift
