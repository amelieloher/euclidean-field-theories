module

public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.Foundations.S7.Bg.Site
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! Marginal laws and the reverse conditional expectation in (e.chain). -/

open Filter MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal Topology Matrix

namespace Phi44.Proofs.EChain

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

variable (C : Phi44.ObservationChain)

/-- The posterior kernel `φ' ↦ (law of the level `e` given `φ'`) ⊗ δ_{φ'}` is measurable. -/
private theorem measurable_stepLaw_pair (hH : ∀ j, Measurable (C.H j)) (e : ℕ) (h : e ≤ C.M) :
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

public theorem measurable_stepLaw (hH : ∀ j, Measurable (C.H j)) (e : ℕ) (h : e ≤ C.M) :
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
public theorem bind_stepLaw (hH : ∀ j, Measurable (C.H j)) (e : ℕ) (h : e ≤ C.M)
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

private theorem enormIntegralSqLe {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure X) (hmass : μ Set.univ ≤ 1) (F : X → E) (hF : AEMeasurable F μ) :
    ‖∫ x, F x ∂μ‖ₑ ^ 2 ≤ ∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ := by
  have hh : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have he := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hh hF.enorm
    ((measurable_const : Measurable (fun _ : X => (1 : ℝ≥0∞))).aemeasurable)
  simp only [Pi.mul_def, mul_one, lintegral_const, ENNReal.rpow_ofNat, one_pow, one_mul] at he
  have hpow : (μ Set.univ) ^ (1 / 2 : ℝ) ≤ 1 := by
    simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow hmass (by norm_num : 0 ≤ (1 / 2 : ℝ))
  have hnorm := (enorm_integral_le_lintegral_enorm F).trans (he.trans (mul_le_of_le_one_right' hpow))
  calc
    _ ≤ ((∫⁻ x, ‖F x‖ₑ ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) :=
      pow_le_pow_left' hnorm 2
    _ = _ := by
      rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
      norm_num


variable {X Y E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} {κ : X → Measure Y}

/-- The conditional expectation lies in (L^2) and its norm is at most the input norm. -/
public theorem kernelContraction (hκ : Measurable κ) (hm : μ.bind κ = ν)
    (hp : ∀ x, IsProbabilityMeasure (κ x))
    (hdom : ∀ x, ∃ K : ℝ≥0∞, K < ∞ ∧ κ x ≤ K • ν)
    {f : Y → E} (hf : MemLp f 2 ν) :
    MemLp (fun x => ∫ y, f y ∂κ x) 2 μ := by
  let K : Kernel X Y := ⟨κ, hκ⟩
  have hfκ (x : X) : MemLp f 2 (κ x) := by
    obtain ⟨C, hC, hle⟩ := hdom x
    exact (hf.smul_measure hC.ne).mono_measure hle
  have hs : AEStronglyMeasurable f (μ.bind κ) := hm.symm ▸ hf.aestronglyMeasurable
  have hg : AEStronglyMeasurable (fun x => ∫ y, f y ∂κ x) μ := by
    refine ⟨fun x => ∫ y, hs.mk f y ∂K x, hs.stronglyMeasurable_mk.integral_kernel, ?_⟩
    filter_upwards [Measure.ae_ae_of_ae_bind hκ.aemeasurable hs.ae_eq_mk] with x hx
    exact integral_congr_ae hx
  have hfinite : (∫⁻ y, ‖f y‖ₑ ^ 2 ∂ν) < ∞ := by
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] using lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ∞) hf.eLpNorm_lt_top
  have hsq : (∫⁻ x, ‖∫ y, f y ∂κ x‖ₑ ^ 2 ∂μ) ≤ ∫⁻ y, ‖f y‖ₑ ^ 2 ∂ν := by
    rw [← hm, Measure.lintegral_bind hκ.aemeasurable (hs.aemeasurable.enorm.pow_const (2 : ℕ))]
    exact lintegral_mono fun x => by
      have := hp x
      exact enormIntegralSqLe (κ x) (by simp) f (hfκ x).aestronglyMeasurable.aemeasurable
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hg]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (hsq.trans_lt hfinite).ne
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


end Phi44.Proofs.EChain
