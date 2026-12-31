module

public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.S12.ChainRule
import Phi44.Proofs.Foundations.S7.Bg.Gaussian
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Density
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Phi44.Proofs.Foundations.S7.Bg.Site
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Phi44.Proofs.S7.Convex.Laplacian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Domination of the posterior and forward observation laws

The kernels are those of the independent Gaussian observations in
paper lines 278–285, 396 and 3835–3838.
-/

open MeasureTheory ProbabilityTheory Matrix Set
open scoped Matrix ENNReal

namespace Phi44.Proofs
namespace Dom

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

private theorem completed_square (L : ℕ) [NeZero L] (mass g : ℝ) (s u : TorusField L) :
    -gibbsEnergy L mass g s - 32 * ((u - smoothing L *ᵥ s) ⬝ᵥ
      ((smoothing L)⁻¹ *ᵥ (u - smoothing L *ᵥ s))) =
      -spinPotential L mass g u s - 32 * (u ⬝ᵥ ((smoothing L)⁻¹ *ᵥ u)) := by
  let B := smoothing L
  have hB := (referenceMatricesPosDef L).1
  have hsym : Bᵀ = B := isHermitian_iff_isSymm.mp hB.isHermitian
  have hi : B⁻¹ *ᵥ (B *ᵥ s) = s := by
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne'), one_mulVec]
  have hcross : (B *ᵥ s) ⬝ᵥ (B⁻¹ *ᵥ u) = s ⬝ᵥ u := by
    rw [← dotProduct_transpose_mulVec, transpose_nonsing_inv, hsym, hi, dotProduct_comm]
  have hself : s ⬝ᵥ (B *ᵥ s) = s ⬝ᵥ s - (64 : ℝ)⁻¹ * (s ⬝ᵥ (-laplacian L *ᵥ s)) := by
    unfold B smoothing
    rw [add_mulVec, one_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
      neg_mulVec, dotProduct_neg]
    ring
  have he : gibbsEnergy L mass g s =
      (s ⬝ᵥ (-laplacian L *ᵥ s)) / 2 + ∑ x, (mass / 2 * s x ^ 2 + g / 4 * s x ^ 4) := by
    rw [gibbsEnergy, convex_laplacian_energy, Finset.sum_comm]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, torusGrad]
    ring
  have hs : spinPotential L mass g u s =
      32 * (s ⬝ᵥ s) - 64 * (s ⬝ᵥ u) +
        ∑ x, (mass / 2 * s x ^ 2 + g / 4 * s x ^ 4) := by
    simp only [spinPotential, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  change -gibbsEnergy L mass g s - 32 * ((u - B *ᵥ s) ⬝ᵥ (B⁻¹ *ᵥ (u - B *ᵥ s))) = _
  rw [he, hs, mulVec_sub, hi, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross,
    dotProduct_comm (B *ᵥ s) s, hself,
    dotProduct_comm u s]
  ring

/-- A pointwise upper bound on the unnormalised density gives a bound on the laws. -/
private theorem gibbs_domination {X : Type} [Fintype X] {H W : (X → ℝ) → ℝ}
    (hH : HasGibbsDensity H) (hW : HasGibbsDensity W) (c : ℝ)
    (h : ∀ x, -W x ≤ -H x + c) :
    ∃ K : ℝ≥0∞, K < ∞ ∧ gibbsLaw W ≤ K • gibbsLaw H := by
  let ZH := ∫ x, Real.exp (-H x)
  let ZW := ∫ x, Real.exp (-W x)
  have hZH : 0 < ZH := hH.2
  have hZW : 0 < ZW := hW.2
  let K := Real.exp c * ZH / ZW
  have hK : 0 ≤ K := by positivity
  refine ⟨ENNReal.ofReal K, ENNReal.ofReal_lt_top, ?_⟩
  apply Measure.le_intro
  intro s hs _
  rw [gibbsLaw, gibbsLaw, Measure.smul_apply, tilted_apply' _ _ hs,
    tilted_apply' _ _ hs]
  change (∫⁻ x in s, ENNReal.ofReal (Real.exp (-W x) / ZW)) ≤
    ENNReal.ofReal K * ∫⁻ x in s, ENNReal.ofReal (Real.exp (-H x) / ZH)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← ENNReal.ofReal_mul hK]
  apply ENNReal.ofReal_le_ofReal
  calc
    Real.exp (-W x) / ZW ≤ Real.exp (-H x + c) / ZW :=
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (h x)) hZW.le
    _ = K * (Real.exp (-H x) / ZH) := by
      rw [Real.exp_add]
      dsimp only [K]
      field_simp

private theorem cast_gibbs {n k : ℕ} [NeZero n] [NeZero k] (h : n = k) (H : TorusField n → ℝ) :
    (gibbsLaw fun x => H (castField h.symm x)).map (castField h.symm) = gibbsLaw H := by
  subst k
  exact Measure.map_id

private theorem cast_density {n k : ℕ} [NeZero n] [NeZero k] (h : n = k) (H : TorusField n → ℝ)
    (hd : HasGibbsDensity H) : HasGibbsDensity (fun x => H (castField h.symm x)) := by
  subst k
  exact hd

private theorem transport_eq {n k : ℕ} [NeZero n] [NeZero k] (h : n = k) (H : TorusField n → ℝ) :
    transportEnergy h H = fun x => H (castField h.symm x) := by
  subst k
  rfl

private theorem one_step (hD : FlowDomain.Stmt) (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (hg : 0 < g) (e : ℕ) (he : e ≤ M) :
    let C := depthChain b Q M mass g
    ∀ y, IsProbabilityMeasure (C.stepLaw e he y) ∧
      ∃ K : ℝ≥0∞, K < ∞ ∧ C.stepLaw e he y ≤ K • C.extLaw e := by
  let C := depthChain b Q M mass g
  obtain ⟨hprior, hspin, hlev, hstep⟩ := hD b Q M mass g hg
  dsimp only
  intro y
  cases e with
  | zero =>
    change TorusField (C.side 0) at y
    refine ⟨(hspin y).isProbabilityMeasure, gibbs_domination hprior (hspin y)
      (32 * (y ⬝ᵥ ((smoothing (C.side 0))⁻¹ *ᵥ y))) ?_⟩
    intro x
    have hB := (referenceMatricesPosDef (C.side 0)).1
    have hquad : 0 ≤ (y - smoothing (C.side 0) *ᵥ x) ⬝ᵥ
        ((smoothing (C.side 0))⁻¹ *ᵥ (y - smoothing (C.side 0) *ᵥ x)) := by
      simpa only [star_trivial] using hB.inv.posSemidef.dotProduct_mulVec_nonneg
        (y - smoothing (C.side 0) *ᵥ x)
    exact (by
      have hs := completed_square (C.side 0) mass g x y
      linarith only [hs, hquad] :
        -spinPotential (C.side 0) mass g y x ≤ -gibbsEnergy (C.side 0) mass g x +
          32 * (y ⬝ᵥ ((smoothing (C.side 0))⁻¹ *ᵥ y)))
  | succ j =>
    have hj : j < C.M := Nat.lt_of_succ_le he
    let eq := C.side_step j hj
    have hEn : C.stepEnergy j hj = stepEnergy b Q M mass g j := by
      rw [stepEnergy_eq _ _ _ _ _ _ he, transport_eq]
      rfl
    have hV : HasGibbsDensity (C.stepEnergy j hj) := cast_density eq _ (hlev j hj.le)
    have hW : HasGibbsDensity (conditionalPotential b (C.stepEnergy j hj) y) := by
      rw [hEn]
      exact (stepDomain_iff_hasGibbsDensity _ _).mp (hstep j he) y
    have hm := measurable_castField eq.symm
    change IsProbabilityMeasure ((conditionalLaw b (C.stepEnergy j hj) y).map (castField eq.symm)) ∧ _
    refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hW.isProbabilityMeasure, ?_⟩
    obtain ⟨K, hK, hb⟩ := gibbs_domination hV hW 0 (fun x => by
      have hn : 0 ≤ (1 / 2 : ℝ) * ∑ i, ((blockAvg b (C.side (j + 1)) *ᵥ x) i - y i) ^ 2 :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)
      simp only [conditionalPotential, add_zero]
      linarith only [hn])
    refine ⟨K, hK, ?_⟩
    have hb' := Measure.map_mono hb hm
    rw [Measure.map_smul _ hm.aemeasurable] at hb'
    change _ ≤ K • (gibbsLaw fun x => C.H j (castField eq.symm x)).map (castField eq.symm) at hb'
    rw [cast_gibbs eq (C.H j)] at hb'
    exact hb'

private theorem bind_mono_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} (h : μ ≤ ν) {f : X → Measure Y} (hf : Measurable f) :
    μ.bind f ≤ ν.bind f := by
  apply Measure.le_intro
  intro s hs _
  rw [Measure.bind_apply hs hf.aemeasurable, Measure.bind_apply hs hf.aemeasurable]
  exact lintegral_mono' h le_rfl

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

private theorem continuous_flow (hD : FlowDomain.Stmt) (b Q M : ℕ) [NeZero b] [NeZero Q]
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

section GaussianBound

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]

private noncomputable def gauss (S : Matrix Y Y ℝ) (z : Y → ℝ) : Measure (Y → ℝ) :=
  (multivariateGaussian 0 S).map fun ξ => z + WithLp.ofLp ξ

private noncomputable def quad (S : Matrix Y Y ℝ) (v : Y → ℝ) : ℝ :=
  v ⬝ᵥ (S⁻¹ *ᵥ v)

private theorem gauss_density {S : Matrix Y Y ℝ} (hS : S.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ z, gauss S z = volume.withDensity
      (fun y => ENNReal.ofReal (c * Real.exp (-quad S (y - z) / 2))) := by
  obtain ⟨c, hc, h⟩ := firstNoise_gaussian_density hS
  refine ⟨c, hc, fun z => ?_⟩
  let e := MeasurableEquiv.addLeft z
  have he : (volume : Measure (Y → ℝ)).map e = volume :=
    (measurePreserving_add_left _ z).map_eq
  unfold gauss
  change (multivariateGaussian 0 S).map (e ∘ WithLp.ofLp) = _
  rw [← Measure.map_map e.measurable (WithLp.measurable_ofLp _ _), h,
    map_withDensity_equiv e _ _, he]
  congr 1
  funext y
  have hei : e.symm y = y - z := by
    change -z + y = y - z
    abel
  rw [Function.comp_apply, hei]
  rfl

private theorem quad_pair (S : Matrix Y Y ℝ) (v w : Y → ℝ) :
    quad S (v - w) + quad S (v + w) = 2 * quad S v + 2 * quad S w := by
  simp only [quad, mulVec_sub, mulVec_add, sub_dotProduct, add_dotProduct, dotProduct_sub, dotProduct_add]
  ring

private theorem gauss_pair (A : Matrix Y X ℝ) (S : Matrix Y Y ℝ) (c : ℝ) (hc : 0 ≤ c)
    (x u : X → ℝ) (y : Y → ℝ) (hu : quad S (A *ᵥ u) < 1) :
    ENNReal.ofReal (2 * Real.exp (-(1 / 2))) *
      ENNReal.ofReal (c * Real.exp (-quad S (y - A *ᵥ x) / 2)) ≤
      ENNReal.ofReal (c * Real.exp (-quad S (y - A *ᵥ (x + u)) / 2)) +
      ENNReal.ofReal (c * Real.exp (-quad S (y - A *ᵥ (x + -u)) / 2)) := by
  let v := y - A *ᵥ x
  let w := A *ᵥ u
  have he₁ : y - A *ᵥ (x + u) = v - w := by
    rw [mulVec_add]
    dsimp only [v, w]
    abel
  have he₂ : y - A *ᵥ (x + -u) = v + w := by
    rw [mulVec_add, mulVec_neg]
    dsimp only [v, w]
    abel
  rw [he₁, he₂, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  let p := -quad S (v - w) / 2
  let q := -quad S (v + w) / 2
  have hj := convexOn_exp.2 (show p ∈ (univ : Set ℝ) from mem_univ _)
    (show q ∈ (univ : Set ℝ) from mem_univ _) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  change Real.exp (1 / 2 * p + 1 / 2 * q) ≤ 1 / 2 * Real.exp p + 1 / 2 * Real.exp q at hj
  have hmid : -quad S v / 2 - 1 / 2 ≤ 1 / 2 * p + 1 / 2 * q := by
    dsimp only [p, q]
    change quad S w < 1 at hu
    linarith only [quad_pair S v w, hu]
  have hb := (Real.exp_le_exp.mpr hmid).trans hj
  rw [sub_eq_add_neg, Real.exp_add] at hb
  have hb' := mul_le_mul_of_nonneg_left hb hc
  change 2 * Real.exp (-(1 / 2)) * (c * Real.exp (-quad S v / 2)) ≤
    c * Real.exp p + c * Real.exp q
  linarith only [hb']

private theorem ball_minorant (f : (X → ℝ) → ℝ) (x : X → ℝ) {r : ℝ}
    (hb : ∀ u ∈ Metric.ball (0 : X → ℝ) r, f x / 2 ≤ f (x + u)) :
    ENNReal.ofReal (f x / 2) •
      ((volume : Measure (X → ℝ)).restrict (Metric.ball 0 r)).map (x + ·) ≤
      (volume : Measure (X → ℝ)).withDensity (fun u => ENNReal.ofReal (f u)) := by
  have hpre : (x + ·) ⁻¹' Metric.ball x r = Metric.ball (0 : X → ℝ) r := by
    ext u
    change dist (x + u) x < r ↔ dist u 0 < r
    simp [dist_eq_norm]
  have hm := (measurePreserving_add_left (volume : Measure (X → ℝ)) x).restrict_preimage_emb
    (measurableEmbedding_addLeft x) (Metric.ball x r)
  rw [hpre] at hm
  rw [hm.map_eq]
  apply Measure.le_intro
  intro s hs _
  rw [Measure.smul_apply, Measure.restrict_apply hs, withDensity_apply _ hs]
  simp only [smul_eq_mul, ← setLIntegral_const]
  rw [← lintegral_indicator (hs.inter Metric.isOpen_ball.measurableSet), ← lintegral_indicator hs]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ s ∩ Metric.ball x r
  · rw [indicator_of_mem hy, indicator_of_mem hy.1]
    have hu : y - x ∈ Metric.ball (0 : X → ℝ) r := by
      simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hy.2
    exact ENNReal.ofReal_le_ofReal (by simpa [add_comm x, sub_add_cancel] using hb (y - x) hu)
  · rw [indicator_of_notMem hy]
    exact zero_le

/-- The uniform-ball Jensen bound, obtained by pairing opposite displacements. -/
private theorem gauss_mixture (A : Matrix Y X ℝ) {S : Matrix Y Y ℝ} (hS : S.PosDef)
    (f : (X → ℝ) → ℝ) (hf : Continuous f) (x : X → ℝ) (hx : 0 < f x) :
    let μ := (volume : Measure (X → ℝ)).withDensity (fun u => ENNReal.ofReal (f u))
    let P := fun u => gauss S (A *ᵥ u)
    ∃ K : ℝ≥0∞, K < ∞ ∧ P x ≤ K • μ.bind P := by
  dsimp only
  let μ := (volume : Measure (X → ℝ)).withDensity (fun u => ENNReal.ofReal (f u))
  let P := fun u => gauss S (A *ᵥ u)
  have hP : Measurable P := by
    refine measurable_shifted_law (multivariateGaussian 0 S)
      (fun p : (X → ℝ) × EuclideanSpace ℝ Y => A *ᵥ p.1 + WithLp.ofLp p.2) ?_
    unfold mulVec dotProduct
    fun_prop
  have hcq : Continuous (fun u => quad S (A *ᵥ u)) := by
    unfold quad mulVec dotProduct
    fun_prop
  have hq0 : quad S (A *ᵥ (0 : X → ℝ)) = 0 := by simp [quad]
  have hnear : ∀ᶠ u in nhds (0 : X → ℝ), f x / 2 < f (x + u) ∧ quad S (A *ᵥ u) < 1 := by
    have hc : Continuous (fun u => f (x + u)) := hf.comp (continuous_const.add continuous_id)
    have h₁ := hc.continuousAt.eventually_const_lt (show f x / 2 < f (x + 0) by simpa using half_lt_self hx)
    have h₂ := hcq.continuousAt.eventually_lt_const (show quad S (A *ᵥ (0 : X → ℝ)) < 1 by rw [hq0]; norm_num)
    exact h₁.and h₂
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let B := Metric.ball (0 : X → ℝ) r
  let ν := (volume : Measure (X → ℝ)).restrict B
  let a := ENNReal.ofReal (2 * Real.exp (-(1 / 2)))
  let m := ENNReal.ofReal (f x / 2)
  have hνpos : ν univ ≠ 0 := by
    dsimp only [ν, B]
    rw [Measure.restrict_apply_univ]
    exact (Metric.measure_ball_pos volume _ hr).ne'
  have hνfin : ν univ ≠ ∞ := by
    dsimp only [ν, B]
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top.ne
  have ha0 : a ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have haF : a ≠ ∞ := ENNReal.ofReal_ne_top
  have hm0 : m ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hminor : m • ν.map (x + ·) ≤ μ :=
    ball_minorant f x (fun u hu => (hball hu).1.le)
  have hneg : MeasurePreserving (fun u : X → ℝ => -u) ν ν := by
    have hpre : (fun u : X → ℝ => -u) ⁻¹' B = B := by
      ext u
      simp only [B, mem_preimage, Metric.mem_ball, dist_zero_right, norm_neg]
    have h := (Measure.measurePreserving_neg (volume : Measure (X → ℝ))).restrict_preimage_emb
      (MeasurableEquiv.neg (X → ℝ)).measurableEmbedding B
    rwa [hpre] at h
  obtain ⟨c, hc, hgauss⟩ := gauss_density hS
  let D := m * (ν univ * a)
  have hD0 : D ≠ 0 := mul_ne_zero hm0 (mul_ne_zero hνpos ha0)
  have hDF : D ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hνfin haF)
  have hcompare : D • P x ≤ (2 : ℝ≥0∞) • μ.bind P := by
    apply Measure.le_intro
    intro s hs _
    let F (u : X → ℝ) := P (x + u) s
    have hF : Measurable F := ((Measure.measurable_coe hs).comp hP).comp
      (measurable_const.add measurable_id)
    have hpair (u : X → ℝ) (hu : u ∈ B) :
        a * P x s ≤ F u + F (-u) := by
      dsimp only [F, P]
      rw [hgauss, hgauss, hgauss]
      simp only [withDensity_apply _ hs]
      rw [← lintegral_const_mul' _ _ haF, ← lintegral_add_left (by
        unfold quad mulVec dotProduct
        fun_prop)]
      exact lintegral_mono fun y => gauss_pair A S c hc.le x u y (hball hu).2
    have hsum : (ν univ * a) * P x s ≤ 2 * ∫⁻ u, F u ∂ν := by
      rw [mul_assoc, mul_comm (ν univ), ← lintegral_const]
      calc
        (∫⁻ _ : X → ℝ, a * P x s ∂ν) ≤ ∫⁻ u, F u + F (-u) ∂ν :=
          lintegral_mono_ae ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono hpair)
        _ = 2 * ∫⁻ u, F u ∂ν := by
          rw [lintegral_add_left hF, hneg.lintegral_comp hF, two_mul]
    have hmap : ((ν.map (x + ·)).bind P) s = ∫⁻ u, F u ∂ν := by
      rw [Measure.bind_apply hs hP.aemeasurable]
      exact lintegral_map (f := fun u => P u s) (g := fun u => x + u)
        ((Measure.measurable_coe hs).comp hP) (measurable_const.add measurable_id)
    have hdom := bind_mono_left hminor hP
    rw [Measure.bind_smul _ _ hP.aemeasurable] at hdom
    have hset := hdom s
    rw [Measure.smul_apply, hmap] at hset
    simp only [Measure.smul_apply, smul_eq_mul] at hset ⊢
    calc
      D * P x s = m * ((ν univ * a) * P x s) := mul_assoc _ _ _
      _ ≤ m * (2 * ∫⁻ u, F u ∂ν) := by gcongr
      _ = 2 * (m * ∫⁻ u, F u ∂ν) := mul_left_comm _ _ _
      _ ≤ 2 * (μ.bind P) s := by gcongr
  refine ⟨D⁻¹ * 2, (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hD0) (by norm_num)).lt_top, ?_⟩
  have hs := smul_le_smul_left D⁻¹ hcompare
  rwa [smul_smul, ENNReal.inv_mul_cancel hD0 hDF, one_smul, smul_smul] at hs

private theorem gibbs_continuous_density {X : Type} [Fintype X] {H : (X → ℝ) → ℝ}
    (hH : Continuous H) (hD : HasGibbsDensity H) :
    ∃ f : (X → ℝ) → ℝ, Continuous f ∧ (∀ x, 0 < f x) ∧
      gibbsLaw H = volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
  let f (x : X → ℝ) := Real.exp (-H x) / ∫ y, Real.exp (-H y)
  exact ⟨f, hH.neg.rexp.div_const _, fun x => div_pos (Real.exp_pos _) hD.2, rfl⟩

end GaussianBound

end Dom

/-- The backward laws are probability measures dominated at each field by the earlier marginal. -/
public theorem chainDomination_of (h1 : Phi44.FlowDomain.Stmt) (h2 : Phi44.ChainConsistency.Stmt) :
    Phi44.ChainDomination.Stmt := by
  intro b Q M _ _ mass g hg
  let C := depthChain b Q M mass g
  have hH : ∀ j, Measurable (C.H j) := fun j => (Dom.continuous_flow h1 b Q M mass g hg j).measurable
  have hmarg (e : ℕ) (he : e ≤ C.M) :
      (C.extLaw (e + 1)).bind (C.stepLaw e he) = C.extLaw e :=
    Dom.bind_stepLaw C hH e he (h2 b Q M mass g hg e he)
  have hiter (e d : ℕ) (h : e + d ≤ C.M + 1) :
      Measurable (C.stepLawUp e d h) ∧
      (C.extLaw (e + d)).bind (C.stepLawUp e d h) = C.extLaw e ∧
      ∀ y, IsProbabilityMeasure (C.stepLawUp e d h y) := by
    induction d with
    | zero =>
      exact ⟨Measure.measurable_dirac, Measure.bind_dirac, fun _ => by
        rw [ObservationChain.stepLawUp]; infer_instance⟩
    | succ d ih =>
      have he : e + d ≤ C.M := by omega
      obtain ⟨hm, hb, hp⟩ := ih (by omega)
      have hk := Dom.measurable_stepLaw C hH (e + d) he
      simp only [ObservationChain.stepLawUp]
      refine ⟨(Measure.measurable_bind' hm).comp hk, ?_, ?_⟩
      · change (C.extLaw (e + d + 1)).bind (fun x => (C.stepLaw (e + d) he x).bind (C.stepLawUp e d (by omega))) = _
        rw [← Measure.bind_bind hk.aemeasurable hm.aemeasurable, hmarg, hb]
      · intro y
        have := (Dom.one_step h1 b Q M mass g hg (e + d) he y).1
        exact isProbabilityMeasure_bind hm.aemeasurable (Filter.Eventually.of_forall hp)
  dsimp only
  intro e d h y
  change e + (d + 1) ≤ C.M + 1 at h
  change IsProbabilityMeasure (C.stepLawUp e (d + 1) h y) ∧
    ∃ K : ℝ≥0∞, K < ∞ ∧ C.stepLawUp e (d + 1) h y ≤ K • C.extLaw e
  obtain ⟨hm, hb, _⟩ := hiter e d (by omega)
  have he : e + d ≤ M := by
    change e + (d + 1) ≤ M + 1 at h
    omega
  obtain ⟨_, K, hK, hbound⟩ := Dom.one_step h1 b Q M mass g hg (e + d) he y
  refine ⟨(hiter e (d + 1) h).2.2 y, K, hK, ?_⟩
  rw [ObservationChain.stepLawUp]
  refine (Dom.bind_mono_left hbound hm).trans ?_
  rw [Measure.bind_smul _ _ hm.aemeasurable, hb]

/-- The forward laws are probability measures dominated at each field by the later marginal. -/
public theorem forwardDomination_of (h1 : Phi44.FlowDomain.Stmt) (h2 : Phi44.ChainConsistency.Stmt)
    (h3 : Phi44.LiftLaw.Stmt) : Phi44.ForwardDomination.Stmt := by
  intro b Q M _ _ mass g hg
  let C := depthChain b Q M mass g
  have hH : ∀ j, Measurable (C.H j) := fun j => (Dom.continuous_flow h1 b Q M mass g hg j).measurable
  have hstep (e : ℕ) (he : e ≤ C.M) :
      (C.extLaw e).bind (C.stepForward e he) = C.extLaw (e + 1) :=
    Dom.bind_stepForward C hH e he (h2 b Q M mass g hg e he)
      (fun y => (Dom.one_step h1 b Q M mass g hg e he y).1)
  have hdensity (e : ℕ) (he : e ≤ M + 1) :
      ∃ f : TorusField (C.extSide e) → ℝ, Continuous f ∧ (∀ x, 0 < f x) ∧
        C.extLaw e = volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
    obtain ⟨hspin, _, hlevel, _⟩ := h1 b Q M mass g hg
    cases e with
    | zero =>
      have hc : Continuous (gibbsEnergy (levelSide Q b M 0) mass g) := by
        unfold gibbsEnergy torusGrad
        fun_prop
      exact Dom.gibbs_continuous_density hc hspin
    | succ j =>
      have hj : j ≤ M := by omega
      exact Dom.gibbs_continuous_density (Dom.continuous_flow h1 b Q M mass g hg j) (hlevel j hj)
  dsimp only
  intro e d h x
  change e + (d + 1) ≤ C.M + 1 at h
  change IsProbabilityMeasure (C.forwardLaw e (d + 1) h x) ∧
    ∃ K : ℝ≥0∞, K < ∞ ∧ C.forwardLaw e (d + 1) h x ≤ K • C.extLaw (e + (d + 1))
  have he : e ≤ M + 1 := by
    change e + (d + 1) ≤ M + 1 at h
    omega
  obtain ⟨f, hf, hfpos, hμ⟩ := hdensity e he
  obtain ⟨S, _, hS, hLaw⟩ := h3 C e (d + 1) h
  have hgLaw : C.forwardLaw e (d + 1) h = fun u => Dom.gauss S (C.meanMap e (d + 1) h *ᵥ u) :=
    funext hLaw
  have hb := (Dom.bind_forwardLaw C hstep e (d + 1) h).2
  rw [hμ, hgLaw] at hb
  rw [hgLaw]
  refine ⟨?_, ?_⟩
  · unfold Dom.gauss
    infer_instance
  · rw [← hb]
    exact Dom.gauss_mixture (C.meanMap e (d + 1) h) (hS (Nat.succ_pos d)) f hf x (hfpos x)

end Phi44.Proofs
