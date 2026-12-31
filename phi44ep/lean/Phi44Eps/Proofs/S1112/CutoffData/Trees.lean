module

public import Phi44Eps.Defs.S7.Shapes
public import Phi44Eps.Defs.S1112.SignedMeasures
public import Phi44Eps.Statements.S7.FlowStatements
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Abel
import Phi44Eps.Proofs.S7.Series.Decay
import Phi44Eps.Proofs.S7.Series.Shape
import Phi44Eps.Proofs.S7.Running.Sums

/-!
# The trees `Π_R`, `Π_R^B` as images of product measures

Paper `paper/phi44eps.tex`, lines 1856–1866. The weights `starShape`, `pairShape` of Section 7 with the edges `P_R` are those of the measures `starConfig`, `pairConfig` of Section 12 with the law `P_R`: a sum over the
configurations modulo translations and over the positions of the centres is a sum over the displacements.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.CutoffData

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- The law of weights `G_R/χ_R` on `ℤ³`. -/
private noncomputable def siteLaw (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : Measure Site := Measure.sum fun x => ENNReal.ofReal (profileWeight ε g lam R x) • Measure.dirac x

private theorem siteLaw_prob (H : ShapeSeriesConverge ε g lam R) : IsProbabilityMeasure (siteLaw ε g lam R) := by
  constructor
  rw [siteLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg H.profile.1 H.profile.2.summable, H.profile.2.tsum_eq, ENNReal.ofReal_one]

private theorem siteLaw_singleton (x : Site) : siteLaw ε g lam R {x} = ENNReal.ofReal (profileWeight ε g lam R x) := by
  rw [siteLaw, Measure.sum_apply _ (measurableSet_singleton x), tsum_eq_single x fun y hy => by simp [hy]]
  simp

private theorem measurable_scaled (R : ℝ) : Measurable (scaledSite R) := .of_discrete

private theorem profile_eq_map : runningProfile ε g lam R = (siteLaw ε g lam R).map (scaledSite R) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_runningProfile, lintegral_map hf (measurable_scaled R), siteLaw, lintegral_sum_measure]
  simp [lintegral_smul_measure]

/-- `P_R` is a probability measure. -/
theorem runningProfile_prob (H : ShapeSeriesConverge ε g lam R) : IsProbabilityMeasure (runningProfile ε g lam R) := by
  have hprob := siteLaw_prob H
  rw [profile_eq_map]
  infer_instance

private theorem pi_eq_map (H : ShapeSeriesConverge ε g lam R) (m : ℕ) :
    Measure.pi (fun _ : Fin m => runningProfile ε g lam R) = (Measure.pi fun _ : Fin m => siteLaw ε g lam R).map fun v i => scaledSite R (v i) := by
  have hprob := siteLaw_prob H
  rw [Measure.pi_map_pi fun _ => (measurable_scaled R).aemeasurable, profile_eq_map]

private theorem hasSum_countable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ) :
    HasSum (fun x => μ.real {x} * f x) (∫ x, f x ∂μ) := by
  have h := hf
  rw [← Measure.sum_smul_dirac μ] at h
  have h1 := hasSum_integral_measure h
  rw [Measure.sum_smul_dirac] at h1
  refine h1.congr_fun fun x => ?_
  rw [integral_smul_measure, integral_dirac, measureReal_def, smul_eq_mul]

private theorem scaled_sub (R : ℝ) (x y : Site) : scaledSite R (x - y) = scaledSite R x - scaledSite R y := by
  ext k
  simp [scaledSite, siteToSpace, mul_sub]

private theorem scaled_add (R : ℝ) (x y : Site) : scaledSite R (x + y) = scaledSite R x + scaledSite R y := by
  ext k
  simp [scaledSite, siteToSpace, mul_add]

variable {m : ℕ}

private def pin (x : Fin (m + 1) → Site) : PinnedFamily Site (m + 1) :=
  ⟨fun i => x i - x 0, fun i hi => by
    have h : i = 0 := Fin.ext hi
    simp [h]⟩

private theorem pinned_zero (x : PinnedFamily Site (m + 1)) : x.1 0 = 0 := x.2 0 rfl

private theorem pinConfig_scaled (x : Fin (m + 1) → Site) : pinConfig (fun i => scaledSite R (x i)) = fun i => scaledSite R ((pin x).1 i) := by
  funext i
  simp only [pinConfig, pin, scaled_sub]

/-- The displacements against the configuration and the position of its centre. -/
private def starIndex : (Fin (m + 1) → Site) ≃ PinnedFamily Site (m + 1) × Site where
  toFun y := (pin y, -y 0)
  invFun k := fun i => k.1.1 i - k.2
  left_inv y := by funext i; simp [pin]
  right_inv k := by
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) ?_
    · simp [pin, pinned_zero]
    · simp [pinned_zero]

/-- The integral against the law of points that hang on one centre, as a sum over the lattice configurations. -/
theorem hasSum_star (H : ShapeSeriesConverge ε g lam R) {f : (Fin (m + 1) → Space) → ℝ} (hf : Continuous f)
    (hi : Integrable (fun z => f (pinConfig z)) (Measure.pi fun _ : Fin (m + 1) => runningProfile ε g lam R)) :
    HasSum (fun x : PinnedFamily Site (m + 1) => starShape (fun _ => profileWeight ε g lam R) x.1 * f fun i => scaledSite R (x.1 i))
      (∫ z, f z ∂starConfig fun _ : Fin (m + 1) => runningProfile ε g lam R) := by
  have hprob := siteLaw_prob H
  have hp : Measurable (pinConfig : (Fin (m + 1) → Space) → _) := by unfold pinConfig; fun_prop
  have hc : Continuous fun z : Fin (m + 1) → Space => f (pinConfig z) := hf.comp (by unfold pinConfig; fun_prop)
  have hs : Measurable fun (v : Fin (m + 1) → Site) i => scaledSite R (v i) := .of_discrete
  rw [pi_eq_map H, integrable_map_measure hc.aestronglyMeasurable hs.aemeasurable] at hi
  have h1 := hasSum_countable hi
  rw [starConfig, integral_map hp.aemeasurable hf.aestronglyMeasurable, pi_eq_map H, integral_map hs.aemeasurable hc.aestronglyMeasurable]
  rw [← starIndex.symm.hasSum_iff] at h1
  have h2 := h1.prod_fiberwise fun x => (h1.summable.prod_factor x).hasSum
  refine h2.congr_fun fun x => ?_
  rw [starShape, ← tsum_mul_right]
  refine tsum_congr fun u => ?_
  have h3 : pin (starIndex.symm (x, u)) = x := congrArg Prod.fst (starIndex.apply_symm_apply (x, u))
  simp only [Function.comp_apply, pinConfig_scaled, h3]
  congr 1
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [siteLaw_singleton, ENNReal.toReal_ofReal (H.profile.1 _)]
  rfl

/-- The points that hang on two centres with the difference `y`. -/
private def pairPoints (B : Finset (Fin (m + 1))) (y : (Fin (m + 1) → Site) × Site) : Fin (m + 1) → Site := fun i => y.1 i + if i ∈ B then 0 else y.2

/-- The displacements against the configuration and the positions of its two centres. -/
private def pairIndex (B : Finset (Fin (m + 1))) : (Fin (m + 1) → Site) × Site ≃ PinnedFamily Site (m + 1) × Site × Site where
  toFun y := (pin (pairPoints B y), -pairPoints B y 0, y.2 - pairPoints B y 0)
  invFun k := (fun i => k.1.1 i - if i ∈ B then k.2.1 else k.2.2, k.2.2 - k.2.1)
  left_inv y := by
    refine Prod.ext (funext fun i => ?_) (by simp)
    simp only [pin]
    nth_rw 1 [pairPoints]
    split_ifs <;> abel
  right_inv k := by
    have h (i : Fin (m + 1)) : pairPoints B (fun i => k.1.1 i - if i ∈ B then k.2.1 else k.2.2, k.2.2 - k.2.1) i = k.1.1 i - k.2.1 := by
      simp only [pairPoints]
      split_ifs <;> abel
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Prod.ext ?_ ?_)
    · simp only [pin, h, pinned_zero]; abel
    · simp only [h, pinned_zero]; abel
    · simp only [h, pinned_zero]; abel

/-- The integral against the law of points that hang on two centres, as a sum over the lattice configurations. -/
theorem hasSum_pair (H : ShapeSeriesConverge ε g lam R) (B : Finset (Fin (m + 1))) {f : (Fin (m + 1) → Space) → ℝ} (hf : Continuous f) {A : ℝ} (hA : ∀ z, |f z| ≤ A) :
    HasSum (fun x : PinnedFamily Site (m + 1) => pairShape B (profileWeight ε g lam R) (fun _ => profileWeight ε g lam R) x.1 * f fun i => scaledSite R (x.1 i))
      (∫ z, f z ∂pairConfig (runningProfile ε g lam R) B) := by
  have hprob := siteLaw_prob H
  let T : (Fin (m + 1) → Space) × Space → Fin (m + 1) → Space := fun p => pinConfig fun i => p.1 i + if i ∈ B then 0 else p.2
  have hT : Continuous T := by
    have h (i : Fin (m + 1)) : Continuous fun p : (Fin (m + 1) → Space) × Space => p.1 i + if i ∈ B then 0 else p.2 := by split_ifs <;> fun_prop
    exact continuous_pi fun i => (h i).sub (h 0)
  have hs : Measurable fun (v : Fin (m + 1) → Site) i => scaledSite R (v i) := .of_discrete
  have hs2 : Measurable (Prod.map (fun (v : Fin (m + 1) → Site) i => scaledSite R (v i)) (scaledSite R)) := .of_discrete
  have hm : (Measure.pi fun _ : Fin (m + 1) => runningProfile ε g lam R).prod (runningProfile ε g lam R) =
      ((Measure.pi fun _ : Fin (m + 1) => siteLaw ε g lam R).prod (siteLaw ε g lam R)).map (Prod.map (fun v i => scaledSite R (v i)) (scaledSite R)) := by
    rw [pi_eq_map H, profile_eq_map, Measure.map_prod_map _ _ hs (measurable_scaled R)]
  have hi : Integrable (fun y => f (T (Prod.map (fun (v : Fin (m + 1) → Site) i => scaledSite R (v i)) (scaledSite R) y)))
      ((Measure.pi fun _ : Fin (m + 1) => siteLaw ε g lam R).prod (siteLaw ε g lam R)) :=
    .of_bound (Measurable.of_discrete).aestronglyMeasurable A (.of_forall fun _ => hA _)
  have h1 := hasSum_countable hi
  change HasSum _ (∫ z, f z ∂((Measure.pi fun _ : Fin (m + 1) => runningProfile ε g lam R).prod (runningProfile ε g lam R)).map T)
  rw [integral_map hT.measurable.aemeasurable hf.aestronglyMeasurable, hm,
    integral_map (f := fun y => f (T y)) hs2.aemeasurable (hf.comp hT).aestronglyMeasurable]
  rw [← (pairIndex B).symm.hasSum_iff] at h1
  have h2 := h1.prod_fiberwise fun x => (h1.summable.prod_factor x).hasSum
  refine h2.congr_fun fun x => ?_
  rw [pairShape, ← tsum_mul_right]
  refine tsum_congr fun u => ?_
  have h3 : pin (pairPoints B ((pairIndex B).symm (x, u))) = x := congrArg Prod.fst ((pairIndex B).apply_symm_apply (x, u))
  have h4 (y : (Fin (m + 1) → Site) × Site) : T (Prod.map (fun (v : Fin (m + 1) → Site) i => scaledSite R (v i)) (scaledSite R) y) = fun i => scaledSite R ((pin (pairPoints B y)).1 i) := by
    rw [← pinConfig_scaled]
    refine congrArg pinConfig (funext fun i => ?_)
    simp only [pairPoints, Prod.map_fst, Prod.map_snd]
    split_ifs <;> simp [scaled_add]
  simp only [Function.comp_apply, h4, h3]
  congr 1
  rw [measureReal_def, ← Prod.mk.eta (p := (pairIndex B).symm (x, u)), ← Set.singleton_prod_singleton, Measure.prod_prod, Measure.pi_singleton, ENNReal.toReal_mul, ENNReal.toReal_prod,
    siteLaw_singleton, ENNReal.toReal_ofReal (H.profile.1 _), mul_comm]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [siteLaw_singleton, ENNReal.toReal_ofReal (H.profile.1 _)]
  rfl

/-- The integral against `μ_{n,R}` as a sum over the lattice configurations. -/
theorem hasSum_shape (H : ShapeSeriesConverge ε g lam R) (hR : 0 < R) {n : ℕ} (hn : 1 ≤ n) {f : (Fin (2 * n) → Space) → ℝ} (hf : Continuous f) (hi : Integrable f (runningShape ε g lam R n)) :
    HasSum (fun x : PinnedFamily Site (2 * n) => shapeWeight ε g lam R x.1 * f fun i => scaledSite R (x.1 i)) (∫ z, f z ∂runningShape ε g lam R n) := by
  refine (hasSum_integral_measure hi).congr_fun fun x => ?_
  have h0 : 0 ≤ R ^ (n * alphaExp ε - 3 * (n - 1)) / cutChi ε g lam R ^ (2 * n) * signedCumulant (cutLaw ε g lam R 0) x.1 :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg hR.le _) (pow_nonneg H.chi_pos.le _)) ((H.shape n hn).1 x.1)
  rw [integral_smul_measure, integral_dirac' _ _ hf.stronglyMeasurable, ENNReal.toReal_ofReal h0, smul_eq_mul, shapeWeight_fin]

/-- The total mass of `μ_{1,R} = P_R/χ̄_R` (line 3417). -/
theorem runningShape_one_mass (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    runningShape ε g lam R 1 Set.univ = ENNReal.ofReal (scaledChi ε g lam R)⁻¹ := by
  have H := shapeSeries ε g lam R hp hR hχ
  have hb : Function.Bijective FlowSeries.pinnedPair := by
    refine ⟨FlowSeries.pinnedPair_injective, fun x => ⟨x.1 (1 : Fin 2), Subtype.ext (funext fun i => ?_)⟩⟩
    change Fin 2 at i
    fin_cases i
    · exact (x.2 (0 : Fin 2) rfl).symm
    · rfl
  have h0 : 0 ≤ (scaledChi ε g lam R)⁻¹ := inv_nonneg.2 (mul_nonneg (Real.rpow_nonneg hR.le _) H.chi_pos.le)
  have e1 (z : Site) : shapeWeight ε g lam R (FlowSeries.pinnedPair z).1 = (scaledChi ε g lam R)⁻¹ * profileWeight ε g lam R z := by
    have h1 : signedCumulant (cutLaw ε g lam R 0) (FlowSeries.pinnedPair z).1 = twoPoint (cutLaw ε g lam R 0) z :=
      (FlowRunning.cumulant_pair hp hR _).trans rfl
    have h2 := H.chi_pos.ne'
    have h3 := (Real.rpow_pos_of_pos hR (alphaExp ε)).ne'
    have h4 : (((1 : ℕ) : ℝ) * alphaExp ε - 3 * (((1 : ℕ) : ℝ) - 1)) = alphaExp ε := by push_cast; ring
    rw [shapeWeight_fin, h1, h4, profileWeight, scaledChi, Real.rpow_neg hR.le]
    field_simp
    ring
  rw [← lintegral_one, lintegral_runningShape, ← (Equiv.ofBijective _ hb).tsum_eq]
  calc _ = ∑' z, ENNReal.ofReal ((scaledChi ε g lam R)⁻¹ * profileWeight ε g lam R z) := tsum_congr fun z => by
        change ENNReal.ofReal (shapeWeight ε g lam R (FlowSeries.pinnedPair z).1) * 1 = _
        rw [e1, mul_one]
    _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg h0 (H.profile.1 z)) (H.profile.2.summable.mul_left _), tsum_mul_left, H.profile.2.tsum_eq, mul_one]

end Phi44Eps.Proofs.CutoffData
