module

public import Phi44Eps.Proofs.Foundations.TwoSided.Limit
public import Mathlib.Probability.HasLaw
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The solution on the whole time axis: almost sure convergence and the law

Paper `paper/phi44eps.tex`, line 8398. The solution which starts at the time `-n` from a field with the law `e^{-U}`, independent of the noise, has this law at every later time (`hasLaw_traj`). So the means of
`‖traj (n+1) (-n) - u‖` are bounded, the numbers `e^{-cn} ‖traj (n+1) (-n) - u‖` are almost surely summable (`ae_isGood`), and the limit has the law `e^{-U}` (`hasLaw_limit`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Matrix Topology

namespace Phi44Eps.Proofs.TwoSided

open Reversible Reversible.Wiener

/-- A white noise on a probability space is a white noise on every larger one. -/
public theorem isSiteNoise_comp {X Ω Ω' : Type*} [Finite X] [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q] {g : Ω → Ω'}
    (hg : MeasurePreserving g P Q) {W : X → ℝ≥0 → Ω' → ℝ} (hW : IsSiteNoise W Q) (hm : ∀ x t, Measurable (W x t)) : IsSiteNoise (fun x t ω => W x t (g ω)) P where
  brownian x := ⟨⟨fun I => ((hW.brownian x).hasLaw I).fun_comp hg.hasLaw⟩, hg.quasiMeasurePreserving.ae (hW.brownian x).cont⟩
  indep := by
    have := Fintype.ofFinite X
    have h1 (x : X) : Measurable fun ω t => W x t ω := measurable_pi_iff.2 fun t => hm x t
    have h2 := (iIndepFun_iff_map_fun_eq_pi_map fun x => (h1 x).aemeasurable).1 hW.indep
    refine (iIndepFun_iff_map_fun_eq_pi_map fun x => ((h1 x).comp hg.measurable).aemeasurable).2 ?_
    have h3 (x : X) : P.map ((fun ω t => W x t ω) ∘ g) = Q.map fun ω t => W x t ω := by
      rw [← hg.map_eq, Measure.map_map (h1 x) hg.measurable]
    rw [funext h3]
    refine Eq.trans ?_ h2
    rw [← hg.map_eq, Measure.map_map (measurable_pi_iff.2 h1) hg.measurable]
    rfl

variable {X : Type} [Fintype X] [DecidableEq X] {B : Matrix X X ℝ} {U : (X → ℝ) → ℝ} {S : ℝ≥0 → (X → ℝ) → WienerPath X → X → ℝ} {c : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → (X → ℝ) × WienerPath (X ⊕ X)}

omit [IsProbabilityMeasure P] in
public theorem hasLaw_traj (h : IsStableFlow B U S c) (hU : IsGibbsEnergy U) (hZ : MeasurePreserving Z P ((gibbsMeasure U).prod (wienerMeasure (X ⊕ X)))) (n : ℕ) (t : ℝ) :
    HasLaw (fun ω => traj S (Z ω).1 (Z ω).2 n t) (gibbsMeasure U) P := by
  have hp := hU.isProbabilityMeasure
  have h1 : MeasurePreserving (after (-n) : WienerPath (X ⊕ X) → WienerPath X) (wienerMeasure (X ⊕ X)) (wienerMeasure X) := ⟨measurable_after _, map_after _⟩
  have h2 : MeasurePreserving (fun p : (X → ℝ) × WienerPath X => S (t + n).toNNReal p.1 p.2) ((gibbsMeasure U).prod (wienerMeasure X)) (gibbsMeasure U) := ⟨h.measurable _, h.invariant _⟩
  exact (h2.comp (((MeasurePreserving.id (gibbsMeasure U)).prod h1).comp hZ)).hasLaw

omit [IsProbabilityMeasure P] in
/-- The solutions converge for almost every path. -/
public theorem ae_isGood (h : IsStableFlow B U S c) (hU : IsGibbsEnergy U) (hZ : MeasurePreserving Z P ((gibbsMeasure U).prod (wienerMeasure (X ⊕ X)))) :
    ∀ᵐ ω ∂P, IsGood S c (Z ω).1 (Z ω).2 := by
  have hp := hU.isProbabilityMeasure
  let M : ℝ≥0∞ := ∫⁻ φ, ‖φ‖ₑ ∂gibbsMeasure U
  have hM : M ≠ ∞ := by
    have h1 := hU.moments 1
    simp only [pow_one] at h1
    have h2 : Integrable (fun φ : X → ℝ => φ) (gibbsMeasure U) := (integrable_norm_iff measurable_id.aestronglyMeasurable).1 h1
    exact h2.hasFiniteIntegral.ne
  have hZ1 : HasLaw (fun ω => (Z ω).1) (gibbsMeasure U) P := (measurePreserving_fst.comp hZ).hasLaw
  let a : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (Real.exp (-c * n)) * ‖traj S (Z ω).1 (Z ω).2 (n + 1) (-n) - (Z ω).1‖ₑ
  have hmt (n : ℕ) : Measurable fun ω => traj S (Z ω).1 (Z ω).2 (n + 1) (-n) := (measurable_traj h (n + 1) (-n)).comp hZ.measurable
  have hm1 : Measurable fun ω => (Z ω).1 := measurable_fst.comp hZ.measurable
  have ha (n : ℕ) : Measurable (a n) := ((hmt n).sub hm1).enorm.const_mul _
  have hlaw {Y : Ω → X → ℝ} (hY : HasLaw Y (gibbsMeasure U) P) : ∫⁻ ω, ‖Y ω‖ₑ ∂P = M := hY.lintegral_comp (f := fun φ => ‖φ‖ₑ) measurable_enorm.aemeasurable
  have hb (n : ℕ) : ∫⁻ ω, a n ω ∂P ≤ ENNReal.ofReal (Real.exp (-c * n)) * (M + M) := by
    have hmd : Measurable fun ω => ‖traj S (Z ω).1 (Z ω).2 (n + 1) (-n) - (Z ω).1‖ₑ := ((hmt n).sub hm1).enorm
    simp only [a]
    rw [lintegral_const_mul _ hmd]
    refine mul_le_mul_right ?_ _
    calc
      _ ≤ ∫⁻ ω, (‖traj S (Z ω).1 (Z ω).2 (n + 1) (-n)‖ₑ + ‖(Z ω).1‖ₑ) ∂P := lintegral_mono fun ω => enorm_sub_le
      _ = M + M := by rw [lintegral_add_left (hmt n).enorm, hlaw (hasLaw_traj h hU hZ (n + 1) (-n)), hlaw hZ1]
  have hs : ∑' n : ℕ, ENNReal.ofReal (Real.exp (-c * n)) ≠ ∞ := by
    refine Summable.tsum_ofReal_ne_top ?_
    have h1 := Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 h.pos)
    exact h1.congr fun n => by rw [mul_comm]
  have hfin : ∫⁻ ω, ∑' n, a n ω ∂P ≠ ∞ := by
    rw [lintegral_tsum fun n => (ha n).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top hs (ENNReal.add_ne_top.2 ⟨hM, hM⟩)
  filter_upwards [ae_lt_top (Measurable.tsum ha) hfin] with ω hω
  refine (ENNReal.summable_toReal hω.ne).congr fun n => ?_
  simp only [a]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, toReal_enorm]

public theorem hasLaw_limit (h : IsStableFlow B U S c) (hU : IsGibbsEnergy U) (hZ : MeasurePreserving Z P ((gibbsMeasure U).prod (wienerMeasure (X ⊕ X)))) (t : ℝ) :
    HasLaw (fun ω => limit S (Z ω).1 (Z ω).2 t) (gibbsMeasure U) P := by
  have hp := hU.isProbabilityMeasure
  have hm : Measurable fun ω => limit S (Z ω).1 (Z ω).2 t := (measurable_limit h t).comp hZ.measurable
  have ht (n : ℕ) := hasLaw_traj h hU hZ n t
  have h1 := tendstoInDistribution_of_ae_tendsto (l := atTop) (fun n => (ht n).aemeasurable) hm.aemeasurable
    (by filter_upwards [ae_isGood h hU hZ] with ω hω using tendsto_limit h hU.contDiff hω t)
  let v : ProbabilityMeasure (X → ℝ) := ⟨gibbsMeasure U, hp⟩
  let l : ProbabilityMeasure (X → ℝ) := ⟨P.map fun ω => limit S (Z ω).1 (Z ω).2 t, (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance⟩
  have h2 : Tendsto (fun _ : ℕ => v) atTop (𝓝 l) := h1.tendsto.congr fun n => Subtype.ext (ht n).map_eq
  have h3 : l = v := tendsto_nhds_unique h2 tendsto_const_nhds
  exact ⟨hm.aemeasurable, congrArg Subtype.val h3⟩

/-- The three facts for a field and a noise which are given separately. -/
public theorem limit_facts (h : IsStableFlow B U S c) (hU : IsGibbsEnergy U) {Z₁ : Ω → X → ℝ} {Z₂ : Ω → WienerPath (X ⊕ X)}
    (hZ : MeasurePreserving (fun ω => (Z₁ ω, Z₂ ω)) P ((gibbsMeasure U).prod (wienerMeasure (X ⊕ X)))) :
    (∀ t, Measurable fun ω => limit S (Z₁ ω) (Z₂ ω) t) ∧ (∀ᵐ ω ∂P, IsGood S c (Z₁ ω) (Z₂ ω)) ∧ ∀ t, HasLaw (fun ω => limit S (Z₁ ω) (Z₂ ω) t) (gibbsMeasure U) P := by
  have h1 := ae_isGood h hU hZ
  exact ⟨fun t => (measurable_limit h t).comp hZ.measurable, h1, fun t => hasLaw_limit h hU hZ t⟩

end Phi44Eps.Proofs.TwoSided
