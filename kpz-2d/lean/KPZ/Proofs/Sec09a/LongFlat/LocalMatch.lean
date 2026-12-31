module

public import KPZ.Proofs.Sec09a.LongFlat.LatticeTest
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec09a.LongFlat.CoordinateTails
import KPZ.Proofs.Foundations.Measurability.PathMass
import KPZ.Proofs.Foundations.TwoEnded.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Match probability for the local tests

The union bound over the four position and velocity coordinates and the deterministic lists
used in Step 1 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.LongFlat

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- The fixed-endpoint mass is positive and finite, and its height is its real logarithm. -/
theorem fixedEndpointMass (hd : 0 < d) (hv : 0 ≤ v)
    (hξ : IsRegularWhiteNoise ⊤ ξ P) {T : ℝ} (hT : 2 ≤ T) :
    ∀ᵐ ω ∂P, 0 < twoEndedMass η d v ξ 0 T 0 0 ω ∧
      twoEndedMass η d v ξ 0 T 0 0 ω < ⊤ ∧
      Real.log (twoEndedMass η d v ξ 0 T 0 0 ω).toReal = twoEndedHeight η d v ξ 0 T 0 0 ω := by
  filter_upwards [(Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise
    0 T (by simpa only [zero_add] using hT)).1] with ω hω
  rw [hω 0 0, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  exact ⟨ENNReal.ofReal_pos.2 (Real.exp_pos _), ENNReal.ofReal_lt_top, rfl⟩

/-- The probability and first marginal of the law sampled from the fixed-endpoint height. -/
theorem heightSampledLawProb (hd : 0 < d) (hv : 0 ≤ v)
    (hξ : IsRegularWhiteNoise ⊤ ξ P) {T : ℝ} (hT : 2 ≤ T) :
    IsProbabilityMeasure (heightSampledLaw η d v P ξ T) ∧
      (heightSampledLaw η d v P ξ T).map Prod.fst = P := by
  let ν : Kernel Ω (Plane × Plane) := Kernel.const Ω (Measure.dirac (0, 0))
  have hm := (pathMassMeasurability η d v ⊤ hd hv le_top Ω P ξ hξ 0 T
    (by linarith) (Set.Icc (0 + 1) (T - 1)) measurableSet_Icc ν inferInstance 1
    measurable_const).2
  have hp : ∀ᵐ ω ∂P, pathMass η d v ξ (Set.Icc (0 + 1) (T - 1)) 0 T ν 1 ω ≠ 0 ∧
      pathMass η d v ξ (Set.Icc (0 + 1) (T - 1)) 0 T ν 1 ω ≠ ⊤ := by
    rw [← mass_eq_pathMass]
    filter_upwards [fixedEndpointMass (η := η) hd hv hξ hT] with ω hω
    exact ⟨hω.1.ne', hω.2.1.ne⟩
  have hrs := hm hp
  simpa only [heightSampledLaw, ν, zero_add, sampledLaw_eq_pathSampledLaw]
    using And.intro hrs.1 hrs.2.1

/-- The lattice points used by the local test include a match with probability at least one half. -/
theorem localTestMatchProbability (htails : SampledPathTails.Stmt) :
    ∃ D : ℝ, 1 ≤ D ∧
    ∀ (η : Mollifier) (d v : ℝ), 0 < d → 0 < v →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ T j : ℝ, 1 ≤ j → 2 * j ≤ T →
    let A := twoEndedGrowthSize η d v P ξ T
    let m₁ := ⌊D * Real.sqrt A * Real.sqrt (2 * j) + 1 / 2⌋
    let m₂ := ⌊D * Real.sqrt A * Real.sqrt 2 + 1 / 2⌋
    (1 / 2 : ℝ) ≤ (heightSampledLaw η d v P ξ T).real
      {p | ∃ z ∈ (latticeBox m₁).product (latticeBox m₂),
        ‖(4 : ℝ)⁻¹ • ((3 : ℝ) • p.2 (j + 1 / 4) + p.2 (j + 3 / 4)) - latticePoint z.1‖ ≤ 1 ∧
        ‖(2 : ℝ) • (p.2 (j + 3 / 4) - p.2 (j + 1 / 4)) - latticePoint z.2‖ ≤ 1} := by
  obtain ⟨C, c, hC, hc, h⟩ := localTestCoordinateTails htails
  let D := Real.sqrt ((Real.log (8 * C + 1) + c) / c)
  have hcLog : 0 ≤ Real.log (8 * C + 1) := Real.log_nonneg (by linarith)
  have hDsq : D ^ 2 = (Real.log (8 * C + 1) + c) / c :=
    Real.sq_sqrt (div_nonneg (by linarith) hc.le)
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hD : 1 ≤ D := by
    have hu : 1 ≤ (Real.log (8 * C + 1) + c) / c := (le_div_iff₀ hc).2 (by linarith)
    nlinarith only [hu, hDsq, hD0]
  have htail : C * Real.exp (-c * D ^ 2) ≤ 1 / 8 := by
    have he : -c * D ^ 2 ≤ -Real.log (8 * C + 1) := by
      rw [hDsq, neg_mul, ← mul_div_assoc, mul_div_cancel_left₀ _ hc.ne']
      linarith
    have hb := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hC.le
    rw [Real.exp_neg, Real.exp_log (by linarith : 0 < 8 * C + 1)] at hb
    exact hb.trans (by rw [← div_eq_mul_inv]; apply (div_le_iff₀ (by linarith)).2; linarith)
  refine ⟨D, hD, ?_⟩
  intro η d v hd hv Ω _ P _ ξ hξ T j hj hT
  let μ := heightSampledLaw η d v P ξ T
  have : IsProbabilityMeasure μ := (heightSampledLawProb (η := η) hd hv.le hξ (by linarith)).1
  let A := twoEndedGrowthSize η d v P ξ T
  let R₁ := D * Real.sqrt A * Real.sqrt (2 * j)
  let R₂ := D * Real.sqrt A * Real.sqrt 2
  let X₁ (p : Ω × Path) : Plane :=
    (4 : ℝ)⁻¹ • ((3 : ℝ) • p.2 (j + 1 / 4) + p.2 (j + 3 / 4))
  let X₂ (p : Ω × Path) : Plane := (2 : ℝ) • (p.2 (j + 3 / 4) - p.2 (j + 1 / 4))
  let E₁ (i : Fin 2) := {p | R₁ < |X₁ p i|}
  let E₂ (i : Fin 2) := {p | R₂ < |X₂ p i|}
  have hx₁ (p : Ω × Path) (i : Fin 2) :
      X₁ p i = (3 / 4 : ℝ) * p.2 (j + 1 / 4) i + (1 / 4 : ℝ) * p.2 (j + 3 / 4) i := by
    simp only [X₁, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  have hx₂ (p : Ω × Path) (i : Fin 2) :
      X₂ p i = (-2 : ℝ) * p.2 (j + 1 / 4) i + 2 * p.2 (j + 3 / 4) i := by
    simp only [X₂, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have hE (i : Fin 2) : μ.real (E₁ i) ≤ 1 / 8 ∧ μ.real (E₂ i) ≤ 1 / 8 := by
    have hh := h η d v hd hv Ω P ξ hξ T j hj hT i D hD0
    have h₁ : μ (E₁ i) ≤ ENNReal.ofReal (1 / 8) := by
      simpa only [E₁, hx₁] using hh.1.trans (ENNReal.ofReal_le_ofReal htail)
    have h₂ : μ (E₂ i) ≤ ENNReal.ofReal (1 / 8) := by
      simpa only [E₂, hx₂] using hh.2.trans (ENNReal.ofReal_le_ofReal htail)
    exact ⟨by simpa [Measure.real] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁,
      by simpa [Measure.real] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h₂⟩
  let E := (E₁ 0 ∪ E₁ 1) ∪ (E₂ 0 ∪ E₂ 1)
  have hEm : MeasurableSet E := by
    have hM (u : ℝ) (i : Fin 2) : Measurable (fun p : Ω × Path => p.2 u i) :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i (𝕜 := ℝ)).continuous.measurable.comp
        ((ContinuousMap.measurable_eval u).comp measurable_snd)
    have hm₁ (i : Fin 2) : MeasurableSet (E₁ i) := by
      simp only [E₁, hx₁]
      exact measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (((hM _ i).const_mul _).add ((hM _ i).const_mul _)))
    have hm₂ (i : Fin 2) : MeasurableSet (E₂ i) := by
      simp only [E₂, hx₂]
      exact measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (((hM _ i).const_mul _).add ((hM _ i).const_mul _)))
    exact ((hm₁ 0).union (hm₁ 1)).union ((hm₂ 0).union (hm₂ 1))
  have hEmass : μ.real E ≤ 1 / 2 := by
    have hU₁ := measureReal_union_le (μ := μ) (E₁ 0) (E₁ 1)
    have hU₂ := measureReal_union_le (μ := μ) (E₂ 0) (E₂ 1)
    have hU := measureReal_union_le (μ := μ) (E₁ 0 ∪ E₁ 1) (E₂ 0 ∪ E₂ 1)
    change μ.real E ≤ 1 / 2
    linarith only [hU, hU₁, hU₂, (hE 0).1, (hE 0).2, (hE 1).1, (hE 1).2]
  have hcomp : 1 / 2 ≤ μ.real Eᶜ := by
    rw [measureReal_compl hEm, probReal_univ]
    linarith
  refine hcomp.trans (measureReal_mono ?_)
  intro p hp
  have hp₁ (i : Fin 2) : |X₁ p i| ≤ R₁ := by
    apply le_of_not_gt
    intro hi
    apply hp
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
  have hp₂ (i : Fin 2) : |X₂ p i| ≤ R₂ := by
    apply le_of_not_gt
    intro hi
    apply hp
    fin_cases i
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  obtain ⟨x, hx, hdistx⟩ := exists_latticeMatch hp₁
  obtain ⟨y, hy, hdisty⟩ := exists_latticeMatch hp₂
  exact ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, hdistx, hdisty⟩

end KPZ.LongFlat
