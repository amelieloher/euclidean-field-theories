module

public import Phi44Eps.Statements.Foundations.FndB.Coupling
import Phi44Eps.Proofs.Foundations.OrderedCoupling.Transport
import Phi44Eps.Proofs.S5.Field.Monotone
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability

/-!
# An ordered coupling of all fields

The target is `orderedCoupling` (paper `paper/phi44eps.tex`, line 6119; it replaces the theorem of Strassen). The weights `exp(½⟨φ,Jφ⟩ + ⟨h,φ⟩)` of a ferromagnet satisfy the
condition of `exists_orderedCoupling_pi`, since the exponent is supermodular and `⟨h' - h, ψ⟩ ≤ ⟨h' - h, φ ⊔ ψ⟩` for `h ≤ h'`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

private theorem ferroExponent_ordered {X : Type*} [Fintype X] {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) {h h' : X → ℝ} (hh : h ≤ h') (φ ψ : X → ℝ) :
    ferroExponent J h φ + ferroExponent J h' ψ ≤ ferroExponent J h (φ ⊓ ψ) + ferroExponent J h' (φ ⊔ ψ) := by
  have e (χ : X → ℝ) : ferroExponent J h' χ = ferroExponent J h χ + ∑ x, (h' x - h x) * χ x := by
    simp only [ferroExponent, sub_mul, Finset.sum_sub_distrib]
    ring
  have h1 : ∑ x, (h' x - h x) * ψ x ≤ ∑ x, (h' x - h x) * (φ ⊔ ψ) x :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (le_sup_right : ψ x ≤ φ x ⊔ ψ x) (sub_nonneg.mpr (hh x))
  rw [e, e]
  linarith only [h1, ferroExponent_supermodular hJ h φ ψ]

private theorem ferroWeight_dominated {X : Type*} [Fintype X] {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) :
    ∃ G : ℝ → ℝ≥0∞, Measurable G ∧ (∀ x, G x ≠ ⊤) ∧ ∫⁻ x, G x ∂singleSpin g b ≠ ⊤ ∧
      ∀ φ : X → ℝ, ENNReal.ofReal (Real.exp (ferroExponent J h φ)) ≤ ∏ i, G (φ i) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ φ : X → ℝ, ferroExponent J h φ ≤ K * quadWeight φ :=
    ⟨_, fun φ => (le_abs_self _).trans (abs_ferroExponent_le J h φ)⟩
  refine ⟨fun x => ENNReal.ofReal (Real.exp (K * (1 + x ^ 2))), by fun_prop, fun _ => ENNReal.ofReal_ne_top, ?_, fun φ => ?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_singleSpin hg b K) (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_ne_top
  · rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum, ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hK φ))

private theorem ferroPartition_eq_lintegral {X : Type*} [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) :
    ferroPartition g b J h = ∫⁻ φ, ENNReal.ofReal (Real.exp (ferroExponent J h φ)) ∂Measure.pi (fun _ => singleSpin g b) := by
  rw [ferroPartition, ferroMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- A measure whose integrals against the partition function are the integrals of the weight is the law of the ferromagnet. -/
private theorem eq_ferroLaw {X : Type*} [Fintype X] {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (μ : Measure (X → ℝ))
    (hμ : ∀ s, MeasurableSet s → μ s * ferroPartition g b J h =
      ∫⁻ φ, s.indicator 1 φ * ENNReal.ofReal (Real.exp (ferroExponent J h φ)) ∂Measure.pi (fun _ => singleSpin g b)) :
    μ = ferroLaw g b J h := by
  ext s hs
  have e : ∫⁻ φ, s.indicator 1 φ * ENNReal.ofReal (Real.exp (ferroExponent J h φ)) ∂Measure.pi (fun _ => singleSpin g b) =
      ferroMeasure g b J h s := by
    rw [ferroMeasure, withDensity_apply _ hs, ← lintegral_indicator hs]
    refine lintegral_congr fun φ => ?_
    by_cases hφ : φ ∈ s
    · simp only [Set.indicator_of_mem hφ, Pi.one_apply, one_mul]
    · simp only [Set.indicator_of_notMem hφ, zero_mul]
  rw [ferroLaw, Measure.smul_apply, smul_eq_mul, ← e, ← hμ s hs, mul_comm (μ s), ← mul_assoc,
    ENNReal.inv_mul_cancel (ferroPartition_pos hg b J h).ne' (ferroPartition_lt_top hg b J h).ne, one_mul]

/-- **An ordered coupling of all fields** for a finite ferromagnet. -/
theorem orderedCoupling : Phi44Eps.OrderedCoupling.Stmt := by
  intro X _ g b J hgb hJ
  have hc : Continuous fun p : (X → ℝ) × (X → ℝ) => ferroExponent J p.1 p.2 := by
    unfold ferroExponent
    fun_prop
  obtain ⟨Ω, _, P, T, hP, hTm, hTl, hTo⟩ := exists_orderedCoupling_pi X (singleSpin g b) (singleSpin_ne_zero g b) (X → ℝ)
    (fun h φ => ENNReal.ofReal (Real.exp (ferroExponent J h φ))) hc.rexp.measurable.ennreal_ofReal
    (fun h φ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') (ferroWeight_dominated hgb.1 b J)
    (fun h h' hh φ ψ => by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (ferroExponent_ordered hJ hh φ ψ)))
  refine ⟨Ω, inferInstance, P, T, hP, hTm, fun h => ?_, hTo⟩
  have hTh : Measurable (T h) := hTm.comp measurable_prodMk_left
  refine ⟨hTh.aemeasurable, eq_ferroLaw hgb.1 b J h _ fun s hs => ?_⟩
  have hi : Measurable (s.indicator (1 : (X → ℝ) → ℝ≥0∞)) := measurable_one.indicator hs
  rw [ferroPartition_eq_lintegral, ← hTl h _ hi, ← lintegral_map (μ := P) hi hTh, lintegral_indicator_one hs]

end Phi44Eps.Proofs
