module

public import KPZ.Defs.Bridge
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Basic

/-!
# Gaussian coefficients of the bridge series

The two-sided Gaussian tail argument is from ElboimSly's `gaussian_tail`.
-/

namespace KPZ.Foundations.Bridge

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

/-- Law of the sequence of planar Gaussian coefficients. -/
@[expose] public def coefficientMeasure : Measure (ℕ → Plane) :=
  Measure.infinitePi fun _ : ℕ => stdGaussian Plane

public instance : IsProbabilityMeasure coefficientMeasure := inferInstanceAs
  (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => stdGaussian Plane))

private theorem measurable_coord (i : Fin 2) : Measurable (fun x : Plane => x i) :=
  (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)

private theorem stdGaussian_map_ofLp :
    (stdGaussian Plane).map (WithLp.ofLp (p := 2)) =
      Measure.pi (fun _ : Fin 2 => gaussianReal 0 1) := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map (WithLp.measurable_ofLp 2 _)
      (WithLp.measurable_toLp 2 _)]
  exact Measure.map_id

public theorem coefficient_hasLaw (m : ℕ) (i : Fin 2) :
    HasLaw (fun g : ℕ → Plane => g m i) (gaussianReal 0 1) coefficientMeasure := by
  refine ⟨((measurable_coord i).comp (measurable_pi_apply m)).aemeasurable, ?_⟩
  change coefficientMeasure.map ((fun x : Plane => x i) ∘ (fun g : ℕ → Plane => g m)) = _
  rw [← Measure.map_map (measurable_coord i) (measurable_pi_apply m),
    coefficientMeasure, Measure.infinitePi_map_eval]
  change (stdGaussian Plane).map ((fun x : Fin 2 → ℝ => x i) ∘ WithLp.ofLp) = _
  rw [← Measure.map_map (measurable_pi_apply i) (WithLp.measurable_ofLp 2 _),
    stdGaussian_map_ofLp]
  change (Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)).map (Function.eval i) = _
  rw [Measure.pi_map_eval]
  simp

public theorem coefficient_iIndep :
    iIndepFun (fun (p : ℕ × Fin 2) (g : ℕ → Plane) => g p.1 p.2) coefficientMeasure := by
  apply iIndepFun_uncurry' (fun m i => (measurable_coord i).comp (measurable_pi_apply m))
  · exact iIndepFun_infinitePi (X := fun _ => WithLp.ofLp (p := 2))
      (fun _ => WithLp.measurable_ofLp 2 _)
  · intro m
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i =>
      ((measurable_coord i).comp (measurable_pi_apply m)).aemeasurable)]
    change coefficientMeasure.map (WithLp.ofLp (p := 2) ∘ Function.eval m) = _
    rw [← Measure.map_map (WithLp.measurable_ofLp 2 _) (measurable_pi_apply m),
      coefficientMeasure, Measure.infinitePi_map_eval, stdGaussian_map_ofLp]
    congr 1
    funext i
    exact (coefficient_hasLaw m i).map_eq.symm

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

public theorem bridge_gaussian_tail {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) {a : ℝ} (ha : 0 ≤ a) :
    P {ω | a < |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-(a ^ 2 / 2))) := by
  have hint : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X ω)) P := by
    intro t
    have h := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
    rw [← hX.map_eq, integrable_map_measure h.aestronglyMeasurable hX.aemeasurable] at h
    exact h
  have hup := measure_ge_le_exp_mul_mgf (μ := P) (X := X) a ha (hint a)
  have hlow := measure_le_le_exp_mul_mgf (μ := P) (X := X) (-a) (neg_nonpos.2 ha) (hint (-a))
  rw [mgf_gaussianReal hX] at hup hlow
  have e1 : Real.exp (-a * a) * Real.exp (0 * a + ((1 : ℝ≥0) : ℝ) * a ^ 2 / 2) =
      Real.exp (-(a ^ 2 / 2)) := by
    rw [← Real.exp_add]; congr 1; simp; ring
  have e2 : Real.exp (-(-a) * -a) * Real.exp (0 * -a + ((1 : ℝ≥0) : ℝ) * (-a) ^ 2 / 2) =
      Real.exp (-(a ^ 2 / 2)) := by
    rw [← Real.exp_add]; congr 1; simp; ring
  rw [e1] at hup
  rw [e2] at hlow
  have hsub : {ω | a < |X ω|} ⊆ {ω | a ≤ X ω} ∪ {ω | X ω ≤ -a} := by
    intro ω hω
    have hω' : a < |X ω| := hω
    rcases lt_abs.mp hω' with h | h
    · exact Or.inl h.le
    · exact Or.inr (show X ω ≤ -a by linarith)
  calc P {ω | a < |X ω|} ≤ P ({ω | a ≤ X ω} ∪ {ω | X ω ≤ -a}) := measure_mono hsub
    _ ≤ P {ω | a ≤ X ω} + P {ω | X ω ≤ -a} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / 2))) + ENNReal.ofReal (Real.exp (-(a ^ 2 / 2))) := by
        gcongr
        · rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
          exact ENNReal.ofReal_le_ofReal hup
        · rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
          exact ENNReal.ofReal_le_ofReal hlow
    _ = _ := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        congr 1; ring

end

end

end KPZ.Foundations.Bridge
