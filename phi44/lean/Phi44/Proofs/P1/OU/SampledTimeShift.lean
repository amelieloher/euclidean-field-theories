module

public import Phi44.Proofs.P1.OU.SampledBracket
public import Phi44.Proofs.P1.OU.TorusTimeShift

/-!
# Time shifts of sampled torus observations

The finite vector time-shift identity transfers to the characteristic
function of any finite weighted sum of torus spin-wave tests.
-/

open Filter MeasureTheory ProbabilityTheory Set Finset

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

/-- A common nonnegative time shift leaves the characteristic integral
of observations on a stationary torus unchanged. -/
public theorem ou_sampled_torus_char_time_shift
    (hRev : TorusLangevinStationaryReversible.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m g : ℝ} (hg : 0 < g) {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    {φ : ℝ → Ω → TorusField L}
    (hφ : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    (K : ℕ) (u : ℕ → ℝ) (T s : ℝ) (hT : 0 ≤ T) (hs : 0 ≤ s)
    (ht : ∀ k ∈ range K, u k ∈ Icc 0 T) (c : ℕ → TorusSite L → ℂ) :
    (∫ w, Complex.exp (((∑ k ∈ range K, ∑ j, c k j * wave j (φ (u k + s) w)).re : ℂ) *
      Complex.I) ∂P) =
    ∫ w, Complex.exp (((∑ k ∈ range K, ∑ j, c k j * wave j (φ (u k) w)).re : ℂ) * Complex.I) ∂P := by
  let V := fun w (i : Fin K) => φ (u i) w
  let W := fun w (i : Fin K) => φ (u i + s) w
  let E := fun (x : Fin K → TorusField L) =>
    Complex.exp (((∑ i : Fin K, ∑ j, c i j * wave j (x i)).re : ℂ) * Complex.I)
  have he : Continuous E := by
    unfold E
    apply Complex.continuous_exp.comp
    apply Continuous.mul_const
    apply Complex.continuous_ofReal.comp
    apply Complex.continuous_re.comp
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => continuous_const.mul ?_
    unfold wave
    exact continuous_finsetSum _ fun k _ => (Complex.continuous_ofReal.comp
      ((continuous_apply k).comp (continuous_apply i))).const_mul _
  have hLaw := (hRev L m g hg Ω P ξ φ hφ).1
  have hmV : AEMeasurable V P := AEMeasurable.of_eval fun i =>
    (hLaw (u i) (ht i (mem_range.mpr i.isLt)).1).aemeasurable
  have hmW : AEMeasurable W P := AEMeasurable.of_eval fun i =>
    (hLaw (u i + s) (add_nonneg (ht i (mem_range.mpr i.isLt)).1 hs)).aemeasurable
  have hmap : P.map W = P.map V :=
    ou_torus_time_shift_map hRev m g hg P ξ φ hφ K (fun i => u i) T s hT hs
      (fun i => ht i (mem_range.mpr i.isLt))
  have hχ : (∫ w, E (W w) ∂P) = ∫ w, E (V w) ∂P := by
    rw [← integral_map hmW he.measurable.aestronglyMeasurable, hmap,
      integral_map hmV he.measurable.aestronglyMeasurable]
  simpa only [E, W, V, sum_range] using hχ

end Phi44.Proofs
