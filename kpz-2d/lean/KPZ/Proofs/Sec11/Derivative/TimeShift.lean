module

public import KPZ.Proofs.Sec11.Derivative.StationaryStart
public import KPZ.Statements.PathMass
import KPZ.Proofs.Foundations.Weight.Mass

/-! # Time translation of a path mass with two observation times -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.DerivativeProof

/-- Under translation to the start, observations inside the bridge translate with it. -/
public theorem pathMass_shift_bivariate
    {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace l → Ω → ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hξ : Measurable (Function.uncurry ξ))
    {I : Set ℝ} (hI : MeasurableSet I) {s u : ℝ} (hsu : s < u)
    {r t : ℝ} (hr : r ∈ Icc s u) (ht : t ∈ Icc s u)
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    (G : Plane × Plane → ℝ≥0∞) (hG : Measurable G) :
    pathMass η d v (Foundations.Future.shiftNoiseToZero ξ s) ((fun r' => r' + s) ⁻¹' I)
      0 (u - s) ν (fun X => G (X (r - s), X (t - s))) =
    pathMass η d v ξ I s u ν (fun X => G (X r, X t)) := by
  let G' (X : Path) := G (X (r - s), X (t - s))
  have hG' : Measurable G' := hG.comp ((ContinuousMap.measurable_eval _).prodMk
    (ContinuousMap.measurable_eval _))
  have hm := (WeightAux.mass_shift (η := η) hd hv hl hξ hI hsu (0 : Measure Ω)
    ν hG' (-s) 0 0).1
  let g : C(ℝ, Plane) := ⟨fun q => (0 : Plane) + q • 0, by fun_prop⟩
  have hg : g = 0 := by ext q; simp [g]
  change pathMass η d v (mapNoise (l' := l) (spaceTimeShift l (-s) g) 1 ξ)
      ((fun q => q - -s) ⁻¹' I) (s + -s) (u + -s)
      (ν.map (fun p : Plane × Plane => (p.1 + g s, p.2 + g u))) G' =
    pathMass η d v ξ I s u ν (G' ∘ fun X => Path.clamp (s + -s) (u + -s) (X.shift (-s) g)) at hm
  have hmap : (fun p : Plane × Plane => (p.1, p.2)) = id := rfl
  simp only [hg, ContinuousMap.coe_zero, Pi.zero_apply, add_zero, hmap, Kernel.map_id,
    sub_neg_eq_add, add_neg_cancel, ← sub_eq_add_neg] at hm
  change pathMass η d v (Foundations.Future.shiftNoiseToZero ξ s)
    ((fun q => q + s) ⁻¹' I) 0 (u - s) ν G' = _ at hm
  change pathMass η d v (Foundations.Future.shiftNoiseToZero ξ s)
    ((fun q => q + s) ⁻¹' I) 0 (u - s) ν G' = _
  rw [hm]
  congr 1
  funext X
  have he (a : ℝ) (ha : a ∈ Icc s u) :
      Path.clamp 0 (u - s) (X.shift (-s) 0) (a - s) = X a := by
    change X (max 0 (min (u - s) (a - s)) - -s) + 0 = X a
    rw [min_eq_right (sub_le_sub_right ha.2 _), max_eq_right (sub_nonneg.mpr ha.1),
      sub_neg_eq_add, sub_add_cancel, add_zero]
  change G (Path.clamp 0 (u - s) (X.shift (-s) 0) (r - s),
    Path.clamp 0 (u - s) (X.shift (-s) 0) (t - s)) = _
  rw [he r hr, he t ht]

end KPZ.DerivativeProof
