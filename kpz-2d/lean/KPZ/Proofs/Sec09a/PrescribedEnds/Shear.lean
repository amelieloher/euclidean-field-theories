module

public import KPZ.Statements.Transform
import KPZ.Proofs.Foundations.Weight
import KPZ.Proofs.Foundations.Maps
import KPZ.Proofs.Foundations.Measurability.Bridge

/-!
# Shearing a height with its endpoints

The image noise and the two translated endpoints preserve the normalized
bridge height at each sample point in the proof of Lemma 9.6. The time
translation will put the crossing inside the two fresh buffers.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.PrescribedEnds

variable {l : ℝ≥0∞}

/-- The affine spatial translation used in the shear. -/
@[expose] public def affineShear (z α : Plane) : C(ℝ, Plane) :=
  ⟨fun r => z + r • α, by fun_prop⟩

private theorem shifted_mass {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : Measurable (Function.uncurry ξ))
    (z α : Plane) (s₀ s t : ℝ) (hst : s < t) (x y : Plane) (ω : Ω) :
    twoEndedMass η d v (mapNoise (l' := l) (spaceTimeShift l s₀ (affineShear z α)) 1 ξ)
      (s + s₀) (t + s₀) (x + affineShear z α s) (y + affineShear z α t) ω =
        twoEndedMass η d v ξ s t x y ω := by
  have h := congrFun ((massTransform η d v l hd hv hl Ω P ξ hξ (Icc (s + 1) (t - 1))
    measurableSet_Icc (Metric.isBounded_Icc _ _) s t hst (Kernel.const Ω (Measure.dirac (x, y)))
    inferInstance 1 measurable_const).1 s₀ z α).1 ω
  have hf : Measurable fun p : Plane × Plane => (p.1 + affineShear z α s, p.2 + affineShear z α t) :=
    (measurable_fst.add_const _).prodMk (measurable_snd.add_const _)
  have hI : (fun ρ => ρ - s₀) ⁻¹' Icc (s + 1) (t - 1) = Icc (s + s₀ + 1) (t + s₀ - 1) := by
    ext r
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  change pathMass η d v (mapNoise (l' := l) (spaceTimeShift l s₀ (affineShear z α)) 1 ξ)
    ((fun ρ => ρ - s₀) ⁻¹' Icc (s + 1) (t - 1)) (s + s₀) (t + s₀)
    ((Kernel.const Ω (Measure.dirac (x, y))).map
      (fun p => (p.1 + affineShear z α s, p.2 + affineShear z α t))) 1 ω =
      pathMass η d v ξ (Icc (s + 1) (t - 1)) s t (Kernel.const Ω (Measure.dirac (x, y))) 1 ω at h
  rw [Kernel.map_const _ hf, Measure.map_dirac' hf, hI] at h
  simpa only [twoEndedMass, mass_eq_pathMass] using h

/-- A deterministic shear preserves the normalized height field at the translated endpoints. -/
public theorem shifted_height {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    (z α : Plane) (s₀ s t : ℝ) (hst : s < t) (x y : Plane) (ω : Ω) :
    twoEndedHeight η d v (mapNoise (l' := l) (spaceTimeShift l s₀ (affineShear z α)) 1 ξ)
      (s + s₀) (t + s₀) (x + affineShear z α s) (y + affineShear z α t) ω =
        twoEndedHeight η d v ξ s t x y ω := by
  let ξ' := mapNoise (l' := l) (spaceTimeShift l s₀ (affineShear z α)) 1 ξ
  have hm (x y : Plane) :
      twoEndedMass η d v ξ' (s + s₀) (t + s₀) (x + affineShear z α s) (y + affineShear z α t) ω =
        twoEndedMass η d v ξ s t x y ω :=
    shifted_mass (P := P) hd hv hl hξ.measurable_uncurry z α s₀ s t hst x y ω
  have iff : (∀ x y, twoEndedMass η d v ξ' (s + s₀) (t + s₀) x y ω ≠ ⊤) ↔
      ∀ x y, twoEndedMass η d v ξ s t x y ω ≠ ⊤ := by
    refine ⟨fun h a b => hm a b ▸ h _ _, fun h a b => ?_⟩
    have hh := hm (a - affineShear z α s) (b - affineShear z α t)
    rw [sub_add_cancel, sub_add_cancel] at hh
    rw [hh]
    exact h _ _
  change twoEndedHeight η d v ξ' (s + s₀) (t + s₀)
    (x + affineShear z α s) (y + affineShear z α t) ω = _
  unfold twoEndedHeight
  rw [iff, hm]

/-- Pull-back by a time and space shear preserves support in the translated region. -/
public theorem pullback_supported {S : ℝ × Plane → ℝ × Plane}
    (hS : MeasurePreserving S (spaceTimeMeasure l) (spaceTimeMeasure l))
    {R : Set (ℝ × Plane)} {h : NoiseSpace l}
    (hh : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ R → h p = 0) :
    ∀ᵐ p ∂spaceTimeMeasure l, p ∉ S ⁻¹' R → noisePullback l l S 1 h p = 0 := by
  have hm : MemLp (fun p => (1 : ℝ) * h (S p)) 2 (spaceTimeMeasure l) :=
    ((Lp.memLp h).comp_measurePreserving hS).const_mul _
  have he : ⇑(noisePullback l l S 1 h) =ᵐ[spaceTimeMeasure l]
      fun p => 1 * h (S p) := by
    simp only [noisePullback, dite_eq_left hm]
    exact hm.coeFn_toLp
  filter_upwards [he, hS.quasiMeasurePreserving.ae hh] with p hp hp' hnot
  rw [hp, hp' hnot, mul_zero]

end KPZ.PrescribedEnds
