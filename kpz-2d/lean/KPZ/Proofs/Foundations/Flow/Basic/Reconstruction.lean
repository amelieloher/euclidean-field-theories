module

public import KPZ.Proofs.Foundations.Flow.Basic.Versions
import KPZ.Proofs.Foundations.Flow.Basic.Cell
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import KPZ.Proofs.Foundations.Flow.KernelBound.Periodicity

/-!
# Reconstruction of the height and comparison

The positive cell integral represents the exponential height of
Section 8.2. For all periodic initial heights, its logarithm agrees
with the continuous reconstruction from the fixed dense set. Positivity gives
the comparison and constant-shift properties of Step 1 of the proof of Proposition 5.1.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal

namespace KPZ.Foundations.FlowProof

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ} {s t : ℝ}

theorem toHeight_congr_dense {f g : Plane → ℝ}
    (h : ∀ n, f (denseSeq Plane n) = g (denseSeq Plane n)) :
    toHeight f = toHeight g := by
  classical
  by_cases hf : ∃ k : Height, ∀ n, k (denseSeq Plane n) = f (denseSeq Plane n)
  · have hg : ∃ k : Height, ∀ n, k (denseSeq Plane n) = g (denseSeq Plane n) :=
      ⟨hf.choose, fun n => (hf.choose_spec n).trans (h n)⟩
    rw [toHeight, dite_eq_left hf, toHeight, dite_eq_left hg]
    apply ContinuousMap.ext
    have he := hf.choose.continuous.ext_on (denseRange_denseSeq Plane) hg.choose.continuous
      (by rintro _ ⟨n, rfl⟩; exact (hf.choose_spec n).trans ((h n).trans (hg.choose_spec n).symm))
    exact congrFun he
  · have hg : ¬ ∃ k : Height, ∀ n, k (denseSeq Plane n) = g (denseSeq Plane n) := by
      rintro ⟨k, hk⟩
      exact hf ⟨k, fun n => (hk n).trans (h n).symm⟩
    rw [toHeight, dite_eq_right hf, toHeight, dite_eq_right hg]

omit [MeasurableSpace Ω] in
theorem flow_diagonal (ξ : NoiseSpace l → Ω → ℝ) (s : ℝ) (h : Height) (ω : Ω) :
    flow η d v ξ s s h ω = h := by
  apply ContinuousMap.ext
  have he : evolve η d v ξ s s h ω = h := by
    funext y
    simp only [evolve, lt_irrefl, ite_false]
  rw [flow, he]
  exact congrFun (toHeight_of_continuous h.continuous)

@[expose] noncomputable def kernelMass (l : ℝ≥0∞) (K : Plane × Plane → ℝ)
    (h : Height) (y : Plane) : ℝ :=
  ∫ x in cell l, K (x, y) * Real.exp (h x)

private theorem mass_continuous {K : Plane × Plane → ℝ} (hl : 0 < l) (hlt : l < ⊤)
    (hK : Continuous K) (h : Height) : Continuous (kernelMass l K h) :=
  continuous_cell_integral hl hlt
    ((hK.comp continuous_swap).mul (Real.continuous_exp.comp (h.continuous.comp continuous_snd)))

private theorem continuous_integrand {K : Plane × Plane → ℝ} (hK : Continuous K)
    (h : Height) (y : Plane) : Continuous (fun x => K (x, y) * Real.exp (h x)) :=
  (hK.comp (continuous_id.prodMk continuous_const)).mul (Real.continuous_exp.comp h.continuous)

theorem mass_positive {K : Plane × Plane → ℝ} (hl : 0 < l) (hlt : l < ⊤)
    (hK : Continuous K) (hp : ∀ z, 0 < K z) (h : Height) (y : Plane) :
    0 < kernelMass l K h y :=
  integral_cell_pos hl hlt (continuous_integrand hK h y) (fun x => mul_pos (hp (x, y)) (Real.exp_pos (h x)))

theorem mass_lintegral {K : Plane × Plane → ℝ} (hl : 0 < l) (hlt : l < ⊤)
    (hK : Continuous K) (hp : ∀ z, 0 < K z) (h : Height) (y : Plane) :
    ENNReal.ofReal (kernelMass l K h y) =
      ∫⁻ x in cell l, ENNReal.ofReal (K (x, y)) * ENNReal.ofReal (Real.exp (h x)) := by
  rw [kernelMass, ofReal_integral_eq_lintegral_ofReal
    (integrable_cell hl hlt (continuous_integrand hK h y))
    (Eventually.of_forall fun x => (mul_pos (hp (x, y)) (Real.exp_pos _)).le)]
  exact lintegral_congr fun x => ENNReal.ofReal_mul (hp _).le

omit [MeasurableSpace Ω] in
private theorem evolve_cell (hl : 0 < l) (hst : s < t)
    {ω : Ω} {y : Plane}
    (hm : Measurable (fun x => transitionKernel η d v ξ (Icc s t) s t x y ω))
    (h : Height) (hh : IsPeriodic l h) :
    evolve η d v ξ s t h ω y = Real.log
      (∫⁻ x in cell l, torusKernel η d v ξ s t (x, y) ω * ENNReal.ofReal (Real.exp (h x))).toReal := by
  rw [evolve, ite_eq_left hst]
  congr 2
  exact lintegral_periodic hl hm h.continuous.measurable.exp.ennreal_ofReal
    (fun x a => by rw [hh a a.2 x])

variable [IsProbabilityMeasure P]

private theorem measurable_left_section {F : (Plane × Plane) × Ω → ℝ≥0∞}
    (hm : Measurable F) (y : Plane) (ω : Ω) :
    Measurable (fun x => F ((x, y), ω)) :=
  hm.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)

private theorem ae_version_section {T : Plane × Plane → Ω → ℝ≥0∞}
    (hT : Measurable (fun q : (Plane × Plane) × Ω => T q.1 q.2))
    (K : KernelVersion P T) (y : Plane) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂volume.restrict (cell l), T (x, y) ω = ENNReal.ofReal (K.kernel ω (x, y)) := by
  have hraw : Measurable (fun p : Plane × Ω => T (p.1, y) p.2) :=
    hT.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hreal : Measurable (fun p : Plane × Ω => ENNReal.ofReal (K.kernel p.2 (p.1, y))) :=
    (K.measurable.comp (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))).ennreal_ofReal
  exact ae_section hraw hreal (fun x => K.pointwise (x, y))

theorem ae_evolve_formula (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hlt : l < ⊤)
    (hm : Measurable (Function.uncurry ξ)) (hst : s < t)
    (K : KernelVersion P (torusKernel η d v ξ s t)) (y : Plane) :
    ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h →
      evolve η d v ξ s t h ω y = Real.log (kernelMass l (K.kernel ω) h y) := by
  have hplan := measurable_planar (η := η) hd hv hl hm s t
  have he := ae_version_section (l := l) (measurable_torus hplan) K y
  filter_upwards [he, K.regular] with ω hω hK h hh
  have hslice := measurable_left_section hplan y ω
  rw [evolve_cell hl hst hslice h hh]
  have hI : (∫⁻ x in cell l, torusKernel η d v ξ s t (x, y) ω * ENNReal.ofReal (Real.exp (h x))) =
      ENNReal.ofReal (kernelMass l (K.kernel ω) h y) := by
    rw [mass_lintegral hl hlt hK.1 hK.2]
    apply lintegral_congr_ae
    filter_upwards [hω] with x hx
    rw [hx]
  rw [hI, ENNReal.toReal_ofReal (mass_positive hl hlt hK.1 hK.2 h y).le]

theorem ae_flow_log (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hlt : l < ⊤)
    (hm : Measurable (Function.uncurry ξ)) (hst : s < t)
    (K : KernelVersion P (torusKernel η d v ξ s t)) :
    ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h → ∀ y : Plane,
      flow η d v ξ s t h ω y = Real.log (kernelMass l (K.kernel ω) h y) := by
  have he (n : ℕ) := ae_evolve_formula hd hv hl hlt hm hst K (denseSeq Plane n)
  filter_upwards [ae_all_iff.2 he, K.regular] with ω hω hK h hh y
  have hc : Continuous (fun z => Real.log (kernelMass l (K.kernel ω) h z)) :=
    (mass_continuous hl hlt hK.1 h).log (fun z => (mass_positive hl hlt hK.1 hK.2 h z).ne')
  rw [flow, toHeight_congr_dense (g := fun z => Real.log (kernelMass l (K.kernel ω) h z))
    (fun n => hω n h hh)]
  exact congrFun (toHeight_of_continuous hc) y

theorem ae_flow_exp (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hlt : l < ⊤)
    (hm : Measurable (Function.uncurry ξ)) (hst : s < t)
    (K : KernelVersion P (torusKernel η d v ξ s t)) :
    ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h → ∀ y : Plane,
      Real.exp (flow η d v ξ s t h ω y) = kernelMass l (K.kernel ω) h y := by
  filter_upwards [ae_flow_log hd hv hl hlt hm hst K, K.regular] with ω he hK h hh y
  rw [he h hh y, Real.exp_log (mass_positive hl hlt hK.1 hK.2 h y)]

omit [IsProbabilityMeasure P] in
private theorem ae_periodic_kernel (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hm : Measurable (Function.uncurry ξ)) (K : KernelVersion P (torusKernel η d v ξ s t)) :
    ∀ᵐ ω ∂P, ∀ (a : lattice l) (x y : Plane), K.kernel ω (x, y + a) = K.kernel ω (x, y) := by
  let : Countable (lattice l) := (countable_range _).to_subtype
  have he (a : lattice l) (n : ℕ) :
      ∀ᵐ ω ∂P, ENNReal.ofReal (K.kernel ω ((denseSeq (Plane × Plane) n).1,
          (denseSeq (Plane × Plane) n).2 + a)) =
        ENNReal.ofReal (K.kernel ω (denseSeq (Plane × Plane) n)) := by
    let z := denseSeq (Plane × Plane) n
    filter_upwards [K.pointwise (z.1, z.2 + a), K.pointwise z] with ω h₁ h₂
    exact h₁.symm.trans ((KernelProof.torusKernel_add_right hd hv hl hm s t z.1 z.2 a ω).trans h₂)
  filter_upwards [K.regular, ae_all_iff.2 fun a => ae_all_iff.2 (he a)] with ω hK hω a x y
  have hc : Continuous (fun z : Plane × Plane => K.kernel ω (z.1, z.2 + a)) :=
    hK.1.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
  have eq := hc.ext_on (denseRange_denseSeq _) hK.1 (by
    rintro _ ⟨n, rfl⟩
    exact (ENNReal.ofReal_eq_ofReal_iff (hK.2 _).le (hK.2 _).le).1 (hω a n))
  exact congrFun eq (x, y)

theorem ae_flow_order (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hlt : l < ⊤)
    (hm : Measurable (Function.uncurry ξ)) (hst : s < t)
    (K : KernelVersion P (torusKernel η d v ξ s t)) :
    ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h →
      IsPeriodic l (flow η d v ξ s t h ω) ∧
      (∀ c : ℝ, flow η d v ξ s t (h + ContinuousMap.const Plane c) ω =
        flow η d v ξ s t h ω + ContinuousMap.const Plane c) ∧
      ∀ (h' : Height) (c : ℝ), IsPeriodic l h' → (∀ x, h' x ≤ h x + c) →
        ∀ x, flow η d v ξ s t h' ω x ≤ flow η d v ξ s t h ω x + c := by
  filter_upwards [ae_flow_exp hd hv hl hlt hm hst K, K.regular, ae_periodic_kernel hd hv hl hm K]
    with ω hω hK hper h hh
  have hshift (c : ℝ) : IsPeriodic l (h + ContinuousMap.const Plane c : Height) := by
    intro a ha x
    change h (x + a) + c = h x + c
    rw [hh a ha x]
  have hmass (c : ℝ) (y : Plane) : kernelMass l (K.kernel ω) (h + ContinuousMap.const Plane c) y =
      kernelMass l (K.kernel ω) h y * Real.exp c := by
    have he : (fun x => K.kernel ω (x, y) * Real.exp ((h + ContinuousMap.const Plane c : Height) x)) =
        fun x => (K.kernel ω (x, y) * Real.exp (h x)) * Real.exp c := by
      funext x
      change K.kernel ω (x, y) * Real.exp (h x + c) = _
      rw [Real.exp_add, mul_assoc]
    simp only [kernelMass, he, integral_mul_const]
  refine ⟨?_, ?_, ?_⟩
  · intro a ha y
    apply Real.exp_injective
    rw [hω h hh (y + a), hω h hh y, kernelMass, kernelMass]
    exact integral_congr_ae (Eventually.of_forall fun x => congrArg (· * Real.exp (h x)) (hper ⟨a, ha⟩ x y))
  · intro c
    apply ContinuousMap.ext
    intro y
    apply Real.exp_injective
    change Real.exp (flow η d v ξ s t (h + ContinuousMap.const Plane c) ω y) =
      Real.exp (flow η d v ξ s t h ω y + c)
    rw [Real.exp_add, hω _ (hshift c) y, hω h hh y, hmass]
  · intro h' c hh' hle y
    apply Real.exp_le_exp.mp
    rw [Real.exp_add, hω h' hh' y, hω h hh y, ← hmass]
    exact integral_mono (integrable_cell hl hlt (continuous_integrand hK.1 h' y))
      (integrable_cell hl hlt (continuous_integrand hK.1 (h + ContinuousMap.const Plane c) y))
      (fun x => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hle x)) (hK.2 _).le)

end KPZ.Foundations.FlowProof
