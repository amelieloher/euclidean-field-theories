module

public import KPZ.Proofs.Foundations.Flow.InterpolationMain.StepBounds
public import KPZ.Proofs.Foundations.Flow.InterpolationMain.TestIntegrals

/-!
# Fubini for the frozen coefficients on a step

Uniform first moments of measurable sections imply product integrability
under the restricted time measure. The order of averaging noise, paths
and the covariance time can then be exchanged.
-/

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal Interval

namespace KPZ.Foundations.InterpolationMain

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {ξ : NoiseSpace l → Ω → ℝ} {n : ℕ}

public theorem integrable_slices {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [SFinite P] {S : Set A} [IsFiniteMeasure (μ.restrict S)] (hS : MeasurableSet S)
    {f : A × Ω → ℝ} (hf : Measurable f)
    (h : MomentBound P (fun (r : S) ω => f (r, ω)) (fun _ => 1)) :
    Integrable f ((μ.restrict S).prod P) := by
  obtain ⟨C, hC, hbound⟩ := h.integral_norm_bound
  have hb (r : A) (hr : r ∈ S) :
      Integrable (fun ω => f (r, ω)) P ∧ ∫ ω, ‖f (r, ω)‖ ∂P ≤ C := by
    simpa only [ENNReal.toReal_one, mul_one] using hbound ⟨r, hr⟩ ENNReal.one_ne_top
  refine (integrable_prod_iff hf.aestronglyMeasurable).2
    ⟨(ae_restrict_mem hS).mono fun r hr => (hb r hr).1, ?_⟩
  refine (integrable_const C).mono'
    (hf.stronglyMeasurable.norm.integral_prod_right' (ν := P)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := μ) hS] with r hr
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (hb r hr).2

public theorem weighted_test_time_integral [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hw : Measurable (fun p : (ℝ × Path) × Ω => weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2))
    (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ] {s t u : ℝ}
    (hst : s ≤ t) (hu : 0 ≤ u) {G : ℝ → (Fin n → Path) → ℝ}
    (hG : Measurable (Function.uncurry G)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ r ∈ Ioc s t, ∀ X, ‖G r X‖ ≤ C)
    {Z : Ω → ℝ} (hmZ : Measurable Z) (hZ : MomentBound P (fun (_ : Unit) => Z) (fun _ => 1)) :
    ∫ ω, Z ω * testAt η d v ξ u Λ (fun X => ∫ r in s..t, G r X) ω ∂P =
      ∫ r in s..t, ∫ ω, Z ω * testAt η d v ξ u Λ (G r) ω ∂P := by
  let R : Measure ℝ := volume.restrict (Ioc s t)
  let f (p : ℝ × Ω) := Z p.2 * testAt η d v ξ u Λ (G p.1) p.2
  let g (p : (ℝ × Ω) × (Fin n → Path)) := (p.1.1, p.2)
  have hg : Measurable g := measurable_fst.fst.prodMk measurable_snd
  have hG' : Measurable (Function.uncurry (fun p : ℝ × Ω => G p.1)) := by
    change Measurable (Function.uncurry G ∘ g)
    exact hG.comp hg
  have hm : Measurable f := (hmZ.comp measurable_snd).mul
    (measurable_pathTest hw Λ measurable_const measurable_snd hG')
  have hG₀ (r : Ioc s t) : Measurable (G r) := by
    change Measurable (Function.uncurry G ∘ Prod.mk (r : ℝ))
    exact hG.comp measurable_prodMk_left
  have hA := (test_moment_family (η := η) hξ hd hv hdl Λ hu
    (s := fun (_ : Ioc s t) => u) (t := fun _ => u) (fun _ => hu) (fun _ => le_rfl) (fun _ => le_rfl)
    (G := fun r => G r) hG₀ (D := fun _ => C) (fun _ => hC) (fun r => hb r r.property)).1
  have hA' := hA.scale_rate (b := fun _ => 1) (D := C.toNNReal) fun _ => by
    rw [ENNReal.ofNNReal_toNNReal, mul_one]
  have hZR := hZ.reindex (fun (_ : Ioc s t) => ())
  have hMB : MomentBound P (fun (r : Ioc s t) ω => f (r, ω)) (fun _ => 1) := by
    simpa only [Function.comp_apply, one_mul] using hZR.mul hA'
  have hi : Integrable f (R.prod P) := integrable_slices measurableSet_Ioc hm hMB
  calc
    _ = ∫ ω, ∫ r, f (r, ω) ∂R ∂P := by
      apply integral_congr_ae
      filter_upwards [(integrable_tupleWeight_prod hξ hd hv hdl Λ hu).prod_left_ae]
        with ω hω
      rw [test_time_integral hst hω hG hb, intervalIntegral.integral_of_le hst]
      exact (integral_const_mul _ _).symm
    _ = _ := by
      rw [intervalIntegral.integral_of_le hst]
      exact (integral_integral_swap hi).symm

end KPZ.Foundations.InterpolationMain
