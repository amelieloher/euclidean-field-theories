module

public import KPZ.Proofs.Foundations.Flow.InterpolationMain.PathComparison
public import KPZ.Proofs.Foundations.Flow.InterpolationMain.KillingMoments
public import KPZ.Proofs.Foundations.Flow.InterpolationMain.MassCoefficients

/-!
# Time-indexed random variables with uniform moments

The test, the mass coefficients and the killing factor all have uniform
moments and square-root increments. Products satisfy the same estimates.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace KPZ.Foundations.InterpolationMain

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {ξ : NoiseSpace l → Ω → ℝ} {k n : ℕ} {T : ℝ}

/-- The time regularity used to replace frozen random coefficients in the drift. -/
public structure TimeMoments (P : Measure Ω) (T : ℝ) (X : ℝ → Ω → ℝ) : Prop where
  measurable : Measurable (Function.uncurry X)
  size : MomentBound P (fun r : Icc 0 T => X r) (fun _ => 1)
  increment : MomentBound P (fun (q : TimeStep T) ω => X q.finish ω - X q.start ω)
    (fun q => ENNReal.ofReal (Real.sqrt q.length))

namespace TimeMoments

public theorem slice {X : ℝ → Ω → ℝ} (h : TimeMoments P T X) (r : ℝ) : Measurable (X r) := by
  change Measurable (Function.uncurry X ∘ Prod.mk r)
  exact h.measurable.comp measurable_prodMk_left

public theorem size_at {I : Type*} {X : ℝ → Ω → ℝ} (h : TimeMoments P T X)
    {r : I → ℝ} (hr : ∀ i, r i ∈ Icc 0 T) :
    MomentBound P (X ∘ r) (fun _ => 1) :=
  h.size.reindex fun i => ⟨r i, hr i⟩

public theorem increment_at {I : Type*} {X : ℝ → Ω → ℝ} (h : TimeMoments P T X)
    {s t : I → ℝ} (hs : ∀ i, 0 ≤ s i) (hst : ∀ i, s i ≤ t i) (ht : ∀ i, t i ≤ T) :
    MomentBound P (fun i ω => X (t i) ω - X (s i) ω)
      (fun i => ENNReal.ofReal (Real.sqrt (t i - s i))) :=
  h.increment.reindex fun i => ⟨s i, t i, hs i, hst i, ht i⟩

public theorem mul {X Y : ℝ → Ω → ℝ} (hX : TimeMoments P T X) (hY : TimeMoments P T Y) :
    TimeMoments P T (fun r ω => X r ω * Y r ω) := by
  refine ⟨hX.measurable.mul hY.measurable, ?_, ?_⟩
  · simpa only [one_mul] using hX.size.mul hY.size
  · exact MomentBound.mul_increment
      (hX.size_at (fun q : TimeStep T => ⟨q.start_nonneg, q.ordered.trans q.finish_le⟩))
      (hY.size_at (fun q : TimeStep T => ⟨q.start_nonneg.trans q.ordered, q.finish_le⟩))
      hX.increment hY.increment

end TimeMoments

public theorem killing_timeMoments [IsProbabilityMeasure P]
    (μ : Fin k → Measure Path) [∀ a, IsFiniteMeasure (μ a)] (θ : Fin k → ℝ)
    (hw : Measurable (fun p : (ℝ × Path) × Ω => weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2))
    (hc : Measurable (torusPotential η d v l)) {K : ℝ} (hK : 0 ≤ K)
    (hcb : ∀ x, 0 ≤ torusPotential η d v l x ∧ torusPotential η d v l x ≤ K) :
    TimeMoments P T (killing η d v ξ μ θ) := by
  refine ⟨measurable_killing μ θ hw hc hK hcb, ?_, ?_⟩
  · exact (killing_moment_family μ θ hw hc hK hcb
      (s := fun r : Icc 0 T => r) (t := fun r : Icc 0 T => r) (fun r => r.2.1)
      (fun _ => le_rfl) (fun r => r.2.2)).1
  · exact (killing_moment_family μ θ hw hc hK hcb (s := TimeStep.start) (t := TimeStep.finish)
      TimeStep.start_nonneg TimeStep.ordered TimeStep.finish_le).2.2.1

public theorem massCoefficient_timeMoments [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hT : 0 ≤ T)
    (hw : Measurable (fun p : (ℝ × Path) × Ω => weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2))
    (μ : Fin k → Measure Path) [∀ a, IsProbabilityMeasure (μ a)]
    {Φ : (Fin k → ℝ) → ℝ} (hf : ContDiffOn ℝ 3 Φ (positiveOrthant k))
    {C : ℝ} {N : ℕ} (hC : 0 ≤ C)
    (hg : ∀ j ≤ 3, ∀ z ∈ positiveOrthant k,
      ‖iteratedFDeriv ℝ j Φ z‖ ≤ C * (1 + ∑ p, (z p + (z p)⁻¹)) ^ N)
    {j : ℕ} (hj : j < 3) (w : Fin j → Fin k → ℝ) (hw' : ∀ i, ‖w i‖ ≤ 1) :
    TimeMoments P T (fun r ω => massCoefficient Φ w (massVector η d v ξ μ r ω)) := by
  refine ⟨(measurable_massCoefficient hf hj.le w).comp (measurable_massVector μ hw), ?_, ?_⟩
  · exact (coefficients_moment_family (η := η) hξ hd hv hdl μ hT hf hC hg hj w hw'
      (s := fun r : Icc 0 T => r) (t := fun r : Icc 0 T => r)
      (fun r => r.2.1) (fun _ => le_rfl) (fun r => r.2.2)).1
  · exact (coefficients_moment_family (η := η) hξ hd hv hdl μ hT hf hC hg hj w hw'
      (s := TimeStep.start) (t := TimeStep.finish)
      TimeStep.start_nonneg TimeStep.ordered TimeStep.finish_le).2

public theorem test_timeMoments [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hT : 0 ≤ T)
    (hw : Measurable (fun p : (ℝ × Path) × Ω => weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2))
    (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ] {F : ℝ → (Fin n → Path) → ℝ}
    (hF : Measurable (Function.uncurry F)) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hFb : ∀ r ∈ Icc 0 T, ∀ X, ‖F r X‖ ≤ B)
    (hDiff : ∀ q : TimeStep T, ∀ X,
      ‖F q.finish X - F q.start X‖ ≤ D * Real.sqrt q.length) :
    TimeMoments P T (fun r => testAt η d v ξ r Λ (F r)) := by
  have hm (r : ℝ) : Measurable (F r) := by
    change Measurable (Function.uncurry F ∘ Prod.mk r)
    exact hF.comp measurable_prodMk_left
  let g (p : (ℝ × Ω) × (Fin n → Path)) := (p.1.1, p.2)
  have hg : Measurable g := measurable_fst.fst.prodMk measurable_snd
  have hG : Measurable (Function.uncurry (fun p : ℝ × Ω => F p.1)) := by
    change Measurable (Function.uncurry F ∘ g)
    exact hF.comp hg
  refine ⟨measurable_pathTest hw Λ measurable_fst measurable_snd hG, ?_, ?_⟩
  · exact (test_moment_family (η := η) hξ hd hv hdl Λ hT
      (s := fun r : Icc 0 T => r) (t := fun r : Icc 0 T => r)
      (fun r => r.2.1) (fun _ => le_rfl) (fun r => r.2.2) (fun r => hm r)
      (D := fun _ => B) (fun _ => hB) (fun r X => hFb r r.2 X)).1.scale_rate
        (D := B.toNNReal) fun _ => by rw [ENNReal.ofNNReal_toNNReal, mul_one]
  · exact test_changing_moments hξ hd hv hdl Λ hT TimeStep.start_nonneg TimeStep.ordered
      TimeStep.finish_le (fun q => hm q.finish) (fun q => hm q.start) hD hB
      (fun q X => ⟨hFb _ ⟨q.start_nonneg.trans q.ordered, q.finish_le⟩ X,
        hFb _ ⟨q.start_nonneg, q.ordered.trans q.finish_le⟩ X⟩) hDiff

end KPZ.Foundations.InterpolationMain
