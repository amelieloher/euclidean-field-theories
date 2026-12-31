module

public import SigmaModel.Proofs.Mob.Radial.Counting
public import SigmaModel.Proofs.Spin.Grouped.EnergySum
public import SigmaModel.Proofs.Spin.Prediction.Defect

/-!
# Averaged weak divergence
L5222–L5235. The scalar energy estimate is applied after summing the
fields and derivatives over translated supports.
-/

public section

namespace SigmaModel.MobRadialBounds

open MeasureTheory SpinGrouped Bg
open scoped ENNReal NNReal

/-- The local scalar tests in one averaged weak-divergence estimate. -/
structure ScalarStepData {G V : Type} [Fintype G] [MeasurableSpace V] {n : ℕ}
    [DecidableEq G] (μ : Measure (Config G n × V)) (π : V → Measure (Config G n))
    (p : ℝ≥0) (S : Finset G) (a b e : ℝ) where
  D : (G → Amb n) → V → ℝ
  U : Config G n × V → G → Amb n
  err : Config G n × V → ℝ
  smooth : ∀ v, SpinCOne (fun q => D q v)
  memLp : MemLp (fun q : Config G n × V => D (ambientConfig q.1) q.2) (p : ℝ≥0∞) μ
  field : StronglyMeasurable U
  weak : ∀ v, SpinWeakDivergence (π v) (fun q => U (q,v))
    (fun q => D (ambientConfig q) v - err (q,v))
  error : SpinLpLe μ p err e
  fieldBound : ∀ q y, ‖U q y‖ ≤ if y ∈ S then a else 0
  derivBound : ∀ q : Config G n × V, ∀ y,
    (spinSiteDeriv (fun v => D v q.2) q.1 y).toReal ≤ if y ∈ S then b else 0

open Classical in
/-- For N centres whose supports have multiplicity and cardinality at most m,
the mean defect has an energy error of size m times the square root of ab/N, plus e. -/
theorem average_energy (p : ℝ≥0) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {V G I : Type} [TopologicalSpace V] [MeasurableSpace V] [OpensMeasurableSpace V]
      [Fintype G] {n : ℕ},
    ∀ (μ : Measure (Config G n × V)) [IsProbabilityMeasure μ]
      (π : V → Measure (Config G n)),
    (∀ h : Config G n × V → ℝ, Integrable h μ →
      (∫ q, h q ∂μ) = ∫ v, (∫ q, h (q,v) ∂π v) ∂μ.map Prod.snd) →
    ∀ (s : Finset I) (S : I → Finset G) (m : ℕ) (a b e : ℝ),
      0 ≤ a → 0 ≤ b → 0 ≤ e → s.Nonempty →
      (∀ i ∈ s, (S i).card ≤ m) → (∀ y, (s.filter fun i => y ∈ S i).card ≤ m) →
    ∀ (F : ∀ i : I, ScalarStepData μ π p (S i) a b e),
      (∀ i ∈ s, Continuous (fun q : Config G n × V =>
        fderiv ℝ (fun v => (F i).D v q.2) (ambientConfig q.1))) →
      eLpNorm (fun q : Config G n × V => (s.card : ℝ)⁻¹ *
        ∑ i ∈ s, (F i).D (ambientConfig q.1) q.2) (p : ℝ≥0∞) μ ≤
        ENNReal.ofReal (C * (Real.sqrt (a*b) * m / Real.sqrt s.card + e)) := by
  classical
  obtain ⟨C, hC, hEnergy⟩ := energy_sum p hp
  refine ⟨C, hC, ?_⟩
  intro V G I _ _ _ _ n μ _ π hFub s S m a b e ha hb he hs hS hmult F hcont
  have hp' : 1 ≤ p := (by norm_num : (1 : ℝ≥0) ≤ 2).trans hp
  let u := fun i y => if y ∈ S i then a else 0
  let d := fun i y => if y ∈ S i then b else 0
  have hu (i : I) (y : G) : 0 ≤ u i y := by dsimp [u]; split <;> positivity
  have hd (i : I) (y : G) : 0 ≤ d i y := by dsimp [d]; split <;> positivity
  have h := hEnergy μ π hFub s (fun i => (F i).D) (fun i => (F i).U)
    (fun i => (F i).err) u d (fun _ => e) (fun i _ => (F i).smooth)
    hcont (fun i _ => (F i).memLp) (fun i _ => (F i).field)
    (fun i _ => (F i).weak) (fun i _ => ⟨he, (F i).error⟩) (fun i hi y => ?_)
  swap
  · refine ⟨hu i y, hd i y, ?_, ?_⟩
    · exact lp_bound ((continuous_apply y).comp_stronglyMeasurable (F i).field)
        (hu i y) hp' (fun q => (F i).fieldBound q y)
    · apply lp_bound
      · exact (siteDeriv_measurable (F i).D (hcont i hi) y).stronglyMeasurable
      · exact hd i y
      · exact hp'
      · intro q
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact (F i).derivBound q y
  let N := (s.card : ℝ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Finset.card_pos.mpr hs
  let c := fun y => ((s.filter fun i => y ∈ S i).card : ℝ)
  have hcount := overlap_square_sum s S m hS hmult
  have hu' (y : G) : ∑ i ∈ s, u i y = a * c y := by
    simp [u, c, ← Finset.sum_filter, mul_comm]
  have hd' (y : G) : ∑ i ∈ s, d i y = b * c y := by
    simp [d, c, ← Finset.sum_filter, mul_comm]
  have hprod : ∑ y, (∑ i ∈ s, u i y) * (∑ i ∈ s, d i y) = a * b * ∑ y, c y ^ 2 := by
    simp_rw [hu', hd', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [hprod, Real.sqrt_mul (mul_nonneg ha hb)] at h
  have hroot : Real.sqrt (∑ y, c y ^ 2) ≤ Real.sqrt N * m := by
    refine (Real.sqrt_le_sqrt hcount).trans_eq ?_
    rw [Real.sqrt_mul hN.le, Real.sqrt_sq (by positivity : 0 ≤ (m : ℝ))]
  have h' : eLpNorm (fun q : Config G n × V => ∑ i ∈ s, (F i).D (ambientConfig q.1) q.2)
      (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (C * (Real.sqrt (a*b) * (Real.sqrt N * m) + N * e)) := by
    refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC.le))
    rw [Finset.sum_const, nsmul_eq_mul]
    gcongr
  change eLpNorm (N⁻¹ • (fun q : Config G n × V => ∑ i ∈ s, (F i).D (ambientConfig q.1) q.2))
    (p : ℝ≥0∞) μ ≤ _
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg (inv_nonneg.mpr hN.le)]
  refine (mul_le_mul_right h' _).trans ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hN.le)]
  apply ENNReal.ofReal_le_ofReal
  have hrootpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  change N⁻¹ * (C * (Real.sqrt (a*b) * (Real.sqrt N * m) + N * e)) ≤
    C * (Real.sqrt (a*b) * m / Real.sqrt N + e)
  apply le_of_eq
  field_simp
  rw [← Real.sq_sqrt hN.le]
  rw [Real.sqrt_sq hrootpos.le]
  ring

open Classical in
/-- The averaged defect estimate componentwise for a tensor-valued test. -/
theorem tensor_average_energy (n l : ℕ) (p : ℝ≥0) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {V G I : Type} [TopologicalSpace V] [MeasurableSpace V] [OpensMeasurableSpace V]
      [Fintype G],
    ∀ (μ : Measure (Config G n × V)) [IsProbabilityMeasure μ]
      (π : V → Measure (Config G n)),
    (∀ h : Config G n × V → ℝ, Integrable h μ →
      (∫ q, h q ∂μ) = ∫ v, (∫ q, h (q,v) ∂π v) ∂μ.map Prod.snd) →
    ∀ (s : Finset I) (S : I → Finset G) (m : ℕ) (a b e : ℝ),
      0 ≤ a → 0 ≤ b → 0 ≤ e → s.Nonempty →
      (∀ i ∈ s, (S i).card ≤ m) → (∀ y, (s.filter fun i => y ∈ S i).card ≤ m) →
    ∀ (D : I → Config G n × V → Tensor n l),
      (∀ i ∈ s, StronglyMeasurable (D i)) →
      (∀ j : Fin l → Fin n, ∃ (F : ∀ i : I, ScalarStepData μ π p (S i) a b e),
        (∀ i ∈ s, ∀ q : Config G n × V, (F i).D (ambientConfig q.1) q.2 = D i q j) ∧
        (∀ i ∈ s, Continuous (fun q : Config G n × V =>
          fderiv ℝ (fun v => (F i).D v q.2) (ambientConfig q.1)))) →
      SpinLpLe μ p (fun q => (s.card : ℝ)⁻¹ • ∑ i ∈ s, D i q)
        (C * (Real.sqrt (a*b) * m / Real.sqrt s.card + e)) := by
  classical
  obtain ⟨C,hC,h⟩ := average_energy p hp
  let N := (Fintype.card (Fin l → Fin n) : ℝ)
  refine ⟨(N+1)*C,by positivity,?_⟩
  intro V G I _ _ _ _ μ _ π hFub s S m a b e ha hb he hs hS hmult D hD hF
  have hp' : 1 ≤ p := (by norm_num : (1 : ℝ≥0) ≤ 2).trans hp
  let E := fun q : Config G n × V => (s.card : ℝ)⁻¹ • ∑ i ∈ s, D i q
  have hE : StronglyMeasurable E := by
    change StronglyMeasurable ((s.card : ℝ)⁻¹ • (fun q => ∑ i ∈ s, D i q))
    rw [show (fun q => ∑ i ∈ s, D i q) = ∑ i ∈ s, D i from funext fun q => by simp]
    exact (Finset.stronglyMeasurable_sum s hD).const_smul _
  let B := C * (Real.sqrt (a*b) * m / Real.sqrt s.card + e)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hcoord (j : Fin l → Fin n) : SpinLpLe μ p (fun q => E q j) B := by
    obtain ⟨F,hread,hcont⟩ := hF j
    refine ⟨(PiLp.continuous_apply 2 _ j).comp_stronglyMeasurable hE,?_⟩
    have hh := h μ π hFub s S m a b e ha hb he hs hS hmult F hcont
    have heq : (fun q => E q j) = fun q =>
        (s.card : ℝ)⁻¹ * ∑ i ∈ s, (F i).D (ambientConfig q.1) q.2 := by
      funext q
      simp only [E, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl fun i hi => (hread i hi q).symm
    rw [heq]
    exact hh
  have hE' := SpinPredictionBounds.tensor_lp_coordinates μ p hp' E hE B hB hcoord
  refine ⟨hE'.1,hE'.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  change N*B ≤ _
  dsimp [B]
  nlinarith only [mul_nonneg hC.le (show 0 ≤ Real.sqrt (a*b) * m / Real.sqrt s.card + e by
    positivity)]

end SigmaModel.MobRadialBounds
