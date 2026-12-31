module

public import SigmaModel.Defs.Stiff.Locality
public import SigmaModel.Proofs.Tools.SphereBasics.Moments
public import SigmaModel.Proofs.Euclid.Pair.Blocks

/-! # The cutoff annulus in the sized response envelopes of RegularSizeEstimate
(P2:L2643–2646). -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact Stiff MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

private theorem cutLoss_nonneg {g : Grid} {d m : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (z : EuclidCoords g.X d) (I : Fin m → g.X ⊕ g.Y) : 0 ≤ cutLoss τ z I := by
  classical
  unfold cutLoss
  split <;> positivity

/-- Uniform loss for at most eight coordinate derivatives. -/
theorem cutLoss_le_inverse_eight {g : Grid} {d m : ℕ} {τ : ℝ}
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hm : m ≤ 8)
    (z : EuclidCoords g.X d) (I : Fin m → g.X ⊕ g.Y) : cutLoss τ z I ≤ (τ^8)⁻¹ := by
  classical
  unfold cutLoss
  split
  · exact inv_anti₀ (by positivity)
      (pow_le_pow_of_le_one hτ.le hτ₁ hm)
  · exact (one_le_inv₀ (by positivity)).mpr (pow_le_one₀ hτ.le hτ₁)

private theorem cutoff_threshold {τ A c p : ℝ} (hτ : 0 < τ)
    (hA : 0 ≤ A) (hc : 0 < c) (hp : 0 < p) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b ≥ b₀,
      ((τ^8)⁻¹ * (A * Real.exp (-c*b)) ^ (1/p)) ≤ 1 := by
  have hlim : Tendsto (fun b : ℝ => A * Real.exp (-c*b)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc))
    simpa only [Function.comp_apply, smul_eq_mul, mul_zero, neg_mul, id_eq] using h.const_mul A
  have hpos : 0 < (τ^8)^p := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hpos))
  refine ⟨max 1 b₀, le_max_left _ _, fun b hb => ?_⟩
  have h := (hb₀ b ((le_max_right _ _).trans hb)).le
  have hr :
      (A * Real.exp (-c*b)) ^ (1/p) ≤ τ^8 := by
    refine (Real.rpow_le_rpow (by positivity) h (by positivity)).trans_eq ?_
    rw [← Real.rpow_mul (by positivity),
      show p * (1/p) = 1 by field_simp, Real.rpow_one]
  exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq
    (inv_mul_cancel₀ (pow_ne_zero _ hτ.ne'))

/-- The rare event at a labelled coordinate absorbs the worst cutoff loss
before applying Hölder to the polynomial site weights. -/
theorem cutLoss_moment {τ A c : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hA : 0 ≤ A) (hc : 0 < c) (p : ℝ≥0) (hp : 1 ≤ p) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b ≥ b₀, ∀ (g : Grid) (d : ℕ)
      (μ : Measure (EuclidCoords g.X d)) [IsProbabilityMeasure μ],
      (∀ x, μ {z | τ/32 ≤ ‖euclidSite z x‖} ≤ ENNReal.ofReal (A * Real.exp (-c*b))) →
      ∀ (m : ℕ), m ≤ 8 → ∀ I : Fin m → g.X ⊕ g.Y,
      MemLp (fun z => cutLoss τ z I) (p : ℝ≥0∞) μ ∧
        euclidLp μ p (fun z => cutLoss τ z I) ≤ 2 := by
  have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  obtain ⟨b₀, hb₀, hthreshold⟩ :=
    cutoff_threshold hτ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hA) hc
      (lt_of_lt_of_le zero_lt_one hp')
  refine ⟨b₀, hb₀, ?_⟩
  intro b hb g d μ _ htail m hm I
  classical
  let event (i : Fin m) : Set (EuclidCoords g.X d) :=
    match I i with
    | .inl x => {z | τ/32 ≤ ‖euclidSite z x‖}
    | .inr _ => ∅
  let bad := ⋃ i, event i
  have hmem (z : EuclidCoords g.X d) : z ∈ bad ↔
      ∃ x, (∃ i, I i = .inl x) ∧ τ/32 ≤ ‖euclidSite z x‖ := by
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      cases hI : I i with
      | inl x => exact ⟨x, ⟨i, hI⟩, by simpa only [event, hI, mem_ofPred_eq] using hi⟩
      | inr Y => simp [event, hI] at hi
    · rintro ⟨x, ⟨i, hi⟩, h⟩
      exact ⟨i, by simpa only [event, hi, mem_ofPred_eq] using h⟩
  have hbset : MeasurableSet bad := by
    apply MeasurableSet.iUnion
    intro i
    cases hI : I i with
    | inr Y => simp [event, hI]
    | inl x =>
      simp only [event, hI]
      exact measurableSet_le measurable_const (EuclidPair.site_continuous x).norm.measurable
  have hcut : (fun z => cutLoss τ z I) =
      (fun z => if z ∈ bad then (τ^m)⁻¹ else 1) := by
    funext z
    unfold cutLoss
    rw [hmem]
    split <;> rfl
  have hmeas : Measurable (fun z : EuclidCoords g.X d => cutLoss τ z I) := by
    rw [hcut]
    exact measurable_const.piecewise hbset measurable_const
  have hbound (z : EuclidCoords g.X d) : ‖cutLoss τ z I‖ ≤ (τ^8)⁻¹ := by
    rw [Real.norm_of_nonneg (cutLoss_nonneg hτ.le z I)]
    exact cutLoss_le_inverse_eight hτ hτ₁ hm z I
  have hprob : μ bad ≤ ENNReal.ofReal ((8*A) * Real.exp (-c*b)) := by
    refine (measure_iUnion_fintype_le μ event).trans ?_
    calc
      _ ≤ ∑ _i : Fin m, ENNReal.ofReal (A * Real.exp (-c*b)) := by
        apply Finset.sum_le_sum
        intro i _
        cases hi : I i with
        | inl x => simpa only [event, hi] using htail x
        | inr Y => simp [event, hi]
      _ = ENNReal.ofReal ((m : ℝ) * (A * Real.exp (-c*b))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have h : (m : ℝ) ≤ 8 := by exact_mod_cast hm
        exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ A * Real.exp (-c*b))).trans_eq
          (by ring))
  have e : (p : ℝ≥0∞) = ENNReal.ofReal (p : ℝ) := by simp
  refine ⟨MemLp.of_bound hmeas.aestronglyMeasurable _ (ae_of_all _ hbound), ?_⟩
  have hLp := Tools.integral_exceptional_event hp' zero_le_one (by positivity) (by positivity)
    hmeas.aestronglyMeasurable hbset hprob hbound (fun z hz => by
      rw [congrFun hcut z, ite_eq_right hz]
      simp)
  have hval := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLp)
  rw [ENNReal.toReal_ofReal (by positivity)] at hval
  rw [euclidLp, e]
  linarith [hthreshold b hb]

/-- The minimum can be used as the center of the tail bound for the cutoff
annulus because its site coordinates are smaller than half the cutoff radius. -/
theorem cutoff_tail_of_minimum {g : Grid} {d : ℕ}
    {τ A c b : ℝ} (hτ : 0 < τ) (μ : Measure (EuclidCoords g.X d))
    (zstar : EuclidCoords g.X d)
    (hstar : ∀ x, ‖euclidSite zstar x‖ ≤ τ/64)
    (htail : ∀ x u, 0 ≤ u → μ {z | u < ‖euclidSite (z-zstar) x‖} ≤
      ENNReal.ofReal (A * Real.exp (-c * b * u^2))) :
    ∀ x, μ {z | τ/32 ≤ ‖euclidSite z x‖} ≤
      ENNReal.ofReal (A * Real.exp (-(c*(τ/128)^2)*b)) := by
  intro x
  have hsub : {z | τ/32 ≤ ‖euclidSite z x‖} ⊆
      {z | τ/128 < ‖euclidSite (z-zstar) x‖} := by
    intro z hz
    change τ/32 ≤ ‖euclidSite z x‖ at hz
    change τ/128 < ‖euclidSite (z-zstar) x‖
    have ht : ‖euclidSite z x‖ ≤ ‖euclidSite z x - euclidSite zstar x‖ +
        ‖euclidSite zstar x‖ := by
      simpa only [sub_zero] using
        norm_sub_le_norm_sub_add_norm_sub (euclidSite z x) (euclidSite zstar x) 0
    rw [EuclidPair.site_sub]
    linarith [hstar x]
  refine (measure_mono hsub).trans ((htail x (τ/128) (by positivity)).trans_eq ?_)
  congr 2
  ring_nf


end SigmaModel.RegularSizeEstimate

