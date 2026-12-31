module

public import SigmaModel.Proofs.Stiff.RegularSize.CoordinateMoments
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# RegularPairMoments: site moments that are uniform in the data
P2:L2690–2691. The coordinates are small off the tail, and the tail is absorbed at large
strength, so the moment bound of a single site is a universal number. The tail of the law is
stated with a strict inequality; the sphere is a null set. The first two lemmas are general.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SigmaModel.RegularPairMoments

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

omit [DecidableEq ι] in
/-- A sphere in the coordinates of one site is a null set. -/
theorem volume_site_sphere (hd : 0 < d) (x : ι) (r : ℝ) :
    volume {z : EuclidCoords ι d | ‖euclidSite z x‖ = r} = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let L : EuclidCoords ι d →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun z => euclidSite z x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Surjective L := by
    intro v
    refine ⟨fun c => v c.2, ?_⟩
    rfl
  obtain ⟨c, -, hc⟩ := L.exists_map_addHaar_eq_smul_addHaar volume volume hL
  have hm : Measurable L := L.continuous_of_finiteDimensional.measurable
  have he : {z : EuclidCoords ι d | ‖euclidSite z x‖ = r} = L ⁻¹' Metric.sphere 0 r := by
    ext z
    change _ ↔ euclidSite z x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) r
    rw [mem_sphere_zero_iff_norm]
    rfl
  rw [he, ← Measure.map_apply hm Metric.isClosed_sphere.measurableSet, hc, Measure.smul_apply,
    Measure.addHaar_sphere, smul_zero]

omit [DecidableEq ι] in
/-- A strict tail bound under a law with a density is also a bound for the closed tail. -/
theorem closed_tail (hd : 0 < d) (b : ℝ) (W : EuclidCoords ι d → ℝ) (x : ι) {r : ℝ}
    {m : ℝ≥0∞} (h : euclidLaw b W {z | r < ‖euclidSite z x‖} ≤ m) :
    euclidLaw b W {z | r ≤ ‖euclidSite z x‖} ≤ m := by
  have hac : euclidLaw b W ≪ volume :=
    (withDensity_absolutelyContinuous _ _).smul_left _
  have h0 : euclidLaw b W {z | ‖euclidSite z x‖ = r} = 0 := hac (volume_site_sphere hd x r)
  have hs : {z : EuclidCoords ι d | r ≤ ‖euclidSite z x‖} ⊆
      {z | r < ‖euclidSite z x‖} ∪ {z | ‖euclidSite z x‖ = r} := fun z hz => by
    rcases lt_or_eq_of_le (show r ≤ ‖euclidSite z x‖ from hz) with h | h
    · exact Or.inl h
    · exact Or.inr h.symm
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
  rwa [h0, add_zero]

/-- A coordinate which is at most `r` off a small event has a moment near `r`. The cost of the
event is a higher moment times a root of its probability. -/
theorem moment_of_small_tail {g : Compact.Grid} {d : ℕ} {q : ℝ≥0} (hq : 1 ≤ q)
    (μ : Measure (EuclidCoords g.X d)) [IsProbabilityMeasure μ] (x : g.X) {r K e : ℝ}
    (hr : 0 ≤ r) (he : 0 ≤ e)
    (hm : MemLp (fun z => euclidSite z x) ((2*q : ℝ≥0) : ℝ≥0∞) μ)
    (hK : euclidLp μ (2*q) (fun z => euclidSite z x) ≤ K)
    (ht : μ {z | r < ‖euclidSite z x‖} ≤ ENNReal.ofReal e) :
    MemLp (fun z => ‖euclidSite z x‖) (q : ℝ≥0∞) μ ∧
      euclidLp μ q (fun z => ‖euclidSite z x‖) ≤ r + K * e ^ (1 / ((2*q : ℝ≥0) : ℝ)) := by
  have hq0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hq).ne'
  have h2q : (1 : ℝ≥0) ≤ 2*q := one_le_mul one_le_two hq
  have h2q0 : ((2*q : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le h2q).ne'
  have hcont : Continuous fun z : EuclidCoords g.X d => ‖euclidSite z x‖ :=
    (EuclidPair.site_continuous x).norm
  set bad : Set (EuclidCoords g.X d) := {z | r < ‖euclidSite z x‖} with hbad
  have hbm : MeasurableSet bad := measurableSet_lt measurable_const hcont.measurable
  have hind : MemLp (bad.indicator fun _ => (1 : ℝ)) ((2*q : ℝ≥0) : ℝ≥0∞) μ :=
    (memLp_const (1 : ℝ)).indicator hbm
  have hsite : MemLp (fun z => ‖euclidSite z x‖) ((2*q : ℝ≥0) : ℝ≥0∞) μ := hm.norm
  obtain ⟨hp, hpB⟩ := RegularSizeEstimate.half_order_product_moment hind hsite
  have hindB : euclidLp μ (2*q) (bad.indicator fun _ => (1 : ℝ)) ≤
      e ^ (1 / ((2*q : ℝ≥0) : ℝ)) := by
    rw [euclidLp, eLpNorm_indicator_const hbm.nullMeasurableSet h2q0 ENNReal.coe_ne_top,
      enorm_one, one_mul, ENNReal.coe_toReal]
    have h := ENNReal.rpow_le_rpow ht
      (show 0 ≤ 1 / ((2*q : ℝ≥0) : ℝ) by positivity)
    rw [ENNReal.ofReal_rpow_of_nonneg he (by positivity)] at h
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg he _)] at h'
  have hsiteB : euclidLp μ (2*q) (fun z => ‖euclidSite z x‖) ≤ K := by
    unfold euclidLp at hK ⊢
    rwa [eLpNorm_norm _ hm.aestronglyMeasurable]
  set w : EuclidCoords g.X d → ℝ :=
    fun z => r + bad.indicator (fun _ => (1 : ℝ)) z * ‖euclidSite z x‖ with hw
  have hwm : MemLp w (q : ℝ≥0∞) μ := (memLp_const r).add hp
  have hle (z) : ‖‖euclidSite z x‖‖ ≤ w z := by
    rw [norm_norm]
    by_cases hz : z ∈ bad
    · simp only [hw, Set.indicator_of_mem hz, one_mul]
      linarith
    · simp only [hw, Set.indicator_of_notMem hz, zero_mul, add_zero]
      exact not_lt.mp hz
  refine ⟨hwm.mono' hcont.aestronglyMeasurable (ae_of_all _ hle), ?_⟩
  have hmono : euclidLp μ q (fun z => ‖euclidSite z x‖) ≤ euclidLp μ q w :=
    ENNReal.toReal_mono hwm.eLpNorm_ne_top (eLpNorm_mono_real hcont.aestronglyMeasurable hle)
  have hconst : euclidLp μ q (fun _ => r) = r := by
    rw [euclidLp, eLpNorm_const _ hq0 (IsProbabilityMeasure.ne_zero μ), measure_univ,
      ENNReal.one_rpow, mul_one, toReal_enorm, Real.norm_of_nonneg hr]
  refine hmono.trans ?_
  refine (GaussianFreeEnergy.euclidLp_add_le' hq (memLp_const r) hp).trans ?_
  rw [hconst, mul_comm K]
  exact add_le_add le_rfl (hpB.trans (mul_le_mul hindB hsiteB ENNReal.toReal_nonneg
    (Real.rpow_nonneg he _)))

/-- A large strength makes the cost of an exponential tail at most one. -/
theorem tail_cost_small {K C c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    ∃ b₀ : ℝ, ∀ b ≥ b₀, K * (C * Real.exp (-c*b)) ^ (1/p) ≤ 1 := by
  have h0 : Tendsto (fun b : ℝ => C * Real.exp (-c*b)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
    simpa only [Function.comp_apply, id_eq, neg_mul, mul_zero] using h.const_mul C
  have h1 := h0.rpow_const (p := 1/p) (Or.inr (by positivity))
  rw [Real.zero_rpow (by positivity)] at h1
  have h2 := h1.const_mul K
  rw [mul_zero] at h2
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp (h2.eventually (gt_mem_nhds zero_lt_one))
  exact ⟨b₀, fun b hb => (hb₀ b hb).le⟩

end SigmaModel.RegularPairMoments
