module

public import KPZ.Proofs.SHF.LimitPoints.Coordinates
public import KPZ.Defs.SHF.LimitPoint
import KPZ.Proofs.SHF.Modulus
import KPZ.Proofs.Foundations.RandomMeasure.GeneralTightness
import KPZ.Proofs.Foundations.RandomMeasure.VagueTopology

/-!
# Existence of limit points: tightness and approximation of the coordinates

The two hypotheses of `Foundations.FiniteListLimits` for the coordinates `coord` of the kernel
flows (locally finite modifications, values in `PlanePairRadonMeasure` with the vague metric
`pairMetric`), along strengths `v n` and plane noises:

* `isTight_coord` — at fixed times `s < t` the laws of the coordinates are tight, since
  `E 𝒵_{s,t}(K) ≤ |K₁|` for compact `K` (`lintegral_kernelFlow_le`,
  `isTightMeasureSet_of_uniform_expected_compact_mass`).
* `approx_coord` — the coordinates at times `(s'_a, t'_a) → (s, t)` approximate the coordinate
  at `(s, t)` in asymptotic truncated mean of the vague metric: the metric is bounded by finitely
  many test pairings plus a small tail (`dist_le_sum_add_tail`), and each pairing has the time
  modulus `KPZ.SHF.timeModulus`, uniform in `v ≤ 1`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal CompactlySupported

namespace KPZ.SHF.LimitPointsProof

open KPZ.RandomMeasure

/-- **Tightness of the coordinates at fixed times.** -/
public theorem isTight_coord (η : Mollifier) {d v : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hv : ∀ n, 0 ≤ v n) (N : NoiseSequence) {s t : ℝ} (hst : s < t) :
    IsTightMeasureSet (range fun n => (N.P n).map (coord η (d n) (v n) (N.ξ n) s t)) := by
  let S : Set (ProbabilityMeasure PlanePairRadonMeasure) :=
    range fun n => ⟨(N.P n).map (coord η (d n) (v n) (N.ξ n) s t), inferInstance⟩
  have h := isTightMeasureSet_of_uniform_expected_compact_mass pairExhaustion S fun k => by
    refine ⟨volume (Prod.fst '' pairExhaustion k),
      ((pairExhaustion.isCompact k).image continuous_fst).measure_lt_top, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hξ := (N.white n).toIsWhiteNoise
    change ∫⁻ μ, vagueCompactWindowMass pairExhaustion k μ ∂(N.P n).map
      (coord η (d n) (v n) (N.ξ n) s t) ≤ _
    rw [lintegral_map (measurable_vagueCompactWindowMass pairExhaustion k)
      (measurable_coord (hd n) (hv n) hξ hst)]
    calc ∫⁻ ω, vagueCompactWindowMass pairExhaustion k (coord η (d n) (v n) (N.ξ n) s t ω) ∂N.P n
        = ∫⁻ ω, kernelFlow η (d n) (v n) (N.ξ n) s t ω (pairExhaustion k) ∂N.P n := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_coord_eq (hd n) (hv n) hξ hst] with ω hω
          change (coord η (d n) (v n) (N.ξ n) s t ω).measure (pairExhaustion k) = _
          rw [hω]
      _ ≤ _ := lintegral_kernelFlow_le (hd n) (hv n) hξ hst (pairExhaustion.isCompact k)
  refine h.subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨_, ⟨n, rfl⟩, rfl⟩

/-- The truncated difference of the pairings of two random measures with a test is
measurable. -/
theorem measurable_truncPairing {Ω : Type} [MeasurableSpace Ω] {X Y : Ω → PlanePairRadonMeasure}
    (hX : Measurable X) (hY : Measurable Y) (f : C_c(Plane × Plane, ℝ)) :
    Measurable fun ω => ENNReal.ofReal (min 1 |vaguePairing (X ω) f - vaguePairing (Y ω) f|) := by
  have h1 := (continuous_vaguePairing f).measurable.comp hX
  have h2 := (continuous_vaguePairing f).measurable.comp hY
  exact ENNReal.measurable_ofReal.comp
    (measurable_const.min (continuous_abs.measurable.comp (h1.sub h2)))

/-- **The truncated mean of the vague metric** is bounded by the truncated means of finitely
many test pairings plus the tail of the weights. -/
public theorem integral_min_dist_le {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → PlanePairRadonMeasure} (hX : Measurable X)
    (hY : Measurable Y) (F : Finset ((ℕ × ℕ) ⊕ ℕ)) {c e : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e)
    (htail : ∑' m : {m // m ∉ F}, (2⁻¹ : ℝ) ^ Encodable.encode (m : (ℕ × ℕ) ⊕ ℕ) ≤ c)
    (hm : ∀ m ∈ F, ∫⁻ ω, ENNReal.ofReal
      (min 1 |vaguePairing (X ω) (pairTest m) - vaguePairing (Y ω) (pairTest m)|) ∂P ≤
        ENNReal.ofReal e) :
    ∫ ω, min 1 (@dist _ pairMetric.toDist (X ω) (Y ω)) ∂P ≤ F.card * e + c := by
  let := pairMetric
  have hmeas : Measurable fun ω => min 1 (dist (X ω) (Y ω)) :=
    measurable_const.min (hX.dist hY)
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun ω => le_min zero_le_one dist_nonneg)
    hmeas.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  set g : (ℕ × ℕ) ⊕ ℕ → Ω → ℝ := fun m ω =>
    min 1 |vaguePairing (X ω) (pairTest m) - vaguePairing (Y ω) (pairTest m)| with hg
  have hg0 : ∀ m ω, 0 ≤ g m ω := fun m ω => le_min zero_le_one (abs_nonneg _)
  calc ∫⁻ ω, ENNReal.ofReal (min 1 (dist (X ω) (Y ω))) ∂P
      ≤ ∫⁻ ω, (∑ m ∈ F, ENNReal.ofReal (g m ω) + ENNReal.ofReal c) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun m _ => hg0 m ω,
          ← ENNReal.ofReal_add (Finset.sum_nonneg fun m _ => hg0 m ω) hc]
        refine ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans ?_)
        exact (dist_le_sum_add_tail (X ω) (Y ω) F).trans (add_le_add le_rfl htail)
    _ = ∑ m ∈ F, ∫⁻ ω, ENNReal.ofReal (g m ω) ∂P + ENNReal.ofReal c := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_finsetSum _ fun m _ => measurable_truncPairing hX hY (pairTest m)]
    _ ≤ ∑ _m ∈ F, ENNReal.ofReal e + ENNReal.ofReal c :=
        add_le_add (Finset.sum_le_sum hm) le_rfl
    _ = ENNReal.ofReal (F.card * e + c) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => he, Finset.sum_const, nsmul_eq_mul,
          ← ENNReal.ofReal_add (by positivity) hc]

/-- **Approximation of the coordinates** at `(s, t)` by those at `(s'_a, t'_a) → (s, t)`, in
asymptotic truncated mean of the vague metric, along strengths `v n → 0` in units of `R_*`. -/
public theorem approx_coord (η : Mollifier) {v : ℕ → ℝ} (hv : ∀ n, 0 < v n)
    (hv0 : Tendsto v atTop (𝓝 0)) (N : NoiseSequence) {s t : ℝ} (hst : s < t)
    {s' t' : ℕ → ℝ} (hs' : Tendsto s' atTop (𝓝 s)) (ht' : Tendsto t' atTop (𝓝 t))
    (hst' : ∀ a, s' a < t' a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in atTop, ∀ᶠ n in atTop,
      ∫ ω, min 1 (@dist _ pairMetric.toDist
        (coord η (refCutoff (v n)) (v n) (N.ξ n) s t ω)
        (coord η (refCutoff (v n)) (v n) (N.ξ n) (s' a) (t' a) ω)) ∂N.P n ≤ ε := by
  obtain ⟨F, hF⟩ := exists_tail_le (half_pos hε)
  set e : ℝ := ε / (2 * (F.card + 1)) with he_def
  have he : 0 < e := by positivity
  choose δ hδ hmod using fun m => timeModulus η (pairTest m) s t hst e he
  have hev : ∀ᶠ a in atTop, ∀ m ∈ F, |s' a - s| < δ m ∧ |t' a - t| < δ m := by
    refine (eventually_all_finset F).2 fun m _ => ?_
    filter_upwards [Metric.tendsto_nhds.1 hs' (δ m) (hδ m),
      Metric.tendsto_nhds.1 ht' (δ m) (hδ m)] with a h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hev] with a ha
  filter_upwards [hv0.eventually (Iic_mem_nhds one_pos)] with n hn
  have hξ := (N.white n).toIsWhiteNoise
  have hd : 0 < refCutoff (v n) := Real.exp_pos _
  refine (integral_min_dist_le (N.P n) (measurable_coord hd (hv n).le hξ hst)
    (measurable_coord hd (hv n).le hξ (hst' a)) F (half_pos hε).le he.le hF
    fun m hm => ?_).trans ?_
  · calc _ = ∫⁻ ω, ENNReal.ofReal (min 1
          |pairing (kernelFlow η (refCutoff (v n)) (v n) (N.ξ n)) s t (pairTest m) ω -
            pairing (kernelFlow η (refCutoff (v n)) (v n) (N.ξ n)) (s' a) (t' a)
              (pairTest m) ω|) ∂N.P n := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_vaguePairing_coord hd (hv n).le hξ hst (pairTest m),
            ae_vaguePairing_coord hd (hv n).le hξ (hst' a) (pairTest m)] with ω h1 h2
          rw [h1, h2]
      _ ≤ _ := hmod m (v n) (hv n) hn (N.Ω n) (N.P n) (N.ξ n) (N.white n) (s' a) (t' a)
          (ha m hm).1 (ha m hm).2
  · have hc : (F.card : ℝ) * e ≤ ε / 2 := by
      rw [he_def, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    linarith

end KPZ.SHF.LimitPointsProof
