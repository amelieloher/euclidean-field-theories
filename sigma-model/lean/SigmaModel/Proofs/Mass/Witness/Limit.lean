module

public import SigmaModel.Proofs.Mass.Witness.Geometry
public import SigmaModel.Proofs.Mass.Witness.WeakMoments

/-! Transfer of the uncentred torus angle observables to the plane, L6629. -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace SigmaModel.MassPlaneWitness

private theorem lifted_covariance {n ℓ : ℕ} {hn : 0 < n} {β : ℝ} (R : ℕ)
    {y : (MobOffset ℓ → Amb n) → Amb n} {α : ℝ} {m : ℕ} {a b : ℕ}
    (ha : Continuous (rawTest (R := 0) y α m a))
    (hb : Continuous (rawTest (R := 0) y α m b)) :
    covariance (rawTest y α m a) (rawTest y α m b) (liftedSquareLaw hn β R).1 =
      covariance (rawTest (R := R + 3) y α m a) (rawTest y α m b)
        (torusLaw β (R + 3) (R + 3) n) := by
  have hm : Measurable (SigmaModel.unfold : Config (Site (R + 3) (R + 3)) n →
      Config (Site 0 0) n) := Measurable.of_eval fun _ => measurable_pi_apply _
  change covariance _ _ (Measure.map SigmaModel.unfold _) = _
  rw [covariance_map ha.aestronglyMeasurable hb.aestronglyMeasurable hm.aemeasurable]
  have he (a : ℕ) : rawTest (R := 0) y α m a ∘ SigmaModel.unfold =
      rawTest (R := R + 3) y α m a := by
    funext q
    exact rawTest_unfold y α m a q
  rw [he a, he b]

private theorem lifted_variance {n ℓ : ℕ} {hn : 0 < n} {β : ℝ} (R : ℕ)
    {y : (MobOffset ℓ → Amb n) → Amb n} {α : ℝ} {m a : ℕ}
    (ha : Continuous (rawTest (R := 0) y α m a))
    (haR : Continuous (rawTest (R := R + 3) y α m a)) :
    variance (rawTest y α m a) (liftedSquareLaw hn β R).1 =
      variance (rawTest (R := R + 3) y α m a) (torusLaw β (R + 3) (R + 3) n) := by
  rw [← covariance_self ha.measurable.aemeasurable,
    ← covariance_self haR.measurable.aemeasurable, lifted_covariance R ha ha]

theorem limit_data {n ℓ : ℕ} {hn : 0 < n} {β : ℝ}
    {R : ℕ → ℕ} {μ : ProbabilityMeasure (Config (Site 0 0) n)}
    {y : (MobOffset ℓ → Amb n) → Amb n} {α C η : ℝ} {m : ℕ}
    (hR : StrictMono R) (hlim : Tendsto (fun k => liftedSquareLaw hn β (R k)) atTop (𝓝 μ))
    (hdata : ∀ᶠ k in atTop,
      let U := rawTest (R := R k + 3) y α m 0
      let V := rawTest (R := R k + 3) y α m (2 * ℓ)
      let ν := torusLaw β (R k + 3) (R k + 3) n
      Continuous U ∧ Continuous V ∧
      (∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q, U (rotConfig g q) = U q) ∧
      (∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q, V (rotConfig g q) = V q) ∧
      η ≤ covariance U V ν ∧ variance U ν ≤ C ^ 2 ∧ variance V ν ≤ (2 * C) ^ 2) :
    let U := rawTest (R := 0) y α m 0
    let V := rawTest (R := 0) y α m (2 * ℓ)
    Continuous U ∧ Continuous V ∧ IsOInvariant U ∧ η ≤ covariance U V μ.1 ∧
      variance U μ.1 ≤ C ^ 2 ∧ variance V μ.1 ≤ (2 * C) ^ 2 := by
  have hbig : ∀ᶠ k in atTop, m * ℓ + ℓ ≤ R k + 3 ∧ 2 * ℓ + ℓ ≤ R k + 3 := by
    filter_upwards [hR.tendsto_atTop.eventually_ge_atTop (max (m * ℓ + ℓ) (2 * ℓ + ℓ))]
      with k hk
    omega
  obtain ⟨k, ⟨hU, hV, hiU, hiV, _⟩, h1, h2⟩ := (hdata.and hbig).exists
  obtain ⟨hU', hiU'⟩ := rawTest_plane_properties y α m 0 h1 (by omega) hU hiU
  obtain ⟨hV', _⟩ := rawTest_plane_properties y α m (2 * ℓ) h1 h2 hV hiV
  refine ⟨hU', hV', hiU', ?_, ?_, ?_⟩
  · apply ge_of_tendsto (covariance_tendsto hlim hU' hV')
    filter_upwards [hdata] with k hk
    rw [lifted_covariance (R k) hU' hV']
    exact hk.2.2.2.2.1
  · apply le_of_tendsto (variance_tendsto hlim hU')
    filter_upwards [hdata] with k hk
    rw [lifted_variance (R k) hU' hk.1]
    exact hk.2.2.2.2.2.1
  · apply le_of_tendsto (variance_tendsto hlim hV')
    filter_upwards [hdata] with k hk
    rw [lifted_variance (R k) hV' hk.2.1]
    exact hk.2.2.2.2.2.2

end SigmaModel.MassPlaneWitness
