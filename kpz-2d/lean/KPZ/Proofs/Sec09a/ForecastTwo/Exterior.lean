module

public import KPZ.Proofs.Sec09a.ForecastTwo.Crossing
import KPZ.Proofs.Sec09a.ForecastTwo.Selection
import KPZ.Proofs.Sec09a.Box.Slabs
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Sec09a.SampledInterval.Height
import KPZ.Proofs.Common.GaussianKernels

/-!
# Exterior heights for the forecast

The two blocks in Step 2 of the proof of Lemma 9.11 use the noise outside the open crossing
interval. The active intervals of the attachments and the middle test are
strictly inside the crossing interval.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

/-- The σ-field of the noise outside the open time interval `(a,b)`. -/
@[expose, instance_reducible] public def forecastTwo_exteriorSigma {Ω : Type} (ξ : NoiseSpace ⊤ → Ω → ℝ)
    (a b : ℝ) : MeasurableSpace Ω :=
  noiseSigma ξ (Ioo a b ×ˢ (univ : Set Plane))ᶜ

/-- The forecast list, as a function of the past, is measurable in the exterior. -/
public theorem forecastTwo_past_le_exterior {Ω : Type} (ξ : NoiseSpace ⊤ → Ω → ℝ)
    (k b : ℝ) : noiseSigma ξ (timeSlab 0 k) ≤ forecastTwo_exteriorSigma ξ k b :=
  Foundations.Regional.noiseSigma_mono fun _ hp ha => (not_lt_of_ge hp.1.2) ha.1.1

/-- On the square of a recorded index the distance to the centre is at most the side. -/
public theorem forecastTwo_dist_le_side {c x : Plane} {r : ℝ} (hr : 0 ≤ r)
    (hx : x ∈ closedSquare c r) : dist x c ≤ r := by
  have hn (j : Fin 2) : (x j - c j) ^ 2 ≤ (r / 2) ^ 2 := by
    rw [← sq_abs (x j - c j)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hx j) _
  rw [dist_eq_norm]
  apply le_of_sq_le_sq _ hr
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply]
  nlinarith only [hn 0, hn 1, sq_nonneg r]

/-- The two exterior heights can be jointly maximised up to an additive unit
by a choice measurable outside the crossing. -/
public theorem forecastTwo_choose_exterior {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {η : Mollifier} {d v a b N : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (ha : 2 ≤ a)
    (hb : b + 2 ≤ N) (i : ℕ) {D : ℝ} (hD : 0 ≤ D)
    {K : Ω → Finset (Fin 2 → ℤ)} (hK : Measurable[noiseSigma ξ (timeSlab 0 a)] K)
    (hKne : ∀ ω, (K ω).Nonempty) :
    let r := (2 : ℝ) ^ i
    let c := forecastTwo_center i
    let G (p : Plane × Plane) (ω : Ω) :=
      freeHeight η d v ξ 0 a 0 p.1 ω + freeHeight η d v ξ b N p.2 0 ω
    ∃ j : Ω → (Fin 2 → ℤ) × ℕ, Measurable[forecastTwo_exteriorSigma ξ a b] j ∧
      ∃ pts : (Fin 2 → ℤ) × ℕ → Plane × Plane,
        (∀ l, (pts l).1 ∈ closedSquare (c l.1) r ∧ (pts l).2 ∈ Metric.closedBall (c l.1) (D * r)) ∧
        ∀ᵐ ω ∂P, (j ω).1 ∈ K ω ∧
          ∀ l ∈ K ω, ∀ x ∈ closedSquare (c l) r, ∀ y ∈ Metric.closedBall (c l) (D * r),
            G (x, y) ω ≤ G (pts (j ω)) ω + 1 := by
  intro r c G
  have hleft : (0 : ℝ) + 2 ≤ a := by simpa only [zero_add] using ha
  have hcL := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise
    0 a hleft).2.2.2
  have hcR := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise
    b N hb).2.2.2
  have hGcont (ω : Ω) : Continuous fun p => G p ω := by
    let L : Plane × Plane → Plane × Plane := fun p => (0, p.1)
    let R : Plane × Plane → Plane × Plane := fun p => (p.2, 0)
    have hL : Continuous L := continuous_const.prodMk continuous_fst
    have hR : Continuous R := continuous_snd.prodMk continuous_const
    have H₁ := (hcL ω).comp hL
    have H₂ := (hcR ω).comp hR
    have hker (t : ℝ) (ht : 0 < t) (f : Plane × Plane → Plane) (hf : Continuous f) :
        Continuous fun p => Real.log (heatKernel t (f p)) := by
      simp_rw [KPZ.log_heatKernel ht]
      exact continuous_const.sub ((hf.norm.pow 2).div_const _)
    have hf : Continuous (fun p : Plane × Plane => p.1 - 0) :=
      continuous_fst.sub continuous_const
    have hg : Continuous (fun p : Plane × Plane => 0 - p.2) :=
      continuous_const.sub continuous_snd
    exact (H₁.add (hker (a - 0) (by linarith) _ hf)).add
      (H₂.add (hker (N - b) (by linarith) _ hg))
  have hsubsetLeft : Box.region 0 a ⊆ (Ioo a b ×ˢ (univ : Set Plane))ᶜ := by
    intro p hp hx
    have hh := hp.1.2
    exact (not_lt_of_ge (show p.1 ≤ a by linarith)) hx.1.1
  have hsubsetRight : Box.region b N ⊆ (Ioo a b ×ˢ (univ : Set Plane))ᶜ := by
    intro p hp hx
    have hh := hp.1.1
    exact (not_lt_of_ge (show b ≤ p.1 by linarith)) hx.1.2
  refine forecastTwo_select (hK.mono (forecastTwo_past_le_exterior ξ a b) le_rfl) hKne
    (by dsimp [r]; positivity) hD c G hGcont ?_
  intro p
  obtain ⟨f, hf, he⟩ := Box.exists_version (η := η) (d := d) (v := v) hd hv hξ hleft 0 p.1
  obtain ⟨g, hg, he'⟩ := Box.exists_version (η := η) (d := d) (v := v) hd hv hξ hb p.2 0
  refine ⟨fun ω => (f ω + Real.log (heatKernel (a - 0) (p.1 - 0))) +
    (g ω + Real.log (heatKernel (N - b) (0 - p.2))), ?_, ?_⟩
  · exact ((hf.mono (Foundations.Regional.noiseSigma_mono hsubsetLeft) le_rfl).add_const _).add
      ((hg.mono (Foundations.Regional.noiseSigma_mono hsubsetRight) le_rfl).add_const _)
  · filter_upwards [he, he'] with ω heω heω'
    simp only [G, freeHeight, heω, heω']

end KPZ
