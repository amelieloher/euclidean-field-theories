module

public import Phi44Eps.Statements.S18A.HeatBathStatements
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-! Continuity, strict monotonicity and the half-time for the Stieltjes response, paper line 9463. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.HeatCost

private theorem ae_nonneg {ρ : Measure ℝ} (hρ : ρ (Iio 0) = 0) : ∀ᵐ x ∂ρ, 0 ≤ x := by
  rw [ae_iff]
  simpa only [not_le, Iio] using hρ

private theorem kernel_bound {κ x : ℝ} (hκ : 0 < κ) (hx : 0 ≤ x) : ‖(κ + x)⁻¹‖ ≤ κ⁻¹ := by
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (by linarith))]
  exact inv_anti₀ hκ (by linarith)

private theorem kernel_integrable {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hρ : ρ (Iio 0) = 0) {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun x => (κ + x)⁻¹) ρ :=
  (integrable_const κ⁻¹).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ((ae_nonneg hρ).mono fun _ hx => kernel_bound hκ hx)

theorem stieltjes_facts {f : ℝ → ℝ} {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hρ : ρ (Iio 0) = 0)
    (hf : ∀ κ : ℝ, 0 < κ → f κ = ∫ x, (κ + x)⁻¹ ∂ρ) :
    ContinuousOn f (Ioi 0) ∧ Tendsto f atTop (𝓝 0) ∧ ((∃ κ : ℝ, 0 < κ ∧ 0 < f κ) → StrictAntiOn f (Ioi 0)) := by
  have hae := ae_nonneg hρ
  constructor
  · intro k hk
    have hk0 : 0 < k := hk
    have hlim : Tendsto (fun κ : ℝ => ∫ x, (κ + x)⁻¹ ∂ρ) (𝓝[Ioi 0] k) (𝓝 (∫ x, (k + x)⁻¹ ∂ρ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (k / 2)⁻¹)
        (.of_forall fun κ => Measurable.aestronglyMeasurable (by fun_prop)) ?_ (integrable_const _) (hae.mono fun x hx => ?_)
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show k / 2 < k by linarith))] with κ hκ
        have hκ' : k / 2 < κ := hκ
        exact hae.mono fun x hx => (kernel_bound (show 0 < κ by linarith) hx).trans (inv_anti₀ (by positivity) hκ'.le)
      · exact ((tendsto_id.add tendsto_const_nhds).inv₀ (show k + x ≠ 0 by positivity)).mono_left nhdsWithin_le_nhds
    rw [← hf k hk] at hlim
    have hmem : ∀ᶠ κ in 𝓝[Ioi 0] k, κ ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    exact hlim.congr' (hmem.mono fun κ hκ => (hf κ hκ).symm)
  · constructor
    · have hlim : Tendsto (fun κ : ℝ => ∫ x, (κ + x)⁻¹ ∂ρ) atTop (𝓝 0) := by
        rw [← integral_zero ℝ ℝ (μ := ρ)]
        refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
          (.of_forall fun κ => Measurable.aestronglyMeasurable (by fun_prop)) ?_ (integrable_const _) (.of_forall fun x => ?_)
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with κ hκ
          exact hae.mono fun x hx => (kernel_bound (one_pos.trans_le hκ) hx).trans (by simpa using inv_anti₀ one_pos hκ)
        · exact (tendsto_atTop_add_const_right atTop x tendsto_id).inv_tendsto_atTop
      have hmem : ∀ᶠ κ : ℝ in atTop, 0 < κ := eventually_gt_atTop 0
      exact hlim.congr' (hmem.mono fun κ hκ => (hf κ hκ).symm)
    · rintro ⟨κ, hκ, hval⟩
      have hn : ρ ≠ 0 := by
        intro h
        rw [hf κ hκ, h, integral_zero_measure] at hval
        exact (lt_irrefl _ hval)
      let : NeZero ρ := ⟨hn⟩
      intro a ha b hb hab
      rw [hf a ha, hf b hb]
      have ha0 : 0 < a := ha
      have hlt : ∀ᵐ x ∂ρ, (b + x)⁻¹ < (a + x)⁻¹ := hae.mono fun x hx => inv_strictAnti₀ (by linarith) (by linarith)
      have hi := kernel_integrable hρ ha
      have hj := kernel_integrable hρ hb
      refine lt_of_le_of_ne (integral_mono_ae hj hi (hlt.mono fun _ h => h.le)) fun he => ?_
      have heq := (integral_eq_iff_of_ae_le hj hi (hlt.mono fun _ h => h.le)).1 he
      obtain ⟨x, h1, h2⟩ := (hlt.and heq).exists
      exact (ne_of_lt h1) h2

/-- A positive response exceeding half the variance has one positive half-time. -/
theorem half_time_exists {ε : ℝ} {v : Field} {κ : ℝ} (hκ : 0 < κ)
    (hV : 0 < criticalIsingVariance ε v)
    (hbig : criticalIsingVariance ε v / 2 < criticalHeatBathPacket ε v κ)
    (hc : ContinuousOn (criticalHeatBathPacket ε v) (Ioi 0))
    (hlim : Tendsto (criticalHeatBathPacket ε v) atTop (𝓝 0))
    (hanti : StrictAntiOn (criticalHeatBathPacket ε v) (Ioi 0)) :
    ∃! τ : ℝ, IsHeatBathHalfTime ε v τ := by
  let V := criticalIsingVariance ε v
  obtain ⟨k, hkk, hsmall⟩ := ((eventually_ge_atTop κ).and (hlim.eventually (Iio_mem_nhds (show 0 < V / 2 by positivity)))).exists
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc' hkk (hc.mono fun _ hx => hκ.trans_le hx.1) ⟨hsmall.le, hbig.le⟩
  have hr0 : 0 < r := hκ.trans_le hr.1
  have hτ : 0 < 1 / r := one_div_pos.2 hr0
  have hinv : 1 / (1 / r) = r := by field_simp
  refine ⟨1 / r, ⟨hτ, ?_⟩, fun τ h => ?_⟩
  · rw [hinv, he]
    ring
  · have hτ' : 0 < 1 / τ := one_div_pos.2 h.1
    have heq : criticalHeatBathPacket ε v (1 / τ) = criticalHeatBathPacket ε v r := by
      rw [h.2, he]
      ring
    have hr' := hanti.injOn hτ' hr0 heq
    calc
      τ = 1 / (1 / τ) := by field_simp [h.1.ne']
      _ = 1 / r := by rw [hr']

end Phi44Eps.Proofs.HeatCost
