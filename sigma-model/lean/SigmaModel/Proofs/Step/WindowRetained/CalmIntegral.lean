module

public import SigmaModel.Proofs.Step.WindowRetained.IntegralMajorant

/-! Integration of a uniform calm-event error and a polynomial tail bound,
LowWindowRetainedBound, L2028–L2036. -/

public section

namespace SigmaModel.WindowRetained

open Classical MeasureTheory Set

variable {Ω G 𝕜 : Type} [MeasurableSpace Ω] [AddCommGroup G] [RCLike 𝕜]
  {n r : ℕ} {T : Periods G} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}

/-- A common finite read set lets one combine a deterministic error on a calm event
and an integrable derivative envelope on its complement. -/
theorem calm_integral_error (S : Finset G) (hS : T.sites E ⊆ S)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set Ω) (hA : MeasurableSet A)
    (F : Config G n → Ω → 𝕜) (R : ℝ) (hR : 0 ≤ R) (b : Ω → ℝ)
    (hu : 0 < u) (hb : ∀ z, 0 ≤ b z) (hB : Integrable b μ)
    (hl : ∀ z, DependsOn (F · z) (S : Set G))
    (hm : ∀ V, (∀ e ∈ E, ‖T.diff V e‖ < 4 * u) → AEStronglyMeasurable (F V) μ)
    (hquiet : ∀ z ∈ A, T.SmoothLe r u o E (F · z) R)
    (htail : ∀ z ∈ Aᶜ, T.SmoothLe r u o E (F · z) (b z)) :
    T.SmoothLe r u o E (fun V => ∫ z, F V z ∂μ)
      ((r + 1 : ℕ) * (R + ∫ z in Aᶜ, b z ∂μ)) := by
  let M := A.indicator (fun _ : Ω => R) + Aᶜ.indicator b
  have hM : Integrable M μ :=
    ((integrable_const R).indicator hA).add (hB.indicator hA.compl)
  have he (z : Ω) : M z = if z ∈ A then R else b z := by
    by_cases hz : z ∈ A <;> simp [M, hz, Set.indicator_of_mem, Set.indicator_of_notMem]
  have hpos (z : Ω) : 0 ≤ M z := by
    rw [he]
    split
    · exact hR
    · exact hb z
  have hj (z : Ω) : T.SmoothLe r u o E (F · z) (M z) := by
    by_cases hz : z ∈ A
    · simpa only [he, ite_eq_left hz] using hquiet z hz
    · simpa only [he, ite_eq_right hz] using htail z hz
  have h := integral_smoothLe_majorant S hS μ univ MeasurableSet.univ F M hu
    (fun z _ => hpos z) hM.integrableOn (fun z _ => hl z)
    (fun V hV => (hm V hV).restrict) (fun z _ => hj z)
  simp only [Measure.restrict_univ] at h
  obtain ⟨hs, a, ha, hj⟩ := h
  refine ⟨hs, a, ha.trans ?_, hj⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (∫ z, M z ∂μ) ≤ _
  rw [show M = fun z => A.indicator (fun _ : Ω => R) z + Aᶜ.indicator b z from rfl,
    integral_add ((integrable_const R).indicator hA) (hB.indicator hA.compl),
    integral_indicator hA, integral_indicator hA.compl]
  apply add_le_add_left
  rw [setIntegral_const, smul_eq_mul]
  have hmA : μ.real A ≤ 1 := by
    rw [← probReal_univ (μ := μ)]
    exact measureReal_mono (subset_univ A)
  calc
    μ.real A * R ≤ 1 * R := mul_le_mul_of_nonneg_right hmA hR
    _ = R := one_mul _

end SigmaModel.WindowRetained
