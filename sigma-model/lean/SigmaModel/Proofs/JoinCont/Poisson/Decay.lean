module

public import SigmaModel.Statements.JoinCont.Escape

/-! # `JoinContPoissonDecay` (C3, P2:L4111–4125)

The Poisson extension of a compactly supported test with values in `[0, 1]` decays on large
hemispheres and at small heights away from the support of the test. Both bounds are pointwise
bounds for the kernel `η² / (η² + ‖y - x‖²)²` on the support.
-/

public section

open MeasureTheory Set Metric

namespace SigmaModel

namespace JoinContPoissonDecay

/-- A pointwise kernel bound on the support bounds the Poisson extension. -/
private theorem extension_le {ψ : E2 → ℝ} (hψc : Continuous ψ) (hψs : IsCompact (tsupport ψ))
    (hψI : ∀ y, ψ y ∈ Icc (0 : ℝ) 1) (p : E2 × ℝ) (hp : 0 < p.2) {c δ : ℝ}
    (hk : ∀ y ∈ tsupport ψ, p.2 ^ 2 / (p.2 ^ 2 + ‖y - p.1‖ ^ 2) ^ 2 ≤ c)
    (hδ : volume.real (tsupport ψ) * c ≤ Real.pi * δ) :
    joinPoissonExtension ψ p ≤ δ := by
  set f : E2 → ℝ := fun y => ψ y * p.2 ^ 2 / (p.2 ^ 2 + ‖y - p.1‖ ^ 2) ^ 2 with hf
  have hden (y : E2) : (p.2 ^ 2 + ‖y - p.1‖ ^ 2) ^ 2 ≠ 0 := by positivity
  have hfc : Continuous f := (hψc.mul continuous_const).div (by fun_prop) hden
  have hf0 : ∀ y ∉ tsupport ψ, f y = 0 := fun y hy => by
    simp [hf, image_eq_zero_of_notMem_tsupport hy]
  have hfi : Integrable f :=
    hfc.integrable_of_hasCompactSupport (HasCompactSupport.intro hψs hf0)
  have hle : (∫ y, f y) ≤ volume.real (tsupport ψ) * c := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf0]
    have h : (∫ y in tsupport ψ, f y) ≤ ∫ _ in tsupport ψ, c := by
      refine setIntegral_mono_on hfi.integrableOn (integrableOn_const hψs.measure_lt_top.ne)
        hψs.measurableSet fun y hy => ?_
      have h1 := mul_le_mul (hψI y).2 (hk y hy) (by positivity) zero_le_one
      rw [one_mul] at h1
      simpa only [hf, mul_div_assoc] using h1
    rwa [setIntegral_const, smul_eq_mul] at h
  change (∫ y, f y) / Real.pi ≤ δ
  rw [div_le_iff₀ Real.pi_pos, mul_comm]
  exact hle.trans hδ

/-- **`JoinContPoissonDecay`** (P2:L4111–4125). -/
theorem proof : JoinContPoissonDecay.Stmt := by
  intro ψ hψc hψs hψI δ hδ
  obtain ⟨M, hM⟩ := hψs.isBounded.exists_norm_le
  set V := volume.real (tsupport ψ) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  set c := Real.pi * δ / (V + 1) with hc
  have hc0 : 0 < c := by have := Real.pi_pos; positivity
  have hVc : V * c ≤ Real.pi * δ := by
    have h1 : (V + 1) * c = Real.pi * δ := by
      rw [hc]
      field_simp
    linarith
  constructor
  · refine ⟨2 * M ^ 2 + 2 / c, by positivity, fun p hp hR => ?_⟩
    have hp' : 0 < p.2 := hp
    refine extension_le hψc hψs hψI p hp' (fun y hy => ?_) hVc
    set D := p.2 ^ 2 + ‖y - p.1‖ ^ 2 with hD
    have hD0 : 0 < D := by positivity
    have hx : ‖p.1‖ ≤ ‖y - p.1‖ + M := by
      have h1 := norm_sub_norm_le p.1 y
      rw [norm_sub_rev] at h1
      linarith [hM y hy]
    have hx2 : ‖p.1‖ ^ 2 ≤ 2 * ‖y - p.1‖ ^ 2 + 2 * M ^ 2 := by
      nlinarith [norm_nonneg p.1, sq_nonneg (‖y - p.1‖ - M)]
    have hDc : 1 / c ≤ D := by
      have h2 : (2 : ℝ) / c = 2 * (1 / c) := by ring
      nlinarith [sq_nonneg p.2]
    have h1 : 1 ≤ c * D := by
      have := (div_le_iff₀ hc0).1 hDc
      linarith
    rw [div_le_iff₀ (by positivity)]
    calc p.2 ^ 2 ≤ D := by rw [hD]; linarith [sq_nonneg ‖y - p.1‖]
      _ ≤ (c * D) * D := le_mul_of_one_le_left hD0.le h1
      _ = c * D ^ 2 := by ring
  · intro d hd
    refine ⟨min 1 (c * d ^ 4), lt_min one_pos (by positivity), fun p hp hη hfar => ?_⟩
    have hp' : 0 < p.2 := hp
    refine extension_le hψc hψs hψI p hp' (fun y hy => ?_) hVc
    have hy' : d ≤ ‖y - p.1‖ := by
      rw [norm_sub_rev]
      exact hfar y hy
    have hD : d ^ 2 ≤ p.2 ^ 2 + ‖y - p.1‖ ^ 2 := by
      nlinarith [sq_nonneg p.2]
    have h2 : p.2 ^ 2 ≤ c * d ^ 4 := by
      have h1 : p.2 ≤ 1 := hη.trans (min_le_left _ _)
      nlinarith [hη.trans (min_le_right _ _)]
    rw [div_le_iff₀ (by positivity)]
    calc p.2 ^ 2 ≤ c * d ^ 4 := h2
      _ = c * (d ^ 2) ^ 2 := by ring
      _ ≤ c * (p.2 ^ 2 + ‖y - p.1‖ ^ 2) ^ 2 := by gcongr

end JoinContPoissonDecay

end SigmaModel
