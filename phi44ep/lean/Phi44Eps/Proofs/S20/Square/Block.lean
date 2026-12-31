module

public import Phi44Eps.Proofs.S20.Square.Level
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Square.Slices
import Phi44Eps.Proofs.S20.Square.SumSquare

/-!
# The square for one block

Paper `paper/phi44eps.tex`, lines 9004–9024. The expectation of `|𝒴|²` is the integral over the levels `(t,s)` of the mean at two levels (Fubini in `L²`), and the errors of `level_le` are integrated with `time_bound`.
-/

public section

open MeasureTheory Finset

namespace Phi44Eps.Proofs.LowerSquare

variable {B : LowerBlock} {E M : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}

theorem eps_mul_last_le (h : Bounds B E) : B.ε * B.last ≤ 1 := by
  have hε := h.ε_pos
  have h1 : (B.K : ℝ) < B.ε ^ (-(1 / 2) : ℝ) + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hε.le _)
  have h2 : B.last ≤ B.ε ^ (-(1 / 2) : ℝ) := by rw [LowerBlock.last]; linarith
  have h3 : B.ε ^ (-(1 / 2) : ℝ) ≤ B.ε ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε (by linarith [h.ε_le]) (by norm_num)
  rw [Real.rpow_neg_one] at h3
  calc _ ≤ B.ε * B.ε⁻¹ := mul_le_mul_of_nonneg_left (h2.trans h3) hε.le
    _ = 1 := mul_inv_cancel₀ hε.ne'

/-- **The square for one block.** -/
theorem square_le (h : Bounds B E) (hch : B.IsChain φ H P) {F : B.Fld → ℝ} (hv : CoeffBounds B (B.wbar F) M H P) (hM : 0 ≤ M) :
    Integrable (fun ω => sqNorm (B.termY F (B.path H ω))) P ∧
      |∫ ω, sqNorm (B.termY F (B.path H ω)) ∂P - B.I₂ * ∫ ω, sqNorm (B.wbar F (B.path H ω 0)) ∂P| ≤ 333760 * E ^ 7 * B.ε ^ 2 * M := by
  have hP : IsProbabilityMeasure P := hch.isProbabilityMeasure
  have hl := LowerIdentity.last_nonneg (B := B) h.ε_pos
  have hE : 0 < E := one_pos.trans_le h.one_le
  obtain ⟨a, ha, hae⟩ := exists_slices h hch hv.meas ⟨le_rfl, hl⟩
  choose A hA using fun y => slice_moment h hch hv y
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure ℝ, μ = volume.restrict (Set.Ioc 0 B.last) := ⟨_, rfl⟩
  have hfin : IsFiniteMeasure μ := by rw [hμ]; infer_instance
  have hmem : ∀ᵐ t ∂μ, t ∈ Set.Icc 0 B.last := by rw [hμ]; exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => Set.Ioc_subset_Icc_self ht
  obtain ⟨f1, f2, f3⟩ := sum_fubini (μ := μ) (P := P) ha hmem (A := A) fun y t ht => by
    have hc : (fun ω => slice B (B.wbar F (B.path H ω 0)) t (B.path H ω t) y ^ 2) =ᵐ[P] fun ω => a y (t, ω) ^ 2 := hae.mono fun ω hω => congrArg (· ^ 2) (hω.1 t ht y).symm
    exact ⟨(hA y t ht).1.integrable_sq.congr hc, (integral_congr_ae hc).symm.trans_le (hA y t ht).2⟩
  have hY : (fun ω => ∑ y, (∫ t, a y (t, ω) ∂μ) ^ 2) =ᵐ[P] fun ω => sqNorm (B.termY F (B.path H ω)) := by
    filter_upwards [hae] with ω hω
    refine sum_congr rfl fun y _ => ?_
    rw [hω.2 y, neg_sq, hμ]
  refine ⟨f1.congr hY, ?_⟩
  have hpair : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p.1 ∈ Set.Icc 0 B.last ∧ p.2 ∈ Set.Icc 0 B.last :=
    (Measure.quasiMeasurePreserving_fst.ae hmem).and (Measure.quasiMeasurePreserving_snd.ae hmem)
  have hcont {f : ℝ × ℝ → ℝ} (hc : Continuous f) : Integrable f (μ.prod μ) := by
    rw [hμ, Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [← integral_congr_ae hY, f3, I₂_eq h, ← hμ, ← integral_mul_const, ← integral_sub f2 ((hcont (continuous_coeff h)).mul_const _), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hcont (continuous_errRate B.ε)).const_mul (5960 * E ^ 7 * B.ε ^ 2 * (2 * M))) (hpair.mono fun p hp => ?_)).trans ?_
  · have e : ∑ y, ∫ ω, a y (p.1, ω) * a y (p.2, ω) ∂P = ∫ ω, double B (B.wbar F) p.1 p.2 (B.path H ω) ∂P := by
      rw [← double_eq h hch hv hp.1 hp.2]
      exact sum_congr rfl fun y _ => integral_congr_ae (hae.mono fun ω hω => congrArg₂ (· * ·) (hω.1 _ hp.1 y) (hω.1 _ hp.2 y))
    rw [e, Real.norm_eq_abs]
    exact (level_le h hch hv hp.1 hp.2).trans_eq (by ring)
  · rw [integral_const_mul, hμ]
    calc _ ≤ 5960 * E ^ 7 * B.ε ^ 2 * (2 * M) * 28 := mul_le_mul_of_nonneg_left (time_bound h.ε_pos.le hl (eps_mul_last_le h)) (by positivity)
      _ = _ := by ring

end Phi44Eps.Proofs.LowerSquare
