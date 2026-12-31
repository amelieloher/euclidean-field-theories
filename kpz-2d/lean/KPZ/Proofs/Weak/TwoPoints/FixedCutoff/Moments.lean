module

public import KPZ.Proofs.Weak.TwoPoints.FixedCutoff.Quadratic
public import KPZ.Defs.StationaryLinear
import KPZ.Proofs.Foundations.HeatDuhamel.Differentiate

/-!
# Paper 1, Remark 6.7, step 1: moments from the `L^p(C^0)` bounds

The bounds of Lemma 7.1 are on `(E‖·‖^p)^{1/p}` in `[0, ∞]`. Here they become real moment
bounds `E[‖·‖^k] ≤ c^k` for the real sup norms, and a field bounded by the sup norm of a
square-integrable norm is an `IsBoundedField`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Weak.TwoPoints.FixedCutoff

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem abs_le_spatialCnNorm {h : Plane → ℝ} (hfin : spatialCnNorm 0 h < ⊤) (x : Plane) :
    |h x| ≤ (spatialCnNorm 0 h).toReal := by
  have h1 := Foundations.HeatDuhamel.norm_iterated_le_toReal (le_refl 0) hfin x
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1

/-- **Real moments from an `L^k` bound in `[0, ∞]`.** -/
theorem moment_of_lintegral {N : Ω → ℝ≥0∞} (hN : AEMeasurable N P) {k : ℕ} (hk : 0 < k)
    {c : ℝ} (hc : 0 ≤ c) (hb : (∫⁻ ω, N ω ^ (k : ℝ) ∂P) ^ (1 / (k : ℝ)) ≤ ENNReal.ofReal c) :
    (∀ᵐ ω ∂P, N ω < ⊤) ∧ Integrable (fun ω => (N ω).toReal ^ k) P ∧
      ∫ ω, (N ω).toReal ^ k ∂P ≤ c ^ k := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hI : ∫⁻ ω, N ω ^ (k : ℝ) ∂P ≤ ENNReal.ofReal (c ^ k) := by
    have h := ENNReal.rpow_le_rpow hb hk'.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hk'.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hc hk'.le, Real.rpow_natCast] at h
  have hfin : ∫⁻ ω, N ω ^ (k : ℝ) ∂P ≠ ⊤ := (hI.trans_lt ENNReal.ofReal_lt_top).ne
  have hm : AEMeasurable (fun ω => N ω ^ (k : ℝ)) P := hN.pow_const _
  have hlt := ae_lt_top' hm hfin
  have hNlt : ∀ᵐ ω ∂P, N ω < ⊤ := hlt.mono fun ω h => by
    by_contra hc'
    rw [not_lt, top_le_iff] at hc'
    rw [hc', ENNReal.top_rpow_of_pos hk'] at h
    exact lt_irrefl _ h
  have he (ω : Ω) : (N ω).toReal ^ k = (N ω ^ (k : ℝ)).toReal := by
    rw [← ENNReal.toReal_rpow, Real.rpow_natCast]
  refine ⟨hNlt, (integrable_toReal_of_lintegral_ne_top hm hfin).congr
    (ae_of_all _ fun ω => (he ω).symm), ?_⟩
  simp_rw [he]
  rw [integral_toReal hm hlt]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hI

theorem integrable_of_sq [IsFiniteMeasure P] {X : Ω → ℝ} (hX : AEStronglyMeasurable X P)
    (h2 : Integrable (fun ω => X ω ^ 2) P) : Integrable X P :=
  ((memLp_two_iff_integrable_sq hX).2 h2).integrable one_le_two

/-- A jointly measurable field, bounded by the sup norm `N`, with `(E N²)^{1/2} ≤ c`. -/
theorem isBoundedField_of_moment [IsProbabilityMeasure P] {L : Ω → Plane → ℝ}
    (hm : Measurable (Function.uncurry L)) {N : Ω → ℝ≥0∞} (hN : AEMeasurable N P)
    (hbound : ∀ ω, N ω < ⊤ → ∀ x, |L ω x| ≤ (N ω).toReal) {c : ℝ} (hc : 0 ≤ c)
    (hb : (∫⁻ ω, N ω ^ ((2 : ℕ) : ℝ) ∂P) ^ (1 / ((2 : ℕ) : ℝ)) ≤ ENNReal.ofReal c) :
    IsBoundedField P L (fun ω => (N ω).toReal) := by
  obtain ⟨hlt, hi, -⟩ := moment_of_lintegral hN two_pos hc hb
  exact ⟨hm, hlt.mono fun ω h => hbound ω h,
    integrable_of_sq hN.ennreal_toReal.aestronglyMeasurable hi, hi⟩

/-- The moments of orders `2` and `3` of a sup norm from its `L²` and `L³` bounds. -/
theorem moments23 [IsProbabilityMeasure P] {N : Ω → ℝ≥0∞} (hN : AEMeasurable N P) {c : ℝ}
    (hc : 0 ≤ c) (h2 : (∫⁻ ω, N ω ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) ≤ ENNReal.ofReal c)
    (h3 : (∫⁻ ω, N ω ^ (3 : ℝ) ∂P) ^ (1 / (3 : ℝ)) ≤ ENNReal.ofReal c) :
    (∀ᵐ ω ∂P, N ω < ⊤) ∧ AEStronglyMeasurable (fun ω => (N ω).toReal) P ∧
      Integrable (fun ω => (N ω).toReal) P ∧
      Integrable (fun ω => (N ω).toReal ^ 2) P ∧ ∫ ω, (N ω).toReal ^ 2 ∂P ≤ c ^ 2 ∧
      Integrable (fun ω => (N ω).toReal ^ 3) P ∧ ∫ ω, (N ω).toReal ^ 3 ∂P ≤ c ^ 3 := by
  obtain ⟨hlt, i2, j2⟩ := moment_of_lintegral hN (k := 2) two_pos hc (by exact_mod_cast h2)
  obtain ⟨-, i3, j3⟩ := moment_of_lintegral hN (k := 3) (by norm_num) hc (by exact_mod_cast h3)
  have hm := hN.ennreal_toReal.aestronglyMeasurable
  exact ⟨hlt, hm, integrable_of_sq hm i2, i2, j2, i3, j3⟩

end KPZ.Weak.TwoPoints.FixedCutoff
