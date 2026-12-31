module

public import SigmaModel.Proofs.Euclid.Weighted.Radial
public import Mathlib.Analysis.MeanInequalities

/-! Smooth bounded power multipliers for the p-energy test, P2:L2566. -/

public section

namespace SigmaModel.EuclidWeighted

open Filter
open scoped Topology
noncomputable section

/-- A bounded power of the squared norm, regularized at zero. -/
@[expose] def truncatedPower (q R δ s : ℝ) : ℝ := ((s + δ) / (1 + s / R)) ^ q

private theorem trunc_base_pos {R δ s : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hs : 0 ≤ s) :
    0 < (s + δ) / (1 + s / R) := by positivity

private theorem trunc_base_le {R δ s : ℝ} (hR : 0 < R) (hδ : δ ≤ R) (hs : 0 ≤ s) :
    (s + δ) / (1 + s / R) ≤ R := by
  apply (div_le_iff₀ (by positivity)).2
  rw [mul_add, mul_one, mul_div_cancel₀ _ hR.ne']
  linarith

theorem truncated_bounds {q R δ : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hδ : 0 < δ) (hδR : δ ≤ R) :
    ∀ s ≥ 0, 0 ≤ truncatedPower q R δ s ∧ truncatedPower q R δ s ≤ R ^ q := by
  intro s hs
  exact ⟨Real.rpow_nonneg (trunc_base_pos hR hδ hs).le _,
    Real.rpow_le_rpow (trunc_base_pos hR hδ hs).le (trunc_base_le hR hδR hs) hq⟩

theorem truncated_smooth {q R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    ∀ s ≥ 0, ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (truncatedPower q R δ) s := by
  intro s hs
  have h1 : ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => t + δ) s :=
    contDiffAt_id.add contDiffAt_const
  have h2 : ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => 1 + t / R) s :=
    contDiffAt_const.add (contDiffAt_id.div contDiffAt_const hR.ne')
  exact (Real.contDiffAt_rpow_const_of_ne (p := q) (trunc_base_pos hR hδ hs).ne').comp s
    (h1.div h2 (by positivity))

private theorem trunc_deriv {q R δ s : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hs : 0 ≤ s) :
    deriv (truncatedPower q R δ) s =
      q * ((s + δ) / (1 + s / R)) ^ (q-1) * ((1 - δ/R) / (1 + s / R)^2) := by
  have hden : 0 < 1 + s / R := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t + δ) 1 s := by
    simpa using (hasDerivAt_id s).add_const δ
  have h2 : HasDerivAt (fun t : ℝ => 1 + t / R) R⁻¹ s := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id s).mul_const R⁻¹).const_add 1
  have hh := h1.div h2 hden.ne'
  have hp := (Real.hasDerivAt_rpow_const (p := q) (Or.inl (trunc_base_pos hR hδ hs).ne')).comp s hh
  rw [show deriv (truncatedPower q R δ) s = _ from hp.deriv]
  congr 1
  field_simp
  ring

theorem truncated_deriv_bounds {q R δ : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hδ : 0 < δ) (hδR : δ ≤ R) :
    ∀ s ≥ 0, 0 ≤ deriv (truncatedPower q R δ) s ∧
      s * deriv (truncatedPower q R δ) s ≤ q * R^q := by
  intro s hs
  let t := (s + δ) / (1 + s / R)
  have ht : 0 < t := trunc_base_pos hR hδ hs
  have hδ' : 0 ≤ 1 - δ / R := sub_nonneg.mpr ((div_le_iff₀ hR).2 (by simpa using hδR))
  rw [trunc_deriv hR hδ hs]
  change 0 ≤ q * t^(q-1) * _ ∧ s * (q * t^(q-1) * _) ≤ _
  refine ⟨by positivity, ?_⟩
  have hnum : s * ((1 - δ/R) / (1 + s / R)^2) ≤ t := by
    unfold t
    apply (le_div_iff₀ (by positivity : 0 < 1 + s / R)).2
    field_simp
    nlinarith [mul_nonneg hs hδ.le, mul_nonneg hs hs, mul_nonneg hR.le hδ.le]
  calc
    _ = q * t^(q-1) * (s * ((1 - δ/R) / (1 + s / R)^2)) := by ring
    _ ≤ q * t^(q-1) * t := mul_le_mul_of_nonneg_left hnum (by positivity)
    _ = q * t^q := by
      rw [mul_assoc, ← Real.rpow_add_one ht.ne']
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht.le (trunc_base_le hR hδR hs) hq) hq

end
end SigmaModel.EuclidWeighted
