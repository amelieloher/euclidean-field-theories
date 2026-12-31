module

public import Phi44.Proofs.S1314.Cubic.EnergyNorms
public import Phi44.Proofs.S1314.Cubic.SectorResolvent

/-!
# Comparing the interacting and reference gradient energies

The difference of the two form resolvents is tested in the
energy norm. The score and projection corrections enter only as
norms of the datum and of the removed wave component.
-/

open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}

/-- Linearity of the variational equation at a fixed positive rate. -/
public theorem cubic_form_resolvent_linear (S : Submodule ℝ (TorusField N → ℂ)) {u : ℝ}
    {z₁ z₂ f₁ f₂ : TorusField N → ℂ} {v₁ v₂ : TorusField N → TorusSite N → ℂ}
    (h₁ : IsFormResolvent μ S u z₁ f₁ v₁) (h₂ : IsFormResolvent μ S u z₂ f₂ v₂) (a b : ℝ) :
    IsFormResolvent μ S u (a • z₁ + b • z₂) (a • f₁ + b • f₂) (a • v₁ + b • v₂) := by
  let A : ℂ := a
  let B : ℂ := b
  have eqF (f : TorusField N → ℂ) : a • f = A • f := by ext φ; exact Complex.real_smul
  have eqG (v : TorusField N → TorusSite N → ℂ) : a • v = A • v := by ext φ i; exact Complex.real_smul
  have eqF' (f : TorusField N → ℂ) : b • f = B • f := by ext φ; exact Complex.real_smul
  have eqG' (v : TorusField N → TorusSite N → ℂ) : b • v = B • v := by ext φ i; exact Complex.real_smul
  have h₀ : IsWeakGrad μ 0 0 := by
    refine ⟨MemLp.zero, fun _ => MemLp.zero, ?_⟩
    intro ψ _ _ i
    simp
  have hg (f : TorusField N → ℂ) (v : TorusField N → TorusSite N → ℂ)
      (hf : IsWeakGrad μ f v) (c : ℂ) : IsWeakGrad μ (c • f) (c • v) := by
    have hh := cubic_sector_weakGrad_sub_smul h₀ hf (-c)
    simpa only [zero_sub, neg_smul, neg_neg] using hh
  have hs : IsWeakGrad μ (a • f₁ + b • f₂) (a • v₁ + b • v₂) := by
    have hh := cubic_sector_weakGrad_sub_smul (hg f₁ v₁ h₁.2.2.1 A)
      (hg f₂ v₂ h₂.2.2.1 B) (-1)
    simpa only [neg_one_smul, sub_neg_eq_add, eqF, eqG, eqF', eqG'] using hh
  refine ⟨(h₁.1.const_smul a).add (h₂.1.const_smul b),
    S.add_mem (S.smul_mem a h₁.2.1) (S.smul_mem b h₂.2.1), hs, ?_⟩
  intro f v hf hv
  have h₁' := h₁.2.2.2 f v hf hv
  have h₂' := h₂.2.2.2 f v hf hv
  rw [eqF, eqF', eqF, eqF', eqG, eqG', cubic_sector_scalar_add hv.1 (h₁.1.const_smul A) (h₂.1.const_smul B),
    cubic_sector_scalar_add hv.1 (h₁.2.2.1.1.const_smul A) (h₂.2.2.1.1.const_smul B),
    cubic_sector_scalar_scale, cubic_sector_scalar_scale, cubic_sector_scalar_scale, cubic_sector_scalar_scale]
  have hv₁ (i : TorusSite N) : MemLp (fun φ => (A • v₁) φ i) 2 μ := (h₁.2.2.1.2.1 i).const_smul A
  have hv₂ (i : TorusSite N) : MemLp (fun φ => (- (B • v₂)) φ i) 2 μ := ((h₂.2.2.1.2.1 i).const_smul B).neg
  have hl : l2InnerField μ v (A • v₁ + B • v₂) =
      l2InnerField μ v (A • v₁) + l2InnerField μ v (B • v₂) := by
    have hh := cubic_sector_field_sub (W := - (B • v₂)) hv.2.1 hv₁ hv₂
    have he : l2InnerField μ v (- (B • v₂)) = -l2InnerField μ v (B • v₂) := by
      rw [← neg_one_smul ℂ (B • v₂), cubic_sector_field_scale, neg_one_mul]
    rw [he, sub_neg_eq_add, sub_neg_eq_add] at hh
    exact hh
  rw [hl, cubic_sector_field_scale, cubic_sector_field_scale, ← h₁', ← h₂']
  ring

/-- If the data are bounded by a scalar error, subtracting the
resolvents controls their difference in the energy norm. -/
public theorem cubic_normalized_energy_comparison
    (S : Submodule ℝ (TorusField N → ℂ)) {u g ν D P L E₀ Δ : ℝ}
    {z Z f F : TorusField N → ℂ} {G V Vᵧ : TorusField N → TorusSite N → ℂ}
    {a : ℂ} (hu : 0 < u) (hg : 0 < g) (hg₁ : g ≤ 1) (_hℓ : 0 ≤ L)
    (hD : 0 ≤ D) (hP : 0 ≤ P) (_hΔ : 0 ≤ Δ)
    (hf : IsFormResolvent μ S u z f G)
    (hF : IsFormResolvent μ S u Z F (V - a • Vᵧ))
    (hV : ∀ i, MemLp (fun φ => V φ i) 2 μ) (hVy : ∀ i, MemLp (fun φ => Vᵧ φ i) 2 μ)
    (hVy₁ : cubicFieldNorm μ Vᵧ ≤ 1)
    (hrem : cubicNorm μ (g⁻¹ • z + ν ^ 2 • Z) ≤ D * g)
    (ha : ‖a‖ ≤ P * g) (hVN : cubicFieldNorm μ V ≤ L)
    (hE : |(sqNormField μ V).toReal - E₀| ≤ Δ) :
    let C := D / (2 * Real.sqrt u) + ν ^ 2 * P
    |(sqNormField μ G).toReal / g ^ 2 - ν ^ 4 * E₀| ≤
      C * (C + 2 * ν ^ 2 * L) * g + ν ^ 4 * Δ := by
  intro C
  let U := (g⁻¹ : ℝ) • G
  let W := (-(ν ^ 2) : ℝ) • V
  let Q := U - W
  have hU (i : TorusSite N) : MemLp (fun φ => U φ i) 2 μ := (hf.2.2.1.2.1 i).const_smul (g⁻¹ : ℝ)
  have hW (i : TorusSite N) : MemLp (fun φ => W φ i) 2 μ := (hV i).const_smul (-(ν ^ 2) : ℝ)
  have hQ (i : TorusSite N) : MemLp (fun φ => Q φ i) 2 μ := (hU i).sub (hW i)
  have hv₁ : IsFormResolvent μ S u (g⁻¹ • z + ν ^ 2 • Z) (g⁻¹ • f + ν ^ 2 • F)
      (U + ν ^ 2 • (V - a • Vᵧ)) := cubic_form_resolvent_linear S hf hF _ _
  have hd : 0 < 2 * Real.sqrt u := mul_pos (by norm_num) (Real.sqrt_pos.mpr hu)
  have hvbound : cubicFieldNorm μ (U + ν ^ 2 • (V - a • Vᵧ)) ≤ D * g / (2 * Real.sqrt u) :=
    (cubic_form_resolvent_gradient_bound hu hv₁).trans (div_le_div_of_nonneg_right hrem hd.le)
  let A : ℂ := (ν ^ 2 : ℝ) * a
  have hQeq : Q = (U + ν ^ 2 • (V - a • Vᵧ)) + A • Vᵧ := by
    funext φ i
    simp only [Q, W, A, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_neg]
    ring
  have hQbound : cubicFieldNorm μ Q ≤ C * g := by
    rw [hQeq]
    refine (cubic_fieldNorm_add hv₁.2.2.1.2.1 (fun i => (hVy i).const_smul A)).trans ?_
    change cubicFieldNorm μ (U + ν ^ 2 • (V - a • Vᵧ)) + cubicFieldNorm μ (A • Vᵧ) ≤ _
    rw [cubic_fieldNorm_smul hVy]
    have hA : ‖A‖ ≤ ν ^ 2 * (P * g) := by
      rw [show A = ((ν ^ 2 : ℝ) : ℂ) * a by rfl, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)
    have h := mul_le_mul hA hVy₁ (show 0 ≤ cubicFieldNorm μ Vᵧ from Real.sqrt_nonneg _) (by positivity)
    dsimp only [C]
    exact (add_le_add hvbound h).trans_eq (by ring)
  have hWe : W = (-((ν ^ 2 : ℝ) : ℂ)) • V := by
    funext φ i
    simp only [W, Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_neg]
  have hWnorm : cubicFieldNorm μ W = ν ^ 2 * cubicFieldNorm μ V := by
    rw [hWe, cubic_fieldNorm_smul hV, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hUnorm : cubicFieldNorm μ U ≤ C * g + ν ^ 2 * L := by
    have he : U = Q + W := by simp [Q]
    rw [he]
    exact (cubic_fieldNorm_add hQ hW).trans (add_le_add hQbound
      (hWnorm.trans_le (mul_le_mul_of_nonneg_left hVN (sq_nonneg _))))
  have hUe : (sqNormField μ U).toReal = (sqNormField μ G).toReal / g ^ 2 := by
    rw [← cubic_fieldNorm_sq U, show cubicFieldNorm μ U = g⁻¹ * cubicFieldNorm μ G from
      cubic_fieldNorm_mul_real hf.2.2.1.2.1 (inv_nonneg.mpr hg.le), mul_pow, cubic_fieldNorm_sq G]
    rw [inv_pow, div_eq_mul_inv, mul_comm]
  have hWe' : (sqNormField μ W).toReal = ν ^ 4 * (sqNormField μ V).toReal := by
    rw [← cubic_fieldNorm_sq W, hWnorm, mul_pow, cubic_fieldNorm_sq V, ← pow_mul]
  have hCW : 0 ≤ C := by dsimp [C]; positivity
  have hdist :=
    (cubic_energy_sq_difference hU hW).trans (mul_le_mul hQbound
      (add_le_add hUnorm (hWnorm.trans_le (mul_le_mul_of_nonneg_left hVN (sq_nonneg _))))
      (add_nonneg
        (show 0 ≤ cubicFieldNorm μ U from Real.sqrt_nonneg _)
        (show 0 ≤ cubicFieldNorm μ W from Real.sqrt_nonneg _)) (mul_nonneg hCW hg.le))
  rw [hUe, hWe'] at hdist
  refine (abs_sub_le _ (ν ^ 4 * (sqNormField μ V).toReal) _).trans (add_le_add ?_ ?_)
  · refine hdist.trans ?_
    have he := mul_nonneg (mul_nonneg hCW hg.le) (mul_nonneg hCW (sub_nonneg.mpr hg₁))
    nlinarith only [he]
  · rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ν ^ 4)]
    exact mul_le_mul_of_nonneg_left hE (by positivity)

end Phi44.Proofs
