module

public import YMFlow.M2.Statements.Main
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.OneStep.OneStep06

/-!
# x.fvariance: the plaquette, the variance and the estimates (05:136-143)

* `F = ρ(U(p))` read on the torus through the periodic extension is `plaqRho`; `F` on `ℤ⁴` is a smooth gauge
  invariant function of the four links of `p` (the hypotheses of x.covexp).
* `cov_m[F,F] = E(F - EF)²` for a probability law.
* The estimates of 05:139-143: from `|β²v - s| ≤ C₁/β`, `s ≥ v₀ > 0` and `|ā - β| ≤ C₂/β`, above a floor,
  `v > 0`, `|β²v - s| ≤ C/β` and `|s/v - ā²| ≤ C ā`.
-/

public section

noncomputable section

open MeasureTheory

namespace YMFlow.M2.Proofs.FVariance

open YMFlow

variable {N : ℕ}

/-- `ρ(U(p))` at the periodic extension of a torus field is `ρ(U(p))` on the torus. -/
theorem plaqRhoZ_periodic (L : ℕ+) (U : Field (Torus L) (SU N)) :
    plaqRhoZ (periodic L U) = plaqRho U := by
  have h0 : proj L (0 : Pt ℤ) = 0 := by
    funext k
    simp [proj]
  simp only [plaqRhoZ, plaqFn, plaqRho, hol, plaqJ, plaq0, periodic, projLink, Nat.cast_zero,
    zero_smul, zero_add, h0, YMFlow.Lib.Misc.proj_unit]

/-- `F = ρ(U(p))` on `ℤ⁴` depends on the links of `p` only. -/
theorem dependsOn_plaq : DependsOn (plaqRhoZ (N := N)) (plaqSupport : Set (Link ℤ)) :=
  YMFlow.Lib.OneStep.dependsOn_wilsonCoverTerm (plaqJ 0)

/-- `F = ρ(U(p))` on `ℤ⁴` is smooth in the links of `p`. -/
theorem isCk_plaq : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (plaqRhoZ (N := N)) plaqSupport :=
  YMFlow.Lib.OneStep.isCk_wil (plaqJ 0)

/-- `F = ρ(U(p))` on `ℤ⁴` is gauge invariant. -/
theorem gauge_plaq : GaugeInv (plaqRhoZ (N := N)) :=
  YMFlow.Lib.OneStep.gauge_wilsonCoverTerm (plaqJ 0)

/-- `E(f - Ef)² = E f² - (E f)²` for a probability measure. -/
theorem var_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : Integrable f μ) (hff : Integrable (fun x => f x * f x) μ) :
    ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ = ∫ x, f x * f x ∂μ - (∫ x, f x ∂μ) * ∫ x, f x ∂μ := by
  set c := ∫ y, f y ∂μ
  have e : (fun x => (f x - c) ^ 2) = fun x => (f x * f x - (2 * c) * f x) + c ^ 2 := by
    funext x
    ring
  have i1 : Integrable (fun x => f x * f x - (2 * c) * f x) μ := hff.sub (hf.const_mul _)
  have e1 : ∫ x, (f x * f x - (2 * c) * f x + c ^ 2) ∂μ =
      ∫ x, (f x * f x - (2 * c) * f x) ∂μ + ∫ _x, c ^ 2 ∂μ := integral_add i1 (integrable_const _)
  have e2 : ∫ x, (f x * f x - (2 * c) * f x) ∂μ = ∫ x, f x * f x ∂μ - ∫ x, (2 * c) * f x ∂μ :=
    integral_sub hff (hf.const_mul _)
  rw [e, e1, e2, integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  ring

/-- **The estimates of 05:139-143.** With `v₀ ≤ s`, `|β²v - s| ≤ C₁β⁻¹`, `|ā - β| ≤ C₂β⁻¹` and `β` above
the floor `1 + 2C₂ + 2|C₁|/v₀`: `v > 0`, (e.fvariance) with `C = |C₁| + 4|C₁|/v₀ + 3C₂`, and
(e.responsevalue) `|s v⁻¹ - ā²| ≤ C ā`. -/
theorem estimates {C₁ C₂ v₀ s v β a : ℝ} (hv₀ : 0 < v₀) (hs : v₀ ≤ s) (hC₂ : 0 < C₂)
    (hβ : 1 + 2 * C₂ + 2 * |C₁| / v₀ ≤ β) (hcov : |β ^ 2 * v - s| ≤ C₁ * β⁻¹)
    (ha : |a - β| ≤ C₂ * β⁻¹) :
    0 < v ∧ |β ^ 2 * v - s| ≤ (|C₁| + 4 * |C₁| / v₀ + 3 * C₂) / β ∧
      |s * v⁻¹ - a ^ 2| ≤ (|C₁| + 4 * |C₁| / v₀ + 3 * C₂) * a := by
  have hA : 0 ≤ |C₁| := abs_nonneg _
  have hq : 0 ≤ 2 * |C₁| / v₀ := by positivity
  have hβ1 : 1 ≤ β := by linarith
  have hβ0 : 0 < β := by linarith
  have hβi : β⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hβ1
  have hβi0 : 0 < β⁻¹ := inv_pos.2 hβ0
  -- `|C₁|/β ≤ v₀/2`
  have hCb : |C₁| * β⁻¹ ≤ v₀ / 2 := by
    have h1 : 2 * |C₁| ≤ β * v₀ := by
      have := (div_le_iff₀ hv₀).1 (show 2 * |C₁| / v₀ ≤ β by linarith)
      linarith
    rw [← div_eq_mul_inv, div_le_iff₀ hβ0]
    linarith
  have hc1 : C₁ * β⁻¹ ≤ |C₁| * β⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self _) hβi0.le
  have hlow : v₀ / 2 ≤ β ^ 2 * v := by
    have := (abs_le.1 hcov).1
    linarith
  have hv : 0 < v := by
    have : 0 < β ^ 2 * v := by linarith
    exact pos_of_mul_pos_right this (by positivity)
  -- `ā ≥ β/2`
  have haβ : β / 2 ≤ a := by
    have h1 := (abs_le.1 ha).1
    have h2 : C₂ * β⁻¹ ≤ C₂ := mul_le_of_le_one_right hC₂.le hβi
    linarith
  have ha0 : 0 < a := by linarith
  set C := |C₁| + 4 * |C₁| / v₀ + 3 * C₂ with hC
  have hq4 : 0 ≤ 4 * |C₁| / v₀ := by positivity
  refine ⟨hv, ?_, ?_⟩
  · rw [div_eq_mul_inv]
    refine hcov.trans (hc1.trans (mul_le_mul_of_nonneg_right ?_ hβi0.le))
    linarith
  -- `|s/v - β²| ≤ 4|C₁|ā/v₀`
  have h1 : |s * v⁻¹ - β ^ 2| ≤ 4 * |C₁| / v₀ * a := by
    have e : s * v⁻¹ - β ^ 2 = (s - β ^ 2 * v) * v⁻¹ := by field_simp
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hv), ← div_eq_mul_inv, div_le_iff₀ hv, abs_sub_comm]
    have hb : |β ^ 2 * v - s| ≤ |C₁| * β⁻¹ := hcov.trans hc1
    -- `|C₁|β⁻¹ ≤ (4|C₁|/v₀)(β/2)(v₀/(2β²))`
    have key : |C₁| * β⁻¹ ≤ 4 * |C₁| / v₀ * (β / 2) * v := by
      have hv' : v₀ / (2 * β ^ 2) ≤ v := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      calc |C₁| * β⁻¹ = 4 * |C₁| / v₀ * (β / 2) * (v₀ / (2 * β ^ 2)) := by
            field_simp
            ring
        _ ≤ 4 * |C₁| / v₀ * (β / 2) * v :=
            mul_le_mul_of_nonneg_left hv' (by positivity)
    have : 4 * |C₁| / v₀ * (β / 2) * v ≤ 4 * |C₁| / v₀ * a * v :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haβ hq4) hv.le
    linarith
  -- `|β² - ā²| ≤ 3C₂ā`
  have h2 : |β ^ 2 - a ^ 2| ≤ 3 * C₂ * a := by
    have e : β ^ 2 - a ^ 2 = (a - β) * (-(β + a)) := by ring
    rw [e, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < β + a)]
    have h3 : |a - β| * (β + a) ≤ C₂ * β⁻¹ * (β + a) :=
      mul_le_mul_of_nonneg_right ha (by linarith)
    have h4 : C₂ * β⁻¹ * (β + a) = C₂ + C₂ * (a * β⁻¹) := by field_simp
    have h5 : a * β⁻¹ ≤ a := mul_le_of_le_one_right ha0.le hβi
    have h6 : C₂ * (a * β⁻¹) ≤ C₂ * a := mul_le_mul_of_nonneg_left h5 hC₂.le
    have h7 : C₂ ≤ 2 * C₂ * a := by nlinarith
    linarith
  calc |s * v⁻¹ - a ^ 2| = |(s * v⁻¹ - β ^ 2) + (β ^ 2 - a ^ 2)| := by ring_nf
    _ ≤ |s * v⁻¹ - β ^ 2| + |β ^ 2 - a ^ 2| := abs_add_le _ _
    _ ≤ 4 * |C₁| / v₀ * a + 3 * C₂ * a := add_le_add h1 h2
    _ ≤ C * a := by
        rw [hC]
        nlinarith

end YMFlow.M2.Proofs.FVariance
