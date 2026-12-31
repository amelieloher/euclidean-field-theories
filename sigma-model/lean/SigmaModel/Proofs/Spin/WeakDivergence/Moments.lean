module

public import SigmaModel.Proofs.Bg.Lp.Tools.LpTools

/-!
# Weighted scalar moments and the quadratic estimate (L3597–L3602)
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.SpinWeakDivergenceProof

/-- Taking a positive power rescales the integrability exponent. -/
theorem norm_power {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {f : Ω → E} {p q t : ℝ} (hq : 0 < q) (ht : 0 < t)
    (hqt : q * t = p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    MemLp (fun x => ‖f x‖ ^ t) (ENNReal.ofReal q) μ ∧
      lpNorm (fun x => ‖f x‖ ^ t) (ENNReal.ofReal q) μ =
        lpNorm f (ENNReal.ofReal p) μ ^ t := by
  have he : eLpNorm (fun x => ‖f x‖ ^ t) (ENNReal.ofReal q) μ =
      eLpNorm f (ENNReal.ofReal p) μ ^ t := by
    rw [eLpNorm_norm_rpow f hf.aestronglyMeasurable ht, ← ENNReal.ofReal_mul hq.le, hqt]
  have hm : MemLp (fun x => ‖f x‖ ^ t) (ENNReal.ofReal q) μ := by
    rw [memLp_iff, he]
    exact ENNReal.rpow_lt_top_of_nonneg ht.le hf.eLpNorm_ne_top
  exact ⟨hm, by simp only [← toReal_eLpNorm, he, ENNReal.toReal_rpow]⟩

/-- The integral of the norm to the pth power equals the pth power of its Lp norm. -/
theorem abs_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun x => |f x| ^ p) μ ∧
      (∫ x, |f x| ^ p ∂μ) = lpNorm f (ENNReal.ofReal p) μ ^ p := by
  obtain ⟨hm, he⟩ := norm_power zero_lt_one hp (one_mul p) hf
  rw [ENNReal.ofReal_one] at hm he
  rw [lpNorm_one_eq_integral_norm hm.aestronglyMeasurable] at he
  exact ⟨by simpa [Real.norm_eq_abs] using (memLp_one_iff_integrable.mp hm),
    by simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using he⟩

/-- Hölder with a possibly zero power of one factor. -/
theorem weighted_product {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : 0 ≤ t)
    (hrec : t / p + q⁻¹ = 1) (hf : MemLp f (ENNReal.ofReal p) μ)
    (hg : MemLp g (ENNReal.ofReal q) μ) (hn : ∀ x, 0 ≤ g x) :
    Integrable (fun x => |f x| ^ t * g x) μ ∧
      (∫ x, |f x| ^ t * g x ∂μ) ≤
        lpNorm f (ENNReal.ofReal p) μ ^ t * lpNorm g (ENNReal.ofReal q) μ := by
  by_cases hzero : t = 0
  · subst t
    have hq' : q = 1 := by
      have hh : q⁻¹ = 1 := by simpa using hrec
      simpa using congrArg Inv.inv hh
    subst q
    rw [ENNReal.ofReal_one] at hg
    simp only [Real.rpow_zero, one_mul, ENNReal.ofReal_one]
    exact ⟨memLp_one_iff_integrable.mp hg, by
      rw [lpNorm_one_eq_integral_norm hg.aestronglyMeasurable]
      simp [Real.norm_eq_abs, abs_of_nonneg (hn _)]⟩
  have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
  obtain ⟨hm, he⟩ := norm_power (div_pos hp ht') ht' (div_mul_cancel₀ _ hzero) hf
  have h := Bg.LpTools.memLp_mul_and_lpNorm_le zero_lt_one (div_pos hp ht') hq
    (by simpa [inv_div] using hrec) hm hg
  rw [ENNReal.ofReal_one] at h
  have hmem : Integrable (fun x => ‖f x‖ ^ t * g x) μ :=
    memLp_one_iff_integrable.mp h.1
  rw [lpNorm_one_eq_integral_norm h.1.aestronglyMeasurable, he] at h
  refine ⟨by simpa [Real.norm_eq_abs] using hmem, ?_⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hn _))] using h.2

/-- Solving the quadratic obtained from the adjoint test. -/
theorem quadratic_bound {p X A B : ℝ} (hp : 2 ≤ p) (hX : 0 ≤ X)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : X ^ p ≤ X ^ (p - 2) * A + X ^ (p - 1) * B) :
    X ≤ Real.sqrt A + B := by
  by_contra! hbad
  have hpos : 0 < X := lt_of_le_of_lt (add_nonneg (Real.sqrt_nonneg A) hB) hbad
  have hs (t : ℝ) (ht : 0 ≤ t) : X ^ (p - 2 + t) = X ^ (p - 2) * X ^ t :=
    Real.rpow_add_of_nonneg hX (sub_nonneg.mpr hp) ht
  have h2 : X ^ p = X ^ (p - 2) * X ^ 2 := by
    simpa only [show p - 2 + 2 = p by ring, Real.rpow_two] using hs 2 zero_le_two
  have h1 : X ^ (p - 1) = X ^ (p - 2) * X := by
    simpa only [show p - 2 + 1 = p - 1 by ring, Real.rpow_one] using hs 1 zero_le_one
  rw [h2, h1, mul_assoc, ← mul_add] at h
  have hquad := le_of_mul_le_mul_left h (Real.rpow_pos_of_pos hpos _)
  have hlt : A < (X - B) * X := by
    calc
      A = Real.sqrt A * Real.sqrt A := (Real.mul_self_sqrt hA).symm
      _ ≤ Real.sqrt A * X := mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg A)
      _ < (X - B) * X := mul_lt_mul_of_pos_right (by linarith) hpos
  nlinarith only [hquad, hlt]

end SigmaModel.SpinWeakDivergenceProof
