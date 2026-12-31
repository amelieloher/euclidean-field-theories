module

public import SigmaModel.Proofs.Range.Local.TimeKernel
public import SigmaModel.Proofs.Range.Local.UniformSum

/-!
# The filter and its two time averages (P2:L6501–L6538)

`exists_filter` collects what the proof of p.range.local uses of the filter: the multiplier
`m(r) = ∫ sin(t√r)/√r dρs(t)` approximates `1/(r + a²)`, and `r m(r)` is one minus a probability
average of cosines, with times at most `kL`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace SigmaModel.RangeLocal

open Bg

theorem exists_filter {a L : ℝ} (ha : 0 ≤ a) (hL : 0 < L) (k : ℕ) :
    ∃ (ρs ρc : Measure ℝ) (q : ℝ≥0 → ℝ), IsFiniteMeasure ρs ∧ IsFiniteMeasure ρc ∧
      (∀ᵐ t ∂ρs, t ∈ Icc 0 (k * L)) ∧ (∀ᵐ t ∂ρc, t ∈ Icc 0 (k * L)) ∧
      ρs.real univ ≤ k * L ∧ a * ρs.real univ ≤ 1 ∧ ρc.real univ = 1 ∧ Measurable q ∧
      (∀ r : ℝ≥0, ((r : ℝ) + a ^ 2) * ∫ t, waveSine r t ∂ρs = 1 - q r) ∧
      (∀ r : ℝ≥0, (r : ℝ) * ∫ t, waveSine r t ∂ρs = 1 - ∫ t, Real.cos (t * √(r : ℝ)) ∂ρc) ∧
      ∀ r : ℝ≥0, |q r| ≤ 1 ∧ (2 ≤ L ^ 2 * r ∨ 2 ≤ L ^ 2 * a ^ 2 → |q r| ≤ (4 / 5) ^ k) := by
  let η := uniformTime L k
  let M : ℝ := k * L
  have hp : IsProbabilityMeasure η := uniformTime_probability k hL
  have hη : ∀ᵐ s ∂η, s ∈ Icc 0 M := uniformTime_ae k hL
  let D := ∫ s, Real.cosh (a * s) ∂η
  have hbdd {f : ℝ → ℝ} (hf : Continuous f) : Integrable f η := by
    obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_bound_of_continuousOn hf.continuousOn
    exact Integrable.of_bound hf.aestronglyMeasurable A (hη.mono hA)
  have hcosh : Integrable (fun s => Real.cosh (a * s)) η := hbdd (by fun_prop)
  have hD1 : 1 ≤ D := by
    calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂η := by simp
      _ ≤ D := integral_mono (integrable_const _) hcosh fun s => Real.one_le_cosh _
  have hD : 0 < D := one_pos.trans_le hD1
  have hDk : 2 ≤ L ^ 2 * a ^ 2 → (5 / 4) ^ k ≤ D := by
    intro h
    have ha0 : a ≠ 0 := by rintro rfl; norm_num at h
    change _ ≤ ∫ s, Real.cosh (a * s) ∂uniformTime L k
    rw [uniformTime_cosh k hL ha0]
    exact pow_le_pow_left₀ (by norm_num) (le_sinhc (by positivity) (by nlinarith)) k
  let cs : ℝ → ℝ := fun x => Real.cosh (a * x)
  let sn : ℝ → ℝ := fun x => a * Real.sinh (a * x)
  have hcs : Continuous cs := by fun_prop
  have hsn : Continuous sn := by fun_prop
  have hcs0 (x : ℝ) (_ : 0 ≤ x) : 0 ≤ cs x := (Real.cosh_pos _).le
  have hsn0 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ sn x :=
    mul_nonneg ha (Real.sinh_nonneg_iff.2 (mul_nonneg ha hx))
  have hRs {f : ℝ → ℝ} (hf : Continuous f) := integral_retarded hη hcs hcs0 hf
  have hRc {f : ℝ → ℝ} (hf : Continuous f) := integral_retarded hη hsn hsn0 hf
  have hfs : IsFiniteMeasure (retarded η M cs) := (hRs continuous_const (f := fun _ => 1)).1
  have hfc : IsFiniteMeasure (retarded η M sn) := (hRc continuous_const (f := fun _ => 1)).1
  let e : ℝ≥0∞ := ENNReal.ofReal D⁻¹
  have he : e.toReal = D⁻¹ := ENNReal.toReal_ofReal (inv_nonneg.2 hD.le)
  have hint (ν : Measure ℝ) (f : ℝ → ℝ) : ∫ t, f t ∂(e • ν) = D⁻¹ * ∫ t, f t ∂ν := by
    rw [integral_smul_measure, he, smul_eq_mul]
  have hreal (ν : Measure ℝ) : ν.real univ = ∫ _, (1 : ℝ) ∂ν := by simp
  have hbddc {f : ℝ → ℝ} (hf : Continuous f) : Integrable f (retarded η M sn) := by
    obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_bound_of_continuousOn hf.continuousOn
    exact Integrable.of_bound hf.aestronglyMeasurable A
      (retarded_ae.mono fun t ht => hA t ⟨ht.1.le, ht.2⟩)
  have hmom (r : ℝ≥0) : (r : ℝ) * ∫ t, waveSine r t ∂(e • retarded η M cs) =
      1 - ∫ t, Real.cos (t * √(r : ℝ)) ∂(e • (η + retarded η M sn)) := by
    have hc : Continuous fun t : ℝ => Real.cos (t * √(r : ℝ)) := by fun_prop
    rw [hint, hint, integral_add_measure (hbdd hc) (hbddc hc), (hRs (continuous_waveSine_time r)).2.2,
      (hRc hc).2.2, mul_left_comm, ← integral_const_mul]
    have h1 : (fun s => (r : ℝ) * ∫ u in (0 : ℝ)..s, cs (s - u) * waveSine r u) =
        fun s => Real.cosh (a * s) - Real.cos (s * √(r : ℝ)) -
          ∫ u in (0 : ℝ)..s, sn (s - u) * Real.cos (u * √(r : ℝ)) :=
      funext fun s => kernel_moment a s r
    have h2 : Integrable (fun s => Real.cosh (a * s) - Real.cos (s * √(r : ℝ))) η := hcosh.sub (hbdd hc)
    rw [h1, integral_sub h2 (hRc hc).2.1, integral_sub hcosh (hbdd hc)]
    have halg (A B : ℝ) : D⁻¹ * (D - A - B) = 1 - D⁻¹ * (A + B) := by
      field_simp
      ring
    exact halg _ _
  refine ⟨e • retarded η M cs, e • (η + retarded η M sn),
    fun r => D⁻¹ * Real.sinc (L * √(r : ℝ)) ^ k, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmom, ?_⟩
  · exact ⟨by simpa [e] using ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  · exact ⟨by simpa [e, mul_add, ENNReal.ofReal_lt_top] using
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (retarded η M sn) univ)⟩
  · exact Measure.smul_absolutelyContinuous.ae_le (retarded_ae.mono fun t ht => ⟨ht.1.le, ht.2⟩)
  · exact Measure.smul_absolutelyContinuous.ae_le
      ((ae_add_measure_iff).2 ⟨hη, retarded_ae.mono fun t ht => ⟨ht.1.le, ht.2⟩⟩)
  · rw [hreal, hint, (hRs continuous_const).2.2, inv_mul_le_iff₀ hD, mul_comm D, ← integral_const_mul]
    refine integral_mono_ae (hRs continuous_const).2.1 (hcosh.const_mul _) ?_
    filter_upwards [hη] with s hs
    calc ∫ u in (0 : ℝ)..s, cs (s - u) * 1 ≤ ∫ _ in (0 : ℝ)..s, Real.cosh (a * s) := by
          refine intervalIntegral.integral_mono_on hs.1 (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu => ?_
          rw [mul_one]
          refine Real.cosh_le_cosh.2 ?_
          rw [abs_of_nonneg (mul_nonneg ha (by linarith [hu.2])), abs_of_nonneg (mul_nonneg ha hs.1)]
          exact mul_le_mul_of_nonneg_left (by linarith [hu.1]) ha
      _ = s * Real.cosh (a * s) := by simp
      _ ≤ M * Real.cosh (a * s) := mul_le_mul_of_nonneg_right hs.2 (Real.cosh_pos _).le
  · rw [hreal, hint, (hRs continuous_const).2.2, mul_left_comm, inv_mul_le_iff₀ hD, mul_one,
      ← integral_const_mul]
    refine integral_mono_ae ((hRs continuous_const).2.1.const_mul _) hcosh ?_
    filter_upwards [hη] with s hs
    have h : a * ∫ u in (0 : ℝ)..s, cs (s - u) * 1 = Real.sinh (a * s) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
        (f := fun u => -Real.sinh (a * (s - u))) (f' := fun u => a * (cs (s - u) * 1))
        (fun u _ => by
          have h : HasDerivAt (fun u : ℝ => a * (s - u)) (-a) u := by
            simpa using ((hasDerivAt_id u).const_sub s).const_mul a
          exact h.sinh.neg.congr_deriv (by simp only [cs]; ring))
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [← intervalIntegral.integral_const_mul, h]
      simp
    change a * ∫ u in (0 : ℝ)..s, cs (s - u) * 1 ≤ _
    rw [h]
    exact (Real.sinh_lt_cosh _).le
  · have h := hmom 0
    simp only [NNReal.coe_zero, zero_mul, Real.sqrt_zero, mul_zero, Real.cos_zero] at h
    rw [hreal]
    linarith
  · fun_prop
  · intro r
    rw [hint, (hRs (continuous_waveSine_time r)).2.2, mul_left_comm, ← integral_const_mul]
    have h1 : (fun s => ((r : ℝ) + a ^ 2) * ∫ u in (0 : ℝ)..s, cs (s - u) * waveSine r u) =
        fun s => Real.cosh (a * s) - Real.cos (s * √(r : ℝ)) :=
      funext fun s => kernel_shifted a s r
    rw [h1, integral_sub hcosh (hbdd (by fun_prop)), uniformTime_cos k hL]
    change D⁻¹ * (D - _) = _
    field_simp
  · intro r
    have hs1 : |Real.sinc (L * √(r : ℝ)) ^ k| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)
    have hDi : D⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hD1
    have hDi0 : 0 ≤ D⁻¹ := inv_nonneg.2 hD.le
    dsimp only
    rw [abs_mul, abs_of_nonneg hDi0]
    refine ⟨(mul_le_mul hDi hs1 (abs_nonneg _) one_pos.le).trans_eq (one_mul 1), ?_⟩
    rintro (h | h)
    · have h2 : |Real.sinc (L * √(r : ℝ)) ^ k| ≤ (4 / 5) ^ k := by
        rw [abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) (abs_sinc_le ?_) k
        rw [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ r from r.2)]
        exact h
      calc D⁻¹ * |Real.sinc (L * √(r : ℝ)) ^ k| ≤ 1 * (4 / 5) ^ k :=
            mul_le_mul hDi h2 (abs_nonneg _) one_pos.le
        _ = _ := one_mul _
    · calc D⁻¹ * |Real.sinc (L * √(r : ℝ)) ^ k| ≤ ((5 / 4) ^ k)⁻¹ * 1 :=
            mul_le_mul (inv_anti₀ (by positivity) (hDk h)) hs1 (abs_nonneg _) (by positivity)
        _ = _ := by rw [mul_one, ← inv_pow]; norm_num

end SigmaModel.RangeLocal
