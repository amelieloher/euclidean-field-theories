module

public import YMFlow.M1.Proofs.Kcompare.TaylorApp

/-!
# Kcompare, helper: the pointwise bound of the conditional side (Step 2)

An abstract form: under a probability measure, with a weight `0 ≤ χ ≤ 1`, scores `L_1, L_2, L_{12}`
which are `E`-close to `F_1, F_2, δ` where `χ ≠ 0`, with `|F_i| ≤ P` there,
`⟨L_{12}⟩ - ⟨L_1L_2⟩ + ⟨L_1⟩⟨L_2⟩` is close to `δ - (Z_{12} - Z_1Z_2)` up to the errors
`|⟨1⟩ - 1|`, `|⟨F_1F_2⟩ - Z_{12}|`, `|⟨F_i⟩ - Z_i|`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Kcompare

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {χ : Ω → ℝ}

theorem int_bound (hχ0 : ∀ ω, 0 ≤ χ ω) (hχ1 : ∀ ω, χ ω ≤ 1) {g : Ω → ℝ} {c : ℝ}
    (hm : AEStronglyMeasurable (fun ω => χ ω * g ω) μ) (hb : ∀ ω, χ ω ≠ 0 → |g ω| ≤ c) (hc : 0 ≤ c) :
    Integrable (fun ω => χ ω * g ω) μ ∧ |∫ ω, χ ω * g ω ∂μ| ≤ c := by
  have hp : ∀ ω, ‖χ ω * g ω‖ ≤ c := by
    intro ω
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ0 ω)]
    by_cases h : χ ω = 0
    · rw [h, zero_mul]; exact hc
    · calc χ ω * |g ω| ≤ 1 * c := mul_le_mul (hχ1 ω) (hb ω h) (abs_nonneg _) zero_le_one
        _ = c := one_mul c
  refine ⟨Integrable.of_bound hm c (Filter.Eventually.of_forall hp), ?_⟩
  have := norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hp)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
  exact this

theorem int_diff_bound (hχ0 : ∀ ω, 0 ≤ χ ω) (hχ1 : ∀ ω, χ ω ≤ 1) {g h : Ω → ℝ} {c : ℝ}
    (hg : Integrable (fun ω => χ ω * g ω) μ) (hh : Integrable (fun ω => χ ω * h ω) μ)
    (hb : ∀ ω, χ ω ≠ 0 → |g ω - h ω| ≤ c) (hc : 0 ≤ c) :
    |∫ ω, χ ω * g ω ∂μ - ∫ ω, χ ω * h ω ∂μ| ≤ c := by
  rw [← integral_sub hg hh]
  have e : (fun ω => χ ω * g ω - χ ω * h ω) = fun ω => χ ω * (g ω - h ω) := by
    funext ω; ring
  rw [e]
  refine (int_bound hχ0 hχ1 ?_ hb hc).2
  rw [← e]
  exact (hg.sub hh).aestronglyMeasurable

/-- **The pointwise bound of the conditional side.** -/
theorem cond_bound (hχ0 : ∀ ω, 0 ≤ χ ω) (hχ1 : ∀ ω, χ ω ≤ 1) {L₁ L₂ L₁₂ F₁ F₂ : Ω → ℝ}
    {δ E P PZ Z₁ Z₂ Z₁₂ : ℝ}
    (m1 : AEStronglyMeasurable (fun ω => χ ω * L₁ ω) μ)
    (m2 : AEStronglyMeasurable (fun ω => χ ω * L₂ ω) μ)
    (m12 : AEStronglyMeasurable (fun ω => χ ω * L₁₂ ω) μ)
    (mL : AEStronglyMeasurable (fun ω => χ ω * (L₁ ω * L₂ ω)) μ)
    (mF1 : AEStronglyMeasurable (fun ω => χ ω * F₁ ω) μ)
    (mF2 : AEStronglyMeasurable (fun ω => χ ω * F₂ ω) μ)
    (mF : AEStronglyMeasurable (fun ω => χ ω * (F₁ ω * F₂ ω)) μ)
    (mχ : AEStronglyMeasurable χ μ)
    (hL1 : ∀ ω, χ ω ≠ 0 → |L₁ ω - F₁ ω| ≤ E) (hL2 : ∀ ω, χ ω ≠ 0 → |L₂ ω - F₂ ω| ≤ E)
    (hL12 : ∀ ω, χ ω ≠ 0 → |L₁₂ ω - δ| ≤ E)
    (hF1 : ∀ ω, χ ω ≠ 0 → |F₁ ω| ≤ P) (hF2 : ∀ ω, χ ω ≠ 0 → |F₂ ω| ≤ P)
    (hδ : |δ| ≤ 1) (hE : 0 ≤ E) (hP : 0 ≤ P) (hZ1 : |Z₁| ≤ PZ) :
    |(∫ ω, χ ω * L₁₂ ω ∂μ - ∫ ω, χ ω * (L₁ ω * L₂ ω) ∂μ +
        (∫ ω, χ ω * L₁ ω ∂μ) * ∫ ω, χ ω * L₂ ω ∂μ) - (δ - (Z₁₂ - Z₁ * Z₂))| ≤
      E + |∫ ω, χ ω ∂μ - 1| + E * (2 * P + E) + |∫ ω, χ ω * (F₁ ω * F₂ ω) ∂μ - Z₁₂| +
        (E + |∫ ω, χ ω * F₁ ω ∂μ - Z₁|) * (P + E) + PZ * (E + |∫ ω, χ ω * F₂ ω ∂μ - Z₂|) := by
  have hPE : 0 ≤ P + E := add_nonneg hP hE
  have hPZ : 0 ≤ PZ := (abs_nonneg _).trans hZ1
  -- integrability and bounds
  have iL1 := int_bound hχ0 hχ1 m1 (fun ω h => by
    have := hL1 ω h; have := hF1 ω h
    calc |L₁ ω| = |(L₁ ω - F₁ ω) + F₁ ω| := by ring_nf
      _ ≤ |L₁ ω - F₁ ω| + |F₁ ω| := abs_add_le _ _
      _ ≤ P + E := by linarith) hPE
  have iL2 := int_bound hχ0 hχ1 m2 (fun ω h => by
    have := hL2 ω h; have := hF2 ω h
    calc |L₂ ω| = |(L₂ ω - F₂ ω) + F₂ ω| := by ring_nf
      _ ≤ |L₂ ω - F₂ ω| + |F₂ ω| := abs_add_le _ _
      _ ≤ P + E := by linarith) hPE
  have iF1 := int_bound hχ0 hχ1 mF1 hF1 hP
  have iF2 := int_bound hχ0 hχ1 mF2 hF2 hP
  have iL12 := int_bound hχ0 hχ1 m12 (fun ω h => by
    have := hL12 ω h
    calc |L₁₂ ω| = |(L₁₂ ω - δ) + δ| := by ring_nf
      _ ≤ |L₁₂ ω - δ| + |δ| := abs_add_le _ _
      _ ≤ E + 1 := by linarith) (by linarith)
  have hLL : ∀ ω, χ ω ≠ 0 → |L₁ ω * L₂ ω - F₁ ω * F₂ ω| ≤ E * (2 * P + E) := by
    intro ω h
    have a1 := hL1 ω h; have a2 := hL2 ω h; have b1 := hF1 ω h; have b2 := hF2 ω h
    have c2 : |L₂ ω| ≤ P + E := by
      calc |L₂ ω| = |(L₂ ω - F₂ ω) + F₂ ω| := by ring_nf
        _ ≤ |L₂ ω - F₂ ω| + |F₂ ω| := abs_add_le _ _
        _ ≤ P + E := by linarith
    calc |L₁ ω * L₂ ω - F₁ ω * F₂ ω| = |(L₁ ω - F₁ ω) * L₂ ω + F₁ ω * (L₂ ω - F₂ ω)| := by ring_nf
      _ ≤ |L₁ ω - F₁ ω| * |L₂ ω| + |F₁ ω| * |L₂ ω - F₂ ω| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ E * (P + E) + P * E := by
          gcongr
      _ = E * (2 * P + E) := by ring
  have iLL := int_bound hχ0 hχ1 mL (fun ω h => by
    have := hLL ω h; have := hF1 ω h; have := hF2 ω h
    calc |L₁ ω * L₂ ω| = |(L₁ ω * L₂ ω - F₁ ω * F₂ ω) + F₁ ω * F₂ ω| := by ring_nf
      _ ≤ |L₁ ω * L₂ ω - F₁ ω * F₂ ω| + |F₁ ω * F₂ ω| := abs_add_le _ _
      _ ≤ E * (2 * P + E) + P * P := by
          rw [abs_mul]; gcongr
      ) (by positivity)
  have iFF := int_bound hχ0 hχ1 mF (fun ω h => by
    rw [abs_mul]; exact mul_le_mul (hF1 ω h) (hF2 ω h) (abs_nonneg _) hP) (mul_nonneg hP hP)
  have iχ : Integrable χ μ := by
    have := int_bound (g := fun _ => (1 : ℝ)) hχ0 hχ1 (by simpa using mχ)
      (fun _ _ => by simp) zero_le_one
    simpa using this.1
  -- the differences
  have d1 := int_diff_bound hχ0 hχ1 iL1.1 iF1.1 hL1 hE
  have d2 := int_diff_bound hχ0 hχ1 iL2.1 iF2.1 hL2 hE
  have dL := int_diff_bound hχ0 hχ1 iLL.1 iFF.1 hLL (by positivity)
  have d12 : |∫ ω, χ ω * L₁₂ ω ∂μ - δ * ∫ ω, χ ω ∂μ| ≤ E := by
    have hc : Integrable (fun ω => χ ω * δ) μ := iχ.mul_const δ
    have := int_diff_bound hχ0 hχ1 iL12.1 hc hL12 hE
    rwa [integral_mul_const, mul_comm] at this
  set I12 := ∫ ω, χ ω * L₁₂ ω ∂μ
  set IL := ∫ ω, χ ω * (L₁ ω * L₂ ω) ∂μ
  set I1 := ∫ ω, χ ω * L₁ ω ∂μ
  set I2 := ∫ ω, χ ω * L₂ ω ∂μ
  set a0 := ∫ ω, χ ω ∂μ
  set F12 := ∫ ω, χ ω * (F₁ ω * F₂ ω) ∂μ
  set f1 := ∫ ω, χ ω * F₁ ω ∂μ
  set f2 := ∫ ω, χ ω * F₂ ω ∂μ
  have hI2 : |I2| ≤ P + E := iL2.2
  have e1 : |I1 - Z₁| ≤ E + |f1 - Z₁| := by
    calc |I1 - Z₁| = |(I1 - f1) + (f1 - Z₁)| := by ring_nf
      _ ≤ |I1 - f1| + |f1 - Z₁| := abs_add_le _ _
      _ ≤ E + |f1 - Z₁| := by linarith
  have e2 : |I2 - Z₂| ≤ E + |f2 - Z₂| := by
    calc |I2 - Z₂| = |(I2 - f2) + (f2 - Z₂)| := by ring_nf
      _ ≤ |I2 - f2| + |f2 - Z₂| := abs_add_le _ _
      _ ≤ E + |f2 - Z₂| := by linarith
  have t1 : |I12 - δ| ≤ E + |a0 - 1| := by
    calc |I12 - δ| = |(I12 - δ * a0) + δ * (a0 - 1)| := by ring_nf
      _ ≤ |I12 - δ * a0| + |δ| * |a0 - 1| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ E + 1 * |a0 - 1| := by gcongr
      _ = E + |a0 - 1| := by ring
  have t2 : |IL - Z₁₂| ≤ E * (2 * P + E) + |F12 - Z₁₂| := by
    calc |IL - Z₁₂| = |(IL - F12) + (F12 - Z₁₂)| := by ring_nf
      _ ≤ |IL - F12| + |F12 - Z₁₂| := abs_add_le _ _
      _ ≤ E * (2 * P + E) + |F12 - Z₁₂| := by linarith
  have t3 : |I1 * I2 - Z₁ * Z₂| ≤ (E + |f1 - Z₁|) * (P + E) + PZ * (E + |f2 - Z₂|) := by
    calc |I1 * I2 - Z₁ * Z₂| = |(I1 - Z₁) * I2 + Z₁ * (I2 - Z₂)| := by ring_nf
      _ ≤ |I1 - Z₁| * |I2| + |Z₁| * |I2 - Z₂| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (E + |f1 - Z₁|) * (P + E) + PZ * (E + |f2 - Z₂|) := by
          gcongr
  calc |(I12 - IL + I1 * I2) - (δ - (Z₁₂ - Z₁ * Z₂))|
      = |(I12 - δ) - (IL - Z₁₂) + (I1 * I2 - Z₁ * Z₂)| := by ring_nf
    _ ≤ |I12 - δ| + |IL - Z₁₂| + |I1 * I2 - Z₁ * Z₂| := by
        refine (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ _ := by linarith

end YMFlow.M1.Kcompare
