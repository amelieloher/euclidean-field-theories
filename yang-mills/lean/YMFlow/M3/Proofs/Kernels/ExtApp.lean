module

public import YMFlow.M3.Proofs.Kernels.ClConv
public import YMFlow.M3.Statements.Frames

/-!
# l.kernels, helper: applying x.extension

For `f ∈ S^{-a}` (`a ≤ 5`), zero for `|k| ≥ 1`, x.extension (`R = 2`, `C = 0`) gives: the integrands are integrable,
`fourierExt χ a f` is smooth and in `S^{a-4,1}`.
-/

@[expose] public section

noncomputable section

open Set Metric

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

lemma contDiffOn_ne_zero_of_isSy {a : ℝ} {f : (Dir → ℝ) → ℂ} (hf : IsSy a f)
    (hz : ∀ k, 1 ≤ enorm4 k → f k = 0) : ContDiffOn ℝ ∞ f {k | k ≠ 0} := by
  intro k hk
  rcases lt_or_ge ‖k‖ 2 with h1 | h1
  · exact (hf.1.contDiffAt (isOpen_Om.mem_nhds ⟨hk, by linarith⟩)).contDiffWithinAt
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show (1 : ℝ) < ‖k‖ by linarith)] with v hv
    exact hz v ((le_of_lt hv).trans (Lib.Poly.norm_le_enorm4 v))

/-- **x.extension for a symbol of `S^{-a}`.** -/
theorem ext_app (hE : M3.Extension.Stmt) {χ : ℝ → ℝ} (hχ : IsCutoff χ) {a : ℕ} (ha : a ≤ 5)
    {f : (Dir → ℝ) → ℂ} (hf : IsSy (-(a : ℝ)) f) (hz : ∀ k, 1 ≤ enorm4 k → f k = 0) :
    (∀ x, MeasureTheory.Integrable (M3.Extension.extIntegrand χ a f x)) ∧
      ContDiff ℝ ∞ (M3.Extension.fourierExt χ a f) ∧ IsCl ((a : ℝ) - 4) 1 (M3.Extension.fourierExt χ a f) := by
  obtain ⟨C, hC0, hC⟩ := hf.bound
  have hb : ∀ (q : ℕ) (k : Dir → ℝ), k ≠ 0 → enorm4 k ≤ 1 →
      ‖iteratedFDeriv ℝ q f k‖ ≤ (C q * 2 ^ |(-(a : ℝ) - q)|) * enorm4 k ^ (-(a : ℝ) - q) *
        (Real.log 2 + |Real.log (enorm4 k)| + 1) ^ (0 : ℝ) := by
    intro q k hk hk1
    have hk1' : ‖k‖ ≤ 1 := (Lib.Poly.norm_le_enorm4 k).trans hk1
    have hkO : k ∈ Om := ⟨hk, by linarith⟩
    rw [Real.rpow_zero, mul_one, ← iteratedFDerivWithin_of_isOpen q isOpen_Om hkO]
    refine (hC q k hkO hk1').trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_rpow_le hk _) (hC0 q)
  obtain ⟨Cq, hCq⟩ := hE χ hχ a ha (fun _ => f) 0 (fun q => C q * 2 ^ |(-(a : ℝ) - q)|)
    fun R _ => ⟨contDiffOn_ne_zero_of_isSy hf hz, hz, fun q k hk hk1 => by
      have := hb q k hk hk1
      simpa only [Real.rpow_zero, mul_one] using this⟩
  obtain ⟨hint, hcd, hbd⟩ := hCq 2 le_rfl
  refine ⟨hint, hcd, isCl_of_far hcd fun q => ⟨Cq q, fun x hx => ?_⟩⟩
  have := hbd q x hx
  simp only [max_self, zero_add, Real.rpow_one] at this
  exact this

end YMFlow.M3.Proofs.Kernels
