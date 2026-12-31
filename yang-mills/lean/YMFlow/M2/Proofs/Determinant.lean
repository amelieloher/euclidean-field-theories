module

public import YMFlow.M2.Statements.OneLoop
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# l.determinant (Lemma 11.8)

From x.detinterp, the difference is `-(2η²) ∫_0^1 [t²]Tr(𝒪𝒳 - 𝒪'𝒵) dϑ`; by x.blocksymbols the integrand is at
most `2C/η` for `0 < η ≤ 1`, so the difference is at most `4Cη` and tends to `0` as `η → 0⁺`.
-/

public section

open MeasureTheory Filter Topology

namespace YMFlow.M2.Proofs.Determinant

/-- For `0 < η ≤ 1` the difference of the statement is at most `4Cη`. -/
private theorem diff_le {N : ℕ} {ε : ℝ} (K : _root_.YMFlow.Construction N ε)
    (hI : _root_.YMFlow.M2.DetInterp.Stmt N ε K) {q : ℕ} (hq : 1 ≤ q) (Fd : _root_.YMFlow.M2.PertFlow K q)
    (C : ℝ) (X : _root_.YMFlow.Lie N) (hX : ‖X‖ = 1) (η : ℝ) (hη : 0 < η)
    (hC : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      |((_root_.YMFlow.M2.Oresolv K (Fd.Winf 0) X θ η).mul (_root_.YMFlow.M2.Xgen K (Fd.Winf 0) X θ)).Tr 2|
          ≤ C / η ∧
      |((_root_.YMFlow.M2.Oresolv' K (Fd.Winf 0) X θ η).mul (_root_.YMFlow.M2.Zgen K.b X θ)).Tr 2| ≤ C / η) :
    ‖(_root_.YMFlow.M2.CinvOp K (Fd.Winf 0) X + (η ^ 2) • _root_.YMFlow.TKernel.one).trLog 2 -
        (_root_.YMFlow.regEnergy2 (Fd.Winf 0) X η - _root_.YMFlow.regEnergy2 (Fd.Winf 0) X (K.b * η))‖ ≤
      4 * C * η := by
  obtain ⟨-, -, hEq⟩ := hI q hq Fd X hX η hη
  have hint : ‖∫ θ in (0 : ℝ)..1, _root_.YMFlow.M2.variationTerm K (Fd.Winf 0) X θ η‖ ≤ 2 * C / η * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => ?_
    rw [Set.uIoc_of_le zero_le_one] at hθ
    obtain ⟨h1, h2⟩ := hC θ ⟨hθ.1.le, hθ.2⟩
    rw [Real.norm_eq_abs]
    unfold _root_.YMFlow.M2.variationTerm
    calc _ ≤ _ := abs_sub _ _
      _ ≤ C / η + C / η := add_le_add h1 h2
      _ = 2 * C / η := by ring
  rw [show ∀ a b c : ℝ, a - (b - c) = a - b + c from fun a b c => by ring, hEq, norm_mul]
  calc ‖-(2 * η ^ 2)‖ * ‖∫ θ in (0 : ℝ)..1, _root_.YMFlow.M2.variationTerm K (Fd.Winf 0) X θ η‖
      ≤ 2 * η ^ 2 * (2 * C / η * |1 - 0|) := by
        rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hint (by positivity)
    _ = 4 * C * η := by field_simp; norm_num; ring

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.DetInterp.Stmt N ε K) → (_root_.YMFlow.M2.BlockSymbols.Stmt N ε K) →
      _root_.YMFlow.M2.Determinant.Stmt N ε K := by
  intro N ε K hI hB q hq Fd X hX
  obtain ⟨C, hC⟩ := hB q hq Fd
  have hlim : Tendsto (fun η : ℝ => 4 * C * η) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have h : Tendsto (fun η : ℝ => 4 * C * η) (𝓝 0) (𝓝 (4 * C * 0)) := tendsto_const_nhds.mul tendsto_id
    rwa [mul_zero] at h
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
  exact diff_le K hI hq Fd C X hX η hη.1 (hC X hX η hη.1 hη.2.le)

end YMFlow.M2.Proofs.Determinant
