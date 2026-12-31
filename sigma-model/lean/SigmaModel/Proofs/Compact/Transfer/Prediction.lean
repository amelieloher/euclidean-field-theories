module

public import SigmaModel.Proofs.Compact.Transfer.Spatial
public import SigmaModel.Statements.Compact.Kernels

/-! Weighted prediction and normalization estimates, P2:L1120–1129. -/

public section

namespace SigmaModel.CompactTransfer

open Compact

noncomputable section

@[expose] def edgeMass {R n : ℕ} [NeZero R] (c : ℝ) (V : Config (Site R R) n) (z : Site R R) : ℝ :=
  ∑ e : Bond R, Real.exp (-c * bondDistance z e) * chord V e

theorem edgeMass_nonneg {R n : ℕ} [NeZero R] (c : ℝ)
    (V : Config (Site R R) n) (z : Site R R) : 0 ≤ edgeMass c V z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (norm_nonneg _)

theorem edgeMass_mono {R n : ℕ} [NeZero R] {c d : ℝ} (h : c ≤ d)
    (V : Config (Site R R) n) (z : Site R R) : edgeMass d V z ≤ edgeMass c V z := by
  apply Finset.sum_le_sum
  intro e _
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  nlinarith [show 0 ≤ (bondDistance z e : ℝ) by positivity]

theorem normalize_distance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) (ha : 1 / 2 < ‖a‖) (hb : 0 < ‖b‖) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 4 * ‖a - b‖ := by
  have ha0 : 0 < ‖a‖ := by linarith
  have he : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b =
      ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by
    simp only [smul_sub, sub_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr ha0.le), inv_sub_inv ha0.ne' hb.ne',
    abs_div, abs_of_pos (mul_pos ha0 hb), div_mul_eq_mul_div]
  have he' : |‖b‖ - ‖a‖| * ‖b‖ / (‖a‖ * ‖b‖) =
      ‖a‖⁻¹ * |‖b‖ - ‖a‖| := by field_simp
  rw [he']
  have hab := abs_norm_sub_norm_le b a
  rw [norm_sub_rev b a] at hab
  have hi : ‖a‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ ha0 (by norm_num : (0 : ℝ) < 2)]
    linarith
  calc
    _ ≤ ‖a‖⁻¹ * ‖a - b‖ + ‖a‖⁻¹ * ‖a - b‖ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hab (by positivity))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hi (norm_nonneg (a - b))]

theorem prediction_weighted {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ),
      g.PredictionBound φ K c C → (∀ x, ∑ Y, g.P φ K x Y = 1) →
      ∀ (n : ℕ) (V : Config g.Y n) (x : g.X) (μ : Fin 2),
      ‖g.predict φ K V x - (V (g.index x) : Amb n)‖ ≤
        A * edgeMass (c / 2) V (g.index x) ∧
      g.L * ‖g.predict φ K V (x + step g.fine g.fine μ) - g.predict φ K V x‖ ≤
        A * edgeMass (c / 2) V (g.index x) := by
  obtain ⟨A, hA, hrow⟩ := path_row_bound hc
  refine ⟨C * A, by positivity, ?_⟩
  intro g φ K hP hs n V x μ
  have row (w : g.Y → ℝ) (hw : ∀ Y, |w Y| ≤ C * Real.exp (-c * siteDist (g.index x) Y)) :
      ‖∑ Y, w Y • ((V Y : Amb n) - V (g.index x))‖ ≤
        C * A * edgeMass (c / 2) V (g.index x) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ Y, C * Real.exp (-c * siteDist (g.index x) Y) *
          ‖(V Y : Amb n) - V (g.index x)‖ := by
        apply Finset.sum_le_sum
        intro Y _
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hw Y) (norm_nonneg _)
      _ = C * (∑ Y, Real.exp (-c * siteDist (g.index x) Y) *
          ‖(V Y : Amb n) - V (g.index x)‖) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro Y _
        ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hrow g.coarse n V (g.index x)) hC.le
  constructor
  · have he : g.predict φ K V x - (V (g.index x) : Amb n) =
        ∑ Y, g.P φ K x Y • ((V Y : Amb n) - V (g.index x)) := by
      simp only [Grid.predict, smul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_smul, hs, one_smul]
    rw [he]
    apply row
    intro Y
    exact (le_add_of_nonneg_right (by positivity :
      0 ≤ (g.L : ℝ) * |g.P φ K (x + step g.fine g.fine μ) Y - g.P φ K x Y|)).trans
        (hP x Y μ)
  · let x' := x + step g.fine g.fine μ
    let w (Y : g.Y) := (g.L : ℝ) * (g.P φ K x' Y - g.P φ K x Y)
    have hsum : ∑ Y, w Y = 0 := by
      simp only [w, ← Finset.mul_sum, Finset.sum_sub_distrib, hs, sub_self, mul_zero]
    have he : (g.L : ℝ) • (g.predict φ K V x' - g.predict φ K V x) =
        ∑ Y, w Y • ((V Y : Amb n) - V (g.index x)) := by
      simp only [Grid.predict, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        hsum, zero_smul, sub_zero]
      simp only [w, mul_smul, sub_smul, Finset.smul_sum, smul_sub, Finset.sum_sub_distrib]
    have h := row w fun Y => by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hP x Y μ)
    rw [← he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)] at h
    exact h

end
end SigmaModel.CompactTransfer

