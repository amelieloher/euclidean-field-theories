module

public import SigmaModel.Statements.Compact.Kernels
public import SigmaModel.Proofs.Compact.Covariance.Distance
public import SigmaModel.Proofs.Loc.Chords.Paths

/-! Prediction transfer (P2:L1029–1032) by constant reproduction and shortest paths. -/

public section

open SigmaModel.Compact
open scoped BigOperators

namespace SigmaModel

namespace CompactCovarianceAux

private theorem spinDist_le {R n : ℕ} [NeZero R] (V : Config (Site R R) n)
    {u : ℝ} (hu : ∀ e, chord V e ≤ u) (x y : Site R R) :
    ‖(V y : Amb n) - V x‖ ≤ u * siteDist x y := by
  refine (LocChordWindow.pathChord V x y).trans ?_
  calc
    _ ≤ ∑ _ : Fin (Bg.coordinatePath (Bg.centeredSite (y - x))).length, u := by
      apply Finset.sum_le_sum
      intro j _
      rw [SquareTorus.diff_eq]
      simpa only [bondDiff, chord, norm_sub_rev] using hu (Bg.pathBond x y j)
    _ = _ := by simp [Bg.PathGeometry.path_length, mul_comm]

private theorem normalize_bound {n : ℕ} (a b : Amb n) (ha : 3 / 4 < ‖a‖)
    (hb : 3 / 4 < ‖b‖) : ‖hat a - hat b‖ ≤ 4 * ‖a - b‖ := by
  have ha0 : 0 < ‖a‖ := by linarith
  have hb0 : 0 < ‖b‖ := by linarith
  have he : hat a - hat b =
      ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by
    simp only [hat, smul_sub, sub_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr ha0.le), inv_sub_inv ha0.ne' hb0.ne',
    abs_div, abs_of_pos (mul_pos ha0 hb0), div_mul_eq_mul_div]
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

private theorem row_estimate {R n : ℕ} [NeZero R] (V : Config (Site R R) n)
    {c C u M : ℝ} (hC : 0 ≤ C) (hu : 0 ≤ u) (hV : ∀ e, chord V e ≤ u)
    (i : Site R R) (w : Site R R → ℝ)
    (hw : ∀ Y, |w Y| ≤ C * Real.exp (-c * siteDist i Y))
    (hM : ∑ Y, Real.exp (-c * (siteDist i Y : ℝ)) * siteDist i Y ≤ M) :
    ‖∑ Y, w Y • ((V Y : Amb n) - V i)‖ ≤ C * M * u := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ Y : Site R R, C * Real.exp (-c * siteDist i Y) * (u * siteDist i Y) := by
      apply Finset.sum_le_sum
      intro Y _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hw Y) (spinDist_le V hV i Y) (norm_nonneg _)
        (mul_nonneg hC (Real.exp_nonneg _))
    _ = (C * u) * ∑ Y : Site R R, Real.exp (-c * siteDist i Y) * siteDist i Y := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro Y _
      ring
    _ ≤ _ := by
      calc
        _ ≤ (C * u) * M := mul_le_mul_of_nonneg_left hM (mul_nonneg hC hu)
        _ = _ := by ring

private theorem prediction_displacement {n : ℕ} (g : Grid) (φ : ℝ → ℝ)
    (K : Matrix g.X g.X ℝ) {c C u M : ℝ} (hC : 0 ≤ C) (hu : 0 ≤ u)
    (hP : g.PredictionBound φ K c C) (hs : ∀ x, ∑ Y, g.P φ K x Y = 1)
    (V : Config g.Y n) (hV : ∀ e, chord V e ≤ u)
    (hm : ∀ i : g.Y, ∑ Y, Real.exp (-c * (siteDist i Y : ℝ)) * siteDist i Y ≤ M)
    (x : g.X) :
    ‖g.predict φ K V x - (V (g.index x) : Amb n)‖ ≤ C * M * u := by
  have he : g.predict φ K V x - (V (g.index x) : Amb n) =
      ∑ Y, g.P φ K x Y • ((V Y : Amb n) - V (g.index x)) := by
    simp only [Grid.predict, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul, hs, one_smul]
  rw [he]
  apply row_estimate V hC hu hV
  · intro Y
    exact (le_add_of_nonneg_right (by positivity :
      0 ≤ (g.L : ℝ) * |g.P φ K (x + step g.fine g.fine 0) Y - g.P φ K x Y|)).trans
        (hP x Y 0)
  · exact hm _

private theorem prediction_gradient {n : ℕ} (g : Grid) (φ : ℝ → ℝ)
    (K : Matrix g.X g.X ℝ) {c C u M : ℝ} (hC : 0 ≤ C) (hu : 0 ≤ u)
    (hP : g.PredictionBound φ K c C) (hs : ∀ x, ∑ Y, g.P φ K x Y = 1)
    (V : Config g.Y n) (hV : ∀ e, chord V e ≤ u)
    (hm : ∀ i : g.Y, ∑ Y, Real.exp (-c * (siteDist i Y : ℝ)) * siteDist i Y ≤ M)
    (x : g.X) (μ : Fin 2) :
    g.L * ‖g.predict φ K V (x + step g.fine g.fine μ) - g.predict φ K V x‖ ≤
      C * M * u := by
  let x' := x + step g.fine g.fine μ
  let w (Y : g.Y) := (g.L : ℝ) * (g.P φ K x' Y - g.P φ K x Y)
  have hsum : ∑ Y, w Y = 0 := by
    simp only [w, ← Finset.mul_sum, Finset.sum_sub_distrib, hs, sub_self, mul_zero]
  have he : (g.L : ℝ) • (g.predict φ K V x' - g.predict φ K V x) =
      ∑ Y, w Y • ((V Y : Amb n) - V (g.index x)) := by
    simp only [Grid.predict, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      hsum, zero_smul, sub_zero]
    simp only [w, mul_smul, sub_smul, Finset.smul_sum, smul_sub, Finset.sum_sub_distrib]
  have h := row_estimate V hC hu hV (g.index x) w (fun Y => by
    change |(g.L : ℝ) * (g.P φ K x' Y - g.P φ K x Y)| ≤ _
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hP x Y μ)) (hm _)
  rw [← he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)] at h
  exact h

end CompactCovarianceAux

open CompactCovarianceAux

theorem CompactPredictionTransfer.proof : CompactPredictionTransfer.Stmt := by
  intro n _ c C hc hC
  obtain ⟨M, hM, hm⟩ := expMoment hc
  let D := 4 * (C * M)
  let τ₀ := 1 / (8 * (C * M))
  refine ⟨D, τ₀, by positivity, by positivity, ?_⟩
  intro g φ K _ hs hP u hu huτ V hV x μ
  have hu' : C * M * u ≤ 1 / 8 := by
    dsimp [τ₀] at huτ
    rw [le_div_iff₀ (by positivity : 0 < 8 * (C * M))] at huτ
    linarith
  have hdisp (z : g.X) := prediction_displacement g φ K hC.le hu.le hP hs V hV
    (hm g.coarse) z
  have hn (z : g.X) : 3 / 4 < ‖g.predict φ K V z‖ := by
    have h := norm_sub_norm_le (V (g.index z) : Amb n) (g.predict φ K V z)
    rw [show ‖(V (g.index z) : Amb n)‖ = 1 by simp, norm_sub_rev] at h
    linarith [hdisp z, hu']
  refine ⟨(hdisp x).trans (by dsimp [D]; nlinarith [show 0 ≤ C * M * u by positivity]), hn x, ?_⟩
  have hgrad := prediction_gradient g φ K hC.le hu.le hP hs V hV (hm g.coarse) x μ
  have hnorm := normalize_bound _ _ (hn (x + step g.fine g.fine μ)) (hn x)
  unfold Grid.T
  calc
    _ ≤ (g.L : ℝ) * (4 * ‖g.predict φ K V (x + step g.fine g.fine μ) -
        g.predict φ K V x‖) := mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
    _ = 4 * ((g.L : ℝ) * ‖g.predict φ K V (x + step g.fine g.fine μ) -
        g.predict φ K V x‖) := by ring
    _ ≤ D * u := by dsimp [D]; linarith

end SigmaModel
