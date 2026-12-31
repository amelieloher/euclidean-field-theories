module

public import SigmaModel.Statements.Geom.HalfInteger
public import Mathlib.Analysis.Calculus.MeanValue

/-! Chord estimates with different cutoff amplitudes, P2:L3976 and L3997. -/

public section

namespace SigmaModel.CutEnergy

private theorem sq2 (v : E2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

private theorem sq3 (v : Amb 3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]

/-- The stereographic chord identity allows unequal amplitudes at the two sites. -/
theorem varying_chord (a b : ℝ) (x y : E2) (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖insertionProfile (fun _ => 1) 1 a (ContinuousLinearEquiv.refl ℝ E2) x -
      insertionProfile (fun _ => 1) 1 b (ContinuousLinearEquiv.refl ℝ E2) y‖^2 / 2 =
      2 * ‖a • y - b • x‖^2 / ((‖x‖^2 + a^2) * (‖y‖^2 + b^2)) := by
  have hd : ‖x‖ ^ 2 + a ^ 2 ≠ 0 := by have := norm_pos_iff.mpr hx; positivity
  have he : ‖y‖ ^ 2 + b ^ 2 ≠ 0 := by have := norm_pos_iff.mpr hy; positivity
  rw [sq2] at hd he
  rw [sq3, sq2]
  simp only [insertionProfile, mul_one, ContinuousLinearEquiv.refl_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, sq2]
  field_simp
  ring

theorem profile_amplitude (ψ : ℝ → ℝ) (R t : ℝ) (x : E2) :
    insertionProfile ψ R t (ContinuousLinearEquiv.refl ℝ E2) x =
    insertionProfile (fun _ => 1) 1 (t * ψ (‖x‖ / R))
      (ContinuousLinearEquiv.refl ℝ E2) x := by
  simp [insertionProfile]

/-- A direct Lipschitz estimate for reciprocal stereographic coordinates. -/
theorem varying_chord_le (a b : ℝ) (x y : E2) (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖insertionProfile (fun _ => 1) 1 a (ContinuousLinearEquiv.refl ℝ E2) x -
      insertionProfile (fun _ => 1) 1 b (ContinuousLinearEquiv.refl ℝ E2) y‖ ≤
        2 * ‖a • y - b • x‖ / (‖x‖ * ‖y‖) := by
  have hxp := norm_pos_iff.mpr hx
  have hyp := norm_pos_iff.mpr hy
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have h := varying_chord a b x y hx hy
  have hd : ‖x‖ ^ 2 * ‖y‖ ^ 2 ≤ (‖x‖ ^ 2 + a ^ 2) * (‖y‖ ^ 2 + b ^ 2) :=
    mul_le_mul (le_add_of_nonneg_right (sq_nonneg a))
      (le_add_of_nonneg_right (sq_nonneg b)) (by positivity) (by positivity)
  have hb := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * ‖a • y - b • x‖ ^ 2)
    (by positivity : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2) hd
  rw [← h] at hb
  calc
    _ ≤ 2 * (2 * ‖a • y - b • x‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2)) := by linarith
    _ = _ := by rw [div_pow, mul_pow, mul_pow]; ring

private theorem cutoff_lip (ψ : ℝ → ℝ) (hψ : InsertionCutoff ψ) :
    ∃ L : ℝ, 0 < L ∧ ∀ u ∈ Set.Icc (0 : ℝ) 3, ∀ v ∈ Set.Icc (0 : ℝ) 3,
      |ψ u - ψ v| ≤ L * |u - v| := by
  have hd := (hψ.1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞)))).continuous_deriv_one
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 3)).bddAbove_image
    hd.norm.continuousOn
  refine ⟨|B| + 1, by positivity, ?_⟩
  intro u hu v hv
  have hb (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 3) : ‖deriv ψ x‖ ≤ |B| + 1 :=
    (hB ⟨x, hx, rfl⟩).trans (by linarith [le_abs_self B])
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hψ.1.differentiable (by simp) x) hb (convex_Icc _ _) hv hu

/-- A cutoff on a pair of adjacent sites in the annular region. -/
theorem cutoff_chord (ψ : ℝ → ℝ) (hψ : InsertionCutoff ψ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R t : ℝ), 1 ≤ R → 0 ≤ t →
      ∀ x y : E2, ‖x - y‖ ≤ 1 → 1 / 2 ≤ ‖x‖ → 1 / 2 ≤ ‖y‖ →
      (R < ‖x‖ ∨ R < ‖y‖) → (‖x‖ ≤ 2 * R ∨ ‖y‖ ≤ 2 * R) →
      ‖insertionProfile ψ R t (ContinuousLinearEquiv.refl ℝ E2) x -
        insertionProfile ψ R t (ContinuousLinearEquiv.refl ℝ E2) y‖ ≤ K * t / R^2 := by
  obtain ⟨L, hL, hlip⟩ := cutoff_lip ψ hψ
  refine ⟨18 * (1 + 3 * L), by positivity, ?_⟩
  intro R t hR ht x y hd hx hy houter hinner
  have hRpos : 0 < R := by linarith
  have hdiff := abs_le.mp ((abs_norm_sub_norm_le x y).trans hd)
  have hxmin : R / 3 ≤ ‖x‖ := by rcases houter with h | h <;> linarith
  have hymin : R / 3 ≤ ‖y‖ := by rcases houter with h | h <;> linarith
  have hxmax : ‖x‖ ≤ 3 * R := by rcases hinner with h | h <;> linarith
  have hymax : ‖y‖ ≤ 3 * R := by rcases hinner with h | h <;> linarith
  let a := t * ψ (‖x‖ / R)
  let b := t * ψ (‖y‖ / R)
  have ha : 0 ≤ a := mul_nonneg ht (hψ.2.1 _).1
  have hat : a ≤ t := by simpa [a] using mul_le_mul_of_nonneg_left (hψ.2.1 _).2 ht
  have hab : |a - b| ≤ t * L / R := by
    have h := hlip (‖x‖ / R) ⟨by positivity, (div_le_iff₀ hRpos).2 (by linarith)⟩
      (‖y‖ / R) ⟨by positivity, (div_le_iff₀ hRpos).2 (by linarith)⟩
    rw [← sub_div, abs_div, abs_of_pos hRpos] at h
    have hd' := (abs_norm_sub_norm_le x y).trans hd
    have h' := h.trans (mul_le_mul_of_nonneg_left
      ((div_le_div_iff_of_pos_right hRpos).2 hd') hL.le)
    rw [show a - b = t * (ψ (‖x‖ / R) - ψ (‖y‖ / R)) by dsimp [a, b]; ring,
      abs_mul, abs_of_nonneg ht]
    calc
      _ ≤ t * (L * (1 / R)) := mul_le_mul_of_nonneg_left h' ht
      _ = _ := by ring
  have hn : ‖a • y - b • x‖ ≤ t * (1 + 3 * L) := by
    rw [show a • y - b • x = a • (y - x) + (a - b) • x by module]
    calc
      _ ≤ ‖a • (y - x)‖ + ‖(a - b) • x‖ := norm_add_le _ _
      _ = a * ‖y - x‖ + |a - b| * ‖x‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha]
      _ ≤ t * 1 + (t * L / R) * (3 * R) := by
        rw [norm_sub_rev]
        exact add_le_add (mul_le_mul hat hd (norm_nonneg _) ht)
          (mul_le_mul hab hxmax (norm_nonneg _) (by positivity))
      _ = _ := by field_simp
  have hp : R^2 / 9 ≤ ‖x‖ * ‖y‖ := by
    calc
      _ = (R / 3) * (R / 3) := by ring
      _ ≤ _ := mul_le_mul hxmin hymin (by positivity) (norm_nonneg _)
  rw [profile_amplitude ψ R t x, profile_amplitude ψ R t y]
  have he := varying_chord_le a b x y (by intro h; simp [h] at hx; linarith)
    (by intro h; simp [h] at hy; linarith)
  refine he.trans ?_
  calc
    _ ≤ 2 * (t * (1 + 3 * L)) / (‖x‖ * ‖y‖) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ 2 * (t * (1 + 3 * L)) / (R^2 / 9) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hp
    _ = _ := by field_simp; ring

end SigmaModel.CutEnergy
