module

public import SigmaModel.Defs.Stiff.Export
public import SigmaModel.Proofs.Compact.Margins.Distance
public import SigmaModel.Proofs.Compact.Margins.Grid

/-!
# Predictions of one grid and the matrix of one step, P2:L2363–2379, L2594–2605
Row sums of the prediction kernel, the gradient of a prediction, and the next matrix in terms
of the Schur kernel. Elementary; used for `GapChainPrediction`.
-/

public section

open scoped Matrix

namespace SigmaModel

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred

namespace GapChainPrediction

/-- The exponential mass with one factor of the distance. -/
theorem weighted_mass {R : ℕ} [NeZero R] {a : ℝ} (ha : 0 < a) (o : Site R R) :
    ∑ y, Real.exp (-a * siteDist o y) * (siteDist o y : ℝ) ≤
      2 / a * CompactMargins.expMass (a / 2) := by
  have h2 : 0 < a / 2 := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (CompactMargins.site_exp_sum h2 o)
    (by positivity : 0 ≤ 2 / a))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  set d : ℝ := (siteDist o y : ℝ)
  have h1 : a / 2 * d ≤ Real.exp (a / 2 * d) := by
    linarith [Real.add_one_le_exp (a / 2 * d)]
  have h3 : d ≤ 2 / a * Real.exp (a / 2 * d) := by
    calc d = 2 / a * (a / 2 * d) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  calc Real.exp (-a * d) * d ≤ Real.exp (-a * d) * (2 / a * Real.exp (a / 2 * d)) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _)
    _ = 2 / a * (Real.exp (-a * d) * Real.exp (a / 2 * d)) := by ring
    _ = 2 / a * Real.exp (-(a / 2) * d) := by rw [← Real.exp_add]; ring_nf

variable {g : Grid} {φ : ℝ → ℝ} {K : Matrix g.X g.X ℝ} {a B : ℝ}

/-- P2:L2363–2379. The gradient of a prediction gains the factor 1/L. -/
theorem predict_gradient (hg : g.Legal) (ha : 0 < a) (hP : g.PredictionBound φ K a B)
    (hone : ∀ x, ∑ Y, g.P φ K x Y = 1) {n : ℕ} (V : Config g.Y n) {dv : ℝ}
    (hdv : 0 ≤ dv) (hV : ∀ e : Bond g.coarse, chord V e ≤ dv) (e : Bond g.fine) :
    ‖g.predict φ K V e.1 - g.predict φ K V e.tip‖ ≤
      B * (2 / a * CompactMargins.expMass (a / 2)) / g.L * dv := by
  have hL : (0 : ℝ) < g.L := by exact_mod_cast (by have := hg.2.1; omega : 0 < g.L)
  let Y₀ := g.index e.1
  let v₀ : Amb n := (V Y₀ : Amb n)
  have hd : g.predict φ K V e.1 - g.predict φ K V e.tip =
      ∑ Y, (g.P φ K e.1 Y - g.P φ K e.tip Y) • ((V Y : Amb n) - v₀) := by
    simp only [Grid.predict, smul_sub, Finset.sum_sub_distrib, sub_smul, ← Finset.sum_smul,
      hone, one_smul]
    abel
  rw [hd]
  have hB : 0 ≤ B := by
    have h := hP e.1 Y₀ e.2
    have h0 : 0 ≤ B * Real.exp (-a * siteDist (g.index e.1) Y₀) :=
      le_trans (add_nonneg (abs_nonneg _) (mul_nonneg hL.le (abs_nonneg _))) h
    exact nonneg_of_mul_nonneg_left h0 (Real.exp_pos _)
  have hterm : ∀ Y, ‖(g.P φ K e.1 Y - g.P φ K e.tip Y) • ((V Y : Amb n) - v₀)‖ ≤
      B / g.L * dv * (Real.exp (-a * siteDist Y₀ Y) * (siteDist Y₀ Y : ℝ)) := by
    intro Y
    have h := hP e.1 Y e.2
    have h1 : |g.P φ K e.1 Y - g.P φ K e.tip Y| ≤
        B / g.L * Real.exp (-a * siteDist Y₀ Y) := by
      rw [abs_sub_comm, div_mul_eq_mul_div, le_div_iff₀ hL, mul_comm]
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans h
    have h2 : ‖(V Y : Amb n) - v₀‖ ≤ siteDist Y₀ Y * dv := by
      rw [norm_sub_rev]
      exact CompactMargins.chord_path V hV Y₀ Y
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ B / g.L * Real.exp (-a * siteDist Y₀ Y) * (siteDist Y₀ Y * dv) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  calc _ ≤ ∑ Y, B / g.L * dv * (Real.exp (-a * siteDist Y₀ Y) * (siteDist Y₀ Y : ℝ)) :=
        norm_sum_le_of_le _ fun Y _ => hterm Y
    _ = B / g.L * dv * ∑ Y, (Real.exp (-a * siteDist Y₀ Y) * (siteDist Y₀ Y : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ B / g.L * dv * (2 / a * CompactMargins.expMass (a / 2)) :=
        mul_le_mul_of_nonneg_left (weighted_mass ha Y₀) (by positivity)
    _ = _ := by ring

/-- The rows of the averaged prediction kernel are bounded. -/
theorem schur_row (hφ : IsBump φ) (hg : g.Legal) (hL : 10 ≤ g.L) (ha : 0 < a) (hB : 0 < B)
    (hP : g.PredictionBound φ K a B) (Y : g.Y) :
    ∑ Z, |GridSchur g φ K Y Z| ≤ 1 + B * CompactMargins.expMass a := by
  have hrow : ∀ x, ∑ Z, |g.P φ K x Z| ≤ B * CompactMargins.expMass a := fun x => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (CompactMargins.site_exp_sum ha (g.index x)) hB.le)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun Z _ =>
      (le_add_of_nonneg_right (by positivity)).trans (hP x Z 0)
  have hQP : ∑ Z, |(g.Q φ * g.P φ K) Y Z| ≤ B * CompactMargins.expMass a := by
    calc _ ≤ ∑ Z, ∑ x, g.Q φ Y x * |g.P φ K x Z| := by
          refine Finset.sum_le_sum fun Z _ => ?_
          rw [Matrix.mul_apply]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
          rw [abs_mul, abs_of_nonneg (CompactMargins.Q_nonneg g hφ Y x)]
      _ = ∑ x, g.Q φ Y x * ∑ Z, |g.P φ K x Z| := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ ≤ ∑ x, g.Q φ Y x * (B * CompactMargins.expMass a) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hrow x)
            (CompactMargins.Q_nonneg g hφ Y x)
      _ = _ := by rw [← Finset.sum_mul, CompactMargins.Q_sum g hg hL hφ Y, one_mul]
  calc _ ≤ ∑ Z, (|(1 : Matrix g.Y g.Y ℝ) Y Z| + |(g.Q φ * g.P φ K) Y Z|) :=
        Finset.sum_le_sum fun Z _ => abs_sub _ _
    _ = 1 + ∑ Z, |(g.Q φ * g.P φ K) Y Z| := by
        rw [Finset.sum_add_distrib]
        congr 1
        simp [Matrix.one_apply, apply_ite]
    _ ≤ _ := by linarith

/-- P2:L2594–2605, L3766–3770. The next matrix is `1 - QP` up to `O(1/b)` in row sums, from the
Schur error and the change of the strength. -/
theorem matrix_row (hφ : IsBump φ) (hg : g.Legal) (hL : 10 ≤ g.L) (ha : 0 < a) (hB : 0 < B)
    (hP : g.PredictionBound φ K a B) {b b' G CL rate : ℝ} (hb : 0 < b) (hrate : 0 < rate)
    (hCL : 0 ≤ CL) (hθ : 1 / 2 ≤ b' / b) (hG : |b' - b| ≤ G) (K' : Matrix g.Y g.Y ℝ)
    (hK' : ∀ Y Z, |b' / b * K' Y Z - GridSchur g φ K Y Z| ≤
      CL / b * Real.exp (-rate * siteDist Y Z)) (Y : g.Y) :
    ∑ Z, |K' Y Z - (if Y = Z then 1 else 0) + (g.Q φ * g.P φ K) Y Z| ≤
      (2 * G * (1 + B * CompactMargins.expMass a) + 2 * CL * CompactMargins.expMass rate) /
        b := by
  have hb' : b / 2 ≤ b' := by rw [le_div_iff₀ hb] at hθ; linarith
  have hb0 : 0 < b' := by linarith
  have hG0 : 0 ≤ G := (abs_nonneg _).trans hG
  have hterm : ∀ Z, |K' Y Z - (if Y = Z then 1 else 0) + (g.Q φ * g.P φ K) Y Z| ≤
      2 * G / b * |GridSchur g φ K Y Z| + 2 * CL / b * Real.exp (-rate * siteDist Y Z) := by
    intro Z
    have he : K' Y Z - (if Y = Z then 1 else 0) + (g.Q φ * g.P φ K) Y Z =
        (b - b') / b' * GridSchur g φ K Y Z +
          b / b' * (b' / b * K' Y Z - GridSchur g φ K Y Z) := by
      have h1 : GridSchur g φ K Y Z = (if Y = Z then 1 else 0) - (g.Q φ * g.P φ K) Y Z := by
        simp [GridSchur, Matrix.one_apply]
      rw [h1]
      field_simp
      ring
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_div, abs_of_pos hb0, abs_sub_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [div_le_div_iff₀ hb0 hb]
      nlinarith
    · rw [abs_mul, abs_of_pos (div_pos hb hb0)]
      have h2 : b / b' ≤ 2 := by rw [div_le_iff₀ hb0]; linarith
      calc _ ≤ 2 * (CL / b * Real.exp (-rate * siteDist Y Z)) :=
            mul_le_mul h2 (hK' Y Z) (abs_nonneg _) (by norm_num)
        _ = _ := by ring
  calc _ ≤ ∑ Z, (2 * G / b * |GridSchur g φ K Y Z| +
          2 * CL / b * Real.exp (-rate * siteDist Y Z)) := Finset.sum_le_sum fun Z _ => hterm Z
    _ = 2 * G / b * ∑ Z, |GridSchur g φ K Y Z| +
          2 * CL / b * ∑ Z, Real.exp (-rate * siteDist Y Z) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * G / b * (1 + B * CompactMargins.expMass a) +
          2 * CL / b * CompactMargins.expMass rate :=
        add_le_add
          (mul_le_mul_of_nonneg_left (schur_row hφ hg hL ha hB hP Y) (by positivity))
          (mul_le_mul_of_nonneg_left (CompactMargins.site_exp_sum hrate Y) (by positivity))
    _ = _ := by ring

end GapChainPrediction

end SigmaModel
