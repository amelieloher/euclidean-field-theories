module

public import SigmaModel.Proofs.Compact.Force.Noise
public import SigmaModel.Proofs.Compact.Force.QuadraticBounds

/-!
# Uniform bounds for the two noise defects (P2:L1035–1047)
-/

public section

open ContinuousLinearMap

namespace SigmaModel.CompactForce

open Compact

noncomputable section

structure NoiseData {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (T : Config g.X n)
    (V : Config g.Y n) (τ B : ℝ) : Prop where
  τ_pos : 0 < τ
  τ_le : τ ≤ 1
  B_ge : 1 ≤ B
  bump : IsBump φ
  row : ∀ Y, ∑ x, g.Q φ Y x = 1
  close : ∀ x, ‖(T x : Amb n) - (V (g.index x) : Amb n)‖ ≤ B * τ

variable {g : Grid} {n : ℕ} {φ : ℝ → ℝ} {T : Config g.X n} {V : Config g.Y n}
  {τ B : ℝ}

theorem graphMean_norm_le (H : NoiseData g φ T V τ B)
    (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ τ / 32) (Y : g.Y) :
    ‖graphMean T φ Y z‖ ≤ 1 := by
  unfold graphMean
  rw [Function.comp_apply, meanMap_apply]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Q_nonneg H.bump g _ _)]
  have hun (x : g.X) : ‖movingChart z x‖ = 1 :=
    SpinOutput.norm_graph _ _ (by linarith [hz x, H.τ_le])
  simp_rw [hun, mul_one, H.row]
  exact le_rfl

theorem graphMean_near (H : NoiseData g φ T V τ B)
    (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ τ / 32) (Y : g.Y) :
    ‖graphMean T φ Y z - (V Y : Amb n)‖ ≤ (B + 1) * τ := by
  have he : graphMean T φ Y z - (V Y : Amb n) =
      ∑ x, g.Q φ Y x • (movingChart z x - (V Y : Amb n)) := by
    simp [graphMean, meanMap_apply, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      H.row]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x, g.Q φ Y x * ((B + 1) * τ) := by
      apply Finset.sum_le_sum
      intro x _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Q_nonneg H.bump g _ _)]
      by_cases h : g.index x = Y
      · apply mul_le_mul_of_nonneg_left _ (Q_nonneg H.bump g _ _)
        have hh := graph_dist z x (by linarith [hz x, H.τ_le])
        have h' := H.close x
        rw [h] at h'
        calc
          _ ≤ ‖movingChart z x - (T x : Amb n)‖ +
              ‖(T x : Amb n) - (V Y : Amb n)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ _ := by nlinarith [hz x, H.τ_pos]
      · simp [Q_support g φ Y x h]
    _ = _ := by rw [← Finset.sum_mul, H.row, one_mul]

theorem meanDefects_value (H : NoiseData g φ T V τ B)
    (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ τ / 32) (Y : g.Y) :
    ‖meanDefects (V Y : Amb n) (graphMean T φ Y) z‖ ≤ (B + 1) ^ 2 * τ ^ 2 := by
  let m := graphMean T φ Y z
  have hn := graphMean_norm_le H z hz Y
  have hnear := graphMean_near H z hz Y
  have ht := H.τ_pos
  have hnon : 0 ≤ 1 - ‖m‖ ^ 2 := by nlinarith [norm_nonneg m]
  have hb : (∑ x, g.Q φ Y x * ‖movingChart z x - (V Y : Amb n)‖ ^ 2) ≤
      (B + 1) ^ 2 * τ ^ 2 := by
    calc
      _ ≤ ∑ x, g.Q φ Y x * ((B + 1) * τ) ^ 2 := by
        apply Finset.sum_le_sum
        intro x _
        by_cases h : g.index x = Y
        · apply mul_le_mul_of_nonneg_left _ (Q_nonneg H.bump g _ _)
          apply pow_le_pow_left₀ (norm_nonneg _)
          have hh := graph_dist z x (by linarith [hz x, H.τ_le])
          have h' := H.close x
          rw [h] at h'
          exact (norm_sub_le_norm_sub_add_norm_sub _ (T x : Amb n) _).trans
            (by nlinarith [hz x, H.τ_pos])
        · simp [Q_support g φ Y x h]
      _ = _ := by rw [← Finset.sum_mul, H.row, one_mul, mul_pow]
  have hidentity : (∑ x, g.Q φ Y x * ‖movingChart z x - (V Y : Amb n)‖ ^ 2) =
      1 - ‖m‖ ^ 2 + ‖m - (V Y : Amb n)‖ ^ 2 := by
    have hun (x : g.X) : ‖movingChart z x‖ = 1 :=
      SpinOutput.norm_graph _ _ (by linarith [hz x, H.τ_le])
    simp_rw [norm_sub_sq_real, hun, show ‖(V Y : Amb n)‖ = 1 by simp, one_pow]
    simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_one, H.row]
    have he : inner ℝ m (V Y : Amb n) =
        ∑ x, g.Q φ Y x * inner ℝ (movingChart z x) (V Y : Amb n) := by
      simp [m, graphMean, meanMap_apply, sum_inner, real_inner_smul_left]
    rw [he]
    simp_rw [show ∀ x, g.Q φ Y x * (2 * inner ℝ (movingChart z x) (V Y : Amb n)) =
        2 * (g.Q φ Y x * inner ℝ (movingChart z x) (V Y : Amb n)) by intro x; ring,
      ← Finset.mul_sum]
    ring
  rw [hidentity] at hb
  rw [meanDefects, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  change max |1 - ‖m‖ ^ 2| |‖m - (V Y : Amb n)‖ ^ 2 / 2| ≤ _
  rw [abs_of_nonneg hnon, abs_of_nonneg (by positivity)]
  exact max_le (by nlinarith [sq_nonneg ‖m - (V Y : Amb n)‖])
    (by nlinarith [sq_nonneg ‖m - (V Y : Amb n)‖])

theorem graphMean_velocity_bound (H : NoiseData g φ T V τ B)
    (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ τ / 32) (Y : g.Y)
    (x : g.X) (v : Bg.SpinTangent (T x)) (hv : ‖v‖ ≤ 1) :
    ‖fderiv ℝ (graphMean T φ Y) z (Pi.single x v)‖ ≤ 2 := by
  have ht := H.τ_pos
  have hz' : ‖z x‖ ≤ 1 / 2 := by linarith [hz x, H.τ_le]
  rw [graphMean_velocity z (fun i => by linarith [hz i, H.τ_le]), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (Q_nonneg H.bump g _ _)]
  have h := graph_velocity_correction x v hz' hv
  have h₂ : ‖(v : Amb n) -
      (inner ℝ (z x) v / Real.sqrt (1 - ‖z x‖ ^ 2)) • (T x : Amb n)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, show ‖(T x : Amb n)‖ = 1 by simp, mul_one]
    change ‖v‖ + |inner ℝ (z x) v / Real.sqrt (1 - ‖z x‖ ^ 2)| ≤ 2
    linarith
  exact (mul_le_mul (Q_le_one H.bump g H.row _ _) h₂ (norm_nonneg _) (by norm_num)).trans_eq
    (by norm_num)

theorem graphMean_acceleration_bound (H : NoiseData g φ T V τ B)
    (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ τ / 32) (Y : g.Y)
    (x y : g.X) (v : Bg.SpinTangent (T x)) (w : Bg.SpinTangent (T y))
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖iteratedFDeriv ℝ 2 (graphMean T φ Y) z ![Pi.single x v, Pi.single y w]‖ ≤ 4 := by
  obtain ⟨a, ha, he⟩ := graphMean_acceleration (φ := φ) z
    (fun i => by linarith [hz i, H.τ_le]) Y x y v w hv hw
  rw [he]
  split
  · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Q_nonneg H.bump g _ _), show ‖(T x : Amb n)‖ = 1 by simp, mul_one]
    exact (mul_le_mul (Q_le_one H.bump g H.row _ _) ha (abs_nonneg _) (by norm_num)).trans_eq
      (by norm_num)
  · simp

theorem graphMean_velocity_zero (z : TangentCoords T) (hz : ∀ x, ‖z x‖ < 1) (Y : g.Y)
    (x : g.X) (v : Bg.SpinTangent (T x)) (hx : g.index x ≠ Y) :
    fderiv ℝ (graphMean T φ Y) z (Pi.single x v) = 0 := by
  rw [graphMean_velocity z hz, Q_support g φ Y x hx, zero_smul]

theorem graphMean_acceleration_zero (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ 1 / 2) (Y : g.Y)
    (x y : g.X) (v : Bg.SpinTangent (T x)) (w : Bg.SpinTangent (T y))
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hx : g.index x ≠ Y ∨ g.index y ≠ Y) :
    iteratedFDeriv ℝ 2 (graphMean T φ Y) z ![Pi.single x v, Pi.single y w] = 0 := by
  obtain ⟨a, _, he⟩ := graphMean_acceleration (φ := φ) z hz Y x y v w hv hw
  rw [he]
  split
  · rename_i h
    subst y
    rw [Q_support g φ Y x (hx.elim id id), zero_smul]
  · rfl

theorem meanDefects_first_bound (H : NoiseData g φ T V τ B)
    (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ τ / 32) (Y : g.Y)
    (x : g.X) (v : Bg.SpinTangent (T x)) (hv : ‖v‖ ≤ 1) :
    ‖fderiv ℝ (meanDefects (V Y : Amb n) (graphMean T φ Y)) z (Pi.single x v)‖ ≤
      (4 * B + 4) * τ := by
  have ht := H.τ_pos
  have hB := H.B_ge
  have hz' : ‖z x‖ ≤ 1 / 2 := by linarith [hz x, H.τ_le]
  have hz'' (i : g.X) : ‖z i‖ < 1 := by linarith [hz i, H.τ_le]
  let m := graphMean T φ Y z
  let u := fderiv ℝ (graphMean T φ Y) z (Pi.single x v)
  have hn : ‖m‖ ≤ 1 := graphMean_norm_le H z hz Y
  have hnear : ‖m - (V Y : Amb n)‖ ≤ (B + 1) * τ := graphMean_near H z hz Y
  have hu : ‖u‖ ≤ 2 := graphMean_velocity_bound H z hz Y x v hv
  rw [meanDefects_first _ (graphMean_smooth z hz'' Y), Prod.norm_def,
    Real.norm_eq_abs, Real.norm_eq_abs]
  change max |-2 * inner ℝ m u| |inner ℝ (m - (V Y : Amb n)) u| ≤ _
  apply max_le
  · by_cases hx : g.index x = Y
    · let a := inner ℝ (z x) v / Real.sqrt (1 - ‖z x‖ ^ 2)
      have ha : |a| ≤ τ := (graph_velocity_correction x v hz' hv).trans (by linarith [hz x])
      have he : u = g.Q φ Y x • ((v : Amb n) - a • (T x : Amb n)) :=
        graphMean_velocity z hz'' Y x v
      have hnear' : ‖m - (T x : Amb n)‖ ≤ (2 * B + 1) * τ := by
        have h := H.close x
        rw [hx, norm_sub_rev] at h
        exact (norm_sub_le_norm_sub_add_norm_sub _ (V Y : Amb n) _).trans (by nlinarith)
      have hi : |inner ℝ m (v : Amb n)| ≤ (2 * B + 1) * τ := by
        have horth : inner ℝ (T x : Amb n) (v : Amb n) = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
        have he : inner ℝ m (v : Amb n) =
            inner ℝ (m - (T x : Amb n)) (v : Amb n) := by rw [inner_sub_left, horth, sub_zero]
        rw [he]
        exact (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul hnear' hv (norm_nonneg _) (by positivity)).trans_eq (by ring))
      have hj : |inner ℝ m (T x : Amb n)| ≤ 1 := by
        exact (abs_real_inner_le_norm _ _).trans (by simpa using hn)
      rw [he, real_inner_smul_right, inner_sub_right, real_inner_smul_right, abs_mul,
        abs_mul, abs_of_nonneg (Q_nonneg H.bump g _ _)]
      norm_num
      have hsub : |inner ℝ m (v : Amb n) - a * inner ℝ m (T x : Amb n)| ≤
          (2 * B + 2) * τ := by
        have h := abs_add_le (inner ℝ m (v : Amb n)) (-(a * inner ℝ m (T x : Amb n)))
        rw [← sub_eq_add_neg, abs_neg, abs_mul] at h
        exact h.trans (by
          have h' := mul_le_mul ha hj (abs_nonneg _) ht.le
          nlinarith only [hi, h'])
      have hh := mul_le_mul (Q_le_one H.bump g H.row Y x) hsub (abs_nonneg _) (by norm_num)
      nlinarith only [hh]
    · have he : u = 0 := graphMean_velocity_zero z hz'' Y x v hx
      simp [he]
      positivity
  · exact (abs_real_inner_le_norm _ _).trans (by
      have h := mul_le_mul hnear hu (norm_nonneg _) (by positivity)
      nlinarith only [h, ht, hB, mul_nonneg (show 0 ≤ B + 1 by linarith) ht.le])

theorem meanDefects_second_bound (H : NoiseData g φ T V τ B)
    (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ τ / 32) (Y : g.Y)
    (x y : g.X) (v : Bg.SpinTangent (T x)) (w : Bg.SpinTangent (T y))
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖iteratedFDeriv ℝ 2 (meanDefects (V Y : Amb n) (graphMean T φ Y)) z
      ![Pi.single x v, Pi.single y w]‖ ≤ 16 := by
  have hz'' (i : g.X) : ‖z i‖ < 1 := by linarith [hz i, H.τ_le]
  let m := graphMean T φ Y z
  let u := fderiv ℝ (graphMean T φ Y) z (Pi.single x v)
  let t := fderiv ℝ (graphMean T φ Y) z (Pi.single y w)
  let a := iteratedFDeriv ℝ 2 (graphMean T φ Y) z ![Pi.single x v, Pi.single y w]
  have hn : ‖m‖ ≤ 1 := graphMean_norm_le H z hz Y
  have hnear : ‖m - (V Y : Amb n)‖ ≤ 2 := (norm_sub_le _ _).trans (by
    rw [show ‖(V Y : Amb n)‖ = 1 by simp]
    linarith)
  have hu : ‖u‖ ≤ 2 := graphMean_velocity_bound H z hz Y x v hv
  have ht : ‖t‖ ≤ 2 := graphMean_velocity_bound H z hz Y y w hw
  have ha : ‖a‖ ≤ 4 := graphMean_acceleration_bound H z hz Y x y v w hv hw
  rw [meanDefects_second _ (graphMean_smooth z hz'' Y), Prod.norm_def,
    Real.norm_eq_abs, Real.norm_eq_abs]
  change max |-2 * (inner ℝ u t + inner ℝ m a)|
    |inner ℝ u t + inner ℝ (m - (V Y : Amb n)) a| ≤ _
  have h₁ := (abs_real_inner_le_norm u t).trans
    (mul_le_mul hu ht (norm_nonneg _) (by norm_num))
  have h₂ := (abs_real_inner_le_norm m a).trans
    (mul_le_mul hn ha (norm_nonneg _) (by norm_num))
  have h₃ := (abs_real_inner_le_norm (m - (V Y : Amb n)) a).trans
    (mul_le_mul hnear ha (norm_nonneg _) (by norm_num))
  apply max_le
  · rw [abs_mul]
    norm_num
    have h := abs_add_le (inner ℝ u t) (inner ℝ m a)
    linarith
  · exact (abs_add_le _ _).trans (by linarith)

theorem meanDefects_first_zero (z : TangentCoords T) (hz : ∀ x, ‖z x‖ < 1) (Y : g.Y)
    (x : g.X) (v : Bg.SpinTangent (T x)) (hx : g.index x ≠ Y) :
    fderiv ℝ (meanDefects (V Y : Amb n) (graphMean T φ Y)) z (Pi.single x v) = 0 := by
  rw [meanDefects_first _ (graphMean_smooth z hz Y), graphMean_velocity_zero z hz Y x v hx]
  simp

theorem meanDefects_second_zero (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ 1 / 2) (Y : g.Y)
    (x y : g.X) (v : Bg.SpinTangent (T x)) (w : Bg.SpinTangent (T y))
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hx : g.index x ≠ Y ∨ g.index y ≠ Y) :
    iteratedFDeriv ℝ 2 (meanDefects (V Y : Amb n) (graphMean T φ Y)) z
      ![Pi.single x v, Pi.single y w] = 0 := by
  have h (x : g.X) : ‖z x‖ < 1 := (hz x).trans_lt (by norm_num)
  rw [meanDefects_second _ (graphMean_smooth z h Y),
    graphMean_acceleration_zero z hz Y x y v w hv hw hx]
  rcases hx with hx | hy
  · rw [graphMean_velocity_zero z h Y x v hx]
    simp
  · rw [graphMean_velocity_zero z h Y y w hy]
    simp

end
end SigmaModel.CompactForce
