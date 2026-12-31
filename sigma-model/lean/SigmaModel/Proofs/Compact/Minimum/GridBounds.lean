module

public import SigmaModel.Proofs.Compact.Minimum.Geometry
public import SigmaModel.Proofs.Compact.Minimum.Reference
public import SigmaModel.Proofs.Compact.Minimum.Joint

/-!
# Uniform constants on cut grids (P2:L1049–1053).
-/

public section

open scoped Matrix

namespace SigmaModel.CompactMinimumTools

open Compact

noncomputable section

@[expose, instance_reducible] def fineMetric (g : Grid) (n : ℕ) : PseudoMetricSpace (g.X × Fin n) :=
  PseudoMetricSpace.induced (fun i => g.index i.1) (siteMetric g.coarse)

@[expose] def jointLabel (g : Grid) {n : ℕ} : (g.X × Fin n) ⊕ (g.Y × Fin n) → g.Y
  | .inl xi => g.index xi.1
  | .inr yj => yj.1

@[expose, instance_reducible] def jointMetric (g : Grid) (n : ℕ) :
    PseudoMetricSpace ((g.X × Fin n) ⊕ (g.Y × Fin n)) :=
  PseudoMetricSpace.induced (jointLabel g) (siteMetric g.coarse)

@[expose] def massBound (n L : ℕ) (a : ℝ) : ℝ :=
  1 + ((n : ℝ) * ((L + 1 : ℕ) : ℝ) ^ 2 + n) * DriftHighPrediction.latticeExpSum a

theorem massBound_ge_one (n L : ℕ) {a : ℝ} (ha : 0 < a) :
    1 ≤ massBound n L a := by
  unfold massBound
  exact le_add_of_nonneg_right (mul_nonneg (by positivity)
    (DriftHighPrediction.latticeExpSum_pos ha).le)

theorem fine_scalar_mass (g : Grid) (n L : ℕ)
    (hB : ∀ Y, (g.block Y).card ≤ (L + 1) ^ 2)
    {a : ℝ} (ha : 0 < a) (Y : g.Y) :
    ∑ xi : g.X × Fin n, Real.exp (-a * siteDist (g.index xi.1) Y) ≤
      (n : ℝ) * ((L + 1 : ℕ) : ℝ) ^ 2 * DriftHighPrediction.latticeExpSum a := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left (fine_exp_mass g ((L + 1) ^ 2) hB ha Y)
    (by positivity : 0 ≤ (n : ℝ))
  push_cast at h ⊢
  simpa only [mul_assoc] using h

theorem fine_massBound (g : Grid) (n L : ℕ)
    (hB : ∀ Y, (g.block Y).card ≤ (L + 1) ^ 2)
    {a : ℝ} (ha : 0 < a) (Y : g.Y) :
    ∑ xi : g.X × Fin n, Real.exp (-a * siteDist (g.index xi.1) Y) ≤ massBound n L a := by
  apply (fine_scalar_mass g n L hB ha Y).trans
  unfold massBound
  have := DriftHighPrediction.latticeExpSum_pos ha
  nlinarith

theorem joint_massBound (g : Grid) (n L : ℕ)
    (hB : ∀ Y, (g.block Y).card ≤ (L + 1) ^ 2)
    {a : ℝ} (ha : 0 < a) (Y : g.Y) :
    ∑ i : (g.X × Fin n) ⊕ (g.Y × Fin n),
      Real.exp (-a * siteDist (jointLabel g i) Y) ≤ massBound n L a := by
  rw [Fintype.sum_sum_type]
  simp only [jointLabel]
  have hf := fine_scalar_mass g n L hB ha Y
  have hc : ∑ yj : g.Y × Fin n, Real.exp (-a * siteDist yj.1 Y) ≤
      n * DriftHighPrediction.latticeExpSum a := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [Bg.PathGeometry.dist_comm _ Y]
    exact site_exp_mass ha _ Y
  unfold massBound
  rw [add_mul]
  linarith

theorem Q_off_block (g : Grid) (φ : ℝ → ℝ) (Y : g.Y) (x : g.X)
    (h : g.index x ≠ Y) : g.Q φ Y x = 0 := by
  simp [Grid.Q, Grid.raw, h]

theorem Q_le_one (g : Grid) (φ : ℝ → ℝ) (hpos : ∀ Y x, 0 ≤ g.Q φ Y x)
    (hsum : ∀ Y, ∑ x, g.Q φ Y x = 1) (Y : g.Y) (x : g.X) :
    g.Q φ Y x ≤ 1 := by
  rw [← hsum Y]
  exact Finset.single_le_sum (fun x _ => hpos Y x) (Finset.mem_univ _)

theorem gram_Q (g : Grid) (φ : ℝ → ℝ) (x y : g.X) :
    ((g.Q φ).transpose * g.Q φ) x y =
      if g.index x = g.index y then g.Q φ (g.index x) x * g.Q φ (g.index x) y else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  rw [Finset.sum_eq_single (g.index x)]
  · by_cases h : g.index x = g.index y
    · simp [h]
    · simp [h, Q_off_block g φ (g.index x) y (Ne.symm h)]
  · intro Y _ hY
    simp [Q_off_block g φ Y x (Ne.symm hY)]
  · simp

theorem A_symm (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ) (hK : K.IsSymm) :
    (g.A φ K).IsSymm := by
  unfold Grid.A Matrix.IsSymm
  rw [Matrix.transpose_add, hK, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem A_decay (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ) {C c a : ℝ}
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hac : a ≤ 2 * c)
    (hK : ∀ x y, |K x y| ≤ C * Real.exp (-2 * c * siteDist x y))
    (hpos : ∀ Y x, 0 ≤ g.Q φ Y x) (hsum : ∀ Y, ∑ x, g.Q φ Y x = 1)
    (hdist : ∀ x y, siteDist (g.index x) (g.index y) ≤ siteDist x y)
    (x y : g.X) :
    |g.A φ K x y| ≤ (C + 1) * Real.exp (-a * siteDist (g.index x) (g.index y)) := by
  rw [Grid.A, Matrix.add_apply, gram_Q]
  apply (abs_add_le _ _).trans
  rw [add_mul, one_mul]
  apply add_le_add
  · apply (hK x y).trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC
    have h := mul_le_mul_of_nonneg_left (show (siteDist (g.index x) (g.index y) : ℝ) ≤
      siteDist x y by exact_mod_cast hdist x y) ha
    have h' := mul_le_mul_of_nonneg_right hac (show (0 : ℝ) ≤ siteDist x y by positivity)
    linarith
  · by_cases h : g.index x = g.index y
    · rw [ite_eq_left h, abs_mul, abs_of_nonneg (hpos _ _), abs_of_nonneg (hpos _ _)]
      rw [h]
      simp only [siteDist, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero, add_zero,
        Nat.cast_zero, mul_zero, Real.exp_zero]
      exact (mul_le_mul_of_nonneg_right (Q_le_one g φ hpos hsum _ _) (hpos _ _)).trans
        (by simpa using Q_le_one g φ hpos hsum (g.index y) y)
    · simp [h, Real.exp_nonneg]

end

end SigmaModel.CompactMinimumTools
