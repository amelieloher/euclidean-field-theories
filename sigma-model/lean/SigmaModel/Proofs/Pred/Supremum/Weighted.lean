module
public import SigmaModel.Proofs.Pred.Supremum.Counting
public import SigmaModel.Proofs.Pred.Supremum.Weight
public import SigmaModel.Proofs.Compact.GridFacts.Lift
public import SigmaModel.Proofs.Compact.GridFacts.Weights
public import SigmaModel.Proofs.Drift.MapFolding.FoldEstimate

/-! Weighted kernel bounds for CutSupremum, P2:L2411–2431. -/

public section
namespace SigmaModel.PredSup
noncomputable section

open SigmaModel.Pred SigmaModel.Compact

@[expose] def conjugate {X Y : Type} (χ : Lattice → ℝ) (p : X → Lattice) (q : Y → Lattice)
    (K : X → Y → ℝ) (x : X) (y : Y) : ℝ :=
  χ (p x) / χ (q y) * K x y

theorem weighted_action {X Y : Type} (χ : Lattice → ℝ) (p : X → Lattice) (q : Y → Lattice)
    (hχ : ∀ x, 0 < χ x) (K : X → Y → ℝ) (f : Y → ℝ) (x : X) :
    χ (p x) * action K f x =
      action (conjugate χ p q K) (fun y => χ (q y) * f y) x := by
  simp only [action, conjugate, ← tsum_mul_left]
  apply tsum_congr
  intro y
  field_simp [(hχ (q y)).ne']


theorem rowMass_mono_abs {X Y : Type} {K J : X → Y → ℝ} {R : ℝ}
    (h : RowMass J R) (hle : ∀ x y, |K x y| ≤ |J x y|) : RowMass K R := by
  intro x
  have hs := (h x).1.of_nonneg_of_le (fun _ => abs_nonneg _) (hle x)
  exact ⟨hs, (hs.tsum_le_tsum (hle x) (h x).1).trans (h x).2⟩

@[expose] def blockKernel (g : Grid) (φ : ℝ → ℝ) (x y : Lattice) : ℝ :=
  if g.liftIndex x = g.liftIndex y then
    g.liftQ φ (g.liftIndex x) x * g.liftQ φ (g.liftIndex y) y else 0

theorem blockKernel_symm (g : Grid) (φ : ℝ → ℝ) (x y : Lattice) :
    blockKernel g φ x y = blockKernel g φ y x := by
  by_cases h : g.liftIndex x = g.liftIndex y
  · simp [blockKernel, h, mul_comm]
  · simp [blockKernel, h, Ne.symm h]

theorem blockKernel_row (g : Grid) (φ : ℝ → ℝ) (x y : Lattice) :
    blockKernel g φ x y = g.liftQ φ (g.liftIndex x) x * g.liftQ φ (g.liftIndex x) y := by
  by_cases h : g.liftIndex x = g.liftIndex y
  · simp only [blockKernel, h, ite_true]
  · simp only [blockKernel, h, ite_false, Grid.liftQ, Ne.symm h, mul_zero]

theorem block_row_mass {φ : ℝ → ℝ} (hφ : IsBump φ) {B : ℝ}
    (hB : ∀ g : Grid, g.Legal → 80 ≤ g.L →
      ∀ Y x, g.Q φ Y x ≤ B / (g.L : ℝ)^2)
    {g : Grid} (hg : g.Legal) (hL : 80 ≤ g.L) :
    RowMass (blockKernel g φ) (B / (g.L : ℝ)^2) := by
  obtain ⟨_, hsum, hnonneg⟩ := CompactLiftGrid.proof φ hφ g hg (by omega)
  intro x
  have hq := (hsum (g.liftIndex x)).2
  have he (y : Lattice) : |blockKernel g φ x y| =
      g.liftQ φ (g.liftIndex x) x * g.liftQ φ (g.liftIndex x) y := by
    rw [blockKernel_row, abs_of_nonneg (mul_nonneg (hnonneg _ _) (hnonneg _ _))]
  simp only [he]
  refine ⟨hq.summable.mul_left _, ?_⟩
  rw [tsum_mul_left, hq.tsum_eq, mul_one, Grid.liftQ, ite_eq_left rfl]
  exact hB g hg hL _ _

theorem weighted_block_row {φ : ℝ → ℝ} {B a : ℝ} (hφ : IsBump φ)
    (hB : ∀ g : Grid, g.Legal → 80 ≤ g.L →
      ∀ Y x, g.Q φ Y x ≤ B / (g.L : ℝ)^2)
    {g : Grid} (hg : g.Legal) (hL : 80 ≤ g.L) (ha : 0 ≤ a)
    (z : Lattice) (H : ℝ) :
    let χ := weight g.L a z H
    RowMass (conjugate χ id id (blockKernel g φ)) (Real.exp (3*a) * B / (g.L : ℝ)^2) ∧
    RowMass (kerT (conjugate χ id id (blockKernel g φ)))
      (Real.exp (3*a) * B / (g.L : ℝ)^2) := by
  dsimp only
  have hLp : (0 : ℝ) < g.L := by exact_mod_cast (show 0 < g.L by omega)
  have hbound (x y : Lattice) : |conjugate (weight g.L a z H) id id
      (blockKernel g φ) x y| ≤ Real.exp (3*a) * |blockKernel g φ x y| := by
    rw [conjugate, id_eq, id_eq, abs_mul,
      abs_of_nonneg (div_nonneg (weight_pos _ _ _ _ _).le (weight_pos _ _ _ _ _).le)]
    by_cases h : g.liftIndex x = g.liftIndex y
    · apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      apply (weight_ratio ha z H x y).trans
      apply Real.exp_le_exp.mpr
      have hd : (stepNorm (x-y) : ℝ) ≤ 3 * g.L := by
        have := liftIndex_diameter g hg x y h
        exact_mod_cast (show stepNorm (x-y) ≤ 3*g.L by omega)
      apply (div_le_iff₀ hLp).2
      nlinarith [mul_le_mul_of_nonneg_left hd ha]
    · simp [blockKernel, h]
  have hr := block_row_mass hφ hB hg hL
  have hrow (x : Lattice) :
      Summable (fun y => Real.exp (3*a) * |blockKernel g φ x y|) ∧
      (∑' y, Real.exp (3*a) * |blockKernel g φ x y|) ≤
        Real.exp (3*a) * B / (g.L : ℝ)^2 := by
    refine ⟨(hr x).1.mul_left _, ?_⟩
    rw [tsum_mul_left, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hr x).2 (Real.exp_pos _).le
  constructor
  · intro x
    have hs := (hrow x).1.of_nonneg_of_le (fun _ => abs_nonneg _) (hbound x)
    exact ⟨hs, (hs.tsum_le_tsum (hbound x) (hrow x).1).trans (hrow x).2⟩
  · intro x
    have hb (y : Lattice) : |kerT (conjugate (weight g.L a z H) id id
        (blockKernel g φ)) x y| ≤ Real.exp (3*a) * |blockKernel g φ x y| := by
      rw [kerT, blockKernel_symm g φ x y]
      exact hbound y x
    have hs := (hrow x).1.of_nonneg_of_le (fun _ => abs_nonneg _) hb
    exact ⟨hs, (hs.tsum_le_tsum hb (hrow x).1).trans (hrow x).2⟩

end
end SigmaModel.PredSup
