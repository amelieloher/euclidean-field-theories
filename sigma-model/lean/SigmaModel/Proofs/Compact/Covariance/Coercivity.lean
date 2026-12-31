module

public import SigmaModel.Proofs.Compact.Covariance.GridWeights
public import SigmaModel.Proofs.Compact.Covariance.LocalEnergy

/-! Coercivity of the cut-grid precision by block Poincaré (P2:L1049). -/

public section

open SigmaModel.Compact
open scoped Matrix

namespace SigmaModel.CompactCovarianceAux

private theorem block_card (g : Grid) (hg : g.Legal) (Y : g.Y) :
    (g.block Y).card ≤ (2 * (2 * (g.L + 1)) + 1) ^ 2 := by
  classical
  by_cases h : (g.block Y).Nonempty
  · obtain ⟨x, hx⟩ := h
    have hx' : g.index x = Y := (Finset.mem_filter.mp hx).2
    refine (Finset.card_le_card (t := Finset.univ.filter
      fun y => siteDist x y ≤ 2 * (g.L + 1)) ?_).trans ?_
    · intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        blockDiameter g hg (hx'.trans (Finset.mem_filter.mp hy).2.symm)⟩
    · simpa only [SquareTorus.graphDist_eq] using
        Tools.graphBall_card_le (Periods.square g.fine g.fine) x (2 * (g.L + 1))
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private theorem mean_square_sum (g : Grid) (hg : g.Legal) (m : g.Y → ℝ) :
    ∑ x : g.X, m (g.index x) ^ 2 ≤
      ((2 * (2 * (g.L + 1)) + 1 : ℕ) : ℝ) ^ 2 * ∑ Y, m Y ^ 2 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := g.index) (t := Finset.univ)
    (fun x _ => Finset.mem_univ (g.index x)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro Y _
  change ∑ x ∈ g.block Y, m (g.index x) ^ 2 ≤ _
  calc
    _ = ∑ _ ∈ g.block Y, m Y ^ 2 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast block_card g hg Y) (sq_nonneg _)

private theorem deviation_square (g : Grid) (hg : g.Legal) (hL : 10 ≤ g.L)
    {φ : ℝ → ℝ} (hφ : IsBump φ) (f : g.X → ℝ) (x : g.X) :
    let d := 2 * (g.L + 1)
    (f x - (g.Q φ *ᵥ f) (g.index x)) ^ 2 ≤
      (d : ℝ) ^ 2 * localDirichlet f x d := by
  let d := 2 * (g.L + 1)
  obtain ⟨hQ, hsum, hsupp⟩ := weights g hg hL hφ
  let w := g.Q φ (g.index x)
  have hw : ∑ y, w y = 1 := hsum _
  have he : f x - (g.Q φ *ᵥ f) (g.index x) = ∑ y, w y * (f x - f y) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul,
      Matrix.mulVec, dotProduct, w]
  rw [he]
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ)
    (r := fun y => w y * (f x - f y)) (f := w) (g := fun y => w y * (f x - f y) ^ 2)
    (fun y _ => hQ _ _) (fun y _ => mul_nonneg (hQ _ _) (sq_nonneg _))
    (fun y _ => by ring_nf; exact le_rfl)).trans ?_
  rw [hw, one_mul]
  calc
    _ ≤ ∑ y, w y * ((d : ℝ) ^ 2 * localDirichlet f x d) := by
      apply Finset.sum_le_sum
      intro y _
      by_cases h : g.index y = g.index x
      · apply mul_le_mul_of_nonneg_left _ (hQ _ _)
        rw [← neg_sub, neg_sq]
        exact localDifference f x y (blockDiameter g hg h.symm)
      · simp [w, hsupp _ _ h]
    _ = _ := by rw [← Finset.sum_mul, hw, one_mul]

/-- A uniform cut-grid block Poincaré estimate with constants depending only on the side. -/
theorem blockPoincare (g : Grid) (hg : g.Legal) (hL : 10 ≤ g.L)
    {φ : ℝ → ℝ} (hφ : IsBump φ) (f : g.X → ℝ) :
    let d := 2 * (g.L + 1)
    let N := ((2 * d + 1 : ℕ) : ℝ) ^ 2
    ∑ x, f x ^ 2 ≤ 2 * N * ((d : ℝ) ^ 2 * dirichlet f + ∑ Y, (g.Q φ *ᵥ f) Y ^ 2) := by
  let d := 2 * (g.L + 1)
  let N := ((2 * d + 1 : ℕ) : ℝ) ^ 2
  let m := g.Q φ *ᵥ f
  have hdev := fun x => deviation_square g hg hL hφ f x
  have hmean : ∑ x : g.X, m (g.index x) ^ 2 ≤ N * ∑ Y, m Y ^ 2 :=
    mean_square_sum g hg m
  have hloc : ∑ x, localDirichlet f x d ≤ N * dirichlet f := sum_localDirichlet f d
  calc
    _ ≤ ∑ x : g.X, (2 * ((d : ℝ) ^ 2 * localDirichlet f x d) +
        2 * m (g.index x) ^ 2) := by
      apply Finset.sum_le_sum
      intro x _
      have h := hdev x
      change (f x - m (g.index x)) ^ 2 ≤ (d : ℝ) ^ 2 * localDirichlet f x d at h
      nlinarith [sq_nonneg (f x - 2 * m (g.index x))]
    _ = (2 * (d : ℝ) ^ 2) * ∑ x, localDirichlet f x d +
        2 * ∑ x : g.X, m (g.index x) ^ 2 := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
      ring_nf
    _ ≤ (2 * (d : ℝ) ^ 2) * (N * dirichlet f) + 2 * (N * ∑ Y, m Y ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hloc (by positivity))
        (mul_le_mul_of_nonneg_left hmean (by positivity))
    _ = _ := by ring

/-- The quadratic form of the augmented precision is the incoming energy plus
the squared norm of the block means. -/
theorem quadratic_A (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ) (f : g.X → ℝ) :
    quadratic (g.A φ K) f = quadratic K f + ∑ Y, (g.Q φ *ᵥ f) Y ^ 2 := by
  unfold quadratic Grid.A
  simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, pow_two]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ x : g.X, ∑ Y : g.Y, ∑ y : g.X,
        f x * (g.Q φ Y x * g.Q φ Y y) * f y := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = ∑ Y : g.Y, ∑ x : g.X, ∑ y : g.X,
        f x * (g.Q φ Y x * g.Q φ Y y) * f y := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro Y _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring

theorem coercive (g : Grid) (hg : g.Legal) (hL : 10 ≤ g.L)
    {φ : ℝ → ℝ} (hφ : IsBump φ) {c C rate : ℝ} (hc : 0 < c)
    (K : Matrix g.X g.X ℝ) (hK : IsQuadratic c C rate K) (f : g.X → ℝ) :
    let d := 2 * (g.L + 1)
    let N := ((2 * d + 1 : ℕ) : ℝ) ^ 2
    min (2 * c / (d : ℝ) ^ 2) 1 / (2 * N) * ∑ x, f x ^ 2 ≤ quadratic (g.A φ K) f := by
  let d := 2 * (g.L + 1)
  let N := ((2 * d + 1 : ℕ) : ℝ) ^ 2
  let a := min (2 * c / (d : ℝ) ^ 2) 1
  have hd : 0 < (d : ℝ) ^ 2 := by dsimp [d]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have ha : 0 < a := lt_min (div_pos (by positivity) hd) zero_lt_one
  have h1 : a * (d : ℝ) ^ 2 ≤ 2 * c := (le_div_iff₀ hd).mp (min_le_left _ _)
  have h2 : a ≤ 1 := min_le_right _ _
  have hdir : 0 ≤ dirichlet f := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmean : 0 ≤ ∑ Y, (g.Q φ *ᵥ f) Y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp := blockPoincare g hg hL hφ f
  change ∑ x, f x ^ 2 ≤ 2 * N * ((d : ℝ) ^ 2 * dirichlet f +
    ∑ Y, (g.Q φ *ᵥ f) Y ^ 2) at hp
  change a / (2 * N) * ∑ x, f x ^ 2 ≤ _
  rw [quadratic_A]
  calc
    _ ≤ (a / (2 * N)) * (2 * N * ((d : ℝ) ^ 2 * dirichlet f +
        ∑ Y, (g.Q φ *ᵥ f) Y ^ 2)) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (a * (d : ℝ) ^ 2) * dirichlet f + a * ∑ Y, (g.Q φ *ᵥ f) Y ^ 2 := by
      field_simp
    _ ≤ (2 * c) * dirichlet f + 1 * ∑ Y, (g.Q φ *ᵥ f) Y ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_right h1 hdir) (mul_le_mul_of_nonneg_right h2 hmean)
    _ ≤ _ := by rw [one_mul]; exact add_le_add (hK.2.2.1 f) le_rfl

end SigmaModel.CompactCovarianceAux
