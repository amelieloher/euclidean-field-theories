module

public import SigmaModel.Proofs.Compact.MinimumMatch.PredictionEquation
public import SigmaModel.Proofs.Compact.MinimumMatch.FinePatch
public import SigmaModel.Proofs.Compact.MinimumMatch.Coercivity

/-!
# The block precision terms in the prediction comparison, P2:L1068.
-/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact Finset

theorem gram_entry (g : Grid) (φ : ℝ → ℝ) (x y : g.X) :
    ((g.Q φ).transpose * g.Q φ) x y =
      g.Q φ (g.index x) x * g.Q φ (g.index x) y := by
  rw [Matrix.mul_apply]
  exact sum_eq_single (g.index x) (fun Y _ hy =>
    by simp [Q_support g φ Y x (Ne.symm hy)]) (by simp)

theorem prediction_rhs {g : Grid} {n : ℕ} (φ : ℝ → ℝ) (V : Config g.Y n) (x : g.X) :
    ∑ Y, g.Q φ Y x • (V Y : Amb n) = g.Q φ (g.index x) x • (V (g.index x) : Amb n) := by
  exact sum_eq_single (g.index x) (fun Y _ hy =>
    by simp [Q_support g φ Y x (Ne.symm hy)]) (by simp)

/-- The precision is exponentially bounded in fine-site distance as well. -/
theorem precision_fine_bound {g : Grid} (hg : g.Legal) {φ : ℝ → ℝ} (hφ : IsBump φ)
    (K : Matrix g.X g.X ℝ) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hK : ∀ x y, |K x y| ≤ C * Real.exp (-2 * c * siteDist x y)) :
    ∀ x y, |g.A φ K x y| ≤ (C + Real.exp (4 * c * (g.L + 1))) * Real.exp (-c * siteDist x y) := by
  intro x y
  have hgram : |g.Q φ (g.index x) x * g.Q φ (g.index x) y| ≤
      Real.exp (4 * c * (g.L + 1)) * Real.exp (-c * siteDist x y) := by
    by_cases he : g.index x = g.index y
    · have hd := fine_dist_le g hg x y
      rw [he] at hd
      have hd' : siteDist (g.index y) (g.index y) = 0 := by simp [siteDist]
      rw [hd', zero_add, Nat.mul_comm (g.L + 1) 4] at hd
      have hreal : (siteDist x y : ℝ) ≤ 4 * (g.L + 1) := by
        exact_mod_cast hd
      have h1 : 1 ≤ Real.exp (4 * c * (g.L + 1)) * Real.exp (-c * siteDist x y) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        nlinarith
      rw [abs_of_nonneg (mul_nonneg (Q_nonneg hφ g _ _) (Q_nonneg hφ g _ _))]
      exact ((mul_le_mul (Q_le_one hφ g _ _) (Q_le_one hφ g _ _)
        (Q_nonneg hφ g _ _) zero_le_one).trans_eq (one_mul 1)).trans h1
    · rw [Q_support g φ _ y (Ne.symm he), mul_zero, abs_zero]
      positivity
  have hK' : |K x y| ≤ C * Real.exp (-c * siteDist x y) :=
    (hK x y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    have h : 0 ≤ c * siteDist x y := by positivity
    linarith)) hC)
  change |K x y + ((g.Q φ).transpose * g.Q φ) x y| ≤ _
  rw [gram_entry]
  exact (abs_add_le _ _).trans ((add_le_add hK' hgram).trans_eq (by ring))

/-- Prediction values have uniformly bounded norm from the assumed prediction
row mass. -/
theorem prediction_uniform {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ M : ℝ, 0 < M ∧ ∀ (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ),
      g.PredictionBound φ K c C → ∀ {n : ℕ} (V : Config g.Y n) (x : g.X),
        ‖g.predict φ K V x‖ ≤ M := by
  obtain ⟨B, hB, hm⟩ := graph_exp_mass hc
  refine ⟨C * B, by positivity, ?_⟩
  intro g φ K hp n V x
  unfold Grid.predict
  calc
    _ ≤ ∑ Y, C * Real.exp (-c * siteDist (g.index x) Y) := by
      refine norm_sum_le_of_le _ fun Y _ => ?_
      rw [norm_smul, Real.norm_eq_abs, show ‖(V Y : Amb n)‖ = 1 by simp, mul_one]
      exact (le_add_of_nonneg_right (by positivity : 0 ≤ (g.L : ℝ) *
        |g.P φ K (x + step g.fine g.fine 0) Y - g.P φ K x Y|)).trans (hp x Y 0)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hm _ _) hC.le

/-- Matching fine sites have identical Gram entries because whole blocks and
normalized weights are matched. -/
theorem patch_gram_match {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal)
    {o : g.Y} {o' : g'.Y} {r s : ℕ} (hr : r + g.L ≤ s)
    (m : Match ({o} : Finset g.Y) ({o'} : Finset g'.Y) s)
    (hl : g.L = g'.L) (hf : m.sameGrid = true → g.fine = g'.fine)
    (hsame : m.sameGrid = false → g'.remainder = 0) (φ : ℝ → ℝ) (hφ : IsBump φ)
    (x y : FinePatch g o r) :
    let F := finePatchEquiv hg hg' hr m hl hf hsame
    ((g.Q φ).transpose * g.Q φ) x.val y.val =
      ((g'.Q φ).transpose * g'.Q φ) (F x).val (F y).val := by
  dsimp only
  let F := finePatchEquiv hg hg' hr m hl hf hsame
  have hi₁ := finePatchEquiv_index hg hg' hr m hl hf hsame x
  have hi₂ := finePatchEquiv_index hg hg' hr m hl hf hsame y
  have hiff : g.index x.val = g.index y.val ↔ g'.index (F x).val = g'.index (F y).val := by
    rw [hi₁, hi₂]
    constructor
    · intro h
      have he : inclNeighbourhood (by omega : r ≤ s) ⟨g.index x.val, x.property⟩ =
          inclNeighbourhood (by omega : r ≤ s) ⟨g.index y.val, y.property⟩ := Subtype.ext h
      rw [he]
    · intro h
      exact congrArg Subtype.val (m.equiv.injective (Subtype.ext h))
  rw [gram_entry, gram_entry]
  by_cases h : g.index x.val = g.index y.val
  · have hh := hiff.mp h
    have hQ₁ := finePatchEquiv_Q hg hg' hr m hl hf hsame φ hφ x
    have hQ₂ := finePatchEquiv_Q hg hg' hr m hl hf hsame φ hφ y
    dsimp only at hQ₁ hQ₂
    rw [← h, ← hh] at hQ₂
    rw [hQ₁, hQ₂]
  · have hh : g'.index (F x).val ≠ g'.index (F y).val := fun he => h (hiff.mpr he)
    change g.Q φ (g.index x.val) x.val * g.Q φ (g.index x.val) y.val =
      g'.Q φ (g'.index (F x).val) (F x).val * g'.Q φ (g'.index (F x).val) (F y).val
    rw [Q_support g φ _ _ (Ne.symm h), Q_support g' φ _ _ (Ne.symm hh), mul_zero, mul_zero]

end SigmaModel.CompactMinimumComparison
