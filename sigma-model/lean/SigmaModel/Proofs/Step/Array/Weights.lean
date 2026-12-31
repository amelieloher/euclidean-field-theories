module

public import SigmaModel.Statements.Step.Poly
public import SigmaModel.Proofs.Obs.Grid.IndexSpread
import SigmaModel.Proofs.Obs.TorusStep.Distance
import SigmaModel.Proofs.Lift.FlatCost.PolySupport

/-!
# Translated prediction row bounds (L1776–L1794)

Compare the weight in a row at a displaced anchor with the centre-distance
exponential weight of the original row estimate.
-/

@[expose] public section

namespace SigmaModel.PredictionArray

open ObsTorus

noncomputable def radialWeight (m : ℕ) (σ t : ℝ) : ℝ :=
  (1 + t) ^ m * Real.exp (σ * t)

theorem radialWeight_nonneg (m : ℕ) (σ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ radialWeight m σ t := by
  unfold radialWeight
  positivity

theorem radialWeight_mono (m : ℕ) {σ s t : ℝ} (hσ : 0 ≤ σ)
    (hs : 0 ≤ s) (hst : s ≤ t) : radialWeight m σ s ≤ radialWeight m σ t := by
  unfold radialWeight
  exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) _)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst hσ))
    (Real.exp_nonneg _) (pow_nonneg (by linarith : 0 ≤ 1 + t) _)

theorem radialWeight_cube (m : ℕ) (hm : 3 ≤ m) {σ t : ℝ}
    (hσ : 0 ≤ σ) (ht : 0 ≤ t) : t ^ 3 ≤ radialWeight m σ t := by
  calc
    t ^ 3 ≤ (1 + t) ^ 3 := pow_le_pow_left₀ ht (by linarith) _
    _ ≤ (1 + t) ^ m := pow_le_pow_right₀ (by linarith) hm
    _ ≤ radialWeight m σ t := by
      unfold radialWeight
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (mul_nonneg hσ ht))

/-- Distance from a row's block index after recentering at a different fine site. -/
theorem recentered_distance {g : StepGrid} (hg : g.IsLawful) (o x z : Lattice) :
    euclNorm z ≤ 1 + g.centreDist x (g.index o + z) / g.side +
      euclNorm (x - o) / g.side := by
  have hL : (0 : ℝ) < g.side := Nat.cast_pos.mpr hg.side_pos
  obtain ⟨_, hnear, hcentre⟩ := IndexSpread.proof g hg o o
  let Y := g.index o + z
  have H := norm_sub_le
    (⟨g.centre Y 0 - o 0, g.centre Y 1 - o 1⟩ : ℂ)
    (⟨g.centre (g.index o) 0 - o 0, g.centre (g.index o) 1 - o 1⟩ : ℂ)
  have ht : (g.side : ℝ) * euclNorm z ≤ g.centreDist o Y + g.centreDist o (g.index o) := by
    have he : Y - g.index o = z := by dsimp [Y]; abel
    rw [← he, ← hcentre]
    unfold StepGrid.centreDist
    simp only [Complex.norm_def, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at H
    convert H using 3 <;> ring
  have hs := LiftFlat.centreDist_add_le g x (o - x) Y
  rw [show x + (o - x) = o by abel, show o - x = -(x - o) by abel, euclNorm_neg] at hs
  rw [mul_comm] at ht
  have ht' := (le_div_iff₀ hL).mpr ht
  have h := (div_le_div_iff_of_pos_right hL).mpr
    (show g.centreDist o Y + g.centreDist o (g.index o) ≤
      g.centreDist x Y + euclNorm (x - o) + g.side by linarith)
  have he := ht'.trans h
  rw [add_div, add_div, div_self hL.ne'] at he
  exact he.trans_eq (by ring)

/-- The radial weight at a shifted argument is controlled by the row exponential. -/
theorem radialWeight_shift (m : ℕ) (hm : m ≤ 8) {c σ : ℝ} (hc : 0 < c)
    (hσ : 0 ≤ σ) (hσc : σ ≤ c / 2) {t d s : ℝ}
    (ht : 0 ≤ t) (hd : 0 ≤ d) (hs : 0 ≤ s) (h : t ≤ 1 + d + s) :
    radialWeight m σ t ≤
      (Nat.factorial 8 : ℝ) / (c / 2) ^ 8 * Real.exp (3 * c / 2) *
      radialWeight m σ s * Real.exp (c * d) := by
  have hpoly : (1 + t) ^ m ≤ (2 + d) ^ 8 * (1 + s) ^ m := by
    have hbase : 1 + t ≤ (2 + d) * (1 + s) := by nlinarith
    calc
      _ ≤ ((2 + d) * (1 + s)) ^ m := pow_le_pow_left₀ (by linarith) hbase _
      _ = (2 + d) ^ m * (1 + s) ^ m := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hm) (by positivity)
  have hpow := Real.pow_div_factorial_le_exp (c / 2 * (2 + d)) (by positivity) 8
  have hpoly' : (2 + d) ^ 8 ≤ (Nat.factorial 8 : ℝ) / (c / 2) ^ 8 *
      Real.exp (c / 2 * (2 + d)) := by
    rw [mul_pow] at hpow
    have hpos : 0 < (c / 2) ^ 8 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    have hh := (div_le_iff₀ (show 0 < (Nat.factorial 8 : ℝ) by norm_num)).mp hpow
    simpa only [mul_comm] using hh
  have hexp : Real.exp (σ * t) ≤ Real.exp (σ * s) * Real.exp (c / 2 * (1 + d)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left h hσ,
      mul_le_mul_of_nonneg_right hσc (show 0 ≤ 1 + d by linarith)]
  unfold radialWeight
  calc
    _ ≤ ((2 + d) ^ 8 * (1 + s) ^ m) *
        (Real.exp (σ * s) * Real.exp (c / 2 * (1 + d))) :=
      mul_le_mul hpoly hexp (Real.exp_nonneg _) (by positivity)
    _ ≤ ((Nat.factorial 8 : ℝ) / (c / 2) ^ 8 * Real.exp (c / 2 * (2 + d)) *
          (1 + s) ^ m) * (Real.exp (σ * s) * Real.exp (c / 2 * (1 + d))) := by
      gcongr
    _ = _ := by
      have he : Real.exp (c / 2 * (2 + d)) * Real.exp (c / 2 * (1 + d)) =
          Real.exp (3 * c / 2) * Real.exp (c * d) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      linear_combination ((Nat.factorial 8 : ℝ) / (c / 2) ^ 8 * (1 + s) ^ m *
        Real.exp (σ * s)) * he

/-- The coefficient in the row budget after absorbing the polynomial into the exponential. -/
noncomputable def rowConstant (c : ℝ) : ℝ :=
  (Nat.factorial 8 : ℝ) / (c / 2) ^ 8 * Real.exp (3 * c / 2)

theorem rowConstant_pos {c : ℝ} (hc : 0 < c) : 0 < rowConstant c := by
  unfold rowConstant
  positivity

/-- The bound in the weight anchored at the block of another fine site. -/
theorem translated_row {g : StepGrid} (hg : g.IsLawful) {c B σ : ℝ} (hc : 0 < c)
    (hσ : 0 ≤ σ) (hσc : σ ≤ c / 2) {m : ℕ} (hm : m ≤ 8)
    (P : Lattice → Lattice → ℝ)
    (hrow : ∀ ds : List (Fin 2), ds.length ≤ 3 → ∀ x S,
      ∑ Y ∈ S, Real.exp (c * (g.centreDist x Y / g.side)) *
        |latticeDiff ds (fun y => P y Y) x| ≤ B / (g.side : ℝ) ^ ds.length)
    (ds : List (Fin 2)) (hd : ds.length ≤ 3) (o x : Lattice) (S : Finset Lattice) :
    ∑ z ∈ S, radialWeight m σ (euclNorm z) *
        |latticeDiff ds (fun y => P y (g.index o + z)) x| ≤
      rowConstant c * B * radialWeight m σ (euclNorm (x - o) / g.side) /
        (g.side : ℝ) ^ ds.length := by
  classical
  let A := rowConstant c * radialWeight m σ (euclNorm (x - o) / g.side)
  have hA : 0 ≤ A := mul_nonneg (rowConstant_pos hc).le
    (radialWeight_nonneg _ _ (div_nonneg (euclNorm_nonneg _) (Nat.cast_nonneg _)))
  have hinj : Function.Injective (fun z : Lattice => g.index o + z) :=
    fun _ _ h => add_left_cancel h
  calc
    _ ≤ ∑ z ∈ S, A * (Real.exp (c * (g.centreDist x (g.index o + z) / g.side)) *
        |latticeDiff ds (fun y => P y (g.index o + z)) x|) := by
      apply Finset.sum_le_sum
      intro z _
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact radialWeight_shift m hm hc hσ hσc (euclNorm_nonneg _)
        (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
        (div_nonneg (euclNorm_nonneg _) (Nat.cast_nonneg _)) (recentered_distance hg o x z)
    _ = A * ∑ Y ∈ S.image (fun z => g.index o + z),
        Real.exp (c * (g.centreDist x Y / g.side)) *
          |latticeDiff ds (fun y => P y Y) x| := by
      rw [Finset.mul_sum, Finset.sum_image]
      intro _ _ _ _ h
      exact hinj h
    _ ≤ A * (B / (g.side : ℝ) ^ ds.length) :=
      mul_le_mul_of_nonneg_left (hrow ds hd x _) hA
    _ = _ := by dsimp [A]; ring

/-- On displacements at least one block side, scaling the weight gains three powers of the side. -/
theorem radialWeight_large (m : ℕ) (hm : 3 ≤ m) (hm' : m ≤ 8) {σ R L : ℝ}
    (hσ : 0 ≤ σ) (hL : 1 ≤ L) (hR : L ≤ R) :
    radialWeight m σ (R / L) ≤ 256 * radialWeight m σ R / L ^ 3 := by
  have hLp : 0 < L := by linarith
  have hRp : 0 ≤ R := by linarith
  have hd : 0 ≤ R / L := by positivity
  have hdiv : R / L ≤ R := (div_le_iff₀ hLp).mpr (by nlinarith)
  have hpoly : L ^ 3 * (1 + R / L) ^ m ≤ 256 * (1 + R) ^ m := calc
    _ ≤ L ^ m * (1 + R / L) ^ m :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hm) (by positivity)
    _ = (L + R) ^ m := by rw [← mul_pow, mul_add, mul_one, mul_div_cancel₀ _ hLp.ne']
    _ ≤ (2 * (1 + R)) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = 2 ^ m * (1 + R) ^ m := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (show (2 : ℝ) ^ m ≤ 256 by exact (pow_le_pow_right₀ (by norm_num) hm').trans_eq (by norm_num))
      (by positivity)
  apply (le_div_iff₀ (by positivity : 0 < L ^ 3)).mpr
  unfold radialWeight
  calc
    _ = (L ^ 3 * (1 + R / L) ^ m) * Real.exp (σ * (R / L)) := by ring
    _ ≤ (256 * (1 + R) ^ m) * Real.exp (σ * R) :=
      mul_le_mul hpoly (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdiv hσ))
        (Real.exp_nonneg _) (by positivity)
    _ = _ := by ring

end SigmaModel.PredictionArray
