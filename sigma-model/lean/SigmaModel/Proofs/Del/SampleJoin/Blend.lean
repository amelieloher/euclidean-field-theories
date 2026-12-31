module

public import SigmaModel.Defs.Del.Path
public import SigmaModel.Proofs.Compact.LocalCentres.FoldedSegment
public import SigmaModel.Proofs.Del.SampleJoin.NormalizedChord

/-!
# Normalized interpolation of the endpoints for DelSampleJoin

The nodal interpolation toward a smooth template follows P2:L4495–4507.
-/

public section

namespace SigmaModel.DelSampleJoin

open Compact

noncomputable section

variable {X : Type*} {n : ℕ}

structure Blend (X : Type*) (n : ℕ) where
  start : Config X n
  template : X → Amb n
  weight : X → ℝ
  weight_mem : ∀ x, weight x ∈ Set.Icc 0 1
  close : ∀ x, weight x ≠ 0 → ‖template x - start x‖ ≤ 1 / 2

@[expose] def Blend.perturbation (b : Blend X n) (t : ℝ) (x : X) : Amb n :=
  (t * b.weight x) • (b.template x - b.start x)

@[expose] def Blend.raw (b : Blend X n) (t : ℝ) (x : X) : Amb n :=
  (b.start x : Amb n) + b.perturbation t x

theorem Blend.perturbation_le {b : Blend X n} {t : ℝ} (ht : t ∈ Set.Icc 0 1) (x : X) :
    ‖b.perturbation t x‖ ≤ 1 / 2 := by
  by_cases hx : b.weight x = 0
  · simp [Blend.perturbation, hx]
  have h := mul_le_mul ht.2 (b.weight_mem x).2 (b.weight_mem x).1 zero_le_one
  rw [Blend.perturbation, norm_smul, Real.norm_of_nonneg (mul_nonneg ht.1 (b.weight_mem x).1)]
  exact (mul_le_mul h (b.close x hx) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem Blend.raw_norm_le {b : Blend X n} {t : ℝ} (ht : t ∈ Set.Icc 0 1) (x : X) :
    (1 / 2 : ℝ) ≤ ‖b.raw t x‖ := by
  have h := norm_sub_norm_le (b.start x : Amb n) (b.raw t x)
  rw [norm_eq_of_mem_sphere (b.start x), Blend.raw, sub_add_cancel_left, norm_neg] at h
  change (1 / 2 : ℝ) ≤ ‖(b.start x : Amb n) + b.perturbation t x‖
  linarith [h, b.perturbation_le ht x]

private theorem Blend.raw_ne (b : Blend X n) {t : ℝ} (ht : t ∈ Set.Icc 0 1) (x : X) :
    b.raw t x ≠ 0 :=
  norm_ne_zero_iff.mp (ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le
    (b.raw_norm_le ht x)))

def Blend.path (b : Blend X n) (t : ℝ) : Config X n :=
  fun x => if ht : t ∈ Set.Icc 0 1 then unitSpin (b.raw t x) (b.raw_ne ht x) else b.start x

theorem Blend.coe_path {b : Blend X n} {t : ℝ} (ht : t ∈ Set.Icc 0 1) (x : X) :
    (b.path t x : Amb n) = hat (b.raw t x) := by
  rw [Blend.path, dite_eq_left ht]
  rfl

theorem Blend.path_zero (b : Blend X n) : b.path 0 = b.start := by
  funext x
  apply Subtype.ext
  rw [b.coe_path (by simp), Blend.raw, Blend.perturbation]
  simp [hat]

theorem Blend.path_of_weight_zero {b : Blend X n} {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {x : X} (hx : b.weight x = 0) :
    b.path t x = b.start x := by
  apply Subtype.ext
  rw [b.coe_path ht, Blend.raw, Blend.perturbation, hx]
  simp [hat]

theorem Blend.path_one_of_weight_one {b : Blend X n} {x : X}
    (hx : b.weight x = 1) (hu : ‖b.template x‖ = 1) :
    (b.path 1 x : Amb n) = b.template x := by
  rw [b.coe_path (by simp), Blend.raw, Blend.perturbation, hx, one_mul, one_smul]
  rw [add_sub_cancel, hat, hu, inv_one, one_smul]

theorem Blend.path_chord_speed (b : Blend X n) {s t : ℝ} (hs : s ∈ Set.Icc 0 1)
    (ht : t ∈ Set.Icc 0 1) (x : X) :
    ‖(b.path s x : Amb n) - b.path t x‖ ≤ |s - t| := by
  rw [b.coe_path hs, b.coe_path ht]
  refine (CompactLocalCentres.hat_lipschitz_half _ _ (b.raw_norm_le hs x)
    (b.raw_norm_le ht x)).trans ?_
  by_cases hx : b.weight x = 0
  · simp [Blend.raw, Blend.perturbation, hx]
  have hdiff : b.raw s x - b.raw t x =
      ((s - t) * b.weight x) • (b.template x - b.start x) := by
    simp only [Blend.raw, Blend.perturbation, sub_mul, sub_smul]
    abel
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (b.weight_mem x).1]
  have h := mul_le_mul_of_nonneg_left (b.weight_mem x).2 (abs_nonneg (s - t))
  have h' := mul_le_mul h (b.close x hx) (norm_nonneg _) (by positivity)
  linarith

/-- Bound the difference of the new and original oriented chords of two nodes. -/
theorem Blend.path_chord_difference {b : Blend X n} {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    {x y : X} {η : ℝ} (hη : η ≤ 1 / 2)
    (hx : ‖b.perturbation t x‖ ≤ η) (hy : ‖b.perturbation t y‖ ≤ η) :
    ‖((b.path t x : Amb n) - b.path t y) - ((b.start x : Amb n) - b.start y)‖ ≤
      20 * (‖b.perturbation t x - b.perturbation t y‖ +
        η * ‖(b.start x : Amb n) - b.start y‖) := by
  rw [b.coe_path ht, b.coe_path ht]
  have h := normalize_perturbation_sub_le
    (norm_eq_of_mem_sphere (b.start x)) (norm_eq_of_mem_sphere (b.start y)) hx hy hη
  change ‖(hat (b.raw t x) - (b.start x : Amb n)) -
    (hat (b.raw t y) - (b.start y : Amb n))‖ ≤ _ at h
  convert h using 2
  abel

end
end SigmaModel.DelSampleJoin

