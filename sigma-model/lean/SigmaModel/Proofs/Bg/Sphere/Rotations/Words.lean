module

public import SigmaModel.Statements.Bg.Sphere.RotationWords

/-!
# Smoothness of rotation words

The successive differentiations at L3002–L3021 and L4100, and the locally smooth
tests at L1074–L1078.
-/

public section

namespace SigmaModel.Bg.RotationWords

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

abbrev Letter (ι : Type*) (n : ℕ) := ι × (Amb n →L[ℝ] Amb n)

theorem contDiffAt_rotWord (w : List (Letter ι n)) (F : (ι → Amb n) → E)
    (q : ι → Amb n) (k : ℕ) (hF : ContDiffAt ℝ (k + w.length : ℕ) F q) :
    ContDiffAt ℝ k (rotWord w F) q := by
  induction w generalizing k with
  | nil => simpa only [List.length_nil, Nat.add_zero, rotWord] using hF
  | cons c w ih =>
    have h : ContDiffAt ℝ (k + 1 : ℕ) (rotWord w F) q :=
      ih (k + 1) (by
        rw [show k + 1 + w.length = k + (c :: w).length by simp; omega]
        exact hF)
    exact (h.fderiv_right (m := k) (by simp)).clm_apply (siteGenerator c.1 c.2).contDiff.contDiffAt

theorem contDiff_rotWord (w : List (Letter ι n)) (F : (ι → Amb n) → E)
    (k : ℕ) (hF : ContDiff ℝ (k + w.length : ℕ) F) :
    ContDiff ℝ k (rotWord w F) :=
  contDiff_iff_contDiffAt.mpr fun q => contDiffAt_rotWord w F q k hF.contDiffAt

theorem rotWord_append (v w : List (Letter ι n)) (F : (ι → Amb n) → E) :
    rotWord (v ++ w) F = rotWord v (rotWord w F) := by
  induction v with
  | nil => rfl
  | cons c v ih => simp only [List.cons_append, rotWord, ih]

theorem rotWord_congr {F G : (ι → Amb n) → E} {q : ι → Amb n}
    (w : List (Letter ι n)) (h : F =ᶠ[nhds q] G) : rotWord w F =ᶠ[nhds q] rotWord w G := by
  induction w with
  | nil => exact h
  | cons c w ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with v hv
    exact DFunLike.congr_fun hv (siteGenerator c.1 c.2 v)

end SigmaModel.Bg.RotationWords
