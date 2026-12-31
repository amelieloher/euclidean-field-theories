module

public import YMFlow.M1.Proofs.Stability.Symb2
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc30
import YMFlow.Lib.Torus.Torus06

/-!
# Stability: the resolvent identity in symbol norms
-/

public section

namespace YMFlow.M1.Stability

open YMFlow Matrix

/-- `|C_X - C_Y| ≤ C ε` on the complement of `h`. -/
theorem delta_bound (hL : Legendre.Stmt) (hLap : Facts.LaplacianStmt) {η ν θ μ : ℝ} {X Y : Kern}
    (hX : InClass η ν X) (hY : InClass θ μ Y) (hη : 0 < η) (hν : 0 < ν) (hθ : 0 < θ) (hμ : 0 < μ)
    (ε : ℝ) (hε : ∀ k : Dir → ℝ, k ≠ 0 → mnorm (X.symbolK k - Y.symbolK k) ≤ ε * kEuc k ^ 4)
    {k : Dir → ℝ} (hk : k ∈ kbox) (hk0 : k ≠ 0) :
    mnorm (X.transInv k - Y.transInv k) ≤
      16 * (η⁻¹ * (Real.pi ^ 2 / 4)) * (θ⁻¹ * (Real.pi ^ 2 / 4)) * ε := by
  obtain ⟨tx, -, -⟩ := legendre_at hL hX hη hν.le hk hk0
  obtain ⟨ty, -, -⟩ := legendre_at hL hY hθ hμ.le hk hk0
  have hres := tx.resolvent ty
  have hkp := Lib.Misc.kEuc_pos hk0
  have hx := transInv_mnorm_le hL hLap hX hη hν hk hk0
  have hy := transInv_mnorm_le hL hLap hY hθ hμ hk hk0
  have hd := hε k hk0
  have hε0 : 0 ≤ ε := by
    have := (Lib.Torus.mnorm_nonneg (X.symbolK k - Y.symbolK k)).trans hd
    exact nonneg_of_mul_nonneg_left this (by positivity)
  rw [hres, Lib.Misc.mnorm_neg]
  refine (Lib.Misc.mnorm_mul3_le _ _ _).trans ?_
  set a := mnorm (X.transInv k)
  set b := mnorm (Y.transInv k)
  set d := mnorm (X.symbolK k - Y.symbolK k)
  have ha := Lib.Torus.mnorm_nonneg (X.transInv k)
  have hb := Lib.Torus.mnorm_nonneg (Y.transInv k)
  have hd0 := Lib.Torus.mnorm_nonneg (X.symbolK k - Y.symbolK k)
  have hk4 : kEuc k ^ 4 = (kEuc k ^ 2) * (kEuc k ^ 2) := by ring
  have hab : a * b * kEuc k ^ 4 ≤ (η⁻¹ * (Real.pi ^ 2 / 4)) * (θ⁻¹ * (Real.pi ^ 2 / 4)) := by
    rw [hk4]
    calc a * b * (kEuc k ^ 2 * kEuc k ^ 2) = (a * kEuc k ^ 2) * (b * kEuc k ^ 2) := by ring
      _ ≤ _ := mul_le_mul hx hy (by positivity) (by positivity)
  have s1 : 16 * a * d * b ≤ 16 * a * (ε * kEuc k ^ 4) * b :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) hb
  have s2 : 16 * (a * b * kEuc k ^ 4) * ε ≤
      16 * ((η⁻¹ * (Real.pi ^ 2 / 4)) * (θ⁻¹ * (Real.pi ^ 2 / 4))) * ε :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab (by norm_num)) hε0
  calc 16 * a * d * b ≤ 16 * a * (ε * kEuc k ^ 4) * b := s1
    _ = 16 * (a * b * kEuc k ^ 4) * ε := by ring
    _ ≤ _ := s2
    _ = _ := by ring

/-- `|X̂ - Ŷ| ≤ C |k|⁴ |C_X - C_Y|`. -/
theorem symb_diff_bound (hL : Legendre.Stmt) {η ν θ μ : ℝ} {X Y : Kern}
    (hX : InClass η ν X) (hY : InClass θ μ Y) (hη : 0 < η) (hν : 0 < ν) (hθ : 0 < θ) (hμ : 0 < μ)
    {k : Dir → ℝ} (hk : k ∈ kbox) (hk0 : k ≠ 0) :
    mnorm (X.symbolK k - Y.symbolK k) ≤
      16 * (4 * η⁻¹ * (ν ^ 2)⁻¹) * (4 * θ⁻¹ * (μ ^ 2)⁻¹) * kEuc k ^ 4 *
        mnorm (X.transInv k - Y.transInv k) := by
  obtain ⟨tx, -, -⟩ := legendre_at hL hX hη hν.le hk hk0
  obtain ⟨ty, -, -⟩ := legendre_at hL hY hθ hμ.le hk hk0
  rw [tx.resolvent' ty, Lib.Misc.mnorm_neg]
  refine (Lib.Misc.mnorm_mul3_le _ _ _).trans ?_
  have hx := symbolK_mnorm_le hL hX hη hν hk
  have hy := symbolK_mnorm_le hL hY hθ hμ hk
  have ha := Lib.Torus.mnorm_nonneg (X.symbolK k)
  have hb := Lib.Torus.mnorm_nonneg (Y.symbolK k)
  have hd := Lib.Torus.mnorm_nonneg (X.transInv k - Y.transInv k)
  calc 16 * mnorm (X.symbolK k) * mnorm (X.transInv k - Y.transInv k) * mnorm (Y.symbolK k)
      = 16 * (mnorm (X.symbolK k) * mnorm (Y.symbolK k)) * mnorm (X.transInv k - Y.transInv k) := by ring
    _ ≤ 16 * ((4 * η⁻¹ * (ν ^ 2)⁻¹ * kEuc k ^ 2) * (4 * θ⁻¹ * (μ ^ 2)⁻¹ * kEuc k ^ 2)) *
          mnorm (X.transInv k - Y.transInv k) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul hx hy hb (by positivity)) (by norm_num)) hd
    _ = _ := by ring

end YMFlow.M1.Stability
