module

public import SigmaModel.Defs.Spin.Harmonic

/-!
# Sitewise derivative estimates for SpinCentredContraction

L3413–L3416 and L3460. Decompose a tangent velocity into its individual
site variations and bound the differential by the site seminorms.
-/

public section

namespace SigmaModel.SpinContraction

open Bg
open scoped ENNReal

private theorem one_site_le {S : Type} [Fintype S] [DecidableEq S]
    {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (S → Amb n) → E) (q : Config S n) (y : S) (v : Amb n)
    (hv : inner ℝ (q y : Amb n) v = 0) :
    ENNReal.ofReal ‖fderiv ℝ f (ambientConfig q) (Pi.single y v)‖ ≤
      ENNReal.ofReal ‖v‖ * spinSiteDeriv f q y := by
  by_cases h : v = 0
  · simp [h]
  let u := ‖v‖⁻¹ • v
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr h
  have hu : ‖u‖ ≤ 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
  have ht : inner ℝ (q y : Amb n) u = 0 := by simp [u, real_inner_smul_right, hv]
  have hD : ENNReal.ofReal ‖fderiv ℝ f (ambientConfig q) (Pi.single y u)‖ ≤
      spinSiteDeriv f q y :=
    le_iSup_of_le u (le_iSup_of_le hu (le_iSup_of_le ht le_rfl))
  have he : Pi.single (M := fun _ : S => Amb n) y v = ‖v‖ • Pi.single y u := by
    ext x
    by_cases hx : x = y
    · subst x
      simp [u, smul_smul, hnorm.ne']
    · simp [Pi.single_eq_of_ne hx]
  rw [he, map_smul, norm_smul, Real.norm_of_nonneg hnorm.le, ENNReal.ofReal_mul hnorm.le]
  exact mul_le_mul_right hD _

/-- The full differential is bounded by the corresponding weighted sum of site derivatives. -/
theorem differential_le_weighted_sites {S : Type} [Fintype S] [DecidableEq S]
    {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (S → Amb n) → E) (q : Config S n) (v : S → Amb n)
    (hv : ∀ y, inner ℝ (q y : Amb n) (v y) = 0) (w : S → ℝ)
    (hw : ∀ y, ‖v y‖ ≤ w y) :
    ENNReal.ofReal ‖fderiv ℝ f (ambientConfig q) v‖ ≤
      ∑ y, ENNReal.ofReal (w y) * spinSiteDeriv f q y := by
  let D := fderiv ℝ f (ambientConfig q)
  have he : (∑ y, Pi.single y (v y)) = v :=
    LinearMap.sum_single_apply (fun _ : S => Amb n) v
  calc
    _ = ENNReal.ofReal ‖∑ y, D (Pi.single y (v y))‖ := by rw [← map_sum, he]
    _ ≤ ENNReal.ofReal (∑ y, ‖D (Pi.single y (v y))‖) :=
      ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
    _ = ∑ y, ENNReal.ofReal ‖D (Pi.single y (v y))‖ :=
      ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _
    _ ≤ _ := by
      refine Finset.sum_le_sum fun y _ => (one_site_le f q y (v y) (hv y)).trans ?_
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hw y)) _

/-- The polynomial site bound of the cutoff test also controls its full tangent derivative. -/
theorem global_tangent_derivative {S : Type} [Fintype S] [DecidableEq S]
    {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (S → Amb n) → E) (q : Config S n) (v : S → Amb n)
    {g B H N : ℝ} (hg : 0 < g) (hB : 0 ≤ B) (hH : 0 ≤ H) (hN : 0 ≤ N)
    (hTan : ∀ y, inner ℝ (q y : Amb n) (v y) = 0)
    (hv : ∀ y, ‖v y‖ ≤ g * H)
    (hsite : ENNReal.ofReal ‖f (ambientConfig q)‖ + ENNReal.ofReal g *
      ∑ y, spinSiteDeriv f q y ≤ ENNReal.ofReal B * ENNReal.ofReal N) :
    ‖fderiv ℝ f (ambientConfig q) v‖ ≤ H * B * N := by
  have h := differential_le_weighted_sites f q v hTan (fun _ => g * H) hv
  rw [← Finset.mul_sum, ENNReal.ofReal_mul hg.le, mul_comm (ENNReal.ofReal g),
    mul_assoc] at h
  have hsite' : ENNReal.ofReal g * ∑ y, spinSiteDeriv f q y ≤
      ENNReal.ofReal B * ENNReal.ofReal N := (le_add_of_nonneg_left bot_le).trans hsite
  have he : ENNReal.ofReal ‖fderiv ℝ f (ambientConfig q) v‖ ≤
      ENNReal.ofReal H * ENNReal.ofReal B * ENNReal.ofReal N :=
    h.trans ((mul_le_mul_right hsite' _).trans_eq (mul_assoc _ _ _).symm)
  have H := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) he
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _),
    ENNReal.toReal_ofReal hH, ENNReal.toReal_ofReal hB, ENNReal.toReal_ofReal hN] using H

end SigmaModel.SpinContraction
