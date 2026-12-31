module

public import SigmaModel.Proofs.Lift.FlatScore.Model
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniform parent-chart jets for the flat score

Use the fixed clipping radius and the local formulas of L3875–L3892.
The only compact parameter sets have dimension determined by the spin dimension.
-/

@[expose] public section

open Filter Set ContinuousLinearMap
open scoped RealInnerProductSpace

namespace SigmaModel.LiftFlatScore

open Bg

theorem chart_threshold (n : ℕ) :
    ∃ b₀ : ℝ, Real.exp 1 < b₀ ∧
      ∀ b ≥ b₀, 1 ≤ Real.log b ∧
        spinNoise b * Real.log b ^ 60 < (8 * (n + 2 : ℝ))⁻¹ := by
  let δ := (8 * (n + 2 : ℝ))⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have h := (isLittleO_log_rpow_rpow_atTop 60 (by norm_num : (0 : ℝ) < 1 / 2)).def
    (half_pos hδ)
  have hev : ∀ᶠ b : ℝ in atTop,
      Real.exp 1 < b ∧ 1 ≤ Real.log b ∧ spinNoise b * Real.log b ^ 60 < δ := by
    filter_upwards [eventually_gt_atTop (Real.exp 1),
      Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ), h] with b hb hs h
    have hb' : 0 < b := (Real.exp_pos _).trans hb
    have hn : 0 < Real.sqrt b := Real.sqrt_pos.2 hb'
    rw [← show ((60 : ℕ) : ℝ) = 60 by norm_num, Real.rpow_natCast,
      ← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (zero_le_one.trans hs) _), abs_of_nonneg hn.le] at h
    refine ⟨hb, hs, ?_⟩
    calc
      _ ≤ (Real.sqrt b)⁻¹ * (δ / 2 * Real.sqrt b) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hn.le)
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp hev
  exact ⟨b₀, (hb₀ b₀ le_rfl).1, fun _ hb => (hb₀ _ hb).2⟩

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

theorem parentRaw_opNorm (e : Sph n) (j : Coarse D) (hs : 1 ≤ Real.log D.strength) :
    ‖parentRaw D e j‖ ≤ (radius D)⁻¹ * n := by
  have hR : 0 < radius D := pow_pos (zero_lt_one.trans_le hs) _
  refine opNorm_le_bound _ (by positivity) fun p => ?_
  change ‖(radius D)⁻¹ • projection e (siteVector j p.1)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  calc
    _ ≤ (radius D)⁻¹ * (1 * (n * ‖p.1‖)) := by
      refine mul_le_mul_of_nonneg_left ((projection e).le_opNorm _ |>.trans ?_) (by positivity)
      exact mul_le_mul (projection_norm e) ((siteVector j).le_opNorm p.1 |>.trans
        (mul_le_mul_of_nonneg_right (siteVector_norm j) (norm_nonneg _))) (norm_nonneg _)
        zero_le_one
    _ ≤ _ := by
      rw [one_mul, mul_assoc]
      gcongr
      exact le_max_left _ _

theorem inputRaw_opNorm (e : Sph n) (x : Fine D) (hs : 1 ≤ Real.log D.strength) :
    ‖inputRaw D e x‖ ≤ (radius D)⁻¹ * n := by
  have hR : 0 < radius D := pow_pos (zero_lt_one.trans_le hs) _
  refine opNorm_le_bound _ (by positivity) fun p => ?_
  change ‖(radius D)⁻¹ • projection e (siteVector x p.2)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  calc
    _ ≤ (radius D)⁻¹ * (1 * (n * ‖p.2‖)) := by
      refine mul_le_mul_of_nonneg_left ((projection e).le_opNorm _ |>.trans ?_) (by positivity)
      exact mul_le_mul (projection_norm e) ((siteVector x).le_opNorm p.2 |>.trans
        (mul_le_mul_of_nonneg_right (siteVector_norm x) (norm_nonneg _))) (norm_nonneg _)
        zero_le_one
    _ ≤ _ := by
      rw [one_mul, mul_assoc]
      gcongr
      exact le_max_right _ _

theorem norm_parentRaw_le (e : Sph n) (j : Coarse D) {p : D.CommonCoords}
    (hs : 1 ≤ Real.log D.strength) (hp : ‖p.1‖ ≤ Real.log D.strength ^ 45) :
    ‖parentRaw D e j p‖ ≤ n := by
  have hR : 0 < radius D := pow_pos (zero_lt_one.trans_le hs) _
  change ‖(radius D)⁻¹ • projection e (siteVector j p.1)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  calc
    _ ≤ (radius D)⁻¹ * (1 * (n * ‖p.1‖)) := by
      refine mul_le_mul_of_nonneg_left ((projection e).le_opNorm _ |>.trans ?_) (by positivity)
      exact mul_le_mul (projection_norm e) ((siteVector j).le_opNorm p.1 |>.trans
        (mul_le_mul_of_nonneg_right (siteVector_norm j) (norm_nonneg _))) (norm_nonneg _)
        zero_le_one
    _ ≤ (radius D)⁻¹ * (n * radius D) := by
      rw [one_mul]
      gcongr
      exact hp.trans (pow_le_pow_right₀ hs (by decide))
    _ = _ := by field_simp

theorem parentRaw_jets (e : Sph n) (j : Coarse D) (r : ℕ) {p : D.CommonCoords}
    (hs : 1 ≤ Real.log D.strength) (hp : ‖p.1‖ ≤ Real.log D.strength ^ 45) :
    JetAt r (parentRaw D e j) p n := by
  refine ⟨(parentRaw D e j).contDiff.contDiffAt, fun k _ => ?_⟩
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact norm_parentRaw_le D e j hs hp
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (parentRaw D e j) =
      fun _ => parentRaw D e j from funext fun _ => (parentRaw D e j).fderiv]
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact (parentRaw_opNorm D e j hs).trans
        (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hs)))
    | succ k => simp [iteratedFDeriv_succ_const]

theorem inputClip_jets (n : ℕ) (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (D : LiftStepData n L)
      (e : Sph n) (x : Fine D) (p : D.CommonCoords), 1 ≤ Real.log D.strength →
        JetAt r (inputClip D e x) p C := by
  obtain ⟨C, hC, h⟩ := norm_iteratedFDeriv_unitClip (E := Amb n) r
  let N := max 1 (n : ℝ)
  refine ⟨C * N ^ r, one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (le_max_left _ _)), ?_⟩
  intro L _ D e x p hs
  let A := inputRaw D e x
  have ho : ‖A‖ ≤ n := (inputRaw_opNorm D e x hs).trans
    (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hs)))
  have hj : JetAt r unitClip (0 + A p) C := ⟨(contDiff_unitClip r).contDiffAt, h _⟩
  have hcomp := hj.affine A 0
  have hbound := hcomp.mono (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_of_le_left zero_le_one) (max_le_max le_rfl ho) _) (by linarith))
  change JetAt r (fun u => unitClip (inputRaw D e x u)) p (C * N ^ r)
  simpa only [zero_add, A, N] using hbound

end SigmaModel.LiftFlatScore
