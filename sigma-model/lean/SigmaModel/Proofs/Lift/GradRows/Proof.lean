module

public import SigmaModel.Statements.Lift.SquareMatrices
public import SigmaModel.Statements.Obs.Scalar
import SigmaModel.Proofs.Obs.Fold.KernelAlgebra
import SigmaModel.Proofs.Obs.Grid.IndexSpread
import SigmaModel.Proofs.Obs.TorusStep.Distance
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# LiftGradRows (L4184–L4194)

Subtract the unit gradient at the ancestor from the rescaled row. Affine
reproduction gives the two cancellations required for the remainder estimate.
-/

public section

namespace SigmaModel
namespace LiftGradRows

open ObsTorus
open scoped Matrix

noncomputable section

private def weight (c r : ℝ) : ℝ := (1 + r) ^ 3 * Real.exp (c * r)

private theorem weight_nonneg (c : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ weight c r := by
  unfold weight
  positivity

private theorem star_sub {c b d : ℝ} {z : Lattice} {f q : Lattice → ℝ}
    (hf : StarLe c z f b) (hq : StarLe c z q d) :
    StarLe c z (fun y => f y - q y) (b + d) := by
  intro S
  change ∑ y ∈ S, weight c (euclNorm (y - z)) * |f y - q y| ≤ _
  calc
    _ ≤ ∑ y ∈ S, (weight c (euclNorm (y - z)) * |f y| +
        weight c (euclNorm (y - z)) * |q y|) := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) (weight_nonneg _ (euclNorm_nonneg _))
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add (hf S) (hq S)

private theorem plane_triangle (a b p q : ℝ) :
    √((a + p) ^ 2 + (b + q) ^ 2) ≤ √(a ^ 2 + b ^ 2) + √(p ^ 2 + q ^ 2) := by
  have h := norm_add_le (⟨a, b⟩ : ℂ) (⟨p, q⟩ : ℂ)
  simpa only [Complex.norm_def, Complex.normSq_apply, Complex.add_re, Complex.add_im, pow_two]
    using h

private theorem ancestor_distance (g : StepGrid) (hg : g.IsLawful) (x z Y : Lattice) :
    euclNorm (Y - g.index z) ≤ 1 + euclNorm (x - z) / g.side + g.centreDist x Y / g.side := by
  have hL : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  obtain ⟨_, hz, hcentres⟩ := IndexSpread.proof g hg z z
  have h₁ : g.centreDist x (g.index z) ≤ euclNorm (x - z) + g.centreDist z (g.index z) := by
    unfold StepGrid.centreDist euclNorm
    simp only [Pi.sub_apply, Int.cast_sub]
    convert plane_triangle ((x 0 : ℝ) - z 0) ((x 1 : ℝ) - z 1)
      ((z 0 : ℝ) - g.centre (g.index z) 0) ((z 1 : ℝ) - g.centre (g.index z) 1) using 3 <;>
      ring
  have h₂ : (g.side : ℝ) * euclNorm (Y - g.index z) ≤
      g.centreDist x Y + g.centreDist x (g.index z) := by
    rw [← hcentres]
    unfold StepGrid.centreDist
    have h := plane_triangle (g.centre Y 0 - x 0) (g.centre Y 1 - x 1)
      ((x 0 : ℝ) - g.centre (g.index z) 0) ((x 1 : ℝ) - g.centre (g.index z) 1)
    convert h using 3 <;> ring
  have he : (1 + euclNorm (x - z) / g.side + g.centreDist x Y / g.side) * g.side =
      g.side + euclNorm (x - z) + g.centreDist x Y := by
    rw [add_mul, add_mul, div_mul_cancel₀ _ hL.ne', div_mul_cancel₀ _ hL.ne', one_mul]
  refine le_of_mul_le_mul_right ?_ hL
  rw [he, mul_comm (euclNorm (Y - g.index z))]
  linarith

private theorem weight_exponential {a c r R D : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hca : c ≤ a / 2) (hr : 0 ≤ r) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (h : r ≤ 1 + R + D) :
    weight c r ≤ (6 / (a / 2) ^ 3 * Real.exp (a + c)) * weight c R * Real.exp (a * D) := by
  have hpoly : (1 + r) ^ 3 ≤ ((2 + D) * (1 + R)) ^ 3 := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith only [h, hR, mul_nonneg hD hR]
  have hpow : (2 + D) ^ 3 ≤ 6 / (a / 2) ^ 3 * Real.exp ((a / 2) * (2 + D)) := by
    have hp := Real.pow_div_factorial_le_exp ((a / 2) * (2 + D)) (by positivity) 3
    norm_num [mul_pow] at hp
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos (half_pos ha) _)).2
    nlinarith only [hp]
  have hexp : Real.exp (c * r) ≤ Real.exp (c * (1 + R + D)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hc)
  unfold weight
  calc
    _ ≤ ((2 + D) * (1 + R)) ^ 3 * Real.exp (c * (1 + R + D)) :=
      mul_le_mul hpoly hexp (Real.exp_nonneg _) (by positivity)
    _ ≤ (6 / (a / 2) ^ 3 * Real.exp ((a / 2) * (2 + D))) * (1 + R) ^ 3 *
        Real.exp (c * (1 + R + D)) := by
      rw [mul_pow]
      gcongr
    _ = (6 / (a / 2) ^ 3 * (1 + R) ^ 3) *
        Real.exp ((a / 2) * (2 + D) + c * (1 + R + D)) := by
      rw [Real.exp_add]
      ring
    _ ≤ (6 / (a / 2) ^ 3 * (1 + R) ^ 3) * Real.exp (a + c + c * R + a * D) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith only [mul_nonneg (sub_nonneg.mpr hca) hD]
    _ = _ := by simp only [Real.exp_add]; ring

private theorem weighted_row {a c b : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hca : c ≤ a / 2)
    (g : StepGrid) (hg : g.IsLawful) {P : Lattice → Lattice → ℝ}
    (hP : ∀ x, Summable (fun Y => Real.exp (a * (g.centreDist x Y / g.side)) * |P x Y|) ∧
      (∑' Y, Real.exp (a * (g.centreDist x Y / g.side)) * |P x Y|) ≤ b) (x z : Lattice) :
    let H := 6 / (a / 2) ^ 3 * Real.exp (a + c)
    Summable (fun Y => weight c (euclNorm (Y - g.index z)) * |P x Y|) ∧
      (∑' Y, weight c (euclNorm (Y - g.index z)) * |P x Y|) ≤
        H * b * weight c (euclNorm (x - z)) := by
  intro H
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hL : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  let W := weight c (euclNorm (x - z))
  have hW : 0 ≤ W := weight_nonneg _ (euclNorm_nonneg _)
  have hle (Y : Lattice) : weight c (euclNorm (Y - g.index z)) * |P x Y| ≤
      (H * W) * (Real.exp (a * (g.centreDist x Y / g.side)) * |P x Y|) := by
    have hD : 0 ≤ g.centreDist x Y / g.side := by unfold StepGrid.centreDist; positivity
    have hx := div_le_self (euclNorm_nonneg (x - z)) hL
    have hr := (ancestor_distance g hg x z Y).trans (by linarith only [hx] :
      1 + euclNorm (x - z) / g.side + g.centreDist x Y / g.side ≤
        1 + euclNorm (x - z) + g.centreDist x Y / g.side)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (weight_exponential ha hc hca (euclNorm_nonneg _) (euclNorm_nonneg _) hD hr)
      (abs_nonneg _)
  have hs := (hP x).1.mul_left (H * W)
  have ht := hs.of_nonneg_of_le
    (fun Y => mul_nonneg (weight_nonneg _ (euclNorm_nonneg _)) (abs_nonneg _)) hle
  refine ⟨ht, (ht.tsum_le_tsum hle hs).trans ?_⟩
  rw [tsum_mul_left]
  calc
    _ ≤ (H * W) * b := mul_le_mul_of_nonneg_left (hP x).2 (mul_nonneg hH hW)
    _ = _ := by ring

private def push (P : Lattice → Lattice → ℝ) (f : Lattice → ℝ) (Y : Lattice) : ℝ :=
  ∑' x, f x * P x Y

private def coordAt (z : Lattice) (ν : Fin 2) (y : Lattice) : ℝ := (y ν : ℝ) - z ν

private def Moments (z : Lattice) (f : Lattice → ℝ) (v : Fin 2 → ℝ) : Prop :=
  HasSum f 0 ∧ ∀ ν, HasSum (fun y => f y * coordAt z ν y) (v ν)

private theorem moments_sub {z : Lattice} {f q : Lattice → ℝ} {u v : Fin 2 → ℝ}
    (hf : Moments z f u) (hq : Moments z q v) :
    Moments z (fun y => f y - q y) (fun ν => u ν - v ν) := by
  exact ⟨by simpa only [sub_self] using hf.1.sub hq.1, fun ν => by
    simpa only [sub_mul] using (hf.2 ν).sub (hq.2 ν)⟩

private theorem moments_scale {z : Lattice} {f : Lattice → ℝ} {v : Fin 2 → ℝ}
    (a : ℝ) (hf : Moments z f v) : Moments z (fun y => a * f y) (fun ν => a * v ν) := by
  exact ⟨by simpa only [mul_zero] using hf.1.mul_left a, fun ν => by
    simpa only [mul_assoc] using (hf.2 ν).mul_left a⟩

private theorem ordinary_centre (φ : ℝ → ℝ) (L : ℕ) (Y : Lattice) (ν : Fin 2) :
    (ordinaryGrid φ L).centre Y ν = ((L : ℝ) - 1) / 2 + (L : ℝ) * (Y ν : ℝ) := by
  fin_cases ν <;> simp [StepGrid.centre, StepGrid.twiceCentre, ordinaryGrid,
    StepGrid.mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem ordinary_coord_row {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L)
    {P : Lattice → Lattice → ℝ} (h₀ : ∀ x, HasSum (P x) 1)
    (h₁ : ∀ x ν, HasSum (fun Y => P x Y * (ordinaryGrid φ L).centre Y ν) (x ν))
    (x Z : Lattice) (ν : Fin 2) :
    HasSum (fun Y => P x Y * coordAt Z ν Y)
      (((x ν : ℝ) - (ordinaryGrid φ L).centre Z ν) / L) := by
  let g := ordinaryGrid φ L
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have h := ((h₁ x ν).sub ((h₀ x).mul_right (g.centre Z ν))).mul_right (L : ℝ)⁻¹
  simp only [one_mul, ← div_eq_mul_inv] at h
  convert h using 1
  funext Y
  simp only [g, ordinary_centre, coordAt]
  field_simp; ring

private theorem pred_diff_moments {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L)
    {P : Lattice → Lattice → ℝ} (h₀ : ∀ x, HasSum (P x) 1)
    (h₁ : ∀ x ν, HasSum (fun Y => P x Y * (ordinaryGrid φ L).centre Y ν) (x ν))
    (x Z : Lattice) (μ : Fin 2) :
    Moments Z (fun Y => latticeDiff [μ] (fun w => P w Y) x)
      (fun ν => (unitStep μ ν : ℝ) / L) := by
  constructor
  · simpa only [latticeDiff, sub_self] using (h₀ (x + unitStep μ)).sub (h₀ x)
  · intro ν
    have he : (((x + unitStep μ) ν : ℝ) - (ordinaryGrid φ L).centre Z ν) / L -
        (((x ν : ℝ) - (ordinaryGrid φ L).centre Z ν) / L) = (unitStep μ ν : ℝ) / L := by
      simp only [Pi.add_apply, Int.cast_add]
      ring
    simpa only [latticeDiff, sub_mul, he] using
      (ordinary_coord_row hL h₀ h₁ (x + unitStep μ) Z ν).sub
        (ordinary_coord_row hL h₀ h₁ x Z ν)

private def reference (z : Lattice) (μ : Fin 2) (Y : Lattice) : ℝ :=
  kerOne (z + unitStep μ) Y - kerOne z Y

private theorem unit_norm (μ : Fin 2) : euclNorm (unitStep μ) = 1 := by
  fin_cases μ <;> norm_num [euclNorm, unitStep, Pi.single_apply]

private theorem zero_norm : euclNorm (0 : Lattice) = 0 := by
  norm_num [euclNorm, Pi.zero_apply]

private theorem star_delta (c : ℝ) (z u : Lattice) :
    StarLe c z (kerOne u) (weight c (euclNorm (u - z))) := by
  classical
  intro S
  change ∑ y ∈ S, weight c (euclNorm (y - z)) * |kerOne u y| ≤ _
  simp only [kerOne, apply_ite abs, abs_one, abs_zero, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs
  · exact le_rfl
  · exact weight_nonneg _ (euclNorm_nonneg _)

private theorem star_reference (c : ℝ) (z : Lattice) (μ : Fin 2) :
    StarLe c z (reference z μ) (weight c 1 + 1) := by
  change StarLe c z (fun Y => kerOne (z + unitStep μ) Y - kerOne z Y) _
  simpa only [add_sub_cancel_left, unit_norm, sub_self, zero_norm, weight,
    mul_zero, Real.exp_zero, add_zero, one_pow, mul_one]
    using star_sub (star_delta c z (z + unitStep μ)) (star_delta c z z)

private theorem reference_moments (z : Lattice) (μ : Fin 2) :
    Moments z (reference z μ) (fun ν => (unitStep μ ν : ℝ)) := by
  classical
  constructor
  · have h (u : Lattice) : HasSum (kerOne u) 1 := by
      convert hasSum_ite_eq' u (1 : ℝ) using 1
      funext Y
      by_cases hy : u = Y <;> simp [kerOne, hy]
    change HasSum (fun Y => kerOne (z + unitStep μ) Y - kerOne z Y) 0
    simpa only [sub_self] using (h (z + unitStep μ)).sub (h z)
  · intro ν
    have h (u : Lattice) : HasSum (fun Y => kerOne u Y * coordAt z ν Y) (coordAt z ν u) := by
      convert hasSum_ite_eq' u (coordAt z ν u) using 1
      funext Y
      by_cases hy : u = Y <;> simp [kerOne, hy]
    have he : coordAt z ν (z + unitStep μ) - coordAt z ν z = (unitStep μ ν : ℝ) := by
      simp only [coordAt, Pi.add_apply, Int.cast_add]
      ring
    simpa only [reference, sub_mul, he] using (h (z + unitStep μ)).sub (h z)

private theorem push_reference_hasSum (P : Lattice → Lattice → ℝ) (z : Lattice) (μ : Fin 2)
    (Y : Lattice) : HasSum (fun x => reference z μ x * P x Y)
      (latticeDiff [μ] (fun x => P x Y) z) := by
  classical
  have h (u : Lattice) : HasSum (fun x => kerOne u x * P x Y) (P u Y) := by
    convert hasSum_ite_eq' u (P u Y) using 1
    funext x
    by_cases hx : u = x <;> simp [kerOne, hx]
  simpa only [reference, sub_mul, latticeDiff] using (h (z + unitStep μ)).sub (h z)

private theorem star_add {c b d : ℝ} {z : Lattice} {f q : Lattice → ℝ}
    (hf : StarLe c z f b) (hq : StarLe c z q d) :
    StarLe c z (fun y => f y + q y) (b + d) := by
  have hn : StarLe c z (fun y => -q y) d := fun S => by simpa only [abs_neg] using hq S
  simpa only [sub_neg_eq_add] using star_sub hf hn

private theorem star_scale {c b a : ℝ} {z : Lattice} {f : Lattice → ℝ}
    (ha : 0 ≤ a) (hf : StarLe c z f b) : StarLe c z (fun y => a * f y) (a * b) := by
  intro S
  change ∑ y ∈ S, weight c (euclNorm (y - z)) * |a * f y| ≤ a * b
  simp_rw [abs_mul, abs_of_nonneg ha, mul_left_comm _ a, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hf S) ha

private def scaledGrad (g : ℕ → StepGrid) (C : ℕ → Lattice → Lattice → ℝ)
    (L : ℝ) (i m : ℕ) (x : Lattice) (μ : Fin 2) (Y : Lattice) : ℝ :=
  L ^ m * latticeDiff [μ] (fun y => predChain g C i m y Y) x

private def remainder (g : ℕ → StepGrid) (C : ℕ → Lattice → Lattice → ℝ)
    (L : ℝ) (i m : ℕ) (x : Lattice) (μ : Fin 2) (Y : Lattice) : ℝ :=
  scaledGrad g C L i m x μ Y - reference (ancestor g i x m) μ Y

private def defect (g : StepGrid) (P : Lattice → Lattice → ℝ)
    (z : Lattice) (μ : Fin 2) (Y : Lattice) : ℝ :=
  (g.side : ℝ) * push P (reference z μ) Y - reference (g.index z) μ Y

private theorem chain_abs {g : ℕ → StepGrid} {C : ℕ → Lattice → Lattice → ℝ}
    (hP : ∀ k, ObsFold.AbsBound ((g k).pred (C k))) (i m : ℕ) :
    ObsFold.AbsBound (predChain g C i m) := by
  induction m with
  | zero => exact ObsFold.absBound_one
  | succ m ih => exact (ih.mul (hP (i + m))).2

private theorem remainder_step {g : ℕ → StepGrid} {C : ℕ → Lattice → Lattice → ℝ}
    {L : ℝ} (hg : ∀ k, ((g k).side : ℝ) = L)
    (hP : ∀ k, ObsFold.AbsBound ((g k).pred (C k)))
    (i m : ℕ) (x : Lattice) (μ : Fin 2) (Y : Lattice) :
    let z := ancestor g i x m
    let P := (g (i + m)).pred (C (i + m))
    remainder g C L i (m + 1) x μ Y =
      L * push P (remainder g C L i m x μ) Y + defect (g (i + m)) P z μ Y := by
  intro z P
  have hp (u : Lattice) : Summable (fun w => predChain g C i m u w * P w Y) :=
    (((chain_abs hP i m).mul (hP (i + m))).1 u Y).of_norm
  have hd : Summable (fun w => latticeDiff [μ] (fun u => predChain g C i m u w) x *
      P w Y) := by
    simpa only [latticeDiff, sub_mul] using (hp (x + unitStep μ)).sub (hp x)
  have hscaled : scaledGrad g C L i (m + 1) x μ Y =
      L * push P (scaledGrad g C L i m x μ) Y := by
    simp only [scaledGrad, latticeDiff, predChain, kerMul, push, mul_assoc, sub_mul]
    rw [tsum_mul_left, (hp (x + unitStep μ)).tsum_sub (hp x), pow_succ]
    ring
  have hp' : Summable (fun w => scaledGrad g C L i m x μ w * P w Y) := by
    simpa only [scaledGrad, mul_assoc] using hd.mul_left (L ^ m)
  have hsub : push P (remainder g C L i m x μ) Y =
      push P (scaledGrad g C L i m x μ) Y - push P (reference z μ) Y := by
    simp only [push, remainder, sub_mul]
    exact hp'.tsum_sub (push_reference_hasSum P z μ Y).summable
  change scaledGrad g C L i (m + 1) x μ Y - reference ((g (i + m)).index z) μ Y =
    L * push P (remainder g C L i m x μ) Y +
      (((g (i + m)).side : ℝ) * push P (reference z μ) Y - reference ((g (i + m)).index z) μ Y)
  rw [hscaled, hsub, hg]
  ring

private theorem defect_control {a c b : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hca : c ≤ a / 2)
    {φ : ℝ → ℝ} {L : ℕ} (hg : (ordinaryGrid φ L).IsLawful)
    {P : Lattice → Lattice → ℝ} (h₀ : ∀ x, HasSum (P x) 1)
    (h₁ : ∀ x ν, HasSum (fun Y => P x Y * (ordinaryGrid φ L).centre Y ν) (x ν))
    (z : Lattice) (μ : Fin 2)
    (hP : ∀ x, Summable (fun Y => Real.exp (a * ((ordinaryGrid φ L).centreDist x Y / L)) *
        |latticeDiff [μ] (fun y => P y Y) x|) ∧
      (∑' Y, Real.exp (a * ((ordinaryGrid φ L).centreDist x Y / L)) *
        |latticeDiff [μ] (fun y => P y Y) x|) ≤ b / L) :
    let H := 6 / (a / 2) ^ 3 * Real.exp (a + c)
    let g := ordinaryGrid φ L
    StarLe c (g.index z) (defect g P z μ) (H * b + (weight c 1 + 1)) ∧
      Moments (g.index z) (defect g P z μ) (fun _ => 0) := by
  intro H g
  let D (Y : Lattice) := latticeDiff [μ] (fun x => P x Y) z
  have hL : 0 < L := hg.side_pos
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hp (Y : Lattice) : push P (reference z μ) Y = D Y :=
    (push_reference_hasSum P z μ Y).tsum_eq
  have hdef : defect g P z μ = fun Y => (L : ℝ) * D Y - reference (g.index z) μ Y := by
    funext Y
    unfold defect
    rw [hp]
    rfl
  have hm := pred_diff_moments hL h₀ h₁ z (g.index z) μ
  obtain ⟨hs, hb⟩ := weighted_row ha hc hca g hg
    (P := fun x Y => latticeDiff [μ] (fun y => P y Y) x) hP z z
  have hstar : StarLe c (g.index z) D (H * b / L) := by
    intro S
    refine (hs.sum_le_tsum S (fun Y _ =>
      mul_nonneg (weight_nonneg _ (euclNorm_nonneg _)) (abs_nonneg _))).trans ?_
    simpa only [sub_self, zero_norm, weight, add_zero, mul_zero, Real.exp_zero, one_pow,
      mul_one, mul_div_assoc] using hb
  have hbound : (L : ℝ) * (H * b / L) = H * b := by field_simp
  have hmoment (ν : Fin 2) : (L : ℝ) * ((unitStep μ ν : ℝ) / L) - (unitStep μ ν : ℝ) = 0 := by
    field_simp; ring
  exact ⟨by simpa only [hdef, hbound] using
      star_sub (star_scale hL'.le hstar) (star_reference c (g.index z) μ),
    by simpa only [hdef, hmoment] using
      moments_sub (moments_scale (L : ℝ) hm) (reference_moments (g.index z) μ)⟩

private theorem remainder_bounds {g : ℕ → StepGrid} {C : ℕ → Lattice → Lattice → ℝ}
    {L c R T E : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (hg : ∀ k, ((g k).side : ℝ) = L)
    (hP : ∀ k, ObsFold.AbsBound ((g k).pred (C k)))
    (hcancel : ∀ j z f, StarLe c z f R → Moments z f (fun _ => 0) →
      StarLe c ((g j).index z) (push ((g j).pred (C j)) f) T ∧
        Moments ((g j).index z) (push ((g j).pred (C j)) f) (fun _ => 0))
    (hdef : ∀ j z μ, StarLe c ((g j).index z) (defect (g j) ((g j).pred (C j)) z μ) E ∧
      Moments ((g j).index z) (defect (g j) ((g j).pred (C j)) z μ) (fun _ => 0))
    (hcontract : L * T + E ≤ R) (i m : ℕ) (x : Lattice) (μ : Fin 2) :
    StarLe c (ancestor g i x m) (remainder g C L i m x μ) R ∧
      Moments (ancestor g i x m) (remainder g C L i m x μ) (fun _ => 0) := by
  induction m with
  | zero =>
    have hzero : remainder g C L i 0 x μ = fun _ => 0 := by
      funext Y
      simp only [remainder, scaledGrad, pow_zero, one_mul, latticeDiff, predChain, ancestor,
        reference, sub_self]
    rw [hzero]
    exact ⟨fun S => by simpa only [abs_zero, mul_zero, Finset.sum_const_zero] using hR,
      by simp [Moments]⟩
  | succ m ih =>
    let z := ancestor g i x m
    obtain ⟨hs, hm⟩ := hcancel (i + m) z _ ih.1 ih.2
    obtain ⟨hd, hd'⟩ := hdef (i + m) z μ
    let P := (g (i + m)).pred (C (i + m))
    have he : remainder g C L i (m + 1) x μ = fun Y =>
        L * push P (remainder g C L i m x μ) Y + defect (g (i + m)) P z μ Y :=
      funext (remainder_step hg hP i m x μ)
    rw [he, ancestor]
    refine ⟨fun S => ((star_add (star_scale hL hs) hd) S).trans hcontract, ?_⟩
    have hadd := moments_sub (moments_scale L hm) (moments_scale (-1) hd')
    simpa only [neg_one_mul, sub_neg_eq_add, mul_zero, sub_zero] using hadd

private theorem descale {g : ℕ → StepGrid} {C : ℕ → Lattice → Lattice → ℝ}
    {L c R : ℝ} (hL : 0 < L) (i m : ℕ) (x : Lattice) (μ : Fin 2)
    (hR : StarLe c (ancestor g i x m) (remainder g C L i m x μ) R) :
    StarLe c (ancestor g i x m)
      (fun Y => latticeDiff [μ] (fun y => predChain g C i m y Y) x)
      ((R + (weight c 1 + 1)) / L ^ m) := by
  have hs := star_add hR (star_reference c (ancestor g i x m) μ)
  simp only [remainder, sub_add_cancel] at hs
  have he (Y : Lattice) : (L ^ m)⁻¹ * scaledGrad g C L i m x μ Y =
      latticeDiff [μ] (fun y => predChain g C i m y Y) x := by
    rw [scaledGrad, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m hL.ne'), one_mul]
  simpa only [he, div_eq_inv_mul] using star_scale (inv_nonneg.mpr (pow_nonneg hL.le m)) hs

end
end LiftGradRows

open LiftGradRows in
theorem LiftGradRows.proof_of (hPred : Prediction.Stmt) (hCancel : LiftRowCancellation.Stmt) :
    LiftGradRows.Stmt := by
  intro A F
  obtain ⟨a, b, N, ha, hb, hPred⟩ := hPred A F
  obtain ⟨c₀, K, N', hc₀, hK, hCancel⟩ := hCancel A F
  obtain ⟨N'', hN''⟩ := exists_nat_ge (2 * K)
  let c := min (a / 2) c₀
  let H := 6 / (a / 2) ^ 3 * Real.exp (a + c)
  let E := H * b + (weight c 1 + 1)
  let R := 2 * E
  have hc : 0 < c := lt_min (half_pos ha) hc₀
  have ha' : c ≤ a / 2 := min_le_left _ _
  have hE : 0 < E := by
    have hH : 0 ≤ H := by dsimp [H]; positivity
    have hw := weight_nonneg c (by norm_num : (0 : ℝ) ≤ 1)
    dsimp only [E]
    positivity
  have hR : 0 < R := by dsimp only [R]; positivity
  refine ⟨c, R + (weight c 1 + 1), max N (max N' N''), hc,
    by linarith [weight_nonneg c (by norm_num : (0 : ℝ) ≤ 1)], ?_⟩
  intro φ L hφ hL hLarge
  dsimp only
  intro hg κ C hκ hC i m x μ
  let g := fun _ : ℕ => ordinaryGrid φ L
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hN : N ≤ L := (le_max_left _ _).trans hLarge
  have hN' : N' ≤ L := (le_max_left N' N'').trans ((le_max_right _ _).trans hLarge)
  have hTwo : 2 * K ≤ (L : ℝ) := hN''.trans
    (by exact_mod_cast (le_max_right N' N'').trans ((le_max_right _ _).trans hLarge))
  have hp (j : ℕ) := hPred (g j) hg hN (κ j) (C j) (hκ j) (hC.cov j)
  have habs (j : ℕ) : ObsFold.AbsBound ((g j).pred (C j)) := by
    have hnonneg (x Y : Lattice) : 0 ≤ (g j).centreDist x Y / (g j).side := by
      unfold StepGrid.centreDist
      positivity
    exact ObsFold.AbsBound.of_weighted ha.le hnonneg ((hp j).1 [] (by simp))
  have hcan (j : ℕ) (z : Lattice) (f : Lattice → ℝ) (hf : StarLe c z f R)
      (hm : Moments z f (fun _ => 0)) :
      StarLe c ((g j).index z) (push ((g j).pred (C j)) f) (K * R / (L : ℝ) ^ 2) ∧
        Moments ((g j).index z) (push ((g j).pred (C j)) f) (fun _ => 0) := by
    exact hCancel c hc (min_le_right _ _) φ L hφ hL hN' hg (κ j) (C j)
      (hκ j) (hC.cov j) z f R hf hm.1 hm.2
  have hdef (j : ℕ) (z : Lattice) (μ : Fin 2) :
      StarLe c ((g j).index z) (defect (g j) ((g j).pred (C j)) z μ) E ∧
        Moments ((g j).index z) (defect (g j) ((g j).pred (C j)) z μ) (fun _ => 0) := by
    refine defect_control ha hc.le ha' hg.lawful (hp j).2.1 (hp j).2.2 z μ ?_
    intro x
    have hside : (ordinaryGrid φ L).side = L := rfl
    simpa only [g, hside, List.length_cons, List.length_nil, zero_add, pow_one,
      Real.norm_eq_abs] using ((hp j).1 [μ] (by simp)).1 x
  have hcontract : (L : ℝ) * (K * R / (L : ℝ) ^ 2) + E ≤ R := by
    have hsmall : K * R / (L : ℝ) ≤ R / 2 := (div_le_iff₀ hL').2 (calc
      _ ≤ ((L : ℝ) / 2) * R := mul_le_mul_of_nonneg_right (by linarith) hR.le
      _ = _ := by ring)
    calc
      _ = K * R / (L : ℝ) + E := by field_simp
      _ ≤ R / 2 + E := add_le_add hsmall le_rfl
      _ = R := by dsimp only [R]; ring
  exact descale hL' i m x μ
    (remainder_bounds hL'.le hR.le (fun _ => rfl) habs hcan hdef hcontract i m x μ).1

end SigmaModel
