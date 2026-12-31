module

public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Affine second differences for IncrementHessian
Taylor expansion and polarization for P2:L2887–2889.
-/

public section

namespace SigmaModel.IncrementHessian

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restriction to an affine line evaluates the ambient derivative in its direction. -/
theorem iteratedDeriv_line {f : E → ℝ} {S : Set E} (hS : IsOpen S)
    {m : ℕ} (hf : ContDiffOn ℝ m f S) (p w : E) (t : ℝ) (ht : p + t • w ∈ S) :
    iteratedDeriv m (fun z : ℝ => f (p + z • w)) t =
      iteratedFDeriv ℝ m f (p + t • w) (fun _ => w) := by
  let g : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight w
  let S' := (fun z : E => p + z) ⁻¹' S
  have ho : IsOpen S' := hS.preimage (continuous_const.add continuous_id)
  have hot : IsOpen (g ⁻¹' S') := ho.preimage g.continuous
  have hm : g t ∈ S' := ht
  have hd : ContDiffOn ℝ m (fun z => f (p + z)) S' :=
    hf.comp ((contDiff_const.add contDiff_id).contDiffOn) (fun _ hz => hz)
  have H := g.iteratedFDerivWithin_comp_right hd ho.uniqueDiffOn hot.uniqueDiffOn hm
    (i := m) le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ hot hm, iteratedFDerivWithin_of_isOpen _ ho hm] at H
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ m ((fun z => f (p + z)) ∘ g) t (fun _ => 1) = _
  rw [H, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_comp_add_left]
  simp [g]

private theorem line_taylor {f : E → ℝ} {S : Set E} (hS : IsOpen S)
    (hf : ContDiffOn ℝ 3 f S) (p w : E) {v M : ℝ} (hv : 0 < v)
    (hmem : ∀ t ∈ Icc 0 v, p + t • w ∈ S)
    (hthird : ∀ t ∈ Icc 0 v,
      |iteratedFDeriv ℝ 3 f (p + t • w) (fun _ => w)| ≤ M) :
    |f (p + v • w) - (f p + v * fderiv ℝ f p w +
      v ^ 2 / 2 * iteratedFDeriv ℝ 2 f p (fun _ => w))| ≤ M * v ^ 3 / 2 := by
  let F := fun t : ℝ => f (p + t • w)
  have hF (t : ℝ) (ht : t ∈ Icc 0 v) : ContDiffAt ℝ 3 F t :=
    (hf.contDiffAt (hS.mem_nhds (hmem t ht))).comp t (by fun_prop)
  have hD (k : ℕ) (hk : k ≤ 3) (t : ℝ) (ht : t ∈ Icc 0 v) :
      iteratedDerivWithin k F (Icc 0 v) t = iteratedDeriv k F t :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hv)
      ((hF t ht).of_le (by exact_mod_cast hk)) ht
  have hb := taylor_mean_remainder_bound (n := 2) (C := M) hv.le
    (fun t ht => (hF t ht).contDiffWithinAt) ⟨hv.le, le_rfl⟩ (fun t ht => by
      rw [hD 3 le_rfl t ht, iteratedDeriv_line hS hf p w t (hmem t ht), Real.norm_eq_abs]
      exact hthird t ht)
  have h0 : (0 : ℝ) ∈ Icc 0 v := ⟨le_rfl, hv.le⟩
  rw [taylor_within_apply] at hb
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sub_zero] at hb
  rw [hD 0 (by decide) 0 h0, hD 1 (by decide) 0 h0, hD 2 (by decide) 0 h0,
    iteratedDeriv_line hS (hf.of_le (by decide : (1 : WithTop ℕ∞) ≤ 3)) p w 0
      (hmem 0 h0),
    iteratedDeriv_line hS (hf.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)) p w 0
      (hmem 0 h0)] at hb
  norm_num [F, iteratedFDeriv_one_apply, Real.norm_eq_abs,
    div_eq_mul_inv] at hb ⊢
  convert hb using 1
  ring_nf

/-- The forward mixed difference of a smooth function has a cubic Taylor error.
The directions may coincide. -/
theorem mixed_taylor [DecidableEq E] {f : E → ℝ} {S : Set E} (hS : IsOpen S)
    (hf : ContDiffOn ℝ 3 f S) (p w z : E) {v M : ℝ} (hv : 0 < v)
    (hmem : ∀ a ∈ ({w, z, w + z} : Finset E), ∀ t ∈ Icc 0 v, p + t • a ∈ S)
    (hthird : ∀ a ∈ ({w, z, w + z} : Finset E), ∀ t ∈ Icc 0 v,
      |iteratedFDeriv ℝ 3 f (p + t • a) (fun _ => a)| ≤ M) :
    |(f (p + v • (w + z)) - f (p + v • w) - f (p + v • z) + f p) -
      v ^ 2 * iteratedFDeriv ℝ 2 f p ![w, z]| ≤ 3 * M * v ^ 3 / 2 := by
  have hw : w ∈ ({w, z, w + z} : Finset E) := by simp
  have hz : z ∈ ({w, z, w + z} : Finset E) := by simp
  have hsum : w + z ∈ ({w, z, w + z} : Finset E) := by simp
  have hp : p ∈ S := by simpa using hmem w hw 0 ⟨le_rfl, hv.le⟩
  have hs := (hf.contDiffAt (hS.mem_nhds hp)).isSymmSndFDerivAt (by norm_num [minSmoothness])
  obtain ⟨h₁, h₂⟩ := abs_le.mp (line_taylor hS hf p w hv (hmem w hw) (hthird w hw))
  obtain ⟨h₃, h₄⟩ := abs_le.mp (line_taylor hS hf p z hv (hmem z hz) (hthird z hz))
  obtain ⟨h₅, h₆⟩ := abs_le.mp
    (line_taylor hS hf p (w + z) hv (hmem _ hsum) (hthird _ hsum))
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ContinuousLinearMap.map_add, add_apply, hs.eq z w] at *
  apply abs_le.mpr
  constructor <;> linarith only [h₁, h₂, h₃, h₄, h₅, h₆]
