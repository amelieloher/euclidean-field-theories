module

public import SigmaModel.Defs.Stiff.Potential
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Globally smooth versions of the normalization and of the transport
For `FrameFieldDifference` (P2:L2684–2688). The normalization and the short transport are read
only near unit vectors and near nonantipodal pairs. Outside that region they are replaced by
smooth functions, so that the compact composition lemmas apply on balls. Also the rescaling
identity for mixed derivatives.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff

namespace SigmaModel.FrameFieldDifference

variable {n : ℕ}

/-- The normalization, switched off near the origin. -/
noncomputable def softHat (z : Amb n) : Amb n :=
  Real.smoothTransition (32 * ‖z‖ ^ 2 - 1) • hat z

theorem softHat_eq {z : Amb n} (hz : 1 / 4 ≤ ‖z‖) : softHat z = hat z := by
  have h := pow_le_pow_left₀ (by norm_num) hz 2
  rw [softHat, Real.smoothTransition.one_of_one_le (by nlinarith), one_smul]

theorem norm_softHat_le (z : Amb n) : ‖softHat z‖ ≤ 1 := by
  rw [softHat, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _), hat,
    norm_smul, norm_inv, norm_norm]
  have h := mul_le_mul (Real.smoothTransition.le_one (32 * ‖z‖ ^ 2 - 1))
    (inv_mul_le_one (a := ‖z‖)) (mul_nonneg (by positivity) (norm_nonneg _)) zero_le_one
  rwa [mul_one] at h

theorem softHat_contDiff {m : ℕ∞} : ContDiff ℝ m (softHat (n := n)) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z = 0
  · have h : softHat (n := n) =ᶠ[nhds z] fun _ => 0 := by
      have hc : ContinuousAt (fun y : Amb n => 32 * ‖y‖ ^ 2 - 1) z := by fun_prop
      have h0 : 32 * ‖z‖ ^ 2 - 1 < 0 := by simp [hz]
      filter_upwards [hc.eventually (gt_mem_nhds h0)] with y hy
      rw [softHat, Real.smoothTransition.zero_of_nonpos hy.le, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq h
  · have h1 : ContDiffAt ℝ m (hat (n := n)) z :=
      ((contDiffAt_id.norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id
    have h2 : ContDiffAt ℝ m (fun y : Amb n => Real.smoothTransition (32 * ‖y‖ ^ 2 - 1)) z :=
      Real.smoothTransition.contDiff.contDiffAt.comp z
        ((contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt).sub contDiffAt_const)
    exact h2.smul h1

/-- The denominator of the transport, bounded below everywhere. -/
noncomputable def softDen (s : ℝ) : ℝ := 1 + s * Real.smoothTransition (2 * s + 1)

theorem softDen_eq {s : ℝ} (hs : 0 ≤ s) : softDen s = 1 + s := by
  rw [softDen, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem softDen_pos (s : ℝ) : 0 < softDen s := by
  unfold softDen
  rcases le_total 0 s with hs | hs
  · have := mul_nonneg hs (Real.smoothTransition.nonneg (2 * s + 1))
    linarith
  rcases le_total s (-(1 / 2)) with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · have := mul_le_mul_of_nonpos_left (Real.smoothTransition.le_one (2 * s + 1)) hs
    linarith

/-- The short transport of `p.2.1` from `p.1` to `p.2.2`, smooth everywhere. -/
noncomputable def softTransport (p : Amb n × Amb n × Amb n) : Amb n :=
  p.2.1 - (inner ℝ p.2.2 p.2.1 * (softDen (inner ℝ p.1 p.2.2))⁻¹) • (p.1 + p.2.2)

theorem softTransport_eq {T v y : Amb n} (h : 0 ≤ inner ℝ T y) :
    softTransport (T, v, y) = transport T y v := by
  simp only [softTransport, transport, softDen_eq h, div_eq_mul_inv]

theorem softTransport_contDiff {m : ℕ∞} : ContDiff ℝ m (softTransport (n := n)) := by
  have hy : ContDiff ℝ m (fun p : Amb n × Amb n × Amb n => p.2.2) := contDiff_snd.snd
  have hv : ContDiff ℝ m (fun p : Amb n × Amb n × Amb n => p.2.1) := contDiff_snd.fst
  have hi : ContDiff ℝ m (fun p : Amb n × Amb n × Amb n => inner ℝ p.1 p.2.2) :=
    contDiff_fst.inner ℝ hy
  have hd : ContDiff ℝ m (fun p : Amb n × Amb n × Amb n => softDen (inner ℝ p.1 p.2.2)) :=
    contDiff_const.add (hi.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul hi).add contDiff_const)))
  exact hv.sub (((hy.inner ℝ hv).mul (hd.inv fun p => (softDen_pos _).ne')).smul
    (contDiff_fst.add hy))

/-- Mixed derivatives along rescaled directions are mixed derivatives of the restriction to the
affine parameter space. -/
theorem iteratedFDeriv_rescaled {W F : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {f : W → F} (hf : ContDiff ℝ m f) (w : W)
    (L : (Fin m → ℝ) →L[ℝ] W) (e : Fin m → W) (c : Fin m → ℝ)
    (hL : ∀ j, L (Pi.single j 1) = c j • e j) :
    iteratedFDeriv ℝ m (fun t => f (w + L t)) 0 (fun j => Pi.single j 1) =
      (∏ j, c j) • iteratedFDeriv ℝ m f w e := by
  have hg : ContDiff ℝ m (fun y => f (w + y)) := hf.comp (contDiff_const.add contDiff_id)
  have h := L.iteratedFDeriv_comp_right hg 0 (i := m) le_rfl
  rw [show (fun t => f (w + L t)) = (fun y => f (w + y)) ∘ L from rfl, h,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left,
    map_zero, add_zero]
  simp only [hL]
  exact ContinuousMultilinearMap.map_smul_univ _ _ _

end SigmaModel.FrameFieldDifference
