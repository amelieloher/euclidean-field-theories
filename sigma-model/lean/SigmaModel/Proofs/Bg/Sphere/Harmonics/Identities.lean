module

public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Algebra
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Eigenvalue
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Flow

/-!
# HarmonicIdentities

The homogeneous polynomial in L7680, its eigenvalue in L3377–L3381,
and the energy from its constant unit norm as used in L7748.
-/

public section

namespace SigmaModel.Bg

open MeasureTheory Harmonics

private theorem harmonic_energy {n l : ℕ} (P : SpinTensor n l →L[ℝ] SpinTensor n l) (c : ℝ)
    (h : IsSpinHarmonic P c) (q : Sph n) :
    (∑ a : RotPlane n, ‖fderiv ℝ (spinHarmonic P c) (q : Amb n) (planeGenerator a q)‖ ^ 2) =
      (l : ℝ) * ((l : ℝ) + n - 2) := by
  let H := spinHarmonic P c
  have he := congrArg (fun v => inner ℝ v (H q)) (harmonic_eigen P c h q)
  have ht (a : RotPlane n) :
      inner ℝ (rotateDeriv (planeGenerator a) (rotateDeriv (planeGenerator a) H) q) (H q) =
        -‖rotateDeriv (planeGenerator a) H q‖ ^ 2 :=
    inner_rotateDeriv_twice (planeGenerator a) (plane_skew a) (harmonic_smooth P c) h.2.2 q
  have hn : ‖H q‖ = 1 := h.2.2 q
  change inner ℝ (∑ a : RotPlane n, rotateDeriv (planeGenerator a)
    (rotateDeriv (planeGenerator a) H) q) (H q) =
      inner ℝ (-((l : ℝ) * ((l : ℝ) + n - 2)) • H q) (H q) at he
  rw [sum_inner] at he
  simp only [ht, Finset.sum_neg_distrib, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hn, one_pow, mul_one] at he
  exact neg_injective he

private theorem harmonic_mean_zero {n l : ℕ} (hn : 2 ≤ n)
    (P : SpinTensor n l →L[ℝ] SpinTensor n l) (c : ℝ) (h : IsSpinHarmonic P c)
    (hl : 0 < l) : (∫ q : Sph n, spinHarmonic P c q ∂sphUnif n) = 0 := by
  let H := spinHarmonic P c
  let ev : ℝ := (l : ℝ) * ((l : ℝ) + n - 2)
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  have : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hi (a : RotPlane n) :
      Integrable (fun q : Sph n => rotateDeriv (planeGenerator a)
        (rotateDeriv (planeGenerator a) H) q) (sphUnif n) :=
    ((rotateDeriv_smooth _ (rotateDeriv_smooth _ (harmonic_smooth P c))).continuous.comp
      continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (q : Sph n) : (∑ a : RotPlane n, rotateDeriv (planeGenerator a)
      (rotateDeriv (planeGenerator a) H) q) = -ev • H q := harmonic_eigen P c h q
  have he' : (∫ q : Sph n, ∑ a : RotPlane n, rotateDeriv (planeGenerator a)
      (rotateDeriv (planeGenerator a) H) q ∂sphUnif n) =
      ∫ q : Sph n, -ev • H q ∂sphUnif n :=
    integral_congr_ae (Filter.Eventually.of_forall he)
  rw [integral_finsetSum _ (fun a _ => hi a), integral_smul] at he'
  have hz (a : RotPlane n) : (∫ q : Sph n, rotateDeriv (planeGenerator a)
      (rotateDeriv (planeGenerator a) H) q ∂sphUnif n) = 0 :=
    integral_rotateDeriv (planeGenerator a) (plane_skew a)
      (rotateDeriv_smooth (planeGenerator a) (harmonic_smooth P c))
  simp only [hz, Finset.sum_const_zero] at he'
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hev : ev ≠ 0 := ne_of_gt (mul_pos hl' (by linarith))
  exact (smul_eq_zero.mp he'.symm).resolve_left (neg_ne_zero.mpr hev)

theorem HarmonicIdentities.proof : HarmonicIdentities.Stmt := by
  intro n l hn P c h
  refine ⟨(harmonic_smooth P c).of_le le_top, harmonic_smul P c, harmonic_rotate P c h,
    fun q => ⟨harmonic_eigen P c h q, harmonic_energy P c h q⟩, harmonic_mean_zero hn P c h⟩

end SigmaModel.Bg
