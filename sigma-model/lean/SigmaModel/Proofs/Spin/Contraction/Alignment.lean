module

public import SigmaModel.Statements.Spin.Contraction
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Existence
public import SigmaModel.Proofs.Bg.Sphere.HarmonicsZonal.Zonal
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The alignment coefficient for SpinCentredContraction

The stabilizer argument of L3383 and the alignment estimates of L3450–L3454.
-/

public section

namespace SigmaModel.SpinContraction

open Bg

private theorem harmonic_rotate_on_sphere {n l : ℕ} {P : Tensor n l →L[ℝ] Tensor n l}
    {c : ℝ} (hP : IsSpinHarmonic P c) (R : Amb n ≃ₗᵢ[ℝ] Amb n) (e : Sph n) :
    harmonic l (rotSpin R e) = tensorRot R (harmonic l e) := by
  rw [← (HarmonicDefs.proof n l P c hP).2 (rotSpin R e),
    ← (HarmonicDefs.proof n l P c hP).2 e]
  exact Harmonics.harmonic_rotate P c hP R e

/-- A symmetric traceless equivariant function of one spin has one alignment coefficient. -/
theorem alignment_coefficient {n l : ℕ} (hn : 2 ≤ n) (e : Sph n)
    (Q : Sph n → Tensor n l) (hQ : ∀ v, Q v ∈ symTraceless n l)
    (hrot : ∀ (R : Amb n ≃ₗᵢ[ℝ] Amb n) v,
      Q (rotSpin R v) = tensorRot R (Q v)) :
    ∀ v, Q v = inner ℝ (harmonic l e) (Q e) • harmonic l v := by
  obtain ⟨P, c, hP⟩ := Harmonics.proof n l hn
  have he : Q e = inner ℝ (harmonic l e) (Q e) • harmonic l e := by
    rw [← (HarmonicDefs.proof n l P c hP).2 e]
    exact HarmonicZonal.proof n l hn P c hP e (Q e)
      ((Harmonics.isSymmetricTraceless_iff_mem _).2 (hQ e)) (fun R hR => by
        have hv : rotSpin R e = e := Subtype.ext hR
        simpa only [hv] using (hrot R e).symm)
  intro v
  let R := Submodule.reflection (ℝ ∙ ((e : Amb n) - v))ᗮ
  have hRv : rotSpin R e = v :=
    Subtype.ext (Submodule.reflection_sub (by simp))
  calc
    Q v = tensorRot R (Q e) := hRv ▸ hrot R e
    _ = inner ℝ (harmonic l e) (Q e) • tensorRot R (harmonic l e) := by
      nth_rw 1 [he]
      ext i
      change (∑ j, (inner ℝ (harmonic l e) (Q e) * harmonic l (e : Amb n) j) *
        (∏ a, R (EuclideanSpace.single (j a) 1) (i a))) = _
      simp only [tensorRot, PiLp.smul_apply, smul_eq_mul,
        Finset.mul_sum, mul_assoc]
    _ = inner ℝ (harmonic l e) (Q e) • harmonic l v := by
      rw [← harmonic_rotate_on_sphere hP R e, hRv]

open MeasureTheory in
/-- Estimate the alignment coefficient by the moving-pole projection and the pole error. -/
theorem alignment_bound {X : Type*} [MeasurableSpace X] {n l : ℕ} (μ : Measure X)
    (e : Sph n) (q : X → Sph n) (f : X → Tensor n l) (hf : Integrable f μ)
    (H : X → ℝ) (hH : Integrable H μ)
    (hle : ∀ᵐ z ∂μ, |inner ℝ (f z) (harmonic l (q z : Amb n))| +
      ‖f z‖ * ‖harmonic l (e : Amb n) - harmonic l (q z : Amb n)‖ ≤ H z) :
    |inner ℝ (harmonic l (e : Amb n)) (∫ z, f z ∂μ)| ≤ ∫ z, H z ∂μ := by
  let v := harmonic l (e : Amb n)
  change |inner ℝ v (∫ z, f z ∂μ)| ≤ _
  rw [← integral_inner hf v]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae ?_ hH ?_)
  · have hi : Integrable (fun z => inner ℝ v (f z)) μ := hf.const_inner v
    simpa only [Real.norm_eq_abs] using hi.norm
  · filter_upwards [hle] with z hz
    let u := harmonic l (q z : Amb n)
    calc
      |inner ℝ v (f z)| = |inner ℝ (f z) u + inner ℝ (f z) (v - u)| := by
        rw [← inner_add_right, show u + (v - u) = v by abel, real_inner_comm]
      _ ≤ |inner ℝ (f z) u| + |inner ℝ (f z) (v - u)| := abs_add_le _ _
      _ ≤ |inner ℝ (f z) u| + ‖f z‖ * ‖v - u‖ :=
        add_le_add_right (abs_real_inner_le_norm _ _) _
      _ ≤ H z := hz

end SigmaModel.SpinContraction
