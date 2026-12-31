module

public import Phi44.Defs.S12.Tuned
import Phi44.Proofs.S12.Step.Duality
import Phi44.Proofs.S12.Step.PairingLinear
import Phi44.Proofs.S12.Exist.Sobolev
import Phi44.Proofs.S1314.TwoGrad.WeakDomain

/-!
# Real tests in the zero sector

The comparison in Lemma 14.4 uses real tests. Splitting a complex
test into its real and imaginary parts bounds a complex error in the
zero sector by twice the bound for a real test.
-/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Phi44.Proofs.Ratio

open S12Step S12Exist

private theorem conjugate_mem_sector_zero {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {f : TorusField N → ℂ} (hf : f ∈ sectorPerp μ (0 : TorusSite N)) :
    (fun φ => conj (f φ)) ∈ sectorPerp μ (0 : TorusSite N) := by
  obtain ⟨hw, hF, hs, hperp⟩ := hf
  have hh (φ : TorusField N) : conj (wave (0 : TorusSite N) φ) = wave 0 φ := by
    simp only [wave, TwoGrad.waveCoeff_zero_eq, map_sum, map_mul, map_inv₀, map_pow,
      Complex.conj_natCast, Complex.conj_ofReal]
  refine ⟨hw, hF.star, ?_, ?_⟩
  · intro a
    have hz : wavePhase (0 : TorusSite N) a = 0 := by simp [wavePhase]
    filter_upwards [hs a] with φ hφ
    have h' : f (torusShiftField a φ) = f φ := by
      simpa only [hz, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] using hφ
    simp only [h', hz, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  · have he : l2Inner μ (wave 0) (fun φ => conj (f φ)) = conj (l2Inner μ (wave 0) f) := by
      simp only [l2Inner, ← integral_conj, map_mul, hh]
    rw [he, hperp, map_zero]

private theorem norm_sq_le_of_norm_le {ι : Type*} {μ : Measure (ι → ℝ)}
    {u v : (ι → ℝ) → ℂ} (h : ∀ φ, ‖u φ‖ ≤ ‖v φ‖) : sqNorm μ u ≤ sqNorm μ v := by
  apply lintegral_mono
  intro φ
  change ‖u φ‖ₑ ^ 2 ≤ ‖v φ‖ₑ ^ 2
  rw [← ofReal_norm, ← ofReal_norm]
  exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (h φ)) _

private theorem norm_pairing_add_left {ι : Type*} {μ : Measure (ι → ℝ)}
    {u v f : (ι → ℝ) → ℂ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (hf : MemLp f 2 μ) :
    ‖l2Inner μ (fun φ => u φ + Complex.I * v φ) f‖ ≤ ‖l2Inner μ u f‖ + ‖l2Inner μ v f‖ := by
  have hIv : MemLp (Complex.I • v) 2 μ := hv.const_smul _
  change ‖l2Inner μ (u + Complex.I • v) f‖ ≤ _
  rw [l2Inner_toLp (hu.add hIv) hf, l2Inner_toLp hu hf, l2Inner_toLp hv hf,
    MemLp.toLp_add hu hIv, MemLp.toLp_const_smul, inner_add_left, inner_smul_left]
  exact (norm_add_le ..).trans_eq (by rw [norm_mul, Complex.norm_conj, Complex.norm_I, one_mul])

/-- A bound for the real unit ball controls the norm in the complex zero sector. -/
public theorem norm_le_of_real_tests {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {f : TorusField N → ℂ} {B : ℝ} (hf : f ∈ sectorPerp μ (0 : TorusSite N)) (hB : 0 ≤ B)
    (h : ∀ z ∈ sectorPerp μ (0 : TorusSite N), (∀ φ, (z φ).im = 0) → sqNorm μ z ≤ 1 →
      ‖l2Inner μ z f‖ ≤ B) :
    Real.sqrt (sqNorm μ f).toReal ≤ 2 * B := by
  refine norm_le_of_sector_tests hf (by positivity) fun z hz hzn => ?_
  let u (φ : TorusField N) : ℂ := (z φ).re
  let v (φ : TorusField N) : ℂ := (z φ).im
  have hzc := conjugate_mem_sector_zero hz
  have hu : u ∈ sectorPerp μ (0 : TorusSite N) := by
    have he : (fun φ => (1 / 2 : ℂ) * z φ + (1 / 2 : ℂ) * conj (z φ)) = u := by
      funext φ
      apply Complex.ext
      · simp [u, Complex.mul_re]
        ring
      · simp [u, Complex.mul_im]
    exact he ▸ sectorPerp_lincomb hz hzc _ _
  have hv : v ∈ sectorPerp μ (0 : TorusSite N) := by
    have he : (fun φ => (-(Complex.I / 2)) * z φ + (Complex.I / 2) * conj (z φ)) = v := by
      funext φ
      apply Complex.ext
      · simp [v, Complex.mul_re]
        ring
      · simp [v, Complex.mul_im]
    exact he ▸ sectorPerp_lincomb hz hzc _ _
  have hun : sqNorm μ u ≤ 1 := (norm_sq_le_of_norm_le (v := z) fun φ => by
    dsimp only [u]
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _).trans hzn
  have hvn : sqNorm μ v ≤ 1 := (norm_sq_le_of_norm_le (v := z) fun φ => by
    dsimp only [v]
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Complex.abs_im_le_norm _).trans hzn
  have he : z = fun φ => u φ + Complex.I * v φ := by
    funext φ
    apply Complex.ext <;> simp [u, v, Complex.mul_re, Complex.mul_im]
  have hu' := h u hu (fun _ => Complex.ofReal_im _) hun
  have hv' := h v hv (fun _ => Complex.ofReal_im _) hvn
  calc
    ‖l2Inner μ z f‖ ≤ ‖l2Inner μ u f‖ + ‖l2Inner μ v f‖ :=
      (congrArg (fun z => ‖l2Inner μ z f‖) he).le.trans (norm_pairing_add_left hu.2.1 hv.2.1 hf.2.1)
    _ ≤ 2 * B := by linarith only [hu', hv']

end Phi44.Proofs.Ratio
