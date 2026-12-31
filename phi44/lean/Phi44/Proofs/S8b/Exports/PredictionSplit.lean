module

public import Phi44.Defs.S8b.Waves
import Phi44.Proofs.S8b.Exports.Wave

/-!
# Removing the linear jet in a wave sector

The translation character forces the linear jet to be a multiple of
the corresponding wave, as used in paper lines 2666 and 2673.
-/

namespace Phi44.Proofs

open scoped ContDiff

private noncomputable def exports_wave_linear {N : ℕ} [NeZero N] (j : TorusSite N) :
    TorusField N →L[ℝ] ℂ :=
  ∑ x, waveCoeff j x • Complex.ofRealCLM.comp (ContinuousLinearMap.proj x)

private theorem exports_wave_linear_apply {N : ℕ} [NeZero N] (j : TorusSite N) :
    (exports_wave_linear j : TorusField N → ℂ) = wave j := by
  funext φ
  simp only [exports_wave_linear, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, wave]

/-- Every linear functional in a wave's translation sector is a scalar
multiple of that wave. -/
private theorem exports_wave_sector_linear_jet {N : ℕ} [NeZero N] {j : TorusSite N}
    {F : TorusField N → ℂ} (hF : Differentiable ℝ F)
    (ht : ∀ a φ, F (fun x => φ (x + a)) = Complex.exp (-(wavePhase j a * Complex.I)) * F φ) :
    ∃ c : ℂ, fderiv ℝ F 0 = c • exports_wave_linear j := by
  let c : ℂ := (N : ℂ) ^ 2 * fderiv ℝ F 0 (Pi.single (0 : TorusSite N) 1)
  have he (y : TorusSite N) : fderiv ℝ F 0 (Pi.single y 1) = c * waveCoeff j y := by
    let L : TorusField N →L[ℝ] TorusField N :=
      ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (x + y)
    have hL (φ : TorusField N) : L φ = fun x => φ (x + y) := rfl
    have hu : L (Pi.single y 1) = Pi.single (0 : TorusSite N) 1 := by
      funext x
      have hxy : x + y = y ↔ x = 0 := by
        constructor
        · intro h
          exact add_right_cancel (h.trans (zero_add y).symm)
        · rintro rfl
          exact zero_add y
      simp only [hL, Pi.single_apply, hxy]
    have hcomp : F ∘ L = fun φ => Complex.exp (-(wavePhase j y * Complex.I)) * F φ :=
      funext (ht y)
    have hh := (hF (L 0)).hasFDerivAt.comp (0 : TorusField N) L.hasFDerivAt
    rw [hcomp] at hh
    have hh' := ((hF 0).hasFDerivAt.const_mul (Complex.exp (-(wavePhase j y * Complex.I)))).unique hh
    have he' := congrArg (fun D : TorusField N →L[ℝ] ℂ => D (Pi.single y 1)) hh'
    simp only [map_zero, ContinuousLinearMap.comp_apply, _root_.smul_apply, smul_eq_mul, hu] at he'
    have hunit : Complex.exp (wavePhase j y * Complex.I) *
        Complex.exp (-(wavePhase j y * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    calc
      _ = Complex.exp (wavePhase j y * Complex.I) *
          (Complex.exp (-(wavePhase j y * Complex.I)) * fderiv ℝ F 0 (Pi.single y 1)) := by
        rw [← mul_assoc, hunit, one_mul]
      _ = _ := by
        rw [he']
        unfold c waveCoeff
        field_simp [hN]
  refine ⟨c, ?_⟩
  apply ContinuousLinearMap.ext
  intro φ
  have hb : (∑ y : TorusSite N, φ y • Pi.single y (1 : ℝ)) = φ := by
    classical
    funext y
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  conv_lhs => rw [← hb]
  simp only [map_sum, map_smul, he, _root_.smul_apply, smul_eq_mul, exports_wave_linear_apply,
    wave, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [Complex.real_smul]; ring

private theorem exports_clm_iteratedFDeriv_ge_two {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X →L[ℝ] ℂ) (k : ℕ) (hk : 2 ≤ k) (x : X) :
    iteratedFDeriv ℝ k F x = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction j generalizing x with
  | zero =>
    change iteratedFDeriv ℝ 2 F x = 0
    ext v
    rw [iteratedFDeriv_two_apply]
    have he : fderiv ℝ F = fun _ => F := funext (fun _ => F.fderiv)
    rw [he, fderiv_const_apply, zero_apply, zero_apply, zero_apply]
  | succ j ih =>
    ext v
    change iteratedFDeriv ℝ ((2 + j) + 1) F x v = _
    rw [iteratedFDeriv_succ_apply_left]
    have he : iteratedFDeriv ℝ (2 + j) F = fun _ => 0 := funext ih
    rw [he, fderiv_const_apply, zero_apply, zero_apply, zero_apply]

/-- A wave-sector observable splits into its linear jet and a remainder
with zero first derivative at the origin and the same third derivative. -/
public theorem exports_split_odd_observable {N : ℕ} [NeZero N] {j : TorusSite N}
    {F : TorusField N → ℂ} {r K : ℝ} (hF : IsOddObservable j r 1 K F) :
    ∃ c : ℂ, ∃ U : TorusField N → ℂ,
      F = c • wave j + U ∧ fderiv ℝ U 0 = 0 ∧ IsOddObservable j r 1 K U ∧
        ∀ φ xs, derivEntryC 3 U φ xs = derivEntryC 3 F φ xs := by
  obtain ⟨c, hc⟩ := exports_wave_sector_linear_jet (hF.1.differentiable (by simp)) hF.2.2.1
  let L := c • exports_wave_linear j
  let U := F - (L : TorusField N → ℂ)
  have hL : (L : TorusField N → ℂ) = c • wave j := by
    rw [← exports_wave_linear_apply]
    rfl
  have hU : ContDiff ℝ ∞ U := hF.1.sub L.contDiff
  have hthird (φ : TorusField N) (xs : Fin 3 → TorusSite N) :
      derivEntryC 3 U φ xs = derivEntryC 3 F φ xs := by
    have hF₃ : ContDiff ℝ 3 F := hF.1.of_le (by simp)
    have hL₃ : ContDiff ℝ 3 (L : TorusField N → ℂ) := L.contDiff
    unfold U derivEntryC
    rw [iteratedFDeriv_sub_apply hF₃.contDiffAt hL₃.contDiffAt]
    have hh := exports_clm_iteratedFDeriv_ge_two L 3 (by decide) φ
    rw [hh, sub_zero]
  refine ⟨c, U, ?_, ?_, ⟨hU, ?_, ?_, ?_⟩, hthird⟩
  · change F = c • wave j + (F - (L : TorusField N → ℂ))
    rw [hL, add_sub_cancel]
  · have hh := ((hF.1.differentiable (by simp) 0).hasFDerivAt.sub L.hasFDerivAt).fderiv
    change fderiv ℝ U 0 = _ at hh
    rw [hh, hc, show L = c • exports_wave_linear j from rfl, sub_self]
  · intro φ
    change F (-φ) - L (-φ) = -(F φ - L φ)
    rw [hF.2.1, map_neg, neg_sub_neg, neg_sub]
  · intro a φ
    unfold U
    rw [hL]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hF.2.2.1, exports_wave_translate]
    ring
  · intro φ xs
    rw [hthird]
    exact hF.2.2.2 φ xs

end Phi44.Proofs
