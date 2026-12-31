module

public import Phi44.Defs.S8b.Waves
import Phi44.Proofs.S8b.Exports.Wave
import Phi44.Proofs.S8b.Odd.MomentumCharacter
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Translation projection and linear Taylor term

The translation character forces the linear jet to be a multiple of
the corresponding wave in Lemma 8.20, paper lines 2557 and 2564–2568.
-/

namespace Phi44.Proofs.Odd

open scoped ContDiff

private noncomputable def odd_wave_linear {N : ℕ} [NeZero N] (j : TorusSite N) :
    TorusField N →L[ℝ] ℂ :=
  ∑ x, waveCoeff j x • Complex.ofRealCLM.comp (ContinuousLinearMap.proj x)

private theorem odd_wave_linear_apply {N : ℕ} [NeZero N] (j : TorusSite N) :
    (odd_wave_linear j : TorusField N → ℂ) = wave j := by
  funext φ
  simp only [odd_wave_linear, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, wave]

/-- Every linear functional in a wave's translation sector is a scalar
multiple of that wave. -/
private theorem odd_wave_sector_linear_jet {N : ℕ} [NeZero N] {j : TorusSite N}
    {F : TorusField N → ℂ} (hF : Differentiable ℝ F)
    (ht : ∀ a φ, F (fun x => φ (x + a)) = Complex.exp (-(wavePhase j a * Complex.I)) * F φ) :
    ∃ c : ℂ, fderiv ℝ F 0 = c • odd_wave_linear j := by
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
  simp only [map_sum, map_smul, he, _root_.smul_apply, smul_eq_mul, odd_wave_linear_apply,
    wave, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [Complex.real_smul]; ring

private theorem odd_clm_iteratedFDeriv_ge_two {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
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
public theorem remove_linear_term {N : ℕ} [NeZero N] {j : TorusSite N}
    {F : TorusField N → ℂ} {r a K : ℝ} (hF : IsOddObservable j r a K F) :
    ∃ c : ℂ, ∃ U : TorusField N → ℂ,
      F = c • wave j + U ∧ fderiv ℝ U 0 = 0 ∧ IsOddObservable j r a K U ∧
        ∀ φ xs, derivEntryC 3 U φ xs = derivEntryC 3 F φ xs := by
  obtain ⟨c, hc⟩ := odd_wave_sector_linear_jet (hF.1.differentiable (by simp)) hF.2.2.1
  let L := c • odd_wave_linear j
  let U := F - (L : TorusField N → ℂ)
  have hL : (L : TorusField N → ℂ) = c • wave j := by
    rw [← odd_wave_linear_apply]
    rfl
  have hU : ContDiff ℝ ∞ U := hF.1.sub L.contDiff
  have hthird (φ : TorusField N) (xs : Fin 3 → TorusSite N) :
      derivEntryC 3 U φ xs = derivEntryC 3 F φ xs := by
    have hF₃ : ContDiff ℝ 3 F := hF.1.of_le (by simp)
    have hL₃ : ContDiff ℝ 3 (L : TorusField N → ℂ) := L.contDiff
    unfold U derivEntryC
    rw [iteratedFDeriv_sub_apply hF₃.contDiffAt hL₃.contDiffAt]
    have hh := odd_clm_iteratedFDeriv_ge_two L 3 (by decide) φ
    rw [hh, sub_zero]
  refine ⟨c, U, ?_, ?_, ⟨hU, ?_, ?_, ?_⟩, hthird⟩
  · change F = c • wave j + (F - (L : TorusField N → ℂ))
    rw [hL, add_sub_cancel]
  · have hh := ((hF.1.differentiable (by simp) 0).hasFDerivAt.sub L.hasFDerivAt).fderiv
    change fderiv ℝ U 0 = _ at hh
    rw [hh, hc, show L = c • odd_wave_linear j from rfl, sub_self]
  · intro φ
    change F (-φ) - L (-φ) = -(F φ - L φ)
    rw [hF.2.1, map_neg, neg_sub_neg, neg_sub]
  · intro a φ
    unfold U
    rw [hL]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hF.2.2.1, Phi44.Proofs.exports_wave_translate]
    ring
  · intro φ xs
    rw [hthird]
    exact hF.2.2.2 φ xs

section Projection

open MeasureTheory

variable {N : ℕ} [NeZero N]
variable {μ : Measure (TorusField N)}

@[expose] public noncomputable def sectorAverage (j : TorusSite N) (F : TorusField N → ℂ) : TorusField N → ℂ :=
  fun φ => (Fintype.card (TorusSite N) : ℂ)⁻¹ *
    ∑ y, Complex.exp (wavePhase j y * Complex.I) * F (fun x => φ (x + y))

private theorem card_ne_zero : (Fintype.card (TorusSite N) : ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

omit [NeZero N] in
private theorem phase_cancel (j y : TorusSite N) :
    Complex.exp (wavePhase j y * Complex.I) *
      Complex.exp (-(wavePhase j y * Complex.I)) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

public theorem sectorAverage_fix (j : TorusSite N) (F : TorusField N → ℂ)
    (hF : ∀ y φ, F (fun x => φ (x + y)) =
      Complex.exp (-(wavePhase j y * Complex.I)) * F φ) :
    sectorAverage j F = F := by
  funext φ
  simp only [sectorAverage, hF, ← mul_assoc, phase_cancel, one_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [inv_mul_cancel₀ (card_ne_zero (N := N)), one_mul]

private theorem sectorAverage_character (j : TorusSite N) (F : TorusField N → ℂ)
    (a : TorusSite N) (φ : TorusField N) :
    sectorAverage j F (fun x => φ (x + a)) =
      Complex.exp (-(wavePhase j a * Complex.I)) * sectorAverage j F φ := by
  unfold sectorAverage
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight a)
  intro y
  change Complex.exp (wavePhase j y * Complex.I) * F (fun x => φ ((x + y) + a)) =
    Complex.exp (-(wavePhase j a * Complex.I)) *
      (Complex.exp (wavePhase j (y + a) * Complex.I) * F (fun x => φ (x + (y + a))))
  simp only [Phi44.Proofs.Odd.Copy.ou_phase_add, add_assoc]
  linear_combination - (Complex.exp (wavePhase j y * Complex.I) *
    F (fun x => φ (x + (y + a)))) * phase_cancel j a

public theorem sectorAverage_linear (j : TorusSite N) (L : TorusField N →L[ℝ] ℂ) :
    ∃ c : ℂ, sectorAverage j L = c • wave j := by
  let S : TorusField N →L[ℝ] ℂ :=
    (Fintype.card (TorusSite N) : ℂ)⁻¹ • ∑ y : TorusSite N,
      Complex.exp (wavePhase j y * Complex.I) •
        L.comp (ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (x + y))
  have hS : (S : TorusField N → ℂ) = sectorAverage j L := by
    funext φ
    simp only [S, sectorAverage, _root_.smul_apply, _root_.sum_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply]
    rfl
  obtain ⟨c, hc⟩ := odd_wave_sector_linear_jet S.differentiable
    (by rw [hS]; exact sectorAverage_character j L)
  rw [S.fderiv] at hc
  refine ⟨c, ?_⟩
  rw [← hS, hc]
  exact congrArg (fun f : TorusField N → ℂ => c • f) (odd_wave_linear_apply j)

public theorem sectorAverage_sub (j : TorusSite N) (F G : TorusField N → ℂ) :
    sectorAverage j (F - G) = sectorAverage j F - sectorAverage j G := by
  funext φ
  simp only [sectorAverage, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

public theorem sectorAverage_smul (j : TorusSite N) (c : ℂ) (F : TorusField N → ℂ) :
    sectorAverage j (c • F) = c • sectorAverage j F := by
  funext φ
  simp only [sectorAverage, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum]

/-- The probability-law invariance makes the translation average an
L² contraction. Its range and its fixed points have the wave character. -/
public theorem sectorAverage_contraction (j : TorusSite N) {F : TorusField N → ℂ}
    (hμ : ∀ y : TorusSite N, MeasurePreserving (fun (φ : TorusField N) x => φ (x + y)) μ μ)
    (hF : MemLp F 2 μ) :
    MemLp (sectorAverage j F) 2 μ ∧ lpNorm (sectorAverage j F) 2 μ ≤ lpNorm F 2 μ := by
  let f (y : TorusSite N) (φ : TorusField N) :=
    Complex.exp (wavePhase j y * Complex.I) * F (fun x => φ (x + y))
  have hf (y : TorusSite N) : MemLp (f y) 2 μ := (hF.comp_measurePreserving (hμ y)).const_mul _
  have hn (y : TorusSite N) : lpNorm (f y) 2 μ = lpNorm F 2 μ := by
    change lpNorm (Complex.exp (wavePhase j y * Complex.I) •
      (F ∘ fun (φ : TorusField N) x => φ (x + y))) 2 μ = _
    rw [lpNorm_const_smul, coe_nnnorm, Complex.norm_exp_ofReal_mul_I, one_mul,
      ← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_comp_measurePreserving hF.aestronglyMeasurable (hμ y)]
  have he : sectorAverage j F = (Fintype.card (TorusSite N) : ℂ)⁻¹ • ∑ y, f y := by
    funext φ
    simp only [sectorAverage, f, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [he]
  refine ⟨(memLp_finsetSum' _ fun y _ => hf y).const_smul _, ?_⟩
  rw [lpNorm_const_smul, coe_nnnorm, norm_inv, Complex.norm_natCast]
  have hh := lpNorm_sum_le (s := Finset.univ) (fun y _ => hf y) (by norm_num)
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
  simp only [hn, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]

end Projection

end Phi44.Proofs.Odd
