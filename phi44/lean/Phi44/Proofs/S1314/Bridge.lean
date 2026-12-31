module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Statements.S12.Integration
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.Bridge.Intertwine
import Phi44.Proofs.S1314.Analytic.FormPermutation
import Phi44.Proofs.S1314.Analytic.TorusForm
import Phi44.Proofs.S1314.TwoGrad.OneFormBilinear
import Phi44.Proofs.S1314.TwoGrad.OneFormEnergy
import Phi44.Proofs.S1314.TwoGrad.WeakDomain
import Phi44.Proofs.S12.Exist.Sobolev
import Phi44.Proofs.S12.Locality.Weak
import Phi44.Proofs.S12.OneForm.L2Calculus
import Phi44.Proofs.S12.Spectral.Estimates
import Phi44.Proofs.S12.Spectral.Response
import Phi44.Proofs.S12.Testing.Calculus
import Phi44.Proofs.S12.Testing.Response

/-!
# Response gradients as corrector columns

The sector relation and normalization are those of paper lines 4967–4971
and 5166. The zero-momentum estimate is (e.Ncolumn), lines 5130–5135.
-/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs

namespace Bridge

open TwoGrad S12Testing

variable {L : ℕ} [NeZero L]

private noncomputable abbrev phase (j x : TorusSite L) : ℂ :=
  Complex.exp (wavePhase j x * Complex.I)

omit [NeZero L] in
private theorem phase_zero (j : TorusSite L) : phase j 0 = 1 := by
  simp [wavePhase, phase]

omit [NeZero L] in
private theorem zero_phase (x : TorusSite L) : phase 0 x = 1 := by
  simp [wavePhase, phase]

private noncomputable abbrev shift (x : TorusSite L) (φ : TorusField L) : TorusField L :=
  fun i => φ (i + x)

omit [NeZero L] in
private theorem shift_inverse (x : TorusSite L) (φ : TorusField L) :
    shift (-x) (shift x φ) = φ := by
  funext i
  change φ ((i + -x) + x) = φ i
  rw [add_assoc, neg_add_cancel, add_zero]

private theorem column (hRes : HResolventExistsUnique.Stmt) (hOne : OneFormIdentity.Stmt)
    (mass g : ℝ) (hg : 0 < g) {R A : ℝ} (hR : 0 < R) (j : TorusSite L)
    {Z : TorusField L → ℂ} {G u : TorusField L → TorusSite L → ℂ}
    {U : TorusSite L → TorusField L → TorusSite L → ℂ}
    (hZ : IsResponse (torusGibbs L mass g) (wave j) (waveCoeff j) R A Z G)
    (hu : IsHResolvent (torusGibbs L mass g) mass g R (fun _ x => phase j x) u U) :
    ∀ x, ∀ᵐ φ ∂torusGibbs L mass g, (L : ℂ) ^ 2 * G φ x = ((R ^ 2 * A : ℝ) : ℂ) * u φ x := by
  let μ := torusGibbs L mass g
  let s : ℂ := ((R ^ 2)⁻¹ : ℝ)
  let c : ℂ := ((R ^ 2 * A : ℝ) : ℂ) * ((L : ℂ) ^ 2)⁻¹
  let w (φ : TorusField L) x := c * u φ x
  let W x (φ : TorusField L) y := c * U x φ y
  let f (_ : TorusField L) x := c * phase j x
  have hc : s * c = (A : ℂ) * ((L : ℂ) ^ 2)⁻¹ := by
    have hr : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    dsimp only [s, c]
    push_cast
    field_simp
  have hf (x : TorusSite L) : MemLp (fun φ => f φ x) 2 μ := (hu.2.1 x).const_mul c
  obtain ⟨B, hB, he⟩ := response_gradient_equation hOne mass g hg j hZ
  have hG : IsHResolvent μ mass g R f G B := by
    refine ⟨hR, hf, hB, fun v V hv => ?_⟩
    rw [he v V hv]
    change (A : ℂ) * l2InnerField μ v (((L : ℂ) ^ 2)⁻¹ • (fun _ x => phase j x)) =
      s * l2InnerField μ v (c • (fun _ x => phase j x))
    rw [field_scale, field_scale, ← mul_assoc, ← mul_assoc, hc]
  have hw : IsHResolvent μ mass g R f w W := by
    have hU := hu.2.2.1
    refine ⟨hR, hf, ?_, ?_⟩
    · simpa only [zero_mul, add_zero, w, W] using hVecDomain_lincomb hU hU c 0
    · intro v V hv
      have hh : hForm μ mass g v V w W = c * hForm μ mass g v V u U := by
        simpa only [zero_mul, add_zero, w, W] using hForm_lincomb mass g hv hU hU c 0
      rw [hh]
      change _ + s * l2InnerField μ v (c • u) = s * l2InnerField μ v (c • (fun _ x => phase j x))
      rw [field_scale, field_scale, mul_left_comm s, mul_left_comm s, ← mul_add, hu.2.2.2 v V hv]
  intro x
  have h := (hRes L mass g hg R hR f hf).2 G B w W hG hw x
  have hL : (L : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne L)
  filter_upwards [h] with φ hφ
  change G φ x = c * u φ x at hφ
  rw [hφ, ← mul_assoc]
  have hs : (L : ℂ) ^ 2 * c = ((R ^ 2 * A : ℝ) : ℂ) := by
    rw [mul_left_comm, mul_inv_cancel₀ hL, mul_one]
  rw [hs]

private theorem gradient_sector (mass g : ℝ) (hg : 0 < g) {R A : ℝ} (hR : 0 < R)
    (j : TorusSite L) {Z : TorusField L → ℂ} {G : TorusField L → TorusSite L → ℂ}
    (hZ : IsResponse (torusGibbs L mass g) (wave j) (waveCoeff j) R A Z G)
    (x : TorusSite L) :
    ∀ᵐ φ ∂torusGibbs L mass g, G φ x = phase j x * G (shift x φ) 0 := by
  let μ := torusGibbs L mass g
  have hd := torus_density (L := L) mass g hg
  have hz : InSector μ j Z := by
    intro a
    filter_upwards [nonlinearResponse_inSector hd j hR (wave_memLp mass g hg j) hZ a,
      wave_inSector (μ := μ) j a] with φ hφ hw
    rw [← nonlinearResponse_add μ (wave j) Z (torusShiftField a φ),
      ← nonlinearResponse_add μ (wave j) Z φ, hφ, hw]
    ring
  let χ := phase j x
  have hP := isWeakGrad_comp_fieldPerm (Equiv.addRight x)
    (measurePreserving_torusGibbs_shift mass g (-x)) hZ.2.1
  have hP' : IsWeakGrad μ (fun φ => Z (shift (-x) φ))
      (fun φ i => G (shift (-x) φ) (i + x)) := by
    have hi (i : TorusSite L) : Equiv.addRight x i = i + x := rfl
    simpa only [Equiv.addRight_symm_apply, sub_eq_add_neg, hi, shift, μ] using hP
  have hS : (fun φ => Z (shift (-x) φ)) =ᵐ[μ] fun φ => χ * Z φ := by
    filter_upwards [hz x] with φ hφ
    change Z (torusShiftField x φ) = χ * Z φ at hφ
    have e : torusShiftField x φ = shift (-x) φ := funext fun i => congrArg φ (sub_eq_add_neg i x)
    exact (congrArg Z e.symm).trans hφ
  have hP'' := S12Exist.weakGrad_congr hd hP' hS
    (fun _ => EventuallyEq.rfl)
  have he := locality_weakGrad_unique (TwoGrad.smoothGibbsEnergy mass g).continuous hd
    hP'' (locality_weakGrad_mul hZ.2.1 χ) (0 : TorusSite L)
  have hshift := (measurePreserving_torusGibbs_shift mass g x).quasiMeasurePreserving.ae he
  filter_upwards [hshift] with φ hφ
  change G (shift (-x) (shift x φ)) (0 + x) = χ * G (shift x φ) 0 at hφ
  simpa only [shift_inverse, zero_add] using hφ

private theorem resolvent_mean (mass g : ℝ) {R A : ℝ} (hr : 0 < R) (hA : 0 < A)
    (j : TorusSite L) {G u : TorusField L → TorusSite L → ℂ}
    (hme : meanField (torusGibbs L mass g) G = waveCoeff j)
    (hcol : ∀ x, ∀ᵐ φ ∂torusGibbs L mass g, (L : ℂ) ^ 2 * G φ x = ((R ^ 2 * A : ℝ) : ℂ) * u φ x)
    (x : TorusSite L) :
    (∫ φ, u φ x ∂torusGibbs L mass g) = (((R ^ 2 * A)⁻¹ : ℝ) : ℂ) * phase j x := by
  have hL : (L : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne L)
  have hpos : 0 < R ^ 2 * A := mul_pos (sq_pos_of_pos hr) hA
  have hB : ((R ^ 2 * A : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have he := integral_congr_ae (hcol x)
  rw [integral_const_mul, integral_const_mul] at he
  change (L : ℂ) ^ 2 * meanField (torusGibbs L mass g) G x = _ at he
  rw [hme] at he
  change (L : ℂ) ^ 2 * (((L : ℂ) ^ 2)⁻¹ * phase j x) = _ at he
  rw [← mul_assoc, mul_inv_cancel₀ hL, one_mul] at he
  rw [he, Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hB, one_mul]

end Bridge

open Bridge

public theorem torusSectorResponseBridge_of
    (h1 : Phi44.HResolventExistsUnique.Stmt) (h2 : Phi44.OneFormIdentity.Stmt) :
    Phi44.TorusSectorResponseBridge.Stmt := by
  intro L _ mass g hg R hR μ j A Z G hZ u U hu
  have hcol := column h1 h2 mass g hg hR j hZ hu
  refine ⟨hcol, ?_, ?_⟩
  · intro x
    have h₀ := (measurePreserving_torusGibbs_shift mass g x).quasiMeasurePreserving.ae (hcol 0)
    have hB : ((R ^ 2 * A : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_pos (sq_pos_of_pos hR) hZ.1).ne'
    filter_upwards [hcol x, h₀, gradient_sector mass g hg hR j hZ x] with φ hx hzero hG
    change (L : ℂ) ^ 2 * G (shift x φ) 0 = _ at hzero
    change u φ x = phase j x * u (shift x φ) 0
    apply mul_left_cancel₀ hB
    rw [← hx, hG, mul_left_comm, hzero, mul_left_comm]
  · simpa only [phase_zero, mul_one] using resolvent_mean mass g hR hZ.1 j hZ.2.2.1 hcol 0

end Phi44.Proofs

namespace Phi44.Proofs

namespace Bridge

open TwoGrad S12Spectral

variable {L : ℕ} [NeZero L]

private theorem response_normalization
    (hId : ResponseIdentities.Stmt) (hEx : ResponseFamily.ExistsUnique.Stmt)
    (mass g : ℝ) (hg : 0 < g) {R A : ℝ} (hR : 0 < R)
    {Z : TorusField L → ℂ} {G : TorusField L → TorusSite L → ℂ}
    (hZ : IsResponse (torusGibbs L mass g) (wave 0) (waveCoeff 0) R A Z G) :
    1 ≤ R ^ 2 * A := by
  classical
  let μ := torusGibbs L mass g
  let : IsProbabilityMeasure μ := (torus_density mass g hg).isProbabilityMeasure
  obtain ⟨hX, hpos, ⟨a, z, v, hf⟩, _⟩ := hEx L mass g hg 0
  let a' r := if r = R then A else a r
  let z' r := if r = R then Z else z r
  let v' r := if r = R then G else v r
  have hf' : IsResponseFamily μ (wave 0) (waveCoeff 0) a' z' v' := by
    intro r hr
    by_cases h : r = R
    · subst r
      simpa only [a', z', v', ite_eq_left rfl] using hZ
    · simpa only [a', z', v', ite_eq_right h] using hf r hr
  have hα := (centeredEnergy (responseForm hX hpos hf') hR hR
    (inv_nonneg.mpr (sq_nonneg R)) le_rfl).1
  have hα' : 1 ≤ responseCoeff μ (wave 0) (z' R) := by
    have hnon := add_nonneg (sq_nonneg ‖grad μ (v' R) - grad μ (fun _ => waveCoeff 0)‖)
      (mul_nonneg (inv_nonneg.mpr (sq_nonneg R))
        (sq_nonneg ‖scalar μ (nonlinearResponse μ (wave 0) (z' R))‖))
    linarith only [hα, hnon]
  have hid := (hId L mass g hg 0 a' z' v' hf' R hR).2.2.2.1
  change a' R = _ at hid
  simp only [a', ite_eq_left rfl] at hid
  have hh : R ^ 2 * A = R ^ 2 * ((sqNorm μ (wave 0)).toReal)⁻¹ + responseCoeff μ (wave 0) (z' R) := by
    rw [hid, mul_add, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), one_mul]
  rw [hh]
  exact hα'.trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr ENNReal.toReal_nonneg)))

private theorem corrector_moment (hOne : OneFormIdentity.Stmt) (mass g : ℝ) (hg : 0 < g)
    {R b : ℝ} (hR : 0 < R) {N : TorusField L → TorusSite L → ℂ}
    {U : TorusSite L → TorusField L → TorusSite L → ℂ}
    (hN : IsCorrector (torusGibbs L mass g) mass g R N U)
    (hmean : ∀ x, (∫ φ, N φ x ∂torusGibbs L mass g) = (b : ℂ))
    (hsect : ∀ x, ∀ᵐ φ ∂torusGibbs L mass g, N φ x = N (shift x φ) 0)
    (x : TorusSite L) :
    (∫ φ, ‖N φ x‖ ^ 2 ∂torusGibbs L mass g) ≤ b := by
  let μ := torusGibbs L mass g
  let s := (R ^ 2)⁻¹
  let q (x : TorusSite L) := ∫ φ, ‖N φ x‖ ^ 2 ∂μ
  have hdom := hN.2.2.1
  have hq (y : TorusSite L) : q y = q 0 := by
    let e := MeasurableEquiv.piCongrLeft (fun _ : TorusSite L => ℝ) (Equiv.addRight y).symm
    have he (φ : TorusField L) : e φ = shift y φ := by
      funext i
      have hi : Equiv.addRight y i = i + y := rfl
      have h := MeasurableEquiv.piCongrLeft_apply_apply (Equiv.addRight y).symm
        (β := fun _ => ℝ) φ ((Equiv.addRight y) i)
      rw [Equiv.symm_apply_apply, hi] at h
      exact h
    have hp : MeasurePreserving e μ μ := by
      rw [funext he]
      exact measurePreserving_torusGibbs_shift mass g y
    change (∫ φ, ‖N φ y‖ ^ 2 ∂μ) = ∫ φ, ‖N φ 0‖ ^ 2 ∂μ
    rw [← hp.integral_comp e.measurableEmbedding (fun φ => ‖N φ 0‖ ^ 2)]
    apply integral_congr_ae
    filter_upwards [hsect y] with φ hφ
    rw [he, hφ]
  have hl : (l2InnerField μ N N).re = ∑ y, q y := by
    rw [l2InnerField_self_re μ N (fun y => (hdom y).1.1)]
    exact Finset.sum_congr rfl fun y _ => OneForm.sqNormReal (hdom y).1.1
  have hr : (l2InnerField μ N (fun _ _ => 1)).re = ∑ _y : TorusSite L, b := by
    let : IsProbabilityMeasure μ := (torus_density mass g hg).isProbabilityMeasure
    unfold l2InnerField
    simp only [mul_one]
    have hi (y : TorusSite L) : Integrable (fun φ => conj (N φ y)) μ :=
      (hdom y).1.1.star.integrable (by norm_num)
    rw [integral_finsetSum _ (fun y _ => hi y), Complex.re_sum]
    apply Finset.sum_congr rfl
    intro y _
    have hm : (∫ φ, N φ y ∂μ) = (b : ℂ) := hmean y
    rw [integral_conj, hm, Complex.conj_ofReal, Complex.ofReal_re]
  have htest := congrArg Complex.re (hN.2.2.2 N U hdom)
  have he : (hForm μ mass g N U N U).re + s * (∑ y, q y) =
      s * ∑ _y : TorusSite L, b := by
    change (hForm μ mass g N U N U + (s : ℂ) * l2InnerField μ N N).re =
      ((s : ℂ) * l2InnerField μ N (fun _ _ => 1)).re at htest
    simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, hl, hr] using htest
  have hnon := corrector_form_nonneg hOne mass g hg N U hdom
  have hs : 0 < s := inv_pos.mpr (sq_pos_of_pos hR)
  have hsum : (∑ y, q y) ≤ ∑ _y : TorusSite L, b := by
    apply (mul_le_mul_iff_right₀ hs).mp
    linarith only [he, hnon]
  simp only [hq, Finset.sum_const, nsmul_eq_mul] at hsum
  rw [show (∫ φ, ‖N φ x‖ ^ 2 ∂μ) = q x from rfl, hq]
  exact (mul_le_mul_iff_right₀ (by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty (TorusSite L) from ⟨0⟩))).mp hsum

end Bridge

open Bridge

public theorem correctorResponseBridge_of
    (h1 : Phi44.HResolventExistsUnique.Stmt) (h2 : Phi44.ResponseIdentities.Stmt)
    (h3 : Phi44.OneFormIdentity.Stmt) (h4 : Phi44.ResponseFamily.ExistsUnique.Stmt) :
    Phi44.CorrectorResponseBridge.Stmt := by
  intro L _ mass g hg R hR A Z G hZ N U hN
  have hN' : IsHResolvent (torusGibbs L mass g) mass g R (fun _ x => phase 0 x) N U := by
    rw [show (fun (_ : TorusField L) (x : TorusSite L) => phase 0 x) = fun _ _ => 1 by
      funext φ x
      exact zero_phase x]
    exact hN
  obtain ⟨hcol, hs, _⟩ := torusSectorResponseBridge_of h1 h3 L mass g hg R hR 0 A Z G hZ N U hN'
  have hm (x : TorusSite L) : (∫ φ, N φ x ∂torusGibbs L mass g) = (((R ^ 2 * A)⁻¹ : ℝ) : ℂ) := by
    simpa only [zero_phase, mul_one] using resolvent_mean mass g hR hZ.1 0 hZ.2.2.1 hcol x
  have hs' (x : TorusSite L) : ∀ᵐ φ ∂torusGibbs L mass g, N φ x = N (shift x φ) 0 := by
    simpa only [zero_phase, one_mul, torusShift, shift] using hs x
  exact ⟨response_normalization h2 h4 mass g hg hR hZ,
    fun x => ⟨hcol x, hm x, corrector_moment h3 mass g hg hR hN hm hs' x⟩⟩

end Phi44.Proofs
