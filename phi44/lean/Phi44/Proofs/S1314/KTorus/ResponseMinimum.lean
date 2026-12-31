module

public import Phi44.Defs.S12.Response
public import Phi44.Statements.S12.Integration
public import Phi44.Statements.S1314.Kernel
import Phi44.Proofs.S1314.KTorus.SectorEnergy
import Phi44.Proofs.S1314.Bridge
import Phi44.Proofs.S1314.HRes
import Phi44.Proofs.S1314.Columns.Screened
import Phi44.Proofs.S1314.TwoGrad.OneFormBilinear
import Phi44.Proofs.S1314.Analytic.TorusForm
import Phi44.Proofs.S1314.Analytic.FormPermutation
import Phi44.Proofs.S1314.Bridge.Intertwine
import Phi44.Proofs.S12.Testing.Calculus
import Phi44.Proofs.S12.Exist.Wave
import Phi44.Proofs.S12.Exist.Sobolev
import Phi44.Proofs.S12.Exist.GibbsData
import Phi44.Proofs.S12.Locality.Weak

/-! The response normalization is the minimum in (e.varA), before
identifying it with the time-Laplace transform of the kernel. -/

public section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.KTorus

variable {L : ℕ} [NeZero L]

private noncomputable abbrev phase (j x : TorusSite L) : ℂ :=
  Complex.exp (wavePhase j x * Complex.I)

private theorem phase_add (j x y : TorusSite L) : phase j (x + y) = phase j x * phase j y := by
  have hxy := S12Exist.waveCoeff_add j (x + y) 0
  have hy := S12Exist.waveCoeff_add j y 0
  simp only [add_zero] at hxy hy
  apply mul_right_cancel₀ (S12Exist.waveCoeff_ne_zero j 0)
  rw [← hxy, mul_assoc, ← hy, S12Exist.waveCoeff_add]

omit [NeZero L] in
private theorem phase_unit (j : TorusSite L) (k : Fin 4) :
    phase j (unitSite k) = Complex.exp (Complex.I * (torusMomentum j k : ℂ)) := by
  have he : wavePhase j (unitSite k) = torusMomentum j k := by
    unfold wavePhase torusMomentum
    congr 2
    have hone : (j k).val * (1 : ZMod L).val = (j k).val := by
      by_cases h : L = 1
      · subst L
        rw [show j k = (0 : ZMod 1) from Subsingleton.elim _ 0, ZMod.val_zero, zero_mul]
      · rw [ZMod.val_one'' h, mul_one]
    rw [← Nat.cast_sum]
    congr 1
    calc
      _ = ∑ i : Fin 4, if i = k then (j i).val * (1 : ZMod L).val else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i = k
        · simp only [unitSite, Pi.single_apply, hi, ite_true]
        · simp only [unitSite, Pi.single_apply, hi, ite_false, ZMod.val_zero, mul_zero]
      _ = _ := by simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, hone]
  change Complex.exp (wavePhase j (unitSite k) * Complex.I) = _
  rw [he, mul_comm]

omit [NeZero L] in
private theorem phase_norm_eq (j x : TorusSite L) : ‖phase j x‖ = 1 := by
  rw [Complex.norm_exp, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, zero_mul, mul_zero, sub_zero, Real.exp_zero]

private theorem mean_test_lift (m g : ℝ) [IsProbabilityMeasure (torusGibbs L m g)]
    {χ : TorusSite L → ℂ} (hχ : ∀ x, ‖χ x‖ = 1) {F G}
    (h : HpFormDomain L (torusGibbs L m g) F G) :
    l2InnerField (torusGibbs L m g) (sectorLift χ F) (fun _ x => χ x) =
      (Fintype.card (TorusSite L) : ℂ) * conj (meanC (torusGibbs L m g) F) := by
  let μ := torusGibbs L m g
  let u := sectorLift χ F
  have hd := sectorLift_domain m g χ h
  have he (x : TorusSite L) : (∫ z, conj (u z x) * χ x ∂μ) = conj (meanC μ F) := by
    have hp : conj (χ x) * χ x = 1 := by
      rw [Complex.conj_mul', hχ x]
      norm_num
    have he (z : TorusField L) : conj (u z x) * χ x = conj (torusShift L x F z) := by
      change conj (χ x * torusShift L x F z) * χ x = _
      rw [map_mul, mul_right_comm, hp, one_mul]
    simp_rw [he]
    rw [integral_conj]
    have hs := measurePreserving_torusGibbs_shift m g x
    have hf := h.1.1.aestronglyMeasurable
    exact congrArg conj ((integral_map hs.measurable.aemeasurable (hs.map_eq.symm ▸ hf)).symm.trans
      (by rw [hs.map_eq]; rfl))
  change (∫ z, ∑ x, conj (u z x) * χ x ∂μ) = _
  have hi (x : TorusSite L) : Integrable (fun z => conj (u z x) * χ x) μ :=
    ((hd x).1.1.star.integrable (by norm_num)).mul_const _
  rw [integral_finsetSum _ (fun x _ => hi x)]
  simp only [he, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, μ]

private theorem lift_resolvent (m g R : ℝ) (hg : 0 < g) {χ : TorusSite L → ℂ}
    {u : TorusField L → TorusSite L → ℂ} {U : TorusSite L → TorusField L → TorusSite L → ℂ}
    (hu : IsHResolvent (torusGibbs L m g) m g R (fun _ x => χ x) u U)
    (hsector : ∀ x, ∀ᵐ z ∂torusGibbs L m g, u z x = χ x * torusShift L x (fun a => u a 0) z) :
    let F (z : TorusField L) := u z 0
    let G (z : TorusField L) i := U 0 z i
    HpFormDomain L (torusGibbs L m g) F G ∧
      IsHResolvent (torusGibbs L m g) m g R (fun _ x => χ x) (sectorLift χ F) (sectorLiftGrad χ G) := by
  intro F G
  let μ := torusGibbs L m g
  have h0 : HpFormDomain L μ F G := hu.2.2.1 0
  have hL := sectorLift_domain m g χ h0
  let v := sectorLift χ F
  let V := sectorLiftGrad χ G
  have hd := Bridge.torus_density (L := L) m g hg
  have hgrad (x i : TorusSite L) : (fun z => U x z i) =ᵐ[μ] fun z => V x z i := by
    have h' := S12Exist.weakGrad_congr hd (hu.2.2.1 x).1 (hsector x) (fun _ => Filter.EventuallyEq.rfl)
    exact locality_weakGrad_unique (S12Exist.smoothEnergy m g).continuous hd h' (hL x).1 i
  have hu' : ∀ᵐ z ∂μ, ∀ x, u z x = v z x := ae_all_iff.2 hsector
  have hU' : ∀ᵐ z ∂μ, ∀ x i, U x z i = V x z i :=
    ae_all_iff.2 fun x => ae_all_iff.2 fun i => hgrad x i
  refine ⟨h0, hu.1, hu.2.1, hL, fun w W hw => ?_⟩
  have hFormEq : hForm μ m g w W u U = hForm μ m g w W v V := by
    unfold hForm
    congr 1
    · refine Finset.sum_congr rfl fun x _ => integral_congr_ae ?_
      filter_upwards [hU'] with z hz
      simp only [hz]
    · apply integral_congr_ae
      filter_upwards [hu'] with z hz
      simp only [hz]
  have hPairEq : l2InnerField μ w u = l2InnerField μ w v := by
    apply integral_congr_ae
    filter_upwards [hu'] with z hz
    simp only [hz]
  rw [← hFormEq, ← hPairEq]
  exact hu.2.2.2 w W hw

private theorem scale_hp_domain {μ : Measure (TorusField L)} {F G}
    (h : HpFormDomain L μ F G) (a : ℂ) :
    HpFormDomain L μ (fun z => a * F z) (fun z i => a * G z i) := by
  refine ⟨locality_weakGrad_mul h.1 a, ?_⟩
  exact (h.2.const_mul a).ae_eq (ae_of_all _ fun z => mul_left_comm _ _ _)

private theorem energy_screened_lift (m g R : ℝ) (p : Fin 4 → ℝ)
    {χ : TorusSite L → ℂ} (hχ : ∀ x, ‖χ x‖ = 1)
    (hphase : ∀ x k, χ (x + unitSite k) = χ x * Complex.exp (Complex.I * (p k : ℂ)))
    {F G} (h : HpFormDomain L (torusGibbs L m g) F G) (hR : 0 < R) :
    (Columns.screened (μ := torusGibbs L m g) m g R (sectorLift χ F) (sectorLiftGrad χ G)
      (sectorLift χ F) (sectorLiftGrad χ G)).re =
      ((Fintype.card (TorusSite L) : ℝ) * R ^ 2) *
        (hpForm L (torusGibbs L m g) m g p F G + (R ^ 2)⁻¹ * (sqNorm (torusGibbs L m g) F).toReal) := by
  rw [Columns.screened, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, sectorLift_energy m g p hχ hphase h, sectorLift_mass m g hχ h]
  field_simp [hR.ne']
  ring

private theorem scale_screened (m g R : ℝ) {μ : Measure (TorusField L)} {w v W V}
    (hw : HVecDomain μ w W) (hv : HVecDomain μ v V) (a : ℂ) :
    Columns.screened (μ := μ) m g R w W (fun z x => a * v z x) (fun x z i => a * V x z i) =
      a * Columns.screened (μ := μ) m g R w W v V := by
  have hH := TwoGrad.hForm_lincomb m g hw hv hv a 0
  have hf := S12Testing.field_scale (μ := μ) w v a
  change l2InnerField μ w (a • v) = _ at hf
  unfold Columns.screened
  simp only [zero_mul, add_zero] at hH
  change l2InnerField μ w (a • v) + (R ^ 2 : ℝ) * _ = _
  rw [hf, hH]
  ring

/-- The torus one-form minimum equals the scalar response number, with the
factor from the normalization of the screened one-form equation canceled. -/
theorem response_isLeast (hOne : OneFormIdentity.Stmt) (m g : ℝ) (hg : 0 < g)
    {R A : ℝ} (hR : 0 < R) (j : TorusSite L) {Z Gz}
    (hZ : IsResponse (torusGibbs L m g) (wave j) (waveCoeff j) R A Z Gz) :
    IsLeast {v : ℝ | ∃ F G, HpFormDomain L (torusGibbs L m g) F G ∧
      meanC (torusGibbs L m g) F = 1 ∧ v = hpForm L (torusGibbs L m g) m g (torusMomentum j) F G +
        (R ^ 2)⁻¹ * (sqNorm (torusGibbs L m g) F).toReal} A := by
  let μ := torusGibbs L m g
  have : IsProbabilityMeasure μ := (Bridge.torus_density (L := L) m g hg).isProbabilityMeasure
  let χ := phase j
  let f (_ : TorusField L) x := χ x
  let p := torusMomentum j
  have hχ (x : TorusSite L) : ‖χ x‖ = 1 := phase_norm_eq j x
  have hχp (x : TorusSite L) (k : Fin 4) :
      χ (x + unitSite k) = χ x * Complex.exp (Complex.I * (p k : ℂ)) := by
    exact (phase_add j x (unitSite k)).trans (congrArg (χ x * ·) (phase_unit j k))
  have hRes := hResolventExistsUnique_of hOne
  obtain ⟨u, U, hu⟩ := (hRes L m g hg R hR f (fun _ => memLp_const _)).1
  obtain ⟨_, hsec, hmean⟩ := (torusSectorResponseBridge_of hRes hOne) L m g hg R hR j A Z Gz hZ u U hu
  obtain ⟨hF₀, hv₀⟩ := lift_resolvent m g R hg hu hsec
  let F₀ (z : TorusField L) := u z 0
  let G₀ (z : TorusField L) i := U 0 z i
  let a := R ^ 2 * A
  have ha : 0 < a := mul_pos (sq_pos_of_pos hR) hZ.1
  let F (z : TorusField L) := (a : ℂ) * F₀ z
  let G (z : TorusField L) i := (a : ℂ) * G₀ z i
  have hF : HpFormDomain L μ F G := scale_hp_domain hF₀ _
  have hm : meanC μ F = 1 := by
    change (∫ z, (a : ℂ) * F₀ z ∂μ) = 1
    rw [integral_const_mul, hmean, Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne')]
  let w := sectorLift χ F
  let W := sectorLiftGrad χ G
  have hw := sectorLift_domain m g χ hF
  have hTest {v V} (hv : HVecDomain μ v V) :
      Columns.screened (μ := μ) m g R v V w W = (a : ℂ) * l2InnerField μ v f := by
    have he : w = fun z x => (a : ℂ) * sectorLift χ F₀ z x := by
      funext z x
      exact mul_left_comm _ _ _
    have hE : W = fun x z i => (a : ℂ) * sectorLiftGrad χ G₀ x z i := by
      funext x z i
      exact mul_left_comm _ _ _
    rw [he, hE, scale_screened m g R hv (sectorLift_domain m g χ hF₀),
      Columns.screened_test m g R hv₀ hv]
  let N := (Fintype.card (TorusSite L) : ℝ)
  let q (F : TorusField L → ℂ) (G : TorusField L → TorusSite L → ℂ) :=
    hpForm L μ m g p F G + (R ^ 2)⁻¹ * (sqNorm μ F).toReal
  have hNR : 0 < N * R ^ 2 := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (sq_pos_of_pos hR)
  have hEval {T V} (hT : HpFormDomain L μ T V) (hM : meanC μ T = 1) :
      (Columns.screened (μ := μ) m g R (sectorLift χ T) (sectorLiftGrad χ V) w W).re =
        (N * R ^ 2) * A := by
    rw [hTest (sectorLift_domain m g χ hT), mean_test_lift m g hχ hT, hM, map_one, mul_one]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.natCast_re, a, N]
    ring
  have hmin : q F G = A := by
    have h := (energy_screened_lift m g R p hχ hχp hF hR).symm.trans (hEval hF hm)
    exact mul_left_cancel₀ hNR.ne' h
  refine ⟨⟨F, G, hF, hm, hmin.symm⟩, ?_⟩
  rintro r ⟨T, V, hT, hM, rfl⟩
  let v := sectorLift χ T
  let J := sectorLiftGrad χ V
  have hv := sectorLift_domain m g χ hT
  let d := v - w
  let D := J - W
  have hd := Columns.domain_sub hv hw
  have hpos : 0 ≤ (Columns.screened (μ := μ) m g R d D d D).re := by
    rw [Columns.screened_diag m g R hd, rNormSq]
    exact add_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (sq_nonneg _) (Columns.hForm_nonneg hOne m g hg hd))
  have hdiag : (Columns.screened (μ := μ) m g R v J v J).re = (N * R ^ 2) * q T V :=
    energy_screened_lift m g R p hχ hχp hT hR
  have h₁ := hEval hT hM
  have h₂ := hEval hF hm
  change (Columns.screened (μ := μ) m g R v J w W).re = _ at h₁
  change (Columns.screened (μ := μ) m g R w W w W).re = _ at h₂
  rw [Columns.screened_sub_right m g R hd hv hw,
    Columns.screened_symm m g R d v D J, Columns.screened_symm m g R d w D W,
    Columns.screened_sub_right m g R hv hv hw, Columns.screened_sub_right m g R hw hv hw,
    Complex.sub_re, Complex.conj_re, Complex.conj_re, Complex.sub_re, Complex.sub_re,
    hdiag, h₁, h₂] at hpos
  have h₃ := congrArg Complex.re (Columns.screened_symm (μ := μ) m g R w v W J)
  simp only [Complex.conj_re, h₁] at h₃
  have hi : (N * R ^ 2) * A ≤ (N * R ^ 2) * q T V := by linarith only [hpos, h₃]
  exact le_of_mul_le_mul_left hi hNR

end Phi44.Proofs.KTorus
