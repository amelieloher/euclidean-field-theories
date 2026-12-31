module

public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Moments.Covariance

/-! Differentiation for a linear tilt and the Helffer–Sjöstrand formula
for its gradient, as used in lines 1283 and 3861 of the paper. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ContDiff Topology

namespace Phi44.Proofs

variable {X Y : Type} [Fintype X] [Fintype Y]

private noncomputable def tiltRow (A : X → Y → ℝ) (x : X) : (Y → ℝ) →L[ℝ] ℝ :=
  ∑ y, A x y • ContinuousLinearMap.proj y

private noncomputable def tiltPairing (A : X → Y → ℝ) :
    (X → ℝ) →L[ℝ] ((Y → ℝ) →L[ℝ] ℝ) :=
  ∑ x, (ContinuousLinearMap.proj x).smulRight (tiltRow A x)

private theorem tiltPairing_apply (A : X → Y → ℝ) (z : X → ℝ) (ψ : Y → ℝ) :
    tiltPairing A z ψ = ∑ x, ∑ y, z x * A x y * ψ y := by
  simp only [tiltPairing, tiltRow, sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

private theorem tiltPotential_eq (W : (X → ℝ) → ℝ) (A : X → Y → ℝ) (ψ : Y → ℝ) :
    tiltedPotential W A ψ = fun z => W z - tiltPairing A z ψ := by
  funext z
  rw [tiltedPotential, tiltPairing_apply]

private theorem tilt_linear_fderiv_zero (L : (X → ℝ) →L[ℝ] ℝ) (k : ℕ) (hk : 2 ≤ k) :
    iteratedFDeriv ℝ k L = 0 := by
  have h : ContDiff ℝ ∞ (fun r : ℝ => r ^ 1) := by fun_prop
  have hz (r : ℝ) : iteratedFDeriv ℝ k (fun t : ℝ => t ^ 1) r = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_pow]
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr (show 1 < k by omega)]
  funext z
  have he := L.iteratedFDeriv_comp_right h z (show k ≤ ∞ by simp)
  rw [hz] at he
  rw [Pi.zero_apply]
  rw [← show (fun r : ℝ => r ^ 1) ∘ L = (L : (X → ℝ) → ℝ) by
    funext r; simp]
  exact he.trans (by ext v; rfl)

private theorem tilt_regular [DecidableEq X] (W : (X → ℝ) → ℝ) (A : X → Y → ℝ) (ψ : Y → ℝ)
    (hW : HasPolyHigherDerivs W) {c : ℝ} (hH : HessianGE c W) :
    HasPolyHigherDerivs (tiltedPotential W A ψ) ∧ HessianGE c (tiltedPotential W A ψ) := by
  let L : (X → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ ψ).comp (tiltPairing A)
  have he : tiltedPotential W A ψ = W - (L : (X → ℝ) → ℝ) := tiltPotential_eq W A ψ
  rw [he]
  refine ⟨⟨hW.contDiff.sub L.contDiff, fun k hk => ?_⟩, ?_⟩
  · rw [iteratedFDeriv_sub (hW.contDiff.of_le (by simp)) (L.contDiff),
      tilt_linear_fderiv_zero L k hk, sub_zero]
    exact hW.growth k hk
  · have hp (x : X) : sitePartial x (W - (L : (X → ℝ) → ℝ)) =
        fun z => sitePartial x W z - L (Pi.single x 1) := by
      funext z
      simp only [sitePartial, fderiv_sub (hW.contDiff.differentiable (by simp) z)
        L.differentiableAt, L.fderiv, sub_apply]
    have hpp (x x' : X) (z : X → ℝ) :
        sitePartial x (sitePartial x' (W - (L : (X → ℝ) → ℝ))) z =
          sitePartial x (sitePartial x' W) z := by
      rw [hp x', sitePartial, fderiv_sub_const, ← sitePartial]
    intro z f
    simpa only [hpp] using hH z f

private theorem tilt_expGrowth {F : (X → ℝ) → ℝ} (hF : HasExpGradient F) :
    HasExpGrowth F := by
  obtain ⟨K, a, hb₀⟩ := hF.growth
  let C := max K 0
  let b := max a 0
  have hc : 0 ≤ C := le_max_right _ _
  have hb : 0 ≤ b := le_max_right _ _
  have hCb (z : X → ℝ) : ‖fderiv ℝ F z‖ ≤ C * Real.exp (b * ‖z‖) :=
    (hb₀ z).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) hc))
  refine ⟨hF.differentiable.continuous, ‖F 0‖ + C, b + 1, fun z => ?_⟩
  have hseg : ‖F z - F 0‖ ≤ C * Real.exp (b * ‖z‖) * ‖z‖ := by
    have h := (convex_closedBall (0 : X → ℝ) ‖z‖).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (x := 0) (y := z) (C := C * Real.exp (b * ‖z‖)) (fun y _ => hF.differentiable y)
      (fun y hy => (hCb y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left
          (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy) hb)) hc))
      (Metric.mem_closedBall_self (norm_nonneg z)) (by simp [Metric.mem_closedBall, dist_zero_right])
    simpa only [sub_zero] using h
  have hr : ‖z‖ ≤ Real.exp ‖z‖ :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hnorm := norm_add_le (F z - F 0) (F 0)
  rw [← Real.norm_eq_abs, show (b + 1) * ‖z‖ = b * ‖z‖ + ‖z‖ by ring, Real.exp_add]
  calc
    ‖F z‖ ≤ C * Real.exp (b * ‖z‖) * ‖z‖ + ‖F 0‖ := by
      rw [sub_add_cancel] at hnorm
      exact hnorm.trans (add_le_add hseg le_rfl)
    _ ≤ C * (Real.exp (b * ‖z‖) * Real.exp ‖z‖) +
        ‖F 0‖ * (Real.exp (b * ‖z‖) * Real.exp ‖z‖) := by
      rw [← mul_assoc C]
      exact add_le_add (mul_le_mul_of_nonneg_left hr (mul_nonneg hc (Real.exp_pos _).le))
        (le_mul_of_one_le_right (norm_nonneg _) (one_le_mul_of_one_le_of_one_le
          (Real.one_le_exp (mul_nonneg hb (norm_nonneg _))) (Real.one_le_exp (norm_nonneg _))))
    _ = _ := by ring

private noncomputable def tiltWeight (W F : (X → ℝ) → ℝ)
    (L : (X → ℝ) →L[ℝ] ((Y → ℝ) →L[ℝ] ℝ)) (ψ : Y → ℝ) (z : X → ℝ) : ℝ :=
  F z * Real.exp (L z ψ - W z)

omit [Fintype X] in
private theorem tilt_weight_deriv (W F : (X → ℝ) → ℝ)
    (L : (X → ℝ) →L[ℝ] ((Y → ℝ) →L[ℝ] ℝ)) (ψ : Y → ℝ) (z : X → ℝ) :
    HasFDerivAt (fun p => tiltWeight W F L p z) (tiltWeight W F L ψ z • L z) ψ := by
  simpa only [tiltWeight, smul_smul] using
    (((L z).hasFDerivAt (x := ψ)).sub_const (W z)).exp.const_mul (F z)

private theorem tilt_weight_bound (W F : (X → ℝ) → ℝ)
    (L : (X → ℝ) →L[ℝ] ((Y → ℝ) →L[ℝ] ℝ)) {K a R : ℝ} (hK : 0 ≤ K)
    (hF : ∀ z, ‖F z‖ ≤ K * Real.exp (a * ‖z‖)) (ψ : Y → ℝ) (hψ : ‖ψ‖ ≤ R) (z : X → ℝ) :
    ‖tiltWeight W F L ψ z‖ ≤ K * (Real.exp (-W z) * Real.exp ((a + ‖L‖ * R) * ‖z‖)) := by
  have hp : L z ψ ≤ (‖L‖ * R) * ‖z‖ := calc
    _ ≤ ‖L z ψ‖ := le_abs_self _
    _ ≤ ‖L z‖ * ‖ψ‖ := (L z).le_opNorm ψ
    _ ≤ (‖L‖ * ‖z‖) * R := mul_le_mul (L.le_opNorm z) hψ (norm_nonneg _) (by positivity)
    _ = _ := by ring
  rw [tiltWeight, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ (K * Real.exp (a * ‖z‖)) * Real.exp ((‖L‖ * R) * ‖z‖ - W z) :=
      mul_le_mul (hF z) (Real.exp_le_exp.mpr (sub_le_sub_right hp _)) (Real.exp_pos _).le
        (mul_nonneg hK (Real.exp_pos _).le)
    _ = _ := by rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, add_mul, Real.exp_add]; ring

/-- An exponential bound on the observable and all exponential moments of the
base weight give an integrable bound locally uniform in the tilt parameter. -/
private theorem tilt_weight_regular (W F : (X → ℝ) → ℝ)
    (L : (X → ℝ) →L[ℝ] ((Y → ℝ) →L[ℝ] ℝ)) (hW : Continuous W) (hF : HasExpGrowth F)
    (hexp : ∀ r : ℝ, Integrable (fun z => Real.exp (-W z) * Real.exp (r * ‖z‖))) :
    (∀ ψ, Integrable (tiltWeight W F L ψ)) ∧
    (∀ ψ, Integrable (fun z => tiltWeight W F L ψ z • L z)) ∧
    Continuous (fun ψ => ∫ z, tiltWeight W F L ψ z • L z) ∧
    ∀ ψ, HasFDerivAt (fun p => ∫ z, tiltWeight W F L p z)
      (∫ z, tiltWeight W F L ψ z • L z) ψ := by
  obtain ⟨hf, K, a, hK₀⟩ := hF
  let C := max K 0
  have hC : 0 ≤ C := le_max_right _ _
  have hb (z : X → ℝ) : ‖F z‖ ≤ C * Real.exp (a * ‖z‖) :=
    (hK₀ z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hc (ψ : Y → ℝ) : Continuous (tiltWeight W F L ψ) := by
    unfold tiltWeight
    fun_prop
  have hc' (ψ : Y → ℝ) : Continuous (fun z => tiltWeight W F L ψ z • L z) := by fun_prop
  have hi (ψ : Y → ℝ) : Integrable (tiltWeight W F L ψ) :=
    ((hexp (a + ‖L‖ * ‖ψ‖)).const_mul C).mono' (hc ψ).aestronglyMeasurable
      (ae_of_all _ (tilt_weight_bound W F L hC hb ψ le_rfl))
  let G (R : ℝ) (z : X → ℝ) :=
    (C * ‖L‖) * (Real.exp (-W z) * Real.exp ((a + ‖L‖ * R + 1) * ‖z‖))
  have hg (R : ℝ) : Integrable (G R) := (hexp _).const_mul _
  have hbd (ψ : Y → ℝ) {R : ℝ} (hψ : ‖ψ‖ ≤ R) (z : X → ℝ) :
      ‖tiltWeight W F L ψ z • L z‖ ≤ G R z := by
    have hz : ‖z‖ ≤ Real.exp ‖z‖ :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    rw [norm_smul]
    calc
      _ ≤ (C * (Real.exp (-W z) * Real.exp ((a + ‖L‖ * R) * ‖z‖))) *
          (‖L‖ * Real.exp ‖z‖) :=
        mul_le_mul (tilt_weight_bound W F L hC hb ψ hψ z)
          ((L.le_opNorm z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
          (norm_nonneg _) (by positivity)
      _ = G R z := by
        dsimp only [G]
        rw [show (a + ‖L‖ * R + 1) * ‖z‖ = (a + ‖L‖ * R) * ‖z‖ + ‖z‖ by ring,
          Real.exp_add]
        ring
  have hi' (ψ : Y → ℝ) : Integrable (fun z => tiltWeight W F L ψ z • L z) :=
    (hg ‖ψ‖).mono' (hc' ψ).aestronglyMeasurable (ae_of_all _ (hbd ψ le_rfl))
  refine ⟨hi, hi', continuous_iff_continuousAt.mpr fun ψ => ?_, fun ψ => ?_⟩
  · have hnear : ∀ᶠ p in 𝓝 ψ, ‖p‖ < ‖ψ‖ + 1 :=
      (continuous_norm.continuousAt : ContinuousAt (fun p : Y → ℝ => ‖p‖) ψ).eventually
        (gt_mem_nhds (lt_add_one _))
    exact continuousAt_of_dominated (Eventually.of_forall fun p => (hc' p).aestronglyMeasurable)
      (hnear.mono fun p hp => ae_of_all _ (hbd p hp.le)) (hg (‖ψ‖ + 1))
      (ae_of_all _ fun z => ((tilt_weight_deriv W F L ψ z).continuousAt.smul continuousAt_const))
  · have hnear : {p : Y → ℝ | ‖p‖ < ‖ψ‖ + 1} ∈ 𝓝 ψ :=
      (continuous_norm.continuousAt : ContinuousAt (fun p : Y → ℝ => ‖p‖) ψ).eventually
        (gt_mem_nhds (lt_add_one _))
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le hnear
      (Eventually.of_forall fun p => (hc p).aestronglyMeasurable) (hi ψ)
      (hc' ψ).aestronglyMeasurable
      (ae_of_all _ fun z p hp => hbd p (le_of_lt hp) z) (hg (‖ψ‖ + 1))
      (ae_of_all _ fun z p _ => tilt_weight_deriv W F L p z)

private theorem tilt_mean_eq (W : (X → ℝ) → ℝ) (A : X → Y → ℝ) (F : (X → ℝ) → ℝ) (ψ : Y → ℝ) :
    (∫ z, F z ∂gibbsLaw (tiltedPotential W A ψ)) =
      (∫ z, tiltWeight W F (tiltPairing A) ψ z) / (∫ z, tiltWeight W (fun _ => 1) (tiltPairing A) ψ z) := by
  rw [gibbsLaw, integral_tilted]
  have hw (z : X → ℝ) : -tiltedPotential W A ψ z = tiltPairing A z ψ - W z := by
    rw [tiltPotential_eq, neg_sub]
  rw [div_eq_mul_inv, ← integral_mul_const]
  simp only [hw, tiltWeight, one_mul, smul_eq_mul, div_eq_mul_inv]
  exact integral_congr_ae (ae_of_all _ fun z => by ring)

/-- Differentiate the normalised tilted density and use Helffer–Sjöstrand
for the covariance with the linear observable (paper, lines 1283 and 3861). -/
public theorem gibbsLawTiltGradient_of (_h1 : Phi44.JointCumulant.hasDerivWithinAt_family.Stmt)
    (h2 : Phi44.HelfferSjostrand.Covariance.Stmt) (h3 : Phi44.HSInverse.OfClassical.Stmt)
    (h4 : Phi44.GibbsLaw.ExpMoments.Stmt) : Phi44.GibbsLaw.TiltGradient.Stmt := by
  intro X Y _ _ _ _ W A c hc hW hH J hJ F hF
  let L := tiltPairing A
  let P := tiltedPotential W A
  have hr (ψ : Y → ℝ) : HasPolyHigherDerivs (P ψ) ∧ HessianGE c (P ψ) :=
    tilt_regular W A ψ hW hH
  have hm (ψ : Y → ℝ) := h4 X (P ψ) c hc ((hr ψ).1.contDiff.of_le (by simp)) (hr ψ).2
  obtain ⟨hdW, _, hexp⟩ := h4 X W c hc (hW.contDiff.of_le (by simp)) hH
  have hwexp (r : ℝ) : Integrable (fun z => Real.exp (-W z) * Real.exp (r * ‖z‖)) :=
    (integrable_tilted_iff hdW.1 _).mp (hexp r)
  have hg := tilt_expGrowth hF
  have hOne : HasExpGrowth (fun _ : X → ℝ => (1 : ℝ)) :=
    ⟨continuous_const, 1, 0, fun _ => by simp⟩
  obtain ⟨hFi, hF'i, hF'c, hFd⟩ := tilt_weight_regular W F L hW.contDiff.continuous hg hwexp
  obtain ⟨_, hZ'i, hZ'c, hZd⟩ := tilt_weight_regular W (fun _ => 1) L hW.contDiff.continuous hOne hwexp
  let N (ψ : Y → ℝ) := ∫ z, tiltWeight W F L ψ z
  let Z (ψ : Y → ℝ) := ∫ z, tiltWeight W (fun _ => 1) L ψ z
  let E (ψ : Y → ℝ) := ∫ z, F z ∂gibbsLaw (P ψ)
  have hZ (ψ : Y → ℝ) : 0 < Z ψ := by
    simpa only [Z, tiltWeight, one_mul, P, tiltPotential_eq, neg_sub, L] using (hm ψ).1.2
  have hE : E = fun ψ => N ψ / Z ψ := funext (tilt_mean_eq W A F)
  have hs : ContDiff ℝ 1 E := by
    rw [hE]
    exact (contDiff_one_iff_hasFDerivAt.mpr ⟨_, hF'c, hFd⟩).div
      (contDiff_one_iff_hasFDerivAt.mpr ⟨_, hZ'c, hZd⟩) (fun ψ => (hZ ψ).ne')
  refine ⟨fun ψ => (hm ψ).1, fun ψ => ?_, hs, fun ψ y => ?_⟩
  · apply (integrable_tilted_iff (hm ψ).1.1 F).mpr
    have he (z : X → ℝ) : Real.exp (-P ψ z) • F z = tiltWeight W F L ψ z := by
      change Real.exp (-tiltedPotential W A ψ z) • F z = _
      rw [tiltPotential_eq, neg_sub, tiltWeight, smul_eq_mul, mul_comm]
    simpa only [he] using hFi ψ
  let := (hm ψ).2.1
  let e : Y → ℝ := Pi.single y 1
  let B : (X → ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ e).comp L
  have hB (z : X → ℝ) : B z = L z e := rfl
  have hBg : HasExpGradient B :=
    ⟨B.differentiable, ‖B‖, 0, fun z => by rw [B.fderiv, zero_mul, Real.exp_zero, mul_one]⟩
  have hBp (x : X) (z : X → ℝ) : sitePartial x B z = A x y := by
    rw [sitePartial, B.fderiv, hB]
    simp [L, e, tiltPairing_apply, Pi.single_apply, ite_mul, mul_ite]
  let u (z : X → ℝ) (I : Fin 1 → X) := J ψ z (I 0) y
  have hInv : IsHSInverse (P ψ) (fun z I => sitePartial (I 0) B z) u :=
    (h3 X (P ψ) c hc (hr ψ).1 (hr ψ).2).2 1 _ u
      (fun I => ((hJ ψ).contDiff (I 0) y).of_le (by simp)) (fun I => (hJ ψ).memLp (I 0) y)
      (fun I => by simpa only [hBp] using (memLp_const (A (I 0) y) :
        MemLp (fun _ => A (I 0) y) 2 (gibbsLaw (P ψ))))
      (fun z I => ((hJ ψ).equation y z I).trans (hBp (I 0) z).symm)
  obtain ⟨hF₂, hB₂, _, hHS⟩ := (h2 X (P ψ) c hc (hr ψ).1 (hr ψ).2).2 F B hF hBg
  obtain ⟨hpair, hcov⟩ := hHS u hInv
  refine ⟨integrable_finsetSum _ (fun x _ => by simpa only [u, mul_comm] using hpair x), ?_⟩
  change sitePartial y E ψ = _
  rw [← show covariance F B (gibbsLaw (P ψ)) =
      ∫ z, ∑ x, J ψ z x y * sitePartial x F z ∂gibbsLaw (P ψ) by
        simpa only [u, mul_comm] using hcov]
  have hpath : HasDerivAt (fun t : ℝ => ψ + t • e) e 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (x := (0 : ℝ))).smul_const e).const_add ψ
  have atZero : ψ + (0 : ℝ) • e = ψ := by rw [zero_smul, add_zero]
  have hdE := ((hs.differentiable (by simp) ψ).hasFDerivAt).comp_hasDerivAt_of_eq 0 hpath atZero.symm
  have hdN := (hFd ψ).comp_hasDerivAt_of_eq 0 hpath atZero.symm
  have hdZ := (hZd ψ).comp_hasDerivAt_of_eq 0 hpath atZero.symm
  change HasDerivAt (fun t : ℝ => N (ψ + t • e))
    ((∫ z, tiltWeight W F L ψ z • L z) e) 0 at hdN
  change HasDerivAt (fun t : ℝ => Z (ψ + t • e))
    ((∫ z, tiltWeight W (fun _ => 1) L ψ z • L z) e) 0 at hdZ
  have hdQ := hdN.fun_div hdZ (by rw [atZero]; exact (hZ ψ).ne')
  simp only [atZero, ContinuousLinearMap.integral_apply (hF'i ψ),
    ContinuousLinearMap.integral_apply (hZ'i ψ), smul_apply, smul_eq_mul, ← hB] at hdQ
  have hpathEq : (fun t : ℝ => N (ψ + t • e) / Z (ψ + t • e)) =
      E ∘ (fun t : ℝ => ψ + t • e) := funext fun t => (congrFun hE (ψ + t • e)).symm
  rw [hpathEq] at hdQ
  have heq := hdE.unique hdQ
  change sitePartial y E ψ = _ at heq
  rw [heq, covariance_eq_sub hF₂ hB₂]
  have hFB : (∫ z, (F * B) z ∂gibbsLaw (P ψ)) =
      (∫ z, tiltWeight W F L ψ z * B z) / Z ψ := by
    rw [tilt_mean_eq]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [tiltWeight, L, Pi.mul_apply]; ring)
  have hBB : (∫ z, B z ∂gibbsLaw (P ψ)) =
      (∫ z, tiltWeight W (fun _ => 1) L ψ z * B z) / Z ψ := by
    rw [tilt_mean_eq]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [tiltWeight, L, one_mul]; ring)
  change _ = (∫ z, (F * B) z ∂gibbsLaw (P ψ)) - E ψ * (∫ z, B z ∂gibbsLaw (P ψ))
  rw [hFB, hBB, hE]
  field_simp [(hZ ψ).ne']

end Phi44.Proofs
