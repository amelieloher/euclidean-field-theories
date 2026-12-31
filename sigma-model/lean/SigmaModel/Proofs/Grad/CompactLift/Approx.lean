module

public import SigmaModel.Statements.Euclid.Inverse
public import SigmaModel.Proofs.Grad.CompactLift.L2
import SigmaModel.Proofs.Euclid.Core.SobolevCore
import SigmaModel.Proofs.Euclid.Gibbs.Normalize
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# GradCompactLift: smooth approximants of a local weak solution

A weak solution of the homogeneous vector equation of a smooth potential, with no
convexity. Its cutoffs are limits in `L²` of smooth compactly supported fields. This
enters the uniqueness of the response of P2:L3184–3188.
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace SigmaModel.GradCompactLift

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- Smoothness of all orders. -/
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The Gibbs weight. -/
@[expose] noncomputable def weight (b : ℝ) (W : EuclidCoords ι d → ℝ)
    (z : EuclidCoords ι d) : ℝ :=
  Real.exp (-b * W z)

/-- A locally square integrable weak solution of the homogeneous vector equation.
`D c a` is the weak derivative of the component `δ c` in the direction `a`. -/
structure HomSol (b : ℝ) (W : EuclidCoords ι d → ℝ)
    (δ : EuclidCoord ι d → EuclidCoords ι d → ℝ)
    (D : EuclidCoord ι d → EuclidCoord ι d → EuclidCoords ι d → ℝ) : Prop where
  pos : 0 < b
  smooth : ContDiff ℝ ∞ W
  memδ : ∀ c (χ : EuclidCoords ι d → ℝ), Continuous χ → HasCompactSupport χ →
    MemLp (fun z => χ z * δ c z) 2 volume
  memD : ∀ c a (χ : EuclidCoords ι d → ℝ), Continuous χ → HasCompactSupport χ →
    MemLp (fun z => χ z * D c a z) 2 volume
  weak : ∀ c a (ψ : EuclidCoords ι d → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∫ z, D c a z * ψ z = -∫ z, δ c z * Bg.coordDeriv a ψ z
  eq : ∀ v : EuclidCoord ι d → EuclidCoords ι d → ℝ, (∀ c, ContDiff ℝ ∞ (v c)) →
    (∀ c, HasCompactSupport (v c)) →
    ∫ z, weight b W z * (b⁻¹ * (∑ c, ∑ a, D c a z * Bg.coordDeriv a (v c) z) +
      ∑ c, ∑ a, Bg.coordDeriv a (Bg.coordDeriv c W) z * δ a z * v c z) = 0

theorem contDiff_coordDeriv {κ : Type*} [Fintype κ] [DecidableEq κ] {f : (κ → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (a : κ) : ContDiff ℝ ∞ (Bg.coordDeriv a f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem coordDeriv_mul {κ : Type*} [Fintype κ] [DecidableEq κ] {f g : (κ → ℝ) → ℝ}
    {z : κ → ℝ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (a : κ) :
    Bg.coordDeriv a (fun y => f y * g y) z =
      f z * Bg.coordDeriv a g z + Bg.coordDeriv a f z * g z := by
  unfold Bg.coordDeriv
  rw [(hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem coordDeriv_eq_zero_of_notMem {κ : Type*} [Fintype κ] [DecidableEq κ]
    {f : (κ → ℝ) → ℝ} {z : κ → ℝ} (h : z ∉ tsupport f) (a : κ) : Bg.coordDeriv a f z = 0 := by
  unfold Bg.coordDeriv
  rw [fderiv_of_notMem_tsupport ℝ h]
  simp

theorem hasCompactSupport_coordDeriv {κ : Type*} [Fintype κ] [DecidableEq κ]
    {f : (κ → ℝ) → ℝ} (hf : HasCompactSupport f) (a : κ) :
    HasCompactSupport (Bg.coordDeriv a f) :=
  hf.mono' fun z hz => by
    by_contra h
    exact hz (coordDeriv_eq_zero_of_notMem h a)

/-! ## The Gaussian reference potential -/

private noncomputable def gaussW (z : EuclidCoords ι d) : ℝ := ∑ a, z a * z a / 2

omit [DecidableEq ι] in
private theorem gaussW_smooth : ContDiff ℝ ∞ (gaussW (ι := ι) (d := d)) :=
  ContDiff.sum fun a _ => ((contDiff_apply ℝ ℝ a).mul (contDiff_apply ℝ ℝ a)).div_const 2

private theorem gaussW_deriv (a : EuclidCoord ι d) :
    Bg.coordDeriv a (gaussW (ι := ι) (d := d)) = fun z => z a := by
  funext z
  have h : HasFDerivAt (gaussW (ι := ι) (d := d))
      (∑ e, (z e) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) e) z := by
    have he : ∀ e : EuclidCoord ι d, HasFDerivAt (fun y : EuclidCoords ι d => y e * y e / 2)
        ((z e) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) e) z := by
      intro e
      have h1 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : EuclidCoord ι d => ℝ) e z
      have h2 := (h1.fun_mul h1).mul_const (1 / 2 : ℝ)
      refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun y => by ring)).congr_fderiv ?_
      ext y
      simp only [smul_apply, add_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul]
      ring
    exact HasFDerivAt.fun_sum fun e _ => he e
  change fderiv ℝ gaussW z (Pi.single a 1) = z a
  rw [h.fderiv]
  simp [Pi.single_apply]

private theorem gaussW_hess (z : EuclidCoords ι d) (a c : EuclidCoord ι d) :
    euclidHess gaussW z a c = if a = c then 1 else 0 := by
  unfold euclidHess
  rw [gaussW_deriv]
  unfold Bg.coordDeriv
  rw [(hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : EuclidCoord ι d => ℝ) a z).fderiv]
  simp [Pi.single_apply]

private theorem gaussW_potential : EuclidPotential (gaussW (ι := ι) (d := d)) 1 := by
  refine ⟨one_pos, ⟨gaussW_smooth, fun r => ?_⟩, fun z v => ?_, ⟨1, fun z a c => ?_⟩⟩
  · have hterm : ∀ a : EuclidCoord ι d, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ z : EuclidCoords ι d,
        ‖iteratedFDeriv ℝ r (fun y : EuclidCoords ι d => y a * y a / 2) z‖ ≤
          C * (1 + ‖z‖) ^ k := by
      intro a
      let L : EuclidCoords ι d →L[ℝ] ℝ := ContinuousLinearMap.proj a
      have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun y => by
        simpa [L] using norm_le_pi_norm y a
      have hLd : ∀ i z, ‖iteratedFDeriv ℝ i (fun y => L y) z‖ ≤ 1 + ‖z‖ := by
        intro i z
        match i with
        | 0 =>
          rw [norm_iteratedFDeriv_zero]
          exact (L.le_opNorm z).trans (by nlinarith [norm_nonneg z, hL])
        | i + 1 =>
          have h : fderiv ℝ (fun y => L y) = fun _ => L := funext fun _ => L.fderiv
          rw [← norm_iteratedFDeriv_fderiv, h]
          cases i with
          | zero => simpa using hL.trans (le_add_of_nonneg_right (norm_nonneg z))
          | succ i =>
            rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i)]
            simp only [Pi.zero_apply, norm_zero]
            positivity
      refine ⟨∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ), 2,
        Finset.sum_nonneg fun i _ => Nat.cast_nonneg _, fun z => ?_⟩
      have hm := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (A := ℝ) (N := (⊤ : ℕ∞))
        (L.contDiff (n := (⊤ : ℕ∞))) (L.contDiff (n := (⊤ : ℕ∞))) z (n := r)
        (by exact_mod_cast le_top)
      have h2 : (fun y : EuclidCoords ι d => y a * y a / 2) =
          fun y => (1 / 2 : ℝ) • (L y * L y) := by
        funext y
        simp [L]
        ring
      rw [h2, iteratedFDeriv_const_smul_apply' ((L.contDiff.mul L.contDiff).contDiffAt),
        norm_smul]
      have h3 : ‖(1 / 2 : ℝ)‖ ≤ 1 := by norm_num
      refine (mul_le_of_le_one_left (norm_nonneg _) h3).trans (hm.trans ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_assoc, sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hLd _ z) (hLd _ z) (norm_nonneg _) (by positivity)) (Nat.cast_nonneg _)
    choose C k hC h using hterm
    refine ⟨∑ a, C a, ∑ a, k a, Finset.sum_nonneg fun a _ => hC a, fun z => ?_⟩
    have hg : gaussW (ι := ι) (d := d) =
        fun y => ∑ a, (fun a (y : EuclidCoords ι d) => y a * y a / 2) a y := rfl
    have hs : iteratedFDeriv ℝ r (gaussW (ι := ι) (d := d)) z =
        ∑ a, iteratedFDeriv ℝ r (fun y : EuclidCoords ι d => y a * y a / 2) z := by
      rw [hg]
      exact iteratedFDeriv_fun_sum_apply (u := Finset.univ)
        (f := fun a (y : EuclidCoords ι d) => y a * y a / 2)
        (fun a _ => ((((contDiff_apply ℝ ℝ (n := ∞) a).mul
          (contDiff_apply ℝ ℝ a)).div_const 2).of_le (by exact_mod_cast le_top)).contDiffAt)
    rw [hs, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (h a z).trans ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _))
      (Finset.single_le_sum (fun i _ => Nat.zero_le (k i)) (Finset.mem_univ a))) (hC a)
  · simp [gaussW_hess, sq]
  · rw [gaussW_hess]
    split_ifs <;> norm_num

/-! ## Comparison of the reference law with Lebesgue measure -/

private theorem gauss_compare {b : ℝ} (hb : 0 < b) {K : Set (EuclidCoords ι d)}
    (hK : IsCompact K) :
    (∃ C : ℝ≥0∞, C ≠ (⊤ : ℝ≥0∞) ∧
      euclidLaw b (gaussW (ι := ι) (d := d)) ≤ C • (volume : Measure (EuclidCoords ι d))) ∧
    ∃ C : ℝ≥0∞, C ≠ (⊤ : ℝ≥0∞) ∧
      (volume.restrict K) ≤ C • euclidLaw b (gaussW (ι := ι) (d := d)) := by
  have hn := (EuclidNormalize.proof (ι := ι) d 1 b gaussW hb gaussW_potential)
  have hZ : 0 < euclidPartition b (gaussW (ι := ι) (d := d)) := hn.2.1
  have h0 : ∀ z : EuclidCoords ι d, 0 ≤ gaussW z := fun z =>
    Finset.sum_nonneg fun a _ => div_nonneg (mul_self_nonneg _) zero_le_two
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (gaussW_smooth (ι := ι) (d := d)).continuous.continuousOn
  constructor
  · refine ⟨ENNReal.ofReal (euclidPartition b (gaussW (ι := ι) (d := d)))⁻¹,
      ENNReal.ofReal_ne_top, ?_⟩
    unfold euclidLaw
    refine Measure.le_iff.mpr fun s hs => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    refine mul_le_mul_right ?_ _
    rw [withDensity_apply _ hs, ← setLIntegral_one]
    refine lintegral_mono fun z => ?_
    exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by nlinarith [h0 z]))
  · let c : ℝ≥0∞ := ENNReal.ofReal (euclidPartition b (gaussW (ι := ι) (d := d)))⁻¹ *
      ENNReal.ofReal (Real.exp (-b * M))
    have hc0 : c ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr (inv_pos.mpr hZ)).ne'
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hct : c ≠ (⊤ : ℝ≥0∞) :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    refine ⟨c⁻¹, ENNReal.inv_ne_top.mpr hc0, ?_⟩
    have h : c • volume.restrict K ≤ euclidLaw b (gaussW (ι := ι) (d := d)) := by
      refine Measure.le_iff.mpr fun s hs => ?_
      unfold euclidLaw
      simp only [c, Measure.smul_apply, smul_eq_mul]
      rw [mul_assoc]
      refine mul_le_mul_right ?_ _
      rw [withDensity_apply _ hs, Measure.restrict_apply hs, ← setLIntegral_const]
      refine (setLIntegral_mono' (hs.inter hK.measurableSet) fun z hz => ?_).trans
        (lintegral_mono_set inter_subset_left)
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have := hM z hz.2
      rw [Real.norm_of_nonneg (h0 z)] at this
      nlinarith
    calc volume.restrict K = c⁻¹ • (c • volume.restrict K) := by
          rw [smul_smul, ENNReal.inv_mul_cancel hc0 hct, one_smul]
      _ ≤ c⁻¹ • euclidLaw b gaussW := by
          refine Measure.le_iff.mpr fun s _ => ?_
          rw [Measure.smul_apply c⁻¹ (c • volume.restrict K), Measure.smul_apply c⁻¹]
          exact mul_le_mul_right (h s) _

/-! ## Approximants -/

/-- Smooth fields with one compact support which converge in `L²`, with their first
derivatives, to the cutoff of the solution. -/
theorem exists_approx {b : ℝ} {W : EuclidCoords ι d → ℝ}
    {δ : EuclidCoord ι d → EuclidCoords ι d → ℝ}
    {D : EuclidCoord ι d → EuclidCoord ι d → EuclidCoords ι d → ℝ} (h : HomSol b W δ D)
    {χ : EuclidCoords ι d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ w : ℕ → EuclidCoord ι d → EuclidCoords ι d → ℝ, ∃ K : Set (EuclidCoords ι d),
      IsCompact K ∧ tsupport χ ⊆ K ∧ (∀ n c, ContDiff ℝ ∞ (w n c)) ∧
      (∀ n c z, z ∉ K → w n c z = 0) ∧
      (∀ c, L2Tendsto volume (fun n => w n c) (fun z => χ z * δ c z)) ∧
      ∀ c a, L2Tendsto volume (fun n => Bg.coordDeriv a (w n c))
        (fun z => χ z * D c a z + Bg.coordDeriv a χ z * δ c z) := by
  classical
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : EuclidCoords ι d)
  let θ : ContDiffBump (0 : EuclidCoords ι d) :=
    ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  have hθ : ContDiff ℝ ∞ θ := θ.contDiff
  have hθc : HasCompactSupport θ := θ.hasCompactSupport
  have hθ1 : ∀ z ∈ tsupport χ, (θ : EuclidCoords ι d → ℝ) =ᶠ[𝓝 z] 1 := by
    intro z hz
    refine θ.eventuallyEq_one_of_mem_ball ?_
    exact Metric.closedBall_subset_ball (show R < |R| + 1 by linarith [le_abs_self R]) (hR hz)
  let K := tsupport θ ∪ tsupport χ
  have hK : IsCompact K := hθc.isCompact.union hc.isCompact
  have hχ' (a : EuclidCoord ι d) : Continuous (Bg.coordDeriv a χ) :=
    (contDiff_coordDeriv hχ a).continuous
  let u : EuclidCoords ι d → EuclidTensor ι d 1 := fun z A => χ z * δ (A 0) z
  let du : EuclidCoords ι d → EuclidIndex ι d 1 → EuclidCoord ι d → ℝ :=
    fun z A a => χ z * D (A 0) a z + Bg.coordDeriv a χ z * δ (A 0) z
  have hu (A : EuclidIndex ι d 1) : MemLp (fun z => u z A) 2 volume :=
    h.memδ (A 0) χ hχ.continuous hc
  have hdu (A : EuclidIndex ι d 1) (a : EuclidCoord ι d) :
      MemLp (fun z => du z A a) 2 volume :=
    (h.memD (A 0) a χ hχ.continuous hc).add
      (h.memδ (A 0) _ (hχ' a) (hasCompactSupport_coordDeriv hc a))
  obtain ⟨⟨C1, hC1, hle1⟩, ⟨C2, hC2, hle2⟩⟩ := gauss_compare (ι := ι) (d := d) h.pos hK
  have hn := (EuclidNormalize.proof (ι := ι) d 1 b gaussW h.pos gaussW_potential)
  have hZ : 0 < euclidPartition b (gaussW (ι := ι) (d := d)) := hn.2.1
  have hjet : EuclidWeakJet b (gaussW (ι := ι) (d := d)) u du := by
    refine ⟨fun A => (hu A).of_measure_le_smul hC1 hle1,
      fun A a => (hdu A a).of_measure_le_smul hC1 hle1, fun A a φ hφ => ?_⟩
    obtain ⟨hφs, hφc⟩ := hφ
    let ρ : EuclidCoords ι d → ℝ := fun z => Real.exp (-b * gaussW z)
    have hρs : ContDiff ℝ ∞ ρ := (contDiff_const.mul gaussW_smooth).exp
    have hφρ : ContDiff ℝ ∞ (fun z => φ z * ρ z) := hφs.mul hρs
    have hψ : ContDiff ℝ ∞ (fun z => χ z * (φ z * ρ z)) := hχ.mul hφρ
    have hψc : HasCompactSupport (fun z => χ z * (φ z * ρ z)) := hc.mul_right
    have hint : ∀ f : EuclidCoords ι d → ℝ, (∫ z, f z ∂euclidLaw b gaussW) =
        (euclidPartition b (gaussW (ι := ι) (d := d)))⁻¹ * ∫ z, f z * ρ z := by
      intro f
      have hm : Measurable (fun z : EuclidCoords ι d => ENNReal.ofReal (ρ z)) :=
        hρs.continuous.measurable.ennreal_ofReal
      change (∫ z, f z ∂(ENNReal.ofReal (euclidPartition b gaussW)⁻¹ •
        volume.withDensity (fun z => ENNReal.ofReal (ρ z)))) = _
      rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hm (by simp),
        ENNReal.toReal_ofReal (inv_nonneg.mpr hZ.le), smul_eq_mul]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [ρ, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, mul_comm]
    rw [hint, hint]
    congr 1
    have hρd : ∀ z, Bg.coordDeriv a ρ z = -b * z a * ρ z := by
      intro z
      have hg := ((gaussW_smooth (ι := ι) (d := d)).differentiable (by simp) z).hasFDerivAt
      have he := (hg.const_mul (-b)).exp
      change fderiv ℝ ρ z (Pi.single a 1) = _
      rw [he.fderiv]
      simp only [smul_apply, smul_eq_mul]
      rw [← Bg.coordDeriv, gaussW_deriv]
      simp only [ρ]
      ring
    have hgrad : ∀ z, euclidGrad gaussW z a = z a := fun z => by
      simp only [euclidGrad, gaussW_deriv]
    have hψd : ∀ z, Bg.coordDeriv a (fun z => χ z * (φ z * ρ z)) z =
        χ z * (Bg.coordDeriv a φ z * ρ z - b * z a * φ z * ρ z) +
          Bg.coordDeriv a χ z * (φ z * ρ z) := by
      intro z
      rw [coordDeriv_mul (hχ.differentiable (by simp) z) (hφρ.differentiable (by simp) z),
        coordDeriv_mul (hφs.differentiable (by simp) z) (hρs.differentiable (by simp) z), hρd]
      ring
    have hw := h.weak (A 0) a _ hψ hψc
    simp only [hψd] at hw
    have hsm : Continuous (fun z => Bg.coordDeriv a φ z * ρ z - b * z a * φ z * ρ z) :=
      ((contDiff_coordDeriv hφs a).continuous.mul hρs.continuous).sub
        (((continuous_const.mul (continuous_apply a)).mul hφs.continuous).mul hρs.continuous)
    have hsmc : HasCompactSupport
        (fun z => Bg.coordDeriv a φ z * ρ z - b * z a * φ z * ρ z) := by
      have h1 : HasCompactSupport (fun z => Bg.coordDeriv a φ z * ρ z) :=
        (hasCompactSupport_coordDeriv hφc a).mul_right
      have h2 : HasCompactSupport (fun z : EuclidCoords ι d => b * z a * φ z * ρ z) :=
        (hφc.mul_left).mul_right
      exact h1.sub h2
    have i1 : Integrable (fun z => D (A 0) a z * (χ z * (φ z * ρ z))) := by
      have := (h.memD (A 0) a χ hχ.continuous hc).integrable_mul
        (hφρ.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume)
          (hφc.mul_right (f' := ρ)))
      exact this.congr (Eventually.of_forall fun z => by simp only [Pi.mul_apply]; ring)
    have i2 : Integrable (fun z => δ (A 0) z *
        (χ z * (Bg.coordDeriv a φ z * ρ z - b * z a * φ z * ρ z))) := by
      have := (h.memδ (A 0) χ hχ.continuous hc).integrable_mul
        (hsm.memLp_of_hasCompactSupport (p := 2) (μ := volume) hsmc)
      exact this.congr (Eventually.of_forall fun z => by simp only [Pi.mul_apply]; ring)
    have i3 : Integrable (fun z => δ (A 0) z * (Bg.coordDeriv a χ z * (φ z * ρ z))) := by
      have := (h.memδ (A 0) _ (hχ' a) (hasCompactSupport_coordDeriv hc a)).integrable_mul
        (hφρ.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume)
          (hφc.mul_right (f' := ρ)))
      exact this.congr (Eventually.of_forall fun z => by simp only [Pi.mul_apply]; ring)
    have i4 : Integrable (fun z => Bg.coordDeriv a χ z * δ (A 0) z * (φ z * ρ z)) :=
      i3.congr (Eventually.of_forall fun z => by ring)
    have e1 : (∫ z, du z A a * φ z * ρ z) =
        (∫ z, D (A 0) a z * (χ z * (φ z * ρ z))) +
          ∫ z, δ (A 0) z * (Bg.coordDeriv a χ z * (φ z * ρ z)) := by
      rw [← integral_add i1 i3]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [du]
      ring
    have e2 : (∫ z, u z A * (b * euclidGrad gaussW z a * φ z - Bg.coordDeriv a φ z) * ρ z) =
        -∫ z, δ (A 0) z * (χ z * (Bg.coordDeriv a φ z * ρ z - b * z a * φ z * ρ z)) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [u, hgrad]
      ring
    rw [e1, e2, hw]
    have e3 : (∫ z, δ (A 0) z * (χ z * (Bg.coordDeriv a φ z * ρ z - b * z a * φ z * ρ z) +
        Bg.coordDeriv a χ z * (φ z * ρ z))) =
        (∫ z, δ (A 0) z * (χ z * (Bg.coordDeriv a φ z * ρ z - b * z a * φ z * ρ z))) +
          ∫ z, δ (A 0) z * (Bg.coordDeriv a χ z * (φ z * ρ z)) := by
      rw [← integral_add i2 i3]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      ring
    rw [e3]
    ring
  have hex : ∀ n : ℕ, ∃ v : EuclidCoords ι d → EuclidTensor ι d 1,
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      (∑ A, euclidLp (euclidLaw b gaussW) 2 (fun z => u z A - v z A)) +
        (∑ A, ∑ a, euclidLp (euclidLaw b gaussW) 2
          (fun z => du z A a - Bg.coordDeriv a (fun t => v t A) z)) < 1 / (n + 1 : ℝ) :=
    fun n => EuclidSobolevCore.proof d 1 1 b gaussW h.pos gaussW_potential u du hjet _
      (by positivity)
  choose v hv hvc hvn using hex
  have hvA (n : ℕ) (A : EuclidIndex ι d 1) : ContDiff ℝ ∞ (fun t => v n t A) :=
    (contDiff_apply ℝ ℝ A).comp (hv n)
  have hvAc (n : ℕ) (A : EuclidIndex ι d 1) : HasCompactSupport (fun t => v n t A) :=
    (hvc n).comp_left (g := fun y : EuclidTensor ι d 1 => y A) rfl
  -- convergence of a cut difference, from the reference norm
  have hmain : ∀ (f : ℕ → EuclidCoords ι d → ℝ), (∀ n, MemLp (f n) 2 volume) →
      (∀ n, euclidLp (euclidLaw b gaussW) 2 (f n) < 1 / (n + 1 : ℝ)) →
      ∀ (c : EuclidCoords ι d → ℝ), Continuous c → tsupport c ⊆ K →
      Tendsto (fun n => eLpNorm (fun z => c z * f n z) 2 volume) atTop (𝓝 0) := by
    intro f hf hsmall c hcc hcK
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcc.continuousOn
    let C := C2 ^ (1 / (2 : ℝ≥0∞)).toReal
    have hC : C ≠ (⊤ : ℝ≥0∞) := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hC2
    have hbound (n : ℕ) : eLpNorm (fun z => c z * f n z) 2 volume ≤
        ENNReal.ofReal M * (C * ENNReal.ofReal (1 / (n + 1 : ℝ))) := by
      have hsupp : Function.support (fun z => c z * f n z) ⊆ K := fun z hz =>
        hcK (subset_tsupport c (left_ne_zero_of_mul hz))
      have hm : AEStronglyMeasurable (fun z => c z * f n z) volume :=
        hcc.aestronglyMeasurable.mul (hf n).aestronglyMeasurable
      rw [← eLpNorm_restrict_eq_of_support_subset hm hsupp]
      have h1 : eLpNorm (fun z => c z * f n z) 2 (volume.restrict K) ≤
          ENNReal.ofReal M * eLpNorm (f n) 2 (volume.restrict K) := by
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          (hcc.aestronglyMeasurable.mul (hf n).aestronglyMeasurable.restrict) ?_ 2
        filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
        change ‖c z * f n z‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hM z hz) (norm_nonneg _)
      have h2 : eLpNorm (f n) 2 (volume.restrict K) ≤
          C * eLpNorm (f n) 2 (euclidLaw b gaussW) := by
        refine (eLpNorm_mono_measure _ hle2).trans ?_
        have hm' : MemLp (f n) 2 (euclidLaw b (gaussW (ι := ι) (d := d))) :=
          (hf n).of_measure_le_smul hC1 hle1
        rw [eLpNorm_smul_measure_of_ne_top (by simp : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) (f n) C2
          hm'.aestronglyMeasurable]
        exact le_of_eq (by simp [C, smul_eq_mul])
      have h3 : eLpNorm (f n) 2 (euclidLaw b gaussW) ≤ ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
        have hm : MemLp (f n) 2 (euclidLaw b (gaussW (ι := ι) (d := d))) :=
          (hf n).of_measure_le_smul hC1 hle1
        have h4 := hsmall n
        unfold euclidLp at h4
        rw [ENNReal.coe_ofNat] at h4
        rw [← ENNReal.ofReal_toReal
          (show eLpNorm (f n) 2 (euclidLaw b gaussW) ≠ (⊤ : ℝ≥0∞) from hm.ne)]
        exact ENNReal.ofReal_le_ofReal h4.le
      exact h1.trans (mul_le_mul_right (h2.trans (mul_le_mul_right h3 _)) _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => zero_le) hbound
    have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M)
      (ENNReal.Tendsto.const_mul (a := C) h0 (Or.inr hC)) (Or.inr ENNReal.ofReal_ne_top)
    simpa using h1
  have hvmem (n : ℕ) (A : EuclidIndex ι d 1) : MemLp (fun t => v n t A) 2 volume :=
    (hvA n A).continuous.memLp_of_hasCompactSupport (hvAc n A)
  have hdvmem (n : ℕ) (A : EuclidIndex ι d 1) (a : EuclidCoord ι d) :
      MemLp (Bg.coordDeriv a (fun t => v n t A)) 2 volume :=
    (contDiff_coordDeriv (hvA n A) a).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_coordDeriv (hvAc n A) a)
  have hsmall0 (n : ℕ) (A : EuclidIndex ι d 1) :
      euclidLp (euclidLaw b gaussW) 2 (fun z => v n z A - u z A) < 1 / (n + 1 : ℝ) := by
    have he : euclidLp (euclidLaw b gaussW) 2 (fun z => v n z A - u z A) =
        euclidLp (euclidLaw b gaussW) 2 (fun z => u z A - v n z A) :=
      congrArg ENNReal.toReal (eLpNorm_sub_comm _ _ _ _)
    rw [he]
    refine lt_of_le_of_lt ?_ (hvn n)
    refine le_add_of_le_of_nonneg (Finset.single_le_sum
      (f := fun A => euclidLp (euclidLaw b gaussW) 2 (fun z => u z A - v n z A))
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ A)) ?_
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hsmall1 (n : ℕ) (A : EuclidIndex ι d 1) (a : EuclidCoord ι d) :
      euclidLp (euclidLaw b gaussW) 2
        (fun z => Bg.coordDeriv a (fun t => v n t A) z - du z A a) < 1 / (n + 1 : ℝ) := by
    have he : euclidLp (euclidLaw b gaussW) 2
        (fun z => Bg.coordDeriv a (fun t => v n t A) z - du z A a) =
        euclidLp (euclidLaw b gaussW) 2
          (fun z => du z A a - Bg.coordDeriv a (fun t => v n t A) z) :=
      congrArg ENNReal.toReal (eLpNorm_sub_comm _ _ _ _)
    rw [he]
    refine lt_of_le_of_lt ?_ (hvn n)
    refine le_add_of_nonneg_of_le
      (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) ?_
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun A => ∑ a, euclidLp (euclidLaw b gaussW) 2
        (fun z => du z A a - Bg.coordDeriv a (fun t => v n t A) z))
      (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ A))
    exact Finset.single_le_sum
      (f := fun a => euclidLp (euclidLaw b gaussW) 2
        (fun z => du z A a - Bg.coordDeriv a (fun t => v n t A) z))
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ a)
  have hθK : tsupport θ ⊆ K := subset_union_left
  have hθ'K (a : EuclidCoord ι d) : tsupport (Bg.coordDeriv a θ) ⊆ K := by
    refine (closure_minimal ?_ (isClosed_tsupport _)).trans hθK
    intro z hz
    by_contra hz'
    exact hz (coordDeriv_eq_zero_of_notMem hz' a)
  have hθχ : ∀ z, θ z * χ z = χ z := by
    intro z
    by_cases hz : z ∈ tsupport χ
    · rw [(hθ1 z hz).self_of_nhds, Pi.one_apply, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have hθχ' : ∀ z a, θ z * Bg.coordDeriv a χ z = Bg.coordDeriv a χ z := by
    intro z a
    by_cases hz : z ∈ tsupport χ
    · rw [(hθ1 z hz).self_of_nhds, Pi.one_apply, one_mul]
    · rw [coordDeriv_eq_zero_of_notMem hz, mul_zero]
  have hθ'χ : ∀ z a, Bg.coordDeriv a θ z * χ z = 0 := by
    intro z a
    by_cases hz : z ∈ tsupport χ
    · have : Bg.coordDeriv a θ z = 0 := by
        unfold Bg.coordDeriv
        rw [(hθ1 z hz).fderiv_eq]
        simp [Pi.one_def]
      rw [this, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  refine ⟨fun n c z => θ z * v n z (fun _ => c), K, hK, subset_union_right,
    fun n c => hθ.mul (hvA n _), fun n c z hz => ?_, fun c => ?_, fun c a => ?_⟩
  · change θ z * _ = 0
    rw [image_eq_zero_of_notMem_tsupport fun hz' => hz (hθK hz'), zero_mul]
  · let A : EuclidIndex ι d 1 := fun _ => c
    refine ⟨fun n => (hθ.mul (hvA n A)).continuous.memLp_of_hasCompactSupport hθc.mul_right,
      h.memδ c χ hχ.continuous hc, ?_⟩
    have he : ∀ n, ((fun z => θ z * v n z A) - fun z => χ z * δ c z) =
        fun z => θ z * (v n z A - u z A) := by
      intro n
      funext z
      simp only [Pi.sub_apply, u, A, mul_sub, ← mul_assoc, hθχ]
    change Tendsto (fun n => eLpNorm ((fun z => θ z * v n z A) - fun z => χ z * δ c z) 2
      volume) atTop (𝓝 0)
    simp only [he]
    exact hmain _ (fun n => (hvmem n A).sub (hu A)) (fun n => hsmall0 n A) θ hθ.continuous hθK
  · let A : EuclidIndex ι d 1 := fun _ => c
    have hd (n : ℕ) : Bg.coordDeriv a (fun z => θ z * v n z A) =
        fun z => θ z * Bg.coordDeriv a (fun t => v n t A) z +
          Bg.coordDeriv a θ z * v n z A := by
      funext z
      exact coordDeriv_mul (hθ.differentiable (by simp) z)
        ((hvA n A).differentiable (by simp) z) a
    have hmem (n : ℕ) : MemLp (Bg.coordDeriv a (fun z => θ z * v n z A)) 2 volume :=
      (contDiff_coordDeriv (hθ.mul (hvA n A)) a).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_coordDeriv hθc.mul_right a)
    refine ⟨hmem, hdu A a, ?_⟩
    have he : ∀ n, (Bg.coordDeriv a (fun z => θ z * v n z A) -
        fun z => χ z * D c a z + Bg.coordDeriv a χ z * δ c z) =
        (fun z => θ z * (Bg.coordDeriv a (fun t => v n t A) z - du z A a)) +
          fun z => Bg.coordDeriv a θ z * (v n z A - u z A) := by
      intro n
      funext z
      rw [hd]
      simp only [Pi.sub_apply, Pi.add_apply, u, du, A]
      linear_combination (D c a z) * hθχ z + (δ c z) * hθχ' z a + (δ c z) * hθ'χ z a
    change Tendsto (fun n => eLpNorm (Bg.coordDeriv a (fun z => θ z * v n z A) -
      fun z => χ z * D c a z + Bg.coordDeriv a χ z * δ c z) 2 volume) atTop (𝓝 0)
    simp only [he]
    have t1 := hmain _ (fun n => (hdvmem n A a).sub (hdu A a)) (fun n => hsmall1 n A a) θ
      hθ.continuous hθK
    have t2 := hmain _ (fun n => (hvmem n A).sub (hu A)) (fun n => hsmall0 n A)
      (Bg.coordDeriv a θ) (contDiff_coordDeriv hθ a).continuous (hθ'K a)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using t1.add t2) (fun _ => zero_le) fun n => ?_
    exact eLpNorm_add_le (by norm_num)

end SigmaModel.GradCompactLift
