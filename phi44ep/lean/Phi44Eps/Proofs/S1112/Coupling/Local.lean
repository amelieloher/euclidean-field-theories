module

public import Phi44Eps.Proofs.S1112.Coupling.StarFun
import Phi44Eps.Proofs.S9.LatticeChain.Kernels
import Phi44Eps.Proofs.S7.Bounds.ProfileSums
import Phi44Eps.Proofs.S9.BackwardPath.HeatJet
import Phi44Eps.Proofs.S9.BackwardPath.HeatSums
import Phi44Eps.Proofs.S10.Lipschitz.Lattice
import Phi44Eps.Proofs.S10.LocalLimit.Pointwise
import Phi44Eps.Proofs.S18A.ToIsing.ShortLength
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The drift on the lattice through the functionals `dW_u`

Paper `paper/phi44eps.tex`, lines 3978–3990. For a random function `f` on `ℝ³` the drift of the lattice at `x`, for the field `y ↦ f(y/R)`, is
`α d_1 ∫∫ k^w(x/u) dW_u(f(s·))[q_{w,p}] dw dp` up to an error with moments `≤ C u^{-2} sup_z ‖f(z)‖_b`, `u = sR` (`nm_latB_sub_midB_le`). The error comes from the local limit theorem for the heat kernel.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ObsCoupling

open Phi44Eps.Proofs.LatticeChain Phi44Eps.Proofs.ObsInnovation Phi44Eps.Proofs.KernelNorm

/-- `dW_u(f)[q_{w,p}]` as a sum. -/
@[expose] noncomputable def runF (ε : ℝ) (g : ℝ≥0∞) (lam u : ℝ) (w p : Space) (f : Space → ℝ) : ℝ :=
  ∑' y, u ^ (-bexp ε) * qt w p (scaledSite u y) * meanAt ε g lam y (u, unitSource ε u f)

/-- The drift with `dW_u` in place of `dW_*`. -/
@[expose] noncomputable def midB (ε : ℝ) (g : ℝ≥0∞) (lam u : ℝ) (f : Space → ℝ) (z : Space) : ℝ :=
  alphaExp ε * cutMass ε 1 * ∫ c : Space × Space, halfKernel c.1 z * runF ε g lam u c.1 c.2 f

variable {ε lam R : ℝ} {g : ℝ≥0∞}

theorem measurable_runF (h : LatHyp ε g lam R) (u : ℝ) : Measurable fun x : (Space × Space) × (Space → ℝ) => runF ε g lam u x.1.1 x.1.2 x.2 := by
  refine Measurable.tsum fun y => ?_
  have h1 : Measurable fun x : (Space × Space) × (Space → ℝ) => qt x.1.1 x.1.2 (scaledSite u y) :=
    (continuous_qt.comp (continuous_id.prodMk continuous_const)).measurable.comp measurable_fst
  have h2 : Measurable fun x : (Space × Space) × (Space → ℝ) => ((u, unitSource ε u x.2) : ℝ × Field) := measurable_const.prodMk ((measurable_unitSource _ _).comp measurable_snd)
  have h3 := (measurable_meanAt h.small' h.param h.mass y).comp h2
  simp only [Function.comp_def] at h3
  exact (h1.const_mul _).mul h3

/-- The kernel `k` from the test functions. -/
private theorem integral_tsum_kernel (u a : ℝ) (m : Site → ℝ) (z : Space) (hfin : ∑' y, ENNReal.ofReal (spaceHeatKernel 1 (z - scaledSite u y)) * ‖m y‖ₑ ≠ ⊤) :
    ∫ c : Space × Space, halfKernel c.1 z * ∑' y, a * qt c.1 c.2 (scaledSite u y) * m y = a * ∑' y, spaceHeatKernel 1 (z - scaledSite u y) * m y := by
  have hk : Measurable fun c : Space × Space => halfKernel c.1 z := by
    have h3 := (Continuous.measurable continuous_halfKernel).comp (measurable_fst.prodMk measurable_const : Measurable fun c : Space × Space => ((c.1, z) : Space × Space))
    simp only [Function.comp_def] at h3
    exact h3
  have hq (y : Site) : Measurable fun c : Space × Space => qt c.1 c.2 (scaledSite u y) := (continuous_qt.comp (continuous_id.prodMk continuous_const)).measurable
  have hkq (y : Site) : Measurable fun c : Space × Space => halfKernel c.1 z * qt c.1 c.2 (scaledSite u y) := hk.mul (hq y)
  have hkq0 (y : Site) (c : Space × Space) : 0 ≤ halfKernel c.1 z * qt c.1 c.2 (scaledSite u y) := mul_nonneg (halfKernel_nonneg _ _) (qt_nonneg _ _ _)
  have h1 (y : Site) : ∫ c : Space × Space, halfKernel c.1 z * qt c.1 c.2 (scaledSite u y) = spaceHeatKernel 1 (z - scaledSite u y) := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (hkq0 y)) (hkq y).aestronglyMeasurable, lintegral_halfKernel_qt, ENNReal.toReal_ofReal (heatKernel_pos _).le]
  have e (c : Space × Space) : halfKernel c.1 z * ∑' y, a * qt c.1 c.2 (scaledSite u y) * m y = ∑' y, a * m y * (halfKernel c.1 z * qt c.1 c.2 (scaledSite u y)) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun y => by ring
  simp only [e]
  rw [integral_tsum fun y => ((hkq y).const_mul (a * m y)).aestronglyMeasurable, ← tsum_mul_left]
  · refine tsum_congr fun y => ?_
    rw [integral_const_mul, h1]
    ring
  · have e2 (y : Site) : ∫⁻ c : Space × Space, ‖a * m y * (halfKernel c.1 z * qt c.1 c.2 (scaledSite u y))‖ₑ = ‖a‖ₑ * (ENNReal.ofReal (spaceHeatKernel 1 (z - scaledSite u y)) * ‖m y‖ₑ) := by
      have e3 (c : Space × Space) : ‖a * m y * (halfKernel c.1 z * qt c.1 c.2 (scaledSite u y))‖ₑ = ‖a * m y‖ₑ * ENNReal.ofReal (halfKernel c.1 z * qt c.1 c.2 (scaledSite u y)) := by
        rw [enorm_mul, Real.enorm_of_nonneg (hkq0 y c)]
      simp only [e3]
      rw [lintegral_const_mul _ (hkq y).ennreal_ofReal, lintegral_halfKernel_qt, enorm_mul]
      ring
    simp only [e2, ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top enorm_ne_top hfin

private theorem heat_le (v : Space) : spaceHeatKernel 1 v ≤ 4 * Real.exp 5 * Real.exp (-‖v‖) := by
  have h := BackPath.jet_heat one_pos v (k := 0) (by norm_num)
  rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (heatKernel_pos v).le] at h
  simpa using h

/-- The source of the drift is `f(s·)` at the length `u = sR`. -/
private theorem source_eq (ε R s : ℝ) (hs : s ≠ 0) (f : Space → ℝ) : (s * R) ^ (-bexp ε) • (fun y : Site => f (scaledSite R y)) = unitSource ε (s * R) fun x => f (s • x) := by
  funext y
  simp only [Pi.smul_apply, smul_eq_mul, unitSource, scaledSite, smul_smul]
  rw [mul_inv, mul_inv_cancel_left₀ hs]
  rfl

private theorem latB_eq {u : ℝ} (hu : 0 < u) {s : ℝ} (hs : s ≠ 0) (hsu : s * R = u) (f : Space → ℝ) (x : Site) :
    latB ε g lam R s (fun y => f (scaledSite R y)) x =
      alphaExp ε * cutMass ε 1 * u ^ (-bexp ε) * ∑' y, u ^ 3 * smoothingKernel u (x - y) * meanAt ε g lam y (u, unitSource ε u fun x => f (s • x)) := by
  have e := source_eq ε R s hs f
  rw [hsu] at e
  rw [latB, hsu, e]
  have hdu : cutMass ε u = cutMass ε 1 * u ^ (-alphaExp ε) := by simp only [cutMass, Real.one_rpow]; ring
  have h1 : u ^ (-alphaExp ε) * u ^ bexp ε = u ^ (-bexp ε) * u ^ 3 := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_add hu, ← Real.rpow_add hu, bexp]
    congr 1
    push_cast
    ring
  have h2 (y : Site) : u ^ 3 * smoothingKernel u (x - y) * meanAt ε g lam y (u, unitSource ε u fun x => f (s • x)) = u ^ 3 * (smoothingKernel u (x - y) * meanAt ε g lam y (u, unitSource ε u fun x => f (s • x))) := by ring
  simp only [h2]
  rw [tsum_mul_left, hdu]
  linear_combination alphaExp ε * cutMass ε 1 * (∑' y, smoothingKernel u (x - y) * meanAt ε g lam y (u, unitSource ε u fun x => f (s • x))) * h1

private theorem scaled_sub (u : ℝ) (x y : Site) : scaledSite u x - scaledSite u y = scaledSite u (x - y) := by
  rw [scaledSite, scaledSite, scaledSite, Present.siteToSpace_sub, smul_sub]

/-- **The local limit theorem in the drift.** -/
theorem nm_latB_sub_midB_le : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {ε lam R : ℝ} {g : ℝ≥0∞}, LatHyp ε g lam R → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {b : ℝ}, 1 ≤ b →
    ∀ {f : Ω → Space → ℝ}, Measurable f → (∀ᵐ ω ∂P, ∀ s : ℝ, LinGrowth fun x => f ω (s • x)) → ∀ {K : ℝ≥0∞}, K ≠ ⊤ → (∀ z, nm P b (fun ω => ‖f ω z‖ₑ) ≤ K) → ∀ {s : ℝ}, 1 ≤ s → ∀ x : Site,
      nm P b (fun ω => ‖latB ε g lam R s (fun y => f ω (scaledSite R y)) x - midB ε g lam (s * R) (fun x => f ω (s • x)) (s⁻¹ • scaledSite R x)‖ₑ) ≤ C * ENNReal.ofReal ((s * R)⁻¹ ^ 2) * K := by
  obtain ⟨C₁, hC₁, h1⟩ := LocalLimit.exists_scaled_pointwise
  obtain ⟨C₂, hC₂, h2⟩ := BackPath.exists_tsum_exp_le
  refine ⟨ENNReal.ofReal (2 * C₁ * C₂), ENNReal.ofReal_ne_top, fun {ε lam R g} h {Ω} _ {P} _ {b} hb {f} hf hlin {K} hK hfK {s} hs x => ?_⟩
  have hb0 : 0 < b := one_pos.trans_le hb
  have hs0 : 0 < s := one_pos.trans_le hs
  have hR := h.one_le
  obtain ⟨u, hu⟩ : ∃ u, s * R = u := ⟨_, rfl⟩
  have hu1 : 1 ≤ u := hu ▸ one_le_mul_of_one_le_of_one_le hs hR
  have hRu : R ≤ u := hu ▸ le_mul_of_one_le_left (by linarith) hs
  have hu0 : 0 < u := by linarith
  have hx : s⁻¹ • scaledSite R x = scaledSite u x := by rw [scaledSite, scaledSite, smul_smul, ← hu, mul_inv]
  let k : Ω → Field := fun ω => unitSource ε u fun x => f ω (s • x)
  have hfs : Measurable fun ω => fun x : Space => f ω (s • x) := Measurable.of_eval fun x => (measurable_pi_apply (s • x)).comp hf
  have hk : Measurable k := (measurable_unitSource _ _).comp hfs
  have hc0 : 0 ≤ u ^ (-bexp ε) := Real.rpow_nonneg hu0.le _
  let m : Site → Ω → ℝ := fun y ω => meanAt ε g lam y (u, k ω)
  have hm (y : Site) : Measurable (m y) := (measurable_meanAt h.small' h.param h.mass y).comp (measurable_const.prodMk hk)
  -- the moments of the means
  have h3 (y : Site) : nm P b (fun ω => ‖m y ω‖ₑ) ≤ cutSusceptibility ε g lam u * (ENNReal.ofReal (u ^ (-bexp ε)) * K) := by
    have h4 := nm_meanAt_sub_le (P := P) h.small' h.param h.mass hu0 hb hk (measurable_const : Measurable fun _ : Ω => (0 : Field)) (hlin.mono fun ω hω => FixedLipschitz.isSource_unit hu0 (hω s))
      (.of_forall fun _ => zero_mem_linearSources) (δ := ENNReal.ofReal (u ^ (-bexp ε)) * K) (fun z => by
        have e (ω : Ω) : ‖k ω z - (0 : Field) z‖ₑ = ENNReal.ofReal (u ^ (-bexp ε)) * ‖f ω (s • scaledSite u z)‖ₑ := by
          change ‖u ^ (-bexp ε) * f ω (s • scaledSite u z) - 0‖ₑ = _
          rw [sub_zero, enorm_mul, Real.enorm_of_nonneg hc0]
        simp only [e]
        have hz : Measurable fun ω => ‖f ω (s • scaledSite u z)‖ₑ := ((measurable_pi_apply _).comp hf).enorm
        rw [nm_const_mul hb0 _ hz]
        exact mul_le_mul_right (hfK _) _) y
    simp only [meanAt_zero h.small' h.param hu0, sub_zero] at h4
    exact h4
  -- the sum of the exponentials
  have h5 : ∑' y : Site, ENNReal.ofReal (Real.exp (-‖scaledSite u x - scaledSite u y‖)) ≤ ENNReal.ofReal (C₂ * u ^ 3) := by
    have h6 := h2 u⁻¹ (inv_pos.2 hu0) (inv_le_one_of_one_le₀ hu1) (siteToSpace x)
    rw [inv_pow, inv_inv] at h6
    refine le_trans (le_of_eq (tsum_congr fun y => ?_)) h6
    rw [scaledSite, scaledSite, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu0.le)]
  have hE : nm P b (fun ω => ∑' y, ENNReal.ofReal (Real.exp (-‖scaledSite u x - scaledSite u y‖)) * ‖m y ω‖ₑ) ≤ ENNReal.ofReal (C₂ * u ^ 3) * (cutSusceptibility ε g lam u * (ENNReal.ofReal (u ^ (-bexp ε)) * K)) :=
    (nm_tsum_mul_le hb _ (fun y => (hm y).enorm) h3).trans (mul_le_mul_left h5 _)
  have hEm : Measurable fun ω => ∑' y, ENNReal.ofReal (Real.exp (-‖scaledSite u x - scaledSite u y‖)) * ‖m y ω‖ₑ := Measurable.tsum fun y => (hm y).enorm.const_mul _
  have hχ := cutSusceptibility_lt_top h.small' h.param h.mass hu0
  have hEt := ae_lt_top_of_nm hb0 hEm (hE.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hχ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.lt_top)))).ne
  have hd1 := cutMass_one_pos h.small'
  have hα := alphaExp_pos h.small.1
  set A : ℝ := alphaExp ε * cutMass ε 1 * u ^ (-bexp ε) with hA
  have hA0 : 0 ≤ A := by positivity
  -- the pointwise bound
  have hpt : ∀ᵐ ω ∂P, ‖latB ε g lam R s (fun y => f ω (scaledSite R y)) x - midB ε g lam (s * R) (fun x => f ω (s • x)) (s⁻¹ • scaledSite R x)‖ₑ ≤
      ENNReal.ofReal (A * (C₁ * u⁻¹ ^ 2)) * ∑' y, ENNReal.ofReal (Real.exp (-‖scaledSite u x - scaledSite u y‖)) * ‖m y ω‖ₑ := by
    filter_upwards [hEt] with ω hω
    have h7 : ∑' y, ENNReal.ofReal (spaceHeatKernel 1 (scaledSite u x - scaledSite u y)) * ‖m y ω‖ₑ ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 4 * Real.exp 5)) hω.ne) ?_
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun y => ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (heat_le _)) _
    have h8 : midB ε g lam u (fun x => f ω (s • x)) (scaledSite u x) = A * ∑' y, spaceHeatKernel 1 (scaledSite u x - scaledSite u y) * m y ω := by
      have h9 := integral_tsum_kernel u (u ^ (-bexp ε)) (fun y => m y ω) (scaledSite u x) h7
      rw [midB, hA, mul_assoc (alphaExp ε * cutMass ε 1), ← h9]
      rfl
    rw [hu, hx, h8, latB_eq hu0 hs0.ne' hu, ← hA, ← mul_sub, enorm_mul, Real.enorm_of_nonneg hA0, ENNReal.ofReal_mul hA0, mul_assoc]
    refine mul_le_mul_right ((enorm_tsum_sub_le _ _).trans ?_) _
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun y => ?_
    have h10 := h1 u hu1 (x - y)
    rw [← scaled_sub] at h10
    change ‖u ^ 3 * smoothingKernel u (x - y) * m y ω - spaceHeatKernel 1 (scaledSite u x - scaledSite u y) * m y ω‖ₑ ≤ _
    rw [← sub_mul, enorm_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.enorm_eq_ofReal_abs]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h10) _
  refine (nm_mono_ae hb0 hpt).trans ?_
  rw [nm_const_mul hb0 _ hEm]
  refine (mul_le_mul_right hE _).trans ?_
  -- the powers of `u`
  have hdu : cutMass ε u = cutMass ε 1 * u ^ (-alphaExp ε) := by simp only [cutMass, Real.one_rpow]; ring
  have hdu0 := cutMass_nonneg h.small' hu0
  have hp : A * (C₁ * u⁻¹ ^ 2) * (C₂ * u ^ 3) * u ^ (-bexp ε) = alphaExp ε * C₁ * C₂ * u⁻¹ ^ 2 * cutMass ε u := by
    have h1 : u ^ (-bexp ε) * u ^ 3 * u ^ (-bexp ε) = u ^ (-alphaExp ε) := by
      rw [← Real.rpow_natCast u 3, ← Real.rpow_add hu0, ← Real.rpow_add hu0, bexp]
      congr 1
      push_cast
      ring
    rw [hdu, hA]
    linear_combination alphaExp ε * cutMass ε 1 * C₁ * C₂ * u⁻¹ ^ 2 * h1
  have hα2 : alphaExp ε * C₁ * C₂ * u⁻¹ ^ 2 * (11 / 10) ≤ 2 * C₁ * C₂ * u⁻¹ ^ 2 := by
    have : alphaExp ε * (11 / 10) ≤ 2 := by unfold alphaExp; linarith [h.small.2]
    calc _ = alphaExp ε * (11 / 10) * (C₁ * C₂ * u⁻¹ ^ 2) := by ring
      _ ≤ 2 * (C₁ * C₂ * u⁻¹ ^ 2) := by gcongr
      _ = _ := by ring
  calc ENNReal.ofReal (A * (C₁ * u⁻¹ ^ 2)) * (ENNReal.ofReal (C₂ * u ^ 3) * (cutSusceptibility ε g lam u * (ENNReal.ofReal (u ^ (-bexp ε)) * K)))
      = ENNReal.ofReal (A * (C₁ * u⁻¹ ^ 2)) * ENNReal.ofReal (C₂ * u ^ 3) * ENNReal.ofReal (u ^ (-bexp ε)) * cutSusceptibility ε g lam u * K := by ring
    _ = ENNReal.ofReal (alphaExp ε * C₁ * C₂ * u⁻¹ ^ 2) * (ENNReal.ofReal (cutMass ε u) * cutSusceptibility ε g lam u) * K := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hp, ENNReal.ofReal_mul (by positivity)]
        ring
    _ = ENNReal.ofReal (alphaExp ε * C₁ * C₂ * u⁻¹ ^ 2 * runningMass ε g lam u) * K := by rw [ofReal_cutMass_mul h.small' h.param h.mass hu0, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (2 * C₁ * C₂ * u⁻¹ ^ 2) * K := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_trans ?_ hα2)) _
        exact mul_le_mul_of_nonneg_left (h.running u hRu) (by positivity)
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity), hu]

end Phi44Eps.Proofs.ObsCoupling
