module

public import SigmaModel.Statements.Stiff.Disk
public import SigmaModel.Proofs.Euclid.Gibbs.Normalize
public import SigmaModel.Proofs.Euclid.Covariance.Closed.EuclidWeightedCovariance
public import SigmaModel.Proofs.Stiff.DiskCovariance.Profiles
public import SigmaModel.Proofs.Stiff.DiskCovariance.Cutoff
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# u.clk.disk-covariance: `DiskCovariance.proof` (P2:L2784–2798)

The weighted covariance bound of the smooth wall potentials is applied to compactly supported
test functions. The wall index is removed first, by dominated convergence of the weighted
integrals, and then the cut-off of the test functions.
-/

public section

open MeasureTheory Set Filter SigmaModel.Compact SigmaModel.Stiff
open scoped Topology ENNReal NNReal

namespace SigmaModel.DiskCovariance

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

omit [Fintype ι] [DecidableEq ι] in
private theorem integral_weight (ν : Measure (EuclidCoords ι d)) {w : EuclidCoords ι d → ℝ}
    (hw : AEMeasurable w ν) {Z : ℝ} (hZ : 0 ≤ Z) (F : EuclidCoords ι d → ℝ) :
    ∫ z, F z ∂(ENNReal.ofReal Z⁻¹ • ν.withDensity (fun z => ENNReal.ofReal (Real.exp (w z)))) =
      Z⁻¹ * ∫ z, Real.exp (w z) * F z ∂ν := by
  have hm : AEMeasurable (fun z => ENNReal.ofReal (Real.exp (w z))) ν :=
    (Real.measurable_exp.comp_aemeasurable hw).ennreal_ofReal
  rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul₀ hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ENNReal.toReal_ofReal (inv_nonneg.2 hZ),
    smul_eq_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]

omit [Fintype ι] [DecidableEq ι] in
private theorem euclidLp_two {μ : Measure (EuclidCoords ι d)} [IsFiniteMeasure μ]
    {g : EuclidCoords ι d → EuclideanSpace ℝ (Fin d)} (hg : AEStronglyMeasurable g μ)
    {C : ℝ} (hC : ∀ᵐ z ∂μ, ‖g z‖ ≤ C) :
    euclidLp μ 2 g = Real.sqrt (∫ z, ‖g z‖^2 ∂μ) := by
  have h := (MemLp.of_bound hg C hC : MemLp g 2 μ).eLpNorm_eq_integral_rpow_norm
    two_ne_zero ENNReal.ofNat_ne_top
  unfold euclidLp
  rw [show ((2 : ℝ≥0) : ℝ≥0∞) = 2 from rfl, h, ENNReal.toReal_ofReal (by positivity)]
  simp [Real.sqrt_eq_rpow]

private theorem continuous_siteGrad {f : EuclidCoords ι d → ℝ}
    (hf : Bg.HasPolynomialJets f) (x : ι) :
    Continuous fun z => euclidSite (euclidGrad f z) x := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
  exact (hf.1.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The two sides of the covariance bound, written with integrals only. -/
private def Bound (K : ι → ι → ℝ) (b : ℝ) (μ : Measure (EuclidCoords ι d))
    (f h : EuclidCoords ι d → ℝ) : Prop :=
  b * |(∫ z, f z * h z ∂μ) - (∫ z, f z ∂μ) * (∫ z, h z ∂μ)| ≤
    ∑ x, ∑ y, K x y * Real.sqrt (∫ z, ‖euclidSite (euclidGrad f z) x‖^2 ∂μ) *
      Real.sqrt (∫ z, ‖euclidSite (euclidGrad h z) y‖^2 ∂μ)

private theorem bound_limit {K : ι → ι → ℝ} {b : ℝ} {μ : ℕ → Measure (EuclidCoords ι d)}
    {ν : Measure (EuclidCoords ι d)} {f h : ℕ → EuclidCoords ι d → ℝ}
    {f' h' : EuclidCoords ι d → ℝ} (hB : ∀ n, Bound K b (μ n) (f n) (h n))
    (hfh : Tendsto (fun n => ∫ z, f n z * h n z ∂μ n) atTop (𝓝 (∫ z, f' z * h' z ∂ν)))
    (hf : Tendsto (fun n => ∫ z, f n z ∂μ n) atTop (𝓝 (∫ z, f' z ∂ν)))
    (hh : Tendsto (fun n => ∫ z, h n z ∂μ n) atTop (𝓝 (∫ z, h' z ∂ν)))
    (hgf : ∀ x, Tendsto (fun n => ∫ z, ‖euclidSite (euclidGrad (f n) z) x‖^2 ∂μ n) atTop
      (𝓝 (∫ z, ‖euclidSite (euclidGrad f' z) x‖^2 ∂ν)))
    (hgh : ∀ x, Tendsto (fun n => ∫ z, ‖euclidSite (euclidGrad (h n) z) x‖^2 ∂μ n) atTop
      (𝓝 (∫ z, ‖euclidSite (euclidGrad h' z) x‖^2 ∂ν))) :
    Bound K b ν f' h' := by
  refine le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul (hfh.sub (hf.mul hh)).abs)
    (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => ?_) hB
  exact (tendsto_const_nhds.mul (hgf x).sqrt).mul (hgh y).sqrt

/-- Removal of the walls and of the cut-off, for potentials `Wn` increasing above `Wn 0`,
converging to `W` on the product of balls and to infinity outside it. -/
private theorem disk_of_walls [PseudoMetricSpace ι] {γ a M b ρ : ℝ} (hb : 0 < b) (hρ : 0 < ρ)
    {W : EuclidCoords ι d → ℝ} {Wn : ℕ → EuclidCoords ι d → ℝ}
    (hW : ∀ N, EuclidPotential (Wn N) γ ∧ ∃ B : ι → ι → ℝ, EuclidRange (Wn N) B a M)
    (hmono : ∀ N z, Wn 0 z ≤ Wn N z)
    {D : Set (EuclidCoords ι d)} (hD : D = {z | ∀ x, ‖euclidSite z x‖ < ρ})
    (hin : ∀ z ∈ D, ∀ᶠ N in atTop, Wn N z = W z)
    (hout : ∀ z ∉ D, Tendsto (fun N => Wn N z) atTop atTop)
    {μ : Measure (EuclidCoords ι d)}
    (hμ : μ = ENNReal.ofReal (∫ z in D, Real.exp (-b * W z))⁻¹ •
      (volume.restrict D).withDensity (fun z => ENNReal.ofReal (Real.exp (-b * W z)))) :
    IntegrableOn (fun z => Real.exp (-b * W z)) D ∧
    0 < (∫ z in D, Real.exp (-b * W z)) ∧ IsProbabilityMeasure μ ∧
    ∀ f h : EuclidCoords ι d → ℝ,
      ContDiffOn ℝ (↑(⊤ : ENat)) f D → ContDiffOn ℝ (↑(⊤ : ENat)) h D →
      (∃ C : ℝ, ∀ z ∈ D, |f z|+|h z| ≤ C ∧
        ∀ x, ‖euclidSite (euclidGrad f z) x‖+‖euclidSite (euclidGrad h z) x‖ ≤ C) →
      b * |euclidCov μ f h| ≤
        ∑ x, ∑ y, euclidKernel γ a M x y *
          euclidLp μ 2 (fun z => euclidSite (euclidGrad f z) x) *
          euclidLp μ 2 (fun z => euclidSite (euclidGrad h z) y) := by
  have hDo : IsOpen D := hD ▸ isOpen_productBall ρ
  have hDm : MeasurableSet D := hDo.measurableSet
  have h0D : (0 : EuclidCoords ι d) ∈ D := by
    rw [hD]
    intro x
    rw [show euclidSite (0 : EuclidCoords ι d) x = 0 from rfl, norm_zero]
    exact hρ
  have hcont : ∀ N, Continuous fun z => Real.exp (-b * Wn N z) := fun N =>
    Real.continuous_exp.comp (continuous_const.mul (hW N).1.2.1.1.continuous)
  have hle : ∀ N z, Real.exp (-b * Wn N z) ≤ Real.exp (-b * Wn 0 z) := fun N z =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left (hmono N z) (neg_nonpos.2 hb.le))
  have hint : Integrable fun z => Real.exp (-b * Wn 0 z) :=
    EuclidGibbs.density_integrable hb (hW 0).1
  -- The measurability and integrability of the limit weight.
  have hWm : AEMeasurable (fun z => -b * W z) (volume.restrict D) := by
    refine aemeasurable_of_tendsto_metrizable_ae atTop
      (f := fun N z => -b * Wn N z)
      (fun N => (continuous_const.mul (hW N).1.2.1.1.continuous).aemeasurable) ?_
    filter_upwards [ae_restrict_mem hDm] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hin z hz] with N hN
    rw [hN]
  have hWi : IntegrableOn (fun z => Real.exp (-b * W z)) D := by
    refine hint.integrableOn.mono'
      (Real.measurable_exp.comp_aemeasurable hWm).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hDm] with z hz
    obtain ⟨N, hN⟩ := (hin z hz).exists
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← hN]
    exact hle N z
  have hZ : 0 < ∫ z in D, Real.exp (-b * W z) := by
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ => Real.exp_nonneg _) hWi]
    have hs : Function.support (fun z => Real.exp (-b * W z)) = univ := by
      ext z
      simp [Real.exp_ne_zero]
    rw [hs, Measure.restrict_apply_univ]
    exact hDo.measure_pos volume ⟨0, h0D⟩
  have hμint : ∀ F : EuclidCoords ι d → ℝ, ∫ z, F z ∂μ =
      (∫ z in D, Real.exp (-b * W z))⁻¹ * ∫ z in D, Real.exp (-b * W z) * F z := fun F => by
    rw [hμ]
    exact integral_weight _ hWm hZ.le F
  have hμP : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [hμ, Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hWi
        (ae_of_all _ fun _ => Real.exp_nonneg _), ENNReal.ofReal_inv_of_pos hZ,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hZ).ne' ENNReal.ofReal_ne_top]
  have hμD : ∀ᵐ z ∂μ, z ∈ D := by
    rw [hμ]
    exact Measure.ae_smul_measure
      ((withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hDm)) _
  refine ⟨hWi, hZ, hμP, fun f h hf hh ⟨C, hC⟩ => ?_⟩
  -- The test functions.
  obtain ⟨K, hK⟩ := exists_tests ι d hρ
  have hmem : ∀ z : EuclidCoords ι d, (∀ x, ‖euclidSite z x‖ < ρ) → z ∈ D := fun z hz => by
    rw [hD]
    exact hz
  have happ : ∀ g : EuclidCoords ι d → ℝ, ContDiffOn ℝ (↑(⊤ : ENat)) g D →
      (∀ z ∈ D, |g z| ≤ C) → (∀ z ∈ D, ∀ x, ‖euclidSite (euclidGrad g z) x‖ ≤ C) →
      ∃ F : ℕ → EuclidCoords ι d → ℝ,
        (∀ n, Bg.HasPolynomialJets (F n)) ∧ (∀ n z, |F n z| ≤ C) ∧
        (∀ n z x, ‖euclidSite (euclidGrad (F n) z) x‖ ≤ K*C) ∧
        ∀ z ∈ D, ∀ᶠ n in atTop, F n =ᶠ[𝓝 z] g := by
    intro g hg hgC hgG
    obtain ⟨F, h1, h2, h3, h4⟩ :=
      hK g C (hD ▸ hg) (fun z hz => hgC z (hmem z hz)) (fun z hz => hgG z (hmem z hz))
    exact ⟨F, h1, h2, h3, fun z hz => h4 z (by rwa [hD] at hz)⟩
  obtain ⟨F, hFj, hFC, hFG, hFf⟩ := happ f hf
    (fun z hz => (le_add_of_nonneg_right (abs_nonneg _)).trans (hC z hz).1)
    (fun z hz x => (le_add_of_nonneg_right (norm_nonneg _)).trans ((hC z hz).2 x))
  obtain ⟨H, hHj, hHC, hHG, hHh⟩ := happ h hh
    (fun z hz => (le_add_of_nonneg_left (abs_nonneg _)).trans (hC z hz).1)
    (fun z hz x => (le_add_of_nonneg_left (norm_nonneg _)).trans ((hC z hz).2 x))
  -- The walls are removed for fixed test functions.
  have hwall : ∀ G : EuclidCoords ι d → ℝ, Continuous G → ∀ A : ℝ, (∀ z, |G z| ≤ A) →
      Tendsto (fun N => ∫ z, Real.exp (-b * Wn N z) * G z) atTop
        (𝓝 (∫ z in D, Real.exp (-b * W z) * G z)) := by
    intro G hG A hA
    rw [← integral_indicator hDm]
    refine tendsto_integral_of_dominated_convergence (fun z => Real.exp (-b * Wn 0 z) * A)
      (fun N => ((hcont N).mul hG).aestronglyMeasurable) (hint.mul_const A)
      (fun N => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
    · rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul (hle N z) (hA z) (norm_nonneg _) (Real.exp_nonneg _)
    · by_cases hz : z ∈ D
      · rw [indicator_of_mem hz]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hin z hz] with N hN
        rw [hN]
      · rw [indicator_of_notMem hz, ← zero_mul (G z)]
        refine (Real.tendsto_exp_atBot.comp ?_).mul_const (G z)
        exact (hout z hz).const_mul_atTop_of_neg (neg_neg_of_pos hb)
  have hlaw : ∀ G : EuclidCoords ι d → ℝ, Continuous G → ∀ A : ℝ, (∀ z, |G z| ≤ A) →
      Tendsto (fun N => ∫ z, G z ∂euclidLaw b (Wn N)) atTop (𝓝 (∫ z, G z ∂μ)) := by
    intro G hG A hA
    have h1 := hwall (fun _ => 1) continuous_const 1 (fun _ => by simp)
    simp only [mul_one] at h1
    rw [hμint G]
    refine ((h1.inv₀ hZ.ne').mul (hwall G hG A hA)).congr fun N => ?_
    refine (integral_weight volume
      (continuous_const.mul (hW N).1.2.1.1.continuous).aemeasurable ?_ G).symm
    exact integral_nonneg fun _ => Real.exp_nonneg _
  have hsq : ∀ g : EuclidCoords ι d → ℝ, (∀ z x, ‖euclidSite (euclidGrad g z) x‖ ≤ K*C) →
      ∀ z x, |‖euclidSite (euclidGrad g z) x‖^2| ≤ (K*C)^2 := by
    intro g hg z x
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hg z x) 2
  have hmul : ∀ n z, |F n z * H n z| ≤ C * C := by
    intro n z
    rw [abs_mul]
    exact mul_le_mul (hFC n z) (hHC n z) (abs_nonneg _) ((abs_nonneg _).trans (hFC n z))
  have hcut : ∀ n, Bound (euclidKernel γ a M) b μ (F n) (H n) := by
    intro n
    have hcF := (hFj n).1.continuous
    have hcH := (hHj n).1.continuous
    refine bound_limit (μ := fun N => euclidLaw b (Wn N)) (f := fun _ => F n)
      (h := fun _ => H n) (fun N => ?_)
      (hlaw _ (hcF.mul hcH) _ (hmul n)) (hlaw _ hcF _ (hFC n)) (hlaw _ hcH _ (hHC n))
      (fun x => hlaw _ ((continuous_siteGrad (hFj n) x).norm.pow 2) _
        (fun z => hsq _ (hFG n) z x))
      (fun x => hlaw _ ((continuous_siteGrad (hHj n) x).norm.pow 2) _
        (fun z => hsq _ (hHG n) z x))
    obtain ⟨B, hB⟩ := (hW N).2
    have := EuclidGibbs.law_probability (EuclidGibbs.density_integrable hb (hW N).1)
    have h1 := EuclidWeightedCovariance.proof d γ a M b (Wn N) (F n) (H n) B hb (hW N).1 hB
      (hFj n) (hHj n)
    have hlp : ∀ g : EuclidCoords ι d → ℝ, Bg.HasPolynomialJets g →
        (∀ z x, ‖euclidSite (euclidGrad g z) x‖ ≤ K*C) → ∀ x,
        euclidLp (euclidLaw b (Wn N)) 2 (fun z => euclidSite (euclidGrad g z) x) =
          Real.sqrt (∫ z, ‖euclidSite (euclidGrad g z) x‖^2 ∂euclidLaw b (Wn N)) :=
      fun g hg hgC x => euclidLp_two (continuous_siteGrad hg x).aestronglyMeasurable
        (ae_of_all _ fun z => hgC z x)
    simp only [euclidCov, hlp _ (hFj n) (hFG n), hlp _ (hHj n) (hHG n)] at h1
    exact h1
  -- The cut-off is removed under the disk law.
  have hcutlim : ∀ (G : ℕ → EuclidCoords ι d → ℝ) (G' : EuclidCoords ι d → ℝ),
      (∀ n, Continuous (G n)) → ∀ A : ℝ, (∀ n z, |G n z| ≤ A) →
      (∀ᵐ z ∂μ, Tendsto (fun n => G n z) atTop (𝓝 (G' z))) →
      Tendsto (fun n => ∫ z, G n z ∂μ) atTop (𝓝 (∫ z, G' z ∂μ)) :=
    fun G G' hG A hA hlim => tendsto_integral_of_dominated_convergence (fun _ => A)
      (fun n => (hG n).aestronglyMeasurable) (integrable_const A)
      (fun n => ae_of_all _ fun z => hA n z) hlim
  have hval : ∀ (G : ℕ → EuclidCoords ι d → ℝ) (g : EuclidCoords ι d → ℝ),
      (∀ z ∈ D, ∀ᶠ n in atTop, G n =ᶠ[𝓝 z] g) →
      ∀ᵐ z ∂μ, Tendsto (fun n => G n z) atTop (𝓝 (g z)) := by
    intro G g hG
    filter_upwards [hμD] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hG z hz] with n hn
    exact hn.self_of_nhds.symm
  have hgrad : ∀ (G : ℕ → EuclidCoords ι d → ℝ) (g : EuclidCoords ι d → ℝ),
      (∀ z ∈ D, ∀ᶠ n in atTop, G n =ᶠ[𝓝 z] g) → ∀ x,
      ∀ᵐ z ∂μ, Tendsto (fun n => euclidSite (euclidGrad (G n) z) x) atTop
        (𝓝 (euclidSite (euclidGrad g z) x)) := by
    intro G g hG x
    filter_upwards [hμD] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hG z hz] with n hn
    have he : euclidGrad (G n) z = euclidGrad g z := by
      funext c
      simp only [euclidGrad, Bg.coordDeriv, hn.fderiv_eq]
    rw [he]
  have hfin : Bound (euclidKernel γ a M) b μ f h :=
    bound_limit (μ := fun _ => μ) (f := F) (h := H) hcut
      (hcutlim _ _ (fun n => (hFj n).1.continuous.mul (hHj n).1.continuous) _ hmul
        (by
          filter_upwards [hval F f hFf, hval H h hHh] with z h1 h2
          exact h1.mul h2))
      (hcutlim _ _ (fun n => (hFj n).1.continuous) _ hFC (hval F f hFf))
      (hcutlim _ _ (fun n => (hHj n).1.continuous) _ hHC (hval H h hHh))
      (fun x => hcutlim _ _ (fun n => (continuous_siteGrad (hFj n) x).norm.pow 2) _
        (fun n z => hsq _ (hFG n) z x)
        (by
          filter_upwards [hgrad F f hFf x] with z hz
          exact hz.norm.pow 2))
      (fun x => hcutlim _ _ (fun n => (continuous_siteGrad (hHj n) x).norm.pow 2) _
        (fun n z => hsq _ (hHG n) z x)
        (by
          filter_upwards [hgrad H h hHh x] with z hz
          exact hz.norm.pow 2))
  have hlp : ∀ (G : ℕ → EuclidCoords ι d → ℝ) (g : EuclidCoords ι d → ℝ),
      (∀ n, Bg.HasPolynomialJets (G n)) → (∀ z ∈ D, ∀ᶠ n in atTop, G n =ᶠ[𝓝 z] g) →
      (∀ z ∈ D, ∀ x, ‖euclidSite (euclidGrad g z) x‖ ≤ C) → ∀ x,
      euclidLp μ 2 (fun z => euclidSite (euclidGrad g z) x) =
        Real.sqrt (∫ z, ‖euclidSite (euclidGrad g z) x‖^2 ∂μ) := by
    intro G g hGj hG hgC x
    refine euclidLp_two (C := C) (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (continuous_siteGrad (hGj n) x).aestronglyMeasurable) (hgrad G g hG x)) ?_
    filter_upwards [hμD] with z hz using hgC z hz x
  have hlpf := hlp F f hFj hFf
    (fun z hz x => (le_add_of_nonneg_right (norm_nonneg _)).trans ((hC z hz).2 x))
  have hlph := hlp H h hHj hHh
    (fun z hz x => (le_add_of_nonneg_left (norm_nonneg _)).trans ((hC z hz).2 x))
  simp only [euclidCov, hlpf, hlph]
  exact hfin

end SigmaModel.DiskCovariance

namespace SigmaModel

open DiskCovariance

/-- u.clk.disk-covariance, P2:L2784–2798. -/
theorem DiskCovariance.proof : DiskCovariance.Stmt := by
  intro ι _ _ _ d tests ht hρ hσ b γ a M hb _ _ _ radial penCut wallCut G S ext _
    put G₀ W Wn hW
  have hσ0 : 0 < tests.σ := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := ht
    exact h
  have hWn : ∀ N z, Wn N z = G₀ z +
      ∑ x : S, wallSite tests radial penCut wallCut b N (euclidSite z x) := fun _ _ => rfl
  have h := disk_of_walls (γ := γ) (a := a) (M := M) hb (diskRadius_pos hσ0 hσ) (W := W)
    (Wn := Wn) hW
    (fun N z => by
      rw [hWn, hWn]
      exact add_le_add le_rfl (Finset.sum_le_sum fun x _ => wallSite_zero_le ht hb N _))
    (D := diskDomain tests.σ) rfl
    (fun z hz => by
      have hs : ∀ᶠ N in atTop, ∀ x : S,
          wallSite tests radial penCut wallCut b N (euclidSite z x) =
            diskSite tests b (euclidSite z x) :=
        eventually_all.2 fun x => wallSite_eventually ht hσ hρ (hz x)
      filter_upwards [hs] with N hN
      rw [hWn]
      exact congrArg (G₀ z + ·) (Finset.sum_congr rfl fun x _ => hN x))
    (fun z hz => by
      obtain ⟨x, hx⟩ : ∃ x : S, diskRadius tests.σ ≤ ‖euclidSite z x‖ := by
        simpa [diskDomain] using hz
      have h1 := wallSite_tendsto (radial := radial) (penCut := penCut) (wallCut := wallCut)
        ht hb hσ hρ hx
      refine tendsto_atTop_mono (fun N => ?_) (tendsto_atTop_add_const_left atTop
        (G₀ z + ∑ y ∈ Finset.univ.erase x,
          wallSite tests radial penCut wallCut b 0 (euclidSite z y)) h1)
      rw [hWn, ← Finset.sum_erase_add _ _ (Finset.mem_univ x), add_assoc]
      exact add_le_add le_rfl (add_le_add
        (Finset.sum_le_sum fun y _ => wallSite_zero_le ht hb N _) le_rfl))
    (μ := diskLaw tests.σ b W) rfl
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, h3, fun f g _ _ hf hg hC => h4 f g hf hg hC⟩

end SigmaModel
