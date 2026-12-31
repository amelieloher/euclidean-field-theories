module

public import Phi44Eps.Statements.S9.BackwardPath
public import Phi44Eps.Proofs.S9.BackwardPath.Spectrum
public import Phi44Eps.Proofs.S9.BackwardPath.Blend
import Phi44Eps.Proofs.S9.BackwardPath.Differences
import Phi44Eps.Proofs.S9.BackwardPath.WeightedSup
import Phi44Eps.Proofs.S9.Size.GaussianLaw
import Phi44Eps.Proofs.Foundations.SmoothNoise.Targets
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The noise of the backward path at one length scale

Let `M_v`, `v ∈ [a,R]`, be the noise and `h ∈ [a,R]`. In the coordinates `x/h`, with the factor `h^{(3+α)/2}`, the derivatives of order at most two of `M_v`, simultaneously for all `v ∈ [h,R]`, are at most `T(1 + |z - b'|)`, where the
moments of `T` have absolute bounds. On `ℝ³` the noise itself has a smooth version (`scaleBound_space`). On `ℤ³` it has the law of the restriction of a smooth Gaussian field, so its differences have the bounds, and the
interpolation `blend 0` turns them into bounds of derivatives (`scaleBound_site`). See `paper/phi44eps.tex`, lines 3232 and 3240.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Phi44Eps.Proofs.BackPath

variable {X Ω : Type} [MeasurableSpace Ω]

/-- The bound of the noise at the length `h`, with the extension `E` to functions on `ℝ³` and the centre `b'`. -/
@[expose] def ScaleBound (E : (X → ℝ) → Space → ℝ) (ε R : ℝ) (C : ℕ → ℝ) (M : Ω → ℝ → X → ℝ) (P : Measure Ω) (h : ℝ) (b' : Space) : Prop :=
  ∃ T : Ω → ℝ≥0∞, Measurable T ∧ (∀ p, 4 ≤ p → ∫⁻ ω, T ω ^ p ∂P ≤ ENNReal.ofReal (C p)) ∧
    ∀ᵐ ω ∂P, ∀ v ∈ Icc h R, ∀ k ≤ 2, ∀ z, ENNReal.ofReal ‖iteratedFDeriv ℝ k (fun z => h ^ ((3 + alphaExp ε) / 2) * E (M ω v) (h • z)) z‖ ≤ T ω * ENNReal.ofReal (1 + ‖z - b'‖)

/-! ### The rescaled process -/

section Scaled

variable {pos : X → Space} {K : ℝ → X → X → ℝ} {ε a R h : ℝ} {σ : Space → ℝ} {S : Set Space} {M : Ω → ℝ → X → ℝ} {P : Measure Ω}

private theorem length_mem (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hh : 0 < h) (hah : a ≤ h) (hR : h ≤ R) {t : ℝ} (ht : t ∈ Icc 0 (timeAt ε h R)) : lengthAt ε h t ∈ Icc a R := by
  have h1 := lengthAt_mem hε hh hR ht
  exact ⟨hah.trans h1.1, h1.2⟩

private theorem scaled_gaussian (hN : IsGaussianNoise (Icc a R) (fun r r' x y => ∫ u in (max r r')..R, K u x y) (fun r ω => M ω r) P) (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hh : 0 < h) (hah : a ≤ h) (hR : h ≤ R) :
    IsGaussianProcess (fun (i : Icc 0 (timeAt ε h R) × X) ω => h ^ ((3 + alphaExp ε) / 2) * M ω (lengthAt ε h i.1) i.2) P :=
  (hN.gaussian.comp_right fun i : Icc 0 (timeAt ε h R) × X => ((⟨lengthAt ε h i.1, length_mem hε hh hah hR i.1.2⟩, i.2) : Icc a R × X)).smul fun _ => h ^ ((3 + alphaExp ε) / 2)

private theorem scaled_mean (hN : IsGaussianNoise (Icc a R) (fun r r' x y => ∫ u in (max r r')..R, K u x y) (fun r ω => M ω r) P) (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hh : 0 < h) (hah : a ≤ h) (hR : h ≤ R)
    {t : ℝ} (ht : t ∈ Icc 0 (timeAt ε h R)) (x : X) : ∫ ω, h ^ ((3 + alphaExp ε) / 2) * M ω (lengthAt ε h t) x ∂P = 0 := by
  rw [integral_const_mul, hN.mean_zero _ (length_mem hε hh hah hR ht) x, mul_zero]

private theorem scaled_cov (hN : IsGaussianNoise (Icc a R) (fun r r' x y => ∫ u in (max r r')..R, K u x y) (fun r ω => M ω r) P) (hK : IsSpectral pos K ε a R σ S) (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hh : 0 < h) (hah : a ≤ h) (hR : h ≤ R)
    {t t' : ℝ} (ht : t ∈ Icc 0 (timeAt ε h R)) (ht' : t' ∈ Icc 0 (timeAt ε h R)) (x y : X) :
    ∫ ω, h ^ ((3 + alphaExp ε) / 2) * M ω (lengthAt ε h t) x * (h ^ ((3 + alphaExp ε) / 2) * M ω (lengthAt ε h t') y) ∂P = spectralNoiseCov volume (density ε h σ S) (timeAt ε h R) (t, h⁻¹ • pos x) (t', h⁻¹ • pos y) := by
  have h1 := length_mem hε hh hah hR ht
  have h2 := length_mem hε hh hah hR ht'
  rw [spectralNoiseCov_eq hK hε hh hah hR ht ht', ← hN.covariance _ h1 _ h2 x y, covariance]
  simp only [hN.mean_zero _ h1, hN.mean_zero _ h2, sub_zero]
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun ω => by ring)

private theorem continuousOn_lengthAt (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hh : 0 < h) (hR : h ≤ R) : ContinuousOn (lengthAt ε h) (Icc 0 (timeAt ε h R)) := fun _ ht =>
  (hasDerivAt_lengthAt hε (ht.2.trans_lt (timeAt_lt_one hh (hh.trans_le hR)))).continuousAt.continuousWithinAt

end Scaled

private theorem exists_dense_time {b : ℝ} (hb : 0 ≤ b) : ∃ τ : ℕ → Icc 0 b, DenseRange τ :=
  have : Nonempty (Icc 0 b) := ⟨⟨0, le_rfl, hb⟩⟩
  ⟨_, TopologicalSpace.denseRange_denseSeq _⟩

/-! ### The noise on `ℝ³` -/

/-- **The noise on `ℝ³` at one length.** -/
theorem scaleBound_space : ∃ C : ℕ → ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → ℝ → Space → ℝ} {K : ℝ → Space → Space → ℝ} {ε a R : ℝ} {σ : Space → ℝ} {S : Set Space}, IsSpectral (fun x => x) K ε a R σ S → ε ∈ Icc (0 : ℝ) (1 / 5) →
    IsGaussianNoise (Icc a R) (fun r r' x y => ∫ u in (max r r')..R, K u x y) (fun r ω => M ω r) P → (∀ᵐ ω ∂P, ContinuousOn (fun p : ℝ × Space => M ω p.1 p.2) (Icc a R ×ˢ univ)) →
    ∀ h, 0 < h → a ≤ h → h ≤ R → ∀ b', ScaleBound (fun g => g) ε R C M P h b' := by
  obtain ⟨C₀, hC₀⟩ := smoothNoiseVersion momentBound 1
  obtain ⟨C, hC⟩ := exists_weightedSup C₀
  refine ⟨C, fun {Ω} _ {P M K ε a R σ S} hK hε hN hT h hh hah hR b' => ?_⟩
  have hP : IsProbabilityMeasure P := hN.gaussian.isProbabilityMeasure
  have hR0 := hh.trans_le hR
  have hb0 : 0 ≤ timeAt ε h R := (timeAt_mem hε hh ⟨hR, le_rfl⟩).1
  have hb1 := timeAt_lt_one (ε := ε) hh hR0
  set c := h ^ ((3 + alphaExp ε) / 2) with hcdef
  let M₀ : Ω → ℝ → Space → ℝ := fun ω t z => c * M ω (lengthAt ε h t) (h • z)
  obtain ⟨M', hm, hae, hs, hct, hmom, -⟩ := hC₀ 0 (timeAt ε h R) hb0 (by linarith) volume (density ε h σ S) (measurable_density hK) (density_nonneg hε) (fun u hu k => integral_density_le hK hε hh hR hu k) Ω P M₀
    ((scaled_gaussian hN hε hh hah hR).comp_right fun i : Icc 0 (timeAt ε h R) × Space => (i.1, h • i.2)) (fun r hr z => scaled_mean hN hε hh hah hR hr _) fun i j hi hj => by
      have := scaled_cov hN hK hε hh hah hR hi hj (h • i.2) (h • j.2)
      simpa only [inv_smul_smul₀ hh.ne'] using this
  obtain ⟨T, hTm, hTp, hTb⟩ := hC P M' 0 (timeAt ε h R) hb0 hm (fun ω r hr => hs ω r hr 2) hct hmom b'
  refine ⟨T, hTm, hTp, ?_⟩
  obtain ⟨τ, hτ⟩ := exists_dense_time hb0
  filter_upwards [hT, ae_all_iff.2 fun n : ℕ => ae_all_iff.2 fun j : ℕ => hae _ (τ n).2 (TopologicalSpace.denseSeq Space j)] with ω hω hωe v hv k hk z
  have hcl := continuousOn_lengthAt hε hh hR
  have e : ∀ x : Icc 0 (timeAt ε h R) × Space, M' ω x.1 x.2 = M₀ ω x.1 x.2 := by
    have h1 : Continuous fun x : Icc 0 (timeAt ε h R) × Space => M' ω x.1 x.2 := by
      have h2 := (hct ω 0).comp_continuous (f := fun x : Icc 0 (timeAt ε h R) × Space => ((x.1 : ℝ), x.2)) (by fun_prop) fun x => ⟨x.1.2, mem_univ _⟩
      refine ((continuousMultilinearCurryFin0 ℝ Space ℝ).continuous.comp h2).congr fun x => ?_
      simp
    have h3 : Continuous fun x : Icc 0 (timeAt ε h R) × Space => M₀ ω x.1 x.2 := by
      have h4 : Continuous fun x : Icc 0 (timeAt ε h R) × Space => lengthAt ε h x.1 := hcl.comp_continuous (by fun_prop) fun x => x.1.2
      exact (hω.comp_continuous (f := fun x : Icc 0 (timeAt ε h R) × Space => (lengthAt ε h x.1, h • x.2)) (h4.prodMk (by fun_prop)) fun x => ⟨length_mem hε hh hah hR x.1.2, mem_univ _⟩).const_mul c
    have h5 := (hτ.prodMap (TopologicalSpace.denseRange_denseSeq Space)).equalizer h1 h3 (funext fun x => hωe x.1 x.2)
    exact fun x => congrFun h5 x
  have ht := timeAt_mem hε hh hv
  have e2 : (fun z => c * M ω v (h • z)) = M' ω (timeAt ε h v) := by
    funext z
    have := e (⟨_, ht⟩, z)
    simp only [M₀, lengthAt_timeAt hε hh (hh.trans_le hv.1)] at this
    exact this.symm
  rw [e2]
  exact hTb ω _ ht k hk z

/-! ### The noise on `ℤ³` -/

private theorem latticeDiff_continuousOn {Y : Type*} [TopologicalSpace Y] {s : Set Y} {g : Y → Site → ℝ} (hg : ∀ x, ContinuousOn (fun y => g y x) s) (l : List (Fin 3)) : ∀ x, ContinuousOn (fun y => iteratedLatticeDiff l (g y) x) s := by
  induction l with
  | nil => exact hg
  | cons i l ih => exact fun x => (ih (x + Pi.single i 1)).sub (ih x)

private theorem latticeDiff_measurable {Y : Type*} [MeasurableSpace Y] {g : Y → Site → ℝ} (hg : ∀ x, Measurable fun y => g y x) (l : List (Fin 3)) : ∀ x, Measurable fun y => iteratedLatticeDiff l (g y) x := by
  induction l with
  | nil => exact hg
  | cons i l ih => exact fun x => (ih (x + Pi.single i 1)).sub (ih x)

private theorem latticeDiff_const_mul (c : ℝ) (g : Site → ℝ) (l : List (Fin 3)) : ∀ x, iteratedLatticeDiff l (fun y => c * g y) x = c * iteratedLatticeDiff l g x := by
  induction l with
  | nil => exact fun x => rfl
  | cons i l ih =>
    intro x
    change iteratedLatticeDiff l (fun y => c * g y) (x + Pi.single i 1) - iteratedLatticeDiff l (fun y => c * g y) x = c * (iteratedLatticeDiff l g (x + Pi.single i 1) - iteratedLatticeDiff l g x)
    rw [ih, ih, mul_sub]

/-- The weighted supremum of the differences of a function of a sequence of times and the lattice points. -/
private noncomputable def diffSup (h : ℝ) (b' : Space) (Z : ℕ × Site → ℝ) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨆ d : Dirs, ⨆ x : Site, ENNReal.ofReal (h ^ (d.1 : ℕ) * |iteratedLatticeDiff (List.ofFn d.2) (fun y => Z (n, y)) x|) * ENNReal.ofReal ((1 + ‖h⁻¹ • siteToSpace x - b'‖)⁻¹)

private theorem measurable_diffSup (h : ℝ) (b' : Space) : Measurable (diffSup h b') := by
  refine Measurable.iSup fun n => Measurable.iSup fun d => Measurable.iSup fun x => Measurable.mul_const (Measurable.ennreal_ofReal (Measurable.const_mul ?_ _)) _
  exact continuous_abs.measurable.comp (latticeDiff_measurable (fun y => measurable_pi_apply (n, y)) _ x)

private theorem le_diffSup (h : ℝ) (b' : Space) (Z : ℕ × Site → ℝ) (n : ℕ) {k : ℕ} (hk : k ≤ 2) (i : Fin k → Fin 3) (x : Site) :
    ENNReal.ofReal (h ^ k * |iteratedLatticeDiff (List.ofFn i) (fun y => Z (n, y)) x|) ≤ diffSup h b' Z * ENNReal.ofReal (1 + ‖h⁻¹ • siteToSpace x - b'‖) := by
  have h1 : ENNReal.ofReal (h ^ k * |iteratedLatticeDiff (List.ofFn i) (fun y => Z (n, y)) x|) * ENNReal.ofReal ((1 + ‖h⁻¹ • siteToSpace x - b'‖)⁻¹) ≤ diffSup h b' Z :=
    le_iSup_of_le n (le_iSup₂_of_le (⟨⟨k, by omega⟩, i⟩ : Dirs) x le_rfl)
  have h2 : 0 < 1 + ‖h⁻¹ • siteToSpace x - b'‖ := by positivity
  rw [ENNReal.ofReal_inv_of_pos h2, ← div_eq_mul_inv] at h1
  exact (ENNReal.div_le_iff (ENNReal.ofReal_pos.2 h2).ne' ENNReal.ofReal_ne_top).1 h1

/-- The differences of the restriction of a smooth function. -/
private theorem diffSup_le {h : ℝ} (hh : 1 ≤ h) (b' : Space) {f : ℕ → Space → ℝ} (hf : ∀ n, ContDiff ℝ 2 (f n)) {W : ℝ≥0∞} (hW : ∀ n, ∀ k ≤ 2, ∀ z, ENNReal.ofReal ‖iteratedFDeriv ℝ k (f n) z‖ ≤ W * ENNReal.ofReal (1 + ‖z - b'‖)) :
    diffSup h b' (fun i => f i.1 (h⁻¹ • siteToSpace i.2)) ≤ 3 * W := by
  have h0 : 0 < h := by linarith
  refine iSup_le fun n => iSup₂_le fun d x => ?_
  have h2 : 0 < 1 + ‖h⁻¹ • siteToSpace x - b'‖ := by positivity
  rw [ENNReal.ofReal_inv_of_pos h2, ← div_eq_mul_inv, ENNReal.div_le_iff (ENNReal.ofReal_pos.2 h2).ne' ENNReal.ofReal_ne_top]
  have hk : (d.1 : ℕ) ≤ 2 := by omega
  obtain ⟨ξ, h3, h4⟩ := exists_iteratedLatticeDiff_le (hf n) (inv_nonneg.2 h0.le) hk d.2 x
  have h5 : h⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hh
  have h6 : h ^ (d.1 : ℕ) * |iteratedLatticeDiff (List.ofFn d.2) (fun y => f n (h⁻¹ • siteToSpace y)) x| ≤ ‖iteratedFDeriv ℝ d.1 (f n) ξ‖ := by
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ h0.ne', one_pow, one_mul]
  refine (ENNReal.ofReal_le_ofReal h6).trans ((hW n _ hk ξ).trans ?_)
  rw [mul_comm 3 W, mul_assoc, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
  linarith [norm_sub_le_norm_sub_add_norm_sub ξ (h⁻¹ • siteToSpace x) b', norm_nonneg (h⁻¹ • siteToSpace x - b')]

/-- From the differences to the derivatives of the interpolation. -/
private theorem jet_blend_scale {D : ℝ} (hD1 : 1 ≤ D) (hD : ∀ (h : Field) {k : ℕ}, k ≤ 2 → ∀ (z : Space) (A : ℝ), (∀ (i : Fin k → Fin 3) (x : Site), ‖siteToSpace x - z‖ ≤ 4 → |iteratedLatticeDiff (List.ofFn i) h x| ≤ A) → ‖iteratedFDeriv ℝ k (blend 0 h) z‖ ≤ D * A)
    {h c : ℝ} (hh : 1 ≤ h) (hc : 0 < c) (b' : Space) (g : Site → ℝ) {A : ℝ≥0∞} {k : ℕ} (hk : k ≤ 2)
    (hA : ∀ (i : Fin k → Fin 3) (x : Site), ENNReal.ofReal (h ^ k * |iteratedLatticeDiff (List.ofFn i) (fun y => c * g y) x|) ≤ A * ENNReal.ofReal (1 + ‖h⁻¹ • siteToSpace x - b'‖)) (z : Space) :
    ENNReal.ofReal ‖iteratedFDeriv ℝ k (fun z => c * blend 0 g (h • z)) z‖ ≤ ENNReal.ofReal (5 * D) * A * ENNReal.ofReal (1 + ‖z - b'‖) := by
  have h0 : 0 < h := by linarith
  have h1 : 0 < 1 + ‖z - b'‖ := by positivity
  by_cases hAt : A = ⊤
  · rw [hAt, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne', ENNReal.top_mul (ENNReal.ofReal_pos.2 h1).ne']
    exact le_top
  lift A to NNReal using hAt
  have h2 : ‖iteratedFDeriv ℝ k (blend 0 g) (h • z)‖ ≤ D * (c⁻¹ * (h ^ k)⁻¹ * (A * (5 * (1 + ‖z - b'‖)))) := by
    refine hD g hk _ _ fun i x hx => ?_
    have h3 := hA i x
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul A.coe_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity), latticeDiff_const_mul, abs_mul, abs_of_pos hc] at h3
    have h4 : ‖h⁻¹ • siteToSpace x - z‖ ≤ 4 := by
      have e : h⁻¹ • siteToSpace x - z = h⁻¹ • (siteToSpace x - h • z) := by rw [smul_sub, inv_smul_smul₀ h0.ne']
      rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ 1 * 4 := mul_le_mul (inv_le_one_of_one_le₀ hh) hx (norm_nonneg _) zero_le_one
        _ = 4 := one_mul 4
    have h5 : 1 + ‖h⁻¹ • siteToSpace x - b'‖ ≤ 5 * (1 + ‖z - b'‖) := by
      linarith [norm_sub_le_norm_sub_add_norm_sub (h⁻¹ • siteToSpace x) z b', norm_nonneg (z - b')]
    have h6 := h3.trans (mul_le_mul_of_nonneg_left h5 A.coe_nonneg)
    calc _ = c⁻¹ * (h ^ k)⁻¹ * (h ^ k * (c * |iteratedLatticeDiff (List.ofFn i) g x|)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
  have hbl : ContDiff ℝ 2 (blend 0 g) := by exact_mod_cast contDiff_infty.1 (blend_contDiff 0 g) 2
  have hcd : ContDiff ℝ 2 fun z => blend 0 g (h • z) := hbl.comp (contDiff_id.const_smul h)
  have e : (fun z => c * blend 0 g (h • z)) = c • fun z => blend 0 g (h • z) := rfl
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), e, iteratedFDeriv_const_smul_apply (hcd.of_le (by exact_mod_cast hk)).contDiffAt,
    iteratedFDeriv_comp_const_smul h (hbl.of_le (by exact_mod_cast hk)), norm_smul, norm_smul, norm_pow, Real.norm_of_nonneg hc.le, Real.norm_of_nonneg h0.le]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) hc.le).trans_eq ?_)
  field_simp

/-- **The noise on `ℤ³` at one length.** -/
theorem scaleBound_site : ∃ C : ℕ → ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → ℝ → Site → ℝ} {K : ℝ → Site → Site → ℝ} {ε a R : ℝ} {σ : Space → ℝ} {S : Set Space}, IsSpectral siteToSpace K ε a R σ S → ε ∈ Icc (0 : ℝ) (1 / 5) →
    IsGaussianNoise (Icc a R) (fun r r' x y => ∫ u in (max r r')..R, K u x y) (fun r ω => M ω r) P → ∀ h, 1 ≤ h → a ≤ h → h ≤ R → ∀ b', ScaleBound (blend 0) ε R C M P h b' := by
  obtain ⟨C₀, hC₀⟩ := smoothNoise momentBound 1
  obtain ⟨C, hC⟩ := exists_weightedSup C₀
  obtain ⟨D, hD1, hD⟩ := exists_jet_blend_le
  refine ⟨fun p => (15 * D) ^ p * |C p|, fun {Ω} _ {P M K ε a R σ S} hK hε hN h hh1 hah hR b' => ?_⟩
  have hh : 0 < h := by linarith
  have hR0 := hh.trans_le hR
  have hb0 : 0 ≤ timeAt ε h R := (timeAt_mem hε hh ⟨hR, le_rfl⟩).1
  have hb1 := timeAt_lt_one (ε := ε) hh hR0
  have hc0 : 0 < h ^ ((3 + alphaExp ε) / 2) := Real.rpow_pos_of_pos hh _
  obtain ⟨Ω', _, P', M', hP', hm, hG, hmean, hcov, hs, hct, hmom, -⟩ := hC₀ 0 (timeAt ε h R) hb0 (by linarith) volume (density ε h σ S) (measurable_density hK) (density_nonneg hε) (fun u hu k => integral_density_le hK hε hh hR hu k)
  obtain ⟨W, hWm, hWp, hWb⟩ := hC P' M' 0 (timeAt ε h R) hb0 hm (fun ω r hr => hs ω r hr 2) hct hmom b'
  obtain ⟨τ, hτ⟩ := exists_dense_time hb0
  have gZ : IsGaussianProcess (fun (i : ℕ × Site) ω => h ^ ((3 + alphaExp ε) / 2) * M ω (lengthAt ε h (τ i.1)) i.2) P := (scaled_gaussian hN hε hh hah hR).comp_right fun i : ℕ × Site => (τ i.1, i.2)
  let Z : Ω → ℕ × Site → ℝ := fun ω i => (gZ.aemeasurable i).mk _ ω
  have hZe : ∀ᵐ ω ∂P, ∀ i : ℕ × Site, h ^ ((3 + alphaExp ε) / 2) * M ω (lengthAt ε h (τ i.1)) i.2 = Z ω i := ae_all_iff.2 fun i => (gZ.aemeasurable i).ae_eq_mk
  have hZm : Measurable Z := measurable_pi_iff.2 fun i => (gZ.aemeasurable i).measurable_mk
  let V : Ω' → ℕ × Site → ℝ := fun ω i => M' ω (τ i.1) (h⁻¹ • siteToSpace i.2)
  have hVm : Measurable V := measurable_pi_iff.2 fun i => hm _ _
  have hV0 (i : ℕ × Site) : ∫ ω, V ω i ∂P' = 0 := hmean _ (τ i.1).2 _
  have hZ0 (i : ℕ × Site) : ∫ ω, Z ω i ∂P = 0 := by
    rw [← scaled_mean hN hε hh hah hR (τ i.1).2 i.2]
    exact integral_congr_ae (hZe.mono fun ω hω => (hω i).symm)
  have hlaw : P.map Z = P'.map V := by
    refine ObsSize.map_eq_of_covariance hZm hVm (gZ.congr fun i => hZe.mono fun ω hω => hω i) (hG.comp_right fun i : ℕ × Site => (τ i.1, h⁻¹ • siteToSpace i.2)) hZ0 hV0 fun i j => ?_
    simp only [covariance, hZ0, hV0, sub_zero]
    refine Eq.trans ?_ ((scaled_cov hN hK hε hh hah hR (τ i.1).2 (τ j.1).2 i.2 j.2).trans (hcov (τ i.1, h⁻¹ • siteToSpace i.2) (τ j.1, h⁻¹ • siteToSpace j.2) (τ i.1).2 (τ j.1).2).symm)
    exact integral_congr_ae (hZe.mono fun ω hω => by simp only [hω])
  have hAm := measurable_diffSup h b'
  have h15 : ENNReal.ofReal (5 * D) * 3 = ENNReal.ofReal (15 * D) := by
    rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  refine ⟨fun ω => ENNReal.ofReal (5 * D) * diffSup h b' (Z ω), (hAm.comp hZm).const_mul _, fun p hp => ?_, ?_⟩
  · have hm1 : Measurable fun z => (ENNReal.ofReal (5 * D) * diffSup h b' z) ^ p := (hAm.const_mul _).pow_const p
    calc _ = ∫⁻ z, (ENNReal.ofReal (5 * D) * diffSup h b' z) ^ p ∂(P.map Z) := (lintegral_map hm1 hZm).symm
      _ = ∫⁻ ω, (ENNReal.ofReal (5 * D) * diffSup h b' (V ω)) ^ p ∂P' := by rw [hlaw, lintegral_map hm1 hVm]
      _ ≤ ∫⁻ ω, ENNReal.ofReal (15 * D) ^ p * W ω ^ p ∂P' := by
          refine lintegral_mono fun ω => ?_
          rw [← mul_pow, ← h15, mul_assoc]
          exact pow_le_pow_left₀ zero_le (mul_le_mul_right (diffSup_le hh1 b' (f := fun n => M' ω (τ n)) (fun n => hs ω _ (τ n).2 2) fun n => hWb ω _ (τ n).2) _) p
      _ ≤ ENNReal.ofReal (15 * D) ^ p * ENNReal.ofReal |C p| := by
          rw [lintegral_const_mul _ (hWm.pow_const p)]
          exact mul_le_mul_right ((hWp p hp).trans (ENNReal.ofReal_le_ofReal (le_abs_self _))) _
      _ = _ := by rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  · filter_upwards [hZe, hN.continuous] with ω hω hωc v hv k hk z
    have ht := timeAt_mem hε hh hv
    refine jet_blend_scale hD1 hD hh1 hc0 b' (M ω v) hk (fun i x => ?_) z
    -- the bound at all times, by continuity
    let F : Icc 0 (timeAt ε h R) → ℝ≥0∞ := fun t => ENNReal.ofReal (h ^ k * |iteratedLatticeDiff (List.ofFn i) (fun y => h ^ ((3 + alphaExp ε) / 2) * M ω (lengthAt ε h t) y) x|)
    have hF : Continuous F := by
      have h1 (y : Site) : ContinuousOn (fun t => h ^ ((3 + alphaExp ε) / 2) * M ω (lengthAt ε h t) y) (Icc 0 (timeAt ε h R)) :=
        continuousOn_const.mul ((hωc y).comp (continuousOn_lengthAt hε hh hR) fun t ht => length_mem hε hh hah hR ht)
      have h2 := (latticeDiff_continuousOn h1 (List.ofFn i) x).comp_continuous (f := fun t : Icc 0 (timeAt ε h R) => (t : ℝ)) continuous_subtype_val fun t => t.2
      exact ENNReal.continuous_ofReal.comp (continuous_const.mul h2.abs)
    have h3 (t : Icc 0 (timeAt ε h R)) : F t ≤ diffSup h b' (Z ω) * ENNReal.ofReal (1 + ‖h⁻¹ • siteToSpace x - b'‖) := by
      refine hτ.induction_on (p := fun t => F t ≤ diffSup h b' (Z ω) * ENNReal.ofReal (1 + ‖h⁻¹ • siteToSpace x - b'‖)) t (isClosed_le hF continuous_const) fun n => ?_
      have h4 := le_diffSup h b' (Z ω) n hk i x
      simp only [← hω] at h4
      exact h4
    have h5 := h3 ⟨_, ht⟩
    simp only [F, lengthAt_timeAt hε hh (hh.trans_le hv.1)] at h5
    exact h5

end Phi44Eps.Proofs.BackPath
