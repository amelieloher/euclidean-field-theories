module

public import Phi44.Proofs.P1.MobLim.ComplexSequence
import Phi44.Proofs.P1.MobLim.FourierMeasure
import Phi44.Proofs.P1.Couple.Isometry
import Phi44.Proofs.P1.Couple.SpectralSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Weighted Fourier representation of the spin span

An integrable spectral density bounded away from zero represents the spin
span in its weighted Fourier space (paper line 5017).
-/

open Filter MeasureTheory UnitAddTorus Complex
open scoped ENNReal InnerProductSpace ComplexConjugate Topology

namespace Phi44.Proofs.MobLim

private abbrev MomentumTorus := UnitAddTorus (Fin 4)

private noncomputable abbrev weighted (H : MomentumTorus → ℝ) : Measure MomentumTorus :=
  (fourierHaar (Fin 4)).withDensity fun p => ENNReal.ofReal (H p)

private noncomputable abbrev charLp (μ : Measure MomentumTorus) [IsFiniteMeasure μ] (x : Site) :=
  ContinuousMap.toLp (E := ℂ) 2 μ ℂ (mFourier x)

private theorem haar_le_weighted {H : MomentumTorus → ℝ} (hH : Measurable H) {c : ℝ} (hc : 0 < c)
    (hlo : ∀ᵐ p ∂fourierHaar (Fin 4), c ≤ H p) :
    fourierHaar (Fin 4) ≤ ENNReal.ofReal c⁻¹ • weighted H := by
  have he : ENNReal.ofReal c⁻¹ * ENNReal.ofReal c = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one]
  rw [← withDensity_smul _ hH.ennreal_ofReal]
  conv_lhs => rw [← withDensity_one (μ := fourierHaar (Fin 4))]
  apply withDensity_mono
  filter_upwards [hlo] with p hp
  change 1 ≤ ENNReal.ofReal c⁻¹ * ENNReal.ofReal (H p)
  rw [← he]
  gcongr

private theorem weighted_inner {H : MomentumTorus → ℝ} (hH : Measurable H)
    (h₀ : ∀ᵐ p ∂fourierHaar (Fin 4), 0 ≤ H p) [IsFiniteMeasure (weighted H)] (x y : Site) :
    ⟪charLp (weighted H) x, charLp (weighted H) y⟫_ℂ =
      ∫ p, (H p : ℂ) * mFourier (y - x) p := by
  rw [L2.inner_def, ← fourierHaar_eq_volume]
  have hev : ∫ p, ⟪charLp (weighted H) x p, charLp (weighted H) y p⟫_ℂ ∂weighted H =
      ∫ p, mFourier (y - x) p ∂weighted H := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (weighted H) (mFourier x),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (weighted H) (mFourier y)] with p hx hy
    rw [hx, hy, RCLike.inner_apply', ← mFourier_neg, ← mFourier_add, neg_add_eq_sub]
  rw [hev, integral_withDensity_eq_integral_toReal_smul hH.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [h₀] with p hp
  rw [ENNReal.toReal_ofReal hp, Complex.real_smul]

private theorem weighted_orthogonal_eq {μ : Measure MomentumTorus} [IsFiniteMeasure μ]
    [μ.WeaklyRegular] {u v : Lp ℂ 2 μ}
    (h : ∀ x : Site, ⟪charLp μ x, u⟫_ℂ = ⟪charLp μ x, v⟫_ℂ) : u = v := by
  have hd : Dense (Submodule.span ℂ (Set.range (charLp μ)) : Set (Lp ℂ 2 μ)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr (coupling_weighted_fourier_dense μ)
  refine hd.eq_of_inner_right ℂ ?_
  intro w hw
  change ⟪w, u⟫_ℂ = ⟪w, v⟫_ℂ
  induction hw using Submodule.span_induction with
  | mem w hw => obtain ⟨x, rfl⟩ := hw; exact h x
  | zero => rw [inner_zero_left, inner_zero_left]
  | add x y _ _ hx hy => rw [inner_add_left, inner_add_left, hx, hy]
  | smul r x _ hx => rw [inner_smul_left, inner_smul_left, hx]

/-- Covariance coefficients identify the Fourier transform of the gradient
of a spin observable. Here (W) has covariance against each coordinate
equal to the corresponding coefficient of (k). -/
public theorem weighted_spin_gradient_fourier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : Site → E) (hdense : (Submodule.span ℝ (Set.range a)).topologicalClosure = ⊤)
    (J : E →L[ℝ] Ell2) (hJ : ∀ x, J (a x) = lp.single 2 x 1)
    (H : UnitAddTorus (Fin 4) → ℝ) (hHm : Measurable H) (hHi : Integrable H)
    {c : ℝ} (hc : 0 < c) (hlo : ∀ᵐ p, c ≤ H p)
    (hGram : ∀ x y, (⟪a x, a y⟫_ℝ : ℂ) = ∫ p, (H p : ℂ) * mFourier (y - x) p)
    (W : E) (k : Ell2) (hW : ∀ x, ⟪a x, W⟫_ℝ = k x) :
    latticeFourierIso (complexSequence (J W)) =ᵐ[(fourierHaar (Fin 4))]
      fun p => (H p : ℂ)⁻¹ * latticeFourierIso (complexSequence k) p := by
  let μ := weighted H
  have hHi' : Integrable H (fourierHaar (Fin 4)) := by rwa [fourierHaar_eq_volume]
  have hlo' : ∀ᵐ p ∂fourierHaar (Fin 4), c ≤ H p := by rwa [fourierHaar_eq_volume]
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hHi'.hasFiniteIntegral
  let : InnerProductSpace ℝ (Lp ℂ 2 μ) := InnerProductSpace.complexToReal
  have h₀ : ∀ᵐ p ∂fourierHaar (Fin 4), 0 ≤ H p := hlo'.mono fun _ hp => hc.le.trans hp
  let b := charLp μ
  have hGram' (x y : Site) : (⟪a x, a y⟫_ℝ : ℂ) = ⟪b x, b y⟫_ℂ :=
    (hGram x y).trans (weighted_inner hHm h₀ x y).symm
  obtain ⟨T, hT⟩ := coupling_isometry_of_pairwise_inner a b hdense
    (fun x y => congrArg Complex.re (hGram' x y))
  let I : Lp ℂ 2 μ →L[ℝ] FourierL2 (Fin 4) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (haar_le_weighted hHm hc hlo')
  have hI (u : Lp ℂ 2 μ) : I u =ᵐ[fourierHaar (Fin 4)] u :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (haar_le_weighted hHm hc hlo') u
  have hac : fourierHaar (Fin 4) ≪ μ :=
    Measure.absolutelyContinuous_of_le_smul (haar_le_weighted hHm hc hlo')
  have hac' : μ ≪ fourierHaar (Fin 4) := withDensity_absolutelyContinuous _ _
  let A := I.comp T.toContinuousLinearMap
  let B := ((latticeFourierIso (d := Fin 4)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
    (complexSequenceMap.comp J)
  have hAB : A W = B W := by
    have he (x : Site) : A (a x) = B (a x) := by
      change I (T (a x)) = latticeFourierIso (complexSequenceMap (J (a x)))
      rw [hT, hJ, complexSequenceMap_apply, complexSequence_single, latticeFourierIso_single]
      apply Lp.ext
      exact (hI (b x)).trans ((hac.ae_eq (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (mFourier x))).trans
        (coeFn_mFourierLp 2 x).symm)
    have hspan : ∀ v ∈ Submodule.span ℝ (Set.range a), A v = B v := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv => obtain ⟨x, rfl⟩ := hv; exact he x
      | zero => rw [map_zero, map_zero]
      | add u v _ _ hu hv => rw [map_add, map_add, hu, hv]
      | smul r v _ hv => rw [map_smul, map_smul, hv]
    exact closure_minimal hspan (isClosed_eq A.continuous B.continuous)
      (by change W ∈ (Submodule.span ℝ (Set.range a)).topologicalClosure; rw [hdense]; exact Submodule.mem_top)
  have hpair (x : Site) (v : E) : ⟪b x, T v⟫_ℂ = (⟪a x, v⟫_ℝ : ℂ) := by
    have hspan : ∀ u ∈ Submodule.span ℝ (Set.range a), ⟪b x, T u⟫_ℂ = (⟪a x, u⟫_ℝ : ℂ) := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu => obtain ⟨y, rfl⟩ := hu; rw [hT]; exact (hGram' x y).symm
      | zero => rw [map_zero, inner_zero_right, inner_zero_right, Complex.ofReal_zero]
      | add u v _ _ hu hv => rw [map_add, inner_add_right, inner_add_right, Complex.ofReal_add, hu, hv]
      | smul r u _ hu =>
        have hs (z : Lp ℂ 2 μ) : r • z = (r : ℂ) • z := by
          apply Lp.ext
          filter_upwards [Lp.coeFn_smul r z, Lp.coeFn_smul (r : ℂ) z] with p h₁ h₂
          exact h₁.trans (Complex.real_smul.trans h₂.symm)
        rw [map_smul, real_inner_smul_right, Complex.ofReal_mul, hs, inner_smul_right, hu]
    refine closure_minimal hspan (isClosed_eq ?_ ?_) ?_
    · exact continuous_const.inner T.continuous
    · exact Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)
    · change v ∈ (Submodule.span ℝ (Set.range a)).topologicalClosure
      rw [hdense]
      exact Submodule.mem_top
  let f := latticeFourierIso (complexSequence k)
  let F (p : MomentumTorus) := (H p : ℂ)⁻¹ * f p
  have hm : AEStronglyMeasurable F (fourierHaar (Fin 4)) :=
    (Complex.continuous_ofReal.measurable.comp hHm).inv.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  have hf : MemLp F 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm (hm.mono_ac hac')).2 ?_
    apply (integrable_withDensity_iff_integrable_smul' hHm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).2
    refine (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)).const_mul c⁻¹).mono' ?_ ?_
    · exact hHm.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable.smul (hm.norm.pow 2)
    · filter_upwards [hlo'] with p hp
      have hh : 0 < H p := hc.trans_le hp
      change ‖(ENNReal.ofReal (H p)).toReal • ‖F p‖ ^ 2‖ ≤ c⁻¹ * ‖f p‖ ^ 2
      rw [ENNReal.toReal_ofReal hh.le, smul_eq_mul, Real.norm_of_nonneg (by positivity),
        show ‖F p‖ = (H p)⁻¹ * ‖f p‖ by
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hh.le]]
      calc
        _ = (H p)⁻¹ * ‖f p‖ ^ 2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right ((inv_le_inv₀ hh hc).2 hp) (sq_nonneg _)
  let V := hf.toLp F
  have hV (x : Site) : ⟪b x, V⟫_ℂ = (k x : ℂ) := by
    rw [L2.inner_def]
    have he : ∫ p, ⟪b x p, V p⟫_ℂ ∂μ = ∫ p, conj (mFourier x p) * F p ∂μ := by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (mFourier x), hf.coeFn_toLp] with p hx hp
      rw [show b x p = _ from hx, show V p = _ from hp, RCLike.inner_apply']
    rw [he, integral_withDensity_eq_integral_toReal_smul hHm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    calc
      _ = ⟪mFourierLp 2 x, f⟫_ℂ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hlo', coeFn_mFourierLp 2 x] with p hp hx
        have hpos := hc.trans_le hp
        rw [hx, RCLike.inner_apply', ENNReal.toReal_ofReal hpos.le, Complex.real_smul]
        dsimp only [F]
        field_simp [Complex.ofReal_ne_zero.mpr hpos.ne']
      _ = (k x : ℂ) := by
        rw [← latticeFourierIso_single, show f = latticeFourierIso (complexSequence k) from rfl,
          LinearIsometryEquiv.inner_map_map, lp.inner_single_left, complexSequence_apply]
        simp [RCLike.inner_apply]
  have hTV : T W = V := weighted_orthogonal_eq fun x => by rw [hpair, hW, hV]
  have hBW : B W = latticeFourierIso (complexSequence (J W)) := by
    change latticeFourierIso (complexSequenceMap (J W)) = _
    rw [complexSequenceMap_apply]
  rw [← hBW, ← hAB]
  exact ((hI (T W)).trans (hTV ▸ (hac.ae_eq hf.coeFn_toLp)))

end Phi44.Proofs.MobLim
