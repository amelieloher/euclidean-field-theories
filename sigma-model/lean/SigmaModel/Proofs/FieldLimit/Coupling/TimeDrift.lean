module

public import SigmaModel.Proofs.FieldLimit.Coupling.MeshIntegral
public import SigmaModel.Proofs.FieldLimit.Coupling.StoppedIntegrable
public import SigmaModel.Proofs.FieldLimit.Coupling.WindowTests

/-! # Time integration of the L² drift error, L8192–L8203. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace SigmaModel.FieldCouplingProof

/-- Time integration of a jointly measurable test with a uniform L² bound
costs at most the length of the interval times that bound. -/
theorem time_integral_eLpNorm_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsFiniteMeasure P] {a b D : ℝ}
    (hab : a ≤ b) (F : ℝ × Ω → E) (hF : Measurable F)
    (hbound : ∀ t ∈ Icc a b, eLpNorm (fun o => F (t, o)) 2 P ≤ ENNReal.ofReal D) :
    eLpNorm (fun o => ∫ t in Icc a b, F (t, o)) 2 P ≤ ENNReal.ofReal ((b - a) * D) := by
  let ν := volume.restrict (Icc a b)
  have hm : ν univ = ENNReal.ofReal (b - a) := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
  have : IsFiniteMeasure ν := ⟨hm ▸ ENNReal.ofReal_lt_top⟩
  have htime (o : Ω) : Measurable (fun t => F (t, o)) :=
    hF.comp (measurable_id.prodMk measurable_const)
  have hprob (t : ℝ) : Measurable (fun o => F (t, o)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hpoint (o : Ω) : ‖∫ t, F (t, o) ∂ν‖ₑ ^ 2 ≤
      ν univ * ∫⁻ t, ‖F (t, o)‖ₑ ^ 2 ∂ν := by
    have h := enorm_integral_le_lintegral_enorm (μ := ν) (fun t => F (t, o))
    rw [← eLpNorm_one_eq_lintegral_enorm (htime o).aestronglyMeasurable] at h
    have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := ν)
      (p := 1) (q := 2) (by norm_num) (htime o).aestronglyMeasurable
    refine (pow_le_pow_left' (h.trans hh) 2).trans_eq ?_
    rw [mul_pow, mul_comm]
    norm_num only [ENNReal.toReal_one, ENNReal.toReal_ofNat, one_div_one]
    rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
    norm_num
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (htime o).aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
    rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
    norm_num
  have hinner (t : ℝ) (ht : t ∈ Icc a b) :
      (∫⁻ o, ‖F (t, o)‖ₑ ^ 2 ∂P) ≤ ENNReal.ofReal D ^ 2 := by
    have hh := hbound t ht
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (hprob t).aestronglyMeasurable] at hh
    have h := pow_le_pow_left' hh 2
    norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at h
    rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul] at h
    simpa using h
  have hglob : (∫⁻ o, ‖∫ t, F (t, o) ∂ν‖ₑ ^ 2 ∂P) ≤
      (ENNReal.ofReal ((b - a) * D)) ^ 2 := by
    calc
      _ ≤ ∫⁻ o, ν univ * ∫⁻ t, ‖F (t, o)‖ₑ ^ 2 ∂ν ∂P := lintegral_mono hpoint
      _ = ν univ * ∫⁻ t, ∫⁻ o, ‖F (t, o)‖ₑ ^ 2 ∂P ∂ν := by
        rw [lintegral_const_mul _ ((hF.enorm.pow_const 2).lintegral_prod_left')]
        rw [← lintegral_prod_symm _ (hF.enorm.pow_const 2).aemeasurable,
          lintegral_prod _ (hF.enorm.pow_const 2).aemeasurable]
      _ ≤ ν univ * ∫⁻ _ : ℝ, ENNReal.ofReal D ^ 2 ∂ν := by
        apply mul_le_mul' le_rfl
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) (s := Icc a b) measurableSet_Icc]
          with t ht
        exact hinner t ht
      _ = _ := by
        rw [lintegral_const, hm, ENNReal.ofReal_mul (sub_nonneg.mpr hab), mul_pow]
        simp only [pow_two]
        ac_rfl
  have hmeas : AEStronglyMeasurable (fun o => ∫ t, F (t, o) ∂ν) P :=
    hF.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
  change eLpNorm (fun o => ∫ t, F (t, o) ∂ν) 2 P ≤ _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hmeas]
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  rw [← ENNReal.rpow_mul]
  norm_num
  exact hglob

section Generator

open Bg

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- Rotational derivatives in a smooth family are jointly smooth. -/
theorem timed_rotation_smooth (F : ℝ × (ι → Amb n) → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (x : ι) (A : Amb n →L[ℝ] Amb n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ι → Amb n) =>
      rotDeriv x A (fun w => F (p.1, w)) p.2) := by
  have hder (t : ℝ) (v : ι → Amb n) :
      fderiv ℝ (fun w => F (t, w)) v =
        (fderiv ℝ F (t, v)).comp (ContinuousLinearMap.inr ℝ ℝ (ι → Amb n)) := by
    have hh : HasFDerivAt (fun w : ι → Amb n => (t, w))
        (ContinuousLinearMap.inr ℝ ℝ (ι → Amb n)) v :=
      (hasFDerivAt_const t v).prodMk (hasFDerivAt_id v)
    exact ((hF.differentiable (by simp) _).hasFDerivAt.comp v hh).fderiv
  simp only [rotDeriv, hder, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  exact (hF.fderiv_right (by simp)).clm_apply
    (contDiff_const.prodMk ((siteGenerator x A).contDiff.comp contDiff_snd))

/-- The smooth time-dependent drift is jointly continuous in time and spins. -/
theorem timed_drift_smooth (V : (ι → Amb n) → ℝ)
    (G : ℝ × (ι → Amb n) → ℝ) (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (θ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ι → Amb n) =>
      deriv (fun t => G (t, p.2)) p.1 + θ * spinDiffusionGen V (fun w => G (p.1, w)) p.2) := by
  have hd (p : ℝ × (ι → Amb n)) : deriv (fun t => G (t, p.2)) p.1 =
      fderiv ℝ G p (1, 0) := by
    have hinner : HasDerivAt (fun t : ℝ => (t, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _)
    exact ((hG.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 hinner).deriv
  simp_rw [hd]
  refine ((hG.fderiv_right (by simp)).clm_apply contDiff_const).add (contDiff_const.mul ?_)
  unfold spinDiffusionGen freeSpinGen
  refine (ContDiff.sum fun x _ => ContDiff.sum fun a _ => ?_).sub
    (ContDiff.sum fun x _ => ContDiff.sum fun a _ => ?_)
  · exact timed_rotation_smooth _ (timed_rotation_smooth G hG x (planeGenerator a))
      x (planeGenerator a)
  · exact (timed_rotation_smooth _ (hV.comp contDiff_snd) x (planeGenerator a)).mul
      (timed_rotation_smooth G hG x (planeGenerator a))

end Generator

/-- Integrated compensator estimate for a single coordinate of a smooth
window test. -/
theorem window_drift_integral {n R J : ℕ} [NeZero R] {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure (Config (Site R R) n))
    (q : ℝ≥0 → Ω → Config (Site R R) n) (hq : ∀ t, Measurable (q t))
    (hqcont : ∀ o, Continuous (fun t => q t o))
    {θ A B D : ℝ} {V : (Site R R → Amb n) → ℝ} (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    {τ : Fin J → ℝ} {Y : (E2 → ℝ) → (Site R R → Amb n) → Amb n}
    {f : Fin J → E2 → ℝ} (tests : SmoothWindowTests μ V θ A B D τ Y f)
    (i : Fin J) (j : Fin n) (hτ : 0 ≤ τ i)
    (hmap : ∀ t ∈ Icc 0 (τ i), MeasurePreserving (q ((θ * t).toNNReal)) P μ) :
    eLpNorm (fun o => ∫ t in Icc 0 (τ i),
      let w := ambient (q ((θ * t).toNNReal) o)
      fderiv ℝ (fun s => tests.G (s, w) (finProdFinEquiv (i, j))) t 1 +
        θ * Bg.spinDiffusionGen V (fun w' => tests.G (t, w') (finProdFinEquiv (i, j))) w)
      2 P ≤ ENNReal.ofReal (τ i * B) := by
  let G : ℝ × (Site R R → Amb n) → ℝ := fun p => tests.G p (finProdFinEquiv (i, j))
  have hG : ContDiff ℝ (⊤ : ℕ∞) G :=
    (EuclideanSpace.proj (finProdFinEquiv (i, j)) : Amb (J * n) →L[ℝ] ℝ).contDiff.comp
      tests.smooth
  let F := fun p : ℝ × (Site R R → Amb n) =>
    deriv (fun t => G (t, p.2)) p.1 + θ * Bg.spinDiffusionGen V (fun w => G (p.1, w)) p.2
  have hF : Continuous F := (timed_drift_smooth V G hV hG θ).continuous
  have hq' : Continuous (ambient : Config (Site R R) n → (Site R R → Amb n)) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  let X := fun p : ℝ × Ω => F (p.1, ambient (q ((θ * p.1).toNNReal) p.2))
  have hX : Measurable X := hF.measurable.comp (measurable_fst.prodMk
    (hq'.measurable.comp (measurable_scaled_path q hq hqcont θ)))
  have hbound (t : ℝ) (ht : t ∈ Icc 0 (τ i)) :
      eLpNorm (fun o => X (t, o)) 2 P ≤ ENNReal.ofReal B := by
    have hmeas : Measurable (fun x : Config (Site R R) n => F (t, ambient x)) :=
      hF.measurable.comp (measurable_const.prodMk hq'.measurable)
    change eLpNorm ((fun x : Config (Site R R) n => F (t, ambient x)) ∘
      q ((θ * t).toNNReal)) 2 P ≤ _
    rw [eLpNorm_comp_measurePreserving hmeas.aestronglyMeasurable (hmap t ht)]
    exact tests.drift i j t ht
  have he (o : Ω) (t : ℝ) : X (t, o) =
      (let w := ambient (q ((θ * t).toNNReal) o)
       fderiv ℝ (fun s => tests.G (s, w) (finProdFinEquiv (i, j))) t 1 +
        θ * Bg.spinDiffusionGen V (fun w' => tests.G (t, w') (finProdFinEquiv (i, j))) w) := by
    simp only [X, F, G, fderiv_apply_one_eq_deriv]
  simp_rw [← he]
  simpa only [sub_zero] using time_integral_eLpNorm_le P hτ X hX hbound

end SigmaModel.FieldCouplingProof
