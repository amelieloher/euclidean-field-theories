module

public import SigmaModel.Proofs.Mob.CutoffUpper.TrialEnergy
public import SigmaModel.Proofs.Mob.CutoffUpper.RotationAverage
public import SigmaModel.Defs.Mob.Residual
public import SigmaModel.Proofs.Model.Literal.SquareGeometry
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Integrate the cutoff trial estimates at L5666–L5669. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MobCutoffUpperProof

open FormCalc Bg

noncomputable section

/-- A finite second moment bound, in integral notation. -/
theorem second_moment {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Ω → ℝ} (hm : Measurable E) {C : ℝ} (hC : 0 ≤ C)
    (h : eLpNorm E 2 μ ≤ ENNReal.ofReal C) :
    Integrable (fun q => E q ^ 2) μ ∧ (∫ q, E q ^ 2 ∂μ) ≤ C ^ 2 := by
  have hmem : MemLp E 2 μ := h.trans_lt ENNReal.ofReal_lt_top
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hmem
  simp only [Real.norm_eq_abs, sq_abs] at hi
  refine ⟨hi, ?_⟩
  rw [hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)] at h
  have h₂ : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp only [h₂, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h
  have hs := (ENNReal.ofReal_le_ofReal_iff hC).mp h
  nlinarith [Real.sq_sqrt (show 0 ≤ ∫ q, E q ^ 2 ∂μ from
      integral_nonneg fun _ => sq_nonneg _), Real.sqrt_nonneg (∫ q, E q ^ 2 ∂μ)]

private theorem firstCoord_smooth {n : ℕ} :
    ContDiff ℝ FiniteGap.SmoothOrder (fun v : Amb n => (firstCoord v : ℂ)) := by
  unfold firstCoord
  split
  · exact Complex.ofRealCLM.contDiff.comp (by fun_prop)
  · exact contDiff_const

/-- The observed linear profile has a smooth extension. -/
theorem wave_smooth {ι : Type} [Fintype ι] {n : ℕ} (c : ι → ℂ) :
    ContDiff ℝ FiniteGap.SmoothOrder (fun q : ι → Amb n =>
      ∑ x, c x * (firstCoord (q x) : ℂ)) := by
  apply ContDiff.sum
  intro x _
  exact contDiff_const.mul (firstCoord_smooth.comp (by fun_prop))

theorem direction_smooth {R n L : ℕ} [NeZero L] {ρ : ℝ → ℝ} {c₀ : ℝ}
    {B : ℕ → ℝ} {k : ℕ}
    (hy : ContDiff ℝ FiniteGap.SmoothOrder (mobDirection (n := n) (L := L) ρ c₀ B k))
    (d : ℕ) (scalar : ℝ) (a : Site R R) (Q : Finset (Site R R)) (c : Site R R → ℂ) :
    ContDiff ℝ FiniteGap.SmoothOrder (mobTrialDirection (n := n) (L := L) ρ c₀ B k d scalar
      a Q c) := by
  unfold mobTrialDirection
  apply contDiff_const.mul
  apply ContDiff.sum
  intro o _
  dsimp only
  apply contDiff_const.mul
  apply firstCoord_smooth.comp
  apply hy.comp
  apply contDiff_pi.mpr
  intro x
  split <;> fun_prop

private theorem profile_sum {R n : ℕ} [NeZero R] (Q : Finset (Site R R))
    (c : Site R R → ℂ) (hc : Function.support c ⊆ Q)
    (q : Config (Site R R) n) :
    (∑ x, c x * (firstCoord (q x : Amb n) : ℂ)) = mobTrialWave Q c (Q.restrict q) := by
  classical
  change (∑ x, c x * (firstCoord (q x : Amb n) : ℂ)) =
    ∑ x : Q, c x * (firstCoord (q x : Amb n) : ℂ)
  rw [Finset.univ_eq_attach, Finset.sum_attach Q
    (fun x => c x * (firstCoord (q x : Amb n) : ℂ))]
  symm
  apply Finset.sum_subset (Finset.subset_univ Q)
  intro x _ hx
  have h : c x = 0 := by
    by_contra! h
    exact hx (hc h)
  simp [h]

/-- A conditional class norm bound for the gradient integrates to a full-law
energy bound. -/
theorem gradient_average {R n : ℕ} [NeZero R] (hn : 0 < n) (β : ℝ)
    (F : LocalFun (Site R R) n) {θ T C : ℝ} (_hθ : 0 < θ) (hC : 0 ≤ C)
    (A : Config (Site R R) n → ℝ) (hA : Integrable A (torusLaw β R R n))
    (h : MobExteriorBound β F.sites 2 C (fun η E =>
      |θ⁻¹ * ‖mobTrialGradient (condLaw β F.sites η) F.toFun‖ ^ 2 - A η * T| ≤ E)) :
    θ⁻¹ * (∫ η, ‖mobTrialGradient (condLaw β F.sites η) F.toFun‖ ^ 2
      ∂torusLaw β R R n) ≤ (∫ η, A η ∂torusLaw β R R n) * T + C := by
  let μ := torusLaw β R R n
  let := isProbabilityMeasure_torusLaw hn β R R
  obtain ⟨E, hm, _, hnorm, hE⟩ := h
  have hnorm' : eLpNorm E 2 μ ≤ ENNReal.ofReal C := by simpa using hnorm
  have hmem : MemLp E 2 μ := hnorm'.trans_lt ENNReal.ofReal_lt_top
  have hEi := hmem.integrable (by norm_num)
  have h1 := (eLpNorm_le_eLpNorm_of_exponent_le (f := E)
    (show (1 : ℝ≥0∞) ≤ 2 by norm_num)).trans hnorm'
  rw [eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hEi] at h1
  have hEmean : (∫ q, E q ∂μ) ≤ C := (integral_mono_ae hEi hEi.norm
    (ae_of_all _ fun q => le_abs_self (E q))).trans ((ENNReal.ofReal_le_ofReal_iff hC).mp h1)
  let G (η : Config (Site R R) n) := ∑ x : Site R R, ‖F.grad η x‖ ^ 2
  have hGc : Continuous G := continuous_finsetSum _ fun x _ =>
    (ModelClosable.continuous_grad F x).norm.pow 2
  have hGi : Integrable G μ := hGc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hFub := (CondLawFubini.proof n R R hn β μ F.sites
    ((TorusDisintegration.proof n hn β R R).2 F.sites) ℝ G hGi).2.1
  have hg : Integrable (fun η => ‖mobTrialGradient (condLaw β F.sites η) F.toFun‖ ^ 2) μ := by
    simpa only [fibre_gradient_sq hn β F, G] using hFub
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ η, A η * T + E η ∂μ := integral_mono_ae (hg.const_mul _) ((hA.mul_const _).add hEi)
      (hE.mono fun η hη => by linarith [(le_abs_self _).trans hη.2])
    _ ≤ _ := by rw [integral_add (hA.mul_const _) hEi, integral_mul_const]; linarith

/-- The conditional value estimate gives the squared mismatch of the cylinder
and the linear profile in the full law. -/
theorem value_average {R n : ℕ} [NeZero R] (hn : 0 < n) (β : ℝ)
    (F : LocalFun (Site R R) n) (c : Site R R → ℂ)
    (hc : Function.support c ⊆ F.sites) {ξ C : ℝ} (hξ : 0 < ξ) (hC : 0 ≤ C)
    (h : MobExteriorBound β F.sites 2 C (fun η E =>
      ξ * ‖funCls (condLaw β F.sites η)
        (fun q => mobTrialWave F.sites c q - F.toFun (ambient q))‖ ≤ E)) :
    ξ^2 * (∫ q, ‖(∑ x, c x * (firstCoord (q x : Amb n) : ℂ)) - F.val q‖ ^ 2
      ∂torusLaw β R R n) ≤ C^2 := by
  let μ := torusLaw β R R n
  let := isProbabilityMeasure_torusLaw hn β R R
  obtain ⟨E, hm, _, hnorm, hE⟩ := h
  obtain ⟨hi, hmean⟩ := second_moment hm hC (by simpa using hnorm :
    eLpNorm E 2 μ ≤ ENNReal.ofReal C)
  let G : Config (Site R R) n → ℝ := fun q =>
    ‖(∑ x, c x * (firstCoord (q x : Amb n) : ℂ)) - F.val q‖ ^ 2
  have ha : Continuous (ambient : Config (Site R R) n → Site R R → Amb n) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have hG : Continuous G :=
    (((wave_smooth (n := n) c).continuous.comp ha).sub
        (ModelClosable.continuous_val F)).norm.pow 2
  have hGi := hG.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  obtain ⟨_, hFi, hFub⟩ := CondLawFubini.proof n R R hn β μ F.sites
    ((TorusDisintegration.proof n hn β R R).2 F.sites) ℝ G hGi
  rw [← hFub, ← integral_const_mul]
  refine (integral_mono_ae (hFi.const_mul _) hi ?_).trans hmean
  filter_upwards [hE] with η hη
  let ν := condLaw β F.sites η
  let := isProbabilityMeasure_condLaw hn β F.sites η
  let U : (F.sites → Amb n) → ℂ := fun v =>
    (∑ x : F.sites, c x * (firstCoord (v x) : ℂ)) - F.toFun v
  have hU : ContDiff ℝ FiniteGap.SmoothOrder U :=
    (wave_smooth (fun x : F.sites => c x)).sub F.smooth
  have hq (q : Config F.sites n) : F.sites.restrict (glue F.sites q η) = q := by
    funext x
    simp [glue, x.property]
  have hG' (q : Config F.sites n) : G (glue F.sites q η) = ‖U (ambient q)‖^2 := by
    unfold G
    rw [profile_sum F.sites c hc, hq]
    have hval : F.val (glue F.sites q η) = F.toFun (ambient q) := by
      change F.toFun (ambient (F.sites.restrict (glue F.sites q η))) = _
      rw [hq]
    rw [hval]
    rfl
  have hs : (ξ * ‖funCls ν (U ∘ ambient)‖)^2 ≤ E η ^ 2 :=
    pow_le_pow_left₀ (by positivity) hη.2 2
  simp only [hG', ← trial_value_sq U hU]
  rw [mul_pow] at hs
  exact hs

end

end SigmaModel.MobCutoffUpperProof
