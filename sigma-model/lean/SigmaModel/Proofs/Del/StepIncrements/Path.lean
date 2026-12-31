module

public import SigmaModel.Proofs.Grad.PrefixPath.Path
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# The change of a test along a Lipschitz move path (P2:L3719, L3633–3636)

`DelStepIncrements`: the move rules of a chain give paths with a uniform speed, not smooth paths.
The fundamental theorem of calculus for absolutely continuous functions and Rademacher's theorem
on the line give the same estimate as `GradPrefixPathCost.sq_norm_sub_path_le`.
-/

public section

namespace SigmaModel.DelStepIncrements

open Compact Grad MeasureTheory
open scoped ENNReal NNReal

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

/-- The squared site derivative of a test smooth on an open set is continuous along a curve
which is continuous and stays in that set. -/
theorem continuousOn_siteSq_comp (f : Config X n → ℂ) (D : Set (Config X n)) (hD : IsOpen D)
    (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension f) (ambientChart D))
    (γ : ℝ → Config X n) (I : Set ℝ)
    (hγ : ContinuousOn (fun s => Bg.ambientConfig (γ s)) I) (hγD : ∀ s ∈ I, γ s ∈ D) (x : X) :
    ContinuousOn (fun s => complexSiteSq f (γ s) x) I := by
  have hO : IsOpen (ambientChart D) := CompactLocalCentres.isOpen_ambientChart D hD
  have hmaps : Set.MapsTo (fun s => Bg.ambientConfig (γ s)) I (ambientChart D) := fun s hs =>
    CompactLocalCentres.ambientChart_coe D (γ s) (hγD s hs)
  have hx : ContinuousOn (fun s => (γ s x : Amb n)) I :=
    (continuous_apply x).comp_continuousOn hγ
  have hg (A : ℂ →L[ℝ] ℝ) :
      ContinuousOn (fun s => siteDerivativeSq (fun q => A (f q)) (γ s) x) I := by
    have hA : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension fun q => A (f q))
        (ambientChart D) := by
      refine (A.contDiff.comp_contDiffOn hf).congr fun v _ => ?_
      unfold normalizedExtension
      simp only [Function.comp_apply]
      split_ifs <;> simp
    have hd : ContinuousOn (fun s => derivative (fun q => A (f q)) (γ s)) I :=
      (hA.continuousOn_fderiv_of_isOpen hO (by simp)).comp hγ hmaps
    unfold siteDerivativeSq
    refine continuousOn_finsetSum _ fun j _ => (hd.clm_apply ?_).pow 2
    have hc : Continuous fun e : Amb n => Bg.spinProj e (EuclideanSpace.single j 1) := by
      unfold Bg.spinProj
      fun_prop
    exact (continuous_single x).comp_continuousOn (hc.comp_continuousOn hx)
  unfold complexSiteSq
  exact (hg Complex.reCLM).add (hg Complex.imCLM)

omit [Fintype X] [DecidableEq X] in
/-- The velocity of a Lipschitz curve of spins at a point of differentiability: it is tangent,
it vanishes at the fixed spins and it is bounded by the speed. -/
private theorem velocity_facts (γ : ℝ → Config X n) (S : Finset X)
    (hS : ∀ x ∉ S, ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s x = γ 0 x) (C : ℝ) (hC : 0 ≤ C)
    (hspeed : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖(γ s x : Amb n) - (γ s' x : Amb n)‖ ≤ C * |s - s'|)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) {w : X → Amb n}
    (hw : HasDerivAt (fun r => Bg.ambientConfig (γ r)) w s) :
    (∀ x, inner ℝ (γ s x : Amb n) (w x) = 0) ∧ (∀ x ∉ S, w x = 0) ∧ ∀ x ∈ S, ‖w x‖ ≤ C := by
  have hnhds : Set.Icc (0 : ℝ) 1 ∈ nhds s := Icc_mem_nhds hs.1 hs.2
  have hx (x : X) : HasDerivAt (fun r => (γ r x : Amb n)) (w x) s := hasDerivAt_pi.mp hw x
  refine ⟨fun x => ?_, fun x hxS => ?_, fun x _ => ?_⟩
  · have h1 := (hx x).norm_sq
    have h2 : (fun r => ‖(γ r x : Amb n)‖ ^ 2) = fun _ => 1 := by
      funext r
      rw [norm_eq_of_mem_sphere, one_pow]
    rw [h2] at h1
    have h3 := h1.unique (hasDerivAt_const s (1 : ℝ))
    linarith
  · have h1 : (fun r => (γ r x : Amb n)) =ᶠ[nhds s] fun _ => (γ 0 x : Amb n) := by
      filter_upwards [hnhds] with r hr
      rw [hS x hxS r hr]
    exact (hx x).unique ((hasDerivAt_const s _).congr_of_eventuallyEq h1)
  · have hL : LipschitzOnWith ⟨C, hC⟩ (fun r => (γ r x : Amb n)) (Set.Icc 0 1) :=
      LipschitzOnWith.of_dist_le_mul fun r hr r' hr' => by
        rw [dist_eq_norm, Real.dist_eq]
        exact hspeed r hr r' hr' x
    exact (hx x).le_of_lipschitzOn hnhds hL

omit [DecidableEq X] in
/-- The change of `f` is at most the integral of the speed bound, along a Lipschitz curve. -/
private theorem norm_sub_le_integral (f : Config X n → ℂ) (D : Set (Config X n)) (hD : IsOpen D)
    (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension f) (ambientChart D))
    (γ : ℝ → Config X n) (hγD : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ D)
    (K : ℝ≥0) (hL : LipschitzOnWith K (fun s => Bg.ambientConfig (γ s)) (Set.Icc 0 1))
    (G : ℝ → ℝ) (hG : ContinuousOn G (Set.Icc 0 1))
    (hbound : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ w : X → Amb n,
      HasDerivAt (fun r => Bg.ambientConfig (γ r)) w s →
      ‖fderiv ℝ (normalizedExtension f) (Bg.ambientConfig (γ s)) w‖ ≤ G s) :
    ‖f (γ 1) - f (γ 0)‖ ≤ ∫ s in (0 : ℝ)..1, G s := by
  set u : ℝ → X → Amb n := fun s => Bg.ambientConfig (γ s) with hu
  set F : (X → Amb n) → ℂ := normalizedExtension f with hF
  have hO : IsOpen (ambientChart D) := CompactLocalCentres.isOpen_ambientChart D hD
  have huO : ∀ s ∈ Set.Icc (0 : ℝ) 1, u s ∈ ambientChart D := fun s hs =>
    CompactLocalCentres.ambientChart_coe D (γ s) (hγD s hs)
  have hcompact : IsCompact (u '' Set.Icc 0 1) :=
    isCompact_Icc.image_of_continuousOn hL.continuousOn
  have hloc : LocallyLipschitzOn (u '' Set.Icc 0 1) F := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨M, t, ht, hM⟩ :=
      ((hf.contDiffAt (hO.mem_nhds (huO s hs))).of_le
        (show (1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞)) by exact_mod_cast le_top)).exists_lipschitzOnWith
    exact ⟨M, t, mem_nhdsWithin_of_mem_nhds ht, hM⟩
  obtain ⟨M, hM⟩ := hloc.exists_lipschitzOnWith_of_compact hcompact
  have hFu : LipschitzOnWith (M * K) (F ∘ u) (Set.Icc 0 1) := hM.comp hL (Set.mapsTo_image _ _)
  have hF1 (s : ℝ) : F (u s) = f (γ s) := CompactLocalCentres.normalizedExtension_coe f (γ s)
  set z : ℂ := f (γ 1) - f (γ 0) with hz
  have hG0 : ∀ᵐ s ∂volume, s ∈ Set.Ioo (0 : ℝ) 1 → DifferentiableAt ℝ u s := by
    have h := (hL.mono Set.Ioo_subset_Icc_self).ae_differentiableWithinAt_real
      (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 h] with s hs hmem
    exact (hs hmem).differentiableAt (isOpen_Ioo.mem_nhds hmem)
  obtain ⟨ℓ, hℓ, hℓz⟩ := exists_dual_vector'' ℝ z
  have hac : AbsolutelyContinuousOnInterval (ℓ ∘ F ∘ u) 0 1 := by
    have h : LipschitzOnWith (‖ℓ‖₊ * (M * K)) (ℓ ∘ F ∘ u) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact ℓ.lipschitzWith.comp_lipschitzOnWith hFu
    exact h.absolutelyContinuousOnInterval
  have hftc := hac.integral_deriv_eq_sub
  have hend : (ℓ ∘ F ∘ u) 1 - (ℓ ∘ F ∘ u) 0 = ‖z‖ := by
    simp only [Function.comp_apply, hF1, ← map_sub, ← hz]
    exact_mod_cast hℓz
  rw [hend] at hftc
  rw [← hftc, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine integral_mono_ae ?_ (hG.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) ?_
  · have h := hac.intervalIntegrable_deriv
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
    exact h
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hG0] with s hs hmem
    have hds := (hs hmem).hasDerivAt
    have hFd : HasFDerivAt F (fderiv ℝ F (u s)) (u s) :=
      ((hf.contDiffAt (hO.mem_nhds (huO s (Set.Ioo_subset_Icc_self hmem)))).differentiableAt
        (by simp)).hasFDerivAt
    have hcomp : HasDerivAt (ℓ ∘ F ∘ u) (ℓ (fderiv ℝ F (u s) (deriv u s))) s :=
      ℓ.hasFDerivAt.comp_hasDerivAt s (hFd.comp_hasDerivAt s hds)
    rw [hcomp.deriv]
    refine (Real.le_norm_self _).trans ((ℓ.le_of_opNorm_le hℓ _).trans ?_)
    rw [one_mul]
    exact hbound s hmem _ hds

/-- The change of `f` along a path of fields which moves only the spins in `S`, each with speed
at most `C`. -/
theorem sq_norm_sub_lip_path_le (f : Config X n → ℂ) (D : Set (Config X n)) (hD : IsOpen D)
    (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension f) (ambientChart D))
    (γ : ℝ → Config X n) (hγD : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ D)
    (S : Finset X) (hS : ∀ x ∉ S, ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s x = γ 0 x)
    (C : ℝ) (hC : 0 ≤ C)
    (hspeed : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖(γ s x : Amb n) - (γ s' x : Amb n)‖ ≤ C * |s - s'|) (a : ℝ) :
    ENNReal.ofReal (‖f (γ 0) - f (γ 1)‖ ^ 2) ≤
      ENNReal.ofReal (∫ s in (0 : ℝ)..1, Real.exp (-a * s ^ 2)) *
        ∫⁻ s in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (a * s ^ 2)) *
          ENNReal.ofReal (S.card * C ^ 2 * ∑ x ∈ S, complexSiteSq f (γ s) x) := by
  have hL : LipschitzOnWith ⟨C, hC⟩ (fun s => Bg.ambientConfig (γ s)) (Set.Icc 0 1) :=
    LipschitzOnWith.of_dist_le_mul fun r hr r' hr' => by
      refine (dist_pi_le_iff (mul_nonneg hC dist_nonneg)).2 fun x => ?_
      rw [dist_eq_norm, Real.dist_eq]
      exact hspeed r hr r' hr' x
  set Q : ℝ → ℝ := fun s => S.card * C ^ 2 * ∑ x ∈ S, complexSiteSq f (γ s) x with hQ
  have hQ0 (s : ℝ) : 0 ≤ Q s :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun x _ => GradPrefixPathCost.complexSiteSq_nonneg f _ x)
  have hQc : ContinuousOn Q (Set.Icc 0 1) :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun x _ =>
      continuousOn_siteSq_comp f D hD hf γ _ hL.continuousOn hγD x)
  set G : ℝ → ℝ := fun s => Real.sqrt (Q s) with hG
  have hGc : ContinuousOn G (Set.Icc 0 1) := hQc.sqrt
  have hmain : ‖f (γ 1) - f (γ 0)‖ ≤ ∫ s in (0 : ℝ)..1, G s := by
    refine norm_sub_le_integral f D hD hf γ hγD _ hL G hGc fun s hs w hw => ?_
    obtain ⟨htan, hout, hsp⟩ := velocity_facts γ S hS C hC hspeed hs hw
    have hd : DifferentiableAt ℝ (normalizedExtension f) (Bg.ambientConfig (γ s)) :=
      (hf.contDiffAt ((CompactLocalCentres.isOpen_ambientChart D hD).mem_nhds
        (CompactLocalCentres.ambientChart_coe D (γ s)
          (hγD s (Set.Ioo_subset_Icc_self hs))))).differentiableAt (by simp)
    exact Real.le_sqrt_of_sq_le
      (GradPrefixPathCost.sq_norm_fderiv_le f (γ s) hd w S C htan hout hsp)
  have hA : 0 ≤ ∫ s in (0 : ℝ)..1, Real.exp (-a * s ^ 2) :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => (Real.exp_pos _).le
  have hwc : ContinuousOn (fun s => Real.exp (a * s ^ 2) * Q s) (Set.Icc 0 1) :=
    ContinuousOn.mul (by fun_prop) hQc
  have hsq : ‖f (γ 0) - f (γ 1)‖ ^ 2 ≤
      (∫ s in (0 : ℝ)..1, Real.exp (-a * s ^ 2)) *
        ∫ s in (0 : ℝ)..1, Real.exp (a * s ^ 2) * Q s := by
    have h := GradPrefixPathCost.sq_integral_le_weighted G hGc a
    have he : (∫ s in (0 : ℝ)..1, Real.exp (a * s ^ 2) * G s ^ 2) =
        ∫ s in (0 : ℝ)..1, Real.exp (a * s ^ 2) * Q s :=
      intervalIntegral.integral_congr fun s _ => by
        simp only [hG, Real.sq_sqrt (hQ0 s)]
    rw [he] at h
    refine le_trans ?_ h
    rw [norm_sub_rev]
    exact pow_le_pow_left₀ (norm_nonneg _) hmain 2
  refine (ENNReal.ofReal_le_ofReal hsq).trans ?_
  rw [ENNReal.ofReal_mul hA, intervalIntegral.integral_of_le zero_le_one
    (f := fun s => Real.exp (a * s ^ 2) * Q s),
    ofReal_integral_eq_lintegral_ofReal
      (hwc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall fun s => mul_nonneg (Real.exp_pos _).le (hQ0 s))]
  refine mul_le_mul_right (le_of_eq ?_) _
  refine lintegral_congr fun s => ?_
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]

end SigmaModel.DelStepIncrements
