module

public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.GrowingSource.BoxLaws
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.Sources.Box

/-!
# Lemmas 5.5 and 5.6 for the free state with a source

Paper `paper/phi44eps.tex`, lines 1058–1060. If the free state with the source `h` exists, then every inequality of Lemmas 5.5 and 5.6 for the free laws in boxes passes to it, because all
terms are means of continuous functions of finitely many spins that grow at most exponentially. In part (i) the functions are only in `L²`. They are first cut off at the height `N`, which
keeps them monotone, and then `N → ∞`.
-/

public section

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.GrowingSource

variable {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ} {h : Field}

/-- The value of `F`, cut off at the heights `±N`. -/
private noncomputable def trunc (N : ℕ) (F : Field → ℝ) (φ : Field) : ℝ := max (-(N : ℝ)) (min (F φ) N)

private theorem abs_trunc_le (N : ℕ) (F : Field → ℝ) (φ : Field) : |trunc N F φ| ≤ N :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) (min_le_right _ _)⟩

private theorem abs_trunc_le_abs (N : ℕ) (F : Field → ℝ) (φ : Field) : |trunc N F φ| ≤ |F φ| := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine abs_le.2 ⟨le_max_of_le_right (le_min (neg_abs_le _) ((neg_nonpos.2 (abs_nonneg _)).trans hN)), max_le ?_ ((min_le_left _ _).trans (le_abs_self _))⟩
  exact (neg_nonpos.2 hN).trans (abs_nonneg _)

private theorem tendsto_trunc (F : Field → ℝ) (φ : Field) : Tendsto (fun N : ℕ => trunc N F φ) atTop (𝓝 (F φ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |F φ|] with N hN
  rw [trunc, min_eq_left ((le_abs_self _).trans hN), max_eq_right (by linarith [neg_abs_le (F φ)])]

private theorem isLocal_trunc (N : ℕ) {s : Finset Site} {F : Field → ℝ} (hF : Continuous F) (hs : DependsOnSpins s F) : IsLocal (trunc N F) :=
  isLocal_of_bounded (s := s) (continuous_const.max (hF.min continuous_const)) (fun φ φ' H => by rw [trunc, trunc, hs φ φ' H]) (Nat.cast_nonneg N) (abs_trunc_le N F)

private theorem monotone_trunc (N : ℕ) {F : Field → ℝ} (hF : Monotone F) : Monotone (trunc N F) := fun _ _ H =>
  max_le_max le_rfl (min_le_min (hF H) le_rfl)

/-- **Lemma 5.5(i)** for the free state with a source. -/
theorem freeState_positivelyCorrelated (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (H : FreeStateExists g b J h) :
    PositivelyCorrelated (freeState g b J h) := by
  intro s F G dF dG cF cG mF mG lF lG
  have hν := Sources.hasExpMoments_freeState H
  have hP := hν.1
  have hbox := fun n => Sources.hasExpMoments_boxLaw hgb.1 b J (box n) h
  have tF := fun N => isLocal_trunc N cF dF
  have tG := fun N => isLocal_trunc N cG dG
  have hN (N : ℕ) : 0 ≤ cov[trunc N F, trunc N G; freeState g b J h] := by
    refine ge_of_tendsto' ((tF N).tendsto_covariance (tG N) hbox hν H.2) fun n => ?_
    have dt {K : Field → ℝ} (hK : DependsOnSpins s K) : DependsOnSpins s (trunc N K) := fun φ φ' H => by rw [trunc, trunc, hK φ φ' H]
    exact boxLaw_positivelyCorrelated hgb hJ (box n) h s _ _ (dt dF) (dt dG) (tF N).continuous (tG N).continuous (monotone_trunc N mF) (monotone_trunc N mG)
      ((tF N).memLp (hbox n)) ((tG N).memLp (hbox n))
  refine ge_of_tendsto' (x := (atTop : Filter ℕ)) ?_ hN
  have e {A B : Field → ℝ} (hA : MemLp A 2 (freeState g b J h)) (hB : MemLp B 2 (freeState g b J h)) :
      cov[A, B; freeState g b J h] = ∫ φ, A φ * B φ ∂freeState g b J h - (∫ φ, A φ ∂freeState g b J h) * ∫ φ, B φ ∂freeState g b J h := covariance_eq_sub hA hB
  simp only [e lF lG, e ((tF _).memLp hν) ((tG _).memLp hν)]
  have hone {A : Field → ℝ} (tA : ∀ N, IsLocal (trunc N A)) (hA : MemLp A 2 (freeState g b J h)) :
      Tendsto (fun N : ℕ => ∫ φ, trunc N A φ ∂freeState g b J h) atTop (𝓝 (∫ φ, A φ ∂freeState g b J h)) :=
    tendsto_integral_of_dominated_convergence (fun φ => |A φ|) (fun N => (tA N).continuous.measurable.aestronglyMeasurable) (hA.integrable one_le_two).abs
      (fun N => ae_of_all _ fun φ => abs_trunc_le_abs N A φ) (ae_of_all _ fun φ => tendsto_trunc A φ)
  refine Tendsto.sub ?_ ((hone tF lF).mul (hone tG lG))
  refine tendsto_integral_of_dominated_convergence (fun φ => |F φ| * |G φ|) (fun N => ((tF N).mul (tG N)).continuous.measurable.aestronglyMeasurable)
    (lF.abs.integrable_mul lG.abs) (fun N => ae_of_all _ fun φ => ?_) (ae_of_all _ fun φ => (tendsto_trunc F φ).mul (tendsto_trunc G φ))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (abs_trunc_le_abs N F φ) (abs_trunc_le_abs N G φ) (abs_nonneg _) (abs_nonneg _)

private theorem eventually_mem_box (x : Site) : ∀ᶠ n : ℕ in atTop, x ∈ box n :=
  (FreeState.tendsto_box.eventually_ge_atTop {x}).mono fun _ hn => hn (mem_singleton_self x)

private theorem tendsto_fieldCov (hgb : IsFerroParam g b) (H : FreeStateExists g b J h) (x y : Site) :
    Tendsto (fun n => fieldCov (boxLaw g b J (box n) h) x y) atTop (𝓝 (fieldCov (freeState g b J h) x y)) :=
  (isLocal_apply x).tendsto_covariance (isLocal_apply y) (fun n => Sources.hasExpMoments_boxLaw hgb.1 b J (box n) h) (Sources.hasExpMoments_freeState H) H.2

private theorem tendsto_pairMoment (H : FreeStateExists g b J h) (x y : Site) :
    Tendsto (fun n => pairMoment (boxLaw g b J (box n) h) x y) atTop (𝓝 (pairMoment (freeState g b J h) x y)) :=
  ((isLocal_apply x).mul (isLocal_apply y)).tendsto_integral H.2

/-- **Lemma 5.5(ii)** for the free state with a source. -/
theorem freeState_covarianceDominated (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (H : FreeStateExists g b J h) :
    CovarianceDominated (freeState g b J h) (freeState g b J 0) := fun x y => by
  have hb : ∀ᶠ n in atTop, 0 ≤ fieldCov (boxLaw g b J (box n) h) x y ∧ fieldCov (boxLaw g b J (box n) h) x y ≤ pairMoment (freeState g b J 0) x y := by
    filter_upwards [eventually_mem_box x, eventually_mem_box y] with n hx hy
    exact fieldCov_boxLaw_mem hgb hJ h hx hy
  exact ⟨ge_of_tendsto (tendsto_fieldCov hgb H x y) (hb.mono fun _ hn => hn.1), le_of_tendsto (tendsto_fieldCov hgb H x y) (hb.mono fun _ hn => hn.2)⟩

/-- **Lemma 5.5(iii)** for the free state with a source. -/
theorem freeState_lipschitz (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (H : FreeStateExists g b J h) :
    LipschitzCovarianceBound (freeState g b J h) := by
  intro s F G k l hF hG
  have hν := Sources.hasExpMoments_freeState H
  have tF := isLocal_of_lipschitz hF
  have tG := isLocal_of_lipschitz hG
  refine ⟨tF.memLp hν, tG.memLp hν, ?_⟩
  refine le_of_tendsto_of_tendsto (tF.tendsto_covariance tG (fun n => Sources.hasExpMoments_boxLaw hgb.1 b J (box n) h) hν H.2).abs
    (tendsto_finsetSum s fun x _ => tendsto_finsetSum s fun y _ => ((tendsto_fieldCov hgb H x y).const_mul (k x)).mul_const (l y)) ?_
  filter_upwards [FreeState.tendsto_box.eventually_ge_atTop s] with n hn
  exact boxLaw_lipschitz hgb hJ hn h hF hG

/-- **Lemma 5.5(iv)** for the free state with a source. -/
theorem freeState_subgaussian (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (H₀ : FreeStateExists g b J 0) (H : FreeStateExists g b J h) :
    SubgaussianBy (freeState g b J h) (freeState g b J 0) := by
  intro s f
  have e (μ : Measure Field) : ∫ φ, Real.exp (∑ x ∈ s, f x * (φ x - fieldMean μ x)) ∂μ =
      Real.exp (-∑ x ∈ s, f x * fieldMean μ x) * ∫ φ, Real.exp (linearSum s f φ) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    change Real.exp _ = _ * Real.exp _
    rw [← Real.exp_add, linearSum]
    simp only [mul_sub, sum_sub_distrib]
    ring_nf
  have h1 : Tendsto (fun n => ∫ φ, Real.exp (∑ x ∈ s, f x * (φ x - fieldMean (boxLaw g b J (box n) h) x)) ∂boxLaw g b J (box n) h) atTop
      (𝓝 (∫ φ, Real.exp (∑ x ∈ s, f x * (φ x - fieldMean (freeState g b J h) x)) ∂freeState g b J h)) := by
    simp only [e]
    refine Tendsto.mul ((Real.continuous_exp.tendsto _).comp ?_) ((isLocal_exp_linearSum s f).tendsto_integral H.2)
    exact (tendsto_finsetSum s fun x _ => ((isLocal_apply x).tendsto_integral H.2).const_mul (f x)).neg
  refine le_of_tendsto_of_tendsto h1 ((Real.continuous_exp.tendsto _).comp (Tendsto.div_const
    (tendsto_finsetSum s fun x _ => tendsto_finsetSum s fun y _ => ((tendsto_pairMoment H₀ x y).const_mul |f x|).mul_const |f y|) 2)) ?_
  filter_upwards [FreeState.tendsto_box.eventually_ge_atTop s] with n hn
  exact boxLaw_subgaussian hgb hJ hn h f

/-- **Lemma 5.6** for the free state with a source. -/
theorem freeState_thirdCumulant (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (H₀ : FreeStateExists g b J 0) (H : FreeStateExists g b J h) :
    ThirdCumulantBound (freeState g b J h) (freeState g b J 0) := by
  intro s f₁ f₂ f₃ h₁ h₂ h₃
  have hL (i : Fin 3) : IsLocal (![linearSum s f₁, linearSum s f₂, linearSum s f₃] i) := by fin_cases i <;> exact isLocal_linearSum _ _
  have hq (u v : Field) : Tendsto (fun n => ∑ x ∈ s, ∑ y ∈ s, u x * pairMoment (boxLaw g b J (box n) 0) x y * v y) atTop
      (𝓝 (∑ x ∈ s, ∑ y ∈ s, u x * pairMoment (freeState g b J 0) x y * v y)) :=
    tendsto_finsetSum s fun x _ => tendsto_finsetSum s fun y _ => ((tendsto_pairMoment H₀ x y).const_mul (u x)).mul_const (v y)
  refine le_of_tendsto_of_tendsto (tendsto_jointCumulant hL H.2).abs ((((Real.continuous_exp.tendsto _).comp
    ((hq (fun x => f₁ x + f₂ x) fun x => f₁ x + f₂ x).div_const 2)).const_mul 2).mul (hq f₃ fun x => f₁ x + f₂ x)) ?_
  filter_upwards [FreeState.tendsto_box.eventually_ge_atTop s] with n hn
  exact boxLaw_third hgb hJ hn h h₁ h₂ h₃

end Phi44Eps.Proofs.GrowingSource
