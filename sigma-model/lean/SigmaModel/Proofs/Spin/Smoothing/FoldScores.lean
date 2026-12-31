module

public import SigmaModel.Proofs.Spin.Smoothing.Patch
public import SigmaModel.Proofs.Bg.Sphere.Zonal.Commutes

/-!
# Rotation derivatives of a folded zonal average

The average in L3280 commutes with the score of a sum of translated patches.
At L3282 all patches that affect a score fit within its active window.
-/

public section

open MeasureTheory

namespace SigmaModel.SpinSmoothing

open Bg

private theorem zonalAverage_sum {ι J : Type*} [Fintype ι] [Fintype J] {n : ℕ}
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (q : Config ι n)
    (F : J → Config ι n → ℝ) (hF : ∀ j, Continuous (F j)) :
    zonalAverage ε (fun v => ∑ j, F j v) q = ∑ j, zonalAverage ε (F j) q := by
  simp_rw [ZonalWeighted.zonalAverage_eq_integral q hε hε']
  have : IsProbabilityMeasure (ZonalWeighted.zonalProductLaw q ε) :=
    ZonalWeighted.zonalProductLaw_probability q hε hε'
  exact integral_finsetSum _ fun j _ =>
    (hF j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem rotDeriv_sum {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    {n : ℕ} (F : J → (ι → Amb n) → ℝ) (hF : ∀ a, Differentiable ℝ (F a))
    (v : ι → Amb n) (x : ι) (A : Amb n →L[ℝ] Amb n) :
    rotDeriv x A (fun u => ∑ a, F a u) v = ∑ a, rotDeriv x A (F a) v := by
  simp only [rotDeriv, fderiv_fun_sum fun i _ => (hF i).differentiableAt, sum_apply]

private theorem continuous_rotDeriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (F : (ι → Amb n) → ℝ) (hF : ContDiff ℝ 1 F) (x : ι) (A : Amb n →L[ℝ] Amb n) :
    Continuous (rotDeriv x A F) :=
  (hF.continuous_fderiv (by norm_num)).clm_apply (siteGenerator x A).continuous

/-- A score site in a patch may be differentiated before or after averaging the patch. -/
theorem rotDeriv_zonal_pullback {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype S] [DecidableEq S] {n : ℕ} (hn : 0 < n)
    (e : S ↪ ι) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (F G : (S → Amb n) → ℝ) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (havg : ∀ q : Config S n, G (ambientConfig q) = zonalAverage ε (F ∘ ambientConfig) q)
    (x : ι) (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) (q : Config ι n) :
    rotDeriv x A (G ∘ patchRestriction e) (ambientConfig q) =
      zonalAverage ε (rotDeriv x A (F ∘ patchRestriction e) ∘ ambientConfig) q := by
  classical
  by_cases hx : x ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hx
    have hr (q' : Config ι n) :
        patchRestriction e (ambientConfig q') = ambientConfig (fun y => q' (e y)) := rfl
    have he (q' : Config ι n) :
        rotDeriv (e j) A (F ∘ patchRestriction e) (ambientConfig q') =
          rotDeriv j A F (ambientConfig (fun y => q' (e y))) := by
      rw [rotDeriv_restrict_hit e j A F _ ((hF.differentiable (by norm_num)).differentiableAt), hr]
    rw [rotDeriv_restrict_hit e j A G _ ((hG.differentiable (by norm_num)).differentiableAt), hr]
    have hc := ZonalSmoothingCommutes.proof n hn ε 1 F G hε hε' hF hG havg
      [(j, A)] (by simp) (by simpa using hA) (fun y => q (e y))
    simp only [rotWord] at hc
    rw [hc]
    have hf : StronglyMeasurable (rotDeriv j A F ∘ (ambientConfig : Config S n → S → Amb n)) :=
      ((continuous_rotDeriv F hF j A).comp
        (continuous_pi fun y =>
          continuous_subtype_val.comp (continuous_apply y))).stronglyMeasurable
    have heq : rotDeriv (e j) A (F ∘ patchRestriction e) ∘ ambientConfig =
        fun v => rotDeriv j A F (ambientConfig (fun y => v (e y))) := funext he
    rw [heq]
    exact (zonalAverage_restrict e hε hε' hf q).symm
  · rw [rotDeriv_restrict_miss e x A G _ ((hG.differentiable (by norm_num)).differentiableAt) hx]
    have he (v : Config ι n) :
        rotDeriv x A (F ∘ patchRestriction e) (ambientConfig v) = 0 :=
      rotDeriv_restrict_miss e x A F _ ((hF.differentiable (by norm_num)).differentiableAt) hx
    simp [zonalAverage, he]

theorem rotDeriv_fold_zonal {ι S J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype S] [DecidableEq S] [Fintype J] {n : ℕ} (hn : 0 < n)
    (e : J → S ↪ ι) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (F G : (S → Amb n) → ℝ) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (havg : ∀ q : Config S n, G (ambientConfig q) = zonalAverage ε (F ∘ ambientConfig) q)
    (x : ι) (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) (q : Config ι n) :
    rotDeriv x A (fun v => ∑ a, G (patchRestriction (e a) v)) (ambientConfig q) =
      zonalAverage ε
        (rotDeriv x A (fun v => ∑ a, F (patchRestriction (e a) v)) ∘ ambientConfig) q := by
  have hf (a : J) : ContDiff ℝ 1 (F ∘ patchRestriction (e a)) :=
    hF.comp (patchRestriction (e a)).contDiff
  have hg (a : J) : ContDiff ℝ 1 (G ∘ patchRestriction (e a)) :=
    hG.comp (patchRestriction (e a)).contDiff
  have hcont (a : J) : Continuous
      (rotDeriv x A (F ∘ patchRestriction (e a)) ∘ (ambientConfig : Config ι n → ι → Amb n)) :=
    (continuous_rotDeriv _ (hf a) x A).comp
      (continuous_pi fun y => continuous_subtype_val.comp (continuous_apply y))
  change rotDeriv x A (fun v => ∑ a, (G ∘ patchRestriction (e a)) v) (ambientConfig q) = _
  rw [rotDeriv_sum _ (fun a => (hg a).differentiable (by norm_num))]
  change _ = zonalAverage ε
    ((rotDeriv x A (fun v => ∑ a, (F ∘ patchRestriction (e a)) v)) ∘ ambientConfig) q
  have he : (rotDeriv x A (fun v => ∑ a, (F ∘ patchRestriction (e a)) v) ∘ ambientConfig) =
      fun v : Config ι n => ∑ a, rotDeriv x A (F ∘ patchRestriction (e a)) (ambientConfig v) :=
    funext fun v => rotDeriv_sum _ (fun a => (hf a).differentiable (by norm_num)) _ x A
  rw [he]
  change _ = zonalAverage ε (fun v => ∑ a,
    (rotDeriv x A (F ∘ patchRestriction (e a)) ∘ ambientConfig) v) q
  rw [zonalAverage_sum hε hε' q _ hcont]
  exact Finset.sum_congr rfl fun a _ =>
    rotDeriv_zonal_pullback hn (e a) hε hε' F G hF hG havg x A hA q

/-- Moving exterior spins leaves the folded derivative at the score site fixed. -/
theorem rotDeriv_fold_congr {ι S J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype S] [DecidableEq S] [Fintype J] {n : ℕ}
    (e : J → S ↪ ι) (H : Finset ι) (x : ι)
    (hH : ∀ a, x ∈ Set.range (e a) → ∀ i, e a i ∈ H)
    (F : (S → Amb n) → ℝ) (hF : ContDiff ℝ 1 F) (A : Amb n →L[ℝ] Amb n)
    (v w : ι → Amb n) (heq : ∀ y ∈ H, v y = w y) :
    rotDeriv x A (fun u => ∑ a, F (patchRestriction (e a) u)) v =
      rotDeriv x A (fun u => ∑ a, F (patchRestriction (e a) u)) w := by
  have hf (a : J) : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hfcomp (a : J) : Differentiable ℝ (F ∘ patchRestriction (e a)) :=
    (hf a).comp (patchRestriction (e a)).differentiable
  change rotDeriv x A (fun u => ∑ a, (F ∘ patchRestriction (e a)) u) v =
    rotDeriv x A (fun u => ∑ a, (F ∘ patchRestriction (e a)) u) w
  rw [rotDeriv_sum _ hfcomp, rotDeriv_sum _ hfcomp]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hx : x ∈ Set.range (e a)
  · have he : patchRestriction (e a) v = patchRestriction (e a) w :=
      funext fun j => heq (e a j) (hH a hx j)
    obtain ⟨j, rfl⟩ := hx
    rw [rotDeriv_restrict_hit (e a) j A F v (hf a).differentiableAt,
      rotDeriv_restrict_hit (e a) j A F w (hf a).differentiableAt, he]
  · rw [rotDeriv_restrict_miss (e a) x A F v (hf a).differentiableAt hx,
      rotDeriv_restrict_miss (e a) x A F w (hf a).differentiableAt hx]

end SigmaModel.SpinSmoothing
