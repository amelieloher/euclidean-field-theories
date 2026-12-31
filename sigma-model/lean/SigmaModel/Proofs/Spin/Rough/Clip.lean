module

public import SigmaModel.Proofs.Spin.Rough.Fold
import SigmaModel.Proofs.Loc.Near.SmoothWords
public import SigmaModel.Proofs.Loc.Score.Chart
import SigmaModel.Proofs.Loc.Near.FoldedRoot
import SigmaModel.Proofs.Loc.ActionDerivative.Ambient
import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# First derivatives of the clipped bulk terms in `SpinRoughAction`

L3267–L3274. Clipping takes place inside the open domain of the smooth term.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace SigmaModel.SpinRough

open LocScore LocNear

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (T : Periods G)

omit [AddCommGroup G] [Fintype G] in
theorem siteCurve_continuous (x : G) {A : Amb n →L[ℝ] Amb n} (hA : Bg.SpinSkew A) :
    Continuous (fun v : Config G n × ℝ => siteCurve x A v.1 v.2) := by
  classical
  apply continuous_pi
  intro y
  have hc : Continuous (fun v : Config G n × ℝ => (siteCurve x A v.1 v.2 y : Amb n)) := by
    simp only [siteCurve_apply x hA]
    by_cases hy : y = x
    · subst y
      simp only [ite_true]
      have h : Continuous (fun t : ℝ => NormedSpace.exp (t • A)) :=
        continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const' A t).continuousAt
      exact (h.comp continuous_snd).clm_apply
        ((continuous_apply x).comp continuous_fst).subtype_val
    · simp only [ite_eq_right hy]
      exact ((continuous_apply y).comp continuous_fst).subtype_val
  exact hc.subtype_mk (fun v => (siteCurve x A v.1 v.2 y).property)

omit [AddCommGroup G] in
theorem continuous_score_measurable (x : G) {A : Amb n →L[ℝ] Amb n} (hA : Bg.SpinSkew A)
    {F : Config G n → ℝ} (hF : Continuous F)
    (hd : ∀ q : Config G n, DifferentiableAt ℝ (fun t => F (siteCurve x A q t)) 0) :
    StronglyMeasurable (locWordDeriv [(x, A)] F) := by
  have hc : Continuous (Function.uncurry fun q t => F (siteCurve x A q t)) :=
    hF.comp (siteCurve_continuous x hA)
  have hm := (measurable_deriv_with_param hc).comp
    (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))
  have he : locWordDeriv [(x, A)] F = fun q => deriv (fun t => F (siteCurve x A q t)) 0 :=
    funext fun q => wordDeriv_singleton x A q F (hd q).hasDerivAt
  rw [he]
  exact hm.stronglyMeasurable

private theorem edge_clip :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
      (T : Periods G) {u : ℝ}, 0 < u → ∀ e : EdgeOf G,
      let f := fun v : G → Amb n => Bg.descendingCutoff 1 2 (‖chordMap T e v‖ / u - 1)
      ContDiff ℝ 1 f ∧ ∀ v, ‖fderiv ℝ f v‖ ≤ C / u := by
  obtain ⟨C, hC, h⟩ := Bg.RescaledCutoff.proof 1
  obtain ⟨hs, _, hplateau, _, hb⟩ := h 1 2 (by norm_num)
  refine ⟨2 * C, by positivity, ?_⟩
  intro G _ _ n T u hu e f
  have hf : ContDiff ℝ 1 f := by
    rw [contDiff_iff_contDiffAt]
    intro v
    by_cases hv : chordMap T e v = 0
    · have hnear : ∀ᶠ w in 𝓝 v, ‖chordMap T e w‖ < u :=
        (chordMap T e).continuous.norm.continuousAt.eventually_lt continuousAt_const
          (by simpa [hv] using hu)
      refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hnear] with w hw
      have hh : ‖chordMap T e w‖ / u ≤ 1 := (div_le_iff₀ hu).mpr (by simpa using hw.le)
      exact hplateau _ (by linarith)
    · have hd : ContDiffAt ℝ 1 (fun v : G → Amb n => ‖chordMap T e v‖) v :=
        (contDiffAt_norm ℝ hv).comp v (chordMap T e).contDiff.contDiffAt
      exact (hs.of_le (by simp)).contDiffAt.comp v ((hd.div_const u).sub contDiffAt_const)
  refine ⟨hf, fun v => ?_⟩
  have hC' : LipschitzWith ⟨C, hC.le⟩ (Bg.descendingCutoff 1 2) := by
    apply lipschitzWith_of_nnnorm_deriv_le (hs.differentiable (by simp))
    intro z
    have hbd := hb z
    norm_num [iteratedDeriv_succ] at hbd
    exact_mod_cast (show ‖deriv (Bg.descendingCutoff 1 2) z‖ ≤ C by
      simpa [Real.norm_eq_abs] using hbd)
  apply norm_fderiv_le_of_lipschitz ℝ (C := ⟨2 * C / u, by positivity⟩)
  apply LipschitzWith.of_dist_le_mul
  intro v w
  change dist (f v) (f w) ≤ 2 * C / u * dist v w
  calc
    _ ≤ C * dist (‖chordMap T e v‖ / u - 1) (‖chordMap T e w‖ / u - 1) :=
      hC'.dist_le_mul _ _
    _ ≤ 2 * C / u * dist v w := by
      rw [Real.dist_eq, dist_eq_norm]
      have hsub := abs_norm_sub_norm_le (chordMap (n := n) T e v) (chordMap T e w)
      rw [← map_sub] at hsub
      have hmap := ((chordMap (n := n) T e).le_opNorm (v - w)).trans
        (mul_le_mul_of_nonneg_right (norm_chordMap T e) (norm_nonneg _))
      rw [show ‖chordMap T e v‖ / u - 1 - (‖chordMap T e w‖ / u - 1) =
        (‖chordMap T e v‖ - ‖chordMap T e w‖) / u by ring, abs_div, abs_of_pos hu]
      have hb' := div_le_div_of_nonneg_right (hsub.trans hmap) hu.le
      calc
        _ ≤ C * (2 * ‖v - w‖ / u) := mul_le_mul_of_nonneg_left hb' hC.le
        _ = _ := by ring

omit [Fintype G] in
private theorem mask_value (u : ℝ) (X : Finset (EdgeOf G)) (q : Config G n) :
    0 ≤ torusMask T u X q ∧ torusMask T u X q ≤ 1 := by
  obtain ⟨_, _, h⟩ := Bg.RescaledCutoff.proof 1
  have hb := (h 1 2 (by norm_num)).2.1
  unfold torusMask
  exact ⟨Finset.prod_nonneg fun e _ => (hb _).1,
    Finset.prod_le_one₀ (fun e _ => (hb _).1) (fun e _ => (hb _).2)⟩

omit [Fintype G] in
theorem mask_plateau {u : ℝ} (hu : 0 < u) {X : Finset (EdgeOf G)} (q : Config G n)
    (hs : T.Short u X q) : torusMask T u X q = 1 := by
  obtain ⟨_, _, h⟩ := Bg.RescaledCutoff.proof 1
  unfold torusMask
  apply Finset.prod_eq_one
  intro e he
  have hh : ‖T.diff q e‖ / u ≤ 1 := (div_le_iff₀ hu).mpr (by simpa using hs e he)
  exact (h 1 2 (by norm_num)).2.2.1 _ (by linarith)

omit [Fintype G] in
private theorem mask_vanish {u : ℝ} (hu : 0 < u) {X : Finset (EdgeOf G)} (q : Config G n)
    {e : EdgeOf G} (he : e ∈ X) (hs : 3 * u ≤ ‖T.diff q e‖) : torusMask T u X q = 0 := by
  obtain ⟨_, _, h⟩ := Bg.RescaledCutoff.proof 1
  unfold torusMask
  exact Finset.prod_eq_zero he ((h 1 2 (by norm_num)).2.2.2.1 (‖T.diff q e‖ / u - 1)
    (by linarith [(le_div_iff₀ hu).mpr hs]))

omit [Fintype G] in
private theorem chord_norm_continuous (e : EdgeOf G) :
    Continuous (fun q : Config G n => ‖T.diff q e‖) := by
  exact (((continuous_apply (T.tip e)).subtype_val).sub
    (continuous_apply e.1).subtype_val).norm

omit [Fintype G] in
private theorem mask_continuous (u : ℝ) (X : Finset (EdgeOf G)) :
    Continuous (torusMask (n := n) T u X) := by
  obtain ⟨_, _, h⟩ := Bg.RescaledCutoff.proof 1
  unfold torusMask
  refine continuous_finsetProd X fun e _ => ?_
  exact (h 1 2 (by norm_num)).1.continuous.comp
    (((chord_norm_continuous (n := n) T e).div_const u).sub continuous_const)

theorem clip_continuous {M : ℕ} {u δ : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    {F : TermFamily ℝ n G} (hF : F.IsRegular T 8 M u 64 δ)
    (o : G) (P : Finset G) (X : Finset (EdgeOf G)) :
    Continuous (fun q => F o P X q * torusMask T u X q) := by
  classical
  obtain ⟨N, hN, _⟩ := hF.bound
  obtain ⟨_, _, hamb⟩ := smooth_term_ambient 8
  rw [continuous_iff_continuousAt]
  intro q
  by_cases hq : ∀ e ∈ X, ‖T.diff q e‖ < 4 * u
  · obtain ⟨f, hf, hfd, _⟩ := hamb T o X (F o P X) q u (N o P X)
      hu hu' hq (hN o P X) (hF.smooth o P X q hq)
    have hc : ContinuousAt (F o P X) q := by
      have hfcont : ContinuousAt (fun p => f (Bg.ambientConfig p)) q :=
        hfd.continuousAt.comp ((LocDerivative.ambientConfig_continuous (n := n)).continuousAt)
      simpa only [hf] using hfcont
    exact hc.mul (mask_continuous (n := n) T u X).continuousAt
  · push Not at hq
    obtain ⟨e, he, hq⟩ := hq
    have hh : ∀ᶠ p in 𝓝 q, 3 * u < ‖T.diff p e‖ :=
      continuousAt_const.eventually_lt (chord_norm_continuous (n := n) T e).continuousAt
        (by linarith)
    have heq : (fun p => F o P X p * torusMask T u X p) =ᶠ[𝓝 q] (fun _ => (0 : ℝ)) := by
      filter_upwards [hh] with p hp
      rw [mask_vanish T hu p he hp.le, mul_zero]
    exact continuousAt_const.congr_of_eventuallyEq heq

omit [AddCommGroup G] in
theorem ambientCurve_deriv (q : Config G n) (x : G)
    {O : Amb n →L[ℝ] Amb n} (hO : Bg.SpinSkew O) (hO₁ : ‖O‖ ≤ 1) :
    ∃ v : G → Amb n, ‖v‖ ≤ 1 ∧
      HasDerivAt (fun t => Bg.ambientConfig (siteCurve x O q t)) v 0 := by
  classical
  let v (y : G) := if y = x then O (q x) else 0
  refine ⟨v, (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun y => ?_), ?_⟩
  · dsimp [v]
    split_ifs
    · exact (O.le_opNorm (q x)).trans (by simpa using hO₁)
    · simp
  · exact hasDerivAt_pi.mpr (fun y => hasDerivAt_siteCurve x hO q y)

omit [AddCommGroup G] [Fintype G] in
theorem siteCurve_continuous_time (x : G) {O : Amb n →L[ℝ] Amb n} (hO : Bg.SpinSkew O)
    (q : Config G n) : Continuous (siteCurve x O q) := by
  let f (v : Config G n × ℝ) := siteCurve x O v.1 v.2
  let g (t : ℝ) := (q, t)
  have hf : Continuous f := siteCurve_continuous (G := G) x hO
  have hg : Continuous g := continuous_const.prodMk continuous_id
  have he : siteCurve x O q = f ∘ g := rfl
  rw [he]
  exact hf.comp hg

omit [Fintype G] in
private theorem mask_zero_along {u : ℝ} (hu : 0 < u)
    {X : Finset (EdgeOf G)} {e : EdgeOf G} (he : e ∈ X)
    (q : Config G n) (hlong : 4 * u ≤ ‖T.diff q e‖)
    (x : G) {O : Amb n →L[ℝ] Amb n} (hO : Bg.SpinSkew O) :
    ∀ᶠ t in 𝓝 (0 : ℝ), torusMask T u X (siteCurve x O q t) = 0 := by
  let p : ℝ → Config G n := siteCurve x O q
  have hcont : Continuous (fun t : ℝ => ‖T.diff (p t) e‖) :=
    (chord_norm_continuous (n := n) T e).comp (siteCurve_continuous_time x hO q)
  have hgt : 3 * u < ‖T.diff (p 0) e‖ := by
    change 3 * u < ‖T.diff (siteCurve x O q 0) e‖
    rw [siteCurve_zero x hO q]
    exact (show 3 * u < 4 * u by linarith only [hu]).trans_le hlong
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), 3 * u < ‖T.diff (p t) e‖ :=
    continuousAt_const.eventually_lt hcont.continuousAt hgt
  exact hnear.mono (fun t ht => mask_vanish T hu (p t) he ht.le)

omit [Fintype G] in
private theorem clipped_zero_deriv {u : ℝ} (hu : 0 < u) (F : Config G n → ℝ)
    {X : Finset (EdgeOf G)} {e : EdgeOf G} (he : e ∈ X)
    (q : Config G n) (hlong : 4 * u ≤ ‖T.diff q e‖)
    (x : G) {O : Amb n →L[ℝ] Amb n} (hO : Bg.SpinSkew O) :
    HasDerivAt (fun t => F (siteCurve x O q t) * torusMask T u X (siteCurve x O q t)) 0 0 := by
  have hnear := mask_zero_along T hu he q hlong x hO
  have heq : (fun t => F (siteCurve x O q t) * torusMask T u X (siteCurve x O q t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun _ => (0 : ℝ)) :=
    hnear.mono (fun t ht => by
      change F (siteCurve x O q t) * torusMask T u X (siteCurve x O q t) = 0
      rw [ht, mul_zero])
  exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq heq

theorem clipped_term_deriv :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
      (T : Periods G) {M : ℕ} {u δ : ℝ} (_hu : 0 < u) (_hu' : u ≤ 1)
      {F : TermFamily ℝ n G} (_hF : F.IsRegular T 8 M u 64 δ)
      (o : G) (P : Finset G) (X : Finset (EdgeOf G)) (N : ℝ)
      (_hN : T.JetLe 8 u o X (F o P X) N) (q : Config G n)
      (x : G) (O : Amb n →L[ℝ] Amb n) (_hO : Bg.SpinSkew O) (_hO₁ : ‖O‖ ≤ 1),
      ∃ d : ℝ, HasDerivAt (fun t => F o P X (siteCurve x O q t) *
        torusMask T u X (siteCurve x O q t)) d 0 ∧
        |d| ≤ C * N * (1 + X.card) / u := by
  classical
  obtain ⟨C, hC, hamb⟩ := smooth_term_ambient 8
  obtain ⟨C₀, hC₀, hclip⟩ := edge_clip
  obtain ⟨_, _, hprofile⟩ := Bg.RescaledCutoff.proof 1
  refine ⟨C * (1 + C₀), by positivity, ?_⟩
  intro G _ _ n T M u δ hu hu' F hF o P X N hN q x O hO hO₁
  let p := Bg.ambientConfig q
  let ψ := fun t => Bg.ambientConfig (siteCurve x O q t)
  have hψ₀ : ψ 0 = p := by rw [show ψ 0 = Bg.ambientConfig (siteCurve x O q 0) from rfl,
    siteCurve_zero x hO q]
  obtain ⟨v, hv, hψ⟩ := ambientCurve_deriv q x hO hO₁
  have hN₀ : 0 ≤ N := jet_nonneg T o X _ (fun _ => q x) hu.le
    (fun e _ => by simp [Periods.diff, show 0 < 4 * u by positivity]) hN
  by_cases hq : ∀ e ∈ X, ‖T.diff q e‖ < 4 * u
  · obtain ⟨f, hf, hfd, hj⟩ := hamb T o X (F o P X) q u N hu hu' hq hN
      (hF.smooth o P X q hq)
    let g (e : EdgeOf G) (y : G → Amb n) :=
      Bg.descendingCutoff 1 2 (‖chordMap T e y‖ / u - 1)
    let d (e : EdgeOf G) := fderiv ℝ (g e) p v
    have hdg (e : EdgeOf G) :
        HasDerivAt (fun t => g e (ψ t)) (d e) 0 := by
      have h' := ((hclip (n := n) T hu e).1.differentiable (by decide) (ψ 0)).hasFDerivAt
      simpa only [hψ₀, d, g, Function.comp_def] using h'.comp_hasDerivAt 0 hψ
    have hg (e : EdgeOf G) : |d e| ≤ C₀ / u :=
      ((fderiv ℝ (g e) p).le_opNorm v).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hv).trans ((hclip T hu e).2 p))
    have hterm : HasDerivAt (fun t => F o P X (siteCurve x O q t))
        (fderiv ℝ f p v) 0 := by
      have h := (hfd.differentiableAt (by norm_num)).hasFDerivAt
      have h' : HasFDerivAt f (fderiv ℝ f (ψ 0)) (ψ 0) := by simpa only [hψ₀] using h
      simpa only [Function.comp_def, ψ, hψ₀, hf] using h'.comp_hasDerivAt 0 hψ
    have hM := HasDerivAt.fun_finsetProd (u := X) (fun e _ => hdg e)
    have hM' : HasDerivAt (fun t => torusMask T u X (siteCurve x O q t))
        (∑ e ∈ X, (∏ k ∈ X.erase e, g k p) * d e) 0 := by
      simpa only [torusMask, g, hψ₀, ψ, chordMap, Periods.diff, Bg.ambientConfig,
        sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] using hM
    have hdb : |∑ e ∈ X, (∏ k ∈ X.erase e, g k p) * d e| ≤ X.card * (C₀ / u) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun e _ => ?_
      rw [abs_mul, Finset.abs_prod]
      have bound k := (hprofile 1 2 (by norm_num)).2.1 (‖chordMap T k p‖ / u - 1)
      have hb : (∏ k ∈ X.erase e, |g k p|) ≤ 1 := by
        apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
        intro k _
        exact (abs_of_nonneg (bound k).1).symm ▸ (bound k).2
      exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans (hg e)
    refine ⟨_, hterm.mul hM', ?_⟩
    rw [siteCurve_zero x hO q]
    have hf₀ : |F o P X q| ≤ C * N := by
      rw [← hf q, ← Real.norm_eq_abs]
      simpa using hj 0 (Nat.zero_le _)
    have hf₁ : |fderiv ℝ f p v| ≤ C * N / u := by
      refine ((fderiv ℝ f p).le_opNorm v).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hv).trans ?_)
      simpa [div_eq_mul_inv] using hj 1 (by decide)
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    rw [abs_of_nonneg (mask_value T u X q).1]
    calc
      _ ≤ C * N / u + C * N * (X.card * (C₀ / u)) :=
        add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (mask_value T u X q).2).trans hf₁)
          (mul_le_mul hf₀ hdb (abs_nonneg _) (by positivity))
      _ = (C * N) * (1 + (X.card : ℝ) * C₀) / u := by ring
      _ ≤ (C * N) * ((1 + C₀) * (1 + (X.card : ℝ))) / u := by
        apply div_le_div_of_nonneg_right _ hu.le
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le hN₀)
        nlinarith only [hC₀.le, Nat.cast_nonneg (α := ℝ) X.card]
      _ = _ := by ring
  · push Not at hq
    obtain ⟨e, he, hq⟩ := hq
    exact ⟨0, clipped_zero_deriv T hu (F o P X) he q hq x hO,
      by rw [abs_zero]; positivity⟩

end SigmaModel.SpinRough








