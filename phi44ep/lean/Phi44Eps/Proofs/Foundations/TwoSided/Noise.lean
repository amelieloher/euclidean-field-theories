module

public import Phi44Eps.Proofs.Foundations.Reversible.Wiener.Basic
public import Phi44Eps.Defs.P1b.Noise
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Tactic.Abel

/-!
# Brownian motion on the whole time axis

Background for paper `paper/phi44eps.tex`, line 8398 ("for `t ∈ ℝ`", "driven by one Brownian motion"). A path `z` of the Wiener measure for the sites `X ⊕ X` consists of two independent paths with values in `ℝ^X`; one is used for the times
`t ≥ 0`, the other one for the times `t ≤ 0` (`bm z`). The covariance is `min(s⁺,t⁺) + min(s⁻,t⁻)`, which is `s⁺ + t⁻` for `s ≤ t`. So, for every real `s`, the increments after `s` (`after s z`) are
independent Brownian motions, and independent of the increments before `s` (`before s z`).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Phi44Eps.Proofs.TwoSided

open Reversible Reversible.Wiener

variable {X : Type*} [Fintype X]

/-- The Brownian motion on the whole time axis, with the value `0` at the time `0`. -/
@[expose] public noncomputable def bm (z : WienerPath (X ⊕ X)) (s : ℝ) (x : X) : ℝ :=
  (z s.toNNReal (Sum.inl x) - z 0 (Sum.inl x)) + (z (-s).toNNReal (Sum.inr x) - z 0 (Sum.inr x))

public theorem continuous_bm (z : WienerPath (X ⊕ X)) (x : X) : Continuous fun s => bm z s x := by
  have h (i : X ⊕ X) : Continuous fun t : ℝ≥0 => z t i := (PiLp.continuous_apply 2 (fun _ : X ⊕ X => ℝ) i).comp z.continuous
  have h1 : Continuous fun s : ℝ => z s.toNNReal (Sum.inl x) := (h _).comp continuous_real_toNNReal
  have h2 : Continuous fun s : ℝ => z (-s).toNNReal (Sum.inr x) := (h _).comp (continuous_real_toNNReal.comp continuous_neg)
  exact (h1.sub continuous_const).add (h2.sub continuous_const)

public theorem measurable_bm (s : ℝ) (x : X) : Measurable fun z : WienerPath (X ⊕ X) => bm z s x := by
  have h (t : ℝ≥0) (i : X ⊕ X) : Measurable fun z : WienerPath (X ⊕ X) => (z t i : ℝ) := measurable_eval_coord t i
  have h1 : Measurable fun z : WienerPath (X ⊕ X) => (z s.toNNReal (Sum.inl x) : ℝ) - z 0 (Sum.inl x) := (h _ _).sub (h _ _)
  have h2 : Measurable fun z : WienerPath (X ⊕ X) => (z (-s).toNNReal (Sum.inr x) : ℝ) - z 0 (Sum.inr x) := (h _ _).sub (h _ _)
  exact h1.add h2

/-- A path in the Euclidean space with given coordinates. -/
private noncomputable def mkPath (f : ℝ≥0 → X → ℝ) (hf : ∀ x, Continuous fun t => f t x) : WienerPath X :=
  ⟨fun t => WithLp.toLp 2 (f t), (PiLp.continuous_toLp 2 _).comp (continuous_pi hf)⟩

private theorem measurable_mkPath {Z : Type*} [MeasurableSpace Z] {f : Z → ℝ≥0 → X → ℝ} (hf : ∀ z x, Continuous fun t => f z t x) (hm : ∀ t x, Measurable fun z => f z t x) :
    Measurable fun z => mkPath (f z) (hf z) :=
  ContinuousMap.measurable_iff_eval.2 fun t => (PiLp.continuous_toLp 2 (fun _ : X => ℝ)).measurable.comp (measurable_pi_iff.2 fun x => hm t x)

private theorem continuous_after (s : ℝ) (z : WienerPath (X ⊕ X)) (x : X) : Continuous fun t : ℝ≥0 => bm z (s + t) x - bm z s x :=
  ((continuous_bm z x).comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const

private theorem continuous_before (s : ℝ) (z : WienerPath (X ⊕ X)) (x : X) : Continuous fun t : ℝ≥0 => bm z (s - t) x - bm z s x :=
  ((continuous_bm z x).comp (continuous_const.sub NNReal.continuous_coe)).sub continuous_const

/-- The increments after the time `s`. -/
public noncomputable def after (s : ℝ) (z : WienerPath (X ⊕ X)) : WienerPath X := mkPath (fun t x => bm z (s + t) x - bm z s x) (continuous_after s z)

/-- The increments before the time `s`, backwards. -/
public noncomputable def before (s : ℝ) (z : WienerPath (X ⊕ X)) : WienerPath X := mkPath (fun t x => bm z (s - t) x - bm z s x) (continuous_before s z)

public theorem after_apply (s : ℝ) (z : WienerPath (X ⊕ X)) (t : ℝ≥0) (x : X) : after s z t x = bm z (s + t) x - bm z s x := by rfl

public theorem before_apply (s : ℝ) (z : WienerPath (X ⊕ X)) (t : ℝ≥0) (x : X) : before s z t x = bm z (s - t) x - bm z s x := by rfl

public theorem measurable_after (s : ℝ) : Measurable (after s : WienerPath (X ⊕ X) → WienerPath X) :=
  measurable_mkPath (fun z => continuous_after s z) fun _ _ => (measurable_bm _ _).sub (measurable_bm _ _)

public theorem measurable_before (s : ℝ) : Measurable (before s : WienerPath (X ⊕ X) → WienerPath X) :=
  measurable_mkPath (fun z => continuous_before s z) fun _ _ => (measurable_bm _ _).sub (measurable_bm _ _)

/-! ### Mean and covariance -/

private theorem gaussian_bm : IsGaussianProcess (fun (p : X × ℝ) (z : WienerPath (X ⊕ X)) => bm z p.2 p.1) (wienerMeasure (X ⊕ X)) := by
  classical
  refine (isStandard_wienerMeasure (X ⊕ X)).gaussian.of_isGaussianProcess fun p => ?_
  exact ⟨{(Sum.inl p.1, p.2.toNNReal), (Sum.inl p.1, 0), (Sum.inr p.1, (-p.2).toNNReal), (Sum.inr p.1, 0)},
    (ContinuousLinearMap.proj ⟨(Sum.inl p.1, p.2.toNNReal), by simp⟩ - ContinuousLinearMap.proj ⟨(Sum.inl p.1, 0), by simp⟩) +
      (ContinuousLinearMap.proj ⟨(Sum.inr p.1, (-p.2).toNNReal), by simp⟩ - ContinuousLinearMap.proj ⟨(Sum.inr p.1, 0), by simp⟩), fun z => rfl⟩

private theorem memLp_bm (s : ℝ) (x : X) : MemLp (fun z : WienerPath (X ⊕ X) => bm z s x) 2 (wienerMeasure (X ⊕ X)) :=
  (gaussian_bm.hasGaussianLaw_eval (x, s)).memLp_two

private theorem ae_bm (s : ℝ) (x : X) :
    (fun z : WienerPath (X ⊕ X) => bm z s x) =ᵐ[wienerMeasure (X ⊕ X)] fun z => z s.toNNReal (Sum.inl x) + z (-s).toNNReal (Sum.inr x) := by
  filter_upwards [start_wienerMeasure (X ⊕ X)] with z hz
  simp [bm, hz]

private theorem integral_coord (t : ℝ≥0) (i : X ⊕ X) : ∫ z, z t i ∂wienerMeasure (X ⊕ X) = 0 := by
  have h := (isStandard_wienerMeasure (X ⊕ X)).increment i 0 t bot_le
  have hm : Measurable fun z : WienerPath (X ⊕ X) => z t i - z 0 i := (measurable_eval_coord t i).sub (measurable_eval_coord 0 i)
  have h1 : ∫ z, (z t i - z 0 i) ∂wienerMeasure (X ⊕ X) = 0 := by
    have h2 := integral_map (μ := wienerMeasure (X ⊕ X)) hm.aemeasurable (f := fun y : ℝ => y) (by fun_prop)
    rw [← h2, h, integral_id_gaussianReal]
  rw [← h1]
  refine integral_congr_ae ?_
  filter_upwards [start_wienerMeasure (X ⊕ X)] with z hz
  simp [hz]

private theorem integral_bm (s : ℝ) (x : X) : ∫ z, bm z s x ∂wienerMeasure (X ⊕ X) = 0 := by
  have h := isStandard_wienerMeasure (X ⊕ X)
  rw [integral_congr_ae (ae_bm s x), integral_add ((h.memLp_two _ _).integrable one_le_two) ((h.memLp_two _ _).integrable one_le_two), integral_coord, integral_coord, add_zero]

private theorem cov_congr {P : Measure (WienerPath (X ⊕ X))} {f f' g g' : WienerPath (X ⊕ X) → ℝ} (hf : f =ᵐ[P] f') (hg : g =ᵐ[P] g') : cov[f, g; P] = cov[f', g'; P] := by
  unfold covariance
  rw [integral_congr_ae hf, integral_congr_ae hg]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with z h1 h2
  rw [h1, h2]

private theorem cov_add_add {P : Measure (WienerPath (X ⊕ X))} [IsProbabilityMeasure P] {f f' g g' : WienerPath (X ⊕ X) → ℝ} (hf : MemLp f 2 P) (hf' : MemLp f' 2 P) (hg : MemLp g 2 P)
    (hg' : MemLp g' 2 P) : cov[fun z => f z + f' z, fun z => g z + g' z; P] = cov[f, g; P] + cov[f, g'; P] + (cov[f', g; P] + cov[f', g'; P]) := by
  change cov[f + f', g + g'; P] = _
  rw [covariance_add_left hf hf' (hg.add hg'), covariance_add_right hf hg hg', covariance_add_right hf' hg hg']

private theorem cov_bm_ne {x y : X} (hxy : x ≠ y) (s t : ℝ) : cov[fun z => bm z s x, fun z => bm z t y; wienerMeasure (X ⊕ X)] = 0 := by
  have h := isStandard_wienerMeasure (X ⊕ X)
  rw [cov_congr (ae_bm s x) (ae_bm t y), cov_add_add (h.memLp_two _ _) (h.memLp_two _ _) (h.memLp_two _ _) (h.memLp_two _ _),
    h.covariance_ne _ _ _ _ (by simpa using hxy), h.covariance_ne _ _ _ _ (by simp), h.covariance_ne _ _ _ _ (by simp), h.covariance_ne _ _ _ _ (by simpa using hxy)]
  simp

private theorem cov_bm (x : X) {s t : ℝ} (hst : s ≤ t) : cov[fun z => bm z s x, fun z => bm z t x; wienerMeasure (X ⊕ X)] = max s 0 + max (-t) 0 := by
  have h := isStandard_wienerMeasure (X ⊕ X)
  rw [cov_congr (ae_bm s x) (ae_bm t x), cov_add_add (h.memLp_two _ _) (h.memLp_two _ _) (h.memLp_two _ _) (h.memLp_two _ _),
    h.covariance_same, h.covariance_same, h.covariance_ne _ _ _ _ (by simp), h.covariance_ne _ _ _ _ (by simp),
    min_eq_left (NNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hst)), min_eq_right (NNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal (neg_le_neg hst)))]
  simp

private theorem cov_increments (x y : X) (a b c d : ℝ) :
    cov[fun z => bm z a x - bm z b x, fun z => bm z c y - bm z d y; wienerMeasure (X ⊕ X)] =
      cov[fun z => bm z a x, fun z => bm z c y; wienerMeasure (X ⊕ X)] - cov[fun z => bm z a x, fun z => bm z d y; wienerMeasure (X ⊕ X)] -
        (cov[fun z => bm z b x, fun z => bm z c y; wienerMeasure (X ⊕ X)] - cov[fun z => bm z b x, fun z => bm z d y; wienerMeasure (X ⊕ X)]) := by
  rw [covariance_fun_sub_fun_sub (memLp_bm _ _) (memLp_bm _ _) (memLp_bm _ _) (memLp_bm _ _)]
  ring

private theorem pos_sub_neg (s : ℝ) : max s 0 - max (-s) 0 = s := by
  rcases le_total 0 s with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]

/-! ### The increments after a time -/

/-- Increments of the Brownian motion are a Gaussian process. -/
private theorem gaussian_increments {T : Type*} (x : T → X) (a b : T → ℝ) :
    IsGaussianProcess (fun (p : T) (z : WienerPath (X ⊕ X)) => bm z (a p) (x p) - bm z (b p) (x p)) (wienerMeasure (X ⊕ X)) := by
  classical
  refine gaussian_bm.of_isGaussianProcess fun p => ?_
  exact ⟨{(x p, a p), (x p, b p)}, ContinuousLinearMap.proj ⟨(x p, a p), by simp⟩ - ContinuousLinearMap.proj ⟨(x p, b p), by simp⟩, fun z => rfl⟩

/-- The increments after `s` are a white noise on `[0,∞) × X`. -/
public theorem isSiteNoise_after (s : ℝ) : IsSiteNoise (fun (x : X) (t : ℝ≥0) z => bm z (s + t) x - bm z s x) (wienerMeasure (X ⊕ X)) where
  brownian x := by
    refine ⟨(gaussian_increments (fun _ : ℝ≥0 => x) (fun t => s + t) fun _ => s).isPreBrownianReal_of_covariance (fun t => ?_) fun a b hab => ?_, ae_of_all _ fun z => continuous_after s z x⟩
    · rw [integral_sub ((memLp_bm _ _).integrable one_le_two) ((memLp_bm _ _).integrable one_le_two), integral_bm, integral_bm, sub_zero]
    · have hab' : (a : ℝ) ≤ b := NNReal.coe_le_coe.2 hab
      have hs1 : s ≤ s + a := le_add_of_nonneg_right a.2
      have hs2 : s ≤ s + b := le_add_of_nonneg_right b.2
      rw [cov_increments, cov_bm x (add_le_add_right hab' s), covariance_comm (fun z => bm z (s + a) x) (fun z => bm z s x), cov_bm x hs1, cov_bm x hs2, cov_bm x le_rfl]
      linarith only [pos_sub_neg s, pos_sub_neg (s + a)]
  indep := by
    refine IsGaussianProcess.iIndepFun_of_covariance_eq_zero (X := fun (x : X) (t : ℝ≥0) z => bm z (s + t) x - bm z s x)
      (gaussian_increments (fun p : (_ : X) × ℝ≥0 => p.1) (fun p => s + p.2) fun _ => s) (fun x t => ((measurable_bm _ _).sub (measurable_bm _ _)).aemeasurable) fun x y hxy a b => ?_
    rw [cov_increments, cov_bm_ne hxy, cov_bm_ne hxy, cov_bm_ne hxy, cov_bm_ne hxy]
    simp

/-- The path of the increments after `s` has the Wiener law. -/
public theorem map_after (s : ℝ) : (wienerMeasure (X ⊕ X)).map (after s) = wienerMeasure X :=
  (isWienerLaw_iff X).1 (isStandard_map_of_brownian (isSiteNoise_after s).brownian (isSiteNoise_after s).indep (measurable_after s).aemeasurable
    (ae_of_all _ fun _ _ _ => rfl)).isWienerLaw

/-- The σ-algebra of the paths is generated by the coordinates. -/
private theorem measurableSpace_eq_comap_coord :
    (inferInstance : MeasurableSpace (WienerPath X)) = MeasurableSpace.comap (fun (γ : WienerPath X) (p : X × ℝ≥0) => γ p.2 p.1) inferInstance := by
  refine le_antisymm ?_ (measurable_pi_iff.2 fun p : X × ℝ≥0 => measurable_eval_coord p.2 p.1).comap_le
  let T : (X × ℝ≥0 → ℝ) → ℝ≥0 → EuclideanSpace ℝ X := fun f t => WithLp.toLp 2 fun x => f (x, t)
  have hT : Measurable T := measurable_pi_iff.2 fun t => (PiLp.continuous_toLp 2 (fun _ : X => ℝ)).measurable.comp (measurable_pi_iff.2 fun x => measurable_pi_apply (x, t))
  have e : (inferInstance : MeasurableSpace (WienerPath X)) = MeasurableSpace.comap (fun γ : WienerPath X => T fun p => γ p.2 p.1) inferInstance :=
    measurableSpace_eq_comap_coe
  have e2 : (fun γ : WienerPath X => T fun p => γ p.2 p.1) = T ∘ fun (γ : WienerPath X) (p : X × ℝ≥0) => γ p.2 p.1 := rfl
  rw [e, e2, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hT.comap_le

/-- The increments before `s` are independent of those after `s`. -/
public theorem indepFun_before_after (s : ℝ) : IndepFun (before s : WienerPath (X ⊕ X) → WienerPath X) (after s) (wienerMeasure (X ⊕ X)) := by
  have hG : IsGaussianProcess (Sum.elim (fun (p : X × ℝ≥0) (z : WienerPath (X ⊕ X)) => bm z (s - p.2) p.1 - bm z s p.1)
      fun (p : X × ℝ≥0) (z : WienerPath (X ⊕ X)) => bm z (s + p.2) p.1 - bm z s p.1) (wienerMeasure (X ⊕ X)) := by
    have h := gaussian_increments (X := X) (T := (X × ℝ≥0) ⊕ (X × ℝ≥0)) (Sum.elim Prod.fst Prod.fst) (Sum.elim (fun p : X × ℝ≥0 => s - p.2) fun p : X × ℝ≥0 => s + p.2) fun _ => s
    convert h using 2 with p
    rcases p with p | p <;> rfl
  have h := hG.indepFun_of_covariance_eq_zero (fun p : X × ℝ≥0 => ((measurable_bm (s - p.2) p.1).sub (measurable_bm s p.1)).aemeasurable)
    (fun p : X × ℝ≥0 => ((measurable_bm (s + p.2) p.1).sub (measurable_bm s p.1)).aemeasurable) fun p q => by
      obtain ⟨x, a⟩ := p
      obtain ⟨y, b⟩ := q
      rw [cov_increments]
      by_cases hxy : x = y
      · subst hxy
        have ha : s - a ≤ s := sub_le_self _ a.2
        have hb : s ≤ s + b := le_add_of_nonneg_right b.2
        rw [cov_bm x (ha.trans hb), cov_bm x ha, cov_bm x hb, cov_bm x le_rfl]
        ring
      · rw [cov_bm_ne hxy, cov_bm_ne hxy, cov_bm_ne hxy, cov_bm_ne hxy]
        simp
  rw [IndepFun_iff_Indep] at h ⊢
  have e := measurableSpace_eq_comap_coord (X := X)
  change (ContinuousMap.measurableSpace : MeasurableSpace (WienerPath X)) = _ at e
  rw [e, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
  exact h

end Phi44Eps.Proofs.TwoSided
