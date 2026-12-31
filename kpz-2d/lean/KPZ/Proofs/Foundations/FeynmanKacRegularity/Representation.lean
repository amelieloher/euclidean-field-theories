module

public import KPZ.Proofs.Foundations.FeynmanKac.Measurability
import KPZ.Proofs.Foundations.Measurability.Bridge
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The kernel ratio on the fixed standard bridge space

Rescale the path integral in the bridge representation of the kernel
(Section 8.2). The ratio in Step 1 of the proof of Proposition 5.6
then has a continuous extension to time zero.
-/

open MeasureTheory
open scoped ENNReal unitInterval

namespace KPZ.Foundations.FeynmanKacRegularity

public abbrev Config (n : ℕ) := Fin n → Plane

public abbrev Bridges (n : ℕ) := Fin n → C(I, Plane)

public noncomputable abbrev bridgeLaw (n : ℕ) : Measure (Bridges n) :=
  Measure.pi fun _ => stdBridge

public noncomputable abbrev timeLaw : Measure ℝ :=
  volume.restrict (Set.Ioc 0 1)

/-- The configuration at scaled time `θ` on the affine bridge. -/
@[expose] public noncomputable def position {n : ℕ}
    (t : ℝ) (x y : Config n) (b : Bridges n) (θ : ℝ) : Config n :=
  let u := Set.projIcc (0 : ℝ) 1 zero_le_one θ
  x + (u : ℝ) • (y - x) + Real.sqrt t • (fun i => b i u)

/-- The integral of the potential along a rescaled bridge. -/
@[expose] public noncomputable def action {n : ℕ} (V : Config n → ℝ)
    (t : ℝ) (x y : Config n) (b : Bridges n) : ℝ :=
  t * ∫ θ, V (position t x y b θ) ∂timeLaw

/-- The Brownian bridge expectation of the exponential of the action. -/
@[expose] public noncomputable def ratio {n : ℕ} (V : Config n → ℝ)
    (t : ℝ) (x y : Config n) : ℝ :=
  ∫ b, Real.exp (action V t x y b) ∂bridgeLaw n

public theorem continuous_position (n : ℕ) :
    Continuous (fun q : (FeynmanKac.Params n × Bridges n) × ℝ =>
      position q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2) := by
  let Q := (FeynmanKac.Params n × Bridges n) × ℝ
  have hu : Continuous (fun q : Q => Set.projIcc (0 : ℝ) 1 zero_le_one q.2) :=
    (continuous_projIcc (h := zero_le_one)).comp continuous_snd
  have he (i : Fin n) : Continuous (fun q : Q =>
      q.1.2 i (Set.projIcc (0 : ℝ) 1 zero_le_one q.2)) :=
    continuous_eval.comp (((continuous_apply i).comp (continuous_snd.comp continuous_fst)).prodMk hu)
  have hb := continuous_pi he
  have hu' := continuous_subtype_val.comp hu
  have ht : Continuous (fun q : Q => Real.sqrt q.1.1.1) :=
    Real.continuous_sqrt.comp (by fun_prop)
  change Continuous (fun q : Q => q.1.1.2.1 +
    (Set.projIcc (0 : ℝ) 1 zero_le_one q.2 : ℝ) • (q.1.1.2.2 - q.1.1.2.1) +
    Real.sqrt q.1.1.1 • (fun i => q.1.2 i (Set.projIcc 0 1 zero_le_one q.2)))
  exact ((show Continuous (fun q : Q => q.1.1.2.1) by fun_prop).add
    (hu'.smul (by fun_prop))).add (ht.smul hb)

private theorem timeLaw_univ : timeLaw Set.univ = 1 := by
  simp [Real.volume_Ioc]

public theorem norm_action_le {n : ℕ} {V : Config n → ℝ} {M : ℝ}
    (hM : ∀ z, ‖V z‖ ≤ M) (t : ℝ) (x y : Config n) (b : Bridges n) :
    ‖action V t x y b‖ ≤ |t| * M := by
  rw [action, norm_mul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [Measure.real, timeLaw_univ, ENNReal.toReal_one, mul_one] using
    (norm_integral_le_of_norm_le_const
      (μ := timeLaw) (ae_of_all _ fun θ => hM (position t x y b θ)))

public theorem continuous_action {n : ℕ} {V : Config n → ℝ}
    (hV : Continuous V) {M : ℝ} (hM : ∀ z, ‖V z‖ ≤ M) :
    Continuous (fun q : FeynmanKac.Params n × Bridges n =>
      action V q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  have hf := hV.comp (continuous_position n)
  unfold action
  apply (continuous_fst.comp continuous_fst).mul
  refine continuous_iff_continuousAt.mpr fun q => ?_
  apply tendsto_integral_filter_of_norm_le_const
  · exact Filter.Eventually.of_forall fun p =>
      (hf.comp (continuous_const.prodMk continuous_id) :
        Continuous fun θ => V (position p.1.1 p.1.2.1 p.1.2.2 p.2 θ)).aestronglyMeasurable
  · exact ⟨M, Filter.Eventually.of_forall fun p => ae_of_all _ fun θ => hM _⟩
  · refine ae_of_all _ fun θ => ?_
    have hθ : Continuous (fun p : FeynmanKac.Params n × Bridges n =>
        V (position p.1.1 p.1.2.1 p.1.2.2 p.2 θ)) :=
      hf.comp (continuous_id.prodMk (continuous_const (y := θ)))
    exact hθ.continuousAt

private theorem exp_action_bound {n : ℕ} {V : Config n → ℝ} {M : ℝ}
    (hM : ∀ z, ‖V z‖ ≤ M) (t : ℝ) (x y : Config n) (b : Bridges n) :
    ‖Real.exp (action V t x y b)‖ ≤ Real.exp (|t| * M) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (norm_action_le hM t x y b))

private theorem integrable_exp_action {n : ℕ} {V : Config n → ℝ}
    (hV : Continuous V) {M : ℝ} (hM : ∀ z, ‖V z‖ ≤ M) (t : ℝ) (x y : Config n) :
    Integrable (fun b => Real.exp (action V t x y b)) (bridgeLaw n) := by
  apply Integrable.of_bound ((Real.continuous_exp.comp (continuous_action hV hM)).comp
    ((continuous_const (y := ((t, x, y) : FeynmanKac.Params n))).prodMk continuous_id)).aestronglyMeasurable (Real.exp (|t| * M))
  exact ae_of_all _ (exp_action_bound hM t x y)

public theorem continuous_ratio {n : ℕ} {V : Config n → ℝ}
    (hV : Continuous V) {M : ℝ} (hM : ∀ z, ‖V z‖ ≤ M) :
    Continuous (fun q : FeynmanKac.Params n => ratio V q.1 q.2.1 q.2.2) := by
  refine continuous_iff_continuousAt.mpr fun q => ?_
  apply tendsto_integral_filter_of_norm_le_const
  · exact Filter.Eventually.of_forall fun p =>
      (integrable_exp_action hV hM p.1 p.2.1 p.2.2).aestronglyMeasurable
  · refine ⟨Real.exp ((|q.1| + 1) * M), ?_⟩
    have hc : Continuous (fun p : FeynmanKac.Params n => |p.1|) := continuous_fst.abs
    filter_upwards [hc.continuousAt.eventually_lt_const (lt_add_one |q.1|)] with p hp
    have hM₀ := (norm_nonneg (V 0)).trans (hM 0)
    exact ae_of_all _ fun b => (exp_action_bound hM _ _ _ b).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hp.le hM₀))
  · exact ae_of_all _ fun b =>
      ((Real.continuous_exp.comp (continuous_action hV hM)).comp
        (continuous_id.prodMk (continuous_const (y := b)))).continuousAt

public theorem ratio_zero {n : ℕ} (V : Config n → ℝ) (x y : Config n) :
    ratio V 0 x y = 1 := by
  simp [ratio, action]

private theorem action_eq_pathIntegral {n : ℕ} (V : Config n → ℝ) {t : ℝ} (ht : 0 < t)
    (x y : Config n) (b : Bridges n) :
    action V t x y b = ∫ r in (0 : ℝ)..t,
      V (fun i => bridgePath 0 t (x i) (y i) (b i) r) := by
  let f : ℝ → ℝ := fun r => V (fun i => bridgePath 0 t (x i) (y i) (b i) r)
  have he (θ : ℝ) : f (θ * t) = V (position t x y b θ) := by
    apply congrArg V
    funext i
    change x i + (Set.projIcc (0 : ℝ) 1 zero_le_one ((θ * t - 0) / (t - 0)) : ℝ) •
      (y i - x i) + Real.sqrt (t - 0) •
        b i (Set.projIcc 0 1 zero_le_one ((θ * t - 0) / (t - 0))) = _
    simp only [sub_zero, mul_div_cancel_right₀ _ ht.ne', position, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply]
  change _ = ∫ r in (0 : ℝ)..t, f r
  have h := intervalIntegral.smul_integral_comp_mul_right f (a := 0) (b := 1) t
  simp only [he, zero_mul, one_mul, smul_eq_mul] at h
  simpa only [action, intervalIntegral.integral_of_le zero_le_one] using h

public theorem ratio_factorization {n : ℕ} {V : Config n → ℝ}
    (hV : Continuous V) {M : ℝ} (hM : ∀ z, ‖V z‖ ≤ M) {t : ℝ} (ht : 0 < t)
    (x y : Config n) :
    0 ≤ ratio V t x y ∧ feynmanKacKernel V 0 t x y =
      ENNReal.ofReal ((∏ i, heatKernel t (y i - x i)) * ratio V t x y) := by
  have hpos : 0 ≤ ratio V t x y := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨hpos, ?_⟩
  have hk (z : Plane) : 0 ≤ heatKernel t z := by
    unfold heatKernel
    positivity
  rw [FeynmanKac.feynmanKacKernel_eq hV.measurable,
    ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hk _),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => hk _)]
  simp only [Pi.zero_apply, smul_zero, sub_zero]
  congr 1
  unfold ratio
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_exp_action hV hM t x y)
      (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  simp_rw [action_eq_pathIntegral V ht]

end KPZ.Foundations.FeynmanKacRegularity
