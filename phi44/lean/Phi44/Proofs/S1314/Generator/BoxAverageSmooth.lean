module

public import Phi44.Proofs.S1314.Generator.BoxAverage
public import Phi44.Proofs.S1314.Generator.BoxNoiseMoment
import all Phi44.Proofs.S1314.Generator.BoxAverage
import Phi44.Proofs.S1314.Generator.AverageDerivatives
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Integral.Prod

/-! Two derivatives and polynomial bounds for the time-integrated expectation. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff BoundedContinuousFunction Topology NNReal

namespace Phi44.Proofs.Generator

variable {S : Finset Site} {n : ℕ} {m g T : ℝ} (hg : 0 ≤ g)

private def readout (sites : Fin n → S) : BoxE S →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => PiLp.proj 2 (𝕜 := ℝ) (fun _ : S => ℝ) (sites i)

private theorem flow_readout (sites : Fin n → S) (w : C(ℝ≥0, BoxE S))
    (x : BoxE S) (s : Icc (0 : ℝ) T) :
    readout sites (boxPathOn S m g hg w T x s) = fun i => boxPath S m g hg x w s (sites i) := rfl

private theorem path_jet_bound (hwalk : WalkBounds.Stmt) (hT : 0 ≤ T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (w : C(ℝ≥0, BoxE S)) (x : BoxE S),
      ‖iteratedFDeriv ℝ 1 (boxPathOn S m g hg w T) x‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 2 (boxPathOn S m g hg w T) x‖ ≤
        C * (1 + ‖x‖ + ‖boxForcingOn w T‖ ^ 3) := by
  obtain ⟨C, hC, hV⟩ := box_variation_bounds hwalk S m g hg hT
  refine ⟨C + 1, by linarith, fun w x => ?_⟩
  let Y := boxPathOn S m g hg w T
  have hy := boxPathOn_smooth hwalk S m g hg w hT
  have hD := hy.fderiv_right (m := ∞) (by simp)
  have he (v u : BoxE S) :
      fderiv ℝ (fderiv ℝ Y) x v u = fderiv ℝ (fun y => fderiv ℝ Y y u) x v := by
    let P := ContinuousLinearMap.apply ℝ (C(Icc (0 : ℝ) T, BoxE S)) u
    have H := (P.hasFDerivAt.comp x (hD.differentiable (by simp) x).hasFDerivAt).fderiv
    exact (congrArg (fun (l : BoxE S →L[ℝ] C(Icc (0 : ℝ) T, BoxE S)) => l v) H).symm
  have hR : 0 ≤ 1 + ‖x‖ + ‖boxForcingOn w T‖ ^ 3 := by positivity
  rw [norm_iteratedFDeriv_one, ← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro s
    exact (hV w x u u s).1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · apply ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
    intro v u
    rw [he]
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro s
    refine (hV w x u v s).2.trans ?_
    rw [mul_right_comm _ ‖v‖ ‖u‖]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hR) (norm_nonneg _)) (norm_nonneg _)

private theorem discounted_path_jets (hwalk : WalkBounds.Stmt) (hT : 0 ≤ T)
    (sites : Fin n → S) (f : (Fin n → ℝ) →ᵇ ℝ) (hf : ContDiff ℝ ∞ f)
    (hb : ∃ A, ∀ j ≤ 2, ∀ z, ‖iteratedFDeriv ℝ j f z‖ ≤ A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (w : C(ℝ≥0, BoxE S)) (s : Icc (0 : ℝ) T) (x : BoxE S) (j : ℕ),
      j ≤ 2 →
      ‖iteratedFDeriv ℝ j (fun y => Real.exp (-(s : ℝ)) * f
        (readout sites (boxPathOn S m g hg w T y s))) x‖ ≤
        M * (1 + ‖x‖ + ‖boxForcingOn w T‖ ^ 3) := by
  obtain ⟨A, hA⟩ := hb
  obtain ⟨C, hC, hY⟩ := path_jet_bound (S := S) (m := m) hg hwalk hT
  let B := (1 + ‖readout sites‖) * C
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by decide) 0)
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by linarith only [norm_nonneg (readout sites)]) hC
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  refine ⟨2 * A * B ^ 2, by positivity, fun w s x j hj => ?_⟩
  let J := (readout sites).comp (ContinuousMap.evalCLM (R := ℝ) (M := BoxE S) s)
  let Y := boxPathOn S m g hg w T
  let R := 1 + ‖x‖ + ‖boxForcingOn w T‖ ^ 3
  let D := B * Real.sqrt R
  have hR : 1 ≤ R := by
    dsimp only [R]
    linarith only [norm_nonneg x, pow_nonneg (norm_nonneg (boxForcingOn w T)) 3]
  have hR₀ := zero_le_one.trans hR
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hB (Real.one_le_sqrt.mpr hR)
  have hEval : ‖ContinuousMap.evalCLM (R := ℝ) (M := BoxE S) s‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
      simpa only [one_mul, ContinuousMap.evalCLM_apply] using ContinuousMap.norm_coe_le_norm w s
  have hJ : ‖J‖ ≤ ‖readout sites‖ :=
    ((readout sites).opNorm_comp_le _).trans
      ((mul_le_mul_of_nonneg_left hEval (norm_nonneg _)).trans_eq (mul_one _))
  have hJ' : ‖J‖ ≤ 1 + ‖readout sites‖ := hJ.trans (le_add_of_nonneg_left zero_le_one)
  have hP := boxPathOn_smooth hwalk S m g hg w hT
  have hcomp (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ j) :
      ‖iteratedFDeriv ℝ k (J ∘ Y) x‖ ≤ D ^ k := by
    have hp := J.norm_iteratedFDeriv_comp_left (x := x) (n := k) hP.contDiffAt (by simp)
    have hk : k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl
    · rw [pow_one]
      calc
        _ ≤ ‖J‖ * C := hp.trans (mul_le_mul_of_nonneg_left (hY w x).1 (norm_nonneg _))
        _ ≤ B := mul_le_mul_of_nonneg_right hJ' hC₀
        _ ≤ D := le_mul_of_one_le_right (by linarith) (Real.one_le_sqrt.mpr hR)
    · rw [show D ^ 2 = B ^ 2 * R by unfold D; rw [mul_pow, Real.sq_sqrt (by linarith)]]
      calc
        _ ≤ ‖J‖ * (C * R) := hp.trans (mul_le_mul_of_nonneg_left (hY w x).2 (norm_nonneg _))
        _ ≤ B * R := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJ' hC₀) hR₀
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hB hB₀) hR₀
  have H := norm_iteratedFDeriv_comp_le hf (J.contDiff.comp hP) (by simp : j ≤ (∞ : WithTop ℕ∞))
    x (fun i hi => hA i (hi.trans hj) _) hcomp
  have he : (fun y => Real.exp (-(s : ℝ)) * f (readout sites (Y y s))) =
      Real.exp (-(s : ℝ)) • ((f : (Fin n → ℝ) → ℝ) ∘ J ∘ Y) := rfl
  change ‖iteratedFDeriv ℝ j (fun y => Real.exp (-(s : ℝ)) * f (readout sites (Y y s))) x‖ ≤ _
  have hs : ContDiffAt ℝ j ((f : (Fin n → ℝ) → ℝ) ∘ J ∘ Y) x :=
    (hf.comp (J.contDiff.comp hP)).contDiffAt.of_le (by simp)
  rw [he, iteratedFDeriv_const_smul_apply hs, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr s.2.1))).trans
    (H.trans ?_)
  have hfact : (j.factorial : ℝ) ≤ 2 := by exact_mod_cast Nat.factorial_le hj
  have hpow : D ^ j ≤ B ^ 2 * R := by
    calc
      D ^ j ≤ D ^ 2 := pow_le_pow_right₀ hD hj
      _ = _ := by unfold D; rw [mul_pow, Real.sq_sqrt (by linarith)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hfact hA₀) hpow (by positivity) (by positivity)).trans_eq
    (by ring)

/-- The box approximation is twice continuously differentiable, with first two
derivatives of at most linear growth in the initial spins. -/
public theorem box_truncated_contDiff_two (hwalk : WalkBounds.Stmt) (hT : 0 ≤ T)
    (sites : Fin n → S) (f : (Fin n → ℝ) →ᵇ ℝ) (hf : ContDiff ℝ ∞ f)
    (hb : ∃ A, ∀ j ≤ 2, ∀ z, ‖iteratedFDeriv ℝ j f z‖ ≤ A)
    (ν : Measure (PathSpace (BoxE S))) [IsProbabilityMeasure ν]
    (hν : Integrable (fun w : C(ℝ≥0, BoxE S) => ‖boxForcingOn w T‖ ^ 3) ν) :
    let U (x : BoxE S) := boxTruncated m g hg sites ν f x T
    ContDiff ℝ 2 U ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j U x‖ ≤ C * (1 + ‖x‖) := by
  let τ : Measure ℝ := volume.restrict (Icc 0 T)
  let μ := τ.prod ν
  let q (r : ℝ) := projIcc 0 T hT r
  let A (x : BoxE S) (p : ℝ × PathSpace (BoxE S)) :=
    Real.exp (-(q p.1 : ℝ)) * f (readout sites (boxPathOn S m g hg p.2 T x (q p.1)))
  let H (w : PathSpace (BoxE S)) := ‖boxForcingOn w T‖ ^ 3
  have hA (x : BoxE S) : Measurable (A x) := by
    apply measurable_uncurry_of_continuous_of_measurable (u := fun r w => A x (r, w))
    · intro w
      exact ((Real.continuous_exp.comp continuous_neg).comp
        (continuous_subtype_val.comp continuous_projIcc)).mul
          (f.continuous.comp ((readout sites).continuous.comp
            ((boxPathOn S m g hg w T x).continuous.comp continuous_projIcc)))
    · intro r
      change Measurable (fun w => Real.exp (-(q r : ℝ)) * f
        (readout sites (boxPathOn S m g hg w T x (q r))))
      simp_rw [flow_readout]
      exact measurable_const.mul (f.continuous.measurable.comp
        (measurable_pi_iff.2 fun i =>
          (box_path_continuous_driver S m g hg x (q r) (sites i)).measurable))
  have hsA (p : ℝ × PathSpace (BoxE S)) : ContDiff ℝ 2 (A · p) := by
    let L := (readout sites).comp (ContinuousMap.evalCLM (R := ℝ) (M := BoxE S) (q p.1))
    have h := hf.comp (L.contDiff.comp (boxPathOn_smooth hwalk S m g hg p.2 hT))
    exact (contDiff_const.mul h).of_le (by simp)
  obtain ⟨M, hM, hJ⟩ := discounted_path_jets (m := m) hg hwalk hT sites f hf hb
  have hB (x : BoxE S) (p : ℝ × PathSpace (BoxE S)) (j : ℕ) (hj : j ≤ 2) :
      ‖iteratedFDeriv ℝ j (A · p) x‖ ≤ M * (1 + ‖x‖ + H p.2) := hJ p.2 (q p.1) x j hj
  have hν' : Integrable H ν := hν
  have hH : Integrable (fun p : ℝ × PathSpace (BoxE S) => H p.2) μ := hν'.comp_snd τ
  have hI (c : ℝ) : Integrable (fun p : ℝ × PathSpace (BoxE S) => M * (c + H p.2)) μ :=
    ((integrable_const c).add hH).const_mul M
  have hzero (x : BoxE S) (p : ℝ × PathSpace (BoxE S)) :
      ‖A x p‖ ≤ M * (1 + ‖x‖ + H p.2) := by simpa using hB x p 0 (by decide)
  have he (x : BoxE S) :
      (∫ p, A x p ∂μ) = boxTruncated m g hg sites ν f x T := by
    have hi : Integrable (A x) μ :=
      (hI (1 + ‖x‖)).mono' (hA x).aestronglyMeasurable (ae_of_all _ (hzero x))
    rw [show (∫ p, A x p ∂μ) = ∫ r, ∫ w, A x (r, w) ∂ν ∂τ from integral_prod _ hi]
    change (∫ r, ∫ w, A x (r, w) ∂ν ∂τ) =
      ∫ r in (0 : ℝ)..T, Real.exp (-r) * boxAverage m g hg sites ν f x r
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := T))] with r hr
    simp only [A, q, projIcc_of_mem hT hr, integral_const_mul]
    rfl
  have hloc (x : BoxE S) :
      ∃ b : ℝ × PathSpace (BoxE S) → ℝ, Integrable b μ ∧ ∀ᵐ p ∂μ, ∀ y ∈ Metric.ball x 1,
        ‖A y p‖ ≤ b p ∧ ‖fderiv ℝ (A · p) y‖ ≤ b p ∧
          ‖fderiv ℝ (fderiv ℝ (A · p)) y‖ ≤ b p := by
    refine ⟨_, hI (2 + ‖x‖), ae_of_all _ fun p y hy => ?_⟩
    have hle : ‖y‖ ≤ ‖x‖ + 1 := by
      have hh := Metric.mem_ball.mp hy
      rw [dist_eq_norm] at hh
      exact (norm_le_norm_sub_add y x).trans (by linarith)
    have hle' : M * (1 + ‖y‖ + H p.2) ≤ M * (2 + ‖x‖ + H p.2) :=
      mul_le_mul_of_nonneg_left (by linarith) hM
    refine ⟨(hzero y p).trans hle', ?_, ?_⟩
    · simpa only [norm_iteratedFDeriv_one] using (hB y p 1 (by decide)).trans hle'
    · simpa only [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] using
        (hB y p 2 (by decide)).trans hle'
  obtain ⟨hC, h₁, h₂⟩ := integral_contDiff_two hA hsA hloc
  let U (x : BoxE S) := boxTruncated m g hg sites ν f x T
  have heq : (fun x => ∫ p, A x p ∂μ) = U := funext he
  rw [heq] at hC h₁ h₂
  let b (x : BoxE S) (p : ℝ × PathSpace (BoxE S)) := M * (1 + ‖x‖ + H p.2)
  let C := M * (μ.real univ + ∫ p, H p.2 ∂μ)
  have hnon : 0 ≤ ∫ p, H p.2 ∂μ := integral_nonneg fun _ => by dsimp only [H]; positivity
  have hC₀ : 0 ≤ C := mul_nonneg hM (add_nonneg ENNReal.toReal_nonneg hnon)
  refine ⟨hC, C, hC₀, fun j hj x => ?_⟩
  have hlast : (∫ p, b x p ∂μ) ≤ C * (1 + ‖x‖) := by
    dsimp only [b, C]
    rw [integral_const_mul, integral_add (integrable_const _) hH, integral_const, smul_eq_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hM
    nlinarith only [mul_nonneg hnon (norm_nonneg x)]
  have hi {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
      [SecondCountableTopology E] (a : (ℝ × PathSpace (BoxE S)) → E)
      (hma : Measurable a) (ha : ∀ p, ‖a p‖ ≤ b x p) :
      ‖∫ p, a p ∂μ‖ ≤ C * (1 + ‖x‖) :=
    (norm_integral_le_integral_norm a).trans ((integral_mono
      ((hI _).mono' hma.aestronglyMeasurable (ae_of_all _ ha)).norm (hI _) ha).trans hlast)
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj' with rfl | rfl | rfl
  · rw [norm_iteratedFDeriv_zero, ← he]
    exact hi _ (hA x) (hzero x)
  · rw [norm_iteratedFDeriv_one, h₁]
    exact hi _ (measurable_parameter_fderiv hA (fun p => (hsA p).differentiable (by norm_num)) x)
      (fun p => by simpa only [norm_iteratedFDeriv_one] using hB x p 1 (by decide))
  · rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, h₂]
    have hm₁ (y : BoxE S) : Measurable (fun p => fderiv ℝ (A · p) y) :=
      measurable_parameter_fderiv hA (fun p => (hsA p).differentiable (by norm_num)) y
    have hm₂ (y : BoxE S) : Measurable (fun p => fderiv ℝ (fderiv ℝ (A · p)) y) :=
      measurable_parameter_fderiv hm₁
        (fun p => ((hsA p).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) y
    exact hi _ (hm₂ x) (fun p => by
      simpa only [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] using
        hB x p 2 (by decide))

end Phi44.Proofs.Generator
