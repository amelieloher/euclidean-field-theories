module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Cstar
public import YMFlow.M1.Statements.Facts
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor07

/-!
# YMFlow.Lib.Taylor.Taylor09

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Interpolation.ADeriv`
- `YMFlow.M1.Proofs.Interpolation.Ibp`
- `YMFlow.M1.Proofs.Interpolation.Proj`
- `YMFlow.M1.Proofs.Interpolation.Theta`
- `YMFlow.M1.Proofs.Lowest.LogPath`
- `YMFlow.M1.Proofs.PerRule.Prod`
- `YMFlow.M1.Proofs.PerRule.Tail`
- `YMFlow.M1.Proofs.Plaquette.Hess`
- `YMFlow.M1.Proofs.Rows.Term`
- `YMFlow.M1.Proofs.Sbar.Deriv`
- `YMFlow.M1.Proofs.Sbar.Pull`
- `YMFlow.M1.Proofs.Scaling.Grow`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open MeasureTheory ProbabilityTheory Set Metric
open scoped Interval
variable {ι : Type} [Fintype ι] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- The derivative in `A` of the double integral (note:1597, "Differentiating `f_{[e]}` in `A_{e'}`
under the two integrals"). -/
theorem hasFDerivAt_gint (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] {Ψ : W → ℝ}
    (hΨ : ContDiff ℝ 1 Ψ) {C : ℝ} {q : ℕ} (hb : PB Ψ C q) (hb' : PB (fderiv ℝ Ψ) C q) (J : W)
    (T : EuclideanSpace ℝ ι →L[ℝ] W) (A0 : W) :
    HasFDerivAt (fun A' => ∫ θ in (0 : ℝ)..1, ∫ x, Ψ (XX A' J T θ x) ∂μ)
      (∫ θ in (0 : ℝ)..1, ∫ x, θ • fderiv ℝ Ψ (XX A0 J T θ x) ∂μ) A0 := by
  have hcΨ : Continuous Ψ := hΨ.continuous
  have hcd : Continuous (fderiv ℝ Ψ) := hΨ.continuous_fderiv one_ne_zero
  set R : ℝ := ‖A0‖ + 1 + ‖J‖ + ‖T‖ with hR
  have hRb : ∀ A' ∈ ball A0 1, ‖A'‖ + ‖J‖ + ‖T‖ ≤ R := by
    intro A' hA'
    rw [mem_ball_iff_norm] at hA'
    have := norm_sub_norm_le A' A0
    linarith
  have hmeas : ∀ A' : W, AEStronglyMeasurable (fun θ : ℝ => ∫ x, Ψ (XX A' J T θ x) ∂μ)
      (volume.restrict (Ι (0 : ℝ) 1)) := fun A' => by
    rw [uIoc_of_le zero_le_one]
    exact ((continuousOn_gint μ hcΨ hb A' J T).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  have hcont' : ContinuousOn (fun θ : ℝ => ∫ x, fderiv ℝ Ψ (XX A0 J T θ x) ∂μ) (Icc 0 1) :=
    continuousOn_gint μ hcd hb' A0 J T
  have hint : ∀ θ : ℝ, ∫ x, θ • fderiv ℝ Ψ (XX A0 J T θ x) ∂μ =
      θ • ∫ x, fderiv ℝ Ψ (XX A0 J T θ x) ∂μ := fun θ => integral_smul _ _
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le'' (H := W)
    (s := ball A0 1) (μ := volume) (a := 0) (b := 1)
    (F := fun A' θ => ∫ x, Ψ (XX A' J T θ x) ∂μ)
    (F' := fun A' θ => ∫ x, θ • fderiv ℝ Ψ (XX A' J T θ x) ∂μ)
    (bound := fun _ => ∫ x, C * ((1 + R) ^ q * (1 + ‖x‖) ^ q) ∂μ)
    (ball_mem_nhds A0 one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall hmeas
  · exact (continuousOn_gint μ hcΨ hb A0 J T).intervalIntegrable_of_Icc zero_le_one
  · simp_rw [hint]
    rw [uIoc_of_le zero_le_one]
    exact (continuousOn_id.smul hcont' |>.mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  · refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun θ hθ A' hA' => ?_)
    rw [uIoc_of_le zero_le_one] at hθ
    have hθ0 : 0 ≤ θ := hθ.1.le
    have hθ1 : θ ≤ 1 := hθ.2
    have hint2 : Integrable (fun x : EuclideanSpace ℝ ι => C * ((1 + R) ^ q * (1 + ‖x‖) ^ q)) μ :=
      ((integrable_poly μ q).const_mul _).const_mul _
    refine (norm_integral_le_of_norm_le hint2 (ae_of_all _ fun x => ?_))
    rw [norm_smul, Real.norm_of_nonneg hθ0]
    refine le_trans ?_ (PB_XX hb' hθ0 hθ1 (hRb A' hA') x)
    have := norm_nonneg (fderiv ℝ Ψ (XX A' J T θ x))
    nlinarith
  · exact intervalIntegrable_const
  · refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun θ hθ A' _ => ?_)
    rw [uIoc_of_le zero_le_one] at hθ
    exact hasFDerivAt_gint1 μ hΨ hb hb' J T hθ.1.le hθ.2 A'

/-- The derivative of `hasFDerivAt_gint`, evaluated. -/
theorem hasFDerivAt_gint_apply (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] {Ψ : W → ℝ}
    (hΨ : ContDiff ℝ 1 Ψ) {C : ℝ} {q : ℕ} (hb : PB Ψ C q) (hb' : PB (fderiv ℝ Ψ) C q) (J : W)
    (T : EuclideanSpace ℝ ι →L[ℝ] W) (A0 : W) :
    ∃ D : W →L[ℝ] ℝ, HasFDerivAt (fun A' => ∫ θ in (0 : ℝ)..1, ∫ x, Ψ (XX A' J T θ x) ∂μ) D A0 ∧
      ∀ u, D u = ∫ θ in (0 : ℝ)..1, θ * ∫ x, fderiv ℝ Ψ (XX A0 J T θ x) u ∂μ := by
  have hcd : Continuous (fderiv ℝ Ψ) := hΨ.continuous_fderiv one_ne_zero
  refine ⟨_, hasFDerivAt_gint μ hΨ hb hb' J T A0, fun u => ?_⟩
  have hint : ∀ θ : ℝ, ∫ x, θ • fderiv ℝ Ψ (XX A0 J T θ x) ∂μ =
      θ • ∫ x, fderiv ℝ Ψ (XX A0 J T θ x) ∂μ := fun θ => integral_smul _ _
  have hcont : ContinuousOn (fun θ : ℝ => θ • ∫ x, fderiv ℝ Ψ (XX A0 J T θ x) ∂μ) (Icc 0 1) :=
    continuousOn_id.smul (continuousOn_gint μ hcd hb' A0 J T)
  rw [ContinuousLinearMap.intervalIntegral_apply]
  · refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le zero_le_one] at hθ
    have hI : Integrable (fun x => θ • fderiv ℝ Ψ (XX A0 J T θ x)) μ :=
      Integrable.smul θ (integrable_PB μ hcd hb' A0 J T hθ.1 hθ.2)
    rw [ContinuousLinearMap.integral_apply hI u, ← integral_const_mul]
    simp
  · simp_rw [hint]
    exact hcont.intervalIntegrable_of_Icc zero_le_one

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open MeasureTheory ProbabilityTheory Set Metric
variable {ι : Type} [Fintype ι] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {h : W → ℝ} {C : ℝ} {q : ℕ}

theorem hasFDerivAt_XX_x (A J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W) (θ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (XX A J T θ) (Real.sqrt (1 - θ ^ 2) • T) x := by
  unfold XX
  exact ((Real.sqrt (1 - θ ^ 2) • T).hasFDerivAt (x := x)).const_add (θ • A + (1 - θ) • J)

theorem hasFDerivAt_fv (hh : ContDiff ℝ 2 h) (A J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W) (θ : ℝ)
    (v : W) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun x => fderiv ℝ h (XX A J T θ x) v)
      (((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ h) (XX A J T θ x))).comp
        (Real.sqrt (1 - θ ^ 2) • T)) x := by
  have hdd : DifferentiableAt ℝ (fderiv ℝ h) (XX A J T θ x) :=
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) _
  have h1 := hdd.hasFDerivAt.comp x (hasFDerivAt_XX_x A J T θ x)
  exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x h1

theorem fderiv_fv_apply (hh : ContDiff ℝ 2 h) (A J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W) (θ : ℝ)
    (v : W) (x u : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun x => fderiv ℝ h (XX A J T θ x) v) x u =
      Real.sqrt (1 - θ ^ 2) * fderiv ℝ (fderiv ℝ h) (XX A J T θ x) (T u) v := by
  rw [(hasFDerivAt_fv hh A J T θ v x).fderiv]
  simp

theorem contDiff_fv (hh : ContDiff ℝ 2 h) (A J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W) (θ : ℝ)
    (v : W) : ContDiff ℝ 1 (fun x => fderiv ℝ h (XX A J T θ x) v) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right (m := 1) (by norm_num)
  have h2 : ContDiff ℝ 1 (XX A J T θ : EuclideanSpace ℝ ι → W) := by
    unfold XX; fun_prop
  exact (h1.comp h2).clm_apply contDiff_const

theorem fv_bounds (hh : ContDiff ℝ 2 h) (h1 : PB (fderiv ℝ h) C q)
    (h2 : PB (fderiv ℝ (fderiv ℝ h)) C q) (A J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W) {θ : ℝ}
    (h0θ : 0 ≤ θ) (h1θ : θ ≤ 1) (v : W) :
    ∃ (C' : ℝ) (q' : ℕ), ∀ x : EuclideanSpace ℝ ι,
      |fderiv ℝ h (XX A J T θ x) v| ≤ C' * (1 + ‖x‖) ^ q' ∧
      ‖fderiv ℝ (fun x => fderiv ℝ h (XX A J T θ x) v) x‖ ≤ C' * (1 + ‖x‖) ^ q' := by
  set R : ℝ := ‖A‖ + ‖J‖ + ‖T‖ with hR
  refine ⟨C * (1 + R) ^ q * (‖v‖ * (1 + ‖T‖)), q, fun x => ?_⟩
  have hC : 0 ≤ C := by
    have := h1 0
    simp at this; exact (norm_nonneg _).trans this
  have hK : 0 ≤ C * ((1 + R) ^ q * (1 + ‖x‖) ^ q) := by positivity
  have hs : Real.sqrt (1 - θ ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith
  have hs0 := Real.sqrt_nonneg (1 - θ ^ 2)
  have hb1 := PB_XX h1 h0θ h1θ (le_refl R) x
  have hb2 := PB_XX h2 h0θ h1θ (le_refl R) x
  have hv := norm_nonneg v
  have hT := norm_nonneg T
  constructor
  · calc |fderiv ℝ h (XX A J T θ x) v| = ‖fderiv ℝ h (XX A J T θ x) v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ h (XX A J T θ x)‖ * ‖v‖ := (fderiv ℝ h _).le_opNorm v
      _ ≤ (C * ((1 + R) ^ q * (1 + ‖x‖) ^ q)) * ‖v‖ := by gcongr
      _ ≤ C * (1 + R) ^ q * (‖v‖ * (1 + ‖T‖)) * (1 + ‖x‖) ^ q := by
          have : 0 ≤ C * ((1 + R) ^ q * (1 + ‖x‖) ^ q) * ‖v‖ * ‖T‖ := by positivity
          nlinarith
  · refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_)
    rw [fderiv_fv_apply hh A J T θ v x u, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs0]
    have h3 : ‖fderiv ℝ (fderiv ℝ h) (XX A J T θ x) (T u) v‖ ≤
        (C * ((1 + R) ^ q * (1 + ‖x‖) ^ q)) * (‖T‖ * ‖u‖) * ‖v‖ := by
      calc _ ≤ ‖fderiv ℝ (fderiv ℝ h) (XX A J T θ x) (T u)‖ * ‖v‖ :=
            (fderiv ℝ (fderiv ℝ h) _ (T u)).le_opNorm v
        _ ≤ (‖fderiv ℝ (fderiv ℝ h) (XX A J T θ x)‖ * ‖T u‖) * ‖v‖ := by
            gcongr; exact (fderiv ℝ (fderiv ℝ h) _).le_opNorm _
        _ ≤ _ := by
            have := T.le_opNorm u
            gcongr
    have h4 : 0 ≤ ‖fderiv ℝ (fderiv ℝ h) (XX A J T θ x) (T u) v‖ := norm_nonneg _
    have h5 : |fderiv ℝ (fderiv ℝ h) (XX A J T θ x) (T u) v| ≤
        (C * ((1 + R) ^ q * (1 + ‖x‖) ^ q)) * (‖T‖ * ‖u‖) * ‖v‖ := by
      rwa [← Real.norm_eq_abs]
    calc Real.sqrt (1 - θ ^ 2) * |fderiv ℝ (fderiv ℝ h) (XX A J T θ x) (T u) v|
        ≤ 1 * ((C * ((1 + R) ^ q * (1 + ‖x‖) ^ q)) * (‖T‖ * ‖u‖) * ‖v‖) := by
          gcongr
      _ ≤ C * (1 + R) ^ q * (‖v‖ * (1 + ‖T‖)) * (1 + ‖x‖) ^ q * ‖u‖ := by
          have : 0 ≤ C * ((1 + R) ^ q * (1 + ‖x‖) ^ q) * ‖v‖ * ‖u‖ := by positivity
          nlinarith [mul_nonneg this hT, norm_nonneg u]

theorem decomp_apply [DecidableEq ι] (L : EuclideanSpace ℝ ι →L[ℝ] ℝ) (x : EuclideanSpace ℝ ι) :
    L x = ∑ i, x i * L (EuclideanSpace.single i 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr x]
  simp [map_sum, map_smul]

theorem ibp_step [DecidableEq ι] (hIbp : YMFlow.Facts.Gauss.IbpStmt) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hh : ContDiff ℝ 2 h) (h1 : PB (fderiv ℝ h) C q)
    (h2 : PB (fderiv ℝ (fderiv ℝ h)) C q) (A J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W) {θ : ℝ}
    (h0θ : 0 ≤ θ) (h1θ : θ ≤ 1) :
    ∫ x, fderiv ℝ h (XX A J T θ x) (T x) ∂(multivariateGaussian 0 S) =
      Real.sqrt (1 - θ ^ 2) * ∑ i, ∑ j, S i j *
        ∫ x, fderiv ℝ (fderiv ℝ h) (XX A J T θ x) (T (EuclideanSpace.single j 1))
          (T (EuclideanSpace.single i 1)) ∂(multivariateGaussian 0 S) := by
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S with hμ
  have hcd : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by norm_num)
  have hdec : ∀ x, fderiv ℝ h (XX A J T θ x) (T x) =
      ∑ i, x i * fderiv ℝ h (XX A J T θ x) (T (EuclideanSpace.single i 1)) := by
    intro x
    have := decomp_apply ((fderiv ℝ h (XX A J T θ x)).comp T) x
    simpa using this
  have hint : ∀ i, Integrable (fun x : EuclideanSpace ℝ ι =>
      x i * fderiv ℝ h (XX A J T θ x) (T (EuclideanSpace.single i 1))) μ := by
    intro i
    obtain ⟨C', q', hb⟩ := fv_bounds hh h1 h2 A J T h0θ h1θ (T (EuclideanSpace.single i 1))
    have hC' : 0 ≤ C' := by
      have := (hb 0).1
      simp at this
      exact (abs_nonneg _).trans this
    refine integrable_of_poly μ ?_ C' (q' + 1) fun x => ?_
    · refine Continuous.aestronglyMeasurable
        (f := fun x : EuclideanSpace ℝ ι =>
          x i * fderiv ℝ h (XX A J T θ x) (T (EuclideanSpace.single i 1))) ?_
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
        ((hcd.comp (continuous_XX_x A J T θ)).clm_apply continuous_const)
    · rw [Real.norm_eq_abs, abs_mul]
      have hx : |x i| ≤ 1 + ‖x‖ := by
        have := PiLp.norm_apply_le x i
        rw [Real.norm_eq_abs] at this
        linarith
      calc |x i| * |fderiv ℝ h (XX A J T θ x) (T (EuclideanSpace.single i 1))|
          ≤ (1 + ‖x‖) * (C' * (1 + ‖x‖) ^ q') :=
            mul_le_mul hx (hb x).1 (abs_nonneg _) (by positivity)
        _ = C' * (1 + ‖x‖) ^ (q' + 1) := by ring
  have hi : ∀ i, ∫ x, x i * fderiv ℝ h (XX A J T θ x) (T (EuclideanSpace.single i 1)) ∂μ =
      Real.sqrt (1 - θ ^ 2) * ∑ j, S i j * ∫ x, fderiv ℝ (fderiv ℝ h) (XX A J T θ x)
        (T (EuclideanSpace.single j 1)) (T (EuclideanSpace.single i 1)) ∂μ := by
    intro i
    have := hIbp ι 0 S hS (fun x => fderiv ℝ h (XX A J T θ x) (T (EuclideanSpace.single i 1)))
      (contDiff_fv hh A J T θ _) (fv_bounds hh h1 h2 A J T h0θ h1θ _) i
    simp only [PiLp.zero_apply, sub_zero] at this
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [fderiv_fv_apply hh A J T θ _ _ (EuclideanSpace.single j 1)]
    rw [integral_const_mul]
    ring
  simp_rw [hdec]
  rw [integral_finsetSum _ fun i _ => hint i]
  simp_rw [hi]
  rw [← Finset.mul_sum]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open MeasureTheory Set
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem norm_fderiv_fderiv_le (g : W → ℝ) (z : W) :
    ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ ‖iteratedFDeriv ℝ 2 g z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h1 := (iteratedFDeriv ℝ 2 g z).le_opNorm ![u, v]
  rw [iteratedFDeriv_two_apply] at h1
  simpa [Fin.prod_univ_two, mul_assoc] using h1

theorem PB_of_proj (g : W → ℝ) (P : W →L[ℝ] W) (hP : ∀ w, ‖P w‖ ≤ ‖w‖) (hg : ContDiff ℝ 2 g)
    (hgP : ∀ w, g (P w) = g w) {C : ℝ} {q : ℕ}
    (hbd : ∀ w, P w = w → |g w| ≤ C * (1 + ‖w‖) ^ q ∧ ‖fderiv ℝ g w‖ ≤ C * (1 + ‖w‖) ^ q ∧
      ‖iteratedFDeriv ℝ 2 g w‖ ≤ C * (1 + ‖w‖) ^ q)
    (hPP : ∀ w, P (P w) = P w) :
    PB g C q ∧ PB (fderiv ℝ g) C q ∧ PB (fderiv ℝ (fderiv ℝ g)) C q := by
  have hC : 0 ≤ C := by
    have := (hbd 0 (map_zero P)).1
    simp at this
    exact (abs_nonneg _).trans this
  have hPn : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simpa using hP)
  have hcomp : g ∘ P = g := funext hgP
  have hdiff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hmono : ∀ w, C * (1 + ‖P w‖) ^ q ≤ C * (1 + ‖w‖) ^ q := fun w => by
    gcongr
    exact hP w
  refine ⟨fun w => ?_, fun w => ?_, fun w => ?_⟩
  · have := (hbd (P w) (hPP w)).1
    rw [hgP w] at this
    rw [Real.norm_eq_abs]
    exact this.trans (hmono w)
  · have hd : fderiv ℝ g w = (fderiv ℝ g (P w)).comp P := by
      have := (hdiff (P w)).hasFDerivAt.comp w P.hasFDerivAt
      rw [hcomp] at this
      exact this.fderiv
    rw [hd]
    calc ‖(fderiv ℝ g (P w)).comp P‖ ≤ ‖fderiv ℝ g (P w)‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ g (P w)‖ * 1 := by gcongr
      _ ≤ C * (1 + ‖w‖) ^ q := by
          rw [mul_one]; exact ((hbd (P w) (hPP w)).2.1).trans (hmono w)
  · refine (norm_fderiv_fderiv_le g w).trans ?_
    have hd := P.iteratedFDeriv_comp_right (n := 2) hg w (i := 2) le_rfl
    rw [hcomp] at hd
    rw [hd]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc ‖iteratedFDeriv ℝ 2 g (P w)‖ * ‖P‖ ^ 2 ≤ ‖iteratedFDeriv ℝ 2 g (P w)‖ * 1 := by
          gcongr; exact pow_le_one₀ (norm_nonneg _) hPn
      _ ≤ C * (1 + ‖w‖) ^ q := by
          rw [mul_one]; exact ((hbd (P w) (hPP w)).2.2).trans (hmono w)

/-- The bound on the second derivative, stated on vectors (no norm on `W →L W →L ℝ` is needed). -/
def PB2 (g : W → ℝ) (C : ℝ) (q : ℕ) : Prop :=
  ∀ w u v, ‖fderiv ℝ (fderiv ℝ g) w u v‖ ≤ C * ‖u‖ * ‖v‖ * (1 + ‖w‖) ^ q

theorem PB2_of_PB {g : W → ℝ} {C : ℝ} {q : ℕ} (h : PB (fderiv ℝ (fderiv ℝ g)) C q) :
    PB2 g C q := fun w u v => by
  calc ‖fderiv ℝ (fderiv ℝ g) w u v‖ ≤ ‖fderiv ℝ (fderiv ℝ g) w u‖ * ‖v‖ :=
        (fderiv ℝ (fderiv ℝ g) w u).le_opNorm v
    _ ≤ (‖fderiv ℝ (fderiv ℝ g) w‖ * ‖u‖) * ‖v‖ := by
        gcongr; exact (fderiv ℝ (fderiv ℝ g) w).le_opNorm u
    _ ≤ (C * (1 + ‖w‖) ^ q * ‖u‖) * ‖v‖ := by gcongr; exact h w
    _ = C * ‖u‖ * ‖v‖ * (1 + ‖w‖) ^ q := by ring

theorem PB_of_PB2 {g : W → ℝ} {C : ℝ} {q : ℕ} (hC : 0 ≤ C) (h : PB2 g C q) :
    PB (fderiv ℝ (fderiv ℝ g)) C q := fun w => by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have := h w u v
  calc ‖fderiv ℝ (fderiv ℝ g) w u v‖ ≤ C * ‖u‖ * ‖v‖ * (1 + ‖w‖) ^ q := this
    _ = C * (1 + ‖w‖) ^ q * ‖u‖ * ‖v‖ := by ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open MeasureTheory ProbabilityTheory Set Metric
variable {ι : Type} [Fintype ι] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [Fintype ι] in
theorem hasDerivAt_XX (A J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W) (x : EuclideanSpace ℝ ι) {θ : ℝ}
    (hθ : 0 < 1 - θ ^ 2) :
    HasDerivAt (fun θ => XX A J T θ x) (A - J - (θ / Real.sqrt (1 - θ ^ 2)) • T x) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => 1 - θ ^ 2) (-(2 * θ)) θ := by
    simpa using (hasDerivAt_pow 2 θ).const_sub 1
  have hs := h1.sqrt hθ.ne'
  have h2 := ((((hasDerivAt_id θ).smul_const A).add
    (((hasDerivAt_id θ).const_sub 1).smul_const J)).add (hs.smul_const (T x)))
  have hne : Real.sqrt (1 - θ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hθ).ne'
  have h3 : -(2 * θ) / (2 * Real.sqrt (1 - θ ^ 2)) = -(θ / Real.sqrt (1 - θ ^ 2)) := by
    field_simp
  rw [h3] at h2
  have h4 : (fun θ => XX A J T θ x) = ((fun y => id y • A) + fun y => (1 - id y) • J) +
      fun y => Real.sqrt (1 - y ^ 2) • T x := by
    ext θ; simp [XX, add_assoc]
  rw [h4]
  convert h2 using 1
  module

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open MeasureTheory ProbabilityTheory Set Metric
variable {ι : Type} [Fintype ι] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {h : W → ℝ} {C : ℝ} {q : ℕ}

theorem hasDerivAt_phi (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] (hh : ContDiff ℝ 2 h)
    (h0 : PB h C q) (h1 : PB (fderiv ℝ h) C q) (A J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W)
    {θ0 : ℝ} (hθ0 : θ0 ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun θ => ∫ x, h (XX A J T θ x) ∂μ)
      (∫ x, fderiv ℝ h (XX A J T θ0 x) (A - J - (θ0 / Real.sqrt (1 - θ0 ^ 2)) • T x) ∂μ) θ0 := by
  have hch : Continuous h := hh.continuous
  have hcd : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by norm_num)
  have hdiff : Differentiable ℝ h := hh.differentiable (by norm_num)
  obtain ⟨hθ00, hθ01⟩ := hθ0
  set ε : ℝ := min θ0 (1 - θ0) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; have := lt_min hθ00 (sub_pos.2 hθ01); linarith
  have hε1 : ε ≤ θ0 / 2 := by rw [hε]; have := min_le_left θ0 (1 - θ0); linarith
  have hε2 : ε ≤ (1 - θ0) / 2 := by rw [hε]; have := min_le_right θ0 (1 - θ0); linarith
  set δ : ℝ := (1 - θ0) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  set σ : ℝ := Real.sqrt δ with hσ
  have hσpos : 0 < σ := Real.sqrt_pos.2 hδpos
  set R : ℝ := ‖A‖ + ‖J‖ + ‖T‖ with hR
  set M : ℝ := ‖A - J‖ + ‖T‖ / σ with hM
  have hball : ∀ θ ∈ ball θ0 ε, 0 < θ ∧ θ < 1 ∧ δ ≤ 1 - θ ^ 2 := by
    intro θ hθ
    rw [mem_ball, Real.dist_eq, abs_lt] at hθ
    refine ⟨by linarith, by linarith, ?_⟩
    have : δ ≤ 1 - θ := by rw [hδ]; linarith
    nlinarith
  have hsge : ∀ θ ∈ ball θ0 ε, σ ≤ Real.sqrt (1 - θ ^ 2) := fun θ hθ =>
    Real.sqrt_le_sqrt (hball θ hθ).2.2
  have hnorm : ∀ θ ∈ ball θ0 ε, ∀ x : EuclideanSpace ℝ ι,
      ‖A - J - (θ / Real.sqrt (1 - θ ^ 2)) • T x‖ ≤ M * (1 + ‖x‖) := by
    intro θ hθ x
    obtain ⟨ha, hb, hc⟩ := hball θ hθ
    have hs := hsge θ hθ
    have hsp : 0 < Real.sqrt (1 - θ ^ 2) := hσpos.trans_le hs
    have hq : θ / Real.sqrt (1 - θ ^ 2) ≤ 1 / σ := by
      rw [div_le_div_iff₀ hsp hσpos]
      nlinarith
    calc ‖A - J - (θ / Real.sqrt (1 - θ ^ 2)) • T x‖
        ≤ ‖A - J‖ + ‖(θ / Real.sqrt (1 - θ ^ 2)) • T x‖ := norm_sub_le _ _
      _ = ‖A - J‖ + (θ / Real.sqrt (1 - θ ^ 2)) * ‖T x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ ‖A - J‖ + (1 / σ) * (‖T‖ * ‖x‖) := by
          gcongr
          exact T.le_opNorm x
      _ ≤ M * (1 + ‖x‖) := by
          rw [hM]
          have h1 := norm_nonneg (A - J)
          have h2 : 0 ≤ ‖T‖ / σ := by positivity
          have h3 := norm_nonneg x
          have : 1 / σ * (‖T‖ * ‖x‖) = ‖T‖ / σ * ‖x‖ := by ring
          rw [this]
          nlinarith [mul_nonneg h1 h3]
  have hF'cont : Continuous fun x : EuclideanSpace ℝ ι =>
      fderiv ℝ h (XX A J T θ0 x) (A - J - (θ0 / Real.sqrt (1 - θ0 ^ 2)) • T x) := by
    refine Continuous.clm_apply (hcd.comp (continuous_XX_x A J T θ0)) ?_
    fun_prop
  have hθ0' : θ0 ∈ ball θ0 ε := mem_ball_self hεpos
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (s := ball θ0 ε)
    (F := fun θ x => h (XX A J T θ x))
    (F' := fun θ x => fderiv ℝ h (XX A J T θ x) (A - J - (θ / Real.sqrt (1 - θ ^ 2)) • T x))
    (bound := fun x : EuclideanSpace ℝ ι => C * (1 + R) ^ q * M * (1 + ‖x‖) ^ (q + 1))
    (ball_mem_nhds θ0 hεpos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Filter.Eventually.of_forall fun θ =>
      (hch.comp (continuous_XX_x A J T θ)).aestronglyMeasurable
  · exact integrable_of_poly μ ((hch.comp (continuous_XX_x A J T θ0)).aestronglyMeasurable)
      (C * (1 + R) ^ q) q fun x => by
        rw [mul_assoc]
        exact PB_XX h0 (hball θ0 hθ0').1.le (hball θ0 hθ0').2.1.le le_rfl x
  · exact hF'cont.aestronglyMeasurable
  · refine ae_of_all _ fun x θ hθ => ?_
    obtain ⟨ha, hb, hc⟩ := hball θ hθ
    have h2 := PB_XX h1 ha.le hb.le (le_refl R) x
    calc ‖fderiv ℝ h (XX A J T θ x) (A - J - (θ / Real.sqrt (1 - θ ^ 2)) • T x)‖
        ≤ ‖fderiv ℝ h (XX A J T θ x)‖ * ‖A - J - (θ / Real.sqrt (1 - θ ^ 2)) • T x‖ :=
          (fderiv ℝ h (XX A J T θ x)).le_opNorm _
      _ ≤ (C * ((1 + R) ^ q * (1 + ‖x‖) ^ q)) * (M * (1 + ‖x‖)) :=
          mul_le_mul h2 (hnorm θ hθ x) (norm_nonneg _) ((norm_nonneg _).trans h2)
      _ = C * (1 + R) ^ q * M * (1 + ‖x‖) ^ (q + 1) := by ring
  · exact (integrable_poly μ (q + 1)).const_mul _
  · refine ae_of_all _ fun x θ hθ => ?_
    obtain ⟨ha, hb, hc⟩ := hball θ hθ
    have hpos : 0 < 1 - θ ^ 2 := by linarith
    have h3 := (hdiff (XX A J T θ x)).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_XX A J T x hpos)
    exact h3

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Matrix Filter Topology NormedSpace
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem fderiv_log_one {Λ : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hΛ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Λ 1)
    (h2 : ∀ᶠ Y in 𝓝 (0 : Matrix (Fin N) (Fin N) ℂ), Λ (exp Y) = Y) (y : Matrix (Fin N) (Fin N) ℂ) :
    fderiv ℝ Λ 1 y = y := by
  have h1 : HasFDerivAt Λ (fderiv ℝ Λ 1) (exp (0 : Matrix (Fin N) (Fin N) ℂ)) := by
    rw [NormedSpace.exp_zero]
    exact (hΛ.differentiableAt (by simp)).hasFDerivAt
  have h3 := h1.comp 0 (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix (Fin N) (Fin N) ℂ))
  have h4 : HasFDerivAt (Λ ∘ exp) (ContinuousLinearMap.id ℝ (Matrix (Fin N) (Fin N) ℂ)) 0 :=
    (hasFDerivAt_id (0 : Matrix (Fin N) (Fin N) ℂ)).congr_of_eventuallyEq h2
  have := congrArg (fun L => L y) (h3.unique h4)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, one_apply_eq_self] at this
  exact this

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {R : Type} [CommRing R] [DecidableEq R]

theorem contDiff_PM_param {k : ℕ} (Y : Fin k → Lie N) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun t : Fin k → ℝ => YMFlow.Lib.SUChart.PM Y t) :=
  YMFlow.Lib.SUChart.contDiff_PM.comp (contDiff_const.prodMk contDiff_id)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

theorem hasSum_iteratedFDeriv_comp {Fi : ι → F → ℝ} {Ff : F → ℝ} {β : E → F} {l : ℕ}
    (hFi : ∀ i, ContDiffAt ℝ l (Fi i) 0) (hFf : ContDiffAt ℝ l Ff 0) (hβ : ContDiffAt ℝ l β 0)
    (hβ0 : β 0 = 0)
    (hjet : ∀ k ≤ l, iteratedFDeriv ℝ k Ff 0 = ∑' i, iteratedFDeriv ℝ k (Fi i) 0)
    (hsum : ∀ k ≤ l, Summable fun i => ‖iteratedFDeriv ℝ k (Fi i) 0‖) :
    HasSum (fun i => iteratedFDeriv ℝ l (Fi i ∘ β) 0) (iteratedFDeriv ℝ l (Ff ∘ β) 0) ∧
      Summable fun i => ‖iteratedFDeriv ℝ l (Fi i ∘ β) 0‖ := by
  classical
  set u : ι → ℝ := fun i => ∑ k ∈ Finset.range (l + 1), ‖iteratedFDeriv ℝ k (Fi i) 0‖ with hu
  have hus : Summable u := summable_sum fun k hk => hsum k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  have hule : ∀ i k, k ≤ l → ‖iteratedFDeriv ℝ k (Fi i) 0‖ ≤ u i := fun i k hk =>
    Finset.single_le_sum (f := fun k => ‖iteratedFDeriv ℝ k (Fi i) 0‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 (by omega))
  set D : ℝ := 1 + ∑ k ∈ Finset.range (l + 1), ‖iteratedFDeriv ℝ k β 0‖ with hD
  have hD1 : 1 ≤ D := by
    have : 0 ≤ ∑ k ∈ Finset.range (l + 1), ‖iteratedFDeriv ℝ k β 0‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hDk : ∀ i, 1 ≤ i → i ≤ l → ‖iteratedFDeriv ℝ i β 0‖ ≤ D ^ i := by
    intro i hi1 hil
    have h1 : ‖iteratedFDeriv ℝ i β 0‖ ≤ ∑ k ∈ Finset.range (l + 1), ‖iteratedFDeriv ℝ k β 0‖ :=
      Finset.single_le_sum (f := fun k => ‖iteratedFDeriv ℝ k β 0‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.2 (by omega))
    have h2 : D ≤ D ^ i := by simpa using pow_le_pow_right₀ hD1 hi1
    linarith
  have hcomp : ∀ g : F → ℝ, ContDiffAt ℝ l g 0 → ∀ C : ℝ, (∀ k ≤ l, ‖iteratedFDeriv ℝ k g 0‖ ≤ C) →
      ‖iteratedFDeriv ℝ l (g ∘ β) 0‖ ≤ l.factorial * C * D ^ l := fun g hg C hC =>
    YMFlow.Lib.Taylor.norm_iteratedFDeriv_comp_le_at_Mixed (by rw [hβ0]; exact hg) hβ (C := C) (D := D)
      (fun i hi => by rw [hβ0]; exact hC i hi) hDk
  have habs : Summable fun i => ‖iteratedFDeriv ℝ l (Fi i ∘ β) 0‖ :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _)
      (fun i => hcomp (Fi i) (hFi i) (u i) (fun k hk => hule i k hk))
      ((hus.mul_left (l.factorial : ℝ)).mul_right (D ^ l) |>.congr fun i => by ring)
  refine ⟨?_, habs⟩
  have hsm : ∀ S : Finset ι, ContDiffAt ℝ l (fun x => Ff x - ∑ i ∈ S, Fi i x) 0 := fun S =>
    hFf.sub (ContDiffAt.sum fun i _ => hFi i)
  have hcompS : ∀ S : Finset ι, ContDiffAt ℝ l ((fun x => Ff x - ∑ i ∈ S, Fi i x) ∘ β) 0 :=
    fun S => by
      have := hsm S
      exact (by rw [hβ0]; exact this : ContDiffAt ℝ l _ (β 0)).comp 0 hβ
  have hS : ∀ S : Finset ι, iteratedFDeriv ℝ l (Ff ∘ β) 0 - ∑ i ∈ S, iteratedFDeriv ℝ l (Fi i ∘ β) 0 =
      iteratedFDeriv ℝ l ((fun x => Ff x - ∑ i ∈ S, Fi i x) ∘ β) 0 := by
    intro S
    have hFb : ContDiffAt ℝ l (Ff ∘ β) 0 := (by rw [hβ0]; exact hFf : ContDiffAt ℝ l Ff (β 0)).comp 0 hβ
    have hFib : ∀ i, ContDiffAt ℝ l (Fi i ∘ β) 0 := fun i =>
      (by rw [hβ0]; exact hFi i : ContDiffAt ℝ l (Fi i) (β 0)).comp 0 hβ
    have e : (fun x => Ff x - ∑ i ∈ S, Fi i x) ∘ β = fun x => (Ff ∘ β) x - ∑ i ∈ S, (Fi i ∘ β) x := rfl
    have hsb : ContDiffAt ℝ l (fun x => ∑ i ∈ S, (Fi i ∘ β) x) 0 := ContDiffAt.sum fun i _ => hFib i
    rw [e]
    have := iteratedFDeriv_sub_apply (i := l) hFb hsb
    rw [iteratedFDeriv_fun_sum_apply (fun i _ => hFib i)] at this
    exact this.symm
  have htail : ∀ S : Finset ι, ∀ k ≤ l, ‖iteratedFDeriv ℝ k (fun x => Ff x - ∑ i ∈ S, Fi i x) 0‖ ≤
      (∑' i, u i) - ∑ i ∈ S, u i := by
    intro S k hk
    have hsk : Summable fun i => iteratedFDeriv ℝ k (Fi i) 0 := (hsum k hk).of_norm
    have hsb : ContDiffAt ℝ k (fun x => ∑ i ∈ S, Fi i x) 0 :=
      ContDiffAt.sum fun i _ => (hFi i).of_le (by exact_mod_cast hk)
    have := iteratedFDeriv_sub_apply (i := k) (hFf.of_le (by exact_mod_cast hk)) hsb
    rw [iteratedFDeriv_fun_sum_apply (fun i _ => (hFi i).of_le (by exact_mod_cast hk))] at this
    rw [show (fun x => Ff x - ∑ i ∈ S, Fi i x) = Ff - fun x => ∑ i ∈ S, Fi i x from rfl, this,
      hjet k hk]
    have h1 := hsk.sum_add_tsum_subtype_compl S
    have h2 := hus.sum_add_tsum_subtype_compl S
    have hs1 : Summable fun i : {x // x ∉ S} => iteratedFDeriv ℝ k (Fi i) 0 := hsk.subtype _
    have hs2 : Summable fun i : {x // x ∉ S} => u i := hus.subtype _
    have e1 : ∑' i, iteratedFDeriv ℝ k (Fi i) 0 - ∑ i ∈ S, iteratedFDeriv ℝ k (Fi i) 0 =
        ∑' i : {x // x ∉ S}, iteratedFDeriv ℝ k (Fi i) 0 := by rw [← h1]; abel
    have e2 : (∑' i, u i) - ∑ i ∈ S, u i = ∑' i : {x // x ∉ S}, u i := by rw [← h2]; ring
    have hs1n : Summable fun i : {x // x ∉ S} => ‖iteratedFDeriv ℝ k (Fi i) 0‖ :=
      (hsum k hk).subtype _
    rw [e1, e2]
    refine (norm_tsum_le_tsum_norm hs1n).trans ?_
    exact Summable.tsum_le_tsum (fun i => hule i k hk) hs1n hs2
  have hu0 : Filter.Tendsto (fun S : Finset ι => (∑' i, u i) - ∑ i ∈ S, u i) Filter.atTop (nhds 0) := by
    have := hus.hasSum
    have h2 := (tendsto_const_nhds (x := ∑' i, u i)).sub this
    simpa using h2
  unfold HasSum
  rw [SummationFilter.unconditional_filter, tendsto_iff_norm_sub_tendsto_zero]
  have g0 : Filter.Tendsto (fun S : Finset ι => ((l.factorial : ℝ) * ((∑' i, u i) - ∑ i ∈ S, u i)) * D ^ l)
      Filter.atTop (nhds 0) := by
    simpa using (hu0.const_mul (l.factorial : ℝ)).mul_const (D ^ l)
  refine squeeze_zero (fun S => norm_nonneg _) (fun S => ?_) g0
  rw [norm_sub_rev, hS S]
  exact hcomp (fun x => Ff x - ∑ i ∈ S, Fi i x) (hsm S) _ (htail S)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open NormedSpace
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem rho_one_Plaquette (hN : N ≠ 0) : YMFlow.rho (1 : SU N) = 0 := by
  unfold YMFlow.rho
  have : ((1 : SU N) : Matrix (Fin N) (Fin N) ℂ) = 1 := rfl
  rw [this, Matrix.trace_one]
  simp only [Fintype.card_fin, Complex.natCast_re]
  field_simp
  ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ENNReal NNReal
variable {N : ℕ} {L : ℕ+}

theorem le_smooth (n : ℕ) : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.2 le_top

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {R : Type} [DecidableEq R]

theorem le_supDeriv (f : Field R (SU N) → ℝ) (X : Finset (Link R)) (U : Field R (SU N)) (i : ℕ) :
    (‖derivX f X U i‖₊ : ℝ≥0∞) ≤ supDeriv f X i :=
  le_iSup (fun U => (‖derivX f X U i‖₊ : ℝ≥0∞)) U

theorem contDiffAt_nat_of_isCk {f : Field R (SU N) → ℝ} {X : Finset (Link R)} {k : ℕ}
    (hs : IsCk (k : WithTop ℕ∞) f X) (U : Field R (SU N)) {i : ℕ} (hi : i ≤ k) :
    ContDiffAt ℝ i (chart f X U) 0 :=
  (hs U).of_le (by exact_mod_cast hi)

/-- The derivative of a finite combination `r ∑ g_σ` is the combination of the derivatives. -/
theorem derivX_avg_eq {ι : Type} (s : Finset ι) (g : ι → Field R (SU N) → ℝ) (r : ℝ)
    (Y : Finset (Link R)) (U : Field R (SU N)) (i : ℕ)
    (hg : ∀ σ ∈ s, ContDiffAt ℝ i (chart (g σ) Y U) 0) :
    derivX (fun V => r * ∑ σ ∈ s, g σ V) Y U i = r • ∑ σ ∈ s, derivX (g σ) Y U i := by
  have hc : chart (fun V => r * ∑ σ ∈ s, g σ V) Y U =
      fun a => r • ∑ σ ∈ s, chart (g σ) Y U a := by
    funext a
    simp [chart]
  have hsum : ContDiffAt ℝ i (fun a => ∑ σ ∈ s, chart (g σ) Y U a) 0 := ContDiffAt.sum hg
  unfold derivX
  rw [hc, iteratedFDeriv_const_smul_apply' hsum, iteratedFDeriv_fun_sum_apply hg]

theorem derivX_avg_le {ι : Type} (s : Finset ι) (g : ι → Field R (SU N) → ℝ) (r : ℝ)
    (Y : Finset (Link R)) (U : Field R (SU N)) (i : ℕ)
    (hg : ∀ σ ∈ s, ContDiffAt ℝ i (chart (g σ) Y U) 0) :
    (‖derivX (fun V => r * ∑ σ ∈ s, g σ V) Y U i‖₊ : ℝ≥0∞) ≤
      (‖r‖₊ : ℝ≥0∞) * ∑ σ ∈ s, (‖derivX (g σ) Y U i‖₊ : ℝ≥0∞) := by
  have hd := derivX_avg_eq s g r Y U i hg
  have h1 : ‖derivX (fun V => r * ∑ σ ∈ s, g σ V) Y U i‖₊ ≤
      ‖r‖₊ * ∑ σ ∈ s, ‖derivX (g σ) Y U i‖₊ := by
    rw [hd]
    refine (nnnorm_smul_le r (∑ σ ∈ s, derivX (g σ) Y U i)).trans ?_
    gcongr
    exact nnnorm_sum_le s (fun σ => derivX (g σ) Y U i)
  calc (‖derivX (fun V => r * ∑ σ ∈ s, g σ V) Y U i‖₊ : ℝ≥0∞)
      ≤ ((‖r‖₊ * ∑ σ ∈ s, ‖derivX (g σ) Y U i‖₊ : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast h1
    _ = _ := by push_cast; rfl

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {R : Type} [CommRing R]

/-- The link map of a symmetry, the orientation forgotten. -/
def lkS (Θ : Sym R) (e : Link R) : Link R := (Θ.applyLink e).1

theorem lkS_injective (Θ : Sym R) : Function.Injective (lkS Θ) := by
  rintro ⟨x, i⟩ ⟨x', i'⟩ h
  have h2 : Θ.perm i = Θ.perm i' := by
    have := congrArg Prod.snd h
    unfold lkS Sym.applyLink at this
    simp only at this
    split_ifs at this <;> exact this
  have hi := Θ.perm.injective h2
  subst hi
  have h1 := congrArg Prod.fst h
  unfold lkS Sym.applyLink at h1
  simp only at h1
  have : Θ.apply x = Θ.apply x' := by
    split_ifs at h1 <;> simpa using h1
  rw [YMFlow.Lib.Graphs.apply_injective Θ this]

/-- The twist of the link `e` under the pull by `Θ`: the identity if `Θ` keeps the orientation, and
`X ↦ -Ad(U_{Θe}⁻¹) X` otherwise. -/
def twL (Θ : Sym R) (U : Field R (SU N)) (e : Link R) : Lie N ≃ₗᵢ[ℝ] Lie N :=
  if (Θ.applyLink e).2 then LinearIsometryEquiv.refl ℝ _
  else (YMFlow.Lib.SUChart.adLIE (U (lkS Θ e))⁻¹).trans (LinearIsometryEquiv.neg ℝ)

theorem twL_apply (Θ : Sym R) (U : Field R (SU N)) (e : Link R) (X : Lie N) :
    twL Θ U e X = if (Θ.applyLink e).2 then X else -(adSU (U (lkS Θ e))⁻¹ X) := by
  unfold twL
  split_ifs <;> rfl

theorem pull_expMul' (Θ : Sym R) (B : Field R (Lie N)) (U : Field R (SU N)) :
    Θ.pull (expMul B U) = expMul (fun e => twL Θ U e (B (lkS Θ e))) (Θ.pull U) := by
  funext e
  simp only [Sym.pull, expMul, twL_apply]
  by_cases h : (Θ.applyLink e).2 = true
  · simp [h, lkS]
  · have h' : (Θ.applyLink e).2 = false := by simpa using h
    simp only [h', Bool.false_eq_true, if_false, mul_inv_rev, ← YMFlow.Lib.SUChart.expSU_neg, lkS]
    rw [YMFlow.Lib.SUChart.mul_expSU, YMFlow.Lib.SUChart.adSU_neg]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {R : Type} [CommRing R]
variable [DecidableEq R]

/-- `e ↦ Θ e` is a bijection from `X` onto its image. -/
def imgEquivS (Θ : Sym R) (X : Finset (Link R)) : X ≃ X.image (lkS Θ) :=
  Equiv.ofBijective (fun e => ⟨lkS Θ e.1, Finset.mem_image_of_mem _ e.2⟩)
    ⟨fun a b h => Subtype.ext (lkS_injective Θ (congrArg Subtype.val h)), fun f => by
      obtain ⟨f, hf⟩ := f
      rw [Finset.mem_image] at hf
      obtain ⟨e, he, rfl⟩ := hf
      exact ⟨⟨e, he⟩, rfl⟩⟩

/-- The linear isometry through which the chart of `f ∘ pull Θ` at `U` is that of `f` at `U^Θ`. -/
def pullL (Θ : Sym R) (X : Finset (Link R)) (U : Field R (SU N)) :
    (X.image (lkS Θ) → Lie N) ≃ₗᵢ[ℝ] (X → Lie N) :=
  YMFlow.Lib.SUChart.reindexLIE (imgEquivS Θ X) fun e => twL Θ U e.1

theorem pullL_apply (Θ : Sym R) (X : Finset (Link R)) (U : Field R (SU N))
    (a : X.image (lkS Θ) → Lie N) (e : X) :
    pullL Θ X U a e = twL Θ U e.1 (a ⟨lkS Θ e.1, Finset.mem_image_of_mem _ e.2⟩) := rfl

theorem chart_pull' (Θ : Sym R) {f : Field R (SU N) → ℝ} {X : Finset (Link R)}
    (hf : DependsOn f (X : Set (Link R))) (U : Field R (SU N)) :
    chart (fun V => f (Θ.pull V)) (X.image (lkS Θ)) U =
      chart f X (Θ.pull U) ∘ pullL Θ X U := by
  funext a
  unfold chart
  simp only [Function.comp_apply]
  apply hf
  intro e he
  have he' : e ∈ X := he
  rw [pull_expMul']
  simp only [expMul, extendZero, he', dif_pos, pullL_apply]
  have hm : lkS Θ e ∈ X.image (lkS Θ) := Finset.mem_image_of_mem _ he'
  rw [dif_pos hm]

theorem derivX_pull_norm' (Θ : Sym R) {f : Field R (SU N) → ℝ} {X : Finset (Link R)}
    (hf : DependsOn f (X : Set (Link R))) (U : Field R (SU N)) (i : ℕ) :
    ‖derivX (fun V => f (Θ.pull V)) (X.image (lkS Θ)) U i‖ =
      ‖derivX f X (Θ.pull U) i‖ := by
  unfold derivX
  rw [chart_pull' Θ hf U, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  simp

theorem derivX_pull_apply (Θ : Sym R) {f : Field R (SU N) → ℝ} {X : Finset (Link R)}
    (hf : DependsOn f (X : Set (Link R))) (U : Field R (SU N)) (i : ℕ)
    (At : Fin i → (X.image (lkS Θ) → Lie N)) :
    derivX (fun V => f (Θ.pull V)) (X.image (lkS Θ)) U i At =
      derivX f X (Θ.pull U) i (fun l => pullL Θ X U (At l)) := by
  unfold derivX
  rw [chart_pull' Θ hf U, iteratedFDeriv_comp_lie]
  simp

theorem supDeriv_pull_le' (Θ : Sym R) {f : Field R (SU N) → ℝ} {X : Finset (Link R)}
    (hf : DependsOn f (X : Set (Link R))) (i : ℕ) :
    supDeriv (fun V => f (Θ.pull V)) (X.image (lkS Θ)) i ≤ supDeriv f X i := by
  unfold supDeriv
  refine iSup_le fun U => ?_
  have h2 : (‖derivX (fun V => f (Θ.pull V)) (X.image (lkS Θ)) U i‖₊ : ℝ≥0∞) =
      ‖derivX f X (Θ.pull U) i‖₊ := by
    congr 1
    exact NNReal.eq (derivX_pull_norm' Θ hf U i)
  rw [h2]
  exact le_iSup (fun U => (‖derivX f X U i‖₊ : ℝ≥0∞)) _

theorem isCk_pull' (Θ : Sym R) {f : Field R (SU N) → ℝ} {X : Finset (Link R)} {k : WithTop ℕ∞}
    (hf : DependsOn f (X : Set (Link R))) (hk : IsCk k f X) :
    IsCk k (fun V => f (Θ.pull V)) (X.image (lkS Θ)) := by
  intro U
  rw [chart_pull' Θ hf U]
  have h := hk (Θ.pull U)
  have h0 : (pullL Θ X U) (0 : X.image (lkS Θ) → Lie N) = 0 := map_zero _
  refine ContDiffAt.comp (0 : X.image (lkS Θ) → Lie N)
    (g := chart f X (Θ.pull U)) ?_ ?_
  · rw [h0]; exact h
  · exact (pullL Θ X U).toContinuousLinearEquiv.contDiff.contDiffAt

theorem dependsOn_pull' (Θ : Sym R) {f : Field R (SU N) → ℝ} {X : Finset (Link R)}
    (hf : DependsOn f (X : Set (Link R))) :
    DependsOn (fun V => f (Θ.pull V)) ((X.image (lkS Θ) : Finset (Link R)) : Set (Link R)) := by
  intro V V' h
  apply hf
  intro e he
  have hm : lkS Θ e ∈ X.image (lkS Θ) := Finset.mem_image_of_mem _ (Finset.mem_coe.mp he)
  have hv := h _ (Finset.mem_coe.mpr hm)
  simp only [Sym.pull]
  unfold lkS at hv hm
  rw [hv]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow

theorem pdist_src_le (e : Link ℤ) : pdist e.1 0 ≤ pdist e.tgt 0 + 1 := by
  unfold pdist
  refine Finset.sup_le fun i _ => ?_
  have h := Finset.le_sup (f := fun i => CoordAbs.cabs (e.tgt i - (0 : Pt ℤ) i)) (Finset.mem_univ i)
  simp only [CoordAbs.cabs, Pi.zero_apply, sub_zero, Link.tgt, Pi.add_apply, unit] at h ⊢
  by_cases hi : i = e.2
  · subst hi
    simp only [Pi.single_eq_same] at h ⊢
    omega
  · simp only [Pi.single_eq_of_ne hi] at h ⊢
    omega

/-- Summation along paths: a function with gradient bounded by `M` grows at most linearly. -/
theorem grad_growth {M : ℝ} (φ : Pt ℤ → ℝ) (h : ∀ e : Link ℤ, |grad φ e| ≤ M) :
    ∀ (n : ℕ) (x : Pt ℤ), ∑ i, (x i).natAbs = n → |φ x - φ 0| ≤ M * n := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have : x = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff.1 hx) i (Finset.mem_univ i)
      simpa using this
    subst this
    simp
  | succ n ih =>
    intro x hx
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra hc
      push Not at hc
      simp [hc] at hx
    have hsplit : ∀ y : Pt ℤ, (∀ j, j ≠ i → y j = x j) →
        ∑ j, (y j).natAbs + (x i).natAbs = ∑ j, (x j).natAbs + (y i).natAbs := by
      intro y hy
      rw [← Finset.add_sum_erase Finset.univ (fun j => (y j).natAbs) (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun j => (x j).natAbs) (Finset.mem_univ i)]
      have : ∑ j ∈ Finset.univ.erase i, (y j).natAbs = ∑ j ∈ Finset.univ.erase i, (x j).natAbs :=
        Finset.sum_congr rfl fun j hj => by rw [hy j (Finset.ne_of_mem_erase hj)]
      rw [this]; ring
    rcases lt_or_gt_of_ne hi with hneg | hpos
    · -- x i < 0: y = x + e_i
      set y : Pt ℤ := Function.update x i (x i + 1) with hy
      have hyj : ∀ j, j ≠ i → y j = x j := fun j hj => by simp [hy, hj]
      have hyi : y i = x i + 1 := by simp [hy]
      have h1 := hsplit y hyj
      have h2 : ∑ j, (y j).natAbs = n := by rw [hyi] at h1; omega
      have h3 := ih y h2
      have h4 : |φ x - φ y| ≤ M := by
        have := h ((x, i) : Link ℤ)
        have e1 : Link.tgt ((x, i) : Link ℤ) = y := by
          funext j
          by_cases hj : j = i
          · subst hj; simp [Link.tgt, unit, hyi]
          · simp [Link.tgt, unit, hyj j hj, hj]
        simp only [grad, e1] at this
        rwa [abs_sub_comm]
      calc |φ x - φ 0| ≤ |φ x - φ y| + |φ y - φ 0| := abs_sub_le _ _ _
        _ ≤ M + M * n := add_le_add h4 h3
        _ = M * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    · -- x i > 0: y = x - e_i
      set y : Pt ℤ := Function.update x i (x i - 1) with hy
      have hyj : ∀ j, j ≠ i → y j = x j := fun j hj => by simp [hy, hj]
      have hyi : y i = x i - 1 := by simp [hy]
      have h1 := hsplit y hyj
      have h2 : ∑ j, (y j).natAbs = n := by rw [hyi] at h1; omega
      have h3 := ih y h2
      have h4 : |φ x - φ y| ≤ M := by
        have := h ((y, i) : Link ℤ)
        have e1 : Link.tgt ((y, i) : Link ℤ) = x := by
          funext j
          by_cases hj : j = i
          · subst hj; simp [Link.tgt, unit, hyi]
          · simp [Link.tgt, unit, hyj j hj, hj]
        simp only [grad, e1] at this
        exact this
      calc |φ x - φ 0| ≤ |φ x - φ y| + |φ y - φ 0| := abs_sub_le _ _ _
        _ ≤ M + M * n := add_le_add h4 h3
        _ = M * ((n + 1 : ℕ) : ℝ) := by push_cast; ring

/-- `|φ(x) - φ(0)| ≤ 4 M |x|`. -/
theorem grad_growth' {M : ℝ} (φ : Pt ℤ → ℝ) (h : ∀ e : Link ℤ, |grad φ e| ≤ M) (x : Pt ℤ) :
    |φ x - φ 0| ≤ 4 * M * (pdist x 0 : ℝ) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (h (0, 0))
  have h1 := grad_growth φ h _ x rfl
  have h2 : ((∑ i, (x i).natAbs : ℕ) : ℝ) ≤ 4 * (pdist x 0 : ℝ) := by
    push_cast; exact YMFlow.Lib.Series.sum_natAbs_le_Scaling x
  calc |φ x - φ 0| ≤ M * ((∑ i, (x i).natAbs : ℕ) : ℝ) := h1
    _ ≤ M * (4 * (pdist x 0 : ℝ)) := mul_le_mul_of_nonneg_left h2 hM
    _ = _ := by ring

/-- A polynomial is dominated by an exponential: `(1+ρ)^l ≤ max(1, l/ν)^l e^{νρ}`. -/
theorem pow_le_exp {l : ℕ} (hl : 1 ≤ l) {ν : ℝ} (hν : 0 < ν) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (1 + ρ) ^ l ≤ (max 1 ((l : ℝ) / ν)) ^ l * Real.exp (ν * ρ) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  set c : ℝ := max 1 ((l : ℝ) / ν) with hc
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc2 : (l : ℝ) / ν ≤ c := le_max_right _ _
  have h1 : 1 + ρ ≤ c * Real.exp (ν * ρ / l) := by
    have h3 := Real.add_one_le_exp (ν * ρ / l)
    have h4 : 1 ≤ c * (ν / l) := by
      have : (l : ℝ) / ν * (ν / l) = 1 := by field_simp
      nlinarith [div_pos hν hl']
    calc 1 + ρ ≤ c * (ν * ρ / l + 1) := by
          have : c * (ν * ρ / l) = (c * (ν / l)) * ρ := by ring
          nlinarith
      _ ≤ c * Real.exp (ν * ρ / l) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          linarith
  calc (1 + ρ) ^ l ≤ (c * Real.exp (ν * ρ / l)) ^ l :=
        pow_le_pow_left₀ (by linarith) h1 l
    _ = c ^ l * Real.exp (ν * ρ) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        field_simp

end YMFlow.Lib.Taylor
