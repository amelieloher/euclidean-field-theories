module

public import SigmaModel.Statements.Mob.Trials
public import SigmaModel.Proofs.Bg.Laws.Tower.Tower
public import SigmaModel.Proofs.Bg.Laws.Kernel.Markov
public import SigmaModel.Proofs.Bg.Lp.Tools.LpTools
public import SigmaModel.Proofs.Mass.AngleMoments.MomentsTools

/-! Conditional L² norms as exterior majorants for MobTrialValue, L5531. -/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Bg
open scoped ENNReal

namespace SigmaModel.MobTrialValueTools

/-- Conditional L² norms have full-law L^p norm bounded by the original L^p norm
when p ≥ 2. The kernel representation supplies an everywhere exterior-measurable majorant. -/
theorem conditional_value_bound {R n : ℕ} [NeZero R] (hn : 0 < n)
    (β : ℝ) (Q : Finset (Site R R)) (p ξ D : ℝ) (hp : 2 ≤ p) (hξ : 0 ≤ ξ)
    (g : Config Q n → ℂ) (hg : Continuous g)
    (hbound : eLpNorm (fun q => g (Q.restrict q)) (ENNReal.ofReal p)
      (torusLaw β R R n) ≤ ENNReal.ofReal D) :
    MobExteriorBound β Q p (ξ * D) (fun η E =>
      ξ * ‖FormCalc.funCls (condLaw β Q η) g‖ ≤ E) := by
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw hn β R R
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨κ, hκ, he⟩ := Bg.CondLawKernel.proof n R R hn β Q
  let := hκ
  obtain ⟨U, hU, hUe⟩ := Bg.CondUpdateKernel.proof n R R hn β Q
  let := hU
  have hbind : μ.bind U = μ := by
    rw [show (U : Config (Site R R) n → Measure (Config (Site R R) n)) =
      condUpdate β Q from funext hUe]
    exact (Bg.TorusDisintegration.proof n hn β R R).2 Q
  let f (q : Config (Site R R) n) := g (Q.restrict q)
  have hf : Continuous f := hg.comp (continuous_pi fun x => continuous_apply (x : Site R R))
  let a (η : Config (Site R R) n) := ∫ q, ‖g q‖ ^ 2 ∂κ (exterior Q η)
  have ha : Measurable a := by
    exact (hg.norm.pow 2).stronglyMeasurable.integral_kernel.measurable.comp
      (Measurable.of_eval fun x => measurable_pi_apply (x : Site R R))
  have ha₀ (η : Config (Site R R) n) : 0 ≤ a η :=
    integral_nonneg fun _ => sq_nonneg _
  have haeq (η : Config (Site R R) n) : a η = ∫ q, ‖f q‖ ^ 2 ∂U η := by
    have hm : Continuous (fun q => ‖f q‖ ^ 2) := hf.norm.pow 2
    rw [hUe, condUpdate, integral_map (continuous_glue Q η).measurable.aemeasurable
      hm.aestronglyMeasurable]
    unfold a
    rw [he]
    congr 1
    funext q
    have hr : Q.restrict (glue Q q η) = q := by
      funext x
      simp [glue]
    simp [f, hr]
  let aRoot := fun η => Real.sqrt (a η)
  have har : Measurable aRoot := Real.continuous_sqrt.measurable.comp ha
  have hF : MemLp (fun q => ‖f q‖ ^ 2) (ENNReal.ofReal (p / 2)) (μ.bind U) := by
    rw [hbind]
    exact (hf.norm.pow 2).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨_, hamem, hnorm⟩ := Bg.LpTools.proof.2.2.2.2.1
    _ _ ℝ μ U (p / 2) (fun q => ‖f q‖ ^ 2) (by linarith) hF
  simp_rw [← haeq] at hamem hnorm
  rw [hbind] at hnorm hF
  have hnorm' : eLpNorm a (ENNReal.ofReal (p / 2)) μ ≤
      eLpNorm (fun q => ‖f q‖ ^ 2) (ENNReal.ofReal (p / 2)) μ :=
    (ENNReal.toReal_le_toReal hamem.eLpNorm_ne_top hF.eLpNorm_ne_top).mp hnorm
  have hpow (F : Config (Site R R) n → ℂ) (hF : AEStronglyMeasurable F μ) :
      eLpNorm (fun q => ‖F q‖ ^ 2) (ENNReal.ofReal (p / 2)) μ =
        eLpNorm F (ENNReal.ofReal p) μ ^ 2 := by
    rw [← ENNReal.rpow_natCast]
    simp only [← Real.rpow_natCast, Nat.cast_ofNat]
    rw [eLpNorm_norm_rpow F hF (by norm_num : 0 < (2 : ℝ)),
      ← ENNReal.ofReal_mul (by linarith : 0 ≤ p / 2)]
    congr 2
    ring_nf
  have hroot : eLpNorm aRoot (ENNReal.ofReal p) μ ≤ ENNReal.ofReal D := by
    have hsq : eLpNorm a (ENNReal.ofReal (p / 2)) μ =
        eLpNorm aRoot (ENNReal.ofReal p) μ ^ 2 := by
      have heq : a = fun η => ‖aRoot η‖ ^ 2 := by
        funext η
        simp [aRoot, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (ha₀ η)]
      conv_lhs => rw [heq]
      rw [← ENNReal.rpow_natCast]
      simp only [← Real.rpow_natCast, Nat.cast_ofNat]
      rw [eLpNorm_norm_rpow aRoot har.aestronglyMeasurable (by norm_num : 0 < (2 : ℝ)),
        ← ENNReal.ofReal_mul (by linarith : 0 ≤ p / 2)]
      congr 2
      ring_nf
    rw [hsq, hpow f hf.aestronglyMeasurable] at hnorm'
    have h := (ENNReal.pow_le_pow_left_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hnorm'
    exact h.trans hbound
  refine ⟨fun η => ξ * aRoot η, measurable_const.mul har, ?_, ?_, ?_⟩
  · intro η η' h
    have hx : exterior Q η = exterior Q η' := by
      funext x
      exact h x.2
    simp [aRoot, a, hx]
  · change eLpNorm (ξ • aRoot) _ μ ≤ _
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hξ,
      ENNReal.ofReal_mul hξ]
    exact mul_le_mul_right hroot _
  · filter_upwards [] with η
    let : IsProbabilityMeasure (condLaw β Q η) := isProbabilityMeasure_condLaw hn β Q η
    refine ⟨mul_nonneg hξ (Real.sqrt_nonneg _), mul_le_mul_of_nonneg_left ?_ hξ⟩
    refine (MassAngleMoments.funCls_norm_le hg).trans_eq ?_
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hg.aestronglyMeasurable]
    simp [aRoot, a, he, Real.sqrt_eq_rpow]

end SigmaModel.MobTrialValueTools
