module

public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.Sources.Main
import Phi44Eps.Proofs.S9.BackwardPath.Extension
import Phi44Eps.Proofs.S9.LinearLoss.Amplitude
import Phi44Eps.Proofs.S9.LogZ.Cumulants
import Phi44Eps.Proofs.S9.LogZ.Jet
import Phi44Eps.Proofs.S9.Transfer.Values
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Theorem C, the rate

Paper `paper/phi44eps.tex`, lines 289–296 and 3398–3402. The function `t ↦ W_R(tf)` has the derivative `dW_R(tf)[f]`. Proposition 10.2 compares this derivative at two late lengths, both with
`dW_*(tf)[f]`, uniformly in `t ∈ [0,1]`. The mean value theorem gives the comparison of `W_R(f)` at two late lengths, and the second length tends to infinity.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.TheoremC

variable {ε R a : ℝ} {g : ℝ≥0∞} {f : Space → ℝ}

/-! ### Test functions -/

theorem IsC2Test.isC2c (hf : IsC2Test a f) : IsC2c f :=
  ⟨hf.1, HasCompactSupport.intro (isCompact_closedBall (0 : Space) a) fun x hx => hf.2.1 x (by simpa using hx)⟩

theorem IsC2Test.mono {b : ℝ} (hf : IsC2Test a f) (h : a ≤ b) : IsC2Test b f :=
  ⟨hf.1, fun x hx => hf.2.1 x (h.trans_lt hx), fun i hi x => (hf.2.2 i hi x).trans h⟩

private theorem coord_le (hf : IsC2Test a f) (c : ℝ) {k : ℕ} (hk : k ≤ 2) (i : Fin k → Fin 3) (z : Space) : |coordDeriv i (c • f) z| ≤ |c| * a := by
  have h1 : |coordDeriv i (c • f) z| ≤ ‖iteratedFDeriv ℝ k (c • f) z‖ := by
    simpa only [coordDeriv, Real.norm_eq_abs, EuclideanSpace.single, PiLp.norm_single, norm_one, Finset.prod_const_one, mul_one] using
      (iteratedFDeriv ℝ k (c • f) z).le_opNorm fun t => EuclideanSpace.single (i t) 1
  refine h1.trans ?_
  rw [iteratedFDeriv_const_smul_apply (hf.1.of_le (by exact_mod_cast hk)).contDiffAt, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf.2.2 k hk z) (abs_nonneg _)

private theorem localTest (hf : IsC2Test a f) (ha : 1 ≤ a) : IsLocalTest a 0 (a⁻¹ • f) := by
  have h0 := one_pos.trans_le ha
  refine ⟨hf.1.const_smul a⁻¹, fun z hz => ?_, fun k hk i z => (coord_le hf a⁻¹ hk i z).trans_eq ?_⟩
  · rw [sub_zero] at hz
    simp [hf.2.1 z hz]
  · rw [abs_of_pos (inv_pos.2 h0), inv_mul_cancel₀ h0.ne']

/-- The sources `tf`, `|t| ≤ 1`, have a bounded amplitude. -/
private theorem source_smul (hf : IsC2Test a f) (ha : 1 ≤ a) {t : ℝ} (ht : |t| ≤ 1) : IsC2Source (t • f) ∧ c2Amplitude (t • f) 0 ≤ a := by
  have h0 : 0 ≤ a := zero_le_one.trans ha
  have h1 {k : ℕ} (hk : k ≤ 2) (i : Fin k → Fin 3) (z : Space) : |coordDeriv i (t • f) z| ≤ a * (1 + ‖z‖) :=
    (coord_le hf t hk i z).trans ((mul_le_of_le_one_left h0 ht).trans (le_mul_of_one_le_right h0 (by linarith [norm_nonneg z])))
  exact ⟨⟨hf.1.const_smul t, a, fun k hk i z => h1 hk i z⟩, LinearLoss.c2Amplitude_le_of h0 fun k hk i z => by simpa only [sub_zero] using h1 hk i z⟩

/-! ### The derivative of `W_R` along a line -/

private theorem unitSource_smul (t : ℝ) (q : Space → ℝ) : unitSource ε R (t • q) = t • unitSource ε R q := by
  funext x
  simp only [unitSource, Pi.smul_apply, smul_eq_mul]
  ring

private theorem pairing_smul (t : ℝ) (u φ : Field) : fieldPairing (t • u) φ = t * fieldPairing u φ := by
  simp only [fieldPairing, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

private theorem ferro (hw : CriticalObjectsWellDefined ε g) (hg : 0 < g) : IsFerroParam g (-criticalMass ε g) :=
  ⟨hg, fun h => neg_pos.2 (hw.criticalIsingMass h)⟩

/-- `d/dt W_R(tf) = dW_R(tf)[f]`, written with the test function `a⁻¹f`. -/
private theorem hasDerivAt_runningW (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hw : CriticalObjectsWellDefined ε g) (hR : 1 ≤ R) (ha : a ≠ 0)
    (hf : IsC2c f) (t : ℝ) :
    HasDerivAt (fun t : ℝ => runningW ε g (criticalMass ε g) R (t • f)) (a * runningWDeriv ε g (criticalMass ε g) R (t • f) ![a⁻¹ • f]) t := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have hgb := ferro hw hg
  have hχ := hw.cutSusceptibility_lt_top R hR0
  have h0 : IsSource (0 : Field) := ⟨0, by simp [HasGrowth]⟩
  set u := unitSource ε R f with hu
  have hfin : u.support.Finite := Transfer.finite_unitSource hR0 hf.2
  set μ := cutLaw ε g (criticalMass ε g) R 0 with hμd
  have hμ : HasExpMoments μ := (LogZ.cutLaw_exists hε hgb hR0 hχ h0).2
  have hP := hμ.1
  have hI (s : ℝ) : Integrable (fun φ => Real.exp (s * fieldPairing u φ)) μ := by
    refine ((GrowingSource.isLocal_exp_linearSum hfin.toFinset (s • u)).integrable hμ).congr (.of_forall fun φ => congrArg Real.exp ?_)
    rw [LogZ.fieldPairing_eq_support hfin]
    simp only [linearSum, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  have hdom : integrableExpSet (fieldPairing u) μ = Set.univ := Set.eq_univ_of_forall hI
  have ht : t ∈ interior (integrableExpSet (fieldPairing u) μ) := by simp [hdom]
  have hder := (analyticAt_cgf ht).differentiableAt.hasDerivAt
  rw [deriv_cgf ht] at hder
  have hwgt := (sourceWeight.2 ε hε g (criticalMass ε g) (ENNReal.ofReal R) 0 (t • u) hgb (ENNReal.ofReal_pos.2 hR0) (LogZ.admissible_of_isSource h0 hχ hR0)
    (hfin.subset (Function.support_const_smul_subset t _))).2.2
  rw [cutLawTop_ofReal ε g _ hR0, cutLawTop_ofReal ε g _ hR0, zero_add] at hwgt
  have hfun : (fun t : ℝ => runningW ε g (criticalMass ε g) R (t • f)) = cgf (fieldPairing u) μ := by
    funext s
    simp only [runningW, unitSource_smul, pairing_smul, cgf, mgf, hu, hμd]
  rw [hfun]
  refine hder.congr_deriv ?_
  have h1 : runningWDeriv ε g (criticalMass ε g) R (t • f) ![a⁻¹ • f] = ∫ φ, fieldPairing (unitSource ε R (a⁻¹ • f)) φ ∂cutLaw ε g (criticalMass ε g) R (unitSource ε R (t • f)) :=
    jointCumulant_fin_one _ _
  simp only [unitSource_smul, pairing_smul, ← hu] at h1
  rw [h1, integral_const_mul, mul_inv_cancel_left₀ ha, hwgt, integral_tilted]
  simp only [pairing_smul, smul_eq_mul, mgf]
  rw [← integral_div]
  exact integral_congr_ae (.of_forall fun φ => by ring)

/-! ### The comparison -/

theorem tendsto_lateError {c₁ Rstar : ℝ} (hRs : 0 < Rstar) (h : 0 < rateExp c₁ ε) : Tendsto (lateError c₁ Rstar ε g) atTop (𝓝 0) := by
  have hL : 0 < lateLength Rstar ε g := mul_pos hRs (Real.exp_pos _)
  have h1 := ((tendsto_rpow_neg_atTop h).comp (tendsto_id.atTop_div_const hL)).const_mul (ε ^ 2)
  rw [mul_zero] at h1
  exact h1

/-- If the derivatives of `W` at two lengths are close to the same numbers for all sources `tf`, then the values at `f` are close. -/
private theorem runningW_sub_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {g' : ℝ≥0∞} (hg : 0 < g) (hg' : 0 < g') (hw : CriticalObjectsWellDefined ε g)
    (hw' : CriticalObjectsWellDefined ε g') {R' : ℝ} (hR : 1 ≤ R) (hR' : 1 ≤ R') (ha : 0 < a) (hf : IsC2c f) {m : ℝ → ℝ} {d d' : ℝ}
    (h : ∀ t : ℝ, |t| ≤ 1 → |runningWDeriv ε g (criticalMass ε g) R (t • f) ![a⁻¹ • f] - m t| ≤ d)
    (h' : ∀ t : ℝ, |t| ≤ 1 → |runningWDeriv ε g' (criticalMass ε g') R' (t • f) ![a⁻¹ • f] - m t| ≤ d') :
    |runningW ε g (criticalMass ε g) R f - runningW ε g' (criticalMass ε g') R' f| ≤ a * (d + d') := by
  have hz (g : ℝ≥0∞) (R : ℝ) (hg : 0 < g) (hw : CriticalObjectsWellDefined ε g) (hR : 1 ≤ R) : runningW ε g (criticalMass ε g) R 0 = 0 := by
    have hP := (LogZ.cutLaw_exists hε (ferro hw hg) (one_pos.trans_le hR) (hw.cutSusceptibility_lt_top R (one_pos.trans_le hR)) (h := 0)
      ⟨0, by simp [HasGrowth]⟩).2.1
    have h0 : unitSource ε R 0 = 0 := by ext x; simp [unitSource]
    simp [runningW, h0, fieldPairing]
  have key := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := a * (d + d'))
    (fun t _ => ((hasDerivAt_runningW hε hg hw hR ha.ne' hf t).sub (hasDerivAt_runningW hε hg' hw' hR' ha.ne' hf t)).hasDerivWithinAt) (fun t ht => ?_)
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  · simpa [hz g R hg hw hR, hz g' R' hg' hw' hR'] using key
  · have ht1 : |t| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos ha]
    refine mul_le_mul_of_nonneg_left ((abs_sub_le _ (m t) _).trans (add_le_add (h t ht1) ?_)) ha.le
    rw [abs_sub_comm]
    exact h' t ht1

/-- **The bound of Theorem C** for one `ε`, from the bound (e.fix.rate) and the convergence of `W_R(f)` for the reference coupling. -/
theorem abs_runningW_sub_fixedW_le {c₁ Rstar C : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hRs : 0 < Rstar) (hL : ∀ g, 1 ≤ lateLength Rstar ε g) (hϖ : 0 < rateExp c₁ ε)
    (ha : 1 ≤ a)
    (H : ∀ g : ℝ≥0∞, 0 < g → CriticalObjectsWellDefined ε g ∧ ∀ R : ℝ, lateLength Rstar ε g ≤ R → ∀ h : Space → ℝ, IsC2Source h → ∀ q : Space → ℝ, IsLocalTest a 0 q →
      |runningWDeriv ε g (criticalMass ε g) R h ![q] - fixedWDeriv ε h ![q]| ≤ C * lateError c₁ Rstar ε g R * (1 + c2Amplitude h 0) ^ 80)
    (hlim : ∀ q : Space → ℝ, IsCc q → Tendsto (fun k : ℕ => runningW ε 1 (criticalMass ε 1) k q) atTop (𝓝 (fixedW ε q)))
    (hf : IsC2Test a f) (hg : 0 < g) (hR : lateLength Rstar ε g ≤ R) :
    |runningW ε g (criticalMass ε g) R f - fixedW ε f| ≤ a * (|C| * (1 + a) ^ 80) * lateError c₁ Rstar ε g R := by
  have hfc := IsC2Test.isC2c hf
  have hE (g : ℝ≥0∞) {R : ℝ} (hR : lateLength Rstar ε g ≤ R) : 0 ≤ lateError c₁ Rstar ε g R :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (div_nonneg ((zero_le_one.trans (hL g)).trans hR) (zero_le_one.trans (hL g))) _)
  have hd (g : ℝ≥0∞) (hg : 0 < g) {R : ℝ} (hR : lateLength Rstar ε g ≤ R) (t : ℝ) (ht : |t| ≤ 1) :
      |runningWDeriv ε g (criticalMass ε g) R (t • f) ![a⁻¹ • f] - fixedWDeriv ε (t • f) ![a⁻¹ • f]| ≤ |C| * (1 + a) ^ 80 * lateError c₁ Rstar ε g R := by
    obtain ⟨h1, h2⟩ := source_smul hf ha ht
    have h3 := BackPath.c2Amplitude_nonneg (t • f) (0 : Space)
    refine ((H g hg).2 R hR _ h1 _ (localTest hf ha)).trans ?_
    calc C * lateError c₁ Rstar ε g R * (1 + c2Amplitude (t • f) 0) ^ 80
        ≤ |C| * lateError c₁ Rstar ε g R * (1 + a) ^ 80 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (hE g hR)) (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
            (mul_nonneg (abs_nonneg C) (hE g hR))
      _ = _ := by ring
  have h4 := ((tendsto_lateError (g := 1) hRs hϖ).comp tendsto_natCast_atTop_atTop).const_mul (|C| * (1 + a) ^ 80)
  have h5 := (h4.const_add (|C| * (1 + a) ^ 80 * lateError c₁ Rstar ε g R)).const_mul a
  rw [mul_zero, add_zero] at h5
  refine (le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (hlim f ⟨hfc.1.continuous, hfc.2⟩)).abs h5 ?_).trans_eq (by ring)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (lateLength Rstar ε 1)] with k hk
  exact runningW_sub_le hε hg one_pos (H g hg).1 (H 1 one_pos).1 ((hL g).trans hR) ((hL 1).trans hk) (one_pos.trans_le ha) hfc
    (hd g hg hR) (hd 1 one_pos hk)

end Phi44Eps.Proofs.TheoremC
