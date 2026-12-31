module

public import Phi44Eps.Proofs.S10.Lipschitz.Along
import Phi44Eps.Proofs.Foundations.Convergence.Targets
import Phi44Eps.Proofs.Foundations.Convergence.Uniqueness
import Phi44Eps.Proofs.Foundations.LogLaplace.Derivative
import Phi44Eps.Proofs.S9.LogZ.Jet
import Phi44Eps.Proofs.S9.LogZ.Cumulants
import Phi44Eps.Proofs.S9.Transfer.Values
import Phi44Eps.Proofs.S9.TaylorSeries.Pairing
import Mathlib.Analysis.Calculus.Taylor

/-!
# Taylor expansion of the fixed-point functional

Paper lines 3360 and 3403. The limit of the one-dimensional
Laplace transforms gives a probability law with exponential moments. Its
logarithmic Laplace transform is smooth and its derivatives at zero are the
limiting cumulants.
-/

open Filter MeasureTheory Finset
open scoped ENNReal Topology ContDiff

namespace Phi44Eps.Proofs.FixedLipschitz

open GrowingSource

private theorem abs_pairing_le {u : Field} (hu : u.support.Finite) (φ : Field) :
    |fieldPairing u φ| ≤ (∑ x ∈ hu.toFinset, |u x|) * ∑ x ∈ hu.toFinset, |φ x| := by
  rw [LogZ.fieldPairing_eq_support hu, linearSum, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (single_le_sum (fun y _ => abs_nonneg (u y)) hx) (abs_nonneg _)

private theorem measurable_pairing {u : Field} (hu : u.support.Finite) :
    Measurable (fieldPairing u) := (LogZ.isLocal_fieldPairing hu).continuous.measurable

private theorem exp_pairing {μ : Measure Field} (hμ : HasExpMoments μ) {u : Field}
    (hu : u.support.Finite) (t : ℝ) :
    Integrable (fun φ => Real.exp (t * fieldPairing u φ)) μ := by
  have he : fieldPairing (t • u) = fun φ => t * fieldPairing u φ := by
    funext φ
    simp only [fieldPairing, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]
  refine ((isLocal_exp_linearSum hu.toFinset (t • u)).integrable hμ).congr
    (ae_of_all _ fun φ => congrArg Real.exp ?_)
  rw [← congrFun he φ]
  exact (LogZ.fieldPairing_eq_linearSum (s := hu.toFinset) (k := t • u)
    (fun x hx => by
      have h : u x = 0 := by simpa using hx
      simp only [Pi.smul_apply, smul_eq_mul, h, mul_zero]) φ).symm

private theorem expMoments_map {μ : Measure Field} (hμ : HasExpMoments μ) {u : Field}
    (hu : u.support.Finite) :
    HasExpMoments (μ.map fun φ (_ : Fin 1) => fieldPairing u φ) := by
  have hm : Measurable (fun φ (_ : Fin 1) => fieldPairing u φ) :=
    Measurable.of_eval fun _ => measurable_pairing hu
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hμ.1, fun s C => ?_⟩
  have hF : Continuous fun y : Fin 1 → ℝ => Real.exp (C * ∑ i ∈ s, |y i|) := by fun_prop
  rw [integrable_map_measure hF.aestronglyMeasurable hm.aemeasurable]
  let B := ∑ x ∈ hu.toFinset, |u x|
  refine (hμ.2 hu.toFinset (|C| * (s.card : ℝ) * B)).mono'
    (hF.measurable.comp hm).aestronglyMeasurable (ae_of_all _ fun φ => ?_)
  rw [Function.comp_apply, Real.norm_eq_abs, Real.abs_exp]
  simp only [sum_const, nsmul_eq_mul]
  apply Real.exp_le_exp.mpr
  calc C * (s.card * |fieldPairing u φ|) ≤ |C| * (s.card * |fieldPairing u φ|) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ _ := by
      simpa only [mul_assoc, B] using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_pairing_le hu φ) (Nat.cast_nonneg s.card)) (abs_nonneg C)

private theorem pairing_smul (ε R t : ℝ) (q : Space → ℝ) (φ : Field) :
    fieldPairing (unitSource ε R (t • q)) φ = t * fieldPairing (unitSource ε R q) φ := by
  have he : unitSource ε R (t • q) = t • unitSource ε R q := by
    funext x
    simp only [unitSource, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he]
  simp only [fieldPairing, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

private theorem cumulant_map {μ : Measure Field} {u : Field} (hu : u.support.Finite) (l : ℕ) :
    jointCumulant (μ.map fun φ (_ : Fin 1) => fieldPairing u φ)
        (fun (_ : Fin l) (y : Fin 1 → ℝ) => y 0) =
      logZDeriv μ (fun _ : Fin l => u) := by
  unfold logZDeriv jointCumulant
  congr 1
  funext π
  congr 1
  apply prod_congr rfl
  intro Q _
  have hF : Continuous fun y : Fin 1 → ℝ => ∏ _i ∈ Q, y 0 := by fun_prop
  rw [integral_map (Measurable.of_eval fun _ => measurable_pairing hu).aemeasurable
    hF.aestronglyMeasurable]

private theorem scalarTaylor {ν : Measure (Fin 1 → ℝ)} (hν : HasExpMoments ν)
    (hodd : ∀ l : ℕ, Odd l →
      jointCumulant ν (fun (_ : Fin l) (y : Fin 1 → ℝ) => y 0) = 0) :
    ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |Real.log (∫ y, Real.exp (t * y 0) ∂ν) -
        (t ^ 2 / 2 * jointCumulant ν (fun (_ : Fin 2) y => y 0) +
         t ^ 4 / 24 * jointCumulant ν (fun (_ : Fin 4) y => y 0))| ≤ M * t ^ 6 := by
  let f (t : ℝ) := Real.log (∫ y, Real.exp (t * y 0) ∂ν)
  let L : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
  let F : Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ y => y 0
  have instScalarTaylorProbability : IsProbabilityMeasure ν := hν.1
  obtain ⟨hcd, hd⟩ := jointCumulantDerivative _ ν (Fin 1) F
    (fun _ => (measurable_pi_apply 0).aemeasurable)
    (fun t => by simpa [F, Fin.sum_univ_one] using Convergence.integrable_exp_linear hν t)
  have he : f = logLaplace ν F ∘ L := by
    funext t
    simp [f, logLaplace, F, L]
  have hcd' : ContDiff ℝ ∞ f := he ▸ hcd.comp L.contDiff
  have hderiv (l : ℕ) (hl : 1 ≤ l) :
      iteratedDeriv l f 0 = jointCumulant ν (fun (_ : Fin l) y => y 0) := by
    rw [he, iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hcd 0 (by simp)]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
    have hL : (fun _ : Fin l => L 1) = fun _ => Pi.single (0 : Fin 1) (1 : ℝ) := by
      funext i j
      fin_cases j
      simp [L]
    rw [hL]
    simpa [F] using (hd l hl (fun _ => 0) 0).2
  have hf0 : f 0 = 0 := by simp [f]
  have hwithin (l : ℕ) : iteratedDerivWithin l f (Set.Icc 0 1) 0 = iteratedDeriv l f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hcd'.of_le (by simp)).contDiffAt (by simp)
  obtain ⟨M, hM⟩ := exists_taylor_mean_remainder_bound (f := f) (n := 5)
    (a := 0) (b := 1) zero_le_one (hcd'.of_le (by simp)).contDiffOn
  refine ⟨M, fun t ht => ?_⟩
  have h := hM t ht
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, hwithin, hf0,
    hderiv 1 (by decide), hderiv 2 (by decide), hderiv 3 (by decide),
    hderiv 4 (by decide), hderiv 5 (by decide), hodd 1 (by decide),
    hodd 3 (by decide), hodd 5 (by decide), sub_zero, smul_eq_mul] at h
  norm_num at h
  change |f t - _| ≤ _
  convert h using 1; ring_nf

private theorem tendsto_scalarCumulant {ν : Measure (Fin 1 → ℝ)}
    {μ : ℕ → Measure (Fin 1 → ℝ)}
    (h : ∀ F : (Fin 1 → ℝ) → ℝ, Continuous F → ExpBounded F →
      Integrable F ν ∧ (∀ᶠ k in atTop, Integrable F (μ k)) ∧
        Tendsto (fun k => ∫ y, F y ∂μ k) atTop (𝓝 (∫ y, F y ∂ν))) (l : ℕ) :
    Tendsto (fun k => jointCumulant (μ k) (fun (_ : Fin l) y => y 0)) atTop
      (𝓝 (jointCumulant ν (fun (_ : Fin l) y => y 0))) := by
  unfold jointCumulant
  refine tendsto_finsetSum _ fun π _ => (tendsto_finsetProd _ fun Q _ => ?_).const_mul _
  have hF := isLocal_prod Q (fun _ : Fin l => isLocal_apply (0 : Fin 1))
  exact (h _ hF.continuous hF.expBounded).2.2

private theorem taylor_of_limits {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5))
    (hcrit : CriticalObjectsWellDefined ε 1) (hg : IsFerroParam 1 (-criticalMass ε 1))
    (hW : ∀ q : Space → ℝ, IsCc q →
       Tendsto (fun k : ℕ => runningW ε 1 (criticalMass ε 1) ((k : ℝ) + 1) q) atTop (𝓝 (fixedW ε q)))
    (hC : ∀ n : ℕ, 1 ≤ n → ∀ q : Fin (2 * n) → Space → ℝ, (∀ i, IsCc (q i)) →
      Tendsto (fun R : ℝ => runningWDeriv ε 1 (criticalMass ε 1) R 0 q) atTop (𝓝 (fixedWDeriv ε 0 q)))
    (q : Space → ℝ) (hq : IsCc q) :
    ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |fixedW ε (t • q) - (t ^ 2 / 2 * fixedWDeriv ε 0 (fun _ : Fin (2 * 1) => q) +
        t ^ 4 / 24 * fixedWDeriv ε 0 (fun _ : Fin (2 * 2) => q))| ≤ M * t ^ 6 := by
  let R (k : ℕ) : ℝ := k + 1
  let ρ (k : ℕ) := cutLaw ε 1 (criticalMass ε 1) (R k) 0
  let u (k : ℕ) := unitSource ε (R k) q
  let μ (k : ℕ) := (ρ k).map fun φ (_ : Fin 1) => fieldPairing (u k) φ
  have hR (k : ℕ) : 0 < R k := by dsimp [R]; positivity
  have hN : Tendsto R atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hu (k : ℕ) : (u k).support.Finite := Transfer.finite_unitSource (hR k) hq.2
  have hρ (k : ℕ) : LatticeLawExists ε 1 (criticalMass ε 1) (cutKernel ε (R k)) 0 ∧ HasExpMoments (ρ k) :=
    LogZ.cutLaw_exists hε hg (hR k) (hcrit.cutSusceptibility_lt_top _ (hR k))
      (h := 0) ⟨0, by simp [HasGrowth]⟩
  have hμ (k : ℕ) : HasExpMoments (μ k) := expMoments_map (hρ k).2 (hu k)
  have he (k : ℕ) (t : ℝ) :
      ∫ y, Real.exp (t * y 0) ∂μ k =
        Real.exp (runningW ε 1 (criticalMass ε 1) (R k) (t • q)) := by
    have hm : Measurable (fun φ (_ : Fin 1) => fieldPairing (u k) φ) :=
      Measurable.of_eval fun _ => measurable_pairing (hu k)
    have hc : Continuous fun y : Fin 1 → ℝ => Real.exp (t * y 0) := by fun_prop
    rw [show μ k = (ρ k).map (fun φ (_ : Fin 1) => fieldPairing (u k) φ) from rfl, integral_map hm.aemeasurable hc.aestronglyMeasurable, runningW]
    have hP := (hρ k).2.1
    have hI := exp_pairing (hρ k).2 (hu k) t
    simp_rw [pairing_smul]
    exact (Real.exp_log (integral_exp_pos hI)).symm
  have hL (t : ℝ) : Tendsto (fun k => ∫ y, Real.exp (t * y 0) ∂μ k) atTop
      (𝓝 (Real.exp (fixedW ε (t • q)))) :=
    ((Real.continuous_exp.tendsto _).comp
      (hW (t • q) ⟨hq.1.const_smul t, hq.2.smul_left⟩)).congr fun k => (he k t).symm
  obtain ⟨ν, hν, hlim, _⟩ := convergenceFromLaplace (Fin 1) ℕ atTop μ
    (Eventually.of_forall hμ) (fun t => ⟨_, by simpa only [Fin.sum_univ_one] using hL (t 0)⟩)
  have hWν (t : ℝ) : fixedW ε (t • q) = Real.log (∫ y, Real.exp (t * y 0) ∂ν) := by
    have hc := isLocal_exp_linearSum (univ : Finset (Fin 1)) (fun _ => t)
    have hh := (hlim _ hc.continuous hc.expBounded).2.2
    have h := tendsto_nhds_unique (hL t) (by simpa only [linearSum, Fin.sum_univ_one] using hh)
    rw [← h, Real.log_exp]
  have hK (l : ℕ) := tendsto_scalarCumulant hlim l
  have hodd (l : ℕ) (hl : Odd l) :
      jointCumulant ν (fun (_ : Fin l) y => y 0) = 0 := by
    have hz (k : ℕ) : jointCumulant (μ k) (fun (_ : Fin l) y => y 0) = 0 := by
      rw [show μ k = (ρ k).map (fun φ (_ : Fin 1) => fieldPairing (u k) φ) from rfl, cumulant_map (hu k)]
      exact TaylorSeries.logZDeriv_eq_zero_of_odd (s := (hu k).toFinset) one_pos (hρ k).1
        (fun _ x hx => by simpa using hx) (by simpa using hl)
    exact tendsto_nhds_unique (hK l) (tendsto_const_nhds.congr fun k => (hz k).symm)
  have heven (n : ℕ) (hn : 1 ≤ n) :
      jointCumulant ν (fun (_ : Fin (2 * n)) y => y 0) =
        fixedWDeriv ε 0 (fun _ : Fin (2 * n) => q) := by
    have h := (hC n hn (fun _ => q) (fun _ => hq)).comp hN
    have hEq (k : ℕ) : runningWDeriv ε 1 (criticalMass ε 1) (R k) 0
        (fun _ : Fin (2 * n) => q) = jointCumulant (μ k) (fun (_ : Fin (2 * n)) y => y 0) := by
      rw [show μ k = (ρ k).map (fun φ (_ : Fin 1) => fieldPairing (u k) φ) from rfl, cumulant_map (hu k), runningWDeriv]
      have h0 : unitSource ε (R k) 0 = 0 := by ext x; simp [unitSource]
      rw [h0]
    exact tendsto_nhds_unique (hK (2 * n)) (h.congr hEq)
  obtain ⟨M, hM⟩ := scalarTaylor hν hodd
  exact ⟨M, fun t ht => by rw [hWν, ← heven 1 (by decide), ← heven 2 (by decide)]; exact hM t ht⟩

end Phi44Eps.Proofs.FixedLipschitz

namespace Phi44Eps.Proofs

public theorem fixedPointTaylor_of (h1 : FixedPointUniqueness.partFunctional.Stmt)
    (_h2 : FixedPointUniqueness.partShapes.Stmt) (_h3 : FixedPointUniqueness.partDerivatives.Stmt)
    (h4 : FixedPointCumulants.Stmt) : FixedPointTaylor.Stmt := by
  obtain ⟨ε₁, hε₁, H⟩ := FixedLipschitz.exists_along h1
  obtain ⟨ε₂, hε₂, H₂⟩ := h4
  refine ⟨min (1 / 5) (min ε₁ ε₂), by positivity, fun ε hε hlt q hq => ?_⟩
  have hl := hlt.trans_le (min_le_right _ _)
  have hc := H ε hε (hl.trans_le (min_le_left _ _)) 1 one_pos
  have hN : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact FixedLipschitz.taylor_of_limits ⟨hε.le, (hlt.trans_le (min_le_left _ _)).le⟩ hc.1 hc.2.1
    (hc.2.2 _ hN).2.1 (fun n hn r hr => (H₂ ε hε (hl.trans_le (min_le_right _ _)) n hn r hr).1 1 one_pos)
    q ⟨hq.1.continuous, hq.2⟩

end Phi44Eps.Proofs
