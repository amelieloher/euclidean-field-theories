module

public import Phi44.Defs.S8a.Coords
public import Phi44.Defs.P1.LatticeOps
public import Phi44.Proofs.S9.Flow.PeriodicScore
public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7.ReferenceAlias
public import Mathlib.Topology.UniformSpace.UniformConvergence
import all Phi44.Proofs.S7.RefZ4Limit.Geometry
import Phi44.Proofs.S9.Flow.GaussianLimit
import Phi44.Proofs.S9.Flow.DerivativeLimits
import Phi44.Proofs.S9.Flow.DerivativeOrder
import Phi44.Proofs.S9.Flow.KernelSums
import Phi44.Proofs.S9.Flow.PrecisionLimit
import Phi44.Proofs.S9.Flow.MassDerivativeLimit

/-!
# Limits of the quantities in the fitting equations

Along any convergent trial stiffness sequence, the averaged Hessian
and fourth derivative have convergent totals and the relevant
matrices have convergent second moments. The reference totals give
the nonzero limiting denominators of Definition 8.1.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped Matrix NNReal Topology

namespace Phi44.Proofs

private theorem bounded_avg {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {F : X → ℝ} (hF : Continuous F)
    {C : ℝ} (hC : ∀ x, |F x| ≤ C) : |∫ x, F x ∂μ| ≤ C := by
  have hi := (integrable_const C : Integrable (fun _ : X => C) μ)
  have hFi := hi.mono' hF.aestronglyMeasurable (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hC x))
  exact abs_integral_le_integral_abs.trans (by
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using integral_mono hFi.abs hi hC)

variable [MeasurableSpace (lp (fun _ : Site => ℝ) 1)] [BorelSpace (lp (fun _ : Site => ℝ) 1)]

/-- The fitted function and quartic numerator converge along any trial
sequence at which the stiffness converges. -/
public theorem criticalFlow_trialLimits {b : ℕ} [NeZero b] (m : ℕ) (hb : 3 ≤ b) (ho : Odd b)
    (hRef : GaussianReference.Stmt) (hAlias : GaussianReference.alias.Stmt)
    (hTotals : ReferenceTotals.partRef.Stmt)
    {N : ℕ → ℕ} [∀ n, NeZero (N n)] (hN : Tendsto N atTop atTop) (hEven : ∀ n, Even (N n))
    {ν t : ℕ → ℝ} {ν₀ : ℝ} (hν : ∀ n, ν n ∈ Icc (1 / 2 : ℝ) 2)
    (ht : ∀ n, t n ∈ Ioc (0 : ℝ) 1) (hνlim : Tendsto ν atTop (𝓝 ν₀))
    (htlim : Tendsto t atTop (𝓝 0)) (hMass : ∀ n, 1 ≤ t n * (N n : ℝ) ^ 2)
    (hZero : Tendsto (fun n => ((N n : ℝ) ^ 4 * t n)⁻¹) atTop (𝓝 0))
    {α a r r₄ C : ℝ} (ha : 0 < a) (haα : a < α) (hr : 0 < r) (hr₄ : 0 < r₄) (hC : 0 ≤ C)
    (hDecay : ∀ n x y, |(refCov b m (N n) (ν n) (t n))⁻¹ x y| ≤
      C * Real.exp (-α * torusDist x y))
    (H : ∀ n, TorusField (N n) → ℝ) (hH : ∀ n, ContDiff ℝ 4 (H n))
    (h₂ : ∀ n z x y, |hessian (H n) z x y| ≤ C * Real.exp (-r * torusDist x y))
    (h₃ : ∀ n i j, ∃ C, ∀ z, |derivEntry 3 (H n) z ![i, j, 0]| ≤ C)
    (h₄ : ∀ n z xs, |derivEntry 4 (H n) z xs| ≤ C * env r₄ 1 xs)
    {K : ℝ≥0}
    (hS : ∀ n, LipschitzWith K (fun x : (lp (fun _ : Site => ℝ) 1) => sitePartial 0 (H n)
      (fun j => x (torusLift j) / Real.exp (-a * siteNorm (torusLift j)))))
    (hS₀ : ∀ n, sitePartial 0 (H n) 0 = 0)
    {s : (lp (fun _ : Site => ℝ) 1) → ℝ} (hs : Continuous s)
    (hSlim : ∀ T : Set (lp (fun _ : Site => ℝ) 1), IsCompact T → TendstoUniformlyOn
      (fun n (x : (lp (fun _ : Site => ℝ) 1)) => sitePartial 0 (H n)
        (fun j => x (torusLift j) / Real.exp (-a * siteNorm (torusLift j)))) s atTop T) :
    (∃ l : ℝ, Tendsto (fun n => coordPsi b m (N n) (t n) (H n) (ν n)) atTop (𝓝 l)) ∧
    (∃ l : ℝ, Tendsto (fun n => tensorTotal (refAvgDeriv b m (N n) (ν n) (t n) 4 (H n)))
      atTop (𝓝 l)) ∧
    Tendsto (fun n => tensorTotal (quarticProfile b m (N n) (ν n) (t n))) atTop (𝓝 1) := by
  obtain ⟨μ, ξ, B, hμ, hMap, hB⟩ :=
    criticalFlow_referenceLaw_limit hb ho hRef hAlias m hN hEven hν ht hνlim htlim hMass hZero ha
  have href := hRef
  obtain ⟨c, hc, D, hD, hR⟩ := href
  have hR' (n : ℕ) := (hR b hb ho).1 (N n) (hEven n) m (ν n) (hν n) (t n) (ht n)
  have hPD (n : ℕ) := (hR' n).1
  have hp := criticalFlow_precisionEntries_limit hb ho m hAlias hRef hN hEven hν ht hνlim htlim
  have hder := criticalFlow_derivativeEntries_limit m hN hPD ha haα hC hDecay hp hμ hMap hB H hH
    (fun n i => ⟨_, fun z => h₂ n z i 0⟩) h₃ (fun n i j k => ⟨_, fun z => h₄ n z _⟩)
    hS hS₀ hs hSlim
  let A (n : ℕ) := refAvgHessian b m (N n) (ν n) (t n) (H n)
  let P (n : ℕ) := (refCov b m (N n) (ν n) (t n))⁻¹
  let J (n : ℕ) := refInvDerivT b m (N n) (ν n) (t n)
  have hAB (n : ℕ) (y : TorusSite (N n)) : |A n 0 y| ≤ C * Real.exp (-r * torusDist y 0) := by
    change |∫ z, hessian (H n) z 0 y ∂refLaw b m (N n) (ν n) (t n)| ≤ _
    have : IsProbabilityMeasure (refLaw b m (N n) (ν n) (t n)) := by unfold refLaw; infer_instance
    rw [torusDist_comm y 0]
    apply bounded_avg _ (fun z => h₂ n z 0 y)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => TorusField (N n)) ℝ
      (fun i => Pi.single (![0, y] i) 1)).continuous.comp
      ((hH n).continuous_iteratedFDeriv (by norm_num))
  obtain ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩ := criticalFlow_matrixTotals_limit hN hr hC A hAB (fun y => by
    obtain ⟨l, hl⟩ := (hder y 0 0).1
    refine ⟨l, hl.congr fun n => ?_⟩
    change (∫ z, hessian (H n) z (refZ4Reduce (N n) y) 0 ∂refLaw b m (N n) (ν n) (t n)) = _
    simp only [A, refAvgHessian, Matrix.of_apply,
      criticalFlow_hessian_symm ((hH n).of_le (by norm_num)) _ (refZ4Reduce (N n) y) 0])
  have hp₀ (y : Site) := hp (0 : Site) y
  have hj₀ := criticalFlow_massDerivativeEntries_limit hb ho hRef m hN hEven hν hνlim ht htlim
  have hred (n : ℕ) : refZ4Reduce (N n) 0 = 0 := by
    funext j
    exact Int.cast_zero
  obtain ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩ := criticalFlow_matrixTotals_limit hN (ha.trans haα) hC P
    (fun n y => by simpa only [torusDist_comm y 0] using hDecay n 0 y) (fun y => by
      simpa only [hred] using hp₀ y)
  have hJB (n : ℕ) (y : TorusSite (N n)) : |J n 0 y| ≤ D * Real.exp (-c * torusDist y 0) := by
    have hh := (hR' n).2.2.2.2.2.1 0 y
    rw [torusDist_comm y 0]
    have hm : |J n 0 y| ≤ |P n 0 y| +
        |deriv (fun v => (refCov b m (N n) v (t n))⁻¹ 0 y) (ν n)| + |J n 0 y| :=
      le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))
    exact hm.trans hh
  obtain ⟨_, ⟨j₂, hj₂⟩⟩ := criticalFlow_matrixTotals_limit hN hc hD.le J hJB (fun y => by
    simpa only [hred] using hj₀ 0 y)
  obtain ⟨_, _, _, _, hT⟩ := hTotals
  have hT' (n : ℕ) := hT b hb ho (N n) (hEven n) m (ν n) (hν n) (t n) (ht n) (hMass n)
  have hS₀ : Tendsto (fun n => (1 + t n * tau b m)⁻¹) atTop (𝓝 1) := by
    have hh := (htlim.mul_const (tau b m)).const_add 1
    simpa only [zero_mul, add_zero, inv_one] using hh.inv₀ (by norm_num)
  have hj₁ : Tendsto (fun n => matrixTotal (J n)) atTop (𝓝 1) := by
    simpa only [one_pow] using (hS₀.pow 2).congr fun n => (hT' n).2.2.2.2.1.symm
  have hProfile : Tendsto (fun n => tensorTotal (quarticProfile b m (N n) (ν n) (t n))) atTop (𝓝 1) := by
    simpa only [one_pow] using (hS₀.pow 4).congr fun n => (hT' n).2.2.2.2.2.2.1.symm
  refine ⟨⟨a₂ - p₂ - (a₁ - p₁) * j₂ / 1, ?_⟩, ?_, hProfile⟩
  · have hh := (ha₂.sub hp₂).sub (((ha₁.sub hp₁).mul hj₂).div hj₁ one_ne_zero)
    refine hh.congr fun n => ?_
    simp only [coordPsi, shapeDefect, coordB, A, P, J, secondMoment, matrixTotal, Matrix.sub_apply,
      Pi.div_apply, mul_sub, Finset.sum_sub_distrib]
  · apply criticalFlow_tensorTotal_limit hN hr₄ hC
    · intro n y
      change |∫ z, derivEntry 4 (H n) z (Fin.cons 0 y) ∂refLaw b m (N n) (ν n) (t n)| ≤ _
      have : IsProbabilityMeasure (refLaw b m (N n) (ν n) (t n)) := by unfold refLaw; infer_instance
      apply bounded_avg _ (fun z => h₄ n z _)
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 => TorusField (N n)) ℝ
        (fun i => Pi.single ((Fin.cons (0 : TorusSite (N n)) y : Fin 4 → TorusSite (N n)) i) 1)).continuous.comp
        ((hH n).continuous_iteratedFDeriv (by norm_num))
    · intro y
      obtain ⟨l, hl⟩ := (hder (y 0) (y 1) (y 2)).2
      refine ⟨l, hl.congr fun n => ?_⟩
      rw [show Fin.cons 0 (fun i => refZ4Reduce (N n) (y i)) =
          ![0, refZ4Reduce (N n) (y 0), refZ4Reduce (N n) (y 1), refZ4Reduce (N n) (y 2)] by
        ext i; fin_cases i <;> rfl]
      unfold refAvgDeriv
      exact integral_congr_ae (ae_of_all _ fun z => (criticalFlow_fourth_rotate (hH n) z
        (refZ4Reduce (N n) (y 0)) (refZ4Reduce (N n) (y 1)) (refZ4Reduce (N n) (y 2)) 0).symm)

end Phi44.Proofs
