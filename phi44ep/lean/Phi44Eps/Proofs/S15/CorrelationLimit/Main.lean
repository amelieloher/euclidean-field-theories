module

public import Phi44Eps.Statements.S15.ResponseStatements
import Phi44Eps.Proofs.S15.CorrelationLimit.PathLaw
import Phi44Eps.Proofs.S15.CorrelationLimit.Summation
import Phi44Eps.Proofs.S15.Dynamics.Main
import Phi44Eps.Proofs.S15.Langevin.TorusLaw
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The response kernel of the critical dynamics

The targets are `responseKernelCritical` and `responseKernelLimit`, Lemma 15.7 for the critical dynamics on `ℤ³` and its critical limit (`paper/phi44eps.tex`, lines 5719–5777). By Proposition 15.6 the covariances of the
stationary dynamics on tori converge in the critical limit to those of the critical dynamics (`exists_corrLimit`), so `IsCorrLimit` applies. The paper identifies the limit of the response kernels through e.vol.parts and a limit
of the spectral measures. Here the time derivatives themselves converge.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps.Proofs

namespace CorrelationLimit

/-- The covariances on tori, one function for each mass and side, converge in the critical limit to that of the critical dynamics. -/
private theorem exists_corrLimit {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) {g : ℝ≥0∞} (hg : 0 < g) (hg' : g < ⊤) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Site → ℝ≥0 → Ω → ℝ} {φ : ℝ≥0 → Ω → Field} (hφ : IsCriticalDynamics ε g W φ P) :
    (∀ (t : ℝ≥0) (x y : Site), Integrable (fun ω => φ 0 ω x * φ t ω y) P) ∧
    ∃ C : ∀ q : ℝ × ℕ+, TorusSite q.2 → TorusSite q.2 → ℝ → ℝ, IsCorrLimit ε g (criticalMass ε g) C (timeCorr φ P) (criticalLimit ε g) ∧
      ∀ (q : ℝ × ℕ+) (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (W' : TorusSite q.2 → ℝ≥0 → Ω' → ℝ) (φ' : ℝ≥0 → Ω' → TorusField q.2),
        IsTorusDynamics ε g q.1 q.2 W' φ' P' → timeCorr φ' P' = C q := by
  obtain ⟨-, Q, hQ⟩ := criticalDynamicsConstructionSolution ε hε g hg hg'
  have hlaw := (hQ.law Ω P W (φ 0) hφ.data φ ae_eq_rfl hφ.solution).2.2
  choose Qtor hQtor using fun (lam : ℝ) (n : ℕ+) => (torusDynamicsLawUnique ε hε g hg hg' lam n).1
  have hT (lam : ℝ) (n : ℕ+) : IsTorusDynamicsLaw ε g lam n (Qtor lam n) := (hQtor lam n _).2 rfl
  have hlim := (criticalDynamicsConstructionLimit ε hε g hg hg' Q Qtor hQ hT).2
  refine ⟨fun t x y => integrable_of_hasPathCorr hlaw (hlim _ _ (summable_single x) (summable_single y) t).1, ?_⟩
  choose Ωt mΩt Pt Wt φt hPt hφt hlawt using fun q : ℝ × ℕ+ => hT q.1 q.2
  refine ⟨fun q => timeCorr (φt q) (Pt q), ⟨fun q => isTorusCorr_timeCorr hε hg hg' (hφt q), ?_, ?_, fun x y t _ => ?_⟩, fun q Ω' _ P' _ W' φ' h' => timeCorr_unique hg hg' (hφt q) h'⟩
  · exact (tendsto_fst.mono_left curry_le_prod).mono_right nhdsWithin_le_nhds
  · exact tendsto_snd.mono_left curry_le_prod
  · have h := (hlim _ _ (summable_single x) (summable_single y) t.toNNReal).2.2
    rw [pathCorr_single hlaw] at h
    exact h.congr fun q => pathCorr_single (hlawt q) x y t

end CorrelationLimit

open CorrelationLimit

/-- **The response kernel of the critical dynamics** (`Phi44Eps.ResponseKernel.partCritical.Stmt`; paper, Lemma 15.7, line 5719). -/
theorem responseKernelCritical : Phi44Eps.ResponseKernel.partCritical.Stmt := by
  intro ε hε g hg hg' Ω _ P _ W φ hφ κ hκ
  obtain ⟨hint, C, h, -⟩ := exists_corrLimit hε hg hg' hφ
  have hI (x y : Site) : IntegrableOn (fun t => Real.exp (-κ * t) * -deriv (timeCorr φ P x y) t) (Set.Ioi 0) := IsCorrLimit.integrableOn_of_le hκ fun t ht => h.le_one x y ht
  have hnonneg (x y : Site) : 0 ≤ responseKernel φ P κ x y := setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (Real.exp_pos _).le (h.nonneg x y ht)
  -- `timeCorr` is constant for negative times
  have hext {x y x' y' : Site} (H : ∀ t, 0 ≤ t → timeCorr φ P x y t = timeCorr φ P x' y' t) : timeCorr φ P x y = timeCorr φ P x' y' := funext fun t => by
    have h1 := H t.toNNReal t.toNNReal.2
    simpa only [timeCorr, Real.toNNReal_coe] using h1
  have hle (S : Finset Site) : ∑ y ∈ S, responseKernel φ P κ 0 y ≤ 1 / κ := by
    have h1 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-κ * t) = 1 / κ := by
      rw [integral_exp_mul_Ioi (neg_lt_zero.2 hκ)]
      simp [neg_div_neg_eq]
    simp only [responseKernel]
    rw [← integral_finsetSum _ fun y _ => hI 0 y, ← h1]
    refine setIntegral_mono_on (integrable_finsetSum _ fun y _ => hI 0 y) (exp_neg_integrableOn_Ioi 0 hκ) measurableSet_Ioi fun t ht => ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (h.sum_le 0 ht S)
  have hs : Summable (responseKernel φ P κ 0) := summable_of_sum_le (hnonneg 0) hle
  refine ⟨⟨hint, fun x y t ht => (h.deriv x y ht).1, hI⟩, ⟨hnonneg, fun x y z => ?_, fun x y => ?_, hs, ?_, hs.tsum_le_of_sum_le hle⟩⟩
  · rw [responseKernel, hext fun t ht => h.translation x y z ht, responseKernel]
  · rw [responseKernel, hext fun t ht => h.symm x y ht, responseKernel]
  · refine hs.tsum_pos (hnonneg 0) 0 ?_
    have hpos {t : ℝ} (ht : 0 < t) : 0 < Real.exp (-κ * t) * -deriv (timeCorr φ P (0 : Site) 0) t := mul_pos (Real.exp_pos _) (h.pos ht hε.1.le)
    refine (setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => (hpos ht).le)) (hI 0 0)).2 ?_
    have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support fun t => Real.exp (-κ * t) * -deriv (timeCorr φ P (0 : Site) 0) t := fun t ht => (hpos ht).ne'
    rw [Set.inter_eq_right.2 hsub, Real.volume_Ioi]
    exact ENNReal.zero_lt_top

/-- **The response kernels on tori converge in the critical limit** (`Phi44Eps.ResponseKernel.partLimit.Stmt`; paper, Lemma 15.7, line 5727). -/
theorem responseKernelLimit : Phi44Eps.ResponseKernel.partLimit.Stmt := by
  intro ε hε g hg hg' Ω _ P _ W φ hφ κ hκ η hη
  obtain ⟨-, C, h, hC⟩ := exists_corrLimit hε hg hg' hφ
  refine ((h.tendsto_response hε.1.le hκ).eventually_le_const hη).mono fun q hq Ω' _ P' _ W' φ' h' => ?_
  simp only [responseKernel, hC q Ω' P' W' φ' h']
  exact hq

end Phi44Eps.Proofs
