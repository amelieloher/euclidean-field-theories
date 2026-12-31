module

public import Phi44Eps.Proofs.S9.Transfer.System
import Phi44Eps.Proofs.S9.BackwardPath.System
import Phi44Eps.Proofs.S9.Transfer.JointMeasurable

/-!
# The drift and the response along a random path are random variables

If the length and the values of the path are measurable functions of a parameter, so are the drift and the response (`measurable_drift`, `measurable_response`).
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed

/-- A series of measurable functions is measurable, also where it does not converge. -/
theorem measurable_tsum_real {S ι : Type} [Countable ι] [MeasurableSpace S] {f : ι → S → ℝ} (h1 : ∀ i, Measurable (f i)) : Measurable fun s => ∑' i, f i s := by
  classical
  have hE : MeasurableSet {s | ∑' i, ENNReal.ofReal |f i s| ≠ ⊤} := (Measurable.tsum fun i => (continuous_abs.measurable.comp (h1 i)).ennreal_ofReal) (measurableSet_singleton ⊤).compl
  have hs (s : S) : ∑' i, ENNReal.ofReal |f i s| ≠ ⊤ ↔ Summable fun i => f i s := by
    refine ⟨BackPath.summable_of_ofReal, fun h => ?_⟩
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) h.abs]
    exact ENNReal.ofReal_ne_top
  have e : (fun s => ∑' i, f i s) = fun s => ∑' i, if s ∈ {s | ∑' i, ENNReal.ofReal |f i s| ≠ ⊤} then f i s else 0 := by
    funext s
    by_cases h : s ∈ {s | ∑' i, ENNReal.ofReal |f i s| ≠ ⊤}
    · simp only [h, ite_true]
    · simp only [h, ite_false, tsum_zero]
      exact tsum_eq_zero_of_not_summable fun h' => h ((hs s).2 h')
  rw [e]
  refine measurable_tsum' (fun i => Measurable.ite hE (h1 i) measurable_const) fun s => ?_
  by_cases h : s ∈ {s | ∑' i, ENNReal.ofReal |f i s| ≠ ⊤}
  · simp only [h, ite_true]
    exact (hs s).1 h
  · simp only [h, ite_false]
    exact summable_zero

variable {X I : Type} [Fintype I] {B : BackwardSystem X} {a b : ℝ} {D : LawData X I}

section
variable (H : IsLawSystem B a b D) {S : Type} [MeasurableSpace S] {u : S → ℝ} (hu : Measurable u) (hu' : ∀ s, u s ∈ Set.Icc a b) {f : S → X → ℝ} (hf : ∀ x, Measurable fun s => f s x) (hg : ∀ s, Grows (posWeight B) (f s))
include H hu hu' hf hg

/-- The values of the derivatives of `log Z` along a random path. -/
theorem IsLawSystem.measurable_value (i : I) {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Site) : Measurable fun s => logZJet D.ε (D.g i) (D.lam i) (D.ν i * u s) n (PathPosed.lawSource D.ρ D.κ i (f s)) (deltas x) := by
  obtain ⟨ψ, hψ⟩ := exists_cutoffProfile
  have hT := tame_logZ H.eps (H.law i) (H.factor_pos i) (H.one_le i) (n + 1) (4 * (n + 1))
  have hc := control_logZ H.eps (H.law i) (H.factor_pos i) (H.one_le i) hψ hn 0
  exact Transfer.measurable_value hT (isCutSeq hψ) hc.tendsto hn le_rfl le_rfl hu hu' (fun y => (hf _).const_mul _) (fun s => H.isSource i (hg s)) x

omit hf hg in
private theorem IsLawSystem.measurable_coeff (x : X) (j : I × Site) : Measurable fun s => D.q (u s) x j := by
  have h1 := (continuousOn_iff_continuous_domRestrict.1 (H.coeff_cont x j)).measurable
  exact h1.comp (hu.subtype_mk (h := hu'))

theorem IsLawSystem.measurable_drift (x : X) : Measurable fun s => B.drift (u s) (f s) x := by
  simp only [H.drift, sumDrift, LawData.mean_eq]
  exact Finset.measurable_fun_sum _ fun i _ => measurable_tsum_real fun z => (H.measurable_coeff hu hu' x _).mul ((H.measurable_value hu hu' hf hg i le_rfl _).const_mul _)

theorem IsLawSystem.measurable_response {v : S → X → ℝ} (hv : ∀ x, Measurable fun s => v s x) (x : X) : Measurable fun s => B.response (u s) (f s) (v s) x := by
  simp only [H.response, sumResponse, H.cov_eq _ (hu' _) (H.isSource _ (hg _))]
  exact Finset.measurable_fun_sum _ fun i _ => measurable_tsum_real fun p => (H.measurable_coeff hu hu' x _).mul (((H.measurable_value hu hu' hf hg i one_le_two _).const_mul _).mul ((hv _).const_mul _))

end

end Phi44Eps.Proofs.Transfer
