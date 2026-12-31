module

public import Phi44Eps.Statements.S9.BackwardPath
import Phi44Eps.Proofs.S9.BackwardPath.WeightedSup
import Phi44Eps.Proofs.S9.BackwardPath.Extension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The amplitude of a random `C²` function is a random variable

If `F_ω` is almost surely a `C²` function with a finite amplitude, and `F_ω(z)` is a random variable for every `z`, then after a change on a null set `F_ω` has these properties for all `ω`, and the amplitude `[F_ω]_b` of
(e.src.c2amp) is a random variable, since it is a supremum over a countable dense set (`exists_version`). It is used for the moments in the paper's Lemma 9.11 (`paper/phi44eps.tex`, line 3212).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.BackPath

private theorem bddAbove_quot {f : Space → ℝ} (hf : IsC2Source f) (b : Space) {k : ℕ} (hk : k ≤ 2) (i : Fin k → Fin 3) : BddAbove (range fun z : Space => |coordDeriv i f z| / (1 + ‖z - b‖)) := by
  refine ⟨9 * c2Amplitude f b, ?_⟩
  rintro _ ⟨z, rfl⟩
  dsimp only
  rw [div_le_iff₀ (by positivity), mul_assoc]
  exact (abs_coordDeriv_le i f z).trans (jet_le_c2Amplitude hf b hk z)

/-- The supremum over a dense sequence. -/
private theorem iSup_eq_dense {f : Space → ℝ} (hf : IsC2Source f) (b : Space) {k : ℕ} (hk : k ≤ 2) (i : Fin k → Fin 3) :
    ⨆ z : Space, |coordDeriv i f z| / (1 + ‖z - b‖) = ⨆ j : ℕ, |coordDeriv i f (TopologicalSpace.denseSeq Space j)| / (1 + ‖TopologicalSpace.denseSeq Space j - b‖) := by
  have hb := bddAbove_quot hf b hk i
  have hb' : BddAbove (range fun j : ℕ => |coordDeriv i f (TopologicalSpace.denseSeq Space j)| / (1 + ‖TopologicalSpace.denseSeq Space j - b‖)) :=
    hb.mono (by rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩)
  have hc : Continuous fun z => |coordDeriv i f z| / (1 + ‖z - b‖) := by
    have h1 : Continuous fun z => coordDeriv i f z :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Space) ℝ fun j => EuclideanSpace.single (i j) (1 : ℝ)).continuous.comp (hf.1.continuous_iteratedFDeriv (by exact_mod_cast hk))
    exact h1.abs.div (by fun_prop) fun z => by positivity
  refine le_antisymm (ciSup_le fun z => ?_) (ciSup_le fun j => le_ciSup hb _)
  exact (TopologicalSpace.denseRange_denseSeq Space).induction_on (p := fun z => |coordDeriv i f z| / (1 + ‖z - b‖) ≤ _) z (isClosed_le hc continuous_const) fun j => le_ciSup hb' j

/-- **A version with measurable amplitudes.** -/
theorem exists_version {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → Space → ℝ} (hF : ∀ᵐ ω ∂P, IsC2Source (F ω)) (hm : ∀ z, AEMeasurable (fun ω => F ω z) P) :
    ∃ F' : Ω → Space → ℝ, (∀ ω, IsC2Source (F' ω)) ∧ (∀ᵐ ω ∂P, F' ω = F ω) ∧ ∀ b, Measurable fun ω => c2Amplitude (F' ω) b := by
  classical
  let d := TopologicalSpace.denseSeq Space
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq Space
  obtain ⟨S, hS, hSm, hSF⟩ := (hF.and (ae_all_iff.2 fun j => (hm (d j)).ae_eq_mk)).exists_measurable_mem
  let F' : Ω → Space → ℝ := fun ω => if ω ∈ S then F ω else 0
  have h0 : IsC2Source (0 : Space → ℝ) := ⟨contDiff_const, 0, fun k _ i z => by
    have h := abs_coordDeriv_le i (fun _ : Space => (0 : ℝ)) z
    rw [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero] at h
    rw [zero_mul]
    exact h⟩
  have h1 (ω : Ω) : IsC2Source (F' ω) := by
    by_cases h : ω ∈ S
    · simpa only [F', h, ite_true] using (hSF ω h).1
    · simpa only [F', h, ite_false] using h0
  have hdm (j : ℕ) : Measurable fun ω => F' ω (d j) := by
    have e : (fun ω => F' ω (d j)) = S.indicator ((hm (d j)).mk _) := by
      funext ω
      by_cases h : ω ∈ S
      · simp only [F', h, ite_true, indicator_of_mem h, ← (hSF ω h).2 j]
      · simp only [F', h, ite_false, indicator_of_notMem h, Pi.zero_apply]
    rw [e]
    exact (hm (d j)).measurable_mk.indicator hSm
  have hm' (z : Space) : Measurable fun ω => F' ω z := by
    have h2 (n : ℕ) : ∃ j, dist z (d j) < 1 / ((n : ℝ) + 1) := hd.exists_dist_lt z (by positivity)
    choose j hj using h2
    have h3 : Tendsto (fun n => d (j n)) atTop (𝓝 z) := by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
      rw [dist_comm]
      exact (hj n).le
    exact measurable_of_tendsto_metrizable (fun n => hdm (j n)) (tendsto_pi_nhds.2 fun ω => ((h1 ω).1.continuous.tendsto z).comp h3)
  refine ⟨F', h1, ?_, fun b => ?_⟩
  · filter_upwards [hS] with ω hω
    simp only [F', hω, ite_true]
  · have e : (fun ω => c2Amplitude (F' ω) b) = fun ω => ⨆ p : (k : Fin 3) × (Fin k → Fin 3), ⨆ j : ℕ, |coordDeriv p.2 (F' ω) (TopologicalSpace.denseSeq Space j)| / (1 + ‖TopologicalSpace.denseSeq Space j - b‖) := by
      funext ω
      exact iSup_congr fun p => iSup_eq_dense (h1 ω) b (by omega) p.2
    rw [e]
    refine Measurable.iSup fun p => Measurable.iSup fun j => ?_
    exact (continuous_abs.measurable.comp (measurable_coordDeriv (fun ω => (h1 ω).1) hm' (by omega) p.2 _)).div_const _

end Phi44Eps.Proofs.BackPath
