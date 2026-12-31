module

public import YMFlow.M1.Statements.Large
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
public import YMFlow.Defs.Symmetry
import Mathlib.Tactic.IntervalCases
public import YMFlow.M1.Defs.Common
import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Data.Finset.Max
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc27

public section

namespace YMFlow.M1.Chessboard

open MeasureTheory YMFlow Filter Topology

theorem proof : ∀ (N : ℕ), _root_.YMFlow.Chessboard.Stmt N := by
  intro N
  unfold YMFlow.Chessboard.Stmt
  intro L ℓ m hℓ hm hL ν hprob hν F hF hF0 hdep
  haveI : NeZero (2 * m) := ⟨by omega⟩
  obtain ⟨hFm, M, hM⟩ := hF
  have hr : ((ℓ : ℝ) / (L : ℕ)) = 1 / (2 * m) := by
    rw [hL]
    push_cast
    have : (ℓ : ℝ) ≠ 0 := by positivity
    have : (m : ℝ) ≠ 0 := by positivity
    field_simp
  have hcard : ((Finset.univ : Finset Dir).card) = 4 := by simp
  -- the estimate for `F + δ`
  have key : ∀ δ : ℝ, 0 < δ → (∫ U, F U ∂ν) + δ ≤
      (∫ U, ∏ x : Dir → Fin (2 * m), (F ((chessSym ℓ x).pull U) + δ) ∂ν) ^
        (((ℓ : ℝ) / (L : ℕ)) ^ 4) := by
    intro δ hδ
    have hb : IsBoundedBorel (fun U => F U + δ) :=
      ⟨hFm.add_const δ, M + δ, fun U => by
        rw [abs_of_nonneg (add_nonneg (hF0 U) hδ.le)]
        exact add_le_add ((le_abs_self _).trans (hM U)) le_rfl⟩
    have hdep' : DependsOn (fun U => F U + δ)
        (linksWithin fun z : Pt (Torus L) => ∀ α, (z α).val ≤ ℓ) := fun U U' h => by
      simp only [hdep U U' h]
    have h1 := Lib.Misc.chain_estimate (m := m) hℓ hm hL ν hν hb hδ (fun U => by linarith [hF0 U]) hdep'
      Finset.univ
    rw [hcard] at h1
    simp only [Lib.Misc.PS_univ] at h1
    rw [hr]
    have hIF : Integrable F ν := Integrable.of_bound hFm.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun U => by simpa [Real.norm_eq_abs] using hM U)
    calc (∫ U, F U ∂ν) + δ = ∫ U, (F U + δ) ∂ν := by
          rw [integral_add hIF (integrable_const _)]
          simp
      _ ≤ _ := h1
  -- the limit `δ → 0`
  have hmeas : ∀ x : Dir → Fin (2 * m), Measurable fun U : Field (Torus L) (SU N) =>
      F ((chessSym ℓ x).pull U) := fun x => hFm.comp (Lib.Misc.measurable_pull _)
  have hcont := Lib.Misc.continuousAt_integral_prod ν (fun (x : Dir → Fin (2 * m)) U =>
    F ((chessSym ℓ x).pull U)) hmeas (M := M) (fun x U => hM _)
  have hr0 : (0 : ℝ) < ((ℓ : ℝ) / (L : ℕ)) ^ 4 := by
    rw [hr]; positivity
  have hcont2 : ContinuousAt (fun δ : ℝ => (∫ U, ∏ x : Dir → Fin (2 * m),
      (F ((chessSym ℓ x).pull U) + δ) ∂ν) ^ (((ℓ : ℝ) / (L : ℕ)) ^ 4)) 0 :=
    (Real.continuousAt_rpow_const _ _ (Or.inr hr0.le)).comp hcont
  have hlim1 : Tendsto (fun δ : ℝ => (∫ U, F U ∂ν) + δ) (𝓝[>] 0) (𝓝 (∫ U, F U ∂ν)) := by
    have : Tendsto (fun δ : ℝ => (∫ U, F U ∂ν) + δ) (𝓝 0) (𝓝 ((∫ U, F U ∂ν) + 0)) :=
      (continuous_const.add continuous_id).tendsto 0
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim2 := hcont2.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [add_zero] at hlim2
  refine le_of_tendsto_of_tendsto hlim1 hlim2 ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact key δ hδ

end YMFlow.M1.Chessboard
