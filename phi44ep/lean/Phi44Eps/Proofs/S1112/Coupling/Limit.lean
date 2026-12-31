module

public import Phi44Eps.Proofs.S1112.Coupling.Moments
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Limits at a geometric rate, in moments

A sequence of random variables with `‖X_{n+1} - X_n‖_b ≤ (3/4)^n A` converges almost surely, and `‖lim X - X_n‖_b ≤ (3/4)^n 4A`. This is used for the iterates of the equations of the observations
(paper `paper/phi44eps.tex`, line 3990).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ObsCoupling

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {b : ℝ}

theorem tsum_geom (A : ℝ≥0∞) (n : ℕ) : ∑' k : ℕ, ENNReal.ofReal (3 / 4) ^ (n + k) * A = ENNReal.ofReal (3 / 4) ^ n * (4 * A) := by
  have h : (1 - ENNReal.ofReal (3 / 4))⁻¹ = 4 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  simp only [pow_add, mul_assoc]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, h]

/-- The limit of a random sequence. -/
@[expose] noncomputable def limR (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ := limUnder atTop fun n => X n ω

theorem measurable_limR {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) : Measurable (limR X) :=
  (MeasureTheory.StronglyMeasurable.limUnder fun n => (hX n).stronglyMeasurable).measurable

theorem limR_spec (hb : 1 ≤ b) {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) {A : ℝ≥0∞} (hA : A ≠ ⊤) (h : ∀ n, nm P b (fun ω => ‖X (n + 1) ω - X n ω‖ₑ) ≤ ENNReal.ofReal (3 / 4) ^ n * A) :
    (∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (limR X ω))) ∧ ∀ n, nm P b (fun ω => ‖limR X ω - X n ω‖ₑ) ≤ ENNReal.ofReal (3 / 4) ^ n * (4 * A) := by
  have hb0 : 0 < b := one_pos.trans_le hb
  have hm (n : ℕ) : Measurable fun ω => ‖X (n + 1) ω - X n ω‖ₑ := ((hX (n + 1)).sub (hX n)).enorm
  have h1 (n : ℕ) : nm P b (fun ω => ∑' k, ‖X (n + k + 1) ω - X (n + k) ω‖ₑ) ≤ ENNReal.ofReal (3 / 4) ^ n * (4 * A) := by
    refine (nm_tsum_le hb fun k => hm (n + k)).trans ?_
    rw [← tsum_geom]
    exact ENNReal.tsum_le_tsum fun k => h (n + k)
  have h2 : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (limR X ω)) := by
    have h3 := ae_lt_top_of_nm hb0 (Measurable.tsum fun k => hm (0 + k)) ((h1 0).trans_lt (by simpa using ENNReal.mul_lt_top (by simp) hA.lt_top)).ne
    filter_upwards [h3] with ω hω
    simp only [Nat.zero_add] at hω
    have h4 : CauchySeq fun n => X n ω := by
      refine cauchySeq_of_edist_le_of_tsum_ne_top (fun n => ‖X (n + 1) ω - X n ω‖ₑ) (fun n => ?_) hω.ne
      rw [edist_comm, edist_eq_enorm_sub]
    exact h4.tendsto_limUnder
  refine ⟨h2, fun n => ?_⟩
  refine nm_le_of_tendsto hb0 (F := fun m ω => ‖X (n + m) ω - X n ω‖ₑ) (fun m => ((hX _).sub (hX n)).enorm) ?_ (.of_forall fun m => (nm_mono hb0 fun ω => ?_).trans (h1 n)) tendsto_const_nhds
  · filter_upwards [h2] with ω hω
    have h5 : Tendsto (fun m => X (n + m) ω) atTop (𝓝 (limR X ω)) := by
      simp only [Nat.add_comm n]
      exact (tendsto_add_atTop_iff_nat n).2 hω
    exact (h5.sub_const _).enorm
  · refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.range m))
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← sub_add_sub_cancel _ (X (n + m) ω) _, add_comm (_ - _)]
      exact (enorm_add_le _ _).trans (add_le_add ih le_rfl)

end Phi44Eps.Proofs.ObsCoupling
