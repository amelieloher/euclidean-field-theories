module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Vanishing regularization and mesh errors for GaussCompletion

The mesh limits used in the discrete versions of L8224–L8236.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace SigmaModel.Bg.GaussCompletion

/-- The number of intervals of the `m`-th row, as a real number. -/
def meshSize (m : ℕ) : ℝ := (m : ℝ) + 1

lemma meshSize_pos (m : ℕ) : 0 < meshSize m := by unfold meshSize; positivity

lemma meshSize_inv_tendsto : Tendsto (fun m => (meshSize m)⁻¹) atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.comp
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

/-- Total regularization in a row, chosen from its summed fourth moment. -/
noncomputable def rowRegularization (q : ℕ → ℝ) (m : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt (q m + (meshSize m)⁻¹))

lemma rowRegularization_pos {q : ℕ → ℝ} (hq : ∀ m, 0 ≤ q m) (m : ℕ) :
    0 < rowRegularization q m :=
  Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos (add_pos_of_nonneg_of_pos (hq m)
    (inv_pos.mpr (meshSize_pos m))))

lemma rowRegularization_tendsto {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 0)) :
    Tendsto (rowRegularization q) atTop (𝓝 0) := by
  change Tendsto (fun m => Real.sqrt (Real.sqrt (q m + (meshSize m)⁻¹))) atTop (𝓝 0)
  simpa [Function.comp_def] using
    Real.continuous_sqrt.continuousAt.tendsto.comp
      (Real.continuous_sqrt.continuousAt.tendsto.comp (hq.add meshSize_inv_tendsto))

/-- Isotropic correction per step. -/
noncomputable def stepRegularization (q : ℕ → ℝ) (m : ℕ) : ℝ :=
  rowRegularization q m / meshSize m

lemma stepRegularization_pos {q : ℕ → ℝ} (hq : ∀ m, 0 ≤ q m) (m : ℕ) :
    0 < stepRegularization q m :=
  div_pos (rowRegularization_pos hq m) (meshSize_pos m)

lemma scaled_fourth_tendsto {q : ℕ → ℝ} (hq₀ : ∀ m, 0 ≤ q m)
    (hq : Tendsto q atTop (𝓝 0)) (K v : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun m => (v * Real.sqrt (K / meshSize m / stepRegularization q m)) ^ 4 * q m)
      atTop (𝓝 0) := by
  have hδ := rowRegularization_tendsto hq
  have hlim : Tendsto (fun m => v ^ 4 * K ^ 2 * (rowRegularization q m) ^ 2) atTop (𝓝 0) := by
    simpa using (hδ.pow 2).const_mul (v ^ 4 * K ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun m => mul_nonneg (by positivity) (hq₀ m)) fun m => ?_
  have hms := meshSize_pos m
  have hd := rowRegularization_pos hq₀ m
  have hqδ : q m ≤ (rowRegularization q m) ^ 4 := by
    rw [rowRegularization, show (4 : ℕ) = 2 * 2 by decide, pow_mul,
      Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (add_nonneg (hq₀ m) (inv_nonneg.mpr hms.le))]
    exact le_add_of_nonneg_right (inv_nonneg.mpr hms.le)
  have hratio : K / meshSize m / stepRegularization q m = K / rowRegularization q m := by
    dsimp only [stepRegularization]
    field_simp
  rw [hratio, mul_pow, show (4 : ℕ) = 2 * 2 by decide, pow_mul (Real.sqrt _),
    Real.sq_sqrt (div_nonneg hK hd.le), div_pow, mul_assoc]
  have hc := mul_le_mul_of_nonneg_left hqδ (show 0 ≤ v ^ 4 * (K ^ 2 / rowRegularization q m ^ 2)
    by positivity)
  refine (mul_assoc _ _ _).symm.le.trans (hc.trans_eq ?_)
  field_simp
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma summed_cubic_tendsto (t : (m : ℕ) → Fin (m + 1) → Ω → ℝ)
    (ht : ∀ m k, MemLp (t m k) 4 P) (C : ℝ) (hC₀ : 0 ≤ C)
    (hC : ∀ m, (∑ k, ∫ o, t m k o ^ 2 ∂P) ≤ C)
    (hfour : Tendsto (fun m => ∑ k, ∫ o, |t m k o| ^ 4 ∂P) atTop (𝓝 0)) :
    Tendsto (fun m => ∑ k, ∫ o, |t m k o| ^ 3 ∂P) atTop (𝓝 0) := by
  have hi₂ m k : Integrable (fun o => t m k o ^ 2) P :=
    ((ht m k).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq
  have hi₃ m k : Integrable (fun o => |t m k o| ^ 3) P := by
    exact (((ht m k).mono_exponent (by norm_num : (3 : ℝ≥0∞) ≤ 4)).integrable_norm_pow' (p := 3))
  have hi₄ m k : Integrable (fun o => |t m k o| ^ 4) P := (ht m k).integrable_norm_pow' (p := 4)
  have he (η : ℝ) (hη : 0 < η) (x : ℝ) : |x| ^ 3 ≤ η * x ^ 2 + η⁻¹ * |x| ^ 4 := by
    rw [← sq_abs x, ← mul_le_mul_iff_of_pos_left hη]
    field_simp
    nlinarith [mul_nonneg (sq_nonneg |x|) (sq_nonneg (|x| - η / 2)),
      mul_nonneg (sq_nonneg |x|) (sq_nonneg η)]
  have hsum (η : ℝ) (hη : 0 < η) (m : ℕ) :
      (∑ k, ∫ o, |t m k o| ^ 3 ∂P) ≤ η * C + η⁻¹ * ∑ k, ∫ o, |t m k o| ^ 4 ∂P := by
    calc
      _ ≤ ∑ k, ((η * ∫ o, t m k o ^ 2 ∂P) + η⁻¹ * ∫ o, |t m k o| ^ 4 ∂P) := by
        apply Finset.sum_le_sum
        intro k _
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add ((hi₂ m k).const_mul _) ((hi₄ m k).const_mul _)]
        exact integral_mono (hi₃ m k) (((hi₂ m k).const_mul _).add ((hi₄ m k).const_mul _))
          (fun o => he η hη (t m k o))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left (hC m) hη.le) le_rfl
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε / (2 * (C + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηC : η * C < ε := by
    dsimp [η]
    have hpos : 0 < 2 * (C + 1) := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
    nlinarith [mul_nonneg hε.le hC₀]
  have hlim : Tendsto (fun m => η * C + η⁻¹ * (∑ k, ∫ o, |t m k o| ^ 4 ∂P)) atTop
      (𝓝 (η * C)) := by simpa using tendsto_const_nhds.add (hfour.const_mul η⁻¹)
  filter_upwards [hlim.eventually_lt_const hηC] with m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg]
  · exact (hsum η hη m).trans_lt hm
  · exact Finset.sum_nonneg fun k _ => integral_nonneg fun o => by positivity

end SigmaModel.Bg.GaussCompletion
