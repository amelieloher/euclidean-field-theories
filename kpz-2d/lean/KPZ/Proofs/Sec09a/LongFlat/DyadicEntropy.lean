module

public import KPZ.Defs.Sec09a.Setting
public import KPZ.Statements.Sec09a.Information
import KPZ.Proofs.Foundations.Entropy.Lattice
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropy bounds and nesting of dyadic indices

The lattice bounds in Step 4 of the proof of Lemma 9.13 and the nesting in Step 6.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.LongFlat

/-- Apply the integer quotient coordinatewise to go from a fine mesh to a coarser one. -/
@[expose] def coarsenSquare (n : ℕ) (z : Fin 2 → ℤ) : Fin 2 → ℤ :=
  fun i => z i / ((2 : ℤ) ^ n)

private theorem squareIndex_add_nat (i : ℤ) (n : ℕ) (x : Plane) :
    squareIndex (i + n) x = coarsenSquare n (squareIndex i x) := by
  funext k
  unfold coarsenSquare squareIndex
  have hn : (0 : ℤ) ≤ 2 ^ n := by positivity
  rw [← Int.floor_div_cast_of_nonneg hn, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    Int.cast_pow, Int.cast_ofNat]
  simp only [zpow_neg, zpow_natCast, div_eq_mul_inv]
  congr 1
  ring

theorem squareIndex_coarsen {i j : ℤ} (hij : i ≤ j) (x : Plane) :
    squareIndex j x = coarsenSquare (j - i).toNat (squareIndex i x) := by
  have he : i + ((j - i).toNat : ℤ) = j := by
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hij)]
    omega
  calc
    _ = squareIndex (i + (j - i).toNat) x := by rw [he]
    _ = _ := squareIndex_add_nat i (j - i).toNat x

theorem measurable_squareIndexLongFlat (i : ℤ) : Measurable (squareIndex i) := by
  apply measurable_pi_iff.2
  intro j
  exact Int.measurable_floor.comp
    (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) j (𝕜 := ℝ)).continuous.measurable).const_mul _)

private theorem abs_floor_sub_floor (x y : ℝ) :
    |((⌊x⌋ : ℤ) : ℝ) - ((⌊y⌋ : ℤ) : ℝ)| ≤ |x - y| + 1 := by
  have h₁ := Int.floor_le x
  have h₂ := Int.floor_le y
  have h₃ := Int.lt_floor_add_one x
  have h₄ := Int.lt_floor_add_one y
  refine abs_le.2 ⟨?_, ?_⟩
  · have h := neg_abs_le (x - y)
    linarith only [h, h₂, h₃]
  · have h := le_abs_self (x - y)
    linarith only [h, h₁, h₄]

/-- The second moment of a difference of square indices at mesh (2^i) is bounded
pointwise by the displacement at that mesh and the rounding error. -/
private theorem squareIndexDiffSq (i : ℤ) (x y : Plane) :
    (∑ j, (((squareIndex i x - squareIndex i y) j : ℤ) : ℝ) ^ 2) ≤
      2 * ((4 : ℝ) ^ i)⁻¹ * ‖x - y‖ ^ 2 + 4 := by
  let a := (2 : ℝ) ^ (-i)
  have ha : 0 ≤ a := by positivity
  have hs : a ^ 2 = ((4 : ℝ) ^ i)⁻¹ := by
    dsimp only [a]
    rw [zpow_neg, inv_pow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    norm_num
  have hc (j : Fin 2) : (((squareIndex i x - squareIndex i y) j : ℤ) : ℝ) ^ 2 ≤
      2 * a ^ 2 * ((x - y) j) ^ 2 + 2 := by
    have hh := abs_floor_sub_floor (a * x j) (a * y j)
    rw [← mul_sub, abs_mul, abs_of_nonneg ha] at hh
    calc
      _ = |(((squareIndex i x - squareIndex i y) j : ℤ) : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ (a * |x j - y j| + 1) ^ 2 := by
        apply pow_le_pow_left₀ (abs_nonneg _)
        simpa only [Pi.sub_apply, Int.cast_sub, squareIndex, a] using hh
      _ ≤ _ := by
        rw [show (x - y) j = x j - y j from rfl, ← sq_abs (x j - y j)]
        nlinarith only [sq_nonneg (a * |x j - y j| - 1)]
  calc
    _ ≤ ∑ j : Fin 2, (2 * a ^ 2 * ((x - y) j) ^ 2 + 2) :=
      Finset.sum_le_sum fun j _ => hc j
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, hs]
      norm_num

/-- The lattice entropy bound applied to the difference of two square indices, with the
integrability of the squared index difference obtained from the displacement. -/
theorem entropySquareIndexDiff :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X Y : Ω → Plane), Measurable X → Measurable Y →
    Integrable (fun ω => ‖X ω - Y ω‖ ^ 2) μ → ∀ i : ℤ,
      discreteEntropy μ (fun ω => squareIndex i (X ω) - squareIndex i (Y ω)) ≤
        ENNReal.ofReal (C + Real.log
          (5 + 2 * ((4 : ℝ) ^ i)⁻¹ * ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂μ)) := by
  obtain ⟨C, h⟩ := entropyLatticeLe
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro Ω _ μ _ X Y hX hY hXY i
  let Z (ω : Ω) := squareIndex i (X ω) - squareIndex i (Y ω)
  let f (ω : Ω) := ∑ j, ((Z ω j : ℝ)) ^ 2
  let g (ω : Ω) := 2 * ((4 : ℝ) ^ i)⁻¹ * ‖X ω - Y ω‖ ^ 2 + 4
  have hZm : Measurable Z :=
    ((measurable_squareIndexLongFlat i).comp hX).sub ((measurable_squareIndexLongFlat i).comp hY)
  have hcast : Measurable (fun n : ℤ => (n : ℝ)) := measurable_of_countable _
  have hfm : Measurable f := Finset.measurable_sum _ fun j _ =>
    (hcast.comp ((measurable_pi_apply j).comp hZm)).pow_const 2
  have hfg (ω : Ω) : f ω ≤ g ω := squareIndexDiffSq i (X ω) (Y ω)
  have hf₀ (ω : Ω) : 0 ≤ f ω := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg : Integrable g μ := (hXY.const_mul (2 * ((4 : ℝ) ^ i)⁻¹)).add (integrable_const 4)
  have hf : Integrable f μ :=
    hg.mono' hfm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (hf₀ ω)]
      exact hfg ω)
  have hbound := integral_mono hf hg hfg
  rw [show (∫ ω, g ω ∂μ) = 2 * ((4 : ℝ) ^ i)⁻¹ * (∫ ω, ‖X ω - Y ω‖ ^ 2 ∂μ) + 4 by
    dsimp only [g]
    rw [integral_add (hXY.const_mul _) (integrable_const _), integral_const_mul, integral_const]
    simp] at hbound
  have hh : 0 < 1 + ∫ ω, f ω ∂μ := by have hfint : 0 ≤ ∫ ω, f ω ∂μ := integral_nonneg hf₀; linarith
  refine (h Ω μ Z hZm hf).trans (ENNReal.ofReal_le_ofReal (add_le_add (le_max_right _ _) ?_))
  exact Real.log_le_log hh (by linarith only [hbound])

end KPZ.LongFlat
