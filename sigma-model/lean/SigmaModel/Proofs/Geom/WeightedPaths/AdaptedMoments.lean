module

public import SigmaModel.Statements.Geom.WeightedPaths
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# AdaptedMomentProduct

P2:L5715–5720. The test consisting of the endpoint and all preceding
factors is measurable in the filtration just before the final draw.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

theorem AdaptedMomentProduct.proof : AdaptedMomentProduct.Stmt := by
  intro Ω mΩ μ m hm hle k f X B hf hX hB hdraw
  induction k with
  | zero => simp
  | succ k ih =>
    have htest : @Measurable Ω ℝ≥0∞ (m k) _ (fun ω =>
        f ω * ∏ l ∈ Finset.range k, X l ω) := by
      let _ : MeasurableSpace Ω := m k
      apply (hf.mono (hm (Nat.zero_le k)) le_rfl).mul
      exact Finset.measurable_prod _ fun l hl =>
        (hX l (Nat.lt_succ_of_lt (Finset.mem_range.mp hl))).mono
          (hm (Finset.mem_range.mp hl)) le_rfl
    have hprev := ih
      (fun l hl => hX l (Nat.lt_succ_of_lt hl))
      (fun l hl => hB l (Nat.lt_succ_of_lt hl))
      (fun l hl => hdraw l (Nat.lt_succ_of_lt hl))
    simp only [Finset.prod_range_succ, ← mul_assoc]
    calc
      _ ≤ B k * ∫⁻ ω, f ω * ∏ l ∈ Finset.range k, X l ω ∂μ :=
        hdraw k (Nat.lt_succ_self _) _ htest
      _ ≤ B k * ((∏ l ∈ Finset.range k, B l) * ∫⁻ ω, f ω ∂μ) :=
        mul_le_mul_right hprev _
      _ = _ := by ac_rfl

end SigmaModel
