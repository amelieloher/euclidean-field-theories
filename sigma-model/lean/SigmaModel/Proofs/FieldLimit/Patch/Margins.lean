module

public import SigmaModel.Proofs.Spin.Prediction.Scales

/-! Fixed-ancestor margin propagation for FieldPatch, L7908 and L2729. -/

public section

namespace SigmaModel.FieldPatch

/-- A margin at a fixed outer level propagates towards finer levels, provided the
remaining stiffness at the starting level dominates the logarithmic growth rate. -/
theorem marginAt_down {n L N i j J t w : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β x y P : ℝ} (hi : IsRemaining n β ((L : ℝ) ^ i) x)
    (hj : IsRemaining n β ((L : ℝ) ^ j) y) (hij : i ≤ j) (hy : 1 ≤ y)
    (hP : 0 ≤ P) (hlarge : 2 * stiffGamma n L * P ≤ y * Real.log L)
    (hm : LocMarginAt L N j J t w y P) : LocMarginAt L N i J t w x P := by
  obtain ⟨hjJ, hJN, ht, hw, hmar⟩ := hm
  have hm' : LocMargin L J j t w y P := ⟨J, hjJ, le_rfl, ht, hw, hmar⟩
  obtain ⟨u, _, huJ, _, _, hu⟩ :=
    SpinPredictionBounds.margin_down hn hL hi hj hij hy hP hlarge hm'
  have hL' : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  exact ⟨hij.trans_lt hjJ, hJN, ht, hw,
    hu.trans (pow_le_pow_right₀ hL' (Nat.sub_le_sub_right huJ i))⟩

end SigmaModel.FieldPatch
