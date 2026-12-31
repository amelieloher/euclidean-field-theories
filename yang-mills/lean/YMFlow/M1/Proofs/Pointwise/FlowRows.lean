module

public import YMFlow.M1.Proofs.Pointwise.RowsConv
public import YMFlow.M1.Statements.Large

@[expose] public section

open scoped Matrix.Norms.Frobenius ContDiff ENNReal

namespace YMFlow.M1.Pointwise

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The real row data of the level `m` from the rows statement. -/
theorem rowData_flow (hR : Rows.Stmt N ε K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m), 1 ≤ m → 0 < F.βs m →
    ∃ d : RowData (Torus (F.side m)) N (RowIdx (F.side m)),
      (∀ U, HasSum (fun i => d.F i U) (F.S m hm U - F.S m hm 1)) ∧
      (∀ l, d.B l = if l = 1 ∨ l = 2 then C * F.βs m else C * F.βs m ^ 2) := by
  obtain ⟨C0, hC0⟩ := hR
  refine ⟨max C0 0, le_max_right _ _, fun F m hm h1 hβ => ?_⟩
  obtain ⟨hsum, hflat, hdep, hck, -, -, hrow⟩ := hC0 F m hm h1
  have hmax : ∀ x : ℝ, 0 < x → ENNReal.ofReal (C0 * x) ≤ ENNReal.ofReal (max C0 0 * x) :=
    fun x hx => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le)
  refine ⟨ofRows (X := fun i => rowSupp i) (F := fun i => F.rowTerm m hm i) hdep
    (fun i U => by exact_mod_cast hck i U) hflat (fun i => (1 + (sdiam (rowSupp i) : ℝ)) ^ 9)
    (fun i => ?_) (mul_nonneg (le_max_right _ _) hβ.le) (mul_nonneg (le_max_right _ _) (sq_nonneg _))
    (fun e => ((hrow e).1).trans (hmax _ hβ))
    (fun e j hj => ((hrow e).2 j hj).trans (hmax _ (pow_pos hβ 2))), hsum, fun l => rfl⟩
  exact one_le_pow₀ (by have : (0 : ℝ) ≤ sdiam (rowSupp i) := Nat.cast_nonneg _; linarith)

end YMFlow.M1.Pointwise
