module

public import YMFlow.M2.Proofs.FixedField.P2.Dens

/-!
# l.fixedfield (i), helper: exchanging the pairing `Q_D` with sums of fields

For a form `D` with `Dec2` and families of fields `x(·, e)`, `y(·, e)` with `‖x(g,e)‖ ≤ P(g,e)`,
`Σ_{g,e} e^{-c|g|} P(g,e) < ∞` (and the same for `y`):
`Σ_{e₁,e₂} Q_D(x(·,e₁), y(·,e₂)) = Q_D(Σ_e x(·,e), Σ_e y(·,e))` (`tsum_Qp`): Fubini for the absolutely
convergent sum over `(e₁, e₂, g, g')`, and the continuity of the bilinear maps `D(g,g')`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P2

open YMFlow YMFlow.M2 YMFlow.M2.Proofs.FixedField.P1

variable {N : ℕ}

/-- `D(·, w)` as a continuous linear map. -/
def leftL (D : Form N 2) (es : Fin 2 → Link ℤ) (w : Lie N) : Lie N →L[ℝ] ℝ :=
  (D es).toContinuousLinearMap ![0, w] 0

/-- `D(v, ·)` as a continuous linear map. -/
def rightL (D : Form N 2) (es : Fin 2 → Link ℤ) (v : Lie N) : Lie N →L[ℝ] ℝ :=
  (D es).toContinuousLinearMap ![v, 0] 1

theorem leftL_apply (D : Form N 2) (es : Fin 2 → Link ℤ) (v w : Lie N) :
    leftL D es w v = D es ![v, w] := by
  unfold leftL
  rw [ContinuousMultilinearMap.toContinuousLinearMap_apply]
  congr 1
  funext i; fin_cases i <;> rfl

theorem rightL_apply (D : Form N 2) (es : Fin 2 → Link ℤ) (v w : Lie N) :
    rightL D es v w = D es ![v, w] := by
  unfold rightL
  rw [ContinuousMultilinearMap.toContinuousLinearMap_apply]
  congr 1
  funext i; fin_cases i <;> rfl

/-- The bilinear map commutes with absolutely convergent sums in both arguments. -/
theorem tsum_bil (D : Form N 2) (es : Fin 2 → Link ℤ) {x y : Link ℤ → Lie N}
    (hx : Summable fun e => ‖x e‖) (hy : Summable fun e => ‖y e‖) :
    ∑' ee : Link ℤ × Link ℤ, D es ![x ee.1, y ee.2] = D es ![∑' e, x e, ∑' e, y e] := by
  have hxy : Summable fun ee : Link ℤ × Link ℤ => D es ![x ee.1, y ee.2] := by
    refine Summable.of_norm_bounded ((Summable.mul_of_nonneg hx hy (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _)).mul_left ‖D es‖) fun ee => ?_
    rw [Real.norm_eq_abs]
    exact (abs_cmm2_le (D es) _ _).trans (le_of_eq (by ring))
  rw [hxy.tsum_prod' fun e => hxy.comp_injective (Prod.mk_right_injective e)]
  have h1 : ∀ e, ∑' e', D es ![x e, y e'] = D es ![x e, ∑' e', y e'] := fun e => by
    simp_rw [← rightL_apply]
    exact ((rightL D es (x e)).map_tsum hy.of_norm).symm
  simp_rw [h1, ← leftL_apply]
  exact ((leftL D es (∑' e', y e')).map_tsum hx.of_norm).symm

end YMFlow.M2.Proofs.FixedField.P2
