module

public import YMFlow.M2.Proofs.FixedField.P3.JShift
import YMFlow.Lib.Series.Series01

/-!
# l.fixedfield (i), helper: absolute convergence of `Σ_{w,h,h'} D(h - w, h' - w)[J(h,e₁)Y₁, J(h',e₂)Y₂]`

The terms are at most `A e^{-c₁|cell h - e₁|} e^{-c|h - w|} e^{-c|h' - w|}`; in the variables
`(h, h - w, h' - w)` this is a product of summable functions (`summable_T`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P3

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- `(w, h, h') ↦ ((h, h - w), h' - w)`. -/
def triEquiv : Pt ℤ × (Link ℤ × Link ℤ) ≃ (Link ℤ × Pt ℤ) × Link ℤ where
  toFun p := ((p.2.1, p.2.1.1 - p.1), (p.2.2.1 - p.1, p.2.2.2))
  invFun q := (q.1.1.1 - q.1.2, (q.1.1, (q.2.1 + (q.1.1.1 - q.1.2), q.2.2)))
  left_inv p := by
    obtain ⟨w, h, h'⟩ := p
    simp
  right_inv q := by
    obtain ⟨⟨h, p⟩, k⟩ := q
    simp

/-- The bound of the triple sum is summable. -/
theorem summable_tri {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {b : ℕ} (hb : 0 < b) (e₁ : Link ℤ) (A : ℝ) :
    Summable fun p : Pt ℤ × (Link ℤ × Link ℤ) =>
      A * (Real.exp (-(c₁ * pdist (cellZ b p.2.1.1) e₁.1)) *
        Real.exp (-(c * ((pdist (p.2.1.1 - p.1) 0 : ℝ) + pdist (p.2.2.1 - p.1) 0)))) := by
  have h1 := Summable.mul_of_nonneg (Summable.mul_of_nonneg (summable_cell hb hc₁ e₁.1) (Lib.Series.summable_exp_pt hc)
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)) (Lib.Series.summable_exp_link hc)
    (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have h2 := (triEquiv.summable_iff).2 h1
  refine (h2.mul_left A).congr fun p => ?_
  simp only [Function.comp_apply, triEquiv, Equiv.coe_fn_mk]
  rw [mul_add, neg_add, Real.exp_add]
  ring

end YMFlow.M2.Proofs.FixedField.P3
