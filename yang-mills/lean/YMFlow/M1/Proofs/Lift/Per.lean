module

public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Proofs.Lift.Tsym
import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Torus.Torus02

/-!
# Lift: periodicity of the symbols and the algebra of Statement 4.4 (helper of Lift)

Everything built from `e^{ik·x}`, `x ∈ ℤ⁴`, is `2π`-periodic in `k`; every real momentum is a
translate by `2πz` of a point of `[-π,π]⁴`. The conclusions of Statement 4.4 at the points of the
cube then hold at every `q` with `h(q) ≠ 0`, together with `K̂Π = ΠK̂ = K̂`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Lift

open YMFlow Matrix

theorem hvec_ne_of_shift {q q' : Dir → ℝ} {z : Pt ℤ} (h : q = Lib.Torus.shiftK q' z) (hq : hvec q ≠ 0) :
    q' ≠ 0 := by
  rintro rfl
  apply hq
  rw [h, Lib.Torus.hvec_shift, Lib.Torus.hvec_zero]

/-! ## The algebra of Statement 4.4 at one point -/

/-- `K̂ Π = K̂` and `Π K̂ = K̂`, from `K̂ h = 0` and `C K̂ = K̂ C = Π`. -/
theorem piOf_mul_symb {Y C : Matrix Dir Dir ℂ} {h : Dir → ℂ} (hY : Y *ᵥ h = 0)
    (hCY : C * Y = piOf h) (hYC : Y * C = piOf h) : piOf h * Y = Y := by
  rw [← hYC, Matrix.mul_assoc, hCY, Lib.Misc.Y_mul_pi hY]

/-- The conclusions of Statement 4.4 at every `q` with `h(q) ≠ 0`. -/
theorem leg_all {η : ℝ} {K : Kern} (hK : Legendre.Concl η K) (q : Dir → ℝ) (hq : hvec q ≠ 0) :
    K.symbolK q *ᵥ hvec q = 0 ∧ K.transInv q *ᵥ hvec q = 0 ∧
      K.transInv q * K.symbolK q = piK q ∧ K.symbolK q * K.transInv q = piK q := by
  obtain ⟨q', hq', z, hz⟩ := Lib.Torus.exists_shift q
  have hq0 := hvec_ne_of_shift hz hq
  obtain ⟨h1, h2, h3, h4, -⟩ := hK.1 q' hq' hq0
  subst hz
  rw [Lib.Torus.symbolK_shift, Lib.Torus.transInv_shift, Lib.Torus.hvec_shift, Lib.Torus.piK_shift]
  exact ⟨h1, h2, h3, h4⟩

theorem leg_proj {η : ℝ} {K : Kern} (hK : Legendre.Concl η K) (q : Dir → ℝ) (hq : hvec q ≠ 0) :
    K.symbolK q * piK q = K.symbolK q ∧ piK q * K.symbolK q = K.symbolK q := by
  obtain ⟨h1, -, h3, h4⟩ := leg_all hK q hq
  exact ⟨Lib.Misc.Y_mul_pi h1, piOf_mul_symb h1 h3 h4⟩

end YMFlow.M1.Lift

end
