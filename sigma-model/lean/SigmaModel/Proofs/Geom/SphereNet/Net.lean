module

public import SigmaModel.Statements.Geom.SphereNet
public import SigmaModel.Proofs.Geom.SphereNet.Grid

/-!
# CubeBoundarySphereNet, P2:L4596–4598

Choose a face grid fine enough for any map with the given Lipschitz constant.
-/

public section

open scoped NNReal

namespace SigmaModel

theorem CubeBoundarySphereNet.proof : CubeBoundarySphereNet.Stmt := by
  intro m n hm _ _ K
  cases m with
  | zero => omega
  | succ d =>
    let A : ℝ := 2 * ((K : ℝ) + 1)
    have hA : 0 < A := by dsimp [A]; positivity
    refine ⟨(d + 1 : ℝ) * 2 * (A + 2) ^ d, by positivity, ?_⟩
    intro ε hε hε₁ f hf
    let q := ⌈A / ε⌉₊
    have hqlo : A / ε ≤ (q : ℝ) := Nat.le_ceil _
    have hqhi : (q : ℝ) < A / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have hq' : (0 : ℝ) < q := (div_pos hA hε).trans_le hqlo
    have hq : 0 < q := by exact_mod_cast hq'
    have hscale : A ≤ (q : ℝ) * ε := (div_le_iff₀ hε).mp hqlo
    have hupper : ((q : ℝ) + 1) * ε ≤ A + 2 := by
      have h := (lt_div_iff₀ hε).mp (show (q : ℝ) - 1 < A / ε by linarith)
      nlinarith
    have hstep : (K : ℝ) * (2 / q) < ε := by
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ hq').2
      dsimp [A] at hscale
      linarith
    obtain ⟨u, hcover⟩ := CubeBoundaryGrid.cube_boundary_grid d q hq
    refine ⟨(d + 1) * 2 * (q + 1) ^ d, u, ?_, ?_⟩
    · rw [Nat.add_sub_cancel]
      push_cast
      calc
        (d + 1 : ℝ) * 2 * ((q : ℝ) + 1) ^ d * ε ^ d =
            (d + 1 : ℝ) * 2 * (((q : ℝ) + 1) * ε) ^ d := by rw [mul_pow]; ring
        _ ≤ _ := by
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hupper d) (by positivity)
    · intro v
      obtain ⟨i, hi⟩ := hcover v
      refine ⟨i, (hf.dist_le_mul v (u i)).trans_lt ?_⟩
      exact (mul_le_mul_of_nonneg_left hi.le K.coe_nonneg).trans_lt hstep

end SigmaModel
