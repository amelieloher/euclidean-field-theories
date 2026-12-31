module

public import SigmaModel.Proofs.Exp.PolynomialTerms.Coefficients
public import SigmaModel.Proofs.Exp.PolynomialTerms.Graph

/-! The absolute template charge of long polynomial displacements is exponentially
small in their radius (L2050–L2060). -/

public section

namespace SigmaModel.WindowRetained

open Classical ExpPolynomialTerms LocSiteSums

/-- The strong coefficient norm pays for a radius cutoff, uniformly in the
finite set of polygraph keys later retained at an origin. -/
theorem charge_radius_tail {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {A : ℝ}
    (ha : CoefBound a σ A) (p : ℕ × ℕ) (hp : p ∈ polyOrders) (T : ℝ) :
    Summable (fun r : Fin p.2 → Site 0 0 × Site 0 0 =>
      if T < polyRadius r then charge a p r else 0) ∧
    (∑' r : Fin p.2 → Site 0 0 × Site 0 0, if T < polyRadius r then charge a p r else 0) ≤
      Real.exp (-(σ p.1 p.2) * T / 2) * (Real.exp (σ p.1 p.2) * A) := by
  have hσ := (ha p hp).1
  have hsum := charge_summable ha p hp
  let t := σ p.1 p.2
  let c := Real.exp (-t * T / 2)
  have h₀ (r : Fin p.2 → Site 0 0 × Site 0 0) : 0 ≤ charge a p r := charge_nonneg _ _ _
  have hfin : Summable (fun r : Fin p.2 → Site 0 0 × Site 0 0 =>
      if T < polyRadius r then charge a p r else 0) := hsum.of_nonneg_of_le
    (fun r => by split <;> simp [h₀]) (fun r => by split <;> simp [h₀])
  refine ⟨hfin,?_⟩
  have hm := mass_bound ha p hp
  have hmajor (r : Fin p.2 → Site 0 0 × Site 0 0) :
      (if T < polyRadius r then charge a p r else 0) ≤ c * mass a p t r := by
    split
    · rename_i hr
      unfold c mass
      rw [mul_left_comm, ← Real.exp_add]
      have he : 1 ≤ Real.exp (-t * T / 2 + t * polyRadius r / 2) :=
        Real.one_le_exp (by dsimp [t]; nlinarith [mul_nonneg hσ.le (sub_nonneg.mpr hr.le)])
      exact le_mul_of_one_le_right (h₀ r) he
    · exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (h₀ r) (Real.exp_nonneg _))
  refine (hfin.tsum_le_tsum hmajor (hm.1.mul_left c)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hm.2 (Real.exp_nonneg _)

end SigmaModel.WindowRetained
