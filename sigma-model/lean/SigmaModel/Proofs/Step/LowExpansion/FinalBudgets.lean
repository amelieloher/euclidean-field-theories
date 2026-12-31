module

public import SigmaModel.Proofs.Step.LowExpansion.FormalValue
public import SigmaModel.Proofs.Step.LowExpansion.FormalSizes
public import SigmaModel.Proofs.Step.LowExpansion.MarginBudget

/-! Combine the Taylor and coefficient error budgets at a common uniform cutoff
(L2038–L2061). -/

@[expose] public section

namespace SigmaModel.LowExpansionAux

open Classical

def FormalSizeBudget (n m : ℕ) (K : ℝ) (X₀ : StepData) : Prop :=
  let X : StepOn ℝ n Lattice Lattice := X₀.onPlane ⟨0,0,0⟩
  ∀ Y B, ∀ Z ∈ X.calm B K,
    let E := Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y)
    Periods.plane.SmoothLe 8 X₀.u' Y E (fun V => formalValueAt Y B Z 6 V)
      (K*X₀.eps^2*X₀.big^m) ∧
    Periods.plane.SmoothLe 8 X₀.u' Y E
      (fun V => formalValueAt Y B Z 8 V-formalValueAt Y B Z 6 V)
      (K*X₀.eps^4*X₀.big^m)

theorem formalSizeBudget_mono (n : ℕ) : IsMonotoneBound (FormalSizeBudget n) := by
  intro m m' K K' X₀ hX hm hK hKK h Y B Z hZ
  have hz := calm_mono (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B
    (zero_lt_one.trans_le hK) hKK hZ
  obtain ⟨ha,hb⟩ := h Y B Z hz
  have he := (eps_properties X₀ hX.strength).1.le
  have hle (r : ℕ) : K*X₀.eps^r*X₀.big^m ≤ K'*X₀.eps^r*X₀.big^m' :=
    mul_le_mul (mul_le_mul_of_nonneg_right hKK (pow_nonneg he _))
      (pow_le_pow_right₀ hX.big hm) (pow_nonneg (zero_le_one.trans hX.big) _)
      (mul_nonneg (zero_le_one.trans (hK.trans hKK)) (pow_nonneg he _))
  exact ⟨smoothLe_mono_real ha (hle 2),smoothLe_mono_real hb (hle 4)⟩

theorem uniform_formalSizeBudget (hLarge : LargeStep.Stmt) (n : ℕ)
    (Cl : StepClass) (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl (FormalSizeBudget n) := by
  exact Uniformly.mono (by omega) (formal_sizes hLarge n Cl hn hCl)
    (fun _ _ _ _ _ h => by
      unfold FormalSizeBudget
      simpa only [formalValueAt,readLegs] using h)

end SigmaModel.LowExpansionAux

