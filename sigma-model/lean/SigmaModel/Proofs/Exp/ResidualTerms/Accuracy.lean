module

public import SigmaModel.Statements.Exp.AssemblyWeights
public import SigmaModel.Proofs.Exp.ResidualTerms.ScaleAbsorb

/-!
# Common block-scale threshold for the residual estimates (L1555–L1559, L1628)

An exponential residual bound at fixed polynomial power implies every desired
strength power at the same lower threshold for L.
-/

public section

namespace SigmaModel.ResidualWalks

theorem accuracy_of_tail (hScale : LargeStep.Stmt) {n : ℕ} {Cl : StepClass} {t : ℝ}
    (hn : 3 ≤ n)
    (hTail : ForDiskSteps n Cl fun m K r _ _ X =>
      X.KindLe r .res t (K * X.big ^ m * X.b * Real.exp (-(X.M : ℝ) / K))) :
    ForStepsForAccuracy n Cl fun A {_} _ {_ _} _ _ _ K r _ _ X =>
      X.KindLe r .res t (K * X.eps ^ A) := by
  obtain ⟨L₀, h⟩ := Uniformly.exists_from hTail
  let L₁ := max 2 L₀
  have h' := h.raise (le_max_right 2 L₀)
  refine ⟨L₁, fun A => ?_⟩
  refine h'.step hScale hn (le_max_left 2 L₀) (fun m => max m (A + 1)) (fun _ => 0)
    (fun _ K => K) (fun _ K => K) (fun _ _ hK => hK) ?_
  intro m K X₀ hK hLarge hStep 𝕜 _ G G' _ _ X r δ κ he hreg
  have hbound := hStep 𝕜 G G' X r δ κ he hreg
  have hpos : 0 < K := zero_lt_one.trans_le hK
  have hL : X.toStepData.IsLarge (max m (A + 1)) K := by
    subst X₀
    simpa only [max_eq_right hK] using hLarge
  have ht := tail_absorb X.toStepData (max m (A + 1)) A m K K K
    (le_max_left _ _) (le_max_right _ _) hK hpos.le le_rfl hpos le_rfl hL
  refine hbound.mono (ht.trans ?_)
  unfold StepData.eps
  exact le_mul_of_one_le_left (pow_nonneg (by positivity) _) hK

end SigmaModel.ResidualWalks
