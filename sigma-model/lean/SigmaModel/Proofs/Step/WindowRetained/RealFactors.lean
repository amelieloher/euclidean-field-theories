module

public import SigmaModel.Statements.Step.LowMomentsAssembly

/-! The ordinary factors do not involve the old smooth or cover data, L2008–L2024. -/

public section

namespace SigmaModel.WindowRetained

/-- Every nonsmooth-exponent kind in the retained comparison is real-valued, independently
of the scalar field and the old error families. -/
theorem expo_ofReal {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepData) (D : BulkPart 𝕜 n)
    (s : StepState n Lattice Lattice) (k : TermKind) (hk : k ≠ .smooth)
    (o : Lattice) (P : Finset Lattice) :
    (X.onPlane D).expo s k o P =
      (((X.onPlane (⟨0, 0, 0⟩ : BulkPart ℝ n)).expo s k o P : ℝ) : 𝕜) := by
  classical
  cases k with
  | loc =>
    by_cases h : P = ∅ <;> simp [StepOn.expo, h]
    all_goals rfl
  | smooth => exact (hk rfl).elim
  | _ => rfl

/-- The first two powers of an ordinary exponent commute with real embedding. -/
theorem factor_ofReal {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepData) (D : BulkPart 𝕜 n)
    (s : StepState n Lattice Lattice) (k : TermKind) (hk : k ≠ .smooth)
    (o : Lattice) (P : Finset Lattice) (r : Fin 3) (hr : (r : ℕ) < 2) :
    (X.onPlane D).factor s (.term k o P r) =
      (((X.onPlane (⟨0, 0, 0⟩ : BulkPart ℝ n)).factor s (.term k o P r) : ℝ) : 𝕜) := by
  have e := expo_ofReal X D s k hk o P
  have hatt : (X.onPlane D).att s ((X.onPlane D).place (.term k o P r)) =
      (X.onPlane (⟨0, 0, 0⟩ : BulkPart ℝ n)).att s
        ((X.onPlane (⟨0, 0, 0⟩ : BulkPart ℝ n)).place (.term k o P r)) := rfl
  simp only [StepOn.factor, hatt, e]
  fin_cases r
  · simp [StepOn.powerPart]
  · simp [StepOn.powerPart]
    left
    norm_cast
  · norm_num at hr

end SigmaModel.WindowRetained
