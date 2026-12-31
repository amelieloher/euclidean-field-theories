module

public import SigmaModel.Proofs.Drift.FoldedJets.FiniteRealization

/-!
# The algebraic energy split, L2219–2224.
The cross term, the two defects, and the residual square reconstruct the
kinetic and observation energy before imposing exact kernel identities.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {n : ℕ}

def fieldApply (M : A → B → ℝ) (u : B → Amb n) (a : A) : Amb n :=
  ∑ b, M a b • u b

noncomputable def fieldInner {A : Type} [Fintype A] (u v : A → Amb n) : ℝ :=
  ∑ a, inner ℝ (u a) (v a)

theorem field_adjoint (M : A → B → ℝ) (v : A → Amb n) (u : B → Amb n) :
    fieldInner v (fieldApply M u) = fieldInner (fieldApply (kerT M) v) u := by
  unfold fieldInner fieldApply kerT
  simp only [inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right]
  exact Finset.sum_comm

theorem field_inner_sub (u v w : A → Amb n) :
    fieldInner (u - v) w = fieldInner u w - fieldInner v w := by
  simp [fieldInner, inner_sub_left, Finset.sum_sub_distrib]

theorem field_inner_sub_right (u v w : A → Amb n) :
    fieldInner u (v - w) = fieldInner u v - fieldInner u w := by
  simp [fieldInner, inner_sub_right, Finset.sum_sub_distrib]

theorem field_inner_symm (u v : A → Amb n) :
    fieldInner u v = fieldInner v u :=
  Finset.sum_congr rfl fun _ _ => real_inner_comm _ _

/-- The finite row energy identity, including the two defect terms. -/
theorem energy_split (M : A → B → ℝ) (N : C → B → ℝ)
    (z : B → Amb n) (a : A → Amb n) :
    let Mz := fieldApply M z
    let Nz := fieldApply N z
    let U := fieldInner z (fieldApply (kerT M) a - z)
    let Z := fieldInner z (z - fieldApply (kerT M) Mz - fieldApply (kerT N) Nz) / 2
    let J := fieldInner Nz Nz / 2
    fieldInner a a / 2 =
      fieldInner z z / 2 + fieldInner (a-Mz) (a-Mz) / 2 + U + Z + J := by
  intro Mz Nz U Z J
  have hm (v : A → Amb n) : fieldInner z (fieldApply (kerT M) v) = fieldInner Mz v := by
    rw [field_inner_symm, ← field_adjoint, field_inner_symm]
  have hn : fieldInner z (fieldApply (kerT N) Nz) = fieldInner Nz Nz := by
    rw [field_inner_symm, ← field_adjoint, field_inner_symm]
  unfold U Z J
  simp only [field_inner_sub_right, field_inner_sub, hm, hn, field_inner_symm a Mz]
  ring

end SigmaModel.DriftFoldedJets
