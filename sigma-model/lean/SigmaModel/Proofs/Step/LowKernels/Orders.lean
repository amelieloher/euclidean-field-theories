module

public import SigmaModel.Statements.Step.LowExpansionAssembly
public import SigmaModel.Proofs.Step.Symmetry.Square

/-! Recover the exact formal orders from a regular step (L1949–L1960, L2061). -/

public section

namespace SigmaModel.LowKernelEstimates

open Classical StepSymmetry
open scoped Matrix

private theorem root_form_swap {ε : EdgeCoef} {κ : Lattice → ℝ} {c₀ c B : ℝ}
    (hε : ε.IsRoot κ c₀ c B) (hs : ε.swap = ε) (x : Lattice) :
    κ (swapAxes x) = κ x := by
  have hG := swapEdges.grad_move
  have hE := swap_root hs
  have hD := kernel_mul_move hE hG swapEdges.sign_sq
  have h1 := kernel_mul_move (kernel_transpose_move hG) hG swapEdges.sign_sq 0 x
  have h2 := kernel_mul_move (kernel_transpose_move hD) hD swapEdges.sign_sq 0 x
  have he := hε.form (swapAxes 0) (swapAxes x)
  have h0 := hε.form 0 x
  change kerMul (kerT (gradKer unitStep)) (gradKer unitStep) (swapAxes 0) (swapAxes x) =
    1 * 1 * kerMul (kerT (gradKer unitStep)) (gradKer unitStep) 0 x at h1
  change kerMul (kerT (kerMul (edgeKer ε) (gradKer unitStep)))
    (kerMul (edgeKer ε) (gradKer unitStep)) (swapAxes 0) (swapAxes x) =
      1 * 1 * kerMul (kerT (kerMul (edgeKer ε) (gradKer unitStep)))
        (kerMul (edgeKer ε) (gradKer unitStep)) 0 x at h2
  rw [h1, h2] at he
  simp only [one_mul] at he
  have h := he.symm.trans h0
  simpa [convKer, swapAxes] using h

private theorem step_adapted {X : StepData} {Cl : StepClass} {n L : ℕ}
    {σ : ℕ → ℕ → ℝ} {a W Kc P H : ℝ} {k : ℕ}
    (h : X.IsRegular Cl n L σ a W Kc P H k) (hCl : Cl.IsValid) :
    ∃ (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ) (ε ε' : EdgeCoef),
      X.S.c₀ = Cl.c₀ ∧ X.O.IsAdapted Cl X.g X.sym κ C ε ε' := by
  obtain ⟨ε, κ, C, hS, hO, hs⟩ := h.kernels
  refine ⟨κ, C, ε X.lvl, ε (X.lvl + 1), ?_, ⟨hCl, hO, ?_⟩⟩
  · rw [hS]
    rfl
  · rcases h.sym with hsym | hsym
    · obtain ⟨hg, hswap, hε, hε'⟩ := hs hsym
      exact Or.inr ⟨hsym, hg, root_form_swap hO.root hε, hε, hε', hswap⟩
    · exact Or.inl hsym

/-- Extend the rates outside the five input degrees, where no coefficient bound is required. -/
noncomputable def positiveRates (σ : ℕ → ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  if 0 < σ p.1 p.2 then σ p.1 p.2 else 1

theorem positiveRates_pos (σ : ℕ → ℕ → ℝ) (p : ℕ × ℕ) : 0 < positiveRates σ p := by
  unfold positiveRates
  split <;> positivity

theorem coef_inBox {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {B : ℝ} (h : CoefBound a σ B) :
    InBox (positiveRates σ) (fun _ => B) a := by
  intro p hp
  have ha := h p hp
  simpa only [positiveRates, ite_eq_left ha.1, FamilyLe, pairWeight] using ha.2

/-- Exact coefficient identities at every regular step, with no change to the input families. -/
theorem orders_at (hOrders : FormalOrders.Stmt) {X : StepData} {Cl : StepClass} {n L : ℕ}
    {σ : ℕ → ℕ → ℝ} {a W Kc P H : ℝ} {k : ℕ}
    (h : X.IsRegular Cl n L σ a W Kc P H k) (hCl : Cl.IsValid) (Y : Lattice) :
    ∀ j < 6, (X.formalIn n).lowCoef j Y =
      if j = 2 then (X.formalIn n).second Y else if j = 4 then (X.formalIn n).fourth Y else 0 := by
  obtain ⟨κ, C, ε, ε', hc₀, hO⟩ := step_adapted h hCl
  have he := hOrders Cl X.g X.O X.sym κ C ε ε' hO n X.poly
    (positiveRates σ) a (positiveRates_pos σ) (coef_inBox h.coef) Lattice Lattice
    Periods.plane Periods.plane (by
      intro x
      change x = 0 ↔ ∃ Y : Lattice, Y = 0 ∧ x = X.g.mat *ᵥ Y
      constructor
      · intro hx
        exact ⟨0, rfl, by simp [hx]⟩
      · rintro ⟨Y, rfl, hx⟩
        simpa using hx) Y
  rw [← hc₀] at he
  intro j hj
  have h := he.2.2.2.2
  by_cases h2 : j = 2
  · simpa [h2, StepData.formalIn] using h.2.1
  by_cases h4 : j = 4
  · simpa [h4, h2, StepData.formalIn] using h.2.2.1
  have hj' : j ∈ ({0, 1, 3, 5} : Finset ℕ) := by
    simp
    omega
  simpa [h2, h4, StepData.formalIn] using h.1 j hj'

end SigmaModel.LowKernelEstimates
