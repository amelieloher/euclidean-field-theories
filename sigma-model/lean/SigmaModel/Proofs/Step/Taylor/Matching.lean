module

public import SigmaModel.Proofs.Step.Exact.Match
public import SigmaModel.Proofs.Step.Symmetry.Symmetry
public import SigmaModel.Proofs.Step.WindowTail.Geometry
public import SigmaModel.Proofs.Step.LowKernels.Orders

/-! Matching and translation of the formal coefficients for ModelTaylor (L2081).
The adaptation of regular kernels follows sigma-model,
SigmaModel/Proofs/Step/LowKernels/Orders.lean. -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical StepSymmetry
open scoped Matrix

/-- Axis exchange of the root implies axis exchange of its form. -/
theorem root_form_swap {ε : EdgeCoef} {κ : Lattice → ℝ} {c₀ c B : ℝ}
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

/-- A regular step provides the adaptation witness used in the formal matching statements. -/
theorem adapted_of_regular {X : StepData} {Cl : StepClass} {n L : ℕ}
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

open LowKernelEstimates in
/-- Match both retained coefficients and move the origin of the evaluation. -/
theorem matching_at_regular {X : StepData} {Cl : StepClass} {n L : ℕ}
    {σ : ℕ → ℕ → ℝ} {a W Kc P H : ℝ} {k : ℕ}
    (h : X.IsRegular Cl n L σ a W Kc P H k) (hCl : Cl.IsValid) :
    let I := X.formalIn n
    let R := X.formalOut n
    I.second 0 = MvPowerSeries.C R.d₂ + R.α • I.energyCoef 2 +
      polySeries X.sym (R.poly 1 1) + polySeries X.sym (R.poly 1 2) ∧
    I.fourth 0 = MvPowerSeries.C R.d₄ + R.ζ • I.energyCoef 2 + R.α • I.energyCoef 4 +
      polySeries X.sym (R.poly 2 1) + polySeries X.sym (R.poly 2 2) +
      R.α • polySeries X.sym (R.poly 1 2) + polySeries X.sym (R.poly 2 3) ∧
    (∀ Y, Gram.IsMoved (· + Y) (I.second 0) (I.second Y) ∧
      Gram.IsMoved (· + Y) (I.fourth 0) (I.fourth Y)) := by
  obtain ⟨κ, C, ε, ε', hc₀, hO⟩ := adapted_of_regular h hCl
  have hM := FormalMatch.proof Cl X.g X.O X.sym κ C ε ε' hO n X.poly
    (positiveRates σ) a (positiveRates_pos σ) (coef_inBox h.coef)
  have hS := (FormalSymmetry.proof Cl X.g X.O X.sym κ C ε ε' hO n X.poly
    (positiveRates σ) a (positiveRates_pos σ) (coef_inBox h.coef)).1
    Lattice Lattice Periods.plane Periods.plane (WindowTail.plane_coarse X.g)
  rw [← hc₀] at hM hS
  refine ⟨hM.1, hM.2.1, fun Y => ?_⟩
  simpa only [zero_add, StepData.formalIn] using
    And.intro (hS 0 Y).1 (hS 0 Y).2.1

end SigmaModel.ModelTaylorAux
