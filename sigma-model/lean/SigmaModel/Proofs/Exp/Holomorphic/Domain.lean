module

public import SigmaModel.Proofs.Exp.Holomorphic.Integral
public import SigmaModel.Statements.Exp.Terms
public import SigmaModel.Statements.Exp.Scales

/-! Common factor bounds for HolomorphicOutput at L1435, L1481–L1486 and L7030. -/

public section

namespace SigmaModel.HolomorphicOutputAux

open Bg.Polymer IntegrandBounded

/-- The uniform thresholds of the matrix domain leave the cutoffs in the principal chart. -/
theorem factorDomain_uniform (hMatrix : MatrixWalkConvergence.Stmt) (hLarge : LargeStep.Stmt)
    (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    ForDiskSteps n Cl fun _ _ _ _ _ X => 0 < X.u ∧ FactorDomain X := by
  classical
  obtain ⟨m, L₀, P₀, hM⟩ := hMatrix n Cl hn hCl
  obtain ⟨P₁, hS⟩ := hLarge n 1 Cl hn
  refine ⟨m, max L₀ 2, max P₀ P₁, ?_⟩
  intro L hL σ a
  obtain ⟨W₀, hW₀, hM⟩ := hM L ((le_max_left _ _).trans hL) σ a
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, hM⟩ := hM W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, hM⟩ := hM Kc hKc
  refine ⟨K, hK, fun P hP => ?_⟩
  obtain ⟨H₀, hM⟩ := hM P ((le_max_left _ _).trans hP)
  let J := max 1 (8 * Kc)
  obtain ⟨H₁, hS⟩ := hS P ((le_max_right _ _).trans hP) L
    ((le_max_right _ _).trans hL) J (le_max_left _ _)
  refine ⟨max H₀ H₁, ?_⟩
  intro H hH k hk X₀ hX 𝕜 _ G G' _ _ X r δ κ heq hreg
  subst X₀
  have hwalk := hM H ((le_max_left _ _).trans hH) k hk X.toStepData hX
    𝕜 G G' X r δ κ rfl hreg
  have hs := hS H ((le_max_right _ _).trans hH) σ a W Kc k hk X.toStepData hX
  have hu := hs.ratioU.1
  have hKcpos : 0 < X.Kc := by rw [hX.scaleK]; linarith [hK₀.trans hKc]
  have hsmall : X.Kc * X.u ≤ 1 / 4 := by
    have hp : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X.M]
    have hg : 0 ≤ X.eps := by unfold StepData.eps; positivity
    have hJ : 8 * X.Kc ≤ J := by rw [hX.scaleK]; exact le_max_right _ _
    have h1 := hs.small
    rw [pow_one] at h1
    have h2 : 8 * X.Kc * X.eps * X.p ≤ 1 := by
      calc
        _ = (8 * X.Kc) * X.p * X.eps := by ring
        _ ≤ J * X.big * X.eps := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hJ hp (zero_le_one.trans hs.one_le_p) (by dsimp [J]; positivity)) hg
        _ ≤ 1 := h1
    have h3 := mul_le_mul_of_nonneg_left hs.window.2 hKcpos.le
    nlinarith
  have hKu := mul_pos hKcpos hu
  obtain ⟨_, _, _, _, hO, _⟩ := hX.kernels
  refine ⟨hu, ?_⟩
  unfold FactorDomain
  intro C B V hB hg
  let m := StepOn.patternOf C
  constructor
  · intro l hl
    have hlB : X.supp l ⊆ B := fun x hx => hB (Finset.mem_biUnion.mpr ⟨l, hl, hx⟩)
    exact bm_other_factor X B m V hreg hX.coef hCl.c_pos.le hO.bounded.root hKu hu hsmall
      (fun o P hS hgood R hR x b => hwalk ⟨B, m, V, X.parent V⟩ o P hS hgood R hR x b)
      l hlB (hg l hl)
  · intro A
    exact bm_marked X B m V hKu hsmall _ A

end SigmaModel.HolomorphicOutputAux
