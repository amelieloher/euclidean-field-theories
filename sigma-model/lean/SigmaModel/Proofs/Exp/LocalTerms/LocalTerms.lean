module

public import SigmaModel.Proofs.Exp.LocalTerms.Bound

/-! # LocalTerms (L1592–L1596).
The fourth-order row and energy estimates, stationary squares and graph Jacobian give
a local exponent of order two. The widened single-anchor support has bounded load.
-/

public section

namespace SigmaModel

open ExpLocalTerms ObsLoads SquareNormal

theorem LocalTerms.proof_of (hLarge : LargeStep.Stmt) (hSquare : SquareError.Stmt)
    (hFar : FarBounds.Stmt) (hTerms : TermsSmall.Stmt) : LocalTerms.Stmt := by
  intro n Cl t hn hCl ht
  obtain ⟨m, L₀, P₀, h⟩ := common_inputs hSquare hFar hTerms n Cl hn hCl
  obtain ⟨P₁, hlarge⟩ := hLarge n 2 Cl hn
  obtain ⟨C, hC, hrelative⟩ := relative_spin_bound n
  obtain ⟨J, hJ, hlog⟩ := log_near_one_jet
  refine ⟨2 * m + 6, max 2 L₀, max P₀ P₁, fun L hL σ a => ?_⟩
  obtain ⟨W₀, hW₀, h⟩ := h L ((le_max_right _ _).trans hL) σ a
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, h⟩ := h W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, h⟩ := h Kc hKc
  have hc : 1 ≤ Kc := hK₀.trans hKc
  let D : ℕ := max (ObsEnergy.blockBox L).card (ObsEnergy.blockBox (5 * L)).card
  let R : ℝ := 2 ^ 8 * 9 ^ 16
  let K' : ℝ := max K (max 16 (max (10 * (5 * L + 1))
    (16 * (9 ^ 8 * (R * (C * (3 * Kc + 2)) ^ 2)))))
  let K'' := max K' (localSiteCoefficient t D K' C J Kc)
  have hKK' : K ≤ K' := le_max_left _ _
  have hK16 : 16 ≤ K' := (le_max_left _ _).trans (le_max_right _ _)
  have hK' : 1 ≤ K' := hK.trans hKK'
  refine ⟨K'', hK'.trans (le_max_left _ _), fun P hP => ?_⟩
  obtain ⟨H₀, h⟩ := h P ((le_max_left _ _).trans hP)
  obtain ⟨H₁, hlarge⟩ := hlarge P ((le_max_right _ _).trans hP) L
    ((le_max_left _ _).trans hL) K' hK'
  refine ⟨max H₀ H₁, fun H hH k hk X₀ hX₀ => ?_⟩
  have hs := hlarge H ((le_max_right _ _).trans hH) σ a W Kc k hk X₀ hX₀
  have hi := h H ((le_max_left _ _).trans hH) k hk X₀ hX₀
  obtain ⟨ε, b, c, _, hreg, _⟩ := hX₀.kernels
  intro 𝕜 _ G G' _ _ X r δ κ he hR
  have hg : X.g.IsLawful := he.symm ▸ hreg.grid.lawful
  have hside : X.g.side = L ∨ X.g.side = 5 * L := he.symm ▸ hX₀.side
  have hKcX : X.Kc = Kc := he.symm ▸ hX₀.scaleK
  have hscale : X.toStepData.IsLarge 2 K' := he.symm ▸ hs
  have hi' := hi 𝕜 G G' X r δ κ he (hR.mono (hKK'.trans (le_max_left _ _)))
  have hInput : LocalInputs X m K' := hi'.mono X hscale.normal.big le_rfl hK hKK'
  have hD : X.g.block.card ≤ D := by
    have hh := ObsEnergy.block_card_le hg
    rw [Fintype.card_coe] at hh
    rcases hside with h | h <;> rw [h] at hh
    · exact hh.trans (le_max_left _ _)
    · exact hh.trans (le_max_right _ _)
  have hside' : (X.g.side : ℝ) ≤ 5 * L := by
    rcases hside with h | h
    · rw [h]; linarith
    · rw [h]; push_cast; exact le_rfl
  have hKgeom : 10 * (X.g.side + 1 : ℝ) ≤ K' := by
    refine le_trans ?_ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    linarith
  have hKjac : 16 * ((9 : ℝ) ^ 8 * (R * (C * (3 * X.Kc + 2)) ^ 2)) ≤ K' := by
    rw [hKcX]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨w, hw, hsite⟩ := local_bound X hg hR.coarse hR.order hK16 hC hJ ht hKgeom
    (hKcX.symm ▸ hc) hscale hKjac hD hrelative (hlog G' n) hInput
  refine ⟨w, hw, fun y Y hY => (hsite y Y hY).trans ?_⟩
  rw [hKcX]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg
      (zero_le_one.trans hscale.normal.big) _)) (sq_nonneg _)

end SigmaModel
