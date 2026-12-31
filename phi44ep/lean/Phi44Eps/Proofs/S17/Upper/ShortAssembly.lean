module

public import Phi44Eps.Proofs.S17.Upper.FastEstimate
public import Phi44Eps.Proofs.S17.Upper.Weighted

/-! # Combining the near and far sites in a cell

The estimates at lines 7433–7440 combine by splitting the weighted squared
gradient over the two sets of sites, and applying the derivative formula
at line 7428. The constants are left explicit in these inequalities.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Upper

variable {M : ObsModel}

/-- The two site contributions for the fast part, with the second and
fourth moments in ordinary form. -/
theorem fast_sites_bound (ha : M.IsAdmissible) {R s : ℝ} (hs : M.s₀ < s) (hsR : s ≤ R)
    (h b : M.Fld) {κ : ℝ} (hκ : 0 < κ) (x₀ : TorusSite M.N)
    {C D Λ l B₂ B₄ Bfar : ℝ} (hC : 0 ≤ C) (hB₄ : 0 ≤ B₄)
    (hgrad : ∀ q (F : M.Fld × M.Fld → ℝ), MemLp F 2 (M.fieldEtaLaw (.ofReal s) q) →
      sqNorm (M.smooth s *ᵥ M.meanGradPair (.ofReal s) F q) ≤ C * s ^ M.α * Var[F; M.fieldEtaLaw (.ofReal s) q])
    (hnear : ∀ (F : M.Fld → ℝ) (f : M.Fld → M.Fld), Measurable F → Measurable f →
      (∀ q, ENNReal.ofReal (sqNorm (f q)) ≤ ENNReal.ofReal (C * s ^ M.α) * ∫⁻ η, ENNReal.ofReal (F η ^ 2) ∂M.obsLaw M.s₀ (.ofReal s) q) →
      M.weightedSqOn {x | torusNorm (x - x₀) ≤ l * R} R h x₀ s f ≤
        ENNReal.ofReal (D * l ^ 9 * s ^ M.α) *
          (ENNReal.ofReal (Λ ^ 2) * ∫⁻ η, ENNReal.ofReal (F η ^ 2) ∂M.obsLaw M.s₀ (.ofReal R) h +
            ENNReal.ofReal (Real.exp (-Λ)) * (∫⁻ η, ENNReal.ofReal (F η ^ 4) ∂M.obsLaw M.s₀ (.ofReal R) h) ^ (1 / 2 : ℝ)))
    (hfar : M.weightedSqOn {x | l * R < torusNorm (x - x₀)} R h x₀ s (fun q => M.smooth s *ᵥ M.meanGrad (.ofReal s) (M.fast (.ofReal R) h κ b) q) ≤ ENNReal.ofReal Bfar)
    (hsecond : ∫ η, M.fast (.ofReal R) h κ b η ^ 2 ∂M.etaLaw (.ofReal R) h ≤ B₂)
    (hfourth : eLpNorm (M.centred (.ofReal R) h b) 4 (M.etaLaw (.ofReal R) h) ≤ ENNReal.ofReal B₄) :
    M.weightedSq R h x₀ s (fun q => M.smooth s *ᵥ M.meanGrad (.ofReal s) (M.fast (.ofReal R) h κ b) q) ≤
      ENNReal.ofReal (D * l ^ 9 * s ^ M.α) *
        (ENNReal.ofReal (Λ ^ 2) * ENNReal.ofReal B₂ + ENNReal.ofReal (Real.exp (-Λ)) * ENNReal.ofReal (4 * B₄ ^ 2)) + ENNReal.ofReal Bfar := by
  let Y := M.fast (.ofReal R) h κ b
  let f := fun q => M.smooth s *ᵥ M.meanGrad (.ofReal s) Y q
  let S : Set (TorusSite M.N) := {x | torusNorm (x - x₀) ≤ l * R}
  have hf := measurable_smooth_meanGrad s Y
  have hY := measurable_fast (.ofReal R) h b κ
  have hs0 := ha.s₀_pos.trans hs
  have hN := hnear Y f hY hf (fast_pointwise ha hs hsR h b hκ hC hgrad)
  have h2 := fast_square ha (hs.trans_le hsR) h b κ
  have h4 := fast_fourth ha (hs.trans_le hsR) h b hκ hB₄ hfourth
  have hN' : M.weightedSqOn S R h x₀ s f ≤
      ENNReal.ofReal (D * l ^ 9 * s ^ M.α) *
        (ENNReal.ofReal (Λ ^ 2) * ENNReal.ofReal B₂ + ENNReal.ofReal (Real.exp (-Λ)) * ENNReal.ofReal (4 * B₄ ^ 2)) := by
    rw [h2] at hN
    exact hN.trans (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hsecond)) (mul_le_mul' le_rfl h4)))
  have e : Sᶜ = {x | l * R < torusNorm (x - x₀)} := by ext x; simp [S, not_le]
  rw [weighted_sites_split hs0.le h x₀ S hf, e]
  exact add_le_add hN' hfar

/-- The contribution of a cell's remainder is bounded by the static
part and the rescaled fast part. This is the combination in Step 3. -/
theorem short_cell_bound (ha : M.IsAdmissible) (J : JunctionConstants) (T : ℝ) {κ s : ℝ}
    (hκ : 0 < κ) (hs : M.s₀ < s) (hsR : s ≤ M.farLength J T κ) (h u : M.Fld) (x₀ : TorusSite M.N)
    {A B : ℝ≥0∞}
    (hstatic : M.weightedSq (M.farLength J T κ) h x₀ s
      (fun q => M.smooth s *ᵥ (M.covAt (.ofReal s) q *ᵥ (M.smooth (M.farLength J T κ) *ᵥ u))) ≤ A)
    (hfast : M.weightedSq (M.farLength J T κ) h x₀ s
      (fun q => M.smooth s *ᵥ M.meanGrad (.ofReal s)
        (M.fast (.ofReal (M.farLength J T κ)) h κ (M.smooth (M.midLength J T κ) *ᵥ M.cellWave J T κ u)) q) ≤ B) :
    M.weightedSq (M.farLength J T κ) h x₀ s (fun q => M.smooth s *ᵥ M.meanGrad (.ofReal s) (M.cellRemainder J T κ h u) q) ≤
      2 * (ENNReal.ofReal ((M.length (.ofReal T) κ ^ (-M.α)) ^ 2) * B + A) := by
  let R := M.farLength J T κ
  let b := M.smooth (M.midLength J T κ) *ᵥ M.cellWave J T κ u
  let Y := M.fast (.ofReal R) h κ b
  let c := M.length (.ofReal T) κ ^ (-M.α)
  let f : M.Fld → M.Fld := fun q => M.smooth s *ᵥ M.meanGrad (.ofReal s) Y q
  let g : M.Fld → M.Fld := fun q => M.smooth s *ᵥ (M.covAt (.ofReal s) q *ᵥ (M.smooth R *ᵥ u))
  have e : (fun q => M.smooth s *ᵥ M.meanGrad (.ofReal s) (M.cellRemainder J T κ h u) q) = fun q => (-c) • f q + g q := by
    funext q
    rw [(cellDerivative ha J T hκ hs hsR h u).2 q, Matrix.mulVec_sub, Matrix.mulVec_smul]
    change g q - c • f q = _
    rw [neg_smul, sub_eq_add_neg, add_comm]
  have hf : Measurable (fun q => (-c) • f q) := by
    convert (measurable_smooth_meanGrad s Y).const_smul (-c) using 1
  rw [e]
  refine (weighted_add (R := R) (ha.s₀_pos.trans hs).le h x₀ hf).trans ?_
  rw [weighted_smul, neg_sq]
  exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hfast) hstatic)

end Phi44Eps.Proofs.Upper
