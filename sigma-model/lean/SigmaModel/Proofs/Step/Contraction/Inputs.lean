module

public import SigmaModel.Proofs.Step.Contraction.Norm
public import SigmaModel.Statements.Exp.Scales

/-! Specialization of the regular-step inputs to the contraction budgets, L1808–L1813. -/

public section

namespace SigmaModel.Contraction

open Classical

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G'] {n : ℕ}
  {X : StepOn 𝕜 n G G'} {r : ℕ} {δ C : ℝ} {m : ℕ}

noncomputable def mkInput [Nonempty (Sph n)]
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hu : 0 < X.u) (hu' : 0 < X.u')
    (hF : X.F.IsRegular X.T r X.M X.u 32 δ) (hs : SinglesEq X)
    (hl : ∀ (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
      (f : Config G n → 𝕜) (N : ℝ), X.T.IsTermAt r X.u x Q E f N →
        X.T'.SmoothLe r X.u' (X.T.blockOf X.g X.T' x) (X.T'.bondsIn (X.regionOf x Q))
          (X.moved x Q E f Set.univ) (C * (1 + X.T.load X.M Q : ℝ)^m * N)) :
    InputBudget X r δ C m := by
  let N := Classical.choose hF.bound
  have hN := Classical.choose_spec hF.bound
  refine ⟨hg, hc, hu, hu', hF, N, fun x Q E => (hN.1 x Q E).nonneg hu,
    hN.1, hN.2, hs, ?_⟩
  intro x k hk
  exact hl x k.1 k.2 _ _ (key_term X hF hN.1 hk)

theorem mkLong {Csize Cproj s A : ℝ} (I : InputBudget X r δ C m)
    (hCsize : 0 < Csize) (hs : 0 ≤ s) (hA : 0 ≤ A)
    (hScale : X.toStepData.IsLarge 0 20)
    (hside : (16 * (40 + 4 * Csize)) ^ 2 ≤ (X.g.side : ℝ))
    (hsproj : s * Cproj ≤ X.g.side)
    (hSize : ∀ Q : Finset G, 1 ≤ X.T.load X.M Q ∧
      ∀ x ∈ Q, ∀ y ∈ Q, (X.T.graphDist x y : ℝ) ≤ Csize * X.M * X.T.load X.M Q)
    (hProj : ∀ x (Q : Finset G), x ∈ Q →
      (X.T'.load X.M' (X.regionOf x Q) : ℝ) ≤ Cproj * (1 + X.T.load X.M Q / X.g.side))
    (hWeight : ∀ (ℓ h t : ℝ), 1 ≤ ℓ → s * Cproj ≤ ℓ →
      1 ≤ h → ℓ ^ (1 / 4 : ℝ) < h → t ≤ Cproj * (1 + h / ℓ) →
      Real.exp (s * t) * (C * (1 + h) ^ m) ≤ A / ℓ ^ 4 * Real.exp (32 * h)) :
    LongBudget X C m s A := by
  have hm' : (20 : ℝ) ≤ X.M' := hScale.range.2
  have hMM : (X.M : ℝ) ≤ 2 * X.M' := hScale.ratioM.2
  have hℓ : (1 : ℝ) ≤ X.g.side := by exact_mod_cast I.lawful.side_pos
  refine ⟨hs, hA, I.lawful.side_pos, ?_, ?_⟩
  · intro x k hk hl
    exact region_subset_ball X hCsize I.lawful I.coarse hm' hMM x k.1
      ((hSize k.1).2 x (hk.2.1 hk.1)) hside hl
  · intro x k hk hl
    exact hWeight _ _ _ hℓ hsproj (by exact_mod_cast (hSize k.1).1) hl
      (hProj x k.1 (hk.2.1 hk.1))

end SigmaModel.Contraction
