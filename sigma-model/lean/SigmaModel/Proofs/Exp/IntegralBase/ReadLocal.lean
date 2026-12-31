module

public import SigmaModel.Proofs.Exp.IntegralBase.PhysicalLocal

/-! Dependence on the finite input read set in SelectionIntegralBase, L1494–L1505. -/

public section

namespace SigmaModel.IntegralBase

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

open Classical in
theorem integrand_input_local (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (havg : X.O.avg = X.g.avg)
    (hM : 2 * (cutRange X.M : ℝ) + X.g.side + 1 ≤ X.M)
    (hR : 0 < X.S.rStar) (hu : 0 < X.u)
    (hmask : X.S.rStar * Real.log (2 / X.u) + 1 ≤ X.M)
    (hsym : X.sym = Finset.univ ∨ X.sym = turnCodes)
    {r : ℕ} {δ κ : ℝ} (hF : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hK : X.K.IsRegular X.T X.M X.u 32 κ)
    (B : Finset G') (C : Finset (StepLabel G G')) (hB : ∀ l ∈ C, X.supp l ⊆ B)
    (A : G' → Option Lattice) (hA : ∀ Y k, A Y = some k → k ∈ X.g.block)
    (V : Config G' n) :
    DependsOn (X.integrand B C V A)
      ((readSites X B C ∪ X.fixed B (StepOn.patternOf C) : Finset G) : Set G) := by
  intro q' q he
  let s : StepState n G G' := ⟨B,StepOn.patternOf C,V,q⟩
  have hphys : AgreePhysical X C s q' := by
    intro x hx
    apply he
    rcases Finset.mem_union.mp hx with hp | hf
    · exact Finset.mem_union_left _ (physical_subset_read X B C hp)
    · exact Finset.mem_union_right _ hf
  have hside : X.g.side ≤ X.M := by
    exact_mod_cast (show (X.g.side : ℝ) ≤ X.M by
      linarith [Nat.cast_nonneg (α:=ℝ) (cutRange X.M)])
  let act := (X.edges B).filter fun e => StepLabel.fineMark e true ∈ C
  have hmarked : X.marked {s with q := q'} act A = X.marked s act A :=
    marked_q_congr X s q' hg hc havg act A hA hR hu hM hmask
      (agree_fixed X C s q' hphys)
      (agree_mark X C s q' hg hc hside rfl hB hphys)
  have hfactor (l : StepLabel G G') (hl : l ∈ C) :
      X.factor {s with q := q'} l = X.factor s l := by
    by_cases hchart : ∃ o, l = .chart o
    · obtain ⟨o,rfl⟩ := hchart
      have ht : (∏ x ∈ chartSites X B s.m o, X.cutA (X.turnSq V q' x)) =
          ∏ x ∈ chartSites X B s.m o, X.cutA (X.turnSq V q x) := by
        apply Finset.prod_congr rfl
        intro x hx
        have hx' : x ∈ readSites X B C := by
          apply Finset.mem_union_right
          exact Finset.mem_biUnion.mpr ⟨.chart o,hl,hx⟩
        simp only [StepOn.turnSq,he x (Finset.mem_union_left _ hx')]
      exact congrArg (fun t : ℝ => ((t - 1 : ℝ) : 𝕜)) ht
    · exact nonchart_factor_q_congr X C s q' hg hc rfl hB hphys havg hM hR hu hmask hsym
        hF hK l hl (fun o hh => hchart ⟨o,hh⟩)
  change (X.marked {s with q := q'} act A : 𝕜) * ∏ l ∈ C, X.factor {s with q := q'} l =
    (X.marked s act A : 𝕜) * ∏ l ∈ C, X.factor s l
  rw [hmarked]
  exact congrArg ((X.marked s act A : 𝕜) * ·) (Finset.prod_congr rfl hfactor)

end SigmaModel.IntegralBase

