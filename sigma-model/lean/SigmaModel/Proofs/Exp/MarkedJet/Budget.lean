module

public import SigmaModel.Proofs.Exp.MarkedJet.LocalJets
public import SigmaModel.Proofs.Obs.Energy.PrecisionSupport
public import SigmaModel.Proofs.Bg.Kernels.Algebra.KernelAlgebra

/-! # MarkedJet: regional absolute kernel budgets (L1566–L1576) -/

public section

namespace SigmaModel.MarkedJets

private theorem row_subtype_injective {G : Type} (S : Finset (EdgeOf G)) :
    Function.Injective (fun j : Fin 2 × S => ((j.1, (j.2 : EdgeOf G)) : RowOf G)) := by
  intro a b h
  change ((a.1, (a.2 : EdgeOf G)) : RowOf G) = (b.1, (b.2 : EdgeOf G)) at h
  exact Prod.ext (congrArg (fun p : RowOf G => p.1) h)
    (Subtype.ext (congrArg (fun p : RowOf G => p.2) h))

private theorem sum_subtype_injective {G H : Type} (S : Finset (EdgeOf G)) (T : Finset H) :
    Function.Injective
      (Sum.map (Prod.map id Subtype.val) Subtype.val : (Fin 2 × S) ⊕ T → RowOf G ⊕ H) := by
  intro a b h
  cases a <;> cases b
  · exact congrArg Sum.inl (row_subtype_injective S (Sum.inl.inj h))
  · cases h
  · cases h
  · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))

variable {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G')

theorem regional_budget {c R B : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R)
    (hg : X.g.IsLawful) (hT : X.T.IsCoarse X.g X.T') (hR' : R * X.g.side + R ≤ B)
    (hKer : X.O.IsBounded X.g c R) (hInv : X.O.IsCovariant X.g)
    (hex : X.O.IsExact unitStep unitStep X.S.c₀)
    {C : Lattice → Lattice → ℝ} {ε ε' : EdgeCoef} (hS : X.O.IsStep X.g C ε ε')
    (s : Finset G') : RegionalKernelBudget X s B := by
  obtain ⟨hr, hr'⟩ := root_budgets X hg hT hc hKer hS
  obtain ⟨hf, hb⟩ := isoM_budgets X hg hT hc hKer hInv hex hS
  have hn := isoN_budget X hc hKer hInv
  have hside : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  have hRB : R ≤ B := (le_add_of_nonneg_left (by positivity)).trans hR'
  have hRF : R / X.g.side ≤ B :=
    (div_le_self hR hside).trans hRB
  have hcF : R * X.g.side ≤ B := (le_add_of_nonneg_right hR).trans hR'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    exact (finite_row_budget hr' f Subtype.val Subtype.val_injective).trans hRB
  · intro f
    exact (finite_row_budget hr f Subtype.val Subtype.val_injective).trans hRB
  · rintro (ρ | Y)
    · exact (finite_row_budget hf (ρ.1, ρ.2) _ (row_subtype_injective (X.T'.bondsIn s))).trans hRF
    · exact (finite_row_budget hb Y _ (row_subtype_injective (X.T'.bondsIn s))).trans hRB
  · intro h
    exact (finite_row_budget hn (Sum.map (Prod.map id Subtype.val) Subtype.val h) _
      (row_subtype_injective (X.T'.bondsIn s))).trans hRB
  · intro j
    exact (finite_col_budget hf (j.1, j.2) _ (row_subtype_injective (X.edges s))).trans hcF
  · intro j
    exact (finite_col_budget hb (j.1, j.2) Subtype.val Subtype.val_injective).trans hRB
  · intro j
    rw [Fintype.sum_sum_type]
    exact (add_le_add
      (finite_col_budget hf (j.1, j.2) _ (row_subtype_injective (X.edges s)))
      (finite_col_budget hb (j.1, j.2) Subtype.val Subtype.val_injective)).trans hR'
  · intro j
    exact (finite_col_budget hn (j.1, j.2) _
      (sum_subtype_injective (X.T'.bondsIn s) (X.T'.plaquettesIn s))).trans hRB

end SigmaModel.MarkedJets
