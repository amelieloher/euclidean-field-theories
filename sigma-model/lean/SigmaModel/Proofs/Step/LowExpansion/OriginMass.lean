module

public import SigmaModel.Proofs.Step.LowExpansion.NumeratorJets
public import SigmaModel.Proofs.Step.FormalBounds.OriginWeights
public import SigmaModel.Proofs.Step.Taylor.FamilyTail

/-! Uniform masses for the weighted origin rows and old displacement terms (L2038). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical FormalBoundsEstimates PolynomialSums

theorem origin_mass_of_boundData (p : BoundParams) (hσ : ∀ q, 0 ≤ p.σ q) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ d : BoundData p, OriginMass d.I R := by
  obtain ⟨A,_,hA,_,hsite⟩ := uniform_siteWeight (p := p)
  obtain ⟨B,_,hB,_,hrow⟩ := uniform_rowWeight (p := p)
  obtain ⟨C,_,hC,_,hbond⟩ := uniform_bondWeight (p := p)
  obtain ⟨D,_,hD,_,hnormal⟩ := uniform_normalWeight (p := p)
  let R := max 1 (max (3*p.B) (max A (max B (max C D))))
  have hAR : A ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hBR : B ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hCR : C ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hDR : D ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  refine ⟨R,le_max_left _ _,fun d => ⟨?_,?_,?_,?_,?_⟩⟩
  · intro Y
    exact (hsite d Y).2.1.trans hAR
  · intro Y
    exact (hrow d Y).2.1.trans hBR
  · intro Y
    exact (hbond d Y).2.1.trans hCR
  · intro Y
    exact (hnormal d Y).2.1.trans hDR
  · intro q hq
    have h := ModelTaylorAux.family_tail_sum (t := 0) (hσ q)
      (d.I.poly q.1 q.2) (d.box q hq) (fun _ => True)
      (fun r _ => Finset.sum_nonneg fun _ _ => by positivity)
    exact (by simpa using h.2 : (∑' r, |d.I.poly q.1 q.2 r| * (1+|compensation r|)) ≤
      3*p.B).trans ((le_max_left _ _).trans (le_max_right _ _))

end SigmaModel.LowExpansionAux
