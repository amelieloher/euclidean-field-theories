module

public import SigmaModel.Proofs.Step.Symmetry.Relabel

/-! Evaluation under output relabeling for ModelTaylor (L2081, e.step.match). -/

public section

namespace SigmaModel

open StepSymmetry

/-- Moving output labels in a Gram series is equivalent to moving its evaluation field.
The reindexing is valid even for the totalized sum, since it is a bijection. -/
theorem Gram.IsMoved.eval_eq {X X' : Type} {n : ℕ} (f : X' ≃ X')
    {F H : Gram X X'} (h : F.IsMoved f H) (φ : Leg X X' → Amb n) :
    H.eval φ = F.eval (φ ∘ Leg.mapOut f) := by
  let e := letterEquiv (Equiv.refl X) f
  have hleg : (legEquiv (Equiv.refl X) f : Leg X X' → Leg X X') =
      Leg.mapOut f := by
    funext a
    cases a <;> rfl
  have he : (e : Sym2 (Leg X X') → Sym2 (Leg X X')) =
      Sym2.map (Leg.mapOut f) := by
    change Sym2.map (legEquiv (Equiv.refl X) f) = _
    rw [hleg]
  let E := Finsupp.equivCongrLeft (M := ℕ) e
  have hmono (m : Sym2 (Leg X X') →₀ ℕ) :
      E m = m.mapDomain (Sym2.map (Leg.mapOut f)) := by
    change Finsupp.equivMapDomain e m = _
    rw [Finsupp.equivMapDomain_eq_mapDomain, he]
  unfold Gram.eval
  rw [← E.tsum_eq (fun m => MvPowerSeries.coeff m H *
    m.prod (fun s k => letterEval φ s ^ k))]
  apply tsum_congr
  intro m
  rw [show MvPowerSeries.coeff (E m) H = MvPowerSeries.coeff m F by
    rw [hmono]; exact h m]
  congr 1
  change (Finsupp.equivMapDomain e m).prod _ = _
  rw [Finsupp.prod_equivMapDomain]
  apply Finsupp.prod_congr
  intro s hs
  rw [he]
  induction s using Sym2.inductionOn with
  | _ a b => rfl

end SigmaModel
