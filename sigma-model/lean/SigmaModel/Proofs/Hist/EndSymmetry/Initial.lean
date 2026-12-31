module

public import SigmaModel.Statements.Hist.DataSymmetry
public import SigmaModel.Proofs.Hist.EndSymmetry.Action

/-!
# HistoryInitialSymmetry: the first stage has all symmetries of the torus (P2:L1864, L2993)

The labels of the first stage are the bonds and the sites. A symmetry of the torus permutes
both and keeps the prescribed passes (P2:L1493–1506), so `EndpointSymmetric` gives the
homeomorphisms of the marks required by `Hist.StepSymmetry.Valid`.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.HistEndSymmetry

namespace SigmaModel

theorem HistoryInitialSymmetry.proof : HistoryInitialSymmetry.Stmt := by
  intro n _ t _ k D b B _ _ R _ _ rules hfam hsym E budget cap σ hσ d
  obtain ⟨β, hβ⟩ := exists_induces hσ
  let label : InitialLabel R ≃ InitialLabel R := Equiv.sumCongr β σ
  have hpatch : ∀ j : InitialLabel R,
      initialPatch t (label j) = (initialPatch t j).map σ.toEmbedding := by
    rintro (e | x)
    · exact pair_act hβ e
    · exact ball_act hσ x (t.rcut + 1)
  have hpass : ∀ (j : InitialLabel R) (q : Config (Site R R) n),
      t.initialPass b (q ∘ σ.symm) (label j) = t.initialPass b q j := by
    intro j q
    rcases j with e | x
    · change Real.exp (-b * t.ζ * t.B t.δ (chord (q ∘ σ.symm) (β e))) =
        Real.exp (-b * t.ζ * t.B t.δ (chord q e))
      rw [chord_act hβ]
    · exact cutoff_act hσ t q x
  have h := fun j => hsym σ hσ j (label j) (hpatch j) (fun r => hpass j r.1)
  choose h1 h2 e he _ h3 using h
  have hborel : ∀ j, BorelSpace (rules j).Mark := fun j => (hfam.2.1 j).1.2.1
  let S : StepSymmetry d :=
    { block := σ
      fine := σ
      observation := Equiv.refl Empty
      label := label
      mark := fun j =>
        have := hborel j
        have := hborel (label j)
        (e j).toMeasurableEquiv }
  refine ⟨S, ⟨fun _ => rfl, fun y => y.elim, fun j => ⟨h1 j, h2 j, he j⟩,
    fun _ => Iff.rfl, ?_, ?_, ?_, fun _ y => y.elim, ?_⟩, rfl, rfl⟩
  · intro r
    change Ecut t.rate r.1 < 8 * t.T ↔ Ecut t.rate (r.1 ∘ σ.symm) < 8 * t.T
    rw [Ecut_act hσ]
  · intro r _
    change torusEnergy b (r.1 ∘ σ.symm) / b = torusEnergy b r.1 / b
    rw [torusEnergy_act hσ]
  · intro _ x
    exact ⟨rfl, (Finset.map_singleton σ.toEmbedding x).symm⟩
  · intro j r
    exact ⟨(h3 j r).1, fun mark => ⟨((h3 j r).2 mark).1, ((h3 j r).2 mark).2.1⟩⟩

end SigmaModel
