module

public import SigmaModel.Statements.Exp.Bulk
public import SigmaModel.Proofs.Exp.OutputSymmetry.Cover
public import SigmaModel.Proofs.Exp.OutputSymmetry.Geometry

/-! OutputSymmetry (L1092–L1093, L1749–L1753): the planes' weights and their logarithm
and joined cover transform by the same relabelings. -/

public section

namespace SigmaModel.OutputSymmetryTools

open Classical
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

private theorem output_map (X : StepOn 𝕜 n Lattice Lattice)
    (v : Lattice ≃ Lattice) (b : EdgeOf Lattice ≃ EdgeOf Lattice)
    (f : Lattice ≃ Lattice) (d : EdgeOf Lattice ≃ EdgeOf Lattice)
    (hp : X.T' = Periods.plane) (he : Endpoints Periods.plane v b)
    (h : ∀ C : Finset (StepLabel Lattice Lattice),
      (X.ValidSel (C.image (labelEquiv f d v b)) ↔ X.ValidSel C) ∧
      (X.ValidSel C → (∀ l ∈ C, ∀ o,
        X.supp (labelEquiv f d v b l) = (X.supp l).image v ∧
        X.anchor (labelEquiv f d v b l) (v o) = X.anchor l o) ∧
        ∀ V, X.selections.weight (C.image (labelEquiv f d v b)) V =
          X.selections.weight C (V ∘ v))) :
    ∀ o P E V, X.smoothOut (v o) (P.image v) (E.image b) V =
      X.smoothOut o P E (V ∘ v) ∧
      X.lowOut (v o) (P.image v) (E.image b) V = X.lowOut o P E (V ∘ v) ∧
      X.coverOut (P.image v) (E.image b) V = X.coverOut P E (V ∘ v) := by
  let e := labelEquiv f d v b
  have hr : Relabel X.selections X.T' v b e := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro C
      change X.ValidSel (C.map e.toEmbedding) ↔ X.ValidSel C
      simpa only [Finset.map_eq_image, Equiv.coe_toEmbedding] using (h C).1
    · intro C hc l hl
      change X.supp (e l) = (X.supp l).map v.toEmbedding
      simpa only [Finset.map_eq_image, Equiv.coe_toEmbedding] using
        ((h C).2 hc).1 l hl 0 |>.1
    · intro C hc l hl o
      exact ((h C).2 hc).1 l hl o |>.2
    · intro C hc V
      simpa only [Finset.map_eq_image, Equiv.coe_toEmbedding] using ((h C).2 hc).2 V
    · exact labelEquiv_outs f d v b
    · exact labelEquiv_order f d v b
    · rw [hp]
      exact bonds_map_of_endpoints he
    · rw [hp]
      exact diff_map_of_endpoints he
  intro o P E V
  have hP : P.image v = P.map v.toEmbedding := (Finset.map_eq_image v.toEmbedding P).symm
  have hE : E.image b = E.map b.toEmbedding := (Finset.map_eq_image b.toEmbedding E).symm
  rw [hP, hE]
  refine ⟨?_, ?_, coverOut_map hr X.u' P E V⟩
  · exact smoothPart_map hr (fun _ => True) (fun _ => Iff.rfl) X.u' o P E V
  · exact smoothPart_map hr (fun c => X.selections.tupleOrder c < 6)
      (fun c => by rw [tupleOrder_map hr c]) X.u' o P E V

end SigmaModel.OutputSymmetryTools

namespace SigmaModel

open OutputSymmetryTools
open Classical

/-- Symmetries of the output at L1092–L1093 and L1749–L1753, given the plane
symmetries of the selection weights. -/
theorem OutputSymmetry.proof_of (hT : WeightTranslation.Stmt)
    (hS : WeightSquareSymmetry.Stmt) : OutputSymmetry.Stmt := by
  intro n Cl hn hCl
  have ht := hT n Cl hn hCl
  have hs := hS n Cl hn hCl
  have hBoth := Uniformly.and (by omega : 2 ≤ n) ht hs
    (by
      intro m m' K K' X₀ _ _ _ hK hh 𝕜 inst X r δ κ hX hR hP hP' hi
      exact hh 𝕜 X r δ κ hX
        { hR with long := fun z hz hp =>
            (mul_le_mul_of_nonneg_right hK (by positivity)).trans (hR.long z hz hp) }
        hP hP' hi)
    (by
      intro m m' K K' X₀ _ _ _ hK hh 𝕜 inst X r δ κ hX hR hP hP' hi
      exact hh 𝕜 X r δ κ hX
        { hR with long := fun z hz hp =>
            (mul_le_mul_of_nonneg_right hK (by positivity)).trans (hR.long z hz hp) }
        hP hP' hi)
  apply hBoth.mono (by omega : 2 ≤ n)
  intro m K X₀ _ _ ⟨ht, hs⟩ 𝕜 inst X r δ κ hX hR hP hP' hi
  have htrans (a o : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) V :=
    output_map X (Equiv.addRight a) (edgeShift a) (Equiv.addRight (Matrix.mulVec X.g.mat a))
      (edgeShift (Matrix.mulVec X.g.mat a)) hP' (endpoints_shift a)
      (fun C => ht 𝕜 X r δ κ hX hR hP hP' hi C a) o P E V
  have hsq (c : Bool × Bool × Bool) (hc : c ∈ X.sym)
      (o : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) V :=
    output_map X (squareSite c) (squareBond c)
      ((squareSite c).trans (Equiv.addRight (centreShift X.g c)))
      ((squareBond c).trans (edgeShift (centreShift X.g c))) hP' (endpoints_square c)
      (fun C => hs 𝕜 X r δ κ hX hR hP hP' hi C c hc) o P E V
  exact ⟨⟨fun a o P E V => ⟨(htrans a o P E V).1, (htrans a o P E V).2.2⟩,
          fun c hc o P E V => ⟨(hsq c hc o P E V).1, (hsq c hc o P E V).2.2⟩⟩,
    ⟨fun a o P E V => (htrans a o P E V).2,
      fun c hc o P E V => (hsq c hc o P E V).2⟩⟩

end SigmaModel

