module

public import KPZ.Proofs.Sec09a.Room.Neighbour
public import KPZ.Proofs.Sec09a.Room.Placement
public import KPZ.Proofs.Sec09a.Room.Geometry

/-!
# The ideal exterior at a fixed offset

The comparison uses the sampled coarse outer squares and the translated
sampled fine left square (Step 2 of the proof of Lemma 9.15).
-/

namespace KPZ.Room

/-- The two profiles restricted to the sampled coarse outer squares and
the translate of the sampled fine left square. -/
@[expose] public noncomputable def idealExterior {Ω : Type} [MeasurableSpace Ω]
    (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace ⊤ → Ω → ℝ)
    (N k s t : ℕ) (i₁ i₂ : ℤ) (test : ℕ → Plane × Plane) (e : Plane) (p : Ω × Path) : ℝ :=
  let c := dyadicCenter i₁ (leftIndices k t i₁ i₂ p).2 + e
  neighbourProfile η d v ξ (leftNeighbour k t) test
    (dyadicCenter i₂ (leftIndices k t i₁ i₂ p).1.1) c p.1 p.1 +
  neighbourProfile η d v ξ (rightNeighbour N k s t) test
    (dyadicCenter i₂ (rightIndices k s t i₁ i₂ p).1.1.2) c p.1 p.1

end KPZ.Room
