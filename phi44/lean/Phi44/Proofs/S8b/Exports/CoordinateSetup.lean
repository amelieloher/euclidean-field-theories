module

public import Phi44.Defs.S8b.Flow

/-!
# Using the tuned coordinates at the retained mass

The neighborhood in Theorem 8.15 supplies the coordinates of the
energies at the mass used in Proposition 8.22, paper line 2587.
-/

namespace Phi44.Proofs

/-- Choose the unique coordinates pointwise on the neighborhood, and
identify their values with any given coordinates at the tuned mass. -/
public theorem exports_extend_coordinates {b Q M : ℕ} [NeZero b] [NeZero Q]
    {θ g : ℝ} {t : ℕ → ℝ} {n : ℕ} {S : Set ℝ} {mass : ℝ} (hmass : mass ∈ S)
    (hu : UniqueFlowCoords b Q M θ g t n S)
    {ν r gc : ℕ → ℝ → ℝ} (hc : IsFlowCoords b Q M θ g t n {mass} ν r gc) :
    ∃ ν' r' gc' : ℕ → ℝ → ℝ,
      IsFlowCoords b Q M θ g t n S ν' r' gc' ∧
        ∀ j ≤ n, ν' j mass = ν j mass ∧ r' j mass = r j mass ∧ gc' j mass = gc j mass := by
  classical
  let f (j : ℕ) (l : ℝ) : ℝ × ℝ × ℝ :=
    if h : j ≤ n ∧ l ∈ S then Classical.choose (hu j h.1 l h.2).exists else 0
  have hf (j : ℕ) (hj : j ≤ n) (l : ℝ) (hl : l ∈ S) :
      IsCoords b j (levelSide Q b M j) θ (t j) (flowEnergy b Q M l g j) (f j l).1
        (f j l).2.1 (f j l).2.2 := by
    simpa only [f, dite_eq_left (show j ≤ n ∧ l ∈ S from ⟨hj, hl⟩)] using (Classical.choose_spec (hu j hj l hl).exists)
  refine ⟨fun j l => (f j l).1, fun j l => (f j l).2.1, fun j l => (f j l).2.2, hf, fun j hj => ?_⟩
  have he : f j mass = (ν j mass, r j mass, gc j mass) :=
    (hu j hj mass hmass).unique (hf j hj mass hmass) (hc j hj mass rfl)
  exact ⟨congrArg Prod.fst he, congrArg (fun u => u.2.1) he, congrArg (fun u => u.2.2) he⟩

end Phi44.Proofs
