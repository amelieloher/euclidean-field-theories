module

public import SigmaModel.Proofs.Step.OrbitSupport.Rotation
public import SigmaModel.Proofs.Obs.Loads.LoadSize

/-! Loads of the rotated short supports (L1826, L1864). -/

public section

namespace SigmaModel.Orbit

open OrbitSupport

theorem turn_load_le (M : ℕ) (hM : 1 ≤ M) (γ : Bool × Bool × Bool)
    (x : Lattice) (Q : Finset Lattice) :
    Periods.plane.load M (Q.image (turnAt γ x)) ≤ Periods.plane.load M Q := by
  obtain ⟨C, _, h⟩ := LoadSize.proof
  have hQ := h Lattice Periods.plane M Q hM
  have hrot := h Lattice Periods.plane M (Q.image (turnAt γ x)) hM
  apply hrot.2.2.1 _ hQ.1
  obtain ⟨c, hc, hcov⟩ := hQ.2.1
  refine ⟨fun i => turnAt γ x (c i), ?_, ?_⟩
  · intro i
    rw [turnAt_graphDist]
    exact hc i
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i, hi, hd⟩ := hcov z hz
    exact ⟨i, hi, by rw [turnAt_graphDist]; exact hd⟩

end SigmaModel.Orbit
