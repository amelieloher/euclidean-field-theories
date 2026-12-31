module

public import SigmaModel.Proofs.Step.Orbit.InteriorRegion
public import SigmaModel.Proofs.Step.Orbit.TurnLoad
public import SigmaModel.Proofs.Step.Long.Region
public import SigmaModel.Proofs.Step.Orbit.PlaneRegular
public import SigmaModel.Proofs.Step.Orbit.CoarseChords
public import SigmaModel.Proofs.Exp.LocalTerms.Geometry

/-! The geometric inputs to the short-orbit high derivative bound (L1826, L1836). -/

public section

namespace SigmaModel.Orbit

open OrbitSupport MovedLongAux OrbitDomination ObsLoads

theorem short_key_geometry {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (X₀ : StepData) (x : Lattice) (Q : Finset Lattice) (V : Config Lattice n)
    (γ : Bool × Bool × Bool) (hg : X₀.g.IsLawful) (hM : 1 ≤ X₀.M)
    (hM' : (15 : ℝ) ≤ X₀.M') (hMM : (X₀.M : ℝ) ≤ 2 * X₀.M')
    (hMb : (X₀.M' : ℝ) ≤ X₀.big)
    {C L : ℝ} (hC : 0 < C) (hL : (X₀.g.side : ℝ) ≤ L)
    (hdiam : ∀ y ∈ Q, (Periods.plane.graphDist x y : ℝ) ≤
      C * X₀.M * Periods.plane.load X₀.M Q)
    (hside : (8 * (20 + 4 * C)) ^ 2 ≤ (X₀.g.side : ℝ))
    (hload : (Periods.plane.load X₀.M Q : ℝ) ≤ (X₀.g.side : ℝ) ^ (1 / 4 : ℝ))
    (hV : ∀ b ∈ Periods.plane.bondsIn (Periods.plane.ball X₀.M' (X₀.g.index x)),
      ‖Periods.plane.diff V b‖ < 4 * X₀.u') :
    let X := X₀.onPlane (𝕜 := 𝕜) (n := n) ⟨0, 0, 0⟩
    let Qγ := Q.image (turnAt γ x)
    (∀ b ∈ X.T'.bondsIn (X.regionOf x Qγ), ‖X.T'.diff V b‖ < 4 * X.u') ∧
      (Periods.plane.load X₀.M Qγ : ℝ) ≤ L ∧
      (∀ y : angleSites X x Qγ,
        euclNorm (X₀.g.index y - X₀.g.index x) ≤ (X₀.M' : ℝ) - 1) ∧
      ∀ y : angleSites X x Qγ,
        1 + (Periods.plane.graphDist (X₀.g.index y) (X₀.g.index x) : ℝ) ≤ 3 * X₀.big := by
  classical
  intro X Qγ
  have hrgn := orbit_region_interior (𝕜 := 𝕜) (n := n) X₀ hg x Q
    hM' hMM hC hdiam hside hload γ
  have hball : X.regionOf x Qγ ⊆ Periods.plane.ball X₀.M' (X₀.g.index x) :=
    orbit_region_subset X₀ hg x Q (by linarith) (by linarith) hC hdiam hside hload γ
  have hVγ : ∀ b ∈ X.T'.bondsIn (X.regionOf x Qγ), ‖X.T'.diff V b‖ < 4 * X.u' := by
    intro b hb
    apply hV
    simp only [Periods.bondsIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true] at hb ⊢
    exact ⟨hball hb.1, hball hb.2⟩
  have hloadγ : (Periods.plane.load X₀.M Qγ : ℝ) ≤ (X₀.g.side : ℝ) ^ (1 / 4 : ℝ) :=
    (Nat.cast_le.mpr (turn_load_le X₀.M hM γ x Q)).trans hload
  have hLγ : (Periods.plane.load X₀.M Qγ : ℝ) ≤ L :=
    hloadγ.trans ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hg.side_pos)
      (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans (by simpa only [Real.rpow_one] using hL))
  have hco := FormalContraction.plane_coarse X₀.g
  have hregion (y : angleSites X x Qγ) :
      euclNorm (X₀.g.index y - X₀.g.index x) ≤ (X₀.M' : ℝ) - 1 := by
    have hp' := angle_parent X x Qγ hg hco y
    change X₀.g.index (y : Lattice) ∈ X.regionOf x Qγ at hp'
    have h := hrgn hp'
    have hM₁ : 1 ≤ X₀.M' := by exact_mod_cast (show (1 : ℝ) ≤ X₀.M' by linarith)
    have hplane : X₀.g.index (y : Lattice) ∈ planeBall (X₀.g.index x)
        ((X₀.M' - 1 : ℕ) : ℝ) := by
      simpa [Periods.ball, Periods.plane] using h
    have h' := (CentreChords.mem_plane_ball (X₀.g.index x) (X₀.g.index y)
      ((X₀.M' - 1 : ℕ) : ℝ)).mp hplane
    rw [Nat.cast_sub hM₁, Nat.cast_one] at h'
    exact h'
  refine ⟨hVγ, hLγ, hregion, fun y => ?_⟩
  rw [graphDist_symm, plane_graphDist]
  linarith [ExpLocalTerms.stepNorm_le_two (X₀.g.index y - X₀.g.index x), hregion y]

end SigmaModel.Orbit

