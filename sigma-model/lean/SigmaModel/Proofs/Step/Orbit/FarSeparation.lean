module

public import SigmaModel.Proofs.Step.Orbit.InteriorRegion
public import SigmaModel.Proofs.Step.Orbit.HighGeometry
public import SigmaModel.Proofs.Exp.FarPrediction.Geometry

/-! A short old term has a uniform separation in centre distance from the exterior
of the output test ball (L1826, L1836). -/

public section

namespace SigmaModel.Orbit

open OrbitSupport OrbitDomination ObsLoads MovedLongAux

open Classical in
theorem short_far_separation {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (X₀ : StepData) (hg : X₀.g.IsLawful) (x : Lattice) (Q : Finset Lattice)
    (hM : (128 : ℝ) ≤ X₀.M) (hMM : (X₀.M : ℝ) ≤ 2 * X₀.M')
    {C : ℝ} (hC : 0 < C)
    (hdiam : ∀ y ∈ Q, (Periods.plane.graphDist x y : ℝ) ≤
      C * X₀.M * Periods.plane.load X₀.M Q)
    (hside : (8 * (20 + 4 * C)) ^ 2 ≤ (X₀.g.side : ℝ))
    (hload : (Periods.plane.load X₀.M Q : ℝ) ≤ (X₀.g.side : ℝ) ^ (1 / 4 : ℝ))
    (γ : Bool × Bool × Bool) :
    let X := X₀.onPlane (𝕜 := 𝕜) (n := n) ⟨0, 0, 0⟩
    let S := Periods.plane.ball (X₀.M' - 1) 0
    ∀ y : angleSites X x (Q.image (turnAt γ x)),
      ∀ Y ∉ S.image (fun z => X₀.g.index x + z),
        (X₀.M : ℝ) / 64 ≤ X₀.g.centreDist y Y / X₀.g.side := by
  classical
  intro X S y Y hY
  let X₁ := { X₀ with M' := X₀.M' / 2 + 1 }
  have hM' : (64 : ℝ) ≤ X₀.M' := by linarith
  have hMnat : 64 ≤ X₀.M' := by exact_mod_cast hM'
  have hhalf₁ : (X₀.M' : ℝ) / 2 ≤ X₁.M' := by
    have h : X₀.M' ≤ 2 * X₁.M' := by dsimp [X₁]; omega
    have h' : (X₀.M' : ℝ) ≤ 2 * X₁.M' := by exact_mod_cast h
    linarith
  have hhalf₂ : (X₁.M' : ℝ) ≤ X₀.M' / 2 + 1 := by
    have h : 2 * X₁.M' ≤ X₀.M' + 2 := by dsimp [X₁]; omega
    have h' : (2 : ℝ) * X₁.M' ≤ X₀.M' + 2 := by exact_mod_cast h
    linarith
  have hM₁ : (14 : ℝ) ≤ X₁.M' := by linarith
  have hMM₁ : (X₁.M : ℝ) ≤ 4 * X₁.M' := by dsimp [X₁] at ⊢; linarith
  have hreg := orbit_region_subset (𝕜 := 𝕜) (n := n) X₁ hg x Q hM₁ hMM₁ hC hdiam
    hside hload γ
  have hc := FormalContraction.plane_coarse X₀.g
  have hY' := angle_parent X x _ hg hc y
  have hy' : X₀.g.index y ∈ Periods.plane.ball X₁.M' (X₀.g.index x) := hreg hY'
  have hy'' : euclNorm (X₀.g.index y - X₀.g.index x) ≤ X₁.M' :=
    (Tools.mem_plane_ball _ _ _).mp (by simpa [Periods.ball, Periods.plane] using hy')
  have hYn : (X₀.M' : ℝ) - 1 < euclNorm (Y - X₀.g.index x) := by
    by_contra! h
    apply hY
    refine Finset.mem_image.mpr ⟨Y - X₀.g.index x, ?_, by abel⟩
    have he : ((X₀.M' - 1 : ℕ) : ℝ) = X₀.M' - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ X₀.M'), Nat.cast_one]
    have h' : euclNorm (Y - X₀.g.index x - 0) ≤ ((X₀.M' - 1 : ℕ) : ℝ) := by
      simpa only [sub_zero, he] using h
    have hs := (Tools.mem_plane_ball 0 (Y - X₀.g.index x) _).mpr h'
    simpa [S, Periods.ball, Periods.plane] using hs
  have htri := euclNorm_add_le (Y - X₀.g.index y) (X₀.g.index y - X₀.g.index x)
  rw [show Y - X₀.g.index y + (X₀.g.index y - X₀.g.index x) =
    Y - X₀.g.index x by abel] at htri
  have hd : euclNorm (Y - X₀.g.index y) ≤
      (Periods.plane.graphDist Y (X₀.g.index y) : ℝ) := by
    rw [graphDist_symm, plane_graphDist]
    exact euclNorm_le_stepNorm _
  have hdist := FarPrediction.graphDist_pred_bound (T' := Periods.plane)
    hg (x := (y : Lattice)) (o := X₀.g.index y) rfl Y
  change (Periods.plane.graphDist Y (X₀.g.index y) : ℝ) ≤
    8 * (1 + X₀.g.centreDist y Y / X₀.g.side) at hdist
  linarith

end SigmaModel.Orbit
