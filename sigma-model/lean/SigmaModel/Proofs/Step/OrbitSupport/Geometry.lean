module

public import SigmaModel.Proofs.Step.OrbitSupport.Rotation
public import SigmaModel.Proofs.Obs.Grid.IndexSpread
public import SigmaModel.Proofs.Obs.Loads.LoadSize
public import SigmaModel.Proofs.Tools.Place.Place

/-! Containment of the widened short orbit, MovedOrbitSupport (L1804, L1826). -/

public section

namespace SigmaModel.OrbitSupport

open ObsLoads

private theorem region_radius {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X₀ : StepData)
    (hg : X₀.g.IsLawful) (x : Lattice) (Q : Finset Lattice) {D : ℝ}
    (hD : 0 ≤ D) (hQ : ∀ y ∈ Q, euclNorm (y - x) ≤ D) :
    ∀ y ∈ (X₀.onPlane (𝕜 := 𝕜) (n := n) ⟨0, 0, 0⟩).regionOf x Q,
      euclNorm (y - X₀.g.index x) ≤ 7 + (20 * X₀.M + 4 * D) / X₀.g.side := by
  classical
  let _ : DecidableEq Lattice := Classical.decEq _
  intro y hy
  simp only [StepOn.regionOf, StepOn.placeOf, StepData.onPlane, StepData.onTorus,
    blocksOf, Periods.blockOf, Periods.plane, AddMonoidHom.id_apply, id_eq] at hy
  obtain ⟨z, hz, hy⟩ := Finset.mem_biUnion.mp hy
  have hy' : y ∈ planeBall z (20 * X₀.M / X₀.g.side + 3) := by
    simpa [Periods.plane] using hy
  have hz' : ∃ a, z = X₀.g.index a ∧ euclNorm (a - x) ≤ D := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨x, rfl, by simpa [euclNorm] using hD⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨a, rfl, hQ a ha⟩
  obtain ⟨a, rfl, ha⟩ := hz'
  have hside : (0 : ℝ) < X₀.g.side := by exact_mod_cast hg.side_pos
  have hidx : euclNorm (X₀.g.index a - X₀.g.index x) ≤ 4 * (1 + D / X₀.g.side) :=
    (euclNorm_le_stepNorm _).trans
      ((IndexSpread.proof X₀.g hg a x).1.trans (by gcongr))
  have hy'' := (Tools.mem_plane_ball _ _ _).mp hy'
  have htri := euclNorm_add_le (y - X₀.g.index a) (X₀.g.index a - X₀.g.index x)
  rw [show y - X₀.g.index a + (X₀.g.index a - X₀.g.index x) =
    y - X₀.g.index x by abel] at htri
  calc
    _ ≤ _ := htri
    _ ≤ (20 * X₀.M / X₀.g.side + 3) + 4 * (1 + D / X₀.g.side) :=
      add_le_add hy'' hidx
    _ = _ := by ring

/-- A sufficiently large side absorbs the short load and the fixed enlargement. -/
theorem orbit_region_subset {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (X₀ : StepData) (hg : X₀.g.IsLawful) (x : Lattice) (Q : Finset Lattice)
    (hM' : (14 : ℝ) ≤ X₀.M')
    (hMM : (X₀.M : ℝ) ≤ 4 * X₀.M')
    {C : ℝ} (hC : 0 < C)
    (hdiam : ∀ y ∈ Q, (Periods.plane.graphDist x y : ℝ) ≤
      C * X₀.M * Periods.plane.load X₀.M Q)
    (hside : (8 * (20 + 4 * C)) ^ 2 ≤ (X₀.g.side : ℝ))
    (hload : (Periods.plane.load X₀.M Q : ℝ) ≤ (X₀.g.side : ℝ) ^ (1 / 4 : ℝ))
    (γ : Bool × Bool × Bool) :
    (X₀.onPlane (𝕜 := 𝕜) (n := n) ⟨0, 0, 0⟩).regionOf x (Q.image (turnAt γ x)) ⊆
      Periods.plane.ball X₀.M' (X₀.g.index x) := by
  classical
  let ℓ := (X₀.g.side : ℝ)
  let h := (Periods.plane.load X₀.M Q : ℝ)
  have hℓ : 0 < ℓ := by dsimp [ℓ]; exact_mod_cast hg.side_pos
  have hℓ₁ : 1 ≤ ℓ := by dsimp [ℓ]; exact_mod_cast hg.side_pos
  have hh : h ≤ Real.sqrt ℓ := hload.trans (by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hℓ₁ (by norm_num))
  have hs : 8 * (20 + 4 * C) ≤ Real.sqrt ℓ := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact hside
  have hroot : 1 ≤ Real.sqrt ℓ := by simpa using Real.sqrt_le_sqrt hℓ₁
  have hbudget : 20 + 4 * C * h ≤ ℓ / 8 := by
    have he : (Real.sqrt ℓ) ^ 2 = ℓ := Real.sq_sqrt hℓ.le
    nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 4 * C by positivity),
      mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg ℓ),
      mul_le_mul_of_nonneg_left hroot (show (0 : ℝ) ≤ 20 by norm_num), he]
  have hQ : ∀ y ∈ Q.image (turnAt γ x), euclNorm (y - x) ≤ C * X₀.M * h := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    have hd := turnAt_graphDist γ x x z
    rw [turnAt_self, plane_graphDist] at hd
    exact (euclNorm_le_stepNorm _).trans (by rw [hd]; exact hdiam z hz)
  intro y hy
  have hb := region_radius X₀ hg x _ (show 0 ≤ C * X₀.M * h by positivity) hQ y hy
  have hbound : (20 * (X₀.M : ℝ) + 4 * (C * X₀.M * h)) / ℓ ≤ X₀.M' / 2 := by
    apply (div_le_iff₀ hℓ).2
    have h₁ := mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg (α := ℝ) X₀.M)
    have h₂ := mul_le_mul_of_nonneg_right hMM hℓ.le
    nlinarith only [h₁, h₂]
  have hfinal : euclNorm (y - X₀.g.index x) ≤ X₀.M' := by
    change euclNorm (y - X₀.g.index x) ≤ 7 + (20 * X₀.M + 4 * (C * X₀.M * h)) / ℓ at hb
    linarith
  simpa [Periods.ball, Periods.plane] using (Tools.mem_plane_ball _ _ _).2 hfinal

end SigmaModel.OrbitSupport
