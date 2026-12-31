module

public import SigmaModel.Proofs.Step.ChangeBounds.Graph
public import SigmaModel.Proofs.Step.NominalFold.Ball

/-! Unit bonds retained by the nominal terms and the ball, L2097 and L2121. -/

public section

namespace SigmaModel.RestoreBoundsAux

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

theorem energy_star (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice))
    (h : R.energyRaw Y P E ≠ 0) : R.star Y ⊆ E := by
  by_contra hn
  apply h
  funext q
  have hz (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice) :
      ¬(Periods.plane.sites E = P ∧ R.squareGraph Y l.2.1 l.2.2 = E) := by
    intro h
    apply hn
    rw [← h.2]
    exact ChangeBoundsProof.star_subset_graph R Y _
  simp [Restoration.energyRaw, hz]

theorem poly_star (B : 𝕜) (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice))
    (h : R.polyRaw B Y P E ≠ 0) : R.star Y ⊆ E := by
  by_contra hn
  apply h
  funext q
  have hz {k : ℕ} (d : Fin k → Site 0 0 × Site 0 0) :
      ¬(Periods.plane.sites E = P ∧ R.graph Y d = E) := by
    intro h
    apply hn
    rw [← h.2]
    exact ChangeBoundsProof.star_subset_graph R Y d
  simp [Restoration.polyRaw, hz]

private theorem star_ball (hM : 0 < R.M) (Y : Lattice) :
    R.star Y ⊆ Periods.plane.bondsIn (Periods.plane.ball R.M Y) := by
  let : DecidableEq Lattice := Classical.decEq Lattice
  have hB (z : Lattice) (hz : euclNorm (z - Y) ≤ (R.M : ℝ)) :
      z ∈ Periods.plane.ball R.M Y := by
    unfold Periods.ball
    exact Finset.mem_image.mpr ⟨z, (Tools.mem_plane_ball Y z R.M).mpr hz, rfl⟩
  have hY := hB Y (by simp [euclNorm])
  have hp (i : Fin 2) := hB (Y + unitStep i) (by
    rw [add_sub_cancel_left]
    refine (ObsLoads.euclNorm_le_stepNorm _).trans ?_
    rw [ObsLoads.stepNorm_unit]
    exact_mod_cast hM)
  have hm (i : Fin 2) := hB (Y - unitStep i) (by
    rw [show Y - unitStep i - Y = -unitStep i by abel]
    refine (ObsLoads.euclNorm_le_stepNorm _).trans ?_
    rw [ObsLoads.stepNorm_neg, ObsLoads.stepNorm_unit]
    exact_mod_cast hM)
  intro e he
  rw [ChangeBoundsProof.star_eq] at he
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] at he
  obtain ⟨i, hi | hi⟩ := he
  · subst e
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hY, Finset.mem_univ _⟩, hp i⟩
  · subst e
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm i, Finset.mem_univ _⟩, ?_⟩
    simpa [Periods.tip, Periods.step, Periods.plane] using hY

theorem nominal_star (hM : 0 < R.M) (d c : 𝕜)
    (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice))
    (h : R.nominal d c Y P E ≠ 0) : R.star Y ⊆ E := by
  by_contra hn
  apply h
  have he : R.energyRaw Y P E = 0 := by
    by_contra h
    exact hn (energy_star R Y P E h)
  have hp : R.polyRaw ((R.b : 𝕜) + c) Y P E = 0 := by
    by_contra h
    exact hn (poly_star R _ Y P E h)
  have hball : ¬(P = Periods.plane.ball R.M Y ∧
      E = Periods.plane.bondsIn (Periods.plane.ball R.M Y)) := by
    intro h
    apply hn
    rw [h.2]
    exact star_ball R hM Y
  funext q
  simp [Restoration.nominal, he, hp, hball]

end SigmaModel.RestoreBoundsAux
