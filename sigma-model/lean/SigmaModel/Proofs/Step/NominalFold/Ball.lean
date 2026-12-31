module

public import SigmaModel.Defs.Step.Restore
public import SigmaModel.Proofs.Tools.Place.Place
public import SigmaModel.Proofs.Obs.Loads.Walk
public import SigmaModel.Proofs.Obs.TorusStep.Distance

/-! Load and support of the ball key for nominal regularity (L2081, L2090). -/

public section

namespace SigmaModel.Tools

open scoped Classical

/-- A projected Euclidean ball of radius M is covered by a horizontal walk of length 2M. -/
theorem ball_load_le_two {G : Type} [AddCommGroup G] (T : Periods G) (M : ℕ) (o : G) :
    T.load M (T.ball M o) ≤ 2 := by
  let c : ℕ → Lattice := fun i => T.lift o + Pi.single 0 ((i : ℤ) - M)
  have hd (i : ℕ) : stepNorm (c (i + 1) - c i) ≤ 1 := by
    have he : c (i + 1) - c i = unitStep 0 := by
      funext j
      fin_cases j <;> simp [c, unitStep]
    rw [he, ObsLoads.stepNorm_unit]
  apply ObsLoads.load_min (by decide : 1 ≤ 2)
  refine ⟨fun i => T.proj (c i), fun i => (ObsLoads.graphDist_le T (z := c (i+1) - c i)
    (map_sub T.proj _ _)).trans (hd i), ?_⟩
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
  have hz' := (mem_plane_ball (T.lift o) z M).mp hz
  have hcoord (j : Fin 2) : |z j - T.lift o j| ≤ (M : ℤ) := by
    have h := (ObsTorus.coord_abs_le (z - T.lift o) j).trans hz'
    exact_mod_cast h
  let i : ℕ := (z 0 - T.lift o 0 + M).toNat
  have h0 := abs_le.mp (hcoord 0)
  have hi : (i : ℤ) = z 0 - T.lift o 0 + M := Int.toNat_of_nonneg (by omega)
  have hile : i ≤ M * 2 := by omega
  refine ⟨i, hile, (ObsLoads.graphDist_le T (z := c i - z) (map_sub T.proj _ _)).trans ?_⟩
  have hzero : (c i - z) 0 = 0 := by simp [c, hi]
  have hone : (c i - z) 1 = T.lift o 1 - z 1 := by simp [c]
  rw [stepNorm, hzero, hone]
  have h1 := abs_le.mp (hcoord 1)
  omega

/-- The ball graph contains its anchor and has connected support for positive integer radius. -/
theorem ball_key_support {G : Type} [AddCommGroup G] (T : Periods G) {M : ℕ}
    (hM : 0 < M) (o : G) :
    o ∈ T.sites (T.bondsIn (T.ball M o)) ∧
      T.sites (T.bondsIn (T.ball M o)) ⊆ T.ball M o ∧ T.Connected (T.ball M o) := by
  have ho : o ∈ T.ball M o := by
    refine Finset.mem_image.mpr ⟨T.lift o, (mem_plane_ball ..).mpr ?_, T.proj_lift o⟩
    simp [euclNorm]
  have htip : T.tip (o, 0) ∈ T.ball M o := by
    refine Finset.mem_image.mpr ⟨T.lift o + unitStep 0, (mem_plane_ball ..).mpr ?_, ?_⟩
    · rw [add_sub_cancel_left]
      exact (ObsLoads.euclNorm_le_stepNorm _).trans (by
        rw [ObsLoads.stepNorm_unit]
        exact_mod_cast hM)
    · simp [Periods.tip, Periods.step, T.proj_lift]
  refine ⟨?_, ?_, projected_ball_connected T (T.lift o) M⟩
  · apply Finset.mem_union_left
    refine Finset.mem_image.mpr ⟨(o, 0), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ho, Finset.mem_univ _⟩, htip⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp he).2

end SigmaModel.Tools
