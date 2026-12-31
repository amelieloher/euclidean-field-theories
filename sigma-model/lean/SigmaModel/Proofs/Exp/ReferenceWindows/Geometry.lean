module

public import SigmaModel.Defs.Exp.Regular
public import SigmaModel.Proofs.Obs.Grid.Geometry
public import SigmaModel.Proofs.Obs.TorusStep.Grid

/-!
# Quotient geometry for FreeReferenceWindows and VolumeBookkeeping
L1425–L1431 use whole blocks and complete lifts of short windows.
-/

public section

open scoped Matrix

namespace SigmaModel.ExpReferenceWindows

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {g : StepGrid} {T : Periods G} {T' : Periods G'}

/-- The displacement of a site from the origin of its block. -/
theorem offset_mem_block (hg : g.IsLawful) (x : Lattice) :
    x - g.mat *ᵥ g.index x ∈ g.block := by
  apply (ObsGrid.mem_block_iff_index hg _).mpr
  have h := hg.index_add (x - g.mat *ᵥ g.index x) (g.index x)
  rw [sub_add_cancel] at h
  exact add_right_cancel (h.symm.trans (zero_add _).symm)

/-- Finite quotient sites are exactly the pairs of a quotient block and a lattice offset. -/
@[expose] noncomputable def sitesEquiv (hg : g.IsLawful) (hc : Periods.IsCoarse g T T') :
    (G' × g.block) ≃ G := by
  refine Equiv.ofBijective (fun p => T.siteOf g T' p.1 p.2) ⟨?_, ?_⟩
  · rintro ⟨Y, k⟩ ⟨Z, l⟩ he
    have he' : T.proj ((g.mat *ᵥ T'.lift Y + k) - (g.mat *ᵥ T'.lift Z + l)) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact he
    obtain ⟨w, hw, hew⟩ := (hc _).mp he'
    have hsite : (l : Lattice) + g.mat *ᵥ (T'.lift Z + w) =
        (k : Lattice) + g.mat *ᵥ T'.lift Y := by
      rw [Matrix.mulVec_add]
      rw [sub_eq_iff_eq_add] at hew
      calc
        _ = g.mat *ᵥ w + (g.mat *ᵥ T'.lift Z + l) := by abel
        _ = _ := hew.symm.trans (add_comm _ _)
    have hY : T'.lift Z + w = T'.lift Y := by
      have h := congrArg g.index hsite
      simpa only [hg.index_add, (ObsGrid.mem_block_iff_index hg _).mp k.property,
        (ObsGrid.mem_block_iff_index hg _).mp l.property, zero_add] using h
    have hZY : Z = Y := by
      simpa only [map_add, T'.proj_lift, hw, add_zero] using congrArg T'.proj hY
    subst Z
    have hkl : (l : Lattice) = k := by
      rw [hY] at hsite
      exact add_right_cancel hsite
    exact Prod.ext rfl (Subtype.ext hkl.symm)
  · intro y
    let x := T.lift y
    let Y := g.index x
    let k : g.block := ⟨x - g.mat *ᵥ Y, offset_mem_block hg x⟩
    refine ⟨(T'.proj Y, k), ?_⟩
    have hp : T.proj (g.mat *ᵥ (T'.lift (T'.proj Y) - Y)) = 0 :=
      (hc _).mpr ⟨_, by simp [T'.proj_lift], rfl⟩
    rw [Matrix.mulVec_sub, map_sub, sub_eq_zero] at hp
    change T.proj (g.mat *ᵥ T'.lift (T'.proj Y) + (k : Lattice)) = y
    rw [map_add, hp, ← map_add]
    simpa [k, add_comm] using T.proj_lift y

/-- Two lattice lifts of the same site differ by a block translation. -/
theorem lift_eq_add_grid (hc : Periods.IsCoarse g T T') (x : Lattice) :
    ∃ Y, T.lift (T.proj x) = x + g.mat *ᵥ Y := by
  have hp : T.proj (T.lift (T.proj x) - x) = 0 := by simp [T.proj_lift]
  obtain ⟨Y, _, hY⟩ := (hc _).mp hp
  refine ⟨Y, ?_⟩
  rw [sub_eq_iff_eq_add] at hY
  simpa only [add_comm] using hY

/-- Membership in the finite plane ball is the Euclidean radius test. -/
theorem mem_planeBall (x z : Lattice) (r : ℝ) :
    z ∈ planeBall x r ↔ euclNorm (z - x) ≤ r := by
  classical
  simp only [planeBall, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨And.right, fun hz => ⟨⟨?_, ?_⟩, hz⟩⟩
  all_goals
    intro i
    have hc := (ObsTorus.coord_abs_le (z - x) i).trans (hz.trans (Nat.le_ceil r))
    simp only [Pi.sub_apply, Int.cast_sub] at hc
    rw [abs_le] at hc
    first
    | change x i - (⌈r⌉₊ : ℤ) ≤ z i
      exact_mod_cast (show (x i : ℝ) - ⌈r⌉₊ ≤ z i by linarith [hc.1])
    | change z i ≤ x i + (⌈r⌉₊ : ℤ)
      exact_mod_cast (show (z i : ℝ) ≤ x i + ⌈r⌉₊ by linarith [hc.2])

/-- A period shorter than the lower bound on the periods is zero. -/
theorem eq_of_proj_eq (T : Periods G) {s : ℝ} (hT : T.Long s)
    {x y : Lattice} (hxy : T.proj x = T.proj y) (hclose : euclNorm (x - y) < s) :
    x = y := by
  by_contra hne
  exact (not_le_of_gt hclose) (hT _ (sub_ne_zero.mpr hne) (by simp [hxy]))

/-- Fine periods scale by the side of the grid. -/
theorem long_fine (hg : g.IsLawful) (hc : Periods.IsCoarse g T T') {s : ℝ}
    (h : T'.Long s) : T.Long ((g.side : ℝ) * s) := by
  intro z hn hp
  obtain ⟨Y, hY, rfl⟩ := (hc z).mp hp
  have hne : Y ≠ 0 := fun he => hn (by simp [he])
  rw [ObsTorus.norm_mat hg]
  exact mul_le_mul_of_nonneg_left (h Y hne hY) (Nat.cast_nonneg _)

/-- Distances between sites on the plane use their lattice displacements. -/
theorem plane_dist (x y : Lattice) : Periods.plane.dist x y = euclNorm (y - x) := by
  obtain ⟨z, hz, he⟩ := ObsTorus.exists_shortest Periods.plane x y
  change z = y - x at hz
  rw [← he, hz]

theorem euclNorm_double (x : Lattice) : euclNorm (2 • x) = 2 * euclNorm x := by
  rw [ObsTorus.euclNorm_eq_complex, ObsTorus.euclNorm_eq_complex]
  have he : (⟨(((2 : ℕ) • x) 0 : ℝ), (((2 : ℕ) • x) 1 : ℝ)⟩ : ℂ) =
      2 * (⟨(x 0 : ℝ), (x 1 : ℝ)⟩ : ℂ) := by
    apply Complex.ext <;> simp
  rw [he, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]

/-- Moving a site by a short displacement increases distance to any mark by at most its length. -/
theorem placeDist_move (T : Periods G) (x y : G) (a : Lattice) :
    T.placeDist (T.sitePlace x) a ≤ T.dist y x + T.placeDist (T.sitePlace y) a := by
  obtain ⟨w, hw, hd⟩ := ObsTorus.exists_shortest T y x
  rw [← hd, ← sub_le_iff_le_add']
  have : Nonempty {z : Lattice // T.proj z = 0} := ⟨⟨0, map_zero _⟩⟩
  unfold Periods.placeDist
  refine le_ciInf fun z => ?_
  rw [sub_le_iff_le_add']
  let t : {z : Lattice // T.proj z = 0} :=
    ⟨z.val + w - (T.lift x - T.lift y), by simp [hw, T.proj_lift, z.property]⟩
  have hb : BddBelow (Set.range fun z : {z : Lattice // T.proj z = 0} =>
      euclNorm (T.sitePlace x - a + 2 • (z : Lattice)) / 2) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact div_nonneg (ObsTorus.euclNorm_nonneg _) two_pos.le⟩
  refine (ciInf_le hb t).trans ?_
  have he : T.sitePlace x - a + 2 • (t : Lattice) =
      (2 • w) + (T.sitePlace y - a + 2 • (z : Lattice)) := by
    simp only [t, Periods.sitePlace, two_nsmul]
    abel
  rw [he]
  have h := ObsTorus.euclNorm_add_le (2 • w) (T.sitePlace y - a + 2 • (z : Lattice))
  rw [euclNorm_double] at h
  linarith

end SigmaModel.ExpReferenceWindows
