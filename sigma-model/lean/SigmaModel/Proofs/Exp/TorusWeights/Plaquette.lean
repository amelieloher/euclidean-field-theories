module

public import SigmaModel.Proofs.Exp.TorusWeights.Region
public import SigmaModel.Proofs.Exp.Translation.Kernels

/-! Plaquette indices and midpoint tests on the common lift (L1471, L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer ExpTranslation

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n Lattice Lattice}
    {C : Finset (StepLabel Lattice Lattice)} {w₀ w : ℝ}
    (h : RegionLift X Y C w₀ w)

local notation "f" => projLabel X.T X.T'
local notation "P" => supportUnion Y.supp C
local notation "P'" => supportUnion X.supp (C.image f)
local notation "m" => StepOn.patternOf C
local notation "m'" => StepOn.patternOf (C.image f)

include h

/-- The four corners of a projected plaquette lift to the four corners of a unique plane
plaquette inside the patch. -/
theorem RegionLift.plaquette_image :
    (Y.T'.plaquettesIn P).image X.T'.proj = X.T'.plaquettesIn P' := by
  rw [h.region_image, h.folded.plane.2]
  ext o
  simp only [Periods.plaquettesIn, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨a, ⟨ha, h0, h1, h01⟩, rfl⟩
    refine ⟨⟨a, ha, rfl⟩, ⟨a + unitStep 0, h0, by simp [Periods.step]⟩,
      ⟨a + unitStep 1, h1, by simp [Periods.step]⟩,
      ⟨a + unitStep 0 + unitStep 1, h01, by simp [Periods.step]⟩⟩
  · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hbe⟩, ⟨c, hc, hce⟩, ⟨d, hd, hde⟩⟩
    have hu (i : Fin 2) : euclNorm (unitStep i) ≤ 1 :=
      (ObsLoads.euclNorm_le_stepNorm _).trans (by rw [ObsLoads.stepNorm_unit, Nat.cast_one])
    have h0 : euclNorm (a + unitStep 0 - a) ≤ 1 := by simpa using hu 0
    have h1 : euclNorm (a + unitStep 1 - a) ≤ 1 := by simpa using hu 1
    have hb' := near_coarse_eq ha hb h.patch.small h.patch.positive h.patch.long h0
      (by simpa [Periods.step] using hbe.symm)
    have hc' := near_coarse_eq ha hc h.patch.small h.patch.positive h.patch.long h1
      (by simpa [Periods.step] using hce.symm)
    have hd' := near_coarse_eq hb hd h.patch.small h.patch.positive h.patch.long
      (z := b + unitStep 1) (by simpa using hu 1)
      (by rw [map_add, hbe]; simpa [Periods.step] using hde.symm)
    exact ⟨a, ⟨ha, hb' ▸ hb, hc' ▸ hc, by
      change a + unitStep 0 + unitStep 1 ∈ P
      rwa [hb', hd']⟩, rfl⟩

/-- Plaquettes of the corresponding finite coarse regions are bijectively indexed. -/
@[expose] noncomputable def RegionLift.plaquetteEquiv :
    Y.T'.plaquettesIn P ≃ X.T'.plaquettesIn P' :=
  finsetImageEquiv _ _ X.T'.proj h.plaquette_image fun x hx y hy he => by
    simp only [Periods.plaquettesIn, Finset.mem_coe, Finset.mem_filter] at hx hy
    exact h.patch.coarse_inj hx.1 hy.1 he

omit h in
/-- A plaquette centre is within one side length of its base block centre. -/
theorem plaquette_near_base {g : StepGrid} (hg : g.IsLawful) (o : Lattice) :
    placeDist (g.plaquettePlace o) (g.blockPlace o) ≤ 2 * g.side := by
  let d : Lattice := fun _ => 1
  have he : g.plaquettePlace o - g.blockPlace o = g.mat *ᵥ d := by
    have hh : (fun i => 2 * o i + 1) = (2 • o : Lattice) + d := by
      funext i
      simp [d, two_mul]
    unfold StepGrid.plaquettePlace
    rw [hh, Matrix.mulVec_add, Matrix.mulVec_smul, Tools.block_place_eq]
    funext i
    simp
  have hd : euclNorm d ≤ 4 := by
    apply (ObsLoads.euclNorm_le_stepNorm d).trans
    norm_num [stepNorm, d]
  unfold placeDist
  rw [he, ObsTorus.norm_mat hg]
  linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) g.side)]

/-- Projecting the base of a plaquette preserves its distance to every place. -/
theorem RegionLift.plaquette_place_project (o a : Lattice) :
    X.T.placeDist (X.g.plaquettePlace (X.T'.lift (X.T'.proj o))) a =
      X.T.placeDist (X.g.plaquettePlace o) a := by
  let t := X.T'.lift (X.T'.proj o) - o
  have ht : X.T'.proj t = 0 := by simp [t, X.T'.proj_lift]
  have hT : X.T.proj (X.g.mat *ᵥ t) = 0 := (h.patch.coarse _).mpr ⟨t, ht, rfl⟩
  have he : X.T'.lift (X.T'.proj o) = o + t := by dsimp [t]; abel
  rw [he, plaquettePlace_shift]
  simpa using Tools.place_shift X.T (X.g.plaquettePlace o) a (X.g.mat *ᵥ t) 0 hT (map_zero _)

theorem RegionLift.near_plaquette {o : Lattice} (ho : o ∈ P)
    {t : ℝ} (ht : t ≤ 50) :
    X.Near m' t (X.g.plaquettePlace (X.T'.lift (X.T'.proj o))) ↔
      Y.Near m t (Y.g.plaquettePlace (Y.T'.lift o)) := by
  have hb := plaquette_near_base h.patch.grid o
  have hs : (X.g.side : ℝ) * (w / 2 - 4) > t * X.M :=
    (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans_lt h.margin
  unfold StepOn.Near
  rw [h.geometry.grid_eq, h.geometry.M_eq, h.folded.plane.1, h.folded.plane.2, pattern_image]
  change IsNear X.g X.T X.T' ((m).image (projMark X.T X.T')) (t * X.M)
      (X.g.plaquettePlace (X.T'.lift (X.T'.proj o))) ↔
      IsNear X.g Periods.plane Periods.plane m (t * X.M) (X.g.plaquettePlace o)
  rw [← h.patch.near_iff m h.mark_parent ho hb hs]
  unfold IsNear
  simp only [h.plaquette_place_project]

end SigmaModel.TorusWeightsProof

