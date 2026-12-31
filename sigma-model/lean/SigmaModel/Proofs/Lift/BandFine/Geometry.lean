module

public import SigmaModel.Statements.Lift.SquareMatrices
import SigmaModel.Proofs.Drift.HighPrediction.Geometry
import SigmaModel.Proofs.Drift.Schur.AliasGeometry
import SigmaModel.Proofs.Obs.Energy.BlockSites

/-!
# Compatible square cells

The lift and the descendant count used for `LiftBandFineMatrices`, L4207 and L4211.
-/

public section

namespace SigmaModel.LiftBandFine

open scoped Matrix

noncomputable section

theorem ordinary_mat (φ : ℝ → ℝ) (L : ℕ) (z : Lattice) :
    (ordinaryGrid φ L).mat *ᵥ z = L • z := by
  funext ν
  rw [DriftSchur.ordinaryMat_apply, Pi.smul_apply, nsmul_eq_mul]

private theorem ordinary_index (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (x : Lattice) (ν : Fin 2) :
    (ordinaryGrid φ L).index x ν = x ν / (L : ℤ) := by
  let d : Lattice := fun a => x a / (L : ℤ)
  let r : Lattice := fun a => x a % (L : ℤ)
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have hr : r ∈ (ordinaryGrid φ L).block :=
    (ObsGrid.ordinary_mem_block φ hL _).mpr fun a =>
      ⟨Int.emod_nonneg _ hL'.ne', Int.emod_lt_of_pos _ hL'⟩
  have hx : x = r + (ordinaryGrid φ L).mat *ᵥ d := by
    funext a
    rw [Pi.add_apply, DriftSchur.ordinaryMat_apply]
    exact (Int.emod_add_mul_ediv _ _).symm
  have hl := ordinaryGrid_isLawful φ hL
  have he : (ordinaryGrid φ L).index x = d := by
    rw [hx, hl.index_add, (ObsFold.mem_block hl _).mp hr, zero_add]
  exact congrFun he ν

theorem ancestor_pow (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (i m : ℕ) (x : Lattice) :
    ancestor (fun _ : ℕ => ordinaryGrid φ L) i x m = (ordinaryGrid φ (L ^ m)).index x := by
  induction m with
  | zero =>
    funext ν
    simp [ancestor, ordinary_index]
  | succ m ih =>
    funext ν
    rw [ancestor, ih, ordinary_index φ hL, ordinary_index φ (pow_pos hL _),
      ordinary_index φ (pow_pos hL _), Int.ediv_ediv_of_nonneg (Int.natCast_nonneg _),
      pow_succ, Nat.cast_mul]

theorem ancestor_add (g : ℕ → StepGrid) (i j n : ℕ) (x : Lattice) :
    ancestor g i x (j + n) = ancestor g (i + j) (ancestor g i x j) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, ancestor, ancestor, ih, Nat.add_assoc]

theorem coarse_pow (φ : ℝ → ℝ) (L : ℕ) (X : TorusChain) {n : ℕ}
    (hX : X.IsCompatible (fun _ : ℕ => ordinaryGrid φ L) n) (i m : ℕ) (hm : i + m ≤ n) :
    (X.per i).IsCoarse (ordinaryGrid φ (L ^ m)) (X.per (i + m)) := by
  induction m with
  | zero =>
    intro x
    simp only [pow_zero, Nat.add_zero, ordinary_mat, one_nsmul]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
  | succ m ih =>
    intro x
    rw [ih (by omega) x]
    have hstep := hX (i + m) (by omega)
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, hz, rfl⟩ := (hstep y).mp hy
      exact ⟨z, hz, by simp [ordinary_mat, pow_succ, mul_smul]⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(ordinaryGrid φ L).mat *ᵥ z, (hstep _).mpr ⟨z, hz, rfl⟩, ?_⟩
      simp [ordinary_mat, pow_succ, mul_smul]

variable {φ : ℝ → ℝ} {L : ℕ} {X : TorusChain} {n : ℕ}
  (hL : 0 < L) (hX : X.IsCompatible (fun _ : ℕ => ordinaryGrid φ L) n)

include hL hX in
theorem ancestor_project (i m : ℕ) (hm : i + m ≤ n) (x : Lattice) :
    X.liftAncestor (fun _ : ℕ => ordinaryGrid φ L) i m ((X.per i).proj x) =
      (X.per (i + m)).proj (ancestor (fun _ : ℕ => ordinaryGrid φ L) i x m) := by
  rw [TorusChain.liftAncestor, ancestor_pow φ hL, ancestor_pow φ hL]
  exact DriftHighPrediction.blockOf_project (ordinaryGrid_isLawful φ (pow_pos hL _))
    (coarse_pow φ L X hX i m hm) x

private def cellSite (i m : ℕ) (hm : i + m ≤ n) :
    X.Grp (i + m) × (ordinaryGrid φ (L ^ m)).block ≃ X.Grp i :=
  ObsEnergy.blockSiteEquiv (ordinaryGrid_isLawful φ (pow_pos hL _))
    (coarse_pow φ L X hX i m hm)

include hL in
private theorem index_site (i m : ℕ) (a : Lattice) (d : (ordinaryGrid φ (L ^ m)).block) :
    ancestor (fun _ : ℕ => ordinaryGrid φ L) i
      ((ordinaryGrid φ (L ^ m)).mat *ᵥ a + d.val) m = a := by
  have hl := ordinaryGrid_isLawful φ (pow_pos hL m)
  rw [ancestor_pow φ hL, add_comm, hl.index_add, (ObsFold.mem_block hl _).mp d.property,
    zero_add]

private theorem cellSite_ancestor (i m : ℕ) (hm : i + m ≤ n)
    (p : X.Grp (i + m) × (ordinaryGrid φ (L ^ m)).block) :
    X.liftAncestor (fun _ : ℕ => ordinaryGrid φ L) i m (cellSite hL hX i m hm p) = p.1 := by
  rw [cellSite, ObsEnergy.blockSiteEquiv_apply, Periods.siteOf,
    ancestor_project hL hX i m hm, index_site hL, (X.per (i + m)).proj_lift]

include hL hX in
theorem cell_lift (i m : ℕ) (hm : i + m ≤ n)
    {x : X.Grp i} {a : Lattice}
    (ha : X.liftAncestor (fun _ : ℕ => ordinaryGrid φ L) i m x = (X.per (i + m)).proj a) :
    ∃ x' : Lattice, (X.per i).proj x' = x ∧
      ancestor (fun _ : ℕ => ordinaryGrid φ L) i x' m = a := by
  obtain ⟨⟨b, d⟩, rfl⟩ := (cellSite hL hX i m hm).surjective x
  rw [cellSite_ancestor hL hX] at ha
  refine ⟨(ordinaryGrid φ (L ^ m)).mat *ᵥ a + d.val, ?_, index_site hL i m a d⟩
  rw [cellSite, ObsEnergy.blockSiteEquiv_apply, Periods.siteOf]
  have hz : (X.per (i + m)).proj (a - (X.per (i + m)).lift b) = 0 := by
    rw [map_sub, (X.per (i + m)).proj_lift, ← ha, sub_self]
  have hp := (coarse_pow φ L X hX i m hm _).mpr ⟨_, hz, rfl⟩
  rw [Matrix.mulVec_sub, map_sub, sub_eq_zero] at hp
  simp only [map_add, hp]

include hL hX in
theorem sum_ancestor (i m : ℕ) (hm : i + m ≤ n) (f : X.Grp (i + m) → ℝ) :
    ∑ x : X.Grp i, f (X.liftAncestor (fun _ : ℕ => ordinaryGrid φ L) i m x) =
      (L : ℝ) ^ (2 * m) * ∑ a, f a := by
  rw [← (cellSite hL hX i m hm).sum_comp]
  simp only [cellSite_ancestor hL hX, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Fintype.card_coe,
    DriftSchur.ordinaryBlock_card (ordinaryGrid_isLawful φ (pow_pos hL m))]
  rw [← Finset.mul_sum, Nat.cast_pow, Nat.cast_pow, ← pow_mul, mul_comm m 2]

end

end SigmaModel.LiftBandFine
