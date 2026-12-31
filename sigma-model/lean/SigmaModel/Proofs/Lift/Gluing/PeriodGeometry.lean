module

public import SigmaModel.Proofs.Lift.Gluing.Completion
public import SigmaModel.Proofs.Lift.Chords.Weights
public import SigmaModel.Proofs.Obs.Grid.IndexSpread
public import Mathlib.Data.ZMod.ValMinAbs

/-! Short representatives of the common patch for LiftGluing (L4018, L4058). -/

public section

open scoped Matrix

namespace SigmaModel.LiftGluingProof

open Tools ObsTorus

/-- A pair of representatives with total length below the shortest period is unique. -/
theorem short_proj_eq {G : Type} [AddCommGroup G] (T : Periods G)
    {r : ℝ} (hT : T.Long r) {x y : Lattice} (hxy : T.proj x = T.proj y)
    (h : euclNorm x + euclNorm y < r) : x = y := by
  by_contra hne
  have hp : T.proj (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hd := hT (x - y) (sub_ne_zero.mpr hne) hp
  have hnorm := euclNorm_add_le x (-y)
  rw [← sub_eq_add_neg, euclNorm_neg] at hnorm
  linarith

/-- A square-period centred lift fixes a representative whose norm is strictly below half
the side. -/
theorem square_lift_proj (m : ℕ) [NeZero m] {x : Lattice}
    (hx : 2 * euclNorm x < m) :
    (Periods.square m m).lift ((Periods.square m m).proj x) = x := by
  have h (μ : Fin 2) : -(m : ℤ) < x μ * 2 ∧ x μ * 2 ≤ m := by
    have h := coord_abs_le x μ
    have h' := abs_le.mp h
    constructor
    · exact_mod_cast (show -(m : ℝ) < (x μ : ℝ) * 2 by linarith [h'.1])
    · exact_mod_cast (show (x μ : ℝ) * 2 ≤ (m : ℝ) by linarith [h'.2])
  funext μ
  fin_cases μ
  · exact (ZMod.valMinAbs_spec (x 0 : ZMod m) (x 0)).mpr ⟨rfl, h 0⟩
  · exact (ZMod.valMinAbs_spec (x 1 : ZMod m) (x 1)).mpr ⟨rfl, h 1⟩

variable {n L : ℕ} [NeZero L]

theorem aux_coarse (D : LiftStepData n L) (φ : ℝ → ℝ)
    (hg : D.grid = ordinaryGrid φ L) :
    ((liftAux L D.strength).per 0).IsCoarse D.grid ((liftAux L D.strength).per 1) := by
  rw [hg]
  let m := liftAuxSide D.strength
  have h0 : towerSide L m 1 0 = L * m := by simp [towerSide]
  have h1 : towerSide L m 1 1 = m := by simp [towerSide]
  change (Periods.square (towerSide L m 1 0) (towerSide L m 1 0)).IsCoarse _
    (Periods.square (towerSide L m 1 1) (towerSide L m 1 1))
  rw [h0, h1]
  exact ObsFold.square_coarse φ L m

theorem inputLift_proj (D : LiftStepData n L) (v : Lattice)
    (hv : 2 * euclNorm v < (L : ℝ) * liftAuxSide D.strength)
    (hp : 2 * euclNorm (D.grid.index v) < liftAuxSide D.strength) :
    D.inputLift (((liftAux L D.strength).per 0).proj v) = v := by
  let X := liftAux L D.strength
  have hf : (X.per 0).lift ((X.per 0).proj v) = v := by
    apply square_lift_proj
    simpa [towerSide] using hv
  have hc : (X.per 1).lift ((X.per 1).proj (D.grid.index v)) = D.grid.index v := by
    apply square_lift_proj
    simpa [towerSide] using hp
  unfold LiftStepData.inputLift
  change D.grid.mat *ᵥ (X.per 1).lift ((X.per 1).proj
    (D.grid.index ((X.per 0).lift ((X.per 0).proj v)))) +
    ((X.per 0).lift ((X.per 0).proj v) -
      D.grid.mat *ᵥ D.grid.index ((X.per 0).lift ((X.per 0).proj v))) = _
  rw [hf, hc]
  abel

/-- A short parent-distance bound has a representative centred at the source block. -/
theorem parentDist_witness (X : TorusChain) (g : StepGrid) (i : ℕ)
    (hc : (X.per i).IsCoarse g (X.per (i + 1)))
    (x : X.Grp i) (Y : X.Grp (i + 1)) (o : Lattice)
    (ho : (X.per (i + 1)).proj o = Y) :
    ∃ v, (X.per i).proj (g.mat *ᵥ o + v) = x ∧
      g.centreDist v 0 = X.liftParentDist g i x Y := by
  let T := X.per i
  let U := X.per (i + 1)
  rw [LiftChordProof.parentDist_eq_place X g i hc, ← ho]
  have hblock := block_place_project hc o (T.sitePlace x)
  rw [placeDist_symm T (T.sitePlace x), hblock, placeDist_symm]
  obtain ⟨z, hz, he⟩ := place_attained T (T.sitePlace x) (g.blockPlace o)
  let v := T.lift x + z - g.mat *ᵥ o
  refine ⟨v, ?_, ?_⟩
  · dsimp [v]
    rw [show g.mat *ᵥ o + (T.lift x + z - g.mat *ᵥ o) = T.lift x + z by abel,
      map_add, T.proj_lift, hz, add_zero]
  · rw [← he]
    have he' : T.sitePlace x - g.blockPlace o + 2 • z = 2 • v - g.blockPlace 0 := by
      rw [Periods.sitePlace, block_place_eq, block_place_eq, Matrix.mulVec_zero]
      dsimp [v]
      abel
    rw [he', centre_distance]
    ring

end SigmaModel.LiftGluingProof
