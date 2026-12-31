module

public import SigmaModel.Statements.Obs.Law
import SigmaModel.Proofs.Obs.Fold.SquareAverage
import SigmaModel.Proofs.Obs.Grid.OrdinaryWeight

/-!
# OrdinaryStep

On the square grid the block offsets, sites, and weights identify the two
observation formulas of L762–L772.
-/

public section

open scoped Matrix

namespace SigmaModel

private def offset {L : ℕ} (k : Fin L × Fin L) : Lattice :=
  ![((k.1 : ℕ) : ℤ), ((k.2 : ℕ) : ℤ)]

private theorem offset_mem (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (k : Fin L × Fin L) :
    offset k ∈ (ordinaryGrid φ L).block := by
  rw [ObsGrid.ordinary_mem_block φ hL]
  intro i
  fin_cases i
  · change 0 ≤ ((k.1 : ℕ) : ℤ) ∧ ((k.1 : ℕ) : ℤ) < L
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast k.1.isLt⟩
  · change 0 ≤ ((k.2 : ℕ) : ℤ) ∧ ((k.2 : ℕ) : ℤ) < L
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast k.2.isLt⟩

private theorem sum_offsets {D : Type*} [AddCommMonoid D] (φ : ℝ → ℝ) {L : ℕ}
    (hL : 0 < L) (f : Lattice → D) :
    ∑ k : Fin L × Fin L, f (offset k) = ∑ x ∈ (ordinaryGrid φ L).block, f x := by
  refine Finset.sum_bij (fun k _ => offset k) (fun k _ => offset_mem φ hL k) ?_ ?_
    (fun _ _ => rfl)
  · intro k _ l _ h
    apply Prod.ext <;> apply Fin.ext
    · simpa [offset] using congrFun h 0
    · simpa [offset] using congrFun h 1
  · intro x hx
    have h := (ObsGrid.ordinary_mem_block φ hL x).mp hx
    have hcast (i : Fin 2) : ((x i).toNat : ℤ) = x i := Int.toNat_of_nonneg (h i).1
    have hlt (i : Fin 2) : (x i).toNat < L := by
      exact_mod_cast (hcast i).trans_lt (h i).2
    refine ⟨(⟨(x 0).toNat, hlt 0⟩, ⟨(x 1).toNat, hlt 1⟩), Finset.mem_univ _, ?_⟩
    funext i
    fin_cases i
    · exact hcast 0
    · exact hcast 1

private theorem siteOf_offset (φ : ℝ → ℝ) {L M : ℕ} [NeZero L] [NeZero M]
    (Y : Site M M) (k : Fin L × Fin L) :
    (Periods.square (L * M) (L * M)).siteOf (ordinaryGrid φ L) (Periods.square M M)
      Y (offset k) = blockSite Y k := by
  let g := ordinaryGrid φ L
  let T := Periods.square (L * M) (L * M)
  let U := Periods.square M M
  let v : Lattice := ![((Y.1.val : ℕ) : ℤ), ((Y.2.val : ℕ) : ℤ)]
  have hv : U.proj v = Y := by simp [v, U, Periods.square]
  have hz : U.proj (U.lift Y - v) = 0 := by simp [map_sub, hv, U.proj_lift]
  have hm : T.proj (g.mat *ᵥ U.lift Y - g.mat *ᵥ v) = 0 := by
    rw [← Matrix.mulVec_sub]
    exact (ObsFold.square_coarse φ L M _).mpr ⟨_, hz, rfl⟩
  have he : T.proj (g.mat *ᵥ U.lift Y) = T.proj (g.mat *ᵥ v) := by
    exact sub_eq_zero.mp (by simpa only [map_sub] using hm)
  change T.proj (g.mat *ᵥ U.lift Y + offset k) = _
  rw [map_add, he, ← map_add]
  change (((g.mat *ᵥ v + offset k) 0 : ZMod (L * M)),
    ((g.mat *ᵥ v + offset k) 1 : ZMod (L * M))) = _
  simp [g, v, blockSite, offset, ObsFold.ordinary_mulVec]

private theorem blockKernel_ordinary {n : ℕ} (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (b : ℝ)
    (s : Lattice → Sph n) (v : Sph n) :
    (ordinaryGrid φ L).blockKernel b (fun k => (s k : Amb n)) v =
      blockDensity φ (L := L) b (fun k => s (offset k)) v := by
  have hw (k : Fin L × Fin L) :=
    (OrdinaryWeight.proof φ L hL).2 k
  have hm : (ordinaryGrid φ L).mean (fun k => (s k : Amb n)) =
      blockMean φ (L := L) (fun k => s (offset k)) := by
    unfold StepGrid.mean blockMean
    rw [← sum_offsets φ hL]
    simp only [offset, hw]
  unfold StepGrid.blockKernel blockDensity outputDensity
  dsimp only
  rw [hm, ← sum_offsets φ hL]
  simp only [offset, hw]

theorem OrdinaryStep.proof : OrdinaryStep.Stmt := by
  intro n φ L M _ _ b f V _ _ _ _
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  unfold StepGrid.observe obsStep
  apply MeasureTheory.integral_congr_ae
  filter_upwards with q
  apply congrArg (f q * ·)
  apply Finset.prod_congr rfl
  intro Y _
  rw [blockKernel_ordinary φ hL]
  simp only [siteOf_offset]

end SigmaModel
