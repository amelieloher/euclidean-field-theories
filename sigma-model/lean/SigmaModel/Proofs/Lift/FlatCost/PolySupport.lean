module

public import SigmaModel.Statements.Lift.FlatParts
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry
import SigmaModel.Proofs.Obs.TorusStep.Distance
import SigmaModel.Proofs.Obs.Energy.BlockSites

/-!
# Displacement bounds for LiftFlatPoly (L3892–L3896 and L1063–L1072)
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel.LiftFlat

open ObsTorus

noncomputable section

private theorem coord_abs_le (z : Lattice) (i : Fin 2) : |(z i : ℝ)| ≤ euclNorm z := by
  apply (sq_le_sq₀ (abs_nonneg _) (euclNorm_nonneg _)).mp
  rw [sq_abs, euclNorm, Real.sq_sqrt (by positivity)]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
    nlinarith [sq_nonneg (z 0 : ℝ), sq_nonneg (z 1 : ℝ)]

theorem euclNorm_displacement (z : Site 0 0) : euclNorm (toLattice z) = √(sqNorm z) := by
  rfl

theorem euclNorm_sqMap (g : Bool × Bool × Bool) (v : Site 0 0) :
    euclNorm (toLattice (sqMap g v)) = euclNorm (toLattice v) := by
  have hn (x : ZMod 0) : coordInt (-x) = -coordInt x := by rfl
  obtain ⟨a, b, c⟩ := g
  cases a <;> cases b <;> cases c <;>
    simp [sqMap, euclNorm, toLattice, hn, add_comm]

def retainedDisplacements (h : ℕ) (T : ℝ) : Finset (Fin h → Site 0 0 × Site 0 0) := by
  classical
  let M : ℤ := ⌈|T|⌉
  let B := (Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M).image
    (fun x : ℤ × ℤ => ((x.1 : ZMod 0), (x.2 : ZMod 0)))
  exact ((Finset.univ : Finset (Fin h)).pi (fun _ => B ×ˢ B)).image
    (fun f i => f i (Finset.mem_univ i)) |>.filter
      (fun v => (∑ i, (euclNorm (toLattice (v i).1) + euclNorm (toLattice (v i).2))) ≤ T)

theorem mem_retainedDisplacements {h : ℕ} {T : ℝ} {v : Fin h → Site 0 0 × Site 0 0} :
    v ∈ retainedDisplacements h T ↔
      (∑ i, (euclNorm (toLattice (v i).1) + euclNorm (toLattice (v i).2))) ≤ T := by
  classical
  unfold retainedDisplacements
  simp only [Finset.mem_filter]
  refine ⟨fun h => h.2, fun hv => ⟨?_, hv⟩⟩
  apply Finset.mem_image.mpr
  refine ⟨fun i _ => v i, Finset.mem_pi.mpr fun i _ => ?_, rfl⟩
  have hterm := (Finset.single_le_sum (f := fun i =>
    euclNorm (toLattice (v i).1) + euclNorm (toLattice (v i).2))
    (fun j _ => add_nonneg (euclNorm_nonneg _) (euclNorm_nonneg _)) (Finset.mem_univ i)).trans hv
  have hB (z : Site 0 0) (hz : euclNorm (toLattice z) ≤ T) :
      z ∈ (Finset.Icc (-⌈|T|⌉) ⌈|T|⌉ ×ˢ Finset.Icc (-⌈|T|⌉) ⌈|T|⌉).image
        (fun x : ℤ × ℤ => ((x.1 : ZMod 0), (x.2 : ZMod 0))) := by
    have hcoord (j : Fin 2) : -⌈|T|⌉ ≤ toLattice z j ∧ toLattice z j ≤ ⌈|T|⌉ := by
      have hab := abs_le.mp ((coord_abs_le (toLattice z) j).trans
        (hz.trans ((le_abs_self T).trans (Int.le_ceil _))))
      exact_mod_cast hab
    refine Finset.mem_image.mpr ⟨(toLattice z 0, toLattice z 1),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (hcoord 0),
        Finset.mem_Icc.mpr (hcoord 1)⟩, ?_⟩
    change toPlane (toLattice z) = z
    rfl
  exact Finset.mem_product.mpr ⟨hB _ (by linarith [euclNorm_nonneg (toLattice (v i).2)]),
    hB _ (by linarith [euclNorm_nonneg (toLattice (v i).1)])⟩

theorem centreDist_shift (g : StepGrid) (x Y Z : Lattice) :
    g.centreDist (x + g.mat *ᵥ Z) (Y + Z) = g.centreDist x Y := by
  unfold StepGrid.centreDist StepGrid.centre
  simp only [Matrix.mulVec_add, Pi.add_apply, Int.cast_add]
  congr 1
  ring

theorem centreDist_add_le (g : StepGrid) (x r Y : Lattice) :
    g.centreDist (x + r) Y ≤ g.centreDist x Y + euclNorm r := by
  have h (z : Lattice) : g.centreDist z Y =
      ‖(⟨z 0 - g.centre Y 0, z 1 - g.centre Y 1⟩ : ℂ)‖ := by
    rw [StepGrid.centreDist, Complex.norm_def, Complex.normSq_mk]
    congr 1
    ring
  rw [h, h, euclNorm_eq_complex]
  convert norm_add_le (⟨x 0 - g.centre Y 0, x 1 - g.centre Y 1⟩ : ℂ)
    (⟨(r 0 : ℝ), r 1⟩ : ℂ) using 2
  apply Complex.ext <;> simp <;> ring

theorem parentDist_add_le (X : TorusChain) (i : ℕ) {g : StepGrid}
    (hT : (X.per i).IsCoarse g (X.per (i + 1))) (x : X.Grp i) (r : Lattice) :
    X.liftParentDist g i (x + (X.per i).proj r) ((X.per i).blockOf g (X.per (i + 1)) x) ≤
      g.centreDist ((X.per i).lift x) (g.index ((X.per i).lift x)) + euclNorm r := by
  let T := X.per i
  let U := X.per (i + 1)
  let y := x + T.proj r
  have h : T.proj (T.lift y - (T.lift x + r)) = 0 := by
    rw [map_sub, map_add, T.proj_lift, T.proj_lift]
    exact sub_self _
  obtain ⟨z, hz, he⟩ := (hT _).mp h
  have he' : T.lift y = T.lift x + r + g.mat *ᵥ z := by abel_nf at he ⊢; rw [← he]; abel
  let Y := g.index (T.lift x)
  have hZ : U.proj (Y + z) = U.proj Y := by rw [map_add, hz, add_zero]
  refine (ciInf_le (f := fun Y : {z : Lattice // U.proj z = U.proj (g.index (T.lift x))} =>
    g.centreDist (T.lift y) Y) ?_ ⟨Y + z, hZ⟩).trans ?_
  · exact ⟨0, by rintro _ ⟨_, rfl⟩; exact Real.sqrt_nonneg _⟩
  · change g.centreDist (T.lift y) (Y + z) ≤ _
    rw [he', centreDist_shift]
    exact centreDist_add_le g _ _ _

end

end SigmaModel.LiftFlat
