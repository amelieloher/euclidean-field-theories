module

public import SigmaModel.Proofs.Tools.Place.Place
public import SigmaModel.Proofs.Lift.Chords.Weights
public import SigmaModel.Proofs.Lift.FlatCost.MeanBranch
public import SigmaModel.Proofs.Lift.SourceExpansion.BlockQuadratic
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel

/-!
# The spatial weights of the source expansion (L4026 and L4042)

Use the same doubled-place distance for fine sites and output block centres.
-/

public section

open scoped Matrix
namespace SigmaModel.LiftSource

open Tools

noncomputable section

variable (X : TorusChain) (g : StepGrid) (i : ℕ)

/-- Fine site or coarse centre, expressed as a doubled place on the fine torus. -/
@[expose] def sourcePlace : X.Grp i ⊕ X.Grp (i + 1) → Lattice :=
  Sum.elim (X.per i).sitePlace (fun Y => g.blockPlace ((X.per (i + 1)).lift Y))

abbrev sourceDist (s t : X.Grp i ⊕ X.Grp (i + 1)) : ℝ :=
  (X.per i).placeDist (sourcePlace X g i s) (sourcePlace X g i t)

theorem sourceDist_nonneg (s t : X.Grp i ⊕ X.Grp (i + 1)) : 0 ≤ sourceDist X g i s t :=
  place_nonneg _ _ _

theorem sourceDist_symm (s t : X.Grp i ⊕ X.Grp (i + 1)) :
    sourceDist X g i s t = sourceDist X g i t s := placeDist_symm _ _ _

theorem sourceDist_triangle (s t u : X.Grp i ⊕ X.Grp (i + 1)) :
    sourceDist X g i s u ≤ sourceDist X g i s t + sourceDist X g i t u :=
  placeDist_triangle _ _ _ _

theorem sourceDist_self (s : X.Grp i ⊕ X.Grp (i + 1)) : sourceDist X g i s s = 0 := by
  refine le_antisymm ((place_le_zero _ _ _).trans ?_) (sourceDist_nonneg X g i _ _)
  simp [euclNorm]

theorem sourceDist_fine (x y : X.Grp i) :
    sourceDist X g i (Sum.inl x) (Sum.inl y) = (X.per i).dist x y := site_place_dist _ _ _

theorem sourceDist_mixed (hT : (X.per i).IsCoarse g (X.per (i + 1))) (x : X.Grp i)
    (Y : X.Grp (i + 1)) :
    sourceDist X g i (Sum.inl x) (Sum.inr Y) = X.liftParentDist g i x Y :=
  (LiftChordProof.parentDist_eq_place X g i hT x Y).symm

theorem sourceDist_coarse (hg : g.IsLawful) (hT : (X.per i).IsCoarse g (X.per (i + 1)))
    (Y Z : X.Grp (i + 1)) :
    sourceDist X g i (Sum.inr Y) (Sum.inr Z) = g.side * (X.per (i + 1)).dist Y Z :=
  block_place_dist hg _ _ hT Y Z

theorem sourceDist_parent (hg : g.IsLawful) (hT : (X.per i).IsCoarse g (X.per (i + 1)))
    (x : X.Grp i) :
    sourceDist X g i (Sum.inl x) (Sum.inr ((X.per i).blockOf g (X.per (i + 1)) x)) ≤ g.side :=
  place_near_parent hg _ _ hT x

/-- The exponential mass of the fine sites, measured from an output centre. -/
theorem sourceDist_fine_mass (hg : g.IsLawful) (hT : (X.per i).IsCoarse g (X.per (i + 1)))
    {a : ℝ} (ha : 0 < a) (Y : X.Grp (i + 1)) :
    ∑ x : X.Grp i, Real.exp (-a * sourceDist X g i (Sum.inl x) (Sum.inr Y)) ≤
      Real.exp (a * g.side) * DriftHighPrediction.latticeExpSum a := by
  let T := X.per i
  let U := X.per (i + 1)
  let x₀ := T.siteOf g U Y 0
  have h0 : (0 : Lattice) ∈ g.block := (ObsFold.mem_block hg _).mpr hg.origin
  have hx₀ : T.blockOf g U x₀ = Y := LiftFlat.siteOf_parent hg hT Y ⟨0, h0⟩
  have hnear : sourceDist X g i (Sum.inl x₀) (Sum.inr Y) ≤ g.side := by
    have hh := sourceDist_parent X g i hg hT x₀
    change sourceDist X g i (Sum.inl x₀) (Sum.inr (T.blockOf g U x₀)) ≤ g.side at hh
    rw [hx₀] at hh
    exact hh
  calc
    _ ≤ ∑ x : X.Grp i, Real.exp (a * g.side) * Real.exp (-a * T.dist x x₀) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hd := sourceDist_triangle X g i (Sum.inl x) (Sum.inr Y) (Sum.inl x₀)
      rw [sourceDist_fine, sourceDist_symm X g i (Sum.inr Y)] at hd
      linarith [mul_le_mul_of_nonneg_left hd ha.le,
        mul_le_mul_of_nonneg_left hnear ha.le]
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have hh := (DriftHighPrediction.dist_exp_mass T ha x₀).2
      rw [tsum_fintype] at hh
      calc
        _ = ∑ b, Real.exp (-a * T.dist x₀ b) := Finset.sum_congr rfl
          (fun b _ => by rw [ObsEnergy.dist_symm T b x₀])
        _ ≤ _ := hh

/-- Exponential mass of the coarse centres, in fine units. -/
theorem sourceDist_coarse_mass (hg : g.IsLawful) (hT : (X.per i).IsCoarse g (X.per (i + 1)))
    {a : ℝ} (ha : 0 < a) (Y : X.Grp (i + 1)) :
    ∑ Z : X.Grp (i + 1), Real.exp (-a * sourceDist X g i (Sum.inr Z) (Sum.inr Y)) ≤
      DriftHighPrediction.latticeExpSum a := by
  have hL : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  refine (Finset.sum_le_sum (g := fun Z => Real.exp (-a * (X.per (i + 1)).dist Z Y))
    fun Z _ => ?_).trans ?_
  · rw [sourceDist_coarse X g i hg hT]
    apply Real.exp_le_exp.mpr
    have h := le_mul_of_one_le_left (ObsEnergy.dist_nonneg (X.per (i + 1)) Z Y) hL
    exact mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ha.le)
  · have hh := (DriftHighPrediction.dist_exp_mass (X.per (i + 1)) ha Y).2
    rw [tsum_fintype] at hh
    calc
      _ = ∑ b, Real.exp (-a * (X.per (i + 1)).dist Y b) := Finset.sum_congr rfl
        (fun b _ => by rw [ObsEnergy.dist_symm _ b Y])
      _ ≤ _ := hh

/-- Anchoring each fine-site quartic at its parent also has uniform exponential mass. -/
theorem sourceDist_parent_mass (hg : g.IsLawful) (hT : (X.per i).IsCoarse g (X.per (i + 1)))
    {a : ℝ} (ha : 0 < a) (Y : X.Grp (i + 1)) :
    ∑ x : X.Grp i, Real.exp (-a * sourceDist X g i
      (Sum.inr ((X.per i).blockOf g (X.per (i + 1)) x)) (Sum.inr Y)) ≤
      Real.exp (2 * a * g.side) * DriftHighPrediction.latticeExpSum a := by
  calc
    _ ≤ ∑ x : X.Grp i, Real.exp (a * g.side) *
        Real.exp (-a * sourceDist X g i (Sum.inl x) (Sum.inr Y)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hd := sourceDist_triangle X g i (Sum.inl x)
        (Sum.inr ((X.per i).blockOf g (X.per (i + 1)) x)) (Sum.inr Y)
      have hnear := sourceDist_parent X g i hg hT x
      linarith [mul_le_mul_of_nonneg_left hd ha.le, mul_le_mul_of_nonneg_left hnear ha.le]
    _ ≤ Real.exp (a * g.side) *
        (Real.exp (a * g.side) * DriftHighPrediction.latticeExpSum a) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sourceDist_fine_mass X g i hg hT ha Y) (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add]; ring_nf

end
end SigmaModel.LiftSource
