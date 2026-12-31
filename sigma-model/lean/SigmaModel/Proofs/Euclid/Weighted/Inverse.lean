module

public import SigmaModel.Proofs.Euclid.Weighted.Blocks
public import SigmaModel.Proofs.Euclid.Weighted.Tests
public import SigmaModel.Proofs.Euclid.Weighted.Tensor
public import SigmaModel.Proofs.Euclid.Weighted.Energy
public import SigmaModel.Proofs.Euclid.Inverse.Exists
public import SigmaModel.Proofs.Euclid.Inverse.Energy

/-! EuclidWeightedInverse, P2:L2507–2509: solve for each source block separately. -/

public section

namespace SigmaModel

open MeasureTheory Finset EuclidWeighted
open scoped NNReal ENNReal
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
variable {d j : ℕ} {γ a M b : ℝ} {W : EuclidCoords ι d → ℝ} {B : ι → ι → ℝ}

private theorem pointWeight (hB : EuclidRange W B a M)
    (y : Fin j → ι) :
    ∀ k x z, |(euclidRate γ a M * dist x (y k)) -
      (euclidRate γ a M * dist z (y k))| ≤ euclidRate γ a M * dist x z := by
  have hr : 0 ≤ euclidRate γ a M :=
    le_min hB.1.le (Real.sqrt_nonneg _)
  intro k x z
  rw [← mul_sub, abs_mul, abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left (abs_dist_sub_le _ _ _) hr

private theorem entry_bound (he : EuclidWeightedEnergy.Stmt)
    (hj : 0 < j) (hb : 0 < b) (hW : EuclidPotential W γ) (hB : EuclidRange W B a M)
    (f u : EuclidCoords ι d → EuclidTensor ι d j)
    (du : EuclidCoords ι d → EuclidIndex ι d j → EuclidCoord ι d → ℝ)
    (y : Fin j → ι) (hs : EuclidSolves b W (fun z => sourceBlock y (f z)) u du)
    (p : ℝ≥0) (hp : 2 ≤ p)
    (hf : MemLp (fun z => euclidBlock (f z) y) (p : ℝ≥0∞) (euclidLaw b W))
    (x : Fin j → ι) :
    MemLp (fun z => euclidBlock (u z) x) (p : ℝ≥0∞) (euclidLaw b W) ∧
      euclidLp (euclidLaw b W) p (fun z => euclidBlock (u z) x) ≤
        2 / (j * γ) * Real.exp (-euclidRate γ a M * euclidDist x y) *
          euclidLp (euclidLaw b W) p (fun z => euclidBlock (f z) y) := by
  let μ := euclidLaw b W
  let w : Fin j → ι → ℝ := fun k x => euclidRate γ a M * dist x (y k)
  let F := fun z => (WithLp.toLp 2 (sourceBlock y (f z)) :
    EuclideanSpace ℝ (EuclidIndex ι d j))
  have hF2 : MemLp F 2 μ := memLp_toLp.mpr hs.2.1
  have hfn (z : EuclidCoords ι d) : ‖F z‖ = ‖euclidBlock (f z) y‖ := source_norm _ _
  have hF : MemLp F (p : ℝ≥0∞) μ :=
    hf.mono hF2.aestronglyMeasurable (Filter.Eventually.of_forall fun z => (hfn z).le)
  have hfLp : euclidLp μ p F = euclidLp μ p (fun z => euclidBlock (f z) y) := by
    unfold euclidLp
    rw [eLpNorm_congr_norm_ae hF.aestronglyMeasurable hf.aestronglyMeasurable
      (Filter.Eventually.of_forall hfn)]
  have hfwt (z : EuclidCoords ι d) :
      (fun A => tensorWeight w A * sourceBlock y (f z) A) = sourceBlock y (f z) := by
    funext A
    by_cases hA : siteTuple A = y
    · have h (k : Fin j) : (A k).1 = y k := congrFun hA k
      simp [tensorWeight, w, sourceBlock, hA, h]
    · simp [sourceBlock, hA]
  have hwt : (fun z => (WithLp.toLp 2
      (fun A => Real.exp (∑ k, w k (A k).1) * sourceBlock y (f z) A) :
      EuclideanSpace ℝ (EuclidIndex ι d j))) = F := by
    funext z
    exact congrArg (WithLp.toLp 2) (hfwt z)
  have hh := he d j γ a M b W B hj hb hW hB _ u du hs p w hp (pointWeight hB y)
  simp only [hwt] at hh
  obtain ⟨hU, hULp⟩ := hh hF
  let U := fun z => (WithLp.toLp 2 (fun A => tensorWeight w A * u z A) :
    EuclideanSpace ℝ (EuclidIndex ι d j))
  change MemLp U (p : ℝ≥0∞) μ at hU
  change euclidLp μ p U ≤ _ * euclidLp μ p F at hULp
  let s := Real.exp (-euclidRate γ a M * euclidDist x y)
  have hspos : 0 < s := Real.exp_pos _
  have hblock (z : EuclidCoords ι d) :
      euclidBlock (fun A => tensorWeight w A * u z A) x =
        Real.exp (euclidRate γ a M * euclidDist x y) • euclidBlock (u z) x := by
    ext t
    change Real.exp (∑ k, euclidRate γ a M * dist (x k) (y k)) *
        u z (fun k => (x k,t k)) =
      Real.exp (euclidRate γ a M * euclidDist x y) * u z (fun k => (x k,t k))
    rw [euclidDist, mul_sum]
  have hn (z : EuclidCoords ι d) : ‖euclidBlock (u z) x‖ ≤ ‖s • U z‖ := by
    have hh := block_norm_le (fun A => tensorWeight w A * u z A) x
    rw [hblock, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hh
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hspos]
    rw [show s = (Real.exp (euclidRate γ a M * euclidDist x y))⁻¹ from by
      unfold s; rw [neg_mul, Real.exp_neg]]
    exact (le_inv_mul_iff₀ (Real.exp_pos _)).2 hh
  have hblock2 : MemLp (fun z => euclidBlock (u z) x) 2 μ :=
    memLp_toLp.mpr fun t => hs.1.1 _
  have hbLp := (hU.const_smul s).mono hblock2.aestronglyMeasurable
    (Filter.Eventually.of_forall hn)
  refine ⟨hbLp, ?_⟩
  have hmono := (ENNReal.toReal_le_toReal hbLp.eLpNorm_ne_top
    (hU.const_smul s).eLpNorm_ne_top).2
    (eLpNorm_mono hbLp.aestronglyMeasurable hn)
  change euclidLp μ p (fun z => euclidBlock (u z) x) ≤ euclidLp μ p (s • U) at hmono
  have hscale : euclidLp μ p (s • U) = s * euclidLp μ p U := by
    unfold euclidLp
    rw [eLpNorm_const_smul, ENNReal.toReal_mul]
    simp [Real.norm_eq_abs, abs_of_pos hspos]
  rw [hscale] at hmono
  calc
    _ ≤ s * euclidLp μ p U := hmono
    _ ≤ s * (2 / (j * γ) * euclidLp μ p F) :=
      mul_le_mul_of_nonneg_left hULp hspos.le
    _ = _ := by rw [hfLp]; ring

/-- Weighted entry bounds from the inverse existence, uniqueness, and energy estimates. -/
private theorem weightedInverse (hn : EuclidNormalize.Stmt)
    (hex : EuclidInverseExists.Stmt) (huniq : EuclidInverseEnergy.Stmt)
    (he : EuclidWeightedEnergy.Stmt) : EuclidWeightedInverse.Stmt := by
  intro ι _ _ _ d j γ a M b W B hj hb hW hB f u du hs μ p hp hf x
  have hf2 (y : Fin j → ι) (A : EuclidIndex ι d j) :
      MemLp (fun z => sourceBlock y (f z) A) 2 μ := by
    by_cases h : siteTuple A = y
    · simpa [sourceBlock, h] using hs.2.1 A
    · simp [sourceBlock, h]
  choose v dv _ _ hv using fun y : Fin j → ι =>
    hex d j γ b W hj hb hW (fun z => sourceBlock y (f z)) (hf2 y)
  have hvsum := sum_solves hn hb hW (fun y z => sourceBlock y (f z)) v dv hv
  simp only [source_sum] at hvsum
  have hEq := ((huniq d j γ b W hj hb hW f u du hs).2 _ _ hvsum).1
  have hentry (y : Fin j → ι) := entry_bound he hj hb hW hB f (v y) (dv y) y
    (hv y) p hp (hf y) x
  let g := fun y z => euclidBlock (v y z) x
  have hg (y : Fin j → ι) : MemLp (g y) (p : ℝ≥0∞) μ := (hentry y).1
  have hsum : MemLp (fun z => ∑ y, g y z) (p : ℝ≥0∞) μ :=
    memLp_finsetSum _ fun y _ => hg y
  have hae : (fun z => ∑ y, g y z) =ᵐ[μ] (fun z => euclidBlock (u z) x) := by
    filter_upwards [hEq] with z hz
    rw [hz]
    ext t
    simp [g, euclidBlock]
  refine ⟨hsum.ae_eq hae, ?_⟩
  have hLp : euclidLp μ p (fun z => euclidBlock (u z) x) ≤
      ∑ y, euclidLp μ p (g y) := by
    unfold euclidLp
    rw [← eLpNorm_congr_ae hae, ← ENNReal.toReal_sum (fun y _ => (hg y).eLpNorm_ne_top)]
    refine (ENNReal.toReal_le_toReal hsum.eLpNorm_ne_top
      (ENNReal.sum_ne_top.mpr fun y _ => (hg y).eLpNorm_ne_top)).2 ?_
    have hp1 : (1 : ℝ≥0∞) ≤ p := by
      exact_mod_cast (show (1 : ℝ≥0) ≤ p from (by norm_num : (1 : ℝ≥0) ≤ 2).trans hp)
    rw [show (fun z => ∑ y, g y z) = ∑ y, g y by funext z; simp]
    exact eLpNorm_sum_le hp1

  calc
    _ ≤ ∑ y, euclidLp μ p (g y) := hLp
    _ ≤ ∑ y, 2 / (j * γ) * Real.exp (-euclidRate γ a M * euclidDist x y) *
          euclidLp μ p (fun z => euclidBlock (f z) y) :=
      sum_le_sum fun y _ => (hentry y).2
    _ = _ := by simp_rw [mul_assoc, ← mul_sum]

theorem EuclidWeightedInverse.proof : EuclidWeightedInverse.Stmt :=
  weightedInverse EuclidNormalize.proof EuclidInverseExists.proof EuclidInverseEnergy.proof
    EuclidWeightedEnergy.proof

end
end SigmaModel
