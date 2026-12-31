module

public import SigmaModel.Proofs.Spin.Covariance.LeadingDecay
public import SigmaModel.Proofs.Spin.Covariance.RankOne
public import SigmaModel.Proofs.Obs.Fold.SquareAverage
public import SigmaModel.Proofs.Obs.Fold.NormalEquations
public import SigmaModel.Proofs.Spin.ErrorFields.JointMoments

/-! L3668 and L3688–L3691. The two periodized row forms use the
same invariance, and the rank-one identification preserves covariance. -/

public section

namespace SigmaModel.SpinCovarianceProof

open MeasureTheory ProbabilityTheory Bg SpinSource ObsTorus ObsFold
open scoped Matrix RealInnerProductSpace

/-- Every rectangular level below the terminal one has period vectors
which are block translations. -/
theorem rectangle_block_shift (φ : ℝ → ℝ) (L t w j i : ℕ) (hi : i < j)
    (z : Lattice) :
    rectangleShift (towerSide L t j i) (towerSide L w j i) z =
      (ordinaryGrid φ L).mat *ᵥ
        rectangleShift (towerSide L t j (i+1)) (towerSide L w j (i+1)) z := by
  funext k
  rw [ordinary_mulVec]
  fin_cases k <;> simp [rectangleShift,towerSide_eq_mul L _ hi,mul_assoc]

/-- A uniform planar weighted row budget bounds every folded entry. -/
theorem folded_entry_bound {G : Type} [AddCommGroup G] [Fintype G]
    (T : Periods G) (a K : ℝ) (ha : 0 ≤ a) (C : Lattice → Lattice → ℝ)
    (hC : KernelLe (fun x y => euclNorm (x-y)) a C K K) (x y : G) :
    |foldKernel T.lift T.proj C x y| ≤ K := by
  classical
  have h := folded_covariance_row T ha C hC x
  have h' := (Finset.single_le_sum (s := Finset.univ)
    (f := fun z => Real.exp (a*T.dist x z)*|foldKernel T.lift T.proj C x z|)
    (fun _ _ => by positivity) (Finset.mem_univ y)).trans h
  exact (le_mul_of_one_le_left (abs_nonneg _)
    (Real.one_le_exp (mul_nonneg ha (Tools.dist_nonneg _ _ _)))).trans h'

/-- Rank-one coordinate identification commutes with the expectation and
preserves the centred inner product. -/
theorem rankOne_covariance {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (F G : Ω → Tensor n 1) (hF : Integrable F μ) (hG : Integrable G μ) :
    spinContractedCovariance μ (fun q => spinRankOne (F q)) (fun q => spinRankOne (G q)) =
      spinContractedCovariance μ F G := by
  let I : Tensor n 1 ≃ₗᵢ[ℝ] Amb n :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.funUnique (Fin 1) (Fin n))
  simp_rw [rankOne_eq]
  unfold spinContractedCovariance
  change (∫ q, inner ℝ (I (F q)-∫ v, I (F v) ∂μ)
    (I (G q)-∫ v, I (G v) ∂μ) ∂μ) = _
  have heF : (∫ v, I (F v) ∂μ) = I (∫ v, F v ∂μ) :=
    I.toContinuousLinearMap.integral_comp_comm hF
  have heG : (∫ v, I (G v) ∂μ) = I (∫ v, G v ∂μ) :=
    I.toContinuousLinearMap.integral_comp_comm hG
  simp_rw [heF,heG,← map_sub,I.inner_map_map]

/-- The scalar target conditional covariance is the expectation of the
tensor contracted covariance with the same Bayes law. -/
theorem conditional_rankOne {n i : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ} (hn : 3 ≤ n)
    (hr : ∀ k < i+1, (g k).IsRegular Ag ∧ 0 < b k)
    (F G : Config (X.Grp i) n → Tensor n 1)
    (hF : StronglyMeasurable F) (hG : StronglyMeasurable G)
    (A : ℝ) (hB : ∀ q, ‖F q‖ ≤ A ∧ ‖G q‖ ≤ A) :
    spinConditionalCov X g b β (fun q => spinRankOne (F q)) (fun q => spinRankOne (G q)) =
      ∫ V, spinContractedCovariance (LocHistoryProof.bayesKernel X g b β i V) F G
        ∂X.locMarginal g b β (i+1) := by
  let π := LocHistoryProof.bayesKernel (n := n) X g b β i
  let : IsMarkovKernel π := LocHistoryProof.bayes_markov X g b β BlockKernel.proof Ag
    (by omega) hr i (by omega)
  unfold spinConditionalCov
  apply integral_congr_ae
  filter_upwards [] with V
  rw [← LocHistoryProof.bayes_eq_below X g b β BlockKernel.proof Ag
    (by omega) hr i (by omega)]
  exact rankOne_covariance (π V) F G
    (Integrable.of_bound hF.aestronglyMeasurable A (ae_of_all _ fun q => (hB q).1))
    (Integrable.of_bound hG.aestronglyMeasurable A (ae_of_all _ fun q => (hB q).2))

end SigmaModel.SpinCovarianceProof
