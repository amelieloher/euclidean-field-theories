module

public import SigmaModel.Defs.Exp.Step

/-! Transport of affine Gaussian samples (TorusSelectionIntegral, paper L1505, L2112). -/

public section

namespace SigmaModel.TorusWeightsProof

open scoped Matrix

/-- Reindexing both coordinates and rows transports the tangent mean. -/
theorem tangentMean_reindex {n : ℕ} {I J R S : Type} [Fintype I] [Fintype J]
    [Fintype R] [Fintype S] (e : I ≃ J) (f : R ≃ S)
    {D : Matrix R I ℝ} {D' : Matrix S J ℝ} {C : Matrix I I ℝ} {C' : Matrix J J ℝ}
    {T : I → Sph n} {T' : J → Sph n} {F : R → Amb n} {F' : S → Amb n}
    (hD : ∀ r x, D' (f r) (e x) = D r x) (hC : ∀ x y, C' (e x) (e y) = C x y)
    (hT : ∀ x, T' (e x) = T x) (hF : ∀ r, F' (f r) = F r) (x : I) :
    tangentMean D' C' T' F' (e x) = tangentMean D C T F x := by
  unfold tangentMean
  rw [hT]
  congr 2
  symm
  apply Fintype.sum_equiv e
  intro y
  rw [hC, hT]
  congr 2
  apply Fintype.sum_equiv f
  intro r
  rw [hD, hF]

end SigmaModel.TorusWeightsProof
