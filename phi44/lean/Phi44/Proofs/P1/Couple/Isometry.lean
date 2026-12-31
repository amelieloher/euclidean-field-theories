module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend

/-!
# Extension from the finite Gaussian pairings

The Hilbert-space extension in Step 5 of Theorem C, paper line 3356.
-/

open scoped InnerProductSpace

namespace Phi44.Proofs

variable {ι 𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Equality of the pairwise inner products constructs the isometry on the
completed span of the Fourier characters. -/
public theorem coupling_isometry_of_pairwise_inner (a : ι → E) (b : ι → F)
    (hDense : (Submodule.span 𝕜 (Set.range a)).topologicalClosure = ⊤)
    (hInner : ∀ i j, ⟪a i, a j⟫_𝕜 = ⟪b i, b j⟫_𝕜) :
    ∃ U : E →ₗᵢ[𝕜] F, ∀ i, U (a i) = b i := by
  let A := Finsupp.linearCombination 𝕜 a
  let B := Finsupp.linearCombination 𝕜 b
  have hGram (v w : ι →₀ 𝕜) : ⟪A v, A w⟫_𝕜 = ⟪B v, B w⟫_𝕜 := by
    simp only [A, B, Finsupp.linearCombination_apply, Finsupp.sum_inner,
      Finsupp.inner_sum, inner_smul_left, inner_smul_right, hInner]
  have hker : LinearMap.ker A ≤ LinearMap.ker B := by
    intro v hv
    have hz : A v = 0 := LinearMap.mem_ker.mp hv
    rw [LinearMap.mem_ker, ← inner_self_eq_zero (𝕜 := 𝕜), ← hGram, hz, inner_zero_left]
  let L : LinearMap.range A →ₗ[𝕜] F :=
    ((LinearMap.ker A).liftQ B hker).comp A.quotKerEquivRange.symm.toLinearMap
  have hL (v : ι →₀ 𝕜) (hv : A v ∈ LinearMap.range A) : L ⟨A v, hv⟩ = B v := by
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  have hLinner (x y : LinearMap.range A) : ⟪L x, L y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
    obtain ⟨v, hv⟩ := LinearMap.mem_range.mp x.property
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp y.property
    have hx : x = ⟨A v, LinearMap.mem_range_self A v⟩ := Subtype.ext hv.symm
    have hy : y = ⟨A w, LinearMap.mem_range_self A w⟩ := Subtype.ext hw.symm
    rw [hx, hy, hL, hL]
    exact (hGram v w).symm
  let I := L.isometryOfInner hLinner
  let j := (LinearMap.range A).subtypeₗᵢ
  let U := I.toContinuousLinearMap.extend j.toContinuousLinearMap
  have hj : DenseRange j.toContinuousLinearMap := by
    change Dense (Set.range (@Subtype.val E (LinearMap.range A : Set E)))
    rw [Subtype.range_coe, Submodule.dense_iff_topologicalClosure_eq_top]
    simpa only [A, Finsupp.range_linearCombination] using hDense
  have hU (x : LinearMap.range A) : U (j x) = I x :=
    ContinuousLinearMap.extend_eq I.toContinuousLinearMap hj j.isometry.isUniformInducing x
  have hnorm : ∀ x : E, ‖U x‖ = ‖x‖ := by
    have hh := hj.equalizer (continuous_norm.comp U.continuous) continuous_norm (by
      funext x
      change ‖U (j x)‖ = ‖j x‖
      rw [hU, I.norm_map, j.norm_map])
    exact congrFun hh
  refine ⟨⟨U.toLinearMap, hnorm⟩, fun i => ?_⟩
  let v : ι →₀ 𝕜 := Finsupp.single i 1
  have hA : A v = a i := by simp only [A, v, Finsupp.linearCombination_single, one_smul]
  have hB : B v = b i := by simp only [B, v, Finsupp.linearCombination_single, one_smul]
  let x : LinearMap.range A := ⟨A v, LinearMap.mem_range_self A v⟩
  have hx : j x = a i := hA
  change U (a i) = b i
  rw [← hx, hU]
  exact (hL v _).trans hB

end Phi44.Proofs
