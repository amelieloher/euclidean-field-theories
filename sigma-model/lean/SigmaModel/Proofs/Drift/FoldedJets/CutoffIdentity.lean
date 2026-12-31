module

public import SigmaModel.Proofs.Drift.FoldedJets.WeightGerms
public import SigmaModel.Proofs.Drift.FoldedJets.SampleTangent
import SigmaModel.Proofs.Exp.FreeGaussian.Chart

/-!
# Equality of the compactly cut off conditional integrals, L2219–2236.
The chart-independent spherical volume and fixed Gaussian determinant
cancel between the two exact representations.
-/

public section

namespace SigmaModel.DriftFoldedJets

open MeasureTheory Filter
open scoped Matrix Kronecker Topology

noncomputable section


variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
    [DecidableEq X] [DecidableEq Y] {d : ℕ} (I : SigmaModel.FormalInput X Y)
    (v : Y → Amb d)

theorem conditional_cutoff_equality {κ : Lattice → ℝ} (D : ExactInputData I κ) (k : ℕ) :
    let ν := Bg.gaussianCoords 0 (Matrix.of I.ops.cov ⊗ₖ
      (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ))
    (fun g => ∫ z, let w := parentLin I v g z + scaledMean I v g
      cutoff k (commonProjection I v g w,w) * Real.exp (parentPhase I v κ g w) ∂ν) =ᶠ[𝓝[>] 0]
    fun g => ∫ z, let w := commonLin z + commonMean I v
      cutoff k (w,parentProjection I v g w) * Real.exp (commonPhase I v κ g w) ∂ν := by
  intro ν
  let A := Matrix.of I.full
  let C := Matrix.of I.ops.cov
  let T : X → Sph (d+1) := commonRef
  have hA : (Aᵀ*A).PosDef := by rw [full_gram I, D.precision]; exact D.covariance.inv
  have hs : ∀ᶠ g : ℝ in 𝓝 0, g*(2*((k+1:ℕ):ℝ)) ≤ 1/2 := by
    have hc : ContinuousAt (fun g : ℝ => g*(2*((k+1:ℕ):ℝ))) 0 := by fun_prop
    exact (hc.eventually_lt_const (by norm_num)).mono fun _ h => h.le
  filter_upwards [parent_weight_germ I v D k, common_weight_germ I v D k,
    (parent_ref_near I v).filter_mono nhdsWithin_le_nhds,
    hs.filter_mono nhdsWithin_le_nhds, (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] 0)]
    with g hp hc hv hsize hg
  have hg0 : 0 < g := hg
  let P := parentSpin I v g
  let f := commonTest I v κ g k
  have hT : ∀ x, (T x : Amb (d+1)) = pole d := fun _ => rfl
  have hP : ∀ x, (P x : Amb (d+1)) = scaledRef I v g x :=
    parent_spin_val I v g hv.1
  have hf := common_test_measurable I v κ g k
  have hb := common_test_bounded I v κ g k
  have hpos : 0 < d+1 := by omega
  have h₁ := scaled_gaussian_integral_pos hpos P A C (scaledOffset I v g) g f D.covariance
    hA hg0 hf hb (common_test_cap_support I v κ g k P (.inr hP))
    (common_test_graph_support I v κ g k P (.inr hP) hg0 hsize)
  have h₂ := scaled_gaussian_integral_pos hpos T A C (commonOffset (X := X) v) g f D.covariance
    hA hg0 hf hb (common_test_cap_support I v κ g k T (.inl hT))
    (common_test_graph_support I v κ g k T (.inl hT) hg0 hsize)
  have hp' (z : X × Fin (d+1) → ℝ) :
      scaledGaussianWeight P A C (scaledOffset I v g) g f
        (sampleScaled P A C (scaledOffset I v g) z) =
      let w := parentLin I v g z + scaledMean I v g
      cutoff k (commonProjection I v g w,w) * Real.exp (parentPhase I v κ g w) := by
    have ht (x : X) : inner ℝ (scaledRef I v g x)
        (sampleScaled P A C (scaledOffset I v g) z x) = 0 := by
      rw [← hP]
      exact scaled_sample_tangent P A C _ D.covariance hA z x
    rw [hp _ ht, parent_affine_sample I v g hv.1]
  have hc' (z : X × Fin (d+1) → ℝ) :
      scaledGaussianWeight T A C (commonOffset (X := X) v) g f
        (sampleScaled T A C (commonOffset (X := X) v) z) =
      let w := commonLin z + commonMean I v
      cutoff k (w,parentProjection I v g w) * Real.exp (commonPhase I v κ g w) := by
    have ht (x : X) : inner ℝ (pole d)
        (sampleScaled T A C (commonOffset (X := X) v) z x) = 0 :=
      scaled_sample_tangent T A C _ D.covariance hA z x
    rw [hc _ ht, common_sample I v z]
  dsimp only at h₁ h₂ ⊢
  simp_rw [hp'] at h₁
  simp_rw [hc'] at h₂
  have hvol : 0 < chartJ0 (d+1)^Fintype.card X :=
    pow_pos (FreeGaussian.chartJ0_pos hpos) _
  have hfac : 0 < (2*Real.pi/(g^2)⁻¹)^
      (((((d+1:ℕ):ℝ)-1)*Fintype.card X/2)) *
      C.det^((((d+1:ℕ):ℝ)-1)/2) := by
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos
      D.covariance.det_pos _)
  have eq := h₁.symm.trans h₂
  exact mul_left_cancel₀ hfac.ne' (mul_left_cancel₀ hvol.ne' eq)

end

end SigmaModel.DriftFoldedJets


