module

public import Phi44.Defs.S8a.StepObjects
import Phi44.Proofs.S8a.StepA.Quadratic

/-!
# Removing the fitted mass term

Paper lines 1863–1865 apply the energy expansion to
(H_m-\nu r_m Q_1) with fitted mass coordinate zero. The quartic
and higher-order entries and the coordinate remainder are preserved.
-/

open Matrix MeasureTheory ProbabilityTheory

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N] {θ t ν r g ε ϱ' : ℝ} {H : TorusField N → ℝ}

private theorem stepA_massSub_hessian (hH : ContDiff ℝ 2 H)
    (hA : (refInvDerivT b m N ν t)ᵀ = refInvDerivT b m N ν t) (φ : TorusField N) :
    hessian (fun ψ => H ψ - ν * r * massQuad b m N ν t ψ) φ =
      hessian H φ - (ν * r) • refInvDerivT b m N ν t := by
  let Q : TorusField N → ℝ := massQuad b m N ν t
  have hQ : ContDiff ℝ 2 Q := (stepA_quad_smooth (refInvDerivT b m N ν t)).of_le (by simp)
  have he : hessian Q φ = refInvDerivT b m N ν t := stepA_quad_hessian _ hA φ
  ext x y
  have hf : hessian (H - (ν * r) • Q) φ x y =
      hessian H φ x y - (ν * r) * hessian Q φ x y := by
    have hs : ContDiffAt ℝ 2 ((ν * r) • Q) φ := (hQ.const_smul (ν * r)).contDiffAt
    simp only [hessian, Matrix.of_apply, derivEntry]
    rw [iteratedFDeriv_sub_apply hH.contDiffAt hs, iteratedFDeriv_const_smul_apply hQ.contDiffAt]
    simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]
  rw [he] at hf
  exact hf

private theorem stepA_massSub_higher {k : ℕ} (hk : 3 ≤ k) (hH : ContDiff ℝ k H)
    (φ : TorusField N) (xs : Fin k → TorusSite N) :
    derivEntry k (fun ψ => H ψ - ν * r * massQuad b m N ν t ψ) φ xs = derivEntry k H φ xs := by
  let Q : TorusField N → ℝ := massQuad b m N ν t
  have hQ : ContDiff ℝ k Q := (stepA_quad_smooth (refInvDerivT b m N ν t)).of_le (by simp)
  have hz : iteratedFDeriv ℝ k Q = 0 := stepA_quad_higher _ hk
  change derivEntry k (H - (ν * r) • Q) φ xs = derivEntry k H φ xs
  have hs : ContDiffAt ℝ k ((ν * r) • Q) φ := (hQ.const_smul (ν * r)).contDiffAt
  unfold derivEntry
  rw [iteratedFDeriv_sub_apply hH.contDiffAt hs, iteratedFDeriv_const_smul_apply hQ.contDiffAt, hz]
  simp

/-- Subtracting the quadratic fitted mass leaves all four components
of the remainder unchanged. -/
public theorem stepA_massSub_remainder (hR : RemainderLE b m N ϱ' θ t H ν r g ε)
    (hA : (refInvDerivT b m N ν t)ᵀ = refInvDerivT b m N ν t)
    (hL : IsLatticeSymmetric (massQuad b m N ν t))
    (hT : matrixTotal (refInvDerivT b m N ν t) ≠ 0) :
    RemainderLE b m N ϱ' θ t (fun φ => H φ - ν * r * massQuad b m N ν t φ) ν 0 g ε := by
  let A := refInvDerivT b m N ν t
  let Q := massQuad b m N ν t
  let H₀ := fun φ => H φ - ν * r * Q φ
  obtain ⟨⟨hb, hodd, hN, hθ, hc⟩, hF2, hF4, h6, h8⟩ := hR
  obtain ⟨⟨ht, hsize, hH, heven, hsym, hInt2⟩, hν, hInt4, hInt6, hψ, hr, hg⟩ := hc
  have hQ : ContDiff ℝ 8 Q := (stepA_quad_smooth A).of_le (by simp)
  have hH₀ : ContDiff ℝ 8 H₀ := hH.sub (hQ.const_smul (ν * r))
  have hHd (φ : TorusField N) : hessian H₀ φ = hessian H φ - (ν * r) • A :=
    stepA_massSub_hessian (hH.of_le (by norm_num)) hA φ
  have hHd' (φ : TorusField N) (xs : Fin 2 → TorusSite N) :
      derivEntry 2 H₀ φ xs = derivEntry 2 H φ xs - ν * r * A (xs 0) (xs 1) := by
    have hh := congrFun (congrFun (hHd φ) (xs 0)) (xs 1)
    have hxs : ![xs 0, xs 1] = xs := by funext i; fin_cases i <;> rfl
    simpa only [hessian, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hxs] using hh
  have h4 (φ : TorusField N) (xs : Fin 4 → TorusSite N) :
      derivEntry 4 H₀ φ xs = derivEntry 4 H φ xs := stepA_massSub_higher (by decide) (hH.of_le (by norm_num)) φ xs
  have h6' (φ : TorusField N) (xs : Fin 6 → TorusSite N) :
      derivEntry 6 H₀ φ xs = derivEntry 6 H φ xs := stepA_massSub_higher (by decide) (hH.of_le (by norm_num)) φ xs
  have h8' (φ : TorusField N) (xs : Fin 8 → TorusSite N) :
      derivEntry 8 H₀ φ xs = derivEntry 8 H φ xs := stepA_massSub_higher (by decide) hH φ xs
  have hAvg : refAvgHessian b m N ν t H₀ = refAvgHessian b m N ν t H - (ν * r) • A := by
    ext x y
    have hp : IsProbabilityMeasure (refLaw b m N ν t) := by unfold refLaw; infer_instance
    simp only [refAvgHessian, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    simp_rw [hessian, Matrix.of_apply, hHd', Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [integral_sub (hInt2 ν hν ![x, y]) (integrable_const _)]
    simp
  have hB : coordB b m N t H₀ ν = coordF2 b m N t H ν r := by
    simp only [coordB, coordF2, hAvg, A]
    abel
  have hBT : matrixTotal (coordB b m N t H₀ ν) = 0 := by
    rw [hB, coordF2]
    simpa only [matrixTotal, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, sub_eq_zero] using hr.symm
  have hψ₀ : coordPsi b m N t H₀ ν = 0 := by
    rw [coordPsi, shapeDefect, hBT, zero_mul, zero_div, sub_zero, hB, coordF2, secondMoment]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    simp_rw [mul_left_comm (firstCoordSq _) (ν * r), ← Finset.mul_sum]
    have hψ' : secondMoment (coordB b m N t H ν) -
        (ν * r) * secondMoment (refInvDerivT b m N ν t) = 0 := by
      unfold coordPsi shapeDefect at hψ
      rw [← hr, mul_right_comm (ν * r), mul_div_cancel_right₀ _ hT] at hψ
      exact hψ
    exact hψ'
  have hAvg4 : refAvgDeriv b m N ν t 4 H₀ = refAvgDeriv b m N ν t 4 H := by
    funext xs
    unfold refAvgDeriv
    simp only [h4]
  have hg₀ : 6 * ν^2 * g * tensorTotal (quarticProfile b m N ν t) =
      tensorTotal (refAvgDeriv b m N ν t 4 H₀) := by rw [hAvg4]; exact hg
  have heven₀ (φ : TorusField N) : H₀ (-φ) = H₀ φ := by
    simp only [H₀, heven, Q, massQuad, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  have hLQ : IsLatticeSymmetric Q := hL
  have hsym₀ : IsLatticeSymmetric H₀ :=
    ⟨fun a φ => by simp only [H₀, hsym.1 a φ, hLQ.1 a φ],
      fun σ φ => by simp only [H₀, hsym.2.1 σ φ, hLQ.2.1 σ φ],
      fun i φ => by simp only [H₀, hsym.2.2 i φ, hLQ.2.2 i φ]⟩
  have hset : CoordsSetting b m N θ t H₀ := ⟨ht, hsize, hH₀, heven₀, hsym₀, fun u hu xs => by
    have : IsProbabilityMeasure (refLaw b m N u t) := by unfold refLaw; infer_instance
    simp_rw [hHd']
    exact (hInt2 u hu xs).sub (integrable_const _)⟩
  have hc₀ : IsCoords b m N θ t H₀ ν 0 g :=
    ⟨hset, hν, fun xs => by simpa only [h4] using hInt4 xs,
      fun xs => by simpa only [h6'] using hInt6 xs, hψ₀, by simp [hBT], hg₀⟩
  change RemainderLE b m N ϱ' θ t H₀ ν 0 g ε
  refine ⟨⟨hb, hodd, hN, hθ, hc₀⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    simpa only [coordF2, hB, mul_zero, zero_smul, sub_zero] using hF2 x
  · intro xs
    simpa only [coordF4, hAvg4] using hF4 xs
  · intro xs
    simpa only [refAvgDeriv, h6'] using h6 xs
  · intro φ xs
    simpa only [h8'] using h8 φ xs

end Phi44.Proofs
