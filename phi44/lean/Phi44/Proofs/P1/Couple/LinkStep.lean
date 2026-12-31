module

public import Phi44.Proofs.P1.Couple.BackwardStep
public import Phi44.Proofs.P1.Couple.Regression

/-! Combining the link kernel with the Gaussian regression and carrying
the directional error to the next level, paper lines 3293–3301. -/

namespace Phi44.Proofs

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- A descending link whose residual covariance satisfies the Gaussian
regression identity preserves both prescribed marginals. Its directional
error is bounded by the kernel cost and the transported upper error. -/
public theorem coupling_backward_gaussian_step {X Y : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (P : Measure ((Y → ℝ) × (Y → ℝ))) [IsProbabilityMeasure P]
    (A : Matrix X Y ℝ) (D : Matrix Y Y ℝ) (S C : Matrix X X ℝ) (V : (X → ℝ) → ℝ)
    (hD : D.PosSemidef) (hS : S.PosSemidef) (hC : C.PosSemidef)
    (hCov : C = S + (A * D) * Aᵀ) (hP : P.map Prod.snd = centredGaussian D)
    (κ : Kernel (X → ℝ) ((X → ℝ) × (X → ℝ))) [IsMarkovKernel κ]
    (hGauss : ∀ a, (κ a).map (fun p => p.2 - a) = centredGaussian S)
    (hGibbs : ∀ᵐ a ∂P.map (fun p => A *ᵥ p.1), (κ a).map Prod.fst = linkLaw S V a)
    (μ : Measure (X → ℝ))
    (hμ : ∀ f : (X → ℝ) → ℝ≥0∞, Measurable f →
      (∫⁻ a, ∫⁻ x, f x ∂linkLaw S V a ∂P.map (fun p => A *ᵥ p.1)) = ∫⁻ x, f x ∂μ)
    (L : (X → ℝ) → ℝ≥0∞)
    (hL : ∀ v, (∫⁻ a, ∫⁻ p, ENNReal.ofReal ((v ⬝ᵥ (p.1 - p.2)) ^ 2)
      ∂κ a ∂P.map (fun p => A *ᵥ p.1)) ^ (1 / 2 : ℝ) ≤ L v) :
    ∃ Q : Measure ((X → ℝ) × (X → ℝ)), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = μ ∧ Q.map Prod.snd = centredGaussian C ∧
      ∀ v : X → ℝ,
        eLpNorm (fun p : (X → ℝ) × (X → ℝ) => v ⬝ᵥ (p.1 - p.2)) 2 Q ≤
          L v + eLpNorm (fun p : (Y → ℝ) × (Y → ℝ) => (Aᵀ *ᵥ v) ⬝ᵥ (p.1 - p.2)) 2 P := by
  obtain ⟨Q, hQ, hQ₁, hQ₂, hcost⟩ :=
    coupling_backward_step P A S V κ hGauss hGibbs μ hμ
  have hresProb : IsProbabilityMeasure (centredGaussian S) := by
    unfold centredGaussian
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  let f : (Y → ℝ) × (X → ℝ) → (X → ℝ) := fun p => p.2 + A *ᵥ p.1
  let R : ((Y → ℝ) × (Y → ℝ)) × (X → ℝ) → (Y → ℝ) × (X → ℝ) :=
    Prod.map Prod.snd id
  have hf : Measurable f := measurable_snd.add ((coupling_mulVec_measurable A).comp measurable_fst)
  have hR : Measurable R := measurable_snd.prodMap measurable_id
  have hmap : (P.prod (centredGaussian S)).map R = (centredGaussian D).prod (centredGaussian S) := by
    change (P.prod (centredGaussian S)).map (Prod.map Prod.snd id) = _
    rw [← Measure.map_prod_map P (centredGaussian S) measurable_snd measurable_id, hP, Measure.map_id]
  refine ⟨Q, hQ, hQ₁, ?_, fun v => (hcost v).trans (add_le_add ?_ le_rfl)⟩
  · rw [hQ₂]
    change ((P.prod (centredGaussian S)).map (f ∘ R)) = _
    rw [← Measure.map_map hf hR, hmap]
    exact coupling_gaussian_backward_law A D S C hD hS hC hCov
  · have hm : Measurable (fun p : ((Y → ℝ) × (Y → ℝ)) × ((X → ℝ) × (X → ℝ)) =>
        v ⬝ᵥ (p.2.1 - p.2.2)) := by
      unfold dotProduct
      fun_prop
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hm.aestronglyMeasurable]
    have htwo : (2 : ℝ≥0∞).toReal = 2 := by simp
    rw [htwo]
    have hpw (x : ℝ) : ENNReal.ofReal |x| ^ (2 : ℝ) = ENNReal.ofReal (x ^ 2) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    simp only [Real.enorm_eq_ofReal_abs, hpw]
    rw [coupling_link_cost]
    exact hL v

end Phi44.Proofs
