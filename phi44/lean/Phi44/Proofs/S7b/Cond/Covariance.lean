module

public import Phi44.Proofs.S7b.Cond.Norm
import Phi44.Proofs.S7b.Cond.Energy
import Phi44.Proofs.S7b.HsBl.ExpGradient

/-! The covariance bound in Proposition 7.9(i), paper lines 1267–1271. -/

open MeasureTheory ProbabilityTheory

namespace Phi44.Proofs

variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private theorem cond_integral_pair {μ : Measure (X → ℝ)}
    {u v : (X → ℝ) → X → ℝ} (hU : ∀ i, MemLp (fun z => u z i) 2 μ)
    (hV : ∀ i, MemLp (fun z => v z i) 2 μ) :
    |∫ z, ∑ i, u z i * v z i ∂μ| ≤
      √(∫ z, condNormFour (u z) ^ 2 ∂μ) * √(∫ z, condNormDual (v z) ^ 2 ∂μ) := by
  have h₁ := condNormFour_memLp hU
  have h₂ := condNormDual_memLp hV
  have hp := integrable_finsetSum Finset.univ fun i _ => (hU i).integrable_mul (hV i)
  have he := cond_integral_holder h₁ h₂ (fun z => by unfold condNormFour; positivity)
    (fun z => by unfold condNormDual; positivity)
  have hpoint (z : X → ℝ) : |∑ i, u z i * v z i| ≤ condNormFour (u z) * condNormDual (v z) :=
    cond_spatial_holder _ _
  calc
    _ ≤ ∫ z, |∑ i, u z i * v z i| ∂μ := abs_integral_le_integral_abs
    _ ≤ _ := (integral_mono hp.abs (h₁.integrable_mul h₂) hpoint).trans he

/-- The weighted screened form and Sobolev bound give covariance decay
through the inverse tested against its weighted solution. -/
public theorem cond_covariance (hInv : HSInverse.ExistsUnique.Stmt)
    (hHS : HelfferSjostrand.Covariance.Stmt)
    {W : (X → ℝ) → ℝ} {a K : ℝ} (ha : 0 < a) (hK : 0 < K)
    (hW : HasBoundedHigherDerivs W) (hH : HessianGE a W) (hP : IsProbabilityMeasure (gibbsLaw W))
    (hExp : ∀ r : ℝ, Integrable (fun z => Real.exp (r * ‖z‖)) (gibbsLaw W))
    (ρ : X → ℝ) (hρ : ∀ i, ρ i ≠ 0)
    (hform : ∀ z v : X → ℝ, condNormFour (fun i => (ρ i)⁻¹ * v i) ^ 2 ≤
      K * ∑ i, ((ρ i)⁻¹ ^ 2 * v i) * ∑ j, sitePartial i (sitePartial j W) z * v j)
    (F₁ F₂ : (X → ℝ) → ℝ) (h₁ : HasExpGradient F₁) (h₂ : HasExpGradient F₂) :
    MemLp F₁ 2 (gibbsLaw W) ∧ MemLp F₂ 2 (gibbsLaw W) ∧
    Integrable (fun z => condNormDual (fun i => ρ i * sitePartial i F₁ z) ^ 2) (gibbsLaw W) ∧
    Integrable (fun z => condNormDual (fun i => (ρ i)⁻¹ * sitePartial i F₂ z) ^ 2) (gibbsLaw W) ∧
    covariance F₁ F₂ (gibbsLaw W) ^ 2 ≤
      K ^ 2 * (∫ z, condNormDual (fun i => ρ i * sitePartial i F₁ z) ^ 2 ∂gibbsLaw W) *
        ∫ z, condNormDual (fun i => (ρ i)⁻¹ * sitePartial i F₂ z) ^ 2 ∂gibbsLaw W := by
  let μ := gibbsLaw W
  let := hP
  obtain ⟨hl₁, hp₁⟩ := HsBl.expGradient_memLp hExp h₁
  obtain ⟨hl₂, hp₂⟩ := HsBl.expGradient_memLp hExp h₂
  let F (z : X → ℝ) (I : Fin 1 → X) := sitePartial (I 0) F₂ z
  obtain ⟨u, hu, _, _⟩ := (hInv X W a ha hW.hasPolyHigherDerivs hH).2 1 (by decide)
    F (fun I => hp₂ (I 0))
  obtain ⟨_, _, _, hCov⟩ := (hHS X W a ha hW.hasPolyHigherDerivs hH).2 F₁ F₂ h₁ h₂
  have hCov := (hCov u hu).2
  obtain ⟨hessInt, hEnergy⟩ := cond_inverse_energy hInv ha hW hH hP
    (fun i => (ρ i)⁻¹) hu
  let U (z : X → ℝ) (i : X) := (ρ i)⁻¹ * u z (fun _ => i)
  let V₁ (z : X → ℝ) (i : X) := ρ i * sitePartial i F₁ z
  let V₂ (z : X → ℝ) (i : X) := (ρ i)⁻¹ * sitePartial i F₂ z
  have hU (i : X) : MemLp (fun z => U z i) 2 μ := (hu.memLp (fun _ => i)).const_mul' _
  have hV₁ (i : X) : MemLp (fun z => V₁ z i) 2 μ := (hp₁ i).const_mul' _
  have hV₂ (i : X) : MemLp (fun z => V₂ z i) 2 μ := (hp₂ i).const_mul' _
  have hiU := (memLp_two_iff_integrable_sq (condNormFour_memLp hU).aestronglyMeasurable).mp
    (condNormFour_memLp hU)
  have hi₁ := (memLp_two_iff_integrable_sq (condNormDual_memLp hV₁).aestronglyMeasurable).mp
    (condNormDual_memLp hV₁)
  have hi₂ := (memLp_two_iff_integrable_sq (condNormDual_memLp hV₂).aestronglyMeasurable).mp
    (condNormDual_memLp hV₂)
  refine ⟨hl₁, hl₂, hi₁, hi₂, ?_⟩
  let p := ∫ z, condNormFour (U z) ^ 2 ∂μ
  let q := ∫ z, condNormDual (V₂ z) ^ 2 ∂μ
  let r := ∫ z, condNormDual (V₁ z) ^ 2 ∂μ
  have hp : 0 ≤ p := integral_nonneg fun _ => sq_nonneg _
  have hq : 0 ≤ q := integral_nonneg fun _ => sq_nonneg _
  have hr : 0 ≤ r := integral_nonneg fun _ => sq_nonneg _
  have hpu : p ≤ K * ∫ z, ∑ i, U z i * V₂ z i ∂μ := by
    have hh := integral_mono hiU (hessInt.const_mul K) fun z => hform z (fun i => u z (fun _ => i))
    rw [integral_const_mul] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left (hEnergy.trans_eq ?_) hK.le)
    apply integral_congr_ae (ae_of_all _ fun z => ?_)
    exact Finset.sum_congr rfl fun i _ => by dsimp [F, U, V₂]; ring
  have hbound : √p ≤ K * √q := by
    have hh := hpu.trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (cond_integral_pair hU hV₂)) hK.le)
    change p ≤ K * (√p * √q) at hh
    by_cases hz : 0 < √p
    · apply le_of_mul_le_mul_right _ hz
      rw [← sq, Real.sq_sqrt hp]
      exact hh.trans_eq (by ring)
    · exact (le_of_not_gt hz).trans (mul_nonneg hK.le (Real.sqrt_nonneg _))
  have hs : |covariance F₁ F₂ μ| ≤ √p * √r := by
    rw [hCov]
    refine le_trans (le_of_eq ?_) (cond_integral_pair hU hV₁)
    congr 1
    apply integral_congr_ae (ae_of_all _ fun z => ?_)
    exact Finset.sum_congr rfl fun i _ => by
      dsimp [U, V₁]
      rw [mul_mul_mul_comm, inv_mul_cancel₀ (hρ i), one_mul, mul_comm]
  change covariance F₁ F₂ μ ^ 2 ≤ K ^ 2 * r * q
  have hh := hs.trans (mul_le_mul_of_nonneg_right hbound (Real.sqrt_nonneg _))
  calc
    _ = |covariance F₁ F₂ μ| ^ 2 := (sq_abs _).symm
    _ ≤ (K * √q * √r) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hh 2
    _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hq, Real.sq_sqrt hr]; ring

end Phi44.Proofs
