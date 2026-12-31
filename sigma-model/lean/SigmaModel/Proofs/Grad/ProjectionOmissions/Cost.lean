module

public import SigmaModel.Proofs.Grad.ProjectionOmissions.Bounds
public import SigmaModel.Proofs.Grad.ProjectionOmissions.Laws

/-!
# The block gradients of the incoming observable (P2:L3586–3589)

Under the compact law the block gradients of the incoming observable sum to at most the metric
equivalence constant times the incoming gradient cost. Exponential weights with bounded column
sums cost a constant.
-/

public section

open MeasureTheory Set SigmaModel.Compact SigmaModel.Grad SigmaModel.Stiff

namespace SigmaModel.GradProjectionOmissions

/-- The block gradients of an observable integrate to at most `B` times its gradient cost. -/
theorem sum_blocks_le_gradientCost {R n : ℕ} [NeZero R] {Y : Type*} [Fintype Y] [DecidableEq Y]
    (blk : Site R R → Y) (t : Tests) (b Kvel : ℝ) (U : Config (Site R R) n → ℝ)
    (W : Matrix (Site R R) (Site R R) ℝ) (f : Config (Site R R) n → ℂ) {B : ℝ} (hB : 0 < B)
    (hmet : ∀ q ∈ (chart t.τ : Set (Config (Site R R) n)), ∀ v : Site R R → Amb n, Tangent q v →
      countSq v / 2 ≤ metric Kvel W q v ∧ metric Kvel W q v ≤ B * countSq v)
    (hcost : costIntegrable t b Kvel U W f) :
    (∀ y, Integrable (fun q => ∑ x, if blk x = y then complexSiteSq f q x else 0)
        (compactLaw t b U)) ∧
      ∑ y, ∫ q, (∑ x, if blk x = y then complexSiteSq f q x else 0) ∂compactLaw t b U ≤
        B * gradientCost t b Kvel U W f := by
  set μ := compactLaw t b U with hμ
  have hcostD : Integrable (complexDualSq Kvel W f) μ := hcost.1
  have hdual : ∀ᵐ q ∂μ, ∑ x, complexSiteSq f q x ≤ B * complexDualSq Kvel W f q :=
    (ae_compactLaw_chart t b U).mono fun q hq =>
      sum_complexSiteSq_le_dual Kvel W q hB (hmet q hq) f
  have hsx : ∀ x, Integrable (fun q => complexSiteSq f q x) μ := by
    intro x
    refine (hcostD.const_mul B).mono' (measurable_complexSiteSq f x).aestronglyMeasurable
      (hdual.mono fun q hq => ?_)
    rw [Real.norm_of_nonneg (gradSiteSq_nonneg ..)]
    exact (Finset.single_le_sum (f := fun x => complexSiteSq f q x)
      (fun _ _ => gradSiteSq_nonneg ..) (Finset.mem_univ x)).trans hq
  have hi : ∀ y, Integrable (fun q => ∑ x, if blk x = y then complexSiteSq f q x else 0) μ := by
    intro y
    refine integrable_finsetSum _ fun x _ => ?_
    split
    · exact hsx x
    · exact integrable_zero _ _ _
  refine ⟨hi, ?_⟩
  have h1 : ∑ y, ∫ q, (∑ x, if blk x = y then complexSiteSq f q x else 0) ∂μ =
      ∫ q, ∑ x, complexSiteSq f q x ∂μ := by
    rw [← integral_finsetSum _ fun y _ => hi y]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    change ∑ y, ∑ x, (if blk x = y then complexSiteSq f q x else 0) = ∑ x, complexSiteSq f q x
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => by
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  have h2 : ∫ q, complexDualSq Kvel W f q ∂μ ≤ gradientCost t b Kvel U W f := by
    rw [gradientCost]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => Real.sSup_nonneg ?_)
    rintro _ ⟨Ds, -, rfl⟩
    exact integral_nonneg fun q => gradSiteSq_nonneg f q x
  rw [h1]
  refine (integral_mono_ae (integrable_finsetSum _ fun x _ => hsx x)
    (hcostD.const_mul B) hdual).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h2 hB.le

/-- Weights with bounded column sums cost their bound. -/
theorem sum_weighted_le {ι κ' : Type*} [Fintype ι] [Fintype κ'] (κ : ι → κ' → ℝ) (M : κ' → ℝ)
    (hM : ∀ y, 0 ≤ M y) {S : ℝ} (hcol : ∀ y, ∑ o, κ o y ≤ S) :
    ∑ o, ∑ y, κ o y * M y ≤ S * ∑ y, M y := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hcol y) (hM y)

/-- The sum of the site bounds, against the incoming and the removal cost. -/
theorem total_le {Y : Type*} [Fintype Y] (κ : Y → Y → ℝ) (T Sr : Y → ℝ) (hT0 : ∀ y, 0 ≤ T y)
    (hSr0 : ∀ y, 0 ≤ Sr y) {K B₁ E S B P R x : ℝ} (hK : 0 ≤ K) (hB₁ : 0 ≤ B₁) (hE : 0 ≤ E)
    (hS : 0 ≤ S) (hB : 0 ≤ B) (hcol : ∀ y, ∑ o, κ o y ≤ S) (hT : ∑ y, T y ≤ B * P)
    (hSr : ∑ y, Sr y ≤ R) (hR : 0 ≤ R) (hP : 0 ≤ P)
    (hx : x ≤ ∑ o, K * ∑ y, κ o y * (B₁ * E * (T y + Sr y))) :
    x ≤ K * B₁ * S * (B + 1) * E * (P + R) := by
  have hM : ∀ y, 0 ≤ B₁ * E * (T y + Sr y) := fun y =>
    mul_nonneg (mul_nonneg hB₁ hE) (add_nonneg (hT0 y) (hSr0 y))
  have htotal : ∑ y, (T y + Sr y) ≤ (B + 1) * (P + R) := by
    rw [Finset.sum_add_distrib]
    refine (add_le_add hT hSr).trans ?_
    nlinarith [mul_nonneg hB hR]
  have hKS : 0 ≤ K * S * B₁ * E := mul_nonneg (mul_nonneg (mul_nonneg hK hS) hB₁) hE
  refine hx.trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_weighted_le κ _ hM hcol) hK).trans ?_
  rw [← Finset.mul_sum]
  calc K * (S * (B₁ * E * ∑ y, (T y + Sr y)))
      = K * S * B₁ * E * ∑ y, (T y + Sr y) := by ring
    _ ≤ K * S * B₁ * E * ((B + 1) * (P + R)) := mul_le_mul_of_nonneg_left htotal hKS
    _ = K * B₁ * S * (B + 1) * E * (P + R) := by ring

end SigmaModel.GradProjectionOmissions
