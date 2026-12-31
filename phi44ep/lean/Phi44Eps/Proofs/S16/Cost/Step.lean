module

public import Phi44Eps.Statements.S16.DiffusionFacts
public import Phi44Eps.Statements.S9.ObservationBounds
public import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.Cost.Flow
import Phi44Eps.Proofs.S16.Cost.InvMobility
import Phi44Eps.Proofs.S16.Cost.Kernel
import Phi44Eps.Proofs.S16.CostDual.Main
import Phi44Eps.Proofs.S16.CostDual.Pairing
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.Response.Freezing
import Phi44Eps.Proofs.S16.Slopes.Length
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The cost at a coarse length

Paper `paper/phi44eps.tex`, lines 6525–6540. Let `X(y) = E_{R,h}[|K_r^{1/2}∂E_{r,h_r}[F]|(y)]`. By `abs_smooth_meanGrad_le`, `⟨K_R^{1/2}u, ∂E_{R,h}[F]⟩ ≤ ⟨|u|, QX⟩` with `Q = e^{(R²-r²)Δ/2}Π_{r,R}`. The dual form of the cost at the
length `r`, the Cauchy–Schwarz inequality and `E_{R,h}[𝒟_{r,h_r}(F)] ≤ 𝒟_{R,h}(F)` bound the square of the right side by `N_r r^{2α}𝒟_{R,h}(F)` times `j ∑ₓ u(x)² ∑_y Q(x,y)E_{R,h}[ς_{r,y}(h_r)]`, where `j` is the mass of
`Q` (`sq_pairing_le`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.CostBounds

open MobilityBounds

/-- The Cauchy–Schwarz inequality for the kernel `Q`. -/
private theorem sq_kernel_le {N : ℕ} [NeZero N] {Q : Matrix (TorusSite N) (TorusSite N) ℝ} (hQ : IsConv Q) (hQ0 : ∀ x y, 0 ≤ Q x y) {X e σ : TorusField N} (he : ∀ y, 0 ≤ e y) (hσ : ∀ y, 0 ≤ σ y)
    (hX : ∀ y, X y ^ 2 ≤ e y * σ y) (u : TorusField N) :
    (∑ x, |u x| * (Q *ᵥ X) x) ^ 2 ≤ (∑ y, e y) * (mass 0 Q * ∑ x, u x ^ 2 * ∑ y, Q x y * σ y) := by
  set a : TorusField N := fun y => ∑ x, |u x| * Q x y with ha
  have ha2 (y : TorusSite N) : a y ^ 2 ≤ mass 0 Q * ∑ x, Q x y * u x ^ 2 := by
    have h1 : ∑ x, Q x y = mass 0 Q := by
      have h2 := hQ.sum_abs_col y
      simp only [abs_of_nonneg (hQ0 _ _)] at h2
      simpa [mass] using h2
    rw [← h1]
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => hQ0 x y) (fun x _ => mul_nonneg (hQ0 x y) (sq_nonneg _)) fun x _ => le_of_eq ?_
    rw [mul_pow, sq_abs]
    ring
  have e1 : ∑ x, |u x| * (Q *ᵥ X) x = ∑ y, a y * X y := by
    simp only [ha, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  have e2 : mass 0 Q * ∑ x, u x ^ 2 * ∑ y, Q x y * σ y = ∑ y, (mass 0 Q * ∑ x, Q x y * u x ^ 2) * σ y := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  rw [e1, e2]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun y _ => he y) (fun y _ => mul_nonneg ((sq_nonneg _).trans (ha2 y)) (hσ y)) fun y _ => ?_
  calc (a y * X y) ^ 2 = a y ^ 2 * X y ^ 2 := mul_pow _ _ _
    _ ≤ (mass 0 Q * ∑ x, Q x y * u x ^ 2) * (e y * σ y) := mul_le_mul (ha2 y) (hX y) (sq_nonneg _) ((sq_nonneg _).trans (ha2 y))
    _ = _ := by ring

variable {M : ObsModel} {r R : ℝ} {h : M.Fld} {F : M.Fld → ℝ} {V : M.Fld → M.Fld}

/-- **The pairing at the length `R`** in terms of the cost at the length `r`. -/
theorem sq_pairing_le (hM : M.IsAdmissible) (hr : 4 * M.s₀ ≤ r) (hrR : r ≤ R) (hF : M.HasGradient (.ofReal R) h F V) {B : ℝ} (hB : ∀ t ∈ Set.Icc r R, M.chi (.ofReal t) ≤ B)
    (hsize : ∀ y, Integrable (fun k => M.size r y k) (M.obsLaw r (.ofReal R) h)) (hcost : M.cost r ≠ ⊤) {Q : M.Mat}
    (hQ : Q = heat M.N ((R ^ 2 - r ^ 2) / 2) * chainPropagator M.N M.ε M.g M.lam r R) (hQc : IsConv Q) (hQ0 : ∀ x y, 0 ≤ Q x y) (u : M.Fld) :
    ((M.smooth R *ᵥ u) ⬝ᵥ M.meanGrad (.ofReal R) F h) ^ 2 ≤ (M.cost r).toReal * r ^ (2 * M.α) * M.energy (.ofReal R) h V V *
      (mass 0 Q * ∑ x, u x ^ 2 * ∑ y, Q x y * ∫ k, M.size r y k ∂M.obsLaw r (.ofReal R) h) := by
  have h0 := hM.s₀_pos
  have hr1 : M.s₀ < r := by linarith
  have hr0 := h0.trans hr1
  have hb := MeanDeriv.isBase_ofReal hM (hr1.trans_le hrR) h
  obtain ⟨iX, hX⟩ := abs_smooth_meanGrad_le hM (by linarith) hrR hF hB
  obtain ⟨f1, f2, f3⟩ := ObsResponse.energy_freezing hM hb hr1 (ENNReal.ofReal_le_ofReal hrR) hF
  set μ := M.obsLaw r (.ofReal R) h with hμ
  set p : M.Fld → M.Fld := fun q => M.smooth r *ᵥ M.meanGrad (.ofReal r) F q with hp
  have hς (y : TorusSite M.N) (q : M.Fld) : 1 ≤ M.size r y q := one_le_obsSize hr0.le y q
  have hς0 (y : TorusSite M.N) (q : M.Fld) : 0 < M.size r y q := one_pos.trans_le (hς y q)
  have hN : 0 ≤ (M.cost r).toReal * r ^ (2 * M.α) := mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hr0.le _)
  -- the dual form of the cost at the length `r`
  have hdual : ∀ᵐ q ∂μ, ∑ y, p q y ^ 2 / M.size r y q ≤ (M.cost r).toReal * r ^ (2 * M.α) * M.energy (.ofReal r) q V V := by
    filter_upwards [f1] with q hq
    have h1 := costDual M hM r q hr F V hq
    rw [← ENNReal.ofReal_toReal hcost, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h1
    have h2 : 0 ≤ ∑ y, p q y ^ 2 / M.size r y q := Finset.sum_nonneg fun y _ => div_nonneg (sq_nonneg _) (hς0 y q).le
    rcases le_or_gt 0 ((M.cost r).toReal * (r ^ (2 * M.α) * M.energy (.ofReal r) q V V)) with h3 | h3
    · rw [mul_assoc]
      exact (ENNReal.ofReal_le_ofReal_iff h3).1 h1
    · rw [ENNReal.ofReal_of_nonpos h3.le, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
      have h4 := CostDual.energy_nonneg hM (MeanDeriv.isBase_ofReal hM hr1 q) V
      exact absurd (mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _) h4)) (not_le.2 h3)
  have ie (y : TorusSite M.N) : Integrable (fun q => p q y ^ 2 / M.size r y q) μ := by
    have h1 : AEStronglyMeasurable (fun q => |p q y| ^ 2 / M.size r y q) μ := ((iX y).aestronglyMeasurable.aemeasurable.pow_const 2 |>.div (hsize y).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    simp only [sq_abs] at h1
    refine (f2.const_mul ((M.cost r).toReal * r ^ (2 * M.α))).mono' h1 ?_
    filter_upwards [hdual] with q hq
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hς0 y q).le)]
    exact (Finset.single_le_sum (f := fun y => p q y ^ 2 / M.size r y q) (fun y _ => div_nonneg (sq_nonneg _) (hς0 y q).le) (Finset.mem_univ y)).trans hq
  have hsum : ∑ y, ∫ q, p q y ^ 2 / M.size r y q ∂μ ≤ (M.cost r).toReal * r ^ (2 * M.α) * M.energy (.ofReal R) h V V := by
    rw [← integral_finsetSum _ fun y _ => ie y]
    refine (integral_mono_ae (integrable_finsetSum _ fun y _ => ie y) (f2.const_mul _) hdual).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left f3 hN
  set X : M.Fld := fun y => ∫ q, |p q y| ∂μ with hXdef
  have hX2 (y : TorusSite M.N) : X y ^ 2 ≤ (∫ q, p q y ^ 2 / M.size r y q ∂μ) * ∫ q, M.size r y q ∂μ := by
    refine sq_integral_le_of_sq_le (iX y) (ie y) (hsize y) (fun q => div_nonneg (sq_nonneg _) (hς0 y q).le) (fun q => (hς0 y q).le) fun q => ?_
    rw [div_mul_cancel₀ _ (hς0 y q).ne', sq_abs]
  have key := sq_kernel_le hQc hQ0 (fun y => integral_nonneg fun q => div_nonneg (sq_nonneg _) (hς0 y q).le) (fun y => integral_nonneg fun q => (hς0 y q).le) hX2 u
  have hu : 0 ≤ (R ^ 2 - r ^ 2) / 2 := by nlinarith
  -- the pairing is at most `⟨|u|, QX⟩`
  have hpair : |(M.smooth R *ᵥ u) ⬝ᵥ M.meanGrad (.ofReal R) F h| ≤ ∑ x, |u x| * (Q *ᵥ X) x := by
    have e1 : M.smooth R = heat M.N ((R ^ 2 - r ^ 2) / 2) * M.smooth r := by
      rw [← heat_half, ← heat_half, heat_mul]
      congr 1
      ring
    rw [SmoothGrad.smooth_dotProduct, e1, ← Matrix.mulVec_mulVec, hQ, ← Matrix.mulVec_mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [abs_mul, abs_of_nonneg (heat_nonneg hu x z)]
    exact mul_le_mul_of_nonneg_left (hX z) (heat_nonneg hu x z)
  have hE : 0 ≤ mass 0 Q * ∑ x, u x ^ 2 * ∑ y, Q x y * ∫ k, M.size r y k ∂μ := by
    refine mul_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (hQ0 x 0)) (Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun y _ => ?_))
    exact mul_nonneg (hQ0 x y) (integral_nonneg fun q => (hς0 y q).le)
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hpair 2).trans (key.trans (mul_le_mul_of_nonneg_right hsum hE))

end Phi44Eps.Proofs.CostBounds
