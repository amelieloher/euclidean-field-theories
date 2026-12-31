module

public import SigmaModel.Proofs.Euclid.Radius.Moment
public import SigmaModel.Proofs.Euclid.Radius.ExponentialSeries

/-!
# EuclidRadiusExponential
Factorial recursion and the local exponential tail, P2:L2506, P2:L2550.
-/

public section

open MeasureTheory Finset
open scoped ENNReal
open SigmaModel.EuclidRadius

namespace SigmaModel

private theorem factorial_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (R : Ω → ℝ)
    (C : ℝ) (hC : 0 < C)
    (hRec : ∀ k : ℕ, (∫ z, R z ^ (k+1) ∂μ) ≤
      ((k+1 : ℕ) : ℝ) * C * ∫ z, R z ^ k ∂μ) (k : ℕ) :
    (∫ z, R z ^ k ∂μ) ≤ C^k * (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ ((k+1 : ℕ) : ℝ) * C * (∫ z, R z ^ k ∂μ) := hRec k
      _ ≤ ((k+1 : ℕ) : ℝ) * C * (C^k * (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by push_cast [Nat.factorial_succ]; ring

theorem EuclidRadiusExponential.proof : EuclidRadiusExponential.Stmt := by
  have hn : EuclidNormalize.Stmt := EuclidNormalize.proof
  have hm : EuclidRadiusMoment.Stmt := EuclidRadiusMoment.proof
  intro ι _ _ _ d γ a M b W B hb hW hB y z0 D S hD hS hgrad
  dsimp only
  let m : ι → ℝ := fun x => Real.exp (-euclidRate γ a M * dist x y)
  intro hsum
  let C := 4 / γ * (S * D ^ 2 / γ + ((d : ℝ) * S + 2) / b)
  let R := fun z => euclidRadiusSq m z z0
  let μ := euclidLaw b W
  have hγ := hW.1
  have hS0 : 0 ≤ S := by linarith
  have hC : 0 < C := by dsimp [C]; positivity
  have hm0 (x : ι) : 0 ≤ m x := (Real.exp_pos _).le
  have hR (z) : 0 ≤ R z := radius_nonneg _ hm0 _ _
  have hJ := radius_jets m z0
  let : IsProbabilityMeasure μ := (hn d γ b W hb hW).2.2.1
  have hInt (k : ℕ) : Integrable (fun z => R z ^ k) μ :=
    memLp_one_iff_integrable.mp (by
      simpa using (hn d γ b W hb hW).2.2.2 _ (jets_pow hJ k) 1)
  have hRec (k : ℕ) : (∫ z, R z ^ (k+1) ∂μ) ≤
      ((k+1 : ℕ) : ℝ) * C * (∫ z, R z ^ k ∂μ) := by
    have h := (hm d γ a M b W B hb hW hB y z0 D S hD hgrad hsum (k+1)
      (by omega)).2
    change (∫ z, R z ^ (k+1) ∂μ) ≤ _ at h
    simp only [Nat.add_sub_cancel] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun z => pow_nonneg (hR z) _))
    dsimp [C]
    have haux : S * D ^ 2 / γ + ((d : ℝ) * S + 2 * (↑(k+1) : ℝ)) / b ≤
        (↑(k+1) : ℝ) * (S * D ^ 2 / γ + ((d : ℝ) * S + 2) / b) := by
      push_cast
      have h1 : 0 ≤ (k : ℝ) * (S * D^2 / γ) := by positivity
      have h2 : 0 ≤ (k : ℝ) * ((d : ℝ)*S / b) := by positivity
      apply sub_nonneg.mp
      convert add_nonneg h1 h2 using 1
      ring
    calc
      _ ≤ (4 / γ) * ((↑(k+1) : ℝ) *
          (S * D ^ 2 / γ + ((d : ℝ) * S + 2) / b)) :=
        mul_le_mul_of_nonneg_left haux (by positivity)
      _ = _ := by ring
  let X := fun z => R z / (2*C)
  have hX : Measurable X := hJ.1.continuous.measurable.div_const _
  have hX0 (z) : 0 ≤ X z := div_nonneg (hR z) (by positivity)
  have hXI (k : ℕ) : Integrable (fun z => X z ^ k) μ := by
    simpa only [X, div_pow] using (hInt k).div_const ((2*C)^k)
  have hXM (k : ℕ) : (∫ z, X z ^ k ∂μ) ≤ (k.factorial : ℝ) * (1/2 : ℝ)^k := by
    dsimp [X]
    simp only [div_pow, integral_div]
    calc
      _ ≤ (C^k * (k.factorial : ℝ)) / (2*C)^k :=
        div_le_div_of_nonneg_right (factorial_bound μ R C hC hRec k) (by positivity)
      _ = _ := by
        rw [mul_comm (C^k), mul_div_assoc, ← div_pow]
        congr 2
        field_simp
        rw [← mul_pow]
        norm_num
  obtain ⟨hEI, hEM⟩ := exponential_moment_of_factorial μ X hX hX0 hXI hXM
  refine ⟨hEI, hEM, fun u hu => ?_⟩
  have hSite (z) : ‖euclidSite (z-z0) y‖^2 ≤ R z := by
    have hy : m y = 1 := by simp [m]
    rw [← one_mul (‖euclidSite (z-z0) y‖^2), ← hy]
    unfold R euclidRadiusSq
    exact single_le_sum (f := fun x => m x * ‖euclidSite (z-z0) x‖^2)
      (fun x _ => mul_nonneg (hm0 x) (sq_nonneg _)) (mem_univ y)
  have hMeas : AEMeasurable (fun z => ENNReal.ofReal (Real.exp (X z))) μ :=
    (Real.continuous_exp.measurable.comp hX).ennreal_ofReal.aemeasurable
  let t := Real.exp (u^2 / (2*C))
  have ht : 0 < t := Real.exp_pos _
  calc
    _ ≤ μ {z | ENNReal.ofReal t ≤ ENNReal.ofReal (Real.exp (X z))} := by
      apply MeasureTheory.measure_mono
      intro z hz
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right
        ((sq_le_sq₀ hu (norm_nonneg _)).mpr hz.le |>.trans (hSite z)) (by positivity)
    _ ≤ (∫⁻ z, ENNReal.ofReal (Real.exp (X z)) ∂μ) / ENNReal.ofReal t :=
      meas_ge_le_lintegral_div hMeas (by simp [ht]) ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal 2 / ENNReal.ofReal t := by
      rw [← ofReal_integral_eq_lintegral_ofReal hEI (ae_of_all _ (fun z => (Real.exp_pos _).le))]
      exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hEM) _
    _ = _ := by
      rw [← ENNReal.ofReal_div_of_pos ht]
      congr 1
      change 2 / Real.exp (u^2 / (2*C)) = 2 * Real.exp (-u^2 / (2*C))
      rw [neg_div, Real.exp_neg, div_eq_mul_inv]

end SigmaModel
