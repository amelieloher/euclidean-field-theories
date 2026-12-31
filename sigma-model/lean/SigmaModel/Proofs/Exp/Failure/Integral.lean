module

public import SigmaModel.Proofs.Exp.Failure.Counting
import SigmaModel.Proofs.Bg.Gauss.Measure.PolynomialMoment

/-!
# FailureBound integral estimate (L1583–L1590, L1670–L1675)

The energy on the union of the witness sites controls the simultaneous event.
The polynomial weight is handled by Cauchy–Schwarz and the marginal moment.
-/

public section

open MeasureTheory Matrix
open scoped Matrix ENNReal RealInnerProductSpace

namespace SigmaModel.ExpFailure

noncomputable section

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable (X : StepOn 𝕜 n G G') (B : Finset G') (μ : Finset (Mark G G'))
variable (V : Config G' n)

private theorem tang_norm_le (T : Sph n) (z : Amb n) : ‖tang (T : Amb n) z‖ ≤ ‖z‖ := by
  have hT : ‖(T : Amb n)‖ = 1 := by simp
  have he : ‖tang (T : Amb n) z‖ ^ 2 = ‖z‖ ^ 2 - (inner ℝ (T : Amb n) z) ^ 2 := by
    rw [tang, norm_sub_sq_real, norm_smul, hT, mul_one, inner_smul_right,
      real_inner_comm z (T : Amb n), Real.norm_eq_abs, sq_abs]
    ring
  nlinarith [sq_nonneg (inner ℝ (T : Amb n) z), norm_nonneg (tang (T : Amb n) z), norm_nonneg z]

private theorem fluctuation_energy (Z : X.free B μ × Fin n → ℝ) (x : X.free B μ) :
    ‖fluctuation X B μ V Z x‖ ^ 2 ≤ ∑ i, Z (x, i) ^ 2 := by
  rw [← EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (fun i : Fin n => Z (x, i)))]
  exact pow_le_pow_left₀ (norm_nonneg _) (tang_norm_le _ _) _

private theorem coord_energy_product (U : Finset (X.free B μ)) (Z : X.free B μ × Fin n → ℝ) :
    coordEnergy (U ×ˢ (Finset.univ : Finset (Fin n))) Z =
      ∑ x ∈ U, ∑ i : Fin n, Z (x, i) ^ 2 := by
  simp only [coordEnergy, Finset.sum_product]

private theorem event_energy (J : Finset (StepLabel G G')) (Z : X.free B μ × Fin n → ℝ)
    (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ l ∈ J, ∃ x ∈ witnessSites X B μ l, t < ‖fluctuation X B μ V Z x‖) :
    t ^ 2 * J.card / 6 ≤
      coordEnergy (witnessUnion X B μ J ×ˢ (Finset.univ : Finset (Fin n))) Z := by
  have hle := witness_energy X B μ J (fun x => ‖fluctuation X B μ V Z x‖ ^ 2)
    (fun _ => sq_nonneg _) (t ^ 2) (fun l hl => by
      obtain ⟨x, hx, htx⟩ := h l hl
      exact ⟨x, hx, pow_le_pow_left₀ ht htx.le _⟩)
  rw [coord_energy_product]
  have he := Finset.sum_le_sum (s := witnessUnion X B μ J)
    (fun x _ => fluctuation_energy X B μ V Z x)
  linarith

open Classical in
private theorem weighted_energy (I : Finset G) (Z : X.free B μ × Fin n → ℝ) :
    (∑ x : X.free B μ, if x.val ∈ I then ‖fluctuation X B μ V Z x‖ ^ 2 else 0) ≤
      coordEnergy ((Finset.univ.filter fun x : X.free B μ => x.val ∈ I) ×ˢ
        (Finset.univ : Finset (Fin n))) Z := by
  classical
  rw [coord_energy_product, Finset.sum_filter]
  exact Finset.sum_le_sum fun x _ => by
    split
    · exact fluctuation_energy X B μ V Z x
    · rfl

open Classical in
/-- A single-step estimate, with constants depending on the margin and covariance bounds. -/
theorem integral_bound (S : Matrix (X.free B μ × Fin n) (X.free B μ × Fin n) ℝ)
    (hS : S.PosSemidef) (C a t : ℝ) (hC : 0 ≤ C) (ha : 0 < a) (haC : 4 * a * C ≤ 1)
    (hupper : ∀ z, z ⬝ᵥ (S *ᵥ z) ≤ C * (z ⬝ᵥ z)) (hdiag : ∀ i, S i i ≤ C)
    (D : ℕ) (J : Finset (StepLabel G G')) (I : Finset G) (e : ℕ)
    (hD : (witnessUnion X B μ J).card ≤ D * J.card)
    (ht : 0 ≤ t) (hscale : (D : ℝ) * n ≤ a * t ^ 2 / 12)
    (A : Set (X.free B μ × Fin n → ℝ)) (hA : MeasurableSet A)
    (h : ∀ Z ∈ A, ∀ l ∈ J, ∃ x ∈ witnessSites X B μ l, t < ‖fluctuation X B μ V Z x‖)
    (F : ℝ) (hF : 0 < F)
    (hpoly : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℝ),
      M.PosSemidef → (∀ i, M i i ≤ C) →
      Integrable (fun x : EuclideanSpace ℝ κ => (1 + ‖x‖) ^ (4 * e))
        (ProbabilityTheory.multivariateGaussian 0 M) ∧
      (∫ x : EuclideanSpace ℝ κ, (1 + ‖x‖) ^ (4 * e)
        ∂ProbabilityTheory.multivariateGaussian 0 M) ≤
          F * (1 + (Fintype.card κ : ℝ)) ^ (4 * e) * (1 + Real.sqrt C) ^ (4 * e)) :
    let Y := fun Z : X.free B μ × Fin n → ℝ => ∑ x : X.free B μ, if x.val ∈ I then
      ‖fluctuation X B μ V Z x‖ ^ 2 else 0
    ∫⁻ Z in A, ENNReal.ofReal ((1 + Y Z) ^ e) ∂Bg.gaussianCoords 0 S ≤
      ENNReal.ofReal (Real.sqrt (F * (1 + (n : ℝ)) ^ (4 * e) *
        (1 + Real.sqrt C) ^ (4 * e)) * (1 + I.card) ^ (2 * e) *
        Real.exp (-(a * t ^ 2 / 24) * J.card)) := by
  classical
  intro Y
  let U := witnessUnion X B μ J ×ˢ (Finset.univ : Finset (Fin n))
  have hcard : (U.card : ℝ) ≤ D * J.card * n := by
    dsimp [U]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.mul_le_mul_right n hD
  have htbound := event_tail S hS C a hC ha.le haC hupper U hA
    (t ^ 2 * J.card / 6) (fun Z hZ => event_energy X B μ V J Z t ht (h Z hZ))
  have htail : Bg.gaussianCoords 0 S A ≤
      ENNReal.ofReal (Real.exp (-(a * t ^ 2 / 12) * J.card)) := by
    refine htbound.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have hh := mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg J.card)
    nlinarith only [hcard, hh]
  let W := (Finset.univ.filter fun x : X.free B μ => x.val ∈ I) ×ˢ
    (Finset.univ : Finset (Fin n))
  have hW : W.card ≤ I.card * n := by
    dsimp [W]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    apply Nat.mul_le_mul_right
    exact Finset.card_le_card_of_injOn Subtype.val
      (fun x hx => (Finset.mem_filter.mp hx).2) Subtype.val_injective.injOn
  have hY₀ (Z) : 0 ≤ Y Z := Finset.sum_nonneg fun x _ => by split <;> positivity
  have hY : Measurable Y := by
    dsimp [Y, fluctuation]
    apply Finset.measurable_sum
    intro x _
    split
    · have hm : Measurable (fun Z : X.free B μ × Fin n → ℝ =>
          (WithLp.toLp 2 fun i => Z (x, i) : Amb n)) :=
        (WithLp.measurable_toLp _ _).comp (Measurable.of_eval fun _ => measurable_pi_apply _)
      exact ((tangL (X.parent V x : Amb n)).continuous.measurable.comp hm).norm.pow_const 2
    · exact measurable_const
  let C₁ := F * (1 + (n : ℝ)) ^ (4 * e) * (1 + Real.sqrt C) ^ (4 * e)
  have hmoment : (∫⁻ Z, ENNReal.ofReal (((1 + Y Z) ^ e) ^ 2) ∂Bg.gaussianCoords 0 S) ≤
      ENNReal.ofReal (C₁ * (1 + (I.card : ℝ)) ^ (4 * e)) := by
    calc
      _ ≤ ∫⁻ Z, ENNReal.ofReal ((1 + coordEnergy W Z) ^ (2 * e)) ∂Bg.gaussianCoords 0 S := by
        apply lintegral_mono
        intro Z
        apply ENNReal.ofReal_le_ofReal
        rw [← pow_mul, Nat.mul_comm e 2]
        exact pow_le_pow_left₀ (by positivity) (add_le_add_right
          (weighted_energy X B μ V I Z) 1) _
      _ ≤ _ := by
        refine (energy_moment S hS C hC hdiag e F hF hpoly W).trans
          (ENNReal.ofReal_le_ofReal ?_)
        have hw : 1 + (W.card : ℝ) ≤ (1 + (n : ℝ)) * (1 + (I.card : ℝ)) := by
          have hw' : (W.card : ℝ) ≤ I.card * n := by exact_mod_cast hW
          nlinarith only [hw', (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
            (Nat.cast_nonneg I.card : (0 : ℝ) ≤ I.card)]
        have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + (W.card : ℝ)) hw (4 * e)
        rw [mul_pow] at hpow
        dsimp [C₁]
        calc
          _ ≤ F * ((1 + (n : ℝ)) ^ (4 * e) * (1 + (I.card : ℝ)) ^ (4 * e)) *
              (1 + Real.sqrt C) ^ (4 * e) := by gcongr
          _ = _ := by ring
  have hwt := weighted_event (Bg.gaussianCoords 0 S) A hA (fun Z => (1 + Y Z) ^ e)
    ((measurable_const.add hY).pow_const _) (fun Z => by positivity)
    _ _ (by dsimp [C₁]; positivity) (Real.exp_pos _).le hmoment htail
  have he : Real.sqrt (C₁ * (1 + (I.card : ℝ)) ^ (4 * e)) =
      Real.sqrt C₁ * (1 + (I.card : ℝ)) ^ (2 * e) := by
    rw [Real.sqrt_mul (by dsimp [C₁]; positivity), show 4 * e = 2 * e * 2 by omega,
      pow_mul, Real.sqrt_sq (by positivity)]
  refine hwt.trans (le_of_eq ?_)
  rw [he, ← Real.exp_half, show (-(a * t ^ 2 / 12) * (J.card : ℝ)) / 2 =
    -(a * t ^ 2 / 24) * J.card by ring]
  congr 1
  dsimp [C₁]
  ring

end

end SigmaModel.ExpFailure

