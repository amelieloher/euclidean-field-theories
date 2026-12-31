module

public import Phi44Eps.Statements.S16.Noise
public import Phi44Eps.Proofs.S17.TestVectors.Functional
import Phi44Eps.Proofs.S16.Fast.Sum
import Phi44Eps.Proofs.S16.Slopes.Length
import Phi44Eps.Proofs.S16.Slopes.Schur
import Phi44Eps.Proofs.S16.Variance.Layers
import Phi44Eps.Proofs.S16.Noise.Bounds
import Phi44Eps.Proofs.S9.Tangent.Moment

/-!
# The response and the variances of the layers for a test vector

Paper `paper/phi44eps.tex`, lines 6945–6958. For `v = K_ρ^{1/2} U` the response, `|v|²` and the sums in Proposition 16.14 are bounded by the form `testForm` of `U`, also with the weight `ς_{ρ,x₀}^{1/2}`. This gives
the bounds of `E_{R,h}[ϑ_i]` and `E_{R,h}[w ϑ_i]` with one lemma (`d_mul_layerVarMean_le`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.TestVector

open NoiseLayer

variable {M : ObsModel}

/-- Proposition 16.14, for one model. -/
@[expose] def FastBound (C : ℝ) (M : ObsModel) (Rmax : ℝ) : Prop :=
  ∀ ℓ ρ a 𝒩 : ℝ, 4 * M.s₀ ≤ ℓ → ℓ ≤ ρ → ρ ≤ Rmax → 1 ≤ a → 1 ≤ 𝒩 → (∀ r : ℝ, 4 * M.s₀ ≤ r → r ≤ ℓ → M.cost r ≤ .ofReal (𝒩 * a)) →
    ∀ (h u : M.Fld) (s : ℝ), 4 * M.s₀ ≤ s → s ≤ ℓ →
      let Y : M.Fld → ℝ := M.fast (.ofReal ρ) h (1 / (a * ℓ ^ M.α)) (M.smooth ρ *ᵥ u)
      Integrable (fun k => Var[Y; M.etaLaw (.ofReal s) k]) (M.obsLaw s (.ofReal ρ) h) ∧
      ∫ k, Var[Y; M.etaLaw (.ofReal s) k] ∂M.obsLaw s (.ofReal ρ) h ≤
        C * √𝒩 * (ρ / ℓ) ^ C * (s / ℓ) ^ (M.α / 4) * ρ ^ M.α * ∑ z, √(M.size ρ z h) * u z ^ 2

/-! ### Pointwise bounds by the form -/

section Pointwise

private theorem sum_le_testForm {ρ κ ℓ : ℝ} (x₀ : TorusSite M.N) (k U : M.Fld) {c : TorusSite M.N → ℝ} (hc : ∀ x, c x ≤ testWeight M ρ κ ℓ x₀ x k) :
    ∑ x, c x * U x ^ 2 ≤ testForm M ρ κ ℓ x₀ k U :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hc x) (sq_nonneg _)

variable {ρ κ ℓ : ℝ} (hM : M.IsAdmissible) (hρ : 4 * M.s₀ ≤ ρ) (hκ : 0 < κ) (hℓ : 0 < ℓ) (x₀ : TorusSite M.N) (k U : M.Fld)

include hM hρ hκ hℓ

private theorem parts (x : TorusSite M.N) : 1 ≤ M.size ρ x₀ k ∧ 1 ≤ M.size ρ x k ∧ 0 ≤ M.rowResponse ρ k κ x / ℓ ^ M.α := by
  have hρ0 : 0 ≤ ρ := by linarith [hM.s₀_pos]
  have := rowResponse_nonneg hM hρ hκ k x
  exact ⟨one_le_obsSize hρ0 x₀ k, one_le_obsSize hρ0 x k, by positivity⟩

/-- `Γ_κ^{ρ,k}[v] ≤ ℓ^α` times the form (e.obs.schur). -/
theorem response_le : M.response (.ofReal ρ) k κ (M.smooth ρ *ᵥ U) (M.smooth ρ *ᵥ U) ≤ ℓ ^ M.α * testForm M ρ κ ℓ x₀ k U := by
  have hX : 0 < ℓ ^ M.α := Real.rpow_pos_of_pos hℓ _
  refine ((responseSchur M hM ρ k hρ κ hκ).2.2 U).trans ?_
  rw [testForm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  obtain ⟨h1, h2, h3⟩ := parts hM hρ hκ hℓ x₀ k x
  rw [← div_le_iff₀' hX]
  unfold testWeight
  linarith

/-- The bound with the weight `w = ς_{ρ,x₀}^{1/2}` (line 6947), if `Γ̄ ≤ C ρ^α`. -/
theorem sqrt_mul_response_le {C : ℝ} (hC : 0 ≤ C) (hrow : ∀ x, M.rowResponse ρ k κ x ≤ C * ρ ^ M.α) :
    √(M.size ρ x₀ k) * M.response (.ofReal ρ) k κ (M.smooth ρ *ᵥ U) (M.smooth ρ *ᵥ U) ≤ (1 + C) * √(ρ ^ M.α * ℓ ^ M.α) * testForm M ρ κ ℓ x₀ k U := by
  have hρ0 : 0 < ρ := by linarith [hM.s₀_pos]
  have hX : 0 < ℓ ^ M.α := Real.rpow_pos_of_pos hℓ _
  have hY : 0 < ρ ^ M.α := Real.rpow_pos_of_pos hρ0 _
  refine (mul_le_mul_of_nonneg_left ((responseSchur M hM ρ k hρ κ hκ).2.2 U) (Real.sqrt_nonneg _)).trans ?_
  rw [testForm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  obtain ⟨h1, h2, h3⟩ := parts hM hρ hκ hℓ x₀ k x
  have hw : M.size ρ x₀ k + M.rowResponse ρ k κ x / ℓ ^ M.α ≤ testWeight M ρ κ ℓ x₀ x k := by
    unfold testWeight
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity))
  have hp := rowResponse_nonneg hM hρ hκ k x
  have hpC := hrow x
  set p := M.rowResponse ρ k κ x
  set w := M.size ρ x₀ k
  set X := ℓ ^ M.α
  set Y := ρ ^ M.α
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have hw0 : 0 ≤ w := by linarith
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hw0, Real.sq_sqrt (by positivity)]
  have e : (1 + C) ^ 2 * (Y * X) * (4 * (w * (p / X))) = (1 + C) ^ 2 * 4 * (Y * (w * p)) := by
    field_simp
  have h4 : 4 * (w * (p / X)) ≤ (w + p / X) ^ 2 := by nlinarith [sq_nonneg (w - p / X)]
  have h5 : w * p ^ 2 ≤ C * (Y * (w * p)) := by
    have := mul_le_mul_of_nonneg_left hpC (mul_nonneg hw0 hp)
    nlinarith
  have h6 : 0 ≤ Y * (w * p) := by positivity
  have h7 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (1 + C) ^ 2 * (Y * X))
  rw [e] at h7
  have h8 : C * (Y * (w * p)) ≤ (1 + C) ^ 2 * 4 * (Y * (w * p)) := mul_le_mul_of_nonneg_right (by nlinarith) h6
  linarith

theorem sum_sqrt_size_le : ∑ z, √(M.size ρ z k) * U z ^ 2 ≤ testForm M ρ κ ℓ x₀ k U := by
  refine sum_le_testForm x₀ k U fun x => ?_
  obtain ⟨h1, h2, h3⟩ := parts hM hρ hκ hℓ x₀ k x
  have h4 : √(M.size ρ x k) ≤ M.size ρ x k := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  unfold testWeight
  linarith

theorem sqrt_mul_sum_sqrt_size_le : √(M.size ρ x₀ k) * ∑ z, √(M.size ρ z k) * U z ^ 2 ≤ testForm M ρ κ ℓ x₀ k U := by
  rw [Finset.mul_sum]
  simp only [← mul_assoc]
  refine sum_le_testForm x₀ k U fun x => ?_
  obtain ⟨h1, h2, h3⟩ := parts hM hρ hκ hℓ x₀ k x
  have e1 := Real.sq_sqrt (zero_le_one.trans h1)
  have e2 := Real.sq_sqrt (zero_le_one.trans h2)
  unfold testWeight
  nlinarith [sq_nonneg (√(M.size ρ x₀ k) - √(M.size ρ x k))]

theorem sqNorm_le_testForm : sqNorm (M.smooth ρ *ᵥ U) ≤ testForm M ρ κ ℓ x₀ k U := by
  refine (FastPart.sqNorm_smooth_le M ρ U).trans ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => (one_mul _).symm)) (sum_le_testForm (c := fun _ => 1) x₀ k U fun x => ?_)
  obtain ⟨h1, h2, h3⟩ := parts hM hρ hκ hℓ x₀ k x
  unfold testWeight
  linarith

theorem sqrt_mul_sqNorm_le : √(M.size ρ x₀ k) * sqNorm (M.smooth ρ *ᵥ U) ≤ testForm M ρ κ ℓ x₀ k U := by
  refine (mul_le_mul_of_nonneg_left (FastPart.sqNorm_smooth_le M ρ U) (Real.sqrt_nonneg _)).trans ?_
  rw [sqNorm, Finset.mul_sum]
  refine sum_le_testForm x₀ k U fun x => ?_
  obtain ⟨h1, h2, h3⟩ := parts hM hρ hκ hℓ x₀ k x
  have h4 : √(M.size ρ x₀ k) ≤ M.size ρ x₀ k := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  unfold testWeight
  linarith

end Pointwise

/-! ### The layers -/

/-- A bound of `E[w ϑ_i]` from a bound of `w E[ϑ_i | h_ρ]`. -/
private theorem layerVarMean_le (hM : M.IsAdmissible) {ρ κ : ℝ} (hκ : 0 < κ) {R : ℝ≥0∞} {h : M.Fld} {v : M.Fld → M.Fld} {i : ℕ} (hi : 4 * M.s₀ ≤ layerLength ρ i) {w φ : M.Fld → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hw : ∀ k, 0 ≤ w k)
    (H : ∀ᵐ k ∂M.obsLaw ρ R h, w k * ∫ k', M.layerVar ρ κ v i k k' ∂M.obsLaw (layerLength ρ i) (.ofReal ρ) k ≤ B * φ k) :
    M.layerVarMean ρ R h κ v w i ≤ .ofReal B * ∫⁻ k, .ofReal (φ k) ∂M.obsLaw ρ R h := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ObsModel.layerVarMean]
  refine lintegral_mono_ae ?_
  filter_upwards [H] with k hk
  rw [← ofReal_integral_eq_lintegral_ofReal (layerVarianceMono M hM ρ κ v k hκ i hi).1 (.of_forall fun k' => variance_nonneg _ _), ← ENNReal.ofReal_mul (hw k), ← ENNReal.ofReal_mul hB]
  exact ENNReal.ofReal_le_ofReal hk

/-- **The bounds of the layers** (e.junc.theta and line 6956), for a weight `w ≥ 0` with `w Γ[v] ≤ Bφ` and `w ∑ ς^{1/2} U² ≤ φ`, where `d_ρ B ≤ E τ` and `τ ≤ 1`. -/
theorem d_mul_layerVarMean_le (hM : M.IsAdmissible) {C E Λ Rmax T ρ κ B τ : ℝ} (hC : 0 ≤ C) (hCE : C ≤ E) (hE : 1 ≤ E) (hfast : FastBound C M Rmax) (hΛ : 0 ≤ Λ) (hκ : 0 < κ)
    (hT : 4 * M.s₀ ≤ T) (hℓ : 4 * M.s₀ ≤ M.length (.ofReal T) κ) (hℓρ : M.length (.ofReal T) κ ≤ ρ) (hρ : ρ ≤ Rmax)
    (hcost : ∀ s' ∈ Set.Icc (4 * M.s₀) (M.length (.ofReal T) κ), M.cost s' ≤ .ofReal (Real.exp Λ * M.invMob (.ofReal T) κ)) {R : ℝ≥0∞} {h : M.Fld} {v U : M.Fld → M.Fld} {w φ : M.Fld → ℝ}
    (hB : 0 ≤ B) (hBτ : M.d ρ * B ≤ E * τ) (hτ1 : τ ≤ 1) (hw : ∀ k, 0 ≤ w k)
    (H : ∀ᵐ k ∂M.obsLaw ρ R h, v k = M.smooth ρ *ᵥ U k ∧ w k * M.response (.ofReal ρ) k κ (v k) (v k) ≤ B * φ k ∧ w k * ∑ z, √(M.size ρ z k) * U k z ^ 2 ≤ φ k)
    {i : ℕ} (hi : 4 * M.s₀ ≤ layerLength ρ i) :
    .ofReal (M.d ρ) * M.layerVarMean ρ R h κ v w i ≤
      .ofReal (E * min τ (Real.exp (Λ / 2) * (ρ / M.length (.ofReal T) κ) ^ E * (layerLength ρ i / M.length (.ofReal T) κ) ^ (M.α / 4))) * ∫⁻ k, .ofReal (φ k) ∂M.obsLaw ρ R h := by
  have h0 := hM.s₀_pos
  obtain ⟨-, -, -, ha1, ha, -⟩ := lengthSlopes M hM (.ofReal T) (ENNReal.ofReal_le_ofReal hT) κ hκ
  set ℓ := M.length (.ofReal T) κ with hℓdef
  set a := M.invMob (.ofReal T) κ
  have hℓ0 : 0 < ℓ := by linarith
  have hρ0 : 0 < ρ := hℓ0.trans_le hℓρ
  have hd : 0 ≤ M.d ρ := d_nonneg hM hρ0
  have hα : 0 < M.α := ObsSlopes.α_pos hM
  have ht : 1 ≤ ρ / ℓ := (one_le_div hℓ0).2 hℓρ
  have ht0 : 0 < ρ / ℓ := one_pos.trans_le ht
  have hi0 : 0 < layerLength ρ i := by linarith
  have h1 : ENNReal.ofReal (M.d ρ) * M.layerVarMean ρ R h κ v w i ≤ .ofReal (E * τ) * ∫⁻ k, .ofReal (φ k) ∂M.obsLaw ρ R h := by
    have := layerVarMean_le (φ := φ) hM hκ hi hB hw (H.mono fun k hk => (mul_le_mul_of_nonneg_left (layerVarianceMono M hM ρ κ v k hκ i hi).2.1 (hw k)).trans hk.2.1)
    calc _ ≤ ENNReal.ofReal (M.d ρ) * (.ofReal B * ∫⁻ k, .ofReal (φ k) ∂M.obsLaw ρ R h) := by gcongr
      _ = .ofReal (M.d ρ * B) * ∫⁻ k, .ofReal (φ k) ∂M.obsLaw ρ R h := by rw [ENNReal.ofReal_mul hd, mul_assoc]
      _ ≤ _ := by gcongr
  rcases le_or_gt (layerLength ρ i) ℓ with hiℓ | hiℓ
  · have hκe : 1 / (a * ℓ ^ M.α) = κ := by
      have : 0 < ℓ ^ M.α := Real.rpow_pos_of_pos hℓ0 _
      rw [ha]
      field_simp
    have hq : 0 ≤ (layerLength ρ i / ℓ) ^ (M.α / 4) := by positivity
    have h2 : M.layerVarMean ρ R h κ v w i ≤
        .ofReal (C * Real.exp (Λ / 2) * (ρ / ℓ) ^ C * (layerLength ρ i / ℓ) ^ (M.α / 4) * ρ ^ M.α) * ∫⁻ k, .ofReal (φ k) ∂M.obsLaw ρ R h := by
      refine layerVarMean_le (φ := φ) hM hκ hi (by positivity) hw ?_
      filter_upwards [H] with k hk
      have h3 := (hfast ℓ ρ a (Real.exp Λ) hℓ hℓρ hρ ha1 (Real.one_le_exp hΛ) (fun r hr hr' => hcost r ⟨hr, hr'⟩) k (U k) (layerLength ρ i) hi hiℓ).2
      rw [hκe, ← hk.1, ← Real.exp_half] at h3
      refine (mul_le_mul_of_nonneg_left h3 (hw k)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hk.2.2 (by positivity)
    have h4 : ENNReal.ofReal (M.d ρ) * M.layerVarMean ρ R h κ v w i ≤
        .ofReal (E * (Real.exp (Λ / 2) * (ρ / ℓ) ^ E * (layerLength ρ i / ℓ) ^ (M.α / 4))) * ∫⁻ k, .ofReal (φ k) ∂M.obsLaw ρ R h := by
      refine (mul_le_mul_right h2 _).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul hd]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have h5 : M.d ρ * ρ ^ M.α ≤ 1 := SourceTangent.cutMass_mul_rpow_le hM.ε_nonneg hM.ε_le hρ0
      have h6 : (ρ / ℓ) ^ C ≤ (ρ / ℓ) ^ E := Real.rpow_le_rpow_of_exponent_le ht hCE
      have h7 : Real.exp (Λ / 2) * (ρ / ℓ) ^ C * (layerLength ρ i / ℓ) ^ (M.α / 4) ≤ Real.exp (Λ / 2) * (ρ / ℓ) ^ E * (layerLength ρ i / ℓ) ^ (M.α / 4) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le) hq
      calc _ = C * (Real.exp (Λ / 2) * (ρ / ℓ) ^ C * (layerLength ρ i / ℓ) ^ (M.α / 4)) * (M.d ρ * ρ ^ M.α) := by ring
        _ ≤ C * (Real.exp (Λ / 2) * (ρ / ℓ) ^ C * (layerLength ρ i / ℓ) ^ (M.α / 4)) * 1 := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = C * (Real.exp (Λ / 2) * (ρ / ℓ) ^ C * (layerLength ρ i / ℓ) ^ (M.α / 4)) := mul_one _
        _ ≤ _ := mul_le_mul hCE h7 (by positivity) (by linarith)
    rcases min_choice τ (Real.exp (Λ / 2) * (ρ / ℓ) ^ E * (layerLength ρ i / ℓ) ^ (M.α / 4)) with e | e <;> rw [e]
    exacts [h1, h4]
  · have h2 : 1 ≤ Real.exp (Λ / 2) * (ρ / ℓ) ^ E * (layerLength ρ i / ℓ) ^ (M.α / 4) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (Real.one_le_rpow ht (by linarith)))
        (Real.one_le_rpow ((one_le_div hℓ0).2 hiℓ.le) (by positivity))
    rwa [min_eq_left (hτ1.trans h2)]

end Phi44Eps.Proofs.TestVector
