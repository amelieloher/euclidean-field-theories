module

public import Phi44Eps.Defs.S17.Definitions
public import Phi44Eps.Statements.S16.Noise
public import Phi44Eps.Proofs.S16.Size.Tails
public import Phi44Eps.Proofs.S17.TestVectors.Heat
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The hypotheses of the proof of Lemma 17.7

Paper `paper/phi44eps.tex`, Section 17.5. `Inputs` collects the bounds that hold for all lengths, and `Cell` those of one cell of e.junc.setting, for `R = Λ^k ℓ` and a function `b = K_{r'}^{1/2} b̂` with
`B = |b̂|_*²`. Every absolute constant is replaced by a power of `Λ`, which is allowed since `Λ ≥ C(k)` (e.junc.cond). `C₁` is the constant of `l_s`, and `C₂` that of the hypothesis of e.junc.near. `E` is the exponent
of the two parts of Proposition 17.6 that are used.
-/

public section

open Finset MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.LongLengths

structure Inputs (c₁ C₁ C₂ : ℝ) (J : JunctionConstants) (M : ObsModel) (Rmax : ℝ) : Prop where
  adm : M.IsAdmissible
  two_le : 2 ≤ M.s₀
  c_pos : 0 < c₁
  c_le : c₁ ≤ 1 / 8
  C_ge : 16 / c₁ ≤ C₁
  C_le : C₁ ≤ J.Λ
  k_ge : 12 ≤ junctionC₃ * J.k
  Λ_ge : 16 ≤ J.Λ
  pow_le : J.Λ ^ (10 * J.k) ≤ Real.exp (J.Λ / 2)
  heat_le : TestVector.heatConst ≤ J.Λ
  d_le : ∀ t : ℝ, 0 < t → M.d t ≤ J.Λ * t ^ (-M.α)
  quad : ∀ t : ℝ, M.s₀ < t → Real.exp 1 * t ≤ Rmax → 2 * (M.d t)⁻¹ + M.chi (.ofReal (Real.exp 1 * t)) ≤ C₂ * (Real.exp 1 * t) ^ M.α
  cov_sum : ∀ s : ℝ, M.s₀ ≤ s → s ≤ Rmax → ∑ x, M.cov (.ofReal s) x 0 * Real.exp (8 * c₁ * torusNorm x / s) ≤ J.Λ * s ^ M.α
  centred : ∀ (R : ℝ) (h f : M.Fld), 4 * M.s₀ ≤ R → R ≤ Rmax → eLpNorm (M.centred (.ofReal R) h f) (.ofReal 4) (M.etaLaw (.ofReal R) h) ≤ .ofReal (J.Λ * R ^ (M.α / 2) * √(sqNorm f))
  moment_two : NaturalSize.expMoment 2 ≤ J.Λ
  moment_four : NaturalSize.expMoment 4 ≤ J.Λ
  conv : ∀ (R s : ℝ) (h : M.Fld) (x₀ : TorusSite M.N) (𝒦 : M.Fld), 4 * M.s₀ ≤ s → s ≤ R → R ≤ Rmax → M.size R x₀ h ≤ J.Λ → 0 ≤ 𝒦 → Real.log (R / s) ≤ J.Λ → ∀ f : M.Fld → M.Fld,
    M.weightedSq R h x₀ s (fun k => Matrix.circulant 𝒦 *ᵥ f k) ≤ .ofReal (J.Λ * J.Λ * kernelNorm c₁ R 𝒦 ^ 2) * M.weightedSq R h x₀ s f
  conv_half : ∀ (R s : ℝ) (h : M.Fld) (x₀ : TorusSite M.N) (𝒦 : M.Fld), 4 * M.s₀ ≤ s → s ≤ R → R ≤ Rmax → M.size R x₀ h ≤ J.Λ → 0 ≤ 𝒦 → ∀ b : M.Fld,
    M.weightedSq R h x₀ s (fun _ => Matrix.circulant 𝒦 *ᵥ b) ≤ .ofReal (J.Λ * J.Λ * kernelNorm (c₁ / 2) R 𝒦 ^ 2 * starNormSq (c₁ / 2 / 8) R x₀ b)
  near : ∀ (R s t : ℝ) (h : M.Fld) (x₀ : TorusSite M.N), 4 * M.s₀ ≤ s → s ≤ R → R ≤ Rmax → M.s₀ ≤ t → t ≤ s → M.size R x₀ h ≤ J.Λ →
    ∀ (F : M.Fld → ℝ) (f : M.Fld → M.Fld), Measurable F → Measurable f →
      (∀ k, .ofReal (sqNorm (f k)) ≤ .ofReal (C₂ * s ^ M.α) * ∫⁻ k', .ofReal (F k' ^ 2) ∂M.obsLaw t (.ofReal s) k) →
      M.weightedSqOn {x | torusNorm (x - x₀) ≤ cutRadius C₁ J.Λ R s * R} R h x₀ s f ≤
        .ofReal (J.Λ * cutRadius C₁ J.Λ R s ^ 9 * s ^ M.α) *
          (.ofReal (J.Λ ^ 2) * ∫⁻ k, .ofReal (F k ^ 2) ∂M.obsLaw t (.ofReal R) h +
            .ofReal (Real.exp (-J.Λ)) * (∫⁻ k, .ofReal (F k ^ 4) ∂M.obsLaw t (.ofReal R) h) ^ (1 / 2 : ℝ))
  far : ∀ (R s κ : ℝ) (h b : M.Fld) (x₀ : TorusSite M.N), 4 * M.s₀ ≤ s → s ≤ R → R ≤ Rmax → M.size R x₀ h ≤ J.Λ → 0 < κ → κ ≤ M.θ → 0 ≤ b →
    M.weightedSqOn {x | cutRadius C₁ J.Λ R s * R < torusNorm (x - x₀)} R h x₀ s (fun k => M.smooth s *ᵥ M.meanGrad (.ofReal s) (M.fast (.ofReal R) h κ b) k) ≤
      .ofReal (Real.exp (-2 * J.Λ) * (s / R) * R ^ (2 * M.α) * starNormSq (c₁ / 8) R x₀ b)

/-- One cell, for `b = K_{r'}^{1/2} b̂` and `B = |b̂|_*²`. -/
structure Cell (c₁ E : ℝ) (J : JunctionConstants) (M : ObsModel) (Rmax R ℓ κ : ℝ) (h b : M.Fld) (B : ℝ) (x₀ : TorusSite M.N) : Prop where
  length_ge : 4 * M.s₀ ≤ ℓ
  R_eq : R = J.Λ ^ J.k * ℓ
  R_le : R ≤ Rmax
  rate_pos : 0 < κ
  rate_le : κ ≤ M.θ
  size_le : M.size R x₀ h ≤ J.Λ
  b_nonneg : 0 ≤ b
  B_nonneg : 0 ≤ B
  star_le : starNormSq (c₁ / 8) R x₀ b ≤ J.Λ ^ 2 * B
  fast : ∫⁻ η, .ofReal (M.fast (.ofReal R) h κ b η ^ 2) ∂M.etaLaw (.ofReal R) h ≤ .ofReal (J.Λ ^ E * ℓ ^ M.α * B)
  grad : ∀ s ∈ Set.Icc ℓ R, ∀ u : M.Fld → M.Fld, Measurable u →
    .ofReal |∫ k, u k ⬝ᵥ (M.smooth s *ᵥ (M.condGrad s (M.slowGrad (.ofReal R) h κ b) k - (κ * ℓ ^ M.α) • b)) ∂M.obsLaw s (.ofReal R) h| ≤
      .ofReal (J.Λ ^ E * (ℓ / s) ^ junctionC₃ * √B * (κ * ℓ ^ M.α)) * M.weightedSq R h x₀ s u ^ (1 / 2 : ℝ)

/-! ### Elementary consequences -/

section Elementary

variable {c₁ C₁ C₂ E Rmax R ℓ κ B : ℝ} {J : JunctionConstants} {M : ObsModel} {h b : M.Fld} {x₀ : TorusSite M.N}

theorem alpha_bounds (hM : M.IsAdmissible) : 3 / 2 ≤ M.α ∧ M.α ≤ 8 / 5 := by
  change 3 / 2 ≤ (3 + M.ε) / 2 ∧ (3 + M.ε) / 2 ≤ 8 / 5
  constructor <;> linarith [hM.ε_nonneg, hM.ε_le]

theorem exp_one_mem : 2 < Real.exp 1 ∧ Real.exp 1 < 3 := ⟨by linarith [Real.exp_one_gt_d9], by linarith [Real.exp_one_lt_d9]⟩

theorem Inputs.Λ_pos (I : Inputs c₁ C₁ C₂ J M Rmax) : 0 < J.Λ := by linarith [I.Λ_ge]

theorem Inputs.one_le (I : Inputs c₁ C₁ C₂ J M Rmax) : 1 ≤ J.Λ := by linarith [I.Λ_ge]

theorem Inputs.one_le_k (I : Inputs c₁ C₁ C₂ J M Rmax) : 1 ≤ J.k := by
  have := I.k_ge
  unfold junctionC₃ at this
  linarith

/-- `Λ^{p} ≤ e^{Λ}` in the form in which the exponential terms are used. -/
theorem Inputs.exp_mul_le (I : Inputs c₁ C₁ C₂ J M Rmax) {p : ℝ} (hp : p ≤ 9 * J.k) : Real.exp (-J.Λ) * J.Λ ^ p ≤ J.Λ ^ (-J.k) := by
  have h0 := I.Λ_pos
  have h1 : J.Λ ^ p * J.Λ ^ J.k ≤ Real.exp J.Λ := by
    rw [← Real.rpow_add h0]
    refine (Real.rpow_le_rpow_of_exponent_le I.one_le (by linarith)).trans (I.pow_le.trans (Real.exp_le_exp.2 (by linarith)))
  rw [Real.exp_neg, Real.rpow_neg h0.le, inv_mul_le_iff₀ (Real.exp_pos _), ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h0 _)]
  exact h1

theorem Cell.length_pos (I : Inputs c₁ C₁ C₂ J M Rmax) (H : Cell c₁ E J M Rmax R ℓ κ h b B x₀) : 0 < ℓ := by linarith [I.two_le, H.length_ge]

theorem Cell.length_le (I : Inputs c₁ C₁ C₂ J M Rmax) (H : Cell c₁ E J M Rmax R ℓ κ h b B x₀) : ℓ ≤ R := by
  rw [H.R_eq]
  exact le_mul_of_one_le_left (H.length_pos I).le (Real.one_le_rpow I.one_le (by linarith [I.one_le_k]))

/-- `log(R/s) ≤ Λ` for `s ≥ ℓ`. -/
theorem Cell.log_le (I : Inputs c₁ C₁ C₂ J M Rmax) (H : Cell c₁ E J M Rmax R ℓ κ h b B x₀) {s : ℝ} (hs : ℓ ≤ s) : Real.log (R / s) ≤ J.Λ := by
  have hℓ := H.length_pos I
  have h0 := I.Λ_pos
  have h1 : R / s ≤ J.Λ ^ J.k := by
    rw [div_le_iff₀ (hℓ.trans_le hs), H.R_eq]
    exact mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg h0.le _)
  have h2 : J.Λ ^ J.k ≤ Real.exp (J.Λ / 2) := (Real.rpow_le_rpow_of_exponent_le I.one_le (by linarith [I.one_le_k])).trans I.pow_le
  have hR : 0 < R / s := div_pos (hℓ.trans_le (H.length_le I)) (hℓ.trans_le hs)
  calc Real.log (R / s) ≤ Real.log (Real.exp (J.Λ / 2)) := Real.log_le_log hR (h1.trans h2)
    _ = J.Λ / 2 := Real.log_exp _
    _ ≤ J.Λ := by linarith

/-- `C₁Λ ≤ l_s ≤ Λ³`. -/
theorem Cell.cutRadius_mem (I : Inputs c₁ C₁ C₂ J M Rmax) (H : Cell c₁ E J M Rmax R ℓ κ h b B x₀) {s : ℝ} (hs : ℓ ≤ s) (hsR : s ≤ R) :
    C₁ * J.Λ ≤ cutRadius C₁ J.Λ R s ∧ cutRadius C₁ J.Λ R s ≤ J.Λ ^ 3 := by
  have h1 := H.log_le I hs
  have hs0 := (H.length_pos I).trans_le hs
  have h2 : 0 ≤ Real.log (R / s) := Real.log_nonneg ((one_le_div hs0).2 hsR)
  have hC : 0 < C₁ := (div_pos (by norm_num) I.c_pos).trans_le I.C_ge
  have h3 := I.Λ_ge
  have h4 := I.C_le
  refine ⟨mul_le_mul_of_nonneg_left (by linarith) hC.le, ?_⟩
  calc C₁ * (J.Λ + Real.log (R / s)) ≤ J.Λ * (2 * J.Λ) := mul_le_mul h4 (by linarith) (by linarith) (by linarith)
    _ ≤ J.Λ * (J.Λ * J.Λ) := by gcongr; linarith
    _ = J.Λ ^ 3 := by ring

/-- `|b|² ≤ Λ² B`. -/
theorem Cell.sqNorm_le (I : Inputs c₁ C₁ C₂ J M Rmax) (H : Cell c₁ E J M Rmax R ℓ κ h b B x₀) : sqNorm b ≤ J.Λ ^ 2 * B := by
  refine le_trans (sum_le_sum fun x _ => le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp ?_)) H.star_le
  have h1 : 0 ≤ torusNorm (x - x₀) := norm_nonneg _
  have h2 := I.c_pos
  have h3 := (H.length_pos I).trans_le (H.length_le I)
  positivity

/-- `e^{-Λ} R^{2α} ≤ Λ^{-k} ℓ^{2α}`. -/
theorem Cell.exp_mul_rpow_le (I : Inputs c₁ C₁ C₂ J M Rmax) (H : Cell c₁ E J M Rmax R ℓ κ h b B x₀) : Real.exp (-J.Λ) * R ^ (2 * M.α) ≤ J.Λ ^ (-J.k) * ℓ ^ (2 * M.α) := by
  have hℓ := H.length_pos I
  have h0 := I.Λ_pos
  rw [H.R_eq, Real.mul_rpow (Real.rpow_nonneg h0.le _) hℓ.le, ← Real.rpow_mul h0.le, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (I.exp_mul_le ?_) (Real.rpow_nonneg hℓ.le _)
  have := (alpha_bounds I.adm).2
  nlinarith [I.one_le_k]

end Elementary

end Phi44Eps.Proofs.LongLengths
