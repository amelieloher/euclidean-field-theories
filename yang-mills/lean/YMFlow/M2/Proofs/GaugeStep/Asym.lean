module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Real inequalities for l.gauge

The size `Λ = L^D(2 + L⁴)^D` of the truncated fields (`L = log β`) against powers of `L`; a threshold
`β₀` above which `4L^{13D}` is at most `β^{ε₁/2}` and `δβ^{1/2}` (`isLittleO_log_rpow_rpow_atTop`);
the bounds `Cβ^C ≤ |C|β₀^{|C|}` and `β₀^{-w} ≤ β^{-w+ε₁}` for `1 ≤ β ≤ β₀`.
-/

public section

noncomputable section

open Filter Topology

namespace YMFlow.M2.Proofs.GaugeStep

/-! ## `Λ` against powers of `L` -/

section Lam

variable {L D : ℝ} (hL : 4 ≤ L) (hD : 0 ≤ D)
include hL hD

theorem one_le_Lrpow : 1 ≤ L ^ D := Real.one_le_rpow (by linarith) hD

theorem lam_le : L ^ D * (2 + L ^ 4) ^ D ≤ L ^ (6 * D) := by
  have hL0 : 0 < L := by linarith
  have h5 : 2 + L ^ 4 ≤ L ^ 5 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hL 4]
  calc L ^ D * (2 + L ^ 4) ^ D ≤ L ^ D * (L ^ 5) ^ D := by gcongr
    _ = L ^ (6 * D) := by
        rw [← Real.rpow_natCast_mul hL0.le, ← Real.rpow_add hL0]
        congr 1
        push_cast
        ring

theorem lam_ge : L ^ D ≤ L ^ D * (2 + L ^ 4) ^ D := by
  have : 1 ≤ (2 + L ^ 4) ^ D := Real.one_le_rpow (by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ L) 4]) hD
  have := one_le_Lrpow hL hD
  nlinarith

theorem four_lam_le : 4 * (L ^ D * (2 + L ^ 4) ^ D) ≤ L ^ (6 * D + 1) := by
  have hL0 : 0 < L := by linarith
  rw [Real.rpow_add hL0, Real.rpow_one]
  have := lam_le hL hD
  have : 0 ≤ L ^ (6 * D) := by positivity
  nlinarith

theorem lam_poly_le :
    (L ^ D * (2 + L ^ 4) ^ D + 1) ^ 2 * L ^ D ≤ 4 * L ^ (13 * D) := by
  have hL0 : 0 < L := by linarith
  have h1 := lam_le hL hD
  have h6 : 1 ≤ L ^ (6 * D) := Real.one_le_rpow (by linarith) (by linarith)
  have h0 : 0 ≤ L ^ D * (2 + L ^ 4) ^ D := by positivity
  have hLD : 0 ≤ L ^ D := by positivity
  have e : L ^ (13 * D) = (L ^ (6 * D)) ^ 2 * L ^ D := by
    rw [show (13 : ℝ) * D = 6 * D + 6 * D + D by ring, Real.rpow_add hL0, Real.rpow_add hL0]
    ring
  rw [e]
  have : (L ^ D * (2 + L ^ 4) ^ D + 1) ^ 2 ≤ (2 * L ^ (6 * D)) ^ 2 := by gcongr; linarith
  calc (L ^ D * (2 + L ^ 4) ^ D + 1) ^ 2 * L ^ D ≤ (2 * L ^ (6 * D)) ^ 2 * L ^ D :=
        mul_le_mul_of_nonneg_right this hLD
    _ = 4 * ((L ^ (6 * D)) ^ 2 * L ^ D) := by ring

end Lam

/-! ## The threshold -/

theorem eventually_log_le (K : ℝ) {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, Real.log β ^ K ≤ c * β ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop K hs).bound hc
  obtain ⟨β₀, hβ₀⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨β₀, fun β hβ => ?_⟩
  obtain ⟨h1, h2⟩ := hβ₀ β hβ
  have hl : 0 ≤ Real.log β := Real.log_nonneg h2
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
  exact h1

theorem four_le_log {β : ℝ} (h : Real.exp 4 ≤ β) : 4 ≤ Real.log β :=
  (Real.le_log_iff_exp_le ((Real.exp_pos 4).trans_le h)).2 h

/-- **The threshold of the large `β`.** -/
theorem exists_large (D : ℝ) {ε₁ δ : ℝ} (hε : 0 < ε₁) (hδ : 0 < δ) :
    ∃ β₀ : ℝ, 3 ≤ β₀ ∧ ∀ β ≥ β₀, 4 ≤ Real.log β ∧
      4 * Real.log β ^ (13 * D) ≤ β ^ (ε₁ / 2) ∧ 4 * Real.log β ^ (13 * D) ≤ δ * β ^ ((1 : ℝ) / 2) := by
  obtain ⟨b₁, h₁⟩ := eventually_log_le (13 * D) (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨b₂, h₂⟩ := eventually_log_le (13 * D) (by norm_num : (0 : ℝ) < 1 / 2)
    (by positivity : 0 < δ / 4)
  refine ⟨max (max b₁ b₂) (max 3 (Real.exp 4)), le_max_of_le_right (le_max_left _ _), fun β hβ => ?_⟩
  have hb₁ : b₁ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hb₂ : b₂ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hb₄ : Real.exp 4 ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  refine ⟨four_le_log hb₄, ?_, ?_⟩
  · have := h₁ β hb₁
    linarith
  · have := h₂ β hb₂
    linarith

/-! ## Small `β` -/

theorem rpow_self_le {β β₀ C : ℝ} (h1 : 1 ≤ β) (h2 : β ≤ β₀) : C * β ^ C ≤ |C| * β₀ ^ |C| := by
  have hp : 0 ≤ β ^ C := Real.rpow_nonneg (by linarith) _
  calc C * β ^ C ≤ |C| * β ^ C := mul_le_mul_of_nonneg_right (le_abs_self C) hp
    _ ≤ |C| * β ^ |C| :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (le_abs_self C)) (abs_nonneg C)
    _ ≤ |C| * β₀ ^ |C| :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) h2 (abs_nonneg C)) (abs_nonneg C)

theorem rpow_lower {β β₀ w ε₁ : ℝ} (h1 : 1 ≤ β) (h2 : β ≤ β₀) (hw : 0 ≤ w) (hε : 0 ≤ ε₁) :
    β₀ ^ (-w) ≤ β ^ (-w + ε₁) :=
  (Real.rpow_le_rpow_of_nonpos (by linarith) h2 (by linarith)).trans
    (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))

/-! ## The final arithmetic for large `β` -/

theorem large_real1 {d D K₀ Λ t M CLo CFo CN a b X : ℝ} (hd : 0 ≤ d) (hCLo : 0 ≤ CLo)
    (hCFo : 0 ≤ CFo) (hCN : 0 ≤ CN) (hKK : K₀ * K₀ * a ≤ X) (hT : t * ((Λ + 1) ^ 2 * K₀) * b ≤ X) :
    d ^ 3 * (K₀ * (2 * 2 ^ D * K₀)) * (CLo * a) + K₀ * (2 * 2 ^ D * K₀) * (CFo * a) +
        3 * ((d + 1) ^ 3 * (t * (M + 1) ^ 2 * (Λ + 1) ^ 2) * K₀) * (CN * b + CN * b + CN * b) ≤
      (2 * 2 ^ D * (d ^ 3 * CLo + CFo) + 9 * (d + 1) ^ 3 * (M + 1) ^ 2 * CN) * X := by
  have e : d ^ 3 * (K₀ * (2 * 2 ^ D * K₀)) * (CLo * a) + K₀ * (2 * 2 ^ D * K₀) * (CFo * a) +
        3 * ((d + 1) ^ 3 * (t * (M + 1) ^ 2 * (Λ + 1) ^ 2) * K₀) * (CN * b + CN * b + CN * b) =
      2 * 2 ^ D * (d ^ 3 * CLo + CFo) * (K₀ * K₀ * a) +
        9 * (d + 1) ^ 3 * (M + 1) ^ 2 * CN * (t * ((Λ + 1) ^ 2 * K₀) * b) := by ring
  rw [e, add_mul]
  gcongr

theorem large_real2 {d Λ t M CLo CPo CN a b c X : ℝ} (hd : 0 ≤ d) (hCLo : 0 ≤ CLo) (hCPo : 0 ≤ CPo)
    (hCN : 0 ≤ CN) (hM : 0 ≤ M) (ha : a ≤ X) (hc : c ≤ X) (h2 : t * Λ ^ 2 * b ≤ X)
    (h1 : t * (Λ + 1) * b ≤ X) :
    CLo * a + (CPo * b * (M * t * Λ ^ 2) + CPo * c) +
        8 * (d + 1) ^ 3 * (M * t * (Λ + 1)) * (5 * (CN * b)) + CLo * a ≤
      (2 * CLo + CPo * M + CPo + 40 * (d + 1) ^ 3 * M * CN) * X := by
  have e : CLo * a + (CPo * b * (M * t * Λ ^ 2) + CPo * c) +
        8 * (d + 1) ^ 3 * (M * t * (Λ + 1)) * (5 * (CN * b)) + CLo * a =
      2 * CLo * a + CPo * M * (t * Λ ^ 2 * b) + CPo * c +
        40 * (d + 1) ^ 3 * M * CN * (t * (Λ + 1) * b) := by ring
  rw [e, add_mul, add_mul, add_mul]
  gcongr

end YMFlow.M2.Proofs.GaugeStep
