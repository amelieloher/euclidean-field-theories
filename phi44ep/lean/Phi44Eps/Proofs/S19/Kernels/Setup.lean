module

public import Phi44Eps.Statements.S19.TransportStatements
import Phi44Eps.Proofs.S19.BlockBounds.Facts
import Phi44Eps.Proofs.S19.BlockBounds.Static
import Phi44Eps.Proofs.S9.Tangent.Response

/-!
# The numbers of a block

Paper `paper/phi44eps.tex`, lines 8176, 8199 and 8235–8240. `BlockFacts C c B` collects what the proof of Lemma 19.5 uses of a block `B`: the bounds for `d_r`, `y_r`, the ratio `ρ = (r/R)^α`, which is large compared with `ε`, and the
exponential moment of `G_r`. `forUpperConstants_of_block` puts them into the order of the constants of Section 19.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal

namespace Phi44Eps.Proofs.BlockSymbol

/-- What Lemma 19.5 uses of a block. -/
structure BlockFacts (C c : ℝ) (B : UpperBlock) : Prop where
  contractive : B.IsContractive
  eps_pos : 0 < B.ε
  one_le : 1 ≤ B.r
  le_side : B.R ≤ B.N
  mass_mul_le : B.d * B.r ^ B.α ≤ C
  y_le : B.y ≤ 1 + C * B.ε
  eps_le_rho : 2 * C * B.ε ≤ B.ρ
  rho_eq : B.ρ = (B.r / B.R) ^ B.α
  row : ∑ x, Real.exp (c * torusNorm x / B.r) * B.G 0 x 0 ≤ C * B.r ^ B.α

private theorem alpha_bounds {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 10) : 3 / 2 ≤ alphaExp ε ∧ alphaExp ε ≤ 8 / 5 := by
  unfold alphaExp
  constructor <;> linarith

/-- `ρ = e^{-αK} ≥ ε^{1/2}`, so `ρ` is large compared with `ε`. -/
private theorem eps_le_rho_of {C ε α K : ℝ} (hC : 0 < C) (h0 : 0 < ε) (h1 : ε ≤ 1 / (4 * C ^ 2)) (h2 : ε ≤ 1 / 10) (hα : α ≤ 8 / 5) (hK : 0 ≤ K) (hK1 : K ≤ 1 / 16 * Real.log (1 / ε)) :
    2 * C * ε ≤ Real.exp (-(α * K)) := by
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  have h3 : α * K ≤ 1 / 2 * Real.log (1 / ε) := by nlinarith
  have h4 : √ε = Real.exp (-(1 / 2 * Real.log (1 / ε))) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h0, one_div ε, Real.log_inv]
    congr 1
    ring
  have h5 : 2 * C * √ε ≤ 1 := by
    have h6 : √ε ≤ 1 / (2 * C) := by
      rw [Real.sqrt_le_left (by positivity)]
      refine h1.trans_eq ?_
      field_simp
      norm_num
    calc 2 * C * √ε ≤ 2 * C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = 1 := by field_simp
  calc 2 * C * ε = 2 * C * √ε * √ε := by rw [mul_assoc (2 * C), Real.mul_self_sqrt h0.le]
    _ ≤ 1 * √ε := mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg _)
    _ = Real.exp (-(1 / 2 * Real.log (1 / ε))) := by rw [one_mul, h4]
    _ ≤ _ := Real.exp_le_exp.2 (neg_le_neg h3)

/-- A statement for the blocks follows from these facts. -/
theorem forUpperConstants_of_block {P : (C c ε : ℝ) → UpperBlock → Prop}
    (H : ∀ C₀ c₀ : ℝ, 0 < C₀ → 0 < c₀ → ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ B : UpperBlock, BlockFacts C₀ c₀ B → P C c B.ε B) :
    ForUpperConstants fun T Rstar C c ε => ForBlocks T Rstar ε (P C c ε) := by
  filter_upwards [BlockLate.exists_lateFacts, blockBoundsStatic] with Cw h1 h2 T
  obtain ⟨C₁, hC₁, c₁, hc₁, h1⟩ := h1 T
  obtain ⟨C₂, hC₂, -, -, h2⟩ := h2 T
  set C₀ := C₁ + C₂ with hC₀
  have hC₀0 : 0 < C₀ := add_pos hC₁ hC₂
  obtain ⟨C, hC, c, hc, H⟩ := H C₀ c₁ hC₀0 hc₁
  refine ⟨C, hC, c, hc, (h1.and h2).mono ?_⟩
  rintro A - ⟨⟨hA, ε₁, hε₁, hε₁1, h1⟩, ε₂, hε₂, h2⟩
  have h3 : 0 < 1 / (4 * C₀ ^ 2) := by positivity
  refine ⟨min (min ε₁ ε₂) (1 / (4 * C₀ ^ 2)), ⟨lt_min (lt_min hε₁.1 hε₂.1) h3, ((min_le_left _ _).trans (min_le_left _ _)).trans_lt hε₁.2⟩, ?_⟩
  rintro ε ⟨h0, hε⟩ B rfl hB
  have l1 : B.ε < ε₁ := hε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have l2 : B.ε < ε₂ := hε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have l3 : B.ε ≤ 1 / (4 * C₀ ^ 2) := hε.le.trans (min_le_right _ _)
  have l4 : B.ε ≤ 1 / 10 := l1.le.trans hε₁1
  obtain ⟨hr, hG⟩ := BlockLate.of_setting hB hA h0 l4
  have F := h1 B.ε ⟨h0, l1⟩ B.g B.lam B.N B.r hB.late hG
  have hy := (h2 B.ε ⟨h0, l2⟩ B.g B.lam B.N B.r hB.coupling_lt_top hB.late hG).2.1
  obtain ⟨a1, a2⟩ := alpha_bounds h0 l4
  have hR : 0 < B.R := hB.pos.trans hB.lt
  have hΓ : Real.Gamma (1 - alphaExp B.ε / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have e1 := UpperBlock.rho_eq hB.pos hR hΓ
  have hK : 0 ≤ B.K := zero_le_one.trans hB.one_le
  have g1 : 2 * C₀ * B.ε ≤ B.ρ := e1 ▸ eps_le_rho_of hC₀0 h0 l3 l4 a2 hK hB.le_log
  have hy1 : B.y ≤ 1 + C₂ * B.ε := hy
  have hy2 : B.y ≤ 1 + C₀ * B.ε := hy1.trans (by rw [hC₀]; linarith [mul_pos hC₁ h0])
  have hρ1 : B.ρ ≤ 1 := by
    rw [e1, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (by change 0 ≤ alphaExp B.ε; linarith) hK
  refine H B
    { contractive :=
        { nonneg := h0.le
          le := by linarith
          ferroParam := hB.good.ferroParam
          pos := hB.pos
          lt := hB.lt
          mass_lt := ?_ }
      eps_pos := h0
      one_le := F.one_le
      le_side := hB.good.le_side
      mass_mul_le := F.mass_mul_le.trans (by rw [hC₀]; linarith)
      y_le := hy2
      eps_le_rho := g1
      rho_eq := ?_
      row := ?_ }
  · have g2 : 0 < C₀ * B.ε := mul_pos hC₀0 h0
    have g3 : (1 - B.ρ) * B.y ≤ (1 - B.ρ) * (1 + C₀ * B.ε) := mul_le_mul_of_nonneg_left hy2 (by linarith)
    nlinarith
  · rw [e1, UpperBlock.K, ← inv_div B.R B.r, Real.inv_rpow (div_pos hR hB.pos).le, Real.rpow_def_of_pos (div_pos hR hB.pos), ← Real.exp_neg]
    congr 1
    ring
  · have e2 (x : TorusSite B.N) : B.G 0 x 0 = twoPoint (torusCutLaw B.N B.ε B.g B.lam B.r 0) x := SourceTangent.fieldCov_zero_eq_twoPoint hB.good.ferroParam B.r x
    simp only [e2]
    refine F.row.trans (mul_le_mul_of_nonneg_right (by rw [hC₀]; linarith) (Real.rpow_pos_of_pos hB.pos _).le)

end Phi44Eps.Proofs.BlockSymbol
