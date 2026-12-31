module

public import Phi44.Proofs.S12.OneLink.Inv
public import Phi44.Proofs.S12.OneLink.Lp
public import Phi44.Proofs.S12.OneLink.Column
import Mathlib.Tactic.Linarith

/-!
# The first bound of Lemma 12.1: `|𝒥(u, y)| ≤ C e^{-c|u - by|/b}` (paper line 3903)

The column `𝒥(·, y) = ℋ⁻¹ T* e_y` is the inverse of the constant datum `T* e_y = b⁻³ 1_{block(y)}`. The bound (e.inverse) with
`p = ∞` and `k = 1` bounds its `L^∞` norm, hence its value at every field.
-/

open MeasureTheory Finset
open scoped ENNReal Matrix

namespace Phi44.Proofs

variable {b N' : ℕ} [NeZero b] [NeZero N']

/-- The constant of the first bound: `C₁ b⁻¹ e^{c₀} · (number of sites of a block)`. -/
@[expose] public noncomputable def oneLinkFirstConst (b : ℕ) (C₁ c₀ : ℝ) : ℝ :=
  C₁ * (b : ℝ) ^ 2 * ((b : ℝ) ^ 3)⁻¹ * Real.exp c₀ * (Real.exp 1 * coerciveExpMass (1 / b))

theorem oneLink_first_kernel (c₀ : ℝ) (hc₀ : 0 < c₀) (y : TorusSite N') (u : TorusSite (b * N')) :
    ∑ x' : TorusSite (b * N'), Real.exp (-(c₀ / b) * torusDist u x') * ((blockAvg b N')ᵀ x' y) ≤
      ((b : ℝ) ^ 3)⁻¹ * Real.exp c₀ * (Real.exp 1 * coerciveExpMass (1 / b)) *
        Real.exp (-(c₀ / b) * torusDist u (scaleSite b y)) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  have hent : ∀ x', (blockAvg b N')ᵀ x' y = if inBlock b y x' then ((b : ℝ) ^ 3)⁻¹ else 0 := by
    intro x'; simp [blockAvg, Matrix.transpose_apply]
  calc ∑ x' : TorusSite (b * N'), Real.exp (-(c₀ / b) * torusDist u x') * ((blockAvg b N')ᵀ x' y)
      ≤ ∑ x' : TorusSite (b * N'), ((b : ℝ) ^ 3)⁻¹ * Real.exp c₀ * Real.exp (-(c₀ / b) * torusDist u (scaleSite b y)) *
          (if inBlock b y x' then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun x' _ => ?_
        rw [hent]
        split_ifs with h
        · have hr := coercive_block_radius y x' h
          have h1 := coercive_dist_triangle u x' (scaleSite b y)
          rw [mul_one, mul_comm]
          rw [mul_assoc, mul_comm (Real.exp _)]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have : (c₀ / b) * torusDist u (scaleSite b y) ≤ (c₀ / b) * (torusDist u x' + b) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have e : (c₀ / b) * (b : ℝ) = c₀ := by field_simp
          nlinarith
        · simp
    _ = ((b : ℝ) ^ 3)⁻¹ * Real.exp c₀ * Real.exp (-(c₀ / b) * torusDist u (scaleSite b y)) *
          ∑ x' : TorusSite (b * N'), (if inBlock b y x' then (1 : ℝ) else 0) := by rw [Finset.mul_sum]
    _ ≤ ((b : ℝ) ^ 3)⁻¹ * Real.exp c₀ * Real.exp (-(c₀ / b) * torusDist u (scaleSite b y)) *
          (Real.exp 1 * coerciveExpMass (1 / b)) :=
        mul_le_mul_of_nonneg_left (oneLink_block_card_le y) (by positivity)
    _ = _ := by ring

/-- **The first bound** (paper line 3903): at every field, `|𝒥(u, y)| ≤ C e^{-c₀|u - by|/b}`. -/
public theorem oneLink_first {V : TorusField (b * N') → ℝ} {φ' : TorusField N'}
    {Jl : TorusField N' → TorusField (b * N') → Matrix (TorusSite (b * N')) (TorusSite N') ℝ} {C₁ c₀ : ℝ}
    (hC₁ : 0 ≤ C₁) (hc₀ : 0 < c₀) (hJ : IsLink b V Jl)
    (hD : HasGibbsDensity (conditionalPotential b V φ'))
    (hprob : IsProbabilityMeasure (conditionalLaw b V φ')) (hInv : OneLinkInv V φ' C₁ c₀)
    (y : TorusSite N') (u : TorusSite (b * N')) (φ : TorusField (b * N')) :
    |Jl φ' φ u y| ≤ oneLinkFirstConst b C₁ c₀ * Real.exp (-(c₀ / b) * torusDist u (scaleSite b y)) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  have hT := hJ φ'
  set F : TorusField (b * N') → (Fin 1 → TorusSite (b * N')) → ℝ := fun _ I => (blockAvg b N')ᵀ (I 0) y with hF
  have hcont : Continuous (fun ψ : TorusField (b * N') => Jl φ' ψ u y) := (hT.contDiff u y).continuous
  have hnn : ∀ x', 0 ≤ (blockAvg b N')ᵀ x' y := by
    intro x'
    simp only [blockAvg, Matrix.transpose_apply, Matrix.of_apply]; split_ifs <;> positivity
  have hbd : ∀ I' : Fin 1 → TorusSite (b * N'),
      eLpNorm (fun φ => F φ I') ⊤ (conditionalLaw b V φ') ≤ ENNReal.ofReal ((blockAvg b N')ᵀ (I' 0) y) := by
    intro I'
    rw [eLpNorm_exponent_top (by fun_prop)]
    refine eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun φ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn _)]
  have hmain := oneLink_inv1_real (V := V) (φ' := φ') hC₁ hInv ⊤ le_top F
    (fun ψ I => Jl φ' ψ (I 0) y) (fun I => (hT.contDiff _ _).of_le (by decide)) (fun I => hT.memLp _ _)
    (fun I => memLp_const _) (fun I => memLp_const _) (fun ψ I => (hT.equation y ψ I))
    (fun x' => (blockAvg b N')ᵀ x' y) hnn hbd u
  have hker := oneLink_first_kernel c₀ hc₀ y u
  have hB : 0 ≤ C₁ * (b : ℝ) ^ 2 * ∑ x', Real.exp (-(c₀ / b) * torusDist u x') * (blockAvg b N')ᵀ x' y :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun x' _ => mul_nonneg (Real.exp_nonneg _) (hnn x'))
  have := oneLink_pointwise_of_top hD hcont hB hmain φ
  refine this.trans ?_
  have e := mul_le_mul_of_nonneg_left hker (show 0 ≤ C₁ * (b : ℝ) ^ 2 by positivity)
  refine e.trans (le_of_eq ?_)
  unfold oneLinkFirstConst
  ring

end Phi44.Proofs
