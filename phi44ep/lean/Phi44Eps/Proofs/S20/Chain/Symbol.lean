module

public import Phi44Eps.Statements.Foundations.FndA.Torus
public import Phi44Eps.Statements.S20.KernelStatements
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.Foundations.Fourier.TorusCharacter
import Phi44Eps.Proofs.S1112.Free.Symbol
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The operators in the smoothing bound

Paper `paper/phi44eps.tex`, line 8688. With `D = D_r` and `D' = D_{er}` the symbol of `S = D' D⁻¹` is at most `1/2` (`cutMultiplier_half`; the paper has `e^{-α}`). So the symbol of `D' (D' - D' D⁻¹ D')⁻¹ D' = D' (1-S)⁻¹` is at most
`d_r`, and its product with `X`, the symbol of `-Δ`, is at most `d_r r⁻²` (`back_symbol_le`). `op F` is the matrix of `F(-Δ)` on the torus; its quadratic form is diagonal in the momenta.
-/

public section

open MeasureTheory Set
open scoped Matrix ComplexConjugate

namespace Phi44Eps.Proofs.LowerChainPath

/-! ### Symbols -/

section Symbols

variable {ε r X : ℝ}

theorem cutMultiplier_half (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hr : 0 < r) (hX : 0 ≤ X) : cutMultiplier ε (Real.exp 1 * r) X ≤ cutMultiplier ε r X / 2 := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hb : 0 < Real.exp 2 := Real.exp_pos 2
  have hb1 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hβ := FreeField.half_alpha_ge hε
  have e1 : (Real.exp 1 * r) ^ 2 = Real.exp 2 * r ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    norm_num
  let G : ℝ → ℝ := fun t => Real.exp (-t * X) * t ^ (-1 - alphaExp ε / 2)
  have hG : IntegrableOn G (Ioi (r ^ 2)) := FreeField.integrableOn_exp_mul_rpow hε hr2 hX
  have h1 : ∫ t in Ioi (Real.exp 2 * r ^ 2), G t = Real.exp 2 * ∫ t in Ioi (r ^ 2), G (Real.exp 2 * t) := by
    rw [integral_comp_mul_left_Ioi G _ hb, smul_eq_mul, mul_inv_cancel_left₀ hb.ne']
  have h2 : ∫ t in Ioi (r ^ 2), G (Real.exp 2 * t) ≤ ∫ t in Ioi (r ^ 2), Real.exp 2 ^ (-1 - alphaExp ε / 2) * G t := by
    refine integral_mono_of_nonneg ?_ (hG.const_mul _) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (mul_nonneg hb.le (hr2.trans ht).le) _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := hr2.trans ht
      simp only [G]
      rw [Real.mul_rpow hb.le ht0.le, mul_left_comm]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg ht0.le _)) (Real.rpow_nonneg hb.le _)
      nlinarith [mul_nonneg ht0.le hX, mul_nonneg (sub_nonneg.2 hb1) (mul_nonneg ht0.le hX)]
  have h3 : Real.exp 2 * Real.exp 2 ^ (-1 - alphaExp ε / 2) ≤ 1 / 2 := by
    have h4 : Real.exp 2 * Real.exp 2 ^ (-1 - alphaExp ε / 2) = Real.exp (-alphaExp ε) := by
      rw [← Real.exp_mul, ← Real.exp_add]
      congr 1
      ring
    rw [h4]
    calc Real.exp (-alphaExp ε) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      _ ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hc := (FreeField.subordConst_pos hε (by linarith : ε < 1)).le
  have hI : 0 ≤ ∫ t in Ioi (r ^ 2), G t := setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hr2.trans ht).le _)
  rw [integral_const_mul] at h2
  rw [cutMultiplier, cutMultiplier, e1]
  change subordConst ε * ∫ t in Ioi (Real.exp 2 * r ^ 2), G t ≤ subordConst ε * (∫ t in Ioi (r ^ 2), G t) / 2
  rw [h1, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  calc Real.exp 2 * ∫ t in Ioi (r ^ 2), G (Real.exp 2 * t) ≤ Real.exp 2 * (Real.exp 2 ^ (-1 - alphaExp ε / 2) * ∫ t in Ioi (r ^ 2), G t) := mul_le_mul_of_nonneg_left h2 hb.le
    _ = Real.exp 2 * Real.exp 2 ^ (-1 - alphaExp ε / 2) * ∫ t in Ioi (r ^ 2), G t := by ring
    _ ≤ 1 / 2 * ∫ t in Ioi (r ^ 2), G t := mul_le_mul_of_nonneg_right h3 hI
    _ = _ := by ring

theorem cutMultiplier_pos (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hr : 0 < r) (hX : 0 ≤ X) : 0 < cutMultiplier ε r X := LowerKernel.cutMultiplier_pos hε hε1 hr hX

/-- The symbol of the covariance `D' - D' D⁻¹ D'` of the noise. -/
@[expose] noncomputable def noiseSymbol (ε r X : ℝ) : ℝ :=
  cutMultiplier ε (Real.exp 1 * r) X - cutMultiplier ε (Real.exp 1 * r) X * (cutMultiplier ε r X)⁻¹ * cutMultiplier ε (Real.exp 1 * r) X

theorem half_le_noiseSymbol (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hr : 0 < r) (hX : 0 ≤ X) : cutMultiplier ε (Real.exp 1 * r) X / 2 ≤ noiseSymbol ε r X := by
  have h1 := cutMultiplier_half hε hε1 hr hX
  have h2 := cutMultiplier_pos hε hε1 hr hX
  have h3 := cutMultiplier_pos hε hε1 (by positivity : 0 < Real.exp 1 * r) hX
  rw [noiseSymbol]
  generalize cutMultiplier ε (Real.exp 1 * r) X = a at *
  generalize cutMultiplier ε r X = c at *
  have h4 : a * c⁻¹ ≤ 1 / 2 := by rw [← div_eq_mul_inv, div_le_iff₀ h2]; linarith
  nlinarith

theorem noiseSymbol_pos (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hr : 0 < r) (hX : 0 ≤ X) : 0 < noiseSymbol ε r X :=
  (half_pos (cutMultiplier_pos hε hε1 (by positivity : 0 < Real.exp 1 * r) hX)).trans_le (half_le_noiseSymbol hε hε1 hr hX)

/-- The symbol of `D' (D' - D' D⁻¹ D')⁻¹ D'`. -/
@[expose] noncomputable def backSymbol (ε r X : ℝ) : ℝ := cutMultiplier ε (Real.exp 1 * r) X * (noiseSymbol ε r X)⁻¹ * cutMultiplier ε (Real.exp 1 * r) X

/-- "The variance of the first factor is at most `C d_r |v|²`; for `∇* v` it is at most `C d_r r⁻² |v|²`" (line 8692), with `C = 1`. -/
theorem back_symbol_le (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hr : 0 < r) (hX : 0 ≤ X) : backSymbol ε r X ≤ cutMass ε r ∧ X * backSymbol ε r X ≤ cutMass ε r * (r ^ 2)⁻¹ := by
  have h1 := cutMultiplier_half hε hε1 hr hX
  have h3 := cutMultiplier_pos hε hε1 (by positivity : 0 < Real.exp 1 * r) hX
  have h5 := half_le_noiseSymbol hε hε1 hr hX
  have h6 := noiseSymbol_pos hε hε1 hr hX
  have h7 := FreeField.cutMultiplier_le hε (by linarith : ε < 1) hr hX
  have hd := FreeField.cutMass_pos (by linarith : ε < 1) hr
  have hr2 : 0 < r ^ 2 := by positivity
  have h8 : backSymbol ε r X ≤ cutMass ε r * Real.exp (-(r ^ 2 * X)) := by
    refine le_trans ?_ h7
    rw [backSymbol]
    generalize cutMultiplier ε (Real.exp 1 * r) X = a at *
    rw [← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ h6]
    nlinarith
  have h9 : r ^ 2 * X * Real.exp (-(r ^ 2 * X)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (r ^ 2 * X)]
  refine ⟨h8.trans (mul_le_of_le_one_right hd.le (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))), ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀ hr2]
  calc X * backSymbol ε r X * r ^ 2 ≤ X * (cutMass ε r * Real.exp (-(r ^ 2 * X))) * r ^ 2 := by gcongr
    _ = cutMass ε r * (r ^ 2 * X * Real.exp (-(r ^ 2 * X))) := by ring
    _ ≤ cutMass ε r * 1 := mul_le_mul_of_nonneg_left h9 hd.le
    _ = _ := mul_one _

end Symbols

/-! ### Operators -/

variable {N : ℕ} [NeZero N]

/-- The matrix of `F(-Δ)` on the torus. -/
@[expose] noncomputable def op (N : ℕ) [NeZero N] (F : ℝ → ℝ) : Matrix (TorusSite N) (TorusSite N) ℝ := Matrix.circulant (torusLaplaceKernel N F)

theorem op_congr {F G : ℝ → ℝ} (h : ∀ X, 0 ≤ X → F X = G X) : op N F = op N G := by rw [op, op, LowerKernel.torusLaplaceKernel_congr h]

theorem op_mul (F G : ℝ → ℝ) : op N F * op N G = op N fun X => F X * G X := (torusFunctionalCalculus N).1 F G

theorem op_one : op N (fun _ => 1) = 1 := by
  ext x y
  rw [op, Matrix.circulant_apply, LowerKernel.torusLaplaceKernel_one, Matrix.one_apply]
  simp only [sub_eq_zero]

theorem op_sub (F G : ℝ → ℝ) : op N F - op N G = op N fun X => F X - G X := by
  ext x y
  exact (LowerKernel.torusLaplaceKernel_sub F G (x - y)).symm

theorem op_transpose (F : ℝ → ℝ) : (op N F)ᵀ = op N F := by
  ext x y
  rw [Matrix.transpose_apply, op, Matrix.circulant_apply, Matrix.circulant_apply, ← neg_sub x y, LowerKernel.torusLaplaceKernel_neg]

theorem op_inv {F : ℝ → ℝ} (hF : ∀ X, 0 ≤ X → F X ≠ 0) : (op N F)⁻¹ = op N fun X => (F X)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [op_mul, ← op_one (N := N)]
  exact op_congr fun X hX => mul_inv_cancel₀ (hF X hX)

/-- The quadratic form is diagonal in the momenta. -/
theorem form_op (F : ℝ → ℝ) (f : TorusField N) :
    f ⬝ᵥ (op N F *ᵥ f) = (N : ℝ)⁻¹ ^ 3 * ∑ k, F (lapSymbol (torusMomentum k)) * ‖Phi44Eps.torusFourier f k‖ ^ 2 := by
  rw [← (torusFourier N).2.2.2.1 F f]
  simp only [dotProduct, Matrix.mulVec, op, Matrix.circulant_apply, Finset.mul_sum, mul_assoc]

theorem form_mono {F G : ℝ → ℝ} (h : ∀ X, 0 ≤ X → F X ≤ G X) (f : TorusField N) : f ⬝ᵥ (op N F *ᵥ f) ≤ f ⬝ᵥ (op N G *ᵥ f) := by
  rw [form_op, form_op]
  gcongr with k _
  exact h _ (Fourier.lapSymbol_nonneg _)

theorem form_const_mul (c : ℝ) (F : ℝ → ℝ) (f : TorusField N) : f ⬝ᵥ (op N (fun X => c * F X) *ᵥ f) = c * (f ⬝ᵥ (op N F *ᵥ f)) := by
  rw [form_op, form_op]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

theorem posDef_op {F : ℝ → ℝ} (hF : ∀ X, 0 ≤ X → 0 < F X) : (op N F).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun f hf => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, op_transpose]
  · have hN : (0 : ℝ) < (N : ℝ)⁻¹ ^ 3 := by
      have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
      positivity
    rw [star_trivial, form_op]
    refine mul_pos hN ?_
    have h0 (k : TorusSite N) : 0 ≤ F (lapSymbol (torusMomentum k)) * ‖Phi44Eps.torusFourier f k‖ ^ 2 := mul_nonneg (hF _ (Fourier.lapSymbol_nonneg _)).le (by positivity)
    by_contra hc
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => h0 k).1 (le_antisymm (not_lt.1 hc) (Finset.sum_nonneg fun k _ => h0 k))
    have h2 : ∑ x, f x ^ 2 = 0 := by
      rw [(torusFourier N).2.1 f, Finset.sum_eq_zero fun k hk => ?_, mul_zero]
      exact (mul_eq_zero.1 (h1 k hk)).resolve_left (hF _ (Fourier.lapSymbol_nonneg _)).ne'
    refine hf (funext fun x => ?_)
    exact pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (f x)).1 h2 x (Finset.mem_univ x))

private theorem char_single (k : TorusSite N) (j : Fin 3) : Fourier.torusChar k (Pi.single j 1) = ZMod.stdAddChar (k j) := by
  rw [Fourier.torusChar, Finset.prod_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

private theorem fourier_diff (i : Fin 3) (f : TorusField N) (k : TorusSite N) :
    Phi44Eps.torusFourier (torusDiff i f) k = (ZMod.stdAddChar (k i) - 1) * Phi44Eps.torusFourier f k := by
  have h1 : ∑ x, (f (x + Pi.single i 1) : ℂ) * Fourier.torusChar k (-x) = ZMod.stdAddChar (k i) * ∑ x, (f x : ℂ) * Fourier.torusChar k (-x) := by
    rw [← Equiv.sum_comp (Equiv.addRight (Pi.single i (1 : ZMod N))) fun x => (f x : ℂ) * Fourier.torusChar k (-x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h2 : Fourier.torusChar k (-x) = Fourier.torusChar k (Pi.single i 1) * Fourier.torusChar k (-(x + Pi.single i 1)) := by
      rw [← Fourier.torusChar_add_right]
      congr 1
      abel
    rw [Equiv.coe_addRight, h2, char_single]
    ring
  simp only [Phi44Eps.torusFourier, Fourier.exp_neg_momentumDot_torusRep, torusDiff, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, h1, one_mul]

/-- `∑ᵢ |∇ᵢ f|² = ⟨f, -Δ f⟩`. -/
theorem sum_sq_diff (f : TorusField N) : ∑ i : Fin 3, ∑ y, torusDiff i f y ^ 2 = f ⬝ᵥ (op N (fun X => X) *ᵥ f) := by
  rw [form_op]
  rw [Finset.sum_congr rfl fun i _ => (torusFourier N).2.1 (torusDiff i f), ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h (i : Fin 3) : ‖Phi44Eps.torusFourier (torusDiff i f) k‖ ^ 2 = 2 * (1 - Real.cos (torusMomentum k i)) * ‖Phi44Eps.torusFourier f k‖ ^ 2 := by
    rw [fourier_diff, norm_mul, mul_pow, Fourier.cos_torusMomentum]
    congr 1
    have h1 : Complex.normSq (ZMod.stdAddChar (k i)) = 1 := by rw [Complex.normSq_eq_norm_sq, AddChar.norm_apply, one_pow]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, h1]
    simp
    ring
  simp only [h, ← Finset.sum_mul, ← Finset.mul_sum, lapSymbol]

end Phi44Eps.Proofs.LowerChainPath
