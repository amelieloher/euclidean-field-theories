module

public import Phi44Eps.Statements.S5.FiniteStatements
import Phi44Eps.Statements.Foundations.FndA.Blocks
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.Blocks.BlockSpin
import Phi44Eps.Proofs.Foundations.Blocks.Products
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Quartic spins as limits of blocks of signs

Proof of `SignApproximation.Stmt`, paper `paper/phi44eps.tex`, lines 760–766 (Griffiths and Simon).

Let `ρ_N` be the law of `η_N ∑ σ(a)` for one block of signs with the couplings `1/N` only, and let `ν` be the probability law with the density proportional to
`exp(-g s⁴/4)`. By `blockSpinOneSite` and `productLimitWithGaussianBound` the products of the `ρ_N` over the sites converge to the product of the `ν`, for continuous functions with a
Gaussian bound. The couplings `η_N² J(x,y)` and the field are the density `exp(½⟨φ_N,Jφ_N⟩ + ⟨h,φ_N⟩)`, a function of the block spins that does not depend on `N`
(`ferroExponent_blockMatrix`). So the mean of `F(φ_N)` is a quotient of two integrals against the product of the `ρ_N` (`integral_blockSignLaw`), the limit is the same
quotient for the product of the `ν` (`integral_ferroLaw_quartic`), and numerator and denominator converge.

The couplings are nonnegative for large `N`, since `N η_N² → 0`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace SignApproximation

variable {X : Type} [Fintype X]

/-! ### Products of tilted laws -/

/-- A product of laws with the densities `exp (f (φ x))`, normalised, is the product measure with the density `exp (∑ f (φ x))`, normalised. -/
private theorem pi_tilted {α : Type*} [MeasurableSpace α] (m : Measure α) [SigmaFinite m] (f : α → ℝ) (_hp : IsProbabilityMeasure (m.tilted f)) :
    (Measure.pi fun _ : X => m.tilted f) = (Measure.pi fun _ : X => m).tilted fun φ => ∑ x, f (φ x) := by
  refine Measure.pi_eq fun s hs => ?_
  have hZ : ∫ φ : X → α, Real.exp (∑ x, f (φ x)) ∂(Measure.pi fun _ : X => m) = ∏ _x : X, ∫ s, Real.exp (f s) ∂m := by
    simp_rw [Real.exp_sum]
    exact integral_fintype_prod_eq_prod fun (_ : X) s => Real.exp (f s)
  rw [tilted_apply_eq_ofReal_integral' _ (MeasurableSet.univ_pi hs), hZ, Measure.restrict_pi_pi]
  simp_rw [Real.exp_sum, ← Finset.prod_div_distrib]
  rw [integral_fintype_prod_eq_prod fun (_ : X) s => Real.exp (f s) / ∫ s, Real.exp (f s) ∂m,
    ENNReal.ofReal_prod_of_nonneg fun x _ => integral_nonneg fun s => div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)]
  exact Finset.prod_congr rfl fun x _ => (tilted_apply_eq_ofReal_integral' _ (hs x)).symm

/-- The law of a finite ferromagnet as a tilted measure. -/
private theorem ferroLaw_eq_tilted {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) :
    ferroLaw g b J h = (ferroRef g b X).tilted (ferroExponent J h) := by
  have hpos := integral_exp_ferroExponent_pos hg b J h
  rw [ferroLaw, ferroMeasure_eq, ferroPartition_eq_ofReal hg, Measure.tilted, ← withDensity_smul _ (by fun_prop)]
  congr 1
  funext φ
  rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hpos.le), ENNReal.ofReal_inv_of_pos hpos]

private theorem integral_tilted_eq_div {α : Type*} [MeasurableSpace α] (m : Measure α) (f G : α → ℝ) :
    ∫ a, G a ∂m.tilted f = (∫ a, G a * Real.exp (f a) ∂m) / ∫ a, Real.exp (f a) ∂m := by
  rw [integral_tilted, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only [smul_eq_mul]
  ring

/-! ### The blocks -/

/-- The law of the signs of one block, with the couplings `1/N` only. -/
private noncomputable def signs (N : ℕ) : Measure (Fin N → ℝ) := ferroLaw ⊤ 1 (fun _ _ => (N : ℝ)⁻¹) 0

/-- The spin of one block. -/
private noncomputable def spin (g : ℝ≥0∞) (N : ℕ) (σ : Fin N → ℝ) : ℝ := blockScale g N * ∑ a, σ a

/-- The law `ρ_N` of the spin of one block. -/
private noncomputable def spinLaw (g : ℝ≥0∞) (N : ℕ) : Measure ℝ := (signs N).map (spin g N)

@[fun_prop]
private theorem continuous_spin (g : ℝ≥0∞) (N : ℕ) : Continuous (spin g N) := by
  unfold spin
  fun_prop

omit [Fintype X] in
@[fun_prop]
private theorem continuous_signBlockSpin (g : ℝ≥0∞) (N : ℕ) : Continuous (signBlockSpin (X := X) g N) := by
  unfold signBlockSpin
  fun_prop

private theorem isProbabilityMeasure_signs (N : ℕ) : IsProbabilityMeasure (signs N) := isProbabilityMeasure_ferroLaw ENNReal.zero_lt_top _ _ _

private theorem isProbabilityMeasure_spinLaw (g : ℝ≥0∞) (N : ℕ) : IsProbabilityMeasure (spinLaw g N) :=
  have := isProbabilityMeasure_signs N
  (Measure.isProbabilityMeasure_map_iff (continuous_spin g N).aemeasurable).2 this

/-- The exponent of the couplings `1/N` inside the blocks. -/
private noncomputable def inner (N : ℕ) (σ : X × Fin N → ℝ) : ℝ := ∑ x, ferroExponent (fun _ _ => (N : ℝ)⁻¹) 0 fun a => σ (x, a)

/-- The couplings `η² J` and the field `η h` act on the block spins as `J` and `h` (line 765). -/
private theorem ferroExponent_blockMatrix [DecidableEq X] (g : ℝ≥0∞) (J : Matrix X X ℝ) (h : X → ℝ) (N : ℕ) (σ : X × Fin N → ℝ) :
    ferroExponent (blockMatrix g J N) (fun p => blockScale g N * h p.1) σ = inner N σ + ferroExponent J h (signBlockSpin g N σ) := by
  have h1 : ∑ p : X × Fin N, ∑ q : X × Fin N, blockMatrix g J N p q * σ p * σ q =
      (∑ x, ∑ a, ∑ a', (N : ℝ)⁻¹ * σ (x, a) * σ (x, a')) + ∑ x, ∑ y, J x y * signBlockSpin g N σ x * signBlockSpin g N σ y := by
    simp only [Fintype.sum_prod_type, blockMatrix, add_mul, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy.symm]) (by simp)]
      simp
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have e : J x y * signBlockSpin g N σ x * signBlockSpin g N σ y = blockScale g N ^ 2 * J x y * ((∑ a, σ (x, a)) * ∑ a, σ (y, a)) := by
        simp only [signBlockSpin]
        ring
      rw [e, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a' _ => by ring
  have h2 : ∑ p : X × Fin N, blockScale g N * h p.1 * σ p = ∑ x, h x * signBlockSpin g N σ x := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [signBlockSpin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [ferroExponent, inner, h1, h2, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, add_div, Finset.sum_div, add_assoc]

/-- The product over the sites and the product over all signs. -/
private theorem map_uncurry_ferroRef (g : ℝ≥0∞) (b : ℝ) (N : ℕ) :
    (Measure.pi fun _ : X => ferroRef g b (Fin N)).map (MeasurableEquiv.curry X (Fin N) ℝ).symm = ferroRef g b (X × Fin N) := by
  have hsf : SigmaFinite (ferroRef g b (Fin N)) := by unfold ferroRef; infer_instance
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [MeasurableEquiv.map_apply]
  have e : (MeasurableEquiv.curry X (Fin N) ℝ).symm ⁻¹' Set.univ.pi s = Set.univ.pi fun x => Set.univ.pi fun a => s (x, a) := by
    ext τ
    simp [MeasurableEquiv.coe_curry_symm, Function.uncurry, Set.mem_pi]
  rw [e, Measure.pi_pi, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun x _ => by rw [ferroRef, Measure.pi_pi]

/-- Integrals against the product of the laws `ρ_N` are integrals over all signs. -/
private theorem integral_pi_spinLaw (g : ℝ≥0∞) (N : ℕ) {G : (X → ℝ) → ℝ} (hG : Continuous G) :
    ∫ φ, G φ ∂(Measure.pi fun _ : X => spinLaw g N) =
      (∫ σ, G (signBlockSpin g N σ) * Real.exp (inner N σ) ∂ferroRef ⊤ 1 (X × Fin N)) / ∫ σ : X × Fin N → ℝ, Real.exp (inner N σ) ∂ferroRef ⊤ 1 (X × Fin N) := by
  have hp := isProbabilityMeasure_signs N
  have hp' := isProbabilityMeasure_spinLaw g N
  have e1 : (Measure.pi fun _ : X => spinLaw g N) = (Measure.pi fun _ : X => signs N).map fun τ x => spin g N (τ x) :=
    (Measure.pi_map_pi fun _ => (continuous_spin g N).aemeasurable).symm
  have hs : signs N = (ferroRef ⊤ 1 (Fin N)).tilted (ferroExponent (fun _ _ => (N : ℝ)⁻¹) 0) := ferroLaw_eq_tilted ENNReal.zero_lt_top _ _ _
  have hsf : SigmaFinite (ferroRef ⊤ 1 (Fin N)) := by unfold ferroRef; infer_instance
  have hc : Continuous fun (τ : X → Fin N → ℝ) x => spin g N (τ x) := continuous_pi fun x => (continuous_spin g N).comp (continuous_apply x)
  rw [e1, integral_map hc.aemeasurable hG.aestronglyMeasurable, hs, pi_tilted _ _ (hs ▸ hp), integral_tilted_eq_div, ← map_uncurry_ferroRef,
    integral_map_equiv, integral_map_equiv]
  rfl

private theorem integral_exp_inner_ne_zero (N : ℕ) : ∫ σ : X × Fin N → ℝ, Real.exp (inner N σ) ∂ferroRef ⊤ 1 (X × Fin N) ≠ 0 := by
  classical
  have h := integral_exp_ferroExponent_pos (X := X × Fin N) ENNReal.zero_lt_top 1 (blockMatrix ⊤ 0 N) fun p => blockScale ⊤ N * (0 : X → ℝ) p.1
  simp only [ferroExponent_blockMatrix] at h
  simpa [ferroExponent] using h.ne'

/-- The mean of `F(φ_N)` as a quotient of integrals against the product of the laws `ρ_N`. -/
private theorem integral_blockSignLaw [DecidableEq X] (g : ℝ≥0∞) (J : Matrix X X ℝ) (h : X → ℝ) (N : ℕ) {F : (X → ℝ) → ℝ} (hF : Continuous F) :
    ∫ σ, F (signBlockSpin g N σ) ∂blockSignLaw g J h N = (∫ φ, F φ * Real.exp (ferroExponent J h φ) ∂(Measure.pi fun _ : X => spinLaw g N)) /
      ∫ φ, Real.exp (ferroExponent J h φ) ∂(Measure.pi fun _ : X => spinLaw g N) := by
  rw [blockSignLaw, integral_ferroLaw ENNReal.zero_lt_top, integral_pi_spinLaw g N (by fun_prop), integral_pi_spinLaw g N (by fun_prop),
    div_div_div_cancel_right₀ (integral_exp_inner_ne_zero N)]
  simp only [ferroExponent_blockMatrix, Real.exp_add, mul_assoc, mul_comm (Real.exp (inner N _))]

/-! ### The quartic spins -/

/-- The law `ν` with the density proportional to `exp(-g s⁴/4)`. -/
private noncomputable def quartic (g : ℝ≥0∞) (b : ℝ) : Measure ℝ := (singleSpin g b).tilted fun _ => 0

private theorem isProbabilityMeasure_quartic {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) : IsProbabilityMeasure (quartic g b) :=
  have : NeZero (singleSpin g b) := ⟨singleSpin_ne_zero g b⟩
  isProbabilityMeasure_tilted (by simpa using integrable_exp_singleSpin hg b 0)

private theorem integral_singleSpin {g : ℝ≥0∞} (hg : g < ⊤) (b : ℝ) (F : ℝ → ℝ) :
    ∫ s, F s ∂singleSpin g b = ∫ s, F s * Real.exp (-(g.toReal / 4 * s ^ 4)) := by
  rw [singleSpin, ite_eq_right hg.ne, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]

private theorem integral_quartic {g : ℝ≥0∞} (hg : g < ⊤) (b : ℝ) (F : ℝ → ℝ) :
    ∫ s, F s ∂quartic g b = (∫ s, F s * Real.exp (-(g.toReal / 4 * s ^ 4))) / ∫ s, Real.exp (-(g.toReal / 4 * s ^ 4)) := by
  rw [quartic, integral_tilted_eq_div, integral_singleSpin hg, integral_singleSpin hg]
  simp only [Real.exp_zero, mul_one, one_mul]

/-- The mean of `F` in the quartic ferromagnet as a quotient of integrals against the product of the laws `ν`. -/
private theorem integral_ferroLaw_quartic {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (F : (X → ℝ) → ℝ) :
    ∫ φ, F φ ∂ferroLaw g b J h = (∫ φ, F φ * Real.exp (ferroExponent J h φ) ∂(Measure.pi fun _ : X => quartic g b)) /
      ∫ φ, Real.exp (ferroExponent J h φ) ∂(Measure.pi fun _ : X => quartic g b) := by
  have hZ : ∫ _φ : X → ℝ, (1 : ℝ) ∂ferroRef g b X ≠ 0 := by
    simpa [ferroExponent] using (integral_exp_ferroExponent_pos (X := X) hg b 0 0).ne'
  have key : ∀ G : (X → ℝ) → ℝ, ∫ φ, G φ ∂(Measure.pi fun _ : X => quartic g b) = (∫ φ, G φ ∂ferroRef g b X) / ∫ _φ : X → ℝ, (1 : ℝ) ∂ferroRef g b X := fun G => by
    unfold quartic
    rw [pi_tilted _ _ (isProbabilityMeasure_quartic hg b), integral_tilted_eq_div]
    simp only [Finset.sum_const_zero, Real.exp_zero, mul_one]
    rfl
  rw [integral_ferroLaw hg, key, key, div_div_div_cancel_right₀ hZ]

/-! ### The limits -/

/-- The laws `ρ_N` converge to `ν` for continuous functions with a Gaussian bound. -/
private theorem spinLaw_convergence {g : ℝ≥0∞} (hg0 : 0 < g) (hg1 : g < ⊤) (b : ℝ) {F : ℝ → ℝ} (hF : Continuous F)
    (hb : ∃ C : ℝ, ∀ s, |F s| ≤ C * Real.exp (C * s ^ 2)) :
    Integrable F (quartic g b) ∧ (∀ᶠ N in atTop, Integrable F (spinLaw g N)) ∧
      Tendsto (fun N => ∫ s, F s ∂spinLaw g N) atTop (𝓝 (∫ s, F s ∂quartic g b)) := by
  obtain ⟨-, -, h3, h4, h5⟩ := blockSpinOneSite g hg0 hg1 F hF hb
  refine ⟨?_, Eventually.of_forall fun N => ?_, ?_⟩
  · refine (integrable_tilted_iff (by simpa using integrable_exp_singleSpin hg0 b 0) F).2 ?_
    simp only [Real.exp_zero, one_smul]
    rw [singleSpin, ite_eq_right hg1.ne, integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine h3.congr (ae_of_all _ fun s => ?_)
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
  · exact (integrable_map_measure hF.aestronglyMeasurable (by fun_prop)).2 (h4 N)
  · rw [integral_quartic hg1]
    refine h5.congr fun N => ?_
    exact (integral_map (by fun_prop) hF.aestronglyMeasurable).symm

/-- A bound by `A exp(K ∑(1 + φ²))` is a Gaussian bound in the form of `ProductLimitWithGaussianBound`. -/
private theorem exists_gaussian_bound {G : (X → ℝ) → ℝ} {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hG : ∀ φ, |G φ| ≤ A * Real.exp (K * quadWeight φ)) :
    ∃ C : ℝ, ∀ φ, |G φ| ≤ C * Real.exp (C * ∑ x, φ x ^ 2) := by
  have h0 : 0 ≤ A * Real.exp (K * Fintype.card X) := by positivity
  refine ⟨A * Real.exp (K * Fintype.card X) + K, fun φ => (hG φ).trans ?_⟩
  have hS : 0 ≤ ∑ x, φ x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have e : quadWeight φ = Fintype.card X + ∑ x, φ x ^ 2 := by simp [quadWeight, Finset.sum_add_distrib]
  rw [e, mul_add, Real.exp_add, ← mul_assoc]
  gcongr <;> linarith

/-- The numerators converge; the denominators are the case `G = 1`. -/
private theorem tendsto_numerator {g : ℝ≥0∞} (hg0 : 0 < g) (hg1 : g < ⊤) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) {G : (X → ℝ) → ℝ} (hG : Continuous G)
    (hb : ExpBounded G) :
    Tendsto (fun N => ∫ φ, G φ * Real.exp (ferroExponent J h φ) ∂(Measure.pi fun _ : X => spinLaw g N)) atTop
      (𝓝 (∫ φ, G φ * Real.exp (ferroExponent J h φ) ∂(Measure.pi fun _ : X => quartic g b))) := by
  obtain ⟨C, hC0, hC⟩ := expBounded_le_quadWeight hb
  refine (productLimitWithGaussianBound X ℕ atTop (fun N _ => spinLaw g N) (fun _ => quartic g b) (fun N _ => isProbabilityMeasure_spinLaw g N)
    (fun _ => isProbabilityMeasure_quartic hg0 b) (fun _ F hF hFb => spinLaw_convergence hg0 hg1 b hF hFb) _ (by fun_prop) ?_).2.2
  refine exists_gaussian_bound (A := C) (K := C + ((∑ x, ∑ y, |J x y|) + ∑ x, |h x|)) hC0 (by positivity) fun φ => ?_
  rw [abs_mul, Real.abs_exp, add_mul, Real.exp_add, ← mul_assoc]
  exact mul_le_mul (hC φ) (Real.exp_le_exp.2 ((le_abs_self _).trans (abs_ferroExponent_le J h φ))) (Real.exp_pos _).le (by positivity)

private theorem integral_exp_quartic_ne_zero {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) :
    ∫ φ, Real.exp (ferroExponent J h φ) ∂(Measure.pi fun _ : X => quartic g b) ≠ 0 := by
  intro h0
  have := isProbabilityMeasure_ferroLaw hg b J h
  have h1 := integral_ferroLaw_quartic hg b J h fun _ => 1
  rw [h0, div_zero] at h1
  simp at h1

/-- A function of exponential growth of the block spins is a function of exponential growth of the signs. -/
private theorem expBounded_comp_signBlockSpin (g : ℝ≥0∞) (N : ℕ) {F : (X → ℝ) → ℝ} (hb : ExpBounded F) :
    ExpBounded fun σ => F (signBlockSpin g N σ) := by
  obtain ⟨C, hC⟩ := hb
  have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  refine ⟨C + C * |blockScale g N|, fun σ => (hC _).trans ?_⟩
  have h1 : ∑ x, |signBlockSpin g N σ x| ≤ |blockScale g N| * ∑ p, |σ p| := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [signBlockSpin, abs_mul]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
  have h2 : 0 ≤ ∑ p, |σ p| := Finset.sum_nonneg fun p _ => abs_nonneg _
  have h3 : C * ∑ x, |signBlockSpin g N σ x| ≤ (C + C * |blockScale g N|) * ∑ p, |σ p| := by
    have := mul_le_mul_of_nonneg_left h1 hC0
    have := mul_nonneg hC0 h2
    linarith
  have h4 : 0 ≤ C * |blockScale g N| := by positivity
  exact mul_le_mul (by linarith) (Real.exp_le_exp.2 h3) (Real.exp_pos _).le (by positivity)

/-! ### The signs of the couplings -/

/-- `N η_N² → 0`. -/
private theorem tendsto_mul_blockScale_sq (g : ℝ≥0∞) : Tendsto (fun N : ℕ => (N : ℝ) * blockScale g N ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => ((3 * g.toReal) ^ (-(1 / 4 : ℝ))) ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).const_mul (((3 * g.toReal) ^ (-(1 / 4 : ℝ))) ^ 2)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e : (N : ℝ) ^ (-(1 / 2 : ℝ)) = N * ((N : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN'.le, ← Real.rpow_one_add' hN'.le (by norm_num)]
    norm_num
  rw [blockScale, mul_pow, e]
  ring

private theorem blockMatrix_eventually_nonneg [DecidableEq X] (g : ℝ≥0∞) {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) :
    ∀ᶠ N : ℕ in atTop, ∀ p q, 0 ≤ blockMatrix g J N p q := by
  have h1 : ∀ᶠ N : ℕ in atTop, ∀ x, -1 < (N : ℝ) * blockScale g N ^ 2 * J x x := by
    refine eventually_all.2 fun x => ?_
    have h2 := (tendsto_mul_blockScale_sq g).mul_const (J x x)
    rw [zero_mul] at h2
    exact h2.eventually_const_lt (by norm_num)
  filter_upwards [h1, eventually_gt_atTop 0] with N hN hN0 p q
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  unfold blockMatrix
  split_ifs with hpq
  · rw [← hpq]
    have e : (N : ℝ)⁻¹ + blockScale g N ^ 2 * J p.1 p.1 = (N : ℝ)⁻¹ * (1 + N * blockScale g N ^ 2 * J p.1 p.1) := by
      field_simp
    rw [e]
    exact mul_nonneg (inv_nonneg.2 hN'.le) (by linarith [hN p.1])
  · rw [zero_add]
    exact mul_nonneg (sq_nonneg _) (hJ.2 _ _ hpq)

end SignApproximation

open Phi44Eps.Proofs.SignApproximation in
/-- **Quartic spins are limits of blocks of signs** (lines 760–766; Griffiths and Simon). -/
theorem signApproximation : Phi44Eps.SignApproximation.Stmt := by
  intro X _ _ g b hg0 hg1 J hJ
  refine ⟨blockMatrix_eventually_nonneg g hJ, fun h F hF hb => ⟨integrable_ferroLaw hg0 b J h hF hb, Eventually.of_forall fun N => ?_, ?_⟩⟩
  · exact integrable_ferroLaw ENNReal.zero_lt_top _ _ _ (hF.comp (continuous_signBlockSpin g N)) (expBounded_comp_signBlockSpin g N hb)
  · have hden := tendsto_numerator hg0 hg1 b J h continuous_const (expBounded_const 1)
    simp only [one_mul] at hden
    simp only [integral_blockSignLaw g J h _ hF]
    rw [integral_ferroLaw_quartic hg0]
    exact (tendsto_numerator hg0 hg1 b J h hF hb).div hden (integral_exp_quartic_ne_zero hg0 b J h)

end Phi44Eps.Proofs
