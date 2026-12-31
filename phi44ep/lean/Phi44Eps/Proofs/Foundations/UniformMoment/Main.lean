module

public import Phi44Eps.Statements.Foundations.FndA.OneSite
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.Foundations.OneSite.ByParts

/-!
# The moments on a torus in a uniform field

Paper `paper/phi44eps.tex`, line 4637. The target is `torusUniformFieldMoment`: `λE[φ(x)²] + gE[φ(x)⁴] ≤ 1 + hE[φ(x)]` on a torus, for the uniform field `h`.

Integration by parts with `F = φ(x)` gives this with the additional term `S(x) = E[φ(x)((A + D)φ)(x)]` on the left side. By translation invariance `S(x)` does not depend on `x`, and
`∑_x S(x) = E[⟨φ,(A + D)φ⟩] ≥ 0`, since the symbols of `A` and `D_R` are nonnegative. This replaces the argument with the signs of the entries and of `E[φ(x)φ(y)]`; it does not use `h ≥ 0`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace UniformMoment

/-! ### The forms of `A` and `D_R` are nonnegative -/

section Kernels

variable {N : ℕ} [NeZero N]

/-- The form of a kernel with a nonnegative symbol. -/
private theorem laplace_form_nonneg {F : ℝ → ℝ} (hF : ∀ s, 0 ≤ s → 0 ≤ F s) (f : TorusField N) :
    0 ≤ ∑ x, ∑ y, f x * torusLaplaceKernel N F (x - y) * f y := by
  rw [(torusFourier N).2.2.2.1 F f]
  exact mul_nonneg (by positivity) (sum_nonneg fun k _ => mul_nonneg (hF _ (Fourier.lapSymbol_nonneg _)) (sq_nonneg _))

private theorem kinetic_form_nonneg (ε : ℝ) (f : TorusField N) : 0 ≤ ∑ x, ∑ y, f x * torusKineticKernel N ε (x - y) * f y :=
  laplace_form_nonneg (fun _ hs => Real.rpow_nonneg hs _) f

private theorem abs_torusHeatKernel_le {t : ℝ} (ht : 0 ≤ t) (x : TorusSite N) :
    |torusHeatKernel N t x| ≤ (N : ℝ)⁻¹ ^ 3 * ∑ _k : TorusSite N, 1 := by
  rw [torusHeatKernel, torusLaplaceKernel, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹ ^ 3)]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)) (by positivity)
  rw [abs_mul, Real.abs_exp]
  refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans (Real.exp_le_one_iff.mpr ?_)
  rw [neg_mul]
  exact neg_nonpos.mpr (mul_nonneg ht (Fourier.lapSymbol_nonneg _))

private theorem integrableOn_torusHeat {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) (x : TorusSite N) :
    IntegrableOn (fun t => torusHeatKernel N t x * t ^ (-1 - β)) (Set.Ioi a) := by
  have hc : Continuous fun t => torusHeatKernel N t x := by
    unfold torusHeatKernel torusLaplaceKernel
    fun_prop
  refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (a := -1 - β) (by linarith) ha).const_mul ((N : ℝ)⁻¹ ^ 3 * ∑ _k : TorusSite N, 1))
    (hc.measurable.mul (by fun_prop)).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => ?_))
  have ht0 : 0 < t := ha.trans ht
  have hp : 0 ≤ t ^ (-1 - β) := Real.rpow_nonneg ht0.le _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right (abs_torusHeatKernel_le ht0.le x) hp

private theorem cut_form_nonneg {ε R : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hR : 0 < R) (f : TorusField N) :
    0 ≤ ∑ x, ∑ y, f x * torusCutKernel N ε R (x - y) * f y := by
  obtain ⟨h0, h1⟩ := hε
  have hβ : 0 < alphaExp ε / 2 := by rw [alphaExp]; linarith
  have hβ1 : alphaExp ε / 2 < 1 := by rw [alphaExp]; linarith
  have hi (x y : TorusSite N) := ((integrableOn_torusHeat hβ (pow_pos hR 2) (x - y)).const_mul (f x)).mul_const (f y)
  have he : ∑ x, ∑ y, f x * torusCutKernel N ε R (x - y) * f y = subordConst ε *
      ∫ t in Set.Ioi (R ^ 2), ∑ x, ∑ y, f x * (torusHeatKernel N t (x - y) * t ^ (-1 - alphaExp ε / 2)) * f y := by
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun y _ => hi x y, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [integral_mul_const, integral_const_mul, torusCutKernel]
    ring
  rw [he]
  refine mul_nonneg (div_nonneg hβ.le (Real.Gamma_pos_of_pos (by linarith)).le) (setIntegral_nonneg measurableSet_Ioi fun t ht => ?_)
  have ht0 : 0 < t := (pow_pos hR 2).trans ht
  have hs : ∑ x, ∑ y, f x * (torusHeatKernel N t (x - y) * t ^ (-1 - alphaExp ε / 2)) * f y =
      (∑ x, ∑ y, f x * torusHeatKernel N t (x - y) * f y) * t ^ (-1 - alphaExp ε / 2) := by
    simp only [sum_mul]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [hs]
  exact mul_nonneg (laplace_form_nonneg (fun _ _ => (Real.exp_pos _).le) f) (Real.rpow_nonneg ht0.le _)

private theorem kinetic_neg (ε : ℝ) (x : TorusSite N) : torusKineticKernel N ε (-x) = torusKineticKernel N ε x :=
  (torusFourier N).2.2.2.2.2.1 _ x

private theorem cut_neg (ε R : ℝ) (x : TorusSite N) : torusCutKernel N ε R (-x) = torusCutKernel N ε R x := by
  have h (t : ℝ) : torusHeatKernel N t (-x) = torusHeatKernel N t x := (torusFourier N).2.2.2.2.2.1 _ x
  simp only [torusCutKernel, h]

end Kernels

/-! ### Symmetries of the sites -/

/-- A permutation of the sites that preserves the matrix and the field preserves the law. -/
private theorem integral_ferroLaw_comp {X : Type*} [Fintype X] (e : X ≃ X) {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) {J : Matrix X X ℝ} {h : X → ℝ}
    (hJ : ∀ x y, J (e x) (e y) = J x y) (hh : ∀ x, h (e x) = h x) (F : (X → ℝ) → ℝ) :
    ∫ φ, F (fun y => φ (e y)) ∂ferroLaw g b J h = ∫ φ, F φ ∂ferroLaw g b J h := by
  have hE (φ : X → ℝ) : ferroExponent J h (fun y => φ (e y)) = ferroExponent J h φ := by
    unfold ferroExponent
    rw [← e.sum_comp fun x => ∑ y, J x y * φ x * φ y, ← e.sum_comp fun x => h x * φ x]
    congr 2
    · refine sum_congr rfl fun x _ => ?_
      rw [← e.sum_comp fun y => J (e x) y * φ (e x) * φ y]
      simp only [hJ]
    · simp only [hh]
  have hI (G : (X → ℝ) → ℝ) : ∫ φ, G (fun y => φ (e y)) ∂ferroRef g b X = ∫ φ, G φ ∂ferroRef g b X := by
    have hp := measurePreserving_piCongrLeft (fun _ : X => singleSpin g b) e
    unfold ferroRef
    rw [← hp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
    refine integral_congr_ae (ae_of_all _ fun φ => congrArg G (funext fun y => ?_))
    exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e φ y
  rw [integral_ferroLaw hg, integral_ferroLaw hg]
  congr 1
  rw [← hI fun φ => F φ * Real.exp (ferroExponent J h φ)]
  simp only [hE]

end UniformMoment

open OneSite UniformMoment

/-- The moments on a torus in a uniform field (line 4637). -/
theorem torusUniformFieldMoment : Phi44Eps.TorusUniformFieldMoment.Stmt := by
  intro ε hε g lam h hg ht _ N _ D hD x
  dsimp only
  have hform : ∀ f : TorusField N, 0 ≤ ∑ x, ∑ y, f x * D (x - y) * f y := by
    rcases hD with rfl | ⟨R, hR, rfl⟩
    · intro f
      simp
    · exact cut_form_nonneg hε hR
  have hDneg : ∀ x, D (-x) = D x := by
    rcases hD with rfl | ⟨R, -, rfl⟩
    · exact fun _ => rfl
    · exact cut_neg ε R
  set J := torusMatrix N ε lam D with hJdef
  have hJ : J.IsSymm := Matrix.IsSymm.ext fun a c => by
    simp only [hJdef, torusMatrix, eq_comm (a := c), ← neg_sub a c, kinetic_neg, hDneg]
  rw [torusLaw, ← hJdef]
  have := isProbabilityMeasure_ferroLaw hg (-lam) J fun _ => h
  set μ := ferroLaw g (-lam) J fun _ => h with hμ
  have hpow (n : ℕ) : Integrable (fun φ : TorusField N => φ x ^ n) μ :=
    integrable_ferroLaw hg _ J _ (by fun_prop) (expBounded_pow (expBounded_apply x) n)
  have h1i : Integrable (fun φ : TorusField N => φ x) μ := integrable_ferroLaw hg _ J _ (by fun_prop) (expBounded_apply x)
  have h2i (a c : TorusSite N) : Integrable (fun φ : TorusField N => φ a * φ c) μ :=
    integrable_ferroLaw hg _ J _ (by fun_prop) (expBounded_mul (expBounded_apply a) (expBounded_apply c))
  refine ⟨hpow 4, ?_⟩
  -- the term of `A + D`
  let S : TorusSite N → TorusField N → ℝ := fun a φ => ∑ y, φ a * (torusKineticKernel N ε (a - y) + D (a - y)) * φ y
  have hSi (a : TorusSite N) : Integrable (S a) μ :=
    integrable_finsetSum _ fun y _ => ((h2i a y).const_mul (torusKineticKernel N ε (a - y) + D (a - y))).congr (.of_forall fun φ => by ring)
  have hSx (a : TorusSite N) : ∫ φ, S a φ ∂μ = ∫ φ, S x φ ∂μ := by
    have hJe (u v : TorusSite N) : J (Equiv.addRight (a - x) u) (Equiv.addRight (a - x) v) = J u v := by
      simp only [hJdef, torusMatrix, Equiv.coe_addRight, add_sub_add_right_eq_sub, add_left_inj]
    rw [hμ, ← integral_ferroLaw_comp (Equiv.addRight (a - x)) hg (-lam) hJe (fun _ => rfl) (S x)]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    simp only [S]
    rw [← Equiv.sum_comp (Equiv.addRight (a - x)) fun y => φ a * (torusKineticKernel N ε (a - y) + D (a - y)) * φ y]
    refine sum_congr rfl fun y _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel]
    rw [show a - (y + (a - x)) = x - y by abel]
  have hS : 0 ≤ ∫ φ, S x φ ∂μ := by
    have h0 : 0 ≤ ∫ φ, ∑ a, S a φ ∂μ := integral_nonneg fun φ => by
      have he : ∑ a, S a φ = ∑ a, ∑ y, φ a * torusKineticKernel N ε (a - y) * φ y + ∑ a, ∑ y, φ a * D (a - y) * φ y := by
        simp only [S, mul_add, add_mul, sum_add_distrib]
      rw [Pi.zero_apply, he]
      exact add_nonneg (kinetic_form_nonneg ε φ) (hform φ)
    rw [integral_finsetSum _ fun a _ => hSi a, sum_congr rfl fun a _ => hSx a, sum_const, nsmul_eq_mul] at h0
    exact nonneg_of_mul_nonneg_right h0 (by exact_mod_cast card_pos.mpr ⟨x, mem_univ x⟩)
  -- integration by parts with `F = φ(x)`
  have ibp := (siteIntegrationByParts (TorusSite N) g (-lam) J (fun _ => h) hg ht hJ x (fun φ => φ x) (fun _ => 1) (by fun_prop) (by fun_prop)
    (expBounded_apply x) (expBounded_const 1) fun φ => by simpa only [Function.update_self] using hasDerivAt_id' (φ x)).2.2
  have e (φ : TorusField N) : φ x * (g.toReal * φ x ^ 3 - ∑ y, J x y * φ y - h) = g.toReal * φ x ^ 4 + lam * φ x ^ 2 + S x φ - h * φ x := by
    have hs : ∑ y, J x y * φ y = -(∑ y, (torusKineticKernel N ε (x - y) + D (x - y)) * φ y) - lam * φ x := by
      have : ∀ y, J x y * φ y = -((torusKineticKernel N ε (x - y) + D (x - y)) * φ y) - (if x = y then lam * φ y else 0) := fun y => by
        simp only [hJdef, torusMatrix]
        split_ifs <;> ring
      simp only [this, sum_sub_distrib, sum_neg_distrib, sum_ite_eq, mem_univ, ite_true]
    have hS' : S x φ = φ x * ∑ y, (torusKineticKernel N ε (x - y) + D (x - y)) * φ y := by
      simp only [S, mul_sum, mul_assoc]
    rw [hs, hS']
    ring
  have i4 := (hpow 4).const_mul g.toReal
  have i2 := (hpow 2).const_mul lam
  rw [← hμ] at ibp
  simp only [e] at ibp
  have i42 : Integrable (fun φ : TorusField N => g.toReal * φ x ^ 4 + lam * φ x ^ 2) μ := i4.add i2
  have i42S : Integrable (fun φ : TorusField N => g.toReal * φ x ^ 4 + lam * φ x ^ 2 + S x φ) μ := i42.add (hSi x)
  rw [integral_sub i42S (h1i.const_mul h), integral_add i42 (hSi x), integral_add i4 i2] at ibp
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul] at ibp
  linarith

end Phi44Eps.Proofs
