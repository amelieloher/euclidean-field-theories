module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Phi44Eps.Proofs.Foundations.MatrixResolvent.Diagonal

/-!
# The operator `𝒯` on two families of conditional means

Paper `paper/phi44eps.tex`, end of Step 3 of the proof of Lemma 19.6 (lines 8425–8432): "The norm of `(1-𝒮)e^{-t𝒮}` on `ℓ²` is at most `(1-σ(0)) e^{-tσ(0)}`. So the two expressions differ in norm by at most …".
`compare` is this step for vectors in a Hilbert space. `coeFn_integral_toLp`: an integral over the time in `L²` is, almost surely, the integral of the values.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.GaussReduction

section Hilbert

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Two vectors `f + (1-𝒮) ∫ e^{-t𝒮} A(t) dt` are close if their data are close. -/
theorem compare {S : Matrix Y Y ℝ} {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (h₀ : (S - a • (1 : Matrix Y Y ℝ)).PosSemidef) (h₁ : (1 - S).PosSemidef) {A A' : ℝ → Y → H} {f f' : Y → H} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ x, IntegrableOn (fun t : ℝ => ∑ y, NormedSpace.exp (-t • S) x y • A t y) (Ioi 0)) (hA' : ∀ x, IntegrableOn (fun t : ℝ => ∑ y, NormedSpace.exp (-t • S) x y • A' t y) (Ioi 0))
    (hf : ∑ y, ‖f y - f' y‖ ^ 2 ≤ M ^ 2) (hAA : ∀ t, 0 < t → ∑ y, ‖A t y - A' t y‖ ^ 2 ≤ M ^ 2) {w w' : Y → H} (hw : ∀ x, w x = ∫ t in Ioi (0 : ℝ), ∑ y, NormedSpace.exp (-t • S) x y • A t y)
    (hw' : ∀ x, w' x = ∫ t in Ioi (0 : ℝ), ∑ y, NormedSpace.exp (-t • S) x y • A' t y) :
    ∑ x, ‖(f x + w x - ∑ y, S x y • w y) - (f' x + w' x - ∑ y, S x y • w' y)‖ ^ 2 ≤ (2 * a⁻¹ * M) ^ 2 := by
  obtain ⟨V, s, hV, hs⟩ := MatrixResolvent.exists_isDiagonalisation h₀ h₁
  let δ : ℝ → PiLp 2 fun _ : Y => H := fun t => WithLp.toLp 2 fun x => ∑ y, NormedSpace.exp (-t • S) x y • (A t y - A' t y)
  have hδ (t : ℝ) (x : Y) : δ t x = ∑ y, NormedSpace.exp (-t • S) x y • A t y - ∑ y, NormedSpace.exp (-t • S) x y • A' t y := by
    simp only [δ, smul_sub, Finset.sum_sub_distrib]
  have hδi (x : Y) : IntegrableOn (fun t => δ t x) (Ioi 0) := by
    simp only [hδ]
    exact (hA x).sub (hA' x)
  have hδn (t : ℝ) (ht : 0 < t) : ‖δ t‖ ≤ M * Real.exp (-a * t) := by
    have h1 : ‖δ t‖ ^ 2 ≤ (M * Real.exp (-a * t)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [δ, hV.sum_exp_smul]
      refine (hV.sum_norm_sq_le (C := Real.exp (-a * t)) (fun y => A t y - A' t y) _ fun j => ?_).trans ?_
      · rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
        exact mul_le_mul_of_nonneg_right (neg_le_neg (hs j).1) ht.le
      · rw [mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (hAA t ht) (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (Real.exp_pos _).le)).1 h1
  let u : PiLp 2 fun _ : Y => H := ∫ t in Ioi (0 : ℝ), δ t
  have hu (x : Y) : u x = w x - w' x := by
    rw [hw, hw', ← integral_sub (hA x) (hA' x)]
    refine (eval_integral_piLp hδi x).trans (integral_congr_ae (ae_of_all _ fun t => hδ t x))
  have hun : ‖u‖ ≤ a⁻¹ * M := by
    refine (norm_integral_le_of_norm_le ((exp_neg_integrableOn_Ioi 0 ha).const_mul M) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => hδn t ht)).trans_eq ?_
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 ha)]
    simp only [mul_zero, Real.exp_zero]
    field_simp
  let v : PiLp 2 fun _ : Y => H := WithLp.toLp 2 fun x => u x - ∑ y, S x y • u y
  have hv : ‖v‖ ≤ ‖u‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have h1 (x : Y) : v x = ∑ j, V x j • ((1 - s j) • ∑ y, V y j • u y) := by
      simp only [v, hV.sum_smul_eq, sub_smul, one_smul, smul_sub, Finset.sum_sub_distrib, hV.sum_coord]
    simp only [h1]
    refine (hV.sum_norm_sq_le (C := 1) (fun y => u y) _ fun j => ?_).trans_eq (by rw [one_pow, one_mul])
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hs j).2)]
    exact mul_le_mul_of_nonneg_right (by linarith [(hs j).1]) (norm_nonneg _)
  let e : PiLp 2 fun _ : Y => H := WithLp.toLp 2 fun x => f x - f' x
  have he : ‖e‖ ≤ M := by
    refine (sq_le_sq₀ (norm_nonneg _) hM).1 ?_
    rw [PiLp.norm_sq_eq_of_L2]
    exact hf
  have h2 (x : Y) : (f x + w x - ∑ y, S x y • w y) - (f' x + w' x - ∑ y, S x y • w' y) = (e + v) x := by
    simp only [PiLp.add_apply, e, v, hu, smul_sub, Finset.sum_sub_distrib]
    abel
  simp only [h2]
  rw [← PiLp.norm_sq_eq_of_L2]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans ((add_le_add he (hv.trans hun)).trans ?_)) 2
  have h3 : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 ha1
  nlinarith

end Hilbert

/-! ### Integrals of functions in `L²` -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- An integral over the time in `L²` is, almost everywhere, the integral of the values. -/
theorem coeFn_integral_toLp {ν : Measure ℝ} [SFinite ν] {G : ℝ → Ω → ℝ} (hm : StronglyMeasurable (Function.uncurry G)) (hG : ∀ t, MemLp (G t) 2 P) (hi : Integrable (fun t => (hG t).toLp (G t)) ν) :
    (∫ t, (hG t).toLp (G t) ∂ν : Lp ℝ 2 P) =ᵐ[P] fun ω => ∫ t, G t ω ∂ν := by
  have h1 : Integrable (Function.uncurry G) (ν.prod P) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨ae_of_all _ fun t => (hG t).integrable one_le_two, ?_⟩
    refine hi.norm.mono' (hm.norm.integral_prod_right').aestronglyMeasurable (ae_of_all _ fun t => ?_)
    change ‖∫ ω, ‖G t ω‖ ∂P‖ ≤ _
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), Lp.norm_toLp, integral_norm_eq_lintegral_enorm (hG t).aestronglyMeasurable, ← eLpNorm_one_eq_lintegral_enorm (hG t).aestronglyMeasurable]
    exact ENNReal.toReal_mono (hG t).eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ ((Lp.memLp _).integrable one_le_two) h1.integral_prod_right fun s hs _ => ?_
  have h2 (f : Lp ℝ 2 P) : ∫ ω in s, f ω ∂P = inner ℝ (indicatorConstLp 2 hs (measure_ne_top P s) (1 : ℝ)) f := (L2.inner_indicatorConstLp_one hs (measure_ne_top P s) f).symm
  rw [h2, ← integral_inner hi]
  have h3 : Integrable (Function.uncurry G) (ν.prod (P.restrict s)) := h1.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  rw [integral_integral_swap (f := fun ω t => G t ω) h3.swap]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  change inner ℝ _ ((hG t).toLp (G t)) = _
  rw [← h2]
  exact setIntegral_congr_ae hs ((hG t).coeFn_toLp.mono fun ω h _ => h)

end Phi44Eps.Proofs.GaussReduction
