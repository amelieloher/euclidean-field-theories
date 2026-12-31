module

public import SigmaModel.Proofs.Cal.TestsLimit.General
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Hölder for polynomials of random variables, for `CalTestsLimit` (P2:L5189)

The difference of the means of a polynomial of two families of random variables is controlled by
the mean squares of the differences, a uniform bound for the first family and moments of the
second one.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CalTestsLimit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A real `L^n` bound of the norm bounds the integral of the `n`-th power. -/
theorem integral_norm_pow_le {F : Type*} [NormedAddCommGroup F] {f : Ω → F} {n : ℕ}
    (hn : n ≠ 0) (hf : MemLp f (n : ℝ≥0∞) μ) {N : ℝ}
    (hle : (eLpNorm f (n : ℝ≥0∞) μ).toReal ≤ N) : ∫ ω, ‖f ω‖ ^ n ∂μ ≤ N ^ n := by
  have hn' : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hn
  have h := hf.eLpNorm_eq_integral_rpow_norm hn' (ENNReal.natCast_ne_top n)
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast] at h
  have hI : 0 ≤ ∫ ω, ‖f ω‖ ^ n ∂μ := integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _
  rw [h, ENNReal.toReal_ofReal (Real.rpow_nonneg hI _)] at hle
  have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hI _) hle n
  rwa [Real.rpow_inv_natCast_pow hI hn] at h2

/-- Difference of the means of a polynomial of two families of random variables, when the first
family is uniformly bounded, the second has moments and they are close in mean square. -/
theorem abs_integral_eval_sub_le [IsProbabilityMeasure μ] {σ : Type*} [Fintype σ]
    (f : MvPolynomial σ ℝ) {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (hpoly : ∀ B : ℝ, 1 ≤ B → ∀ g g' : σ → ℝ, (∀ i, |g i| ≤ B) →
      (∀ i, |g' i| ≤ B) → |MvPolynomial.eval g f| ≤ C * B ^ d ∧
        |MvPolynomial.eval g f - MvPolynomial.eval g' f| ≤ C * B ^ d * ∑ i, |g i - g' i|)
    (a b : σ → Ω → ℝ) (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i))
    {Ba Rb M Δ : ℝ} (hBa : 1 ≤ Ba) (haB : ∀ᵐ ω ∂μ, ∀ i, |a i ω| ≤ Ba)
    (hbR : ∀ i ω, |b i ω| ≤ Rb) (hmom : ∀ i, ∫ ω, |b i ω| ^ (2*d+2) ∂μ ≤ M)
    (hΔ : ∀ i, ∫ ω, (a i ω - b i ω)^2 ∂μ ≤ Δ) :
    |(∫ ω, MvPolynomial.eval (fun i => a i ω) f ∂μ) -
        ∫ ω, MvPolynomial.eval (fun i => b i ω) f ∂μ| ≤
      C * Ba ^ d * Real.sqrt ((Fintype.card σ + 1 : ℝ) ^ (2*d+1) *
        (1 + Fintype.card σ * M)) * (Fintype.card σ * Real.sqrt Δ) := by
  set W : Ω → ℝ := fun ω => 1 + ∑ i, |b i ω| with hW
  set S : Ω → ℝ := fun ω => ∑ i, |a i ω - b i ω| with hS
  have hWm : Measurable W := measurable_const.add
    (Finset.measurable_sum _ fun i _ => (hb i).norm)
  have hSm : Measurable S := Finset.measurable_sum _ fun i _ => ((ha i).sub (hb i)).norm
  have hW1 : ∀ ω, 1 ≤ W ω := fun ω =>
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hS0 : ∀ ω, 0 ≤ S ω := fun ω => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hbW : ∀ ω i, |b i ω| ≤ W ω := fun ω i =>
    (Finset.single_le_sum (f := fun i => |b i ω|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  set WR : ℝ := 1 + ∑ _i : σ, Rb with hWR
  have hWle : ∀ ω, W ω ≤ WR := fun ω => by
    simp only [hW, hWR]
    exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => hbR i ω)
  set SR : ℝ := ∑ _i : σ, (Ba + Rb) with hSR
  have hSle : ∀ᵐ ω ∂μ, S ω ≤ SR := by
    filter_upwards [haB] with ω hω
    exact Finset.sum_le_sum fun i _ => (abs_sub _ _).trans (add_le_add (hω i) (hbR i ω))
  have hWdm : AEStronglyMeasurable (fun ω => W ω ^ d) μ := (hWm.pow_const d).aestronglyMeasurable
  have hWd : MemLp (fun ω => W ω ^ d) 2 μ := by
    refine MemLp.of_bound hWdm (WR ^ d) (ae_of_all _ fun ω => ?_)
    have h0 : 0 ≤ W ω := zero_le_one.trans (hW1 ω)
    rw [Real.norm_of_nonneg (pow_nonneg h0 _)]
    exact pow_le_pow_left₀ h0 (hWle ω) d
  have hSL : MemLp S 2 μ := by
    refine MemLp.of_bound hSm.aestronglyMeasurable SR ?_
    filter_upwards [hSle] with ω hω
    rwa [Real.norm_of_nonneg (hS0 ω)]
  -- the polynomial bounds
  have hpt : ∀ᵐ ω ∂μ, |MvPolynomial.eval (fun i => a i ω) f| ≤ C * (Ba * WR) ^ d ∧
      |MvPolynomial.eval (fun i => b i ω) f| ≤ C * (Ba * WR) ^ d ∧
      |MvPolynomial.eval (fun i => a i ω) f - MvPolynomial.eval (fun i => b i ω) f| ≤
        C * Ba ^ d * (W ω ^ d * S ω) := by
    filter_upwards [haB] with ω hω
    have h0 : 0 ≤ W ω := zero_le_one.trans (hW1 ω)
    have hB : 1 ≤ Ba * W ω := one_le_mul_of_one_le_of_one_le hBa (hW1 ω)
    have h1 : ∀ i, |a i ω| ≤ Ba * W ω := fun i =>
      (hω i).trans (le_mul_of_one_le_right (zero_le_one.trans hBa) (hW1 ω))
    have h2 : ∀ i, |b i ω| ≤ Ba * W ω := fun i =>
      (hbW ω i).trans (le_mul_of_one_le_left h0 hBa)
    have h3 : C * (Ba * W ω) ^ d ≤ C * (Ba * WR) ^ d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hB)
        (mul_le_mul_of_nonneg_left (hWle ω) (zero_le_one.trans hBa)) d) hC
    obtain ⟨c1, c2⟩ := hpoly _ hB _ _ h1 h2
    obtain ⟨c3, -⟩ := hpoly _ hB _ _ h2 h1
    refine ⟨c1.trans h3, c3.trans h3, c2.trans_eq ?_⟩
    rw [mul_pow]
    simp only [hS]
    ring
  have hm : ∀ c : σ → Ω → ℝ, (∀ i, Measurable (c i)) →
      Measurable fun ω => MvPolynomial.eval (fun i => c i ω) f := fun c hc =>
    (MvPolynomial.continuous_eval f).measurable.comp (Measurable.of_eval hc)
  have hia : Integrable (fun ω => MvPolynomial.eval (fun i => a i ω) f) μ :=
    Integrable.of_bound (hm a ha).aestronglyMeasurable (C * (Ba * WR) ^ d)
      (hpt.mono fun ω h => h.1)
  have hib : Integrable (fun ω => MvPolynomial.eval (fun i => b i ω) f) μ :=
    Integrable.of_bound (hm b hb).aestronglyMeasurable (C * (Ba * WR) ^ d)
      (hpt.mono fun ω h => h.2.1)
  have hWS : Integrable (fun ω => W ω ^ d * S ω) μ := hWd.integrable_mul hSL
  have hCB : 0 ≤ C * Ba ^ d := mul_nonneg hC (pow_nonneg (zero_le_one.trans hBa) _)
  have h1 : |(∫ ω, MvPolynomial.eval (fun i => a i ω) f ∂μ) -
      ∫ ω, MvPolynomial.eval (fun i => b i ω) f ∂μ| ≤
      C * Ba ^ d * ∫ ω, W ω ^ d * S ω ∂μ := by
    rw [← integral_sub hia hib, ← integral_const_mul, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (hWS.const_mul _) (hpt.mono fun ω h => h.2.2)
  -- Cauchy–Schwarz
  have h2 : ∫ ω, W ω ^ d * S ω ∂μ ≤
      Real.sqrt (∫ ω, (W ω ^ d)^2 ∂μ) * Real.sqrt (∫ ω, (S ω)^2 ∂μ) := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
      (f := fun ω => W ω ^ d) (g := S)
      (ae_of_all _ fun ω => pow_nonneg (zero_le_one.trans (hW1 ω)) d) (ae_of_all _ hS0)
      (by simpa using hWd) (by simpa using hSL)
    simp only [Real.rpow_two] at h
    rwa [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  -- the moments of the second family
  have hbp : ∀ i, Integrable (fun ω => |b i ω| ^ (2*d+2)) μ := fun i => by
    refine Integrable.of_bound ((hb i).norm.pow_const _).aestronglyMeasurable (Rb ^ (2*d+2))
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbR i ω) _
  have h3 : ∫ ω, (W ω ^ d)^2 ∂μ ≤
      (Fintype.card σ + 1 : ℝ) ^ (2*d+1) * (1 + Fintype.card σ * M) := by
    have hpw : ∀ ω, (W ω ^ d)^2 ≤
        (Fintype.card σ + 1 : ℝ) ^ (2*d+1) * (1 + ∑ i, |b i ω| ^ (2*d+2)) := by
      intro ω
      have hle : (W ω ^ d)^2 ≤ W ω ^ (2*d+1+1) := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (hW1 ω) (by omega)
      refine hle.trans ?_
      have h := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Option σ)))
        (f := fun o => o.elim 1 fun i => |b i ω|)
        (fun o _ => by cases o <;> simp) (2*d+1)
      simpa [Fintype.sum_option, Fintype.card_option] using h
    have hint : Integrable (fun ω => (Fintype.card σ + 1 : ℝ) ^ (2*d+1) *
        (1 + ∑ i, |b i ω| ^ (2*d+2))) μ :=
      ((integrable_const 1).add (integrable_finsetSum _ fun i _ => hbp i)).const_mul _
    refine (integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) hint
      (ae_of_all _ hpw)).trans ?_
    rw [integral_const_mul, integral_add (integrable_const 1)
      (integrable_finsetSum _ fun i _ => hbp i), integral_finsetSum _ fun i _ => hbp i,
      integral_const, probReal_univ, one_smul]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
    refine (Finset.sum_le_card_nsmul _ _ M fun i _ => hmom i).trans_eq ?_
    rw [Finset.card_univ, nsmul_eq_mul]
  -- the mean square of the differences
  have hsq : ∀ i, Integrable (fun ω => (a i ω - b i ω)^2) μ := fun i => by
    refine Integrable.of_bound (((ha i).sub (hb i)).pow_const 2).aestronglyMeasurable
      ((Ba + Rb)^2) ?_
    filter_upwards [haB] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add (hω i) (hbR i ω))) 2
  have h4 : ∫ ω, (S ω)^2 ∂μ ≤ (Fintype.card σ : ℝ)^2 * Δ := by
    have hpw : ∀ ω, (S ω)^2 ≤ Fintype.card σ * ∑ i, (a i ω - b i ω)^2 := by
      intro ω
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset σ))
        (f := fun i => |a i ω - b i ω|)
      simpa [sq_abs] using h
    have hint : Integrable (fun ω => (Fintype.card σ : ℝ) * ∑ i, (a i ω - b i ω)^2) μ :=
      (integrable_finsetSum _ fun i _ => hsq i).const_mul _
    refine (integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) hint
      (ae_of_all _ hpw)).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hsq i, sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (Finset.sum_le_card_nsmul _ _ Δ fun i _ => hΔ i).trans_eq ?_
    rw [Finset.card_univ, nsmul_eq_mul]
  have h5 : Real.sqrt (∫ ω, (S ω)^2 ∂μ) ≤ Fintype.card σ * Real.sqrt Δ := by
    refine (Real.sqrt_le_sqrt h4).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  refine h1.trans ?_
  rw [mul_assoc (C * Ba ^ d)]
  exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul (Real.sqrt_le_sqrt h3) h5
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) hCB

end SigmaModel.CalTestsLimit
