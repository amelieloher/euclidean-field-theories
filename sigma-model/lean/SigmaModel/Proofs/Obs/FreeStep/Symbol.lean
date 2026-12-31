module

public import SigmaModel.Statements.Obs.Scalar
public import SigmaModel.Proofs.Bg.Kernels.Strip.KernelSymbol

/-!
# Kernel symbols for `FreeStep` (L802–L847, L6683–L6695)

The fine and coarse kernels have Fourier symbols on some strip. The initial strip may depend on
the kernel. The alias estimates will extend the coarse symbol to a uniform strip.
The real-axis calculation adapts `SigmaModel/Proofs/Obs/Alias/OneStepAlias.lean`
from the same sigma-model repository, with no separate licence.
-/

public section

namespace SigmaModel.FreeStep

/-- The complex momentum associated to a real momentum. -/
abbrev realMomentum (p : Fin 2 → ℝ) : Fin 2 → ℂ := fun i => (p i : ℂ)

/-- The wave symbol of a lattice kernel. -/
@[expose] noncomputable def waveSymbol (κ : Lattice → ℝ) (p : Fin 2 → ℂ) : ℂ :=
  ∑' x, (κ x : ℂ) * Bg.latticeWave p x

/-- The sum of coordinate lengths used for strip Fourier inversion. -/
@[expose] noncomputable def latticeSize (x : Lattice) : ℝ := ∑ i, |(x i : ℝ)|

theorem euclNorm_le_latticeSize (x : Lattice) : euclNorm x ≤ latticeSize x := by
  rw [euclNorm, Real.sqrt_le_iff]
  simp only [latticeSize, Fin.sum_univ_two]
  constructor
  · positivity
  · nlinarith [sq_abs (x 0 : ℝ), sq_abs (x 1 : ℝ),
      mul_nonneg (abs_nonneg (x 0 : ℝ)) (abs_nonneg (x 1 : ℝ))]

theorem latticeSize_le_twice_euclNorm (x : Lattice) : latticeSize x ≤ 2 * euclNorm x := by
  have hn := Real.sqrt_nonneg ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2)
  have hs := Real.sq_sqrt (show 0 ≤ (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 by positivity)
  simp only [latticeSize, Fin.sum_univ_two, euclNorm]
  have h₀ : |(x 0 : ℝ)| ≤ √((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) :=
    (sq_le_sq₀ (abs_nonneg _) hn).mp (by rw [sq_abs, hs]; linarith [sq_nonneg (x 1 : ℝ)])
  have h₁ : |(x 1 : ℝ)| ≤ √((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) :=
    (sq_le_sq₀ (abs_nonneg _) hn).mp (by rw [sq_abs, hs]; linarith [sq_nonneg (x 0 : ℝ)])
  linarith

theorem waveSymbol_of_sums {a B : ℝ} (ha : 0 < a) {κ : Lattice → ℝ}
    (hκ : ∀ S : Finset Lattice, ∑ x ∈ S, Real.exp (a * euclNorm x) * |κ x| ≤ B) :
    Bg.StripSymbol (a / 2) B (waveSymbol κ) ∧
      (∀ p ∈ Bg.momentumStrip (a / 2),
        Summable (fun x => ‖(κ x : ℂ) * Bg.latticeWave p x‖)) ∧
      Bg.planeCoeff (fun p => waveSymbol κ (realMomentum p)) = fun x => (κ x : ℂ) := by
  have hb (S : Finset Lattice) :
      ∑ x ∈ S, Real.exp (a / 2 * latticeSize x) * ‖(κ x : ℂ)‖ ≤ B := by
    refine (Finset.sum_le_sum fun x (_ : x ∈ S) => ?_).trans (hκ S)
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left (latticeSize_le_twice_euclNorm x) ha.le]
  have hn (x : Lattice) : 0 ≤ Real.exp (a / 2 * latticeSize x) * ‖(κ x : ℂ)‖ :=
    mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  exact Bg.KernelSymbol.proof (a / 2) B (half_pos ha) (fun x => (κ x : ℂ))
    (summable_of_sum_le hn hb) (Real.tsum_le_of_sum_le hn hb)

theorem wave_real_phase (p : Fin 2 → ℝ) (x : Lattice) :
    Bg.latticeWave (realMomentum p) x =
      Complex.exp (Complex.I * ((∑ i, p i * (x i : ℝ) : ℝ) : ℂ)) := by
  simp only [Bg.latticeWave, realMomentum]
  push_cast
  rfl

theorem wave_real_norm (p : Fin 2 → ℝ) (x : Lattice) :
    ‖Bg.latticeWave (realMomentum p) x‖ = 1 := by
  rw [wave_real_phase, Complex.norm_exp_I_mul_ofReal]

theorem wave_real_re (p : Fin 2 → ℝ) (x : Lattice) :
    (Bg.latticeWave (realMomentum p) x).re = Real.cos (∑ i, p i * (x i : ℝ)) := by
  rw [wave_real_phase, mul_comm, Complex.exp_ofReal_mul_I_re]

theorem wave_real_conj (p : Fin 2 → ℝ) (x : Lattice) :
    (starRingEnd ℂ) (Bg.latticeWave (realMomentum p) x) =
      Bg.latticeWave (-realMomentum p) x := by
  rw [wave_real_phase, ← Complex.exp_conj]
  simp only [Bg.latticeWave, realMomentum, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]
  push_cast
  rfl

theorem waveSymbol_real {κ : Lattice → ℝ} (heven : ∀ x, κ (-x) = κ x)
    (hs : Summable (fun x => |κ x|)) (p : Fin 2 → ℝ) :
    waveSymbol κ (realMomentum p) = (formSymbol κ p : ℂ) := by
  let f := fun x => (κ x : ℂ) * Bg.latticeWave (realMomentum p) x
  have hf : Summable f := by
    apply Summable.of_norm
    simpa only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, wave_real_norm, mul_one]
      using hs
  have hreal : (∑' x, f x).re = formSymbol κ p := by
    change Complex.reCLM (∑' x, f x) = _
    rw [Complex.reCLM.map_tsum hf]
    simp only [formSymbol, f, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, wave_real_re]
  have hconj : (starRingEnd ℂ) (∑' x, f x) = ∑' x, f x := by
    change Complex.conjCLE.toContinuousLinearMap (∑' x, f x) = _
    rw [Complex.conjCLE.toContinuousLinearMap.map_tsum hf]
    have hn := (Equiv.neg Lattice).tsum_eq f
    change (∑' x, f (-x)) = ∑' x, f x at hn
    have hw (x : Lattice) : (starRingEnd ℂ) (Bg.latticeWave (realMomentum p) x) =
        Bg.latticeWave (realMomentum p) (-x) := by
      rw [wave_real_conj]
      simp only [Bg.latticeWave, Pi.neg_apply, Int.cast_neg, neg_mul, mul_neg]
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
    simpa only [f, map_mul, Complex.conj_ofReal, hw, heven] using hn
  change (∑' x, f x) = _
  rw [← hreal]
  exact ((Complex.conj_eq_iff_re).mp hconj).symm

theorem quarterTurn_twice (x : Lattice) : quarterTurn (quarterTurn x) = -x := by
  funext i
  fin_cases i <;> simp [quarterTurn]

theorem even_of_turn {κ : Lattice → ℝ} (h : ∀ x, κ (quarterTurn x) = κ x) :
    ∀ x, κ (-x) = κ x := fun x => by rw [← quarterTurn_twice, h, h]

theorem summable_abs_of_decay {a B : ℝ} (ha : 0 ≤ a) {κ : Lattice → ℝ}
    (hκ : ∀ S : Finset Lattice, ∑ x ∈ S, Real.exp (a * euclNorm x) * |κ x| ≤ B) :
    Summable (fun x => |κ x|) :=
  summable_of_sum_le (fun x => abs_nonneg (κ x)) fun S =>
    (Finset.sum_le_sum fun x (_ : x ∈ S) =>
      le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
        (mul_nonneg ha (Real.sqrt_nonneg _)))).trans (hκ S)

theorem waveSymbol_eq_cos {κ : Lattice → ℝ} (heven : ∀ x, κ (-x) = κ x)
    (p : Fin 2 → ℂ) (hp : Summable (fun x => ‖(κ x : ℂ) * Bg.latticeWave p x‖)) :
    waveSymbol κ p = ∑' x, (κ x : ℂ) * Complex.cos (∑ i, p i * (x i : ℂ)) := by
  let f x := (κ x : ℂ) * Bg.latticeWave p x
  have hf : Summable f := hp.of_norm
  have hfn : Summable (fun x => f (-x)) := (Equiv.neg Lattice).summable_iff.mpr hf
  have he (x : Lattice) : (f x + f (-x)) / 2 =
      (κ x : ℂ) * Complex.cos (∑ i, p i * (x i : ℂ)) := by
    simp only [f, heven, Bg.latticeWave, Pi.neg_apply, Int.cast_neg, mul_neg,
      Finset.sum_neg_distrib, Complex.cos]
    rw [mul_comm Complex.I _, neg_mul]
    ring
  simp_rw [← he, tsum_div_const, hf.tsum_add hfn]
  change (∑' x, f x) = ((∑' x, f x) + ∑' x, f (-x)) / 2
  have hn : (∑' x, f (-x)) = ∑' x, f x := (Equiv.neg Lattice).tsum_eq f
  rw [hn]
  ring

end SigmaModel.FreeStep
