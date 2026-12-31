module

public import SigmaModel.Proofs.Pred.HeatKernel.Equation
public import SigmaModel.Proofs.Pred.HeatKernel.Gaussian

/-!
# Shifted Fourier coefficients and lattice differences (P2:L2423)
-/

public section

namespace SigmaModel.CutHeat

open Bg FreeStep Complex MeasureTheory Set

@[expose] noncomputable def shifted (v u : Fin 2 → ℝ) : Fin 2 → ℂ :=
  fun i => (momentum u i : ℂ) + v i * I

@[expose] noncomputable def factor (z : Fin 2 → ℂ) (i : Fin 2) : ℂ :=
  Complex.exp (-I * z i) - 1

@[expose] noncomputable def diffFactors (ds : List (Fin 2)) (z : Fin 2 → ℂ) : ℂ :=
  (ds.map (factor z)).prod

private theorem continuous_shifted (v : Fin 2 → ℝ) : Continuous (shifted v) := by
  unfold shifted momentum
  fun_prop

private theorem continuous_wave (x : Lattice) :
    Continuous (fun z : Fin 2 → ℂ => latticeWave (-z) x) := by
  unfold latticeWave
  fun_prop

private theorem wave_mul_factor (z : Fin 2 → ℂ) (x : Lattice) (i : Fin 2) :
    latticeWave (-z) (x + unitStep i) - latticeWave (-z) x =
      factor z i * latticeWave (-z) x := by
  rw [ObsEdgeLift.wave_add, ObsEdgeLift.wave_step]
  simp only [Pi.neg_apply, factor, neg_mul, mul_neg]
  ring

/-- Finite forward differences of an integral multiply its Fourier integrand. -/
theorem integral_differences (ds : List (Fin 2)) (v : Fin 2 → ℝ)
    (f : (Fin 2 → ℝ) → ℂ) (hf : Continuous f) (x : Lattice) :
    latticeDiff ds (fun y =>
      (∫ u in unitMomentumCube, f u * latticeWave (-shifted v u) y).re) x =
      (∫ u in unitMomentumCube,
        f u * diffFactors ds (shifted v u) * latticeWave (-shifted v u) x).re := by
  induction ds generalizing f with
  | nil => simp [latticeDiff, diffFactors]
  | cons i ds ih =>
    have hInt (y : Lattice) :
        IntegrableOn (fun u => f u * latticeWave (-shifted v u) y) unitMomentumCube :=
      (hf.mul ((continuous_wave y).comp (continuous_shifted v))).continuousOn.integrableOn_compact
        isCompact_Icc
    have he : (fun y =>
        (∫ u in unitMomentumCube, f u * latticeWave (-shifted v u) (y + unitStep i)).re -
        (∫ u in unitMomentumCube, f u * latticeWave (-shifted v u) y).re) =
        (fun y => (∫ u in unitMomentumCube,
          (f u * factor (shifted v u) i) * latticeWave (-shifted v u) y).re) := by
      funext y
      rw [← Complex.sub_re, ← integral_sub (hInt _) (hInt _)]
      congr 1
      apply integral_congr_ae
      filter_upwards with u
      rw [← mul_sub, wave_mul_factor]
      ring
    have hcont : Continuous (fun u => f u * factor (shifted v u) i) := by
      have hc := continuous_shifted v
      unfold factor
      fun_prop
    simp only [latticeDiff, he]
    rw [ih _ hcont]
    simp only [diffFactors, List.map_cons, List.prod_cons, mul_assoc]

/-- Shift the original heat kernel before computing its finite differences. -/
theorem heat_shifted {a M : ℝ} (ha : 0 < a) (_hM : 0 ≤ M)
    {κ : Lattice → ℝ} (he : ∀ x, κ (-x) = κ x)
    (hs : Summable fun x => |κ x|) (hf : StripSymbol a M (waveSymbol κ))
    (t : ℝ) (v : Fin 2 → ℝ) (hv : ∀ i, |v i| < a)
    (ds : List (Fin 2)) (x : Lattice) :
    latticeDiff ds (heat κ t) x = (∫ u in unitMomentumCube,
      Complex.exp (-(t : ℂ) * waveSymbol κ (shifted v u)) *
        diffFactors ds (shifted v u) * latticeWave (-shifted v u) x).re := by
  let E (p : Fin 2 → ℂ) := Complex.exp (-(t : ℂ) * waveSymbol κ p)
  have hE : StripSymbol a (Real.exp (|t| * M)) E := by
    refine ⟨fun i p => by dsimp [E]; rw [hf.1 i p], ?_, ?_⟩
    · unfold E
      exact (hf.2.1.const_mul (-(t : ℂ))).cexp
    · intro p hp
      dsimp only [E]
      rw [norm_exp]
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ ‖-(t : ℂ) * waveSymbol κ p‖ := re_le_norm _
        _ = |t| * ‖waveSymbol κ p‖ := by rw [norm_mul, norm_neg, norm_real, Real.norm_eq_abs]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hf.2.2 p hp) (abs_nonneg _)
  have hh (y : Lattice) : heat κ t y = (∫ u in unitMomentumCube,
      E (shifted v u) * latticeWave (-shifted v u) y).re := by
    rw [heat_eq_coeff ha he hs hf]
    exact congrArg Complex.re (ContourShift.proof a _ ha (Real.exp_nonneg _) E hE y v hv).2
  have hc : Continuous (fun u => E (shifted v u)) := by
    refine hE.2.1.continuousOn.comp_continuous (continuous_shifted v) (fun u i => ?_)
    simpa [shifted, add_im, mul_im] using hv i
  rw [show heat κ t = _ from funext hh]
  exact integral_differences ds v _ hc x

theorem factor_bound (u v : Fin 2 → ℝ) {s : ℝ} (_hs : 0 ≤ s) (hs' : s ≤ 1)
    (hv : ∀ i, |v i| ≤ s) (i : Fin 2) :
    ‖factor (shifted v u) i‖ ≤ (Real.exp 1 + 2) * (2 * Real.pi * |u i| + s) := by
  let z := -I * shifted v u i
  have hz : ‖z‖ ≤ 2 * Real.pi * |u i| + s := by
    dsimp only [z, shifted]
    rw [norm_mul, norm_neg, norm_I, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, momentum, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    gcongr
    exact hv i
  have hre : z.re ≤ 1 := by
    have he : z.re = v i := by simp [z, shifted, mul_re, mul_im, add_re, add_im]
    rw [he]
    exact (le_abs_self _).trans ((hv i).trans hs')
  change ‖Complex.exp z - 1‖ ≤ _
  by_cases h : ‖z‖ ≤ 1
  · refine (Complex.norm_exp_sub_one_le h).trans ?_
    have hK : 2 ≤ Real.exp 1 + 2 := by linarith [Real.exp_pos 1]
    exact mul_le_mul hK hz (norm_nonneg _) (by positivity)
  · calc
      _ ≤ ‖Complex.exp z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ Real.exp 1 + 2 := by rw [norm_exp, norm_one]; linarith [Real.exp_le_exp.mpr hre]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [hz])

theorem shifted_wave_norm (u v : Fin 2 → ℝ) (x : Lattice) :
    ‖latticeWave (-shifted v u) x‖ = Real.exp (∑ i, v i * (x i : ℝ)) := by
  rw [latticeWave, norm_exp, mul_re]
  simp only [I_re, I_im, zero_mul, one_mul, zero_sub, im_sum, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [shifted, Pi.neg_apply, mul_im, add_im]

end SigmaModel.CutHeat
