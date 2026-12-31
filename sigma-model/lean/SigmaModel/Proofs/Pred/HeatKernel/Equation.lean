module

public import SigmaModel.Proofs.Pred.HeatKernel.Symbol
public import SigmaModel.Proofs.Obs.EdgeLift.Forms
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Fourier heat kernel and its evolution equation (P2:L2423)

The definition uses normalized Lebesgue measure on the momentum cube.
The real part is taken using the symmetry of the lattice kernel.
-/

public section

namespace SigmaModel.CutHeat

open Bg FreeStep MeasureTheory Set Filter Complex
open scoped Topology

@[expose] noncomputable def momentum (u : Fin 2 → ℝ) : Fin 2 → ℝ := fun i => 2 * Real.pi * u i

@[expose] noncomputable def phase (q : Fin 2 → ℝ) (x : Lattice) : ℝ := ∑ i, q i * (x i : ℝ)

@[expose] noncomputable def heat (κ : Lattice → ℝ) (t : ℝ) (x : Lattice) : ℝ :=
  ∫ u in unitMomentumCube,
    Real.exp (-t * formSymbol κ (momentum u)) * Real.cos (phase (momentum u) x)

theorem formSymbol_continuous {a M : ℝ} (ha : 0 < a) {κ : Lattice → ℝ}
    (he : ∀ x, κ (-x) = κ x) (hs : Summable fun x => |κ x|)
    (hf : StripSymbol a M (waveSymbol κ)) : Continuous (formSymbol κ) := by
  have hc : Continuous (fun p : Fin 2 → ℝ => waveSymbol κ (realMomentum p)) :=
    hf.2.1.continuousOn.comp_continuous (by fun_prop) (fun p i => by simpa using ha)
  have h := continuous_re.comp hc
  simpa only [Function.comp_def, waveSymbol_real he hs, ofReal_re] using h

theorem formSymbol_bound {a M : ℝ} (ha : 0 < a) {κ : Lattice → ℝ}
    (he : ∀ x, κ (-x) = κ x) (hs : Summable fun x => |κ x|)
    (hf : StripSymbol a M (waveSymbol κ)) (q : Fin 2 → ℝ) :
    |formSymbol κ q| ≤ M := by
  have h := hf.2.2 (realMomentum q) (fun i => by simpa using ha)
  simpa only [waveSymbol_real he hs, norm_real, Real.norm_eq_abs] using h

theorem heat_eq_coeff {a M : ℝ} (ha : 0 < a) {κ : Lattice → ℝ}
    (he : ∀ x, κ (-x) = κ x) (hs : Summable fun x => |κ x|)
    (hf : StripSymbol a M (waveSymbol κ)) (t : ℝ) (x : Lattice) :
    heat κ t x = (planeCoeff
      (fun q => Complex.exp (-(t : ℂ) * waveSymbol κ (realMomentum q))) x).re := by
  have hc := formSymbol_continuous ha he hs hf
  unfold planeCoeff heat
  let F (u : Fin 2 → ℝ) : ℂ := Complex.exp (-(t : ℂ) *
    waveSymbol κ (realMomentum (momentum u))) * latticeWave (-realMomentum (momentum u)) x
  have hF : Continuous F := by
    simp only [F, waveSymbol_real he hs]
    unfold momentum realMomentum latticeWave
    fun_prop
  change _ = Complex.reCLM (∫ u in unitMomentumCube, F u)
  have hi : IntegrableOn F unitMomentumCube := hF.continuousOn.integrableOn_compact isCompact_Icc
  rw [← Complex.reCLM.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with u
  simp only [F, waveSymbol_real he hs, ← ofReal_mul, ← ofReal_neg, ← ofReal_exp,
    Complex.reCLM_apply, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  rw [show -realMomentum (momentum u) = realMomentum (-momentum u) by
    ext i; simp [realMomentum], wave_real_re]
  simp only [phase, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Real.cos_neg]

theorem heat_even (κ : Lattice → ℝ) (t : ℝ) (x : Lattice) :
    heat κ t (-x) = heat κ t x := by
  have hp (q : Fin 2 → ℝ) : phase q (-x) = -phase q x := by
    simp only [phase, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
  simp only [heat, hp, Real.cos_neg]

private theorem delta_coeff (x : Lattice) :
    planeCoeff (fun _ => 1) x = if x = 0 then 1 else 0 := by
  let K : Lattice → ℂ := fun y => if y = 0 then 1 else 0
  have hK (y : Lattice) : Real.exp (∑ i, |(y i : ℝ)|) * ‖K y‖ =
      if y = 0 then 1 else 0 := by
    by_cases hy : y = 0 <;> simp [K, hy]
  have hs : Summable (fun y => Real.exp (1 * ∑ i, |(y i : ℝ)|) * ‖K y‖) := by
    simp only [one_mul, hK]
    exact summable_of_ne_finset_zero (s := {0}) fun y hy => by simpa using hy
  have hb : (∑' y, Real.exp (1 * ∑ i, |(y i : ℝ)|) * ‖K y‖) ≤ 1 := by
    simp only [one_mul, hK, tsum_ite_eq, le_refl]
  have hh := (KernelSymbol.proof 1 1 zero_lt_one K hs hb).2.2
  have he (q : Fin 2 → ℝ) : (∑' y, K y * latticeWave (realMomentum q) y) = 1 := by
    simp only [K, ite_mul, one_mul, zero_mul, tsum_ite_eq, ObsEdgeLift.wave_at_zero]
  simpa only [he, K] using congrFun hh x

theorem heat_zero {a M : ℝ} (ha : 0 < a) {κ : Lattice → ℝ}
    (he : ∀ x, κ (-x) = κ x) (hs : Summable fun x => |κ x|)
    (hf : StripSymbol a M (waveSymbol κ)) (x : Lattice) :
    heat κ 0 x = if x = 0 then 1 else 0 := by
  rw [heat_eq_coeff ha he hs hf]
  simp only [ofReal_zero, neg_zero, zero_mul, exp_zero, delta_coeff]
  split_ifs <;> simp

private theorem convolution_integrand {κ : Lattice → ℝ}
    (he : ∀ x, κ (-x) = κ x) (hs : Summable fun x => |κ x|)
    (q : Fin 2 → ℝ) (x : Lattice) :
    (∑' y, κ y * Real.cos (phase q (x - y))) =
      formSymbol κ q * Real.cos (phase q x) := by
  let F (y : Lattice) := (κ y : ℂ) * latticeWave (-realMomentum q) (x - y)
  have hF (y : Lattice) : ‖F y‖ = |κ y| := by
    dsimp only [F]
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    rw [show -realMomentum q = realMomentum (-q) by ext i; simp [realMomentum],
      wave_real_norm, mul_one]
  have hsum : Summable F := Summable.of_norm (by simpa only [hF] using hs)
  have hre (y : Lattice) : (F y).re = κ y * Real.cos (phase q (x - y)) := by
    simp only [F, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rw [show -realMomentum q = realMomentum (-q) by ext i; simp [realMomentum], wave_real_re]
    simp only [phase, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Real.cos_neg]
  simp_rw [← hre, ← Complex.reCLM_apply]
  rw [← Complex.reCLM.map_tsum hsum]
  have hprod (y : Lattice) : F y =
      ((κ y : ℂ) * latticeWave (realMomentum q) y) * latticeWave (-realMomentum q) x := by
    dsimp [F]
    rw [sub_eq_add_neg x y, ObsEdgeLift.wave_add,
      ObsEdgeLift.wave_neg (realMomentum q) (-y), neg_neg]
    ring
  simp_rw [hprod, tsum_mul_right]
  change Complex.reCLM (waveSymbol κ (realMomentum q) * _) = _
  rw [waveSymbol_real he hs]
  simp only [Complex.reCLM_apply, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  rw [show -realMomentum q = realMomentum (-q) by ext i; simp [realMomentum], wave_real_re]
  simp only [phase, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Real.cos_neg]

private theorem heat_derivative_integral {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    {κ : Lattice → ℝ} (he : ∀ x, κ (-x) = κ x)
    (hs : Summable fun x => |κ x|) (hf : StripSymbol a M (waveSymbol κ))
    (t : ℝ) (x : Lattice) :
    HasDerivAt (fun v => heat κ v x)
      (∫ u in unitMomentumCube, -formSymbol κ (momentum u) *
        (Real.exp (-t * formSymbol κ (momentum u)) * Real.cos (phase (momentum u) x))) t := by
  let k (u : Fin 2 → ℝ) := formSymbol κ (momentum u)
  let A (u : Fin 2 → ℝ) := Real.cos (phase (momentum u) x)
  let F (v : ℝ) (u : Fin 2 → ℝ) := Real.exp (-v * k u) * A u
  let D (v : ℝ) (u : Fin 2 → ℝ) := -k u * F v u
  let μ := volume.restrict unitMomentumCube
  have hk : Continuous k := (formSymbol_continuous ha he hs hf).comp (by unfold momentum; fun_prop)
  have hA : Continuous A := by unfold A phase momentum; fun_prop
  have hF (v : ℝ) : Continuous (F v) := by unfold F; fun_prop
  have hD (v : ℝ) : Continuous (D v) := by unfold D; fun_prop
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (isCompact_Icc.measure_lt_top.ne : volume unitMomentumCube ≠ ⊤)
  have hb (u : Fin 2 → ℝ) : |k u| ≤ M := formSymbol_bound ha he hs hf _
  have hder (v : ℝ) (u : Fin 2 → ℝ) : HasDerivAt (fun z => F z u) (D v u) v := by
    have hd := ((hasDerivAt_id v).neg.mul_const (k u)).exp.mul_const (A u)
    convert hd using 1
    · simp [F]
    · simp [D, F]; ring
  have hdom (u : Fin 2 → ℝ) (v : ℝ) (hv : v ∈ Metric.ball t 1) :
      ‖D v u‖ ≤ M * Real.exp ((|t| + 1) * M) := by
    have hv' : |v| ≤ |t| + 1 := by
      have hh : |v - t| < 1 := by simpa [Real.dist_eq] using hv
      calc
        |v| = |(v - t) + t| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
    dsimp only [D, F]
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    have hExp : Real.exp (-v * k u) ≤ Real.exp ((|t| + 1) * M) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ |-v * k u| := le_abs_self _
        _ = |v| * |k u| := by rw [abs_mul, abs_neg]
        _ ≤ _ := mul_le_mul hv' (hb u) (abs_nonneg _) (by positivity)
    refine (mul_le_mul (hb u) (mul_le_mul hExp (Real.abs_cos_le_one _) (abs_nonneg _)
      (Real.exp_nonneg _)) (by positivity) hM).trans_eq ?_
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := D) (Metric.ball_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun v => (hF v).aestronglyMeasurable)
    ((hF t).continuousOn.integrableOn_compact isCompact_Icc)
    (hD t).aestronglyMeasurable
    (ae_of_all _ hdom) (integrable_const _) (ae_of_all _ fun u v _ => hder v u)).2

private theorem heat_convolution {a M : ℝ} (ha : 0 < a) {κ : Lattice → ℝ}
    (he : ∀ x, κ (-x) = κ x) (hs : Summable fun x => |κ x|)
    (hf : StripSymbol a M (waveSymbol κ)) (t : ℝ) (x : Lattice) :
    (∑' y, κ y * heat κ t (x - y)) =
      ∫ u in unitMomentumCube, formSymbol κ (momentum u) *
        (Real.exp (-t * formSymbol κ (momentum u)) * Real.cos (phase (momentum u) x)) := by
  let F (y : Lattice) (u : Fin 2 → ℝ) := κ y *
    (Real.exp (-t * formSymbol κ (momentum u)) * Real.cos (phase (momentum u) (x-y)))
  let μ := volume.restrict unitMomentumCube
  have hk : Continuous (fun u => formSymbol κ (momentum u)) :=
    (formSymbol_continuous ha he hs hf).comp (by unfold momentum; fun_prop)
  have hF (y : Lattice) : Integrable (F y) μ := by
    have hc : Continuous (F y) := by
      change Continuous (fun u => κ y * (Real.exp (-t * formSymbol κ (momentum u)) *
        Real.cos (phase (momentum u) (x-y))))
      have hphase : Continuous (fun u => phase (momentum u) (x-y)) := by
        unfold phase momentum
        fun_prop
      fun_prop
    exact hc.continuousOn.integrableOn_compact isCompact_Icc
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (isCompact_Icc.measure_lt_top.ne : volume unitMomentumCube ≠ ⊤)
  have hvol : μ.real univ = 1 := by
    rw [measureReal_def, Measure.restrict_apply_univ, unitMomentumCube, Real.volume_Icc_pi]
    norm_num
  have hb (y : Lattice) (u : Fin 2 → ℝ) :
      ‖F y u‖ ≤ |κ y| * Real.exp (|t| * M) := by
    have ht : -t * formSymbol κ (momentum u) ≤ |t| * M := by
      calc
        _ ≤ |-t * formSymbol κ (momentum u)| := le_abs_self _
        _ = |t| * |formSymbol κ (momentum u)| := by rw [abs_mul, abs_neg]
        _ ≤ _ := mul_le_mul_of_nonneg_left (formSymbol_bound ha he hs hf _) (abs_nonneg _)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    gcongr
    exact (mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)).trans
      (Real.exp_le_exp.mpr ht)
  have hsum : Summable (fun y => ∫ u, ‖F y u‖ ∂μ) := by
    refine (hs.mul_right (Real.exp (|t| * M))).of_nonneg_of_le
      (fun y => integral_nonneg fun _ => norm_nonneg _) fun y => ?_
    have h := integral_mono (hF y).norm (integrable_const _) (hb y)
    simpa [integral_const, hvol] using h
  simp only [heat, ← integral_const_mul]
  change (∑' y, ∫ u, F y u ∂μ) = _
  rw [integral_tsum_of_summable_integral_norm hF hsum]
  apply integral_congr_ae
  filter_upwards with u
  have heq (y : Lattice) : F y u = Real.exp (-t * formSymbol κ (momentum u)) *
      (κ y * Real.cos (phase (momentum u) (x - y))) := by
    dsimp [F]
    ring
  simp_rw [heq, tsum_mul_left, convolution_integrand he hs]
  ring

theorem heat_deriv {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    {κ : Lattice → ℝ} (he : ∀ x, κ (-x) = κ x)
    (hs : Summable fun x => |κ x|) (hf : StripSymbol a M (waveSymbol κ))
    (t : ℝ) (x : Lattice) :
    HasDerivWithinAt (fun v => heat κ v x)
      (-∑' y, κ y * heat κ t (x - y)) (Ici 0) t := by
  have h := heat_derivative_integral ha hM he hs hf t x
  rw [heat_convolution ha he hs hf, ← integral_neg]
  convert h.hasDerivWithinAt using 1
  simp only [neg_mul]

end SigmaModel.CutHeat

