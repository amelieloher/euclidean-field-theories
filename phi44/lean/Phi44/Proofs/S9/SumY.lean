module

public import Phi44.Statements.Foundations.S9.SumOfLevelField
public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Phi44.Proofs.Foundations.Fnd.Fourier.Block
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The law of the sum of the level field

The constant Fourier mode of the observation chain gives the Gaussian noise
variance in paper lines 2707–2712.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix NNReal RealInnerProductSpace
open Finset

namespace Phi44.Proofs

private theorem sum_laplacian {N : ℕ} [NeZero N] (f : TorusField N) :
    ∑ x, (laplacian N *ᵥ f) x = 0 := by
  simp_rw [laplacian_mulVec_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  have hp := Equiv.sum_comp (Equiv.addRight (unitSite (N := N) k)) f
  have hm := Equiv.sum_comp (Equiv.subRight (unitSite (N := N) k)) f
  change (∑ x, f (x + unitSite k)) = ∑ x, f x at hp
  change (∑ x, f (x - unitSite k)) = ∑ x, f x at hm
  rw [sum_sub_distrib, sum_add_distrib, hp, hm, ← mul_sum]
  ring

private theorem sum_smoothing {N : ℕ} [NeZero N] (f : TorusField N) :
    ∑ x, (smoothing N *ᵥ f) x = ∑ x, f x := by
  simp only [smoothing, add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, sum_laplacian, mul_zero, add_zero]

private theorem smoothing_mulVec_one (N : ℕ) [NeZero N] :
    smoothing N *ᵥ (fun _ => 1) = fun _ => 1 := by
  ext x
  norm_num [smoothing, add_mulVec, smul_mulVec, laplacian_mulVec_apply]

private theorem block_column_sum (b N : ℕ) [NeZero b] [NeZero N] (hb : Odd b)
    (x : TorusSite (b * N)) : ∑ y, blockAvg b N y x = ((b : ℝ) ^ 3)⁻¹ := by
  classical
  -- At zero coarse momentum, only the zero alias survives.
  have h := blockAverageAdjointPlaneWave b N hb (0 : TorusSite N) x
  have hphase (y : TorusSite N) : wavePhase 0 y = 0 := by
    simp [wavePhase, ZMod.val_zero]
  have hzero : torusMomentum (0 : TorusSite N) = 0 := by
    ext i
    simp [torusMomentum, ZMod.val_zero]
  have halias (k : Fin 4 → Fin b) (hk : k ≠ 0) : aliasF b 0 k = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by simpa [funext_iff] using hk
    have hkpos : (0 : ℝ) < (k i : ℕ) := by
      exact_mod_cast Nat.pos_of_ne_zero (fun he => hi (Fin.ext (by simpa using he)))
    have hklt : ((k i : ℕ) : ℝ) < b := by exact_mod_cast (k i).isLt
    have hbpos : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
    have ha : aliasMomentum b 0 k i / 2 = ((k i : ℕ) : ℝ) * Real.pi / b := by
      simp only [aliasMomentum, Pi.zero_apply, zero_add]
      ring
    have hp : 0 < aliasMomentum b 0 k i / 2 := by rw [ha]; positivity
    have hlt : aliasMomentum b 0 k i / 2 < Real.pi := by
      rw [ha, div_lt_iff₀ hbpos]
      simpa only [mul_comm] using mul_lt_mul_of_pos_right hklt Real.pi_pos
    have hs : Real.sin (aliasMomentum b 0 k i / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hp hlt).ne'
    have harg : (b : ℝ) * aliasMomentum b 0 k i / 2 = (k i : ℕ) * Real.pi := by
      rw [show (b : ℝ) * aliasMomentum b 0 k i / 2 =
        b * (aliasMomentum b 0 k i / 2) by ring, ha]
      field_simp
    unfold aliasF
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [aliasFactor, hs, harg, Real.sin_nat_mul_pi]
  have hz : aliasF b 0 (0 : Fin 4 → Fin b) = 1 := by
    simp [aliasF, aliasFactor, aliasMomentum]
  simp only [hphase, hzero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h
  rw [sum_eq_single (0 : Fin 4 → Fin b)
    (fun k _ hk => by simp [halias k hk]) (fun hn => (hn (mem_univ _)).elim)] at h
  exact Complex.ofReal_injective (by simpa [hz, ← Complex.ofReal_sum] using h)

private theorem sum_block {b N : ℕ} [NeZero b] [NeZero N] (hb : Odd b)
    (f : TorusField (b * N)) :
    ∑ x, (blockAvg b N *ᵥ f) x = ((b : ℝ) ^ 3)⁻¹ * ∑ y, f y := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_comm]
  simp_rw [← sum_mul, block_column_sum b N hb, ← mul_sum]

private theorem sum_measurable {ι : Type*} [Fintype ι] :
    Measurable (fun f : ι → ℝ => ∑ i, f i) := by fun_prop

private theorem map_multivariate_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).map (fun f : EuclideanSpace ℝ ι => ∑ i, f i) =
      gaussianReal 0 (Real.toNNReal ((fun _ => 1) ⬝ᵥ S *ᵥ (fun _ => 1))) := by
  let e : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ => 1)
  let L : StrongDual ℝ (EuclideanSpace ℝ ι) := innerSL ℝ e
  have hL : (fun f : EuclideanSpace ℝ ι => ∑ i, f i) = L := by
    funext f
    simp [L, e, PiLp.inner_apply]
  rw [hL, IsGaussian.map_eq_gaussianReal, L.integral_comp_id_comm IsGaussian.integrable_id,
    integral_id_multivariateGaussian, map_zero]
  change gaussianReal 0 (Var[fun f => ⟪e, f⟫; multivariateGaussian 0 S]).toNNReal = _
  rw [← covarianceBilin_self IsGaussian.memLp_two_id, covarianceBilin_multivariateGaussian hS]

private theorem torus_card_real (N : ℕ) [NeZero N] :
    (Fintype.card (TorusSite N) : ℝ) = (N : ℝ) ^ 4 := by
  simp [TorusSite, ZMod.card]

private theorem map_noise_sum (N : ℕ) [NeZero N] :
    (noiseLaw N).map (fun f => ∑ i, f i) =
      gaussianReal 0 (Real.toNNReal ((N : ℝ) ^ 4 * (1 / 64))) := by
  unfold noiseLaw
  rw [Measure.map_map sum_measurable (by fun_prop)]
  change (multivariateGaussian 0 _).map (fun f : EuclideanSpace ℝ (TorusSite N) => ∑ i, f i) = _
  rw [map_multivariate_sum _ ((referenceMatricesPosDef N).1.posSemidef.smul (by positivity))]
  simp [smul_mulVec, smoothing_mulVec_one, dotProduct, div_eq_mul_inv]

private theorem map_std_sum (N : ℕ) [NeZero N] :
    (stdGaussianField (TorusSite N)).map (fun f => ∑ i, f i) =
      gaussianReal 0 (Real.toNNReal ((N : ℝ) ^ 4)) := by
  classical
  have h := map_multivariate_sum (1 : Matrix (TorusSite N) (TorusSite N) ℝ) Matrix.PosSemidef.one
  rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)] at h
  simpa [stdGaussianField, Function.comp_def, one_mulVec, dotProduct, torus_card_real] using h

private theorem map_prod_sum {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    {f : α → ℝ} {g : β → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (μ.prod ν).map (fun p => f p.1 + g p.2) = μ.map f ∗ ν.map g := by
  rw [Measure.conv, Measure.map_prod_map μ ν hf hg, Measure.map_map (by fun_prop) (hf.prodMap hg)]
  rfl

private theorem measurable_mulVec {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) :
    Measurable (fun f => A *ᵥ f) := by
  change Measurable (fun (f : κ → ℝ) (i : ι) => ∑ j, A i j * f j)
  fun_prop

private theorem map_step_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (μ : Measure (κ → ℝ)) (ν : Measure (ι → ℝ)) [SFinite μ] [SFinite ν]
    (A : Matrix ι κ ℝ) (c : ℝ) (hA : ∀ f, ∑ i, (A *ᵥ f) i = c * ∑ j, f j) :
    ((μ.prod ν).map (fun p => A *ᵥ p.1 + p.2)).map (fun f => ∑ i, f i) =
      (μ.map fun f => c * ∑ j, f j) ∗ (ν.map fun f => ∑ i, f i) := by
  have hm := measurable_mulVec A
  rw [Measure.map_map sum_measurable (by fun_prop), ← map_prod_sum μ ν (by fun_prop) sum_measurable]
  congr 1
  funext p
  simp only [Function.comp_apply, Pi.add_apply, sum_add_distrib, hA]

private theorem tau_succ (b m : ℕ) :
    tau b (m + 1) = (b : ℝ)⁻¹ ^ 2 * tau b m + 1 := by
  unfold tau
  rw [Finset.sum_range_succ']
  rw [pow_zero, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ, inv_pow]
  ring

/-- Summing the observation chain gives a scaled spin sum plus independent Gaussian noise. -/
public theorem sumOfLevelField_of (h1 : Phi44.LevelLawChain.Stmt) (h2 : Phi44.FlowDomain.Stmt) :
    Phi44.SumOfLevelField.Stmt := by
  intro b Q M _ _ hb mass g hg n hn
  obtain ⟨hspin, _, hlevel, hdom⟩ := h2 b Q M mass g hg
  obtain ⟨_, _, _, hfirst, hstep⟩ := h1 b Q M mass g hg
  refine ⟨fun m hm => hdom m (hm.trans hn), hlevel n hn, hspin, ?_⟩
  let L := levelSide Q b M 0
  let μ := spinLaw b Q M mass g
  let a (m : ℕ) : ℝ := ((b : ℝ) ^ m)⁻¹ ^ 3
  let v (m : ℕ) : ℝ :=
    (levelSide Q b M m : ℝ) ^ 4 * (tau b m + ((b : ℝ) ^ m)⁻¹ ^ 2 / 64)
  let c : ℝ := ((b : ℝ) ^ 3)⁻¹
  have hv (m : ℕ) : 0 ≤ v m := by
    have ht : 0 ≤ tau b m := Finset.sum_nonneg fun _ _ => by positivity
    dsimp [v]
    positivity
  have ha (m : ℕ) : c * a m = a (m + 1) := by
    simp only [c, a, pow_succ (b : ℝ) m, mul_inv, mul_pow, inv_pow]
    ring
  have hvstep (m : ℕ) (hm : m + 1 ≤ M) :
      c ^ 2 * v m + (levelSide Q b M (m + 1) : ℝ) ^ 4 = v (m + 1) := by
    have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne b
    simp only [v, c, tau_succ, levelSide_succ Q b M m hm, Nat.cast_mul,
      pow_succ (b : ℝ) m, mul_inv]
    field_simp
    ring
  let : IsProbabilityMeasure μ := hspin.isProbabilityMeasure
  change (levelLaw b Q M mass g n).map (fun ψ => ∑ x, ψ x) =
    (μ.map fun φ => a n * ∑ x, φ x) ∗ gaussianReal 0 (v n).toNNReal
  induction n with
  | zero =>
    rw [hfirst, firstObservationLaw_levelSide b Q M mass g hspin]
    change ((μ.prod (noiseLaw L)).map (fun p => smoothing L *ᵥ p.1 + p.2)).map _ = _
    let : IsProbabilityMeasure (noiseLaw L) := by
      unfold noiseLaw
      exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
    rw [map_step_sum μ (noiseLaw L) (smoothing L) 1
      (fun f => by rw [sum_smoothing, one_mul]), map_noise_sum]
    simp [a, v, tau, L]
  | succ m ih =>
    have hm : m ≤ M := by omega
    let N := levelSide Q b M (m + 1)
    let μm := levelLaw b Q M mass g m
    let e := (siteCast (levelSide_succ Q b M m hn)).symm
    let tr : TorusField (levelSide Q b M m) → TorusField (b * N) := fun ψ => ψ ∘ e
    have htr : Measurable tr := by
      exact Measurable.of_eval fun i => measurable_pi_apply (e i)
    let : IsProbabilityMeasure μm := (hlevel m hm).isProbabilityMeasure
    let : IsProbabilityMeasure (μm.map tr) := (Measure.isProbabilityMeasure_map_iff htr.aemeasurable).2 inferInstance
    let : IsProbabilityMeasure (stdGaussianField (TorusSite N)) := by
      unfold stdGaussianField
      infer_instance
    rw [hstep m hn]
    change (((μm.map tr).prod (stdGaussianField (TorusSite N))).map
      (fun p => blockAvg b N *ᵥ p.1 + p.2)).map _ = _
    rw [map_step_sum _ _ (blockAvg b N) c (sum_block hb), map_std_sum,
      Measure.map_map (by fun_prop) htr]
    have hsum : (fun f : TorusField (b * N) => c * ∑ j, f j) ∘ tr =
        (fun s : ℝ => c * s) ∘ (fun f : TorusField (levelSide Q b M m) => ∑ j, f j) := by
      funext f
      exact congrArg (c * ·) (Equiv.sum_comp e f)
    let : IsProbabilityMeasure (μ.map fun φ => a m * ∑ x, φ x) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
    rw [hsum, ← Measure.map_map (by fun_prop) sum_measurable, ih hm]
    let C : ℝ →L[ℝ] ℝ := c • ContinuousLinearMap.id ℝ ℝ
    change (((μ.map fun φ => a m * ∑ x, φ x) ∗ gaussianReal 0 (v m).toNNReal).map C) ∗ _ = _
    rw [Measure.map_conv_continuousLinearMap, Measure.map_map C.continuous.measurable (by fun_prop),
      Measure.conv_assoc]
    have hC : (C : ℝ → ℝ) = (c * ·) := rfl
    simp only [hC, Function.comp_def, ← mul_assoc, ha, gaussianReal_map_const_mul,
      mul_zero, gaussianReal_conv_gaussianReal, zero_add]
    congr 2
    apply NNReal.eq
    simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk,
      Real.coe_toNNReal _ (hv m), Real.coe_toNNReal _ (hv (m + 1)),
      Real.coe_toNNReal _ (pow_nonneg (Nat.cast_nonneg N) 4)] using hvstep m hn

end Phi44.Proofs
