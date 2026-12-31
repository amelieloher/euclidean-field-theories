module

public import SigmaModel.Statements.Range.Bonds
public import SigmaModel.Proofs.Range.BondDrift.Quadratic
public import SigmaModel.Proofs.FieldLimit.DriftPatch.Generator

/-! # RelaxBondGenerator, P2:L6405–6419.
The quadratic generator in the microscopic time units, followed by centring.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.BondDrift

open Bg FieldDriftPatchAux

noncomputable section

variable {R n : ℕ} [NeZero R]

local notation "State" => Config (Site R R) n
local notation "Ambient" => Site R R → Amb n

/-- Linear ambient extension of the spin array. -/
@[expose] def bondLinear (β : ℝ) (f : Site R R → ℝ) : Ambient →L[ℝ] Amb n :=
  √β • ∑ x, f x • ContinuousLinearMap.proj x

theorem bondLinear_apply (β : ℝ) (f : Site R R → ℝ) (v : Ambient) :
    bondLinear (n := n) β f v = √β • ∑ x, f x • v x := by
  simp [bondLinear]

private theorem linear_site (β : ℝ) (f : Site R R → ℝ)
    (x : Site R R) (A : Amb n →L[ℝ] Amb n) (v : Ambient) :
    bondLinear β f (siteGenerator x A v) = (√β * f x) • A (v x) := by
  rw [bondLinear_apply]
  simp [siteGenerator, Pi.single_apply, smul_smul]

private theorem plane_norm_sum (q : Sph n) :
    (∑ a : RotPlane n, ‖planeGenerator a q‖ ^ 2) = (n : ℝ) - 1 := by
  calc
    _ = -(∑ a : RotPlane n, ⟪(q : Amb n), planeGenerator a (planeGenerator a q)⟫_ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← real_inner_self_eq_norm_sq, Harmonics.plane_skew]
    _ = _ := by
      rw [← inner_sum, Harmonics.sum_plane_squares, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
      ring

private theorem energy_sum (β : ℝ) (hβ : 0 ≤ β) (f : Site R R → ℝ) (q : State) :
    (∑ x, ∑ a : RotPlane n,
      ‖bondLinear β f (siteGenerator x (planeGenerator a) (ambient q))‖ ^ 2) =
      β * ((n : ℝ) - 1) * ∑ x, f x ^ 2 := by
  simp_rw [linear_site, norm_smul, mul_pow, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs,
    Real.sq_sqrt hβ, ← Finset.mul_sum]
  simp only [ambient, plane_norm_sum]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Unscaled positive lattice Laplacian of a spin field. -/
@[expose] def bondDelta (v : Ambient) (x : Site R R) : Amb n :=
  ∑ i : Fin 2, (v x - v (x + step R R i) + (v x - v (x - step R R i)))

private theorem score_eq (β : ℝ) (x : Site R R) (a : RotPlane n) (q : State) :
    rotDeriv x (planeGenerator a) (torusPotential β R n) (ambient q) =
      β * ⟪bondDelta (ambient q) x, planeGenerator a (q x)⟫_ℝ := by
  rw [torusPotential_score, bondDelta, sum_inner, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [inner_add_left]; rfl

private theorem drift_sum (β : ℝ) (f : Site R R → ℝ) (q : State) :
    (∑ x, ∑ a : RotPlane n,
      (bondLinear β f (siteGenerator x (planeGenerator a)
        (siteGenerator x (planeGenerator a) (ambient q))) -
      rotDeriv x (planeGenerator a) (torusPotential β R n) (ambient q) •
        bondLinear β f (siteGenerator x (planeGenerator a) (ambient q)))) =
      -(√β • ∑ x, f x • (((n : ℝ) - 1) • (q x : Amb n) +
        β • spinProj (q x) (bondDelta (ambient q) x))) := by
  rw [← neg_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [linear_site, score_eq]
  simp only [siteGenerator, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.single_apply,
    Pi.single_eq_same, ambient, Finset.sum_sub_distrib]
  rw [← Finset.smul_sum, Harmonics.sum_plane_squares]
  have he (a : RotPlane n) :
      (β * ⟪bondDelta (ambient q) x, planeGenerator a (q x)⟫_ℝ) •
        ((√β * f x) • planeGenerator a (q x)) =
      (√β * f x * β) •
        (⟪planeGenerator a (q x), bondDelta (ambient q) x⟫_ℝ •
          planeGenerator a (q x)) := by
    rw [smul_smul, smul_smul, real_inner_comm (bondDelta (ambient q) x)]
    congr 1
    ring
  simp_rw [he, ← Finset.smul_sum]
  rw [(SphereCalculus.proof.{0} n (q x)).1]
  module

/-- The radial correction to the scaled linear spin generator. -/
@[expose] def bondCorrection (β : ℝ) (q : State) (x : Site R R) : Amb n :=
  (((n : ℝ) - 1) / β -
    (∑ i : Fin 2, (‖(q x : Amb n) - (q (x + step R R i) : Amb n)‖ ^ 2 +
      ‖(q x : Amb n) - (q (x - step R R i) : Amb n)‖ ^ 2)) / 2) • (q x : Amb n)

omit [NeZero R] in
private theorem delta_proj (β : ℝ) (hβ : β ≠ 0) (q : State) (x : Site R R) :
    ((n : ℝ) - 1) • (q x : Amb n) + β • spinProj (q x) (bondDelta (ambient q) x) =
      β • (bondDelta (ambient q) x + bondCorrection β q x) := by
  have hi (y : Site R R) :
      ⟪(q x : Amb n), (q x : Amb n) - (q y : Amb n)⟫_ℝ =
        ‖(q x : Amb n) - (q y : Amb n)‖ ^ 2 / 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real,
      norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
    ring
  have he : ⟪(q x : Amb n), bondDelta (ambient q) x⟫_ℝ =
      (∑ i : Fin 2, (‖(q x : Amb n) - (q (x + step R R i) : Amb n)‖ ^ 2 +
        ‖(q x : Amb n) - (q (x - step R R i) : Amb n)‖ ^ 2)) / 2 := by
    simp only [bondDelta, inner_sum, inner_add_right, ambient, hi, add_div,
      Finset.sum_div]
  rw [spinProj, he, bondCorrection]
  simp only [smul_add, smul_sub, smul_smul]
  have h : β * (((n : ℝ) - 1) / β -
      (∑ i : Fin 2, (‖(q x : Amb n) - (q (x + step R R i) : Amb n)‖ ^ 2 +
        ‖(q x : Amb n) - (q (x - step R R i) : Amb n)‖ ^ 2)) / 2) =
      (n : ℝ) - 1 - β *
      ((∑ i : Fin 2, (‖(q x : Amb n) - (q (x + step R R i) : Amb n)‖ ^ 2 +
        ‖(q x : Amb n) - (q (x - step R R i) : Amb n)‖ ^ 2)) / 2) := by
    field_simp
  rw [h]
  module

/-- The symmetric lattice Laplacian can act on either factor of the sum. -/
theorem delta_pair (f : Site R R → ℝ) (v : Ambient) :
    (∑ x, f x • bondDelta v x) =
      ∑ x, (4 * (f x - relaxBondAverage f x)) • v x := by
  have shift (e : Site R R) :
      (∑ x, f x • v (x + e)) = ∑ x, f (x - e) • v x := by
    rw [← Equiv.sum_comp (Equiv.addRight (-e))]
    change ∑ x, f (x + -e) • v (x + -e + e) = _
    simp [sub_eq_add_neg]
  simp only [bondDelta, relaxBondAverage, Fin.sum_univ_two, smul_add, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have shift' (e : Site R R) :
      (∑ x, f x • v (x - e)) = ∑ x, f (x + e) • v x := by
    simpa only [← sub_eq_add_neg, sub_neg_eq_add] using shift (-e)
  rw [shift, shift, shift', shift']
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  module

/-- The linear coefficient in the quadratic generator. -/
@[expose] def bondLin (β : ℝ) (f : Site R R → ℝ) (q : State) : Amb n :=
  relaxBondV β (fun x => 4 * (f x - relaxBondAverage f x)) q +
    √β • ∑ x, f x • bondCorrection β q x

/-- The part of the quadratic generator which survives centring. -/
@[expose] def bondRaw (β : ℝ) (f : Site R R → ℝ) (q : State) : ℝ :=
  2 * β * ⟪relaxBondV β f q, bondLin β f q⟫_ℝ

private theorem drift_eq (β : ℝ) (hβ : β ≠ 0) (f : Site R R → ℝ) (q : State) :
    -(√β • ∑ x, f x • (((n : ℝ) - 1) • (q x : Amb n) +
        β • spinProj (q x) (bondDelta (ambient q) x))) =
      -β • bondLin β f q := by
  simp_rw [delta_proj β hβ, smul_comm (f _) β, smul_add]
  simp_rw [← smul_add]
  rw [← Finset.smul_sum, smul_comm]
  simp_rw [smul_add, Finset.sum_add_distrib, delta_pair]
  simp [bondLin, relaxBondV, ambient, smul_add, neg_smul, add_comm]

private theorem generator_formula (β : ℝ) (hβ : 0 < β)
    (f : Site R R → ℝ) (q : State) (c : ℝ) :
    -spinDiffusionGen (torusPotential β R n)
      (fun v => ‖bondLinear β f v‖ ^ 2 - c) (ambient q) =
        bondRaw β f q - 2 * β * ((n : ℝ) - 1) * ∑ x, f x ^ 2 := by
  rw [quad_generator, energy_sum β hβ.le, drift_sum, drift_eq β hβ.ne',
    real_inner_smul_right, bondLinear_apply]
  unfold bondRaw
  change -(2 * (β * ((n : ℝ) - 1) * ∑ x, f x ^ 2) +
    2 * (-β * ⟪relaxBondV β f q, bondLin β f q⟫_ℝ)) = _
  ring

omit [NeZero R] in
private theorem constant_pair (μ : Measure State) [IsProbabilityMeasure μ] :
    WithLp.toLp 2 (Lp.const 2 μ (1 : ℂ), (0 : FormL2 μ)) ∈ gradGraph μ := by
  let F : LocalFun (Site R R) n := ⟨∅, fun _ => 1, contDiff_const⟩
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨F, ?_, ?_⟩
  · exact Lp.coeFn_const _ _ _
  · filter_upwards [Lp.coeFn_zero (μ := μ.prod Measure.count)
      (E := EuclideanSpace ℂ (Fin n)) (p := 2)] with z hz
    change (0 : FormL2 μ) z = F.grad z.1 z.2
    rw [hz]
    ext i
    simp [LocalFun.grad, LocalFun.ambGrad, F]

omit [NeZero R] in
private theorem generator_mean_zero (μ : Measure State) [IsProbabilityMeasure μ]
    (u h : FunL2 μ) (hh : Spectrum.IsGenerator (gradGraph μ) u h) :
    ∫ q, h q ∂μ = 0 := by
  obtain ⟨d, _, hd⟩ := hh
  have he := hd _ (constant_pair μ)
  change ⟪h, Lp.const 2 μ (1 : ℂ)⟫_ℂ = ⟪d, (0 : FormL2 μ)⟫_ℂ at he
  rw [inner_zero_right] at he
  have he' : ⟪Lp.const 2 μ (1 : ℂ), h⟫_ℂ = 0 := by
    rw [← inner_conj_symm, he, map_zero]
  rw [L2.inner_def] at he'
  have he'' : (∫ q, ⟪(Lp.const 2 μ (1 : ℂ) : FunL2 μ) q, h q⟫_ℂ ∂μ) =
      ∫ q, h q ∂μ := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const 2 μ (1 : ℂ)] with q hq
    rw [hq]
    simp [RCLike.inner_apply]
  rwa [he''] at he'

theorem bondW_ae (μ : Measure State) [IsProbabilityMeasure μ] (β : ℝ)
    (f : Site R R → ℝ) :
    relaxBondW μ β f =ᵐ[μ] fun q =>
      ((‖relaxBondV β f q‖ ^ 2 - ∫ η, ‖relaxBondV β f η‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  unfold relaxBondW
  filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 2 μ ℂ (relaxBondEnergy β f))
    (Lp.const 2 μ (∫ q, relaxBondEnergy β f q ∂μ)),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (relaxBondEnergy (n := n) β f),
    Lp.coeFn_const 2 μ (∫ q, relaxBondEnergy β f q ∂μ)] with q hq h₁ h₂
  rw [hq, Pi.sub_apply, h₁, h₂]
  simp only [relaxBondEnergy, ContinuousMap.coe_mk, Function.const_apply,
    integral_complex_ofReal, Complex.ofReal_sub]

theorem bondRaw_continuous (β : ℝ) (f : Site R R → ℝ) :
    Continuous (bondRaw (n := n) β f) := by
  unfold bondRaw bondLin bondCorrection relaxBondV
  fun_prop

private theorem generator_representative (hn : 0 < n) (β : ℝ) (hβ : 0 < β)
    (μ : Measure State) [IsProbabilityMeasure μ] (hμ : μ = torusLaw β R R n)
    (f : Site R R → ℝ) :
    ∃ h : FunL2 μ, Spectrum.IsGenerator (gradGraph μ) (relaxBondW μ β f) h ∧
      h =ᵐ[μ] fun q => ((bondRaw β f q - ∫ η, bondRaw β f η ∂μ : ℝ) : ℂ) := by
  have hLaw : μ = spinEnergyLaw (torusPotential β R n) := by
    rw [hμ]
    unfold torusLaw spinEnergyLaw
    congr 2
    funext q
    rw [show ambientConfig q = ambient q from rfl, torusPotential_eq]
  let c := ∫ q, ‖relaxBondV β f q‖ ^ 2 ∂μ
  let F := fun v : Ambient => ‖bondLinear β f v‖ ^ 2 - c
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    ((bondLinear β f (n := n)).contDiff.norm_sq ℝ).sub contDiff_const
  obtain ⟨u, h, hgen, hu, hh⟩ := FieldCouplingProof.real_test_generator hn
    (torusPotential β R n) (torusPotential_smooth β R n) μ hLaw F hF
  have hu' : u = relaxBondW μ β f := by
    apply Lp.ext
    refine hu.trans ?_
    apply Filter.EventuallyEq.symm
    filter_upwards [bondW_ae μ β f] with q hq
    rw [hq]
    simp [F, c, bondLinear_apply, relaxBondV, ambient]
  rw [hu'] at hgen
  let K := 2 * β * ((n : ℝ) - 1) * ∑ x, f x ^ 2
  have hh' : h =ᵐ[μ] fun q => ((bondRaw β f q - K : ℝ) : ℂ) := by
    filter_upwards [hh] with q hq
    rw [hq]
    exact congrArg Complex.ofReal (generator_formula β hβ f q c)
  have hi : Integrable (bondRaw (n := n) β f) μ :=
    (bondRaw_continuous β f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzero := generator_mean_zero μ _ h hgen
  rw [integral_congr_ae hh', integral_complex_ofReal, Complex.ofReal_eq_zero,
    integral_sub hi (integrable_const _), integral_const] at hzero
  simp only [probReal_univ, one_smul, sub_eq_zero] at hzero
  refine ⟨h, hgen, ?_⟩
  rw [hzero]
  exact hh'

end

end SigmaModel.BondDrift

namespace SigmaModel

theorem RelaxBondGenerator.proof : RelaxBondGenerator.Stmt := by
  intro n R _ hn _ β hβ μ _ f
  exact BondDrift.generator_representative (by omega) β hβ μ rfl f

end SigmaModel

