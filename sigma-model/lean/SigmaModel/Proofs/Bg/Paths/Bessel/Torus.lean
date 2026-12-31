module

public import SigmaModel.Proofs.Bg.Paths.Bessel.Modes
public import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Fourier coefficients of a compactly supported square test

The period and normalization are those used in L8245–L8249 and L8308–L8313.
A test supported inside the open square descends continuously from the closed square.
-/

public section

open MeasureTheory Set
open scoped SchwartzMap

namespace SigmaModel.Bg.Bessel

private abbrev Cube := {u : Fin 2 → ℝ // u ∈ Icc 0 1}

private def project (u : Fin 2 → ℝ) : UnitAddTorus (Fin 2) := fun j => (u j : UnitAddCircle)

private def cubeProjection : C(Cube, UnitAddTorus (Fin 2)) where
  toFun u := project u.1
  continuous_toFun :=
    continuous_pi fun j => (AddCircle.continuous_mk' 1).comp
      ((continuous_apply j).comp continuous_subtype_val)

private noncomputable def cubeLift (y : UnitAddTorus (Fin 2)) : Cube :=
  ⟨fun j => (AddCircle.equivIoc 1 0 (y j)).1, by
    constructor
    · intro j
      exact (AddCircle.equivIoc 1 0 (y j)).2.1.le
    · intro j
      change _ ≤ (1 : ℝ)
      simpa only [zero_add] using (AddCircle.equivIoc 1 0 (y j)).2.2⟩

private theorem cubeProjection_quotient : Topology.IsQuotientMap cubeProjection := by
  let _ : CompactSpace Cube := isCompact_iff_compactSpace.mp isCompact_Icc
  refine cubeProjection.continuous.isClosedMap.isQuotientMap cubeProjection.continuous ?_
  intro y
  refine ⟨cubeLift y, ?_⟩
  funext j
  exact (AddCircle.equivIoc 1 0).symm_apply_apply (y j)

private noncomputable def affine (a : Amb 2) (L : ℝ) (u : Fin 2 → ℝ) : Amb 2 :=
  a + L • WithLp.toLp 2 u

private theorem affine_apply (a : Amb 2) (L : ℝ) (u : Fin 2 → ℝ) (j : Fin 2) :
    affine a L u j = a j + L * u j := rfl

private theorem affine_continuous (a : Amb 2) (L : ℝ) : Continuous (affine a L) := by
  unfold affine
  exact continuous_const.add ((PiLp.continuous_toLp 2 _).const_smul L)

private theorem affine_mem_interior (a : Amb 2) {L : ℝ} (hL : 0 < L) (u : Fin 2 → ℝ) :
    affine a L u ∈ fourierSquareInterior a L ↔ ∀ j, 0 < u j ∧ u j < 1 := by
  change (∀ j, a j < affine a L u j ∧ affine a L u j < a j + L) ↔ _
  simp only [affine_apply, lt_add_iff_pos_right, add_lt_add_iff_left, mul_pos_iff_of_pos_left hL]
  exact forall_congr' fun j => and_congr_right fun _ => by
    simpa only [mul_one] using (mul_lt_mul_iff_right₀ hL : L * u j < L * 1 ↔ u j < 1)

private theorem cube_unique_of_interior (u v : Cube)
    (hu : ∀ j, 0 < u.1 j ∧ u.1 j < 1) (h : cubeProjection u = cubeProjection v) :
    u = v := by
  apply Subtype.ext
  funext j
  have hz : ((u.1 j - v.1 j : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, show (u.1 j : UnitAddCircle) = (v.1 j : UnitAddCircle) from
      congrFun h j, sub_self]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
  have hm' : (m : ℝ) = u.1 j - v.1 j := by
    simpa only [zsmul_eq_mul, mul_one] using hm
  have h₀ : (-1 : ℝ) < (m : ℝ) := by
    rw [hm']
    have hv : v.1 j ≤ (1 : ℝ) := v.2.2 j
    linarith [(hu j).1]
  have h₁ : (m : ℝ) < 1 := by
    rw [hm']
    have hv : 0 ≤ v.1 j := v.2.1 j
    linarith [(hu j).2]
  have hm₀ : m = 0 := by
    have h₀' : -1 < m := by exact_mod_cast h₀
    have h₁' : m < 1 := by exact_mod_cast h₁
    omega
  simpa [hm₀, sub_eq_zero] using hm'.symm

private theorem periodic_factors (a : Amb 2) {L : ℝ} (hL : 0 < L) (f : 𝓢(Amb 2, ℂ))
    (hf : tsupport f ⊆ fourierSquareInterior a L) :
    Function.FactorsThrough (fun u : Cube => f (affine a L u.1)) cubeProjection := by
  intro u v huv
  by_cases hu : ∀ j, 0 < u.1 j ∧ u.1 j < 1
  · rw [cube_unique_of_interior u v hu huv]
  by_cases hv : ∀ j, 0 < v.1 j ∧ v.1 j < 1
  · rw [cube_unique_of_interior v u hv huv.symm]
  have hzero (w : Cube) (hw : ¬ ∀ j, 0 < w.1 j ∧ w.1 j < 1) :
      f (affine a L w.1) = 0 := by
    by_contra h
    exact hw ((affine_mem_interior a hL w.1).mp (hf (subset_closure h)))
  exact (hzero _ hu).trans (hzero _ hv).symm

/-- The continuous periodic representative of a test supported in the open square. -/
noncomputable def periodicTest (a : Amb 2) {L : ℝ} (hL : 0 < L) (f : 𝓢(Amb 2, ℂ))
    (hf : tsupport f ⊆ fourierSquareInterior a L) : C(UnitAddTorus (Fin 2), ℂ) :=
  cubeProjection_quotient.lift
    ⟨fun u : Cube => f (affine a L u.1),
      f.continuous.comp ((affine_continuous a L).comp continuous_subtype_val)⟩
    (periodic_factors a hL f hf)

private theorem periodicTest_cube (a : Amb 2) {L : ℝ} (hL : 0 < L) (f : 𝓢(Amb 2, ℂ))
    (hf : tsupport f ⊆ fourierSquareInterior a L) (u : Cube) :
    periodicTest a hL f hf (cubeProjection u) = f (affine a L u.1) := by
  let F : C(Cube, ℂ) := ⟨fun w => f (affine a L w.1),
    f.continuous.comp ((affine_continuous a L).comp continuous_subtype_val)⟩
  exact DFunLike.congr_fun (cubeProjection_quotient.lift_comp F (periodic_factors a hL f hf)) u

private theorem mFourier_project (a : Amb 2) {L : ℝ} (hL : 0 < L)
    (k : Mode) (u : Fin 2 → ℝ) :
    UnitAddTorus.mFourier k (project u) = squareMode a L k (affine a L u) := by
  simp only [UnitAddTorus.mFourier, project, ContinuousMap.coe_mk, fourier_coe_apply,
    squareMode, Finset.mul_sum, Complex.ofReal_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  rw [affine_apply]
  push_cast
  field_simp [show (L : ℂ) ≠ 0 by exact_mod_cast hL.ne']
  ring

private theorem integral_affine (a : Amb 2) {L : ℝ} (hL : 0 < L) (f : Amb 2 → ℂ) :
    (∫ u, f (affine a L u)) = (L ^ 2)⁻¹ • ∫ x, f x := by
  calc
    _ = ∫ x : Amb 2, f (a + L • x) :=
      (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding (fun x : Amb 2 => f (a + L • x))
    _ = _ := by
      rw [Measure.integral_comp_smul_of_nonneg volume (fun x => f (a + x)) L (hR := hL.le)]
      have hdim : Module.finrank ℝ (Amb 2) = 2 := by simp [Amb]
      rw [hdim, integral_add_left_eq_self]

theorem periodicTest_coeff (a : Amb 2) {L : ℝ} (hL : 0 < L) (f : 𝓢(Amb 2, ℂ))
    (hf : tsupport f ⊆ fourierSquareInterior a L) (k : Mode) :
    UnitAddTorus.mFourierCoeff (periodicTest a hL f hf) k =
      (L ^ 2)⁻¹ • ∫ x, squareMode a L (-k) x * f x := by
  let Q := {u : Fin 2 → ℝ | ∀ j, u j ∈ Ioc (0 : ℝ) (0 + 1)}
  have hQ : MeasurableSet Q := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ k (fun _ => 0), ← integral_indicator hQ]
  calc
    _ = ∫ u, squareMode a L (-k) (affine a L u) * f (affine a L u) := by
      apply integral_congr_ae
      filter_upwards with u
      by_cases hu : u ∈ Q
      · have hu' : u ∈ Icc (0 : Fin 2 → ℝ) 1 :=
          ⟨fun j => (hu j).1.le, fun j => by simpa using (hu j).2⟩
        rw [indicator_of_mem hu]
        change UnitAddTorus.mFourier (-k) (project u) •
          periodicTest a hL f hf (cubeProjection ⟨u, hu'⟩) = _
        rw [periodicTest_cube, mFourier_project a hL, smul_eq_mul]
      · rw [indicator_of_notMem hu, show f (affine a L u) = 0 from ?_, mul_zero]
        by_contra hu'
        exact hu fun j => ⟨((affine_mem_interior a hL u).mp (hf (subset_closure hu')) j).1,
          by simpa using ((affine_mem_interior a hL u).mp (hf (subset_closure hu')) j).2.le⟩
    _ = _ := integral_affine a hL (fun x => squareMode a L (-k) x * f x)

theorem periodicTest_point (a : Amb 2) {L : ℝ} (hL : 0 < L) (f : 𝓢(Amb 2, ℂ))
    (hf : tsupport f ⊆ fourierSquareInterior a L)
    (hs : Summable (UnitAddTorus.mFourierCoeff (periodicTest a hL f hf)))
    {x : Amb 2} (hx : x ∈ fourierSquareInterior a L) :
    HasSum (fun k : Mode => UnitAddTorus.mFourierCoeff (periodicTest a hL f hf) k *
      squareMode a L k x) (f x) := by
  let u : Fin 2 → ℝ := fun j => (x j - a j) / L
  have he : affine a L u = x := by
    ext j
    rw [affine_apply]
    dsimp [u]
    field_simp
    ring
  have hu := (affine_mem_interior a hL u).mp (he ▸ hx)
  have hu' : u ∈ Icc (0 : Fin 2 → ℝ) 1 := ⟨fun j => (hu j).1.le, fun j => (hu j).2.le⟩
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs (cubeProjection ⟨u, hu'⟩)
  rw [periodicTest_cube, he] at h
  change HasSum (fun k => _ • UnitAddTorus.mFourier k (project u)) _ at h
  simpa only [mFourier_project a hL, he, smul_eq_mul] using h

end SigmaModel.Bg.Bessel

