module

public import Phi44.Defs.P1.Continuum
public import Phi44.Proofs.P1.W2.CubeWindow
import Phi44.Proofs.P1.W2.FourierTrace
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Unit cubes and translated nonnegative test bumps for paper line 3407. -/

public noncomputable section

open MeasureTheory Metric Set WithLp
open scoped ENNReal

namespace Phi44.Proofs.W2

local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "X" => Fin 4 → ℝ
local notation "Orient" => Matrix.orthogonalGroup (Fin 4) ℝ
local notation "Index" => Fin 4 → ℕ

private def smallBump : ContDiffBump (0 : E) :=
  ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩

private def rawBump (c : X) (x : X) : ℝ := smallBump (toLp 2 (x - c))

private theorem rawBump_contDiff (c : X) : ContDiff ℝ (↑(⊤ : ℕ∞)) (rawBump c) := by
  change ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : X => smallBump (toLp 2 (x - c) : E))
  refine (smallBump.contDiff (n := ⊤)).comp ?_
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.comp
    (contDiff_id.sub contDiff_const)

private theorem rawBump_support (c : X) :
    tsupport (rawBump c) ⊆ {x | ‖(toLp 2 (x - c) : E)‖ ≤ 1 / 8} := by
  apply closure_minimal
  · intro x hx
    apply mem_closedBall_zero_iff.mp
    change (toLp 2 (x - c) : E) ∈ closedBall 0 smallBump.rOut
    rw [← smallBump.tsupport_eq]
    exact subset_tsupport _ hx
  · exact isClosed_le (continuous_norm.comp (((PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)).symm.continuous).comp
      (continuous_id.sub continuous_const))) continuous_const

private theorem rawBump_compact (c : X) : HasCompactSupport (rawBump c) := by
  let e := (Homeomorph.addRight (-c)).trans (PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)).symm
  exact smallBump.hasCompactSupport.comp_homeomorph e

private def chart (a : X) (O : Orient) : X ≃ₜ X :=
  (PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)).symm.trans
    ((cubeOrientation O).toHomeomorph.trans
      ((PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)).trans (Homeomorph.addLeft a)))

private theorem chart_apply (a : X) (O : Orient) (x : X) :
    chart a O x = a + (O : Matrix (Fin 4) (Fin 4) ℝ).mulVec x := rfl

private def unitCenter (a : X) (O : Orient) : X := chart a O (fun _ => 1 / 2)

private theorem near_unitCenter_interior {a : X} {O : Orient} {x : X}
    (hx : ‖(toLp 2 (x - unitCenter a O) : E)‖ ≤ 1 / 8) :
    x ∈ interior (cube a 1 O) := by
  let y := (chart a O).symm x
  have hy : chart a O y = x := (chart a O).apply_symm_apply x
  have he : (toLp 2 (x - unitCenter a O) : E) =
      cubeOrientation O (toLp 2 (y - fun _ => 1 / 2)) := by
    conv_lhs => rw [← hy, unitCenter, chart_apply, chart_apply, add_sub_add_left_eq_sub,
      ← Matrix.mulVec_sub]
    rfl
  rw [he, LinearIsometryEquiv.norm_map] at hx
  let U : Set X := Set.univ.pi (fun _ => Ioo 0 1)
  have hopen : IsOpen U := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  have hyU : y ∈ U := by
    intro i _
    have hi := PiLp.norm_apply_le (p := 2) (toLp 2 (y - fun _ => 1 / 2) : E) i
    change |y i - 1 / 2| ≤ _ at hi
    have hh := abs_le.mp (hi.trans hx)
    exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩
  have hsub : chart a O '' U ⊆ cube a 1 O := by
    rintro z ⟨w, hw, rfl⟩
    refine ⟨w, ⟨fun i => (hw i (mem_univ i)).1.le, fun i => (hw i (mem_univ i)).2.le⟩, ?_⟩
    rw [chart_apply]
    exact congrArg (a + ·) (one_smul ℝ _)
  exact ((chart a O).isOpenMap _ hopen).subset_interior_iff.mpr hsub ⟨y, hyU, hy⟩

private def unitBump (a : X) (O : Orient) : TestFn (cube a 1 O) :=
  ⟨rawBump (unitCenter a O), rawBump_contDiff _, rawBump_compact _,
    fun _ hx => near_unitCenter_interior (rawBump_support _ hx)⟩

private theorem rawBump_mass (c : X) : (∫ x, rawBump c x) = ∫ x : E, smallBump x := by
  let b (y : X) : ℝ := smallBump (toLp 2 y)
  change (∫ x, b (x - c)) = _
  rw [integral_sub_right_eq_self]
  let e : X ≃ᵐ E := MeasurableEquiv.toLp 2 X
  exact ((PiLp.volume_preserving_ofLp (Fin 4)).symm e.symm).integral_comp e.measurableEmbedding (fun x : E => smallBump x)

private theorem rawBump_mass_pos : 0 < (∫ x : E, smallBump x) := by
  have hi : Integrable (fun x : E => smallBump x) :=
    smallBump.continuous.integrable_of_hasCompactSupport smallBump.hasCompactSupport
  rw [integral_pos_iff_support_of_nonneg smallBump.nonneg' hi, smallBump.support_eq]
  exact measure_ball_pos _ _ (by norm_num : (0 : ℝ) < 1 / 8)

private theorem translatedFourier_norm {u : X → ℝ} (a : X) (q : X) :
    ‖fourierR4 (fun x => u (x - a)) q‖ = ‖fourierR4 u q‖ := by
  let z := Complex.exp (-(Complex.I * ((∑ i, q i * a i : ℝ) : ℂ)))
  have hz : ‖z‖ = 1 := by
    dsimp only [z]
    rw [← mul_neg, ← Complex.ofReal_neg, mul_comm, Complex.norm_exp_ofReal_mul_I]
  have he (x : X) : fourierIntegrand (fun x => u (x - a)) q x =
      z * fourierIntegrand u q (x - a) := by
    unfold z fourierIntegrand
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Complex.ofReal_sub]
    ring
  simp_rw [fourierR4, he]
  rw [integral_const_mul, integral_sub_right_eq_self, norm_mul, hz, one_mul]

private theorem rawBump_fourier_norm (a b : X) (q : X) :
    ‖fourierR4 (rawBump a) q‖ = ‖fourierR4 (rawBump b) q‖ :=
  (translatedFourier_norm (u := fun x => smallBump (toLp 2 x)) a q).trans
    (translatedFourier_norm b q).symm

/-- The nonnegative unit bumps all have the same mass and Fourier modulus. -/
theorem exists_unitBumps :
    ∃ m > (0 : ℝ), ∃ f : X → ℝ, ∀ (a : X) (O : Orient), ∃ u : TestFn (cube a 1 O),
      (∀ x, 0 ≤ u x) ∧ (∫ x, u x) = m ∧
      (∀ q, ‖fourierR4 u q‖ = ‖fourierR4 f q‖) ∧
      (∃ c : X, ∀ x, u x ≠ 0 → euclidNorm (x - c) ≤ 1 / 8) := by
  refine ⟨_, rawBump_mass_pos, rawBump 0, fun a O =>
    ⟨unitBump a O, fun x => smallBump.nonneg' (toLp 2 (x - unitCenter a O)), rawBump_mass _, rawBump_fourier_norm _ _, unitCenter a O, fun x hx => ?_⟩⟩
  have hh := rawBump_support (unitCenter a O) (subset_tsupport _ hx)
  change ‖(toLp 2 (x - unitCenter a O) : E)‖ ≤ 1 / 8 at hh
  rw [EuclideanSpace.norm_eq] at hh
  simpa only [euclidNorm, Real.norm_eq_abs, sq_abs] using hh

end Phi44.Proofs.W2
