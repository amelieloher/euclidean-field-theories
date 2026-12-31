module

public import SigmaModel.Statements.Tilt.Upper
public import SigmaModel.Proofs.Tilt.AxialBound.Roots
public import SigmaModel.Proofs.Tilt.AxialBound.LogMGF
public import SigmaModel.Proofs.Entropy.Roots.LogLimit
public import SigmaModel.Proofs.Stable.Positivity.TorusLaw
public import SigmaModel.Proofs.Bg.Laws.Tower.Rotation
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The axial sub-Gaussian bound

`TiltAxialBound`, P2:L5276–5279. The bound holds on every finite ferromagnetic spin graph
with `n ≥ 3`: the normalised transform along nonnegative longitudinal weights is a limit
of even real-rooted polynomials (`exists_approximants`), so `EntropyRootLogLimit` bounds
its logarithm by the quadratic term, which is half the variance. On the torus the unit
vector of the statement is rotated to the longitudinal axis.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SigmaModel
namespace TiltAxialBound

private theorem continuous_test {V : Type*} [Fintype V] {d : ℕ} (w : V → ℝ) :
    Continuous fun q : Config V (d + 1) => ∑ i, w i * (q i : Amb (d + 1)) 0 := by
  have hcoord (i : V) : Continuous fun q : Config V (d + 1) => (q i : Amb (d + 1)) 0 :=
    (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp (continuous_apply i))
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (hcoord i)

/-- The source along nonnegative longitudinal weights is the linear magnetic test. -/
private theorem rotorSource_fieldDir {V : Type} [Fintype V] {d : ℕ} (w : V → ℝ) (z : ℂ)
    (q : Config V (d + 1)) :
    rotorSource (fun k => -Complex.I * z * (fieldDir d w k : ℂ)) q =
      z * ((∑ i, w i * (q i : Amb (d + 1)) 0 : ℝ) : ℂ) := by
  rw [rotorSource, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [fieldDir, ite_true, Fin.succ_ne_zero, ite_false, Complex.ofReal_zero, mul_zero,
    zero_mul, Finset.sum_const_zero, add_zero, Complex.ofReal_mul]
  linear_combination (-(z * (w i : ℂ) * ((q i : Amb (d + 1)) 0 : ℂ))) * Complex.I_mul_I

/-- Sub-Gaussian bound for a nonnegative longitudinal magnetic test on a finite
ferromagnetic spin graph, P2:L5276–5279. -/
theorem graph_log_mgf_le {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (g : SpinGraph V) (hg : g.Ferromagnetic) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (t : ℝ) :
    let Y := fun q : Config V (d + 1) => ∑ i, w i * (q i : Amb (d + 1)) 0
    Real.log (∫ q, Real.exp (t * Y q) ∂g.law (d + 1)) ≤
      t ^ 2 * variance Y (g.law (d + 1)) / 2 := by
  intro Y
  have := g.isProbabilityMeasure_law (Nat.succ_pos d)
  have hY : Measurable Y := (continuous_test w).measurable
  have hbound (q : Config V (d + 1)) : |Y q| ≤ ∑ i, w i := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (hw i)]
    refine mul_le_of_le_one_right (hw i) ?_
    have h := PiLp.norm_apply_le (q i : Amb (d + 1)) 0
    rwa [Real.norm_eq_abs, norm_eq_of_mem_sphere] at h
  let F (z : ℂ) := g.normalizedTransform (fun k => z * (fieldDir d w k : ℂ))
  have hF (z : ℂ) : F (-Complex.I * z) = complexMGF Y (g.law (d + 1)) z := by
    refine (RotorTransformNormalization.proof d V g _).2.trans
      (integral_congr_ae (Filter.Eventually.of_forall fun q => ?_))
    exact congrArg Complex.exp (rotorSource_fieldDir w z q)
  obtain ⟨p, hp, hlim⟩ := exists_approximants g hg hd w hw
  have h := (EntropyRootLogLimit.proof p F hp hlim).2.2.1 t
  simp only [hF] at h
  rw [iteratedDeriv_two_log_complexMGF _ Y hY _ hbound, complexMGF_ofReal,
    Complex.ofReal_re, mul_comm] at h
  exact h

/-- A linear isometry which moves the unit vector `e` to the longitudinal axis. -/
private theorem exists_rotation {d : ℕ} (e : Sph (d + 1)) :
    ∃ A : Amb (d + 1) ≃ₗᵢ[ℝ] Amb (d + 1),
      ∀ v : Amb (d + 1), ⟪(e : Amb (d + 1)), v⟫ = (A v) 0 := by
  have hn : ‖(e : Amb (d + 1))‖ = ‖EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)‖ := by
    simp
  refine ⟨(ℝ ∙ ((e : Amb (d + 1)) - EuclideanSpace.single 0 1))ᗮ.reflection, fun v => ?_⟩
  rw [← LinearIsometryEquiv.inner_map_map
    (ℝ ∙ ((e : Amb (d + 1)) - EuclideanSpace.single 0 1))ᗮ.reflection,
    Submodule.reflection_sub hn, EuclideanSpace.inner_single_left]
  simp

theorem proof : TiltAxialBound.Stmt := by
  intro n R hn hR _ β hβ e w hw P Y t
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hg, hlaw⟩ := RotorTorusLaw.proof (d + 1) (Nat.succ_pos d) R R hR hR β hβ
  obtain ⟨A, hA⟩ := exists_rotation e
  let Y₀ := fun q : Config (Site R R) (d + 1) => ∑ x, w x * (q x : Amb (d + 1)) 0
  have hY : Y = Y₀ ∘ rotConfig A := by
    funext q
    exact Finset.sum_congr rfl fun x _ => congrArg (w x * ·) (hA _)
  have hrot : Continuous (rotConfig A :
      Config (Site R R) (d + 1) → Config (Site R R) (d + 1)) :=
    continuous_pi fun x => Continuous.subtype_mk
      (A.continuous.comp (continuous_subtype_val.comp (continuous_apply x))) _
  have hmp : MeasurePreserving (rotConfig A) P P :=
    ⟨hrot.measurable,
      (Bg.CondLawRotation.proof (d + 1) R R β ∅ (fun _ => e) A).2.2⟩
  have hY₀ : Continuous Y₀ := continuous_test w
  have hint : ∫ q, Real.exp (t * Y q) ∂P = ∫ q, Real.exp (t * Y₀ q) ∂P := by
    conv_rhs => rw [← hmp.map_eq]
    rw [integral_map hmp.measurable.aemeasurable
      (hY₀.const_mul t).rexp.aestronglyMeasurable, hY]
    rfl
  have hvar : variance Y P = variance Y₀ P := by
    conv_rhs => rw [← hmp.map_eq]
    rw [variance_map hY₀.aemeasurable hmp.measurable.aemeasurable, hY]
  have h := graph_log_mgf_le (d := d) (by omega) _ hg w hw t
  rw [hlaw] at h
  rw [hint, hvar]
  exact h

end TiltAxialBound
end SigmaModel
