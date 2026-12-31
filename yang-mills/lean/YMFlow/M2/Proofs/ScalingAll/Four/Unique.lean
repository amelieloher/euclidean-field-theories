module

public import YMFlow.M1.Defs.Fourier
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.Torus.Torus01

/-!
# Fourier series on `[-π,π]⁴`: orthogonality and uniqueness of the coefficients (L¹)

Copied from M1 `F2_1` (namespace changed), with the uniqueness theorem `eq_zero_of_orth` generalised
from `L²` to integrable functions (the proof only uses integrability): an integrable function on
`[-π,π]⁴` all of whose Fourier coefficients vanish vanishes almost everywhere.
-/

public section

noncomputable section

open MeasureTheory Complex

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

/-! ## Completeness -/

/-- The continuous functions on the torus which are trigonometric polynomials. -/
def trigAlg : StarSubalgebra ℂ C(Lib.Torus.T4, ℂ) where
  carrier := {p | (fun k => p (Lib.Torus.Ecirc k)) ∈ Lib.SUChart.W}
  mul_mem' := fun {p q} hp hq => Lib.SUChart.mul_mem_W hp hq
  one_mem' := Lib.SUChart.one_mem_W
  add_mem' := fun {p q} hp hq => (add_mem hp hq : _ ∈ Lib.SUChart.W)
  zero_mem' := zero_mem Lib.SUChart.W
  algebraMap_mem' := fun c => by
    have : (fun k => (algebraMap ℂ C(Lib.Torus.T4, ℂ) c) (Lib.Torus.Ecirc k)) = c • (1 : (Dir → ℝ) → ℂ) := by
      funext k; simp [Algebra.algebraMap_eq_smul_one]
    show (fun k => (algebraMap ℂ C(Lib.Torus.T4, ℂ) c) (Lib.Torus.Ecirc k)) ∈ Lib.SUChart.W
    rw [this]; exact Lib.SUChart.W.smul_mem c Lib.SUChart.one_mem_W
  star_mem' := fun {p} hp => by
    have : (fun k => (star p) (Lib.Torus.Ecirc k)) = star (fun k => p (Lib.Torus.Ecirc k)) := by
      funext k; simp
    show (fun k => (star p) (Lib.Torus.Ecirc k)) ∈ Lib.SUChart.W
    rw [this]; exact Lib.SUChart.star_mem_W hp

theorem coordCM_mem (i : Dir) : Lib.Torus.coordCM i ∈ trigAlg := by
  show (fun k => ((Lib.Torus.Ecirc k i : Circle) : ℂ)) ∈ Lib.SUChart.W
  have : (fun k : Dir → ℝ => ((Lib.Torus.Ecirc k i : Circle) : ℂ)) = fun k => ewave k (Pi.single i 1) := by
    funext k
    simp only [Lib.Torus.Ecirc, Circle.coe_exp, ewave, kdot]
    congr 1
    simp [Pi.single_apply]
  rw [this]; exact Lib.SUChart.wave_mem_W _

theorem trigAlg_dense : trigAlg.topologicalClosure = ⊤ := by
  refine ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ ?_
  intro z w hzw
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hzw
  exact ⟨_, ⟨Lib.Torus.coordCM i, coordCM_mem i, rfl⟩, fun h => hi (Subtype.ext h)⟩

/-- The measure `dk` on `[-π,π]⁴`. -/
abbrev μk : Measure (Dir → ℝ) := volume.restrict kbox

theorem W_integral {g : (Dir → ℝ) → ℂ} (hg1 : Integrable g μk)
    (hg : ∀ x, ∫ k, ewave k x * g k ∂μk = 0) :
    ∀ F ∈ Lib.SUChart.W, Integrable (fun k => F k * g k) μk ∧ ∫ k, F k * g k ∂μk = 0 := by
  intro F hF
  refine Submodule.span_induction (p := fun F _ => Integrable (fun k => F k * g k) μk ∧
      ∫ k, F k * g k ∂μk = 0) ?_ ?_ ?_ ?_ hF
  · rintro _ ⟨x, rfl⟩
    exact ⟨hg1.bdd_mul (continuous_ewave x).aestronglyMeasurable
      (Filter.Eventually.of_forall fun k => (norm_ewave k x).le), hg x⟩
  · simp
  · rintro a b _ _ ⟨ha, ha0⟩ ⟨hb, hb0⟩
    simp only [Pi.add_apply, add_mul]
    exact ⟨ha.add hb, by rw [integral_add ha hb, ha0, hb0, add_zero]⟩
  · rintro c a _ ⟨ha, ha0⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact ⟨ha.const_mul c, by rw [integral_const_mul, ha0, mul_zero]⟩

theorem torus_integral_zero {g : (Dir → ℝ) → ℂ} (hg1 : Integrable g μk)
    (hg : ∀ x, ∫ k, ewave k x * g k ∂μk = 0)
    (f : C(Lib.Torus.T4, ℂ)) : ∫ k, f (Lib.Torus.Ecirc k) * g k ∂μk = 0 := by
  have hint : ∀ f : C(Lib.Torus.T4, ℂ), Integrable (fun k => f (Lib.Torus.Ecirc k) * g k) μk := fun f =>
    hg1.bdd_mul (f.continuous.comp Lib.Torus.continuous_Ecirc).aestronglyMeasurable
      (Filter.Eventually.of_forall fun k => f.norm_coe_le_norm _)
  have hlip : ∀ f f' : C(Lib.Torus.T4, ℂ), dist (∫ k, f (Lib.Torus.Ecirc k) * g k ∂μk)
      (∫ k, f' (Lib.Torus.Ecirc k) * g k ∂μk) ≤ (∫ k, ‖g k‖ ∂μk) * dist f f' := by
    intro f f'
    rw [dist_eq_norm, ← integral_sub (hint f) (hint f')]
    calc _ ≤ ∫ k, ‖f - f'‖ * ‖g k‖ ∂μk := by
          refine norm_integral_le_of_norm_le (hg1.norm.const_mul _)
            (Filter.Eventually.of_forall fun k => ?_)
          rw [← sub_mul, norm_mul]
          exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm (f - f') (Lib.Torus.Ecirc k))
            (norm_nonneg _)
      _ = _ := by rw [integral_const_mul, dist_eq_norm, mul_comm]
  have hclosed : IsClosed {f : C(Lib.Torus.T4, ℂ) | ∫ k, f (Lib.Torus.Ecirc k) * g k ∂μk = 0} := by
    refine isClosed_eq ?_ continuous_const
    exact (LipschitzWith.of_dist_le_mul (K := ⟨∫ k, ‖g k‖ ∂μk,
      integral_nonneg fun k => norm_nonneg _⟩) hlip).continuous
  have hsub : (trigAlg : Set C(Lib.Torus.T4, ℂ)) ⊆ {f | ∫ k, f (Lib.Torus.Ecirc k) * g k ∂μk = 0} :=
    fun p hp => (W_integral hg1 hg _ hp).2
  have h1 : f ∈ (trigAlg.topologicalClosure : Set C(Lib.Torus.T4, ℂ)) := by rw [trigAlg_dense]; trivial
  rw [StarSubalgebra.topologicalClosure_coe] at h1
  exact closure_minimal hsub hclosed h1

theorem ae_kbox : ∀ᵐ k ∂μk, k ∈ kbox := ae_restrict_mem measurableSet_Icc

theorem ae_interior_kbox : ∀ᵐ k ∂μk, k ∈ interior kbox := by
  have hf : volume (frontier kbox) = 0 := Convex.addHaar_frontier volume (convex_Icc _ _)
  have h0 : ∀ᵐ k ∂μk, k ∉ frontier kbox := by
    rw [ae_iff]
    simp only [not_not, Set.setOf_mem_eq]
    exact nonpos_iff_eq_zero.1 (le_trans (Measure.restrict_le_self _) hf.le)
  filter_upwards [ae_kbox, h0] with k h1 h2
  have : k ∈ kbox \ frontier kbox := ⟨h1, h2⟩
  rwa [self_sdiff_frontier] at this

/-- **Uniqueness of Fourier coefficients** (L¹): an integrable function on `[-π,π]⁴` whose
coefficients `∫ e^{ik·x} g(k) dk` all vanish is zero almost everywhere on `[-π,π]⁴`. -/
theorem ae_zero_of_coeff {g : (Dir → ℝ) → ℂ} (hg1 : IntegrableOn g kbox)
    (hg : ∀ x : Pt ℤ, ∫ k in kbox, ewave k x * g k = 0) : ∀ᵐ k ∂μk, g k = 0 := by
  have h := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_interior (μ := μk)
    (f := g) (hg1.locallyIntegrable.locallyIntegrableOn _) (by
      intro ψ hψ hc hsub
      obtain ⟨f, hf⟩ := Lib.Torus.exists_torus_fun hψ.continuous hsub hc
      have := torus_integral_zero hg1 hg f
      rw [← this]
      refine integral_congr_ae ?_
      filter_upwards [ae_kbox] with k hk
      rw [hf k hk, Complex.real_smul])
  filter_upwards [h, ae_interior_kbox] with k h1 h2
  exact h1 h2

end YMFlow.M2.Proofs.ScalingAll
