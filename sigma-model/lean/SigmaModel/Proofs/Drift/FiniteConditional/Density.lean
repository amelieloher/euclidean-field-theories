module

public import SigmaModel.Statements.Drift.FiniteParts
public import SigmaModel.Proofs.Bg.Gauss.Measure.Density
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Moments
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # DriftFiniteConditional, L2219–2228 and L2250–2258.
Gaussian density change and local positive precisions. -/

public section

open Filter MeasureTheory Matrix Finset
open scoped Topology Matrix ENNReal Kronecker

namespace SigmaModel.DriftFiniteConditionalAux

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Half of a real coordinate quadratic form. -/
@[expose] def quad (A : Matrix ι ι ℝ) (z : ι → ℝ) : ℝ := z ⬝ᵥ (A *ᵥ z) / 2

private theorem gaussian_density_precision (A : Matrix ι ι ℝ) (hA : A.PosDef)
    (m : ι → ℝ) :
    Bg.gaussianCoords m A⁻¹ = volume.withDensity (fun z => ENNReal.ofReal
      ((Real.sqrt A.det / (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2)) *
        Real.exp (-quad A (z - m)))) := by
  rw [Bg.GaussianDensity.proof m A⁻¹ hA.inv]
  congr 1
  funext z
  rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Real.sqrt_inv]
  congr 1
  rw [mul_inv, inv_inv, div_eq_mul_inv]
  unfold quad
  ring_nf

/-- Change the precision and translate the Gaussian in an unnormalized expectation. -/
theorem gaussian_density_change (A B : Matrix ι ι ℝ) (hA : A.PosDef) (hB : B.PosDef)
    (m : ι → ℝ) (c : ℝ) (p : (ι → ℝ) → ℝ) (hp : Measurable p) :
    (∫ z, Real.exp (-(quad B (z - m) - quad A z + c)) * p z
      ∂Bg.gaussianCoords 0 A⁻¹) =
      Real.exp (-(Real.log B.det / 2 - Real.log A.det / 2 + c)) *
        ∫ z, p (m + z) ∂Bg.gaussianCoords 0 B⁻¹ := by
  let k := (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2)
  have hk : 0 < k := by dsimp [k]; positivity
  let a := Real.sqrt A.det / k
  let b := Real.sqrt B.det / k
  have ha : 0 < a := div_pos (Real.sqrt_pos.mpr hA.det_pos) hk
  have hb : 0 < b := div_pos (Real.sqrt_pos.mpr hB.det_pos) hk
  let f (z : ι → ℝ) := ENNReal.ofReal (a * Real.exp (-quad A z))
  let g (z : ι → ℝ) := ENNReal.ofReal (b * Real.exp (-quad B (z - m)))
  have hf : Measurable f := by dsimp [f, quad, dotProduct, mulVec]; fun_prop
  have hg : Measurable g := by dsimp [g, quad, dotProduct, mulVec]; fun_prop
  have hAf : Bg.gaussianCoords 0 A⁻¹ = volume.withDensity f := by
    simpa only [sub_zero] using gaussian_density_precision A hA (0 : ι → ℝ)
  have hBg : Bg.gaussianCoords m B⁻¹ = volume.withDensity g :=
    gaussian_density_precision B hB m
  have hratio : Real.exp (-(Real.log B.det / 2 - Real.log A.det / 2 + c)) =
      a / b * Real.exp (-c) := by
    have hlog (D : Matrix ι ι ℝ) (hD : D.PosDef) :
        Real.exp (Real.log D.det / 2) = Real.sqrt D.det := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hD.det_pos]
      congr 1
      ring
    rw [show -(Real.log B.det / 2 - Real.log A.det / 2 + c) =
      Real.log A.det / 2 - Real.log B.det / 2 + -c by ring,
      Real.exp_add, Real.exp_sub, hlog A hA, hlog B hB]
    dsimp [a, b]
    field_simp
  rw [← Bg.Homotopy.gaussian_coords_translate m B⁻¹] at hBg
  have hmap : (∫ z, p (m + z) ∂Bg.gaussianCoords 0 B⁻¹) =
      ∫ z, p z ∂volume.withDensity g := by
    rw [← hBg, integral_map (by fun_prop) hp.aestronglyMeasurable]
  rw [hAf, hratio, hmap,
    integral_withDensity_eq_integral_toReal_smul hf (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hg (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [f, g, ENNReal.toReal_ofReal (mul_nonneg ha.le (Real.exp_nonneg _)),
    ENNReal.toReal_ofReal (mul_nonneg hb.le (Real.exp_nonneg _)), smul_eq_mul,
    ← mul_assoc]
  rw [show a * Real.exp (-quad A z) * Real.exp (-(quad B (z - m) - quad A z + c)) =
    a * (Real.exp (-quad A z) * Real.exp (-(quad B (z - m) - quad A z + c))) by ring,
    ← Real.exp_add]
  rw [show -quad A z + -(quad B (z - m) - quad A z + c) =
    -c + -quad B (z - m) by ring, Real.exp_add]
  field_simp

omit [DecidableEq ι] in
/-- A fixed real positive precision dominates the squared supremum norm. -/
private theorem positive_coercive (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ι → ℝ, c * ‖z‖ ^ 2 ≤ z ⬝ᵥ (A *ᵥ z) := by
  let q (z : ι → ℝ) := z ⬝ᵥ (A *ᵥ z)
  have hq : Continuous q := by dsimp [q, dotProduct, mulVec]; fun_prop
  have hp (z : ι → ℝ) (hz : z ≠ 0) : 0 < q z := by
    simpa only [q, star_trivial] using hA.dotProduct_mulVec_pos hz
  by_cases hs : (Metric.sphere (0 : ι → ℝ) 1).Nonempty
  · obtain ⟨z, hz, hmin⟩ := (isCompact_sphere _ _).exists_isMinOn hs hq.continuousOn
    have hz' : z ≠ 0 := by intro he; simp [he] at hz
    refine ⟨q z, hp z hz', fun w => ?_⟩
    by_cases hw : w = 0
    · simp [hw]
    let v := ‖w‖⁻¹ • w
    have hv : v ∈ Metric.sphere (0 : ι → ℝ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      dsimp [v]
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    have hb : q z ≤ q v := hmin hv
    have he : q v = ‖w‖⁻¹ ^ 2 * q w := by
      simp only [q, v, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    rw [he] at hb
    have h := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖w‖)
    rwa [mul_comm (‖w‖⁻¹ ^ 2) (q w), mul_assoc, ← mul_pow,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw), one_pow, mul_one] at h
  · refine ⟨1, by norm_num, fun w => ?_⟩
    have hw : w = 0 := by
      by_contra hw
      apply hs
      refine ⟨‖w‖⁻¹ • w, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    simp [hw]

omit [DecidableEq ι] in
/-- Positive definiteness persists locally along a symmetric entrywise continuous path. -/
theorem precision_positive (A : ℝ → Matrix ι ι ℝ)
    (hA : (A 0).PosDef) (hs : ∀ t, (A t).IsSymm)
    (hc : ∀ i j, ContinuousAt (fun t => A t i j) 0) :
    ∀ᶠ t in 𝓝 0, (A t).PosDef := by
  obtain ⟨c, hc', hb⟩ := positive_coercive (A 0) hA
  let D : ℝ := (Fintype.card ι : ℝ) ^ 2 + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hδ : 0 < c / (2 * D) := by positivity
  have he (i j : ι) : ∀ᶠ t in 𝓝 0, |A t i j - A 0 i j| < c / (2 * D) := by
    have h := ((hc i j).sub (continuousAt_const (y := A 0 i j))).norm
    apply h.eventually_lt_const
    simpa only [Pi.sub_apply, sub_self, norm_zero] using hδ
  have he' : ∀ᶠ t in 𝓝 0, ∀ i j, |A t i j - A 0 i j| < c / (2 * D) := by
    simp only [Filter.eventually_all] at *
    exact he
  filter_upwards [he'] with t ht
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun z hz => ?_⟩
  · simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using (hs t).eq
  simp only [star_trivial]
  have hdiff : |z ⬝ᵥ (A t *ᵥ z) - z ⬝ᵥ (A 0 *ᵥ z)| ≤ c / 2 * ‖z‖ ^ 2 := by
    have heq : z ⬝ᵥ (A t *ᵥ z) - z ⬝ᵥ (A 0 *ᵥ z) =
        ∑ i, ∑ j, z i * (A t i j - A 0 i j) * z j := by
      simp only [dotProduct, Matrix.mulVec_apply, Matrix.row, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    rw [heq]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ =>
      abs_sum_le_sum_abs ..).trans ?_)
    calc
      _ ≤ ∑ _i : ι, ∑ _j : ι, c / (2 * D) * ‖z‖ ^ 2 := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul, ← Real.norm_eq_abs (z i), ← Real.norm_eq_abs (z j)]
        calc
          _ ≤ ‖z‖ * (c / (2 * D)) * ‖z‖ := by
            gcongr
            · exact norm_le_pi_norm z i
            · exact (ht i j).le
            · exact norm_le_pi_norm z j
          _ = _ := by ring
      _ ≤ _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
        have hd : (Fintype.card ι : ℝ) ^ 2 ≤ D := by dsimp [D]; linarith
        rw [show (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) *
          (c / (2 * D) * ‖z‖ ^ 2)) =
          (c / 2 * ‖z‖ ^ 2) * ((Fintype.card ι : ℝ) ^ 2 / D) by ring_nf]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one hD).mpr hd)
  have hz' : 0 < c / 2 * ‖z‖ ^ 2 := mul_pos (by positivity)
    (pow_pos (norm_pos_iff.mpr hz) _)
  linarith [(abs_le.mp hdiff).1, hb z]

theorem det_smooth (A : ℝ → Matrix ι ι ℝ) {n : ℕ}
    (h : ∀ i j, ContDiffAt ℝ n (fun t => A t i j) 0) :
    ContDiffAt ℝ n (fun t => (A t).det) 0 := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul
    (contDiffAt_prod fun i _ => h _ _)

theorem inv_smooth (A : ℝ → Matrix ι ι ℝ) {n : ℕ}
    (h : ∀ i j, ContDiffAt ℝ n (fun t => A t i j) 0) (hA : (A 0).det ≠ 0)
    (i j : ι) : ContDiffAt ℝ n (fun t => (A t)⁻¹ i j) 0 := by
  have hadj : ContDiffAt ℝ n (fun t => (A t).adjugate i j) 0 := by
    simp only [Matrix.adjugate_apply]
    apply det_smooth
    intro x y
    by_cases hx : x = j
    · subst x
      simpa using (contDiffAt_const (c := (Pi.single i 1 : ι → ℝ) y))
    · simpa [Matrix.updateRow_ne hx] using h x y
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Pi.inv_apply] using
    ((det_smooth A h).inv hA).mul hadj

theorem logdet_kronecker (d : ℕ) (A : Matrix ι ι ℝ) :
    Real.log (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).det / 2 =
      (d : ℝ) / 2 * Real.log A.det := by
  rw [Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one, Fintype.card_fin,
    Real.log_pow]
  ring

end

end SigmaModel.DriftFiniteConditionalAux
