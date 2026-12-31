module

public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import YMFlow.M1.Statements.Facts
public import YMFlow.M2.Statements.Linear
public import YMFlow.Paper.Defs.S13
public import YMFlow.Lib.SUChart.SUChart06

/-!
# YMFlow.Lib.Gaussian.PK1

Library subject `Gaussian`: shared declarations and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M456.Proofs.GaussianEnergy`
- `YMFlow.M456.Proofs.GaussianEnergy.Moments`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Gaussian

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder MatrixOrder
open YMFlow
variable {N : ℕ}

/-- `Ĉ_m = ΠĜ_mΠ` is positive semidefinite and bounded by `C|h|⁻²` on `[-π,π]⁴ ∖ {0}` (l.km (i)). -/
theorem goodSym_transInv {c ν C : ℝ} (hc : 0 < c) (hC : 0 < C) {Kk : Kern}
    {G : (Dir → ℝ) → Matrix Dir Dir ℂ} (hB : M2.KmAll.Body c ν C Kk G) :
    YMFlow.Lib.SUChart.GoodSym C fun k => Kk.transInv k := by
  refine ⟨fun k hk hk0 => ?_, hB.2.2.2.2.2.2.2.2.1, fun k hk hk0 v => ?_⟩
  all_goals
    have hs := YMFlow.Lib.Misc.hsq_pos hk hk0
    obtain ⟨hY, hlo, hhi, -⟩ := hB.1 k hs.ne'
    simp only [hY]
  · have h0 : (0 : Matrix Dir Dir ℂ) ≤ (c : ℂ) • (((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) := by
      rw [smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
      exact Matrix.nonneg_iff_posSemidef.2
        (Matrix.PosSemidef.one.smul (by exact_mod_cast (mul_pos hc (inv_pos.2 hs)).le))
    have hG := (Matrix.nonneg_iff_posSemidef.1 (h0.trans hlo)).conjTranspose_mul_mul_same (piK k)
    rw [show (piK k)ᴴ = piK k from YMFlow.Lib.Misc.piOf_herm _] at hG
    exact Matrix.nonneg_iff_posSemidef.2 hG
  · have hG : G k ≤ ((C * (hsq k)⁻¹ : ℝ) : ℂ) • (1 : Matrix Dir Dir ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_inv, ← smul_smul]
      exact hhi
    exact YMFlow.Lib.SUChart.re_sandwich_le (YMFlow.Lib.Misc.piOf_herm _) (YMFlow.Lib.Misc.piOf_idem _)
      (mul_pos hC (inv_pos.2 hs)).le hG v

/-- `C_m` is a covariance: symmetric and positive semidefinite on every finite family of links. -/
theorem kernPsd_cov {Cq : ℝ} {Y : (Dir → ℝ) → Matrix Dir Dir ℂ} (hY : YMFlow.Lib.SUChart.GoodSym Cq Y) :
    YMFlow.Lib.SUChart.KernPsd (covKernel Y) := by
  refine ⟨YMFlow.Lib.SUChart.covKernel_symm hY, fun n g c => ?_⟩
  have h := (YMFlow.Lib.SUChart.covKernel_psd hY n fun i : Fin n => g i).dotProduct_mulVec_nonneg
    (fun i : Fin n => c i)
  simp only [star_trivial, dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum] at h
  rw [Finset.sum_range]
  simp_rw [Finset.sum_range]
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_))
  ring

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MeasureTheory ProbabilityTheory
open YMFlow
variable {N : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {A : Ω₀ → Field ℤ (Lie N)}
  {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ}

theorem measurable_coordOf_field (hA : IsCentredGaussianField P A Γ) (x : Link ℤ × LieIdx N) :
    Measurable fun υ => coordOf (A υ) x := by
  show Measurable fun υ => inner ℝ (lieBasis N x.2) (A υ x.1)
  exact (continuous_const.inner continuous_id).measurable.comp ((measurable_pi_apply x.1).comp hA.1)

theorem measurable_coordVec_field (hA : IsCentredGaussianField P A Γ) {l : ℕ} (es : Fin l → Link ℤ) :
    Measurable fun υ => coordVec (A υ) es :=
  (MeasurableEquiv.toLp 2 (Fin l × LieIdx N → ℝ)).measurable.comp
    (measurable_pi_lambda _ fun p => measurable_coordOf_field hA (es p.1, p.2))

/-- The law of the coordinates at finitely many links transports integrals. -/
theorem integral_coordVec_field (hA : IsCentredGaussianField P A Γ) {l : ℕ} (es : Fin l → Link ℤ)
    {g : EuclideanSpace ℝ (Fin l × LieIdx N) → ℝ} (hg : Continuous g) :
    (Integrable (fun υ => g (coordVec (A υ) es)) P ↔
      Integrable g (multivariateGaussian 0 (covMatGen Γ es))) ∧
    ∫ υ, g (coordVec (A υ) es) ∂P = ∫ v, g v ∂(multivariateGaussian 0 (covMatGen Γ es)) := by
  rw [← (hA.2 l es).2]
  exact ⟨(integrable_map_measure hg.aestronglyMeasurable
      (measurable_coordVec_field hA es).aemeasurable).symm,
    (integral_map (measurable_coordVec_field hA es).aemeasurable hg.aestronglyMeasurable).symm⟩

/-- Second moments: `E[X_x X_y] = Γ(x,y)`. -/
theorem coord_mul_field (hA : IsCentredGaussianField P A Γ) (x y : Link ℤ × LieIdx N) :
    Integrable (fun υ => coordOf (A υ) x * coordOf (A υ) y) P ∧
    ∫ υ, coordOf (A υ) x * coordOf (A υ) y ∂P = Γ x y := by
  set es : Fin 2 → Link ℤ := ![x.1, y.1]
  have hS := (hA.2 2 es).1
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2 × LieIdx N)) (covMatGen Γ es)
  set i : Fin 2 × LieIdx N := (0, x.2)
  set j : Fin 2 × LieIdx N := (1, y.2)
  have hg : Continuous fun v : EuclideanSpace ℝ (Fin 2 × LieIdx N) => v i * v j := by fun_prop
  have hfun : (fun υ => coordOf (A υ) x * coordOf (A υ) y) =
      fun υ => (coordVec (A υ) es) i * (coordVec (A υ) es) j := by
    funext υ
    simp [coordVec, coordOf, es, i, j]
  have hL2 : ∀ k, MemLp (fun v : EuclideanSpace ℝ (Fin 2 × LieIdx N) => v k) 2 μ := fun k =>
    (IsGaussian.memLp_two_id (μ := μ)).continuousLinearMap_comp
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2 × LieIdx N) →L[ℝ] ℝ)
  rw [hfun, (integral_coordVec_field hA es hg).1, (integral_coordVec_field hA es hg).2]
  refine ⟨(hL2 i).integrable_mul (hL2 j), ?_⟩
  rw [YMFlow.Lib.Gaussian.integral_coord_mul hS i j]
  simp [covMatGen, es, i, j]

/-- Wick's formula: `E[X_xX_yX_zX_w] = Γ_xyΓ_zw + Γ_xzΓ_yw + Γ_xwΓ_yz`, with integrability. -/
theorem coord_mul4_field (hM : Facts.Gauss.MomentStmt) (hA : IsCentredGaussianField P A Γ)
    (x y z w : Link ℤ × LieIdx N) :
    Integrable (fun υ => coordOf (A υ) x * coordOf (A υ) y * coordOf (A υ) z * coordOf (A υ) w) P ∧
    ∫ υ, coordOf (A υ) x * coordOf (A υ) y * coordOf (A υ) z * coordOf (A υ) w ∂P =
      Γ x y * Γ z w + Γ x z * Γ y w + Γ x w * Γ y z := by
  set es : Fin 4 → Link ℤ := ![x.1, y.1, z.1, w.1]
  have hS := (hA.2 4 es).1
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4 × LieIdx N)) (covMatGen Γ es)
  set a : Fin 4 × LieIdx N := (0, x.2)
  set b : Fin 4 × LieIdx N := (1, y.2)
  set c : Fin 4 × LieIdx N := (2, z.2)
  set d : Fin 4 × LieIdx N := (3, w.2)
  have hg : Continuous fun v : EuclideanSpace ℝ (Fin 4 × LieIdx N) => v a * v b * v c * v d := by fun_prop
  have hfun : (fun υ => coordOf (A υ) x * coordOf (A υ) y * coordOf (A υ) z * coordOf (A υ) w) =
      fun υ => (coordVec (A υ) es) a * (coordVec (A υ) es) b * (coordVec (A υ) es) c *
        (coordVec (A υ) es) d := by
    funext υ
    simp [coordVec, coordOf, es, a, b, c, d]
  have hint : Integrable (fun v : EuclideanSpace ℝ (Fin 4 × LieIdx N) => v a * v b * v c * v d) μ := by
    have h := YMFlow.Lib.Gaussian.integrable_prod_coord hM hS Finset.univ ![a, b, c, d]
    simpa [Fin.prod_univ_four] using h
  rw [hfun, (integral_coordVec_field hA es hg).1, (integral_coordVec_field hA es hg).2]
  refine ⟨hint, ?_⟩
  rw [YMFlow.Lib.Gaussian.integral_coord_mul4 hM hS a b c d]
  simp [covMatGen, es, a, b, c, d]

end YMFlow.Lib.Gaussian
