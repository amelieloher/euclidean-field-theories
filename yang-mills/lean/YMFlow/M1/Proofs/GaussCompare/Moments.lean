module

public import YMFlow.M1.Statements.Facts
import YMFlow.Lib.Gaussian.Gaussian01

/-!
# Gaussian moments (helper of GaussCompare, note:1053)

Integrability of products of coordinates under `multivariateGaussian 0 S`, the crude bound
`E|∏ (m_j + x_{p j})| ≤ K (r + C₀)^k`, and the moments of order at most four
(from `Facts.Gauss.MomentStmt`, `integral_id_multivariateGaussian`, `covariance_eval_multivariateGaussian`).
-/

public section

namespace YMFlow.M1.GaussCompare

open MeasureTheory ProbabilityTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem integral_prod_shift (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {l : ℕ} (m : Fin l → ℝ) (p : Fin l → ι) :
    ∫ x : EuclideanSpace ℝ ι, ∏ i, (m i + x (p i)) ∂(multivariateGaussian 0 S) =
      ∑ t ∈ (Finset.univ : Finset (Fin l)).powerset, (∏ i ∈ t, m i) *
        ∫ x : EuclideanSpace ℝ ι, ∏ i ∈ Finset.univ \ t, x (p i) ∂(multivariateGaussian 0 S) := by
  simp_rw [Finset.prod_add]
  rw [integral_finsetSum _ fun t _ => (Lib.Gaussian.integrable_prod_coord hM hS _ p).const_mul _]
  exact Finset.sum_congr rfl fun t _ => integral_const_mul _ _

theorem integrable_prod_shift (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {l : ℕ} (m : Fin l → ℝ) (p : Fin l → ι) :
    Integrable (fun x : EuclideanSpace ℝ ι => ∏ i, (m i + x (p i))) (multivariateGaussian 0 S) := by
  simp_rw [Finset.prod_add]
  exact integrable_finsetSum _ fun t _ => (Lib.Gaussian.integrable_prod_coord hM hS _ p).const_mul _

/-- The constant of the crude bound for order `l`. -/
noncomputable def crudeK (l : ℕ) : ℝ :=
  l * 2 ^ (l - 1) * (1 + ∫ y, |y| ^ (l : ℝ) ∂(gaussianReal 0 1))

theorem crudeK_nonneg (l : ℕ) : 0 ≤ crudeK l := by
  unfold crudeK
  have : 0 ≤ ∫ y, |y| ^ (l : ℝ) ∂(gaussianReal 0 1) :=
    integral_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) _
  positivity

/-- The crude bound `E |∏ (m_i + x_{p i})| ≤ K_l (r + C₀)^l` (note:1053, Hölder's inequality and
Fact 2.3(a), here with the maximum of the factors). -/
theorem integral_abs_prod_shift_le (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {l : ℕ} (hl : 1 ≤ l) (m : Fin l → ℝ) (p : Fin l → ι) {r C0 : ℝ}
    (hr : 1 ≤ r) (hC0 : 1 ≤ C0) (hm : ∀ i, |m i| ≤ r) (hSC : ∀ i, S (p i) (p i) ≤ C0) :
    ∫ x : EuclideanSpace ℝ ι, |∏ i, (m i + x (p i))| ∂(multivariateGaussian 0 S) ≤
      crudeK l * (r + C0) ^ l := by
  have hlpos : 0 < l := hl
  set c : ℝ := ∫ y, |y| ^ (l : ℝ) ∂(gaussianReal 0 1) with hc
  have hc0 : 0 ≤ c := integral_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) _
  haveI : IsProbabilityMeasure (multivariateGaussian (0 : EuclideanSpace ℝ ι) S) := inferInstance
  haveI : Nonempty (Fin l) := ⟨⟨0, hlpos⟩⟩
  have h1 : ∀ (j : Fin l) (x : EuclideanSpace ℝ ι),
      |m j + x (p j)| ^ l ≤ 2 ^ (l - 1) * (r ^ l + |x (p j)| ^ l) := by
    intro j x
    calc |m j + x (p j)| ^ l ≤ (r + |x (p j)|) ^ l := by
          gcongr
          exact (abs_add_le _ _).trans (by linarith [hm j])
      _ ≤ _ := add_pow_le (by linarith) (abs_nonneg _) l
  have h2 : ∀ j : Fin l, Integrable (fun x : EuclideanSpace ℝ ι => 2 ^ (l - 1) * (r ^ l + |x (p j)| ^ l))
      (multivariateGaussian 0 S) := fun j =>
    ((integrable_const (r ^ l)).add (Lib.Gaussian.integrable_abs_pow hM hS (p j) hlpos)).const_mul _
  have hj : ∀ j : Fin l, Integrable (fun x : EuclideanSpace ℝ ι => |m j + x (p j)| ^ l)
      (multivariateGaussian 0 S) := fun j =>
    Integrable.mono' (h2 j) (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact h1 j x)
  have hbound : ∀ j : Fin l, ∫ x : EuclideanSpace ℝ ι, |m j + x (p j)| ^ l ∂(multivariateGaussian 0 S) ≤
      2 ^ (l - 1) * (1 + c) * (r + C0) ^ l := by
    intro j
    have h3 := integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity) (h2 j)
      (Filter.Eventually.of_forall (h1 j))
    rw [integral_const_mul, integral_add (integrable_const _) (Lib.Gaussian.integrable_abs_pow hM hS (p j) hlpos),
      integral_const, Lib.Gaussian.integral_abs_pow hM hS (p j) hlpos] at h3
    simp only [probReal_univ, smul_eq_mul, one_mul] at h3
    refine h3.trans ?_
    have hSp : 0 ≤ S (p j) (p j) := hS.diag_nonneg
    have hpow : S (p j) (p j) ^ ((l : ℝ) / 2) ≤ C0 ^ l := by
      calc S (p j) (p j) ^ ((l : ℝ) / 2) ≤ C0 ^ ((l : ℝ) / 2) :=
            Real.rpow_le_rpow hSp (hSC j) (by positivity)
        _ ≤ C0 ^ (l : ℝ) := Real.rpow_le_rpow_of_exponent_le hC0 (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
        _ = C0 ^ l := Real.rpow_natCast _ _
    have hrl : r ^ l ≤ (r + C0) ^ l := by gcongr; linarith
    have hCl : C0 ^ l ≤ (r + C0) ^ l := by gcongr; linarith
    have : r ^ l + S (p j) (p j) ^ ((l : ℝ) / 2) * c ≤ (1 + c) * (r + C0) ^ l := by
      calc r ^ l + S (p j) (p j) ^ ((l : ℝ) / 2) * c ≤ r ^ l + C0 ^ l * c := by gcongr
        _ ≤ (r + C0) ^ l + c * (r + C0) ^ l := by nlinarith
        _ = _ := by ring
    calc 2 ^ (l - 1) * (r ^ l + S (p j) (p j) ^ ((l : ℝ) / 2) * c)
        ≤ 2 ^ (l - 1) * ((1 + c) * (r + C0) ^ l) := by gcongr
      _ = _ := by ring
  have hsum : Integrable (fun x : EuclideanSpace ℝ ι => ∑ j, |m j + x (p j)| ^ l)
      (multivariateGaussian 0 S) := integrable_finsetSum _ fun j _ => hj j
  calc ∫ x : EuclideanSpace ℝ ι, |∏ i, (m i + x (p i))| ∂(multivariateGaussian 0 S)
      ≤ ∫ x : EuclideanSpace ℝ ι, ∑ j, |m j + x (p j)| ^ l ∂(multivariateGaussian 0 S) := by
        refine integral_mono (integrable_prod_shift hM hS m p).abs hsum fun x => ?_
        have := Lib.Gaussian.abs_prod_le_sum_pow (Finset.univ : Finset (Fin l)) (fun j => m j + x (p j))
          Finset.univ_nonempty
        simpa using this
    _ = ∑ j, ∫ x : EuclideanSpace ℝ ι, |m j + x (p j)| ^ l ∂(multivariateGaussian 0 S) := by
        exact integral_finsetSum _ fun j _ => hj j
    _ ≤ ∑ _j : Fin l, 2 ^ (l - 1) * (1 + c) * (r + C0) ^ l := Finset.sum_le_sum fun j _ => hbound j
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, crudeK]
        ring

end YMFlow.M1.GaussCompare
