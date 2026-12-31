module

public import Phi44Eps.Proofs.Foundations.MatrixResolvent.Diagonal
public import Phi44Eps.Proofs.Foundations.Semigroup.Yosida
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The resolvent of a contraction semigroup with a matrix

Let `T` be a semigroup of contractions of a real Hilbert space with the normalised resolvents `R κ = κ (κ - 𝓛)⁻¹`, and `S` a symmetric matrix with `a ≤ S ≤ 1`, `a > 0`. In a basis of eigenvectors of `S`
the vector `∫₀^∞ e^{-tS} e^{t𝓛} g dt` has the components `s⁻¹ R s ĝ`, and the resolvent identity gives `s⁻¹ R s ĝ = R 1 ((1-s) s⁻¹ R s ĝ + ĝ)` (paper `paper/phi44eps.tex`, lines 8316–8343).
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.MatrixResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A strongly continuous family `T t`, `t ≥ 0`, of linear contractions whose Laplace transforms are the normalised resolvents `R κ`. -/
structure IsSemigroupOf (T : ℝ → H → H) (R : ℝ → H →L[ℝ] H) : Prop where
  family : Semigroup.IsResolventFamily R
  map_add : ∀ t, 0 ≤ t → ∀ f g, T t (f + g) = T t f + T t g
  map_smul : ∀ t, 0 ≤ t → ∀ (c : ℝ) f, T t (c • f) = c • T t f
  norm_le : ∀ t, 0 ≤ t → ∀ f, ‖T t f‖ ≤ ‖f‖
  cont : ∀ f, ContinuousOn (fun t => T t f) (Ici 0)
  laplace : ∀ κ, 0 < κ → ∀ f, R κ f = ∫ t in Ioi (0 : ℝ), (κ * Real.exp (-κ * t)) • T t f

namespace IsSemigroupOf

variable {T : ℝ → H → H} {R : ℝ → H →L[ℝ] H} (hT : IsSemigroupOf T R)

include hT

theorem map_sum {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 ≤ t) (c : ι → ℝ) (g : ι → H) : T t (∑ y, c y • g y) = ∑ y, c y • T t (g y) := by
  let L : H →ₗ[ℝ] H := { toFun := T t, map_add' := hT.map_add t ht, map_smul' := hT.map_smul t ht }
  change L _ = ∑ y, c y • L (g y)
  simp only [_root_.map_sum, _root_.map_smul]

theorem integrableOn {s : ℝ} (hs : 0 < s) (f : H) : IntegrableOn (fun t => Real.exp (-s * t) • T t f) (Ioi 0) := by
  have hc : ContinuousOn (fun t => Real.exp (-s * t) • T t f) (Ioi 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul ((hT.cont f).mono Ioi_subset_Ici_self)
  refine ((exp_neg_integrableOn_Ioi 0 hs).mul_const ‖f‖).mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
  exact mul_le_mul_of_nonneg_left (hT.norm_le t (le_of_lt ht) f) (Real.exp_pos _).le

theorem integral_eq {s : ℝ} (hs : 0 < s) (f : H) : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) • T t f = s⁻¹ • R s f := by
  rw [hT.laplace s hs]
  simp only [mul_smul]
  rw [integral_smul, inv_smul_smul₀ hs.ne']

omit hT in
theorem norm_inv_smul_le (hR : Semigroup.IsResolventFamily R) {s : ℝ} (hs : 0 < s) (f : H) : ‖s⁻¹ • R s f‖ ≤ s⁻¹ * ‖f‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)]
  exact mul_le_mul_of_nonneg_left (((R s).le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg f) (hR.norm_le s hs))) (inv_pos.2 hs).le

/-- For one eigenvalue: `w = s⁻¹ R s f` is the only solution of `w = R 1 (f + w - s w)`. -/
theorem scalar_iff {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (f w : H) : w = R 1 (f + w - s • w) ↔ w = s⁻¹ • R s f := by
  have hsol : s⁻¹ • R s f = R 1 (f + s⁻¹ • R s f - s • s⁻¹ • R s f) := by
    have h : s • R 1 f - (1 : ℝ) • R s f = (s - 1) • R 1 (R s f) := congrArg (fun A : H →L[ℝ] H => A f) (hT.family.identity 1 s one_pos hs)
    rw [one_smul] at h
    have h' : R s f = s • R 1 f - (s - 1) • R 1 (R s f) := by rw [← h, sub_sub_cancel]
    rw [smul_inv_smul₀ hs.ne', map_sub, _root_.map_add, _root_.map_smul]
    conv_lhs => rw [h']
    rw [smul_sub, inv_smul_smul₀ hs.ne', smul_smul, mul_sub, inv_mul_cancel₀ hs.ne', mul_one, sub_smul, one_smul]
    abel
  refine ⟨fun hw => ?_, fun hw => hw ▸ hsol⟩
  have hd : w - s⁻¹ • R s f = R 1 ((1 - s) • (w - s⁻¹ • R s f)) := by
    conv_lhs => rw [hw, hsol]
    rw [← map_sub]
    congr 1
    simp only [sub_smul, one_smul, smul_sub]
    abel
  have hn : ‖w - s⁻¹ • R s f‖ ≤ (1 - s) * ‖w - s⁻¹ • R s f‖ := by
    calc ‖w - s⁻¹ • R s f‖ = ‖R 1 ((1 - s) • (w - s⁻¹ • R s f))‖ := congrArg _ hd
      _ ≤ 1 * ‖(1 - s) • (w - s⁻¹ • R s f)‖ := (R 1).le_of_opNorm_le (hT.family.norm_le 1 one_pos) _
      _ = (1 - s) * ‖w - s⁻¹ • R s f‖ := by rw [one_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hs₁)]
  have h₀ : ‖w - s⁻¹ • R s f‖ ≤ 0 := by nlinarith [norm_nonneg (w - s⁻¹ • R s f)]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h₀)

/-- The triangle inequality `1 + (1 - s)/s = 1/s`. -/
theorem scalar_norm_le {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (f : H) : ‖f + s⁻¹ • R s f - s • s⁻¹ • R s f‖ ≤ s⁻¹ * ‖f‖ := by
  have e : f + s⁻¹ • R s f - s • s⁻¹ • R s f = f + (1 - s) • s⁻¹ • R s f := by rw [sub_smul, one_smul, add_sub_assoc]
  rw [e]
  calc ‖f + (1 - s) • s⁻¹ • R s f‖ ≤ ‖f‖ + (1 - s) * (s⁻¹ * ‖f‖) := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hs₁)]
        exact mul_le_mul_of_nonneg_left (norm_inv_smul_le hT.family hs f) (sub_nonneg.2 hs₁)
    _ = s⁻¹ * ‖f‖ := by
        field_simp
        ring

/-- The resolvent with a matrix: convergence, the equation that determines it, and the two bounds. -/
theorem matrix {Y : Type*} [Fintype Y] [DecidableEq Y] {S : Matrix Y Y ℝ} {a : ℝ} (ha : 0 < a) (h₀ : (S - a • (1 : Matrix Y Y ℝ)).PosSemidef) (h₁ : (1 - S).PosSemidef) (g w : Y → H)
    (hw : ∀ x, w x = ∫ t in Ioi (0 : ℝ), ∑ y, NormedSpace.exp (-t • S) x y • T t (g y)) :
    (∀ x, IntegrableOn (fun t : ℝ => ∑ y, NormedSpace.exp (-t • S) x y • T t (g y)) (Ioi 0)) ∧
    (∀ w' : Y → H, (∀ x, w' x = R 1 (g x + w' x - ∑ y, S x y • w' y)) ↔ w' = w) ∧
    ∑ x, ‖w x‖ ^ 2 ≤ a⁻¹ ^ 2 * ∑ x, ‖g x‖ ^ 2 ∧
    ∑ x, ‖g x + w x - ∑ y, S x y • w y‖ ^ 2 ≤ a⁻¹ ^ 2 * ∑ x, ‖g x‖ ^ 2 := by
  obtain ⟨V, s, hV, hs⟩ := exists_isDiagonalisation h₀ h₁
  have hs₀ (j : Y) : 0 < s j := ha.trans_le (hs j).1
  have hinv (j : Y) : (s j)⁻¹ ≤ a⁻¹ := inv_anti₀ ha (hs j).1
  let c : (Y → H) → Y → H := fun f j => ∑ y, V y j • f y
  have hc (f : Y → H) (x : Y) : ∑ j, V x j • c f j = f x := hV.sum_coord f x
  have hint (x : Y) : EqOn (fun t : ℝ => ∑ j, V x j • Real.exp (-s j * t) • T t (c g j)) (fun t : ℝ => ∑ y, NormedSpace.exp (-t • S) x y • T t (g y)) (Ioi 0) := fun t ht => by
    simp only [hV.sum_exp_smul, c, hT.map_sum (le_of_lt ht)]
  have hI (x : Y) (j : Y) : IntegrableOn (fun t : ℝ => V x j • Real.exp (-s j * t) • T t (c g j)) (Ioi 0) := (hT.integrableOn (hs₀ j) _).smul _
  have hw' (x : Y) : w x = ∑ j, V x j • (s j)⁻¹ • R (s j) (c g j) := by
    rw [hw, ← setIntegral_congr_fun measurableSet_Ioi (hint x), integral_finsetSum _ fun j _ => hI x j]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_smul, hT.integral_eq (hs₀ j)]
  -- the vector `f + w - S w` in coordinates
  have hB (f u : Y → H) (x : Y) : f x + u x - ∑ y, S x y • u y = ∑ j, V x j • (c f j + c u j - s j • c u j) := by
    rw [hV.sum_smul_eq]
    simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hc]
    rfl
  have hcw (j : Y) : c w j = (s j)⁻¹ • R (s j) (c g j) := by
    simp only [c, hw']
    exact hV.coord_sum _ j
  refine ⟨fun x => ?_, fun u => ?_, ?_, ?_⟩
  · exact (integrable_finsetSum _ fun j _ => hI x j).congr ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => hint x ht)
  · have key : (∀ x, u x = R 1 (g x + u x - ∑ y, S x y • u y)) ↔ ∀ j, c u j = R 1 (c g j + c u j - s j • c u j) := by
      constructor
      · intro hu j
        have hu' (x : Y) : u x = ∑ j, V x j • R 1 (c g j + c u j - s j • c u j) := by
          rw [hu x, hB, _root_.map_sum]
          simp only [_root_.map_smul]
        have e : c u j = ∑ x, V x j • ∑ k, V x k • R 1 (c g k + c u k - s k • c u k) := Finset.sum_congr rfl fun x _ => by rw [← hu' x]
        exact e.trans (hV.coord_sum _ j)
      · intro hu x
        rw [hB, _root_.map_sum]
        simp only [_root_.map_smul, ← hu, hc]
    rw [key]
    simp only [hT.scalar_iff (hs₀ _) (hs _).2]
    constructor
    · intro hu
      funext x
      rw [← hc u x, hw']
      simp only [hu]
    · rintro rfl j
      exact hcw j
  · simp only [hw']
    exact hV.sum_norm_sq_le g _ fun j => (norm_inv_smul_le hT.family (hs₀ j) _).trans (mul_le_mul_of_nonneg_right (hinv j) (norm_nonneg _))
  · simp only [hB, hcw]
    exact hV.sum_norm_sq_le g _ fun j => (hT.scalar_norm_le (hs₀ j) (hs j).2 _).trans (mul_le_mul_of_nonneg_right (hinv j) (norm_nonneg _))

end IsSemigroupOf

end Phi44Eps.Proofs.MatrixResolvent
