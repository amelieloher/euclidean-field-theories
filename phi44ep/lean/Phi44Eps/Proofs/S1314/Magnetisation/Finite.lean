module

public import Phi44Eps.Defs.S5.Moments
import Phi44Eps.Proofs.Foundations.FerroLaw.Derivative
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.S1314.LeeYang.Finite
import Phi44Eps.Proofs.S1314.UniformField.Monotone
import Phi44Eps.Proofs.S5.Field.Derivatives
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Phi44Eps.Proofs.S5.ThirdCumulant.Formula
import Phi44Eps.Proofs.S5.ThirdCumulant.GHS
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Probability.Moments.Covariance

/-!
# The mean of a spin along a line of interactions

Paper `paper/phi44eps.tex`, lines 4671–4681, for a finite ferromagnet in a uniform field `h > 0`. The interaction is `J - sD` with a symmetric matrix `D ≥ 0`. The derivative of `E[φ(x)]` in `s` is
`-½ ∑_{y,z} D(y,z) cov(φ(x), φ(y)φ(z))`. The covariances are nonnegative, and since the third cumulants are at most zero, they are at most `E[φ(y)] G(x,z) + E[φ(z)] G(x,y)`.

* `cov_pair_nonneg`, `cov_pair_le`: these two bounds.
* `sum_cov_le`: `∑_y G(x,y) ≤ E[φ(x)]/h`, since `E[φ(x)]/h` does not increase in `h`.
* `hasDerivAt_mean_line`: if all means are equal to `m` and all row sums of `D` to `d`, then the derivative of the mean is between `-(d/h)m²` and `0`.
-/

public section

open Finset MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.CutMagnetisation

variable {X : Type} [Fintype X] {g : ℝ≥0∞} {b : ℝ} {J : Matrix X X ℝ}

private theorem expBounded_pair (y z : X) : ExpBounded fun φ : X → ℝ => φ y * φ z :=
  expBounded_mul (FieldCovariance.expBounded_apply y) (FieldCovariance.expBounded_apply z)

private theorem cov_pair_eq (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (x y z : X) :
    cov[fun φ => φ x, fun φ => φ y * φ z; ferroLaw g b J h] =
      ∫ φ, φ x * (φ y * φ z) ∂ferroLaw g b J h - (∫ φ, φ x ∂ferroLaw g b J h) * ∫ φ, φ y * φ z ∂ferroLaw g b J h :=
  covariance_ferroLaw hg b J h (continuous_apply x) (FieldCovariance.expBounded_apply x) (by fun_prop) (expBounded_pair y z)

theorem cov_pair_nonneg (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) {h : X → ℝ} (hh : ∀ x, 0 ≤ h x) (x y z : X) :
    0 ≤ cov[fun φ => φ x, fun φ => φ y * φ z; ferroLaw g b J h] := by
  have h1 := (griffithsInequalities_ferroLaw hgb.1 b hJ hh 1 2 (fun _ => x) ![y, z]).2
  simpa only [Fin.prod_univ_one, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, univ_unique, prod_singleton] using h1

/-- The third cumulants in a nonnegative field are at most zero: they are derivatives of the covariance in the field (line 960). -/
private theorem thirdCumulant_nonpos (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) {h : X → ℝ} (hh : ∀ x, 0 ≤ h x) (x y z : X) :
    jointCumulant (ferroLaw g b J h) ![fun φ => φ x, fun φ => φ y, fun φ => φ z] ≤ 0 := by
  classical
  have hd := (fieldDerivatives X g b J h (Pi.single z 1) hgb hJ.1).2.2 x y
  have e : linearSum univ (Pi.single z 1 : X → ℝ) = fun φ => φ z := by
    funext φ
    simp [linearSum, Pi.single_apply]
  rw [e] at hd
  have hs := hd.tendsto_slope_zero_right
  refine le_of_tendsto hs ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  have h1 (u : X) : 0 ≤ (t • (Pi.single z 1 : X → ℝ)) u := by
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> simp [ht.le]
  have h2 := (griffithsHurstSherman X g b J h (h + t • Pi.single z 1) hgb hJ hh fun u => le_add_of_nonneg_right (h1 u)).2.2 x y
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 ht).le (sub_nonpos.2 h2)

/-- `cov(φ(x), φ(y)φ(z)) ≤ E[φ(y)] G(x,z) + E[φ(z)] G(x,y)` in a nonnegative field (line 4675). -/
theorem cov_pair_le (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) {h : X → ℝ} (hh : ∀ x, 0 ≤ h x) (x y z : X) :
    cov[fun φ => φ x, fun φ => φ y * φ z; ferroLaw g b J h] ≤
      fieldMean (ferroLaw g b J h) y * fieldCov (ferroLaw g b J h) x z + fieldMean (ferroLaw g b J h) z * fieldCov (ferroLaw g b J h) x y := by
  have h1 := thirdCumulant_nonpos hgb hJ hh x y z
  rw [ThirdCumulant.jointCumulant_fin_three] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
  have hc (u : X) : Continuous fun φ : X → ℝ => φ u := continuous_apply u
  have hb (u : X) := FieldCovariance.expBounded_apply (X := X) u
  rw [cov_pair_eq hgb.1, fieldCov, fieldCov,
    covariance_ferroLaw hgb.1 b J h (hc x) (hb x) (hc z) (hb z), covariance_ferroLaw hgb.1 b J h (hc x) (hb x) (hc y) (hb y)]
  simp only [fieldMean, ← mul_assoc]
  linarith only [h1]

/-- `∑_y G(x,y) ≤ E[φ(x)]/h` in the uniform field `h > 0`. -/
theorem sum_cov_le (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) {h : ℝ} (hh : 0 < h) (x : X) :
    ∑ y, fieldCov (ferroLaw g b J fun _ => h) x y ≤ fieldMean (ferroLaw g b J fun _ => h) x / h := by
  have hd := (UniformField.hasDerivAt_finiteMean hgb hJ.1 x h).tendsto_slope.mono_left (nhdsWithin_mono h (fun s (hs : h < s) => hs.ne') : 𝓝[>] h ≤ 𝓝[≠] h)
  refine le_of_tendsto hd ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs : h < s := hs
  have h1 := UniformField.finiteMean_div_le hgb hJ x hh hs.le
  rw [div_le_iff₀ (hh.trans hs)] at h1
  rw [slope_def_field, div_le_iff₀ (sub_pos.2 hs), mul_sub, div_mul_cancel₀ _ hh.ne']
  exact sub_le_sub_right h1 _

/-- The covariance of a spin with the quadratic form of `-D`. -/
private theorem cov_exponent (hg : 0 < g) (b : ℝ) (J D : Matrix X X ℝ) (h : X → ℝ) (x : X) :
    cov[fun φ => φ x, ferroExponent (-D) 0; ferroLaw g b J h] =
      -(1 / 2) * ∑ y, ∑ z, D y z * cov[fun φ => φ x, fun φ => φ y * φ z; ferroLaw g b J h] := by
  have hP := isProbabilityMeasure_ferroLaw hg b J h
  have hi (y z : X) : Integrable (fun φ : X → ℝ => φ y * φ z) (ferroLaw g b J h) :=
    integrable_ferroLaw hg b J h (by fun_prop) (expBounded_pair y z)
  have hi' (y z : X) : Integrable (fun φ : X → ℝ => φ x * (φ y * φ z)) (ferroLaw g b J h) :=
    integrable_ferroLaw hg b J h (by fun_prop) (expBounded_mul (FieldCovariance.expBounded_apply x) (expBounded_pair y z))
  have e (φ : X → ℝ) : ferroExponent (-D) 0 φ = ∑ y, ∑ z, -(1 / 2) * D y z * (φ y * φ z) := by
    simp only [ferroExponent, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, sum_div, Matrix.neg_apply]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
  have hx := FieldCovariance.expBounded_apply (X := X) x
  rw [covariance_ferroLaw hg b J h (continuous_apply x) hx (continuous_ferroExponent _ _) (expBounded_ferroExponent _ _)]
  have h1 : ∫ φ, ferroExponent (-D) 0 φ ∂ferroLaw g b J h = ∑ y, ∑ z, -(1 / 2) * D y z * ∫ φ, φ y * φ z ∂ferroLaw g b J h := by
    simp only [e]
    rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun z _ => (hi y z).const_mul _]
    refine sum_congr rfl fun y _ => ?_
    rw [integral_finsetSum _ fun z _ => (hi y z).const_mul _]
    exact sum_congr rfl fun z _ => integral_const_mul _ _
  have h2 : ∫ φ, φ x * ferroExponent (-D) 0 φ ∂ferroLaw g b J h = ∑ y, ∑ z, -(1 / 2) * D y z * ∫ φ, φ x * (φ y * φ z) ∂ferroLaw g b J h := by
    have e' (φ : X → ℝ) : φ x * ferroExponent (-D) 0 φ = ∑ y, ∑ z, -(1 / 2) * D y z * (φ x * (φ y * φ z)) := by
      simp only [e, mul_sum]
      exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
    simp only [e']
    rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun z _ => (hi' y z).const_mul _]
    refine sum_congr rfl fun y _ => ?_
    rw [integral_finsetSum _ fun z _ => (hi' y z).const_mul _]
    exact sum_congr rfl fun z _ => integral_const_mul _ _
  rw [h1, h2, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [cov_pair_eq hg]
  ring

/-- The derivative of the mean along the line `J - sD` of interactions, if all means are `m` and all row sums of `D` are `d` (lines 4675–4680). -/
theorem hasDerivAt_mean_line (hgb : IsFerroParam g b) {M : ℝ → Matrix X X ℝ} {D : Matrix X X ℝ} {s : ℝ} (hM : ∀ y z, HasDerivAt (fun s => M s y z) (-D y z) s)
    (hJ : IsFerromagnetic (M s)) (hD : ∀ y z, 0 ≤ D y z) (hDs : D.IsSymm) {d : ℝ} (hd : ∀ y, ∑ z, D y z = d) {h m : ℝ} (hh : 0 < h) (x : X)
    (hm : ∀ y, fieldMean (ferroLaw g b (M s) fun _ => h) y = m) :
    ∃ m' : ℝ, HasDerivAt (fun s => fieldMean (ferroLaw g b (M s) fun _ => h) x) m' s ∧ m' ≤ 0 ∧ -(d / h * m ^ 2) ≤ m' := by
  have h1 := ferroLawDerivative X g b M (fun _ _ => h) (-D) 0 s hgb hM (fun _ => hasDerivAt_const _ _) (fun φ => φ x) (continuous_apply x)
    (FieldCovariance.expBounded_apply x)
  rw [cov_exponent hgb.1] at h1
  have h0 : ∀ _ : X, (0 : ℝ) ≤ h := fun _ => hh.le
  have hm0 : 0 ≤ m := (hm x) ▸ UniformLeeYang.fieldMean_nonneg hgb hJ x hh.le
  have hd0 : 0 ≤ d := (hd x) ▸ sum_nonneg fun z _ => hD x z
  refine ⟨_, h1, ?_, ?_⟩
  · have := sum_nonneg fun y (_ : y ∈ univ) => sum_nonneg fun z (_ : z ∈ univ) => mul_nonneg (hD y z) (cov_pair_nonneg hgb hJ h0 x y z)
    linarith only [this]
  · have hG := sum_cov_le hgb hJ hh x
    rw [hm] at hG
    have h2 : ∑ y, ∑ z, D y z * cov[fun φ => φ x, fun φ => φ y * φ z; ferroLaw g b (M s) fun _ => h] ≤
        2 * (d * m * ∑ y, fieldCov (ferroLaw g b (M s) fun _ => h) x y) := by
      calc _ ≤ ∑ y, ∑ z, D y z * (m * fieldCov (ferroLaw g b (M s) fun _ => h) x z + m * fieldCov (ferroLaw g b (M s) fun _ => h) x y) := by
            refine sum_le_sum fun y _ => sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hD y z)
            have := cov_pair_le hgb hJ h0 x y z
            rwa [hm, hm] at this
        _ = ∑ z, (∑ y, D z y) * (m * fieldCov (ferroLaw g b (M s) fun _ => h) x z) + ∑ y, (∑ z, D y z) * (m * fieldCov (ferroLaw g b (M s) fun _ => h) x y) := by
            simp only [mul_add, sum_add_distrib, sum_mul]
            rw [sum_comm]
            simp only [hDs.apply]
        _ = _ := by
            simp only [hd, ← mul_sum]
            ring
    have h3 : d * m * ∑ y, fieldCov (ferroLaw g b (M s) fun _ => h) x y ≤ d * m * (m / h) := mul_le_mul_of_nonneg_left hG (mul_nonneg hd0 hm0)
    have h4 : d / h * m ^ 2 = d * m * (m / h) := by ring
    rw [h4]
    linarith only [h2, h3]

end Phi44Eps.Proofs.CutMagnetisation
