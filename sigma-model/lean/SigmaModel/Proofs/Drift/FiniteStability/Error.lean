module

public import SigmaModel.Proofs.Drift.FiniteStability.Gaussian
public import SigmaModel.Proofs.Bg.Gauss.Measure.PolynomialMoment
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# DriftFiniteStability, L2476–L2484. Polynomial errors in integrated log coefficients.

The polynomial evaluation and pinned growth estimates are adapted from this repository's
`SigmaModel/Proofs/Drift/Finite/PinnedMoments.lean`.
The exponential absorption estimate is copied from this repository's
`SigmaModel/Proofs/Drift/FiniteExpansion/Winding.lean`.
-/

public section

open Finset MeasureTheory MvPolynomial ProbabilityTheory Filter
open scoped Topology

namespace SigmaModel.DriftFiniteStabilityAux

noncomputable section

private theorem monomial_eval_bound {ι : Type} [Fintype ι] (z : ι → ℝ)
    (a : ι →₀ ℕ) (c : ℝ) {q : ℕ} (ha : a.degree ≤ q) :
    |(monomial a c).eval z| ≤ |c| * (1 + ‖z‖) ^ q := by
  classical
  rw [eval_monomial, abs_mul, Finsupp.prod, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left (?_ : _ ≤ (1 + ‖z‖) ^ q) (abs_nonneg _)
  simp only [abs_pow]
  calc
    _ ≤ ∏ i ∈ a.support, (1 + ‖z‖) ^ a i := by
      refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
      rw [← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm z i).trans (by linarith)) _
    _ = (1 + ‖z‖) ^ a.degree := (prod_pow_eq_pow_sum ..)
    _ ≤ _ := pow_le_pow_right₀ (by linarith [norm_nonneg z]) ha

private theorem polynomial_norm_nonneg {ι : Type} (p : MvPolynomial ι ℝ) :
    0 ≤ driftPolynomialNorm p :=
  sum_nonneg fun _ _ => abs_nonneg _

private theorem polynomial_eval_bound {ι : Type} [Fintype ι] (z : ι → ℝ)
    (p : MvPolynomial ι ℝ) {q : ℕ} (hp : p.totalDegree ≤ q) :
    |p.eval z| ≤ driftPolynomialNorm p * (1 + ‖z‖) ^ q := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (abs_sum_le_sum_abs ..).trans ?_
  unfold driftPolynomialNorm
  rw [sum_mul]
  exact sum_le_sum fun a ha => monomial_eval_bound z a _ ((le_totalDegree ha).trans hp)
private theorem pinned_card_bound {s d : ℕ} [NeZero s] :
    (Fintype.card ({x : Site s s // x ≠ 0} × Fin d) : ℝ) ≤ (d : ℝ) * (s : ℝ) ^ 2 := by
  classical
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_comm (d : ℝ), ← Nat.cast_pow]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  simp [Site, pow_two]

private theorem euclidean_pinned_growth (d r : ℕ) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (s : ℕ) [NeZero s], 3 ≤ s →
      ∀ (S : Matrix ({x : Site s s // x ≠ 0} × Fin d)
          ({x : Site s s // x ≠ 0} × Fin d) ℝ),
        S.PosSemidef → (∀ x, S x x ≤ C₀ * (s : ℝ) ^ 4) →
        Integrable (fun z => (1 + ‖z‖) ^ r) (multivariateGaussian 0 S) ∧
        (∫ z, (1 + ‖z‖) ^ r ∂multivariateGaussian 0 S) ≤ B * (s : ℝ) ^ (4 * r) := by
  obtain ⟨B, hB, hmoment⟩ := Bg.GaussianPolynomialMoment.proof r
  refine ⟨B * (1 + (d : ℝ)) ^ r * (1 + Real.sqrt C₀) ^ r, by positivity, ?_⟩
  intro s _ hs S hS hdiag
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hs2 : 1 ≤ (s : ℝ) ^ 2 := one_le_pow₀ hs'
  have hcard := pinned_card_bound (s := s) (d := d)
  have hc : 1 + (Fintype.card ({x : Site s s // x ≠ 0} × Fin d) : ℝ) ≤
      (1 + (d : ℝ)) * (s : ℝ) ^ 2 := by linarith
  have hσ : Real.sqrt (C₀ * (s : ℝ) ^ 4) = Real.sqrt C₀ * (s : ℝ) ^ 2 := by
    rw [show (s : ℝ) ^ 4 = ((s : ℝ) ^ 2) ^ 2 by ring,
      Real.sqrt_mul hC₀.le, Real.sqrt_sq (sq_nonneg _)]
  have hv : 1 + Real.sqrt (C₀ * (s : ℝ) ^ 4) ≤
      (1 + Real.sqrt C₀) * (s : ℝ) ^ 2 := by rw [hσ]; linarith
  obtain ⟨hi, hm⟩ := hmoment S (C₀ * (s : ℝ) ^ 4) hS (by positivity) hdiag
  refine ⟨hi, hm.trans ?_⟩
  calc
    _ ≤ B * (((1 + (d : ℝ)) * (s : ℝ) ^ 2) ^ r) *
        (((1 + Real.sqrt C₀) * (s : ℝ) ^ 2) ^ r) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc r) hB.le)
        (pow_le_pow_left₀ (by positivity) hv r) (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow, mul_pow, show 4 * r = 2 * r + 2 * r by omega, pow_add, pow_mul]
      ring

/-- Polynomial factors from the number of sites or from pinned moments
can be absorbed by halving the exponential rate. -/
private theorem absorb_power (b : ℝ) (hb : 0 < b) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ,
      (s : ℝ) ^ k * Real.exp (-b * s) ≤ C * Real.exp (-(b / 2) * s) := by
  have h : Tendsto (fun s : ℕ => (s : ℝ) ^ k * Real.exp (-(b / 2) * s)) atTop (𝓝 0) := by
    change Tendsto ((fun x : ℝ => x ^ k * Real.exp (-(b / 2) * x)) ∘
      (Nat.cast : ℕ → ℝ)) atTop (𝓝 0)
    simpa only [Real.rpow_natCast] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) (b / 2)
        (half_pos hb)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h 1 zero_lt_one
  let C := 1 + ∑ i ∈ Finset.range N, (i : ℝ) ^ k * Real.exp (-(b / 2) * i)
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  refine ⟨C, zero_lt_one.trans_le hC, fun s => ?_⟩
  have hbound : (s : ℝ) ^ k * Real.exp (-(b / 2) * s) ≤ C := by
    by_cases hNs : N ≤ s
    · have hdist := hN s hNs
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      exact hdist.le.trans hC
    · have hsum := Finset.single_le_sum
        (s := Finset.range N) (f := fun i : ℕ => (i : ℝ) ^ k * Real.exp (-(b / 2) * i))
        (fun _ _ => by positivity) (Finset.mem_range.mpr (lt_of_not_ge hNs))
      exact hsum.trans (le_add_of_nonneg_left zero_le_one)
  have hsplit : -b * (s : ℝ) = -(b / 2) * s + -(b / 2) * s := by ring
  rw [hsplit, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le

private theorem pinned_moment_bound (d r : ℕ) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ (s : ℕ) [NeZero s], 3 ≤ s →
      ∀ (S : Matrix (DriftFinitePin s d) (DriftFinitePin s d) ℝ),
        S.PosSemidef → (∀ x, S x x ≤ C₀ * (s : ℝ) ^ 4) →
        let μ := Bg.gaussianCoords 0 S
        Integrable (fun z => (1 + ‖z‖) ^ r) μ ∧
        (∫ z, (1 + ‖z‖) ^ r ∂μ) ≤ B * (s : ℝ) ^ (4 * r) := by
  obtain ⟨B, hB, hb⟩ := euclidean_pinned_growth d r C₀ hC₀
  refine ⟨max 1 B, le_max_left _ _, fun s _ hs S hS hd => ?_⟩
  obtain ⟨hi, hm⟩ := hb s hs S hS hd
  intro μ
  let ν := multivariateGaussian 0 S
  have hmap : μ = ν.map WithLp.ofLp := rfl
  have hmapp : Measurable (WithLp.ofLp : EuclideanSpace ℝ (DriftFinitePin s d) →
      DriftFinitePin s d → ℝ) := (PiLp.continuous_ofLp 2 _).measurable
  have hc : Continuous (fun z : DriftFinitePin s d → ℝ => (1 + ‖z‖) ^ r) := by fun_prop
  rw [hmap, integrable_map_measure hc.aestronglyMeasurable hmapp.aemeasurable,
    integral_map hmapp.aemeasurable hc.aestronglyMeasurable]
  have hmaj (w : EuclideanSpace ℝ (DriftFinitePin s d)) :
      ‖(1 + ‖w.ofLp‖) ^ r‖ ≤ (1 + ‖w‖) ^ r := by
    rw [Real.norm_of_nonneg (by positivity)]
    have hn : ‖w.ofLp‖ ≤ ‖w‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (PiLp.norm_apply_le w)
    gcongr
  refine ⟨hi.mono' (hc.measurable.comp hmapp).aestronglyMeasurable (ae_of_all _ hmaj), ?_⟩
  calc
    _ ≤ ‖∫ w, (1 + ‖w.ofLp‖) ^ r ∂ν‖ := le_abs_self _
    _ ≤ ∫ w, (1 + ‖w‖) ^ r ∂ν := norm_integral_le_of_norm_le hi (ae_of_all _ hmaj)
    _ ≤ B * (s : ℝ) ^ (4 * r) := hm
    _ ≤ _ := by gcongr; exact le_max_right _ _

private theorem mean_bound {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ)
    (S : Matrix ι ι ℝ) (M : ℝ)
    (hi : Integrable (fun z => (1 + ‖z‖) ^ (2 * m)) (Bg.gaussianCoords 0 S))
    (hm : (∫ z, (1 + ‖z‖) ^ (2 * m) ∂Bg.gaussianCoords 0 S) ≤ M)
    (p : MvPolynomial ι ℝ) (hp : p.totalDegree ≤ m) :
    |polyMean S p| ≤ M * driftPolynomialNorm p := by
  rw [polyMean_apply]
  have hn := polynomial_norm_nonneg p
  calc
    _ ≤ ∫ z, driftPolynomialNorm p * (1 + ‖z‖) ^ (2 * m) ∂Bg.gaussianCoords 0 S := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le (hi.const_mul _)
      apply ae_of_all
      intro z
      rw [Real.norm_eq_abs]
      exact (polynomial_eval_bound z p hp).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (by omega)) hn)
    _ = _ := integral_const_mul _ _
    _ ≤ M * driftPolynomialNorm p := by rw [mul_comm M]; gcongr

private theorem mean_mul_bound {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ)
    (S : Matrix ι ι ℝ) (M : ℝ)
    (hi : Integrable (fun z => (1 + ‖z‖) ^ (2 * m)) (Bg.gaussianCoords 0 S))
    (hm : (∫ z, (1 + ‖z‖) ^ (2 * m) ∂Bg.gaussianCoords 0 S) ≤ M)
    (p q : MvPolynomial ι ℝ) (hp : p.totalDegree ≤ m) (hq : q.totalDegree ≤ m) :
    |polyMean S (p * q)| ≤ M * driftPolynomialNorm p * driftPolynomialNorm q := by
  rw [polyMean_apply]
  calc
    _ ≤ ∫ z, (driftPolynomialNorm p * driftPolynomialNorm q) *
        (1 + ‖z‖) ^ (2 * m) ∂Bg.gaussianCoords 0 S := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le (hi.const_mul _)
      apply ae_of_all
      intro z
      rw [Real.norm_eq_abs, eval_mul, abs_mul]
      calc
        _ ≤ (driftPolynomialNorm p * (1 + ‖z‖) ^ m) *
            (driftPolynomialNorm q * (1 + ‖z‖) ^ m) :=
          mul_le_mul (polynomial_eval_bound z p hp) (polynomial_eval_bound z q hq)
            (abs_nonneg _) (mul_nonneg (polynomial_norm_nonneg _) (by positivity))
        _ = _ := by rw [pow_mul']; ring
    _ = _ := integral_const_mul _ _
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hm
        (mul_nonneg (polynomial_norm_nonneg p) (polynomial_norm_nonneg q))
      linarith only [h]

private theorem scalar_log_error {M P K E δ A R S AR RR : ℝ}
    (hM : 1 ≤ M) (hP : 1 ≤ P) (hK : 0 ≤ K) (hE : 0 ≤ E) (hδ : 0 ≤ δ)
    (hδE : δ ≤ E) (hA : |A| ≤ M * (K * P)) (hR : |R| ≤ M * δ)
    (hS : |S| ≤ M * δ) (hAR : |AR| ≤ M * (K * P) * δ)
    (hRR : |RR| ≤ M * δ * δ) :
    |-R| + |-S + AR + RR / 2 - A * R - R ^ 2 / 2| ≤
      (2 + 2 * K + E) * M ^ 2 * P * δ := by
  have hM0 : 0 ≤ M := by linarith
  have hP0 : 0 ≤ P := by linarith
  have hlin : M * δ ≤ M ^ 2 * P * δ := by
    apply mul_le_mul_of_nonneg_right _ hδ
    exact (le_self_pow₀ hM (by norm_num)).trans (le_mul_of_one_le_right (sq_nonneg _) hP)
  have har : |AR| ≤ K * (M ^ 2 * P * δ) := by
    calc
      _ ≤ M * (K * P) * δ := hAR
      _ = K * (M * P * δ) := by ring
      _ ≤ _ := by gcongr; exact le_self_pow₀ hM (by norm_num)
  have har' : |A * R| ≤ K * (M ^ 2 * P * δ) := by
    rw [abs_mul]
    calc
      _ ≤ (M * (K * P)) * (M * δ) := mul_le_mul hA hR (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hr2 : |R ^ 2| ≤ E * (M ^ 2 * P * δ) := by
    rw [abs_pow]
    calc
      _ ≤ (M * δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hR 2
      _ = δ * (M ^ 2 * δ) := by ring
      _ ≤ E * (M ^ 2 * P * δ) := by
        apply mul_le_mul hδE _ (by positivity) hE
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) hP) hδ
  have hrr : |RR| ≤ E * (M ^ 2 * P * δ) := by
    calc
      _ ≤ M * δ * δ := hRR
      _ = δ * (M * δ) := by ring
      _ ≤ _ := mul_le_mul hδE hlin (by positivity) hE
  rw [abs_neg]
  have h := abs_sub (-S + AR + RR / 2 - A * R) (R ^ 2 / 2)
  have h' := abs_sub (-S + AR + RR / 2) (A * R)
  have h'' := abs_add_le (-S + AR) (RR / 2)
  have h''' := abs_add_le (-S) AR
  rw [abs_neg] at h'''
  rw [abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] at h h''
  linarith only [h, h', h'', h''', hR.trans hlin, hS.trans hlin, har, har', hr2, hrr]

theorem polynomial_log_stability (d q : ℕ) (C₀ K E c : ℝ)
    (hC₀ : 0 < C₀) (hK : 0 ≤ K) (hE : 0 < E) (hc : 0 < c) :
    ∃ C c' : ℝ, 0 < C ∧ 0 < c' ∧
      ∀ (s : ℕ) [NeZero s], 3 ≤ s →
      ∀ (S : Matrix (DriftFinitePin s d) (DriftFinitePin s d) ℝ),
        S.PosSemidef → (∀ x, S x x ≤ C₀ * (s : ℝ) ^ 4) →
        ∀ (A Y R Z : MvPolynomial (DriftFinitePin s d) ℝ),
          A.totalDegree ≤ q → driftPolynomialNorm A ≤ K * (s : ℝ) ^ q →
          R.totalDegree ≤ 6 → Z.totalDegree ≤ 6 →
          driftPolynomialNorm R + driftPolynomialNorm Z ≤ E * Real.exp (-c * s) →
          let μ := Bg.gaussianCoords 0 S
          let B := driftFiniteLogCoeffs μ (fun z => (A + R).eval z) (fun z => (Y + Z).eval z)
          let D := driftFiniteLogCoeffs μ (fun z => A.eval z) (fun z => Y.eval z)
          |B.1 - D.1| + |B.2 - D.2| ≤ C * Real.exp (-c' * s) := by
  let m := max q 6
  let a := 4 * (2 * m)
  obtain ⟨B, hB, hb⟩ := pinned_moment_bound d (2 * m) C₀ hC₀
  obtain ⟨J, hJ, hj⟩ := absorb_power c hc (2 * a + q)
  refine ⟨(2 + 2 * K + E) * B ^ 2 * E * J, c / 2, by positivity, by positivity, ?_⟩
  intro s _ hs S hS hd A Y R Z hA hAn hR hZ hRZ μ L D
  let M := B * (s : ℝ) ^ a
  let P := (s : ℝ) ^ q
  let δ := E * Real.exp (-c * s)
  let F := polyMean S
  have hs₁ : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hs₁)
  have hP : 1 ≤ P := one_le_pow₀ hs₁
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδE : δ ≤ E := mul_le_of_le_one_right hE.le (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Nat.cast_nonneg _)))
  have hRn : driftPolynomialNorm R ≤ δ := by linarith [polynomial_norm_nonneg Z]
  have hZn : driftPolynomialNorm Z ≤ δ := by linarith [polynomial_norm_nonneg R]
  obtain ⟨hi, hm⟩ := hb s hs S hS hd
  have hA' : A.totalDegree ≤ m := hA.trans (le_max_left _ _)
  have hR' : R.totalDegree ≤ m := hR.trans (le_max_right _ _)
  have hZ' : Z.totalDegree ≤ m := hZ.trans (le_max_right _ _)
  have hMean (p : MvPolynomial (DriftFinitePin s d) ℝ) (hp : p.totalDegree ≤ m) :=
    mean_bound m S M hi hm p hp
  have hMul (p q : MvPolynomial (DriftFinitePin s d) ℝ)
      (hp : p.totalDegree ≤ m) (hq : q.totalDegree ≤ m) :=
    mean_mul_bound m S M hi hm p q hp hq
  have ha : |F A| ≤ M * (K * P) := (hMean A hA').trans (by gcongr)
  have hr : |F R| ≤ M * δ := (hMean R hR').trans (by gcongr)
  have hz : |F Z| ≤ M * δ := (hMean Z hZ').trans (by gcongr)
  have hRn₀ := polynomial_norm_nonneg R
  have har : |F (A * R)| ≤ M * (K * P) * δ := (hMul A R hA' hR').trans (by gcongr)
  have hrr : |F (R * R)| ≤ M * δ * δ := (hMul R R hR' hR').trans (by gcongr)
  have he : (A + R) ^ 2 = A ^ 2 + (2 : ℝ) • (A * R) + R * R := by
    simp only [Algebra.smul_def, map_ofNat]
    ring
  have hdiff : |L.1 - D.1| + |L.2 - D.2| =
      |-F R| + |-F Z + F (A * R) + F (R * R) / 2 - F A * F R - (F R) ^ 2 / 2| := by
    dsimp only [L, D, μ]
    rw [logCoeffs_polynomials, logCoeffs_polynomials, he]
    simp only [map_add, LinearMap.map_smul, smul_eq_mul]
    congr 1 <;> congr 1 <;> ring
  rw [hdiff]
  calc
    _ ≤ (2 + 2 * K + E) * M ^ 2 * P * δ :=
      scalar_log_error hM hP hK hE.le hδ hδE ha hr hz har hrr
    _ = (2 + 2 * K + E) * B ^ 2 * E *
        ((s : ℝ) ^ (2 * a + q) * Real.exp (-c * s)) := by
      dsimp [M, P, δ]
      rw [pow_add, pow_mul, mul_pow]
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (hj s) (by positivity :
        0 ≤ (2 + 2 * K + E) * B ^ 2 * E)
      linarith only [h]

end

end SigmaModel.DriftFiniteStabilityAux

