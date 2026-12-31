module

public import SigmaModel.Statements.Drift.Finite
public import SigmaModel.Proofs.Bg.Gauss.Measure.PolynomialMoment
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Topology.Algebra.MvPolynomial

/-! # DriftPinnedMoments, L2463–L2470 and L2476–L2484 -/

public section

open Finset MeasureTheory MvPolynomial ProbabilityTheory

namespace SigmaModel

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

private theorem radial_eval_bound {ι : Type} [Fintype ι] (z : ι → ℝ)
    (p : MvPolynomial ι ℝ) {q : ℕ} (hp : p.totalDegree ≤ q) :
    |∑ i, z i * (pderiv i p).eval z| ≤ (q : ℝ) * driftPolynomialNorm p * (1 + ‖z‖) ^ q := by
  classical
  have he : (∑ i, z i * (pderiv i p).eval z) =
      ∑ a ∈ p.support, (a.degree : ℝ) * (monomial a (p.coeff a)).eval z := by
    have hmono (a : ι →₀ ℕ) :
        (∑ i, z i * (pderiv i (monomial a (p.coeff a))).eval z) =
          (a.degree : ℝ) * (monomial a (p.coeff a)).eval z := by
      have hm := isHomogeneous_monomial (d := a) (p.coeff a) rfl
      have h := congrArg (eval z) hm.sum_X_mul_pderiv
      simpa only [map_sum, map_mul, eval_X, map_nsmul, nsmul_eq_mul, map_natCast] using h
    conv_lhs => enter [2, i, 2, 2, 2]; rw [p.as_sum]
    simp only [map_sum, Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => hmono a
  rw [he]
  refine (abs_sum_le_sum_abs ..).trans ?_
  unfold driftPolynomialNorm
  rw [Finset.mul_sum, sum_mul]
  refine sum_le_sum fun a ha => ?_
  have hdeg := (le_totalDegree ha).trans hp
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
  exact mul_le_mul (Nat.cast_le.mpr hdeg) (monomial_eval_bound z a _ hdeg)
    (abs_nonneg _) (Nat.cast_nonneg _)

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

private theorem envelope_bound {K δ P M R A Q D q : ℝ}
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hP : 1 ≤ P) (hM : 1 ≤ M)
    (hq : 0 ≤ q) (hR : |R| ≤ δ * M) (hA : |A| ≤ K * P * M)
    (hQ : |Q| ≤ δ * M) (hD : |D| ≤ q * δ * M) :
    |R| * (1 + |A|) + R ^ 2 + |Q| + |D| ≤ (3 + K + q) * P * M ^ 2 * δ := by
  have hM2 : M ≤ P * M ^ 2 := calc
    M ≤ M ^ 2 := le_self_pow₀ hM (by norm_num)
    _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) hP
  have hrA : |R| * |A| ≤ K * (P * M ^ 2) * δ := by
    calc
      _ ≤ (δ * M) * (K * P * M) :=
        mul_le_mul hR hA (abs_nonneg _) (mul_nonneg hδ (zero_le_one.trans hM))
      _ = _ := by ring
  have hr2 : R ^ 2 ≤ P * M ^ 2 * δ := calc
    _ = |R| ^ 2 := (sq_abs _).symm
    _ ≤ (δ * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hR 2
    _ = (δ * δ) * M ^ 2 := by ring
    _ ≤ δ * M ^ 2 := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hδ hδ₁) (sq_nonneg _)
    _ = M ^ 2 * δ := mul_comm ..
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) hP) hδ
  have hlin : δ * M ≤ P * M ^ 2 * δ := by
    rw [mul_comm δ]
    exact mul_le_mul_of_nonneg_right hM2 hδ
  have hd : q * δ * M ≤ q * (P * M ^ 2 * δ) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hlin hq
  rw [mul_add, mul_one]
  calc
    _ ≤ (P * M ^ 2 * δ + K * (P * M ^ 2) * δ) + P * M ^ 2 * δ +
        P * M ^ 2 * δ + q * (P * M ^ 2 * δ) :=
      add_le_add (add_le_add (add_le_add (add_le_add (hR.trans hlin) hrA) hr2)
        (hQ.trans hlin)) (hD.trans hd)
    _ = _ := by ring

theorem DriftPinnedMoments.proof : DriftPinnedMoments.Stmt := by
  intro d q C₀ K hC₀ hK
  obtain ⟨B, hB, hmoment⟩ := euclidean_pinned_growth d (2 * q) C₀ hC₀
  refine ⟨(3 + K + (q : ℝ)) * B, by positivity, q + 4 * (2 * q), ?_⟩
  intro s _ hs S hS hdiag A R Q δ hδ hδ₁ hA hR hQ hAn hRQ μ h
  let ι := {x : Site s s // x ≠ 0} × Fin d
  let P := (s : ℝ) ^ q
  let b := (3 + K + (q : ℝ)) * P * δ
  have hb : 0 ≤ b := by dsimp [b, P]; positivity
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hP : 1 ≤ P := one_le_pow₀ hs'
  have hc : Continuous h := by
    dsimp only [h]
    have h₁ := R.continuous_eval
    have h₂ := A.continuous_eval
    have h₃ := Q.continuous_eval
    have h₄ (i : ι) := (pderiv i R).continuous_eval
    fun_prop
  have hbound (z : ι → ℝ) : ‖h z‖ ≤ b * (1 + ‖z‖) ^ (2 * q) := by
    let M := (1 + ‖z‖) ^ q
    have hM : 1 ≤ M := one_le_pow₀ (by linarith [norm_nonneg z])
    have hMn : 0 ≤ M := zero_le_one.trans hM
    have hRn := polynomial_norm_nonneg R
    have hQn := polynomial_norm_nonneg Q
    have hr : |R.eval z| ≤ δ * M :=
      (polynomial_eval_bound z R hR).trans (mul_le_mul_of_nonneg_right (by linarith) hMn)
    have hq : |Q.eval z| ≤ δ * M :=
      (polynomial_eval_bound z Q hQ).trans (mul_le_mul_of_nonneg_right (by linarith) hMn)
    have ha : |A.eval z| ≤ K * P * M :=
      (polynomial_eval_bound z A hA).trans (mul_le_mul_of_nonneg_right hAn hMn)
    have hd : |∑ i, z i * (pderiv i R).eval z| ≤ (q : ℝ) * δ * M :=
      (radial_eval_bound z R hR).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) hMn)
    have hh : 0 ≤ h z := by dsimp [h]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hh, pow_mul']
    exact (envelope_bound hδ hδ₁ hP hM (Nat.cast_nonneg _) hr ha hq hd).trans_eq
      (by dsimp [b, M]; ring)
  let ν := multivariateGaussian 0 S
  let G : EuclideanSpace ℝ ι → ℝ := fun w => b * (1 + ‖w‖) ^ (2 * q)
  obtain ⟨hi, hm⟩ := hmoment s hs S hS hdiag
  have hGi : Integrable G ν := hi.const_mul b
  have hmapp : Measurable (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ) :=
    (PiLp.continuous_ofLp 2 _).measurable
  have hmaj (w : EuclideanSpace ℝ ι) : ‖h w.ofLp‖ ≤ G w := by
    have hn : ‖w.ofLp‖ ≤ ‖w‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (PiLp.norm_apply_le w)
    exact (hbound _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add_right hn 1) _) hb)
  have hmap : μ = ν.map WithLp.ofLp := rfl
  rw [hmap, integrable_map_measure hc.aestronglyMeasurable hmapp.aemeasurable,
    integral_map hmapp.aemeasurable hc.aestronglyMeasurable]
  refine ⟨hGi.mono' (hc.measurable.comp hmapp).aestronglyMeasurable (ae_of_all _ hmaj), ?_⟩
  calc
    _ ≤ ‖∫ w, h w.ofLp ∂ν‖ := le_abs_self _
    _ ≤ ∫ w, G w ∂ν := norm_integral_le_of_norm_le hGi (ae_of_all _ hmaj)
    _ = b * (∫ w, (1 + ‖w‖) ^ (2 * q) ∂ν) := integral_const_mul b _
    _ ≤ b * (B * (s : ℝ) ^ (4 * (2 * q))) := mul_le_mul_of_nonneg_left hm hb
    _ = _ := by dsimp [b, P]; rw [pow_add]; ring

end SigmaModel


