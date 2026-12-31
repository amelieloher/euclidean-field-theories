module

public import SigmaModel.Proofs.Spin.Source.WeightedMoments
public import SigmaModel.Proofs.Bg.Gauss2.Wick.Wick
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Moments
public import SigmaModel.Proofs.Exp.FarPrediction.Moments

/-!
# Weighted affine Gaussian moments
L3489. Polynomial growth of the mean is absorbed in the exponential
coefficient weight, with constants independent of the number of sites.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory

private theorem abs_add_pow_le (m : ℕ) (x y : ℝ) :
    |x + y| ^ m ≤ 2 ^ m * (|x| ^ m + |y| ^ m) := by
  let M := max |x| |y|
  have hM : 0 ≤ M := (abs_nonneg x).trans (le_max_left _ _)
  have h := (abs_add_le x y).trans (show |x| + |y| ≤ 2 * M by
    linarith only [le_max_left (|x|) (|y|), le_max_right (|x|) (|y|)])
  have hmax : M ^ m ≤ |x| ^ m + |y| ^ m := by
    dsimp only [M]
    rcases le_total |x| |y| with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
  exact (pow_le_pow_left₀ (abs_nonneg _) h m).trans (by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hmax (by positivity))

/-- The absolute moment of a normalized affine Gaussian coordinate. -/
theorem gaussian_weighted_coordinate_moment (m : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (P : Matrix I I ℝ) (u : I → ℝ)
        (_hP : P.PosSemidef) (_hdiag : ∀ i, P i i ≤ K)
        (w : I → ℝ) (_hw : ∀ i, 1 ≤ w i) (M : ℝ) (_hM : 1 ≤ M)
        (_hmean : ∀ i, |u i| ≤ M * w i) (i : I),
        Integrable (fun z => |z i / w i| ^ m) (gaussianCoords u P) ∧
        (∫ z, |z i / w i| ^ m ∂gaussianCoords u P) ≤ C * M ^ m := by
  classical
  let N := Real.sqrt (((Finset.univ : Finset (Finpartition
    (Finset.univ : Finset (Fin (2 * m))))).filter IsPairing).card : ℝ) *
      Real.sqrt (K ^ m)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨2 ^ m * (1 + N), by positivity, ?_⟩
  intro I _ _ P u hP hdiag w hw M hM hmean i
  have hi : Integrable (fun z => |z i| ^ m) (gaussianCoords 0 P) := by
    have H := (Wick.proof P hP m (fun _ => i)).1.abs
    simpa [Finset.prod_const, abs_pow] using H
  have hmom : (∫ z, |z i| ^ m ∂gaussianCoords 0 P) ≤ N := by
    have H := (Wick.proof P hP m (fun _ => i)).2.2.2 K hK hdiag
    simpa [N, Finset.prod_const, abs_pow] using H
  have hwi : 0 < w i := zero_lt_one.trans_le (hw i)
  have hw1 : 0 ≤ w i := hwi.le
  have hnorm (z : I → ℝ) : |(u i + z i) / w i| ^ m ≤
      2 ^ m * (M ^ m + |z i| ^ m) := by
    rw [add_div]
    have h₁ : |u i / w i| ≤ M := by rw [abs_div, abs_of_pos hwi, div_le_iff₀ hwi]; exact hmean i
    have h₂ : |z i / w i| ≤ |z i| := by
      rw [abs_div, abs_of_pos hwi]
      exact div_le_self (abs_nonneg _) (hw i)
    exact (abs_add_pow_le m _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ (abs_nonneg _) h₁ _) (pow_le_pow_left₀ (abs_nonneg _) h₂ _))
      (by positivity))
  have hf : Integrable (fun z => |z i / w i| ^ m) (gaussianCoords u P) := by
    refine Homotopy.gaussian_integrable_of_growth (by fun_prop) u P
      (C := 1) (k := m) (fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul, abs_div, abs_of_pos hwi]
    exact pow_le_pow_left₀ (by positivity)
      ((div_le_self (abs_nonneg _) (hw i)).trans
        ((show |z i| ≤ ‖z‖ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z i).trans
          (by linarith [norm_nonneg z]))) _
  refine ⟨hf, ?_⟩
  have hmC : Continuous (fun z : I → ℝ => |z i / w i| ^ m) :=
    ((continuous_apply i).div_const _).abs.pow _
  rw [← Homotopy.gaussian_coords_translate u P,
    integral_map (by fun_prop) hmC.aestronglyMeasurable]
  change (∫ z, |(u i + z i) / w i| ^ m ∂gaussianCoords 0 P) ≤ _
  have hdom : Integrable (fun z => 2 ^ m * (M ^ m + |z i| ^ m)) (gaussianCoords 0 P) :=
    ((integrable_const _).add hi).const_mul _
  have hint : Integrable (fun z => |(u i + z i) / w i| ^ m) (gaussianCoords 0 P) :=
    hdom.mono'
      (((continuous_const.add (continuous_apply i)).div_const _).abs.pow _).aestronglyMeasurable
      (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hnorm z)
  refine (integral_mono hint hdom hnorm).trans ?_
  rw [integral_const_mul, integral_add (integrable_const _) hi, integral_const,
    probReal_univ, one_smul]
  have hpow := one_le_pow₀ hM (n := m)
  have H := mul_nonneg hN (sub_nonneg.mpr hpow)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith only [hmom, H]

/-- Weighted coefficient moments, uniformly in the covariance and coordinate count. -/
theorem gaussian_anchored_polynomial_moment (m k : ℕ) (hm : 0 < m)
    (η K : ℝ) (hη : 0 < η) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (P : Matrix I I ℝ) (u : I → ℝ)
        (_hP : P.PosSemidef) (_hdiag : ∀ i, P i i ≤ K)
        (dist : I → I → ℝ) (o : I) (_hd : ∀ i, 0 ≤ dist o i)
        (M : ℝ) (_hM : 1 ≤ M) (_hmean : ∀ i, |u i| ≤ M * (1 + dist o i) ^ k)
        (A : (Fin m → I) → ℝ),
        (∫ z, |spinWickEval A z| ∂gaussianCoords u P) ≤
          C * spinWickAnchor dist η o A * M ^ m := by
  obtain ⟨C, hC, H⟩ := gaussian_weighted_coordinate_moment m K hK
  obtain ⟨D, hD, hpoly⟩ := FarPrediction.polynomial_le_exp hη k
  refine ⟨m * C * D ^ m, by positivity, ?_⟩
  intro I _ _ P u hP hdiag dist o hd M hM hmean A
  let w := fun i => (1 + dist o i) ^ k
  have hw (i : I) : 1 ≤ w i := one_le_pow₀ (by linarith [hd i])
  have H' := H P u hP hdiag w hw M hM hmean
  have h := weighted_polynomial_moment (gaussianCoords u P) hm id w
    (fun i => zero_lt_one.trans_le (hw i)) (C * M ^ m)
    (fun i => (continuous_apply i).aestronglyMeasurable)
    (fun i => (H' i).1) (fun i => (H' i).2) A
  refine h.2.trans ?_
  have hcoef : (∑ v, |A v| * ∏ i, w (v i)) ≤
      D ^ m * spinWickAnchor dist η o A := by
    rw [spinWickAnchor, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    calc
      _ ≤ |A v| * ∏ i, (D * Real.exp (η * dist o (v i))) :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => by positivity [hw (v i)])
          (fun i _ => hpoly _ (hd (v i)))) (abs_nonneg _)
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_sum, ← Finset.mul_sum]
        ring
  exact (mul_le_mul_of_nonneg_left hcoef (by positivity)).trans_eq (by ring)

end SigmaModel.SpinSource
