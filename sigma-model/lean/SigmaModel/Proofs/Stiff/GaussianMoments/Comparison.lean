module

public import SigmaModel.Proofs.Stiff.GaussianMoments.Recursion
public import SigmaModel.Proofs.Stiff.GaussianMoments.Formal

/-! # Uniform comparison of the three truncations for GaussianMoments (P2:L2724). -/

public section

open Finset Matrix MvPolynomial

namespace SigmaModel.GaussianMoments

open Stiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def layerBound (Λ : ℝ) (d : ℕ) (K₂ K₄ R : ℝ) : ℝ :=
  recursionBound Λ d * (Λ * K₂ + Λ * K₄ + R)

/-- Constant in the degree-k comparison, with coordinate and remainder moment budgets. -/
def comparisonBound (Λ : ℝ) (k : ℕ) (K R : ℝ) : ℝ :=
  let K₀ := layerBound Λ (k + 12) K K R
  let K₁ := layerBound Λ (k + 6) K₀ K R
  layerBound Λ k K₁ K₀ R

private theorem layerBound_nonneg {Λ K₂ K₄ R : ℝ}
    (hΛ : 0 ≤ Λ) (h₂ : 0 ≤ K₂) (h₄ : 0 ≤ K₄) (hr : 0 ≤ R) (d : ℕ) :
    0 ≤ layerBound Λ d K₂ K₄ R :=
  mul_nonneg (recursionBound_nonneg hΛ d)
    (add_nonneg (add_nonneg (mul_nonneg hΛ h₂) (mul_nonneg hΛ h₄)) hr)

private theorem scale_power_bound {t x c : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hc : 0 ≤ c)
    {a b n : ℕ} (hn : n ≤ a + b) (hx : |x| ≤ c * t^b) :
    |t^a * x| ≤ c * t^n := by
  rw [abs_mul, abs_of_nonneg (pow_nonneg ht _)]
  calc
    t^a * |x| ≤ t^a * (c * t^b) := mul_le_mul_of_nonneg_left hx (pow_nonneg ht _)
    _ = c * t^(a+b) := by rw [pow_add]; ring
    _ ≤ c * t^n := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht ht₁ hn) hc

private theorem layer_bound (B : Matrix ι ι ℝ) {Λ t : ℝ} (hΛ : 0 ≤ Λ)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hB : ∀ i, ∑ j, |B i j| ≤ Λ)
    (U V : MvPolynomial ι ℝ) (hU : U.totalDegree ≤ 4) (hV : V.totalDegree ≤ 6)
    (hUV : ∀ j, coefficientSum (pderiv j U) ≤ Λ ∧ coefficientSum (pderiv j V) ≤ Λ)
    (D D₂ D₄ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (E : ι → MvPolynomial ι ℝ →ₗ[ℝ] ℝ)
    (d n q₂ q₄ : ℕ) (hn : n ≤ 3) (hn₂ : n ≤ 1 + q₂) (hn₄ : n ≤ 2 + q₄)
    {K₂ K₄ R : ℝ} (h₂ : 0 ≤ K₂) (h₄ : 0 ≤ K₄) (hR : 0 ≤ R)
    (hD₂ : ∀ P : MvPolynomial ι ℝ, P.totalDegree ≤ d + 6 →
      |D₂ P| ≤ coefficientSum P * (K₂ * t^q₂))
    (hD₄ : ∀ P : MvPolynomial ι ℝ, P.totalDegree ≤ d + 6 →
      |D₄ P| ≤ coefficientSum P * (K₄ * t^q₄))
    (hE : ∀ j (P : MvPolynomial ι ℝ), P.totalDegree < d →
      |E j P| ≤ coefficientSum P * (R * t^3))
    (h1 : D 1 = 0)
    (hstep : ∀ i (P : MvPolynomial ι ℝ), P.totalDegree < d →
      D (X i * P) = ∑ j, B i j * (D (pderiv j P) -
        (t * D₂ (P * pderiv j U) + t^2 * D₄ (P * pderiv j V) + E j P))) :
    ∀ P : MvPolynomial ι ℝ, P.totalDegree ≤ d →
      |D P| ≤ coefficientSum P * (layerBound Λ d K₂ K₄ R * t^n) := by
  intro P hP
  let H := Λ * K₂ + Λ * K₄ + R
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hbnd (j : ι) (Q : MvPolynomial ι ℝ) (hQ : Q.totalDegree < d) :
      |t * D₂ (Q * pderiv j U) + t^2 * D₄ (Q * pderiv j V) + E j Q| ≤
        coefficientSum Q * (H * t^n) := by
    have hdu := (totalDegree_mul Q (pderiv j U)).trans
      (Nat.add_le_add (Nat.le_of_lt hQ) ((totalDegree_pderiv_le j U).trans hU))
    have hdv := (totalDegree_mul Q (pderiv j V)).trans
      (Nat.add_le_add (Nat.le_of_lt hQ) ((totalDegree_pderiv_le j V).trans hV))
    have hc := coefficientSum_nonneg Q
    have h (W : MvPolynomial ι ℝ) {K : ℝ} (hK : 0 ≤ K) {D' : MvPolynomial ι ℝ → ℝ}
        (hw : coefficientSum W ≤ Λ) {a b : ℕ} (hab : n ≤ a + b)
        (hd : |D' (Q * W)| ≤ coefficientSum (Q * W) * (K * t^b)) :
        |t^a * D' (Q * W)| ≤ coefficientSum Q * (Λ * K) * t^n := by
      refine scale_power_bound ht ht₁ (by positivity) hab (hd.trans ?_)
      calc
        coefficientSum (Q * W) * (K * t^b) ≤
            (coefficientSum Q * Λ) * (K * t^b) :=
          mul_le_mul_of_nonneg_right ((coefficientSum_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left hw hc)) (by positivity)
        _ = coefficientSum Q * (Λ * K) * t^b := by ring
    have ha := h _ h₂ (hUV j).1 hn₂ (hD₂ _ (hdu.trans (by omega)))
    have hb := h _ h₄ (hUV j).2 hn₄ (hD₄ _ hdv)
    have hr := scale_power_bound (a := 0) ht ht₁ (mul_nonneg hc hR) (by simpa using hn)
      (show |E j Q| ≤ (coefficientSum Q * R) * t^3 by simpa only [mul_assoc] using hE j Q hQ)
    rw [pow_zero, one_mul] at hr
    rw [pow_one] at ha
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    exact (add_le_add (add_le_add ha hb) hr).trans_eq (by dsimp [H]; ring)
  simpa only [layerBound, mul_assoc] using
    recursion_bound B hΛ (mul_nonneg hH (pow_nonneg ht _)) hB D h1 _ d hbnd hstep P hP

omit [DecidableEq ι] in
private theorem subtract_step (B : Matrix ι ι ℝ) (t : ℝ)
    (U V : MvPolynomial ι ℝ) (L G G₂ G₄ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ)
    (E : ι → MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (i : ι) (P : MvPolynomial ι ℝ)
    (hL : L (X i * P) = ∑ j, B i j * (L (pderiv j P) -
      t * L (P * pderiv j U) - t^2 * L (P * pderiv j V) - E j P))
    (hG : G (X i * P) = ∑ j, B i j * (G (pderiv j P) -
      t * G₂ (P * pderiv j U) - t^2 * G₄ (P * pderiv j V))) :
    (L - G) (X i * P) = ∑ j, B i j * ((L - G) (pderiv j P) -
      (t * (L - G₂) (P * pderiv j U) + t^2 * (L - G₄) (P * pderiv j V) + E j P)) := by
  simp only [LinearMap.sub_apply, hL, hG, ← sum_sub_distrib, ← mul_sub]
  exact sum_congr rfl fun j _ => by ring

/-- Compare a law's polynomial moments with the second-order normalized Gaussian moments. -/
theorem comparison (B : Matrix ι ι ℝ) (hB : B.PosSemidef) {Λ t K R : ℝ}
    (hΛ : 0 ≤ Λ) (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hrow : ∀ i, ∑ j, |B i j| ≤ Λ)
    (U V : MvPolynomial ι ℝ) (hU : U.totalDegree ≤ 4) (hV : V.totalDegree ≤ 6)
    (hUV : ∀ j, coefficientSum (pderiv j U) ≤ Λ ∧ coefficientSum (pderiv j V) ≤ Λ)
    (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (E : ι → MvPolynomial ι ℝ →ₗ[ℝ] ℝ)
    (k : ℕ) (hK : 0 ≤ K) (hR : 0 ≤ R) (h1 : L 1 = 1)
    (hL : ∀ P : MvPolynomial ι ℝ, P.totalDegree ≤ k + 18 → |L P| ≤ coefficientSum P * K)
    (hE : ∀ j (P : MvPolynomial ι ℝ), P.totalDegree < k + 12 →
      |E j P| ≤ coefficientSum P * (R * t^3))
    (hstep : ∀ i (P : MvPolynomial ι ℝ), P.totalDegree < k + 12 →
      L (X i * P) = ∑ j, B i j * (L (pderiv j P) -
        t * L (P * pderiv j U) - t^2 * L (P * pderiv j V) - E j P))
    (P : MvPolynomial ι ℝ) (hP : P.totalDegree ≤ k) :
    |L P - approximation B U V t 2 P| ≤ coefficientSum P * (comparisonBound Λ k K R * t^3) := by
  let G := approximation B U V t
  let K₀ := layerBound Λ (k + 12) K K R
  let K₁ := layerBound Λ (k + 6) K₀ K R
  have hG (q : ℕ) : (L - G q) 1 = 0 := by
    simp [G, approximation_one, h1]
  have hne₀ : 0 ≤ K₀ := layerBound_nonneg hΛ hK hK hR _
  have hne₁ : 0 ≤ K₁ := layerBound_nonneg hΛ hne₀ hK hR _
  have raw (Q : MvPolynomial ι ℝ) (hQ : Q.totalDegree ≤ k + 18) :
      |L Q| ≤ coefficientSum Q * (K * t^0) := by simpa using hL Q hQ
  have hb₀ : ∀ Q : MvPolynomial ι ℝ, Q.totalDegree ≤ k + 12 →
      |(L - G 0) Q| ≤ coefficientSum Q * (K₀ * t^1) := by
    refine layer_bound B hΛ ht ht₁ hrow U V hU hV hUV (L - G 0) L L E
      (k + 12) 1 0 0 (by decide) (by decide) (by decide) hK hK hR raw raw hE (hG 0) ?_
    intro i Q hQ
    simpa only [sub_zero] using subtract_step B t U V L (G 0) 0 0 E i Q
      (hstep i Q hQ) (by simpa [G] using approximation_step_zero B hB U V t Q i)
  have hb₁ : ∀ Q : MvPolynomial ι ℝ, Q.totalDegree ≤ k + 6 →
      |(L - G 1) Q| ≤ coefficientSum Q * (K₁ * t^2) := by
    refine layer_bound B hΛ ht ht₁ hrow U V hU hV hUV (L - G 1) (L - G 0) L E
      (k + 6) 2 1 0 (by decide) (by decide) (by decide) hne₀ hK hR hb₀
      (fun Q hQ => raw Q (by omega)) (fun j Q hQ => hE j Q (by omega)) (hG 1) ?_
    intro i Q hQ
    simpa only [sub_zero] using subtract_step B t U V L (G 1) (G 0) 0 E i Q
      (hstep i Q (by omega)) (by simpa [G] using approximation_step_one B hB U V t Q i)
  exact layer_bound B hΛ ht ht₁ hrow U V hU hV hUV (L - G 2) (L - G 1) (L - G 0) E
    k 3 2 1 (by decide) (by decide) (by decide) hne₁ hne₀ hR hb₁
    (fun Q hQ => hb₀ Q (by omega)) (fun j Q hQ => hE j Q (by omega)) (hG 2)
    (fun i Q hQ => subtract_step B t U V L (G 2) (G 1) (G 0) E i Q
      (hstep i Q (by omega)) (approximation_step_two B hB U V t Q i)) P hP

end SigmaModel.GaussianMoments
