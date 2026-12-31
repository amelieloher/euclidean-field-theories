module

public import Phi44Eps.Statements.S17.SharpJunction
import Phi44Eps.Proofs.S16.Windows.Size
import Phi44Eps.Proofs.S17.Sites.Near
public import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S5.FiniteSet.Periodic

/-! # Weighted squares for the upper junction

The estimates at lines 7433–7439 and 7454–7475 use the triangle inequality
for `𝒲_s`, entrywise domination, and the exponentially weighted `ℓ²`
norm of the convolution of a fixed vector.
-/

public section

open MeasureTheory Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Upper

variable {M : ObsModel}

private theorem weight_nonneg {s : ℝ} (hs : 0 ≤ s) (R : ℝ) (x₀ x : TorusSite M.N) (q : M.Fld) :
    0 ≤ (1 + torusNorm (x - x₀) / R) ^ 8 * M.size s x q :=
  mul_nonneg (by positivity) (zero_le_one.trans (one_le_obsSize hs x q))

/-- The weighted square respects domination of the absolute value. -/
theorem weighted_mono {R s : ℝ} (hs : 0 ≤ s) (h : M.Fld) (x₀ : TorusSite M.N)
    {f g : M.Fld → M.Fld} (hle : ∀ q x, |f q x| ≤ |g q x|) :
    M.weightedSq R h x₀ s f ≤ M.weightedSq R h x₀ s g := by
  unfold ObsModel.weightedSq
  apply lintegral_mono
  intro q
  apply ENNReal.ofReal_le_ofReal
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg hs R x₀ x q)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hle q x) 2

/-- Multiplication of `𝒲_s` by a constant. -/
theorem weighted_smul {R s : ℝ} (h : M.Fld) (x₀ : TorusSite M.N)
    (c : ℝ) (f : M.Fld → M.Fld) :
    M.weightedSq R h x₀ s (fun q => c • f q) = ENNReal.ofReal (c ^ 2) * M.weightedSq R h x₀ s f := by
  unfold ObsModel.weightedSq
  have e (q : M.Fld) : ∑ x, (1 + torusNorm (x - x₀) / R) ^ 8 * M.size s x q * (c • f q) x ^ 2 =
      c ^ 2 * ∑ x, (1 + torusNorm (x - x₀) / R) ^ 8 * M.size s x q * f q x ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [e, ENNReal.ofReal_mul (sq_nonneg c)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private theorem measurable_weight (M : ObsModel) (R s : ℝ) (x₀ x : TorusSite M.N) :
    Measurable fun q => (1 + torusNorm (x - x₀) / R) ^ 8 * M.size s x q := by
  exact (sizeMeasurableSites M s x).const_mul _

/-- The sum of two random fields has the usual bound by twice the sum of
weighted squares. -/
theorem weighted_add {R s : ℝ} (hs : 0 ≤ s) (h : M.Fld) (x₀ : TorusSite M.N)
    {f g : M.Fld → M.Fld} (hf : Measurable f) :
    M.weightedSq R h x₀ s (fun q => f q + g q) ≤
      2 * (M.weightedSq R h x₀ s f + M.weightedSq R h x₀ s g) := by
  unfold ObsModel.weightedSq
  let W := fun q x => (1 + torusNorm (x - x₀) / R) ^ 8 * M.size s x q
  have hw (q : M.Fld) (x : TorusSite M.N) : 0 ≤ W q x := weight_nonneg hs R x₀ x q
  have hnonneg (v : M.Fld → M.Fld) (q : M.Fld) : 0 ≤ ∑ x, W q x * v q x ^ 2 :=
    sum_nonneg fun x _ => mul_nonneg (hw q x) (sq_nonneg _)
  have hm : Measurable (fun q => ENNReal.ofReal (∑ x, W q x * f q x ^ 2)) := by
    apply Measurable.ennreal_ofReal
    exact Finset.measurable_fun_sum _ fun x _ => (measurable_weight M R s x₀ x).mul (((measurable_pi_apply x).comp hf).pow_const 2)
  calc
    _ ≤ ∫⁻ q, ENNReal.ofReal (2 * ((∑ x, W q x * f q x ^ 2) + ∑ x, W q x * g q x ^ 2)) ∂M.obsLaw s (.ofReal R) h := by
      apply lintegral_mono
      intro q
      apply ENNReal.ofReal_le_ofReal
      rw [← sum_add_distrib, mul_sum]
      refine sum_le_sum fun x _ => ?_
      simp only [Pi.add_apply]
      calc _ ≤ W q x * (2 * (f q x ^ 2 + g q x ^ 2)) := mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (f q x - g q x)]) (hw q x)
        _ = _ := by ring
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_add (hnonneg f _) (hnonneg g _), ENNReal.ofReal_ofNat]
      rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left hm]

/-- The norm of a vector supported in a ball of radius `R`. -/
theorem star_support {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R) (u : M.Fld) (x₀ : TorusSite M.N)
    (hsupp : ∀ x, u x ≠ 0 → torusNorm (x - x₀) ≤ R) :
    starNormSq c R x₀ u ≤ Real.exp (2 * c) * sqNorm u := by
  unfold starNormSq sqNorm
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : u x = 0
  · simp [hx]
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hR).2 (hsupp x hx))

/-- Weighted Schur bound for a nonnegative convolution. -/
theorem star_convolution {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R) {A : M.Mat}
    (hA : MobilityBounds.IsConv A) (hn : ∀ x y, 0 ≤ A x y) (u : M.Fld) (x₀ : TorusSite M.N) :
    starNormSq c R x₀ (A *ᵥ u) ≤ MobilityBounds.mass (c / R) A ^ 2 * starNormSq c R x₀ u := by
  classical
  let w : TorusSite M.N → ℝ := fun x => Real.exp (c * torusNorm x / R)
  let a : M.Fld := fun x => A x 0 * w x
  let b : M.Fld := fun x => w (x - x₀) * |u x|
  have ha (x : TorusSite M.N) : 0 ≤ a x := mul_nonneg (hn x 0) (Real.exp_pos _).le
  have hb (x : TorusSite M.N) : 0 ≤ b x := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hprod (x y : TorusSite M.N) : w (x - x₀) ≤ w (x - y) * w (y - x₀) := by
    have ht := FiniteSet.torusNorm_add_le (x - y) (y - x₀)
    rw [show x - y + (y - x₀) = x - x₀ by abel] at ht
    simp only [w, ← Real.exp_add, Real.exp_le_exp, ← add_div, ← mul_add]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hc) hR.le
  have hpoint (x : TorusSite M.N) : w (x - x₀) * |(A *ᵥ u) x| ≤ ∑ y, a (x - y) * b y := by
    rw [Matrix.mulVec, dotProduct]
    calc _ ≤ w (x - x₀) * ∑ y, |A x y * u y| := mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
      _ = ∑ y, w (x - x₀) * |A x y * u y| := mul_sum _ _ _
      _ ≤ _ := sum_le_sum fun y _ => by
        rw [abs_mul, abs_of_nonneg (hn x y), hA x y]
        calc _ ≤ (w (x - y) * w (y - x₀)) * (A (x - y) 0 * |u y|) :=
              mul_le_mul_of_nonneg_right (hprod x y) (mul_nonneg (hn _ _) (abs_nonneg _))
          _ = _ := by dsimp [a, b]; ring
  have hrow (x : TorusSite M.N) : ∑ y, a (x - y) = ∑ y, a y := Equiv.sum_comp (Equiv.subLeft x) a
  have hcol (y : TorusSite M.N) : ∑ x, a (x - y) = ∑ x, a x := Equiv.sum_comp (Equiv.subRight y) a
  have hcauchy (x : TorusSite M.N) : (∑ y, a (x - y) * b y) ^ 2 ≤ (∑ y, a y) * ∑ y, a (x - y) * b y ^ 2 := by
    rw [← hrow x]
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun y _ => ha _) (fun y _ => mul_nonneg (ha _) (sq_nonneg _)) (fun y _ => by ring_nf; exact le_rfl)
  have hmass : ∑ y, a y = MobilityBounds.mass (c / R) A := by
    unfold MobilityBounds.mass
    exact sum_congr rfl fun y _ => by dsimp [a, w]; rw [div_mul_eq_mul_div, mul_comm]
  have hnorm : ∑ y, b y ^ 2 = starNormSq c R x₀ u := by
    unfold starNormSq
    exact sum_congr rfl fun y _ => by dsimp [b, w]; rw [mul_pow, sq_abs, ← Real.exp_nat_mul]; push_cast; ring_nf
  calc
    _ = ∑ x, (w (x - x₀) * |(A *ᵥ u) x|) ^ 2 := by
      unfold starNormSq
      exact sum_congr rfl fun x _ => by dsimp [w]; rw [mul_pow, sq_abs, ← Real.exp_nat_mul]; push_cast; ring_nf
    _ ≤ ∑ x, (∑ y, a (x - y) * b y) ^ 2 := sum_le_sum fun x _ => pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (hpoint x) 2
    _ ≤ ∑ x, (∑ y, a y) * ∑ y, a (x - y) * b y ^ 2 := sum_le_sum fun x _ => hcauchy x
    _ = _ := by
      rw [← mul_sum, sum_comm]
      simp_rw [← sum_mul, hcol]
      rw [← mul_sum, hmass, hnorm]
      ring

end Phi44Eps.Proofs.Upper
