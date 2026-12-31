module

public import Phi44Eps.Statements.S17.LowerJunction
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S9.Derivatives.Sites
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Interpolation on the distant shells

Paper lines 6957–6964. The exponential weight is transferred across the convolution
by the periodic triangle inequality, and Hölder's inequality is applied to moments
and to the sum over sites.
-/

open MeasureTheory Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

private theorem interpolationMoments {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (u : Ω → ℝ) (hu : Measurable u) (hn : ∀ ω, 0 ≤ u ω) :
    eLpNorm u (8 / 3) P ^ 2 ≤
      (∫⁻ ω, ENNReal.ofReal (u ω) ∂P) ^ (1 / 3 : ℝ) *
        eLpNorm u 4 P ^ (5 / 3 : ℝ) := by
  let v : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (u ω)
  have hv : Measurable v := hu.ennreal_ofReal
  have he (ω : Ω) : ‖u ω‖ₑ = v ω := by
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hn ω)]
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq P
    (p := 9 / 4) (q := 9 / 5)
    (by norm_num [Real.holderConjugate_iff])
    (f := fun ω => v ω ^ (4 / 9 : ℝ)) (g := fun ω => v ω ^ (20 / 9 : ℝ))
    ((hv.pow_const _).aemeasurable) ((hv.pow_const _).aemeasurable)
  have hh' : (∫⁻ ω, v ω ^ (8 / 3 : ℝ) ∂P) ≤
      (∫⁻ ω, v ω ∂P) ^ (4 / 9 : ℝ) *
        (∫⁻ ω, v ω ^ (4 : ℝ) ∂P) ^ (5 / 9 : ℝ) := by
    simp only [Pi.mul_apply, ← ENNReal.rpow_add_of_nonneg (4 / 9) (20 / 9) (by norm_num : (0 : ℝ) ≤ 4 / 9)
      (by norm_num : (0 : ℝ) ≤ 20 / 9), ← ENNReal.rpow_mul] at hh
    convert hh using 1 <;> norm_num
  have hp : (8 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) hp hu.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hu.aestronglyMeasurable]
  simp_rw [he]
  have h83 : (8 / 3 : ℝ≥0∞).toReal = (8 / 3 : ℝ) := by simp
  rw [h83, ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num only [Nat.cast_ofNat, show (1 / (8 / 3) * 2 : ℝ) = 3 / 4 by norm_num]
  have h := ENNReal.rpow_le_rpow hh' (by norm_num : (0 : ℝ) ≤ 3 / 4)
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 4),
    ← ENNReal.rpow_mul, show (4 / 9 * (3 / 4) : ℝ) = 1 / 3 by norm_num,
    show (5 / 9 * (3 / 4) : ℝ) = 5 / 12 by norm_num] using h

private theorem shellCard {N : ℕ} [NeZero N] {R : ℝ} (hR : 1 ≤ R)
    (x₀ : TorusSite N) (m : ℕ) :
    ((shell R x₀ m).card : ℝ) ≤ 27 * (2 ^ m * R) ^ 3 := by
  classical
  let F := (shell R x₀ m).image fun x => torusRep (x - x₀)
  have hinj : Function.Injective (fun x : TorusSite N => torusRep (x - x₀)) :=
    fun x y h => sub_left_inj.mp (FiniteSet.torusRep_injective h)
  have hc : F.card = (shell R x₀ m).card :=
    card_image_of_injective _ hinj
  rw [← hc]
  apply Derivatives.card_le_of_ball (x := 0)
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hR
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    simp only [sub_zero]
    exact (mem_filter.mp (show x ∈ shell R x₀ m from hx)).2.1

private theorem convolutionSq {N : ℕ} [NeZero N] (k b : TorusField N)
    (hk : ∀ x, 0 ≤ k x) :
    sqNorm (Matrix.circulant k *ᵥ b) ≤ (∑ x, k x) ^ 2 * sqNorm b := by
  classical
  have hm (x : TorusSite N) : (∑ y, k (x - y)) = ∑ y, k y :=
    Equiv.sum_comp (Equiv.subLeft x) k
  have hn (y : TorusSite N) : (∑ x, k (x - y)) = ∑ x, k x :=
    Equiv.sum_comp (Equiv.subRight y) k
  have hpoint (x : TorusSite N) : ((Matrix.circulant k *ᵥ b) x) ^ 2 ≤
      (∑ y, k y) * ∑ y, k (x - y) * b y ^ 2 := by
    rw [Matrix.mulVec, dotProduct, ← hm x]
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun y _ => hk (x - y))
      (fun y _ => mul_nonneg (hk (x - y)) (sq_nonneg _))
      (fun y _ => by simp only [Matrix.circulant_apply]; ring_nf; exact le_rfl)
  unfold sqNorm
  calc
    _ ≤ ∑ x, (∑ y, k y) * ∑ y, k (x - y) * b y ^ 2 := sum_le_sum fun x _ => hpoint x
    _ = _ := by
      rw [← mul_sum, sum_comm]
      simp_rw [← sum_mul, hn]
      rw [← mul_sum]
      ring

private theorem weightedFirstSq {N : ℕ} [NeZero N] {c R q : ℝ}
    (hc : 0 < c) (hR : 0 < R) (k b : TorusField N)
    (hk : HasRange c R q k) (hb : ∀ x, 0 ≤ b x) (x₀ : TorusSite N) :
    ∑ x, Real.exp (2 * (c / 8) * torusNorm (x - x₀) / R) *
      ((Matrix.circulant k *ᵥ b) x) ^ 2 ≤ q ^ 2 * starNormSq (c / 8) R x₀ b := by
  classical
  let w : TorusSite N → ℝ := fun x => Real.exp ((c / 8) * torusNorm x / R)
  let a : TorusField N := fun x => k x * w x
  let v : TorusField N := fun x => b x * w (x - x₀)
  have hw (x : TorusSite N) : 0 ≤ w x := (Real.exp_pos _).le
  have ha (x : TorusSite N) : 0 ≤ a x := mul_nonneg (hk.1 x) (hw x)
  have hv (x : TorusSite N) : 0 ≤ v x := mul_nonneg (hb x) (hw _)
  have hmass : ∑ x, a x ≤ q := (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by
      have hx := norm_nonneg (siteToSpace (torusRep x))
      change 0 ≤ torusNorm x at hx
      apply div_le_div_of_nonneg_right _ hR.le
      nlinarith [mul_nonneg hc.le hx])) (hk.1 x)).trans hk.2
  have hpoint (x : TorusSite N) : w (x - x₀) * (Matrix.circulant k *ᵥ b) x ≤
      (Matrix.circulant a *ᵥ v) x := by
    simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply, mul_sum]
    refine sum_le_sum fun y _ => ?_
    have ht := FiniteSet.torusNorm_add_le (x - y) (y - x₀)
    rw [show x - y + (y - x₀) = x - x₀ by abel] at ht
    have hh : w (x - x₀) ≤ w (x - y) * w (y - x₀) := by
      simp only [w, ← Real.exp_add, Real.exp_le_exp]
      rw [← add_div, ← mul_add]
      gcongr
    dsimp [a, v]
    calc
      _ ≤ (w (x - y) * w (y - x₀)) * (k (x - y) * b y) :=
        mul_le_mul_of_nonneg_right hh (mul_nonneg (hk.1 _) (hb _))
      _ = _ := by ring
  have hstar : sqNorm v = starNormSq (c / 8) R x₀ b := by
    simp only [sqNorm, starNormSq, v, w, mul_pow, ← Real.exp_nat_mul]
    congr 1
    ext x
    push_cast
    ring_nf
  have hq : 0 ≤ q := (sum_nonneg fun x _ => ha x).trans hmass
  calc
    _ = ∑ x, (w (x - x₀) * (Matrix.circulant k *ᵥ b) x) ^ 2 := by
      congr 1
      ext x
      simp only [w, mul_pow, ← Real.exp_nat_mul]
      push_cast
      ring_nf
    _ ≤ sqNorm (Matrix.circulant a *ᵥ v) := by
      apply sum_le_sum
      intro x _
      apply pow_le_pow_left₀ _ (hpoint x)
      exact mul_nonneg (hw _) (sum_nonneg fun y _ => mul_nonneg (hk.1 _) (hb _))
    _ ≤ (∑ x, a x) ^ 2 * sqNorm v := convolutionSq a v ha
    _ ≤ _ := by
      rw [← hstar]
      gcongr
      · exact sum_nonneg fun x _ => sq_nonneg _
      · exact sum_nonneg fun x _ => ha x

private theorem sqNorm_le_star {N : ℕ} [NeZero N] {c R : ℝ} (hc : 0 ≤ c)
    (hR : 0 < R) (x₀ : TorusSite N) (b : TorusField N) :
    sqNorm b ≤ starNormSq c R x₀ b := by
  apply sum_le_sum
  intro x _
  have hx : 0 ≤ torusNorm (x - x₀) := norm_nonneg _
  have he : 1 ≤ Real.exp (2 * c * torusNorm (x - x₀) / R) :=
    Real.one_le_exp (by positivity)
  exact le_mul_of_one_le_left (sq_nonneg _) he

private theorem sumThird {ι : Type} (F : Finset ι) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) :
    ∑ i ∈ F, a i ^ (1 / 3 : ℝ) ≤
      (∑ i ∈ F, a i ^ 2) ^ (1 / 6 : ℝ) * (F.card : ℝ) ^ (5 / 6 : ℝ) := by
  have h := Real.inner_le_Lp_mul_Lq F (fun i => a i ^ (1 / 3 : ℝ)) (fun _ => 1)
    (p := 6) (q := 6 / 5) (by norm_num [Real.holderConjugate_iff])
  simp only [mul_one, abs_of_nonneg (Real.rpow_nonneg (ha _) _), abs_one,
    Real.one_rpow, sum_const, nsmul_eq_mul, mul_one] at h
  simp_rw [← Real.rpow_mul (ha _), show (1 / 3 * 6 : ℝ) = 2 by norm_num,
    Real.rpow_two, show (1 / (6 / 5) : ℝ) = 5 / 6 by norm_num] at h
  exact h

private theorem shellScale {D α R r S t c : ℝ} (hD : 1 ≤ D)
    (hα : 3 / 2 ≤ α) (hr : 0 < r)
    (hrR : r ≤ R) (hS : 0 ≤ S) (ht : 1 ≤ t) :
    (Real.exp (c / 8 * (1 - t)) * (D * R ^ α) ^ 2 * S) ^ (1 / 6 : ℝ) *
      (27 * (t * R) ^ 3) ^ (5 / 6 : ℝ) *
      (D * r ^ (-((3 - α) / 2)) * R ^ (α / 2) * √S) ^ (5 / 3 : ℝ) ≤
      (27 * D ^ 2 * Real.exp (c / 48)) * t ^ 3 * Real.exp (-(c / 8 * t / 6)) *
        (R / r) ^ 2 * R ^ (2 * α) * S := by
  have hR := hr.trans_le hrR
  have hratio : 1 ≤ R / r := (one_le_div hr).2 hrR
  have h27 : (27 : ℝ) ^ (5 / 6 : ℝ) ≤ 27 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 27)
      (by norm_num : (5 / 6 : ℝ) ≤ 1)
  have ht' : t ^ (5 / 2 : ℝ) ≤ t ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  have hratio' : (R / r) ^ (5 * (3 - α) / 6) ≤ (R / r) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hratio (by push_cast; linarith)
  have hfactor :
      R ^ (5 / 2 : ℝ) * R ^ (α / 3) * R ^ (5 * α / 6) * r ^ (-(5 * (3 - α) / 6)) =
        (R / r) ^ (5 * (3 - α) / 6) * R ^ (2 * α) := by
    rw [Real.div_rpow hR.le hr.le, div_eq_mul_inv (R ^ _) (r ^ _), ← Real.rpow_neg hr.le]
    rw [← Real.rpow_add hR, ← Real.rpow_add hR]
    rw [mul_right_comm, ← Real.rpow_add hR]
    congr 2
    ring
  have hD' : D ^ (1 / 3 : ℝ) * D ^ (5 / 3 : ℝ) = D ^ (2 : ℕ) := by
    rw [← Real.rpow_add (zero_lt_one.trans_le hD)]
    norm_num
  have hS' : S ^ (1 / 6 : ℝ) * S ^ (5 / 6 : ℝ) = S := by
    rw [← Real.rpow_add_of_nonneg hS (by norm_num) (by norm_num)]
    norm_num
  have he : Real.exp (c / 8 * (1 - t) * (1 / 6)) =
      Real.exp (c / 48) * Real.exp (-(c / 8 * t / 6)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = (27 : ℝ) ^ (5 / 6 : ℝ) * (D ^ (1 / 3 : ℝ) * D ^ (5 / 3 : ℝ)) *
        Real.exp (c / 8 * (1 - t) * (1 / 6)) * t ^ (5 / 2 : ℝ) *
        (R ^ (5 / 2 : ℝ) * R ^ (α / 3) * R ^ (5 * α / 6) *
          r ^ (-(5 * (3 - α) / 6))) * (S ^ (1 / 6 : ℝ) * S ^ (5 / 6 : ℝ)) := by
      rw [Real.sqrt_eq_rpow]
      repeat rw [Real.mul_rpow (by positivity) (by positivity)]
      rw [← Real.rpow_natCast (D * R ^ α) 2, ← Real.rpow_mul (by positivity : 0 ≤ D * R ^ α),
        Real.mul_rpow (by positivity : 0 ≤ D) (by positivity : 0 ≤ R ^ α),
        ← Real.rpow_natCast (t * R) 3, ← Real.rpow_mul (by positivity : 0 ≤ t * R),
        Real.mul_rpow (by positivity : 0 ≤ t) (by positivity : 0 ≤ R)]
      simp only [← Real.rpow_mul (by positivity : 0 ≤ R), ← Real.rpow_mul hr.le,
        ← Real.rpow_mul hS, ← Real.exp_mul]
      norm_num only [Nat.cast_ofNat]
      rw [show (α * (1 / 3) : ℝ) = α / 3 by ring,
        show (-( (3 - α) / 2) * (5 / 3) : ℝ) = -(5 * (3 - α) / 6) by ring,
        show (α / 2 * (5 / 3) : ℝ) = 5 * α / 6 by ring]
      ring
    _ ≤ _ := by
      rw [hD', hS', he, hfactor]
      calc
        _ ≤ 27 * D ^ 2 * (Real.exp (c / 48) * Real.exp (-(c / 8 * t / 6))) *
            t ^ (3 : ℕ) * ((R / r) ^ (2 : ℕ) * R ^ (2 * α)) * S := by gcongr
        _ = _ := by ring

/-- Interpolation between the first and fourth moments, equation (e.junc.far), line 6964. -/
public theorem shellInterpolation : ShellInterpolation.Stmt := by
  intro c C₀ hc
  let D := max 1 C₀
  have hD : 1 ≤ D := le_max_left _ _
  have hD0 : 0 < D := one_pos.trans_le hD
  refine ⟨27 * D ^ 2 * Real.exp (c / 48), by positivity, ?_⟩
  intro ε hε N _ Ω _ P _ r R f k b hr hrR hf hfn hb hk h1 h4 x₀ m
  classical
  have hb' (x : TorusSite N) : 0 ≤ b x := hb x
  have hr0 : 0 < r := one_pos.trans_le hr
  have hR0 : 0 < R := hr0.trans_le hrR
  have hR : 1 ≤ R := hr.trans hrR
  let α := alphaExp ε
  have hα : 3 / 2 ≤ α := by dsimp [α, alphaExp]; linarith [hε.1]
  let S := starNormSq (c / 8) R x₀ b
  have hS : 0 ≤ S := sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  let t : ℝ := 2 ^ m
  have ht : 1 ≤ t := one_le_pow₀ (by norm_num)
  let a := Matrix.circulant k *ᵥ b
  have ha (x : TorusSite N) : 0 ≤ a x :=
    sum_nonneg fun y _ => mul_nonneg (hk.1 _) (hb' _)
  let B := D * r ^ (-((3 - α) / 2)) * R ^ (α / 2) * √S
  have hB : 0 ≤ B := by positivity
  have h4' (x : TorusSite N) : eLpNorm (fun ω => f ω x) 4 P ≤ .ofReal B := by
    refine (h4 x).trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp [B]
    gcongr
    · exact le_max_right _ _
    · exact sqNorm_le_star (by positivity : 0 ≤ c / 8) hR0 x₀ b
  have hmass : HasRange c R (D * R ^ α) k :=
    ⟨hk.1, hk.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  have hweighted := weightedFirstSq hc hR0 k b hmass hb' x₀
  have hshell : ∑ x ∈ shell R x₀ m, a x ^ 2 ≤
      Real.exp (c / 8 * (1 - t)) * (D * R ^ α) ^ 2 * S := by
    have hpoint (x : TorusSite N) (hx : x ∈ shell R x₀ m) :
        a x ^ 2 ≤ Real.exp (c / 8 * (1 - t)) *
          (Real.exp (2 * (c / 8) * torusNorm (x - x₀) / R) * a x ^ 2) := by
      have hh : t - 1 ≤ 2 * torusNorm (x - x₀) / R := by
        by_cases hm : m = 0
        · subst m
          dsimp [t]
          norm_num
          exact div_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hR0.le
        · have hh := (mem_filter.mp (show x ∈ shell R x₀ m from hx)).2.2 hm
          have h := (lt_div_iff₀ hR0).2 hh
          linarith
      have he : 1 ≤ Real.exp (c / 8 * (1 - t)) *
          Real.exp (2 * (c / 8) * torusNorm (x - x₀) / R) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        have h := mul_nonneg (show 0 ≤ c / 8 by positivity) (show 0 ≤ 1 - t + 2 * torusNorm (x - x₀) / R by linarith)
        convert h using 1
        ring
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (sq_nonneg _) he
    calc
      _ ≤ ∑ x ∈ shell R x₀ m, Real.exp (c / 8 * (1 - t)) *
          (Real.exp (2 * (c / 8) * torusNorm (x - x₀) / R) * a x ^ 2) :=
        sum_le_sum hpoint
      _ ≤ _ := by
        rw [← mul_sum, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => by positivity).trans hweighted
  have hpoint (x : TorusSite N) :
      eLpNorm (fun ω => f ω x) (8 / 3) P ^ 2 ≤
        .ofReal (a x ^ (1 / 3 : ℝ) * B ^ (5 / 3 : ℝ)) := by
    refine (interpolationMoments P _ ((measurable_pi_apply x).comp hf) (fun ω => hfn ω x)).trans ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (ha _) _), ← ENNReal.ofReal_rpow_of_nonneg (ha _) (by norm_num),
      ← ENNReal.ofReal_rpow_of_nonneg hB (by norm_num)]
    gcongr
    · exact h1 x
    · exact h4' x
  calc
    _ ≤ ∑ x ∈ shell R x₀ m, ENNReal.ofReal (a x ^ (1 / 3 : ℝ) * B ^ (5 / 3 : ℝ)) :=
      sum_le_sum fun x _ => hpoint x
    _ = ENNReal.ofReal ((∑ x ∈ shell R x₀ m, a x ^ (1 / 3 : ℝ)) * B ^ (5 / 3 : ℝ)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (Real.rpow_nonneg (ha x) _) (Real.rpow_nonneg hB _)), sum_mul]
    _ ≤ ENNReal.ofReal ((Real.exp (c / 8 * (1 - t)) * (D * R ^ α) ^ 2 * S) ^ (1 / 6 : ℝ) *
          (27 * (t * R) ^ 3) ^ (5 / 6 : ℝ) * B ^ (5 / 3 : ℝ)) := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hB _)
      refine (sumThird _ a ha).trans ?_
      gcongr
      exact shellCard hR x₀ m
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [show (2 ^ (3 * m) : ℝ) = t ^ 3 by dsimp [t]; rw [pow_mul, pow_right_comm]]
      exact shellScale hD hα hr0 hrR hS ht

end Phi44Eps.Proofs
