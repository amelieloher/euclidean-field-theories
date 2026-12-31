module

public import Phi44Eps.Proofs.S8.Profile.Tests
import Phi44Eps.Proofs.S7.Bounds.ProfileSums
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The comparison without a Poisson process

Paper `paper/phi44eps.tex`, lines 2533–2562 (e.crit.duhamel to e.crit.test). Let `t ∂_t v_t = a_t (J_t * v_t - v_t) + w_t` with symmetric kernels `v_t`, `w_t` of sum zero and jumps `J_t ≥ 0` of mass two and length
`t`. For a function `ψ` of the class at the fixed final length `R`, the mean of `ψ` over a jump is in the class with the factor `2 + C t/R`. So `sup_ψ |∑ ψ v_t|` satisfies
`t ∂_t N ≤ (7/4 + C t/R) N + m (t/R)^{15/8}/2`, which is compared with an explicit function. The supremum is not formed: if the bound `F + θG` holds for all `ψ`, then so does `F + (θ/2)G`.
-/

public section

open Set Filter
open scoped Topology

namespace Phi44Eps.Proofs.Comparison

/-- `|ψ(x)| ≤ B (1+|x|)^k` for some `B`. -/
@[expose] def PolyGrowth (k : ℕ) (ψ : Site → ℝ) : Prop := ∃ B, 0 ≤ B ∧ ∀ x, |ψ x| ≤ B * (1 + siteNorm x) ^ k

variable {t T R : ℝ} {k : ℕ} {ψ f h : Site → ℝ}

theorem PolyGrowth.le_wt (ht : 1 ≤ t) (hψ : PolyGrowth k ψ) : ∃ B, 0 ≤ B ∧ ∀ x, |ψ x| ≤ B * wt t k x := by
  obtain ⟨B, hB, h⟩ := hψ
  have ht0 : 0 < t := one_pos.trans_le ht
  refine ⟨B * t ^ k, by positivity, fun x => (h x).trans ?_⟩
  rw [mul_assoc, wt, ← mul_pow]
  have h1 := Present.siteNorm_nonneg x
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) hB
  rw [mul_add, mul_div_cancel₀ _ ht0.ne']
  linarith

theorem PolyGrowth.summable (ht : 1 ≤ t) (hψ : PolyGrowth k ψ) {A : ℝ} (hf : NormLE t k f A) : Summable fun x => ψ x * f x := by
  obtain ⟨B, -, h⟩ := hψ.le_wt ht
  exact hf.summable_mul h

/-- The sum of a convolution against a function, as the sum of the second factor against the mean of the translates. -/
theorem pairing_right (ht : 0 < t) {A B C : ℝ} (hf : NormLE t k f A) (hh : NormLE t k h B) (hC : 0 ≤ C) (hψ : ∀ x, |ψ x| ≤ C * wt t k x) :
    (∀ z, Summable fun y => f y * ψ (z + y)) ∧ (Summable fun z => (∑' y, f y * ψ (z + y)) * h z) ∧
      ∑' x, ψ x * siteConv f h x = ∑' z, (∑' y, f y * ψ (z + y)) * h z := by
  obtain ⟨h1, -, h2⟩ := pairing ht hf hh hC hψ
  have h3 := (Equiv.prodComm Site Site).summable_iff.2 h1
  have e (z : Site) : ∑' y, f y * h z * ψ (y + z) = (∑' y, f y * ψ (z + y)) * h z := by
    rw [← tsum_mul_right]
    exact tsum_congr fun y => by rw [add_comm y z]; ring
  refine ⟨fun z => ?_, ?_, ?_⟩
  · refine (hf.summable_mul (ψ := fun y => ψ (z + y)) (B := C * wt t k z) fun y => ?_).congr fun y => mul_comm _ _
    exact (hψ _).trans ((mul_le_mul_of_nonneg_left (wt_add ht k z y) hC).trans_eq (by ring))
  · refine h3.prod.congr fun z => ?_
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
    exact e z
  · rw [h2, ← (Equiv.prodComm Site Site).tsum_eq fun p : Site × Site => f p.1 * h p.2 * ψ (p.1 + p.2)]
    refine h3.tsum_prod.trans ?_
    refine tsum_congr fun z => ?_
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
    exact e z

private theorem hasDerivAt_ratio {c : ℝ} (ht : 0 < t) (hc : 0 < c) (p : ℝ) : HasDerivAt (fun r => (r / c) ^ p) (t⁻¹ * (p * (t / c) ^ p)) t := by
  have h1 := ((hasDerivAt_id t).div_const c).rpow_const (p := p) (Or.inl (div_pos ht hc).ne')
  refine h1.congr_deriv ?_
  rw [id, Real.rpow_sub_one (div_pos ht hc).ne']
  field_simp

/-- The inequality at a point where the barrier is reached. -/
private theorem step_algebra {a b c E n₀ m P Q θ G S W F t : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (ha' : a ≤ 7 / 4) (hb : 0 ≤ b) (hbc : b ≤ c) (hE : 1 ≤ E) (hn : 0 ≤ n₀) (hm : 0 ≤ m)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hθ : 0 < θ) (hG : 0 < G) (hF : F = E * (n₀ * P + 4 * m * Q)) (hS : S ≤ (2 + b) * (F + θ * G)) (hW : W ≤ m / 2 * Q) :
    t⁻¹ * (a * (S - (F + θ / 2 * G)) + W) < t⁻¹ * (7 / 4 * b * F + E * (7 / 4 * (n₀ * P) + 15 / 2 * m * Q) + θ / 2 * (4 * (2 + c) * G)) := by
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.2 ht)
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  have hθG : 0 < θ * G := mul_pos hθ hG
  have h1 : S - (F + θ / 2 * G) ≤ (1 + b) * F + (3 / 2 + b) * (θ * G) := by linarith
  have h2 : 0 ≤ (1 + b) * F + (3 / 2 + b) * (θ * G) := by positivity
  have h3 := (mul_le_mul_of_nonneg_left h1 ha).trans (mul_le_mul_of_nonneg_right ha' h2)
  have h4 : 0 ≤ (E - 1) * (m * Q) := mul_nonneg (by linarith) (by positivity)
  have h5 : 0 ≤ (c - b) * (θ * G) := mul_nonneg (by linarith) hθG.le
  have h6 : 0 ≤ b * (θ * G) := by positivity
  have h7 : 7 / 4 * F = E * (7 / 4 * (n₀ * P) + 7 * m * Q) := by rw [hF]; ring
  linarith

/-- **The comparison** (e.crit.test for abstract kernels). -/
theorem comparison (hT : 1 ≤ T) (hTR : T ≤ R) {v w J : ℝ → Site → ℝ} {a : ℝ → ℝ} {V L m : ℝ} (hm : 0 ≤ m)
    (hv : ∀ t ∈ Icc T R, (∀ x, v t (-x) = v t x) ∧ HasSum (v t) 0 ∧ NormLE t (k + 4) (v t) V)
    (hw : ∀ t ∈ Icc T R, (∀ x, w t (-x) = w t x) ∧ HasSum (w t) 0 ∧ NormLE t (k + 4) (w t) (m * (t / R) ^ (-(1 / 8) : ℝ)))
    (hJ : ∀ t ∈ Icc T R, (∀ x, 0 ≤ J t x) ∧ HasSum (J t) 2 ∧ NormLE t (k + 4) (J t) L)
    (ha : ∀ t ∈ Icc T R, 0 ≤ a t ∧ a t ≤ 7 / 4)
    (hd : ∀ t ∈ Icc T R, ∀ ψ : Site → ℝ, PolyGrowth (k + 4) ψ → HasDerivAt (fun r => ∑' x, ψ x * v r x)
      (t⁻¹ * (a t * (∑' x, ψ x * siteConv (J t) (v t) x - ∑' x, ψ x * v t x) + ∑' x, ψ x * w t x)) t)
    (hψ : InClass R k 1 ψ) :
    |∑' x, ψ x * v R x| ≤ Real.exp (7 / 4 * (k * L)) * (V / 2 * (R / T) ^ (-(1 / 4) : ℝ) + 4 * m) := by
  have hT0 : 0 < T := one_pos.trans_le hT
  have hR : 1 ≤ R := hT.trans hTR
  have hR0 : 0 < R := one_pos.trans_le hR
  have hTmem : T ∈ Icc T R := ⟨le_rfl, hTR⟩
  have hRmem : R ∈ Icc T R := ⟨hTR, le_rfl⟩
  have hV : 0 ≤ V := (hv T hTmem).2.2.nonneg hT0
  have hL : 0 ≤ L := (hJ T hTmem).2.2.nonneg hT0
  set c : ℝ := k * L with hc
  have hc0 : 0 ≤ c := by positivity
  set n₀ : ℝ := V / 2 * (T / R) ^ 2 with hn₀
  have hn0 : 0 ≤ n₀ := by positivity
  let F : ℝ → ℝ := fun t => Real.exp (7 / 4 * c * (t / R)) * (n₀ * (t / T) ^ (7 / 4 : ℝ) + 4 * m * (t / R) ^ (15 / 8 : ℝ))
  let G : ℝ → ℝ := fun t => (t / 1) ^ (4 * (2 + c))
  have hgrow {ψ : Site → ℝ} (hψ : InClass R k 1 ψ) : PolyGrowth (k + 4) ψ := hψ.growth hR zero_le_one
  have hF0 {t : ℝ} (ht : 0 < t) : 0 ≤ F t := by positivity
  have hG1 {t : ℝ} (ht : 1 ≤ t) : 1 ≤ G t := Real.one_le_rpow (by rwa [div_one]) (by positivity)
  -- a kernel of sum zero at the length `t`
  have hstart {t : ℝ} (ht : t ∈ Icc T R) {ψ : Site → ℝ} (hψ : InClass R k 1 ψ) : |∑' x, ψ x * v t x| ≤ V / 2 * (t / R) ^ 2 := by
    have ht1 := hT.trans ht.1
    obtain ⟨h1, h2, h3⟩ := hv t ht
    have h4 := hψ.pairing_le (one_pos.trans_le ht1) ht.2 zero_le_one h1 h2 (h3.weight (one_pos.trans_le ht1) (by omega)) ((hgrow hψ).summable ht1 h3)
    linarith
  -- one step
  have hstep {θ : ℝ} (hθ : 0 < θ) (hP : ∀ ψ, InClass R k 1 ψ → ∀ t ∈ Icc T R, |∑' x, ψ x * v t x| ≤ F t + θ * G t) {ψ : Site → ℝ} (hψ : InClass R k 1 ψ) :
      ∀ t ∈ Icc T R, ∑' x, ψ x * v t x ≤ F t + θ / 2 * G t := by
    have hD (t : ℝ) (ht : t ∈ Icc T R) := hd t ht ψ (hgrow hψ)
    have hB (t : ℝ) (ht : 0 < t) : HasDerivAt (fun t => F t + θ / 2 * G t)
        (t⁻¹ * (7 / 4 * (c * (t / R)) * F t + Real.exp (7 / 4 * c * (t / R)) * (7 / 4 * (n₀ * (t / T) ^ (7 / 4 : ℝ)) + 15 / 2 * m * (t / R) ^ (15 / 8 : ℝ)) +
          θ / 2 * (4 * (2 + c) * G t))) t := by
      have h1 : HasDerivAt (fun t => Real.exp (7 / 4 * c * (t / R))) (Real.exp (7 / 4 * c * (t / R)) * (7 / 4 * c * (1 / R))) t :=
        (((hasDerivAt_id t).div_const R).const_mul _).exp
      have h2 := ((hasDerivAt_ratio ht hT0 (7 / 4)).const_mul n₀).add ((hasDerivAt_ratio ht hR0 (15 / 8)).const_mul (4 * m))
      have h3 := (h1.mul h2).add ((hasDerivAt_ratio ht one_pos (4 * (2 + c))).const_mul (θ / 2))
      refine h3.congr_deriv ?_
      simp only [F, G, Pi.add_apply]
      field_simp
      ring
    refine image_le_of_deriv_right_lt_deriv_boundary' (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hD t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) ?_ (fun t ht => (hB t (hT0.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (hB t (hT0.trans_le ht.1)).hasDerivWithinAt) fun t ht he => ?_
    · refine (le_abs_self _).trans ((hstart hTmem hψ).trans ?_)
      have h1 : 1 ≤ Real.exp (7 / 4 * c * (T / R)) := Real.one_le_exp (by positivity)
      have h2 : 0 ≤ 4 * m * (T / R) ^ (15 / 8 : ℝ) := by positivity
      have h3 : 0 ≤ θ / 2 * G T := by positivity
      have h4 : F T = Real.exp (7 / 4 * c * (T / R)) * (n₀ + 4 * m * (T / R) ^ (15 / 8 : ℝ)) := by
        simp only [F]
        rw [div_self hT0.ne', Real.one_rpow, mul_one]
      have h5 := le_mul_of_one_le_left (add_nonneg hn0 h2) h1
      rw [← h4] at h5
      linarith
    · have htm : t ∈ Icc T R := ⟨ht.1, ht.2.le⟩
      have ht1 : 1 ≤ t := hT.trans ht.1
      have ht0 : 0 < t := one_pos.trans_le ht1
      have hs : t / R ≤ 1 := (div_le_one hR0).2 htm.2
      have hs0 : 0 < t / R := div_pos ht0 hR0
      obtain ⟨hJ0, hJ1, hJ2⟩ := hJ t htm
      obtain ⟨-, -, hv3⟩ := hv t htm
      obtain ⟨hw1, hw2, hw3⟩ := hw t htm
      obtain ⟨B, hB0, hBψ⟩ := (hgrow hψ).le_wt ht1
      obtain ⟨h1, h2, h3⟩ := pairing_right ht0 hJ2 hv3 hB0 hBψ
      have hclass := hψ.average ht0 htm.2 hJ0 hJ1 (hJ2.weight ht0 (by omega)) h1
      have hbe : (2 : ℝ) + k * (t / R) * L = 2 + c * (t / R) := by rw [hc]; ring
      rw [hbe] at hclass
      have hb0 : 0 ≤ c * (t / R) := by positivity
      have hpos : 0 < 2 + c * (t / R) := by linarith
      have h4 := hP _ (hclass.div hpos le_rfl hR0) t htm
      simp only [mul_assoc _ (∑' b, J t b * ψ (_ + b)) (v t _), tsum_mul_left] at h4
      rw [abs_mul, abs_of_pos (inv_pos.2 hpos), inv_mul_le_iff₀ hpos, ← h3] at h4
      have h5 := hψ.pairing_le ht0 htm.2 zero_le_one hw1 hw2 (hw3.weight ht0 (by omega)) ((hgrow hψ).summable ht1 hw3)
      have h6 : 1 / 2 * (t / R) ^ 2 * (m * (t / R) ^ (-(1 / 8) : ℝ)) = m / 2 * (t / R) ^ (15 / 8 : ℝ) := by
        rw [show (15 / 8 : ℝ) = ((2 : ℕ) : ℝ) + -(1 / 8) by norm_num, Real.rpow_add hs0, Real.rpow_natCast]
        ring
      rw [h6] at h5
      rw [he]
      exact step_algebra ht0 (ha t htm).1 (ha t htm).2 hb0 (mul_le_of_le_one_right hc0 hs) (Real.one_le_exp (by positivity)) hn0 hm (by positivity) (by positivity) hθ
        (one_pos.trans_le (hG1 ht1)) (by simp only [F, mul_assoc]) ((le_abs_self _).trans h4) ((le_abs_self _).trans h5)
  -- iteration
  have hall (n : ℕ) : ∀ ψ, InClass R k 1 ψ → ∀ t ∈ Icc T R, |∑' x, ψ x * v t x| ≤ F t + (V / 2 + 1) * (1 / 2) ^ n * G t := by
    induction n with
    | zero =>
      intro ψ hψ t ht
      have ht1 := hT.trans ht.1
      have h1 := hstart ht hψ
      have h2 : (t / R) ^ 2 ≤ 1 := pow_le_one₀ (by have := one_pos.trans_le ht1; positivity) ((div_le_one hR0).2 ht.2)
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ V / 2)
      have h4 := le_mul_of_one_le_right (by positivity : 0 ≤ V / 2 + 1) (hG1 ht1)
      have h5 := hF0 (one_pos.trans_le ht1)
      rw [pow_zero, mul_one]
      linarith
    | succ n ih =>
      intro ψ hψ t ht
      have hθ : 0 < (V / 2 + 1) * (1 / 2) ^ n := by positivity
      have h1 := hstep hθ ih hψ t ht
      have h2 := hstep hθ ih hψ.neg t ht
      simp only [neg_mul, tsum_neg] at h2
      rw [show (V / 2 + 1) * (1 / 2) ^ (n + 1) = (V / 2 + 1) * (1 / 2) ^ n / 2 by ring]
      exact abs_le.2 ⟨by linarith, h1⟩
  have hlim : Tendsto (fun n : ℕ => F R + (V / 2 + 1) * (1 / 2) ^ n * G R) atTop (𝓝 (F R + (V / 2 + 1) * 0 * G R)) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).mul_const _).const_add _
  have h1 := ge_of_tendsto' hlim fun n => hall n ψ hψ R hRmem
  refine h1.trans_eq ?_
  simp only [F]
  rw [div_self hR0.ne', Real.one_rpow, mul_one, mul_zero, zero_mul, add_zero, mul_one]
  congr 2
  rw [hn₀, mul_assoc]
  congr 1
  have h2 : 0 < R / T := div_pos hR0 hT0
  rw [show T / R = (R / T)⁻¹ by rw [inv_div], inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg h2.le, ← Real.rpow_add h2]
  norm_num

end Phi44Eps.Proofs.Comparison
