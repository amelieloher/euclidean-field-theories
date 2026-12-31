module

public import Phi44Eps.Defs.S17.Definitions
import Phi44Eps.Proofs.S5.FiniteSet.Periodic

/-!
# The weighted squares `𝒲_s`

Paper `paper/phi44eps.tex`, lines 7186–7192 and 7275–7292. Elementary rules for `𝒲_s`: monotonicity (`weightedSq_mono`), the sum of the near and the far sites (`weightedSq_le_near_far`), differences
(`weightedSqOn_sub_le`), and the far sites of a function that is bounded by a convolution `𝒦 * b` (`far_conv_le`): far from `x₀` one has `1 ≤ e^{-cl} e^{c|x-x₀|/R}`, and the exponential weight is moved to `𝒦` and
to `b`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.LongLengths

variable {M : ObsModel}

theorem measurable_size (M : ObsModel) (s : ℝ) (x : TorusSite M.N) : Measurable (M.size s x) := by
  unfold ObsModel.size obsSize
  apply Measurable.const_add
  refine Measurable.iSup fun z => ?_
  have h : Measurable fun k : M.Fld => |k z| := continuous_abs.measurable.comp (measurable_pi_apply z)
  exact (h.const_mul _).div_const _

private theorem size_nonneg' {s : ℝ} (hs : 0 ≤ s) (x : TorusSite M.N) (k : M.Fld) : 0 ≤ M.size s x k := zero_le_one.trans (one_le_obsSize hs x k)

private theorem weight_nonneg {R s : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s) (x₀ x : TorusSite M.N) (k : M.Fld) : 0 ≤ (1 + torusNorm (x - x₀) / R) ^ 8 * M.size s x k := by
  have h1 := FiniteSet.torusNorm_nonneg (x - x₀)
  have h2 := size_nonneg' (M := M) hs x k
  positivity

private theorem measurable_weighted {R s : ℝ} (x₀ : TorusSite M.N) {f : M.Fld → M.Fld} (hf : Measurable f) :
    Measurable fun k => ENNReal.ofReal (∑ x, (1 + torusNorm (x - x₀) / R) ^ 8 * M.size s x k * f k x ^ 2) := by
  refine (Finset.measurable_fun_sum _ fun x _ => ?_).ennreal_ofReal
  exact ((measurable_size M s x).const_mul _).mul (((measurable_pi_apply x).comp hf).pow_const 2)

/-- `𝒲_s` is monotone in `|f|`. -/
theorem weightedSq_mono {R s : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s) (h : M.Fld) (x₀ : TorusSite M.N) {f g : M.Fld → M.Fld} (hfg : ∀ k x, |f k x| ≤ |g k x|) :
    M.weightedSq R h x₀ s f ≤ M.weightedSq R h x₀ s g := by
  refine lintegral_mono fun k => ENNReal.ofReal_le_ofReal (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg hR hs x₀ x k))
  exact sq_le_sq.2 (hfg k x)

/-- `𝒲_s[c f] = c² 𝒲_s[f]`. -/
theorem weightedSq_const_mul (R s : ℝ) (h : M.Fld) (x₀ : TorusSite M.N) (f : M.Fld → M.Fld) (c : ℝ) :
    M.weightedSq R h x₀ s (fun k x => c * f k x) = .ofReal (c ^ 2) * M.weightedSq R h x₀ s f := by
  rw [ObsModel.weightedSq, ObsModel.weightedSq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun k => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg c), mul_sum]
  congr 1
  exact sum_congr rfl fun x _ => by ring

/-- `𝒲_s[f - g] ≤ 2𝒲_s[f] + 2𝒲_s[g]`. -/
private theorem weightedSq_sub_le {R s : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s) (h : M.Fld) (x₀ : TorusSite M.N) {f : M.Fld → M.Fld} (g : M.Fld → M.Fld) (hf : Measurable f) :
    M.weightedSq R h x₀ s (fun k x => f k x - g k x) ≤ 2 * M.weightedSq R h x₀ s f + 2 * M.weightedSq R h x₀ s g := by
  have e (G : M.Fld → M.Fld) : 2 * M.weightedSq R h x₀ s G = ∫⁻ k, .ofReal (2 * ∑ x, (1 + torusNorm (x - x₀) / R) ^ 8 * M.size s x k * G k x ^ 2) ∂M.obsLaw s (.ofReal R) h := by
    rw [ObsModel.weightedSq, ← lintegral_const_mul' _ _ (by simp)]
    exact lintegral_congr fun k => by rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hm : Measurable fun k => ENNReal.ofReal (2 * ∑ x, (1 + torusNorm (x - x₀) / R) ^ 8 * M.size s x k * f k x ^ 2) := by
    have := (measurable_weighted (R := R) (s := s) x₀ hf).const_mul 2
    exact (congrArg Measurable (funext fun k => by rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat])).mpr this
  rw [e, e, ← lintegral_add_left hm]
  refine lintegral_mono fun k => ?_
  have hn (G : M.Fld → M.Fld) : 0 ≤ 2 * ∑ x, (1 + torusNorm (x - x₀) / R) ^ 8 * M.size s x k * G k x ^ 2 :=
    mul_nonneg zero_le_two (sum_nonneg fun x _ => mul_nonneg (weight_nonneg hR hs x₀ x k) (sq_nonneg _))
  rw [← ENNReal.ofReal_add (hn f) (hn g)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have h1 := mul_nonneg (weight_nonneg hR hs x₀ x k) (sq_nonneg (f k x + g k x))
  linarith

open Classical in
private theorem measurable_restrict (S : Set (TorusSite M.N)) {f : M.Fld → M.Fld} (hf : Measurable f) : Measurable fun (k : M.Fld) (x : TorusSite M.N) => if x ∈ S then f k x else 0 :=
  Measurable.of_eval fun x => by
    by_cases hx : x ∈ S
    · simp only [hx, ite_true]
      exact (measurable_pi_apply x).comp hf
    · simp only [hx, ite_false, measurable_const]

theorem weightedSqOn_sub_le {R s : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s) (h : M.Fld) (x₀ : TorusSite M.N) (S : Set (TorusSite M.N)) {f : M.Fld → M.Fld} (g : M.Fld → M.Fld) (hf : Measurable f) :
    M.weightedSqOn S R h x₀ s (f - g) ≤ 2 * M.weightedSqOn S R h x₀ s f + 2 * M.weightedSqOn S R h x₀ s g := by
  classical
  have hm := measurable_restrict S hf
  refine le_trans (weightedSq_mono hR hs h x₀ fun k x => ?_) (weightedSq_sub_le hR hs h x₀ (fun k x => if x ∈ S then g k x else 0) hm)
  by_cases hx : x ∈ S <;> simp [hx]

/-- The near and the far sites. -/
theorem weightedSq_le_near_far {R s : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s) (h : M.Fld) (x₀ : TorusSite M.N) (L : ℝ) {f : M.Fld → M.Fld} (hf : Measurable f) :
    M.weightedSq R h x₀ s f ≤ M.weightedSqOn {x | torusNorm (x - x₀) ≤ L} R h x₀ s f + M.weightedSqOn {x | L < torusNorm (x - x₀)} R h x₀ s f := by
  classical
  have hm := measurable_restrict {x | torusNorm (x - x₀) ≤ L} hf
  rw [ObsModel.weightedSqOn, ObsModel.weightedSqOn, ObsModel.weightedSq, ObsModel.weightedSq, ObsModel.weightedSq]
  have hm' := measurable_weighted (R := R) (s := s) x₀ hm
  refine le_of_le_of_eq (lintegral_mono fun k => ?_) (lintegral_add_left hm' _)
  have hn (G : M.Fld) : 0 ≤ ∑ x, (1 + torusNorm (x - x₀) / R) ^ 8 * M.size s x k * G x ^ 2 := sum_nonneg fun x _ => mul_nonneg (weight_nonneg hR hs x₀ x k) (sq_nonneg _)
  rw [← ENNReal.ofReal_add (hn _) (hn _), ← sum_add_distrib]
  refine ENNReal.ofReal_le_ofReal (sum_le_sum fun x _ => ?_)
  by_cases hx : torusNorm (x - x₀) ≤ L
  · simp [hx, not_lt.2 hx]
  · simp [hx, not_le.1 hx]

/-- **The far sites of a convolution** (lines 7284–7292 for a deterministic bound). `hconv` is e.junc.conv with `c₁/2` in the place of `c₁`. -/
theorem far_conv_le {c₁ R s l Q : ℝ} (hc : 0 < c₁) (hR : 0 < R) (hs : 0 ≤ s) (h : M.Fld) (x₀ : TorusSite M.N) {k b : M.Fld} (hk : 0 ≤ k) (hb : 0 ≤ b)
    (hconv : ∀ k b : M.Fld, 0 ≤ k → M.weightedSq R h x₀ s (fun _ => Matrix.circulant k *ᵥ b) ≤ .ofReal (Q * kernelNorm (c₁ / 2) R k ^ 2 * starNormSq (c₁ / 2 / 8) R x₀ b))
    {v : M.Fld → M.Fld} (hv : ∀ q x, |v q x| ≤ (Matrix.circulant k *ᵥ b) x) :
    M.weightedSqOn {x | l * R < torusNorm (x - x₀)} R h x₀ s v ≤
      .ofReal (Real.exp (-(c₁ * l / 8)) * (Q * (∑ x, Real.exp (5 * c₁ / 16 / R * torusNorm x) * k x) ^ 2 * starNormSq (c₁ / 8) R x₀ b)) := by
  classical
  set k' : M.Fld := fun x => k x * Real.exp (c₁ / 16 / R * torusNorm x) with hk'
  set b' : M.Fld := fun x => Real.exp (c₁ / 16 / R * torusNorm (x - x₀)) * b x with hb'
  have hk0 : 0 ≤ k' := fun x => mul_nonneg (hk x) (Real.exp_pos _).le
  have h1 := hconv k' b' hk0
  have e1 : kernelNorm (c₁ / 2) R k' = ∑ x, Real.exp (5 * c₁ / 16 / R * torusNorm x) * k x := by
    refine sum_congr rfl fun x _ => ?_
    rw [hk', mul_assoc, ← Real.exp_add, mul_comm]
    congr 2
    field_simp
    ring
  have e2 : starNormSq (c₁ / 2 / 8) R x₀ b' = starNormSq (c₁ / 8) R x₀ b := by
    refine sum_congr rfl fun x _ => ?_
    simp only [hb']
    rw [mul_pow, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    push_cast
    field_simp
    ring
  rw [e1, e2] at h1
  have e3 : Real.exp (-(c₁ * l / 8)) = Real.exp (-(c₁ * l / 16)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, e3]
  refine le_trans ?_ (mul_le_mul_right h1 _)
  rw [← weightedSq_const_mul]
  refine weightedSq_mono hR.le hs h x₀ fun q x => ?_
  have hpos : 0 ≤ (Matrix.circulant k' *ᵥ b') x := sum_nonneg fun y _ => mul_nonneg (hk0 _) (mul_nonneg (Real.exp_pos _).le (hb y))
  by_cases hx : l * R < torusNorm (x - x₀)
  · simp only [Set.mem_ofPred_eq, hx, ite_true]
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hpos)]
    refine (hv q x).trans ?_
    change ∑ y, k (x - y) * b y ≤ _ * ∑ y, k' (x - y) * b' y
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    have h3 : 1 ≤ Real.exp (-(c₁ * l / 16)) * (Real.exp (c₁ / 16 / R * torusNorm (x - y)) * Real.exp (c₁ / 16 / R * torusNorm (y - x₀))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.one_le_exp ?_
      have h4 := FiniteSet.torusNorm_add_le (x - y) (y - x₀)
      rw [sub_add_sub_cancel] at h4
      have h5 : c₁ / 16 / R * (l * R) ≤ c₁ / 16 / R * (torusNorm (x - y) + torusNorm (y - x₀)) := mul_le_mul_of_nonneg_left (hx.le.trans h4) (by positivity)
      have h6 : c₁ / 16 / R * (l * R) = c₁ * l / 16 := by field_simp
      rw [h6, mul_add] at h5
      linarith
    have h7 := mul_le_mul_of_nonneg_right h3 (mul_nonneg (hk (x - y)) (hb y))
    simp only [hk', hb']
    linarith
  · simp only [Set.mem_ofPred_eq, hx, ite_false, abs_zero]
    exact abs_nonneg _

end Phi44Eps.Proofs.LongLengths
