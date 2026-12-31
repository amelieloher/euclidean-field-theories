module

public import Phi44Eps.Statements.Foundations.FndA.Blocks
import Phi44Eps.Proofs.Foundations.Blocks.WeakLimit
import Phi44Eps.Proofs.Foundations.Blocks.Linearisation
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# One block of signs converges to a quartic spin

Proof of `BlockSpinOneSite.Stmt`. Let `P_N` be the law of `φ_N = η_N ∑ σ(a)`. By `conv_blockLaw` its convolution `Q_N` with a Gaussian law of the variance
`Nη_N² → 0` has the density proportional to `profile (v/(Nη_N)) ^ N`, and the integrals against `Q_N` converge (`tendsto_integral_profile_pow`, with `N = 3g (Nη_N)⁴`).
* The characteristic function of `P_N` is that of `Q_N` times `exp (Nη_N² t²/2)`. So `P_N` converges weakly, by Lévy's theorem.
* By symmetry of the Gaussian law the mean of `exp (c φ²)`, `c ≥ 0`, is at most the one under `Q_N`, which is bounded.
Then `tendsto_integral_of_sq_bound` applies.
-/

public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Phi44Eps.Proofs

namespace Blocks

/-- Adding an independent centred Gaussian variable does not decrease the mean of `exp (c x²)`. -/
private theorem lintegral_exp_sq_le_conv (P : Measure ℝ) (s : ℝ≥0) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (c * x ^ 2)) ∂P ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (c * x ^ 2)) ∂(P ∗ gaussianReal 0 s) := by
  rw [Measure.lintegral_conv (by fun_prop)]
  refine lintegral_mono fun x => ?_
  have hneg : ∫⁻ y, ENNReal.ofReal (Real.exp (c * (x + -y) ^ 2)) ∂gaussianReal 0 s = ∫⁻ y, ENNReal.ofReal (Real.exp (c * (x + y) ^ 2)) ∂gaussianReal 0 s := by
    have h := lintegral_map (μ := gaussianReal 0 s) (f := fun y => ENNReal.ofReal (Real.exp (c * (x + y) ^ 2))) (g := fun y => -y) (by fun_prop) (by fun_prop)
    rw [gaussianReal_map_neg, neg_zero] at h
    exact h.symm
  have hpt : ∀ y : ℝ, 2 * ENNReal.ofReal (Real.exp (c * x ^ 2)) ≤ ENNReal.ofReal (Real.exp (c * (x + y) ^ 2)) + ENNReal.ofReal (Real.exp (c * (x + -y) ^ 2)) := by
    intro y
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hy : 0 ≤ c * y ^ 2 := by positivity
    have h1 : Real.exp (c * (x + y) ^ 2) = Real.exp (c * x ^ 2) * Real.exp (c * y ^ 2) * Real.exp (2 * (c * (x * y))) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have h2 : Real.exp (c * (x + -y) ^ 2) = Real.exp (c * x ^ 2) * Real.exp (c * y ^ 2) * Real.exp (-(2 * (c * (x * y)))) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have h3 : 2 ≤ Real.exp (2 * (c * (x * y))) + Real.exp (-(2 * (c * (x * y)))) := by
      linarith [Real.add_one_le_exp (2 * (c * (x * y))), Real.add_one_le_exp (-(2 * (c * (x * y))))]
    have h4 : Real.exp (c * x ^ 2) ≤ Real.exp (c * x ^ 2) * Real.exp (c * y ^ 2) :=
      le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp hy)
    rw [h1, h2, ← mul_add, mul_comm 2]
    exact mul_le_mul h4 h3 (by norm_num) (by positivity)
  have h := lintegral_mono (μ := gaussianReal 0 s) hpt
  rw [lintegral_const, measure_univ, mul_one, lintegral_add_left (by fun_prop), hneg, ← two_mul] at h
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h

/-- The Gaussian bound passes from the convolution to the law itself. -/
private theorem sq_bound_of_conv {P Q : Measure ℝ} {s : ℝ≥0} (hQ : P ∗ gaussianReal 0 s = Q) {F : ℝ → ℝ} (hF : Continuous F) {C : ℝ}
    (hC : ∀ x, |F x| ≤ C * Real.exp (C * x ^ 2)) (hi : Integrable (fun x => Real.exp (2 * C * x ^ 2)) Q) :
    Integrable (fun x => F x ^ 2) P ∧ ∫ x, F x ^ 2 ∂P ≤ C ^ 2 * ∫ x, Real.exp (2 * C * x ^ 2) ∂Q := by
  have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  have hle := lintegral_exp_sq_le_conv P s (c := 2 * C) (by positivity)
  rw [hQ, ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => (Real.exp_pos _).le)] at hle
  have hiP : Integrable (fun x : ℝ => Real.exp (2 * C * x ^ 2)) P := by
    refine (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (Eventually.of_forall fun x => (Real.exp_pos _).le)).1 ?_
    exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hsq : ∀ x, F x ^ 2 ≤ C ^ 2 * Real.exp (2 * C * x ^ 2) := by
    intro x
    rw [← sq_abs, show C ^ 2 * Real.exp (2 * C * x ^ 2) = (C * Real.exp (C * x ^ 2)) ^ 2 by rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
  have hF2 : Integrable (fun x => F x ^ 2) P := by
    refine (hiP.const_mul (C ^ 2)).mono' (hF.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hsq x
  refine ⟨hF2, (integral_mono hF2 (hiP.const_mul _) hsq).trans ?_⟩
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
  rw [← ofReal_integral_eq_lintegral_ofReal hiP (Eventually.of_forall fun x => (Real.exp_pos _).le)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => (Real.exp_pos _).le)).1 hle

/-- If the convolutions with centred Gaussian laws of variances tending to zero converge weakly, so do the laws. -/
private theorem tendsto_of_conv {P Q : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ} {s : ℕ → ℝ≥0}
    (hQ : ∀ n, (P n : Measure ℝ) ∗ gaussianReal 0 (s n) = Q n) (hs : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 0)) (h : Tendsto Q atTop (𝓝 ν)) :
    Tendsto P atTop (𝓝 ν) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  have h1 := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 h t
  have h2 : Tendsto (fun n => Complex.exp (((s n : ℝ) : ℂ) * t ^ 2 / 2)) atTop (𝓝 1) := by
    have hc : Continuous fun r : ℝ => Complex.exp ((r : ℂ) * t ^ 2 / 2) := by fun_prop
    simpa [Function.comp_def] using (hc.tendsto 0).comp hs
  have h3 := h1.mul h2
  rw [mul_one] at h3
  refine h3.congr fun n => ?_
  rw [← hQ n, charFun_conv, charFun_gaussianReal, mul_assoc, ← Complex.exp_add]
  simp

/-- Signs are bounded, so every continuous function of their sum is integrable. -/
private theorem integrable_block (N : ℕ) (J : Matrix (Fin N) (Fin N) ℝ) (η : ℝ) {F : ℝ → ℝ} (hF : Continuous F) :
    Integrable (fun σ => F (η * ∑ a, σ a)) (ferroLaw ⊤ 1 J 0) := by
  have h1 : ∀ᵐ s ∂singleSpin ⊤ 1, |s| ≤ 1 := by
    rw [singleSpin_top, ae_add_measure_iff]
    exact ⟨(ae_dirac_iff (measurableSet_le (by fun_prop) (by fun_prop))).2 (by simp), (ae_dirac_iff (measurableSet_le (by fun_prop) (by fun_prop))).2 (by simp)⟩
  have h2 : ∀ᵐ σ ∂Measure.pi fun _ : Fin N => singleSpin ⊤ 1, ∀ a, |σ a| ≤ 1 :=
    eventually_all.2 fun a => (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => singleSpin ⊤ 1) (i := a)).eventually h1
  have h3 : ∀ᵐ σ ∂ferroLaw ⊤ 1 J 0, ∀ a, |σ a| ≤ 1 := by
    unfold ferroLaw ferroMeasure
    exact Measure.ae_smul_measure ((withDensity_absolutelyContinuous _ _).ae_le h2) _
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -(|η| * N)) (b := |η| * N)).exists_bound_of_continuousOn hF.continuousOn
  refine Integrable.of_bound (by fun_prop) K (h3.mono fun σ hσ => hK _ (abs_le.1 ?_))
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg η)
  simpa using Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hσ a

end Blocks

open Blocks

theorem blockSpinOneSite : Phi44Eps.BlockSpinOneSite.Stmt := by
  intro g hg0 hg1 F hF ⟨C, hC⟩ μ w
  have ha : 0 < 3 * g.toReal := mul_pos three_pos (ENNReal.toReal_pos hg0.ne' hg1.ne)
  let κ : ℕ → ℝ := fun N => N * blockScale g N
  have hη : ∀ N : ℕ, 0 < N → 0 < blockScale g N := fun N hN => by
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    unfold blockScale
    positivity
  have h0 : ∀ N : ℕ, 0 < N → 0 < κ N := fun N hN => mul_pos (by exact_mod_cast hN) (hη N hN)
  have hκ : ∀ N : ℕ, 0 < N → (N : ℝ) = 3 * g.toReal * κ N ^ 4 := fun N hN => by
    have h := blockScale_pow_four hg0 hg1 hN
    have e : 3 * g.toReal * κ N ^ 4 = 3 * g.toReal * N * ((N : ℝ) ^ 3 * blockScale g N ^ 4) := by simp only [κ]; ring
    rw [e, h, mul_right_comm, mul_inv_cancel₀ ha.ne', one_mul]
  have hw : (fun s : ℝ => Real.exp (-(3 * g.toReal / 12 * s ^ 4))) = w := by
    funext s
    simp only [w]
    ring_nf
  have key : ∀ {G : ℝ → ℝ}, Continuous G → ∀ {C : ℝ}, (∀ s, |G s| ≤ C * Real.exp (C * s ^ 2)) →
      Integrable (fun s => G s * w s) ∧ (∀ᶠ N : ℕ in atTop, Integrable fun s => G s * profile (s / κ N) ^ N) ∧
        Tendsto (fun N : ℕ => ∫ s, G s * profile (s / κ N) ^ N) atTop (𝓝 (∫ s, G s * w s)) := fun hG _ hC => by
    simpa only [← hw] using tendsto_integral_profile_pow ha h0 hκ hG hC
  -- the normalisers
  obtain ⟨hw1, hp1, ht1⟩ := key (G := fun _ => 1) continuous_const (C := 1) (fun s => by simpa using by positivity)
  simp only [one_mul] at hw1 hp1 ht1
  have hwc : Continuous w := by fun_prop
  have hwpos : ∀ s, 0 < w s := fun s => Real.exp_pos _
  have hZ : 0 < ∫ s, w s := integral_density_pos hwc hwpos hw1
  have hFw := (key hF hC).1
  refine ⟨hw1, hZ, hFw, fun N => integrable_block N _ _ hF, ?_⟩
  have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  -- the exponential functions that bound `F²`
  obtain ⟨-, hp2, ht2⟩ := key (G := fun s => Real.exp (2 * C * s ^ 2)) (by fun_prop) (C := max 1 (2 * C)) (fun s => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg s))).trans (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and (hp1.and hp2))
  let p : ℕ → ℝ → ℝ := fun n s => profile (s / κ (n + N₀)) ^ (n + N₀)
  have hn : ∀ n, 0 < n + N₀ := fun n => (hN₀ (n + N₀) (Nat.le_add_left _ _)).1
  have hpi : ∀ n, Integrable (p n) := fun n => (hN₀ (n + N₀) (Nat.le_add_left _ _)).2.1
  have hpc : ∀ n, Continuous (p n) := fun n => (continuous_profile.comp (continuous_id.div_const _)).pow _
  have hpp : ∀ n s, 0 < p n s := fun n s => pow_pos (profile_pos _) _
  let P : ℕ → ProbabilityMeasure ℝ := fun n => ⟨blockLaw (n + N₀) (blockScale g (n + N₀)), isProbabilityMeasure_blockLaw (hn n) (hη _ (hn n)) (hpi n)⟩
  let Q : ℕ → ProbabilityMeasure ℝ := fun n => ⟨densityLaw (p n), isProbabilityMeasure_densityLaw (hpc n) (hpp n) (hpi n)⟩
  let ν : ProbabilityMeasure ℝ := ⟨densityLaw w, isProbabilityMeasure_densityLaw hwc hwpos hw1⟩
  let s : ℕ → ℝ≥0 := fun n => (((n + N₀ : ℕ) : ℝ) * blockScale g (n + N₀) ^ 2).toNNReal
  have hPQ : ∀ n, (P n : Measure ℝ) ∗ gaussianReal 0 (s n) = Q n := fun n => conv_blockLaw (hn n) (hη _ (hn n))
  have hs : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => (3 * g.toReal * κ N ^ 2)⁻¹) atTop (𝓝 0) :=
      (((tendsto_pow_atTop two_ne_zero).comp (tendsto_scale ha h0 hκ)).const_mul_atTop ha).inv_tendsto_atTop
    refine ((tendsto_add_atTop_iff_nat N₀).2 h1).congr fun n => ?_
    have hN' : (0 : ℝ) < ((n + N₀ : ℕ) : ℝ) := by exact_mod_cast hn n
    have hb := hη _ (hn n)
    simp only [s]
    rw [Real.coe_toNNReal _ (by positivity)]
    refine inv_eq_of_mul_eq_one_right (mul_left_cancel₀ hN'.ne' ?_)
    have h := hκ _ (hn n)
    simp only [κ] at h ⊢
    linear_combination -h
  have hQν : Tendsto Q atTop (𝓝 ν) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
    have h1 := (key f.continuous (C := ‖f‖) fun x =>
      (f.norm_coe_le_norm x).trans (le_mul_of_one_le_right (norm_nonneg f) (Real.one_le_exp (by positivity)))).2.2
    have h2 := (tendsto_add_atTop_iff_nat N₀).2 (h1.div ht1 hZ.ne')
    change Tendsto (fun n => ∫ x, f x ∂densityLaw (p n)) atTop (𝓝 (∫ x, f x ∂densityLaw w))
    rw [integral_densityLaw hwc hwpos hw1]
    exact h2.congr fun n => (integral_densityLaw (hpc n) (hpp n) (hpi n) _).symm
  have hPν := tendsto_of_conv hPQ hs hQν
  -- the uniform bound
  have hlim := (tendsto_add_atTop_iff_nat N₀).2 ((ht2.div ht1 hZ.ne').const_mul (C ^ 2))
  have hbound : ∀ᶠ n in atTop, Integrable (fun x => F x ^ 2) (P n : Measure ℝ) ∧
      ∫ x, F x ^ 2 ∂(P n : Measure ℝ) ≤ C ^ 2 * ((∫ x, Real.exp (2 * C * x ^ 2) * w x) / ∫ x, w x) + 1 := by
    filter_upwards [hlim.eventually_le_const (lt_add_one _)] with n h
    have h1 := sq_bound_of_conv (hPQ n) hF hC (integrable_densityLaw (hpc n) (hpp n) (hpi n) (hN₀ (n + N₀) (Nat.le_add_left _ _)).2.2)
    refine ⟨h1.1, h1.2.trans (le_of_eq_of_le ?_ h)⟩
    exact congrArg (C ^ 2 * ·) (integral_densityLaw (hpc n) (hpp n) (hpi n) _)
  have hν2 : Integrable (fun x => F x ^ 2) (ν : Measure ℝ) := by
    refine integrable_densityLaw hwc hwpos hw1 (key (G := fun x => F x ^ 2) (hF.pow 2) (C := max (C ^ 2) (2 * C)) fun x => ?_).1
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hC x) 2).trans ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (le_max_of_le_left (sq_nonneg C))
    push_cast
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg x)
  have hfin := tendsto_integral_of_sq_bound hPν hF hbound hν2
  change Tendsto _ _ (𝓝 (∫ x, F x ∂densityLaw w)) at hfin
  rw [integral_densityLaw hwc hwpos hw1] at hfin
  refine (tendsto_add_atTop_iff_nat N₀).1 (hfin.congr fun n => ?_)
  change ∫ x, F x ∂blockLaw _ _ = _
  rw [blockLaw, integral_map (by fun_prop) hF.aestronglyMeasurable]
  rfl

end Phi44Eps.Proofs
