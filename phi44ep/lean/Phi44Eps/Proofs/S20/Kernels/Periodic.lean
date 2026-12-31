module

public import Phi44Eps.Defs.Core.Running
public import Phi44Eps.Statements.S8.GaussianCutoff
public import Phi44Eps.Proofs.S20.Kernels.Weight
import Phi44Eps.Proofs.Foundations.Fourier.Coefficients
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.Foundations.Fourier.TorusCharacter
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S8.Cutoff.ExpMoment
import Phi44Eps.Proofs.S8.Cutoff.Kernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Weighted sums of periodic kernels

If the kernel of `F(-Δ)` on `ℤ³` is summable, that on the torus is its sum over the sites with a given projection (`hasSum_fibre`). The projection does not increase distances, so
weighted sums on the torus are at most those on `ℤ³` (`nonneg_and_wsum_le`). The exponential moments of `e^{r²Δ}` and of `G_r⁰` at the length `r` (`paper/phi44eps.tex`, line 2489) therefore give
polynomial moments on every torus: `wsum_heat_le` and `wsum_gauss_le`.
-/

public section

open Finset

namespace Phi44Eps.Proofs.LowerKernel

variable {N : ℕ} [NeZero N]

/-- The kernel on the torus is the sum of the kernel on `ℤ³` over the sites with a given projection. -/
theorem hasSum_fibre {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Ici 0)) (hs : Summable (laplaceKernel F)) (x : TorusSite N) :
    HasSum (fun z : Site => if torusProj N z = x then laplaceKernel F z else 0) (torusLaplaceKernel N F x) := by
  classical
  have hk (k : TorusSite N) : HasSum (fun z : Site => (laplaceKernel F z : ℂ) * Fourier.torusChar k (x - torusProj N z))
      ((F (lapSymbol (torusMomentum k)) : ℝ) * Fourier.torusChar k x) := by
    have h := (Fourier.summable_latticeFourier hs (torusMomentum k)).hasSum
    change HasSum _ (Phi44Eps.latticeFourier (laplaceKernel F) (torusMomentum k)) at h
    rw [latticeFourier.2.2.2.1 F hF hs] at h
    refine (h.mul_right (Fourier.torusChar k x)).congr_fun fun z => ?_
    have hc : Complex.exp (-(momentumDot (torusMomentum k) z : ℂ) * Complex.I) = Fourier.torusChar k (-torusProj N z) := by
      have hn : -torusProj N z = torusProj N (-z) := by funext i; simp [torusProj]
      rw [hn, ← Fourier.exp_momentumDot_torusMomentum, Fourier.momentumDot_neg_right, Complex.ofReal_neg]
    rw [hc, sub_eq_add_neg, Fourier.torusChar_add_right]
    ring
  have hs := (hasSum_sum fun k (_ : k ∈ Finset.univ) => hk k).mul_left (((N : ℂ)⁻¹) ^ 3)
  rw [← Fourier.torusLaplaceKernel_eq_sum_char F x] at hs
  refine Complex.hasSum_ofReal.mp (hs.congr_fun fun z => ?_)
  rw [← Finset.mul_sum, Fourier.sum_torusChar]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  by_cases h : torusProj N z = x
  · rw [ite_eq_left h, ite_eq_left (sub_eq_zero.mpr h.symm)]
    field_simp
  · rw [ite_eq_right h, ite_eq_right fun h' => h (sub_eq_zero.mp h').symm]
    simp

/-- Weighted sums on the torus are at most those on `ℤ³`. -/
theorem nonneg_and_wsum_le {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Ici 0)) (hs : Summable (laplaceKernel F)) (h0 : ∀ z, 0 ≤ laplaceKernel F z)
    {r B : ℝ} (hr : 0 < r) (M : ℕ) (hB : ∀ s : Finset Site, ∑ z ∈ s, laplaceKernel F z * (1 + siteNorm z / r) ^ M ≤ B) :
    (∀ x : TorusSite N, 0 ≤ torusLaplaceKernel N F x) ∧ wsum r M (torusLaplaceKernel N F) ≤ B := by
  classical
  have hpos (x : TorusSite N) : 0 ≤ torusLaplaceKernel N F x := (hasSum_fibre hF hs x).nonneg fun z => by split_ifs <;> simp [h0]
  refine ⟨hpos, ?_⟩
  have h := hasSum_sum fun (x : TorusSite N) (_ : x ∈ univ) => (hasSum_fibre hF hs x).mul_right (wt r x ^ M)
  have he : wsum r M (torusLaplaceKernel N F) = ∑ x, torusLaplaceKernel N F x * wt r x ^ M := by
    simp only [wsum, abs_of_nonneg (hpos _)]
  rw [he]
  refine hasSum_le_of_sum_le h fun s => le_trans (sum_le_sum fun z _ => ?_) (hB s)
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wt_pos hr _).le ?_ M) (h0 z)
  unfold wt
  gcongr
  exact torusNorm_torusProj_le z

/-! ### Exponential weights -/

private theorem expRate_single_le {R : ℝ} (hR : 1 ≤ R) (i : Fin 3) {a : ℝ} (ha : a ^ 2 = (1 / (5 * R)) ^ 2) :
    R ^ 2 * Cutoff.expRate (Pi.single i a) ≤ 1 / 10 := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have hrate : Cutoff.expRate (Pi.single i a) = 2 * (Real.cosh a - 1) := by
    rw [Cutoff.expRate, Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, Real.cosh_zero, sub_self, mul_zero])
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
  have hR2 : R ^ 2 * a ^ 2 = 1 / 25 := by
    rw [ha]
    field_simp
    norm_num
  have ha1 : a ^ 2 ≤ 1 / 25 := by
    rw [← hR2]
    exact le_mul_of_one_le_left (sq_nonneg a) (one_le_pow₀ hR)
  have hcosh : Real.cosh a - 1 ≤ a ^ 2 := by
    have h1 := Real.cosh_le_exp_half_sq a
    have h2 := Real.add_one_le_exp (-(a ^ 2 / 2))
    have h3 : Real.exp (-(a ^ 2 / 2)) * Real.exp (a ^ 2 / 2) = 1 := by rw [← Real.exp_add]; simp
    have h4 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (a ^ 2 / 2)).le
    rw [h3] at h4
    have h5 : Real.exp (a ^ 2 / 2) ≤ 2 := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ -(a ^ 2 / 2) + 1) (Real.exp_pos (a ^ 2 / 2)).le
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ a ^ 2 / 2)
    linarith
  rw [hrate]
  have := mul_le_mul_of_nonneg_left hcosh (sq_nonneg R)
  linarith

private theorem expWeight_single (i : Fin 3) (a : ℝ) (x : Site) : Cutoff.expWeight (Pi.single i a) x = Real.exp (a * x i) := by
  rw [Cutoff.expWeight, Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, zero_mul]) (fun h => absurd (Finset.mem_univ i) h),
    Pi.single_eq_same]

/-- Powers of `1 + y` are bounded by exponentials. -/
theorem one_add_pow_le_exp (M : ℕ) {c : ℝ} (hc : 0 < c) {y : ℝ} (hy : 0 ≤ y) :
    (1 + y) ^ M ≤ M.factorial * (c⁻¹ ^ M * Real.exp c) * Real.exp (c * y) := by
  have h := Real.pow_div_factorial_le_exp (c * (1 + y)) (by positivity) M
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  calc (1 + y) ^ M = c⁻¹ ^ M * (c ^ M * (1 + y) ^ M) := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul]
    _ ≤ c⁻¹ ^ M * (Real.exp (c * (1 + y)) * M.factorial) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [mul_add, mul_one, Real.exp_add]; ring

private theorem weight_le_exp {r : ℝ} (hr : 0 < r) (M : ℕ) (z : Site) :
    (1 + siteNorm z / r) ^ M ≤ M.factorial * ((1 / 15 : ℝ)⁻¹ ^ M * Real.exp (1 / 15)) *
      ∑ i, (Cutoff.expWeight (Pi.single i (1 / (5 * r))) z + Cutoff.expWeight (Pi.single i (-(1 / (5 * r)))) z) := by
  have h0 : 0 ≤ siteNorm z := norm_nonneg _
  refine (one_add_pow_le_exp M (c := 1 / 15) (by norm_num) (div_nonneg h0 hr.le)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 3 => |(z i : ℝ)|) Finset.univ_nonempty
  have hmax : siteNorm z ≤ 3 * |(z j : ℝ)| := by
    refine (KernelBounds.siteNorm_le_sum z).trans ((Finset.sum_le_card_nsmul _ _ _ hj).trans_eq ?_)
    simp
  have h1 : 1 / 15 * (siteNorm z / r) ≤ |(z j : ℝ)| / (5 * r) := by
    calc 1 / 15 * (siteNorm z / r) ≤ 1 / 15 * (3 * |(z j : ℝ)| / r) := by gcongr
      _ = _ := by field_simp; ring
  have h2 : Real.exp (|(z j : ℝ)| / (5 * r)) ≤
      Cutoff.expWeight (Pi.single j (1 / (5 * r))) z + Cutoff.expWeight (Pi.single j (-(1 / (5 * r)))) z := by
    rw [expWeight_single, expWeight_single]
    rcases abs_cases (z j : ℝ) with h | h <;> rw [h.1]
    · rw [show (z j : ℝ) / (5 * r) = 1 / (5 * r) * z j by ring]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [show -(z j : ℝ) / (5 * r) = -(1 / (5 * r)) * z j by ring]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  refine (Real.exp_le_exp.mpr h1).trans (h2.trans ?_)
  exact Finset.single_le_sum (f := fun i => Cutoff.expWeight (Pi.single i (1 / (5 * r))) z + Cutoff.expWeight (Pi.single i (-(1 / (5 * r)))) z)
    (fun i _ => add_nonneg (Cutoff.expWeight_nonneg _ _) (Cutoff.expWeight_nonneg _ _)) (Finset.mem_univ j)

/-- Exponential moments at the length `r` bound the polynomial moments. -/
private theorem sum_weight_le {a : Site → ℝ} (ha : ∀ z, 0 ≤ a z) {r B : ℝ} (hr : 1 ≤ r)
    (h : ∀ θ, r ^ 2 * Cutoff.expRate θ ≤ 1 / 10 → ∀ s : Finset Site, ∑ z ∈ s, a z * Cutoff.expWeight θ z ≤ B) (M : ℕ) (s : Finset Site) :
    ∑ z ∈ s, a z * (1 + siteNorm z / r) ^ M ≤ 6 * (M.factorial * ((1 / 15 : ℝ)⁻¹ ^ M * Real.exp (1 / 15))) * B := by
  have hr0 : 0 < r := one_pos.trans_le hr
  set K : ℝ := M.factorial * ((1 / 15 : ℝ)⁻¹ ^ M * Real.exp (1 / 15)) with hK
  have hK0 : 0 ≤ K := by positivity
  calc _ ≤ ∑ z ∈ s, a z * (K * ∑ i, (Cutoff.expWeight (Pi.single i (1 / (5 * r))) z + Cutoff.expWeight (Pi.single i (-(1 / (5 * r)))) z)) :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (weight_le_exp hr0 M z) (ha z)
    _ = K * ∑ i : Fin 3, (∑ z ∈ s, a z * Cutoff.expWeight (Pi.single i (1 / (5 * r))) z +
        ∑ z ∈ s, a z * Cutoff.expWeight (Pi.single i (-(1 / (5 * r)))) z) := by
        simp only [mul_sum, ← sum_add_distrib]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun z _ => by ring
    _ ≤ K * ∑ _i : Fin 3, (B + B) := by
        gcongr with i _
        · exact h _ (expRate_single_le hr i rfl) s
        · exact h _ (expRate_single_le hr i (neg_sq _)) s
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-! ### The heat kernel and the covariance -/

theorem torusHeat_eq (r : ℝ) : torusLaplaceKernel N (fun X => Real.exp (-(r ^ 2 * X))) = torusHeatKernel N (r ^ 2) := by
  funext x
  simp only [torusHeatKernel, neg_mul]

/-- The kernel of `e^{r²Δ}` is nonnegative, and its moments at the length `r` are bounded, on every torus. -/
theorem wsum_heat_le (M : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (r : ℝ), 1 ≤ r → wsum r M (torusHeatKernel N (r ^ 2)) ≤ C := by
  refine ⟨6 * (M.factorial * ((1 / 15 : ℝ)⁻¹ ^ M * Real.exp (1 / 15))) * Real.exp (1 / 10), by positivity, fun N _ r hr => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  refine (nonneg_and_wsum_le (F := fun s => Real.exp (-r ^ 2 * s)) (by fun_prop) (Kernels.hasSum_heatKernel hr2).summable
    (Kernels.heatKernel_nonneg hr2) hr0 M fun s => ?_).2
  refine sum_weight_le (a := heatKernel (r ^ 2)) (Kernels.heatKernel_nonneg hr2) hr (fun θ hθ s => ?_) M s
  refine (sum_le_hasSum s (fun z _ => mul_nonneg (Kernels.heatKernel_nonneg hr2 z) (Cutoff.expWeight_nonneg θ z))
    (Cutoff.hasSum_heatKernel_mul_expWeight hr2 θ)).trans (Real.exp_le_exp.mpr hθ)

/-- The kernel of `(A + D_r)⁻¹` is nonnegative, and `d_r (A + D_r)⁻¹` has bounded moments at the length `r`, on every torus. -/
theorem wsum_gauss_le (M : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (ε r : ℝ), 0 ≤ ε → ε ≤ 1 / 5 → 1 ≤ r →
    (∀ x : TorusSite N, 0 ≤ torusLaplaceKernel N (fun X => (X ^ (alphaExp ε / 2) + cutMultiplier ε r X)⁻¹) x) ∧
    wsum r M (torusLaplaceKernel N fun X => (X ^ (alphaExp ε / 2) + cutMultiplier ε r X)⁻¹) ≤ C * (cutMass ε r)⁻¹ := by
  refine ⟨6 * (M.factorial * ((1 / 15 : ℝ)⁻¹ ^ M * Real.exp (1 / 15))) * 2, by positivity, fun N _ ε r hε hε1 hr => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  have hg := Cutoff.gaussianCutKernel_nonneg hε hε1 hr0
  refine nonneg_and_wsum_le (F := fun X => (X ^ (alphaExp ε / 2) + cutMultiplier ε r X)⁻¹) (Cutoff.continuousOn_inv_cutSymbol hε hε1 hr0)
    (Cutoff.summable_gaussianCutKernel hε hε1 hr0) hg hr0 M fun s => ?_
  refine (sum_weight_le (a := gaussianCutKernel ε r) hg hr (fun θ hθ s =>
    (Cutoff.gaussianCutKernel_nonneg_and_sum_le hε hε1 hr0 hθ).2 s) M s).trans_eq ?_
  rw [inv_div]
  ring

end Phi44Eps.Proofs.LowerKernel
