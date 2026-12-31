module

public import Phi44Eps.Proofs.S8.Profile.Barrier
public import Phi44Eps.Proofs.S8.Profile.Derivative
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S7.Bounds.Numbers
import Phi44Eps.Proofs.S7.Bounds.ProfileSums
import Phi44Eps.Proofs.S7.Coupling.Convolution
import Phi44Eps.Proofs.S7.Loops.Proof
import Phi44Eps.Proofs.S7.Norms.Majorants
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Scaled.Flow

/-!
# The equation of `v_R` and the comparison on the lattice

Paper `paper/phi44eps.tex`, lines 2514–2562: (e.crit.v), (e.crit.etabound) and (e.crit.test). `CriticalRange` collects what the earlier sections give for the critical field at the lengths `R ≥ R_*`.
-/

public section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Phi44Eps.Proofs.Comparison

variable {ε : ℝ} {g : ℝ≥0∞} {lam t R T : ℝ}

/-- The facts on the critical field at all lengths `R ≥ T = R_*` that the comparison uses: (e.flow.moments), Proposition 8.3(i) and (e.crit.slow). -/
structure CriticalRange (Ck : ℕ → ℝ) (Cnk : ℕ → ℕ → ℝ) (C₁ ε : ℝ) (g : ℝ≥0∞) (lam T : ℝ) : Prop where
  param : IsFlowParam ε g lam
  one_lt : 1 < T
  finite : ∀ t, T ≤ t → cutSusceptibility ε g lam t < ⊤
  strip : ∀ t, T ≤ t → |runningMass ε g lam t - 1| ≤ 1 / 10
  mass : ∀ t, T ≤ t → |runningMass ε g lam t - 1| ≤ C₁ * runningCoupling ε g lam t
  rate : ∀ t, T ≤ t → alphaExp ε * runningMass ε g lam t ≤ 7 / 4
  moments : ∀ t, T ≤ t → MomentBounds Ck Cnk ε g lam t
  slow : ∀ t R, T ≤ t → t ≤ R → runningCoupling ε g lam t ≤ (R / t) ^ (1 / 8 : ℝ) * runningCoupling ε g lam R

/-! ### The equation -/

/-- The jumps `(u_R + u_R⁰) K_R`, of mass two. -/
noncomputable def jump (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : Site → ℝ := siteConv (fun x => profileWeight ε g lam R x + freeWeight ε R x) (smoothingKernel R)

/-- `w_R = α(y_R - 1)(u_R⁰ K_R u_R⁰ - u_R⁰) + η_R` (e.crit.v). -/
noncomputable def forcing (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (x : Site) : ℝ :=
  alphaExp ε * (runningMass ε g lam R - 1) * (siteConv (siteConv (freeWeight ε R) (smoothingKernel R)) (freeWeight ε R) x - freeWeight ε R x) + profileDefect ε g lam R x

theorem summable_kernel (R : ℝ) : Summable (smoothingKernel R) := (Kernels.hasSum_heatKernel (sq_nonneg R)).summable

theorem freeWeight_neg (ε R : ℝ) (x : Site) : freeWeight ε R (-x) = freeWeight ε R x := by
  have h (p : Space) : momentumDot p (-x) = -momentumDot p x := by simp [momentumDot]
  simp only [freeWeight, gaussianCutKernel, laplaceKernel, h, Real.cos_neg]

theorem difference_eq (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : profileDifference ε g lam R = fun x => profileWeight ε g lam R x - freeWeight ε R x := rfl

private theorem square_sub {u z K : Site → ℝ} (hu : Summable u) (hz : Summable z) (hK : Summable K) (x : Site) :
    siteConv (siteConv (fun x => u x + z x) K) (fun x => u x - z x) x = siteConv (siteConv u K) u x - siteConv (siteConv z K) z x := by
  have huK := summable_siteConv hu hK
  have hzK := summable_siteConv hz hK
  have h1 : siteConv (siteConv z K) u = siteConv (siteConv u K) z := by rw [siteConv_comm _ u, siteConv_comm z K, ← siteConv_assoc hu hK hz]
  have h2 : Summable fun x => siteConv u K x + siteConv z K x := huK.add hzK
  rw [siteConv_add_left hu hz hK, siteConv_sub_right hu hz h2, siteConv_add_left huK hzK hu, siteConv_add_left huK hzK hz]
  simp only [h1]
  ring

/-- **The equation of `v_R`** (e.crit.v). -/
theorem hasDerivAt_difference (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (x : Site) :
    HasDerivAt (fun r => profileDifference ε g lam r x)
      (R⁻¹ * (alphaExp ε * runningMass ε g lam R * (siteConv (jump ε g lam R) (profileDifference ε g lam R) x - profileDifference ε g lam R x) + forcing ε g lam R x)) R := by
  have hε1 : ε ≤ 1 / 5 := hp.2.1.trans (by norm_num)
  obtain ⟨hs, h1, -⟩ := scaledFlow ε g lam R hp hR hχ
  have h2 := (hasDerivAt_cutMass ε hR).mul (hasDerivAt_green hp.1 hε1 hR x)
  refine ((h1 x).sub h2).congr_deriv ?_
  have hz : siteConv (siteConv (freeWeight ε R) (smoothingKernel R)) (freeWeight ε R) x =
      cutMass ε R * (cutMass ε R * siteConv (siteConv (gaussianCutKernel ε R) (smoothingKernel R)) (gaussianCutKernel ε R) x) := by
    have e : freeWeight ε R = fun x => cutMass ε R * gaussianCutKernel ε R x := rfl
    rw [e, siteConv_const_mul_right, siteConv_const_mul_left, siteConv_const_mul_left]
  have h3 := square_sub hs.profile.2.summable (hasSum_freeWeight hp.1 hε1 hR).summable (summable_kernel R) x
  rw [forcing, jump, difference_eq, h3, jumpWeight, hz]
  simp only [freeWeight]
  ring

theorem difference_neg (hp : IsFlowParam ε g lam) (hR : 0 < R) (x : Site) : profileDifference ε g lam R (-x) = profileDifference ε g lam R x := by
  rw [difference_eq]
  simp only [Coupling.profileWeight_neg hp hR, freeWeight_neg]

theorem jump_neg (hp : IsFlowParam ε g lam) (hR : 0 < R) (x : Site) : jump ε g lam R (-x) = jump ε g lam R x :=
  siteConv_neg (fun x => by rw [Coupling.profileWeight_neg hp hR, freeWeight_neg]) (FlowRunning.smoothingKernel_neg R) x

/-- `w_R` is symmetric, because `v_R` is symmetric at all lengths. -/
theorem forcing_neg (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (x : Site) : forcing ε g lam R (-x) = forcing ε g lam R x := by
  have h1 := hasDerivAt_difference hp hR hχ (-x)
  have h2 : (fun r => profileDifference ε g lam r (-x)) =ᶠ[𝓝 R] fun r => profileDifference ε g lam r x := (lt_mem_nhds hR).mono fun r hr => difference_neg hp hr x
  have h3 := (h1.congr_of_eventuallyEq h2.symm).unique (hasDerivAt_difference hp hR hχ x)
  rw [siteConv_neg (jump_neg hp hR) (difference_neg hp hR), difference_neg hp hR] at h3
  exact add_left_cancel (mul_left_cancel₀ (inv_pos.2 hR).ne' h3)

theorem hasSum_forcing (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : HasSum (forcing ε g lam R) 0 := by
  obtain ⟨-, -, -, h1, -⟩ := loopMasses ε g lam R hp hR hχ
  have h2 := hasSum_freeWeight hp.1 (hp.2.1.trans (by norm_num)) hR
  have h3 := hasSum_siteConv (hasSum_siteConv h2 (Kernels.hasSum_heatKernel (sq_nonneg R))) h2
  have h4 := ((h3.sub h2).mul_left (alphaExp ε * (runningMass ε g lam R - 1))).add h1
  have e : alphaExp ε * (runningMass ε g lam R - 1) * (1 * 1 * 1 - 1) + 0 = 0 := by ring
  rw [e] at h4
  exact h4

/-! ### The bounds in the range -/

variable {Ck : ℕ → ℝ} {Cnk : ℕ → ℕ → ℝ} {C₁ : ℝ}

/-- The constants of (e.crit.etabound) for the exponent `m`. -/
theorem exists_range_norms (hCk : ∀ k, 0 ≤ Ck k) (hCnk : ∀ n k, 0 ≤ Cnk n k) (hC₁ : 0 ≤ C₁) (m : ℕ) : ∃ N, 0 ≤ N ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam T : ℝ}, CriticalRange Ck Cnk C₁ ε g lam T → ∀ t, T ≤ t →
    NormLE t m (profileWeight ε g lam t) N ∧ NormLE t m (freeWeight ε t) N ∧ NormLE t m (profileDifference ε g lam t) N ∧ NormLE t m (jump ε g lam t) N ∧
      NormLE t m (forcing ε g lam t) (N * runningCoupling ε g lam t) := by
  obtain ⟨K, hK0, hK⟩ := exists_kernel_norm m
  obtain ⟨Z, hZ0, hZ⟩ := exists_free_norm m
  set U : ℝ := 2 ^ m * (1 + Ck m) with hU
  have hU0 : 0 ≤ U := by have := hCk m; positivity
  obtain ⟨D, hD0, hD⟩ := exists_defect_norm m hU0 (hCnk 2 m)
  have hW0 : 0 ≤ 2 * C₁ * (Z * K * Z + Z) + D := by positivity
  have hJ0 : 0 ≤ (U + Z) * K := by positivity
  refine ⟨U + Z + (U + Z) * K + (2 * C₁ * (Z * K * Z + Z) + D), by positivity, fun {ε g lam T} h t ht => ?_⟩
  have ht1 : 1 ≤ t := h.one_lt.le.trans ht
  have ht0 : 0 < t := one_pos.trans_le ht1
  have hp := h.param
  have hχ := h.finite t ht
  have hs := (scaledFlow ε g lam t hp ht0 hχ).1
  have hg := hs.coupling_pos
  obtain ⟨h1, h2⟩ := h.moments t ht
  have hu := profile_norm ht0 hs (hCk m) (h1 m)
  have hz := hZ ε hp.1 (hp.2.1.trans (by norm_num)) t ht1
  have hk := hK t ht1
  have h3 := h2 2 m le_rfl
  rw [show 2 - 1 = 1 from rfl, pow_one] at h3
  have hη := hD ε g lam t hp ht1 hχ (h.strip t ht) hu h3
  refine ⟨hu.mono (by linarith), hz.mono (by linarith), (hu.sub ht0 hz).mono (by linarith), ((hu.add ht0 hz).conv ht0 hk).mono (by linarith), ?_⟩
  have h4 := ((((hz.conv ht0 hk).conv ht0 hz).sub ht0 hz).const_mul (alphaExp ε * (runningMass ε g lam t - 1))).add ht0 hη
  refine h4.mono ?_
  obtain ⟨hα1, hα2⟩ := Present.alphaExp_bounds hp
  have h5 : |alphaExp ε * (runningMass ε g lam t - 1)| ≤ 2 * (C₁ * runningCoupling ε g lam t) := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul (by linarith) (h.mass t ht) (abs_nonneg _) zero_le_two
  have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ Z * K * Z + Z)
  have h7 : 0 ≤ (U + Z + (U + Z) * K) * runningCoupling ε g lam t := by positivity
  linarith

/-- **The comparison on the lattice** (e.crit.test), for the critical field in the range of (i) of Proposition 8.3. -/
theorem exists_test_bound (hCk : ∀ k, 0 ≤ Ck k) (hCnk : ∀ n k, 0 ≤ Cnk n k) (hC₁ : 0 ≤ C₁) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam T : ℝ}, CriticalRange Ck Cnk C₁ ε g lam T →
    ∀ R, T ≤ R → ∀ ψ : Site → ℝ, InClass R k 1 ψ → Summable (fun x => ψ x * profileDifference ε g lam R x) ∧
      |∑' x, ψ x * profileDifference ε g lam R x| ≤ C * (runningCoupling ε g lam R + (R / T) ^ (-(1 / 4) : ℝ)) := by
  obtain ⟨N, hN0, hN⟩ := exists_range_norms hCk hCnk hC₁ (k + 4)
  refine ⟨Real.exp (7 / 4 * (k * N)) * (N / 2 + 4 * N), by positivity, fun {ε g lam T} h R hTR ψ hψ => ?_⟩
  have hp := h.param
  have hT1 := h.one_lt
  have hT0 : 0 < T := one_pos.trans hT1
  have hR1 : 1 ≤ R := hT1.le.trans hTR
  have hR0 : 0 < R := one_pos.trans_le hR1
  have hε1 : ε ≤ 1 / 5 := hp.2.1.trans (by norm_num)
  have hg := (scaledFlow ε g lam R hp hR0 (h.finite R hTR)).1.coupling_pos
  refine ⟨PolyGrowth.summable hR1 (hψ.growth hR1 zero_le_one) (hN h R hTR).2.2.1, ?_⟩
  have key := comparison (k := k) hT1.le hTR (v := profileDifference ε g lam) (w := forcing ε g lam) (J := jump ε g lam) (a := fun t => alphaExp ε * runningMass ε g lam t)
    (V := N) (L := N) (m := N * runningCoupling ε g lam R) (by positivity) ?_ ?_ ?_ ?_ ?_ hψ
  · refine key.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h1 : 0 ≤ (R / T) ^ (-(1 / 4) : ℝ) := by positivity
    have h2 : 0 ≤ N * runningCoupling ε g lam R := by positivity
    have h3 : 0 ≤ N * (R / T) ^ (-(1 / 4) : ℝ) := by positivity
    linarith
  · intro t ht
    have ht0 := hT0.trans_le ht.1
    refine ⟨difference_neg hp ht0, ?_, (hN h t ht.1).2.2.1⟩
    have h1 := (scaledFlow ε g lam t hp ht0 (h.finite t ht.1)).1.profile.2.sub (hasSum_freeWeight hp.1 hε1 ht0)
    rwa [sub_self] at h1
  · intro t ht
    have ht0 := hT0.trans_le ht.1
    refine ⟨forcing_neg hp ht0 (h.finite t ht.1), hasSum_forcing hp ht0 (h.finite t ht.1), (hN h t ht.1).2.2.2.2.mono ?_⟩
    have h1 : (R / t) ^ (1 / 8 : ℝ) = (t / R) ^ (-(1 / 8) : ℝ) := by rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    have h2 := h.slow t R ht.1 ht.2
    rw [h1] at h2
    exact (mul_le_mul_of_nonneg_left h2 hN0).trans_eq (by ring)
  · intro t ht
    have ht0 := hT0.trans_le ht.1
    have hs := (scaledFlow ε g lam t hp ht0 (h.finite t ht.1)).1
    refine ⟨siteConv_nonneg (fun x => add_nonneg (hs.profile.1 x) (freeWeight_nonneg hp.1 hε1 ht0 x)) (Kernels.heatKernel_nonneg (sq_nonneg t)), ?_, (hN h t ht.1).2.2.2.1⟩
    have h1 := hasSum_siteConv (hs.profile.2.add (hasSum_freeWeight hp.1 hε1 ht0)) (Kernels.hasSum_heatKernel (sq_nonneg t))
    rwa [mul_one, one_add_one_eq_two] at h1
  · intro t ht
    have h1 := (abs_le.1 (h.strip t ht.1)).1
    obtain ⟨hα1, -⟩ := Present.alphaExp_bounds hp
    exact ⟨mul_nonneg (by linarith) (by linarith), h.rate t ht.1⟩
  · intro t ht ψ hψ
    have ht1 := hT1.trans_le ht.1
    have ht0 := one_pos.trans ht1
    have hχ := h.finite t ht.1
    obtain ⟨-, -, hv, hJ, hw⟩ := hN h t ht.1
    obtain ⟨B, hB, hBψ⟩ := hψ
    have h1 := hasDerivAt_tsum_mul (difference_lipFamily hp ht1 hχ (k + 4)) (hasDerivAt_difference hp ht0 hχ) hB fun x => by
      simpa only [wt, div_one] using hBψ x
    refine h1.congr_deriv ?_
    have hψ' : PolyGrowth (k + 4) ψ := ⟨B, hB, hBψ⟩
    have s1 := hψ'.summable ht1.le (hJ.conv ht0 hv)
    have s2 := hψ'.summable ht1.le hv
    have s3 := hψ'.summable ht1.le hw
    rw [← s1.tsum_sub s2, ← tsum_mul_left, ← ((s1.sub s2).mul_left _).tsum_add s3, ← tsum_mul_left]
    exact tsum_congr fun x => by ring

end Phi44Eps.Proofs.Comparison
