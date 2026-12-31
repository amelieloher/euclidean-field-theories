module

public import Phi44Eps.Defs.S7.WeakRegion
public import Phi44Eps.Statements.S7.FlowStatements
public import Phi44Eps.Proofs.S8.Response.Closed
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.S7.Coupling.Kernel
import Phi44Eps.Proofs.S7.Coupling.Probability
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S7.Series.Shape
import Phi44Eps.Proofs.S8.Response.Derivatives
import Phi44Eps.Proofs.S8.Response.HeatMoment
import Phi44Eps.Proofs.S8.Response.Primes

/-!
# The bounds of the weak region for the weighted sums

Paper `paper/phi44eps.tex`, lines 2000–2007 and 2339–2356. The bounds e.flow.weak and e.flow.weakshape are read for the sums `X = χ_R`, `V₂`, `V₃`, `M`, `D` of `Closed.lean`. With `t = R^α` the factor of
`μ_{n,R}` is `t^n R^{3-3n}/χ_R^{2n}`, and `χ_R/t` lies between two positive absolute constants.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.InsertionResponse

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-! ### Powers of `R` -/

theorem rpow_eps (hR : 0 < R) (ε : ℝ) : R ^ ε = (R ^ alphaExp ε) ^ 2 / R ^ 3 := by
  rw [← Real.rpow_natCast (R ^ alphaExp ε), ← Real.rpow_mul hR.le, ← Real.rpow_natCast R 3, ← Real.rpow_sub hR]
  congr 1
  unfold alphaExp
  push_cast
  ring

theorem rpow_two (ε : ℝ) : R ^ (((2 : ℕ) : ℝ) * alphaExp ε - 3 * (((2 : ℕ) : ℝ) - 1)) = R ^ ε := by rw [runningShape_two_exponent]

theorem rpow_three (hR : 0 < R) (ε : ℝ) : R ^ (((3 : ℕ) : ℝ) * alphaExp ε - 3 * (((3 : ℕ) : ℝ) - 1)) = (R ^ alphaExp ε) ^ 3 / R ^ 6 := by
  rw [← Real.rpow_natCast (R ^ alphaExp ε), ← Real.rpow_mul hR.le, ← Real.rpow_natCast R 6, ← Real.rpow_sub hR]
  congr 1
  push_cast
  ring

/-- `χ_R` is comparable with `R^α` (adapted from the private lemma `scaled_chi_strip` of `Proofs/S7/Coupling/Bounds.lean`). -/
theorem exists_chi_bounds : ∃ m > (0 : ℝ), ∃ M > (0 : ℝ), ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam → 0 < R → |runningMass ε g lam R - 1| ≤ 1 / 10 →
    m * R ^ alphaExp ε ≤ cutChi ε g lam R ∧ cutChi ε g lam R ≤ M * R ^ alphaExp ε := by
  obtain ⟨m, hm, M, hM, hΓ⟩ := KernelBounds.exists_Gamma_bounds
  refine ⟨m / 2, half_pos hm, 2 * M, by positivity, fun ε g lam R hp hR hy => ?_⟩
  have h1 := (abs_le.1 hy).1
  have h2 := (abs_le.1 hy).2
  obtain ⟨hl, hu⟩ := hΓ (1 - alphaExp ε / 2) (by constructor <;> unfold alphaExp <;> linarith only [hp.1, hp.2.1])
  have hG := hm.trans_le hl
  have ht : 0 < R ^ alphaExp ε := Real.rpow_pos_of_pos hR _
  have he : cutChi ε g lam R = Real.Gamma (1 - alphaExp ε / 2) * runningMass ε g lam R * R ^ alphaExp ε := by
    rw [runningMass, cutMass, Real.rpow_neg hR.le]
    generalize Real.Gamma (1 - alphaExp ε / 2) = G at hG
    field_simp
  rw [he]
  constructor
  · refine mul_le_mul_of_nonneg_right ?_ ht.le
    calc m / 2 = m * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul hl (by linarith) (by norm_num) hG.le
  · refine mul_le_mul_of_nonneg_right ?_ ht.le
    calc _ ≤ M * 2 := mul_le_mul hu (by linarith) (by linarith) hM.le
      _ = _ := mul_comm _ _

/-! ### From the measures to the sums -/

private theorem profile_le (h : ShapeSeriesConverge ε g lam R) {B : ℝ} (hB : 0 ≤ B) (hm : ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂runningProfile ε g lam R ≤ ENNReal.ofReal B) :
    ∑' x, profileWeight ε g lam R x * ‖scaledSite R x‖ ^ 2 ≤ B := by
  rw [lintegral_runningProfile] at hm
  simp_rw [← ENNReal.ofReal_mul (h.profile.1 _)] at hm
  exact (Coupling.sum_ofReal_le (fun x => mul_nonneg (h.profile.1 x) (sq_nonneg _)) hB hm).2

private theorem shapeWeight_nonneg (h : ShapeSeriesConverge ε g lam R) (hR : 0 < R) {n : ℕ} (hn : 1 ≤ n) (x : Fin (2 * n) → Site) : 0 ≤ shapeWeight ε g lam R x := by
  rw [shapeWeight_fin]
  exact mul_nonneg (div_nonneg (Real.rpow_nonneg hR.le _) (pow_nonneg h.chi_pos.le _)) ((h.shape n hn).1 x)

private theorem shape_le (h : ShapeSeriesConverge ε g lam R) (hR : 0 < R) {n : ℕ} (hn : 1 ≤ n) {f : (Fin (2 * n) → Space) → ℝ} (hf : ∀ z, 0 ≤ f z) {B : ℝ} (hB : 0 ≤ B)
    (hm : ∫⁻ z, ENNReal.ofReal (f z) ∂runningShape ε g lam R n ≤ ENNReal.ofReal B) :
    (Summable fun x : PinnedFamily Site (2 * n) => shapeWeight ε g lam R x.1 * f fun i => scaledSite R (x.1 i)) ∧
      ∑' x : PinnedFamily Site (2 * n), shapeWeight ε g lam R x.1 * f (fun i => scaledSite R (x.1 i)) ≤ B := by
  rw [lintegral_runningShape] at hm
  simp_rw [← ENNReal.ofReal_mul (shapeWeight_nonneg h hR hn _)] at hm
  exact Coupling.sum_ofReal_le (fun x => mul_nonneg (shapeWeight_nonneg h hR hn _) (hf _)) hB hm

theorem pairDistSum_nonneg (k : ℕ) {m : ℕ} (z : Fin m → Space) : 0 ≤ pairDistSum k z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _

private theorem le_pairDistSum (z : Fin 4 → Space) : ‖z 0 - z 1‖ ^ 2 ≤ pairDistSum 2 z := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.Ioi i, ‖z i - z j‖ ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 4)))
  exact Finset.single_le_sum (f := fun j => ‖z 0 - z j‖ ^ 2) (fun _ _ => sq_nonneg _) (by decide : (1 : Fin 4) ∈ Finset.Ioi (0 : Fin 4))

theorem scaled_dist (hR : 0 < R) (x y : Site) : ‖scaledSite R x - scaledSite R y‖ ^ 2 = siteNorm (x - y) ^ 2 / R ^ 2 := by
  have h : scaledSite R x - scaledSite R y = scaledSite R (x - y) := by
    ext i
    simp [scaledSite, siteToSpace, mul_sub]
  rw [h, Coupling.scaledSite_norm hR, div_pow]

/-- The weight `|x₁-x₂|²` in units of `R`. -/
theorem wDist₂_le (hR : 0 < R) (x : Fin (2 * 2) → Site) : wDist₂ x / R ^ 2 ≤ pairDistSum 2 fun i => scaledSite R (x i) := by
  rw [wDist₂, ← scaled_dist hR]
  exact le_pairDistSum (fun i : Fin 4 => scaledSite R (x i))

/-! ### The bounds -/

private theorem scalar_three {t R X V W C : ℝ} (ht : 0 < t) (hR : 0 < R) (hX : 0 < X) (h : t ^ 3 / R ^ 6 / X ^ 6 * W ≤ C * (t ^ 2 / R ^ 3 / (6 * X ^ 4) * V) ^ 2) :
    W * X ≤ C / 36 * V ^ 2 * (t / X) := by
  have h5 := mul_le_mul_of_nonneg_left h (show 0 ≤ R ^ 6 * X ^ 7 / t ^ 3 by positivity)
  calc _ = R ^ 6 * X ^ 7 / t ^ 3 * (t ^ 3 / R ^ 6 / X ^ 6 * W) := by field_simp
    _ ≤ _ := h5
    _ = _ := by field_simp; ring

private theorem scalar_two {t R X V D C : ℝ} (ht : 0 < t) (hR : 0 < R) (hX : 0 < X) (h : t ^ 2 / R ^ 3 / X ^ 4 / R ^ 2 * D ≤ C * (t ^ 2 / R ^ 3 / (6 * X ^ 4) * V)) :
    D ≤ C / 6 * (V * R ^ 2) := by
  have h5 := mul_le_mul_of_nonneg_left h (show 0 ≤ R ^ 5 * X ^ 4 / t ^ 2 by positivity)
  calc _ = R ^ 5 * X ^ 4 / t ^ 2 * (t ^ 2 / R ^ 3 / X ^ 4 / R ^ 2 * D) := by field_simp
    _ ≤ _ := h5
    _ = _ := by field_simp

private theorem scalar_term (a b d v : ℝ) : a / b * (d * v) = a * v * (d / b) := by ring

private theorem scalar_one {X R : ℝ} (hX : X ≠ 0) (hR : R ≠ 0) (d v : ℝ) : d ^ 2 * v = X * R ^ 2 * (v / X * (d / R) ^ 2) := by field_simp

theorem coupling_eq' (hR : 0 < R) : runningCoupling ε g lam R = (R ^ alphaExp ε) ^ 2 / R ^ 3 / (6 * cutChi ε g lam R ^ 4) * rSum (cutLaw ε g lam R 0) 2 (wOne 2) := by
  rw [FlowRunning.coupling_eq, rpow_eps hR, FlowRunning.cumulantSum, rSum]
  exact congrArg (_ * ·) (tsum_congr fun x => (one_mul _).symm)

/-- The bounds of `M`, `D`, `V₃` in the weak region. -/
theorem exists_weak_bounds {Cw : ℝ} (hCw : 0 ≤ Cw) : ∃ A ≥ (0 : ℝ), ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam → 0 < R → cutSusceptibility ε g lam R < ⊤ →
    |runningMass ε g lam R - 1| ≤ 1 / 10 → WeakBounds Cw ε g lam R →
    0 < rSum (cutLaw ε g lam R 0) 2 (wOne 2) ∧
    rSum (cutLaw ε g lam R 0) 3 (wOne 3) * rSum (cutLaw ε g lam R 0) 1 (wOne 1) ≤ A * rSum (cutLaw ε g lam R 0) 2 (wOne 2) ^ 2 ∧
    rSum (cutLaw ε g lam R 0) 1 wDist₁ ≤ A * (rSum (cutLaw ε g lam R 0) 1 (wOne 1) * R ^ 2) ∧
    rSum (cutLaw ε g lam R 0) 2 wDist₂ ≤ A * (rSum (cutLaw ε g lam R 0) 2 (wOne 2) * R ^ 2) := by
  obtain ⟨m, hm, M, hM, hχb⟩ := exists_chi_bounds
  refine ⟨Cw / (36 * m) + Cw, by positivity, fun ε g lam R hp hR hχ hy hw => ?_⟩
  have h := shapeSeries ε g lam R hp hR hχ
  obtain ⟨hμ, hc⟩ := converge_cut hp hR hχ
  have hX := h.chi_pos
  have hg := h.coupling_pos
  have ht : 0 < R ^ alphaExp ε := Real.rpow_pos_of_pos hR _
  have hXm := (hχb ε g lam R hp hR hy).1
  have hge := coupling_eq' (ε := ε) (g := g) (lam := lam) hR
  have hV : 0 < rSum (cutLaw ε g lam R 0) 2 (wOne 2) := by
    rw [hge] at hg
    exact pos_of_mul_pos_right hg (by positivity)
  have hXe := cutChi_eq hp hR
  rw [← hXe]
  have hA : 0 ≤ Cw / (36 * m) := by positivity
  set X := cutChi ε g lam R
  set t := R ^ alphaExp ε
  set V := rSum (cutLaw ε g lam R 0) 2 (wOne 2)
  refine ⟨hV, ?_, ?_, ?_⟩
  · have h1 := shape_le h hR (n := 3) (by norm_num) (fun z => add_nonneg zero_le_one (pairDistSum_nonneg 2 z)) (by positivity) hw.sextic
    have h2 : t ^ 3 / R ^ 6 / X ^ 6 * rSum (cutLaw ε g lam R 0) 3 (wOne 3) ≤ Cw * runningCoupling ε g lam R ^ 2 := by
      refine le_trans ?_ h1.2
      rw [rSum, ← tsum_mul_left]
      refine (hc.three.mul_left _).tsum_le_tsum (fun x => ?_) h1.1
      have h3 : shapeWeight ε g lam R x.1 = t ^ 3 / R ^ 6 / X ^ 6 * (wOne 3 x.1 * signedCumulant (cutLaw ε g lam R 0) x.1) := by
        rw [shapeWeight_fin 3, rpow_three hR, wOne, one_mul]
      rw [← h3]
      exact le_mul_of_one_le_right (shapeWeight_nonneg h hR (n := 3) (by norm_num) _) (le_add_of_nonneg_right (pairDistSum_nonneg 2 _))
    rw [hge] at h2
    have h4 := scalar_three ht hR hX h2
    refine h4.trans ?_
    have h6 : t / X ≤ 1 / m := by
      rw [div_le_div_iff₀ hX hm]
      linarith
    calc _ ≤ Cw / 36 * V ^ 2 * (1 / m) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = Cw / (36 * m) * V ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCw) (sq_nonneg _)
  · have h1 := profile_le h hCw hw.profile
    have h2 : rSum (cutLaw ε g lam R 0) 1 wDist₁ = X * R ^ 2 * ∑' x, profileWeight ε g lam R x * ‖scaledSite R x‖ ^ 2 := by
      rw [rSum, ← pinnedEquiv.tsum_eq, ← tsum_mul_left]
      refine tsum_congr fun x => ?_
      have h3 : wDist₁ (pinnedEquiv x).1 = siteNorm x ^ 2 := by
        change siteNorm (0 - x) ^ 2 = _
        rw [zero_sub, siteNorm, siteNorm, show siteToSpace (-x) = -siteToSpace x by ext i; simp [siteToSpace], norm_neg]
      have h4 : signedCumulant (cutLaw ε g lam R 0) (pinnedEquiv x).1 = twoPoint (cutLaw ε g lam R 0) x := hμ.pair _
      rw [h3, h4, profileWeight, Coupling.scaledSite_norm hR]
      exact scalar_one hX.ne' hR.ne' _ _
    rw [h2]
    calc _ ≤ X * R ^ 2 * Cw := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Cw * (X * R ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (by positivity)
  · have h1 := shape_le h hR (n := 2) (by norm_num) (fun z => pairDistSum_nonneg 2 z) (by positivity) hw.quartic
    have h2 : t ^ 2 / R ^ 3 / X ^ 4 / R ^ 2 * rSum (cutLaw ε g lam R 0) 2 wDist₂ ≤ Cw * runningCoupling ε g lam R := by
      refine le_trans ?_ h1.2
      rw [rSum, ← tsum_mul_left]
      refine (hc.dist₂.mul_left _).tsum_le_tsum (fun x => ?_) h1.1
      have h3 : shapeWeight ε g lam R x.1 = t ^ 2 / R ^ 3 / X ^ 4 * signedCumulant (cutLaw ε g lam R 0) x.1 := by
        rw [shapeWeight_fin 2, rpow_two, rpow_eps hR]
      refine (scalar_term _ _ _ _).trans_le ?_
      rw [← h3]
      exact mul_le_mul_of_nonneg_left (wDist₂_le hR x.1) (shapeWeight_nonneg h hR (n := 2) (by norm_num) _)
    rw [hge] at h2
    have hVR : 0 ≤ V * R ^ 2 := by positivity
    refine (scalar_two ht hR hX h2).trans (mul_le_mul_of_nonneg_right ?_ hVR)
    linarith

/-- `R³ K_R ≤ C` for `R ≥ 1`. -/
theorem exists_kernel_le : ∃ D > (0 : ℝ), ∀ R : ℝ, 1 ≤ R → ∀ x : Site, smoothingKernel R x ≤ D / R ^ 3 := by
  obtain ⟨D, hD, h⟩ := Coupling.exists_scaledKernel_test
  refine ⟨D, hD, fun R hR x => ?_⟩
  obtain ⟨f, -, h1, h2⟩ := h R hR
  have h3 := (le_abs_self _).trans (h1 (scaledSite R x))
  rw [h2, Coupling.scaledKernel] at h3
  rw [le_div_iff₀ (pow_pos (one_pos.trans_le hR) 3), mul_comm]
  exact h3

end Phi44Eps.Proofs.InsertionResponse
