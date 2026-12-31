module

public import Phi44Eps.Proofs.S8.Profile.Weights
public import Phi44Eps.Statements.S7.WeakStatements
public import Phi44Eps.Statements.S8.GaussianCutoff
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S7.Bounds.KernelMoments
import Phi44Eps.Proofs.S7.Bounds.Numbers
import Phi44Eps.Proofs.S7.Bounds.Operations
import Phi44Eps.Proofs.S7.Bounds.PairMoments
import Phi44Eps.Proofs.S7.Bounds.ProfileSums
import Phi44Eps.Proofs.S7.Bounds.Quartic
import Phi44Eps.Proofs.S7.Loops.Proof
import Phi44Eps.Proofs.S8.Cutoff.ExpMoment
import Phi44Eps.Proofs.S8.Cutoff.Flow
import Phi44Eps.Proofs.S8.Cutoff.Moments

/-!
# The bounds e.crit.etabound

Paper `paper/phi44eps.tex`, lines 2489 and 2529–2535. In the norm `∑ₓ |f(x)| (1+|x|/R)^k` the kernels `K_R`, `P_R`, `P_R⁰` are bounded, and `η_R` is at most `C_k g_R`.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.Comparison

variable {R : ℝ}

theorem one_add_pow_le_two (m : ℕ) {s : ℝ} (hs : 0 ≤ s) : (1 + s) ^ m ≤ 2 ^ m * (1 + s ^ m) := by
  have h1 : 1 + s ≤ 2 * max 1 s := by linarith [le_max_left 1 s, le_max_right 1 s]
  have h2 : max 1 s ^ m ≤ 1 + s ^ m := by
    rcases max_cases 1 s with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · rw [one_pow]; linarith [pow_nonneg hs m]
    · linarith
  refine (pow_le_pow_left₀ (by positivity) h1 m).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem wt_eq (hR : 0 < R) (m : ℕ) (x : Site) : wt R m x = (1 + ‖scaledSite R x‖) ^ m := by
  rw [wt, Present.norm_scaled hR, inv_mul_eq_div]

/-- A probability on the lattice with a bounded moment. -/
theorem normLE_of_moment (hR : 0 < R) {m : ℕ} {C : ℝ} (hC : 0 ≤ C) {f : Site → ℝ} (hf : ∀ x, 0 ≤ f x) (h1 : HasSum f 1)
    (h : ∑' x, ENNReal.ofReal (f x) * ENNReal.ofReal (‖scaledSite R x‖ ^ m) ≤ ENNReal.ofReal C) : NormLE R m f (2 ^ m * (1 + C)) := by
  simp only [← ENNReal.ofReal_mul (hf _)] at h
  obtain ⟨h2, h3⟩ := Present.summable_of_ofReal (fun x => mul_nonneg (hf x) (by positivity)) ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal hC] at h3
  refine normLE_of_le hR ((h1.summable.add h2).mul_left (2 ^ m)) ?_ fun x => ?_
  · rw [tsum_mul_left, h1.summable.tsum_add h2, h1.tsum_eq]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [abs_of_nonneg (hf x), wt_eq hR]
    exact (mul_le_mul_of_nonneg_left (one_add_pow_le_two m (norm_nonneg _)) (hf x)).trans_eq (by ring)

theorem exists_kernel_norm (m : ℕ) : ∃ C, 0 ≤ C ∧ ∀ R, 1 ≤ R → NormLE R m (smoothingKernel R) C := by
  obtain ⟨C, hC, h⟩ := Present.exists_kernel_moment m
  refine ⟨2 ^ m * (1 + C), by positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := one_pos.trans_le hR
  refine normLE_of_moment hR0 hC.le (Kernels.heatKernel_nonneg (sq_nonneg R)) (Kernels.hasSum_heatKernel (sq_nonneg R)) ?_
  have h1 (x : Site) : ENNReal.ofReal (smoothingKernel R x) * ENNReal.ofReal (‖scaledSite R x‖ ^ m) =
      ENNReal.ofReal (R⁻¹ ^ m) * (ENNReal.ofReal (smoothingKernel R x) * ENNReal.ofReal (siteNorm x ^ m)) := by
    rw [Present.norm_scaled hR0, mul_pow, ENNReal.ofReal_mul (by positivity)]
    ring
  rw [tsum_congr h1, ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl (h R hR)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), inv_pow]
  congr 1
  field_simp

/-- The weights `d_R G_R⁰(x)` of `P_R⁰`. -/
@[expose] noncomputable def freeWeight (ε R : ℝ) (x : Site) : ℝ := cutMass ε R * gaussianCutKernel ε R x

section Free

variable {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5)
include hε hε1

theorem freeWeight_nonneg (hR : 0 < R) (x : Site) : 0 ≤ freeWeight ε R x :=
  mul_nonneg (Cutoff.cutMass_pos hε hε1 hR).le (((gaussianCutoffKernel ε hε hε1).1 R hR).1 x)

theorem hasSum_freeWeight (hR : 0 < R) : HasSum (freeWeight ε R) 1 := by
  have h := ((gaussianCutoffKernel ε hε hε1).1 R hR).2.1.mul_left (cutMass ε R)
  rwa [mul_inv_cancel₀ (Cutoff.cutMass_pos hε hε1 hR).ne'] at h

end Free

theorem exists_free_norm (m : ℕ) : ∃ C, 0 ≤ C ∧ ∀ ε, 0 ≤ ε → ε ≤ 1 / 5 → ∀ R, 1 ≤ R → NormLE R m (freeWeight ε R) C := by
  obtain ⟨C, h⟩ := gaussianProfileMoments m
  refine ⟨2 ^ m * (1 + max C 0), by positivity, fun ε hε hε1 R hR => ?_⟩
  have hR0 : 0 < R := one_pos.trans_le hR
  obtain ⟨-, h1, h2⟩ := h ε hε hε1 R hR
  refine normLE_of_moment hR0 (le_max_right _ _) (freeWeight_nonneg hε hε1 hR0) (hasSum_freeWeight hε hε1 hR0) ?_
  have h3 := ENNReal.ofReal_le_ofReal (h2.trans (le_max_left C 0))
  rw [ofReal_integral_eq_lintegral_ofReal h1 (.of_forall fun z => by positivity), gaussianProfile, lintegral_sum_measure] at h3
  simpa only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, freeWeight] using h3

/-! ### The critical field -/

variable {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

theorem profile_norm (hR : 0 < R) (hs : ShapeSeriesConverge ε g lam R) {m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∫⁻ z, ENNReal.ofReal (‖z‖ ^ m) ∂runningProfile ε g lam R ≤ ENNReal.ofReal C) : NormLE R m (profileWeight ε g lam R) (2 ^ m * (1 + C)) := by
  rw [lintegral_runningProfile] at h
  exact normLE_of_moment hR hC hs.profile.1 hs.profile.2 h

private def pairSites : Site ≃ Present.Pin (0 : Fin 2) where
  toFun z := ⟨![0, z], rfl⟩
  invFun x := x.1 1
  left_inv _ := rfl
  right_inv x := by
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i
    · exact x.2.symm
    · rfl

private theorem le_pairDistSum (m : ℕ) {n : ℕ} (z : Fin n → Space) {i j : Fin n} (hij : i ≠ j) : ‖z i - z j‖ ^ m ≤ pairDistSum m z := by
  have key {i j : Fin n} (h : i < j) : ‖z i - z j‖ ^ m ≤ pairDistSum m z := by
    refine le_trans ?_ (single_le_sum (f := fun i => ∑ j ∈ Ioi i, ‖z i - z j‖ ^ m) (fun _ _ => sum_nonneg fun _ _ => by positivity) (mem_univ i))
    exact single_le_sum (f := fun j => ‖z i - z j‖ ^ m) (fun _ _ => by positivity) (mem_Ioi.2 h)
  rcases lt_or_gt_of_ne hij with h | h
  · exact key h
  · rw [norm_sub_rev]; exact key h

/-- The contact `𝒞μ_{2,R}` in the weighted norm. -/
private theorem contact_norm (hp : IsFlowParam ε g lam) (hR : 0 < R) {D : ℝ} (hD : ∀ x, R ^ 3 * smoothingKernel R x ≤ D) (hD0 : 0 ≤ D) {m : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∫⁻ z, ENNReal.ofReal (1 + pairDistSum m z) ∂runningShape ε g lam R 2 ≤ ENNReal.ofReal M) :
    (∀ x : Site, 0 ≤ contactShape R (shapeWeight ε g lam R) (![0, x] : Fin 2 → Site)) ∧
      NormLE R m (fun x => contactShape R (shapeWeight ε g lam R) (![0, x] : Fin 2 → Site)) (D * (2 ^ m * M)) := by
  have hK (x : Site) : 0 ≤ smoothingKernel R x := Kernels.heatKernel_nonneg (sq_nonneg R) x
  have hw (x : Option (Option (Fin 2)) → Site) : 0 ≤ shapeWeight ε g lam R x := Present.shapeWeight_nonneg hp hR (n := 2) (by norm_num) (by simp) x
  have h0 (x : Fin 2 → Site) : 0 ≤ contactShape R (shapeWeight ε g lam R) x :=
    tsum_nonneg fun p => mul_nonneg (mul_nonneg (by positivity) (hK _)) (hw _)
  refine ⟨fun x => h0 _, ?_⟩
  let e : Option (Option (Fin 2)) ≃ Fin (2 * 2) := Fintype.equivFinOfCardEq (by simp)
  let F : (Fin (2 * 2) → Site) → ℝ≥0∞ := fun x => ENNReal.ofReal (shapeWeight ε g lam R x) * ENNReal.ofReal (wt R m (x (e (some (some 1))) - x (e (some (some 0)))))
  have hF : Present.Shift F := fun x c => by
    simp only [F, add_sub_add_right_eq_sub, Present.shapeWeight_shift hp hR x c]
  have h1 := Present.tsum_contact_le hR.le hD hK hw (fun x : Fin 2 → Site => ENNReal.ofReal (wt R m (x 1))) 0
  have h2 : ∑' y : Present.Pin (some (some 0) : Option (Option (Fin 2))), ENNReal.ofReal (shapeWeight ε g lam R y.1) * ENNReal.ofReal (wt R m (y.1 (some (some 1)))) =
      ∑' x : PinnedFamily Site (2 * 2), F x.1 := by
    rw [← Present.tsum_pin_fin hF e (some (some 0))]
    refine tsum_congr fun y => ?_
    simp only [F, Function.comp_apply, Equiv.symm_apply_apply, y.2, sub_zero]
    rw [← Present.shapeWeight_reindex e (y.1 ∘ e.symm)]
    congr 3
    funext i
    simp
  have h3 : ∑' x : PinnedFamily Site (2 * 2), F x.1 ≤ ENNReal.ofReal (2 ^ m * M) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    refine le_trans ?_ (mul_le_mul' le_rfl h)
    rw [lintegral_runningShape, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun x => ?_
    rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    rw [wt_eq hR]
    refine (one_add_pow_le_two m (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
    have h4 : scaledSite R (x.1 (e (some (some 1))) - x.1 (e (some (some 0)))) = scaledSite R (x.1 (e (some (some 1)))) - scaledSite R (x.1 (e (some (some 0)))) := by
      rw [eq_sub_iff_add_eq, ← Present.scaled_add, sub_add_cancel]
    rw [h4]
    exact le_pairDistSum m (fun i => scaledSite R (x.1 i)) (e.injective.ne (by simp))
  rw [h2, ← pairSites.tsum_eq] at h1
  have h4 := h1.trans (mul_le_mul' le_rfl h3)
  rw [← ENNReal.ofReal_mul hD0] at h4
  change ∑' x : Site, ENNReal.ofReal (contactShape R (shapeWeight ε g lam R) (![0, x] : Fin 2 → Site)) * ENNReal.ofReal (wt R m x) ≤ _ at h4
  simp only [← ENNReal.ofReal_mul (h0 _)] at h4
  obtain ⟨h5, h6⟩ := Present.summable_of_ofReal (fun x : Site => mul_nonneg (h0 ![0, x]) (wt_pos hR m x).le) ENNReal.ofReal_ne_top h4
  rw [ENNReal.toReal_ofReal (by positivity)] at h6
  exact normLE_of_le hR h5 h6 fun x => by rw [abs_of_nonneg (h0 _)]

/-- `∑ₓ |η_R(x)| (1+|x|/R)^m ≤ C g_R`. -/
theorem exists_defect_norm (m : ℕ) {P M : ℝ} (hP : 0 ≤ P) (hM : 0 ≤ M) : ∃ C, 0 ≤ C ∧ ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam → 1 ≤ R →
    cutSusceptibility ε g lam R < ⊤ → |runningMass ε g lam R - 1| ≤ 1 / 10 → NormLE R m (profileWeight ε g lam R) P →
    ∫⁻ z, ENNReal.ofReal (1 + pairDistSum m z) ∂runningShape ε g lam R 2 ≤ ENNReal.ofReal (M * runningCoupling ε g lam R) →
    NormLE R m (profileDefect ε g lam R) (C * runningCoupling ε g lam R) := by
  obtain ⟨L, hL⟩ := loopBounds
  obtain ⟨D, hD, hker⟩ := Present.exists_scaledKernel_bound
  obtain ⟨c, hc, X, hX, hstrip⟩ := Present.exists_strip_bounds
  refine ⟨|L| * P + 2 * X ^ 2 * (D * (2 ^ m * M)), by positivity, fun ε g lam R hp hR hχ hy hu hμ => ?_⟩
  have hR0 : 0 < R := one_pos.trans_le hR
  obtain ⟨hs, hρ0, hρ, -⟩ := hL ε g lam R hp hR hχ hy
  have hg := hs.coupling_pos
  obtain ⟨hα1, hα2⟩ := Present.alphaExp_bounds hp
  obtain ⟨hX1, hX2, -, -⟩ := hstrip ε g lam R hp hy
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  obtain ⟨-, h1⟩ := contact_norm hp hR0 (hker R hR) hD.le (by positivity) hμ
  have h2 := (hu.const_mul (massLoop ε g lam R)).sub hR0 (h1.const_mul (alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R ^ 2 / 2))
  refine h2.mono ?_
  have h3 : |massLoop ε g lam R| ≤ |L| * runningCoupling ε g lam R := by
    rw [abs_of_nonneg hρ0]
    exact hρ.trans (mul_le_mul_of_nonneg_right (le_abs_self L) hg.le)
  have h4 : |alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R ^ 2 / 2| ≤ 2 * X ^ 2 := by
    have hc0 : 0 ≤ scaledChi ε g lam R := hc.le.trans hX1
    have h5 : 0 ≤ alphaExp ε * runningMass ε g lam R := mul_nonneg (by linarith) (by linarith)
    rw [abs_of_nonneg (by positivity)]
    have h6 : alphaExp ε * runningMass ε g lam R ≤ 2 * 2 := mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have h7 := mul_le_mul h6 (pow_le_pow_left₀ hc0 hX2 2) (sq_nonneg _) (by norm_num)
    linarith
  have h5 := mul_le_mul_of_nonneg_right h3 hP
  have h6 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ D * (2 ^ m * (M * runningCoupling ε g lam R)))
  calc _ ≤ _ := add_le_add h5 h6
    _ = _ := by ring

end Phi44Eps.Proofs.Comparison
