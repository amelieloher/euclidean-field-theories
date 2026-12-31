module

public import Phi44Eps.Proofs.S9.LinearLoss.PushDecay
public import Phi44Eps.Proofs.S9.LinearLoss.Fast
public import Phi44Eps.Proofs.S9.LinearLoss.MixedRows
import Phi44Eps.Proofs.S9.Transfer.TwoLawKernel
import Phi44Eps.Proofs.S9.BackwardPath.Blend

/-!
# The pushed lattice direction

Paper `paper/phi44eps.tex`, lines 3180 and 3270–3274. Apply the row
estimate to each lattice difference, then interpolate the result in units
of `r` to obtain the function to localize into the test family for `T`.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LinearLoss

open Transfer KernelNorm BackPath

variable {l k : ℕ} {ε : ℝ} {g : ℝ≥0∞} {lam r K c : ℝ}

private theorem pushWeight_shift_le (K c γ : ℝ) (hk : 0 < k) (f : Space → ℝ)
    (a : Fin k → Space → ℝ) (z z' : Space) :
    pushWeight K c γ hk f a z ≤ ENNReal.ofReal (Real.exp ‖z - z'‖) * pushWeight K c γ hk f a z' := by
  rw [pushWeight, pushWeight, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun b => ?_
  have h1 : blur K c γ (join b z) ≤ ENNReal.ofReal (Real.exp ‖z - z'‖) * blur K c γ (join b z') := by
    rw [blur_join, blur_join, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    rw [← mul_assoc]
    have h2 : tail 1 (z - y) ≤ ENNReal.ofReal (Real.exp ‖z - z'‖) * tail 1 (z' - y) := by
      rw [tail, tail, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      simp only [one_mul]
      linarith [norm_sub_le_norm_sub_add_norm_sub z' z y, norm_sub_rev z' z]
    exact mul_le_mul_left h2 _
  calc _ ≤ (∏ s, ENNReal.ofReal |a s (b s)|) * (firstAmp f hk b * (ENNReal.ofReal (Real.exp ‖z - z'‖) * blur K c γ (join b z'))) := mul_le_mul_right (mul_le_mul_right h1 _) _
    _ = _ := by ring

/-- The direction in e.src.B has a smooth interpolation with derivatives
bounded by the integral of the higher cumulants against the heat row. -/
theorem exists_push_bound {ψ : Space → ℝ} {P : ℝ} (hψ : IsLocProfile ψ P) : ∃ C : ℝ, 0 < C ∧
    ∀ {ε : ℝ} {g : ℝ≥0∞} {lam r K c : ℝ}, HasCumulants ε g lam r K c →
      ε ∈ Set.Icc (0 : ℝ) (1 / 5) → ∀ {l : ℕ} {f : Space → ℝ}, IsC2Source f →
      ∀ {a : Fin l → Space → ℝ} {q : Fin l → Space → Space → ℝ}, IsFamily a q →
      ∀ {I : Finset (Fin l)}, (hI : 2 ≤ I.card) → I.card ≤ 4 →
      (∀ z, pushWeight K c (runningCoupling ε g lam r ^ (I.card / 2)) (by omega) f (on I a) z ≠ ⊤) →
      ∃ φ : Space → ℝ, ContDiff ℝ 2 φ ∧
        (∀ z, HasJet (C * (pushWeight K c (runningCoupling ε g lam r ^ (I.card / 2)) (by omega) f (on I a) z).toReal) φ z) ∧
        jetPush (flowKernel ε r) (logZJet ε g lam r) (unitSource ε r f) (latticeDirection ε r a q) I = unitSource ε r φ := by
  obtain ⟨C, hC, hrow⟩ := exists_heatRow_extension
  obtain ⟨D, hD, hblend⟩ := exists_jet_blend_le
  have hP := hψ.pos
  refine ⟨D * (12 * C * P) * Real.exp 4, by positivity, ?_⟩
  intro ε g lam r K c HC hε l f hf a q haq I hI hI4 hfin
  have hr0 := one_pos.trans_le HC.one_le
  have hne : I.Nonempty := card_pos.1 (by omega)
  have haqI : IsFamily (on I a) (on I q) := by
    obtain ⟨E, d, hd, h⟩ := haq.decay
    exact ⟨⟨E, d, hd, fun s => h _⟩, fun s => haq.measurable_weight _, fun s => haq.test _, fun s => haq.measurable_test _⟩
  have hR := rapid_family HC hε hf haq
  let W := logZJet ε g lam r
  let v := latticeDirection ε r a q
  let h := unitSource ε r f
  let G := partialGrad W h v I
  let Q := flowKernel ε r
  let B := pushWeight K c (runningCoupling ε g lam r ^ (I.card / 2)) (by omega) f (on I a)
  let w := jetPush Q W h v I
  set s := (3 + alphaExp ε) / 2
  have hG := hR.grad_tempered I
  have hsum (A : List (Fin 3)) (hA : A.length ≤ 2) (x : Site) :
      Summable fun y => iteratedLatticeDiff A (fun z => Q (z - y)) x * G y := by
    obtain ⟨u, hu, he, hj⟩ := hrow ε hε r HC.one_le A hA x
    dsimp only [Q]
    simp_rw [← congrFun he]
    exact summable_fast_mul (fast_scaled (ε := ε) HC.one_le (fun z => (hj z).abs_le)) hG
  have hdiff (A : List (Fin 3)) (hA : A.length ≤ 2) (x : Site) :
      iteratedLatticeDiff A w x = ∑' y, iteratedLatticeDiff A (fun z => Q (z - y)) x * G y := by
    induction A generalizing x with
    | nil => rfl
    | cons i A ih =>
      have hA' : A.length ≤ 2 := by simp at hA; omega
      change iteratedLatticeDiff A w (x + Pi.single i 1) - iteratedLatticeDiff A w x = _
      rw [ih hA' _, ih hA' _, ← (hsum A hA' _).tsum_sub (hsum A hA' _)]
      exact tsum_congr fun y => by simp only [iteratedLatticeDiff, List.foldr_cons, latticeDiff, sub_mul]
  have hkey (A : List (Fin 3)) (hA : A.length ≤ 2) (x : Site) :
      |iteratedLatticeDiff A w x| ≤ 12 * C * P * r⁻¹ ^ A.length * r ^ (-s) * (B (scaledSite r x)).toReal := by
    obtain ⟨u, hu, he, hj⟩ := hrow ε hε r HC.one_le A hA x
    have E0 : 0 ≤ C * r⁻¹ ^ A.length * r ^ (-s) := by positivity
    have hfast := fast_scaled (ε := ε) HC.one_le (fun z => (hj z).abs_le)
    have h1 := (hR.hasSum I (.inl hfast)).tsum_eq
    rw [hdiff A hA x]
    dsimp only [Q, G, W, h, v]
    simp_rw [← congrFun he]
    rw [h1]
    have h2 := HC.series_le hε hI hI4 hf haqI hψ hu E0 hj
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _)) h2
    rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h3
    refine h3.trans_eq ?_
    dsimp only [B, s]
    ring
  let φ : Space → ℝ := r ^ s • fun z => blend 0 w (r • z)
  have hb : ContDiff ℝ 2 (blend 0 w) := (blend_contDiff 0 w).of_le (by norm_num)
  have hφ : ContDiff ℝ 2 (fun z : Space => blend 0 w (r • z)) := hb.comp (contDiff_id.const_smul r)
  refine ⟨φ, contDiff_const.smul hφ, ?_, ?_⟩
  · intro z m hm
    have hm' : (m : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hm
    have hloc : ∀ (i : Fin m → Fin 3) y, ‖siteToSpace y - r • z‖ ≤ 4 →
        |iteratedLatticeDiff (List.ofFn i) w y| ≤ 12 * C * P * r⁻¹ ^ m * r ^ (-s) * (Real.exp 4 * (B z).toReal) := by
      intro i y hy
      have hd : ‖scaledSite r y - z‖ ≤ 4 := by
        rw [scaledSite, ← inv_smul_smul₀ hr0.ne' z, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr0.le)]
        exact (mul_le_mul_of_nonneg_left hy (inv_nonneg.2 hr0.le)).trans (mul_le_of_le_one_left (by norm_num) (inv_le_one_of_one_le₀ HC.one_le))
      have h2 := pushWeight_shift_le K c (runningCoupling ε g lam r ^ (I.card / 2)) (by omega) f (on I a) (scaledSite r y) z
      have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin z)) h2
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h3
      refine (hkey (List.ofFn i) (by simpa) y).trans ?_
      rw [List.length_ofFn]
      exact mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hd) ENNReal.toReal_nonneg)) (by positivity)
    have hjet := hblend w hm (r • z) _ hloc
    change ‖iteratedFDeriv ℝ m φ z‖ ≤ _
    dsimp only [φ]
    rw [iteratedFDeriv_const_smul_apply (hφ.of_le hm').contDiffAt,
      iteratedFDeriv_comp_const_smul r (hb.of_le hm'), norm_smul, norm_smul, norm_pow,
      Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _), Real.norm_of_nonneg hr0.le]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hjet (pow_nonneg hr0.le _)) (Real.rpow_nonneg hr0.le _)).trans_eq ?_
    have e1 : r ^ s * r ^ (-s) = 1 := by rw [← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero]
    have e2 : r ^ m * r⁻¹ ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ hr0.ne', one_pow]
    calc _ = D * (12 * C * P) * Real.exp 4 * (r ^ m * r⁻¹ ^ m) * (r ^ s * r ^ (-s)) * (B z).toReal := by ring
      _ = _ := by rw [e1, e2, mul_one, mul_one]
  · funext y
    change w y = unitSource ε r φ y
    simp only [unitSource, φ, Pi.smul_apply, smul_eq_mul, scaledSite, smul_inv_smul₀ hr0.ne', blend_site]
    rw [← mul_assoc, ← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero, one_mul]

end Phi44Eps.Proofs.LinearLoss
