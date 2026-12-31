module

public import Phi44Eps.Proofs.S10.Calculus.Localize
public import Phi44Eps.Proofs.S10.Unique.Late
public import Phi44Eps.Proofs.S10.Unique.Limit
import Phi44Eps.Proofs.S7.Series.Shape
import Phi44Eps.Proofs.S9.Transfer.Values
import Phi44Eps.Proofs.S10.ZeroSourceForm.Identity
import Phi44Eps.Proofs.S10.Unique.Joint
import Phi44Eps.Proofs.S10.Unique.Moments
import Phi44Eps.Proofs.S10.Unique.Riemann
import Phi44Eps.Proofs.S10.Unique.Separate

/-!
# The measures `μ_{n,R}` converge

Paper `paper/phi44eps.tex`, line 3536, Step 3 of the proof of Proposition 10.1. By the exact identity of (e.fix.zero) and the Riemann sums, `∫∫ ∏ q_i(a+z_i) da dμ_{n,R}` converges to `(-1)^{n-1} χ̄_*^{-2n} d^{2n}W_*(0)[q₁,…,q_{2n}]` for
`q_i ∈ C_c(ℝ³)` (`tendsto_form`). So all limits of the measures along finer filters have the same forms, and they are equal (`measure_ext_of_tupleInt`). As the moments are bounded, the measures converge (`exists_limit_shape`).
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FixedUnique

variable {ε : ℝ} {κ : Type} {l : Filter κ} {g : κ → ℝ≥0∞} {lam N : κ → ℝ}

/-- `χ̄_R → χ̄_* = y_*/d₁`. -/
theorem IsGood.tendsto_scaledChi (H : IsGood ε l g lam N) (h1 : ε < 1) : Tendsto (fun k => scaledChi ε (g k) (lam k) (N k)) l (𝓝 (fixedMass ε / cutMass ε 1)) :=
  (H.mass.div_const (cutMass ε 1)).congr fun k => by rw [runningMass_eq_mul_scaledChi, mul_div_cancel_left₀ _ (cutMass_one_pos h1).ne']

theorem IsGood.hasMoments (H : IsGood ε l g lam N) {n : ℕ} (hn : 1 ≤ n) : HasMoments l fun k => runningShape ε (g k) (lam k) (N k) n := fun p => H.moment n p hn

/-- `μ_{n,R}` is carried by the configurations with the first point at the origin. (The proof is that of `FixedData.ae_runningShape`.) -/
private theorem ae_shape {g : ℝ≥0∞} {lam R : ℝ} (n : ℕ) (hn : 0 < 2 * n) : ∀ᵐ z ∂runningShape ε g lam R n, z ⟨0, hn⟩ = 0 := by
  have hm : Measurable fun z : Fin (2 * n) → Space => ENNReal.ofReal ‖z ⟨0, hn⟩‖ := by fun_prop
  have h : ∫⁻ z, ENNReal.ofReal ‖z ⟨0, hn⟩‖ ∂runningShape ε g lam R n = 0 := by
    rw [lintegral_runningShape, ENNReal.tsum_eq_zero]
    intro x
    have e : scaledSite R (x.1 ⟨0, hn⟩) = 0 := by
      rw [x.2 ⟨0, hn⟩ rfl]
      ext k
      simp [scaledSite, siteToSpace]
    simp [e]
  filter_upwards [(lintegral_eq_zero_iff hm).1 h] with z hz
  simpa using hz

/-- The sum over the lattice and the integral, against `μ_{n,R}`. -/
private theorem abs_integral_sub_le {g : ℝ≥0∞} {lam R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 1 ≤ n) {q : Fin (2 * n) → Space → ℝ} (hq : ∀ i, IsCc (q i)) {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hmass : runningShape ε g lam R n Set.univ ≤ ENNReal.ofReal C)
    (hd : ∀ z : Fin (2 * n) → Space, |R ^ (-3 : ℝ) * ∑' x : Site, ∏ i, q i (scaledSite R x + z i) - KernelNorm.tupleInt q z| ≤ δ) :
    |∫ z, R ^ (-3 : ℝ) * ∑' x : Site, ∏ i, q i (scaledSite R x + z i) ∂runningShape ε g lam R n - ∫ z, KernelNorm.tupleInt q z ∂runningShape ε g lam R n| ≤ δ * C := by
  have hfin : IsFiniteMeasure (runningShape ε g lam R n) := ⟨hmass.trans_lt ENNReal.ofReal_lt_top⟩
  let j : Fin (2 * n) := ⟨0, by omega⟩
  obtain ⟨M, hM⟩ := isTuple hq j
  have hs := Transfer.finite_scaled (hq j).2 hR
  have e : (fun z : Fin (2 * n) → Space => R ^ (-3 : ℝ) * ∑ x ∈ hs.toFinset, ∏ i, q i (scaledSite R x + z i)) =ᵐ[runningShape ε g lam R n]
      fun z => R ^ (-3 : ℝ) * ∑' x : Site, ∏ i, q i (scaledSite R x + z i) := by
    filter_upwards [ae_shape n (by omega)] with z hz
    refine congrArg (R ^ (-3 : ℝ) * ·) (tsum_eq_sum fun x hx => prod_eq_zero (mem_univ j) ?_).symm
    rw [show z j = 0 from hz, add_zero]
    by_contra hne
    exact hx (hs.mem_toFinset.2 hne)
  have hc : Continuous fun z : Fin (2 * n) → Space => R ^ (-3 : ℝ) * ∑ x ∈ hs.toFinset, ∏ i, q i (scaledSite R x + z i) :=
    continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_finsetProd _ fun i _ => (hq i).1.comp (by fun_prop))
  have hi2 := hM.integrable_tupleInt (runningShape ε g lam R n)
  have hi1 : Integrable (fun z : Fin (2 * n) → Space => R ^ (-3 : ℝ) * ∑' x : Site, ∏ i, q i (scaledSite R x + z i)) (runningShape ε g lam R n) := by
    refine Integrable.of_bound (hc.aestronglyMeasurable.congr e) (δ + M ^ (2 * n) * ∫ a, |q j a|) (ae_of_all _ fun z => ?_)
    have h1 := abs_le.1 (hd z)
    have h2 := abs_le.1 (hM.abs_tupleInt_le z)
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  rw [← integral_sub hi1 hi2]
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hd z))).trans (mul_le_mul_of_nonneg_left ?_ hδ)
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hC hmass

/-- **The forms converge** (line 3536). -/
theorem IsGood.tendsto_form (H : IsGood ε l g lam N) (H₁ : IsGood ε (atTop : Filter ℝ) (fun _ => 1) (fun _ => criticalMass ε 1) fun R => R) (h1 : ε < 1) (hy : 0 < fixedMass ε)
    {n : ℕ} (hn : 1 ≤ n) {q : Fin (2 * n) → Space → ℝ} (hq : ∀ i, IsCc (q i)) :
    Tendsto (fun k => ∫ z, KernelNorm.tupleInt q z ∂runningShape ε (g k) (lam k) (N k) n) l
      (𝓝 ((-1) ^ (n - 1) * fixedWDeriv ε 0 q / (fixedMass ε / cutMass ε 1) ^ (2 * n))) := by
  have hx : 0 < fixedMass ε / cutMass ε 1 := div_pos hy (cutMass_one_pos h1)
  have hJ : Tendsto (fun k => (-1) ^ (n - 1) * runningWDeriv ε (g k) (lam k) (N k) 0 q / scaledChi ε (g k) (lam k) (N k) ^ (2 * n)) l
      (𝓝 ((-1) ^ (n - 1) * fixedWDeriv ε 0 q / (fixedMass ε / cutMass ε 1) ^ (2 * n))) :=
    ((H.tendsto_deriv H₁ isCc_zero hq).const_mul _).div ((H.tendsto_scaledChi h1).pow _) (pow_pos hx _).ne'
  obtain ⟨C, hC⟩ := H.moment n 0 hn
  have hsub : Tendsto (fun k => ∫ z, KernelNorm.tupleInt q z ∂runningShape ε (g k) (lam k) (N k) n -
      (-1) ^ (n - 1) * runningWDeriv ε (g k) (lam k) (N k) 0 q / scaledChi ε (g k) (lam k) (N k) ^ (2 * n)) l (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun e he => ?_
    set D := max C 0 with hD
    have hD0 : 0 ≤ D := le_max_right _ _
    obtain ⟨r, hr, hsum⟩ := exists_riemann (m := 2 * n) (by omega) hq (show 0 < e / (2 * (D + 1)) by positivity)
    filter_upwards [H.law, hC, H.length.eventually_ge_atTop r] with k k1 k2 k3
    have hid := ZeroSourceForm.lattice_identity hn k1.flow k1.pos k1.chi q fun i => (hq i).2
    have hmass : runningShape ε (g k) (lam k) (N k) n Set.univ ≤ ENNReal.ofReal D := by
      simp only [pow_zero, ENNReal.ofReal_one, lintegral_one] at k2
      exact k2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    have h2 := abs_integral_sub_le (ε := ε) k1.pos hn hq hD0 (by positivity) hmass (hsum (N k) k3)
    have hX := (pow_pos k1.scaledChi_pos (2 * n)).ne'
    have hsq : ((-1 : ℝ) ^ (n - 1)) * (-1) ^ (n - 1) = 1 := by rw [← mul_pow]; norm_num
    have h3 : (-1) ^ (n - 1) * runningWDeriv ε (g k) (lam k) (N k) 0 q / scaledChi ε (g k) (lam k) (N k) ^ (2 * n) =
        ∫ z, N k ^ (-3 : ℝ) * ∑' x : Site, ∏ i, q i (scaledSite (N k) x + z i) ∂runningShape ε (g k) (lam k) (N k) n := by
      rw [hid, ← mul_assoc, ← mul_assoc, hsq, one_mul, mul_div_cancel_left₀ _ hX]
    rw [Real.dist_0_eq_abs, h3, abs_sub_comm]
    refine h2.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  simpa using hsub.add hJ

/-- Every limit of the measures along a finer filter has the first point at the origin and the forms of the fixed point. -/
private theorem limit_form (H : IsGood ε l g lam N) (H₁ : IsGood ε (atTop : Filter ℝ) (fun _ => 1) (fun _ => criticalMass ε 1) fun R => R) (h1 : ε < 1) (hy : 0 < fixedMass ε)
    {n : ℕ} (hn : 1 ≤ n) {l' : Filter κ} [l'.NeBot] (hl : l' ≤ l) {ν : FiniteMeasure (Fin (2 * n) → Space)}
    (hν : Tendsto (fun k => toFinite (runningShape ε (g k) (lam k) (N k) n)) l' (𝓝 ν)) :
    (∀ᵐ z ∂(ν : Measure (Fin (2 * n) → Space)), z ⟨0, by omega⟩ = 0) ∧ ∀ q : Fin (2 * n) → Space → ℝ, (∀ i, IsCc (q i)) →
      ∫ z, KernelNorm.tupleInt q z ∂(ν : Measure (Fin (2 * n) → Space)) = (-1) ^ (n - 1) * fixedWDeriv ε 0 q / (fixedMass ε / cutMass ε 1) ^ (2 * n) := by
  have hm := (H.hasMoments hn).mono hl
  refine ⟨?_, fun q hq => ?_⟩
  · obtain ⟨a1, -, a3⟩ := hm.tendsto_integral hν (F := fun z => ‖z ⟨0, by omega⟩‖) (by fun_prop) (A := 1) (p := 1) fun z => by
      rw [abs_of_nonneg (norm_nonneg _), one_mul, pow_one]
      exact (norm_le_pi_norm z _).trans (by linarith)
    have a4 : ∫ z, ‖z ⟨0, by omega⟩‖ ∂(ν : Measure (Fin (2 * n) → Space)) = 0 := by
      refine tendsto_nhds_unique a3 (tendsto_const_nhds.congr fun k => ?_)
      rw [integral_congr_ae ((ae_shape n (by omega)).mono fun z hz => by rw [hz, norm_zero]), integral_zero]
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun z => norm_nonneg _) a1).1 a4] with z hz
    simpa using hz
  · obtain ⟨M, hM⟩ := isTuple hq ⟨0, by omega⟩
    refine tendsto_nhds_unique (hm.tendsto_integral hν hM.continuous_tupleInt (A := M ^ (2 * n) * ∫ a, |q ⟨0, by omega⟩ a|) (p := 0) fun z => ?_).2.2
      ((H.tendsto_form H₁ h1 hy hn hq).mono_left hl)
    rw [pow_zero, mul_one]
    exact hM.abs_tupleInt_le z

/-- **The measures `μ_{n,R}` converge** along every family. -/
private theorem exists_limit_shape [l.NeBot] (H : IsGood ε l g lam N) (H₁ : IsGood ε (atTop : Filter ℝ) (fun _ => 1) (fun _ => criticalMass ε 1) fun R => R) (h1 : ε < 1)
    (hy : 0 < fixedMass ε) {n : ℕ} (hn : 1 ≤ n) : ∃ ν : FiniteMeasure (Fin (2 * n) → Space), Tendsto (fun k => toFinite (runningShape ε (g k) (lam k) (N k) n)) l (𝓝 ν) := by
  refine (H.hasMoments hn).exists_limit_measure fun U U' ν ν' hU hU' hν hν' => ?_
  obtain ⟨a1, a2⟩ := limit_form H H₁ h1 hy hn hU hν
  obtain ⟨b1, b2⟩ := limit_form H H₁ h1 hy hn hU' hν'
  exact FiniteMeasure.toMeasure_injective (measure_ext_of_tupleInt ⟨0, by omega⟩ a1 b1 fun q hq => (a2 q hq).trans (b2 q hq).symm)

/-- The measures converge to those of the fixed point, against continuous functions of polynomial growth. -/
theorem IsGood.tendsto_shape [l.NeBot] (H : IsGood ε l g lam N) (H₁ : IsGood ε (atTop : Filter ℝ) (fun _ => 1) (fun _ => criticalMass ε 1) fun R => R) (h1 : ε < 1) (hy : 0 < fixedMass ε)
    {n : ℕ} (hn : 1 ≤ n) {F : (Fin (2 * n) → Space) → ℝ} (hF : Continuous F) {A : ℝ} {p : ℕ} (hA : ∀ z, |F z| ≤ A * (1 + ‖z‖) ^ p) :
    Integrable F (fixedShape ε n) ∧ (∀ᶠ k in l, Integrable F (runningShape ε (g k) (lam k) (N k) n)) ∧
      Tendsto (fun k => ∫ z, F z ∂runningShape ε (g k) (lam k) (N k) n) l (𝓝 (∫ z, F z ∂fixedShape ε n)) :=
  (H.hasMoments hn).tendsto_integral (IsGood.tendsto_of_exists (fun g lam R => toFinite (runningShape ε g lam R n)) (fun H => exists_limit_shape H H₁ h1 hy hn) H H₁
    (tendsto_nhds_limUnder (exists_limit_shape H₁ H₁ h1 hy hn))) hF hA

/-- The forms of the measures of the fixed point. -/
theorem integral_fixedShape (H₁ : IsGood ε (atTop : Filter ℝ) (fun _ => 1) (fun _ => criticalMass ε 1) fun R => R) (h1 : ε < 1) (hy : 0 < fixedMass ε) {n : ℕ} (hn : 1 ≤ n)
    {q : Fin (2 * n) → Space → ℝ} (hq : ∀ i, IsCc (q i)) :
    ∫ z, KernelNorm.tupleInt q z ∂fixedShape ε n = (-1) ^ (n - 1) * fixedWDeriv ε 0 q / (fixedMass ε / cutMass ε 1) ^ (2 * n) :=
  (limit_form H₁ H₁ h1 hy hn le_rfl (tendsto_nhds_limUnder (exists_limit_shape H₁ H₁ h1 hy hn))).2 q hq

end Phi44Eps.Proofs.FixedUnique
