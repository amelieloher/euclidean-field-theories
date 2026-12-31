module

public import KPZ.Statements.Foundations.Kernel
import KPZ.Proofs.Foundations.Flow.Smoothing.Bounds
import KPZ.Proofs.Foundations.Flow.Smoothing.Calculus
import KPZ.Proofs.Foundations.Flow.Smoothing.Moments
import KPZ.Proofs.Foundations.Locality.Series
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Smoothing and oscillation contraction of the flow

The proof uses the Cole–Hopf representation (Section 8.2) and a uniform positive kernel
bound to obtain the positive-time estimates of Steps 1 and 3 of the proof of Proposition 5.1.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Nat

namespace KPZ.Foundations

private theorem ae_eq_continuous_versions {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {K K' : Ω → Plane × Plane → ℝ} {F : (Plane × Plane) → Ω → ℝ≥0∞}
    (hK : ∀ z, ∀ᵐ ω ∂P, F z ω = ENNReal.ofReal (K ω z))
    (hK' : ∀ z, ∀ᵐ ω ∂P, F z ω = ENNReal.ofReal (K' ω z))
    (hc : ∀ᵐ ω ∂P, Continuous (K ω) ∧ ∀ z, 0 ≤ K ω z)
    (hc' : ∀ᵐ ω ∂P, Continuous (K' ω) ∧ ∀ z, 0 ≤ K' ω z) :
    ∀ᵐ ω ∂P, K ω = K' ω := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (Plane × Plane)
  let : Countable S := hSc.to_subtype
  have he := ae_all_iff.2 fun z : S => (hK z).and (hK' z)
  filter_upwards [hc, hc', he] with ω hω hω' heω
  apply Continuous.ext_on hSd hω.1 hω'.1
  intro z hz
  have h := (heω ⟨z, hz⟩).1.symm.trans (heω ⟨z, hz⟩).2
  simpa only [ENNReal.toReal_ofReal (hω.2 z), ENNReal.toReal_ofReal (hω'.2 z)] using
    congrArg ENNReal.toReal h

theorem flowSmoothing_of (h1 : KernelBound.Stmt) (h2 : FlowBasic.Stmt) : FlowSmoothing.Stmt := by
  intro η d l hd hdl hlt j τ₀ V hτ
  have hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  obtain ⟨C₀, hC₀⟩ := h1 η d l hd hdl hlt j τ₀ V hτ
  let N := 2 * j + 2
  let a := |Real.log (l.toReal ^ 2)| + Real.log ((j ! : ℝ) ^ 2)
  have hfac : 1 ≤ (j ! : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast Nat.factorial_pos j)
  have ha : |Real.log (l.toReal ^ 2)| ≤ a :=
    le_add_of_nonneg_right (Real.log_nonneg hfac)
  have hN : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  let T := 2 * max 1 (C₀ 1)
  have hT : 0 < T := mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨fun p => Real.exp ((p : ℝ) * a) * max 0 (C₀ (p * N)),
    1 - (T ^ 4)⁻¹ / 2, sub_lt_self _ (by positivity), ?_⟩
  intro v hv hvV Ω mΩ P instP ξ hξ s t hst ht
  have hst' : s < t := sub_pos.mp (hτ.trans_le hst)
  obtain ⟨K, B, _, hBreg, hB₁, hBmom, hK, hjet⟩ :=
    hC₀ v hv hvV Ω P ξ hξ s t hst ht
  obtain ⟨_, _, _, _, _, hrepr⟩ := h2 η d v l hd hv hdl hlt Ω P ξ hξ s t hst'.le
  obtain ⟨K', _, hK', hcont⟩ := hrepr hst'
  have he := ae_eq_continuous_versions hK hK'
    (hjet.mono fun ω hω => ⟨hω.1.continuous,
      fun z => (inv_pos.mpr (zero_lt_one.trans_le (hB₁ ω))).le.trans (hω.2 z).1⟩)
    (hcont.mono fun _ hω => ⟨hω.1, fun z => (hω.2.1 z).le⟩)
  have hB : Measurable B := hBreg.mono (Regional.noiseSigma_le hξ.toIsWhiteNoise) le_rfl
  let A (ω : Ω) := a + (N : ℝ) * Real.log (B ω)
  let κ (ω : Ω) := 1 - (B ω ^ 4)⁻¹
  have hfirst : ∫⁻ ω, ENNReal.ofReal (B ω) ∂P ≤ ENNReal.ofReal (C₀ 1) := by
    simpa only [pow_one] using hBmom 1
  refine ⟨A, κ, measurable_const.add (measurable_const.mul hBreg.log),
    measurable_const.sub ((hBreg.pow_const 4).inv),
    fun ω => Smoothing.one_sub_inv_four_mem _ (hB₁ ω),
    Smoothing.integral_contraction_le hB hB₁ _ hfirst,
    fun p => Smoothing.lintegral_exp_log_le hB hB₁ C₀ hBmom a N p, ?_⟩
  filter_upwards [he, hjet, hcont] with ω heω hω hreprω
  have hH (h : Height) (hp : IsPeriodic l h) (y : Plane) :
      Real.exp (flow η d v ξ s t h ω y) = ∫ x in cell l, K ω (x, y) * Real.exp (h x) := by
    rw [heω]
    exact hreprω.2.2 h hp y
  have hlo (z : Plane × Plane) := (hω.2 z).1
  have hhi (z : Plane × Plane) : K ω z ≤ B ω := by
    have hh := (hω.2 z).2 0 (Nat.zero_le j)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans hh
  have hBl : 0 ≤ Real.log (B ω) := Real.log_nonneg (hB₁ ω)
  have hAosc : 2 * Real.log (B ω) ≤ A ω := by
    dsimp only [A]
    have h := mul_le_mul_of_nonneg_right hN hBl
    linarith only [h, ha, abs_nonneg (Real.log (l.toReal ^ 2))]
  have hAheight : |Real.log (l.toReal ^ 2)| + Real.log (B ω) ≤ A ω := by
    dsimp only [A]
    have h := mul_le_mul_of_nonneg_right hN hBl
    linarith only [h, ha, hBl]
  have hAderiv : (j ! : ℝ) ^ 2 * B ω ^ N ≤ Real.exp (A ω) := by
    have hfp : 0 < (j ! : ℝ) ^ 2 := zero_lt_one.trans_le hfac
    dsimp only [A, a]
    rw [Real.exp_add, Real.exp_add, Real.exp_log hfp, Real.exp_nat_mul,
      Real.exp_log (zero_lt_one.trans_le (hB₁ ω))]
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg hfp.le (pow_nonneg (zero_le_one.trans (hB₁ ω)) _))
      (Real.one_le_exp (abs_nonneg _))
  intro h hp
  have hb := Smoothing.kernel_height_bounds hl hlt hω.1.continuous (hB₁ ω) hlo hhi hp (hH h hp)
  have hs := Smoothing.kernel_height_smooth hl hlt hω.1 (hB₁ ω) hlo
    (fun z => (hω.2 z).2) (hH h hp)
  refine ⟨hb.1.trans hAosc, fun x => (hb.2 x).trans (add_le_add_right hAheight _),
    hs.1, fun i hi hij y => (hs.2 i hi hij y).trans hAderiv, ?_⟩
  intro h' hp'
  have hsub : IsPeriodic l (↑(h - h') : Plane → ℝ) := by
    intro b hb x
    change h (x + b) - h' (x + b) = h x - h' x
    rw [hp b hb x, hp' b hb x]
  exact Smoothing.kernel_height_contracts hl hlt hω.1.continuous (hB₁ ω) hlo hhi
    hsub (hH h hp) (hH h' hp')

end KPZ.Foundations
