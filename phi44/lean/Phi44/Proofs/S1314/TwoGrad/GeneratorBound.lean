module

public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Statements.S12.ResponseUpToWavelength
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8b.Exports
import Phi44.Proofs.S1314.TwoGrad.ResponseIncrement
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S1314.TwoGrad.ScaleBounds
import Phi44.Proofs.S1314.TwoGrad.TunedInputs
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Generator bound on the two-gradient increment

The generator formula at line 5234 combines the two response
bounds with the inverse zero-wave norm from (S4).
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.TwoGrad

private theorem lincomb_norm_le {ι : Type*} {μ : Measure (ι → ℝ)}
    {u v w : (ι → ℝ) → ℂ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (hw : MemLp w 2 μ)
    (a b c : ℂ) :
    Real.sqrt (sqNorm μ (fun φ => a * u φ + b * v φ + c * w φ)).toReal ≤
      ‖a‖ * Real.sqrt (sqNorm μ u).toReal + ‖b‖ * Real.sqrt (sqNorm μ v).toReal +
        ‖c‖ * Real.sqrt (sqNorm μ w).toReal := by
  have hh : MemLp (a • u + b • v + c • w) 2 μ := ((hu.const_smul a).add (hv.const_smul b)).add (hw.const_smul c)
  change Real.sqrt (sqNorm μ (a • u + b • v + c • w)).toReal ≤ _
  rw [scalar_norm_eq hh, scalar_norm_eq hu, scalar_norm_eq hv, scalar_norm_eq hw,
    MemLp.toLp_add ((hu.const_smul a).add (hv.const_smul b)) (hw.const_smul c),
    MemLp.toLp_add (hu.const_smul a) (hv.const_smul b), MemLp.toLp_const_smul a hu,
    MemLp.toLp_const_smul b hv, MemLp.toLp_const_smul c hw]
  calc
    _ ≤ ‖a • hu.toLp u + b • hv.toLp v‖ + ‖c • hw.toLp w‖ := norm_add_le _ _
    _ ≤ (‖a • hu.toLp u‖ + ‖b • hv.toLp v‖) + ‖c • hw.toLp w‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ = _ := by simp only [norm_smul]

private theorem generator_coefficients_le {α β R r n q : ℝ}
    (hα : 1 ≤ α) (hβ : 1 ≤ β) (hR : 0 < R) (hr : 0 < r) (hn : 0 ≤ n) (hq : 0 ≤ q) :
    ‖((q * (R ^ 2)⁻¹ / α : ℝ) : ℂ)‖ ≤ q * (R ^ 2)⁻¹ ∧
    ‖((-q * (r ^ 2)⁻¹ / β : ℝ) : ℂ)‖ ≤ q * (r ^ 2)⁻¹ ∧
    ‖((q * (β⁻¹ - α⁻¹) * n : ℝ) : ℂ)‖ ≤ q * n := by
  have ha : 0 < α := zero_lt_one.trans_le hα
  have hb : 0 < β := zero_lt_one.trans_le hβ
  simp only [Complex.norm_real, Real.norm_eq_abs]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) hα
  · rw [neg_mul, neg_div, abs_neg, abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) hβ
  · rw [abs_mul, abs_mul, abs_of_nonneg hq, abs_of_nonneg hn]
    have hα₁ := (inv_le_one₀ ha).mpr hα
    have hβ₁ := (inv_le_one₀ hb).mpr hβ
    have h : |β⁻¹ - α⁻¹| ≤ 1 := abs_le.mpr
      ⟨by linarith only [hα₁, inv_nonneg.mpr hb.le], by linarith only [hβ₁, inv_nonneg.mpr ha.le]⟩
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h hq).trans_eq (mul_one q)) hn

private theorem response_generator_norm_le {ι : Type*} {μ : Measure (ι → ℝ)}
    {u v X : (ι → ℝ) → ℂ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (hX : MemLp X 2 μ)
    {α β R r q U V B : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hR : 0 < R) (hr : 0 < r)
    (hq : 0 ≤ q) (hU : Real.sqrt (sqNorm μ u).toReal ≤ U * R)
    (hV : Real.sqrt (sqNorm μ v).toReal ≤ V * r)
    (hXb : (sqNorm μ X).toReal⁻¹ ≤ B) :
    Real.sqrt (sqNorm μ (fun φ => (q : ℂ) * ((((R ^ 2)⁻¹ : ℝ) : ℂ) * u φ / (α : ℂ) -
        (((r ^ 2)⁻¹ : ℝ) : ℂ) * v φ / (β : ℂ) +
        (((β⁻¹ - α⁻¹) * (sqNorm μ X).toReal⁻¹ : ℝ) : ℂ) * X φ))).toReal ≤
      q * (U / R + V / r + Real.sqrt B) := by
  let n := (sqNorm μ X).toReal
  let a := q * (R ^ 2)⁻¹ / α
  let b := -q * (r ^ 2)⁻¹ / β
  let c := q * (β⁻¹ - α⁻¹) * n⁻¹
  have hc : (fun φ => (q : ℂ) * ((((R ^ 2)⁻¹ : ℝ) : ℂ) * u φ / (α : ℂ) -
        (((r ^ 2)⁻¹ : ℝ) : ℂ) * v φ / (β : ℂ) +
        (((β⁻¹ - α⁻¹) * (sqNorm μ X).toReal⁻¹ : ℝ) : ℂ) * X φ)) =
      fun φ => (a : ℂ) * u φ + (b : ℂ) * v φ + (c : ℂ) * X φ := by
    funext φ
    simp only [a, b, c, n, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_sub, div_eq_mul_inv]
    ring
  rw [hc]
  obtain ⟨ha', hb', hc'⟩ := generator_coefficients_le hα hβ hR hr
    (inv_nonneg.mpr (ENNReal.toReal_nonneg (a := sqNorm μ X))) hq
  have hnormX : n⁻¹ * Real.sqrt n = Real.sqrt n⁻¹ := by
    rw [Real.sqrt_inv]
    have hn' : 0 ≤ n := ENNReal.toReal_nonneg
    rcases hn'.eq_or_lt with hn | hn
    · rw [← hn]
      simp
    · have hp : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
      have hs := Real.sq_sqrt hn.le
      field_simp [hn.ne', hp]
      exact hs
  calc
    _ ≤ ‖(a : ℂ)‖ * Real.sqrt (sqNorm μ u).toReal + ‖(b : ℂ)‖ * Real.sqrt (sqNorm μ v).toReal +
        ‖(c : ℂ)‖ * Real.sqrt n := lincomb_norm_le hu hv hX a b c
    _ ≤ (q * (R ^ 2)⁻¹) * (U * R) + (q * (r ^ 2)⁻¹) * (V * r) + (q * n⁻¹) * Real.sqrt n := by
      exact add_le_add (add_le_add
        (mul_le_mul ha' hU (Real.sqrt_nonneg _) (by positivity))
        (mul_le_mul hb' hV (Real.sqrt_nonneg _) (by positivity)))
        (mul_le_mul_of_nonneg_right hc' (Real.sqrt_nonneg _))
    _ = q * (U / R + V / r + Real.sqrt n⁻¹) := by
      rw [mul_assoc (a := q) (b := n⁻¹), hnormX]
      field_simp [hR.ne', hr.ne']
    _ ≤ _ := by gcongr

/-- At fixed coupling the generator is bounded by the band term
(C b^k) and a term decaying in the depth at fixed (m). -/
public theorem response_generator_bound (hIdent : ResponseIdentities.Stmt) (hUp : ResponseUpToWavelength.Stmt)
    (hTune : TunedMass.Stmt) (hExports : FlowExports.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∃ B > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g →
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M → ∀ m ≤ M, ∀ k : ℕ, 4 * k ≤ m →
      ∀ (A : ℝ → ℝ) (Z : ℝ → TorusField (D.side M) → ℂ)
        (G : ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsResponseFamily (T.gibbs M) (wave 0) (waveCoeff 0) A Z G →
      ∀ R ∈ Set.Icc (D.ell m) (D.ell (m + 1)),
        let μ := T.gibbs M
        let r := D.ell (m - 2 * k)
        let a := responseCoeff μ (wave 0) (Z R)
        let a' := responseCoeff μ (wave 0) (Z r)
        let W := fun s => nonlinearResponse μ (wave 0) (Z s)
        let gm := T.coup M m
        1 ≤ a → 1 ≤ a' →
        let h (φ : TorusField (D.side M)) := ((gm⁻¹ : ℝ) : ℂ) *
          ((((R ^ 2)⁻¹ : ℝ) : ℂ) * W R φ / (a : ℂ) -
            (((r ^ 2)⁻¹ : ℝ) : ℂ) * W r φ / (a' : ℂ) +
            ((((a')⁻¹ - a⁻¹) * (sqNorm μ (wave 0)).toReal⁻¹ : ℝ) : ℂ) * wave 0 φ)
        IsWeakGenerator μ (fun φ => ((gm⁻¹ : ℝ) : ℂ) * (W R φ / (a : ℂ) - W r φ / (a' : ℂ)))
          (fun φ x => ((gm⁻¹ : ℝ) : ℂ) * (G R φ x / (a : ℂ) - G r φ x / (a' : ℂ))) h ∧
          D.ell (m - k) * Real.sqrt (sqNorm μ h).toReal ≤
            C * (D.b : ℝ) ^ k + B * (g⁻¹ + m) * D.ell (m - k) / D.ell M := by
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and
    (tuned_inputs hTune hExports) hUp)
  intro D hData
  obtain ⟨⟨c, hc, C, hC, B, hB, hTune⟩, U, hU, hUp⟩ := hData
  refine ⟨U * (1 + 2 * C / c), by positivity, Real.sqrt B / c, by positivity, ?_⟩
  filter_upwards [hTune, hUp] with g hTune hUp
  intro hg T M hM m hm k hkm A Z G hF R hR μ r a a' W gm ha ha' h
  obtain ⟨hCoup, hX, _, hXi⟩ := hTune T M hM
  have hb : (0 : ℝ) < D.b := by exact_mod_cast D.b_pos
  have hb₁ : (1 : ℝ) ≤ D.b := by exact_mod_cast D.b_pos
  have hm' : m - 2 * k ≤ M := (Nat.sub_le ..).trans hm
  have hr : 0 < r := pow_pos hb _
  have hR₀ : 0 < R := (pow_pos hb m).trans_le hR.1
  have hgm : 0 < gm := (div_pos hc (by positivity)).trans_le (hCoup m hm).1
  have hgen := response_increment_generator hIdent (T.lam M) g hg 0 A Z G hF R r gm⁻¹ hR₀ hr
    (zero_lt_one.trans_le ha) (zero_lt_one.trans_le ha')
  refine ⟨hgen, ?_⟩
  have hup (n : ℕ) (hn : n ≤ M) :
      ∀ s ∈ Set.Icc (D.ell n) (D.ell (n + 1)), sqNorm μ (W s) ≤ ENNReal.ofReal ((U * T.coup M n * s) ^ 2) := by
    have ho : omegaSymbol (torusMomentum (0 : TorusSite (levelSide D.Q D.b M 0))) = 0 := by
      simp [omegaSymbol, torusMomentum]
    have hω : omegaSymbol (torusMomentum (0 : TorusSite (levelSide D.Q D.b M 0))) ≤ (D.ell n ^ 2)⁻¹ := by
      rw [ho]; positivity
    exact fun s hs => ((hUp T M hM n hn 0 hω A Z G hF).2.1 s hs).1
  have hmono : Monotone D.ell := pow_right_mono₀ hb₁
  have hrb : r ∈ Set.Icc (D.ell (m - 2 * k)) (D.ell (m - 2 * k + 1)) :=
    ⟨le_rfl, hmono (Nat.le_succ _)⟩
  have hgr : 0 ≤ T.coup M (m - 2 * k) :=
    (div_nonneg hc.le (by positivity)).trans (hCoup _ hm').1
  have hsqrt {S : ℝ≥0∞} {J : ℝ} (hJ : 0 ≤ J) (hS : S ≤ ENNReal.ofReal (J ^ 2)) :
      Real.sqrt S.toReal ≤ J := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hS
    rw [ENNReal.toReal_ofReal (sq_nonneg _)] at h
    exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hJ)
  have hWR : MemLp (W R) 2 μ := (hF R hR₀).2.1.1.sub (hX.const_mul _)
  have hWr : MemLp (W r) 2 μ := (hF r hr).2.1.1.sub (hX.const_mul _)
  have h := response_generator_norm_le hWR hWr hX ha ha' hR₀ hr (inv_nonneg.mpr hgm.le)
    (hsqrt (by positivity) (hup m hm R hR)) (hsqrt (by positivity) (hup _ hm' r hrb)) hXi
  let l := D.ell (m - k)
  have hl : 0 < l := pow_pos hb _
  have hcr := coupling_compare_of_two_le hc hC.le hg (show m ≤ 2 * (m - 2 * k) by omega)
    (hCoup m hm).1 (hCoup _ hm').2
  have hgInv : gm⁻¹ ≤ (g⁻¹ + m) / c := by
    rw [← inv_div]
    exact inv_anti₀ (div_pos hc (by positivity)) (hCoup m hm).1
  have hlR : l / R ≤ 1 := (div_le_one hR₀).mpr ((hmono (Nat.sub_le ..)).trans hR.1)
  have hlr : l / r = (D.b : ℝ) ^ k := by
    have he : m - k = (m - 2 * k) + k := by omega
    change (D.b : ℝ) ^ (m - k) / (D.b : ℝ) ^ (m - 2 * k) = _
    rw [he, pow_add, mul_comm, mul_div_cancel_right₀ _ (pow_pos hb _).ne']
  have hB' : Real.sqrt (B / D.ell M ^ 2) = Real.sqrt B / D.ell M := by
    rw [Real.sqrt_div hB.le, Real.sqrt_sq (show 0 ≤ D.ell M from pow_nonneg hb.le _)]
  rw [hB'] at h
  refine (mul_le_mul_of_nonneg_left h hl.le).trans ?_
  calc
    _ = U * (l / R) + (U * (T.coup M (m - 2 * k) / gm)) * (l / r) +
        gm⁻¹ * l * (Real.sqrt B / D.ell M) := by field_simp [hgm.ne']; ring
    _ ≤ U + U * (2 * C / c) * (D.b : ℝ) ^ k + ((g⁻¹ + m) / c) * l * (Real.sqrt B / D.ell M) := by
      rw [hlr]
      have hp := (div_le_iff₀ hgm).mpr hcr
      exact add_le_add (add_le_add ((mul_le_mul_of_nonneg_left hlR hU.le).trans_eq (mul_one U))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hU.le) (pow_nonneg hb.le _)))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgInv hl.le)
          (div_nonneg (Real.sqrt_nonneg B) ((pow_pos hb M).le)))
    _ ≤ _ := by
      have hk := one_le_pow₀ (n := k) hb₁
      change _ ≤ U * (1 + 2 * C / c) * (D.b : ℝ) ^ k + Real.sqrt B / c * (g⁻¹ + m) * l / D.ell M
      have hlast : ((g⁻¹ + m) / c) * l * (Real.sqrt B / D.ell M) =
        Real.sqrt B / c * (g⁻¹ + m) * l / D.ell M := by ring
      rw [hlast]
      linarith only [mul_le_mul_of_nonneg_left hk hU.le]

end Phi44.Proofs.TwoGrad
