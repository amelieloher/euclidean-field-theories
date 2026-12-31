module

public import KPZ.Statements.Window
public import KPZ.Proofs.Sec08.RemovalRatio.Interaction
public import KPZ.Defs.Sec08
import KPZ.Proofs.SHF.JunctionKernel
import KPZ.Proofs.SHF.Junction.PairExact
import KPZ.Proofs.SHF.Junction.PairCaseOne
import KPZ.Proofs.SHF.Junction.PairCaseTwo
import KPZ.Proofs.SHF.Junction.KernelRemainder
import KPZ.Proofs.Common.GaussianKernels
import KPZ.Proofs.Sec08.RemovalRatio.PairDoubling
import KPZ.Proofs.Sec08.RemovalRatio.Kernels
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Foundations.Measurability.Bridge

/-!
# Theorem 3.1 of the SHF paper: the second moment over two bridges

For two independent bridges on `[s, s + 2h]` from `x, x'` to `y, y'`, the mean of
`exp(∫_s^{s+2h} w(X - X'))` is at most `1 + C (ℓ_h(z)² + ℓ_h(z')²)/(1 + log(1/h))`,
`z = x - x'`, `z' = y - y'`: Cases 1 and 2 of the proof of Theorem 3.1
(`paper-shf/sections/03-junction.tex`, Section 3.3), before integrating over the positions at the
ends of `J₀`.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.SHF

open Removal

private theorem interaction_le_exp {w : Plane → ℝ} (hw : Continuous w) {M : ℝ}
    (hwM : ∀ x, w x ≤ M) {a b : ℝ} (hab : a ≤ b) (X : Path) :
    interaction w a b X ≤ ENNReal.ofReal (Real.exp ((b - a) * M)) := by
  unfold interaction
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.2
  have hi : IntervalIntegrable (fun u => w (X u)) MeasureTheory.volume a b :=
    (hw.comp X.continuous).intervalIntegrable a b
  calc (∫ u in a..b, w (X u)) ≤ ∫ _ in a..b, M :=
        intervalIntegral.integral_mono_on hab hi intervalIntegrable_const (fun u _ => hwM _)
    _ = (b - a) * M := by rw [intervalIntegral.integral_const, smul_eq_mul]

private theorem pair_scale (S h C L ℓ : ℝ) (hS : 0 < S) (hh : 0 < h) (hE : 0 < 1 + L) :
    S ^ 2 * h * ((S * Real.sqrt h)⁻¹ * (C * ℓ / (Real.sqrt h * (1 + L)))) =
      S * C * ℓ / (1 + L) := by
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
  generalize Real.sqrt h = r at hs hsq ⊢
  subst hsq
  field_simp

private theorem pair_scale_two (S h C L ℓ₁ ℓ₂ : ℝ) (hh : 0 < h) (hE : 0 < 1 + L) :
    S ^ 2 * h * (C * ℓ₁ / (Real.sqrt h * (1 + L)) * (C * ℓ₂ / (Real.sqrt h * (1 + L)))) =
      S ^ 2 * C ^ 2 * (ℓ₁ * ℓ₂) / (1 + L) ^ 2 := by
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
  generalize Real.sqrt h = r at hs hsq ⊢
  subst hsq
  field_simp

/-- **The second moment over two bridges** (Cases 1 and 2 of the proof of Theorem 3.1). -/
public theorem junction_pair_bound (η : Mollifier) (V' : ℝ) (hV : 1 ≤ V') :
    ∃ K : ℝ, 0 < K ∧ ∀ {d v : ℝ}, Window V' d v → ∀ {l : ℝ≥0∞}, 8 ≤ l →
      ENNReal.ofReal d ≤ l → ∀ {s h : ℝ}, 0 < h → h ≤ 1 → ∀ x x' y y' : Plane,
      (∫⁻ p : Path × Path,
          interaction (periodize l (pairPotential η d v)) s (s + h) (p.1 - p.2) *
          interaction (periodize l (pairPotential η d v)) (s + h) (s + 2 * h) (p.1 - p.2)
          ∂((bridge s (s + 2 * h) x y).prod (bridge s (s + 2 * h) x' y'))) ≤
        1 + ENNReal.ofReal (K * (logProfile d l h (x - x') ^ 2 + logProfile d l h (y - y') ^ 2) /
          (1 + Real.log (1 / h))) := by
  obtain ⟨c₀, C, hc₀, hc₀1, hC, hK⟩ := kernelDiff η V' hV
  set S := Real.sqrt (8 * Real.pi) with hSdef
  have hS : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hS2 : S ^ 2 = 8 * Real.pi := Real.sq_sqrt (by positivity)
  set ρ₀ := η.autocorr 0
  have hρ₀ : 0 ≤ ρ₀ := by
    simpa only [rescale, one_pow, inv_one, smul_zero, one_mul] using
      resolvent_rescale_autocorr_nonneg η (d := 1) 0
  set C₂ := junctionCaseTwoConst V' c₀
  have hC₂ : 0 ≤ C₂ := by
    have : 0 ≤ V' := zero_le_one.trans hV
    unfold C₂ junctionCaseTwoConst; positivity
  let K₁ := S * C + S ^ 2 * C ^ 2
  let K₂ := 2 * ρ₀ * C₂ * Real.exp (2 * ρ₀ * (V' / c₀ ^ 2))
  refine ⟨K₁ + K₂ + 1, by positivity, ?_⟩
  intro d v hw l hl hdl s h hh hh1 x x' y y'
  have hd := hw.d_pos
  have hv := hw.v_pos
  have hl0 : 0 < l := (by norm_num : (0 : ℝ≥0∞) < 8).trans_le hl
  set L := Real.log (1 / h) with hLdef
  have hL : 0 ≤ L := Real.log_nonneg (by rw [one_div]; exact one_le_inv_iff₀.2 ⟨hh, hh1⟩)
  set ℓ₁ := logProfile d l h (x - x')
  set ℓ₂ := logProfile d l h (y - y')
  have hℓ₁ : 1 ≤ ℓ₁ := le_add_of_nonneg_right (le_max_left _ _)
  have hℓ₂ : 1 ≤ ℓ₂ := le_add_of_nonneg_right (le_max_left _ _)
  have hℓ : 1 ≤ ℓ₁ ^ 2 + ℓ₂ ^ 2 := by nlinarith
  have hE : 0 < 1 + L := by linarith
  -- the right side dominates `K_i (ℓ₁² + ℓ₂²)/(1+L)` and `K_i/(1+L)`
  have hmono (A : ℝ) (hA : 0 ≤ A) (hAK : A ≤ K₁ + K₂ + 1) :
      A * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / (1 + L) ≤ (K₁ + K₂ + 1) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / (1 + L) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAK (by positivity)) hE.le
  by_cases hcase : d < c₀ * Real.sqrt h
  · -- Case 1
    have hex := junction_pair_exact η (v := v) hd hl0 (s := s) hh x x' y y'
    simp only at hex
    rw [hex]
    set ū := (1 / 2 : ℝ) • (x + y) - (1 / 2 : ℝ) • (x' + y')
    set α := h⁻¹ • (ū - (x - x'))
    set α' := h⁻¹ • (ū - (y - y'))
    have hfree (z β : Plane) (u : Plane) (hβ : β = h⁻¹ • (ū - z)) :
        u - z - h • β = u - ū := by
      rw [hβ, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]; abel
    obtain ⟨-, -, hδ₁⟩ := hK d v hw l hl h hh hh1 hcase α (x - x')
    obtain ⟨-, -, hδ₂⟩ := hK d v hw l hl h hh hh1 hcase α' (y - y')
    simp only [hfree (x - x') α _ rfl, hfree (y - y') α' _ rfl] at hδ₁ hδ₂
    let p (u : Plane) := ENNReal.ofReal (heatKernel (2 * h) (u - ū))
    have hpM : Measurable p := ENNReal.measurable_ofReal.comp
      (resolvent_measurable_heatKernel.comp (measurable_const.prodMk (measurable_id.sub_const _)))
    have hkM (β z : Plane) : Measurable (relativeKernel η d v l β h z) := by
      let e (u : Plane) : Plane × Plane × Plane := (β, z, u)
      have he : Measurable e := measurable_const.prodMk (measurable_const.prodMk measurable_id)
      have hh' := (ratio_measurable_relativeKernel (r := h) (v := v) η hd hl0).comp he
      simpa only [e, Function.comp_def] using hh'
    have hpk (β z : Plane) (hβ : β = h⁻¹ • (ū - z)) (u : Plane) :
        p u ≤ relativeKernel η d v l β h z u := by
      have := junction_free_le_kernel η hd hv.le hl0 hdl β hh z u
      rwa [hfree z β u hβ] at this
    set σ := (S * Real.sqrt h)⁻¹ with hσdef
    have hsh : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
    have hσ : 0 < σ := by positivity
    have hσ2 : (σ ^ 2)⁻¹ = 8 * Real.pi * h := by
      rw [hσdef, inv_pow, inv_inv, mul_pow, hS2, Real.sq_sqrt hh.le]
    have hp2 : (∫⁻ u, p u ^ 2) = ENNReal.ofReal (σ ^ 2) := by
      have e (u : Plane) :
          p u ^ 2 = ENNReal.ofReal (σ ^ 2) * ENNReal.ofReal (heatKernel h (u - ū)) := by
        rw [← ENNReal.ofReal_pow (resolvent_heatKernel_nonneg (by positivity) _),
          ← ENNReal.ofReal_mul (by positivity), heatKernel_half_eq hh, ← mul_assoc,
          show σ ^ 2 = ((σ ^ 2)⁻¹)⁻¹ by rw [inv_inv], hσ2,
          inv_mul_cancel₀ (by positivity), one_mul]
      simp_rw [e]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_heatKernel_sub_right hh,
        mul_one]
    set a₁ := C * ℓ₁ / (Real.sqrt h * (1 + L))
    set a₂ := C * ℓ₂ / (Real.sqrt h * (1 + L))
    have h1 := junction_case_one (μ := volume) (hkM α (x - x')) (hkM α' (y - y')) hpM
      (hpk α (x - x') rfl) (hpk α' (y - y') rfl) hσ (by positivity : 0 ≤ a₁)
      (by positivity : 0 ≤ a₂) hp2 hδ₁ hδ₂
    rw [hσ2] at h1
    refine h1.trans (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _)
    -- the real inequality
    have e1 : 8 * Real.pi * h * (σ * (a₁ + a₂)) = S * C * (ℓ₁ + ℓ₂) / (1 + L) := by
      have p1 := pair_scale S h C L ℓ₁ hS hh hE
      have p2 := pair_scale S h C L ℓ₂ hS hh hE
      rw [hS2] at p1 p2
      show 8 * Real.pi * h * (σ * (C * ℓ₁ / (Real.sqrt h * (1 + L)) +
        C * ℓ₂ / (Real.sqrt h * (1 + L)))) = _
      rw [hσdef]
      linear_combination p1 + p2
    have e2 : 8 * Real.pi * h * (a₁ * a₂) = S ^ 2 * C ^ 2 * (ℓ₁ * ℓ₂) / (1 + L) ^ 2 := by
      rw [← hS2]
      exact pair_scale_two S h C L ℓ₁ ℓ₂ hh hE
    rw [mul_add, e1, e2]
    have t1 : S * C * (ℓ₁ + ℓ₂) / (1 + L) ≤ S * C * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / (1 + L) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)) hE.le
    have t2 : S ^ 2 * C ^ 2 * (ℓ₁ * ℓ₂) / (1 + L) ^ 2 ≤
        S ^ 2 * C ^ 2 * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / (1 + L) := by
      rw [div_le_div_iff₀ (by positivity) hE]
      have hq : ℓ₁ * ℓ₂ ≤ ℓ₁ ^ 2 + ℓ₂ ^ 2 := by nlinarith
      have hE1 : 1 + L ≤ (1 + L) ^ 2 := by nlinarith
      have hSC : 0 ≤ S ^ 2 * C ^ 2 := by positivity
      calc S ^ 2 * C ^ 2 * (ℓ₁ * ℓ₂) * (1 + L) ≤ S ^ 2 * C ^ 2 * (ℓ₁ ^ 2 + ℓ₂ ^ 2) * (1 + L) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hSC) hE.le
        _ ≤ S ^ 2 * C ^ 2 * (ℓ₁ ^ 2 + ℓ₂ ^ 2) * (1 + L) ^ 2 :=
            mul_le_mul_of_nonneg_left hE1 (by positivity)
    have hsum : S * C * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / (1 + L) + S ^ 2 * C ^ 2 * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / (1 + L)
        = K₁ * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / (1 + L) := by simp only [K₁]; ring
    refine (add_le_add t1 t2).trans (hsum ▸ hmono K₁ (by positivity) ?_)
    have : 0 ≤ K₂ := by positivity
    linarith
  · -- Case 2
    push Not at hcase
    set M := v * rescale d η.autocorr 0 with hMdef
    have hwP := ratio_pairPotential_bounds η hd hv.le hl0 hdl
    have hle (X : Path) (a b : ℝ) (hab : a ≤ b) :=
      interaction_le_exp hwP.1 (fun z => (hwP.2 z).2) hab X
    have hpt (q : Path × Path) :
        interaction (periodize l (pairPotential η d v)) s (s + h) (q.1 - q.2) *
          interaction (periodize l (pairPotential η d v)) (s + h) (s + 2 * h) (q.1 - q.2) ≤
        ENNReal.ofReal (Real.exp (2 * h * M)) := by
      refine (mul_le_mul' (hle _ s (s + h) (by linarith)) (hle _ (s + h) (s + 2 * h)
        (by linarith))).trans_eq ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    -- `e^{2hM} ≤ 1 + 2hM e^{2hM}`
    have hM0 : 0 ≤ M := mul_nonneg hv.le (resolvent_rescale_autocorr_nonneg η 0)
    have hMeq : M = v * ρ₀ / d ^ 2 := by
      rw [hMdef]; simp only [rescale, smul_zero, ρ₀]; ring
    have hx := Real.add_one_le_exp (-(2 * h * M))
    have hexp : Real.exp (2 * h * M) ≤ 1 + 2 * h * M * Real.exp (2 * h * M) := by
      have := Real.exp_pos (2 * h * M)
      have e : Real.exp (-(2 * h * M)) * Real.exp (2 * h * M) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith
    have hcase2 := junction_case_two hV hc₀ hw hh hh1 hcase
    have hhv : h * v / d ^ 2 ≤ V' / c₀ ^ 2 := by
      have hd2 : c₀ ^ 2 * h ≤ d ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hcase 2
        rwa [mul_pow, Real.sq_sqrt hh.le] at this
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hw.v_le, mul_le_mul hw.v_le hd2 (by positivity) (zero_le_one.trans hV)]
    have h2M : 2 * h * M = 2 * ρ₀ * (h * v / d ^ 2) := by rw [hMeq]; ring
    have hbound : 2 * h * M * Real.exp (2 * h * M) ≤ K₂ / (1 + L) := by
      rw [le_div_iff₀ hE, h2M]
      have hexp' : Real.exp (2 * ρ₀ * (h * v / d ^ 2)) ≤ Real.exp (2 * ρ₀ * (V' / c₀ ^ 2)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hhv (by positivity))
      calc 2 * ρ₀ * (h * v / d ^ 2) * Real.exp (2 * ρ₀ * (h * v / d ^ 2)) * (1 + L)
          = 2 * ρ₀ * (h * v / d ^ 2 * (1 + L)) * Real.exp (2 * ρ₀ * (h * v / d ^ 2)) := by ring
        _ ≤ 2 * ρ₀ * C₂ * Real.exp (2 * ρ₀ * (V' / c₀ ^ 2)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hcase2 (by positivity)) hexp'
              (Real.exp_pos _).le (by positivity)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine hexp.trans (add_le_add_right (hbound.trans ?_) _)
    calc K₂ / (1 + L) ≤ K₂ * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / (1 + L) :=
          div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hℓ) hE.le
      _ ≤ _ := hmono K₂ (by positivity) (by
          have : 0 ≤ K₁ := by positivity
          linarith)

end KPZ.SHF
