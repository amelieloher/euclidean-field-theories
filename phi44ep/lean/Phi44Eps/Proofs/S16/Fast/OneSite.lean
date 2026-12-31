module

public import Phi44Eps.Proofs.S16.Fast.Inputs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Phi44Eps.Proofs.S16.Fast.Gradient
import Phi44Eps.Proofs.S16.Fast.Sites
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Mobility.Kernel
import Phi44Eps.Proofs.S16.MeanDerivative.ByParts
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.Response.Conditional
import Phi44Eps.Proofs.S16.Response.Freezing
import Phi44Eps.Proofs.S16.Variance.Interval

/-!
# The conditional variance of one site

Paper `paper/phi44eps.tex`, e.obs.onesite and e.obs.Vz (lines 6760–6788). The mean of `var_{s,h_s}(Ũ_z)` is its value at the length `4s₀`, which the start of the cost bounds by the energy, and the integral over the
lengths from `4s₀` to `s` of the mean square of the gradients (`oneSite`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.FastPart

open ObsForm ObsResponse

variable {M : ObsModel}

/-- A function that is measurable for the law of `η` under `E_{R,h}` has the same variance as a function of `(φ,η)`. -/
theorem variance_field (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) {F : M.Fld → ℝ} (hF : MemLp F 2 (M.etaLaw R h)) {s : ℝ} (hs : M.s₀ < s) (k : M.Fld) :
    Var[fun p : M.Fld × M.Fld => F p.2; M.fieldEtaLaw (.ofReal s) k] = Var[F; M.etaLaw (.ofReal s) k] := by
  have h1 := hF.aestronglyMeasurable.mono_ac (etaLaw_ac hM (isBase_ofReal hM hs k) hb)
  rw [← MeanDeriv.map_snd_fieldEtaLaw] at h1 ⊢
  exact (variance_map h1.aemeasurable measurable_snd.aemeasurable).symm

/-- The conditional variance at the length `4s₀` (line 6766). -/
private theorem start_le (hM : M.IsAdmissible) {c₁ C Rmax : ℝ} (hI : Inputs c₁ C M Rmax) {ρ : ℝ} (hρ : 4 * M.s₀ ≤ ρ) (hR : ρ ≤ Rmax) (h : M.Fld) {κ : ℝ} (hκ : 0 < κ)
    (z : TorusSite M.N) (hi : Integrable (fun k => Var[slowSite M ρ h κ z; M.etaLaw (.ofReal (4 * M.s₀)) k]) (M.obsLaw (4 * M.s₀) (.ofReal ρ) h)) :
    ∫ k, Var[slowSite M ρ h κ z; M.etaLaw (.ofReal (4 * M.s₀)) k] ∂M.obsLaw (4 * M.s₀) (.ofReal ρ) h ≤ 10 * M.θ⁻¹ * (κ * (C * ρ ^ (M.α - 3))) := by
  have h0 := hM.s₀_pos
  obtain ⟨g1, g2⟩ := energy_slowSite_le hM hI hρ hR h hκ z
  obtain ⟨e1, e2, e3⟩ := energy_freezing hM (isLongBase hM hρ h).base (show M.s₀ < 4 * M.s₀ by linarith) (ENNReal.ofReal_le_ofReal hρ) g1
  have hθ := inv_pos.2 (θ_pos hM)
  refine (integral_mono_ae hi (e2.const_mul (10 * M.θ⁻¹)) (e1.mono fun k hk => hI.start k _ _ hk)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (e3.trans g2) (by positivity)

/-- `∫_{r₀}^s r^{α/2-1} dr ≤ 2 s^{α/2}`. -/
private theorem integral_scale_le {α r₀ s : ℝ} (hα : 3 / 2 ≤ α) (hr : 0 < r₀) (hrs : r₀ ≤ s) :
    IntegrableOn (fun r : ℝ => r ^ (α / 2 - 1)) (Ioc r₀ s) ∧ ∫ r in Ioc r₀ s, r ^ (α / 2 - 1) ≤ 2 * s ^ (α / 2) := by
  have hα' : -1 < α / 2 - 1 := by linarith
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hrs).1 (intervalIntegral.intervalIntegrable_rpow' hα'), ?_⟩
  rw [← intervalIntegral.integral_of_le hrs, integral_rpow (Or.inl hα'), sub_add_cancel, div_le_iff₀ (by linarith)]
  have h1 := Real.rpow_nonneg hr.le (α / 2)
  have h2 := Real.rpow_nonneg (hr.le.trans hrs) (α / 2)
  nlinarith

/-- **The conditional variance of one site** (e.obs.onesite, line 6761). -/
theorem oneSite {c₁ C : ℝ} (hc : 0 < c₁) (hc1 : c₁ ≤ 1 / 8) (hC : 1 ≤ C) : ∃ D : ℝ, 0 < D ∧ ∀ (M : ObsModel) (Rmax : ℝ), M.IsAdmissible → 2 ≤ M.s₀ → Inputs c₁ C M Rmax →
    ∀ s ℓ ρ a 𝒩 : ℝ, 4 * M.s₀ ≤ s → s ≤ ℓ → ℓ ≤ ρ → ρ ≤ Rmax → 1 ≤ a → 1 ≤ 𝒩 → (∀ r : ℝ, 4 * M.s₀ ≤ r → r ≤ ℓ → M.cost r ≤ .ofReal (𝒩 * a)) → 1 / (a * ℓ ^ M.α) ≤ M.θ →
      ∀ (h : M.Fld) (z : TorusSite M.N),
        ∫ k, Var[slowSite M ρ h (1 / (a * ℓ ^ M.α)) z; M.etaLaw (.ofReal s) k] ∂M.obsLaw s (.ofReal ρ) h ≤
          D * (𝒩 * M.size ρ z h * ρ ^ (M.α - 3) * (ρ / ℓ) ^ (M.α / 2)) * (s / ℓ) ^ (M.α / 2) := by
  obtain ⟨D, hD, hgrad⟩ := gradSq_le hc hc1 hC
  have hC0 : 0 < C := by linarith
  refine ⟨10 * C ^ 2 + 4 * C * D, by positivity, fun M Rmax hM hs2 hI s ℓ ρ a 𝒩 hs hsℓ hℓρ hR ha hN hcost hκθ h z => ?_⟩
  have h0 := hM.s₀_pos
  have h4 : 0 < 4 * M.s₀ := by linarith
  have hs0 : 0 < s := h4.trans_le hs
  have hℓ0 : 0 < ℓ := hs0.trans_le hsℓ
  have hρ0 : 0 < ρ := hℓ0.trans_le hℓρ
  have hsρ := hsℓ.trans hℓρ
  have ha0 : 0 < a := by linarith
  have hα : 3 / 2 ≤ M.α := by
    rw [ObsModel.α, alphaExp]
    linarith [hM.ε_nonneg]
  have hα2 : M.α ≤ 2 := by
    rw [ObsModel.α, alphaExp]
    linarith [hM.ε_le]
  have hℓα : 0 < ℓ ^ M.α := Real.rpow_pos_of_pos hℓ0 _
  set κ : ℝ := 1 / (a * ℓ ^ M.α) with hκdef
  have hκ : 0 < κ := by positivity
  have hb := (isLongBase hM (hs.trans hsρ) h).base
  have hF := memLp_slowSite (M := M) ρ h κ z
  have hF' : MemLp (fun p : M.Fld × M.Fld => slowSite M ρ h κ z p.2) 2 (M.fieldEtaLaw (.ofReal ρ) h) := MeanDeriv.memLp_comp_snd hF
  set Y : ℝ := 𝒩 * M.size ρ z h * ρ ^ (M.α - 3) * (ρ / ℓ) ^ (M.α / 2) with hY
  have hX1 : 1 ≤ M.size ρ z h := one_le_obsSize hρ0.le z h
  have hT1 : 1 ≤ (ρ / ℓ) ^ (M.α / 2) := Real.one_le_rpow ((one_le_div hℓ0).2 hℓρ) (by linarith)
  have hW0 : 0 < ρ ^ (M.α - 3) := Real.rpow_pos_of_pos hρ0 _
  have hWY : ρ ^ (M.α - 3) ≤ Y := by
    calc ρ ^ (M.α - 3) = 1 * 1 * ρ ^ (M.α - 3) * 1 := by ring
      _ ≤ _ := by rw [hY]; gcongr
  have hY0 : 0 < Y := hW0.trans_le hWY
  -- the variance formula between the lengths `4s₀` and `s`
  have hss : M.s₀ < s := by linarith
  have hs4 : M.s₀ < 4 * M.s₀ := by linarith
  obtain ⟨i1, v1⟩ := ObsVariance.variance_eq hM hb.chain hss.le (ENNReal.ofReal_le_ofReal hsρ) hF'
  obtain ⟨i2, v2⟩ := ObsVariance.variance_eq hM hb.chain hs4.le (ENNReal.ofReal_le_ofReal (hs.trans hsρ)) hF'
  obtain ⟨i3, v3⟩ := ObsVariance.interval_identity hM hb hs4 hs (ENNReal.ofReal_le_ofReal hsρ) hF'
  simp only [variance_field hM hb hF hss, variance_field hM hb hF hs4] at i1 v1 i2 v2
  have e : ∫ k, Var[slowSite M ρ h κ z; M.etaLaw (.ofReal s) k] ∂M.obsLaw s (.ofReal ρ) h =
      ∫ k, Var[slowSite M ρ h κ z; M.etaLaw (.ofReal (4 * M.s₀)) k] ∂M.obsLaw (4 * M.s₀) (.ofReal ρ) h +
        ∫ t in Ioc (4 * M.s₀) s, ObsVariance.scaleRate M (.ofReal ρ) h (fun p => slowSite M ρ h κ z p.2) t := by
    linarith
  rw [e]
  set P : ℝ := (s / ℓ) ^ (M.α / 2) with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos (div_pos hs0 hℓ0) _
  -- the first term
  have t1 : ∫ k, Var[slowSite M ρ h κ z; M.etaLaw (.ofReal (4 * M.s₀)) k] ∂M.obsLaw (4 * M.s₀) (.ofReal ρ) h ≤ 10 * C ^ 2 * Y * P := by
    refine (start_le hM hI (hs.trans hsρ) hR h hκ z i2).trans ?_
    have a1 : M.θ⁻¹ * κ ≤ C * P := by
      have a2 : κ ≤ (ℓ ^ M.α)⁻¹ := by
        rw [hκdef, one_div]
        exact inv_anti₀ hℓα (le_mul_of_one_le_left hℓα.le ha)
      calc M.θ⁻¹ * κ ≤ (C * s ^ M.α) * (ℓ ^ M.α)⁻¹ := mul_le_mul (hI.θ_inv_le s hss.le) a2 hκ.le (by positivity)
        _ = C * (s / ℓ) ^ M.α := by rw [Real.div_rpow hs0.le hℓ0.le]; ring
        _ ≤ C * P := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (div_pos hs0 hℓ0) ((div_le_one hℓ0).2 hsℓ) (by linarith)) hC0.le
    calc _ = 10 * C * (M.θ⁻¹ * κ) * ρ ^ (M.α - 3) := by ring
      _ ≤ 10 * C * (C * P) * Y := by gcongr
      _ = _ := by ring
  -- the integral over the lengths
  have t2 : ∫ t in Ioc (4 * M.s₀) s, ObsVariance.scaleRate M (.ofReal ρ) h (fun p => slowSite M ρ h κ z p.2) t ≤ 4 * C * D * Y * P := by
    obtain ⟨j1, j2⟩ := integral_scale_le hα h4 hs
    have hle : ∀ t ∈ Ioc (4 * M.s₀) s, ObsVariance.scaleRate M (.ofReal ρ) h (fun p => slowSite M ρ h κ z p.2) t ≤
        2 * C * D * Y * (ℓ ^ (M.α / 2))⁻¹ * t ^ (M.α / 2 - 1) := by
      intro t ht
      have ht0 : 0 < t := h4.trans ht.1
      have b1 := hgrad M Rmax hM hs2 hI t ℓ ρ a 𝒩 ht.1.le (ht.2.trans hsℓ) hℓρ hR ha hN (hcost t ht.1.le (ht.2.trans hsℓ)) hκθ h z
      have b0 := ObsVariance.gradSq_nonneg (M := M) (R := .ofReal ρ) (h := h) (t := t) fun p => slowSite M ρ h κ z p.2
      have b2 := hI.d_le t ht0
      have b3 := Real.rpow_nonneg ht0.le (-M.α)
      have b4 : t ^ (-M.α) * t ^ M.α = 1 := by rw [← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero]
      have b5 : t ^ (M.α / 2) / t = t ^ (M.α / 2 - 1) := by rw [Real.rpow_sub_one ht0.ne']
      calc _ = M.α * M.d t * ObsVariance.gradSq M (.ofReal ρ) h (fun p => slowSite M ρ h κ z p.2) t / t := rfl
        _ ≤ 2 * (C * t ^ (-M.α)) * (D * Y * ((t / ℓ) ^ (M.α / 2) * t ^ M.α)) / t :=
            div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul hα2 b2 (Mobility.cutMass_nonneg (by linarith [hM.ε_le]) ht0) (by norm_num)) b1 b0 (by positivity)) ht0.le
        _ = 2 * C * D * Y * (t ^ (-M.α) * t ^ M.α) * ((t / ℓ) ^ (M.α / 2) / t) := by ring
        _ = _ := by
            rw [b4, Real.div_rpow ht0.le hℓ0.le, ← b5]
            ring
    refine (setIntegral_mono_on i3 (j1.const_mul _) measurableSet_Ioc hle).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left j2 (by positivity)).trans_eq ?_
    rw [hP, Real.div_rpow hs0.le hℓ0.le]
    ring
  exact (add_le_add t1 t2).trans_eq (by ring)

end Phi44Eps.Proofs.FastPart
