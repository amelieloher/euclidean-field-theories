module

public import Phi44Eps.Statements.S8.CouplingSize
import Phi44Eps.Proofs.S7.Coupling.Bounds
import Phi44Eps.Proofs.S7.Coupling.Identity
import Phi44Eps.Proofs.S7.Weak.Proof
import Phi44Eps.Proofs.S8.CouplingSize.Flow

/-!
# The size of the running coupling

Paper `paper/phi44eps.tex`, lines 2608–2618: (e.crit.ginveq) follows from Proposition 7.7, and (e.crit.ginv) by integration from `R_*`, where Theorem 7.8(ii) gives the size of the coupling.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace CouplingSize

/-- `0 < min(g,1) ≤ 1`, as a real number. -/
theorem min_toReal_pos {g : ℝ≥0∞} (hg : 0 < g) : 0 < (min g 1).toReal :=
  ENNReal.toReal_pos (lt_min hg one_pos).ne' (min_le_right g 1 |>.trans_lt ENNReal.one_lt_top).ne

theorem min_toReal_le_one (g : ℝ≥0∞) : (min g 1).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right g 1)

end CouplingSize

open Phi44Eps.Proofs.CouplingSize

/-- **The equation of the inverse coupling** (e.crit.ginveq, line 2610). -/
theorem inverseCouplingEquation : Phi44Eps.InverseCouplingEquation.Stmt := by
  refine Eventually.of_forall fun Cw => ?_
  obtain ⟨r₂, hr₂, c, hc, C, H⟩ := couplingEquationBounds Cw
  have hG : 0 < c / (2 * (|C| + 1)) := by positivity
  refine ⟨c / 2, by positivity, |C| + 1, C + c / 2, (forStaticConstants_bounds Cw (δ₀ := 1 / 10) (by norm_num) (G := fun _ => c / (2 * (|C| + 1))) (fun _ _ => hG)
    fun _ _ => r₂).mono fun K hK ⟨hδ, hgw, hr⟩ => ⟨1 / 10, by norm_num, fun ε h0 h1 g lam hg R hR hw => ?_⟩⟩
  have hp : IsFlowParam ε g lam := ⟨h0, h1.le, hg⟩
  have hR0 : 0 < R := by linarith only [hr₂, hr, hR]
  obtain ⟨hγ, hβ, hβ', -, -, -, -, he⟩ := H K hK hδ.1 hδ.2 hgw.1 ε g lam R hp (hr.trans hR) hw
  have hd := (couplingEquationIdentity ε g lam R hp hR0 hw.chi_lt_top).2.2.2.inv hγ.ne'
  have hsmall : (|C| + 1) * runningCoupling ε g lam R ≤ c / 2 := by
    calc (|C| + 1) * runningCoupling ε g lam R ≤ (|C| + 1) * (c / (2 * (|C| + 1))) := mul_le_mul_of_nonneg_left (hw.coupling.trans hgw.2) (by positivity)
      _ = c / 2 := by field_simp
  refine ⟨hγ, hd.differentiableAt, ?_, by linarith only [hsmall, hβ], by linarith only [hsmall, hβ']⟩
  have hd' : deriv (fun S => (runningCoupling ε g lam S)⁻¹) R = _ := hd.deriv
  rw [hd']
  generalize runningCoupling ε g lam R = γ at *
  generalize couplingError ε g lam R = e at *
  have h2 : R * (-(R⁻¹ * (ε * γ - runningBeta ε g lam R * γ ^ 2 + e)) / γ ^ 2) - (-(ε / γ) + runningBeta ε g lam R) = -(e / γ ^ 2) := by
    field_simp
    ring
  rw [h2, abs_neg, abs_div, abs_of_pos (pow_pos hγ 2), div_le_iff₀ (pow_pos hγ 2)]
  calc |e| ≤ C * γ ^ 3 := he
    _ ≤ (|C| + 1) * γ ^ 3 := mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)) (pow_pos hγ 3).le
    _ = (|C| + 1) * γ * γ ^ 2 := by ring

/-- **The size of the coupling** (e.crit.ginv, line 2615). -/
theorem couplingSize : Phi44Eps.CouplingSize.Stmt := by
  filter_upwards [inverseCouplingEquation, weakRegionTheorem] with Cw ⟨c₀, hc₀, C₀, C₁, h1⟩ hweak
  obtain ⟨r₁, _, _, C₂, h2⟩ := hweak.exists
  have hc : 0 < min c₀ (|C₂| + 1)⁻¹ := lt_min hc₀ (by positivity)
  have hw : ForStaticConstants Cw fun K => 0 < K.Rstar ∧ ∃ c > (0 : ℝ), ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < εstar → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) →
      ∀ R₁ : ℝ, K.Rstar ≤ R₁ → InStrip K.δ ε g lam (Icc K.Rstar R₁) →
        c * (min g 1).toReal ≤ runningCoupling ε g lam K.Rstar ∧ runningCoupling ε g lam K.Rstar ≤ C₂ * (min g 1).toReal := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 10 by norm_num)] with δ hδ
    filter_upwards [h2 δ hδ.1 hδ.2] with gw h3
    filter_upwards [h3, eventually_gt_atTop 0] with Rstar h4 h5
    obtain ⟨-, c, hc, εstar, hε, h6⟩ := h4
    exact ⟨h5, c, hc, εstar, hε, fun ε h0 h1 g lam hg R₁ hR hs => (h6 ε h0 h1 g lam hg R₁ hR hs).2.2.1⟩
  refine ⟨min c₀ (|C₂| + 1)⁻¹, hc, max C₁ (3 / min c₀ (|C₂| + 1)⁻¹), (h1.and hw).mono fun K _ ⟨⟨ε₁, hε₁, H1⟩, hK, c₃, hc₃, ε₂, hε₂, H2⟩ =>
    ⟨c₃⁻¹, min (1 / 10) (min ε₁ ε₂), by positivity, fun ε h0 hε g lam hg R hR hw => ?_⟩⟩
  obtain ⟨hε10, hε1, hε2⟩ : ε < 1 / 10 ∧ ε < ε₁ ∧ ε < ε₂ := by simpa only [lt_min_iff] using hε
  intro T
  have hT : 0 ≤ T := Real.log_nonneg ((one_le_div hK).2 hR)
  have hm := min_toReal_pos hg.1
  have hm1 := min_toReal_le_one g
  obtain ⟨hl, hu⟩ := H2 ε h0 hε2 g lam hg R hR hw.inStrip
  have hγ := (H1 ε h0 hε1 g lam hg R hR (hw R (right_mem_Icc.2 hR))).1
  have hγs := (H1 ε h0 hε1 g lam hg K.Rstar le_rfl (hw _ (left_mem_Icc.2 hR))).1
  obtain ⟨hlo, hup⟩ := integrate (ε := ε) (c := c₀) (C := C₁) hK hR (fun S hS => (H1 ε h0 hε1 g lam hg S hS.1 (hw S hS)).2.1) fun S hS => by
    obtain ⟨-, -, h3, h4, h5⟩ := H1 ε h0 hε1 g lam hg S hS.1 (hw S hS)
    rw [div_eq_mul_inv] at h3
    exact ⟨by linarith only [(abs_le.1 h3).1, h4], by linarith only [(abs_le.1 h3).2, h5]⟩
  change Real.exp (-(ε * T)) * _ + c₀ * inverseCouplingGrowth ε T ≤ _ at hlo
  change _ ≤ Real.exp (-(ε * T)) * _ + C₁ * inverseCouplingGrowth ε T at hup
  have hG := inverseCouplingGrowth_nonneg h0 hT
  have hE := Real.exp_pos (-(ε * T))
  have hmax := inv_max_le h0 hε10.le hT
  have hD : 0 < max ε (1 / (1 + T)) := lt_max_of_lt_right (by positivity)
  generalize inverseCouplingGrowth ε T = G at *
  generalize Real.exp (-(ε * T)) = E at *
  generalize (min g 1).toReal = m at *
  generalize max ε (1 / (1 + T)) = D at *
  generalize runningCoupling ε g lam K.Rstar = γs at *
  generalize runningCoupling ε g lam R = γ at *
  have ha : min c₀ (|C₂| + 1)⁻¹ ≤ c₀ := min_le_left _ _
  have hb : min c₀ (|C₂| + 1)⁻¹ ≤ (|C₂| + 1)⁻¹ := min_le_right _ _
  generalize min c₀ (|C₂| + 1)⁻¹ = c at *
  -- The size at `R_*`.
  have h3 : c * m⁻¹ ≤ γs⁻¹ := by
    calc c * m⁻¹ ≤ (|C₂| + 1)⁻¹ * m⁻¹ := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = ((|C₂| + 1) * m)⁻¹ := (mul_inv _ _).symm
      _ ≤ γs⁻¹ := inv_anti₀ hγs (hu.trans (mul_le_mul_of_nonneg_right ((le_abs_self C₂).trans (le_add_of_nonneg_right zero_le_one)) hm.le))
  have h4 : γs⁻¹ ≤ c₃⁻¹ * m⁻¹ := (inv_anti₀ (by positivity) hl).trans_eq (mul_inv _ _)
  have hlow : c * (E / m + G) ≤ γ⁻¹ := by
    have h5 := mul_le_mul_of_nonneg_left h3 hE.le
    have h6 := mul_le_mul_of_nonneg_right ha hG
    rw [div_eq_mul_inv]
    linarith only [h5, h6, hlo]
  refine ⟨hγ, hlow, ?_, ?_⟩
  · have h5 := mul_le_mul_of_nonneg_left h4 hE.le
    have h6 := mul_le_mul_of_nonneg_right (le_max_left C₁ (3 / c)) hG
    rw [div_eq_mul_inv]
    linarith only [h5, h6, hup]
  · have h5 : E ≤ E / m := le_div_self hE.le hm hm1
    have h6 : c * (3 * D)⁻¹ ≤ γ⁻¹ := (mul_le_mul_of_nonneg_left (hmax.trans (by linarith only [h5])) hc.le).trans hlow
    have h7 : γ ≤ (c * (3 * D)⁻¹)⁻¹ := by
      rw [← inv_inv γ]
      exact inv_anti₀ (by positivity) h6
    calc γ ≤ (c * (3 * D)⁻¹)⁻¹ := h7
      _ = 3 / c * D := by field_simp
      _ ≤ max C₁ (3 / c) * D := mul_le_mul_of_nonneg_right (le_max_right _ _) hD.le

end Phi44Eps.Proofs
