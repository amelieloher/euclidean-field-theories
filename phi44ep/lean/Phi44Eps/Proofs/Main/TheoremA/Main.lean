module

public import Phi44Eps.Statements.P1a.CriticalPoint
import Phi44Eps.Proofs.S5.Threshold.Divergence
import Phi44Eps.Proofs.S5.Threshold.Finite
import Phi44Eps.Proofs.S7.Coupling.Bounds
import Phi44Eps.Proofs.S7.Coupling.Identity
import Phi44Eps.Proofs.S8.CouplingSize.Late
import Phi44Eps.Proofs.S8.CouplingSize.Size
import Phi44Eps.Proofs.S8.CriticalMass.Main
import Phi44Eps.Statements.P1a.LateCoupling

/-!
# Theorem A: critical point and running coupling

`criticalPoint` proves Theorem A (`paper/phi44eps.tex`, `t.critical`, lines 249–261; proof at lines 2620–2628). The critical mass is finite and the susceptibility diverges there by Proposition 5.10. The
bounds of `y_R` and the flow equation of `g_R` are those of the critical mass flow and of the coupling equation (Sections 7 and 8). The critical law is weak on `[R_*, ∞)`, so the size of the coupling
gives the bound of `g_R`, and the late coupling gives the two formulas beyond `R_g`.

The order of the constants: `C_w`, then `δ` and `g_w`, then every large `R_*`, then the constants `c`, `C` of the theorem, and `ε_*` last.
-/

public section

open Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace TheoremA

/-- For fixed `δ`, `g_w` the statement holds for all large `R_*`: the form in which Theorem A has the threshold `R_*`. -/
private theorem exists_eventually {Cw : ℝ} {P : StaticConstants → Prop} (h : ForStaticConstants Cw P) :
    ∃ δ gw : ℝ, ∀ᶠ Rstar in atTop, P ⟨Cw, δ, gw, Rstar⟩ := by
  obtain ⟨δ, h1⟩ := Eventually.exists h
  obtain ⟨gw, h2⟩ := h1.exists
  exact ⟨δ, gw, h2⟩

end TheoremA

open TheoremA in
/-- **Theorem A** (`t.critical`, line 249; proof at lines 2620–2628). -/
theorem criticalPoint : Phi44Eps.CriticalPoint.Stmt := by
  obtain ⟨Cw, ⟨C₁, H1⟩, ⟨c₂, -, C₂, H2⟩, C₃, H3⟩ := (criticalMassFlowCritical.and (couplingSize.and lateCoupling)).exists
  obtain ⟨r₂, -, c₄, hc₄, C₄, H4⟩ := couplingEquationBounds Cw
  have hb := forStaticConstants_bounds Cw (δ₀ := 1 / 10) (by norm_num) (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => r₂
  obtain ⟨δ, gw, H⟩ := exists_eventually (H1.and (H2.and (H3.and hb)))
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 H
  refine ⟨max R₀ 1, by positivity, fun Rstar hR => ?_⟩
  have hRpos : 0 < Rstar := one_pos.trans_le ((le_max_right _ _).trans hR)
  obtain ⟨⟨ε₁, hε₁, K1⟩, ⟨CR, ε₂, hε₂, K2⟩, ⟨ε₃, hε₃, K3⟩, hδ, hgw, hr₂⟩ := hR₀ Rstar ((le_max_left _ _).trans hR)
  have hC₁ : C₁ ≤ |C₁| + |C₂| + |C₃| + |C₄| + 1 := by linarith [le_abs_self C₁, abs_nonneg C₂, abs_nonneg C₃, abs_nonneg C₄]
  have hC₂ : |C₂| ≤ |C₁| + |C₂| + |C₃| + |C₄| + 1 := by linarith [abs_nonneg C₁, abs_nonneg C₃, abs_nonneg C₄]
  have hC₃ : C₃ ≤ |C₁| + |C₂| + |C₃| + |C₄| + 1 := by linarith [le_abs_self C₃, abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₄]
  have hC₄ : C₄ ≤ |C₁| + |C₂| + |C₃| + |C₄| + 1 := by linarith [le_abs_self C₄, abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₃]
  have hC : 0 < |C₁| + |C₂| + |C₃| + |C₄| + 1 := by positivity
  generalize |C₁| + |C₂| + |C₃| + |C₄| + 1 = C at hC₁ hC₂ hC₃ hC₄ hC
  refine ⟨c₄, C, min (min ε₁ ε₂) (min ε₃ (1 / 10)), hc₄, hC, by positivity, fun ε h0 h1 g hg => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ : (ε < ε₁ ∧ ε < ε₂) ∧ ε < ε₃ ∧ ε < 1 / 10 := by simpa only [lt_min_iff] using h1
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h0.le, by linarith⟩
  obtain ⟨hwd, hferro, hweak, hy, -⟩ := K1 ε h0.le e1 g hg
  refine ⟨hwd, (susceptibilityThresholdDivergence ε hε g hg).2.2.2.1, fun h => by linarith [((susceptibilityThresholdFinite ε hε g hg).2.2.2 h).1], fun R hR' => ?_, fun R hR' => ?_⟩
  · have hflow : IsFlowParam ε g (criticalMass ε g) := ⟨h0.le, e4.le, hferro⟩
    obtain ⟨hg0, hβ, hβ', -, -, -, -, he⟩ := H4 ⟨Cw, δ, gw, Rstar⟩ rfl hδ.1 hδ.2 hgw.1 ε g _ R hflow (hr₂.trans hR') (hweak R hR')
    have hd := (couplingEquationIdentity ε g _ R hflow (hRpos.trans_le hR') (hwd.cutSusceptibility_lt_top R (hRpos.trans_le hR'))).2.2.2
    obtain ⟨-, -, -, hsize⟩ := K2 ε h0.le e2 g _ hferro R hR' (hweak.mono Set.Icc_subset_Ici_self)
    have hT : 0 ≤ Real.log (R / Rstar) := Real.log_nonneg ((one_le_div hRpos).2 hR')
    refine ⟨(hy R hR').1, (hy R hR').2.trans (by gcongr), hd.differentiableAt, ?_, hβ, hβ'.trans hC₄, hsize.trans ?_⟩
    · rw [hd.deriv, mul_inv_cancel_left₀ (hRpos.trans_le hR').ne', add_sub_cancel_left]
      exact he.trans (by gcongr)
    · have hinv : 0 ≤ (1 + Real.log (R / Rstar))⁻¹ := by positivity
      have hm : max ε (1 / (1 + Real.log (R / Rstar))) ≤ ε + (1 + Real.log (R / Rstar))⁻¹ := by
        rw [one_div]; exact max_le (by linarith) (by linarith)
      have hm0 : 0 ≤ max ε (1 / (1 + Real.log (R / Rstar))) := h0.le.trans (le_max_left _ _)
      calc C₂ * max ε (1 / (1 + Real.log (R / Rstar))) ≤ C * max ε (1 / (1 + Real.log (R / Rstar))) :=
            mul_le_mul_of_nonneg_right ((le_abs_self _).trans hC₂) hm0
        _ ≤ C * (ε + (1 + Real.log (R / Rstar))⁻¹) := mul_le_mul_of_nonneg_left hm hC.le
  · obtain ⟨a, b⟩ := (K3 ε h0 e3 g hg).2 R ((lateLengthWith_mono g (by norm_num) hRpos.le h0 (by linarith)).trans hR')
    exact ⟨a.trans (by gcongr), b.trans (by gcongr)⟩

end Phi44Eps.Proofs
