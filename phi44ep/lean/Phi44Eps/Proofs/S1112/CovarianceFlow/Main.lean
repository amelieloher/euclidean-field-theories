module

public import Phi44Eps.Statements.S1112.AmplitudeStatements
public import Phi44Eps.Statements.S1112.CutoffFacts
public import Phi44Eps.Statements.S1112.ScalingStatements
import Phi44Eps.Proofs.S1112.CovarianceFlow.Bounds
import Phi44Eps.Proofs.S1112.CovarianceFlow.Equation
import Phi44Eps.Proofs.S1112.CovarianceFlow.Limit

/-!
# Lemma 12.1, Comparison with the free field

`cutoffCovarianceFlow_of` proves `CutoffCovarianceFlow.Stmt` (`l.ampl.exact`, paper `paper/phi44eps.tex`, lines 4332–4371) from the unnumbered facts of Section 12 and Lemma 11.3.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

open CovFlow

/-- The unnumbered facts of Section 12 give the data of the equation. -/
private theorem exists_flowData (h1 : Phi44Eps.ShiftedCovariance.partMass.Stmt) (h4 : Phi44Eps.CutoffFixedPointData.partMass.Stmt) (h7 : Phi44Eps.CutoffFixedPointData.partSymmetry.Stmt)
    (h8 : Phi44Eps.CutoffFixedPointData.partFlow.Stmt) : ∃ (K : ℝ → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → FlowData ε (K ε) := by
  obtain ⟨C, ε₁, hε₁, H1⟩ := h1
  obtain ⟨C', ε₂, hε₂, H4⟩ := h4
  obtain ⟨ε₃, hε₃, H7⟩ := h7
  obtain ⟨ε₄, hε₄, H8⟩ := h8
  refine ⟨fun ε => 1 + |C| * ε, min (min ε₁ ε₂) (min (min ε₃ ε₄) 1), by positivity, fun ε h0 hlt => ?_⟩
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5⟩ : (ε < ε₁ ∧ ε < ε₂) ∧ (ε < ε₃ ∧ ε < ε₄) ∧ ε < 1 := by simpa only [lt_min_iff] using hlt
  obtain ⟨y1, -, -, -, -, Hm⟩ := H4 ε h0 e2
  have hd (r : ℝ) (hr : 0 < r) : 0 < cutMass ε r := div_pos (Real.rpow_pos_of_pos hr _) (Real.Gamma_pos_of_pos (by unfold alphaExp; linarith))
  refine
    { pos := h0
      lt_one := e5
      one_le := y1
      finP := fun r hr => ⟨by rw [(Hm r hr).1]; exact ENNReal.ofReal_lt_top⟩
      evenP := fun r hr => (H7 ε h0 e3 r hr).1
      massP := fun r hr => ?_
      finV := fun r hr => ⟨by rw [(Hm r hr).2]; exact ENNReal.ofReal_lt_top⟩
      evenV := fun r hr => ((H7 ε h0 e3 r hr).2 2 (by norm_num)).1
      massV := fun r hr => ?_
      finS := fun r hr => (H1 ε h0 e1 r hr).2.2.1
      tvS := fun r hr => ?_
      massS := fun r hr => (H1 ε h0 e1 r hr).2.2.2.2.1
      fourierS := fun r hr => (H1 ε h0 e1 r hr).2.2.2.2.2.1
      flow := fun r hr => (H8 ε h0 e4 r hr).1 }
  · rw [measureReal_def, (Hm r hr).1, ENNReal.toReal_ofReal (div_nonneg (zero_le_one.trans y1) (hd r hr).le)]
  · rw [measureReal_def, (Hm r hr).2, ENNReal.toReal_ofReal']
    exact max_le (le_abs_self _) (abs_nonneg _)
  · have := hd r hr
    refine tv_le_of_le (by positivity) ((H1 ε h0 e1 r hr).2.2.2.1.trans (ENNReal.ofReal_le_ofReal ?_))
    refine div_le_div_of_nonneg_right ?_ this.le
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_abs_self C) h0.le)

/-- **Lemma 12.1, Comparison with the free field** (`l.ampl.exact`, line 4332). -/
theorem cutoffCovarianceFlow_of (h1 : Phi44Eps.ShiftedCovariance.partMass.Stmt) (h2 : Phi44Eps.ShiftedCovariance.partClose.Stmt) (_h3 : Phi44Eps.SpreadLawTransform.Stmt)
    (h4 : Phi44Eps.CutoffFixedPointData.partMass.Stmt) (_h5 : Phi44Eps.CutoffFixedPointData.partMoments.Stmt) (_h6 : Phi44Eps.CutoffFixedPointData.partDensity.Stmt)
    (h7 : Phi44Eps.CutoffFixedPointData.partSymmetry.Stmt) (h8 : Phi44Eps.CutoffFixedPointData.partFlow.Stmt) (h9 : Phi44Eps.LimitCovariance.Stmt) :
    Phi44Eps.CutoffCovarianceFlow.Stmt := by
  obtain ⟨K, ε₁, hε₁, HF⟩ := exists_flowData h1 h4 h7 h8
  obtain ⟨C, ε₂, hε₂, H2⟩ := h2
  obtain ⟨C', ε₃, hε₃, H9⟩ := h9
  refine ⟨min ε₁ (min ε₂ ε₃), by positivity, fun ε h0 hlt => ?_⟩
  obtain ⟨e1, e2, e3⟩ : ε < ε₁ ∧ ε < ε₂ ∧ ε < ε₃ := by simpa only [lt_min_iff] using hlt
  have H := HF ε h0 e1
  have hc := (H2 ε h0 e2).1
  obtain ⟨-, -, -, -, hl⟩ := H9 ε h0 e3
  refine ⟨fun r hr => ⟨H.conv_univ_ne hr, covForcing_univ (H.conv_univ_ne hr), fun q => H.hasDerivAt_defect hr q, fun ψ hψ => H.hasDerivAt_defect_weak hr hψ⟩, fun ψ hψ => ?_⟩
  obtain ⟨l1, l2⟩ := hl ψ hψ
  exact ⟨l1, H.tendsto_defect (fun y hy => (hc _ (Or.inl rfl) y hy).1) (fun y hy => (hc _ (Or.inr rfl) y hy).2) hψ l1 l2⟩

end Phi44Eps.Proofs
