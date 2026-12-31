module

public import SigmaModel.Statements.Del.Recurrences
public import SigmaModel.Statements.Del.Finiteness

/-!
# Assembly for P2:L6271–6312 and L6292–6297
Common parameter choices for the two recurrences and the disk L² bound.
-/

@[expose] public section

namespace SigmaModel

open Compact Stiff Del MeasureTheory
open scoped ENNReal

theorem delRecurrenceParameters (hIns : DelInsertion.Stmt) (hDisk : DelDiskChange.Stmt) :
    ∀ (L : ℕ) (r : Rules 3 L), r.Valid →
    ∀ b₁ : ℕ, 10*r.t.mesh < b₁ → r.moveRadius ≤ b₁ →
    ∀ a : ℝ, 0 < a →
    ∃ uMax cMax : ℝ, 0 < uMax ∧ 0 < cMax ∧
    ∀ u c : ℝ, 0 < u → u ≤ uMax → 0 < c → c ≤ cMax →
    ∀ ψ, InsertionCutoff ψ → ∀ frame, Del.IsFrame frame →
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ min (c/10) (1/10) ∧
    ∀ η : ℝ, 0 < η → η < η₀ →
    ∃ Dmin : ℝ, 1 ≤ Dmin ∧ ∀ ratio ≥ Dmin,
    ∃ smin : ℝ, 1 ≤ smin ∧ ∀ scale ≥ smin,
    ∃ (k : ℕ) (Cins Cdisk H₀ : ℝ), 1 ≤ k ∧ 0 < Cins ∧ 0 < Cdisk ∧ scale^2 ≤ H₀ ∧
    ∀ H ≥ H₀, ∃ β₀ : ℝ, H ≤ β₀ ∧
    ∀ (β : ℝ) (R : ℕ), β₀ ≤ β → a*rBeta 3 β ≤ R →
      DelInsertionAt r u c η ratio scale Cins H β ψ frame R ∧
      DelDiskAt r b₁ k u c η ratio scale Cdisk H β ψ frame R := by
  intro L r hr b₁ hb hm a ha
  obtain ⟨ui, ci, hui, hci, hi⟩ := hIns L r hr a ha
  obtain ⟨ud, cd, hud, hcd, hd⟩ := hDisk L r hr b₁ hb hm a ha
  refine ⟨min ui ud, min ci cd, lt_min hui hud, lt_min hci hcd, ?_⟩
  intro u c hu hul hc hcl ψ hψ frame hf
  obtain ⟨ei, hei, heic, hi⟩ :=
    hi u c hu (le_min_iff.mp hul).1 hc (le_min_iff.mp hcl).1 ψ hψ frame hf
  obtain ⟨ed, hed, hedc, hd⟩ :=
    hd u c hu (le_min_iff.mp hul).2 hc (le_min_iff.mp hcl).2 ψ hψ frame hf
  refine ⟨min ei ed, lt_min hei hed, (min_le_left _ _).trans heic, ?_⟩
  intro η hη hηm
  obtain ⟨di, hdi, hi⟩ := hi η hη (lt_of_lt_of_le hηm (min_le_left _ _))
  obtain ⟨dd, hdd, hd⟩ := hd η hη (lt_of_lt_of_le hηm (min_le_right _ _))
  refine ⟨max di dd, hdi.trans (le_max_left _ _), ?_⟩
  intro ratio hratio
  obtain ⟨si, hsi, hi⟩ := hi ratio ((le_max_left _ _).trans hratio)
  obtain ⟨sd, hsd, hd⟩ := hd ratio ((le_max_right _ _).trans hratio)
  refine ⟨max si sd, hsi.trans (le_max_left _ _), ?_⟩
  intro scale hs
  obtain ⟨Ci, Hi, hCi, hHi, hi⟩ := hi scale ((le_max_left _ _).trans hs)
  obtain ⟨k, Cd, Hd, hk, hCd, hHd, hd⟩ := hd scale ((le_max_right _ _).trans hs)
  refine ⟨k, Ci, Cd, max Hi Hd, hk, hCi, hCd, hHi.trans (le_max_left _ _), ?_⟩
  intro H hH
  obtain ⟨βi, hβi, hi⟩ := hi H ((le_max_left _ _).trans hH)
  obtain ⟨βd, hβd, hd⟩ := hd H ((le_max_right _ _).trans hH)
  refine ⟨max βi βd, hβi.trans (le_max_left _ _), ?_⟩
  intro β R hβ hR
  exact ⟨hi β R ((le_max_left _ _).trans hβ) hR,
    hd β R ((le_max_right _ _).trans hβ) hR⟩

theorem delDiskL2Assembly (h : DelPairL2.Stmt) : DelDiskL2.Stmt := by
  intro R n inst f hf μ M hM radius
  unfold diskCost
  calc
    _ ≤ ∑ _ : Site R R, 4*M := by
      apply Finset.sum_le_sum
      intro y _
      unfold diskCostAt
      apply iSup_le
      intro pair
      apply iSup_le
      intro hp
      obtain ⟨D,D',h₁,h₂⟩ := hp.2
      calc
        pairCost f pair ≤ 2*(∫⁻ q, ENNReal.ofReal (‖f q‖^2) ∂μ D) +
            2*(∫⁻ q, ENNReal.ofReal (‖f q‖^2) ∂μ D') :=
          h R n f hf (μ D) (μ D') pair h₁ h₂
        _ ≤ 2*M+2*M := by gcongr <;> exact hM _
        _ = 4*M := by ring
    _ = _ := by simp [nsmul_eq_mul]

end SigmaModel
