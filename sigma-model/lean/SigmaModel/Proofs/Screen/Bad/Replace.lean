module

public import SigmaModel.Proofs.Screen.Bad.Tilt
public import SigmaModel.Proofs.Screen.Bad.Trace
public import SigmaModel.Proofs.Screen.Bad.Union
public import SigmaModel.Proofs.Screen.Entry.Closed.ScreenTraceMaximum

/-!
# ScreenBadReplace
Weighted replacement of the bad-vertex indicator, L6163.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open Bg ScreenBad

private theorem trace_max_integral {n L J t w side : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    (hbox : IsScreenBox t w side) {β : ℝ} (hβ : 0 < β) (B : ℕ → ℝ)
    (hB : ∀ j ≤ J, 0 < B j) (a : Site t w)
    (ν : Measure (Config (Site t w) n)) [IsProbabilityMeasure ν] :
    let X := square a side
    let T := screenTraceBound L (L ^ J) J β B X ν
    T < ⊤ ∧ ∃ A : Config (Site t w) n → ℝ,
      (A = (fun _ => 1) ∨ ∃ j ≤ J, ∃ z ∈ X, square z (L ^ j) ⊆ X ∧
        A = fun q => screenTraceTest L (L ^ J) j β (B j) z q ^ 2) ∧
      T.toReal = ∫ q, A q ∂ν := by
  obtain ⟨_, hf, hmax, _⟩ := ScreenTraceMaximum.proof n L J t w side hn hL hbox β B hβ hB a ν
  refine ⟨hf, ?_⟩
  rcases hmax with h | ⟨j, hj, z, hz, hsub, h⟩
  · exact ⟨fun _ => 1, Or.inl rfl, by simp [h]⟩
  · refine ⟨_, Or.inr ⟨j, hj, z, hz, hsub, rfl⟩, ?_⟩
    obtain ⟨hm, hb, _⟩ := trace_test (n := n) (r := L ^ J) hn hL hβ (hB j hj) z
    rw [h]
    exact second_moment ν hm (fun q => by simpa [Real.norm_of_nonneg (hb q).1] using (hb q).2)

private theorem indicator_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω) (hE : MeasurableSet E) :
    (∫ q, E.indicator (fun _ => (1 : ℝ)) q ∂μ) = (μ E).toReal := by
  rw [integral_indicator hE, integral_const]
  simp [Measure.real]

theorem ScreenBadReplace.proof_of (hgrid : ScreenGridRotation.Stmt) : ScreenBadReplace.Stmt := by
  classical
  intro n L hn hL K ε hK hε
  obtain ⟨C, hC, hUnion⟩ := union_bound hgrid n L hn hL K ε hK hε
  refine ⟨C, hC, ?_⟩
  intro β B J k hdata r₀ S a b t w _ _ _ _ hT o v η X bad F hF hb hExt μ
  have hG := TorusDisintegration.proof n (by omega) β t w
  let : IsProbabilityMeasure μ := hG.1
  obtain ⟨M, hM⟩ := hb
  have hi : Integrable F μ := integrable_nonneg_bounded hF hM
  have hmass : 0 ≤ ∫ q, F q ∂μ := integral_nonneg fun q => (hM q).1
  by_cases hm : 0 < ∫ q, F q ∂μ
  · obtain ⟨hp, hinv, hint⟩ :=
      exterior_tilt (by omega) X μ (hG.2 X) hF (fun q => (hM q).1) hExt hi hm
    let ν := μ.withDensity fun q => ENNReal.ofReal (F q / ∫ q, F q ∂μ)
    let : IsProbabilityMeasure ν := hp
    have hβ : 0 < β := by have := hdata.1; linarith
    have hB : ∀ j ≤ J, 0 < B j := fun j hj => zero_lt_one.trans_le (hdata.2.2 j hj).1
    obtain ⟨hbox, _, _⟩ := box_data hT
    obtain ⟨hfin, A, hA, hEq⟩ := trace_max_integral hn hL hbox hβ B hB
      (screenVertex o S v - ((↑(5 * S) : ZMod t), (↑(5 * S) : ZMod w))) ν
    change (screenTraceBound L (L ^ J) J β B X ν).toReal = _ at hEq
    refine ⟨A, hA, ?_⟩
    have h := hUnion β B J k hdata a b t w hT o v η ν hinv hfin
    have hE := (ScreenBadLocal.proof n a b t w S hn hT β ε o v η).1
    have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    have hdenom : 0 < 1 + (k : ℝ) * Real.log L := by
      have hLog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega))
      positivity
    rw [ENNReal.toReal_ofReal (by positivity)] at hReal
    have hbound : (ν {q | bad q}).toReal ≤
        C / (1 + (k : ℝ) * Real.log L) * ∫ q, A q ∂ν := by
      rw [← hEq]
      calc
        _ ≤ C * (screenTraceBound L (L ^ J) J β B X ν).toReal /
            (1 + (k : ℝ) * Real.log L) := hReal
        _ = _ := by ring
    rw [hint (fun q => if bad q then 1 else 0), hint A]
    have he : (∫ q, (if bad q then 1 else 0 : ℝ) ∂ν) = (ν {q | bad q}).toReal := by
      simpa only [Set.indicator, Set.mem_ofPred_eq] using
        indicator_integral ν {q | bad q} hE
    change (∫ q, F q ∂μ) * (∫ q, (if bad q then 1 else 0 : ℝ) ∂ν) ≤
      _ * ((∫ q, F q ∂μ) * ∫ q, A q ∂ν)
    rw [he, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hbound hmass
  · refine ⟨fun _ => 1, Or.inl rfl, ?_⟩
    have hz : ∫ q, F q ∂μ = 0 := le_antisymm (le_of_not_gt hm) hmass
    have hae := (integral_eq_zero_iff_of_nonneg (fun q => (hM q).1) hi).mp hz
    have he : (∫ q, F q * (if bad q then 1 else 0) ∂μ) = 0 := by
      rw [← integral_zero (α := Config (Site t w) n) (μ := μ) (G := ℝ)]
      apply integral_congr_ae
      filter_upwards [hae] with q hq
      simp [hq]
    rw [he]
    simp [hz]

end SigmaModel
