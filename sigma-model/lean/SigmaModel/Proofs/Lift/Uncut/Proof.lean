module

public import SigmaModel.Proofs.Lift.Uncut.Bounds
public import SigmaModel.Proofs.Lift.Uncut.WordGerm
public import SigmaModel.Statements.Lift.Uncut

/-! LiftUncutSmooth, L3995 and L4016. The common coordinates supply a smooth
ambient extension and the finite inverse has a uniform polynomial strength exponent. -/

public section

namespace SigmaModel

open Bg LiftUncutSmoothProof LiftFlatScore Filter
open scoped Topology

noncomputable section

theorem LiftUncutSmooth.proof : LiftUncutSmooth.Stmt := by
  classical
  intro n hn L _ hL φ A F σpoly Bpoly d c C hc hcC r
  by_cases hσ : ∀ p ∈ polyOrders, 0 < σpoly p.1 p.2
  · obtain ⟨E, hE⟩ := ambientUncut_jets n L r hn hL φ A F σpoly Bpoly d c C hc hcC hσ
    obtain ⟨Q, hQ, hword⟩ := ambient_word_bound r
    obtain ⟨T, hT, hchart⟩ := chart_threshold n
    refine ⟨E, fun J Cjet => ?_⟩
    obtain ⟨K, b₀, hK, hb₀, hjet⟩ := hE J Cjet
    refine ⟨Q*K, max (max b₀ T) (Real.exp 3), mul_pos hQ hK,
      hb₀.trans_le ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
    intro D hb hJ hl hupper hspec
    have hbase := (le_max_left _ _).trans hb
    have hD := hchart D.strength ((le_max_right _ _).trans hbase)
    have hlog := Real.log_le_log (Real.exp_pos 3) ((le_max_right _ _).trans hb)
    rw [Real.log_exp] at hlog
    have hr : ChartReady D :=
      ⟨(Real.exp_pos 3).trans_le ((le_max_right _ _).trans hb), hlog, hD.2⟩
    have hready : RawReady D :=
      ⟨hr, raw_cov_posDef D c C hc hcC hupper hspec, raw_polynomial_jets D hn hr hl⟩
    intro Y I e x α p hp
    let G := ambientUncut D e x α
    have he := ambientUncut_eventually D hready e x α p hp
    have hs := ambientUncut_smooth D hn hr hc hcC hl hupper hspec e x α p hp
    have hj := hjet D ((le_max_left _ _).trans hbase) hr hJ hl hupper hspec e x α p hp
    refine ⟨⟨G, hs, he⟩, fun w hw hunit => ?_⟩
    exact (hword p G _ _ he hj w hw hunit).trans (by rw [mul_assoc])
  · refine ⟨0, fun J Cjet => ⟨1, Real.exp 2, zero_lt_one, Real.exp_lt_exp.mpr (by norm_num), ?_⟩⟩
    intro D _ _ hl
    exact False.elim (hσ (fun p hp => (hl.2.2.2.2.1 p hp).1))

end

end SigmaModel

