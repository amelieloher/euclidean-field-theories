module

public import SigmaModel.Statements.Count.Rule

/-! # Assemblies for l.count.contract and p.count.rotation/continuity (L7030–L7099) -/

@[expose] public section

open scoped ENNReal

namespace SigmaModel

theorem CountContinuityFrame.map {Q R : CountContinuityConclusion}
    (hq : CountContinuityFrame Q)
    (h : ∀ {n : ℕ} {e v : Amb n} (f : IsFrame e v) T V Cl φ L H P D W K C,
      T.formal.sym = turnCodes → V.formal.sym = turnCodes →
      Q f T V Cl φ L H P D W K C → R f T V Cl φ L H P D W K C) :
    CountContinuityFrame R := by
  intro n hn φ hφ Cl hCl
  obtain ⟨L₀, D₀, hD₀, hQ⟩ := hq hn φ hφ Cl hCl
  refine ⟨L₀, D₀, hD₀, fun L hL hL' he T V hT hV σ a C ρ ha hC hρ hr hco hd => ?_⟩
  obtain ⟨W₀, hw, hh⟩ := hQ L hL hL' he T V hT hV σ a C ρ ha hC hρ hr hco hd
  refine ⟨W₀, hw, fun W hW => ?_⟩
  obtain ⟨K₀, hk, hh⟩ := hh W hW
  refine ⟨K₀, hk, fun K hK => ?_⟩
  obtain ⟨C₀, P₀, hc, hp, hh⟩ := hh K hK
  refine ⟨C₀, P₀, hc, hp, fun C' hC' P D hP hD => ?_⟩
  obtain ⟨H₀, hH₀, hh⟩ := hh C' hC' P D hP hD
  exact ⟨H₀, hH₀, fun H hH e v f => h f T V Cl φ L H P D W K C' hT.2.2.1 hV.2.2.1 (hh H hH e v f)⟩

theorem CountContinuityFrame.and {Q R : CountContinuityConclusion}
    (hq : CountContinuityFrame Q) (hr : CountContinuityFrame R) :
    CountContinuityFrame fun h T V Cl φ L H P D W K C =>
      Q h T V Cl φ L H P D W K C ∧ R h T V Cl φ L H P D W K C := by
  intro n hn φ hφ Cl hCl
  obtain ⟨Lq, Dq, hDq, hq⟩ := hq hn φ hφ Cl hCl
  obtain ⟨Lr, Dr, _, hr⟩ := hr hn φ hφ Cl hCl
  refine ⟨max Lq Lr, max Dq Dr, hDq.trans_le (le_max_left ..), ?_⟩
  intro L hL hL' he T V hT hV σ a C ρ ha hC hρ hρ' hco hd
  obtain ⟨Wq, hWq, hq⟩ :=
    hq L ((le_max_left ..).trans hL) hL' he T V hT hV σ a C ρ ha hC hρ hρ' hco hd
  obtain ⟨Wr, _, hr⟩ :=
    hr L ((le_max_right ..).trans hL) hL' he T V hT hV σ a C ρ ha hC hρ hρ' hco hd
  refine ⟨max Wq Wr, hWq.trans (le_max_left ..), fun W hW => ?_⟩
  obtain ⟨Kq, hKq, hq⟩ := hq W ((le_max_left ..).trans hW)
  obtain ⟨Kr, _, hr⟩ := hr W ((le_max_right ..).trans hW)
  refine ⟨max Kq Kr, hKq.trans (le_max_left ..), fun K hK => ?_⟩
  obtain ⟨Cq, Pq, hCq, hPq, hq⟩ := hq K ((le_max_left ..).trans hK)
  obtain ⟨Cr, Pr, _, _, hr⟩ := hr K ((le_max_right ..).trans hK)
  refine ⟨max Cq Cr, max Pq Pr, hCq.trans (le_max_left ..), hPq.trans_le (le_max_left ..),
    fun C' hC' P D hP hD => ?_⟩
  have hP0 : 0 ≤ P := by linarith [hPq.trans_le ((le_max_left Pq Pr).trans hP)]
  have hqD : Dq * P + 2 < D := by
    linarith [mul_le_mul_of_nonneg_right (le_max_left Dq Dr) hP0]
  have hrD : Dr * P + 2 < D := by
    linarith [mul_le_mul_of_nonneg_right (le_max_right Dq Dr) hP0]
  obtain ⟨Hq, hHq, hq⟩ := hq C' ((le_max_left ..).trans hC') P D ((le_max_left ..).trans hP) hqD
  obtain ⟨Hr, _, hr⟩ := hr C' ((le_max_right ..).trans hC') P D ((le_max_right ..).trans hP) hrD
  exact ⟨max Hq Hr, hHq.trans_le (le_max_left ..), fun H hH e v h =>
    ⟨hq H ((le_max_left ..).trans hH) e v h, hr H ((le_max_right ..).trans hH) e v h⟩⟩

private theorem CountRemainder.IsSmooth.seven {n : ℕ} {G : Type} [AddCommGroup G]
    {U : Periods G} {u : ℝ} {a : CountRemainder n G} (h : a.IsSmooth U 8 u) :
    a.IsSmooth U 7 u :=
  ⟨fun o P E q hq m A => ⟨((h.1 o P E q hq m A).1).of_le (by norm_num),
      ((h.1 o P E q hq m A).2).of_le (by norm_num)⟩,
    fun o P E q hq m A => (h.2 o P E q hq m A).of_le (by norm_num)⟩

/-- Combine the fixed-data Cauchy estimate with the one-input continuity estimate (L7094–L7099). -/
theorem countRotationContinuity (hr : CountRuleRestores.Stmt) (hh : CountRuleHolomorphic.Stmt)
    (hd : CountRuleDisk.Stmt) (hn : CountAdmittedNorm.Stmt) (ht : CountDistanceLaws.Stmt)
    (hc : CountContract.Stmt) (hnear : CountRuleNear.Stmt) : CountRotationContinuity.Stmt := by
  apply CountContinuityFrame.map
    (CountContinuityFrame.and (CountContinuityFrame.and (CountContinuityFrame.and hr hh) hd) hnear)
  intro n e v h T V Cl φ L H P D W K C hTs hVs hAll
  obtain ⟨⟨⟨hR, hH⟩, hD⟩, hN⟩ := hAll
  refine ⟨hR, ?_⟩
  intro j hj G G' _ _ _ _ U U' w w' hw hl hl' hww hm hm' ε hε
  obtain ⟨i₀, hN⟩ := hN j hj G G' U U' w w' hw hl hl' hww hm hm' ε hε
  refine ⟨i₀, ?_⟩
  intro i hi₀ hi s b hb a d ha hd' X Y
  let F := fun a => (countRule h G G' X U U' a).remainder
  let F' := fun a => (countRule h G G' Y U U' a).remainder
  have hX := hR j hj G G' U U' w w' hw hl hl' hww hm hm' i hi b hb T (.inl rfl)
  have hY := hR j hj G G' U U' w w' hw hl hl' hww hm hm' i hi b hb V (.inr rfl)
  have hds := hD j hj G G' U U' w w' hw hl hl' hww hm hm' i hi
  obtain ⟨hfin, hball⟩ := hds.2 d a hd' ha
  have haX := (hX.2 a (by simpa [CountTower.stepData, FormalTower.stepData, hTs] using ha))
  have hdX := (hX.2 d (by simpa [CountTower.stepData, FormalTower.stepData, hTs] using hd'))
  have hdY := (hY.2 d (by simpa [CountTower.stepData, FormalTower.stepData, hVs] using hd'))
  have hsa := haX.isSmooth.seven
  have hsd := hdX.isSmooth.seven
  have hsd' := hdY.isSmooth.seven
  have hop := hc U U' s i hds.1 d a F hfin hsd hsa (by
    intro t ht' ρ hρ hρdist
    obtain ⟨ρ', hρ', hline⟩ := hball t ht' ρ hρ hρdist
    refine ⟨hH j hj G G' U U' w w' hw hl hl' hww hm hm' i hi b hb T (.inl rfl)
      d (a - d) t ρ ρ' hρ hρ' hline, fun z hz => ?_⟩
    have hz' : z ∈ Metric.ball (t : ℂ) ρ' :=
      Metric.mem_ball.2 ((Metric.mem_sphere.1 hz).trans_lt hρ')
    let az := d.line (a - d) z
    have hAz : az.Admitted U T.formal.sym s i 7 32 (2 + 2) w := by
      rw [hTs, show (2 : ℝ) + 2 = 4 by norm_num]
      exact hline z hz'
    have hAd := hX.1 az hAz
    have hpos := hds.1 (i + 1) (by simp)
    exact hn U' s (i + 1) 7 7 64 64 (1 / 2) w' X.sym _ hpos.1 hpos.2 le_rfl le_rfl
      hAd.2.2.2.2)
  have hpos := hds.1 (i + 1) (by simp)
  have hh := ht U' s (i + 1) hpos.1 hpos.2 (F a) (F d) (F' d) hsa hsd hsd'
  exact hh.1.trans (add_le_add (hh.2.trans hop) (hN i hi₀ hi b hb d hd'))

end SigmaModel
