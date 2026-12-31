module

public import SigmaModel.Proofs.Exp.Integral.MemberValue
public import SigmaModel.Proofs.Obs.TorusStep.SiteDist
public import SigmaModel.Statements.Exp.Assembly

/-! SelectionIntegralMember (L1553, L1566–L1590, L1660–L1675). -/

public section

namespace SigmaModel

open Classical MeasureTheory ExpIntegral

theorem SelectionIntegralMember.proof_of (hMark : MarkedValue.Stmt)
    (hFail : FailureBound.Stmt) (hLarge : LargeStep.Stmt) : SelectionIntegralMember.Stmt := by
  intro n Cl hn hCl
  obtain ⟨mm, Lm, Pm, hm⟩ := hMark n Cl hn hCl
  obtain ⟨mf, Lf, Pf, hf⟩ := (hFail n Cl hn hCl).atAccuracy 0
  obtain ⟨Ps, hs⟩ := hLarge n 1 Cl hn
  obtain ⟨D, hD, hd⟩ := TorusSiteDist.proof
  refine ⟨0, max 2 (max Lm Lf), max Ps (max Pm Pf), ?_⟩
  intro L hL σ a
  have hL₂ : 2 ≤ L := (le_max_left _ _).trans hL
  have hLm : Lm ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLf : Lf ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  obtain ⟨Wm, hWm, hm⟩ := hm L hLm σ a
  obtain ⟨Wf, hWf, hf⟩ := hf L hLf σ a
  refine ⟨max Wm Wf, hWm.trans (le_max_left _ _), fun W hW => ?_⟩
  obtain ⟨Cm, hCm, hm⟩ := hm W ((le_max_left _ _).trans hW)
  obtain ⟨Cf, _, hf⟩ := hf W ((le_max_right _ _).trans hW)
  refine ⟨max Cm Cf, hCm.trans (le_max_left _ _), fun Kc hKc => ?_⟩
  obtain ⟨Km, hKm, hm⟩ := hm Kc ((le_max_left _ _).trans hKc)
  obtain ⟨Kf, hKf, hf⟩ := hf Kc ((le_max_right _ _).trans hKc)
  let K := max (2 * Km) (max Kf (Real.exp 1))
  let Kb : ℝ := (20 * L + 1)^2
  let S : ℝ := max 1 (max (5 * L) (2 * Km * D * 24^2 * (Kb+1)))
  have hKmK : 2*Km ≤ K := le_max_left _ _
  have hKm' : Km ≤ K := by linarith
  have hKf' : Kf ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKe : Real.exp 1 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK : 1 ≤ K := hKf.trans hKf'
  have hS : 1 ≤ S := le_max_left _ _
  refine ⟨K, hK, fun P hP => ?_⟩
  obtain ⟨Hm, hm⟩ := hm P ((le_max_left _ _).trans ((le_max_right _ _).trans hP))
  obtain ⟨Hf, hf⟩ := hf P ((le_max_right _ _).trans ((le_max_right _ _).trans hP))
  obtain ⟨Hs, hs⟩ := hs P ((le_max_left _ _).trans hP) L hL₂ S hS
  refine ⟨max Hs (max Hm Hf), fun H hH k hk X₀ hX₀ => ?_⟩
  have hlarge := hs H ((le_max_left _ _).trans hH) σ a W Kc k hk X₀ hX₀
  have hm := hm H ((le_max_left _ _).trans ((le_max_right _ _).trans hH)) k hk X₀ hX₀
  have hf := hf H ((le_max_right _ _).trans ((le_max_right _ _).trans hH)) k hk X₀ hX₀
  intro 𝕜 inst G G' instG instG' X r δ κ hData hreg
  subst X₀
  have hmarked := hm 𝕜 G G' X r δ κ rfl (hreg.mono hKm')
  have hfailure := hf 𝕜 G G' X r δ κ rfl (hreg.mono hKf')
  obtain ⟨ε, ker, cov, hS', hO, hsym⟩ := hX₀.kernels
  have hg := hO.grid.lawful
  have hc := hreg.coarse
  have hside : (X.g.side : ℝ) ≤ 5 * L := by
    rcases hX₀.side with h | h <;> rw [h] <;> push_cast <;> linarith [Nat.cast_nonneg (α:=ℝ) L]
  have hM : (X.g.side : ℝ) ≤ X.M := hside.trans
    (((le_max_left _ _).trans (le_max_right _ _)).trans hlarge.range.1)
  have hKb : (X.g.block.card : ℝ) ≤ Kb := by
    dsimp [Kb]
    exact_mod_cast block_card_bound X hg L hX₀.side
  have hSK : 2*Km*D*24^2*(Kb+1) ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have hu := hlarge.ratioU.1
  have hu' := hu.trans_le hlarge.ratioU.2.1
  have hWpos : 0 < X.W := by
    rw [hX₀.scaleW]
    exact zero_lt_one.trans_le (hWm.trans ((le_max_left _ _).trans hW))
  have hKcpos : 0 < X.Kc := by
    rw [hX₀.scaleK]
    exact zero_lt_one.trans_le (hCm.trans ((le_max_left _ _).trans hKc))
  let : NeZero n := ⟨by omega⟩
  intro w N hw hw₁ hN hNK _ C hC V hV
  let B := X.selections.support C
  let m := StepOn.patternOf C
  have hfail (η : Config (X.fixed B m) n) :
      MeasurableSet (failureEvent X C V η) ∧
        X.noise n B m (failureEvent X C V η) ≤
          ENNReal.ofReal (Kf * Real.exp (-X.p^2/Kf * (failures C).card)) := by
    have hgood := X.goodOutput_of_test hu' hV
    have hh := hfailure B m V η ∅ (failures C) (fun l hl =>
      ⟨support_subset X (Finset.mem_filter.mp hl).1, hgood l (Finset.mem_filter.mp hl).1⟩)
    simpa [failureEvent, pow_zero, Finset.card_empty] using hh
  have hvalue := member_value X hu hu' hWpos hKcpos hw hw₁ hN hNK C V hV Km Kf hKf
    hmarked hfail
  have hdraw := drawn_card_le X (hd G X.T) hD.le hg hc hM B m V
  have hb := draw_budget X hKm hS hKb hSK hlarge B m hdraw
  have ha := absorb X hC.2.1 hKm hKf hK hKmK hKf' hKe w (fun k => (hw k).nonneg) N hN B hb
  have hprod : 0 ≤ ∏ l ∈ C, labelBound K X.p w N l := by
    apply Finset.prod_nonneg
    intro l hl
    cases l <;> simp only [labelBound]
    all_goals first
      | exact Real.exp_nonneg _
      | exact mul_nonneg (zero_le_one.trans hK) (hN _ _)
      | exact mul_nonneg (zero_le_one.trans hK) (pow_nonneg ((hw _).nonneg _ _) _)
  simp only [pow_zero, mul_one]
  exact hvalue.trans ((mul_le_mul_of_nonneg_left ha (zero_le_one.trans hKf)).trans
    (mul_le_mul_of_nonneg_right hKf' hprod))

end SigmaModel
