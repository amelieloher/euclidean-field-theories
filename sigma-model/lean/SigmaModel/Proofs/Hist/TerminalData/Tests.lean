module

public import SigmaModel.Statements.Hist.DataFacts
public import SigmaModel.Proofs.Moves.RatioJets.Endpoint
public import SigmaModel.Proofs.Compact.Laws.WeightSupport

/-!
# The literal tests of the last stage, for `HistoryTerminalData`
(P2:L901–905, L1463–1480, L1760, L1876–1878)

The domains `Ecut ≤ c`, the chart and the site cutoffs `χ` under `CutoffGuards`.
-/

public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryTerminalData

variable {R n : ℕ} [NeZero R]

theorem continuous_weightedEnergy (rate : ℝ) (x : Site R R) :
    Continuous (fun q : Config (Site R R) n => weightedEnergy rate q x) := by
  unfold weightedEnergy
  refine continuous_finsetSum _ fun e _ => continuous_const.mul ?_
  exact (CompactLaws.continuous_chord e).rpow_const fun _ => Or.inr (by norm_num [Compact.p])

theorem Ecut_le_iff (rate : ℝ) (q : Config (Site R R) n) (c : ℝ) :
    Ecut rate q ≤ c ↔ ∀ x, weightedEnergy rate q x ≤ c :=
  ciSup_le_iff (Finite.bddAbove_range _)

theorem Ecut_lt_iff (rate : ℝ) (q : Config (Site R R) n) (c : ℝ) :
    Ecut rate q < c ↔ ∀ x, weightedEnergy rate q x < c := by
  constructor
  · intro h x
    exact (le_ciSup (Finite.bddAbove_range (weightedEnergy rate q)) x).trans_lt h
  · intro h
    obtain ⟨x, hx⟩ := exists_eq_ciSup_of_finite (f := weightedEnergy rate q)
    unfold Ecut
    rw [← hx]
    exact h x

theorem isClosed_Ecut_le (rate c : ℝ) :
    IsClosed {q : Config (Site R R) n | Ecut rate q ≤ c} := by
  simp only [Ecut_le_iff, Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_le (continuous_weightedEnergy rate x) continuous_const

theorem isOpen_Ecut_lt (rate c : ℝ) :
    IsOpen {q : Config (Site R R) n | Ecut rate q < c} := by
  simp only [Ecut_lt_iff, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun x =>
    isOpen_lt (continuous_weightedEnergy rate x) continuous_const

variable {t : Tests}

/-- The running domain lies in the local chart, since `8 T < τ ^ p`. -/
theorem mem_chart_of_Ecut_le (hg : CutoffGuards (R := R) (n := n) t)
    {q : Config (Site R R) n} (h : Ecut t.rate q ≤ 6 * t.T) : q ∈ chart t.τ := by
  obtain ⟨hv, h8, -⟩ := hg
  have hτ : 0 < t.τ := hv.2.2.2.2.1
  have hT : 0 < t.T := hv.2.2.2.2.2.2.2.1
  intro e
  have h0 : chord q e ^ Compact.p ≤ weightedEnergy t.rate q e.1 := by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun e' =>
      Real.exp (-t.rate * bondDistance e.1 e') * chord q e' ^ Compact.p)
      (fun e' _ => mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
      (Finset.mem_univ e))
    simp [bondDistance, siteDist]
  have h1 : chord q e ^ Compact.p < t.τ ^ Compact.p := by
    linarith [(Ecut_le_iff _ _ _).1 h e.1]
  exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hτ.le (by norm_num [Compact.p])).1 h1

/-- The site cutoffs are one below the output level. -/
theorem chi_eq_one (hg : CutoffGuards (R := R) (n := n) t) {q : Config (Site R R) n}
    (h : Ecut t.rate q < t.T) (x : Site R R) : t.χ q x = 1 := by
  have hT : 0 < t.T := hg.1.2.2.2.2.2.2.2.1
  refine t.cut.one _ ((div_le_one hT).mpr ?_)
  linarith [(hg.2.2 q x).1, (Ecut_lt_iff _ _ _).1 h x]

/-- Where all site cutoffs are nonzero the weighted energy is below `3 T`. -/
theorem Ecut_le_of_chi_ne (hg : CutoffGuards (R := R) (n := n) t)
    {q : Config (Site R R) n} (h : ∀ x, t.χ q x ≠ 0) : Ecut t.rate q ≤ 3 * t.T := by
  have hT : 0 < t.T := hg.1.2.2.2.2.2.2.2.1
  refine (Ecut_le_iff _ _ _).2 fun x => ?_
  have h2 : t.Ezero q x / t.T < 2 := by
    by_contra hc
    exact h x (t.cut.zero _ (not_lt.mp hc))
  rw [div_lt_iff₀ hT] at h2
  linarith [(hg.2.2 q x).2]

theorem continuous_chi (t : Tests) (x : Site R R) :
    Continuous (fun q : Config (Site R R) n => t.χ q x) := by
  unfold Tests.χ Tests.Ezero
  refine t.cut.smooth.continuous.comp ((continuous_finsetSum _ fun e _ => ?_).div_const _)
  split_ifs
  · refine (continuous_const.mul ?_).mul
      (continuous_const.sub (t.chordCut.smooth.continuous.comp (CompactLaws.continuous_chord e)))
    exact (CompactLaws.continuous_chord e).rpow_const fun _ => Or.inr (by norm_num [Compact.p])
  · exact continuous_const

/-- The site cutoffs are local and have jets bounded uniformly in the volume (P2:L1760). -/
theorem chi_jets_local (hn : 3 ≤ n) (t : Tests) (hv : t.Valid) (cut : PassProfile 1 2)
    (a₂ : ℝ) (ha₂ : 8 < a₂) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (R : ℕ) [NeZero R], 3 ≤ R → ∀ x : Site R R,
      smoothBound (fun r : Config (Site R R ⊕ Empty) n => t.χ (splitState r).1 x) 9 C ∧
      ∀ q q' : Config (Site R R) n, (∀ y ∈ ball x (t.rcut + 1), q y = q' y) →
        t.χ q x = t.χ q' x := by
  obtain ⟨C, hC, h⟩ := CompactEndpointPasses.proof n hn t hv cut a₂ ha₂
  refine ⟨C, hC, fun R _ hR x => ?_⟩
  obtain ⟨-, -, hs, hl⟩ := (h R hR 1 le_rfl).1 (.inr x)
  rw [Real.one_rpow, mul_one] at hs
  exact ⟨hs, fun q q' hq => hl (q, noObservation) (q', noObservation) hq fun y => y.elim⟩

end SigmaModel.HistoryTerminalData
