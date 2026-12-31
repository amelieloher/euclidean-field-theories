module

public import SigmaModel.Proofs.Hist.TerminalData.Energy
public import SigmaModel.Proofs.Hist.TerminalData.JointJet

/-!
# The facts on the literal data of the last stage, for `HistoryTerminalData`
(P2:L1463–1469, L1760, L1876–1878)

`StepTestFields` for `terminalData`, with the margin of the terminal tests.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryTerminalData

variable {R n : ℕ} [NeZero R] {t : Tests} {U : Config (Site R R) n → ℝ} {b : ℝ}
  {rules : Bond R → MoveRule (Site R R) Empty (Site R R) id noObs n} {E : PathEquivs rules}
  {budget cap : ℕ}

/-- At most two bonds have a given first end. -/
private theorem card_centre (hc : ∀ j, (rules j).centre = j.1) (x : Site R R) :
    (Finset.univ.filter fun j => (rules j).centre = x).card ≤ 2 := by
  have h : (Finset.univ.filter fun j => (rules j).centre = x) ⊆
      (Finset.univ : Finset (Fin 2)).image fun i => (x, i) := by
    intro j hj
    rw [Finset.mem_filter, hc] at hj
    exact Finset.mem_image.mpr ⟨j.2, Finset.mem_univ _, by rw [← hj.2]⟩
  exact (Finset.card_le_card h).trans (Finset.card_image_le.trans (by simp))

/-- The cutoffs which meet the moving set of a rule are centred near its bond. -/
private theorem card_cutoffs (j : Bond R) (M : Finset (Site R R)) (k r : ℕ)
    (hM : M ⊆ ball j.1 k) :
    (Finset.univ.filter fun z : Site R R ⊕ Empty =>
      (Sum.elim (fun x => ball x r) (fun x : Empty => x.elim) z ∩ M).Nonempty).card ≤
      (2 * (k + r) + 1) ^ 2 := by
  have h : (Finset.univ.filter fun z : Site R R ⊕ Empty =>
      (Sum.elim (fun x => ball x r) (fun x : Empty => x.elim) z ∩ M).Nonempty) ⊆
      (ball j.1 (k + r)).image Sum.inl := by
    rintro (x | x) hz
    · obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hz).2
      rw [Finset.mem_inter] at hw
      have h1 := (CompactPass.mem_ball_iff _ _ _).1 hw.1
      have h2 := (CompactPass.mem_ball_iff _ _ _).1 (hM hw.2)
      refine Finset.mem_image_of_mem _ ((CompactPass.mem_ball_iff _ _ _).2 ?_)
      have h3 := ScreenChains.maxDist_triangle j.1 w x
      rw [ScreenChains.maxDist_comm w x] at h3
      omega
    · exact x.elim
  exact (Finset.card_le_card h).trans (Finset.card_image_le.trans (CompactPass.ball_card _ _))

/-- `StepTestFields` of the last stage, with constants free of `b` and of the volume. -/
theorem testFields (hn : 3 ≤ n) (hR : 3 ≤ R) (hg : CutoffGuards (R := R) (n := n) t)
    {cut : PassProfile 1 2} {a₂ : ℝ}
    (hmargin : ∀ q : Config (Site R R) n,
      (∀ e, 0 < terminalPass t.mesh 8 a₂ cut q e) → Ecut t.rate q < t.T / 2)
    (hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension U) (ambientChart (chart t.τ)))
    (hpass : ∀ j, ∀ r ∈ (terminalData t U b rules E budget cap).running,
      (rules j).pass r = terminalPass t.mesh 8 a₂ cut r.1 j)
    (hc : ∀ j, (rules j).centre = j.1) {k : ℕ} (hmov : ∀ j, (rules j).moving ⊆ ball j.1 k)
    {Cχ C : ℝ}
    (hchi : ∀ x : Site R R,
      smoothBound (fun r : Config (Site R R ⊕ Empty) n => t.χ (splitState r).1 x) 9 Cχ ∧
      ∀ q q' : Config (Site R R) n, (∀ y ∈ ball x (t.rcut + 1), q y = q' y) →
        t.χ q x = t.χ q' x)
    (hC2 : 2 ≤ C) (hCχ : Cχ ≤ C) (hCk : (((2 * (k + (t.rcut + 1)) + 1) ^ 2 : ℕ) : ℝ) ≤ C) :
    StepTestFields (terminalData t U b rules E budget cap) C := by
  have ht : t.Valid := hg.1
  have hT : 0 < t.T := ht.2.2.2.2.2.2.2.1
  set d := terminalData t U b rules E budget cap with hd
  have hzero : ∀ (x : Site R R) (r : State (Site R R) Empty n),
      d.cutoff (Sum.inl x) r = t.χ r.1 x := fun _ _ => rfl
  have hsm : ∀ x : Site R R, smoothBound (d.cutoff (Sum.inl x) ∘ splitState) 9 Cχ :=
    fun x => (hchi x).1
  refine
    { domains := ?_
      energy := ⟨measurable_energy hn hR ht hU, smoothOn_energy hn hR ht hU⟩
      normalizer := normalizer hn hR hg hU
      outputCutoffs := ?_
      passOutput := ?_
      labelsAt := ?_
      blockSize := ?_
      fineCutoff := ?_
      cutoffCount := ?_
      cutoffLocal := ?_
      cutoff := ?_
      cutoffCentre := ?_
      cutoffJets := ?_
      cutoffOrders := ?_ }
  · refine ⟨(CompactLaws.isOpen_chart t.τ).preimage continuous_fst,
      ((isClosed_Ecut_le t.rate (6 * t.T)).preimage continuous_fst).measurableSet,
      ((isOpen_Ecut_lt t.rate t.T).preimage continuous_fst).measurableSet, ?_, ?_, ?_⟩
    · intro r hr
      have h : Ecut t.rate r.1 ≤ 3 * t.T := inputSupport_subset hg hr
      change Ecut t.rate r.1 ≤ 6 * t.T
      linarith
    · exact fun r hr => mem_chart_of_Ecut_le hg hr
    · intro r (hr : Ecut t.rate r.1 < t.T)
      exact mem_chart_of_Ecut_le hg (by linarith)
  · intro r (hr : Ecut t.rate r.1 < t.T) z
    rcases z with x | x
    · exact chi_eq_one hg hr x
    · exact x.elim
  · intro r hr hp
    have h := hmargin r.1 fun e => by
      rw [← hpass e r hr]
      exact hp e
    change Ecut t.rate r.1 < t.T
    linarith
  · intro x
    refine le_trans ?_ hC2
    exact_mod_cast card_centre hc x
  · intro x
    have h : (Finset.univ.filter fun z : Site R R ⊕ Empty => d.blockOf z = x) ⊆
        {Sum.inl x} := by
      rintro (y | y) hy
      · have h : y = x := (Finset.mem_filter.mp hy).2
        rw [h]
        exact Finset.mem_singleton_self _
      · exact y.elim
    have h1 := (Finset.card_le_card h).trans_eq (Finset.card_singleton _)
    exact le_trans (by exact_mod_cast h1) (le_trans one_le_two hC2)
  · exact fun _ _ _ _ => rfl
  · intro j
    refine le_trans ?_ hCk
    refine Nat.cast_le.mpr ?_
    refine le_trans (Finset.card_le_card fun z hz => ?_)
      (card_cutoffs j (rules j).moving k (t.rcut + 1) (hmov j))
    rw [Finset.mem_filter] at hz ⊢
    rcases z with x | x
    · exact hz
    · exact x.elim
  · intro z r r' h
    rcases z with x | x
    · exact (hchi x).2 r.1 r'.1 fun y hy => h (Sum.inl y) hy
    · exact x.elim
  · intro z
    refine ⟨measurable_cutoff z, ?_⟩
    rcases z with x | x
    · exact ⟨(hsm x).1, fun r => t.cut.bounds _⟩
    · exact x.elim
  · intro z
    rcases z with x | x
    · exact CompactPass.ball_of_dist (by simp [Hist.StepData.blockOf, hd, terminalData, siteDist])
    · exact x.elim
  · intro m I v r _ h9 hv z
    rcases z with x | x
    · exact (abs_jointJet_le_of_smoothBound (hsm x) h9 r I v hv).trans hCχ
    · exact x.elim
  · intro m
    have h := fun x => exists_jointJet_bound_of_smoothBound (hsm x) m
    choose K hK hb using h
    have hsum : 0 ≤ ∑ x, K x := Finset.sum_nonneg fun x _ => (hK x).le
    refine ⟨1 + ∑ x, K x, by linarith, fun I v r hv z => ?_⟩
    rcases z with x | x
    · have h1 := Finset.single_le_sum (f := K) (fun y _ => (hK y).le) (Finset.mem_univ x)
      exact (hb x I v r hv).trans (by linarith)
    · exact x.elim

end SigmaModel.HistoryTerminalData
