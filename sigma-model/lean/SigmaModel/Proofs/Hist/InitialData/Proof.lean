module

public import SigmaModel.Proofs.Hist.InitialData.Literal

/-!
# HistoryInitialData (P2:L1482–1506, L1510–1536, L1708–1769)

Assembly of the initial rule data from the given move family and the
named area-change and smoothness statements.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryInitialData

noncomputable section

variable {R n : ℕ} [NeZero R] [LinearOrder (InitialLabel R)]
  {t : Tests} {b B c₀ cpath C : ℝ} {k D N M P : ℕ}
  {rules : InitialLabel R → MoveRule (Site R R) Empty (Site R R) id noObs n}
  {E : PathEquivs rules} {budget cap : ℕ}

omit [LinearOrder (InitialLabel R)] in
private theorem path_drop {j : InitialLabel R}
    (h : (rules j).PathDescent (fun r => torusEnergy 1 r.1) Set.univ b B cpath)
    (hb : 1 ≤ b) (hBC : B ≤ C) {r : State (Site R R) Empty n}
    {mark : (rules j).Mark} (hr : (r, mark) ∈ (rules j).support)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    let d := initialData t b rules E budget cap
    d.energy ((rules j).path mark s r) - d.energy r ≤
      C / Real.sqrt b * s - cpath * s ^ 2 := by
  dsimp only
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  rw [energy_eq hbpos.ne', energy_eq hbpos.ne']
  have hbound := (h r mark hr (Or.inl (Set.mem_univ _)) s hs hs').2
  have he : b ^ (-1 / 2 : ℝ) = (Real.sqrt b)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hbpos.le, Real.sqrt_eq_rpow]
  rw [he, ← div_eq_mul_inv] at hbound
  exact hbound.trans (sub_le_sub_right
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hBC (Real.sqrt_nonneg b)) hs) _)
private theorem properties (hArea : HistoryRuleAreas.Stmt) (hn : 3 ≤ n) (hR : 3 ≤ R)
    (ht : t.Valid) (hg : CutoffGuards (R := R) (n := n) t)
    (hb : 1 ≤ b) (hB : 1 ≤ B) (hc₀ : 0 < c₀) (hcp : 0 < cpath)
    (hBC : B ≤ C) (h3C : 3 ≤ C) (hNC : (N : ℝ) ≤ C)
    (hkC : (((2 * k + 1) ^ 2 : ℕ) : ℝ) ≤ C) (hD : D ≤ ⌈logarithmic C P b⌉₊)
    (hG : InitialRuleGood t b B c₀ cpath k D N M rules)
    (hE : ∀ j mark s, 0 ≤ s → s ≤ 1 → ∀ r, E j mark s r = (rules j).path mark s r)
    (hcap : C * Fintype.card (Site R R) ≤ cap ∧
      (∑ j, (1 + C * ∑ i ∈ neighbours rules j, ((rules i).moving.card : ℝ))) ≤ budget ∧
      ∀ j, 2 * cap * (neighbours rules j).card ≤ budget) :
    RuleProperties (initialData t b rules E budget cap) C P c₀ cpath := by
  classical
  let d := initialData t b rules E budget cap
  have h1C : 1 ≤ C := hB.trans hBC
  obtain ⟨⟨hMarks, hFamily, hOverlap⟩, hMoves, hCount, -⟩ := hG
  simp only [forall_and] at hFamily hMoves
  obtain ⟨hNorm, hLocal, hBlock, -, hMaps, hWeights, hCentre, hNonempty,
    hMoving, hPatch, -, -, hPass⟩ := hFamily
  obtain ⟨hDesc, hPaths, hDrop, -⟩ := hMoves
  have hpass (j : InitialLabel R) (r : State (Site R R) Empty n) :
      (rules j).pass r = t.initialPass b r.1 j :=
    hPass j r (Set.mem_univ _)
  have hsize (j : InitialLabel R) : ((rules j).moving.card : ℝ) ≤ C := by
    have hn := (Finset.card_le_card (hMoving j)).trans (ball_card_le _ k)
    exact (Nat.cast_le.mpr hn).trans hkC
  obtain ⟨hjac, hjacL, hpjac⟩ := hArea n hn R hR (Site R R) Empty (InitialLabel R) d B hB
    (fun j => ⟨hNorm j, hLocal j, hMaps j⟩) (fun _ => hPaths) (fun _ => hE)
  exact
  { positive := ⟨h1C, hb, hc₀, hcp⟩
    domains := ⟨isOpen_univ, MeasurableSet.univ, output_measurable,
      Set.subset_univ _, Set.subset_univ _, Set.subset_univ _⟩
    energy := energy_fields
    normalizer := normalizer (by omega)
    normalized := hNorm
    locality := hLocal
    markCompact := fun j => by
      have : CompactSpace (rules j).Mark := (hMarks j).1
      exact isCompact_univ (X := (rules j).Mark)
    failBound := fun j r mark => ((hWeights j).2.1 r mark).trans hBC
    patch := fun j => by
      change (rules j).patch ⊆ ball (rules j).centre ⌈logarithmic C P b⌉₊
      rw [hCentre j]
      exact (hPatch j).trans (ball_sub _ hD)
    overlap := fun x => (hOverlap x).trans hBC
    labelsAt := fun x => (Nat.cast_le.mpr (labels_le hCentre x)).trans h3C
    moving := fun j => ⟨hNonempty j, hsize j⟩
    blockSize := fun x => by
      have h := block_size (t := t) (b := b) (E := E) (budget := budget) (cap := cap) x
      exact le_trans (by exact_mod_cast h) h1C
    fineCutoff := fun _ _ _ _ => rfl
    cutoffCount := fun j => (Nat.cast_le.mpr (cutoff_count j)).trans (hsize j)
    cutoffLocal := fun _ _ _ _ => rfl
    cutoff := fun z => ⟨measurable_const, cutoff_smooth z, fun _ => ⟨zero_le_one, le_rfl⟩⟩
    cutoffCentre := fun z => by
      rcases z with x | y
      · exact Finset.mem_singleton_self x
      · exact y.elim
    cutoffPatch := fun z j hz => by
      rcases z with x | y
      · change ({x} ∩ (rules j).moving).Nonempty at hz
        obtain ⟨w, hw⟩ := hz
        obtain ⟨he, hm⟩ := Finset.mem_inter.mp hw
        have hwx := Finset.mem_singleton.mp he
        subst w
        exact Finset.singleton_subset_iff.mpr ((hLocal j).1 hm)
      · exact y.elim
    outputCutoffs := fun _ _ _ => rfl
    passOutput := fun r _ hr => pass_output ht hg hpass r hr
    blockMap := hBlock
    jacobian := fun j mark => ⟨(hjac j mark).1, (hjac j mark).2.1, fun r =>
      ⟨((hjac j mark).2.2 r).1, ((hjac j mark).2.2 r).2.trans hBC⟩⟩
    jacLocal := hjacL
    descent := fun j mark r hr hc => by
      obtain ⟨h1, h2, h3⟩ := hDesc j r mark hr hc
      refine ⟨h1, h2, ?_⟩
      change d.energy ((rules j).map mark r) - d.energy r ≤ -c₀
      rw [energy_eq (zero_lt_one.trans_le hb).ne', energy_eq (zero_lt_one.trans_le hb).ne']
      exact h3
    compactPreimages := fun _ _ _ _ =>
      ⟨Set.univ, isCompact_univ, Set.Subset.rfl, fun _ _ _ _ => Set.mem_univ _⟩
    path := fun _ j mark r hr _ =>
      ⟨((hPaths j).1 mark r).1, ((hPaths j).1 mark r).2, fun s h0 h1 =>
        ⟨hE j mark s h0 h1 r, Set.mem_univ _, path_drop (hDrop j) hb hBC hr h0 h1⟩⟩
    pathLocal := fun _ j mark s h0 h1 r x hx z hz => by
      rcases z with y | y
      · obtain ⟨_, _, hfg, -⟩ := (hPaths j).2.1 mark s h0 h1
        have hy : y = x := Finset.mem_singleton.mp hz
        subst y
        exact (hfg r).2.2.1 x hx
      · exact y.elim
    pathSpeed := fun _ j mark r s u h0 h1 h2 h3 z =>
      ((hPaths j).2.2.2 mark r s u h0 h1 h2 h3 z).trans
        (mul_le_mul_of_nonneg_right hBC (abs_nonneg _))
    pathJacobian := fun hp j mark s h0 h1 => ⟨(hpjac hp j mark s h0 h1).1, fun r =>
      ⟨((hpjac hp j mark s h0 h1).2 r).1, ((hpjac hp j mark s h0 h1).2 r).2.trans hBC⟩⟩
    noiseMonotone := fun _ _ _ _ _ => ⟨fun y => y.elim, fun _ _ _ _ y => y.elim⟩
    runCount := fun r _ word hw => by
      obtain ⟨hr, hn, -⟩ := hCount r (Set.mem_univ _) word hw
      exact ⟨hr, fun x => (Nat.cast_le.mpr (hn x)).trans hNC⟩
    pathRunning := fun _ _ _ _ _ _ _ _ _ _ _ => Set.mem_univ _
    cap := hcap }

/-- The initial step data, with the shared rule area and smoothness statements as inputs. -/
theorem proof_of (hArea : HistoryRuleAreas.Stmt) (hSmooth : HistoryRuleSmooth.Stmt) :
    HistoryInitialData.Stmt := by
  classical
  intro n hn t ht B c₀ cpath k D N M hB hc₀ hcp
  let B' : ℝ := max B (((2 * k + 1) ^ 2 : ℕ) : ℝ)
  have hBB' : B ≤ B' := le_max_left _ _
  have hkB' : (((2 * k + 1) ^ 2 : ℕ) : ℝ) ≤ B' := le_max_right _ _
  have hB' : 1 ≤ B' := hB.trans hBB'
  obtain ⟨C₀, P, hC₀, hS⟩ := hSmooth n hn B' hB'
  let C := max C₀ (B' + 3 + D + N)
  have hC₀C : C₀ ≤ C := le_max_left _ _
  have hC : B' + 3 + D + N ≤ C := le_max_right _ _
  have hB'C : B' ≤ C := by linarith [Nat.cast_nonneg (α := ℝ) D, Nat.cast_nonneg (α := ℝ) N]
  have h3C : 3 ≤ C := by linarith [Nat.cast_nonneg (α := ℝ) D, Nat.cast_nonneg (α := ℝ) N]
  have hNC : (N : ℝ) ≤ C := by linarith [Nat.cast_nonneg (α := ℝ) D]
  have hDC : (D : ℝ) ≤ C := by linarith [Nat.cast_nonneg (α := ℝ) N]
  refine ⟨C, P, hC₀.trans hC₀C, ?_⟩
  intro b hb R hR _ hg rules hG _
  have hFamily := hG.1.2.1
  simp only [forall_and] at hFamily
  obtain ⟨hNorm, hLocal, -, -, hMaps, hWeights, -, -, hMoving, -, -, -, hPass⟩ := hFamily
  have hPaths (j : InitialLabel R) := (hG.2.1 j).2.1
  obtain ⟨E, hE⟩ := exists_pathEquivs (paths := true) (fun _ => hPaths)
  let cap : ℕ := ⌈C * Fintype.card (Site R R)⌉₊
  let attempts : ℝ := ∑ j, (1 + C * ∑ i ∈ neighbours rules j, ((rules i).moving.card : ℝ))
  let budget : ℕ := ⌈attempts⌉₊ + ∑ j, 2 * cap * (neighbours rules j).card
  let d := initialData t b rules E budget cap
  have hcap : C * Fintype.card (Site R R) ≤ cap ∧ attempts ≤ budget ∧
      ∀ j, 2 * cap * (neighbours rules j).card ≤ budget := by
    refine ⟨Nat.le_ceil _, (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right _ _)), ?_⟩
    intro j
    exact (Finset.single_le_sum (f := fun j => 2 * cap * (neighbours rules j).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (Nat.le_add_left _ _)
  have hD : D ≤ ⌈logarithmic C P b⌉₊ := by
    have hpow : 1 ≤ (1 + Real.log b) ^ P := one_le_pow₀ (by linarith [Real.log_nonneg hb])
    have hd : (D : ℝ) ≤ logarithmic C P b :=
      hDC.trans (le_mul_of_one_le_right (by linarith) hpow)
    exact Nat.cast_le.mp (hd.trans (Nat.le_ceil _))
  have hSmooth' : RuleSmooth d C₀ P := by
    refine hS R hR (Site R R) Empty (InitialLabel R) d hb (fun j => ?_) (fun x => ?_)
      cutoff_smooth (fun m I v r _ _ _ z => (cutoff_jet I v r z).trans hB')
      (fun m => ⟨1, zero_lt_one, fun I v r _ z => cutoff_jet (m := m) I v r z⟩)
    · refine ⟨hNorm j, hLocal j, smoothMaps_mono (hMaps j) (by linarith) hBB',
        weightBounds_mono (hWeights j) hb (by linarith) hBB', ?_⟩
      have hj := (Finset.card_le_card (hMoving j)).trans (ball_card_le _ k)
      exact (Nat.cast_le.mpr hj).trans hkB'
    · have hx : ((Finset.univ.filter fun z => d.blockOf z = x).card : ℝ) ≤ 1 := by
        exact_mod_cast (block_size (t := t) (b := b) (E := E) (budget := budget) (cap := cap) x)
      exact hx.trans hB'
  refine ⟨E, budget, cap, ?_, hSmooth'.mono hC₀C (by linarith) le_rfl hb, ?_⟩
  · exact properties hArea hn hR ht hg hb hB hc₀ hcp (hBB'.trans hB'C) h3C hNC
      (hkB'.trans hB'C) hD hG (hE rfl) hcap
  · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl,
      fun j r => hPass j r (Set.mem_univ _)⟩


end

end SigmaModel.HistoryInitialData
