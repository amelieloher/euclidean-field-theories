module

public import SigmaModel.Proofs.Moves.ObservationSelectors.IncrementPerturbation
public import SigmaModel.Proofs.Compact.Laws.WeightSupport

/-!
# Local indicator tests for CompactObservationSelectors
P2:L1694–1700, L1724–1738, L1748–1753.

A spin candidate reads the chord guards and either the truncated-energy switch or the
square-mass test. The slope and curvature are computed from local energy increments.
-/

public section

open Set MeasureTheory SigmaModel.Compact

namespace SigmaModel.CompactObservationSelectors

noncomputable section

variable {R n : ℕ} [NeZero R]

/-- Data for the ordinary and high-flow weights. -/
structure WeightData (R n : ℕ) [NeZero R] where
  tests : Tests
  centre : Site R R
  cutoff : Site R R → ℝ
  high : Bool
  radius : ℕ
  side : ℕ
  margin : ℕ
  switchRadius : ℕ
  time : ℝ
  step : ℝ
  scale : ℝ
  strength : ℝ
  ordinaryCurvature : ℝ
  squareCurvature : ℝ
  minimumSquare : ℝ
  squareRatio : ℝ
  increment : Config (Site R R) n → Config (Site R R) n → ℝ

namespace WeightData

variable (P : WeightData R n) (hn : 3 ≤ n)

@[expose] def supportSites := ball P.centre P.radius

/-- The local increment can be spliced back into the chart across this buffer. -/
@[expose] def BufferGuard (q : Config (Site R R) n) : Prop :=
  let V := neighbourhood P.supportSites (P.margin + 1)
  ∀ e : Bond R, e.1 ∈ V → e.tip ∈ V → chord q e ≤ P.tests.τ / 20

@[expose] def energy (q : Config (Site R R) n) (z : Sph n) (t : ℝ) : ℝ :=
  P.scale * computedSpinIncrement P.tests P.supportSites P.margin P.increment
    q (fineFlow hn P.cutoff z t q)

@[expose] def curvature (q : Config (Site R R) n) : ℝ :=
  if P.high then P.squareCurvature * squarePower q P.centre P.side else P.ordinaryCurvature

/-- Tight margins in the raw indicator leave room for the smoothing of the test. -/
@[expose] def Accept (q : Config (Site R R) n) (z : Sph n) : Prop :=
  let d := P.tests
  let q' := fineFlow hn P.cutoff z P.time q
  let j := differenceTests P.step (P.energy hn q z)
  P.BufferGuard q ∧
  (∀ e : Incident P.supportSites, chord q e.val ≤ d.τ / 20 ∧ chord q' e.val ≤ 5 * d.τ / 64) ∧
  (if P.high then
    3 * P.minimumSquare / 4 ≤ squarePower q P.centre P.side ∧
      squarePower q P.centre P.side ≤ 11 * d.T ∧
      squarePower q P.centre (4 * P.side) ≤ (3 * P.squareRatio / 2) *
        squarePower q P.centre P.side
    else ∀ x, siteDist x P.centre ≤ P.switchRadius → d.Ezero q x ≤ 37 * d.T / 10) ∧
  j.1 ≤ (1 / 2 : ℝ) * P.strength ^ (-1 / 2 : ℝ) ∧ j.2 ≤ -(3 * P.curvature q)

/-- The literal square powers are continuous, including vanishing chords. -/
theorem continuous_squarePower (y : Site R R) (l : ℕ) :
    Continuous (fun q : Config (Site R R) n => squarePower q y l) := by
  classical
  unfold squarePower
  refine continuous_finsetSum _ fun e _ => ?_
  split_ifs
  · exact (Real.continuous_rpow_const (by norm_num [p])).comp (CompactLaws.continuous_chord e)
  · exact continuous_const

/-- Continuity of the truncated weighted energy used by the switch. -/
theorem continuous_Ezero (d : Tests) (x : Site R R) :
    Continuous (fun q : Config (Site R R) n => d.Ezero q x) := by
  classical
  unfold Tests.Ezero
  refine continuous_finsetSum _ fun e _ => ?_
  split_ifs
  · exact (continuous_const.mul ((Real.continuous_rpow_const (by norm_num [p])).comp
      (CompactLaws.continuous_chord e))).mul (continuous_const.sub
        (d.chordCut.smooth.continuous.comp (CompactLaws.continuous_chord e)))
  · exact continuous_const

private theorem continuous_penaltyIncrement (d : Tests) (A : Finset (Site R R)) :
    Continuous (fun q : Config (Site R R) n × Config (Site R R) n =>
      penaltyIncrement d A q.1 q.2) := by
  unfold penaltyIncrement
  refine continuous_const.mul (continuous_finsetSum _ fun e _ => ?_)
  have h := (CompactLaws.continuous_penalty d.penProfile d.δ).comp
    (CompactLaws.continuous_chord (n := n) e.val)
  exact (h.comp continuous_snd).sub (h.comp continuous_fst)

theorem isClosed_bufferGuard : IsClosed {q : Config (Site R R) n | P.BufferGuard q} := by
  classical
  let V := neighbourhood P.supportSites (P.margin + 1)
  have h : {q : Config (Site R R) n | P.BufferGuard q} =
      ⋂ e : Bond R, {q | e.1 ∈ V → e.tip ∈ V → chord q e ≤ P.tests.τ / 20} := by
    ext q
    simp only [BufferGuard, mem_ofPred_eq, mem_iInter, V]
  rw [h]
  refine isClosed_iInter fun e => ?_
  by_cases he : e.1 ∈ V ∧ e.tip ∈ V
  · simpa only [he.1, he.2, true_implies] using
      isClosed_le (CompactLaws.continuous_chord (n := n) e)
        (continuous_const (y := P.tests.τ / 20))
  · have : {q : Config (Site R R) n | e.1 ∈ V → e.tip ∈ V →
        chord q e ≤ P.tests.τ / 20} = Set.univ := by
      ext q
      exact ⟨fun _ => Set.mem_univ _, fun _ h₁ h₂ => (he ⟨h₁, h₂⟩).elim⟩
    rw [this]
    exact isClosed_univ

theorem incrementPairs_of_buffer (hτ : 0 < P.tests.τ)
    (hη : ∀ x, 0 ≤ P.cutoff x ∧ P.cutoff x ≤ 1)
    (hoff : ∀ x ∉ P.supportSites, P.cutoff x = 0) (t : ℝ) (ht : |t| ≤ P.tests.τ / 64)
    (q : Config (Site R R) n) (z : Sph n) (hq : P.BufferGuard q) :
    (q, fineFlow hn P.cutoff z t q) ∈ IncrementPairs P.tests.τ P.supportSites P.margin := by
  refine ⟨fun x hx => (fineFlow_fixed hn z t q (hoff x hx)).symm, fun e h₁ h₂ => ?_⟩
  have he := hq e (nbhd_mono (Nat.le_succ _) h₁) (nbhd_mono (Nat.le_succ _) h₂)
  refine ⟨he.trans_lt (by linarith), ?_⟩
  change chord (fineFlow hn P.cutoff z t q) e < P.tests.τ
  have h := abs_chord_sub_le (fineFlow hn P.cutoff z t q) q e
  linarith [(abs_le.mp h).2, fineFlow_displacement hn P.cutoff hη z q t e.1,
    fineFlow_displacement hn P.cutoff hη z q t e.tip]

/-- The extended increment agrees with its continuous chart formula on the buffered test. -/
theorem energy_continuousOn_buffer {C agr : ℝ} {s l : ℕ}
    {U : Config (Site R R) n → ℝ}
    {Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ}
    (hΔ : LocalIncrement P.tests.τ C agr s l P.margin U Δ)
    (hA : P.supportSites ⊆ ball P.centre l) (hinc : P.increment = Δ P.supportSites)
    (hτ : 0 < P.tests.τ) (hη : ∀ x, 0 ≤ P.cutoff x ∧ P.cutoff x ≤ 1)
    (hoff : ∀ x ∉ P.supportSites, P.cutoff x = 0) (t : ℝ) (ht : |t| ≤ P.tests.τ / 64) :
    ContinuousOn (fun p : Config (Site R R) n × Sph n => P.energy hn p.1 p.2 t)
      {p | P.BufferGuard p.1} := by
  classical
  let g (p : Config (Site R R) n × Sph n) := (p.1, fineFlow hn P.cutoff p.2 t p.1)
  have hgc : Continuous g := continuous_fst.prodMk
    (continuous_fineFlow hn P.cutoff continuous_const continuous_snd continuous_fst)
  have hgm : Set.MapsTo g {p | P.BufferGuard p.1}
      (IncrementPairs P.tests.τ P.supportSites P.margin) :=
    fun p hp => P.incrementPairs_of_buffer hn hτ hη hoff t ht p.1 p.2 hp
  have hi := (localIncrement_continuousOn hΔ hA).comp hgc.continuousOn hgm
  have hp := (continuous_penaltyIncrement (n := n) P.tests P.supportSites).comp hgc
  refine ((continuousOn_const (c := P.scale)).mul (hi.add hp.continuousOn)).congr ?_
  intro p hp
  unfold energy computedSpinIncrement guardedIncrement
  simp only [hinc, g, Function.comp_apply, Pi.mul_apply, Pi.add_apply] at *
  rw [ite_eq_left (hgm hp)]

theorem isClosed_accept_of_continuousOn
    (h : ∀ t ∈ ({-P.step, 0, P.step} : Finset ℝ),
      ContinuousOn (fun p : Config (Site R R) n × Sph n => P.energy hn p.1 p.2 t)
        {p | P.BufferGuard p.1}) :
    IsClosed {p : Config (Site R R) n × Sph n | P.Accept hn p.1 p.2} := by
  classical
  let X := Config (Site R R) n × Sph n
  let d := P.tests
  let B : Set X := {p | P.BufferGuard p.1}
  have hB : IsClosed B := P.isClosed_bufferGuard.preimage continuous_fst
  have hFlow : Continuous (fun p : X => fineFlow hn P.cutoff p.2 P.time p.1) :=
    continuous_fineFlow hn P.cutoff continuous_const continuous_snd continuous_fst
  have hmargin : IsClosed {p : X | ∀ e : Incident P.supportSites,
      chord p.1 e.val ≤ d.τ / 20 ∧
      chord (fineFlow hn P.cutoff p.2 P.time p.1) e.val ≤ 5 * d.τ / 64} := by
    rw [show {p : X | ∀ e : Incident P.supportSites, chord p.1 e.val ≤ d.τ / 20 ∧
        chord (fineFlow hn P.cutoff p.2 P.time p.1) e.val ≤ 5 * d.τ / 64} =
        ⋂ e : Incident P.supportSites,
          ({p : X | chord p.1 e.val ≤ d.τ / 20} ∩
            {p : X | chord (fineFlow hn P.cutoff p.2 P.time p.1) e.val ≤ 5 * d.τ / 64})
        from by ext; simp]
    exact isClosed_iInter fun e =>
      (isClosed_le ((CompactLaws.continuous_chord e.val).comp continuous_fst)
        continuous_const).inter
        (isClosed_le ((CompactLaws.continuous_chord e.val).comp hFlow) continuous_const)
  have hswitch : IsClosed {p : X |
      if P.high then 3 * P.minimumSquare / 4 ≤ squarePower p.1 P.centre P.side ∧
        squarePower p.1 P.centre P.side ≤ 11 * d.T ∧
        squarePower p.1 P.centre (4 * P.side) ≤ (3 * P.squareRatio / 2) *
          squarePower p.1 P.centre P.side
      else ∀ x, siteDist x P.centre ≤ P.switchRadius → d.Ezero p.1 x ≤ 37 * d.T / 10} := by
    split_ifs
    · have hA := (continuous_squarePower P.centre P.side).comp (continuous_fst : Continuous
        (Prod.fst : X → Config (Site R R) n))
      have hB := (continuous_squarePower P.centre (4 * P.side)).comp (continuous_fst : Continuous
        (Prod.fst : X → Config (Site R R) n))
      exact (isClosed_le continuous_const hA).inter
        ((isClosed_le hA continuous_const).inter (isClosed_le hB (continuous_const.mul hA)))
    · rw [show {p : X | ∀ x, siteDist x P.centre ≤ P.switchRadius → d.Ezero p.1 x ≤ 37 * d.T / 10} =
        ⋂ x : Site R R, {p | siteDist x P.centre ≤ P.switchRadius →
          d.Ezero p.1 x ≤ 37 * d.T / 10} from by ext; simp]
      refine isClosed_iInter fun x => ?_
      by_cases hx : siteDist x P.centre ≤ P.switchRadius
      · simpa only [hx, true_implies, Function.comp_apply] using
          isClosed_le ((continuous_Ezero (n := n) d x).comp (continuous_fst :
            Continuous (Prod.fst : X → Config (Site R R) n)))
            (continuous_const (y := 37 * d.T / 10))
      · simp [hx]
  have hp := h P.step (by simp)
  have hm := h (-P.step) (by simp)
  have h0 := h 0 (by simp)
  have hslope : IsClosed {p : X | p ∈ B ∧
      (differenceTests P.step (P.energy hn p.1 p.2)).1 ≤
        (1 / 2 : ℝ) * P.strength ^ (-1 / 2 : ℝ)} := by
    unfold differenceTests
    exact hB.isClosed_le ((hp.sub hm).div_const _) continuousOn_const
  have hc : Continuous (fun p : X => P.curvature p.1) := by
    unfold curvature
    split_ifs
    · exact continuous_const.mul ((continuous_squarePower P.centre P.side).comp continuous_fst)
    · exact continuous_const
  have hcurv : IsClosed {p : X | p ∈ B ∧
      (differenceTests P.step (P.energy hn p.1 p.2)).2 ≤ -(3 * P.curvature p.1)} := by
    unfold differenceTests
    exact hB.isClosed_le (((hp.add hm).sub (continuousOn_const.mul h0)).div_const _)
      (continuous_const.mul hc).neg.continuousOn
  convert (hmargin.inter hswitch).inter (hslope.inter hcurv) using 1
  ext p
  unfold Accept
  simp only [mem_inter_iff, mem_ofPred_eq, B, d]
  constructor
  · rintro ⟨hg, hm, hs, h₁, h₂⟩
    exact ⟨⟨hm, hs⟩, ⟨hg, h₁⟩, ⟨hg, h₂⟩⟩
  · rintro ⟨⟨hm, hs⟩, ⟨hg, h₁⟩, ⟨_, h₂⟩⟩
    exact ⟨hg, hm, hs, h₁, h₂⟩

end WeightData

end
end SigmaModel.CompactObservationSelectors
