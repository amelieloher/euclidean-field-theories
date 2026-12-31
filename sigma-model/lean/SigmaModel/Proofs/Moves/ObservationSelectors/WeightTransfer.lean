module

public import SigmaModel.Proofs.Moves.ObservationSelectors.WindowGuards
public import SigmaModel.Proofs.Moves.ObservationSelectors.SmoothedWeight

/-!
# Exact transport of the smoothed spin weights
P2:L1726–1738, L1769.

The capped average commutes with the read-coordinate equivalence. Equality
of the three computed increments suffices to transport the numerical tests.
-/

public section

open Set MeasureTheory SigmaModel.Compact

namespace SigmaModel.CompactObservationSelectors.SpinParameters

noncomputable section

variable {R R' n : ℕ} [NeZero R] [NeZero R']
variable {P : SpinParameters} {d : Tests} {b step : ℝ} {r Dsw : ℕ} {high : Bool}
variable {y : Site R R} {y' : Site R' R'} {hn : 3 ≤ n}
variable {Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ}
variable {Δ' : Finset (Site R' R') → Config (Site R' R') n → Config (Site R' R') n → ℝ}

local notation "W" => P.weightData d b step r Dsw Δ high y
local notation "V" => P.weightData d b step r Dsw Δ' high y'
local notation "S" => ball y (P.readSize d r Dsw high)
local notation "S'" => ball y' (P.readSize d r Dsw high)

variable (T : WindowIso y y' (P.readSize d r Dsw high))

/-- The energy comparison on a matched retraction window. -/
@[expose] def ComputedAgree (T : WindowIso y y' (P.readSize d r Dsw high)) : Prop :=
  ∀ (q : Config (Site R R) n) (q' : Config (Site R' R') n),
    (∀ x : S, q x.val = q' (T.site x).val) → (W).BufferGuard q → (V).BufferGuard q' →
    ∀ (z : Sph n) (t : ℝ), t = -step ∨ t = 0 ∨ t = step →
      (W).energy hn q z t = (V).energy hn q' z t

theorem cutoff_on_window (x : S) : (W).cutoff x.val = (V).cutoff (T.site x).val := by
  cases high
  · change logMoveCutoff _ _ _ = logMoveCutoff _ _ _
    rw [logMoveCutoff, logMoveCutoff, T.maxDist]
  · change massMoveCutoff _ _ _ = massMoveCutoff _ _ _
    rw [massMoveCutoff, massMoveCutoff, T.maxDist]

theorem fineFlow_on_window {q : Config (Site R R) n} {q' : Config (Site R' R') n}
    (hq : ∀ x : S, q x.val = q' (T.site x).val) (z : Sph n) (t : ℝ) (x : S) :
    fineFlow hn (W).cutoff z t q x.val = fineFlow hn (V).cutoff z t q' (T.site x).val := by
  rw [fineFlow_apply, fineFlow_apply, cutoff_on_window T x, hq x]

theorem accept_on_window (hR : 3 ≤ R) (hR' : 3 ≤ R')
    (hΔ : ComputedAgree (b := b) (step := step) (Δ := Δ) (Δ' := Δ') (hn := hn) T)
    {q : Config (Site R R) n} {q' : Config (Site R' R') n}
    (hq : ∀ x : S, q x.val = q' (T.site x).val) (z : Sph n) :
    (W).Accept hn q z ↔ (V).Accept hn q' z := by
  obtain ⟨E, hE⟩ := exists_innerBond_equiv hR hR' T.site fun a b => by rw [T.dist]
  have hguard := bufferGuard_match (b := b) (step := step) (Δ := Δ) (Δ' := Δ') T E hE hq
  by_cases h : (W).BufferGuard q
  · have h' := hguard.mp h
    have hstep : differenceTests step ((W).energy hn q z) =
        differenceTests step ((V).energy hn q' z) := by
      unfold differenceTests
      rw [hΔ q q' hq h h' z step (Or.inr (Or.inr rfl)),
        hΔ q q' hq h h' z (-step) (Or.inl rfl), hΔ q q' hq h h' z 0 (Or.inr (Or.inl rfl))]
    have hm := endpointGuard_match (b := b) (step := step) (Δ := Δ) (Δ' := Δ')
      T E hE hq hn (z := z)
    have hpow := power_match T E hE hq (s := P.squareSide) (by omega)
    have hp4 := power_match T E hE hq (s := 4 * P.squareSide) le_rfl
    have hlevel : (W).curvature q = (V).curvature q' := by
      change P.level q high y = P.level q' high y'
      rw [SpinParameters.level, SpinParameters.level, hpow]
    unfold WeightData.Accept
    change (_ ∧ _ ∧ (if high then _ else _) ∧
      (differenceTests step ((W).energy hn q z)).1 ≤ 1 / 2 * b ^ (-1 / 2 : ℝ) ∧
      (differenceTests step ((W).energy hn q z)).2 ≤ -(3 * (W).curvature q)) ↔
      (_ ∧ _ ∧ (if high then _ else _) ∧
      (differenceTests step ((V).energy hn q' z)).1 ≤ 1 / 2 * b ^ (-1 / 2 : ℝ) ∧
      (differenceTests step ((V).energy hn q' z)).2 ≤ -(3 * (V).curvature q'))
    rw [hstep, hlevel]
    refine and_congr hguard (and_congr hm (and_congr ?_ Iff.rfl))
    cases high
    · exact switch_match T E hE hq (37 * d.T / 10)
    · change (3 * P.minimumSquare / 4 ≤ squarePower q y P.squareSide ∧
        squarePower q y P.squareSide ≤ 11 * d.T ∧
        squarePower q y (4 * P.squareSide) ≤ 3 * P.squareRatio / 2 *
          squarePower q y P.squareSide) ↔ _
      rw [hpow, hp4]
      rfl
  · exact ⟨fun ha => (h ha.1).elim, fun ha => (h (hguard.mpr ha.1)).elim⟩

theorem weight_on_window (hR : 3 ≤ R) (hR' : 3 ≤ R')
    (hΔ : ComputedAgree (b := b) (step := step) (Δ := Δ) (Δ' := Δ') (hn := hn) T)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (o : Sph n)
    (hc : IsClosed ((W).rawSet hn o))
    {q : Config (Site R R) n} {q' : Config (Site R' R') n}
    (hq : ∀ x : S, q x.val = q' (T.site x).val) (z : Sph n) :
    (W).weight hn ε o q z = (V).weight hn ε o q' z := by
  let F (v : Config S n) := ((W).rawSet hn o).indicator (fun _ => (1 : ℝ)) (v, z)
  let F' (v : Config S' n) := ((V).rawSet hn o).indicator (fun _ => (1 : ℝ)) (v, z)
  have hF : Measurable F :=
    (measurable_const.indicator hc.measurableSet).comp (measurable_id.prodMk measurable_const)
  change Bg.zonalAverage ε F (q ∘ Subtype.val) = Bg.zonalAverage ε F' (q' ∘ Subtype.val)
  refine zonalAverage_on_patch (Function.Embedding.refl S) T.site.toEmbedding hε hε'
    hF.stronglyMeasurable (fun _ => rfl) ?_ hq
  intro v
  have hr (x : S) :
      (W).extendRead o (v ∘ T.site.toEmbedding) x.val = (V).extendRead o v (T.site x).val := by
    have hu : (W).extendRead o (v ∘ T.site.toEmbedding) x.val = v (T.site x) :=
      (W).extendRead_inside o _ x
    exact hu.trans ((V).extendRead_inside o v (T.site x)).symm
  have h := accept_on_window T hR hR' hΔ hr z
  change (v ∘ T.site.toEmbedding, z) ∈ (W).rawSet hn o ↔ (v, z) ∈ (V).rawSet hn o at h
  by_cases hv : (v, z) ∈ (V).rawSet hn o
  · have a : F' v = 1 := indicator_of_mem hv _
    have b : F (v ∘ T.site.toEmbedding) = 1 := indicator_of_mem (h.mpr hv) _
    exact a.trans b.symm
  · have a : F' v = 0 := indicator_of_notMem hv _
    have b : F (v ∘ T.site.toEmbedding) = 0 := indicator_of_notMem (h.not.mpr hv) _
    exact a.trans b.symm

end
end SigmaModel.CompactObservationSelectors.SpinParameters


