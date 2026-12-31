module

public import SigmaModel.Proofs.Step.Taylor.EnergyPair
public import SigmaModel.Proofs.Step.Taylor.EnergyClip
public import SigmaModel.Proofs.Step.Taylor.ReadEdges
public import SigmaModel.Proofs.Step.Taylor.PolyGather

/-! Finite clipped energy sums and their gathered restriction (ModelTaylor, L2081–L2086). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical ChangeBoundsProof

/-- The tangent field in one square image of the clipped ball. -/
@[expose] noncomputable def tangentTurn {n : ℕ} (X : StepData) (Y : Lattice)
    (γ : Bool × Bool × Bool) (V : Config Lattice n) (x : Lattice) : Amb n :=
  tang (V Y : Amb n) (clipped X Y V (Y + symMap γ (x - Y)) : Amb n)

/-- The quadratic longitudinal approximation in the same frame. -/
@[expose] noncomputable def normalTurn {n : ℕ} (X : StepData) (Y : Lattice)
    (γ : Bool × Bool × Bool) (V : Config Lattice n) (x : Lattice) : ℝ :=
  -‖tangentTurn X Y γ V x‖ ^ 2 / 2

private theorem read_diff_zero {n : ℕ} (X : StepData) (Y : Lattice) (V : Config Lattice n)
    {γ : Bool × Bool × Bool} (hγ : γ ∈ X.sym) {f : EdgeOf Lattice}
    (hf : f ∉ readEdges X Y) (_R : Restoration ℝ n) :
    Periods.plane.diff (Restoration.turned γ Y (clipped X Y V)) f = 0 := by
  obtain ⟨h₁, h₂⟩ := outside_readEdges X Y V hγ hf
  change ((clipped X Y V (Y + symMap γ (f.1 + unitStep f.2 - Y)) : Amb n) -
    clipped X Y V (Y + symMap γ (f.1 - Y))) = 0
  rw [h₁, h₂, sub_self]

theorem tangentTurn_diff_zero {n : ℕ} (X : StepData) (Y : Lattice) (V : Config Lattice n)
    {γ : Bool × Bool × Bool} (hγ : γ ∈ X.sym) {f : EdgeOf Lattice}
    (hf : f ∉ readEdges X Y) : edgeDifference (tangentTurn X Y γ V) f = 0 := by
  obtain ⟨h₁, h₂⟩ := outside_readEdges X Y V hγ hf
  simp only [edgeDifference, tangentTurn, h₁, h₂, sub_self]

theorem normalTurn_diff_zero {n : ℕ} (X : StepData) (Y : Lattice) (V : Config Lattice n)
    {γ : Bool × Bool × Bool} (hγ : γ ∈ X.sym) {f : EdgeOf Lattice}
    (hf : f ∉ readEdges X Y) : edgeDifference (normalTurn X Y γ V) f = 0 := by
  obtain ⟨h₁, h₂⟩ := outside_readEdges X Y V hγ hf
  simp only [edgeDifference, normalTurn, tangentTurn, h₁, h₂, sub_self]

/-- Every clipped energy atom outside the finite read set vanishes. -/
theorem clipped_squareAvg_zero {n : ℕ} (R : Restoration ℝ n) (X : StepData)
    (hs : R.sym = X.sym) (Y : Lattice) (V : Config Lattice n)
    (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice)
    (hl : l ∉ R.star Y ×ˢ (readEdges X Y ×ˢ readEdges X Y)) :
    R.squareAvg Y l.1 l.2.1 l.2.2 (clipped X Y V) = 0 := by
  simp only [Restoration.squareAvg, squarePart_eq_pair]
  have hh (γ : Bool × Bool × Bool) (hγ : γ ∈ R.sym) :
      energyPairCoeff R Y l.1 l.2.1 l.2.2 *
        inner ℝ (Periods.plane.diff (Restoration.turned γ Y (clipped X Y V)) l.2.1)
          (Periods.plane.diff (Restoration.turned γ Y (clipped X Y V)) l.2.2) = 0 := by
    simp only [Finset.mem_product, not_and_or] at hl
    rcases hl with h | h | h
    · simp [energyPairCoeff, coarseEndWeight_zero R Y h]
    · rw [read_diff_zero X Y V (hs ▸ hγ) h R, inner_zero_left, mul_zero]
    · rw [read_diff_zero X Y V (hs ▸ hγ) h R, inner_zero_right, mul_zero]
  rw [Finset.sum_eq_zero hh, zero_div]

private theorem gather_energy_clip {n : ℕ} (R : Restoration ℝ n) (X : StepData)
    (hM : R.M = X.M') (Y : Lattice) (V : Config Lattice n) :
    R.energyRaw.gather Periods.plane R.M Y (Periods.plane.ball R.M Y)
      (Periods.plane.bondsIn (Periods.plane.ball R.M Y)) V =
    R.energyRaw.gather Periods.plane R.M Y (Periods.plane.ball R.M Y)
      (Periods.plane.bondsIn (Periods.plane.ball R.M Y)) (clipped X Y V) := by
  rw [gather_ball, gather_ball]
  apply Finset.sum_congr rfl
  intro P _
  apply Finset.sum_congr rfl
  intro E hE
  change (∑' l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice,
    if Periods.plane.sites E = P ∧ R.squareGraph Y l.2.1 l.2.2 = E then
      R.squareAvg Y l.1 l.2.1 l.2.2 V else 0) =
    ∑' l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice,
      if Periods.plane.sites E = P ∧ R.squareGraph Y l.2.1 l.2.2 = E then
        R.squareAvg Y l.1 l.2.1 l.2.2 (clipped X Y V) else 0
  apply tsum_congr
  intro l
  by_cases h : Periods.plane.sites E = P ∧ R.squareGraph Y l.2.1 l.2.2 = E
  · have hg : R.squareGraph Y l.2.1 l.2.2 ⊆
        Periods.plane.bondsIn (Periods.plane.ball X.M' Y) := by
      rw [h.2, ← hM]
      exact Finset.mem_powerset.mp hE
    simp only [h]
    exact squareAvg_clip_eq R X Y l.1 l.2.1 l.2.2 V hg
  · simp only [h, ite_false]

/-- Gathering the energy keeps just the atoms with graphs in the ball, evaluated on the
clipped field. The resulting sum is over a finite index set. -/
theorem gathered_energy_finite {n : ℕ} (R : Restoration ℝ n) (X : StepData)
    (hs : R.sym = X.sym) (hM : R.M = X.M') (Y : Lattice) (V : Config Lattice n) :
    R.energyRaw.gather Periods.plane R.M Y (Periods.plane.ball R.M Y)
      (Periods.plane.bondsIn (Periods.plane.ball R.M Y)) V =
    ∑ l ∈ R.star Y ×ˢ (readEdges X Y ×ˢ readEdges X Y),
      if R.squareGraph Y l.2.1 l.2.2 ⊆ Periods.plane.bondsIn (Periods.plane.ball R.M Y)
        then R.squareAvg Y l.1 l.2.1 l.2.2 (clipped X Y V) else 0 := by
  let P := Periods.plane.ball R.M Y
  let E := Periods.plane.bondsIn P
  let L := EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice
  let graph (l : L) := R.squareGraph Y l.2.1 l.2.2
  let f (l : L) := R.squareAvg Y l.1 l.2.1 l.2.2 (clipped X Y V)
  let F := R.star Y ×ˢ (readEdges X Y ×ˢ readEdges X Y)
  have hf : Summable fun l => |f l| := summable_of_ne_finset_zero (s := F) fun l hl => by
    simp [f, clipped_squareAvg_zero R X hs Y V l hl]
  have hsite (l : L) (hl : graph l ∈ E.powerset) :
      Periods.plane.sites (graph l) ∈ P.powerset :=
    Finset.mem_powerset.mpr (sites_subset_of_bondsIn Periods.plane (Finset.mem_powerset.mp hl))
  rw [gather_energy_clip R X hM Y V, gather_ball]
  change (∑ Q ∈ P.powerset, ∑ Z ∈ E.powerset, ∑' l : L,
      if Periods.plane.sites Z = Q ∧ graph l = Z then f l else 0) = _
  have he := sum_graph_fibers P.powerset E.powerset Periods.plane.sites graph f hf hsite
  calc
    _ = ∑' l : L, if graph l ∈ E.powerset then f l else 0 := by
      convert he using 1
      · apply Finset.sum_congr rfl
        intro Q _
        apply Finset.sum_congr rfl
        intro Z _
        apply tsum_congr
        intro l
        by_cases h : Periods.plane.sites Z = Q ∧ graph l = Z <;> simp [h]
      · apply tsum_congr
        intro l
        by_cases h : graph l ∈ E.powerset <;> simp [h]
    _ = _ := by
      rw [tsum_eq_sum (s := F)]
      · apply Finset.sum_congr rfl
        intro l _
        simp only [Finset.mem_powerset, graph, f, E, P]
      · intro l hl
        simp [f, clipped_squareAvg_zero R X hs Y V l hl]

end SigmaModel.ModelTaylorAux



