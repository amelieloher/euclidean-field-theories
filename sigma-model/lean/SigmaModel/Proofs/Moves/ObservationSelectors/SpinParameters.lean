module

public import SigmaModel.Proofs.Moves.ObservationSelectors.TestAccuracy
public import SigmaModel.Statements.Moves.FlowTests

/-!
# Uniform parameters for the two spin tests
P2:L1586–1649, L1686–1738.

The cutoff, duration and curvature are fixed by the strict and weak flow tests.
The computation scale, retraction range and smoothing radius are chosen later.
-/

public section

open Set MeasureTheory SigmaModel.Compact SigmaModel.MovesMixture SigmaModel.MovesInitialSelectors

namespace SigmaModel.CompactObservationSelectors

noncomputable section

/-- Volume-independent constants of the ordinary and high spin flows. -/
structure SpinParameters where
  k : ℕ
  ordinaryRadius : ℕ
  squareSide : ℕ
  ordinaryTime : ℝ
  highTime : ℝ
  ordinaryCurvature : ℝ
  squareCurvature : ℝ
  minimumSquare : ℝ
  squareRatio : ℝ
  highScale : ℝ
  pathDrop : ℝ
  pathRise : ℝ
  directionMass : ℝ
  minStrength : ℝ

namespace SpinParameters

variable (P : SpinParameters)

structure Valid : Prop where
  ordinary_two : 2 ≤ P.ordinaryRadius
  square_one : 1 ≤ P.squareSide
  ordinary_le : P.ordinaryRadius ≤ P.k
  square_le : 2 * P.squareSide ≤ P.k
  ordinaryTime_pos : 0 < P.ordinaryTime
  highTime_pos : 0 < P.highTime
  ordinaryCurvature_pos : 0 < P.ordinaryCurvature
  squareCurvature_pos : 0 < P.squareCurvature
  minimumSquare_pos : 0 < P.minimumSquare
  squareRatio_pos : 0 < P.squareRatio
  scale_pos : 0 < P.highScale
  drop_pos : 0 < P.pathDrop
  rise_pos : 0 < P.pathRise
  mass_pos : 0 < P.directionMass
  strength_one : 1 ≤ P.minStrength

@[expose] def radius (high : Bool) : ℕ := if high then 2 * P.squareSide else P.ordinaryRadius

@[expose] def time (high : Bool) : ℝ := if high then P.highTime else P.ordinaryTime

@[expose] def scale (high : Bool) : ℝ := if high then P.highScale else 1

@[expose] def slopeFloor : ℝ := min P.ordinaryCurvature (P.squareCurvature * (P.minimumSquare / 2))

theorem slopeFloor_pos (h : P.Valid) : 0 < P.slopeFloor :=
  lt_min h.ordinaryCurvature_pos (mul_pos h.squareCurvature_pos (half_pos h.minimumSquare_pos))

theorem scale_pos (h : P.Valid) (high : Bool) : 0 < P.scale high := by
  cases high
  · exact one_pos
  · exact h.scale_pos

theorem radius_le (h : P.Valid) (high : Bool) : P.radius high ≤ P.k := by
  cases high
  · exact h.ordinary_le
  · exact h.square_le

variable {R n : ℕ}

@[expose] def cutoff (high : Bool) (y x : Site R R) : ℝ :=
  if high then massMoveCutoff y P.squareSide x else logMoveCutoff y P.ordinaryRadius x

theorem cutoff_bounds (high : Bool) (y x : Site R R) :
    0 ≤ P.cutoff high y x ∧ P.cutoff high y x ≤ 1 := by
  cases high
  · exact ⟨cutoff_nonneg y P.ordinaryRadius x, cutoff_le_one y P.ordinaryRadius x⟩
  · change 0 ≤ max 0 (min 1 _) ∧ max 0 (min 1 _) ≤ 1
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

variable [NeZero R]

theorem cutoff_eq_zero (h : P.Valid) (high : Bool) (y x : Site R R)
    (hx : x ∉ ball y (P.radius high)) : P.cutoff high y x = 0 := by
  have hlt : P.radius high < siteMaxDist x y := by
    rw [← siteMaxDist_comm']
    exact Nat.lt_of_not_ge fun he => hx ((CompactPass.mem_ball_iff _ _ _).mpr he)
  cases high
  · exact SigmaModel.MovesInitialSelectors.cutoff_eq_zero h.ordinary_two hlt.le
  · change max 0 (min 1 (2 - (siteMaxDist x y : ℝ) / P.squareSide)) = 0
    change 2 * P.squareSide < siteMaxDist x y at hlt
    have hp : (0 : ℝ) < P.squareSide := by exact_mod_cast h.square_one
    have he : (2 : ℝ) ≤ (siteMaxDist x y : ℝ) / P.squareSide := by
      rw [le_div_iff₀ hp]
      exact_mod_cast hlt.le
    exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The radius of the fine square read by one spin weight. -/
@[expose] def readSize (d : Tests) (r Dsw : ℕ) (high : Bool) : ℕ :=
  P.radius high + r + Dsw + d.rcut + 4 * P.squareSide + 2

/-- The same test parameters in any volume, given that volume's computed increment. -/
@[expose] def weightData (d : Tests) (b step : ℝ) (r Dsw : ℕ)
    (Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ)
    (high : Bool) (y : Site R R) : WeightData R n where
  tests := d
  centre := y
  cutoff := P.cutoff high y
  high := high
  radius := P.radius high
  side := P.squareSide
  margin := r
  switchRadius := Dsw
  time := P.time high
  step := step
  scale := P.scale high
  strength := b
  ordinaryCurvature := P.ordinaryCurvature
  squareCurvature := P.squareCurvature
  minimumSquare := P.minimumSquare
  squareRatio := P.squareRatio
  increment := Δ (ball y (P.radius high))

/-- The strict square-mass test supplying high flow directions. -/
@[expose] def StrictMass (d : Tests) (q : Config (Site R R) n) (y : Site R R) : Prop :=
  P.minimumSquare ≤ squarePower q y P.squareSide ∧ squarePower q y P.squareSide ≤ 10 * d.T ∧
    squarePower q y (4 * P.squareSide) ≤ P.squareRatio * squarePower q y P.squareSide

/-- The weak square-mass test used to apply the high flow estimates. -/
@[expose] def WeakMass (d : Tests) (q : Config (Site R R) n) (y : Site R R) : Prop :=
  P.minimumSquare / 2 ≤ squarePower q y P.squareSide ∧
    squarePower q y P.squareSide ≤ 12 * d.T ∧
    squarePower q y (4 * P.squareSide) ≤ 2 * P.squareRatio * squarePower q y P.squareSide

@[expose] def level (q : Config (Site R R) n) (high : Bool) (y : Site R R) : ℝ :=
  if high then P.squareCurvature * squarePower q y P.squareSide else P.ordinaryCurvature

theorem slopeFloor_le (hP : P.Valid) (d : Tests) (q : Config (Site R R) n) (high : Bool)
    (y : Site R R) (hm : high = true → P.WeakMass d q y) :
    P.slopeFloor ≤ P.level q high y := by
  cases high
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left (hm rfl).1 hP.squareCurvature_pos.le)

/-- The strict direction set with its two derivative inequalities. -/
@[expose] def strictDirections (d : Tests) (U : Config (Site R R) n → ℝ)
    (q : Config (Site R R) n) (high : Bool) (y : Site R R) : Set (Sph n) :=
  let H := fun v => P.scale high * spinEnergy d U v
  {z | flowFirst (P.cutoff high y) H q z ≤ 0 ∧
    flowSecond (P.cutoff high y) H q z ≤ -4 * P.level q high y}

structure TestsOn (d : Tests) (U : Config (Site R R) n → ℝ) (b : ℝ) : Prop where
  ordinary : ∀ q, Ecut d.rate q ≤ 6 * d.T → ∀ e : Bond R, d.δ ≤ chord q e →
    MeasurableSet (P.strictDirections d U q false e.1) ∧
      ENNReal.ofReal P.directionMass ≤ sphUnif n (P.strictDirections d U q false e.1)
  high : ∀ q, Ecut d.rate q ≤ 6 * d.T → ∀ x, 3 * d.T < weightedEnergy d.rate q x →
    ∃ y ∈ ball x P.k, P.StrictMass d q y ∧ MeasurableSet (P.strictDirections d U q true y) ∧
      ENNReal.ofReal P.directionMass ≤ sphUnif n (P.strictDirections d U q true y)
  weak : ∀ q ∈ chart (n := n) d.τ, ∀ (y : Site R R) (high : Bool),
    let S := ball y (P.radius high)
    let η := P.cutoff high y
    let H := fun v => P.scale high * spinEnergy d U v
    (∀ e : Bond R, e.1 ∈ S ∨ e.tip ∈ S → chord q e ≤ d.τ / 8) →
    (high = true → P.WeakMass d q y) →
    ∀ z : Sph n, flowFirst η H q z ≤ b ^ (-1 / 2 : ℝ) →
      flowSecond η H q z ≤ -2 * P.level q high y →
    ∀ Q : ℝ → Config (Site R R) n, IsProjectedPath η z q Q →
      (∀ t, 0 ≤ t → t ≤ 1 →
        spinEnergy d U (Q (P.time high * t)) - spinEnergy d U q ≤
          P.pathRise * b ^ (-1 / 2 : ℝ) * t - P.pathDrop * t ^ 2 ∧
        ∀ x, ‖(Q (P.time high * t) x : Amb n) - q x‖ ≤ d.τ / 64) ∧
      spinEnergy d U (Q (P.time high)) - spinEnergy d U q ≤ -P.pathDrop / 2 ∧
      PathRise d q (fun t => Q (P.time high * t)) ∧
      if high then decreasesCertificate d.rate (2 * P.radius high + 1) S q (Q (P.time high))
      else localPowerVariation q (Q (P.time high)) S ≤ d.T / 8

end SpinParameters

end
end SigmaModel.CompactObservationSelectors
