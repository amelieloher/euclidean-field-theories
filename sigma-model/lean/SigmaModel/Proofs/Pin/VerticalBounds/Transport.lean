module

public import SigmaModel.Proofs.Pin.VerticalBounds.Geometry
public import SigmaModel.Proofs.Pin.VerticalBounds.Rotation
public import SigmaModel.Proofs.Pin.VerticalBounds.Matrices

/-! Pointwise transport on the full spin space and on the cutoff, L4610–L4635. -/

@[expose] public section

open scoped Matrix
namespace SigmaModel.PinVerticalProof

open Bg LiftEdge Tools CostFixedRotation FormCalc

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}

/-- Scale data shared by the three estimates. -/
structure TransportGeometry (D : LiftStepData n L) (X : TorusChain) (i : ℕ) (K a : ℝ) where
  patch : Patch D X i
  side : (L : ℝ) ≤ patch.s ^ 6
  multiplier : 9 ≤ K
  rate : 0 < a
  cap : 3 * K * spinNoise D.strength * patch.s ^ 7 ≤ 1/4

variable {K a : ℝ} (M : TransportGeometry D X i K a)

abbrev g (_M : TransportGeometry D X i K a) := spinNoise D.strength
abbrev r (x : X.Grp i) (Y : X.Grp (i + 1)) := radius M.patch x Y
abbrev P := prediction M.patch

def Z (x : X.Grp i) (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :=
  min M.patch.s (X.liftChordWeight D.grid D.strength D.nextStrength a i x q V)

def pathWeight (x : X.Grp i) (Y : X.Grp (i + 1)) :=
  (1 + r M x Y) * Real.exp (a * L * (3 + r M x Y))

def delta (x : X.Grp i) (Y : X.Grp (i + 1)) :=
  min (1 / 4) (K * g M * M.patch.s * (1 + r M x Y))

def rotation (x : X.Grp i) (Y : X.Grp (i + 1))
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :=
  pinRotation (delta M x Y) (V Y) (q x)

def rotatedVector (x : X.Grp i) (Y : X.Grp (i + 1)) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) (h : LiftLabel (X.Grp (i + 1)) n → ℝ) :=
  planeVector (spinMatrix (rotation M x Y q V) * spinMatrix (liftGenerator h Y) *
    (spinMatrix (rotation M x Y q V))ᵀ)

omit [NeZero L] in
theorem noise_pos : 0 < g M := by
  change 0 < (Real.sqrt D.strength)⁻¹
  exact inv_pos.mpr (Real.sqrt_pos.mpr M.patch.strength_pos)

omit [NeZero L] in
theorem delta_pos (x : X.Grp i) (Y : X.Grp (i + 1)) : 0 < delta M x Y := by
  have hk : 0 < K := by linarith [M.multiplier]
  have hs : 0 < M.patch.s := by linarith [M.patch.log]
  have hr : 0 ≤ r M x Y := Tools.dist_nonneg _ _ _
  exact lt_min (by norm_num) (by unfold g; positivity [noise_pos M])

omit [NeZero L] in
theorem Z_one (x : X.Grp i) (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :
    1 ≤ Z M x q V := clipped_weight_one M.patch a q V x

omit [NeZero L] in
theorem pathWeight_one (x : X.Grp i) (Y : X.Grp (i + 1)) : 1 ≤ pathWeight M x Y := by
  have hr : 0 ≤ r M x Y := Tools.dist_nonneg _ _ _
  have h : 1 ≤ Real.exp (a * L * (3 + r M x Y)) := Real.one_le_exp (by positivity [M.rate])
  calc
    _ ≤ 1 + r M x Y := by linarith
    _ ≤ _ := le_mul_of_one_le_right (by positivity) h

theorem support_delta (x : X.Grp i) (Y : X.Grp (i + 1)) (h : P M x Y ≠ 0) :
    delta M x Y = K * g M * M.patch.s * (1 + r M x Y) := by
  have hb := LiftChordProof.parentDist_lower X M.patch.lawful i M.patch.period.1 x Y
  rw [M.patch.side_eq] at hb
  have hdist := prediction_support M.patch M.side x Y h
  have hr : r M x Y ≤ M.patch.s ^ 6 + 1 := by
    change r M x Y * L ≤ _ at hb
    have hL := M.patch.side
    by_contra! hh
    have hpos : 0 < r M x Y - 1 := by linarith [show 0 ≤ M.patch.s ^ 6 by positivity]
    nlinarith only [hb, hdist, hh, mul_le_mul_of_nonneg_right hL hpos.le]
  have hs : 1 ≤ M.patch.s := by linarith [M.patch.log]
  have hp : 1 ≤ M.patch.s ^ 6 := one_le_pow₀ hs
  have hkg : 0 ≤ K * g M * M.patch.s := by positivity [noise_pos M, M.multiplier]
  unfold delta
  apply min_eq_right
  calc
    _ ≤ K * g M * M.patch.s * (3 * M.patch.s ^ 6) :=
      mul_le_mul_of_nonneg_left (by linarith) hkg
    _ = 3 * K * g M * M.patch.s ^ 7 := by ring
    _ ≤ _ := M.cap

omit [NeZero L] in
private theorem scaled_to_chord (d H : ℝ) (h : Real.sqrt D.strength * d ≤ H)
    (M : TransportGeometry D X i K a) : d ≤ g M * H := by
  have hs := Real.sqrt_pos.mpr M.patch.strength_pos
  change d ≤ (Real.sqrt D.strength)⁻¹ * H
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hs).2 (by simpa [mul_comm] using h)

theorem unclipped_chord (x : X.Grp i) (Y : X.Grp (i + 1)) (hP : P M x Y ≠ 0)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hχ : D.pinCutoff X i x x (M.patch.s ^ 26) (M.patch.s / 3)
      (M.patch.s / 2) q V ≠ 0) :
    dist (V Y) (q x) ≤ delta M x Y ∧
    dist (V Y) (q x) ≤ 9 * g M * Z M x q V * pathWeight M x Y := by
  have hraw := scaled_to_chord _ _ (raw_chord_bound M.patch M.side a M.rate.le x Y hP q V) M
  have hcap := scaled_to_chord _ _ (cutoff_path_bound M.patch M.side x Y hP q V hχ) M
  have hdist : dist (V Y) (q x) = ‖(q x : Amb n) - V Y‖ := by
    rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
  rw [hdist, support_delta M x Y hP]
  have hr : 0 ≤ r M x Y := Tools.dist_nonneg _ _ _
  have hs : 0 ≤ M.patch.s := by linarith [M.patch.log]
  have hg := (noise_pos M).le
  have hE : 1 ≤ Real.exp (a * L * (3 + r M x Y)) := Real.one_le_exp (by positivity [M.rate])
  constructor
  · refine hcap.trans ?_
    calc
      _ = (9 / 2) * (g M * M.patch.s * (1 + r M x Y)) := by ring
      _ ≤ K * (g M * M.patch.s * (1 + r M x Y)) :=
        mul_le_mul_of_nonneg_right (by linarith [M.multiplier]) (by positivity)
      _ = _ := by ring
  · unfold Z
    have hW : 0 ≤ pathWeight M x Y := zero_le_one.trans (pathWeight_one M x Y)
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 9 * g M), min_mul_of_nonneg _ _ hW]
    apply le_min
    · refine hcap.trans ?_
      unfold pathWeight
      calc
        _ = 9 * g M * (M.patch.s * (1 + r M x Y) / 2) := by ring
        _ ≤ 9 * g M * (M.patch.s * (1 + r M x Y) * Real.exp (a * L * (3 + r M x Y))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (div_le_self (by positivity) (by norm_num)).trans
            (le_mul_of_one_le_right (by positivity) hE)
        _ = _ := by ring
    · unfold pathWeight
      exact hraw.trans_eq (by ring)

theorem rotation_displacement (x : X.Grp i) (Y : X.Grp (i + 1)) (hP : P M x Y ≠ 0)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :
    ‖rotation M x Y q V - ContinuousLinearMap.id ℝ (Amb n)‖ ≤
      4 * K * g M * Z M x q V * pathWeight M x Y := by
  have hrot := (pinRotation_bounds (delta_pos M x Y) (min_le_left _ _) (V Y) (q x)).2.1
  refine hrot.trans ?_
  let W := X.liftChordWeight D.grid D.strength D.nextStrength a i x q V
  have hr : 0 ≤ r M x Y := Tools.dist_nonneg _ _ _
  have hs : 0 ≤ M.patch.s := by linarith [M.patch.log]
  have hk : 0 ≤ K := by linarith [M.multiplier]
  have hg := (noise_pos M).le
  have hE : 1 ≤ Real.exp (a * L * (3 + r M x Y)) := Real.one_le_exp (by positivity [M.rate])
  have hW : 0 ≤ W := (zero_le_one.trans (Z_one M x q V)).trans (min_le_right _ _)
  unfold Z
  change 4 * min (delta M x Y) (dist (V Y) (q x)) ≤
    4 * K * g M * min M.patch.s W * pathWeight M x Y
  have hw : 0 ≤ pathWeight M x Y := zero_le_one.trans (pathWeight_one M x Y)
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 4 * K * g M), min_mul_of_nonneg _ _ hw]
  apply le_min
  · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans ?_
    rw [support_delta M x Y hP]
    unfold pathWeight
    calc
      _ = (4 * K * g M) * (M.patch.s * (1 + r M x Y)) := by ring
      _ ≤ (4 * K * g M) * (M.patch.s * (1 + r M x Y) *
          Real.exp (a * L * (3 + r M x Y))) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hE) (by positivity)
      _ = _ := by ring
  · have hraw := scaled_to_chord _ _ (raw_chord_bound M.patch M.side a M.rate.le x Y hP q V) M
    have hdist : dist (V Y) (q x) = ‖(q x : Amb n) - V Y‖ := by
      rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans ?_
    rw [hdist]
    refine (mul_le_mul_of_nonneg_left hraw (by norm_num)).trans ?_
    unfold pathWeight
    calc
      _ = (4 * 9) * (g M * W * ((1 + r M x Y) * Real.exp (a * L * (3 + r M x Y)))) := by ring
      _ ≤ (4 * K) * (g M * W * ((1 + r M x Y) * Real.exp (a * L * (3 + r M x Y)))) :=
        mul_le_mul_of_nonneg_right (by linarith [M.multiplier]) (by positivity)
      _ = _ := by ring

omit [NeZero L] in
theorem rotated_norm (x : X.Grp i) (Y : X.Grp (i + 1))
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (h : LiftLabel (X.Grp (i + 1)) n → ℝ) :
    ‖rotatedVector M x Y q V h‖ = ‖liftAtSite h Y‖ := by
  rw [rotatedVector, rotation, conjugate_plane_norm _ (pinRotation_bounds (delta_pos M x Y)
    (min_le_left _ _) (V Y) (q x)).1 _ (rotation_matrix_skew h Y), planeVector_generator]

theorem rotated_sub_bound (x : X.Grp i) (Y : X.Grp (i + 1)) (hP : P M x Y ≠ 0)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (h : LiftLabel (X.Grp (i + 1)) n → ℝ) :
    ‖rotatedVector M x Y q V h - liftAtSite h Y‖ ≤
      ((n + Real.sqrt n) * (4 * K)) * g M * Z M x q V * pathWeight M x Y *
        ‖liftAtSite h Y‖ := by
  rw [← planeVector_generator h Y]
  have he := conjugate_plane_sub_le (rotation M x Y q V)
    (pinRotation_bounds (delta_pos M x Y) (min_le_left _ _) (V Y) (q x)).1
    _ (rotation_matrix_skew h Y)
  refine he.trans ?_
  calc
    _ ≤ (n + Real.sqrt n) * (4 * K * g M * Z M x q V * pathWeight M x Y) *
        ‖planeVector (spinMatrix (liftGenerator h Y))‖ := by
          gcongr
          exact rotation_displacement M x Y hP q V
    _ = _ := by ring

omit [NeZero L] in
theorem transport_read (x : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) (h : LiftLabel (X.Grp (i + 1)) n → ℝ) :
    liftAtSite (D.pinTransport K X i q V h) x = ∑ Y, P M x Y • rotatedVector M x Y q V h := by
  apply PiLp.ext
  intro τ
  change (D.pinTransport K X i q V h) (x, τ) =
    (∑ Y, P M x Y • rotatedVector M x Y q V h).ofLp τ
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  rfl

end
end SigmaModel.PinVerticalProof
