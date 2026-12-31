module

public import SigmaModel.Proofs.Stiff.Taylor.Geometry

/-!
# Base geometry for GradQuarticJets, P2:L2523–2536

Adapted from `SigmaModel/Proofs/Stiff/Taylor/Geometry.lean` in the sigma-model
repository. The fine chart and observation row sums
are supplied by the Grad input.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel.GradQuarticJets

open SigmaModel.Compact SigmaModel.Stiff
open ConditionalTaylor (Consts norm_spin norm_hat norm_hat_sub_unit norm_cutCoord_le
  one_sub_sqrt_le)

/-- Base data for the quartic estimate, with the fine chart available at every cutoff readout. -/
structure Geo (K : Consts) (d : ℕ) where
  g : Grid
  D : ConditionalData g d
  V : Config g.Y (d+1)
  E : Stiff.Frame d g.X
  legal : g.Legal
  bump : IsBump D.φ
  trunc : D.trunc = K.χ
  τ_pos : 0 < D.tests.τ
  τ_small : D.tests.τ * (16 + 128 * (K.B * K.S) + 128 * (K.B * K.S) ^ 2) ≤ 1
  sum_one : ∀ x, ∑ Y, g.P D.φ D.incoming.K x Y = 1
  pred : g.PredictionBound D.φ D.incoming.K K.a K.B
  chartV : V ∈ chart (2 * D.tests.τ)
  frame : Stiff.IsFrame (D.pred V) E
  row_sum : ∀ Y, ∑ x, g.Q D.φ Y x = 1
  chart_q : ∀ z, (∀ x, ‖D.q V E z x‖ = 1) ∧
    D.q V E z ∈ ambientChart (chart (D.tests.τ / 2))

namespace Geo

variable {K : Consts} {d : ℕ} (G : Geo K d)

abbrev τ : ℝ := G.D.tests.τ

/-- The block distance, as a real number. -/
noncomputable abbrev dist (Y Y' : G.g.Y) : ℝ := siteDist Y Y'

theorem τ_le : G.τ ≤ 1 / 16 := by
  have h := G.τ_small
  have hBS : 0 ≤ K.B * K.S := mul_nonneg K.B_pos.le (zero_le_one.trans K.S_pos)
  nlinarith [mul_nonneg G.τ_pos.le hBS, mul_nonneg G.τ_pos.le (sq_nonneg (K.B * K.S))]

theorem BS_nonneg (_G : Geo K d) : 0 ≤ K.B * K.S :=
  mul_nonneg K.B_pos.le (zero_le_one.trans K.S_pos)

theorem τ_BS : G.τ * (K.B * K.S) ≤ 1 / 128 := by
  have h := G.τ_small
  nlinarith [G.τ_pos, mul_nonneg G.τ_pos.le (sq_nonneg (K.B * K.S))]

theorem τ_BS2 : G.τ * (K.B * K.S) ^ 2 ≤ 1 / 128 := by
  have h := G.τ_small
  nlinarith [G.τ_pos, mul_nonneg G.τ_pos.le G.BS_nonneg]

theorem moment_le (k : ℕ) (hk : k ≤ 2) (Y : G.g.Y) :
    ∑ Y', (1 + G.dist Y Y') ^ k * Real.exp (-(K.a / 2) * G.dist Y Y') ≤ K.S := by
  refine le_trans (Finset.sum_le_sum fun Y' _ => ?_) (K.moment G.g.coarse Y)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (le_add_of_nonneg_right (Nat.cast_nonneg _)) hk) (Real.exp_nonneg _)

theorem P_le (x : G.g.X) (Y : G.g.Y) :
    |G.g.P G.D.φ G.D.incoming.K x Y| ≤ K.B * Real.exp (-K.a * G.dist (G.g.index x) Y) := by
  refine le_trans (le_add_of_nonneg_right ?_) (G.pred x Y 0)
  positivity

theorem V_sub (Y Y' : G.g.Y) :
    ‖(G.V Y' : Amb (d+1)) - G.V Y‖ ≤ 2 * G.τ * G.dist Y Y' := by
  have h := CompactForce.path_lipschitz (fun Y => (G.V Y : Amb (d+1))) (a := 2 * G.τ)
    (fun x μ => by
      have h := G.chartV (x, μ)
      rw [chord, norm_sub_rev] at h
      exact h.le) Y Y'
  exact h

/-- The weighted prediction sums. -/
theorem sum_P (x : G.g.X) (k : ℕ) (hk : k ≤ 2) :
    ∑ Y, |G.g.P G.D.φ G.D.incoming.K x Y| * G.dist (G.g.index x) Y ^ k ≤ K.B * K.S := by
  have h := mul_le_mul_of_nonneg_left (G.moment_le k hk (G.g.index x)) K.B_pos.le
  rw [Finset.mul_sum] at h
  refine le_trans (Finset.sum_le_sum fun Y _ => ?_) h
  have hd : 0 ≤ G.dist (G.g.index x) Y := Nat.cast_nonneg _
  have he : Real.exp (-K.a * G.dist (G.g.index x) Y) ≤
      Real.exp (-(K.a / 2) * G.dist (G.g.index x) Y) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith [mul_nonneg K.a_pos.le hd]
  refine (mul_le_mul (G.P_le x Y) (pow_le_pow_left₀ hd (le_add_of_nonneg_left zero_le_one) k)
    (pow_nonneg hd _) (mul_nonneg K.B_pos.le (Real.exp_nonneg _))).trans ?_
  rw [mul_assoc, mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (by positivity)) K.B_pos.le

noncomputable abbrev PV0 (x : G.g.X) : Amb (d+1) := G.g.predict G.D.φ G.D.incoming.K G.V x

theorem PV0_sub_eq (x : G.g.X) (v : Amb (d+1)) :
    G.PV0 x - v = ∑ Y, G.g.P G.D.φ G.D.incoming.K x Y • ((G.V Y : Amb (d+1)) - v) := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, G.sum_one, one_smul]
  rfl

theorem PV0_near (x : G.g.X) :
    ‖G.PV0 x - G.V (G.g.index x)‖ ≤ 2 * G.τ * (K.B * K.S) := by
  rw [G.PV0_sub_eq x]
  refine (norm_sum_le _ _).trans ?_
  have h := mul_le_mul_of_nonneg_left (G.sum_P x 1 (by norm_num))
    (show 0 ≤ 2 * G.τ by have := G.τ_pos; change 0 ≤ 2 * G.D.tests.τ; linarith)
  rw [Finset.mul_sum] at h
  refine le_trans (Finset.sum_le_sum fun Y _ => ?_) h
  rw [norm_smul, Real.norm_eq_abs, pow_one]
  refine (mul_le_mul_of_nonneg_left (G.V_sub _ _) (abs_nonneg _)).trans_eq ?_
  ring

theorem PV0_norm (x : G.g.X) : 3 / 4 ≤ ‖G.PV0 x‖ ∧ ‖G.PV0 x‖ ≤ 5 / 4 := by
  have h := (abs_norm_sub_norm_le _ _).trans (G.PV0_near x)
  rw [norm_spin, abs_le] at h
  have := G.τ_BS
  constructor <;> linarith

theorem PV0_ne (x : G.g.X) : G.PV0 x ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (G.PV0_norm x).1)

theorem pred_eq (x : G.g.X) : G.D.pred G.V x = hat (G.PV0 x) := rfl

theorem norm_pred (x : G.g.X) : ‖G.D.pred G.V x‖ = 1 := norm_hat (G.PV0_ne x)

theorem pred_near (x : G.g.X) :
    ‖G.D.pred G.V x - G.V (G.g.index x)‖ ≤ 4 * G.τ * (K.B * K.S) := by
  refine (norm_hat_sub_unit (G.PV0_ne x) (norm_spin _)).trans ?_
  have := G.PV0_near x
  linarith

theorem pred_sub (x x' : G.g.X) :
    ‖G.D.pred G.V x - G.D.pred G.V x'‖ ≤
      G.τ * (8 * (K.B * K.S) + 2 * G.dist (G.g.index x) (G.g.index x')) := by
  have h1 := G.pred_near x
  have h2 := G.pred_near x'
  have h3 := G.V_sub (G.g.index x') (G.g.index x)
  have hc : G.dist (G.g.index x') (G.g.index x) = G.dist (G.g.index x) (G.g.index x') :=
    congrArg Nat.cast (Bg.PathGeometry.dist_comm _ _)
  rw [hc] at h3
  rw [norm_sub_rev] at h2
  have h4 := norm_sub_le_norm_sub_add_norm_sub (G.D.pred G.V x)
    (G.V (G.g.index x) : Amb (d+1)) (G.D.pred G.V x')
  have h5 := norm_sub_le_norm_sub_add_norm_sub (G.V (G.g.index x) : Amb (d+1))
    (G.V (G.g.index x') : Amb (d+1)) (G.D.pred G.V x')
  linarith


/-- The frame as a linear map. -/
noncomputable def frameMap (x : G.g.X) : Amb d →L[ℝ] Amb (d+1) :=
  (Classical.choose (G.frame x).2.1).toContinuousLinearMap

theorem E_eq (x : G.g.X) (u : Amb d) : G.E x u = G.frameMap x u :=
  congrFun (Classical.choose_spec (G.frame x).2.1) u

theorem norm_frameMap (x : G.g.X) (u : Amb d) : ‖G.frameMap x u‖ = ‖u‖ :=
  (Classical.choose (G.frame x).2.1).norm_map u

theorem inner_frameMap (x : G.g.X) (u : Amb d) :
    inner ℝ (G.D.pred G.V x) (G.frameMap x u) = 0 := by
  rw [← G.E_eq]
  exact (G.frame x).2.2 u

theorem norm_frameMap_le (x : G.g.X) : ‖G.frameMap x‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [G.norm_frameMap, one_mul]

/-- The folded coordinate. -/
noncomputable abbrev u0 (z : EuclidCoords G.g.X d) (x : G.g.X) : Amb d :=
  cutCoord G.D.trunc G.D.tests.τ (euclidSite z x)

theorem norm_u0 (z : EuclidCoords G.g.X d) (x : G.g.X) : ‖G.u0 z x‖ ≤ G.τ / 16 :=
  norm_cutCoord_le _ G.τ_pos _

theorem u0_sq (z : EuclidCoords G.g.X d) (x : G.g.X) : ‖G.u0 z x‖ ^ 2 ≤ G.τ / 16 := by
  have h := G.norm_u0 z x
  have hτ := G.τ_le
  have h0 := norm_nonneg (G.u0 z x)
  nlinarith

theorem q_eq (z : EuclidCoords G.g.X d) (x : G.g.X) :
    G.D.q G.V G.E z x = Real.sqrt (1 - ‖G.u0 z x‖ ^ 2) • G.D.pred G.V x +
      G.frameMap x (G.u0 z x) := by
  rw [← G.E_eq]
  rfl

theorem norm_q (z : EuclidCoords G.g.X d) (x : G.g.X) :
    ‖G.D.q G.V G.E z x‖ = 1 := (G.chart_q z).1 x

theorem q_sub_pred (z : EuclidCoords G.g.X d) (x : G.g.X) :
    ‖G.D.q G.V G.E z x - G.D.pred G.V x‖ ≤ G.τ / 8 := by
  have hu := G.norm_u0 z x
  have h2 := G.u0_sq z x
  have hτ := G.τ_le
  have hτ0 : 0 ≤ G.τ := G.τ_pos.le
  have hs := one_sub_sqrt_le (s := ‖G.u0 z x‖ ^ 2) (sq_nonneg _) (by linarith)
  have hsq : ‖G.u0 z x‖ ^ 2 ≤ G.τ / 16 := h2
  have hsq' : ‖G.u0 z x‖ ^ 2 ≤ G.τ / 256 := by
    have h0 := norm_nonneg (G.u0 z x)
    nlinarith
  have he : G.D.q G.V G.E z x - G.D.pred G.V x =
      (Real.sqrt (1 - ‖G.u0 z x‖ ^ 2) - 1) • G.D.pred G.V x +
        G.frameMap x (G.u0 z x) := by
    rw [G.q_eq, sub_smul, one_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, G.norm_pred, mul_one, Real.norm_eq_abs, G.norm_frameMap]
  linarith

theorem q_chord (z : EuclidCoords G.g.X d) (x : G.g.X) (μ : Fin 2) :
    ‖G.D.q G.V G.E z x - G.D.q G.V G.E z (x + step G.g.fine G.g.fine μ)‖ < G.τ / 2 := by
  obtain ⟨hne, hchart⟩ := (G.chart_q z).2
  have h := hchart (x, μ)
  change ‖hat (G.D.q G.V G.E z x) -
    hat (G.D.q G.V G.E z (x + step G.g.fine G.g.fine μ))‖ < G.τ / 2 at h
  simpa only [hat, G.norm_q, inv_one, one_smul] using h

theorem Q_nonneg (Y : G.g.Y) (x : G.g.X) : 0 ≤ G.g.Q G.D.φ Y x :=
  CompactGridFacts.Q_nonneg G.bump G.g Y x

theorem Q_sum (Y : G.g.Y) : ∑ x, G.g.Q G.D.φ Y x = 1 :=
  G.row_sum Y

theorem Q_index {Y : G.g.Y} {x : G.g.X} (h : G.g.Q G.D.φ Y x ≠ 0) : G.g.index x = Y := by
  by_contra he
  exact h (by simp [Grid.Q, Grid.raw, he])

theorem q_near (z : EuclidCoords G.g.X d) (x : G.g.X) :
    ‖G.D.q G.V G.E z x - G.V (G.g.index x)‖ ≤ G.τ * (1 + 4 * (K.B * K.S)) := by
  have h1 := G.q_sub_pred z x
  have h2 := G.pred_near x
  have h3 := norm_sub_le_norm_sub_add_norm_sub (G.D.q G.V G.E z x) (G.D.pred G.V x)
    (G.V (G.g.index x) : Amb (d+1))
  have : 0 < G.τ := G.τ_pos
  linarith

/-- The block mean of the folded configuration at the base point. -/
noncomputable abbrev m0 (z : EuclidCoords G.g.X d) (Y : G.g.Y) : Amb (d+1) :=
  ∑ x, G.g.Q G.D.φ Y x • G.D.q G.V G.E z x

theorem m0_near (z : EuclidCoords G.g.X d) (Y : G.g.Y) :
    ‖G.m0 z Y - G.V Y‖ ≤ G.τ * (1 + 4 * (K.B * K.S)) := by
  have he : G.m0 z Y - (G.V Y : Amb (d+1)) =
      ∑ x, G.g.Q G.D.φ Y x • (G.D.q G.V G.E z x - (G.V Y : Amb (d+1))) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, G.Q_sum, one_smul]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  have h : ∑ x, G.g.Q G.D.φ Y x * (G.τ * (1 + 4 * (K.B * K.S))) =
      G.τ * (1 + 4 * (K.B * K.S)) := by rw [← Finset.sum_mul, G.Q_sum, one_mul]
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) h.le
  rw [norm_smul, Real.norm_of_nonneg (G.Q_nonneg Y x)]
  by_cases hQ : G.g.Q G.D.φ Y x = 0
  · simp [hQ]
  refine mul_le_mul_of_nonneg_left ?_ (G.Q_nonneg Y x)
  have := G.q_near z x
  rwa [G.Q_index hQ] at this

theorem m0_norm (z : EuclidCoords G.g.X d) (Y : G.g.Y) :
    3 / 4 < ‖G.m0 z Y‖ ∧ ‖G.m0 z Y‖ ≤ 5 / 4 := by
  have h := (abs_norm_sub_norm_le _ _).trans (G.m0_near z Y)
  rw [norm_spin, abs_le] at h
  have h1 := G.τ_BS
  have h2 := G.τ_le
  constructor <;> linarith

end Geo

end SigmaModel.GradQuarticJets
