module

public import SigmaModel.Statements.Stiff.Taylor
public import SigmaModel.Proofs.Compact.Force.Geometry
public import SigmaModel.Proofs.Compact.GridFacts.Weights
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import SigmaModel.Proofs.Stiff.FrameTransport.Transport

/-!
# The configuration of the conditional step (ConditionalTaylor, P2:L2465, L2524–2527)

The aligned spins `T_x`, the folded configuration `q`, its chords and its block means.
These give the first two assertions of `ConditionalTaylor.Stmt`.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel.ConditionalTaylor

open SigmaModel.Compact SigmaModel.Stiff

/-- The constants fixed before the grid. -/
structure Consts where
  B : ℝ
  a : ℝ
  S : ℝ
  r : ℝ
  χ : PassProfile (1/32) (1/16)
  B_pos : 0 < B
  a_pos : 0 < a
  S_pos : 1 ≤ S
  r_nonneg : 0 ≤ r
  r_le : r ≤ a / 8
  r_le' : r ≤ 1 / 16
  moment : ∀ (R : ℕ) [NeZero R] (x : Site R R),
    ∑ y, (1 + (siteDist x y : ℝ)) ^ 2 * Real.exp (-(a / 2) * siteDist x y) ≤ S

/-- The data of one conditional step, with the smallness used below. -/
structure Geo (K : Consts) (d : ℕ) where
  g : Grid
  D : ConditionalData g d
  V : Config g.Y (d+1)
  E : Stiff.Frame d g.X
  legal : g.Legal
  L10 : 10 ≤ g.L
  grad : 48 * K.B * K.S ≤ g.L
  bump : IsBump D.φ
  trunc : D.trunc = K.χ
  τ_pos : 0 < D.tests.τ
  τ_small : D.tests.τ * (16 + 128 * (K.B * K.S) + 128 * (K.B * K.S) ^ 2) ≤ 1
  sum_one : ∀ x, ∑ Y, g.P D.φ D.incoming.K x Y = 1
  pred : g.PredictionBound D.φ D.incoming.K K.a K.B
  chartV : V ∈ chart (2 * D.tests.τ)
  frame : Stiff.IsFrame (D.pred V) E

theorem norm_spin {n : ℕ} (q : Sph n) : ‖(q : Amb n)‖ = 1 := by simp

theorem norm_hat {n : ℕ} {v : Amb n} (hv : v ≠ 0) : ‖hat v‖ = 1 := by
  rw [hat, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem norm_hat_sub_unit {n : ℕ} {v w : Amb n} (hv : v ≠ 0) (hw : ‖w‖ = 1) :
    ‖hat v - w‖ ≤ 2 * ‖v - w‖ := by
  have h1 : ‖hat v - v‖ ≤ ‖v - w‖ := by
    have he : hat v - v = (1 - ‖v‖) • hat v := by
      have : ‖v‖ • hat v = v := by
        rw [hat, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
      rw [sub_smul, one_smul, this]
    rw [he, norm_smul, norm_hat hv, mul_one, Real.norm_eq_abs, ← hw, abs_sub_comm]
    exact abs_norm_sub_norm_le v w
  have := norm_sub_le_norm_sub_add_norm_sub (hat v) v w
  linarith

theorem norm_hat_sub_hat {n : ℕ} {u v : Amb n} (hu : 3 / 4 ≤ ‖u‖) (hv : v ≠ 0) :
    ‖hat u - hat v‖ ≤ 3 * ‖u - v‖ := by
  have hu0 : u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hu)
  have he : ‖u‖ • (hat u - hat v) = (u - v) + (‖v‖ - ‖u‖) • hat v := by
    have h1 : ‖u‖ • hat u = u := by
      rw [hat, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu0), one_smul]
    have h2 : ‖v‖ • hat v = v := by
      rw [hat, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
    rw [smul_sub, h1, sub_smul, h2]
    abel
  have h : ‖u‖ * ‖hat u - hat v‖ ≤ 2 * ‖u - v‖ := by
    have hn : ‖‖u‖ • (hat u - hat v)‖ = ‖u‖ * ‖hat u - hat v‖ := by
      rw [norm_smul, norm_norm]
    rw [← hn, he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_hat hv, mul_one, Real.norm_eq_abs, abs_sub_comm]
    have := abs_norm_sub_norm_le u v
    linarith
  nlinarith [norm_nonneg (hat u - hat v), norm_nonneg (u - v)]

theorem norm_cutCoord_le {d : ℕ} (χ : PassProfile (1/32) (1/16)) {τ : ℝ} (hτ : 0 < τ)
    (w : Amb d) : ‖cutCoord χ τ w‖ ≤ τ / 16 := by
  unfold cutCoord
  rw [norm_smul, Real.norm_of_nonneg (χ.bounds _).1]
  by_cases h : 1 / 16 ≤ ‖w‖ / τ
  · rw [χ.zero _ h, zero_mul]
    positivity
  · rw [not_le, div_lt_iff₀ hτ] at h
    have := mul_le_of_le_one_left (norm_nonneg w) (χ.bounds (‖w‖ / τ)).2
    linarith

theorem one_sub_sqrt_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |Real.sqrt (1 - s) - 1| ≤ s := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 - s by linarith)
  have hn := Real.sqrt_nonneg (1 - s)
  have hle : Real.sqrt (1 - s) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith
  rw [abs_of_nonpos (by linarith)]
  nlinarith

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

theorem L_pos : (0 : ℝ) < G.g.L := by
  have : 10 ≤ G.g.L := G.L10
  exact_mod_cast (show 0 < G.g.L by omega)

theorem pred_step (x : G.g.X) (μ : Fin 2) :
    ‖G.D.pred G.V (x + step G.g.fine G.g.fine μ) - G.D.pred G.V x‖ ≤ G.τ / 8 := by
  let y := x + step G.g.fine G.g.fine μ
  have hL := G.L_pos
  have hτ : 0 ≤ G.τ := G.τ_pos.le
  have hP (Y : G.g.Y) : |G.g.P G.D.φ G.D.incoming.K y Y - G.g.P G.D.φ G.D.incoming.K x Y| ≤
      K.B / G.g.L * Real.exp (-K.a * G.dist (G.g.index x) Y) := by
    have h := G.pred x Y μ
    have h' := le_trans (le_add_of_nonneg_left (abs_nonneg _)) h
    rw [div_mul_eq_mul_div, le_div_iff₀ hL, mul_comm]
    exact h'
  have hdiff : ‖G.PV0 y - G.PV0 x‖ ≤ 2 * G.τ * (K.B * K.S) / G.g.L := by
    have he : G.PV0 y - G.PV0 x = ∑ Y, (G.g.P G.D.φ G.D.incoming.K y Y -
        G.g.P G.D.φ G.D.incoming.K x Y) • ((G.V Y : Amb (d+1)) - G.V (G.g.index x)) := by
      simp only [sub_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, G.sum_one,
        one_smul, sub_self, sub_zero]
      rfl
    rw [he]
    refine (norm_sum_le _ _).trans ?_
    have h := mul_le_mul_of_nonneg_left (G.moment_le 1 (by norm_num) (G.g.index x))
      (show 0 ≤ 2 * G.τ * K.B / G.g.L by have := K.B_pos; positivity)
    rw [Finset.mul_sum] at h
    refine le_trans (Finset.sum_le_sum fun Y _ => ?_) (h.trans_eq (by ring))
    have hd : 0 ≤ G.dist (G.g.index x) Y := Nat.cast_nonneg _
    have he' : Real.exp (-K.a * G.dist (G.g.index x) Y) ≤
        Real.exp (-(K.a / 2) * G.dist (G.g.index x) Y) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith [mul_nonneg K.a_pos.le hd]
    rw [norm_smul, Real.norm_eq_abs, pow_one]
    refine (mul_le_mul (hP Y) (G.V_sub _ _) (norm_nonneg _)
      (by have := K.B_pos; positivity)).trans ?_
    have h1 : Real.exp (-K.a * G.dist (G.g.index x) Y) * G.dist (G.g.index x) Y ≤
        (1 + G.dist (G.g.index x) Y) *
          Real.exp (-(K.a / 2) * G.dist (G.g.index x) Y) := by
      rw [mul_comm]
      exact mul_le_mul (le_add_of_nonneg_left zero_le_one) he' (Real.exp_nonneg _)
        (by positivity)
    refine le_of_eq_of_le (b := 2 * G.τ * K.B / G.g.L *
      (Real.exp (-K.a * G.dist (G.g.index x) Y) * G.dist (G.g.index x) Y)) (by ring) ?_
    exact mul_le_mul_of_nonneg_left h1 (by have := K.B_pos; positivity)
  have hT := norm_hat_sub_hat (G.PV0_norm y).1 (G.PV0_ne x)
  refine hT.trans ((mul_le_mul_of_nonneg_left hdiff (by norm_num)).trans ?_)
  rw [mul_div_assoc', div_le_iff₀ hL]
  have h48 := mul_le_mul_of_nonneg_left G.grad hτ
  linear_combination h48 / 8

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

theorem norm_q (z : EuclidCoords G.g.X d) (x : G.g.X) : ‖G.D.q G.V G.E z x‖ = 1 := by
  have h1 : ‖G.u0 z x‖ ^ 2 ≤ 1 := by
    have := G.u0_sq z x
    have := G.τ_le
    linarith
  have h : ‖G.D.q G.V G.E z x‖ ^ 2 = 1 := by
    rw [G.q_eq, norm_add_sq_real, norm_smul, real_inner_smul_left, G.inner_frameMap,
      G.norm_pred, G.norm_frameMap, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by linarith)]
    ring
  nlinarith [norm_nonneg (G.D.q G.V G.E z x)]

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
  let y := x + step G.g.fine G.g.fine μ
  have h1 := G.q_sub_pred z x
  have h2 := G.q_sub_pred z y
  have h3 := G.pred_step x μ
  rw [norm_sub_rev] at h2 h3
  have h4 := norm_sub_le_norm_sub_add_norm_sub (G.D.q G.V G.E z x) (G.D.pred G.V x)
    (G.D.q G.V G.E z y)
  have h5 := norm_sub_le_norm_sub_add_norm_sub (G.D.pred G.V x) (G.D.pred G.V y)
    (G.D.q G.V G.E z y)
  have hτ : 0 < G.τ := G.τ_pos
  change ‖G.D.q G.V G.E z x - G.D.q G.V G.E z y‖ < G.τ / 2
  change ‖G.D.pred G.V x - G.D.pred G.V y‖ ≤ _ at h3
  linarith

theorem Q_nonneg (Y : G.g.Y) (x : G.g.X) : 0 ≤ G.g.Q G.D.φ Y x :=
  CompactGridFacts.Q_nonneg G.bump G.g Y x

theorem Q_sum (Y : G.g.Y) : ∑ x, G.g.Q G.D.φ Y x = 1 :=
  CompactGridFacts.Q_sum G.bump G.legal G.L10 Y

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

/-- The first two assertions of the statement. -/
theorem chart_and_means (z : EuclidCoords G.g.X d) (q : Config G.g.X (d+1))
    (hq : ∀ x, (q x : Amb (d+1)) = G.D.q G.V G.E z x) :
    q ∈ chart (G.D.tests.τ / 2) ∧ ∀ Y, 3 / 4 < ‖G.g.mean G.D.φ q Y‖ := by
  refine ⟨fun e => ?_, fun Y => ?_⟩
  · rw [chord, hq, hq]
    exact G.q_chord z e.1 e.2
  · have h : G.g.mean G.D.φ q Y = G.m0 z Y := by
      unfold Grid.mean m0
      exact Finset.sum_congr rfl fun x _ => by rw [hq]
    rw [h]
    exact (G.m0_norm z Y).1

end Geo

end SigmaModel.ConditionalTaylor
