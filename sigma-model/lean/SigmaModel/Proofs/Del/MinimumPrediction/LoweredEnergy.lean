module

public import SigmaModel.Defs.Pred.Matrix
import SigmaModel.Proofs.Compact.GridFacts.Weights
import SigmaModel.Proofs.Compact.Quartic.Normalized
import SigmaModel.Proofs.Compact.Quartic.Quadratic
import SigmaModel.Proofs.Gap.ChainPredictionData
import SigmaModel.Proofs.Gap.ChainPredictionMinimum
import SigmaModel.Proofs.Del.MinimumPrediction.QuadraticStep

/-!
# The minimisation with an incoming energy lowered outside the chart

For the counterexample to the first form of `DelMinimumPrediction.Stmt`, which asked for every
block side `L ≥ 10` (P2:L3762–3765; not the present statement). The incoming energy is
the spin quadratic of `K`, except at one configuration, where it is lowered by `Λ`. If that
configuration lies outside the chart, then every hypothesis of a regular step still holds
(`step_regular`), and the minimum of the conditional energy still exists (`exists_minimum`).
-/

@[expose] public section

open scoped ContDiff Topology

namespace SigmaModel.DelMinimumPrediction

open Compact SigmaModel.Pred

theorem norm_graph {n : ℕ} {T : Sph n} (z : Bg.SpinTangent T) (hz : ‖z‖ ≤ 1) :
    ‖Bg.spinGraphChart T z‖ = 1 := by
  have horth : inner ℝ (T : Amb n) (z : Amb n) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 z.2
  have hz2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  unfold Bg.spinGraphChart
  rw [norm_add_sq_real, real_inner_smul_left, horth, norm_smul, show ‖(T : Amb n)‖ = 1 by simp,
    Real.norm_eq_abs, mul_one, sq_abs, Real.sq_sqrt hz2, Submodule.norm_coe]
  ring

theorem graph_injective {n : ℕ} {T : Sph n} {z z' : Bg.SpinTangent T}
    (h : Bg.spinGraphChart T z = Bg.spinGraphChart T z') : z = z' := by
  have hT : inner ℝ (T : Amb n) (T : Amb n) = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖(T : Amb n)‖ = 1 by simp, one_pow]
  have ho (z : Bg.SpinTangent T) : inner ℝ (T : Amb n) (z : Amb n) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 z.2
  have h1 := congrArg (fun v => inner ℝ (T : Amb n) v) h
  simp only [Bg.spinGraphChart, inner_add_right, real_inner_smul_right, hT, ho, mul_one,
    add_zero] at h1
  unfold Bg.spinGraphChart at h
  rw [h1] at h
  exact Subtype.ext (add_left_cancel h)

variable {g : Grid} {φ : ℝ → ℝ} {K : Matrix g.X g.X ℝ}

/-- The energy of the minimisation, with the spin quadratic as incoming energy. -/
noncomputable def energy (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ) (b : ℝ)
    (V : Config g.Y 3) {T : Config g.X 3} (z : TangentCoords T) : ℝ :=
  (∑ x, ∑ y, K x y * inner ℝ (movingChart z x) (movingChart z y)) / 2 +
    (∑ Y, ‖(V Y : Amb 3) - hat (∑ x, g.Q φ Y x • movingChart z x)‖ ^ 2 / 2) +
    (∑ x, Real.log (1 - ‖z x‖ ^ 2)) / (2 * b)

/-- The spin quadratic, lowered by `Λ` at the configuration `q₀`. -/
noncomputable def lowered (K : Matrix g.X g.X ℝ) (q₀ : Config g.X 3) (Λ : ℝ)
    (q : Config g.X 3) : ℝ := by
  classical
  exact spinQuadratic K q - if q = q₀ then Λ else 0

theorem lowered_self (q₀ : Config g.X 3) (Λ : ℝ) :
    lowered K q₀ Λ q₀ = spinQuadratic K q₀ - Λ := by
  unfold lowered
  rw [ite_eq_left rfl]

theorem lowered_of_ne {q₀ q : Config g.X 3} (Λ : ℝ) (h : q ≠ q₀) :
    lowered K q₀ Λ q = spinQuadratic K q := by
  unfold lowered
  rw [ite_eq_right h, sub_zero]

theorem W_eq (b : ℝ) (U : Config g.X 3 → ℝ) (V : Config g.Y 3) {T q : Config g.X 3}
    (z : TangentCoords T) (hq : ∀ x, (q x : Amb 3) = movingChart z x) :
    g.W φ b U V z = energy φ K b V z + (U q - spinQuadratic K q) := by
  have hm : movingChart z = fun x => (q x : Amb 3) := funext fun x => (hq x).symm
  have hW : g.Wzero φ q V =
      ∑ Y, ‖(V Y : Amb 3) - hat (∑ x, g.Q φ Y x • (q x : Amb 3))‖ ^ 2 / 2 := rfl
  have hS : spinQuadratic K q =
      (∑ x, ∑ y, K x y * inner ℝ (q x : Amb 3) (q y : Amb 3)) / 2 := rfl
  unfold Grid.W energy
  rw [hm, CompactQuartic.normalizedExtension_coe, hW, hS]
  ring

/-- Bounds which make the minimisation well posed at a coarse field. -/
structure Near (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ) (τ : ℝ) (V : Config g.Y 3) : Prop where
  legal : g.Legal
  ten : 10 ≤ g.L
  tau_pos : 0 < τ
  tau_le : τ ≤ 1 / 32
  close : ∀ x, ‖g.predict φ K V x - (V (g.index x) : Amb 3)‖ ≤ 1 / 4

variable {τ : ℝ} {V : Config g.Y 3}

theorem Near.predict_norm (h : Near φ K τ V) (x : g.X) :
    3 / 4 ≤ ‖g.predict φ K V x‖ ∧ ‖g.predict φ K V x‖ ≤ 5 / 4 := by
  have h1 := (abs_norm_sub_norm_le (g.predict φ K V x)
    (V (g.index x) : Amb 3)).trans (h.close x)
  rw [show ‖(V (g.index x) : Amb 3)‖ = 1 by simp, abs_le] at h1
  constructor <;> linarith [h1.1, h1.2]

theorem Near.predict_ne (h : Near φ K τ V) (x : g.X) : g.predict φ K V x ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (h.predict_norm x).1)

/-- The normalised predictions. -/
noncomputable def Near.pole (h : Near φ K τ V) : Config g.X 3 :=
  fun x => unitSpin _ (h.predict_ne x)

theorem Near.graph_norm (h : Near φ K τ V) {T : Config g.X 3} {z : TangentCoords T}
    (hz : ∀ x, ‖z x‖ ≤ τ / 32) (x : g.X) : ‖movingChart z x‖ = 1 :=
  norm_graph _ ((hz x).trans (by linarith [h.tau_le]))

/-- The spin configuration of tangent coordinates in the ball. -/
noncomputable def Near.config (h : Near φ K τ V) {T : Config g.X 3} (z : TangentCoords T)
    (hz : ∀ x, ‖z x‖ ≤ τ / 32) : Config g.X 3 :=
  fun x => ⟨movingChart z x, by rw [mem_sphere_zero_iff_norm]; exact h.graph_norm hz x⟩

theorem Near.config_injective (h : Near φ K τ V) {T : Config g.X 3} {z z' : TangentCoords T}
    (hz : ∀ x, ‖z x‖ ≤ τ / 32) (hz' : ∀ x, ‖z' x‖ ≤ τ / 32)
    (he : h.config z hz = h.config z' hz') : z = z' :=
  funext fun x => graph_injective (congrArg Subtype.val (congrFun he x))

private theorem Near.pole_close (h : Near φ K τ V) (x : g.X) :
    ‖(h.pole x : Amb 3) - g.predict φ K V x‖ ≤ 1 / 4 := by
  have hp := h.predict_norm x
  have hn : 0 < ‖g.predict φ K V x‖ := by linarith [hp.1]
  have he : (h.pole x : Amb 3) - g.predict φ K V x =
      (‖g.predict φ K V x‖⁻¹ - 1) • g.predict φ K V x := by
    rw [sub_smul, one_smul]
    rfl
  rw [he, norm_smul, Real.norm_eq_abs]
  nth_rewrite 2 [← abs_of_pos hn]
  rw [← abs_mul, sub_mul, inv_mul_cancel₀ hn.ne', one_mul, abs_le]
  constructor <;> linarith [hp.1, hp.2]

private theorem Near.graph_close (h : Near φ K τ V) {z : TangentCoords h.pole}
    (hz : ∀ x, ‖z x‖ ≤ τ / 32) (x : g.X) :
    ‖movingChart z x - (V (g.index x) : Amb 3)‖ ≤ 3 / 4 := by
  have ht := h.tau_le
  have hz1 : ‖z x‖ ≤ 1 := (hz x).trans (by linarith)
  have hz2 : 0 ≤ 1 - ‖z x‖ ^ 2 := by nlinarith [norm_nonneg (z x)]
  have hr := Real.sq_sqrt hz2
  have hr0 := Real.sqrt_nonneg (1 - ‖z x‖ ^ 2)
  have hr1 : Real.sqrt (1 - ‖z x‖ ^ 2) ≤ 1 :=
    Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ‖z x‖])
  have he : movingChart z x - (h.pole x : Amb 3) =
      (Real.sqrt (1 - ‖z x‖ ^ 2) - 1) • (h.pole x : Amb 3) + (z x : Amb 3) := by
    unfold movingChart Bg.spinGraphChart
    module
  have h1 : ‖movingChart z x - (h.pole x : Amb 3)‖ ≤ 2 * ‖z x‖ := by
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, show ‖(h.pole x : Amb 3)‖ = 1 by simp, mul_one, Submodule.norm_coe,
      Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    have h2 : 1 - Real.sqrt (1 - ‖z x‖ ^ 2) ≤ ‖z x‖ := by nlinarith [norm_nonneg (z x)]
    linarith
  have h2 := h.pole_close x
  have h3 := h.close x
  have h4 := norm_sub_le_norm_sub_add_norm_sub (movingChart z x) (h.pole x : Amb 3)
    (V (g.index x) : Amb 3)
  have h5 := norm_sub_le_norm_sub_add_norm_sub (h.pole x : Amb 3) (g.predict φ K V x)
    (V (g.index x) : Amb 3)
  have h6 := hz x
  linarith

private theorem Near.mean_ne (hφ : IsBump φ) (h : Near φ K τ V) {z : TangentCoords h.pole}
    (hz : ∀ x, ‖z x‖ ≤ τ / 32) (Y : g.Y) : ∑ x, g.Q φ Y x • movingChart z x ≠ 0 := by
  have hQ0 := CompactGridFacts.Q_nonneg hφ g Y
  have hQ1 := CompactGridFacts.Q_sum hφ h.legal h.ten Y
  have hpt (x : g.X) : ‖g.Q φ Y x • (movingChart z x - (V Y : Amb 3))‖ ≤
      g.Q φ Y x * (3 / 4) := by
    rw [norm_smul, Real.norm_of_nonneg (hQ0 x)]
    by_cases hQ : g.Q φ Y x = 0
    · rw [hQ, zero_mul, zero_mul]
    have hx : g.index x = Y := by
      by_contra he
      exact hQ (by simp [Grid.Q, Grid.raw, he])
    refine mul_le_mul_of_nonneg_left ?_ (hQ0 x)
    rw [← hx]
    exact h.graph_close hz x
  intro h0
  have h1 : ∑ x, g.Q φ Y x • (movingChart z x - (V Y : Amb 3)) = -(V Y : Amb 3) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hQ1, one_smul, h0, zero_sub]
  have h2 : ‖∑ x, g.Q φ Y x • (movingChart z x - (V Y : Amb 3))‖ ≤ 3 / 4 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => hpt x).trans_eq ?_)
    rw [← Finset.sum_mul, hQ1, one_mul]
  rw [h1, norm_neg, show ‖(V Y : Amb 3)‖ = 1 by simp] at h2
  norm_num at h2

private theorem energy_continuous (hφ : IsBump φ) (b : ℝ) (h : Near φ K τ V) :
    ContinuousOn (energy φ K b V (T := h.pole))
      (Set.univ.pi fun x => Metric.closedBall (0 : Bg.SpinTangent (h.pole x)) (τ / 32)) := by
  have hz {z : TangentCoords h.pole}
      (hz : z ∈ Set.univ.pi fun x => Metric.closedBall (0 : Bg.SpinTangent (h.pole x)) (τ / 32))
      (x : g.X) : ‖z x‖ ≤ τ / 32 := by
    simpa using hz x (Set.mem_univ x)
  have hc (x : g.X) : Continuous fun z : TangentCoords h.pole => movingChart z x := by
    unfold movingChart Bg.spinGraphChart
    fun_prop
  unfold energy
  refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
  · refine Continuous.continuousOn (Continuous.div_const ?_ _)
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
      continuous_const.mul ((hc x).inner (hc y))
  · refine continuousOn_finsetSum _ fun Y _ => ?_
    have hmean : Continuous fun z : TangentCoords h.pole =>
        ∑ x, g.Q φ Y x • movingChart z x :=
      continuous_finsetSum _ fun x _ => by
        unfold movingChart Bg.spinGraphChart
        fun_prop
    have hne : ∀ z ∈ Set.univ.pi fun x =>
        Metric.closedBall (0 : Bg.SpinTangent (h.pole x)) (τ / 32),
        ‖∑ x, g.Q φ Y x • movingChart z x‖ ≠ 0 := fun z hzz =>
      norm_ne_zero_iff.mpr (h.mean_ne hφ (hz hzz) Y)
    have hhat : ContinuousOn (fun z : TangentCoords h.pole =>
        hat (∑ x, g.Q φ Y x • movingChart z x))
        (Set.univ.pi fun x => Metric.closedBall (0 : Bg.SpinTangent (h.pole x)) (τ / 32)) :=
      (hmean.norm.continuousOn.inv₀ hne).smul hmean.continuousOn
    exact ((continuousOn_const.sub hhat).norm.pow 2).div_const 2
  · refine ContinuousOn.div_const (continuousOn_finsetSum _ fun x _ => ?_) _
    refine ContinuousOn.log (Continuous.continuousOn (by fun_prop)) fun z hzz => ?_
    have h1 := hz hzz x
    have h2 := h.tau_le
    have h3 := norm_nonneg (z x)
    exact (by nlinarith : (0 : ℝ) < 1 - ‖z x‖ ^ 2).ne'

/-- The lowered energy still has a minimum on the tangent ball. -/
theorem exists_minimum (hφ : IsBump φ) (b Λ : ℝ) (hΛ : 0 ≤ Λ) (q₀ : Config g.X 3)
    (h : Near φ K τ V) : ∃ S, g.IsMinimum φ b τ K (lowered K q₀ Λ) V S := by
  classical
  let B := Set.univ.pi fun x => Metric.closedBall (0 : Bg.SpinTangent (h.pole x)) (τ / 32)
  have hmem (z : TangentCoords h.pole) : z ∈ B ↔ ∀ x, ‖z x‖ ≤ τ / 32 := by
    simp [B, Set.mem_pi]
  have hne : B.Nonempty := ⟨0, (hmem 0).mpr fun x => by
    rw [Pi.zero_apply, norm_zero]
    linarith [h.tau_pos]⟩
  have hB : IsCompact B := isCompact_univ_pi fun x => isCompact_closedBall _ _
  obtain ⟨z₁, hz₁, hmin⟩ := hB.exists_isMinOn hne (energy_continuous hφ b h)
  have hW (z : TangentCoords h.pole) (hz : ∀ x, ‖z x‖ ≤ τ / 32) :
      g.W φ b (lowered K q₀ Λ) V z = energy φ K b V z +
        (lowered K q₀ Λ (h.config z hz) - spinQuadratic K (h.config z hz)) :=
    W_eq b _ V z fun _ => rfl
  have hW0 (z : TangentCoords h.pole) (hz : ∀ x, ‖z x‖ ≤ τ / 32)
      (hq : h.config z hz ≠ q₀) : g.W φ b (lowered K q₀ Λ) V z = energy φ K b V z := by
    rw [hW z hz, lowered_of_ne Λ hq, sub_self, add_zero]
  have hW1 (z : TangentCoords h.pole) (hz : ∀ x, ‖z x‖ ≤ τ / 32)
      (hq : h.config z hz = q₀) : g.W φ b (lowered K q₀ Λ) V z = energy φ K b V z - Λ := by
    rw [hW z hz, hq, lowered_self]
    ring
  have finish (z : TangentCoords h.pole) (hz : ∀ x, ‖z x‖ ≤ τ / 32)
      (hz' : ∀ w : TangentCoords h.pole, (∀ x, ‖w x‖ ≤ τ / 32) →
        g.W φ b (lowered K q₀ Λ) V z ≤ g.W φ b (lowered K q₀ Λ) V w) :
      ∃ S, g.IsMinimum φ b τ K (lowered K q₀ Λ) V S :=
    ⟨h.config z hz, h.pole, fun _ => rfl, z, hz, fun _ => rfl, hz'⟩
  have hle (w : TangentCoords h.pole) (hw : ∀ x, ‖w x‖ ≤ τ / 32) :
      energy φ K b V z₁ ≤ energy φ K b V w := hmin ((hmem w).mpr hw)
  by_cases hex : ∃ (z : TangentCoords h.pole) (hz : ∀ x, ‖z x‖ ≤ τ / 32),
      h.config z hz = q₀ ∧ energy φ K b V z - Λ ≤ energy φ K b V z₁
  · obtain ⟨z, hz, hq, he⟩ := hex
    refine finish z hz fun w hw => ?_
    by_cases hwq : h.config w hw = q₀
    · rw [h.config_injective hw hz (hwq.trans hq.symm)]
    · rw [hW1 z hz hq, hW0 w hw hwq]
      exact he.trans (hle w hw)
  · have hz₁' := (hmem z₁).mp hz₁
    refine finish z₁ hz₁' fun w hw => ?_
    have h1 : g.W φ b (lowered K q₀ Λ) V z₁ ≤ energy φ K b V z₁ := by
      by_cases hq : h.config z₁ hz₁' = q₀
      · rw [hW1 z₁ hz₁' hq]
        linarith
      · rw [hW0 z₁ hz₁' hq]
    refine h1.trans ?_
    by_cases hwq : h.config w hw = q₀
    · rw [hW1 w hw hwq]
      exact le_of_lt (not_le.mp fun hc => hex ⟨w, hw, hwq, hc⟩)
    · rw [hW0 w hw hwq]
      exact hle w hw

private theorem log_bounds (h : Near φ K τ V) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ τ / 32) :
    -1 ≤ Real.log (1 - t ^ 2) ∧ Real.log (1 - t ^ 2) ≤ 0 := by
  have h1 := h.tau_le
  have h2 : t ^ 2 ≤ 1 / 2 := by nlinarith
  have h3 : (0 : ℝ) < 1 - t ^ 2 := by linarith
  refine ⟨le_trans ?_ (Real.one_sub_inv_le_log_of_pos h3),
    Real.log_nonpos h3.le (by nlinarith [sq_nonneg t])⟩
  have h4 : (1 - t ^ 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ h3 two_pos]
    linarith
  linarith

/-- A uniform bound of the energy on the tangent ball. -/
theorem energy_bounds (h : Near φ K τ V) (b : ℝ) (hb : 1 ≤ b) {T : Config g.X 3}
    {z : TangentCoords T} (hz : ∀ x, ‖z x‖ ≤ τ / 32) :
    -(∑ x, ∑ y, |K x y|) - (Fintype.card g.X : ℝ) ≤ energy φ K b V z ∧
      energy φ K b V z ≤ (∑ x, ∑ y, |K x y|) + 2 * (Fintype.card g.Y : ℝ) := by
  have h1 : |∑ x, ∑ y, K x y * inner ℝ (movingChart z x) (movingChart z y)| ≤
      ∑ x, ∑ y, |K x y| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans ?_)
    rw [h.graph_norm hz, h.graph_norm hz, one_mul]
  have h2 (Y : g.Y) :
      ‖(V Y : Amb 3) - hat (∑ x, g.Q φ Y x • movingChart z x)‖ ^ 2 / 2 ≤ (2 : ℝ) := by
    have hh (v : Amb 3) : ‖hat v‖ ≤ 1 := by
      rw [hat, norm_smul, norm_inv, norm_norm]
      exact inv_mul_le_one
    have h3 : ‖(V Y : Amb 3) - hat (∑ x, g.Q φ Y x • movingChart z x)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by
        rw [show ‖(V Y : Amb 3)‖ = 1 by simp]
        linarith [hh (∑ x, g.Q φ Y x • movingChart z x)])
    nlinarith [norm_nonneg ((V Y : Amb 3) - hat (∑ x, g.Q φ Y x • movingChart z x))]
  have h3 : ∑ Y, ‖(V Y : Amb 3) - hat (∑ x, g.Q φ Y x • movingChart z x)‖ ^ 2 / 2 ≤
      2 * (Fintype.card g.Y : ℝ) := by
    refine (Finset.sum_le_sum fun Y _ => h2 Y).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have h4 : 0 ≤ ∑ Y, ‖(V Y : Amb 3) - hat (∑ x, g.Q φ Y x • movingChart z x)‖ ^ 2 / 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  have h5 (x : g.X) := log_bounds h (norm_nonneg (z x)) (hz x)
  have h6 : -(Fintype.card g.X : ℝ) ≤ ∑ x, Real.log (1 - ‖z x‖ ^ 2) := by
    refine le_trans ?_ (Finset.sum_le_sum fun x _ => (h5 x).1)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg_one]
  have h7 : ∑ x, Real.log (1 - ‖z x‖ ^ 2) ≤ 0 := Finset.sum_nonpos fun x _ => (h5 x).2
  have h8 : -(Fintype.card g.X : ℝ) ≤ (∑ x, Real.log (1 - ‖z x‖ ^ 2)) / (2 * b) := by
    rw [le_div_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ Fintype.card g.X := Nat.cast_nonneg _
    nlinarith
  have h9 : (∑ x, Real.log (1 - ‖z x‖ ^ 2)) / (2 * b) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg h7 (by positivity)
  have h10 := abs_le.mp h1
  have h11 : 0 ≤ ∑ x, ∑ y, |K x y| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold energy
  constructor <;> linarith [h10.1, h10.2]

/-- How far the energy is lowered: more than its oscillation on the tangent ball. -/
noncomputable def depth (K : Matrix g.X g.X ℝ) : ℝ :=
  2 * (∑ x, ∑ y, |K x y|) + 2 * (Fintype.card g.Y : ℝ) + (Fintype.card g.X : ℝ)

theorem depth_nonneg : 0 ≤ depth K := by
  have : 0 ≤ ∑ x, ∑ y, |K x y| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold depth
  positivity

/-- A configuration of the tangent ball at which the energy is lowered by `depth` is a
minimum. -/
theorem isMinimum_lowered (h : Near φ K τ V) (b : ℝ) (hb : 1 ≤ b) {z₀ : TangentCoords h.pole}
    (hz₀ : ∀ x, ‖z₀ x‖ ≤ τ / 32) (q₀ : Config g.X 3)
    (hq₀ : ∀ x, (q₀ x : Amb 3) = movingChart z₀ x) :
    g.IsMinimum φ b τ K (lowered K q₀ (depth K)) V q₀ := by
  refine ⟨h.pole, fun _ => rfl, z₀, hz₀, hq₀, fun z hz => ?_⟩
  have hW₀ : g.W φ b (lowered K q₀ (depth K)) V z₀ = energy φ K b V z₀ - depth K := by
    rw [W_eq (φ := φ) (K := K) b _ V z₀ hq₀, lowered_self]
    ring
  have hW : g.W φ b (lowered K q₀ (depth K)) V z = energy φ K b V z +
      (lowered K q₀ (depth K) (h.config z hz) - spinQuadratic K (h.config z hz)) :=
    W_eq b _ V z fun _ => rfl
  rw [hW₀, hW]
  by_cases hq : h.config z hz = q₀
  · have he : z = z₀ := by
      funext x
      refine graph_injective (T := h.pole x) ?_
      exact (congrArg Subtype.val (congrFun hq x)).trans (hq₀ x)
    rw [hq, lowered_self, he]
    exact le_of_eq (by ring)
  · rw [lowered_of_ne _ hq, sub_self, add_zero]
    have h1 := (energy_bounds h b hb hz₀).2
    have h2 := (energy_bounds h b hb hz).1
    unfold depth
    linarith

/-- A family of minimisers on `chart (8 τ)` which takes a prescribed minimum at one field. -/
theorem exists_family (hφ : IsBump φ) (b Λ : ℝ) (hΛ : 0 ≤ Λ) (q₀ : Config g.X 3)
    (hclose : ∀ V : Config g.Y 3, V ∈ chart (8 * τ) → Near φ K τ V) (V₀ : Config g.Y 3)
    (hmin : g.IsMinimum φ b τ K (lowered K q₀ Λ) V₀ q₀) :
    ∃ Sstar, g.MinimumFamily φ b τ ⟨lowered K q₀ Λ, K⟩ Sstar ∧ Sstar V₀ = q₀ := by
  classical
  have hex (V : Config g.Y 3) (hV : V ∈ chart (8 * τ)) :
      ∃ S, g.IsMinimum φ b τ K (lowered K q₀ Λ) V S :=
    exists_minimum hφ b Λ hΛ q₀ (hclose V hV)
  let Sstar : Config g.Y 3 → Config g.X 3 := fun V =>
    if V = V₀ then q₀ else if hV : V ∈ chart (8 * τ) then Classical.choose (hex V hV)
      else fun _ => V 0
  refine ⟨Sstar, fun V hV => ?_, ite_eq_left rfl⟩
  by_cases h : V = V₀
  · have he : Sstar V = q₀ := ite_eq_left h
    rw [he, h]
    exact hmin
  · have he : Sstar V = Classical.choose (hex V hV) := by
      simp only [Sstar, ite_eq_right h, dite_eq_left hV]
    rw [he]
    exact Classical.choose_spec (hex V hV)

/-- The incoming energy satisfies the hypotheses of a step: they read the chart only. -/
theorem step_regular (hsym : ∀ x y, K x y = K y x) (hrow : ∀ x, ∑ y, K x y = 0)
    {τ b Λ : ℝ} (hτ : 0 < τ) (hb : 0 ≤ b) (q₀ : Config g.X 3) (hq₀ : q₀ ∉ chart τ) :
    StepRegular τ 1 b (fun _ => 1) 1 1 (lowered K q₀ Λ) K := by
  have heq : ∀ q ∈ chart τ, lowered K q₀ Λ q = spinQuadratic K q := fun q hq =>
    lowered_of_ne Λ fun h => hq₀ (h ▸ hq)
  have hext : Set.EqOn (normalizedExtension (lowered K q₀ Λ))
      (normalizedExtension (spinQuadratic (n := 3) K)) (ambientChart (chart τ)) := by
    rintro v ⟨hv, hc⟩
    unfold normalizedExtension
    rw [dite_eq_left hv, dite_eq_left hv]
    exact heq _ hc
  have hrot : ∀ a : Amb 3 ≃ₗᵢ[ℝ] Amb 3, ∀ q ∈ chart (n := 3) (R := g.fine) τ,
      rotConfig a q ∈ chart τ := by
    intro a q hq e
    have h : chord (rotConfig a q) e = chord q e := by
      unfold chord
      change ‖a (q e.1 : Amb 3) - a (q e.tip : Amb 3)‖ = _
      rw [← map_sub, a.norm_map]
    rw [h]
    exact hq e
  have hrem : ∀ q ∈ chart τ, remainder K (lowered K q₀ Λ) q = (fun _ => (0 : ℝ)) q := by
    intro q hq
    rw [remainder, heq q hq, sub_self]
  have hzero {m : ℕ} (q : Config g.X 3) (hq : q ∈ chart τ) (I : Fin m → g.X)
      (v : Fin m → Amb 3) : jet (remainder K (lowered K q₀ Λ)) q I v = 0 := by
    rw [GapChainPrediction.jet_congr hrem hq]
    unfold jet
    rw [GapChainPrediction.extension_zero]
    simp
  refine ⟨?_, fun a q hq => ?_, ?_, fun m _ _ I v _ q hq => ?_⟩
  · exact (CompactQuartic.quadratic_smooth K).congr hext
  · rw [heq q hq, heq _ (hrot a q hq), CompactQuartic.quadratic_invariant]
  · intro e x y v w
    have hc : (fun _ => e : Config g.X 3) ∈ chart τ := fun f => by
      simpa [chord] using hτ
    rw [GapChainPrediction.jet_congr heq hc]
    exact isScalarHessian_spinQuadratic K hsym hrow e x y v w
  · rw [hzero q hq, abs_zero]
    refine ⟨by positivity, fun q' hq' j l _ => ?_⟩
    rw [hzero q' hq', sub_zero, abs_zero]
    refine mul_nonneg (Real.exp_nonneg _) ?_
    split_ifs
    · exact zero_le_one
    · exact Real.rpow_nonneg hb _

end SigmaModel.DelMinimumPrediction
