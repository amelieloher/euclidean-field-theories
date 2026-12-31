module

public import SigmaModel.Proofs.Compact.Minimum.UniformCore

/-!
# The open ambient parameter domain and the joint graph, P2:L1033, L1053.
-/

public section

open scoped ENat

namespace SigmaModel.CompactMinimumTools

open Compact

noncomputable section

variable {n : ℕ} (g : Grid) (τ : ℝ)

@[expose] def parameterDomain : Set (CoarseArray g n) :=
  {p | ambientArray p ∈ ambientChart (chart (8 * τ)) ∧
    ∀ Y, 1 / 2 < ‖ambientArray p Y‖ ∧ ‖ambientArray p Y‖ < 2}

theorem parameterDomain_open : IsOpen (parameterDomain g (n := n) τ) := by
  have he : parameterDomain g (n := n) τ =
      ambientArray ⁻¹' ambientChart (chart (8 * τ)) ∩
        ⋂ Y : g.Y, {p : CoarseArray g n | 1 / 2 < ‖ambientArray p Y‖ ∧ ‖ambientArray p Y‖ < 2} := by
    ext p
    simp [parameterDomain]
  rw [he]
  apply IsOpen.inter
  · exact (isOpen_ambientChart (isOpen_chart _)).preimage ambientArray.continuous
  · apply isOpen_iInter_of_finite
    intro Y
    exact (isOpen_lt continuous_const
      (((continuous_apply Y).comp ambientArray.continuous).norm)).inter
      (isOpen_lt (((continuous_apply Y).comp ambientArray.continuous).norm) continuous_const)

theorem parameter_nonzero (p : CoarseArray g n) (hp : p ∈ parameterDomain g τ)
    (Y : g.Y) : ambientArray p Y ≠ 0 := by
  intro h
  have he := (hp.2 Y).1
  norm_num [h] at he

/-- The parameter normalization is the literal radial map, with its nonzero guard. -/
@[expose] def parameterSpin (p : CoarseArray g n) (hp : p ∈ parameterDomain g τ) :
    Config g.Y n := fun Y => unitSpin (ambientArray p Y) (parameter_nonzero g τ p hp Y)

theorem parameterSpin_mem (p : CoarseArray g n) (hp : p ∈ parameterDomain g τ) :
    parameterSpin g τ p hp ∈ chart (8 * τ) := by
  obtain ⟨h, hv⟩ := hp.1
  exact hv

theorem parameterSpin_eq (p : CoarseArray g n) (hp : p ∈ parameterDomain g τ) (Y : g.Y) :
    inputSpin g p Y = (parameterSpin g τ p hp Y : Amb n) := rfl

theorem parameter_encode_mem (V : Config g.Y n) (hV : V ∈ chart (8 * τ)) :
    flattenArray (fun Y => (V Y : Amb n)) ∈ parameterDomain g τ := by
  refine ⟨by rw [ambient_flatten]; exact chart_ambient_coe _ hV, ?_⟩
  intro Y
  rw [ambient_flatten]
  norm_num

theorem parameter_encode_spin (V : Config g.Y n) (hV : V ∈ chart (8 * τ)) :
    parameterSpin g τ (flattenArray (fun Y => (V Y : Amb n)))
      (parameter_encode_mem g τ V hV) = V := by
  funext Y
  apply Subtype.ext
  change hat (ambientArray (flattenArray (fun Y => (V Y : Amb n))) Y) = _
  rw [ambient_flatten, hat_coe]

/-- The nonvanishing, chart and length bounds needed at every point of the
implicit-function neighborhood. -/
structure JointPoint (φ : ℝ → ℝ) (I : Incoming g n) (u : JointArray g n) where
  V : Config g.Y n
  T : Config g.X n
  q : Config g.X n
  input_eq : ∀ Y, inputSpin g u.2 Y = (V Y : Amb n)
  pole_eq : ∀ x, pole g φ I.K u.2 x = (T x : Amb n)
  graph_eq : graphRead g φ I.K u = fun x => (q x : Amb n)
  coordinate_bound : ∀ x, ‖tangentArray T u.1 x‖ ≤ τ / 32
  chart_mem : q ∈ chart τ
  input_norm : ∀ Y, 1 / 2 ≤ ‖ambientArray u.2 Y‖ ∧ ‖ambientArray u.2 Y‖ ≤ 2
  unknown_norm : ∀ x, ‖ambientArray u.1 x‖ ≤ 1 / 4
  predict_norm : ∀ x, 1 / 2 ≤ ‖predicted g φ I.K u.2 x‖
  block_norm : ∀ Y, 1 / 2 ≤ ‖blockRead g φ I.K u Y‖ ∧ ‖blockRead g φ I.K u Y‖ ≤ 1

theorem block_mean_norm (φ : ℝ → ℝ) (q : Config g.X n)
    (hQ : ∀ Y x, 0 ≤ g.Q φ Y x) (hsum : ∀ Y, ∑ x, g.Q φ Y x = 1) (Y : g.Y) :
    ‖g.mean φ q Y‖ ≤ 1 := by
  unfold Grid.mean
  apply (norm_sum_le _ _).trans
  simpa only [norm_smul, Real.norm_of_nonneg (hQ Y _), norm_unitSpin, mul_one] using
    (le_of_eq (hsum Y))

theorem jointPoint_exists (φ : ℝ → ℝ) (I : Incoming g n) (r : ℝ) (_hr : 0 < r)
    (hτ : 0 < τ) (hτ1 : τ < 1) (hrad : (n : ℝ) * (2 * r) ≤ τ / 32)
    (hdom : g.CoordinateDomain (n := n) φ I.K τ)
    (hQ : ∀ Y x, 0 ≤ g.Q φ Y x) (hsum : ∀ Y, ∑ x, g.Q φ Y x = 1)
    (u : JointArray g n) (hp : u.2 ∈ parameterDomain g τ)
    (hz : u.1 ∈ Metric.closedBall 0 (2 * r))
    (T : Config g.X n) (hT : ∀ x, (T x : Amb n) =
      g.T φ I.K (parameterSpin g τ u.2 hp) x) :
    Nonempty (JointPoint g τ φ I u) := by
  let V := parameterSpin g τ u.2 hp
  have hV : V ∈ chart (8 * τ) := parameterSpin_mem g τ u.2 hp
  have hin := parameterSpin_eq g τ u.2 hp
  have ht : ∀ x, pole g φ I.K u.2 x = (T x : Amb n) :=
    fun x => (pole_eq g φ I.K u.2 V hin x).trans (hT x).symm
  have hraw (x : g.X) : ‖ambientArray u.1 x‖ ≤ τ / 32 :=
    (ambientArray_norm_le u.1 x).trans ((mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hz) (by positivity)).trans hrad)
  have hcoord (x : g.X) : ‖tangentArray T u.1 x‖ ≤ τ / 32 :=
    (SpinOutput.project_norm_le _ _).trans (hraw x)
  obtain ⟨q, hq, hqc, hm⟩ := (hdom V hV).2 T hT (tangentArray T u.1) hcoord
  have hgraph : graphRead g φ I.K u = fun x => (q x : Amb n) :=
    funext fun x => (graphRead_eq g φ I.K u T ht x).trans (hq x).symm
  refine ⟨⟨V, T, q, hin, ht, hgraph, hcoord, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro e
    exact (hqc e).trans (by linarith)
  · exact fun Y => ⟨(hp.2 Y).1.le, (hp.2 Y).2.le⟩
  · intro x
    exact (hraw x).trans (by linarith)
  · intro x
    rw [inputSpin_eq g φ I.K u.2 V hin]
    exact (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4).trans ((hdom V hV).1 x).le
  · intro Y
    rw [blockRead, hgraph, ← Grid.mean]
    exact ⟨(by norm_num : (1 / 2 : ℝ) ≤ 3 / 4).trans (hm Y).le,
      block_mean_norm g φ q hQ hsum Y⟩

theorem JointPoint.smooth {φ : ℝ → ℝ} {I : Incoming g n} {u : JointArray g n}
    (J : JointPoint g τ φ I u) (b : ℝ) (hτ : τ < 1)
    (hU : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (normalizedExtension I.U)
      (ambientChart (chart τ))) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (jointEnergy g φ I.K I.U b) u := by
  apply jointEnergy_smooth g φ I.K I.U b τ hU u
  · intro Y he
    have h := (J.input_norm Y).1
    norm_num [he] at h
  · intro x he
    have h := J.predict_norm x
    norm_num [he] at h
  · intro x
    rw [tangentPart_eq g φ I.K u J.T J.pole_eq]
    exact (J.coordinate_bound x).trans_lt (by linarith)
  · rw [J.graph_eq]
    exact chart_ambient_coe _ J.chart_mem
  · intro Y he
    have h := (J.block_norm Y).1
    norm_num [he] at h

end

end SigmaModel.CompactMinimumTools
