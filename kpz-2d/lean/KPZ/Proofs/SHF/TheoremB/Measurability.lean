module

public import KPZ.Defs.SHF.MeasureOps
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Joint measurability of the smoothed logarithm (for Theorem B(i))

`(ν, y) ↦ ∫⁻ ofReal (f y x) ν(dx)` is measurable on `Measure Plane × Plane` for every continuous
`f`, for **every** measure `ν` (no finiteness or s-finiteness). Hence `(ν, y) ↦ F_b(ν, y)` is
measurable (`measurable_measureHeight_uncurry`).

The proof approximates `f(y, x)` from below by `⨆_{m ≤ n} inf_{y' ∈ B(d_j, 1/(m+1))} f(y', x)`,
where `j = j_m(y)` is the first point of a dense sequence `d` within `1/(m+1)` of `y`. The
integral of the `n`-th approximation is a function of `ν` and of the finitely many indices
`j_0(y), …, j_n(y)`, which range over a countable set; monotone convergence finishes.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace KPZ.SHF.TheoremBProof

variable {f : Plane → Plane → ℝ}

/-- A dense sequence of the plane. -/
noncomputable def densePt : ℕ → Plane := TopologicalSpace.denseSeq Plane

theorem exists_densePt (m : ℕ) (y : Plane) : ∃ j, dist y (densePt j) ≤ 1 / ((m : ℝ) + 1) := by
  obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq Plane).exists_dist_lt y
    (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))
  exact ⟨j, hj.le⟩

open Classical in
/-- The index of the first point of the dense sequence within `1/(m+1)` of `y`. -/
noncomputable def cellIdx (m : ℕ) (y : Plane) : ℕ := Nat.find (exists_densePt m y)

theorem dist_cellIdx (m : ℕ) (y : Plane) : dist y (densePt (cellIdx m y)) ≤ 1 / ((m : ℝ) + 1) := by
  classical
  exact Nat.find_spec (exists_densePt m y)

theorem measurable_cellIdx (m : ℕ) : Measurable (cellIdx m) := by
  classical
  exact measurable_find (p := fun y j => dist y (densePt j) ≤ 1 / ((m : ℝ) + 1))
    (exists_densePt m) fun j => measurableSet_le (continuous_id.dist continuous_const).measurable
      measurable_const

/-- The lower envelope of `f(·, x)` on the ball `B(d_j, 1/(m+1))`. -/
noncomputable def lowEnv (f : Plane → Plane → ℝ) (m j : ℕ) (x : Plane) : ℝ :=
  sInf ((fun y' => f y' x) '' closedBall (densePt j) (1 / ((m : ℝ) + 1)))

theorem continuous_lowEnv (hf : Continuous (Function.uncurry f)) (m j : ℕ) :
    Continuous (lowEnv f m j) :=
  (isCompact_closedBall _ _).continuous_sInf (f := fun x y' => f y' x)
    (hf.comp continuous_swap)

theorem lowEnv_le (hf : Continuous (Function.uncurry f)) (m : ℕ) (y x : Plane) :
    lowEnv f m (cellIdx m y) x ≤ f y x := by
  have hK := isCompact_closedBall (densePt (cellIdx m y)) (1 / ((m : ℝ) + 1))
  have hc : Continuous fun y' => f y' x := hf.comp (continuous_id.prodMk continuous_const)
  exact csInf_le (hK.image hc).bddBelow ⟨y, by
    rw [mem_closedBall]; exact dist_cellIdx m y, rfl⟩

theorem tendsto_lowEnv (hf : Continuous (Function.uncurry f)) (y x : Plane) :
    Tendsto (fun m => lowEnv f m (cellIdx m y) x) atTop (𝓝 (f y x)) := by
  have hc : Continuous fun y' => f y' x := hf.comp (continuous_id.prodMk continuous_const)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuous_iff.1 hc y ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / δ)
  refine ⟨M, fun m hm => ?_⟩
  set K := closedBall (densePt (cellIdx m y)) (1 / ((m : ℝ) + 1))
  have hK : IsCompact K := isCompact_closedBall _ _
  have hne : (K.image fun y' => f y' x).Nonempty :=
    ⟨f y x, y, by rw [mem_closedBall]; exact dist_cellIdx m y, rfl⟩
  obtain ⟨y', hy', hy'eq⟩ := (hK.image hc).sInf_mem hne
  have hm' : (2 : ℝ) / δ < (m : ℝ) + 1 := by
    have : (M : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hdist : dist y' y < δ := by
    have h1 : dist y' (densePt (cellIdx m y)) ≤ 1 / ((m : ℝ) + 1) := hy'
    have h2 := dist_cellIdx m y
    have h3 : dist y' y ≤ 2 / ((m : ℝ) + 1) := by
      calc dist y' y ≤ dist y' (densePt (cellIdx m y)) + dist y (densePt (cellIdx m y)) :=
            dist_triangle_right _ _ _
        _ ≤ 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) := add_le_add h1 h2
        _ = 2 / ((m : ℝ) + 1) := by ring
    have h4 : 2 / ((m : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hδ] at hm'
      linarith
    linarith
  have := hδε y' hdist
  rw [lowEnv, ← hy'eq]
  exact this

/-- The `n`-th approximation from below. -/
noncomputable def approxBelow (f : Plane → Plane → ℝ) (n : ℕ) (y x : Plane) : ℝ≥0∞ :=
  ⨆ m : Fin (n + 1), ENNReal.ofReal (lowEnv f m (cellIdx m y) x)

theorem monotone_approxBelow (y x : Plane) : Monotone fun n => approxBelow f n y x := by
  refine monotone_nat_of_le_succ fun n => iSup_le fun m => ?_
  exact le_iSup (fun m' : Fin (n + 2) => ENNReal.ofReal (lowEnv f m' (cellIdx m' y) x))
    m.castSucc

theorem iSup_approxBelow (hf : Continuous (Function.uncurry f)) (y x : Plane) :
    ⨆ n, approxBelow f n y x = ENNReal.ofReal (f y x) := by
  refine le_antisymm (iSup_le fun n => iSup_le fun m => ?_) ?_
  · exact ENNReal.ofReal_le_ofReal (lowEnv_le hf m y x)
  · have ht := (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_lowEnv hf y x)
    refine le_of_tendsto (b := ⨆ n, approxBelow f n y x) ht (Eventually.of_forall fun m => ?_)
    refine le_trans ?_ (le_iSup _ m)
    exact le_iSup (fun m' : Fin (m + 1) => ENNReal.ofReal (lowEnv f m' (cellIdx m' y) x))
      (Fin.last m)

theorem measurable_lintegral_approxBelow (hf : Continuous (Function.uncurry f)) (n : ℕ) :
    Measurable fun p : Measure Plane × Plane => ∫⁻ x, approxBelow f n p.2 x ∂p.1 := by
  let Φ : Measure Plane × (Fin (n + 1) → ℕ) → ℝ≥0∞ := fun q =>
    ∫⁻ x, ⨆ m : Fin (n + 1), ENNReal.ofReal (lowEnv f m (q.2 m) x) ∂q.1
  have hΦ : Measurable Φ := by
    refine measurable_from_prod_countable_left fun c => ?_
    refine Measure.measurable_lintegral (f := fun x =>
      ⨆ m : Fin (n + 1), ENNReal.ofReal (lowEnv f m (c m) x)) ?_
    exact Measurable.iSup fun m => ENNReal.measurable_ofReal.comp
      (continuous_lowEnv hf m (c m)).measurable
  have hc : Measurable fun p : Measure Plane × Plane => (p.1, fun m : Fin (n + 1) => cellIdx m p.2) :=
    measurable_fst.prodMk (Measurable.of_eval fun m => (measurable_cellIdx m).comp measurable_snd)
  exact hΦ.comp hc

/-- `(ν, y) ↦ ∫⁻ ofReal (f y x) ν(dx)` is measurable for every continuous `f`. -/
public theorem measurable_lintegral_ofReal_uncurry (hf : Continuous (Function.uncurry f)) :
    Measurable fun p : Measure Plane × Plane => ∫⁻ x, ENNReal.ofReal (f p.2 x) ∂p.1 := by
  have heq : (fun p : Measure Plane × Plane => ∫⁻ x, ENNReal.ofReal (f p.2 x) ∂p.1) =
      fun p => ⨆ n, ∫⁻ x, approxBelow f n p.2 x ∂p.1 := by
    funext p
    simp_rw [← iSup_approxBelow hf p.2]
    refine lintegral_iSup (fun n => ?_) (fun n n' h x => monotone_approxBelow p.2 x h)
    exact Measurable.iSup fun m => ENNReal.measurable_ofReal.comp
      (continuous_lowEnv hf m _).measurable
  rw [heq]
  exact Measurable.iSup fun n => measurable_lintegral_approxBelow hf n

theorem continuous_heatKernel_uncurry (b : ℝ) :
    Continuous (Function.uncurry fun y x : Plane => heatKernel b (y - x)) := by
  unfold heatKernel
  fun_prop

/-- `(ν, y) ↦ ∫ p_b(y - x) ν(dx)` is measurable. -/
public theorem measurable_heatMass_uncurry (b : ℝ) :
    Measurable fun p : Measure Plane × Plane => heatMass b p.1 p.2 :=
  measurable_lintegral_ofReal_uncurry (continuous_heatKernel_uncurry b)

/-- `(ν, y) ↦ F_b(ν, y)` is measurable. -/
public theorem measurable_measureHeight_uncurry (b : ℝ) :
    Measurable fun p : Measure Plane × Plane => measureHeight b p.1 p.2 :=
  Real.measurable_log.comp (measurable_heatMass_uncurry b).ennreal_toReal

end KPZ.SHF.TheoremBProof
