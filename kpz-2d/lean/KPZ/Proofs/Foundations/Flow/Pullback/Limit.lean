module

public import KPZ.Proofs.Foundations.Flow.Pullback.Blocks
import KPZ.Proofs.Foundations.Flow.Tools
import KPZ.Proofs.Foundations.Locality.Series
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Uniform convergence of the centred pullbacks

At each terminal time the centered heights started one unit
further back have summable successive uniform differences.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.Foundations.Pullback

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem finite_bound_sum {M q : ℝ≥0∞} (hM : M < ⊤) (hq : q < 1)
    {B : ℕ → Ω → ℝ≥0∞} (hB : ∀ n, Measurable (B n))
    (hE : ∀ n, (∫⁻ ω, B n ω ∂P) ≤ M * q ^ n) :
    ∀ᵐ ω ∂P, (∑' n, B n ω) ≠ ⊤ := by
  apply (ae_lt_top (Measurable.tsum hB) ?_).mono fun _ h => h.ne
  rw [lintegral_tsum fun n => (hB n).aemeasurable]
  apply ne_of_lt
  refine (ENNReal.tsum_le_tsum hE).trans_lt ?_
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top hM (tsum_geometric_lt_top.mpr hq)

theorem compare_earlier (h1 : FlowBasic.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {u w a t : ℝ} (hu : u ≤ a) (hw : w ≤ a) (hat : a ≤ t)
    {B : Ω → ℝ≥0∞}
    (hB : ∀ᵐ ω ∂P, ∀ f g : Height, IsPeriodic l f → IsPeriodic l g →
      ENNReal.ofReal (osc (flow η d v ξ a t f ω - flow η d v ξ a t g ω)) ≤ B ω) :
    ∀ᵐ ω ∂P, ∀ x, ENNReal.ofReal
      |center l (flow η d v ξ u t 0 ω) x - center l (flow η d v ξ w t 0 ω) x| ≤ B ω := by
  have hl := lt_of_lt_of_le (ENNReal.ofReal_pos.2 hd) hdl
  have Fu := h1 η d v l hd hv hdl hlt Ω P ξ hξ u a hu
  have Fw := h1 η d v l hd hv hdl hlt Ω P ξ hξ w a hw
  have Ft := h1 η d v l hd hv hdl hlt Ω P ξ hξ a t hat
  filter_upwards [hB, Fu.2.2.1, Fw.2.2.1, Fu.2.2.2.2.1 t hat, Fw.2.2.2.2.1 t hat, Ft.2.2.1]
    with ω hBω hpu hpw heu hew hpt x
  have h0 := periodic_zero l
  have hfu := (hpu 0 h0).1
  have hfw := (hpw 0 h0).1
  rw [← heu 0 h0, ← hew 0 h0]
  exact (ENNReal.ofReal_le_ofReal (centered_diff_le hl hlt
    (hpt _ hfu).1 (hpt _ hfw).1 x)).trans (hBω _ _ hfu hfw)

theorem abs_le_toReal {r : ℝ} {b : ℝ≥0∞} (hb : b ≠ ⊤)
    (hr : ENNReal.ofReal |r| ≤ b) : |r| ≤ b.toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hb).mp hr

private theorem uniform_of_bounded_differences {X : ℕ → Height}
    (hp : ∀ n, IsPeriodic l (X n)) (hl : 0 < l) (hlt : l < ⊤) {B : ℕ → ℝ≥0∞}
    (hB : (∑' n, B n) ≠ ⊤)
    (hstep : ∀ n x, ENNReal.ofReal |X n x - X (n + 1) x| ≤ B n) :
    ∃ Z : Height, TendstoUniformly (fun n => (X n : Plane → ℝ)) Z atTop := by
  have hb (n : ℕ) := ((heightBasics l hl hlt).2.2.2.2.1 (X n) (hp n)).1
  choose C hC using hb
  let Y (n : ℕ) : BoundedContinuousFunction Plane ℝ := BoundedContinuousFunction.mkOfBound (X n) (C n + C n)
    (fun x y => (dist_triangle (X n x) 0 (X n y)).trans (by
      rw [Real.dist_eq, sub_zero, dist_comm (0 : ℝ), Real.dist_eq, sub_zero]
      exact add_le_add (hC n x) (hC n y)))
  have hc : CauchySeq Y := cauchySeq_of_dist_le_of_summable (f := Y) (fun n => (B n).toReal)
    (fun n => (BoundedContinuousFunction.dist_le ENNReal.toReal_nonneg).mpr (fun x => by
      change dist (X n x) (X (n + 1) x) ≤ _
      rw [Real.dist_eq]
      exact abs_le_toReal (ENNReal.ne_top_of_tsum_ne_top hB n) (hstep n x)))
    (ENNReal.summable_toReal hB)
  obtain ⟨Z, hZ⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨Z.toContinuousMap, BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hZ⟩

theorem uniform_tendsto {X : ℕ → Height} {Z : Height}
    (h : TendstoUniformly (fun n => (X n : Plane → ℝ)) Z atTop) :
    Tendsto X atTop (𝓝 Z) :=
  ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
    fun _ _ => h.tendstoUniformlyOn

omit [MeasurableSpace Ω] in
private theorem measurable_limit {m : MeasurableSpace Ω}
    {X : ℕ → Ω → Height} (hX : ∀ n, Measurable[m] (X n)) :
    ∃ Z : Ω → Height, Measurable[m] Z ∧
      ∀ ω, (∃ h : Height, Tendsto (fun n => X n ω) atTop (𝓝 h)) →
        Tendsto (fun n => X n ω) atTop (𝓝 (Z ω)) := by
  classical
  let _ : MeasurableSpace Ω := m
  let S : Set Ω := {ω | ∃ h : Height, Tendsto (fun n => X n ω) atTop (𝓝 h)}
  have hS : MeasurableSet S := measurableSet_exists_tendsto hX
  let Z (ω : Ω) : Height := if h : ω ∈ S then h.choose else 0
  have hZ (ω : Ω) (h : ω ∈ S) : Tendsto (fun n => X n ω) atTop (𝓝 (Z ω)) := by
    simpa only [Z, dite_eq_left h] using h.choose_spec
  refine ⟨Z, ?_, hZ⟩
  apply measurable_of_tendsto_metrizable (f := fun n => S.piecewise (X n) (fun _ => 0))
    (fun n => (hX n).piecewise hS measurable_const)
  apply tendsto_pi_nhds.mpr
  intro ω
  by_cases h : ω ∈ S
  · simpa only [piecewise_eq_of_mem S _ _ h] using hZ ω h
  · simpa only [piecewise_eq_of_notMem S _ _ h, Z, dite_eq_right h] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Height)) atTop (𝓝 0))

/-- The pullback starting time for the approximation of index n at time t. -/
@[expose] def startTime (t : ℝ) (n : ℕ) : ℝ := t - (n : ℝ) - 1

theorem startTime_le (t : ℝ) (n : ℕ) : startTime t n ≤ t := by
  unfold startTime
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- The centred height started from zero at the pullback starting time. -/
@[expose] def approx (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ)
    (t : ℝ) (n : ℕ) (ω : Ω) : Height :=
  center l (flow η d v ξ (startTime t n) t 0 ω)

theorem centered_flow_measurable (h1 : FlowBasic.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {s t : ℝ} (hst : s ≤ t)
    {H : Ω → Height} (hH : Measurable H) :
    Measurable (fun ω => center l (flow η d v ξ s t (H ω) ω)) := by
  let F : Height × Ω → Height := fun p => flow η d v ξ s t p.1 p.2
  have hc : Measurable (center l) :=
    (heightBasics l (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hd) hdl) hlt).2.1.measurable
  have hf : Measurable F := (h1 η d v l hd hv hdl hlt Ω P ξ hξ s t hst).1
  change Measurable (center l ∘ F ∘ (fun ω => (H ω, ω)))
  exact hc.comp (hf.comp (hH.prodMk measurable_id))

theorem approx_measurable (h1 : FlowBasic.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (t : ℝ) (n : ℕ) :
    Measurable (approx η d v ξ t n) := by
  unfold approx
  apply centered_flow_measurable h1 hd hv hdl hlt hξ (startTime_le t n)
    (H := fun _ => 0) measurable_const

private theorem approx_past (h1 : FlowBasic.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (t : ℝ) (n : ℕ) :
    ∃ X : Ω → Height, Measurable[noiseSigma ξ (Iic t ×ˢ univ)] X ∧
      approx η d v ξ t n =ᵐ[P] X := by
  obtain ⟨Ψ, hΨ, hEq⟩ := (h1 η d v l hd hv hdl hlt Ω P ξ hξ _ _ (startTime_le t n)).2.1
  have hc := (heightBasics l (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hd) hdl) hlt).2.1.measurable
  refine ⟨fun ω => center l (Ψ ((t, 0), ω)), slab_to_past (hc.comp
    (hΨ.comp (measurable_const.prodMk measurable_id))), ?_⟩
  filter_upwards [hEq t ⟨startTime_le _ _, le_rfl⟩] with ω hw
  exact congrArg (center l) (hw 0 (periodic_zero l))

theorem pullback_limit (h1 : FlowBasic.Stmt) (h2 : FlowSmoothing.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (t : ℝ) :
    ∃ Z : Ω → Height, Measurable[noiseSigma ξ (Iic t ×ˢ univ)] Z ∧
      (∀ᵐ ω ∂P, IsPeriodic l (Z ω) ∧ cellMean l (Z ω) = 0 ∧
        TendstoUniformly (fun n => (approx η d v ξ t n ω : Plane → ℝ)) (Z ω) atTop) := by
  have hl := lt_of_lt_of_le (ENNReal.ofReal_pos.2 hd) hdl
  obtain ⟨M, q, hM, hq, hblocks⟩ := shared_blocks (η := η) h1 h2 hd hv hdl hlt hξ
  have hb (n : ℕ) := hblocks (startTime t n) n
  have ht (n : ℕ) : startTime t n + (n : ℝ) + 1 = t := by unfold startTime; ring
  simp_rw [ht] at hb
  choose B hB hE hbound using hb
  have hsum := finite_bound_sum hM hq (fun n => slab_measurable hξ.toIsWhiteNoise (hB n)) hE
  have hstep (n : ℕ) := compare_earlier (η := η) h1 hd hv hdl hlt hξ
    (u := startTime t n) (w := startTime t (n + 1)) le_rfl
    (by unfold startTime; push_cast; linarith) (startTime_le t n) (hbound n)
  have hper (n : ℕ) : ∀ᵐ ω ∂P, IsPeriodic l (approx η d v ξ t n ω) :=
    ((h1 η d v l hd hv hdl hlt Ω P ξ hξ _ _ (startTime_le t n)).2.2.1).mono
      fun _ hω => periodic_center (hω _ (periodic_zero l)).1
  choose X hX hEq using approx_past (η := η) h1 hd hv hdl hlt hξ t
  obtain ⟨Z, hZ, hZlim⟩ := measurable_limit hX
  refine ⟨Z, hZ, ?_⟩
  filter_upwards [hsum, ae_all_iff.mpr hstep, ae_all_iff.mpr hper, ae_all_iff.mpr hEq]
    with ω hs hst hp he
  obtain ⟨U, hU⟩ := uniform_of_bounded_differences hp hl hlt hs hst
  have hXlim : Tendsto (fun n => X n ω) atTop (𝓝 U) := by
    simp_rw [← he]
    exact uniform_tendsto hU
  have hZU : Z ω = U := tendsto_nhds_unique (hZlim ω ⟨U, hXlim⟩) hXlim
  rw [hZU]
  refine ⟨?_, ?_, hU⟩
  · intro a ha x
    exact tendsto_nhds_unique
      ((hU.tendsto_at (x + a)).congr (fun n => hp n a ha x)) (hU.tendsto_at x)
  · have hm := ((heightBasics l hl hlt).1.tendsto U).comp (uniform_tendsto hU)
    exact tendsto_nhds_unique (hm.congr (fun n => mean_center hl hlt _)) tendsto_const_nhds

end KPZ.Foundations.Pullback
