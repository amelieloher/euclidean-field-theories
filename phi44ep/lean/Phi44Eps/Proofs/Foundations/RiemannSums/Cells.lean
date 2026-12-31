module

public import Phi44Eps.Defs.Core.Kernels
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Sums over the momenta of the torus as integrals of step functions

The unit torus `(ℝ/ℤ)³` is cut into the `N³` cells with the corners `k/N`, `k ∈ (ℤ/N)³`. `cellIndex N t` is the index of the cell of `t`, and
`gridPoint k = k/N mod 1` its corner. All cells have the volume `N⁻³`, so that a sum over the momenta is the integral of a step function
(`integral_cellIndex`, `integral_cellIndex_prod`), and the corner of the cell of `t` is at most `1/N` away from `t` (`norm_sub_gridPoint_le`). With
dominated convergence this gives the convergence of the Riemann sums of continuous functions with values in a Banach space (`tendsto_riemannSum_prod`).
-/

public section

open MeasureTheory Set Filter Finset
open scoped Topology ENNReal

namespace Phi44Eps.Proofs.RiemannSums

variable {N : ℕ} [NeZero N]

/-- The index of the cell `[j/N, (j+1)/N)` of a point of the unit circle. -/
noncomputable def cellIndexOne (N : ℕ) (t : UnitAddCircle) : ZMod N :=
  ((⌊(N : ℝ) * (AddCircle.equivIco 1 0 t : ℝ)⌋₊ : ℕ) : ZMod N)

/-- The index of the cell of a point of the unit torus. -/
noncomputable def cellIndex (N : ℕ) (t : UnitAddTorus (Fin 3)) : TorusSite N := fun i => cellIndexOne N (t i)

/-- The corner `k/N mod 1` of the cell of index `k`. -/
@[expose] noncomputable def gridPoint (k : TorusSite N) : UnitAddTorus (Fin 3) := fun i => ZMod.toAddCircle (k i)

theorem gridPoint_add (k l : TorusSite N) : gridPoint (k + l) = gridPoint k + gridPoint l := by
  funext i
  simp [gridPoint]

private theorem natCast_pos' : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)

private theorem floor_lt {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : ⌊(N : ℝ) * x⌋₊ < N := by
  have hN := natCast_pos' (N := N)
  rw [Nat.floor_lt (mul_nonneg hN.le hx.1)]
  nlinarith [hx.2]

omit [NeZero N] in
private theorem cellIndexOne_coe {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    cellIndexOne N (x : UnitAddCircle) = ((⌊(N : ℝ) * x⌋₊ : ℕ) : ZMod N) := by
  rw [cellIndexOne, AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := 0) (by simpa using hx)]

private theorem exists_rep (t : UnitAddCircle) : ∃ x ∈ Ico (0 : ℝ) 1, (x : UnitAddCircle) = t :=
  ⟨AddCircle.equivIco 1 0 t, by simpa using (AddCircle.equivIco 1 0 t).2, AddCircle.coe_equivIco⟩

private theorem cellIndexOne_coe_eq_iff {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (k : ZMod N) :
    cellIndexOne N (x : UnitAddCircle) = k ↔ x ∈ Ico ((k.val : ℝ) / N) (((k.val : ℝ) + 1) / N) := by
  have hN := natCast_pos' (N := N)
  have h1 : cellIndexOne N (x : UnitAddCircle) = k ↔ ⌊(N : ℝ) * x⌋₊ = k.val := by
    rw [cellIndexOne_coe hx]
    constructor
    · rintro rfl
      exact (ZMod.val_cast_of_lt (floor_lt hx)).symm
    · intro h
      rw [h, ZMod.natCast_zmod_val]
  rw [h1, Nat.floor_eq_iff (mul_nonneg hN.le hx.1), Set.mem_Ico, div_le_iff₀ hN, lt_div_iff₀ hN, mul_comm x]

omit [NeZero N] in
private theorem measurable_cellIndexOne : Measurable (cellIndexOne N) := by
  have h : Measurable fun t : UnitAddCircle => (AddCircle.equivIco 1 0 t : ℝ) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  exact measurable_from_top.comp (Nat.measurable_floor.comp (h.const_mul _))

private theorem volume_cellOne (k : ZMod N) : volume (cellIndexOne N ⁻¹' {k}) = (N : ℝ≥0∞)⁻¹ := by
  have hN := natCast_pos' (N := N)
  have hk : ((k.val : ℝ) + 1) / N ≤ 1 := by
    rw [div_le_one hN]
    exact_mod_cast ZMod.val_lt k
  have hm : MeasurableSet (cellIndexOne N ⁻¹' {k}) := measurable_cellIndexOne (measurableSet_singleton k)
  have hmp := AddCircle.measurePreserving_mk (1 : ℝ) 0
  rw [zero_add] at hmp
  rw [← hmp.measure_preimage hm.nullMeasurableSet, ← restrict_Ico_eq_restrict_Ioc,
    Measure.restrict_apply (hmp.measurable hm)]
  have hset : ((↑) : ℝ → UnitAddCircle) ⁻¹' (cellIndexOne N ⁻¹' {k}) ∩ Ico 0 1 = Ico ((k.val : ℝ) / N) (((k.val : ℝ) + 1) / N) := by
    ext x
    constructor
    · rintro ⟨h, hx⟩
      exact (cellIndexOne_coe_eq_iff hx k).mp h
    · intro h
      have hx : x ∈ Ico (0 : ℝ) 1 := ⟨le_trans (by positivity) h.1, h.2.trans_le hk⟩
      exact ⟨(cellIndexOne_coe_eq_iff hx k).mpr h, hx⟩
  rw [hset, Real.volume_Ico, ← sub_div, add_sub_cancel_left, one_div, ENNReal.ofReal_inv_of_pos hN, ENNReal.ofReal_natCast]

omit [NeZero N] in
private theorem preimage_cellIndex (k : TorusSite N) :
    cellIndex N ⁻¹' {k} = Set.univ.pi fun i => cellIndexOne N ⁻¹' {k i} := by
  ext t
  simp [cellIndex, funext_iff]

omit [NeZero N] in
private theorem measurableSet_cell (k : TorusSite N) : MeasurableSet (cellIndex N ⁻¹' {k}) := by
  rw [preimage_cellIndex]
  exact MeasurableSet.univ_pi fun i => measurable_cellIndexOne (measurableSet_singleton _)

private theorem volume_cell (k : TorusSite N) : volume (cellIndex N ⁻¹' {k}) = (N : ℝ≥0∞)⁻¹ ^ 3 := by
  rw [preimage_cellIndex, volume_pi_pi]
  simp [volume_cellOne]

/-! ### Step functions -/

section Step

variable {Ω ι E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [MeasurableSpace Ω] [NormedSpace ℝ E] in
private theorem step_eq (κ : Ω → ι) (G : ι → E) :
    (fun ω => G (κ ω)) = fun ω => ∑ k, (κ ⁻¹' {k}).indicator (fun _ => G k) ω := by
  classical
  funext ω
  simp [Set.indicator_apply]

omit [NormedSpace ℝ E] in
private theorem stronglyMeasurable_step {κ : Ω → ι} (hκ : ∀ k, MeasurableSet (κ ⁻¹' {k})) (G : ι → E) :
    StronglyMeasurable fun ω => G (κ ω) := by
  rw [step_eq]
  exact Finset.stronglyMeasurable_fun_sum _ fun k _ => stronglyMeasurable_const.indicator (hκ k)

private theorem integral_step [CompleteSpace E] [IsFiniteMeasure μ] {κ : Ω → ι} (hκ : ∀ k, MeasurableSet (κ ⁻¹' {k})) {c : ℝ}
    (hc : ∀ k, μ.real (κ ⁻¹' {k}) = c) (G : ι → E) : ∫ ω, G (κ ω) ∂μ = c • ∑ k, G k := by
  rw [step_eq, integral_finsetSum _ fun k _ => (integrable_const _).indicator (hκ k), Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [integral_indicator_const _ (hκ k), hc]

end Step

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem stronglyMeasurable_cellIndex (G : TorusSite N → E) : StronglyMeasurable fun t => G (cellIndex N t) :=
  stronglyMeasurable_step measurableSet_cell G

/-- A sum over the momenta is the integral of a step function. -/
theorem integral_cellIndex [CompleteSpace E] (G : TorusSite N → E) : ∫ t, G (cellIndex N t) = ((N : ℝ)⁻¹ ^ 3) • ∑ k, G k :=
  integral_step measurableSet_cell (fun k => by simp [measureReal_def, volume_cell]) G

omit [NeZero N] in
private theorem preimage_cellIndex_prod (k : TorusSite N × TorusSite N) :
    (fun t : UnitAddTorus (Fin 3) × UnitAddTorus (Fin 3) => (cellIndex N t.1, cellIndex N t.2)) ⁻¹' {k} =
      (cellIndex N ⁻¹' {k.1}) ×ˢ (cellIndex N ⁻¹' {k.2}) := by
  ext t
  simp [Prod.ext_iff]

omit [NeZero N] in
private theorem measurableSet_cell_prod (k : TorusSite N × TorusSite N) :
    MeasurableSet ((fun t : UnitAddTorus (Fin 3) × UnitAddTorus (Fin 3) => (cellIndex N t.1, cellIndex N t.2)) ⁻¹' {k}) := by
  rw [preimage_cellIndex_prod]
  exact (measurableSet_cell _).prod (measurableSet_cell _)

omit [NormedSpace ℝ E] in
theorem stronglyMeasurable_cellIndex_prod (G : TorusSite N × TorusSite N → E) :
    StronglyMeasurable fun t : UnitAddTorus (Fin 3) × UnitAddTorus (Fin 3) => G (cellIndex N t.1, cellIndex N t.2) :=
  stronglyMeasurable_step measurableSet_cell_prod G

/-- A sum over two momenta is the integral of a step function. -/
theorem integral_cellIndex_prod [CompleteSpace E] (G : TorusSite N × TorusSite N → E) :
    ∫ t : UnitAddTorus (Fin 3) × UnitAddTorus (Fin 3), G (cellIndex N t.1, cellIndex N t.2) = ((N : ℝ)⁻¹ ^ 6) • ∑ k, ∑ k', G (k, k') := by
  rw [← Fintype.sum_prod_type]
  refine integral_step (c := (N : ℝ)⁻¹ ^ 6) measurableSet_cell_prod (fun k => ?_) G
  rw [preimage_cellIndex_prod, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, volume_cell, volume_cell]
  simp [← pow_add]

/-! ### The distance to the corner -/

/-- The corner of the cell of `t` is at most `1/N` away from `t`. -/
theorem norm_sub_gridPoint_le (t : UnitAddTorus (Fin 3)) : ‖t - gridPoint (cellIndex N t)‖ ≤ (N : ℝ)⁻¹ := by
  have hN := natCast_pos' (N := N)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  obtain ⟨x, hx, hxt⟩ := exists_rep (t i)
  rw [Pi.sub_apply, gridPoint, cellIndex, ← hxt, cellIndexOne_coe hx, ZMod.toAddCircle_natCast, ← AddCircle.coe_sub]
  rw [UnitAddCircle.norm_eq]
  refine (round_le _ 0).trans ?_
  rw [Int.cast_zero, sub_zero]
  have h1 := Nat.floor_le (mul_nonneg hN.le hx.1)
  have h2 := Nat.lt_floor_add_one ((N : ℝ) * x)
  rw [abs_le, inv_eq_one_div]
  constructor
  · have : ((⌊(N : ℝ) * x⌋₊ : ℕ) : ℝ) / N ≤ x := (div_le_iff₀ hN).mpr (by linarith)
    have : 0 < 1 / (N : ℝ) := by positivity
    linarith
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN]
    linarith

/-- The corners of the cells of `t` converge to `t`. -/
theorem tendsto_gridPoint {Ns : ℕ → ℕ} [∀ i, NeZero (Ns i)] (hNs : Tendsto Ns atTop atTop) (t : UnitAddTorus (Fin 3)) :
    Tendsto (fun i => gridPoint (cellIndex (Ns i) t)) atTop (𝓝 t) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) (tendsto_inv_atTop_nhds_zero_nat.comp hNs)
  rw [norm_sub_rev]
  exact norm_sub_gridPoint_le t

/-! ### Continuous functions -/

/-- **Riemann sums of a continuous function on the product of two unit tori**, with values in a Banach space. -/
theorem tendsto_riemannSum_prod [CompleteSpace E] {G : UnitAddTorus (Fin 3) × UnitAddTorus (Fin 3) → E} (hG : Continuous G)
    {Ns : ℕ → ℕ} [∀ i, NeZero (Ns i)] (hNs : Tendsto Ns atTop atTop) :
    Tendsto (fun i => (((Ns i : ℕ) : ℝ)⁻¹ ^ 6) • ∑ k : TorusSite (Ns i), ∑ k' : TorusSite (Ns i), G (gridPoint k, gridPoint k')) atTop
      (𝓝 (∫ t, G t)) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  have h := tendsto_integral_of_dominated_convergence (μ := (volume : Measure (UnitAddTorus (Fin 3) × UnitAddTorus (Fin 3))))
    (F := fun i t => G (gridPoint (cellIndex (Ns i) t.1), gridPoint (cellIndex (Ns i) t.2))) (f := G) (fun _ => M)
    (fun i => (stronglyMeasurable_cellIndex_prod fun k => G (gridPoint k.1, gridPoint k.2)).aestronglyMeasurable)
    (integrable_const _) (fun i => Eventually.of_forall fun t => hM _ (Set.mem_univ _))
    (Eventually.of_forall fun t => (hG.tendsto t).comp ((tendsto_gridPoint hNs t.1).prodMk_nhds (tendsto_gridPoint hNs t.2)))
  refine h.congr fun i => ?_
  exact integral_cellIndex_prod (N := Ns i) fun k => G (gridPoint k.1, gridPoint k.2)

end Phi44Eps.Proofs.RiemannSums
