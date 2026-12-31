module

public import Phi44Eps.Defs.Core.Kernels
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Centred lattice cells

The midpoint rule at paper line 3654 uses the tiling by half-open cubes centred
at the points of the rescaled lattice. Each cube has volume r⁻³ and zero first
moment about its centre.
-/

open Filter MeasureTheory Set

namespace Phi44Eps.Proofs.LocalLimit

@[expose] public def cellInterval (r : ℝ) (n : ℤ) : Set ℝ :=
  Ico ((n - 1 / 2 : ℝ) / r) ((n + 1 / 2 : ℝ) / r)

@[expose] public def cell (r : ℝ) (x : Site) : Set Space :=
  WithLp.ofLp ⁻¹' (univ.pi fun i => cellInterval r (x i))

public theorem measurableSet_cell (r : ℝ) (x : Site) : MeasurableSet (cell r x) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage (PiLp.volume_preserving_ofLp _).measurable

private theorem mem_cell_iff {r : ℝ} (hr : 0 < r) {v : Space} {x : Site} :
    v ∈ cell r x ↔ ∀ i, ⌊r * v i + 1 / 2⌋ = x i := by
  simp only [cell, Set.mem_preimage, Set.mem_univ_pi, cellInterval, Set.mem_Ico, Int.floor_eq_iff]
  apply forall_congr'
  intro i
  rw [div_le_iff₀ hr, lt_div_iff₀ hr]
  constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2, mul_comm r (v i)]

public theorem iUnion_cell {r : ℝ} (hr : 0 < r) : ⋃ x, cell r x = univ := by
  apply eq_univ_of_forall
  intro v
  exact mem_iUnion.mpr ⟨fun i => ⌊r * v i + 1 / 2⌋, (mem_cell_iff hr).mpr fun _ => rfl⟩

public theorem disjoint_cell {r : ℝ} (hr : 0 < r) : Pairwise (fun x y => Disjoint (cell r x) (cell r y)) := by
  intro x y hxy
  refine disjoint_left.2 fun v hx hy => hxy (funext fun i => ?_)
  rw [← (mem_cell_iff hr).mp hx i, (mem_cell_iff hr).mp hy i]

public theorem scaledSite_apply (r : ℝ) (x : Site) (i : Fin 3) : scaledSite r x i = (x i : ℝ) / r := by
  simp only [scaledSite, siteToSpace, PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

public theorem norm_mem_cell {r : ℝ} (hr : 0 < r) {x : Site} {v : Space} (hv : v ∈ cell r x) :
    ‖v - scaledSite r x‖ ≤ r⁻¹ := by
  have hc : ∀ i : Fin 3, |v i - scaledSite r x i| ≤ r⁻¹ / 2 := by
    intro i
    have hi := (Set.mem_univ_pi.mp hv) i
    change (↑(x i) - 1 / 2) / r ≤ v i ∧ v i < (↑(x i) + 1 / 2) / r at hi
    rw [scaledSite_apply, abs_le]
    constructor <;> linarith only [hi.1, hi.2, sub_div (x i : ℝ) (1 / 2) r,
      add_div (x i : ℝ) (1 / 2) r, show (1 / 2 : ℝ) / r = r⁻¹ / 2 by ring]
  refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply]
  have h (i : Fin 3) : (v i - scaledSite r x i) ^ 2 ≤ (r⁻¹ / 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
  nlinarith only [h 0, h 1, h 2, sq_nonneg r⁻¹]

private theorem volume_cellInterval (r : ℝ) (n : ℤ) :
    volume (cellInterval r n) = ENNReal.ofReal r⁻¹ := by
  rw [cellInterval, Real.volume_Ico]
  congr 1
  ring

public theorem volume_cell {r : ℝ} (hr : 0 < r) (x : Site) :
    volume (cell r x) = ENNReal.ofReal (r⁻¹ ^ 3) := by
  unfold cell
  have hm : MeasurableSet (univ.pi fun i => cellInterval r (x i)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  rw [(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hm.nullMeasurableSet, volume_pi, Measure.pi_pi]
  simp only [volume_cellInterval r, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (by positivity : 0 ≤ r⁻¹)]

private theorem integral_cellInterval_center {r : ℝ} (hr : 0 < r) (n : ℤ) :
    ∫ t in cellInterval r n, (t - (n : ℝ) / r) = 0 := by
  let a := ((n : ℝ) - 1 / 2) / r
  let b := ((n : ℝ) + 1 / 2) / r
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hr.le
  change ∫ t in Ico a b, (t - (n : ℝ) / r) = 0
  have hci : Continuous (fun t : ℝ => t) := continuous_id
  rw [setIntegral_congr_set (Ico_ae_eq_Ioc : Ico a b =ᵐ[volume] Ioc a b),
    ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_sub (hci.intervalIntegrable a b) (continuous_const.intervalIntegrable a b),
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  dsimp only [a, b]
  ring

private theorem integral_cell_coord {r : ℝ} (hr : 0 < r) (x : Site) (i : Fin 3) :
    ∫ v in cell r x, (v i - scaledSite r x i) = 0 := by
  classical
  let box := univ.pi fun j => cellInterval r (x j)
  let μ (j : Fin 3) := (volume : Measure ℝ).restrict (cellInterval r (x j))
  have hb : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hp := (PiLp.volume_preserving_ofLp (Fin 3)).restrict_preimage hb
  have he : MeasurableEmbedding (@WithLp.ofLp 2 (Fin 3 → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
  have hm : volume.restrict box = Measure.pi μ := by rw [volume_pi, Measure.restrict_pi_pi]
  change ∫ v, (WithLp.ofLp v i - scaledSite r x i) ∂volume.restrict (WithLp.ofLp ⁻¹' box) = 0
  rw [hp.integral_comp he (fun w : Fin 3 → ℝ => w i - scaledSite r x i), hm, scaledSite_apply]
  have hf : Continuous (fun t : ℝ => t - (x i : ℝ) / r) := by fun_prop
  rw [← integral_map (μ := Measure.pi μ) (φ := fun w : Fin 3 → ℝ => w i)
      (f := fun t : ℝ => t - (x i : ℝ) / r) (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable,
    Measure.pi_map_eval, integral_smul_measure]
  change _ • (∫ t in cellInterval r (x i), (t - (x i : ℝ) / r)) = _
  rw [integral_cellInterval_center hr, smul_zero]

public theorem integral_cell_linear {r : ℝ} (hr : 0 < r) (x : Site) (F : Space →L[ℝ] ℝ) :
    ∫ v in cell r x, F (v - scaledSite r x) = 0 := by
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have he (v : Space) : F (v - scaledSite r x) =
      ∑ i, (v i - scaledSite r x i) * F (e i) := by
    conv_lhs => rw [← e.sum_repr (v - scaledSite r x), map_sum]
    simp only [e, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      PiLp.sub_apply, map_smul, smul_eq_mul]
  simp_rw [he]
  have hi (i : Fin 3) : IntegrableOn (fun v : Space => (v i - scaledSite r x i) * F (e i)) (cell r x) := by
    have hc : Continuous (fun v : Space => (v i - scaledSite r x i) * F (e i)) := by fun_prop
    refine (hc.continuousOn.integrableOn_compact (isCompact_closedBall (x := scaledSite r x) (r := r⁻¹))).mono_set ?_
    exact fun v hv => Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact norm_mem_cell hr hv)
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_mul_const, integral_cell_coord hr, zero_mul, Finset.sum_const_zero]

end Phi44Eps.Proofs.LocalLimit
