module

public import SigmaModel.Proofs.Field.Paths.Cells
public import SigmaModel.Proofs.Bg.Paths.Fourier.Dyadic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Weighted square norms and cancellation for `FieldCutoffPaths` (L8287–L8295). -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.FieldPaths

open Bg Bg.DyadicNegativeSobolev Bg.PeriodicFourier

@[expose] noncomputable def spatialStep {V : Type*} [AddCommMonoid V]
    (a : Amb 2) (L : ℝ) (l : ℕ) (v : CellIndex l → V) (x : Amb 2) : V :=
  ∑ i, (dyadicCell a L l i).indicator (fun _ => v i) x

theorem spatialStep_of_mem {V : Type*} [AddCommMonoid V] {a : Amb 2} {L : ℝ}
    (hL : 0 < L) {l : ℕ} (v : CellIndex l → V) {x : Amb 2} {i : CellIndex l}
    (hi : x ∈ dyadicCell a L l i) : spatialStep a L l v x = v i := by
  classical
  unfold spatialStep
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem hi _
  · intro j _ hj
    exact indicator_of_notMem (fun hx => disjoint_left.mp (cell_disjoint a L hL l hj) hx hi) _
  · simp

theorem spatialStep_off_square {V : Type*} [AddCommMonoid V] {a : Amb 2} {L : ℝ}
    (hL : 0 < L) {l : ℕ} (v : CellIndex l → V) {x : Amb 2}
    (hx : x ∉ fourierSquare a L) : spatialStep a L l v x = 0 := by
  unfold spatialStep
  exact Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun hi => hx (cell_subset hL i hi)) _

theorem spatialStep_memLp {V : Type*} [NormedAddCommGroup V] {a : Amb 2} {L : ℝ}
    (hL : 0 < L) {l : ℕ} (v : CellIndex l → V) :
    MemLp (spatialStep a L l v) 2 (fourierSquareMeasure a L) := by
  let := squareMeasure_probability a L hL
  exact memLp_finsetSum _ fun i _ => (memLp_const _).indicator (cell_measurable a L l i)

theorem spatialStep_norm_sq {V : Type*} [NormedAddCommGroup V] {a : Amb 2} {L : ℝ}
    (hL : 0 < L) {l : ℕ} (v : CellIndex l → V) :
    ‖(spatialStep_memLp (a := a) hL v).toLp _‖ₑ ^ 2 =
      ∑ i, fourierSquareMeasure a L (dyadicCell a L l i) * ‖v i‖ₑ ^ 2 := by
  let μ := fourierSquareMeasure a L
  let u := spatialStep a L l v
  rw [Lp.enorm_toLp, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)
    (spatialStep_memLp (a := a) hL v).aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] using
    (show eLpNorm' u 2 μ ^ (2 : ℝ) = _ from by
      rw [← lintegral_rpow_enorm_eq_rpow_eLpNorm' (by norm_num)]
      have he (x : Amb 2) : ‖u x‖ₑ ^ (2 : ℝ) = ∑ i : CellIndex l,
          (dyadicCell a L l i).indicator (fun _ => ‖v i‖ₑ ^ (2 : ℝ)) x := by
        dsimp only [u]
        by_cases hx : x ∈ fourierSquare a L
        · rw [← cell_iUnion a L hL l] at hx
          obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          rw [spatialStep_of_mem hL v hi]
          symm
          classical
          rw [Finset.sum_eq_single i]
          · exact indicator_of_mem hi _
          · intro j _ hj
            exact indicator_of_notMem (fun hx =>
              disjoint_left.mp (cell_disjoint a L hL l hj) hx hi) _
          · simp
        · rw [spatialStep_off_square hL v hx, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
          exact (Finset.sum_eq_zero fun i _ =>
            indicator_of_notMem (fun hi => hx (cell_subset hL i hi)) _).symm
      simp_rw [he]
      rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (cell_measurable a L l i))]
      simp_rw [lintegral_indicator_const (cell_measurable a L l _), mul_comm,
        ENNReal.rpow_ofNat, μ])

theorem square_cell_mass_sum (a : Amb 2) {L : ℝ} (hL : 0 < L) (l : ℕ) :
    ∑ i : CellIndex l, fourierSquareMeasure a L (dyadicCell a L l i) = 1 := by
  let μ := fourierSquareMeasure a L
  let := squareMeasure_probability a L hL
  have hm : μ (fourierSquare a L) = 1 := by
    have hμ : μ Set.univ = 1 := measure_univ
    simpa [μ, fourierSquareMeasure, Measure.restrict_apply_univ,
      Measure.restrict_apply (cell_measurable a L 0 (fun _ => 0)), fourierSquare] using hμ
  change ∑ i : CellIndex l, μ (dyadicCell a L l i) = 1
  calc
    _ = ∑' i : CellIndex l, μ (dyadicCell a L l i) := by rw [tsum_fintype]
    _ = _ := by
      rw [← measure_iUnion (cell_disjoint a L hL l) (cell_measurable a L l),
        cell_iUnion a L hL l, hm]

theorem norm_step_path {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V]
    (P : Measure Ω) {a : Amb 2} {L : ℝ} (hL : 0 < L) {l : ℕ} {T : ℝ}
    (Y : CellIndex l → Ω → C(Icc 0 T, V)) (Z : Ω → C(Icc 0 T, Lp V 2 (fourierSquareMeasure a L)))
    (hY : ∀ i, AEStronglyMeasurable (Y i) P)
    (hZ : ∀ o t, Z o t = (spatialStep_memLp hL (fun i => Y i o t)).toLp _) (B : ℝ≥0∞)
    (hb : ∀ i, (∫⁻ o, ‖Y i o‖ₑ ^ 2 ∂P) ≤ B) :
    (∫⁻ o, ‖Z o‖ₑ ^ 2 ∂P) ≤ B := by
  let μ := fourierSquareMeasure a L
  let : IsProbabilityMeasure μ := squareMeasure_probability a L hL
  have hbnd (o : Ω) : ‖Z o‖ₑ ^ 2 ≤ ∑ i, μ (dyadicCell a L l i) * ‖Y i o‖ₑ ^ 2 := by
    let S := ∑ i, μ (dyadicCell a L l i) * ‖Y i o‖ₑ ^ 2
    have hS : S ≠ ∞ := ENNReal.sum_ne_top.mpr fun i _ => ENNReal.mul_ne_top
      (measure_ne_top (μ := μ) _) (by simp)
    let C := Real.sqrt S.toReal
    have hC : ENNReal.ofReal C ^ 2 = S := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hS]
    have hnorm : ‖Z o‖ ≤ C := (ContinuousMap.norm_le (Z o) (Real.sqrt_nonneg _)).2 fun t => by
      suffices ‖Z o t‖ₑ ^ 2 ≤ S by
        rw [← ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _), ofReal_norm]
        exact (ENNReal.pow_le_pow_left_iff (by decide : 2 ≠ 0)).mp (hC.symm ▸ this)
      rw [hZ, spatialStep_norm_sq hL]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := ENNReal.ofReal_le_ofReal ((Y i o).norm_coe_le_norm t)
      rw [ofReal_norm, ofReal_norm] at hi
      gcongr
    change ‖Z o‖ₑ ^ 2 ≤ S
    rw [← hC, ← ofReal_norm]
    gcongr
  refine (lintegral_mono hbnd).trans ?_
  rw [lintegral_finsetSum' _ (fun i _ => ((hY i).enorm.pow_const 2).const_mul _)]
  simp_rw [lintegral_const_mul'' _ ((hY _).enorm.pow_const 2)]
  refine (Finset.sum_le_sum fun i _ => mul_le_mul' le_rfl (hb i)).trans_eq ?_
  rw [← Finset.sum_mul, square_cell_mass_sum a hL, one_mul]


open Classical in
theorem spatialStep_cancellation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {a : Amb 2} {L : ℝ} (hL : 0 < L) {l : ℕ}
    (v : CellIndex l → V) (w : CellIndex (l + 1) → V)
    (he : ∀ i, v i = ∑ j ∈ Finset.univ.filter (fun j => cellParent j = i),
      (cellSide L (l + 1) ^ 2 / cellSide L l ^ 2) • w j) :
    ∀ i : CellIndex l, (∫ x in dyadicCell a L l i,
      spatialStep a L (l + 1) w x - spatialStep a L l v x) = 0 := by
  intro i
  let I := Finset.univ.filter (fun j => cellParent j = i)
  have hvol (q : ℕ) (j : CellIndex q) :
      volume.real (dyadicCell a L q j) = cellSide L q ^ 2 := by
    rw [measureReal_def, cell_volume a hL, ENNReal.toReal_ofReal (by positivity)]
  have hpair : Set.Pairwise (↑I)
      (fun j k => Disjoint (dyadicCell a L (l + 1) j) (dyadicCell a L (l + 1) k)) :=
    fun j _ k _ hjk => cell_disjoint a L hL (l + 1) hjk
  rw [← cell_partition_parent a hL i, integral_biUnion_finset I
    (fun j _ => cell_measurable a L (l + 1) j) hpair]
  · calc
      _ = ∑ j ∈ I, cellSide L (l + 1) ^ 2 • (w j - v i) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← hvol]
        have hparent : cellParent j = i := (Finset.mem_filter.mp hj).2
        rw [← setIntegral_const]
        exact setIntegral_congr_fun (cell_measurable a L (l + 1) j) fun x hx => by
          rw [spatialStep_of_mem hL w hx, spatialStep_of_mem hL v
            (hparent ▸ cell_subset_parent a hL j hx)]
      _ = 0 := by
        have hmass := congrArg (fun S : Set (Amb 2) => (volume : Measure (Amb 2)) S)
          (cell_partition_parent a hL i)
        rw [measure_biUnion_finset hpair (fun j _ => cell_measurable a L (l + 1) j)] at hmass
        simp only [cell_volume a hL, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
          at hmass
        have hmass := congrArg ENNReal.toReal hmass
        rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          ENNReal.toReal_ofReal (sq_nonneg _)] at hmass
        rw [show (∑ j ∈ I, cellSide L (l + 1) ^ 2 • (w j - v i)) =
            (∑ j ∈ I, cellSide L (l + 1) ^ 2 • w j) -
              (∑ j ∈ I, cellSide L (l + 1) ^ 2) • v i by
            simp_rw [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul],
          hmass, he i, Finset.smul_sum]
        have hcoeff : cellSide L l ^ 2 * (cellSide L (l + 1) ^ 2 / cellSide L l ^ 2) =
            cellSide L (l + 1) ^ 2 := by field_simp [(cellSide_pos hL l).ne']
        simp only [smul_smul, hcoeff, I, sub_self]
  · intro j hj
    have hparent : cellParent j = i := (Finset.mem_filter.mp hj).2
    have hfin : volume (dyadicCell a L (l + 1) j) < ∞ := by
      rw [cell_volume a hL]; exact ENNReal.ofReal_lt_top
    refine (integrableOn_const (C := w j - v i) hfin.ne).congr_fun ?_
      (cell_measurable a L (l + 1) j)
    intro x hx
    change w j - v i = spatialStep a L (l + 1) w x - spatialStep a L l v x
    rw [spatialStep_of_mem hL w hx, spatialStep_of_mem hL v
      (hparent ▸ cell_subset_parent a hL j hx)]


open Classical in
theorem spatialStep_add {V : Type*} [AddCommMonoid V] (a : Amb 2) (L : ℝ) (l : ℕ)
    (v w : CellIndex l → V) : spatialStep a L l (v + w) =
      spatialStep a L l v + spatialStep a L l w := by
  funext x
  simp only [spatialStep, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    by_cases hi : x ∈ dyadicCell a L l i <;> simp [hi]

open Classical in
theorem spatialStep_smul {V : Type*} {𝕜 : Type*} [Semiring 𝕜] [AddCommMonoid V] [Module 𝕜 V]
    (a : Amb 2) (L : ℝ) (l : ℕ) (c : 𝕜) (v : CellIndex l → V) :
    spatialStep a L l (c • v) = c • spatialStep a L l v := by
  funext x
  simp only [spatialStep, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    by_cases hi : x ∈ dyadicCell a L l i <;> simp [hi]

@[expose] noncomputable def squareStepCLM {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (a : Amb 2) {L : ℝ} (hL : 0 < L) (l : ℕ) :
    (CellIndex l → V) →L[ℂ] Lp V 2 (fourierSquareMeasure a L) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (spatialStep_memLp (a := a) hL v).toLp _
      map_add' := fun v w => by
        apply Lp.ext
        filter_upwards [(spatialStep_memLp (a := a) hL (v + w)).coeFn_toLp,
          (spatialStep_memLp (a := a) hL v).coeFn_toLp,
          (spatialStep_memLp (a := a) hL w).coeFn_toLp,
          Lp.coeFn_add ((spatialStep_memLp (a := a) hL v).toLp _)
            ((spatialStep_memLp (a := a) hL w).toLp _)] with x h₁ h₂ h₃ h₄
        rw [h₁, h₄, Pi.add_apply, h₂, h₃, spatialStep_add, Pi.add_apply]
      map_smul' := fun c v => by
        apply Lp.ext
        filter_upwards [(spatialStep_memLp (a := a) hL (c • v)).coeFn_toLp,
          (spatialStep_memLp (a := a) hL v).coeFn_toLp,
          Lp.coeFn_smul c ((spatialStep_memLp (a := a) hL v).toLp _)] with x h₁ h₂ h₃
        simp only [RingHom.id_apply]
        rw [h₁, h₃, Pi.smul_apply, h₂, spatialStep_smul, Pi.smul_apply] }

theorem squareStepCLM_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (a : Amb 2) {L : ℝ} (hL : 0 < L) (l : ℕ) (v : CellIndex l → V) :
    squareStepCLM a hL l v = (spatialStep_memLp (a := a) hL v).toLp _ := rfl

theorem spatialStep_memLp_volume {V : Type*} [NormedAddCommGroup V] {a : Amb 2} {L : ℝ}
    (hL : 0 < L) {l : ℕ} (v : CellIndex l → V) : MemLp (spatialStep a L l v) 2 volume := by
  unfold spatialStep
  refine memLp_finsetSum _ fun i _ => memLp_indicator_const _ (cell_measurable a L l i)
    _ (Or.inr ?_)
  rw [cell_volume a hL]
  exact ENNReal.ofReal_ne_top

end SigmaModel.FieldPaths
