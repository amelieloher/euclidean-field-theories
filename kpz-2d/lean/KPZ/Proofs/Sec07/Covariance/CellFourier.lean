module

public import KPZ.Proofs.Sec07.Covariance.TestTransform
import KPZ.Proofs.Foundations.Maps.Torus
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! Parseval's identity on the open fundamental cell with Lebesgue normalization. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace KPZ.Covariance

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private def project (a : ℝ) (x : Plane) : UnitAddTorus (Fin 2) :=
  fun i => ((x i / a : ℝ) : UnitAddCircle)

private def representative (a : ℝ) (z : UnitAddTorus (Fin 2)) : Plane :=
  WithLp.toLp 2 fun i => a * (AddCircle.equivIoc 1 (-(1 / 2)) (z i)).1

public theorem cell_coord_iff {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (x : Plane) :
    x ∈ cell l ↔ ∀ i, |x i| < l.toReal / 2 := by
  have ha := ENNReal.toReal_pos hl.ne' hlt.ne
  simp only [cell, Set.mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  conv_lhs => rw [← ENNReal.ofReal_toReal hlt.ne]
  rw [ENNReal.ofReal_lt_ofReal_iff ha]
  constructor <;> intro H <;> linarith

private theorem representative_project {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {x : Plane} (hx : x ∈ cell l) : representative l.toReal (project l.toReal x) = x := by
  have ha := ENNReal.toReal_pos hl.ne' hlt.ne
  ext i
  have hi := (cell_coord_iff hl hlt x).mp hx i
  have hm : x i / l.toReal ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2) + 1) := by
    rw [abs_lt] at hi
    constructor
    · exact (lt_div_iff₀ ha).2 (by linarith only [hi.1])
    · exact (div_le_iff₀ ha).2 (by linarith only [hi.2])
  change l.toReal * (AddCircle.equivIoc 1 (-(1 / 2)) ↑(x i / l.toReal)).1 = x i
  rw [AddCircle.equivIoc_coe_of_mem hm, mul_comm, div_mul_cancel₀ _ ha.ne']

public theorem frequency_neg (l : ℝ≥0∞) (m : Fin 2 → ℤ) :
    angularFrequency l (-m) = -angularFrequency l m := by
  ext i
  simp [angularFrequency, PiLp.smul_apply, PiLp.neg_apply, Pi.neg_apply]

private theorem phase_project (l : ℝ≥0∞) (m : Fin 2 → ℤ) (x : Plane) :
    UnitAddTorus.mFourier m (project l.toReal x) = phase (angularFrequency l m) x := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, project, fourier_coe_apply,
    phase, angularFrequency, inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [starRingEnd_apply, star_trivial]
  push_cast
  ring

private theorem integral_cell_project {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    (g : UnitAddTorus (Fin 2) → ℂ) :
    (∫ x in cell l, g (project l.toReal x)) =
      (l.toReal ^ 2 : ℝ) * ∫ z, g z := by
  let a := l.toReal
  have ha : 0 < a := ENNReal.toReal_pos hl.ne' hlt.ne
  let G (x : Plane) := g (project 1 x)
  have he (x : Plane) : (cell l).indicator (g ∘ project a) x =
      (cell 1).indicator G (a⁻¹ • x) := by
    have hS : a⁻¹ • x ∈ cell 1 ↔ x ∈ cell l := by
      rw [cell_coord_iff (by norm_num) (by simp), cell_coord_iff hl hlt]
      simp only [ENNReal.toReal_one, PiLp.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.mpr ha)]
      refine forall_congr' fun i => ?_
      rw [← div_eq_inv_mul, div_lt_iff₀ ha]
      norm_num [a, div_eq_mul_inv, mul_comm]
    by_cases hx : x ∈ cell l
    · rw [indicator_of_mem hx, indicator_of_mem (hS.mpr hx)]
      apply congrArg g
      funext i
      change ((x i / a : ℝ) : UnitAddCircle) = ((a⁻¹ * x i / 1 : ℝ) : UnitAddCircle)
      rw [div_one, div_eq_inv_mul]
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt hS.mp hx)]
  have hs : (∫ x in cell l, g (project a x)) = (a ^ 2 : ℝ) * ∫ x in cell 1, G x := by
    rw [← integral_indicator (KPZ.Maps.measurableSet_cell l),
      ← integral_indicator (KPZ.Maps.measurableSet_cell 1)]
    change (∫ x, (cell l).indicator (g ∘ project a) x) = _
    simp_rw [he]
    rw [Measure.integral_comp_smul_of_nonneg volume ((cell 1).indicator G) _ (hR := inv_nonneg.mpr ha.le),
      finrank_euclideanSpace_fin, inv_pow, inv_inv, Complex.real_smul]
  rw [hs]
  congr 1
  let B : Set (Fin 2 → ℝ) := Set.pi univ (fun _ => Ioo (-(1 / 2)) (-(1 / 2) + 1))
  have hp : (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) ⁻¹' cell 1 = B := by
    ext x
    simp only [B, mem_preimage, cell_coord_iff (l := 1) (by norm_num) (by simp), ENNReal.toReal_one,
      mem_pi, mem_univ, true_implies, mem_Ioo, abs_lt]
    norm_num
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding, hp]
  refine Eq.trans ?_ (UnitAddTorus.integral_preimage g (fun _ => -(1 / 2))).symm
  change (∫ x : Fin 2 → ℝ in B, g (fun i => ((x i / 1 : ℝ) : UnitAddCircle))) =
    ∫ x : Fin 2 → ℝ in _, g (fun i => (x i : UnitAddCircle))
  simp_rw [div_one]
  apply setIntegral_congr_set
  rw [volume_pi]
  have he : {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (-(1 / 2)) (-(1 / 2) + 1)} =
      Set.pi univ (fun _ : Fin 2 => Ioc (-(1 / 2)) (-(1 / 2) + 1)) := by ext x; simp
  rw [he]
  exact Measure.pi_Ioo_ae_eq_pi_Ioc (μ := fun _ : Fin 2 => (volume : Measure ℝ))

private def lifted (a : ℝ) (g : Plane → ℂ) (z : UnitAddTorus (Fin 2)) : ℂ :=
  g (representative a z)

private theorem representative_mem {a : ℝ} (ha : 0 < a) (z : UnitAddTorus (Fin 2)) :
    representative a z ∈ Metric.closedBall 0 a := by
  have h (i : Fin 2) : |representative a z i| ≤ a / 2 := by
    change |a * ((AddCircle.equivIoc 1 (-(1 / 2)) (z i)).1)| ≤ _
    rw [abs_mul, abs_of_pos ha]
    have he : a / 2 = a * (1 / 2) := by ring
    rw [he]
    apply mul_le_mul_of_nonneg_left _ ha.le
    rw [abs_le]
    have := (AddCircle.equivIoc 1 (-(1 / 2)) (z i)).2
    exact ⟨this.1.le, by linarith only [this.2]⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  apply nonneg_le_nonneg_of_sq_le_sq ha.le
  rw [← sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hsq i := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  simp only [Real.norm_eq_abs]
  nlinarith only [hsq 0, hsq 1, sq_nonneg a]

private theorem lifted_memLp {a : ℝ} (ha : 0 < a) {f : Plane → ℂ}
    (hf : Continuous f) : MemLp (lifted a f) 2 (volume : Measure (UnitAddTorus (Fin 2))) := by
  have hr : Measurable (representative a) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp <| Measurable.of_eval fun i =>
      measurable_const.mul (measurable_subtype_coe.comp
        ((AddCircle.measurableEquivIoc 1 (-(1 / 2))).measurable.comp (measurable_pi_apply i)))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Plane) a).exists_bound_of_continuousOn hf.continuousOn
  let : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    (inferInstance : IsProbabilityMeasure AddCircle.haarAddCircle)
  exact MemLp.of_bound (hf.measurable.comp hr).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun z => hC _ (representative_mem ha z))

@[expose] public def cellCoeff (l : ℝ≥0∞) (f : Plane → ℂ) (m : Fin 2 → ℤ) : ℂ :=
  ((l.toReal ^ 2)⁻¹ : ℝ) * ∫ x in cell l, f x * phase (-angularFrequency l m) x

private theorem coeff_lifted {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    (f : Plane → ℂ) (m : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (lifted l.toReal f) m = cellCoeff l f m := by
  have ha := ENNReal.toReal_pos hl.ne' hlt.ne
  have hi := integral_cell_project hl hlt (fun z => lifted l.toReal f z * UnitAddTorus.mFourier (-m) z)
  have hcell : (∫ x in cell l, lifted l.toReal f (project l.toReal x) *
        UnitAddTorus.mFourier (-m) (project l.toReal x)) =
      ∫ x in cell l, f x * phase (-angularFrequency l m) x := by
    apply setIntegral_congr_fun (KPZ.Maps.measurableSet_cell l)
    intro x hx
    simp only [lifted, representative_project hl hlt hx, phase_project, frequency_neg]
  change _ = _ at hi
  rw [hcell] at hi
  rw [cellCoeff, hi]
  have hne : (l.toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hne), one_mul]
  simp only [UnitAddTorus.mFourierCoeff, smul_eq_mul, mul_comm]

public theorem cell_parseval {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {f g : Plane → ℂ} (hf : Continuous f) (hg : Continuous g) :
    HasSum (fun m => star (cellCoeff l f m) * cellCoeff l g m)
      (((l.toReal ^ 2)⁻¹ : ℝ) * ∫ x in cell l, star (f x) * g x) := by
  have ha := ENNReal.toReal_pos hl.ne' hlt.ne
  let F := lifted_memLp ha hf
  let G := lifted_memLp ha hg
  have hf' := MemLp.coeFn_toLp F
  have hg' := MemLp.coeFn_toLp G
  have he (v : Plane → ℂ) (hv : MemLp (lifted l.toReal v) 2 volume) (m) :
      UnitAddTorus.mFourierCoeff (hv.toLp _) m = cellCoeff l v m := by
    rw [← coeff_lifted hl hlt]
    exact integral_congr_ae (Filter.EventuallyEq.rfl.smul hv.coeFn_toLp)
  have h := UnitAddTorus.hasSum_prod_mFourierCoeff (F.toLp _) (G.toLp _)
  simp_rw [he] at h
  have hi := integral_cell_project hl hlt (fun z => star (lifted l.toReal f z) * lifted l.toReal g z)
  have hcell : (∫ x in cell l, star (lifted l.toReal f (project l.toReal x)) *
        lifted l.toReal g (project l.toReal x)) = ∫ x in cell l, star (f x) * g x := by
    apply setIntegral_congr_fun (KPZ.Maps.measurableSet_cell l)
    intro x hx
    simp only [lifted, representative_project hl hlt hx]
  change _ = _ at hi
  rw [hcell] at hi
  rw [hi]
  have hne : (l.toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hne), one_mul]
  have hv : (∫ z, star ((F.toLp _) z) * (G.toLp _) z) =
      ∫ z, star (lifted l.toReal f z) * lifted l.toReal g z := by
    apply integral_congr_ae
    filter_upwards [hf', hg'] with _ hfz hgz
    rw [hfz, hgz]
  rwa [← hv]

end KPZ.Covariance
