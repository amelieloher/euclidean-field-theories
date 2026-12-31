module

public import SigmaModel.Statements.Bg.Paths.NegativeSobolev
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Square measure for PeriodicFourier and DyadicNegativeSobolev
Transport between the normalised square and the torus in L8245–L8249 and L8289–L8299. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.Bg.PeriodicFourier

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

theorem square_eq_box (a : Amb 2) (L : ℝ) :
    fourierSquare a L = {x | ∀ j, x j ∈ Ico (a j) (a j + L)} := by
  ext x
  simp [fourierSquare, dyadicCell, Ico]

private noncomputable def squareAffine (a : Amb 2) (L : ℝ) (hL : 0 < L) :
    Amb 2 ≃ᵐ Amb 2 :=
  ((Homeomorph.smul (Units.mk0 L hL.ne') : Amb 2 ≃ₜ Amb 2).toMeasurableEquiv).trans
    (MeasurableEquiv.addLeft a)

private theorem squareAffine_apply (a : Amb 2) (L : ℝ) (hL : 0 < L) (x : Amb 2) :
    squareAffine a L hL x = a + L • x := rfl

private theorem squareAffine_measure (a : Amb 2) (L : ℝ) (hL : 0 < L) :
    MeasurePreserving (squareAffine a L hL) (volume.restrict (fourierSquare 0 1))
      (fourierSquareMeasure a L) := by
  let e := squareAffine a L hL
  have he : e ⁻¹' fourierSquare a L = fourierSquare 0 1 := by
    rw [square_eq_box, square_eq_box]
    ext x
    simp only [mem_preimage, mem_ofPred_eq, e, squareAffine_apply, mem_Ico,
      PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, zero_add, smul_eq_mul]
    constructor <;> intro h i <;> obtain ⟨hl, hu⟩ := h i <;> constructor
    · exact nonneg_of_mul_nonneg_right (by linarith) hL
    · exact (mul_lt_mul_iff_right₀ hL).mp (by linarith)
    · linarith [mul_nonneg hL.le hl]
    · linarith [mul_lt_mul_of_pos_left hu hL]
  refine ⟨e.measurable, ?_⟩
  change Measure.map e _ = _
  rw [← he, ← e.restrict_map, fourierSquareMeasure]
  have hmap : Measure.map e volume = ENNReal.ofReal ((L ^ 2)⁻¹) • volume := by
    have hs : Measurable (fun x : Amb 2 => L • x) := measurable_const_smul L
    have ha := measurePreserving_add_left (volume : Measure (Amb 2)) a
    change Measure.map ((a + ·) ∘ (L • ·)) _ = _
    rw [← Measure.map_map ha.measurable hs, Measure.map_addHaar_smul _ hL.ne',
      Measure.map_smul _ ha.measurable.aemeasurable, ha.map_eq]
    simp [Amb, abs_of_nonneg (by positivity : 0 ≤ (L ^ 2)⁻¹)]
  rw [hmap, Measure.restrict_smul]

private noncomputable def unitSquareRep (x : UnitAddTorus (Fin 2)) : Fin 2 → ℝ :=
  (UnitAddTorus.measurableEquivPiIoc (0 : Fin 2 → ℝ) x).val

private theorem unitSquareRep_measure :
    MeasurePreserving unitSquareRep volume
      (volume.restrict (Set.univ.pi fun _ : Fin 2 => Ico (0 : ℝ) 1)) := by
  have h := (measurePreserving_subtype_coe
    (μa := volume) (MeasurableSet.univ_pi' fun _ : Fin 2 => measurableSet_Ioc)).comp
      (UnitAddTorus.measurePreserving_equivPiIoc (0 : Fin 2 → ℝ))
  have hset : {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin 2 → ℝ) i) ((0 : Fin 2 → ℝ) i + 1)} =
      Set.univ.pi (fun _ => Ioc (0 : ℝ) (0 + 1)) := by ext x; simp [Set.mem_pi]
  change MeasurePreserving unitSquareRep _ (volume.restrict
    {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin 2 → ℝ) i) ((0 : Fin 2 → ℝ) i + 1)}) at h
  rw [hset] at h
  have hs : (volume : Measure (Fin 2 → ℝ)).restrict
      (Set.univ.pi fun _ => Ioc (0 : ℝ) (0 + 1)) =
      volume.restrict (Set.univ.pi fun _ => Ico (0 : ℝ) 1) := by
    simp only [volume, Measure.restrict_pi_pi, zero_add, restrict_Ico_eq_restrict_Ioc]
  rwa [hs] at h

noncomputable def squareRep (a : Amb 2) (L : ℝ) (x : UnitAddTorus (Fin 2)) :
    Amb 2 := a + L • WithLp.toLp 2 (unitSquareRep x)

theorem squareRep_measure (a : Amb 2) (L : ℝ) (hL : 0 < L) :
    MeasurePreserving (squareRep a L) volume (fourierSquareMeasure a L) := by
  have hbase : MeasurePreserving (WithLp.toLp 2 : (Fin 2 → ℝ) → Amb 2)
      (volume.restrict (Set.univ.pi fun _ => Ico (0 : ℝ) 1))
      (volume.restrict (fourierSquare 0 1)) := by
    have h := (PiLp.volume_preserving_toLp (Fin 2))
    let he := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
      |>.toHomeomorph |>.toMeasurableEquiv
    have hpre : he ⁻¹' fourierSquare 0 1 = Set.univ.pi (fun _ => Ico (0 : ℝ) 1) := by
      rw [square_eq_box]
      ext x
      simp [he, Set.mem_pi]
    refine ⟨h.measurable, ?_⟩
    change Measure.map he _ = _
    have hmap : Measure.map he volume = volume := h.map_eq
    rw [← hpre, ← he.restrict_map, hmap]
  exact (squareAffine_measure a L hL).comp (hbase.comp unitSquareRep_measure)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem squareMeasure_probability (a : Amb 2) (L : ℝ) (hL : 0 < L) :
    IsProbabilityMeasure (fourierSquareMeasure a L) := by
  refine ⟨?_⟩
  rw [← (squareRep_measure a L hL).map_eq,
    Measure.map_apply (squareRep_measure a L hL).measurable MeasurableSet.univ]
  simp

theorem squareMode_rep (a : Amb 2) (L : ℝ) (hL : 0 < L) (k : Fin 2 → ℤ)
    (x : UnitAddTorus (Fin 2)) :
    squareMode a L k (squareRep a L x) = UnitAddTorus.mFourier k x := by
  have hx : (fun i => (unitSquareRep x i : UnitAddCircle)) = x := by
    exact (UnitAddTorus.measurableEquivPiIoc (0 : Fin 2 → ℝ)).symm_apply_apply x
  conv_rhs => rw [← hx]
  have hr (i : Fin 2) : (squareRep a L x i - a i) = L * unitSquareRep x i := by
    simp [squareRep, PiLp.add_apply, PiLp.smul_apply]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply,
    Complex.ofReal_one, div_one, ← Complex.exp_sum, squareMode, hr]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  field_simp

theorem squareMode_norm (a : Amb 2) (L : ℝ) (k : Fin 2 → ℤ) (x : Amb 2) :
    ‖squareMode a L k x‖ = 1 := by
  rw [squareMode, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

theorem squareMode_continuous (a : Amb 2) (L : ℝ) (k : Fin 2 → ℤ) :
    Continuous (squareMode a L k) := by
  unfold squareMode
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))

end SigmaModel.Bg.PeriodicFourier
