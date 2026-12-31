module

public import KPZ.Proofs.Foundations.LinearField.Transform
import KPZ.Proofs.Foundations.Maps.Torus
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! Fourier inversion on the open fundamental cell of the plane. -/

open MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations.LinearField

private noncomputable def project (a : ℝ) (x : Plane) : UnitAddTorus (Fin 2) :=
  fun i => ((x i / a : ℝ) : UnitAddCircle)

private noncomputable def representative (a : ℝ) (z : UnitAddTorus (Fin 2)) : Plane :=
  WithLp.toLp 2 fun i => a * (AddCircle.equivIoc 1 0 (z i)).1

private theorem project_representative {a : ℝ} (ha : a ≠ 0) (z : UnitAddTorus (Fin 2)) :
    project a (representative a z) = z := by
  funext i
  change ((a * (AddCircle.equivIoc 1 0 (z i)).1 / a : ℝ) : UnitAddCircle) = z i
  rw [mul_comm, mul_div_cancel_right₀ _ ha]
  exact AddCircle.coe_equivIoc

private theorem continuous_project (a : ℝ) : Continuous (project a) :=
  continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp
    ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) i).div_const a)

private theorem open_project {a : ℝ} (ha : a ≠ 0) : IsOpenMap (project a) := by
  let e := (Homeomorph.mulRight₀ a⁻¹ (inv_ne_zero ha))
  have hc : IsOpenMap (fun x : ℝ => (x : UnitAddCircle)) :=
    QuotientAddGroup.isOpenMap_coe
  have ho := (IsOpenMap.piMap (ι := Fin 2) (fun _ => hc)
    (Filter.Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)).comp
    ((IsOpenMap.piMap (fun _ => e.isOpenMap) (Filter.Eventually.of_forall fun _ => e.surjective)).comp
      (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).isOpenMap)
  change IsOpenMap (fun x : Plane => fun i : Fin 2 => ((x i * a⁻¹ : ℝ) : UnitAddCircle)) at ho
  have he : project a = fun x : Plane => fun i : Fin 2 => ((x i * a⁻¹ : ℝ) : UnitAddCircle) := by
    funext x i
    change ((x i / a : ℝ) : UnitAddCircle) = ((x i * a⁻¹ : ℝ) : UnitAddCircle)
    rw [div_eq_mul_inv]
  rw [he]
  exact ho

private theorem eq_of_project_eq {l : ℝ≥0∞} (hl : l.toReal ≠ 0)
    {f : Plane → ℂ} (hf : ∀ a ∈ lattice l, ∀ x, f (x + a) = f x)
    {x y : Plane} (h : project l.toReal x = project l.toReal y) : f x = f y := by
  have hd (i : Fin 2) : ∃ m : ℤ, (m : ℝ) * l.toReal = x i - y i := by
    have hh := congrFun h i
    change ((x i / l.toReal : ℝ) : UnitAddCircle) =
      ((y i / l.toReal : ℝ) : UnitAddCircle) at hh
    have hz : (((x i / l.toReal - y i / l.toReal : ℝ)) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, hh, sub_self]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
    refine ⟨m, ?_⟩
    rw [zsmul_eq_mul, mul_one, ← sub_div] at hm
    exact (eq_div_iff hl).mp hm
  choose m hm using hd
  have hp : x - y ∈ lattice l := by
    refine ⟨m, ?_⟩
    ext i
    change l.toReal * (m i : ℝ) = x i - y i
    rw [mul_comm, hm]
  simpa only [add_comm y, sub_add_cancel] using hf (x - y) hp y

private theorem mFourier_project {l : ℝ≥0∞}
    (m : Fin 2 → ℤ) (x : Plane) :
    UnitAddTorus.mFourier m (project l.toReal x) = character (angularFrequency l m) x := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, project, fourier_coe_apply,
    character, angularFrequency, inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [starRingEnd_apply, star_trivial]
  push_cast
  ring

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private theorem integral_cell_to_torus {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    (g : UnitAddTorus (Fin 2) → ℂ) :
    (∫ x in cell l, g (project l.toReal x)) =
      (l.toReal ^ 2 : ℝ) * ∫ z, g z := by
  let a := l.toReal
  have ha : 0 < a := ENNReal.toReal_pos hl.ne' hlt.ne
  let S : Set Plane := cell 1
  let f : Plane → ℂ := fun x => g (project 1 x)
  have hS (x : Plane) : a⁻¹ • x ∈ S ↔ x ∈ cell l := by
    simp only [S, cell, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr ha)]
    refine forall_congr' fun i => ?_
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    conv_rhs => rw [← ENNReal.ofReal_toReal hlt.ne]
    rw [ENNReal.ofReal_lt_ofReal_iff ha]
    rw [← mul_assoc, mul_comm 2, mul_assoc, ← div_eq_inv_mul, div_lt_iff₀ ha, one_mul]
  have hproj (x : Plane) : project 1 (a⁻¹ • x) = project a x := by
    funext i
    change ((a⁻¹ * x i / 1 : ℝ) : UnitAddCircle) = ((x i / a : ℝ) : UnitAddCircle)
    rw [div_one, div_eq_inv_mul]
  have hi (x : Plane) : (cell l).indicator (fun z => g (project a z)) x =
      S.indicator f (a⁻¹ • x) := by
    by_cases hx : x ∈ cell l
    · rw [indicator_of_mem hx, indicator_of_mem ((hS x).2 hx)]
      exact congrArg g (hproj x).symm
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt (hS x).1 hx)]
  have hs : (∫ x in cell l, g (project a x)) = (a ^ 2 : ℝ) * ∫ x in S, f x := by
    rw [← integral_indicator (Maps.measurableSet_cell l),
      ← integral_indicator (Maps.measurableSet_cell 1)]
    simp_rw [hi]
    rw [Measure.integral_comp_smul_of_nonneg volume (S.indicator f) _ (hR := inv_nonneg.mpr ha.le),
      finrank_euclideanSpace_fin]
    simp only [inv_pow, inv_inv, Complex.real_smul]
    rfl
  rw [hs]
  congr 1
  have hp : (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) ⁻¹' S =
      Set.pi univ (fun _ : Fin 2 => Ioo (-(1 / 2)) (-(1 / 2) + 1)) := by
    ext x
    simp only [S, cell, mem_preimage, mem_ofPred_eq, mem_pi, mem_univ, true_implies,
      mem_Ioo]
    refine forall_congr' fun i => ?_
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← abs_lt]
    constructor <;> intro h <;> linarith
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding, hp]
  refine Eq.trans ?_ (UnitAddTorus.integral_preimage g (fun _ => -(1 / 2))).symm
  change (∫ x : Fin 2 → ℝ in _, g (fun i => ((x i / 1 : ℝ) : UnitAddCircle))) =
    ∫ x : Fin 2 → ℝ in _, g (fun i => (x i : UnitAddCircle))
  simp_rw [div_one]
  apply setIntegral_congr_set
  rw [volume_pi]
  have he : {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (-(1 / 2)) (-(1 / 2) + 1)} =
      Set.pi univ (fun _ : Fin 2 => Ioc (-(1 / 2)) (-(1 / 2) + 1)) := by
    ext x
    simp
  rw [he]
  exact Measure.pi_Ioo_ae_eq_pi_Ioc (μ := fun _ : Fin 2 => (volume : Measure ℝ))

public theorem frequency_neg (l : ℝ≥0∞) (m : Fin 2 → ℤ) :
    angularFrequency l (-m) = -angularFrequency l m := by
  ext i
  simp [angularFrequency, PiLp.smul_apply, PiLp.neg_apply, Pi.neg_apply]

public theorem frequency_zero (l : ℝ≥0∞) : angularFrequency l 0 = 0 := by
  ext i
  simp [angularFrequency, PiLp.smul_apply]

public theorem frequency_add (l : ℝ≥0∞) (m n : Fin 2 → ℤ) :
    angularFrequency l (m + n) = angularFrequency l m + angularFrequency l n := by
  ext i
  simp [angularFrequency, PiLp.smul_apply, PiLp.add_apply, Pi.add_apply, mul_add]

public theorem integral_character {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    (m : Fin 2 → ℤ) :
    (∫ x in cell l, character (angularFrequency l m) x) =
      if m = 0 then ((l.toReal ^ 2 : ℝ) : ℂ) else 0 := by
  classical
  simp_rw [← mFourier_project]
  rw [integral_cell_to_torus hl hlt]
  have h := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin 2))) 0 m
  rw [ContinuousMap.inner_toLp] at h
  simp only [UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, map_one, mul_one] at h
  rw [h]
  by_cases hzero : m = 0
  · simp [hzero]
  · simp [hzero, Ne.symm hzero]

/-- Inversion with the factor (l^{-2}) in the coefficient. -/
public theorem hasSum_character_of_summable {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {f : Plane → ℂ} (hf : Continuous f)
    (hper : ∀ a ∈ lattice l, ∀ x, f (x + a) = f x)
    (c : (Fin 2 → ℤ) → ℂ) (hc : Summable c)
    (hcoeff : ∀ m, c m = ((l.toReal ^ 2)⁻¹ : ℝ) *
      ∫ x in cell l, f x * character (-angularFrequency l m) x) (x : Plane) :
    HasSum (fun m => c m * character (angularFrequency l m) x) (f x) := by
  let a := l.toReal
  have ha : 0 < a := ENNReal.toReal_pos hl.ne' hlt.ne
  let g : UnitAddTorus (Fin 2) → ℂ := f ∘ representative a
  have hg (x : Plane) : g (project l.toReal x) = f x :=
    eq_of_project_eq ha.ne' hper (project_representative ha.ne' _)
  have hquot : IsQuotientMap (project a) :=
    (open_project ha.ne').isQuotientMap (continuous_project a)
      (fun z => ⟨representative a z, project_representative ha.ne' z⟩)
  let G : C(UnitAddTorus (Fin 2), ℂ) :=
    ⟨g, hquot.continuous_iff.mpr (show Continuous (g ∘ project a) by
      rwa [show g ∘ project a = f from funext hg])⟩
  have hG (m : Fin 2 → ℤ) : UnitAddTorus.mFourierCoeff G m = c m := by
    rw [hcoeff]
    have hi := integral_cell_to_torus hl hlt (fun z => g z * UnitAddTorus.mFourier (-m) z)
    simp only [hg, mFourier_project, frequency_neg] at hi
    rw [hi]
    have hne : (l.toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hne), one_mul]
    simp only [UnitAddTorus.mFourierCoeff, G, ContinuousMap.coe_mk, smul_eq_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  have hs := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := G)
    (show Summable (UnitAddTorus.mFourierCoeff G) by
      rwa [show UnitAddTorus.mFourierCoeff G = c from funext hG]) (project a x)
  have hval : G (project a x) = f x := hg x
  rw [hval] at hs
  refine hs.congr_fun fun m => ?_
  rw [smul_eq_mul, hG, show project a x = project l.toReal x from rfl, mFourier_project]

end KPZ.Foundations.LinearField
