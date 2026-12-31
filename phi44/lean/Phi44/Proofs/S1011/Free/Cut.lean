module

public import Phi44.Statements.Foundations.S9.Correlation
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Cutting the bonds between a finite set and its complement in a larger volume (paper line 2748). -/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

/-- Uniform masses and zero fields with the bonds crossing the boundary of `U` cut. -/
@[expose] def cutBoxData (lam : ℝ) (U : Finset Site) : SiteData Site :=
  ⟨fun _ => lam, fun _ => 0, fun x k => if (x ∈ U ↔ x + unitVec k ∈ U) then 1 else 0⟩

private theorem sum_shift_inside (U : Finset Site) (a : Site) (f : Site → ℝ) :
    (∑ x ∈ U, if x + a ∈ U then f (x + a) else 0) =
      ∑ y ∈ U, if y - a ∈ U then f y else 0 := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ => x + a) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    simpa only [add_sub_cancel_right] using hx.symm
  · intro x _ y _ h
    exact add_right_cancel h
  · intro y hy
    simp only [Finset.mem_filter] at hy
    exact ⟨y - a, by simp only [Finset.mem_filter, sub_add_cancel]; exact hy.symm, sub_add_cancel _ _⟩
  · intro x _
    rfl

private theorem directionEnergy (D : SiteData Site) (U : Finset Site)
    (φ : Field) (hφ : ∀ x ∉ U, φ x = 0) (k : Fin 4) :
    (∑ x ∈ U, (bondEnergy D φ x k +
      if x - unitVec k ∈ U then 0 else bondEnergy D φ (x - unitVec k) k)) =
    ∑ x ∈ U, (φ x ^ 2 - D.bond x k * φ x * φ (x + unitVec k)) := by
  classical
  let a := unitVec k
  have hp (x : Site) : φ (x + a) ^ 2 / 2 =
      if x + a ∈ U then φ (x + a) ^ 2 / 2 else 0 := by
    split_ifs with h
    · rfl
    · simp [hφ _ h]
  have hm (x : Site) :
      (if x - a ∈ U then 0 else bondEnergy D φ (x - a) k) =
        φ x ^ 2 / 2 - (if x - a ∈ U then φ x ^ 2 / 2 else 0) := by
    split_ifs with h
    · rw [sub_self]
    · simp [bondEnergy, ← show a = unitVec k from rfl, hφ _ h]
  have he (x : Site) : bondEnergy D φ x k =
      φ x ^ 2 / 2 + (if x + a ∈ U then φ (x + a) ^ 2 / 2 else 0) -
        D.bond x k * φ x * φ (x + a) := by
    conv_rhs => rw [← hp x]
    simp only [bondEnergy, a, add_div, add_comm]
  change (∑ x ∈ U, (bondEnergy D φ x k +
    if x - a ∈ U then 0 else bondEnergy D φ (x - a) k)) = _
  simp only [hm]
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_shift_inside U a (fun x => φ x ^ 2 / 2)]
  have hs : (∑ x ∈ U, φ x ^ 2 / 2) + (∑ x ∈ U, φ x ^ 2 / 2) = ∑ x ∈ U, φ x ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  change _ = (∑ x ∈ U, φ x ^ 2) - ∑ x ∈ U, D.bond x k * φ x * φ (x + a)
  linarith only [hs]

private theorem zeroExteriorEnergy (g : ℝ) (D : SiteData Site) (U : Finset Site) (φ : Field)
    (hφ : ∀ x ∉ U, φ x = 0) :
    dataLocalEnergy g D U φ =
      ∑ x ∈ U, ((∑ k, (φ x ^ 2 - D.bond x k * φ x * φ (x + unitVec k))) +
        D.mass x / 2 * φ x ^ 2 + g / 4 * φ x ^ 4 - D.field x * φ x) := by
  let onsite (x : Site) := D.mass x / 2 * φ x ^ 2 + g / 4 * φ x ^ 4 - D.field x * φ x
  have he₁ : dataLocalEnergy g D U φ =
      (∑ x ∈ U, ∑ k, (bondEnergy D φ x k +
        if x - unitVec k ∈ U then 0 else bondEnergy D φ (x - unitVec k) k)) +
        ∑ x ∈ U, onsite x := by
    unfold dataLocalEnergy
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [onsite]
    ring
  rw [he₁, Finset.sum_comm]
  simp_rw [directionEnergy D U φ hφ]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only [onsite]
  ring

private theorem cutWeight_mul (g lam : ℝ) {U W : Finset Site} (hUW : Disjoint U W)
    (ζ : U → ℝ) (θ : W → ℝ) :
    dataWeight g (cutBoxData lam U) (U ∪ W) 0
        (MeasurableEquiv.piFinsetUnion (fun _ => ℝ) hUW (ζ, θ)) =
      dataWeight g (SiteData.uniform lam 0) U 0 ζ *
        dataWeight g (SiteData.uniform lam 0) W 0 θ := by
  classical
  let φ := glue (U ∪ W) (MeasurableEquiv.piFinsetUnion (fun _ => ℝ) hUW (ζ, θ)) 0
  let u := glue U ζ 0
  let w := glue W θ 0
  have hu (x : Site) (hx : x ∈ U) : φ x = u x := by
    simp only [φ, u, glue, hx, Finset.mem_union_left W hx, dite_true]
    exact Equiv.piFinsetUnion_left (fun _ => ℝ) hUW hx _
  have hw (x : Site) (hx : x ∈ W) : φ x = w x := by
    simp only [φ, w, glue, hx, Finset.mem_union_right U hx, dite_true]
    exact Equiv.piFinsetUnion_right (fun _ => ℝ) hUW hx _
  have hφ (x : Site) (hx : x ∉ U ∪ W) : φ x = 0 := by simp [φ, glue, hx]
  have hu₀ (x : Site) (hx : x ∉ U) : u x = 0 := by simp [u, glue, hx]
  have hw₀ (x : Site) (hx : x ∉ W) : w x = 0 := by simp [w, glue, hx]
  have hE : dataLocalEnergy g (cutBoxData lam U) (U ∪ W) φ =
      dataLocalEnergy g (SiteData.uniform lam 0) U u +
        dataLocalEnergy g (SiteData.uniform lam 0) W w := by
    rw [zeroExteriorEnergy _ _ _ _ hφ, zeroExteriorEnergy _ _ _ _ hu₀,
      zeroExteriorEnergy _ _ _ _ hw₀, Finset.sum_union hUW]
    congr 1
    · refine Finset.sum_congr rfl fun x hx => ?_
      simp only [cutBoxData, SiteData.uniform, hu x hx]
      congr 3
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hy : x + unitVec k ∈ U
      · simp only [hx, hy, ite_true, hu _ hy]
      · simp only [hx, hy, iff_false, not_true_eq_false, ite_false, hu₀ _ hy,
          zero_mul, mul_zero, sub_zero]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hxU : x ∉ U := fun h => Finset.disjoint_left.mp hUW h hx
      simp only [cutBoxData, SiteData.uniform, hw x hx]
      congr 3
      refine Finset.sum_congr rfl fun k _ => ?_
      let y := x + unitVec k
      change w x ^ 2 - (if (x ∈ U ↔ y ∈ U) then 1 else 0) * w x * φ y =
        w x ^ 2 - 1 * w x * w y
      by_cases hy : y ∈ W
      · have hyU : y ∉ U := fun h => Finset.disjoint_left.mp hUW h hy
        simp only [hxU, hyU, ite_true, hw _ hy]
      · by_cases hyU : y ∈ U
        · simp only [hxU, hyU, iff_true, ite_false, hw₀ _ hy, zero_mul, mul_zero, sub_zero]
        · have hyV : y ∉ U ∪ W := by simp only [Finset.mem_union, not_or]; exact ⟨hyU, hy⟩
          simp only [hφ _ hyV, hw₀ _ hy, mul_zero, sub_zero]
  change ENNReal.ofReal (Real.exp (-dataLocalEnergy g (cutBoxData lam U) (U ∪ W) φ)) = _
  rw [hE, neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rfl

/-- The zero-exterior weights are measurable in their finite-volume coordinates. -/
private theorem measurable_dataWeight_zero (g : ℝ) (D : SiteData Site) (V : Finset Site) :
    Measurable (dataWeight g D V 0) := by
  classical
  have hg (x : Site) : Continuous (fun ζ : V → ℝ => glue V ζ 0 x) := by
    by_cases hx : x ∈ V
    · simpa only [glue, hx, dite_true] using (continuous_apply (A := fun _ : V => ℝ) ⟨x, hx⟩)
    · simp only [glue, hx, dite_false, Pi.zero_apply]; exact continuous_const
  have hb (x : Site) (k : Fin 4) :
      Continuous (fun ζ : V → ℝ => bondEnergy D (glue V ζ 0) x k) := by
    unfold bondEnergy
    fun_prop
  have he : Continuous (fun ζ : V → ℝ => dataLocalEnergy g D V (glue V ζ 0)) := by
    unfold dataLocalEnergy
    refine continuous_finsetSum _ fun x _ => ?_
    have hd (k : Fin 4) : Continuous (fun ζ : V → ℝ =>
        if x - unitVec k ∈ V then 0 else bondEnergy D (glue V ζ 0) (x - unitVec k) k) := by
      split_ifs
      · exact continuous_const
      · exact hb _ _
    have hs := continuous_finsetSum Finset.univ (fun k _ => (hb x k).add (hd k))
    fun_prop
  exact he.neg.rexp.measurable.ennreal_ofReal

private theorem normalizer_ne (p : DataGibbsIsProbability.Stmt) {g : ℝ} (hg : 0 < g)
    (D : SiteData Site) (V : Finset Site) :
    (∫⁻ z, dataWeight g D V 0 z) ≠ 0 ∧ (∫⁻ z, dataWeight g D V 0 z) ≠ ⊤ := by
  have hm := ((p g hg).1 D V 0).1.measure_univ
  unfold dataSpecification at hm
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_glue V 0) MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hm
  constructor <;> intro h <;> simp [h] at hm

private theorem map_prod_weights {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
    [SFinite μ] [SFinite ν] {e : X × Y → Z} (he : MeasurePreserving e (μ.prod ν) ρ)
    {a : X → ℝ≥0∞} {b : Y → ℝ≥0∞} {c : Z → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hw : ∀ z, c (e z) = a z.1 * b z.2) :
    ((μ.withDensity a).prod (ν.withDensity b)).map e = ρ.withDensity c := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hd : Measurable (fun z : X × Y => a z.1 * b z.2) :=
    (ha.comp measurable_fst).mul (hb.comp measurable_snd)
  have hg : Measurable (fun z => f (e z)) := hf.comp he.measurable
  rw [lintegral_map hf he.measurable, prod_withDensity ha hb,
    lintegral_withDensity_eq_lintegral_mul _ hd hg, lintegral_withDensity_eq_lintegral_mul _ hc hf,
    ← he.lintegral_comp (hc.mul hf)]
  exact lintegral_congr fun z => by simp only [Pi.mul_apply, hw]

/-- Cutting the bonds across the boundary of `U` leaves its zero-exterior marginal unchanged. -/
theorem map_restrict_cutBox (p : DataGibbsIsProbability.Stmt) {g : ℝ} (hg : 0 < g)
    (lam : ℝ) {U V : Finset Site} (hUV : U ⊆ V) :
    (dataSpecification g (cutBoxData lam U) V 0).map U.restrict =
      (dataSpecification g (SiteData.uniform lam 0) U 0).map U.restrict := by
  classical
  let W := V \ U
  have hUW : Disjoint U W := Finset.disjoint_sdiff
  have hV : U ∪ W = V := by
    change U ∪ (V \ U) = V
    exact Finset.union_sdiff_of_subset hUV
  rw [← hV]
  let e := MeasurableEquiv.piFinsetUnion (fun _ => ℝ) hUW
  let a := dataWeight g (SiteData.uniform lam 0) U 0
  let b := dataWeight g (SiteData.uniform lam 0) W 0
  let c := dataWeight g (cutBoxData lam U) (U ∪ W) 0
  let A := (volume : Measure (U → ℝ)).withDensity a
  let B := (volume : Measure (W → ℝ)).withDensity b
  let C := (volume : Measure ((U ∪ W : Finset Site) → ℝ)).withDensity c
  have ha : Measurable a := measurable_dataWeight_zero _ _ _
  have hb : Measurable b := measurable_dataWeight_zero _ _ _
  have hc : Measurable c := measurable_dataWeight_zero _ _ _
  have hm : MeasurePreserving e ((volume : Measure (U → ℝ)).prod volume) volume :=
    volume_preserving_piFinsetUnion (fun _ : Site => ℝ) hUW
  have hC : (A.prod B).map e = C :=
    map_prod_weights hm ha hb hc (fun z => cutWeight_mul g lam hUW z.1 z.2)
  have hfst : (U.restrict ∘ (fun z => glue (U ∪ W) z 0)) ∘ e = Prod.fst := by
    funext z x
    simp only [Function.comp_apply, Finset.restrict_def, glue, Finset.mem_union_left W x.property, dite_true]
    exact Equiv.piFinsetUnion_left (fun _ => ℝ) hUW x.property _
  have hid : U.restrict ∘ (fun z => glue U z 0) = id := by
    funext z x
    simp only [Function.comp_apply, Finset.restrict_def, glue, x.property, dite_true, id_eq]
  have hnormA : A Set.univ = ∫⁻ z, a z :=
    (withDensity_apply _ MeasurableSet.univ).trans (by rw [Measure.restrict_univ])
  have hnormB : B Set.univ = ∫⁻ z, b z :=
    (withDensity_apply _ MeasurableSet.univ).trans (by rw [Measure.restrict_univ])
  have hnormC : C Set.univ = ∫⁻ z, c z :=
    (withDensity_apply _ MeasurableSet.univ).trans (by rw [Measure.restrict_univ])
  have hn : (∫⁻ z, c z) = (∫⁻ z, a z) * (∫⁻ z, b z) := by
    rw [← hnormC, ← hnormA, ← hnormB, ← hC,
      Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod]
  change (((∫⁻ z, c z)⁻¹ • C.map (fun z => glue (U ∪ W) z 0)).map U.restrict) =
    (((∫⁻ z, a z)⁻¹ • A.map (fun z => glue U z 0)).map U.restrict)
  have hr : Measurable (U.restrict : Field → (U → ℝ)) := U.continuous_restrict.measurable
  rw [Measure.map_smul _ hr.aemeasurable, Measure.map_smul _ hr.aemeasurable, ← hC,
    Measure.map_map U.continuous_restrict.measurable (measurable_glue _ _),
    Measure.map_map U.continuous_restrict.measurable (measurable_glue _ _), hid, Measure.map_id,
    Measure.map_map ((U.continuous_restrict.measurable).comp (measurable_glue _ _)) e.measurable,
    hfst, Measure.map_fst_prod, smul_smul, hnormB, hn]
  have hbne := normalizer_ne p hg (SiteData.uniform lam 0) W
  congr 1
  rw [ENNReal.mul_inv (Or.inr hbne.2) (Or.inr hbne.1), mul_assoc, ENNReal.inv_mul_cancel hbne.1 hbne.2, mul_one]

end Phi44.Proofs
