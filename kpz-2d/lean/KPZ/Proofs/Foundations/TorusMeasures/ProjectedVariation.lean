module

public import KPZ.Statements.Foundations.TorusMeasures
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-! Half-open torus representatives and their weighted variation (Definition 6.2). -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace KPZ.Foundations

public theorem torusPositionProjection_measurable (l : ℝ≥0∞) (n : ℕ) :
    Measurable (projectPositions l (n := n)) := by
  refine measurable_pi_iff.mpr fun i => (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun j => ?_)
  have hx : Measurable (fun X : Fin n → Plane => X i j) :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) j).measurable.comp
      (measurable_pi_apply i)
  have hcast : Measurable (fun z : ℤ => (z : ℝ)) := measurable_of_countable _
  exact hx.sub (measurable_const.mul (hcast.comp
    ((hx.div_const l.toReal).add_const (1 / 2)).floor))

private theorem positionProjection_add_period {l : ℝ≥0∞} (hl : l.toReal ≠ 0) {n : ℕ}
    (X β : Fin n → Plane) (hβ : ∀ i, β i ∈ lattice l) :
    projectPositions l (X + β) = projectPositions l X := by
  funext i
  obtain ⟨m, hm⟩ := hβ i
  ext j
  have hb : β i j = l.toReal * (m j : ℝ) := (congrArg (fun x : Plane => x j) hm).symm
  change X i j + β i j - l.toReal * (⌊(X i j + β i j) / l.toReal + 1 / 2⌋ : ℝ) =
    X i j - l.toReal * (⌊X i j / l.toReal + 1 / 2⌋ : ℝ)
  rw [hb, add_div, mul_comm l.toReal, mul_div_cancel_right₀ _ hl]
  rw [add_right_comm (X i j / l.toReal), Int.floor_add_intCast, Int.cast_add]
  ring

private theorem positionProjection_sub_mem_lattice (l : ℝ≥0∞) {n : ℕ}
    (X : Fin n → Plane) (i : Fin n) : (projectPositions l X - X) i ∈ lattice l := by
  refine ⟨fun j => -⌊X i j / l.toReal + 1 / 2⌋, ?_⟩
  ext j
  change l.toReal * ((-⌊X i j / l.toReal + 1 / 2⌋ : ℤ) : ℝ) =
    X i j - l.toReal * (⌊X i j / l.toReal + 1 / 2⌋ : ℝ) - X i j
  rw [Int.cast_neg]
  ring

public theorem periodic_comp_torusPositionProjection {l : ℝ≥0∞} {n : ℕ}
    {f : (Fin n → Plane) → ℝ} (hf : IsPeriodicTest l f) :
    f ∘ projectPositions l = f := by
  funext X
  simpa only [Function.comp_apply, add_sub_cancel] using
    hf (projectPositions l X - X) (positionProjection_sub_mem_lattice l X) X

public theorem torusPositionProjection_idempotent {l : ℝ≥0∞} (hl : l.toReal ≠ 0) {n : ℕ} :
    ∀ X : Fin n → Plane, projectPositions l (projectPositions l X) = projectPositions l X := by
  intro X
  simpa only [add_sub_cancel] using positionProjection_add_period hl X
    (projectPositions l X - X) (positionProjection_sub_mem_lattice l X)

private theorem position_sub_projection_mem {n : ℕ} (l : ℝ≥0∞) (X : Fin n → Plane) (i : Fin n) :
    X i - projectPositions l X i ∈ lattice l := by
  refine ⟨fun j => ⌊X i j / l.toReal + 1 / 2⌋, ?_⟩
  ext j
  change l.toReal * (⌊X i j / l.toReal + 1 / 2⌋ : ℝ) =
    X i j - (X i j - l.toReal * (⌊X i j / l.toReal + 1 / 2⌋ : ℝ))
  ring

private theorem projected_tv_le {n : ℕ} (ν : PositionMeasures n) (l : ℝ≥0∞) :
    SignedMeasure.totalVariation (ν.map (projectPositions l)) ≤ ν.totalVariation.map (projectPositions l) := by
  simp only [SignedMeasure.totalVariation_eq_variation]
  exact VectorMeasure.variation_map_le

private theorem projected_variation_duality {l : ℝ≥0∞} (hl : l.toReal ≠ 0) {n : ℕ}
    (ν : PositionMeasures n) (hν : IsProjectedMeasure l ν)
    (W : (Fin n → Plane) → ℝ) (hm : Measurable W) (_ : IsPeriodicTest l W)
    (hW : ∀ X, 0 ≤ W X) (hB : ∃ M : ℝ, ∀ X, W X ≤ M) :
    weightedVariation W ν = ⨆ f : (Fin n → Plane) → ℝ,
      ⨆ (_ : Measurable f), ⨆ (_ : IsPeriodicTest l f), ⨆ (_ : ∀ X, |f X| ≤ W X),
        ENNReal.ofReal |integrateSigned ν f| := by
  classical
  refine le_antisymm ?_ (iSup_le fun f => iSup_le fun _ => iSup_le fun _ => iSup_le fun hf => ?_)
  · obtain ⟨S, hS, hpos, hneg, hp, hn⟩ := ν.toJordanDecomposition_spec
    let P := ν.toJordanDecomposition.posPart
    let N := ν.toJordanDecomposition.negPart
    let g : (Fin n → Plane) → ℝ := S.indicator W - Sᶜ.indicator W
    have hg : Measurable g := (hm.indicator hS).sub (hm.indicator hS.compl)
    have hgb (x) : |g x| = W x := by
      by_cases hx : x ∈ S <;> simp [g, hx, abs_of_nonneg (hW x)]
    have hP : P Sᶜ = 0 := by
      change ν.toJordanDecomposition.posPart Sᶜ = 0
      simp only [hp, SignedMeasure.toMeasureOfZeroLE_apply ν hpos hS hS.compl,
        inter_compl_self, VectorMeasure.empty]
      rfl
    have hN : N S = 0 := by
      change ν.toJordanDecomposition.negPart S = 0
      simp only [hn, SignedMeasure.toMeasureOfLEZero_apply ν hneg hS.compl hS,
        compl_inter_self, VectorMeasure.empty, neg_zero]
      rfl
    have hp' : g =ᵐ[P] W := by
      filter_upwards [ae_iff.mpr hP] with x hx
      have hx' : x ∈ S := by simpa only [mem_compl_iff, not_not] using hx
      simp [g, hx']
    have hn' : g =ᵐ[N] -W := by
      filter_upwards [show ∀ᵐ x ∂N, x ∉ S from ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hN)] with x hx
      simp [g, hx]
    obtain ⟨M, hM⟩ := hB
    have hib (μ : Measure (Fin n → Plane)) [IsFiniteMeasure μ] : Integrable g μ :=
      Integrable.of_bound hg.aestronglyMeasurable M (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, hgb]
        exact hM x)
    have hiP : P.toSignedMeasure.Integrable g := by
      rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
      exact hib P
    have hiN : N.toSignedMeasure.Integrable g := by
      rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
      exact hib N
    have hmul : ContinuousLinearMap.mul ℝ ℝ = (ContinuousLinearMap.lsmul ℝ ℝ).flip := by
      apply ContinuousLinearMap.ext
      intro x
      apply ContinuousLinearMap.ext
      intro y
      exact mul_comm _ _
    have he : integrateSigned ν g = ∫ x, W x ∂ν.totalVariation := by
      have hj : ν = P.toSignedMeasure - N.toSignedMeasure :=
        ν.toSignedMeasure_toJordanDecomposition.symm
      conv_lhs => rw [hj]
      unfold integrateSigned
      rw [VectorMeasure.integral_sub_vectorMeasure hiP hiN, hmul,
        VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure,
        integral_congr_ae hp', integral_congr_ae hn']
      change (∫ x, W x ∂P) - (∫ x, -W x ∂N) = _
      rw [integral_neg]
      change _ = ∫ x, W x ∂(P + N)
      have hi (μ : Measure (Fin n → Plane)) [IsFiniteMeasure μ] : Integrable W μ :=
        Integrable.of_bound hm.aestronglyMeasurable M (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hW x)]
          exact hM x)
      rw [integral_add_measure (hi P) (hi N), sub_neg_eq_add]
    let π := projectPositions l (n := n)
    have hπ := torusPositionProjection_measurable l n
    have hwπ : W ∘ π = W := periodic_comp_torusPositionProjection ‹IsPeriodicTest l W›
    have htest (x) : |(g ∘ π) x| ≤ W x := by
      rw [Function.comp_apply, hgb]
      exact le_of_eq (congrFun hwπ x)
    have hig : ν.Integrable (g ∘ π) := by
      rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
      exact Integrable.of_bound (hg.comp hπ).aestronglyMeasurable M
        (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le ((htest x).trans (hM x)))
    have he' : integrateSigned ν (g ∘ π) = integrateSigned ν g := by
      have h := VectorMeasure.integral_map (B := ContinuousLinearMap.mul ℝ ℝ)
        hπ hg.aestronglyMeasurable hig
      rw [hν] at h
      exact h.symm
    rw [weightedVariation, ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_bound hm.aestronglyMeasurable M
        (ae_of_all _ fun x => (Real.norm_of_nonneg (hW x)).trans_le (hM x)))
      (ae_of_all _ hW), ← he, ← he', ← abs_of_nonneg (show 0 ≤ integrateSigned ν (g ∘ π) by
        rw [he', he]; exact integral_nonneg hW)]
    exact le_iSup_of_le (g ∘ π) (le_iSup_of_le (hg.comp hπ) (le_iSup_of_le
      (fun β hβ X => congrArg g (positionProjection_add_period hl X β hβ)) (le_iSup (fun _ : ∀ X, |(g ∘ π) X| ≤ W X => ENNReal.ofReal |integrateSigned ν (g ∘ π)|) htest)))
  · have h := VectorMeasure.enorm_integral_le_lintegral_enorm
        (μ := ν) (B := ContinuousLinearMap.mul ℝ ℝ) (f := f)
    simp only [← ofReal_norm, ContinuousLinearMap.opNorm_mul, ENNReal.ofReal_one, one_mul,
      ← SignedMeasure.totalVariation_eq_variation, Real.norm_eq_abs] at h
    exact h.trans
      (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hf x))

private theorem positionProjection_eq_self {n : ℕ} {k : ℕ} {L : ℝ}
    (hL : max 1 (2 * (k : ℝ)) < L) (X : Fin n → Plane) (hX : ∀ i j, |X i j| ≤ k) :
    projectPositions (ENNReal.ofReal L) X = X := by
  have hL₀ : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left ..) |>.trans hL
  have h2 := (le_max_right (1 : ℝ) (2 * k)).trans_lt hL
  funext i
  ext j
  have hh := abs_le.mp (hX i j)
  change X i j - (ENNReal.ofReal L).toReal *
    (⌊X i j / (ENNReal.ofReal L).toReal + 1 / 2⌋ : ℝ) = X i j
  rw [ENNReal.toReal_ofReal hL₀.le, Int.floor_eq_zero_iff.mpr ⟨?_, ?_⟩]
  · simp
  · have h := (le_div_iff₀ hL₀).2 (show -(1 / 2 : ℝ) * L ≤ X i j by linarith [hh.1])
    linarith
  · have h := (div_lt_iff₀ hL₀).2 (show X i j < (1 / 2 : ℝ) * L by linarith [hh.2])
    linarith

private theorem positionVariation_restrict_map {A : Type} [MeasurableSpace A]
    (ν : SignedMeasure A) {π : A → A} (hπ : Measurable π) {S : Set A}
    (hS : MeasurableSet S) (hfix : ∀ X ∈ S, π X = X) :
    (ν.restrict S).map π = ν.restrict S := by
  ext T hT
  rw [VectorMeasure.map_apply _ hπ hT, VectorMeasure.restrict_apply _ hS (hπ hT),
    VectorMeasure.restrict_apply _ hS hT]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage]
  exact and_congr_left fun hx => by
    rw [hfix x hx]

private theorem positionVariation_split_map {A : Type} [MeasurableSpace A]
    (ν : SignedMeasure A) {π : A → A} (hπ : Measurable π) {S : Set A}
    (hS : MeasurableSet S) (hfix : ∀ X ∈ S, π X = X) :
    ν = ν.map π + (ν.restrict Sᶜ - (ν.restrict Sᶜ).map π) := by
  let R := ν.restrict Sᶜ
  have hsplit : ν = ν.restrict S + R := (VectorMeasure.restrict_add_restrict_compl (v := ν) hS).symm
  have hmap := positionVariation_restrict_map ν hπ hS hfix
  calc
    ν = ν.restrict S + R := hsplit
    _ = ν.restrict S + (R.map π + (R - R.map π)) := by
      rw [add_comm (R.map π) (R - R.map π), sub_add_cancel]
    _ = _ := by
      rw [← add_assoc, ← hmap, ← VectorMeasure.map_add, ← hsplit]

private theorem positionVariation_map_mass_le {A : Type} [MeasurableSpace A]
    (ν : SignedMeasure A) {π : A → A} (hπ : Measurable π) :
    (ν.map π).variation univ ≤ ν.variation univ := by
  have hh := VectorMeasure.variation_map_le (μ := ν) (φ := π) univ
  rwa [Measure.map_apply hπ MeasurableSet.univ, preimage_univ] at hh

private theorem positionVariation_split_bound {A : Type} [MeasurableSpace A]
    (ν τ R : SignedMeasure A) {π : A → A} (hπ : Measurable π)
    (hid : ν = τ + (R - R.map π)) :
    ν.variation univ ≤ τ.variation univ + (R.variation univ + R.variation univ) := by
  have ha : (τ + (R - R.map π)).variation univ ≤
      τ.variation univ + (R - R.map π).variation univ :=
    VectorMeasure.variation_add_le (μ := τ) (ν := R - R.map π) univ
  have hb : (R - R.map π).variation univ ≤ R.variation univ + (R.map π).variation univ :=
    VectorMeasure.variation_sub_le (μ := R) (ν := R.map π) univ
  have hc : (R.map π).variation univ ≤ R.variation univ := positionVariation_map_mass_le R hπ
  rw [hid]
  exact ha.trans (add_le_add le_rfl (hb.trans (add_le_add le_rfl hc)))

private theorem positionVariation_le_of_fixed {A : Type} [MeasurableSpace A] (ν : SignedMeasure A)
    {π : A → A} (hπ : Measurable π) {S : Set A}
    (hS : MeasurableSet S) (hfix : ∀ X ∈ S, π X = X) {ε : ℝ≥0∞}
    (hk : ν.totalVariation Sᶜ + ν.totalVariation Sᶜ ≤ ε) :
    ν.totalVariation univ ≤ SignedMeasure.totalVariation (ν.map π) univ + ε := by
  let R : SignedMeasure A := ν.restrict Sᶜ
  have hid : ν = ν.map π + (R - R.map π) := positionVariation_split_map ν hπ hS hfix
  have hR : R.variation univ = ν.totalVariation Sᶜ := by
    change (ν.restrict Sᶜ).variation univ = _
    rw [VectorMeasure.variation_restrict hS.compl, Measure.restrict_apply_univ,
      SignedMeasure.totalVariation_eq_variation]
  rw [SignedMeasure.totalVariation_eq_variation ν,
    SignedMeasure.totalVariation_eq_variation (ν.map π)]
  have hb : R.variation univ + R.variation univ ≤ ε := by
    rw [hR]
    exact hk
  exact (positionVariation_split_bound ν (ν.map π) R hπ hid).trans (add_le_add le_rfl hb)

private theorem variation_positionProjection_limit (n : ℕ) (ν : PositionMeasures n) :
    Tendsto (fun L : ℝ => weightedVariation 1 (ν.map (projectPositions (ENNReal.ofReal L))))
      atTop (𝓝 (weightedVariation 1 ν)) := by
  simp only [weightedVariation, Pi.one_apply, ENNReal.ofReal_one, lintegral_one]
  let Q (k : ℕ) : Set (Fin n → Plane) := {X | ∀ i j, |X i j| ≤ k}
  have hQ (k : ℕ) : MeasurableSet (Q k) := by
    have hc (i : Fin n) (j : Fin 2) : Measurable (fun X : Fin n → Plane => X i j) :=
      (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) j).measurable.comp
        (measurable_pi_apply i)
    have hm (i : Fin n) (j : Fin 2) : Measurable (fun X : Fin n → Plane => |X i j|) := by
      simpa only [Real.norm_eq_abs] using (hc i j).norm
    simp only [Q, ofPred_forall]
    exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j => (hm i j) measurableSet_Iic))
  have hmono : Monotone Q := fun a b hab X hX i j => (hX i j).trans (Nat.cast_le.mpr hab)
  have hcover : ⋃ k, Q k = univ := by
    refine eq_univ_of_forall fun X => mem_iUnion.mpr ?_
    obtain ⟨k, hk⟩ := exists_nat_ge (∑ i : Fin n, ∑ j : Fin 2, |X i j|)
    refine ⟨k, fun i j => ?_⟩
    exact (Finset.single_le_sum (f := fun b => |X i b|) (fun b _ => abs_nonneg (X i b))
      (Finset.mem_univ j)).trans ((Finset.single_le_sum (fun a _ =>
        Finset.sum_nonneg fun b _ => abs_nonneg (X a b)) (Finset.mem_univ i)).trans hk)
  have htend : Tendsto (fun k => ν.totalVariation (Q k)) atTop (𝓝 (ν.totalVariation univ)) :=
    hcover ▸ tendsto_measure_iUnion_atTop hmono
  have htail : Tendsto (fun k => ν.totalVariation (Q k)ᶜ) atTop (𝓝 0) := by
    simp_rw [measure_compl (hQ _) (measure_ne_top _ _)]
    exact (ENNReal.tendsto_const_sub_nhds_zero_iff (measure_ne_top _ _)
      (fun _ => measure_mono (subset_univ _))).2 htend
  have hup (L : ℝ) : SignedMeasure.totalVariation (ν.map (projectPositions (ENNReal.ofReal L))) univ ≤
      ν.totalVariation univ := by
    refine (projected_tv_le ν _ univ).trans ?_
    rw [Measure.map_apply (torusPositionProjection_measurable _ _) MeasurableSet.univ, preimage_univ]
  apply (ENNReal.tendsto_const_sub_nhds_zero_iff (measure_ne_top _ _) hup).1
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hh := (ENNReal.tendsto_nhds_zero.mp (show Tendsto (fun k => ν.totalVariation (Q k)ᶜ + ν.totalVariation (Q k)ᶜ) atTop (𝓝 0) by
    simpa only [add_zero] using htail.add htail)) ε hε
  obtain ⟨k, hk⟩ := hh.exists
  filter_upwards [eventually_gt_atTop (max 1 (2 * (k : ℝ)))] with L hL
  exact tsub_le_iff_right.mpr (by
    rw [add_comm]
    exact positionVariation_le_of_fixed ν (torusPositionProjection_measurable _ n) (hQ k) (fun X hX => positionProjection_eq_self hL X hX) hk)

public theorem projectedPositionVariation : ProjectedPositionVariation.Stmt := by
  refine ⟨?_, variation_positionProjection_limit⟩
  intro l hl hlt n
  have hl₀ := (ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hl)) hlt.ne).ne'
  exact ⟨torusPositionProjection_measurable l n, torusPositionProjection_idempotent hl₀,
    fun β hβ X => positionProjection_add_period hl₀ X β hβ,
    position_sub_projection_mem l, fun ν => projected_tv_le ν l,
    fun ν hν W hm hp hn hB => projected_variation_duality hl₀ ν hν W hm hp hn hB⟩

end KPZ.Foundations
