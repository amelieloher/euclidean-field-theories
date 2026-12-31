module

public import KPZ.Proofs.Sec10.Localisation.StationaryFree
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Split.Gluing
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! The averaged endpoint moment from the power tail, Section 10.4. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace KPZ.LocalisationProof

private theorem lintegral_power_tail (q C : ℝ) (hq : 1 ≤ q) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {X : Ω → ℝ}, Measurable X → (∀ ω, 0 ≤ X ω) →
      (∀ z : ℝ, 1 ≤ z → P {ω | z < X ω} ≤ ENNReal.ofReal (C * z ^ (-(q + 1)))) →
      (∫⁻ ω, ENNReal.ofReal (X ω ^ q) ∂P) ≤ ENNReal.ofReal (B ^ q) := by
  let U := ∫⁻ z in Ioo (0 : ℝ) 1, (1 : ℝ≥0∞)
  let V := ∫⁻ z in Ioi (1 : ℝ), ENNReal.ofReal (z ^ (-2 : ℝ))
  have hU : U ≠ ⊤ := by
    dsimp only [U]
    rw [lintegral_const, Measure.restrict_apply_univ, one_mul, Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hV : V ≠ ⊤ := by
    have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
    have hp : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] (fun z : ℝ => z ^ (-2 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      exact Real.rpow_nonneg (zero_le_one.trans hz.le) _
    exact ((hasFiniteIntegral_iff_ofReal hp).mp hi.hasFiniteIntegral).ne
  let A := ENNReal.ofReal q * (U + ENNReal.ofReal C * V)
  have hAfin : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨hU, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV⟩)
  let B := max 1 (A.toReal ^ q⁻¹)
  have hq₀ : 0 < q := by linarith
  refine ⟨B, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro Ω _ P _ X hX hXp ht
  have hsplit : Ioi (0 : ℝ) = Ioo 0 1 ∪ Icc 1 1 ∪ Ioi 1 := by
    ext z
    simp only [mem_union, mem_Ioi, mem_Ioo, mem_Icc]
    constructor
    · intro hz
      rcases lt_trichotomy z 1 with h | h | h
      · exact Or.inl (Or.inl ⟨hz, h⟩)
      · exact Or.inl (Or.inr ⟨h.ge, h.le⟩)
      · exact Or.inr h
    · rintro ((h | h) | h)
      · exact h.1
      · linarith [h.1]
      · linarith
  let f (z : ℝ) := P {ω | z < X ω} * ENNReal.ofReal (z ^ (q - 1))
  have he : (∫⁻ z in Ioi (0 : ℝ), f z) ≤ U + ENNReal.ofReal C * V := by
    rw [hsplit]
    refine (lintegral_union_le f _ _).trans ?_
    have hinner : (∫⁻ z in Ioo (0 : ℝ) 1, f z) ≤ U := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      refine (mul_le_mul (prob_le_one : P {ω | z < X ω} ≤ 1) ?_ zero_le zero_le).trans_eq (one_mul _)
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one hz.1.le hz.2.le (by linarith))
    have hsingle : (∫⁻ z in Icc (1 : ℝ) 1, f z) = 0 := by
      rw [Icc_self, Measure.restrict_eq_zero.mpr (measure_singleton 1), lintegral_zero_measure]
    have houter : (∫⁻ z in Ioi (1 : ℝ), f z) ≤ ENNReal.ofReal C * V := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hz₀ : 0 < z := zero_lt_one.trans hz
      refine (mul_le_mul_of_nonneg_right (ht z hz.le) zero_le).trans_eq ?_
      rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (mul_nonneg hC (Real.rpow_nonneg hz₀.le _)),
        mul_assoc, ← Real.rpow_add hz₀, show -(q + 1) + (q - 1) = -2 by ring, ENNReal.ofReal_mul hC]
    have hi := (lintegral_union_le f (Ioo (0 : ℝ) 1) (Icc 1 1)).trans
      (add_le_add hinner hsingle.le)
    exact (add_le_add hi houter).trans_eq (by rw [add_zero])
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul P (Eventually.of_forall hXp) hX.aemeasurable hq₀]
  refine (mul_le_mul_of_nonneg_left he zero_le).trans ?_
  have hpow : A.toReal ≤ B ^ q := calc
    _ = (A.toReal ^ q⁻¹) ^ q := by
      rw [← Real.rpow_mul ENNReal.toReal_nonneg, inv_mul_cancel₀ hq₀.ne', Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hq₀.le
  change A ≤ _
  exact (ENNReal.ofReal_toReal hAfin).symm.le.trans (ENNReal.ofReal_le_ofReal hpow)

/-- The averaged moment bound passes to the conditional radial moment by
monotonicity of the probability-space norms. -/
private theorem kernel_moment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (κ : Kernel Ω Plane) [IsMarkovKernel κ] {p j q B : ℝ}
    (_hp : 1 ≤ p) (hj : 1 ≤ j) (hpq : p ≤ q) (hjq : j ≤ q) (hB : 0 ≤ B)
    (h : (∫⁻ ω, ∫⁻ x, ENNReal.ofReal (‖x‖ ^ q) ∂κ ω ∂P) ≤ ENNReal.ofReal (B ^ q)) :
    let Z := fun ω => (∫⁻ x, ENNReal.ofReal (‖x‖ ^ j) ∂κ ω) ^ j⁻¹
    MemLp Z (ENNReal.ofReal p) P ∧ eLpNorm Z (ENNReal.ofReal p) P ≤ ENNReal.ofReal B := by
  let X (s : ℝ) (ω : Ω) := (∫⁻ x, ENNReal.ofReal (‖x‖ ^ s) ∂κ ω) ^ s⁻¹
  have hq : 0 < q := by linarith
  have hj₀ : 0 < j := by linarith
  have hXm (s : ℝ) : Measurable (X s) :=
    ((continuous_norm.measurable.pow_const s).ennreal_ofReal.lintegral_kernel (κ := κ)).pow_const _
  have hnorm (s : ℝ) (hs : 0 < s) {ν : Measure Plane} :
      eLpNorm (fun x : Plane => ‖x‖) (ENNReal.ofReal s) ν =
        (∫⁻ x, ENNReal.ofReal (‖x‖ ^ s) ∂ν) ^ s⁻¹ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top
      continuous_norm.measurable.aestronglyMeasurable, ENNReal.toReal_ofReal hs.le, one_div]
    simp only [Real.enorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs.le]
  have hXle (ω : Ω) : X j ω ≤ X q ω := by
    change (∫⁻ x, ENNReal.ofReal (‖x‖ ^ j) ∂κ ω) ^ j⁻¹ ≤
      (∫⁻ x, ENNReal.ofReal (‖x‖ ^ q) ∂κ ω) ^ q⁻¹
    rw [← hnorm j hj₀, ← hnorm q hq]
    exact eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hjq)
  have hXq : eLpNorm (X q) (ENNReal.ofReal q) P ≤ ENNReal.ofReal B := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top
      (hXm q).aestronglyMeasurable, ENNReal.toReal_ofReal hq.le, one_div]
    simp only [enorm_eq_self, X, ← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]
    refine (ENNReal.rpow_le_rpow h (inv_nonneg.mpr hq.le)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ B ^ q by positivity) (inv_nonneg.mpr hq.le),
      ← Real.rpow_mul hB, mul_inv_cancel₀ hq.ne', Real.rpow_one]
  have hn : eLpNorm (X j) (ENNReal.ofReal p) P ≤ ENNReal.ofReal B :=
    (eLpNorm_mono_enorm (hXm j).aestronglyMeasurable
      (fun ω => by simpa only [enorm_eq_self] using hXle ω)).trans
      ((eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq)).trans hXq)
  change MemLp (X j) (ENNReal.ofReal p) P ∧ eLpNorm (X j) (ENNReal.ofReal p) P ≤ _
  exact ⟨hn.trans_lt ENNReal.ofReal_lt_top, hn⟩

/-- The quenched moment bound from the annealed endpoint tail. -/
public theorem endpoint_moment (p j C : ℝ) (hp : 1 ≤ p) (hj : 1 ≤ j) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] (κ : Kernel Ω Plane) [IsMarkovKernel κ] {R : ℝ}, 0 < R →
      (∀ M : ℝ, 1 ≤ M → (∫⁻ ω, κ ω {x | M * R < ‖x‖} ∂P) ≤
        ENNReal.ofReal (C * M ^ (-(max p j + 1)))) →
      let Z := fun ω => (∫⁻ x, ENNReal.ofReal (‖x‖ ^ j) ∂κ ω) ^ j⁻¹
      MemLp Z (ENNReal.ofReal p) P ∧ eLpNorm Z (ENNReal.ofReal p) P ≤ ENNReal.ofReal (B * R) := by
  let q := max p j
  have hpq : p ≤ q := le_max_left _ _
  have hjq : j ≤ q := le_max_right _ _
  have hq := hp.trans hpq
  have hq₀ := zero_lt_one.trans_le hq
  obtain ⟨B, hB, hTail⟩ := lintegral_power_tail q C hq hC
  refine ⟨B, hB, ?_⟩
  intro Ω _ P _ κ _ R hR ht
  let X : Ω × Plane → ℝ := fun z => ‖z.2‖ / R
  let Q := P ⊗ₘ κ
  have hXm : Measurable X := measurable_snd.norm.div_const R
  have hXp (z : Ω × Plane) : 0 ≤ X z := div_nonneg (norm_nonneg _) hR.le
  have hQt (M : ℝ) (hM : 1 ≤ M) :
      Q {z | M < X z} ≤ ENNReal.ofReal (C * M ^ (-(q + 1))) := by
    have he : {z | M < X z} = univ ×ˢ {x | M * R < ‖x‖} := by
      ext z
      simp only [X, mem_ofPred_eq, mem_prod, mem_univ, true_and, lt_div_iff₀ hR]
    rw [he, Measure.compProd_apply_prod MeasurableSet.univ
      (measurableSet_lt measurable_const continuous_norm.measurable), Measure.restrict_univ]
    exact ht M hM
  have hfin := hTail (P := Q) hXm hXp hQt
  have hmoment : (∫⁻ ω, ∫⁻ x, ENNReal.ofReal (‖x‖ ^ q) ∂κ ω ∂P) ≤
      ENNReal.ofReal ((B * R) ^ q) := by
    have h := mul_le_mul_of_nonneg_left hfin (show 0 ≤ ENNReal.ofReal (R ^ q) by exact zero_le)
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), ← Real.mul_rpow hR.le hB.le, mul_comm R B,
      ← lintegral_const_mul _ (hXm.pow_const q).ennreal_ofReal] at h
    convert h using 1
    rw [← Measure.lintegral_compProd (μ := P) (κ := κ) (f := fun z : Ω × Plane =>
      ENNReal.ofReal (‖z.2‖ ^ q)) (measurable_snd.norm.pow_const q).ennreal_ofReal]
    exact lintegral_congr fun z => by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), ← Real.mul_rpow hR.le (hXp z)]
      congr 2
      exact ((mul_comm R (X z)).trans (div_mul_cancel₀ _ hR.ne')).symm
  exact kernel_moment κ hp hj hpq hjq (mul_nonneg hB.le hR.le) hmoment

private theorem bridge_initial_ae {b : ℝ} (x y : Plane) :
    ∀ᵐ X ∂bridge 0 b x y, X 0 = x := by
  have hm : Measurable (bridgePath 0 b x y) :=
    (Foundations.Measurability.measurable_bridgePath 0 b).comp
      (measurable_prodMk_left (x := (x, y)))
  rw [bridge, ae_map_iff hm.aemeasurable
    (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)]
  filter_upwards [Foundations.split_bridge_endpoints] with a ha
  simp [bridgePath, ha.1]

private theorem endpoint_tail_le_bridge {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → Height} {b D : ℝ} (hb : 0 < b) :
    (∫⁻ ω, maximiser b (H ω) 0 {x | D < ‖x‖} ∂P) ≤
      ∫⁻ ω, ∫⁻ x, bridge 0 b x 0 (segmentExcursion 0 b D 0) ∂maximiser b (H ω) 0 ∂P := by
  let A : Set Plane := {x | D < ‖x‖}
  have hA : MeasurableSet A := measurableSet_lt measurable_const continuous_norm.measurable
  refine lintegral_mono fun ω => ?_
  change maximiser b (H ω) 0 A ≤ _
  rw [← lintegral_indicator_one hA]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx, Pi.one_apply]
    have hae : ∀ᵐ X ∂bridge 0 b x 0, X ∈ segmentExcursion 0 b D 0 := by
      filter_upwards [bridge_initial_ae x 0] with X hX
      exact ⟨0, ⟨le_rfl, hb.le⟩, by simpa only [sub_zero, hX] using (show D < ‖x‖ from hx)⟩
    let := Foundations.Measurability.isProbabilityMeasure_bridge 0 b x 0
    have he : segmentExcursion 0 b D 0 =ᵐ[bridge 0 b x 0] (univ : Set Path) :=
      hae.mono fun X hX => propext ⟨fun _ => mem_univ X, fun _ => hX⟩
    rw [measure_congr he, measure_univ]
  · rw [indicator_of_notMem hx]
    exact zero_le

/-- The moment corollary at a stationary start. -/
public theorem stationary_endpoint_moment (η : Mollifier) (Cw : ℝ) (hw₁ : 1 ≤ Cw) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ p : ℝ, 1 ≤ p → ∀ j : ℝ, 1 ≤ j → ∃ Cj : ℝ, 0 < Cj ∧
    ∀ (l : ℝ≥0∞), 8 ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
      (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
    ∀ (d v : ℝ), TwoSidedWindow Cw d v →
    ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    ∀ H : Ωl → Height, Measurable H → Pl.map H = μ →
    Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξl (Ici 0 ×ˢ univ)) Pl →
    ∀ b : ℝ, 1 ≤ b → K * growthRadius η d v P ξ (max b 2) ≤ l.toReal →
      let Z := fun ω => (∫⁻ x, ENNReal.ofReal (‖x‖ ^ j) ∂maximiser b (H ω) 0) ^ j⁻¹
      MemLp Z (ENNReal.ofReal p) Pl ∧
        eLpNorm Z (ENNReal.ofReal p) Pl ≤ ENNReal.ofReal (Cj * growthRadius η d v P ξ (max b 2)) := by
  obtain ⟨K, hK, hfree⟩ := stationary_free_end η Cw hw₁
  refine ⟨K, hK, ?_⟩
  intro p hp j hj
  let q := max p j + 1
  obtain ⟨C, hC, hfree⟩ := hfree q (by dsimp only [q]; linarith [le_max_left p j])
  obtain ⟨Cj, hCj, hmom⟩ := endpoint_moment p j C hp hj hC.le
  refine ⟨Cj, hCj, ?_⟩
  intro l hl₈ hlt Ω _ P _ ξ hξ Ωl _ Pl _ ξl hξl d v hw μ hμ H hH hmap hind b hb hside
  let R := growthRadius η d v P ξ (max b 2)
  have hR : 0 < R := by
    apply Real.sqrt_pos.2
    exact mul_pos (zero_lt_one.trans_le (hb.trans (le_max_left _ _)))
      (zero_lt_one.trans_le (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
  have hb₀ := zero_lt_one.trans_le hb
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_ofReal (hw.d_le_one.trans
    (by norm_num : (1 : ℝ) ≤ 8))).trans (by simpa using hl₈)
  have hl := (ENNReal.ofReal_pos.2 hw.d_pos).trans_le hdl
  have hper := (Foundations.StationaryProof.start_support hl hlt hμ hH hmap).mono fun _ h => h.1
  obtain ⟨ν, hν, hνeq, _, ht⟩ := hfree l hl₈ hlt Ω P ξ hξ Ωl Pl ξl hξl d v hw μ hμ H
    hH hmap hind 0 b le_rfl hb (by simpa only [zero_add] using hside) 0
  have hνeq' : ∀ᵐ ω ∂Pl, ν ω = (maximiser (0 + b - 0) (H ω) 0).prod (Measure.dirac 0) :=
    hνeq.mono fun ω hω => by simpa only [sub_zero] using hω
  obtain ⟨_, heval⟩ := free_end_law (η := η) (a := 0) (t := 0) hlt hξl
    hw.d_pos hw.v_pos.le hdl le_rfl hb₀ 0 hH hper ν hν hνeq'
  have hflow (ω : Ωl) : flow η d v ξl 0 0 (H ω) ω = H ω := by
    have he : evolve η d v ξl 0 0 (H ω) ω = H ω := by
      funext y
      rw [evolve, ite_eq_right (lt_irrefl (0 : ℝ))]
    rw [flow, he]
    exact ContinuousMap.coe_injective (toHeight_of_continuous (H ω).continuous)
  obtain ⟨κ, hκ, hκeq⟩ := Foundations.maximiserMeasurable.2.2.2 b hb₀ l hl hlt 0
  let κH : Kernel Ωl Plane := κ.comap H hH
  have hae : ∀ᵐ ω ∂Pl, κH ω = maximiser b (H ω) 0 := by
    filter_upwards [hper] with ω hω
    exact hκeq _ hω
  have htail (M : ℝ) (hM : 1 ≤ M) :
      (∫⁻ ω, κH ω {x | M * R < ‖x‖} ∂Pl) ≤ ENNReal.ofReal (C * M ^ (-q)) := by
    rw [lintegral_congr_ae (hae.mono fun ω hω => congrArg (fun Q : Measure Plane => Q _) hω)]
    refine (endpoint_tail_le_bridge hb₀).trans ?_
    have he := heval (M * R)
    simp only [zero_add, hflow] at he
    rw [← he]
    simpa only [zero_add, R] using ht M hM
  have hm := hmom κH hR htail
  dsimp only at hm ⊢
  have hZ : (fun ω => (∫⁻ x, ENNReal.ofReal (‖x‖ ^ j) ∂κH ω) ^ j⁻¹) =ᵐ[Pl]
      (fun ω => (∫⁻ x, ENNReal.ofReal (‖x‖ ^ j) ∂maximiser b (H ω) 0) ^ j⁻¹) :=
    hae.mono fun ω hω => by
      dsimp only
      rw [hω]
  rw [← eLpNorm_congr_ae hZ]
  exact ⟨MemLp.ae_eq hZ hm.1, hm.2⟩

end KPZ.LocalisationProof
