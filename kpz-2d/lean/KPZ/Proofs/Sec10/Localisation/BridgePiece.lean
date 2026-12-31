module

public import KPZ.Proofs.Sec10.Localisation.Middle
public import KPZ.Proofs.Sec10.Localisation.ProductRemoval
public import KPZ.Proofs.Sec10.Localisation.Free
import KPZ.Proofs.Sec10.Localisation.Short
import KPZ.Proofs.Foundations.BridgeTail
import KPZ.Proofs.Foundations.Split.Gluing
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Sec08.StationaryRemoval.Laws
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Common.Bridge

/-! The excursion between the last mesh points of the localisation argument,
Step 3 of the proof of Proposition 10.5. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace KPZ.LocalisationProof

open Foundations

/-- An excursion despite the positions at both ends being inside the smaller
disk. -/
@[expose] public def betweenExcursion (a b R : ℝ) (y : Plane) : Set Path :=
  segmentExcursion a b R y ∩ {X | ‖X a - y‖ ≤ 3 * R / 4 ∧ ‖X b - y‖ ≤ 3 * R / 4}

public theorem measurable_betweenExcursion (a b R : ℝ) (y : Plane) :
    MeasurableSet (betweenExcursion a b R y) :=
  (measurable_segmentExcursion ..).inter ((measurableSet_le
    ((ContinuousMap.measurable_eval a).sub_const y).norm measurable_const).inter
    (measurableSet_le ((ContinuousMap.measurable_eval b).sub_const y).norm measurable_const))

public theorem betweenExcursion_clamp {a b R : ℝ} (hab : a ≤ b) (y : Plane) :
    Path.clamp a b ⁻¹' betweenExcursion a b R y = betweenExcursion a b R y := by
  ext X
  have he : Path.clamp a b X ∈ segmentExcursion a b R y ↔ X ∈ segmentExcursion a b R y := by
    change (∃ s ∈ Icc a b, R < ‖Path.clamp a b X s - y‖) ↔
      (∃ s ∈ Icc a b, R < ‖X s - y‖)
    exact ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, KPZ.clamp_eval_inside hs.1 hs.2 X ▸ h⟩,
      fun ⟨s, hs, h⟩ => ⟨s, hs, KPZ.clamp_eval_inside hs.1 hs.2 X ▸ h⟩⟩
  simp only [mem_preimage, betweenExcursion, mem_inter_iff, mem_ofPred_eq,
    he, KPZ.clamp_eval_inside le_rfl hab, KPZ.clamp_eval_inside hab le_rfl]

/-- Uniform bridge excursion estimate when both endpoints stay inside
the smaller disk. -/
public theorem between_bridge_tail :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∀ {a b R : ℝ}, a < b → 0 ≤ R → ∀ x w y : Plane,
        bridge a b x w (betweenExcursion a b R y) ≤
          ENNReal.ofReal (C * Real.exp (-(c * (R ^ 2 / (16 * (b - a)))))) := by
  obtain ⟨C, c, hc, htail⟩ := stdBridgeTail
  refine ⟨max C 0, c, le_max_right _ _, hc, ?_⟩
  intro a b R hab hR x w y
  let E := betweenExcursion a b R y
  let D := R / (4 * Real.sqrt (b - a))
  have hd : 0 ≤ D := by positivity
  have hm : Measurable (bridgePath a b x w) :=
    (Measurability.measurable_bridgePath a b).comp (measurable_prodMk_left (x := (x, w)))
  rw [bridge, Measure.map_apply hm (measurable_betweenExcursion ..)]
  have he (f : C(I, Plane)) (hf : f 0 = 0 ∧ f 1 = 0)
      (hX : bridgePath a b x w f ∈ E) : ∃ θ : I, D ≤ ‖f θ‖ := by
    have hu : 0 < b - a := sub_pos.2 hab
    obtain ⟨⟨s, _, htail⟩, hleft, hright⟩ := hX
    have he₁ : bridgePath a b x w f a = x := by simp [bridgePath, hf.1]
    have he₂ : bridgePath a b x w f b = w := by simp [bridgePath, hu.ne', hf.2]
    rw [he₁] at hleft
    rw [he₂] at hright
    let θ := projIcc 0 1 zero_le_one ((s - a) / (b - a))
    have hθ₀ : 0 ≤ (θ : ℝ) := θ.2.1
    have hθ₁ : (θ : ℝ) ≤ 1 := θ.2.2
    have hc : bridgePath a b x w f s - y =
        ((1 - (θ : ℝ)) • (x - y) + (θ : ℝ) • (w - y)) + Real.sqrt (b - a) • f θ := by
      change x + (θ : ℝ) • (w - x) + Real.sqrt (b - a) • f θ - y = _
      rw [sub_smul, one_smul, smul_sub, smul_sub, smul_sub]
      abel
    have hchord : ‖(1 - (θ : ℝ)) • (x - y) + (θ : ℝ) • (w - y)‖ ≤ 3 * R / 4 := by
      refine (norm_add_le ..).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ₁), Real.norm_of_nonneg hθ₀]
      have h := add_le_add (mul_le_mul_of_nonneg_left hleft (sub_nonneg.mpr hθ₁))
        (mul_le_mul_of_nonneg_left hright hθ₀)
      linear_combination h
    have hnorm := (norm_add_le ((1 - (θ : ℝ)) • (x - y) + (θ : ℝ) • (w - y))
      (Real.sqrt (b - a) • f θ)).trans
        (add_le_add_left hchord _)
    rw [hc] at htail
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hnorm
    refine ⟨θ, (div_le_iff₀ (by positivity : 0 < 4 * Real.sqrt (b - a))).2 ?_⟩
    nlinarith only [htail, hnorm]
  have hae : bridgePath a b x w ⁻¹' E ≤ᵐ[stdBridge] {f : C(I, Plane) | ∃ θ : I, D ≤ ‖f θ‖} := by
    filter_upwards [split_bridge_endpoints] with f hf
    exact fun h => he f hf h
  refine (measure_mono_ae hae).trans ((htail D hd).trans (ENNReal.ofReal_le_ofReal ?_))
  have hD : D ^ 2 = R ^ 2 / (16 * (b - a)) := by
    dsimp only [D]
    rw [div_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab.le)]
    norm_num
  rw [hD, neg_mul]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-- Removing the two halves of the final mesh interval gives an ordinary
bridge between its endpoints. -/
public theorem last_piece_tail (η : Mollifier) (Cw : ℝ) (hw₁ : 1 ≤ Cw) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ}, IsRegularWhiteNoise l ξ P →
      ∀ {d v : ℝ}, TwoSidedWindow Cw d v → 8 ≤ l → ENNReal.ofReal d ≤ l →
      ∀ (μ : Measure Height) [IsProbabilityMeasure μ],
      ∀ (κ : Kernel Height (Plane × Plane)) [IsMarkovKernel κ],
      ∀ {a b t h R : ℝ}, 0 ≤ a → a < b → b ≤ t → 1 ≤ h → b - a ≤ 4 → 0 ≤ R →
      ∀ y : Plane,
        let Q := μ.prod P
        let ζ : NoiseSpace l → Height × Ω → ℝ := fun f q => ξ f q.2
        let ν := κ.comap (Prod.fst : Height × Ω → Height) measurable_fst
        sampledLaw η d v Q ζ (Icc (-2) t) (-2) (t + h) ν
          (Prod.snd ⁻¹' betweenExcursion a b R y) ≤ ENNReal.ofReal (C * Real.exp (-(c * R ^ 2))) := by
  obtain ⟨C, c, hC, hc, hbr⟩ := between_bridge_tail
  obtain ⟨B, hB, hrem⟩ := product_removal η Cw hw₁ 2
  refine ⟨B * C ^ (1 / 4 : ℝ), c / 256, by positivity, by positivity, ?_⟩
  intro Ω _ P _ l ξ hξ d v hw hl₈ hdl μ _ κ _ a b t h R ha hab hbt hh hlen hR y Q ζ ν
  let m := (a + b) / 2
  let d₀ := (b - a) / 4
  let aL : Fin 2 → ℝ := ![a - d₀, m - d₀]
  let aR : Fin 2 → ℝ := ![m + d₀, b + d₀]
  have hgeom (i : Fin 2) : -2 ≤ aL i ∧ aL i < aR i ∧ aR i ≤ t + h ∧ aR i - aL i ≤ 4 := by
    fin_cases i
    · change -2 ≤ a - d₀ ∧ a - d₀ < m + d₀ ∧ m + d₀ ≤ t + h ∧ m + d₀ - (a - d₀) ≤ 4
      dsimp only [m, d₀]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · change -2 ≤ m - d₀ ∧ m - d₀ < b + d₀ ∧ b + d₀ ≤ t + h ∧ b + d₀ - (m - d₀) ≤ 4
      dsimp only [m, d₀]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hmid : (⋃ i, middleHalf (aL i) (aR i)) = Icc a b := by
    have he (i : Fin 2) : middleHalf (aL i) (aR i) = ![Icc a m, Icc m b] i := by
      fin_cases i
      · change middleHalf (a - d₀) (m + d₀) = Icc a m
        unfold middleHalf
        congr 1 <;> dsimp only [m, d₀] <;> ring
      · change middleHalf (m - d₀) (b + d₀) = Icc m b
        unfold middleHalf
        congr 1 <;> dsimp only [m, d₀] <;> ring
    simp_rw [he]
    rw [← Icc_union_Icc_eq_Icc (show a ≤ m by dsimp only [m]; linarith)
      (show m ≤ b by dsimp only [m]; linarith)]
    ext x
    simp only [mem_iUnion, mem_union]
    exact ⟨fun ⟨i, hi⟩ => by fin_cases i <;> first | exact Or.inl hi | exact Or.inr hi,
      fun h₀ => h₀.elim (fun h₀ => ⟨0, h₀⟩) (fun h₀ => ⟨1, h₀⟩)⟩
  let E := betweenExcursion a b R y
  have hE : MeasurableSet E := measurable_betweenExcursion ..
  let I₁ := Icc (-2 : ℝ) a
  let I₂ := Icc b t
  have hI : Icc (-2) t \ Icc a b =ᵐ[volume] I₁ ∪ I₂ := by
    filter_upwards [(volume : Measure ℝ).ae_ne a, (volume : Measure ℝ).ae_ne b] with x hxa hxb
    apply propext
    simp only [Set.mem_sdiff, I₁, I₂, mem_union, mem_Icc, not_and_or, not_le]
    constructor
    · rintro ⟨⟨hl, hr⟩, h | h⟩
      · exact Or.inl ⟨hl, h.le⟩
      · exact Or.inr ⟨h.le, hr⟩
    · rintro (⟨hl, hr⟩ | ⟨hl, hr⟩)
      · exact ⟨⟨hl, by linarith⟩, Or.inl (lt_of_le_of_ne hr hxa)⟩
      · exact ⟨⟨by linarith, hr⟩, Or.inr (lt_of_le_of_ne hl hxb.symm)⟩
  have he := sampled_active_congr (η := η) (P := Q) (ξ := ζ)
    hw.d_pos hw.v_pos.le ((ENNReal.ofReal_pos.2 hw.d_pos).trans_le hdl)
    (measurableSet_Icc.diff measurableSet_Icc) (measurableSet_Icc.union measurableSet_Icc)
    hI (-2) (t + h) ν
  have hle := hrem hξ hw hl₈ hdl μ κ («I» := Icc (-2) t) (s := -2) (u := t + h)
    (by linarith) measurableSet_Icc (Metric.isBounded_Icc _ _) aL aR hgeom E hE
  change sampledLaw η d v Q ζ (Icc (-2) t) (-2) (t + h) ν (Prod.snd ⁻¹' E) ≤
    ENNReal.ofReal B * sampledLaw η d v Q ζ (Icc (-2) t \ ⋃ i, middleHalf (aL i) (aR i))
      (-2) (t + h) ν (Prod.snd ⁻¹' E) ^ ((2 : ℝ)⁻¹ ^ (2 : ℕ)) at hle
  rw [hmid, he] at hle
  have hmass : ∀ᵐ ω ∂Q, mass η d v ζ (I₁ ∪ I₂) (-2) (t + h) ν ω ≠ 0 ∧
      mass η d v ζ (I₁ ∪ I₂) (-2) (t + h) ν ω ≠ ⊤ := by
    simpa only [mass_eq_pathMass] using
      StationaryRemovalProof.mass_positive_finite_product hξ hw.d_pos hw.v_pos.le hdl μ κ
        (measurableSet_Icc.union measurableSet_Icc) (-2) (t + h) (G := 1) measurable_one
        (fun _ => zero_lt_one) (fun _ => le_rfl)
  let G := E.indicator (1 : Path → ℝ≥0∞)
  have hg (x w : Plane) : (∫⁻ X, G X ∂bridge a b x w) ≤
      ENNReal.ofReal (C * Real.exp (-(c * (R ^ 2 / 64)))) := by
    change (∫⁻ X, E.indicator (1 : Path → ℝ≥0∞) X ∂bridge a b x w) ≤ _
    rw [lintegral_indicator_one hE]
    refine (hbr hab hR x w y).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) hC))
    rw [neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (by linarith)) hc.le
  have hsamp := sampled_middle_test (Foundations.StationaryProof.product_noise hξ μ)
    hw.d_pos hw.v_pos.le ((ENNReal.ofReal_pos.2 hw.d_pos).trans_le hdl)
    (show (-2 : ℝ) < a by linarith) hab (show b < t + h by linarith)
    («I» := I₁) (J := I₂) measurableSet_Icc measurableSet_Icc Subset.rfl (Icc_subset_Icc_right (by linarith))
    ν hmass (measurable_one.indicator hE) hg
  have hsamp' : sampledLaw η d v Q ζ (I₁ ∪ I₂) (-2) (t + h) ν (Prod.snd ⁻¹' E) ≤
      ENNReal.ofReal (C * Real.exp (-(c * (R ^ 2 / 64)))) := by
    have hp : (fun q : (Height × Ω) × Path => G (Path.clamp a b q.2)) = (Prod.snd ⁻¹' E).indicator 1 := by
      funext q
      change (Path.clamp a b ⁻¹' betweenExcursion a b R y).indicator
        (1 : Path → ℝ≥0∞) q.2 = (betweenExcursion a b R y).indicator 1 q.2
      rw [betweenExcursion_clamp hab.le y]
    rw [hp, lintegral_indicator_one (measurable_snd hE)] at hsamp
    exact hsamp
  refine hle.trans ((mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hsamp' (by positivity)) zero_le).trans_eq ?_)
  rw [show (2 : ℝ)⁻¹ ^ (2 : ℕ) = 1 / 4 by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC (Real.exp_pos _).le) (by norm_num : (0 : ℝ) ≤ 1 / 4),
    Real.mul_rpow hC (Real.exp_pos _).le, ← Real.exp_mul, ← ENNReal.ofReal_mul hB.le]
  congr 1
  rw [mul_assoc]
  congr 2
  ring_nf

end KPZ.LocalisationProof
