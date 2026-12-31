module

public import SigmaModel.Proofs.FormCalc.NormDual.Test
public import SigmaModel.Proofs.FormCalc.NormDual.Weights

/-!
# FormCalc.NormDual (x.s1213.norm)

The exterior supremum at L4923–L4926 and L7582–L7587. The source is only square integrable,
and bounded exterior weights recover the extended higher moment by truncation.
-/

public section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

namespace SigmaModel.FormCalc.NormDualTools

open Bg

variable {𝕜 : Type} [RCLike 𝕜] {n p t w : ℕ}
  {β r : ℝ} {Q : Finset (Site t w)}

local notation "Ω" => Config (Site t w) n
local notation "Field" => Ω → Idx (Site t w) n p → 𝕜

variable {μ : Measure (Config (Site t w) n)}

private theorem square_le_of_le {a b : ℝ≥0∞} (h : a ^ (2 : ℕ) ≤ b ^ (2 : ℕ)) :
    a ≤ b := by
  exact (ENNReal.rpow_le_rpow_iff (z := (2 : ℝ)) (by norm_num)).mp (by simpa using h)

private theorem exterior_weight_eq {m : ℝ} {v : Ω → ℝ}
    (hv : IsExteriorWeight μ Q m v) (η η' : Ω)
    (he : exterior Q η = exterior Q η') : v η = v η' :=
  hv.exterior η η' fun x hx => congrFun he ⟨x, hx⟩

private theorem weighted_energy_finite (hn : 0 < n) (hμ : μ.bind (condUpdate β Q) = μ)
    (U : Field) (hU : Measurable U) (hUL : MemLp (localArray Q U) 2 μ)
    {m : ℝ} {v : Ω → ℝ} (hv : IsExteriorWeight μ Q m v) :
    (∫⁻ η, ENNReal.ofReal (v η * ‖(boxPair β r Q U η).fst‖ ^ 2) ∂μ) < ∞ := by
  let a := fun η => ‖(boxPair β r Q U η).fst‖
  have ha : Measurable a := (boxPair_representative (Q := Q) (β := β) (r := r) hn U hU).1
  have hb : eLpNorm a 2 μ ≤ eLpNorm (localArray Q U) 2 μ := by
    simpa [slowNorm, a] using slowNorm_le (β := β) (r := r) μ hn hμ U hU 2 le_rfl
  obtain ⟨B, hB⟩ := hv.bounded
  have he : (∫⁻ η, ENNReal.ofReal (a η ^ 2) ∂μ) < ∞ := by
    have hsq := CostAdjoint.eLpNorm_two_sq (μ := μ) ha.aestronglyMeasurable
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    rw [← hsq]
    exact (pow_le_pow_left' hb 2).trans_lt (ENNReal.pow_lt_top hUL.eLpNorm_ne_top.lt_top)
  calc
    _ ≤ ∫⁻ η, ENNReal.ofReal B * ENNReal.ofReal (a η ^ 2) ∂μ := by
      apply lintegral_mono
      intro η
      change ENNReal.ofReal (v η * a η ^ 2) ≤ ENNReal.ofReal B * ENNReal.ofReal (a η ^ 2)
      rw [mul_comm (ENNReal.ofReal B), ← ENNReal.ofReal_mul (sq_nonneg (a η)),
        mul_comm (a η ^ 2) B]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hB η) (sq_nonneg _))
    _ = ENNReal.ofReal B * (∫⁻ η, ENNReal.ofReal (a η ^ 2) ∂μ) :=
      lintegral_const_mul _ (ha.pow_const 2).ennreal_ofReal
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top he

private theorem normalized_test_norm_sq (hn : 0 < n) (hμ : μ.bind (condUpdate β Q) = μ)
    (U Φ : Field) (hU : Measurable U) (hΦ : Measurable Φ) (v : Ω → ℝ) (hv : Measurable v)
    (hv₀ : ∀ η, 0 ≤ v η) (c : ℝ) (hc : 0 ≤ c)
    (hrep : ∀ η, IsClass (((c * √(v η) : ℝ) : 𝕜) • (boxPair β r Q U η).fst)
      (boxArr Q Φ η)) :
    eLpNorm (localArray Q Φ) 2 μ ^ (2 : ℕ) =
      ENNReal.ofReal (c ^ 2) *
        (∫⁻ η, ENNReal.ofReal (v η * ‖(boxPair β r Q U η).fst‖ ^ 2) ∂μ) := by
  rw [localArray_sq_eq hn hμ Φ hΦ _ hrep]
  -- The representative has the class norm, so only scalar multiplication remains.
  have he (η : Ω) :
      ‖((c * √(v η) : ℝ) : 𝕜) • (boxPair β r Q U η).fst‖ ^ 2 =
        c ^ 2 * (v η * ‖(boxPair β r Q U η).fst‖ ^ 2) := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (mul_nonneg hc (Real.sqrt_nonneg _))]
    rw [mul_pow, mul_pow, Real.sq_sqrt (hv₀ η)]
    ring
  simp_rw [he, ENNReal.ofReal_mul (sq_nonneg c)]
  have ha := (boxPair_representative (Q := Q) (β := β) (r := r) hn U hU).1
  exact lintegral_const_mul _ ((hv.mul (ha.pow_const 2)).ennreal_ofReal)

private theorem weighted_energy_le_of_tests (hn : 0 < n) (hμ : μ.bind (condUpdate β Q) = μ)
    (U : Field) (hU : Measurable U) (hUL : MemLp (localArray Q U) 2 μ)
    {m C : ℝ} {v : Ω → ℝ} (hv : IsExteriorWeight μ Q m v)
    (htest : ∀ Φ : Field, Measurable Φ → eLpNorm (localArray Q Φ) 2 μ ≤ 1 →
      ‖∫ η, ((√(v η) : ℝ) : 𝕜) *
        ⟪(boxPair β r Q Φ η).fst, boxCls β Q U η⟫_𝕜 ∂μ‖ ≤ C) :
    (∫⁻ η, ENNReal.ofReal (v η * ‖(boxPair β r Q U η).fst‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal (C ^ 2) := by
  let a := fun η => ‖(boxPair β r Q U η).fst‖
  have ha : Measurable a := (boxPair_representative (Q := Q) (β := β) (r := r) hn U hU).1
  let E := ∫⁻ η, ENNReal.ofReal (v η * a η ^ 2) ∂μ
  have hE : E ≠ ∞ := (weighted_energy_finite (r := r) hn hμ U hU hUL hv).ne
  change E ≤ _
  let N := √E.toReal
  have hN₀ : 0 ≤ N := Real.sqrt_nonneg _
  have hN₂ : N ^ 2 = E.toReal := Real.sq_sqrt ENNReal.toReal_nonneg
  have hEN : E = ENNReal.ofReal (N ^ 2) := by
    rw [hN₂, ENNReal.ofReal_toReal hE]
  by_cases hz : N = 0
  · simp [hEN, hz]
  have hN : 0 < N := lt_of_le_of_ne hN₀ (Ne.symm hz)
  let c := N⁻¹
  have hc : 0 ≤ c := (inv_pos.mpr hN).le
  let d := fun η => c * √(v η)
  have hd : Measurable d := measurable_const.mul hv.measurable.sqrt
  have hdext (η η' : Ω) (he : exterior Q η = exterior Q η') : d η = d η' := by
    simp only [d, exterior_weight_eq hv η η' he]
  obtain ⟨Φ, hΦ, hrep⟩ := exists_weighted_test (β := β) (r := r) hn U hU d hd hdext
  have hnorm : eLpNorm (localArray Q Φ) 2 μ ≤ 1 := by
    apply square_le_of_le
    rw [normalized_test_norm_sq hn hμ U Φ hU hΦ v hv.measurable hv.nonneg c hc hrep]
    change ENNReal.ofReal (c ^ 2) * E ≤ 1 ^ (2 : ℕ)
    rw [hEN, one_pow, ← ENNReal.ofReal_mul (sq_nonneg c), ← mul_pow]
    simp [c, hz]
  have hint : (∫ η, ((√(v η) : ℝ) : 𝕜) *
      ⟪(boxPair β r Q Φ η).fst, boxCls β Q U η⟫_𝕜 ∂μ) = (N : 𝕜) := by
    calc
      _ = ∫ η, ((c * (v η * a η ^ 2) : ℝ) : 𝕜) ∂μ := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro η
        dsimp only
        rw [weighted_test_pairing U Φ d hrep, ← RCLike.ofReal_mul]
        congr 1
        change √(v η) * ((c * √(v η)) * a η ^ 2) = _
        calc
          _ = c * ((√(v η) * √(v η)) * a η ^ 2) := by ring
          _ = _ := by rw [Real.mul_self_sqrt (hv.nonneg η)]
      _ = (N : 𝕜) := by
        rw [integral_ofReal, integral_const_mul,
          integral_eq_lintegral_of_nonneg_ae
            (Eventually.of_forall fun η => mul_nonneg (hv.nonneg η) (sq_nonneg _))
            (hv.measurable.mul (ha.pow_const 2)).aestronglyMeasurable]
        change ((c * E.toReal : ℝ) : 𝕜) = _
        rw [← hN₂]
        congr 1
        dsimp [c]
        field_simp
  have hbound := htest Φ hΦ hnorm
  rw [hint, RCLike.norm_ofReal, abs_of_nonneg hN₀] at hbound
  rw [hEN]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hN₀ hbound 2)

private theorem tests_le_of_slowNorm (hn : 0 < n) (hμ : μ.bind (condUpdate β Q) = μ)
    (U : Field) (hU : Measurable U) {m C : ℝ} (hm : 1 < m) (hC : 0 ≤ C)
    (hslow : slowNorm β r Q (2 * m) U μ ≤ ENNReal.ofReal C)
    (v : Ω → ℝ) (hv : IsExteriorWeight μ Q m v)
    (Φ : Field) (hΦ : Measurable Φ) (hΦnorm : eLpNorm (localArray Q Φ) 2 μ ≤ 1) :
    ‖∫ η, ((√(v η) : ℝ) : 𝕜) *
      ⟪(boxPair β r Q Φ η).fst, boxCls β Q U η⟫_𝕜 ∂μ‖ ≤ C := by
  let a := fun η => ‖(boxPair β r Q U η).fst‖
  have ha : Measurable a := (boxPair_representative (Q := Q) (β := β) (r := r) hn U hU).1
  let b := fun η => ‖boxCls β Q Φ η‖
  have hb : Measurable b := boxCls_norm_measurable hn Φ hΦ
  let f := fun η => √(v η) * a η
  have hf : Measurable f := hv.measurable.sqrt.mul ha
  have hf₀ (η : Ω) : 0 ≤ f η := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hfn : eLpNorm f 2 μ ≤ ENNReal.ofReal C := by
    apply square_le_of_le
    rw [CostAdjoint.eLpNorm_two_sq hf.aestronglyMeasurable]
    have he (η : Ω) : ‖f η‖ ^ 2 = v η * a η ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf₀ η)]
      dsimp [f]
      rw [mul_pow, Real.sq_sqrt (hv.nonneg η)]
    simp_rw [he]
    exact (weighted_square_le ha (fun _ => norm_nonneg _) hv.measurable hv.nonneg hm
      hv.norm_le).trans (pow_le_pow_left' hslow 2)
  have hbn : eLpNorm b 2 μ ≤ 1 := by
    apply square_le_of_le
    rw [CostAdjoint.eLpNorm_two_sq hb.aestronglyMeasurable]
    simp only [Real.norm_eq_abs, sq_abs, b, one_pow]
    exact (boxCls_sq_le hn hμ Φ hΦ).trans (by simpa using pow_le_pow_left' hΦnorm 2)
  apply (ENNReal.ofReal_le_ofReal_iff hC).mp
  rw [ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc
    _ ≤ ∫⁻ η, ENNReal.ofReal (f η * b η) ∂μ := by
      apply lintegral_mono
      intro η
      dsimp only
      rw [← ofReal_norm, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _),
        boxPair_inner]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ √(v η) * (b η * a η) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (Real.sqrt_nonneg _)
        _ = f η * b η := by dsimp [f]; ring
    _ ≤ eLpNorm f 2 μ * eLpNorm b 2 μ := by
      have hh : (2 : ℝ).HolderConjugate 2 := by
        rw [Real.holderConjugate_iff]
        norm_num
      simpa using lintegral_mul_le_norm hf hb hf₀ (fun _ => norm_nonneg _) hh
    _ ≤ ENNReal.ofReal C := by simpa using mul_le_mul' hfn hbn

private theorem slowNorm_le_of_tests [IsProbabilityMeasure μ]
    (hn : 0 < n) (hμ : μ.bind (condUpdate β Q) = μ)
    (U : Field) (hU : Measurable U) (hUL : MemLp (localArray Q U) 2 μ)
    {m C : ℝ} (hm : 1 < m) (hC : 0 ≤ C)
    (htest : ∀ v, IsExteriorWeight μ Q m v → ∀ Φ : Field, Measurable Φ →
      eLpNorm (localArray Q Φ) 2 μ ≤ 1 →
      ‖∫ η, ((√(v η) : ℝ) : 𝕜) *
        ⟪(boxPair β r Q Φ η).fst, boxCls β Q U η⟫_𝕜 ∂μ‖ ≤ C) :
    slowNorm β r Q (2 * m) U μ ≤ ENNReal.ofReal C := by
  let a := fun η => ‖(boxPair β r Q U η).fst‖
  obtain ⟨ha, hext, _⟩ := boxPair_representative (Q := Q) (β := β) (r := r) hn U hU
  have hdual : eLpNorm (fun η => a η ^ 2) (ENNReal.ofReal m) μ ≤ ENNReal.ofReal (C ^ 2) := by
    apply bounded_positive_dual (ha.pow_const 2) (fun _ => sq_nonneg _) hm
    intro w hw hw₀ hwB hwn
    let v := w ∘ fun η => a η ^ 2
    have hv : IsExteriorWeight μ Q m v := by
      refine ⟨hw.comp (ha.pow_const 2), fun η => hw₀ _, ?_, ?_, hwn⟩
      · obtain ⟨B, hB⟩ := hwB
        exact ⟨B, fun _ => hB _⟩
      · intro η η' he
        have he' : exterior Q η = exterior Q η' := funext fun x => he x x.property
        change w (a η ^ 2) = w (a η' ^ 2)
        exact congrArg (fun s : ℝ => w (s ^ 2)) (hext η η' he')
    exact weighted_energy_le_of_tests (r := r) hn hμ U hU hUL hv (htest v hv)
  rw [eLpNorm_square ha (fun _ => norm_nonneg _) m, ENNReal.ofReal_pow hC 2] at hdual
  exact square_le_of_le hdual

end SigmaModel.FormCalc.NormDualTools

namespace SigmaModel.FormCalc

open NormDualTools Bg

theorem NormDual.proof : NormDual.Stmt := by
  intro 𝕜 _ n p t w hn β r _ _ Q μ _ hμ m hm U hU
  dsimp only
  have hloc (W : Config (Site t w) n → Idx (Site t w) n p → 𝕜) :
      (fun q => arr (boxArr Q W q (Q.restrict q))) = localArray Q W := by
    funext q
    rw [← localArray_glue W q (Q.restrict q), glue_restrict_self]
  simp_rw [hloc]
  intro hUL
  obtain ⟨ha, hext, _⟩ := boxPair_representative (Q := Q) (β := β) (r := r) hn U hU
  refine ⟨ha, ?_, slowNorm_le μ hn hμ U hU (2 * m) (by linarith), ?_⟩
  · intro η η' he
    exact hext η η' (funext fun x => he x x.property)
  · intro C hC
    exact ⟨tests_le_of_slowNorm hn hμ U hU hm hC,
      slowNorm_le_of_tests hn hμ U hU hUL hm hC⟩

end SigmaModel.FormCalc
