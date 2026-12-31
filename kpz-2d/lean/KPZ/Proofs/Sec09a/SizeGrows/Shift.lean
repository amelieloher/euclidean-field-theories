module

public import KPZ.Statements.Sec09a.Levels
import KPZ.Proofs.Foundations.Law.TwoEndedLaw
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Foundations.Maps
import KPZ.Proofs.Foundations.Weight.Mass
import KPZ.Proofs.Sanity
import Mathlib.Tactic.Linarith

/-!
# Translating a disk trial in time

The threshold in Lemma 9.14 uses the law of the heights. A time shift preserves
that law and transports the confinement condition on the bridges.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SizeGrowsProof

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : Mollifier} {d v : ℝ} {ξ ξ' : NoiseSpace ⊤ → Ω → ℝ}

private theorem fixed_height_map (hd : 0 < d) (hv : 0 ≤ v)
    (hξ : IsWhiteNoise ⊤ ξ P) (hξ' : IsWhiteNoise ⊤ ξ' P) {t : ℝ} (ht : 2 ≤ t) :
    P.map (twoEndedHeight η d v ξ 0 t 0 0) = P.map (twoEndedHeight η d v ξ' 0 t 0 0) := by
  have ht' : (0 : ℝ) + 2 ≤ t := by simpa only [zero_add] using ht
  have h := Foundations.twoEndedLaw η d v ⊤ hd hv le_top Ω P ξ hξ Ω P ξ' hξ' 1
    (fun _ => 0) (fun _ => t) (fun _ => 0) (fun _ => 0) (fun _ => ht')
  have hm (ζ : NoiseSpace ⊤ → Ω → ℝ) (hζ : IsWhiteNoise ⊤ ζ P) :
      Measurable (fun ω (_ : Fin 1) => twoEndedHeight η d v ζ 0 t 0 0 ω) :=
    Measurable.of_eval fun _ =>
      (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ζ hζ 0 t ht').2.1 0 0
  have he := congrArg (Measure.map fun a : Fin 1 → ℝ => a 0) h
  rw [Measure.map_map (measurable_pi_apply 0) (hm ξ hξ),
    Measure.map_map (measurable_pi_apply 0) (hm ξ' hξ')] at he
  exact he

private theorem levelBase_congr (hξ : IsWhiteNoise ⊤ ξ P) (hξ' : IsWhiteNoise ⊤ ξ' P)
    {Cw ε b ℓ : ℝ} {N s a : ℕ} (h : IsLevelBase η Cw ε P ξ d v N s a b ℓ) :
    velocity η d v P ξ' = velocity η d v P ξ ∧
    IsLevelBase η Cw ε P ξ' d v N s a b ℓ := by
  have hw := h.2.2.1
  have he (t : ℝ) (ht : 2 ≤ t) :
      meanHeight η d v P ξ' t = meanHeight η d v P ξ t ∧
      twoEndedGrowthSize η d v P ξ' t = twoEndedGrowthSize η d v P ξ t := by
    have ht' : (0 : ℝ) + 2 ≤ t := by simpa only [zero_add] using ht
    have hl := fixed_height_map (η := η) hw.d_pos hw.v_pos.le hξ' hξ ht
    have hm (ζ : NoiseSpace ⊤ → Ω → ℝ) (hζ : IsWhiteNoise ⊤ ζ P) :
        Measurable (twoEndedHeight η d v ζ 0 t 0 0) :=
      (Foundations.twoEndedConvex η d v ⊤ hw.d_pos hw.v_pos.le le_top Ω P ζ hζ 0 t ht').2.1 0 0
    constructor
    · unfold meanHeight
      have hI (ζ : NoiseSpace ⊤ → Ω → ℝ) (hζ : IsWhiteNoise ⊤ ζ P) :
          (∫ z : ℝ, z ∂P.map (twoEndedHeight η d v ζ 0 t 0 0)) =
            ∫ ω, twoEndedHeight η d v ζ 0 t 0 0 ω ∂P :=
        integral_map (hm ζ hζ).aemeasurable (f := id) measurable_id.aestronglyMeasurable
      rw [← hI ξ' hξ', ← hI ξ hξ, hl]
    · unfold twoEndedGrowthSize
      simpa only [variance_map measurable_id.aemeasurable (hm ξ' hξ').aemeasurable,
        variance_map measurable_id.aemeasurable (hm ξ hξ).aemeasurable, Function.id_comp] using
        congrArg (fun M => 1 + Real.sqrt (variance id M)) hl
  have hlim : (fun t => meanHeight η d v P ξ' t / t) =ᶠ[atTop]
      fun t => meanHeight η d v P ξ t / t :=
    (eventually_ge_atTop (2 : ℝ)).mono fun t ht => by
      dsimp only
      rw [(he t ht).1]
  have hvel : velocity η d v P ξ' = velocity η d v P ξ := by
    unfold velocity limUnder
    rw [Filter.map_congr hlim]
  have hhat (t : ℝ) (ht : 2 ≤ t) :
      hatGrowthSize η d v P ξ' t = hatGrowthSize η d v P ξ t := by
    unfold hatGrowthSize deficit
    rw [(he t ht).1, (he t ht).2, hvel]
  have hmax : hatGrowthSizeMax η d v P ξ' N = hatGrowthSizeMax η d v P ξ N := by
    unfold hatGrowthSizeMax
    congr 1
    funext j
    apply hhat
    exact_mod_cast (show 2 ≤ (j : ℕ) from le_trans (by decide : 2 ≤ 4) (Finset.mem_Icc.1 j.2).1)
  obtain ⟨hε, hε1, hw, hN, hs, ha, hb, hℓ, hBs, hBa, hBj, h16, hlog, hℓb, hsb, hM, hA⟩ := h
  refine ⟨hvel, hε, hε1, hw, hN, hs, ha, hb, hℓ, ?_, ?_, ?_, h16, hlog, hℓb, hsb, ?_, ?_⟩
  · rw [hhat s (by exact_mod_cast (show 2 ≤ s by omega))]
    exact hBs
  · rw [hhat a (by exact_mod_cast (show 2 ≤ a by omega))]
    exact hBa
  · intro j hj hj'
    rw [hhat j (by exact_mod_cast (show 2 ≤ j by omega))]
    exact hBj j hj hj'
  · rwa [hmax]
  · rwa [(he N (by exact_mod_cast (show 2 ≤ N by omega))).2]

private theorem restricted_eq_pathMass (ζ : NoiseSpace ⊤ → Ω → ℝ) (r t : ℝ)
    (I : Set ℝ) (ν : Kernel Ω (Plane × Plane)) (B : Set Plane) :
    restrictedMass η d v ζ I r t ν B =
      pathMass η d v ζ I r t ν
        ({X : Path | ∀ q ∈ I ∩ Icc r t, X q ∈ B}.indicator 1) := by
  funext ω
  unfold restrictedMass pathMass
  refine lintegral_congr fun z => lintegral_congr fun X => ?_
  classical
  by_cases hx : X ∈ {X : Path | ∀ q ∈ I ∩ Icc r t, X q ∈ B}
  · rw [indicator_of_mem hx, indicator_of_mem hx, Pi.one_apply, one_mul]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]

omit [IsProbabilityMeasure P] in
private theorem shifted_disk_mass (hξ : IsWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (r s : ℝ) (hs : 2 ≤ s) (x y : Plane) (R : ℝ) :
    restrictedMass η d v (mapNoise (l' := ⊤) (spaceTimeShift ⊤ (-r) (fun _ => 0)) 1 ξ)
      (Icc 1 (s - 1)) 0 s (Kernel.const Ω (Measure.dirac (x, y))) (Metric.closedBall x R) =
    restrictedMass η d v ξ (Icc (r + 1) (r + s - 1)) r (r + s)
      (Kernel.const Ω (Measure.dirac (x, y))) (Metric.closedBall x R) := by
  let I := Icc (r + 1) (r + s - 1)
  let J := Icc 1 (s - 1) ∩ Icc 0 s
  let B := Metric.closedBall x R
  let T₀ := {X : Path | ∀ q ∈ J, X q ∈ B}
  let G := T₀.indicator (1 : Path → ℝ≥0∞)
  have hG : Measurable G :=
    measurable_one.indicator (measurableSet_setOf_mem_tube J (fun _ => B)
      (fun _ => Metric.isClosed_closedBall))
  let ν := Kernel.const Ω (Measure.dirac (x, y))
  have h := (WeightAux.mass_shift η hd hv (by simp : (0 : ℝ≥0∞) < ⊤)
    hξ.measurable_uncurry (show MeasurableSet I from measurableSet_Icc) (by linarith : r < r + s)
    P ν hG (-r) 0 0).1
  let g : C(ℝ, Plane) := ⟨fun q => (0 : Plane) + q • (0 : Plane), by fun_prop⟩
  have hg : ∀ q, g q = 0 := fun q => by simp [g]
  have hshift : (fun q : ℝ => q - -r) ⁻¹' I = Icc 1 (s - 1) := by
    ext q
    simp only [I, mem_preimage, mem_Icc]
    constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith
  change pathMass η d v (mapNoise (l' := ⊤) (spaceTimeShift ⊤ (-r) g) 1 ξ)
      ((fun q : ℝ => q - -r) ⁻¹' I) (r + -r) (r + s + -r)
      (ν.map fun p => (p.1 + g r, p.2 + g (r + s))) G =
    pathMass η d v ξ I r (r + s) ν (G ∘ fun X =>
      Path.clamp (r + -r) (r + s + -r) (X.shift (-r) g)) at h
  have hζ : (fun q => g q) = fun _ => 0 := funext hg
  have hν : (fun p : Plane × Plane => (p.1 + g r, p.2 + g (r + s))) = id := by
    funext p
    simp only [hg, add_zero, Prod.mk.eta, id_eq]
  have htime : r + s + -r = s := by linarith
  rw [hν, Kernel.map_id, hshift, add_neg_cancel, htime] at h
  rw [restricted_eq_pathMass, restricted_eq_pathMass]
  change pathMass η d v (mapNoise (l' := ⊤) (spaceTimeShift ⊤ (-r) (fun _ => 0)) 1 ξ)
      (Icc 1 (s - 1)) 0 s ν G = _
  rw [← hζ, h]
  congr 1
  funext X
  have hc : (∀ q ∈ J, Path.clamp 0 s (X.shift (-r) g) q ∈ B) ↔
      ∀ q ∈ I ∩ Icc r (r + s), X q ∈ B := by
    have hclamp {q : ℝ} (hq : q ∈ J) : Path.clamp 0 s (X.shift (-r) g) q = X (q + r) := by
      change X (max 0 (min s q) - -r) + g (max 0 (min s q) - -r) = _
      rw [min_eq_right hq.2.2, max_eq_right hq.2.1, hg, add_zero, sub_neg_eq_add]
    constructor
    · intro H q hq
      have hh : q - r ∈ J := ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
        ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
      simpa only [hclamp hh, sub_add_cancel] using H (q - r) hh
    · intro H q hq
      rw [hclamp hq]
      exact H (q + r) ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
        ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
  classical
  simp only [Function.comp_apply, G, T₀, indicator_apply, mem_ofPred_eq, hc, I, B, Pi.one_apply]

/-- Lemma 9.14 on the middle slab, obtained by translating the noise by `-r`. -/
theorem oneAttempt_at_time (h : OneAttempt.Stmt) (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (ε d v : ℝ) (N s a : ℕ) (b ℓ : ℝ), ε ≤ ε₀ →
      IsLevelBase η Cw ε P ξ d v N s a b ℓ →
    ∀ (r : ℝ) (c x y : Plane), x ∈ closedSquare c (Real.sqrt (s * b) / 16) →
      y ∈ closedSquare c (Real.sqrt (s * b) / 16) →
      Real.exp (-(0.88 * ℓ)) ≤ P.real {ω |
        ENNReal.ofReal (Real.exp (velocity η d v P ξ * s + 0.085 * b) / heatKernel s (y - x)) ≤
          restrictedMass η d v ξ (Icc (r + 1) (r + s - 1)) r (r + s)
            (Kernel.const Ω (Measure.dirac (x, y))) (Metric.closedBall x (2 * ℓ * Real.sqrt (s * b))) ω} := by
  obtain ⟨ε₀, hε₀, h⟩ := h η Cw hCw
  refine ⟨ε₀, hε₀, ?_⟩
  intro Ω _ P _ ξ hξ ε d v N s a b ℓ hε hlev r c x y hx hy
  let S := spaceTimeShift ⊤ (-r) (fun _ => 0)
  have hm := (spaceTimeMaps ⊤ (by simp)).1 (-r) (fun _ => 0) measurable_const
  have hS : (spaceTimeMeasure ⊤).map S = ENNReal.ofReal ((1 : ℝ) ^ 2)⁻¹ • spaceTimeMeasure ⊤ := by
    simpa only [S, one_pow, inv_one, ENNReal.ofReal_one, one_smul] using hm.2
  have hξ' := (mapNoise_isWhiteNoise ⊤ ⊤ S 1 hm.1 one_ne_zero hS Ω P ξ hξ.toIsWhiteNoise).2.1 hξ
  obtain ⟨hvel, hbase⟩ := levelBase_congr hξ.toIsWhiteNoise hξ'.toIsWhiteNoise hlev
  have hs : (2 : ℝ) ≤ s := by exact_mod_cast (show 2 ≤ s by have := hlev.2.2.2.2.1; omega)
  have hw := hlev.2.2.1
  have ht := h Ω P _ hξ' ε hε d v N s a b ℓ hbase c x y hx hy
  rw [hvel] at ht
  have he := shifted_disk_mass (η := η) hξ.toIsWhiteNoise hw.d_pos hw.v_pos.le r s hs x y
    (2 * ℓ * Real.sqrt (s * b))
  exact he ▸ ht

end KPZ.SizeGrowsProof
