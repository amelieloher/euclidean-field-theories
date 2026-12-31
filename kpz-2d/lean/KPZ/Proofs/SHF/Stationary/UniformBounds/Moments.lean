module

public import KPZ.Defs.SHF.Stationary
public import KPZ.Statements.Sec10.BoundedInput
import KPZ.Proofs.Sec08.BoundedInput
import KPZ.Proofs.Closed.FoundationsFlowTransform
import KPZ.Proofs.Closed.FoundationsStationaryUnits
import KPZ.Proofs.Foundations.Maps.MapNoise
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.Pullback.Laws
import KPZ.Proofs.Foundations.Flow.Basic.Reconstruction
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Sec06.Covariance.Units

/-!
# Lemma 4.3 of the SHF paper: the moment bounds in the unit `min(√b, 1)`

Source: `paper-shf/sections/04-stationary.tex:76-80` (proof of Lemma 4.3 `l.unif`): "we take `R`
as the unit of length: `H'_t(x) = H_{R²t}(Rx)` solves the equation on the torus of side
`L/R ≥ 8` with the smoothing length `ε/R`, from the stationary height, (e.window.one) holds with
`V' = 1`, and `F_s(H', x) = F_{R²s}(H, Rx)`. Let `b' = b/R² ≥ 1`, `t' = t/R²` and `y' = y/R`. Then
`F_b(ν_t,y) = (F_{b'}(H'_{t'},y') - F_1(H'_0,y')) + (F_1(H'_0,y') - F_1(H'_0,0))
 - (F_{R^{-2}}(H'_0,0) - F_1(H'_0,0))`.
The first and the third bracket are bounded in `L^p` by the second bound of [ALstrong, Lemma 4.7],
and the second by `C(p) max(|y'|,1)^{3/4}`, by the first."

[ALstrong, Lemma 4.7] is `KPZ.BoundedStationaryInput.Stmt` (original paper, Lemma 8.11, proved as
`KPZ.boundedStationaryInput`); the change of unit is `Foundations.FlowTransform` (the flow) and
`Foundations.StationaryUnits` (the stationary law), as in the proof of Lemma 8.12 of the original paper
(`Proofs/Sec08/Decay.lean`). Here `R = a = min(√b, 1)`; the main result is
`smoothed_increment_bound`: `‖F_b(H_t, y) - F_1(H_0, 0)‖_p ≤ K` for `b ∈ [B⁻¹, B]`,
`t ∈ [0, B]`, `|y| ≤ B`, uniformly in the window `𝔉(1)`, `8 ≤ l < ∞`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.UniformBoundsProof

open Foundations

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : NoiseSpace l → Ω → ℝ} {H : ℝ → Ω → Height}

/-- A stationary solution is centred at time `0`. -/
public theorem center_initial (hH : IsStationarySolution η d v ξ P H) :
    (fun ω => center l (H 0 ω)) =ᵐ[P] H 0 := by
  filter_upwards [hH.normalised] with ω hω
  ext x
  change H 0 ω x - cellMean l (H 0 ω) = H 0 ω x
  rw [hω, sub_zero]

/-- The heights of a stationary solution are periodic, almost surely. -/
public theorem periodic_ae (hl : 0 < l) (hlt : l < ⊤) (hH : IsStationarySolution η d v ξ P H)
    (t : ℝ) : ∀ᵐ ω ∂P, IsPeriodic l (H t ω) := by
  have hc := StationaryProof.start_support hl hlt (hH.law t)
    ((StationaryProof.measurable_center hl hlt).comp (hH.measurable t)) rfl
  filter_upwards [hc] with ω hω
  intro a ha x
  have h : H t ω (x + a) - cellMean l (H t ω) = H t ω x - cellMean l (H t ω) := hω.1 a ha x
  linarith

/-- The heights of a stationary solution are bounded, almost surely. -/
public theorem bounded_ae (hl : 0 < l) (hlt : l < ⊤) (hH : IsStationarySolution η d v ξ P H)
    (t : ℝ) : ∀ᵐ ω ∂P, ∃ K : ℝ, ∀ x, |H t ω x| ≤ K := by
  filter_upwards [periodic_ae hl hlt hH t] with ω hω
  exact Tools.bounded_of_periodic hl hlt hω

/-- The initial height is independent of the noise after time `0`. -/
public theorem indep_initial [IsProbabilityMeasure P] (hξ : IsRegularWhiteNoise l ξ P)
    (hH : IsStationarySolution η d v ξ P H) :
    Indep (MeasurableSpace.comap (H 0) inferInstance) (noiseSigma ξ (Ici 0 ×ˢ univ)) P := by
  obtain ⟨φ, hm, he⟩ := hH.past 0
  exact Pullback.past_indep hξ ⟨φ, hm, (center_initial hH).symm.trans he⟩

/-- The flow carries `H_0` to `H_t`, `t ≥ 0`. -/
public theorem carry_ae (hH : IsStationarySolution η d v ξ P H) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, H t ω = flow η d v ξ 0 t (H 0 ω) ω := by
  rcases ht.eq_or_lt with rfl | ht
  · exact ae_of_all _ fun ω =>
      (FlowProof.flow_diagonal (η := η) (d := d) (v := v) ξ 0 (H 0 ω) ω).symm
  · exact hH.flow 0 t ht

/-- The unit `a = min(√b, 1)` for `b ∈ [B⁻¹, B]`. -/
public theorem unit_facts {B b : ℝ} (hB : 1 ≤ B) (hb : B⁻¹ ≤ b) (hbB : b ≤ B) :
    0 < min (Real.sqrt b) 1 ∧ min (Real.sqrt b) 1 ≤ 1 ∧ B⁻¹ ≤ min (Real.sqrt b) 1 ∧
      1 ≤ b / min (Real.sqrt b) 1 ^ 2 ∧ b / min (Real.sqrt b) 1 ^ 2 ≤ B ∧
      1 ≤ 1 / min (Real.sqrt b) 1 ^ 2 ∧ 1 / min (Real.sqrt b) 1 ^ 2 ≤ B ∧
      min (Real.sqrt b) 1 ^ 2 ≤ b := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hb0 : 0 < b := (inv_pos.mpr hB0).trans_le hb
  have hBi : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB
  have hBb : 1 ≤ B * b := by
    have := mul_le_mul_of_nonneg_left hb hB0.le
    rwa [mul_inv_cancel₀ hB0.ne'] at this
  by_cases h : b ≤ 1
  · have hs : Real.sqrt b ≤ 1 := Real.sqrt_le_one.mpr h
    rw [min_eq_left hs, Real.sq_sqrt hb0.le, div_self hb0.ne']
    have hsq : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
    have hle : b ≤ Real.sqrt b := by
      have := Real.sq_sqrt hb0.le
      nlinarith [Real.sqrt_nonneg b]
    refine ⟨hsq, hs, hb.trans hle, le_rfl, hB, one_le_one_div hb0 h, ?_, le_rfl⟩
    rw [div_le_iff₀ hb0]
    exact hBb
  · rw [not_le] at h
    have hs : 1 ≤ Real.sqrt b := Real.one_le_sqrt.mpr h.le
    rw [min_eq_right hs, one_pow, div_one, div_one]
    exact ⟨one_pos, le_rfl, hBi, h.le, hbB, le_rfl, hB, h.le⟩

/-- **The moment bound in the unit `min(√b, 1)`.** For `(d, v) ∈ 𝔉(1)`, `8 ≤ l < ∞` and a
stationary solution `H`: `‖F_b(H_t, y) - F_1(H_0, 0)‖_p ≤ K` for `b ∈ [B⁻¹, B]`, `t ∈ [0, B]`,
`|y| ≤ B`. -/
public theorem smoothed_increment_bound (η : Mollifier) {B p : ℝ} (hB : 1 ≤ B) (hp : 1 ≤ p) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (d v : ℝ), Window 1 d v → ∀ l : ℝ≥0∞, 8 ≤ l → l < ⊤ → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ) (H : ℝ → Ω → Height),
      IsRegularWhiteNoise l ξ P → IsStationarySolution η d v ξ P H →
    ∀ (b t : ℝ) (y : Plane), B⁻¹ ≤ b → b ≤ B → 0 ≤ t → t ≤ B → ‖y‖ ≤ B →
      eLpNorm (fun ω => smoothedHeight b (H t ω) y - smoothedHeight 1 (H 0 ω) 0)
        (ENNReal.ofReal p) P ≤ ENNReal.ofReal K := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨CS, hCS, hT⟩ := KPZ.boundedStationaryInput η 1 p le_rfl (by linarith)
  obtain ⟨D, hD, hmain⟩ := hT (B ^ 2) (one_le_pow₀ hB)
  refine ⟨D + CS * (B ^ 2) ^ (3 / 4 : ℝ) + D, by positivity, ?_⟩
  intro d v hw l hl8 hlt hdl Ω _ P _ ξ H hξ hH b t y hb hbB ht htB hy
  obtain ⟨ha, ha1, hBa, hb'1, hb'B, hc1, hcB, -⟩ := unit_facts hB hb hbB
  set a := min (Real.sqrt b) 1 with ha_def
  have hl0 : 0 < l := lt_of_lt_of_le (by norm_num) hl8
  have hd := hw.d_pos
  have hv := hw.v_pos
  have hb0 : 0 < b := (inv_pos.mpr hB0).trans_le hb
  -- the noise, the start and the law in the unit `a`
  let F : Height → Height := fun g => g.comp ⟨fun x => a • x, continuous_const_smul a⟩
  have hF : Measurable F := (ContinuousMap.continuous_precomp _).measurable
  let L := l / ENNReal.ofReal a
  let ξ' : NoiseSpace L → Ω → ℝ := mapNoise (spaceTimeUnitChange a) (a⁻¹ ^ 2) ξ
  obtain ⟨hS, hmapS⟩ := (spaceTimeMaps l hl0).2.2 a ha
  have hN := mapNoise_isWhiteNoise l L _ _ hS (by positivity) hmapS Ω P ξ hξ.toIsWhiteNoise
  have hξ' : IsRegularWhiteNoise L ξ' P := hN.2.1 hξ
  have hlL : l ≤ L := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ha).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
    exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr ha1)
  have hL8 : 8 ≤ L := hl8.trans hlL
  have hLt : L < ⊤ := ENNReal.div_lt_top hlt.ne (ENNReal.ofReal_pos.mpr ha).ne'
  have hdL : ENNReal.ofReal (d / a) ≤ L := by
    rw [ENNReal.ofReal_div_of_pos ha]
    exact ENNReal.div_le_div_right hdl _
  have hw' : Window 1 (d / a) v := hw.div_left ha ha1
  let μ := P.map fun ω => center l (H 0 ω)
  have hμ : IsStationaryLaw η d v l μ := hH.law 0
  have hmap : P.map (H 0) = μ := Measure.map_congr (center_initial hH).symm
  have hμ' : IsStationaryLaw η (d / a) v L (μ.map F) :=
    stationaryUnits η d v l hd hv.le hdl hlt μ hμ a ha
  let H₀ : Ω → Height := fun ω => F (H 0 ω)
  have hH₀ : Measurable H₀ := hF.comp (hH.measurable 0)
  have hmap' : P.map H₀ = μ.map F := by
    rw [← hmap, Measure.map_map hF (hH.measurable 0)]
    rfl
  have hpre : spaceTimeUnitChange a ⁻¹' (Ici (0 : ℝ) ×ˢ (univ : Set Plane)) =
      Ici 0 ×ˢ univ := by
    ext q
    simp only [spaceTimeUnitChange, mem_preimage, mem_prod, mem_Ici, mem_univ, and_true]
    exact div_nonneg_iff.trans ⟨fun h => h.elim (·.1) fun h' =>
      absurd h'.2 (not_le.mpr (by positivity)), fun h => Or.inl ⟨h, by positivity⟩⟩
  have hind' : Indep (MeasurableSpace.comap H₀ inferInstance)
      (noiseSigma ξ' (Ici 0 ×ˢ univ)) P := by
    have h₁ : MeasurableSpace.comap H₀ inferInstance ≤
        MeasurableSpace.comap (H 0) inferInstance := by
      rw [show H₀ = F ∘ H 0 from rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hF.comap_le
    have h₂ : noiseSigma ξ' (Ici 0 ×ˢ univ) ≤ noiseSigma ξ (Ici 0 ×ˢ univ) := by
      have := hN.2.2 (Ici 0 ×ˢ univ)
      rwa [hpre] at this
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left (indep_initial hξ hH) h₁) h₂
  obtain ⟨hsup, hU⟩ := hmain L hL8 hLt Ω P ξ' hξ' (d / a) v hw' hdL (μ.map F) hμ' H₀ hH₀ hmap'
    hind'
  -- the pieces
  have hta : 0 ≤ t / a ^ 2 := by positivity
  have htaB : t / a ^ 2 ≤ B ^ 2 := by
    calc t / a ^ 2 = t * (1 / a ^ 2) := by ring
      _ ≤ B * B := mul_le_mul htB hcB (zero_le_one.trans hc1) hB0.le
      _ = B ^ 2 := by ring
  have hya : ‖a⁻¹ • y‖ ≤ B ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), sq]
    exact mul_le_mul (inv_le_of_inv_le₀ hB0 hBa) hy (norm_nonneg _) hB0.le
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  have hbB2 : b / a ^ 2 ≤ B ^ 2 := hb'B.trans (le_self_pow₀ hB two_ne_zero)
  have hcB2 : 1 / a ^ 2 ≤ B ^ 2 := hcB.trans (le_self_pow₀ hB two_ne_zero)
  have h₁ := (hU (t / a ^ 2) (b / a ^ 2) ⟨hta, htaB⟩ ⟨hb'1, hbB2⟩ (a⁻¹ • y)).2.1
  have h₃ := (hU 0 (1 / a ^ 2) ⟨le_rfl, by positivity⟩ ⟨hc1, hcB2⟩ 0).2.1
  have h₂ := (hsup (B ^ 2) hB2).2
  set U₁ : Ω → ℝ := fun ω => smoothedHeight (b / a ^ 2)
    (flow η (d / a) v ξ' 0 (t / a ^ 2) (H₀ ω) ω) (a⁻¹ • y) - smoothedHeight 1 (H₀ ω) (a⁻¹ • y)
  set U₂ : Ω → ℝ := fun ω => smoothedHeight (1 / a ^ 2)
    (flow η (d / a) v ξ' 0 0 (H₀ ω) ω) 0 - smoothedHeight 1 (H₀ ω) 0
  set V : Ω → ℝ := fun ω => smoothedHeight 1 (H₀ ω) (a⁻¹ • y) - smoothedHeight 1 (H₀ ω) 0
  -- measurability
  have hsm := Foundations.maximiserMeasurable.1
  have hsH {G : Ω → Height} (hG : Measurable G) (c : ℝ) (z : Plane) :
      Measurable fun ω => smoothedHeight c (G ω) z :=
    hsm.comp ((measurable_const.prodMk hG).prodMk measurable_const)
  have hVm : AEStronglyMeasurable V P := ((hsH hH₀ _ _).sub (hsH hH₀ _ _)).aestronglyMeasurable
  have hV : eLpNorm V (ENNReal.ofReal p) P ≤ ENNReal.ofReal (CS * (B ^ 2) ^ (3 / 4 : ℝ)) := by
    refine le_trans (eLpNorm_mono_enorm hVm fun ω => ?_) h₂
    rw [Real.enorm_eq_ofReal_abs, enorm_eq_self]
    exact le_iSup_of_le (⟨a⁻¹ • y, hya⟩ : {x : Plane // ‖x‖ ≤ B ^ 2}) le_rfl
  -- the identity of the paper
  have hflow := (flowTransform η d v l hd hv.le hdl hlt Ω P ξ hξ 0 t ht).2.2 a ha
  have hae : (fun ω => smoothedHeight b (H t ω) y - smoothedHeight 1 (H 0 ω) 0) =ᵐ[P]
      U₁ + V - U₂ := by
    filter_upwards [hflow, carry_ae hH ht, periodic_ae hl0 hlt hH 0] with ω hfω hc hp
    have he := hfω (H 0 ω) hp
    rw [zero_div] at he
    change flow η (d / a) v ξ' 0 (t / a ^ 2) (H₀ ω) ω = F (flow η d v ξ 0 t (H 0 ω) ω) at he
    have e₁ := CovarianceExpansion.smooth_rescale ha hb0 (H t ω) (a⁻¹ • y)
    rw [smul_inv_smul₀ ha.ne'] at e₁
    have e₂ := CovarianceExpansion.smooth_rescale ha one_pos (H 0 ω) 0
    rw [smul_zero] at e₂
    have e₃ := FlowProof.flow_diagonal (η := η) (d := d / a) (v := v) ξ' 0 (H₀ ω) ω
    have e₄ : smoothedHeight b (H t ω) y = smoothedHeight (b / a ^ 2)
        (flow η (d / a) v ξ' 0 (t / a ^ 2) (H₀ ω) ω) (a⁻¹ • y) := by
      rw [e₁, he, ← hc]
      rfl
    have e₅ : smoothedHeight 1 (H 0 ω) 0 = smoothedHeight (1 / a ^ 2)
        (flow η (d / a) v ξ' 0 0 (H₀ ω) ω) 0 := by
      rw [e₂, e₃]
      rfl
    simp only [Pi.add_apply, Pi.sub_apply, U₁, U₂, V, e₄, e₅]
    ring
  rw [eLpNorm_congr_ae hae]
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  calc eLpNorm (U₁ + V - U₂) (ENNReal.ofReal p) P
      ≤ eLpNorm (U₁ + V) (ENNReal.ofReal p) P + eLpNorm U₂ (ENNReal.ofReal p) P :=
        eLpNorm_sub_le hp1
    _ ≤ (eLpNorm U₁ (ENNReal.ofReal p) P + eLpNorm V (ENNReal.ofReal p) P) +
          eLpNorm U₂ (ENNReal.ofReal p) P :=
        add_le_add_left (eLpNorm_add_le hp1) _
    _ ≤ (ENNReal.ofReal D + ENNReal.ofReal (CS * (B ^ 2) ^ (3 / 4 : ℝ))) + ENNReal.ofReal D :=
        add_le_add (add_le_add h₁ hV) h₃
    _ = ENNReal.ofReal (D + CS * (B ^ 2) ^ (3 / 4 : ℝ) + D) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add hD.le (by positivity)]

/-- **The shift bound in a unit `a ≤ 1`**, at every point `y`: for `B⁻¹ ≤ a² ≤ b ≤ B` and
`t ∈ [0, B]`, `‖F_b(H_t, y) - F_{a²}(H_0, y)‖_p ≤ D`. In the unit `a` this is the second bound of
[ALstrong, Lemma 4.7], `‖F_{b'}(H'_{t'}, y') - F_1(H'_0, y')‖_p ≤ C`
(`paper-shf/sections/04-stationary.tex:79`). -/
public theorem smoothed_shift_bound (η : Mollifier) {B p : ℝ} (hB : 1 ≤ B) (hp : 1 ≤ p) :
    ∃ D : ℝ, 0 < D ∧
    ∀ (d v : ℝ), Window 1 d v → ∀ l : ℝ≥0∞, 8 ≤ l → l < ⊤ → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ) (H : ℝ → Ω → Height),
      IsRegularWhiteNoise l ξ P → IsStationarySolution η d v ξ P H →
    ∀ (a b t : ℝ) (y : Plane), 0 < a → a ≤ 1 → B⁻¹ ≤ a ^ 2 → a ^ 2 ≤ b → b ≤ B → 0 ≤ t →
      t ≤ B →
      eLpNorm (fun ω => smoothedHeight b (H t ω) y - smoothedHeight (a ^ 2) (H 0 ω) y)
        (ENNReal.ofReal p) P ≤ ENNReal.ofReal D := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨_, _, hT⟩ := KPZ.boundedStationaryInput η 1 p le_rfl (by linarith)
  obtain ⟨D, hD, hmain⟩ := hT (B ^ 2) (one_le_pow₀ hB)
  refine ⟨D, hD, ?_⟩
  intro d v hw l hl8 hlt hdl Ω _ P _ ξ H hξ hH a b t y ha ha1 hBa hab hbB ht htB
  have hl0 : 0 < l := lt_of_lt_of_le (by norm_num) hl8
  have hd := hw.d_pos
  have hv := hw.v_pos
  have ha2 : 0 < a ^ 2 := by positivity
  have hb0 : 0 < b := ha2.trans_le hab
  have hcB : 1 / a ^ 2 ≤ B := by
    rw [div_le_iff₀ ha2]
    have := mul_le_mul_of_nonneg_left hBa hB0.le
    rwa [mul_inv_cancel₀ hB0.ne'] at this
  -- the noise, the start and the law in the unit `a`
  let F : Height → Height := fun g => g.comp ⟨fun x => a • x, continuous_const_smul a⟩
  have hF : Measurable F := (ContinuousMap.continuous_precomp _).measurable
  let L := l / ENNReal.ofReal a
  let ξ' : NoiseSpace L → Ω → ℝ := mapNoise (spaceTimeUnitChange a) (a⁻¹ ^ 2) ξ
  obtain ⟨hS, hmapS⟩ := (spaceTimeMaps l hl0).2.2 a ha
  have hN := mapNoise_isWhiteNoise l L _ _ hS (by positivity) hmapS Ω P ξ hξ.toIsWhiteNoise
  have hξ' : IsRegularWhiteNoise L ξ' P := hN.2.1 hξ
  have hlL : l ≤ L := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ha).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
    exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr ha1)
  have hL8 : 8 ≤ L := hl8.trans hlL
  have hLt : L < ⊤ := ENNReal.div_lt_top hlt.ne (ENNReal.ofReal_pos.mpr ha).ne'
  have hdL : ENNReal.ofReal (d / a) ≤ L := by
    rw [ENNReal.ofReal_div_of_pos ha]
    exact ENNReal.div_le_div_right hdl _
  have hw' : Window 1 (d / a) v := hw.div_left ha ha1
  let μ := P.map fun ω => center l (H 0 ω)
  have hμ : IsStationaryLaw η d v l μ := hH.law 0
  have hmap : P.map (H 0) = μ := Measure.map_congr (center_initial hH).symm
  have hμ' : IsStationaryLaw η (d / a) v L (μ.map F) :=
    stationaryUnits η d v l hd hv.le hdl hlt μ hμ a ha
  let H₀ : Ω → Height := fun ω => F (H 0 ω)
  have hH₀ : Measurable H₀ := hF.comp (hH.measurable 0)
  have hmap' : P.map H₀ = μ.map F := by
    rw [← hmap, Measure.map_map hF (hH.measurable 0)]
    rfl
  have hpre : spaceTimeUnitChange a ⁻¹' (Ici (0 : ℝ) ×ˢ (univ : Set Plane)) =
      Ici 0 ×ˢ univ := by
    ext q
    simp only [spaceTimeUnitChange, mem_preimage, mem_prod, mem_Ici, mem_univ, and_true]
    exact div_nonneg_iff.trans ⟨fun h => h.elim (·.1) fun h' =>
      absurd h'.2 (not_le.mpr (by positivity)), fun h => Or.inl ⟨h, by positivity⟩⟩
  have hind' : Indep (MeasurableSpace.comap H₀ inferInstance)
      (noiseSigma ξ' (Ici 0 ×ˢ univ)) P := by
    have h₁ : MeasurableSpace.comap H₀ inferInstance ≤
        MeasurableSpace.comap (H 0) inferInstance := by
      rw [show H₀ = F ∘ H 0 from rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hF.comap_le
    have h₂ : noiseSigma ξ' (Ici 0 ×ˢ univ) ≤ noiseSigma ξ (Ici 0 ×ˢ univ) := by
      have := hN.2.2 (Ici 0 ×ˢ univ)
      rwa [hpre] at this
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left (indep_initial hξ hH) h₁) h₂
  obtain ⟨-, hU⟩ := hmain L hL8 hLt Ω P ξ' hξ' (d / a) v hw' hdL (μ.map F) hμ' H₀ hH₀ hmap'
    hind'
  have hta : 0 ≤ t / a ^ 2 := by positivity
  have htaB : t / a ^ 2 ≤ B ^ 2 := by
    calc t / a ^ 2 = t * (1 / a ^ 2) := by ring
      _ ≤ B * B := mul_le_mul htB hcB (by positivity) hB0.le
      _ = B ^ 2 := by ring
  have hb'1 : 1 ≤ b / a ^ 2 := by rwa [le_div_iff₀ ha2, one_mul]
  have hbB2 : b / a ^ 2 ≤ B ^ 2 := by
    calc b / a ^ 2 = b * (1 / a ^ 2) := by ring
      _ ≤ B * B := mul_le_mul hbB hcB (by positivity) hB0.le
      _ = B ^ 2 := by ring
  have h₁ := (hU (t / a ^ 2) (b / a ^ 2) ⟨hta, htaB⟩ ⟨hb'1, hbB2⟩ (a⁻¹ • y)).2.1
  have hflow := (flowTransform η d v l hd hv.le hdl hlt Ω P ξ hξ 0 t ht).2.2 a ha
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) h₁
  filter_upwards [hflow, carry_ae hH ht, periodic_ae hl0 hlt hH 0] with ω hfω hc hp
  have he := hfω (H 0 ω) hp
  rw [zero_div] at he
  change flow η (d / a) v ξ' 0 (t / a ^ 2) (H₀ ω) ω = F (flow η d v ξ 0 t (H 0 ω) ω) at he
  have e₁ := CovarianceExpansion.smooth_rescale ha hb0 (H t ω) (a⁻¹ • y)
  rw [smul_inv_smul₀ ha.ne'] at e₁
  have e₂ := CovarianceExpansion.smooth_rescale ha ha2 (H 0 ω) (a⁻¹ • y)
  rw [smul_inv_smul₀ ha.ne', div_self ha2.ne'] at e₂
  have e₄ : smoothedHeight b (H t ω) y = smoothedHeight (b / a ^ 2)
      (flow η (d / a) v ξ' 0 (t / a ^ 2) (H₀ ω) ω) (a⁻¹ • y) := by
    rw [e₁, he, ← hc]
    rfl
  rw [e₄, e₂]
  rfl

end KPZ.SHF.UniformBoundsProof
