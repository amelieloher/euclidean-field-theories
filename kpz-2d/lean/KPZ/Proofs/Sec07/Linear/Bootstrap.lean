module

public import KPZ.Defs.StationaryLinear
import KPZ.Proofs.Sec07.Linear.StationaryIdentity
import KPZ.Proofs.Sec07.Linear.StationaryData
import KPZ.Proofs.Sec07.Linear.Norms
import KPZ.Proofs.Sec07.Linear.Quadratic
import KPZ.Proofs.Foundations.HeatDuhamel
import KPZ.Proofs.Foundations.HeatDuhamel.Differentiate
import KPZ.Proofs.Foundations.LinearField.Convolution

/-! Quadratic improvement of the centred field moments in Step 2 of the proof of Lemma 7.1. -/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.LinearExpansion

open Foundations

theorem finite_spatial_norm {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → Plane → ℝ} {j : ℕ}
    (hs : ∀ᵐ ω ∂P, IsPeriodic l (f ω) ∧ ContDiff ℝ (⊤ : ℕ∞) (f ω)) :
    ∀ᵐ ω ∂P, spatialCnNorm j (f ω) < ⊤ :=
  hs.mono fun _ h => HeatDuhamel.spatialCnNorm_lt_top (zero_lt_one.trans_le hl) hlt
    (h.2.of_le (WithTop.coe_le_coe.mpr le_top)) h.1

theorem self_duhamel_moment {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    (j : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (V : ℝ → Ω → Height), Measurable (Function.uncurry V) →
        (∀ s, ∀ᵐ ω ∂P, IsPeriodic l (V s ω) ∧ ContDiff ℝ (⊤ : ℕ∞) (V s ω)) →
        ∀ K : ℝ, 0 ≤ K →
          (∀ s, eLpNorm (fun ω => spatialCnNorm (j+1) (V s ω)) (ENNReal.ofReal (2*p)) P ≤
            ENNReal.ofReal K) →
          ∀ t, eLpNorm (fun ω =>
            spatialCnNorm j (centeredHeatDuhamel l (fun s => V s ω) (fun s => V s ω) t))
              (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C * K^2) := by
  obtain ⟨_, C, _, hC, _, h⟩ := centeredHeatDuhamelMemLp l hl hlt j p hp
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ V hVm hreg K hK hV t
  have hr (s : ℝ) : ∀ᵐ ω ∂P, IsPeriodic l (V s ω) ∧ IsPeriodic l (V s ω) ∧
      ContDiff ℝ ((j+1 : ℕ) : ℕ∞) (V s ω) ∧ ContDiff ℝ ((j+1 : ℕ) : ℕ∞) (V s ω) :=
    (hreg s).mono fun _ h => ⟨h.1, h.1, h.2.of_le (WithTop.coe_le_coe.mpr le_top),
      h.2.of_le (WithTop.coe_le_coe.mpr le_top)⟩
  simpa only [pow_two, ← mul_assoc C] using (h Ω P V V hVm hVm hr K K hK hK hV hV t).2.2.2.2

theorem improve_stationary_moment (η : Mollifier) {d : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hd₁ : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (j : ℕ) {p β A : ℝ} (hp : 1 ≤ p) (hβ : 2*β ≤ 1/2) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
        ∀ v, 0 < v → v ≤ 1 → ∀ H : ℝ → Ω → Height, IsStationarySolution η d v ξ P H →
        ∀ V : ℝ → Ω → Height, Measurable (Function.uncurry V) →
        (∀ t, ∀ᵐ ω ∂P, V t ω = center l (H t ω)) →
        (∀ s, eLpNorm (fun ω => spatialCnNorm (j+1) (V s ω)) (ENNReal.ofReal (2*p)) P ≤
          ENNReal.ofReal (A * v^β)) →
        ∀ t, eLpNorm (fun ω => spatialCnNorm j (V t ω)) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (B * v^(2*β)) := by
  obtain ⟨C, hC, hD⟩ := self_duhamel_moment hl hlt j hp
  obtain ⟨L₀, hL₀, hL⟩ :=
    stationaryHeatConvolution η d l hd hd₁ hl hlt 1 one_pos j p hp
  refine ⟨C*A^2+L₀, by positivity, ?_⟩
  intro Ω _ P _ ξ hξ v hv hv₁ H hH V hVm hV hsmall t
  let L := stationaryHeatHeight η d 1 ξ
  let D (ω : Ω) (x : Plane) := V t ω x - Real.sqrt v * L t ω x
  have hq : 1 ≤ ENNReal.ofReal p := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  obtain ⟨hLm, hLt, _⟩ := hL Ω P ξ hξ
  obtain ⟨hVr, hVt⟩ := centered_version_data η hd hd₁ hv.le hv₁ hl hlt hH hV
  obtain ⟨_, _, hVtm⟩ := hVt j p hp
  have hrV (s : ℝ) : ∀ᵐ ω ∂P, IsPeriodic l (V s ω) ∧ ContDiff ℝ (⊤ : ℕ∞) (V s ω) :=
    (hVr s).mono fun _ h => ⟨h.1, h.2.2⟩
  have hrL : ∀ᵐ ω ∂P, IsPeriodic l (L t ω) ∧ ContDiff ℝ (⊤ : ℕ∞) (L t ω) :=
    (hLt t).1.mono fun _ h => ⟨h.1, h.2.2⟩
  have hDreg : ∀ᵐ ω ∂P, IsPeriodic l (D ω) ∧ ContDiff ℝ (⊤ : ℕ∞) (D ω) := by
    filter_upwards [hrV t, hrL] with ω h₁ h₂
    exact ⟨fun a ha x => by dsimp only [D]; rw [h₁.1 a ha, h₂.1 a ha],
      h₁.2.sub (contDiff_const.mul h₂.2)⟩
  have hDm : AEMeasurable (fun ω => spatialCnNorm j (D ω)) P :=
    norm_aemeasurable (fun x =>
      ((ContinuousMap.measurable_eval x).comp (hVm.comp measurable_prodMk_left)).sub
        (((ContinuousMap.measurable_eval x).comp (hLm.comp measurable_prodMk_left)).const_mul _))
      (hDreg.mono fun _ h => h.2.of_le (WithTop.coe_le_coe.mpr le_top))
  have hDb : eLpNorm (fun ω => spatialCnNorm j (D ω)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (C * (A * v^β)^2) := by
    have he := stationary_mild_past hd hd₁ hv.le hv₁ hl hlt hξ hH hVm hV t
    refine (eLpNorm_congr_ae (he.mono fun ω h => congrArg (spatialCnNorm j) (funext h))).trans_le ?_
    exact hD Ω P V hVm hrV _ (by positivity) hsmall t
  have hVeq : (fun ω => spatialCnNorm j (V t ω)) = fun ω =>
      spatialCnNorm j (D ω + Real.sqrt v • (L t ω : Plane → ℝ)) := by
    funext ω
    congr 1
    funext x
    change V t ω x = V t ω x - Real.sqrt v * L t ω x + Real.sqrt v * L t ω x
    ring
  have hm : AEMeasurable (fun ω => spatialCnNorm j (D ω + Real.sqrt v • (L t ω : Plane → ℝ))) P :=
    hVeq ▸ (hVtm t).1
  rw [hVeq]
  refine (spatial_add_scaled_moment hq
    (hDreg.mono fun _ h => h.2.of_le (WithTop.coe_le_coe.mpr le_top))
    (hrL.mono fun _ h => h.2.of_le (WithTop.coe_le_coe.mpr le_top))
    hDm (hLt t).2.1 hm (finite_spatial_norm hl hlt hDreg)
    (finite_spatial_norm hl hlt hrL) (by positivity) hL₀.le hDb (hLt t).2.2).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [abs_of_nonneg (Real.sqrt_nonneg v), Real.sqrt_eq_rpow]
  have hpow : (v^β)^2 = v^(2*β) := by
    rw [← Real.rpow_mul_natCast hv.le]
    congr 1
    push_cast
    ring
  calc
    _ = C*A^2 * v^(2*β) + v^(1/2 : ℝ)*L₀ := by rw [mul_pow, hpow]; ring
    _ ≤ _ := by
      rw [add_mul, mul_comm L₀]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hv hv₁ hβ) hL₀.le)

end KPZ.LinearExpansion
