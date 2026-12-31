module

public import KPZ.Statements.Sec07.Linear
import KPZ.Proofs.Sec07.Linear.Quadratic
import KPZ.Proofs.Sec07.Linear.StationaryData
import KPZ.Proofs.Sec07.Linear.StationaryIdentity
import KPZ.Proofs.Sec07.Linear.Norms
import KPZ.Proofs.Sec07.Linear.Bootstrap
import KPZ.Proofs.Sec07.Linear.SmallMoment
import KPZ.Proofs.Sec07.Linear.Remainder
import KPZ.Proofs.Foundations.HeatDuhamel
import KPZ.Proofs.Foundations.LinearField.Convolution

/-! Lemma 7.1, the common-noise expansion of the stationary field at small strength. -/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

open Foundations LinearExpansion

theorem stationaryFieldExpansion : StationaryFieldExpansion.Stmt := by
  intro η d l hd hd₁ hl hlt j p hp
  have hp₂ : 1 ≤ 2*p := by linarith
  have hp₄ : 1 ≤ 2*(2*p) := by linarith
  have hq₂ : 1 ≤ ENNReal.ofReal (2*p) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp₂
  obtain ⟨C₀, hC₀, hQ⟩ := quadratic_data η hd hd₁ hl hlt j hp
  obtain ⟨A, hA, hA'⟩ := stationary_sqrt_moment η hd hd₁ hl hlt (j+1) hp₂
  obtain ⟨B, hB, hB'⟩ := stationary_sqrt_moment η hd hd₁ hl hlt (j+1+1) hp₄
  obtain ⟨U, hU, hU'⟩ := stationaryHeatConvolution η d l hd hd₁ hl hlt 1 one_pos (j+1) (2*p) hp₂
  obtain ⟨J, hJ, hJ'⟩ := self_duhamel_moment hl hlt (j+1) hp₂
  obtain ⟨_, K, _, hK, _, hDuh⟩ := centeredHeatDuhamelMemLp l hl hlt j p hp
  let C₁ := K*(J*B^2)*(A+U)
  let C := C₀ + C₁
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  refine ⟨C, add_pos_of_pos_of_nonneg hC₀ hC₁, ?_⟩
  intro Ω _ P _ ξ hξ v hv hv₁ H hH t L Q V E
  obtain ⟨W, hWm, hW⟩ := stationary_centered_version (zero_lt_one.trans_le hl) hlt hH
  have hWt (s : ℝ) : ∀ᵐ ω ∂P, W s ω = center l (H s ω) := hW.mono fun _ h => h s
  obtain ⟨hWreg, _⟩ := centered_version_data η hd hd₁ hv.le hv₁ hl hlt hH hWt
  have hWreg' (s : ℝ) : ∀ᵐ ω ∂P, IsPeriodic l (W s ω) ∧ ContDiff ℝ (⊤ : ℕ∞) (W s ω) :=
    (hWreg s).mono fun _ h => ⟨h.1, h.2.2⟩
  obtain ⟨hLm, hLu, _⟩ := hU' Ω P ξ hξ
  have hLreg (s : ℝ) : ∀ᵐ ω ∂P, IsPeriodic l (L s ω) ∧ ContDiff ℝ (⊤ : ℕ∞) (L s ω) :=
    (hLu s).1.mono fun _ h => ⟨h.1, h.2.2⟩
  obtain ⟨hprof, hQi, hLQ, hQm, hLn, hQn, hLQb⟩ := hQ Ω P ξ hξ t
  let c := Real.sqrt v
  let D (s : ℝ) (ω : Ω) : Height := W s ω - c • L s ω
  let S (s : ℝ) (ω : Ω) : Height := W s ω + c • L s ω
  have hDm : Measurable (Function.uncurry D) := hWm.sub (hLm.const_smul c)
  have hSm : Measurable (Function.uncurry S) := hWm.add (hLm.const_smul c)
  have hDS (s : ℝ) : ∀ᵐ ω ∂P, IsPeriodic l (D s ω) ∧ IsPeriodic l (S s ω) ∧
      ContDiff ℝ ((j+1 : ℕ) : ℕ∞) (D s ω) ∧ ContDiff ℝ ((j+1 : ℕ) : ℕ∞) (S s ω) := by
    filter_upwards [hWreg' s, hLreg s] with ω hw hh
    have hw' : ContDiff ℝ ((j+1 : ℕ) : ℕ∞) (W s ω : Plane → ℝ) :=
      hw.2.of_le (WithTop.coe_le_coe.mpr le_top)
    have hl' : ContDiff ℝ ((j+1 : ℕ) : ℕ∞) (L s ω : Plane → ℝ) :=
      hh.2.of_le (WithTop.coe_le_coe.mpr le_top)
    exact ⟨fun a ha x => by
        change W s ω (x+a) - c * L s ω (x+a) = W s ω x - c * L s ω x
        rw [hw.1 a ha, hh.1 a ha],
      fun a ha x => by
        change W s ω (x+a) + c * L s ω (x+a) = W s ω x + c * L s ω x
        rw [hw.1 a ha, hh.1 a ha],
      hw'.sub (contDiff_const.mul hl'), hw'.add (contDiff_const.mul hl')⟩
  have hmid (s : ℝ) := stationary_mild_past hd hd₁ hv.le hv₁ hl hlt hξ hH hWm hWt s
  have hA₁ := hA' Ω P ξ hξ v hv hv₁ H hH W hWm hWt
  have hB₁ := hB' Ω P ξ hξ v hv hv₁ H hH W hWm hWt
  have hDb (s : ℝ) : eLpNorm (fun ω => spatialCnNorm (j+1) (D s ω)) (ENNReal.ofReal (2*p)) P ≤
      ENNReal.ofReal (J*B^2*v) := by
    have he := (hmid s).mono fun ω h => congrArg (spatialCnNorm (j+1))
      (show (D s ω : Plane → ℝ) = _ from funext h)
    refine (eLpNorm_congr_ae he).trans_le ((hJ' Ω P W hWm hWreg' _
      (by positivity) hB₁ s).trans_eq ?_)
    congr 1
    rw [mul_pow, Real.sq_sqrt hv.le, mul_assoc]
  have hSb (s : ℝ) : eLpNorm (fun ω => spatialCnNorm (j+1) (S s ω)) (ENNReal.ofReal (2*p)) P ≤
      ENNReal.ofReal ((A+U)*c) := by
    have hw (r : ℝ) : ∀ᵐ ω ∂P, ContDiff ℝ ((j+1 : ℕ) : ℕ∞) (W r ω : Plane → ℝ) :=
      (hWreg' r).mono fun _ h => h.2.of_le (WithTop.coe_le_coe.mpr le_top)
    have hh : ∀ᵐ ω ∂P, ContDiff ℝ ((j+1 : ℕ) : ℕ∞) (L s ω : Plane → ℝ) :=
      (hLreg s).mono fun _ h => h.2.of_le (WithTop.coe_le_coe.mpr le_top)
    have hm := norm_aemeasurable (fun x => (ContinuousMap.measurable_eval x).comp
      (hWm.comp measurable_prodMk_left)) (hw s)
    have hSm' := norm_aemeasurable (fun x => (ContinuousMap.measurable_eval x).comp
      (hSm.comp measurable_prodMk_left)) ((hDS s).mono fun _ h => h.2.2.2)
    refine (spatial_add_scaled_moment hq₂ (hw s) hh hm (hLu s).2.1 hSm'
      (finite_spatial_norm hl hlt (hWreg' s)) (finite_spatial_norm hl hlt (hLreg s))
      (by positivity) hU.le (hA₁ s) (hLu s).2.2).trans_eq ?_
    congr 1
    rw [abs_of_nonneg (Real.sqrt_nonneg v)]
    change A*c + c*U = _
    ring
  obtain ⟨_, _, hRreg, hRn, hRb⟩ := hDuh Ω P D S hDm hSm hDS
    (J*B^2*v) ((A+U)*c) (by positivity) (by positivity) hDb hSb t
  obtain ⟨hWi, _, hWQ, _, _⟩ := hDuh Ω P W W hWm hWm
    (fun s => (hWreg' s).mono fun _ h => ⟨h.1, h.1, h.2.of_le (WithTop.coe_le_coe.mpr le_top),
      h.2.of_le (WithTop.coe_le_coe.mpr le_top)⟩)
    (A*c) (A*c) (by positivity) (by positivity) hA₁ hA₁ t
  have hregPair (s : ℝ) : ∀ᵐ ω ∂P, IsPeriodic l (W s ω) ∧ IsPeriodic l (L s ω) ∧
      ContDiff ℝ (1 : ℕ∞) (W s ω) ∧ ContDiff ℝ (1 : ℕ∞) (L s ω) := by
    filter_upwards [hWreg' s, hLreg s] with ω hw hh
    exact ⟨hw.1, hh.1, hw.2.of_le (WithTop.coe_le_coe.mpr le_top),
      hh.2.of_le (WithTop.coe_le_coe.mpr le_top)⟩
  have hIL (x : Plane) : ∀ᵐ ω ∂P, IntegrableOn
      (fun s => HeatDuhamel.source l (t-s) (L s ω) (L s ω) x) (Set.Iio t) := by
    simpa only [HeatDuhamel.source, real_inner_self_eq_norm_sq] using hQi x
  have hdiff := duhamel_difference (zero_lt_one.trans_le hl) hlt hWm hLm hregPair c t hWi hIL
  let R (ω : Ω) := centeredHeatDuhamel l (fun s => D s ω) (fun s => S s ω) t
  let e := TopologicalSpace.denseSeq Plane
  have hER : E =ᵐ[P] R := by
    filter_upwards [ae_all_iff.2 (fun n => hdiff (e n)), hmid t, hWt t, hRreg, hWQ, hLQ] with
      ω he hω hWtω hRω hWω hLω
    let QW := centeredHeatDuhamel l (fun s => W s ω) (fun s => W s ω) t
    have hEq : (fun x => QW x - c^2 * Q ω x) = R ω :=
      (TopologicalSpace.denseRange_denseSeq Plane).equalizer
        (hWω.1.continuous.sub (continuous_const.mul hLω.2.continuous))
        hRω.1.continuous (funext he)
    funext x
    change V ω x - c * L t ω x - v * Q ω x = R ω x
    have h : V ω = W t ω := hWtω.symm
    rw [h, hω x, ← hEq]
    change QW x - v * Q ω x = QW x - c^2 * Q ω x
    rw [Real.sq_sqrt hv.le]
  have hEn : AEMeasurable (fun ω => spatialCnNorm j (E ω)) P :=
    hRn.congr (hER.symm.mono fun _ h => congrArg (spatialCnNorm j) h)
  have hE : eLpNorm (fun ω => spatialCnNorm j (E ω)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (C * v^(3/2 : ℝ)) := by
    refine (eLpNorm_congr_ae (hER.mono fun _ h => congrArg (spatialCnNorm j) h)).trans_le
      (hRb.trans ?_)
    apply ENNReal.ofReal_le_ofReal
    have hvpow : v * c = v^(3/2 : ℝ) := by
      calc
        v * c = v^(1 : ℝ) * v^(1/2 : ℝ) := by
          rw [Real.rpow_one, ← Real.sqrt_eq_rpow]
        _ = v^(3/2 : ℝ) := by rw [← Real.rpow_add hv]; norm_num
    calc
      _ = C₁ * (v*c) := by dsimp only [C₁]; ring
      _ ≤ _ := by
        rw [hvpow]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀.le) (by positivity)
  have hsm : ∀ᵐ ω ∂P, ContDiff ℝ (⊤ : ℕ∞) (L t ω) ∧
      ContDiff ℝ (⊤ : ℕ∞) (Q ω) ∧ ContDiff ℝ (⊤ : ℕ∞) (V ω) := by
    filter_upwards [hLQ, hWreg' t, hWt t] with ω h₁ h₂ h₃
    have h : V ω = W t ω := h₃.symm
    exact ⟨h₁.1, h₁.2, h ▸ h₂.2⟩
  have hp₀ := zero_lt_one.trans_le hp
  refine ⟨hprof, hQi, hsm, hQm, hLn, hQn, hEn, ?_, ?_⟩
  · rw [← eLpNorm_spatial_eq hp₀ hLn, ← eLpNorm_spatial_eq hp₀ hQn]
    exact hLQb.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hC₁))
  · rwa [← eLpNorm_spatial_eq hp₀ hEn]

end KPZ
