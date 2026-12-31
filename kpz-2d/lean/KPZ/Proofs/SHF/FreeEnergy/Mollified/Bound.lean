module

public import KPZ.Proofs.SHF.FreeEnergy.Mollified.Core
import KPZ.Proofs.SHF.FreeEnergy.Mollified.Chain
import KPZ.Proofs.Strong.BoxPlane
import KPZ.Proofs.Strong.Units
import KPZ.Proofs.Strong.Size
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Common.Autocorrelation

/-!
# The bound (e.E.goal) in units of `R_*` (Theorem 6.3, Steps 1-5)

Source: `paper-shf/sections/06-fluctuations.tex:242-262`.

`core_bound`: for `0 < v ≤ V`, every regular white noise on the plane, `S ≥ 2`, `1 ≤ p` and the two
laws of ends of `coreLaw`, `‖G^{[0,S]}_{0,S}[μ] - γ(v) S‖_p ≤ C(p) (1/v + A_v(S))` with the
constant `coreConst η V p`, which depends on `η`, `V` and `p` only.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.MollifiedEnds

/-- The constant of (e.E.goal). -/
noncomputable def coreConst (η : Mollifier) (V p : ℝ) : ℝ :=
  2 * (p * (1 + Real.exp (max V 1 * η.autocorr 0))) + 2 * RemovalChain.oneConst η (max V 1) p +
    8 * Real.pi * RemovalChain.oneConst η (max V 1) p +
    (1 + boxConst η V p + 2 * boxConst η V (2 * p) ^ 2)

variable {η : Mollifier} {V v : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

theorem coreConst_pos (η : Mollifier) {V p : ℝ} (hp : 1 ≤ p) : 0 < coreConst η V p := by
  unfold coreConst
  have := RemovalChain.oneConst_pos η (max V 1) p
  have := boxConst_pos η V p
  have : 0 < p := by linarith
  positivity

omit [IsProbabilityMeasure P] in
theorem one_le_twoEndedGrowthSize (d : ℝ) (S : ℝ) :
    1 ≤ twoEndedGrowthSize η d v P ξ S := by
  unfold twoEndedGrowthSize
  linarith [Real.sqrt_nonneg (variance (twoEndedHeight η d v ξ 0 S 0 0) P)]

/-- **The final term** (Steps 4 and 5): the gain with the noise during `[1, S-1]` against `γ S`. -/
theorem final_bound (hV : 0 < V) (hv : 0 < v) (hvV : v ≤ V) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {S : ℝ} (hS : 2 ≤ S) (b : Bool) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun ω => gainOf η (Strong.starCutoff v) v ξ (Icc 1 (S - 1)) 0 S (coreLaw b S) ω -
        velocity η (Strong.starCutoff v) v P ξ * S) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal ((1 + boxConst η V p + 2 * boxConst η V (2 * p) ^ 2) *
        twoEndedGrowthSize η (Strong.starCutoff v) v P ξ S) := by
  have hwn := hξ.toIsWhiteNoise
  have hS0 : 0 < S := by linarith
  have hp0 : 0 < p := by linarith
  have hW := (Strong.starWindow V v hv hvV).2.2
  have := isProbabilityMeasure_coreLaw b hS0
  have hA := one_le_twoEndedGrowthSize (η := η) (v := v) (P := P) (ξ := ξ)
    (Strong.starCutoff v) S
  have hsize : Strong.size η v P ξ S = twoEndedGrowthSize η (Strong.starCutoff v) v P ξ S :=
    Strong.size_eq_twoEndedGrowthSize hwn S
  obtain ⟨hX1m, hX1⟩ := boxConst_spec η hV hp Ω P ξ hwn v hv hvV S hS
  obtain ⟨-, hX2⟩ := boxConst_spec η hV (show 1 ≤ 2 * p by linarith) Ω P ξ hwn v hv hvV S hS
  rw [hsize] at hX1 hX2
  set d := Strong.starCutoff v with hd
  set γ := velocity η d v P ξ
  set A := twoEndedGrowthSize η d v P ξ S with hAdef
  set r := growthRadius η d v P ξ S with hr
  set X : Ω → ℝ≥0∞ := fun ω => ⨆ x : Plane, ⨆ y : Plane, ENNReal.ofReal
    (|twoEndedHeight η d v ξ 0 S (r • x) (r • y) ω - γ * S| / (1 + ‖x‖ + ‖y‖) ^ (1 : ℝ))
    with hXdef
  have hfin : ∀ᵐ ω ∂P, X ω < ⊤ := ae_lt_top_of_eLpNorm hX1m.aestronglyMeasurable hp0 hX1m.eLpNorm_lt_top
  have hconv := Foundations.twoEndedConvex η d v ⊤ (Strong.starCutoff_pos v) hv.le le_top Ω P ξ
    hwn 0 S (by linarith)
  have hrpos : 0 < r := Real.sqrt_pos.2 (mul_pos hS0 (by linarith))
  let M : Ω → ℝ := fun ω => (X ω).toReal
  have hpt : ∀ᵐ ω ∂P, |gainOf η d v ξ (Icc 1 (S - 1)) 0 S (coreLaw b S) ω - γ * S| ≤
      1 + M ω + 2 * M ω ^ 2 / A := by
    filter_upwards [hconv.1, hfin] with ω hE hXω
    refine final_pointwise hS0 hA b ω hE (fun y => ?_)
    have hle : ENNReal.ofReal (|twoEndedHeight η d v ξ 0 S (r • (0 : Plane)) (r • (r⁻¹ • y)) ω -
        γ * S| / (1 + ‖(0 : Plane)‖ + ‖r⁻¹ • y‖) ^ (1 : ℝ)) ≤ X ω :=
      le_iSup₂ (f := fun x y : Plane => ENNReal.ofReal
        (|twoEndedHeight η d v ξ 0 S (r • x) (r • y) ω - γ * S| / (1 + ‖x‖ + ‖y‖) ^ (1 : ℝ)))
        0 (r⁻¹ • y)
    rw [smul_zero, smul_inv_smul₀ hrpos.ne', norm_zero, add_zero, Real.rpow_one, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos hrpos] at hle
    have h2 := (ENNReal.ofReal_le_iff_le_toReal hXω.ne).1 hle
    rw [div_le_iff₀ (by positivity)] at h2
    calc _ ≤ M ω * (1 + r⁻¹ * ‖y‖) := h2
      _ = _ := by rw [inv_mul_eq_div]; rfl
  have hFm : AEStronglyMeasurable (fun ω => gainOf η d v ξ (Icc 1 (S - 1)) 0 S (coreLaw b S) ω -
      γ * S) P :=
    ((RemovalChain.measurable_gainOf hW hξ measurableSet_Icc hS0).sub_const _).aestronglyMeasurable
  have hMm : AEStronglyMeasurable M P :=
    hX1m.aestronglyMeasurable.aemeasurable.ennreal_toReal.aestronglyMeasurable
  have hMX (q : ℝ) : eLpNorm M (ENNReal.ofReal q) P ≤ eLpNorm X (ENNReal.ofReal q) P := by
    refine eLpNorm_mono_enorm hMm fun ω => ?_
    rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, enorm_eq_self]
    exact ENNReal.ofReal_toReal_le
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  set c := 2 / A with hc
  have hc0 : 0 ≤ c := by positivity
  have hsq (ω : Ω) : c * ‖M ω‖ ^ (2 : ℝ) = 2 * M ω ^ 2 / A := by
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, Real.rpow_two, hc]
    ring
  have h1 : eLpNorm (fun _ : Ω => (1 : ℝ)) (ENNReal.ofReal p) P = 1 := by
    rw [eLpNorm_const _ (by simpa using hp0) (IsProbabilityMeasure.ne_zero P)]
    simp
  have h3 : eLpNorm (fun ω => c * ‖M ω‖ ^ (2 : ℝ)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal c * ENNReal.ofReal (boxConst η V (2 * p) * A) ^ (2 : ℝ) := by
    rw [show (fun ω => c * ‖M ω‖ ^ (2 : ℝ)) = c • (fun ω => ‖M ω‖ ^ (2 : ℝ)) from rfl,
      eLpNorm_const_smul, eLpNorm_norm_rpow M hMm two_pos, Real.enorm_eq_ofReal hc0,
      ← ENNReal.ofReal_mul hp0.le, mul_comm p 2]
    gcongr
    exact (hMX (2 * p)).trans hX2
  calc eLpNorm (fun ω => gainOf η d v ξ (Icc 1 (S - 1)) 0 S (coreLaw b S) ω - γ * S)
        (ENNReal.ofReal p) P
      ≤ eLpNorm ((fun _ : Ω => (1 : ℝ)) + M + fun ω => c * ‖M ω‖ ^ (2 : ℝ))
        (ENNReal.ofReal p) P := by
        refine eLpNorm_mono_ae_real hFm (hpt.mono fun ω hω => ?_)
        simp only [Pi.add_apply, hsq]
        rwa [Real.norm_eq_abs]
    _ ≤ 1 + ENNReal.ofReal (boxConst η V p * A) +
        ENNReal.ofReal c * ENNReal.ofReal (boxConst η V (2 * p) * A) ^ (2 : ℝ) := by
        refine (eLpNorm_add_le hp1).trans (add_le_add ?_ h3)
        refine (eLpNorm_add_le hp1).trans (add_le_add h1.le ?_)
        exact (hMX p).trans hX1
    _ = ENNReal.ofReal (1 + boxConst η V p * A + c * (boxConst η V (2 * p) * A) ^ 2) := by
        have hb1 := (boxConst_pos η V p).le
        have hb2 := (boxConst_pos η V (2 * p)).le
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, ← ENNReal.ofReal_mul hc0,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), Real.rpow_two]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hb1 := (boxConst_pos η V p).le
        have hA0 : 0 < A := by linarith
        have e : c * (boxConst η V (2 * p) * A) ^ 2 = 2 * boxConst η V (2 * p) ^ 2 * A := by
          rw [hc]; field_simp
        rw [e]
        nlinarith

/-- `log(1/d²) = 4π/v` for `d = e^{-2π/v}`. -/
theorem log_inv_starCutoff_sq (v : ℝ) :
    Real.log (1 / Strong.starCutoff v ^ 2) = 4 * Real.pi / v := by
  rw [one_div, Real.log_inv, Real.log_pow, Strong.starCutoff, Real.log_exp]
  push_cast
  ring

/-- **(e.E.goal)**: `‖G^{[0,S]}_{0,S}[μ] - γ(v) S‖_p ≤ C(p) (1/v + A_v(S))` in units of `R_*`. -/
theorem core_bound (hV : 0 < V) {p : ℝ} (hp : 1 ≤ p) (hv : 0 < v) (hvV : v ≤ V)
    (hξ : IsRegularWhiteNoise ⊤ ξ P) {S : ℝ} (hS : 2 ≤ S) (b : Bool) :
    eLpNorm (fun ω => gainOf η (Strong.starCutoff v) v ξ (Icc 0 S) 0 S (coreLaw b S) ω -
        velocity η (Strong.starCutoff v) v P ξ * S) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (coreConst η V p *
        (1 / v + twoEndedGrowthSize η (Strong.starCutoff v) v P ξ S)) := by
  have hS0 : 0 < S := by linarith
  have := isProbabilityMeasure_coreLaw b hS0
  obtain ⟨hV', -, hW⟩ := Strong.starWindow V v hv hvV
  have hd1 : Strong.starCutoff v < 1 := by
    unfold Strong.starCutoff
    rw [Real.exp_lt_one_iff, neg_lt_zero]
    positivity
  have hch := chain (μ := coreLaw b S) (η := η) hV' hW hd1 hξ hS hp
  have hfi := final_bound (η := η) hV hv hvV hξ hS b hp
  rw [log_inv_starCutoff_sq] at hch
  set A := twoEndedGrowthSize η (Strong.starCutoff v) v P ξ S
  have hA : 1 ≤ A := one_le_twoEndedGrowthSize _ _
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  have hs : (fun ω => gainOf η (Strong.starCutoff v) v ξ (Icc 0 S) 0 S (coreLaw b S) ω -
      velocity η (Strong.starCutoff v) v P ξ * S) =
      (fun ω => gainOf η (Strong.starCutoff v) v ξ (Icc 0 S) 0 S (coreLaw b S) ω -
        gainOf η (Strong.starCutoff v) v ξ (Icc 1 (S - 1)) 0 S (coreLaw b S) ω) +
      (fun ω => gainOf η (Strong.starCutoff v) v ξ (Icc 1 (S - 1)) 0 S (coreLaw b S) ω -
        velocity η (Strong.starCutoff v) v P ξ * S) := by
    funext ω; simp only [Pi.add_apply]; ring
  rw [hs]
  refine (eLpNorm_add_le hp1).trans ((add_le_add hch hfi).trans ?_)
  set E := Real.exp (max V 1 * η.autocorr 0)
  set Ko := RemovalChain.oneConst η (max V 1) p
  set Cb := 1 + boxConst η V p + 2 * boxConst η V (2 * p) ^ 2
  have hp0 : 0 < p := by linarith
  have hKo : 0 < Ko := RemovalChain.oneConst_pos η (max V 1) p
  have hCb : 0 < Cb := by have := boxConst_pos η V p; positivity
  have hE : 0 < E := Real.exp_pos _
  have hv' : 0 < 1 / v := by positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcore : coreConst η V p = (2 * (p * (1 + E)) + 2 * Ko) + 8 * Real.pi * Ko + Cb := rfl
  rw [hcore]
  set c1 := 2 * (p * (1 + E)) + 2 * Ko
  have hc1 : 0 ≤ c1 := by positivity
  have h1 : c1 ≤ c1 * A := le_mul_of_one_le_right hc1 hA
  have h2 : 0 ≤ c1 * (1 / v) := by positivity
  have h3 : 0 ≤ 8 * Real.pi * Ko * A := by positivity
  have h4 : 0 ≤ Cb * (1 / v) := by positivity
  have e1 : 2 * (p * (1 + E)) + 2 * (Ko * (1 + 4 * Real.pi / v)) =
      c1 + 8 * Real.pi * Ko * (1 / v) := by
    simp only [c1]; field_simp; ring
  rw [e1]
  nlinarith

end KPZ.SHF.MollifiedEnds
