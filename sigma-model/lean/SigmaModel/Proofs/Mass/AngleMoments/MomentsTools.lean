module

public import SigmaModel.Defs.FormCalc.Laws
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! L6342–L6347: centred moment and form projection estimates for continuous tests. -/

public section

namespace SigmaModel.MassAngleMoments

open MeasureTheory FormCalc
open scoped ENNReal

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup E]
  {μ : Measure X} [IsFiniteMeasure μ]

theorem continuous_memLp (f : X → E) (hf : Continuous f) :
    MemLp f 2 μ :=
  hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure μ] in
theorem lpNorm_le_of_eLpNorm_le {f : X → E} {C : ℝ}
    (h : eLpNorm f 2 μ ≤ ENNReal.ofReal C) (hC : 0 ≤ C) :
    lpNorm f 2 μ ≤ C := by
  rw [lpNorm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal hC)

theorem continuous_lpNorm_add {f g : X → ℝ} (hf : Continuous f) :
    lpNorm (fun x => f x + g x) 2 μ ≤ lpNorm f 2 μ + lpNorm g 2 μ :=
  lpNorm_add_le (continuous_memLp f hf) (by norm_num)

theorem continuous_lpNorm_mono {f : X → E} {g : X → ℝ}
    (hg : Continuous g) (h : ∀ x, ‖f x‖ ≤ g x) :
    lpNorm f 2 μ ≤ lpNorm g 2 μ :=
  lpNorm_mono_real (continuous_memLp g hg) h

theorem lpNorm_centered_le {ν : Measure X} [IsProbabilityMeasure ν]
    {f : X → ℝ} (hf : Continuous f) :
    lpNorm (fun x => f x - ∫ y, f y ∂ν) 2 ν ≤ 2 * lpNorm f 2 ν := by
  have hi : |∫ y, f y ∂ν| ≤ lpNorm f 2 ν := by
    calc
      _ ≤ ∫ y, ‖f y‖ ∂ν := norm_integral_le_integral_norm f
      _ = lpNorm f 1 ν := (lpNorm_one_eq_integral_norm
        hf.aestronglyMeasurable).symm
      _ ≤ lpNorm f 2 ν := by
        unfold lpNorm
        exact ENNReal.toReal_mono (continuous_memLp f hf).eLpNorm_ne_top
          (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
  calc
    _ ≤ lpNorm f 2 ν + lpNorm (fun _ : X => ∫ y, f y ∂ν) 2 ν :=
      lpNorm_sub_le (continuous_memLp f hf) (by norm_num)
    _ ≤ _ := by
      rw [lpNorm_const' (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)]
      simp only [probReal_univ, Real.one_rpow, mul_one, Real.norm_eq_abs]
      linarith

variable {ι : Type*} [Fintype ι] {n p : ℕ}
  {ν : Measure (Config ι n)} [IsFiniteMeasure ν]
  {𝕜 : Type*} [RCLike 𝕜]

theorem cls_norm_le {W : Config ι n → Idx ι n p → 𝕜}
    (hW : Continuous (fun q => arr (W q))) :
    ‖cls ν W‖ ≤ lpNorm (fun q => arr (W q)) 2 ν := by
  have h := continuous_memLp _ hW (μ := ν)
  unfold cls
  rw [dite_eq_left h]
  refine ((formSpace 𝕜 ν p).norm_orthogonalProjectionOnto_apply_le _).trans_eq ?_
  rw [Lp.norm_def, lpNorm, eLpNorm_congr_ae h.coeFn_toLp]

theorem funArr_norm (c : 𝕜) :
    ‖arr (funArr (ι := ι) (n := n) c)‖ = ‖c‖ := by
  rw [PiLp.norm_eq_of_L2]
  simp [arr, funArr]

theorem funArr_continuous {f : Config ι n → 𝕜} (hf : Continuous f) :
    Continuous (fun q => arr (funArr (ι := ι) (n := n) (f q))) := by
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun i => by simpa [arr, funArr] using hf

theorem funCls_norm_le {f : Config ι n → 𝕜} (hf : Continuous f) :
    ‖funCls ν f‖ ≤ lpNorm f 2 ν := by
  apply (cls_norm_le (funArr_continuous hf)).trans
  apply le_of_eq
  unfold lpNorm
  congr 1
  apply le_antisymm <;> apply eLpNorm_mono
  · exact (funArr_continuous hf).aestronglyMeasurable
  · intro q
    rw [funArr_norm]
  · exact hf.aestronglyMeasurable
  · intro q
    rw [funArr_norm]

theorem funCls_sub {f g : Config ι n → 𝕜} (hf : Continuous f) (hg : Continuous g) :
    funCls ν (fun q => f q - g q) = funCls ν f - funCls ν g := by
  have h₁ := continuous_memLp _ (funArr_continuous hf) (μ := ν)
  have h₂ := continuous_memLp _ (funArr_continuous hg) (μ := ν)
  have h₃ : MemLp (fun q => arr (funArr (f q - g q))) 2 ν :=
    continuous_memLp _ (funArr_continuous (hf.sub hg))
  unfold funCls cls
  dsimp only
  rw [dite_eq_left h₃, dite_eq_left h₁, dite_eq_left h₂, ← map_sub]
  congr 1
  apply Lp.ext
  filter_upwards [h₁.coeFn_toLp, h₂.coeFn_toLp, h₃.coeFn_toLp,
    Lp.coeFn_sub (h₁.toLp _) (h₂.toLp _)] with q h₁q h₂q h₃q hq
  rw [h₃q, hq]
  simp only [Pi.sub_apply, h₁q, h₂q]
  apply PiLp.ext
  intro I
  simp [arr, funArr, mul_sub]

end SigmaModel.MassAngleMoments
