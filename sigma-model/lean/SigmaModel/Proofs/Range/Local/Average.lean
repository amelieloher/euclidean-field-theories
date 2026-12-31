module

public import SigmaModel.Proofs.Point.ConditionalWave.WaveSymbols
public import SigmaModel.Proofs.Range.Gap.BoundedGenerator
public import SigmaModel.Proofs.Range.Local.TimeKernel
public import Mathlib.Analysis.Convex.Integral

/-!
# Time averages of the waves (P2:L6512–L6534)

For a closed operator `D` with graph `G`, its form calculus `P` and its wave group `W`, a finite
measure `ρs` on bounded times gives the multiplier `m(r) = ∫ sin(t√r)/√r dρs(t)`. The form
`y = D m(ℒ) x` is a sine average of the waves, and `δ y = x - ∫ cos(t√ℒ) x dρc(t)` if `r m(r) = 1 -
∫ cos(t√r) dρc(t)`. `spectral_error` is Step 1 of the proof.
-/

public section

open MeasureTheory Set
open scoped NNReal InnerProductSpace

namespace SigmaModel.RangeLocal

open Bg Spectrum HeatCalculus

/-- A finite integral of points of a closed subspace is in the subspace. -/
theorem integral_mem_submodule {S V : Type*} [MeasurableSpace S] {ρ : Measure S} [IsFiniteMeasure ρ]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [CompleteSpace V]
    {K : Submodule ℂ V} (hK : IsClosed (K : Set V)) {f : S → V} (hf : ∀ᵐ t ∂ρ, f t ∈ K)
    (hi : Integrable f ρ) : ∫ t, f t ∂ρ ∈ K := by
  by_cases h : ρ = 0
  · simp [h]
  · have : NeZero ρ := ⟨h⟩
    have hm : ⨍ t, f t ∂ρ ∈ (K : Set V) :=
      (K.restrictScalars ℝ).convex.average_mem hK hf hi
    have he := measure_smul_average ρ f
    rw [← he]
    exact (K.restrictScalars ℝ).smul_mem _ hm

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

local notation "V" => WithLp 2 (E × F)
local notation "pair" => WithLp.toLp 2

variable {G : Submodule ℂ (WithLp 2 (E × F))}
  {W : ℝ → WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F)}
  {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}

/-- The one-form of the sine average. -/
@[expose] noncomputable def sineForm (W : ℝ → WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F)) (ρ : Measure ℝ) (x : E) : F :=
  -Complex.I • ∫ t, (W t (pair (x, (0 : F)))).snd ∂ρ

/-- The cosine average. -/
@[expose] noncomputable def cosineMean (W : ℝ → WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F)) (ρ : Measure ℝ) (x : E) : E :=
  ∫ t, (W t (pair (x, (0 : F)))).fst ∂ρ

section Integrable

variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]

theorem wave_norm (hW : FormCalc.IsWaveGroup G W) (t : ℝ) (v : V) : ‖W t v‖ = ‖v‖ := by
  simpa only [map_zero, dist_zero_right] using (hW.isometry t).dist_eq v 0

theorem integrable_wave (hW : FormCalc.IsWaveGroup G W) (v : V) :
    Integrable (fun t => W t v) ρ := by
  have hs : StronglyMeasurable (fun t => W t v) := (hW.continuous v).stronglyMeasurable
  exact Integrable.of_bound hs.aestronglyMeasurable ‖v‖ (.of_forall fun t => (wave_norm hW t v).le)

theorem integrable_wave_fst (hW : FormCalc.IsWaveGroup G W) (v : V) :
    Integrable (fun t => (W t v).fst) ρ :=
  (WithLp.fstL 2 ℂ E F).integrable_comp (integrable_wave hW v)

theorem integrable_wave_snd (hW : FormCalc.IsWaveGroup G W) (v : V) :
    Integrable (fun t => (W t v).snd) ρ :=
  (WithLp.sndL 2 ℂ E F).integrable_comp (integrable_wave hW v)

end Integrable

theorem abs_waveSine_le (r : ℝ≥0) (t : ℝ) : |waveSine r t| ≤ |t| := by
  have he : waveSine r t = t * Real.sinc (t * √(r : ℝ)) := by
    by_cases hr : (r : ℝ) = 0
    · simp [waveSine, hr]
    by_cases ht : t = 0
    · simp [waveSine, ht]
    have hs : √(r : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne r.2 (Ne.symm hr))
    rw [waveSine, ite_eq_right hr, Real.sinc_of_ne_zero (mul_ne_zero ht hs)]
    field_simp
  rw [he, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sinc_le_one _)

theorem measurable_waveSine_uncurry :
    Measurable (Function.uncurry fun (t : ℝ) (r : ℝ≥0) => ((waveSine r t : ℝ) : ℂ)) := by
  unfold waveSine
  refine Complex.continuous_ofReal.measurable.comp (Measurable.ite ?_ (by fun_prop) (by fun_prop))
  exact measurableSet_eq_fun (by fun_prop) measurable_const

/-- The multiplier `m(r) = ∫ sin(t√r)/√r dρ(t)`. -/
@[expose] noncomputable def sineSymbol (ρ : Measure ℝ) (r : ℝ≥0) : ℝ := ∫ t, waveSine r t ∂ρ

/-- The multiplier `∫ cos(t√r) dρ(t)`. -/
@[expose] noncomputable def cosineSymbol (ρ : Measure ℝ) (r : ℝ≥0) : ℝ := ∫ t, Real.cos (t * √(r : ℝ)) ∂ρ

variable [CompleteSpace E]

theorem cosineSymbol_average (hP : IsCalculus P) (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    IsSymbol (fun r => (cosineSymbol ρ r : ℂ)) ∧ ∀ x : E,
      P (fun r => (cosineSymbol ρ r : ℂ)) x = ∫ t, P (fun r => (Real.cos (t * √(r : ℝ)) : ℂ)) x ∂ρ := by
  have h := SpectrumAverage.proof E P hP ℝ ρ (fun t r => (Real.cos (t * √(r : ℝ)) : ℂ)) (fun _ => 1)
    (by fun_prop) (integrable_const _) (fun t r => by
      rw [Complex.norm_real]; exact Real.abs_cos_le_one _)
  have he : (fun r : ℝ≥0 => (cosineSymbol ρ r : ℂ)) =
      fun r : ℝ≥0 => ∫ t, (Real.cos (t * √(r : ℝ)) : ℂ) ∂ρ := funext fun r => integral_ofReal.symm
  rw [he]
  exact ⟨h.1, fun x => (h.2 x).2⟩

theorem sineSymbol_average (hP : IsCalculus P) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hB : Integrable (fun t => |t|) ρ) :
    IsSymbol (fun r => (sineSymbol ρ r : ℂ)) ∧ ∀ x : E,
      Integrable (fun t => P (fun r => (waveSine r t : ℂ)) x) ρ ∧
      P (fun r => (sineSymbol ρ r : ℂ)) x = ∫ t, P (fun r => (waveSine r t : ℂ)) x ∂ρ := by
  have h := SpectrumAverage.proof E P hP ℝ ρ (fun t r => (waveSine r t : ℂ)) (fun t => |t|)
    measurable_waveSine_uncurry hB (fun t r => by
      rw [Complex.norm_real]; exact abs_waveSine_le r t)
  have he : (fun r : ℝ≥0 => (sineSymbol ρ r : ℂ)) = fun r : ℝ≥0 => ∫ t, (waveSine r t : ℂ) ∂ρ :=
    funext fun r => integral_ofReal.symm
  rw [he]
  exact ⟨h.1, h.2⟩

variable [CompleteSpace F]

/-- The sine average is the gradient of the multiplier `m(ℒ)x`. -/
theorem sineForm_mem (hP : IsFormCalculus G P) (hW : FormCalc.IsWaveGroup G W) {ρ : Measure ℝ}
    [IsFiniteMeasure ρ] (hB : Integrable (fun t => |t|) ρ) (x : E) :
    pair (P (fun r => (sineSymbol ρ r : ℂ)) x, sineForm W ρ x) ∈ G := by
  obtain ⟨hi, he⟩ := (sineSymbol_average hP.calculus ρ hB).2 x
  have hs := integrable_wave_snd hW (pair (x, (0 : F))) (ρ := ρ)
  let f : ℝ → V := fun t => pair (P (fun r => (waveSine r t : ℂ)) x,
    -Complex.I • (W t (pair (x, (0 : F)))).snd)
  have hf (t : ℝ) : f t ∈ G := by
    have h := G.smul_mem (-Complex.I) (ConditionalWave.sine_exact hP hW x t)
    have e : -Complex.I • pair (Complex.I • P (fun r => (waveSine r t : ℂ)) x,
        (W t (pair (x, (0 : F)))).snd) = f t := by
      rw [← WithLp.toLp_smul, Prod.smul_mk, smul_smul]
      simp [f]
    rwa [e] at h
  have hfi : Integrable (fun t => (P (fun r => (waveSine r t : ℂ)) x,
      -Complex.I • (W t (pair (x, (0 : F)))).snd)) ρ := hi.prodMk (hs.smul (-Complex.I))
  let L := (WithLp.prodContinuousLinearEquiv 2 ℂ E F).symm.toContinuousLinearMap
  have hLi : Integrable f ρ := L.integrable_comp hfi
  have hm := integral_mem_submodule hP.graph.closed (.of_forall hf) hLi
  have hs' : Integrable (fun t => -Complex.I • (W t (pair (x, (0 : F)))).snd) ρ := hs.smul (-Complex.I)
  have hv : ∫ t, f t ∂ρ = pair (P (fun r => (sineSymbol ρ r : ℂ)) x, sineForm W ρ x) := by
    change ∫ t, L (P (fun r => (waveSine r t : ℂ)) x, -Complex.I • (W t (pair (x, (0 : F)))).snd) ∂ρ = _
    rw [L.integral_comp_comm hfi, integral_pair hi hs', ← he, integral_smul]
    rfl
  rwa [hv] at hm

variable {ρs ρc : Measure ℝ} [IsFiniteMeasure ρc]

omit [CompleteSpace F] in
theorem moment_symbol (hP : IsCalculus P)
    (hm : ∀ r : ℝ≥0, (r : ℝ) * sineSymbol ρs r = 1 - cosineSymbol ρc r) :
    IsSymbol (fun r => (r : ℂ) * (sineSymbol ρs r : ℂ)) := by
  have he : (fun r : ℝ≥0 => (r : ℂ) * (sineSymbol ρs r : ℂ)) =
      fun r => 1 - (cosineSymbol ρc r : ℂ) := by
    funext r
    exact_mod_cast hm r
  rw [he]
  exact symbolSub (symbolConst 1) (cosineSymbol_average hP ρc).1

variable [IsFiniteMeasure ρs]

/-- The divergence of the sine average, P2:L6530–L6533. -/
theorem sineForm_adjoint (hP : IsFormCalculus G P) (hW : FormCalc.IsWaveGroup G W)
    (hB : Integrable (fun t => |t|) ρs)
    (hm : ∀ r : ℝ≥0, (r : ℝ) * sineSymbol ρs r = 1 - cosineSymbol ρc r) (x : E) :
    GraphAdjoint G (sineForm W ρs x) (x - cosineMean W ρc x) ∧
      x - cosineMean W ρc x = P (fun r => (r : ℂ) * (sineSymbol ρs r : ℂ)) x := by
  have hs := (sineSymbol_average hP.calculus ρs hB).1
  have hrs := moment_symbol hP.calculus hm
  obtain ⟨d, hd, hadj⟩ := generator_of_bounded_symbol hP hs hrs x
  have hdy : d = sineForm W ρs x := by
    have h := G.sub_mem hd (sineForm_mem hP hW hB x)
    rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self] at h
    exact sub_eq_zero.1 (hP.graph.single_valued _ h)
  have hv : x - cosineMean W ρc x = P (fun r => (r : ℂ) * (sineSymbol ρs r : ℂ)) x := by
    have he : (fun r : ℝ≥0 => (r : ℂ) * (sineSymbol ρs r : ℂ)) =
        fun r => 1 - (cosineSymbol ρc r : ℂ) := by
      funext r
      exact_mod_cast hm r
    have hc := cosineSymbol_average hP.calculus ρc
    rw [he, calculusSub hP.calculus (symbolConst 1) hc.1, hP.calculus.one,
      _root_.sub_apply, hc.2 x, cosineMean, ConditionalWave.scalar_cosine hP hW x]
    rfl
  rw [hdy] at hadj
  exact ⟨hv ▸ hadj, hv⟩

end SigmaModel.RangeLocal
