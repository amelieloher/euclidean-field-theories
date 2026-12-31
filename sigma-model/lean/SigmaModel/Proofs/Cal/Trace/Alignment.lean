module

public import SigmaModel.Proofs.Cal.Trace.Readout
public import SigmaModel.Proofs.Cal.Trace.Moments
public import SigmaModel.Proofs.Bg.Sphere.HarmonicsZonal.Zonal
public import SigmaModel.Proofs.Point.Positive.Harmonic
public import SigmaModel.Proofs.Geom.HarmonicTrace.Normalization
public import SigmaModel.Proofs.Grad.ResponseMean.Tools

/-!
# Alignment ratios for CalTrace, P2:L5143–5153

A constant start fixes the axis. The averaged tensor is a multiple of the
unit zonal tensor there, and its scalar works at every other axis.
-/

public section

namespace SigmaModel.CalTrace

open MeasureTheory ProbabilityTheory Cal Compact Stiff Bg
open scoped NNReal ENNReal RealInnerProductSpace

noncomputable section

variable {n l : ℕ} {P : SpinTensor n l →L[ℝ] SpinTensor n l} {c : ℝ}

/-- The homogeneous harmonic multiplied by a power of the radius. -/
@[expose] def radialTensor (P : SpinTensor n l →L[ℝ] SpinTensor n l) (c : ℝ)
    (m : ℕ) (u : Amb n) : SpinTensor n l :=
  ‖u‖ ^ m • spinHarmonic P c u

theorem continuous_radialTensor (m : ℕ) : Continuous (radialTensor P c m) :=
  (continuous_norm.pow m).smul (PointPositive.continuous_spinHarmonic P c)

theorem radialTensor_rotation (hP : IsSpinHarmonic P c) (m : ℕ)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (u : Amb n) :
    radialTensor P c m (g u) = PointPositive.tensorRotCLM g (radialTensor P c m u) := by
  rw [radialTensor, g.norm_map, Harmonics.harmonic_rotate P c hP, radialTensor, map_smul]
  rfl

theorem norm_radialTensor_le (m : ℕ) (u : Amb n) :
    ‖radialTensor P c m u‖ ≤ (|c| * ‖P‖) * ‖u‖ ^ (m+l) := by
  rw [radialTensor, spinHarmonic, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_eq_abs, pow_add]
  have h := P.le_opNorm (spinPower l u)
  rw [HarmonicTrace.norm_spinPower] at h
  calc
    _ ≤ ‖u‖ ^ m * (|c| * (‖P‖ * ‖u‖ ^ l)) := by gcongr
    _ = _ := by ring

private theorem norm_mean_sub_le {Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → F} {v : F} {g : Ω → ℝ}
    (hX : MemLp X 2 μ) (hg : MemLp g 2 μ) {A B : ℝ} (hB : 0 ≤ B)
    (h : ∀ z, ‖X z - v‖ ≤ A + B * g z * (‖X z‖ + ‖v‖)) :
    ‖(∫ z, X z ∂μ) - v‖ ≤ A + B * (euclidLp μ 2 g *
      (euclidLp μ 2 X + ‖v‖)) := by
  have hg' : MemLp (fun z => ‖X z‖ + ‖v‖) 2 μ := hX.norm.add (memLp_const ‖v‖)
  have hi : Integrable X μ := hX.integrable (by norm_num)
  have hd : Integrable (fun z => X z - v) μ := hi.sub (integrable_const _)
  have hmul : Integrable (fun z => g z * (‖X z‖ + ‖v‖)) μ := hg.integrable_mul hg'
  have hs : Integrable (fun z => B * (g z * (‖X z‖ + ‖v‖))) μ := hmul.const_mul B
  have hcomp (z : Ω) : B * g z * (‖X z‖ + ‖v‖) = B * (g z * (‖X z‖ + ‖v‖)) := by ring
  have he : (∫ z, X z - v ∂μ) = (∫ z, X z ∂μ) - v := by
    rw [integral_sub hi (integrable_const _)]
    simp
  rw [← he]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [hcomp] at h
  have hbound := integral_mono hd.norm ((integrable_const A).add hs) h
  refine hbound.trans ?_
  change (∫ z, A + B * (g z * (‖X z‖ + ‖v‖)) ∂μ) ≤ _
  rw [integral_add (integrable_const _) hs, integral_const, integral_const_mul]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  have hCS := GradResponseMean.abs_integral_mul_le_euclidLp hg hg'
  have hsum : euclidLp μ 2 (fun z => ‖X z‖ + ‖v‖) ≤ euclidLp μ 2 X + ‖v‖ := by
    refine (GaussianFreeEnergy.euclidLp_add_le' (by norm_num) hX.norm (memLp_const _)).trans ?_
    simp [euclidLp, eLpNorm_norm X hX.aestronglyMeasurable,
      eLpNorm_const _ (by norm_num : (2 : ℝ≥0∞) ≠ 0) (IsProbabilityMeasure.ne_zero μ)]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hB) _
  exact (le_abs_self _).trans (hCS.trans
    (mul_le_mul_of_nonneg_left hsum ENNReal.toReal_nonneg))

/-- With a uniform second moment, concentration near a pole gives concentration
of the vector mean of any continuous test there. -/
theorem continuous_mean_at_pole {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {e : E} (hf : ContinuousAt f e) {K ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {u : Ω → E},
      MemLp (fun z => f (u z)) 2 μ → euclidLp μ 2 (fun z => f (u z)) ≤ K →
      MemLp (fun z => u z - e) 2 μ → euclidLp μ 2 (fun z => u z - e) ≤ η →
      ‖(∫ z, f (u z) ∂μ) - f e‖ ≤ ε := by
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hf (ε/2) (by positivity)
  let η := ε*δ / (2 * (1 + |K| + ‖f e‖))
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η, hη, fun {Ω} _ {μ} _ {u} hX hXK hu huη => ?_⟩
  have hg : MemLp (fun z => ‖u z-e‖) 2 μ := hu.norm
  have hgn : euclidLp μ 2 (fun z => ‖u z-e‖) = euclidLp μ 2 (fun z => u z-e) := by
    unfold euclidLp
    rw [eLpNorm_norm _ hu.aestronglyMeasurable]
  have h := norm_mean_sub_le (v := f e) hX hg (A := ε/2) (B := δ⁻¹) (by positivity) ?_
  · refine h.trans ?_
    rw [hgn]
    calc
      _ ≤ ε/2 + δ⁻¹ * (η * (1 + |K| + ‖f e‖)) := by
        gcongr
        all_goals first
          | linarith [le_abs_self K]
          | exact add_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
      _ = ε := by dsimp [η]; field_simp; ring
  · intro z
    by_cases hz : ‖u z-e‖ < δ
    · have hn := hcont (show dist (u z) e < δ by rwa [dist_eq_norm])
      rw [dist_eq_norm] at hn
      exact hn.le.trans (le_add_of_nonneg_right (by positivity))
    · refine (norm_sub_le _ _).trans ?_
      have hge : 1 ≤ δ⁻¹ * ‖u z-e‖ := by
        rw [inv_mul_eq_div, le_div_iff₀ hδ, one_mul]
        exact le_of_not_gt hz
      exact (le_mul_of_one_le_left (by positivity) hge).trans
        (le_add_of_nonneg_left (by positivity))

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules} {E : Reference D true}

/-- The mean along a reverse run, with its starting field left as a parameter. -/
@[expose] def radialMean (E : Reference D true) {l : ℕ}
    (P : SpinTensor s.n l →L[ℝ] SpinTensor s.n l) (c : ℝ)
    (m : ℕ) (i k : Fin (s.J+1)) (x : s.LevelSite true i) (V : Level s true k) :
    SpinTensor s.n l := ∫ z, radialTensor P c m (readout D i x z.q) ∂E.givenV k V

theorem radialMean_rotation (hr : r.Valid) (hE : E.Valid r)
    (hsupp : CalScalarBump.StepSupport E r) {l : ℕ}
    {P : SpinTensor s.n l →L[ℝ] SpinTensor s.n l} {c : ℝ} (hP : IsSpinHarmonic P c)
    (m : ℕ) (i k : Fin (s.J+1)) (x : s.LevelSite true i)
    {V : Level s true k} (hV : V ∈ levelSupport D r.t true k) (g : Amb s.n ≃ₗᵢ[ℝ] Amb s.n) :
    radialMean E P c m i k x (rotConfig g V) =
      tensorRot g (radialMean E P c m i k x V) := by
  unfold radialMean
  exact integral_micro_rotation hr hE hsupp k hV g
    ((continuous_radialTensor m).comp (continuous_readout i x)) (PointPositive.tensorRotCLM g)
    (fun q => by
      simp only [Function.comp_apply, readout_rotation]
      exact radialTensor_rotation hP m g _)

theorem radialMean_mem {l : ℕ} {P : SpinTensor s.n l →L[ℝ] SpinTensor s.n l}
    {c : ℝ} (hP : IsSpinHarmonic P c) (hE : E.Valid r) (m : ℕ)
    (i k : Fin (s.J+1)) (x : s.LevelSite true i) (V : Level s true k) :
    IsSymmetricTraceless (radialMean E P c m i k x V) := by
  have := CalScalarBump.givenV_prob hE k V
  exact PointPositive.integral_spinHarmonic_mem _ P c hP _ _
    (integrable_micro ((continuous_radialTensor m).comp (continuous_readout i x)) _)

/-- Ratios are computed at a single fixed pole, and equivariance extends the
same equality to every constant start. -/
theorem radialMean_alignment (hr : r.Valid) (hE : E.Valid r)
    (hsupp : CalScalarBump.StepSupport E r) {l : ℕ}
    {P : SpinTensor s.n l →L[ℝ] SpinTensor s.n l} {c : ℝ} (hP : IsSpinHarmonic P c)
    (i k : Fin (s.J+1)) (x : s.LevelSite true i) (e₀ : Sph s.n)
    (hconst : ∀ e : Sph s.n, (fun _ => e) ∈ levelSupport D r.t true k) (m : ℕ) :
    let a := inner ℝ (spinHarmonic P c (e₀ : Amb s.n)) (radialMean E P c m i k x (fun _ => e₀))
    ∀ e : Sph s.n, radialMean E P c m i k x (fun _ => e) = a • spinHarmonic P c (e : Amb s.n) := by
  dsimp only
  have h0 := HarmonicZonal.proof s.n l (by have := hs.1; omega) P c hP e₀
    (radialMean E P c m i k x (fun _ => e₀)) (radialMean_mem hP hE m i k x _)
    (fun g hg => by
      have h := radialMean_rotation hr hE hsupp hP m i k x (hconst e₀) g
      have hrot : rotConfig g (fun _ : s.LevelSite true k => e₀) = fun _ => e₀ :=
        funext fun _ => Subtype.ext hg
      rw [hrot] at h
      exact h.symm)
  intro e
  let g := (ℝ ∙ ((e₀ : Amb s.n) - (e : Amb s.n)))ᗮ.reflection
  have hge : g (e₀ : Amb s.n) = (e : Amb s.n) :=
    Submodule.reflection_sub (by simp : ‖(e₀ : Amb s.n)‖ = ‖(e : Amb s.n)‖)
  have hrot : rotConfig g (fun _ : s.LevelSite true k => e₀) = fun _ => e :=
    funext fun _ => Subtype.ext hge
  rw [← hrot, radialMean_rotation hr hE hsupp hP m i k x (hconst e₀) g]
  conv_lhs => rw [h0]
  change PointPositive.tensorRotCLM g (_ • _) = _
  rw [map_smul, PointPositive.tensorRotCLM_apply, ← Harmonics.harmonic_rotate P c hP, hge]

end
end SigmaModel.CalTrace
