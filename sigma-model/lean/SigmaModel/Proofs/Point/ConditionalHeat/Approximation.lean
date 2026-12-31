module

public import SigmaModel.Statements.Point.RangeHeat
public import SigmaModel.Statements.Point.Wave
public import SigmaModel.Proofs.Point.ConditionalHeat.GraphHeat

/-!
# RangeHeatApproximation (L7458–L7463, L7490)
The odd Gaussian average compares the gradients. A second Gaussian moment
bounds the contribution beyond the wave comparison interval.
-/

public section

open MeasureTheory Filter
open scoped NNReal Topology

namespace SigmaModel.ConditionalHeat

open Bg Spectrum FormCalc SpectrumHeatWave

private theorem second_moment_integrable {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun s => s ^ 2 * gaussian τ s) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := (4 * τ)⁻¹)
    (by positivity) (by norm_num : (-1 : ℝ) < 2)
  have he (s : ℝ) : -s ^ 2 / (4 * τ) = -(4 * τ)⁻¹ * s ^ 2 := by ring
  simp_rw [Real.rpow_two] at h
  simp_rw [gaussian, he, div_eq_mul_inv, ← mul_assoc]
  exact h.mul_const _

private noncomputable def momentOne (τ : ℝ) : ℝ :=
  ∫ s, |s * gaussian τ s|

private noncomputable def momentTwo (τ : ℝ) : ℝ :=
  ∫ s, s ^ 2 * gaussian τ s

private noncomputable def error (β τ C c b : ℝ) : ℝ :=
  (C * Real.exp (-c * b) * momentOne τ +
    (8 * Real.sqrt β / max b 1) * momentTwo τ) / (2 * τ)

private theorem error_nonneg {β τ C c b : ℝ} (hτ : 0 < τ) (hC : 0 ≤ C) :
    0 ≤ error β τ C c b := by
  have hm₁ : 0 ≤ momentOne τ := integral_nonneg fun _ => abs_nonneg _
  have hm₂ : 0 ≤ momentTwo τ := integral_nonneg fun _ =>
    mul_nonneg (sq_nonneg _) (gaussian_nonneg _ _)
  have hb : 0 < max b 1 := zero_lt_one.trans_le (le_max_right _ _)
  unfold error
  positivity

private theorem error_tendsto (β τ C : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (error β τ C c) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun b => Real.exp (-c * b)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))
  have h₂ : Tendsto (fun b : ℝ => (max b 1)⁻¹) atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
    rw [max_eq_left hb]
  have ht := ((h₁.const_mul C).mul_const (momentOne τ)).add
    ((h₂.const_mul (8 * Real.sqrt β)).mul_const (momentTwo τ))
  change Tendsto (fun b => (C * Real.exp (-c * b) * momentOne τ +
    8 * Real.sqrt β / max b 1 * momentTwo τ) / (2 * τ)) atTop (𝓝 0)
  simpa only [div_eq_mul_inv, mul_zero, zero_mul, add_zero] using ht.mul_const (2 * τ)⁻¹

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private theorem odd_integral_bound {τ a k M : ℝ}
    (hτ : 0 < τ)
    (X Y : ℝ → V)
    (hX : Integrable fun s => ((s * gaussian τ s : ℝ) : ℂ) • X s)
    (hY : Integrable fun s => ((s * gaussian τ s : ℝ) : ℂ) • Y s)
    (hXY : ∀ s, ‖X s - Y s‖ ≤ (a + k * |s|) * M) :
    ‖(∫ s, ((s * gaussian τ s : ℝ) : ℂ) • X s) -
      (∫ s, ((s * gaussian τ s : ℝ) : ℂ) • Y s)‖ ≤
      (a * momentOne τ + k * momentTwo τ) * M := by
  have h₁ : Integrable (fun s => |s * gaussian τ s|) := by
    simpa only [Real.norm_eq_abs] using (gaussian_moment_integrable hτ).norm
  have h₂ := second_moment_integrable hτ
  rw [← integral_sub hX hY]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := ((h₁.const_mul a).add (h₂.const_mul k)).mul_const M
  calc
    _ ≤ ∫ s, (a * |s * gaussian τ s| + k * (s ^ 2 * gaussian τ s)) * M := by
      apply integral_mono_ae (hX.sub hY).norm hi
      filter_upwards [] with s
      change ‖((s * gaussian τ s : ℝ) : ℂ) • X s -
        ((s * gaussian τ s : ℝ) : ℂ) • Y s‖ ≤ _
      rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have he : |s * gaussian τ s| * |s| = s ^ 2 * gaussian τ s := by
        rw [abs_mul, abs_of_nonneg (gaussian_nonneg _ _), ← sq_abs s]
        ring
      calc
        _ ≤ |s * gaussian τ s| * ((a + k * |s|) * M) :=
          mul_le_mul_of_nonneg_left (hXY s) (abs_nonneg _)
        _ = _ := by
          change _ = (a * |s * gaussian τ s| + k * (s ^ 2 * gaussian τ s)) * M
          rw [← he]
          ring
    _ = _ := by
      rw [integral_mul_const, integral_add (h₁.const_mul a) (h₂.const_mul k),
        integral_const_mul, integral_const_mul]
      rfl

private theorem wave_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (W : V →L[ℂ] V) (hW : Isometry W) (v : V) : ‖W v‖ = ‖v‖ := by
  simpa only [map_zero, dist_zero_right] using hW.dist_eq v 0

private theorem wave_difference {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {β b a : ℝ} (hβ : 0 < β) (hb : 1 ≤ b) (ha : 0 ≤ a)
    (W WI : ℝ → V →L[ℂ] V) (hW : ∀ s, Isometry (W s))
    (hWI : ∀ s, Isometry (WI s)) (v : V)
    (hclose : ∀ u, |u| ≤ b / 4 →
      ‖W (u / Real.sqrt β) v - WI (u / Real.sqrt β) v‖ ≤ a * ‖v‖) (s : ℝ) :
    ‖WI s v - W s v‖ ≤ (a + 8 * Real.sqrt β / max b 1 * |s|) * ‖v‖ := by
  have hsqrt := Real.sqrt_pos.mpr hβ
  have hmax : max b 1 = b := max_eq_left hb
  have hb' : 0 < b := zero_lt_one.trans_le hb
  by_cases hs : |s * Real.sqrt β| ≤ b / 4
  · have h := hclose _ hs
    rw [mul_div_cancel_right₀ _ hsqrt.ne'] at h
    rw [norm_sub_rev]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [hmax]
    have : 0 ≤ 8 * Real.sqrt β / b * |s| := by positivity
    linarith
  · have h := norm_sub_le (WI s v) (W s v)
    rw [wave_norm _ (hWI s), wave_norm _ (hW s)] at h
    have hs' : b / 4 < |s| * Real.sqrt β := by
      rw [abs_mul, abs_of_nonneg hsqrt.le] at hs
      exact lt_of_not_ge hs
    have hk : 2 ≤ 8 * Real.sqrt β / b * |s| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hb']
      nlinarith
    rw [hmax]
    exact h.trans (by
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

private theorem wave_heat {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ (WithLp 2 (E × F))) [G.HasOrthogonalProjection]
    (hG : IsClosedGraph G) (τ : ℝ) (hτ : 0 < τ)
    (W : ℝ → WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F))
    (hW : IsWaveGroup G W) (f : E) :
    Integrable (fun s => ((s * gaussian τ s : ℝ) : ℂ) • W s (WithLp.toLp 2 (f, 0))) ∧
    ∃ d : F, WithLp.toLp 2 (graphHeat G τ f, d) ∈ G ∧
      WithLp.toLp 2 ((0 : E), d) =
        (-(Complex.I / (2 * τ : ℝ))) •
          ∫ s, ((s * gaussian τ s : ℝ) : ℂ) • W s (WithLp.toLp 2 (f, 0)) := by
  obtain ⟨P, hP⟩ := SpectrumCalculus.proof E F G hG
  obtain ⟨_, hi, _, d, hd, he⟩ :=
    SpectrumHeatWave.proof E F G P hP W hW.zero hW.add hW.isometry hW.continuous
      hW.deriv τ hτ f
  exact ⟨hi, d, by rwa [graphHeat_eq hP hτ], he⟩

private theorem gradient_difference {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {β τ C c b : ℝ} (hβ : 0 < β) (hτ : 0 < τ) (hC : 0 ≤ C) (hb : 1 ≤ b)
    (G GI : Submodule ℂ (WithLp 2 (E × F)))
    [G.HasOrthogonalProjection] [GI.HasOrthogonalProjection]
    (hG : IsClosedGraph G) (hGI : IsClosedGraph GI)
    (W WI : ℝ → WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F))
    (hW : IsWaveGroup G W) (hWI : IsWaveGroup GI WI) (f : E)
    (hclose : ∀ u, |u| ≤ b / 4 →
      let v := WithLp.toLp 2 (f, (0 : F))
      ‖W (u / Real.sqrt β) v - WI (u / Real.sqrt β) v‖ ≤ C * Real.exp (-c * b) * ‖f‖) :
    ∃ d dI : F, WithLp.toLp 2 (graphHeat G τ f, d) ∈ G ∧
      WithLp.toLp 2 (graphHeat GI τ f, dI) ∈ GI ∧ ‖dI - d‖ ≤ error β τ C c b * ‖f‖ := by
  let v := WithLp.toLp 2 (f, (0 : F))
  have hv : ‖v‖ = ‖f‖ := by simp [v]
  obtain ⟨hi, d, hd, he⟩ := wave_heat G hG τ hτ W hW f
  obtain ⟨hiI, dI, hdI, heI⟩ := wave_heat GI hGI τ hτ WI hWI f
  refine ⟨d, dI, hd, hdI, ?_⟩
  have hw := wave_difference hβ hb
    (show 0 ≤ C * Real.exp (-c * b) by positivity) W WI hW.isometry hWI.isometry v
    (fun u hu => by rw [hv]; exact hclose u hu)
  have hbound := odd_integral_bound hτ (fun s => WI s v) (fun s => W s v) hiI hi hw
  have hnorm : ‖-(Complex.I / (2 * τ : ℝ))‖ = (2 * τ)⁻¹ := by
    rw [norm_neg, Complex.norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 * τ), one_div]
  calc
    ‖dI - d‖ ≤ ‖WithLp.toLp 2 ((0 : E), dI) - WithLp.toLp 2 ((0 : E), d)‖ :=
      by
        simpa only [WithLp.sub_snd, WithLp.toLp_snd] using
          (WithLp.norm_snd_le E
            (WithLp.toLp 2 ((0 : E), dI) - WithLp.toLp 2 ((0 : E), d)))
    _ = (2 * τ)⁻¹ * ‖(∫ s, ((s * gaussian τ s : ℝ) : ℂ) • WI s v) -
        (∫ s, ((s * gaussian τ s : ℝ) : ℂ) • W s v)‖ := by
      rw [heI, he, ← smul_sub, norm_smul, hnorm]
    _ ≤ (2 * τ)⁻¹ *
        ((C * Real.exp (-c * b) * momentOne τ +
          (8 * Real.sqrt β / max b 1) * momentTwo τ) * ‖v‖) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = error β τ C c b * ‖f‖ := by rw [hv, error, div_eq_mul_inv]; ring

local instance {t w n : ℕ} (μ : Measure (Config (Site t w) n)) (S : Set (Site t w)) :
    CompleteSpace (partialGraph μ S) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private theorem exists_wave_group {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ (WithLp 2 (E × F))) (hG : IsClosedGraph G) :
    ∃ W, IsWaveGroup G W := by
  obtain ⟨W, hW₀, hW₁, hW₂, hW₃, hW₄⟩ := SpectrumWaveGroup.proof E F G hG
  exact ⟨W, hW₀, hW₁, hW₂, hW₃, hW₄⟩

private theorem approximation (hPC : PartialGraphClosed.Stmt) (hWave : RangeWave.Stmt) :
    RangeHeatApproximation.Stmt := by
  obtain ⟨C, c, hC, hc, hWave⟩ := hWave
  intro β τ hβ hτ
  refine ⟨error β τ C c, fun _ => error_nonneg hτ hC.le, error_tendsto β τ C hc, ?_⟩
  intro n t w hn ht hw μ _ hμ A I b hb hcollar f hf
  have hn' : 0 < n := by omega
  obtain ⟨huniv, hPC⟩ := hPC n t w hn' β μ hμ
  have hG : IsClosedGraph (gradGraph μ) := huniv ▸ (hPC Set.univ).1
  have hGI : IsClosedGraph (partialGraph μ (I : Set (Site t w))) := (hPC _).1
  obtain ⟨W, hW⟩ := exists_wave_group (gradGraph μ) hG
  obtain ⟨WI, hWI⟩ := exists_wave_group (partialGraph μ (I : Set (Site t w))) hGI
  have hclose (u : ℝ) (hu : |u| ≤ b / 4) :
      let v := WithLp.toLp 2 (f, (0 : FormL2 μ))
      ‖W (u / Real.sqrt β) v - WI (u / Real.sqrt β) v‖ ≤
        C * Real.exp (-c * b) * ‖f‖ := by
    obtain ⟨e, _, he⟩ :=
      hWave n t w hn ht hw β hβ μ hμ A I b hb hcollar W WI hW hWI f hf u hu
    exact le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ Real.sqrt e / Real.sqrt β)) he
  exact gradient_difference hβ hτ hC.le hb (gradGraph μ)
    (partialGraph μ (I : Set (Site t w))) hG hGI W WI hW hWI f hclose

end SigmaModel.ConditionalHeat

namespace SigmaModel

/-- A uniform heat-gradient approximation on a finite region. -/
theorem RangeHeatApproximation.proof_of
    (hPC : FormCalc.PartialGraphClosed.Stmt) (hWave : RangeWave.Stmt) :
    RangeHeatApproximation.Stmt := ConditionalHeat.approximation hPC hWave

end SigmaModel
