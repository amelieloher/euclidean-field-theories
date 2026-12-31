module

public import SigmaModel.Proofs.Euclid.Core.Cutoff
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Weak derivatives after localization (P2:L2491–2493)

Multiplying a test by the reciprocal Gibbs factor converts the weighted integration
by parts to the Lebesgue distributional identity. The compactly supported cutoff
contributes the usual product-rule term.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace SigmaModel.EuclidCore

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The cutoff and its directional derivative have compact support after multiplication
by any scalar function. -/
theorem cutoff_mul_compact (f : E → ℝ) (n : ℕ) :
    HasCompactSupport (fun z => cutoff n z * f z) :=
  (cutoff_compact n).mul_right

theorem cutoff_deriv_mul_compact (f : E → ℝ) (n : ℕ) (v : E) :
    HasCompactSupport (fun z => fderiv ℝ (cutoff n) z v * f z) :=
  ((cutoff_compact n).fderiv_apply ℝ v).mul_right

variable [MeasureSpace E] [BorelSpace E]

/-- The distributional product rule for a weak directional derivative in a smooth
positive exponential density. -/
theorem cutoff_weak_direction {H : E → ℝ} (hH : ContDiff ℝ (↑(⊤ : ℕ∞)) H)
    {C : ℝ} (hC : 0 < C) {f g : E → ℝ}
    (v : E) (n : ℕ)
    (hw : ∀ φ : E → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      let μ := (volume : Measure E).withDensity
        (fun z => ENNReal.ofReal (C * Real.exp (-H z)))
      (∫ z, g z * φ z ∂μ) =
        ∫ z, f z * (fderiv ℝ H z v * φ z - fderiv ℝ φ z v) ∂μ)
    (hf : LocallyIntegrable (fun z => cutoff n z * f z) volume)
    (hg : LocallyIntegrable (fun z => cutoff n z * g z) volume)
    (hd : LocallyIntegrable (fun z => fderiv ℝ (cutoff n) z v * f z) volume)
    (ψ : E → ℝ) (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hψc : HasCompactSupport ψ) :
    (∫ z, (cutoff n z * g z + fderiv ℝ (cutoff n) z v * f z) * ψ z) =
      -(∫ z, (cutoff n z * f z) * fderiv ℝ ψ z v) := by
  let χ := cutoff (E := E) n
  let φ := fun z => χ z * ψ z * Real.exp (H z)
  have hχ := cutoff_smooth (E := E) n
  have hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ := (hχ.mul hψ).mul hH.exp
  have hφc : HasCompactSupport φ := (cutoff_compact n).mul_right.mul_right
  let ρ := fun z => C * Real.exp (-H z)
  have hρ : Continuous ρ := continuous_const.mul hH.continuous.neg.rexp
  have hρpos (z : E) : 0 ≤ ρ z := mul_nonneg hC.le (Real.exp_pos _).le
  have hρfin : ∀ᵐ z ∂(volume : Measure E), ENNReal.ofReal (ρ z) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hpartial (z : E) :
      fderiv ℝ φ z v =
        (fderiv ℝ χ z v * ψ z + χ z * fderiv ℝ ψ z v) * Real.exp (H z) +
          χ z * ψ z * (Real.exp (H z) * fderiv ℝ H z v) := by
    have hχz := (hχ.differentiable (by simp) z).hasFDerivAt
    have hψz := (hψ.differentiable (by simp) z).hasFDerivAt
    have hHz := (hH.differentiable (by simp) z).hasFDerivAt
    have hh := (hχz.mul hψz).mul hHz.exp
    change fderiv ℝ (cutoff n * ψ * (fun z => Real.exp (H z))) z v = _
    rw [hh.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Pi.mul_apply, χ]
    ring
  have hl (z : E) : (ENNReal.ofReal (ρ z)).toReal • (g z * φ z) =
      C * ((χ z * g z) * ψ z) := by
    rw [ENNReal.toReal_ofReal (hρpos z), smul_eq_mul]
    dsimp [ρ, φ]
    have he : Real.exp (-H z) * Real.exp (H z) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      _ = C * (Real.exp (-H z) * Real.exp (H z)) * (χ z * g z * ψ z) := by ring
      _ = _ := by rw [he, mul_one]
  have hr (z : E) : (ENNReal.ofReal (ρ z)).toReal •
      (f z * (fderiv ℝ H z v * φ z - fderiv ℝ φ z v)) =
      -C * ((χ z * f z) * fderiv ℝ ψ z v + (fderiv ℝ χ z v * f z) * ψ z) := by
    rw [ENNReal.toReal_ofReal (hρpos z), smul_eq_mul, hpartial]
    dsimp [ρ, φ]
    have he : Real.exp (-H z) * Real.exp (H z) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      _ = -C * (Real.exp (-H z) * Real.exp (H z)) *
          (χ z * f z * fderiv ℝ ψ z v + fderiv ℝ χ z v * f z * ψ z) := by ring
      _ = _ := by rw [he, mul_one]
  have h := hw φ hφ hφc
  change (∫ z, g z * φ z ∂(volume : Measure E).withDensity
    (fun z => ENNReal.ofReal (ρ z))) =
    ∫ z, f z * (fderiv ℝ H z v * φ z - fderiv ℝ φ z v) ∂
      (volume : Measure E).withDensity (fun z => ENNReal.ofReal (ρ z)) at h
  rw [integral_withDensity_eq_integral_toReal_smul hρ.measurable.ennreal_ofReal hρfin,
    integral_withDensity_eq_integral_toReal_smul hρ.measurable.ennreal_ofReal hρfin] at h
  simp_rw [hl, hr] at h
  rw [integral_const_mul, integral_const_mul, neg_mul] at h
  have hcancel : (∫ z, χ z * g z * ψ z) =
      -(∫ z, χ z * f z * fderiv ℝ ψ z v + fderiv ℝ χ z v * f z * ψ z) :=
    mul_left_cancel₀ hC.ne' (by rw [mul_neg]; exact h)
  have hi₁ : Integrable (fun z => (χ z * f z) * fderiv ℝ ψ z v) volume :=
    hf.integrable_smul_right_of_hasCompactSupport
      ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const) (hψc.fderiv_apply ℝ v)
  have hi₂ : Integrable (fun z => (fderiv ℝ χ z v * f z) * ψ z) volume :=
    hd.integrable_smul_right_of_hasCompactSupport hψ.continuous hψc
  have hi₃ : Integrable (fun z => (χ z * g z) * ψ z) volume :=
    hg.integrable_smul_right_of_hasCompactSupport hψ.continuous hψc
  rw [integral_add hi₁ hi₂] at hcancel
  change (∫ z, (χ z * g z + fderiv ℝ χ z v * f z) * ψ z) =
    -(∫ z, χ z * f z * fderiv ℝ ψ z v)
  simp_rw [add_mul]
  rw [integral_add hi₃ hi₂]
  linarith only [hcancel]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The real L² triangle bound along an intermediate function. -/
theorem realLp_sub_triangle {f g h : E → ℝ} {μ : Measure E}
    (hf : MemLp (f - g) 2 μ) (hh : MemLp (h - g) 2 μ) :
    (eLpNorm (f - h) 2 μ).toReal ≤
      (eLpNorm (f - g) 2 μ).toReal + (eLpNorm (h - g) 2 μ).toReal := by
  have he : f - h = (f - g) + -(h - g) := by abel
  rw [he]
  exact (realLp_add_le hf hh.neg).trans_eq (by rw [eLpNorm_neg])

variable [(volume : Measure E).IsAddHaarMeasure]

/-- Scalar weighted Sobolev approximation in any finite family of directions. -/
theorem weighted_scalar_core {J : Type*} [Finite J]
    {H : E → ℝ} (hH : ContDiff ℝ (↑(⊤ : ℕ∞)) H) {C : ℝ} (hC : 0 < C)
    (f : E → ℝ) (g : J → E → ℝ) (v : J → E)
    (hf : MemLp f 2 ((volume : Measure E).withDensity
      (fun z => ENNReal.ofReal (C * Real.exp (-H z)))))
    (hg : ∀ i, MemLp (g i) 2 ((volume : Measure E).withDensity
      (fun z => ENNReal.ofReal (C * Real.exp (-H z)))))
    (hw : ∀ i (φ : E → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      let μ := (volume : Measure E).withDensity
        (fun z => ENNReal.ofReal (C * Real.exp (-H z)))
      (∫ z, g i z * φ z ∂μ) =
        ∫ z, f z * (fderiv ℝ H z (v i) * φ z - fderiv ℝ φ z (v i)) ∂μ)
    {ε : ℝ} (hε : 0 < ε) :
    let μ := (volume : Measure E).withDensity (fun z => ENNReal.ofReal (C * Real.exp (-H z)))
    ∃ F : E → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) F ∧ HasCompactSupport F ∧
      (eLpNorm (f - F) 2 μ).toReal < ε ∧
      ∀ i, (eLpNorm (fun z => g i z - fderiv ℝ F z (v i)) 2 μ).toReal < ε := by
  let ρ := fun z => C * Real.exp (-H z)
  let μ := (volume : Measure E).withDensity (fun z => ENNReal.ofReal (ρ z))
  have hρ : Continuous ρ := continuous_const.mul hH.continuous.neg.rexp
  have hp z : 0 < ρ z := mul_pos hC (Real.exp_pos _)
  let A := fun n z => cutoff n z * f z
  let B := fun n i z => cutoff n z * g i z + fderiv ℝ (cutoff n) z (v i) * f z
  have ha (n : ℕ) : MemLp (A n) 2 μ := cutoff_mul_memLp hf n
  have hb (n : ℕ) (i : J) : MemLp (B n i) 2 μ :=
    (cutoff_mul_memLp (hg i) n).add (cutoff_deriv_mul_memLp hf n (v i))
  have hfa : ∀ᶠ n in atTop, (eLpNorm (f - A n) 2 μ).toReal < ε / 2 :=
    (cutoff_mul_limit hf).eventually (gt_mem_nhds (by positivity))
  have hgb : ∀ᶠ n in atTop, ∀ i, (eLpNorm (g i - B n i) 2 μ).toReal < ε / 2 :=
    eventually_all.mpr fun i =>
      (cutoff_jet_limit hf (hg i) (v i)).eventually (gt_mem_nhds (by positivity))
  obtain ⟨n, hnA, hnB⟩ := (hfa.and hgb).exists
  have hac : HasCompactSupport (A n) := cutoff_mul_compact f n
  have hbc (i : J) : HasCompactSupport (B n i) :=
    (cutoff_mul_compact (g i) n).add (cutoff_deriv_mul_compact f n (v i))
  have hAv := memLp_compact_of_density hρ hp (ha n) hac
  have hBv i := memLp_compact_of_density hρ hp (hb n i) (hbc i)
  have hgv i := memLp_compact_of_density hρ hp (cutoff_mul_memLp (hg i) n)
    (cutoff_mul_compact (g i) n)
  have hdv i := memLp_compact_of_density hρ hp (cutoff_deriv_mul_memLp hf n (v i))
    (cutoff_deriv_mul_compact f n (v i))
  have hderiv (m : ℕ) (i : J) (z : E) :
      fderiv ℝ (mollify m (A n)) z (v i) = mollify m (B n i) z :=
    mollify_direction m (hAv.locallyIntegrable (by norm_num)) (v i)
      (cutoff_weak_direction hH hC (v i) n (hw i)
        (hAv.locallyIntegrable (by norm_num)) ((hgv i).locallyIntegrable (by norm_num))
        ((hdv i).locallyIntegrable (by norm_num))) z
  have hMA := weighted_mollify_limit hρ (fun z => (hp z).le) hAv hac
  have hMB i := weighted_mollify_limit hρ (fun z => (hp z).le) (hBv i) (hbc i)
  have hMA' : ∀ᶠ m in atTop, (eLpNorm (mollify m (A n) - A n) 2 μ).toReal < ε / 2 :=
    hMA.2.eventually (gt_mem_nhds (by positivity))
  have hMB' : ∀ᶠ m in atTop, ∀ i,
      (eLpNorm (mollify m (B n i) - B n i) 2 μ).toReal < ε / 2 :=
    eventually_all.mpr fun i => (hMB i).2.eventually (gt_mem_nhds (by positivity))
  obtain ⟨m, hmA, hmB⟩ := (hMA'.and hMB').exists
  refine ⟨mollify m (A n), mollify_smooth m (hAv.locallyIntegrable (by norm_num)),
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : E) 1).add hac.isCompact) (mollify_support m), ?_, ?_⟩
  · have hh := realLp_sub_triangle (hf.sub (ha n)) (hMA.1 m)
    exact hh.trans_lt (by linarith only [hnA, hmA])
  · intro i
    simp_rw [hderiv m i]
    have hh := realLp_sub_triangle ((hg i).sub (hb n i)) ((hMB i).1 m)
    exact hh.trans_lt (by linarith only [hnB i, hmB i])

end

end SigmaModel.EuclidCore

