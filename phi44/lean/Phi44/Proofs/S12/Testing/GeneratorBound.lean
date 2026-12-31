module

public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S12.Testing.Calculus
import Phi44.Proofs.S12.Testing.Energy
import Phi44.Proofs.S12.OneForm.Smooth
import Phi44.Proofs.S8b.Exports.ProjectionBounds
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! The full generator estimate of Lemma 12.8, paper lines 4339–4345. -/

open MeasureTheory
open scoped ENNReal ComplexConjugate ContDiff InnerProductSpace

namespace Phi44.Proofs.S12Testing

section CompactTests

open OneForm

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem partial_ofReal {p : (X → ℝ) → ℝ} (hp : Differentiable ℝ p) (i : X) (z : X → ℝ) :
    partialAt (fun y => (p y : ℂ)) i z = ((partialAt p i z : ℝ) : ℂ) :=
  congrArg (fun D : (X → ℝ) →L[ℝ] ℂ => D (Pi.single i 1))
    (Complex.ofRealCLM.hasFDerivAt.comp z (hp z).hasFDerivAt).fderiv

private theorem smoothWeakGrad {μ : Measure (X → ℝ)} [IsFiniteMeasure μ]
    {a : (X → ℝ) → ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    IsWeakGrad μ a (classicalGrad a) := by
  refine ⟨ha.continuous.memLp_of_hasCompactSupport hc,
    fun i => (smoothPartial ha i).continuous.memLp_of_hasCompactSupport (compactPartial hc i), ?_⟩
  intro ψ hψ hψc i
  have hcψ : HasCompactSupport (fun z => (ψ z : ℂ)) := hψc.comp_left Complex.ofReal_zero
  have hsψ : ContDiff ℝ ∞ (fun z => (ψ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hψ
  have hdψ := (smoothPartial hsψ i).continuous
  have h1 := (ha.continuous.mul hdψ).integrable_of_hasCompactSupport (μ := volume) hc.mul_right
  have h2 := ((smoothPartial ha i).continuous.mul hsψ.continuous).integrable_of_hasCompactSupport
    (μ := volume) hcψ.mul_left
  have h3 := (ha.continuous.mul hsψ.continuous).integrable_of_hasCompactSupport (μ := volume) hc.mul_right
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h2 h1 h3
    (fun z _ => ha.differentiable (by simp) z) (fun z _ => hsψ.differentiable (by simp) z)
    (v := Pi.single i 1)
  change (∫ z, a z * partialAt (fun y => (ψ y : ℂ)) i z) =
    -(∫ z, partialAt a i z * (ψ z : ℂ)) at he
  change Integrable (fun z => a z * partialAt (fun y => (ψ y : ℂ)) i z) volume at h1
  simp_rw [partial_ofReal (hψ.differentiable (by simp)) i] at h1 he
  exact ⟨h1, h2, he⟩

end CompactTests

variable {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}

private theorem generator_unique [IsFiniteMeasure μ] {f h h' : TorusField N → ℂ}
    {v : TorusField N → TorusSite N → ℂ}
    (hh : IsWeakGenerator μ f v h) (hh' : IsWeakGenerator μ f v h') :
    h =ᵐ[μ] h' := by
  apply ae_eq_of_integral_contDiff_smul_eq
    (hh.2.1.integrable (by norm_num)).locallyIntegrable
    (hh'.2.1.integrable (by norm_num)).locallyIntegrable
  intro ψ hs hc
  let Ψ (φ : TorusField N) := (ψ φ : ℂ)
  have hg := smoothWeakGrad (μ := μ) (Complex.ofRealCLM.contDiff.comp hs) (hc.comp_left Complex.ofReal_zero)
  have he := neg_injective ((hh.2.2 Ψ (classicalGrad Ψ) hg).symm.trans (hh'.2.2 Ψ (classicalGrad Ψ) hg))
  simpa only [l2Inner, Ψ, Complex.real_smul, Complex.conj_ofReal] using he

/-- The uniform estimate needs only the wave force orthogonal to the wave. -/
public theorem tested_generator_bound [IsFiniteMeasure μ] {k : TorusSite N}
    {z f h LY : TorusField N → ℂ} {v u : TorusField N → TorusSite N → ℂ}
    {α σ g P D : ℝ} (hα : 1 / 2 ≤ α) (hσ : 0 < σ) (_hg : 0 ≤ g) (hgσ : g ≤ σ)
    (hP : 0 ≤ P) (_hD : 0 ≤ D)
    (hW : IsWeakGenerator μ (wave k) u LY)
    (hpos : 0 < (sqNorm μ (wave k)).toReal)
    (hInv : (Real.sqrt (sqNorm μ (wave k)).toReal)⁻¹ ≤ D)
    (hForce : Real.sqrt (sqNorm μ (perpPart μ (wave k) LY)).toReal ≤ P * g)
    (hz : z ∈ sectorPerp μ k) (hz1 : sqNorm μ z ≤ 1)
    (hf : IsFormResolvent μ (sectorPerp μ k) (α * σ) z f v)
    (hex : ∃ c : ℂ, IsWeakGenerator μ f v (((α * σ : ℝ) : ℂ) • f - (z - c • wave k)))
    (hh : IsWeakGenerator μ f v h) :
    σ * Real.sqrt (sqNorm μ f).toReal + Real.sqrt σ * Real.sqrt (sqNormField μ v).toReal +
      Real.sqrt (sqNorm μ h).toReal ≤ 4 + Real.sqrt 2 + 2 * P * D := by
  let Y := wave k
  let s := α * σ
  obtain ⟨c, hc⟩ := hex
  let H := (s : ℂ) • f - (z - c • Y)
  let F := perpPart μ Y LY
  have hF : MemLp F 2 μ := exports_memLp_perpPart hW.1.1 hW.2.1
  have hY := hW.1.1
  have hfL := hf.2.2.1.1
  have hs : 0 < s := mul_pos (by linarith) hσ
  obtain ⟨hen, hven⟩ := form_energy hs hz1 hf
  have hhH := generator_unique hh hc
  have hnormH : sqNorm μ h = sqNorm μ H := by
    exact lintegral_congr_ae (hhH.mono fun φ h =>
      congrArg (fun w : ℂ => ‖w‖ₑ ^ 2) h)
  have hpair := hc.2.2 Y u hW.1
  have hfY : l2Inner μ Y f = 0 := hf.2.1.2.2.2
  have hzY : l2Inner μ Y z = 0 := hz.2.2.2
  change l2InnerField μ u v = -l2Inner μ Y ((s : ℂ) • f - (z - c • Y)) at hpair
  rw [scalar_sub hY (hfL.const_smul (s : ℂ)) (hf.1.sub (hY.const_smul c)), scalar_scale,
    scalar_sub hY hf.1 (hY.const_smul c), scalar_scale, hfY, hzY, scalar_self hY] at hpair
  have hpair' : c * ((sqNorm μ Y).toReal : ℂ) = l2Inner μ LY f := by
    have hh' := congrArg (conj : ℂ → ℂ) (hW.2.2 f v hf.2.2.1)
    rw [← field_symm u v, map_neg, ← scalar_symm LY f, hpair] at hh'
    simpa only [mul_zero, zero_sub, neg_neg, neg_inj] using hh'
  have hP' : l2Inner μ F f = l2Inner μ LY f := by
    rw [scalar_symm F f, scalar_symm LY f]
    congr 1
    let a := l2Inner μ Y LY / ((sqNorm μ Y).toReal : ℂ)
    change l2Inner μ f (LY - a • Y) = _
    have hfY' : l2Inner μ f Y = 0 := by rw [scalar_symm, hfY, map_zero]
    rw [scalar_sub hfL hW.2.1 (hY.const_smul a), scalar_scale, hfY', mul_zero, sub_zero]
  let r := Real.sqrt (sqNorm μ Y).toReal
  let nf := Real.sqrt (sqNorm μ f).toReal
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hr2 : r ^ 2 = (sqNorm μ Y).toReal := Real.sq_sqrt hpos.le
  have hcauchy : ‖c‖ * r ^ 2 ≤ (P * g) * nf := by
    have ha := norm_inner_le_norm (𝕜 := ℂ) (hF.toLp F) (hfL.toLp f)
    rw [exports_l2Inner_toLp hF hfL, hP', ← hpair', norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hpos.le, ← hr2,
      norm_toLp_eq_sqrt_sqNorm hF, norm_toLp_eq_sqrt_sqNorm hfL] at ha
    exact ha.trans (mul_le_mul_of_nonneg_right hForce (Real.sqrt_nonneg _))
  have hnf : σ * nf ≤ 2 := by
    have hh₁ := mul_le_mul_of_nonneg_right hα (show 0 ≤ σ * nf from mul_nonneg hσ.le (Real.sqrt_nonneg _))
    dsimp only [s, nf] at hen hh₁ ⊢
    rw [← mul_assoc] at hh₁
    linarith only [hh₁, hen]
  have hcY : ‖c‖ * r ≤ 2 * P * D := by
    have hn : g * nf ≤ 2 := (mul_le_mul_of_nonneg_right hgσ (Real.sqrt_nonneg _)).trans hnf
    have hb : (P * g) * nf ≤ 2 * P := by
      rw [mul_assoc, mul_comm 2 P]
      exact mul_le_mul_of_nonneg_left hn hP
    have h' : ‖c‖ * r ≤ (2 * P) * r⁻¹ := by
      apply (le_div_iff₀ hr).mpr
      rw [mul_assoc, ← pow_two]
      exact hcauchy.trans hb
    exact h'.trans (mul_le_mul_of_nonneg_left hInv (by positivity))
  have hzN : Real.sqrt (sqNorm μ z).toReal ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
      (show (sqNorm μ z).toReal ≤ 1 from ENNReal.toReal_one ▸ ENNReal.toReal_mono ENNReal.one_ne_top hz1)
  have hhN : Real.sqrt (sqNorm μ h).toReal ≤ 2 + 2 * P * D := by
    rw [hnormH, ← norm_toLp_eq_sqrt_sqNorm hc.2.1]
    have hZ : MemLp (z - c • Y) 2 μ := hf.1.sub (hY.const_smul c)
    have h₁ := norm_sub_le ((s : ℂ) • hfL.toLp f) (hZ.toLp (z - c • Y))
    have h₂ := norm_sub_le (hf.1.toLp z) (c • hY.toLp Y)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, norm_toLp_eq_sqrt_sqNorm hfL] at h₁
    rw [norm_smul, norm_toLp_eq_sqrt_sqNorm hf.1, norm_toLp_eq_sqrt_sqNorm hY] at h₂
    change ‖hc.2.1.toLp H‖ ≤ _
    change ‖hc.2.1.toLp H‖ ≤ _ at h₁
    change ‖hZ.toLp (z - c • Y)‖ ≤ _ at h₂
    linarith only [h₁, h₂, hcY, hen, hzN]
  have hv : Real.sqrt σ * Real.sqrt (sqNormField μ v).toReal ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_mul hσ.le]
    exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hven hσ.le).trans hnf)
  linarith only [hnf, hv, hhN]

end Phi44.Proofs.S12Testing
