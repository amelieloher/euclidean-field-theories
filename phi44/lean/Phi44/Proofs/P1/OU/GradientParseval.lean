module

public import Phi44.Defs.S1314.Symbol
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Phi44.Proofs.P1.OU.CorrectorBilinear
import Phi44.Proofs.P1.OU.GradientSectors

/-!
# Parseval for phased corrector sums

The finite sums of phased translates in line 4971 are orthogonal in the
field norm. Their squared norm is the sum of the individual single-site
squared norms with the torus cardinality factor.
-/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L] {μ : Measure (TorusField L)}

omit [NeZero L] in
private theorem ou_phase_pair_integrable {f k : TorusField L → ℂ}
    (hf : MemLp f 2 μ) (hk : MemLp k 2 μ) :
    Integrable (fun φ => conj (f φ) * k φ) μ := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hk.toLp k)).congr ?_
  filter_upwards [hf.coeFn_toLp, hk.coeFn_toLp] with φ hφ hkφ
  rw [hφ, hkφ, RCLike.inner_apply']

private theorem ou_gradient_pair_sum (J : Finset (TorusSite L))
    (V : TorusSite L → TorusField L → TorusSite L → ℂ)
    (hV : ∀ j ∈ J, ∀ x, MemLp (fun φ => V j φ x) 2 μ) :
    l2InnerField μ (fun φ x => ∑ j ∈ J, V j φ x) (fun φ x => ∑ j ∈ J, V j φ x) =
      ∑ j ∈ J, ∑ k ∈ J, l2InnerField μ (V j) (V k) := by
  have hP (x : TorusSite L) (j k : TorusSite L) (hj : j ∈ J) (hk : k ∈ J) :
      Integrable (fun φ => conj (V j φ x) * V k φ x) μ :=
    ou_phase_pair_integrable (hV j hj x) (hV k hk x)
  have he (x : TorusSite L) :
      l2Inner μ (fun φ => ∑ j ∈ J, V j φ x) (fun φ => ∑ j ∈ J, V j φ x) =
        ∑ j ∈ J, ∑ k ∈ J, l2Inner μ (fun φ => V j φ x) (fun φ => V k φ x) := by
    unfold l2Inner
    simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [integral_finsetSum J (fun j hj => integrable_finsetSum J (fun k hk => hP x j k hj hk))]
    exact Finset.sum_congr rfl fun j hj => integral_finsetSum J (fun k hk => hP x j k hj hk)
  rw [ou_l2InnerField_eq_sum (fun x => memLp_finsetSum J (fun j hj => hV j hj x))
    (fun x => memLp_finsetSum J (fun j hj => hV j hj x))]
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k hk => (ou_l2InnerField_eq_sum (hV j hj) (hV k hk)).symm

/-- Parseval for a sum of distinct phased translates of single-site
functions. The coefficients can already be included in the functions. -/
public theorem ou_phased_gradient_parseval
    (hShift : ∀ x : TorusSite L, MeasurePreserving (fun (φ : TorusField L) y => φ (y + x)) μ μ)
    (J : Finset (TorusSite L)) (U : TorusSite L → TorusField L → ℂ)
    (hU : ∀ j ∈ J, MemLp (U j) 2 μ)
    (V : TorusSite L → TorusField L → TorusSite L → ℂ)
    (hV : ∀ j ∈ J, ∀ x, ∀ᵐ φ ∂μ,
      V j φ x = Complex.exp (wavePhase j x * Complex.I) * torusShift L x (U j) φ) :
    (∫ φ, ∑ x, ‖∑ j ∈ J, V j φ x‖ ^ 2 ∂μ) =
      (Fintype.card (TorusSite L) : ℝ) * ∑ j ∈ J, lpNorm (U j) 2 μ ^ 2 := by
  classical
  have hVL (j : TorusSite L) (hj : j ∈ J) (x : TorusSite L) :
      MemLp (fun φ => V j φ x) 2 μ := by
    have he : (fun φ => V j φ x) =ᵐ[μ] fun φ =>
        Complex.exp (wavePhase j x * Complex.I) * torusShift L x (U j) φ := hV j hj x
    exact (((hU j hj).comp_measurePreserving (hShift x)).const_mul _).ae_eq he.symm
  have hOrth (j : TorusSite L) (hj : j ∈ J) :
      (∑ k ∈ J, l2InnerField μ (V j) (V k)) = l2InnerField μ (V j) (V j) := by
    refine Finset.sum_eq_single_of_mem j hj fun k hk hkj => ?_
    exact ou_gradient_sector_orthogonal hShift hkj.symm (hU j hj) (hU k hk) (hV j hj) (hV k hk)
  have hNorm (j : TorusSite L) (hj : j ∈ J) (x : TorusSite L) :
      lpNorm (fun φ => V j φ x) 2 μ = lpNorm (U j) 2 μ := by
    let S := fun (φ : TorusField L) y => φ (y + x)
    have hS : MeasurePreserving S μ μ := hShift x
    have hm := (hU j hj).comp_measurePreserving hS
    have he : eLpNorm (fun φ => V j φ x) 2 μ = eLpNorm (U j ∘ S) 2 μ := by
      refine eLpNorm_congr_norm_ae (hVL j hj x).aestronglyMeasurable hm.aestronglyMeasurable ?_
      filter_upwards [hV j hj x] with φ hφ
      rw [hφ, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rfl
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, he,
      eLpNorm_comp_measurePreserving (hU j hj).aestronglyMeasurable hS]
  have hRe :
      (l2InnerField μ (fun φ x => ∑ j ∈ J, V j φ x) (fun φ x => ∑ j ∈ J, V j φ x)).re =
        ∫ φ, ∑ x, ‖∑ j ∈ J, V j φ x‖ ^ 2 ∂μ := by
    unfold l2InnerField
    simp_rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum]
    rw [integral_complex_ofReal, Complex.ofReal_re]
  rw [← hRe, ou_gradient_pair_sum J V hVL, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hOrth j hj, ou_l2InnerField_eq_sum (hVL j hj) (hVL j hj), Complex.re_sum]
  calc
    _ = ∑ _x : TorusSite L, lpNorm (U j) 2 μ ^ 2 := by
      apply Finset.sum_congr rfl
      intro x _
      let h := hVL j hj x
      rw [ou_l2Inner_eq_inner h h]
      change RCLike.re ⟪h.toLp _, h.toLp _⟫_ℂ = _
      rw [← norm_sq_eq_re_inner, Lp.norm_toLp, toReal_eLpNorm, hNorm j hj x]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

end Phi44.Proofs
