module

public import Phi44.Proofs.S1314.Cubic.GaussianForm
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Resolvents on the orthogonal sector

A weak generator equation for a symmetric observable can be tested
on the orthogonal sector. Projecting the observable adds the expected
multiple of the force of the wave, as in line 4804.
-/

open Matrix MeasureTheory Finset
open scoped Matrix ENNReal ComplexConjugate

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]
variable {μ : Measure (TorusField N)}

omit [NeZero N] in
public theorem cubic_sector_scalar_add {f g h : TorusField N → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    l2Inner μ f (g + h) = l2Inner μ f g + l2Inner μ f h := by
  unfold l2Inner
  simp only [Pi.add_apply, mul_add]
  exact integral_add (hf.star.integrable_mul hg) (hf.star.integrable_mul hh)

omit [NeZero N] in
public theorem cubic_sector_scalar_scale (f g : TorusField N → ℂ) (a : ℂ) :
    l2Inner μ f (a • g) = a * l2Inner μ f g := by
  unfold l2Inner
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (conj (_ : ℂ)) a, integral_const_mul]

omit [NeZero N] in
public theorem cubic_sector_scalar_sub {f g h : TorusField N → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    l2Inner μ f (g - h) = l2Inner μ f g - l2Inner μ f h := by
  unfold l2Inner
  simp only [Pi.sub_apply, mul_sub]
  exact integral_sub (hf.star.integrable_mul hg) (hf.star.integrable_mul hh)

public theorem cubic_sector_field_sub {U V W : TorusField N → TorusSite N → ℂ}
    (hU : ∀ i, MemLp (fun φ => U φ i) 2 μ) (hV : ∀ i, MemLp (fun φ => V φ i) 2 μ)
    (hW : ∀ i, MemLp (fun φ => W φ i) 2 μ) :
    l2InnerField μ U (V - W) = l2InnerField μ U V - l2InnerField μ U W := by
  unfold l2InnerField
  simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]
  exact integral_sub (integrable_finsetSum _ fun i _ => (hU i).star.integrable_mul (hV i))
    (integrable_finsetSum _ fun i _ => (hU i).star.integrable_mul (hW i))

public theorem cubic_sector_field_scale (U V : TorusField N → TorusSite N → ℂ) (a : ℂ) :
    l2InnerField μ U (a • V) = a * l2InnerField μ U V := by
  unfold l2InnerField
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (conj (_ : ℂ)) a, ← mul_sum, integral_const_mul]

public theorem cubic_sector_weakGrad_sub_smul {f g : TorusField N → ℂ} {U V : TorusField N → TorusSite N → ℂ}
    (hf : IsWeakGrad μ f U) (hg : IsWeakGrad μ g V) (a : ℂ) :
    IsWeakGrad μ (f - a • g) (U - a • V) := by
  refine ⟨hf.1.sub (hg.1.const_smul a), fun i => (hf.2.1 i).sub ((hg.2.1 i).const_smul a), ?_⟩
  intro ψ hs hc i
  obtain ⟨hfI, hUI, hfE⟩ := hf.2.2 ψ hs hc i
  obtain ⟨hgI, hVI, hgE⟩ := hg.2.2 ψ hs hc i
  simp only [Pi.sub_apply, Pi.smul_apply, sub_mul, smul_mul_assoc]
  simp only [smul_eq_mul]
  refine ⟨hfI.sub (hgI.const_mul a), hUI.sub (hVI.const_mul a), ?_⟩
  rw [integral_sub hfI (hgI.const_mul a), integral_sub hUI (hVI.const_mul a), integral_const_mul,
    integral_const_mul, hfE, hgE]
  ring

omit [NeZero N] in
public theorem cubic_sector_scalar_symm (f g : TorusField N → ℂ) :
    l2Inner μ f g = conj (l2Inner μ g f) := by
  unfold l2Inner
  rw [← integral_conj]
  apply integral_congr_ae
  refine ae_of_all _ fun φ => ?_
  change conj (f φ) * g φ = conj (conj (g φ) * f φ)
  rw [map_mul, Complex.conj_conj, mul_comm]

omit [NeZero N] in
public theorem cubic_sector_scalar_self {f : TorusField N → ℂ} (hf : MemLp f 2 μ) :
    l2Inner μ f f = ((sqNorm μ f).toReal : ℂ) := by
  have hh (φ : TorusField N) : conj (f φ) * f φ = (‖f φ‖ ^ 2 : ℝ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold l2Inner sqNorm
  simp_rw [hh, integral_complex_ofReal, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun φ => sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).aestronglyMeasurable]

omit [NeZero N] in
public theorem cubic_sector_perp_memLp {F Y : TorusField N → ℂ} (hF : MemLp F 2 μ) (hY : MemLp Y 2 μ) :
    MemLp (perpPart μ Y F) 2 μ := hF.sub (hY.const_mul _)

omit [NeZero N] in
public theorem cubic_sector_scalar_test_perp {f Y v : TorusField N → ℂ} (hf : MemLp f 2 μ)
    (hY : MemLp Y 2 μ) (hv : MemLp v 2 μ) (hp : l2Inner μ Y f = 0) :
    l2Inner μ f (perpPart μ Y v) = l2Inner μ f v := by
  have h : l2Inner μ f Y = 0 := by rw [cubic_sector_scalar_symm f Y, hp, map_zero]
  let a := l2Inner μ Y v / ((sqNorm μ Y).toReal : ℂ)
  change l2Inner μ f (v - a • Y) = _
  rw [cubic_sector_scalar_sub hf hv (hY.const_smul a), cubic_sector_scalar_scale, h, mul_zero, sub_zero]

/-- Passing from the full reference polynomial to its orthogonal
projection adds the wave's force term to the projected datum. -/
public theorem cubic_projected_form_resolvent (k : TorusSite N) {u : ℝ}
    {F J LY Z : TorusField N → ℂ} {G V : TorusField N → TorusSite N → ℂ}
    (hF : IsWeakGenerator μ F G J) (hY : IsWeakGenerator μ (wave k) V LY)
    (hS : InSector μ k F) (hYS : InSector μ k (wave k)) (hYpos : 0 < (sqNorm μ (wave k)).toReal)
    (hz : ∀ φ, Z φ = (u : ℂ) * F φ - J φ) :
    let a := l2Inner μ (wave k) F / ((sqNorm μ (wave k)).toReal : ℂ)
    IsFormResolvent μ (sectorPerp μ k) u
      (perpPart μ (wave k) (Z + a • LY)) (perpPart μ (wave k) F) (G - a • V) := by
  intro a
  let Y := wave k
  have hZm : MemLp Z 2 μ := by
    rw [funext hz]
    exact (hF.1.1.const_mul _).sub hF.2.1
  have hZg : IsFormResolvent μ Set.univ u Z F G := cubic_form_of_weakGenerator hF hz
  have hy : MemLp Y 2 μ := hY.1.1
  have hFm : MemLp F 2 μ := hF.1.1
  have hLY : MemLp LY 2 μ := hY.2.1
  have hFa : MemLp (a • Y) 2 μ := hy.const_smul a
  have hsp : perpPart μ Y F ∈ sectorPerp μ k := by
    refine ⟨hy, cubic_sector_perp_memLp hFm hy, ?_, ?_⟩
    · intro t
      filter_upwards [hS t, hYS t] with φ h₁ h₂
      change F (torusShiftField t φ) - a * Y (torusShiftField t φ) =
        Complex.exp (wavePhase k t * Complex.I) * (F φ - a * Y φ)
      rw [show Y (torusShiftField t φ) = _ from h₂, h₁]
      ring
    · change l2Inner μ Y (F - a • Y) = 0
      rw [cubic_sector_scalar_sub hy hFm hFa, cubic_sector_scalar_scale, cubic_sector_scalar_self hy]
      dsimp [a, Y]
      field_simp [Complex.ofReal_ne_zero.mpr hYpos.ne']
      ring
  refine ⟨cubic_sector_perp_memLp (hZm.add (hLY.const_smul a)) hy, hsp, cubic_sector_weakGrad_sub_smul hF.1 hY.1 a, ?_⟩
  intro f v hf hv
  have h := hZg.2.2.2 f v (Set.mem_univ _) hv
  have hLy := hY.2.2 f v hv
  change l2InnerField μ v (G - a • V) + (u : ℂ) * l2Inner μ f (F - a • Y) =
    l2Inner μ f (perpPart μ Y (Z + a • LY))
  rw [cubic_sector_scalar_test_perp hv.1 hy (hZm.add (hLY.const_smul a)) hf.2.2.2,
    cubic_sector_scalar_add hv.1 hZm (hLY.const_smul a), cubic_sector_scalar_scale,
    cubic_sector_field_sub (W := a • V) hv.2.1 hF.1.2.1 (fun i => (hY.1.2.1 i).const_smul a), cubic_sector_field_scale,
    cubic_sector_scalar_sub hv.1 hFm hFa, cubic_sector_scalar_scale]
  have hfY : l2Inner μ f Y = 0 := by rw [cubic_sector_scalar_symm f Y, hf.2.2.2, map_zero]
  rw [hfY, mul_zero, sub_zero, hLy, ← h]
  ring

end Phi44.Proofs
