module

public import SigmaModel.Proofs.Spin.Contraction.HarmonicReadout
public import SigmaModel.Proofs.Model.Norm.HarmonicNorm
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-!
# Leading harmonic derivatives
L3479–L3482 and L3496–L3498. A curve with unit-pole value and radial
acceleration has the same first two harmonic derivatives as its tangent
line, since the normalized harmonic is homogeneous of degree zero.
-/

public section

namespace SigmaModel.SpinSource

open SpinContraction Filter Set
open scoped Topology

theorem harmonic_smooth_at_pole {n l : ℕ} (hn : 2 ≤ n) (hl : 1 ≤ l)
    (e : Sph n) : ContDiffAt ℝ 2 (harmonic l) (e : Amb n) := by
  let P := (symTraceless n l).starProjection
  have hP : ContDiff ℝ 2 (fun v : Amb n => P (tensorPow l v)) :=
    P.contDiff.comp ((show ContDiff ℝ ⊤ (tensorPow l : Amb n → Tensor n l) from
      Bg.Harmonics.spinPower_smooth).of_le le_top)
  have hne : P (tensorPow l (e : Amb n)) ≠ 0 :=
    norm_pos_iff.mp (HarmonicNorm.proof n l hn hl e).1
  exact ((hP.contDiffAt.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hP.contDiffAt

/-- Positive radial rescaling has zero derivative on the normalized harmonic. -/
theorem harmonic_radial_derivative {n l : ℕ} (hn : 2 ≤ n) (hl : 1 ≤ l)
    (e : Sph n) :
    fderiv ℝ (harmonic l) (e : Amb n) (e : Amb n) = 0 := by
  have hh := (harmonic_smooth_at_pole (l := l) hn hl e).differentiableAt (by norm_num)
  have hline : HasDerivAt (fun t : ℝ => t • (e : Amb n)) (e : Amb n) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const (e : Amb n)
  have hh' : HasFDerivAt (harmonic l) (fderiv ℝ (harmonic l) (e : Amb n))
      ((1 : ℝ) • (e : Amb n)) := by simpa only [one_smul] using hh.hasFDerivAt
  have hd := hh'.comp_hasDerivAt 1 hline
  have hconst : (fun t : ℝ => harmonic l (t • (e : Amb n))) =ᶠ[𝓝 1]
      fun _ => harmonic l (e : Amb n) := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    have ht' : 0 < t := ht
    change harmonic l (t • (e : Amb n)) = harmonic l (e : Amb n)
    exact harmonic_pos_smul (n := n) l (s := t) ht' (e : Amb n)
  have hd' : HasDerivAt (fun t : ℝ => harmonic l (t • (e : Amb n)))
      (fderiv ℝ (harmonic l) (e : Amb n) (e : Amb n)) 1 := hd
  rw [← hd'.deriv, hconst.deriv_eq, deriv_const]

/-- Linear and quadratic harmonic Taylor coefficients for a curve with radial acceleration. -/
theorem harmonic_radial_acceleration {n l : ℕ} (hn : 2 ≤ n) (hl : 1 ≤ l)
    (e : Sph n) (q : ℝ → Amb n) (hq : ContDiffAt ℝ 2 q 0) (h0 : q 0 = e)
    (u : Amb n) (h1 : deriv q 0 = u) (s : ℝ) (h2 : iteratedDeriv 2 q 0 = s • (e : Amb n)) :
    deriv (harmonic l ∘ q) 0 = fderiv ℝ (harmonic l) (e : Amb n) u ∧
    iteratedDeriv 2 (harmonic l ∘ q) 0 =
      iteratedFDeriv ℝ 2 (harmonic l) (e : Amb n) (fun _ => u) := by
  have hh := harmonic_smooth_at_pole (l := l) hn hl e
  have hh' : ContDiffAt ℝ 2 (harmonic l) (q 0) := by simpa only [h0] using hh
  constructor
  · have hd := ((hh'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0
      (hq.differentiableAt (by norm_num)).hasDerivAt).deriv
    simpa only [h0, h1] using hd
  · rw [iteratedDeriv_vcomp_two hh' hq, h0, h1, h2, map_smul,
      harmonic_radial_derivative hn hl e, smul_zero, add_zero]

end SigmaModel.SpinSource
