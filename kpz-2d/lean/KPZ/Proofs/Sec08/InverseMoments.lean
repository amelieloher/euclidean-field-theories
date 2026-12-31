module

public import KPZ.Statements.Sec08.Moments
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec08.InverseMoments.Abstract
import KPZ.Proofs.Sec08.InverseMoments.Mass

/-!
# Lemma 8.4, inverse moments

Step 1 of the proof of Lemma 8.4.

`moments_partInverse_of` proves `Moments.partInverse.Stmt` from `ConcavityTails.partMax.Stmt`
(first part of Lemma 8.2, for `n = 1` and `α = 0`). The mass `M` of the path law `μ` is
measurable with mean one and positive (`Mass.lean`); Lemma 8.2 gives a concave `g` with
`P[log M ≤ z] = Φ(g z)`, and `Abstract.lean` (Paley–Zygmund, Gaussian tails, convexity of the
quantile function) concludes. If the active duration is zero, `M = 1` almost surely.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

theorem moments_partInverse_of (h : ConcavityTails.partMax.Stmt) : Moments.partInverse.Stmt := by
  intro p hp
  obtain ⟨Cp, hC1, hC⟩ := InverseMoments.inverse_moment_abstract hp
  have hCpos : 0 < Cp := by linarith
  refine ⟨Cp, hCpos, ?_⟩
  intro η d v l hd hv hdl Ω _ P _ ξ hξ I s t hst hI μ hμ
  have := hμ
  by_cases hvol : volume (I ∩ Set.Icc s t) = 0
  · have h1 := InverseMoments.lawMass_ae_one (η := η) hd hv.le hdl hξ hI s t hvol μ
    have e1 : ∫⁻ ω, lawMass η d v ξ I s t μ ω ^ (-p) ∂P = 1 := by
      rw [lintegral_congr_ae (g := fun _ => 1)]
      · simp
      · filter_upwards [h1] with ω hω using by rw [hω, ENNReal.one_rpow]
    have e2 : ∫⁻ ω, lawMass η d v ξ I s t μ ω ^ (2 : ℝ) ∂P = 1 := by
      rw [lintegral_congr_ae (g := fun _ => 1)]
      · simp
      · filter_upwards [h1] with ω hω using by rw [hω, ENNReal.one_rpow]
    rw [e1, e2, ENNReal.one_rpow, mul_one]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hC1
  · have hvol' : 0 < volume (I ∩ Set.Icc s t) := pos_iff_ne_zero.2 hvol
    have hmax := h η d v l hd hv hdl Ω P ξ hξ 1 one_pos (fun _ => 0) (fun _ => I)
      (fun _ => s) (fun _ => t) (fun _ => μ) (fun _ => hst) (fun _ => hI) (fun _ => hvol')
      (fun _ => hμ)
    obtain ⟨-, -, g, hg, hcdf⟩ := hmax
    refine hC Ω P _ (InverseMoments.measurable_lawMass (η := η) hd hv.le hdl hξ hI s t μ)
      (InverseMoments.lintegral_lawMass (η := η) hd hv.le hdl hξ hI s t μ)
      (InverseMoments.lawMass_pos (η := η) hd hv.le hdl hξ hI s t μ) g hg ?_
    intro z
    simpa using hcdf z

end KPZ
