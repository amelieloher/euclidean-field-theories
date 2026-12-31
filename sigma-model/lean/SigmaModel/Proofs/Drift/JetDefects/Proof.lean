module

public import SigmaModel.Proofs.Drift.JetDefects.ActionComparison
import SigmaModel.Proofs.Drift.FiniteSide.Scales

/-!
# DriftFiniteJetDefects, l.drift.finite, L2238–2244, L2264–2271 and L2424–2440

The five nonconstant jet defects give two pinned polynomials. Their
coefficient bounds preserve the exponential decay after absorbing the
finite count of ordered slots.
-/

public section

open scoped Matrix

namespace SigmaModel

open DriftJetDefects

theorem DriftFiniteJetDefects.proof : DriftFiniteJetDefects.Stmt := by
  intro d hd φ hφ F
  refine ⟨1, by norm_num, fun h hh _ => ⟨8, le_rfl, ?_⟩⟩
  intro L _ hL _ E c hE hc
  let C := 5 * (d : ℝ) ^ 6 * E * ((12 : ℕ).factorial / (c / 2) ^ 12)
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨C, c / 2, by positivity, half_pos hc, ?_⟩
  intro κ T T' M α ζ hκ hK hT hT' hJet hMatch s _ hs
  let D : Comparison d L s :=
    { φ := φ, T := T, h := h, hh := hh, hT := hT, hφ := hφ, hL := hL,
      F := F, κ := κ, hκ := hκ, hK := hK, hd := by omega, hs := hs,
      T' := T', hT' := hT', M := M, α := α, ζ := ζ, E := E, c := c,
      hE := hE, hc := hc, hMatch := hMatch, hJet := hJet }
  refine ⟨D.leading_quadratic, D.R, D.S, D.degree_bounds.1, D.degree_bounds.2, D.coeffs, ?_⟩
  refine D.norm_bound.trans ?_
  have he := DriftFiniteSide.absorb_side_power hc (Nat.cast_nonneg s) 12
  change 5 * (d : ℝ) ^ 6 * (s : ℝ) ^ 12 * (E * Real.exp (-c * s)) ≤
    C * Real.exp (-(c / 2) * s)
  calc
    _ = (5 * (d : ℝ) ^ 6 * E) * ((s : ℝ) ^ 12 * Real.exp (-c * s)) := by ring
    _ ≤ (5 * (d : ℝ) ^ 6 * E) *
        ((12 : ℕ).factorial / (c / 2) ^ 12 * Real.exp (-(c / 2) * s)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by unfold C; ring

end SigmaModel
