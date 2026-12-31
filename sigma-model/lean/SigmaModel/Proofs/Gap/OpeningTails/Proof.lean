module

public import SigmaModel.Statements.Gap.OpeningParts
import SigmaModel.Proofs.Gap.OpeningTails.Trial
import SigmaModel.Proofs.Gap.OpeningTails.Scalar
import Mathlib.Tactic.Positivity

/-!
# `GapOpeningTails`: the geometry of one trial and its two interaction sums, P2:L5922–5945

The rate of the lattice sums is `ρ = min (c/2) (1/2)`. The width `b` of the cut depends on `C`,
`c` and `A₁` only; the factor `C₂` of the length of a trial also on `α` and `M`. A trial from `t`
revealed rows uses the whole length: it ends at `t' = t + C₂ ⌈log r⌉`.
-/

public section

namespace SigmaModel

open Gap GapOpeningTails

theorem GapOpeningTails.proof : GapOpeningTails.Stmt := by
  intro C c A α M A₁ hC hc hA hα hM hA₁
  set ρ : ℝ := min (c / 2) (1 / 2) with hρdef
  have hρ : 0 < ρ := lt_min (by linarith) (by norm_num)
  have hρ1 : ρ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hρc : 2 * ρ ≤ c := by
    have := min_le_left (c / 2) (1 / 2 : ℝ)
    linarith
  have hG : 0 < (1 - Real.exp (-ρ))⁻¹ := by
    have : Real.exp (-ρ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact inv_pos.mpr (by linarith)
  have hΛ : 0 < C * (2 * (4 / ρ) ^ 2) := by positivity
  obtain ⟨b, C₂, r₀, hb, hC₂, hr₀, h⟩ :=
    choose_sizes _ _ ρ A α M A₁ hΛ hG hρ hA hα hM hA₁
  refine ⟨b, C₂, r₀, hb, hC₂, hr₀, ?_⟩
  intro w _ _ r hr D _ hw hl u z g step S Q
  obtain ⟨hbg, hgz, h3g, hbound⟩ := h r hr
  have hW : D.width ≤ D.longest := le_max_left _ _
  have hH : D.height ≤ D.longest := le_max_right _ _
  have hzr : z ≤ r := by simp only [z]; omega
  have h3z : 3 * z ≤ 4 * r := by simp only [z]; omega
  have huz : u ≤ z := by simp only [u, z]; omega
  change g ≤ z - u at hgz
  have hugz : u + g ≤ z := by omega
  refine ⟨hbg, hgz, ?_, fun t ht => ?_⟩
  · simp only [S, openingFront, openingCore, Nat.add_zero]
  have htz : u + t + step ≤ z := by omega
  change 3 * g ≤ step at h3g
  obtain ⟨hgeo, hdis⟩ := boxes_spec D (u := u) (z := z) (g := g) (t := t) (hb.trans hbg)
    (by omega) (by omega) hugz (by omega)
  refine ⟨boxes D u g t, fun _ => false, hgeo, hdis, fun k hk hkb => ?_⟩
  intro T₁
  obtain ⟨N, hN, t', T₂, A₂, B₁, B₂, ht', hmono, hcut, ⟨h1, h2, h3, h4, h5, hI1⟩, hQ, hd, hcov,
    hI2⟩ := trial (b := b) (step := step) hC.le hρ hρ1 hρc D (by omega) (by omega) hugz h3g
      htz hk hkb
  have hNr : (N : ℝ) ≤ ((A + 2) * (r : ℝ) ^ α) ^ 2 := by
    have hrr : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    have h1 : (D.longest : ℝ) + 2 * z ≤ (A + 2) * (r : ℝ) ^ α := by
      have h2 : (r : ℝ) ≤ (r : ℝ) ^ α := Real.self_le_rpow_of_one_le hrr hα
      have h3 : (z : ℝ) ≤ r := by exact_mod_cast hzr
      linarith
    have h4 : (N : ℝ) ≤ ((D.longest : ℝ) + 2 * z) ^ 2 := by exact_mod_cast hN
    exact h4.trans (pow_le_pow_left₀ (by positivity) h1 2)
  obtain ⟨hB1, hB2⟩ := hbound N (Nat.cast_nonneg N) hNr
  exact ⟨t', T₂, A₂, B₁, B₂, ht', hmono, hcut, ⟨h1, h2, h3, h4, h5, hI1.trans hB1⟩, hQ, hd,
    hcov, hI2.trans hB2⟩

end SigmaModel
