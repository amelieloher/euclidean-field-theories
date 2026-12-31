module

public import Phi44.Statements.S8a.Coordinates
public import Phi44.Statements.S7.GaussianReference
import Phi44.Proofs.S8a.Expand.Coordinates
import Phi44.Proofs.S8a.Expand.Descent
import Phi44.Proofs.S8a.Expand.Hessian
import Phi44.Proofs.S8a.Expand.Jets
import Phi44.Proofs.S8a.Expand.Moments
import Phi44.Proofs.S7.Convex.Envelope
import Mathlib.Tactic.Linarith

/-! Lemma 8.5, the energy at every field, paper lines 1821–1853. -/

open Filter MeasureTheory Topology
open scoped Matrix ContDiff

namespace Phi44.Proofs

/-- Lemma 8.5 from the torus estimates of Proposition 7.1. -/
public theorem energyExpansion_of (h : GaussianReference.Stmt) : EnergyExpansion.Stmt := by
  obtain ⟨c, hc, D, hD, href⟩ := h
  obtain ⟨B, hB, hquartic⟩ := Expand.quartic_hessian_bound c D hc hD
  unfold EnergyExpansion.Stmt
  filter_upwards [Ioo_mem_nhdsGT (show 0 < c / 4 by positivity)] with ρ hρ
  let E := 2 * Real.exp (D / 2)
  have hE : 0 ≤ E := by unfold E; positivity
  obtain ⟨A, hA, hdesc⟩ := Expand.derivatives_of_averages hρ.1
    (show 0 ≤ 1 + 2 * D by positivity) hE
  intro b _ hb hodd
  refine ⟨A + B, add_pos hA hB, ?_⟩
  intro θ hθ K' hK' N _ hN m t H ν r g hcoords hg _hg₁ hrem hmass
  let ε := K' * g ^ 2
  have hε : 0 ≤ ε := mul_nonneg hK' (sq_nonneg _)
  let V := expandRemainder b m N ν t g H
  let μ := refLaw b m N ν t
  let _ : IsProbabilityMeasure μ := Expand.refLaw_probability
  have ht : t ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨hcoords.1.1.1, hcoords.1.1.2.trans hθ.2⟩
  obtain ⟨hpd, _, _, _, _, hdecay, hprofile, hcov, _, _, _⟩ :=
    (href b hb hodd).1 N hN m ν hcoords.2.1 t ht
  have hC (x y : TorusSite N) : |refCov b m N ν t x y| ≤ D :=
    (hcov hcoords.1.2.1 x y).trans
      (div_le_self hD.le (one_le_pow₀ (le_add_of_nonneg_right (Real.sqrt_nonneg _))))
  have hdiag (x : TorusSite N) : refCov b m N ν t x x ≤ D := (le_abs_self _).trans (hC x x)
  have hexp (x : TorusSite N) :
      Integrable (fun φ => Real.exp |φ x|) μ ∧ (∫ φ, Real.exp |φ x| ∂μ) ≤ E := by
    simpa only [one_mul, one_pow, mul_one, E] using Expand.refLaw_exp_abs hpd.posSemidef hdiag x 1
  have hmassDecay (x y : TorusSite N) :
      |refInvDerivT b m N ν t x y| ≤ D * Real.exp (-ρ * torusDist x y) := by
    refine ((le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans (hdecay x y)).trans ?_
    have hle : ρ ≤ c := by linarith only [hρ.2, hc]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hle) (Real.sqrt_nonneg _))) hD.le
  have hprofile0 (x : TorusSite (b ^ (m - 0) * N)) (y : TorusSite N) :
      |condMean b 0 m N ν t x y| ≤ D * ((b : ℝ) ^ (m - 0))⁻¹ *
        Real.exp (-c * torusDist x (scaleSite (b ^ (m - 0)) y) / (b : ℝ) ^ (m - 0)) :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _))).trans (hprofile 0 (Nat.zero_le m) x y))
  have hH := hcoords.1.2.2.1
  have htop : DerivBound ρ 8 V ε := by
    intro φ xs
    change |derivEntry 8 (expandRemainder b m N ν t g H) φ xs| ≤ _
    rw [Expand.remainder_entry hH (by norm_num) le_rfl,
      Expand.refQuad_entry_high (by norm_num : 3 ≤ 8),
      Expand.quartic_entry_high (by norm_num : 4 < 8), sub_zero, sub_zero]
    exact hrem.2.2.2.2 φ xs
  have hv := hdesc N μ (fun x => (hexp x).1) (fun x => (hexp x).2) V
    (Expand.remainder_smooth hH) (Expand.remainder_even hcoords.1.2.2.2.1) ε hε htop
    (Expand.coordinate_averages hD.le hε hcoords hpd hmassDecay hrem hmass)
  refine ⟨hpd, ?_, ?_⟩
  · intro k hk hk8 φ xs
    refine (hv k hk hk8 φ xs).trans ?_
    have hεA : A * ε ≤ (A + B) * ε :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) hε
    calc
      _ ≤ ((A + B) * ε) * envGrowth ρ 1 xs φ :=
        mul_le_mul_of_nonneg_right hεA
          ((convex_env_nonneg _ _).trans (convex_env_le_growth _ _ _))
      _ = _ := by unfold ε; ring
  · intro φ x y
    let xs : Fin 2 → TorusSite N := ![x, y]
    have hsplit : hessian H φ x y - (refCov b m N ν t)⁻¹ x y =
        derivEntry 2 V φ xs + derivEntry 2 (quarticPart b m N ν t g) φ xs := by
      change derivEntry 2 H φ xs - _ = derivEntry 2 (expandRemainder b m N ν t g H) φ xs + _
      rw [Expand.remainder_entry hH (by norm_num) (by norm_num), Expand.refQuad_entry_two hpd]
      change _ = derivEntry 2 H φ xs - (refCov b m N ν t)⁻¹ x y - _ + _
      ring
    rw [hsplit]
    refine (abs_add_le ..).trans ((add_le_add (hv 2 (by norm_num) (by norm_num) φ xs)
      (hquartic b m N ν t g ρ hcoords.2.1 hg.le hρ.1 hρ.2.le hC hprofile0 φ xs)).trans ?_)
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ ((convex_env_nonneg _ _).trans (convex_env_le_growth _ _ _))
    have heq : (A + B) * (1 + K' * g) * g - (A * ε + B * g) = A * g + B * ε := by
      unfold ε
      ring
    exact sub_nonneg.mp (heq ▸ by positivity : 0 ≤ (A + B) * (1 + K' * g) * g - (A * ε + B * g))

end Phi44.Proofs
