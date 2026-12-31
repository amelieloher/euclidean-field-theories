module

public import Phi44.Statements.S12.Integration
public import Phi44.Statements.S7.BoundsAtEveryField
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.S12.Bochner.Limit
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The Bochner identity (e.bochner) at the levels of the tuned torus, paper lines 3853–3857. -/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology

namespace Phi44.Proofs

open Bochner

private theorem hessian_eq_secondPartial {N : ℕ} [NeZero N] {H : TorusField N → ℝ}
    (hH : ContDiff ℝ ∞ H) (z : TorusField N) (i j : TorusSite N) :
    hessian H z i j = secondPartial H i j z := by
  simp only [hessian, Matrix.of_apply, derivEntry, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hdf := (hH.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z
  change _ = fderiv ℝ (fun y => fderiv ℝ H y (Pi.single i 1)) z (Pi.single j 1)
  rw [fderiv_clm_apply hdf (differentiableAt_const _)]
  simpa using hH.contDiffAt.isSymmSndFDerivAt (by simp) (Pi.single i 1) (Pi.single j 1)

private theorem secondPartial_bound {N : ℕ} [NeZero N] {H : TorusField N → ℝ}
    (hH : IsRegularEnergy H) :
    ∃ B : ℝ, ∀ i j z, |secondPartial H i j z| ≤ B := by
  obtain ⟨B, hB⟩ := hH.2.2.2 2 le_rfl
  refine ⟨B, fun i j z => ?_⟩
  rw [← hessian_eq_secondPartial hH.1, ← Real.norm_eq_abs]
  simp only [hessian, Matrix.of_apply, derivEntry]
  refine ((iteratedFDeriv ℝ 2 H z).unit_le_opNorm ?_).trans (hB z)
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_
  intro k
  rw [Pi.norm_single, norm_one]

public theorem bochnerIdentity_of (_h1 : BoundsAtEveryField.Stmt) (h2 : TunedMass.Stmt)
    (h3 : FlowDomain.Stmt) : BochnerIdentity.Stmt := by
  unfold BochnerIdentity.Stmt TunedSetup.Eventually
  obtain ⟨ϱ, hϱ⟩ := h2.exists
  filter_upwards [hϱ] with κ hκ
  obtain ⟨δ, hδ⟩ := hκ.exists
  obtain ⟨Λ, hΛ⟩ := hδ.exists
  obtain ⟨ϱ', hϱ'⟩ := hΛ.exists
  filter_upwards [hϱ', eventually_ge_atTop (3 : ℕ)] with b hb hb3
  intro hb0 hodd
  let : NeZero b := ⟨hb0.ne'⟩
  filter_upwards [hb hodd] with θ hθ
  obtain ⟨Λ', hΛ'⟩ := hθ.exists
  obtain ⟨ς, hς⟩ := hΛ'.exists
  intro Q hQ hratio
  let : NeZero Q := ⟨hQ.ne'⟩
  obtain ⟨K, hK⟩ := (hς Q hratio).exists
  obtain ⟨c, hc, C, hC, hCb⟩ := hK
  filter_upwards [hCb] with Cbar hCbar
  filter_upwards [hCbar] with K' hK'
  filter_upwards [hK', (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))] with g hg hgpos
  intro T M hM j hj μ f v h hf
  let s := Stop.last b θ M hM hb3 hodd hratio.1
  obtain ⟨α, β, hα, hβ, hU, hWin⟩ := (hg M s).2 (T.lam M) (T.isTunedMass M hM)
  obtain ⟨ν, r, gm, hCoords⟩ := hU.exists_isFlowCoords
  have hw := ((hWin ν r gm hCoords).1 j hj).2.2.2 (T.lam M) ⟨hα, hβ⟩
  have hH := hw.2.1.2.1
  have hd := (h3 b Q M (T.lam M) g hgpos).2.2.1 j hj
  obtain ⟨B, hB⟩ := secondPartial_bound hH
  simp only [hessian_eq_secondPartial hH.1]
  exact weighted_bochner hH.1 hd hB hf

end Phi44.Proofs
