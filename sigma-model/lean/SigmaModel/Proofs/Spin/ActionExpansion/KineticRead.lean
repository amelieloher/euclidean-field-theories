module

public import SigmaModel.Proofs.Spin.ActionExpansion.KineticExpansion
public import SigmaModel.Proofs.Spin.ActionExpansion.FoldedKinetic
public import SigmaModel.Proofs.Spin.ActionExpansion.ChartTerms
public import SigmaModel.Proofs.Spin.ActionExpansion.ActionParts
public import SigmaModel.Proofs.Spin.ActionExpansion.Scales

/-!
# Kinetic chart readout for SpinActionExpansion

L3324 and L3477 identify the two-site Gram terms with the original
truncated spin action and its full Gaussian subtraction.
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.SpinActionExpansion

noncomputable section

theorem pairGram_read {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (e : Sph n) (r : Lattice) (x : G)
    (z : G × Fin n → ℝ) (g σ : ℝ) (hσ : 0 < σ)
    (hz : ∀ x, ‖spinChartProject e z x‖ ≤ σ ^ 20)
    (hg : ∀ x, ‖g • spinChartProject e z x‖ ≤ 1) :
    let q := spinChartReadAmbient e g σ z
    gramSpin 0 1 (g ^ 2 • pairGram T e r x z) =
      inner ℝ (q x : Amb n) (q (x + T.proj r) : Amb n) := by
  intro q
  let site (j : Fin 2) := x + T.proj (if j = 0 then 0 else r)
  let u (j : Fin 2) := g • spinChartProject e z (site j)
  have hG : tangentGram u = g ^ 2 • pairGram T e r x z := by
    ext ⟨i,j⟩
    simp [tangentGram, u, site, pairGram, pairSelect, localGram, tangentFieldCLM_apply,
      spinChartProject, real_inner_smul_left, real_inner_smul_right, pow_two]
    ring
  rw [← hG, gramSpin_eq_graph_inner]
  have hread (j : Fin 2) : Bg.spinGraphChart e (u j) = (q (site j) : Amb n) :=
    (chartPoint_eq_graph e hσ _ (hz _) (hg _)).symm
  simp [hread, site]

theorem kinetic_read_difference {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (e : Sph n) (κ : Lattice → ℝ) (σ b : ℝ)
    (z : G × Fin n → ℝ) (hb : 0 < b) (hσ : 0 < σ)
    (hz : ∀ x, ‖spinChartProject e z x‖ ≤ σ ^ 20)
    (hg : ∀ x, ‖spinNoise b • spinChartProject e z x‖ ≤ 1) :
    let q := spinChartReadAmbient e (spinNoise b) σ z
    let u := tangentFieldCLM e z
    spinActionFold T (kineticPart σ b κ) q - spinActionFold T (kineticPart σ b κ) (fun _ => e) -
      (∑ x, ∑ y, foldKernel T.lift T.proj (convKer κ) x y * inner ℝ (u x) (u y)) / 2 =
      (∑ x, ∑ r ∈ spinActionSites σ, spinActionKernel σ κ r / 2 *
        ((gramSpin 0 1 (spinNoise b ^ 2 • pairGram T e r x z) - 1) / spinNoise b ^ 2 -
          inner ℝ (u x) (u (x + T.proj r)))) +
      (∑ x, ∑ y, (foldKernel T.lift T.proj (convKer (spinActionKernel σ κ)) x y -
        foldKernel T.lift T.proj (convKer κ) x y) * inner ℝ (u x) (u y)) / 2 := by
  intro q u
  have hfold := folded_truncated_quadratic T σ hσ.le κ u
  have h₁ : spinActionFold T (kineticPart σ b κ) q =
      ∑ x, ∑ r ∈ spinActionSites σ, b / 2 * (spinActionKernel σ κ r *
        inner ℝ (q x : Amb n) (q (x + T.proj r))) := by
    simp only [spinActionFold, kineticPart, T.proj_lift, map_add, Finset.mul_sum]
  have h₀ : spinActionFold T (kineticPart σ b κ) (fun _ => e) =
      ∑ _x : G, ∑ r ∈ spinActionSites σ, b / 2 * spinActionKernel σ κ r := by
    simp only [spinActionFold, kineticPart, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere,
      one_pow, mul_one, Finset.mul_sum]
  rw [h₁,h₀]
  have hlocal : (∑ x, ∑ r ∈ spinActionSites σ, spinActionKernel σ κ r / 2 *
        ((gramSpin 0 1 (spinNoise b ^ 2 • pairGram T e r x z) - 1) / spinNoise b ^ 2 -
          inner ℝ (u x) (u (x + T.proj r)))) =
      (∑ x, ∑ r ∈ spinActionSites σ, b / 2 * (spinActionKernel σ κ r *
        inner ℝ (q x : Amb n) (q (x + T.proj r)))) -
      (∑ _x : G, ∑ r ∈ spinActionSites σ, b / 2 * spinActionKernel σ κ r) -
        (∑ x, ∑ r ∈ spinActionSites σ, spinActionKernel σ κ r *
          inner ℝ (u x) (u (x + T.proj r))) / 2 := by
    simp only [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => ?_
    rw [pairGram_read T e r x z (spinNoise b) σ hσ hz hg, noise_sq hb, inv_inv]
    change _ = b * 2⁻¹ * (_ * inner ℝ (q x : Amb n) (q (x + T.proj r))) - _ - _
    ring
  rw [hlocal, ← hfold]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

end

end SigmaModel.SpinActionExpansion
