module

public import Phi44.Statements.S1011.TwoChains
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Phi44.Proofs.S1011.Cum.EnergyGrowth
import Phi44.Proofs.S1011.Chains.Mixture
import Phi44.Proofs.S1011.Chains.Star
import Phi44.Proofs.S7b.SmoothCont.Growth

/-!
# Regularity of the inputs on a fine link

The admissible energies are even mixtures, and the smooth energy
differences and the Wick observable satisfy the growth conditions for
the conditional interpolation and Gaussian identities at lines 3718–3730.
-/

public section

open scoped ContDiff

namespace Phi44.Proofs.Cum

theorem toStep_even_mixture {K : AdmConstants} {b Q M i : ℕ} [NeZero b] [NeZero Q]
    {ε : ℝ} (hi : i < M) {H : TorusField (levelSide Q b M i) → ℝ}
    (hH : IsChainEnergy K b i (levelSide Q b M i) ε H) :
    IsMixture K b i (b * levelSide Q b M (i + 1)) ε (toStep hi H) ∧
      ∀ φ, toStep hi H (-φ) = toStep hi H φ := by
  have move {N P : ℕ} [NeZero N] [NeZero P] (e : N = P) (F : TorusField N → ℝ)
      (h : IsChainEnergy K b i N ε F) :
      IsMixture K b i P ε (transportEnergy e F) ∧ ∀ φ, transportEnergy e F (-φ) = transportEnergy e F φ := by
    subst P
    exact Phi44.Proofs.chains_energy_mixture h
  exact move (levelSide_succ Q b M i hi) H hH

theorem reference_chain_energy {K : AdmConstants} {b N i : ℕ} [NeZero b] [NeZero N]
    {ε ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) (K.θ / (b : ℝ) ^ 2)) :
    IsChainEnergy K b i N ε (refQuad b i N ν t) :=
  Or.inr ⟨ν, hν, t, ht, 0, fun _ => (add_zero _).symm⟩

theorem energy_difference_expGrowth {N : ℕ} [NeZero N]
    {H V : TorusField N → ℝ} (hH : HasBoundedHigherDerivs H) (hV : HasBoundedHigherDerivs V) :
    HasExpGrowthDerivs (fun x => H x - V x) := by
  refine energy_expGrowth (hH.contDiff.sub hV.contDiff) (fun k hk => ?_)
  obtain ⟨A, hA⟩ := hH.bounded k hk
  obtain ⟨B, hB⟩ := hV.bounded k hk
  refine ⟨A + B, fun x => ?_⟩
  have hHd : ContDiff ℝ k H := hH.contDiff.of_le (by simp)
  have hVd : ContDiff ℝ k V := hV.contDiff.of_le (by simp)
  rw [fun_iteratedFDeriv_sub_apply hHd.contDiffAt hVd.contDiffAt]
  exact (norm_sub_le _ _).trans (add_le_add (hA x) (hB x))

theorem expGrowth_of_derivs {N : ℕ} [NeZero N] {H : TorusField N → ℝ} (hH : HasExpGrowthDerivs H) :
    HasExpGrowth H := by
  obtain ⟨A, a, h⟩ := hH.2 0
  exact ⟨hH.1.continuous, A, a, fun x => by simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h x⟩

theorem star_hasExpGrowth {N : ℕ} [NeZero N] {F : TorusField N → ℝ}
    {f : TorusSite N → TorusSite N → ℝ} (hf : IsStarBound F f) :
    HasExpGrowth F := by
  obtain ⟨hF, A, a, h⟩ := Phi44.Proofs.chains_star_exp_gradient hf
  obtain ⟨B, b, _, _, hB⟩ := Phi44.Proofs.SmoothCont.exp_value_bound hF h
  exact ⟨hF.continuous, B, b, fun x => by simpa only [Real.norm_eq_abs] using hB x⟩

end Phi44.Proofs.Cum
