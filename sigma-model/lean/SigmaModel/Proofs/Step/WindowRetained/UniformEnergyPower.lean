module

public import SigmaModel.Proofs.Step.WindowRetained.PlaneQuadPath
public import SigmaModel.Proofs.Step.WindowRetained.EnergyPower

/-! A common scale controlling kernel entries, cardinalities and elementary
spin jets gives a fixed-power bound on the physical energy vector jets,
LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open LiftFlatScore

/-- Enlarge a common energy-vector budget. -/
theorem EnergyVectorJets.mono {E I J O H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] [Fintype J] [Fintype O] [Fintype H] {n : ℕ}
    {D : E → EnergyData I J O H n} {a : E} {K R S : ℝ}
    (h : EnergyVectorJets D a K R) (hRS : R ≤ S) : EnergyVectorJets D a K S :=
  ⟨h.isoM_eq,h.isoN_eq,h.isoM,h.isoN,
    fun i => (h.fine i).mono hRS,fun i => (h.coarse i).mono hRS,
    fun i => (h.zeta i).mono hRS,fun i => (h.carried i).mono hRS,
    fun i => (h.normal i).mono hRS,fun i => (h.obs i).mono hRS⟩

/-- All energy vector jets can be bounded by a common fixed power of T. -/
theorem uniform_energy_power : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
      [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
      (X : StepOn 𝕜 n G G') (B : Finset G') {Ag : ℕ → ℝ}
      (_hg : X.g.IsRegular Ag) (_hc : X.T.IsCoarse X.g X.T')
      (V : D → Config G' n) (q : D → Config G n) (a : D) (T : ℝ) (p : ℕ),
      10 ≤ T → C ≤ T → ((X.edges B).card : ℝ) ≤ T → ((X.T'.bondsIn B).card : ℝ) ≤ T →
      QuadraticKernelBound X B T →
      (∀ y ∈ B, LiftFlatScore.JetAt 8 (fun t => (V t y : Amb n)) a (T ^ p)) →
      (∀ x ∈ X.sites B, LiftFlatScore.JetAt 8 (fun t => (q t x : Amb n)) a (T ^ p)) →
      (∀ x ∈ X.sites B, ‖(q a x : Amb n) - X.parent (V a) x‖ ≤ 2 / 3) →
      EnergyVectorJets (fun t => X.quad B (q t) (V t)) a T (T ^ (17 * p + 7)) := by
  obtain ⟨C,hC,h⟩ := physical_energy_path_budget
  refine ⟨C,hC,?_⟩
  intro 𝕜 G G' D _ _ _ _ _ n X B Ag hg hc V q a T p hT hCT hI hJ hk hV hq hd
  have hT₁ : 1 ≤ T := by linarith
  have hT₀ : 0 ≤ T := by linarith
  have hR := one_le_pow₀ (n := p) hT₁
  let S := 3 * T ^ p + C * (T ^ p) ^ 17
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hSP : S ≤ T ^ (17 * p + 2) := energy_input_power hT (by positivity) le_rfl
    (hC.trans' zero_le_one) hCT
  have H := h X B hg hc V q a T (T ^ p) hT₀ hR hk hV hq hd
  apply H.mono
  change S + (1 + (X.edges B).card) * T * S +
    (1 + (X.T'.bondsIn B).card) * T * S +
    (2 * (X.T'.bondsIn B).card) * T * ((1 + (X.T'.bondsIn B).card) * T * S) ≤ _
  exact energy_vector_power hT hS hSP hT₀ le_rfl (by positivity) hI (by positivity) hJ

end SigmaModel.WindowRetained
