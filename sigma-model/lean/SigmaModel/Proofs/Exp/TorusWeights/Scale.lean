module

public import SigmaModel.Proofs.Exp.TorusWeights.Physical
public import SigmaModel.Statements.Exp.Scales

/-! Matching regions and physical kernel data at the regular step scales (L1302–L1311, L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n Lattice Lattice}
    {C : Finset (StepLabel Lattice Lattice)} {w₀ K : ℝ}
    {Cl : StepClass} {L : ℕ} {σ : ℕ → ℕ → ℝ} {a W Kc Pcut H : ℝ} {k : ℕ}

theorem side_ge (hL : 2 ≤ L)
    (hd : X.toStepData.IsRegular Cl n L σ a W Kc Pcut H k) : 2 ≤ X.g.side := by
  rcases hd.side with he | he <;> change X.g.side = _ at he <;> omega

theorem side_le (hd : X.toStepData.IsRegular Cl n L σ a W Kc Pcut H k) :
    (X.g.side : ℝ) + 1 ≤ 5 * L + 1 := by
  have he : X.g.side ≤ 5 * L := by
    rcases hd.side with he | he <;> change X.g.side = _ at he <;> omega
  exact_mod_cast Nat.add_le_add_right he 1

/-- Regularity supplies the exact, covariant and summable kernels of the integral. -/
theorem integration_data (hCl : Cl.IsValid)
    (hd : X.toStepData.IsRegular Cl n L σ a W Kc Pcut H k)
    (hLarge : X.toStepData.IsLarge 0 K) (hK : 1000 ≤ K)
    (hKL : 5 * (L : ℝ) + 1 ≤ K) (hKR : Cl.R ≤ K) : IntegrationData X := by
  obtain ⟨ε, κ, C₀, hS, hker, _⟩ := hd.kernels
  have hR : X.S.rStar = Cl.R := congrArg StepGeometry.rStar hS
  have hRpos : 0 < Cl.R := by
    have h := hCl.radius
    by_contra! hn
    have hmul := mul_nonpos_of_nonneg_of_nonpos hCl.c_pos.le hn
    have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    linarith
  have hmask : X.S.rStar * Real.log (2 / X.u) ≤ X.M := by
    rw [hR]
    by_cases hh : 0 ≤ Real.log (2 / X.u)
    · exact (mul_le_mul_of_nonneg_right hKR hh).trans hLarge.mask
    · exact (mul_nonpos_of_nonneg_of_nonpos hRpos.le (le_of_not_ge hh)).trans
        (Nat.cast_nonneg _)
  have hscale : (X.g.side : ℝ) + 1 ≤ X.M := (side_le hd).trans (hKL.trans hLarge.range.1)
  have hM : 1 ≤ X.M := by
    have hM : (1 : ℝ) ≤ X.M := (by norm_num : (1 : ℝ) ≤ 1000).trans
      (hK.trans hLarge.range.1)
    exact_mod_cast hM
  refine ⟨⟨⟨hscale, ⟨ε X.lvl, hker.step.2.2.2.1⟩, hker.step.2.2.1, ?_⟩,
    ⟨ε (X.lvl + 1), hker.step.2.2.2.2⟩, hker.covariant, ?_⟩,
    hM, hR ▸ hRpos, hLarge.ratioU.1, hmask⟩
  · exact ObsFold.AbsBound.of_weighted hCl.c_pos.le
      (fun e f => ObsTorus.euclNorm_nonneg (e.1 - f.1)) hker.bounded.root
  · rw [hS]
    exact hker.exact

/-- A folded selection can use the larger of its original small-set parameter and
the uniform period bound, while preserving the original parameter for inherited terms. -/
theorem region_lift (hLarge : X.toStepData.IsLarge 0 K) (hK : 1000 ≤ K)
    (hg : X.g.IsLawful) (hside : 2 ≤ X.g.side)
    {r : ℕ} {δ κ : ℝ} (hReg : X.IsRegular r K δ κ true)
    (hFold : X.IsFolded Y w₀) (hs : IsSmallSet w₀ (supportUnion Y.supp C))
    (hc : Y.ValidSel C) : RegionLift X Y C w₀ (max w₀ (K * X.M')) := by
  let w := max w₀ (K * (X.M' : ℝ))
  have hM : (1000 : ℝ) ≤ X.M' := hK.trans hLarge.range.2
  have hW : (1000 : ℝ) * X.M' ≤ w :=
    (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)).trans (le_max_right _ _)
  have hp : 2 < w := by nlinarith
  have hm : w / 2 - 4 > 100 * (X.M' : ℝ) := by linarith
  have hside' : (1 : ℝ) ≤ X.g.side := by exact_mod_cast (show 1 ≤ X.g.side by omega)
  have hm' : 50 * (X.M : ℝ) < (X.g.side : ℝ) * (w / 2 - 4) := by
    have hpos : 0 ≤ w / 2 - 4 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hside' hpos
    rw [one_mul] at hmul
    linarith [hLarge.ratioM.2]
  refine ⟨hFold, hc, ⟨hg, hReg.coarse, hs.mono (le_max_left _ _), ?_, hp⟩, hm'⟩
  intro z hz hpz
  exact max_le (hFold.long z hz hpz) (hReg.long z hz hpz)

end SigmaModel.TorusWeightsProof
