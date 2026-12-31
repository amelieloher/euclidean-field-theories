module

public import SigmaModel.Proofs.Drift.Schur.AliasDifference
public import SigmaModel.Proofs.Obs.FreeStep.Symbol

/-!
# The pole-cleared scalar and prediction symbols

The denominator and principal alias are the scalar formula in L2317–L2320.
The same denominator gives the fine prediction in L2334.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftSchur

open FreeStep

@[expose] noncomputable def aliasPlus (g : StepGrid) (p : Fin 2 → ℂ) (l : Lattice) : ℂ :=
  Bg.blockAmplitude g.block (fun x => g.weight x) (Bg.aliasMomentum g.mat p l)

@[expose] noncomputable def aliasMinus (g : StepGrid) (p : Fin 2 → ℂ) (l : Lattice) : ℂ :=
  Bg.blockAmplitude g.block (fun x => g.weight x) (-Bg.aliasMomentum g.mat p l)

@[expose] noncomputable def aliasDispersion (g : StepGrid) (κ : Lattice → ℝ)
    (p : Fin 2 → ℂ) (l : Lattice) : ℂ :=
  (g.block.card : ℂ) * waveSymbol κ (Bg.aliasMomentum g.mat p l)

@[expose] noncomputable def aliasDenominator (g : StepGrid) (κ : Lattice → ℝ)
    (p : Fin 2 → ℂ) : ℂ :=
  schurDenominator (g.block.erase 0) (aliasPlus g p 0 * aliasMinus g p 0)
    (aliasDispersion g κ p 0) (fun l => aliasPlus g p l * aliasMinus g p l) (aliasDispersion g κ p)

@[expose] noncomputable def coarseAlias (g : StepGrid) (κ : Lattice → ℝ) (p : Fin 2 → ℂ) : ℂ :=
  aliasDispersion g κ p 0 / aliasDenominator g κ p

@[expose] noncomputable def predictionAlias (g : StepGrid) (κ : Lattice → ℝ)
    (x : Lattice) (p : Fin 2 → ℂ) : ℂ :=
  ∑ l ∈ g.block, schurTrial (g.block.erase 0) 0 (aliasDispersion g κ p)
    (aliasPlus g p) (aliasMinus g p) l * Bg.latticeWave (Bg.aliasMomentum g.mat p l) x

theorem aliasTrial_norm_le {g : StepGrid} {κ : Lattice → ℝ} {p : Fin 2 → ℂ}
    {m A : ℝ} (hm : 0 < m) (hD : m ≤ ‖aliasDenominator g κ p‖)
    (w : Lattice → ℂ)
    (hW₀ : ‖w 0‖ ≤ A)
    (hW : ∀ l ∈ g.block.erase 0,
      ‖aliasDispersion g κ p 0‖ * ‖w l‖ ≤ A * ‖aliasDispersion g κ p l‖) :
    ‖∑ l ∈ g.block, schurTrial (g.block.erase 0) 0 (aliasDispersion g κ p)
      (aliasPlus g p) (aliasMinus g p) l * w l‖ ≤ A / m * (∑ l ∈ g.block, ‖aliasMinus g p l‖) := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
  let D := aliasDenominator g κ p
  have hDp := hm.trans_le hD
  by_cases h : l = 0
  · subst l
    simp only [schurTrial, norm_mul, norm_div, ite_true]
    change ‖aliasMinus g p 0‖ / ‖D‖ * ‖w 0‖ ≤ _
    calc
      _ = ‖w 0‖ / ‖D‖ * ‖aliasMinus g p 0‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (le_trans (norm_nonneg _) hW₀) hm hD |>.trans'
          (div_le_div_of_nonneg_right hW₀ hDp.le)) (norm_nonneg _)
  · have hl' : l ∈ g.block.erase 0 := Finset.mem_erase.mpr ⟨h, hl⟩
    rw [schurTrial, ite_eq_right h, norm_mul, norm_mul, norm_div, norm_div]
    change ‖aliasDispersion g κ p 0‖ / ‖D‖ * (‖aliasMinus g p l‖ /
      ‖aliasDispersion g κ p l‖) * ‖w l‖ ≤ _
    by_cases hz : ‖aliasDispersion g κ p l‖ = 0
    · rw [hz, div_zero, mul_zero, zero_mul]
      exact mul_nonneg (div_nonneg ((norm_nonneg _).trans hW₀) hm.le) (norm_nonneg _)
    · have hn := (norm_nonneg (aliasDispersion g κ p l)).lt_of_ne (Ne.symm hz)
      calc
        _ = (‖aliasDispersion g κ p 0‖ *
              ‖w l‖ /
            ‖aliasDispersion g κ p l‖) / ‖D‖ * ‖aliasMinus g p l‖ := by ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          refine (div_le_div_of_nonneg_right
            ((div_le_iff₀ hn).mpr (hW l hl')) hDp.le).trans ?_
          exact div_le_div_of_nonneg_left ((norm_nonneg _).trans hW₀) hm hD

end SigmaModel.DriftSchur
