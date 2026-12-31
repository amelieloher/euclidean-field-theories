module

public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Phi44.Defs.S1011.Chains
public import Phi44.Proofs.S1011.Chains.Polynomial
import Phi44.Proofs.S7b.Ord5.Algebra
import Phi44.Proofs.S7b.Calc.Parameter

/-! Multilinearity in the Wick observable and summation of its monomial weights
(paper lines 3515 and 3523). -/

open Finset MeasureTheory Real
open scoped Matrix NNReal

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- A common coefficient bound for Wick products of degree at most four. -/
@[expose] public noncomputable def chainsWickCoeffMass (B : ℝ) : ℝ :=
  ∑ d ∈ range 5, chainsWickCoeff B d

/-- Summing the monomial envelopes with the absolute Wick coefficients gives
an envelope with mass bounded by their common mass times the coefficient sum. -/
public theorem chains_wick_envelope (hlin : JointCumulant.multilinear.Stmt)
    {Y : Type} [Fintype Y] {V : TorusField (b * n) → ℝ} {M A B : ℝ}
    (hM : 0 ≤ M) (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (hProb : ∀ p : TorusField n, IsProbabilityMeasure (conditionalLaw b V p))
    (hExp : ∀ (p : TorusField n) (a : ℝ),
      Integrable (fun φ => exp (a * ‖φ‖)) (conditionalLaw b V p))
    (Cv : TorusSite (b * n) → TorusSite (b * n) → ℝ) (hCv : ∀ x y, |Cv x y| ≤ B)
    {d : ℕ} (hd : d ≤ 4) (xs : Fin d → TorusSite (b * n))
    (H₁ : TorusField (b * n) → ℝ) (H₂ : Y → TorusField (b * n) → ℝ)
    (hGrowth₁ : HasExpGrowth H₁) (hGrowth₂ : ∀ y, HasExpGrowth (H₂ y))
    (hCoord : ∀ x : TorusSite (b * n), HasExpGrowth (fun φ : TorusField (b * n) => φ x))
    (hMono : ∀ d' ≤ 4, ∀ xs' : Fin d' → TorusSite (b * n),
      ∃ f : Y → TorusSite n → ℝ, (∀ y u, 0 ≤ f y u) ∧ (∑ y, ∑ u, f y u) ≤ M ∧
        ∀ y p, |jointCumulant (conditionalLaw b V p)
          ![(fun φ => ∏ i, φ (xs' i)), H₁, H₂ y]| ≤ A * ∑ u, f y u * exp (4 * |p u|)) :
    ∃ f : Y → TorusSite n → ℝ, (∀ y u, 0 ≤ f y u) ∧
      (∑ y, ∑ u, f y u) ≤ M * chainsWickCoeffMass B ∧
      ∀ y p, |jointCumulant (conditionalLaw b V p) ![wickProduct Cv d xs, H₁, H₂ y]| ≤
        A * ∑ u, f y u * exp (4 * |p u|) := by
  classical
  obtain ⟨I, hI, a, degree, u, hd', ha, he⟩ := chains_wick_monomials Cv hB hCv d xs
  let := hI
  choose g hgn hgm hgb using fun j => hMono (degree j) ((hd' j).trans hd) (u j)
  let f (y : Y) (v : TorusSite n) := ∑ j : I, |a j| * g j y v
  refine ⟨f, fun y v => sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hgn j y v), ?_, ?_⟩
  · have hh : ∑ y, ∑ v, f y v = ∑ j : I, |a j| * ∑ y, ∑ v, g j y v := by
      unfold f
      calc
        _ = ∑ y, ∑ j : I, ∑ v, |a j| * g j y v := sum_congr rfl fun _ _ => sum_comm
        _ = _ := by rw [sum_comm]; simp only [← mul_sum]
    rw [hh]
    have hCoeff : ∑ j, |a j| ≤ chainsWickCoeffMass B :=
      ha.trans (single_le_sum (f := chainsWickCoeff B) (fun i _ => (chains_wickCoeff_pos hB i).le)
        (mem_range.mpr (by omega)))
    calc
      _ ≤ ∑ j, |a j| * M := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hgm j) (abs_nonneg _)
      _ ≤ _ := by rw [← sum_mul, mul_comm M]; exact mul_le_mul_of_nonneg_right hCoeff hM
  · intro y p
    have := hProb p
    let ψ (j : I) (φ : TorusField (b * n)) := ∏ i, φ (u j i)
    let L : Fin 3 → TorusField (b * n) → ℝ := ![(fun _ => 0), H₁, H₂ y]
    have hL (i : Fin 3) (t : ℝ≥0) : MemLp (L i) t (conditionalLaw b V p) := by
      fin_cases i
      · exact memLp_const _
      · exact ordFive_memLp (hExp p) hGrowth₁ t
      · exact ordFive_memLp (hExp p) (hGrowth₂ y) t
    have hψ (j : I) (t : ℝ≥0) : MemLp (ψ j) t (conditionalLaw b V p) :=
      ordFive_memLp (hExp p) (calcExpGrowth_prod _ (fun i => hCoord (u j i)) univ) t
    have hh := ordFive_cumulant_update_sum hlin L 0 univ ψ a hL hψ
    have hF : Function.update L 0 (fun φ => ∑ j, a j * ψ j φ) =
        ![wickProduct Cv d xs, H₁, H₂ y] := by
      funext i
      fin_cases i
      · exact funext fun φ => (he φ).symm
      · rfl
      · rfl
    have hJ (j : I) : Function.update L 0 (ψ j) = ![ψ j, H₁, H₂ y] := by
      funext i
      fin_cases i <;> rfl
    rw [hF] at hh
    simp_rw [hJ] at hh
    rw [hh]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j : I, |a j| * (A * ∑ u, g j y u * exp (4 * |p u|)) := by
        refine sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hgb j y p) (abs_nonneg _)
      _ = _ := by
        simp only [f, Finset.mul_sum, Finset.sum_mul]
        conv_rhs => rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun _ _ => by ring

end Phi44.Proofs
