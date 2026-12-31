module

public import Phi44.Proofs.S8a.StepA.Transport
import Phi44.Proofs.S8a.StepA.Bounds
import Phi44.Proofs.S8a.StepA.Higher
import Phi44.Proofs.S8a.StepA.QuarticBound

/-!
# Step 1 higher derivative bounds

At orders three and four the Wick quartic contributes order coupling.
At the other orders the transported remainder, variance, and
interpolation error contribute at most the remainder scale
(paper lines 2041–2048).
-/

open Matrix MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N] {ν t gm ϱ' K' CX CV CP E₀ : ℝ}

/-- The output jets once the conditional derivative and expansion
identities have been supplied. -/
public theorem stepA_high_jet_bounds
    (Cj : ℕ → ℝ) (hCj : ∀ k, 0 < Cj k)
    (hCX : 0 < CX) (hCV : 0 < CV) (hCP : 0 < CP)
    (hg : 0 < gm) (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hK'₁ : 1 ≤ K') (hKg : K' * gm^2 ≤ gm) (hEsmall : E₀ ≤ K' * gm^2)
    (H' W E : TorusField N → ℝ) (R : TorusField (b * N) → ℝ)
    (hRc : ContDiff ℝ 8 R) (hWc : ContDiff ℝ 8 W) (hEc : ContDiff ℝ 8 E)
    (hRb : ∀ k, 1 ≤ k → k ≤ 8 → DerivBound ϱ' k R (CX * K' * gm^2))
    (hWb : ∀ k, 1 ≤ k → k ≤ 8 → DerivBound (2 * ϱ') k W (CV * gm^2))
    (hEb : ∀ k, 1 ≤ k → k ≤ 8 → DerivBound (2 * ϱ') k E E₀)
    (hMean : ∀ k, k ≤ 8 → StepAMeanIdentity (m := m) (ν := ν) (t := t) k R
      (fun z : TorusField N => conditionalLaw b (refQuad b m (b * N) ν t) z))
    (hJ : ∀ k, 3 ≤ k → ∀ G : TorusField (b * N) → (Fin k → TorusSite (b * N)) → ℝ,
      (∀ xs, Measurable fun φ => G φ xs) → (∀ φ xs, |G φ xs| ≤ (CX * K' * gm^2) * envGrowth ϱ' 1 xs φ) →
      ∀ (z : TorusField N) (ys : Fin k → TorusSite N),
        |∫ φ, contractJ b m N ν t (G φ) ys ∂conditionalLaw b (refQuad b m (b * N) ν t) z| ≤
          Cj k * (b : ℝ)^((4 : ℤ) - k) * (CX * K' * gm^2) * envGrowth (2 * ϱ') 1 ys z)
    (hprof' : ∀ xs, |quarticProfile b (m + 1) N ν ((b : ℝ)^2 * t) xs| ≤ CP * env (2 * ϱ') 1 xs)
    (hP4 : ∀ φ xs, derivEntry 4 (quarticPart b (m + 1) N ν ((b : ℝ)^2 * t) gm) φ xs =
      6 * ν^2 * gm * quarticProfile b (m + 1) N ν ((b : ℝ)^2 * t) xs)
    (Q : Matrix (TorusSite N) (TorusSite N) ℝ) (c : ℝ) :
    let U := fun z : TorusField N => ∫ φ, R φ ∂conditionalLaw b (refQuad b m (b * N) ν t) z
    let CjMax := ∑ k ∈ Finset.range 9, Cj k * (b : ℝ)^((4 : ℤ) - k)
    let CH := 24 * CP + CjMax * CX + CV / 2 + 1
    (H' = fun z => (1 / 2 : ℝ) * (z ⬝ᵥ Q *ᵥ z) + quarticPart b (m + 1) N ν ((b : ℝ)^2 * t) gm z +
      U z - (1 / 2) * W z + E z + c) →
    (∀ k ∈ ({3, 4} : Finset ℕ), DerivBound (2 * ϱ') k H' (CH * gm)) ∧
    ∀ k, 5 ≤ k → k ≤ 8 → DerivBound (2 * ϱ') k H' (CH * K' * gm^2) := by
  intro U CjMax CH hExpansion
  have hK'₀ : 0 < K' := zero_lt_one.trans_le hK'₁
  have hB : 0 < (b : ℝ) := Nat.cast_pos.mpr (NeZero.pos b)
  have hjMax : 0 ≤ CjMax :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hCj k).le (zpow_nonneg hB.le _)
  have hUb (k : ℕ) (hk : 3 ≤ k) (hk' : k ≤ 8) : DerivBound (2 * ϱ') k U (CjMax * CX * (K' * gm^2)) := by
    intro z ys
    have hh := stepA_transport_bound (hRc.of_le (by exact_mod_cast hk')) (hRb k (by omega) hk')
      (hMean k hk') (B := Cj k * (b : ℝ)^((4 : ℤ) - k) * (CX * K' * gm^2))
      (fun G hG hGb z ys => (hJ k hk G hG hGb z ys))
    have hJmax : Cj k * (b : ℝ)^((4 : ℤ) - k) ≤ CjMax :=
      Finset.single_le_sum (f := fun k => Cj k * (b : ℝ)^((4 : ℤ) - k))
        (fun j _ => mul_nonneg (hCj j).le (zpow_nonneg hB.le _)) (Finset.mem_range.mpr (by omega))
    have hen : 0 ≤ envGrowth (2 * ϱ') 1 ys z := by
      unfold envGrowth; simp only [Pi.one_apply, one_mul]; positivity
    exact (hh z ys).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJmax
      (show 0 ≤ CX * K' * gm^2 by positivity)) hen).trans_eq (by ring))
  obtain ⟨hP₃, hP₄⟩ := stepA_quarticDerivBound hCP.le hg.le hν hprof' hP4
  have hP34 (k : ℕ) (hk : k ∈ ({3, 4} : Finset ℕ)) :
      DerivBound (2 * ϱ') k (quarticPart b (m + 1) N ν ((b : ℝ)^2 * t) gm) (24 * CP * gm) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hP₃
    · exact hP₄
  have hEs (k : ℕ) (hk : 3 ≤ k) (hk' : k ≤ 8) : DerivBound (2 * ϱ') k E (K' * gm^2) :=
    stepA_derivBound_mono (hEb k (by omega) hk') hEsmall (by positivity) le_rfl
  obtain ⟨hH34, hH58⟩ := stepA_higher_from_expansion _ H' U W E c hExpansion
    (((hMean 2 (by decide)).2.1).of_le (by simp)) hWc hEc hP34 hUb (fun k hk hk' => hWb k (by omega) hk') hEs
  have hCVK : CV * gm^2 ≤ CV * (K' * gm^2) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg gm) hK'₁) hCV.le
  have hH₃₄ (k : ℕ) (hk : k ∈ ({3, 4} : Finset ℕ)) : DerivBound (2 * ϱ') k H' (CH * gm) := by
    refine stepA_derivBound_mono (hH34 k hk) ?_ (by positivity) le_rfl
    dsimp only [CH]
    have hh := mul_le_mul_of_nonneg_left hKg (show 0 ≤ CjMax * CX + CV / 2 + 1 by positivity)
    nlinarith only [hCVK, hh]
  have hH₅₈ (k : ℕ) (hk : 5 ≤ k) (hk' : k ≤ 8) : DerivBound (2 * ϱ') k H' (CH * K' * gm^2) := by
    refine stepA_derivBound_mono (hH58 k hk hk') ?_ (by positivity) le_rfl
    dsimp only [CH]
    nlinarith only [hCVK, show 0 ≤ 24 * CP * (K' * gm^2) by positivity]
  exact ⟨hH₃₄, hH₅₈⟩

end Phi44.Proofs
