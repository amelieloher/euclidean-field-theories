module

public import Phi44.Defs.S7.Energy
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel

/-!
# Extracting a cubic entry with eight evaluations

The mixed finite difference in three perturbations of a base field is the
signed sum of eight cubic evaluations in paper line 1528.
-/

open scoped ContDiff

namespace Phi44.Proofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem adm_cubic_swap_first {H : E → ℝ} (hH : ContDiff ℝ ∞ H) (x u v w : E) :
    iteratedFDeriv ℝ 3 H x ![u, v, w] = iteratedFDeriv ℝ 3 H x ![v, u, w] := by
  rw [iteratedFDeriv_succ_apply_right (n := 2), iteratedFDeriv_succ_apply_right (n := 2)]
  have he (a b : E) : Fin.init (![a, b, w] : Fin 3 → E) = ![a, b] := by
    funext j
    fin_cases j <;> rfl
  rw [he, he]
  change iteratedFDeriv ℝ 2 (fderiv ℝ H) x ![u, v] w =
    iteratedFDeriv ℝ 2 (fderiv ℝ H) x ![v, u] w
  have hs : ContDiff ℝ 2 (fderiv ℝ H) := hH.fderiv_right (by simp)
  have heq : iteratedFDeriv ℝ 2 (fderiv ℝ H) x ![u, v] =
      iteratedFDeriv ℝ 2 (fderiv ℝ H) x ![v, u] :=
    (hs.contDiffAt.isSymmSndFDerivAt (by norm_num)).iteratedFDeriv_cons
  rw [heq]

private theorem adm_cubic_swap_last {H : E → ℝ} (hH : ContDiff ℝ ∞ H) (x u v w : E) :
    iteratedFDeriv ℝ 3 H x ![u, v, w] = iteratedFDeriv ℝ 3 H x ![u, w, v] := by
  have hd := (hH.differentiable_iteratedFDeriv (m := 2) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2))) x
  rw [hd.iteratedFDeriv_succ_apply_left', hd.iteratedFDeriv_succ_apply_left']
  have he (a b : E) : Fin.tail (![u, a, b] : Fin 3 → E) = ![a, b] := by
    funext j
    fin_cases j <;> rfl
  simp only [he, Matrix.cons_val_zero]
  congr 2
  funext y
  exact (hH.contDiffAt.isSymmSndFDerivAt (by norm_num)).iteratedFDeriv_cons

private theorem adm_trilinear_difference
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ) (g u v w : E) :
    (let p (a : E) := A (fun _ => a)
     p (g + u + v + w) - p (g + u + v) - p (g + u + w) - p (g + v + w) +
       p (g + u) + p (g + v) + p (g + w) - p g) =
      A ![u, v, w] + A ![u, w, v] + A ![v, u, w] + A ![v, w, u] + A ![w, u, v] + A ![w, v, u] := by
  let B (a b c : E) := A ![a, b, c]
  have hdiag (a : E) : A (fun _ => a) = B a a a := by
    congr 1
    funext j
    fin_cases j <;> rfl
  have h₀ (a a' b c : E) : B (a + a') b c = B a b c + B a' b c := by
    have hu (z : E) : Function.update (![a, b, c] : Fin 3 → E) 0 z = ![z, b, c] := by
      funext j
      fin_cases j <;> rfl
    simpa only [hu] using A.map_update_add (![a, b, c]) 0 a a'
  have h₁ (a b b' c : E) : B a (b + b') c = B a b c + B a b' c := by
    have hu (z : E) : Function.update (![a, b, c] : Fin 3 → E) 1 z = ![a, z, c] := by
      funext j
      fin_cases j <;> rfl
    simpa only [hu] using A.map_update_add (![a, b, c]) 1 b b'
  have h₂ (a b c c' : E) : B a b (c + c') = B a b c + B a b c' := by
    have hu (z : E) : Function.update (![a, b, c] : Fin 3 → E) 2 z = ![a, b, z] := by
      funext j
      fin_cases j <;> rfl
    simpa only [hu] using A.map_update_add (![a, b, c]) 2 c c'
  dsimp only
  simp only [hdiag, h₀, h₁, h₂]
  change _ = B u v w + B u w v + B v u w + B v w u + B w u v + B w v u
  abel

public theorem adm_polarize {H : E → ℝ} (hH : ContDiff ℝ ∞ H) (x g u v w : E)
    {M : ℝ} (h : ∀ a b c : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      c ∈ Set.Icc (0 : ℝ) 1 →
      |iteratedFDeriv ℝ 3 H x (fun _ => g + a • u + b • v + c • w)| ≤ M) :
    |iteratedFDeriv ℝ 3 H x ![u, v, w]| ≤ (8 / 6) * M := by
  let A := iteratedFDeriv ℝ 3 H x
  let p (z : E) := A (fun _ => z)
  have hI0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have h111 : |p (g + u + v + w)| ≤ M := by simpa only [one_smul] using h 1 1 1 hI1 hI1 hI1
  have h110 : |p (g + u + v)| ≤ M := by simpa only [one_smul, zero_smul, add_zero] using h 1 1 0 hI1 hI1 hI0
  have h101 : |p (g + u + w)| ≤ M := by simpa only [one_smul, zero_smul, add_zero] using h 1 0 1 hI1 hI0 hI1
  have h011 : |p (g + v + w)| ≤ M := by simpa only [one_smul, zero_smul, add_zero] using h 0 1 1 hI0 hI1 hI1
  have h100 : |p (g + u)| ≤ M := by simpa only [one_smul, zero_smul, add_zero] using h 1 0 0 hI1 hI0 hI0
  have h010 : |p (g + v)| ≤ M := by simpa only [one_smul, zero_smul, add_zero] using h 0 1 0 hI0 hI1 hI0
  have h001 : |p (g + w)| ≤ M := by simpa only [one_smul, zero_smul, add_zero] using h 0 0 1 hI0 hI0 hI1
  have h000 : |p g| ≤ M := by simpa only [zero_smul, add_zero] using h 0 0 0 hI0 hI0 hI0
  have he := adm_trilinear_difference A g u v w
  change p (g + u + v + w) - p (g + u + v) - p (g + u + w) - p (g + v + w) +
    p (g + u) + p (g + v) + p (g + w) - p g = _ at he
  have hs₁ (a b c : E) : A ![a, b, c] = A ![b, a, c] := adm_cubic_swap_first hH x a b c
  have hs₂ (a b c : E) : A ![a, b, c] = A ![a, c, b] := adm_cubic_swap_last hH x a b c
  rw [← hs₂ u v w, ← hs₁ u v w, ← hs₂ v u w, ← hs₁ u w v, ← hs₂ w u v,
    ← hs₁ u w v, ← hs₂ u v w, ← hs₁ u v w] at he
  change |A ![u, v, w]| ≤ _
  rw [abs_le]
  have h₁ := abs_le.mp h111
  have h₂ := abs_le.mp h110
  have h₃ := abs_le.mp h101
  have h₄ := abs_le.mp h011
  have h₅ := abs_le.mp h100
  have h₆ := abs_le.mp h010
  have h₇ := abs_le.mp h001
  have h₈ := abs_le.mp h000
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2,
    h₅.1, h₅.2, h₆.1, h₆.2, h₇.1, h₇.2, h₈.1, h₈.2, he]

end Phi44.Proofs
