module

public import YMFlow.M1.Proofs.Plaquette.Hess
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import YMFlow.Lib.Gaussian.PJ1

/-!
# Plaquette, helper: the derivatives of the product of two plaquette functions at the flat field

For `φ, ψ` with `φ(0) = ψ(0) = 0` and `Dφ(0) = Dψ(0) = 0`: `D^j(φψ)(0) = 0` for `j ≤ 3`
(`norm_iteratedFDeriv_mul_le`), and `D⁴(φψ)(0)[v⁴] = 6 D²φ(0)[v²] D²ψ(0)[v²]` (Leibniz along the line).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Plaquette

open YMFlow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivatives of order at most three of a product of two functions vanishing to second order. -/
theorem iFD_mul_low {φ ψ : E → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hφ0 : φ 0 = 0) (hψ0 : ψ 0 = 0)
    (hφ1 : iteratedFDeriv ℝ 1 φ 0 = 0) (hψ1 : iteratedFDeriv ℝ 1 ψ 0 = 0) (j : ℕ) (hj : j ≤ 3) :
    iteratedFDeriv ℝ j (fun a => φ a * ψ a) 0 = 0 := by
  have hb := norm_iteratedFDeriv_mul_le hφ hψ 0 (n := j) (by exact_mod_cast le_top)
  have hz : ∀ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i φ 0‖ *
      ‖iteratedFDeriv ℝ (j - i) ψ 0‖ = 0 := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rcases Nat.lt_or_ge i 2 with h | h
    · interval_cases i
      · rw [norm_iteratedFDeriv_zero, hφ0]; simp
      · rw [hφ1]; simp
    · have : j - i = 0 ∨ j - i = 1 := by omega
      rcases this with h' | h'
      · rw [h', norm_iteratedFDeriv_zero, hψ0]; simp
      · rw [h', hψ1]; simp
  rw [Finset.sum_eq_zero hz] at hb
  exact norm_le_zero_iff.1 hb

/-- The fourth derivative on the diagonal of a product of two functions vanishing to second order. -/
theorem iFD_mul_four {φ ψ : E → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hφ0 : φ 0 = 0) (hψ0 : ψ 0 = 0)
    (hφ1 : iteratedFDeriv ℝ 1 φ 0 = 0) (hψ1 : iteratedFDeriv ℝ 1 ψ 0 = 0) (v : E) :
    iteratedFDeriv ℝ 4 (fun a => φ a * ψ a) 0 (fun _ => v) =
      6 * iteratedFDeriv ℝ 2 φ 0 (fun _ => v) * iteratedFDeriv ℝ 2 ψ 0 (fun _ => v) := by
  rw [Lib.Gaussian.iFD_line _ (hφ.mul hψ), Lib.Gaussian.iFD_line _ hφ, Lib.Gaussian.iFD_line _ hψ]
  have hφl : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => φ (t • v)) :=
    hφ.comp (contDiff_id.smul contDiff_const)
  have hψl : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => ψ (t • v)) :=
    hψ.comp (contDiff_id.smul contDiff_const)
  have e : (fun t : ℝ => φ (t • v) * ψ (t • v)) = (fun t : ℝ => φ (t • v)) * (fun t : ℝ => ψ (t • v)) :=
    rfl
  rw [e, ← iteratedDerivWithin_univ,
    iteratedDerivWithin_mul (Set.mem_univ _) uniqueDiffOn_univ
      ((hφl.of_le (WithTop.coe_le_coe.2 (by exact_mod_cast le_top))).contDiffWithinAt)
      ((hψl.of_le (WithTop.coe_le_coe.2 (by exact_mod_cast le_top))).contDiffWithinAt)]
  simp only [iteratedDerivWithin_univ]
  have d0 : ∀ g : E → ℝ, g 0 = 0 → iteratedDeriv 0 (fun t : ℝ => g (t • v)) 0 = 0 := fun g hg => by
    simp [hg]
  have d1 : ∀ g : E → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → iteratedFDeriv ℝ 1 g 0 = 0 →
      iteratedDeriv 1 (fun t : ℝ => g (t • v)) 0 = 0 := fun g hg h1 => by
    rw [← Lib.Gaussian.iFD_line _ hg, h1]; rfl
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.choose_self, d0 φ hφ0, d1 φ hφ hφ1,
    show (4 - 1 : ℕ) = 3 from rfl, show (4 - 2 : ℕ) = 2 from rfl, show (4 - 3 : ℕ) = 1 from rfl,
    show (4 - 4 : ℕ) = 0 from rfl, d0 ψ hψ0, d1 ψ hψ hψ1]
  have : (Nat.choose 4 2 : ℝ) = 6 := by norm_num [Nat.choose]
  rw [this]
  ring

end YMFlow.M1.Plaquette
