module

public import Phi44.Defs.S8a.Growth
public import Phi44.Defs.S7b.ConditionalLaw
import Phi44.Proofs.S7b.Ord5.Mixtures
import Phi44.Proofs.S8a.StepA.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring

/-!
# Mixtures on the nested forcing interpolation

The potentials in Lemma 11.7, paper lines 3720–3722, remain even mixtures.
Their perturbations retain the first- and second-derivative envelopes.
-/

public section

open scoped Matrix ContDiff

namespace Phi44.Proofs.Cum

variable {b i N : ℕ} [NeZero b] [NeZero N] {a : AdmConstants} {ε : ℝ} {A B V : TorusField N → ℝ}

/-- The interpolation between the two energies and then towards the
Gaussian is an even mixture at every pair of parameters. -/
theorem forcing_mixture_path
    (hA : IsMixture a b i N ε A) (hB : IsMixture a b i N ε B) (hV : IsMixture a b i N ε V)
    (hAe : ∀ x, A (-x) = A x) (hBe : ∀ x, B (-x) = B x) (hVe : ∀ x, V (-x) = V x)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    let M := fun x => V x + u * (B x + s * (A x - B x) - V x)
    IsMixture a b i N ε M ∧ (∀ x, M (-x) = M x) := by
  let W := fun x => (1 - s) * B x + s * A x
  have hW : IsMixture a b i N ε W := Phi44.Proofs.ordFive_mixture_convex hB hA hs
  have he : (fun x => V x + u * (B x + s * (A x - B x) - V x)) =
      fun x => (1 - u) * V x + u * W x := by
    funext x
    dsimp only [W]
    ring
  dsimp only
  exact ⟨he.symm ▸ Phi44.Proofs.ordFive_mixture_convex hV hW hu,
    fun x => by rw [hAe x, hBe x, hVe x]⟩

/-- A convex parameter combination of the two differences has the sum
of their envelope sizes. -/
theorem forcing_mixture_derivBound {G H : TorusField N → ℝ} {r D E : ℝ} {k : ℕ}
    (hG : ContDiff ℝ k G) (hH : ContDiff ℝ k H)
    (h₁ : DerivBound r k G D) (h₂ : DerivBound r k H E) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    DerivBound r k (fun x => G x + s * H x) (D + E) := by
  intro x ys
  have he : derivEntry k (fun x => G x + s * H x) x ys =
      derivEntry k G x ys + s * derivEntry k H x ys := by
    unfold derivEntry
    rw [fun_iteratedFDeriv_add_apply hG.contDiffAt (contDiff_const.mul hH).contDiffAt]
    simp only [_root_.add_apply, ← smul_eq_mul s,
      iteratedFDeriv_const_smul_apply' hH.contDiffAt]
    rfl
  have hsc : |s * derivEntry k H x ys| ≤ E * envGrowth r 1 ys x := by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (h₂ x ys)
  rw [he, add_mul]
  exact (abs_add_le ..).trans (add_le_add (h₁ x ys) hsc)

end Phi44.Proofs.Cum
