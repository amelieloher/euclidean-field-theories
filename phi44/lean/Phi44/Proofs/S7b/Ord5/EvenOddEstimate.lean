module

public import Phi44.Proofs.S7b.Ord5.ConditionalPath
public import Phi44.Proofs.S7b.Ord5.ScalarBounds
import Phi44.Proofs.S7b.Ord5.Convolution
import Phi44.Proofs.S7b.Ord5.Interpolation

/-!
# The odd-path contribution to the even fifth-order derivative

The last term of (e.five), paper lines 1434 and 1513, is controlled
by first expanding its two-factor cumulant about the Gaussian law.
-/

open Filter MeasureTheory
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- The averaged shifted derivative differs from its even endpoint by
the Gaussian pair contribution and the interpolation error. -/
public theorem ordFive_even_odd_error
    (hparam : JointCumulant.DerivParameter.Stmt)
    (V : ℝ → ℝ → TorusField (b * N) → ℝ) (O : TorusField (b * N) → ℝ)
    (G : ℝ → TorusField (b * N) → ℝ)
    (hVs : ∀ s, V 1 s = fun z => V 1 0 z + s * O z)
    (hVτ : ∀ τ s, V τ s = fun z => V 0 s z + τ * G s z)
    (hV₀ : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ContDiff ℝ ∞ (V 0 s))
    (hV₁ : ContDiff ℝ ∞ (V 1 0))
    (hO : HasBoundedHigherDerivs O) (hG : ∀ s ∈ Set.Icc (-1 : ℝ) 1, HasBoundedHigherDerivs (G s))
    {c : ℝ} (hc : 0 < c) (z' : TorusField N) (ys : Fin 5 → TorusSite N)
    (hco : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      HessianGE c (conditionalPotential b (V τ s) z'))
    {r C a d A : ℝ} {w : TorusField (b * N)} {wbar : TorusField N}
    (hwτ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      OrdFiveScalarBound r C w wbar (V τ s) z' ys)
    (hOloc : IsLocalFactor (r / 16) 5 a (fun x => √(w x))
      (fun z (_ : Fin 0 → TorusSite (b * N)) => O z))
    (hGloc : ∀ s ∈ Set.Icc (-1 : ℝ) 1, IsLocalFactor (r / 16) 5 d 1
      (fun z (_ : Fin 0 → TorusSite (b * N)) => G s z))
    (hquad : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |ordFiveCumulant (V 0 s) z' ys ![O, O]| ≤
      A * envGrowth r wbar ys z') :
    let f (s : ℝ) := -ordFiveCumulant (V 1 s) z' ys (![] : Fin 0 → TorusField (b * N) → ℝ)
    |(f 1 + f (-1)) / 2 - f 0| ≤ (C * (d * a * a) + A) * envGrowth r wbar ys z' := by
  let f (s : ℝ) := -ordFiveCumulant (V 1 s) z' ys (![] : Fin 0 → TorusField (b * N) → ℝ)
  let g (s : ℝ) := ordFiveCumulant (V 1 s) z' ys ![O]
  let h (s : ℝ) := -ordFiveCumulant (V 1 s) z' ys ![O, O]
  let E := envGrowth r wbar ys z'
  have I₁ : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have F₁ : ∀ i : Fin 1, HasExpGrowth (![O] i) := fun i =>
    (Fin.fin_one_eq_zero i).symm ▸ ordFive_hasExpGrowth hO
  have F₂ : ∀ i : Fin 2, HasExpGrowth (![O, O] i) := by
    intro i
    fin_cases i <;> exact ordFive_hasExpGrowth hO
  have hf (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) : HasDerivAt f (g s) s :=
    (ordFive_conditional_parameter hparam hVs hV₁ hO hc z' ys (hco 1 I₁ s hs) ![] (fun i => i.elim0)).neg.congr_deriv
      (neg_neg _)
  have hg (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) : HasDerivAt g (h s) s :=
    ordFive_conditional_parameter hparam hVs hV₁ hO hc z' ys (hco 1 I₁ s hs) ![O] F₁
  have hO₁ : IsLocalFactor (r / 16) 5 a (fun x => w x ^ (1 / 2 : ℝ))
      (fun z (_ : Fin 0 → TorusSite (b * N)) => O z) := by
    simpa only [Real.sqrt_eq_rpow] using hOloc
  have hbound (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) : |h s| ≤ (C * (d * a * a) + A) * E := by
    have hτ := ordFive_conditional_change hparam (fun τ => hVτ τ s) (hV₀ s hs) (hG s hs) hc z' ys
      (fun τ ht => hco τ ht s hs) ![O, O] F₂ (C := C * (d * a * a) * E) fun τ ht => by
        have hG₀ : IsLocalFactor (r / 16) 5 d (fun x => w x ^ (0 : ℝ))
            (fun z (_ : Fin 0 → TorusSite (b * N)) => G s z) := by
          simpa only [Real.rpow_zero, show (fun _ : TorusSite (b * N) => (1 : ℝ)) = (1 : TorusField (b * N)) from rfl]
            using hGloc s hs
        rw [show Fin.cons (G s) ![O, O] = ![G s, O, O] from by funext i; fin_cases i <;> rfl]
        simpa only [E, show (0 : ℝ) + 1 / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one] using
          ordFive_bound_triple (hwτ τ ht s hs) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
            (by norm_num : (0 : ℝ) + 1 / 2 + 1 / 2 ≤ 1) hG₀ hO₁ hO₁
    let x := ordFiveCumulant (V 1 s) z' ys ![O, O]
    let y := ordFiveCumulant (V 0 s) z' ys ![O, O]
    change |-x| ≤ _
    rw [abs_neg, ← sub_add_cancel x y, add_mul]
    exact (abs_add_le _ _).trans (add_le_add hτ (hquad s hs))
  change |(f 1 + f (-1)) / 2 - f 0| ≤ (C * (d * a * a) + A) * E
  exact ordFive_even_interpolation (f := f) (g := g) (h := h) hf hg hbound

end Phi44.Proofs
