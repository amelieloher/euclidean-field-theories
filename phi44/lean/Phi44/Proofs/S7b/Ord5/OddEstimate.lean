module

public import Phi44.Proofs.S7b.Ord5.ConditionalPath
public import Phi44.Proofs.S7b.Ord5.ScalarBounds
import Phi44.Proofs.S7b.Ord5.Convolution
import Phi44.Proofs.S7b.Ord5.Interpolation
import Phi44.Proofs.S7b.Ord5.LocalBounds

/-!
# The odd fifth-order interpolation error

The two errors in paper line 1511 are the three odd factors along the
shifted path and the nonlinear factor paired with the odd factor along
the path from the Gaussian law.
-/

open Filter MeasureTheory
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- With the fifth-order Gaussian term subtracted, the odd image
combination is bounded by the sizes of the two error terms. -/
public theorem ordFive_odd_error
    (hparam : JointCumulant.DerivParameter.Stmt)
    (V : ℝ → ℝ → TorusField (b * N) → ℝ) (O G : TorusField (b * N) → ℝ)
    (hVs : ∀ s, V 1 s = fun z => V 1 0 z + s * O z)
    (hVτ : ∀ τ, V τ 0 = fun z => V 0 0 z + τ * G z)
    (hV₀ : ContDiff ℝ ∞ (V 0 0)) (hV₁ : ContDiff ℝ ∞ (V 1 0))
    (hO : HasBoundedHigherDerivs O) (hG : HasBoundedHigherDerivs G)
    {c : ℝ} (hc : 0 < c) (z' : TorusField N) (ys : Fin 5 → TorusSite N)
    (hcos : ∀ s ∈ Set.Icc (-1 : ℝ) 1, HessianGE c (conditionalPotential b (V 1 s) z'))
    (hcoτ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HessianGE c (conditionalPotential b (V τ 0) z'))
    {r C a d : ℝ} {w : TorusField (b * N)} {wbar : TorusField N} (hw : IsWeight w)
    (hws : ∀ s ∈ Set.Icc (-1 : ℝ) 1, OrdFiveScalarBound r C w wbar (V 1 s) z' ys)
    (hwτ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, OrdFiveScalarBound r C w wbar (V τ 0) z' ys)
    (hOloc : IsLocalFactor (r / 16) 5 a (fun x => √(w x))
      (fun z (_ : Fin 0 → TorusSite (b * N)) => O z))
    (hGloc : IsLocalFactor (r / 16) 5 d 1 (fun z (_ : Fin 0 → TorusSite (b * N)) => G z)) :
    let f (s : ℝ) := -ordFiveCumulant (V 1 s) z' ys (![] : Fin 0 → TorusField (b * N) → ℝ)
    |(f 1 - f (-1)) / 2 - ordFiveCumulant (V 0 0) z' ys ![O]| ≤
      (C * (a * a * a) + C * (d * a)) * envGrowth r (fun x => √(wbar x)) ys z' := by
  let f (s : ℝ) := -ordFiveCumulant (V 1 s) z' ys (![] : Fin 0 → TorusField (b * N) → ℝ)
  let g (s : ℝ) := ordFiveCumulant (V 1 s) z' ys ![O]
  let h (s : ℝ) := -ordFiveCumulant (V 1 s) z' ys ![O, O]
  let j (s : ℝ) := ordFiveCumulant (V 1 s) z' ys ![O, O, O]
  let E := envGrowth r (fun x => √(wbar x)) ys z'
  have F₁ : ∀ i : Fin 1, HasExpGrowth (![O] i) := fun i =>
    (Fin.fin_one_eq_zero i).symm ▸ ordFive_hasExpGrowth hO
  have F₂ : ∀ i : Fin 2, HasExpGrowth (![O, O] i) := by
    intro i
    fin_cases i <;> exact ordFive_hasExpGrowth hO
  have hf (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) : HasDerivAt f (g s) s :=
    (ordFive_conditional_parameter hparam hVs hV₁ hO hc z' ys (hcos s hs) ![] (fun i => i.elim0)).neg.congr_deriv
      (neg_neg _)
  have hg (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) : HasDerivAt g (h s) s :=
    ordFive_conditional_parameter hparam hVs hV₁ hO hc z' ys (hcos s hs) ![O] F₁
  have hh (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) : HasDerivAt h (j s) s :=
    (ordFive_conditional_parameter hparam hVs hV₁ hO hc z' ys (hcos s hs) ![O, O] F₂).neg.congr_deriv
      (neg_neg _)
  have hO₀ : IsLocalFactor (r / 16) 5 a (fun x => w x ^ (0 : ℝ))
      (fun z (_ : Fin 0 → TorusSite (b * N)) => O z) := by
    apply ordFive_local_mono hOloc le_rfl (fun _ => Real.sqrt_nonneg _) fun x => ?_
    rw [Real.rpow_zero]
    exact Real.sqrt_le_one.mpr (hw x).2
  have hO₁ : IsLocalFactor (r / 16) 5 a (fun x => w x ^ (1 / 2 : ℝ))
      (fun z (_ : Fin 0 → TorusSite (b * N)) => O z) := by
    simpa only [Real.sqrt_eq_rpow] using hOloc
  have htriple (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) : |j s| ≤ C * (a * a * a) * E := by
    simpa only [j, E, zero_add, ← Real.sqrt_eq_rpow] using
      ordFive_bound_triple (hws s hs) (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl))
        (by norm_num : (0 : ℝ) + 0 + 1 / 2 ≤ 1) hO₀ hO₀ hO₁
  have hs := ordFive_odd_interpolation hf hg hh htriple
  have hτ := ordFive_conditional_change hparam hVτ hV₀ hG hc z' ys hcoτ ![O] F₁
    (C := C * (d * a) * E) fun τ ht => by
      have hG₀ : IsLocalFactor (r / 16) 5 d (fun x => w x ^ (0 : ℝ))
          (fun z (_ : Fin 0 → TorusSite (b * N)) => G z) := by
        simpa only [Real.rpow_zero, show (fun _ : TorusSite (b * N) => (1 : ℝ)) = (1 : TorusField (b * N)) from rfl] using hGloc
      rw [show Fin.cons G ![O] = ![G, O] from by funext i; fin_cases i <;> rfl]
      simpa only [E, zero_add, ← Real.sqrt_eq_rpow] using
        ordFive_bound_pair (hwτ τ ht) (Or.inl rfl) (Or.inr (Or.inl rfl))
          (by norm_num : (0 : ℝ) + 1 / 2 ≤ 1) hG₀ hO₁
  change |(f 1 - f (-1)) / 2 - _| ≤ _
  rw [add_mul, ← show E = envGrowth r (fun x => √(wbar x)) ys z' from rfl]
  refine le_trans ?_ ((abs_add_le _ _).trans (add_le_add hs hτ))
  rw [show (f 1 - f (-1)) / 2 - ordFiveCumulant (V 0 0) z' ys ![O] =
    ((f 1 - f (-1)) / 2 - g 0) +
      (ordFiveCumulant (V 1 0) z' ys ![O] - ordFiveCumulant (V 0 0) z' ys ![O]) by
    unfold g
    ring]

end Phi44.Proofs
