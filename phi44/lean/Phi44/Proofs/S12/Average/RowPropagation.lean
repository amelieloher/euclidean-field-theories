module

public import Phi44.Proofs.S12.Average.LinkLinearity
public import Phi44.Proofs.S12.Average.Unroll
public import Phi44.Proofs.S1314.Cubic.EnergyNorms
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm

/-!
# Products of row maps

The additive propagation in the weighted recursion is exactly the
iterated link, so (T2) bounds each product in line 4288.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Average

variable (Ch : ObservationChain)

private theorem row_propagate_succ {E : ℕ → Type*} [∀ n, AddCommMonoid (E n)]
    (T : ∀ n, E n →+ E (n + 1)) (i n : ℕ) (h : i ≤ n) (F : E i) :
    propagate E T i (n + 1) (h.trans (Nat.le_succ n)) F =
      T n (propagate E T i n h F) := by
  have hEq : propagate E T i (n + 1) (h.trans (Nat.le_succ n)) = (T n).comp (propagate E T i n h) :=
    Nat.leRecOn_succ h _
  rw [hEq]
  rfl

/-- Linking with an additive row map gives the product of links
on every segment where those maps are defined. -/
public theorem row_propagate_eq (J : Ch.LinkFamily)
    (T : ∀ n, rowSpace Ch n →+ rowSpace Ch (n + 1))
    (hT : ∀ n (hn : n ≤ Ch.M) F φ u,
      (T n F).1 φ u = Ch.linkStepExt J n hn (fun z (_ : Unit) u => F.1 z u) φ () u)
    (i d : ℕ) (h : i + d ≤ Ch.M + 1) (F : rowSpace Ch i)
    (φ : TorusField (Ch.extSide (i + d))) (u : TorusSite (Ch.extSide (i + d))) :
    (propagate (fun n => rowSpace Ch n) T i (i + d) (Nat.le_add_right i d) F).1 φ u =
      Ch.linkUp J i d h (fun z (_ : Unit) u => F.1 z u) φ () u := by
  induction d with
  | zero =>
    have hself : propagate (fun n => rowSpace Ch n) T i i le_rfl = AddMonoidHom.id _ :=
      Nat.leRecOn_self _
    change (propagate (fun n => rowSpace Ch n) T i i le_rfl F).1 φ u = _
    rw [hself]
    rfl
  | succ d ih =>
    change (propagate (fun n => rowSpace Ch n) T i (i + d + 1) (by omega) F).1 φ u = _
    rw [row_propagate_succ T i (i + d) (Nat.le_add_right i d), hT _ (by omega), ObservationChain.linkUp]
    unfold ObservationChain.linkStepExt
    simp_rw [ih (by omega)]

/-- The squared finite array norm itself is finite when each entry is
square integrable. -/
public theorem field_sqNorm_ne_top {X U : Type*} [Fintype U] {μ : Measure (X → ℝ)}
    {A : (X → ℝ) → U → ℂ} (hA : ∀ u, MemLp (fun φ => A φ u) 2 μ) :
    sqNormField μ A ≠ ∞ := by
  rw [sqNormField, lintegral_finsetSum' _ (fun u _ => (hA u).aemeasurable.enorm.pow_const _)]
  exact ENNReal.sum_ne_top.mpr fun u _ => TwoGrad.scalar_sqNorm_ne_top (hA u)

/-- Norm form of a squared transfer bound with finite input. -/
public theorem field_norm_le_of_sq_le {X Y U V : Type} [Fintype U] [Fintype V]
    {μ : Measure (X → ℝ)} {ν : Measure (Y → ℝ)}
    {A : (X → ℝ) → U → ℂ} {B : (Y → ℝ) → V → ℂ} (hA : ∀ u, MemLp (fun φ => A φ u) 2 μ)
    {C : ℝ} (hC : 0 ≤ C) (h : sqNormField ν B ≤ ENNReal.ofReal (C ^ 2) * sqNormField μ A) :
    cubicFieldNorm ν B ≤ C * cubicFieldNorm μ A := by
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (field_sqNorm_ne_top hA)) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ← cubic_fieldNorm_sq B,
    ← cubic_fieldNorm_sq A, ← mul_pow] at hh
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hC (Real.sqrt_nonneg _))).mp hh

end Phi44.Proofs.Average
