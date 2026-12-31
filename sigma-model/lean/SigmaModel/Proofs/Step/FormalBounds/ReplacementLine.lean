module

public import SigmaModel.Proofs.Step.FormalBounds.FormalCurve
public import SigmaModel.Proofs.Step.FormalBounds.Summability

/-!
# A polynomial parameter path through the bounded formal inputs (L2050–L2056)
-/

public section

namespace SigmaModel.FormalBoundsEstimates

open ObsEnergy

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- A parameter path with fixed geometry and bounded polynomial data and kernels. -/
structure ReplacementLine (I : FormalInput G G') (c : ℝ) (σ : ℕ × ℕ → ℝ) where
  B : ℝ → ℝ
  ops : ℝ → StepOps G G'
  poly : ℝ → PolyCoef
  rate_pos : 0 < c
  poly_pos : ∀ k, 0 < σ k
  bound_nonneg : ∀ t, 0 ≤ B t
  lawful : I.grid.IsLawful
  coarse : I.fine.IsCoarse I.grid I.coarse
  sym_nonempty : I.sym.Nonempty
  bounded_ops : ∀ t, (ops t).SmallOn I.grid I.fine I.coarse c (B t)
  bounded_poly : ∀ t, InBox σ (fun _ => B t) (poly t)
  cov_curve : KernelCurve 1 (fun t => (ops t).cov)
  avg_curve : KernelCurve 1 (fun t => (ops t).avg)
  root_curve : KernelCurve 1 (fun t => (ops t).root)
  root'_curve : KernelCurve 1 (fun t => (ops t).root')
  isoM_curve : KernelCurve 1 (fun t => (ops t).isoM)
  isoN_curve : KernelCurve 1 (fun t => (ops t).isoN)
  poly_curve : ∀ j h r, ParameterCurve 1 (fun t => poly t j h r)

namespace ReplacementLine

variable {I : FormalInput G G'} {c : ℝ} {σ : ℕ × ℕ → ℝ} (L : ReplacementLine I c σ)

@[expose] def input (t : ℝ) : FormalInput G G' := { I with ops := L.ops t, poly := L.poly t }

@[expose] def params (t : ℝ) : BoundParams := ⟨I.n, I.grid.side, I.c₀, c, L.B t, σ⟩

@[expose] def data (t : ℝ) : BoundData (L.params t) where
  X := G
  X' := G'
  groupX := inferInstance
  groupX' := inferInstance
  I := L.input t
  lawful := L.lawful
  side_eq := rfl
  coarse := L.coarse
  n_eq := rfl
  c₀_eq := rfl
  nonempty := L.sym_nonempty
  small := L.bounded_ops t
  box := L.bounded_poly t

private theorem rows_curve_aux {H : Type} [AddCommGroup H] (T : Periods H)
    (root : ℝ → EdgeOf H → EdgeOf H → ℝ) (hroot : KernelCurve 1 root)
    (hB : ∀ t, 0 ≤ L.B t)
    (hK : ∀ t, KernelLe (fun e f => T.dist e.1 f.1) c (root t) (L.B t) (L.B t)) :
    KernelCurve 1 (fun t => rowKer T.step I.c₀ (root t)) := by
  intro r x
  by_cases hr : r.1 = 0
  · simp only [rowKer, hr, ite_true]
    exact curve_const _ 1
  · simp only [rowKer, hr, ite_false, kerMul]
    refine curve_tsum (fun e => ?_) (fun t _ => ?_)
    · simpa only [Nat.add_zero] using
        curve_mul (hroot r.2 e) (curve_const (gradKer T.step e x) 0)
    · have hgrad := grad_bound T L.rate_pos.le
      have h := weighted_mul T (Prod.fst : EdgeOf H → H) Prod.fst id
        L.rate_pos.le (hB t) (hB t) (by positivity) (by positivity) (hK t) hgrad
      exact ((h.1 r.2 x)).of_norm

theorem rows_curve : KernelCurve 1 (fun t => (L.input t).rows) :=
  rows_curve_aux L I.fine (fun t => (L.ops t).root) L.root_curve L.bound_nonneg
    (fun t => (L.bounded_ops t).root)

theorem rows'_curve : KernelCurve 1 (fun t => (L.input t).rows') :=
  rows_curve_aux L I.coarse (fun t => (L.ops t).root') L.root'_curve L.bound_nonneg
    (fun t => (L.bounded_ops t).root')

theorem full_curve : KernelCurve 1 (fun t => (L.input t).full) := by
  intro h x
  cases h with
  | inl r => exact L.rows_curve r x
  | inr Y => exact curve_neg (L.avg_curve Y x)

theorem prec_curve : KernelCurve 2 (fun t => (L.input t).prec) := by
  have hD := kernelCurve_mul (kernelCurve_transpose L.rows_curve) L.rows_curve (fun t x y => by
    have h := rowKernel_full_bound I.fine (c₀ := I.c₀) L.rate_pos.le (L.bound_nonneg t)
      (L.bounded_ops t).root
    exact (weighted_gram I.fine rowSite L.rate_pos.le
      (by have := L.bound_nonneg t; positivity) (by have := L.bound_nonneg t; positivity) h).1 x y)
  have hQ := kernelCurve_mul (kernelCurve_transpose L.avg_curve) L.avg_curve (fun t x y => by
    have h := (L.bounded_ops t).avg
    exact (weighted_gram I.fine (I.fine.blockBase I.grid I.coarse) L.rate_pos.le
      (L.bound_nonneg t) (L.bound_nonneg t) h).1 x y)
  intro x y
  exact curve_add (hD x y) (hQ x y)

end ReplacementLine

end SigmaModel.FormalBoundsEstimates
