module

public import SigmaModel.Statements.Count.Intrinsic
public import SigmaModel.Proofs.Drift.FiniteSide.PolyFold
public import SigmaModel.Proofs.Drift.FiniteSide.SquareWeights

/-!
# Intrinsic two-spin and averaged Hessian readings (L334–L337, L2664, L6944)
-/

public section

namespace SigmaModel.CountIntrinsicPolynomial

open Classical Filter DriftFiniteSide
open scoped Topology

/-- Translation covariance of a smooth angle Hessian. -/
theorem angleHessian_translate {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {f : (G → ℝ) → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (ht : ∀ (c : G) (θ : G → ℝ), f (fun z => θ (c + z)) = f θ)
    (x y : G) :
    angleHessian f (Pi.single x 1) (Pi.single y 1) =
      angleHessian f (Pi.single 0 1) (Pi.single (y - x) 1) := by
  rw [← mixed_deriv_eq_angleHessian hf, ← mixed_deriv_eq_angleHessian hf]
  congr 1
  funext s
  congr 1
  funext t
  rw [← ht x (s • Pi.single x 1 + t • Pi.single y 1)]
  congr 1
  funext z
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  have h0 : x + z = x ↔ z = 0 := by simp
  have h1 : x + z = y ↔ z = y - x := by
    constructor
    · intro hz
      rw [← hz]
      abel
    · intro hz
      rw [hz]
      abel
  simp only [h0, h1]

/-- A local smooth angle formula with translation invariance computes the intrinsic reading. -/
theorem countMoment_eq_angleResponse {n w : ℕ} [NeZero w] {e v : Amb n}
    (h : IsFrame e v) (f : Config (Site w w) n → ℝ)
    {g : (Site w w → ℝ) → ℝ} (hg : ContDiffAt ℝ 2 g 0)
    (he : (fun θ => f (fun z => tilt h (θ z))) =ᶠ[𝓝 0] g)
    (ht : ∀ (c : Site w w) (θ : Site w w → ℝ), g (fun z => θ (c + z)) = g θ) :
    countMoment h f = angleResponse sqNorm g := by
  let F (θ : Site w w → ℝ) := f (fun z => tilt h (θ z))
  have hs : ContDiffAt ℝ 2 F 0 := hg.congr_of_eventuallyEq he
  rw [angleResponse_eq_average, averageResponse_eq_row _ _ (angleHessian_translate hg ht)]
  unfold countMoment
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x = 0
  · subst x
    simp [sqNorm_zero]
  rw [← angleHessian_eventuallyEq he, ← mixed_deriv_eq_angleHessian hs]
  congr 1
  congr 1
  funext s
  congr 1
  funext t
  unfold F
  congr 1
  funext y
  by_cases hy : y = 0
  · subst y
    simp [twoTilt, Ne.symm hx]
  by_cases hyx : y = x
  · subst y
    simp [twoTilt, hx]
  · simp [twoTilt, hy, hyx]

private theorem foldedMonomial_translate {G : Type} [AddCommGroup G] [Fintype G]
    {m : ℕ} (o c : G) (z : Fin m → G × G) (θ : G → ℝ) :
    foldedMonomial o z (fun x => θ (c + x)) = foldedMonomial (c + o) z θ := by
  simp only [foldedMonomial, sineMonomial, angleDifference, sub_apply,
    ContinuousLinearMap.proj_apply, add_assoc]

private theorem foldedUnit_translate {G : Type} [AddCommGroup G] [Fintype G]
    (T : Periods G) (o c : G) (θ : G → ℝ) :
    foldedUnit T o (fun x => θ (c + x)) = foldedUnit T (c + o) θ := by
  simp only [foldedUnit, sineSquare, sineMonomial, angleDifference, sub_apply,
    ContinuousLinearMap.proj_apply, add_assoc]

private theorem foldedAnchor_translate {G : Type} [AddCommGroup G] [Fintype G]
    (T : Periods G) (sym : Finset (Bool × Bool × Bool)) (a : PolyCoef)
    (p : ℕ × ℕ) (o c : G) (θ : G → ℝ) :
    foldedAnchor T sym a p o (fun x => θ (c + x)) =
      foldedAnchor T sym a p (c + o) θ := by
  simp only [foldedAnchor, foldedMonomial_translate, foldedUnit_translate]

/-- Unmasked polynomial sums in angle coordinates are translation invariant. -/
theorem barePoly_angles_translate {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (sym : Finset (Bool × Bool × Bool)) (a : PolyCoef)
    (b : ℝ) {e v : Amb n} (h : IsFrame e v) (c : G) (θ : G → ℝ) :
    barePoly T sym a b (fun x => tilt h (θ (c + x))) =
      barePoly T sym a b (fun x => tilt h (θ x)) := by
  simp only [barePoly, polyTermOn_eq_folded]
  refine Finset.sum_congr rfl fun p _ => congrArg (fun z : ℝ => b ^ ((p.2 : ℤ) - p.1) * z) ?_
  change (∑ o, foldedAnchor T sym a p o (fun x => θ (c + x))) =
    ∑ o, foldedAnchor T sym a p o θ
  simp only [foldedAnchor_translate]
  exact Equiv.sum_comp (Equiv.addLeft c) (fun o => foldedAnchor T sym a p o θ)

/-- Near alignment every polynomial mask equals one, hence the bare reading applies. -/
theorem countMoment_polySum_eq_response {n w : ℕ} [NeZero w] {e v : Amb n}
    (h : IsFrame e v) (sym : Finset (Bool × Bool × Bool))
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C b u : ℝ} (ha : CoefBound a σ C)
    (hb : 0 < b) (hu : 0 < u) :
    countMoment h ((Periods.square w w).polySum sym a b u) =
      angleResponse sqNorm (fun θ =>
        barePoly (Periods.square w w) sym a b (fun x => tilt h (θ x))) := by
  let T := Periods.square w w
  apply countMoment_eq_angleResponse h _ (barePoly_angles_smooth T sym ha hb h).contDiffAt
  · filter_upwards [chords_eventually_short T hu h] with θ hθ
    exact polySum_eq_barePoly T sym a b u _ fun f => (hθ f).le
  · exact barePoly_angles_translate T sym a b h

end SigmaModel.CountIntrinsicPolynomial
