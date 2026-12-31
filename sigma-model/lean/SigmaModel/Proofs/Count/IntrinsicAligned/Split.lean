module

public import SigmaModel.Statements.Count.Intrinsic
import SigmaModel.Proofs.Count.IntrinsicAligned.RootSmooth
import SigmaModel.Proofs.Drift.FiniteSide.Polynomial
import SigmaModel.Proofs.Drift.FiniteSide.SmoothResponse

/-! Separation of the intrinsic stiffness into its three angle Hessians, L334–L337 and L6944.
The neighbouring-angle argument uses the short-branch identities of L2664–L2666. -/

public section

namespace SigmaModel
namespace CountIntrinsicSplit

open DriftFiniteSide Filter
open scoped Topology

private theorem countMoment_eq_row {n w : ℕ} [NeZero w] {e v : Amb n}
    (h : IsFrame e v) (f : Config (Site w w) n → ℝ)
    (hs : ContDiffAt ℝ 2 (termAngles f h) 0) :
    countMoment h f = -(1 / 4) * ∑ x : Site w w, sqNorm x *
      angleHessian (termAngles f h) (Pi.single 0 1) (Pi.single x 1) := by
  unfold countMoment
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x = 0
  · subst x
    simp [sqNorm, ZMod.valMinAbs_zero]
  congr 1
  rw [← mixed_deriv_eq_angleHessian hs]
  congr 1
  funext s
  congr 1
  funext t
  unfold termAngles
  congr 1
  funext y
  by_cases hy : y = 0
  · subst y
    simp [twoTilt, Ne.symm hx]
  by_cases hyx : y = x
  · subst y
    simp [twoTilt, hx]
  · simp [twoTilt, hy, hyx]

private theorem row_split {n w : ℕ} [NeZero w] {e v : Amb n} (h : IsFrame e v)
    {f E P U : Config (Site w w) n → ℝ} (c : ℝ)
    (hE : ContDiffAt ℝ 2 (termAngles E h) 0)
    (hP : ContDiffAt ℝ 2 (termAngles P h) 0)
    (hU : ContDiffAt ℝ 2 (termAngles U h) 0)
    (he : termAngles f h =ᶠ[𝓝 0] (fun θ =>
      termAngles E h θ + termAngles P h θ + termAngles U h θ - c)) :
    countMoment h f = countMoment h E + countMoment h P + countMoment h U := by
  have hEP := hE.add hP
  have hEPU := hEP.add hU
  have hf := (hEPU.sub (contDiffAt_const (c := c))).congr_of_eventuallyEq he
  rw [countMoment_eq_row h f hf, countMoment_eq_row h E hE, countMoment_eq_row h P hP,
    countMoment_eq_row h U hU, angleHessian_eventuallyEq he]
  simp only [angleHessian_sub hEPU contDiffAt_const, angleHessian_constant, sub_zero,
    angleHessian_add hEP hU, angleHessian_add hE hP, mul_add, Finset.sum_add_distrib]

open Classical in
private theorem regular_row_split {n w M : ℕ} [NeZero w]
    {S : StepGeometry} {i : ℕ} {sym : Finset (Bool × Bool × Bool)}
    {a : PolyCoef} {b u vol δ : ℝ}
    {F : TermFamily ℝ n (Site w w)} {K : WeightFamily ℝ n (Site w w)}
    {f : Config (Site w w) n → ℝ} {e v : Amb n} (h : IsFrame e v)
    (hg : DensityGuard S i sym b u a)
    (hF : F.IsRegular (Periods.square w w) 8 M u 64 δ)
    (hd : ∀ q, f q = (Periods.square w w).densityForm S i sym b u a vol F K q)
    (hbare : ContDiffAt ℝ 2 (termAngles (bareEnergy (Periods.square w w) S i) h) 0) :
    let T := Periods.square w w
    countStiffnessRead h f = countMoment h (fun q => b * T.energy S i u q) +
      countMoment h (T.polySum sym a b u) +
      countMoment h (fun q => ∑ o, ∑ P, ∑ E, if T.Short u E q then F o P E q else 0) := by
  classical
  dsimp only
  let T := Periods.square w w
  let E (q : Config (Site w w) n) := b * T.energy S i u q
  let P (q : Config (Site w w) n) := T.polySum sym a b u q
  let U (q : Config (Site w w) n) :=
    ∑ o, ∑ P, ∑ X, if T.Short u X q then F o P X q else 0
  let q (θ : Site w w → ℝ) : Config (Site w w) n := fun x => tilt h (θ x)
  have hshort := chords_eventually_short T hg.threshold h
  have hEeq : termAngles E h =ᶠ[𝓝 0]
      fun θ => b * bareEnergy T S i (q θ) := by
    filter_upwards [hshort] with θ hθ
    exact congrArg (b * ·) (energy_eq_bareEnergy T S i hg.threshold.le hg.radius _
      fun x => (hθ x).le)
  have hPeq : termAngles P h =ᶠ[𝓝 0] fun θ => barePoly T sym a b (q θ) := by
    filter_upwards [hshort] with θ hθ
    exact polySum_eq_barePoly T sym a b u _ fun x => (hθ x).le
  have hUeq : termAngles U h =ᶠ[𝓝 0] smoothAnglesSum F h := by
    filter_upwards [hshort] with θ hθ
    have ht (X : Finset (EdgeOf (Site w w))) : T.Short u X (q θ) := fun x _ => (hθ x).le
    simp only [U, termAngles, q, ht, ite_true, smoothAnglesSum]
    exact Finset.sum_congr rfl fun o _ => by
      rw [Fintype.sum_prod_type]
  have hE : ContDiffAt ℝ 2 (termAngles E h) 0 :=
    (contDiffAt_const.mul hbare).congr_of_eventuallyEq hEeq
  obtain ⟨σ, C, ha⟩ := hg.coef
  have hP := (barePoly_angles_smooth T sym ha hg.strength h).contDiffAt.congr_of_eventuallyEq hPeq
  have hU := (smoothAnglesSum_smooth hg.threshold hF h).congr_of_eventuallyEq hUeq
  change countMoment h (fun q => -Real.log (f q)) =
    countMoment h E + countMoment h P + countMoment h U
  apply row_split h (vol * Fintype.card (Site w w)) hE hP hU
  filter_upwards [hshort] with θ hθ
  have ht (X : Finset (EdgeOf (Site w w))) : T.Short u X (q θ) := fun x _ => (hθ x).le
  change -Real.log (f (q θ)) = E (q θ) + P (q θ) + U (q θ) - _
  rw [hd, log_densityForm_of_short T S i sym a b u vol F K _ hg.threshold.le hg.radius
    (fun x => (hθ x).le)]
  simp only [E, P, U, ht, ite_true]
  rw [energy_eq_bareEnergy T S i hg.threshold.le hg.radius (q θ) (fun x => (hθ x).le),
    polySum_eq_barePoly T sym a b u (q θ) (fun x => (hθ x).le)]

end CountIntrinsicSplit

open CountIntrinsicSplit DriftFiniteSide Filter in
theorem CountIntrinsicSplit.proof : CountIntrinsicSplit.Stmt := by
  classical
  intro n hn Cl κ ε i hCl hκ hε a σ C ha M b u δ ω hM hb hu hδ hω Y hY f hf e v h
  let S := StepGeometry.ofRoots Cl.c₀ Cl.d Cl.R ε
  let r (w : ℕ) : ℝ :=
    let T := Periods.square (w + 3) (w + 3)
    countStiffnessRead h (f w) -
      (countMoment h (fun q => b * T.energy S i u q) +
        countMoment h (T.polySum turnCodes a b u))
  refine ⟨r, ?_, ?_⟩
  · unfold CountIntrinsicSmoothReading
    filter_upwards [hf] with w hw
    dsimp only
    obtain ⟨F, K, hF, hK, hA, hg, hd⟩ := hw
    refine ⟨F, K, hF, hK, hA, hd, ?_⟩
    have hbare := (CountIntrinsicAligned.bareEnergy_angles_smooth
      (Periods.square (w + 3) (w + 3)) S i hg.rows h).contDiffAt (x := 0)
    have he := regular_row_split h hg hF hd hbare
    dsimp only at he
    dsimp only [r]
    rw [he]
    ring
  · exact Eventually.of_forall fun w => by dsimp only [r]; ring

end SigmaModel
