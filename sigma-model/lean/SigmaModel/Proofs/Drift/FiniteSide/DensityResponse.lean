module

public import SigmaModel.Proofs.Drift.FiniteSide.Response
public import SigmaModel.Proofs.Drift.FiniteSide.ResponseAlgebra
public import SigmaModel.Proofs.Drift.FiniteSide.Kinetic
public import SigmaModel.Proofs.Drift.FiniteSide.SmoothResponse

/-!
# The density response in `DriftFiniteSide`

L2664–L2666. Near constant spins, the stiffness is the sum of the
responses of the unmasked kinetic, polynomial and smooth terms.
-/

public section

namespace SigmaModel.DriftFiniteSide

open Filter
open scoped Topology

theorem square_density_response {n L w : ℕ} [NeZero L] [NeZero w] (hn : 0 < n)
    (φ : ℝ → ℝ) (β : ℝ) (j : ℕ) (b : ℕ → ℝ) (hw : 3 ≤ w)
    {S : StepGeometry} {C : ℝ} (hS : S.IsValid φ L C)
    (sym : Finset (Bool × Bool × Bool)) {a : PolyCoef} {σ : ℕ → ℕ → ℝ}
    (ha : CoefBound a σ C) (hb : 0 < b j)
    {u vol δ : ℝ} {M : ℕ} {F : TermFamily ℝ n (Site w w)} {K : WeightFamily ℝ n (Site w w)}
    (hu : 0 < u) (hF : F.IsRegular (Periods.square w w) 8 M u 64 δ)
    (hd : ∀ q, obsIter φ L w j b (fun r => Real.exp (-torusEnergy β r)) q =
      (Periods.square w w).densityForm S j sym (b j) u a vol F K q)
    {e v : Amb n} (h : IsFrame e v) :
    stiffnessSum h φ L w β j b = b j * angleResponse sqNorm
        (fun θ => bareEnergy (Periods.square w w) S j (fun z => tilt h (θ z))) +
      angleResponse sqNorm
        (fun θ => barePoly (Periods.square w w) sym a (b j) (fun z => tilt h (θ z))) +
      angleResponse sqNorm (smoothAnglesSum F h) := by
  let T := Periods.square w w
  let E (θ : Site w w → ℝ) := bareEnergy T S j (fun z => tilt h (θ z))
  let P (θ : Site w w → ℝ) := barePoly T sym a (b j) (fun z => tilt h (θ z))
  let U := smoothAnglesSum F h
  let V := vol * Fintype.card (Site w w)
  have hE : ContDiffAt ℝ 2 E 0 := by
    unfold E T
    simp_rw [square_bareEnergy_eq_cosine hS j hw h]
    fun_prop
  have hP : ContDiffAt ℝ 2 P 0 := (barePoly_angles_smooth T sym ha hb h).contDiffAt
  have hU : ContDiffAt ℝ 2 U 0 := smoothAnglesSum_smooth hu hF h
  have he : levelAngles (L := L) (w := w) φ β j b h =ᶠ[𝓝 0]
      (fun θ => b j * E θ + P θ + U θ - V) := by
    refine (levelPotential_eventually_eq φ β j b S sym a u vol F K h hu hS.pos.2.2 hd).trans ?_
    apply Filter.Eventually.of_forall
    intro θ
    simp only [U, V, E, P, T, smoothAnglesSum, termAngles, Fintype.sum_prod_type]
  have hEP : ContDiffAt ℝ 2 (fun θ => b j * E θ + P θ) 0 :=
    (contDiffAt_const.mul hE).add hP
  have hR := (hEP.add hU).sub (contDiffAt_const (c := V))
  have hs : ContDiffAt ℝ 2 (levelAngles (L := L) (w := w) φ β j b h) 0 :=
    hR.congr_of_eventuallyEq he
  rw [stiffnessSum_eq_averageResponse hn φ β j b h hs, angleHessian_eventuallyEq he,
    ← angleResponse_eq_average]
  change angleResponse sqNorm (fun θ => b j * E θ + P θ + U θ - V) =
    b j * angleResponse sqNorm E + angleResponse sqNorm P + angleResponse sqNorm U
  rw [angleResponse_sub sqNorm (hEP.add hU) contDiffAt_const, angleResponse_const, sub_zero,
    angleResponse_add sqNorm hEP hU, angleResponse_add sqNorm (contDiffAt_const.mul hE) hP,
    angleResponse_scale sqNorm hE]

end SigmaModel.DriftFiniteSide
