module

public import Phi44.Defs.S8b.BareDerivative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Differentiating the fit at fixed scheduled mass

The two identities in `e.fitdiff`, paper line 2422, follow from the
chain rule and the relative-mass equation.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs.Fixed

private theorem hasDerivAt_graph {F : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    {l dν d₁ d₂ : ℝ} (hF : DifferentiableAt ℝ F (l, ν l))
    (hν : HasDerivAt ν dν l)
    (h₁ : HasDerivAt (fun u => F (u, ν l)) d₁ l)
    (h₂ : HasDerivAt (fun v => F (l, v)) d₂ (ν l)) :
    HasDerivAt (fun u => F (u, ν u)) (d₁ + d₂ * dν) l := by
  let L := fderiv ℝ F (l, ν l)
  have hL₁ : L (1, 0) = d₁ :=
    (hF.hasFDerivAt.comp_hasDerivAt l
      ((hasDerivAt_id l).prodMk (hasDerivAt_const l (ν l)))).unique h₁
  have hL₂ : L (0, 1) = d₂ :=
    (hF.hasFDerivAt.comp_hasDerivAt (ν l)
      ((hasDerivAt_const (ν l) l).prodMk (hasDerivAt_id (ν l)))).unique h₂
  have he : (1, dν) = (1, 0) + dν • ((0, 1) : ℝ × ℝ) := by
    simp
  have h := hF.hasFDerivAt.comp_hasDerivAt l ((hasDerivAt_id l).prodMk hν)
  change HasDerivAt (fun u => F (u, ν u)) (L (1, dν)) l at h
  rw [he, map_add, map_smul, hL₁, hL₂, smul_eq_mul, mul_comm dν] at h
  exact h

/-- At fixed stiffness and reference mass only the Hessian average varies in
the bare mass. Its shape defect therefore gives the bare derivative of the fit. -/
public theorem hasDerivAt_coordPsi_mass
    {b m N : ℕ} [NeZero b] [NeZero N] {t v l : ℝ} {H : ℝ → TorusField N → ℝ}
    {A : Matrix (TorusSite N) (TorusSite N) ℝ}
    (havg : ∀ x y, HasDerivAt (fun u => refAvgHessian b m N v t (H u) x y) (A x y) l) :
    HasDerivAt (fun u => coordPsi b m N t (H u) v) (shapeDefect b m N v t A) l := by
  let B (u : ℝ) := coordB b m N t (H u) v
  let K := refInvDerivT b m N v t
  have hB (x y : TorusSite N) : HasDerivAt (fun u => B u x y) (A x y) l :=
    (havg x y).sub_const _
  have htotal : HasDerivAt (fun u => matrixTotal (B u)) (matrixTotal A) l := by
    unfold matrixTotal
    exact (HasDerivAt.sum (u := Finset.univ) (fun y _ => hB 0 y)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => by simp only [Finset.sum_apply])
  have hmom : HasDerivAt (fun u => secondMoment (B u)) (secondMoment A) l := by
    unfold secondMoment
    apply (show HasDerivAt (∑ y, fun u => firstCoordSq y * B u 0 y) _ l from ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => by simp only [Finset.sum_apply])
    exact HasDerivAt.sum fun y _ => (hB 0 y).const_mul (firstCoordSq y)
  exact hmom.sub ((htotal.mul_const (secondMoment K)).div_const (matrixTotal K))

/-- The two equations of `e.fitdiff`, at a point of the fitted branch. -/
public theorem fit_derivatives
    {b m : ℕ} {l d dPsiMass dAvgMass dAvgStiff T I : ℝ}
    {ν r : ℝ → ℝ} {Ψ a : ℝ × ℝ → ℝ}
    (hν : DifferentiableAt ℝ ν l) (hr : DifferentiableAt ℝ r l)
    (hfit : ∀ᶠ u in 𝓝 l, Ψ (u, ν u) = 0)
    (hmass : ∀ᶠ u in 𝓝 l, a (u, ν u) = ν u * r u * T + I)
    (hΨ : DifferentiableAt ℝ Ψ (l, ν l))
    (ha : DifferentiableAt ℝ a (l, ν l))
    (hdPsiMass : HasDerivAt (fun u => Ψ (u, ν l)) dPsiMass l)
    (hPsiStiff : HasDerivAt (fun v => Ψ (l, v)) d (ν l))
    (hdAvgMass : HasDerivAt (fun u => a (u, ν l)) dAvgMass l)
    (hdAvgStiff : HasDerivAt (fun v => a (l, v)) dAvgStiff (ν l))
    (hd : d ≠ 0) (hT : T ≠ 0) :
    deriv ν l = -dPsiMass / d ∧
      zCoord b m ν r l = ((b : ℝ) ^ m)⁻¹ ^ 2 * T⁻¹ * (dAvgMass + dAvgStiff * (-dPsiMass / d)) := by
  have hΨgraph := hasDerivAt_graph hΨ hν.hasDerivAt hdPsiMass hPsiStiff
  have hzero : HasDerivAt (fun u => Ψ (u, ν u)) 0 l :=
    (hasDerivAt_const l (0 : ℝ)).congr_of_eventuallyEq hfit
  have hid : deriv ν l = -dPsiMass / d := by
    apply (eq_div_iff hd).2
    linarith only [hΨgraph.unique hzero, mul_comm d (deriv ν l)]
  refine ⟨hid, ?_⟩
  have hagraph := hasDerivAt_graph ha hν.hasDerivAt hdAvgMass hdAvgStiff
  have hcoord : HasDerivAt (fun u => ν u * r u * T + I)
      (deriv (fun u => ν u * r u) l * T) l :=
    (((hν.mul hr).hasDerivAt).mul_const T).add_const I
  have he := hcoord.unique (hagraph.congr_of_eventuallyEq (hmass.mono fun _ hu => hu.symm))
  have hdcoord : deriv (fun u => ν u * r u) l = (dAvgMass + dAvgStiff * (-dPsiMass / d)) / T := by
    apply (eq_div_iff hT).2
    simpa only [hid] using he
  rw [zCoord, hdcoord, div_eq_mul_inv]
  ring

end Phi44.Proofs.Fixed
