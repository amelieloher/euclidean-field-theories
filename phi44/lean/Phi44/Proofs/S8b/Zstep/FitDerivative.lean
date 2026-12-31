module

public import Phi44.Defs.S8b.BareDerivative
import Phi44.Proofs.S8b.Zstep.Implicit
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Differentiating the fitted and mass equations (paper lines 2215–2218) -/

open Filter
open scoped Topology

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N] {m : ℕ}

/-- The shape defect kills the mass part, even before imposing the fitted
equation. -/
public theorem zstep_shapeDefect_eq_remainder {ν t : ℝ} (Hdot : TorusField N → ℝ) :
    shapeDefect b m N ν t (refAvgHessian b m N ν t Hdot) =
      secondMoment (fun x y => refAvgHessian b m N ν t Hdot x y -
        zCirc b m N ν t Hdot * refInvDerivT b m N ν t x y) := by
  let A := refAvgHessian b m N ν t Hdot
  let K := refInvDerivT b m N ν t
  let z := zCirc b m N ν t Hdot
  have hz : z = matrixTotal A / matrixTotal K := rfl
  change secondMoment A - matrixTotal A * secondMoment K / matrixTotal K =
    secondMoment (fun x y => A x y - z * K x y)
  have he : secondMoment (fun x y => A x y - z * K x y) =
      secondMoment A - z * secondMoment K := by
    simp only [secondMoment, mul_sub, Finset.sum_sub_distrib, mul_left_comm (firstCoordSq _) z,
      ← Finset.mul_sum]
  rw [he, hz]
  ring

/-- At fixed stiffness only the Hessian average varies in the bare mass. -/
public theorem zstep_hasDerivAt_coordPsi_mass
    {t v l : ℝ} {H : ℝ → TorusField N → ℝ} {A : Matrix (TorusSite N) (TorusSite N) ℝ}
    (havg : ∀ x y, HasDerivAt (fun u => refAvgHessian b m N v t (H u) x y)
      (((b : ℝ) ^ m) ^ 2 * A x y) l) :
    HasDerivAt (fun u => coordPsi b m N t (H u) v)
      (((b : ℝ) ^ m) ^ 2 * shapeDefect b m N v t A) l := by
  let B (u : ℝ) := coordB b m N t (H u) v
  let L := ((b : ℝ) ^ m) ^ 2
  let K := refInvDerivT b m N v t
  have hB (x y : TorusSite N) : HasDerivAt (fun u => B u x y) (L * A x y) l :=
    (havg x y).sub_const _
  have htotal : HasDerivAt (fun u => matrixTotal (B u)) (L * matrixTotal A) l := by
    unfold matrixTotal
    rw [Finset.mul_sum]
    exact (HasDerivAt.sum (u := Finset.univ) (fun y _ => hB 0 y)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => by simp only [Finset.sum_apply])
  have hmom : HasDerivAt (fun u => secondMoment (B u)) (L * secondMoment A) l := by
    unfold secondMoment
    rw [Finset.mul_sum]
    apply (show HasDerivAt (∑ y, fun u => firstCoordSq y * B u 0 y) _ l from ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => by simp only [Finset.sum_apply])
    exact HasDerivAt.sum fun y _ => by
      simpa only [mul_left_comm] using (hB 0 y).const_mul (firstCoordSq y)
  have he := hmom.sub ((htotal.mul_const (secondMoment K)).div_const (matrixTotal K))
  change HasDerivAt (fun u => coordPsi b m N t (H u) v) _ l at he
  convert he using 1
  unfold shapeDefect K L
  ring

/-- The implicit derivative identity for the stiffness, in the scaling of the
bare derivative. -/
public theorem zstep_fitted_stiffness_identity
    {t l d : ℝ} {ν : ℝ → ℝ} {H : ℝ → TorusField N → ℝ}
    (hν : DifferentiableAt ℝ ν l)
    (hfit : ∀ᶠ u in 𝓝 l, coordPsi b m N t (H u) (ν u) = 0)
    (hjoint : DifferentiableAt ℝ (fun p : ℝ × ℝ => coordPsi b m N t (H p.1) p.2) (l, ν l))
    (hstiff : HasDerivAt (coordPsi b m N t (H l)) d (ν l))
    (havg : ∀ x y, HasDerivAt (fun u => refAvgHessian b m N (ν l) t (H u) x y)
      (((b : ℝ) ^ m) ^ 2 * refAvgHessian b m N (ν l) t (bareDeriv b m H l) x y) l) :
    shapeDefect b m N (ν l) t (refAvgHessian b m N (ν l) t (bareDeriv b m H l)) +
      d * (((b : ℝ) ^ m)⁻¹ ^ 2 * deriv ν l) = 0 := by
  have hmass := zstep_hasDerivAt_coordPsi_mass havg
  have h := zstep_hasDerivAt_graph hjoint hν.hasDerivAt hmass hstiff
  have hzero : HasDerivAt (fun u => coordPsi b m N t (H u) (ν u)) 0 l :=
    (hasDerivAt_const l (0 : ℝ)).congr_of_eventuallyEq hfit
  have he := h.unique hzero
  have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  have hbm : (b : ℝ) ^ m ≠ 0 := pow_ne_zero m hb.ne'
  field_simp
  simpa only [mul_assoc, mul_comm, mul_left_comm, mul_zero] using he

/-- The differentiated relative-mass equation, after taking the Gaussian total. -/
public theorem zstep_fitted_mass_identity
    {ν r : ℝ → ℝ} {H : ℝ → TorusField N → ℝ} {l t T I D : ℝ}
    (hν : DifferentiableAt ℝ ν l) (hr : DifferentiableAt ℝ r l)
    (hT : ∀ᶠ u in 𝓝 l, matrixTotal (refInvDerivT b m N (ν u) t) = T)
    (hI : ∀ᶠ u in 𝓝 l, matrixTotal (refCov b m N (ν u) t)⁻¹ = I)
    (hfit : ∀ᶠ u in 𝓝 l, ν u * r u * matrixTotal (refInvDerivT b m N (ν u) t) =
      matrixTotal (coordB b m N t (H u) (ν u)))
    (hpos : T ≠ 0)
    (hjoint : DifferentiableAt ℝ
      (fun p : ℝ × ℝ => matrixTotal (refAvgHessian b m N p.2 t (H p.1))) (l, ν l))
    (havg : HasDerivAt (fun u => matrixTotal (refAvgHessian b m N (ν l) t (H u)))
      (((b : ℝ) ^ m) ^ 2 * matrixTotal (refAvgHessian b m N (ν l) t (bareDeriv b m H l))) l)
    (hstiff : HasDerivAt (fun v => matrixTotal (refAvgHessian b m N v t (H l))) D (ν l)) :
    zCoord b m ν r l - zCirc b m N (ν l) t (bareDeriv b m H l) =
      (((b : ℝ) ^ m)⁻¹ ^ 2 * deriv ν l) * D / T := by
  have heq : (fun u => matrixTotal (refAvgHessian b m N (ν u) t (H u))) =ᶠ[𝓝 l]
      (fun u => ν u * r u * T + I) := by
    filter_upwards [hfit, hT, hI] with u hu ht hi
    rw [ht] at hu
    have hB : matrixTotal (coordB b m N t (H u) (ν u)) =
        matrixTotal (refAvgHessian b m N (ν u) t (H u)) -
          matrixTotal (refCov b m N (ν u) t)⁻¹ := by
      simp only [coordB, matrixTotal, Matrix.sub_apply, Finset.sum_sub_distrib]
    rw [hB, hi] at hu
    exact (eq_sub_iff_add_eq.mp hu).symm
  have hcoord : HasDerivAt (fun u => ν u * r u * T + I)
      (deriv (fun u => ν u * r u) l * T) l :=
    (((hν.mul hr).hasDerivAt).mul_const T).add_const I
  have h := zstep_hasDerivAt_graph hjoint hν.hasDerivAt havg hstiff
  have hlin := hcoord.unique (h.congr_of_eventuallyEq heq.symm)
  have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  have hbm : (b : ℝ) ^ m ≠ 0 := pow_ne_zero m hb.ne'
  rw [zCoord, zCirc, hT.self_of_nhds]
  field_simp
  linear_combination hlin

end Phi44.Proofs
