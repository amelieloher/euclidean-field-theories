module

public import Phi44.Defs.S8b.BareDerivative
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
For a joint smooth family, the bare-mass derivative commutes with the
field derivative entries. This identifies the integrand in the
differentiated averages of paper lines 2419–2423.
-/

open Filter
open scoped ContDiff

namespace Phi44.Proofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem direction_swap {G : E → ℝ} (hG : ContDiff ℝ ∞ G) (x v w : E) :
    fderiv ℝ (fun y => fderiv ℝ G y v) x w = fderiv ℝ (fun y => fderiv ℝ G y w) x v := by
  let L (a : E) := ContinuousLinearMap.apply ℝ ℝ a
  have he (a : E) : fderiv ℝ (fun y => fderiv ℝ G y a) x = (L a).comp (fderiv ℝ (fderiv ℝ G) x) :=
    ((L a).hasFDerivAt.comp x
      (((hG.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt)).fderiv
  rw [he, he]
  exact (hG.contDiffAt.isSymmSndFDerivAt (by simp)) w v

private theorem dir_iterated_comm {H : E → ℝ} (hH : ContDiff ℝ ∞ H) (v : E)
    (k : ℕ) (d : Fin k → E) (x : E) :
    fderiv ℝ (fun y => iteratedFDeriv ℝ k H y d) x v =
      iteratedFDeriv ℝ k (fun y => fderiv ℝ H y v) x d := by
  induction k generalizing x with
  | zero => simp only [iteratedFDeriv_zero_apply]
  | succ k ih =>
    let z := Fin.tail d
    let G (y : E) := iteratedFDeriv ℝ k H y z
    have hG : ContDiff ℝ ∞ G :=
      (ContinuousMultilinearMap.apply ℝ _ ℝ z).contDiff.comp
        (hH.iteratedFDeriv_right (m := ∞) (by simp))
    have hR : ContDiff ℝ ∞ (fun y => fderiv ℝ H y v) :=
      (hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hL (y : E) : iteratedFDeriv ℝ (k + 1) H y d = fderiv ℝ G y (d 0) :=
      DifferentiableAt.iteratedFDeriv_succ_apply_left'
        (hH.differentiable_iteratedFDeriv (m := k) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) y)
    simp_rw [hL]
    rw [direction_swap hG, DifferentiableAt.iteratedFDeriv_succ_apply_left'
      (hR.differentiable_iteratedFDeriv (m := k) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) x)]
    have hh : (fun y => fderiv ℝ G y v) =
        (fun y => iteratedFDeriv ℝ k (fun y => fderiv ℝ H y v) y (Fin.tail d)) :=
      funext (fun y => ih z y)
    rw [hh]

private theorem entry_slice {N : ℕ} [NeZero N] (H : ℝ × TorusField N → ℝ)
    (hH : ContDiff ℝ ∞ H) (k : ℕ) (xs : Fin k → TorusSite N) (l : ℝ) (u : TorusField N) :
    derivEntry k (fun v => H (l, v)) u xs =
      iteratedFDeriv ℝ k H (l, u) (fun i => (0, Pi.single (xs i) 1)) := by
  let L := ContinuousLinearMap.inr ℝ ℝ (TorusField N)
  have he : (fun v => H (l, v)) = (fun z => H ((l, 0) + z)) ∘ L := by
    funext v
    simp [L]
  rw [derivEntry, he]
  rw [L.iteratedFDeriv_comp_right (by fun_prop) u (show k ≤ (∞ : ℕ∞ω) by simp)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
  simp [L]

/-- Field derivative entries of a jointly smooth family are jointly smooth. -/
public theorem flowDiff_entry_contDiff {N : ℕ} [NeZero N] {H : ℝ → TorusField N → ℝ}
    (hH : ContDiff ℝ ∞ (Function.uncurry H)) (k : ℕ) (xs : Fin k → TorusSite N) :
    ContDiff ℝ ∞ (fun p : ℝ × TorusField N => derivEntry k (H p.1) p.2 xs) := by
  have he (p : ℝ × TorusField N) : derivEntry k (H p.1) p.2 xs =
      iteratedFDeriv ℝ k (Function.uncurry H) p (fun i => (0, Pi.single (xs i) 1)) :=
    entry_slice (Function.uncurry H) hH k xs p.1 p.2
  simp_rw [he]
  exact (ContinuousMultilinearMap.apply ℝ _ ℝ (fun i => (0, Pi.single (xs i) 1))).contDiff.comp
    (hH.iteratedFDeriv_right (m := ∞) (by simp))

/-- The derivative in the bare mass of a field derivative entry is the
field derivative entry of the bare-mass derivative, with the rescaling
in line 2187 undone. -/
public theorem flowDiff_entry_hasDerivAt_mass {N b : ℕ} [NeZero N] [NeZero b]
    (m : ℕ) {H : ℝ → TorusField N → ℝ} (hH : ContDiff ℝ ∞ (Function.uncurry H))
    (k : ℕ) (xs : Fin k → TorusSite N) (mass : ℝ) (u : TorusField N) :
    HasDerivAt (fun l => derivEntry k (H l) u xs)
      (((b : ℝ) ^ m) ^ 2 * derivEntry k (bareDeriv b m H mass) u xs) mass := by
  let P := ℝ × TorusField N
  let G (p : P) := fderiv ℝ (Function.uncurry H) p (1, 0)
  let d : Fin k → P := fun i => (0, Pi.single (xs i) 1)
  have hG : ContDiff ℝ ∞ G := (hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hpath (l : ℝ) : HasDerivAt (fun a => (a, u)) (1, 0) l :=
    (hasDerivAt_id l).prodMk (hasDerivAt_const l u)
  have hmass (φ : TorusField N) : deriv (fun l => H l φ) mass = G (mass, φ) := by
    have hc : HasDerivAt (fun l => (l, φ)) (1, 0) mass :=
      (hasDerivAt_id mass).prodMk (hasDerivAt_const mass φ)
    exact (((hH.differentiable (by simp) (mass, φ)).hasFDerivAt).comp_hasDerivAt mass hc).deriv
  let A (p : P) := iteratedFDeriv ℝ k (Function.uncurry H) p d
  have hA : ContDiff ℝ ∞ A :=
    (ContinuousMultilinearMap.apply ℝ _ ℝ d).contDiff.comp
      (hH.iteratedFDeriv_right (m := ∞) (by simp))
  have hd := ((hA.differentiable (by simp) (mass, u)).hasFDerivAt).comp_hasDerivAt mass (hpath mass)
  have he (l : ℝ) : derivEntry k (H l) u xs = A (l, u) :=
    entry_slice (Function.uncurry H) hH k xs l u
  simp_rw [he]
  have hder := dir_iterated_comm hH (1, 0) k d (mass, u)
  rw [show fderiv ℝ A (mass, u) (1, 0) = iteratedFDeriv ℝ k G (mass, u) d from hder] at hd
  have hGs : ContDiffAt ℝ k (fun φ => G (mass, φ)) u :=
    ((hG.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)).contDiffAt
  have hb : ((b : ℝ) ^ m) ^ 2 ≠ 0 := by
    have hb' : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
    positivity
  have hscale : ((b : ℝ) ^ m) ^ 2 * (((b : ℝ) ^ m)⁻¹ ^ 2) = 1 := by
    simpa only [inv_pow] using mul_inv_cancel₀ hb
  have hbare : bareDeriv b m H mass = fun φ => (((b : ℝ) ^ m)⁻¹ ^ 2) • G (mass, φ) := by
    funext φ
    rw [bareDeriv, hmass, smul_eq_mul]
  rw [hbare, derivEntry, iteratedFDeriv_const_smul_apply' hGs, _root_.smul_apply, smul_eq_mul,
    ← mul_assoc, hscale, one_mul]
  change HasDerivAt _ (derivEntry k (fun φ => G (mass, φ)) u xs) mass
  rw [entry_slice G hG]
  exact hd

end Phi44.Proofs
