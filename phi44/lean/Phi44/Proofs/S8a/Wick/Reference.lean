module

public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.Foundations.S7.ReferenceCompose
public import Phi44.Statements.Foundations.S7.ReferenceChain
public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Proofs.S8a.Wick.Vertices
import Phi44.Proofs.S8a.Interp.Reference
import Phi44.Proofs.S8b.Coef.ReverseStep
import Mathlib.Tactic.Ring

/-! Identify the Gaussian variables and the two vertices of paper lines 1911–1913. -/

open Finset Matrix MeasureTheory ProbabilityTheory

namespace Phi44.Proofs.StepWick

variable {b N : ℕ} [NeZero b] [NeZero N] {m : ℕ} {ν t : ℝ}

/-- The fine profile with its row index transported to the common level-zero torus. -/
@[expose] public noncomputable def fineProfile (b m N : ℕ) [NeZero b] [NeZero N] (ν t : ℝ) :=
  (condMean b 0 m (b * N) ν t).submatrix (siteCast (levelZero_side_eq b m N)).symm id

private theorem condMean_side_cast {D E : ℕ} [NeZero D] [NeZero E] (h : D = E)
    (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ) (x : TorusSite (b ^ (m - 0) * D)) (y : TorusSite D) :
    condMean b 0 m D ν t x y = condMean b 0 m E ν t
      (siteCast (congrArg (fun N => b ^ (m - 0) * N) h) x) (siteCast h y) := by
  subst E
  rfl

private theorem siteCast_symm_trans {D E F : ℕ} (h : D = E) (h' : D = F)
    (x : TorusSite D) :
    siteCast (h.symm.trans h') (siteCast h x) = siteCast h' x := by
  subst E F
  rfl

/-- Composition of the reference profiles at an adjacent step. -/
public theorem compose_profile (h : ReferenceChain.compose.Stmt) (ho : Odd b) (hν : 0 < ν) (ht : 0 < t) :
    condMean b 0 (m + 1) N ν ((b : ℝ) ^ 2 * t) = fineProfile b m N ν t * refJ b m N ν t := by
  let t' := (b : ℝ) ^ 2 * t
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne b
  have ht' : 0 < t' := mul_pos (sq_pos_of_ne_zero hb') ht
  ext x y
  have hh := (h b ho N ν t' hν ht').1 0 m (m + 1) (Nat.zero_le m) m.le_succ x y
  simp only [show m + 1 - m = 1 by omega, pow_one,
    show t' / (b : ℝ) ^ 2 = t by dsimp [t']; field_simp] at hh
  rw [hh, Matrix.mul_apply]
  have hside : b ^ (m + 1 - m) * N = b * N := by
    rw [show m + 1 - m = 1 by omega, pow_one]
  refine Fintype.sum_equiv (siteCast hside) _ _ fun z => ?_
  have hlink := (h b ho N ν t hν ht).2.2 m (siteCast hside z) y
  rw [hlink]
  have hz : (siteCast (by simp : b * N = b ^ (m + 1 - m) * N)) (siteCast hside z) = z :=
    (siteCast hside).symm_apply_apply z
  rw [hz, condMean_side_cast hside]
  congr 2
  exact siteCast_symm_trans
    ((levelZero_side_eq b m N).symm.trans (congrArg (fun S => b ^ (m - 0) * S) hside.symm))
    (levelZero_side_eq b m N).symm x

public theorem covariance_split (h2 : ReferenceChain.Stmt) (h3 : ReferenceChain.compose.Stmt)
    (ho : Odd b) (hν : 0 < ν) (ht : 0 < t) :
    let U := fineProfile b m N ν t
    let A := levelZeroCov b (m + 1) N ν ((b : ℝ) ^ 2 * t)
    let e := (siteCast (levelZero_side_eq b m N)).symm
    (levelZeroCov b m (b * N) ν t).submatrix e e = A + U * refGamma b m N ν t * Uᵀ := by
  intro U A e
  have ⟨hnext, hprev⟩ := coef_covariance_reverse h2 h3 b ho N m ν t hν ht
  change _ = U * _ * Uᵀ at hnext hprev
  change A = _ at hnext
  rw [hprev, hnext, Matrix.mul_sub, Matrix.sub_mul, sub_add_cancel]

public theorem gamma_posDef (hC : (refCov b m (b * N) ν t).PosDef) :
    (refGamma b m N ν t).PosDef := by
  unfold refGamma
  exact (hC.inv.add_posSemidef (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (blockAvg b N))).inv

public theorem posterior_map (hquad : GibbsLaw.quadratic.Stmt)
    (hC : (refCov b m (b * N) ν t).PosDef) (p : TorusField N) :
    conditionalLaw b (refQuad b m (b * N) ν t) p =
      (centered (refGamma b m N ν t)).map (fun z => refJ b m N ν t *ᵥ p + z) :=
  interp_reference_law hquad hC p

public theorem posterior_density (hquad : GibbsLaw.quadratic.Stmt)
    (hC : (refCov b m (b * N) ν t).PosDef) (p : TorusField N) :
    HasGibbsDensity (conditionalPotential b (refQuad b m (b * N) ν t) p) := by
  let T := blockAvg b N
  let P := (refCov b m (b * N) ν t)⁻¹
  let B := P + Tᵀ * T
  have hB : B.PosDef := hC.inv.add_posSemidef (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self T)
  have he (z : TorusField (b * N)) :
      conditionalPotential b (refQuad b m (b * N) ν t) p z =
      (1 / 2 * (z ⬝ᵥ (B *ᵥ z)) - (Tᵀ *ᵥ p) ⬝ᵥ z) + 1 / 2 * (p ⬝ᵥ p) := by
    change 1 / 2 * (z ⬝ᵥ (P *ᵥ z)) + 1 / 2 * ∑ y, ((T *ᵥ z) y - p y) ^ 2 = _
    rw [show B = P + Tᵀ * T from rfl, Matrix.add_mulVec, dotProduct_add,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
      dotProduct_comm (Tᵀ *ᵥ p) z, Matrix.dotProduct_transpose_mulVec]
    have hs : (∑ y, ((T *ᵥ z) y - p y) ^ 2) =
        (T *ᵥ z) ⬝ᵥ (T *ᵥ z) - 2 * (p ⬝ᵥ (T *ᵥ z)) + p ⬝ᵥ p := by
      simp only [dotProduct, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [hs]
    ring
  refine (hasGibbsDensity_iff_integrable _).mpr ?_
  simp only [he, neg_add, Real.exp_add]
  exact (hquad _ B (Tᵀ *ᵥ p) hB).1.1.mul_const _

/-- The factor on the quadratic Wick vertex in paper line 1913. -/
@[expose] public noncomputable def quadraticScale (b m : ℕ) : ℝ := ((((b : ℝ) ^ m) ^ 2)⁻¹) / 2

public theorem massQuad_as_squares (hM : ∀ x y : TorusSite N,
    HasDerivAt (fun s => (refCov b m N ν s)⁻¹ x y)
      ((((b : ℝ) ^ m) ^ 2)⁻¹ * ((condMean b 0 m N ν t)ᵀ * condMean b 0 m N ν t) x y) t)
    (z : TorusField N) :
    massQuad b m N ν t z = quadraticScale b m *
      ∑ x, row (condMean b 0 m N ν t x) z ^ 2 := by
  let J := condMean b 0 m N ν t
  have hD : refInvDerivT b m N ν t = (((b : ℝ) ^ m) ^ 2)⁻¹ • (Jᵀ * J) := by
    ext x y
    exact (hM x y).deriv
  simp only [massQuad, hD, smul_mulVec, dotProduct_smul,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, quadraticScale, smul_eq_mul]
  simp only [dotProduct, row_apply, Matrix.mulVec, pow_two, J]
  ring

public theorem massQuad_as_vertex (hM : ∀ x y : TorusSite N,
    HasDerivAt (fun s => (refCov b m N ν s)⁻¹ x y)
      ((((b : ℝ) ^ m) ^ 2)⁻¹ * ((condMean b 0 m N ν t)ᵀ * condMean b 0 m N ν t) x y) t) :
    massQuad b m N ν t = fun z =>
      quadraticScale b m * vertex 2 (condMean b 0 m N ν t) (levelZeroCov b m N ν t) z +
      quadraticScale b m * ∑ x, levelZeroCov b m N ν t x x := by
  funext z
  simp only [massQuad_as_squares hM, vertex, hermite_two, sum_sub_distrib]
  ring

public theorem quartic_as_vertex (g : ℝ) :
    quarticPart b m N ν t g = fun z =>
      (ν ^ 2 * g / 4) * vertex 4 (condMean b 0 m N ν t) (levelZeroCov b m N ν t) z -
      (ν ^ 2 * g / 4) * ∑ x, 3 * levelZeroCov b m N ν t x x ^ 2 := by
  funext z
  simp only [quarticPart, vertex, hermite_four, sum_add_distrib, ← mul_sub]
  congr 1
  rw [add_sub_cancel_right]
  simp only [row_apply, Matrix.mulVec]

public theorem vertex_fine_cast (n : ℕ) (z : TorusField (b * N)) :
    vertex n (condMean b 0 m (b * N) ν t) (levelZeroCov b m (b * N) ν t) z =
      vertex n (fineProfile b m N ν t)
        ((levelZeroCov b m (b * N) ν t).submatrix (siteCast (levelZero_side_eq b m N)).symm
          (siteCast (levelZero_side_eq b m N)).symm) z := by
  unfold vertex
  exact Fintype.sum_equiv (siteCast (levelZero_side_eq b m N)) _ _ fun x => by
    simp only [row_apply, dotProduct, fineProfile, submatrix_apply, Equiv.symm_apply_apply, id_eq]

end Phi44.Proofs.StepWick
