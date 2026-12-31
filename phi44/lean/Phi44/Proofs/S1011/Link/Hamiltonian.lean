module

public import Phi44.Statements.S1011.OneLink
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Hamiltonian equations for the link

For a symmetric covariance square root `L` and canonical momentum `p`, use
`x' = Lp` and `p' = -L ∇W(x)`, where `W` is the link energy at the fixed
mean. These equations preserve `W(x) + |p|²/2`. When `LL = S`, the velocity
equation is `(Lp)' = -(x-a) - S ∇V(x)`.
-/

public section

open Set Matrix
open scoped Matrix ContDiff

namespace Phi44.Proofs.Link

variable {X : Type*} [Fintype X]

/-- Matrix multiplication acting on the configuration space with its product norm. -/
noncomputable def mulVecCLM (M : Matrix X X ℝ) : (X → ℝ) →L[ℝ] (X → ℝ) :=
  ContinuousLinearMap.pi fun i => ∑ j, M i j • ContinuousLinearMap.proj j

@[simp] theorem mulVecCLM_apply (M : Matrix X X ℝ) (x : X → ℝ) :
    mulVecCLM M x = M *ᵥ x := by
  ext i
  simp only [mulVecCLM, ContinuousLinearMap.pi_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, Matrix.mulVec, dotProduct]

/-- The derivative of a quadratic energy along a differentiable configuration path. -/
theorem hasDerivAt_quadratic {M : Matrix X X ℝ} (hM : M.IsSymm)
    {x : ℝ → X → ℝ} {d : X → ℝ} {t : ℝ} (hx : HasDerivAt x d t) :
    HasDerivAt (fun s => (1 / 2) * (x s ⬝ᵥ (M *ᵥ x s))) (d ⬝ᵥ (M *ᵥ x t)) t := by
  have hm : HasDerivAt (fun s => M *ᵥ x s) (M *ᵥ d) t := by
    simpa only [Function.comp_def, mulVecCLM_apply] using (mulVecCLM M).hasFDerivAt.comp_hasDerivAt t hx
  have hh := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((hasDerivAt_pi.mp hx) i).mul ((hasDerivAt_pi.mp hm) i)).const_mul (1 / 2 : ℝ)
  have he : x t ⬝ᵥ (M *ᵥ d) = d ⬝ᵥ (M *ᵥ x t) := hM.dotProduct_mulVec_comm
  change HasDerivAt (fun s => (1 / 2) * (x s ⬝ᵥ (M *ᵥ x s)))
    ((1 / 2) * ∑ i, (d i * (M *ᵥ x t) i + x t i * (M *ᵥ d) i)) t at hh
  rw [Finset.sum_add_distrib] at hh
  change HasDerivAt _ ((1 / 2) * (d ⬝ᵥ (M *ᵥ x t) + x t ⬝ᵥ (M *ᵥ d))) t at hh
  rw [he] at hh
  convert hh using 1
  ring

variable [DecidableEq X]

/-- The coordinate gradient used by the statement. -/
@[expose] noncomputable def coordinateGradient (W : (X → ℝ) → ℝ) (x : X → ℝ) : X → ℝ :=
  fun i => sitePartial i W x

/-- Chain rule along an arbitrary configuration curve written with the coordinate gradient. -/
theorem hasDerivAt_along {W : (X → ℝ) → ℝ} {x : ℝ → X → ℝ} {d : X → ℝ} {t : ℝ}
    (hW : DifferentiableAt ℝ W (x t)) (hx : HasDerivAt x d t) :
    HasDerivAt (fun s => W (x s)) (d ⬝ᵥ coordinateGradient W (x t)) t := by
  have h := hW.hasFDerivAt.comp_hasDerivAt t hx
  have he : fderiv ℝ W (x t) d = d ⬝ᵥ coordinateGradient W (x t) := by
    calc
      _ = fderiv ℝ W (x t) (∑ i, d i • (Pi.single i (1 : ℝ) : X → ℝ)) :=
        congrArg (fderiv ℝ W (x t)) (pi_eq_sum_univ' d)
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, sitePartial, dotProduct, coordinateGradient]
  rw [he] at h
  exact h

/-- Smooth potentials give locally Lipschitz coordinate forces. -/
theorem contDiff_coordinateGradient {W : (X → ℝ) → ℝ} (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ 1 (coordinateGradient W) := by
  apply contDiff_pi.mpr
  intro i
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp
    (hW.fderiv_right (m := 1) (by simp))

/-- The total Hamiltonian is constant along a solution of the canonical equations. -/
theorem hasDerivAt_hamiltonian_zero {W : (X → ℝ) → ℝ} {L : Matrix X X ℝ}
    (hL : L.IsSymm) {x p : ℝ → X → ℝ} {t : ℝ}
    (hW : DifferentiableAt ℝ W (x t))
    (hx : HasDerivAt x (L *ᵥ p t) t)
    (hp : HasDerivAt p (-(L *ᵥ coordinateGradient W (x t))) t) :
    HasDerivAt (fun s => W (x s) + (∑ i, p s i ^ 2) / 2) 0 t := by
  have h₁ := hasDerivAt_along hW hx
  have h₂ := hasDerivAt_quadratic (M := (1 : Matrix X X ℝ)) isSymm_one hp
  simp only [one_mulVec, neg_dotProduct] at h₂
  have h := h₁.add h₂
  have hz : (L *ᵥ p t) ⬝ᵥ coordinateGradient W (x t) =
      (L *ᵥ coordinateGradient W (x t)) ⬝ᵥ p t := by
    rw [dotProduct_comm (L *ᵥ p t), dotProduct_comm (L *ᵥ coordinateGradient W (x t))]
    exact hL.dotProduct_mulVec_comm
  rw [hz, add_neg_cancel] at h
  convert h using 1
  funext s
  change W (x s) + (∑ i, p s i ^ 2) / 2 = W (x s) + (1 / 2) * (p s ⬝ᵥ p s)
  unfold dotProduct
  simp only [← pow_two]
  ring

/-- The gradient of the quadratic term in the link energy is the centred
configuration acted on by the inverse covariance. -/
theorem coordinateGradient_linkEnergy (S : Matrix X X ℝ) (hS : S.IsHermitian)
    (V : (X → ℝ) → ℝ) (a x : X → ℝ) (hV : DifferentiableAt ℝ V x) :
    coordinateGradient (fun φ => (1 / 2) * ((φ - a) ⬝ᵥ (S⁻¹ *ᵥ (φ - a))) + V φ) x =
      S⁻¹ *ᵥ (x - a) + coordinateGradient V x := by
  ext i
  let d : X → ℝ := Pi.single i 1
  let φ : ℝ → X → ℝ := fun t => x + t • d
  have hd : HasDerivAt φ d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x
  have h₁ := hasDerivAt_quadratic (M := S⁻¹) hS.inv.isSymm (hd.sub_const a)
  have he : φ 0 = x := by simp [φ]
  have hV' : DifferentiableAt ℝ V (φ 0) := he ▸ hV
  have h₂ := hV'.hasFDerivAt.comp_hasDerivAt 0 hd
  rw [he] at h₂
  rw [he] at h₁
  -- Differentiate the energy along the i-th basis line and identify its partial.
  have hdif : DifferentiableAt ℝ
      (fun z => (1 / 2) * ((z - a) ⬝ᵥ (S⁻¹ *ᵥ (z - a))) + V z) x := by
    have hq : Differentiable ℝ (fun z : X → ℝ =>
        (1 / 2) * ((z - a) ⬝ᵥ (S⁻¹ *ᵥ (z - a)))) := by
      simp only [dotProduct, ← mulVecCLM_apply]
      fun_prop
    exact (hq x).add hV
  have hdif' : DifferentiableAt ℝ _ (φ 0) := he ▸ hdif
  have h₃ := hdif'.hasFDerivAt.comp_hasDerivAt 0 hd
  rw [he] at h₃
  have h := h₃.unique (h₁.add h₂)
  simpa only [coordinateGradient, sitePartial, d, Pi.add_apply, single_dotProduct, one_mul] using h

/-- The canonical momentum equation gives the forced unit oscillator in the
original field coordinates when the preconditioner squares to the covariance. -/
theorem hasDerivAt_velocity {S L : Matrix X X ℝ} (hS : S.PosDef) (hL : L * L = S)
    {V : (X → ℝ) → ℝ} {a : X → ℝ} {x p : ℝ → X → ℝ} {t : ℝ}
    (hV : DifferentiableAt ℝ V (x t))
    (hp : HasDerivAt p (-(L *ᵥ coordinateGradient
      (fun φ => (1 / 2) * ((φ - a) ⬝ᵥ (S⁻¹ *ᵥ (φ - a))) + V φ) (x t))) t) :
    HasDerivAt (fun s => L *ᵥ p s) (-(x t - a) - S *ᵥ coordinateGradient V (x t)) t := by
  have h := (mulVecCLM L).hasFDerivAt.comp_hasDerivAt t hp
  have hforce :
      mulVecCLM L (-(L *ᵥ coordinateGradient
        (fun φ => (1 / 2) * ((φ - a) ⬝ᵥ (S⁻¹ *ᵥ (φ - a))) + V φ) (x t))) =
        -(x t - a) - S *ᵥ coordinateGradient V (x t) := by
    rw [mulVecCLM_apply, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hL,
      coordinateGradient_linkEnergy S hS.isHermitian V a (x t) hV, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne'),
      Matrix.one_mulVec, neg_add_rev]
    abel
  simpa only [Function.comp_def, hforce, mulVecCLM_apply] using h

end Phi44.Proofs.Link
