module

public import SigmaModel.Defs.Obs.Tangent
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Continuity of finite covariance windows (L7073). -/

public section

namespace SigmaModel.WeightLaw

open Matrix
open scoped Matrix Matrix.Norms.Elementwise

variable {V : Type} [DecidableEq V]

/-- A window inverse depends continuously on the common finite precision matrix at every
positive definite precision. -/
theorem windowInv_continuousAt (E : Finset V) (d : V → V → ℝ) (r : ℝ)
    (A : Matrix E E ℝ) (hA : A.PosDef) (x y : E) :
    ContinuousAt (fun M : Matrix E E ℝ =>
      windowInv (fun a b => if ha : a ∈ E then
        if hb : b ∈ E then M ⟨a,ha⟩ ⟨b,hb⟩ else 0 else 0) d E r 0 x y) A := by
  classical
  by_cases h : (x : V) ∈ window d E r y ∧ (y : V) ∈ window d E r y
  · let W := window d E r y
    let e : W → E := fun a => ⟨a, (Finset.mem_filter.mp a.property).1⟩
    have he : Function.Injective e := fun a b hab =>
      Subtype.ext (congrArg (fun a : E => (a : V)) hab)
    have hcont : Continuous (fun M : Matrix E E ℝ => M.submatrix e e) :=
      continuous_matrix fun i j => (continuous_apply (e j)).comp (continuous_apply (e i))
    have hpos : (A.submatrix e e).PosDef := hA.submatrix he
    have hi : ContinuousAt (fun M : Matrix W W ℝ => M⁻¹) (A.submatrix e e) := by
      apply continuousAt_matrix_inv
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hpos.det_pos.ne'
    have hh : (fun M : Matrix E E ℝ =>
        windowInv (fun a b => if ha : a ∈ E then
          if hb : b ∈ E then M ⟨a,ha⟩ ⟨b,hb⟩ else 0 else 0) d E r 0 x y) =
        fun M => (M.submatrix e e)⁻¹ ⟨x,h.1⟩ ⟨y,h.2⟩ := by
      funext M
      rw [windowInv, dite_eq_left h]
      have hmat : (Matrix.of fun a b : W =>
          (if ha : (a : V) ∈ E then if hb : (b : V) ∈ E then M ⟨a,ha⟩ ⟨b,hb⟩
            else 0 else 0) + if a = b then (0 : ℝ) else 0) = M.submatrix e e := by
        ext a b
        have ha : (a : V) ∈ E := (Finset.mem_filter.mp a.property).1
        have hb : (b : V) ∈ E := (Finset.mem_filter.mp b.property).1
        simp [ha,hb,e]
      rw [hmat]
    rw [hh]
    have hc : ContinuousAt (fun M : Matrix E E ℝ => (M.submatrix e e)⁻¹) A :=
      hi.comp (f := fun M : Matrix E E ℝ => M.submatrix e e) hcont.continuousAt
    have hev : Continuous (fun M : Matrix W W ℝ => M ⟨x,h.1⟩ ⟨y,h.2⟩) :=
      (continuous_apply (⟨y,h.2⟩ : W)).comp (continuous_apply (⟨x,h.1⟩ : W))
    exact hev.continuousAt.comp (f := fun M : Matrix E E ℝ => (M.submatrix e e)⁻¹) hc
  · simpa only [windowInv, dite_eq_right h] using
      (continuousAt_const (y := (0 : ℝ)) (x := A))

/-- Symmetrizing the columns of the window inverses preserves continuity. -/
theorem windowCov_continuousAt (E : Finset V) (d : V → V → ℝ) (r : ℝ)
    (A : Matrix E E ℝ) (hA : A.PosDef) :
    ContinuousAt (fun M : Matrix E E ℝ => (fun x y : E =>
      windowCov (fun a b => if ha : a ∈ E then
        if hb : b ∈ E then M ⟨a,ha⟩ ⟨b,hb⟩ else 0 else 0) d E r 0 x y :
        Matrix E E ℝ)) A := by
  apply continuousAt_pi.mpr
  intro x
  apply continuousAt_pi.mpr
  intro y
  unfold windowCov
  exact ((windowInv_continuousAt E d r A hA x y).add
    (windowInv_continuousAt E d r A hA y x)).div_const 2

/-- The positive-semidefinite cone is closed in finite matrix coordinates. -/
theorem isClosed_posSemidef {ι : Type} [Fintype ι] :
    IsClosed {A : Matrix ι ι ℝ | A.PosSemidef} := by
  have hh : IsClosed {A : Matrix ι ι ℝ | A.IsHermitian} := by
    change IsClosed {A : Matrix ι ι ℝ | Aᴴ = A}
    apply isClosed_eq _ continuous_id
    apply continuous_matrix
    intro i j
    change Continuous (fun A : Matrix ι ι ℝ => A j i)
    exact (continuous_apply i).comp
      (continuous_apply j : Continuous (fun A : Matrix ι ι ℝ => A j))
  have hq (x : ι → ℝ) :
      IsClosed {A : Matrix ι ι ℝ | 0 ≤ star x ⬝ᵥ (A *ᵥ x)} := by
    apply isClosed_le continuous_const
    unfold dotProduct Matrix.mulVec
    fun_prop
  have he : {A : Matrix ι ι ℝ | A.PosSemidef} =
      {A : Matrix ι ι ℝ | A.IsHermitian} ∩
        ⋂ x : ι → ℝ, {A : Matrix ι ι ℝ | 0 ≤ star x ⬝ᵥ (A *ᵥ x)} := by
    ext A
    simp [Matrix.posSemidef_iff_dotProduct_mulVec]
  rw [he]
  exact hh.inter (isClosed_iInter hq)

/-- Uniform continuity of the covariance matrix throughout a bounded spectral class. -/
theorem windowCov_uniform (E : Finset V) (d : V → V → ℝ) (r γ K : ℝ)
    (hγ : 0 < γ) :
    ∀ η > 0, ∃ t > 0, ∀ A A' : Matrix E E ℝ,
      ‖A‖ ≤ K → ‖A'‖ ≤ K → (A - γ • (1 : Matrix E E ℝ)).PosSemidef →
      (A' - γ • (1 : Matrix E E ℝ)).PosSemidef → ‖A - A'‖ < t →
      ‖(fun x y : E => windowCov
        (fun a b => if ha : a ∈ E then if hb : b ∈ E then A ⟨a,ha⟩ ⟨b,hb⟩
          else 0 else 0) d E r 0 x y : Matrix E E ℝ) -
        (fun x y : E => windowCov
        (fun a b => if ha : a ∈ E then if hb : b ∈ E then A' ⟨a,ha⟩ ⟨b,hb⟩
          else 0 else 0) d E r 0 x y : Matrix E E ℝ)‖ < η := by
  classical
  let S : Set (Matrix E E ℝ) := {A | (A - γ • (1 : Matrix E E ℝ)).PosSemidef}
  have hS : IsClosed S := isClosed_posSemidef.preimage (continuous_id.sub continuous_const)
  let P := Metric.closedBall (0 : Matrix E E ℝ) K ∩ S
  have hP : IsCompact P := (isCompact_closedBall _ _).inter_right hS
  let F : Matrix E E ℝ → Matrix E E ℝ := fun M x y =>
    windowCov (fun a b => if ha : a ∈ E then
      if hb : b ∈ E then M ⟨a,ha⟩ ⟨b,hb⟩ else 0 else 0) d E r 0 x y
  have hF : ContinuousOn F P := by
    intro A hA
    have hpos : A.PosDef := by
      have h := (Matrix.PosDef.one (n := E) (R := ℝ)).smul hγ
      have hh := h.add_posSemidef hA.2
      convert hh using 1
      abel
    exact (windowCov_continuousAt E d r A hpos).continuousWithinAt
  intro η hη
  obtain ⟨t, ht, h⟩ := Metric.uniformContinuousOn_iff.mp
    (hP.uniformContinuousOn_of_continuous hF) η hη
  refine ⟨t, ht, fun A A' hA hA' hpos hpos' hnear => ?_⟩
  have h₁ : A ∈ P := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hA, hpos⟩
  have h₂ : A' ∈ P := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hA', hpos'⟩
  have hh := h A h₁ A' h₂ (by simpa only [dist_eq_norm] using hnear)
  rw [dist_eq_norm] at hh
  exact hh

end SigmaModel.WeightLaw


