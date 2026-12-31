module

public import Phi44.Defs.P1.Continuum
public import Phi44.Proofs.P1.W2.WindowCoupling
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds

/-! A fixed compactly supported cutoff for the cubes in paper line 3368. -/

public noncomputable section

open MeasureTheory Set Matrix WithLp
open scoped ENNReal RealInnerProductSpace SchwartzMap

namespace Phi44.Proofs.W2

local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "X" => Fin 4 → ℝ
local notation "Orient" => Matrix.orthogonalGroup (Fin 4) ℝ

@[expose] def cubeOrientation (O : Orient) : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv :=
    { toLinearMap := Matrix.toEuclideanLin (O : Matrix (Fin 4) (Fin 4) ℝ)
      invFun := Matrix.toEuclideanLin (O : Matrix (Fin 4) (Fin 4) ℝ)ᵀ
      left_inv := fun x => by
        apply ofLp_injective
        change ((O : Matrix (Fin 4) (Fin 4) ℝ)ᵀ).mulVec ((O : Matrix (Fin 4) (Fin 4) ℝ).mulVec (ofLp x)) = _
        rw [mulVec_mulVec, (mem_orthogonalGroup_iff' (Fin 4) ℝ).mp O.property, one_mulVec]
      right_inv := fun x => by
        apply ofLp_injective
        change (O : Matrix (Fin 4) (Fin 4) ℝ).mulVec (((O : Matrix (Fin 4) (Fin 4) ℝ)ᵀ).mulVec (ofLp x)) = _
        rw [mulVec_mulVec, (mem_orthogonalGroup_iff (Fin 4) ℝ).mp O.property, one_mulVec] }
  norm_map' := by
    intro x
    let A := (O : Matrix (Fin 4) (Fin 4) ℝ)
    have h : ofLp x ⬝ᵥ ofLp x = (A.mulVec (ofLp x)) ⬝ᵥ (A.mulVec (ofLp x)) := by
      have hh := dotProduct_transpose_mulVec A (ofLp x) (A.mulVec (ofLp x))
      rw [mulVec_mulVec, (mem_orthogonalGroup_iff' (Fin 4) ℝ).mp O.property, one_mulVec] at hh
      exact hh
    change ‖(toLp 2 (A.mulVec (ofLp x)) : E)‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    apply congrArg Real.sqrt
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [dotProduct, ← pow_two] at h
    exact h.symm

/-- The cube in the statement has volume equal to the fourth power of
its side, uniformly over corners and orthogonal orientations. -/
theorem cube_volume_toReal (a : X) {L : ℝ} (hL : 0 < L) (O : Orient) :
    (volume (cube a L O)).toReal = L ^ 4 := by
  let c : X := fun _ => L
  let t := MeasurableEquiv.toLp 2 X
  let e : X ≃ᵐ X := t.trans ((cubeOrientation O).toHomeomorph.toMeasurableEquiv.trans
    (t.symm.trans (Homeomorph.addLeft a).toMeasurableEquiv))
  have ht := PiLp.volume_preserving_ofLp (Fin 4)
  have he : MeasurePreserving e volume volume := by
    exact ((measurePreserving_add_left (volume : Measure X) a).comp
      (ht.comp (cubeOrientation O).measurePreserving)).comp (ht.symm t.symm)
  have heval (x : X) : e x = a + (O : Matrix (Fin 4) (Fin 4) ℝ).mulVec x := by
    rfl
  have hc : e ⁻¹' cube a L O = Icc 0 c := by
    ext x
    constructor
    · rintro ⟨y, hy, hh⟩
      have hh' : e (L • y) = e x := by
        rw [heval, Matrix.mulVec_smul]
        exact hh
      have hxy := e.injective hh'
      subst x
      exact ⟨fun i => mul_nonneg hL.le (hy.1 i),
        fun i => mul_le_of_le_one_right hL.le (hy.2 i)⟩
    · intro hx
      let y : X := L⁻¹ • x
      have hy : y ∈ Icc 0 1 :=
        ⟨fun i => mul_nonneg (inv_nonneg.mpr hL.le) (hx.1 i),
          fun i => by
            change L⁻¹ * x i ≤ 1
            exact (inv_mul_le_iff₀ hL).2 (by rw [mul_one]; exact hx.2 i)⟩
      have hxy : L • y = x := by rw [show y = L⁻¹ • x from rfl, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
      change e x ∈ cube a L O
      exact ⟨y, hy, by rw [← hxy, heval, Matrix.mulVec_smul]⟩
  have hm : MeasurableSet (cube a L O) := by
    rw [← e.image_preimage (cube a L O), hc]
    exact e.measurableEmbedding.measurableSet_image' isClosed_Icc.measurableSet
  have hv := he.measure_preimage hm.nullMeasurableSet
  rw [hc] at hv
  rw [← hv, Real.volume_Icc_pi_toReal (show (0 : X) ≤ c from fun _ => hL.le)]
  simp [c]

private def bump : ContDiffBump (0 : E) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private def cubeWindow : 𝓢(E, ℂ) :=
  (bump.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bump.contDiff)

private theorem cubeWindow_compact : HasCompactSupport (⇑cubeWindow : E → ℂ) :=
  bump.hasCompactSupport.comp_left Complex.ofReal_zero

/-- One compactly supported Schwartz function gives a cutoff on every cube
after dilation by its side and translation to its corner. -/
theorem exists_cubeWindow :
    ∃ f : 𝓢(E, ℂ), HasCompactSupport (⇑f : E → ℂ) ∧
      ∀ (a : X) {L : ℝ}, 0 < L → ∀ O : Orient, ∀ x ∈ cube a L O,
        f (L⁻¹ • (physical x - physical a)) = 1 := by
  refine ⟨cubeWindow, cubeWindow_compact, fun a L hL O x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hx
  have hscale : 0 < scale := by unfold scale; positivity
  have hnorm : ‖(toLp 2 y : E)‖ ≤ 2 := by
    rw [EuclideanSpace.norm_eq]
    apply (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)).2
    calc
      _ ≤ ∑ _ : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        change ‖y i‖ ^ 2 ≤ 1
        rw [Real.norm_of_nonneg (hy.1 i)]
        simpa only [one_pow] using pow_le_pow_left₀ (hy.1 i) (show y i ≤ (1 : ℝ) from hy.2 i) 2
      _ = _ := by norm_num
  have he : L⁻¹ • (physical (a + L • (O : Matrix (Fin 4) (Fin 4) ℝ).mulVec y) - physical a) =
      scale⁻¹ • cubeOrientation O (toLp 2 y) := by
    change L⁻¹ • (scale⁻¹ • ((toLp 2 a : E) + L • cubeOrientation O (toLp 2 y)) -
      scale⁻¹ • (toLp 2 a : E)) = _
    rw [← smul_sub, add_sub_cancel_left, smul_comm scale⁻¹ L, ← smul_assoc, smul_eq_mul,
      inv_mul_cancel₀ hL.ne', one_smul]
  rw [he]
  change ((bump (scale⁻¹ • cubeOrientation O (toLp 2 y)) : ℝ) : ℂ) = _
  rw [bump.one_of_mem_closedBall, Complex.ofReal_one]
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, LinearIsometryEquiv.norm_map,
    Real.norm_of_nonneg (inv_nonneg.mpr hscale.le)]
  change scale⁻¹ * ‖(toLp 2 y : E)‖ ≤ 1
  apply (inv_mul_le_iff₀ hscale).2
  rw [mul_one]
  exact hnorm.trans (by unfold scale; linarith [Real.pi_gt_three])

end Phi44.Proofs.W2
