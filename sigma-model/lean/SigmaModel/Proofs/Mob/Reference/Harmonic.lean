module

public import SigmaModel.Proofs.Cost.AngleChord.Harmonic

/-! Degree-one tensor coordinates for the reference means (L5173–L5174).
The proof uses the harmonic identity from Cost/AngleChord/Harmonic.lean,
whose isometry definition is not exposed across modules. -/

public section

namespace SigmaModel.MobReferenceProof

open CostAngleChord

variable {n : ℕ}

private theorem harmonic_one_coord (q : Sph n) (I : Fin 1 → Fin n) :
    harmonic 1 (q : Amb n) I = (q : Amb n) (I 0) := by
  have hs : symTraceless n 1 = ⊤ := by
    apply top_unique
    intro T _
    constructor
    · intro σ J
      have h : J ∘ σ = J := by
        funext a
        exact congrArg J (Subsingleton.elim (σ a) a)
      rw [h]
    · intro a b hab
      exact (hab (Subsingleton.elim _ _)).elim
  have hp : (symTraceless n 1).starProjection (tensorPow 1 (q : Amb n)) =
      tensorPow 1 (q : Amb n) :=
    Submodule.starProjection_eq_self_iff.mpr (by rw [hs]; trivial)
  have hz : ‖tensorPow 1 (q : Amb n)‖ = 1 := by
    have hiso : tensorPow 1 (q : Amb n) =
        LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (Equiv.funUnique (Fin 1) (Fin n)).symm (q : Amb n) := by
      ext J
      change (∏ a : Fin 1, (q : Amb n) (J a)) = (q : Amb n) (J default)
      exact Fin.prod_univ_one _
    rw [hiso, LinearIsometryEquiv.norm_map]
    simp
  unfold harmonic
  rw [hp, hz, inv_one, one_smul]
  change (∏ a : Fin 1, (q : Amb n) (I a)) = (q : Amb n) (I 0)
  exact Fin.prod_univ_one _

/-- The degree-one tensor readout in ordinary spin coordinates. -/
theorem degree_one_readout (v : Tensor n 1) :
    (degreeOneIso n).symm v = WithLp.toLp 2 (fun i : Fin n => v (fun _ => i)) := by
  let x := (degreeOneIso n).symm v
  have hx : degreeOneIso n x = v := LinearIsometryEquiv.apply_symm_apply _ _
  by_cases hzero : x = 0
  · rw [hzero, map_zero] at hx
    rw [← hx, map_zero]
    rfl
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hzero
  let q : Sph n := ⟨‖x‖⁻¹ • x, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']⟩
  have hq : x = ‖x‖ • (q : Amb n) := by
    change x = ‖x‖ • (‖x‖⁻¹ • x)
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hv : v = ‖x‖ • harmonic 1 (q : Amb n) := by
    rw [← hx, harmonic_one_eq, ← map_smul, ← hq]
  change x = _
  ext i
  rw [hv]
  change x i = ‖x‖ * harmonic 1 (q : Amb n) (fun _ => i)
  rw [harmonic_one_coord]
  exact congrArg (fun a : Amb n => a i) hq

end SigmaModel.MobReferenceProof
