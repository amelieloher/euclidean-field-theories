module

public import SigmaModel.Statements.Mob.Trials
public import SigmaModel.Proofs.Bg.Forms.Hodge.Scalar
public import SigmaModel.Proofs.Mass.AngleMoments.MomentsTools

/-! Smooth scalar tests and rotation bounds for MobConditionalLower, L5498–L5503. -/

public section

open MeasureTheory
open scoped InnerProductSpace Matrix

namespace SigmaModel.MobLower

open FormCalc Bg

private theorem firstCoord_smooth {n : ℕ} :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun v : Amb n => (firstCoord v : ℂ)) := by
  unfold firstCoord
  split
  · exact Complex.ofRealCLM.contDiff.comp (by fun_prop)
  · exact contDiff_const

theorem trial_wave_smooth {R n : ℕ} (Q : Finset (Site R R)) (c : Site R R → ℂ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun q : Q → Amb n =>
      ∑ x : Q, c x * (firstCoord (q x) : ℂ)) := by
  apply ContDiff.sum
  intro x _
  exact contDiff_const.mul (firstCoord_smooth.comp (by fun_prop))

theorem trial_direction_smooth {R n L : ℕ} [NeZero L] {ρ : ℝ → ℝ} {c₀ : ℝ}
    {B : ℕ → ℝ} {k : ℕ}
    (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) (mobDirection (n := n) (L := L) ρ c₀ B k))
    (d : ℕ) (scalar : ℝ) (a : Site R R) (Q : Finset (Site R R)) (c : Site R R → ℂ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (mobTrialDirection (n := n) (L := L) ρ c₀ B k d scalar a Q c) := by
  unfold mobTrialDirection
  apply contDiff_const.mul
  apply ContDiff.sum
  intro o _
  dsimp only
  apply contDiff_const.mul
  apply firstCoord_smooth.comp
  apply hy.comp
  apply contDiff_pi.mpr
  intro x
  split <;> fun_prop

theorem scalar_graph {ι : Type} [Fintype ι] {n : ℕ}
    {ν : Measure (Config ι n)} [IsFiniteMeasure ν]
    (F : (ι → Amb n) → ℂ) (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F) :
    WithLp.toLp 2 (funCls ν (F ∘ ambient), mobTrialGradient ν F) ∈
      extGraph ℂ ν (fun _ => 1) 0 := by
  let A := FiniteGap.scalarTest F hF
  have h := (SmoothFormClass.proof ℂ ι n 0 A (fun _ => 1)).2.2 ν
  have hv := FiniteGap.scalarTest_val F hF
  have hd : A.ext (fun _ => 1) =
      fun q J => fderiv ℝ F (ambient q) (frame q (J 0)) := by
    funext q J
    exact FiniteGap.scalarTest_ext F hF q J
  rw [show A.val = _ from hv, hd] at h
  exact h.2.2

theorem trial_wave_class_smul {ι : Type} [Fintype ι] {n : ℕ}
    {ν : Measure (Config ι n)} [IsFiniteMeasure ν]
    (F : (ι → Amb n) → ℂ) (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F) (c : ℝ) :
    funCls ν (fun q => (c : ℂ) * F (ambient q)) =
      (c : ℂ) • funCls ν (F ∘ ambient) := by
  have hf := FiniteGap.funCls_isClass (μ := ν) hF
  have hg := FiniteGap.funCls_isClass (μ := ν) (F := fun u => (c : ℂ) * F u)
    (contDiff_const.mul hF)
  apply FormSmoothing.eq_of_isClass hg
  filter_upwards [Lp.coeFn_smul (c : ℂ) (funCls ν (F ∘ ambient)).val, hf] with q hq hq'
  change ((c : ℂ) • (funCls ν (F ∘ ambient)).val) q =
    arr (funArr ((c : ℂ) * F (ambient q)))
  rw [hq]
  change (c : ℂ) • (funCls ν (F ∘ ambient)).val q = _
  rw [hq']
  apply PiLp.ext
  intro i
  simp [arr, funArr]

private theorem mean_dir_le {ι : Type*} {n : ℕ} (η : Config ι n) (Q : Finset ι) :
    ‖meanDir η Q‖ ≤ 1 := by
  unfold meanDir
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  by_cases h : ‖∑ x ∈ Q, (η x : Amb n)‖ = 0
  · simp [h]
  · rw [inv_mul_cancel₀ h]

theorem rotation_sq_le {R n : ℕ} (a : Site R R) (s : ℕ) (η : Config (Site R R) n) :
    ‖Matrix.toEuclideanLin (mobTrialRotation (mobRightDir a s η))
      (mobRightDir a s η)‖^2 ≤ 4 := by
  let e := mobRightDir a s η
  let v : Amb n := WithLp.toLp 2 fun i : Fin n => if i.val = 0 then 1 else 0
  have he : ‖e‖ ≤ 1 := mean_dir_le _ _
  have hv : ‖v‖ ≤ 1 := by
    rw [PiLp.norm_eq_of_L2]
    have hsum : ∑ i : Fin n, ‖v i‖^2 ≤ 1 := by
      by_cases hn : 0 < n
      · rw [Finset.sum_eq_single (⟨0,hn⟩ : Fin n)]
        · simp [v]
        · intro i _ hi
          have hi' : i.val ≠ 0 := fun h => hi (Fin.ext h)
          simp [v, hi']
        · simp
      · have hz : n = 0 := by omega
        subst n
        simp
    exact (Real.sqrt_le_sqrt hsum).trans_eq Real.sqrt_one
  have dot (u w : Amb n) : (u : Fin n → ℝ) ⬝ᵥ (w : Fin n → ℝ) = inner ℝ u w := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hrot : Matrix.toEuclideanLin (mobTrialRotation e) e =
      inner ℝ e e • v - inner ℝ v e • e := by
    change WithLp.toLp 2 ((Matrix.vecMulVec v e - Matrix.vecMulVec e v) *ᵥ
      (e : Fin n → ℝ)) = _
    rw [Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec,
      dot, dot, op_smul_eq_smul, op_smul_eq_smul, WithLp.toLp_sub,
      WithLp.toLp_smul, WithLp.toLp_smul, WithLp.toLp_ofLp, WithLp.toLp_ofLp]
  have hnrm : ‖Matrix.toEuclideanLin (mobTrialRotation e) e‖ ≤ 2 := by
    rw [hrot]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := abs_real_inner_le_norm e e
    have h2 := abs_real_inner_le_norm v e
    have ha : ‖e‖*‖e‖*‖v‖ ≤ 1 :=
      (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hv).trans
        ((mul_le_of_le_one_right (norm_nonneg _) he).trans he)
    have hb : ‖v‖*‖e‖*‖e‖ ≤ 1 :=
      (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) he).trans
        ((mul_le_of_le_one_right (norm_nonneg _) he).trans hv)
    nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg v),
      mul_le_mul_of_nonneg_right h2 (norm_nonneg e)]
  have h := (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ (2:ℝ) by norm_num)).mpr hnrm
  norm_num at h
  exact h

end SigmaModel.MobLower
