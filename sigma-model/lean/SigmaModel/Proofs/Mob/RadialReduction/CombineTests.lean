module

public import SigmaModel.Proofs.Mob.RadialReduction.Contraction
public import SigmaModel.Proofs.Mob.RadialReduction.TestAlgebra

/-!
# Contracting and combining the tuple predictions
L5237–L5240. The finite weighted sum of the canonical local tests is smooth
near the spin product, equivariant and bounded in each tangent derivative.
-/

public section

namespace SigmaModel.MobRadialReduction

open Bg
open scoped ENNReal NNReal

/-- Finite weighted contractions of bounded tensor tests. -/
theorem combine_tests {S : Type} [Fintype S] [DecidableEq S]
    {n : ℕ} {I : Type} (s : Finset I) (d : I → ℕ)
    {B : ℝ} (hB : 0 ≤ B)
    (F : ∀ i, LocalTest S n (2*d i+1) 1 B) (c : I → ℝ) :
    let W := fun q => ∑ i ∈ s, c i • radialContract n (d i) ((F i).test q)
    let C := ∑ i ∈ s, |c i| * ‖radialContract n (d i)‖
    SpinCOne W ∧ (∀ q : Config S n, ‖W (ambientConfig q)‖ ≤ C ∧
      (∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, W (ambientConfig (rotConfig g q)) =
        g (W (ambientConfig q))) ∧
      ∀ y : S × Fin n, ‖fderiv ℝ W (ambientConfig q) (FormCalc.frame q y)‖ ≤ C*B) := by
  classical
  intro W C
  choose U hU hdiff hq using fun i => (F i).smooth
  have hsm : SpinCOne W := by
    refine ⟨⋂ i : s, U i, isOpen_iInter_of_finite (fun i => hU i),?_,?_⟩
    · change ContDiffOn ℝ 1 (fun q => ∑ i ∈ s, c i • radialContract n (d i) ((F i).test q)) _
      apply ContDiffOn.sum
      intro i hi
      have hi' := (hdiff i).mono (Set.iInter_subset (fun i : s => U i) ⟨i,hi⟩)
      exact (((radialContract n (d i)).contDiff.contDiffOn.comp hi'
        (fun _ _ => Set.mem_univ _)).const_smul _)
    · intro q
      exact Set.mem_iInter.mpr fun i => hq i q
  refine ⟨hsm,fun q => ⟨?_,?_,?_⟩⟩
  · dsimp only [W,C]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_smul,Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((radialContract n (d i)).le_opNorm _ |>.trans ?_)
      (abs_nonneg _)
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left ((F i).bound q) (norm_nonneg (radialContract n (d i)))
  · intro g
    dsimp only [W]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(F i).equivariant g q,radialContract_rotate,map_smul]
  · intro y
    have ht : inner ℝ (q y.1 : Amb n) (tang (q y.1 : Amb n) (basisVec y.2)) = 0 := by
      simp [tang,inner_sub_right,inner_smul_right]
    have hv : ‖tang (q y.1 : Amb n) (basisVec y.2)‖ ≤ 1 := by
      apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [tang,norm_sub_sq_real,norm_smul,real_inner_smul_right,Real.norm_eq_abs,
        show ‖(q y.1 : Amb n)‖ = 1 by simp,show ‖basisVec y.2‖ = 1 by simp [basisVec],
        mul_one,sq_abs]
      rw [real_inner_comm (basisVec y.2) (q y.1 : Amb n)]
      nlinarith [sq_nonneg (inner ℝ (q y.1 : Amb n) (basisVec y.2))]
    -- Each summand differentiates by the continuous linear contraction.
    have hder : HasFDerivAt W
        (∑ i ∈ s, c i • (radialContract n (d i)).comp
          (fderiv ℝ (F i).test (ambientConfig q))) (ambientConfig q) := by
      have h := HasFDerivAt.sum (u := s) fun i hi =>
        (((radialContract n (d i)).hasFDerivAt.comp _
          (SpinGrouped.cOne_diff (F i).smooth q).hasFDerivAt).const_smul (c i))
      convert h using 1
      funext v
      simp [W]
    rw [hder.fderiv,sum_apply]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [smul_apply,ContinuousLinearMap.comp_apply,norm_smul,Real.norm_eq_abs,mul_assoc]
    refine mul_le_mul_of_nonneg_left ((radialContract n (d i)).le_opNorm _ |>.trans ?_)
      (abs_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hh := (SpinGrouped.site_value_le (F i).test q y.1
      (tang (q y.1 : Amb n) (basisVec y.2)) hv ht).trans
      (by simpa only [ENNReal.toReal_ofReal hB] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top ((F i).derivative q y.1))
    have he : FormCalc.frame q y = Pi.single y.1 (tang (q y.1 : Amb n) (basisVec y.2)) := by
      funext x
      by_cases hx : x = y.1
      · subst x
        simp [FormCalc.frame,FormCalc.ambFrame,ambient]
      · simp only [FormCalc.frame,FormCalc.ambFrame,ambient,Pi.single_eq_of_ne hx]
        exact @Pi.single_eq_of_ne S (fun _ => Amb n) _
          (fun a b => Classical.propDecidable (a = b)) y.1 x hx _
    rw [he]
    exact hh

end SigmaModel.MobRadialReduction
