module

public import SigmaModel.Proofs.Join.StepTaylor.Mean
public import SigmaModel.Proofs.Join.StepTaylor.Speed

/-!
# JoinStepTaylor
Uniform bond and regularized-defect Taylor remainders and curve speed.
Lemma B, replacing P2:L4162–4171.
-/

public section

namespace SigmaModel.JoinTaylor

open Set

noncomputable section

private def bond (a : Fin 3) (p : (Params × Params) × ℝ) : ℝ :=
  joinBond (curve a (p.1.1, p.2)) (curve a (p.1.2, p.2))

private theorem bond_smooth (a : Fin 3) : ContDiff ℝ 3 (bond a) := by
  have h := curve_smooth a 3
  have h₁ : ContDiff ℝ 3 (fun p : (Params × Params) × ℝ => curve a (p.1.1, p.2)) :=
    h.comp (by fun_prop)
  have h₂ : ContDiff ℝ 3 (fun p : (Params × Params) × ℝ => curve a (p.1.2, p.2)) :=
    h.comp (by fun_prop)
  exact contDiff_const.sub (h₁.inner ℝ h₂)

private theorem bond_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ c w z : Sph 3, ∀ X Y : ℝ, X ∈ Icc 0 1 → Y ∈ Icc 0 1 →
        ∀ ε ∈ Icc (0 : ℝ) 1,
          let f := fun a τ => joinBond (joinCurve c w a X τ) (joinCurve c z a Y τ)
          |joinMean f ε - joinBond w z - ε ^ 2 / 6 * joinSecond f| ≤ C * ε ^ 3 := by
  obtain ⟨C, hC, h⟩ := mean_bound bond bond_smooth (compact_params.prod compact_params)
  refine ⟨C, hC, fun c w z X Y hX hY ε hε => ?_⟩
  let p := (params c w X, params c z Y)
  have hp : p ∈ paramSet ×ˢ paramSet := ⟨params_mem c w hX, params_mem c z hY⟩
  let f := fun a τ => joinBond (joinCurve c w a X τ) (joinCurve c z a Y τ)
  have he (a : Fin 3) (t : ℝ) : bond a (p,t) = f a t := by
    simp only [bond, p, f, curve_agrees]
  have h0 (a : Fin 3) : bond a (p,0) = joinBond w z := by
    rw [he]
    simp only [f, curve_zero]
  have hb := h p hp (joinBond w z) h0 ε hε
  have hf : (fun a t => bond a (p,t)) = f := funext fun a => funext (he a)
  rw [hf] at hb
  exact hb

private def defect (η : ℝ) (a : Fin 3) (p : Params × ℝ) : ℝ :=
  Real.sqrt (‖p.1.1 - curve a p‖ ^ 2 / 2 + η)

private theorem defect_smooth {η : ℝ} (hη : 0 < η) (a : Fin 3) :
    ContDiff ℝ 3 (defect η a) := by
  have hc : ContDiff ℝ 3 (fun p : Params × ℝ => p.1.1) := by fun_prop
  have hd := (hc.sub (curve_smooth a 3)).norm_sq (𝕜 := ℝ)
  have hs : ContDiff ℝ 3 (fun p : Params × ℝ => ‖p.1.1 - curve a p‖ ^ 2 / 2 + η) :=
    (hd.div_const 2).add contDiff_const
  exact hs.sqrt (fun p => ne_of_gt (by positivity))

private theorem defect_agrees (η : ℝ) (c w : Sph 3) (a : Fin 3) (X t : ℝ) :
    defect η a (params c w X,t) = Real.sqrt (joinDefect c (joinCurve c w a X t) + η) := by
  unfold defect
  rw [curve_agrees]
  congr 1
  simp only [params_center, norm_sub_sq_real, curve_norm, joinDefect, joinBond]
  have hc : ‖(c : Amb 3)‖ = 1 := by simp
  rw [hc]
  ring

private theorem defect_bound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ c w : Sph 3, ∀ X ∈ Icc (0 : ℝ) 1, ∀ ε ∈ Icc (0 : ℝ) 1,
        let f := fun a τ => Real.sqrt (joinDefect c (joinCurve c w a X τ) + η)
        |joinMean f ε - Real.sqrt (joinDefect c w + η) -
          ε ^ 2 / 6 * joinSecond f| ≤ C * ε ^ 3 := by
  obtain ⟨C, hC, h⟩ := mean_bound (defect η) (defect_smooth hη) compact_params
  refine ⟨C, hC, fun c w X hX ε hε => ?_⟩
  let f := fun a τ => Real.sqrt (joinDefect c (joinCurve c w a X τ) + η)
  let p := params c w X
  have he (a : Fin 3) (t : ℝ) : defect η a (p,t) = f a t :=
    defect_agrees η c w a X t
  have h0 (a : Fin 3) : defect η a (p,0) = Real.sqrt (joinDefect c w + η) := by
    rw [he]
    simp only [f, curve_zero]
  have hh := h p (params_mem c w hX) _ h0 ε hε
  have hf : (fun a t => defect η a (p,t)) = f := funext fun a => funext (he a)
  rw [hf] at hh
  exact hh

private theorem step_taylor : JoinStepTaylor.Stmt := by
  obtain ⟨A, hA, ha⟩ := bond_bound
  obtain ⟨B, hB, hb⟩ := speed_bound
  refine ⟨max A B, hA.trans_le (le_max_left _ _), ?_, ?_, defect_bound⟩
  · intro c w z X Y hX hY ε hε
    exact (ha c w z X Y hX hY ε hε).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hε.1 3))
  · intro c w a X hX s hs t ht
    exact (hb c w a X hX s hs t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

end

end SigmaModel.JoinTaylor

namespace SigmaModel

theorem JoinStepTaylor.proof : JoinStepTaylor.Stmt := JoinTaylor.step_taylor

end SigmaModel
