module

public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Proofs.Lowest.Gauge
public import YMFlow.M1.Proofs.Lowest.Eval
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# `D¹F(1) = 0` (helper)

A constant gauge transformation `V` gives `f(Ad_V B) = f(B)`; so the functional
`Y ↦ Df(0)(Y at e)` is invariant under conjugation, hence zero by Statement 2.10, clause 4.
-/

public section

open Filter Topology

namespace YMFlow.M1.Lowest

variable {N : ℕ}

/-- `Ad_V` as a continuous linear map of `𝔰𝔲(N)`. -/
@[expose] noncomputable def adL (V : SU N) : Lie N →L[ℝ] Lie N :=
  LinearMap.toContinuousLinearMap
    { toFun := adSU V
      map_add' := fun X Y => Subtype.ext (by
        show (V : Matrix (Fin N) (Fin N) ℂ) * (X.mat + Y.mat) * star (V : Matrix (Fin N) (Fin N) ℂ) =
          _ + _
        rw [mul_add, add_mul]; rfl)
      map_smul' := fun c X => Subtype.ext (by
        show (V : Matrix (Fin N) (Fin N) ℂ) * (c • X.mat) * star (V : Matrix (Fin N) (Fin N) ℂ) =
          c • _
        rw [Matrix.mul_smul, Matrix.smul_mul]; rfl) }

theorem adL_apply (V : SU N) (X : Lie N) : adL V X = adSU V X := rfl

theorem expSU_adSU (V : SU N) (X : Lie N) : expSU (adSU V X) = V * expSU X * V⁻¹ := by
  have hWu : (V : Matrix (Fin N) (Fin N) ℂ) * star (V : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp V.2).1
  have hinv : (V : Matrix (Fin N) (Fin N) ℂ)⁻¹ = star (V : Matrix (Fin N) (Fin N) ℂ) :=
    Matrix.inv_eq_right_inv hWu
  have hunit : IsUnit (V : Matrix (Fin N) (Fin N) ℂ) :=
    (Matrix.isUnit_iff_isUnit_det _).2
      (by rw [(Matrix.mem_specialUnitaryGroup_iff.mp V.2).2]; exact isUnit_one)
  refine Subtype.ext ?_
  show NormedSpace.exp ((V : Matrix (Fin N) (Fin N) ℂ) * X.mat * star (V : Matrix (Fin N) (Fin N) ℂ)) =
    (V : Matrix (Fin N) (Fin N) ℂ) * NormedSpace.exp X.mat * ((V⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ)
  have h2 : ((V⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) = star (V : Matrix (Fin N) (Fin N) ℂ) := by
    rfl
  rw [h2, ← hinv]
  exact Matrix.exp_conj _ _ hunit

theorem chart_adSU (X : Finset (Link ℤ)) (F : Field ℤ (SU N) → ℝ)
    (hDep : DependsOn F (X : Set (Link ℤ))) (hGI : GaugeInv F) (V : SU N) (B : X → Lie N) :
    chart F X 1 (fun e => adL V (B e)) = chart F X 1 B := by
  classical
  set g : Gauge ℤ N := fun _ => V with hg
  have h1 : F (expMul (extendZero X (fun e => adL V (B e))) 1) =
      F (gaugeAct g (expMul (extendZero X B) 1)) := by
    refine hDep _ _ (fun e he => ?_)
    have he' : e ∈ X := he
    simp only [expMul, extendZero, Pi.one_apply, mul_one, gaugeAct, hg]
    rw [dif_pos he', dif_pos he', adL_apply, expSU_adSU]
  exact h1.trans (hGI g _)

theorem fderiv_single_eq_zero (hC : YMFlow.Commutant.Stmt N) (X : Finset (Link ℤ))
    (F : Field ℤ (SU N) → ℝ) (hDep : DependsOn F (X : Set (Link ℤ)))
    (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) (hGI : GaugeInv F) (e : X) (Y : Lie N) :
    fderiv ℝ (chart F X 1) 0 (Pi.single e Y) = 0 := by
  set f := chart F X 1 with hf
  have hdiff : DifferentiableAt ℝ f 0 := by
    have h1 : ContDiffAt ℝ 1 f 0 := (hCk 1).of_le (by exact_mod_cast le_top)
    exact h1.differentiableAt (by simp)
  have hAV : ∀ V : SU N, (fderiv ℝ f 0).comp
      (ContinuousLinearMap.pi (fun e : X => (adL V).comp (ContinuousLinearMap.proj e))) =
      fderiv ℝ f 0 := by
    intro V
    set AV : (X → Lie N) →L[ℝ] (X → Lie N) :=
      ContinuousLinearMap.pi (fun e : X => (adL V).comp (ContinuousLinearMap.proj e)) with hAVdef
    have h1 : HasFDerivAt f (fderiv ℝ f 0) (AV 0) := by
      rw [map_zero]; exact hdiff.hasFDerivAt
    have h2 := h1.comp (0 : X → Lie N) AV.hasFDerivAt
    have h3 : (f ∘ AV) = f := by
      funext B
      exact chart_adSU X F hDep hGI V B
    rw [h3] at h2
    exact h2.unique hdiff.hasFDerivAt
  let ℓ : Lie N →ₗ[ℝ] ℝ :=
    ((fderiv ℝ f 0).comp (ContinuousLinearMap.single ℝ (fun _ : X => Lie N) e)).toLinearMap
  have hinv : ∀ (V : SU N) (Z : Lie N), ℓ (adSU V Z) = ℓ Z := by
    intro V Z
    have h := congrArg (fun L => L (Pi.single e Z)) (hAV V)
    simp only [ContinuousLinearMap.comp_apply] at h
    have h2 : (ContinuousLinearMap.pi (fun e : X => (adL V).comp (ContinuousLinearMap.proj e)))
        (Pi.single e Z) = Pi.single e (adSU V Z) := by
      funext e'
      by_cases hee : e' = e
      · subst hee; simp [adL_apply]
      · simp [Pi.single_eq_of_ne hee]
    rw [h2] at h
    exact h
  have h0 := hC.2.2.2 ℓ hinv
  have := congrArg (fun L => L Y) h0
  simpa [ℓ] using this

/-- `D¹F(1) = 0`. -/
theorem derivForm_one_eq_zero (hC : YMFlow.Commutant.Stmt N) (X : Finset (Link ℤ))
    (F : Field ℤ (SU N) → ℝ) (hDep : DependsOn F (X : Set (Link ℤ)))
    (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) (hGI : GaugeInv F) : derivForm F X 1 = 0 := by
  funext es
  by_cases h : ∀ i, es i ∈ X
  · ext Y
    rw [derivForm_apply_of_mem F X es h]
    show iteratedFDeriv ℝ 1 (chart F X 1) 0 _ = 0
    rw [iteratedFDeriv_one_apply]
    exact fderiv_single_eq_zero hC X F hDep hCk hGI _ _
  · exact derivForm_apply_of_not_mem F X es h

end YMFlow.M1.Lowest
