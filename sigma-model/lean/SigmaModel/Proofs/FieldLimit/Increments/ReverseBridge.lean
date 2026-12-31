module

public import SigmaModel.Statements.FieldLimit.Increments
public import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass

/-! The vector-to-scalar energy identity used in L8089 and L8133–L8137. -/

@[expose] public section

open scoped Matrix

namespace SigmaModel.FieldIncrement

noncomputable def coordTest {ι : Type*} [Fintype ι] {n : ℕ}
    (G : (ι → Amb n) → Amb n) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (i : Fin n) :
    LocalFun ι n where
  sites := Finset.univ
  toFun u := (G (fun s => u ⟨s, Finset.mem_univ s⟩) i : ℂ)
  smooth := by
    let L : ((↑(Finset.univ : Finset ι) : Type _) → Amb n) →L[ℝ] (ι → Amb n) :=
      ContinuousLinearMap.pi fun s => ContinuousLinearMap.proj ⟨s, Finset.mem_univ s⟩
    let P : Amb n →L[ℝ] ℂ := Complex.ofRealCLM.comp (PiLp.proj 2 _ i)
    change ContDiff ℝ (⊤ : ℕ∞) (P ∘ G ∘ L)
    exact P.contDiff.comp (hG.comp L.contDiff)

theorem coordTest_val {ι : Type*} [Fintype ι] {n : ℕ}
    (G : (ι → Amb n) → Amb n) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (i : Fin n) (q : Config ι n) :
    (coordTest G hG i).val q = (G (ambient q) i : ℂ) := rfl

theorem coordTest_grad {ι : Type*} [Fintype ι] {n : ℕ}
    (G : (ι → Amb n) → Amb n) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (i : Fin n) (q : Config ι n) (s : ι) (j : Fin n) :
    (coordTest G hG i).grad q s j = (mobJacobian G q i (s,j) : ℂ) := by
  classical
  let L : Amb n →L[ℝ] ℂ := Complex.ofRealCLM.comp (PiLp.proj 2 _ i)
  let E : ((↑(Finset.univ : Finset ι) : Type _) → Amb n) →L[ℝ] (ι → Amb n) :=
    ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj ⟨x, Finset.mem_univ x⟩
  have hamb (k : Fin n) : (coordTest G hG i).ambGrad q s k =
      L (fderiv ℝ G (ambient q) (Pi.single s (basisVec k))) := by
    unfold LocalFun.ambGrad
    split_ifs with hs
    · change fderiv ℝ ((L ∘ G) ∘ E) (fun y => (q y : Amb n))
        (Pi.single ⟨s, Finset.mem_univ s⟩ (basisVec k)) = _
      have hd := (L.hasFDerivAt.comp (ambient q)
        (hG.differentiable (by simp) (ambient q)).hasFDerivAt).comp
        (fun y : (↑(Finset.univ : Finset ι) : Type _) => (q y : Amb n)) E.hasFDerivAt
      rw [hd.fderiv]
      simp only [ContinuousLinearMap.comp_apply]
      congr 2
      funext x
      by_cases hx : x = s
      · subst x
        simp [E]
      · simp [E, Pi.single, Function.update, hx]
    · exact (hs (Finset.mem_univ s)).elim
  let D := (L.comp (fderiv ℝ G (ambient q))).comp
    (ContinuousLinearMap.single ℝ (fun _ : ι => Amb n) s)
  have hD (k : Fin n) : D (basisVec k) = (coordTest G hG i).ambGrad q s k :=
    (hamb k).symm
  have hsum (v : Amb n) : D v = ∑ k, (v k : ℂ) * D (basisVec k) := by
    conv_lhs => rw [← Bg.FormClasses.sum_smul_basisVec v]
    simp only [map_sum, map_smul, Complex.real_smul]
  change (coordTest G hG i).grad q s j = D (tang (q s : Amb n) (basisVec j))
  rw [tang, map_sub, map_smul, hsum (q s : Amb n), hD, Bg.FormClasses.inner_basisVec]
  simp only [hD, LocalFun.grad, Complex.real_smul]

theorem coordTest_trace {ι : Type*} [Fintype ι] {n : ℕ}
    (G : (ι → Amb n) → Amb n) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (q : Config ι n) (T : ℝ) :
    T * (∑ i, ∑ s, ‖(coordTest G hG i).grad q s‖ ^ 2) =
      (fieldGamma T G G q).trace := by
  simp only [fieldGamma, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [PiLp.norm_sq_eq_of_L2]
  simp [coordTest_grad, Complex.norm_real, Real.norm_eq_abs, pow_two]

end SigmaModel.FieldIncrement

