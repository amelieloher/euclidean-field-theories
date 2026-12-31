module

public import SigmaModel.Statements.Bg.Paths.NegativeSobolev

/-! # FourierTail
The frequency truncation estimate in L8299.
-/

public section

namespace SigmaModel.Bg

theorem FourierTail.proof : FourierTail.Stmt := by
  intro n α ε Λ hα hΛ
  have hw (k : Fin 2 → ℤ) :
      0 ≤ (1 + modeSq k) ^ ((α - ε) / 2) ∧ (1 + modeSq k) ^ ((α - ε) / 2) ≤ 1 := by
    have h0 : 0 ≤ modeSq k := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)⟩
  have hsm : ∀ (k : Fin 2 → ℤ) (v : EuclideanSpace ℂ (Fin n)),
      ‖(1 + modeSq k) ^ ((α - ε) / 2) • v‖ ≤ ‖v‖ := fun k v => by
    rw [norm_smul, Real.norm_of_nonneg (hw k).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw k).2
  have hmem : ∀ z : FourierSpace n,
      Memℓp (fun k => (1 + modeSq k) ^ ((α - ε) / 2) • z k) 2 := fun z =>
    (lp.memℓp z).mono' fun k => hsm k _
  let J0 : FourierSpace n →ₗ[ℂ] FourierSpace n :=
    { toFun := fun z => ⟨_, hmem z⟩
      map_add' := fun x y => by
        apply Subtype.ext; funext k
        exact smul_add _ (x k) (y k)
      map_smul' := fun c x => by
        apply Subtype.ext; funext k
        exact smul_comm _ c (x k) }
  have hJ : ∀ z k, J0 z k = (1 + modeSq k) ^ ((α - ε) / 2) • z k := fun _ _ => rfl
  have hle : ∀ z, ‖J0 z‖ ≤ 1 * ‖z‖ := fun z => by
    rw [one_mul]
    exact lp.norm_mono (by simp) fun k => hsm k _
  refine ⟨J0.mkContinuous 1 hle, J0.mkContinuous_norm_le zero_le_one hle, hJ, ?_⟩
  intro I hI z
  have hret : ∀ (y : FourierSpace n) k, retainFourierModes n I y k = if k ∈ I then y k else 0 := by
    classical
    intro y k
    have heval (j : Fin 2 → ℤ) : (lp.evalCLM ℂ _ 2 j) y = y j := rfl
    simp only [retainFourierModes, sum_apply, ContinuousLinearMap.comp_apply, heval,
      lp.singleContinuousLinearMap_apply, lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply,
      Finset.sum_pi_single]
  have hΛ0 : 0 < Λ := by linarith
  have hb : ∀ k, ‖(J0 z - retainFourierModes n I (J0 z) : FourierSpace n) k‖ ≤
      ‖(((Λ ^ (α - ε) : ℝ) : ℂ) • z : FourierSpace n) k‖ := by
    intro k
    rw [lp.coeFn_sub, Pi.sub_apply, hret, lp.coeFn_smul, Pi.smul_apply, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    by_cases hk : k ∈ I
    · simp only [hk, ite_true, sub_self, norm_zero]; positivity
    · simp only [hk, ite_false, sub_zero]
      rw [hJ, norm_smul, Real.norm_of_nonneg (hw k).1]
      gcongr
      have h2 : Λ ^ 2 < modeSq k := by
        by_contra h; exact hk ((hI k).mpr (not_lt.mp h))
      calc (1 + modeSq k) ^ ((α - ε) / 2) ≤ (Λ ^ 2) ^ ((α - ε) / 2) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        _ = Λ ^ (α - ε) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hΛ0.le]; congr 1; push_cast; ring
  calc ‖J0 z - retainFourierModes n I (J0 z)‖ ≤
        ‖(((Λ ^ (α - ε) : ℝ) : ℂ) • z : FourierSpace n)‖ :=
        lp.norm_mono (by simp) hb
    _ = Λ ^ (α - ε) * ‖z‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

end SigmaModel.Bg
