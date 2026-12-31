module

public import YMFlow.M3.Proofs.Slow.Cell

/-!
# l.slow, helper: the moments give the reproduction of the affine fields

The converse of `moments_of_rep`: a kernel of class `RB` whose rows have the moments of order zero `ℓ[dir s = j]·1` and of
order one `0` maps the affine field of length `ℓ'` to the affine field of length `ℓ`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Elementwise

namespace YMFlow.M3.Proofs.Slow

open YMFlow

variable {N : ℕ} {S S' : Type}

theorem app_sum_scalar {p : S → Dir → ℝ} {p' : S' → Dir → ℝ} {F : S → S' → LieEnd N} (hF : Lib.Resolvent.RB p p' F) {ι : Type}
    (I : Finset ι) (w : ι → S' → ℝ) (v : ι → Lie N) {W : ℝ} (hw : ∀ i s', |w i s'| ≤ W * (1 + ‖p' s'‖)) (s : S) :
    Lib.Resolvent.app F (fun s' => ∑ i ∈ I, w i s' • v i) s = ∑ i ∈ I, matAct (∑' s', w i s' • F s s') (v i) := by
  have hs : ∀ i ∈ I, Summable fun s' => matAct (F s s') (w i s' • v i) := fun i _ => by
    have := ((app_scalar hF (w i) (hw i) (v i) s).1).map (matActL (v i)) (matActL (v i)).continuous
    refine this.congr fun s' => ?_
    simp only [Function.comp_apply, matActL, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Lib.SUChart.matAct_smul_left, matAct_smul_right]
  have e : ∀ s', matAct (F s s') (∑ i ∈ I, w i s' • v i) = ∑ i ∈ I, matAct (F s s') (w i s' • v i) :=
    fun s' => map_sum (matActR (F s s')) _ _
  unfold Lib.Resolvent.app
  simp only [e]
  rw [Summable.tsum_finsetSum hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (app_scalar hF (w i) (hw i) (v i) s).2

/-- **The moments give the reproduction.** -/
theorem rep_of_moments {p : S → Dir → ℝ} {p' : S' → Dir → ℝ} {F : S → S' → LieEnd N} (hF : Lib.Resolvent.RB p p' F)
    (ℓ ℓ' : ℝ) (dir : S → Dir) (dir' : S' → Dir)
    (h0 : ∀ s j, ∑' s', (ℓ' * (if dir' s' = j then 1 else 0)) • F s s' = (ℓ * (if dir s = j then 1 else 0)) • (1 : LieEnd N))
    (h1 : ∀ s j k, ∑' s', (ℓ' * (if dir' s' = j then 1 else 0) * (p' s' k - p s k)) • F s s' = 0)
    (c : Dir → Lie N) (d : Dir → Dir → Lie N) :
    Lib.Resolvent.app F (affineField p' (fun _ => ℓ') dir' c d) = affineField p (fun _ => ℓ) dir c d := by
  funext s
  let w : Dir ⊕ (Dir × Dir) → S' → ℝ := fun i s' => match i with
    | .inl j => ℓ' * (if dir' s' = j then 1 else 0)
    | .inr jk => ℓ' * (if dir' s' = jk.1 then 1 else 0) * (p' s' jk.2 - p s jk.2)
  let v : Dir ⊕ (Dir × Dir) → Lie N := fun i => match i with
    | .inl j => c j + ∑ k, p s k • d k j
    | .inr jk => d jk.2 jk.1
  have hf : affineField p' (fun _ => ℓ') dir' c d = fun s' => ∑ i, w i s' • v i := by
    funext s'
    simp only [affineField, Fintype.sum_sum_type, Fintype.sum_prod_type, w, v, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [smul_add, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm (f := fun x x_1 => if dir' s' = x then (ℓ' * (p' s' x_1 - p s x_1)) • d x_1 x else 0)]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← add_smul]; congr 1; ring
  have hw : ∀ i s', |w i s'| ≤ (|ℓ'| * (1 + ‖p s‖)) * (1 + ‖p' s'‖) := by
    intro i s'
    have hp := norm_nonneg (p s)
    have hp' := norm_nonneg (p' s')
    rcases i with j | ⟨j, k⟩
    · refine (abs_ind_le _ _).trans ?_
      have := abs_nonneg ℓ'
      nlinarith [mul_nonneg this (mul_nonneg hp hp'), mul_nonneg this hp, mul_nonneg this hp']
    · show |ℓ' * (if dir' s' = j then 1 else 0) * (p' s' k - p s k)| ≤ _
      rw [abs_mul]
      have h1 := abs_ind_le ℓ' (dir' s' = j)
      have h2 : |p' s' k - p s k| ≤ ‖p' s'‖ + ‖p s‖ :=
        (abs_sub _ _).trans (add_le_add (norm_le_pi_norm (p' s') k) (norm_le_pi_norm (p s) k))
      have := abs_nonneg ℓ'
      calc _ ≤ (|ℓ'| * (1 + 0)) * (‖p' s'‖ + ‖p s‖) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ ≤ _ := by nlinarith [mul_nonneg this (mul_nonneg hp hp'), mul_nonneg this hp, mul_nonneg this hp']
  rw [hf, app_sum_scalar hF Finset.univ w v hw s, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have e2 : ∀ j k, matAct (∑' s', w (.inr (j, k)) s' • F s s') (v (.inr (j, k))) = 0 := fun j k => by
    show matAct (∑' s', (ℓ' * (if dir' s' = j then 1 else 0) * (p' s' k - p s k)) • F s s') _ = 0
    rw [h1, Lib.Ward.zero_matAct]
  simp only [e2, Finset.sum_const_zero, add_zero]
  show ∑ j, matAct (∑' s', (ℓ' * (if dir' s' = j then 1 else 0)) • F s s') (c j + ∑ k, p s k • d k j) = _
  simp only [h0]
  simp only [Lib.SUChart.matAct_smul_left, Lib.SUChart.matAct_one, affineField]
  simp only [mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end YMFlow.M3.Proofs.Slow
