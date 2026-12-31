module

public import SigmaModel.Proofs.Stiff.Taylor.Setting
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# The functions of one fine coordinate in the spins q(V', z)

`SpinLiftDifference` (P2:L2465, L2684–2691). The height `√(1-‖z̃‖²)` and the components of the
truncated coordinate `z̃ = χ(‖z‖/τ) z`, with jets through order eight. Below `τ/32` the
truncation is the identity and the jets are bounded; elsewhere each derivative costs `1/τ`.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace SigmaModel.SpinLiftDifference

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.ConditionalTaylor

variable {d : ℕ}

/-- The height (`none`) and the components of the truncated coordinate. -/
noncomputable def fineFun (χ : PassProfile (1/32) (1/16)) (τ : ℝ) (o : Option (Fin d))
    (y : Amb d) : ℝ :=
  o.elim (Real.sqrt (1 - ‖cutCoord χ τ y‖ ^ 2)) fun a => cutCoord χ τ y a

/-- The cost of one derivative in a fine coordinate with value `y`. -/
noncomputable def fineCost (τ : ℝ) (y : Amb d) : ℝ := if ‖y‖ < τ / 32 then 1 else τ⁻¹

theorem one_le_fineCost {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (y : Amb d) : 1 ≤ fineCost τ y := by
  unfold fineCost
  split
  · exact le_rfl
  · exact (one_le_inv₀ hτ).mpr hτ1

theorem cutCoord_eq (χ : PassProfile (1/32) (1/16)) {τ : ℝ} (hτ : 0 < τ) :
    cutCoord (d := d) χ τ =
      τ • (cutMap χ ∘ ⇑(τ⁻¹ • ContinuousLinearMap.id ℝ (Amb d))) := by
  funext y
  change χ.f (‖y‖ / τ) • y = τ • (χ.f ‖τ⁻¹ • y‖ • (τ⁻¹ • y))
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le), inv_mul_eq_div, smul_comm τ,
    smul_inv_smul₀ hτ.ne']

theorem cutCoord_smooth (χ : PassProfile (1/32) (1/16)) {τ : ℝ} (hτ : 0 < τ) :
    ContDiff ℝ (⊤ : ℕ∞) (cutCoord (d := d) χ τ) := by
  rw [cutCoord_eq χ hτ]
  exact ((cutMap_smooth χ).comp (τ⁻¹ • ContinuousLinearMap.id ℝ (Amb d)).contDiff).const_smul τ

theorem one_sub_sq_cut_pos (χ : PassProfile (1/32) (1/16)) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (y : Amb d) : 0 < 1 - ‖cutCoord χ τ y‖ ^ 2 := by
  have h : ‖cutCoord χ τ y‖ ≤ τ / 16 := norm_cutCoord_le χ hτ y
  nlinarith [norm_nonneg (cutCoord χ τ y)]

theorem fineFun_smooth (χ : PassProfile (1/32) (1/16)) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (o : Option (Fin d)) : ContDiff ℝ (⊤ : ℕ∞) (fineFun χ τ o) := by
  cases o with
  | none =>
    refine (contDiff_const.sub ((cutCoord_smooth χ hτ).norm_sq ℝ)).sqrt fun y => ?_
    exact (one_sub_sq_cut_pos χ hτ hτ1 y).ne'
  | some a =>
    exact (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp (cutCoord_smooth χ hτ)

theorem abs_fineFun_le (χ : PassProfile (1/32) (1/16)) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (o : Option (Fin d)) (y : Amb d) : |fineFun χ τ o y| ≤ 1 := by
  have h : ‖cutCoord χ τ y‖ ≤ τ / 16 := norm_cutCoord_le χ hτ y
  cases o with
  | none =>
    change |Real.sqrt (1 - ‖cutCoord χ τ y‖ ^ 2)| ≤ 1
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    nlinarith [sq_nonneg ‖cutCoord χ τ y‖]
  | some a =>
    change ‖cutCoord χ τ y a‖ ≤ 1
    exact (PiLp.norm_apply_le _ a).trans (h.trans (by linarith))

theorem norm_jet_cutCoord_le (χ : PassProfile (1/32) (1/16)) {τ Γ : ℝ} (hτ : 0 < τ) {i : ℕ}
    (hΓ : ∀ w : Amb d, ‖iteratedFDeriv ℝ i (cutMap χ) w‖ ≤ Γ) (y : Amb d) :
    ‖iteratedFDeriv ℝ i (cutCoord χ τ) y‖ ≤ τ * (Γ * τ⁻¹ ^ i) := by
  set S : Amb d →L[ℝ] Amb d := τ⁻¹ • ContinuousLinearMap.id ℝ (Amb d) with hS
  have hi : ((i : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hc : ContDiff ℝ (⊤ : ℕ∞) (cutMap (d := d) χ ∘ ⇑S) := (cutMap_smooth χ).comp S.contDiff
  rw [cutCoord_eq χ hτ, ← hS, iteratedFDeriv_const_smul_apply (hc.contDiffAt.of_le hi), norm_smul,
    Real.norm_of_nonneg hτ.le]
  refine mul_le_mul_of_nonneg_left ?_ hτ.le
  rw [S.iteratedFDeriv_comp_right (cutMap_smooth χ) y hi]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hn : ‖S‖ ≤ τ⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hτ.le) fun w => ?_
    change ‖τ⁻¹ • w‖ ≤ τ⁻¹ * ‖w‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)]
  have hp : ∏ _j : Fin i, ‖S‖ ≤ τ⁻¹ ^ i := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) hn i
  exact mul_le_mul (hΓ _) hp (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    ((norm_nonneg _).trans (hΓ (S y)))

private theorem cutMap_jets (χ : PassProfile (1/32) (1/16)) :
    ∃ Γ : ℝ, 1 ≤ Γ ∧ ∀ i ≤ 8, ∀ w : Amb d, ‖iteratedFDeriv ℝ i (cutMap χ) w‖ ≤ Γ := by
  have h : ∀ i : ℕ, ∃ C : ℝ, ∀ w : Amb d, ‖iteratedFDeriv ℝ i (cutMap χ) w‖ ≤ C := fun i =>
    ((cutMap_support χ).iteratedFDeriv i).exists_bound_of_continuous
      ((cutMap_smooth χ).continuous_iteratedFDeriv
        (by exact_mod_cast le_top (a := (i : ℕ∞))))
  choose C hC using h
  have h0 : 0 ≤ ∑ k ∈ Finset.range 9, |C k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 + ∑ k ∈ Finset.range 9, |C k|, by linarith, fun i hi w => ?_⟩
  have h1 : |C i| ≤ ∑ k ∈ Finset.range 9, |C k| := Finset.single_le_sum (f := fun k => |C k|)
    (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))
  exact (hC i w).trans ((le_abs_self _).trans (h1.trans (by linarith)))

/-- The functions without truncation. -/
private noncomputable def plainFun (o : Option (Fin d)) (y : Amb d) : ℝ :=
  o.elim (Real.sqrt (1 - ‖y‖ ^ 2)) fun a => y a

private theorem plainFun_smooth (o : Option (Fin d)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (plainFun o) (Metric.ball (0 : Amb d) (1/2)) := by
  cases o with
  | none =>
    refine (contDiffOn_const.sub (contDiff_id.norm_sq ℝ).contDiffOn).sqrt fun y hy => ?_
    rw [Metric.mem_ball, dist_zero_right] at hy
    change 1 - ‖y‖ ^ 2 ≠ 0
    nlinarith [norm_nonneg y]
  | some a => exact (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contDiffOn

private theorem plain_jets :
    ∃ Γ : ℝ, 0 ≤ Γ ∧ ∀ o : Option (Fin d), ∀ y : Amb d, ‖y‖ ≤ 1/16 → ∀ k ≤ 8,
      ‖iteratedFDeriv ℝ k (plainFun o) y‖ ≤ Γ := by
  have h : ∀ o : Option (Fin d), ∃ Γ : ℝ, 0 < Γ ∧ ∀ y ∈ Metric.closedBall (0 : Amb d) (1/16),
      ∀ k ≤ 8, ‖iteratedFDeriv ℝ k (plainFun o) y‖ ≤ Γ := fun o =>
    JetData.compact_jets Metric.isOpen_ball (isCompact_closedBall (0 : Amb d) (1/16))
      (Metric.closedBall_subset_ball (by norm_num : (1/16 : ℝ) < 1/2)) (plainFun_smooth o) 8
  choose Γ hΓ0 hΓ using h
  refine ⟨∑ o, Γ o, Finset.sum_nonneg fun o _ => (hΓ0 o).le, fun o y hy k hk => ?_⟩
  exact (hΓ o y (by simpa using hy) k hk).trans
    (Finset.single_le_sum (f := Γ) (fun o _ => (hΓ0 o).le) (Finset.mem_univ o))

/-- The jets through order eight of the functions of one fine coordinate. -/
theorem fineFun_jets (d : ℕ) (χ : PassProfile (1/32) (1/16)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ o : Option (Fin d), ∀ y : Amb d, ∀ n ≤ 8,
      ‖iteratedFDeriv ℝ n (fineFun χ τ o) y‖ ≤ K * fineCost τ y ^ n := by
  obtain ⟨Γc, hΓc1, hΓc⟩ := cutMap_jets (d := d) χ
  obtain ⟨Γp, hΓp0, hΓp⟩ := plain_jets (d := d)
  set K : ℝ := Γp + (Nat.factorial 8 : ℝ) * Γp * Γc ^ 8 + Γc + 1 with hK
  have hΓc0 : 0 ≤ Γc := zero_le_one.trans hΓc1
  have h1 : 0 ≤ (Nat.factorial 8 : ℝ) * Γp * Γc ^ 8 := by positivity
  refine ⟨K, by rw [hK]; linarith, fun τ hτ hτ1 o y n hn => ?_⟩
  have hinv : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ).mpr hτ1
  have hinv0 : 0 ≤ τ⁻¹ := zero_le_one.trans hinv
  have hcut : ‖cutCoord χ τ y‖ ≤ 1/16 := (norm_cutCoord_le χ hτ y).trans (by linarith)
  by_cases hy : ‖y‖ < τ / 32
  · have he : fineFun χ τ o =ᶠ[𝓝 y] plainFun o := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with w hw
      have hc : cutCoord χ τ w = w := by
        rw [cutCoord, χ.one, one_smul]
        rw [div_le_iff₀ hτ]
        have : ‖w‖ < τ / 32 := hw
        linarith
      cases o <;> simp only [fineFun, plainFun, Option.elim_none, Option.elim_some, hc]
    rw [(he.iteratedFDeriv ℝ n).eq_of_nhds, fineCost, ite_eq_left hy, one_pow, mul_one]
    exact (hΓp o y (by linarith) n hn).trans (by rw [hK]; linarith)
  · rw [fineCost, ite_eq_right hy]
    have hpow : 0 ≤ τ⁻¹ ^ n := pow_nonneg hinv0 n
    have hcj : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (cutCoord χ τ) y‖ ≤ Γc * τ⁻¹ ^ i := by
      intro i hi
      refine (norm_jet_cutCoord_le χ hτ (hΓc i (hi.trans hn)) y).trans ?_
      exact mul_le_of_le_one_left (mul_nonneg hΓc0 (pow_nonneg hinv0 i)) hτ1
    have hi' : ((n : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
    cases o with
    | some a =>
      have he : fineFun χ τ (some a) = ⇑(EuclideanSpace.proj (𝕜 := ℝ) a) ∘ cutCoord χ τ := rfl
      rw [he, (EuclideanSpace.proj (𝕜 := ℝ) a).iteratedFDeriv_comp_left
        ((cutCoord_smooth χ hτ).contDiffAt) hi']
      refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
      have hp : ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) a‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
        rw [one_mul]
        exact PiLp.norm_apply_le w a
      refine (mul_le_mul hp (hcj n le_rfl) (norm_nonneg _) zero_le_one).trans ?_
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (by rw [hK]; linarith) hpow
    | none =>
      have he : fineFun χ τ none = plainFun (d := d) none ∘ cutCoord χ τ := rfl
      have hmaps : MapsTo (cutCoord (d := d) χ τ) univ (Metric.ball (0 : Amb d) (1/2)) := by
        intro w _
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_le_of_lt (norm_cutCoord_le χ hτ w) (by linarith)
      have h := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := plainFun (d := d) none)
        (f := cutCoord χ τ) (n := n) (s := univ) (t := Metric.ball (0 : Amb d) (1/2))
        (x := y) (C := Γp) (D := Γc * τ⁻¹) (plainFun_smooth none)
        (cutCoord_smooth χ hτ).contDiffOn hi' Metric.isOpen_ball.uniqueDiffOn uniqueDiffOn_univ
        hmaps (mem_univ _) (fun i hi => by
          rw [iteratedFDerivWithin_of_isOpen i Metric.isOpen_ball (hmaps (mem_univ y))]
          exact hΓp none _ hcut i (hi.trans hn))
        (fun i hi1 hi => by
          rw [iteratedFDerivWithin_univ, mul_pow]
          refine (hcj i hi).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hinv0 i))
          exact le_self_pow₀ hΓc1 (by omega))
      rw [iteratedFDerivWithin_univ] at h
      rw [he]
      refine h.trans ?_
      rw [mul_pow, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hpow
      have hf : (n.factorial : ℝ) ≤ (Nat.factorial 8 : ℝ) := by
        exact_mod_cast Nat.factorial_le hn
      have := mul_le_mul (mul_le_mul_of_nonneg_right hf hΓp0) (pow_le_pow_right₀ hΓc1 hn)
        (pow_nonneg hΓc0 n) (mul_nonneg (Nat.cast_nonneg _) hΓp0)
      exact this.trans (by rw [hK]; linarith)

end SigmaModel.SpinLiftDifference
