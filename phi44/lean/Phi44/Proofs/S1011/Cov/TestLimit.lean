module

public import Phi44.Proofs.S1011.Cov.GridLimit
public import Phi44.Proofs.S1011.Cov.TestComparison

/-! Limit of the tested reference terms as the scheduled mass tends to zero (paper line 3085). -/

namespace Phi44.Proofs

open Filter MeasureTheory UnitAddTorus
open scoped Topology

private theorem referenceTest_continuous (s : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (ϑ : C(UnitAddTorus (Fin 4), ℝ)) :
    Continuous (fun (u : {v : ℝ // 0 < v} × {t : ℝ // 0 ≤ t}) =>
      covariance_referenceTest s δ u.1.val u.2.val ϑ hδ u.1.property u.2.property) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let X := {v : ℝ // 0 < v} × {t : ℝ // 0 ≤ t}
  let Y := UnitAddTorus (Fin 4)
  change Continuous (fun p : X × Y =>
    ϑ (s • p.2) * covariance_torusBlockWeight s p.2 *
      (covariance_torusSmoothing p.2 / 64 - ((s : ℝ) ^ 2 * covariance_torusSmoothing p.2) /
        (p.1.1.val * max δ ((s : ℝ) ^ 2 * covariance_torusDispersion p.2) +
          p.1.2.val * covariance_torusSmoothing p.2)))
  have hb : Continuous (fun p : X × Y => covariance_torusSmoothing p.2) := covariance_torusSmoothing.continuous.comp continuous_snd
  have hd : Continuous (fun p : X × Y => covariance_torusDispersion p.2) := covariance_torusDispersion.continuous.comp continuous_snd
  have hν : Continuous (fun p : X × Y => p.1.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have ht : Continuous (fun p : X × Y => p.1.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  refine ((ϑ.continuous.comp ((continuous_nsmul s).comp continuous_snd)).mul
    ((covariance_torusBlockWeight s).continuous.comp continuous_snd)).mul
    ((hb.div_const _).sub ((continuous_const.mul hb).div ((hν.mul (continuous_const.max (continuous_const.mul hd))).add
      (ht.mul hb)) fun p => ?_))
  have h₁ := mul_pos p.1.1.property (hδ.trans_le (le_max_left _ ((s : ℝ) ^ 2 * covariance_torusDispersion p.2)))
  have h₂ := mul_nonneg p.1.2.property ((by norm_num : (0 : ℝ) ≤ 3 / 4).trans
    (covariance_torusSmoothing_bounds p.2).1)
  exact (add_pos_of_pos_of_nonneg h₁ h₂).ne'

private theorem grid_average_bound {n : ℕ} [NeZero n] (F : C(UnitAddTorus (Fin 4), ℝ)) :
    ‖(n : ℝ)⁻¹ ^ 4 * ∑ j : TorusSite n, F (covariance_momentumQuotient (torusMomentum j))‖ ≤ ‖F‖ := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [norm_mul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (n : ℝ)⁻¹ ^ 4 * ∑ j : TorusSite n, ‖F (covariance_momentumQuotient (torusMomentum j))‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (n : ℝ)⁻¹ ^ 4 * ∑ _ : TorusSite n, ‖F‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => F.norm_coe_le_norm _) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        show Fintype.card (TorusSite n) = n ^ 4 by simp [TorusSite, ZMod.card]]
      push_cast
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hn, one_pow, one_mul]

/-- The normalized grid averages are uniformly bounded as functionals on continuous tests,
so grid convergence also holds for a sequence converging uniformly to its limiting test. -/
public theorem covariance_grid_average_tendsto_of_test_tendsto (hR : RiemannSum.ofCellOscillation.Stmt)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) [∀ M, NeZero (n M)]
    {F : ℕ → C(UnitAddTorus (Fin 4), ℝ)} {f : C(UnitAddTorus (Fin 4), ℝ)}
    (hF : Tendsto F atTop (𝓝 f)) :
    Tendsto (fun M => (n M : ℝ)⁻¹ ^ 4 *
      ∑ j : TorusSite (n M), F M (covariance_momentumQuotient (torusMomentum j))) atTop
      (𝓝 (∫ p, f p)) := by
  let avg (M : ℕ) (H : C(UnitAddTorus (Fin 4), ℝ)) :=
    (n M : ℝ)⁻¹ ^ 4 * ∑ j : TorusSite (n M), H (covariance_momentumQuotient (torusMomentum j))
  have he (M : ℕ) : avg M (F M - f) = avg M (F M) - avg M f := by
    simp only [avg, ContinuousMap.sub_apply, Finset.sum_sub_distrib, mul_sub]
  have hzero : Tendsto (fun M => avg M (F M - f)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (Filter.Eventually.of_forall fun M => grid_average_bound (F M - f))
    simpa only [sub_self, norm_zero] using (hF.sub (tendsto_const_nhds (x := f))).norm
  have h₁ : Tendsto (fun M => avg M f) atTop (𝓝 (∫ p, f p)) := covariance_grid_average_tendsto hR hn f
  refine ((zero_add (∫ p, f p)) ▸ hzero.add h₁).congr fun M => ?_
  rw [he, sub_add_cancel]

/-- The reference-grid term converges when the mass and stiffness coordinates converge. -/
public theorem covariance_referenceTest_limit (hR : RiemannSum.ofCellOscillation.Stmt)
    (s : ℕ) {δ : ℝ} (hδ : 0 < δ) (ϑ : C(UnitAddTorus (Fin 4), ℝ))
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) [∀ M, NeZero (n M)]
    {ν t : ℕ → ℝ} {ν₀ : ℝ} (hν : ∀ M, 0 < ν M) (ht : ∀ M, 0 ≤ t M) (hν₀ : 0 < ν₀)
    (hνlim : Tendsto ν atTop (𝓝 ν₀)) (htlim : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun M => (n M : ℝ)⁻¹ ^ 4 *
      ∑ j : TorusSite (n M), covariance_referenceTest s δ (ν M) (t M) ϑ hδ (hν M) (ht M)
        (covariance_momentumQuotient (torusMomentum j))) atTop
      (𝓝 (∫ p, covariance_referenceTest s δ ν₀ 0 ϑ hδ hν₀ le_rfl p)) := by
  apply covariance_grid_average_tendsto_of_test_tendsto hR hn
  have h₁ : Tendsto (fun M => (⟨ν M, hν M⟩ : {v : ℝ // 0 < v})) atTop (𝓝 ⟨ν₀, hν₀⟩) :=
    tendsto_subtype_rng.mpr hνlim
  have h₂ : Tendsto (fun M => (⟨t M, ht M⟩ : {t : ℝ // 0 ≤ t})) atTop (𝓝 ⟨0, le_rfl⟩) :=
    tendsto_subtype_rng.mpr htlim
  exact (referenceTest_continuous s hδ ϑ).continuousAt.tendsto.comp (h₁.prodMk_nhds h₂)

end Phi44.Proofs
