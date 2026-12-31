module

public import Phi44.Proofs.S1011.Cov.TestLimit
public import Phi44.Proofs.S1011.Cov.DepthLimit
public import Phi44.Proofs.S1011.Cov.TorusComparison

/-! The momentum covariance estimate against continuous nonnegative tests after
the volume limit, as in paper lines 3081–3088. -/

namespace Phi44.Proofs

open Filter MeasureTheory UnitAddTorus
open scoped Topology ENNReal

private theorem cast_gridSpecrum {N N' : ℕ} [NeZero N] [NeZero N'] (h : N = N')
    (mass g : ℝ) : covariance_spinSpectrum N mass g = covariance_spinSpectrum N' mass g := by
  subst N'
  rfl

private theorem unscale_aliasA {s : ℕ} {ν t : ℝ} {q : Fin 4 → ℝ} (k : Fin 4 → Fin s) :
    (aliasA s ν t q k)⁻¹ =
      (1 - omegaSymbol (aliasMomentum s q k) / 64) /
        (ν * (s : ℝ) ^ 2 * omegaSymbol (aliasMomentum s q k) +
          t * (1 - omegaSymbol (aliasMomentum s q k) / 64)) := by
  let B := 1 - omegaSymbol (aliasMomentum s q k) / 64
  have hb : (3 / 4 : ℝ) ≤ B := by
    have hh := (covariance_torusSmoothing_bounds (covariance_momentumQuotient (aliasMomentum s q k))).1
    rwa [covariance_torusSmoothing_eval] at hh
  have hB : B ≠ 0 := (lt_of_lt_of_le (by norm_num) hb).ne'
  let X := ν * (s : ℝ) ^ 2 * omegaSymbol (aliasMomentum s q k)
  change (X / B + t)⁻¹ = B / (X + t * B)
  rw [show X / B + t = (X + t * B) / B by field_simp [hB], inv_div]

private theorem weighted_scaled_sum_abs_le {N : ℕ} [NeZero N]
    {f e : TorusSite N → ℝ} (h : ∀ j, 0 ≤ f j) {B : ℝ}
    (he : ∀ j, f j ≠ 0 → |e j| ≤ B) :
    |(N : ℝ)⁻¹ ^ 4 * ∑ j, f j * e j| ≤ B * ((N : ℝ)⁻¹ ^ 4 * ∑ j, f j) := by
  have hn : 0 ≤ (N : ℝ)⁻¹ ^ 4 := by positivity
  rw [abs_mul, abs_of_nonneg hn, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hn
  calc
    _ ≤ ∑ j, |f j * e j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, B * f j := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : f j = 0
      · simp only [hj, zero_mul, abs_zero, mul_zero, le_refl]
      · rw [abs_mul, abs_of_nonneg (h j), mul_comm B]
        exact mul_le_mul_of_nonneg_left (he j hj) (h j)
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- At fixed scale, the tested estimate on the tuned tori passes to the
critical spectral measure. All moment integrals are at square-integrable waves. -/
public theorem covariance_integrated_bound (hchain : LevelLawChain.Stmt)
    (ha : GaussianReference.alias.Stmt) (hp : GaussianReference.planeWave.Stmt)
    (hf : TorusFourier.Stmt) (hR : RiemannSum.ofCellOscillation.Stmt)
    {D : TunedSetup} {g E : ℝ} (T : TunedFlow D g)
    (hb : 3 ≤ D.b) (ho : Odd D.b) (hQ : Even D.Q) (hθ : D.θ ≤ 1) (hg : 0 < g)
    (hlocal : ConvergesLocallyWithMoments (fun M => torusLaw (D.side M) (T.gibbs M)) (criticalLaw g))
    (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hν₀ : 0 < T.critNu m)
    (hsmall : E * T.critG m ^ 2 < (2 * (36 / δ))⁻¹)
    (hfin : ∀ᶠ M in atTop,
      SubGaussianMoments D.b D.Q M E (T.lam M) g M ∧
        ∀ j : TorusSite (D.levSide M m),
          MemLp (wave j) 2 (T.law M m) ∧ 0 < sqNorm (T.law M m) (wave j) ∧
          ‖(((sqNorm (T.law M m) (wave j)).toReal)⁻¹ : ℂ) -
              (convSymbol (refCov D.b m (D.levSide M m) (T.nu M m)
                (schedAt D.b M D.θ m)) j)⁻¹‖ ≤ E * T.coup M m ^ 2)
    {Ghat : (Fin 4 → ℝ) → ℝ} (hG : IsCriticalSpectralDensity g Ghat)
    (hG₀ : ∀ᵐ p ∂volume.restrict brillouinZone, 0 ≤ Ghat p)
    (ϑ : C(UnitAddTorus (Fin 4), ℝ)) (hϑ : ∀ p, 0 ≤ ϑ p)
    (hcut : ∀ p, ϑ p ≠ 0 → δ ≤ covariance_torusDispersion p) :
    let s := D.b ^ m
    |(s : ℝ) ^ 2 * (
      (∫ p, covariance_spinTest s ϑ p ∂(covariance_criticalSpectrum Ghat hG.1 : Measure _)) +
      ∫ p, covariance_referenceTest s δ (T.critNu m) 0 ϑ hδ hν₀ le_rfl p)| ≤
        (2 * (36 / δ) ^ 2 * (E * T.critG m ^ 2)) * (∫ p, ϑ p) := by
  intro s
  let n (M : ℕ) := s * D.levSide M m
  have hn_eq (M : ℕ) (hm : m ≤ M) : D.side M = n M :=
    covariance_levelSide_split D.b D.Q M m hm
  let : ∀ M, NeZero (n M) := fun M => inferInstanceAs (NeZero (D.b ^ m * D.levSide M m))
  let : ∀ M, NeZero (D.levSide M m) := fun M => inferInstanceAs (NeZero (D.levSide M m))
  have hNlim := covariance_levelSide_tendsto (D := D) (by omega) m
  have hnlim : Tendsto n atTop atTop := by
    apply tendsto_atTop_mono _ hNlim
    intro M
    exact Nat.le_mul_of_pos_left _ (NeZero.pos s)
  let ν (M : ℕ) := max (T.critNu m / 2) (T.nu M m)
  let t (M : ℕ) := max 0 (schedAt D.b M D.θ m)
  have hν (M : ℕ) : 0 < ν M := (half_pos hν₀).trans_le (le_max_left _ _)
  have ht (M : ℕ) : 0 ≤ t M := le_max_left _ _
  have hνlim : Tendsto ν atTop (𝓝 (T.critNu m)) := by
    simpa only [max_eq_right (half_le_self hν₀.le)] using
      (tendsto_const_nhds (x := T.critNu m / 2)).max (T.tendsto_nu m)
  have htlim : Tendsto t atTop (𝓝 0) := by
    simpa only [max_self] using (tendsto_const_nhds (x := 0)).max (covariance_schedAt_tendsto (D := D) (by omega) m)
  have hνeq : ∀ᶠ M in atTop, ν M = T.nu M m :=
    ((T.tendsto_nu m).eventually (Ioi_mem_nhds (half_lt_self hν₀))).mono fun M hM => max_eq_right hM.le
  have hPair : ∀ᶠ M in atTop, ∀ x y : TorusSite (D.side M),
      Integrable (fun φ => φ x * φ y) (T.gibbs M) :=
    hfin.mono fun M hM x y =>
      let hspin := (covariance_subGaussian_L2 hM.1).2
      (hspin x).integrable_mul (hspin y)
  have hweak := covariance_tuned_spectrum_tendsto hf T hlocal hPair hG hG₀
  have hweak' : Tendsto (fun M => covariance_spinSpectrum (n M) (T.lam M) g) atTop
      (𝓝 (covariance_criticalSpectrum Ghat hG.1)) :=
    hweak.congr' ((eventually_ge_atTop m).mono fun M hM => cast_gridSpecrum (hn_eq M hM) _ _)
  have hspinLim := FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hweak'
    (BoundedContinuousFunction.mkOfCompact (covariance_spinTest s ϑ))
  have hrefLim := covariance_referenceTest_limit hR s hδ ϑ hnlim hν ht hν₀ hνlim htlim
  have htestLim := covariance_grid_average_tendsto hR hNlim ϑ
  have heLim := ((T.tendsto_coup m).pow 2).const_mul E
  have hbLim := (heLim.const_mul (2 * (36 / δ) ^ 2)).mul htestLim
  apply le_of_tendsto_of_tendsto (((hspinLim.add hrefLim).const_mul ((s : ℝ) ^ 2)).abs) hbLim
  filter_upwards [hfin, eventually_ge_atTop (max 1 m), hνeq, heLim.eventually (gt_mem_nhds hsmall)]
    with M hM hdepth hνM hE
  have hM₁ : 1 ≤ M := (le_max_left _ _).trans hdepth
  have hmm : m ≤ M := (le_max_right _ _).trans hdepth
  obtain ⟨r, hr⟩ := T.isFlowCoords M hM₁
  have hcoords := hr m hmm (T.lam M) (Set.mem_singleton _)
  have htM : t M = schedAt D.b M D.θ m := max_eq_right hcoords.1.1.1.le
  have hθ₁ : D.θ ≤ 1 := hθ
  let f (j : TorusSite (D.levSide M m)) := ϑ (covariance_momentumQuotient (torusMomentum j))
  let W (j : TorusSite (D.levSide M m)) :=
    (∫ φ, ‖wave j φ‖ ^ 2 ∂T.law M m) -
      (tau D.b m + ∑ k : Fin 4 → Fin s, aliasF s (torusMomentum j) k ^ 2 /
        aliasA s (T.nu M m) (schedAt D.b M D.θ m) (torusMomentum j) k)
  have hbound := weighted_scaled_sum_abs_le (f := f) (e := W) (fun j => hϑ _) <|
    fun j hj => covariance_tuned_torus_comparison ha hp hf T hb ho hQ hθ₁ hM₁ hmm j hδ
      (by simpa only [f, covariance_torusDispersion_eval] using hcut _ hj) hE.le
      (hM.2 j).1 (hM.2 j).2.1 (hM.2 j).2.2
  have heq := covariance_grid_test_identity (N := D.levSide M m) (s := s) ho.pow
    (T.lam M) g δ (ν M) (t M) hδ (hν M) (ht M) ϑ hcut
  dsimp only at heq
  change |(s : ℝ) ^ 2 * (
    (∫ p, covariance_spinTest s ϑ p ∂(covariance_spinSpectrum (s * D.levSide M m) (T.lam M) g : Measure _)) +
    ((↑(s * D.levSide M m) : ℝ)⁻¹) ^ 4 * ∑ l : TorusSite (s * D.levSide M m),
      covariance_referenceTest s δ (ν M) (t M) ϑ hδ (hν M) (ht M)
        (covariance_momentumQuotient (torusMomentum l)))| ≤
    (2 * (36 / δ) ^ 2 * (E * T.coup M m ^ 2)) * ((D.levSide M m : ℝ)⁻¹ ^ 4 * ∑ j, f j)
  rw [← heq]
  convert hbound using 3
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  dsimp only [W]
  have hY := covariance_level_symbol hchain hp hg ho hM.1 m hmm j
  dsimp only at hY
  simp_rw [covariance_aliasIndex_momentum (N := levelSide D.Q D.b M m) j] at hY
  refine Eq.trans ?_ (congrArg (fun x : ℝ => x -
    (tau D.b m + ∑ k : Fin 4 → Fin s, aliasF s (torusMomentum j) k ^ 2 /
      aliasA s (T.nu M m) (schedAt D.b M D.θ m) (torusMomentum j) k)) hY.symm)
  rw [hνM, htM]
  let q := torusMomentum j
  let f' (k : Fin 4 → Fin s) := aliasF s q k ^ 2
  let B (k : Fin 4 → Fin s) := 1 - omegaSymbol (aliasMomentum s q k) / 64
  let R (k : Fin 4 → Fin s) := B k / (ν M * (s : ℝ) ^ 2 * omegaSymbol (aliasMomentum s q k) + t M * B k)
  let Y (k : Fin 4 → Fin s) := (B k) ^ 2 *
    (∫ φ, ‖wave (covariance_aliasIndex j k) φ‖ ^ 2 ∂torusGibbs (s * D.levSide M m) (T.lam M) g)
    + B k / 64
  have href (k : Fin 4 → Fin s) : f' k / aliasA s (T.nu M m) (schedAt D.b M D.θ m) q k = f' k * R k := by
    dsimp only [R, B]
    rw [hνM, htM, div_eq_mul_inv (f' k), unscale_aliasA]
  have hscale (k : Fin 4 → Fin s) : (s : ℝ) ^ 2 * B k /
      (T.nu M m * (s : ℝ) ^ 2 * omegaSymbol (aliasMomentum s q k) + schedAt D.b M D.θ m * B k) =
        (s : ℝ) ^ 2 * R k := by dsimp only [R]; rw [hνM, htM, mul_div_assoc]
  have hα : ∀ k : Fin 4 → Fin s, f' k *
      (Y k - (s : ℝ) ^ 2 * B k /
        (T.nu M m * (s : ℝ) ^ 2 * omegaSymbol (aliasMomentum s q k) + schedAt D.b M D.θ m * B k)) =
        f' k * Y k - (s : ℝ) ^ 2 * (f' k * R k) := by
    intro k
    rw [hscale]
    ring
  change (s : ℝ)⁻¹ ^ 2 * (∑ k, f' k *
      (Y k - (s : ℝ) ^ 2 * B k /
        (T.nu M m * (s : ℝ) ^ 2 * omegaSymbol (aliasMomentum s q k) + schedAt D.b M D.θ m * B k))) =
    tau D.b m + (s : ℝ)⁻¹ ^ 2 * (∑ k, f' k * Y k) -
      (tau D.b m + ∑ k, f' k / aliasA s (T.nu M m) (schedAt D.b M D.θ m) q k)
  simp_rw [hα, href, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hs : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
  rw [mul_sub, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs, one_pow, one_mul]
  ring

end Phi44.Proofs
