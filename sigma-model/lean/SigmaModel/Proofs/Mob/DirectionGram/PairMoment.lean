module

public import SigmaModel.Proofs.Mob.DirectionGram.ProfilePair
public import SigmaModel.Proofs.Mob.DirectionGram.WeightedPair

/-! Full-law pairing error before conditioning, L5555–L5557. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.MobTrialPairing

open MobTrialGradientProof

noncomputable section

/-- Integrands in the pairing estimate are bounded and measurable, and their
difference is bounded in the full-law moment by the averaged direction error. -/
theorem full_pair_moment {Ω I : Type} [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    {n : ℕ} (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ≥0) (hp : 1 ≤ p) (e : Ω → Amb n) (y : I → Ω → Amb n)
    (he : Measurable e) (hy : ∀ i, Measurable (y i))
    (hen : ∀ q, ‖e q‖ ≤ 1) (hyn : ∀ i q, ‖y i q‖ ≤ 1)
    (heu : ∀ᵐ q ∂μ, ‖e q‖ = 1)
    (w : I → ℂ) (T : ℂ) (lam W Cl Cd ε : ℝ)
    (hlam : 0 ≤ lam) (hW : 0 ≤ W) (hCl : 0 ≤ Cl) (hCd : 0 ≤ Cd)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hscale : |lam-1| ≤ Cl*ε)
    (hw : ∀ i, ‖w i‖ ≤ (Fintype.card I : ℝ)⁻¹*W)
    (hT : ‖(∑ i, w i)-T‖ ≤ 8*W*ε)
    (hchord : SpinLpLe μ p (fun q => average fun i => ‖y i q-e q‖) (Cd*ε)) :
    let f := fun q => (lam : ℂ) * ∑ i, w i *
      (firstCoord (Matrix.toEuclideanLin (mobTrialRotation (e q)) (y i q)) : ℂ)
    let g := fun q => (firstCoord (Matrix.toEuclideanLin (mobTrialRotation (e q)) (e q)) : ℂ)*T
    Measurable f ∧ Measurable g ∧ (∃ K, ∀ q, ‖f q‖ ≤ K) ∧ (∃ K, ∀ q, ‖g q‖ ≤ K) ∧
      eLpNorm (f-g) (p : ℝ≥0∞) μ ≤
        ENNReal.ofReal ((2*(1+Cl)*W*Cd+(Cl+8)*W)*ε) := by
  dsimp only
  let R := fun e z : Amb n => firstCoord (Matrix.toEuclideanLin (mobTrialRotation e) z)
  let f := fun q => (lam : ℂ) * ∑ i, w i * (R (e q) (y i q) : ℂ)
  let g := fun q => (R (e q) (e q) : ℂ)*T
  let i₀ : Fin n := ⟨0,hn⟩
  have hR (z : Ω → Amb n) (hz : Measurable z) :
      Measurable (fun q => R (e q) (z q)) := by
    simp_rw [R, rotation_first_apply hn]
    have hi : Measurable (fun q => inner ℝ (e q) (z q)) :=
      (continuous_fst.inner continuous_snd).measurable.comp (he.prodMk hz)
    exact hi.sub (((PiLp.continuous_apply 2 _ i₀).measurable.comp he).mul
      ((PiLp.continuous_apply 2 _ i₀).measurable.comp hz))
  have hf : Measurable f := measurable_const.mul
    (Finset.measurable_sum _ fun i _ => measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (hR _ (hy i))))
  have hg : Measurable g :=
    (Complex.continuous_ofReal.measurable.comp (hR _ he)).mul measurable_const
  have hRnorm (q : Ω) (z : Amb n) (hz : ‖z‖ ≤ 1) : |R (e q) z| ≤ 2 := by
    have hh := rotation_first_sub hn (e q) z 0 (hen q)
    have h0 : R (e q) 0 = 0 := by simp [R, firstCoord, hn]
    change |R (e q) z - R (e q) 0| ≤ 2*‖z-0‖ at hh
    rw [h0, sub_zero, sub_zero] at hh
    exact hh.trans (by linarith)
  have hfb : ∃ K, ∀ q, ‖f q‖ ≤ K := by
    refine ⟨lam * ∑ i, ‖w i‖*2, fun q => ?_⟩
    simp only [f, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hlam
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hRnorm q _ (hyn i q)) (norm_nonneg _)
  have hgb : ∃ K, ∀ q, ‖g q‖ ≤ K := by
    refine ⟨2*‖T‖, fun q => ?_⟩
    simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hRnorm q _ (hen q)) (norm_nonneg _)
  refine ⟨hf,hg,hfb,hgb,?_⟩
  let A : ℝ := 2*(1+Cl)*W
  let D : ℝ := (Cl+8)*W*ε
  let F : Ω → ℝ := fun q => average fun i => ‖y i q-e q‖
  have hA : 0 ≤ A := by positivity
  have hD : 0 ≤ D := by positivity
  have hF : SpinLpLe μ p (A • F + fun _ => D) (|A| * (Cd*ε)+D) :=
    (hchord.smul A).add hp (SpinLpLe.uniform stronglyMeasurable_const
      (fun _ => Real.norm_of_nonneg hD |>.le)) (by positivity) hD
  have hpoint : ∀ᵐ q ∂μ, ‖(f-g) q‖ ≤ ‖(A • F + (fun _ : Ω => D)) q‖ := by
    filter_upwards [heu] with q hq
    let a := R (e q) (e q)
    have ha : a = ‖Matrix.toEuclideanLin (mobTrialRotation (e q)) (e q)‖^2 :=
      rotation_first_self hn _ hq
    have ha₀ : 0 ≤ a := by rw [ha]; positivity
    have ha₁ : a ≤ 1 := by
      rw [ha, rotation_sq hn _ hq, projection_diag]
      nlinarith [sq_nonneg (e q i₀)]
    have hdiff (i : I) : |R (e q) (y i q)-a| ≤ 2*‖y i q-e q‖ :=
      rotation_first_sub hn _ _ _ (hen q)
    have havg : average (fun i => |R (e q) (y i q)-a|) ≤ 2*F q := by
      simp only [F, MobTrialGradientProof.average, smul_eq_mul]
      rw [mul_left_comm 2, Finset.mul_sum (a := (2 : ℝ))]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hdiff i) (by positivity)
    have h := weighted_pair_error w (fun i => R (e q) (y i q)) T a lam W Cl ε
      ha₀ ha₁ hlam hW hCl hε hε₁ hscale hw hT
    have hpos : 0 ≤ F q := by
      unfold F MobTrialGradientProof.average
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    change ‖f q-g q‖ ≤ ‖A*F q+D‖
    rw [Real.norm_of_nonneg (by positivity)]
    refine h.trans ?_
    dsimp [A,D]
    nlinarith [mul_le_mul_of_nonneg_left havg (show 0 ≤ (1+Cl)*W by positivity)]
  refine (eLpNorm_mono_ae (hf.sub hg).aestronglyMeasurable hpoint).trans (hF.2.trans_eq ?_)
  rw [abs_of_nonneg hA]
  congr 1
  unfold A D
  ring

end

end SigmaModel.MobTrialPairing
