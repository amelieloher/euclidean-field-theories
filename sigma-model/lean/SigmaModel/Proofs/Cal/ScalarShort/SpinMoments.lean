module

public import SigmaModel.Proofs.Cal.ScalarShort.Moments
public import SigmaModel.Proofs.Cal.RelativeTail.Lp
public import SigmaModel.Proofs.Cal.ScalarLong.Norms
public import SigmaModel.Proofs.Grad.ResidualPoincare.Cutoff
public import SigmaModel.Proofs.Grad.HistoryBlock.Derivative
public import SigmaModel.Proofs.Compact.Quartic.Quadratic

/-!
# Spin average fluctuations for CalScalarShort, P2:L5025–5029

The site gradient of a weighted sum of one coordinate of the spins costs the
square of the weight. This estimate and the power test give all finite moments.
-/

public section

namespace SigmaModel.CalScalarShort

open MeasureTheory Compact Grad GradHistoryBlock
open scoped ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

private def coordAverage (w : I → ℝ) (k : Fin n) : (I → Amb n) →L[ℝ] ℝ :=
  ∑ x, w x • ((EuclideanSpace.proj k).comp (ContinuousLinearMap.proj x))

omit [DecidableEq I] in
private theorem coordAverage_apply (w : I → ℝ) (k : Fin n) (v : I → Amb n) :
    coordAverage w k v = ∑ x, w x * v x k := by
  simp [coordAverage, smul_eq_mul]

private def hats (v : I → Amb n) : I → Amb n := fun x => hat (v x)

omit [DecidableEq I] in
private theorem hats_smooth {v : I → Amb n} (hv : ∀ x, v x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) hats v :=
  contDiffAt_pi.mpr (GradResidualPoincare.contDiffAt_hat_apply hv)

private theorem hats_spinDir (q : Config I n) (x : I) (k : Fin n) :
    fderiv ℝ hats (Bg.ambientConfig q) (spinDir q x k) = spinDir q x k := by
  have hv : ∀ y, Bg.ambientConfig q y ≠ 0 := fun y => CompactMinimumTools.spin_ne_zero (q y)
  have hd := (hats_smooth hv).differentiableAt (by simp)
  funext y
  let L : (I → Amb n) →L[ℝ] Amb n := ContinuousLinearMap.proj y
  have h₁ : HasFDerivAt (fun v => hats v y)
      ((ContinuousLinearMap.proj y).comp (fderiv ℝ hats (Bg.ambientConfig q)))
      (Bg.ambientConfig q) := L.hasFDerivAt.comp (Bg.ambientConfig q) hd.hasFDerivAt
  have h₂ : HasFDerivAt (fun v => hats v y)
      ((fderiv ℝ hat (q y : Amb n)).comp (ContinuousLinearMap.proj y))
      (Bg.ambientConfig q) :=
    (((CompactMinimumTools.hat_contDiffAt (hv y)).differentiableAt (by simp)).hasFDerivAt).comp
      (Bg.ambientConfig q) L.hasFDerivAt
  have h := congrArg (fun L : (I → Amb n) →L[ℝ] Amb n => L (spinDir q x k))
    (h₁.unique h₂)
  rw [CompactQuartic.hat_fderiv_unit] at h
  change (fderiv ℝ hats (Bg.ambientConfig q)) (spinDir q x k) y =
    CompactQuartic.tangentProjection (q y) (spinDir q x k y) at h
  rw [h]
  have ht := tangent_spinDir q x k y
  simp [CompactQuartic.tangentProjection, ht]

private theorem power_data (w : I → ℝ) (k : Fin n) (c : ℝ) (m : ℕ) :
    let f := fun q : Config I n => coordAverage w k (Bg.ambientConfig q) - c
    let H := fun q : Config I n => ((f q)^m : ℝ)
    let G := fun q => (H q : ℂ)
    (∀ A, ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension G) (ambientChart A)) ∧
    ∀ q x, complexSiteSq G q x ≤ n * (m : ℝ)^2 * |f q|^(2*m-2) * (w x)^2 := by
  dsimp only
  let f := fun q : Config I n => coordAverage w k (Bg.ambientConfig q) - c
  let G := fun q : Config I n => ((f q)^m : ℝ)
  let F := fun v : I → Amb n => coordAverage w k (hats v) - c
  let J := fun v : I → Amb n => ((F v)^m : ℝ)
  have hs {v : I → Amb n} (hv : ∀ x, v x ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) F v :=
    ((coordAverage w k).contDiff.contDiffAt.comp v (hats_smooth hv)).sub contDiffAt_const
  have he {v : I → Amb n} (hv : ∀ x, v x ≠ 0) :
      normalizedExtension (fun q => (G q : ℂ)) =ᶠ[𝓝 v]
        fun u => (J u : ℂ) := by
    have ho : IsOpen {v : I → Amb n | ∀ x, v x ≠ 0} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun x => isOpen_ne_fun (continuous_apply x) continuous_const
    filter_upwards [ho.mem_nhds hv] with u hu
    change ∀ x, u x ≠ 0 at hu
    rw [normalizedExtension, dite_eq_left hu]
    rfl
  refine ⟨?_, ?_⟩
  · intro A v hv
    have hj : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => (J u : ℂ)) v :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp v ((hs hv.1).pow m)
    exact (hj.congr_of_eventuallyEq (he hv.1)).contDiffWithinAt
  · intro q x
    have hv : ∀ y, Bg.ambientConfig q y ≠ 0 := fun y => CompactMinimumTools.spin_ne_zero (q y)
    have hF := (hs hv).differentiableAt (by simp)
    have hD := ((Complex.ofRealCLM.hasFDerivAt).comp _
      (hF.hasFDerivAt.pow m)).congr_of_eventuallyEq (he hv)
    have hdiff := hD.differentiableAt
    rw [complexSiteSq_eq _ _ _ hdiff]
    have hFq : F (Bg.ambientConfig q) = f q := by
      have h : hats (Bg.ambientConfig q) = Bg.ambientConfig q := by
        funext y
        change hat (q y : Amb n) = (q y : Amb n)
        simp [hat]
      rw [show F (Bg.ambientConfig q) = coordAverage w k (hats (Bg.ambientConfig q)) - c by rfl, h]
    have hFd : ∀ j, fderiv ℝ F (Bg.ambientConfig q) (spinDir q x j) =
        coordAverage w k (spinDir q x j) := by
      intro j
      have hH := ((hats_smooth hv).differentiableAt (by simp)).hasFDerivAt
      have hF' : HasFDerivAt F ((coordAverage w k).comp (fderiv ℝ hats
          (Bg.ambientConfig q))) (Bg.ambientConfig q) :=
        ((coordAverage w k).hasFDerivAt.comp _ hH).sub_const c
      rw [hF'.fderiv]
      simp only [ContinuousLinearMap.comp_apply, hats_spinDir]
    calc
      _ ≤ ∑ _j : Fin n, (m : ℝ)^2 * |f q|^(2*m-2) * (w x)^2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [hD.fderiv]
        simp only [ContinuousLinearMap.comp_apply, smul_apply,
          Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs, smul_eq_mul, hFq, hFd]
        have hnorm : |coordAverage w k (spinDir q x j)| ≤ |w x| := by
          rw [coordAverage_apply, Finset.sum_eq_single x]
          · rw [abs_mul, spinDir, Pi.single_eq_same]
            have h := countSq_spinDir_le q x j
            unfold countSq at h
            have hh := Finset.single_le_sum (f := fun y => ‖spinDir q x j y‖^2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
            have h' := hh.trans h
            rw [spinDir, Pi.single_eq_same] at h'
            have h1 : ‖Bg.spinProj (q x : Amb n) (EuclideanSpace.single j 1)‖ ≤ 1 := by
              nlinarith [norm_nonneg (Bg.spinProj (q x : Amb n) (EuclideanSpace.single j 1))]
            exact mul_le_of_le_one_right (abs_nonneg _) ((PiLp.norm_apply_le _ k).trans h1)
          · intro y _ hy
            simp [spinDir, hy]
          · simp
        have hmul : 2*m-2 = (m-1)*2 := by omega
        rw [hmul, pow_mul]
        simp only [abs_mul, mul_pow]
        refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hnorm 2)
          (sq_nonneg _)).trans_eq ?_
        rw [nsmul_eq_mul, sq_abs, sq_abs, mul_pow, ← abs_pow (f q), sq_abs]
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, f]
        ring

private theorem centered_powers (μ : Measure (Config I n)) [IsProbabilityMeasure μ]
    (A : Set (Config I n)) (w : I → ℝ) (k : Fin n) {S : ℝ} (hS : 0 ≤ S)
    (hP : ∀ G : Config I n → ℂ,
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension G) (ambientChart A) →
      varL2 μ G ≤ S * ∫ q, ∑ x, complexSiteSq G q x ∂μ) :
    let u := fun q : Config I n => coordAverage w k (Bg.ambientConfig q)
    let f := fun q => u q - ∫ q', u q' ∂μ
    let varianceScale := S*n*(∑ x, (w x)^2)
    Continuous f ∧ (∫ q, |f q|^2 ∂μ) ≤ varianceScale ∧
      ∀ m : ℕ, 2 ≤ m → (∫ q, |f q|^(2*m) ∂μ) ≤
        (∫ q, |f q|^m ∂μ)^2 + varianceScale * (m : ℝ)^2 * (∫ q, |f q|^(2*m-2) ∂μ) := by
  dsimp only
  let u := fun q : Config I n => coordAverage w k (Bg.ambientConfig q)
  let c := ∫ q, u q ∂μ
  let f := fun q => u q-c
  let T := ∑ x, (w x)^2
  have hu : Continuous u := (coordAverage w k).continuous.comp (continuous_pi fun x =>
    continuous_subtype_val.comp (continuous_apply x))
  have hf : Continuous f := hu.sub continuous_const
  have hint (m : ℕ) : Integrable (fun q => f q ^ m) μ :=
    (hf.pow m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have habs (m : ℕ) : Integrable (fun q => |f q| ^ m) μ :=
    (hf.abs.pow m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcf : (∫ q, f q ∂μ) = 0 := by
    dsimp [f]
    rw [integral_sub (hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self _
  have hvar (m : ℕ) :
      (∫ q, |f q|^(2*m) ∂μ) - (∫ q, f q^m ∂μ)^2 ≤
        S*n*T * (m : ℝ)^2 * (∫ q, |f q|^(2*m-2) ∂μ) := by
    let G := fun q => ((f q)^m : ℝ)
    obtain ⟨hs, hgrad⟩ := power_data w k c m
    have h := hP (fun q => (G q : ℂ)) (hs A)
    have hbound : ∀ q, ∑ x, complexSiteSq (fun q => (G q : ℂ)) q x ≤
        ((n : ℝ) * (m : ℝ)^2 * T) * |f q|^(2*m-2) := by
      intro q
      refine (Finset.sum_le_sum fun x _ => hgrad q x).trans_eq ?_
      rw [← Finset.mul_sum]
      change (n : ℝ) * (m : ℝ)^2 * |f q|^(2*m-2) * T = _
      ring
    have hG0 : ∀ q, 0 ≤ ∑ x, complexSiteSq (fun q => (G q : ℂ)) q x := by
      intro q
      exact Finset.sum_nonneg fun x _ => add_nonneg
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hgradI := integral_mono_of_nonneg (ae_of_all _ hG0)
      ((habs (2*m-2)).const_mul ((n : ℝ) * (m : ℝ)^2 * T)) (ae_of_all _ hbound)
    rw [integral_const_mul] at hgradI
    have hv : varL2 μ (fun q => (G q : ℂ)) =
        (∫ q, |f q|^(2*m) ∂μ) - (∫ q, f q^m ∂μ)^2 := by
      let a : ℝ := ∫ q, G q ∂μ
      unfold varL2
      change (∫ q, ‖(G q : ℂ) - ∫ q', (G q' : ℂ) ∂μ‖^2 ∂μ) = _
      have hea : (∫ q', (G q' : ℂ) ∂μ) = (a : ℂ) := integral_ofReal
      rw [hea]
      have hident : ∀ q, ‖(G q : ℂ) - (a : ℂ)‖^2 = |f q|^(2*m) - 2*a*G q + a^2 := by
        intro q
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        rw [mul_comm 2 m, pow_mul, ← abs_pow, sq_abs]
        change (G q-a)^2 = (G q)^2 - 2*a*G q + a^2
        ring
      change (∫ q, ‖(G q : ℂ) - (a : ℂ)‖ ^ 2 ∂μ) = _
      simp only [hident]
      have hsub : Integrable (fun q => |f q|^(2*m) - 2*a*G q) μ :=
        (habs (2*m)).sub ((hint m).const_mul (2*a))
      have hlin : Integrable (fun q => 2*a*G q) μ := (hint m).const_mul _
      rw [integral_add hsub (integrable_const (a^2)), integral_sub (habs (2*m)) hlin,
        integral_const_mul, integral_const, probReal_univ, one_smul]
      change _ - 2*a*a+a^2 = _ - a^2
      ring
    rw [hv] at h
    have hh := h.trans (mul_le_mul_of_nonneg_left hgradI hS)
    convert hh using 1
    ring
  refine ⟨hf, ?_, ?_⟩
  · simpa [hcf] using hvar 1
  · intro m hm
    have hmean : |∫ q, f q^m ∂μ| ≤ ∫ q, |f q|^m ∂μ := by
      simpa only [Real.norm_eq_abs, abs_pow] using norm_integral_le_integral_norm
        (μ := μ) (fun q => f q^m)
    have hsquare := pow_le_pow_left₀ (abs_nonneg _) hmean 2
    rw [sq_abs] at hsquare
    linarith only [hvar m, hsquare]

/-- A linear average of spins satisfies the moment bound obtained from the Poincaré
inequality with sitewise gradient energy. -/
theorem spin_average_lp_of_poincare (n : ℕ) (p : ℝ≥0) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type} [Fintype I] [DecidableEq I]
      (μ : Measure (Config I n)) [IsProbabilityMeasure μ]
      (A : Set (Config I n)) (w : I → ℝ) (S : ℝ), 0 ≤ S →
      (∀ G : Config I n → ℂ,
        ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension G) (ambientChart A) →
        varL2 μ G ≤ S * ∫ q, ∑ x, complexSiteSq G q x ∂μ) →
      let F := fun q : Config I n => ∑ x, w x • (q x : Amb n)
      let D := fun q => F q - ∫ q', F q' ∂μ
      MemLp D (p : ℝ≥0∞) μ ∧ euclidLp μ p D ≤ C * Real.sqrt (S * ∑ x, (w x)^2) := by
  obtain ⟨C, hC, h⟩ := lp_of_power_variance.{0} p
  refine ⟨1+n*C*Real.sqrt n, by positivity, ?_⟩
  intro I _ _ μ _ A w S hS hP F D
  have hF : Continuous F := by
    exact continuous_finsetSum _ fun x _ =>
      (continuous_subtype_val.comp (continuous_apply x)).const_smul (w x)
  have hfI := hF.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  let T := ∑ x, (w x)^2
  have hT : 0 ≤ T := Finset.sum_nonneg fun x _ => sq_nonneg _
  let σ := Real.sqrt (S*n*T)
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ2 : σ^2 = S*n*T := Real.sq_sqrt (by positivity)
  have hcoord (j : Fin n) :
      MemLp (fun q => D q j) (p : ℝ≥0∞) μ ∧ euclidLp μ p (fun q => D q j) ≤ C*σ := by
    obtain ⟨hc, hb, hm⟩ := centered_powers μ A w j hS hP
    let u := fun q : Config I n => coordAverage w j (Bg.ambientConfig q)
    let f := fun q => u q - ∫ q', u q' ∂μ
    have hf : (fun q => D q j) = f := by
      funext q
      change F q j - (∫ q', F q' ∂μ) j = _
      rw [← CalScalarLong.integral_coord hfI j]
      have he (q : Config I n) : F q j = u q := by
        simp [F, u, coordAverage_apply, Bg.ambientConfig]
      simp only [he, f]
    rw [hf]
    exact h μ f hc.measurable.aestronglyMeasurable σ hσ
      (fun m => (hc.abs.pow m).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (by rw [hσ2]; exact hb) (fun m hm' => by rw [hσ2]; exact hm m hm')
  have hd : D = fun q => ∑ j : Fin n, (D q j) • EuclideanSpace.single j (1 : ℝ) := by
    funext q
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (D q)]
    simp
  have hterm (j : Fin n) : MemLp (fun q => D q j • EuclideanSpace.single j (1 : ℝ))
      (p : ℝ≥0∞) μ ∧ euclidLp μ p (fun q => D q j • EuclideanSpace.single j (1 : ℝ)) ≤ C*σ := by
    have hme : AEStronglyMeasurable (fun q => D q j • EuclideanSpace.single j (1 : ℝ)) μ :=
      ((CalScalarLong.measurable_coord ((hF.sub continuous_const).measurable) j).smul
        measurable_const).aestronglyMeasurable
    have he : eLpNorm (fun q => D q j • EuclideanSpace.single j (1 : ℝ)) (p : ℝ≥0∞) μ =
        eLpNorm (fun q => D q j) (p : ℝ≥0∞) μ :=
      eLpNorm_congr_norm_ae hme (hcoord j).1.aestronglyMeasurable
        (ae_of_all _ fun q => by simp [norm_smul])
    have hfin : eLpNorm (fun q => D q j • EuclideanSpace.single j (1 : ℝ))
        (p : ℝ≥0∞) μ < ∞ := he.symm ▸ (hcoord j).1.eLpNorm_lt_top
    have hlp : MemLp (fun q => D q j • EuclideanSpace.single j (1 : ℝ)) (p : ℝ≥0∞) μ :=
      hfin
    exact ⟨hlp, (congrArg ENNReal.toReal he).le.trans (hcoord j).2⟩
  obtain ⟨hm, hl⟩ := CalScalarRelativeTail.euclidLp_sum_smul_le hp (Finset.univ : Finset (Fin n))
    (fun _ => 1) (fun _ => C*σ) (fun j q => D q j • EuclideanSpace.single j (1 : ℝ))
    (fun j _ => (hterm j).1) (fun j _ => (hterm j).2)
  simp only [one_smul, abs_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hm hl
  rw [← hd] at hm hl
  refine ⟨hm, hl.trans ?_⟩
  have he : σ = Real.sqrt n * Real.sqrt (S*T) := by
    dsimp [σ]
    rw [show S*(n : ℝ)*T = n*(S*T) by ring, Real.sqrt_mul (Nat.cast_nonneg _)]
  change n*(C*σ) ≤ (1+n*C*Real.sqrt n)*Real.sqrt (S*T)
  rw [he, add_mul, one_mul]
  ring_nf
  linarith only [Real.sqrt_nonneg (S*T)]

end

end SigmaModel.CalScalarShort
