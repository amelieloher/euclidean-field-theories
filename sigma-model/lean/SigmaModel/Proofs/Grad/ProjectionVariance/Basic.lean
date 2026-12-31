module

public import SigmaModel.Defs.Grad.Cost
public import SigmaModel.Proofs.Grad.MetricDual.Proof
public import SigmaModel.Proofs.Hist.TerminalData.Tests
public import SigmaModel.Proofs.Compact.Laws.WeightSupport
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-!
# Site derivatives, the metric dual and the supports of the compact laws

Common facts for `GradAllOmissionGradients` and `GradProjectionVariance`
(P2:L3499–3502 and L3723–3725).

* the squared site derivatives of a test are bounded by `B` times the squared dual
  norm, when the metric is at most `B` times the counting norm;
* under `CutoffGuards` the compact weight vanishes outside `Ecut ≤ 3 T`, so the
  compact law is the omitted law with the empty omission.
-/

public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Grad SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.GradProjectionVariance

section Derivative

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

omit [Fintype X] [DecidableEq X] in
private theorem norm_spinProj_le (e v : Amb n) (he : ‖e‖ = 1) : ‖Bg.spinProj e v‖ ≤ ‖v‖ := by
  have h : ‖Bg.spinProj e v‖ ^ 2 = ‖v‖ ^ 2 - inner ℝ e v ^ 2 := by
    rw [Bg.spinProj, norm_sub_sq_real, real_inner_smul_right, norm_smul, he, mul_one,
      Real.norm_eq_abs, sq_abs, real_inner_comm v e]
    ring
  have h' : ‖Bg.spinProj e v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [h]
    linarith [sq_nonneg (inner ℝ e v : ℝ)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h'

/-- The squared tangent gradient is at most `C` whenever the covector is controlled by `C`
times a form below `B` times the counting norm. -/
theorem sum_siteDerivativeSq_le_of_dual (f : Config X n → ℝ) (q : Config X n)
    (M : (X → Amb n) → ℝ) {P B : ℝ} (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hM : ∀ v, Tangent q v → M v ≤ B * countSq v)
    (hdual : ∀ v, Tangent q v → (derivative f q v) ^ 2 ≤ P * M v) :
    ∑ x, siteDerivativeSq f q x ≤ B * P := by
  set a : X → Fin n → ℝ := fun x j => derivative f q
    (Pi.single x (Bg.spinProj (q x : Amb n) (EuclideanSpace.single j 1))) with ha
  set w : X → Amb n := fun x => ∑ j, a x j • EuclideanSpace.single j (1 : ℝ) with hw
  set v : X → Amb n := fun x => Bg.spinProj (q x : Amb n) (w x) with hv
  set S : ℝ := ∑ x, siteDerivativeSq f q x with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hunit (x : X) : ‖(q x : Amb n)‖ = 1 := by simp
  have htan : Tangent q v := by
    intro x
    change inner ℝ (q x : Amb n) (Bg.spinProj (q x : Amb n) (w x)) = 0
    rw [Bg.spinProj, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hunit]
    ring
  have hwsq (x : X) : ‖w x‖ ^ 2 = ∑ j, a x j ^ 2 := by
    have h : ∀ j, w x j = a x j := by
      intro j
      simp [hw, Pi.single_apply]
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ => by rw [h j]
  have hcount : countSq v ≤ S := by
    refine Finset.sum_le_sum fun x _ => ?_
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _)
      (norm_spinProj_le _ _ (hunit x)) 2) ?_
    rw [hwsq]
    exact le_rfl
  have hval : derivative f q v = S := by
    have h1 : v = ∑ x, Pi.single x (v x) := (Finset.univ_sum_single v).symm
    conv_lhs => rw [h1]
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h2 : (Pi.single x (v x) : X → Amb n) = ∑ j, a x j •
        Pi.single x (Bg.spinProj (q x : Amb n) (EuclideanSpace.single j 1)) := by
      have h3 : v x = ∑ j, a x j • Bg.spinProj (q x : Amb n) (EuclideanSpace.single j 1) := by
        simp only [hv, hw, Bg.spinProj, inner_sum, real_inner_smul_right, Finset.sum_smul,
          smul_sub, smul_smul, Finset.sum_sub_distrib]
      rw [h3]
      simp only [← Pi.single_smul]
      exact map_sum (AddMonoidHom.single (fun _ : X => Amb n) x) _ _
    rw [h2, map_sum]
    unfold siteDerivativeSq
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, sq]
  have hmain : S ^ 2 ≤ (B * P) * S := by
    have h1 := hdual v htan
    rw [hval] at h1
    refine h1.trans ?_
    have h2 : M v ≤ B * S := (hM v htan).trans (mul_le_mul_of_nonneg_left hcount hB)
    exact (mul_le_mul_of_nonneg_left h2 hP).trans_eq (by ring)
  rcases hS0.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg hB hP
  · exact le_of_mul_le_mul_right (by rw [← sq]; exact hmain) h

theorem siteSq_nonneg (f : Config X n → ℂ) (q : Config X n) (x : X) :
    0 ≤ complexSiteSq f q x :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The squared site derivative is a measurable function of the field. -/
theorem measurable_siteSq (f : Config X n → ℂ) (x : X) :
    Measurable fun q => complexSiteSq f q x := by
  have h (g : Config X n → ℝ) : Measurable fun q => siteDerivativeSq g q x := by
    unfold siteDerivativeSq derivative
    refine Finset.measurable_sum _ fun j _ => Measurable.pow_const ?_ 2
    have hamb : Measurable fun q : Config X n => Bg.ambientConfig q :=
      Measurable.of_eval fun y => measurable_subtype_coe.comp (measurable_pi_apply y)
    have hd : Measurable fun q : Config X n =>
        fderiv ℝ (normalizedExtension g) (Bg.ambientConfig q) :=
      (measurable_fderiv ℝ (normalizedExtension g)).comp hamb
    have hv : Measurable fun q : Config X n =>
        (Pi.single x (Bg.spinProj (q x : Amb n) (EuclideanSpace.single j 1)) : X → Amb n) := by
      have hc : Continuous fun e : Amb n => Bg.spinProj e (EuclideanSpace.single j 1) := by
        unfold Bg.spinProj
        fun_prop
      exact (continuous_single x).measurable.comp
        (hc.measurable.comp (measurable_subtype_coe.comp (measurable_pi_apply x)))
    exact isBoundedBilinearMap_apply.continuous.measurable.comp (hd.prodMk hv)
  unfold complexSiteSq
  exact (h _).add (h _)

end Derivative

section Torus

variable {R n : ℕ} [NeZero R]

/-- A test smooth on the open chart is continuous there. -/
theorem continuousOn_of_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {τ : ℝ}
    {f : Config (Site R R) n → E}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart (chart τ))) :
    ContinuousOn f (chart τ) := by
  have hamb : Continuous (Bg.ambientConfig : Config (Site R R) n → Site R R → Amb n) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  exact (hf.continuousOn.comp hamb.continuousOn
    fun q hq => CompactLocalCentres.ambientChart_coe _ q hq).congr
    fun q _ => (CompactLocalCentres.normalizedExtension_coe f q).symm

/-- The squared site derivative of a test smooth on the open chart is continuous there. -/
theorem continuousOn_siteSq {τ : ℝ} {f : Config (Site R R) n → ℂ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart (chart τ)))
    (x : Site R R) : ContinuousOn (fun q => complexSiteSq f q x) (chart τ) := by
  have hamb : Continuous (Bg.ambientConfig : Config (Site R R) n → Site R R → Amb n) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have hmaps : Set.MapsTo (Bg.ambientConfig : Config (Site R R) n → Site R R → Amb n)
      (chart τ) (ambientChart (chart τ)) := fun q hq =>
    CompactLocalCentres.ambientChart_coe _ q hq
  have hg (A : ℂ →L[ℝ] ℝ) :
      ContinuousOn (fun q => siteDerivativeSq (fun q => A (f q)) q x) (chart τ) := by
    have hA : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun q => A (f q)))
        (ambientChart (chart τ)) := by
      refine (A.contDiff.comp_contDiffOn hf).congr fun v _ => ?_
      unfold normalizedExtension
      simp only [Function.comp_apply]
      split_ifs <;> simp
    have hd : ContinuousOn (fun q => derivative (fun q => A (f q)) q) (chart τ) :=
      (hA.continuousOn_fderiv_of_isOpen (CompactLocalCentres.isOpen_ambientChart _
        (CompactLaws.isOpen_chart τ)) (by simp)).comp hamb.continuousOn hmaps
    unfold siteDerivativeSq
    refine continuousOn_finsetSum _ fun j _ => (hd.clm_apply ?_).pow 2
    have hc : Continuous fun e : Amb n => Bg.spinProj e (EuclideanSpace.single j 1) := by
      unfold Bg.spinProj
      fun_prop
    exact ((continuous_single x).comp (hc.comp
      (continuous_subtype_val.comp (continuous_apply x)))).continuousOn
  unfold complexSiteSq
  exact (hg Complex.reCLM).add (hg Complex.imCLM)

/-- Metric equivalence bounds the squared site derivatives by the squared dual norm, and the
dual norm is nonnegative. -/
theorem sum_complexSiteSq_le_dual {τ K B : ℝ} (hB : 0 ≤ B)
    {W : Matrix (Site R R) (Site R R) ℝ}
    (hW : ∀ q : Config (Site R R) n, q ∈ chart τ → ∀ v, Tangent q v →
      countSq v / 2 ≤ metric K W q v ∧ metric K W q v ≤ B * countSq v)
    (f : Config (Site R R) n → ℂ) {q : Config (Site R R) n} (hq : q ∈ chart τ) :
    0 ≤ complexDualSq K W f q ∧ ∑ x, complexSiteSq f q x ≤ B * complexDualSq K W f q := by
  have hdual := (GradMetricDual.proof R n τ K (1 / 2) (by norm_num) W
    (fun q hq v hv => (by linarith [(hW q hq v hv).1]))).1 q hq
  have hone (g : Config (Site R R) n → ℝ) :
      0 ≤ dualSq q (metric K W q) (derivative g q).toLinearMap ∧
      ∑ x, siteDerivativeSq g q x ≤
        B * dualSq q (metric K W q) (derivative g q).toLinearMap := by
    obtain ⟨-, h0, -, h, -⟩ := hdual (derivative g q)
    exact ⟨h0, sum_siteDerivativeSq_le_of_dual g q (metric K W q) h0 hB
      (fun v hv => (hW q hq v hv).2) h⟩
  obtain ⟨h1, h2⟩ := hone (fun q => (f q).re)
  obtain ⟨h3, h4⟩ := hone (fun q => (f q).im)
  refine ⟨add_nonneg h1 h3, ?_⟩
  unfold complexSiteSq complexDualSq
  rw [Finset.sum_add_distrib, mul_add]
  exact add_le_add h2 h4

/-- Where the compact weight is nonzero, the field is in `Ecut ≤ 3 T` and in the chart. -/
theorem compactWeight_eq_zero {t : Tests} (hg : CutoffGuards (R := R) (n := n) t) (b : ℝ)
    (U : Config (Site R R) n → ℝ) {q : Config (Site R R) n}
    (hq : ¬ (q ∈ chart t.τ ∧ Ecut t.rate q ≤ 3 * t.T)) : compactWeight t b U q = 0 := by
  unfold compactWeight
  split_ifs with h
  · have h0 : ¬ ∀ x, t.χ q x ≠ 0 := fun hx =>
      hq ⟨h, HistoryTerminalData.Ecut_le_of_chi_ne hg hx⟩
    obtain ⟨x, hx⟩ := not_forall.mp h0
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ x) (not_not.mp hx))
  · rfl

/-- The compact law is concentrated on the chart and on `Ecut ≤ 3 T`. -/
theorem ae_compactLaw {t : Tests} (hg : CutoffGuards (R := R) (n := n) t) (b : ℝ)
    (U : Config (Site R R) n → ℝ) :
    ∀ᵐ q ∂compactLaw t b U, q ∈ chart t.τ ∧ Ecut t.rate q ≤ 3 * t.T := by
  have hm : MeasurableSet {q : Config (Site R R) n |
      q ∈ chart t.τ ∧ Ecut t.rate q ≤ 3 * t.T} :=
    (CompactLaws.isOpen_chart t.τ).measurableSet.inter
      (HistoryTerminalData.isClosed_Ecut_le t.rate (3 * t.T)).measurableSet
  rw [ae_iff]
  change compactLaw t b U {q | q ∈ chart t.τ ∧ Ecut t.rate q ≤ 3 * t.T}ᶜ = 0
  unfold compactLaw
  rw [withDensity_apply _ hm.compl]
  refine setLIntegral_eq_zero hm.compl fun q hq => ?_
  rw [compactWeight_eq_zero hg b U hq, zero_div, ENNReal.ofReal_zero, Pi.zero_apply]

/-- The empty omission gives the compact law itself. -/
theorem omittedLaw_empty {t : Tests} (hg : CutoffGuards (R := R) (n := n) t) (b : ℝ)
    (U : Config (Site R R) n → ℝ) : omittedLaw t b U ∅ = compactLaw t b U := by
  have hT : 0 < t.T := hg.1.2.2.2.2.2.2.2.1
  have h : omittedWeight t b U ∅ = compactWeight t b U := by
    funext q
    by_cases hq : q ∈ chart t.τ ∧ Ecut t.rate q ≤ 3 * t.T
    · have h8 : Ecut t.rate q < 8 * t.T := by linarith [hq.2]
      unfold omittedWeight compactWeight
      rw [ite_eq_left ⟨hq.1, h8⟩, ite_eq_left hq.1]
      simp
    · rw [compactWeight_eq_zero hg b U hq]
      unfold omittedWeight
      split_ifs with h
      · have h0 := compactWeight_eq_zero hg b U hq
        unfold compactWeight at h0
        rw [ite_eq_left h.1] at h0
        simpa using h0
      · rfl
  unfold omittedLaw compactLaw
  rw [h]

end Torus

end SigmaModel.GradProjectionVariance

end
