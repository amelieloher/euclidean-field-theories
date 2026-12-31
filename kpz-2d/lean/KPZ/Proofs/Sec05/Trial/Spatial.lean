module

public import KPZ.Statements.Sec05.Basic
import KPZ.Proofs.Sec05.Free
import KPZ.Proofs.Sec05.Free.Transfer
import KPZ.Proofs.Sec05.Trial.Calculus
import KPZ.Proofs.Sec05.Trial.Pair
import KPZ.Proofs.Sec05.Trial.Signed
import KPZ.Proofs.Sec08.Resolvent.Weight
import KPZ.Proofs.Foundations.FeynmanKac.PiSplit
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import KPZ.Proofs.Foundations.Flow.Killing.FreeDensity

/-!
# Spatial regularization of the free transfer

The product differentiation and the one-position derivative estimate in
Lemma 5.12 give the bound used in Step 1 of the proof of Proposition 5.15.
-/

open Filter MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal Topology

namespace KPZ.Trial

public theorem transfer_periodic {l : ℝ≥0∞} {r t : ℝ} {n : ℕ}
    {f : (Fin n → Plane) → ℝ} (hf : IsPeriodicTest l f) :
    IsPeriodicTest l (freeTransfer l r t f) := by
  intro β hβ X
  by_cases hrt : r < t
  · simp only [freeTransfer, ite_eq_left hrt]
    apply integral_congr_ae
    refine ae_of_all _ fun Y => ?_
    apply congrArg (fun q : ℝ => q * f Y)
    apply Finset.prod_congr rfl
    intro i _
    unfold transferDensity
    rw [Pi.add_apply, show Y i - (X i + β i) = Y i - X i + -β i by abel,
      WeightAux.periodize_add_lattice _ _ _ (WeightAux.neg_mem_lattice (hβ i)),
      WeightAux.periodize_add_lattice _ _ _ (hβ i)]
  · simpa only [freeTransfer, ite_eq_right hrt] using hf β hβ X

public theorem transfer_sup {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 0 < r) {n : ℕ} {f : (Fin n → Plane) → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ X, |f X| ≤ B) (Z : Fin n → Plane) :
    |freeTransfer l r t f Z| ≤ B := by
  have hMarkov := transferKernel_markov hl hlt n
  rw [← transferKernel_integral hr f hf Z, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono (integrable_bounded hf hB).norm (integrable_const B)
      (fun X => by simpa only [Real.norm_eq_abs] using hB X)).trans_eq (by simp))

private theorem cellPi_bounded {l : ℝ≥0∞} (hlt : l < ⊤) {n : ℕ} {X : Fin n → Plane}
    (hX : X ∈ cellPi l n) : ‖X‖ ≤ 2 * l.toReal := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  have hj : X j ∈ cell l := hX j (mem_univ _)
  have he (i : Fin 2) : |X j i| ≤ l.toReal := by
    have hu := ENNReal.toReal_mono hlt.ne (le_of_lt (hj i))
    rw [ENNReal.toReal_ofReal (by positivity)] at hu
    linarith [abs_nonneg (X j i)]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (he 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (he 1) 2
  rw [sq_abs] at h0 h1
  nlinarith only [h0, h1, sq_nonneg l.toReal]

private theorem transfer_derivative {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 0 < r) (hrt : r < t) {n : ℕ}
    {f : (Fin n → Plane) → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ X, |f X| ≤ B) :
    let V := Fin n → Plane
    let G (Z Y : V) := ∏ i, transferDensity l r t (Z i) (Y i)
    ContDiff ℝ 1 (freeTransfer l r t f) ∧
      ∀ Z, fderiv ℝ (freeTransfer l r t f) Z =
        ∫ Y in cellPi l n, f Y • fderiv ℝ (fun Z => G Z Y) Z := by
  let V := Fin n → Plane
  let G (Z Y : V) := ∏ i, transferDensity l r t (Z i) (Y i)
  let L : V →L[ℝ] V × V := (ContinuousLinearMap.id ℝ V).prod 0
  let G' (Z Y : V) := (fderiv ℝ (Function.uncurry G) (Z,Y)).comp L
  let μ : Measure V := volume.restrict (cellPi l n)
  have ha := (ENNReal.toReal_pos hl.ne' hlt.ne).ne'
  let q (p : Plane × Plane) := transferDensity l r t p.1 p.2
  have hq : ContDiff ℝ 1 q := freeTransfer_contDiff ha hr hrt
  let m (i : Fin n) (p : V × V) := (p.1 i,p.2 i)
  have hm (i : Fin n) : ContDiff ℝ 1 (m i) := by
    have h₁ : ContDiff ℝ 1 (fun p : V × V => p.1 i) :=
      (contDiff_apply ℝ Plane i).comp (contDiff_fst : ContDiff ℝ 1 (Prod.fst : V × V → V))
    have h₂ : ContDiff ℝ 1 (fun p : V × V => p.2 i) :=
      (contDiff_apply ℝ Plane i).comp (contDiff_snd : ContDiff ℝ 1 (Prod.snd : V × V → V))
    exact h₁.prodMk h₂
  have hc : ContDiff ℝ 1 (Function.uncurry G) := by
    change ContDiff ℝ 1 (fun p : V × V => ∏ i, (q ∘ m i) p)
    exact contDiff_prod (fun i _ => hq.comp (hm i))
  have hG' : Continuous (Function.uncurry G') :=
    (((ContinuousLinearMap.compL ℝ V (V × V) ℝ).flip L).continuous.comp
      (hc.continuous_fderiv (by norm_num)))
  have hd (Z Y : V) : HasFDerivAt (fun z => G z Y) (G' Z Y) Z := by
    have hg : HasFDerivAt (fun z : V => (z,Y)) L Z :=
      (hasFDerivAt_id Z).prodMk (hasFDerivAt_const Y Z)
    change HasFDerivAt ((Function.uncurry G) ∘ fun z : V => (z,Y)) (G' Z Y) Z
    exact (hc.differentiable (by norm_num) (Z,Y)).hasFDerivAt.comp Z hg
  have hf₀ : 0 ≤ B := (abs_nonneg (f 0)).trans (hB 0)
  have hY : ∀ᵐ Y ∂μ, Y ∈ closedBall (0 : V) (2*l.toReal) :=
    (ae_restrict_mem (measurableSet_cellPi l n)).mono fun _ hy =>
      mem_closedBall_zero_iff.mpr (cellPi_bounded hlt hy)
  have hμ : IsFiniteMeasure μ := ⟨calc
    μ univ = volume (cellPi l n) := by simp [μ]
    _ ≤ volume (closedBall (0 : V) (2*l.toReal)) :=
      measure_mono fun _ hy => mem_closedBall_zero_iff.mpr (cellPi_bounded hlt hy)
    _ < ⊤ := (isCompact_closedBall (0 : V) (2*l.toReal)).measure_lt_top⟩
  have hF (Z : V) : Integrable (fun Y => G Z Y * f Y) μ := by
    have hm : Continuous (fun Y : V => (Z,Y)) := continuous_const.prodMk continuous_id
    have hcont : Continuous (G Z) := by
      change Continuous (Function.uncurry G ∘ fun Y : V => (Z,Y))
      exact hc.continuous.comp hm
    obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : V) (2*l.toReal)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine (integrable_const (M * B)).mono' (hcont.measurable.mul hf).aestronglyMeasurable ?_
    filter_upwards [hY] with Y hy
    rw [norm_mul, Real.norm_eq_abs (f Y)]
    exact mul_le_mul (hM Y hy) (hB Y) (abs_nonneg _) ((norm_nonneg _).trans (hM Y hy))
  have hDm (Z : V) : AEStronglyMeasurable (fun Y => f Y • G' Z Y) μ := by
    have hm : Continuous (fun Y : V => (Z,Y)) := continuous_const.prodMk continuous_id
    have hm' : Continuous (Function.uncurry G' ∘ fun Y : V => (Z,Y)) := hG'.comp hm
    exact (hf.smul hm'.measurable).aestronglyMeasurable
  have hCont : ∀ᵐ Y ∂μ, Continuous (fun Z => f Y • G' Z Y) := by
    refine ae_of_all _ fun Y => ?_
    have hm : Continuous (fun Z : V => (Z,Y)) := continuous_id.prodMk continuous_const
    have hm' : Continuous (Function.uncurry G' ∘ fun Z : V => (Z,Y)) := hG'.comp hm
    exact hm'.const_smul (f Y)
  have hDiff : ∀ᵐ Y ∂μ, ∀ Z, HasFDerivAt (fun z => G z Y * f Y) (f Y • G' Z Y) Z :=
    ae_of_all _ fun Y Z => (hd Z Y).mul_const (f Y)
  have hBound (Z : V) : ∃ U ∈ 𝓝 Z, ∃ b : V → ℝ, Integrable b μ ∧
      ∀ᵐ Y ∂μ, ∀ z ∈ U, ‖f Y • G' z Y‖ ≤ b Y := by
    obtain ⟨M,hM⟩ := ((isCompact_closedBall Z 1).prod
      (isCompact_closedBall (0 : V) (2*l.toReal))).exists_bound_of_continuousOn hG'.continuousOn
    refine ⟨closedBall Z 1, closedBall_mem_nhds _ zero_lt_one, fun _ => B*M,
      integrable_const _, ?_⟩
    filter_upwards [hY] with Y hY z hz
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hB Y) (hM (z,Y) ⟨hz,hY⟩) (norm_nonneg _) hf₀
  obtain ⟨hs,he⟩ := smooth_integral hF hDm hDiff hCont hBound
  have heq : freeTransfer l r t f = fun Z => ∫ Y, G Z Y * f Y ∂μ := by
    funext Z
    rw [freeTransfer, ite_eq_left hrt]
  change ContDiff ℝ 1 (freeTransfer l r t f) ∧
    ∀ Z, fderiv ℝ (freeTransfer l r t f) Z = ∫ Y, f Y • fderiv ℝ (G · Y) Z ∂μ
  rw [heq]
  refine ⟨hs, fun Z => (he Z).trans (integral_congr_ae (ae_of_all _ fun Y => ?_))⟩
  change f Y • G' Z Y = f Y • fderiv ℝ (fun z => G z Y) Z
  rw [(hd Z Y).fderiv]

private theorem product_deriv_norm {l : ℝ≥0∞} (ha : l.toReal ≠ 0)
    {r t : ℝ} (hr : 0 < r) (hrt : r < t) {n : ℕ} (Z Y : Fin n → Plane) :
    let q (j : Fin n) (y : Plane) := transferDensity l r t (Z j) y
    let dq (j : Fin n) (y : Plane) := ‖fderiv ℝ (fun z => transferDensity l r t z y) (Z j)‖
    ‖fderiv ℝ (fun z => ∏ i, transferDensity l r t (z i) (Y i)) Z‖ ≤
      ∑ i, ∏ j, if j = i then dq j (Y j) else q j (Y j) := by
  classical
  let V := Fin n → Plane
  have hq (i : Fin n) : ContDiff ℝ 1 (fun z => transferDensity l r t z (Y i)) := by
    let g (z : Plane) := (z,Y i)
    have hc : ContDiff ℝ 1 g := contDiff_prodMk_left (Y i)
    have he : ContDiff ℝ 1 (fun p : Plane × Plane => transferDensity l r t p.1 p.2) :=
      freeTransfer_contDiff ha hr hrt
    change ContDiff ℝ 1 ((fun p : Plane × Plane => transferDensity l r t p.1 p.2) ∘ g)
    exact he.comp hc
  let D (i : Fin n) := fderiv ℝ (fun z => transferDensity l r t z (Y i)) (Z i)
  let p (i : Fin n) : V →L[ℝ] Plane := ContinuousLinearMap.proj i
  let g (i : Fin n) (z : Plane) := transferDensity l r t z (Y i)
  have hD (i : Fin n) : HasFDerivAt (g i ∘ p i) ((D i).comp (p i)) Z := by
    have hq' : HasFDerivAt (g i) (D i) (p i Z) :=
      ((hq i).differentiable (by norm_num) (Z i)).hasFDerivAt
    exact hq'.comp Z (p i).hasFDerivAt
  have hprod := (HasFDerivAt.finsetProd (u := Finset.univ) fun i _ => hD i).fderiv
  change ‖fderiv ℝ (fun x => ∏ i, (g i ∘ p i) x) Z‖ ≤ _
  rw [hprod]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  change ‖∏ j ∈ Finset.univ.erase i, transferDensity l r t (Z j) (Y j)‖ * ‖(D i).comp (p i)‖ ≤ _
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ =>
    KPZ.Foundations.Killing.transferDensity_nonneg hr hrt _ _)]
  conv_rhs => rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have he : (∏ j ∈ Finset.univ.erase i, if j = i then ‖D j‖ else transferDensity l r t (Z j) (Y j)) =
      ∏ j ∈ Finset.univ.erase i, transferDensity l r t (Z j) (Y j) := by
    exact Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)
  rw [ite_eq_left rfl, he]
  have hproj : ‖p i‖ ≤ 1 := (p i).opNorm_le_bound zero_le_one fun z => by
    change ‖z i‖ ≤ 1 * ‖z‖
    simpa only [one_mul] using norm_le_pi_norm z i
  exact mul_le_mul_of_nonneg_left
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hproj))
    (Finset.prod_nonneg fun _ _ => KPZ.Foundations.Killing.transferDensity_nonneg hr hrt _ _)

/-- The free transfer smooths bounded tests, with full derivative controlled by
the sum of the one-coordinate estimates. -/
public theorem transfer_spatial :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l : ℝ≥0∞}, 1 ≤ l → l < ⊤ →
      ∀ {r t : ℝ}, 1 ≤ r → r < t → t ≤ r+1 → (t ≤ 4 ∨ l = 1) →
      ∀ {n : ℕ} {f : (Fin n → Plane) → ℝ}, Measurable f →
      ∀ {B : ℝ}, (∀ X, |f X| ≤ B) → ContDiff ℝ 1 (freeTransfer l r t f) ∧
        ∀ Z, ‖fderiv ℝ (freeTransfer l r t f) Z‖ ≤
          C * n * B * (1 + (∑ i, torusNorm l (Z i)) + (Real.sqrt (t-r))⁻¹) := by
  obtain ⟨K,hK⟩ := freeKernels
  let C := max K 0
  refine ⟨C, le_max_right _ _, ?_⟩
  intro l hl hlt r t hr hrt hgap ht n f hf B hB
  have hl₀ := zero_lt_one.trans_le hl
  have ha := (ENNReal.toReal_pos hl₀.ne' hlt.ne).ne'
  have hr₀ := zero_lt_one.trans_le hr
  have hB₀ : 0 ≤ B := (abs_nonneg (f 0)).trans (hB 0)
  obtain ⟨hc,he⟩ := transfer_derivative hl₀ hlt hr₀ hrt hf hB
  refine ⟨hc, fun Z => ?_⟩
  let q (j : Fin n) (y : Plane) := transferDensity l r t (Z j) y
  let dq (j : Fin n) (y : Plane) := ‖fderiv ℝ (fun z => transferDensity l r t z y) (Z j)‖
  let Q (i j : Fin n) (y : Plane) := if j = i then dq j y else q j y
  have hQ (i j : Fin n) (y : Plane) : 0 ≤ Q i j y := by
    unfold Q
    split_ifs
    · exact norm_nonneg _
    · exact KPZ.Foundations.Killing.transferDensity_nonneg hr₀ hrt _ _
  have hq (j : Fin n) : Measurable (q j) := transfer_density_measurable r t (Z j)
  have hdq (j : Fin n) : Measurable (dq j) := by
    let L : Plane →L[ℝ] Plane × Plane := (ContinuousLinearMap.id ℝ Plane).prod 0
    have ht := ((freeTransfer_contDiff ha hr₀ hrt).continuous_fderiv (by norm_num)).comp
      (continuous_const.prodMk continuous_id : Continuous (fun y : Plane => (Z j,y)))
    have hd (y : Plane) : fderiv ℝ (fun z => transferDensity l r t z y) (Z j) =
        (fderiv ℝ (fun p : Plane × Plane => transferDensity l r t p.1 p.2) (Z j,y)).comp L := by
      have hf₀ : HasFDerivAt (fun z : Plane => (z,y)) L (Z j) :=
        (hasFDerivAt_id (Z j)).prodMk (hasFDerivAt_const y (Z j))
      exact (((freeTransfer_contDiff ha hr₀ hrt).differentiable (by norm_num) (Z j,y)).hasFDerivAt.comp
        (Z j) hf₀).fderiv
    unfold dq
    simp_rw [hd]
    exact (((ContinuousLinearMap.compL ℝ Plane (Plane × Plane) ℝ).flip L).continuous.comp ht).norm.measurable
  have hQm (i j : Fin n) : Measurable (Q i j) := by
    unfold Q
    split_ifs
    · exact hdq j
    · exact hq j
  let A := 1 + (∑ i, torusNorm l (Z i)) + (Real.sqrt (t-r))⁻¹
  have htori (i : Fin n) : 0 ≤ torusNorm l (Z i) := infDist_nonneg
  have hA : 0 ≤ A := by
    dsimp only [A]
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => htori i)
    positivity
  have hrow (i : Fin n) :
      (∫⁻ y in cell l, ENNReal.ofReal (dq i y)) ≤ ENNReal.ofReal (C * A) := by
    have hh := (hK l hl hlt).2 r t hr hrt hgap ht |>.2 (Z i)
    have hA₁ : 0 ≤ 1 + torusNorm l (Z i) + (Real.sqrt (t-r))⁻¹ := by
      have := infDist_nonneg (x := Z i) (s := lattice l)
      dsimp [torusNorm] at *
      positivity
    have hi : torusNorm l (Z i) ≤ ∑ j, torusNorm l (Z j) :=
      Finset.single_le_sum (f := fun j => torusNorm l (Z j))
        (fun _ _ => infDist_nonneg) (Finset.mem_univ i)
    rw [← ofReal_integral_eq_lintegral_ofReal hh.1 (ae_of_all _ fun _ => norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal (hh.2.trans ?_)
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hA₁).trans
      (mul_le_mul_of_nonneg_left (by dsimp [A]; linarith) (le_max_right _ _))
  have hprod (i : Fin n) :
      (∫⁻ Y in cellPi l n, ∏ j, ENNReal.ofReal (Q i j (Y j))) ≤ ENNReal.ofReal (C * A) := by
    rw [volume_pi, cellPi, Measure.restrict_pi_pi,
      Foundations.FeynmanKac.lintegral_fin_prod _ (fun j => (hQm i j).ennreal_ofReal)]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have hrest : (∏ j ∈ Finset.univ.erase i,
        ∫⁻ y in cell l, ENNReal.ofReal (Q i j y)) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      simp only [Q, ite_eq_right (Finset.ne_of_mem_erase hj), q]
      exact KPZ.Foundations.Killing.lintegral_transferDensity hl₀ hlt hr₀ hrt _
    simpa only [hrest, one_mul, Q, ite_eq_left rfl] using hrow i
  have hle : ‖fderiv ℝ (freeTransfer l r t f) Z‖ₑ ≤ ENNReal.ofReal (C * n * B * A) := by
    rw [he Z]
    apply (enorm_integral_le_lintegral_enorm _).trans
    calc
      _ ≤ ∫⁻ Y in cellPi l n, ENNReal.ofReal B * ∑ i, ∏ j, ENNReal.ofReal (Q i j (Y j)) := by
        apply lintegral_mono
        intro Y
        change ‖f Y • fderiv ℝ (fun z => ∏ i, transferDensity l r t (z i) (Y i)) Z‖ₑ ≤ _
        have hh (i : Fin n) : (∏ j, ENNReal.ofReal (Q i j (Y j))) =
            ENNReal.ofReal (∏ j, Q i j (Y j)) :=
          (ENNReal.ofReal_prod_of_nonneg fun j _ => hQ i j (Y j)).symm
        simp_rw [hh]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.prod_nonneg fun j _ => hQ i j (Y j)),
          ← ENNReal.ofReal_mul hB₀, ← ofReal_norm, norm_smul, Real.norm_eq_abs]
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul (hB Y) (product_deriv_norm ha hr₀ hrt Z Y) (norm_nonneg _) hB₀
      _ = ENNReal.ofReal B * ∑ i, ∫⁻ Y in cellPi l n, ∏ j,
          ENNReal.ofReal (Q i j (Y j)) := by
        have hm (i : Fin n) : Measurable (fun Y : Fin n → Plane =>
            ∏ j, ENNReal.ofReal (Q i j (Y j))) :=
          Finset.measurable_prod _ fun j _ => (hQm i j).ennreal_ofReal.comp (measurable_pi_apply j)
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hm i),
          lintegral_finsetSum _ fun i _ => hm i]
      _ ≤ ENNReal.ofReal B * ∑ _i : Fin n, ENNReal.ofReal (C * A) := by
        gcongr with i
        exact hprod i
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (le_max_right _ _) hA),
          ← ENNReal.ofReal_mul hB₀]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 1
        ring
  rw [← ofReal_norm] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

end KPZ.Trial
