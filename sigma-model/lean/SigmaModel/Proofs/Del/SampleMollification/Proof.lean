module

public import SigmaModel.Proofs.Del.SampleMollification.Window
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# DelSampleMollification (D1, second part, P2:L4461–4474)
One lattice sample with small chords and second differences has a regular
mollification at its own spacing, and any sampled field close to the sample is close
to the mollification. The energy bound of the mollification is four times that of
the sample.
-/

public section

namespace SigmaModel

namespace DelSampleMollification

open Compact Stiff Del MeasureTheory Set
open scoped RealInnerProductSpace

variable {R : ℕ} [NeZero R] {ρ : E2 → ℝ} {g δ rad : ℝ} {o : Site R R} {q : Spins R 3}
  {M0 M : ℤ}

private theorem integrableOn_sq_norm {F : Type*} [NormedAddCommGroup F] {f : E2 → F}
    (hf : AEStronglyMeasurable f) {S : Set E2} (hS : MeasurableSet S) (hv : volume S ≠ ⊤)
    {B : ℝ} (hB : ∀ y ∈ S, ‖f y‖ ≤ B) : IntegrableOn (fun y => ‖f y‖^2) S := by
  refine IntegrableOn.of_bound hv.lt_top (hf.norm.pow 2).restrict (B^2) ?_
  refine (ae_restrict_iff' hS).mpr (Filter.Eventually.of_forall fun y hy => ?_)
  rw [norm_pow, norm_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) (hB y hy) 2

private theorem norm_averageDeriv_le (hρ : SmoothMollifier ρ) (hg : 0 < g) (y : E2) :
    ‖averageDeriv ρ g o q y‖ ≤ 12/g :=
  norm_average_le hρ (Filter.Eventually.of_forall fun _ _ => norm_fderiv_sample_le hg _)

private theorem measurable_averageDeriv_apply (hρ : SmoothMollifier ρ) (hg : 0 < g)
    (v : E2) : Measurable fun y => averageDeriv ρ g o q y v := by
  have e : (fun y => averageDeriv ρ g o q y v) =
      fun y => fderiv ℝ (average ρ g (affineField g o q)) y v := by
    funext y
    rw [(hasFDerivAt_sample_average hρ hg y).fderiv]
  rw [e]
  exact measurable_fderiv_apply_const ℝ _ _

private theorem norm_single (a : Fin 2) : ‖(EuclideanSpace.single a 1 : E2)‖ = 1 := by
  simp

private theorem norm_fderiv_sample_apply_le (hg : 0 < g) (y : E2) (a : Fin 2) :
    ‖fderiv ℝ (affineField g o q) y (EuclideanSpace.single a 1)‖ ≤ 12/g := by
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [norm_single, mul_one]
  exact norm_fderiv_sample_le hg y

private theorem regular (W : Window ρ g δ o q M0 M)
    (near : ∀ y ∈ joinContRegion rad, Near g M0 y) :
    JoinContRegular rad (mollifiedField ρ g (affineField g o q)) := by
  refine ⟨fun y hy => ?_, fun y hy => norm_hat_of_ne (W.average_ne (near y hy))⟩
  have hm : ContDiffAt ℝ 2 (average ρ g (affineField g o q)) y :=
    ((contDiff_average W.mol W.pos
      (lipschitzWith_affineField W.pos o q).continuous).of_le (by norm_num)).contDiffAt
  have hh : ContDiffAt ℝ 2 (hat : Amb 3 → Amb 3) (average ρ g (affineField g o q) y) :=
    contDiffAt_hat_of_ne (W.average_ne (near y hy)) (k := 2)
  exact (hh.comp y hm).contDiffWithinAt

private theorem energy (W : Window ρ g δ o q M0 M)
    (near : ∀ y ∈ joinContRegion rad, Near g M0 y) {G : ℝ}
    (hslope : SlopeBound (rad+1) G (affineField g o q)) :
    JoinContDensityBound rad (4*G) (mollifiedField ρ g (affineField g o q)) := by
  intro z hz
  let D : Fin 2 → E2 → Amb 3 := fun a y =>
    fderiv ℝ (affineField g o q) y (EuclideanSpace.single a 1)
  have Dm : ∀ a, Measurable (D a) := fun a => measurable_fderiv_apply_const ℝ _ _
  have Di : ∀ a, IntegrableOn (fun y => ‖D a y‖^2) (Metric.closedBall z 2) := fun a =>
    integrableOn_sq_norm (Dm a).aestronglyMeasurable measurableSet_closedBall
      measure_closedBall_lt_top.ne (fun y _ => norm_fderiv_sample_apply_le W.pos y a)
  have hz1 : z ∈ joinContDisk (rad+1) := by
    simp only [joinContDisk, Metric.mem_closedBall] at hz ⊢
    linarith
  have hT : ∑ a, ∫ y in Metric.closedBall z 2, ‖D a y‖^2 ≤ G := by
    rw [← integral_finsetSum _ fun a _ => Di a]
    exact hslope z hz1
  have ball1 : ∀ y ∈ Metric.closedBall z 1, y ∈ joinContRegion rad := by
    intro y hy
    simp only [joinContDisk, joinContRegion, Metric.mem_closedBall, Metric.mem_ball,
      dist_zero_right] at hz hy ⊢
    linarith [norm_le_norm_add_norm_sub' y z, dist_eq_norm y z]
  have avg : ∀ a, ∫ y in Metric.closedBall z 1,
      ‖averageDeriv ρ g o q y (EuclideanSpace.single a 1)‖^2 ≤
        ∫ y in Metric.closedBall z 2, ‖D a y‖^2 := by
    intro a
    simp only [averageDeriv_apply W.mol W.pos]
    refine setIntegral_sq_norm_average_le W.mol (F := fun x y => D a (y-g • x))
      ((Dm a).comp (measurable_snd.sub (measurable_fst.const_smul g))).stronglyMeasurable
      (fun _ _ => norm_fderiv_sample_apply_le W.pos _ a)
      measure_closedBall_lt_top.ne fun x hx => ?_
    have hv : ‖g • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg W.pos.le]
      exact (mul_le_mul W.le_one hx.le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have shift := (measurePreserving_sub_right volume (g • x)).setIntegral_preimage_emb
      (MeasurableEquiv.subRight (g • x)).measurableEmbedding (fun y => ‖D a y‖^2)
      (Metric.closedBall (z-g • x) 1)
    have pre : (fun y => y-g • x) ⁻¹' Metric.closedBall (z-g • x) 1 =
        Metric.closedBall z 1 := by
      ext y
      simp [dist_eq_norm]
    rw [pre] at shift
    rw [shift]
    refine setIntegral_mono_set (Di a) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Metric.closedBall_subset_closedBall' ?_).eventuallySubset
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
    linarith
  have mi : ∀ a, IntegrableOn
      (fun y => ‖averageDeriv ρ g o q y (EuclideanSpace.single a 1)‖^2)
      (Metric.closedBall z 1) := fun a => by
    refine integrableOn_sq_norm
      (measurable_averageDeriv_apply W.mol W.pos _).aestronglyMeasurable
      measurableSet_closedBall measure_closedBall_lt_top.ne (B := 12/g) fun y _ => ?_
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_single, mul_one]
    exact norm_averageDeriv_le W.mol W.pos y
  have le : joinContEnergy (mollifiedField ρ g (affineField g o q))
      (Metric.closedBall z 1) ≤ ∫ y in Metric.closedBall z 1,
        2 * ∑ a, ‖averageDeriv ρ g o q y (EuclideanSpace.single a 1)‖^2 := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => ?_)
      ((integrable_finsetSum _ fun a _ => mi a).const_mul 2) ?_
    · exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_two
    refine (ae_restrict_iff' measurableSet_closedBall).mpr
      (Filter.Eventually.of_forall fun y hy => ?_)
    have h : ∀ a, ‖fderiv ℝ (mollifiedField ρ g (affineField g o q)) y
        (EuclideanSpace.single a 1)‖^2 ≤
        4*‖averageDeriv ρ g o q y (EuclideanSpace.single a 1)‖^2 := by
      intro a
      have := pow_le_pow_left₀ (norm_nonneg _)
        (W.norm_fderiv_mollified_apply (near y (ball1 y hy)) (EuclideanSpace.single a 1)) 2
      linarith
    have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h a
    rw [← Finset.mul_sum] at this
    unfold insertionEnergyDensity
    linarith
  rw [integral_const_mul, integral_finsetSum _ fun a _ => mi a] at le
  have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => avg a
  have G0 : 0 ≤ G := le_trans (Finset.sum_nonneg fun a _ =>
    integral_nonneg fun y => sq_nonneg _) hT
  linarith

private theorem derivative (W : Window ρ g δ o q M0 M)
    (near : ∀ y ∈ joinContRegion rad, Near g M0 y) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hlip : ∀ (F : E2 → E2 →L[ℝ] Amb 3) (K : ℝ), StronglyMeasurable F → (∀ u, ‖F u‖ ≤ K) →
      ∀ y y', ‖average ρ g F y - average ρ g F y'‖ ≤ Λ*K*‖y-y'‖)
    {H : NNReal} (hH : LipschitzOnWith H (fderiv ℝ (hat : Amb 3 → Amb 3))
      {v | 1/2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1}) :
    DerivativeBound rad (2*(12/g) + H*(12/g)^2 + 2*Λ*(12/g) + 1)
      (mollifiedField ρ g (affineField g o q)) := by
  set K := 12/g with hK
  have K0 : 0 ≤ K := div_nonneg (by norm_num) W.pos.le
  set A : E2 → Amb 3 →L[ℝ] Amb 3 := fun y =>
    hatDeriv (average ρ g (affineField g o q) y) with hA
  set D : E2 → E2 →L[ℝ] Amb 3 := averageDeriv ρ g o q with hD
  have DU : ∀ y ∈ joinContRegion rad,
      fderiv ℝ (mollifiedField ρ g (affineField g o q)) y = (A y).comp (D y) :=
    fun y hy => (W.hasFDerivAt_mollified (near y hy)).fderiv
  have An : ∀ y ∈ joinContRegion rad, ‖A y‖ ≤ 2 := fun y hy =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_two
      (norm_hatDeriv_apply_le (W.norm_average (near y hy)).1)
  have Dn : ∀ y, ‖D y‖ ≤ K := norm_averageDeriv_le W.mol W.pos
  have mlip : ∀ x y, ‖average ρ g (affineField g o q) x -
      average ρ g (affineField g o q) y‖ ≤ K*‖x-y‖ := fun x y =>
    convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (hasFDerivAt_sample_average W.mol W.pos z).hasFDerivWithinAt)
      (fun z _ => Dn z) (mem_univ y) (mem_univ x)
  have ALip : ∀ x ∈ joinContRegion rad, ∀ y ∈ joinContRegion rad,
      ‖A x - A y‖ ≤ H*(K*‖x-y‖) := by
    intro x hx y hy
    have mem : ∀ z ∈ joinContRegion rad, average ρ g (affineField g o q) z ∈
        {v : Amb 3 | 1/2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1} := fun z hz =>
      ⟨(W.norm_average (near z hz)).1, (W.norm_average (near z hz)).2.1⟩
    have e : ∀ z ∈ joinContRegion rad,
        fderiv ℝ (hat : Amb 3 → Amb 3) (average ρ g (affineField g o q) z) = A z :=
      fun z hz => (hasFDerivAt_hat (W.average_ne (near z hz))).fderiv
    have h := hH.dist_le_mul _ (mem x hx) _ (mem y hy)
    rw [e x hx, e y hy, dist_eq_norm, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mlip x y) H.coe_nonneg)
  have DLip : ∀ x y, ‖D x - D y‖ ≤ Λ*K*‖x-y‖ :=
    hlip _ K (measurable_fderiv ℝ _).stronglyMeasurable
      (fun u => norm_fderiv_sample_le W.pos u)
  have H0 : (0:ℝ) ≤ H := H.coe_nonneg
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · rw [DU x hx]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 := mul_le_mul (An x hx) (Dn x) (norm_nonneg _) zero_le_two
    have h2 : 0 ≤ (H:ℝ)*K^2 := mul_nonneg H0 (sq_nonneg _)
    have h3 : 0 ≤ 2*Λ*K := mul_nonneg (mul_nonneg zero_le_two hΛ) K0
    linarith
  · rw [DU x hx, DU y hy]
    have e : (A x).comp (D x) - (A y).comp (D y) =
        (A x - A y).comp (D x) + (A y).comp (D x - D y) := by
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := (ContinuousLinearMap.opNorm_comp_le (A x - A y) (D x)).trans
      (mul_le_mul (ALip x hx y hy) (Dn x) (norm_nonneg _)
        (mul_nonneg H0 (mul_nonneg K0 (norm_nonneg _))))
    have h2 := (ContinuousLinearMap.opNorm_comp_le (A y) (D x - D y)).trans
      (mul_le_mul (An y hy) (DLip x y) (norm_nonneg _) zero_le_two)
    have h3 : 0 ≤ (2*K+1)*‖x-y‖ := mul_nonneg (by linarith) (norm_nonneg _)
    nlinarith

/-- The average of the derivative differs from the derivative by the second
differences. -/
private theorem average_second (W : Window ρ g δ o q M0 M) {S : Set E2}
    (hS : MeasurableSet S) (hv : volume S ≠ ⊤) (hM0 : ∀ y ∈ S, ∀ i, |y i| ≤ g*M0)
    {N : ℕ} (hN : M0+2 ≤ N) (hR : 2*M0 < R) (a : Fin 2) :
    ∫ y in S, ‖averageDeriv ρ g o q y (EuclideanSpace.single a 1) -
      fderiv ℝ (affineField g o q) y (EuclideanSpace.single a 1)‖^2 ≤
        576 * secondDifferenceSq o N q := by
  set D : E2 → Amb 3 := fun y =>
    fderiv ℝ (affineField g o q) y (EuclideanSpace.single a 1) with hD
  have Dm : Measurable D := measurable_fderiv_apply_const ℝ _ _
  have Dn : ∀ y, ‖D y‖ ≤ 12/g := fun y => norm_fderiv_sample_apply_le W.pos y a
  have Fm : Measurable fun p : E2 × E2 => D (p.2-g • p.1) - D p.2 :=
    (Dm.comp (measurable_snd.sub (measurable_fst.const_smul g))).sub
      (Dm.comp measurable_snd)
  have Fn : ∀ x y : E2, ‖D (y-g • x) - D y‖ ≤ 12/g+12/g := fun x y =>
    (norm_sub_le _ _).trans (add_le_add (Dn _) (Dn _))
  have e : ∀ y, averageDeriv ρ g o q y (EuclideanSpace.single a 1) - D y =
      ∫ x, ρ x • (D (y-g • x) - D y) := by
    intro y
    have hi : Integrable fun x => ρ x • D (y-g • x) :=
      integrable_mollifier_smul W.mol
        (Dm.comp (measurable_const.sub (measurable_const_smul g))).aestronglyMeasurable
        (fun x => Dn _)
    rw [averageDeriv_apply W.mol W.pos]
    simp only [smul_sub]
    rw [integral_sub hi ((mollifier_integrable W.mol).smul_const _), integral_smul_const,
      W.mol.2.2.2, one_smul]
  change ∫ y in S, ‖averageDeriv ρ g o q y (EuclideanSpace.single a 1) - D y‖^2 ≤ _
  simp only [e]
  refine setIntegral_sq_norm_average_le W.mol (F := fun x y => D (y-g • x) - D y)
    Fm.stronglyMeasurable Fn hv fun x hx => ?_
  have hcell : ∀ᵐ y : E2, y ∈ S → ‖D (y-g • x) - D y‖^2 ≤
      36 * localSecond o q ⌊y 0/g⌋ ⌊y 1/g⌋ / g^2 := by
    have shift : ∀ᵐ y : E2, Generic g (y-g • x) :=
      (measurePreserving_sub_right volume (g • x)).quasiMeasurePreserving.ae (ae_generic g)
    filter_upwards [ae_generic g, shift] with y h1 h2 _
    obtain ⟨i, j, hi, hj, e1⟩ :=
      grad_adjacent (o := o) (q := q) W.pos (adjacent_self g y) h1 a
    obtain ⟨i', j', hi', hj', e2⟩ :=
      grad_adjacent (o := o) (q := q) W.pos (adjacent_shift W.pos y hx) h2 a
    have h := norm_diff_sub_le o q hi.1 hi.2 hj.1 hj.2 hi'.1 hi'.2 hj'.1 hj'.2 a
    have key : ‖D (y-g • x) - D y‖ ≤
        g⁻¹ * (6 * Real.sqrt (localSecond o q ⌊y 0/g⌋ ⌊y 1/g⌋)) := by
      simp only [hD]
      rw [e1, e2, ← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg W.pos.le]
      exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr W.pos.le)
    refine (pow_le_pow_left₀ (norm_nonneg _) key 2).trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (localSecond_nonneg _ _ _ _), inv_pow]
    ring
  refine (setIntegral_le_sum_cells W.pos hS hM0
    (F := fun m n => 36 * localSecond o q m n / g^2)
    (fun m n => div_nonneg (mul_nonneg (by norm_num) (localSecond_nonneg _ _ _ _))
      (sq_nonneg _)) (fun _ => sq_nonneg _) hcell).trans ?_
  have h := sum_localSecond_le o q hN hR
  have e2 : g^2 * ∑ k ∈ Finset.Icc (-M0) M0 ×ˢ Finset.Icc (-M0) M0,
      36 * localSecond o q k.1 k.2 / g^2 =
      36 * ∑ k ∈ Finset.Icc (-M0) M0 ×ˢ Finset.Icc (-M0) M0, localSecond o q k.1 k.2 := by
    rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_cancel₀ _ (pow_ne_zero 2 W.pos.ne')]
  rw [e2]
  linarith

private theorem grad_close (W : Window ρ g δ o q M0 M) {S : Set E2}
    (hS : MeasurableSet S) (hv : volume S ≠ ⊤) (hM0 : ∀ y ∈ S, ∀ i, |y i| ≤ g*M0)
    (near : ∀ y ∈ S, Near g M0 y) {N : ℕ} (hN : M0+2 ≤ N) (hR : 2*M0 < R) (a : Fin 2) :
    ∫ y in S, ‖fderiv ℝ (affineField g o q) y (EuclideanSpace.single a 1) -
      fderiv ℝ (mollifiedField ρ g (affineField g o q)) y (EuclideanSpace.single a 1)‖^2 ≤
        2*(56*δ^2/g)^2 * volume.real S + 1152 * secondDifferenceSq o N q := by
  set D : E2 → Amb 3 := fun y =>
    fderiv ℝ (affineField g o q) y (EuclideanSpace.single a 1) with hD
  set V : E2 → Amb 3 := fun y => averageDeriv ρ g o q y (EuclideanSpace.single a 1) with hV
  have Dm : Measurable D := measurable_fderiv_apply_const ℝ _ _
  have Vm : Measurable V := measurable_averageDeriv_apply W.mol W.pos _
  have Vn : ∀ y, ‖V y‖ ≤ 12/g := fun y => by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_single, mul_one]
    exact norm_averageDeriv_le W.mol W.pos y
  have i1 : IntegrableOn (fun y => ‖V y - D y‖^2) S :=
    integrableOn_sq_norm (Vm.sub Dm).aestronglyMeasurable hS hv (B := 12/g+12/g)
      (fun y _ => (norm_sub_le _ _).trans
        (add_le_add (Vn y) (norm_fderiv_sample_apply_le W.pos y a)))
  have i2 : IntegrableOn (fun _ : E2 => 2*(56*δ^2/g)^2) S := integrableOn_const hv
  have le : ∫ y in S, ‖D y -
      fderiv ℝ (mollifiedField ρ g (affineField g o q)) y (EuclideanSpace.single a 1)‖^2 ≤
      ∫ y in S, (2*(56*δ^2/g)^2 + 2*‖V y - D y‖^2) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => sq_nonneg _)
      (i2.add (i1.const_mul 2)) ?_
    refine (ae_restrict_iff' hS).mpr (Filter.Eventually.of_forall fun y hy => ?_)
    have h1 := W.grad_normalise (near y hy) a
    have h2 := norm_sub_le_norm_sub_add_norm_sub
      (fderiv ℝ (mollifiedField ρ g (affineField g o q)) y (EuclideanSpace.single a 1))
      (V y) (D y)
    dsimp only
    rw [norm_sub_rev (D y)]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (h2.trans (add_le_add h1 le_rfl)) 2
    exact h3.trans (add_sq_le.trans_eq (by ring))
  refine le.trans ?_
  rw [integral_add i2 (i1.const_mul 2), setIntegral_const, smul_eq_mul, integral_const_mul]
  have := average_second W hS hv hM0 hN hR a
  change ∫ y in S, ‖V y - D y‖^2 ≤ _ at this
  linarith

private theorem value_close (W : Window ρ g δ o q M0 M) {z : E2} (hz : Near g M0 z) :
    ‖affineField g o q z - mollifiedField ρ g (affineField g o q) z‖ ≤ 18*δ := by
  obtain ⟨h1, h2, h3⟩ := W.norm_average hz
  have a := W.average_sub_value hz
  rw [norm_sub_rev] at a
  have b : ‖average ρ g (affineField g o q) z -
      mollifiedField ρ g (affineField g o q) z‖ ≤ 6*δ := by
    rw [norm_sub_rev]
    exact (norm_hat_sub_self (W.average_ne hz) h2).trans_le h3
  have := norm_sub_le_norm_sub_add_norm_sub (affineField g o q z)
    (average ρ g (affineField g o q) z) (mollifiedField ρ g (affineField g o q) z)
  linarith

private theorem gradDistance_triangle {S : ℝ} {u v w : E2 → Amb 3} {Bu Bv Bw : ℝ}
    (hu : ∀ y ∈ joinContDisk S, ‖fderiv ℝ u y‖ ≤ Bu)
    (hv : ∀ y ∈ joinContDisk S, ‖fderiv ℝ v y‖ ≤ Bv)
    (hw : ∀ y ∈ joinContDisk S, ‖fderiv ℝ w y‖ ≤ Bw) :
    gradDistanceSq S u w ≤ 2*gradDistanceSq S u v + 2*gradDistanceSq S v w := by
  have int : ∀ (f h : E2 → Amb 3) (Bf Bh : ℝ), (∀ y ∈ joinContDisk S, ‖fderiv ℝ f y‖ ≤ Bf) →
      (∀ y ∈ joinContDisk S, ‖fderiv ℝ h y‖ ≤ Bh) →
      IntegrableOn (fun y => ∑ a : Fin 2,
        ‖(fderiv ℝ f y - fderiv ℝ h y) (EuclideanSpace.single a 1)‖^2) (joinContDisk S) := by
    intro f h Bf Bh hf hh
    refine integrable_finsetSum _ fun a _ => ?_
    refine integrableOn_sq_norm
      ((measurable_fderiv_apply_const ℝ f _).sub
        (measurable_fderiv_apply_const ℝ h _)).aestronglyMeasurable
      measurableSet_closedBall measure_closedBall_lt_top.ne (B := Bf+Bh) fun y hy => ?_
    change ‖(fderiv ℝ f y - fderiv ℝ h y) (EuclideanSpace.single a 1)‖ ≤ _
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_single, mul_one]
    exact (norm_sub_le _ _).trans (add_le_add (hf y hy) (hh y hy))
  have i1 := (int u v Bu Bv hu hv).const_mul 2
  have i2 := (int v w Bv Bw hv hw).const_mul 2
  unfold gradDistanceSq
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (μ := volume.restrict (joinContDisk S)) i1 i2]
  refine integral_mono (int u w Bu Bw hu hw) (i1.add i2) fun y => ?_
  dsimp only
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ u y (EuclideanSpace.single a 1))
    (fderiv ℝ v y (EuclideanSpace.single a 1)) (fderiv ℝ w y (EuclideanSpace.single a 1))
  simp only [sub_apply]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (add_sq_le.trans_eq (by ring))

private theorem exists_depth {L : ℕ} (hL : 10 ≤ L) (C : ℝ) :
    ∃ jmin : ℕ, 1 ≤ jmin ∧ ∀ j ≥ jmin,
      12*(C*((L:ℝ)^(-(j:ℤ)))^(9/10 : ℝ)) ≤ 1 := by
  have hLr : (1:ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have h0 : Filter.Tendsto (fun j : ℕ => ((L:ℝ)⁻¹)^j) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hLr)
  have h1 := ((h0.rpow_const (p := (9/10 : ℝ)) (Or.inr (by norm_num))).const_mul C).const_mul 12
  rw [Real.zero_rpow (by norm_num), mul_zero, mul_zero] at h1
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (h1.eventually_le_const zero_lt_one)
  refine ⟨max n 1, le_max_right _ _, fun j hj => ?_⟩
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact hn j ((le_max_left _ _).trans hj)

private theorem rpow_facts (hg : 0 < g) (hg1 : g ≤ 1) (C : ℝ) :
    (56*(C*g^(9/10 : ℝ))^2/g)^2 ≤ (56*C^2)^2 * g^(3/10 : ℝ) ∧
      g^(4/5 : ℝ) ≤ g^(3/10 : ℝ) := by
  have h45 : g^(4/5 : ℝ) ≤ g^(3/10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
  refine ⟨?_, h45⟩
  have e1 : (g^(9/10 : ℝ))^2 = g * g^(4/5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]
    conv_rhs => arg 1; rw [← Real.rpow_one g]
    rw [← Real.rpow_add hg]
    norm_num
  have e2 : 56*(C*g^(9/10 : ℝ))^2/g = 56*C^2*g^(4/5 : ℝ) := by
    rw [mul_pow, e1]
    field_simp
  have h1 : (g^(4/5 : ℝ))^2 ≤ g^(3/10 : ℝ) := by
    refine le_trans ?_ h45
    rw [sq]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hg.le _)
      (Real.rpow_le_one hg.le hg1 (by norm_num))
  rw [e2, mul_pow]
  exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

end DelSampleMollification

open Compact Stiff Del MeasureTheory DelSampleMollification in
/-- D1, second part (P2:L4461–4474): the mollification of one lattice sample. -/
theorem DelSampleMollification.proof : DelSampleMollification.Stmt := by
  intro L hL ρ hρ G hG
  refine ⟨4*G, by linarith, fun rad hrad C hC => ?_⟩
  set A := volume.real (joinContDisk (rad+1)) with hA
  have A0 : 0 ≤ A := measureReal_nonneg
  set C5 := 4*(56*C^2)^2*A + 2304*C with hC5
  have C50 : 0 ≤ C5 := by positivity
  obtain ⟨jmin, hj1, hsmall⟩ := exists_depth hL C
  refine ⟨2*C+2*C5+19*C, jmin, by positivity, hj1, fun j hj => ?_⟩
  intro g
  have hLr : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hg : 0 < g := zpow_pos (by linarith) _
  have hg1 : g ≤ 1 := zpow_le_one_of_nonpos₀ hLr (by simp)
  obtain ⟨Λ, hΛ, hlip⟩ := exists_lipschitz_average (E := E2 →L[ℝ] Amb 3) hρ hg
  obtain ⟨H, hH⟩ := exists_lipschitzOnWith_fderiv_hat 3
  refine ⟨2*(12/g) + H*(12/g)^2 + 2*Λ*(12/g) + 1, by positivity,
    fun R _ hR o q hchord hsecond hslope => ?_⟩
  set δ := C*g^(9/10 : ℝ) with hδ
  set N := Nat.ceil (100*(rad+10)/g) with hN
  set M0 : ℤ := ⌈(rad+2)/g⌉ with hM0
  have M0ge : (rad+2)/g ≤ M0 := Int.le_ceil _
  have M0lt : (M0:ℝ) < (rad+2)/g + 1 := Int.ceil_lt_add_one _
  have Nge : 100*(rad+10)/g ≤ N := Nat.le_ceil _
  have inv1 : 1 ≤ g⁻¹ := (one_le_inv₀ hg).mpr hg1
  have room : M0+4 ≤ (N:ℤ) := by
    have h : (M0:ℝ)+4 ≤ N := by
      rw [div_eq_mul_inv] at M0lt Nge
      nlinarith
    exact_mod_cast h
  have M00 : 0 ≤ M0 := Int.ceil_nonneg (div_nonneg (by linarith) hg.le)
  have W : Window ρ g δ o q M0 N :=
    ⟨hρ, hg, hg1, flat_of_chordWindow hchord le_rfl, room, M00, hsmall j hj⟩
  have twice : 2*M0 < R := by
    have h : 2*(M0:ℝ) < R := by
      rw [div_eq_mul_inv] at M0lt hR
      nlinarith
    exact_mod_cast h
  have small : ∀ y : E2, ‖y‖ ≤ rad+2 → ∀ i, |y i| ≤ g*M0 := by
    intro y hy i
    refine ((PiLp.norm_apply_le y i).trans hy).trans ?_
    rw [mul_comm]
    exact (div_le_iff₀ hg).mp M0ge
  have nearn : ∀ y : E2, ‖y‖ ≤ rad+2 → Near g M0 y := by
    intro y hy
    have key : ∀ i, |⌊y i/g⌋| ≤ M0 := by
      intro i
      have h := abs_le.mp (small y hy i)
      rw [abs_le, Int.le_floor]
      constructor
      · rw [le_div_iff₀ hg]; push_cast; linarith [h.1]
      · have : y i/g ≤ (M0:ℝ) := by rw [div_le_iff₀ hg]; linarith [h.2]
        exact (Int.floor_mono this).trans_eq (Int.floor_intCast _)
    exact ⟨key 0, key 1⟩
  have near : ∀ y ∈ joinContRegion rad, Near g M0 y := by
    intro y hy
    simp only [joinContRegion, Metric.mem_ball, dist_zero_right] at hy
    exact nearn y hy.le
  have disk : ∀ y ∈ joinContDisk (rad+1), y ∈ joinContRegion rad := by
    intro y hy
    simp only [joinContRegion, joinContDisk, Metric.mem_ball, Metric.mem_closedBall,
      dist_zero_right] at hy ⊢
    linarith
  intro U
  have hreg : JoinContRegular rad U := regular W near
  have hder : DerivativeBound rad (2*(12/g) + H*(12/g)^2 + 2*Λ*(12/g) + 1) U :=
    derivative W near hΛ hlip hH
  refine ⟨hreg, energy W near hslope, hder, ?_⟩
  intro R' _ h o' q' hh w hgrad hsup
  refine ⟨?_, fun z hz => ?_⟩
  swap
  · have h1 := hsup z hz
    have h2 : ‖affineField g o q z - U z‖ ≤ 18*δ := value_close W (near z (disk z hz))
    have h3 := norm_sub_le_norm_sub_add_norm_sub (w z) (affineField g o q z) (U z)
    have h4 : 0 ≤ (2*C+2*C5)*g^(9/10 : ℝ) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg hg.le _)
    have e : (2*C+2*C5+19*C)*g^(9/10 : ℝ) = (2*C+2*C5)*g^(9/10 : ℝ) + 19*δ := by
      rw [hδ]; ring
    linarith
  have mid : gradDistanceSq (rad+1) (affineField g o q) U ≤ C5*g^(3/10 : ℝ) := by
    have each := fun a : Fin 2 => grad_close W (S := joinContDisk (rad+1))
      measurableSet_closedBall measure_closedBall_lt_top.ne
      (fun y hy => small y (by
        simp only [joinContDisk, Metric.mem_closedBall, dist_zero_right] at hy
        linarith))
      (fun y hy => near y (disk y hy)) (N := N) (by omega) twice a
    have int : ∀ a : Fin 2, IntegrableOn (fun y =>
        ‖fderiv ℝ (affineField g o q) y (EuclideanSpace.single a 1) -
          fderiv ℝ U y (EuclideanSpace.single a 1)‖^2) (joinContDisk (rad+1)) := by
      intro a
      refine integrableOn_sq_norm ((measurable_fderiv_apply_const ℝ _ _).sub
        (measurable_fderiv_apply_const ℝ _ _)).aestronglyMeasurable
        measurableSet_closedBall measure_closedBall_lt_top.ne
        (B := 12/g + (2*(12/g) + H*(12/g)^2 + 2*Λ*(12/g) + 1)) fun y hy => ?_
      refine (norm_sub_le _ _).trans (add_le_add (norm_fderiv_sample_apply_le hg y a) ?_)
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_single, mul_one]
      exact hder.1 y (disk y hy)
    have e : gradDistanceSq (rad+1) (affineField g o q) U =
        ∑ a : Fin 2, ∫ y in joinContDisk (rad+1),
          ‖fderiv ℝ (affineField g o q) y (EuclideanSpace.single a 1) -
            fderiv ℝ U y (EuclideanSpace.single a 1)‖^2 := by
      rw [← integral_finsetSum _ fun a _ => int a]
      rfl
    rw [e, Fin.sum_univ_two]
    have e0 := each 0
    have e1 := each 1
    rw [← hA] at e0 e1
    obtain ⟨f1, f2⟩ := rpow_facts hg hg1 C
    rw [← hδ] at f1
    have b1 := mul_le_mul_of_nonneg_right f1 A0
    have b2 : secondDifferenceSq o N q ≤ C*g^(3/10 : ℝ) :=
      hsecond.trans (mul_le_mul_of_nonneg_left f2 hC.le)
    have e2 : C5*g^(3/10 : ℝ) =
        4*((56*C^2)^2*g^(3/10 : ℝ)*A) + 2304*(C*g^(3/10 : ℝ)) := by
      rw [hC5]; ring
    exact (add_le_add e0 e1).trans (by linarith)
  have tri := gradDistance_triangle (S := rad+1) (u := w) (v := affineField g o q) (w := U)
    (Bu := 12/h) (Bv := 12/g) (Bw := 2*(12/g) + H*(12/g)^2 + 2*Λ*(12/g) + 1)
    (fun y _ => norm_fderiv_sample_le hh y) (fun y _ => norm_fderiv_sample_le hg y)
    (fun y hy => hder.1 y (disk y hy))
  have h4 : 0 ≤ 19*C*g^(3/10 : ℝ) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hg.le _)
  have e : (2*C+2*C5+19*C)*g^(3/10 : ℝ) =
      2*(C*g^(3/10 : ℝ)) + 2*(C5*g^(3/10 : ℝ)) + 19*C*g^(3/10 : ℝ) := by ring
  linarith

end SigmaModel
