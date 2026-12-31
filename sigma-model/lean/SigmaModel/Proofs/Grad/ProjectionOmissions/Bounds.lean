module

public import SigmaModel.Statements.Grad.Assembly
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# Pointwise bounds for site gradients (P2:L3499, L3581–3589)

The squared site derivative of a complex test, the Cauchy–Schwarz inequality with site weights
for its derivative along a tangent velocity, and the comparison of the site gradient with the
dual of a metric which is bounded by the counting norm.
-/

public section

open SigmaModel.Compact SigmaModel.Grad

namespace SigmaModel.GradProjectionOmissions

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

/-- The ambient coordinate direction `j` of the tangent space at the site `x`. -/
@[expose] noncomputable def siteDir (q : Config X n) (x : X) (j : Fin n) : X → Amb n :=
  Pi.single x (Bg.spinProj (q x : Amb n) (EuclideanSpace.single j 1))

private theorem norm_spin (q : Sph n) : ‖(q : Amb n)‖ = 1 := by simp

theorem norm_spinProj_le (e : Sph n) (v : Amb n) : ‖Bg.spinProj (e : Amb n) v‖ ≤ ‖v‖ := by
  have h : ‖Bg.spinProj (e : Amb n) v‖ ^ 2 = ‖v‖ ^ 2 - inner ℝ (e : Amb n) v ^ 2 := by
    unfold Bg.spinProj
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, real_inner_comm, norm_spin, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [h]
  exact sub_le_self _ (sq_nonneg _)

private theorem amb_expand (v : Amb n) : ∑ j, v j • EuclideanSpace.single j (1 : ℝ) = v := by
  have h := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using h

/-- Projecting a combination of the basis vectors. -/
private theorem spinProj_sum (e : Amb n) (c : Fin n → ℝ) :
    Bg.spinProj e (∑ j, c j • EuclideanSpace.single j (1 : ℝ)) =
      ∑ j, c j • Bg.spinProj e (EuclideanSpace.single j 1) := by
  unfold Bg.spinProj
  simp only [inner_sum, real_inner_smul_right, Finset.sum_smul, smul_sub, smul_smul,
    Finset.sum_sub_distrib]

omit [Fintype X] in
private theorem single_eq_sum (q : Config X n) (x : X) (c : Fin n → ℝ) :
    (Pi.single x (Bg.spinProj (q x : Amb n) (∑ j, c j • EuclideanSpace.single j (1 : ℝ))) :
      X → Amb n) = ∑ j, c j • siteDir q x j := by
  rw [spinProj_sum]
  funext y
  unfold siteDir
  rcases eq_or_ne y x with rfl | hy
  · simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same]
  · simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_of_ne hy, smul_zero,
      Finset.sum_const_zero]

omit [DecidableEq X] in
private theorem normalized_clm (L : ℂ →L[ℝ] ℝ) (f : Config X n → ℂ) :
    normalizedExtension (fun q => L (f q)) = L ∘ normalizedExtension f := by
  funext v
  unfold normalizedExtension
  simp only [Function.comp_apply]
  split
  · rfl
  · exact L.map_zero.symm

/-- The squared site derivative of a differentiable complex test. -/
theorem complexSiteSq_eq (f : Config X n → ℂ) (q : Config X n) (x : X)
    (hd : DifferentiableAt ℝ (normalizedExtension f) (Bg.ambientConfig q)) :
    complexSiteSq f q x = ∑ j,
      ‖fderiv ℝ (normalizedExtension f) (Bg.ambientConfig q) (siteDir q x j)‖ ^ 2 := by
  have h (L : ℂ →L[ℝ] ℝ) : derivative (fun q => L (f q)) q =
      L.comp (fderiv ℝ (normalizedExtension f) (Bg.ambientConfig q)) := by
    unfold derivative
    rw [normalized_clm]
    exact (L.hasFDerivAt.comp _ hd.hasFDerivAt).fderiv
  have hre : (fun q => (f q).re) = fun q => Complex.reCLM (f q) := rfl
  have him : (fun q => (f q).im) = fun q => Complex.imCLM (f q) := rfl
  unfold complexSiteSq siteDerivativeSq
  rw [hre, him, h, h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rfl

theorem measurable_complexSiteSq (f : Config X n → ℂ) (x : X) :
    Measurable (fun q : Config X n => complexSiteSq f q x) := by
  have hamb : Continuous (Bg.ambientConfig : Config X n → X → Amb n) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have hdir (j : Fin n) : Continuous (fun q : Config X n => siteDir q x j) := by
    have hs : Continuous (fun q : Config X n =>
        Bg.spinProj (q x : Amb n) (EuclideanSpace.single j 1)) := by
      have hq : Continuous (fun q : Config X n => (q x : Amb n)) :=
        continuous_subtype_val.comp (continuous_apply x)
      unfold Bg.spinProj
      have hi : Continuous (fun q : Config X n =>
          inner ℝ (q x : Amb n) (EuclideanSpace.single j (1 : ℝ))) :=
        Continuous.inner (𝕜 := ℝ) hq continuous_const
      exact continuous_const.sub (hi.smul hq)
    exact (continuous_single x).comp hs
  have h (F : Config X n → ℝ) (j : Fin n) :
      Measurable (fun q => derivative F q (siteDir q x j)) := by
    unfold derivative
    exact ContinuousLinearMap.measurable_apply₂.comp
      (((measurable_fderiv ℝ (normalizedExtension F)).comp hamb.measurable).prodMk
        (hdir j).measurable)
  unfold complexSiteSq siteDerivativeSq
  exact (Finset.measurable_sum _ fun j _ => (h (fun q => (f q).re) j).pow_const 2).add
    (Finset.measurable_sum _ fun j _ => (h (fun q => (f q).im) j).pow_const 2)

/-- Cauchy–Schwarz with site weights for the derivative along a tangent velocity
(P2:L3581–3583). -/
theorem norm_fderiv_sq_le (f : Config X n → ℂ) (q : Config X n)
    (hd : DifferentiableAt ℝ (normalizedExtension f) (Bg.ambientConfig q))
    (u : X → Amb n) (hu : Tangent q u) (κ : X → ℝ) (hκ : ∀ x, 0 < κ x) :
    ‖fderiv ℝ (normalizedExtension f) (Bg.ambientConfig q) u‖ ^ 2 ≤
      (∑ x, κ x * complexSiteSq f q x) * ∑ x, ‖u x‖ ^ 2 / κ x := by
  set D := fderiv ℝ (normalizedExtension f) (Bg.ambientConfig q) with hD
  have hsingle : ∀ x, (Pi.single x (u x) : X → Amb n) = ∑ j, u x j • siteDir q x j := by
    intro x
    rw [← single_eq_sum q x fun j => u x j, amb_expand]
    congr 1
    unfold Bg.spinProj
    rw [hu x, zero_smul, sub_zero]
  have hexp : D u = ∑ p : X × Fin n, u p.1 p.2 • D (siteDir q p.1 p.2) := by
    conv_lhs => rw [← Finset.univ_sum_single u]
    rw [map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hsingle, map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  have hnorm : ‖D u‖ ≤ ∑ p : X × Fin n,
      (|u p.1 p.2| / Real.sqrt (κ p.1)) *
        (Real.sqrt (κ p.1) * ‖D (siteDir q p.1 p.2)‖) := by
    rw [hexp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => le_of_eq ?_)
    have h : Real.sqrt (κ p.1) ≠ 0 := (Real.sqrt_pos.mpr (hκ p.1)).ne'
    rw [norm_smul, Real.norm_eq_abs]
    field_simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : X × Fin n => |u p.1 p.2| / Real.sqrt (κ p.1))
    (fun p : X × Fin n => Real.sqrt (κ p.1) * ‖D (siteDir q p.1 p.2)‖)
  have h1 : ∑ p : X × Fin n, (|u p.1 p.2| / Real.sqrt (κ p.1)) ^ 2 =
      ∑ x, ‖u x‖ ^ 2 / κ x := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [div_pow, sq_abs, Real.sq_sqrt (hκ x).le]
  have h2 : ∑ p : X × Fin n, (Real.sqrt (κ p.1) * ‖D (siteDir q p.1 p.2)‖) ^ 2 =
      ∑ x, κ x * complexSiteSq f q x := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [complexSiteSq_eq f q x hd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hκ x).le]
  rw [h1, h2, mul_comm] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcs

/-- A metric bounded by the counting norm controls the site gradient by its dual
(P2:L3586). -/
theorem sum_siteDerivativeSq_le_dual {R : ℕ} [NeZero R] (K : ℝ)
    (W : Matrix (Site R R) (Site R R) ℝ) (q : Config (Site R R) n) {B : ℝ} (hB : 0 < B)
    (hmet : ∀ v, Tangent q v → countSq v / 2 ≤ metric K W q v ∧
      metric K W q v ≤ B * countSq v) (f : Config (Site R R) n → ℝ) :
    ∑ x, siteDerivativeSq f q x ≤
      B * dualSq q (metric K W q) (derivative f q).toLinearMap := by
  set ξ := derivative f q with hξ
  set c : Site R R → Fin n → ℝ := fun x j => ξ (siteDir q x j) with hc
  set N := ∑ x, ∑ j, c x j ^ 2 with hN
  have hsum : ∑ x, siteDerivativeSq f q x = N := rfl
  rw [hsum]
  have hbdd : BddAbove (dualSet q (metric K W q) ξ.toLinearMap) := by
    refine ⟨(‖ξ‖ * Real.sqrt 2) ^ 2, ?_⟩
    rintro a ⟨v, hv, hv1, rfl⟩
    have h2 : countSq v ≤ 2 := by linarith [(hmet v hv).1]
    have hnv : ‖v‖ ≤ Real.sqrt 2 := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun x => ?_
      refine Real.le_sqrt_of_sq_le (le_trans ?_ h2)
      exact Finset.single_le_sum (f := fun x => ‖v x‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ x)
    have h := (ξ.le_opNorm v).trans (mul_le_mul_of_nonneg_left hnv (norm_nonneg _))
    rw [Real.norm_eq_abs] at h
    change (ξ v) ^ 2 ≤ _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hN0 : 0 ≤ N := by positivity
  rcases hN0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hB.le (gradDual_nonneg ..)
  set G : Site R R → Amb n := fun x =>
    Bg.spinProj (q x : Amb n) (∑ j, c x j • EuclideanSpace.single j (1 : ℝ)) with hG
  have hGt : Tangent q G := by
    intro x
    simp only [hG, Bg.spinProj, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_spin, one_pow, mul_one, sub_self]
  have hξG : ξ G = N := by
    conv_lhs => rw [← Finset.univ_sum_single G]
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hG, single_eq_sum q x (c x), map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, sq]
  have hGn : countSq G ≤ N := by
    refine Finset.sum_le_sum fun x _ => ?_
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_spinProj_le (q x) _) 2).trans_eq ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Pi.single_apply]
  set s := (Real.sqrt (B * N))⁻¹ with hs
  have hBN : 0 < B * N := mul_pos hB h0
  have hs2 : s ^ 2 = (B * N)⁻¹ := by rw [hs, inv_pow, Real.sq_sqrt hBN.le]
  have htan : Tangent q (s • G) := fun x => by
    rw [Pi.smul_apply, real_inner_smul_right, hGt x, mul_zero]
  have hcount : countSq (s • G) = s ^ 2 * countSq G := by
    unfold countSq
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by
      rw [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hm1 : metric K W q (s • G) ≤ 1 := by
    refine (hmet _ htan).2.trans ?_
    rw [hcount, hs2]
    calc B * ((B * N)⁻¹ * countSq G) ≤ B * ((B * N)⁻¹ * N) := by
          gcongr
      _ = 1 := by field_simp
  have hle : (ξ (s • G)) ^ 2 ≤ dualSq q (metric K W q) ξ.toLinearMap :=
    le_csSup hbdd ⟨s • G, htan, hm1, rfl⟩
  have hval : (ξ (s • G)) ^ 2 = N / B := by
    rw [map_smul, smul_eq_mul, mul_pow, hs2, hξG]
    field_simp
  rw [hval, div_le_iff₀ hB, mul_comm] at hle
  exact hle

theorem sum_complexSiteSq_le_dual {R : ℕ} [NeZero R] (K : ℝ)
    (W : Matrix (Site R R) (Site R R) ℝ) (q : Config (Site R R) n) {B : ℝ} (hB : 0 < B)
    (hmet : ∀ v, Tangent q v → countSq v / 2 ≤ metric K W q v ∧
      metric K W q v ≤ B * countSq v) (f : Config (Site R R) n → ℂ) :
    ∑ x, complexSiteSq f q x ≤ B * complexDualSq K W f q := by
  unfold complexSiteSq complexDualSq
  rw [Finset.sum_add_distrib, mul_add]
  exact add_le_add (sum_siteDerivativeSq_le_dual K W q hB hmet _)
    (sum_siteDerivativeSq_le_dual K W q hB hmet _)

end SigmaModel.GradProjectionOmissions
