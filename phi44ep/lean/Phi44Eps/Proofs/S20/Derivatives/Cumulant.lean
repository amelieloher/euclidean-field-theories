module

public import Phi44Eps.Defs.S20.Trial
public import Phi44Eps.Proofs.S20.Kernels.Weight
public import Phi44Eps.Proofs.S20.Weights.Setting
import Phi44Eps.Proofs.Foundations.CumulantAlgebra.Multilinear
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.S20.Derivatives.Cluster
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Kernels.Heat
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Kernels.Periodic
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Transfer
import Phi44Eps.Proofs.S5.Field.Derivatives
import Phi44Eps.Proofs.S5.Lebowitz.LinearForms
import Phi44Eps.Proofs.S5.ThirdCumulant.Bound
import Phi44Eps.Proofs.S5.ThirdCumulant.Formula
import Phi44Eps.Proofs.S9.Tangent.Response

/-!
# The smoothed covariance as a function of the field

Paper `paper/phi44eps.tex`, lines 9247–9253. The derivative of the covariances `G_t(h)` in the field is a third cumulant. By Lemma 5.6 and the decay of `G_t(0)`, the smoothed third cumulants are bounded at every site by the product of the
bounds of the two functions, for every field. So `e^{r_t²Δ} (G_t(h') - G_t(h)) v` is at most `C r_t^{3(1+α)/2} P P'` at every site if `|h' - h| ≤ P` and `|v| ≤ P'` (`smooth_cov_sub_le`).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.CoarseDeriv

open LowerKernel MovingWeights

section Law

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The third cumulants of the spins. -/
private noncomputable def cum (μ : Measure (X → ℝ)) (x y z : X) : ℝ := jointCumulant μ ![fun φ => φ x, fun φ => φ y, fun φ => φ z]

omit [Fintype X] [DecidableEq X] in
private theorem cum_eq (μ : Measure (X → ℝ)) (x y z : X) : cum μ x y z = ∫ φ, φ x * φ y * φ z ∂μ - (∫ φ, φ x * φ y ∂μ) * ∫ φ, φ z ∂μ - (∫ φ, φ x * φ z ∂μ) * ∫ φ, φ y ∂μ -
    (∫ φ, φ y * φ z ∂μ) * ∫ φ, φ x ∂μ + 2 * (∫ φ, φ x ∂μ) * (∫ φ, φ y ∂μ) * ∫ φ, φ z ∂μ := by
  rw [cum, ThirdCumulant.jointCumulant_fin_three]
  rfl

omit [Fintype X] [DecidableEq X] in
private theorem cum_swap₁₂ (μ : Measure (X → ℝ)) (x y z : X) : cum μ x y z = cum μ y x z := by
  have e1 : ∫ φ, φ x * φ y * φ z ∂μ = ∫ φ, φ y * φ x * φ z ∂μ := by simp only [mul_comm (_ : ℝ)]
  have e2 : ∫ φ, φ x * φ y ∂μ = ∫ φ, φ y * φ x ∂μ := by simp only [mul_comm (_ : ℝ)]
  rw [cum_eq, cum_eq, e1, e2]
  ring

omit [Fintype X] [DecidableEq X] in
private theorem cum_swap₂₃ (μ : Measure (X → ℝ)) (x y z : X) : cum μ x y z = cum μ x z y := by
  have e1 : ∫ φ, φ x * φ y * φ z ∂μ = ∫ φ, φ x * φ z * φ y ∂μ := by simp only [mul_right_comm]
  have e2 : ∫ φ, φ y * φ z ∂μ = ∫ φ, φ z * φ y ∂μ := by simp only [mul_comm (_ : ℝ)]
  rw [cum_eq, cum_eq, e1, e2]
  ring

omit [DecidableEq X] in
/-- The cumulant of three linear functions of the spins. -/
private theorem cum_linear {μ : Measure (X → ℝ)} (hμ : HasExpMoments μ) (u v w : X → ℝ) :
    jointCumulant μ ![linearSum univ u, linearSum univ v, linearSum univ w] = tri (cum μ) u v w := by
  have hP := hμ.1
  have h := (jointCumulantMultilinear (X → ℝ) μ (Fin 3) X ![u, v, w] (fun _ x φ => φ x) fun c Q =>
    Lebowitz.integrable_of_expBounded hμ (by fun_prop) (Lebowitz.expBounded_prod Q c)).2
  have e1 : (fun (i : Fin 3) (φ : X → ℝ) => ∑ k, ![u, v, w] i k * φ k) = ![linearSum univ u, linearSum univ v, linearSum univ w] := by
    funext i
    fin_cases i <;> rfl
  rw [e1] at h
  rw [h, tri]
  let e : (Fin 3 → X) ≃ X × X × X := ⟨fun c => (c 0, c 1, c 2), fun p => ![p.1, p.2.1, p.2.2], fun c => by funext i; fin_cases i <;> rfl, fun p => rfl⟩
  rw [Fintype.sum_equiv e _ (fun p => u p.1 * v p.2.1 * w p.2.2 * cum μ p.1 p.2.1 p.2.2) fun c => ?_]
  · rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun x _ => Fintype.sum_prod_type _
  · rw [Fin.prod_univ_three]
    refine congrArg₂ (· * ·) rfl (congrArg (jointCumulant μ) ?_)
    funext i
    fin_cases i <;> rfl

omit [DecidableEq X] in
private theorem isThird_ferro {g : ℝ≥0∞} {b : ℝ} {J : Matrix X X ℝ} (hg : IsFerroParam g b) (hJ : IsFerromagnetic J) (hG : ∀ x y, 0 ≤ pairMoment (ferroLaw g b J 0) x y) (h : X → ℝ) :
    IsThird (cum (ferroLaw g b J h)) (pairMoment (ferroLaw g b J 0)) := by
  obtain ⟨hμ, -, hb⟩ := thirdCumulantInField X g b J h hg hJ
  refine ⟨cum_swap₁₂ _, cum_swap₂₃ _, hG, fun f₁ f₂ f₃ h1 h2 h3 => ?_⟩
  have h := hb univ f₁ f₂ f₃ h1 h2 h3
  rwa [cum_linear hμ] at h

/-- The change of the covariances if the field changes: the mean value theorem along a segment of fields. -/
private theorem cov_sub_le {g : ℝ≥0∞} {b : ℝ} {J : Matrix X X ℝ} (hg : IsFerroParam g b) (hJ : J.IsSymm) (u v δ h : X → ℝ) {M : ℝ}
    (hM : ∀ θ : ℝ, |tri (cum (ferroLaw g b J (h + θ • δ))) u v δ| ≤ M) :
    |∑ x, u x * ∑ y, (fieldCov (ferroLaw g b J (h + δ)) x y - fieldCov (ferroLaw g b J h) x y) * v y| ≤ M := by
  let f : ℝ → ℝ := fun θ => ∑ x, ∑ y, u x * v y * fieldCov (ferroLaw g b J (h + θ • δ)) x y
  have hμ (θ : ℝ) : HasExpMoments (ferroLaw g b J (h + θ • δ)) := (fieldDerivatives X g b J (h + θ • δ) δ hg hJ).1
  have hd (θ : ℝ) : HasDerivAt f (tri (cum (ferroLaw g b J (h + θ • δ))) u v δ) θ := by
    have h1 (x y : X) : HasDerivAt (fun t : ℝ => fieldCov (ferroLaw g b J (h + t • δ)) x y) (∑ z, δ z * cum (ferroLaw g b J (h + θ • δ)) x y z) θ := by
      have h2 := (fieldDerivatives X g b J (h + θ • δ) δ hg hJ).2.2 x y
      have h3 : (fun t : ℝ => fieldCov (ferroLaw g b J (h + t • δ)) x y) = fun t => (fun s : ℝ => fieldCov (ferroLaw g b J (h + θ • δ + s • δ)) x y) (t - θ) := by
        funext t
        have e : h + θ • δ + (t - θ) • δ = h + t • δ := by rw [sub_smul]; abel
        simp only [e]
      have h4 : jointCumulant (ferroLaw g b J (h + θ • δ)) ![fun φ => φ x, fun φ => φ y, linearSum univ δ] = ∑ z, δ z * cum (ferroLaw g b J (h + θ • δ)) x y z := by
        have h5 := cum_linear (hμ θ) (Pi.single x 1) (Pi.single y 1) δ
        have e (x : X) : linearSum univ (Pi.single x 1 : X → ℝ) = fun φ => φ x := by
          funext φ
          simp [linearSum, Pi.single_apply]
        rw [e, e] at h5
        rw [h5, tri, sum_eq_single x (fun x' _ hx => by simp [hx]) (fun h => absurd (mem_univ x) h), sum_eq_single y (fun y' _ hy => by simp [hy]) (fun h => absurd (mem_univ y) h)]
        simp
      rw [h3, ← h4]
      have h6 : HasDerivAt (fun t : ℝ => t - θ) 1 θ := (hasDerivAt_id θ).sub_const θ
      have h7 := HasDerivAt.comp θ (h₂ := fun s : ℝ => fieldCov (ferroLaw g b J (h + θ • δ + s • δ)) x y) (by rw [sub_self]; exact h2) h6
      exact h7.congr_deriv (mul_one _)
    refine (HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => (h1 x y).const_mul (u x * v y)).congr_deriv ?_
    rw [tri]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun z _ => by ring
  have h1 := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (C := M) (fun θ _ => (hd θ).hasDerivWithinAt) (fun θ _ => hM θ) (Set.mem_univ 0) (Set.mem_univ 1)
  rw [sub_zero, norm_one, mul_one] at h1
  have e : ∑ x, u x * ∑ y, (fieldCov (ferroLaw g b J (h + δ)) x y - fieldCov (ferroLaw g b J h) x y) * v y = f 1 - f 0 := by
    simp only [f, one_smul, zero_smul, add_zero, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [e]
  exact h1

end Law

/-- The weighted row sums of the covariances without field. -/
private theorem row_pair {S : StaticConstants} {G : GoodTorusConstants} {c C : ℝ} {B : LowerBlock} {R : ℝ} (hc : 0 < c) (hB : Facts S G c C B R) {t : ℝ} (ht : t ∈ Set.Icc (-1) B.last) (x : TorusSite B.N) :
    ∑ y, wt (B.len t) (x - y) ^ 60 * pairMoment (torusCutLaw B.N B.ε B.g B.lam (B.len t) 0) x y ≤ (Nat.factorial 60 * (c⁻¹ ^ 60 * Real.exp c)) * |C| * B.len t ^ alphaExp B.ε := by
  have hl := B.len_pos hB.r_pos t
  have hK : 0 < (Nat.factorial 60 : ℝ) * (c⁻¹ ^ 60 * Real.exp c) := by positivity
  set K : ℝ := Nat.factorial 60 * (c⁻¹ ^ 60 * Real.exp c)
  set T := twoPoint (torusCutLaw B.N B.ε B.g B.lam (B.len t) 0) with hT
  have h1 : ∑ y, wt (B.len t) (x - y) ^ 60 * pairMoment (torusCutLaw B.N B.ε B.g B.lam (B.len t) 0) x y = ∑ z, wt (B.len t) z ^ 60 * T z := by
    refine Eq.trans (sum_congr rfl fun y _ => ?_) ((Equiv.subRight x).sum_comp fun z => wt (B.len t) z ^ 60 * T z)
    rw [← SourceTangent.fieldCov_zero_eq_pairMoment hB.param, fieldCov_zero hB, wt_sub_comm]
    rfl
  rw [h1]
  calc _ ≤ ∑ z, K * (Real.exp (c * torusNorm z / B.len t) * T z) := sum_le_sum fun z _ => by
        have h2 := one_add_pow_le_exp 60 hc (div_nonneg (torusNorm_nonneg z) hl.le)
        rw [← mul_div_assoc] at h2
        exact (mul_le_mul_of_nonneg_right h2 (twoPoint_nonneg hB t z)).trans_eq (by ring)
    _ = K * ∑ z, Real.exp (c * torusNorm z / B.len t) * T z := (mul_sum _ _ _).symm
    _ ≤ K * (C * B.len t ^ alphaExp B.ε) := mul_le_mul_of_nonneg_left (hB.row t ht) hK.le
    _ ≤ K * (|C| * B.len t ^ alphaExp B.ε) := by
        have := Real.rpow_nonneg hl.le (alphaExp B.ε)
        gcongr
        exact le_abs_self C
    _ = _ := by ring

/-- **The smoothed covariance as a function of the field** (line 9253), at every site and for all fields. -/
theorem smooth_cov_sub_le {c : ℝ} (hc : 0 < c) (C : ℝ) : ∃ A : ℝ, 0 < A ∧ ∀ (S : StaticConstants) (G : GoodTorusConstants) (B : LowerBlock) (R : ℝ), Facts S G c C B R → ∀ t ∈ Set.Icc (-1) B.last,
    ∀ h h' v P P' : B.Fld, (∀ x, 0 < P x) → (∀ x a, P x ≤ P a * wt (B.len t) (x - a) ^ 5) → (∀ x, 0 < P' x) → (∀ x a, P' x ≤ P' a * wt (B.len t) (x - a) ^ 5) →
      (∀ x, |h' x - h x| ≤ P x) → (∀ x, |v x| ≤ P' x) → ∀ z : TorusSite B.N,
        |∑ x, torusSmoothingKernel B.N (B.len t) (z - x) * ∑ y, (fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len t) h') x y - fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len t) h) x y) * v y| ≤
          A * B.len t ^ (3 * (1 + B.α) / 2) * (P z * P' z) := by
  obtain ⟨D, hD, hheat⟩ := heatPower_le 0 0 71
  set Γ₀ : ℝ := (Nat.factorial 60 * (c⁻¹ ^ 60 * Real.exp c)) * |C| with hΓ₀
  have hΓ0 : 0 ≤ Γ₀ := by positivity
  set Λ : ℝ := 64 * Γ₀ + 1 with hΛ
  have hΛ0 : 0 < Λ := by positivity
  refine ⟨16 * Real.exp (2 * Λ) * Λ * D ^ 3 * 64 ^ 2, by positivity, fun S G B R hB t ht h h' v P P' hP hPw hP' hPw' hδ hv z => ?_⟩
  have hr1 := hB.one_le t ht
  have hr := B.len_pos hB.r_pos t
  set r := B.len t with hrdef
  have hJ := ObsEnergy.isFerromagnetic_torusMatrix_cut (N := B.N) (ε := B.ε) ⟨hB.ε_pos.le, hB.ε_le⟩ B.lam hr
  have hG (x y : TorusSite B.N) : 0 ≤ pairMoment (torusCutLaw B.N B.ε B.g B.lam r 0) x y := by
    rw [← SourceTangent.fieldCov_zero_eq_pairMoment hB.param]
    exact (SourceTangent.fieldCov_bounds hB.ε_pos.le hB.ε_le hB.param hr 0 x y).1
  set η : ℝ := r ^ (-((3 + B.α) / 2)) with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos hr _
  have hbnd : 64 * η ^ 2 * (Γ₀ * r ^ alphaExp B.ε) * r ^ 3 ≤ Λ := by
    have e : η ^ 2 * r ^ alphaExp B.ε * r ^ 3 = 1 := by
      rw [hη, ← Real.rpow_natCast, ← Real.rpow_natCast r 3, ← Real.rpow_mul hr.le, ← Real.rpow_add hr, ← Real.rpow_add hr, LowerBlock.α]
      convert Real.rpow_zero r using 2
      push_cast
      ring
    calc _ = 64 * Γ₀ * (η ^ 2 * r ^ alphaExp B.ε * r ^ 3) := by ring
      _ ≤ _ := by rw [e, mul_one, hΛ]; linarith
  have hk0 (x : TorusSite B.N) : 0 ≤ torusSmoothingKernel B.N r x := Kernels.torusHeatKernel_nonneg B.N (sq_nonneg r) x
  have hk1 : ∑ x, torusSmoothingKernel B.N r x = 1 := by
    have h1 := ((torusFunctionalCalculus B.N).2.2.1 fun X => Real.exp (-(r ^ 2 * X))).1
    rw [torusHeat_eq] at h1
    exact h1.trans (by simp)
  have hkD (x : TorusSite B.N) : torusSmoothingKernel B.N r x ≤ D * (r ^ 3)⁻¹ * (wt r x ^ 71)⁻¹ := by
    have h1 := hheat B.N r hr1 (hB.le_side ht) [] rfl x
    simp only [pow_zero, one_mul, add_zero] at h1
    rw [torusHeat_eq] at h1
    exact (le_abs_self _).trans h1
  have key (θ : ℝ) := smooth_tri_le (D := D * (r ^ 3)⁻¹) hr1 (isThird_ferro hB.param hJ hG (h + θ • (h' - h))) (row_pair hc hB ht) hη0 hbnd (by positivity) hk0 hk1 hkD hP' hPw' hP hPw hv
    (v' := h' - h) hδ z
  have h1 := cov_sub_le hB.param hJ.1 (fun x => torusSmoothingKernel B.N r (z - x)) v (h' - h) h key
  rw [add_sub_cancel] at h1
  refine h1.trans_eq ?_
  have e : (D * (r ^ 3)⁻¹ / η) ^ 3 * (64 * r ^ 3) ^ 2 = D ^ 3 * 64 ^ 2 * r ^ (3 * (1 + B.α) / 2) := by
    have e1 : r ^ (3 * (1 + B.α) / 2) = (r ^ 3)⁻¹ * (η⁻¹) ^ 3 := by
      rw [hη, ← Real.rpow_neg hr.le, neg_neg, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg hr.le, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
      congr 1
      push_cast
      ring
    rw [e1]
    field_simp
  calc _ = 16 * Real.exp (2 * Λ) * Λ * ((D * (r ^ 3)⁻¹ / η) ^ 3 * (64 * r ^ 3) ^ 2) * (P' z * P z) := by ring
    _ = _ := by rw [e]; ring

end Phi44Eps.Proofs.CoarseDeriv
