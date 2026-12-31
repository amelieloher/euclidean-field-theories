module

public import Phi44Eps.Proofs.S19.Gauss.Coupling
public import Phi44Eps.Proofs.S19.Gauss.Quartic
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S19.BlockBounds.Weights
import Phi44Eps.Proofs.S19.Gauss.Matrices
import Phi44Eps.Proofs.S19.Gauss.QuadBound
import Phi44Eps.Proofs.S19.Gauss.Relax
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The two processes are close

Paper `paper/phi44eps.tex`, lines 8395–8400. In `L⁴` the two processes `k(t)` and `h̄ + k̃(t)` differ at the site `x` by at most `C (ε/ρ) r^{-(3+α)/2} w(x)^{10}`; so the two values of the polynomial `𝒬₂(·) v̄` differ in `L²` by
`C (ε²/ρ) ‖v‖_h`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace Phi44Eps.Proofs.GaussReduction

variable {B : UpperBlock} {C c : ℝ} {h : B.Fld} {b : B.Mat} {Ω : Type} {𝓕 : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} {k₀ Z : ℝ → Ω → B.Fld}

/-- Every `Z(t)` has the law `centredGaussian (D𝒮⁻¹)`. -/
theorem IsCoupling.map_Z (H : BlockBds C c B) (K : IsCoupling B h b 𝓕 P k₀ Z) (t : ℝ) : P.map (Z t) = B.gauss := by
  have hP := K.prob
  refine ObsLaws.map_eq_centredGaussian (K.measurable_Z t) (K.gaussian.comp_right fun x : TorusSite B.N => (t, x)) (K.mean_zero t) ?_ fun x y => ?_
  · rw [← inv_precision H]
    exact (precision_posDef H).inv.posSemidef
  · rw [K.covariance t t le_rfl, sub_self, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]

private theorem memLp_Z (K : IsCoupling B h b 𝓕 P k₀ Z) (t : ℝ) (x : TorusSite B.N) : MemLp (fun ω => Z t ω x) 4 P :=
  (K.gaussian.hasGaussianLaw_eval (t, x)).memLp (by simp)

/-- A function bounded by a power of the weight is in `L⁴`. -/
private theorem eLpNorm_four_obs (H : BlockBds C c B) (K : IsCoupling B h b 𝓕 P k₀ Z) {F : B.Fld → ℝ} (hF : Measurable F) {κ : ℝ} (hκ : 0 ≤ κ) {x : TorusSite B.N} {p : ℕ} (hp : p ≤ 10)
    (hb : ∀ k, |F k| ≤ κ * B.wr k x ^ p) (t : ℝ) : eLpNorm (fun ω => F (k₀ t ω)) 4 P ≤ ENNReal.ofReal (κ * C * B.w h x ^ 10) := by
  have hw := zero_le_one.trans (one_le_w H h x)
  have hC := zero_le_one.trans H.one_le_C
  have hFk : AEStronglyMeasurable (fun ω => F (k₀ t ω)) P := (hF.comp (K.measurable_k t)).aestronglyMeasurable
  rw [eLpNorm_four_le_iff hFk (by positivity), ← lintegral_map (f := fun k => ENNReal.ofReal (F k ^ 4)) (by fun_prop) (K.measurable_k t), (K.law t).map_eq]
  have h1 (k : B.Fld) : F k ^ 4 ≤ κ ^ 4 * B.wr k x ^ 40 := by
    have h2 := one_le_wr H k x
    calc F k ^ 4 = |F k| ^ 4 := ((by decide : Even 4).pow_abs _).symm
      _ ≤ (κ * B.wr k x ^ 10) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) ((hb k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h2 hp) hκ)) 4
      _ = _ := by ring
  have hw0 (k : B.Fld) : 0 ≤ κ ^ 4 * B.wr k x ^ 40 := mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans (one_le_wr H k x)) _)
  calc _ ≤ ∫⁻ k, ENNReal.ofReal (κ ^ 4 * B.wr k x ^ 40) ∂B.obs h := lintegral_mono fun k => ENNReal.ofReal_le_ofReal (h1 k)
    _ = ENNReal.ofReal (∫ k, κ ^ 4 * B.wr k x ^ 40 ∂B.obs h) := (ofReal_integral_eq_lintegral_ofReal ((H.size_integrable h x).const_mul _) (ae_of_all _ hw0)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul]
        calc κ ^ 4 * ∫ k, B.wr k x ^ 40 ∂B.obs h ≤ κ ^ 4 * (C ^ 4 * B.w h x ^ 40) :=
              mul_le_mul_of_nonneg_left ((H.size_le h x).trans (mul_le_mul_of_nonneg_right (le_self_pow₀ H.one_le_C (by norm_num)) (pow_nonneg hw _))) (by positivity)
          _ = _ := by ring

private theorem eLpNorm_k (H : BlockBds C c B) (K : IsCoupling B h b 𝓕 P k₀ Z) (t : ℝ) (x : TorusSite B.N) : eLpNorm (fun ω => k₀ t ω x) 4 P ≤ ENNReal.ofReal (srcUnit B * C * B.w h x ^ 10) :=
  eLpNorm_four_obs H K (F := fun k => k x) (measurable_pi_apply x) (srcUnit_pos H).le (p := 1) (by norm_num) (fun k => by simpa only [pow_one] using abs_source_le_self H k x) t

private theorem eLpNorm_defect (H : BlockBds C c B) (K : IsCoupling B h b 𝓕 P k₀ Z) (t : ℝ) (x : TorusSite B.N) :
    eLpNorm (fun ω => meanDefect B (k₀ t ω) x) 4 P ≤ ENNReal.ofReal (C * B.ε / B.d * srcUnit B * C * B.w h x ^ 10) := by
  have := H.eps_pos
  have := H.d_pos
  have := srcUnit_pos H
  have := zero_le_one.trans H.one_le_C
  exact eLpNorm_four_obs H K (F := fun k => meanDefect B k x) ((measurable_pi_apply x).comp (continuous_meanDefect H).measurable) (by positivity) (p := 9) (by norm_num) (fun k => abs_meanDefect_le H k x) t

/-- A nonnegative matrix acts on bounds in `L⁴`. -/
private theorem eLpNorm_mulVec_le {M : B.Mat} (hM : ∀ x y, 0 ≤ M x y) {f : Ω → B.Fld} {a : B.Fld} (ha : ∀ x, 0 ≤ a x)
    (h1 : ∀ x, eLpNorm (fun ω => f ω x) 4 P ≤ ENNReal.ofReal (a x)) (x : TorusSite B.N) : eLpNorm (fun ω => (M *ᵥ f ω) x) 4 P ≤ ENNReal.ofReal (∑ y, M x y * a y) := by
  have e : (fun ω => (M *ᵥ f ω) x) = ∑ y, M x y • fun ω => f ω y := by
    funext ω
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [e, ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (hM x y) (ha y)]
  refine (eLpNorm_sum_le (by norm_num)).trans (sum_le_sum fun y _ => ?_)
  rw [eLpNorm_const_smul, ENNReal.ofReal_mul (hM x y), Real.enorm_of_nonneg (hM x y)]
  exact mul_le_mul' le_rfl (h1 y)

/-- The constant of the difference of the processes. -/
@[expose] noncomputable def diffConst (C c : ℝ) : ℝ := C ^ 4 * wtConst c ^ 2

theorem one_le_diffConst (H : BlockBds C c B) : 1 ≤ diffConst C c := one_le_mul_of_one_le_of_one_le (one_le_pow₀ H.one_le_C) (one_le_pow₀ (one_le_wtConst H.c_pos))

/-- **The difference of the two processes in `L⁴`.** -/
theorem eLpNorm_diff (H : BlockBds C c B) (K : IsCoupling B h b 𝓕 P k₀ Z) (t : ℝ) (x : TorusSite B.N) :
    eLpNorm (fun ω => (k₀ t ω - (B.hbar h + Z t ω)) x) 4 P ≤ ENNReal.ofReal (diffConst C c * (B.ε / B.ρ) * srcUnit B * B.w h x ^ 10) := by
  have hP := K.prob
  have hB := H.contractive
  have hε := H.eps_pos
  have hd := H.d_pos
  have hs := srcUnit_pos H
  have hC := zero_le_one.trans H.one_le_C
  have hW := zero_le_one.trans (one_le_wtConst H.c_pos)
  have hw (x : TorusSite B.N) : 0 ≤ B.w h x ^ 10 := pow_nonneg (zero_le_one.trans (one_le_w H h x)) _
  set M : B.Fld := fun x => C ^ 3 * wtConst c * B.ε * srcUnit B * B.w h x ^ 10 with hMdef
  have hM0 (x : TorusSite B.N) : 0 ≤ M x := mul_nonneg (by positivity) (hw x)
  have hM (t : ℝ) (x : TorusSite B.N) : eLpNorm (fun ω => (B.D *ᵥ meanDefect B (k₀ t ω)) x) 4 P ≤ ENNReal.ofReal (M x) := by
    refine (eLpNorm_mulVec_le (Transport.D_nonneg hB) (fun x => mul_nonneg (by positivity) (hw x)) (eLpNorm_defect H K t) x).trans (ENNReal.ofReal_le_ofReal ?_)
    calc ∑ y, B.D x y * (C * B.ε / B.d * srcUnit B * C * B.w h y ^ 10) = C * B.ε / B.d * srcUnit B * C * ∑ y, B.D x y * B.w h y ^ 10 := by
          rw [mul_sum]
          exact sum_congr rfl fun y _ => by ring
      _ ≤ C * B.ε / B.d * srcUnit B * C * (B.d * (wtConst c * C) * B.w h x ^ 10) := mul_le_mul_of_nonneg_left (D_weight H h (by norm_num) x) (by positivity)
      _ = M x := by
          rw [hMdef]
          field_simp
  have hZ4 (t : ℝ) (x : TorusSite B.N) : eLpNorm (fun ω => Z t ω x) 4 P = eLpNorm (fun q : B.Fld => q x) 4 B.gauss := by
    rw [← K.map_Z H t, eLpNorm_map_measure (measurable_pi_apply x).aestronglyMeasurable (K.measurable_Z t).aemeasurable]
    rfl
  have hK (t : ℝ) (x : TorusSite B.N) : eLpNorm (fun ω => (k₀ t ω - (B.hbar h + Z t ω)) x) 4 P ≤
      ENNReal.ofReal (srcUnit B * C * B.w h x ^ 10 + (‖B.hbar h x‖ + (eLpNorm (fun q : B.Fld => q x) 4 B.gauss).toReal)) := by
    have hfin : eLpNorm (fun q : B.Fld => q x) 4 B.gauss ≠ ⊤ := by
      rw [← hZ4 0 x]
      exact (memLp_Z K 0 x).eLpNorm_ne_top
    rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (hw x)) (by positivity), ENNReal.ofReal_add (norm_nonneg _) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin, ← hZ4 t x]
    refine (eLpNorm_sub_le (f := fun ω => k₀ t ω x) (g := fun ω => B.hbar h x + Z t ω x) (by norm_num)).trans (add_le_add (eLpNorm_k H K t x) ((eLpNorm_add_le (f := fun _ => B.hbar h x) (g := fun ω => Z t ω x) (by norm_num)).trans (add_le_add ?_ le_rfl)))
    rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero P), measure_univ, ENNReal.one_rpow, mul_one, ofReal_norm]
  have h1 := eLpNorm_relax (Q := B.D * B.G 0) (fun x y => by rw [← one_sub_S]; exact one_sub_S_nonneg hB x y) H.isUnit_S H.inv_nonneg (e := fun t ω => k₀ t ω - (B.hbar h + Z t ω))
    (n := fun t ω => B.D *ᵥ meanDefect B (k₀ t ω)) (fun t => (K.measurable_k t).sub ((K.measurable_Z t).const_add _))
    (fun t => (Continuous.matrix_mulVec continuous_const (continuous_meanDefect H)).measurable.comp (K.measurable_k t)) K.path hK hM0 hM t x
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  calc ((1 - B.D * B.G 0)⁻¹ *ᵥ M) x = C ^ 3 * wtConst c * B.ε * srcUnit B * ∑ y, B.S⁻¹ x y * B.w h y ^ 10 := by
        simp only [Matrix.mulVec, dotProduct, hMdef, mul_sum, UpperBlock.S]
        exact sum_congr rfl fun y _ => by ring
    _ ≤ C ^ 3 * wtConst c * B.ε * srcUnit B * (wtConst c * C / B.ρ * B.w h x ^ 10) := mul_le_mul_of_nonneg_left (inv_weight H h (by norm_num) x) (by positivity)
    _ = _ := by rw [diffConst]; ring

/-- The constant in `quad_diff`. -/
@[expose] noncomputable def quadConst (C c : ℝ) : ℝ := 2 * (diffConst C c * (C + diffConst C c)) * (wtConst c * C * (wtConst c * C))

/-- **The polynomial `𝒬₂(·) v̄` of the two processes.** -/
theorem quad_diff (H : BlockBds C c B) (K : IsCoupling B h b 𝓕 P k₀ Z) (v : B.Fld) : ∃ β : B.Fld, (∀ x, 0 ≤ β x) ∧
    (∀ t x, eLpNorm (fun ω => quad (qcoef B v x) (k₀ t ω) - quad (qcoef B v x) (B.hbar h + Z t ω)) 2 P ≤ ENNReal.ofReal (β x)) ∧ ∑ x, β x ^ 2 ≤ (quadConst C c * (B.ε ^ 2 / B.ρ)) ^ 2 * B.normSq h v := by
  have hP := K.prob
  have hε := H.eps_pos
  have hρ := H.rho_pos
  have hs := srcUnit_pos H
  have hC := zero_le_one.trans H.one_le_C
  have hA := zero_le_one.trans (one_le_diffConst H)
  have hw (x : TorusSite B.N) : 0 ≤ B.w h x ^ 10 := pow_nonneg (zero_le_one.trans (one_le_w H h x)) _
  set A := diffConst C c with hAdef
  let δ : B.Fld := fun x => A * (B.ε / B.ρ) * srcUnit B * B.w h x ^ 10
  let L : B.Fld := fun x => (C + A) * srcUnit B * B.w h x ^ 10
  have hδ (x : TorusSite B.N) : 0 ≤ δ x := mul_nonneg (by positivity) (hw x)
  have hL (x : TorusSite B.N) : 0 ≤ L x := mul_nonneg (by positivity) (hw x)
  have hq : B.ε / B.ρ ≤ 1 := (div_le_one hρ).2 H.eps_le_rho_one
  have mk (t : ℝ) (x : TorusSite B.N) : AEStronglyMeasurable (fun ω => k₀ t ω x) P := ((measurable_pi_apply x).comp (K.measurable_k t)).aestronglyMeasurable
  have mZ (t : ℝ) (x : TorusSite B.N) : AEStronglyMeasurable (fun ω => (B.hbar h + Z t ω) x) P := ((measurable_pi_apply x).comp ((K.measurable_Z t).const_add _)).aestronglyMeasurable
  have h1 (t : ℝ) (x : TorusSite B.N) : eLpNorm (fun ω => k₀ t ω x) 4 P ≤ ENNReal.ofReal (L x) := by
    refine (eLpNorm_k H K t x).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (hw x)))
    nlinarith [mul_nonneg hA hs.le]
  have h2 (t : ℝ) (x : TorusSite B.N) : eLpNorm (fun ω => (B.hbar h + Z t ω) x) 4 P ≤ ENNReal.ofReal (L x) := by
    have e : (fun ω => (B.hbar h + Z t ω) x) = (fun ω => k₀ t ω x) - fun ω => (k₀ t ω - (B.hbar h + Z t ω)) x := by
      funext ω
      simp only [Pi.sub_apply, sub_sub_cancel]
    rw [e]
    refine (eLpNorm_sub_le (by norm_num)).trans ((add_le_add (eLpNorm_k H K t x) (eLpNorm_diff H K t x)).trans ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) (hw x)) (mul_nonneg (by positivity) (hw x))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : A * (B.ε / B.ρ) * srcUnit B * B.w h x ^ 10 ≤ A * 1 * srcUnit B * B.w h x ^ 10 := by
      have := hw x
      gcongr
    refine (add_le_add_right h3 _).trans_eq ?_
    ring
  have hC0 : 0 ≤ 2 * (A * (C + A)) * (B.ε / B.ρ) * srcUnit B ^ 2 := by positivity
  let β : B.Fld := fun x => 2 * (A * (C + A)) * (B.ε / B.ρ) * srcUnit B ^ 2 * ∑ z, ∑ z', |qcoef B v x z z'| * (B.w h z ^ 10 * B.w h z' ^ 10)
  refine ⟨β, fun x => mul_nonneg hC0 (sum_nonneg fun z _ => sum_nonneg fun z' _ => mul_nonneg (abs_nonneg _) (mul_nonneg (hw z) (hw z'))), fun t x => ?_, ?_⟩
  · refine (eLpNorm_quad_sub_le (qcoef B v x) (mk t) (mZ t) hL hδ (h1 t) (h2 t) (eLpNorm_diff H K t)).trans_eq (congrArg _ ?_)
    simp only [β, mul_sum]
    exact sum_congr rfl fun z _ => sum_congr rfl fun z' _ => by simp only [δ, L]; ring
  · calc ∑ x, β x ^ 2 = (2 * (A * (C + A)) * (B.ε / B.ρ) * srcUnit B ^ 2) ^ 2 * ∑ x, (∑ z, ∑ z', |qcoef B v x z z'| * (B.w h z ^ 10 * B.w h z' ^ 10)) ^ 2 := by
          rw [mul_sum]
          exact sum_congr rfl fun x _ => mul_pow _ _ _
      _ ≤ (2 * (A * (C + A)) * (B.ε / B.ρ) * srcUnit B ^ 2) ^ 2 * ((wtConst c * C * B.ε / srcUnit B ^ 2 * (wtConst c * C)) ^ 2 * B.normSq h v) := mul_le_mul_of_nonneg_left (sum_qcoef_sq_le H h v) (sq_nonneg _)
      _ = _ := by
          rw [quadConst, ← hAdef, ← mul_assoc, ← mul_pow]
          congr 2
          field_simp

end Phi44Eps.Proofs.GaussReduction
