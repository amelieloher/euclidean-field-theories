module

public import Phi44Eps.Defs.S17.Definitions
public import Phi44Eps.Proofs.S16.Noise.Kernels
import Phi44Eps.Proofs.Foundations.GaussianParts.Standard
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Laws.Tower
import Phi44Eps.Proofs.S16.Noise.Fourth
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Jensen's inequality for the test vectors

Paper `paper/phi44eps.tex`, lines 6931–6938 (e.junc.jensen). The pair `(h_s, h_ρ)` under `E_{R,h}` is described in two ways: `h_ρ` has the law `E_{s,h_s}` given `h_s`, and `h_s` has the law
`M.coarseLaw` given `h_ρ` (`lintegral_coarse`). So for `u'(h_ρ) = E_{R,h}[𝒦 u(h_s) | h_ρ]` and a weight `g(h_ρ) ≥ 0`, `E[∑ₓ g(x) u'(x)²] ≤ E[∑_y u(y)² ∑ₓ 𝒦(x,y) E_{s,h_s}[g(x)]]` (`lintegral_coarseMean_le`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.TestVector

open NoiseLayer

variable {M : ObsModel} {ρ s R : ℝ} {h : M.Fld}

/-- The coarser observation as a function of the finer one and of the noise. -/
private noncomputable def coarseMap (M : ObsModel) (s ρ R : ℝ) (h : M.Fld) (p : M.Fld × M.Fld) : M.Fld := h + (M.window s (.ofReal R) * (M.window ρ (.ofReal R))⁻¹) *ᵥ (p.1 - h) + p.2

private theorem measurable_coarseMap : Measurable (coarseMap M s ρ R h) := by unfold coarseMap; fun_prop

private theorem coarseLaw_eq (k : M.Fld) : M.coarseLaw s ρ R h k = (centredGaussian (backCov M ρ s (.ofReal R))).map fun z => coarseMap M s ρ R h (k, z) := rfl

private theorem measurable_coarseMap_right (k : M.Fld) : Measurable fun z => coarseMap M s ρ R h (k, z) := measurable_coarseMap.comp measurable_prodMk_left

theorem isProbabilityMeasure_coarseLaw (k : M.Fld) : IsProbabilityMeasure (M.coarseLaw s ρ R h k) := by
  rw [coarseLaw_eq]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_coarseMap_right k).aemeasurable).2 inferInstance

/-- A mean over the coarser observation is a measurable function of the finer one. -/
theorem measurable_integral_coarse {f : M.Fld → ℝ} (hf : Measurable f) : Measurable fun k => ∫ k', f k' ∂M.coarseLaw s ρ R h k := by
  have e (k : M.Fld) : ∫ k', f k' ∂M.coarseLaw s ρ R h k = ∫ z, f (coarseMap M s ρ R h (k, z)) ∂centredGaussian (backCov M ρ s (.ofReal R)) := by
    rw [coarseLaw_eq, integral_map (measurable_coarseMap_right k).aemeasurable hf.aestronglyMeasurable]
  simp only [e]
  exact ((hf.comp measurable_coarseMap).stronglyMeasurable.integral_prod_right' (ν := centredGaussian (backCov M ρ s (.ofReal R)))).measurable

theorem measurable_testVector (r : ℝ) {u : M.Fld → M.Fld} (hu : Measurable u) : Measurable (M.testVector r s ρ R h u) :=
  Measurable.of_eval fun x => measurable_integral_coarse (f := fun k' => (M.smooth r *ᵥ u k') x) (by
    simp only [Matrix.mulVec, dotProduct]
    fun_prop)

theorem measurable_lintegral_coarse {F : M.Fld × M.Fld → ℝ≥0∞} (hF : Measurable F) : Measurable fun k => ∫⁻ k', F (k', k) ∂M.coarseLaw s ρ R h k := by
  have e (k : M.Fld) : ∫⁻ k', F (k', k) ∂M.coarseLaw s ρ R h k = ∫⁻ z, F (coarseMap M s ρ R h (k, z), k) ∂centredGaussian (backCov M ρ s (.ofReal R)) := by
    rw [coarseLaw_eq, lintegral_map (f := fun k' => F (k', k)) (hF.comp measurable_prodMk_right) (measurable_coarseMap_right k)]
  simp only [e]
  exact (hF.comp (measurable_coarseMap.prodMk measurable_fst)).lintegral_prod_right'

/-- **The two descriptions of the pair `(h_s, h_ρ)`** (e.obs.backward, line 5994), for `0 < ρ ≤ s ≤ R` and `ρ < R`. -/
theorem lintegral_coarse (hM : M.IsAdmissible) (hρ : 0 < ρ) (hρs : ρ ≤ s) (hsR : s ≤ R) (hρR : ρ < R) {F : M.Fld × M.Fld → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ k', ∫⁻ q, F (k', q) ∂M.obsLaw ρ (.ofReal s) k' ∂M.obsLaw s (.ofReal R) h = ∫⁻ k, ∫⁻ k', F (k', k) ∂M.coarseLaw s ρ R h k ∂M.obsLaw ρ (.ofReal R) h := by
  have hs := hρ.trans_le hρs
  have hR := hρ.trans hρR
  have hb : IsChainBase (.ofReal R) h := ⟨ENNReal.ofReal_pos.2 hR, fun e => absurd e ENNReal.ofReal_ne_top⟩
  rcases hρs.eq_or_lt with rfl | hlt
  · have hW := ((backwardObservation M hM (.ofReal R) h hb).1 ρ R hρ hρR le_rfl).1
    have h1 : M.window ρ (.ofReal R) * (M.window ρ (.ofReal R))⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hW.isUnit)
    have h2 (k : M.Fld) : M.coarseLaw ρ ρ R h k = Measure.dirac k := by
      rw [ObsModel.coarseLaw, h1, sub_self, mul_zero, ObsLaws.centredGaussian_zero, Measure.map_dirac' (by fun_prop)]
      simp
    refine lintegral_congr fun k => ?_
    rw [h2, show M.obsLaw ρ (.ofReal ρ) k = Measure.dirac k from ObsLaws.obsLaw_self hM.param.1 hρ k, lintegral_dirac' (f := fun q => F (k, q)) _ (hF.comp measurable_prodMk_left),
      lintegral_dirac' (f := fun q => F (q, k)) _ (hF.comp measurable_prodMk_right)]
  · have hP := isProbabilityMeasure_obsLaw hM s (.ofReal R) h
    have hP' := isProbabilityMeasure_obsLaw hM ρ (.ofReal R) h
    have hK := isMarkovKernel_obsKernel hM ρ hs
    have h1 := Measure.lintegral_compProd (μ := M.obsLaw s (.ofReal R) h) (κ := obsKernel M ρ s) hF
    simp only [obsKernel_apply hM ρ hs] at h1
    have hΨ : Measurable fun p : M.Fld × M.Fld => (coarseMap M s ρ R h p, p.1) := measurable_coarseMap.prodMk measurable_fst
    rw [← h1, compProd_backward hM hb hρ hlt (ENNReal.ofReal_le_ofReal hsR)]
    change ∫⁻ p, F p ∂((M.obsLaw ρ (.ofReal R) h).prod (centredGaussian (backCov M ρ s (.ofReal R)))).map (fun p => (coarseMap M s ρ R h p, p.1)) = _
    rw [lintegral_map hF hΨ]
    refine (lintegral_prod _ (hF.comp hΨ).aemeasurable).trans (lintegral_congr fun k => ?_)
    rw [coarseLaw_eq, lintegral_map (f := fun k' => F (k', k)) (hF.comp measurable_prodMk_right) (measurable_coarseMap_right k)]
    rfl

/-- `u'(h_ρ) = E_{R,h}[A u(h_s) | h_ρ]` for a matrix `A` (line 6932, with the matrix of `𝒦`). -/
@[expose] noncomputable def coarseMean (M : ObsModel) (A : M.Mat) (s ρ R : ℝ) (h : M.Fld) (u : M.Fld → M.Fld) (k : M.Fld) : M.Fld := fun x => ∫ k', (A *ᵥ u k') x ∂M.coarseLaw s ρ R h k

/-- `(∫ f)² ≤ ∫ f²` for a probability measure, without a condition on `f` other than measurability. -/
private theorem ofReal_sq_integral_le {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ} (hf : Measurable f) :
    ENNReal.ofReal ((∫ x, f x ∂μ) ^ 2) ≤ ∫⁻ x, .ofReal (f x ^ 2) ∂μ := by
  have e (y : ℝ) : ENNReal.ofReal (y ^ 2) = ‖y‖ₑ ^ 2 := by rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg y), Real.enorm_eq_ofReal_abs]
  simp only [e]
  exact (pow_le_pow_left' (enorm_integral_le_lintegral_enorm f) 2).trans (sq_lintegral_le hf.enorm.aemeasurable)

private theorem sum_lintegral_le {E ι : Type*} [MeasurableSpace E] (μ : Measure E) (t : Finset ι) (f : ι → E → ℝ≥0∞) : ∑ i ∈ t, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑ i ∈ t, f i x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

/-- `(∑_y A(x,y) u(y))² ≤ ∑_y A(x,y) u(y)²` for a nonnegative matrix with row sums `1`. -/
private theorem sq_mulVec_le {X : Type*} [Fintype X] {A : Matrix X X ℝ} (hA : ∀ x y, 0 ≤ A x y) (hA1 : ∀ x, ∑ y, A x y = 1) (u : X → ℝ) (x : X) :
    (A *ᵥ u) x ^ 2 ≤ ∑ y, A x y * u y ^ 2 := by
  have h1 := (convexOn_pow 2).map_sum_le (t := Finset.univ) (w := fun y => A x y) (p := fun y => |u y|) (fun y _ => hA x y) (hA1 x) fun y _ => abs_nonneg _
  simp only [smul_eq_mul, sq_abs] at h1
  refine le_trans (sq_le_sq.2 ?_) h1
  rw [abs_of_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (hA x y) (abs_nonneg _))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun y _ => ?_)
  rw [abs_mul, abs_of_nonneg (hA x y)]

/-- **Jensen's inequality** (e.junc.jensen, line 6935). The weight `g(x)` is a function of `h_ρ`, and `G(x)` bounds its mean under `E_{s,h_s}`. -/
theorem lintegral_coarseMean_le (hM : M.IsAdmissible) (hρ : 0 < ρ) (hρs : ρ ≤ s) (hsR : s ≤ R) (hρR : ρ < R) {A : M.Mat} (hA : ∀ x y, 0 ≤ A x y) (hA1 : ∀ x, ∑ y, A x y = 1)
    {u : M.Fld → M.Fld} (hu : Measurable u) {g G : TorusSite M.N → M.Fld → ℝ≥0∞} (hg : ∀ x, AEMeasurable (g x) (M.obsLaw ρ (.ofReal R) h))
    (hG : ∀ x k, ∫⁻ q, g x q ∂M.obsLaw ρ (.ofReal s) k ≤ G x k) :
    ∫⁻ k, ∑ x, g x k * .ofReal (coarseMean M A s ρ R h u k x ^ 2) ∂M.obsLaw ρ (.ofReal R) h ≤
      ∫⁻ k, ∑ y, .ofReal (u k y ^ 2) * ∑ x, .ofReal (A x y) * G x k ∂M.obsLaw s (.ofReal R) h := by
  have hs := hρ.trans_le hρs
  have hb : IsChainBase (.ofReal R) h := ⟨ENNReal.ofReal_pos.2 (hρ.trans hρR), fun e => absurd e ENNReal.ofReal_ne_top⟩
  have hK := isMarkovKernel_obsKernel hM ρ hs
  have hu' (y : TorusSite M.N) : Measurable fun k => u k y := (measurable_pi_apply y).comp hu
  have hAu (x : TorusSite M.N) : Measurable fun k => (A *ᵥ u k) x := by
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  let S : TorusSite M.N → M.Fld → ℝ≥0∞ := fun x k => ∑ y, .ofReal (A x y) * .ofReal (u k y ^ 2)
  have hS (x : TorusSite M.N) : Measurable (S x) := Finset.measurable_sum _ fun y _ => ((hu' y).pow_const 2).ennreal_ofReal.const_mul _
  have hSle (x : TorusSite M.N) (k : M.Fld) : ENNReal.ofReal ((A *ᵥ u k) x ^ 2) ≤ S x k := by
    refine (ENNReal.ofReal_le_ofReal (sq_mulVec_le hA hA1 (u k) x)).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (hA x y) (sq_nonneg _)]
    exact Finset.sum_congr rfl fun y _ => ENNReal.ofReal_mul (hA x y)
  have hU (x : TorusSite M.N) (k : M.Fld) : ENNReal.ofReal (coarseMean M A s ρ R h u k x ^ 2) ≤ ∫⁻ k', S x k' ∂M.coarseLaw s ρ R h k := by
    have := isProbabilityMeasure_coarseLaw (s := s) (ρ := ρ) (R := R) (h := h) k
    exact (ofReal_sq_integral_le (hAu x)).trans (lintegral_mono fun k' => hSle x k')
  have hx (x : TorusSite M.N) : ∫⁻ k, g x k * ∫⁻ k', S x k' ∂M.coarseLaw s ρ R h k ∂M.obsLaw ρ (.ofReal R) h ≤ ∫⁻ k, S x k * G x k ∂M.obsLaw s (.ofReal R) h := by
    let g' := (hg x).mk
    have hg' : Measurable g' := (hg x).measurable_mk
    have e1 : g x =ᵐ[M.obsLaw ρ (.ofReal R) h] g' := (hg x).ae_eq_mk
    have hF : Measurable fun p : M.Fld × M.Fld => g' p.2 * S x p.1 := (hg'.comp measurable_snd).mul ((hS x).comp measurable_fst)
    have e2 := lintegral_coarse (h := h) hM hρ hρs hsR hρR hF
    simp only [lintegral_const_mul _ (hS x), lintegral_mul_const _ hg'] at e2
    rw [lintegral_congr_ae (e1.mono fun k hk => by rw [hk]), ← e2]
    refine lintegral_mono_ae ?_
    rw [obsLaw_eq_comp hM hb hρ hρs (ENNReal.ofReal_le_ofReal hsR)] at e1
    filter_upwards [Measure.ae_ae_of_ae_comp e1] with k hk
    rw [obsKernel_apply hM ρ hs] at hk
    rw [mul_comm, ← lintegral_congr_ae hk]
    gcongr
    exact hG x k
  calc _ ≤ ∫⁻ k, ∑ x, g x k * ∫⁻ k', S x k' ∂M.coarseLaw s ρ R h k ∂M.obsLaw ρ (.ofReal R) h := lintegral_mono fun k => Finset.sum_le_sum fun x _ => by
        gcongr
        exact hU x k
    _ = ∑ x, ∫⁻ k, g x k * ∫⁻ k', S x k' ∂M.coarseLaw s ρ R h k ∂M.obsLaw ρ (.ofReal R) h :=
        lintegral_finsetSum' _ fun x _ => (hg x).mul (measurable_lintegral_coarse (F := fun p => S x p.1) ((hS x).comp measurable_fst)).aemeasurable
    _ ≤ ∑ x, ∫⁻ k, S x k * G x k ∂M.obsLaw s (.ofReal R) h := Finset.sum_le_sum fun x _ => hx x
    _ ≤ ∫⁻ k, ∑ x, S x k * G x k ∂M.obsLaw s (.ofReal R) h := by
        exact sum_lintegral_le _ _ _
    _ = _ := lintegral_congr fun k => by
        simp only [S, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring

/-- `E[K_r^{1/2} u(h_s) | h_ρ] = B E[A u(h_s) | h_ρ]` almost surely, if `K_r^{1/2} = B A` and `u ∈ L²`. -/
theorem testVector_eq (hM : M.IsAdmissible) (hρ : 0 < ρ) (hρs : ρ ≤ s) (hsR : s ≤ R) (hρR : ρ < R) {r : ℝ} {A B : M.Mat} (hBA : M.smooth r = B * A) {u : M.Fld → M.Fld} (hu : Measurable u)
    (hfin : ∫⁻ k, .ofReal (sqNorm (u k)) ∂M.obsLaw s (.ofReal R) h ≠ ⊤) :
    ∀ᵐ k ∂M.obsLaw ρ (.ofReal R) h, M.testVector r s ρ R h u k = B *ᵥ coarseMean M A s ρ R h u k := by
  have hN : Measurable fun k => ENNReal.ofReal (sqNorm (u k)) := by
    unfold sqNorm
    fun_prop
  have e := lintegral_coarse (h := h) hM hρ hρs hsR hρR (F := fun p => .ofReal (sqNorm (u p.1))) (hN.comp measurable_fst)
  have hP (k : M.Fld) : IsProbabilityMeasure (M.obsLaw ρ (.ofReal s) k) := isProbabilityMeasure_obsLaw hM ρ _ k
  simp only [lintegral_const, measure_univ, mul_one] at e
  rw [e] at hfin
  filter_upwards [ae_lt_top (measurable_lintegral_coarse (F := fun p => .ofReal (sqNorm (u p.1))) (hN.comp measurable_fst)) hfin] with k hk
  have hQ := isProbabilityMeasure_coarseLaw (s := s) (ρ := ρ) (R := R) (h := h) k
  have hi (y : TorusSite M.N) : Integrable (fun k' => u k' y) (M.coarseLaw s ρ R h k) := by
    have hm : Measurable fun k' => u k' y := (measurable_pi_apply y).comp hu
    refine MemLp.integrable one_le_two ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩)
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)]
    exact (lintegral_mono fun k' => ENNReal.ofReal_le_ofReal (Finset.single_le_sum (f := fun y => u k' y ^ 2) (fun y _ => sq_nonneg _) (Finset.mem_univ y))).trans_lt hk
  have hiA (z : TorusSite M.N) : Integrable (fun k' => (A *ᵥ u k') z) (M.coarseLaw s ρ R h k) := integrable_finsetSum _ fun y _ => (hi y).const_mul _
  funext x
  rw [ObsModel.testVector]
  simp only [hBA, ← Matrix.mulVec_mulVec]
  change ∫ k', ∑ z, B x z * (A *ᵥ u k') z ∂M.coarseLaw s ρ R h k = ∑ z, B x z * ∫ k', (A *ᵥ u k') z ∂M.coarseLaw s ρ R h k
  rw [integral_finsetSum _ fun z _ => (hiA z).const_mul _]
  simp only [integral_const_mul]

end Phi44Eps.Proofs.TestVector
