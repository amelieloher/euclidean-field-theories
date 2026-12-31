module

public import Phi44Eps.Proofs.S17.Upper.CellDerivative
public import Phi44Eps.Statements.S17.FastPart
import Phi44Eps.Proofs.S17.Sites.Near
import Phi44Eps.Proofs.S17.Sites.FarGradient
import Phi44Eps.Proofs.S16.MeanDerivative.ByParts
import Phi44Eps.Proofs.S16.Response.Signs
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.MeanDerivative.Main
import Phi44Eps.Proofs.S16.Order.Moments
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # The short-length fast part in the cell estimate

Paper lines 7436–7440. The smoothed derivative satisfies the hypothesis
of the near-site estimate at every source, and the second and fourth
moments have precisely the lower-integral form of the site bounds.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Upper

variable {M : ObsModel}

/-- The selected representative of the fast part is measurable. -/
theorem measurable_fast (R : ℝ≥0∞) (h b : M.Fld) (κ : ℝ) : Measurable (M.fast R h κ b) := by
  change Measurable (M.centred R h b - M.slow R h κ b)
  exact (by unfold ObsModel.centred ObsModel.obs dotProduct; fun_prop : Measurable (M.centred R h b)).sub
    (Lp.stronglyMeasurable (M.slowPair R h κ b).fst).measurable

/-- The smoothed derivative is a measurable function of the observation. -/
theorem measurable_smooth_meanGrad (s : ℝ) (F : M.Fld → ℝ) :
    Measurable (fun q => M.smooth s *ᵥ M.meanGrad (.ofReal s) F q) := by
  apply Measurable.of_eval
  intro x
  simp only [Matrix.mulVec, dotProduct, ObsModel.meanGrad, spinGradient]
  exact Finset.measurable_sum _ fun z _ => (measurable_fderiv_apply_const ℝ (fun k => ∫ η, F η ∂M.etaLaw (.ofReal s) k) (Pi.single z 1)).const_mul (M.smooth s x z)

/-- The variance bound at line 6240 implies the pointwise hypothesis of
NearSites for the fast part, with the finer observation at `s₀`. -/
theorem fast_pointwise (ha : M.IsAdmissible) {R s : ℝ} (hs : M.s₀ < s) (hsR : s ≤ R)
    (h b : M.Fld) {κ : ℝ} (hκ : 0 < κ) {C : ℝ} (hC : 0 ≤ C)
    (hgrad : ∀ q (F : M.Fld × M.Fld → ℝ), MemLp F 2 (M.fieldEtaLaw (.ofReal s) q) →
      sqNorm (M.smooth s *ᵥ M.meanGradPair (.ofReal s) F q) ≤ C * s ^ M.α * Var[F; M.fieldEtaLaw (.ofReal s) q]) :
    let Y := M.fast (.ofReal R) h κ b
    ∀ q, ENNReal.ofReal (sqNorm (M.smooth s *ᵥ M.meanGrad (.ofReal s) Y q)) ≤
      ENNReal.ofReal (C * s ^ M.α) * ∫⁻ η, ENNReal.ofReal (Y η ^ 2) ∂M.obsLaw M.s₀ (.ofReal s) q := by
  dsimp only
  let Y := M.fast (.ofReal R) h κ b
  intro q
  have hY := fast_memLp ha hs hsR h q hκ b
  have hP' : IsProbabilityMeasure (M.etaLaw (.ofReal s) q) := ObsLaws.isProbabilityMeasure_obsLaw (N := M.N) (ε := M.ε) (lam := M.lam) ha.param.1 M.s₀ (.ofReal s) q
  have hp := MeanDeriv.memLp_comp_snd hY
  have hbd := hgrad q (fun p => Y p.2) hp
  rw [((meanDerivative M ha s q hs).2.1 Y hY).2.2.1] at hbd
  have e : Var[Y; M.etaLaw (.ofReal s) q] = Var[fun p => Y p.2; M.fieldEtaLaw (.ofReal s) q] :=
    variance_map hY.aemeasurable measurable_snd.aemeasurable
  rw [← e] at hbd
  have hV : Var[Y; M.etaLaw (.ofReal s) q] ≤ ∫ η, Y η ^ 2 ∂M.etaLaw (.ofReal s) q := by
    rw [variance_eq_sub hY]
    exact sub_le_self _ (sq_nonneg _)
  have hs0 := ha.s₀_pos.trans hs
  have hpos := mul_nonneg hC (Real.rpow_nonneg hs0.le M.α)
  change ENNReal.ofReal (sqNorm (M.smooth s *ᵥ M.meanGrad (.ofReal s) Y q)) ≤ ENNReal.ofReal (C * s ^ M.α) * ∫⁻ η, ENNReal.ofReal (Y η ^ 2) ∂M.etaLaw (.ofReal s) q
  rw [← ofReal_integral_eq_lintegral_ofReal hY.integrable_sq (.of_forall fun η => sq_nonneg _), ← ENNReal.ofReal_mul hpos]
  exact ENNReal.ofReal_le_ofReal (hbd.trans (mul_le_mul_of_nonneg_left hV hpos))

/-- The lower integral of the square is the ordinary second moment,
which is the quantity bounded in Proposition 17.6(iii). -/
theorem fast_square {R : ℝ} (ha : M.IsAdmissible) (hR : M.s₀ < R) (h b : M.Fld) (κ : ℝ) :
    let Y := M.fast (.ofReal R) h κ b
    (∫⁻ η, ENNReal.ofReal (Y η ^ 2) ∂M.obsLaw M.s₀ (.ofReal R) h) =
      ENNReal.ofReal (∫ η, Y η ^ 2 ∂M.etaLaw (.ofReal R) h) := by
  dsimp only
  exact (ofReal_integral_eq_lintegral_ofReal (ObsResponse.memLp_fast ha (MeanDeriv.isBase_ofReal ha hR h) κ b).integrable_sq (.of_forall fun η => sq_nonneg _)).symm

/-- The square-root fourth moment in the site estimate is bounded by the
square of twice the fourth norm of the centred linear observable (6195). -/
theorem fast_fourth {R : ℝ} (ha : M.IsAdmissible) (hR : M.s₀ < R) (h b : M.Fld) {κ : ℝ} (hκ : 0 < κ)
    {B : ℝ} (hB : 0 ≤ B) (hlin : eLpNorm (M.centred (.ofReal R) h b) 4 (M.etaLaw (.ofReal R) h) ≤ ENNReal.ofReal B) :
    let Y := M.fast (.ofReal R) h κ b
    (∫⁻ η, ENNReal.ofReal (Y η ^ 4) ∂M.obsLaw M.s₀ (.ofReal R) h) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (4 * B ^ 2) := by
  dsimp only
  let Y := M.fast (.ofReal R) h κ b
  let μ := M.etaLaw (.ofReal R) h
  have hy : eLpNorm Y 4 μ ≤ 2 * ENNReal.ofReal B :=
    ((slowPartMoments M ha _ h (MeanDeriv.isBase_ofReal ha hR h) κ hκ b 4 (by norm_num) (by norm_num)).2.1).trans (mul_le_mul' le_rfl hlin)
  have he := fourthNormSites (μ := μ) (measurable_fast (.ofReal R) h b κ).aestronglyMeasurable
  have he' : (eLpNorm Y 4 μ) ^ 2 = (∫⁻ η, ENNReal.ofReal (Y η ^ 4) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [he, ← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
    norm_num
    rfl
  change (∫⁻ η, ENNReal.ofReal (Y η ^ 4) ∂μ) ^ (1 / 2 : ℝ) ≤ _
  rw [← he']
  refine (pow_le_pow_left' hy 2).trans_eq ?_
  rw [mul_pow, ← ENNReal.ofReal_pow hB, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_mul (by positivity)]
  norm_num

/-- The contributions of a set of sites and its complement add to the
weighted square. The measurability is in the observation variable. -/
theorem weighted_sites_split {R s : ℝ} (hs : 0 ≤ s) (h : M.Fld) (x₀ : TorusSite M.N)
    (S : Set (TorusSite M.N)) {f : M.Fld → M.Fld} (hf : Measurable f) :
    M.weightedSq R h x₀ s f = M.weightedSqOn S R h x₀ s f + M.weightedSqOn Sᶜ R h x₀ s f := by
  classical
  unfold ObsModel.weightedSqOn ObsModel.weightedSq
  let w (q : M.Fld) (x : TorusSite M.N) := (1 + torusNorm (x - x₀) / R) ^ 8 * M.size s x q
  have hw (q : M.Fld) (x : TorusSite M.N) : 0 ≤ w q x := mul_nonneg (by positivity) (zero_le_one.trans (one_le_obsSize hs x q))
  let A (q : M.Fld) := ∑ x, w q x * (if x ∈ S then f q x else 0) ^ 2
  let B (q : M.Fld) := ∑ x, w q x * (if x ∈ Sᶜ then f q x else 0) ^ 2
  have e (q : M.Fld) : ∑ x, w q x * f q x ^ 2 = A q + B q := by
    dsimp [A, B]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ S <;> simp [hx]
  have hA (q : M.Fld) : 0 ≤ A q := sum_nonneg fun x _ => mul_nonneg (hw q x) (sq_nonneg _)
  have hB (q : M.Fld) : 0 ≤ B q := sum_nonneg fun x _ => mul_nonneg (hw q x) (sq_nonneg _)
  have hm : Measurable A := by
    apply Finset.measurable_fun_sum
    intro x _
    have hw' : Measurable (fun q => w q x) := (sizeMeasurableSites M s x).const_mul _
    by_cases hx : x ∈ S
    · simp only [ite_eq_left hx]
      convert hw'.mul (((measurable_pi_apply x).comp hf).pow_const 2) using 1
      funext q; simp only [Pi.mul_apply, Function.comp_apply]
    · simp only [ite_eq_right hx]
      convert hw'.mul (measurable_const (a := (0 : ℝ) ^ 2)) using 1
  change (∫⁻ q, ENNReal.ofReal (∑ x, w q x * f q x ^ 2) ∂M.obsLaw s (.ofReal R) h) = _
  simp_rw [e, ENNReal.ofReal_add (hA _) (hB _)]
  rw [lintegral_add_left hm.ennreal_ofReal]
  congr 1
  apply lintegral_congr
  intro q
  congr 1
  apply sum_congr rfl
  intro x hx
  by_cases he : x ∈ S
  all_goals simp [w, he]

end Phi44Eps.Proofs.Upper
