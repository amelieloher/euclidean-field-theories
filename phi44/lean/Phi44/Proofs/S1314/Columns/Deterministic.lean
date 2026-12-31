module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S1314.Kernel
public import Phi44.Statements.S1314.DynLimit
public import Phi44.Proofs.S1314.Columns.Screened
import Phi44.Proofs.S1314.Columns.Sectors
import Phi44.Proofs.S1314.Analytic.TorusSolutions
import Phi44.Proofs.S1314.HRes.Graph

/-!
# The two-scale estimate for a deterministic datum

The case of a constant field multiplier at paper lines 5162–5170.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.Columns

variable {L : ℕ} [NeZero L]

private theorem weighted_test (mass g R : ℝ) {N : SiteField L} {GN : SiteGrad L}
    (hN : IsCorrector (torusGibbs L mass g) mass g R N GN) (h : TorusSite L → ℝ) :
    rNormSq (torusGibbs L mass g) mass g R (siteMul h N) (siteMulGrad h GN) =
      (l2InnerField (torusGibbs L mass g) (siteMul h N) (fun _ x => (h x : ℂ))).re +
      R ^ 2 * ∫ φ, ∑ x, ∑ k : Fin 4, (h (x + unitSite k) - h x) ^ 2 *
        (conj (N φ x) * N φ (x + unitSite k)).re ∂torusGibbs L mass g := by
  let μ := torusGibbs L mass g
  let hsq (x : TorusSite L) := h x ^ 2
  have hn := hN.2.2.1
  have he := hForm_bonds_re mass g hn h
  have ht := congrArg Complex.re (screened_test mass g R hN (domain_siteMul hn hsq))
  have hself : l2InnerField μ (siteMul h N) (siteMul h N) =
      l2InnerField μ (siteMul hsq N) N := by
    refine integral_congr_ae (ae_of_all _ fun φ => Finset.sum_congr rfl fun x _ => ?_)
    simp only [siteMul, hsq, map_mul, Complex.ofReal_pow, map_pow, Complex.conj_ofReal]
    ring
  have hdata : l2InnerField μ (siteMul hsq N) (fun _ _ => 1) =
      l2InnerField μ (siteMul h N) (fun _ x => (h x : ℂ)) := by
    refine integral_congr_ae (ae_of_all _ fun φ => Finset.sum_congr rfl fun x _ => ?_)
    simp only [siteMul, hsq, map_mul, Complex.ofReal_pow, map_pow, Complex.conj_ofReal]
    ring
  rw [← screened_diag mass g R (domain_siteMul hn h)]
  change _ - (hForm μ mass g (siteMul hsq N) (siteMulGrad hsq GN) N GN).re = _ at he
  rw [screened, Complex.add_re, hself]
  rw [screened, Complex.add_re, hdata] at ht
  have hre (z : ℂ) : ((R ^ 2 : ℝ) * z).re = R ^ 2 * z.re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre] at ht ⊢
  linarith only [ht, congrArg (R ^ 2 * ·) he]

private theorem deterministic_mean (mass g : ℝ) (hg : 0 < g) {N : SiteField L} {GN : SiteGrad L}
    (hN : HVecDomain (torusGibbs L mass g) N GN) (h : TorusSite L → ℝ) (a : ℝ)
    (hm : ∀ x, (∫ φ, N φ x ∂torusGibbs L mass g) = (a : ℂ)) :
    (l2InnerField (torusGibbs L mass g) (siteMul h N) (fun _ x => (h x : ℂ))).re =
      a * normSqSites h := by
  let μ := torusGibbs L mass g
  let _ : IsProbabilityMeasure μ := analytic_torusGibbs_probability L mass g hg
  have hI (x : TorusSite L) : Integrable (fun φ => conj (N φ x)) μ :=
    ((hN x).1.1.star.integrable (by norm_num))
  have he (φ : TorusField L) (x : TorusSite L) :
      conj (siteMul h N φ x) * (h x : ℂ) = ((h x : ℂ) ^ 2) * conj (N φ x) := by
    simp only [siteMul, map_mul, Complex.conj_ofReal]
    ring
  rw [l2InnerField]
  simp_rw [he]
  rw [integral_finsetSum _ (fun x _ => (hI x).const_mul _)]
  rw [normSqSites, Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_const_mul]
  have hh : ∫ φ, conj (N φ x) ∂μ = (a : ℂ) := by
    have hc : ∫ φ, conj (N φ x) ∂μ = conj (∫ φ, N φ x ∂μ) :=
      integral_conj (𝕜 := ℂ)
    rw [hc, hm x, Complex.conj_ofReal]
  rw [hh, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

private theorem deterministic_bond_le (mass g : ℝ) {N : SiteField L} {GN : SiteGrad L}
    (hN : HVecDomain (torusGibbs L mass g) N GN) (h : TorusSite L → ℝ)
    (hm : ∀ x, ∫ φ, ‖N φ x‖ ^ 2 ∂torusGibbs L mass g ≤ 1) :
    (∫ φ, ∑ x, ∑ k : Fin 4, (h (x + unitSite k) - h x) ^ 2 *
        (conj (N φ x) * N φ (x + unitSite k)).re ∂torusGibbs L mass g) ≤ gradSqSites h := by
  let μ := torusGibbs L mass g
  have hi (x y : TorusSite L) : Integrable (fun φ => (conj (N φ x) * N φ y).re) μ :=
    (HRes.hres_pair_integrable (hN x).1.1 (hN y).1.1).re
  have hj (x : TorusSite L) : Integrable (fun φ => ‖N φ x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hN x).1.1.aestronglyMeasurable).mp (hN x).1.1
  have hb (x y : TorusSite L) : ∫ φ, (conj (N φ x) * N φ y).re ∂μ ≤ 1 := by
    have hc := integral_mono (hi x y) (((hj x).add (hj y)).div_const 2) (fun φ => by
      have hh := Complex.re_le_norm (conj (N φ x) * N φ y)
      rw [norm_mul, Complex.norm_conj] at hh
      change _ ≤ (‖N φ x‖ ^ 2 + ‖N φ y‖ ^ 2) / 2
      nlinarith only [hh, sq_nonneg (‖N φ x‖ - ‖N φ y‖)])
    simp only [Pi.add_apply, integral_div, integral_add (hj x) (hj y)] at hc
    linarith only [hc, hm x, hm y]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun k _ =>
    (hi x (x + unitSite k)).const_mul ((h (x + unitSite k) - h x) ^ 2))]
  simp_rw [integral_finsetSum _ (fun k _ => (hi _ (_ + unitSite k)).const_mul _),
    integral_const_mul]
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun k _ =>
    mul_le_of_le_one_right (sq_nonneg _) (hb x (x + unitSite k))

private theorem deterministic_expand (mass g R : ℝ) {N u : SiteField L} {GN Gu : SiteGrad L}
    (h : TorusSite L → ℝ) (hN : IsCorrector (torusGibbs L mass g) mass g R N GN)
    (hu : IsHResolvent (torusGibbs L mass g) mass g R (fun _ x => (h x : ℂ)) u Gu) :
    rNormSq (torusGibbs L mass g) mass g R (siteMul h N - u) (siteMulGrad h GN - Gu) =
      R ^ 2 * (∫ φ, ∑ x, ∑ k : Fin 4, (h (x + unitSite k) - h x) ^ 2 *
        (conj (N φ x) * N φ (x + unitSite k)).re ∂torusGibbs L mass g) -
      (l2InnerField (torusGibbs L mass g) (siteMul h N) (fun _ x => (h x : ℂ))).re +
      (l2InnerField (torusGibbs L mass g) u (fun _ x => (h x : ℂ))).re := by
  let μ := torusGibbs L mass g
  let p := siteMul h N
  let Gp := siteMulGrad h GN
  have hp := domain_siteMul hN.2.2.1 h
  have hu' := hu.2.2.1
  have hre (v w : SiteField L) (Gv Gw : SiteGrad L) :
      (screened (μ := μ) mass g R v Gv w Gw).re = (screened (μ := μ) mass g R w Gw v Gv).re := by
    rw [screened_symm mass g R v w Gv Gw, Complex.conj_re]
  have hcross := screened_test mass g R hu hp
  have htest := screened_test mass g R hu hu'
  have hpp := screened_diag mass g R hp
  have hweight := weighted_test mass g R hN h
  rw [← screened_diag mass g R (domain_sub hp hu'),
    screened_sub_right mass g R (domain_sub hp hu') hp hu', Complex.sub_re,
    hre (p - u) p (Gp - Gu) Gp, hre (p - u) u (Gp - Gu) Gu,
    screened_sub_right mass g R hp hp hu', screened_sub_right mass g R hu' hp hu',
    Complex.sub_re, Complex.sub_re, hre u p Gu Gp, hcross, htest, hpp, hweight]
  ring

/-- Lemma 14.2(ii) with the multiplier equal to one. -/
public theorem corrector_deterministic (h2 : HResolventExistsUnique.Stmt)
    (h3 : CorrectorResponseBridge.Stmt) (h4 : TorusSectorResponseBridge.Stmt)
    (h5 : KernelTorus.Stmt) (h6 : TorusLangevinExists.Stmt)
    (mass g R : ℝ) (hg : 0 < g) (hR : 0 < R)
    {N u : SiteField L} {GN Gu : SiteGrad L} (h : TorusSite L → ℝ)
    (hN : IsCorrector (torusGibbs L mass g) mass g R N GN)
    (hu : IsHResolvent (torusGibbs L mass g) mass g R (fun _ x => (h x : ℂ)) u Gu) :
    HVecDomain (torusGibbs L mass g) (siteMul h N - u) (siteMulGrad h GN - Gu) ∧
    rNormSq (torusGibbs L mass g) mass g R (siteMul h N - u) (siteMulGrad h GN - Gu) ≤
      R ^ 2 * gradSqSites h := by
  refine ⟨domain_sub (domain_siteMul hN.2.2.1 h) hu.2.2.1, ?_⟩
  obtain ⟨A, hpos, hmin, hresp⟩ := corrector_response_numbers h5 h6 L mass g R hg hR
  obtain ⟨Z, G, hZ⟩ := hresp 0
  obtain ⟨hA, hm⟩ := h3 L mass g hg R hR (A 0) Z G hZ N GN hN
  have hi : (R ^ 2 * A 0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA
  have hbound := deterministic_bond_le mass g hN.2.2.1 h fun x => (hm x).2.2.trans hi
  have hmean := deterministic_mean mass g hg hN.2.2.1 h _ fun x => (hm x).2.1
  have hs := corrector_sector_bound h2 h4 mass g R hg hR A hpos hmin hresp h u Gu hu
  rw [deterministic_expand mass g R h hN hu, hmean]
  have hb := mul_le_mul_of_nonneg_left hbound (sq_nonneg R)
  linarith only [hb, hs]

end Phi44.Proofs.Columns
