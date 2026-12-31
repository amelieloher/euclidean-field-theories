module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S12.Integration
import Phi44.Proofs.S1314.Columns.Energy
import Phi44.Proofs.S1314.Columns.Weight
import Phi44.Proofs.S1314.HRes.Graph

/-!
# Off-diagonal decay of the screened resolvent

The proof of Lemma 14.2(i), paper lines 5156–5160.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.Columns

variable {L : ℕ} [NeZero L]
variable {μ : Measure (TorusField L)}

private def sumSq (u : SiteField L) (φ : TorusField L) : ℝ := ∑ x, ‖u φ x‖ ^ 2

private theorem sumSq_integrable {u : SiteField L}
    (hu : ∀ x, MemLp (fun φ => u φ x) 2 μ) : Integrable (sumSq u) μ :=
  integrable_finsetSum _ fun x _ =>
    (memLp_two_iff_integrable_sq_norm (hu x).aestronglyMeasurable).mp (hu x)

private theorem sumSq_integral {u : SiteField L}
    (hu : ∀ x, MemLp (fun φ => u φ x) 2 μ) :
    ∫ φ, sumSq u φ ∂μ = (sqNormField μ u).toReal := by
  have hn : ∀ᵐ φ ∂μ, 0 ≤ sumSq u φ := ae_of_all _ fun φ =>
    Finset.sum_nonneg fun x _ => sq_nonneg ‖u φ x‖
  rw [integral_eq_lintegral_of_nonneg_ae hn (sumSq_integrable hu).aestronglyMeasurable]
  congr 1
  apply lintegral_congr
  intro φ
  change ENNReal.ofReal (sumSq u φ) = ∑ x, ‖u φ x‖ₑ ^ 2
  rw [sumSq, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun x _ => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem sqNormField_ne_top {u : SiteField L}
    (hu : ∀ x, MemLp (fun φ => u φ x) 2 μ) : sqNormField μ u ≠ ⊤ := by
  have he : sqNormField μ u = ∫⁻ φ, ENNReal.ofReal (sumSq u φ) ∂μ := by
    apply lintegral_congr
    intro φ
    rw [sumSq, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    exact Finset.sum_congr rfl fun x _ => by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [he]
  have h := (sumSq_integrable hu).hasFiniteIntegral
  have he' (φ : TorusField L) : ENNReal.ofReal (sumSq u φ) = ‖sumSq u φ‖ₑ := by
    rw [← ofReal_norm, Real.norm_of_nonneg]
    exact Finset.sum_nonneg fun x _ => sq_nonneg ‖u φ x‖
  simpa only [he'] using h.ne

private theorem young_re (z w : ℂ) :
    (conj z * w).re ≤ (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
  have h := Complex.re_le_norm (conj z * w)
  rw [norm_mul, Complex.norm_conj] at h
  nlinarith only [h, sq_nonneg (‖z‖ - ‖w‖)]

private theorem field_young {v u : SiteField L} (hv : ∀ x, MemLp (fun φ => v φ x) 2 μ)
    (hu : ∀ x, MemLp (fun φ => u φ x) 2 μ) :
    (l2InnerField μ v u).re ≤ ((sqNormField μ v).toReal + (sqNormField μ u).toReal) / 2 := by
  have hi := integrable_finsetSum (Finset.univ : Finset (TorusSite L)) fun x _ => HRes.hres_pair_integrable (hv x) (hu x)
  have he : (l2InnerField μ v u).re =
      ∫ φ, (∑ x, conj (v φ x) * u φ x).re ∂μ := (integral_re (𝕜 := ℂ) hi).symm
  rw [he, ← sumSq_integral hv, ← sumSq_integral hu,
    ← integral_add (sumSq_integrable hv) (sumSq_integrable hu), ← integral_div]
  refine integral_mono hi.re ((sumSq_integrable hv).add (sumSq_integrable hu) |>.div_const _) ?_
  intro φ
  change (∑ x, conj (v φ x) * u φ x).re ≤ (sumSq v φ + sumSq u φ) / 2
  rw [Complex.re_sum, sumSq, sumSq, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_le_sum fun x _ => young_re (v φ x) (u φ x)

private theorem siteMul_test_self (w : TorusSite L → ℝ) (u : SiteField L) :
    l2InnerField μ (siteMul (fun x => w x ^ 2) u) u =
      l2InnerField μ (siteMul w u) (siteMul w u) := by
  apply integral_congr_ae (ae_of_all _ fun φ => ?_)
  apply Finset.sum_congr rfl
  intro x _
  change conj (((w x ^ 2 : ℝ) : ℂ) * u φ x) * u φ x =
    conj ((w x : ℂ) * u φ x) * ((w x : ℂ) * u φ x)
  simp only [map_mul, Complex.ofReal_pow, map_pow, Complex.conj_ofReal]
  ring

private theorem siteMul_test_datum {V : Finset (TorusSite L)} (w : TorusSite L → ℝ)
    (hw : ∀ x ∈ V, w x = 1) (u f : SiteField L) (hf : ∀ φ x, x ∉ V → f φ x = 0) :
    l2InnerField μ (siteMul (fun x => w x ^ 2) u) f = l2InnerField μ (siteMul w u) f := by
  apply integral_congr_ae (ae_of_all _ fun φ => ?_)
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ V
  · change conj (((w x ^ 2 : ℝ) : ℂ) * u φ x) * f φ x =
      conj ((w x : ℂ) * u φ x) * f φ x
    rw [hw x hx, one_pow]
  · simp [hf φ x hx]

private theorem bond_cost {u : SiteField L} (hu : ∀ x, MemLp (fun φ => u φ x) 2 μ)
    (w : TorusSite L → ℝ) (b : ℝ)
    (hw : ∀ x, 0 < w x)
    (hb : ∀ x (k : Fin 4), (w (x + unitSite k) - w x) ^ 2 ≤ b * (w x * w (x + unitSite k))) :
    (∫ φ, ∑ x, ∑ k : Fin 4, (w (x + unitSite k) - w x) ^ 2 *
      (conj (u φ x) * u φ (x + unitSite k)).re ∂μ) ≤
      (4 * b) * (sqNormField μ (siteMul w u)).toReal := by
  let v := siteMul w u
  have hv (x : TorusSite L) : MemLp (fun φ => v φ x) 2 μ := (hu x).const_mul _
  have hb₀ : 0 ≤ b :=
    nonneg_of_mul_nonneg_left ((sq_nonneg _).trans (hb 0 0)) (mul_pos (hw _) (hw _))
  rw [← sumSq_integral hv, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun k _ => ?_)
    ((sumSq_integrable hv).const_mul _) ?_
  · have hi := (HRes.hres_pair_integrable (hu x) (hu (x + unitSite k))).re
    exact hi.const_mul _
  · intro φ
    have hh (x : TorusSite L) (k : Fin 4) :
        (w (x + unitSite k) - w x) ^ 2 * (conj (u φ x) * u φ (x + unitSite k)).re ≤
          b * ((‖v φ x‖ ^ 2 + ‖v φ (x + unitSite k)‖ ^ 2) / 2) := by
      let y := x + unitSite k
      have h := Complex.re_le_norm (conj (u φ x) * u φ y)
      rw [norm_mul, Complex.norm_conj] at h
      calc
        _ ≤ (w y - w x) ^ 2 * (‖u φ x‖ * ‖u φ y‖) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ ≤ (b * (w x * w y)) * (‖u φ x‖ * ‖u φ y‖) :=
          mul_le_mul_of_nonneg_right (hb x k) (by positivity)
        _ = b * (‖v φ x‖ * ‖v φ y‖) := by
          change _ = b * (‖(w x : ℂ) * u φ x‖ * ‖(w y : ℂ) * u φ y‖)
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (hw x), abs_of_pos (hw y)]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by
          nlinarith only [sq_nonneg (‖v φ x‖ - ‖v φ y‖)]) hb₀
    refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun k _ => hh x k).trans_eq ?_
    have hshift (k : Fin 4) : ∑ x, ‖v φ (x + unitSite k)‖ ^ 2 = ∑ x, ‖v φ x‖ ^ 2 :=
      Equiv.sum_comp (Equiv.addRight (unitSite k)) fun x => ‖v φ x‖ ^ 2
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, hshift,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sumSq]
    ring

private theorem weighted_norm (h : OneFormIdentity.Stmt) (mass g R : ℝ) (hg : 0 < g) (hR : 1 ≤ R)
    {V : Finset (TorusSite L)} {f u : SiteField L} {G : SiteGrad L}
    (hf : ∀ φ x, x ∉ V → f φ x = 0)
    (hr : IsHResolvent (torusGibbs L mass g) mass g R f u G)
    (w : TorusSite L → ℝ) (hw : ∀ x, 0 < w x) (hV : ∀ x ∈ V, w x = 1)
    (hb : ∀ x (k : Fin 4), (w (x + unitSite k) - w x) ^ 2 ≤
      (1 / (7 * R)) ^ 2 * (w x * w (x + unitSite k))) :
    (sqNormField (torusGibbs L mass g) (siteMul w u)).toReal ≤
      4 * (sqNormField (torusGibbs L mass g) f).toReal := by
  let ν := torusGibbs L mass g
  let X := (sqNormField ν (siteMul w u)).toReal
  let Y := (sqNormField ν f).toReal
  have hX : 0 ≤ X := ENNReal.toReal_nonneg
  have hY : 0 ≤ Y := ENNReal.toReal_nonneg
  have hdom := domain_siteMul hr.2.2.1 w
  have ht := congrArg Complex.re (hr.2.2.2 _ _ (domain_siteMul hr.2.2.1 (fun x => w x ^ 2)))
  rw [siteMul_test_self, siteMul_test_datum w hV u f hf] at ht
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, field_self_re (fun x => (hdom x).1.1)] at ht
  have hp := hForm_nonneg h mass g hg hdom
  have he := hForm_bonds_re mass g hr.2.2.1 w
  have hc := bond_cost (fun x => (hr.2.2.1 x).1.1) w _ hw hb
  have hs := field_young (fun x => (hdom x).1.1) hr.2.1
  have hR₀ : R ≠ 0 := by linarith
  have hi : 0 ≤ (R ^ 2)⁻¹ := by positivity
  have hfR : (R ^ 2) * (R ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hR₀)
  have hor : (1 / (7 * R)) ^ 2 = (R ^ 2)⁻¹ / 49 := by field_simp; norm_num
  rw [hor] at hc
  change _ ≤ (4 * ((R ^ 2)⁻¹ / 49)) * X at hc
  change _ ≤ (X + Y) / 2 at hs
  have hle : (R ^ 2)⁻¹ * X ≤ (R ^ 2)⁻¹ * ((X + Y) / 2) +
      (4 * ((R ^ 2)⁻¹ / 49)) * X := by
    have hs' := mul_le_mul_of_nonneg_left hs hi
    linarith only [ht, he, hc, hp, hs']
  have ht' := mul_le_mul_of_nonneg_left hle (sq_nonneg R)
  have hm : X ≤ (X + Y) / 2 + 4 / 49 * X := by
    calc
      X = R ^ 2 * ((R ^ 2)⁻¹ * X) := by rw [← mul_assoc, hfR, one_mul]
      _ ≤ _ := ht'
      _ = (R ^ 2 * (R ^ 2)⁻¹) * ((X + Y) / 2 + 4 / 49 * X) := by ring
      _ = _ := by rw [hfR, one_mul]
  linarith only [hm, hY]

private theorem lintegral_restrict_weight {u : SiteField L}
    (U : Finset (TorusSite L))
    (d : ℝ) (w : TorusSite L → ℝ) (hw : ∀ x, 0 < w x)
    (hU : ∀ x ∈ U, Real.exp d ≤ w x) :
    ∫⁻ φ, ∑ x ∈ U, ‖u φ x‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal (Real.exp (-d) ^ 2) * sqNormField μ (siteMul w u) := by
  let c := ENNReal.ofReal (Real.exp (-d) ^ 2)
  have hpt (φ : TorusField L) (x : TorusSite L) (hx : x ∈ U) :
      ‖u φ x‖ₑ ^ 2 ≤ c * ‖siteMul w u φ x‖ₑ ^ 2 := by
    have he : 1 ≤ Real.exp (-d) * w x := by
      calc
        1 = Real.exp (-d) * Real.exp d := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hU x hx) (Real.exp_nonneg _)
    have hp : ‖u φ x‖ ^ 2 ≤ (Real.exp (-d) * w x) ^ 2 * ‖u φ x‖ ^ 2 := by
      exact le_mul_of_one_le_left (sq_nonneg _)
        (by simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) he 2)
    simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), c]
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    change _ ≤ Real.exp (-d) ^ 2 * ‖(w x : ℂ) * u φ x‖ ^ 2
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw x),
      mul_pow, mul_assoc] using hp
  have hpt' (φ : TorusField L) :
      ∑ x ∈ U, ‖u φ x‖ₑ ^ 2 ≤ c * ∑ x, ‖siteMul w u φ x‖ₑ ^ 2 := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun x hx => hpt φ x hx).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => bot_le)
  exact (lintegral_mono hpt').trans_eq (lintegral_const_mul' c _ ENNReal.ofReal_ne_top)

/-- The spatially restricted resolvent bound of Lemma 14.2(i). -/
public theorem corrector_offDiagonal (h : OneFormIdentity.Stmt) (mass g R : ℝ)
    (hg : 0 < g) (hR : 1 ≤ R) (U V : Finset (TorusSite L))
    (f u : TorusField L → TorusSite L → ℂ)
    (G : TorusSite L → TorusField L → TorusSite L → ℂ)
    (hf : ∀ φ x, x ∉ V → f φ x = 0)
    (hr : IsHResolvent (torusGibbs L mass g) mass g R f u G) :
    ∫⁻ φ, ∑ x ∈ U, ‖u φ x‖ₑ ^ 2 ∂torusGibbs L mass g ≤
      ENNReal.ofReal ((2 * Real.exp (-(siteSetDist U V / (8 * R)))) ^ 2) *
        sqNormField (torusGibbs L mass g) f := by
  let μ := torusGibbs L mass g
  let d := siteSetDist U V / (8 * R)
  obtain ⟨w, hw, hV, hU, hb⟩ := exists_site_weight U V R hR
  have hm := weighted_norm h mass g R hg hR hf hr w hw hV hb
  have hdom := domain_siteMul hr.2.2.1 w
  have hz : sqNormField μ (siteMul w u) ≤ 4 * sqNormField μ f := by
    have h₁ := sqNormField_ne_top (fun x => (hdom x).1.1)
    have h₂ := sqNormField_ne_top hr.2.1
    apply (ENNReal.toReal_le_toReal h₁ (ENNReal.mul_ne_top (by norm_num) h₂)).mp
    rw [ENNReal.toReal_mul]
    exact hm
  let c := ENNReal.ofReal (Real.exp (-d) ^ 2)
  calc
    _ ≤ c * sqNormField μ (siteMul w u) :=
      lintegral_restrict_weight U d w hw hU
    _ ≤ c * (4 * sqNormField μ f) := by gcongr
    _ = _ := by
      rw [← mul_assoc]
      congr 1
      change ENNReal.ofReal (Real.exp (-d) ^ 2) * 4 = _
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      ring

end Phi44.Proofs.Columns
