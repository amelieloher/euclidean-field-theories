module

public import Phi44Eps.Proofs.S1112.Coupling.Amp
public import Phi44Eps.Proofs.S1112.Coupling.Picard
public import Phi44Eps.Proofs.S1112.Coupling.StarTest
import Phi44Eps.Proofs.S9.BackwardPath.ParamIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Smoothing by the drift

Paper `paper/phi44eps.tex`, lines 3991–3998. The integral `J(y) = ∫ ϱ(ℓ,s) ∫∫ k^w(ℓy/s) G(s,w,p) dw dp ds` is almost surely a `C²` function of `y`, with moments of the amplitude that are bounded by those of `G`, if
`‖G(s,w,p)‖_b ≤ M_b e^{-|w-p|}`: the derivatives fall on the kernel `k^w`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ObsCoupling

open Phi44Eps.Proofs.KernelNorm

/-- The variables `(s,(w,p))`. -/
abbrev Par : Type := ℝ × (Space × Space)

/-- The integral `J(y)`. -/
@[expose] noncomputable def smoothInt (β l : ℝ) (G : Par → ℝ) (y : Space) : ℝ := ∫ t : Par, wt β l t.1 * halfKernel t.2.1 ((l / t.1) • y) * G t

/-- The random field `G` has moments at most `M_p e^{-|w-p|}`. -/
@[expose] def KerLe {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (G : Par × Ω → ℝ) (M : ℕ → ℝ≥0∞) : Prop :=
  ∀ p : ℕ, 4 ≤ p → ∀ s, 1 ≤ s → ∀ c : Space × Space, nm P p (fun ω => ‖G ((s, c), ω)‖ₑ) ≤ M p * ENNReal.ofReal (Real.exp (-‖c.1 - c.2‖))

/-- The majorant of the derivatives near the point `x`. -/
private noncomputable def major (A β l : ℝ) (x : Space) (t : Par) : ℝ := A * Real.exp 1 * (wt β l t.1 * Real.exp (-‖(l / t.1) • x - t.2.1‖))

private theorem measurable_major (A β l : ℝ) (x : Space) : Measurable (major A β l x) := by
  have h1 : Measurable fun t : Par => wt β l t.1 := (measurable_wt β).comp (measurable_const.prodMk measurable_fst)
  have h2 : Measurable fun t : Par => l / t.1 := measurable_const.div measurable_fst
  have h3 : Measurable fun t : Par => Real.exp (-‖(l / t.1) • x - t.2.1‖) := Real.measurable_exp.comp ((h2.smul_const x).sub measurable_snd.fst).norm.neg
  exact (h1.mul h3).const_mul _

private theorem major_nonneg {A β l : ℝ} (hA : 0 ≤ A) (hl : 0 < l) (x : Space) (t : Par) : 0 ≤ major A β l x t :=
  mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) (mul_nonneg (wt_nonneg hl _) (Real.exp_pos _).le)

theorem lintegral_two (x : Space) :
    ∫⁻ c : Space × Space, ENNReal.ofReal (Real.exp (-‖x - c.1‖)) * ENNReal.ofReal (Real.exp (-‖c.1 - c.2‖)) = (∫⁻ z : Space, ENNReal.ofReal (Real.exp (-‖z‖))) ^ 2 := by
  have h1 : Measurable fun z : Space => ENNReal.ofReal (Real.exp (-‖z‖)) := by fun_prop
  have h2 : Measurable fun c : Space × Space => ENNReal.ofReal (Real.exp (-‖x - c.1‖)) * ENNReal.ofReal (Real.exp (-‖c.1 - c.2‖)) := by fun_prop
  rw [Measure.volume_eq_prod, lintegral_prod _ h2.aemeasurable]
  have h3 (w : Space) : ∫⁻ p : Space, ENNReal.ofReal (Real.exp (-‖x - w‖)) * ENNReal.ofReal (Real.exp (-‖w - p‖)) =
      ENNReal.ofReal (Real.exp (-‖x - w‖)) * ∫⁻ z : Space, ENNReal.ofReal (Real.exp (-‖z‖)) := by
    rw [lintegral_const_mul _ (by fun_prop), lintegral_sub_left_eq_self (fun z : Space => ENNReal.ofReal (Real.exp (-‖z‖))) w]
  simp only [h3]
  rw [lintegral_mul_const _ (by fun_prop), lintegral_sub_left_eq_self (fun z : Space => ENNReal.ofReal (Real.exp (-‖z‖))) x, sq]

/-- The derivatives of the integrand. -/
private theorem jet_integrand {A : ℝ} (hA : 0 < A) (hh : ∀ (c z : Space) (k : ℕ), k ≤ 2 → ‖iteratedFDeriv ℝ k (halfKernel c) z‖ ≤ A * Real.exp (-‖z - c‖)) {β l : ℝ} (hl : 0 < l) (x y : Space)
    (hxy : ‖y - x‖ < 1) (t : Par) (a : ℝ) {k : ℕ} (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun y => wt β l t.1 * halfKernel t.2.1 ((l / t.1) • y) * a) y‖ ≤ major A β l x t * |a| := by
  have h0 := wt_nonneg (β := β) hl t.1
  have e : (fun y => wt β l t.1 * halfKernel t.2.1 ((l / t.1) • y) * a) = (wt β l t.1 * a) • fun y => halfKernel t.2.1 ((l / t.1) • y) := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hC := contDiff_halfKernel t.2.1
  have hCv : ContDiff ℝ 2 fun y => halfKernel t.2.1 ((l / t.1) • y) := hC.comp (contDiff_id.const_smul _)
  rw [e, iteratedFDeriv_const_smul_apply (hCv.of_le (by exact_mod_cast hk)).contDiffAt, iteratedFDeriv_comp_const_smul _ (hC.of_le (by exact_mod_cast hk)), norm_smul, norm_smul, norm_mul, norm_pow, Real.norm_of_nonneg h0,
    Real.norm_eq_abs a]
  by_cases ht : l < t.1
  · have ht0 := hl.trans ht
    have hv0 : 0 ≤ l / t.1 := by positivity
    have hv1 : l / t.1 ≤ 1 := (div_le_one ht0).2 ht.le
    have h2 : ‖l / t.1‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) (by rwa [Real.norm_of_nonneg hv0])
    have h3 : Real.exp (-‖(l / t.1) • y - t.2.1‖) ≤ Real.exp 1 * Real.exp (-‖(l / t.1) • x - t.2.1‖) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h4 : ‖(l / t.1) • x - (l / t.1) • y‖ ≤ 1 := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hv0, norm_sub_rev]
        exact (mul_le_mul hv1 hxy.le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      linarith [norm_sub_le_norm_sub_add_norm_sub ((l / t.1) • x) ((l / t.1) • y) t.2.1]
    calc wt β l t.1 * |a| * (‖l / t.1‖ ^ k * ‖iteratedFDeriv ℝ k (halfKernel t.2.1) ((l / t.1) • y)‖)
        ≤ wt β l t.1 * |a| * (1 * (A * (Real.exp 1 * Real.exp (-‖(l / t.1) • x - t.2.1‖)))) := by
          gcongr
          exact (hh _ _ k hk).trans (mul_le_mul_of_nonneg_left h3 hA.le)
      _ = _ := by rw [major]; ring
  · have h1 : wt β l t.1 = 0 := by simp [wt, ht]
    simp [h1, major]

/-- The mass of `e^{-|z|}`. -/
private noncomputable def expMass : ℝ≥0∞ := ∫⁻ z : Space, ENNReal.ofReal (Real.exp (-‖z‖))

/-- The random majorant of the jets near `x`. -/
private noncomputable def maj {Ω : Type*} (A β l : ℝ) (G : Par × Ω → ℝ) (x : Space) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ t : Par, ENNReal.ofReal (major A β l x t) * ‖G (t, ω)‖ₑ

private theorem measurable_wtp (β l : ℝ) : Measurable fun t : Par => wt β l t.1 := (measurable_wt β).comp (measurable_const.prodMk measurable_fst)

private theorem measurable_majf {Ω : Type*} [MeasurableSpace Ω] (A β l : ℝ) {G : Par × Ω → ℝ} (hG : Measurable G) (x : Space) :
    Measurable fun q : Par × Ω => ENNReal.ofReal (major A β l x q.1) * ‖G q‖ₑ :=
  ((measurable_major A β l x).comp measurable_fst).ennreal_ofReal.mul hG.enorm

private theorem lintegral_triple {β l : ℝ} (hβ : 1 ≤ β) (hl : 0 < l) (x : Space) :
    ∫⁻ t : Par, ENNReal.ofReal (wt β l t.1) * (ENNReal.ofReal (Real.exp (-‖(l / t.1) • x - t.2.1‖)) * ENNReal.ofReal (Real.exp (-‖t.2.1 - t.2.2‖))) ≤ expMass ^ 2 := by
  have hm2 : Measurable fun t : Par => ENNReal.ofReal (Real.exp (-‖(l / t.1) • x - t.2.1‖)) :=
    (Real.measurable_exp.comp (((measurable_const.div measurable_fst).smul_const x).sub measurable_snd.fst).norm.neg).ennreal_ofReal
  have hm3 : Measurable fun t : Par => ENNReal.ofReal (Real.exp (-‖t.2.1 - t.2.2‖)) := by fun_prop
  have hm4 : Measurable fun t : Par => ENNReal.ofReal (wt β l t.1) * (ENNReal.ofReal (Real.exp (-‖(l / t.1) • x - t.2.1‖)) * ENNReal.ofReal (Real.exp (-‖t.2.1 - t.2.2‖))) :=
    (measurable_wtp β l).ennreal_ofReal.mul (hm2.mul hm3)
  rw [Measure.volume_eq_prod ℝ (Space × Space), lintegral_prod _ hm4.aemeasurable]
  have h3 (s : ℝ) : ∫⁻ c : Space × Space, ENNReal.ofReal (wt β l s) * (ENNReal.ofReal (Real.exp (-‖(l / s) • x - c.1‖)) * ENNReal.ofReal (Real.exp (-‖c.1 - c.2‖))) = ENNReal.ofReal (wt β l s) * expMass ^ 2 := by
    rw [lintegral_const_mul _ (by fun_prop), lintegral_two, expMass]
  have hm5 : Measurable fun s => ENNReal.ofReal (wt β l s) := ((measurable_wt β).comp measurable_prodMk_left).ennreal_ofReal
  simp only [h3]
  rw [lintegral_mul_const _ hm5, lintegral_wt (one_pos.trans_le hβ) hl]
  refine mul_le_of_le_one_left' ?_
  rw [ENNReal.ofReal_le_one, one_div]
  exact inv_le_one_of_one_le₀ hβ

private theorem nm_maj_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {A β l : ℝ} (hA : 0 < A) (hβ : 1 ≤ β) (hl : 1 ≤ l) {G : Par × Ω → ℝ} {M : ℕ → ℝ≥0∞} (hG : Measurable G)
    (hM : KerLe P G M) (x : Space) {p : ℕ} (hp : 4 ≤ p) : nm P p (maj A β l G x) ≤ ENNReal.ofReal (A * Real.exp 1) * expMass ^ 2 * M p := by
  have hl0 : 0 < l := one_pos.trans_le hl
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have h1 (t : Par) : nm P p (fun ω => ENNReal.ofReal (major A β l x t) * ‖G (t, ω)‖ₑ) ≤
      ENNReal.ofReal (A * Real.exp 1) * M p * (ENNReal.ofReal (wt β l t.1) * (ENNReal.ofReal (Real.exp (-‖(l / t.1) • x - t.2.1‖)) * ENNReal.ofReal (Real.exp (-‖t.2.1 - t.2.2‖)))) := by
    have hGt : Measurable fun ω => ‖G (t, ω)‖ₑ := (hG.comp measurable_prodMk_left).enorm
    rw [nm_const_mul (one_pos.trans_le hp1) _ hGt]
    by_cases ht : l < t.1
    · have h2 := hM p hp t.1 (hl.trans ht.le) t.2
      refine (mul_le_mul_right h2 _).trans_eq ?_
      rw [major, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (wt_nonneg hl0 _)]
      ring
    · have h2 : wt β l t.1 = 0 := by simp [wt, ht]
      simp [major, h2]
  have h0 := nm_lintegral_le (P := P) (μ := (volume : Measure Par)) hp1 (measurable_majf A β l hG x)
  have hm2 : Measurable fun t : Par => ENNReal.ofReal (Real.exp (-‖(l / t.1) • x - t.2.1‖)) :=
    (Real.measurable_exp.comp (((measurable_const.div measurable_fst).smul_const x).sub measurable_snd.fst).norm.neg).ennreal_ofReal
  have hm3 : Measurable fun t : Par => ENNReal.ofReal (Real.exp (-‖t.2.1 - t.2.2‖)) := by fun_prop
  have hm4 : Measurable fun t : Par => ENNReal.ofReal (wt β l t.1) * (ENNReal.ofReal (Real.exp (-‖(l / t.1) • x - t.2.1‖)) * ENNReal.ofReal (Real.exp (-‖t.2.1 - t.2.2‖))) :=
    (measurable_wtp β l).ennreal_ofReal.mul (hm2.mul hm3)
  calc nm P p (maj A β l G x) ≤ ∫⁻ t : Par, nm P p (fun ω => ENNReal.ofReal (major A β l x t) * ‖G (t, ω)‖ₑ) := h0
    _ ≤ _ := lintegral_mono h1
    _ = _ := lintegral_const_mul _ hm4
    _ ≤ ENNReal.ofReal (A * Real.exp 1) * M p * expMass ^ 2 := by gcongr; exact lintegral_triple hβ hl0 x
    _ = _ := by ring

private theorem measurable_integrand (β l : ℝ) {g : Par → ℝ} (hg : Measurable g) (y : Space) : Measurable fun t : Par => wt β l t.1 * halfKernel t.2.1 ((l / t.1) • y) * g t := by
  have h1 : Measurable fun t : Par => (l / t.1) • y := (measurable_const.div measurable_fst).smul_const y
  have h2 : Measurable fun t : Par => ((t.2.1, (l / t.1) • y) : Space × Space) := Measurable.prodMk measurable_snd.fst h1
  have h3 := (Continuous.measurable continuous_halfKernel).comp h2
  simp only [Function.comp_def] at h3
  have h4 := (measurable_wtp β l).mul h3
  exact h4.mul hg

/-- The integral for one function `g` with integrable majorants. -/
private theorem smoothInt_det {A : ℝ} (hA : 0 < A) (hh : ∀ (c z : Space) (k : ℕ), k ≤ 2 → ‖iteratedFDeriv ℝ k (halfKernel c) z‖ ≤ A * Real.exp (-‖z - c‖)) {β l : ℝ} (hl : 0 < l) {g : Par → ℝ} (hg : Measurable g)
    (hi : ∀ n : Site, Integrable fun t : Par => major A β l (siteToSpace n) t * |g t|) :
    (ContDiff ℝ 2 (smoothInt β l g) ∧ ∀ (n : Site) (z : Space), ‖z - siteToSpace n‖ < 1 → ∀ k ≤ 2,
      ENNReal.ofReal ‖iteratedFDeriv ℝ k (smoothInt β l g) z‖ ≤ ∫⁻ t : Par, ENNReal.ofReal (major A β l (siteToSpace n) t) * ‖g t‖ₑ) ∧
    ∀ y, (Integrable fun t : Par => wt β l t.1 * halfKernel t.2.1 ((l / t.1) • y) * g t) ∧ smoothInt β l g y = ∫ s, wt β l s * ∫ c : Space × Space, halfKernel c.1 ((l / s) • y) * g (s, c) := by
  have hcd (t : Par) : ContDiff ℝ (2 : ℕ) fun y => wt β l t.1 * halfKernel t.2.1 ((l / t.1) • y) * g t := by
    have h1 : ContDiff ℝ (2 : ℕ) fun y : Space => halfKernel t.2.1 ((l / t.1) • y) := (contDiff_halfKernel t.2.1).comp (contDiff_id.const_smul _)
    exact (contDiff_const.mul h1).mul contDiff_const
  have h := BackPath.contDiff_integral (ν := (volume : Measure Par)) 2 (f := fun t y => wt β l t.1 * halfKernel t.2.1 ((l / t.1) • y) * g t) (.of_forall hcd)
    (fun y => (measurable_integrand β l hg y).aestronglyMeasurable) fun ξ => by
      obtain ⟨n, hn⟩ := exists_site_near ξ
      refine ⟨1 - ‖ξ - siteToSpace n‖, by linarith, _, hi n, .of_forall fun t ξ' hξ' k hk => jet_integrand hA hh hl _ _ ?_ t _ hk⟩
      rw [Metric.mem_ball, dist_eq_norm] at hξ'
      linarith [norm_sub_le_norm_sub_add_norm_sub ξ' ξ (siteToSpace n)]
  refine ⟨⟨by exact_mod_cast h.1, fun n z hz k hk => (h.2 k hk z).trans (lintegral_mono fun t => ?_)⟩, fun y => ?_⟩
  · refine (ENNReal.ofReal_le_ofReal (jet_integrand hA hh hl (siteToSpace n) z hz t _ hk)).trans_eq ?_
    rw [ENNReal.ofReal_mul (major_nonneg hA.le hl _ _), Real.enorm_eq_ofReal_abs]
  · obtain ⟨n, hn⟩ := exists_site_near y
    have h1 : Integrable fun t : Par => wt β l t.1 * halfKernel t.2.1 ((l / t.1) • y) * g t := by
      refine (hi n).mono' (measurable_integrand β l hg y).aestronglyMeasurable (.of_forall fun t => ?_)
      have h2 := jet_integrand hA hh hl (β := β) (siteToSpace n) y hn t (g t) (k := 0) (by norm_num)
      rwa [norm_iteratedFDeriv_zero] at h2
    refine ⟨h1, ?_⟩
    rw [smoothInt, Measure.volume_eq_prod ℝ (Space × Space), integral_prod _ (by rwa [← Measure.volume_eq_prod])]
    refine integral_congr_ae (.of_forall fun s => ?_)
    dsimp only
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun c => by ring)

/-- **Smoothing.** -/
theorem ampLe_smoothInt : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {β l : ℝ}, 1 ≤ β → 1 ≤ l → ∀ {G : Par × Ω → ℝ} {M : ℕ → ℝ≥0∞}, Measurable G →
    (∀ p, 4 ≤ p → M p ≠ ⊤) → KerLe P G M →
      AmpLe P (fun ω => smoothInt β l fun t => G (t, ω)) (fun p => C * M p) ∧
        ∀ᵐ ω ∂P, ∀ y, (Integrable fun t : Par => wt β l t.1 * halfKernel t.2.1 ((l / t.1) • y) * G (t, ω)) ∧ smoothInt β l (fun t => G (t, ω)) y = ∫ s, wt β l s * ∫ c : Space × Space, halfKernel c.1 ((l / s) • y) * G ((s, c), ω) := by
  obtain ⟨A, hA, hh⟩ := exists_jet_halfKernel
  obtain ⟨C, hC, hCb⟩ := ampLe_of_balls
  have hC₁t : ENNReal.ofReal (A * Real.exp 1) * expMass ^ 2 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top lintegral_exp_neg_norm)
  refine ⟨C * (ENNReal.ofReal (A * Real.exp 1) * expMass ^ 2), ENNReal.mul_ne_top hC hC₁t, fun {Ω} _ {P} _ {β l} hβ hl {G M} hG hMt hM => ?_⟩
  have hl0 : 0 < l := one_pos.trans_le hl
  have hV (n : Site) : Measurable (maj A β l G (siteToSpace n)) := (measurable_majf A β l hG _).lintegral_prod_left'
  have hfin : ∀ᵐ ω ∂P, ∀ n : Site, maj A β l G (siteToSpace n) ω < ⊤ := ae_all_iff.2 fun n =>
    ae_lt_top_of_nm (b := (4 : ℕ)) (by norm_num) (hV n) ((nm_maj_le hA hβ hl hG hM _ le_rfl).trans_lt (ENNReal.mul_lt_top hC₁t.lt_top (hMt 4 le_rfl).lt_top)).ne
  have hgm (ω : Ω) : Measurable fun t : Par => G (t, ω) := hG.comp measurable_prodMk_right
  have hmain := hfin.mono fun ω hω => smoothInt_det hA hh (β := β) hl0 (hgm ω) fun n => by
    refine ⟨((measurable_major A β l _).mul (continuous_abs.measurable.comp (hgm ω))).aestronglyMeasurable, ?_⟩
    refine lt_of_eq_of_lt (lintegral_congr fun t => ?_) (hω n)
    rw [enorm_mul, Real.enorm_of_nonneg (major_nonneg hA.le hl0 _ _), Real.enorm_eq_ofReal_abs, abs_abs, ← Real.enorm_eq_ofReal_abs]
  refine ⟨(hCb (fun n => maj A β l G (siteToSpace n)) hV (fun n p hp => nm_maj_le hA hβ hl hG hM _ hp) (hmain.mono fun ω h => h.1)).mono fun p _ => ?_, hmain.mono fun ω h => h.2⟩
  exact le_of_eq (mul_assoc _ _ _).symm

end Phi44Eps.Proofs.ObsCoupling
