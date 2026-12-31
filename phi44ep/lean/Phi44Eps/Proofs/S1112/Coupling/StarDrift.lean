module

public import Phi44Eps.Proofs.S1112.Coupling.Smooth
public import Phi44Eps.Proofs.S1112.Coupling.StarFun
import Phi44Eps.Proofs.S9.BackwardPath.Extension
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# The drift of the equation on `ℝ³`

Paper `paper/phi44eps.tex`, lines 3978–3998. In the units of the length `u = sR`, and with the position `z = x/R` that does not depend on `s`, the drift is
`B_s(f)(z) = α d_1 ∫∫ k^w(z/s) dW_*(f(s·))[q_{w,p}] dw dp`. It is Lipschitz in the moments with the constant `11α/10` (`drift_star`), and one step of the iteration gives fields of class `C²` whose amplitudes have moments
bounded by those of the noise and of the values of the field (`ampLe_step`).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ObsCoupling

open Phi44Eps.Proofs.KernelNorm

/-- The drift on `ℝ³`. -/
@[expose] noncomputable def starB (ε s : ℝ) (f : Space → ℝ) (z : Space) : ℝ :=
  alphaExp ε * cutMass ε 1 * ∫ c : Space × Space, halfKernel c.1 (s⁻¹ • z) * starF ε c.1 c.2 fun x => f (s • x)

theorem isC2Source_smul {f : Space → ℝ} (hf : IsC2Source f) (s : ℝ) : IsC2Source fun x => f (s • x) := by
  have hc : ContDiff ℝ 2 fun x => f (s • x) := hf.1.comp (contDiff_id.const_smul s)
  refine BackPath.isC2Source_of_jet hc (b := 0) (Q := ENNReal.ofReal ((1 + |s|) ^ 2 * (9 * c2Amplitude f 0) * (1 + |s|))) ENNReal.ofReal_ne_top fun k hk z => ?_
  have hA := BackPath.c2Amplitude_nonneg f 0
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [iteratedFDeriv_comp_const_smul _ (hf.1.of_le (by exact_mod_cast hk)), norm_smul, norm_pow, Real.norm_eq_abs]
  have h1 := BackPath.jet_le_c2Amplitude hf 0 hk (s • z)
  rw [sub_zero, norm_smul, Real.norm_eq_abs] at h1
  have h2 : |s| ^ k ≤ (1 + |s|) ^ 2 := (pow_le_pow_left₀ (abs_nonneg s) (by linarith) k).trans (pow_le_pow_right₀ (by linarith [abs_nonneg s]) hk)
  have h3 : 1 + |s| * ‖z‖ ≤ (1 + |s|) * (1 + ‖z - 0‖) := by rw [sub_zero]; nlinarith [abs_nonneg s, norm_nonneg z]
  calc _ ≤ (1 + |s|) ^ 2 * (9 * (c2Amplitude f 0 * ((1 + |s|) * (1 + ‖z - 0‖)))) := by gcongr; exact h1.trans (by gcongr)
    _ = _ := by ring

theorem c2_lin {f : Space → ℝ} (hf : IsC2Source f) : Continuous f ∧ LinGrowth f := by
  refine ⟨hf.1.continuous, 9 * c2Amplitude f 0, fun z => ?_⟩
  have h1 := BackPath.jet_le_c2Amplitude hf 0 (k := 0) (by norm_num) z
  rw [norm_iteratedFDeriv_zero, sub_zero, Real.norm_eq_abs] at h1
  linarith

theorem isC2Source_zero : IsC2Source (0 : Space → ℝ) :=
  BackPath.isC2Source_of_jet contDiff_const (b := 0) (Q := 0) ENNReal.zero_ne_top fun k _ z => by
    have h : iteratedFDeriv ℝ k (0 : Space → ℝ) z = 0 := by simp
    simp [h]

theorem exists_qmass_le : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ w p : Space, qmass w p ≤ A * ENNReal.ofReal (Real.exp (-‖w - p‖)) := by
  obtain ⟨A, hA, h⟩ := exists_qt_test
  refine ⟨ENNReal.ofReal A * volume (Metric.closedBall (0 : Space) 1), ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne, fun w p => ?_⟩
  have h1 (y : Space) : ENNReal.ofReal (qt w p y) ≤ (Metric.closedBall p 1).indicator (fun _ => ENNReal.ofReal (A * Real.exp (-‖w - p‖))) y := by
    by_cases hy : y ∈ Metric.closedBall p 1
    · rw [indicator_of_mem hy]
      exact ENNReal.ofReal_le_ofReal ((h w p).1 y)
    · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
      rw [qt_eq_zero hy, ENNReal.ofReal_zero]
      exact zero_le
  refine (lintegral_mono h1).trans_eq ?_
  rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet, ENNReal.ofReal_mul hA.le, Measure.addHaar_closedBall_center volume p 1]
  ring

variable {ε : ℝ}

section Measurable

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_scaleField {X : ℝ → Ω → Space → ℝ} (hX : JM X) : Measurable fun p : ℝ × Ω => fun x : Space => X p.1 p.2 (p.1 • x) :=
  Measurable.of_eval fun x => by
    have h1 : Measurable fun p : ℝ × Ω => ((p.1, p.2), p.1 • x) := (measurable_fst.prodMk measurable_snd).prodMk (measurable_fst.smul_const x)
    have h2 := Measurable.comp hX h1
    simp only [Function.comp_def] at h2
    exact h2

/-- The field `G(s,w,p) = dW_*(X_s(s·))[q_{w,p}]`. -/
theorem measurable_starG (h : StarHyp ε) {X : ℝ → Ω → Space → ℝ} (hX : JM X) : Measurable fun q : (ℝ × (Space × Space)) × Ω => starF ε q.1.2.1 q.1.2.2 fun x => X q.1.1 q.2 (q.1.1 • x) := by
  have h1 := (measurable_scaleField hX).comp (measurable_fst.fst.prodMk measurable_snd : Measurable fun q : (ℝ × (Space × Space)) × Ω => (q.1.1, q.2))
  simp only [Function.comp_def] at h1
  have h2 : Measurable fun q : (ℝ × (Space × Space)) × Ω => q.1.2 := measurable_fst.snd
  have h3 := (measurable_starF h).comp (h2.prodMk h1)
  simp only [Function.comp_def] at h3
  exact h3

theorem dm_starB (h : StarHyp ε) : DM Ω (starB ε) := fun X hX => by
  have h1 : Measurable fun q : ((ℝ × Ω) × Space) × (Space × Space) => ((q.1.1.1, q.2), q.1.1.2) := (measurable_fst.fst.fst.prodMk measurable_snd).prodMk measurable_fst.fst.snd
  have h2 := (measurable_starG h hX).comp h1
  simp only [Function.comp_def] at h2
  have h3 : Measurable fun q : ((ℝ × Ω) × Space) × (Space × Space) => ((q.2.1, q.1.1.1⁻¹ • q.1.2) : Space × Space) := measurable_snd.fst.prodMk (measurable_fst.fst.fst.inv.smul measurable_fst.snd)
  have h4 := (Continuous.measurable continuous_halfKernel).comp h3
  simp only [Function.comp_def] at h4
  have h6 : Measurable fun q : ((ℝ × Ω) × Space) × (Space × Space) => halfKernel q.2.1 (q.1.1.1⁻¹ • q.1.2) * starF ε q.2.1 q.2.2 fun x => X q.1.1.1 q.1.1.2 (q.1.1.1 • x) := h4.mul h2
  have h5 := h6.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Space × Space)))
  exact h5.measurable.const_mul (alphaExp ε * cutMass ε 1)

end Measurable

theorem ofReal_kap (h : StarHyp ε) : ENNReal.ofReal (alphaExp ε * cutMass ε 1) * ENNReal.ofReal (starC ε) = ENNReal.ofReal (kap ε) := by
  have h1 := cutMass_one_pos h.small'
  have h2 := alphaExp_pos h.small.1
  rw [← ENNReal.ofReal_mul (by positivity), starC, kap]
  congr 1
  field_simp

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]

/-- Differences of weighted integrals in the moments. -/
theorem nm_integral_mul_sub_le {T : Type*} [MeasurableSpace T] {μ : Measure T} [SFinite μ] {b : ℝ} (hb : 1 ≤ b) {c : ℝ} (hc : 0 ≤ c) {a : T → ℝ} (ha : Measurable a) (ha0 : ∀ t, 0 ≤ a t) {F F' : T × Ω → ℝ} (hF : Measurable F)
    (hF' : Measurable F') {D : T → ℝ≥0∞} (h : ∀ t, nm P b (fun ω => ‖F (t, ω) - F' (t, ω)‖ₑ) ≤ D t) :
    nm P b (fun ω => ‖c * (∫ t, a t * F (t, ω) ∂μ) - c * ∫ t, a t * F' (t, ω) ∂μ‖ₑ) ≤ ENNReal.ofReal c * ∫⁻ t, ENNReal.ofReal (a t) * D t ∂μ := by
  have hb0 : 0 < b := one_pos.trans_le hb
  have hD : Measurable fun q : T × Ω => ‖F q - F' q‖ₑ := (hF.sub hF').enorm
  have hDk : Measurable fun q : T × Ω => ENNReal.ofReal (a q.1) * ‖F q - F' q‖ₑ := (ha.comp measurable_fst).ennreal_ofReal.mul hD
  have hm {F : T × Ω → ℝ} (hF : Measurable F) (ω : Ω) : Measurable fun t => a t * F (t, ω) := ha.mul (hF.comp measurable_prodMk_right)
  have h1 (ω : Ω) : ‖c * (∫ t, a t * F (t, ω) ∂μ) - c * ∫ t, a t * F' (t, ω) ∂μ‖ₑ ≤ ENNReal.ofReal c * ∫⁻ t, ENNReal.ofReal (a t) * ‖F (t, ω) - F' (t, ω)‖ₑ ∂μ := by
    rw [← mul_sub, enorm_mul, Real.enorm_of_nonneg hc]
    refine mul_le_mul_right ((enorm_integral_sub_le ((hm hF ω).sub (hm hF' ω)).aestronglyMeasurable).trans_eq (lintegral_congr fun t => ?_)) _
    rw [← mul_sub, enorm_mul, Real.enorm_of_nonneg (ha0 t)]
  refine (nm_mono hb0 h1).trans ?_
  rw [nm_const_mul hb0 _ hDk.lintegral_prod_left']
  refine mul_le_mul_right ((nm_lintegral_le hb hDk).trans (lintegral_mono fun t => ?_)) _
  have hDt : Measurable fun ω => ‖F (t, ω) - F' (t, ω)‖ₑ := hD.comp measurable_prodMk_left
  dsimp only
  rw [nm_const_mul hb0 _ hDt]
  exact mul_le_mul_right (h t) _

private theorem measurable_starF_field (h : StarHyp ε) {F : Ω → Space → ℝ} (hF : Measurable F) : Measurable fun q : (Space × Space) × Ω => starF ε q.1.1 q.1.2 (F q.2) := by
  have h3 := (measurable_starF h).comp (measurable_fst.prodMk (hF.comp measurable_snd) : Measurable fun q : (Space × Space) × Ω => (q.1, F q.2))
  simp only [Function.comp_def] at h3
  exact h3

private theorem measurable_halfKernel_fst (z : Space) : Measurable fun c : Space × Space => halfKernel c.1 z := by
  have h3 := (Continuous.measurable continuous_halfKernel).comp (measurable_fst.prodMk measurable_const : Measurable fun c : Space × Space => ((c.1, z) : Space × Space))
  simp only [Function.comp_def] at h3
  exact h3

private theorem lintegral_starC (ε : ℝ) (z : Space) {δ : ℝ≥0∞} (hδ : δ ≠ ⊤) :
    ∫⁻ c : Space × Space, ENNReal.ofReal (halfKernel c.1 z) * (ENNReal.ofReal (starC ε) * qmass c.1 c.2 * δ) = ENNReal.ofReal (starC ε) * δ := by
  have e (c : Space × Space) : ENNReal.ofReal (halfKernel c.1 z) * (ENNReal.ofReal (starC ε) * qmass c.1 c.2 * δ) = (ENNReal.ofReal (starC ε) * δ) * (ENNReal.ofReal (halfKernel c.1 z) * ∫⁻ y, ENNReal.ofReal (qt c.1 c.2 y)) := by
    rw [qmass]; ring
  simp only [e]
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hδ), lintegral_halfKernel_mass, mul_one]

/-- **The drift on `ℝ³` is Lipschitz in the moments** (e.scal.contract). -/
theorem drift_star (h : StarHyp ε) : Drift P {f | IsC2Source f} (kap ε) (starB ε) := by
  have ha0 : 0 ≤ alphaExp ε * cutMass ε 1 := mul_nonneg (alphaExp_pos h.small.1).le (cutMass_one_pos h.small').le
  refine ⟨dm_starB h, isC2Source_zero, fun s x _ => ?_, fun s hs b hb f f' hf hf' hm hm' δ hd z => ?_⟩
  · have e (c : Space × Space) : starF ε c.1 c.2 (fun x => (0 : Space → ℝ) (s • x)) = 0 := starF_zero h c.1 c.2
    simp only [starB, e, mul_zero, integral_zero]
  by_cases hδ : δ = ⊤
  · have h1 : 0 < kap ε := by unfold kap; linarith [alphaExp_pos h.small.1]
    rw [hδ, ENNReal.mul_top (ENNReal.ofReal_pos.2 h1).ne']
    exact le_top
  have hF : Measurable fun ω => fun x : Space => f ω (s • x) := Measurable.of_eval fun x => (measurable_pi_apply (s • x)).comp hf
  have hF' : Measurable fun ω => fun x : Space => f' ω (s • x) := Measurable.of_eval fun x => (measurable_pi_apply (s • x)).comp hf'
  have h2 := nm_integral_mul_sub_le (P := P) (μ := (volume : Measure (Space × Space))) hb ha0 (measurable_halfKernel_fst (s⁻¹ • z)) (fun c => halfKernel_nonneg _ _) (measurable_starF_field h hF) (measurable_starF_field h hF')
    fun c => nm_starF_sub_le h hb c.1 c.2 hF hF' (hm.mono fun ω hω => c2_lin (isC2Source_smul hω s)) (hm'.mono fun ω hω => c2_lin (isC2Source_smul hω s)) hδ fun x => hd (s • x)
  rw [lintegral_starC ε _ hδ, ← mul_assoc, ofReal_kap h] at h2
  exact h2

/-- **One step gives fields of class `C²`.** The constant is absolute. -/
theorem ampLe_step : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {ε : ℝ}, StarHyp ε → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {N X : ℝ → Ω → Space → ℝ} {K A : ℕ → ℝ≥0∞}, JM X → Good P {f | IsC2Source f} X →
    (∀ p, 4 ≤ p → A p ≠ ⊤) → (∀ p : ℕ, 4 ≤ p → NmLe P p X (A p)) → ∀ l, 1 ≤ l → AmpLe P (fun ω y => N l ω (l • y)) K →
      AmpLe P (fun ω y => step (bexp ε) (starB ε) N X l ω (l • y)) fun p => K p + C * A p := by
  obtain ⟨C, hC, hCs⟩ := ampLe_smoothInt
  obtain ⟨Q, hQ, hQm⟩ := exists_qmass_le
  refine ⟨C * (2 * Q), ENNReal.mul_ne_top hC (ENNReal.mul_ne_top (by simp) hQ), fun {ε} h {Ω} _ {P} _ {N X K A} hX hg hAt hA l hl hN => ?_⟩
  have ha0 : 0 ≤ alphaExp ε * cutMass ε 1 := mul_nonneg (alphaExp_pos h.small.1).le (cutMass_one_pos h.small').le
  have hβ : 1 ≤ bexp ε := by unfold bexp alphaExp; linarith [h.small.1]
  have hG := (measurable_starG h hX).const_mul (alphaExp ε * cutMass ε 1)
  have hM : KerLe P (fun q : Par × Ω => alphaExp ε * cutMass ε 1 * starF ε q.1.2.1 q.1.2.2 fun x => X q.1.1 q.2 (q.1.1 • x)) fun p => 2 * Q * A p := by
    intro p hp s hs c
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    have hF : Measurable fun ω => fun x : Space => X s ω (s • x) := (measurable_scaleField hX).comp measurable_prodMk_left
    have h1 := nm_starF_sub_le (P := P) h hp1 c.1 c.2 hF (measurable_const : Measurable fun _ : Ω => (0 : Space → ℝ)) ((hg s hs).mono fun ω hω => c2_lin (isC2Source_smul hω s))
      (.of_forall fun _ => ⟨continuous_const, linGrowth_zero⟩) (hAt p hp) fun x => by
        have := hA p hp s hs (s • x)
        simpa using this
    simp only [starF_zero h, sub_zero] at h1
    have hm : Measurable fun ω => ‖starF ε c.1 c.2 fun x => X s ω (s • x)‖ₑ := by
      have h2 := ((measurable_starG h hX).comp (measurable_prodMk_left (x := (s, c)))).enorm
      simp only [Function.comp_def] at h2
      exact h2
    simp only [enorm_mul, Real.enorm_of_nonneg ha0] at *
    rw [nm_const_mul (one_pos.trans_le hp1) _ hm]
    have hk2 : ENNReal.ofReal (kap ε) ≤ 2 := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
      refine ENNReal.ofReal_le_ofReal ?_
      unfold kap alphaExp
      linarith [h.small.2]
    calc _ ≤ ENNReal.ofReal (alphaExp ε * cutMass ε 1) * (ENNReal.ofReal (starC ε) * qmass c.1 c.2 * A p) := mul_le_mul_right h1 _
      _ = ENNReal.ofReal (kap ε) * qmass c.1 c.2 * A p := by rw [← ofReal_kap h]; ring
      _ ≤ 2 * (Q * ENNReal.ofReal (Real.exp (-‖c.1 - c.2‖))) * A p := by gcongr; exact hQm c.1 c.2
      _ = _ := by ring
  obtain ⟨h1, h2⟩ := hCs hβ hl hG (fun p hp => ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hQ) (hAt p hp)) hM
  refine ((hN.add h1).congr ?_).mono fun p _ => le_of_eq (by ring)
  filter_upwards [h2] with ω hω
  funext y
  rw [(hω y).2, step]
  congr 1
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only
  rw [starB, ← integral_const_mul (alphaExp ε * cutMass ε 1), smul_smul, show s⁻¹ * l = l / s by rw [div_eq_inv_mul]]
  congr 1
  exact integral_congr_ae (.of_forall fun c => by ring)

omit [SFinite P] in
theorem good_of_ampLe {Y : Ω → Space → ℝ} {K : ℕ → ℝ≥0∞} {l : ℝ} (hl : 0 < l) (h : AmpLe P (fun ω y => Y ω (l • y)) K) (hK : K 4 ≠ ⊤) : ∀ᵐ ω ∂P, IsC2Source (Y ω) :=
  (h.ae_source hK).mono fun ω hω => by
    have h1 := isC2Source_smul hω l⁻¹
    simp only [smul_smul, mul_inv_cancel₀ hl.ne', one_smul] at h1
    exact h1

theorem keeps_star (h : StarHyp ε) {N : ℝ → Ω → Space → ℝ} {K : ℕ → ℝ≥0∞} (hK : ∀ p, 4 ≤ p → K p ≠ ⊤) (hN : ∀ l, 1 ≤ l → AmpLe P (fun ω y => N l ω (l • y)) K) :
    Keeps P {f | IsC2Source f} (bexp ε) (starB ε) N := by
  intro X hX hg hA l hl
  obtain ⟨C, hC, hCs⟩ := ampLe_step
  have hA' (p : ℕ) : ∃ A : ℝ≥0∞, 4 ≤ p → A ≠ ⊤ ∧ NmLe P p X A := by
    by_cases hp : 4 ≤ p
    · obtain ⟨A, h1, h2⟩ := hA p (by exact_mod_cast (by omega : 1 ≤ p))
      exact ⟨A, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose A hA' using hA'
  exact good_of_ampLe (one_pos.trans_le hl) (hCs h hX hg (fun p hp => (hA' p hp).1) (fun p hp => (hA' p hp).2) l hl (hN l hl)) (ENNReal.add_ne_top.2 ⟨hK 4 le_rfl, ENNReal.mul_ne_top hC (hA' 4 le_rfl).1⟩)

end Random

end Phi44Eps.Proofs.ObsCoupling
