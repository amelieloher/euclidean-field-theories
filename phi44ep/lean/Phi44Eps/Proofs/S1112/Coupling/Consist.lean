module

public import Phi44Eps.Proofs.S1112.Coupling.Local
public import Phi44Eps.Proofs.S1112.Coupling.StarDrift
import Phi44Eps.Proofs.S9.BackwardPath.Extension
import Phi44Eps.Proofs.S18A.ToIsing.ShortLength
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The two drifts are close

Paper `paper/phi44eps.tex`, lines 3978–3998. For a random `C²` function `f` whose amplitude has bounded moments, the drift of the lattice at `x` and the drift on `ℝ³` at `x/R` differ in `L^b` by at most
`C L (1+K)^80`, where `L` bounds the rate of convergence of the functionals `dW_u` (Proposition 10.2) and `R⁻¹ ≤ L` (`nm_latB_sub_starB_le`).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ObsCoupling

open Phi44Eps.Proofs.LatticeChain Phi44Eps.Proofs.ObsInnovation Phi44Eps.Proofs.KernelNorm

/-- The rate of convergence of `dW_u(h)[q]` on unit tests, with the constant `Ca L`. -/
@[expose] def RateAt (ε : ℝ) (g : ℝ≥0∞) (u Ca L : ℝ) : Prop :=
  ∀ h : Space → ℝ, IsC2Source h → ∀ (p : Space) (q : Space → ℝ), IsLocalTest 1 p q → |runningWDeriv ε g (criticalMass ε g) u h ![q] - fixedWDeriv ε h ![q]| ≤ Ca * L * (1 + c2Amplitude h p) ^ 80

variable {ε R : ℝ} {g : ℝ≥0∞}

private theorem runningWDeriv_smul (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-criticalMass ε g)) {u : ℝ} (hu : 0 < u) {f q : Space → ℝ} (hf : LinGrowth f) (hq : IsCc q) (a : ℝ) :
    runningWDeriv ε g (criticalMass ε g) u f ![fun z => a * q z] = a * runningWDeriv ε g (criticalMass ε g) u f ![q] := by
  have hq' : IsCc fun z => a * q z := ⟨continuous_const.mul hq.1, hq.2.mul_left⟩
  rw [runningWDeriv_eq hε hg le_rfl hu hf hq', runningWDeriv_eq hε hg le_rfl hu hf hq, ← tsum_mul_left]
  exact tsum_congr fun y => by ring

private theorem fixedWDeriv_smul (h : StarHyp ε) {f q : Space → ℝ} (hf : Continuous f) (hf' : LinGrowth f) (hq : IsCc q) (a : ℝ) : fixedWDeriv ε f ![fun z => a * q z] = a * fixedWDeriv ε f ![q] := by
  have hq' : IsCc fun z => a * q z := ⟨continuous_const.mul hq.1, hq.2.mul_left⟩
  refine tendsto_nhds_unique ((h.lim f _ hf hf' hq').congr' ?_) ((h.lim f q hf hf' hq).const_mul a)
  filter_upwards [eventually_gt_atTop 0] with u hu
  exact runningWDeriv_smul h.small' h.param hu hf' hq a

/-- The rate for the tests `q_{w,p}`. -/
theorem exists_runF_sub_starF_le : ∃ A : ℝ, 0 < A ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {R : ℝ}, StarHyp ε → LatHyp ε g (criticalMass ε g) R → ∀ {u Ca L : ℝ}, 0 < u → RateAt ε g u Ca L → ∀ {f : Space → ℝ}, IsC2Source f → ∀ w p : Space,
    |runF ε g (criticalMass ε g) u w p f - starF ε w p f| ≤ A * Real.exp (-‖w - p‖) * (Ca * L * (1 + c2Amplitude f p) ^ 80) := by
  obtain ⟨A, hA, hq⟩ := exists_qt_test
  refine ⟨A, hA, fun {ε g R} h hl {u Ca L} hu hr {f} hf w p => ?_⟩
  obtain ⟨hc, hlin⟩ := c2_lin hf
  have hM : 0 < A * Real.exp (-‖w - p‖) := by positivity
  have h1 := hr f hf p _ (hq w p).2
  rw [runningWDeriv_smul h.small' hl.param hu hlin (isCc_qt w p), fixedWDeriv_smul h hc hlin (isCc_qt w p), ← starF_eq h w p hc hlin, runningWDeriv_eq hl.small' hl.param le_rfl hu hlin (isCc_qt w p), ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hM)] at h1
  exact (inv_mul_le_iff₀ hM).1 h1

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {b : ℝ}

theorem nm_pow_le [IsProbabilityMeasure P] (hb : 1 ≤ b) {p : ℕ} (hp : 80 * b ≤ p) {Y : Ω → ℝ≥0∞} (hY : Measurable Y) : nm P b (fun ω => Y ω ^ 80) ≤ nm P p Y ^ 80 := by
  have hb0 : 0 < b := one_pos.trans_le hb
  have h1 : nm P b (fun ω => Y ω ^ 80) = nm P (80 * b) Y ^ 80 := by
    have e (ω : Ω) : (Y ω ^ 80) ^ b = Y ω ^ (80 * b) := by rw [ENNReal.rpow_mul]; norm_cast
    simp only [nm, e]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1
    push_cast
    field_simp
  rw [h1]
  exact pow_le_pow_left' (nm_le_nm (by positivity) hp hY) 80

/-- The rate, in the moments. -/
private theorem nm_runF_sub_starF_le [IsProbabilityMeasure P] {A : ℝ} (hA : 0 < A) {Ca L : ℝ} (hCa : 0 ≤ Ca) (hL : 0 ≤ L) {u : ℝ} {lam : ℝ}
    (hr : ∀ {f : Space → ℝ}, IsC2Source f → ∀ w p : Space, |runF ε g lam u w p f - starF ε w p f| ≤ A * Real.exp (-‖w - p‖) * (Ca * L * (1 + c2Amplitude f p) ^ 80))
    (hb : 1 ≤ b) {p : ℕ} (hp4 : 4 ≤ p) (hp : 80 * b ≤ p) {F : Ω → Space → ℝ} {K : ℕ → ℝ≥0∞} (hF : AmpLe P F K) (hK : K 4 ≠ ⊤) (c : Space × Space) :
    nm P b (fun ω => ‖runF ε g lam u c.1 c.2 (F ω) - starF ε c.1 c.2 (F ω)‖ₑ) ≤ ENNReal.ofReal (Real.exp (-‖c.1 - c.2‖)) * (ENNReal.ofReal (A * (Ca * L)) * (1 + K p) ^ 80) := by
  have hb0 : 0 < b := one_pos.trans_le hb
  obtain ⟨W, hW, hWp, hWj⟩ := hF c.2
  have hY : Measurable fun ω => 1 + W ω := hW.const_add 1
  have h1 : ∀ᵐ ω ∂P, ‖runF ε g lam u c.1 c.2 (F ω) - starF ε c.1 c.2 (F ω)‖ₑ ≤ ENNReal.ofReal (Real.exp (-‖c.1 - c.2‖) * (A * (Ca * L))) * (1 + W ω) ^ 80 := by
    filter_upwards [hWj, hF.ae_source hK] with ω hω hc
    have h2 := BackPath.c2Amplitude_le hω.2
    have h3 := BackPath.c2Amplitude_nonneg (F ω) c.2
    rw [Real.enorm_eq_ofReal_abs]
    refine (ENNReal.ofReal_le_ofReal (hr hc c.1 c.2)).trans ?_
    rw [show A * Real.exp (-‖c.1 - c.2‖) * (Ca * L * (1 + c2Amplitude (F ω) c.2) ^ 80) = Real.exp (-‖c.1 - c.2‖) * (A * (Ca * L)) * (1 + c2Amplitude (F ω) c.2) ^ 80 by ring, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one h3, ENNReal.ofReal_one]
    gcongr
  refine (nm_mono_ae hb0 h1).trans ?_
  rw [nm_const_mul hb0 _ (hY.pow_const 80), ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
  gcongr
  refine (nm_pow_le hb hp hY).trans (pow_le_pow_left' ?_ 80)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  refine (nm_add_le hp1 measurable_const hW).trans (add_le_add (le_of_eq (nm_const (one_pos.trans_le hp1) 1)) (hWp p hp4))

theorem measurable_midB {lam : ℝ} (h : LatHyp ε g lam R) (u : ℝ) {F : Ω → Space → ℝ} (hF : Measurable F) (z : Space) : Measurable fun ω => midB ε g lam u (F ω) z := by
  have h1 : Measurable fun q : Ω × (Space × Space) => runF ε g lam u q.2.1 q.2.2 (F q.1) := by
    have h3 := (measurable_runF h u).comp (measurable_snd.prodMk (hF.comp measurable_fst) : Measurable fun q : Ω × (Space × Space) => (q.2, F q.1))
    simp only [Function.comp_def] at h3
    exact h3
  have h2 : Measurable fun q : Ω × (Space × Space) => halfKernel q.2.1 z := by
    have h3 := (Continuous.measurable continuous_halfKernel).comp (measurable_snd.fst.prodMk measurable_const : Measurable fun q : Ω × (Space × Space) => ((q.2.1, z) : Space × Space))
    simp only [Function.comp_def] at h3
    exact h3
  have h6 : Measurable fun q : Ω × (Space × Space) => halfKernel q.2.1 z * runF ε g lam u q.2.1 q.2.2 (F q.1) := h2.mul h1
  have h5 := h6.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Space × Space)))
  exact h5.measurable.const_mul (alphaExp ε * cutMass ε 1)

theorem DM.meas {E : Type*} [MeasurableSpace E] {B : ℝ → (E → ℝ) → E → ℝ} (hB : DM Ω B) {f : Ω → E → ℝ} (hf : Measurable fun q : Ω × E => f q.1 q.2) (s : ℝ) (x : E) : Measurable fun ω => B s (f ω) x := by
  have hX : JM fun (_ : ℝ) ω => f ω := hf.comp (measurable_fst.snd.prodMk measurable_snd : Measurable fun p : (ℝ × Ω) × E => (p.1.2, p.2))
  exact (hB _ hX).pt s x

end Random

private theorem exists_halfKernel_le : ∃ A : ℝ, 0 < A ∧ ∀ c z : Space, halfKernel c z ≤ A * Real.exp (-‖z - c‖) := by
  obtain ⟨A, hA, h⟩ := exists_jet_halfKernel
  refine ⟨A, hA, fun c z => ?_⟩
  have h1 := h c z 0 (by norm_num)
  rwa [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (halfKernel_nonneg _ _)] at h1

private theorem lintegral_halfKernel_exp : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ z : Space, ∫⁻ c : Space × Space, ENNReal.ofReal (halfKernel c.1 z) * ENNReal.ofReal (Real.exp (-‖c.1 - c.2‖)) ≤ C := by
  obtain ⟨A, hA, h⟩ := exists_halfKernel_le
  refine ⟨ENNReal.ofReal A * (∫⁻ z : Space, ENNReal.ofReal (Real.exp (-‖z‖))) ^ 2, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top lintegral_exp_neg_norm), fun z => ?_⟩
  rw [← lintegral_two z, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun c => ?_
  dsimp only
  rw [← mul_assoc, ← ENNReal.ofReal_mul hA.le]
  gcongr
  exact h _ _

private theorem weight_le {a C T : ℝ≥0∞} (ha : a ≤ 2) (h : ∀ z : Space, ∫⁻ c : Space × Space, ENNReal.ofReal (halfKernel c.1 z) * ENNReal.ofReal (Real.exp (-‖c.1 - c.2‖)) ≤ C) (z : Space) (hT : T ≠ ⊤) :
    a * ∫⁻ c : Space × Space, ENNReal.ofReal (halfKernel c.1 z) * (ENNReal.ofReal (Real.exp (-‖c.1 - c.2‖)) * T) ≤ 2 * (C * T) := by
  simp only [← mul_assoc]
  rw [lintegral_mul_const' _ _ hT, ← mul_assoc]
  gcongr
  exact h z

/-- **The drifts are close.** -/
theorem nm_latB_sub_starB_le : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {R Ca L : ℝ}, StarHyp ε → LatHyp ε g (criticalMass ε g) R → 0 ≤ Ca → R⁻¹ ≤ L → (∀ u, R ≤ u → RateAt ε g u Ca L) →
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {b : ℝ}, 1 ≤ b → ∀ {p : ℕ}, 4 ≤ p → 80 * b ≤ p → ∀ {f : Ω → Space → ℝ}, (Measurable fun q : Ω × Space => f q.1 q.2) →
      ∀ {s : ℝ}, 1 ≤ s → ∀ {K : ℕ → ℝ≥0∞}, AmpLe P (fun ω y => f ω (s • y)) K → K 4 ≠ ⊤ → K p ≠ ⊤ → ∀ x : Site,
        nm P b (fun ω => ‖latB ε g (criticalMass ε g) R s (fun y => f ω (scaledSite R y)) x - starB ε s (f ω) (scaledSite R x)‖ₑ) ≤ C * (1 + ENNReal.ofReal Ca) * ENNReal.ofReal L * (1 + K p) ^ 80 := by
  obtain ⟨C₁, hC₁, h1⟩ := nm_latB_sub_midB_le
  obtain ⟨A, hA, h2⟩ := exists_runF_sub_starF_le
  obtain ⟨C₂, hC₂, h3⟩ := lintegral_halfKernel_exp
  refine ⟨C₁ + 2 * C₂ * ENNReal.ofReal A, ENNReal.add_ne_top.2 ⟨hC₁, ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hC₂) ENNReal.ofReal_ne_top⟩, ?_⟩
  intro ε g R Ca L h hl hCa hRL hr Ω _ P _ b hb p hp4 hp f hf s hs K hK hK4 hKp x
  have hb0 : 0 < b := one_pos.trans_le hb
  have hs0 : 0 < s := one_pos.trans_le hs
  have hR0 : 0 < R := one_pos.trans_le hl.one_le
  have hL0 : 0 ≤ L := (inv_nonneg.2 hR0.le).trans hRL
  have hu1 : 1 ≤ s * R := one_le_mul_of_one_le_of_one_le hs hl.one_le
  have hRu : R ≤ s * R := le_mul_of_one_le_left hR0.le hs
  have hfm : Measurable f := Measurable.of_eval fun z => hf.comp (measurable_id.prodMk measurable_const)
  have hfs : Measurable fun ω => fun y : Space => f ω (s • y) := Measurable.of_eval fun z => (measurable_pi_apply (s • z)).comp hfm
  have hgood := good_of_ampLe hs0 hK hK4
  have hval (z : Space) : nm P b (fun ω => ‖f ω z‖ₑ) ≤ K p := by
    have h4 := hK.nm_apply_le hp4 (s⁻¹ • z)
    simp only [smul_smul, mul_inv_cancel₀ hs0.ne', one_smul] at h4
    exact (nm_le_nm hb0 (by linarith) ((measurable_pi_apply z).comp hfm).enorm).trans h4
  -- the first difference
  have e1 := h1 hl hb hfm (hgood.mono fun ω hω s => (c2_lin (isC2Source_smul hω s)).2) hKp hval hs x
  -- the second difference
  have ha0 : 0 ≤ alphaExp ε * cutMass ε 1 := mul_nonneg (alphaExp_pos h.small.1).le (cutMass_one_pos h.small').le
  have ha2 : ENNReal.ofReal (alphaExp ε * cutMass ε 1) ≤ 2 := by
    have h4 := ToIsing.cutMass_le h.small' one_pos
    rw [Real.one_rpow] at h4
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left h4 (alphaExp_pos h.small.1).le).trans ?_)
    unfold alphaExp
    linarith [h.small.2]
  have hk (z : Space) : Measurable fun c : Space × Space => halfKernel c.1 z := by
    have h3 := (Continuous.measurable continuous_halfKernel).comp (measurable_fst.prodMk measurable_const : Measurable fun c : Space × Space => ((c.1, z) : Space × Space))
    simp only [Function.comp_def] at h3
    exact h3
  have hFr : Measurable fun q : (Space × Space) × Ω => runF ε g (criticalMass ε g) (s * R) q.1.1 q.1.2 fun y => f q.2 (s • y) := by
    have h3 := (measurable_runF hl (s * R)).comp (measurable_fst.prodMk (hfs.comp measurable_snd) : Measurable fun q : (Space × Space) × Ω => (q.1, fun y : Space => f q.2 (s • y)))
    simp only [Function.comp_def] at h3
    exact h3
  have hFs : Measurable fun q : (Space × Space) × Ω => starF ε q.1.1 q.1.2 fun y => f q.2 (s • y) := by
    have h3 := (measurable_starF h).comp (measurable_fst.prodMk (hfs.comp measurable_snd) : Measurable fun q : (Space × Space) × Ω => (q.1, fun y : Space => f q.2 (s • y)))
    simp only [Function.comp_def] at h3
    exact h3
  have e2 := nm_integral_mul_sub_le (P := P) (μ := (volume : Measure (Space × Space))) hb ha0 (hk (s⁻¹ • scaledSite R x)) (fun c => halfKernel_nonneg _ _) hFr hFs
    fun c => nm_runF_sub_starF_le hA hCa hL0 (fun {f} hf w p => h2 h hl (by linarith) (hr (s * R) hRu) hf w p) hb hp4 hp hK hK4 c
  have e3 := le_trans e2 (weight_le ha2 h3 (s⁻¹ • scaledSite R x) (T := ENNReal.ofReal (A * (Ca * L)) * (1 + K p) ^ 80)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hKp⟩))))
  -- the sum
  have hm1 : Measurable fun ω => latB ε g (criticalMass ε g) R s (fun y => f ω (scaledSite R y)) x := by
    refine (dm_latB Ω hl).meas ?_ s x
    refine measurable_from_prod_countable_left (f := fun q : Ω × Site => f q.1 (scaledSite R q.2)) fun y => ?_
    have h4 : Measurable fun ω => f ω (scaledSite R y) := (measurable_pi_apply _).comp hfm
    exact h4
  have hm2 : Measurable fun ω => midB ε g (criticalMass ε g) (s * R) (fun y => f ω (s • y)) (s⁻¹ • scaledSite R x) := measurable_midB hl _ hfs _
  have hm3 : Measurable fun ω => starB ε s (f ω) (scaledSite R x) := (dm_starB h).meas hf s _
  have htri (ω : Ω) : ‖latB ε g (criticalMass ε g) R s (fun y => f ω (scaledSite R y)) x - starB ε s (f ω) (scaledSite R x)‖ₑ ≤
      ‖latB ε g (criticalMass ε g) R s (fun y => f ω (scaledSite R y)) x - midB ε g (criticalMass ε g) (s * R) (fun y => f ω (s • y)) (s⁻¹ • scaledSite R x)‖ₑ +
        ‖midB ε g (criticalMass ε g) (s * R) (fun y => f ω (s • y)) (s⁻¹ • scaledSite R x) - starB ε s (f ω) (scaledSite R x)‖ₑ := by
    rw [← sub_add_sub_cancel _ (midB ε g (criticalMass ε g) (s * R) (fun y => f ω (s • y)) (s⁻¹ • scaledSite R x)) _]
    exact enorm_add_le _ _
  refine (nm_mono hb0 htri).trans ((nm_add_le hb (hm1.sub hm2).enorm (hm2.sub hm3).enorm).trans ((add_le_add e1 e3).trans ?_))
  have h5 : ENNReal.ofReal ((s * R)⁻¹ ^ 2) ≤ ENNReal.ofReal L := by
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hRL)
    have h6 : (s * R)⁻¹ ≤ R⁻¹ := inv_anti₀ hR0 hRu
    have h7 : (s * R)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu1
    have h8 : 0 ≤ (s * R)⁻¹ := by positivity
    nlinarith
  have h6 : K p ≤ (1 + K p) ^ 80 := le_add_self.trans (le_self_pow₀ le_self_add (by norm_num))
  rw [ENNReal.ofReal_mul hA.le, ENNReal.ofReal_mul hCa]
  calc C₁ * ENNReal.ofReal ((s * R)⁻¹ ^ 2) * K p + 2 * (C₂ * (ENNReal.ofReal A * (ENNReal.ofReal Ca * ENNReal.ofReal L) * (1 + K p) ^ 80))
      ≤ C₁ * ENNReal.ofReal L * (1 + K p) ^ 80 + 2 * (C₂ * (ENNReal.ofReal A * (ENNReal.ofReal Ca * ENNReal.ofReal L) * (1 + K p) ^ 80)) := by gcongr
    _ = (C₁ * 1 + 2 * C₂ * ENNReal.ofReal A * ENNReal.ofReal Ca) * ENNReal.ofReal L * (1 + K p) ^ 80 := by ring
    _ ≤ (C₁ * (1 + ENNReal.ofReal Ca) + 2 * C₂ * ENNReal.ofReal A * (1 + ENNReal.ofReal Ca)) * ENNReal.ofReal L * (1 + K p) ^ 80 := by gcongr; exacts [le_self_add, le_add_self]
    _ = _ := by ring

end Phi44Eps.Proofs.ObsCoupling
