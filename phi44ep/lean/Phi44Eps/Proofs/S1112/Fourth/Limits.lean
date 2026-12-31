module

public import Phi44Eps.Statements.S1112.ScalingFacts
public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Defs.S5.Moments
import Phi44Eps.Proofs.S1112.Fourth.Lattice
import Phi44Eps.Proofs.S1112.Fourth.SecondMoment
import Phi44Eps.Proofs.S1112.Limit.JointLaws
import Phi44Eps.Proofs.S5.FreeLaws.Increase
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Lebowitz.LinearForms
import Phi44Eps.Proofs.S5.Limits.Rows
import Phi44Eps.Proofs.S5.Sources.Main
import Phi44Eps.Proofs.S5.Threshold.Divergence
import Phi44Eps.Proofs.S8.BlockSpin.Main
import Phi44Eps.Proofs.S8.CouplingSize.Late
import Phi44Eps.Proofs.S9.LatticeChain.Kernels

/-!
# The cutoff in the second and the fourth cumulant of the limit

Paper `paper/phi44eps.tex`, lines 4224–4228. Let `R → ∞` at a fixed ratio `ℓ`. The cumulants of the critical field converge to those of `Φ` (Proposition 11.2), those with the cutoff `ℓR` to the derivatives of `W_*` at the
functions `qᵢ^{1/ℓ}` (e.fix.cumulants). This gives (e.scal.fourcut), and the same for the second moments, with constants that do not depend on `ε`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ScalingFour

open ScalingLimit

variable {ε a R ℓ : ℝ} {g : ℝ≥0∞} {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Cumulants and laws -/

omit [Fintype ι] [DecidableEq ι] in
theorem expBounded_coord [Fintype ι] (Q : Finset ι) : ExpBounded fun y : ι → ℝ => ∏ i ∈ Q, y i := Lebowitz.expBounded_prod Q id

theorem tendsto_cumulant {κ : Type} {μ : κ → Measure (ι → ℝ)} {l : Filter κ} {ν : Measure (ι → ℝ)} (h : ConvergesWithMoments μ l ν) :
    Tendsto (fun k => jointCumulant (μ k) fun i y => y i) l (𝓝 (jointCumulant ν fun i y => y i)) :=
  tendsto_finsetSum _ fun _ _ => (tendsto_finsetProd _ fun Q _ => (h _ (by fun_prop) (expBounded_coord Q)).2.2).const_mul _

theorem cumulant_map {μ : Measure Field} {V : Field → ι → ℝ} (hV : Measurable V) :
    jointCumulant (μ.map V) (fun i y => y i) = jointCumulant μ fun i φ => V φ i := by
  have h (Q : Finset ι) : ∫ y, ∏ i ∈ Q, y i ∂μ.map V = ∫ φ, ∏ i ∈ Q, V φ i ∂μ :=
    integral_map hV.aemeasurable (by fun_prop : Continuous fun y : ι → ℝ => ∏ i ∈ Q, y i).aestronglyMeasurable
  simp only [jointCumulant, h]

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_family (hR : 1 ≤ R) {q : ι → Space → ℝ} (hq : ∀ i, IsCc (q i)) : Measurable fun (φ : Field) i => rescaledField ε R (q i) φ :=
  Measurable.of_eval fun i => (rescaledField_continuous hR (hq i)).measurable

/-- The cumulants of the averages converge to those of `Φ`. -/
theorem tendsto_critical {q : ι → Space → ℝ} (hq : ∀ i, IsCc (q i)) (h : ConvergesWithMoments (fun R : ℝ => rescaledLaw ε g R q) atTop (scalingLaw ε q)) :
    Tendsto (fun R : ℝ => jointCumulant (criticalLaw ε g) fun i φ => rescaledField ε R (q i) φ) atTop (𝓝 (jointCumulant (scalingLaw ε q) fun i y => y i)) := by
  refine (tendsto_cumulant h).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  exact cumulant_map (measurable_family hR hq)

/-- The derivative of `W_{ℓR}` at the functions `qᵢ^{1/ℓ}` is the cumulant of the averages at the length `R`. -/
theorem runningWDeriv_dilate (hR : 0 < R) (hℓ : 0 < ℓ) (q : ι → Space → ℝ) :
    runningWDeriv ε g (criticalMass ε g) (ℓ * R) 0 (fun i => dilateTest ε ℓ⁻¹ (q i)) = jointCumulant (criticalCutLaw ε g (ℓ * R) 0) fun i φ => rescaledField ε R (q i) φ := by
  have hz : unitSource ε (ℓ * R) 0 = 0 := by ext x; simp [unitSource]
  rw [runningWDeriv, hz, logZDeriv]
  simp only [unitSource_dilate ε _ hR hℓ]
  rfl

theorem tendsto_cut {q : ι → Space → ℝ} (hℓ : 0 < ℓ)
    (h : Tendsto (fun R : ℝ => runningWDeriv ε g (criticalMass ε g) R 0 fun i => dilateTest ε ℓ⁻¹ (q i)) atTop (𝓝 (fixedWDeriv ε 0 fun i => dilateTest ε ℓ⁻¹ (q i)))) :
    Tendsto (fun R : ℝ => jointCumulant (criticalCutLaw ε g (ℓ * R) 0) fun i φ => rescaledField ε R (q i) φ) atTop (𝓝 (fixedWDeriv ε 0 fun i => dilateTest ε ℓ⁻¹ (q i))) := by
  refine (h.comp (tendsto_id.const_mul_atTop hℓ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact runningWDeriv_dilate hR hℓ q

/-! ### The laws of the critical field -/

private theorem critical_param (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) : IsFerroParam g (-criticalMass ε g) := (susceptibilityThresholdDivergence ε hε g hg).1

/-- Theorem 5.4: the signed cumulants of order four are nonnegative and increase with the cutoff. -/
theorem critical_cumulants (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) (x : Fin 4 → Site) :
    0 ≤ signedCumulant (criticalLaw ε g) x ∧ ∀ r : ℝ, 0 < r → signedCumulant (criticalCutLaw ε g r 0) x ≤ signedCumulant (criticalLaw ε g) x := by
  have hgb := critical_param hε hg
  have hJ := Limits.isInteractionKernel_cutInteraction hε (criticalMass ε g) ENNReal.zero_lt_top
  refine ⟨?_, fun r hr => ?_⟩
  · have h := (freeStateCumulantSigns g _ _ hgb hJ).2.2 (Fin 4) x (by decide) (by decide)
    change 0 ≤ signedCumulant (cutLawTop ε g (criticalMass ε g) ⊤ 0) x at h
    rwa [cutLawTop_top] at h
  · have hr' := ENNReal.ofReal_pos.2 hr
    have h := ((freeLawsIncrease g _ _ _ _ hgb (Limits.isInteractionKernel_cutInteraction hε (criticalMass ε g) hr') hJ le_rfl
      fun x => (Interaction.cutInteraction_lt hε (criticalMass ε g) hr' ENNReal.ofReal_lt_top x).le).2 2 x one_le_two).2.2
    change signedCumulant (cutLawTop ε g (criticalMass ε g) (ENNReal.ofReal r) 0) x ≤ signedCumulant (cutLawTop ε g (criticalMass ε g) ⊤ 0) x at h
    rwa [cutLawTop_top, cutLawTop_ofReal _ _ _ hr] at h

theorem mean_eq_zero {μ : Measure Field} (hflip : μ.map (fun φ => -φ) = μ) (hR : 1 ≤ R) {f : Space → ℝ} (hf : IsCc f) : ∫ φ, rescaledField ε R f φ ∂μ = 0 := by
  have hm : Measurable fun φ : Field => -φ := by fun_prop
  have hneg (φ : Field) : rescaledField ε R f (-φ) = -rescaledField ε R f φ := by simp only [rescaledField, fieldPairing, Pi.neg_apply, mul_neg, tsum_neg]
  have h := integral_map (μ := μ) hm.aemeasurable (rescaledField_continuous (ε := ε) hR hf).aestronglyMeasurable
  rw [hflip] at h
  simp only [hneg, integral_neg] at h
  linarith

theorem critical_flip (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) : (criticalLaw ε g).map (fun φ => -φ) = criticalLaw ε g :=
  spinFlip.2 g _ _ (critical_param hε hg) (by simpa [cutKernelTop] using LatticeChain.isInteractionKernel_free hε (criticalMass ε g))

theorem cut_flip (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) {r : ℝ} (hr : 0 < r) : (criticalCutLaw ε g r 0).map (fun φ => -φ) = criticalCutLaw ε g r 0 :=
  spinFlip.2 g _ _ (critical_param hε hg) (LatticeChain.isInteractionKernel_cut hε (criticalMass ε g) hr)

/-! ### The fourth cumulant -/

/-- The cutoff in the fourth cumulant of the block spin at late lengths, for `g = 1`: Lemma 8.6 and (e.thm.Alate). -/
private theorem exists_block_removal : ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ᶠ R : ℝ in atTop, ∀ r : ℝ, R ≤ r →
    blockQuartic ε R (criticalLaw ε 1) - blockQuartic ε R (criticalCutLaw ε 1 r 0) ≤ C * ε * (R / r) := by
  obtain ⟨Cw, C, H⟩ := blockCutoffRemoval.exists
  obtain ⟨δ, H⟩ := Eventually.exists H
  obtain ⟨gw, H⟩ := H.exists
  obtain ⟨Rs, ε₁, hε₁, H1⟩ := H.exists
  obtain ⟨R₀, hR₀, H2⟩ := lateRunningCoupling
  obtain ⟨C', ε₂, hC', hε₂, H2⟩ := H2 R₀ le_rfl
  refine ⟨|C| * (2 * Real.pi ^ 2 / 9 + C'), min (min ε₁ ε₂) 1, by positivity, by positivity, fun ε h0 hlt => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3⟩ : (ε < ε₁ ∧ ε < ε₂) ∧ ε < 1 := by simpa only [lt_min_iff] using hlt
  filter_upwards [eventually_ge_atTop Rs, eventually_ge_atTop (lateLengthWith 2 R₀ ε 1), eventually_gt_atTop 0] with R h1 h2 h3 r hr
  have hx : 0 ≤ R / r := div_nonneg h3.le (h3.le.trans hr)
  refine (((H1 ε h0.le e1 1 one_pos).2 R h1).2 r hr).2.trans (mul_le_mul_of_nonneg_right ?_ hx)
  have h4 := (abs_le.1 ((H2 ε h0 e2 1 one_pos).2 R h2).2).2
  have h5 := (abs_le.1 ((H2 ε h0 e2 1 one_pos).2 R h2).2).1
  have h6 : |runningCoupling ε 1 (criticalMass ε 1) R| ≤ (2 * Real.pi ^ 2 / 9 + C') * ε := by
    have h7 : ε ^ 2 ≤ ε := by nlinarith
    have h8 : C' * ε ^ 2 ≤ C' * ε := mul_le_mul_of_nonneg_left h7 hC'.le
    have h9 : 0 ≤ 2 * Real.pi ^ 2 / 9 * ε := by positivity
    rw [abs_le]
    constructor <;> linarith
  calc C * runningCoupling ε 1 (criticalMass ε 1) R ≤ |C| * |runningCoupling ε 1 (criticalMass ε 1) R| := (le_abs_self _).trans_eq (abs_mul _ _)
    _ ≤ |C| * ((2 * Real.pi ^ 2 / 9 + C') * ε) := mul_le_mul_of_nonneg_left h6 (abs_nonneg _)
    _ = _ := by ring

/-- (e.scal.fourcut), line 4226. -/
theorem exists_fourth_removal (h1 : ScalingLimitExists.Stmt) (h3 : FixedPointCumulants.Stmt) : ∃ (C : ℝ → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∀ (a : ℝ) (q : Fin 4 → Space → ℝ), 1 ≤ a → (∀ i, IsCc (q i)) → (∀ i, SupportedInCube a (q i)) → (∀ i x, |q i x| ≤ a) →
      HasJointMoments (scalingLaw ε q) (fun (i : Fin 4) (y : Fin 4 → ℝ) => y i) ∧
      ∀ ℓ : ℝ, 2 * a ≤ ℓ → |jointCumulant (scalingLaw ε q) (fun i y => y i) - fixedWDeriv ε 0 fun i => dilateTest ε ℓ⁻¹ (q i)| ≤ C a * (ε / ℓ) := by
  obtain ⟨C, ε₁, hC, hε₁, H⟩ := exists_block_removal
  obtain ⟨ε₂, hε₂, H1⟩ := h1
  obtain ⟨ε₃, hε₃, H3⟩ := h3
  refine ⟨fun a => a ^ 4 * (2 * a) ^ 10 * (C * (2 * a)), min (min ε₁ ε₂) (min ε₃ (1 / 5)), by positivity, fun ε h0 hlt a q ha hq hqa hM => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ : (ε < ε₁ ∧ ε < ε₂) ∧ ε < ε₃ ∧ ε < 1 / 5 := by simpa only [lt_min_iff] using hlt
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h0.le, e4.le⟩
  have hconv := (H1 ε h0 e2).2.1 1 one_pos 4 q hq
  refine ⟨fun Q => (hconv _ (by fun_prop) (expBounded_coord Q)).1, fun ℓ hℓ => ?_⟩
  have h2a : 0 < 2 * a := by linarith
  have hℓ0 : 0 < ℓ := h2a.trans_le hℓ
  have hlim := (tendsto_critical hq hconv).sub (tendsto_cut hℓ0 ((H3 ε h0 e3 2 one_le_two _ fun i => isCc_dilate ε (hq i) (inv_pos.2 hℓ0)).1 1 one_pos))
  refine le_of_tendsto hlim.abs ?_
  filter_upwards [(tendsto_id.const_mul_atTop h2a).eventually (H ε h0 e1), eventually_ge_atTop (1 : ℝ)] with R hR hR1
  have hR0 : 0 < R := one_pos.trans_le hR1
  have hE := critical_expMoments hε (one_pos : 0 < (1 : ℝ≥0∞))
  have hE' := cut_expMoments hε (one_pos : 0 < (1 : ℝ≥0∞)) (mul_pos hℓ0 hR0)
  refine (cumulant_sub_le hε hE hE' (fun x => (critical_cumulants hε one_pos x).2 _ (mul_pos hℓ0 hR0)) ha hR0 hqa hM).trans ?_
  have h := hR (ℓ * R) (mul_le_mul_of_nonneg_right hℓ hR0.le)
  simp only [id_eq] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  field_simp

/-! ### The second moments -/

theorem exists_second_removal (h1 : ScalingLimitExists.Stmt) (h3 : FixedPointCumulants.Stmt) (h6 : LimitCovariance.Stmt) : ∃ (C : ℝ → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∀ (a : ℝ) (f q : Space → ℝ), IsCc f → IsCc q → SupportedInCube a f → SupportedInCube a q → (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ q x) → (∀ x, |f x| ≤ a) → (∀ x, |q x| ≤ a) → ∀ ℓ : ℝ, 1 ≤ ℓ →
      fixedWDeriv ε 0 ![dilateTest ε ℓ⁻¹ f, dilateTest ε ℓ⁻¹ q] ≤ amplitude ε * rieszForm ε f q ∧
      amplitude ε * rieszForm ε f q - fixedWDeriv ε 0 ![dilateTest ε ℓ⁻¹ f, dilateTest ε ℓ⁻¹ q] ≤ C a * ℓ ^ (-((3 - alphaExp ε) / 2)) := by
  obtain ⟨C, R₀, ε₁, hε₁, H⟩ := exists_secondMoment_sub_le
  obtain ⟨ε₂, hε₂, H1⟩ := h1
  obtain ⟨ε₃, hε₃, H3⟩ := h3
  obtain ⟨_, ε₄, hε₄, H6⟩ := h6
  refine ⟨C, min (min ε₁ ε₂) (min (min ε₃ ε₄) (1 / 5)), by positivity, fun ε h0 hlt a f q hf hq hfa hqa hf0 hq0 hMf hMq ℓ hℓ => ?_⟩
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5⟩ : (ε < ε₁ ∧ ε < ε₂) ∧ (ε < ε₃ ∧ ε < ε₄) ∧ ε < 1 / 5 := by simpa only [lt_min_iff] using hlt
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h0.le, e5.le⟩
  have hℓ0 : 0 < ℓ := one_pos.trans_le hℓ
  have hF (i : Fin 2) : IsCc ((![f, q] : Fin 2 → Space → ℝ) i) := by fin_cases i <;> assumption
  have hconv := (H1 ε h0 e2).2.1 1 one_pos 2 ![f, q] hF
  have hvec : (fun i => dilateTest ε ℓ⁻¹ ((![f, q] : Fin 2 → Space → ℝ) i)) = ![dilateTest ε ℓ⁻¹ f, dilateTest ε ℓ⁻¹ q] := by
    funext i
    fin_cases i <;> rfl
  have hD : Tendsto (fun R : ℝ => runningWDeriv ε 1 (criticalMass ε 1) R 0 fun i => dilateTest ε ℓ⁻¹ ((![f, q] : Fin 2 → Space → ℝ) i)) atTop
      (𝓝 (fixedWDeriv ε 0 fun i => dilateTest ε ℓ⁻¹ ((![f, q] : Fin 2 → Space → ℝ) i))) :=
    (H3 ε h0 e3 1 le_rfl _ fun i => isCc_dilate ε (hF i) (inv_pos.2 hℓ0)).1 1 one_pos
  have hcut := tendsto_cut hℓ0 hD
  have hcrit : Tendsto (fun R : ℝ => ∫ φ, rescaledField ε R f φ * rescaledField ε R q φ ∂criticalLaw ε 1) atTop (𝓝 (amplitude ε * rieszForm ε f q)) := by
    rw [← ((H6 ε h0 e4).2.2.2.1 f q hf hq).2]
    have hb := expBounded_coord (univ : Finset (Fin 2))
    simp only [Fin.prod_univ_two] at hb
    refine (hconv _ (by fun_prop) hb).2.2.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    rw [rescaledLaw, integral_map (measurable_family hR hF).aemeasurable (by fun_prop : Continuous fun y : Fin 2 → ℝ => y 0 * y 1).aestronglyMeasurable]
    rfl
  have hcut' : Tendsto (fun R : ℝ => ∫ φ, rescaledField ε R f φ * rescaledField ε R q φ ∂criticalCutLaw ε 1 (ℓ * R) 0) atTop
      (𝓝 (fixedWDeriv ε 0 ![dilateTest ε ℓ⁻¹ f, dilateTest ε ℓ⁻¹ q])) := by
    rw [hvec] at hcut
    refine hcut.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    rw [jointCumulant_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mean_eq_zero (cut_flip hε one_pos (mul_pos hℓ0 (one_pos.trans_le hR))) hR hf, zero_mul, sub_zero]
  have hev : ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ R₀ ≤ ℓ * R := (eventually_ge_atTop 1).and ((tendsto_id.const_mul_atTop hℓ0).eventually (eventually_ge_atTop R₀))
  refine ⟨le_of_tendsto_of_tendsto hcut' hcrit (hev.mono fun R hR => ?_), le_of_tendsto (hcrit.sub hcut') (hev.mono fun R hR => ?_)⟩
  · exact (H ε h0 e1 1 one_pos a f q hfa hqa hf0 hq0 hMf hMq R ℓ hR.1 hℓ hR.2).1
  · exact (H ε h0 e1 1 one_pos a f q hfa hqa hf0 hq0 hMf hMq R ℓ hR.1 hℓ hR.2).2

end Phi44Eps.Proofs.ScalingFour
