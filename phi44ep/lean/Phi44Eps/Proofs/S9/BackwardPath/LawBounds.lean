module

public import Phi44Eps.Statements.S9.SourceStatements
public import Phi44Eps.Proofs.S9.PathPosed.Means
import Phi44Eps.Proofs.S5.GrowingSource.Influence
import Phi44Eps.Proofs.S5.GrowingSource.Lattice
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.KernelMoments
import Phi44Eps.Proofs.S5.Sources.Test
import Phi44Eps.Proofs.S9.BackwardPath.HeatSums
import Phi44Eps.Proofs.S9.BackwardPath.Rates
import Phi44Eps.Proofs.S9.Tangent.Moment
import Phi44Eps.Proofs.S9.ZeroSource.Proof

/-!
# The means of the spins at one length

For the paper's Lemma 9.11 (`paper/phi44eps.tex`, lines 3188 and 3215–3222): at every length the means of the law with a source are dominated by the two-point function `G_t(0)` of the law without source at the same length
(`isMeanFamily_at`), and `∑_y G_t(0,y) e^{c|y|/t} ≤ (1 + η)/d_t` for a small `c`, since `y_t = d_t χ_t` is close to one (`exists_twoPoint_mass`).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.BackPath

open PathPosed

private theorem cutKernelTop_ofReal (ε : ℝ) {R : ℝ} (hR : 0 < R) : cutKernelTop ε (ENNReal.ofReal R) = cutKernel ε R := by
  simp [cutKernelTop, ENNReal.toReal_ofReal hR.le]

private theorem isInteractionKernel {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {t : ℝ} (ht : 0 < t) : IsInteractionKernel (interactionKernel ε lam (cutKernel ε t)) := by
  have h := Sources.isInteractionKernel_cut hε lam (ENNReal.ofReal_pos.2 ht)
  rwa [cutKernelTop_ofReal ε ht] at h

theorem twoPoint_nonneg {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {g : ℝ≥0∞} {lam : ℝ} (hgb : IsFerroParam g (-lam)) {t : ℝ} (ht : 0 < t) (y : Site) : 0 ≤ twoPoint (cutLaw ε g lam t 0) y :=
  Sources.pairMoment_freeState_nonneg hgb (isInteractionKernel hε lam ht) 0 y

/-- **The means at one length** are dominated by the two-point function at that length. -/
theorem isMeanFamily_at {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {g : ℝ≥0∞} {lam : ℝ} (hgb : IsFerroParam g (-lam)) {N u : ℝ} (hN : 0 < N) (hu : 0 < u) (hχ : cutSusceptibility ε g lam (N * u) < ⊤) :
    IsMeanFamily u u (fun y => ENNReal.ofReal (twoPoint (cutLaw ε g lam (N * u) 0) y)) (fun u h => fieldMean (cutLaw ε g lam (N * u) h)) fun u h => fieldCov (cutLaw ε g lam (N * u) h) := by
  have hNu : 0 < N * u := mul_pos hN hu
  have hJ := isInteractionKernel hε lam hNu
  have hI {v : ℝ} (hv : v ∈ Icc u u) : v = u := le_antisymm hv.2 hv.1
  obtain ⟨G, hG⟩ := exists_isMeanFamily hε hgb hN hu le_rfl fun v hv => by rwa [hI hv]
  have hE {h : Field} (hh : Grows siteWeight h) : FreeStateExists g (-lam) (interactionKernel ε lam (cutKernel ε (N * u))) h := by
    obtain ⟨A, hA⟩ := hh
    exact (freeStateGrowingSource ε g lam (N * u) hε.1 hε.2 hgb.1 (fun hg => by linarith [hgb.2 hg]) hNu hχ h ⟨A, 1, fun x => by simpa [siteWeight] using hA x⟩).2.1
  have hG0 := twoPoint_nonneg hε hgb hNu
  have hmass : Summable fun x => twoPoint (cutLaw ε g lam (N * u) 0) x * siteWeight x := by
    have h := Sources.summable_twoPoint_mul_pow hgb hJ hχ (Sources.summable_interactionKernel_mul_pow hε lam hNu 1)
    simp only [pow_one] at h
    exact h
  refine ⟨?_, hG.zero, fun v hv h h' hh hh' z => ?_, fun v hv h hh z y => ?_, hG.deriv, hG.meas_mean, hG.meas_cov⟩
  · refine ⟨∑' x, twoPoint (cutLaw ε g lam (N * u) 0) x * siteWeight x + 1, ?_, ?_⟩
    · have : 0 ≤ ∑' x, twoPoint (cutLaw ε g lam (N * u) 0) x * siteWeight x := tsum_nonneg fun x => mul_nonneg (hG0 x) (siteWeight_pos x).le
      linarith
    · simp only [← ENNReal.ofReal_mul (hG0 _)]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (hG0 x) (siteWeight_pos x).le) hmass]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [hI hv]
    have h1 := GrowingSource.ofReal_abs_integral_sub_le hgb hJ (hE hh) (hE hh') (s := {z}) (F := fun φ => φ z) (l := 1) fun φ φ' => by simp
    rw [Finset.sum_singleton] at h1
    refine h1.trans (ENNReal.tsum_le_tsum fun y => ?_)
    rw [Pi.one_apply, ENNReal.ofReal_one, one_mul, Sources.pairMoment_freeState_eq hgb hJ]
    exact le_rfl
  · rw [hI hv]
    have h1 := GrowingSource.freeState_covarianceDominated hgb hJ (hE hh) z y
    refine ENNReal.ofReal_le_ofReal ?_
    change |fieldCov (freeState g (-lam) _ h) z y| ≤ _
    rw [abs_of_nonneg h1.1]
    exact h1.2.trans_eq (Sources.pairMoment_freeState_eq hgb hJ z y)

/-- **The mass of the two-point function** with a small exponential weight. The constants are chosen such that `R_* ≥ T`. -/
theorem exists_twoPoint_mass {η : ℝ} (hη : 0 < η) (T : ℝ) : ∀ᶠ Cw : ℝ in atTop, ∃ c₀ > (0 : ℝ), ForStaticConstants Cw fun K => T ≤ K.Rstar ∧ ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < εstar →
    ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ t : ℝ, K.Rstar ≤ t → WeakOn K ε g lam (Icc K.Rstar t) → ∀ c : ℝ, 0 ≤ c → c ≤ c₀ →
      ∑' y, ENNReal.ofReal (twoPoint (cutLaw ε g lam t 0) y) * ENNReal.ofReal (Real.exp (c * siteNorm y / t)) ≤ ENNReal.ofReal ((1 + η) / cutMass ε t) := by
  filter_upwards [decayAtZeroSource] with Cw hCw
  obtain ⟨c₁, hc₁, C, Cnk, hK⟩ := hCw
  refine ⟨min c₁ (c₁ * (η / 2) / (|C| + 1)), by positivity, ?_⟩
  refine (hK.and (forStaticConstants_bounds Cw (half_pos hη) (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => max T 1)).mono ?_
  rintro K - ⟨⟨ε₀, hε₀, h⟩, ⟨hδ0, hδ⟩, -, hT⟩
  refine ⟨(le_max_left _ _).trans hT, min ε₀ (1 / 5), by positivity, fun ε hε hεs g lam hgb t ht hw c hc hcc => ?_⟩
  have hε' : ε ∈ Icc (0 : ℝ) (1 / 5) := ⟨hε, (hεs.trans_le (min_le_right _ _)).le⟩
  have ht0 : 0 < t := one_pos.trans_le (((le_max_right _ _).trans hT).trans ht)
  have hd := cutMass_pos' hε' ht0
  have hG0 := twoPoint_nonneg hε' hgb ht0
  obtain ⟨⟨hs, hb⟩, -, -⟩ := h ε hε (hεs.trans_le (min_le_left _ _)) g lam hgb t ht hw
  have hweak := hw t ⟨ht, le_rfl⟩
  have h1 : ∑' y, ENNReal.ofReal (twoPoint (cutLaw ε g lam t 0) y) ≤ ENNReal.ofReal ((1 + η / 2) / cutMass ε t) := by
    have e1 : ∑' y, ENNReal.ofReal (twoPoint (cutLaw ε g lam t 0) y) = ENNReal.ofReal (cutChi ε g lam t) := (ENNReal.ofReal_toReal hweak.chi_lt_top.ne).symm
    rw [e1]
    refine ENNReal.ofReal_le_ofReal ((le_div_iff₀' hd).2 ?_)
    have h2 := (abs_le.1 hweak.mass).2
    rw [runningMass] at h2
    linarith
  have h3 : ∑' y, ENNReal.ofReal (twoPoint (cutLaw ε g lam t 0) y) * ENNReal.ofReal (Real.exp (c₁ * (siteNorm y / t))) ≤ ENNReal.ofReal ((|C| + 1) / cutMass ε t) := by
    have e2 (y : Site) : ENNReal.ofReal (twoPoint (cutLaw ε g lam t 0) y) * ENNReal.ofReal (Real.exp (c₁ * (siteNorm y / t))) = ENNReal.ofReal (Real.exp (c₁ * siteNorm y / t) * twoPoint (cutLaw ε g lam t 0) y) := by
      rw [← ENNReal.ofReal_mul (hG0 y), mul_comm, mul_div_assoc]
    simp only [e2]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (Real.exp_pos _).le (hG0 y)) hs]
    refine ENNReal.ofReal_le_ofReal (hb.trans ?_)
    rw [le_div_iff₀ hd]
    have h4 := SourceTangent.cutMass_mul_rpow_le hε hε'.2 ht0
    have h5 : 0 ≤ t ^ alphaExp ε * cutMass ε t := by positivity
    calc C * t ^ alphaExp ε * cutMass ε t = C * (t ^ alphaExp ε * cutMass ε t) := by ring
      _ ≤ |C| * 1 := mul_le_mul (le_abs_self C) (by linarith) h5 (abs_nonneg C)
      _ ≤ _ := by linarith
  have h6 := tsum_exp_small hc hc₁ (hcc.trans (min_le_left _ _)) (by positivity) (by positivity) h1 h3
  simp only [mul_div_assoc]
  refine h6.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_div_assoc', ← add_div]
  refine div_le_div_of_nonneg_right ?_ hd.le
  have h7 : c / c₁ * (|C| + 1) ≤ η / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₁]
    calc _ ≤ c₁ * (η / 2) / (|C| + 1) * (|C| + 1) := mul_le_mul_of_nonneg_right (hcc.trans (min_le_right _ _)) (by positivity)
      _ = _ := by rw [div_mul_cancel₀ _ (by positivity)]; ring
  linarith

end Phi44Eps.Proofs.BackPath
