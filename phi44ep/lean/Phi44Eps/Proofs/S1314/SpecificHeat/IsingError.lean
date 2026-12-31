module

public import Phi44Eps.Statements.S9.Forms
public import Phi44Eps.Proofs.S1314.SpecificHeat.Converge
import Phi44Eps.Defs.S7.Shapes
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S1314.SpecificHeat.IsingRow
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Phi44Eps.Proofs.S5.Interaction.Kernel
import Phi44Eps.Proofs.S5.Limits.Family
import Phi44Eps.Proofs.S5.Limits.Rows
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.Test
import Phi44Eps.Proofs.S9.BackwardPath.Extension
import Phi44Eps.Proofs.Foundations.Periodisation.RowSums
import Phi44Eps.Proofs.S9.LatticeChain.Kernels
import Phi44Eps.Proofs.S9.Transfer.LogZControl
import Phi44Eps.Proofs.S9.Size.HeatBounds
import Phi44Eps.Proofs.S9.Size.LatticeHeat

/-!
# The row of the energy in the Ising model

Paper `paper/phi44eps.tex`, Proposition 14.5, Step 4 (lines 5404–5418). With `b = -λ` the derivative of `log Z_R` in `b` is `b⁻¹ E_h[½⟨φ,Pφ⟩] + (2b)⁻¹ E_h[⟨h,φ⟩]`, `P = -(A + D_R)`, and the energy is `(2b)⁻¹⟨φ,-Aφ⟩`. The difference of the rows is
`(2b)⁻¹` times the covariance of `⟨w_R,φ⟩` with `⟨φ,D_Rφ⟩`, minus the derivative of `E_h[⟨h,φ⟩]`. The paper bounds these terms by `C(1+|h|)R^{-(3-α)/2}`; here the simpler bound `C(1+|h|)` is used, which is enough (`exists_ising_error`).
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SpecificHeat

variable {ε lam R : ℝ} {k : Field}

private theorem abs_tsum_le {f : Site → ℝ} (h : Summable fun x => |f x|) : |∑' x, f x| ≤ ∑' x, |f x| := by
  have h1 := norm_tsum_le_tsum_norm (f := f) (by simpa only [Real.norm_eq_abs] using h)
  simpa only [Real.norm_eq_abs] using h1

section

variable (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hlam : lam < 0) (hR : 0 < R) (hχ : cutSusceptibility ε ⊤ lam R < ⊤)

private theorem top_eq (hR : 0 < R) (h : Field) : cutLawTop ε ⊤ lam (ENNReal.ofReal R) h = cutLaw ε ⊤ lam R h := by simp [cutLawTop, cutLaw, cutKernelTop, ENNReal.toReal_ofReal hR.le]

include hlam in
private theorem ferro : IsFerroParam ⊤ (-lam) := ⟨ENNReal.zero_lt_top, fun _ => neg_pos.2 hlam⟩

include hε hlam hR in
private theorem pm_facts (v x : Site) : 0 ≤ pairMoment (cutLaw ε ⊤ lam R 0) v x ∧ pairMoment (cutLaw ε ⊤ lam R 0) v x = twoPoint (cutLaw ε ⊤ lam R 0) (x - v) := by
  have hJ := Limits.isInteractionKernel_cutInteraction hε lam (ENNReal.ofReal_pos.2 hR)
  rw [← top_eq hR]
  exact ⟨Sources.pairMoment_freeState_nonneg (ferro hlam) hJ v x, Sources.pairMoment_freeState_eq (ferro hlam) hJ v x⟩

include hε hlam hR hχ in
private theorem hasSum_pm (v : Site) : HasSum (fun x => pairMoment (cutLaw ε ⊤ lam R 0) v x) (cutChi ε ⊤ lam R) := by
  have h := Limits.tsum_pair_eq hε (ferro hlam) (ENNReal.ofReal_pos.2 hR) v
  rw [top_eq hR, chiTop_ofReal ε ⊤ lam hR] at h
  have h0 (x : Site) := (pm_facts hε hlam hR v x).1
  have hs : Summable fun x => pairMoment (cutLaw ε ⊤ lam R 0) v x := by
    have := ENNReal.summable_toReal (h.trans_ne hχ.ne)
    simpa only [ENNReal.toReal_ofReal (h0 _)] using this
  rw [cutChi, ← h, ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
  simpa only [ENNReal.toReal_ofReal (h0 _)] using hs.hasSum

include hε hlam hR hχ in
/-- The covariances with the pairs of a fixed difference. -/
private theorem row_facts (hk : IsSource k) (v w : Site) : (Summable fun x => |cov[fun φ => φ v, fun φ => φ x * φ (x + w); cutLaw ε ⊤ lam R k]|) ∧
    ∑' x, |cov[fun φ => φ v, fun φ => φ x * φ (x + w); cutLaw ε ⊤ lam R k]| ≤ 2 * √(-lam) * cutChi ε ⊤ lam R := by
  have h1 := hasSum_pm hε hlam hR hχ v
  have h2 : HasSum (fun x => pairMoment (cutLaw ε ⊤ lam R 0) v (x + w)) (cutChi ε ⊤ lam R) := (Equiv.addRight w).hasSum_iff.2 h1
  have h3 := (h1.add h2).mul_left √(-lam)
  have h4 (x : Site) := abs_cov_pair_ising hε hlam hR hχ hk v x (x + w)
  have h5 : Summable fun x => |cov[fun φ => φ v, fun φ => φ x * φ (x + w); cutLaw ε ⊤ lam R k]| := .of_nonneg_of_le (fun _ => abs_nonneg _) h4 h3.summable
  refine ⟨h5, (h5.tsum_le_tsum h4 h3.summable).trans_eq ?_⟩
  rw [h3.tsum_eq]
  ring

include hε hlam hR hχ in
theorem abs_rowL_le (hk : IsSource k) (v w : Site) : |rowL (cutLaw ε ⊤ lam R k) v w| ≤ 2 * √(-lam) * cutChi ε ⊤ lam R := by
  obtain ⟨h1, h2⟩ := row_facts hε hlam hR hχ hk v w
  rw [rowL]
  exact (abs_tsum_le h1).trans h2

include hε hlam hR hχ in
/-- A series over pairs of sites as a series over the differences. -/
theorem hasSum_pair {K : Site → ℝ} (hK : Summable K) (hKe : ∀ x, K (-x) = K x) (hk : IsSource k) (v : Site) :
    ∑' p : Site × Site, K (p.1 - p.2) * cov[fun φ => φ v, fun φ => φ p.1 * φ p.2; cutLaw ε ⊤ lam R k] = ∑' w, K w * rowL (cutLaw ε ⊤ lam R k) v w := by
  set M := 2 * √(-lam) * cutChi ε ⊤ lam R with hM
  let e : Site × Site ≃ Site × Site := ⟨fun p => (p.2, p.2 + p.1), fun p => (p.2 - p.1, p.1), fun p => by simp, fun p => by simp⟩
  have h1 (p : Site × Site) : K ((e p).1 - (e p).2) * cov[fun φ => φ v, fun φ => φ (e p).1 * φ (e p).2; cutLaw ε ⊤ lam R k] = K p.1 * cov[fun φ => φ v, fun φ => φ p.2 * φ (p.2 + p.1); cutLaw ε ⊤ lam R k] := by
    simp only [e, Equiv.coe_fn_mk]
    rw [show p.2 - (p.2 + p.1) = -p.1 by abel, hKe]
  have h2 : Summable fun p : Site × Site => K p.1 * cov[fun φ => φ v, fun φ => φ p.2 * φ (p.2 + p.1); cutLaw ε ⊤ lam R k] := by
    refine Summable.of_abs ?_
    refine (summable_prod_of_nonneg fun p => abs_nonneg _).2 ⟨fun w => ?_, ?_⟩
    · simp only [abs_mul]
      exact (row_facts hε hlam hR hχ hk v w).1.mul_left _
    · simp only [abs_mul, tsum_mul_left]
      exact .of_nonneg_of_le (fun w => mul_nonneg (abs_nonneg _) (tsum_nonneg fun _ => abs_nonneg _)) (fun w => mul_le_mul_of_nonneg_left (row_facts hε hlam hR hχ hk v w).2 (abs_nonneg _)) (hK.abs.mul_right M)
  rw [← e.tsum_eq]
  simp only [h1]
  rw [h2.tsum_prod]
  refine tsum_congr fun w => ?_
  rw [rowL, ← tsum_mul_left]

include hε hlam hR hχ in
/-- The sum of a source against the two-point function. -/
private theorem hasSum_weighted {Cw : ℝ} (hCw : 0 ≤ Cw) (hχ0 : 0 < cutChi ε ⊤ lam R) (hP : ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂runningProfile ε ⊤ lam R ≤ ENNReal.ofReal Cw) (v : Site) :
    (Summable fun x => pairMoment (cutLaw ε ⊤ lam R 0) v x * (1 + siteNorm x / R)) ∧
      ∑' x, pairMoment (cutLaw ε ⊤ lam R 0) v x * (1 + siteNorm x / R) ≤ (1 + siteNorm v / R) * ((2 + Cw) * cutChi ε ⊤ lam R) := by
  set χ := cutChi ε ⊤ lam R with hχdef
  set G : Site → ℝ := twoPoint (cutLaw ε ⊤ lam R 0) with hG
  have hn (x : Site) : 0 ≤ siteNorm x := norm_nonneg _
  have hG0 (x : Site) : 0 ≤ G x := by
    have h := pm_facts hε hlam hR 0 x
    rw [h.2, sub_zero] at h
    exact h.1
  have hGs : HasSum G χ := by simpa only [(pm_facts hε hlam hR 0 _).2, sub_zero] using hasSum_pm hε hlam hR hχ 0
  have hb0 (x : Site) : 0 ≤ G x / χ * (siteNorm x / R) ^ 2 := mul_nonneg (div_nonneg (hG0 x) hχ0.le) (sq_nonneg _)
  have h1 : ∑' x : Site, ENNReal.ofReal (G x / χ * (siteNorm x / R) ^ 2) ≤ ENNReal.ofReal Cw := by
    rw [lintegral_runningProfile] at hP
    refine (tsum_congr fun x => ?_).trans_le hP
    rw [scaledSite, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, profileWeight, siteNorm, inv_mul_eq_div, ← ENNReal.ofReal_mul (div_nonneg (hG0 x) hχ0.le)]
  have h2 : Summable fun x : Site => G x / χ * (siteNorm x / R) ^ 2 := by
    have := ENNReal.summable_toReal (h1.trans_lt ENNReal.ofReal_lt_top).ne
    simpa only [ENNReal.toReal_ofReal (hb0 _)] using this
  have h3 : ∑' x : Site, G x / χ * (siteNorm x / R) ^ 2 ≤ Cw := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hb0 h2] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hCw).1 h1
  have h4 : HasSum (fun x => (1 + siteNorm v / R) * (2 * G x + χ * (G x / χ * (siteNorm x / R) ^ 2))) ((1 + siteNorm v / R) * (2 * χ + χ * ∑' x : Site, G x / χ * (siteNorm x / R) ^ 2)) :=
    ((hGs.mul_left 2).add (h2.hasSum.mul_left χ)).mul_left _
  have h5 : HasSum (fun x => (1 + siteNorm v / R) * (2 * G (x - v) + χ * (G (x - v) / χ * (siteNorm (x - v) / R) ^ 2))) ((1 + siteNorm v / R) * (2 * χ + χ * ∑' x : Site, G x / χ * (siteNorm x / R) ^ 2)) :=
    (Equiv.subRight v).hasSum_iff.2 h4
  have h6 (x : Site) : pairMoment (cutLaw ε ⊤ lam R 0) v x * (1 + siteNorm x / R) ≤ (1 + siteNorm v / R) * (2 * G (x - v) + χ * (G (x - v) / χ * (siteNorm (x - v) / R) ^ 2)) := by
    rw [(pm_facts hε hlam hR v x).2, show χ * (G (x - v) / χ * (siteNorm (x - v) / R) ^ 2) = G (x - v) * (siteNorm (x - v) / R) ^ 2 by field_simp]
    have a1 : siteNorm x / R ≤ siteNorm v / R + siteNorm (x - v) / R := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hR.le
      have := Sources.siteNorm_add_le v (x - v)
      rwa [add_sub_cancel] at this
    have a2 : 0 ≤ siteNorm v / R := div_nonneg (hn v) hR.le
    set s := siteNorm (x - v) / R
    have a3 : 0 ≤ s := div_nonneg (hn _) hR.le
    have a4 : 1 + siteNorm x / R ≤ (1 + siteNorm v / R) * (2 + s ^ 2) := by nlinarith [sq_nonneg (s - 1), mul_nonneg a2 (sq_nonneg (s - 1)), mul_nonneg a2 a3]
    calc _ ≤ G (x - v) * ((1 + siteNorm v / R) * (2 + s ^ 2)) := mul_le_mul_of_nonneg_left a4 (hG0 _)
      _ = _ := by ring
  have h7 (x : Site) : 0 ≤ pairMoment (cutLaw ε ⊤ lam R 0) v x * (1 + siteNorm x / R) := mul_nonneg (pm_facts hε hlam hR v x).1 (by have := div_nonneg (hn x) hR.le; linarith)
  refine ⟨.of_nonneg_of_le h7 h6 h5.summable, (Summable.tsum_le_tsum h6 (.of_nonneg_of_le h7 h6 h5.summable) h5.summable).trans ?_⟩
  rw [h5.tsum_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by have := div_nonneg (hn v) hR.le; linarith)
  nlinarith

end

/-- `∑ᵥ w_R(v)(1 + |v|/R) ≤ W`. -/
private theorem exists_heat_first : ∃ W : ℝ, 0 ≤ W ∧ ∀ R : ℝ, 1 ≤ R → (Summable fun v : Site => halfKernel R v * (1 + siteNorm v / R)) ∧ ∑' v : Site, halfKernel R v * (1 + siteNorm v / R) ≤ W := by
  obtain ⟨c, W, D, hb⟩ := ObsSize.exists_latticeBounds
  refine ⟨max (2 * c⁻¹ * W) 0, le_max_right _ _, fun R hR => ?_⟩
  have h1 := hb.growth_le hR (t := R ^ 2 / 2) (by positivity) (by nlinarith)
  have h0 (v : Site) : 0 ≤ halfKernel R v * (1 + siteNorm v / R) := mul_nonneg (halfKernel_nonneg R v) (by have := div_nonneg (norm_nonneg (siteToSpace v)) (by linarith : 0 ≤ R); rw [siteNorm]; linarith)
  have h2 : ∑' v : Site, ENNReal.ofReal (halfKernel R v * (1 + siteNorm v / R)) ≤ ENNReal.ofReal (max (2 * c⁻¹ * W) 0) := h1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have h3 : Summable fun v : Site => halfKernel R v * (1 + siteNorm v / R) := by
    have := ENNReal.summable_toReal (h2.trans_lt ENNReal.ofReal_lt_top).ne
    simpa only [ENNReal.toReal_ofReal (h0 _)] using this
  refine ⟨h3, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 h3] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)).1 h2

/-- **The row of the energy in the Ising model.** It is close to the row of `∂_b log Z_R`; the error is bounded by the amplitude, with a constant that depends on a lower bound of `b` only. -/
theorem exists_ising_error {Cw : ℝ} (hCw : 0 ≤ Cw) (X : ℝ) (hX : 0 ≤ X) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε lam R : ℝ}, ε ∈ Set.Icc (0 : ℝ) (1 / 5) → lam < 0 → 1 ≤ R → cutSusceptibility ε ⊤ lam R < ⊤ → 0 < cutChi ε ⊤ lam R →
    ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂runningProfile ε ⊤ lam R ≤ ENNReal.ofReal Cw → runningMass ε ⊤ lam R ≤ 2 → cutChi ε ⊤ lam R ≤ X * R ^ alphaExp ε → ∀ f : Space → ℝ, IsC2Source f →
      |latticeRow ε ⊤ lam R (unitSource ε R f) - ∑' v, halfKernel R v *
          ((-lam)⁻¹ * ((1 / 2) * ∑' p : Site × Site, interactionKernel ε 0 (cutKernel ε R) (p.1 - p.2) * cov[fun φ => φ v, fun φ => φ p.1 * φ p.2; cutLaw ε ⊤ lam R (unitSource ε R f)]) +
            (2 * -lam)⁻¹ * (fieldMean (cutLaw ε ⊤ lam R (unitSource ε R f)) v + ∑' x, unitSource ε R f x * fieldCov (cutLaw ε ⊤ lam R (unitSource ε R f)) v x))| ≤
        (-lam)⁻¹ * (1 + √(-lam)) * C * (1 + c2Amplitude f 0) := by
  obtain ⟨W, hW, hheat⟩ := exists_heat_first
  refine ⟨4 + W + W * (9 * (2 + Cw) * X), by positivity, ?_⟩
  intro ε lam R hε hlam hR1 hχ hχ0 hP hy hχR f hf
  have hR : 0 < R := by linarith
  have hb : 0 < -lam := neg_pos.2 hlam
  set k := unitSource ε R f with hk
  have hks : IsSource k := Transfer.isSource_unitSource hR1 hf
  set μ := cutLaw ε ⊤ lam R k with hμ
  set χ := cutChi ε ⊤ lam R with hχdef
  set b := -lam with hbdef
  set A := c2Amplitude f 0 with hA
  have hA0 : 0 ≤ A := BackPath.c2Amplitude_nonneg f 0
  have hn (x : Site) : 0 ≤ siteNorm x / R := div_nonneg (norm_nonneg _) hR.le
  obtain ⟨hw1, hw2⟩ := hheat R hR1
  have hw0 (v : Site) : 0 ≤ halfKernel R v := halfKernel_nonneg R v
  -- the kernels
  have hslope := summable_slopeKernel_mul hε ⊤
  obtain ⟨hD0, hD⟩ := (kernelRowSums ε hε).2.2.1 R hR
  set D := cutKernel ε R with hDdef
  set K := interactionKernel ε 0 D with hKdef
  have hJ := Limits.isInteractionKernel_cutInteraction hε 0 (ENNReal.ofReal_pos.2 hR)
  have eK : cutInteraction ε 0 (ENNReal.ofReal R) = K := by simp [cutInteraction, cutKernelTop, ENNReal.toReal_ofReal hR.le, hKdef, hDdef]
  rw [eK] at hJ
  have hsl (w : Site) : PressureSecond.slopeKernel ε ⊤ w = K w + D w := by
    simp only [PressureSecond.slopeKernel, ite_true, cutInteraction, cutKernelTop, interactionKernel, hKdef]
    simp
  set M := 2 * √b * χ with hM
  have hM0 : 0 ≤ M := by positivity
  have hrow (v w : Site) : |rowL μ v w| ≤ M := abs_rowL_le hε hlam hR hχ hks v w
  have hKs (v : Site) : Summable fun w => K w * rowL μ v w := .of_norm_bounded (hJ.2.2.abs.mul_right M) fun w => by
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hrow v w) (abs_nonneg _)
  have hDb (v w : Site) : |D w * rowL μ v w| ≤ D w * M := by rw [abs_mul, abs_of_nonneg (hD0 w)]; exact mul_le_mul_of_nonneg_left (hrow v w) (hD0 w)
  have hDs (v : Site) : Summable fun w => D w * rowL μ v w := .of_norm_bounded (hD.summable.mul_right M) fun w => hDb v w
  -- the first term
  let P (v : Site) : ℝ := ∑' w, K w * rowL μ v w
  let T (v : Site) : ℝ := ∑' w, D w * rowL μ v w
  let U (v : Site) : ℝ := fieldMean μ v + ∑' x, k x * fieldCov μ v x
  have hPb (v : Site) : |P v| ≤ (∑' w, |K w|) * M := by
    refine (abs_tsum_le (hKs v).abs).trans (((hKs v).abs.tsum_le_tsum (fun w => ?_) (hJ.2.2.abs.mul_right M)).trans_eq tsum_mul_right)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hrow v w) (abs_nonneg _)
  have hTb (v : Site) : |T v| ≤ 4 * √b := by
    refine (abs_tsum_le (hDs v).abs).trans (((hDs v).abs.tsum_le_tsum (fun w => hDb v w) (hD.summable.mul_right M)).trans ?_)
    rw [tsum_mul_right, hD.tsum_eq]
    have h1 : cutMass ε R * χ ≤ 2 := hy
    calc cutMass ε R * M = 2 * √b * (cutMass ε R * χ) := by rw [hM]; ring
      _ ≤ 2 * √b * 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  -- the second term
  obtain ⟨-, hexp, -, -, hdom, -⟩ := arbitraryFieldLattice ε hε ⊤ lam (ENNReal.ofReal R) k (ferro hlam) (ENNReal.ofReal_pos.2 hR)
    (.inr ⟨ENNReal.ofReal_lt_top, by rwa [chiTop_ofReal ε ⊤ lam hR], hks.choose, 1, hks.choose_spec⟩)
  rw [top_eq hR] at hexp
  rw [top_eq hR, top_eq hR] at hdom
  have hprob := hexp.1
  have hmean (v : Site) : |fieldMean μ v| ≤ √b := by
    have h1 : ∀ᵐ φ ∂μ, ‖φ v‖ ≤ √b := by
      filter_upwards [ising_sq hε hlam hR hχ hks] with φ hφ
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, hφ v]
    have h2 := norm_integral_le_of_norm_le_const h1
    rw [fieldMean]
    simpa using h2
  set r := R ^ (-((3 + alphaExp ε) / 2)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hR _
  have hkb (x : Site) : |k x| ≤ r * (9 * A) * (1 + siteNorm x / R) := by
    have h1 := BackPath.jet_le_c2Amplitude hf 0 (k := 0) (by norm_num) (scaledSite R x)
    rw [norm_iteratedFDeriv_zero, sub_zero, Real.norm_eq_abs, scaledSite, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_eq_div] at h1
    rw [hk, unitSource, abs_mul, abs_of_pos hr0, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h1.trans_eq ?_) hr0.le
    rw [siteNorm]; ring
  have hUb (v : Site) : |U v| ≤ (1 + siteNorm v / R) * (√b + 9 * A * (2 + Cw) * X) := by
    obtain ⟨g1, g2⟩ := hasSum_weighted hε hlam hR hχ hCw hχ0 hP v
    have g3 (x : Site) : |k x * fieldCov μ v x| ≤ r * (9 * A) * (pairMoment (cutLaw ε ⊤ lam R 0) v x * (1 + siteNorm x / R)) := by
      rw [abs_mul, abs_of_nonneg (hdom v x).1]
      calc _ ≤ r * (9 * A) * (1 + siteNorm x / R) * pairMoment (cutLaw ε ⊤ lam R 0) v x := mul_le_mul (hkb x) (hdom v x).2 (hdom v x).1 (by have := hn x; positivity)
        _ = _ := by ring
    have g4 : Summable fun x => |k x * fieldCov μ v x| := .of_nonneg_of_le (fun _ => abs_nonneg _) g3 (g1.mul_left _)
    have g5 : |∑' x, k x * fieldCov μ v x| ≤ r * (9 * A) * ((1 + siteNorm v / R) * ((2 + Cw) * χ)) := by
      refine (abs_tsum_le g4).trans ((g4.tsum_le_tsum g3 (g1.mul_left _)).trans ?_)
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left g2 (by positivity)
    have g6 : r * χ ≤ X := by
      calc r * χ ≤ r * (X * R ^ alphaExp ε) := mul_le_mul_of_nonneg_left hχR hr0.le
        _ = X * (r * R ^ alphaExp ε) := by ring
        _ ≤ X * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ hX
            rw [hr, ← Real.rpow_add hR]
            exact Real.rpow_le_one_of_one_le_of_nonpos hR1 (by rw [alphaExp]; linarith [hε.2])
        _ = X := mul_one X
    have hv := hn v
    calc |U v| ≤ √b + r * (9 * A) * ((1 + siteNorm v / R) * ((2 + Cw) * χ)) := (abs_add_le _ _).trans (add_le_add (hmean v) g5)
      _ = √b + (1 + siteNorm v / R) * (9 * A * (2 + Cw)) * (r * χ) := by ring
      _ ≤ (1 + siteNorm v / R) * √b + (1 + siteNorm v / R) * (9 * A * (2 + Cw)) * X := add_le_add (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith)) (mul_le_mul_of_nonneg_left g6 (by positivity))
      _ = _ := by ring
  -- the sums over `v`
  have hws : Summable (halfKernel R) := (Kernels.hasSum_heatKernel (by positivity : 0 ≤ R ^ 2 / 2)).summable
  have hwt : ∑' v, halfKernel R v = 1 := (Kernels.hasSum_heatKernel (by positivity : 0 ≤ R ^ 2 / 2)).tsum_eq
  have s1 : Summable fun v => halfKernel R v * P v := .of_norm_bounded (hws.mul_right ((∑' w, |K w|) * M)) fun v => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 v)]; exact mul_le_mul_of_nonneg_left (hPb v) (hw0 v)
  have hTw (v : Site) : |halfKernel R v * T v| ≤ halfKernel R v * (4 * √b) := by rw [abs_mul, abs_of_nonneg (hw0 v)]; exact mul_le_mul_of_nonneg_left (hTb v) (hw0 v)
  have s2 : Summable fun v => |halfKernel R v * T v| := .of_nonneg_of_le (fun _ => abs_nonneg _) hTw (hws.mul_right _)
  have hUw (v : Site) : |halfKernel R v * U v| ≤ halfKernel R v * (1 + siteNorm v / R) * (√b + 9 * A * (2 + Cw) * X) := by
    rw [abs_mul, abs_of_nonneg (hw0 v), mul_assoc]; exact mul_le_mul_of_nonneg_left (hUb v) (hw0 v)
  have s3 : Summable fun v => |halfKernel R v * U v| := .of_nonneg_of_le (fun _ => abs_nonneg _) hUw (hw1.mul_right _)
  have b2 : |∑' v, halfKernel R v * T v| ≤ 4 * √b := by
    refine (abs_tsum_le s2).trans ((s2.tsum_le_tsum hTw (hws.mul_right _)).trans_eq ?_)
    rw [tsum_mul_right, hwt, one_mul]
  have b3 : |∑' v, halfKernel R v * U v| ≤ W * (√b + 9 * A * (2 + Cw) * X) := by
    refine (abs_tsum_le s3).trans ((s3.tsum_le_tsum hUw (hw1.mul_right _)).trans ?_)
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right hw2 (by positivity)
  -- the two rows
  have e1 : latticeRow ε ⊤ lam R k = b⁻¹ / 2 * (∑' v, halfKernel R v * P v + ∑' v, halfKernel R v * T v) := by
    rw [latticeRow, energyCoef, ite_eq_left rfl, ← s1.tsum_add s2.of_abs]
    congr 1
    refine tsum_congr fun v => ?_
    rw [← mul_add]
    congr 1
    simp only [hsl, add_mul]
    exact (hKs v).tsum_add (hDs v)
  have e2 : ∑' v, halfKernel R v * (b⁻¹ * ((1 / 2) * ∑' p : Site × Site, K (p.1 - p.2) * cov[fun φ => φ v, fun φ => φ p.1 * φ p.2; μ]) + (2 * b)⁻¹ * (fieldMean μ v + ∑' x, k x * fieldCov μ v x)) =
      b⁻¹ / 2 * (∑' v, halfKernel R v * P v + ∑' v, halfKernel R v * U v) := by
    rw [← s1.tsum_add s3.of_abs, ← tsum_mul_left]
    refine tsum_congr fun v => ?_
    rw [hasSum_pair hε hlam hR hχ hJ.2.2 hJ.1 hks v, mul_inv]
    simp only [P, U]
    ring
  rw [e1, e2, show ∀ a c d e : ℝ, a * (c + d) - a * (c + e) = a * (d - e) from fun a c d e => by ring, abs_mul, abs_of_pos (by positivity : 0 < b⁻¹ / 2)]
  have hq : 0 ≤ √b := Real.sqrt_nonneg _
  have b4 : |∑' v, halfKernel R v * T v - ∑' v, halfKernel R v * U v| ≤ 4 * √b + W * (√b + 9 * A * (2 + Cw) * X) := (abs_sub _ _).trans (add_le_add b2 b3)
  have hE : 0 ≤ W * (9 * (2 + Cw) * X) := by positivity
  set E := W * (9 * (2 + Cw) * X) with hEdef
  have b5 : √b ≤ (1 + √b) * (1 + A) := by nlinarith [mul_nonneg hq hA0]
  have b6 : A ≤ (1 + √b) * (1 + A) := by nlinarith [mul_nonneg hq hA0]
  have b7 : 4 * √b + W * (√b + 9 * A * (2 + Cw) * X) ≤ (4 + W + E) * ((1 + √b) * (1 + A)) := by
    calc _ = (4 + W) * √b + E * A := by rw [hEdef]; ring
      _ ≤ (4 + W) * ((1 + √b) * (1 + A)) + E * ((1 + √b) * (1 + A)) := add_le_add (mul_le_mul_of_nonneg_left b5 (by positivity)) (mul_le_mul_of_nonneg_left b6 hE)
      _ = _ := by ring
  have hbi : 0 < b⁻¹ := inv_pos.2 hb
  calc _ ≤ b⁻¹ * ((4 + W + E) * ((1 + √b) * (1 + A))) := mul_le_mul (by linarith) (b4.trans b7) (abs_nonneg _) hbi.le
    _ = _ := by ring

end Phi44Eps.Proofs.SpecificHeat
