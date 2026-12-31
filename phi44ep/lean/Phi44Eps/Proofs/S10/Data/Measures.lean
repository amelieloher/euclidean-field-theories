module

public import Phi44Eps.Defs.S10.SignedConfigurations
public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Series.Decay
import Phi44Eps.Proofs.S7.Series.Shape

/-!
# The measures `P_R` and `μ_{n,R}` on the lattice

Paper `paper/phi44eps.tex`, lines 228–234 and 3417. The total mass of `μ_{2,R}` is `6g_R`, `μ_{1,R} = P_R/χ̄_R`, and `μ_{n,R}` is carried by the configurations with the first point at the origin.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FixedData

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- `μ_{1,R} = P_R/χ̄_R` (line 3417). -/
theorem runningShape_one_eq (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    runningShape ε g lam R 1 = ENNReal.ofReal (scaledChi ε g lam R)⁻¹ • (runningProfile ε g lam R).map displacementConfig := by
  have H := shapeSeries ε g lam R hp hR hχ
  have hb : Function.Bijective FlowSeries.pinnedPair := by
    refine ⟨FlowSeries.pinnedPair_injective, fun x => ⟨x.1 (1 : Fin 2), Subtype.ext (funext fun i => ?_)⟩⟩
    change Fin 2 at i
    fin_cases i
    · exact (x.2 (0 : Fin 2) rfl).symm
    · rfl
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_runningShape, lintegral_smul_measure, lintegral_map hf measurable_displacementConfig, lintegral_runningProfile, smul_eq_mul, ← ENNReal.tsum_mul_left,
    ← (Equiv.ofBijective _ hb).tsum_eq]
  refine tsum_congr fun z => ?_
  have e1 : shapeWeight ε g lam R (FlowSeries.pinnedPair z).1 = (scaledChi ε g lam R)⁻¹ * profileWeight ε g lam R z := by
    have h1 : signedCumulant (cutLaw ε g lam R 0) (FlowSeries.pinnedPair z).1 = twoPoint (cutLaw ε g lam R 0) z :=
      (FlowRunning.cumulant_pair hp hR _).trans rfl
    have h2 := H.chi_pos.ne'
    have h3 := (Real.rpow_pos_of_pos hR (alphaExp ε)).ne'
    have h4 : (((1 : ℕ) : ℝ) * alphaExp ε - 3 * (((1 : ℕ) : ℝ) - 1)) = alphaExp ε := by push_cast; ring
    rw [shapeWeight_fin, h1, h4, profileWeight, scaledChi, Real.rpow_neg hR.le]
    field_simp
    ring
  have e2 : (fun i => scaledSite R ((FlowSeries.pinnedPair z).1 i)) = displacementConfig (scaledSite R z) := by
    funext i
    change Fin 2 at i
    fin_cases i
    · change scaledSite R 0 = 0
      ext k
      simp [scaledSite, siteToSpace]
    · rfl
  have h0 : 0 ≤ (scaledChi ε g lam R)⁻¹ := inv_nonneg.2 (mul_nonneg (Real.rpow_nonneg hR.le _) H.chi_pos.le)
  change ENNReal.ofReal (shapeWeight ε g lam R (FlowSeries.pinnedPair z).1) * f (fun i => scaledSite R ((FlowSeries.pinnedPair z).1 i)) = _
  rw [e1, e2, ENNReal.ofReal_mul h0, mul_assoc]

/-- The total mass of `μ_{2,R}` is `6g_R` (line 232). -/
theorem runningShape_two_univ (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    runningShape ε g lam R 2 Set.univ = ENNReal.ofReal (6 * runningCoupling ε g lam R) := by
  have H := shapeSeries ε g lam R hp hR hχ
  obtain ⟨h0, c, hc, hs⟩ := H.shape 2 (by norm_num)
  have hs' : Summable fun x : PinnedFamily Site (2 * 2) => signedCumulant (cutLaw ε g lam R 0) x.1 := by
    refine hs.of_nonneg_of_le (fun x => h0 x.1) fun x => le_mul_of_one_le_right (h0 x.1) (Real.one_le_exp (mul_nonneg hc.le ?_))
    exact Real.iSup_nonneg fun i => norm_nonneg (siteToSpace (x.1 i))
  obtain ⟨w, hw⟩ : ∃ w, w = R ^ ε / cutChi ε g lam R ^ (2 * 2) := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := hw ▸ div_nonneg (Real.rpow_nonneg hR.le _) (pow_nonneg H.chi_pos.le _)
  have h1 : runningShape ε g lam R 2 Set.univ = ∑' x : PinnedFamily Site (2 * 2), ENNReal.ofReal (w * signedCumulant (cutLaw ε g lam R 0) x.1) := by
    rw [← lintegral_one, lintegral_runningShape]
    refine tsum_congr fun x => ?_
    rw [mul_one, shapeWeight_fin, runningShape_two_exponent, hw]
  have h2 := ENNReal.ofReal_tsum_of_nonneg (fun x : PinnedFamily Site (2 * 2) => mul_nonneg hw0 (h0 x.1)) (hs'.mul_left w)
  rw [h1, ← h2, tsum_mul_left, FlowRunning.coupling_eq, FlowRunning.cumulantSum, hw]
  congr 1
  have h3 := H.chi_pos.ne'
  field_simp
  ring

/-- `μ_{n,R}` is carried by the configurations with the first point at the origin. -/
theorem ae_runningShape (n : ℕ) (hn : 0 < 2 * n) : ∀ᵐ z ∂runningShape ε g lam R n, z ⟨0, hn⟩ = 0 := by
  have hm : Measurable fun z : Fin (2 * n) → Space => ENNReal.ofReal ‖z ⟨0, hn⟩‖ := by fun_prop
  have h : ∫⁻ z, ENNReal.ofReal ‖z ⟨0, hn⟩‖ ∂runningShape ε g lam R n = 0 := by
    rw [lintegral_runningShape, ENNReal.tsum_eq_zero]
    intro x
    have e : scaledSite R (x.1 ⟨0, hn⟩) = 0 := by
      rw [x.2 ⟨0, hn⟩ rfl]
      ext k
      simp [scaledSite, siteToSpace]
    simp [e]
  filter_upwards [(lintegral_eq_zero_iff hm).1 h] with z hz
  simpa using hz

end Phi44Eps.Proofs.FixedData
