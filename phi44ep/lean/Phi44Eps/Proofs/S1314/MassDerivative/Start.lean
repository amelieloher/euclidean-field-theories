module

public import Phi44Eps.Defs.S7.WeakRegion
public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S7.Coupling.Kernel
import Phi44Eps.Proofs.S7.Coupling.Probability
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S7.Series.Shape
import Phi44Eps.Proofs.S7.Start.Parameters
import Phi44Eps.Proofs.S8.Replica.Bounds
import Phi44Eps.Proofs.S8.Replica.Derivative

/-!
# The size of one spin at the length `R_*`

Paper `paper/phi44eps.tex`, lines 4874–4876. "By the second moment of `P_{R_*}` at least half of `χ_{R_*}` comes from the sites with `|x| ≤ C R_*`. Since `G_{R_*}(x) ≤ G_{R_*}(0)`, it follows that
`c ≤ G_{R_*}(0) ≤ χ_{R_*} ≤ C`" (`exists_spin_bounds`). For the Ising model with `λ ≥ 0` the field is zero, so `χ_R = 0` and the law is not in the strip (`neg_of_strip`).
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.MassDerivative

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- `G(x) ≤ G(0)`, by `2φ(0)φ(x) ≤ φ(0)² + φ(x)²`. -/
private theorem twoPoint_le_zero (hp : IsFlowParam ε g lam) (hR : 0 < R) (x : Site) : twoPoint (cutLaw ε g lam R 0) x ≤ twoPoint (cutLaw ε g lam R 0) 0 := by
  have hI : CorrelationInequalitiesHold (cutLaw ε g lam R 0) := (freeStateInequalities g (-lam) _ hp.2.2 (FlowSeries.isInteractionKernel_cutKernel ⟨hp.1, hp.2.1.trans (by norm_num)⟩ lam hR)).2
  have hi (y : Site) : Integrable (fun φ : Field => φ y * φ y) (cutLaw ε g lam R 0) := by
    simpa only [Fin.prod_univ_two] using FreeInequalities.integrable_prod hI.expMoments (Finset.univ : Finset (Fin 2)) (fun _ => y)
  have hx : ∫ φ : Field, φ x * φ x ∂cutLaw ε g lam R 0 = twoPoint (cutLaw ε g lam R 0) 0 := by
    have h := FlowRunning.pairMoment_cut hp hR x x
    rwa [sub_self] at h
  have hm : Integrable (fun φ : Field => φ 0 * φ x) (cutLaw ε g lam R 0) := by
    simpa [Fin.prod_univ_two] using FreeInequalities.integrable_prod hI.expMoments (Finset.univ : Finset (Fin 2)) ![0, x]
  have h1 : twoPoint (cutLaw ε g lam R 0) x ≤ ∫ φ : Field, (1 / 2 * (φ 0 * φ 0) + 1 / 2 * (φ x * φ x)) ∂cutLaw ε g lam R 0 :=
    integral_mono hm (((hi 0).const_mul _).add ((hi x).const_mul _)) fun φ => by
      change φ 0 * φ x ≤ 1 / 2 * (φ 0 * φ 0) + 1 / 2 * (φ x * φ x)
      linarith only [mul_self_nonneg (φ 0 - φ x)]
  rw [integral_add ((hi 0).const_mul _) ((hi x).const_mul _), integral_const_mul, integral_const_mul, hx] at h1
  change _ ≤ 1 / 2 * twoPoint (cutLaw ε g lam R 0) 0 + _ at h1
  linarith only [h1]

/-- Outside a box `|x/R₀|²` is large. -/
private theorem large_of_notMem {R₀ T : ℝ} (hR₀ : 0 < R₀) (hT : 1 ≤ T) {x : Site} (hx : x ∉ box ⌈R₀ * T⌉₊) : T ≤ ‖scaledSite R₀ x‖ ^ 2 := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hx
  obtain ⟨k, hk⟩ := hx
  have h1 : (⌈R₀ * T⌉₊ : ℤ) < |x k| := by
    by_contra h
    exact hk (abs_le.1 (not_lt.1 h))
  have h2 : (⌈R₀ * T⌉₊ : ℝ) < |(x k : ℝ)| := by exact_mod_cast h1
  have h3 : |(x k : ℝ)| ≤ siteNorm x := by
    rw [siteNorm_eq]
    refine Real.abs_le_sqrt ?_
    exact Finset.single_le_sum (f := fun k => (x k : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have h4 : T ≤ ‖scaledSite R₀ x‖ := by
    rw [Coupling.scaledSite_norm hR₀, le_div_iff₀ hR₀, mul_comm]
    exact (Nat.le_ceil _).trans (h2.le.trans h3)
  calc T ≤ T ^ 2 := le_self_pow₀ hT two_ne_zero
    _ ≤ _ := pow_le_pow_left₀ (zero_le_one.trans hT) h4 2

/-- `c ≤ G_{R₀}(0) ≤ C` and `χ_{R₀} ≥ c`, with constants that depend on `R₀` and `C_w`. -/
theorem exists_spin_bounds {R₀ : ℝ} (hR₀ : 1 ≤ R₀) (Cw : ℝ) : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ), IsFlowParam ε g lam →
    cutSusceptibility ε g lam R₀ < ⊤ → |runningMass ε g lam R₀ - 1| ≤ 1 / 10 →
    ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂runningProfile ε g lam R₀ ≤ ENNReal.ofReal Cw →
      c ≤ twoPoint (cutLaw ε g lam R₀ 0) 0 ∧ twoPoint (cutLaw ε g lam R₀ 0) 0 ≤ C ∧ c ≤ cutChi ε g lam R₀ := by
  have hR0 : 0 < R₀ := one_pos.trans_le hR₀
  obtain ⟨L, hL, hchi⟩ := FixedLength.exists_chi_bounds hR0
  set M := |Cw|
  have hM : 0 ≤ M := abs_nonneg _
  set T := 2 * M + 1 with hT
  have hT1 : 1 ≤ T := by linarith only [hT, hM]
  set B := box ⌈R₀ * T⌉₊
  have hN : (0 : ℝ) < B.card + 1 := by positivity
  have hL0 : 0 < L := one_pos.trans_le hL
  refine ⟨(2 * (B.card + 1) * L)⁻¹, by positivity, L, hL0, fun ε g lam hp hχ hy hm => ?_⟩
  obtain ⟨c1, c2⟩ := hchi ε g lam hp hy
  have hs := shapeSeries ε g lam R₀ hp hR0 hχ
  have hX := hs.chi_pos
  have hJ := FlowSeries.isInteractionKernel_cutKernel ⟨hp.1, hp.2.1.trans (by norm_num)⟩ lam hR0
  have hG0 := ReplicaWords.twoPoint_free_nonneg hp.2.2 hJ
  have hG1 : 0 ≤ twoPoint (cutLaw ε g lam R₀ 0) 0 := hG0 0
  have hG : twoPoint (cutLaw ε g lam R₀ 0) 0 ≤ cutChi ε g lam R₀ := by
    rw [cutChi, ReplicaWords.toReal_susceptibility hp.2.2 hJ]
    exact (ReplicaWords.summable_cut ⟨hp.1, hp.2.1.trans (by norm_num)⟩ hp.2.2 hR0 hχ).le_tsum 0 fun y _ => hG0 y
  rw [lintegral_runningProfile] at hm
  simp_rw [← ENNReal.ofReal_mul (hs.profile.1 _)] at hm
  obtain ⟨s1, s2⟩ := Coupling.sum_ofReal_le (fun x => mul_nonneg (hs.profile.1 x) (sq_nonneg _)) hM (hm.trans (ENNReal.ofReal_le_ofReal (le_abs_self Cw)))
  have h1 : HasSum (fun x => if x ∈ B then twoPoint (cutLaw ε g lam R₀ 0) 0 / cutChi ε g lam R₀ else 0) (B.card * (twoPoint (cutLaw ε g lam R₀ 0) 0 / cutChi ε g lam R₀)) := by
    have h : HasSum (fun x => if x ∈ B then twoPoint (cutLaw ε g lam R₀ 0) 0 / cutChi ε g lam R₀ else 0)
        (∑ x ∈ B, if x ∈ B then twoPoint (cutLaw ε g lam R₀ 0) 0 / cutChi ε g lam R₀ else 0) :=
      hasSum_sum_of_ne_finset_zero fun x hx => by simp only [hx, ite_false]
    rwa [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul] at h
  have hpt (x : Site) : profileWeight ε g lam R₀ x ≤ (if x ∈ B then twoPoint (cutLaw ε g lam R₀ 0) 0 / cutChi ε g lam R₀ else 0) +
      profileWeight ε g lam R₀ x * ‖scaledSite R₀ x‖ ^ 2 / T := by
    have hw : 0 ≤ profileWeight ε g lam R₀ x * ‖scaledSite R₀ x‖ ^ 2 / T := div_nonneg (mul_nonneg (hs.profile.1 x) (sq_nonneg _)) (by linarith only [hT1])
    by_cases hx : x ∈ B
    · simp only [hx, ite_true]
      have h := div_le_div_of_nonneg_right (twoPoint_le_zero hp hR0 x) hX.le
      rw [profileWeight] at hw ⊢
      linarith only [h, hw]
    · simp only [hx, ite_false, zero_add]
      rw [le_div_iff₀ (by linarith only [hT1])]
      exact mul_le_mul_of_nonneg_left (large_of_notMem hR0 hT1 hx) (hs.profile.1 x)
  have h2 := hasSum_le hpt hs.profile.2 (h1.add (s1.hasSum.div_const T))
  have h3 : (∑' x, profileWeight ε g lam R₀ x * ‖scaledSite R₀ x‖ ^ 2) / T ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith only [hT1])]
    linarith only [s2, hT, hM]
  have h4 : 1 / 2 ≤ B.card * (twoPoint (cutLaw ε g lam R₀ 0) 0 / cutChi ε g lam R₀) := by linarith only [h2, h3]
  rw [← mul_div_assoc, le_div_iff₀ hX] at h4
  have hc : (2 * (B.card + 1) * L)⁻¹ = L⁻¹ / (2 * (B.card + 1)) := by
    rw [mul_inv, div_eq_mul_inv, mul_comm]
  refine ⟨?_, hG.trans c2, ?_⟩
  · rw [hc, div_le_iff₀ (by positivity)]
    linarith only [h4, c1, hG1]
  · refine le_trans ?_ c1
    rw [hc]
    exact div_le_self (by positivity) (by linarith only [(Nat.cast_nonneg B.card : (0 : ℝ) ≤ B.card)])

/-! ### The Ising model with `b ≤ 0` -/

private theorem boxLaw_eq_dirac {b : ℝ} (hb : b ≤ 0) (J : Site → ℝ) (Λ : Finset Site) : boxLaw ⊤ b J Λ 0 = Measure.dirac 0 := by
  have h1 : ∀ᵐ φ ∂ferroLaw ⊤ b (kernelMatrix J Λ) (fun x : Λ => (0 : Field) x), φ = 0 := by
    have h2 (x : Λ) : ∀ᵐ φ ∂ferroRef ⊤ b Λ, φ x = 0 := by
      refine (Measure.quasiMeasurePreserving_eval (fun _ : Λ => singleSpin ⊤ b) x).ae (p := fun t => t = 0) ?_
      rw [singleSpin_top, Real.sqrt_eq_zero_of_nonpos hb, neg_zero, ae_add_measure_iff]
      exact ⟨by rw [ae_dirac_eq]; rfl, by rw [ae_dirac_eq]; rfl⟩
    have h3 : ∀ᵐ φ ∂ferroRef ⊤ b Λ, φ = 0 := (eventually_all.2 h2).mono fun φ h => funext h
    rw [ferroLaw, ferroMeasure_eq]
    exact Measure.ae_smul_measure ((withDensity_absolutelyContinuous _ _).ae_le h3) _
  have : IsProbabilityMeasure (ferroLaw ⊤ b (kernelMatrix J Λ) fun x : Λ => (0 : Field) x) := isProbabilityMeasure_ferroLaw ENNReal.zero_lt_top _ _ _
  have h4 : extendZero Λ =ᵐ[ferroLaw ⊤ b (kernelMatrix J Λ) fun x : Λ => (0 : Field) x] fun _ => 0 := h1.mono fun φ h => by
    funext x
    simp [h, extendZero]
  rw [boxLaw, finiteLaw, Measure.map_congr h4, Measure.map_const, measure_univ, one_smul]

/-- A law of the Ising model in the strip has `b = -λ > 0`. -/
theorem neg_of_strip {δ : ℝ} (hδ : δ < 1) (h : |runningMass ε ⊤ lam R - 1| ≤ δ) : lam < 0 := by
  by_contra hl
  have hb : -lam ≤ 0 := neg_nonpos.2 (not_lt.1 hl)
  have h1 : boxLawFinite ⊤ (-lam) (interactionKernel ε lam (cutKernel ε R)) 0 = fun _ => ⟨Measure.dirac 0, inferInstance⟩ :=
    funext fun n => Subtype.ext (boxLaw_eq_dirac hb _ _)
  have h2 : cutLaw ε ⊤ lam R 0 = Measure.dirac 0 := by
    have h3 := freeState_eq_of_tendsto (g := ⊤) (b := -lam) (J := interactionKernel ε lam (cutKernel ε R)) (h := 0) (ν := ⟨Measure.dirac 0, inferInstance⟩) (by
      rw [h1]
      exact tendsto_const_nhds)
    exact h3
  have h3 : cutChi ε ⊤ lam R = 0 := by
    have h4 (x : Site) : twoPoint (cutLaw ε ⊤ lam R 0) x = 0 := by
      rw [h2, twoPoint, integral_dirac]
      simp
    simp [cutChi, susceptibility, h4]
  rw [runningMass, h3, mul_zero, zero_sub, abs_neg, abs_one] at h
  linarith only [h, hδ]

end Phi44Eps.Proofs.MassDerivative
