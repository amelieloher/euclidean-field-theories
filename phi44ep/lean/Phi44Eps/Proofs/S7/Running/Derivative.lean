module

public import Phi44Eps.Statements.S7.FlowStatements
public import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.Limits.Parameters
import Phi44Eps.Proofs.S7.Flow.Proof
import Phi44Eps.Proofs.S7.Series.Proof
import Phi44Eps.Proofs.S7.Series.Shape
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The derivative of the sum of the cumulants in the length

Paper `paper/phi44eps.tex`, line 1752. The equation in `R` of Proposition 7.1 is summed over `x₂,…,x_{2n}`. By `FlowEquation.partSeries` with `Q = 0` one convergent series bounds the derivatives of all terms
for the lengths in `[R/2,R₁]`, where `R₁ > R` still has a finite susceptibility. So the sum can be differentiated term by term.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FlowRunning

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

private theorem chiTop_ofReal (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) {R : ℝ} (hR : 0 < R) : chiTop ε g lam (ENNReal.ofReal R) = cutSusceptibility ε g lam R := by
  simp only [chiTop, cutKernelTop, ENNReal.ofReal_ne_top, ite_false, ENNReal.toReal_ofReal hR.le]

/-- A slightly larger length still has a finite susceptibility (line 1056). -/
private theorem exists_larger_length (h : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    ∃ R₁ > R, cutSusceptibility ε g lam R₁ < ⊤ := by
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h.1, h.2.1.trans (by norm_num)⟩
  have hpos : ∀ᶠ r in 𝓝 R, 0 < r := lt_mem_nhds hR
  have hp : ParamsConverge (𝓝 R) (fun _ => ε) (fun _ => g) (fun _ => lam) ENNReal.ofReal ε g lam (ENNReal.ofReal R) := by
    refine ⟨hpos.mono fun r hr => ⟨hε, h.2.2, ENNReal.ofReal_pos.2 hr⟩, ⟨hε, h.2.2, ENNReal.ofReal_pos.2 hR⟩, tendsto_const_nhds, tendsto_const_nhds,
      ENNReal.continuous_ofReal.tendsto R, fun _ => tendsto_const_nhds, fun hg => ?_⟩
    simp only [hg, ite_true]
    exact tendsto_const_nhds
  have hχ' : chiTop ε g lam (ENNReal.ofReal R) < ⊤ := (chiTop_ofReal ε g lam hR).trans_lt hχ
  have hlim : Tendsto (fun r => chiTop ε g lam (ENNReal.ofReal r)) (𝓝 R) (𝓝 (chiTop ε g lam (ENNReal.ofReal R))) :=
    ((freeLawLimitsParameters ε g lam (ENNReal.ofReal R) hχ').1 ℝ (𝓝 R) _ _ _ _ hp).2.2.1.2.1
  have hev : ∀ᶠ r in 𝓝 R, cutSusceptibility ε g lam r < ⊤ := by
    filter_upwards [hlim.eventually (gt_mem_nhds hχ'), hpos] with r h1 h2
    exact (chiTop_ofReal ε g lam h2).symm.trans_lt h1
  obtain ⟨R₁, h1, h2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Ioi R ∈ 𝓝[>] R)).exists
  exact ⟨R₁, h2, h1⟩

theorem one_le_weight {c : ℝ} (hc : 0 ≤ c) {m : ℕ} (x : Fin m → Site) : 1 ≤ Real.exp (c * familyNorm x) :=
  Real.one_le_exp (mul_nonneg hc (Real.iSup_nonneg fun _ => FiniteSet.siteNorm_nonneg _))

/-- The sums over `x₂,…,x_{2n}`, `a`, `b` converge. -/
theorem summable_sums (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) {n : ℕ} (hn : 1 ≤ n) :
    (Summable fun x : PinnedFamily Site (2 * n) => signedCumulant (cutLaw ε g lam R 0) x.1) ∧
    (Summable fun t : PinnedFamily Site (2 * n) × Site × Site => smoothingKernel R (t.2.1 - t.2.2) * insertionPairs (cutLaw ε g lam R 0) t.1.1 t.2.1 t.2.2) ∧
    Summable fun t : PinnedFamily Site (2 * n) × Site × Site =>
      smoothingKernel R (t.2.1 - t.2.2) * signedCumulant (cutLaw ε g lam R 0) (attachSite (attachSite t.1.1 t.2.1) t.2.2) := by
  have hs := shapeSeries ε g lam R hp hR hχ
  have h2 : Even (Fintype.card (Fin (2 * n))) := by simp
  obtain ⟨c₁, hc₁, h₁⟩ := (hs.shape n hn).2
  obtain ⟨c₂, hc₂, h₂⟩ := hs.join n hn
  obtain ⟨c₃, hc₃, h₃⟩ := hs.contact n hn
  have hV (x : PinnedFamily Site (2 * n)) := (hs.shape n hn).1 x.1
  have hP (t : PinnedFamily Site (2 * n) × Site × Site) :=
    mul_nonneg (smoothingKernel_nonneg R (t.2.1 - t.2.2)) (insertionPairs_nonneg hp hR h2 t.1.1 t.2.1 t.2.2)
  have hC (t : PinnedFamily Site (2 * n) × Site × Site) := mul_nonneg (smoothingKernel_nonneg R (t.2.1 - t.2.2))
    (cumulant_nonneg hp hR (Option (Option (Fin (2 * n)))) (by simp [Nat.even_add_one]) (by simp) (attachSite (attachSite t.1.1 t.2.1) t.2.2))
  exact ⟨.of_nonneg_of_le hV (fun x => le_mul_of_one_le_right (hV x) (one_le_weight hc₁.le _)) h₁,
    .of_nonneg_of_le hP (fun t => le_mul_of_one_le_right (hP t) (one_le_weight hc₂.le _)) h₂,
    .of_nonneg_of_le hC (fun t => le_mul_of_one_le_right (hC t) (one_le_weight hc₃.le _)) h₃⟩

/-- **The equation in `R` of Proposition 7.1, summed over `x₂,…,x_{2n}`.** -/
theorem hasDerivAt_cumulantSum (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) {n : ℕ} (hn : 1 ≤ n) :
    HasDerivAt (cumulantSum ε g lam n) (R⁻¹ * (1 / 2 * (alphaExp ε * cutMass ε R * (pairSum ε g lam n R - loopSum ε g lam R n)))) R := by
  obtain ⟨R₁, hR₁, hχ₁⟩ := exists_larger_length hp hR hχ
  have hw : IsFlowWindow ε g lam (fun _ => 0) R₁ 0 := ⟨hp, ⟨fun _ => le_rfl, fun _ => rfl, summable_zero⟩, hR.trans hR₁, hχ₁, le_rfl, by simp⟩
  have hR2 : 0 < R / 2 := half_pos hR
  obtain ⟨c, hc, -, M, hM, hb⟩ := flowEquationSeries ε g lam _ R₁ 0 hw (R / 2) ⟨hR2, by linarith⟩ n hn
  let D (x : PinnedFamily Site (2 * n)) (r : ℝ) : ℝ := r⁻¹ * insertionDeriv (fun a b => flowKernel ε r (a - b)) (cutLaw ε g lam r 0) x.1
  have hd (x : PinnedFamily Site (2 * n)) (r : ℝ) (hr : r ∈ Set.Ioo (R / 2) R₁) : HasDerivAt (fun r => signedCumulant (cutLaw ε g lam r 0) x.1) (D x r) r := by
    have h1 := ((flowEquationInsertion ε g lam _ R₁ 0 hw r ⟨hR2.trans hr.1, hr.2.le⟩ 0 ⟨le_rfl, le_rfl⟩).2 n hn x.1).2.2
    simp only [insertedLaw_zero] at h1
    exact h1.hasDerivAt (Ioc_mem_nhds (hR2.trans hr.1) hr.2)
  have hbound (x : PinnedFamily Site (2 * n)) (r : ℝ) (hr : r ∈ Set.Ioo (R / 2) R₁) : ‖D x r‖ ≤ (R / 2)⁻¹ * (1 / 2 * ∑' p : Site × Site, M (x, p)) := by
    have hr0 := hR2.trans hr.1
    have h1 : ‖∑' p : Site × Site, flowKernel ε r (p.1 - p.2) *
        (insertionPairs (cutLaw ε g lam r 0) x.1 p.1 p.2 - signedCumulant (cutLaw ε g lam r 0) (attachSite (attachSite x.1 p.1) p.2))‖ ≤ ∑' p : Site × Site, M (x, p) := by
      refine tsum_of_norm_bounded (hM.prod_factor x).hasSum fun p => ?_
      have h2 := hb r ⟨hr.1.le, hr.2.le⟩ 0 ⟨le_rfl, le_rfl⟩ _ (Or.inr rfl) x p.1 p.2
      simp only [insertedLaw_zero] at h2
      refine le_trans ?_ h2
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)).trans (le_mul_of_one_le_right (by positivity) (one_le_weight hc _))
    simp only [D, insertionDeriv]
    rw [norm_mul, norm_mul, norm_inv, Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact mul_le_mul (inv_anti₀ hR2 hr.1.le) (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity) (by positivity)
  obtain ⟨hs1, hs2, hs3⟩ := summable_sums hp hR hχ hn
  have hmem : R ∈ Set.Ioo (R / 2) R₁ := ⟨by linarith, hR₁⟩
  have h := hasDerivAt_tsum_of_isPreconnected ((hM.prod.mul_left (1 / 2)).mul_left (R / 2)⁻¹) isOpen_Ioo isPreconnected_Ioo hd hbound hmem hs1 hmem
  refine h.congr_deriv ?_
  have h3 (x : PinnedFamily Site (2 * n)) : D x R = R⁻¹ * (1 / 2 * (alphaExp ε * cutMass ε R * ∑' p : Site × Site,
      (smoothingKernel R (p.1 - p.2) * insertionPairs (cutLaw ε g lam R 0) x.1 p.1 p.2 -
        smoothingKernel R (p.1 - p.2) * signedCumulant (cutLaw ε g lam R 0) (attachSite (attachSite x.1 p.1) p.2)))) := by
    simp only [D, insertionDeriv]
    rw [← tsum_mul_left (a := alphaExp ε * cutMass ε R)]
    refine congrArg (fun s => R⁻¹ * (1 / 2 * s)) (tsum_congr fun p => ?_)
    rw [flowKernel]
    ring
  simp only [h3, tsum_mul_left]
  rw [pairSum, loopSum, ← hs2.tsum_sub hs3, (hs2.sub hs3).tsum_prod]

end Phi44Eps.Proofs.FlowRunning
