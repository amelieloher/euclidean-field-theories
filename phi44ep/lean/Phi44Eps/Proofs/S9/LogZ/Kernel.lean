module

public import Phi44Eps.Statements.S9.Forms
import Phi44Eps.Proofs.Foundations.Kernels.Cut
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S5.Limits.Parameters
import Phi44Eps.Proofs.S5.SourceLimit.Decay
import Phi44Eps.Proofs.S5.SourceLimit.Main
import Phi44Eps.Proofs.S5.Sources.KernelMoments
public import Phi44Eps.Proofs.S9.LogZ.Box

/-!
# The parameters in a compact interval of lengths

Paper `paper/phi44eps.tex`, lines 1056 and 3171. Around a length `R` with `χ_R < ∞` there is a compact interval of lengths on which the two-point functions at zero source decay exponentially with the same
constants. On it the kernels `R⁻¹ Q_R`, `Q_R = α d_R K_R`, have a common exponential bound, and the laws `E_{R,h}` are continuous in `R`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LogZ

/-- The derivative of the interaction kernel in the length: `R⁻¹ Q_R`. -/
@[expose] noncomputable def rateKernel (ε r : ℝ) (z : Site) : ℝ := r⁻¹ * flowKernel ε r z

theorem hasDerivAt_interactionKernel {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {r : ℝ} (hr : 0 < r) (z : Site) :
    HasDerivAt (fun r => interactionKernel ε lam (cutKernel ε r) z) (rateKernel ε r z) r := by
  have h := ((cutKernelMass ε hε.1 (by linarith [hε.2]) r hr).2.2 z).const_add (kineticKernel ε z + if z = 0 then lam else 0)
  have h2 : rateKernel ε r z = -(-(alphaExp ε * cutMass ε r * smoothingKernel r z) / r) := by
    simp only [rateKernel, flowKernel]
    ring
  rw [h2]
  exact h.neg

private theorem continuousOn_cutMass (ε : ℝ) : ContinuousOn (cutMass ε) (Set.Ioi 0) := by
  unfold cutMass
  exact (continuousOn_id.rpow_const fun u hu => Or.inl (ne_of_gt hu)).div_const _

theorem continuousAt_rateKernel (ε : ℝ) {r : ℝ} (hr : 0 < r) (z : Site) : ContinuousAt (fun r => rateKernel ε r z) r := by
  have h1 := (continuousOn_cutMass ε).continuousAt (Ioi_mem_nhds hr)
  have h2 : Continuous fun r => smoothingKernel r z := (Kernels.continuous_heatKernel z).comp (continuous_pow 2)
  exact (continuousAt_inv₀ hr.ne').mul ((continuousAt_const.mul h1).mul h2.continuousAt)

private theorem abs_heatKernel_le {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 < u → u ≤ b → ∀ x : Site, |heatKernel (u ^ 2) x| ≤ C * Real.exp (-(1 / (b + 1) * siteNorm x)) := by
  obtain ⟨C, hC⟩ := heatKernelBounds.1 0 1 one_pos
  refine ⟨|C| + Real.exp (6 * Real.exp 1), by positivity, fun u hu hub x => ?_⟩
  have hx : 0 ≤ siteNorm x := norm_nonneg _
  have hb1 : 0 < b + 1 := by linarith
  rcases le_total 1 u with h | h
  · have h1 := hC (u ^ 2) (one_le_pow₀ h) x [] rfl
    rw [Real.sqrt_sq hu.le, one_mul] at h1
    refine (h1.trans ?_ : |heatKernel (u ^ 2) x| ≤ |C| * Real.exp (-(1 / (b + 1) * siteNorm x))).trans (by gcongr; linarith [Real.exp_pos (6 * Real.exp 1)])
    have h2 : (u ^ 2) ^ (-((3 + ((0 : ℕ) : ℝ)) / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ h) (by norm_num)
    have h3 : 1 / (b + 1) * siteNorm x ≤ siteNorm x / u := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left hx hu (by linarith)
    refine mul_le_mul ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans (mul_le_of_le_one_right (abs_nonneg C) h2))
      (Real.exp_le_exp.2 (by linarith)) (by positivity) (abs_nonneg C)
  · have hu1 : u ^ 2 ≤ 1 := pow_le_one₀ hu.le h
    have h1 := heatKernelBounds.2.2 (u ^ 2) (by positivity) hu1 x
    rw [abs_of_nonneg (Kernels.heatKernel_nonneg (by positivity) x)]
    set n := siteOneNorm x
    have h2 := Real.pow_div_factorial_le_exp (6 * Real.exp 1) (by positivity) n
    have h3 : (6 * u ^ 2) ^ n / n.factorial ≤ Real.exp (6 * Real.exp 1) * Real.exp (-(n : ℝ)) := by
      calc _ ≤ (6 : ℝ) ^ n / n.factorial := by gcongr; linarith
        _ = (6 * Real.exp 1) ^ n / n.factorial * Real.exp (-(n : ℝ)) := by
            rw [mul_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg]
            field_simp
        _ ≤ _ := by gcongr
    refine (h1.trans h3).trans ?_
    have h4 : 1 / (b + 1) * siteNorm x ≤ n := by
      refine le_trans ?_ (KernelBounds.siteNorm_le_siteOneNorm x)
      rw [one_div_mul_eq_div]
      exact div_le_self hx (by linarith)
    exact mul_le_mul (by linarith [abs_nonneg C]) (Real.exp_le_exp.2 (by linarith)) (by positivity) (by positivity)

/-- The kernels `R⁻¹ Q_R` have a common exponential bound for `R` in a compact interval. -/
theorem exists_rateKernel_le (ε : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ k > (0 : ℝ), ∃ A : ℝ, 0 ≤ A ∧ ∀ u ∈ Set.Icc a b, ∀ x : Site, |rateKernel ε u x| ≤ A * Real.exp (-(k * siteNorm x)) := by
  have hb := ha.trans_le hab
  obtain ⟨C, hC, h⟩ := abs_heatKernel_le hb
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun u => u⁻¹ * (alphaExp ε * cutMass ε u))
    (((continuousOn_inv₀.mono fun u (hu : u ∈ Set.Icc a b) => (ha.trans_le hu.1).ne')).mul
      (continuousOn_const.mul ((continuousOn_cutMass ε).mono fun u hu => ha.trans_le hu.1)))
  refine ⟨1 / (b + 1), by positivity, |A| * C, by positivity, fun u hu x => ?_⟩
  have e : rateKernel ε u x = u⁻¹ * (alphaExp ε * cutMass ε u) * heatKernel (u ^ 2) x := by
    rw [rateKernel, flowKernel, smoothingKernel]
    ring
  rw [e, abs_mul, mul_assoc]
  exact mul_le_mul ((hA u hu).trans (le_abs_self A)) (h u (ha.trans_le hu.1) hu.2 x) (abs_nonneg _) (abs_nonneg A)

/-! ### The laws near a length -/

section Law

variable {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

private theorem paramsConverge (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) {r : ℝ} (hr : 0 < r) :
    ParamsConverge (𝓝 r) (fun _ => ε) (fun _ => g) (fun _ => lam) ENNReal.ofReal ε g lam (ENNReal.ofReal r) := by
  refine ⟨(lt_mem_nhds hr).mono fun s hs => ⟨hε, hgb, ENNReal.ofReal_pos.2 hs⟩, ⟨hε, hgb, ENNReal.ofReal_pos.2 hr⟩, tendsto_const_nhds, tendsto_const_nhds,
    ENNReal.continuous_ofReal.tendsto r, fun _ => tendsto_const_nhds, fun hg => ?_⟩
  simp only [hg, ite_true]
  exact tendsto_const_nhds

/-- The laws `E_{R,h}` are continuous in the length. -/
theorem convergesLocally_length (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) {r : ℝ} (hr : 0 < r) (hχ : cutSusceptibility ε g lam r < ⊤)
    {h : Field} (hh : IsSource h) : ConvergesLocally (fun s => cutLaw ε g lam s h) (𝓝 r) (cutLaw ε g lam r h) := by
  obtain ⟨a, ha⟩ := hh
  intro s F hF hb
  have key := sourcedLawsConverge ε g lam (ENNReal.ofReal r) ENNReal.ofReal_lt_top ((chiTop_ofReal ε g lam hr).trans_lt hχ) ℝ (𝓝 r) _ _ _ _
    (paramsConverge hε hgb hr) a 1 s F hF hb
  rw [← cutLawTop_ofReal ε g lam hr]
  have hpos : ∀ᶠ u in 𝓝 r, 0 < u := lt_mem_nhds hr
  refine ⟨(key.1 h ha).2, ?_, Metric.tendsto_nhds.2 fun η hη => ?_⟩
  · filter_upwards [(key.2 1 one_pos).1, hpos] with u hu hu0
    rw [← cutLawTop_ofReal ε g lam hu0]
    exact (hu h ha).1
  · filter_upwards [(key.2 (η / 2) (half_pos hη)).1, hpos] with u hu hu0
    rw [← cutLawTop_ofReal ε g lam hu0, Real.dist_eq]
    exact (hu h ha).2.trans_lt (half_lt_self hη)

/-- **A compact interval of lengths around `R`** on which the susceptibility is finite and the two-point functions decay with the same constants. -/
theorem exists_interval (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) {R : ℝ} (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    ∃ u v : ℝ, 0 < u ∧ u < R ∧ R < v ∧ ∃ c > (0 : ℝ), ∃ D : ℝ, 0 ≤ D ∧ ∀ r ∈ Set.Icc u v,
      cutSusceptibility ε g lam r < ⊤ ∧ KernelDecay g (-lam) (interactionKernel ε lam (cutKernel ε r)) c D := by
  have hχ' : chiTop ε g lam (ENNReal.ofReal R) < ⊤ := (chiTop_ofReal ε g lam hR).trans_lt hχ
  set X := (chiTop ε g lam (ENNReal.ofReal R)).toReal + 1 with hX
  have hχX : chiTop ε g lam (ENNReal.ofReal R) < ENNReal.ofReal X := (ENNReal.lt_ofReal_iff_toReal_lt hχ'.ne).2 (lt_add_one _)
  have hlim : Tendsto (fun r => chiTop ε g lam (ENNReal.ofReal r)) (𝓝 R) (𝓝 (chiTop ε g lam (ENNReal.ofReal R))) :=
    ((freeLawLimitsParameters ε g lam (ENNReal.ofReal R) hχ').1 ℝ (𝓝 R) _ _ _ _ (paramsConverge hε hgb hR)).2.2.1.2.1
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 ((hlim.eventually_le_const hχX).and (lt_mem_nhds hR))
  obtain ⟨c, hc, D, hD, _, H⟩ := SourceLimit.exists_pairMoment_decay (R + δ / 2) X
  have hin {r : ℝ} (hr : r ∈ Set.Icc (R - δ / 2) (R + δ / 2)) : dist r R < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2]
  refine ⟨R - δ / 2, R + δ / 2, (hball (hin ⟨le_rfl, by linarith⟩)).2, by linarith, by linarith, c, hc, D, hD, fun r hr => ?_⟩
  obtain ⟨h1, hr0⟩ := hball (hin hr)
  have hr0' := ENNReal.ofReal_pos.2 hr0
  have eK : cutKernelTop ε (ENNReal.ofReal r) = cutKernel ε r := by simp [cutKernelTop, ENNReal.toReal_ofReal hr0.le]
  have hJ := Sources.isInteractionKernel_cut hε lam hr0'
  have h2 := (H ε hε g lam (ENNReal.ofReal r) hgb hr0' ENNReal.ofReal_lt_top ((ENNReal.toReal_ofReal hr0.le).trans_le hr.2) h1).1
  rw [cutLawTop_ofReal ε g lam hr0] at h2
  rw [eK] at hJ
  exact ⟨(chiTop_ofReal ε g lam hr0).symm.trans_lt (h1.trans_lt ENNReal.ofReal_lt_top), hgb, hJ, h2⟩

end Law

end Phi44Eps.Proofs.LogZ
