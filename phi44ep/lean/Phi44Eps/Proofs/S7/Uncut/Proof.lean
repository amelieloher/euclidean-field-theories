module

public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.S5.Limits.Monotone
import Phi44Eps.Proofs.S5.UniformLimit.Susceptibility
import Phi44Eps.Proofs.S7.Running.Proof
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Lemma 7.2: susceptibility without cutoff

Paper `paper/phi44eps.tex`, lines 1771–1782. The reciprocal susceptibility minus the
removed mass increases wherever the cutoff susceptibility is finite. Continuity in
`[0,∞]` extends the resulting uniform bound to all lengths and to the uncut law.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace FlowUncut

variable {ε : ℝ} {g : ℝ≥0∞} {lam R r : ℝ}

/-- The nonnegative derivative in line 1777, using the removed mass from line 179. -/
private theorem hasDerivAt_inverseChi_sub_mass (hp : IsFlowParam ε g lam) (hr : 0 < r)
    (hχ : cutSusceptibility ε g lam r < ⊤) :
    HasDerivAt (fun s => (cutChi ε g lam s)⁻¹ - cutMass ε s)
      (r⁻¹ * massLoop ε g lam r / cutChi ε g lam r) r := by
  obtain ⟨hs, -, -, -, hχ', -, -⟩ := runningEquations ε g lam r hp hr hχ
  have hd : HasDerivAt (cutMass ε) (r⁻¹ * (-alphaExp ε * cutMass ε r)) r := by
    refine ((Real.hasDerivAt_rpow_const (p := -alphaExp ε) (Or.inl hr.ne')).div_const _).congr_deriv ?_
    rw [cutMass, Real.rpow_sub_one hr.ne']
    ring
  refine ((hχ'.inv hs.chi_pos.ne').sub hd).congr_deriv ?_
  rw [runningMass]
  field_simp [hs.chi_pos.ne']
  ring

/-- The integrated bound of line 1779 at a finite-susceptibility endpoint. -/
private theorem bound_at_finite (hp : IsFlowParam ε g lam) (hR : 0 < R) (hRr : R ≤ r)
    (hχr : cutSusceptibility ε g lam r < ⊤) (hy : runningMass ε g lam R < 1)
    (hmono : MonotoneOn (cutSusceptibility ε g lam) (Ioi 0)) :
    cutSusceptibility ε g lam r ≤ ENNReal.ofReal (cutChi ε g lam R / (1 - runningMass ε g lam R)) := by
  have hr : 0 < r := hR.trans_le hRr
  have hpos (s : ℝ) (hs : s ∈ Icc R r) : 0 < s := hR.trans_le hs.1
  have hfin (s : ℝ) (hs : s ∈ Icc R r) : cutSusceptibility ε g lam s < ⊤ :=
    (hmono (hpos s hs) hr hs.2).trans_lt hχr
  have hχRpos := (runningEquations ε g lam R hp hR (hfin R ⟨le_rfl, hRr⟩)).1.chi_pos
  have hχrpos := (runningEquations ε g lam r hp hr hχr).1.chi_pos
  have hD (s : ℝ) (hs : s ∈ Icc R r) := hasDerivAt_inverseChi_sub_mass hp (hpos s hs) (hfin s hs)
  have hm : MonotoneOn (fun s => (cutChi ε g lam s)⁻¹ - cutMass ε s) (Icc R r) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc R r)
      (fun s hs => (hD s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hD s (interior_subset hs)).hasDerivWithinAt) (fun s hs => by
        have hs' := interior_subset hs
        obtain ⟨hshape, hloop, -⟩ := runningEquations ε g lam s hp (hpos s hs') (hfin s hs')
        exact div_nonneg (mul_nonneg (inv_nonneg.mpr (hpos s hs').le) hloop) hshape.chi_pos.le)
  have hi := hm (left_mem_Icc.mpr hRr) (right_mem_Icc.mpr hRr) hRr
  have hd : 0 ≤ cutMass ε r := by
    rw [cutMass]
    exact div_nonneg (Real.rpow_nonneg hr.le _) (Real.Gamma_pos_of_pos (by
      unfold alphaExp
      linarith only [hp.2.1])).le
  have heq : (1 - runningMass ε g lam R) / cutChi ε g lam R = (cutChi ε g lam R)⁻¹ - cutMass ε R := by
    rw [runningMass]
    field_simp [hχRpos.ne']
  have hinv : (1 - runningMass ε g lam R) / cutChi ε g lam R ≤ (cutChi ε g lam r)⁻¹ := by
    rw [heq]
    exact hi.trans (sub_le_self _ hd)
  have hle : cutChi ε g lam r ≤ cutChi ε g lam R / (1 - runningMass ε g lam R) := by
    rw [← inv_div]
    exact (le_inv_comm₀ hχrpos (div_pos (sub_pos.mpr hy) hχRpos)).2 hinv
  simpa only [cutChi, ENNReal.ofReal_toReal hχr.ne] using ENNReal.ofReal_le_ofReal hle

/-- At fixed model parameters the extended susceptibility increases with the length. -/
private theorem cutoff_susceptibility_monotone (hp : IsFlowParam ε g lam) (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) :
    MonotoneOn (cutSusceptibility ε g lam) (Ioi 0) := by
  intro a ha b hb hab
  have ha' := ENNReal.ofReal_pos.2 ha
  have hb' := ENNReal.ofReal_pos.2 hb
  have h := freeLawLimitsMonotone ε hε g lam _ hp.2.2 hb'
  have hle := (h.2.2.2.2 _ lam ha' (ENNReal.ofReal_le_ofReal hab) le_rfl hp.2.2).1
  rwa [chiTop_ofReal ε g lam ha, chiTop_ofReal ε g lam hb] at hle

/-- Continuity at every positive extended length, including `∞`. -/
private theorem continuousOn_extended_susceptibility (hp : IsFlowParam ε g lam) (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) :
    ContinuousOn (chiTop ε g lam) (Ioi 0) := by
  intro s hs
  let l := 𝓝[Ioi (0 : ℝ≥0∞)] s
  have hpos : ∀ᶠ t in l, 0 < t := eventually_mem_nhdsWithin
  have hlam : Tendsto (fun _ : ℝ≥0∞ => lam) l (𝓝 lam) := tendsto_const_nhds
  have hparams : ParamsConverge l (fun _ => ε) (fun _ => g) (fun _ => lam) id ε g lam s := by
    refine ⟨hpos.mono (fun _ ht => ⟨hε, hp.2.2, ht⟩), ⟨hε, hp.2.2, hs⟩,
      tendsto_const_nhds, tendsto_const_nhds, nhdsWithin_le_nhds, fun _ => hlam, fun hg => ?_⟩
    simpa only [hg, ite_true] using hlam
  exact (susceptibilityContinuous.1 ε g lam s ℝ≥0∞ l _ _ _ _ hparams).1

/-- Continuity at finite positive real lengths. -/
private theorem continuousOn_cutoff_susceptibility (hcont : ContinuousOn (chiTop ε g lam) (Ioi 0)) :
    ContinuousOn (cutSusceptibility ε g lam) (Ioi 0) := by
  have hmap : MapsTo ENNReal.ofReal (Ioi 0) (Ioi 0) := fun _ hs => ENNReal.ofReal_pos.2 hs
  exact (hcont.comp ENNReal.continuous_ofReal.continuousOn hmap).congr
    (fun s hs => (chiTop_ofReal ε g lam hs).symm)

/-- Continuity at the uncut length gives convergence as the real length grows. -/
private theorem cutoff_susceptibility_tendsto (hcont : ContinuousOn (chiTop ε g lam) (Ioi 0)) :
    Tendsto (cutSusceptibility ε g lam) atTop (𝓝 (chiTop ε g lam ⊤)) := by
  have hev : ∀ᶠ s in (atTop : Filter ℝ), 0 < s := eventually_gt_atTop 0
  have hlen : Tendsto ENNReal.ofReal atTop (𝓝[Ioi 0] ⊤) :=
    tendsto_nhdsWithin_iff.2 ⟨ENNReal.tendsto_ofReal_atTop, hev.mono fun _ hs => ENNReal.ofReal_pos.2 hs⟩
  exact ((hcont ⊤ ENNReal.zero_lt_top).tendsto.comp hlen).congr' (hev.mono fun s hs => chiTop_ofReal ε g lam hs)

/-- Continuation at line 1781. A finite intermediate value above the bound would contradict
the estimate at the length attaining it. -/
private theorem bound_at_all_lengths (hp : IsFlowParam ε g lam) (hR : 0 < R)
    (hχR : cutSusceptibility ε g lam R < ⊤) (hy : runningMass ε g lam R < 1)
    (hmono : MonotoneOn (cutSusceptibility ε g lam) (Ioi 0))
    (hcont : ContinuousOn (cutSusceptibility ε g lam) (Ioi 0)) (hr : R ≤ r) :
    cutSusceptibility ε g lam r ≤ ENNReal.ofReal (cutChi ε g lam R / (1 - runningMass ε g lam R)) := by
  by_cases hfin : cutSusceptibility ε g lam r < ⊤
  · exact bound_at_finite hp hR hr hfin hy hmono
  · let bound := cutChi ε g lam R / (1 - runningMass ε g lam R)
    have hb : 0 < bound := div_pos (runningEquations ε g lam R hp hR hχR).1.chi_pos (sub_pos.mpr hy)
    have hgap : ENNReal.ofReal bound < ENNReal.ofReal (bound + 1) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_one bound)
    have htop : cutSusceptibility ε g lam r = ⊤ := top_unique (le_of_not_gt hfin)
    have hmid : ENNReal.ofReal (bound + 1) ∈ Icc (cutSusceptibility ε g lam R) (cutSusceptibility ε g lam r) := by
      refine ⟨(bound_at_finite hp hR le_rfl hχR hy hmono).trans hgap.le, ?_⟩
      rw [htop]
      exact le_top
    have hc : ContinuousOn (cutSusceptibility ε g lam) (Icc R r) := hcont.mono fun _ hx => hR.trans_le hx.1
    obtain ⟨t, ht, hvalue⟩ := intermediate_value_Icc hr hc hmid
    have htfin : cutSusceptibility ε g lam t < ⊤ := hvalue.trans_lt ENNReal.ofReal_lt_top
    have h := bound_at_finite hp hR ht.1 htfin hy hmono
    rw [hvalue] at h
    exact (hgap.not_ge h).elim

end FlowUncut

open FlowUncut

/-- **Lemma 7.2** (`l.flow.uncut`, line 1771). -/
theorem uncutSusceptibility : Phi44Eps.UncutSusceptibility.Stmt := by
  intro ε g lam R hp hR hχR hy
  have hε : ε ∈ Icc (0 : ℝ) (1 / 5) := ⟨hp.1, hp.2.1.trans (by norm_num)⟩
  have huncut := freeLawLimitsMonotone ε hε g lam ⊤ hp.2.2 ENNReal.zero_lt_top
  refine ⟨?_, ?_, ?_⟩
  · simpa only [CutLawTopExists, cutKernelTop, ite_true] using huncut.1
  · have h := (huncut.2.2.2.2 (ENNReal.ofReal R) lam (ENNReal.ofReal_pos.2 hR) le_top le_rfl hp.2.2).1
    rwa [chiTop_ofReal ε g lam hR, chiTop_top] at h
  · have hcont := continuousOn_extended_susceptibility hp hε
    have hall (r : ℝ) := bound_at_all_lengths (r := r) hp hR hχR hy (cutoff_susceptibility_monotone hp hε)
      (continuousOn_cutoff_susceptibility hcont)
    rw [← chiTop_top]
    exact le_of_tendsto (cutoff_susceptibility_tendsto hcont) ((eventually_ge_atTop R).mono fun r hs => hall r hs)

end Phi44Eps.Proofs
