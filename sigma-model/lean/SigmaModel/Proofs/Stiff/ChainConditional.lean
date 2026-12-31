module
public import SigmaModel.Statements.Stiff.Construction
public import SigmaModel.Statements.Hist.Symmetry
public import SigmaModel.Statements.Hist.Law
public import SigmaModel.Statements.Hist.Log
public import SigmaModel.Proofs.Compact.PassExtension.Rotation
public import SigmaModel.Proofs.Compact.LocalCentres.PatchDomain
public import SigmaModel.Proofs.Compact.LocalCentres.Rotation
public import SigmaModel.Proofs.Compact.Margins.Distance
public import SigmaModel.Proofs.Compact.Profiles.PassProfile

/-!
# The conditional data of a step, P2:L2440–2463, L2481, L2800
-/

public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff
open scoped ENNReal Matrix ContDiff

namespace SigmaModel.ChainConditional

theorem chart_rotate_iff {R n : ℕ} (a : Amb n ≃ₗᵢ[ℝ] Amb n) {τ : ℝ} {q : Config (Site R R) n} :
    rotConfig a q ∈ chart τ ↔ q ∈ chart τ := by
  simp only [chart, Set.mem_ofPred_eq, CompactPass.chord_rotate]

theorem ecut_rotate {R n : ℕ} [NeZero R] (rate : ℝ) (a : Amb n ≃ₗᵢ[ℝ] Amb n)
    (q : Config (Site R R) n) : Ecut rate (rotConfig a q) = Ecut rate q := by
  simp only [Ecut, weightedEnergy, CompactPass.chord_rotate]

theorem chi_rotate {R n : ℕ} [NeZero R] (t : Tests) (a : Amb n ≃ₗᵢ[ℝ] Amb n)
    (q : Config (Site R R) n) (x : Site R R) : t.χ (rotConfig a q) x = t.χ q x := by
  simp only [Tests.χ, Tests.Ezero, CompactPass.chord_rotate]

theorem mem_chart_of_ecut {R n : ℕ} [NeZero R] {t : Tests} (ht : t.Valid)
    (hT : 8 * t.T < t.τ ^ Compact.p) {V : Config (Site R R) n}
    (hV : Ecut t.rate V < 8 * t.T) : V ∈ chart (4 * t.τ) := by
  have hτ : 0 < t.τ := ht.2.2.2.2.1
  have hp : 0 < Compact.p := by norm_num [Compact.p]
  intro e
  have h0 : 0 ≤ chord V e := norm_nonneg _
  have h1 : chord V e ^ Compact.p < t.τ ^ Compact.p :=
    ((CompactMargins.chord_pow_le_Ecut V t.rate e).trans_lt hV).trans hT
  have h2 := (Real.rpow_lt_rpow_iff h0 hτ.le hp).1 h1
  linarith

theorem siteDist_le_of_mem_ball {R : ℕ} [NeZero R] {x y : Site R R} {r : ℕ}
    (h : y ∈ ball x r) : siteDist x y ≤ 2 * r := by
  have h := (CompactPass.mem_ball_iff x y r).1 h
  have h1 := (le_max_left _ _).trans h
  have h2 := (le_max_right _ _).trans h
  unfold siteDist
  omega

theorem siteDist_flip {R : ℕ} (x y : Site R R) : siteDist x y = siteDist y x := by
  unfold siteDist
  rw [← neg_sub y.1, ← neg_sub y.2, ZMod.natAbs_valMinAbs_neg, ZMod.natAbs_valMinAbs_neg]

variable {g : Grid} {d : ℕ}

/-- The hypotheses of `HistoryRotation` for an observation step. -/
theorem rotation_input {φ : ℝ → ℝ} {t : Tests} (ht : t.Valid)
    {p : Hist.StepData g.X g.Y g.Y g.TestLabel (d+1)} {U : Config g.X (d+1) → ℝ}
    {S : Config g.Y (d+1) → Config g.X (d+1)} {θ : ℝ} {A : Allocation g}
    (hU : ∀ a : Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1), ∀ q ∈ chart t.τ, U (rotConfig a q) = U q)
    (hS : ∀ V ∈ chart (4 * t.τ), ∀ a : Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1),
      S (rotConfig a V) = rotConfig a (S V))
    (h : Hist.ObservationStep g p φ t U S θ A)
    (hc : Hist.CutoffGuards (R := g.coarse) (n := d+1) t) (a : Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1)) :
    let rot : Hist.State g.X g.Y (d+1) → Hist.State g.X g.Y (d+1) :=
      fun r => (rotConfig a r.1, rotConfig a r.2)
    (∀ r, r ∈ p.chart ↔ rot r ∈ p.chart) ∧ (∀ r, r ∈ p.output ↔ rot r ∈ p.output) ∧
    (∀ r ∈ p.chart, p.energy (rot r) = p.energy r) ∧
    ∀ z, ∀ r ∈ p.chart, p.cutoff z (rot r) = p.cutoff z r := by
  obtain ⟨-, -, -, hch, -, hout, hen, -, hfine, hnoise, -⟩ := h
  have hmem : ∀ r : Hist.State g.X g.Y (d+1),
      r ∈ p.chart ↔ (rotConfig a r.1, rotConfig a r.2) ∈ p.chart := fun r => by
    rw [hch]
    exact chart_rotate_iff a |>.symm
  refine ⟨hmem, fun r => ?_, fun r hr => ?_, fun z r hr => ?_⟩
  · rw [hout]
    simp only [Set.mem_ofPred_eq, ecut_rotate]
    refine and_congr_right fun hV => ?_
    rw [hS r.2 (mem_chart_of_ecut ht hc.2.1 hV) a]
    simp only [CompactPass.residual_rotate]
  · have hr1 : r.1 ∈ chart t.τ := by rw [hch] at hr; exact hr
    rw [hen _ ((hmem r).1 hr), hen r hr]
    simp only [Grid.Aincoming, hU a r.1 hr1, Tests.V, Grid.Wzero, Grid.Nzero,
      CompactPass.chord_rotate, CompactPass.noise_rotate]
  · rcases z with x | y
    · rw [hfine x _ ((hmem r).1 hr), hfine x r hr]
      exact chi_rotate t a r.1 x
    · rw [hnoise y _ ((hmem r).1 hr), hnoise y r hr]
      simp only [CompactPass.noise_rotate]

end ChainConditional

open ChainConditional in
/-- `ChainConditional` from the named estimates of the histories. -/
theorem chainConditional_of (hdecay : HistoryLogDecay.Stmt) (hagree : HistoryLogAgreement.Stmt)
    (hnorm : HistoryNormalisation.Stmt) (hsmooth : HistoryPartitionSmooth.Stmt)
    (hrot : HistoryRotation.Stmt) : ChainConditional.Stmt := by
  intro d hd2 φ hφ α hα
  obtain ⟨v₁, hv₁, hdecay⟩ := hdecay α hα
  obtain ⟨v₂, hv₂, hagree⟩ := hagree α hα
  refine ⟨min v₁ (v₂/2), by positivity, fun Cm Pm cD cP s₀ h1 h2 h3 => ?_⟩
  obtain ⟨B₁, c₁, b₁, hB₁, hc₁, hb₁, hdecay⟩ := hdecay (d+1) (by omega) Cm Pm cD cP s₀ h1 h2 h3
  obtain ⟨B₂, c₂, b₂, hB₂, hc₂, hb₂, hagree⟩ := hagree (d+1) (by omega) Cm Pm cD cP s₀ h1 h2 h3
  refine ⟨max B₁ (B₂ * Real.exp (v₂/2)), min c₁ c₂, max b₁ b₂, by positivity, by positivity,
    hb₁.trans (le_max_left _ _), ?_⟩
  intro t ht g hg _ p I S A θ hb hbτ hp hs hin heq hstep hguard c B a csp M' pow Cc ac M Ader j hc
    hreg hquad hsymm hlow hmom hnormal hpred hsum hcent
  have hp0 : 0 ≤ p.b := by linarith [hp.positive.2.1]
  have hR : 3 ≤ g.coarse := hg.1
  have hblock := hstep.1
  have hobs := hstep.2.1
  have hchart := hstep.2.2.2.1
  have hlab : p.blockOf = blockLabel g := by
    unfold Hist.StepData.blockOf blockLabel
    rw [hblock, hobs]
  have hdom : (chart t.τ ×ˢ chart (4 * t.τ) :
      Set (Config g.X (d+1) × Config g.Y (d+1))) ⊆ p.chart := fun r hr => by
    rw [hchart]; exact hr.1
  obtain ⟨χ₁⟩ := CompactPassProfileExists.proof (1/32) (1/16) (by norm_num)
  obtain ⟨χ₂⟩ := CompactPassProfileExists.proof (1/4) (1/2) (by norm_num)
  have hσ : 0 < t.σ := ht.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨χ₃⟩ := CompactPassProfileExists.proof (2*t.σ^2) (4*t.σ^2) (by nlinarith [sq_pos_of_pos hσ])
  obtain ⟨χ₄⟩ := CompactPassProfileExists.proof 1 2 (by norm_num)
  obtain ⟨hfin, -, hmeas, -, -, hZ⟩ := hnorm (d+1) (by omega) Cm Pm cD cP h1 h2 h3 g.coarse hR
    g.X g.Y g.TestLabel p hp hs ∅ MeasurableSet.empty
  refine ⟨⟨φ, t, p.b, I, S, p.Z ∅, χ₁, χ₂, χ₃, χ₄⟩, rfl, rfl, rfl, rfl, rfl, rfl,
    hg, hφ, ht, ⟨hsymm, fun f => ?_, hmom, hnormal, hsum, hpred⟩, hquad, hreg, hbτ, hcent, ?_⟩
  · refine le_trans ?_ (hlow f)
    have hdir : 0 ≤ dirichlet f := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [mul_add, div_mul_eq_mul_div, mul_div_assoc]
    nlinarith [mul_nonneg hc.le hdir]
  refine ⟨?_, ?_, fun r hr => ?_, fun r hr a => ?_, fun r hr m I' v hI hv => ⟨?_, ?_⟩⟩
  · exact (hmeas.stronglyMeasurable.integral_prod_right).measurable
  · exact ((hsmooth (d+1) (by omega) Cm Pm cD cP h1 h2 h3 g.coarse hR g.X g.Y g.TestLabel p hp hs).1
      ∅ MeasurableSet.empty).1.mono (fun u hu => by
        obtain ⟨hne, hu⟩ := hu
        exact ⟨hne, hdom hu⟩)
  · exact one_pos.trans_le (hZ r (hdom hr)).2.1
  · obtain ⟨_, _, hS, _⟩ := hcent
    obtain ⟨q1, q2, q3, q4⟩ := rotation_input ht hreg.2.1 hS.1 hstep hguard a
    exact ((hrot (d+1) (by omega) Cm Pm cD cP h1 h2 h3 g.coarse hR g.X g.Y g.TestLabel p hp hs heq a
      q1 q2 q3 q4).2 r (hdom hr)).1
  · have h := hdecay g.coarse hR g.X g.Y g.TestLabel p ((le_max_left _ _).trans hb) hp hs hin ∅
      MeasurableSet.empty r (hdom hr) m I' v hI hv
    rw [hlab] at h
    refine h.trans ?_
    gcongr
    · exact le_max_left _ _
    · exact min_le_left _ _
    · exact min_le_left _ _
  · intro r' hr' i l hl
    have h := hagree g.coarse hR g.X g.Y g.TestLabel p ((le_max_right _ _).trans hb) hp hs hin ∅
      MeasurableSet.empty r (hdom hr) r' (hdom hr') m I' v hI hv i (l/2) (fun z hz => hl z (by
        rw [hlab] at hz
        have := siteDist_le_of_mem_ball hz
        have := siteDist_flip (p.blockOf z) (p.blockOf (I' i))
        rw [hlab] at this
        omega))
    refine h.trans ?_
    have hl2 : (l : ℝ)/2 - 1/2 ≤ ((l/2 : ℕ) : ℝ) := by
      have : l ≤ 2*(l/2)+1 := by omega
      have : (l:ℝ) ≤ 2*((l/2 : ℕ) : ℝ)+1 := by exact_mod_cast this
      linarith
    calc B₂ * Real.exp (-c₂ * p.b - v₂ * ((l/2 : ℕ) : ℝ))
        ≤ B₂ * Real.exp (v₂/2 + (-(min c₁ c₂) * p.b - (min v₁ (v₂/2)) * l)) := by
          gcongr
          have e1 : min c₁ c₂ * p.b ≤ c₂ * p.b := by gcongr; exact min_le_right _ _
          have e2 : min v₁ (v₂/2) * (l:ℝ) ≤ v₂/2 * l := by gcongr; exact min_le_right _ _
          nlinarith
      _ = B₂ * Real.exp (v₂/2) * Real.exp (-(min c₁ c₂) * p.b - (min v₁ (v₂/2)) * l) := by
          rw [Real.exp_add]; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end SigmaModel

