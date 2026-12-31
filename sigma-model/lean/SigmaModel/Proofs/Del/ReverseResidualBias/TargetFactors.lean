module

public import SigmaModel.Proofs.Del.ReverseResidualBias.TargetGradient
public import SigmaModel.Proofs.Grad.ProjectionVariance.Restrict

/-!
# Bounds for the factors of the transported density

P2:L3825–3835. The restricted likelihood ratio is bounded by oscillation
and mass. The probability factor differentiates as an absence mean.
-/

public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad
open scoped Topology

namespace SigmaModel.DelReverseResidualBias

open HistoryLogIncrement (absence)

variable {g : Grid} [LinearOrder g.TestLabel]

omit [LinearOrder g.TestLabel] in
theorem continuous_sitewise_rotation (T : Config g.X 3 → Config g.X 3)
    (O : g.X → Amb 3 ≃ₗᵢ[ℝ] Amb 3) (hT : ∀ q x, T q x = rotSpin (O x) (q x)) :
    Continuous T := by
  refine continuous_pi fun x => ?_
  simp only [hT]
  exact ((O x).continuous.comp (continuous_subtype_val.comp (continuous_apply x))).subtype_mk _


theorem transported_exp_amplitude (D : ConditionalData g 2)
    (p : StepData g.X g.Y g.Y g.TestLabel 3)
    {V V' : Config g.Y 3} {F P₀ : Finset g.Y} {Sstar : Config g.Y 3 → Config g.X 3}
    {χ : PassProfile (1/2) 1} {v eps a₀ : ℝ} {T : Config g.X 3 ≃ Config g.X 3}
    (htr : DelRestrictedTransport D p Sstar V V' P₀ F eps v χ T a₀)
    [IsFiniteMeasure (DelJointDraw D p V)] [IsFiniteMeasure (DelJointDraw D p V')]
    (hb : 0 ≤ D.b)
    (hgood : ∀ᵐ z ∂DelJointDraw D p V, (z.1,V) ∈ p.output ∧ p.active ∅ (z.1,V) z.2)
    (hZ₀ : 1/2 ≤ ∫ z, DelJointCut p F (Sstar V) χ v z ∂DelJointDraw D p V)
    (hZ₁ : 1/2 ≤ ∫ z, DelJointCut p F (Sstar V) χ v (T.symm z.1,z.2) ∂DelJointDraw D p V')
    (q : Config g.X 3) (hsrc : (T.symm q,V) ∈ p.output)
    (hchart : (T.symm q,V) ∈ p.chart)
    (hq : q ∈ chart D.tests.τ) (hq₀ : T.symm q ∈ chart D.tests.τ)
    (hcut : 0 < DelJointCut p F (Sstar V) χ v (T.symm q,Hist.empty))
    {M : ℝ}
    (hlog : |Real.log (p.Z ∅ (q,V')) - Real.log (p.Z ∅ (T.symm q,V))| ≤ M) :
    let E := fun (q : Config g.X 3) (V : Config g.Y 3) => D.incoming.U q + g.Wzero D.φ q V
    let L := a₀ + D.b * (E q V' - E (T.symm q) V) -
      (Real.log (p.Z ∅ (q,V')) - Real.log (p.Z ∅ (T.symm q,V)))
    Real.exp L / (∫ z, DelJointCut p F (Sstar V) χ v z ∂DelJointDraw D p V) ≤
      (2 * Real.exp M) * Real.exp (eps * D.b / 16) := by
  intro E L
  have he := transport_exp_le D p htr hb hgood hZ₀ hZ₁ (T.symm q,Hist.empty)
    hsrc (empty_history_active p hchart ∅) hcut
  have hΔ : DelTransportIncrement D p V V' T (T.symm q,Hist.empty) = E q V' - E (T.symm q) V := by
    unfold DelTransportIncrement
    dsimp only
    rw [empty_undo p, Equiv.apply_symm_apply, ite_eq_left ⟨hq₀,hq⟩]
    unfold E
    ring
  rw [hΔ] at he
  unfold L
  rw [sub_eq_add_neg, Real.exp_add, mul_div_right_comm]
  have h := (neg_le_abs _).trans hlog
  exact (mul_le_mul he (Real.exp_le_exp.mpr h) (Real.exp_nonneg _)
    (by positivity)).trans_eq (by
      rw [show D.b * (eps / 16) = eps * D.b / 16 by ring]
      ring)

theorem transported_avoidance_bound {D : ConditionalData g 2}
    (p : StepData g.X g.Y g.Y g.TestLabel 3) {C c₀ cPath : ℝ} {P : ℕ}
    (hp : RuleProperties p C P c₀ cPath) (hs : RuleSmooth p C P) (hR : 3 ≤ g.coarse)
    (hchart : p.chart = {r | r.1 ∈ chart D.tests.τ})
    (F : Finset g.Y) (V : Config g.Y 3)
    (T : Config g.X 3 → Config g.X 3) (O : g.X → Amb 3 ≃ₗᵢ[ℝ] Amb 3)
    (hT : ∀ q x, T q x = rotSpin (O x) (q x)) (q : Config g.X 3)
    (hq : T q ∈ chart D.tests.τ) (x : g.X) (w : Amb 3) (hw : ‖w‖ ≤ 1)
    (o : g.Y) {ρ K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ v : Amb 3, ‖v‖ ≤ 1 →
       ‖complexJet (fun s => ∫ γ, (absence p F γ : ℂ) ∂p.π ∅ s)
        (T q,V) ![Sum.inl x] ![v]‖ ^ 2 ≤ K * Real.exp (-(2*ρ) * siteDist o (g.index x))) :
    let Q : Config g.X 3 → ℝ := fun z => ∫ γ, absence p F γ ∂p.π ∅ (z,V)
    let F := Q ∘ T
    |F q| ≤ 1 ∧ DifferentiableAt ℝ (normalizedExtension F) (Bg.ambientConfig q) ∧
      |jet F q ![x] ![w]| ≤ Real.sqrt K * Real.exp (-ρ * siteDist o (g.index x)) := by
  intro Q F'
  have hq' : (T q,V) ∈ p.chart := by rw [hchart]; exact hq
  have hprob := (GradProjectionVariance.law_facts (h := p) le_rfl hR hp hs hq').1
  have hP : |F' q| ≤ 1 := by
    have hB : ∀ᵐ γ ∂p.π ∅ (T q,V), ‖absence p F γ‖ ≤ 1 :=
      .of_forall fun γ => by simpa only [Real.norm_eq_abs] using
        HistoryLogIncrement.absence_bound p F γ
    rw [← Real.norm_eq_abs]
    change ‖∫ γ, absence p F γ ∂p.π ∅ (T q,V)‖ ≤ 1
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hB
  have hsm := GradProjectionVariance.contDiffOn_restrict
    (H := (fun r => ∫ γ, absence p F γ ∂p.π ∅ r) ∘ splitState) V
    (smooth_absence_mean p le_rfl hR hp hs F) (D' := chart D.tests.τ)
    (fun q hq => by rw [hchart]; exact hq)
  have ho := CompactLocalCentres.isOpen_chart (R := g.fine) (n := 3) D.tests.τ
  have hQd : DifferentiableAt ℝ (normalizedExtension Q) (Bg.ambientConfig (T q)) :=
    (hsm.contDiffAt ((CompactLocalCentres.isOpen_ambientChart _ ho).mem_nhds
      (CompactLocalCentres.ambientChart_coe _ _ hq))).differentiableAt (by simp)
  have hFd : DifferentiableAt ℝ (normalizedExtension F') (Bg.ambientConfig q) :=
    ((smooth_pullback hsm T O hT).contDiffAt
      ((CompactLocalCentres.isOpen_ambientChart _
        (ho.preimage (continuous_sitewise_rotation T O hT))).mem_nhds
        (CompactLocalCentres.ambientChart_coe _ _ hq))).differentiableAt (by simp)
  refine ⟨hP,hFd,?_⟩
  change |jet (Q ∘ T) q ![x] ![w]| ≤ _
  rw [sitewise_first_jet T O hT q hQd, fine_absence_jet_eq p F le_rfl hR hp hs hq' x (O x w)]
  have he := Real.sqrt_le_sqrt (hd (O x w) (by simpa using hw))
  have he' : √(Real.exp (-(2 * ρ) * siteDist o (g.index x))) =
      Real.exp (-ρ * siteDist o (g.index x)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hK, he'] at he
  exact he

end SigmaModel.DelReverseResidualBias
