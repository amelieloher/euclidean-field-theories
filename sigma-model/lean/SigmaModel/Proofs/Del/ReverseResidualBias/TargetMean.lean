module

public import SigmaModel.Proofs.Del.ReverseResidualBias.TargetFactors
public import SigmaModel.Proofs.Del.ReverseResidualBias.ResidualBound
public import SigmaModel.Proofs.Del.ReverseResidualBias.EnergyJets

/-!
# Transported history mean on the residual support

P2:L3825–3835. The estimates are applied on the chart where the empty
atom formula holds. At a zero cutoff the globally smooth representative
has vanishing first derivative.
-/

public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad
open scoped Topology

namespace SigmaModel.DelReverseResidualBias

open HistoryLogIncrement (absence)

variable {g : Grid} [LinearOrder g.TestLabel]

/-- Bounds on the smooth factors, before taking their product or integrating. -/
structure TransportLocality (D : ConditionalData g 2)
    (p : StepData g.X g.Y g.Y g.TestLabel 3) (F : Finset g.Y)
    (o : g.Y) (ρ Kprob Keng Klog ch : ℝ) : Prop where
  energy : SmoothOn (fun r => D.incoming.U r.1 + g.Wzero D.φ r.1 r.2) D.HistoryDomain
  energyBound : ∀ r ∈ D.HistoryDomain, ∀ (x : g.X) (v : Amb 3), ‖v‖ ≤ 1 →
    |jointJet (fun r => D.incoming.U r.1 + g.Wzero D.φ r.1 r.2) r ![.inl x] ![v]| ≤ Keng
  energyLocal : ∀ r ∈ D.HistoryDomain, ∀ r' ∈ D.HistoryDomain,
    ∀ (x : g.X) (v : Amb 3), ‖v‖ ≤ 1 →
    ∀ l : ℕ, (∀ z, siteDist (blockLabel g z) (g.index x) ≤ l → joinState r z = joinState r' z) →
    |jointJet (fun r => D.incoming.U r.1 + g.Wzero D.φ r.1 r.2) r ![.inl x] ![v] -
      jointJet (fun r => D.incoming.U r.1 + g.Wzero D.φ r.1 r.2) r' ![.inl x] ![v]| ≤
        Keng * Real.exp (-ρ * l)
  probLocal : ∀ r ∈ p.chart, ∀ (x : g.X) (v : Amb 3), ‖v‖ ≤ 1 →
    ‖complexJet (fun s => ∫ γ, (absence p F γ : ℂ) ∂p.π ∅ s) r ![.inl x] ![v]‖ ^ 2 ≤
      Kprob * Real.exp (-(2 * ρ) * siteDist o (g.index x))
  logControl : D.HistoryControl Klog ch ρ

/-- A density representative with a quantitative first derivative. -/
theorem target_mean_derivative {D : ConditionalData g 2}
    (p : StepData g.X g.Y g.Y g.TestLabel 3) (V V' : Config g.Y 3)
    (F P₀ : Finset g.Y) (Sstar : Config g.Y 3 → Config g.X 3)
    (χ : PassProfile (1/2) 1) {v eps a₀ : ℝ} (hv : 0 < v) (T : Config g.X 3 ≃ Config g.X 3)
    (htr : DelRestrictedTransport D p Sstar V V' P₀ F eps v χ T a₀)
    [IsProbabilityMeasure (compactResidual D V)] [IsProbabilityMeasure (compactResidual D V')]
    [IsFiniteMeasure (DelJointDraw D p V)] [IsFiniteMeasure (DelJointDraw D p V')]
    (hgood : ∀ᵐ z ∂DelJointDraw D p V, (z.1,V) ∈ p.output ∧ p.active ∅ (z.1,V) z.2)
    {C c₀ cPath : ℝ} {P : ℕ} (hp : RuleProperties p C P c₀ cPath) (hs : RuleSmooth p C P)
    (hR : 3 ≤ g.coarse) (hchart : p.chart = {r | r.1 ∈ chart D.tests.τ})
    (hzd : p.Z ∅ = D.Z) (hb : 1 ≤ D.b)
    (hVc : V ∈ chart (4 * D.tests.τ)) (hVc' : V' ∈ chart (4 * D.tests.τ))
    {K K' : Set (Config g.X 3)} (hK : IsCompact K) (hK' : IsCompact K')
    (hKc : K ⊆ chart D.tests.τ) (hKc' : K' ⊆ chart D.tests.τ)
    (hKo : ∀ q ∈ K, (q,V) ∈ p.output)
    (hS : ∀ᵐ q ∂compactResidual D V, q ∈ K) (hS' : ∀ᵐ q ∂compactResidual D V', q ∈ K')
    (hU : ∀ W ∈ ({V,V'} : Set (Config g.Y 3)),
      ContDiffOn ℝ (⊤ : ℕ∞)
        (normalizedExtension (fun q => D.incoming.U q + g.Wzero D.φ q W))
        (ambientChart (chart D.tests.τ)))
    (o : g.Y) (radius : ℕ) (hF : ∀ y ∈ F, siteDist o y ≤ radius) (hPF : P₀ ⊆ F)
    (hMatch : ∀ y ∉ P₀, V y = V' y)
    {ρ Bcut Bprob Beng Blog ch M : ℝ}
    (ha : 0 ≤ ρ) (hC : 0 ≤ Bcut) (hP : 0 ≤ Bprob) (hE : 0 ≤ Beng) (hL : 0 ≤ Blog)
    (hch : 0 ≤ ch)
    (hLoc : TransportLocality D p F o ρ Bprob Beng Blog ch)
    (hlog : ∀ q ∈ K' ∩ T.symm ⁻¹' K,
      |Real.log (p.Z ∅ (q,V')) - Real.log (p.Z ∅ (T.symm q,V))| ≤ M)
    (hCut : ∀ (q : Config g.X 3) (x : g.X) (w : Amb 3), ‖w‖ ≤ 1 →
      |jet (fun z => DelJointCut p F (Sstar V) χ v (z,Hist.empty)) q ![x] ![w]| ≤
        if g.index x ∈ F then Bcut else 0)
    (hZ₀ : 1/2 ≤ ∫ z, DelJointCut p F (Sstar V) χ v z ∂DelJointDraw D p V)
    (hZ₁ : 1/2 ≤ ∫ z, DelJointCut p F (Sstar V) χ v (T.symm z.1,z.2) ∂DelJointDraw D p V') :
    let N := (2 * Real.exp M) * (Bcut * Real.exp (ρ * radius) + Real.sqrt Bprob +
      3 * Beng * Real.exp (ρ * (radius+1)) + 3 * Blog * Real.exp (ρ * (radius+1)))
    ∃ J : Config g.X 3 → ℝ, Measurable J ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension J) (ambientChart Set.univ) ∧
      (∀ᵐ q ∂compactResidual D V', J q =
        ∫ γ, DelTargetDensity D p V V' F (Sstar V) χ v T a₀ (q,γ) ∂p.π ∅ (q,V')) ∧
      (∀ᵐ q ∂compactResidual D V', ∀ (x : g.X) (w : Amb 3), ‖w‖ ≤ 1 →
        |jet J q ![x] ![w]| ≤ D.b * (N * Real.exp (eps * D.b / 16)) *
          Real.exp (-ρ * siteDist o (g.index x))) := by
  intro N
  obtain ⟨J, hJm, hJs, hJeq, hJloc, G, hG, hJ⟩ :=
    smooth_target_mean D p V V' F P₀ Sstar χ hv T htr hp hs hR hchart
      hK hK' hKc hKc' hS hS' hU
  refine ⟨J,hJm,hJs,hJeq,?_⟩
  obtain ⟨O, hO, hOid⟩ := inverse_is_sitewise D p htr
  have hId (x : g.X) (hx : radius < siteDist o (g.index x)) : g.index x ∉ P₀ :=
    fun h => (not_le_of_gt hx) (hF _ (hPF h))
  have hAg (q : Config g.X 3) (z : g.X ⊕ g.Y)
      (hz : radius < siteDist o (blockLabel g z)) :
      joinState (q,V') z = joinState (T.symm q,V) z := by
    cases z with
    | inl x => simp [joinState, hO, hOid x (hId x hz), rotSpin]
    | inr y =>
      exact (hMatch y (fun h => (not_le_of_gt hz) (hF _ (hPF h)))).symm
  have hpos := target_cut_support D p V V' F P₀ Sstar χ v eps a₀ T htr hp hs hR hchart
    hK.isClosed.measurableSet hS
  have hOp : IsOpen D.HistoryDomain :=
    (CompactLocalCentres.isOpen_chart _).prod (CompactLocalCentres.isOpen_chart _)
  obtain ⟨hC', -, hc', hcp⟩ := hp.positive
  obtain ⟨-, -, hw, -, -, hNorm⟩ := HistoryNormalisation.proof 3 le_rfl C P c₀ cPath
    hC' hc' hcp g.coarse hR g.X g.Y g.TestLabel p hp hs ∅ MeasurableSet.empty
  let E (r : State g.X g.Y 3) := D.incoming.U r.1 + g.Wzero D.φ r.1 r.2
  let U (q : Config g.X 3) := E (q,V') - E (T.symm q,V)
  let H (q : Config g.X 3) := Real.log (D.Z (q,V')) - Real.log (D.Z (T.symm q,V))
  let Q (q : Config g.X 3) := ∫ γ, absence p F γ ∂p.π ∅ (T.symm q,V)
  let L (q : Config g.X 3) := a₀ + D.b * U q - H q
  filter_upwards [hS', hpos] with q hq hsrc
  intro x w hw₁
  have hbound := target_jet_on_support p V F (Sstar V) χ hv T O hO J G hG hJ q x w hw₁
    ha hb hC (Real.sqrt_nonneg Bprob) (show 0 ≤ 3 * Beng * Real.exp (ρ * (radius+1)) by positivity)
    (show 0 ≤ 3 * Blog * Real.exp (ρ * (radius+1)) by positivity)
    (show 0 ≤ (2 * Real.exp M) * Real.exp (eps * D.b / 16) by positivity)
    o radius hF (fun w hw => hCut (T.symm q) x w hw) Q U H a₀ hZ₀
  refine (hbound ?_).trans_eq (by unfold N; ring)
  intro hA
  have hk := hsrc hA
  have hqC := hKc' hq
  have hkC := hKc hk
  have hpc (s : Config g.X 3) (W : Config g.Y 3) (hs : s ∈ chart D.tests.τ) :
      (s,W) ∈ p.chart := by rwa [hchart]
  have hdom : (T.symm q,V) ∈ D.HistoryDomain := ⟨hkC,hVc⟩
  have hdom' : (q,V') ∈ D.HistoryDomain := ⟨hqC,hVc'⟩
  obtain ⟨hq₁,hq₂,hq₃⟩ := transported_avoidance_bound p hp hs hR hchart F V
    T.symm O hO q hkC x w hw₁ o hP (hLoc.probLocal _ (hpc _ _ hkC) x)
  obtain ⟨hEu,hEj⟩ := transported_difference_jet E hOp hLoc.energy T.symm O hO o radius
    (fun x h => hOid x (hId x h)) q V V' hdom hdom' (hAg q) ha hE
    hLoc.energyBound (hLoc.energyLocal _ hdom' _ hdom) x w hw₁
  obtain ⟨hHu,hHj⟩ := transported_log_partition_jet D hL hch ha
    (zero_le_one.trans hb) hLoc.logControl T.symm O hO o radius
    (fun x h => hOid x (hId x h)) q V V' hdom hdom' (hAg q) x w hw₁
  refine ⟨⟨?_,?_⟩,hq₁,hq₂,hEu,hHu,hq₃,hEj,hHj⟩
  · refine (hJloc q ⟨hq,hk⟩).trans ?_
    have hTcont : Continuous T.symm := continuous_sitewise_rotation T.symm O hO
    have hW : IsOpen (chart D.tests.τ ∩ T.symm ⁻¹' chart D.tests.τ) :=
      (CompactLocalCentres.isOpen_chart _).inter
        ((CompactLocalCentres.isOpen_chart _).preimage hTcont)
    filter_upwards [(CompactLocalCentres.isOpen_ambientChart _ hW).mem_nhds
      (CompactLocalCentres.ambientChart_coe _ q ⟨hqC,hkC⟩)] with z hz
    let s : Config g.X 3 := fun x => unitSpin (z x) (hz.1 x)
    have h0 := hNorm _ (hpc _ V hz.2.2)
    have h1 := hNorm _ (hpc _ V' hz.2.1)
    have hh := target_expression_eq p V V' F (Sstar V) χ v a₀ T s hz.2.1 hz.2.2
      (zero_lt_one.trans_le h0.2.1) (zero_lt_one.trans_le h1.2.1)
      (hw.comp (measurable_const.prodMk measurable_id))
      (fun γ => HistoryNormalisation.weight_nonneg _ _ _)
    simp only [normalizedExtension, dite_eq_left hz.1]
    refine hh.trans ?_
    dsimp only
    rw [hzd]
    congr 3
    unfold U H E
    ring
  · simpa only [L, U, H, E, ← hzd] using
      transported_exp_amplitude D p htr (zero_le_one.trans hb) hgood hZ₀ hZ₁ q
        (hKo _ hk) (hpc _ _ hkC) hqC hkC hA (hlog q ⟨hq,hk⟩)

end SigmaModel.DelReverseResidualBias
