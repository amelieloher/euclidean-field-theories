module

public import SigmaModel.Proofs.Cal.CancelLocalisation.Input
public import SigmaModel.Proofs.Cal.CancelLocalisation.Geometry
public import SigmaModel.Proofs.Cal.ReverseMGF.Facts
public import SigmaModel.Proofs.Compact.Profiles.PassProfile
public import SigmaModel.Proofs.Stiff.Assembled.Closed.ChainConditional
public import SigmaModel.Proofs.Grad.ResidualPoincare.Closed.GradResidualPoincare

/-!
# Poincaré on the regular law for CalScalarShort, P2:L5025–5029

Use the convex smooth wall approximations, pass to the compact residual law,
and keep the strength threshold independent of the test and moment order.
-/

public section

namespace SigmaModel.CalScalarShort

open Compact Cal Stiff Grad MeasureTheory
open scoped ENNReal

/-- The regular law on one closed-support fibre has the Poincaré factor from P2:L5025. -/
@[expose] def ResidualPoincare (r : Rules) (C H₀ : ℝ) : Prop :=
  ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H → r.ChainInput D →
  ∀ i : Fin s.J, ∀ V ∈ levelSupport D r.t true i.succ,
    IsProbabilityMeasure (Cal.residual D r i V) ∧
    ∀ F : Config (s.grid hs true i).X s.n → ℂ,
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart r.t.τ)) →
      varL2 (Cal.residual D r i V) F ≤ C*(s.L : ℝ)^2/(D.b i.val) *
        ∫ q, ∑ x, complexSiteSq F q x ∂Cal.residual D r i V

private theorem centre_small {Cc ac : ℝ} (hCc : 0 < Cc) (hac : 0 < ac) :
    ∃ τ₀ > (0 : ℝ), ∀ τ ≤ τ₀,
      Cc*(4*CompactMargins.expMass ac+(4*CompactMargins.expMass ac)^2)*τ < 1/64 := by
  have := CompactMargins.expMass_pos hac
  let A := Cc*(4*CompactMargins.expMass ac+(4*CompactMargins.expMass ac)^2)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨1/(128*A), by positivity, fun τ hτ => ?_⟩
  change A * τ < _
  have hh := mul_le_mul_of_nonneg_left hτ hA.le
  have he : A * (1/(128*A)) = 1/128 := by field_simp
  rw [he] at hh
  linarith

private theorem max_reg (M : ℕ → ℝ) : ∃ M₀ > (0 : ℝ), ∀ m ≤ 8, M m ≤ M₀ := by
  let S := ∑ m ∈ Finset.range 9, |M m|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1+S, by positivity, fun m hm => ?_⟩
  have hM : |M m| ≤ S :=
    Finset.single_le_sum (f := fun k => |M k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega))
  linarith [le_abs_self (M m)]

/-- Uniform compact residual Poincaré inequalities on the reference grid. -/
theorem residual_poincare (inverse : ConditionalInverse.Stmt) :
    ForLargeRules fun r => ∃ C H₀ : ℝ, 0 < C ∧ 1 ≤ H₀ ∧ ResidualPoincare r C H₀ := by
  intro k hn hφ _ hcsp _ hα _ _ _ hc hB ha _ _ _ _
  obtain ⟨d, hd⟩ : ∃ d, k.n = d+1 := ⟨k.n-1, by omega⟩
  have hd2 : 2 ≤ d := by omega
  obtain ⟨trunc⟩ := CompactPassProfileExists.proof (1/32) (1/16) (by norm_num)
  obtain ⟨radial⟩ := CompactPassProfileExists.proof (1/4) (1/2) (by norm_num)
  obtain ⟨vh, hvh, cinput⟩ := CalCancelLocalisation.chain_input ChainConditional.proof d hd2
    k.φ hφ k.α hα
  obtain ⟨γ, Cstar, hγ, _, _, inv⟩ :=
    inverse d hd2 k.φ hφ k.c k.B k.aPred vh hc hB ha hvh trunc radial
  obtain ⟨L₁, hL₁, inv⟩ := inv k.csp hcsp
  obtain ⟨τp, hτp, L₂, htr⟩ := CalCancelLocalisation.transport_small d hd2 k.aPred k.B ha hB
  obtain ⟨C, hC, pcr⟩ := GradResidualPoincare.proof d hd2 trunc γ hγ
  refine ⟨max L₁ L₂, (show 2 ≤ L₁ by omega).trans (le_max_left _ _), ?_⟩
  intro L hL _ core hk hcoreL _ _ _ _ _ _ _
  have hL1 : L₁ ≤ L := (le_max_left _ _).trans hL
  have hL2 : L₂ ≤ L := (le_max_right _ _).trans hL
  simp only [RuleCore.starred, Prod.mk.injEq] at hk
  obtain ⟨en, eφ, -, -, ecsp, -, eα, -, -, -, ec, eB, ea⟩ := hk
  by_cases hpos : 0 < core.M' ∧ 0 < core.p ∧ 0 < core.Cc ∧ 0 < core.ac ∧
      8 ≤ (L:ℝ)*k.csp
  swap
  · refine ⟨1, one_pos, fun _ _ _ => ⟨1, one_pos, fun r hr hv _ _ _ _ _ _ _ => ?_⟩⟩
    subst hr
    obtain ⟨-, -, -, -, -, v6, -, -, v9, v10, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      v26, v27, -⟩ := hv
    refine absurd ⟨v9, v10, v26, v27, ?_⟩ hpos
    rw [← ecsp, ← hcoreL]
    exact v6.trans (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (min_le_left _ _)) (Nat.cast_nonneg _))
  obtain ⟨hM', hp, hCc, hac, h8⟩ := hpos
  obtain ⟨M₀, hM₀, hM⟩ := max_reg core.M
  obtain ⟨τ1, σ1, _, _, hτ1, hτ1lt, hσ1, -, -, -, inv⟩ :=
    inv L hL1 h8 M₀ core.M' core.p core.Cc core.ac hM₀ hM' hp hCc hac
  obtain ⟨τc, hτc, hcen⟩ := centre_small hCc hac
  refine ⟨min τ1 (min τp τc), lt_min hτ1 (lt_min hτp hτc), fun τ hτ hτle => ?_⟩
  have hτ1' := hτle.trans (min_le_left τ1 (min τp τc))
  have hτp' := hτle.trans ((min_le_right τ1 (min τp τc)).trans (min_le_left τp τc))
  have hτm := hcen τ (hτle.trans ((min_le_right τ1 (min τp τc)).trans (min_le_right τp τc)))
  refine ⟨min σ1 (1/128)*τ, by positivity, fun r hr hv _ _ _ hrτ hrσ hsd hskd => ?_⟩
  subst hr
  change r.n = k.n at en
  change r.φ = k.φ at eφ
  change r.csp = k.csp at ecsp
  change r.α = k.α at eα
  change r.c = k.c at ec
  change r.B = k.B at eB
  change r.aPred = k.aPred at ea
  change r.L = L at hcoreL
  obtain ⟨-, -, -, -, htv, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hCmove, hcDrop, hcPath, -⟩ := hv
  obtain ⟨Ch, ch, b0, hCh, hch, cinput⟩ := cinput r eφ eα (ec ▸ hc) hCmove hcDrop hcPath htv
  have hσ : 0 < r.t.σ := htv.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨penCut⟩ := CompactPassProfileExists.proof (2*r.t.σ^2) (4*r.t.σ^2)
    (by have := pow_pos hσ 2; linarith)
  obtain ⟨wallCut⟩ := CompactPassProfileExists.proof 1 2 (by norm_num)
  have hrad : ConditionalRadii r.t τ1 σ1 :=
    ⟨hrτ ▸ hτ, hrτ ▸ hτ1', hσ, by
      rw [hrτ]
      exact hrσ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hτ.le), hrτ ▸ hsd, hskd⟩
  have hστ : r.t.σ ≤ τ/128 :=
    hrσ.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) hτ.le).trans_eq (by ring))
  obtain ⟨b1, _, N₀, _, Cp, cp, _, inv⟩ :=
    inv r.t htv hrad penCut wallCut r.j r.Ader Ch ch 1 hCh hch one_pos
  let H₀ := max 1 (max b0 (max b1 (r.t.τ^2)⁻¹))
  refine ⟨C, H₀, hC, le_max_left _ _, ?_⟩
  intro s hs D hH hD i V hV
  obtain ⟨sn, sL, sH, sβ, sD₀, sR, smesh⟩ := s
  have hsn : sn = d+1 := hD.1.trans (en.trans hd)
  subst hsn
  have hsL : sL = L := hD.2.1.trans hcoreL
  subst hsL
  let s : Schedule := ⟨d+1, sL, sH, sβ, sD₀, sR, smesh⟩
  obtain ⟨-, -, -, -, -, -, heq, -, hOB, hCB, -, hguard, -⟩ := id hD
  let g := s.grid hs true i
  have hb : H₀ ≤ D.b i.val := hH.trans (hCB.2.2.1 i.val i.isLt.le)
  have hb0 : b0 ≤ D.b i.val := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hb1 : b1 ≤ D.b i.val :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hb))
  have hbτ : (r.t.τ^2)⁻¹ ≤ D.b i.val :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hb))
  obtain ⟨hin, eres⟩ := cinput sL sH sβ sD₀ sR smesh hs D hD i hb0 hbτ M₀ hM
    trunc radial penCut wallCut
  rw [eres V]
  set W := CalCancelLocalisation.stepCond r D i trunc radial penCut wallCut with hW
  have hinput : W.Input k.c k.B k.aPred k.csp r.M' r.p r.Cc r.ac Ch ch vh (fun _ => M₀)
      r.Ader r.j := by
    rw [← ec, ← eB, ← ea, ← ecsp]
    exact hin
  have hVτ : V ∈ chart r.t.τ := CalReverseMGF.levelSupport_subset_chart i.succ
    (hguard true i.succ).1 hV
  have hV2 : V ∈ chart (2*W.tests.τ) := fun e => (hVτ e).trans_le (by
    change r.t.τ ≤ 2*r.t.τ
    linarith [hrad.1])
  obtain ⟨-, ⟨E, hE⟩, hall⟩ := inv _ rfl W eφ rfl rfl rfl rfl (by rw [hW]; rfl) hb1 hinput V hV2
  obtain ⟨zstar, -, -, -, hN, -⟩ := hall E hE
  obtain ⟨hleg, -, -, -, -, hpred, hrow, -⟩ := hOB true i
  have hPB : g.PredictionBound r.φ (D.incoming true i).K k.aPred k.B := by
    rw [← ea, ← eB]
    exact hpred
  have hstep (x : g.X) μ : ‖W.pred V (x + step g.fine g.fine μ) - W.pred V x‖ ≤ W.tests.τ/100 := by
    have hz := (htr _ r.φ (D.incoming true i).K hleg hL2 hrow hPB τ hτ hτp' V
      (fun e => hrτ ▸ (hVτ e).le) x μ).2
    exact hrτ.symm ▸ hz
  have hτle1 : r.t.τ ≤ 1 := hrτ ▸ hτ1'.trans hτ1lt.le
  have hfield := CalCancelLocalisation.unit_fields W V E hE hrad.1 hτle1 hstep
  have hcentres : ∀ x, ‖(W.centres V x : Amb (d+1))-W.pred V x‖+2*W.tests.σ <
      W.tests.τ/32 := by
    obtain ⟨Sstar, hcen⟩ := hin.2.2.2.2.2.2.2.1
    have hm := hrτ.symm ▸ hτm
    exact Gap.centre_guard hcen hCc hac hrad.1 hτle1 hm (hrτ.symm ▸ hστ) hVτ
  have hfac : 0 < g.regularFactor W.φ W.tests W.b W.incoming.U W.centres W.Z V := by
    have h := ((heq true).1.2.2 i V hVτ).1
    have hZ := ((heq true).2.2.1 i).2.2.2.2.2
    rw [hZ] at h
    exact h
  have hZ : ∀ q ∈ chart W.tests.τ, 0 ≤ W.Z (q,V) := fun q hq =>
    (hin.2.2.2.2.2.2.2.2.2.2.1 (q,V) ⟨hq,fun e => (hVτ e).trans_le (by
      change r.t.τ ≤ 4*r.t.τ
      linarith [hrad.1])⟩).le
  have hconv : ∃ N₀ : ℕ, ∀ m ≥ N₀, EuclidPotential (W.WM V E m) (γ/(g.L : ℝ)^2) :=
    ⟨N₀, fun m hm => (hN (some m) (fun j hj => Option.some.inj hj ▸ hm)).1⟩
  refine ⟨(GradResidualPoincare.compactResidual_support W V hσ hZ hfac).1, ?_⟩
  exact pcr g W k.c k.B k.aPred k.csp r.M' r.p r.Cc r.ac Ch ch vh (fun _ => M₀)
    r.Ader r.j rfl hinput V hVτ E hE hcentres hfield hconv hfac

end SigmaModel.CalScalarShort
