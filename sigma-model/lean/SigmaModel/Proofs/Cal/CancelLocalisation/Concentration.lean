module

public import SigmaModel.Proofs.Cal.CancelLocalisation.Input
public import SigmaModel.Proofs.Cal.CancelLocalisation.Step
public import SigmaModel.Proofs.Grad.TaylorMinimum.Proof
public import SigmaModel.Proofs.Grad.QuarticJets.Proof
public import SigmaModel.Proofs.Grad.ResidualPoincare.Spin
public import SigmaModel.Proofs.Compact.Profiles.PassProfile

/-!
# Concentration of one reverse step, P2:L4891 (Step 1 of l.cal.cancel)

At a coarse field whose chords are at most `3δ` the residual field lies within
`δ/16 + C δ³` of the normalised prediction, outside an event of probability
`C exp(-c b δ²)`, and the predictions of neighbouring sites differ by at most `δ/16`.
This is the bound "conditional distance to prediction `C(ε³ + b^{-1/2})`" of the
proof of l.cal.bonds, in exponential form. It serves `CalCancelLocalisation`.

Open inputs: `ConditionalInverse` (convexity and tails of the modified laws) and
`ChainConditional` (the history bounds of the conditional data).
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.CalCancelLocalisation

open Compact Stiff Cal Grad

/-- The conclusion of the concentration estimate for fixed rules and constants. -/
@[expose] def StepConcentration (r : Rules) (CT cT H₀ δ₀ : ℝ) : Prop :=
  ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H → r.ChainInput D →
  ∀ (i : Fin s.J) (V : Level s true i.succ) (δ : ℝ), 0 < δ → δ ≤ δ₀ →
    (∀ e, chord V e ≤ 3*δ) →
    (∀ (x : (s.grid hs true i).X) μ,
      ‖(s.grid hs true i).T r.φ (D.K true i.castSucc) V
          (x + step (s.grid hs true i).fine (s.grid hs true i).fine μ) -
        (s.grid hs true i).T r.φ (D.K true i.castSucc) V x‖ ≤ δ/16) ∧
    IsProbabilityMeasure (Cal.residual D r i V) ∧
    ∀ x, Cal.residual D r i V {q | δ/16 + CT*δ^3 <
        ‖(q x : Amb s.n) - (s.grid hs true i).T r.φ (D.K true i.castSucc) V x‖} ≤
      ENNReal.ofReal (CT * Real.exp (-cT * D.b i.val * δ^2))

/-- One step of one reference chain, from the constants of the sources. -/
theorem concentration (inv : ConditionalInverse.Stmt) (cc : ChainConditional.Stmt) :
    ForLargeRules fun r =>
      ∃ CT cT H₀ δ₀ : ℝ, 0 < CT ∧ 0 < cT ∧ 1 ≤ H₀ ∧ 0 < δ₀ ∧
        StepConcentration r CT cT H₀ δ₀ := by
  intro k hn3 hφ _ hcsp _ hα _ _ _ hc hB haP _ _ _ _
  obtain ⟨d, hd⟩ : ∃ d, k.n = d+1 := ⟨k.n-1, by omega⟩
  have hd2 : 2 ≤ d := by omega
  obtain ⟨trunc⟩ := CompactPassProfileExists.proof (1/32) (1/16) (by norm_num)
  obtain ⟨radial⟩ := CompactPassProfileExists.proof (1/4) (1/2) (by norm_num)
  obtain ⟨vh, hvh, cinput⟩ := chain_input cc d hd2 k.φ hφ k.α hα
  obtain ⟨cs, Cs, hcs, hcsa, hCs, inv⟩ :=
    inv d hd2 k.φ hφ k.c k.B k.aPred vh hc hB haP hvh trunc radial
  obtain ⟨L₁, -, inv⟩ := inv k.csp hcsp
  obtain ⟨τp, hτp, L₂, htr⟩ := transport_small d hd2 k.aPred k.B haP hB
  obtain ⟨L₃, hL₃, near⟩ := centres_near d hd2 k.aPred k.B haP hB
  obtain ⟨K, hK, hspin⟩ := GradResidualPoincare.exists_spin_derivative (d := d) trunc
  refine ⟨max (max L₁ L₂) L₃, le_trans (le_trans (by norm_num) hL₃) (le_max_right _ _),
    fun L hL _ core hk hcL _ _ _ _ _ _ _ => ?_⟩
  have hL₁ : L₁ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hL₂ : L₂ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hL₃' : L₃ ≤ L := (le_max_right _ _).trans hL
  have hL10 : 10 ≤ L := hL₃.trans hL₃'
  simp only [RuleCore.starred, Prod.mk.injEq] at hk
  obtain ⟨en, eφ, -, -, ecsp, -, eα, -, -, -, ec, eB, ea⟩ := hk
  by_cases hpos : 0 < core.M' ∧ 0 < core.p ∧ 0 < core.Cc ∧ 0 < core.ac ∧
      8 ≤ (L:ℝ)*k.csp
  swap
  · refine ⟨1, one_pos, fun _ _ _ => ⟨1, one_pos, fun r hr hv _ _ _ _ _ _ _ => ?_⟩⟩
    subst hr
    obtain ⟨-, -, -, -, -, v6, -, -, v9, v10, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, v26,
      v27, -⟩ := hv
    refine absurd ⟨v9, v10, v26, v27, ?_⟩ hpos
    rw [← ecsp, ← hcL]
    exact v6.trans (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (min_le_left _ _)) (Nat.cast_nonneg _))
  obtain ⟨hM', hp, hCc, hac, h8⟩ := hpos
  obtain ⟨M₀, hM₀0, hM₀le⟩ : ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ m ≤ 8, core.M m ≤ M₀ := by
    have h0 : 0 ≤ ∑ m ∈ Finset.range 9, |core.M m| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨1 + ∑ m ∈ Finset.range 9, |core.M m|, add_pos_of_pos_of_nonneg one_pos h0,
      fun m hm => ?_⟩
    have h1 : |core.M m| ≤ ∑ m ∈ Finset.range 9, |core.M m| :=
      Finset.single_le_sum (f := fun m => |core.M m|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    exact (le_abs_self _).trans (h1.trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨τ1, σ1, CL, cL, hτ1, -, hσ1, -, hCL, hcL', inv⟩ :=
    inv L hL₁ h8 M₀ core.M' core.p core.Cc core.ac hM₀0 hM' hp hCc hac
  have hγ : 0 < min k.c cs := lt_min hc hcs
  have hB' : 0 < max k.B Cs := hB.trans_le (le_max_left _ _)
  obtain ⟨α₀, Cm, τ2, hα₀, hCm, hτ2, tm⟩ := GradTaylorMinimum.proof_of GradQuarticJets.proof
    d L hd2 (le_trans (by norm_num) hL10) trunc (fun _ => M₀) core.M' core.p cs (max k.B Cs)
    (min k.c cs) k.csp hcs hB' hγ hcsp
  obtain ⟨τ3, hτ3, near⟩ := near core.Cc core.ac hCc hac
  obtain ⟨τ4, hτ4, hτ4m⟩ : ∃ τ4 : ℝ, 0 < τ4 ∧ ∀ τ, 0 < τ → τ ≤ τ4 → core.Cc *
      (4*CompactMargins.expMass core.ac + (4*CompactMargins.expMass core.ac)^2) * τ < 1/64 := by
    have hm0 : 0 < 4*CompactMargins.expMass core.ac :=
      mul_pos (by norm_num) (CompactMargins.expMass_pos hac)
    have hA : 0 < core.Cc * (4*CompactMargins.expMass core.ac +
        (4*CompactMargins.expMass core.ac)^2) := mul_pos hCc (add_pos hm0 (pow_pos hm0 2))
    generalize core.Cc * (4*CompactMargins.expMass core.ac +
        (4*CompactMargins.expMass core.ac)^2) = A at hA ⊢
    refine ⟨1/(128*A), by positivity, fun τ _ h => ?_⟩
    refine (mul_le_mul_of_nonneg_left h hA.le).trans_lt ?_
    have : A * (1/(128*A)) = 1/128 := by field_simp
    rw [this]
    norm_num
  obtain ⟨τ₀, hτ₀0, hτ₀1, hτ₀2, hτ₀3, hτ₀4, hτ₀p, hτ₀q⟩ : ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ τ1 ∧
      τ₀ ≤ τ2 ∧ τ₀ ≤ τ3 ∧ τ₀ ≤ τ4 ∧ τ₀ ≤ τp ∧ τ₀ ≤ 1/4 :=
    ⟨min τ1 (min τ2 (min τ3 (min τ4 (min τp (1/4))))),
      lt_min hτ1 (lt_min hτ2 (lt_min hτ3 (lt_min hτ4 (lt_min hτp (by norm_num))))),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))⟩
  refine ⟨τ₀, hτ₀0, fun τ hτ hτle => ⟨min σ1 (1/128) * τ,
    mul_pos (lt_min hσ1 (by norm_num)) hτ, fun r hr hv _ _ _ hrτ hrσ hsd hskd => ?_⟩⟩
  subst hr
  change r.n = k.n at en
  change r.φ = k.φ at eφ
  change r.csp = k.csp at ecsp
  change r.α = k.α at eα
  change r.c = k.c at ec
  change r.B = k.B at eB
  change r.aPred = k.aPred at ea
  change r.L = L at hcL
  change ∀ m ≤ 8, r.M m ≤ M₀ at hM₀le
  change 0 < r.Cc at hCc
  change 0 < r.ac at hac
  change ∀ τ, 0 < τ → τ ≤ τ4 → r.Cc * (4*CompactMargins.expMass r.ac +
    (4*CompactMargins.expMass r.ac)^2) * τ < 1/64 at hτ4m
  obtain ⟨-, -, -, -, htv, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, hCmove, hcDrop, hcPath, -⟩ := hv
  have hτ1' : τ ≤ τ1 := hτle.trans hτ₀1
  have hτ2' : τ ≤ τ2 := hτle.trans hτ₀2
  have hτ3' : τ ≤ τ3 := hτle.trans hτ₀3
  have hτp' : τ ≤ τp := hτle.trans hτ₀p
  have hτq : τ ≤ 1/4 := hτle.trans hτ₀q
  have hτm := hτ4m τ hτ (hτle.trans hτ₀4)
  obtain ⟨Ch, ch, b0, hCh, hch, cinput⟩ := cinput r eφ eα (ec ▸ hc) hCmove hcDrop hcPath htv
  have hσ : 0 < r.t.σ := htv.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨penCut⟩ := CompactPassProfileExists.proof (2*r.t.σ^2) (4*r.t.σ^2)
    (by have := pow_pos hσ 2; linarith)
  obtain ⟨wallCut⟩ := CompactPassProfileExists.proof 1 2 (by norm_num)
  have hrad : ConditionalRadii r.t τ1 σ1 := by
    refine ⟨hrτ ▸ hτ, hrτ ▸ hτ1', hσ, ?_, hrτ ▸ hsd, hskd⟩
    rw [hrτ]
    exact hrσ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hτ.le)
  have hστ : r.t.σ ≤ τ/128 :=
    hrσ.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) hτ.le).trans_eq (by ring))
  obtain ⟨b1, -, N₀, -, Cp, cp, -, inv⟩ := inv r.t htv hrad penCut wallCut r.j r.Ader Ch ch 1
    hCh hch one_pos
  obtain ⟨Cr, -, tm⟩ := tm α₀ hα₀ le_rfl 2 le_rfl
  obtain ⟨b2, -, tm⟩ := tm τ hτ hτ2'
  obtain ⟨CT, hCT⟩ : ∃ CT : ℝ,
      CT = max (max CL (2*Cm*(CompactMargins.expMass α₀*28)^3)) 1 := ⟨_, rfl⟩
  have hCT0 : 0 < CT := by
    rw [hCT]
    exact lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨H₀, hH0, hH1, hH2, hH3, hH4⟩ : ∃ H₀ : ℝ, b0 ≤ H₀ ∧ b1 ≤ H₀ ∧ b2 ≤ H₀ ∧
      (τ^2)⁻¹ ≤ H₀ ∧ 1 ≤ H₀ :=
    ⟨max b0 (max b1 (max b2 (max ((τ^2)⁻¹) 1))), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))),
      (le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))⟩
  refine ⟨CT, cL/(K^2*256), H₀, τ/16, hCT0, by positivity, hH4, by positivity, ?_⟩
  intro s hs D hH hD i V δ hδ hδτ hVδ
  obtain ⟨sn, sL, sH, sβ, sD₀, sR, smesh⟩ := s
  have hsn : sn = d+1 := hD.1.trans (en.trans hd)
  subst hsn
  have hsL : sL = L := hD.2.1.trans hcL
  subst hsL
  change H₀ ≤ sH at hH
  have hD' := hD
  obtain ⟨-, -, -, -, -, -, -, -, hOB, hCB, -⟩ := hD'
  have hbb : H₀ ≤ D.b i.val := hH.trans (hCB.2.2.1 i.val i.isLt.le)
  have hbτ : (r.t.τ^2)⁻¹ ≤ D.b i.val := by
    rw [hrτ]
    exact hH3.trans hbb
  have hbpos : 0 < D.b i.val := lt_of_lt_of_le one_pos (hH4.trans hbb)
  obtain ⟨hleg, -, -, -, -, hpred, hrow, -⟩ := hOB true i
  obtain ⟨hin, eres⟩ := cinput sL sH sβ sD₀ sR smesh hs D hD i (hH0.trans hbb) hbτ M₀ hM₀le
    trunc radial penCut wallCut
  rw [eres V]
  have hPB : ((⟨d+1, sL, sH, sβ, sD₀, sR, smesh⟩ : Schedule).grid hs true i).PredictionBound
      r.φ (D.K true i.castSucc) k.aPred k.B := by
    rw [← ea, ← eB]
    exact hpred
  have htrans := htr ((⟨d+1, sL, sH, sβ, sD₀, sR, smesh⟩ : Schedule).grid hs true i) r.φ
    (D.K true i.castSucc) hleg hL₂ hrow hPB
  have h3δ : 3*δ ≤ τ := by linarith
  have hTbond := fun x μ => (htrans (3*δ) (mul_pos (by norm_num) hδ) (h3δ.trans hτp') V hVδ
    x μ).2
  refine ⟨fun x μ => (hTbond x μ).trans (by linarith), ?_⟩
  obtain ⟨W, hW⟩ : ∃ W, W = stepCond r D i trunc radial penCut wallCut := ⟨_, rfl⟩
  rw [← hW] at hin ⊢
  have eWφ : W.φ = r.φ := by rw [hW]; rfl
  have eWt : W.tests = r.t := by rw [hW]; rfl
  have eWb : W.b = D.b i.val := by rw [hW]; rfl
  have eWK : W.incoming.K = D.K true i.castSucc := by rw [hW]; rfl
  have eWc : W.centres = (D.laws true).centres i := by rw [hW]; rfl
  have eWtr : W.trunc = trunc := by rw [hW]; rfl
  have hWτ : W.tests.τ = τ := by rw [eWt]; exact hrτ
  have hVτ : V ∈ chart τ := fun e => (hVδ e).trans_lt (by linarith)
  have hV2 : V ∈ chart (2*W.tests.τ) := fun e => (hVτ e).trans_le (by rw [hWτ]; linarith)
  have hinput : W.Input k.c k.B k.aPred k.csp r.M' r.p r.Cc r.ac Ch ch vh (fun _ => M₀)
      r.Ader r.j := by
    rw [← ec, ← eB, ← ea, ← ecsp]
    exact hin
  obtain ⟨hpred34, ⟨E, hE⟩, hall⟩ := inv _ rfl W (eWφ.trans eφ) eWt eWtr (by rw [hW]; rfl)
    (by rw [hW]; rfl) (by rw [hW]; rfl) (by rw [eWb]; exact hH1.trans hbb) hinput V
    (by rw [← eWt]; exact hV2)
  obtain ⟨zstar, hzmin, -, hz, hN, -⟩ := hall E hE
  have hnone := hN none (by simp)
  have hcentre : ∀ U : Config ((⟨d+1, sL, sH, sβ, sD₀, sR, smesh⟩ : Schedule).grid
      hs true i).Y (d+1), (∀ e, chord U e ≤ 2*τ) →
      (∀ x, ‖(W.centres U x : Amb (d+1)) - U (Grid.index _ x)‖ ≤ 1/4) ∧
      ∀ x μ, ‖(W.centres U (x + step _ _ μ) : Amb (d+1)) - W.centres U x‖ ≤ τ/4 := by
    obtain ⟨Sstar, hc'⟩ := hin.2.2.2.2.2.2.2.1
    refine near _ hleg (hL₃'.trans le_rfl) r.φ (D.K true i.castSucc) hrow hPB τ hτ hτ3'
      W.centres fun U hU x => ?_
    have h := (hc'.2.2.2.2 U (by rwa [hWτ]) x).2.2
    rw [hWτ, eWφ, eWK] at h
    exact h
  have key := step_tail hd2 W hinput hc hB hcs (show cs ≤ k.aPred by linarith) hL10 hvh.le
    hWτ hδ hδτ hτq (by rw [eWt]; exact hστ) hCc hac hτm (by rw [eWb]; exact hbpos) V hVδ
    (fun x μ => by
      rw [hWτ]
      have h := (htrans τ hτ hτp' V (fun e => (hVδ e).trans h3δ) x μ).2
      rw [← eWφ, ← eWK] at h
      exact h)
    hcentre (fun y => by
      have h := hpred34 y
      rw [← eφ, ← eWφ] at h
      exact h.le)
    E hE zstar hzmin (fun y => (hz y).2.le.trans (by rw [hrτ]; linarith)) hnone.1
    hnone.2.2.2.2.2.2 (N₀ := N₀) (CL := CL) (cL := cL) (K := K) (CT := CT) (α₀ := α₀) (Cm := Cm)
    (fun m hm => by
      have h := hN (some m) (fun m' hm'' => by cases hm''; exact hm)
      exact ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
    hα₀ hCm
    (fun hreg => by
      obtain ⟨-, ⟨z', -, hz'u, hz'b⟩, -⟩ := tm _ W rfl hWτ eWtr (by rw [eWb]; exact hH2.trans hbb)
        V hVτ E hreg
      exact ⟨z', hz'u, hz'b⟩)
    hCL.le hK (by rw [hCT]) (by rw [eWtr]; exact hspin)
  refine ⟨key.1, fun x => ?_⟩
  have h := key.2 x
  rw [eWb] at h
  rw [← eWφ, ← eWK]
  exact h

end SigmaModel.CalCancelLocalisation
