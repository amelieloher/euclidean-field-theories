module

public import SigmaModel.Statements.Gap.Split
public import SigmaModel.Statements.Gap.SplitGrad
public import SigmaModel.Statements.Gap.Readout
public import SigmaModel.Statements.Cal.Sampling
public import SigmaModel.Statements.Cal.Reference
public import SigmaModel.Statements.Cal.Assembly
public import SigmaModel.Statements.Gap.SumAssembly
public import SigmaModel.Proofs.Gap.ReadoutTools

/-!
# `GapChainReadout.Stmt` from the statements of the single parts
P2:L6246–6275, L6292–6297. The thresholds of all parts are combined before H.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open Compact Stiff Gap Grad Del Hist

/-- The chain readout of t.gap.lower (P2:L6246–6275, L6292–6297) from the seven statements of the
split and the sampling statements of Cal. -/
theorem GapChainReadout.proof_of (setup : GapChainSetup.Stmt) (pred : GapChainPrediction.Stmt)
    (rev : GapChainReverse.Stmt) (res : GapChainResidual.Stmt) (scale : GapChainScale.Stmt)
    (init : GapChainInitial.Stmt) (proj : GapChainProjection.Stmt)
    (samp : CalSamplingPieces.Stmt) (refLaw : CalReferenceLaw.Stmt) :
    GapChainReadout.Stmt := by
  intro n hn a ha P hP meshMin pathChord _
  obtain ⟨aMin,haMin,hsamp⟩ := samp n hn
  have hK : ∀ a₂ : ℝ, ∃ K₀ : ℕ, aMin ≤ a₂ → ∀ K ≥ K₀, ∀ cut : PassProfile 1 2,
      ∃ cK : ℝ, 0 < cK ∧ ∃ S : Cal.Samplers n, S.PiecesValid K a₂ cut cK := by
    intro a₂
    by_cases h : aMin ≤ a₂
    · obtain ⟨K₀,-,h'⟩ := hsamp a₂ h
      exact ⟨K₀,fun _ => h'⟩
    · exact ⟨0,fun h' => absurd h' h⟩
  choose K₀ hK₀ using hK
  obtain ⟨acMax,hacMax,pred⟩ := pred
  obtain ⟨L,r₀,hcv,⟨hPr,hpred,hres,hscale,hproj⟩,hacr,hcm,hmm,hT,hAder,hs₀,hsp,H₁,hH₁,hchain⟩ :=
    setup n hn a ha _ (Cal.forLargeRules_and hP (Cal.forLargeRules_and pred
        (Cal.forLargeRules_and res (Cal.forLargeRules_and scale proj)))) acMax hacMax aMin
      (fun a₂ => max (meshMin a₂) (K₀ a₂)) pathChord
  obtain ⟨Cpred,Cquad,hCp,hCq,hp1,hp2,hp3,hpred⟩ := hpred hacr
  obtain ⟨Ch,ch,vh,Ctail,ctail,atail,hCh,hch,hvh,hCt,hct,hat,hres⟩ := hres
  obtain ⟨Kvel,mB,hKv,hmB,hproj⟩ := hproj
  obtain ⟨cK,hcK,Sm,hSm⟩ := hK₀ r₀.a₂ hcm r₀.t.mesh ((le_max_right _ _).trans hmm) r₀.cut
  let r : Del.Rules n L := {r₀ with
    Kvel := Kvel, metricBound := mB, Cpred := Cpred, Cquad := Cquad, τzero := r₀.t.τ/16,
    Ch := Ch, ch := ch, vh := vh, Ctail := Ctail, ctail := ctail, atail := atail}
  have hcal : calRules r a = calRules r₀ a := by simp only [calRules, r]
  have hr : r.Valid := by
    obtain ⟨v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22,v23,v24,
      v25,v26,v27,v28,v29,v30,v31,v32,v33,v34,f1,f2,f3,f4⟩ := hcv
    have hτ : 0 < r₀.t.τ := v5.2.2.2.2.1
    exact ⟨v1,v2,v3,v4,v5,v14,v15,v16,v17,v18,v19,v20,v21,v8,
        v9,v10,v28,v29,v30,v31,v23,v24,v25,v26,v27,
      hAder,v32,v33,v34,hKv,hmB,hsp,hCh,hch,hvh,hCt,hct,hat,hCp,hCq,div_pos hτ (by norm_num),
      show r₀.t.τ/16 < r₀.t.τ/8 by linarith,hT,hp1,hp2,hp3,v12,v7,hs₀,f1,f2,f3,f4⟩
  obtain ⟨hmet,hproj⟩ := hproj n L r a hcal rfl rfl
  obtain ⟨Hm,hHm,hmet⟩ := hmet
  obtain ⟨uMax,cMax,hu,hc,hua,hproj⟩ := hproj hr
  obtain ⟨Hp,hHp,hpred⟩ := hpred n L r a hcal rfl rfl
  obtain ⟨Hk,hHk,hrev⟩ := rev n L r hr
  obtain ⟨Bi,Hi,hBi,hHi,hinit⟩ := init n L r a hr (by rw [hcal]; exact hcv)
  obtain ⟨Hr,hHr,hRef⟩ := refLaw (calRules r a) hcv
  have hres' := Gap.threeControls_of r a _ hcal hres
  obtain ⟨Ht,hHt,hres'⟩ := hres'
  refine ⟨L,r,hr,hPr,hcv,(le_max_left _ _).trans hmm,cK,Sm,hcK,hSm,uMax,cMax,hu,hc,hua,?_⟩
  intro u c hu0 hu1 hc0 hc1
  obtain ⟨E',Bp,Hq,hE',hBp,hHq,hproj⟩ := hproj u c hu0 hu1 hc0 hc1
  obtain ⟨Bs,Hs,hBs,hHs,hscale⟩ := hscale n L r a hcal hr E' hE'
  let B := max Bs (max Bi Bp)
  have hB1 : Bs ≤ B := le_max_left _ _
  have hB2 : Bi ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB3 : Bp ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  let H₀ := max H₁ (max Hm (max Hp (max Hk (max Hi (max Hr (max Ht (max Hq Hs)))))))
  refine ⟨E',B,H₀,hE',hBs.trans hB1,hH₁.trans (le_max_left _ _),?_⟩
  intro H hH
  have hH' : H₁ ≤ H ∧ Hm ≤ H ∧ Hp ≤ H ∧ Hk ≤ H ∧ Hi ≤ H ∧ Hr ≤ H ∧ Ht ≤ H ∧ Hq ≤ H ∧ Hs ≤ H := by
    simpa only [H₀,ge_iff_le,max_le_iff] using hH
  obtain ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9⟩ := hH'
  obtain ⟨β₀,hβ₀,hchain⟩ := hchain H g1
  refine ⟨β₀,hβ₀,?_⟩
  intro β hβ R hR3 hR
  obtain ⟨hs,D,hin,hsch,hst,hmar,hmat,happ⟩ := hchain β hβ R hR3 hR
  have hD : r.ChainValid D := Gap.chainValid_of r D a hin hst (hmet H g2 β R hs D hin)
    (hpred H g3 β R hs D hin hsch)
  obtain ⟨K,hK⟩ := hrev H g4 β R hs D hD
  obtain ⟨A₀,hA₀⟩ := happ false
  obtain ⟨A₁,hA₁⟩ := happ true
  obtain ⟨E₀,hE0s,-,hE0⟩ := hRef (r.schedule H β R) hs D g6 hin false A₀ hA₀ Sm cK hcK hSm
  obtain ⟨E₁,hE1s,-,hE1⟩ := hRef (r.schedule H β R) hs D g6 hin true A₁ hA₁ Sm cK hcK hSm
  have hHpos : 0 < H := lt_of_lt_of_le (by linarith) g1
  have hβpos : 0 < β := hHpos.trans_le (hβ₀.trans hβ)
  have hsc := hscale H g9 β R hs D hD
  have hbpos : ∀ i : Fin ((r.schedule H β R).J+1), 0 < D.b i.val := fun i =>
    hHpos.trans_le (hsc.2.2.2.2.1 i.val (by omega)).1
  refine ⟨hs,D,hD,Gap.threeClause r Sm hs D (hres' H g7 β R hs D hin hst),hmar,hmat,
    gapScaleControl_mono (by linarith) hB1 hHpos hsc,K,hK,E₀,E₁,hE0,hE1,hE0s,hE1s,?_⟩
  · intro f hf hfs
    obtain ⟨hi1,hi2,hi3⟩ := hinit H g5 β R hs D hin hD K hK f hf hfs
    have hPn : ∀ i, 0 ≤ Pcost D r.φ r.t r.Kvel K f i := fun i => Gap.Pcost_nonneg D _ _ _ K f i
    have hRn : ∀ i, 0 ≤ Rcost D r.φ r.t K f u i := fun i => Gap.Rcost_nonneg D _ _ K f u i
    refine ⟨hi1,hi2.trans (mul_le_mul_of_nonneg_right hB2 hi1),
      hi3.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB2 hi1) hβpos.le),hPn,?_⟩
    intro i
    obtain ⟨hs1,hs2⟩ := hproj H g8 β R hs D hin hD K hK f hf hfs i
    refine ⟨hRn i,hs1.trans (add_le_add le_rfl ?_),hs2.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB3 (Real.exp_pos _).le) (hRn i)
    · exact mul_le_mul_of_nonneg_right hB3
        (add_nonneg (div_nonneg (hPn i.castSucc) (hbpos i.castSucc).le) (hRn i))

end SigmaModel
