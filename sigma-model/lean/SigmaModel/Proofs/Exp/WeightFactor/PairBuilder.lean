module

public import SigmaModel.Proofs.Exp.WeightFactor.ContextSetup
public import SigmaModel.Proofs.Exp.WeightFactor.PairFactors
import SigmaModel.Proofs.Step.FormalContraction.Adapted

/-! # The local factor comparison context instantiated on two given regular steps (L7073–L7092). -/

public section

namespace SigmaModel.WeightFactor

open Classical MeasureTheory IntegralBase

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G'] {𝕜 : Type} [RCLike 𝕜]

/-- The inherited estimates for a single step, before varying any spin or chart. -/
structure StepAvailable (h : CampaignInputs) (p : PairParameters n G G') (hn : 3 ≤ n)
    (md : ℕ) (hLaw : Uniformly n p.Cl (Stepwise true n (fun _ K r _ _ X =>
      ∀ C, LawTransfer X C r md K))) (m : Fin 11 → ℕ) (K : Fin 11 → ℝ)
    (X : StepOn 𝕜 n G G') (δ κ D : ℝ) : Prop where
  data : p.Reg X.toStepData
  regular : X.IsRegular 8 (campaignScale p.Cl p.L K p.W p.Kc) δ κ true
  large : X.toStepData.IsLarge (campaignPower m) (campaignScale p.Cl p.L K p.W p.Kc)
  estimates : ∀ i, (campaignInputList h n p.Cl hn p.valid md hLaw i).Q
    (m i) (K i) X.toStepData
  cut : ∀ s, CutoffJets X s D

namespace StepAvailable

variable {h : CampaignInputs} {p : PairParameters n G G'} {hn : 3 ≤ n} {md : ℕ}
    {hLaw : Uniformly n p.Cl (Stepwise true n (fun _ K r _ _ X =>
      ∀ C, LawTransfer X C r md K))} {m : Fin 11 → ℕ} {K : Fin 11 → ℝ}
    {X : StepOn 𝕜 n G G'} {δ κ D : ℝ}
    (s : StepAvailable h p hn md hLaw m K X δ κ D)

include s

theorem readScales : ExpRegion.ReadScales X.toStepData :=
  s.estimates 10 𝕜 G G' X 8 δ κ rfl
    (s.regular.mono (campaignScale_const p.Cl p.L K p.W p.Kc 10))

theorem factorBounds (hK : ∀ i, 1 ≤ K i) (hW : 1 ≤ p.W) (hKc : 1 ≤ p.Kc) :
    Nonempty (FactorBounds X D) := by
  have hk₄ := s.estimates 4 𝕜 G G' X 8 δ κ rfl
    (s.regular.mono (campaignScale_const p.Cl p.L K p.W p.Kc 4))
  have hk₅ := s.estimates 5 𝕜 G G' X 8 δ κ rfl
    (s.regular.mono (campaignScale_const p.Cl p.L K p.W p.Kc 5))
  exact factorBounds_of_regular X s.regular s.readScales s.large (hK 4) (hK 5)
    (campaignScale_const p.Cl p.L K p.W p.Kc 4) (campaignScale_const p.Cl p.L K p.W p.Kc 5)
    (campaignPower_le m 4) (campaignPower_le m 5) s.data.sym
    (by rw [s.data.scaleW]; linarith) (by rw [s.data.scaleK]; linarith) s.cut hk₄ hk₅

theorem precision (hKp : p.precK = K 0) :
    IsWindowPrecision X.prec X.T.dist p.precK⁻¹ p.precK p.precK⁻¹ X.range := by
  rw [hKp]
  exact s.estimates 0 G G' X.T X.T' s.regular.coarse

theorem plane (hKp : p.precK = K 0) :
    IsWindowPrecision ((X.cutO.fold Periods.plane Periods.plane).gram
      Periods.plane.step X.S.c₀) Periods.plane.dist p.precK⁻¹ p.precK p.precK⁻¹ X.range := by
  rw [hKp]
  exact s.estimates 0 Lattice Lattice Periods.plane Periods.plane
    (FormalContraction.plane_coarse X.g)

theorem walkDomain (hK : ∀ i, 1 ≤ K i) (C : Finset (StepLabel G G'))
    (hRegion : p.region = X.selections.support C) (hMarks : p.marks = StepOn.patternOf C)
    (V : Config G' n) (q : Config G n) (hV : X.GoodOutput C V)
    (k : TermKind) (o : G') (P : Finset G') (i : Fin 3)
    (hk : k = .res ∨ ∃ j, k = .mat j) (hl : StepLabel.term k o P i ∈ C)
    (R : Finset G') (hR : R ∈ P.powerset) :
    RegionalWalk (realStep X) ⟨p.region,p.marks,V,q⟩ R (K 1) := by
  let st : StepState n G G' := ⟨p.region,p.marks,V,q⟩
  have hWide := wide_term_subset X k o P R i (Finset.mem_powerset.mp hR) hk
  have hsupp : X.supp (.term k o P i) ⊆ st.B := by
    change X.supp (.term k o P i) ⊆ p.region
    rw [hRegion]; exact Finset.subset_biUnion_of_mem _ hl
  have hGood : X.IsGood st (X.supp (.term k o P i)) := by
    intro e he hm
    exact hV _ hl e he (by simpa only [st,hMarks] using hm)
  have hWindow := s.estimates 1 𝕜 G G' X 8 δ κ rfl
    (s.regular.mono (campaignScale_const p.Cl p.L K p.W p.Kc 1)) st R
  have hMatrix := s.estimates 2 𝕜 G G' X 8 δ κ rfl
    (s.regular.mono (campaignScale_const p.Cl p.L K p.W p.Kc 2)) st R
    (hWide.trans hsupp) (good_subset X st hWide hGood)
  have hScalar := s.estimates 3 𝕜 G G' X 8 δ κ rfl
    (s.regular.mono (campaignScale_const p.Cl p.L K p.W p.Kc 3)) st R
  exact regionalWalk_of_domain (realStep X) st R (K 1) (K 2) (m 2)
    (hK 1) (hK 2) hWindow hMatrix hScalar

theorem markedAt (hK : ∀ i, 1 ≤ K i) (C : Finset (StepLabel G G'))
    (hRegion : p.region = X.selections.support C) (hMarks : p.marks = StepOn.patternOf C)
    (V : Config G' n) (q : Config G n) (hV : X.GoodOutput C V) (hno : ¬hasOutput p.marks)
    (act : Finset (EdgeOf G)) (choice : G' → Option Lattice)
    (hc : ∀ y k, choice y = some k → k ∈ X.g.block) :
    JetAt 8 X.u' (fun W => X.marked ⟨p.region,p.marks,W,q⟩ act choice) V 1 := by
  have hno' : ¬hasOutput (StepOn.patternOf C) := hMarks ▸ hno
  obtain ⟨hp,hg,hm,_⟩ := state_good_any X hno'
    (shortGraph_of_noOutput X C V hV hno') q
  have H := s.estimates 6 𝕜 G G' X 8 δ κ rfl
    (s.regular.mono (campaignScale_const p.Cl p.L K p.W p.Kc 6))
    ⟨X.selections.support C,StepOn.patternOf C,V,q⟩ act choice hc hp hg
    (fun h => (hm h).elim) hm
  rw [← hRegion,← hMarks] at H
  have H' : Real.exp (-X.p^2/(K 6)*p.marks.card) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (zero_le_one.trans (hK 6))) (Nat.cast_nonneg _))
  exact ⟨H.1,fun j hj A ha => (H.2 j hj A ha).trans H'⟩

theorem law (C : Finset (StepLabel G G')) : LawTransfer X C 8 md (K 7) :=
  s.estimates 7 𝕜 G G' X 8 δ κ rfl
    (s.regular.mono (campaignScale_const p.Cl p.L K p.W p.Kc 7)) C

theorem moment (hK : ∀ i, 1 ≤ K i) (C : Finset (StepLabel G G')) (V : Config G' n) :
    Integrable (fun Z => (1+noiseSize X C V Z)^md) (X.noise n (X.selections.support C)
      (StepOn.patternOf C)) ∧
    ∫ Z, (1+noiseSize X C V Z)^md ∂X.noise n (X.selections.support C) (StepOn.patternOf C) ≤
      K 8*(1+(readSites X (X.selections.support C) C).card)^m 8 :=
  moment_bound_of_failure X C V md (m 8) (K 8) (zero_le_one.trans (hK 8))
    (s.estimates 8 𝕜 G G' X 8 δ κ rfl
      (s.regular.mono (campaignScale_const p.Cl p.L K p.W p.Kc 8)))

theorem outputLocal (C : Finset (StepLabel G G')) (A : G' → Option Lattice) (q : Config G n) :
    DependsOn (fun V => X.integrand (X.selections.support C) C V A q)
      (X.selections.support C : Set G') := by
  have hJ : 40*(p.L:ℝ)*p.Cl.R ≤ campaignScale p.Cl p.L K p.W p.Kc := by
    unfold campaignScale
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  exact integrand_out_local X C s.readScales s.regular.coarse
    (s.large.ratioU.1.trans_le s.large.ratioU.2.1)
    (output_read_scale X p.valid s.data s.large hJ
      (zero_le_one.trans (campaignScale_one p.Cl p.L K p.W p.Kc))) A q

theorem selfIntegrable (C : Finset (StepLabel G G')) (hC : X.ValidSel C) :
    X.WeightWithIntegrable X C := by
  apply self_integrable X C (by omega)
  intro V hv A
  exact s.estimates 9 𝕜 G G' X 8 δ κ rfl
    (s.regular.mono (campaignScale_const p.Cl p.L K p.W p.Kc 9)) C
    (X.selections.support C) V A hC (Finset.Subset.refl _) hv

end StepAvailable

/-- All nearby comparison fields of both steps are now supplied by their regularity estimates. -/
theorem pairFactors_exists {h : CampaignInputs} {p : PairParameters n G G'} {hn : 3 ≤ n}
    {md : ℕ} {hLaw : Uniformly n p.Cl (Stepwise true n (fun _ K r _ _ X =>
      ∀ C, LawTransfer X C r md K))} {m : Fin 11 → ℕ} {K : Fin 11 → ℝ}
    {X Y : StepOn 𝕜 n G G'} {δ κ D t : ℝ}
    (hX : StepAvailable h p hn md hLaw m K X δ κ D)
    (hY : StepAvailable h p hn md hLaw m K Y δ κ D)
    (hK : ∀ i, 1 ≤ K i) (hW : 1 ≤ p.W) (hKc : 1 ≤ p.Kc)
    (hKp : p.precK = K 0) (ht : 0 ≤ t) (ht' : 4*t ≤ 1)
    (hnear : X.toStepData.IsNear Y.toStepData p.rate p.σ t)
    (hcommon : Common X Y) (hgeom : RegionalAgreement (realStep X) p.ref)
    (hsmall : 8*X.u' ≤ 1)
    (C : Finset (StepLabel G G')) (hRegion : p.region = Y.selections.support C)
    (hMarks : p.marks = StepOn.patternOf C) :
    ∃ b : PairFactors p C D (K 1) 𝕜, b.X = X ∧ b.Y = Y ∧ b.data.t = t := by
  obtain ⟨fX⟩ := hX.factorBounds hK hW hKc
  obtain ⟨fY⟩ := hY.factorBounds hK hW hKc
  let d : p.Data := {
    X := realStep X
    Y := realStep Y
    t := t
    nonneg := ht
    small := ht'
    geometry := hgeom
    common := realStep_common hcommon
    regular := hX.data
    regular' := hY.data
    near := hnear
    coarse := hX.regular.coarse
    coarse' := hY.regular.coarse
    precision := hX.precision hKp
    precision' := hY.precision hKp
    strength := hX.large.normal.strength
    positiveU := hX.large.ratioU.1
    ratioU := hX.large.ratioU.2.1
    smallU := hsmall }
  have hRegionX : p.region = X.selections.support C := by
    have he : X.selections.support C = Y.selections.support C := by rw [hcommon.same]; rfl
    exact hRegion.trans he.symm
  let b : PairFactors p C D (K 1) 𝕜 := {
    X := X
    Y := Y
    data := d
    realX := rfl
    realY := rfl
    common := hcommon
    region := hRegion
    marks := hMarks
    boundsX := fX
    boundsY := fY
    planeX := hX.plane hKp
    planeY := hY.plane hKp
    walkX := fun V q hV k o P i hk hl R hR =>
      hX.walkDomain hK C hRegionX hMarks V q ((hcommon.goodOutput C V).mpr hV) k o P i hk hl R hR
    walkY := fun V q hV k o P i hk hl R hR =>
      hY.walkDomain hK C hRegion hMarks V q hV k o P i hk hl R hR
    markedX := fun V q act A hV hno hc =>
      hX.markedAt hK C hRegionX hMarks V q ((hcommon.goodOutput C V).mpr hV) hno act A hc
    markedY := fun V q act A hV hno hc =>
      hY.markedAt hK C hRegion hMarks V q hV hno act A hc }
  exact ⟨b,rfl,rfl,rfl⟩

end SigmaModel.WeightFactor
