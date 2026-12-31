module

public import SigmaModel.Proofs.Exp.WeightFactor.PairBuilder
public import SigmaModel.Proofs.Exp.WeightFactor.SelectionActual

/-! # Choose the input distance after fixing the geometry and selection
(L7055–L7059, L7073–L7092). -/

public section

namespace SigmaModel.WeightFactor

open Classical MeasureTheory IntegralBase

private theorem pairOutputLocal {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {𝕜 : Type} [RCLike 𝕜] {p : PairParameters n G G'} {C : Finset (StepLabel G G')}
    {D Dw : ℝ} (b : PairFactors p C D Dw 𝕜)
    (hX : ∀ (choice : G' → Option Lattice) (q : Config G n),
      DependsOn (fun V => b.X.integrand (b.X.selections.support C) C V choice q)
        (b.X.selections.support C : Set G'))
    (hY : ∀ (choice : G' → Option Lattice) (q : Config G n),
      DependsOn (fun V => b.Y.integrand (b.Y.selections.support C) C V choice q)
        (b.Y.selections.support C : Set G')) :
    let B := b.Y.selections.support C
    let m := StepOn.patternOf C
    let Q := b.Y.drawn B m → Option b.Y.g.block
    (∀ (v : Q) q, DependsOn (fun V => b.X.integrand B C V (b.Y.choice B m v) q)
      (B : Set G')) ∧
    (∀ (v : Q) q, DependsOn (fun V => b.Y.integrand B C V (b.Y.choice B m v) q)
      (B : Set G')) := by
  intro B m Q
  refine ⟨?_,?_⟩
  · intro v q
    have hregion := b.regionX.symm.trans b.region
    have H := hX (b.Y.choice B m v) q
    rw [hregion] at H
    exact H
  · intro v q
    exact hY (b.Y.choice B m v) q

/-- The regular-step estimates with fixed constants imply the corrected factor modulus. -/
theorem fixedStep (campaign : CampaignInputs) (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n)
    (hCl : Cl.IsValid) (md : ℕ)
    (hLaw : Uniformly n Cl (Stepwise true n (fun _ K r _ _ X =>
      ∀ C, LawTransfer X C r md K))) (powers : Fin 11 → ℕ) (Ks : Fin 11 → ℝ)
    (hKs : ∀ i, 1 ≤ Ks i) (L : ℕ) (σ : ℕ → ℕ → ℝ) (U a W Kc P H : ℝ) (k : ℕ)
    (ha : 0 < a) (hW : 1 ≤ W) (hKc : 1 ≤ Kc)
    (J : ℝ) (hJ : campaignScale Cl L Ks W Kc ≤ J)
    (hRun : ∀ X : StepData, X.IsRegular Cl n L σ U W Kc P H k →
      X.IsLarge (campaignPower powers) (campaignScale Cl L Ks W Kc) ∧
      ∀ i, (campaignInputList campaign n Cl hn hCl md hLaw i).Q
        (powers i) (Ks i) X)
    (G G' : Type) [AddCommGroup G] [AddCommGroup G']
    (g : StepGrid) (T : Periods G) (T' : Periods G') (C : Finset (StepLabel G G'))
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ t : ℝ, 0 < t ∧ ∀ X X' : StepData, X.g = g → X.IsRegular Cl n L σ U W Kc P H k →
      X'.IsRegular Cl n L σ U W Kc P H k → X.IsNear X' a σ t →
      ∀ (𝕜 : Type) [RCLike 𝕜] (F : TermFamily 𝕜 n G) (Kf : WeightFamily 𝕜 n G) (δ κ : ℝ),
      let Y : StepOn 𝕜 n G G' := ⟨X,T,T',F,Kf⟩
      let Y' : StepOn 𝕜 n G G' := ⟨X',T,T',F,Kf⟩
      Y.IsRegular 8 J δ κ true → Y'.IsRegular 8 J δ κ true → Y.ValidSel C →
      Y.WeightWithIntegrable Y' C → SelectionDifferenceLe Y C (Y.weightWith Y' C)
        (Y'.selections.weight C) τ := by
  by_cases hex : ∃ X : StepData, X.g = g ∧ X.IsRegular Cl n L σ U W Kc P H k
  swap
  · exact ⟨1,zero_lt_one,fun X X' hg hx _ _ => (hex ⟨X,hg,hx⟩).elim⟩
  obtain ⟨X₀,hg₀,hreg₀⟩ := hex
  let ref : StepOn ℝ n G G' := ⟨X₀,T,T',0,0⟩
  let p : PairParameters n G G' := {
    ref := ref
    region := ref.selections.support C
    marks := StepOn.patternOf C
    Cl := Cl
    valid := hCl
    L := L
    k := k
    σ := σ
    U := U
    W := W
    Kc := Kc
    P := P
    H := H
    rate := a
    rate_nonneg := ha.le
    precK := Ks 0
    precK_one := hKs 0 }
  let S := campaignScale Cl L Ks W Kc
  have hS : 32 ≤ S := le_max_left _ _
  have hSc : 8*Kc ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hpwr : 1 ≤ campaignPower powers := by unfold campaignPower; omega
  have hlarge₀ := (hRun X₀ hreg₀).1
  have hangle₀ := large_angle hlarge₀ hpwr hS (by rw [hreg₀.scaleK]; exact hSc)
    (by rw [hreg₀.scaleK]; linarith)
  have hAngles : p.Angles := by
    refine ⟨?_,?_,?_,?_,hKc⟩
    · change 0 < stepU n L H P k
      rw [← hreg₀.scaleU.1]
      exact hlarge₀.ratioU.1
    · change 0 < stepU n L H P (k-1)
      rw [← hreg₀.scaleU.2]
      exact hlarge₀.ratioU.1.trans_le hlarge₀.ratioU.2.1
    · change stepU n L H P (k-1) ≤ 2*stepU n L H P k
      rw [← hreg₀.scaleU.2,← hreg₀.scaleU.1]
      exact hlarge₀.ratioU.2.2
    · change 8*stepU n L H P (k-1) ≤ 1
      rw [← hreg₀.scaleU.2]
      exact hangle₀.1
  have hSmall : p.Kc*p.u ≤ 1/4 := by
    change Kc*stepU n L H P k ≤ 1/4
    rw [← hreg₀.scaleK,← hreg₀.scaleU.1]
    exact hangle₀.2
  obtain ⟨K₀,hK₀,hRef,hWin⟩ := p.normalization_budget_exists
  obtain ⟨K,hKK,hWalk⟩ := p.walk_budget_exists (Ks 1) K₀
  have hK := hK₀.mono (p := p) hKK
  obtain ⟨D,hD,hcut⟩ := cutoff_jets n W Kc (zero_lt_one.trans_le hW) (zero_lt_one.trans_le hKc)
  obtain ⟨A,hA,τ₀,hτ₀,hPoint⟩ := p.integrandAllOrders (by omega) hAngles
    (D := D) hK hWalk (zero_le_one.trans (hKs 1)) (hRef.trans hKK) (hWin.trans hKK) hSmall C
  let M := Ks 8*(1+p.freeCount)^powers 8
  let Q := p.drawBound+8*(p.drawBound*(Ks 7*(p.bigBound+p.freeCount)^md*M))*p.anchorBound^7
  have hfree : 0 ≤ p.freeCount := by unfold PairParameters.freeCount; positivity
  have hbig : 0 ≤ p.bigBound := by
    have H := zero_le_one.trans hlarge₀.normal.big
    simpa only [StepData.big,hreg₀.scaleM.1,hreg₀.scaleP,PairParameters.bigBound,p] using H
  have hdraw : 0 ≤ p.drawBound := by unfold PairParameters.drawBound; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity [hKs 8]
  have hAnchor := p.anchor_one
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity [hKs 7]
  let t := min (1/4:ℝ) (min τ₀ (τ/(1+A*Q)))
  have ht : 0 < t := lt_min (by norm_num) (lt_min hτ₀ (div_pos hτ (by positivity)))
  have ht4 : 4*t ≤ 1 := by linarith [show t ≤ 1/4 from min_le_left _ _]
  have ht₀ : t ≤ τ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have htτ : t ≤ τ/(1+A*Q) := (min_le_right _ _).trans (min_le_right _ _)
  have hτbound : A*Q*t ≤ τ := by
    have hh := (le_div_iff₀ (show 0 < 1+A*Q by positivity)).mp htτ
    nlinarith only [hh,ht.le]
  refine ⟨t,ht,?_⟩
  intro X X' hg hx hx' hnear 𝕜 _ F Kf δ κ Y Y' hy hy' hValid hMixed
  have hcommon : Common Y Y' := common_of_near hnear T T' F Kf
  obtain ⟨hlarge,hest⟩ := hRun X hx
  obtain ⟨hlarge',hest'⟩ := hRun X' hx'
  have hangle := large_angle hlarge hpwr hS (by rw [hx.scaleK]; exact hSc)
    (by rw [hx.scaleK]; linarith)
  have hangle' := large_angle hlarge' hpwr hS (by rw [hx'.scaleK]; exact hSc)
    (by rw [hx'.scaleK]; linarith)
  have hcutX : ∀ s, CutoffJets Y s D := fun s => hcut Y s hx.scaleW hx.scaleK
    hlarge.ratioU.1 (by linarith [hangle.1,hlarge.ratioU.2.1]) hlarge.ratioU.2.2
  have hcutY : ∀ s, CutoffJets Y' s D := fun s => hcut Y' s hx'.scaleW hx'.scaleK
    hlarge'.ratioU.1 (by linarith [hangle'.1,hlarge'.ratioU.2.1]) hlarge'.ratioU.2.2
  let sx : StepAvailable campaign p hn md hLaw powers Ks Y δ κ D :=
    ⟨hx,hy.mono hJ,hlarge,hest,hcutX⟩
  let sy : StepAvailable campaign p hn md hLaw powers Ks Y' δ κ D :=
    ⟨hx',hy'.mono hJ,hlarge',hest',hcutY⟩
  have hxgeo : RegionalAgreement (realStep Y) p.ref := by
    refine ⟨hg.trans hg₀.symm,rfl,rfl,?_⟩
    exact hx.scaleM.1.trans hreg₀.scaleM.1.symm
  have hygeo : RegionalAgreement (realStep Y') p.ref := by
    have H : Common (realStep Y) (realStep Y') := realStep_common hcommon
    refine ⟨?_,?_,?_,?_⟩
    · rw [H.same]; exact hxgeo.grid
    · rw [H.same]; exact hxgeo.fine
    · rw [H.same]; exact hxgeo.coarse
    · rw [H.same]; exact hxgeo.scale
  have hRegion : p.region = Y'.selections.support C := (hygeo.support C).symm
  obtain ⟨b,hbX,hbY,hbt⟩ := pairFactors_exists sx sy hKs hW hKc rfl ht.le ht4
    hnear hcommon hxgeo hangle.1 C hRegion rfl
  have hValid' := (hcommon.validSel C).mp hValid
  have hYInt := sy.selfIntegrable C hValid'
  have hMoment V := sy.moment hKs C V
  have hLocalX (A : G' → Option Lattice) (q : Config G n) :=
    sx.outputLocal C A q
  have hLocalY (A : G' → Option Lattice) (q : Config G n) :=
    sy.outputLocal C A q
  have hMix : b.X.WeightWithIntegrable b.Y C := by simpa only [hbX,hbY] using hMixed
  have hSelf : b.Y.WeightWithIntegrable b.Y C := by simpa only [hbY] using hYInt
  have hLaw' : LawTransfer b.Y C 8 md (Ks 7) := by simpa only [hbY] using sy.law C
  have hMom (V : Config G' n) : Integrable (fun Z => (1+noiseSize b.Y C V Z)^md)
      (b.Y.noise n (b.Y.selections.support C) (StepOn.patternOf C)) ∧
      ∫ Z, (1+noiseSize b.Y C V Z)^md ∂b.Y.noise n (b.Y.selections.support C)
        (StepOn.patternOf C) ≤ M := by
    have H := hMoment V
    rw [← hbY] at H
    have hK8 : 0 ≤ Ks 8 := zero_le_one.trans (hKs 8)
    exact ⟨H.1,H.2.trans (by
      dsimp [M]; gcongr; exact b.read_le)⟩
  obtain ⟨hOutX,hOutY⟩ := pairOutputLocal b
    (fun choice q => by rw [hbX]; exact hLocalX choice q)
    (fun choice q => by rw [hbY]; exact hLocalY choice q)
  have ht' : b.data.t ≤ τ₀ := by rw [hbt]; exact ht₀
  have hP (V : Config G' n) (q : Config G n) (choice : G' → Option Lattice)
      (hV : b.Y.GoodOutput C V) (hc : ∀ y k, choice y = some k → k ∈ b.Y.g.block)
      (j : ℕ) (hj : j ≤ 8) (hn : ¬hasOutput p.marks ∨ j = 0)
      (A' : Fin j → G' → Skew n) (hA' : UnitDirections b.Y A') :=
    hPoint b V q choice ht' hV hc j hj hn A' (by
      simpa only [UnitDirections,b.angleY] using hA')
  have hval : p.drawBound*(A*t) ≤ τ := by
    refine le_trans ?_ hτbound
    dsimp [Q]
    nlinarith only [mul_nonneg (mul_nonneg hA ht.le)
      (show 0 ≤ 8*(p.drawBound*(Ks 7*(p.bigBound+p.freeCount)^md*M))*p.anchorBound^7 by
        positivity [hKs 7])]
  have hjet : 8*(p.drawBound*(Ks 7*(p.bigBound+p.freeCount)^md*M*(A*t)))*p.anchorBound^7 ≤ τ := by
    refine le_trans ?_ hτbound
    dsimp [Q]
    nlinarith only [mul_nonneg (mul_nonneg hA ht.le) hdraw]
  have H := b.selection_modulus (by omega) hAngles (zero_le_one.trans (hKs 7)) hM
    (mul_nonneg hA ht.le) (by rw [b.big_eq]; exact hbig) hLaw' hMix hSelf
    hOutX hOutY
    hMom (fun V q choice hv hc j hj hn A' ha' => by
      simpa only [b.region,b.marks,hbt] using hP V q choice hv hc j hj hn A' ha') hval hjet
  simpa only [hbX,hbY] using H

end SigmaModel.WeightFactor



