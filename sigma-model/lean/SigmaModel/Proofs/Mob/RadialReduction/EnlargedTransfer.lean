module

public import SigmaModel.Proofs.Mob.RadialReduction.CutoffTransfer
public import SigmaModel.Proofs.Spin.Prediction.TransferAtLevel
public import SigmaModel.Statements.Spin.Output
public import SigmaModel.Proofs.Mob.RadialReduction.WindowBudget

/-!
# Enlarged scalar transfer with the field retained
L5196–L5210 and L5222–L5225. The radius multiplier is arbitrary and the
spatial support of the weak field is retained for the product estimate.
-/

public section

namespace SigmaModel.MobRadialReduction

open Bg MeasureTheory
open scoped ENNReal NNReal Matrix

/-- A radius-multiplier transfer with a spatial bound in its literal form
(the coefficient in the exponential is kept independent of the moment). -/
@[expose] def RadiusFieldTransferAt {n L r i : ℕ} [NeZero L]
    (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (S S' : Finset Lattice) (o : Lattice) (D : SpinAuxiliary L r n)
    (p : ℝ≥0) (Cd M : ℝ) : Prop :=
  open Classical in
  ∀ (f : (S → Amb n) → ℝ) (m : ℝ), 0 ≤ m → SpinCOne f →
    (∀ q : Config S n, |f (ambientConfig q)| ≤ 1) →
    (∀ q : Config S n, ∀ y, spinSiteDeriv f q y ≤ ENNReal.ofReal m) →
    let Q := fun V : Config (X.Grp (i+1)) n =>
      if spinGood (b (i+1)) 3 (spinRestrict (X.per (i+1)) S' V) then
        D.predict (g i) (fun q => f (fun y => q (SpinContraction.inputLabel (g i) o y.1)))
          (SpinAuxiliary.pullOutput (L := L) (r := r)
            (X.per (i+1)) ((g i).index o) V) else 0
    StronglyMeasurable Q ∧
    ∃ (u : Config (X.Grp i) n × Config (X.Grp (i+1)) n → X.Grp i → Amb n)
      (err : Config (X.Grp i) n × Config (X.Grp (i+1)) n → ℝ),
      StronglyMeasurable u ∧
      SpinLpLe (X.spinJoint g b β i) p err (Cd*(b i)^(-M)*(1+m)) ∧
      (∀ V, SpinWeakDivergence (X.locBelow g b β i V) (fun q => u (q,V))
        (fun q => f (ambientConfig (spinRestrict (X.per i) S q))-Q V-err (q,V))) ∧
      ∀ q V x, (x ∉ (spinWindow o (6*r)).image (X.per i).proj → u (q,V) x = 0) ∧
        ‖u (q,V) x‖ ≤ Cd*spinNoise (b i)^2*(S.card:ℝ)*m

/-- Enlarging the constant preserves the scalar field and cutoff conclusion. -/
theorem RadiusFieldTransferAt.mono {n L r i : ℕ} [NeZero L]
    {X : TorusChain} {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ}
    {S S' : Finset Lattice} {o : Lattice} {D : SpinAuxiliary L r n}
    {p : ℝ≥0} {C C' M : ℝ} (hb : 0 < b i) (hC : C ≤ C')
    (h : RadiusFieldTransferAt X g b β (i := i) S S' o D p C M) :
    RadiusFieldTransferAt X g b β (i := i) S S' o D p C' M := by
  intro f m hm hsm hbound hder Q
  obtain ⟨hQ,u,err,hu,he,hw,hfields⟩ := h f m hm hsm hbound hder
  refine ⟨hQ,u,err,hu,⟨he.1,he.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩,hw,?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hb.le _)) (by positivity)
  · intro q V x
    refine ⟨(hfields q V x).1,(hfields q V x).2.trans ?_⟩
    gcongr

/-- The enlarged divergence input with a crude pointwise field bound. -/
theorem divergence_at_radius (hDiv : SpinDivergenceTransfer.Stmt)
    (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (hφ : IsBump φ)
    (Ag : ℕ → ℝ) (F : FormClass) (c₀ c Cst : ℝ) (hc : 0 < c) (hCst : 0 < Cst) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), 0 < A →
      LocRegularRules K φ L Ag A σpoly →
    ∀ (P Dlog H M₀ : ℝ), 1000 ≤ P → 2 ≤ H → 0 < M₀ →
    ∀ (M a D₀ : ℝ) (d : ℕ), 0 < M → 1 ≤ a → 0 < D₀ →
    ∃ P₀ : ℝ, 0 < P₀ ∧ ∀ p : ℝ≥0, 1 ≤ p → ∃ Cd : ℝ, 0 < Cd ∧
    ∀ Pper ≥ P₀, ∃ b₀ : ℝ, 1 < b₀ ∧
    ∀ (N : ℕ) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (G : ℕ → Lattice → Lattice → ℝ),
      let s : StepScales n := ⟨L,H,P,Dlog,N⟩
      SpinActionInput K s F κ σpoly A β b Y → (∀ k, IsForm F (κ k)) →
      IsFreeTower K.grid κ G → LocChordScales s L P Dlog H M₀ β b B →
      ∀ i : ℕ, i+1 ≤ N → b₀ ≤ B (i+1) → 1 < B i → 0 < b i →
      ∀ (t w : ℕ → ℕ) [∀ k, NeZero (t k)] [∀ k, NeZero (w k)],
      let X := rectChain t w
      X.IsAdmitted K.grid s A (i+1) →
      LocMargin L N (i+1) (t 0) (w 0) (B (i+1)) Pper →
      ∀ o : Lattice, ∀ (O : StepOps Lattice Lattice) (ε ε' : EdgeCoef),
        O.IsRegularStep (K.grid i) Ag F c₀ c Cst (κ i) (G i) ε ε' →
      let σ := 1 + Real.log (B i)
      ∀ (R : (spinActionPatch σ 0 → Amb n) → ℝ), ContDiff ℝ (⊤ : ℕ∞) R →
      (∀ (v : LocWord (spinActionPatch σ 0) n) (q : Config (spinActionPatch σ 0) n),
        v.IsUnit → v.length ≤ 6 → spinNoise (b i)^v.length *
          |rotWord v R (ambientConfig q)| ≤ D₀*spinNoise (b i)^6*σ^d) →
      SpinScoreLe K X β b i
        (fun x q => spinActionMain K i σ (b i) (κ i) x q + spinActionTranslate R x q)
        p ((b i)^(-M-4)) →
      RadiusFieldTransferAt X K.grid b β (i := i) (spinWindow o (spinRadius a (b i)))
        (spinWindow ((K.grid i).index o) (spinOutputRadius a (b (i+1)))) o
        (spinLevelLaw L K i O (κ i) (b i) σ c₀ R a) p Cd M := by
  classical
  obtain ⟨L₀,hL₀,hDiv⟩ := hDiv n hn φ hφ Ag F c₀ c Cst hc hCst
  refine ⟨L₀,hL₀,?_⟩
  intro L _ hL hdy K A σpoly hA hr P Dlog H M₀ hP hH hM₀ M a D₀ d hM ha hD₀
  obtain ⟨c',P₀,hc',hP₀,hDiv⟩ :=
    hDiv L hL hdy K A σpoly hA hr P Dlog H M₀ hP hH hM₀ M a D₀ d hM ha hD₀
  refine ⟨P₀,hP₀,?_⟩
  intro p hp
  obtain ⟨Cd,hCd,hDiv⟩ := hDiv p hp
  refine ⟨Cd,hCd,?_⟩
  intro Pper hPper
  obtain ⟨b₀,J,hb₀,hDiv⟩ := hDiv Pper hPper
  refine ⟨b₀,hb₀,?_⟩
  intro N β b B Y κ G s hinput hform ht hs i hi hBi hBi' hbi t w _ _ X had hmargin o O ε ε'
    hO σ R hR hjet hscore
  have hscalar := hDiv N β b B Y κ G hinput hform ht hs i hi hBi t w had hmargin
    o O ε ε' hO R hR hjet hscore
  intro f m hm hf hbound hderiv
  obtain ⟨hQ,err,hU,herr,hweak,hfield⟩ := hscalar f 1 (fun _ => m) zero_le_one hf hbound
    (fun q y => ⟨hm,hderiv q y⟩)
  refine ⟨hQ,_,err,hU,?_,hweak,?_⟩
  · refine ⟨herr.1,herr.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have hsup : sSup (insert 0 (Set.range
        (fun _ : spinWindow o (spinRadius a (b i)) => m))) ≤ m := by
      apply csSup_le (Set.insert_nonempty _ _)
      rintro y (hy | hy)
      · simpa [hy] using hm
      · obtain ⟨_,rfl⟩ := hy
        exact le_rfl
    exact mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) hsup)
      (mul_nonneg hCd.le (Real.rpow_nonneg hbi.le _))
  · intro q V x
    refine ⟨?_,(hfield q V x).2.trans ?_⟩
    · intro hx
      apply (hfield q V x).1
      intro h'
      simp only [Finset.mem_image] at hx h'
      exact hx h'
    have hσ : 0 < σ := by dsimp [σ]; linarith [Real.log_pos hBi']
    have hsum := field_budget (X.per i) (spinWindow o (spinRadius a (b i))) x σ c' m
      hσ hc'.le hm
    calc
      _ ≤ Cd*spinNoise (b i)^2*((spinWindow o (spinRadius a (b i))).card*m) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring

open Classical in
/-- The weak field for a coordinate of any bounded tensor test, with the cutoff
correction included in its residual. The support budget is unchanged. -/
theorem tensor_transfer_at_radius {n l L r i : ℕ} [NeZero L]
    {X : TorusChain} {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ}
    {S S' : Finset Lattice} {o : Lattice} {D : SpinAuxiliary L r n}
    {p : ℝ≥0} (hp : 1 ≤ p) {Cd M T m : ℝ}
    (hCd : 0 ≤ Cd) (hT : 0 ≤ T) (hm : 0 ≤ m)
    (hdiv : RadiusFieldTransferAt X g b β (i := i) S S' o D p Cd M)
    (Y : S')
    (hS : ∀ y : (spinAux L r).Grp 1, (g i).index o + ((spinAux L r).per 1).lift y ∈ S')
    (F : (S → Amb n) → Tensor n l) (out : (S' → Amb n) → Tensor n l)
    (hF : SpinCOne F) (hout : SpinCOne out) (hb : 1 < b (i+1)) (hbi : 0 < b i)
    (hnoise : 0 ≤ spinNoise D.b) (hσ : 0 < D.σ) (hsmall : spinNoise D.b * (2*D.σ^20) < 1)
    (hbound : ∀ q : Config S n, ‖F (ambientConfig q)‖ ≤ 1)
    (hbound' : ∀ q : Config S' n, ‖out (ambientConfig q)‖ ≤ 1)
    (hder : ∀ q : Config S n, ∀ y, spinSiteDeriv F q y ≤ ENNReal.ofReal m)
    (hformula : ∀ q : Config S' n, out (ambientConfig q) =
      if spinGood (b (i+1)) 3 q then
        spinChordCutoff (descendingCutoff 1 2) (b (i+1)) (ambientConfig q) •
          D.predictOn (g i) o Y F q else 0)
    (htail : ((X.spinJoint (n := n) g b β i).map Prod.snd)
      {V | ¬spinGood (b (i+1)) 1 (spinRestrict (X.per (i+1)) S' V)} ^ (p:ℝ)⁻¹ ≤
        ENNReal.ofReal T) (I : Fin l → Fin n) :
    ∃ (u : Config (X.Grp i) n × Config (X.Grp (i+1)) n → X.Grp i → Amb n)
      (err : Config (X.Grp i) n × Config (X.Grp (i+1)) n → ℝ),
      StronglyMeasurable u ∧
      SpinLpLe (X.spinJoint g b β i) p err (Cd*(b i)^(-M)*(1+m)+2*T) ∧
      (∀ V, SpinWeakDivergence (X.locBelow g b β i V) (fun q => u (q,V))
        (fun q => F (ambientConfig (spinRestrict (X.per i) S q)) I -
          out (ambientConfig (spinRestrict (X.per (i+1)) S' V)) I-err (q,V))) ∧
      ∀ q V x, (x ∉ (spinWindow o (6*r)).image (X.per i).proj → u (q,V) x = 0) ∧
        ‖u (q,V) x‖ ≤ Cd*spinNoise (b i)^2*(S.card:ℝ)*m := by
  classical
  let f := fun q => F q I
  have hc := SpinPredictionBounds.coordinate_test F hF I
  obtain ⟨hQ,u,err,hU,herr,hweak,hfield⟩ := hdiv f m hm hc.1
    (fun q => (PiLp.norm_apply_le _ _).trans (hbound q))
    (fun q y => (hc.2 q y).trans (hder q y))
  obtain ⟨err',he',hw'⟩ := tensor_weak_cutoff (X.per (i+1)) D (g i) o Y hS
    F out hF hout (b (i+1)) 1 hb zero_le_one hnoise hσ hsmall hbound hbound' hformula I
    (X.spinJoint g b β i) (X.locBelow g b β i) p hp
    (fun q => f (ambientConfig (spinRestrict (X.per i) S q))) u err
    (Cd*(b i)^(-M)*(1+m)) T (by positivity) hT hQ htail herr hweak
  exact ⟨u,err',hU,by simpa using he',hw',hfield⟩

end SigmaModel.MobRadialReduction

