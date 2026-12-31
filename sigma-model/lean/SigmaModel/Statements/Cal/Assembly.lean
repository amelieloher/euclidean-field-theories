module

public import SigmaModel.Statements.Cal.ScalarSteps
public import SigmaModel.Statements.Cal.Tests
public import SigmaModel.Statements.Cal.EntropySteps
public import SigmaModel.Statements.Cal.Auxiliary
public import SigmaModel.Statements.Cal.Reference

/-!
# Assembly, P2:L4979–4993,L5083–5111
The controlled restart estimate specializes to every end start. All threshold
choices remain before the period and starting law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace SigmaModel

open Compact Stiff Cal

theorem Cal.forLargeRules_mono {P Q : Rules → Prop}
    (h : ∀ r, r.Valid → P r → Q r) (hp : ForLargeRules P) : ForLargeRules Q := by
  intro k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  obtain ⟨L₀, hL₀, hp⟩ := hp k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  refine ⟨L₀, hL₀, fun L hL hd core hk hcL hN kpen ζ a1 a2 a3 a4 => ?_⟩
  obtain ⟨τ₀, hτ₀, hp⟩ := hp L hL hd core hk hcL hN kpen ζ a1 a2 a3 a4
  refine ⟨τ₀, hτ₀, fun τ hτ ht => ?_⟩
  obtain ⟨σ₀, hσ₀, hp⟩ := hp τ hτ ht
  exact ⟨σ₀, hσ₀, fun r hr hv b c d e f g g' => h r hv (hp r hr hv b c d e f g g')⟩

theorem Cal.forLargeRules_and {P Q : Rules → Prop}
    (hp : ForLargeRules P) (hq : ForLargeRules Q) :
    ForLargeRules (fun r => P r ∧ Q r) := by
  intro k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  obtain ⟨Lp, hLp, hp⟩ := hp k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  obtain ⟨Lq, -, hq⟩ := hq k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  refine ⟨max Lp Lq, hLp.trans (le_max_left _ _),
    fun L hL hd core hk hcL hN kpen ζ a1 a2 a3 a4 => ?_⟩
  obtain ⟨τp, b1, hp⟩ := hp L ((le_max_left _ _).trans hL) hd core hk hcL hN kpen ζ a1 a2 a3 a4
  obtain ⟨τq, b2, hq⟩ := hq L ((le_max_right _ _).trans hL) hd core hk hcL hN kpen ζ a1 a2 a3 a4
  refine ⟨min τp τq, lt_min b1 b2, fun τ hτ ht => ?_⟩
  obtain ⟨σp, c1, hp⟩ := hp τ hτ (ht.trans (min_le_left _ _))
  obtain ⟨σq, c2, hq⟩ := hq τ hτ (ht.trans (min_le_right _ _))
  exact ⟨min σp σq, lt_min c1 c2, fun r hr hv b c d e f g g' =>
    ⟨hp r hr hv b c d e (f.trans (min_le_left _ _)) g g',
      hq r hr hv b c d e (f.trans (min_le_right _ _)) g g'⟩⟩

/-- P2:L4998,L5087,L5109: the relative scalar error for controlled starts
covers every supported end start after increasing the moment constants at fixed H. -/
theorem calScalarApprox_of (controlled : CalScalarControlled.Stmt)
    (endBound : CalEndBondBound.Stmt) : CalScalarApprox.Stmt := by
  unfold CalScalarControlled.Stmt at controlled
  unfold CalScalarApprox.Stmt
  apply Cal.forLargeRules_mono _ controlled
  intro r hr hc
  obtain ⟨H₀,hH₀,hc⟩ := hc
  refine ⟨H₀,hH₀,?_⟩
  intro H hH p hp
  obtain ⟨Cp,hCp,hstart⟩ := endBound r hr H (hH₀.trans hH)
  obtain ⟨C,hC,hc⟩ := hc Cp hCp p hp
  refine ⟨C,hC,?_⟩
  intro s hs D hSH E hE ν hν i
  obtain ⟨hν',hMom⟩ := hstart s hs D hSH E hE ν hν
  exact hc s hs D (hSH.symm ▸ hH) E hE (Fin.last s.J) ν hν' hMom i (Fin.le_last i)

/-- P2:L5107–5109: combining the deterministic product estimate with the
relative spin approximation yields the controlled-restart spin estimate. -/
theorem calScalarControlled_of (ratio : CalRatioBound.Stmt)
    (relative : CalScalarRelative.Stmt) (product : CalScalarProduct.Stmt)
    (scaling : CalScalarScaling.Stmt.{0,0}) : CalScalarControlled.Stmt := by
  unfold CalRatioBound.Stmt at ratio
  unfold CalScalarRelative.Stmt at relative
  unfold CalScalarProduct.Stmt at product
  unfold CalScalarControlled.Stmt
  apply Cal.forLargeRules_mono _ (Cal.forLargeRules_and ratio
    (Cal.forLargeRules_and relative product))
  intro r _hr h
  obtain ⟨hratio,hrel,hprod⟩ := h
  obtain ⟨Hz,b₀,Cz,hHz,hb₀,hCz,hratio⟩ := hratio
  obtain ⟨Hr,hHr,hrel⟩ := hrel
  obtain ⟨Hp,hHp,hprod⟩ := hprod
  let H₀ := max Hz (max Hr Hp)
  refine ⟨H₀,hHz.trans (le_max_left _ _),?_⟩
  intro Cp hCp p hp
  obtain ⟨Cr,hCr,hrel⟩ := hrel b₀ Cz hb₀ hCz Cp hCp p hp
  obtain ⟨Ca,hCa,hprod⟩ := hprod b₀ Cz hb₀ hCz
  refine ⟨(1+Ca)*Cr+Ca, by positivity,?_⟩
  intro s hs D hH E hE w ν hν μ hMom i hi
  have hHz' : Hz ≤ s.H := (le_max_left _ _).trans hH
  have hHr' : Hr ≤ s.H := (le_max_left _ _).trans ((le_max_right _ _).trans hH)
  have hHp' : Hp ≤ s.H := (le_max_right _ _).trans ((le_max_right _ _).trans hH)
  obtain ⟨z,hz⟩ := hratio s hs D hHz' E hE
  have hrel' := hrel s hs D hHr' E hE z hz w ν ⟨hν,hMom⟩ i hi
  obtain ⟨hd,hprod'⟩ := hprod s hs D hHp' E hE z hz i
  have hclock : D.ClockBounds r.CL r.C₁ r.cρ r.ρ := by
    rcases hE.1 with ⟨_,_,_,_,_,_,_,_,_,hclock,_,_⟩
    exact hclock
  have hb : 1 ≤ D.b i.val :=
    (hHz.trans hHz').trans (hclock.2.2.1 i.val (by omega))
  have hba : 0 < (D.b i.val)^spinNu s.n 1 := Real.rpow_pos_of_pos (by linarith) _
  have hg : 0 ≤ spinNoise (D.b i.val) := by unfold spinNoise; positivity
  have hg' : spinNoise (D.b i.val) ≤ 1 := by
    unfold spinNoise
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hb)
  obtain ⟨_,_,_,_,_,_,hgiven,_,_,_⟩ := hE.2.2.2.1
  let _ : IsProbabilityMeasure ν := hν.1
  let _ : IsMarkovKernel (E.givenV w) := hgiven w
  let _ : IsProbabilityMeasure (E.restart w ν) := by
    unfold Reference.restart
    infer_instance
  intro y
  obtain ⟨hmem,hnorm⟩ := hrel' y
  have hv : Measurable (fun v : Run s true => (v.v i y : Amb s.n)) := by
    unfold Run.v
    fun_prop
  have hv' : ∀ v : Run s true, ‖(v.v i y : Amb s.n)‖ = 1 := by
    intro v
    simp
  have hscale := scaling (Run s true) (Amb s.n) (E.restart w ν) p hp
    (calProduct s z i) ((D.b i.val)^spinNu s.n 1) (spinNoise (D.b i.val)) Ca Cr
    hd hba hg hg' hCa.le hCr.le hprod' (fun v => v.X hs i y)
    (fun v => (v.v i y : Amb s.n)) hv.aestronglyMeasurable hv' hmem hnorm
  have hb' : 0 ≤ D.b i.val := by linarith
  simpa only [Run.U, Real.rpow_neg hb'] using hscale

/-- P2:L5078–5081,L5109: the lag is chosen independently of H,
then the end-start moment family and error constant at fixed H. -/
theorem calScalarTail_of (ratio : CalRatioBound.Stmt)
    (relative : CalScalarRelativeTail.Stmt) (product : CalScalarProduct.Stmt)
    (endBound : CalEndBondBound.Stmt) (finish : CalTailFinish.Stmt) : CalScalarTail.Stmt := by
  unfold CalRatioBound.Stmt at ratio
  unfold CalScalarRelativeTail.Stmt at relative
  unfold CalScalarProduct.Stmt at product
  unfold CalScalarTail.Stmt
  apply Cal.forLargeRules_mono _ (Cal.forLargeRules_and ratio
    (Cal.forLargeRules_and relative product))
  intro r hr h
  obtain ⟨hratio,hrel,hprod⟩ := h
  obtain ⟨Hz,b₀,Cz,hHz,hb₀,hCz,hratio⟩ := hratio
  obtain ⟨Hr,hHr,hrel⟩ := hrel
  obtain ⟨Hp,hHp,hprod⟩ := hprod
  let H₀ := max Hz (max Hr Hp)
  refine ⟨H₀,hHz.trans (le_max_left _ _),?_⟩
  intro p hp M hM
  obtain ⟨B,hB,hrel⟩ := hrel b₀ Cz hb₀ hCz p hp M hM
  refine ⟨B,hB,?_⟩
  intro H hH
  obtain ⟨Cp,hCp,hstart⟩ := endBound r hr H (hHz.trans ((le_max_left _ _).trans hH))
  obtain ⟨Cr,hCr,hrel⟩ := hrel Cp hCp
  obtain ⟨Ca,hCa,hprod⟩ := hprod b₀ Cz hb₀ hCz
  refine ⟨2*(1+Ca)*Cr,by positivity,?_⟩
  intro s hs D hSH E hE ν hν i j hij hlag
  have hH' : H₀ ≤ s.H := hSH.symm ▸ hH
  have hHz' : Hz ≤ s.H := (le_max_left _ _).trans hH'
  have hHr' : Hr ≤ s.H := (le_max_left _ _).trans ((le_max_right _ _).trans hH')
  have hHp' : Hp ≤ s.H := (le_max_right _ _).trans ((le_max_right _ _).trans hH')
  obtain ⟨z,hz⟩ := hratio s hs D hHz' E hE
  have hstart' := hstart s hs D hSH E hE ν hν
  have hrel' := hrel s hs D hHr' E hE z hz (Fin.last s.J) ν hstart'
    i j hij (Fin.le_last j) hlag
  obtain ⟨hd,hprod'⟩ := hprod s hs D hHp' E hE z hz i
  have hclock : D.ClockBounds r.CL r.C₁ r.cρ r.ρ := by
    rcases hE.1 with ⟨_,_,_,_,_,_,_,_,_,hclock,_,_⟩
    exact hclock
  have hb : 1 ≤ D.b i.val :=
    (hHz.trans hHz').trans (hclock.2.2.1 i.val (by omega))
  exact finish r s hs D E hE p hp M Ca Cr hM hCa.le hCr.le ν hν i j hij hb
    (calProduct s z i) hd hprod' hrel'

/-- The four clauses of p.cal.scalar with the two deterministic scalar
comparisons assembled from their constituent statements. -/
theorem calScalar_of (ratio : CalRatioBound.Stmt) (relative : CalScalarRelative.Stmt)
    (relativeTail : CalScalarRelativeTail.Stmt) (product : CalScalarProduct.Stmt)
    (scaling : CalScalarScaling.Stmt.{0,0}) (endBound : CalEndBondBound.Stmt)
    (finish : CalTailFinish.Stmt) (moments : CalScalarMoments.Stmt)
    (bump : CalScalarBump.Stmt) :
    CalScalarApprox.Stmt ∧ CalScalarTail.Stmt ∧ CalScalarMoments.Stmt ∧ CalScalarBump.Stmt :=
  ⟨calScalarApprox_of (calScalarControlled_of ratio relative product scaling) endBound,
    calScalarTail_of ratio relativeTail product endBound finish, moments, bump⟩

universe u

/-- Combining the two proofs of fixed-window restoration with common
constants, P2:L4729–4735,L4755–4793. -/
theorem calEntropyPinsker_of (forward : CalEntropyForward.Stmt.{u})
    (reverse : CalEntropyReverse.Stmt.{u}) : CalEntropyPinsker.Stmt.{u} := by
  unfold CalEntropyForward.Stmt CalEntropyReverse.Stmt CalEntropyPinsker.Stmt
    Cal.EntropyPinskerFor at *
  apply Cal.forLargeRules_mono _ (Cal.forLargeRules_and forward reverse)
  intro r _hr h
  obtain ⟨⟨Hf,hHf,hf⟩,⟨Hb,hHb,hb⟩⟩ := h
  refine ⟨max Hf Hb,hHf.trans (le_max_left _ _),?_⟩
  intro H hH k diam mult
  obtain ⟨Cf,cf,hCf,hcf,hf⟩ := hf H ((le_max_left _ _).trans hH) k diam mult
  obtain ⟨Cb,cb,hCb,hcb,hb⟩ := hb H ((le_max_right _ _).trans hH) k diam mult
  refine ⟨max Cf Cb,min cf cb,hCf.trans_le (le_max_left _ _),lt_min hcf hcb,?_⟩
  intro radius hrad
  obtain ⟨Csf,hCsf,hf⟩ := hf radius hrad
  obtain ⟨Csb,hCsb,hb⟩ := hb radius hrad
  refine ⟨max Csf Csb,hCsf.trans_le (le_max_left _ _),?_⟩
  intro s hs D hSH E hE tr _hdir hsource htarget m hm A hA Z _ aux haux inp out K hK
    T hT hTac hfin η hη hchanged cost
  have widen (C c Cs : ℝ) (hC : C ≤ max Cf Cb) (hc : min cf cb ≤ c)
      (hCs : Cs ≤ max Csf Csb) :
      C * Real.exp (-c*radius) + Real.sqrt (Cs*(klDiv T E.P).toReal/m) ≤
        max Cf Cb * Real.exp (-(min cf cb)*radius) +
          Real.sqrt (max Csf Csb*(klDiv T E.P).toReal/m) := by
    have he : Real.exp (-c*radius) ≤ Real.exp (-(min cf cb)*radius) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Nat.cast_nonneg (α := ℝ) radius]
    have hm' : 0 ≤ max Cf Cb := (hCf.trans_le (le_max_left _ _)).le
    apply add_le_add (mul_le_mul hC he (Real.exp_pos _).le hm')
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCs ENNReal.toReal_nonneg) (by positivity)
  by_cases hdir : tr.isForward
  · obtain ⟨hMeas,hBound⟩ := hf s hs D hSH E hE tr hdir hsource htarget m hm A hA
      Z aux haux hK T hT hTac hfin η hη hchanged
    exact ⟨hMeas,hBound.trans
      (widen Cf cf Csf (le_max_left _ _) (min_le_left _ _) (le_max_left _ _))⟩
  · obtain ⟨hMeas,hBound⟩ := hb s hs D hSH E hE tr hdir hsource htarget m hm A hA
      Z aux haux hK T hT hTac hfin η hη hchanged
    exact ⟨hMeas,hBound.trans
      (widen Cb cb Csb (le_max_right _ _) (min_le_right _ _) (le_max_right _ _))⟩

/-- Both terminal grids use one family of ordered-shape samplers. The appended rules are
given on the chain itself, as the clock exports them (`Chain.Appended`). -/
theorem calReferencePair_of (law : CalReferenceLaw.Stmt) (r : Rules) (hr : r.Valid) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H → r.ChainInput D →
      (∀ ref : Bool, ∃ A : Appendix s ref, r.AppendInput D A) →
    ∀ (S : Samplers s.n) (cK : ℝ), 0 < cK → S.PiecesValid s.mesh r.a₂ r.cut cK →
    ∃ (E : Reference D false) (Ebar : Reference D true),
      E.Valid r ∧ Ebar.Valid r ∧ E.samplers = S ∧ Ebar.samplers = S := by
  obtain ⟨H₀, hH₀, law⟩ := law r hr
  refine ⟨H₀, hH₀, fun s hs D hH hD hA S cK hcK hS => ?_⟩
  obtain ⟨A, hA'⟩ := hA false
  obtain ⟨B, hB'⟩ := hA true
  obtain ⟨E, e1, -, e2⟩ := law s hs D hH hD false A hA' S cK hcK hS
  obtain ⟨E', f1, -, f2⟩ := law s hs D hH hD true B hB' S cK hcK hS
  exact ⟨E, E', e2, f2, e1, f1⟩

end SigmaModel
