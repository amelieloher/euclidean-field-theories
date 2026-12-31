module

public import SigmaModel.Statements.Gap.Last
public import SigmaModel.Statements.Del.Removal
public import SigmaModel.Proofs.Gap.FinalSmooth.Proof
public import SigmaModel.Proofs.Gap.FinalGradient.Terminal
public import SigmaModel.Proofs.Grad.HistoryBlock.Main
public import SigmaModel.Proofs.Grad.ProjectionOmissions.Removal
public import SigmaModel.Proofs.Grad.ProjectionVariance.AllOmission

/-!
# `GapFinalGradient` (u.gap.final-gradient, P2:L6199–6206)

The gradient of the terminal mean `g(q) = π_q[f_J(q^Γ)]` is summed over the sites, with the
largest value over the omitted sets of at most `m` final bonds.

* `GradHistoryBlock` bounds `|D_x g|²` by `C π_q[|D_x f_J(q^Γ)|²] + C e^{-cb} R_{J,x}`.
* With the bonds omitted the reconstructed spins have law at most `C_{H,m}` times the compact law
  (p.cpt.omit/final), and the compact site gradients sum to the gradient cost by metric
  equivalence (`GradAllOmissionGradients`).
* The removal terms are bounded by `DelTerminalRemoval` (p.del.removal at `J`), which is taken as
  a hypothesis.

The strength `b = b_J` lies in `[H, H + C]`, so the factors `(1 + log b)^Q` are constants
depending on `H` and `m` only.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

namespace GapFinalGradient

open Compact Hist Stiff Grad Del Gap

/-- The integral of `|D_o g|²` under an omitted output law, split into the reconstructed site
gradient and the removal form. -/
private theorem lintegral_site_le {R n : ℕ} [NeZero R] [LinearOrder (Bond R)] (hn : 3 ≤ n)
    (hR : 3 ≤ R) {t : Tests} (hg : CutoffGuards (R := R) (n := n) t)
    {d : StepData (Site R R) Empty (Site R R) (Bond R) n} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcp : 0 < cPath) (hp : RuleProperties d C P c₀ cPath)
    (hs : RuleSmooth d C P) {U : Config (Site R R) n → ℝ} {a₂ : ℝ} {cut : PassProfile 1 2}
    (hstep : TerminalStep d t U a₂ cut) (D : Finset (Bond R)) {Λ : ℝ≥0∞}
    (hom : d.restoredFine (d.omittedJoint D Set.univ) ≤ Λ • d.input.map Prod.fst)
    {F G : Config (Site R R) n → ℂ} (hF : Measurable F) {u B e : ℝ} (hB : 0 ≤ B)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (o : Site R R)
    (hpt : ∀ q ∈ chart t.τ, complexSiteSq G q o ≤
      B * (∫ γ, complexSiteSq F (Collection.undo γ (spinState q)).1 o ∂d.π ∅ (spinState q)) +
        B * e * historyRemoval d u (some o) F (spinState q)) :
    (∫⁻ q, ENNReal.ofReal (complexSiteSq G q o)
        ∂terminalLaw t d.b U (fun q => d.Z ∅ (spinState q))
          (fun e q => terminalPass t.mesh 8 a₂ cut q e) D) ≤
      ENNReal.ofReal B * (Λ * ∫⁻ X, ENNReal.ofReal (complexSiteSq F X o) ∂compactLaw t d.b U) +
      ENNReal.ofReal B * ∫⁻ q, ENNReal.ofReal (finalRemovalAt d F u o q)
        ∂terminalLaw t d.b U (fun q => d.Z ∅ (spinState q))
          (fun e q => terminalPass t.mesh 8 a₂ cut q e) D := by
  set ν := terminalLaw t d.b U (fun q => d.Z ∅ (spinState q))
    (fun e q => terminalPass t.mesh 8 a₂ cut q e) D with hν
  have hchart : ∀ᵐ q ∂ν, q ∈ chart t.τ := by
    rw [hν]
    unfold terminalLaw
    have hm : MeasurableSet (chart t.τ : Set (Config (Site R R) n)) :=
      (CompactLaws.isOpen_chart _).measurableSet
    refine ae_iff.2 ((withDensity_apply _ hm.compl).trans ?_)
    refine setLIntegral_eq_zero hm.compl fun q hq => ?_
    rw [ite_eq_right (fun h => hq h.1), ENNReal.ofReal_zero, Pi.zero_apply]
  have hspin : Measurable (spinState : Config (Site R R) n → State (Site R R) Empty n) :=
    measurable_id.prodMk measurable_const
  have hrem : Measurable fun q => ENNReal.ofReal (finalRemovalAt d F u o q) :=
    ((GradProjectionOmissions.measurable_historyRemoval hn hC hc₀ hcp hR hp hs u o hF).comp
      hspin).ennreal_ofReal
  have hFm : Measurable fun X => ENNReal.ofReal (complexSiteSq F X o) :=
    (GradPrefixPathCost.measurable_complexSiteSq F o).ennreal_ofReal
  have hmain := lintegral_terminal_histories_le hn hR hg hC hc₀ hcp hp hs hstep D hom hFm
  rw [← hν] at hmain
  have hle : ∀ᵐ q ∂ν, ENNReal.ofReal (complexSiteSq G q o) ≤
      ENNReal.ofReal B *
          (∫⁻ γ, ENNReal.ofReal (complexSiteSq F (Collection.undo γ (spinState q)).1 o)
            ∂d.π ∅ (spinState q)) +
        ENNReal.ofReal B * ENNReal.ofReal (finalRemovalAt d F u o q) := by
    refine hchart.mono fun q hq => (ENNReal.ofReal_le_ofReal (hpt q hq)).trans ?_
    refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
    · rw [ENNReal.ofReal_mul hB]
      refine mul_le_mul_right ?_ _
      by_cases hi : Integrable (fun γ => complexSiteSq F (Collection.undo γ (spinState q)).1 o)
          (d.π ∅ (spinState q))
      · exact (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun γ =>
          GradPrefixPathCost.complexSiteSq_nonneg ..)).le
      · rw [integral_undef hi, ENNReal.ofReal_zero]
        exact zero_le
    · rw [ENNReal.ofReal_mul (mul_nonneg hB he0)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hB he1)) _
  refine (lintegral_mono_ae hle).trans ?_
  rw [lintegral_add_right _ (hrem.const_mul _), lintegral_const_mul _ hrem,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact add_le_add (mul_le_mul_right hmain _) le_rfl

end GapFinalGradient

open Compact Hist Stiff Grad Del Gap GapFinalGradient

/-- u.gap.final-gradient, P2:L6199–6206, from the removal bound at the last change. -/
theorem GapFinalGradient.proof_of (removal : DelTerminalRemoval.Stmt) :
    GapFinalGradient.Stmt := by
  intro n L hn4 r hr u hu huα a₃ _ a ha
  have hn : 3 ≤ n := hr.1
  have hr' := hr
  obtain ⟨-, -, -, -, ht, -, hCL, -, -, hα, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCm,
    hcD, hcP, -, hmB, -⟩ := hr'
  -- the constants of the history derivative, of the omission bound, of removal and of regularity
  obtain ⟨Bh, ch, bh, hBh, hch, -, blk⟩ := GradHistoryBlock.proof n hn r.Cmove r.α r.cDrop
    r.cPath u hCm hα hcD hcP hu (huα.trans (by linarith)) r.Pmove r.s₀
  obtain ⟨Bo, Qo, bo, hBo, hbo, hom⟩ :=
    HistoryFinalOmission.proof n hn r.Cmove r.Pmove r.cDrop r.cPath hCm hcD hcP
  obtain ⟨Cr, Hr, Pr, hCr, hHr, hrem⟩ := removal n L r hr (max (10 * r.t.mesh + 1) r.moveRadius)
    (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)) (le_max_right _ _) u hu huα a ha
  obtain ⟨Hs, -, hsmooth⟩ := GapFinalSmooth.proof n L r hr
  refine ⟨max Hr (max bh (max bo Hs)), hHr.trans (le_max_left _ _), fun H hH m => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hH
  obtain ⟨hHHr, hHbh, hHbo, hHs⟩ := hH
  obtain ⟨β₀, hβ₀, hrem⟩ := hrem m H hHHr
  set bmax : ℝ := H + r.CL with hbmax
  set Λo : ℝ := logarithmic (max Bo 1) Qo bmax with hΛo
  set Λr : ℝ := logarithmic Cr Pr bmax with hΛr
  have hH1 : 1 ≤ H := hHr.trans hHHr
  have hbmax1 : 1 ≤ bmax := by linarith
  have hlog : 0 ≤ Real.log bmax := Real.log_nonneg hbmax1
  have hΛo1 : 1 ≤ Λo :=
    one_le_mul_of_one_le_of_one_le (le_max_right _ _) (one_le_pow₀ (by linarith))
  have hΛo0 : 0 ≤ Λo := zero_le_one.trans hΛo1
  have hΛr0 : 0 ≤ Λr := mul_nonneg hCr.le (pow_nonneg (by linarith) _)
  set Ctot : ℝ := Bh * (Λo ^ m * (r.metricBound + 1) + Cr * Λr ^ m) + 1 with hCtot
  have hmB0 : 0 ≤ r.metricBound := zero_le_one.trans hmB
  have hCtot0 : 0 < Ctot := by
    have : 0 ≤ Bh * (Λo ^ m * (r.metricBound + 1) + Cr * Λr ^ m) := by positivity
    linarith
  refine ⟨Ctot, β₀, hCtot0, hβ₀, fun β hβ R hR hs D hD _ K hK => ?_⟩
  intro f hfm hf i g ν
  have : NeZero ((r.schedule H β R).sideAt false 0) :=
    (r.schedule H β R).levelNeZero hs false 0
  have : NeZero ((r.schedule H β R).sideAt false i) :=
    (r.schedule H β R).levelNeZero hs false i
  obtain ⟨-, hFm, -, -, -, hFs, -⟩ := hsmooth H hHs β R hs D hD K hK f hfm hf
  set F := projected K f i with hF
  change ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension F) (ambientChart (chart r.t.τ)) at hFs
  change Measurable F at hFm
  let := (D.terminal false).order
  -- the terminal step
  obtain ⟨rp, rs, hstep, hpb, hZ⟩ := (hD.1 false).2.2.2
  have hinc := (hD.2.2.2.2.2.2.2.2).2
  set p := (D.terminal false).data with hp
  have hside : 3 ≤ (r.schedule H β R).sideAt false i :=
    hs.2.2.2.2.2.2.2.2.1 false _ (Nat.le_of_lt_succ i.isLt)
  have hgu : CutoffGuards (R := (r.schedule H β R).sideAt false i) (n := n) r.t :=
    (hD.2.2.2.2.1 false i).1
  have hpbi : p.b = D.b i.val := hpb
  have hHb : H ≤ D.b i.val := hD.2.2.2.1.2.2.1 i.val (Nat.le_of_lt_succ i.isLt)
  have hbb : D.b i.val ≤ bmax := hD.2.2.2.1.2.2.2.2.2
  have hb1 : 1 ≤ D.b i.val := hH1.trans hHb
  have hb0 : 0 < D.b i.val := zero_lt_one.trans_le hb1
  have hbhp : bh ≤ p.b := hpbi ▸ hHbh.trans hHb
  have hbop : bo ≤ p.b := hpbi ▸ hHbo.trans hHb
  set U := (D.laws false).U i with hU
  set ρ : Finset (Bond ((r.schedule H β R).sideAt false i)) →
      Measure (Config ((r.schedule H β R).LevelSite false i) n) := fun E =>
    terminalLaw r.t (D.b i.val) U (D.laws false).Zterminal
      (fun e q => terminalPass r.t.mesh 8 r.a₂ r.cut q e) E with hρ
  have hρp (E) : ρ E = terminalLaw r.t p.b U (fun q => p.Z ∅ (spinState q))
      (fun e q => terminalPass r.t.mesh 8 r.a₂ r.cut q e) E := by
    rw [hρ, hpbi, ← hZ]
    rfl
  change (∑ x, ⨆ (E : Finset (Bond ((r.schedule H β R).sideAt false i))) (_ : E.card ≤ m),
    ∫⁻ q, ENNReal.ofReal (complexSiteSq g q x) ∂ρ E) ≤ _
  -- the compact site gradients and the gradient cost
  set W := Grad.irregularWeights (r.schedule H β R) hs r.φ D.b
    (D.incoming false) (D.incoming true) i with hWdef
  have hW := hD.2.2.2.2.2.1 i
  have hUc : ContinuousOn U (chart r.t.τ) :=
    HistoryObservationKernel.continuousOn_of_normalizedExtension
      (((hD.2.1 i).1 false).1.1).continuousOn
  have hint : costIntegrable r.t (D.b i.val) r.Kvel U W F :=
    DelStepIncrements.costIntegrable_of_smooth hn hside hgu hb0 hUc W
      (fun q hq v hv => (hW q hq v hv).1) hFs
  obtain ⟨-, -, hZc, -⟩ := CompactLawGuards.proof n _ hn hside r.t ht hgu.2.1
    hgu.2.2 (D.b i.val) U hb0 hUc
  have hsum := GradAllOmissionGradients.proof _ n hside r.t (D.b i.val) r.Kvel r.metricBound
    (by linarith) hgu U hZc W hW F hFs hint
  set σ : (r.schedule H β R).LevelSite false i → ℝ := fun x =>
    sSup (Set.range fun E : Finset ((r.schedule H β R).LevelSite false i) =>
      ∫ q, complexSiteSq F q x ∂omittedLaw r.t (D.b i.val) U E) with hσ
  have hσ0 (x) : 0 ≤ σ x := Real.sSup_nonneg <| by
    rintro _ ⟨E, rfl⟩
    exact integral_nonneg fun q => GradPrefixPathCost.complexSiteSq_nonneg F q x
  set Pc := Pcost D r.φ r.t r.Kvel K f i with hPc
  change ∑ x, σ x ≤ (r.metricBound + 1) * Pc at hsum
  have hPc0 : 0 ≤ Pc :=
    nonneg_of_mul_nonneg_right ((Finset.sum_nonneg fun x _ => hσ0 x).trans hsum)
      (by linarith)
  have hcompact (x) : (∫⁻ X, ENNReal.ofReal (complexSiteSq F X x)
      ∂compactLaw r.t (D.b i.val) U) ≤ ENNReal.ofReal (σ x) := by
    have he := GradProjectionVariance.omittedLaw_empty hgu (D.b i.val) U
    have hi : Integrable (fun q => complexSiteSq F q x) (compactLaw r.t (D.b i.val) U) :=
      he ▸ hint.2 x ∅
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun q =>
      GradPrefixPathCost.complexSiteSq_nonneg F q x)]
    exact ENNReal.ofReal_le_ofReal (le_csSup (Set.finite_range _).bddAbove
      ⟨∅, congrArg (fun μ => ∫ q, complexSiteSq F q x ∂μ) he⟩)
  -- the history derivative at every site
  have hfs : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension F)
      (ambientChart (Prod.fst '' p.chart)) := by
    refine hFs.mono fun v hv => ⟨hv.1, ?_⟩
    obtain ⟨z, hz, hzq⟩ := hv.2
    rw [hstep.2.2.1] at hz
    exact hzq ▸ hz
  have hpt (o) (q : Config ((r.schedule H β R).LevelSite false i) n) (hq : q ∈ chart r.t.τ) :
      complexSiteSq g q o ≤
        Bh * (∫ γ, complexSiteSq F (Collection.undo γ (spinState q)).1 o ∂p.π ∅ (spinState q)) +
          Bh * Real.exp (-ch * p.b) * historyRemoval p u (some o) F (spinState q) := by
    have hq' : spinState q ∈ p.chart := by
      rw [hstep.2.2.1]
      exact hq
    have h := blk _ hside _ Empty (Bond _) p hbhp rp rs hinc F hFm hfs (spinState q) hq'
    have hopen : IsOpen (ambientChart (splitState ⁻¹' p.chart)) := by
      refine CompactLocalCentres.isOpen_ambientChart _ ?_
      rw [hstep.2.2.1]
      exact (CompactLaws.isOpen_chart r.t.τ).preimage
        (continuous_pi fun x => continuous_apply (Sum.inl x))
    have hmem : Bg.ambientConfig (joinState (spinState q)) ∈
        ambientChart (splitState ⁻¹' p.chart) :=
      CompactLocalCentres.ambientChart_coe _ _ hq'
    have hdiff := (h.2.1.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hmem)
    have hb := h.2.2.2.2 o
    have he := gradBlockSq_spinState p hstep.1 (historyMean p F) q hdiff o
    have hid (x) : p.block x = x := congrFun hstep.1 x
    simp only [hid, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hb
    exact he.symm.le.trans hb
  -- the removal cost
  have hcost : finalRemoval p F u ρ m ≤
      ENNReal.ofReal (Cr * logarithmic Cr Pr (D.b i.val) ^ m) *
        ENNReal.ofReal (Pc / D.b i.val) :=
    (hrem β R hβ hR hs D hD K hK f hfm hf).1 hn4
  have hlogb : 0 ≤ Real.log (D.b i.val) := Real.log_nonneg hb1
  have hlogm : Real.log (D.b i.val) ≤ Real.log bmax := Real.log_le_log hb0 hbb
  have hmono (A : ℝ) (hA : 0 ≤ A) (Q : ℕ) :
      0 ≤ logarithmic A Q (D.b i.val) ∧ logarithmic A Q (D.b i.val) ≤ logarithmic A Q bmax :=
    ⟨mul_nonneg hA (pow_nonneg (by linarith) _),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) hA⟩
  have hcost' : (∑ o, ⨆ (E : Finset (Bond ((r.schedule H β R).sideAt false i)))
        (_ : E.card ≤ m), ∫⁻ q, ENNReal.ofReal (finalRemovalAt p F u o q) ∂ρ E) ≤
      ENNReal.ofReal (Cr * Λr ^ m * Pc) := by
    refine le_trans (le_add_self) (hcost.trans ?_)
    have h1 := hmono Cr hCr.le Pr
    rw [← ENNReal.ofReal_mul (mul_nonneg hCr.le (pow_nonneg h1.1 _))]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ (div_le_self hPc0 hb1)
      (div_nonneg hPc0 hb0.le) (mul_nonneg hCr.le (pow_nonneg hΛr0 _)))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1.1 h1.2 _) hCr.le
  -- one site and one omitted set
  have hsite (o) (E : Finset (Bond ((r.schedule H β R).sideAt false i))) (hE : E.card ≤ m) :
      (∫⁻ q, ENNReal.ofReal (complexSiteSq g q o) ∂ρ E) ≤
        ENNReal.ofReal Bh * (ENNReal.ofReal (Λo ^ m) * ENNReal.ofReal (σ o)) +
          ENNReal.ofReal Bh * ∫⁻ q, ENNReal.ofReal (finalRemovalAt p F u o q) ∂ρ E := by
    have h1 := hmono Bo hBo.le Qo
    have h2 : logarithmic Bo Qo (D.b i.val) ≤ Λo :=
      h1.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith) _))
    have homit : p.restoredFine (p.omittedJoint E Set.univ) ≤
        ENNReal.ofReal (logarithmic Bo Qo p.b ^ E.card) • p.input.map Prod.fst :=
      (hom _ hside _ Empty (Bond _) p hbop rp rs E).2.1
    have he1 : Real.exp (-ch * p.b) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_mul, neg_nonpos, hpbi]
      exact mul_nonneg hch.le hb0.le
    have h := lintegral_site_le hn hside hgu hCm hcD hcP rp rs hstep E homit hFm (u := u)
      hBh.le (Real.exp_pos _).le he1 o (hpt o)
    have hc := hcompact o
    rw [← hpbi] at hc
    rw [hρp E]
    refine h.trans (add_le_add (mul_le_mul_right (mul_le_mul' ?_ hc) _) le_rfl)
    rw [hpbi]
    -- the factor of the omitted bonds
    exact ENNReal.ofReal_le_ofReal
      ((pow_le_pow_left₀ h1.1 h2 _).trans (pow_le_pow_right₀ hΛo1 hE))
  refine (Finset.sum_le_sum fun o _ => iSup₂_le fun E hE => (hsite o E hE).trans
    (add_le_add le_rfl (mul_le_mul_right (le_iSup₂ (f := fun
      (E : Finset (Bond ((r.schedule H β R).sideAt false i))) (_ : E.card ≤ m) =>
        ∫⁻ q, ENNReal.ofReal (finalRemovalAt p F u o q) ∂ρ E) E hE) _))).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← ENNReal.ofReal_sum_of_nonneg fun x _ => hσ0 x]
  refine (add_le_add (mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal hsum) _) _)
    (mul_le_mul_right hcost' _)).trans ?_
  rw [← ENNReal.ofReal_mul (pow_nonneg hΛo0 _), ← ENNReal.ofReal_mul hBh.le,
    ← ENNReal.ofReal_mul hBh.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hCtot]
  nlinarith

end SigmaModel
