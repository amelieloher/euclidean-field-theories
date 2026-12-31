module

public import SigmaModel.Statements.Gap.LastParts
public import SigmaModel.Proofs.Bg.Laws.Tower.Density
public import SigmaModel.Proofs.Gap.Annulus.Vertex
public import SigmaModel.Proofs.Hist.EndKernels.Closed.HistoryTerminalKernel
public import SigmaModel.Proofs.Hist.PartitionSmooth.Closed.HistoryPartitionSmooth
public import SigmaModel.Proofs.Hist.TerminalData.Energy
public import SigmaModel.Proofs.Hist.ObservationTests.StateJets
public import SigmaModel.Proofs.Hist.JointLaw.Main

/-!
# Terminal marginal for GapResamplePair, P2:L6184–6185
The sampler's normalized density agrees with the terminal law carrying the incoming normalizer.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.GapResamplePair

open Gap Compact Hist Stiff Del Cal

variable {R K n : ℕ}

/-- The closed terminal chord constraints define a closed set of spin fields. -/
theorem outputAdmissible_closed (a₂ : ℝ) :
    IsClosed {q : Config (Site R R) n | outputAdmissible (K := K) a₂ q} := by
  have he : {q : Config (Site R R) n | outputAdmissible (K := K) a₂ q} =
      ⋂ e : Bond R, {q | chord q e ≤
        2 * (if (if e.2 = 0 then e.1.2.val else e.1.1.val) ∈ terminalAxis K R
          then 8 else a₂) / K} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, outputAdmissible]
  rw [he]
  exact isClosed_iInter fun e => isClosed_le (CompactLaws.continuous_chord e) continuous_const

private theorem chord_le_of_pass_ne {a₂ : ℝ} (ha : 8 ≤ a₂) (hK : 0 < K)
    (cut : PassProfile 1 2) (q : Config (Site R R) n)
    (h : ∀ e : Bond R, terminalPass K 8 a₂ cut q e ≠ 0) :
    outputAdmissible (K := K) a₂ q := by
  intro e
  let scale : ℝ := if (if e.2 = 0 then e.1.2.val else e.1.1.val) ∈ terminalAxis K R
    then 8 else a₂
  have hscale : 0 < scale := by dsimp [scale]; split_ifs <;> linarith
  have hcut : ¬ 2 ≤ (K : ℝ) * chord q e / scale := fun he => h e (cut.zero _ he)
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  change chord q e ≤ 2 * scale / (K : ℝ)
  rw [le_div_iff₀ hk, mul_comm (chord q e)]
  exact ((div_lt_iff₀ hscale).mp (lt_of_not_ge hcut)).le

private theorem spinOutputLaw_eq_terminalLaw [NeZero R] {t : Tests} {b a₂ : ℝ}
    (cut : PassProfile 1 2) (ha : 8 ≤ a₂) (hK : 0 < t.mesh)
    (U Z W : Config (Site R R) n → ℝ)
    (hW : ∀ q, outputAdmissible (K := t.mesh) a₂ q → W q = terminalEnergy t b U Z q)
    (hguard : ∀ q : Config (Site R R) n, outputAdmissible (K := t.mesh) a₂ q →
      q ∈ chart t.τ ∧ Ecut t.rate q < t.T)
    (hZ : ∀ q, outputAdmissible (K := t.mesh) a₂ q → 0 < Z q)
    (hC : 0 < compactZ t b U)
    (hprob : IsProbabilityMeasure
      (terminalLaw t b U Z (fun e q => terminalPass t.mesh 8 a₂ cut q e) ∅)) :
    spinOutputLaw t.mesh W a₂ cut =
      terminalLaw t b U Z (fun e q => terminalPass t.mesh 8 a₂ cut q e) ∅ := by
  classical
  let ν := terminalLaw t b U Z (fun e q => terminalPass t.mesh 8 a₂ cut q e) ∅
  have : IsProbabilityMeasure ν := hprob
  let d : Config (Site R R) n → ℝ := fun q =>
    if q ∈ chart t.τ ∧ Ecut t.rate q < t.T then
      Real.exp (-b * (U q + t.V q)) * Z q *
        (∏ e : Bond R, terminalPass t.mesh 8 a₂ cut q e) / compactZ t b U else 0
  have hν : ν = (productUnif (Site R R) n).withDensity (fun q => ENNReal.ofReal (d q)) := by
    simp [ν, d, terminalLaw]
  have he (q : Config (Site R R) n) :
      Real.exp (-W q) * (∏ e : Bond R, terminalPass t.mesh 8 a₂ cut q e) =
        compactZ t b U * d q := by
    by_cases hp : ∀ e : Bond R, terminalPass t.mesh 8 a₂ cut q e ≠ 0
    · have hadm := chord_le_of_pass_ne ha hK cut q hp
      simp only [d]
      rw [hW q hadm, terminalEnergy, ite_eq_left (hguard q hadm),
        neg_sub, sub_eq_add_neg, add_comm, Real.exp_add, Real.exp_log (hZ q hadm)]
      field_simp
    · push Not at hp
      obtain ⟨e, he⟩ := hp
      have hprod : (∏ e : Bond R, terminalPass t.mesh 8 a₂ cut q e) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ e) he
      simp [d, hprod]
  unfold spinOutputLaw
  change normalize _ = ν
  have hraw : (productUnif (Site R R) n).withDensity (fun q =>
      ENNReal.ofReal (Real.exp (-W q) * ∏ e : Bond R, terminalPass t.mesh 8 a₂ cut q e)) =
      ENNReal.ofReal (compactZ t b U) • ν := by
    simp_rw [he, ENNReal.ofReal_mul hC.le]
    rw [hν]
    exact withDensity_smul' _ _ ENNReal.ofReal_ne_top
  rw [hraw, Bg.LawTower.normalize_smul _ (ENNReal.ofReal_pos.mpr hC).ne'
    ENNReal.ofReal_ne_top]
  simp [normalize]

private theorem terminalHistoryFacts [NeZero R] [LinearOrder (Bond R)]
    (hn : 3 ≤ n) (hR : 3 ≤ R) {t : Tests} {d : StepData (Site R R) Empty (Site R R) (Bond R) n}
    {C c₀ cPath : ℝ} {P : ℕ} (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (hg : CutoffGuards (R := R) (n := n) t) {U : Config (Site R R) n → ℝ}
    {a₂ : ℝ} {cut : PassProfile 1 2} (hstep : TerminalStep d t U a₂ cut) :
    let Z := fun q => d.Z ∅ (spinState q)
    (∀ q ∈ chart t.τ, 0 < Z q) ∧ ContinuousOn Z (chart t.τ) ∧ 0 < compactZ t d.b U ∧
      IsProbabilityMeasure (terminalLaw t d.b U Z
        (fun e q => terminalPass t.mesh 8 a₂ cut q e) ∅) := by
  obtain ⟨hC, _, hc₀, hcPath⟩ := hp.positive
  have hchart := hstep.2.2.1
  have hmap : Set.MapsTo (spinState : Config (Site R R) n → _) (chart t.τ) d.chart :=
    fun q hq => hchart.symm ▸ hq
  have hcont : Continuous (spinState : Config (Site R R) n → _) := by
    refine continuous_id.prodMk ?_
    exact continuous_pi fun e => e.elim
  have hnorm := HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcPath R hR
    (Site R R) Empty (Bond R) d hp hs ∅ MeasurableSet.empty
  have hz := (HistoryPartitionSmooth.proof n hn C P c₀ cPath hC hc₀ hcPath R hR
    (Site R R) Empty (Bond R) d hp hs).1 ∅ MeasurableSet.empty
  have hrun := HistoryRunLaw.proof n hn C P c₀ cPath hC hc₀ hcPath R hR
    (Site R R) Empty (Bond R) d hp hs ∅
  have hj := HistoryJointLaw.proof n hn C P c₀ cPath hC hc₀ hcPath R hR
    (Site R R) Empty (Bond R) d hp hs
  have hterm := HistoryTerminalKernel.proof n hn t C P c₀ cPath hC hc₀ hcPath R hR
    hg d hp hs U a₂ cut hstep
  have := hrun.1
  have hcompact : IsProbabilityMeasure (compactLaw t d.b U) := by
    rw [← hterm.1, ← hrun.2.2.1, Measure.map_map measurable_fst measurable_fst]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_fst.comp measurable_fst).aemeasurable).mpr inferInstance
  have hmass : 0 < compactZ t d.b U := by
    by_contra! hnonpos
    have hz₀ : compactLaw t d.b U = 0 := by
      unfold compactLaw
      have he (q : Config (Site R R) n) :
          ENNReal.ofReal (compactWeight t d.b U q / compactZ t d.b U) = 0 :=
        ENNReal.ofReal_eq_zero.mpr
          (div_nonpos_of_nonneg_of_nonpos (HistEndKernels.compactWeight_nonneg t d.b U q) hnonpos)
      simp [he]
    rw [hz₀] at hcompact
    exact zero_ne_one hcompact.measure_univ
  refine ⟨fun q hq => zero_lt_one.trans_le (hnorm.2.2.2.2.2 _ (hmap hq)).2.1,
    (HistObsTests.continuousOn_of_smoothOn hz.1).comp hcont.continuousOn hmap,
    hmass, ?_⟩
  rw [← hterm.2.2.1, ← hj.1]
  have hm : Measurable (fun z : State (Site R R) Empty n × d.Collection => z.1.1) :=
    measurable_fst.comp measurable_fst
  rw [Measure.map_map hm hrun.2.2.2.1]
  exact (Measure.isProbabilityMeasure_map_iff
    (hm.comp hrun.2.2.2.1).aemeasurable).mpr inferInstance

private theorem abs_log_piece_le {c x : ℝ} (hc : 0 < c) (hl : c ≤ x) (hu : x ≤ 1) :
    |Real.log x| ≤ |Real.log c| := by
  rw [abs_of_nonpos (Real.log_nonpos (hc.le.trans hl) hu),
    abs_of_nonpos (Real.log_nonpos hc.le (hl.trans hu))]
  exact neg_le_neg (Real.log_le_log hc hl)

/-- The Cal output map pushes the vertex law to the actual terminal spin law. -/
theorem terminalSampler (sampling : CalSamplingLaw.Stmt) {n L : ℕ} {r : Del.Rules n L}
    (hr : r.Valid) {H β : ℝ} {R : ℕ} {hs : (r.schedule H β R).Valid}
    (D : Chain (r.schedule H β R) hs) (hD : r.ChainValid D) {a₃ : ℝ}
    (ha₃ : 3 * r.a₂ ≤ a₃) (hmarg : TerminalMargin (r.schedule H β R) hs r.t a₃ r.s₀)
    {cK : ℝ} (hcK : 0 < cK) (S : Samplers n) (hS : S.PiecesValid r.t.mesh r.a₂ r.cut cK)
    [NeZero ((r.schedule H β R).sideAt false (r.schedule H β R).J / r.t.mesh)]
    (hm : Measurable (Cal.energy (K := r.t.mesh) S (terminalW D r.t false) r.a₂ r.cut)) :
    let s := r.schedule H β R
    let i := Fin.last s.J
    let v := terminalVertex D r.t false S r.a₂ r.cut hm
    let out : v.Array → Config (s.LevelSite false i) n := output S
    Measurable out ∧ v.law.map out = finalLaw D r.t r.a₂ r.cut ∅ ∧
      (∀ ω, outputAdmissible (K := r.t.mesh) r.a₂ (out ω)) ∧
      GapAnnulus.Bounded v := by
  classical
  let s := r.schedule H β R
  let i := Fin.last s.J
  let W := s.sideAt false s.J
  let : NeZero W := s.levelNeZero hs false i
  let : NeZero (W / r.t.mesh) := inferInstanceAs
    (NeZero ((r.schedule H β R).sideAt false (r.schedule H β R).J / r.t.mesh))
  let : LinearOrder (Bond W) := (D.terminal false).order
  let d : StepData (Site W W) Empty (Site W W) (Bond W) n := (D.terminal false).data
  let U : Config (Site W W) n → ℝ := (D.laws false).U i
  let Z : Config (Site W W) n → ℝ := (D.laws false).Zterminal
  let A := {q : Config (Site W W) n | outputAdmissible (K := r.t.mesh) r.a₂ q}
  let energyOnA := A.indicator (terminalW D r.t false)
  have ha : 8 ≤ r.a₂ := by
    have : 8 < r.a₂ := by unfold Del.Rules.Valid at hr; tauto
    exact this.le
  have hside := (hmarg.2 false).1
  have hmesh := hmarg.1
  have hW : 3 ≤ W := by change _ < W at hside; omega
  have hcells : 3 ≤ W / r.t.mesh := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    change _ < W at hside
    omega
  have ht : r.t.Valid := hr.2.2.2.2.1
  have hT : 0 < r.t.T := ht.2.2.2.2.2.2.2.1
  have hA : A ⊆ chart r.t.τ ∩ {q | Ecut r.t.rate q < r.t.T} := by
    intro q hq
    have he (e : Bond W) : chord q e ≤ a₃ / (r.t.mesh : ℝ) := by
      refine (hq e).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
      split_ifs <;> linarith
    have hq' := (hmarg.2 false).2 q he
    exact ⟨hq'.1, hq'.2.trans (show r.t.T / 2 < r.t.T by linarith)⟩
  obtain ⟨hp, hsm, hstep, hb, hZ⟩ := (hD.1 false).2.2.2
  obtain ⟨hzpos, hzcont, hC, hprob⟩ := terminalHistoryFacts hr.1 hW hp hsm
    ((hD.2.2.2.2.1 false i).1) hstep
  change d.b = D.b s.J at hb
  change Z = fun q => d.Z ∅ (spinState q) at hZ
  rw [← hZ] at hzpos hzcont hprob
  rw [hb] at hC hprob
  have hUc := HistoryTerminalData.continuousOn_spinEnergy hr.1 hW hr.2.2.2.2.1
    ((hD.2.1 i).1 false).1.1
  have hWA : ContinuousOn (terminalW D r.t false) A :=
    ((hUc.mono fun q hq => (hA hq).1).const_mul _).sub
      ((hzcont.mono fun q hq => (hA hq).1).log fun q hq => (hzpos q (hA hq).1).ne')
  have hclosed : IsClosed A := outputAdmissible_closed r.a₂
  have hmeas : Measurable energyOnA := by
    exact hWA.measurable_piecewise continuousOn_const hclosed.measurableSet
  obtain ⟨B, hB⟩ := hclosed.isCompact.exists_bound_of_continuousOn hWA
  have hWAeq (q) (hq : q ∈ A) : energyOnA q = terminalW D r.t false q :=
    Set.indicator_of_mem hq _
  have hSamp := sampling n hr.1 r.t.mesh W hmesh hcells r.a₂ r.cut ha cK hcK S hS
    energyOnA hmeas ⟨B, fun q hq => (congrArg abs (hWAeq q hq)).symm ▸ hB q hq⟩
  let out : Cal.Vertices W r.t.mesh n → Config (Site W W) n := output S
  have hadm (ω : Cal.Vertices W r.t.mesh n) : out ω ∈ A := (hSamp.2.2.2.2.1 ω).1
  have he : Cal.energy (K := r.t.mesh) S energyOnA r.a₂ r.cut =
      Cal.energy (K := r.t.mesh) S (terminalW D r.t false) r.a₂ r.cut := by
    funext ω
    unfold Cal.energy
    rw [hWAeq (output S ω) (hadm ω)]
  have hPush := hSamp.2.2.2.1
  change (vertexLaw (K := r.t.mesh) S energyOnA r.a₂ r.cut).map out = _ at hPush
  have hp' := spinOutputLaw_eq_terminalLaw r.cut ha (by omega : 0 < r.t.mesh)
    U Z energyOnA hWAeq (fun q hq => hA hq) (fun q hq => hzpos q (hA hq).1) hC hprob
  refine ⟨hSamp.1, ?_, hadm, ?_⟩
  · change (vertexLaw S (terminalW D r.t false) r.a₂ r.cut).map out = _
    rw [hp'] at hPush
    unfold vertexLaw at hPush ⊢
    rw [he] at hPush
    exact hPush
  · let bound := B + (∑ _ : Site (W/r.t.mesh) (W/r.t.mesh), ∑ _ : Fin 2, |Real.log cK|) +
        ∑ _ : Site (W/r.t.mesh) (W/r.t.mesh), |Real.log cK|
    have hbound (ω : Cal.Vertices W r.t.mesh n) :
        |Cal.energy (K := r.t.mesh) S (terminalW D r.t false) r.a₂ r.cut ω| ≤ bound := by
      obtain ⟨_, _, hsideZ, hfaceZ⟩ := hSamp.2.2.2.2.1 ω
      unfold Cal.energy bound
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · refine (abs_sub _ _).trans (add_le_add (hB _ (hadm ω)) ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
            abs_log_piece_le hcK (hsideZ y j).1 (hsideZ y j).2))
      · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ =>
          abs_log_piece_le hcK (hfaceZ y).1 (hfaceZ y).2)
    refine ⟨bound + bound, fun q z u => ?_⟩
    exact (abs_sub _ _).trans (add_le_add (hbound (Function.update q z u)) (hbound q))

end SigmaModel.GapResamplePair
