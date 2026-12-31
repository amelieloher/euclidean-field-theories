module

public import SigmaModel.Proofs.Cal.ReverseMGF.Steps
public import SigmaModel.Proofs.Cal.ReverseMGF.Windows
public import SigmaModel.Proofs.Cal.ReverseMGF.Facts
public import SigmaModel.Proofs.Cal.OutputSupport
public import SigmaModel.Statements.Cal.ReverseSteps
public import SigmaModel.Statements.Cal.PinnedSteps
public import SigmaModel.Proofs.Hist.LocalAgreement.Closed.HistoryLocalAgreement

/-!
# `CalReverseMGF`: exponential moments of window sums under one reverse step (P2:L4756–4777)

Target: `CalReverseMGF.proof_of`, from `CalHistoryMGF`, `CalPinnedOneSite`, `CalPinnedKernel` and
`CalSamplingLaw`.

The threshold `H₀` is chosen before the depth and the windows. At depth at most `k` the strength is
bounded, so the factor `C b` of the one-site comparison and the window sizes on the source grid are
bounded in terms of `k`. An appended or terminal reverse kernel only draws histories
(`log_exp_history_le`). A reverse step first reveals the residual field (`log_exp_step_le`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Compact Stiff Cal Hist CalReverseMGF

/-- Exponential moments of window sums under one reverse step at bounded depth.
P2:L4756–4777. -/
theorem CalReverseMGF.proof_of (history : CalHistoryMGF.Stmt) (one : CalPinnedOneSite.Stmt)
    (ker : CalPinnedKernel.Stmt) (law : CalSamplingLaw.Stmt) : CalReverseMGF.Stmt := by
  unfold CalHistoryMGF.Stmt at history
  unfold CalPinnedOneSite.Stmt at one
  unfold CalPinnedKernel.Stmt at ker
  unfold CalReverseMGF.Stmt
  refine Cal.forLargeRules_mono ?_ one
  rintro r hr ⟨C, c, hC, hc, H₁, hH₁, one⟩
  have hr' := hr
  unfold Rules.Valid at hr'
  obtain ⟨hn, -, -, -, htv, -, -, -, -, -, -, ha₂, hmesh, -, hCL, -, -, hα, -, -, -, -, -, -, -,
    -, -, -, -, -, -, hCmove, hcDrop, hcPath, -⟩ := hr'
  have htv' := htv
  unfold Tests.Valid at htv'
  obtain ⟨-, -, -, -, hτ, -, -, -, -, -, hσ, -⟩ := htv'
  obtain ⟨b₀, hb₀, hist⟩ := history r.n hn r.Cmove r.Pmove r.cDrop r.cPath r.α r.s₀ hCmove
    hcDrop hcPath hα
  obtain ⟨v, hv, agree⟩ := HistoryLocalAgreement.proof r.α hα
  obtain ⟨Bg, cg, bg, hBg, hcg, -, agree⟩ := agree r.n hn r.Cmove r.Pmove r.cDrop r.cPath r.s₀
    hCmove hcDrop hcPath
  obtain ⟨H₂, -, ker⟩ := ker r hr
  refine ⟨max H₁ (max H₂ (max b₀ bg)), hH₁.trans (le_max_left _ _), fun H hH k diam mult => ?_⟩
  have hHH₁ : H₁ ≤ H := (le_max_left _ _).trans hH
  have hHH₂ : H₂ ≤ H := (le_max_left _ _).trans ((le_max_right _ _).trans hH)
  have hHb₀ : b₀ ≤ H := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hH))
  have hHbg : bg ≤ H := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hH))
  have hH0 : 0 ≤ H := zero_le_one.trans (hH₁.trans hHH₁)
  obtain ⟨Bh, th, hBh, hth, hist⟩ := hist (levelBound r.L diam k) ((r.L+1)^2*mult)
  set κ := C*(r.CL*(H+k)) with hκdef
  have hκ : 0 ≤ κ := by positivity
  obtain ⟨K₁, hK₁, hsqK⟩ := HistLog.square_exp (c := c/4) (by positivity)
  set Kres := residualConstant r.L ((2*levelBound r.L diam k+1)^2) ((r.L+1)^2*mult) Bg v κ c K₁
    with hKres
  have hKres0 : 0 ≤ Kres := by
    rw [hKres]
    unfold residualConstant
    positivity
  refine ⟨Bh + Kres, th, by linarith, hth, ?_⟩
  intro s hs D hsH E hE tr hdir hk hk' m hm A hA
  have hCh := hE.1
  have hsn : s.n = r.n := hCh.1
  have hsL : s.L = r.L := hCh.2.1
  have hsmesh : s.mesh = r.t.mesh := hCh.2.2.1
  have heqs := hCh.2.2.2.2.2.2.1
  have hobs := hCh.2.2.2.2.2.2.2.2.1
  have hclock := hCh.2.2.2.2.2.2.2.2.2.1
  have hguard := hCh.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨radius, hinputs⟩ := hCh.2.2.2.2.2.2.2.2.2.2.2.2
  have hn3 : 3 ≤ s.n := by rw [hsn]; exact hn
  rw [← hsn] at hist agree
  have hbH : ∀ i ≤ s.J, H ≤ D.b i := fun i hi => hsH ▸ hclock.2.2.1 i hi
  have hL : ∀ i : Fin s.J, (s.grid hs true i).Legal := fun i => (hobs true i).1
  have hBle : ∀ t : ℝ, Bh*m*t^2 ≤ (Bh + Kres)*m*t^2 := fun t => by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
      (sq_nonneg _)
    linarith
  -- the appended reverse kernels, at any level of depth at most `k`
  have happend : ∀ i : Fin (s.J+1), depth i ≤ k →
      ∀ A : Fin m → Finset (s.LevelSite true i), (∀ a, (A a).Nonempty) →
      (∀ a, letI := s.levelNeZero hs true (Fin.last s.J)
        Hist.setDiameter (R := s.sideAt true (Fin.last s.J))
          ((A a).image (Cal.ancestor s true i (Fin.last s.J))) ≤ diam) →
      (∀ y : s.LevelSite true (Fin.last s.J), (Finset.univ.filter fun a =>
        y ∈ (A a).image (Cal.ancestor s true i (Fin.last s.J))).card ≤ mult) →
      ∀ V ∈ outputSupport s true i r.a₂ r.cut,
      ∀ f : ∀ a, Config (A a) s.n → ℝ, (∀ a, Measurable (f a) ∧ ∀ x, |f a x| ≤ 1) →
      ∀ t : ℝ, |t| ≤ th →
      let F := fun q : Level s true i => ∑ a, f a (restrictField (A a) q)
      Real.log (∫ q, Real.exp (t*(F q - ∫ q', F q' ∂E.appendReverse i V))
        ∂E.appendReverse i V) ≤ (Bh + Kres)*m*t^2 := by
    intro i hik A hne hdiam hmult V hV f hf t ht F
    have : NeZero (s.sideAt true i) := s.levelNeZero hs true i
    obtain ⟨hw1, -, hw3⟩ := windows_bounds hs hL i hik A hne hdiam hmult
    rw [hsL] at hw1
    let := (E.appended i).order
    have happ := hE.2.1.2 i
    have hprop := happ.1
    have hsmooth := happ.2.1
    have hterm := happ.2.2.2.1
    have hdb : (E.appended i).data.b = D.b i.val := happ.2.2.2.2.1
    obtain ⟨rad, hstage⟩ := happ.2.2.2.2.2
    have hmesh0 : 0 < s.mesh := by rw [hsmesh]; omega
    have hchartV : V ∈ chart r.t.τ := by
      have h := ((hguard true i).2.2 V
        (chord_le_of_mem_outputSupport ha₂ hmesh0 r.cut hV)).2
      intro e
      exact (h e).trans_le (by linarith)
    have hstate : Hist.spinState V ∈ (E.appended i).data.chart := by
      rw [hterm.2.2.1]
      exact hchartV
    have hR : 3 ≤ s.sideAt true i.val := hs.2.2.2.2.2.2.2.2.1 true i.val (by omega)
    rw [show E.appendReverse i V = ((E.appended i).data.weights ∅).reverse (Hist.spinState V)
      from hE.2.2.2.2.1.2.2.1 i V hV]
    refine le_trans ?_ (hBle t)
    have hb : b₀ ≤ (E.appended i).data.b := by
      rw [hdb]
      exact hHb₀.trans (hbH i.val (by omega))
    refine log_exp_history_le (E.appended i).data hterm.1 hn3 hCmove hcDrop hcPath hR hprop
      hsmooth (Hist.spinState V) hstate A f hf fun G hG => ?_
    refine hist (s.sideAt true i.val) hR _ _ _ (E.appended i).data hb hprop hsmooth
      hstage.incoming (Hist.spinState V) hstate m A (fun a => ⟨hne a, ?_⟩) (fun x => ?_) G hG t ht
    · exact Finset.sup_le fun x hx => Finset.sup_le fun y hy => hw1 a x hx y hy
    · exact (hw3 x).trans (Nat.le_mul_of_pos_left _ (by positivity))
  -- the sampled output is measurable
  have houtput : ∀ i : Fin (s.J+1),
      Measurable (output (R := s.sideAt true i) (K := s.mesh) E.samplers) := by
    intro i
    have hK : 2 ≤ s.mesh := by rw [hsmesh]; exact hmesh
    have hleg : 3 ≤ s.sideAt true i.val / s.mesh := by
      rw [hsmesh]; exact hCh.2.2.2.2.2.1 true i.val (by omega)
    have : NeZero (s.sideAt true i.val) := s.levelNeZero hs true i
    have : NeZero (s.sideAt true i.val / s.mesh) := ⟨by omega⟩
    obtain ⟨cK, hcK, hS⟩ := hE.2.2.1
    exact (law s.n hn3 s.mesh (s.sideAt true i.val) hK hleg r.a₂ r.cut (by linarith) cK hcK
      E.samplers hS (fun _ => 0) measurable_const ⟨0, by simp⟩).1
  have hsupp : ∀ (i : Fin (s.J+1)) (ω : Run s true → VArray s true i), Measurable ω →
      ∀ᵐ V ∂E.P.map (fun z => output (K := s.mesh) E.samplers (ω z)),
        V ∈ outputSupport s true i r.a₂ r.cut := by
    intro i ω hω
    have hS : MeasurableSet (outputSupport s true i r.a₂ r.cut) :=
      isClosed_closure.measurableSet
    exact (ae_map_iff ((houtput i).comp hω).aemeasurable hS).mpr (ae_of_all _ fun z =>
      CalOutputSupport.proof_of law r hr s hs D E hE i (ω z))
  cases tr with
  | forward i => exact absurd trivial hdir
  | append i u =>
    cases u with
    | false => exact absurd trivial hdir
    | true =>
      have hω : Measurable fun z : Run s true => z.ωApp i :=
        (measurable_pi_apply i).comp measurable_snd.snd
      refine (hsupp i _ hω).mono fun V hV f hf => ?_
      intro F t ht
      exact happend i hk' A (fun a => (hA.1 a).1) (fun a => (hA.1 a).2) hA.2 V hV f hf t ht
  | terminal u =>
    cases u with
    | false => exact absurd trivial hdir
    | true =>
      have hω : Measurable fun z : Run s true => z.ω := measurable_snd.fst
      refine (hsupp (Fin.last s.J) _ hω).mono fun V hV f hf => ?_
      intro F t ht
      have h1 := hE.2.2.2.2.1.2.2.2 V hV
      have h2 := hE.2.2.2.2.1.2.2.1 (Fin.last s.J) V hV
      have heq : E.reverse.terminal V = E.appendReverse (Fin.last s.J) V := by
        rw [h1, h2, hE.2.1.1]
      change Real.log (∫ q, Real.exp (t*(F q - ∫ q', F q' ∂E.reverse.terminal V))
        ∂E.reverse.terminal V) ≤ (Bh + Kres)*m*t^2
      rw [heq]
      exact happend (Fin.last s.J) hk' A (fun a => (hA.1 a).1) (fun a => (hA.1 a).2) hA.2 V hV
        f hf t ht
  | backward i =>
    have hinput : ∀ᵐ V ∂E.P.map (Run.v i.succ), V ∈ levelSupport D r.t true i.succ :=
      mem_ae_iff.mpr (hE.2.2.2.2.2.2.2.2.1 i.succ)
    refine hinput.mono fun V hV f hf => ?_
    intro F t ht
    have hiJ : i.val < s.J := i.isLt
    have hdepth : s.J - i.val ≤ k := hk'
    have hVchart : V ∈ chart r.t.τ :=
      levelSupport_subset_chart i.succ (hguard true i.succ).1 hV
    let := (D.steps true i).order
    have hstep := (heqs true).2.2.1 i
    have hprop := hstep.1
    have hsmooth := hstep.2.1
    have hobsstep := hstep.2.2.1
    have hdb : (D.steps true i).data.b = D.b i.val := hstep.2.2.2.2.1
    have hZstep : (D.laws true).Zstep i = (D.steps true i).data.Z ∅ := hstep.2.2.2.2.2
    have hstage := (hinputs true).2.1 i
    have hg := hL i
    have hR : 3 ≤ (s.grid hs true i).coarse := hg.1
    have hgL : (s.grid hs true i).L = r.L := hsL
    have hb : D.b i.val ≤ r.CL*(H+k) := by
      refine (hclock.2.2.2.2.1 i.val (by omega)).2.2.trans ?_
      rw [hsH]
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hCL.le
      exact_mod_cast hdepth
    have norm := HistoryNormalisation.proof s.n hn3 r.Cmove r.Pmove r.cDrop r.cPath hCmove
      hcDrop hcPath (s.grid hs true i).coarse hR _ _ _ (D.steps true i).data hprop hsmooth ∅
      MeasurableSet.empty
    have hchartd : (D.steps true i).data.chart = {r' | r'.1 ∈ chart r.t.τ} := hobsstep.2.2.2.1
    have hZ0 : ∀ q ∈ chart r.t.τ, 0 ≤ (D.laws true).Zstep i (q, V) := fun q hq => by
      rw [hZstep]
      have hqV : (q, V) ∈ (D.steps true i).data.chart := by rw [hchartd]; exact hq
      exact zero_le_one.trans (norm.2.2.2.2.2 _ hqV).2.1
    have hfac := (((heqs true).1).2.2 i V hVchart).1
    obtain ⟨hprob, hreschart, hresadm⟩ := residual_facts (r := r) i V hfac hZ0 hσ
    obtain ⟨res, hres⟩ : ∃ res : Measure (Config (s.grid hs true i).X s.n),
        res = Cal.residual D r i V := ⟨_, rfl⟩
    have : IsProbabilityMeasure res := hres ▸ hprob
    have hmargin : ∀ q, Admissible ((D.laws true).centres i V) r.t.σ q → q ∈ chart r.t.τ := by
      intro q hq e
      have h := (hobsstep.2.2.2.2.2.2.2.2.2.2.2.1 V hVchart q hq).1
      exact (h e).trans_le (by linarith)
    -- the pinned kernels of the residual field
    have hker := fun B => ker s hs D (hsH ▸ hHH₂) hCh i B
    choose K hKm hK using hker
    have pinning : Pinning (g := s.grid hs true i) res
        ((D.laws true).centres i V) r.t.σ κ c := by
      refine
        { kernel := fun B => (K B).comap (fun a => (V, a)) measurable_prodMk_left
          markov := fun B => ?_
          dis := fun B => hres ▸ (hK B V hV).2
          support := fun B a ha => ?_
          law := hres ▸ hresadm
          variation := ?_ }
      · exact ⟨fun a => (hKm B).isProbabilityMeasure (V, a)⟩
      · change ∀ᵐ q ∂K B (V, a), _
        rw [((hK B V hV).1 a ha).2.2]
        exact pinned_support B _ _ _ _ _ _ V a ha hσ
      · intro B A' hA' hAB a a' ha ha' z hz free
        change (SigmaModel.Bg.tv ((K B (V, a)).map free) ((K B (V, a')).map free)).toReal ≤ _
        rw [((hK B V hV).1 a ha).2.2, ((hK B V hV).1 a' ha').2.2]
        refine (one s hs D (hsH ▸ hHH₁) hCh i V hV A' B hA' hAB a a' ha ha' z hz).trans ?_
        refine mul_le_mul_of_nonneg_right ?_
          (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
        exact mul_le_mul_of_nonneg_left hb hC.le
    -- the windows at the level of the fine field and their blocks
    have : NeZero (s.sideAt true i.val) := s.levelNeZero hs true i.castSucc
    obtain ⟨hw1, hw2, hw3⟩ := windows_bounds hs hL i.castSucc (k := k) (diam := diam)
      (mult := mult) hdepth A (fun a => (hA.1 a).1) (fun a => (hA.1 a).2) hA.2
    rw [hsL] at hw2
    obtain ⟨hbl1, hbl2⟩ := blocks_bounds (g := s.grid hs true i) hg A hw2 hw3
    rw [hgL] at hbl2
    have hne : ∀ a, ((A a).image (s.grid hs true i).index).Nonempty := fun a =>
      (hA.1 a).1.image _
    have hdiamb : ∀ a, Hist.setDiameter (R := (s.grid hs true i).coarse)
        ((A a).image (s.grid hs true i).index) ≤ levelBound r.L diam k := by
      intro a
      refine Finset.sup_le fun y hy => Finset.sup_le fun y' hy' => ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hy'
      have : NeZero (s.sideAt true (Fin.last s.J)) := s.levelNeZero hs true (Fin.last s.J)
      have hfar : siteDist
          (Cal.ancestor s true i.castSucc (Fin.last s.J) x)
          (Cal.ancestor s true i.castSucc (Fin.last s.J) x') ≤ diam := by
        have h := (hA.1 a).2
        unfold Hist.setDiameter at h
        have hmx := Finset.mem_image_of_mem (Cal.ancestor s true i.castSucc (Fin.last s.J)) hx
        have hmx' := Finset.mem_image_of_mem (Cal.ancestor s true i.castSucc (Fin.last s.J)) hx'
        exact (Finset.le_sup (f := fun y => siteDist
          (Cal.ancestor s true i.castSucc (Fin.last s.J) x) y) hmx').trans
          ((Finset.le_sup (f := fun x => ((A a).image
            (Cal.ancestor s true i.castSucc (Fin.last s.J))).sup fun y => siteDist x y)
            hmx).trans h)
      have hlast : i.val + 1 ≤ (Fin.last s.J).val := by
        simp only [Fin.val_last]; omega
      have hfar' := (congrArg₂ siteDist (ancestor_step i hg (Fin.last s.J) hlast x)
        (ancestor_step i hg (Fin.last s.J) hlast x')).symm.le.trans hfar
      have h := siteDist_le_levelBound hs hL diam _ i.succ rfl _ _ hfar'
      rw [hsL] at h
      refine h.trans (levelBound_monotone _ _ ?_)
      simp only [Fin.val_succ]
      omega
    have hagree : ∀ r₁ ∈ (D.steps true i).data.chart, ∀ r₂ ∈ (D.steps true i).data.chart,
        ∀ (A' : Finset (s.grid hs true i).Y) (l : ℕ), A'.Nonempty →
        (D.steps true i).data.Agree (Compact.neighbourhood A' l) r₁ r₂ →
        ∀ F : (D.steps true i).data.Collection → ℂ, localTest (D.steps true i).data A' F →
        (∀ γ, ‖F γ‖ ≤ 1) →
        ‖(∫ γ, F γ ∂(D.steps true i).data.π ∅ r₁) -
          ∫ γ, F γ ∂(D.steps true i).data.π ∅ r₂‖ ≤ Bg * A'.card * Real.exp (-v*l) := by
      intro r₁ h₁ r₂ h₂ A' l hA' hag G hG hG1
      have hbd : bg ≤ (D.steps true i).data.b := by
        rw [hdb]
        exact hHbg.trans (hbH i.val (by omega))
      refine (agree (s.grid hs true i).coarse hR _ _ _ (D.steps true i).data hbd hprop hsmooth
        hstage.incoming ∅ ∅ MeasurableSet.empty MeasurableSet.empty r₁ h₁ r₂ h₂ A' l hA' hag
        (fun _ _ => Iff.rfl) G hG hG1).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hcb : 0 ≤ cg * (D.steps true i).data.b := by
        refine mul_nonneg hcg.le ?_
        rw [hdb]
        exact hH0.trans (hbH i.val (by omega))
      linarith
    have hmgf : ∀ r₁ ∈ (D.steps true i).data.chart,
        ∀ G : Fin m → (D.steps true i).data.Collection → ℝ,
        (∀ a, localTest (D.steps true i).data ((A a).image (s.grid hs true i).index)
          (fun γ => (G a γ : ℂ)) ∧ ∀ γ, |G a γ| ≤ 1) →
        Real.log (∫ γ, Real.exp (t*((∑ a, G a γ) -
          ∫ η, ∑ a, G a η ∂(D.steps true i).data.π ∅ r₁))
          ∂(D.steps true i).data.π ∅ r₁) ≤ Bh*m*t^2 := by
      intro r₁ h₁ G hG
      have hbd : b₀ ≤ (D.steps true i).data.b := by
        rw [hdb]
        exact hHb₀.trans (hbH i.val (by omega))
      exact hist (s.grid hs true i).coarse hR _ _ _ (D.steps true i).data hbd hprop hsmooth
        hstage.incoming r₁ h₁ m (fun a => (A a).image (s.grid hs true i).index)
        (fun a => ⟨hne a, hdiamb a⟩) hbl2 G hG t ht
    have main := log_exp_step_le (g := s.grid hs true i) hg (D.steps true i).data hobsstep.1 hn3
      hCmove hcDrop hcPath hR hprop hsmooth hchartd res (hres ▸ hreschart) V
      ((D.laws true).centres i V) hmargin pinning hκ hc (E := Bg) (v := v) (K₁ := K₁) hBg.le hv
      hK₁.le (fun δ hδ => by
        refine le_trans ?_ (hsqK δ hδ)
        have : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
        nlinarith) hagree A hne hbl1 hbl2 f hf hmgf
    have heq : E.reverse.steps i V =
        (res.bind fun q => ((D.steps true i).data.weights ∅).joint (q, V)).map
          (fun z => ((D.steps true i).data.weights ∅).undo z.1 z.2) := by
      rw [hE.2.2.2.2.1.2.1 i V hV, hres]
      unfold Cal.residual Grid.reverseJoint
      rw [hZstep]
      rfl
    rw [hgL] at main
    change Real.log (∫ q, Real.exp (t*(F q - ∫ q', F q' ∂E.reverse.steps i V))
      ∂E.reverse.steps i V) ≤ (Bh + Kres)*m*t^2
    rw [heq]
    exact main

end SigmaModel
