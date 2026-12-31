module

public import SigmaModel.Proofs.Cal.ResidualAgreement.PinnedDensity
public import SigmaModel.Proofs.Cal.ResidualAgreement.Pinning
import SigmaModel.Proofs.Cal.ResidualAgreement.History
import SigmaModel.Proofs.Cal.ReverseMGF.Facts
import SigmaModel.Proofs.Hist.Normalisation.Proof

/-!
# Observation-stage facts for CalResidualAgreement

P2:L4654,L4693–4697. The compact support lies in the chart, the observation guard
contains the residual disks, and the history factor is positive there.
-/

public section

open MeasureTheory ProbabilityTheory
open SigmaModel.Cal SigmaModel.Compact SigmaModel.Stiff SigmaModel.Hist

namespace SigmaModel.CalResidualAgreement

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules} {i : Fin s.J}

/-- The regularity and support facts used for both output fields at one stage. -/
structure StageFacts (D : Chain s hs) (r : Rules) (i : Fin s.J) : Prop where
  legal : (s.grid hs true i).Legal
  energy : letI := s.levelNeZero hs true i.castSucc
    IncrementMatch true r.t.τ 1 r.η r.s₀ ((D.laws true).U i.castSucc)
    ((D.laws true).U i.castSucc)
  centres : (s.grid hs true i).LocalCentres r.t.τ r.j ((D.laws true).centres i)
  chart : ∀ V ∈ levelSupport D r.t true i.succ, V ∈ Compact.chart r.t.τ
  disk : ∀ V ∈ levelSupport D r.t true i.succ, ∀ q,
    (∀ x, residualChord q ((D.laws true).centres i V) x ≤ 2 * r.t.σ) → q ∈ Compact.chart r.t.τ
  positive : ∀ V : Level s true i.succ, ∀ q ∈ Compact.chart r.t.τ, 0 < (D.laws true).Zstep i (q,V)
  residual : ∀ V ∈ levelSupport D r.t true i.succ,
    IsProbabilityMeasure (Cal.residual D r i V) ∧
    (∀ᵐ q ∂Cal.residual D r i V, CalReverseMGF.Admissible ((D.laws true).centres i V) r.t.σ q)

theorem stageFacts (hr : r.Valid) (hD : r.ChainInput D) (i : Fin s.J) : StageFacts D r i := by
  obtain ⟨hn, -, -, -, ht, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hCmove, hDrop, hPath, -⟩ := hr
  obtain ⟨hn', -, -, -, -, -, hEq, hLev, hObs, -, -, hGuards, -⟩ := hD
  have hσ : 0 < r.t.σ := ht.2.2.2.2.2.2.2.2.2.2.1
  have hτ : 0 < r.t.τ := ht.2.2.2.2.1
  let g := s.grid hs true i
  let := (D.steps true i).order
  obtain ⟨hprop, hsm, hstep, -, -, hZ⟩ := (hEq true).2.2.1 i
  have hchartd : (D.steps true i).data.chart = {r' | r'.1 ∈ Compact.chart r.t.τ} := hstep.2.2.2.1
  have hg := (hObs true i).1
  obtain ⟨Sstar, -, hcentres, -⟩ := (hObs true i).2.2.2.2.2.2.2.2.1
  have hGuard := CalReverseMGF.levelSupport_subset_chart (D := D) i.succ (hGuards true i.succ).1
  have hPos (V : Level s true i.succ) (q : Level s true i.castSucc) (hq : q ∈ Compact.chart r.t.τ) :
      0 < (D.laws true).Zstep i (q,V) := by
    have hnorm := HistoryNormalisation.proof s.n (hn' ▸ hn) r.Cmove r.Pmove r.cDrop r.cPath
      hCmove hDrop hPath g.coarse hg.1 _ _ _ (D.steps true i).data hprop hsm ∅ MeasurableSet.empty
    have hqV : (q,V) ∈ (D.steps true i).data.chart := by rw [hchartd]; exact hq
    rw [hZ]
    exact zero_lt_one.trans_le (hnorm.2.2.2.2.2 _ hqV).2.1
  refine ⟨hg, ((hLev i.castSucc).1 true).2, hcentres, hGuard, ?_, hPos, ?_⟩
  · intro V hV q hq e
    exact ((hstep.2.2.2.2.2.2.2.2.2.2.2.1 V (hGuard hV) q hq).1 e).trans_le (by linarith)
  · intro V hV
    have hfac := ((hEq true).1.2.2 i V (hGuard hV)).1
    obtain ⟨hProb, -, hAd⟩ := CalReverseMGF.residual_facts (r := r) i V hfac
      (fun q hq => (hPos V q hq).le) hσ
    exact ⟨hProb, hAd⟩

/-- The history bound in the observation's fine and coarse coordinates. -/
structure LogIncrements (D : Chain s hs) (r : Rules) (i : Fin s.J) (K v : ℝ) : Prop where
  bound : ∀ (B : Finset (s.grid hs true i).Y) (l : ℕ), B.Nonempty →
    ∀ (V V' : Level s true i.succ) (p q p' q' : Level s true i.castSucc),
    p ∈ Compact.chart r.t.τ → q ∈ Compact.chart r.t.τ →
    p' ∈ Compact.chart r.t.τ → q' ∈ Compact.chart r.t.τ →
    (∀ x, (s.grid hs true i).index x ∉ B → p x = q x ∧ p' x = q' x) →
    (∀ x, (s.grid hs true i).index x ∈ Compact.neighbourhood B l → p x = p' x ∧ q x = q' x) →
    (∀ y ∈ Compact.neighbourhood B l, V y = V' y) →
    |(Real.log ((D.laws true).Zstep i (q,V)) - Real.log ((D.laws true).Zstep i (p,V))) -
      (Real.log ((D.laws true).Zstep i (q',V')) - Real.log ((D.laws true).Zstep i (p',V')))| ≤
      K * B.card * Real.exp (-v * l)

theorem chain_history {r : Rules} (hr : r.Valid) :
    ∃ K v H₀ : ℝ, 0 < K ∧ 0 < v ∧ 1 ≤ H₀ ∧
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H → r.ChainInput D →
      ∀ i : Fin s.J, LogIncrements D r i K v := by
  obtain ⟨hn, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hα, -, -, -, -, -, -, -, -, -, -,
    -, -, -, hC, hc₀, hcPath, -⟩ := hr
  obtain ⟨K, v, H₀, hK, hv, hH₀, hist⟩ :=
    history_increment_constants hn hα hC hc₀ hcPath (P := r.Pmove) (sStar := r.s₀)
  refine ⟨K, v, H₀, hK, hv, hH₀, ?_⟩
  intro s hs D hH hD i
  obtain ⟨hn', -, -, -, -, -, hEq, -, hObs, hClock, -, -, radius, hInputs⟩ := hD
  rw [← hn'] at hist
  let g := s.grid hs true i
  let := (D.steps true i).order
  let d := (D.steps true i).data
  obtain ⟨hProp, hSmooth, hObsStep, -, hb, hZ⟩ := (hEq true).2.2.1 i
  have hStage := (hInputs true).2.1 i
  have hstrength : H₀ ≤ d.b := hH.trans (hb ▸ (hClock.2.2.1 i.val (by omega)))
  have hchart : d.chart = {z | z.1 ∈ Compact.chart r.t.τ} := hObsStep.2.2.2.1
  have how (z : g.X ⊕ g.Y) : d.blockOf z = Sum.elim g.index id z := by
    rw [Hist.StepData.blockOf]
    rw [show d.block = g.index from hObsStep.1, show d.obsBlock = id from hObsStep.2.1]
  have hag (N : Finset g.Y) (a a' : Hist.State g.X g.Y s.n)
      (hf : ∀ x, g.index x ∈ N → a.1 x = a'.1 x)
      (hc : ∀ y ∈ N, a.2 y = a'.2 y) : d.Agree N a a' := by
    intro z hz
    rw [how] at hz
    cases z with
    | inl x => exact hf x hz
    | inr y => exact hc y hz
  have hR := (hObs true i).1.1
  refine ⟨fun B l hB V V' p q p' q' hp hq hp' hq' hoff hon hV => ?_⟩
  have hf : ∀ z : Hist.State g.X g.Y s.n, z.1 ∈ Compact.chart r.t.τ → z ∈ d.chart := by
    rw [hchart]
    exact fun _ h => h
  have hpaths : d.hasPaths = true → ∀ j, (d.rules j).PathMaps r.Cmove :=
    fun h => hStage.pathMaps (hObsStep.2.2.1.symm.trans h)
  have hLocal := hist g.coarse hR g.X g.Y g.TestLabel d hstrength hProp hSmooth
    hStage.incoming hpaths
  have hh := hLocal B l hB (p,V) (hf _ hp) (q,V) (hf _ hq) (p',V') (hf _ hp') (q',V') (hf _ hq')
    (hag _ _ _ (fun x hx => (hoff x (Finset.mem_sdiff.mp hx).2).1) (fun _ _ => rfl))
    (hag _ _ _ (fun x hx => (hoff x (Finset.mem_sdiff.mp hx).2).2) (fun _ _ => rfl))
    (hag _ _ _ (fun x hx => (hon x hx).1) hV) (hag _ _ _ (fun x hx => (hon x hx).2) hV)
  simpa only [hZ] using hh

theorem pinned_oscillation (S : StageFacts D r i) {K v : ℝ}
    (hlog : LogIncrements D r i K v) (hb : 0 ≤ D.b i.val)
    (B : Finset (s.grid hs true i).Y) {l : ℕ} (hl : r.s₀ ≤ l) (hB : B.Nonempty)
    (V V' : Level s true i.succ)
    (hV : ∀ y ∈ Compact.neighbourhood B l, V y = V' y)
    (hS : ∀ x, (s.grid hs true i).index x ∈ Compact.neighbourhood B l →
      (D.laws true).centres i V x = (D.laws true).centres i V' x)
    (u u' : Config (freeSites (s.grid hs true i) B) s.n) :
    let g := s.grid hs true i
    let U := (D.laws true).U i.castSucc
    let Z := (D.laws true).Zstep i
    let SV := (D.laws true).centres i V
    let SV' := (D.laws true).centres i V'
    centreFill B SV u ∈ Compact.chart r.t.τ → centreFill B SV u' ∈ Compact.chart r.t.τ →
    centreFill B SV' u ∈ Compact.chart r.t.τ → centreFill B SV' u' ∈ Compact.chart r.t.τ →
    |(pinnedExponent B r.φ r.t (D.b i.val) U SV Z V u -
        pinnedExponent B r.φ r.t (D.b i.val) U SV' Z V' u) -
      (pinnedExponent B r.φ r.t (D.b i.val) U SV Z V u' -
        pinnedExponent B r.φ r.t (D.b i.val) U SV' Z V' u')| ≤
      D.b i.val * (freeSites g B).card * Real.exp (-r.η * l) +
        K * B.card * Real.exp (-v * l) := by
  intro g U Z SV SV' hq hp hq' hp'
  let q := centreFill B SV u
  let p := centreFill B SV u'
  let q' := centreFill B SV' u
  let p' := centreFill B SV' u'
  have hsub : B ⊆ Compact.neighbourhood B l :=
    fun x hx => Compact.mem_nbhd.mpr ⟨x, hx, by simp [siteDist]⟩
  have hU := energy_increment (φ := r.φ) (t := r.t) S.legal S.energy hl
    (fun y hy => hV y (hsub hy)) hS u u' hq hp hq' hp'
  have hZ := hlog.bound B l hB V V' p q p' q' hp hq hp' hq'
    (fun x hx => by simp only [p, q, p', q', fill_of_notMem hx, and_self])
    (fun x hx => ⟨fills_agree hS u' x hx, fills_agree hS u x hx⟩) hV
  let F : Config g.X s.n → ℝ := fun z => U z + g.Wzero r.φ z V + r.t.Dres z SV
  let F' : Config g.X s.n → ℝ := fun z => U z + g.Wzero r.φ z V' + r.t.Dres z SV'
  have hh := abs_add_le
    (-D.b i.val * ((F q - F p) - (F' q' - F' p')))
    ((Real.log (Z (q,V)) - Real.log (Z (p,V))) -
      (Real.log (Z (q',V')) - Real.log (Z (p',V'))))
  rw [abs_mul, abs_neg, abs_of_nonneg hb] at hh
  have hU' : |(F q - F p) - (F' q' - F' p')| ≤
      (freeSites g B).card * Real.exp (-r.η * l) := hU
  have he := add_le_add (mul_le_mul_of_nonneg_left hU' hb) hZ
  rw [← mul_assoc] at he
  refine (le_of_eq ?_).trans (hh.trans he)
  congr 1
  dsimp only [pinnedExponent, F, F', p, q, p', q']
  ring

end SigmaModel.CalResidualAgreement
