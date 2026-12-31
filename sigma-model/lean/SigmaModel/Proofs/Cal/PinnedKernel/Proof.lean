module

public import SigmaModel.Proofs.Cal.PinnedKernel.Kernel
public import SigmaModel.Proofs.Compact.FactorGuards.RegularFactorGuards
public import SigmaModel.Proofs.Hist.PartitionSmooth.Closed.HistoryPartitionSmooth
public import SigmaModel.Proofs.Hist.TerminalData.Tests

/-!
# CalPinnedKernel
P2:L4654,L4672,L4898–4902. The reference observation step supplies the chart
guard and the positive history factor for the pinned residual density.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace SigmaModel

open Compact Stiff Cal Hist

namespace CalPinnedKernel

private theorem support_chart {s : Schedule} {hs : s.Valid} (D : Chain s hs)
    (t : Tests) (i : Fin (s.J+1))
    (hg : letI := s.levelNeZero hs true i
      CutoffGuards (R := s.sideAt true i) (n := s.n) t) :
    levelSupport D t true i ⊆ chart t.τ := by
  let _ : NeZero (s.sideAt true i) := s.levelNeZero hs true i
  have hsupp : levelSupport D t true i ⊆ {q | Ecut t.rate q ≤ 3 * t.T} := by
    apply closure_minimal _ (HistoryTerminalData.isClosed_Ecut_le t.rate _)
    intro q hq
    apply HistoryTerminalData.Ecut_le_of_chi_ne hg
    intro x hx
    change 0 < compactWeight t (D.b i.val) ((D.laws true).U i) q at hq
    unfold compactWeight at hq
    split_ifs at hq
    · rw [Finset.prod_eq_zero (Finset.mem_univ x) hx, mul_zero] at hq
      exact lt_irrefl _ hq
    · exact lt_irrefl _ hq
  intro q hq
  have hT : 0 < t.T := hg.1.2.2.2.2.2.2.2.1
  have he : Ecut t.rate q ≤ 3 * t.T := hsupp hq
  exact HistoryTerminalData.mem_chart_of_Ecut_le hg (by linarith)

private theorem continuous_centres {g : Grid} {n j : ℕ} {τ : ℝ}
    {S : Config g.Y n → Config g.X n}
    (hτ : 0 < τ) (hS : g.LocalCentres τ j S) : ContinuousOn S (chart τ) := by
  apply continuousOn_pi.mpr
  intro x
  apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
  refine (HistoryObservationKernel.continuousOn_of_normalizedExtension
    (hS.2.2 x).continuousOn).mono ?_
  intro V hV e
  exact (hV e).trans (by linarith)

private theorem continuous_history {g : Grid} {n : ℕ} {τ : ℝ}
    {Z : State g.X g.Y n → ℝ}
    (hZ : SmoothOn Z {z | z.1 ∈ chart τ}) :
    ContinuousOn Z ((chart τ : Set (Config g.X n)) ×ˢ (chart τ : Set (Config g.Y n))) := by
  unfold SmoothOn at hZ
  have hz := HistoryObservationKernel.continuousOn_of_normalizedExtension hZ.continuousOn
  have hj : Continuous (joinState : State g.X g.Y n → Config (g.X ⊕ g.Y) n) := by
    apply continuous_pi
    rintro (x | y)
    · exact (continuous_apply x).comp continuous_fst
    · exact (continuous_apply y).comp continuous_snd
  exact hz.comp hj.continuousOn (fun _ hp => hp.1)

end CalPinnedKernel

open CalPinnedKernel

theorem CalPinnedKernel.proof : CalPinnedKernel.Stmt := by
  intro r hr
  refine ⟨1, le_rfl, ?_⟩
  intro s hs D _ hCI i
  dsimp only
  intro B
  let g := s.grid hs true i
  let d := (D.steps true i).data
  let _ : LinearOrder g.TestLabel := (D.steps true i).order
  let _ : NeZero (s.sideAt true i.castSucc) := s.levelNeZero hs true i.castSucc
  let U := (D.laws true).U i.castSucc
  let S := (D.laws true).centres i
  let Z := (D.laws true).Zstep i
  obtain ⟨-, -, -, -, -, -, hhist, hlevels, hobs, -, -, hguards, -⟩ := hCI
  obtain ⟨hd, hsm, hstep, -, hb, hZe⟩ := (hhist true).2.2.1 i
  obtain ⟨hg, -, -, -, -, -, -, -, ⟨Sstar,hS⟩, -⟩ := hobs true i
  obtain ⟨-, -, -, hchart, -, -, -, hmean, -, -, -, hmargin, -⟩ := hstep
  have ht := hr.2.2.2.2.1
  have hτ : 0 < r.t.τ := ht.2.2.2.2.1
  have hUs : ContDiffOn ℝ (⊤ : ℕ∞)
      (normalizedExtension (show Config g.X s.n → ℝ from U))
      (ambientChart (chart r.t.τ : Set (Config g.X s.n))) := ((hlevels i.castSucc).1 true).1.1
  have hUc : ContinuousOn U (chart r.t.τ) :=
    HistoryObservationKernel.continuousOn_of_normalizedExtension hUs.continuousOn
  have hSc := continuous_centres hτ hS.2.1
  have hN := HistoryNormalisation.proof s.n hs.1 r.Cmove r.Pmove r.cDrop r.cPath
    hd.positive.1 hd.positive.2.2.1 hd.positive.2.2.2 g.coarse hg.1
    g.X g.Y g.TestLabel d hd hsm ∅ MeasurableSet.empty
  have hZpos (q : Config g.X s.n) (hq : q ∈ chart r.t.τ) (V : Config g.Y s.n) :
      1 ≤ Z (q,V) := by
    have hmem : (q,V) ∈ d.chart := hchart.symm ▸ hq
    change 1 ≤ (D.laws true).Zstep i (q,V)
    rw [hZe]
    exact (hN.2.2.2.2.2 (q,V) hmem).2.1
  have hsmZ := ((HistoryPartitionSmooth.proof s.n hs.1 r.Cmove r.Pmove r.cDrop r.cPath
    hd.positive.1 hd.positive.2.2.1 hd.positive.2.2.2 g.coarse hg.1
    g.X g.Y g.TestLabel d hd hsm).1 ∅ MeasurableSet.empty).1
  rw [hchart, ← hZe] at hsmZ
  have hZc := continuous_history hsmZ
  have hmean₀ (q : Config g.X s.n) (hq : q ∈ chart r.t.τ) (y : g.Y) :
      g.mean r.φ q y ≠ 0 :=
    norm_ne_zero_iff.mp ((lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (hmean q hq y)).ne')
  let I : Input g s.n := ⟨r.φ, r.t, D.b i.val, U, S, Z, ht, hUc, hSc, hZc,
    fun q hq V _ => zero_lt_one.trans_le (hZpos q hq V), hmean₀,
    fun V hV q hq e => ((hmargin V hV q hq).1 e).trans (by linarith)⟩
  have hbpos : 0 < D.b i.val := hb ▸ zero_lt_one.trans_le hd.positive.2.1
  have hfac := (CompactRegularFactorGuards.proof s.n hs.1 g r.φ r.t hr.2.2.2.1 hg ht
    r.t.τ (r.t.τ / 4) hτ (by linarith) (D.b i.val) hbpos U S Z hUc hSc hZc
    (fun q hq V _ => hZpos q hq V) hmargin).1
  have hn : 0 < s.n := (by decide : 0 < 3).trans_le hs.1
  obtain ⟨K,hK,hprops⟩ := exists_pinned_kernel B I hn (fun V hV => (hfac V hV).2.1)
  exact ⟨K,hK,fun V hV => hprops V (support_chart D r.t i.succ (hguards true i.succ).1 hV)⟩

end SigmaModel
