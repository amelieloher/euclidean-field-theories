module

public import SigmaModel.Proofs.Step.DiskHolomorphic.ScalarBranch
public import SigmaModel.Proofs.Step.DiskHolomorphic.Cover

/-! Signed-cover branch of RestoredDiskHolomorphic (L7023–L7030). -/

public section

namespace SigmaModel.DiskHolomorphic

open Classical

variable {n : ℕ} {X₀ : StepData} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

private theorem coverLine {l : Line n X₀ G G'} {H : Type} [AddCommGroup H]
    (T : Periods H) (F : ℂ → TermFamily ℂ n H) (W : ℂ → WeightFamily ℂ n H)
    (hc : ∀ Y P E V, DifferentiableOn ℂ (fun z => (l.R z).counter Y P E V) l.U)
    (hf : ∀ Y P E V, DifferentiableOn ℂ (fun z => F z Y P E V) l.U)
    (hw : ∀ P E V, DifferentiableOn ℂ (fun z => W z P E V) l.U)
    (hS : CounterSums l T) (hM : MaskSums l T) (hK : JoinSums l T F W) :
    ∀ P E V, DifferentiableOn ℂ (fun z => (l.R z).coverOn T (F z) (W z) P E V) l.U := by
  have hfold := fold_counter_holo (X₀ := X₀) (D := l.D) l.frame T hc hS
  have hmask := fold_change_holo (X₀ := X₀) (D := l.D) l.frame T hM
  exact joinCover_holo (fun P : Restoration.ChangeKey T => P.1)
    (fun z P => (l.R z).changeOn T (F z) P.1) W
    (fun P V => change_holo (X₀ := X₀) (D := l.D) l.frame T F hf hfold hmask P.1 V) hw hK

private theorem coverOutput {l : Line n X₀ G G'} (hb₀ : 1 ≤ X₀.b)
    (hv : RawValues l) (hs : ScalarHolo l)
    (hSt : CounterSums l l.T') (hSp : CounterSums l Periods.plane)
    (hMt : MaskSums l l.T') (hMp : MaskSums l Periods.plane)
    (hKt : JoinSums l l.T' (fun z => (l.X z).smoothOut) (fun z => (l.X z).coverOut))
    (hKp : JoinSums l Periods.plane (fun z => (X₀.onPlane (l.D z)).smoothOut)
      (fun z => (X₀.onPlane (l.D z)).coverOut)) :
    (∀ P E V, DifferentiableOn ℂ (fun z => (X₀.nextBulk (l.D z) l.frame).cover P E V) l.U) ∧
      ∀ small P E V, DifferentiableOn ℂ (fun z =>
        splitRestoredCover l.T' l.w small
          ((l.R z).coverOn l.T' (l.X z).smoothOut (l.X z).coverOut) P E V) l.U := by
  have hb : ∀ z ∈ l.U, (l.R z).strength ≠ 0 := by
    intro z hz he
    have hb := (l.guard z hz).2
    rw [he, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans hb₀)] at hb
    linarith
  have hcounter := counter_holo (X₀ := X₀) (D := l.D) l.frame hv.plane hs.testSlope hs.shift hb
  have hp := coverLine (l := l) Periods.plane (fun z => (X₀.onPlane (l.D z)).smoothOut)
    (fun z => (X₀.onPlane (l.D z)).coverOut) hcounter hv.plane hv.planeCover hSp hMp hKp
  have ht := coverLine (l := l) l.T' (fun z => (l.X z).smoothOut) (fun z => (l.X z).coverOut)
    hcounter hv.torus hv.torusCover hSt hMt hKt
  refine ⟨?_, fun small P E V => ?_⟩
  · simpa only [StepData.nextBulk, Restoration.bulk, StepData.restoration, Line.R] using hp
  by_cases hP : l.T'.HasSmallLift l.w P ↔ small = true
  · simpa only [splitRestoredCover, ite_eq_left hP] using ht P E V
  · simpa only [splitRestoredCover, ite_eq_right hP] using
      (differentiableOn_const (𝕜 := ℂ) (s := l.U) (0 : ℂ))

private abbrev CoverResult (l : Line n X₀ G G') : Prop :=
  (∀ P E V, DifferentiableOn ℂ (fun z => (X₀.nextBulk (l.D z) l.frame).cover P E V) l.U) ∧
    ∀ small P E V, DifferentiableOn ℂ (fun z =>
      splitRestoredCover l.T' l.w small
        ((l.R z).coverOn l.T' (l.X z).smoothOut (l.X z).coverOut) P E V) l.U

private theorem coverAt {m : ℕ} {K : ℝ}
    (H : OnLines (n := n) (fun _ _ _ _ _ l => CoverResult l) m K X₀) :
    DiskHolomorphicAt n K X₀ 2 := by
  unfold DiskHolomorphicAt
  intro G G' _ _ T T' D₀ D₁ F₀ F₁ K₀ K₁ r δ κ w U hU
  dsimp only
  intro hO e v hf hg
  let l : Line n X₀ G G' := ⟨T, T', D₀, D₁, F₀, F₁, K₀, K₁, r, δ, κ, w, U,
    hU, e, v, hf, hg⟩
  have hOl : l.Admitted K := by
    simpa only [Line.Admitted, Line.X, Line.D, l] using hO
  have h := H G G' l hOl
  have h0 : (2 : Fin 3) ≠ 0 := by decide
  have h1 : (2 : Fin 3) ≠ 1 := by decide
  simpa only [CoverResult, Line.R, Line.D, Line.X, l, h0, h1, ite_false] using h

theorem disk_two (hLog : ExpLogDisk.Stmt) : RestoredDiskHolomorphic.At 2 := by
  intro hO hJ hS hM _ hK n Cl hn hc
  have hn2 : 2 ≤ n := by omega
  have h₁ := onLines_and hn2 (values_uniform hO hn hc)
    (scalar_uniform hLog hO hJ hS hn hc)
  have h₂ := onLines_and hn2 (jets_uniform hJ hn hc) (sums_uniform hS hn hc)
  have h₃ := onLines_and hn2 (masks_uniform hM hn hc) (joins_uniform hK hn hc)
  have all := onLines_and hn2 h₁ (onLines_and hn2 h₂ h₃)
  have h : Uniformly n Cl (OnLines (n := n) fun _ _ _ _ _ l => CoverResult l) := by
    refine Uniformly.mono hn2 all ?_
    intro _ _ X _ hX H G G' _ _ l hl
    obtain ⟨⟨hv, hs⟩, ⟨⟨hj, _⟩, hS⟩, hM, hK⟩ := H G G' l hl
    obtain ⟨_, hSt, hSp⟩ := hS hj
    obtain ⟨hMt, hMp⟩ := hM hj
    exact coverOutput hX.strength hv hs hSt hSp hMt hMp hK.1 hK.2
  exact Uniformly.mono hn2 h (fun _ _ _ _ _ H => coverAt H)

end SigmaModel.DiskHolomorphic
