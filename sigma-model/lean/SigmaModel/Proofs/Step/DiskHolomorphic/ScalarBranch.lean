module

public import SigmaModel.Proofs.Step.DiskHolomorphic.Majorants
public import SigmaModel.Proofs.Step.DiskHolomorphic.Scalars

/-! Scalar branch of RestoredDiskHolomorphic (L7005–L7019, L7030). -/

public section

namespace SigmaModel.DiskHolomorphic

variable {n : ℕ} {X₀ : StepData} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

structure RawRegular (l : Line n X₀ G G') : Prop where
  plane : ∀ z ∈ l.U, (X₀.onPlane (l.D z)).smoothOut.IsRegular Periods.plane l.r X₀.M'
    X₀.u' 0 (X₀.eps ^ (1 / 4 : ℝ))
  torus : ∀ z ∈ l.U, (l.X z).smoothOut.IsRegular l.T' l.r X₀.M'
    X₀.u' 0 (X₀.eps ^ (1 / 4 : ℝ))

theorem rawRegular_uniform (hLog : ExpLogDisk.Stmt) {Cl : StepClass}
    (hn : 3 ≤ n) (hc : Cl.IsValid) :
    Uniformly n Cl (OnLines (n := n) fun _ _ _ _ _ l => RawRegular l) :=
  Uniformly.mono (by omega) (regular_uniform hLog hn hc) fun _ _ _ _ _ h G G' _ _ l hl =>
    ⟨fun z hz => (h G G' l hl z hz).1, fun z hz => (h G G' l hl z hz).2⟩

structure ScalarHolo (l : Line n X₀ G G') : Prop where
  testSlope : ∀ Y P E μ, DifferentiableOn ℂ (fun z =>
    (l.R z).testSlope μ Y ((l.R z).raw Y P E)) l.U
  shift : DifferentiableOn ℂ (fun z => (l.R z).shift) l.U
  scalar : DifferentiableOn ℂ (fun z => (l.R z).scalar) l.U

theorem scalarLine {l : Line n X₀ G G'} {K : ℝ} (hl : l.Admitted K)
    (hu : 0 < X₀.u') (hV : RawValues l) (hJ : PlaneJets l)
    (hR : RawRegular l) (hS : ExtractionSums l) : ScalarHolo l := by
  have hSlope : ∀ Y P E μ, DifferentiableOn ℂ
      (fun z => (l.R z).testSlope μ Y ((l.R z).raw Y P E)) l.U := by
    intro Y P E μ
    by_cases hU : l.U.Nonempty
    · obtain ⟨a, ha⟩ := hU
      exact testSlope_holo (X₀ := X₀) (D := l.D) l.frame hu (l.order_two hl ha) hJ
        (fun z hz => (hR.plane z hz).smooth) Y P E μ
    · intro z hz
      exact False.elim (hU ⟨z, hz⟩)
  exact ⟨hSlope, shift_holo (X₀ := X₀) (D := l.D) l.frame hSlope hS.slope,
    scalar_holo (X₀ := X₀) (D := l.D) l.frame hV.plane hS.value⟩

theorem scalar_uniform (hLog : ExpLogDisk.Stmt) (hO : HolomorphicOutput.Stmt)
    (hJ : HolomorphicJetOutput.Stmt) (hS : RestoredDiskSums.Stmt)
    {Cl : StepClass} (hn : 3 ≤ n) (hc : Cl.IsValid) :
    Uniformly n Cl (OnLines (n := n) fun _ _ _ _ _ l => ScalarHolo l) := by
  have hn2 : 2 ≤ n := by omega
  have h₁ := onLines_and hn2 (values_uniform hO hn hc) (jets_uniform hJ hn hc)
  have h₂ := onLines_and hn2 (rawRegular_uniform hLog hn hc) (sums_uniform hS hn hc)
  have hh := onLines_and hn2 h₁ h₂
  have hpos := positive_uniform (Cl := Cl) hn2
  have all := Uniformly.and hn2 hpos hh (fun _ _ _ _ _ _ _ _ _ h => h) (onLines_mono _)
  refine Uniformly.mono hn2 all ?_
  intro _ _ _ _ _ h G G' _ _ l hl
  obtain ⟨⟨hv, hj, _⟩, hr, hs⟩ := h.2 G G' l hl
  exact scalarLine hl h.1 hv hj hr (hs hj).1

theorem scalar_output {l : Line n X₀ G G'} (h : ScalarHolo l) :
    DifferentiableOn ℂ (fun z => (l.R z).strength) l.U ∧
    DifferentiableOn ℂ (fun z => (X₀.nextBulk (l.D z) l.frame).vol) l.U := by
  constructor
  · change DifferentiableOn ℂ (fun z => (X₀.b : ℂ) + (l.R z).shift) l.U
    exact (differentiableOn_const (X₀.b : ℂ)).add h.shift
  · change DifferentiableOn ℂ (fun z => X₀.volOut n (l.D₀.vol + z * l.D₁.vol) -
      (l.R z).scalar) l.U
    apply DifferentiableOn.sub _ h.scalar
    unfold StepData.volOut
    exact (DifferentiableOn.mul (differentiableOn_const _)
      (DifferentiableOn.add (differentiableOn_const _)
        (DifferentiableOn.mul differentiableOn_id (differentiableOn_const _)))).add
      (differentiableOn_const _)

private theorem scalarAt {m : ℕ} {K : ℝ}
    (H : OnLines (n := n) (fun _ _ _ _ _ l => ScalarHolo l) m K X₀) :
    DiskHolomorphicAt n K X₀ 0 := by
  unfold DiskHolomorphicAt
  intro G G' _ _ T T' D₀ D₁ F₀ F₁ K₀ K₁ r δ κ w U hU
  dsimp only
  intro hO e v hf hg
  let l : Line n X₀ G G' := ⟨T, T', D₀, D₁, F₀, F₁, K₀, K₁, r, δ, κ, w, U,
    hU, e, v, hf, hg⟩
  have hOl : l.Admitted K := by
    simpa only [Line.Admitted, Line.X, Line.D, l] using hO
  have h := scalar_output (H G G' l hOl)
  simpa only [Line.R, Line.D, l, eq_self, ite_true] using h

theorem disk_zero (hLog : ExpLogDisk.Stmt) : RestoredDiskHolomorphic.At 0 := by
  intro hO hJ hS _ _ _ n Cl hn hc
  exact Uniformly.mono (by omega) (scalar_uniform hLog hO hJ hS hn hc)
    (fun _ _ _ _ _ H => scalarAt H)

end SigmaModel.DiskHolomorphic


