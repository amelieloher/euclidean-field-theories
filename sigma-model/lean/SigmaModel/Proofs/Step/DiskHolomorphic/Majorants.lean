module

public import SigmaModel.Proofs.Step.DiskHolomorphic.Line

/-! Specialization of the disk majorants to the same line, L7005–L7030. -/

public section

namespace SigmaModel.DiskHolomorphic

open Classical

variable {n : ℕ} {X₀ : StepData} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

abbrev PlaneJets (l : Line n X₀ G G') :=
  DiskSmoothJets Periods.plane X₀.u' l.r l.U (fun z => (X₀.onPlane (l.D z)).smoothOut)

structure ExtractionSums (l : Line n X₀ G G') : Prop where
  value : ∀ a ∈ l.U, ∃ ε : ℝ, 0 < ε ∧ Metric.ball a ε ⊆ l.U ∧
    DiskMajorized (Metric.ball a ε) (fun (p : Finset Lattice × Finset (EdgeOf Lattice)) z =>
      (l.R z).testValue ((l.R z).raw 0 p.1 p.2))
  slope : ∀ a ∈ l.U, ∃ ε : ℝ, 0 < ε ∧ Metric.ball a ε ⊆ l.U ∧
    DiskMajorized (Metric.ball a ε) (fun (p : Finset Lattice × Finset (EdgeOf Lattice)) z =>
      (l.R z).testSlope 0 0 ((l.R z).raw 0 p.1 p.2))

@[expose] def CounterSums (l : Line n X₀ G G') {H : Type} [AddCommGroup H] (T : Periods H) : Prop :=
  ∀ a ∈ l.U, ∃ ε : ℝ, 0 < ε ∧ Metric.ball a ε ⊆ l.U ∧
    ∀ (Y : H) (P : Finset H) (E : Finset (EdgeOf H)) (V : Config H n),
      DiskMajorized (Metric.ball a ε)
        (fun (p : {p : Finset Lattice × Finset (EdgeOf Lattice) //
          p.1.image T.proj = P ∧ p.2.image T.projEdge = E}) z =>
          (l.R z).counter (T.lift Y) p.1.1 p.1.2 (fun x => V (T.proj x)))

theorem sums_uniform (hS : RestoredDiskSums.Stmt) {Cl : StepClass}
    (hn : 3 ≤ n) (hc : Cl.IsValid) :
    Uniformly n Cl (OnLines (n := n) fun _ _ _ _ _ l => PlaneJets l →
      ExtractionSums l ∧ CounterSums l l.T' ∧ CounterSums l Periods.plane) := by
  refine Uniformly.mono (by omega) (hS n Cl hn hc) ?_
  intro _ K X _ _ h G G' _ _ l hl hj
  have ht := h G G' l.D l.X l.r l.δ l.κ l.w l.U l.isOpen hl (fun _ => rfl)
    hj l.e l.v l.frame
  have hp := h Lattice Lattice l.D (fun z => X.onPlane (l.D z)) l.r l.δ l.κ l.w l.U
    l.isOpen (fun z hz => l.planeOver hl hz) (fun _ => rfl) hj l.e l.v l.frame
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨ε, he, hu, hv, _, _⟩ := ht a ha l.guard
    exact ⟨ε, he, hu, hv 0⟩
  · intro a ha
    obtain ⟨ε, he, hu, _, hs, _⟩ := ht a ha l.guard
    exact ⟨ε, he, hu, hs 0 0⟩
  · intro a ha
    obtain ⟨ε, he, hu, _, _, hm⟩ := ht a ha l.guard
    exact ⟨ε, he, hu, hm⟩
  · intro a ha
    obtain ⟨ε, he, hu, _, _, hm⟩ := hp a ha l.guard
    exact ⟨ε, he, hu, hm⟩

@[expose] def MaskSums (l : Line n X₀ G G') {H : Type} [AddCommGroup H] (T : Periods H) : Prop :=
  ∀ a ∈ l.U, ∀ (Y : H) (P : Finset H) (V : Config H n),
    ∃ ε : ℝ, 0 < ε ∧ Metric.ball a ε ⊆ l.U ∧
      DiskMajorized (Metric.ball a ε)
        (fun (Q : {Q : Finset Lattice // Q.image T.proj = P}) z =>
          (l.R z).restChange (T.lift Y) Q.1 (fun x => V (T.proj x))) ∧
      (∀ Q : {Q : Finset Lattice // Q.image T.proj = P},
        DifferentiableOn ℂ (fun z => (l.R z).restChange (T.lift Y) Q.1
          (fun x => V (T.proj x))) l.U)

theorem masks_uniform (hM : RestoredMaskChangeDiskSums.Stmt) {Cl : StepClass}
    (hn : 3 ≤ n) (hc : Cl.IsValid) :
    Uniformly n Cl (OnLines (n := n) fun _ _ _ _ _ l => PlaneJets l →
      MaskSums l l.T' ∧ MaskSums l Periods.plane) := by
  refine Uniformly.mono (by omega) (hM n Cl hn hc) ?_
  intro _ K X _ _ h G G' _ _ l hl hj
  have ht := h G G' l.D l.X l.r l.δ l.κ l.w l.U l.isOpen hl (fun _ => rfl)
    hj l.e l.v l.frame
  have hp := h Lattice Lattice l.D (fun z => X.onPlane (l.D z)) l.r l.δ l.κ l.w l.U
    l.isOpen (fun z hz => l.planeOver hl hz) (fun _ => rfl) hj l.e l.v l.frame
  constructor
  · intro a ha Y P V
    obtain ⟨ε, he, hu, hm, hh, _⟩ := ht a ha l.guard Y P V
    exact ⟨ε, he, hu, hm, hh⟩
  · intro a ha Y P V
    obtain ⟨ε, he, hu, hm, hh, _⟩ := hp a ha l.guard Y P V
    exact ⟨ε, he, hu, hm, hh⟩

@[expose] def JoinSums (l : Line n X₀ G G') {H : Type} [AddCommGroup H] (T : Periods H)
    (F : ℂ → TermFamily ℂ n H) (W : ℂ → WeightFamily ℂ n H) : Prop :=
  ∀ a ∈ l.U, ∀ P J V, ∃ ε : ℝ, 0 < ε ∧ Metric.ball a ε ⊆ l.U ∧
    DiskMajorized (Metric.ball a ε) (fun E z =>
      joinCoverSummand (W z) (fun P : Restoration.ChangeKey T => P.1)
        (fun P => (l.R z).changeOn T (F z) P.1) P J E V)

theorem joins_uniform (hK : RestoredJoinMajorants.Stmt) {Cl : StepClass}
    (hn : 3 ≤ n) (hc : Cl.IsValid) :
    Uniformly n Cl (OnLines (n := n) fun X _ _ _ _ l =>
      JoinSums l l.T' (fun z => (l.X z).smoothOut) (fun z => (l.X z).coverOut) ∧
      JoinSums l Periods.plane (fun z => (X.onPlane (l.D z)).smoothOut)
        (fun z => (X.onPlane (l.D z)).coverOut)) := by
  refine Uniformly.mono (by omega) (hK n Cl hn hc) ?_
  intro _ K X _ _ h G G' _ _ l hl
  have hh := h G G' l.T' l.D l.X l.r l.δ l.κ l.w l.U l.isOpen (fun _ => rfl)
    hl l.e l.v l.frame
  constructor
  · intro a ha P J V
    obtain ⟨ε, he, hu, hm, _⟩ := hh a ha (fun z hz => (l.guard z hz).2)
    exact ⟨ε, he, hu, hm P J V⟩
  · intro a ha P J V
    obtain ⟨ε, he, hu, _, hm⟩ := hh a ha (fun z hz => (l.guard z hz).2)
    exact ⟨ε, he, hu, hm P J V⟩

private theorem counterJets_local {l : Line n X₀ G G'} {H : Type} [AddCommGroup H]
    (T : Periods H) (Y : H) (P : Finset H) (E : Finset (EdgeOf H)) (V : Config H n)
    (j : ℕ) (A : Fin j → H → Skew n)
    (h : ∀ a ∈ l.U,
      let J := fun (p : {p : Finset Lattice × Finset (EdgeOf Lattice) //
        p.1.image T.proj = P ∧ p.2.image T.projEdge = E}) z =>
        iteratedFDeriv ℝ j (fun t => (l.R z).counter (T.lift Y) p.1.1 p.1.2
          (fun x => rotateSpins A t V (T.proj x))) 0 (fun i => Pi.single i 1)
      (∃ ε : ℝ, 0 < ε ∧ Metric.ball a ε ⊆ l.U ∧ DiskMajorized (Metric.ball a ε) J) ∧
      (∀ p, DifferentiableOn ℂ (J p) l.U) ∧
      ∀ z ∈ l.U, iteratedFDeriv ℝ j
        (fun t => T.foldTerms (l.R z).counter Y P E (rotateSpins A t V))
        0 (fun i => Pi.single i 1) = ∑' p, J p z) :
    DifferentiableOn ℂ (fun z => iteratedFDeriv ℝ j
      (fun t => T.foldTerms (l.R z).counter Y P E (rotateSpins A t V))
      0 (fun i => Pi.single i 1)) l.U := by
  intro a ha
  obtain ⟨⟨ε, he, hu, N, hN, hm⟩, hd, heq⟩ := h a ha
  have hs := Complex.differentiableOn_tsum_of_summable_norm hN
    (fun i => (hd i).mono hu) Metric.isOpen_ball hm
  have hf := hs.congr (fun z hz => heq z (hu hz))
  exact (hf.differentiableAt (Metric.ball_mem_nhds a he)).differentiableWithinAt

theorem counterJets_uniform (hC : RestoredCounterJets.Stmt) {Cl : StepClass}
    (hn : 3 ≤ n) (hc : Cl.IsValid) :
    Uniformly n Cl (OnLines (n := n) fun X _ _ _ _ l => PlaneJets l →
      DiskSmoothJets l.T' X.u' l.r l.U (fun z => l.T'.foldTerms (l.R z).counter) ∧
      DiskSmoothJets Periods.plane X.u' l.r l.U
        (fun z => Periods.plane.foldTerms (l.R z).counter)) := by
  refine Uniformly.mono (by omega) (hC n Cl hn hc) ?_
  intro _ K X _ _ h G G' _ _ l hl hj
  have ht := h G G' l.D l.X l.r l.δ l.κ l.w l.U l.isOpen hl (fun _ => rfl)
    hj l.e l.v l.frame
  have hp := h Lattice Lattice l.D (fun z => X.onPlane (l.D z)) l.r l.δ l.κ l.w l.U
    l.isOpen (fun z hz => l.planeOver hl hz) (fun _ => rfl) hj l.e l.v l.frame
  constructor
  · intro Y P E V hV j hj A
    exact counterJets_local l.T' Y P E V j A
      (fun a ha => ht a ha l.guard Y P E V hV j hj A)
  · intro Y P E V hV j hj A
    exact counterJets_local Periods.plane Y P E V j A
      (fun a ha => hp a ha l.guard Y P E V hV j hj A)

end SigmaModel.DiskHolomorphic

