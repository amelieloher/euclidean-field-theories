module

public import SigmaModel.Statements.Step.RestoredDiskAssembly
public import SigmaModel.Statements.Step.Assembly
public import SigmaModel.Proofs.Step.DiskHolomorphic.Series

/-! Common thresholds and the affine lines of RestoredDiskHolomorphic (L6974–L7030). -/

public section

namespace SigmaModel.DiskHolomorphic

open Classical

structure Line (n : ℕ) (X₀ : StepData) (G G' : Type) [AddCommGroup G] [AddCommGroup G'] where
  T : Periods G
  T' : Periods G'
  D₀ : BulkPart ℂ n
  D₁ : BulkPart ℂ n
  F₀ : TermFamily ℂ n G
  F₁ : TermFamily ℂ n G
  K₀ : WeightFamily ℂ n G
  K₁ : WeightFamily ℂ n G
  r : ℕ
  δ : ℝ
  κ : ℝ
  w : ℝ
  U : Set ℂ
  isOpen : IsOpen U
  e : Amb n
  v : Amb n
  frame : IsFrame e v
  guard : ∀ z ∈ U,
    let R := X₀.restoration
      (⟨D₀.vol + z * D₁.vol, D₀.smooth + z • D₁.smooth, D₀.cover + z • D₁.cover⟩ :
        BulkPart ℂ n) frame
    R.RawTestsSummable ∧ ‖R.strength - (X₀.b : ℂ)‖ ≤ X₀.b / 4

variable {U : Set ℂ} {n : ℕ} {X₀ : StepData} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

namespace Line

noncomputable abbrev D (l : Line n X₀ G G') (z : ℂ) : BulkPart ℂ n :=
  ⟨l.D₀.vol + z * l.D₁.vol, l.D₀.smooth + z • l.D₁.smooth, l.D₀.cover + z • l.D₁.cover⟩

noncomputable abbrev X (l : Line n X₀ G G') (z : ℂ) : StepOn ℂ n G G' :=
  X₀.onTorus l.T l.T' (l.F₀ + z • l.F₁) (l.K₀ + z • l.K₁)

noncomputable abbrev R (l : Line n X₀ G G') (z : ℂ) := X₀.restoration (l.D z) l.frame

@[expose] def Admitted (l : Line n X₀ G G') (K : ℝ) : Prop :=
  ∀ z ∈ l.U, (l.X z).IsOver X₀ (l.D z) l.r K l.δ l.κ l.w true

theorem Admitted.mono {l : Line n X₀ G G'} {K K' : ℝ}
    (hl : l.Admitted K') (hK : K ≤ K') : l.Admitted K :=
  fun z hz => (hl z hz).mono hK

theorem planeOver {l : Line n X₀ G G'} {K : ℝ} (hl : l.Admitted K) {z : ℂ} (hz : z ∈ l.U) :
    (X₀.onPlane (l.D z)).IsOver X₀ (l.D z) l.r K l.δ l.κ l.w true := by
  obtain ⟨_, hA, _, _, hs, _⟩ := hl z hz
  exact StepData.isOver_plane hA hs

theorem order_two {l : Line n X₀ G G'} {K : ℝ} (hl : l.Admitted K) {z : ℂ} (hz : z ∈ l.U) :
    2 ≤ l.r := by
  obtain ⟨_, hA, _, _, _, _⟩ := hl z hz
  rcases hA.order with h | h <;> omega

end Line

abbrev LineProperty (n : ℕ) := ∀ (X₀ : StepData) (G G' : Type)
  [AddCommGroup G] [AddCommGroup G'], Line n X₀ G G' → Prop

@[expose] def OnLines (Q : LineProperty n) (_ : ℕ) (K : ℝ) (X₀ : StepData) : Prop :=
  ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (l : Line n X₀ G G'),
    l.Admitted K → Q X₀ G G' l

theorem onLines_mono (Q : LineProperty n) : IsMonotoneBound (OnLines Q) := by
  intro _ _ K K' X₀ _ _ _ hK h G G' _ _ l hl
  exact h G G' l (hl.mono hK)

theorem onLines_and {Cl : StepClass} (hn : 2 ≤ n) {P Q : LineProperty n}
    (hp : Uniformly n Cl (OnLines P)) (hq : Uniformly n Cl (OnLines Q)) :
    Uniformly n Cl (OnLines (n := n) fun X G G' _ _ l => P X G G' l ∧ Q X G G' l) :=
  Uniformly.mono hn (Uniformly.and hn hp hq (onLines_mono P) (onLines_mono Q))
    fun _ _ _ _ _ h G G' _ _ l hl => ⟨h.1 G G' l hl, h.2 G G' l hl⟩

structure RawValues (l : Line n X₀ G G') : Prop where
  plane : ∀ Y P E V, DifferentiableOn ℂ
    (fun z => (X₀.onPlane (l.D z)).smoothOut Y P E V) l.U
  planeCover : ∀ P E V, DifferentiableOn ℂ
    (fun z => (X₀.onPlane (l.D z)).coverOut P E V) l.U
  torus : ∀ Y P E V, DifferentiableOn ℂ (fun z => (l.X z).smoothOut Y P E V) l.U
  torusCover : ∀ P E V, DifferentiableOn ℂ (fun z => (l.X z).coverOut P E V) l.U

theorem affine_term {G : Type} (F₀ F₁ : TermFamily ℂ n G)
    (Y : G) (P : Finset G) (E : Finset (EdgeOf G)) (V : Config G n) :
    DifferentiableOn ℂ (fun z : ℂ => (F₀ + z • F₁) Y P E V) U := by
  change DifferentiableOn ℂ (fun z => F₀ Y P E V + z * F₁ Y P E V) U
  exact DifferentiableOn.add (differentiableOn_const _)
    (DifferentiableOn.mul differentiableOn_id (differentiableOn_const _))

theorem affine_cover {G : Type} (K₀ K₁ : WeightFamily ℂ n G)
    (P : Finset G) (E : Finset (EdgeOf G)) (V : Config G n) :
    DifferentiableOn ℂ (fun z : ℂ => (K₀ + z • K₁) P E V) U := by
  change DifferentiableOn ℂ (fun z => K₀ P E V + z * K₁ P E V) U
  exact DifferentiableOn.add (differentiableOn_const _)
    (DifferentiableOn.mul differentiableOn_id (differentiableOn_const _))

theorem values_uniform (hO : HolomorphicOutput.Stmt) {Cl : StepClass}
    (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl (OnLines (n := n) fun _ _ _ _ _ l => RawValues l) := by
  refine Uniformly.mono (by omega) (hO n Cl hn hCl) ?_
  intro _ K X _ _ h G G' _ _ l hl
  have hp := h Lattice Lattice Periods.plane Periods.plane
    (fun z => l.D₀.smooth + z • l.D₁.smooth) (fun z => l.D₀.cover + z • l.D₁.cover)
    l.U l.r l.δ l.κ l.isOpen (fun z hz => (l.planeOver hl hz).regular)
    (affine_term l.D₀.smooth l.D₁.smooth) (affine_cover l.D₀.cover l.D₁.cover)
  have ht := h G G' l.T l.T' (fun z => l.F₀ + z • l.F₁) (fun z => l.K₀ + z • l.K₁)
    l.U l.r l.δ l.κ l.isOpen (fun z hz => (hl z hz).regular)
    (affine_term l.F₀ l.F₁) (affine_cover l.K₀ l.K₁)
  exact ⟨fun Y P E V => (hp Y P E V).1, fun P E V => (hp 0 P E V).2.2,
    fun Y P E V => (ht Y P E V).1, fun P E V => (ht 0 P E V).2.2⟩

theorem jets_uniform (hJ : HolomorphicJetOutput.Stmt) {Cl : StepClass}
    (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl (OnLines (n := n) fun X _ _ _ _ l =>
      DiskSmoothJets Periods.plane X.u' l.r l.U (fun z => (X.onPlane (l.D z)).smoothOut) ∧
      DiskSmoothJets l.T' X.u' l.r l.U (fun z => (l.X z).smoothOut)) := by
  refine Uniformly.mono (by omega) (hJ n Cl hn hCl) ?_
  intro _ K X _ _ h G G' _ _ l hl
  have hp := h Lattice Lattice Periods.plane Periods.plane
    (fun z => l.D₀.smooth + z • l.D₁.smooth) (fun z => l.D₀.cover + z • l.D₁.cover)
    l.U l.r l.δ l.κ l.isOpen (fun z hz => (l.planeOver hl hz).regular)
    (affine_term l.D₀.smooth l.D₁.smooth) (affine_cover l.D₀.cover l.D₁.cover)
  have ht := h G G' l.T l.T' (fun z => l.F₀ + z • l.F₁) (fun z => l.K₀ + z • l.K₁)
    l.U l.r l.δ l.κ l.isOpen (fun z hz => (hl z hz).regular)
    (affine_term l.F₀ l.F₁) (affine_cover l.K₀ l.K₁)
  exact ⟨fun Y P E V hV j hj A => (hp (fun _ => True) Y P E V hV j hj A).1,
    fun Y P E V hV j hj A => (ht (fun _ => True) Y P E V hV j hj A).1⟩

theorem regular_uniform (hLog : ExpLogDisk.Stmt) {Cl : StepClass}
    (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl (OnLines (n := n) fun X _ _ _ _ l =>
      ∀ z ∈ l.U,
        (X.onPlane (l.D z)).smoothOut.IsRegular Periods.plane l.r X.M' X.u' 0
          (X.eps ^ (1 / 4 : ℝ)) ∧
        (l.X z).smoothOut.IsRegular l.T' l.r X.M' X.u' 0 (X.eps ^ (1 / 4 : ℝ))) := by
  refine Uniformly.mono (by omega) (hLog n Cl 0 hn hCl le_rfl) ?_
  intro _ K X _ _ h G G' _ _ l hl z hz
  exact ⟨(h ℂ Lattice Lattice (X.onPlane (l.D z)) l.r l.δ l.κ rfl
    (l.planeOver hl hz).regular).1, (h ℂ G G' (l.X z) l.r l.δ l.κ rfl (hl z hz).regular).1⟩

theorem positive_uniform {Cl : StepClass} (hn : 2 ≤ n) :
    Uniformly n Cl (fun _ _ X => 0 < X.u') := by
  refine ⟨0, 1, 0, fun L hL σ a => ⟨1, le_rfl, fun W hW =>
    ⟨1, le_rfl, fun Kc hKc => ⟨1, le_rfl, fun P hP => ⟨2, ?_⟩⟩⟩⟩⟩
  intro H hH k hk X hX
  rw [hX.scaleU.2]
  exact stepU_pos hn hL (by linarith) P _

end SigmaModel.DiskHolomorphic


