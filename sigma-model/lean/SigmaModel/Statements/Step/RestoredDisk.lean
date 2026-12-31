module

public import SigmaModel.Defs.Step.DiskSplit
public import SigmaModel.Statements.Step.Restore
public import SigmaModel.Statements.Exp.Bulk

/-! Normalized complex restoration (l.count.contract, L6974–L7038). -/

@[expose] public section


open MeasureTheory

namespace SigmaModel


open Classical in
/-- Local absolute convergence of the bulk extraction and the counterterm fold on a disk.
Uses the raw holomorphic jets of Exp and the affine test and kernel bounds. -/
def RestoredDiskSums.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    Uniformly n Cl fun _ K X₀ =>
      ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (D : ℂ → BulkPart ℂ n)
        (X : ℂ → StepOn ℂ n G G') (r : ℕ) (δ κ w : ℝ) (U : Set ℂ),
        IsOpen U →
        (∀ z ∈ U, (X z).IsOver X₀ (D z) r K δ κ w true) →
        (∀ z, (X z).T' = (X 0).T') →
        DiskSmoothJets Periods.plane X₀.u' r U (fun z => (X₀.onPlane (D z)).smoothOut) →
        ∀ (e v : Amb n) (h : IsFrame e v) (a : ℂ), a ∈ U →
          (∀ z ∈ U, (X₀.restoration (D z) h).RawTestsSummable ∧
            ‖(X₀.restoration (D z) h).strength - (X₀.b : ℂ)‖ ≤ X₀.b / 4) →
          ∃ ε : ℝ, 0 < ε ∧ Metric.ball a ε ⊆ U ∧
          let R := fun z => X₀.restoration (D z) h
          let T := (X 0).T'
          (∀ Y, DiskMajorized (Metric.ball a ε)
            (fun (p : Finset Lattice × Finset (EdgeOf Lattice)) z =>
              (R z).testValue ((R z).raw Y p.1 p.2))) ∧
          (∀ Y μ, DiskMajorized (Metric.ball a ε)
            (fun (p : Finset Lattice × Finset (EdgeOf Lattice)) z =>
              (R z).testSlope μ Y ((R z).raw Y p.1 p.2))) ∧
          ∀ (Y : G') (P : Finset G') (E : Finset (EdgeOf G')) (V : Config G' n),
            DiskMajorized (Metric.ball a ε)
              (fun (p : {p : Finset Lattice × Finset (EdgeOf Lattice) //
                p.1.image T.proj = P ∧ p.2.image T.projEdge = E}) z =>
                (R z).counter (T.lift Y) p.1.1 p.1.2 (fun x => V (T.proj x)))

open Classical in
/-- Local uniform majorants of the folded counterterm jets on a tested graph (L7012–L7033).
The strength is guarded before evaluation of the polynomial prefactors. -/
def RestoredCounterJets.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    Uniformly n Cl fun _ K X₀ =>
      ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (D : ℂ → BulkPart ℂ n)
        (X : ℂ → StepOn ℂ n G G') (r : ℕ) (δ κ w : ℝ) (U : Set ℂ),
        IsOpen U → (∀ z ∈ U, (X z).IsOver X₀ (D z) r K δ κ w true) →
        (∀ z, (X z).T' = (X 0).T') →
        DiskSmoothJets Periods.plane X₀.u' r U (fun z => (X₀.onPlane (D z)).smoothOut) →
        ∀ (e v : Amb n) (h : IsFrame e v) (a : ℂ), a ∈ U →
          let R := fun z => X₀.restoration (D z) h
          (∀ z ∈ U, (R z).RawTestsSummable ∧ ‖(R z).strength - (X₀.b : ℂ)‖ ≤ X₀.b / 4) →
          let T := (X a).T'
          ∀ Y P E (V : Config G' n), (∀ e ∈ E, ‖T.diff V e‖ < 4 * X₀.u') →
            ∀ j ≤ r, ∀ A : Fin j → G' → Skew n,
              let J := fun (p : {p : Finset Lattice × Finset (EdgeOf Lattice) //
                    p.1.image T.proj = P ∧ p.2.image T.projEdge = E}) z =>
                    iteratedFDeriv ℝ j
                      (fun t => (R z).counter (T.lift Y) p.1.1 p.1.2
                        (fun x => rotateSpins A t V (T.proj x))) 0 (fun i => Pi.single i 1)
              (∃ ε : ℝ, 0 < ε ∧ Metric.ball a ε ⊆ U ∧ DiskMajorized (Metric.ball a ε) J) ∧
              (∀ p, DifferentiableOn ℂ (J p) U) ∧
              ∀ z ∈ U, iteratedFDeriv ℝ j
                (fun t => T.foldTerms (R z).counter Y P E (rotateSpins A t V))
                  0 (fun i => Pi.single i 1) = ∑' p, J p z

open Classical in
/-- The absolute and holomorphic mask-change fiber before the final cover joins
(L2075–L2080, L2130–L2137, L7023–L7033). -/
def RestoredMaskChangeDiskSums.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    Uniformly n Cl fun _ K X₀ =>
      ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G']
        (D : ℂ → BulkPart ℂ n) (X : ℂ → StepOn ℂ n G G')
        (r : ℕ) (δ κ w : ℝ) (U : Set ℂ),
        IsOpen U → (∀ z ∈ U, (X z).IsOver X₀ (D z) r K δ κ w true) →
        (∀ z, (X z).T' = (X 0).T') →
        DiskSmoothJets Periods.plane X₀.u' r U (fun z => (X₀.onPlane (D z)).smoothOut) →
        ∀ (e v : Amb n) (h : IsFrame e v) (a : ℂ), a ∈ U →
          let R := fun z => X₀.restoration (D z) h
          (∀ z ∈ U, (R z).RawTestsSummable ∧ ‖(R z).strength - (X₀.b : ℂ)‖ ≤ X₀.b / 4) →
          let T := (X 0).T'
          ∀ (Y : G') (P : Finset G') (V : Config G' n),
            ∃ ε : ℝ, 0 < ε ∧ Metric.ball a ε ⊆ U ∧
              DiskMajorized (Metric.ball a ε)
                (fun (Q : {Q : Finset Lattice // Q.image T.proj = P}) z =>
                  (R z).restChange (T.lift Y) Q.1 (fun x => V (T.proj x))) ∧
              (∀ Q : {Q : Finset Lattice // Q.image T.proj = P},
                DifferentiableOn ℂ (fun z => (R z).restChange (T.lift Y) Q.1
                  (fun x => V (T.proj x))) U) ∧
              Summable (fun Q : {Q : Finset Lattice // Q.image T.proj = P} =>
                ‖(R a).energyChange (T.lift Y) Q.1 (fun x => V (T.proj x))‖)

open Classical in
/-- All coefficients of a bulk and torus input are real. -/
def RestoredRealData {G : Type} [AddCommGroup G] {n : ℕ} (D : BulkPart ℂ n)
    (F : TermFamily ℂ n G) (K : WeightFamily ℂ n G) : Prop :=
  D.vol.im = 0 ∧ (∀ o P E V, (D.smooth o P E V).im = 0) ∧
    (∀ P E V, (D.cover P E V).im = 0) ∧ (∀ o P E V, (F o P E V).im = 0) ∧
    (∀ P E V, (K P E V).im = 0)

/-- One literal restoration on an open disk containing the closed Cauchy disk.
Both restrictions of the torus totals share the bulk scalar and the strength. The bounds
are uniform on the disk. At order eight this also supplies the real restriction. -/
def RestoredDisk.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass) (s : ℝ), 3 ≤ n → Cl.IsValid → 0 ≤ s → ∃ Cs : ℝ, 0 < Cs ∧
    Uniformly n Cl fun m K X₀ =>
      ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (T : Periods G) (T' : Periods G')
        (D₀ D₁ : BulkPart ℂ n) (F₀ F₁ : TermFamily ℂ n G) (K₀ K₁ : WeightFamily ℂ n G)
        (r : ℕ) (δ κ w δ' κ' : ℝ) (a : ℂ) (radius radius' : ℝ),
        0 < radius → radius < radius' →
        let U := Metric.ball a radius'
        let D := fun z : ℂ =>
          (⟨D₀.vol + z * D₁.vol, D₀.smooth + z • D₁.smooth, D₀.cover + z • D₁.cover⟩ :
            BulkPart ℂ n)
        let X := fun z : ℂ => X₀.onTorus T T' (F₀ + z • F₁) (K₀ + z • K₁)
        (∀ z ∈ U, (X z).IsOver X₀ (D z) r K δ κ w true) →
        Cs / (X₀.g.side : ℝ) ^ 2 * δ + K * X₀.eps ^ 6 * X₀.big ^ m ≤ δ' →
        K * X₀.eps ^ (1 / 4 : ℝ) * Real.exp (-√X₀.p) ≤ κ' →
        ∀ (e v : Amb n) (h : IsFrame e v),
          let R := fun z => X₀.restoration (D z) h
          let Y := fun z => X₀.nextBulk (D z) h
          let F := fun z => (R z).smoothOn T' (X z).smoothOut
          let W := fun z => (R z).coverOn T' (X z).smoothOut (X z).coverOut
          DifferentiableOn ℂ (fun z => (R z).strength) U ∧
          DifferentiableOn ℂ (fun z => (Y z).vol) U ∧
          DiskSmoothJets Periods.plane X₀.u' r U (fun z => (Y z).smooth) ∧
          (∀ P E V, DifferentiableOn ℂ (fun z => (Y z).cover P E V) U) ∧
          (∀ small : Bool,
            DiskSmoothJets T' X₀.u' r U (fun z => splitRestoredTerms T' w small (F z)) ∧
            ∀ P E V, DifferentiableOn ℂ (fun z => splitRestoredCover T' w small (W z) P E V) U) ∧
          (∀ z ∈ U, ‖(R z).strength - (X₀.b : ℂ)‖ ≤ X₀.b / 4 ∧
            (Y z).IsRegular X₀.sym r X₀.M' X₀.u' s δ' κ' ∧
            (Y z).Agrees T' w (F z) (W z) ∧
            (∀ small : Bool,
              (splitRestoredTerms T' w small (F z)).IsRegular T' r X₀.M' X₀.u' s δ' ∧
              (splitRestoredCover T' w small (W z)).IsRegular T' X₀.M' X₀.u' s κ') ∧
            (RestoredRealData (D z) (X z).F (X z).K → (R z).strength.im = 0 ∧
              ∀ small : Bool, RestoredRealData (Y z) (splitRestoredTerms T' w small (F z))
                (splitRestoredCover T' w small (W z))) ∧
            ∀ [Fintype G] [Fintype G'],
              let input := T.densityForm X₀.S X₀.lvl X₀.sym X₀.b X₀.u X₀.poly
                (D z).vol (X z).F (X z).K
              Integrable input (productUnif G n) ∧ ∀ V,
              X₀.g.observe T T' X₀.b
                (T.densityForm X₀.S X₀.lvl X₀.sym X₀.b X₀.u X₀.poly (D z).vol
                  (X z).F (X z).K) V =
              T'.strengthForm X₀.S (X₀.lvl + 1) X₀.sym (R z).strength X₀.u' (R z).poly
                (Y z).vol (F z) (W z) V)

end SigmaModel

