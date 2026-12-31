module

public import SigmaModel.Proofs.Exp.WeightLaw.PhysicalRead
public import SigmaModel.Proofs.Exp.WeightLaw.AffineRead

/-! # Physical jets of the step at nearby folded kernels (L1323–L1324, L7073). -/

public section

namespace SigmaModel.WeightLaw

open LiftFlatScore

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

/-- The physical jet constant is uniform over identical finite regional indices. -/
theorem uniform_step_physical_jets (X₀ : StepOn ℝ n G G') (B : Finset G')
    {r : ℕ} {x : P} (K J : ℝ) (hK : 0 ≤ K) (hJ : 0 ≤ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ (𝕜 : Type) [RCLike 𝕜] (X : StepOn 𝕜 n G G'),
    X.edges B = X₀.edges B → X.T'.bondsIn B = X₀.T'.bondsIn B →
    ∀ (O' : StepOps Lattice Lattice) (S' : StepGeometry)
      (a' : PolyCoef) (V : P → Config G' n) (t : ℝ),
      let Y : StepOn 𝕜 n G G' := ⟨{X.toStepData with O := O', S := S', poly := a'},
        X.T,X.T',X.F,X.K⟩
      0 ≤ t →
      (∃ A, X.g.IsRegular A) → X.T.IsCoarse X.g X.T' →
      X.S.c₀ = Y.S.c₀ → ‖√X.S.c₀‖ ≤ K →
      (∀ e f : X.edges B, ‖X.ker.root e f‖ ≤ K ∧ ‖X.ker.root e f-Y.ker.root e f‖ ≤ t) →
      (∀ e f : X.T'.bondsIn B,
        ‖X.ker.root' e f‖ ≤ K ∧ ‖X.ker.root' e f-Y.ker.root' e f‖ ≤ t) →
      (∀ (ρ : (Fin 2 × X.edges B) ⊕ B) (j : Fin 2 × X.T'.bondsIn B),
        let a := Sum.map (Prod.map id Subtype.val) Subtype.val ρ
        let b : RowOf G' := (j.1,j.2)
        ‖X.ker.isoM a b‖ ≤ K ∧ ‖Y.ker.isoM a b‖ ≤ K ∧
          ‖X.ker.isoM a b-Y.ker.isoM a b‖ ≤ t) →
      (∀ y : G', JetAt r (fun z => (V z y : Amb n)) x J) →
      ∀ ρ : (Fin 2 × X.edges B) ⊕ B,
        let h := Sum.map (Prod.map id Subtype.val) Subtype.val ρ
        JetAt r (fun z => X.phys B (X.parent (V z)) (V z) h) x C ∧
        JetAt r (fun z => X.phys B (X.parent (V z)) (V z) h -
          Y.phys B (Y.parent (V z)) (V z) h) x (C*t) := by
  classical
  obtain ⟨C,hC,hlin⟩ := linearPhysical_jets (I := X₀.edges B) (J := X₀.T'.bondsIn B)
    (Q := B) (W := Amb n) (r := r) (x := x) K (J+J) hK (add_nonneg hJ hJ)
  refine ⟨C,hC,?_⟩
  intro 𝕜 _ X he₀ hj₀ O' S' a' V t Y ht hGrid hco hbase hc hroot hroot' hM hV ρ h
  rw [← he₀,← hj₀] at hlin
  obtain ⟨A,hg⟩ := hGrid
  let f : P → X.edges B → Amb n := fun z e => X.T.diff (X.parent (V z)) e
  let g : P → X.T'.bondsIn B → Amb n := fun z e => X.T'.diff (V z) e
  have hf (e : X.edges B) : JetAt r (fun z => f z e) x (J+J) :=
    (hV (X.T.blockOf X.g X.T' (X.T.tip e))).sub (hV (X.T.blockOf X.g X.T' e.1.1))
  have hg' (e : X.T'.bondsIn B) : JetAt r (fun z => g z e) x (J+J) :=
    (hV (X.T'.tip e)).sub (hV e.1.1)
  let M := fun (s : (Fin 2 × X.edges B) ⊕ B) (j : Fin 2 × X.T'.bondsIn B) =>
    X.ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val s) (j.1,j.2)
  let M' := fun (s : (Fin 2 × X.edges B) ⊕ B) (j : Fin 2 × X.T'.bondsIn B) =>
    Y.ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val s) (j.1,j.2)
  have hj := hlin (√X.S.c₀) (fun (e f : X.edges B) => X.ker.root e f)
    (fun (e f : X.edges B) => Y.ker.root e f)
    (fun (e f : X.T'.bondsIn B) => X.ker.root' e f)
    (fun (e f : X.T'.bondsIn B) => Y.ker.root' e f) M M' f g t ht hc
    hroot hroot' hM hf hg' ρ
  have he (z : P) : X.phys B (X.parent (V z)) (V z) h =
      linearPhysical (√X.S.c₀) (fun (e f : X.edges B) => X.ker.root e f)
        (fun (e f : X.T'.bondsIn B) => X.ker.root' e f) M (f z) (g z) ρ :=
    phys_parent_linear X hg hco B (V z) ρ
  have he' (z : P) : Y.phys B (Y.parent (V z)) (V z) h =
      linearPhysical (√X.S.c₀) (fun (e f : X.edges B) => Y.ker.root e f)
        (fun (e f : X.T'.bondsIn B) => Y.ker.root' e f) M' (f z) (g z) ρ := by
    rw [hbase]
    exact phys_parent_linear Y hg hco B (V z) ρ
  exact ⟨hj.1.congr (Filter.Eventually.of_forall fun z => he z),
    hj.2.congr (Filter.Eventually.of_forall fun z => congrArg₂ (· - ·) (he z) (he' z))⟩

end SigmaModel.WeightLaw

