module

public import SigmaModel.Proofs.Exp.WeightLaw.UniformStepMean
public import SigmaModel.Proofs.Exp.WeightLaw.UniformStepPhysical
public import SigmaModel.Proofs.Exp.WeightLaw.ReadGeometry

/-! # Mean jets uniformly in all data of the same regional geometry (L7073–L7085). -/

public section

namespace SigmaModel.WeightLaw

open LiftFlatScore
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- Uniform mean jet and difference budgets from the common finite geometry. -/
theorem law_mean_uniform (X₀ : StepOn ℝ n G G') (B : Finset G') (m : Finset (Mark G G'))
    (r : ℕ) (x : P) (K J : ℝ) (hK : 0 ≤ K) (hJ : 0 ≤ J) :
    ∃ L : ℝ, 0 < L ∧ ∀ (𝕜 : Type) [RCLike 𝕜] (X : StepOn 𝕜 n G G'),
      X.g = X₀.g → X.T = X₀.T → X.T' = X₀.T' → X.M = X₀.M →
      X.u = X₀.u → X.Kc = X₀.Kc →
      ∀ (O' : StepOps Lattice Lattice) (S' : StepGeometry) (a' : PolyCoef)
      (V : P → Config G' n) (η : Config (X.fixed B m) n) (e : ℝ),
      let Y : StepOn 𝕜 n G G' := ⟨{X.toStepData with O := O', S := S', poly := a'},
        X.T,X.T',X.F,X.K⟩
      0 ≤ e → e ≤ 1 → (∃ A, X.g.IsRegular A) → X.T.IsCoarse X.g X.T' →
      X.S.c₀ = Y.S.c₀ → ‖√X.S.c₀‖ ≤ K →
      (∀ a b : X.edges B, ‖X.ker.root a b‖ ≤ K ∧ ‖X.ker.root a b-Y.ker.root a b‖ ≤ e) →
      (∀ a b : X.T'.bondsIn B, ‖X.ker.root' a b‖ ≤ K ∧
        ‖X.ker.root' a b-Y.ker.root' a b‖ ≤ e) →
      (∀ (ρ : (Fin 2 × X.edges B) ⊕ B) (s : Fin 2 × X.T'.bondsIn B),
        let a := Sum.map (Prod.map id Subtype.val) Subtype.val ρ
        let b : RowOf G' := (s.1,s.2)
        ‖X.ker.isoM a b‖ ≤ K ∧ ‖Y.ker.isoM a b‖ ≤ K ∧ ‖X.ker.isoM a b-Y.ker.isoM a b‖ ≤ e) →
      (∀ h i, ‖X.rowK h i‖ ≤ K ∧ ‖Y.rowK h i‖ ≤ K ∧ ‖X.rowK h i-Y.rowK h i‖ ≤ e) →
      (∀ i j : X.free B m, ‖X.matC B m i j‖ ≤ K ∧
        ‖Y.matC B m i j‖ ≤ K ∧ ‖X.matC B m i j-Y.matC B m i j‖ ≤ e) →
      (∀ o, JetAt r (fun z => (V z o : Amb n)) x J) →
      ∀ i : X.free B m,
        let f := fun z => X.mu ⟨B,m,V z,X.withFixed B m (V z) η⟩ i
        let f' := fun z => Y.mu ⟨B,m,V z,Y.withFixed B m (V z) η⟩ i
        JetAt r f x L ∧ JetAt r f' x L ∧ JetAt r (fun z => f z-f' z) x (L*e) := by
  classical
  obtain ⟨D,hD,hphys⟩ := uniform_step_physical_jets X₀ B (r := r) (x := x) K J hK hJ
  let K' := max K D
  let D' := max 1 D
  have hK' : 0 ≤ K' := hK.trans (le_max_left _ _)
  have hD' : 1 ≤ D' := le_max_left _ _
  obtain ⟨M,hM,hmean⟩ := uniform_step_mean_jets (P := P) X₀ B m r J K' hK'
  let L := M*(1+D')
  refine ⟨L,by dsimp [L]; positivity,?_⟩
  intro 𝕜 _ X hg hT hT' hM' hu hKc O' S' a' V η e Y he he' hgrid hco hbase hc hroot hroot'
    hM₁ hrow hcov hV i f f'
  obtain ⟨_,hedges,hfixed,hfree,hrows,_⟩ := sampling_sets_eq_of_scales X X₀ hg hT hT' hM' B m
  have hbond : X.T'.bondsIn B = X₀.T'.bondsIn B := by rw [hT']
  have hp := hphys 𝕜 X hedges hbond O' S' a' V e he hgrid hco hbase hc hroot hroot' hM₁ hV
  have hde : e ≤ D'*e := le_mul_of_one_le_left he hD'
  have hphys' (h : X.rows B m) :
      JetAt r (fun z => X.phys B (X.parent (V z)) (V z) h) x K' ∧
      JetAt r (fun z => X.phys B (X.parent (V z)) (V z) h -
        Y.phys B (Y.parent (V z)) (V z) h) x (D'*e) := by
    obtain ⟨ρ,hρ⟩ := selected_row_read X B m h
    have hh := hp ρ
    dsimp only at hh
    rw [hρ] at hh
    exact ⟨hh.1.mono (le_max_right _ _),hh.2.mono
      (mul_le_mul_of_nonneg_right (le_max_right _ _) he)⟩
  obtain ⟨hf,hd⟩ := hmean 𝕜 X hfree hrows hfixed hu hKc O' S' a' x V η (D'*e)
    (by positivity) hV hphys'
    (fun h i => ⟨(hrow h i).1.trans (le_max_left _ _),
      (hrow h i).2.1.trans (le_max_left _ _),(hrow h i).2.2.trans hde⟩)
    (fun h i => ⟨(hrow h i).1.trans (le_max_left _ _),
      (hrow h i).2.1.trans (le_max_left _ _),(hrow h i).2.2.trans hde⟩)
    (fun i j => ⟨(hcov i j).1.trans (le_max_left _ _),
      (hcov i j).2.1.trans (le_max_left _ _),(hcov i j).2.2.trans hde⟩) i
  change JetAt r f x M at hf
  change JetAt r (fun z => f z-f' z) x (M*(D'*e)) at hd
  have hL : M ≤ L := by dsimp [L]; nlinarith [mul_nonneg hM.le (zero_le_one.trans hD')]
  have hB : M+M*(D'*e) ≤ L := by
    dsimp [L]
    nlinarith [mul_le_mul_of_nonneg_left he' (show 0 ≤ M*D' by positivity)]
  refine ⟨hf.mono hL,?_,hd.mono ?_⟩
  · apply ((hf.sub hd).mono hB).congr
    exact Filter.Eventually.of_forall fun z => by abel
  · dsimp [L]
    nlinarith [mul_nonneg hM.le he]

end SigmaModel.WeightLaw
