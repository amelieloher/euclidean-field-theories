module

public import SigmaModel.Proofs.Exp.WeightLaw.AffineRead
public import SigmaModel.Proofs.Exp.WeightLaw.AffineMeanJets
public import SigmaModel.Proofs.Exp.WeightLaw.FixedJets

/-! # Sampling-mean jets uniformly over common finite geometry (L1324–L1328, L7073). -/

public section

namespace SigmaModel.WeightLaw

open LiftFlatScore

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

/-- The bounds depend on the finite geometry and chart scales. -/
theorem uniform_step_mean_jets (X₀ : StepOn ℝ n G G') (B : Finset G') (m : Finset (Mark G G'))
    (r : ℕ) (J K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (𝕜 : Type) [RCLike 𝕜] (X : StepOn 𝕜 n G G'),
    X.free B m = X₀.free B m → X.rows B m = X₀.rows B m → X.fixed B m = X₀.fixed B m →
    X.u = X₀.u → X.Kc = X₀.Kc → ∀ (O' : StepOps Lattice Lattice) (S' : StepGeometry)
      (a' : PolyCoef) (x : P) (V : P → Config G' n) (η : Config (X.fixed B m) n) (t : ℝ),
      let Y : StepOn 𝕜 n G G' := ⟨{X.toStepData with O := O', S := S', poly := a'},
        X.T,X.T',X.F,X.K⟩
      0 ≤ t →
      (∀ o : G', JetAt r (fun z => (V z o : Amb n)) x J) →
      (∀ h : X.rows B m, JetAt r (fun z => X.phys B (X.parent (V z)) (V z) h) x K ∧
        JetAt r (fun z => X.phys B (X.parent (V z)) (V z) h -
          Y.phys B (Y.parent (V z)) (V z) h) x t) →
      (∀ (h : X.rows B m) (i : X.free B m), ‖X.rowK h i‖ ≤ K ∧
        ‖Y.rowK h i‖ ≤ K ∧ ‖X.rowK h i-Y.rowK h i‖ ≤ t) →
      (∀ (h : X.rows B m) (i : X.fixed B m), ‖X.rowK h i‖ ≤ K ∧
        ‖Y.rowK h i‖ ≤ K ∧ ‖X.rowK h i-Y.rowK h i‖ ≤ t) →
      (∀ i j : X.free B m, ‖X.matC B m i j‖ ≤ K ∧
        ‖Y.matC B m i j‖ ≤ K ∧ ‖X.matC B m i j-Y.matC B m i j‖ ≤ t) →
      ∀ i : X.free B m,
        JetAt r (fun z => X.mu ⟨B,m,V z,X.withFixed B m (V z) η⟩ i) x C ∧
        JetAt r (fun z => X.mu ⟨B,m,V z,X.withFixed B m (V z) η⟩ i -
          Y.mu ⟨B,m,V z,Y.withFixed B m (V z) η⟩ i) x (C*t) := by
  classical
  obtain ⟨K',hK',hfixed⟩ := fixed_chart_jet r n X₀.u X₀.Kc J
  let H := max K K'
  have hH : 0 ≤ H := hK.trans (le_max_left _ _)
  obtain ⟨C,hC,hmean⟩ := affine_mean_jets (P := P) (I := X₀.free B m)
    (R := X₀.rows B m) (J := X₀.fixed B m) (n := n) r J H hH
  refine ⟨C,hC,?_⟩
  intro 𝕜 _ X hf hr' hx hu hKc O' S' a' x V η t Y ht hV hphys hD hL hC' i
  rw [← hf,← hr',← hx] at hmean
  rw [← hu,← hKc] at hfixed
  let T : P → X.free B m → Sph n := fun z i => X.parent (V z) i
  let v : P → X.rows B m → Amb n := fun z h => X.phys B (X.parent (V z)) (V z) h
  let v' : P → X.rows B m → Amb n := fun z h => Y.phys B (Y.parent (V z)) (V z) h
  let q : P → X.fixed B m → Amb n := fun z j =>
    X.cutA (‖(η j : Amb n)-X.parent (V z) j‖^2) • tang (X.parent (V z) j : Amb n) (η j)
  let L : Matrix (X.rows B m) (X.fixed B m) ℝ := fun h j => X.rowK h j
  let L' : Matrix (X.rows B m) (X.fixed B m) ℝ := fun h j => Y.rowK h j
  have hq (j : X.fixed B m) : JetAt r (fun z => q z j) x H :=
    (hfixed x (fun z => (X.parent (V z) j : Amb n)) (η j) (by simp)
      (hV (X.T.blockOf X.g X.T' j))).mono (le_max_right _ _)
  have hh := hmean x T v v' q (X.matD B m) (Y.matD B m) (X.matC B m) (Y.matC B m) L L'
    t ht (fun i => hV (X.T.blockOf X.g X.T' i))
    (fun h => ⟨(hphys h).1.mono (le_max_left _ _),(hphys h).2⟩) hq
    (fun h i => ⟨(hD h i).1.trans (le_max_left _ _),
      (hD h i).2.1.trans (le_max_left _ _),(hD h i).2.2⟩)
    (fun i j => ⟨(hC' i j).1.trans (le_max_left _ _),
      (hC' i j).2.1.trans (le_max_left _ _),(hC' i j).2.2⟩)
    (fun h j => ⟨(hL h j).1.trans (le_max_left _ _),
      (hL h j).2.1.trans (le_max_left _ _),(hL h j).2.2⟩) i
  have hX (z : P) : X.mu ⟨B,m,V z,X.withFixed B m (V z) η⟩ i =
      tangentMean (X.matD B m) (X.matC B m) (T z) (affineSource L (v z) (q z)) i := by
    unfold StepOn.mu
    rw [dite_eq_left i.property]
    congr 1
    funext h
    unfold affineSource
    exact affine_fixed_read X B m (V z) η h
  have hY (z : P) : Y.mu ⟨B,m,V z,Y.withFixed B m (V z) η⟩ i =
      tangentMean (Y.matD B m) (Y.matC B m) (T z) (affineSource L' (v' z) (q z)) i := by
    have hi : (i : G) ∈ Y.free B m := i.property
    unfold StepOn.mu
    rw [dite_eq_left hi]
    congr 1
    funext h
    unfold affineSource
    exact affine_fixed_read Y B m (V z) η h
  exact ⟨hh.1.congr (Filter.Eventually.of_forall hX),
    hh.2.congr (Filter.Eventually.of_forall fun z => congrArg₂ (· - ·) (hX z) (hY z))⟩

end SigmaModel.WeightLaw
