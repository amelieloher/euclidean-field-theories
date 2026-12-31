module

public import SigmaModel.Defs.Step.WindowMoments
public import SigmaModel.Statements.Step.Evaluation
public import SigmaModel.Statements.Step.JetAssembly
public import SigmaModel.Statements.Exp.Log
public import SigmaModel.Statements.Step.RestoreAssembly

/-! Finite-window and tail estimates (l.step.restore/moments, L2011–L2060). -/

@[expose] public section


namespace SigmaModel


/-- The finite retained Wick calculation, evaluated at the physical external field. -/
noncomputable def shortWindowValue {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (X : StepOn 𝕜 n Lattice Lattice) (Y : Lattice) (B : Finset Lattice)
    (V : Config Lattice n) : 𝕜 :=
  ((∑ j ∈ Finset.range 6, X.eps ^ j *
    ((X.toStepData.shortIn n).windowMoment (X.windowLegs B) B Y j).eval
      (X.toStepData.legs Y V 0) : ℝ) : 𝕜)

/-- The retained-window Gaussian comparison (L2012–L2048), including the diagonal repetition
correction. LowOrder supplies the singleton and ordered-pair combination before expansion. -/
def LowWindowRetained {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepOn 𝕜 n Lattice Lattice)
    (r : ℕ) (Y : Lattice) (B : Finset Lattice) (N : ℝ) : Prop :=
  let P := Periods.plane.ball X.M' Y
  let E := Periods.plane.bondsIn P
  Periods.plane.SmoothLe r X.u' Y E
    (fun V => (X.lowOut - X.smoothSingles).gather Periods.plane X.M' Y P E V -
      shortWindowValue X Y B V) N

/-- The omitted supports and displacements (L2050–L2060).
Includes absolute differentiated majorants for the retained and untruncated series. -/
def LowWindowTail {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepOn 𝕜 n Lattice Lattice)
    (r : ℕ) (Y : Lattice) (B : Finset Lattice) (N : ℝ) : Prop :=
  let E := Periods.plane.bondsIn (Periods.plane.ball X.M' Y)
  let I := X.toStepData.shortIn n
  Periods.plane.SmoothLe r X.u' Y E (fun V : Config Lattice n =>
    shortWindowValue X Y B V -
      ((∑ j ∈ Finset.range 6, X.eps ^ j * (I.lowCoef j Y).eval
        (X.toStepData.legs Y V 0) : ℝ) : 𝕜)) N ∧
  ∀ j < 6, ∀ (V : Config Lattice n), (∀ e ∈ E, ‖Periods.plane.diff V e‖ < 4 * X.u') →
    (I.windowMoment (X.windowLegs B) B Y j).HasEvalJets
        (fun V' => X.toStepData.legs Y V' 0) r V ∧
      (I.lowCoef j Y).HasEvalJets (fun V' => X.toStepData.legs Y V' 0) r V

/-- A finite leg set yields a polynomial at the retained orders. FormalDegree and the
absence of the pole-pole letter in letterPoly give the finite degree bound (L1949–L1963). -/
def FormalWindowPolynomial.Stmt : Prop :=
  ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G']
    (I : FormalInput G G') (Y : G') (j : ℕ)
    (J : Finset (Leg G G')), j ≤ 5 →
      ∃ p : MvPolynomial (Sym2 (Leg G G')) ℝ,
        (p : Gram G G') = (I.term j Y).inWindow J

/-- Finite-region marginals in the unmarked Gaussian law (L2040–L2048).
With the complete local windows retained, their covariance is the short bulk kernel.
WindowLocal identifies the entries; GaussianAffineImage identifies the corresponding
marginal laws, since all these laws are centered Gaussian. -/
def LowWindowMarginals.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    Uniformly n Cl fun _ _ X₀ =>
      let X : StepOn ℝ n Lattice Lattice := X₀.onPlane ⟨0, 0, 0⟩
      ∀ B : Finset Lattice,
        (∀ x y : Lattice, planeBall x (3 * X.range + 3) ⊆ X.free B ∅ →
          y ∈ X.free B ∅ → X.covK B ∅ x y = (X₀.shortIn n).ops.cov x y) ∧
        ∀ A : Finset (X.free B ∅),
          (∀ x ∈ A, planeBall x.1 (3 * X.range + 3) ⊆ X.free B ∅) →
          MeasureTheory.Measure.map
            (fun Z : X.free B ∅ × Fin n → ℝ => fun p : A × Fin n => Z (p.1.1, p.2))
            (X.noise n B ∅) =
          Bg.gaussianCoords 0 (Matrix.kronecker
            (Matrix.of (fun x y : A => (X₀.shortIn n).ops.cov x.1.1 y.1.1))
            (1 : Matrix (Fin n) (Fin n) ℝ))

/-- The prescribed finite window for both comparisons, with a layer around the gather ball. -/
noncomputable def lowMomentWindow (X₀ : StepData) (Y : Lattice) : Finset Lattice :=
  Periods.plane.ball (2 * X₀.M' + 1) Y

/-- The finite Gaussian comparison at the prescribed window. The polynomial and marginal
identities are required before applying finite Wick to retained singles and ordered pairs. -/
def LowWindowRetainedBound.Stmt : Prop :=
  LowOrder.Stmt → LowExpansion.Stmt → StepEvaluation.Stmt →
  FormalWindowPolynomial.Stmt → FormalExpectation.Stmt → LowWindowMarginals.Stmt →
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid → Uniformly n Cl fun m K X₀ =>
    ∀ (𝕜 : Type) [RCLike 𝕜] (D : BulkPart 𝕜 n) (r : ℕ) (δ κ : ℝ), X₀.Admits r δ κ D true →
      ∀ Y : Lattice,
        LowWindowRetained (X₀.onPlane D) r Y (lowMomentWindow X₀ Y)
          (K * X₀.eps ^ 6 * X₀.big ^ m / 2)

/-- Absolute omitted-support and displacement errors at the same prescribed window. -/
def LowWindowTailBound.Stmt : Prop :=
  FormalWindowPolynomial.Stmt → FormalBounds.Stmt → StepEvaluation.Stmt →
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid → Uniformly n Cl fun m K X₀ =>
    ∀ (𝕜 : Type) [RCLike 𝕜] (D : BulkPart 𝕜 n) (r : ℕ) (δ κ : ℝ), X₀.Admits r δ κ D true →
      ∀ Y : Lattice,
        LowWindowTail (X₀.onPlane D) r Y (lowMomentWindow X₀ Y)
          (K * X₀.eps ^ 6 * X₀.big ^ m / 2)

/-- The finite Gaussian calculation and omitted-path bounds at the same window and thresholds. -/
def LowWindowComparison.Stmt : Prop :=
  LowOrder.Stmt → LowExpansion.Stmt → StepEvaluation.Stmt →
  FormalWindowPolynomial.Stmt → FormalExpectation.Stmt → LowWindowMarginals.Stmt →
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid → Uniformly n Cl fun m K X₀ =>
    ∀ (𝕜 : Type) [RCLike 𝕜] (D : BulkPart 𝕜 n) (r : ℕ) (δ κ : ℝ), X₀.Admits r δ κ D true →
      ∀ Y : Lattice,
        let B := lowMomentWindow X₀ Y
        let N := K * X₀.eps ^ 6 * X₀.big ^ m / 2
        LowWindowRetained (X₀.onPlane D) r Y B N ∧ LowWindowTail (X₀.onPlane D) r Y B N

private theorem smoothLe_mono {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G]
    {T : Periods G} {r : ℕ} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}
    {f : Config G n → 𝕜} {A B : ℝ} (h : T.SmoothLe r u o E f A) (hle : A ≤ B) :
    T.SmoothLe r u o E f B := by
  obtain ⟨hs, a, ha, hj⟩ := h
  exact ⟨hs, a, ha.trans hle, hj⟩

/-- Take the common thresholds for the retained window and its tail. -/
theorem lowWindowComparison (hR : LowWindowRetainedBound.Stmt) (hT : LowWindowTailBound.Stmt)
    (hB : FormalBounds.Stmt) : LowWindowComparison.Stmt := by
  intro hO hE hJ hP hF hW n Cl hn hCl
  have h₂ : 2 ≤ n := by omega
  have both := Uniformly.and h₂ (hR hO hE hJ hP hF hW n Cl hn hCl)
    (hT hP hB hJ n Cl hn hCl) (by
      intro m m' K K' X hX hm hK hKK h 𝕜 _ D r δ κ hA Y
      have ht := h 𝕜 D r δ κ hA Y
      unfold LowWindowRetained at ht ⊢
      exact smoothLe_mono ht (div_le_div_of_nonneg_right
        (hX.error_le hm (zero_le_one.trans hK) hKK (pow_nonneg hX.eps_pos.le _))
        (by norm_num))) (by
      intro m m' K K' X hX hm hK hKK h 𝕜 _ D r δ κ hA Y
      have ht := h 𝕜 D r δ κ hA Y
      unfold LowWindowTail at ht ⊢
      obtain ⟨h1, h2⟩ := ht
      exact ⟨smoothLe_mono h1 (div_le_div_of_nonneg_right
        (hX.error_le hm (zero_le_one.trans hK) hKK (pow_nonneg hX.eps_pos.le _)) (by norm_num)),
        h2⟩)
  exact Uniformly.mono h₂ both fun _ _ _ _ _ h 𝕜 _ D r δ κ hA Y =>
    ⟨h.1 𝕜 D r δ κ hA Y, h.2 𝕜 D r δ κ hA Y⟩

/-- Assemble the two window errors and carry the tested absolute evaluation witness. -/
theorem lowMoments (h : LowWindowComparison.Stmt) (hO : LowOrder.Stmt)
    (hE : LowExpansion.Stmt) (hJ : StepEvaluation.Stmt) (hP : FormalWindowPolynomial.Stmt)
    (hF : FormalExpectation.Stmt) (hW : LowWindowMarginals.Stmt) : LowMoments.Stmt := by
  intro n Cl hn hCl
  exact Uniformly.mono (by omega) (h hO hE hJ hP hF hW n Cl hn hCl)
    fun _ _ _ _ _ H 𝕜 _ D r δ κ ha Y => by
      obtain ⟨h1, h2, hEval⟩ := H 𝕜 D r δ κ ha Y
      refine ⟨fun j hj V hV => (hEval j hj V hV).2, ?_⟩
      have h := h1.sub_chain h2
      rwa [add_halves] at h

end SigmaModel


