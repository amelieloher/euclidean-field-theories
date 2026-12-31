module

public import SigmaModel.Statements.Pin.Local

/-! e.pin.transport, u.s1011.pin-vertical, e.pin.square and u.s1011.pin-growth
(L4599–L4683). The coefficient estimates read the same recursion as the primitive. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal
namespace SigmaModel

/-- The actual history law for a Pin run. -/
noncomputable def PinRun.law {n L : ℕ} (R : PinRun n L) (X : TorusChain) (J : ℕ) :
    Measure (X.LocHistory J n) :=
  X.locHistoryLaw R.grid R.strength R.beta J

/-- e.pin.transport, L4601–L4618. The one-step identities are the unfolding of the
recursion and PinRun.stepError. The vertical part is FormCalc.verticalPart. -/
def PinTransport.Stmt : Prop :=
  ∀ {n L J : ℕ} [NeZero L] (X : TorusChain) (R : PinRun n L) (k : Fin (J + 1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ),
    (∀ q, R.atLevel X k A k q = (A q, 0)) ∧
    ∀ (i : Fin J), i.val < k.val → ∀ q,
      let v := q i.castSucc
      let V := q i.succ
      let hT := R.atLevel X k A (i.val + 1) q
      let U := (R.lift i).kernel X i
      let E := X.pinConditionalAction R.grid R.strength R.beta i V
      let C := fun r => (R.lift i).pinLocal R.order X i r V hT.1 hT.2
      (R.atLevel X k A i q).2 = C v + liftTensor (U v V) hT.2 ∧
      (R.lift i).pinFieldSource X i v V hT =
        pinDiv E C v + pinVertical v (R.atLevel X k A i q).1 + R.stepError X k A i q

/-- e.pin.transport, L4619–L4624. For the vertical residual the bad chord event is
the only contribution. The horizontal residual is exactly the source residual.
The data of the one step include the actual smooth score and the cut tensor. -/
def PinTransportSplit.Stmt : Prop :=
  ∀ {n L J : ℕ} [NeZero L] (X : TorusChain) (R : PinRun n L) (k : Fin (J + 1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ) (i : Fin J), i.val < k.val →
    ∀ q x,
      let v := q i.castSucc
      let V := q i.succ
      let D := R.lift i
      let s := Real.log D.strength
      let hT := R.atLevel X k A (i.val + 1) q
      let H := D.pinTransport R.transport X i v V hT.1
      let C := fun r => D.pinLocal R.order X i r V hT.1 hT.2
      let E := X.pinConditionalAction R.grid R.strength R.beta i V
      let χ := D.pinCutoff X i x x (s ^ 26) (s / 3) (s / 2) v V
      let F := D.pinFieldSource X i v V hT - pinDiv E C v
      (∀ τ, pinVertical v (R.stepError X k A i q) (x, τ) =
        (1 - χ) * pinVertical v (F - H) (x, τ)) ∧
      liftGenerator (R.stepError X k A i q) x (v x) = liftGenerator F x (v x)

/-- e.pin.transport, L4619–L4624. The horizontal bound is PinLocalError at p.
The vertical bound uses the exceptional event of LocChords through 2p. For the
norm conversion, FormCalc.PinProjections identifies the length of the horizontal
part with the physical tangent length. The premise includes both field moments. -/
def PinTransportError.Stmt : Prop :=
  ∀ (Ω X : Type) [MeasurableSpace Ω] [Fintype X] (n : ℕ) (μ : Measure Ω) (p : ℝ),
    1 ≤ p → ∀ (q : Ω → Config X n) (ξ : Ω → LiftLabel X n → ℝ),
      Measurable q →
      let v := fun x w => liftAtSite (pinVertical (q w) (ξ w)) x
      let h := fun x w => liftGenerator (ξ w) x (q w x)
      (∀ x, MemLp (v x) (ENNReal.ofReal p) μ ∧ MemLp (h x) (ENNReal.ofReal p) μ) →
      (∀ x, MemLp (fun w => liftAtSite (ξ w) x) (ENNReal.ofReal p) μ) ∧
        pinSup μ p (fun x w => liftAtSite (ξ w) x) ≤ pinSup μ p v + pinSup μ p h

/-- u.s1011.pin-vertical, L4626–L4635, the geometric estimate. Inputs:
Bg.ShortestRotation and FormCalc.PinProjections. No lower bound on the chord is used. -/
def PinVerticalTransport.Stmt : Prop :=
  ∀ n, ∃ C : ℝ, 0 < C ∧ ∀ (q V : Sph n),
    -1 < inner ℝ (V : Amb n) (q : Amb n) →
    ∀ h : Matrix (Fin n) (Fin n) ℝ, hᵀ = -h →
      let O := Bg.spinMatrix (Bg.shortestRotation V q)
      let E := FormCalc.verticalPart q (FormCalc.verticalPart V h) -
        FormCalc.verticalPart q (O * h * Oᵀ)
      soNormSq E ≤ C * dist q V ^ 4 * soNormSq h

/-- u.s1011.pin-vertical, L4637–L4641. The weights can have either sign.
The identity is pointwise and uses a real inner product. -/
def PinSignedSquare.Stmt : Prop :=
  ∀ (Y E : Type) [Fintype Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Y → ℝ) (u : Y → E), (∑ y, p y) = 1 →
      ‖∑ y, p y • u y‖ ^ 2 - (∑ y, p y * ‖u y‖ ^ 2) =
        -(∑ y, ∑ z, p y * p z * ‖u y - u z‖ ^ 2) / 2

/-- e.pin.square, L4643–L4652, numerical mixed recurrence.
The weighted scale ratio is taken at the adjacent indices, including the last step. -/
def PinMixedRecurrence.Stmt : Prop :=
  ∀ (k : ℕ) (b H G C : ℕ → ℝ) (ρ K : ℝ), 0 ≤ ρ → ρ < 1 → 0 ≤ K →
    (∀ i ≤ k, 0 < b i ∧ 0 ≤ H i ∧ 0 ≤ G i) →
    (∀ i < k, H (i + 1) ≤ H i) → G k = 0 →
    (∀ i < k, (b i / b (i + 1)) * (ρ ^ 2 + 4 * K / b i) ≤ (1 + ρ ^ 2) / 2) →
    (∀ i < k, 0 ≤ C i ∧ C i ≤ K * (H (i + 1) + G (i + 1)) / b i ∧
      G i ≤ ρ ^ 2 * G (i + 1) + 4 * C i) →
    ∀ i < k, b i * (G i + C i) ≤
      (K + (1 + K / b (i + 1)) * (8 * K / (1 - ρ ^ 2))) * H (i + 1)

/-- e.pin.square and u.s1011.pin-growth, L4661–L4666 and L4679–L4682.
The same backward Gronwall estimate is used twice. -/
def PinBackwardGrowth.Stmt : Prop :=
  ∀ (k : ℕ) (w H : ℕ → ℝ) (C : ℝ), 0 ≤ C →
    (∀ i < k, 0 ≤ w i) → (∀ i ≤ k, 0 ≤ H i) →
    (∀ i ≤ k, H i ≤ C + C * ∑ l ∈ Finset.Ico i k, w l * H (l + 1)) →
    ∀ i ≤ k, H i ≤ C * Real.exp (C * ∑ l ∈ Finset.Ico i k, w l)

/-- e.pin.square and u.s1011.pin-growth, L4643–L4682.
The higher moment preliminary bound and the separated chord moments of LocChords
remove the logarithm. Here C is quantified before inverse orders or target accuracy.
The three alternatives are the pre-lag bound, the mixed-tensor estimate, and the final bound. -/
def PinGrowthAt {n L J : ℕ} [NeZero L] (R : PinRun n L) (X : TorusChain)
    (B : ℕ → ℝ) (k : Fin (J + 1)) (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    (p C : ℝ) : Prop :=
  let μ := R.law X J
  ∀ (i : Fin J), i.val < k.val →
    let H := pinSup μ p (fun x q => liftAtSite (R.atLevel X k A i q).1 x)
    let T := pinSup μ p (fun (xy : X.Grp i × X.Grp i) q =>
      pinBlock (R.atLevel X k A i q).2 xy.1 xy.2)
    let S := pinSup μ p (fun (xy : X.Grp i × X.Grp i) q => pinBlock (R.tensor X k A i q) xy.1 xy.2)
    H + T + ENNReal.ofReal (B i) * S ≤ ENNReal.ofReal (C * (B i / B k) ^ C)

/-- The gradient and square differences of the transported array in L4653–L4659.
With Z' bounded by log b one gets the first pass. With the lag estimates the
same form uses g alone. -/
def PinSquareStepAt {n L J : ℕ} [NeZero L] (R : PinRun n L) (X : TorusChain)
    (Cfree : ℕ → Lattice → Lattice → ℝ) (k : Fin (J + 1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ) (p K ρ : ℝ) (ε : ℕ → ℝ) : Prop :=
  let μ := R.law X J
  let h := fun i q => (R.atLevel X k A i q).1
  let H := fun i => max 1 ((Finset.Icc i k.val).sup fun l =>
    pinSup μ p (fun x q => liftAtSite (h l q) x))
  let D := fun i => pinSup μ p (liftSpatialGrad (X.per i).step (fun x q => liftAtSite (h i q) x))
  ∀ (i : Fin J), i.val < k.val →
    let P := X.liftPred R.grid Cfree i 1
    let e := fun x q => liftAtSite (h i q) x -
      ∑ y, P x y • liftAtSite (h (i.val + 1) q) y
    let e₂ := fun x q => ‖liftAtSite (h i q) x‖ ^ 2 -
      ∑ y, P x y * ‖liftAtSite (h (i.val + 1) q) y‖ ^ 2
    pinSup μ p e ≤ ENNReal.ofReal (K * ε i) * H (i.val + 1) ∧
    D i ≤ ENNReal.ofReal ρ * D (i.val + 1) + ENNReal.ofReal (K * ε i) * H (i.val + 1) ∧
    pinSup μ (p / 2) e₂ ≤ ENNReal.ofReal K *
      (D (i.val + 1) ^ 2 + (ENNReal.ofReal (ε i) * H (i.val + 1)) ^ 2)

/-- e.pin.square, L4653–L4659. The pointwise estimates of L4633–L4641, Schur row
bounds, and Hölder give the three comparisons. All arrays are random fields in
the indicated history law and smooth runs supply the moments. -/
def PinSquareStep.Stmt : Prop :=
  ∀ {n L J : ℕ} [NeZero L] (R : PinRun n L) (X : TorusChain)
    (Cfree : ℕ → Lattice → Lattice → ℝ) (k : Fin (J + 1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    (p C ρ : ℝ) (E : ℕ → ℝ), 2 ≤ p → 0 < C → 0 < ρ → ρ < 1 →
    let μ := R.law X J
    let h := fun (i : ℕ) q => (R.atLevel X k A i q).1
    let H := fun i => max 1 ((Finset.Icc i k.val).sup fun l =>
      pinSup μ p (fun x q => liftAtSite (h l q) x))
    (∀ i ≤ k.val, ∀ x, MemLp (fun q => liftAtSite (h i q) x) (ENNReal.ofReal p) μ) →
    (∀ i < k.val,
      let P := X.liftPred R.grid Cfree i 1
      let e := fun x q => liftAtSite (h i q) x -
        ∑ y, P x y • liftAtSite (h (i + 1) q) y
      let e₂ := fun x q => ‖liftAtSite (h i q) x‖ ^ 2 -
        ∑ y, P x y * ‖liftAtSite (h (i + 1) q) y‖ ^ 2
      let d := liftSpatialGrad (X.per (i + 1)).step (fun x q => liftAtSite (h (i + 1) q) x)
      let de := liftSpatialGrad (X.per i).step e
      let df := liftSpatialGrad (X.per i).step
        (fun x q => ∑ y, P x y • liftAtSite (h (i + 1) q) y)
      (∀ x, MemLp (e x) (ENNReal.ofReal p) μ) ∧
      pinSup μ p e ≤ ENNReal.ofReal (C * E i) * H (i + 1) ∧
      pinSup μ p de ≤ 2 * pinSup μ p e ∧
      pinSup μ p df ≤ ENNReal.ofReal ρ * pinSup μ p d ∧
      pinSup μ (p / 2) e₂ ≤ ENNReal.ofReal (2 * C) *
        (pinSup μ p d ^ 2 + (ENNReal.ofReal (E i) * H (i + 1)) ^ 2)) →
    PinSquareStepAt R X Cfree k A p (2 * C) ρ E

/-- u.s1011.pin-vertical, L4631–L4641. Three pointwise transport estimates.
The kernels may depend on the geometry and the orders, with row sum B chosen
before the orders. Their moment applications fix the outgoing array. -/
def PinTransportMajorized {n L : ℕ} [NeZero L] (D : LiftStepData n L) (order : ℕ)
    (X : TorusChain) (i : ℕ) (K rate B : ℝ) : Prop :=
  let G := X.Grp (i + 1)
  let s := Real.log D.strength
  let g := spinNoise D.strength
  let P := foldKernel (X.per i).lift (X.per (i + 1)).proj
    (liftTruncatedPred D.grid D.covariance s)
  ∃ (W : X.Grp i → G → ℝ≥0) (W₁ : X.Grp i → EdgeOf G → ℝ≥0)
    (W₂ : X.Grp i → EdgeOf G → EdgeOf G → ℝ≥0),
    (∀ x, (∑ Y, (W x Y : ℝ)) ≤ B) ∧
    (∀ x, (∑ e, (W₁ x e : ℝ)) ≤ B) ∧
    (∀ x, (∑ e, ∑ f, (W₂ x e f : ℝ)) ≤ B) ∧
    ∀ q V U (hT : PinPair G n), PinSmooth U → PinAlternating hT.2 → ∀ x,
      let h := fun y => liftAtSite hT.1 y
      let dh := liftSpatialGrad (X.per (i + 1)).step (fun y (_ : Unit) => h y)
      let H := liftAtSite (D.pinTransport K X i q V hT.1) x
      let A := liftAtSite (D.pinStep order K X i U q V hT).1 x
      let Z := min s (X.liftChordWeight D.grid D.strength D.nextStrength rate i x q V)
      ‖H - ∑ Y, P x Y • h Y‖ ≤ g * Z * ∑ Y, (W x Y : ℝ) * ‖h Y‖ ∧
      ‖A - H‖ ≤ g ^ 2 * Z ^ 2 * (∑ Y, (W x Y : ℝ) * ‖h Y‖) +
        ∑ e, ∑ f, (W₂ x e f : ℝ) * ‖pinMixedGrad (X.per (i + 1)) hT.2 e f‖ ∧
      |‖H‖ ^ 2 - ∑ Y, P x Y * ‖h Y‖ ^ 2| ≤
        (∑ e, (W₁ x e : ℝ) * ‖dh e ()‖ ^ 2) +
          g ^ 2 * Z ^ 2 * ∑ Y, (W x Y : ℝ) * ‖h Y‖ ^ 2

/-- u.s1011.pin-vertical, L4626–L4641. Inputs: PinDiagonal, PinLocalBounds,
PinVerticalTransport and PinSignedSquare. The cut lift correction has vertical
projection zero by LiftOneHorizontal. Every multiplier above the shortest-path chord
bound is allowed. The row sum and stiffness threshold may depend on that multiplier. -/
def PinVerticalBounds.Stmt : Prop :=
  ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ),
    ∀ (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ),
    (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < Bpoly → 0 < c → c ≤ C →
    ∃ K₀ rate : ℝ, 0 < K₀ ∧ 0 < rate ∧ ∀ K ≥ K₀, ∃ B : ℝ, 0 < B ∧
    ∀ (J J' : ℕ) (Cjet : ℕ → ℝ), ∃ b₀ : ℝ, Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.order = J → D.upper = C →
    D.IsLocal φ A F σpoly Bpoly d Cjet →
    (∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V)) →
    ∀ (X : TorusChain) (i : ℕ), LiftPatchPeriod D X i →
    D.strength / 2 ≤ D.nextStrength → D.nextStrength ≤ 2 * D.strength →
    PinTransportMajorized D J' X i K rate B

end SigmaModel

