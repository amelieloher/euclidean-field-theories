module

public import SigmaModel.Defs.Count.Tower
public import SigmaModel.Statements.Obs.Law

/-!
# u.s16.intrinsic (L6944, used at L7060 and L7108)

The reflection of the literal observation is checked before identifying its two bulk scalars.
The readings use regular densities on larger square block tori, with the level and all local
scales fixed. This implements the intrinsic recovery in the corrected statement.
-/

@[expose] public section

open Filter
open scoped Topology

namespace SigmaModel

/-- The aligned log density per site (L6944). -/
noncomputable def countAlignedValue {n w : ℕ} [NeZero w] {e v : Amb n} (h : IsFrame e v)
    (f : Config (Site w w) n → ℝ) : ℝ :=
  Real.log (f fun _ => tilt h 0) / (w : ℝ) ^ 2

/-- The moment of the two-spin Hessian used in `stiffnessSum`, applied to a supplied level density
on its common blocks torus. L334–L337 and L6944. -/
noncomputable def countStiffnessRead {n w : ℕ} [NeZero w] {e v : Amb n}
    (h : IsFrame e v) (f : Config (Site w w) n → ℝ) : ℝ :=
  -(1 / 4) * ∑ x : Site w w, sqNorm x *
    deriv (fun s => deriv (fun t => -Real.log (f (twoTilt h x s t))) 0) 0

/-- The two-spin Hessian reading applied to a summand of the negative log (L334–L337). -/
noncomputable def countMoment {n w : ℕ} [NeZero w] {e v : Amb n} (h : IsFrame e v)
    (f : Config (Site w w) n → ℝ) : ℝ :=
  -(1 / 4) * ∑ x : Site w w, sqNorm x *
    deriv (fun s => deriv (fun t => f (twoTilt h x s t)) 0) 0

/-- The hypotheses shared by the intrinsic readings on large square block tori (L6944). -/
def CountIntrinsicReading
    (Q : ∀ {n : ℕ} {e v : Amb n}, IsFrame e v → StepGeometry → ℕ → PolyCoef → ℕ →
      ℝ → ℝ → ℝ → ℝ → BulkPart ℝ n →
      ((w : ℕ) → Config (Site (w + 3) (w + 3)) n → ℝ) → Prop) : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ 𝒞 : StepClass, ∀ (κ : Lattice → ℝ) (ε : ℕ → EdgeCoef)
    (i : ℕ), 𝒞.IsValid → IsForm 𝒞.F κ → (ε i).IsRoot κ 𝒞.c₀ 𝒞.c 𝒞.B →
    ∀ (a : PolyCoef) (σ : ℕ → ℕ → ℝ) (C : ℝ), CoefBound a σ C →
    ∀ (M : ℕ) (b u δ ω : ℝ), 0 < M → 0 < b → 0 < u → 0 ≤ δ → 0 ≤ ω →
    ∀ (Y : BulkPart ℝ n), Y.IsRegular turnCodes 8 M u 64 δ ω →
    ∀ (f : (w : ℕ) → Config (Site (w + 3) (w + 3)) n → ℝ),
      (∀ᶠ w in atTop, (Periods.square (w + 3) (w + 3)).IsRegularDensity
        (StepGeometry.ofRoots 𝒞.c₀ 𝒞.d 𝒞.R ε) i turnCodes b a Y 8 M u 64 δ ω (w + 3) (f w)) →
      ∀ (e v : Amb n) (h : IsFrame e v),
        Q h (StepGeometry.ofRoots 𝒞.c₀ 𝒞.d 𝒞.R ε) i a M b u δ ω Y f

/-- Aligned values, with the cover equal to one (L6944).
Only the period contributions of the smooth families can survive alignment. -/
def CountIntrinsicAligned.Stmt : Prop :=
  CountIntrinsicReading fun h _ _ _ _ _ _ _ _ Y f =>
    Tendsto (fun w => countAlignedValue h (f w)) atTop (𝓝 Y.vol)

/-- The smooth remainder in the Hessian reading of a regular density (L334–L337, L6944). -/
def CountIntrinsicSmoothReading {n : ℕ} {e v : Amb n} (h : IsFrame e v)
    (S : StepGeometry) (i : ℕ) (a : PolyCoef) (M : ℕ) (b u δ ω : ℝ) (Y : BulkPart ℝ n)
    (f : (w : ℕ) → Config (Site (w + 3) (w + 3)) n → ℝ) (r : ℕ → ℝ) : Prop :=
  open Classical in
  ∀ᶠ w in atTop,
    let U := Periods.square (w + 3) (w + 3)
    ∃ (F : TermFamily ℝ n _) (K : WeightFamily ℝ n _),
      F.IsRegular U 8 M u 64 δ ∧ K.IsRegular U M u 64 ω ∧
      Y.Agrees U (w + 3) F K ∧ (∀ q, f w q = U.densityForm S i turnCodes b u a Y.vol F K q) ∧
      r w = countMoment h (fun q => ∑ o, ∑ P, ∑ E, if U.Short u E q then F o P E q else 0)

/-- Local separation of the Hessian into kinetic, polynomial and smooth terms (L6944).
All mask tests are fixed on a neighbourhood of alignment. `DensityGuard` controls the
absolute kernel and polynomial sums. -/
def CountIntrinsicSplit.Stmt : Prop :=
  CountIntrinsicReading fun h S i a M b u δ ω Y f =>
    ∃ r : ℕ → ℝ, CountIntrinsicSmoothReading h S i a M b u δ ω Y f r ∧
      ∀ᶠ w in atTop,
        let U := Periods.square (w + 3) (w + 3)
        countStiffnessRead h (f w) =
          countMoment h (fun q => b * U.energy S i u q) +
          countMoment h (U.polySum turnCodes a b u) + r w

/-- The bare quadratic energy for one root, in common angle coordinates
(L334–L337, L6944). This generalizes the finite-side cosine identity of Drift
to a single supplied form. Root bounds give the absolute sums. -/
def CountRootCosine.Stmt : Prop :=
  ∀ (n w : ℕ) [NeZero w], 3 ≤ w → ∀ (Cl : StepClass) (κ : Lattice → ℝ)
    (ε : EdgeCoef), Cl.IsValid → IsForm Cl.F κ → ε.IsRoot κ Cl.c₀ Cl.c Cl.B →
    ∀ (e v : Amb n) (h : IsFrame e v) (θ : Site w w → ℝ),
      let T := Periods.square w w
      let S := StepGeometry.ofRoots Cl.c₀ Cl.d Cl.R fun _ => ε
      let q := fun x => tilt h (θ x)
      (∑ f : EdgeOf (Site w w), (S.c₀ * ‖T.diff q f‖ ^ 2 +
        ‖S.apply 0 (bondDiff (T.extend q)) (T.liftBond f)‖ ^ 2) / 2) =
        (∑ x, ∑' z : Lattice, κ z * Real.cos (θ x - θ (x + T.proj z))) / 2

/-- The small-support weighted pair cancellation for a bulk with quarter turns
(L6913–L6919). Generalizes the finite-side small-term test of Drift. -/
def CountSmallTermPair.Stmt : Prop :=
  open Classical in
  ∀ {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (T : Periods G) (M : ℕ) (w u δ ω : ℝ), 4 ≤ w → T.Long w → 1 ≤ M → 0 < u →
    ∀ (D : BulkPart ℝ n) (F : TermFamily ℝ n G) (K : WeightFamily ℝ n G)
      (sym : Finset (Bool × Bool × Bool)),
      turnCodes ⊆ sym → D.IsRegular sym 8 M u 64 δ ω →
      F.IsRegular T 8 M u 64 δ → D.Agrees T w F K →
      ∀ (P : Finset G) (Q : Finset Lattice), IsSmallSet w Q → Q.image T.proj = P →
      ∀ (o : G) (E : Finset (EdgeOf G)) (d2 : G → ℝ),
        (∀ x ∈ Q, ∀ y ∈ Q, d2 (T.proj y - T.proj x) = euclNorm (y - x) ^ 2) →
        ∀ (e v : Amb n) (h : IsFrame e v),
          ∑ x : G, ∑ y : G, d2 (y - x) *
            deriv (fun t : ℝ => deriv (fun r : ℝ =>
              F o P E (fun z => tilt h
                (t * (Pi.single x 1 : G → ℝ) z + r * (Pi.single y 1 : G → ℝ) z))) 0) 0 = 0

/-- The kinetic reading of one supplied root tends to its strength (L334–L337, L6944). -/
def CountIntrinsicKinetic.Stmt : Prop :=
  CountRootCosine.Stmt →
  CountIntrinsicReading fun h S i _ _ b u _ _ _ _ =>
    Tendsto (fun w => countMoment h (fun q =>
      b * (Periods.square (w + 3) (w + 3)).energy S i u q)) atTop (𝓝 b)

/-- The compensated quadratic and higher polynomial families have vanishing affine reading.
The periodization error tends to zero (L6826–L6842, L6944). -/
def CountIntrinsicPolynomial.Stmt : Prop :=
  CountIntrinsicReading fun h _ _ a _ b u _ _ _ _ =>
    Tendsto (fun w => countMoment h
      ((Periods.square (w + 3) (w + 3)).polySum turnCodes a b u)) atTop (𝓝 0)

/-- Small lifted smooth terms cancel by affine normalization and quarter turns.
The remaining large supports are exponentially small (L6913–L6919, L6944). -/
def CountIntrinsicSmooth.Stmt : Prop :=
  CountSmallTermPair.Stmt →
  CountIntrinsicReading fun h S i a M b u δ ω Y f =>
    ∀ r, CountIntrinsicSmoothReading h S i a M b u δ ω Y f r → Tendsto r atTop (𝓝 0)

/-- The aligned volume and stiffness are intrinsic (L6944). -/
def CountIntrinsic.Stmt : Prop :=
  CountIntrinsicReading fun h _ _ _ _ b _ _ _ Y f =>
    Tendsto (fun w => countAlignedValue h (f w)) atTop (𝓝 Y.vol) ∧
    Tendsto (fun w => countStiffnessRead h (f w)) atTop (𝓝 b)

/-- Assemble the readings after separating the terms of the Hessian. -/
theorem countIntrinsic (hA : CountIntrinsicAligned.Stmt) (hS : CountIntrinsicSplit.Stmt)
    (hK : CountIntrinsicKinetic.Stmt) (hP : CountIntrinsicPolynomial.Stmt)
    (hF : CountIntrinsicSmooth.Stmt) (hRoot : CountRootCosine.Stmt)
    (hPair : CountSmallTermPair.Stmt) : CountIntrinsic.Stmt := by
  intro n hn Cl κ ε i hCl hκ hε a σ C ha M b u δ ω hM hb hu hδ hω Y hY f hf e v h
  have hA := hA n hn Cl κ ε i hCl hκ hε a σ C ha M b u δ ω hM hb hu hδ hω Y hY f hf e v h
  obtain ⟨r, hr, hs⟩ :=
    hS n hn Cl κ ε i hCl hκ hε a σ C ha M b u δ ω hM hb hu hδ hω Y hY f hf e v h
  have hk := hK hRoot n hn Cl κ ε i hCl hκ hε a σ C ha M b u δ ω hM hb hu hδ hω Y hY f hf e v h
  have hp := hP n hn Cl κ ε i hCl hκ hε a σ C ha M b u δ ω hM hb hu hδ hω Y hY f hf e v h
  have hfr := hF hPair n hn Cl κ ε i hCl hκ hε a σ C ha M b u δ ω hM hb hu hδ hω
    Y hY f hf e v h r hr
  refine ⟨hA, ?_⟩
  have ht := (hk.add hp).add hfr
  rw [add_zero, add_zero] at ht
  exact ht.congr' (hs.mono fun _ he => he.symm)

/-- u.s16.intrinsic and l.count.common/strength, L6944.
At equal input strength the observation commutes with an exchange of axes.
Apply `StepGrid.weight_swap` and invariance of the finite product measure under a site
permutation, using the transport formula for the total integral. -/
def CountObserveReflection.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (g : StepGrid),
    ∀ (b : ℝ), 0 < b →
    ∀ (G G' H H' : Type) [AddCommGroup G] [Fintype G] [AddCommGroup G'] [Fintype G']
      [AddCommGroup H] [Fintype H] [AddCommGroup H'] [Fintype H']
      (T : Periods G) (T' : Periods G') (U : Periods H) (U' : Periods H')
      (e : G ≃+ H) (e' : G' ≃+ H'),
      Periods.IsCoarse g T T' → Periods.IsCoarse g.swapGrid U U' →
      (∀ x, e (T.proj x) = U.proj (swapAxes x)) →
      (∀ x, e' (T'.proj x) = U'.proj (swapAxes x)) →
      ∀ (f : Config G n → ℝ),
      ∀ V : Config H' n,
        g.swapGrid.observe U U' b (fun q => f (q ∘ e)) V = g.observe T T' b f (V ∘ e')

end SigmaModel
