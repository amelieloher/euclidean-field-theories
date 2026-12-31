module

public import SigmaModel.Defs.Step.Restore

/-!
# One step for the bulk and for all tori together (paper, L1990-L2003)

`X.IsOver X₀ D r K δ κ w`: the step `X` on tori `T, T'` has the scales and kernels `X₀`, its input
families are regular with the amplitudes `δ, κ`, and on small supports they are those of the bulk
input `D`; `w` is a lower bound of the periods of the output. The plane is the case `X =
X₀.onPlane D`, for every `w`. `ForBulk n Cl Q` is `ForSteps` of Section 5 for such steps, so a
statement of Section 6 holds for the plane and for every torus with one constant.

The input has the exponent 32 and seven or eight derivatives (Section 16 uses 32 and 7). The class
of `HasPrefix` has the exponent 64 and eight derivatives and is contained in this one.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- The bulk input `D` is admitted by the step `X`: the bounds of d.obs.density with the amplitudes
`δ ≤ g⁴` and the ordinary or disk cover cap (L6976–L6982), with `r` derivatives. -/
structure StepData.Admits (X : StepData) (r : ℕ) (δ κ : ℝ) (D : BulkPart 𝕜 n)
    (disk : Bool := false) : Prop where
  /-- seven or eight derivatives -/
  order : r = 7 ∨ r = 8
  /-- the bounds and symmetries -/
  regular : D.IsRegular X.sym r X.M X.u 32 δ κ
  /-- `δ ≤ g⁴` -/
  small : δ ≤ (X.b ^ 2)⁻¹
  /-- The cap for the signed input weights. -/
  small' : κ ≤ X.coverCap disk

/-- **A step over the bulk input `D`** (hypotheses of l.step.restore). -/
structure StepOn.IsOver (X : StepOn 𝕜 n G G') (X₀ : StepData) (D : BulkPart 𝕜 n) (r : ℕ)
    (K δ κ w : ℝ) (disk : Bool := false) : Prop where
  /-- scales, grid and kernels -/
  data : X.toStepData = X₀
  /-- the bulk input -/
  admits : X₀.Admits r δ κ D disk
  /-- the tori and the input families -/
  regular : X.IsRegular r K δ κ disk
  /-- the periods of the output -/
  long : X.T'.Long w
  /-- they are long compared with `M'` -/
  scale : K * X₀.M' ≤ w
  /-- on small supports the input is that of the bulk -/
  agrees : D.Agrees X.T (X₀.g.side * w) X.F X.K

/-- `Q m K r δ κ w X₀ D X` holds for every regular step `X` over a bulk input `D`, with a power
`m` which does not depend on `L`, and with a constant `K = C_L`. -/
def ForBulk (n : ℕ) (Cl : StepClass)
    (Q : ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
      ℕ → ℝ → ℕ → ℝ → ℝ → ℝ → StepData → BulkPart 𝕜 n → StepOn 𝕜 n G G' → Prop)
    (disk : Bool := false) : Prop :=
  Uniformly n Cl fun m K X₀ => ∀ (𝕜 : Type) [RCLike 𝕜] (G G' : Type) [AddCommGroup G]
    [AddCommGroup G'] (D : BulkPart 𝕜 n) (X : StepOn 𝕜 n G G') (r : ℕ) (δ κ w : ℝ),
      X.IsOver X₀ D r K δ κ w disk → Q m K r δ κ w X₀ D X

/-- The enlarged cap contains a fixed multiple of the ordinary amplitude on L6976–L6982.
In particular, use `A = B + 2` for the bulk list or `A = 2 * (B + 2)` for two torus lists. -/
theorem StepData.coverCap_contains (X : StepData) {A : ℝ} (hA : 0 < A)
    (h : 2 * Real.log A ≤ X.p ^ (1 / 4 : ℝ)) :
    A * X.coverCap false ≤ X.coverCap true := by
  simp only [StepData.coverCap]
  conv_lhs => rw [← Real.exp_log hA, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- `[f] ≤ N` together with the differentiability which the norm presupposes. So these bounds can be
added. -/
def Periods.SmoothLe (T : Periods G) (r : ℕ) (u : ℝ) (o : G) (X : Finset (EdgeOf G))
    (f : Config G n → 𝕜) (N : ℝ) : Prop :=
  (∀ q, (∀ e ∈ X, ‖T.diff q e‖ < 4 * u) → ∀ (m : ℕ) (A : Fin m → G → Skew n),
    ContDiffAt ℝ r (fun z : Fin m → ℝ => f (rotateSpins A z q)) 0) ∧ T.JetLe r u o X f N

/-- `f` is one term of a family of smooth errors, with anchor `o`, support `P` and graph `X`, and
`[f] ≤ N`. -/
structure Periods.IsTermAt (T : Periods G) (r : ℕ) (u : ℝ) (o : G) (P : Finset G)
    (X : Finset (EdgeOf G)) (f : Config G n → 𝕜) (N : ℝ) : Prop where
  /-- anchor, graph and support -/
  supp : o ∈ T.sites X ∧ T.sites X ⊆ P ∧ T.Connected P
  /-- `f` uses only the spins of its graph -/
  isLocal : DependsOn f (T.sites X : Set G)
  /-- invariance -/
  invariant : ∀ (h : Amb n ≃ₗᵢ[ℝ] Amb n) q, f (rotConfig h q) = f q
  /-- smoothness and bound -/
  bound : T.SmoothLe r u o X f N

/-- **Translations and square symmetries** of bulk families: the fields `translate` and `square` of
`BulkPart.IsRegular`. -/
structure BulkPart.IsCovariant (D : BulkPart 𝕜 n) (sym : Finset (Bool × Bool × Bool)) : Prop where
  /-- translations -/
  translate : ∀ (a o : Lattice) (P : Finset Lattice) (X : Finset (EdgeOf Lattice)) q,
    D.smooth (o + a) (P.image (· + a)) (X.image fun e => (e.1 + a, e.2)) q = D.smooth o P X
        (fun x => q (x + a)) ∧
      D.cover (P.image (· + a)) (X.image fun e => (e.1 + a, e.2)) q = D.cover P X
          (fun x => q (x + a))
  /-- square symmetries -/
  square : ∀ g ∈ sym, ∀ (o : Lattice) (P : Finset Lattice) (X : Finset (EdgeOf Lattice)) q,
    D.smooth (symMap g o) (P.image (symMap g)) (X.image (symEdge g)) q = D.smooth o P X
        (fun x => q (symMap g x)) ∧
      D.cover (P.image (symMap g)) (X.image (symEdge g)) q = D.cover P X (fun x => q (symMap g x))

/-- The affine tests of `BulkPart.IsRegular`: zero value and zero affine coefficient at alignment.
-/
def TermFamily.IsNormalised (F : TermFamily 𝕜 n Lattice) : Prop :=
  ∀ (o : Lattice) (P : Finset Lattice) (X : Finset (EdgeOf Lattice)) (e v : Amb n)
    (h : IsFrame e v), F o P X (fun _ => tilt h 0) = 0 ∧
      iteratedDeriv 2 (fun t : ℝ => F o P X fun x => tilt h (t * (x 0 - o 0 : ℤ))) 0 = 0

theorem BulkPart.isRegular_iff {D : BulkPart 𝕜 n} {sym : Finset (Bool × Bool × Bool)} {r M : ℕ}
    {u s δ κ : ℝ} : D.IsRegular sym r M u s δ κ ↔ D.smooth.IsRegular Periods.plane r M u s δ ∧
      D.cover.IsRegular Periods.plane M u s κ ∧ D.IsCovariant sym ∧ D.smooth.IsNormalised :=
  ⟨fun h => ⟨h.smooth, h.cover, ⟨h.translate, h.square⟩, h.affine⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1.translate, h.2.2.1.square, h.2.2.2⟩⟩

end SigmaModel

