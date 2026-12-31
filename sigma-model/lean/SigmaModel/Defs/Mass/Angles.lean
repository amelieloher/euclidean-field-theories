module

public import SigmaModel.Defs.Mass.Periods
public import SigmaModel.Defs.Mob.Geometry
public import SigmaModel.Defs.FormCalc.Operators

/-!
# x.s1415.angletests, e.mass.tests (L6283–L6286, L6300–L6306, L6342–L6365)

The arguments of the angle function are the two smooth directions from Mob.
The coordinates of the profile are relative to the centre of the square.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

noncomputable section

/-- The smooth chord as a function of two vectors. -/
def massChord {n : ℕ} (α : ℝ) (u v : Amb n) : ℝ :=
  Real.sqrt (1 + α ^ 2 * ‖u - v‖ ^ 2)

/-- The normalized derivative of the chord in a coordinate rotation. -/
def massAngleWeight {n : ℕ} (α : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (u v : Amb n) : ℝ :=
  α * ⟪Matrix.toEuclideanLin A u, v⟫_ℝ / massChord α u v

/-- Read the uncentred chord on two lifted cells. The same formula works on the plane. -/
def massAngleRaw {n R ℓ : ℕ} (y : (MobOffset ℓ → Amb n) → Amb n)
    (α : ℝ) (a v : Site R R) (q : Site R R → Amb n) : ℝ :=
  massChord α (y fun d => q (mobSite a d)) (y fun d => q (mobSite (a + v) d))

/-- The ambient extension with its fixed Gibbs mean subtracted. -/
def massAngleCentred {n R ℓ : ℕ} (μ : Measure (Config (Site R R) n))
    (y : (MobOffset ℓ → Amb n) → Amb n) (α : ℝ) (a v : Site R R) (q : Site R R → Amb n) : ℝ :=
  massAngleRaw y α a v q - ∫ η, massAngleRaw y α a v (ambient η) ∂μ

/-- The rotation box of side M with its centre within one site of that of the cell. -/
def massRotationBox {R : ℕ} (a : Site R R) (ℓ M : ℕ) : Finset (Site R R) :=
  let d : ZMod R := ((M - ℓ) / 2 : ℕ)
  square (a - (d, d)) M

/-- The radial logarithmic ramp, including its prescribed constant regions. -/
def massLogProfile (ℓ M r : ℝ) : ℝ :=
  if r ≤ 2 * ℓ then 1 else if M / 4 ≤ r then 0
  else Real.log (M / (4 * r)) / Real.log (M / (8 * ℓ))

/-- Profile in lifted coordinates about the cell centre, set to zero outside the box.
Used for `64 * ℓ ≤ M` and an embedded neighbourhood. -/
def massRotationProfile {R : ℕ} (a : Site R R) (ℓ M : ℕ) (x : Site R R) : ℝ :=
  let offset := ((ℓ : ℝ) - 1) / 2
  let r := max (|((x.1 - a.1).valMinAbs : ℝ) - offset|)
    (|((x.2 - a.2).valMinAbs : ℝ) - offset|)
  if x ∈ massRotationBox a ℓ M then massLogProfile ℓ M r else 0

/-- Pair a rotation profile with an actual (L^2) gradient over the box.
The Parseval spin frame contracts the two tangent vectors without a metric factor. -/
def massRotationAction {n R : ℕ} [NeZero R] {μ : Measure (Config (Site R R) n)}
    (a : Site R R) (ℓ M : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (D : FormCalc.FormSp ℝ μ 1) (q : Config (Site R R) n) : ℝ :=
  ∑ x ∈ massRotationBox a ℓ M, massRotationProfile a ℓ M x *
    ∑ i : Fin n, (rotField A q x) i * (D.val q) (fun _ => (x, i))

/-- The tangential differential of a real ambient function, as a form component. -/
def massDifferential {n : ℕ} {ι : Type*} (F : (ι → Amb n) → ℝ)
    (q : Config ι n) (I : FormCalc.Idx ι n 1) : ℝ :=
  fderiv ℝ F (ambient q) (FormCalc.frame q (I 0))

end

end SigmaModel
