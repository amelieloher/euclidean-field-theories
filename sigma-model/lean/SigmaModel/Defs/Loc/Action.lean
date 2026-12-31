module

public import SigmaModel.Defs.Loc.History
public import SigmaModel.Statements.Bg.Sphere.RotationWords

/-! l.loc.prefix/ii, e.loc.density, p.loc.derivatives/i (L2740-L2760, L2767, L2785-L2788,
L2858-L2869, L3002-L3015). -/

@[expose] public section

namespace SigmaModel

/-- Ordered site rotation word, using the background flow in ambient coordinates. -/
abbrev LocWord (G : Type*) (n : ℕ) := List (G × (Amb n →L[ℝ] Amb n))

/-- Test words of skew generators of operator norm at most one. -/
def LocWord.IsUnit {G : Type*} {n : ℕ} (w : LocWord G n) : Prop :=
  ∀ a ∈ w, Bg.SpinSkew a.2 ∧ ‖a.2‖ ≤ 1

open Classical in
/-- Apply the background ordered flow to a spin field. On skew words every moved spin is unit. -/
noncomputable def locSpinFlow {G : Type*} {n : ℕ} (w : LocWord G n)
    (t : Fin w.length → ℝ) (q : Config G n) : Config G n := fun x =>
  let z := Bg.rotFlow w t (Bg.ambientConfig q) x
  if hz : z ∈ Metric.sphere (0 : Amb n) 1 then ⟨z, hz⟩ else q x

/-- Mixed derivative of the ordered rotation pullback. This permits functions specified only on
the sphere, including the frozen summands of the local action. -/
noncomputable def locWordDeriv {G : Type*} {n : ℕ} (w : LocWord G n)
    (F : Config G n → ℝ) (q : Config G n) : ℝ :=
  iteratedFDeriv ℝ w.length (fun t => F (locSpinFlow w t q)) 0 (fun j => Pi.single j 1)

/-- Diameter test used for the smooth term and polygon truncation at L2864. -/
def LocWithin {G : Type} [AddCommGroup G] (T : Periods G) (r : ℝ) (P : Finset G) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, (T.graphDist x y : ℝ) ≤ r

open Classical in
/-- The pointwise regular-density exponent without the scalar. Masks are evaluated at `base`.
If `restore` is true, the full kinetic term is used and nonkinetic terms beyond `rad` are
dropped (L2864). The ordinary pointwise exponent takes `base = q`, `restore = false`.
The smooth and polynomial families are those of `Periods.IsRegularDensity`. -/
noncomputable def locExponent {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (K : StepRules) (i : ℕ) (b u : ℝ) (F : TermFamily ℝ n G)
    (restore : Bool) (rad : ℝ) (base q : Config G n) : ℝ :=
  let S := K.geom
  let kinetic := ∑ e : EdgeOf G, (
    (if restore || decide (‖T.diff base e‖ ≤ u)
      then S.c₀ * ‖T.diff q e‖ ^ 2 / 2 else S.dStar * u * ‖T.diff q e‖) +
    (if restore then 1 else T.mask S.rStar u base e) *
      (‖S.apply i (bondDiff (T.extend q)) (T.liftBond e)‖ ^ 2 / 2))
  let poly := (∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) *
    ∑ o : G, ∑' r : Fin p.2 → Site 0 0 × Site 0 0,
      let Y := polyGraphOn K.sym r (toPlane (T.lift o))
      if IsShort u Y (T.extend base) ∧
          (restore = true → LocWithin Periods.plane rad
            (Periods.plane.sites (Y.image fun e => (toLattice e.1, e.2)))) then
        K.poly i p.1 p.2 r * polyTermOn K.sym r (toPlane (T.lift o)) (T.extend q)
      else 0)
  (-b) * kinetic - poly - (∑ o, ∑ P, ∑ Y,
    if T.Short u Y base ∧ (restore = true → LocWithin T rad P) then F o P Y q else 0)

end SigmaModel
