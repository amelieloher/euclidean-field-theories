module

public import SigmaModel.Statements.Bg.Lattice.Basic
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# b.torus-paths

The offset path is translated in L4121–L4124 (`l.lift.moments`), used to route
kernel coefficients at L4044–L4048 and L4151–L4156, and used twice at L4532–L4549
(`l.pin.local/bounds`). The path and its quadratic estimate also serve L3826–L3832
and L4637–L4640. L2820–L2834 and L2882 use graph distance and shortest paths to
unchanged sites. L4016–L4020 and L4521–L4524 supply the margins for a coherent lift.
L4196–L4209 uses `Finset.sum_range_sub` for face telescoping and lifts a cell with
its forward neighbours.
The carriers include a side of zero (unwrapped in that coordinate). The simpler
plane bound is in balaban-lean, `Balaban/Background/HolderFull.lean`,
`Balaban.Background.lattice_path` (`LICENSE`, Apache 2.0).
-/

@[expose] public section

open scoped BigOperators

namespace SigmaModel.Bg

/-- First take the signed horizontal steps and then the signed vertical steps. -/
def coordinatePath (z : Lattice) : List (Fin 2 × Bool) :=
  List.replicate (z 0).natAbs (0, decide (0 ≤ z 0)) ++
    List.replicate (z 1).natAbs (1, decide (0 ≤ z 1))

/-- Vertex after a given number of steps from the origin. -/
def pathOffset (z : Lattice) (j : ℕ) : Lattice :=
  (((coordinatePath z).take j).map signedStep).sum

/-- The positive bond underlying leg `j` of the translated path. -/
def pathBond {t w : ℕ} (x y : Site t w)
    (j : Fin (coordinatePath (centeredSite (y - x))).length) : Site t w × Fin 2 :=
  let z := centeredSite (y - x)
  let u := (coordinatePath z).get j
  let v := x + reduceSite t w (pathOffset z j)
  (if u.2 then v else v - step t w u.1, u.1)

/-- The corresponding signed edge difference in an additive group. -/
def pathIncrement {t w : ℕ} {E : Type*} [AddGroup E]
    (f : Site t w → E) (x y : Site t w)
    (j : Fin (coordinatePath (centeredSite (y - x))).length) : E :=
  let e := pathBond x y j
  let d := f (e.1 + step t w e.2) - f e.1
  if ((coordinatePath (centeredSite (y - x))).get j).2 then d else -d

/-- The translated path realizes graph distance. Its vertices are distinct, including the
endpoint. The estimates use exactly one length factor for squared differences. -/
def TorusPaths.Stmt : Prop :=
  ∀ (t w : ℕ) (x y : Site t w),
    let z := centeredSite (y - x)
    let l := (coordinatePath z).length
    l = siteDist x y ∧
    x + reduceSite t w (pathOffset z l) = y ∧
    Function.Injective (fun j : Fin (l + 1) => x + reduceSite t w (pathOffset z j)) ∧
    (∀ j ≤ l, siteDist x (x + reduceSite t w (pathOffset z j)) = j) ∧
    (∀ a b c : Site t w, siteDist a c ≤ siteDist a b + siteDist b c) ∧
    (∀ a b : Site t w, siteDist a b = 0 ↔ a = b) ∧
    (∀ a b : Site t w, siteDist a b = siteDist b a) ∧
    (∀ v : Lattice, reduceSite t w v = y - x →
      siteDist x y ≤ (v 0).natAbs + (v 1).natAbs) ∧
    (∀ e : Site t w × Fin 2, siteDist e.1 (e.1 + step t w e.2) ≤ 1) ∧
    ∀ (E : Type) [NormedAddCommGroup E] (f : Site t w → E),
      (∑ j : Fin l, pathIncrement f x y j) = f y - f x ∧
      ‖f y - f x‖ ≤ ∑ j : Fin l, ‖pathIncrement f x y j‖ ∧
      ‖f y - f x‖ ^ 2 ≤ (l : ℝ) * ∑ j : Fin l, ‖pathIncrement f x y j‖ ^ 2

/-- With a fixed displacement, every leg of a given orientation visits each positive
edge of that orientation for exactly one starting point, even on the plane.
The shell bound is uniform in the periods and includes the origin. -/
def TorusPathCounting.Stmt : Prop :=
  ∀ (t w : ℕ),
    (∀ (d : Site t w) (j : Fin (coordinatePath (centeredSite d)).length) (o : Site t w),
      ∃! x : Site t w,
        (pathBond x (x + d) (Fin.cast (by simp) j)).1 = o) ∧
    ∀ (o : Site t w) (r : ℕ),
      Finite {x : Site t w // siteDist o x = r} ∧
      Nat.card {x : Site t w // siteDist o x = r} ≤ 4 * (r + 1)

/-- A lift from a common center agrees with each positive edge inside the patch.
The period margin allows the filled patch and its required boundary layer to be lifted
at once. The second assertion gives an initial path to an unchanged site. -/
def TorusPatchLift.Stmt : Prop :=
  ∀ (t w R : ℕ) (o : Site t w),
    (t = 0 ∨ 2 * R + 1 < t) → (w = 0 ∨ 2 * R + 1 < w) →
    (∀ x : Site t w, o + reduceSite t w (centeredSite (x - o)) = x) ∧
    (∀ (x : Site t w) (i : Fin 2), siteDist o x ≤ R →
      siteDist o (x + step t w i) ≤ R →
      centeredSite (x + step t w i - o) = centeredSite (x - o) + latticeStep i) ∧
    ∀ (D : Finset (Site t w)) (x : Site t w), (∃ y : Site t w, y ∉ D) →
      ∃ y : Site t w, y ∉ D ∧ siteDist x y ≤ D.card

/-- Number of times a positive bond is used by the chosen path. -/
def pathMultiplicity {t w : ℕ} (x y : Site t w) (e : Site t w × Fin 2) : ℕ :=
  (Finset.univ.filter fun j => pathBond x y j = e).card

/-- Routing a polynomially decaying row through the paths retains a summable edge row.
The constant depends only on the decay exponent. `A` is the row bound supplied at
L4044–L4048, and the edge distance here is the distance to its positive basepoint. -/
def TorusPathRouting.Stmt : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (t w : ℕ) (x : Site t w) (A : ℝ) (W : Site t w → ℝ), 0 ≤ A →
      (∀ y, 0 ≤ W y ∧ W y ≤ A / (1 + (siteDist x y : ℝ)) ^ (k + 3)) →
      let J := fun e : Site t w × Fin 2 =>
        ∑' y, W y * (pathMultiplicity x y e : ℝ)
      (∀ e, Summable (fun y => W y * (pathMultiplicity x y e : ℝ)) ∧
        J e ≤ C * A / (1 + (siteDist x e.1 : ℝ)) ^ k) ∧
      Summable J ∧ (∑' e, J e) ≤ C * A ∧
      ∀ (E : Type) [NormedAddCommGroup E] (f : Site t w → E) (M : ℝ),
        (∀ e : Site t w × Fin 2, ‖f (e.1 + step t w e.2) - f e.1‖ ≤ M) →
        Summable (fun y => W y * ‖f y - f x‖) ∧
        Summable (fun e : Site t w × Fin 2 =>
          J e * ‖f (e.1 + step t w e.2) - f e.1‖) ∧
        (∑' y, W y * ‖f y - f x‖) ≤
          ∑' e : Site t w × Fin 2, J e * ‖f (e.1 + step t w e.2) - f e.1‖

/-- Telescoping in both indices of a tensor after subtracting the values on the
two anchor lines, as in L4532–L4537. -/
def TorusPathTensor.Stmt : Prop :=
  ∀ (t w : ℕ) (o y z : Site t w) (E : Type) [NormedAddCommGroup E]
    (F : Site t w → Site t w → E),
    (∑ i : Fin (coordinatePath (centeredSite (y - o))).length,
      ∑ j : Fin (coordinatePath (centeredSite (z - o))).length,
        pathIncrement (fun a => pathIncrement (F a) o z j) o y i) =
      F y z - F y o - F o z + F o o

/-- The common lift of a patch between two tori (or to the plane, with sides zero).
Distances to the centre, differences and hence all distances inside the patch agree. -/
def TorusPatchTransfer.Stmt : Prop :=
  ∀ (t w t' w' R : ℕ) (o : Site t w) (o' : Site t' w'),
    (t = 0 ∨ 4 * R < t) → (w = 0 ∨ 4 * R < w) → (t' = 0 ∨ 4 * R < t') → (w' = 0 ∨ 4 * R < w') →
    let φ := fun x : Site t w => o' + reduceSite t' w' (centeredSite (x - o))
    (∀ x, siteDist o x ≤ R →
      siteDist o' (φ x) = siteDist o x ∧ o + reduceSite t w (centeredSite (φ x - o')) = x) ∧
    ∀ x y, siteDist o x ≤ R → siteDist o y ≤ R →
      centeredSite (y - x) = centeredSite (y - o) - centeredSite (x - o) ∧
      centeredSite (φ y - φ x) = centeredSite (y - x) ∧ siteDist (φ x) (φ y) = siteDist x y

/-- Sums over a torus or the plane of a function of the distance, from the shell counts. -/
def TorusShellSum.Stmt : Prop :=
  ∀ (t w : ℕ) (o : Site t w) (φ : ℕ → ℝ), (∀ r, 0 ≤ φ r) →
    Summable (fun r : ℕ => ((r : ℝ) + 1) * φ r) →
      Summable (fun x : Site t w => φ (siteDist o x)) ∧
      (∑' x : Site t w, φ (siteDist o x)) ≤ 4 * ∑' r : ℕ, ((r : ℝ) + 1) * φ r

end SigmaModel.Bg
