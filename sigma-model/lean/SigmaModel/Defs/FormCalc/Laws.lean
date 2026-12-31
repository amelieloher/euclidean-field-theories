module

public import SigmaModel.Defs.FormCalc.Hodge

/-!
# b.form-complex, x.s1415.boxlaw: the laws, and the class of a field

(Paper, L203–L209, L239–L241, L5729.)

* `expLaw U` is `e^{-U}` times product probability measure, `U` a smooth ambient function. All the
  finite-volume laws are of this form: the torus laws, the conditional laws `condLaw β Q η` and a
  conditional law with an extra smooth positive weight `J` (L5729), for which `log J` is
  subtracted. A constant in `U` is a normalisation.
* `pairPotential β c g` is the energy of a finite system with bond numbers `c x y` and exterior
  field `g`. `bondCount` counts the bonds of a finite region; both orders `(x,y)`, `(y,x)` occur.
* `IsClass V W`: the `L²` class `V` has the components `W`. `cls ν W` is the class of a field `W`,
  as an explicit total function: the projection to forms of the class of `W`, zero if `W` is not
  square integrable.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel.FormCalc

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The measure `e^{-U}` times product probability measure. It is not normalised. -/
noncomputable def expLaw (U : (ι → Amb n) → ℝ) : Measure (Config ι n) :=
  (productUnif ι n).withDensity fun q => ENNReal.ofReal (Real.exp (-U (ambient q)))

/-- The energy `-β (½ ∑_{x,y} c_{xy} q_x·q_y + ∑_x g_x·q_x)`. -/
noncomputable def pairPotential (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) (u : ι → Amb n) : ℝ :=
  -(β * ((∑ x, ∑ y, c x y * inner ℝ (u x) (u y)) / 2 + ∑ x, inner ℝ (g x) (u x)))

open Classical in
/-- The number of bonds between two sites, for sites `s x` in the lattice. For a region `Q` take the
inclusion of `Q`, for a torus the identity. -/
noncomputable def bondCount {κ : Type*} {t w : ℕ} (s : κ → Site t w) (x y : κ) : ℝ :=
  ∑ i : Fin 2, ((if s y = s x + step t w i then 1 else 0) + if s x = s y + step t w i then 1 else 0)

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℕ}

/-- The components of a function. -/
def funArr (f : 𝕜) : Idx ι n 0 → 𝕜 := fun _ => f

/-- The components of a one-form given as a field on sites and coordinates. -/
def oneArr (W : ι → Fin n → 𝕜) : Idx ι n 1 → 𝕜 := fun I => W (I 0).1 (I 0).2

/-- The components of a two-form given as in `IsTwoForm`. -/
def twoArr (V : ι → ι → Fin n → Fin n → 𝕜) : Idx ι n 2 → 𝕜 :=
  fun I => V (I 0).1 (I 1).1 (I 0).2 (I 1).2

/-- The class `V` has the components `W`. -/
def IsClass {ν : Measure (Config ι n)} (V : FormSp 𝕜 ν p) (W : Config ι n → Idx ι n p → 𝕜) : Prop :=
  (V : Config ι n → Arr 𝕜 ι n p) =ᵐ[ν] fun q => arr (W q)

open Classical in
/-- The class of a field: the projection to forms of its `L²` class, zero if it has none. -/
noncomputable def cls (ν : Measure (Config ι n)) (W : Config ι n → Idx ι n p → 𝕜) : FormSp 𝕜 ν p :=
  if h : MemLp (fun q => arr (W q)) 2 ν then (formSpace 𝕜 ν p).orthogonalProjectionOnto (h.toLp _)
  else 0

variable (𝕜) in
/-- The class of a real one-form given as a tangential field, with scalars `𝕜`. -/
noncomputable def oneCls (ν : Measure (Config ι n)) (W : Config ι n → ι → Amb n) : FormSp 𝕜 ν 1 :=
  cls ν fun q => oneArr fun x i => (W q x i : 𝕜)

/-- The class of a real two-form given as in `IsTwoForm`. -/
noncomputable def twoCls (ν : Measure (Config ι n))
    (V : Config ι n → ι → ι → Fin n → Fin n → ℝ) : FormSp ℝ ν 2 :=
  cls ν fun q => twoArr (V q)

/-- The class of a function. -/
noncomputable def funCls (ν : Measure (Config ι n)) (f : Config ι n → 𝕜) : FormSp 𝕜 ν 0 :=
  cls ν fun q => funArr (f q)

end SigmaModel.FormCalc
