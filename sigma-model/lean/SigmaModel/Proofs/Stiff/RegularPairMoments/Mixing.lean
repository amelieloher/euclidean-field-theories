module

public import SigmaModel.Proofs.Euclid.Recursion.JetWords

/-!
# RegularPairMoments: derivatives of an affine interpolation of two parameter families
P2:L2538–2540, L2681, L2690–2691. If near a parameter point a family `P` with parameters
`Option κ` is `(1 - θ none) A₀(v₀ + θ∘some) + θ none A₁(v₁ + θ∘some)`, then its mixed
derivatives without the interpolation label are the same combination of those of `A₀`, `A₁`,
and one derivative in the interpolation label gives their difference. General lemmas: they
use only that `A₀`, `A₁` are smooth on open sets of parameters.
-/

public section

open Set Filter
open scoped Topology

namespace SigmaModel.RegularPairMoments

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- The parameters of one end: the base point moved by the common increment. -/
private def endMap (v : κ → ℝ) (θ : Option κ → ℝ) : κ → ℝ := v + fun k => θ (some k)

private def dropNone : (Option κ → ℝ) →L[ℝ] (κ → ℝ) :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (some k)

omit [DecidableEq κ] in
private theorem hasFDerivAt_endMap (v : κ → ℝ) (θ : Option κ → ℝ) :
    HasFDerivAt (endMap v) (dropNone (κ := κ)) θ :=
  (dropNone (κ := κ)).hasFDerivAt.const_add v

omit [Fintype κ] in
private theorem dropNone_some (k : κ) :
    dropNone (Pi.single (some k) 1) = Pi.single k (1 : ℝ) := by
  funext j
  change (Pi.single (some k) (1 : ℝ) : Option κ → ℝ) (some j) = _
  simp [Pi.single_apply]

omit [Fintype κ] in
private theorem dropNone_none : dropNone (Pi.single (none : Option κ) (1 : ℝ)) = 0 := by
  funext j
  change (Pi.single none (1 : ℝ) : Option κ → ℝ) (some j) = 0
  simp

section

variable {U : Set (κ → ℝ)} {A : (κ → ℝ) → EuclidCoords ι d → ℝ}

private theorem differentiableAt_param (hU : IsOpen U)
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry A) (U ×ˢ univ))
    (L : List (κ ⊕ EuclidCoord ι d)) {s : κ → ℝ} (hs : s ∈ U) (z : EuclidCoords ι d) :
    DifferentiableAt ℝ (fun t => euclidMixed A L t z) s := by
  have h := (EuclidRecursion.mixed_smooth hU hA L).contDiffAt
    ((hU.prod isOpen_univ).mem_nhds (show (s, z) ∈ U ×ˢ univ from ⟨hs, mem_univ _⟩))
  have hp : DifferentiableAt ℝ (fun t : κ → ℝ => (t, z)) s := by fun_prop
  exact (h.differentiableAt (by simp)).comp s hp

private theorem differentiableAt_coords (hU : IsOpen U)
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry A) (U ×ˢ univ))
    (L : List (κ ⊕ EuclidCoord ι d)) {s : κ → ℝ} (hs : s ∈ U) (z : EuclidCoords ι d) :
    DifferentiableAt ℝ (euclidMixed A L s) z := by
  have h := (EuclidRecursion.mixed_smooth hU hA L).contDiffAt
    ((hU.prod isOpen_univ).mem_nhds (show (s, z) ∈ U ×ˢ univ from ⟨hs, mem_univ _⟩))
  have hp : DifferentiableAt ℝ (fun y : EuclidCoords ι d => (s, y)) z := by fun_prop
  exact (h.differentiableAt (by simp)).comp z hp

/-- A mixed derivative of a smooth family is continuous in the coordinates. -/
theorem continuous_mixed (hU : IsOpen U)
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry A) (U ×ˢ univ))
    (L : List (κ ⊕ EuclidCoord ι d)) {s : κ → ℝ} (hs : s ∈ U) :
    Continuous (euclidMixed A L s) :=
  continuous_iff_continuousAt.mpr fun z =>
    (differentiableAt_coords hU hA L hs z).continuousAt

end

/-- The data of an interpolation between two smooth families with common increments. -/
structure Interpolated (P : (Option κ → ℝ) → EuclidCoords ι d → ℝ)
    (A₀ A₁ : (κ → ℝ) → EuclidCoords ι d → ℝ) (v₀ v₁ : κ → ℝ) (U₀ U₁ : Set (κ → ℝ))
    (O : Set (Option κ → ℝ)) : Prop where
  open₀ : IsOpen U₀
  open₁ : IsOpen U₁
  smooth₀ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry A₀) (U₀ ×ˢ univ)
  smooth₁ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry A₁) (U₁ ×ˢ univ)
  isOpen : IsOpen O
  mem₀ : ∀ θ ∈ O, (v₀ + fun k => θ (some k)) ∈ U₀
  mem₁ : ∀ θ ∈ O, (v₁ + fun k => θ (some k)) ∈ U₁
  eq : ∀ θ ∈ O, ∀ z, P θ z = (1 - θ none) * A₀ (v₀ + fun k => θ (some k)) z +
    θ none * A₁ (v₁ + fun k => θ (some k)) z

variable {P : (Option κ → ℝ) → EuclidCoords ι d → ℝ}
  {A₀ A₁ : (κ → ℝ) → EuclidCoords ι d → ℝ} {v₀ v₁ : κ → ℝ} {U₀ U₁ : Set (κ → ℝ)}
  {O : Set (Option κ → ℝ)}

/-- The derivative in one parameter of the interpolation formula. -/
private theorem coordDeriv_formula (h : Interpolated P A₀ A₁ v₀ v₁ U₀ U₁ O)
    (L : List (κ ⊕ EuclidCoord ι d)) {θ : Option κ → ℝ} (hθ : θ ∈ O) (z : EuclidCoords ι d)
    (F : (Option κ → ℝ) → ℝ)
    (hF : ∀ t ∈ O, F t = (1 - t none) * euclidMixed A₀ L (endMap v₀ t) z +
      t none * euclidMixed A₁ L (endMap v₁ t) z)
    (e : Option κ → ℝ) :
    fderiv ℝ F θ e =
      (1 - θ none) * fderiv ℝ (fun s => euclidMixed A₀ L s z) (endMap v₀ θ) (dropNone e) +
      θ none * fderiv ℝ (fun s => euclidMixed A₁ L s z) (endMap v₁ θ) (dropNone e) +
      e none * (euclidMixed A₁ L (endMap v₁ θ) z - euclidMixed A₀ L (endMap v₀ θ) z) := by
  have h0 := (differentiableAt_param h.open₀ h.smooth₀ L (h.mem₀ θ hθ) z).hasFDerivAt.comp θ
    (hasFDerivAt_endMap v₀ θ)
  have h1 := (differentiableAt_param h.open₁ h.smooth₁ L (h.mem₁ θ hθ) z).hasFDerivAt.comp θ
    (hasFDerivAt_endMap v₁ θ)
  have hn : HasFDerivAt (fun t : Option κ → ℝ => t none)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option κ => ℝ) none) θ :=
    hasFDerivAt_apply none θ
  have hs := ((hn.const_sub 1).mul h0).add (hn.mul h1)
  have he : F =ᶠ[𝓝 θ] fun t => (1 - t none) * euclidMixed A₀ L (endMap v₀ t) z +
      t none * euclidMixed A₁ L (endMap v₁ t) z :=
    Filter.mem_of_superset (h.isOpen.mem_nhds hθ) hF
  have hs' : HasFDerivAt (fun t => (1 - t none) * euclidMixed A₀ L (endMap v₀ t) z +
      t none * euclidMixed A₁ L (endMap v₁ t) z) _ θ := hs
  rw [he.fderiv_eq, hs'.fderiv]
  simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Function.comp_apply, endMap]
  ring

/-- Without the interpolation label the derivatives are interpolated. -/
theorem mixed_interpolated (h : Interpolated P A₀ A₁ v₀ v₁ U₀ U₁ O)
    (L : List (κ ⊕ EuclidCoord ι d)) :
    ∀ θ ∈ O, ∀ z, euclidMixed P (L.map (Sum.map some id)) θ z =
      (1 - θ none) * euclidMixed A₀ L (v₀ + fun k => θ (some k)) z +
      θ none * euclidMixed A₁ L (v₁ + fun k => θ (some k)) z := by
  induction L with
  | nil => exact h.eq
  | cons a L ih =>
    intro θ hθ z
    cases a with
    | inl k =>
      change fderiv ℝ (fun t => euclidMixed P (L.map (Sum.map some id)) t z) θ
          (Pi.single (some k) 1) =
        (1 - θ none) * fderiv ℝ (fun s => euclidMixed A₀ L s z) (endMap v₀ θ) (Pi.single k 1) +
        θ none * fderiv ℝ (fun s => euclidMixed A₁ L s z) (endMap v₁ θ) (Pi.single k 1)
      rw [coordDeriv_formula h L hθ z _ (fun t ht => ih t ht z), dropNone_some,
        Pi.single_eq_of_ne (by simp : (none : Option κ) ≠ some k), zero_mul, add_zero]
    | inr c =>
      have h0 := differentiableAt_coords h.open₀ h.smooth₀ L (h.mem₀ θ hθ) z
      have h1 := differentiableAt_coords h.open₁ h.smooth₁ L (h.mem₁ θ hθ) z
      have he : euclidMixed P (L.map (Sum.map some id)) θ =
          fun y => (1 - θ none) * euclidMixed A₀ L (endMap v₀ θ) y +
            θ none * euclidMixed A₁ L (endMap v₁ θ) y := funext (ih θ hθ)
      change fderiv ℝ (euclidMixed P (L.map (Sum.map some id)) θ) z (Pi.single c 1) =
        (1 - θ none) * fderiv ℝ (euclidMixed A₀ L (endMap v₀ θ)) z (Pi.single c 1) +
        θ none * fderiv ℝ (euclidMixed A₁ L (endMap v₁ θ)) z (Pi.single c 1)
      have hs : HasFDerivAt (fun y => (1 - θ none) * euclidMixed A₀ L (endMap v₀ θ) y +
          θ none * euclidMixed A₁ L (endMap v₁ θ) y) _ z :=
        (h0.hasFDerivAt.const_mul (1 - θ none)).add (h1.hasFDerivAt.const_mul (θ none))
      rw [he, hs.fderiv]
      rfl

/-- One derivative in the interpolation label gives the difference of the two ends. -/
theorem mixed_interpolated_none (h : Interpolated P A₀ A₁ v₀ v₁ U₀ U₁ O)
    (L : List (κ ⊕ EuclidCoord ι d)) {θ : Option κ → ℝ} (hθ : θ ∈ O) (z : EuclidCoords ι d) :
    euclidMixed P (Sum.inl none :: L.map (Sum.map some id)) θ z =
      euclidMixed A₁ L (v₁ + fun k => θ (some k)) z -
      euclidMixed A₀ L (v₀ + fun k => θ (some k)) z := by
  change fderiv ℝ (fun t => euclidMixed P (L.map (Sum.map some id)) t z) θ (Pi.single none 1) =
    euclidMixed A₁ L (endMap v₁ θ) z - euclidMixed A₀ L (endMap v₀ θ) z
  rw [coordDeriv_formula h L hθ z _ (fun t ht => mixed_interpolated h L t ht z), dropNone_none]
  simp

end SigmaModel.RegularPairMoments
