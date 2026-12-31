module

public import SigmaModel.Statements.Main
public import SigmaModel.Statements.Bg.Oper.Basic
public import SigmaModel.Statements.Model.Basic

/-!
# u.model.response-dual

Complex form-domain minima and the resolvent identity (L410–L423, L4721–L4749).
Used by t.mob, p.cost.forms/i and e.mass.pairing (L6272–L6281). For t.mob the
torus law and the input are specified at L410–L429, with positive rate β/r².
The graph input to the abstract assertions is supplied by SpinWaveGradient.
HodgeResolvent identifies `hodgePairing` in the torus estimate of t.cost (e.hodge).
-/

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace SigmaModel

universe u

/-- The form-domain representative of the actual spin wave and its unit gradient
norm. Use invariance of the one-spin law and the normalization at L412.
-/
def SpinWaveGradient.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (β : ℝ), 0 < β → ∀ (R : ℕ) [NeZero R], 3 ≤ R →
    ∀ k : Site R R,
      let μ := torusLaw β R R n
      ∃ p ∈ gradGraph μ, p.fst =ᵐ[μ] spinWave k ∧ ‖p.snd‖ = 1

/-- Both minima are attained for a form-domain input. The affine constraint uses
the complex pairing, and includes the input itself. -/
def ResponseMinima.Stmt : Prop :=
  ∀ {ι : Type u} [MeasurableSpace ι] {n : ℕ} (μ : Measure (Config ι n))
    (p : WithLp 2 (FunL2 μ × FormL2 μ)), p ∈ gradGraph μ →
    ∀ (X : Config ι n → ℂ), p.fst =ᵐ[μ] X → ∀ z : ℝ, 0 < z →
      (∃ v ∈ gradGraph μ, responseMin μ X z =
        ‖v.snd‖ ^ 2 + z * ∫ q, ‖X q - v.fst q‖ ^ 2 ∂μ) ∧
      ∃ v ∈ gradGraph μ, (∫ q, conj (X q) * (v.fst q - X q) ∂μ) = 0 ∧
        mobilityMin μ X z = ‖v.snd‖ ^ 2 + z * ∫ q, ‖v.fst q - X q‖ ^ 2 ∂μ

/-- The response equals the complex resolvent quadratic form for D D* on the
exact input D X. The supremum uses the weak adjoint and the rate z⁻¹, which
absorbs the factor z in L420. -/
def ResponseDual.Stmt : Prop :=
  ∀ {ι : Type u} [MeasurableSpace ι] {n : ℕ} (μ : Measure (Config ι n))
    (p : WithLp 2 (FunL2 μ × FormL2 μ)), p ∈ gradGraph μ →
    ∀ (X : Config ι n → ℂ), p.fst =ᵐ[μ] X → ∀ z : ℝ, 0 < z →
      IsLUB {c : ℝ | ∃ (V : FormL2 μ) (f : FunL2 μ), Bg.GraphAdjoint (gradGraph μ) V f ∧
        c = 2 * (inner ℂ p.snd V).re - ‖V‖ ^ 2 - z⁻¹ * ‖f‖ ^ 2} (responseMin μ X z)

/-- e.hodge (L232–L239), used by t.cost/iii (L400–L402). The weak equation (I + sH) α = U on the form domain
has a solution, and the supremum in `hodgePairing` is attained there with the value ⟨U, α⟩. -/
def HodgeResolvent.Stmt : Prop :=
  ForFiniteSpinLaws fun {_} [_] [_] {_} ν => ∀ U, IsOneForm ν U → ∀ s : ℝ, 0 < s →
    ∃ α b f, IsExterior ν α b ∧ IsDivergence ν α f ∧
      (∀ α' b' f', IsExterior ν α' b' → IsDivergence ν α' f' →
        (∫ q, ∑ x, inner ℝ (U q x) (α' q x) ∂ν) =
          (∫ q, ∑ x, inner ℝ (α q x) (α' q x) ∂ν) +
            s * ((∫ q, f q * f' q ∂ν) +
              ∫ q, (∑ x, ∑ y, ∑ i, ∑ j, b q x y i j * b' q x y i j) / 2 ∂ν)) ∧
      hodgePairing ν s U = ∫ q, ∑ x, inner ℝ (U q x) (α q x) ∂ν

/-- On an exact input the full Hodge pairing gives the same number (L420, L6275–L6279).
The real and imaginary parts add because the form is real. Use the closed form
complex (in particular dD = 0). -/
def ResponseHodge.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (β : ℝ), 0 < β → ∀ (R : ℕ) [NeZero R], 3 ≤ R →
    let μ := torusLaw β R R n
    ∀ (p : WithLp 2 (FunL2 μ × FormL2 μ)), p ∈ gradGraph μ →
    ∀ (X : Config (Site R R) n → ℂ), p.fst =ᵐ[μ] X → ∀ z : ℝ, 0 < z →
      responseMin μ X z =
        hodgePairing μ z⁻¹ (fun q x => WithLp.toLp 2 fun i => (p.snd (q, x) i).re) +
        hodgePairing μ z⁻¹ (fun q x => WithLp.toLp 2 fun i => (p.snd (q, x) i).im)

end SigmaModel
