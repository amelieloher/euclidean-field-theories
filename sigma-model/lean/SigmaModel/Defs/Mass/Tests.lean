module

public import SigmaModel.Defs.Mass.Local
public import SigmaModel.Defs.Mob.Direction

/-! x.s1415.angletests, t.mass.angles and u.s1415.trial (L6283–L6294, L6366–L6373). -/

@[expose] public section

open MeasureTheory SigmaModel.FormCalc
open scoped ContDiff

namespace SigmaModel

noncomputable section

/-- The first centred chord of L6283–L6286, evaluated on ambient spins. -/
def massAngleFunction {n L R : ℕ} [NeZero L] [NeZero R] (ρ : ℝ → ℝ) (smoothing β : ℝ)
    (B : ℕ → ℝ) (j h : ℕ) (o : Site R R) : (Site R R → Amb n) → ℝ :=
  massAngleCentred (torusLaw β R R n) (mobDirection (L := L) ρ smoothing B j)
    (Real.sqrt (B j / h)) o (massAngleLong (L ^ j) (L ^ h))

/-- Real smoothness, locality and the three upper bounds at L6289–L6292. The
second argument is the translated centred test. Both gradients and scalar
functions are continuous on the compact finite torus configuration space. -/
def MassAngleNorms {n R : ℕ} [NeZero R] (β C : ℝ) (ℓ h : ℕ) (o v : Site R R)
    (F G : (Site R R → Amb n) → ℝ) : Prop :=
  let μ := torusLaw β R R n
  let f := F ∘ ambient
  let g := G ∘ ambient
  let S := massAngleSupport o v ℓ
  let T := massAngleSupport (o + massAngleAcross ℓ) v ℓ
  ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧
  (∀ (A : Amb n ≃ₗᵢ[ℝ] Amb n) q, f (rotConfig A q) = f q ∧ g (rotConfig A q) = g q) ∧
  (∫ q, f q ∂μ) = 0 ∧ (∫ q, g q ∂μ) = 0 ∧
  DependsOn f (S : Set (Site R R)) ∧ DependsOn g (T : Set (Site R R)) ∧
  (∀ x ∈ S, ∀ y ∈ T, ℓ ≤ (x.2 - y.2).valMinAbs.natAbs) ∧
  ‖funCls (𝕜 := ℂ) μ (fun q => (f q : ℂ))‖ ≤ C ∧
  ‖cls (𝕜 := ℝ) μ (massDifferential F)‖ ≤ C * Real.sqrt β / (ℓ * Real.sqrt h) ∧
  ‖cls (𝕜 := ℝ) μ (massDifferential G)‖ ≤ C * Real.sqrt β / (ℓ * Real.sqrt h) ∧
  ‖funCls (𝕜 := ℂ) μ (fun q => (g q : ℂ)) - funCls μ (fun q => (f q : ℂ))‖ ≤
    C / Real.sqrt h

/-- L6366–L6373. The real trial ranges over the complete graph-domain, including
trials without finite support. The function is a square-integrable class. -/
def MassRealTrial {ι : Type*} [Fintype ι] {n : ℕ} (μ : Measure (Config ι n))
    (F : Config ι n → ℝ) (η scale : ℝ) : Prop :=
  ∀ V : extGraph ℝ μ (fun _ => 1) 0,
    η ≤ ‖funCls μ F - V.val.fst‖ + scale * ‖V.val.snd‖

/-- L6302–L6306, with the loss supplied as a function of the two graph norms.
A graph element gives integrability when paired with a bounded exterior weight. -/
def MassRotationEstimate (n R : ℕ) [NeZero R] (β : ℝ) (ℓ M : ℕ)
    (loss : ℝ → ℝ → ℝ) : Prop :=
  ∀ (o : Site R R) (a : Fin n × Fin n), a ∈ planes n →
  let μ := torusLaw β R R n
  let X := massRotationBox o ℓ M
  ∀ χ : Config (Site R R) n → ℝ, Measurable χ → (∀ q, |χ q| ≤ 1) →
    DependsOn χ (↑X : Set (Site R R))ᶜ →
  ∀ V : extGraph ℝ μ (fun _ => 1) 0,
    let I := fun q => χ q * massRotationAction o ℓ M (planeGen a.1 a.2) V.val.snd q
    Integrable I μ ∧ |∫ q, I q ∂μ| ≤ loss ‖V.val.fst‖ ‖V.val.snd‖

end

end SigmaModel



