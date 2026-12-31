module

public import SigmaModel.Defs.Dynamics
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # u.model.local-topology (L522, L8308–L8314)

Real local Sobolev paths are represented by nested compatible planar cutoff paths.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ContDiff SchwartzMap NNReal

namespace SigmaModel

/-- The real cutoffs in L8309, nested and exhausting every compact subset of the plane. -/
structure IsFieldCutoffExhaustion (χ : ℕ → 𝓢(E2, ℂ)) : Prop where
  compactSupport : ∀ j, HasCompactSupport (χ j)
  isReal : ∀ j x, (χ j x).im = 0
  oneOnSupport : ∀ i j, i < j → Set.EqOn (χ j) (fun _ => 1) (tsupport (χ i))
  exhausts : ∀ K : Set E2, IsCompact K →
    ∀ᶠ j in atTop, Set.EqOn (χ j) (fun _ => 1) K

/-- L8313. Compatible cutoff paths with the induced product topology. Real-valued
distributions are represented in the complex Bessel space by testing on real tests. -/
abbrev LocalFieldPath (n : ℕ) (ε T : ℝ) (χ : ℕ → 𝓢(E2, ℂ)) :=
  {u : ℕ → PathSpace n ε T //
    (∀ i j : ℕ, i < j → ∀ (t : Set.Icc (0 : ℝ) T) (g : 𝓢(E2, ℂ)),
      (u i t).toDistr g = (u j t).toDistr (SchwartzMap.smulLeftCLM ℂ (χ i) g)) ∧
    ∀ j (t : Set.Icc (0 : ℝ) T) (g : 𝓢(E2, ℂ)), (∀ x, (g x).im = 0) →
      ∀ c, ((u j t).toDistr g c).im = 0}

noncomputable instance localFieldPathMeasurableSpace (n : ℕ) (ε T : ℝ) (χ : ℕ → 𝓢(E2, ℂ)) :
    MeasurableSpace (LocalFieldPath n ε T χ) := borel _

instance localFieldPathBorelSpace (n : ℕ) (ε T : ℝ) (χ : ℕ → 𝓢(E2, ℂ)) :
    BorelSpace (LocalFieldPath n ε T χ) := ⟨rfl⟩

/-- The local path of the actual anchored field (L491–L494, L522). -/
def IsLocalSpinPath {n : ℕ} {ε T : ℝ} {χ : ℕ → 𝓢(E2, ℂ)}
    (U : ℝ → E2 → Amb n) (u : LocalFieldPath n ε T χ) : Prop :=
  ∀ j, IsCutoffPath (fun x => (χ j x).re) U (u.val j)

/-- Cutoff versions of the common Gaussian field (L499–L504, L8297, L8313). -/
def IsLocalLimitPath {n : ℕ} {ε T : ℝ} {χ : ℕ → 𝓢(E2, ℂ)}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : Ω → Amb n)
    (W : (ℝ × E2 → ℝ) → Ω → Amb n) (h : E2 → ℝ)
    (Y : Ω → LocalFieldPath n ε T χ) : Prop :=
  ∀ j, IsLimitPath P E W h (fun x => (χ j x).re) (fun o => (Y o).val j)

/-- Joint direction and the j-th cutoff, as a continuous map (L8309–L8311). -/
def localFieldProjection {n : ℕ} {ε T : ℝ} {χ : ℕ → 𝓢(E2, ℂ)} (j : ℕ) :
    C(Sph n × LocalFieldPath n ε T χ, Sph n × PathSpace n ε T) :=
  ⟨fun z => (z.1, z.2.val j),
    continuous_fst.prodMk ((continuous_apply j).comp
      (continuous_subtype_val.comp continuous_snd))⟩

/-- A local spin sample with its spherical direction. The exceptional zero anchor
is handled by any measurable spherical lift agreeing with the frozen direction a.e. -/
def IsLocalSpinSample {n R : ℕ} {ε T : ℝ} {χ : ℕ → 𝓢(E2, ℂ)}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (β r B : ℝ) (h : E2 → ℝ)
    (q : ℝ≥0 → Ω → Config (Site R R) n)
    (D : Ω → Sph n) (X : Ω → LocalFieldPath n ε T χ) : Prop :=
  Measurable (fun o => (D o, X o)) ∧
  (∀ᵐ o ∂P, anchor β r B h (fun t => q t o) ≠ 0) ∧
  (∀ᵐ o ∂P, (D o : Amb n) = anchorDir β r B h (fun t => q t o)) ∧
  ∀ o, IsLocalSpinPath (anchoredField β r B h (fun t => q t o)) (X o)

end SigmaModel
